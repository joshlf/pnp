/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20SuffixCongruenceCore

/-!
# Influencing-Value Tracking and Incremental Extension Decomposition (Praveen 2020)

Formalizes the remainder of Section 4 (`Definition 19` and `Lemma 20`) of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. **Swap & Extension Invariance Helpers (`lemma47_equivF_eqWord_fOutL`, `equivF_append_canon_*`):**
   - Finite-slot transport across equalized `EquivF` prefixes and `fOutAll` congruence from
     `fOutL` and `fOutR` (`lemma43_fOutAll_of_fOutL`, `lemma43_fOutAll_of_fOutR`).
2. **Influencing-Value Tracking (`Definition 19`):**
   - `findDatumIdx?`, `canonTagDatum`, `resolveInflSlot`, `InflTracker`, `TracksInfl`,
     `canonicalInflTracker`, `exists_tracksInfl`, and `tracksInfl_of_equivF`.
3. **Incremental Extension Decomposition (`Lemma 20`):**
   - `lemma20_fOutR`, `lemma20_fOutMid_infl`, `lemma20_fOutMid_fresh`, and `lemma20_fOutAll_eq`.
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-!
## Section 4c: Influencing Tracking (`Definition 19`) and Extension Decomposition (`Lemma 20`)
-/

section InfluencingTracking

-- Helper: `a` does not appear in `substData a b w` whenever `a != b`.
private theorem substData_not_mem_dataVals {Sigma D : Type} [DecidableEq D]
    {a b : D} (hne : Not (a = b)) :
    forall w : Dataword Sigma D, Not (LMem a (dataVals (substData a b w)))
  | [] => fun h => by cases h
  | p :: ps => by
      have ih := substData_not_mem_dataVals hne ps
      simp only [substData, dataVals, List.map_cons, LMem, List.mem_cons]
      intro h
      rcases h with heq | htail
      . by_cases hp : p.2 = a
        . simp [hp] at heq; exact hne heq
        . simp [hp] at heq; exact hp heq.symm
      . exact ih htail

-- Helper: swapping two data values via a fresh intermediate `e1` matches `permWord (DataPerm.swap a b)`.
private theorem permWord_swap_via_three_subst {Sigma D : Type} [DecidableEq D]
    {a b e1 : D} {w : Dataword Sigma D}
    (hne_ab : Not (a = b)) (h1 : Not (LMem e1 (dataVals w)))
    (ha1 : Not (a = e1)) (hb1 : Not (b = e1)) :
    substData e1 b (substData b a (substData a e1 w)) = permWord (DataPerm.swap a b) w := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
      have h1' : Not (LMem e1 (dataVals ps)) := fun hm => h1 (List.mem_cons_of_mem _ hm)
      have hp_ne : Not (p.2 = e1) := fun heq => h1 (by simp [dataVals, LMem, heq])
      have ih' := ih h1'
      simp only [substData, permWord] at ih'
      simp only [substData, permWord, List.map_cons]
      have hhd : (p.1, (if (if (if p.2 = a then e1 else p.2) = b then a
            else (if p.2 = a then e1 else p.2)) = e1 then b
            else (if (if p.2 = a then e1 else p.2) = b then a
            else (if p.2 = a then e1 else p.2)))) =
          (p.1, (DataPerm.swap a b).toFun p.2) := by
        congr 1
        by_cases hpa : p.2 = a
        . have heb : Not (e1 = b) := fun h => hb1 h.symm
          simp [hpa, heb, DataPerm.swap_left]
        . by_cases hpb : p.2 = b
          . have hba : Not (b = a) := fun h => hne_ab h.symm
            rw [hpb]; simp [hba, ha1, DataPerm.swap_right]
          . simp [hpa, hpb, hp_ne, DataPerm.swap_other hpa hpb]
      exact congr (congrArg List.cons hhd) ih'

-- Helper: permutations commute with `Influencing`.
private theorem influencing_perm_iff {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (pi : DataPerm D) (d : D) (u : Dataword Sigma D) :
    Influencing f (pi.toFun d) (permWord pi u) <-> Influencing f d u := by
  simp only [Influencing, memorable_perm_iff hinv pi, vulnerable_perm_iff hinv pi]

-- Helper: swapping two non-influencing data values preserves `Influencing` after appending `(sigma, c)`
-- provided `c != a` and `c != b`.
private theorem swap_non_infl_preserves_infl_append {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {w : Dataword Sigma D} {a b c : D} (sigma : Sigma)
    (hna : Not (Influencing f a w)) (hnb : Not (Influencing f b w))
    (hca : Not (c = a)) (hcb : Not (c = b)) (z : D) :
    Influencing f z (permWord (DataPerm.swap a b) w ++ [(sigma, c)]) <->
      Influencing f z (w ++ [(sigma, c)]) := by
  by_cases hab : a = b
  . rw [hab]
    have hsw : permWord (DataPerm.swap b b) w = w :=
      permWord_eq_self_of_id_on (DataPerm.swap b b) w (fun d _ => by
        by_cases hd : d = b
        . rw [hd]; exact DataPerm.swap_left b b
        . exact DataPerm.swap_other hd hd)
    rw [hsw]
  . let e1 := Infinite.fresh (dataVals w ++ [a, b, c])
    have hnot : Not (LMem e1 (dataVals w ++ [a, b, c])) := Infinite.fresh_not_mem _
    have he1_w : Not (LMem e1 (dataVals w)) := fun h => hnot (List.mem_append.mpr (Or.inl h))
    have he1_a : Not (e1 = a) := fun h => hnot (List.mem_append.mpr (Or.inr (by simp [h])))
    have he1_b : Not (e1 = b) := fun h => hnot (List.mem_append.mpr (Or.inr (by simp [h])))
    have he1_c : Not (e1 = c) := fun h => hnot (List.mem_append.mpr (Or.inr (by simp [h])))
    let w1 := substData a e1 w
    let w2 := substData b a w1
    let w3 := substData e1 b w2
    have hw3 : w3 = permWord (DataPerm.swap a b) w :=
      permWord_swap_via_three_subst hab he1_w (fun h => he1_a h.symm) (fun h => he1_b h.symm)
    have hsafe1 : SafeReplacement a e1 (w ++ [(sigma, c)]) :=
      safeReplacement_of_not_mem (fun hm => by
        simp only [dataVals, List.map_append, List.map_cons, List.map_nil, LMem, List.mem_append,
          List.mem_singleton] at hm
        rcases hm with hm | hm
        . exact he1_w hm
        . exact he1_c hm)
    have h1_z : Influencing f z (w ++ [(sigma, c)]) <-> Influencing f z (w1 ++ [(sigma, c)]) := by
      have hm := lemma52_memorable_ext hinv hna hsafe1 (e := z)
      have hv := lemma53_vulnerable_ext hinv hn hna hsafe1 (e := z)
      simp only [Influencing]; rw [hm, hv]
    have hw1_perm : w1 = permWord (DataPerm.swap a e1) w :=
      (permWord_swap_eq_substData he1_w).symm
    have hnb1 : Not (Influencing f b w1) := by
      rw [hw1_perm]
      have hfix : (DataPerm.swap a e1).toFun b = b :=
        DataPerm.swap_other (fun h => hab h.symm) (fun h => he1_b h.symm)
      intro hb1
      have := (influencing_perm_iff hinv (DataPerm.swap a e1) b w).mp (by rw [hfix]; exact hb1)
      exact hnb this
    have ha_w1 : Not (LMem a (dataVals (w1 ++ [(sigma, c)]))) := by
      simp only [dataVals, List.map_append, List.map_cons, List.map_nil, LMem, List.mem_append,
        List.mem_singleton]
      intro hm
      rcases hm with hm | hm
      . exact substData_not_mem_dataVals (fun h => he1_a h.symm) w hm
      . exact hca hm.symm
    have hsafe2 : SafeReplacement b a (w1 ++ [(sigma, c)]) := safeReplacement_of_not_mem ha_w1
    have h2_z : Influencing f z (w1 ++ [(sigma, c)]) <-> Influencing f z (w2 ++ [(sigma, c)]) := by
      have hm := lemma52_memorable_ext hinv hnb1 hsafe2 (e := z)
      have hv := lemma53_vulnerable_ext hinv hn hnb1 hsafe2 (e := z)
      simp only [Influencing]; rw [hm, hv]
    have ha_w1_only : Not (LMem a (dataVals w1)) :=
      substData_not_mem_dataVals (fun h => he1_a h.symm) w
    have hw2_perm : w2 = permWord (DataPerm.swap b a) w1 :=
      (permWord_swap_eq_substData ha_w1_only).symm
    have hne1_w1 : Not (Influencing f e1 w1) := by
      rw [hw1_perm]
      have hsw_a : (DataPerm.swap a e1).toFun a = e1 := DataPerm.swap_left a e1
      intro he
      have := (influencing_perm_iff hinv (DataPerm.swap a e1) a w).mp (by rw [hsw_a]; exact he)
      exact hna this
    have hne1_w2 : Not (Influencing f e1 w2) := by
      rw [hw2_perm]
      have hfix : (DataPerm.swap b a).toFun e1 = e1 := DataPerm.swap_other he1_b he1_a
      intro he
      have := (influencing_perm_iff hinv (DataPerm.swap b a) e1 w1).mp (by rw [hfix]; exact he)
      exact hne1_w1 this
    have hb_w2 : Not (LMem b (dataVals (w2 ++ [(sigma, c)]))) := by
      simp only [dataVals, List.map_append, List.map_cons, List.map_nil, LMem, List.mem_append,
        List.mem_singleton]
      intro hm
      rcases hm with hm | hm
      . exact substData_not_mem_dataVals (fun h => hab h.symm) w1 hm
      . exact hcb hm.symm
    have hsafe3 : SafeReplacement e1 b (w2 ++ [(sigma, c)]) := safeReplacement_of_not_mem hb_w2
    have h3_z : Influencing f z (w2 ++ [(sigma, c)]) <-> Influencing f z (w3 ++ [(sigma, c)]) := by
      have hm := lemma52_memorable_ext hinv hne1_w2 hsafe3 (e := z)
      have hv := lemma53_vulnerable_ext hinv hn hne1_w2 hsafe3 (e := z)
      simp only [Influencing]; rw [hm, hv]
    rw [<- hw3]
    exact Iff.symm (h1_z.trans (h2_z.trans h3_z))

-- Helper: replacing a non-influencing datum `d0` appended at the end by a fresh datum `e_fresh`
-- transfers `Influencing` across `(w ++ [(sigma, d0)])` and `(w ++ [(sigma, e_fresh)])`.
private theorem append_non_infl_fresh_iff {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {w : Dataword Sigma D} {d0 e_fresh : D} (sigma : Sigma)
    (hnd0 : Not (Influencing f d0 w))
    (hf_w : Not (LMem e_fresh (dataVals w))) :
    (Influencing f d0 (w ++ [(sigma, d0)]) <-> Influencing f e_fresh (w ++ [(sigma, e_fresh)])) /\
    (forall z : D, Not (z = d0) -> Not (z = e_fresh) ->
      (Influencing f z (w ++ [(sigma, d0)]) <-> Influencing f z (w ++ [(sigma, e_fresh)]))) := by
  let e1 := Infinite.fresh (dataVals w ++ [d0, e_fresh])
  have hnot : Not (LMem e1 (dataVals w ++ [d0, e_fresh])) := Infinite.fresh_not_mem _
  have he1_w : Not (LMem e1 (dataVals w)) := fun h => hnot (List.mem_append.mpr (Or.inl h))
  have he1_d0 : Not (e1 = d0) := fun h => hnot (List.mem_append.mpr (Or.inr (by simp [h])))
  have he1_fr : Not (e1 = e_fresh) := fun h => hnot (List.mem_append.mpr (Or.inr (by simp [h])))
  let w_no := substData d0 e1 w
  have hd0_no : Not (LMem d0 (dataVals w_no)) :=
    substData_not_mem_dataVals (fun h => he1_d0 h.symm) w
  have hfr_no : Not (LMem e_fresh (dataVals w_no)) := by
    intro hm
    simp only [w_no, substData, dataVals, LMem, List.mem_map] at hm
    cases hm with | intro q hq =>
    cases hq with | intro hq hq_eq =>
    cases hq with | intro p hp =>
    cases hp with | intro hp hpeq =>
    subst hpeq
    by_cases hpd : p.2 = d0
    . simp only [hpd, ite_true] at hq_eq; exact he1_fr hq_eq
    . simp only [hpd, ite_false] at hq_eq
      exact hf_w (by simp only [dataVals, LMem, List.mem_map]; exact Exists.intro p (And.intro hp hq_eq))
  have hsafe_d0 : SafeReplacement d0 e1 (w ++ [(sigma, d0)]) :=
    safeReplacement_of_not_mem (fun hm => by
      simp only [dataVals, List.map_append, List.map_cons, List.map_nil, LMem, List.mem_append,
        List.mem_singleton] at hm
      rcases hm with hm | hm
      . exact he1_w hm
      . exact he1_d0 hm)
  have hsafe_fr : SafeReplacement d0 e1 (w ++ [(sigma, e_fresh)]) :=
    safeReplacement_of_not_mem (fun hm => by
      simp only [dataVals, List.map_append, List.map_cons, List.map_nil, LMem, List.mem_append,
        List.mem_singleton] at hm
      rcases hm with hm | hm
      . exact he1_w hm
      . exact he1_fr hm)
  have hperm_swap : permWord (DataPerm.swap d0 e_fresh) (w_no ++ [(sigma, d0)]) =
      w_no ++ [(sigma, e_fresh)] := by
    rw [permWord_append, permWord_eq_self_of_id_on (DataPerm.swap d0 e_fresh) w_no (fun d hd =>
      DataPerm.swap_other (fun h => hd0_no (by rw [<- h]; exact hd))
        (fun h => hfr_no (by rw [<- h]; exact hd)))]
    simp [permWord, DataPerm.swap_left]
  constructor
  . have h1 : Influencing f d0 (w ++ [(sigma, d0)]) <-> Influencing f d0 (w_no ++ [(sigma, d0)]) := by
      have hm := lemma52_memorable_ext hinv hnd0 hsafe_d0 (e := d0)
      have hv := lemma53_vulnerable_ext hinv hn hnd0 hsafe_d0 (e := d0)
      simp only [Influencing]; rw [hm, hv]
    have h2 : Influencing f d0 (w_no ++ [(sigma, d0)]) <->
        Influencing f e_fresh (w_no ++ [(sigma, e_fresh)]) := by
      have hiff := influencing_perm_iff hinv (DataPerm.swap d0 e_fresh) d0 (w_no ++ [(sigma, d0)])
      rw [hperm_swap, DataPerm.swap_left] at hiff
      exact hiff.symm
    have h3 : Influencing f e_fresh (w_no ++ [(sigma, e_fresh)]) <->
        Influencing f e_fresh (w ++ [(sigma, e_fresh)]) := by
      have hm := lemma52_memorable_ext hinv hnd0 hsafe_fr (e := e_fresh)
      have hv := lemma53_vulnerable_ext hinv hn hnd0 hsafe_fr (e := e_fresh)
      simp only [Influencing]; rw [hm, hv]
    exact h1.trans (h2.trans h3)
  . intro z hzd0 hzfr
    have h1 : Influencing f z (w ++ [(sigma, d0)]) <-> Influencing f z (w_no ++ [(sigma, d0)]) := by
      have hm := lemma52_memorable_ext hinv hnd0 hsafe_d0 (e := z)
      have hv := lemma53_vulnerable_ext hinv hn hnd0 hsafe_d0 (e := z)
      simp only [Influencing]; rw [hm, hv]
    have h2 : Influencing f z (w_no ++ [(sigma, d0)]) <->
        Influencing f z (w_no ++ [(sigma, e_fresh)]) := by
      have hiff := influencing_perm_iff hinv (DataPerm.swap d0 e_fresh) z (w_no ++ [(sigma, d0)])
      rw [hperm_swap, DataPerm.swap_other hzd0 hzfr] at hiff
      exact hiff.symm
    have h3 : Influencing f z (w_no ++ [(sigma, e_fresh)]) <->
        Influencing f z (w ++ [(sigma, e_fresh)]) := by
      have hm := lemma52_memorable_ext hinv hnd0 hsafe_fr (e := z)
      have hv := lemma53_vulnerable_ext hinv hn hnd0 hsafe_fr (e := z)
      simp only [Influencing]; rw [hm, hv]
    exact h1.trans (h2.trans h3)

-- Helper: permuting a word always stays `EquivF`-equivalent to the original word.
private theorem equivF_permWord {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D}
    (tau : DataPerm D) (u : Dataword Sigma D) :
    EquivF f u (permWord tau u) := by
  refine Exists.intro tau.symm (And.intro ?_ (And.intro ?_ ?_))
  . intro v
    simp only [permWord_length, Int.sub_self, permWord_symm_apply]
    simp only [fOutLz, fOutL, shiftFactored]
    simpa using List.map_congr_left (f := shiftAtom (Gamma := Gamma) (D := D) 0) (g := id)
      (fun a _ => by cases a with | concrete g d o => simp [shiftAtom] | abstract b => rfl)
  . simp [permWord_symm_apply]
  . intro w v1 v2
    simp [permWord_symm_apply]

-- Helper: any permutation witnessing `EquivF f (E.eqWord u1) (E.eqWord u2)` fixes `ifl f (E.eqWord u2)` pointwise.
private theorem equivF_eqWord_witness_fixes_ifl {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (E : EqualizingScheme f) {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2)
    {pi : DataPerm D} (haifl : aifl f (permWord pi (E.eqWord u2)) = aifl f (E.eqWord u1)) :
    forall d : D, LMem d (ifl f (E.eqWord u2)) -> pi.toFun d = d := by
  have heq_ifl : ifl f (E.eqWord u1) = ifl f (E.eqWord u2) :=
    eqWord_ifl_eq_of_equivF hinv E heq
  have hperm_aifl : permAifl pi (aifl f (E.eqWord u2)) = aifl f (E.eqWord u1) := by
    rw [<- lemma39_aifl_perm hinv pi (E.eqWord u2)]; exact haifl
  have hmap : (ifl f (E.eqWord u2)).map pi.toFun = ifl f (E.eqWord u2) := by
    have hf := congrArg (List.map Prod.fst) hperm_aifl
    have hperm_fst : (permAifl pi (aifl f (E.eqWord u2))).map Prod.fst =
        (ifl f (E.eqWord u2)).map pi.toFun := by
      unfold permAifl
      rw [<- map_fst_aifl f (E.eqWord u2), List.map_map, List.map_map]
      rfl
    rw [hperm_fst, map_fst_aifl, heq_ifl] at hf
    exact hf
  intro d hd
  cases List.getElem_of_mem hd with | intro k hk =>
  have hk_lt : k < (ifl f (E.eqWord u2)).length := hk.1
  have hget := congrArg (fun xs : List D => xs[k]?) hmap
  simp only [List.getElem?_eq_getElem (by simp [hk_lt] : k < ((ifl f (E.eqWord u2)).map pi.toFun).length),
    List.getElem?_eq_getElem hk_lt, List.getElem_map, Option.some.injEq] at hget
  rw [<- hk.2]; exact hget

/-- `EquivF f u1 u2` forces `fOutL f (E.eqWord u1) v = fOutLz f (u1.length - u2.length) (E.eqWord u2) v`. -/
theorem lemma47_equivF_eqWord_fOutL {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2)
    (v : Dataword Sigma D) :
    fOutL f (E.eqWord u1) v = fOutLz f ((u1.length : Int) - (u2.length : Int)) (E.eqWord u2) v := by
  have h12 : EquivF f (E.eqWord u1) (E.eqWord u2) :=
    (lemma8_equivF_equivalence hinv).trans (eqWord_equivF f E u1)
      ((lemma8_equivF_equivalence hinv).trans heq ((lemma8_equivF_equivalence hinv).symm (eqWord_equivF f E u2)))
  cases h12 with | intro pi hpi =>
  have hfix := equivF_eqWord_witness_fixes_ifl hinv E heq hpi.2.1
  have hfix_inf : forall d : D, Influencing f d (E.eqWord u2) -> pi.toFun d = d :=
    fun d hd => hfix d (mem_ifl_of_influencing hinv hn hd)
  have h41 := (lemma41_perm_non_infl hinv hn hfix_inf).1 v
  have hlen1 : (E.eqWord u1).length = u1.length := permWord_length ..
  have hlen2 : (E.eqWord u2).length = u2.length := permWord_length ..
  have h0 := hpi.1 v
  rw [hlen1, hlen2] at h0
  rw [<- h0]
  unfold fOutLz
  rw [h41]

/-- Extending equalized `EquivF`-equivalent prefixes with `(sigma, E.canon (k + 1))`
    preserves both `EquivF` and `ifl` verbatim. -/
theorem equivF_append_canon_succ {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2)
    (sigma : Sigma) {k : Nat} (hk : k < (ifl f (E.eqWord u1)).length) :
    EquivF f (E.eqWord u1 ++ [(sigma, E.canon (k + 1))])
        (E.eqWord u2 ++ [(sigma, E.canon (k + 1))]) /\
      ifl f (E.eqWord u1 ++ [(sigma, E.canon (k + 1))]) =
        ifl f (E.eqWord u2 ++ [(sigma, E.canon (k + 1))]) := by
  have heq_ifl : ifl f (E.eqWord u1) = ifl f (E.eqWord u2) :=
    eqWord_ifl_eq_of_equivF hinv E heq
  have hk2 : k < (ifl f (E.eqWord u2)).length := by rw [<- heq_ifl]; exact hk
  have hd_eq : E.canon (k + 1) = (ifl f (E.eqWord u2))[k]'hk2 :=
    (eqWord_ifl_getElem hinv E u2 k hk2).symm
  have hd_mem : LMem (E.canon (k + 1)) (ifl f (E.eqWord u2)) := by
    rw [hd_eq]; exact List.getElem_mem hk2
  have h12 : EquivF f (E.eqWord u1) (E.eqWord u2) :=
    (lemma8_equivF_equivalence hinv).trans (eqWord_equivF f E u1)
      ((lemma8_equivF_equivalence hinv).trans heq ((lemma8_equivF_equivalence hinv).symm (eqWord_equivF f E u2)))
  cases h12 with | intro pi hpi =>
  have hfix := equivF_eqWord_witness_fixes_ifl hinv E heq hpi.2.1
  have hpi_d : pi.toFun (E.canon (k + 1)) = E.canon (k + 1) := hfix _ hd_mem
  have hpis_d : pi.symm.toFun (E.canon (k + 1)) = E.canon (k + 1) := by
    calc pi.symm.toFun (E.canon (k + 1))
        = pi.symm.toFun (pi.toFun (E.canon (k + 1))) := by rw [hpi_d]
      _ = E.canon (k + 1) := pi.left_inv _
  have hpw : permWord pi.symm [(sigma, E.canon (k + 1))] = [(sigma, E.canon (k + 1))] := by
    simp [permWord, hpis_d]
  have h11 := lemma11_part1_with hinv hn hpi.1 hpi.2.1 hpi.2.2 [(sigma, E.canon (k + 1))]
  rw [hpw] at h11
  constructor
  . exact Exists.intro pi h11
  . have ha : aifl f (permWord pi (E.eqWord u2 ++ [(sigma, E.canon (k + 1))])) =
        aifl f (E.eqWord u1 ++ [(sigma, E.canon (k + 1))]) := h11.2.1
    rw [lemma39_aifl_perm hinv] at ha
    have hf := congrArg (List.map Prod.fst) ha
    have hperm_fst : (permAifl pi (aifl f (E.eqWord u2 ++ [(sigma, E.canon (k + 1))]))).map Prod.fst =
        (ifl f (E.eqWord u2 ++ [(sigma, E.canon (k + 1))])).map pi.toFun := by
      unfold permAifl
      rw [<- map_fst_aifl f (E.eqWord u2 ++ [(sigma, E.canon (k + 1))]), List.map_map, List.map_map]
      rfl
    rw [hperm_fst, map_fst_aifl] at hf
    have hmap_id : (ifl f (E.eqWord u2 ++ [(sigma, E.canon (k + 1))])).map pi.toFun =
        ifl f (E.eqWord u2 ++ [(sigma, E.canon (k + 1))]) := by
      have hid : forall z, LMem z (ifl f (E.eqWord u2 ++ [(sigma, E.canon (k + 1))])) ->
          pi.toFun z = z := by
        intro z hz
        rw [ifl_append_singleton] at hz
        simp only [LMem] at hz
        by_cases hc : decide (Influencing f (E.canon (k + 1))
            (E.eqWord u2 ++ [(sigma, E.canon (k + 1))])) = true
        . simp only [hc, ite_true, List.mem_cons, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true'] at hz
          rcases hz with rfl | hz'
          . exact hpi_d
          . exact hfix z hz'.1
        . simp only [hc, Bool.false_eq_true, ite_false, List.mem_filter] at hz
          exact hfix z hz.1
      simpa using List.map_congr_left (g := id) hid
    rw [hmap_id] at hf
    exact hf.symm

/-- Extending equalized `EquivF`-equivalent prefixes with `(sigma, E.canon 0)`
    preserves both `EquivF` and `ifl` verbatim. -/
theorem equivF_append_canon_zero {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2)
    (sigma : Sigma) :
    EquivF f (E.eqWord u1 ++ [(sigma, E.canon 0)]) (E.eqWord u2 ++ [(sigma, E.canon 0)]) /\
      ifl f (E.eqWord u1 ++ [(sigma, E.canon 0)]) =
        ifl f (E.eqWord u2 ++ [(sigma, E.canon 0)]) := by
  have heq_ifl : ifl f (E.eqWord u1) = ifl f (E.eqWord u2) :=
    eqWord_ifl_eq_of_equivF hinv E heq
  have h12 : EquivF f (E.eqWord u1) (E.eqWord u2) :=
    (lemma8_equivF_equivalence hinv).trans (eqWord_equivF f E u1)
      ((lemma8_equivF_equivalence hinv).trans heq ((lemma8_equivF_equivalence hinv).symm (eqWord_equivF f E u2)))
  have hc0_1 : Not (Influencing f (E.canon 0) (E.eqWord u1)) :=
    fun h => canon0_not_mem_ifl hinv E u1 (mem_ifl_of_influencing hinv hn h)
  have hc0_2 : Not (Influencing f (E.canon 0) (E.eqWord u2)) :=
    fun h => canon0_not_mem_ifl hinv E u2 (mem_ifl_of_influencing hinv hn h)
  constructor
  . exact lemma11_part2 hinv hn h12 hc0_1 hc0_2
  . cases h12 with | intro pi hpi =>
    have hfix := equivF_eqWord_witness_fixes_ifl hinv E heq hpi.2.1
    let avoid := dataVals (E.eqWord u1) ++ dataVals (E.eqWord u2) ++
      (dataVals (E.eqWord u2)).map pi.toFun ++ ifl f (E.eqWord u2) ++ [E.canon 0]
    let e_fresh := Infinite.fresh avoid
    have hnot : Not (LMem e_fresh avoid) := Infinite.fresh_not_mem _
    have hf1 : Not (LMem e_fresh (dataVals (E.eqWord u1))) :=
      fun h => hnot (by simp only [avoid, LMem, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hf2 : Not (LMem e_fresh (dataVals (E.eqWord u2))) :=
      fun h => hnot (by simp only [avoid, LMem, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hf2m : Not (LMem e_fresh ((dataVals (E.eqWord u2)).map pi.toFun)) :=
      fun h => hnot (by simp only [avoid, LMem, List.mem_append]; exact Or.inl (Or.inl (Or.inr h)))
    have hf_ifl : Not (LMem e_fresh (ifl f (E.eqWord u2))) :=
      fun h => hnot (by simp only [avoid, LMem, List.mem_append]; exact Or.inl (Or.inr h))
    have hf_c0 : Not (e_fresh = E.canon 0) :=
      fun h => hnot (by simp only [avoid, LMem, List.mem_append, List.mem_singleton]; exact Or.inr h)
    let x_pre := pi.symm.toFun e_fresh
    have hx_u2 : Not (LMem x_pre (dataVals (E.eqWord u2))) := by
      intro hx
      exact hf2m (List.mem_map.mpr (Exists.intro x_pre (And.intro hx (pi.right_inv e_fresh))))
    let rho := pi.comp (DataPerm.swap e_fresh x_pre)
    have hrho_u2 : permWord rho (E.eqWord u2) = permWord pi (E.eqWord u2) := by
      simp only [rho, <- permWord_comp]
      rw [permWord_eq_self_of_id_on (DataPerm.swap e_fresh x_pre) (E.eqWord u2) (fun d hd =>
        DataPerm.swap_other (fun h => hf2 (by rw [<- h]; exact hd)) (fun h => hx_u2 (by rw [<- h]; exact hd)))]
    have hrho_fr : rho.toFun e_fresh = e_fresh := by
      change pi.toFun ((DataPerm.swap e_fresh x_pre).toFun e_fresh) = e_fresh
      rw [DataPerm.swap_left]
      exact pi.right_inv e_fresh
    have hrhos_fr : rho.symm.toFun e_fresh = e_fresh := by
      calc rho.symm.toFun e_fresh = rho.symm.toFun (rho.toFun e_fresh) := by rw [hrho_fr]
        _ = e_fresh := rho.left_inv _
    have hrho_ifl : forall z, LMem z (ifl f (E.eqWord u2)) -> rho.toFun z = z := by
      intro z hz
      have hz_fr : Not (z = e_fresh) := fun h => hf_ifl (by rw [<- h]; exact hz)
      have hz_x : Not (z = x_pre) := by
        intro h
        have hpz : pi.toFun z = e_fresh := by rw [h]; exact pi.right_inv _
        rw [hfix z hz] at hpz
        exact hf_ifl (by rw [<- hpz]; exact hz)
      change pi.toFun ((DataPerm.swap e_fresh x_pre).toFun z) = z
      rw [DataPerm.swap_other hz_fr hz_x]
      exact hfix z hz
    have hpi1 := hpi.1; have hpi2 := hpi.2.1; have hpi3 := hpi.2.2
    rw [<- hrho_u2] at hpi1 hpi2 hpi3
    have h11 := lemma11_part1_with hinv hn hpi1 hpi2 hpi3 [(sigma, e_fresh)]
    have hpw_fr : permWord rho.symm [(sigma, e_fresh)] = [(sigma, e_fresh)] := by
      simp [permWord, hrhos_fr]
    rw [hpw_fr] at h11
    have ha := h11.2.1
    rw [lemma39_aifl_perm hinv] at ha
    have hf := congrArg (List.map Prod.fst) ha
    have hperm_fst : (permAifl rho (aifl f (E.eqWord u2 ++ [(sigma, e_fresh)]))).map Prod.fst =
        (ifl f (E.eqWord u2 ++ [(sigma, e_fresh)])).map rho.toFun := by
      unfold permAifl
      rw [<- map_fst_aifl f (E.eqWord u2 ++ [(sigma, e_fresh)]), List.map_map, List.map_map]
      rfl
    rw [hperm_fst, map_fst_aifl] at hf
    have hmap_id : (ifl f (E.eqWord u2 ++ [(sigma, e_fresh)])).map rho.toFun =
        ifl f (E.eqWord u2 ++ [(sigma, e_fresh)]) := by
      have hid : forall z, LMem z (ifl f (E.eqWord u2 ++ [(sigma, e_fresh)])) ->
          rho.toFun z = z := by
        intro z hz
        rw [ifl_append_singleton] at hz
        simp only [LMem] at hz
        by_cases hc : decide (Influencing f e_fresh (E.eqWord u2 ++ [(sigma, e_fresh)])) = true
        . simp only [hc, ite_true, List.mem_cons, List.mem_filter] at hz
          rcases hz with rfl | hz'
          . exact hrho_fr
          . exact hrho_ifl z hz'.1
        . simp only [hc, Bool.false_eq_true, ite_false, List.mem_filter] at hz
          exact hrho_ifl z hz.1
      simpa using List.map_congr_left (g := id) hid
    rw [hmap_id] at hf
    have hiff1 := append_non_infl_fresh_iff hinv hn sigma hc0_1 hf1
    have hiff2 := append_non_infl_fresh_iff hinv hn sigma hc0_2 hf2
    have hmem_fr : Influencing f e_fresh (E.eqWord u1 ++ [(sigma, e_fresh)]) <->
        Influencing f e_fresh (E.eqWord u2 ++ [(sigma, e_fresh)]) := by
      constructor
      . intro h
        have hm := mem_ifl_of_influencing hinv hn h
        rw [<- hf] at hm
        exact ((mem_ifl_iff ..).mp hm).2
      . intro h
        have hm := mem_ifl_of_influencing hinv hn h
        rw [hf] at hm
        exact ((mem_ifl_iff ..).mp hm).2
    have hmem_c0 : Influencing f (E.canon 0) (E.eqWord u1 ++ [(sigma, E.canon 0)]) <->
        Influencing f (E.canon 0) (E.eqWord u2 ++ [(sigma, E.canon 0)]) :=
      hiff1.1.trans (hmem_fr.trans hiff2.1.symm)
    have hmem_z : forall z, LMem z (ifl f (E.eqWord u2)) ->
        (Influencing f z (E.eqWord u1 ++ [(sigma, E.canon 0)]) <->
          Influencing f z (E.eqWord u2 ++ [(sigma, E.canon 0)])) := by
      intro z hz
      have hzc0 : Not (z = E.canon 0) := fun h => canon0_not_mem_ifl hinv E u2 (by rw [<- h]; exact hz)
      have hzfr : Not (z = e_fresh) := fun h => hf_ifl (by rw [<- h]; exact hz)
      have hmz : Influencing f z (E.eqWord u1 ++ [(sigma, e_fresh)]) <->
          Influencing f z (E.eqWord u2 ++ [(sigma, e_fresh)]) := by
        constructor
        . intro h
          have hm := mem_ifl_of_influencing hinv hn h
          rw [<- hf] at hm
          exact ((mem_ifl_iff ..).mp hm).2
        . intro h
          have hm := mem_ifl_of_influencing hinv hn h
          rw [hf] at hm
          exact ((mem_ifl_iff ..).mp hm).2
      exact (hiff1.2 z hzc0 hzfr).trans (hmz.trans (hiff2.2 z hzc0 hzfr).symm)
    rw [ifl_append_singleton, ifl_append_singleton]
    have hfilt : List.filter (fun z => !decide (z = E.canon 0) &&
          @decide (Influencing f z (E.eqWord u1 ++ [(sigma, E.canon 0)])) (Classical.propDecidable _))
          (ifl f (E.eqWord u1)) =
        List.filter (fun z => !decide (z = E.canon 0) &&
          @decide (Influencing f z (E.eqWord u2 ++ [(sigma, E.canon 0)])) (Classical.propDecidable _))
          (ifl f (E.eqWord u2)) := by
      rw [heq_ifl]
      refine List.filter_congr (fun z hz => ?_)
      by_cases hne : z = E.canon 0
      . simp [hne]
      . by_cases hinf : Influencing f z (E.eqWord u1 ++ [(sigma, E.canon 0)])
        . have hinf2 := (hmem_z z hz).mp hinf
          simp [hne, hinf, hinf2]
        . have hinf2 : Not (Influencing f z (E.eqWord u2 ++ [(sigma, E.canon 0)])) :=
            fun h => hinf ((hmem_z z hz).mpr h)
          simp [hne, hinf, hinf2]
    by_cases hc1 : Influencing f (E.canon 0) (E.eqWord u1 ++ [(sigma, E.canon 0)])
    . have hc2 := hmem_c0.mp hc1
      simp [hc1, hc2, hfilt]
    . have hc2 : Not (Influencing f (E.canon 0) (E.eqWord u2 ++ [(sigma, E.canon 0)])) :=
        fun h => hc1 (hmem_c0.mpr h)
      simp [hc1, hc2, hfilt]

/-- Combined extension wrapper: extending equalized `EquivF`-equivalent prefixes with any
    canonical datum preserves both `EquivF` and `ifl`. -/
theorem eqWord_ext_ifl_eq_of_equivF {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2)
    (sigma : Sigma) (tag : Option Nat)
    (htag : match tag with | some k => k < (ifl f (E.eqWord u1)).length | none => True) :
    let d := match tag with | some k => E.canon (k + 1) | none => E.canon 0
    EquivF f (E.eqWord u1 ++ [(sigma, d)]) (E.eqWord u2 ++ [(sigma, d)]) /\
      ifl f (E.eqWord u1 ++ [(sigma, d)]) = ifl f (E.eqWord u2 ++ [(sigma, d)]) := by
  cases tag with
  | some k => exact equivF_append_canon_succ hinv hn E heq sigma htag
  | none => exact equivF_append_canon_zero hinv hn E heq sigma

-- Helper: every atom in `xs` is either `.concrete` or `.abstract targetAbs`.
private def onlyConcreteOrAbs {Gamma D : Type} (targetAbs : AbsOrigin)
    (xs : List (FactoredAtom Gamma D)) : Prop :=
  forall a, LMem a xs -> match a with
    | .concrete _ _ _ => True
    | .abstract b => b = targetAbs

-- Helper: `collapseAbstract` preserves `onlyConcreteOrAbs targetAbs`.
private theorem onlyConcreteOrAbs_collapseAbstract {Gamma D : Type} (targetAbs : AbsOrigin) :
    forall xs : List (FactoredAtom Gamma D),
      onlyConcreteOrAbs targetAbs xs -> onlyConcreteOrAbs targetAbs (collapseAbstract xs)
  | [] => fun _ _ hm => by cases hm
  | x :: xs => fun h => by
      have hxt := onlyConcreteOrAbs_collapseAbstract targetAbs xs
        (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have hx0 := h x (List.mem_cons_self ..)
      simp only [collapseAbstract]
      cases x with
      | concrete g d o =>
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          . exact trivial
          . exact hxt a ha'
      | abstract b =>
          cases hc : collapseAbstract xs with
          | nil =>
              intro a ha; simp only [consCollapse, LMem, List.mem_singleton] at ha
              rw [ha]; exact hx0
          | cons y ys =>
              cases y with
              | concrete gy dy oy =>
                  intro a ha; simp only [consCollapse, LMem, List.mem_cons] at ha
                  rcases ha with rfl | ha'
                  . exact hx0
                  . exact hxt a (by rw [hc]; exact List.mem_cons.mpr ha')
              | abstract c =>
                  by_cases hbc : b = c
                  . intro a ha; simp only [consCollapse, hbc, ite_true] at ha
                    exact hxt a (by rw [hc]; exact ha)
                  . intro a ha; simp only [consCollapse, hbc, ite_false, LMem, List.mem_cons] at ha
                    rcases ha with rfl | ha'
                    . exact hx0
                    . exact hxt a (by rw [hc]; exact List.mem_cons.mpr ha')

-- Helper: `collapseAbstract (.abstract a :: xs)` always starts with `.abstract a`.
private theorem collapseAbstract_head_abs {Gamma D : Type} (a : AbsOrigin)
    (xs : List (FactoredAtom Gamma D)) :
    Exists fun ts => collapseAbstract (.abstract a :: xs) = .abstract a :: ts := by
  simp only [collapseAbstract]
  cases collapseAbstract xs with
  | nil => exact Exists.intro [] rfl
  | cons y ys =>
      cases y with
      | concrete _ _ _ => exact Exists.intro _ rfl
      | abstract b =>
          by_cases hab : a = b
          . subst hab; simp [consCollapse]
          . simp [consCollapse, hab]

-- Helper: mapping `h` commutes past `collapseAbstract` when `h` fixes `.abstract targetAbs`
-- and turns every `.concrete` atom into `.abstract b` (`b != targetAbs`).
private theorem collapseAbstract_map_keepAbs {Gamma D : Type} (targetAbs : AbsOrigin)
    (h : FactoredAtom Gamma D -> FactoredAtom Gamma D)
    (habs : h (.abstract targetAbs) = .abstract targetAbs)
    (hconc : forall g d o, Exists fun b => Not (b = targetAbs) /\ h (.concrete g d o) = .abstract b) :
    forall xs : List (FactoredAtom Gamma D), onlyConcreteOrAbs targetAbs xs ->
      collapseAbstract ((collapseAbstract xs).map h) = collapseAbstract (xs.map h)
  | [] => fun _ => rfl
  | x :: xs => fun hx => by
      have ih := collapseAbstract_map_keepAbs targetAbs h habs hconc xs
        (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      have hxt := onlyConcreteOrAbs_collapseAbstract targetAbs xs
        (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      have hx0 := hx x (List.mem_cons_self ..)
      simp only [collapseAbstract, List.map_cons]
      cases x with
      | concrete g d o =>
          simp only [consCollapse, List.map_cons]
          cases hconc g d o with | intro b hb =>
          change collapseAbstract (h (.concrete g d o) :: (collapseAbstract xs).map h) =
            consCollapse (h (.concrete g d o)) (collapseAbstract (xs.map h))
          rw [hb.2]
          simp only [collapseAbstract]
          rw [ih]
      | abstract a =>
          have ha_eq : a = targetAbs := hx0
          cases hc : collapseAbstract xs with
          | nil =>
              rw [ha_eq]
              simp only [consCollapse, List.map_cons, habs]
              simp only [hc, List.map_nil] at ih
              change collapseAbstract [.abstract targetAbs] =
                consCollapse (.abstract targetAbs) (collapseAbstract (xs.map h))
              rw [<- ih]; rfl
          | cons y ys =>
              have hy := hxt y (by rw [hc]; exact List.mem_cons_self ..)
              rw [ha_eq]
              cases y with
              | concrete gy dy oy =>
                  simp only [consCollapse, List.map_cons, habs]
                  rw [hc, List.map_cons] at ih
                  change consCollapse (.abstract targetAbs)
                    (collapseAbstract (h (.concrete gy dy oy) :: ys.map h)) =
                    consCollapse (.abstract targetAbs) (collapseAbstract (xs.map h))
                  rw [ih]
              | abstract b =>
                  have hb_eq : b = targetAbs := hy
                  rw [hb_eq]
                  simp only [consCollapse, ite_true]
                  rw [hc, List.map_cons, hb_eq, habs] at ih
                  cases collapseAbstract_head_abs targetAbs (ys.map h) with | intro ts hts =>
                  simp only [List.map_cons, habs]
                  rw [<- ih, hts]
                  simp

/-- `fOutL` equivalence on `(u1, v ++ w)` vs shifted `u2` forces `fOutAll` equality on
    `(u1, v, w)` and `(u2, v, w)`. -/
theorem lemma43_fOutAll_of_fOutL {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    {u1 u2 v w : Dataword Sigma D}
    (hL : fOutL f u1 (v ++ w) = fOutLz f ((u1.length : Int) - (u2.length : Int)) u2 (v ++ w)) :
    fOutAll f u1 v w = fOutAll f u2 v w := by
  let h1 : FactoredAtom Gamma D -> FactoredAtom Gamma D := fun a =>
    match a with
    | .concrete _ _ o => if o <= (u1.length : Int) + (v.length : Int) then .abstract .middle else .abstract .right
    | .abstract b => .abstract b
  let h2 : FactoredAtom Gamma D -> FactoredAtom Gamma D := fun a =>
    match a with
    | .concrete _ _ o => if o <= (u2.length : Int) + (v.length : Int) then .abstract .middle else .abstract .right
    | .abstract b => .abstract b
  have hk1 : onlyConcreteOrAbs .left
      ((f.run (u1 ++ (v ++ w))).map (maskAtom3 true false false u1.length 0)) := by
    intro a ha; cases List.mem_map.mp ha with | intro t ht =>
    rw [<- ht.2]; unfold maskAtom3
    by_cases hc : t.2.2 <= u1.length <;> simp [hc]
  have hk2 : onlyConcreteOrAbs .left
      ((f.run (u2 ++ (v ++ w))).map (maskAtom3 true false false u2.length 0)) := by
    intro a ha; cases List.mem_map.mp ha with | intro t ht =>
    rw [<- ht.2]; unfold maskAtom3
    by_cases hc : t.2.2 <= u2.length <;> simp [hc]
  have hc1 := collapseAbstract_map_keepAbs (Gamma := Gamma) (D := D) .left h1 rfl
    (fun g d o => by
      by_cases ho : o <= (u1.length : Int) + (v.length : Int)
      . exact Exists.intro .middle (And.intro (by decide) (by simp [h1, ho]))
      . exact Exists.intro .right (And.intro (by decide) (by simp [h1, ho]))) _ hk1
  have hc2 := collapseAbstract_map_keepAbs (Gamma := Gamma) (D := D) .left h2 rfl
    (fun g d o => by
      by_cases ho : o <= (u2.length : Int) + (v.length : Int)
      . exact Exists.intro .middle (And.intro (by decide) (by simp [h2, ho]))
      . exact Exists.intro .right (And.intro (by decide) (by simp [h2, ho]))) _ hk2
  have hshift_h : (fOutLz f ((u1.length : Int) - (u2.length : Int)) u2 (v ++ w)).map h1 =
      (fOutL f u2 (v ++ w)).map h2 := by
    unfold fOutLz shiftFactored; rw [List.map_map]
    refine List.map_congr_left (fun a _ => ?_)
    cases a with
    | abstract b => rfl
    | concrete g d o =>
        simp only [Function.comp_def, shiftAtom, h1, h2]
        by_cases ho : o <= (u2.length : Int) + (v.length : Int)
        . have ho1 : o + ((u1.length : Int) - (u2.length : Int)) <= (u1.length : Int) + (v.length : Int) := by omega
          simp [ho, ho1]
        . have ho1 : Not (o + ((u1.length : Int) - (u2.length : Int)) <=
              (u1.length : Int) + (v.length : Int)) := by omega
          simp [ho, ho1]
  have hl_eq : collapseAbstract ((fOutL f u1 (v ++ w)).map h1) =
      collapseAbstract ((fOutL f u2 (v ++ w)).map h2) := by
    rw [hL, hshift_h]
  have hm1 : fOutAll f u1 v w = collapseAbstract ((fOutL f u1 (v ++ w)).map h1) := by
    unfold fOutAll fOutL factorOut2 factorOut3
    rw [hc1, List.map_map]; congr 1; rw [List.append_assoc]
    refine List.map_congr_left (fun t _ => ?_)
    simp only [Function.comp_def, maskAtom3, h1]
    by_cases h_l : t.2.2 <= u1.length
    . simp [h_l]
    . by_cases h_lv : t.2.2 <= u1.length + v.length
      . have ho : (t.2.2 : Int) <= (u1.length : Int) + (v.length : Int) := by omega
        simp [h_l, h_lv, ho]
      . have ho : Not ((t.2.2 : Int) <= (u1.length : Int) + (v.length : Int)) := by omega
        simp [h_l, h_lv, ho]
  have hm2 : fOutAll f u2 v w = collapseAbstract ((fOutL f u2 (v ++ w)).map h2) := by
    unfold fOutAll fOutL factorOut2 factorOut3
    rw [hc2, List.map_map]; congr 1; rw [List.append_assoc]
    refine List.map_congr_left (fun t _ => ?_)
    simp only [Function.comp_def, maskAtom3, h2]
    by_cases h_l : t.2.2 <= u2.length
    . simp [h_l]
    . by_cases h_lv : t.2.2 <= u2.length + v.length
      . have ho : (t.2.2 : Int) <= (u2.length : Int) + (v.length : Int) := by omega
        simp [h_l, h_lv, ho]
      . have ho : Not ((t.2.2 : Int) <= (u2.length : Int) + (v.length : Int)) := by omega
        simp [h_l, h_lv, ho]
  rw [hm1, hm2, hl_eq]

/-- `fOutR` equality on `(u ++ v, v1)` vs `(u ++ v, v2)` forces `fOutAll` equality on
    `(u, v, v1)` and `(u, v, v2)`. -/
theorem lemma43_fOutAll_of_fOutR {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    {u v v1 v2 : Dataword Sigma D}
    (hR : fOutR f (u ++ v) v1 = fOutR f (u ++ v) v2) :
    fOutAll f u v v1 = fOutAll f u v v2 := by
  let h : FactoredAtom Gamma D -> FactoredAtom Gamma D := fun a =>
    match a with
    | .concrete _ _ o => if o <= (u.length : Int) then .abstract .left else .abstract .middle
    | .abstract b => .abstract b
  have mk_eq : forall w, fOutAll f u v w = collapseAbstract ((fOutR f (u ++ v) w).map h) := by
    intro w
    have hk : onlyConcreteOrAbs .right
        ((f.run ((u ++ v) ++ w)).map (maskAtom3 false false true (u ++ v).length 0)) := by
      intro a ha; cases List.mem_map.mp ha with | intro t ht =>
      rw [<- ht.2]; unfold maskAtom3
      simp only [List.length_append]
      by_cases hc : t.2.2 <= u.length + v.length <;> simp [hc]
    have hc := collapseAbstract_map_keepAbs (Gamma := Gamma) (D := D) .right h rfl
      (fun g d o => by
        by_cases ho : o <= (u.length : Int)
        . exact Exists.intro .left (And.intro (by decide) (by simp [h, ho]))
        . exact Exists.intro .middle (And.intro (by decide) (by simp [h, ho]))) _ hk
    unfold fOutAll fOutR factorOut2 factorOut3
    rw [hc, List.map_map]; congr 1; rw [List.append_assoc]
    refine List.map_congr_left (fun t _ => ?_)
    simp only [Function.comp_def, maskAtom3, h, List.length_append]
    by_cases h1 : t.2.2 <= u.length
    . have h12 : t.2.2 <= u.length + v.length := by omega
      have ho : (t.2.2 : Int) <= (u.length : Int) := by omega
      simp [h1, h12, ho]
    . by_cases h12 : t.2.2 <= u.length + v.length
      . have ho : Not ((t.2.2 : Int) <= (u.length : Int)) := by omega
        simp [h1, h12, ho]
      . simp [h1, h12]
  rw [mk_eq v1, mk_eq v2, hR]

/-- Return `some k` at the first index `k` where `d` appears in `xs`, or `none` if absent. -/
def findDatumIdx? {D : Type} [DecidableEq D] (d : D) : List D -> Option Nat
  | [] => none
  | x :: xs =>
      if x = d then some 0
      else match findDatumIdx? d xs with
      | none => none
      | some k => some (k + 1)

/-- `findDatumIdx? d xs = none` holds iff `d` is not in `xs`. -/
theorem findDatumIdx?_eq_none_iff {D : Type} [DecidableEq D] (d : D) :
    forall xs : List D, findDatumIdx? d xs = none <-> Not (LMem d xs)
  | [] => by simp [findDatumIdx?, LMem]
  | x :: xs => by
      have ih := findDatumIdx?_eq_none_iff d xs
      simp only [findDatumIdx?, LMem, List.mem_cons]
      by_cases hxd : x = d
      . simp [hxd]
      . simp only [hxd, ite_false]
        cases hrec : findDatumIdx? d xs with
        | none =>
            have hn : Not (LMem d xs) := ih.mp hrec
            exact iff_of_true rfl (fun h => by rcases h with rfl | hx; exact hxd rfl; exact hn hx)
        | some k =>
            have hm : Not (Not (LMem d xs)) := fun hn => by
              have := ih.mpr hn; rw [this] at hrec; cases hrec
            constructor
            . intro h; cases h
            . intro h; exact absurd (fun hx => h (Or.inr hx)) hm

/-- On a `Nodup` list `xs`, `findDatumIdx? d xs = some k` iff `k < xs.length` and `xs[k] = d`. -/
theorem findDatumIdx?_eq_some_iff {D : Type} [DecidableEq D] (d : D) :
    forall (xs : List D), xs.Nodup ->
      forall k : Nat, findDatumIdx? d xs = some k <-> Exists fun hk : k < xs.length => xs[k]'hk = d
  | [], _, k => by simp [findDatumIdx?]
  | x :: xs, hnd, k => by
      have hnd' := List.nodup_cons.mp hnd
      have ih := findDatumIdx?_eq_some_iff d xs hnd'.2
      simp only [findDatumIdx?]
      by_cases hxd : x = d
      . simp only [hxd, ite_true, Option.some.injEq]
        cases k with
        | zero => exact iff_of_true rfl (Exists.intro (Nat.zero_lt_succ _) rfl)
        | succ m =>
            constructor
            . intro h; cases h
            . intro h; cases h with | intro hk heq =>
              simp only [List.getElem_cons_succ] at heq
              exact absurd (by rw [hxd, <- heq]; exact List.getElem_mem _) hnd'.1
      . simp only [hxd, ite_false]
        cases k with
        | zero =>
            constructor
            . intro h
              cases hrec : findDatumIdx? d xs with
              | none => rw [hrec] at h; cases h
              | some _ => rw [hrec] at h; cases h
            . intro h; cases h with | intro hk heq => exact absurd heq hxd
        | succ m =>
            cases hrec : findDatumIdx? d xs with
            | none =>
                constructor
                . intro h; cases h
                . intro h; cases h with | intro hk heq =>
                  simp only [List.getElem_cons_succ] at heq
                  have hm := (ih m).mpr (Exists.intro (Nat.lt_of_succ_lt_succ hk) heq)
                  rw [hrec] at hm; cases hm
            | some j =>
                simp only [Option.some.injEq, Nat.succ.injEq]
                constructor
                . intro h; subst h
                  cases (ih j).mp hrec with | intro hj heq =>
                  exact Exists.intro (Nat.succ_lt_succ hj) heq
                . intro h; cases h with | intro hk heq =>
                  simp only [List.getElem_cons_succ] at heq
                  have hj := (ih m).mpr (Exists.intro (Nat.lt_of_succ_lt_succ hk) heq)
                  rw [hrec] at hj; exact Option.some.inj hj

/-- Canonical input datum associated with a slot/fresh tag (`some k -> E.canon (k + 1)`,
    `none -> E.canon 0`). -/
def canonTagDatum {Sigma Gamma D : Type} [DecidableEq D] {f : Transduction Sigma Gamma D}
    (E : EqualizingScheme f) : Option Nat -> D
  | some k => E.canon (k + 1)
  | none => E.canon 0

/-- Resolve a slot provenance reference (`none -> d`, `some j -> xs.getD j d`). -/
def resolveInflSlot {D : Type} (d : D) (xs : List D) : Option Nat -> D
  | none => d
  | some j => xs.getD j d

/-- `Definition 19` (`InflTracker`): finite deterministic transition table tracking the
    `EquivF`-class and ordered slot provenance list across single-letter prefix extensions. -/
structure InflTracker {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (E : EqualizingScheme f) (CF : ClassSystem (EquivF f)) where
  -- Next `EquivF`-class given `(current class, letter, influencing-slot tag)`.
  nextClass : Fin CF.reps.length -> Sigma -> Option Nat -> Fin CF.reps.length
  -- Next influencing list's slot provenance (`none` = current datum, `some j` = old slot `j`).
  nextSlots : Fin CF.reps.length -> Sigma -> Option Nat -> List (Option Nat)

/-- `Definition 19` correctness invariant: `T` tracks both `CF.repOf (u ++ [(sigma, d)])` and
    `ifl f (u ++ [(sigma, d)])` without duplication and within bounds for every `(u, sigma, d)`. -/
def TracksInfl {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} {E : EqualizingScheme f} {CF : ClassSystem (EquivF f)}
    (T : InflTracker f E CF) : Prop :=
  forall (u : Dataword Sigma D) (sigma : Sigma) (d : D),
    let c := CF.repOf u
    let tag := findDatumIdx? d (ifl f u)
    CF.repOf (u ++ [(sigma, d)]) = T.nextClass c sigma tag /\
    (T.nextSlots c sigma tag).map (resolveInflSlot d (ifl f u)) = ifl f (u ++ [(sigma, d)]) /\
    (forall j : Nat, LMem (some j) (T.nextSlots c sigma tag) -> j < (ifl f u).length) /\
    (T.nextSlots c sigma tag).Nodup

/-- Canonical `InflTracker` constructed from an equalizing scheme `E` and `ClassSystem (EquivF f)`. -/
noncomputable def canonicalInflTracker {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (E : EqualizingScheme f) (CF : ClassSystem (EquivF f)) :
    InflTracker f E CF where
  nextClass := fun c sigma tag =>
    CF.repOf (E.eqWord (CF.reps[c]) ++ [(sigma, canonTagDatum E tag)])
  nextSlots := fun c sigma tag =>
    let u_c := E.eqWord (CF.reps[c])
    let u'_c := u_c ++ [(sigma, canonTagDatum E tag)]
    (ifl f u'_c).map (fun z => findDatumIdx? z (ifl f u_c))

-- Classical boolean helpers for `@decide _ (Classical.propDecidable _)`.
private theorem decide_classical_true {P : Prop} (h : P) :
    @decide P (Classical.propDecidable P) = true := @decide_eq_true P (Classical.propDecidable P) h

private theorem decide_classical_false {P : Prop} (h : Not P) :
    @decide P (Classical.propDecidable P) = false := @decide_eq_false P (Classical.propDecidable P) h

-- Helper: single-step canonical transport used by both `TracksInfl` and `Lemma 20`.
private theorem extension_pi_spec {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) (CF : ClassSystem (EquivF f))
    (u : Dataword Sigma D) (sigma : Sigma) (d : D) :
    let u_rep := CF.reps[CF.repOf u]
    let u_c := E.eqWord u_rep
    let tag := findDatumIdx? d (ifl f u)
    let d_can := canonTagDatum E tag
    let pi : DataPerm D := match tag with
      | some _ => E.perm u
      | none => (DataPerm.swap (E.canon 0) ((E.perm u).toFun d)).comp (E.perm u)
    EquivF f (u ++ [(sigma, d)]) (u_c ++ [(sigma, d_can)]) /\
    (ifl f (u ++ [(sigma, d)])).map pi.toFun = ifl f (u_c ++ [(sigma, d_can)]) /\
    (forall j (hj : j < (ifl f u).length), pi.toFun ((ifl f u)[j]'hj) = E.canon (j + 1)) /\
    (tag = none -> pi.toFun d = E.canon 0) /\
    (forall w : Dataword Sigma D, fOutL f (permWord pi u) w = fOutL f (E.eqWord u) w) /\
    (forall c : D, Influencing f c (permWord pi u ++ [(sigma, d_can)]) ->
      LMem c ((ifl f u).map pi.toFun) \/ (tag = none /\ c = E.canon 0)) := by
  intro u_rep u_c tag d_can pi
  have heq_u : EquivF f u u_rep := CF.repOf_spec u
  have heq_u_len : (ifl f (E.eqWord u)).length = (ifl f u).length := by
    simp [EqualizingScheme.eqWord, ifl_perm hinv]
  cases htag : findDatumIdx? d (ifl f u) with
  | some k =>
      have hpi_eq : pi = E.perm u := by simp [pi, tag, htag]
      have hk_pair := (findDatumIdx?_eq_some_iff d (ifl f u) (nodup_ifl f u) k).mp htag
      have hk_lt : k < (ifl f u).length := hk_pair.1
      have hk_eq : (ifl f u)[k]'hk_lt = d := hk_pair.2
      have hk_u_eq : k < (ifl f (E.eqWord u)).length := by rw [heq_u_len]; exact hk_lt
      have hpi_d : pi.toFun d = E.canon (k + 1) := by
        rw [hpi_eq, <- hk_eq]; exact E.perm_ifl u k hk_lt
      have hpw : permWord (E.perm u) (u ++ [(sigma, d)]) =
          E.eqWord u ++ [(sigma, E.canon (k + 1))] := by
        simp [EqualizingScheme.eqWord, permWord, <- hpi_eq, hpi_d]
      have hcanon : d_can = E.canon (k + 1) := by simp [d_can, tag, htag, canonTagDatum]
      have hsucc := equivF_append_canon_succ hinv hn E heq_u sigma hk_u_eq
      rw [<- hcanon] at hsucc
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
      . have heqv_p := equivF_permWord (f := f) (E.perm u) (u ++ [(sigma, d)])
        rw [hpw, <- hcanon] at heqv_p
        exact (lemma8_equivF_equivalence hinv).trans heqv_p hsucc.1
      . rw [hpi_eq, <- ifl_perm hinv (E.perm u) (u ++ [(sigma, d)]), hpw, <- hcanon]
        exact hsucc.2
      . intro j hj; rw [hpi_eq]; exact E.perm_ifl u j hj
      . intro h; simp [tag, htag] at h
      . intro w; rw [hpi_eq]; rfl
      . intro c hc
        have hm := mem_ifl_of_influencing hinv hn hc
        rw [hpi_eq, hcanon] at hm
        rw [hpi_eq]
        change LMem c (ifl f (E.eqWord u ++ [(sigma, E.canon (k + 1))])) at hm
        rw [ifl_append_singleton] at hm
        have hperm_u : ifl f (E.eqWord u) = (ifl f u).map (E.perm u).toFun :=
          ifl_perm hinv (E.perm u) u
        simp only [LMem] at hm
        by_cases hdc : Influencing f (E.canon (k + 1)) (E.eqWord u ++ [(sigma, E.canon (k + 1))])
        . rw [decide_classical_true hdc] at hm
          simp only [ite_true, List.mem_cons, List.mem_filter] at hm
          rcases hm with rfl | hm'
          . exact Or.inl (by
              rw [hpi_eq] at hpi_d; rw [<- hpi_d]
              exact List.mem_map.mpr
                (Exists.intro d (And.intro (by rw [<- hk_eq]; exact List.getElem_mem hk_lt) rfl)))
          . exact Or.inl (by rw [<- hperm_u]; exact hm'.1)
        . rw [decide_classical_false hdc] at hm
          simp only [Bool.false_eq_true, ite_false, List.mem_filter] at hm
          exact Or.inl (by rw [<- hperm_u]; exact hm.1)
  | none =>
      let sw := DataPerm.swap (E.canon 0) ((E.perm u).toFun d)
      have hpi_eq : pi = sw.comp (E.perm u) := by simp [pi, tag, htag, sw]
      have hnot_mem : Not (LMem d (ifl f u)) := (findDatumIdx?_eq_none_iff d (ifl f u)).mp htag
      have hnd : Not (Influencing f d u) := fun h => hnot_mem (mem_ifl_of_influencing hinv hn h)
      have hcanon : d_can = E.canon 0 := by simp [d_can, tag, htag, canonTagDatum]
      have hc0_eq : Not (Influencing f (E.canon 0) (E.eqWord u)) :=
        fun h => canon0_not_mem_ifl hinv E u (mem_ifl_of_influencing hinv hn h)
      have heq_f1 : EquivF f (u ++ [(sigma, d)]) (E.eqWord u ++ [(sigma, E.canon 0)]) :=
        lemma11_part2 hinv hn ((lemma8_equivF_equivalence hinv).symm (eqWord_equivF f E u)) hnd hc0_eq
      have hzero := equivF_append_canon_zero hinv hn E heq_u sigma
      have hpi_d : pi.toFun d = E.canon 0 := by
        rw [hpi_eq]
        change sw.toFun ((E.perm u).toFun d) = E.canon 0
        exact DataPerm.swap_right _ _
      have hpi_ifl : forall j (hj : j < (ifl f u).length),
          pi.toFun ((ifl f u)[j]'hj) = E.canon (j + 1) := by
        intro j hj; rw [hpi_eq]
        change sw.toFun ((E.perm u).toFun ((ifl f u)[j]'hj)) = E.canon (j + 1)
        rw [E.perm_ifl u j hj]
        have hne_0 : Not (E.canon (j + 1) = E.canon 0) :=
          fun h => by have := E.canon_inj (j + 1) 0 h; omega
        have hne_d : Not (E.canon (j + 1) = (E.perm u).toFun d) := by
          intro h
          have hin : (E.perm u).toFun ((ifl f u)[j]'hj) = (E.perm u).toFun d := by
            rw [E.perm_ifl u j hj]; exact h
          have hmem : LMem d (ifl f u) := by
            rw [<- (E.perm u).toFun_inj hin]; exact List.getElem_mem hj
          exact hnot_mem hmem
        exact DataPerm.swap_other hne_0 hne_d
      have hpw_pi : permWord pi (u ++ [(sigma, d)]) =
          permWord sw (E.eqWord u) ++ [(sigma, E.canon 0)] := by
        rw [hpi_eq, permWord_append, <- permWord_comp]
        congr 1
        simp only [permWord, List.map_cons, List.map_nil]
        change [(sigma, sw.toFun ((E.perm u).toFun d))] = [(sigma, E.canon 0)]
        rw [DataPerm.swap_right]
      have hpw_u : permWord pi u = permWord sw (E.eqWord u) := by
        rw [hpi_eq, <- permWord_comp]; rfl
      have hneu : Not (Influencing f ((E.perm u).toFun d) (E.eqWord u)) := by
        intro h; exact hnd ((influencing_perm_iff hinv (E.perm u) d u).mp h)
      have hsw_fix : forall z : D, Influencing f z (E.eqWord u) -> sw.toFun z = z := by
        intro z hz
        have hzm := mem_ifl_of_influencing hinv hn hz
        cases List.getElem_of_mem hzm with | intro j hj =>
        have hzc : z = E.canon (j + 1) := by
          rw [<- hj.2]; exact eqWord_ifl_getElem hinv E u j hj.1
        have hne_0 : Not (z = E.canon 0) := fun h => by
          rw [h] at hzc; have := E.canon_inj 0 (j + 1) hzc; omega
        have hne_d : Not (z = (E.perm u).toFun d) := fun h => by
          rw [h] at hz; exact hneu hz
        exact DataPerm.swap_other hne_0 hne_d
      have hifl_eq_sw : ifl f (permWord sw (E.eqWord u)) = ifl f (E.eqWord u) := by
        rw [ifl_perm hinv]
        simpa using List.map_congr_left (g := id)
          (fun z hz => hsw_fix z ((mem_ifl_iff ..).mp hz).2)
      have hifl_sw : ifl f (permWord sw (E.eqWord u) ++ [(sigma, E.canon 0)]) =
          ifl f (E.eqWord u ++ [(sigma, E.canon 0)]) := by
        let avoid := dataVals (E.eqWord u) ++ dataVals (permWord sw (E.eqWord u)) ++
          ifl f (E.eqWord u) ++ [E.canon 0, (E.perm u).toFun d]
        let e_fresh := Infinite.fresh avoid
        have hnot := Infinite.fresh_not_mem avoid
        have hf_u : Not (LMem e_fresh (dataVals (E.eqWord u))) :=
          fun h => hnot (by simp only [avoid, LMem, List.mem_append]; exact Or.inl (Or.inl (Or.inl h)))
        have hf_sw : Not (LMem e_fresh (dataVals (permWord sw (E.eqWord u)))) :=
          fun h => hnot (by simp only [avoid, LMem, List.mem_append]; exact Or.inl (Or.inl (Or.inr h)))
        have hf_ifl : Not (LMem e_fresh (ifl f (E.eqWord u))) :=
          fun h => hnot (by simp only [avoid, LMem, List.mem_append]; exact Or.inl (Or.inr h))
        have hf_c0 : Not (e_fresh = E.canon 0) :=
          fun h => hnot (by change LMem e_fresh avoid; rw [h]; simp [avoid, LMem])
        have hf_ed : Not (e_fresh = (E.perm u).toFun d) :=
          fun h => hnot (by change LMem e_fresh avoid; rw [h]; simp [avoid, LMem])
        have hc0_sw : Not (Influencing f (E.canon 0) (permWord sw (E.eqWord u))) := by
          intro h
          have hm := (influencing_perm_iff hinv sw ((E.perm u).toFun d) (E.eqWord u)).mp
            (by simpa [sw, DataPerm.swap_right] using h)
          exact hneu hm
        have hiff1 := append_non_infl_fresh_iff hinv hn sigma hc0_eq hf_u
        have hiff2 := append_non_infl_fresh_iff hinv hn sigma hc0_sw hf_sw
        have hsw_pres := swap_non_infl_preserves_infl_append hinv hn sigma hc0_eq hneu hf_c0 hf_ed
        have hmem_c0 : Influencing f (E.canon 0) (permWord sw (E.eqWord u) ++ [(sigma, E.canon 0)]) <->
            Influencing f (E.canon 0) (E.eqWord u ++ [(sigma, E.canon 0)]) :=
          hiff2.1.trans ((hsw_pres e_fresh).trans hiff1.1.symm)
        have hmem_z : forall z, LMem z (ifl f (E.eqWord u)) ->
            (Influencing f z (permWord sw (E.eqWord u) ++ [(sigma, E.canon 0)]) <->
              Influencing f z (E.eqWord u ++ [(sigma, E.canon 0)])) := by
          intro z hz
          have hzc0 : Not (z = E.canon 0) := fun h => canon0_not_mem_ifl hinv E u (by rw [<- h]; exact hz)
          have hzfr : Not (z = e_fresh) := fun h => hf_ifl (by rw [<- h]; exact hz)
          exact (hiff2.2 z hzc0 hzfr).trans ((hsw_pres z).trans (hiff1.2 z hzc0 hzfr).symm)
        rw [ifl_append_singleton, ifl_append_singleton, hifl_eq_sw]
        have hfilt : List.filter (fun z => !decide (z = E.canon 0) &&
              @decide (Influencing f z (permWord sw (E.eqWord u) ++ [(sigma, E.canon 0)]))
                (Classical.propDecidable _)) (ifl f (E.eqWord u)) =
            List.filter (fun z => !decide (z = E.canon 0) &&
              @decide (Influencing f z (E.eqWord u ++ [(sigma, E.canon 0)]))
                (Classical.propDecidable _)) (ifl f (E.eqWord u)) := by
          refine List.filter_congr (fun z hz => ?_)
          by_cases hne : z = E.canon 0
          . simp [hne]
          . by_cases hinf : Influencing f z (permWord sw (E.eqWord u) ++ [(sigma, E.canon 0)])
            . have hinf2 := (hmem_z z hz).mp hinf; simp [hne, hinf, hinf2]
            . have hinf2 : Not (Influencing f z (E.eqWord u ++ [(sigma, E.canon 0)])) :=
                fun h => hinf ((hmem_z z hz).mpr h)
              simp [hne, hinf, hinf2]
        by_cases hc1 : Influencing f (E.canon 0) (permWord sw (E.eqWord u) ++ [(sigma, E.canon 0)])
        . have hc2 := hmem_c0.mp hc1; simp [hc1, hc2, hfilt]
        . have hc2 : Not (Influencing f (E.canon 0) (E.eqWord u ++ [(sigma, E.canon 0)])) :=
            fun h => hc1 (hmem_c0.mpr h)
          simp [hc1, hc2, hfilt]
      refine And.intro ?_ (And.intro ?_ (And.intro hpi_ifl (And.intro (fun _ => hpi_d) (And.intro ?_ ?_))))
      . rw [hcanon]; exact (lemma8_equivF_equivalence hinv).trans heq_f1 hzero.1
      . rw [<- ifl_perm hinv pi (u ++ [(sigma, d)]), hpw_pi, hifl_sw, hcanon]
        exact hzero.2
      . intro w; rw [hpw_u]; exact (lemma41_perm_non_infl hinv hn hsw_fix).1 w
      . intro c hc
        have hm := mem_ifl_of_influencing hinv hn hc
        rw [hpw_u, hcanon, ifl_append_singleton, hifl_eq_sw] at hm
        have hperm_pi_u : (ifl f u).map pi.toFun = ifl f (E.eqWord u) := by
          rw [<- hifl_eq_sw, <- hpw_u, ifl_perm hinv]
        rw [hperm_pi_u]
        simp only [LMem] at hm
        by_cases hdc : Influencing f (E.canon 0) (permWord sw (E.eqWord u) ++ [(sigma, E.canon 0)])
        . rw [decide_classical_true hdc] at hm
          simp only [ite_true, List.mem_cons, List.mem_filter] at hm
          rcases hm with rfl | hm'
          . exact Or.inr (And.intro htag rfl)
          . exact Or.inl hm'.1
        . rw [decide_classical_false hdc] at hm
          simp only [Bool.false_eq_true, ite_false, List.mem_filter] at hm
          exact Or.inl hm.1

/-- `Definition 19` existence: `canonicalInflTracker f E CF` satisfies `TracksInfl`. -/
theorem exists_tracksInfl {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) (CF : ClassSystem (EquivF f)) :
    Exists fun T : InflTracker f E CF => TracksInfl T := by
  refine Exists.intro (canonicalInflTracker f E CF) ?_
  intro u sigma d c tag
  let u_rep := CF.reps[c]
  let u_c := E.eqWord u_rep
  let d_can := canonTagDatum E tag
  let u'_c := u_c ++ [(sigma, d_can)]
  have hspec := extension_pi_spec hinv hn E CF u sigma d
  dsimp only at hspec
  let pi : DataPerm D := match tag with
    | some _ => E.perm u
    | none => (DataPerm.swap (E.canon 0) ((E.perm u).toFun d)).comp (E.perm u)
  have heq_u : EquivF f u u_rep := CF.repOf_spec u
  have heq_ifl_cu : ifl f u_c = ifl f (E.eqWord u) :=
    (eqWord_ifl_eq_of_equivF hinv E heq_u).symm
  have hlen_cu : (ifl f u_c).length = (ifl f u).length := by
    rw [heq_ifl_cu]; simp [EqualizingScheme.eqWord, ifl_perm hinv]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . exact (classSystem_repOf_eq_iff (lemma8_equivF_equivalence hinv) CF _ _).mpr hspec.1
  . simp only [canonicalInflTracker]
    change ((ifl f u'_c).map (fun z => findDatumIdx? z (ifl f u_c))).map (resolveInflSlot d (ifl f u)) =
      ifl f (u ++ [(sigma, d)])
    rw [<- hspec.2.1, List.map_map, List.map_map]
    simpa using List.map_congr_left (g := id) (fun x hx => by
      simp only [Function.comp_def]
      have hx_mem : (x = d /\ tag = none) \/ LMem x (ifl f u) := by
        rw [ifl_append_singleton] at hx
        by_cases hdx : Influencing f d (u ++ [(sigma, d)])
        . rw [decide_classical_true hdx] at hx
          simp only [ite_true, List.mem_cons, List.mem_filter] at hx
          rcases hx with rfl | hx'
          . cases htag : findDatumIdx? x (ifl f u) with
            | none => exact Or.inl (And.intro rfl htag)
            | some k =>
                have hk := (findDatumIdx?_eq_some_iff x (ifl f u) (nodup_ifl f u) k).mp htag
                exact Or.inr (by rw [<- hk.2]; exact List.getElem_mem hk.1)
          . exact Or.inr hx'.1
        . rw [decide_classical_false hdx] at hx
          simp only [Bool.false_eq_true, ite_false, List.mem_filter] at hx
          exact Or.inr hx.1
      cases hx_mem with
      | inl hxd =>
          cases hxd with | intro hxeq htag0 =>
          subst hxeq
          rw [hspec.2.2.2.1 htag0]
          have hc0 : findDatumIdx? (E.canon 0) (ifl f u_c) = none :=
            (findDatumIdx?_eq_none_iff (E.canon 0) (ifl f u_c)).mpr (canon0_not_mem_ifl hinv E u_rep)
          rw [hc0]; rfl
      | inr hxu =>
          cases List.getElem_of_mem hxu with | intro j hj =>
          have hpi_x : pi.toFun x = (ifl f u_c)[j]'(by rw [hlen_cu]; exact hj.1) := by
            rw [<- hj.2, hspec.2.2.1 j hj.1]
            exact (eqWord_ifl_getElem hinv E u_rep j (by rw [hlen_cu]; exact hj.1)).symm
          have hidx : findDatumIdx? (pi.toFun x) (ifl f u_c) = some j := by
            rw [hpi_x]
            exact (findDatumIdx?_eq_some_iff _ (ifl f u_c) (nodup_ifl f u_c) j).mpr
              (Exists.intro (by rw [hlen_cu]; exact hj.1) rfl)
          rw [hidx]
          simp only [resolveInflSlot, List.getD, List.getElem?_eq_getElem hj.1, Option.getD_some]
          exact hj.2)
  . intro j hj
    simp only [canonicalInflTracker, LMem, List.mem_map] at hj
    cases hj with | intro z hz =>
    have hj_lt := ((findDatumIdx?_eq_some_iff z (ifl f u_c) (nodup_ifl f u_c) j).mp hz.2).1
    rw [<- hlen_cu]; exact hj_lt
  . simp only [canonicalInflTracker]
    refine nodup_map_of_inj_on _ (ifl f u'_c) (nodup_ifl f u'_c) (fun z1 z2 hz1 hz2 heq_idx => ?_)
    cases hf1 : findDatumIdx? z1 (ifl f u_c) with
    | some j =>
        rw [hf1] at heq_idx
        have h1 := (findDatumIdx?_eq_some_iff z1 (ifl f u_c) (nodup_ifl f u_c) j).mp hf1
        have h2 := (findDatumIdx?_eq_some_iff z2 (ifl f u_c) (nodup_ifl f u_c) j).mp heq_idx.symm
        rw [<- h1.2, <- h2.2]
    | none =>
        rw [hf1] at heq_idx
        have hn1 : Not (LMem z1 (ifl f u_c)) := (findDatumIdx?_eq_none_iff z1 (ifl f u_c)).mp hf1
        have hn2 : Not (LMem z2 (ifl f u_c)) :=
          (findDatumIdx?_eq_none_iff z2 (ifl f u_c)).mp heq_idx.symm
        have only_dcan : forall z, LMem z (ifl f u'_c) -> Not (LMem z (ifl f u_c)) -> z = d_can := by
          intro z hzu hnz
          rw [ifl_append_singleton] at hzu
          simp only [LMem] at hzu
          by_cases hdz : Influencing f d_can u'_c
          . rw [decide_classical_true hdz] at hzu
            simp only [ite_true, List.mem_cons, List.mem_filter] at hzu
            rcases hzu with rfl | hzu'
            . rfl
            . exact False.elim (hnz hzu'.1)
          . rw [decide_classical_false hdz] at hzu
            simp only [Bool.false_eq_true, ite_false, List.mem_filter] at hzu
            exact False.elim (hnz hzu.1)
        exact (only_dcan z1 hz1 hn1).trans (only_dcan z2 hz2 hn2).symm

/-- Any two `EquivF`-equivalent prefixes extended by letters with equal `findDatumIdx?` tags
    yield `EquivF`-equivalent extended prefixes. -/
theorem tracksInfl_of_equivF {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    {E : EqualizingScheme f} {CF : ClassSystem (EquivF f)}
    {T : InflTracker f E CF} (hT : TracksInfl T)
    {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2)
    (sigma : Sigma) {d1 d2 : D}
    (htag : findDatumIdx? d1 (ifl f u1) = findDatumIdx? d2 (ifl f u2)) :
    EquivF f (u1 ++ [(sigma, d1)]) (u2 ++ [(sigma, d2)]) := by
  have hc : CF.repOf u1 = CF.repOf u2 :=
    (classSystem_repOf_eq_iff (lemma8_equivF_equivalence hinv) CF u1 u2).mpr heq
  have h1 := (hT u1 sigma d1).1
  have h2 := (hT u2 sigma d2).1
  have hrep : CF.repOf (u1 ++ [(sigma, d1)]) = CF.repOf (u2 ++ [(sigma, d2)]) := by
    rw [h1, h2, hc, htag]
  exact (classSystem_repOf_eq_iff (lemma8_equivF_equivalence hinv) CF _ _).mp hrep

/-- `permFactored pi` distributes cleanly through `concreteOriginBlocks` as `permOriginWord pi`. -/
theorem concreteOriginBlocks_permFactored {Gamma D : Type} (pi : DataPerm D)
    (xs : List (FactoredAtom Gamma D)) :
    concreteOriginBlocks (permFactored pi xs) =
      (concreteOriginBlocks xs).map (permOriginWord pi) := by
  have hblk : forall blk : List (FactoredAtom Gamma D),
      factoredToOriginWord (permFactored pi blk) = permOriginWord pi (factoredToOriginWord blk) := by
    intro blk
    induction blk with
    | nil => rfl
    | cons a as ih =>
        cases a with
        | abstract b =>
            simp only [factoredToOriginWord, permFactored, permFactoredAtom, List.map_cons,
              List.filterMap_cons]
            exact ih
        | concrete g d o =>
            simp only [factoredToOriginWord, permFactored, permFactoredAtom, List.map_cons,
              List.filterMap_cons]
            change (g, pi.toFun d, o.toNat) :: factoredToOriginWord (permFactored pi as) =
              permOriginWord pi ((g, d, o.toNat) :: factoredToOriginWord as)
            simp only [permOriginWord, List.map_cons]
            exact congrArg (List.cons _) ih
  unfold concreteOriginBlocks
  rw [concreteFactoredBlocks_permFactored, List.map_map, List.map_map]
  exact List.map_congr_left (fun blk _ => hblk blk)

/-- `Lemma 20` (Right-abstract part): `fOutR f u v` and its left concrete origin blocks factor
    through the `EquivSuffix` representative of `permWord (E.perm u) v`. -/
theorem lemma20_fOutR {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (E : EqualizingScheme f) (CS : ClassSystem (EquivSuffix f E))
    (u v : Dataword Sigma D) :
    let v_rep := CS.reps[CS.repOf (permWord (E.perm u) v)]
    fOutR f u v = permFactored (E.perm u).symm (fOutR f (E.eqWord u) v_rep) /\
    concreteOriginBlocks (fOutR f u v) =
      (concreteOriginBlocks (fOutR f (E.eqWord u) v_rep)).map (permOriginWord (E.perm u).symm) := by
  intro v_rep
  have hsuf : EquivSuffix f E (permWord (E.perm u) v) v_rep := CS.repOf_spec _
  have hr : fOutR f (E.eqWord u) (permWord (E.perm u) v) = fOutR f (E.eqWord u) v_rep := hsuf u
  have h38 := lemma38_fOutR_perm hinv (E.perm u).symm (E.eqWord u) (permWord (E.perm u) v)
  simp only [EqualizingScheme.eqWord, permWord_symm_apply] at h38
  have hmain : fOutR f u v = permFactored (E.perm u).symm (fOutR f (E.eqWord u) v_rep) := by
    rw [<- hr]; exact h38.symm
  exact And.intro hmain (by rw [hmain, concreteOriginBlocks_permFactored])

-- Helper: `PermInvariant f` leaves `fOutAll` unchanged under uniform data permutation.
private theorem fOutAll_perm {Sigma Gamma D : Type}
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (pi : DataPerm D) (u v w : Dataword Sigma D) :
    fOutAll f (permWord pi u) (permWord pi v) (permWord pi w) = fOutAll f u v w := by
  have h38 := lemma38_factorOut3_perm hinv pi true true true 0 u v w
  have hid_shift : forall xs : List (FactoredAtom Gamma D), shiftFactored 0 xs = xs := fun xs => by
    unfold shiftFactored
    simpa using List.map_congr_left (f := shiftAtom (Gamma := Gamma) (D := D) 0) (g := id)
      (fun a _ => by cases a with | concrete g d o => simp [shiftAtom] | abstract b => rfl)
  rw [hid_shift, hid_shift] at h38
  have hpf_id : permFactored pi (factorOut3 true true true u.length v.length (f.run (u ++ v ++ w))) =
      factorOut3 true true true u.length v.length (f.run (u ++ v ++ w)) :=
    permFactored_eq_self_of_id_on pi _ (fun g d o hm => by
      exfalso
      have hm0 := mem_of_mem_collapseAbstract hm
      cases List.mem_map.mp hm0 with | intro t ht =>
      have ht_eq := ht.2
      unfold maskAtom3 at ht_eq
      by_cases h1 : t.2.2 <= u.length
      . simp [h1] at ht_eq
      . by_cases h2 : t.2.2 <= u.length + v.length <;> simp [h1, h2] at ht_eq)
  rw [hpf_id] at h38
  exact h38.symm

-- Unified `Lemma 20` helper computing both `fOutMid` and `fOutAll` relative to `CF` and `CS`.
private theorem lemma20_mid_and_all_core {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) (CF : ClassSystem (EquivF f)) (CS : ClassSystem (EquivSuffix f E))
    (u : Dataword Sigma D) (sigma : Sigma) (d : D) (v : Dataword Sigma D) :
    let u_rep := CF.reps[CF.repOf u]
    let u_c := E.eqWord u_rep
    let tag := findDatumIdx? d (ifl f u)
    let d_can := canonTagDatum E tag
    let u' := u ++ [(sigma, d)]
    let u'_c := u_c ++ [(sigma, d_can)]
    let v_rep := CS.reps[CS.repOf (permWord (E.perm u') v)]
    let pi : DataPerm D := match tag with
      | some _ => E.perm u
      | none => (DataPerm.swap (E.canon 0) ((E.perm u).toFun d)).comp (E.perm u)
    fOutMid f u [(sigma, d)] v =
      permFactored pi.symm (shiftFactored ((u.length : Int) - (u_rep.length : Int))
        (fOutMid f u_c [(sigma, d_can)] (permWord (E.perm u'_c).symm v_rep))) /\
    fOutAll f u [(sigma, d)] v =
      fOutAll f u_c [(sigma, d_can)] (permWord (E.perm u'_c).symm v_rep) := by
  intro u_rep u_c tag d_can u' u'_c v_rep pi
  have hspec := extension_pi_spec hinv hn E CF u sigma d
  dsimp only at hspec
  have hpi_d_can : permWord pi [(sigma, d)] = [(sigma, d_can)] := by
    simp only [permWord, List.map_cons, List.map_nil]
    congr 2
    cases htag : tag with
    | some k =>
        have hk := (findDatumIdx?_eq_some_iff d (ifl f u) (nodup_ifl f u) k).mp htag
        rw [<- hk.2, hspec.2.2.1 k hk.1]; simp [d_can, htag, canonTagDatum]
    | none => rw [hspec.2.2.2.1 htag]; simp [d_can, htag, canonTagDatum]
  have hsuf : EquivSuffix f E (permWord (E.perm u') v) v_rep := CS.repOf_spec _
  let v_sub := permWord (E.perm u').symm v_rep
  have hR_sub : fOutR f u' v = fOutR f u' v_sub := by
    have hr := equivSuffix_fOutR_unequalized hinv E hsuf u'
    simpa [v_sub, permWord_symm_apply] using hr
  have hMid_sub : fOutMid f u [(sigma, d)] v = fOutMid f u [(sigma, d)] v_sub :=
    lemma43_part4 f hR_sub
  have hAll_sub : fOutAll f u [(sigma, d)] v = fOutAll f u [(sigma, d)] v_sub :=
    lemma43_fOutAll_of_fOutR f hR_sub
  let pi_1 := pi.comp (E.perm u').symm
  let pi_2 := (E.perm u'_c).symm
  let pi_sw := pi_2.comp pi_1.symm
  have hpi_12_v : permWord pi v_sub = permWord pi_1 v_rep := by
    simp [v_sub, pi_1, <- permWord_comp]
  have hpi_sw_map : permWord pi_sw (permWord pi_1 v_rep) = permWord pi_2 v_rep := by
    simp [pi_sw, <- permWord_comp]
  have hfix_U : forall c : D, Influencing f c (permWord pi u ++ [(sigma, d_can)]) ->
      (DataPerm.id (D := D)).toFun c = pi_sw.toFun c := by
    intro c hc
    have hpw_all : permWord pi u ++ [(sigma, d_can)] = permWord pi u' := by
      rw [<- hpi_d_can, <- permWord_append]
    rw [hpw_all] at hc
    have hm_pi := mem_ifl_of_influencing hinv hn hc
    rw [ifl_perm hinv pi u'] at hm_pi
    cases List.mem_map.mp hm_pi with | intro x hx =>
    cases List.getElem_of_mem hx.1 with | intro i hi =>
    have hc_u'_c : (ifl f u'_c)[i]'(by rw [<- hspec.2.1, List.length_map]; exact hi.1) = c := by
      have hm_eq := congrArg (fun xs : List D => xs[i]?) hspec.2.1
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hi.1),
        List.getElem?_eq_getElem (by rw [<- hspec.2.1, List.length_map]; exact hi.1)] at hm_eq
      have hget := Option.some.inj hm_eq
      rw [List.getElem_map] at hget
      rw [<- hget, hi.2, hx.2]
    have hpi1_i : pi_1.toFun (E.canon (i + 1)) = c := by
      change pi.toFun ((E.perm u').invFun (E.canon (i + 1))) = c
      have he1 : (E.perm u').invFun (E.canon (i + 1)) = (ifl f u')[i]'hi.1 := by
        rw [<- E.perm_ifl u' i hi.1]; exact (E.perm u').left_inv _
      rw [he1, hi.2, hx.2]
    have hpi1s_c : pi_1.symm.toFun c = E.canon (i + 1) := by
      rw [<- hpi1_i]; exact pi_1.left_inv _
    have hpi2_i : pi_2.toFun (E.canon (i + 1)) = c := by
      change (E.perm u'_c).invFun (E.canon (i + 1)) = c
      have he2 : (E.perm u'_c).invFun (E.canon (i + 1)) =
          (ifl f u'_c)[i]'(by rw [<- hspec.2.1, List.length_map]; exact hi.1) := by
        rw [<- E.perm_ifl u'_c i (by rw [<- hspec.2.1, List.length_map]; exact hi.1)]
        exact (E.perm u'_c).left_inv _
      rw [he2]; exact hc_u'_c
    change c = pi_2.toFun (pi_1.symm.toFun c)
    rw [hpi1s_c, hpi2_i]
  have hid_shift : forall xs : List (FactoredAtom Gamma D), shiftFactored 0 xs = xs := fun xs => by
    unfold shiftFactored
    simpa using List.map_congr_left (f := shiftAtom (Gamma := Gamma) (D := D) 0) (g := id)
      (fun a _ => by cases a with | concrete g d o => simp [shiftAtom] | abstract b => rfl)
  have heq_u : EquivF f u u_rep := CF.repOf_spec u
  constructor
  . rw [hMid_sub]
    have h38 := lemma38_fOutMidz_perm hinv pi 0 u [(sigma, d)] v_sub
    change permFactored pi (shiftFactored 0 (fOutMid f u [(sigma, d)] v_sub)) =
      shiftFactored 0 (fOutMid f (permWord pi u) (permWord pi [(sigma, d)]) (permWord pi v_sub)) at h38
    rw [hid_shift, hid_shift, hpi_d_can, hpi_12_v] at h38
    have h44 := lemma44_fOutMid_perm_pair hinv hn
      (u := permWord pi u) (v := [(sigma, d_can)]) (w := permWord pi_1 v_rep) hfix_U
    have hid_pf : permFactored (DataPerm.id (D := D))
        (fOutMid f (permWord pi u) [(sigma, d_can)] (permWord pi_1 v_rep)) =
        fOutMid f (permWord pi u) [(sigma, d_can)] (permWord pi_1 v_rep) :=
      permFactored_eq_self_of_id_on _ _ (fun _ _ _ _ => rfl)
    rw [hid_pf, permWord_id, permWord_id, hpi_sw_map] at h44
    have h43 : fOutMid f (permWord pi u) [(sigma, d_can)] (permWord pi_2 v_rep) =
        fOutMid f (E.eqWord u) [(sigma, d_can)] (permWord pi_2 v_rep) := by
      have hlen : ((permWord pi u).length : Int) - ((E.eqWord u).length : Int) = 0 := by
        simp [EqualizingScheme.eqWord, permWord_length]
      have hL := hspec.2.2.2.2.1 ([(sigma, d_can)] ++ permWord pi_2 v_rep)
      have h1 := lemma43_part1 f (u := [(sigma, d_can)]) (u1 := permWord pi u)
        (u2 := E.eqWord u) (v := permWord pi_2 v_rep)
      rw [hlen] at h1
      simpa [fOutLz, fOutMidz, hid_shift] using h1 (by simpa [fOutLz, hid_shift] using hL)
    have h47 := lemma47_equivF_eqWord_fOutMid hinv hn E heq_u [(sigma, d_can)] (permWord pi_2 v_rep)
    have hcomb : permFactored pi (fOutMid f u [(sigma, d)] v_sub) =
        shiftFactored ((u.length : Int) - (u_rep.length : Int))
          (fOutMid f u_c [(sigma, d_can)] (permWord pi_2 v_rep)) := by
      rw [h38, h44, h43, h47]; rfl
    have hback := congrArg (permFactored pi.symm) hcomb
    rw [permFactored_symm_apply] at hback
    exact hback
  . rw [hAll_sub]
    have hperm_all := fOutAll_perm hinv pi u [(sigma, d)] v_sub
    rw [hpi_d_can, hpi_12_v] at hperm_all
    have hR_sw : fOutR f (permWord pi u ++ [(sigma, d_can)]) (permWord pi_2 v_rep) =
        fOutR f (permWord pi u ++ [(sigma, d_can)]) (permWord pi_1 v_rep) := by
      rw [<- hpi_sw_map]
      exact lemma42_perm_non_vuln (fun c hc => (hfix_U c (Or.inr hc)).symm)
    have hAll_sw := lemma43_fOutAll_of_fOutR f hR_sw
    have hAll_u := lemma43_fOutAll_of_fOutL f (u1 := permWord pi u) (u2 := E.eqWord u)
      (v := [(sigma, d_can)]) (w := permWord pi_2 v_rep) (by
        have hlen : ((permWord pi u).length : Int) - ((E.eqWord u).length : Int) = 0 := by
          simp [EqualizingScheme.eqWord, permWord_length]
        rw [hlen]
        simpa [fOutLz, hid_shift] using hspec.2.2.2.2.1 ([(sigma, d_can)] ++ permWord pi_2 v_rep))
    have hL47 := lemma47_equivF_eqWord_fOutL hinv hn E heq_u ([(sigma, d_can)] ++ permWord pi_2 v_rep)
    have hlen1 : (E.eqWord u).length = u.length := permWord_length ..
    have hlen2 : u_c.length = u_rep.length := permWord_length ..
    have hAll_c := lemma43_fOutAll_of_fOutL f (u1 := E.eqWord u) (u2 := u_c)
      (v := [(sigma, d_can)]) (w := permWord pi_2 v_rep)
      (by rw [hlen1, hlen2]; exact hL47)
    rw [<- hperm_all, <- hAll_sw, hAll_u, hAll_c]

/-- `Lemma 20` (Middle-block part, influencing case): when `d = (ifl f u)[k]`, the middle output
    `f(u_bar | (sigma, d) | v_bar)` depends only on `(CF.repOf u, sigma, k, CS.repOf v_norm)` up
    to origin shift and `(E.perm u).symm`. -/
theorem lemma20_fOutMid_infl {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) (CF : ClassSystem (EquivF f)) (CS : ClassSystem (EquivSuffix f E))
    (u : Dataword Sigma D) (sigma : Sigma) {k : Nat} (hk : k < (ifl f u).length)
    (v : Dataword Sigma D) :
    let d := (ifl f u)[k]'hk
    let u_rep := CF.reps[CF.repOf u]
    let u_c := E.eqWord u_rep
    let u' := u ++ [(sigma, d)]
    let u'_c := u_c ++ [(sigma, E.canon (k + 1))]
    let v_rep := CS.reps[CS.repOf (permWord (E.perm u') v)]
    fOutMid f u [(sigma, d)] v =
      permFactored (E.perm u).symm (shiftFactored ((u.length : Int) - (u_rep.length : Int))
        (fOutMid f u_c [(sigma, E.canon (k + 1))] (permWord (E.perm u'_c).symm v_rep))) := by
  intro d u_rep u_c u' u'_c v_rep
  have htag : findDatumIdx? d (ifl f u) = some k :=
    (findDatumIdx?_eq_some_iff d (ifl f u) (nodup_ifl f u) k).mpr (Exists.intro hk rfl)
  have hcore := (lemma20_mid_and_all_core hinv hn E CF CS u sigma d v).1
  simpa only [htag, canonTagDatum] using hcore

/-- `Lemma 20` (Middle-block part, fresh case): when `Not (LMem d (ifl f u))`, the middle output
    `f(u_bar | (sigma, d) | v_bar)` factors through `(CF.repOf u, sigma, none, CS.repOf v_norm)`
    via `pi_u.symm` mapping `E.canon 0 -> d` and `E.canon (j + 1) -> (ifl f u)[j]`. -/
theorem lemma20_fOutMid_fresh {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) (CF : ClassSystem (EquivF f)) (CS : ClassSystem (EquivSuffix f E))
    (u : Dataword Sigma D) (sigma : Sigma) {d : D} (hnd : Not (LMem d (ifl f u)))
    (v : Dataword Sigma D) :
    let u_rep := CF.reps[CF.repOf u]
    let u_c := E.eqWord u_rep
    let u' := u ++ [(sigma, d)]
    let u'_c := u_c ++ [(sigma, E.canon 0)]
    let v_rep := CS.reps[CS.repOf (permWord (E.perm u') v)]
    let pi := (DataPerm.swap (E.canon 0) ((E.perm u).toFun d)).comp (E.perm u)
    fOutMid f u [(sigma, d)] v =
      permFactored pi.symm (shiftFactored ((u.length : Int) - (u_rep.length : Int))
        (fOutMid f u_c [(sigma, E.canon 0)] (permWord (E.perm u'_c).symm v_rep))) := by
  intro u_rep u_c u' u'_c v_rep pi
  have htag : findDatumIdx? d (ifl f u) = none :=
    (findDatumIdx?_eq_none_iff d (ifl f u)).mpr hnd
  have hcore := (lemma20_mid_and_all_core hinv hn E CF CS u sigma d v).1
  simpa only [htag, canonTagDatum] using hcore

/-- `Lemma 20` (All-abstract skeleton part): `fOutAll f u [(sigma, d)] v` and its
    `nonRightSkeleton` equal those of the canonical `(CF.repOf u, sigma, tag, CS.repOf v_norm)`. -/
theorem lemma20_fOutAll_eq {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) (CF : ClassSystem (EquivF f)) (CS : ClassSystem (EquivSuffix f E))
    (u : Dataword Sigma D) (sigma : Sigma) (d : D) (v : Dataword Sigma D) :
    let u_rep := CF.reps[CF.repOf u]
    let u_c := E.eqWord u_rep
    let tag := findDatumIdx? d (ifl f u)
    let d_can := canonTagDatum E tag
    let u' := u ++ [(sigma, d)]
    let u'_c := u_c ++ [(sigma, d_can)]
    let v_rep := CS.reps[CS.repOf (permWord (E.perm u') v)]
    fOutAll f u [(sigma, d)] v =
      fOutAll f u_c [(sigma, d_can)] (permWord (E.perm u'_c).symm v_rep) /\
    nonRightSkeleton (fOutAll f u [(sigma, d)] v) =
      nonRightSkeleton (fOutAll f u_c [(sigma, d_can)] (permWord (E.perm u'_c).symm v_rep)) := by
  have hall := (lemma20_mid_and_all_core hinv hn E CF CS u sigma d v).2
  exact And.intro hall (congrArg nonRightSkeleton hall)

end InfluencingTracking

end PNP.Praveen20
