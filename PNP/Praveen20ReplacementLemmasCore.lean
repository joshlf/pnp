/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20FactoredOutputsCore

/-!
# Replacement Stability, Permutation Invariance, and Congruence Extension (Praveen 2020)

Formalizes Sections 4.1-4.2 and Appendix A of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. Fresh-witness amplification (`memorable_fresh_witness`, `vulnerable_fresh_witness`) and
   safe-replacement invariance (`lemma51_memorable_iff`, `lemma51_vulnerable_iff`).
2. Permutation invariance on non-influencing values (`lemma41_perm_non_infl`,
   `lemma42_perm_non_vuln`, `lemma44_fOutMid_perm_pair`).
3. Single-symbol replacement stability (`lemma52_memorable_ext`, `lemma53_vulnerable_ext`),
   influencing-value extension lemmas (`lemma10_ext_memorable`, `lemma10_ext_vulnerable`,
   `ifl_append_singleton`), and suffix congruence preservation (`lemma11_part1`, `lemma11_part2`).
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 2: Replacement Stability, Permutation Invariance, and Congruence Extension -/

section ReplacementAndCongruenceConsequences

/-- Witness amplification for `Memorable`: obtain a fresh safe replacement avoiding `avoid`. -/
theorem memorable_fresh_witness {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    {d : D} {u : Dataword Sigma D} (hm : Memorable f d u) (avoid : List D) :
    Exists fun v : Dataword Sigma D =>
      Exists fun d' : D =>
        Not (LMem d' avoid) /\ Not (LMem d' (dataVals u)) /\ Not (d' = d) /\
        SafeReplacement d d' u /\ Not (fOutL f (substData d d' u) v = fOutL f u v) := by
  cases hm with | intro v hv =>
  cases hv with | intro d0 hd0 =>
  have hne0 : Not (d0 = d) := by
    intro heq; rw [heq, substData_self] at hd0; exact hd0.2 rfl
  have hmem_d : LMem d (dataVals u) := memorable_mem_dataVals (Exists.intro v (Exists.intro d0 hd0))
  have hnd0 : Not (LMem d0 (dataVals u)) := by
    rcases safeReplacement_iff.mp hd0.1 with h1 | h2 | h3
    . exact absurd h1 hne0
    . exact absurd hmem_d h2
    . exact h3
  let excl := d :: d0 :: avoid ++ dataVals u ++ dataVals v
  let d' := Infinite.fresh excl
  have hd'_not : Not (LMem d' excl) := Infinite.fresh_not_mem excl
  have hnd'_d : Not (d' = d) := fun h => hd'_not (by simp [excl, h])
  have hnd'_d0 : Not (d' = d0) := fun h => hd'_not (by simp [excl, h])
  have hnd'_av : Not (LMem d' avoid) := fun h => hd'_not (by simp [excl, h])
  have hnd'_u : Not (LMem d' (dataVals u)) := fun h => hd'_not (by simp [excl, h])
  let pi := DataPerm.swap d0 d'
  have hpi_u : permWord pi u = u := permWord_eq_self_of_id_on pi u (fun x hx =>
    DataPerm.swap_other (fun h => hnd0 (by rw [<- h]; exact hx))
      (fun h => hnd'_u (by rw [<- h]; exact hx)))
  have hpi_d : pi.toFun d = d := DataPerm.swap_other (fun h => hne0 h.symm) (fun h => hnd'_d h.symm)
  have hpi_sub : permWord pi (substData d d0 u) = substData d d' u := by
    rw [permWord_substData, hpi_u, hpi_d, DataPerm.swap_left]
  refine Exists.intro (permWord pi v) (Exists.intro d'
    (And.intro hnd'_av (And.intro hnd'_u (And.intro hnd'_d (And.intro (safeReplacement_of_not_mem hnd'_u) ?_)))))
  intro heq
  have heq' : fOutL f (permWord pi (substData d d0 u)) (permWord pi v) =
      fOutL f (permWord pi u) (permWord pi v) := by rw [hpi_sub, hpi_u]; exact heq
  have hL := lemma38_fOutLz_perm hinv pi 0 (substData d d0 u) v
  have hR := lemma38_fOutLz_perm hinv pi 0 u v
  simp only [fOutLz, shiftFactored_zero] at hL hR
  rw [<- hL, <- hR] at heq'
  have hc := congrArg (permFactored pi.symm) heq'
  simp only [permFactored_symm_apply] at hc
  exact hd0.2 hc

/-- Witness amplification for `Vulnerable`: obtain a fresh safe replacement avoiding `avoid`. -/
theorem vulnerable_fresh_witness {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (_hn : WithoutDataPeeking f)
    {d : D} {u : Dataword Sigma D} (hv : Vulnerable f d u) (avoid : List D) :
    Exists fun u' : Dataword Sigma D =>
      Exists fun v : Dataword Sigma D =>
        Exists fun d' : D =>
          Not (LMem d' avoid) /\ Not (LMem d' (dataVals (u ++ u' ++ v))) /\ Not (d' = d) /\
          Not (LMem d (dataVals u')) /\ SafeReplacement d d' (u ++ u' ++ v) /\
          Not (fOutR f (u ++ u') (substData d d' v) = fOutR f (u ++ u') v) := by
  cases hv with | intro u' hu' =>
  cases hu' with | intro v hv1 =>
  cases hv1 with | intro d0 hd0 =>
  have hne0 : Not (d0 = d) := by
    intro heq; rw [heq, substData_self] at hd0; exact hd0.2.2 rfl
  have hmem_v : LMem d (dataVals v) := by
    by_cases hm : LMem d (dataVals v)
    . exact hm
    . rw [substData_of_not_mem hm] at hd0; exact absurd rfl hd0.2.2
  have hnd0 : Not (LMem d0 (dataVals (u ++ u' ++ v))) := by
    rcases safeReplacement_iff.mp hd0.2.1 with h1 | h2 | h3
    . exact absurd h1 hne0
    . exfalso; apply h2
      simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr hmem_v
    . exact h3
  let excl := d :: d0 :: avoid ++ dataVals (u ++ u' ++ v)
  let d' := Infinite.fresh excl
  have hd'_not : Not (LMem d' excl) := Infinite.fresh_not_mem excl
  have hnd'_d : Not (d' = d) := fun h => hd'_not (by simp [excl, h])
  have hnd'_d0 : Not (d' = d0) := fun h => hd'_not (by simp [excl, h])
  have hnd'_av : Not (LMem d' avoid) := fun h => hd'_not (by
    simp only [LMem, excl, List.mem_cons, List.mem_append]
    exact Or.inl (Or.inr (Or.inr h)))
  have hnd'_w : Not (LMem d' (dataVals (u ++ u' ++ v))) := fun h => hd'_not (by
    simp only [LMem, excl, List.mem_cons, List.mem_append]
    exact Or.inr h)
  have hnd0_uu' : Not (LMem d0 (dataVals (u ++ u'))) := fun h => hnd0 (by
    simp only [LMem, dataVals, List.map_append, List.mem_append] at h
    simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h)
  have hnd0_v : Not (LMem d0 (dataVals v)) := fun h => hnd0 (by
    simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h)
  have hnd'_uu' : Not (LMem d' (dataVals (u ++ u'))) := fun h => hnd'_w (by
    simp only [LMem, dataVals, List.map_append, List.mem_append] at h
    simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h)
  have hnd'_v : Not (LMem d' (dataVals v)) := fun h => hnd'_w (by
    simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h)
  let pi := DataPerm.swap d0 d'
  have hpi_uu' : permWord pi (u ++ u') = u ++ u' := permWord_eq_self_of_id_on pi (u ++ u') (fun x hx =>
    DataPerm.swap_other (fun h => hnd0_uu' (by rw [<- h]; exact hx))
      (fun h => hnd'_uu' (by rw [<- h]; exact hx)))
  have hpi_v : permWord pi v = v := permWord_eq_self_of_id_on pi v (fun x hx =>
    DataPerm.swap_other (fun h => hnd0_v (by rw [<- h]; exact hx))
      (fun h => hnd'_v (by rw [<- h]; exact hx)))
  have hpi_d : pi.toFun d = d := DataPerm.swap_other (fun h => hne0 h.symm) (fun h => hnd'_d h.symm)
  have hpi_sub : permWord pi (substData d d0 v) = substData d d' v := by
    rw [permWord_substData, hpi_v, hpi_d, DataPerm.swap_left]
  refine Exists.intro u' (Exists.intro v (Exists.intro d'
    (And.intro hnd'_av (And.intro hnd'_w (And.intro hnd'_d (And.intro hd0.1
      (And.intro (safeReplacement_of_not_mem hnd'_w) ?_)))))))
  intro heq
  have heq' : fOutR f (permWord pi (u ++ u')) (permWord pi (substData d d0 v)) =
      fOutR f (permWord pi (u ++ u')) (permWord pi v) := by
    rw [hpi_uu', hpi_sub, hpi_v]; exact heq
  rw [<- lemma38_fOutR_perm hinv pi, <- lemma38_fOutR_perm hinv pi] at heq'
  have hc := congrArg (permFactored pi.symm) heq'
  simp only [permFactored_symm_apply] at hc
  exact hd0.2.2 hc

/-- Helper for Lemma 51: `Memorable` for `e != d` is preserved under safe replacement of `d` by `d'`. -/
private theorem memorable_subst_of_ne {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    {d d' e : D} {u : Dataword Sigma D} (hs : SafeReplacement d d' u)
    (hne : Not (e = d)) (hm : Memorable f e u) : Memorable f e (substData d d' u) := by
  by_cases heq : d' = d
  . rwa [heq, substData_self]
  . by_cases hmd : LMem d (dataVals u)
    . have hnd' : Not (LMem d' (dataVals u)) := by
        rcases safeReplacement_iff.mp hs with h1 | h2 | h3
        . exact absurd h1 heq
        . exact absurd hmd h2
        . exact h3
      have hme_u : LMem e (dataVals u) := memorable_mem_dataVals hm
      have hne_ed' : Not (e = d') := fun h => hnd' (by rw [<- h]; exact hme_u)
      cases memorable_fresh_witness hinv hm [d, d', e] with | intro v hv =>
      cases hv with | intro e1 he1 =>
      have hne1_d : Not (e1 = d) := fun h => he1.1 (by simp [h])
      have hne1_d' : Not (e1 = d') := fun h => he1.1 (by simp [h])
      let pi := DataPerm.swap d d'
      have hpi_u : permWord pi u = substData d d' u := permWord_swap_eq_substData hnd'
      have hpi_e : pi.toFun e = e := DataPerm.swap_other hne hne_ed'
      have hpi_e1 : pi.toFun e1 = e1 := DataPerm.swap_other hne1_d hne1_d'
      have hpi_sub : permWord pi (substData e e1 u) = substData e e1 (substData d d' u) := by
        rw [permWord_substData, hpi_u, hpi_e, hpi_e1]
      have hne1_sub : Not (LMem e1 (dataVals (substData d d' u))) := by
        intro hmem; simp only [LMem, dataVals, substData, List.map_map, List.mem_map] at hmem
        cases hmem with | intro p hp =>
        by_cases hpd : p.2 = d
        . simp only [Function.comp_def, hpd, ite_true] at hp; exact hne1_d' hp.2.symm
        . simp only [Function.comp_def, hpd, ite_false] at hp
          exact he1.2.1 (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2)))
      refine Exists.intro (permWord pi v) (Exists.intro e1
        (And.intro (safeReplacement_of_not_mem hne1_sub) ?_))
      intro hbad
      have hL' : fOutL f (permWord pi (substData e e1 u)) (permWord pi v) =
          fOutL f (permWord pi u) (permWord pi v) -> False := by
        intro hbad'
        have hL := lemma38_fOutLz_perm hinv pi 0 (substData e e1 u) v
        have hR := lemma38_fOutLz_perm hinv pi 0 u v
        simp only [fOutLz, shiftFactored_zero] at hL hR
        rw [<- hL, <- hR] at hbad'
        have hc := congrArg (permFactored pi.symm) hbad'
        simp only [permFactored_symm_apply] at hc
        exact he1.2.2.2.2 hc
      rw [hpi_sub, hpi_u] at hL'
      exact hL' hbad
    . rwa [substData_of_not_mem hmd]

/-- Helper for Lemma 51: `substData d d' (substData d' d u)` recovers `u` when `d'` is absent from `u`. -/
private theorem substData_swap_cancel {Sigma D : Type} [DecidableEq D] {d d' : D}
    {u : Dataword Sigma D} (hnd' : Not (LMem d' (dataVals u))) :
    substData d' d (substData d d' u) = u := by
  induction u with
  | nil => rfl
  | cons p u ih =>
      simp only [LMem, dataVals, List.map_cons, List.mem_cons] at hnd'
      have hpne : Not (p.2 = d') := fun h => hnd' (Or.inl h.symm)
      have hrec := ih (fun h => hnd' (Or.inr h))
      change (p.1, if (if p.2 = d then d' else p.2) = d' then d else (if p.2 = d then d' else p.2)) ::
        substData d' d (substData d d' u) = p :: u
      rw [hrec]
      by_cases hpd : p.2 = d
      . rw [hpd]; simp; exact Prod.ext rfl hpd.symm
      . simp [hpd, hpne]

/-- Helper: replacing `d` by `d'` then `d'` by `d''` equals directly replacing `d` by `d''` when
    `d'` does not occur in `u`. -/
private theorem substData_trans_fresh {Sigma D : Type} [DecidableEq D] {d d' d'' : D}
    (u : Dataword Sigma D) (hnd' : Not (LMem d' (dataVals u))) :
    substData d' d'' (substData d d' u) = substData d d'' u := by
  induction u with
  | nil => rfl
  | cons p u ih =>
      simp only [LMem, dataVals, List.map_cons, List.mem_cons] at hnd'
      have hpne : Not (p.2 = d') := fun h => hnd' (Or.inl h.symm)
      have hrec := ih (fun h => hnd' (Or.inr h))
      change (p.1, if (if p.2 = d then d' else p.2) = d' then d'' else
        (if p.2 = d then d' else p.2)) :: substData d' d'' (substData d d' u) =
        (p.1, if p.2 = d then d'' else p.2) :: substData d d'' u
      rw [hrec]
      by_cases hpd : p.2 = d
      . simp [hpd]
      . simp [hpd, hpne]

/-- Helper: replacing `d` by `d'` places `d'` in `dataVals (substData d d' u)` when `d` occurs in `u`. -/
private theorem mem_dataVals_substData_of_mem {Sigma D : Type} [DecidableEq D] {d d' : D}
    {u : Dataword Sigma D} (h : LMem d (dataVals u)) :
    LMem d' (dataVals (substData d d' u)) := by
  simp only [LMem, dataVals, List.mem_map] at h
  simp only [LMem, dataVals, List.mem_map]
  cases h with | intro p hp =>
  refine Exists.intro (p.1, d') (And.intro ?_ rfl)
  unfold substData
  refine List.mem_map.mpr (Exists.intro p (And.intro hp.1 ?_))
  simp only [hp.2, ite_true]

/-- Lemma 51 (Memorable): replacing a non-influencing value `d` by a safe replacement `d'` in `u`
    preserves `Memorable f e` for all `e`. -/
theorem lemma51_memorable_iff {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    {d d' e : D} {u : Dataword Sigma D}
    (hnot : Not (Influencing f d u)) (hs : SafeReplacement d d' u) :
    Memorable f e u <-> Memorable f e (substData d d' u) := by
  by_cases heq : d' = d
  . rw [heq, substData_self]
  . by_cases hmd : LMem d (dataVals u)
    . have hnd' : Not (LMem d' (dataVals u)) := by
        rcases safeReplacement_iff.mp hs with h1 | h2 | h3
        . exact absurd h1 heq
        . exact absurd hmd h2
        . exact h3
      by_cases hed : e = d
      . subst hed
        constructor
        . intro hm; exact absurd (Or.inl hm) hnot
        . intro hm; exact absurd (memorable_mem_dataVals hm) (not_mem_dataVals_substData heq u)
      . by_cases hed' : e = d'
        . constructor
          . intro hm; exact absurd (memorable_mem_dataVals hm) (by rw [hed']; exact hnd')
          . intro hm; rw [hed'] at hm; exfalso; apply hnot; refine Or.inl ?_
            cases memorable_fresh_witness hinv hm (d :: d' :: dataVals u) with | intro v hv =>
            cases hv with | intro d'' hd'' =>
            have hne_d'd'' : Not (d'' = d') := fun h => hd''.1 (by simp [h])
            have hnd''_u : Not (LMem d'' (dataVals u)) := fun h => hd''.1 (by simp [h])
            have hsub2 := substData_trans_fresh (d := d) (d' := d') (d'' := d'') u hnd'
            let pi := DataPerm.swap d d''
            have hpi_u : permWord pi (substData d d'' u) = u := by
              have hsw := permWord_swap_eq_substData (d := d) (d' := d'') hnd''_u
              have hidem := permWord_symm_apply pi u
              change permWord pi (permWord pi u) = u at hidem
              rw [hsw] at hidem; exact hidem
            have hpi_sub : permWord pi (substData d d' u) = substData d d' u := by
              refine permWord_eq_self_of_id_on pi _ (fun x hx => DataPerm.swap_other
                (fun h => by rw [h] at hx; exact not_mem_dataVals_substData heq u hx)
                (fun h => ?_))
              simp only [LMem, dataVals, substData, List.map_map, List.mem_map] at hx
              cases hx with | intro p hp =>
              by_cases hpd : p.2 = d
              . simp only [Function.comp_def, hpd, ite_true] at hp
                exact hne_d'd'' (h.symm.trans hp.2.symm)
              . simp only [Function.comp_def, hpd, ite_false] at hp
                exact hnd''_u (List.mem_map.mpr (Exists.intro p (And.intro hp.1 (hp.2.trans h))))
            refine Exists.intro (permWord pi v) (Exists.intro d' (And.intro hs ?_))
            intro hbad
            have hbad' : fOutL f (permWord pi (substData d d'' u)) (permWord pi v) =
                fOutL f (permWord pi (substData d d' u)) (permWord pi v) := by
              rw [hpi_u, hpi_sub]; exact hbad.symm
            have hL := lemma38_fOutLz_perm hinv pi 0 (substData d d'' u) v
            have hR := lemma38_fOutLz_perm hinv pi 0 (substData d d' u) v
            simp only [fOutLz, shiftFactored_zero] at hL hR
            rw [<- hL, <- hR] at hbad'
            have hc := congrArg (permFactored pi.symm) hbad'
            simp only [permFactored_symm_apply] at hc
            rw [<- hsub2] at hc
            exact hd''.2.2.2.2 hc
        . constructor
          . exact memorable_subst_of_ne hinv hs hed
          . intro hm
            have hs' : SafeReplacement d' d (substData d d' u) :=
              safeReplacement_of_not_mem (not_mem_dataVals_substData heq u)
            have hres := memorable_subst_of_ne hinv hs' hed' hm
            rwa [substData_swap_cancel hnd'] at hres
    . rw [substData_of_not_mem hmd]

/-- Helper for Lemma 51: `Vulnerable` for `e != d` is preserved under safe replacement of `d` by `d'`. -/
private theorem vulnerable_subst_of_ne {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {d d' e : D} {u : Dataword Sigma D} (hs : SafeReplacement d d' u)
    (hne : Not (e = d)) (hv : Vulnerable f e u) : Vulnerable f e (substData d d' u) := by
  by_cases heq : d' = d
  . rwa [heq, substData_self]
  . by_cases hmd : LMem d (dataVals u)
    . have hnd' : Not (LMem d' (dataVals u)) := by
        rcases safeReplacement_iff.mp hs with h1 | h2 | h3
        . exact absurd h1 heq
        . exact absurd hmd h2
        . exact h3
      have hme_u : LMem e (dataVals u) := lemma40_vulnerable_mem hinv hn hv
      have hne_ed' : Not (e = d') := fun h => hnd' (by rw [<- h]; exact hme_u)
      cases vulnerable_fresh_witness hinv hn hv [d, d', e] with | intro u' hu' =>
      cases hu' with | intro v hv1 =>
      cases hv1 with | intro e1 he1 =>
      have hne1_d : Not (e1 = d) := fun h => he1.1 (by simp [h])
      have hne1_d' : Not (e1 = d') := fun h => he1.1 (by simp [h])
      let pi := DataPerm.swap d d'
      have hpi_u : permWord pi u = substData d d' u := permWord_swap_eq_substData hnd'
      have hpi_e : pi.toFun e = e := DataPerm.swap_other hne hne_ed'
      have hpi_e1 : pi.toFun e1 = e1 := DataPerm.swap_other hne1_d hne1_d'
      have hne_piu' : Not (LMem e (dataVals (permWord pi u'))) := by
        rw [mem_dataVals_permWord]; simpa [pi, hpi_e] using he1.2.2.2.1
      have hne1_sub : Not (LMem e1 (dataVals (substData d d' u ++ permWord pi u' ++ permWord pi v))) := by
        intro hmem
        simp only [LMem, dataVals, List.map_append, List.mem_append] at hmem
        rcases hmem with (hm1 | hm2) | hm3
        . simp only [substData, List.map_map, List.mem_map] at hm1
          cases hm1 with | intro p hp =>
          by_cases hpd : p.2 = d
          . simp only [Function.comp_def, hpd, ite_true] at hp; exact hne1_d' hp.2.symm
          . simp only [Function.comp_def, hpd, ite_false] at hp
            exact he1.2.1 (by
              simp only [LMem, dataVals, List.map_append, List.mem_append]
              exact Or.inl (Or.inl (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2)))))
        . have hm2' : LMem e1 (dataVals (permWord pi u')) := hm2
          rw [mem_dataVals_permWord] at hm2'
          have hinv_e1 : pi.invFun e1 = e1 := by simp [pi, hpi_e1]
          rw [hinv_e1] at hm2'
          exact he1.2.1 (by
            simp only [LMem, dataVals, List.map_append, List.mem_append]
            exact Or.inl (Or.inr hm2'))
        . have hm3' : LMem e1 (dataVals (permWord pi v)) := hm3
          rw [mem_dataVals_permWord] at hm3'
          have hinv_e1 : pi.invFun e1 = e1 := by simp [pi, hpi_e1]
          rw [hinv_e1] at hm3'
          exact he1.2.1 (by
            simp only [LMem, dataVals, List.map_append, List.mem_append]
            exact Or.inr hm3')
      refine Exists.intro (permWord pi u') (Exists.intro (permWord pi v) (Exists.intro e1
        (And.intro hne_piu' (And.intro (safeReplacement_of_not_mem hne1_sub) ?_))))
      intro hbad
      have hbad' : fOutR f (permWord pi (u ++ u')) (permWord pi (substData e e1 v)) =
          fOutR f (permWord pi (u ++ u')) (permWord pi v) := by
        rw [permWord_append, hpi_u, permWord_substData, hpi_e, hpi_e1]; exact hbad
      rw [<- lemma38_fOutR_perm hinv pi, <- lemma38_fOutR_perm hinv pi] at hbad'
      have hc := congrArg (permFactored pi.symm) hbad'
      simp only [permFactored_symm_apply] at hc
      exact he1.2.2.2.2.2 hc
    . rwa [substData_of_not_mem hmd]

/-- Lemma 51 (Vulnerable): replacing a non-influencing value `d` by a safe replacement `d'` in `u`
    preserves `Vulnerable f e` for all `e`. -/
theorem lemma51_vulnerable_iff {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {d d' e : D} {u : Dataword Sigma D}
    (hnot : Not (Influencing f d u)) (hs : SafeReplacement d d' u) :
    Vulnerable f e u <-> Vulnerable f e (substData d d' u) := by
  by_cases heq : d' = d
  . rw [heq, substData_self]
  . by_cases hmd : LMem d (dataVals u)
    . have hnd' : Not (LMem d' (dataVals u)) := by
        rcases safeReplacement_iff.mp hs with h1 | h2 | h3
        . exact absurd h1 heq
        . exact absurd hmd h2
        . exact h3
      by_cases hed : e = d
      . subst hed
        constructor
        . intro hv; exact absurd (Or.inr hv) hnot
        . intro hv
          exact absurd (lemma40_vulnerable_mem hinv hn hv) (not_mem_dataVals_substData heq u)
      . by_cases hed' : e = d'
        . constructor
          . intro hv; exact absurd (lemma40_vulnerable_mem hinv hn hv) (by rw [hed']; exact hnd')
          . intro hv; rw [hed'] at hv; exfalso; apply hnot; refine Or.inr ?_
            cases vulnerable_fresh_witness hinv hn hv (d :: d' :: dataVals u) with | intro u' hu' =>
            cases hu' with | intro v hv1 =>
            cases hv1 with | intro d'' hd'' =>
            have hne_d'd'' : Not (d'' = d') := fun h => hd''.1 (by simp [h])
            have hnd''_u : Not (LMem d'' (dataVals u)) := fun h => hd''.1 (by simp [h])
            let pi := DataPerm.swap d d'
            have hpi_sub : permWord pi (substData d d' u) = u := by
              have hsw := permWord_swap_eq_substData (d := d) (d' := d') hnd'
              have hidem := permWord_symm_apply pi u
              change permWord pi (permWord pi u) = u at hidem
              rwa [hsw] at hidem
            have hpi_u' : Not (LMem d (dataVals (permWord pi u'))) := by
              rw [mem_dataVals_permWord]; simpa [pi] using hd''.2.2.2.1
            have hpi_sub_v : permWord pi (substData d' d'' v) = substData d d'' (permWord pi v) := by
              rw [permWord_substData, DataPerm.swap_right]
              congr 1; exact DataPerm.swap_other (fun h => hd''.1 (by simp [h])) hne_d'd''
            have hne_dd''_w : Not (LMem d'' (dataVals (u ++ permWord pi u' ++ permWord pi v))) := by
              intro hmem
              simp only [LMem, dataVals, List.map_append, List.mem_append] at hmem
              rcases hmem with (hm1 | hm2) | hm3
              . exact hnd''_u hm1
              . have hm2' : LMem d'' (dataVals (permWord pi u')) := hm2
                rw [mem_dataVals_permWord] at hm2'
                have hfix : pi.invFun d'' = d'' :=
                  DataPerm.swap_other (fun h => hd''.1 (by simp [h])) hne_d'd''
                rw [hfix] at hm2'
                exact hd''.2.1 (by
                  simp only [LMem, dataVals, List.map_append, List.mem_append]
                  exact Or.inl (Or.inr hm2'))
              . have hm3' : LMem d'' (dataVals (permWord pi v)) := hm3
                rw [mem_dataVals_permWord] at hm3'
                have hfix : pi.invFun d'' = d'' :=
                  DataPerm.swap_other (fun h => hd''.1 (by simp [h])) hne_d'd''
                rw [hfix] at hm3'
                exact hd''.2.1 (by
                  simp only [LMem, dataVals, List.map_append, List.mem_append]
                  exact Or.inr hm3')
            refine Exists.intro (permWord pi u') (Exists.intro (permWord pi v) (Exists.intro d''
              (And.intro hpi_u' (And.intro (safeReplacement_of_not_mem hne_dd''_w) ?_))))
            intro hbad
            have hbad' : fOutR f (permWord pi (substData d d' u ++ u')) (permWord pi (substData d' d'' v)) =
                fOutR f (permWord pi (substData d d' u ++ u')) (permWord pi v) := by
              rw [permWord_append, hpi_sub, hpi_sub_v]; exact hbad
            rw [<- lemma38_fOutR_perm hinv pi, <- lemma38_fOutR_perm hinv pi] at hbad'
            have hc := congrArg (permFactored pi.symm) hbad'
            simp only [permFactored_symm_apply] at hc
            exact hd''.2.2.2.2.2 hc
        . constructor
          . exact vulnerable_subst_of_ne hinv hn hs hed
          . intro hv
            have hs' : SafeReplacement d' d (substData d d' u) :=
              safeReplacement_of_not_mem (not_mem_dataVals_substData heq u)
            have hres := vulnerable_subst_of_ne hinv hn hs' hed' hv
            rwa [substData_swap_cancel hnd'] at hres
    . rw [substData_of_not_mem hmd]

/-- Apply a list of `(old, new)` replacements sequentially to a data word. -/
def substPairs {Sigma D : Type} [DecidableEq D] :
    List (Prod D D) -> Dataword Sigma D -> Dataword Sigma D
  | [], w => w
  | (a, b) :: rest, w => substPairs rest (substData a b w)

/-- Pointwise evaluation of a sequence of `(old, new)` replacements. -/
def applyPairs {D : Type} [DecidableEq D] : List (Prod D D) -> D -> D
  | [], d => d
  | (a, b) :: rest, d => applyPairs rest (if d = a then b else d)

/-- `substPairs` equals mapping `applyPairs` over the data word. -/
theorem substPairs_eq_map {Sigma D : Type} [DecidableEq D]
    (ps : List (Prod D D)) (w : Dataword Sigma D) :
    substPairs ps w = w.map (fun p => (p.1, applyPairs ps p.2)) := by
  induction ps generalizing w with
  | nil => simp [substPairs, applyPairs]
  | cons ab ps ih =>
      cases ab with | mk a b =>
      simp only [substPairs, substData, applyPairs, ih, List.map_map]; rfl

/-- `applyPairs (xs.zip ys)` fixes any element not in `xs`. -/
theorem applyPairs_not_mem {D : Type} [DecidableEq D] (xs ys : List D) {d : D}
    (h : Not (LMem d xs)) : applyPairs (xs.zip ys) d = d := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          have hne : Not (d = x) := fun heq => h (List.mem_cons.mpr (Or.inl heq))
          simp only [List.zip_cons_cons, applyPairs, hne, ite_false]
          exact ih ys (fun hm => h (List.mem_cons_of_mem _ hm))

/-- `applyPairs (xs.zip ys)` sends `xs[i]` to `ys[i]` when `xs.Nodup` and `xs` is disjoint from `ys`. -/
theorem applyPairs_getElem {D : Type} [DecidableEq D] (xs ys : List D)
    (hnd : xs.Nodup) (hlen : xs.length = ys.length)
    (hdisj : forall x y, LMem x xs -> LMem y ys -> Not (x = y))
    (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    applyPairs (xs.zip ys) (xs[i]'hx) = ys[i]'hy := by
  induction xs generalizing ys i with
  | nil => cases hx
  | cons x xs ih =>
      cases ys with
      | nil => cases hy
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hnd' := List.nodup_cons.mp hnd
          cases i with
          | zero =>
              simp only [List.zip_cons_cons, applyPairs, List.getElem_cons_zero, ite_true]
              exact applyPairs_not_mem xs ys (fun hm =>
                hdisj y y (List.mem_cons_of_mem _ hm) (List.mem_cons_self ..) rfl)
          | succ k =>
              have hk1 : k < xs.length := by simp at hx; omega
              have hk2 : k < ys.length := by simp at hy; omega
              have hne : Not (xs[k]'hk1 = x) := fun heq =>
                hnd'.1 (by rw [<- heq]; exact List.getElem_mem hk1)
              simp only [List.zip_cons_cons, applyPairs, List.getElem_cons_succ, hne, ite_false]
              exact ih ys hnd'.2 hlen
                (fun a b ha hb => hdisj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
                k hk1 hk2

/-- Helper: sequentially substituting fresh values for non-influencing keys preserves `fOutL`,
    `Memorable`, and `Vulnerable`. -/
private theorem substPairs_preserves_fOutL_and_infl {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (xs ys : List D) (w : Dataword Sigma D)
    (hndY : ys.Nodup) (hlen : xs.length = ys.length)
    (hfresh : forall y, LMem y ys -> Not (LMem y (dataVals w)))
    (hnoninfl : forall x, LMem x xs -> Not (Influencing f x w)) :
    (forall v, fOutL f (substPairs (xs.zip ys) w) v = fOutL f w v) /\
    (forall z, Memorable f z (substPairs (xs.zip ys) w) <-> Memorable f z w) /\
    (forall z, Vulnerable f z (substPairs (xs.zip ys) w) <-> Vulnerable f z w) := by
  induction xs generalizing ys w with
  | nil =>
      cases ys with
      | nil => exact And.intro (fun _ => rfl) (And.intro (fun _ => Iff.rfl) (fun _ => Iff.rfl))
      | cons _ _ => cases hlen
  | cons x xs ih =>
      cases ys with
      | nil => cases hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hndY' := List.nodup_cons.mp hndY
          have hny_w : Not (LMem y (dataVals w)) := hfresh y (List.mem_cons_self ..)
          have hsafe : SafeReplacement x y w := safeReplacement_of_not_mem hny_w
          have hnot_x : Not (Influencing f x w) := hnoninfl x (List.mem_cons_self ..)
          have hfOut : forall v, fOutL f (substData x y w) v = fOutL f w v := by
            intro v
            by_cases heq : fOutL f (substData x y w) v = fOutL f w v
            . exact heq
            . exact absurd (Or.inl (Exists.intro v (Exists.intro y (And.intro hsafe heq)))) hnot_x
          have hmem_iff : forall z, Memorable f z (substData x y w) <-> Memorable f z w := fun z =>
            (lemma51_memorable_iff hinv hnot_x hsafe).symm
          have hvuln_iff : forall z, Vulnerable f z (substData x y w) <-> Vulnerable f z w := fun z =>
            (lemma51_vulnerable_iff hinv hn hnot_x hsafe).symm
          have hfresh' : forall y', LMem y' ys -> Not (LMem y' (dataVals (substData x y w))) := by
            intro y' hy' hm
            have hne : Not (y' = y) := fun h => hndY'.1 (by rw [<- h]; exact hy')
            simp only [LMem, dataVals, substData, List.map_map, List.mem_map] at hm
            cases hm with | intro p hp =>
            by_cases hpx : p.2 = x
            . simp only [Function.comp_def, hpx, ite_true] at hp; exact hne hp.2.symm
            . simp only [Function.comp_def, hpx, ite_false] at hp
              exact hfresh y' (List.mem_cons_of_mem _ hy')
                (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2)))
          have hnoninfl' : forall x', LMem x' xs -> Not (Influencing f x' (substData x y w)) := by
            intro x' hx' hinf
            apply hnoninfl x' (List.mem_cons_of_mem _ hx')
            rcases hinf with hm | hv
            . exact Or.inl ((hmem_iff x').mp hm)
            . exact Or.inr ((hvuln_iff x').mp hv)
          have hrec := ih ys (substData x y w) hndY'.2 hlen hfresh' hnoninfl'
          refine And.intro (fun v => (hrec.1 v).trans (hfOut v))
            (And.intro (fun z => Iff.trans (hrec.2.1 z) (hmem_iff z))
              (fun z => Iff.trans (hrec.2.2 z) (hvuln_iff z)))

/-- Helper: injective maps preserve `List.Nodup`. -/
private theorem list_map_nodup_of_inj {a b : Type} (g : a -> b) (hg : forall x y, g x = g y -> x = y)
    {xs : List a} (h : xs.Nodup) : (xs.map g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      have hnd := List.nodup_cons.mp h
      refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (ih hnd.2))
      cases List.mem_map.mp hm with | intro b hb => exact hnd.1 (by rw [<- hg b a hb.2]; exact hb.1)

/-- Lemma 41: permuting non-`f`-influencing values in a prefix `u` preserves `f(u_bar | v)` and
    `aifl_f(u)`. -/
theorem lemma41_perm_non_infl {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {u : Dataword Sigma D} {pi : DataPerm D}
    (hfix : forall d, Influencing f d u -> pi.toFun d = d) :
    (forall v : Dataword Sigma D, fOutL f (permWord pi u) v = fOutL f u v) /\
      aifl f (permWord pi u) = aifl f u := by
  let ds := (uniqRevData u).filter (fun d => @decide (Not (Influencing f d u)) (Classical.propDecidable _))
  let avoid := dataVals u ++ (dataVals u).map pi.toFun
  let ds' := freshSeq ds.length avoid
  have hnd_ds : ds.Nodup := (nodup_uniqRevData u).filter _
  have hnd_ds' : ds'.Nodup := freshSeq_nodup ds.length avoid
  have hlen : ds.length = ds'.length := (freshSeq_length ds.length avoid).symm
  have hfresh1 : forall y, LMem y ds' -> Not (LMem y (dataVals u)) := fun y hy hm =>
    freshSeq_disjoint ds.length avoid y hy (by simp [LMem, avoid, hm])
  have hdisj1 : forall x y, LMem x ds -> LMem y ds' -> Not (x = y) := by
    intro x y hx hy heq
    have hxu : LMem x (dataVals u) := by
      simp only [LMem, ds, List.mem_filter, mem_uniqRevData] at hx; exact hx.1
    exact hfresh1 y hy (by rw [<- heq]; exact hxu)
  have hnoninfl1 : forall x, LMem x ds -> Not (Influencing f x u) := by
    intro x hx; simp only [LMem, ds, List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  have hst1 := substPairs_preserves_fOutL_and_infl hinv hn ds ds' u hnd_ds' hlen hfresh1 hnoninfl1
  let w' := substPairs (ds.zip ds') u
  let ds'' := ds.map pi.toFun
  have hnd_ds'' : ds''.Nodup := list_map_nodup_of_inj pi.toFun (fun _ _ h => pi.toFun_inj h) hnd_ds
  have hlen2 : ds'.length = ds''.length := by simp [ds'', hlen]
  have hfresh2 : forall y, LMem y ds'' -> Not (LMem y (dataVals w')) := by
    intro y hy hm
    cases List.mem_map.mp hy with | intro x hx =>
    have hx_ninf := hnoninfl1 x hx.1
    dsimp only [w'] at hm
    rw [substPairs_eq_map] at hm
    simp only [LMem, dataVals, List.map_map, List.mem_map] at hm
    cases hm with | intro p hp =>
    have hpu : LMem p.2 (dataVals u) := List.mem_map.mpr (Exists.intro p (And.intro hp.1 rfl))
    by_cases hpds : LMem p.2 ds
    . cases List.getElem_of_mem hpds with | intro k hk =>
      have hk' : k < ds'.length := by rw [<- hlen]; exact hk.1
      have hap : applyPairs (ds.zip ds') p.2 = ds'[k]'hk' := by
        rw [<- hk.2]; exact applyPairs_getElem ds ds' hnd_ds hlen hdisj1 k hk.1 hk'
      simp only [Function.comp_def] at hp
      rw [hap] at hp
      exact freshSeq_disjoint ds.length avoid (ds'[k]'hk') (List.getElem_mem hk')
        (by simp only [LMem, avoid, List.mem_append]; right; rw [hp.2, <- hx.2]
            exact List.mem_map.mpr (Exists.intro x (And.intro (by
              simp only [LMem, ds, List.mem_filter, mem_uniqRevData] at hx; exact hx.1.1) rfl)))
    . have hap := applyPairs_not_mem ds ds' hpds
      simp only [Function.comp_def] at hp
      rw [hap] at hp
      have hpinf : Influencing f p.2 u := by
        by_cases hif : Influencing f p.2 u
        . exact hif
        . exfalso; apply hpds
          simp only [LMem, ds, List.mem_filter, mem_uniqRevData, decide_eq_true_eq]
          exact And.intro hpu hif
      have hpi_p := hfix p.2 hpinf
      rw [hp.2, <- hx.2] at hpi_p
      exact hx_ninf (by rw [(pi.toFun_inj hpi_p).symm, hx.2, <- hp.2]; exact hpinf)
  have hdisj2 : forall x y, LMem x ds' -> LMem y ds'' -> Not (x = y) := by
    intro x y hx hy heq
    cases List.mem_map.mp hy with | intro z hz =>
    have hzu : LMem z (dataVals u) := by
      simp only [LMem, ds, List.mem_filter, mem_uniqRevData] at hz; exact hz.1.1
    exact freshSeq_disjoint ds.length avoid x hx (by
      simp only [LMem, avoid, List.mem_append]; right; rw [heq, <- hz.2]
      exact List.mem_map.mpr (Exists.intro z (And.intro hzu rfl)))
  have hnoninfl2 : forall x, LMem x ds' -> Not (Influencing f x w') := by
    intro x hx hinf
    rcases hinf with hm | hv
    . exact hfresh1 x hx (memorable_mem_dataVals ((hst1.2.1 x).mp hm))
    . exact hfresh1 x hx (lemma40_vulnerable_mem hinv hn ((hst1.2.2 x).mp hv))
  have hst2 := substPairs_preserves_fOutL_and_infl hinv hn ds' ds'' w' hnd_ds'' hlen2 hfresh2 hnoninfl2
  have hpi_eq : substPairs (ds'.zip ds'') w' = permWord pi u := by
    simp only [w', substPairs_eq_map, permWord, List.map_map]
    refine List.map_congr_left (fun p hp => ?_)
    have hpu : LMem p.2 (dataVals u) := List.mem_map.mpr (Exists.intro p (And.intro hp rfl))
    dsimp only [Function.comp_def]
    congr 1
    by_cases hpds : LMem p.2 ds
    . cases List.getElem_of_mem hpds with | intro k hk =>
      have hk' : k < ds'.length := by rw [<- hlen]; exact hk.1
      have hk'' : k < ds''.length := by rw [<- hlen2]; exact hk'
      have h1 : applyPairs (ds.zip ds') p.2 = ds'[k]'hk' := by
        rw [<- hk.2]; exact applyPairs_getElem ds ds' hnd_ds hlen hdisj1 k hk.1 hk'
      have h2 : applyPairs (ds'.zip ds'') (ds'[k]'hk') = ds''[k]'hk'' :=
        applyPairs_getElem ds' ds'' hnd_ds' hlen2 hdisj2 k hk' hk''
      rw [h1, h2]; simp only [ds'', List.getElem_map, hk.2]
    . have h1 := applyPairs_not_mem ds ds' hpds
      have hnp : Not (LMem p.2 ds') := fun hm => hfresh1 p.2 hm hpu
      have h2 := applyPairs_not_mem ds' ds'' hnp
      have hpinf : Influencing f p.2 u := by
        by_cases hif : Influencing f p.2 u
        . exact hif
        . exfalso; apply hpds
          simp only [LMem, ds, List.mem_filter, mem_uniqRevData, decide_eq_true_eq]
          exact And.intro hpu hif
      rw [h1, h2, hfix p.2 hpinf]
  rw [hpi_eq] at hst2
  refine And.intro (fun v => (hst2.1 v).trans (hst1.1 v)) ?_
  have hmem_pi : forall z, Memorable f z (permWord pi u) <-> Memorable f z u :=
    fun z => Iff.trans (hst2.2.1 z) (hst1.2.1 z)
  have hvuln_pi : forall z, Vulnerable f z (permWord pi u) <-> Vulnerable f z u :=
    fun z => Iff.trans (hst2.2.2 z) (hst1.2.2 z)
  have hifl_eq : ifl f (permWord pi u) = ifl f u := by
    unfold ifl
    rw [uniqRevData_perm pi u, List.filter_map]
    have hpred : (Function.comp (fun d => @decide (Influencing f d (permWord pi u)) (Classical.propDecidable _))
          pi.toFun) =
        (fun d => @decide (Influencing f d u) (Classical.propDecidable _)) := by
      funext d; simp only [Function.comp_def]
      by_cases hd : Influencing f d u
      . have hd' : Influencing f (pi.toFun d) (permWord pi u) := by
          rw [hfix d hd]
          rcases hd with hm | hv
          . exact Or.inl ((hmem_pi d).mpr hm)
          . exact Or.inr ((hvuln_pi d).mpr hv)
        rw [@decide_eq_true _ (Classical.propDecidable _) hd',
            @decide_eq_true _ (Classical.propDecidable _) hd]
      . have hd' : Not (Influencing f (pi.toFun d) (permWord pi u)) := by
          intro hinf
          have hinf_u : Influencing f (pi.toFun d) u := by
            rcases hinf with hm | hv
            . exact Or.inl ((hmem_pi _).mp hm)
            . exact Or.inr ((hvuln_pi _).mp hv)
          have heq_d : pi.toFun d = d := pi.toFun_inj (hfix (pi.toFun d) hinf_u)
          rw [heq_d] at hinf_u; exact hd hinf_u
        rw [@decide_eq_false _ (Classical.propDecidable _) hd',
            @decide_eq_false _ (Classical.propDecidable _) hd]
    rw [hpred]
    have hid : forall d, LMem d ((uniqRevData u).filter
        (fun d => @decide (Influencing f d u) (Classical.propDecidable _))) -> pi.toFun d = d := by
      intro d hd
      simp only [LMem, List.mem_filter, decide_eq_true_eq] at hd
      exact hfix d hd.2
    have hmap := List.map_congr_left hid
    rw [hmap]; exact List.map_id _
  unfold aifl; rw [hifl_eq]
  congr 1; funext d
  by_cases hm : Memorable f d u <;> by_cases hv : Vulnerable f d u
  . have hm' := (hmem_pi d).mpr hm
    have hv' := (hvuln_pi d).mpr hv
    simp [inflTypeOf, hm, hv, hm', hv']
  . have hm' := (hmem_pi d).mpr hm
    have hv' : Not (Vulnerable f d (permWord pi u)) := fun h => hv ((hvuln_pi d).mp h)
    simp [inflTypeOf, hm, hv, hm', hv']
  . have hm' : Not (Memorable f d (permWord pi u)) := fun h => hm ((hmem_pi d).mp h)
    simp [inflTypeOf, hm, hm']
  . have hm' : Not (Memorable f d (permWord pi u)) := fun h => hm ((hmem_pi d).mp h)
    simp [inflTypeOf, hm, hm']

/-- Helper for Lemma 42: substituting fresh values for non-vulnerable values in `v` preserves `fOutR f u`. -/
private theorem substPairs_preserves_fOutR {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D}
    (xs ys : List D) (u v : Dataword Sigma D)
    (hndY : ys.Nodup) (hlen : xs.length = ys.length)
    (hfresh_u : forall y, LMem y ys -> Not (LMem y (dataVals u)))
    (hfresh_v : forall y, LMem y ys -> Not (LMem y (dataVals v)))
    (hnonvuln : forall x, LMem x xs -> Not (Vulnerable f x u)) :
    fOutR f u (substPairs (xs.zip ys) v) = fOutR f u v := by
  induction xs generalizing ys v with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => cases hlen
  | cons x xs ih =>
      cases ys with
      | nil => cases hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hndY' := List.nodup_cons.mp hndY
          have hny_u : Not (LMem y (dataVals u)) := hfresh_u y (List.mem_cons_self ..)
          have hny_v : Not (LMem y (dataVals v)) := hfresh_v y (List.mem_cons_self ..)
          have hsafe : SafeReplacement x y (u ++ [] ++ v) := safeReplacement_of_not_mem (by
            simp only [LMem, dataVals, List.map_append, List.mem_append]; intro hm
            rcases hm with (h1 | h2) | h3
            . exact hny_u h1
            . cases h2
            . exact hny_v h3)
          have hfR : fOutR f u (substData x y v) = fOutR f u v := by
            by_cases heq : fOutR f u (substData x y v) = fOutR f u v
            . exact heq
            . exact absurd (Exists.intro [] (Exists.intro v (Exists.intro y
                (And.intro (by simp [LMem, dataVals]) (And.intro hsafe (by simpa using heq))))))
                (hnonvuln x (List.mem_cons_self ..))
          have hfresh_v' : forall y', LMem y' ys -> Not (LMem y' (dataVals (substData x y v))) := by
            intro y' hy' hm
            have hne : Not (y' = y) := fun h => hndY'.1 (by rw [<- h]; exact hy')
            simp only [LMem, dataVals, substData, List.map_map, List.mem_map] at hm
            cases hm with | intro p hp =>
            by_cases hpx : p.2 = x
            . simp only [Function.comp_def, hpx, ite_true] at hp; exact hne hp.2.symm
            . simp only [Function.comp_def, hpx, ite_false] at hp
              exact hfresh_v y' (List.mem_cons_of_mem _ hy') (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2)))
          exact (ih ys (substData x y v) hndY'.2 hlen
            (fun y' hy' => hfresh_u y' (List.mem_cons_of_mem _ hy'))
            hfresh_v'
            (fun x' hx' => hnonvuln x' (List.mem_cons_of_mem _ hx'))).trans hfR

/-- Helper for Lemma 42: reversing fresh-to-target replacements of non-vulnerable values preserves `fOutR f u`. -/
private theorem substPairs_preserves_fOutR_rev {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D}
    (xs ys : List D) (u v : Dataword Sigma D)
    (hndY : ys.Nodup) (hlen : xs.length = ys.length)
    (hfreshX_u : forall x, LMem x xs -> Not (LMem x (dataVals u)))
    (hfreshY_v : forall y, LMem y ys -> Not (LMem y (dataVals v)))
    (hdisj : forall x y, LMem x xs -> LMem y ys -> Not (x = y))
    (hnonvulnY : forall y, LMem y ys -> Not (Vulnerable f y u)) :
    fOutR f u (substPairs (xs.zip ys) v) = fOutR f u v := by
  induction xs generalizing ys v with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => cases hlen
  | cons x xs ih =>
      cases ys with
      | nil => cases hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hndY' := List.nodup_cons.mp hndY
          have hnx_u : Not (LMem x (dataVals u)) := hfreshX_u x (List.mem_cons_self ..)
          have hny_v : Not (LMem y (dataVals v)) := hfreshY_v y (List.mem_cons_self ..)
          have hne_xy : Not (x = y) := hdisj x y (List.mem_cons_self ..) (List.mem_cons_self ..)
          have hnx_sub : Not (LMem x (dataVals (substData x y v))) :=
            not_mem_dataVals_substData (fun h => hne_xy h.symm) v
          have hsafe : SafeReplacement y x (u ++ [] ++ substData x y v) := safeReplacement_of_not_mem (by
            simp only [LMem, dataVals, List.map_append, List.mem_append]; intro hm
            rcases hm with (h1 | h2) | h3
            . exact hnx_u h1
            . cases h2
            . exact hnx_sub h3)
          have hstep : fOutR f u (substData x y v) = fOutR f u v := by
            by_cases heq : fOutR f u (substData x y v) = fOutR f u v
            . exact heq
            . exfalso; apply hnonvulnY y (List.mem_cons_self ..)
              refine Exists.intro [] (Exists.intro (substData x y v) (Exists.intro x
                (And.intro (by simp [LMem, dataVals]) (And.intro hsafe ?_))))
              rw [substData_swap_cancel hny_v]; simpa using (fun h => heq h.symm)
          have hfreshY_v' : forall y', LMem y' ys -> Not (LMem y' (dataVals (substData x y v))) := by
            intro y' hy' hm
            have hne : Not (y' = y) := fun h => hndY'.1 (by rw [<- h]; exact hy')
            simp only [LMem, dataVals, substData, List.map_map, List.mem_map] at hm
            cases hm with | intro p hp =>
            by_cases hpx : p.2 = x
            . simp only [Function.comp_def, hpx, ite_true] at hp; exact hne hp.2.symm
            . simp only [Function.comp_def, hpx, ite_false] at hp
              exact hfreshY_v y' (List.mem_cons_of_mem _ hy')
                (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2)))
          exact (ih ys (substData x y v) hndY'.2 hlen
            (fun x' hx' => hfreshX_u x' (List.mem_cons_of_mem _ hx'))
            hfreshY_v'
            (fun a b ha hb => hdisj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
            (fun y' hy' => hnonvulnY y' (List.mem_cons_of_mem _ hy'))).trans hstep

/-- Lemma 42: permuting values in a suffix `v` that are not `f`-vulnerable in `u` preserves
    `f(u | v_bar)`. -/
theorem lemma42_perm_non_vuln {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} {u v : Dataword Sigma D} {pi : DataPerm D}
    (hfix : forall d, Vulnerable f d u -> pi.toFun d = d) :
    fOutR f u (permWord pi v) = fOutR f u v := by
  let ds := (uniqRevData v).filter (fun d => @decide (Not (Vulnerable f d u)) (Classical.propDecidable _))
  let avoid := dataVals (u ++ v) ++ (dataVals v).map pi.toFun
  let ds' := freshSeq ds.length avoid
  have hnd_ds : ds.Nodup := (nodup_uniqRevData v).filter _
  have hnd_ds' : ds'.Nodup := freshSeq_nodup ds.length avoid
  have hlen : ds.length = ds'.length := (freshSeq_length ds.length avoid).symm
  have hfresh_u1 : forall y, LMem y ds' -> Not (LMem y (dataVals u)) := fun y hy hm =>
    freshSeq_disjoint ds.length avoid y hy (by
      simp only [LMem, avoid, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inl hm))
  have hfresh_v1 : forall y, LMem y ds' -> Not (LMem y (dataVals v)) := fun y hy hm =>
    freshSeq_disjoint ds.length avoid y hy (by
      simp only [LMem, avoid, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inr hm))
  have hdisj1 : forall x y, LMem x ds -> LMem y ds' -> Not (x = y) := by
    intro x y hx hy heq
    have hxv : LMem x (dataVals v) := by
      simp only [LMem, ds, List.mem_filter, mem_uniqRevData] at hx; exact hx.1
    exact hfresh_v1 y hy (by rw [<- heq]; exact hxv)
  have hnonvuln1 : forall x, LMem x ds -> Not (Vulnerable f x u) := by
    intro x hx; simp only [LMem, ds, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2
  have hst1 := substPairs_preserves_fOutR ds ds' u v hnd_ds' hlen hfresh_u1 hfresh_v1 hnonvuln1
  let w' := substPairs (ds.zip ds') v
  let ds'' := ds.map pi.toFun
  have hnd_ds'' : ds''.Nodup := list_map_nodup_of_inj pi.toFun (fun _ _ h => pi.toFun_inj h) hnd_ds
  have hlen2 : ds'.length = ds''.length := by simp [ds'', hlen]
  have hfresh_v2 : forall y, LMem y ds'' -> Not (LMem y (dataVals w')) := by
    intro y hy hm
    cases List.mem_map.mp hy with | intro x hx =>
    have hx_nv := hnonvuln1 x hx.1
    dsimp only [w'] at hm
    rw [substPairs_eq_map] at hm
    simp only [LMem, dataVals, List.map_map, List.mem_map] at hm
    cases hm with | intro p hp =>
    have hpv : LMem p.2 (dataVals v) := List.mem_map.mpr (Exists.intro p (And.intro hp.1 rfl))
    by_cases hpds : LMem p.2 ds
    . cases List.getElem_of_mem hpds with | intro k hk =>
      have hk' : k < ds'.length := by rw [<- hlen]; exact hk.1
      have hap : applyPairs (ds.zip ds') p.2 = ds'[k]'hk' := by
        rw [<- hk.2]; exact applyPairs_getElem ds ds' hnd_ds hlen hdisj1 k hk.1 hk'
      simp only [Function.comp_def] at hp; rw [hap] at hp
      exact freshSeq_disjoint ds.length avoid (ds'[k]'hk') (List.getElem_mem hk')
        (by simp only [LMem, avoid, List.mem_append]; right; rw [hp.2, <- hx.2]
            exact List.mem_map.mpr (Exists.intro x (And.intro (by
              simp only [LMem, ds, List.mem_filter, mem_uniqRevData] at hx; exact hx.1.1) rfl)))
    . have hap := applyPairs_not_mem ds ds' hpds
      simp only [Function.comp_def] at hp; rw [hap] at hp
      have hpv_u : Vulnerable f p.2 u := by
        by_cases hvu : Vulnerable f p.2 u
        . exact hvu
        . exfalso; apply hpds
          simp only [LMem, ds, List.mem_filter, mem_uniqRevData, decide_eq_true_eq]
          exact And.intro hpv hvu
      have hpi_p := hfix p.2 hpv_u
      rw [hp.2, <- hx.2] at hpi_p
      exact hx_nv (by rw [(pi.toFun_inj hpi_p).symm, hx.2, <- hp.2]; exact hpv_u)
  have hdisj2 : forall x y, LMem x ds' -> LMem y ds'' -> Not (x = y) := by
    intro x y hx hy heq
    cases List.mem_map.mp hy with | intro z hz =>
    have hzv : LMem z (dataVals v) := by
      simp only [LMem, ds, List.mem_filter, mem_uniqRevData] at hz; exact hz.1.1
    exact freshSeq_disjoint ds.length avoid x hx (by
      simp only [LMem, avoid, List.mem_append]; right; rw [heq, <- hz.2]
      exact List.mem_map.mpr (Exists.intro z (And.intro hzv rfl)))
  have hnonvulnY : forall y, LMem y ds'' -> Not (Vulnerable f y u) := by
    intro y hy hvu
    cases List.mem_map.mp hy with | intro x hx =>
    have hpi_y := hfix y hvu
    rw [<- hx.2] at hpi_y
    exact hnonvuln1 x hx.1 (by rw [<- pi.toFun_inj hpi_y, hx.2]; exact hvu)
  have hst2 := substPairs_preserves_fOutR_rev ds' ds'' u w' hnd_ds'' hlen2 hfresh_u1 hfresh_v2 hdisj2 hnonvulnY
  have hpi_eq : substPairs (ds'.zip ds'') w' = permWord pi v := by
    simp only [w', substPairs_eq_map, permWord, List.map_map]
    refine List.map_congr_left (fun p hp => ?_)
    have hpv : LMem p.2 (dataVals v) := List.mem_map.mpr (Exists.intro p (And.intro hp rfl))
    dsimp only [Function.comp_def]
    congr 1
    by_cases hpds : LMem p.2 ds
    . cases List.getElem_of_mem hpds with | intro k hk =>
      have hk' : k < ds'.length := by rw [<- hlen]; exact hk.1
      have hk'' : k < ds''.length := by rw [<- hlen2]; exact hk'
      have h1 : applyPairs (ds.zip ds') p.2 = ds'[k]'hk' := by
        rw [<- hk.2]; exact applyPairs_getElem ds ds' hnd_ds hlen hdisj1 k hk.1 hk'
      have h2 : applyPairs (ds'.zip ds'') (ds'[k]'hk') = ds''[k]'hk'' :=
        applyPairs_getElem ds' ds'' hnd_ds' hlen2 hdisj2 k hk' hk''
      rw [h1, h2]; simp only [ds'', List.getElem_map, hk.2]
    . have h1 := applyPairs_not_mem ds ds' hpds
      have hnp : Not (LMem p.2 ds') := fun hm => hfresh_v1 p.2 hm hpv
      have h2 := applyPairs_not_mem ds' ds'' hnp
      have hpv_u : Vulnerable f p.2 u := by
        by_cases hvu : Vulnerable f p.2 u
        . exact hvu
        . exfalso; apply hpds
          simp only [LMem, ds, List.mem_filter, mem_uniqRevData, decide_eq_true_eq]
          exact And.intro hpv hvu
      rw [h1, h2, hfix p.2 hpv_u]
  rw [hpi_eq] at hst2
  exact hst2.trans hst1

/-- Lemma 44: if `pi` and `pi'` agree on every `f`-influencing value of `u ++ v`, then
    `pi (f(u_bar | v | w_bar)) = f(pi(u)_bar | pi(v) | pi'(w)_bar)`. -/
theorem lemma44_fOutMid_perm_pair {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (_hn : WithoutDataPeeking f)
    {u v w : Dataword Sigma D} {pi pi' : DataPerm D}
    (hagree : forall d, Influencing f d (u ++ v) -> pi.toFun d = pi'.toFun d) :
    permFactored pi (fOutMid f u v w) =
      fOutMid f (permWord pi u) (permWord pi v) (permWord pi' w) := by
  have h1 := lemma38_fOutMidz_perm hinv pi 0 u v w
  simp only [fOutMidz, shiftFactored_zero] at h1
  let sigma := pi'.comp pi.symm
  have hsig_fix : forall d, Vulnerable f d (permWord pi u ++ permWord pi v) -> sigma.toFun d = d := by
    intro d hv
    rw [<- permWord_append] at hv
    have hinv_v : Vulnerable f (pi.invFun d) (u ++ v) := by
      rw [<- vulnerable_perm_iff hinv pi (pi.invFun d) (u ++ v)]
      simpa [pi.right_inv d] using hv
    have hag := hagree (pi.invFun d) (Or.inr hinv_v)
    change pi'.toFun (pi.symm.toFun d) = d
    change pi'.toFun (pi.invFun d) = d
    rw [<- hag, pi.right_inv d]
  have h2 := lemma42_perm_non_vuln (v := permWord pi w) hsig_fix
  have hcomp : permWord sigma (permWord pi w) = permWord pi' w := by
    rw [permWord_comp]
    unfold permWord
    refine List.map_congr_left (fun p _ => ?_)
    change (p.1, pi'.toFun (pi.invFun (pi.toFun p.2))) = (p.1, pi'.toFun p.2)
    rw [pi.left_inv p.2]
  rw [hcomp] at h2
  have h3 := lemma43_part4 f h2
  exact h1.trans h3.symm

/-- Helper for Lemma 53: replacing a non-influencing value `d` by a completely fresh `d'` in prefix `u`
    preserves `fOutR` equality on extensions `m` with suffixes `w1, w2`. -/
private theorem vulnerable_subst_prefix_preserve {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    {d d' : D} {u m w1 w2 : Dataword Sigma D}
    (hnot : Not (Influencing f d u)) (hs : SafeReplacement d d' u)
    (hnd'_m : Not (LMem d' (dataVals (m ++ w1 ++ w2)))) :
    fOutR f (substData d d' u ++ m) w1 = fOutR f (substData d d' u ++ m) w2 <->
      fOutR f (u ++ m) w1 = fOutR f (u ++ m) w2 := by
  by_cases heq : d' = d
  . rw [heq, substData_self]
  . by_cases hmd : LMem d (dataVals u)
    . have hnd'_u : Not (LMem d' (dataVals u)) := by
        rcases safeReplacement_iff.mp hs with h1 | h2 | h3
        . exact absurd h1 heq
        . exact absurd hmd h2
        . exact h3
      have hnd'_mw : forall w, Not (LMem d' (dataVals w)) ->
          Not (LMem d' (dataVals (u ++ [] ++ (m ++ w)))) := by
        intro w hnw hm
        simp only [LMem, dataVals, List.map_append, List.mem_append] at hm
        rcases hm with (h1 | h2) | (h3 | h4)
        . exact hnd'_u h1
        . cases h2
        . exact hnd'_m (by
            simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inl h3))
        . exact hnw h4
      have hnd'_w1 : Not (LMem d' (dataVals w1)) := fun h => hnd'_m (by
        simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inr h))
      have hnd'_w2 : Not (LMem d' (dataVals w2)) := fun h => hnd'_m (by
        simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h)
      have hnd'_m0 : Not (LMem d' (dataVals m)) := fun h => hnd'_m (by
        simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inl h))
      have hnd'_mw1 : Not (LMem d' (dataVals (m ++ w1))) := fun h => by
        simp only [LMem, dataVals, List.map_append, List.mem_append] at h
        rcases h with h | h; exact hnd'_m0 h; exact hnd'_w1 h
      have hnd'_mw2 : Not (LMem d' (dataVals (m ++ w2))) := fun h => by
        simp only [LMem, dataVals, List.map_append, List.mem_append] at h
        rcases h with h | h; exact hnd'_m0 h; exact hnd'_w2 h
      have hv_w1 : fOutR f u (substData d d' (m ++ w1)) = fOutR f u (m ++ w1) := by
        by_cases h : fOutR f u (substData d d' (m ++ w1)) = fOutR f u (m ++ w1)
        . exact h
        . exact absurd (Exists.intro [] (Exists.intro (m ++ w1) (Exists.intro d'
            (And.intro (by simp [LMem, dataVals]) (And.intro (safeReplacement_of_not_mem (hnd'_mw w1 hnd'_w1))
              (by simpa using h)))))) (fun hvu => hnot (Or.inr hvu))
      have hv_w2 : fOutR f u (substData d d' (m ++ w2)) = fOutR f u (m ++ w2) := by
        by_cases h : fOutR f u (substData d d' (m ++ w2)) = fOutR f u (m ++ w2)
        . exact h
        . exact absurd (Exists.intro [] (Exists.intro (m ++ w2) (Exists.intro d'
            (And.intro (by simp [LMem, dataVals]) (And.intro (safeReplacement_of_not_mem (hnd'_mw w2 hnd'_w2))
              (by simpa using h)))))) (fun hvu => hnot (Or.inr hvu))
      have hm_w1 : fOutL f (substData d d' u) (m ++ w1) = fOutL f u (m ++ w1) := by
        by_cases h : fOutL f (substData d d' u) (m ++ w1) = fOutL f u (m ++ w1)
        . exact h
        . exact absurd (Exists.intro (m ++ w1) (Exists.intro d' (And.intro hs h))) (fun hmu => hnot (Or.inl hmu))
      have hm_w2 : fOutL f (substData d d' u) (m ++ w2) = fOutL f u (m ++ w2) := by
        by_cases h : fOutL f (substData d d' u) (m ++ w2) = fOutL f u (m ++ w2)
        . exact h
        . exact absurd (Exists.intro (m ++ w2) (Exists.intro d' (And.intro hs h))) (fun hmu => hnot (Or.inl hmu))
      have hmid_w1 : fOutMid f (substData d d' u) m w1 = fOutMid f u m w1 := by
        have hlen : ((substData d d' u).length : Int) - (u.length : Int) = 0 := by simp [substData]
        have h1 := lemma43_part1 f (u1 := substData d d' u) (u2 := u) (u := m) (v := w1)
          (by rw [hlen]; simpa [fOutLz, shiftFactored_zero] using hm_w1)
        rwa [hlen, fOutMidz, shiftFactored_zero] at h1
      have hmid_w2 : fOutMid f (substData d d' u) m w2 = fOutMid f u m w2 := by
        have hlen : ((substData d d' u).length : Int) - (u.length : Int) = 0 := by simp [substData]
        have h1 := lemma43_part1 f (u1 := substData d d' u) (u2 := u) (u := m) (v := w2)
          (by rw [hlen]; simpa [fOutLz, shiftFactored_zero] using hm_w2)
        rwa [hlen, fOutMidz, shiftFactored_zero] at h1
      let pi := DataPerm.swap d d'
      have hpi_u : permWord pi u = substData d d' u := permWord_swap_eq_substData hnd'_u
      have hpi_sub : permWord pi (substData d d' u) = u := by
        have hid := permWord_symm_apply pi u
        change permWord pi (permWord pi u) = u at hid
        rwa [hpi_u] at hid
      have hpi_mw1 : permWord pi (m ++ w1) = substData d d' (m ++ w1) := permWord_swap_eq_substData hnd'_mw1
      have hpi_mw2 : permWord pi (m ++ w2) = substData d d' (m ++ w2) := permWord_swap_eq_substData hnd'_mw2
      constructor
      . intro h
        have hmid_sub := lemma43_part4 f h
        have hmid_u : fOutMid f u m w1 = fOutMid f u m w2 := by
          rw [<- hmid_w1, <- hmid_w2]; exact hmid_sub
        have hr_sub := lemma43_part3 f h
        have hr_pi := congrArg (permFactored pi) hr_sub
        rw [lemma38_fOutR_perm hinv pi, lemma38_fOutR_perm hinv pi, hpi_sub, hpi_mw1, hpi_mw2] at hr_pi
        have hr_u : fOutR f u (m ++ w1) = fOutR f u (m ++ w2) := by
          rw [<- hv_w1, <- hv_w2]; exact hr_pi
        exact lemma45_merge_right f hmid_u hr_u
      . intro h
        have hmid_u := lemma43_part4 f h
        have hmid_sub : fOutMid f (substData d d' u) m w1 = fOutMid f (substData d d' u) m w2 := by
          rw [hmid_w1, hmid_w2]; exact hmid_u
        have hr_u := lemma43_part3 f h
        have hr_sub_v : fOutR f u (substData d d' (m ++ w1)) = fOutR f u (substData d d' (m ++ w2)) := by
          rw [hv_w1, hv_w2]; exact hr_u
        have hr_pi := congrArg (permFactored pi) hr_sub_v
        rw [lemma38_fOutR_perm hinv pi, lemma38_fOutR_perm hinv pi, hpi_u, <- hpi_mw1, <- hpi_mw2] at hr_pi
        have hid1 := permWord_symm_apply pi (m ++ w1)
        have hid2 := permWord_symm_apply pi (m ++ w2)
        change permWord pi (permWord pi (m ++ w1)) = m ++ w1 at hid1
        change permWord pi (permWord pi (m ++ w2)) = m ++ w2 at hid2
        rw [hid1, hid2] at hr_pi
        exact lemma45_merge_right f hmid_sub hr_pi
    . rw [substData_of_not_mem hmd]

/-- Lemma 52: replacing a non-influencing value `d` of `u` by a safe replacement `d'` in `u ++ u'`
    preserves `Memorable f e` on `u ++ u'` for every `e`. -/
theorem lemma52_memorable_ext {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    {d d' e : D} {u u' : Dataword Sigma D}
    (hnot : Not (Influencing f d u)) (hs : SafeReplacement d d' (u ++ u')) :
    Memorable f e (u ++ u') <-> Memorable f e (substData d d' u ++ u') := by
  by_cases heq : d' = d
  . rw [heq, substData_self]
  . by_cases hmd : LMem d (dataVals u)
    . have hnd'_uu' : Not (LMem d' (dataVals (u ++ u'))) := by
        rcases safeReplacement_iff.mp hs with h1 | h2 | h3
        . exact absurd h1 heq
        . exact absurd (by simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl hmd) h2
        . exact h3
      have hnd'_u : Not (LMem d' (dataVals u)) := fun h => hnd'_uu' (by
        simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h)
      have hnd'_u' : Not (LMem d' (dataVals u')) := fun h => hnd'_uu' (by
        simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h)
      have hs_u : SafeReplacement d d' u := safeReplacement_of_not_mem hnd'_u
      have hkill : forall x, SafeReplacement d x u -> forall v1 : Dataword Sigma D,
          fOutL f (substData d x u ++ v1) = fOutL f (u ++ v1) := by
        intro x hx v1; funext w
        have hL : fOutL f (substData d x u) (v1 ++ w) = fOutL f u (v1 ++ w) := by
          by_cases h : fOutL f (substData d x u) (v1 ++ w) = fOutL f u (v1 ++ w)
          . exact h
          . exact absurd (Exists.intro (v1 ++ w) (Exists.intro x (And.intro hx h))) (fun hm => hnot (Or.inl hm))
        have hlen : ((substData d x u).length : Int) - (u.length : Int) = 0 := by simp [substData]
        have h2 := lemma43_part2 f (u1 := substData d x u) (u2 := u) (u := v1) (v := w)
          (by rw [hlen]; simpa [fOutLz, shiftFactored_zero] using hL)
        rwa [hlen, fOutLz, shiftFactored_zero] at h2
      by_cases hed : e = d
      . rw [hed]
        constructor
        . intro hm
          cases memorable_fresh_witness hinv hm (d :: d' :: dataVals (u ++ u')) with | intro v hv =>
          cases hv with | intro e' he' =>
          have hne_d'e' : Not (e' = d') := fun h => he'.1 (by
            simp only [LMem, List.mem_cons]; exact Or.inr (Or.inl h))
          have hne_e'uu' : Not (LMem e' (dataVals (u ++ u'))) := fun h => he'.1 (by
            simp only [LMem, List.mem_cons]; exact Or.inr (Or.inr h))
          have hne_e'u : Not (LMem e' (dataVals u)) := fun h => hne_e'uu' (by
            simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h)
          have hne_e'sub : Not (LMem e' (dataVals (substData d d' u ++ u'))) := by
            intro hmem
            simp only [LMem, dataVals, List.map_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            . simp only [substData, List.map_map, List.mem_map] at h1
              cases h1 with | intro p hp =>
              by_cases hpd : p.2 = d
              . simp only [Function.comp_def, hpd, ite_true] at hp; exact hne_d'e' hp.2.symm
              . simp only [Function.comp_def, hpd, ite_false] at hp
                exact hne_e'u (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2)))
            . exact hne_e'uu' (by
                simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h2)
          refine Exists.intro v (Exists.intro e' (And.intro (safeReplacement_of_not_mem hne_e'sub) ?_))
          have hsub_eq : substData d e' (substData d d' u ++ u') = substData d d' u ++ substData d e' u' := by
            rw [substData_append, substData_of_not_mem (not_mem_dataVals_substData heq u)]
          rw [hsub_eq]
          have h1 := congrFun (hkill d' hs_u (substData d e' u')) v
          have h2 := congrFun (hkill e' (safeReplacement_of_not_mem hne_e'u) (substData d e' u')) v
          have h3 := congrFun (hkill d' hs_u u') v
          rw [substData_append] at he'
          rw [h1, <- h2, h3]; exact he'.2.2.2.2
        . intro hm
          cases memorable_fresh_witness hinv hm (d :: d' :: dataVals (u ++ u')) with | intro v hv =>
          cases hv with | intro e' he' =>
          have hne_e'uu' : Not (LMem e' (dataVals (u ++ u'))) := fun h => he'.1 (by
            simp only [LMem, List.mem_cons]; exact Or.inr (Or.inr h))
          have hne_e'u : Not (LMem e' (dataVals u)) := fun h => hne_e'uu' (by
            simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h)
          refine Exists.intro v (Exists.intro e' (And.intro (safeReplacement_of_not_mem hne_e'uu') ?_))
          have hsub_eq : substData d e' (substData d d' u ++ u') = substData d d' u ++ substData d e' u' := by
            rw [substData_append, substData_of_not_mem (not_mem_dataVals_substData heq u)]
          rw [hsub_eq] at he'
          have h1 := congrFun (hkill d' hs_u (substData d e' u')) v
          have h2 := congrFun (hkill e' (safeReplacement_of_not_mem hne_e'u) (substData d e' u')) v
          have h3 := congrFun (hkill d' hs_u u') v
          rw [substData_append]; rw [h1, <- h2, h3] at he'; exact he'.2.2.2.2
      . by_cases hed' : e = d'
        . constructor
          . intro hm
            have hm_mem := memorable_mem_dataVals hm
            rw [hed'] at hm_mem; exact absurd hm_mem hnd'_uu'
          . intro hm; rw [hed'] at hm; exfalso
            cases memorable_fresh_witness hinv hm (d :: d' :: dataVals (u ++ u')) with | intro v hv =>
            cases hv with | intro d'' hd'' =>
            have hne_d''u : Not (LMem d'' (dataVals u)) := fun h => hd''.1 (by
              simp only [LMem, dataVals, List.map_append, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inr (Or.inl h)))
            have hsub_eq : substData d' d'' (substData d d' u ++ u') = substData d d'' u ++ u' := by
              rw [substData_append, substData_trans_fresh u hnd'_u, substData_of_not_mem hnd'_u']
            rw [hsub_eq] at hd''
            have h1 := congrFun (hkill d'' (safeReplacement_of_not_mem hne_d''u) u') v
            have h2 := congrFun (hkill d' hs_u u') v
            exact hd''.2.2.2.2 (h1.trans h2.symm)
        . constructor
          . intro hm
            cases memorable_fresh_witness hinv hm (d :: d' :: e :: dataVals (u ++ u')) with | intro v hv =>
            cases hv with | intro e' he' =>
            have hne_e'd : Not (e' = d) := fun h => he'.1 (by simp only [LMem, List.mem_cons]; exact Or.inl h)
            have hne_e'd' : Not (e' = d') := fun h => he'.1 (by
              simp only [LMem, List.mem_cons]; exact Or.inr (Or.inl h))
            have hne_e'uu' : Not (LMem e' (dataVals (u ++ u'))) := fun h => he'.1 (by
              simp only [LMem, List.mem_cons]; exact Or.inr (Or.inr (Or.inr h)))
            have hne_e'u : Not (LMem e' (dataVals u)) := fun h => hne_e'uu' (by
              simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h)
            have hne_e'sub : Not (LMem e' (dataVals (substData d d' u ++ u'))) := by
              intro hmem; simp only [LMem, dataVals, List.map_append, List.mem_append] at hmem
              rcases hmem with h1 | h2
              . simp only [substData, List.map_map, List.mem_map] at h1
                cases h1 with | intro p hp =>
                by_cases hpd : p.2 = d
                . simp only [Function.comp_def, hpd, ite_true] at hp; exact hne_e'd' hp.2.symm
                . simp only [Function.comp_def, hpd, ite_false] at hp
                  exact hne_e'u (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2)))
              . exact hne_e'uu' (by
                  simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h2)
            refine Exists.intro v (Exists.intro e' (And.intro (safeReplacement_of_not_mem hne_e'sub) ?_))
            let pi := DataPerm.swap e e'
            have hpi_u : permWord pi u = substData e e' u := permWord_swap_eq_substData hne_e'u
            have hpi_d : pi.toFun d = d := DataPerm.swap_other (fun h => hed h.symm) (fun h => hne_e'd h.symm)
            have hpi_d' : pi.toFun d' = d' := DataPerm.swap_other (fun h => hed' h.symm) (fun h => hne_e'd' h.symm)
            have hnot_pi : Not (Influencing f d (permWord pi u)) := by
              intro hinf
              have hinf' : Influencing f (pi.toFun d) (permWord pi u) := by rw [hpi_d]; exact hinf
              rcases hinf' with hm_pi | hv_pi
              . exact hnot (Or.inl ((memorable_perm_iff hinv pi d u).mp hm_pi))
              . exact hnot (Or.inr ((vulnerable_perm_iff hinv pi d u).mp hv_pi))
            have hnd'_piu : Not (LMem d' (dataVals (permWord pi u))) := by
              rw [mem_dataVals_permWord]; simpa [pi, hpi_d'] using hnd'_u
            have hne_e'sub_u : Not (LMem e' (dataVals (substData d d' u))) := fun h => hne_e'sub (by
              simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h)
            have hcomm : substData e e' (substData d d' u) = substData d d' (substData e e' u) := by
              rw [<- permWord_swap_eq_substData hne_e'sub_u, permWord_substData, hpi_d, hpi_d', hpi_u]
            have hkill_pi : fOutL f (substData d d' (substData e e' u) ++ substData e e' u') v =
                fOutL f (substData e e' u ++ substData e e' u') v := by
              have hlen : ((substData d d' (substData e e' u)).length : Int) -
                  ((substData e e' u).length : Int) = 0 := by simp [substData]
              have hs_pi : SafeReplacement d d' (substData e e' u) := by
                rw [<- hpi_u]; exact safeReplacement_of_not_mem hnd'_piu
              have hL : fOutL f (substData d d' (substData e e' u)) (substData e e' u' ++ v) =
                  fOutL f (substData e e' u) (substData e e' u' ++ v) := by
                by_cases h : fOutL f (substData d d' (substData e e' u)) (substData e e' u' ++ v) =
                    fOutL f (substData e e' u) (substData e e' u' ++ v)
                . exact h
                . exfalso; apply hnot_pi; rw [hpi_u]
                  exact Or.inl (Exists.intro (substData e e' u' ++ v) (Exists.intro d' (And.intro hs_pi h)))
              have h2 := lemma43_part2 f (u1 := substData d d' (substData e e' u)) (u2 := substData e e' u)
                (u := substData e e' u') (v := v) (by rw [hlen]; simpa [fOutLz, shiftFactored_zero] using hL)
              rwa [hlen, fOutLz, shiftFactored_zero] at h2
            rw [substData_append, hcomm, hkill_pi]
            rw [congrFun (hkill d' hs_u u') v]
            rw [substData_append] at he'; exact he'.2.2.2.2
          . intro hm
            cases memorable_fresh_witness hinv hm (d :: d' :: e :: dataVals (u ++ u')) with | intro v hv =>
            cases hv with | intro e' he' =>
            have hne_e'd : Not (e' = d) := fun h => he'.1 (by simp only [LMem, List.mem_cons]; exact Or.inl h)
            have hne_e'd' : Not (e' = d') := fun h => he'.1 (by
              simp only [LMem, List.mem_cons]; exact Or.inr (Or.inl h))
            have hne_e'uu' : Not (LMem e' (dataVals (u ++ u'))) := fun h => he'.1 (by
              simp only [LMem, List.mem_cons]; exact Or.inr (Or.inr (Or.inr h)))
            have hne_e'u : Not (LMem e' (dataVals u)) := fun h => hne_e'uu' (by
              simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h)
            refine Exists.intro v (Exists.intro e' (And.intro (safeReplacement_of_not_mem hne_e'uu') ?_))
            let pi := DataPerm.swap e e'
            have hpi_u : permWord pi u = substData e e' u := permWord_swap_eq_substData hne_e'u
            have hpi_d : pi.toFun d = d := DataPerm.swap_other (fun h => hed h.symm) (fun h => hne_e'd h.symm)
            have hpi_d' : pi.toFun d' = d' := DataPerm.swap_other (fun h => hed' h.symm) (fun h => hne_e'd' h.symm)
            have hnot_pi : Not (Influencing f d (permWord pi u)) := by
              intro hinf
              have hinf' : Influencing f (pi.toFun d) (permWord pi u) := by rw [hpi_d]; exact hinf
              rcases hinf' with hm_pi | hv_pi
              . exact hnot (Or.inl ((memorable_perm_iff hinv pi d u).mp hm_pi))
              . exact hnot (Or.inr ((vulnerable_perm_iff hinv pi d u).mp hv_pi))
            have hnd'_piu : Not (LMem d' (dataVals (permWord pi u))) := by
              rw [mem_dataVals_permWord]; simpa [pi, hpi_d'] using hnd'_u
            have hne_e'sub_u : Not (LMem e' (dataVals (substData d d' u))) := by
              intro hmem; simp only [LMem, dataVals, substData, List.map_map, List.mem_map] at hmem
              cases hmem with | intro p hp =>
              by_cases hpd : p.2 = d
              . simp only [Function.comp_def, hpd, ite_true] at hp; exact hne_e'd' hp.2.symm
              . simp only [Function.comp_def, hpd, ite_false] at hp
                exact hne_e'u (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2)))
            have hcomm : substData e e' (substData d d' u) = substData d d' (substData e e' u) := by
              rw [<- permWord_swap_eq_substData hne_e'sub_u, permWord_substData, hpi_d, hpi_d', hpi_u]
            have hkill_pi : fOutL f (substData d d' (substData e e' u) ++ substData e e' u') v =
                fOutL f (substData e e' u ++ substData e e' u') v := by
              have hlen : ((substData d d' (substData e e' u)).length : Int) -
                  ((substData e e' u).length : Int) = 0 := by simp [substData]
              have hs_pi : SafeReplacement d d' (substData e e' u) := by
                rw [<- hpi_u]; exact safeReplacement_of_not_mem hnd'_piu
              have hL : fOutL f (substData d d' (substData e e' u)) (substData e e' u' ++ v) =
                  fOutL f (substData e e' u) (substData e e' u' ++ v) := by
                by_cases h : fOutL f (substData d d' (substData e e' u)) (substData e e' u' ++ v) =
                    fOutL f (substData e e' u) (substData e e' u' ++ v)
                . exact h
                . exfalso; apply hnot_pi; rw [hpi_u]
                  exact Or.inl (Exists.intro (substData e e' u' ++ v) (Exists.intro d' (And.intro hs_pi h)))
              have h2 := lemma43_part2 f (u1 := substData d d' (substData e e' u)) (u2 := substData e e' u)
                (u := substData e e' u') (v := v) (by rw [hlen]; simpa [fOutLz, shiftFactored_zero] using hL)
              rwa [hlen, fOutLz, shiftFactored_zero] at h2
            rw [substData_append, hcomm, hkill_pi] at he'
            rw [congrFun (hkill d' hs_u u') v] at he'
            rw [substData_append]; exact he'.2.2.2.2
    . rw [substData_of_not_mem hmd]

/-- Lemma 53: replacing a non-influencing value `d` of `u` by a safe replacement `d'` in `u ++ u'`
    preserves `Vulnerable f e` on `u ++ u'` for every `e`. -/
theorem lemma53_vulnerable_ext {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {d d' e : D} {u u' : Dataword Sigma D}
    (hnot : Not (Influencing f d u)) (hs : SafeReplacement d d' (u ++ u')) :
    Vulnerable f e (u ++ u') <-> Vulnerable f e (substData d d' u ++ u') := by
  by_cases heq : d' = d
  . rw [heq, substData_self]
  . by_cases hmd : LMem d (dataVals u)
    . have hnd'_uu' : Not (LMem d' (dataVals (u ++ u'))) := by
        rcases safeReplacement_iff.mp hs with h1 | h2 | h3
        . exact absurd h1 heq
        . exact absurd (by simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl hmd) h2
        . exact h3
      have hnd'_u : Not (LMem d' (dataVals u)) := fun h => hnd'_uu' (by
        simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h)
      have hs_u : SafeReplacement d d' u := safeReplacement_of_not_mem hnd'_u
      have hnot_d'_sub : Not (Influencing f d' (substData d d' u)) := by
        intro hinf
        rcases hinf with hm | hv
        . exact absurd (memorable_mem_dataVals ((lemma51_memorable_iff hinv hnot hs_u).mpr hm)) hnd'_u
        . exact absurd (lemma40_vulnerable_mem hinv hn ((lemma51_vulnerable_iff hinv hn hnot hs_u).mpr hv)) hnd'_u
      have hmd'_sub : LMem d' (dataVals (substData d d' u)) := mem_dataVals_substData_of_mem hmd
      by_cases hed' : e = d'
      . constructor
        . intro hv; rw [hed'] at hv; exact absurd (lemma40_vulnerable_mem hinv hn hv) hnd'_uu'
        . intro hv; rw [hed'] at hv; exfalso
          cases vulnerable_fresh_witness hinv hn hv (d :: d' :: dataVals (u ++ u')) with | intro u'' hu'' =>
          cases hu'' with | intro v hv1 =>
          cases hv1 with | intro d'' hd'' =>
          have hne_d'd'' : Not (d'' = d') := fun h => hd''.1 (by simp [h])
          have hne_dd'' : Not (d'' = d) := fun h => hd''.1 (by simp [h])
          have hnd'_u'u'' : Not (LMem d' (dataVals (u' ++ u''))) := fun h => by
            simp only [LMem, dataVals, List.map_append, List.mem_append] at h
            rcases h with h1 | h2
            . exact hnd'_uu' (by simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h1)
            . exact hd''.2.2.2.1 h2
          let pi := DataPerm.swap d d'
          have hnd_pi_m : Not (LMem d (dataVals (permWord pi (u' ++ u'')))) := by
            rw [mem_dataVals_permWord]; simpa [pi] using hnd'_u'u''
          have hnd''_pi_w : Not (LMem d'' (dataVals (u ++ permWord pi (u' ++ u'') ++ permWord pi v))) := by
            intro hm
            simp only [LMem, dataVals, List.map_append, List.mem_append] at hm
            rcases hm with (h1 | h2) | h3
            . exact hd''.1 (by
                simp only [LMem, dataVals, List.map_append, List.mem_cons, List.mem_append]
                exact Or.inr (Or.inr (Or.inl h1)))
            . have h2' : LMem d'' (dataVals (permWord pi (u' ++ u''))) := h2
              rw [mem_dataVals_permWord] at h2'
              have hfix : pi.invFun d'' = d'' := DataPerm.swap_other hne_dd'' hne_d'd''
              rw [hfix] at h2'
              simp only [LMem, dataVals, List.map_append, List.mem_append] at h2'
              rcases h2' with h2a | h2b
              . exact hd''.1 (by
                  simp only [LMem, dataVals, List.map_append, List.mem_cons, List.mem_append]
                  exact Or.inr (Or.inr (Or.inr h2a)))
              . exact hd''.2.1 (by
                  simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inr h2b))
            . have h3' : LMem d'' (dataVals (permWord pi v)) := h3
              rw [mem_dataVals_permWord] at h3'
              have hfix : pi.invFun d'' = d'' := DataPerm.swap_other hne_dd'' hne_d'd''
              rw [hfix] at h3'
              exact hd''.2.1 (by
                simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h3')
          have heq_u : fOutR f (u ++ permWord pi (u' ++ u'')) (substData d d'' (permWord pi v)) =
              fOutR f (u ++ permWord pi (u' ++ u'')) (permWord pi v) := by
            by_cases h : fOutR f (u ++ permWord pi (u' ++ u'')) (substData d d'' (permWord pi v)) =
                fOutR f (u ++ permWord pi (u' ++ u'')) (permWord pi v)
            . exact h
            . exact absurd (Exists.intro (permWord pi (u' ++ u'')) (Exists.intro (permWord pi v)
                (Exists.intro d'' (And.intro hnd_pi_m (And.intro (safeReplacement_of_not_mem hnd''_pi_w) h)))))
                (fun hvu => hnot (Or.inr hvu))
          have hpi_eq := congrArg (permFactored pi) heq_u
          have hpi_sub : permWord pi u = substData d d' u := permWord_swap_eq_substData hnd'_u
          have hpi_m : permWord pi (permWord pi (u' ++ u'')) = u' ++ u'' := permWord_symm_apply pi _
          have hpi_v : permWord pi (permWord pi v) = v := permWord_symm_apply pi _
          have hpi_subv : permWord pi (substData d d'' (permWord pi v)) = substData d' d'' v := by
            rw [permWord_substData, hpi_v, DataPerm.swap_left]
            congr 1; exact DataPerm.swap_other hne_dd'' hne_d'd''
          rw [lemma38_fOutR_perm hinv pi, lemma38_fOutR_perm hinv pi, permWord_append,
            hpi_sub, hpi_m, hpi_subv, hpi_v, <- List.append_assoc] at hpi_eq
          exact hd''.2.2.2.2.2 hpi_eq
      . constructor
        . intro hv
          cases vulnerable_fresh_witness hinv hn hv (d :: d' :: dataVals (u ++ u')) with | intro u'' hu'' =>
          cases hu'' with | intro v hv1 =>
          cases hv1 with | intro e1 he1 =>
          have hne_e1d : Not (e1 = d) := fun h => he1.1 (by simp [h])
          have hne_e1d' : Not (e1 = d') := fun h => he1.1 (by simp [h])
          have hne_e1sub : Not (LMem e1 (dataVals (substData d d' u ++ u' ++ u'' ++ v))) := by
            intro hm; simp only [LMem, dataVals, List.map_append, List.mem_append] at hm
            rcases hm with ((h1 | h2) | h3) | h4
            . simp only [substData, List.map_map, List.mem_map] at h1
              cases h1 with | intro p hp =>
              by_cases hpd : p.2 = d
              . simp only [Function.comp_def, hpd, ite_true] at hp; exact hne_e1d' hp.2.symm
              . simp only [Function.comp_def, hpd, ite_false] at hp
                exact he1.2.1 (by
                  simp only [LMem, dataVals, List.map_append, List.mem_append]
                  exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2))))))
            . exact he1.2.1 (by
                simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inl (Or.inr h2)))
            . exact he1.2.1 (by
                simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inr h3))
            . exact he1.2.1 (by
                simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h4)
          refine Exists.intro u'' (Exists.intro v (Exists.intro e1
            (And.intro he1.2.2.2.1 (And.intro (safeReplacement_of_not_mem hne_e1sub) ?_))))
          let excl := dataVals (substData d d' u) ++
            (dataVals u ++ dataVals ((u' ++ u'') ++ substData e e1 v ++ v))
          let d'' := Infinite.fresh excl
          have hd''_not : Not (LMem d'' excl) := Infinite.fresh_not_mem excl
          have hd''_sub : Not (LMem d'' (dataVals (substData d d' u))) := fun hm =>
            hd''_not (List.mem_append.mpr (Or.inl hm))
          have hd''_u : Not (LMem d'' (dataVals u)) := fun hm =>
            hd''_not (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hm))))
          have hd''_m1 : Not (LMem d'' (dataVals ((u' ++ u'') ++ substData e e1 v ++ v))) := fun hm =>
            hd''_not (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hm))))
          have h1 := vulnerable_subst_prefix_preserve hinv (d := d) (d' := d'')
            (u := u) (m := u' ++ u'') (w1 := substData e e1 v) (w2 := v)
            hnot (safeReplacement_of_not_mem hd''_u) hd''_m1
          have h2 := vulnerable_subst_prefix_preserve hinv (d := d') (d' := d'')
            (u := substData d d' u) (m := u' ++ u'') (w1 := substData e e1 v) (w2 := v)
            hnot_d'_sub (safeReplacement_of_not_mem hd''_sub) hd''_m1
          rw [substData_trans_fresh u hnd'_u] at h2
          rw [List.append_assoc (substData d d' u) u' u'']
          intro hbad
          have hbad1 := h2.mpr hbad
          have hbad2 := h1.mp hbad1
          rw [<- List.append_assoc u u' u''] at hbad2
          exact he1.2.2.2.2.2 hbad2
        . intro hv
          cases vulnerable_fresh_witness hinv hn hv (d :: d' :: dataVals (u ++ u')) with | intro u'' hu'' =>
          cases hu'' with | intro v hv1 =>
          cases hv1 with | intro e1 he1 =>
          have hne_e1uu' : Not (LMem e1 (dataVals (u ++ u'))) := fun h => he1.1 (by
            simp only [LMem, List.mem_cons]; exact Or.inr (Or.inr h))
          have hne_e1w : Not (LMem e1 (dataVals (u ++ u' ++ u'' ++ v))) := by
            intro hm; simp only [LMem, dataVals, List.map_append, List.mem_append] at hm
            rcases hm with ((h1 | h2) | h3) | h4
            . exact hne_e1uu' (by simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h1)
            . exact hne_e1uu' (by simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h2)
            . exact he1.2.1 (by
                simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inr h3))
            . exact he1.2.1 (by
                simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h4)
          refine Exists.intro u'' (Exists.intro v (Exists.intro e1
            (And.intro he1.2.2.2.1 (And.intro (safeReplacement_of_not_mem hne_e1w) ?_))))
          let excl := dataVals (substData d d' u) ++
            (dataVals u ++ dataVals ((u' ++ u'') ++ substData e e1 v ++ v))
          let d'' := Infinite.fresh excl
          have hd''_not : Not (LMem d'' excl) := Infinite.fresh_not_mem excl
          have hd''_sub : Not (LMem d'' (dataVals (substData d d' u))) := fun hm =>
            hd''_not (List.mem_append.mpr (Or.inl hm))
          have hd''_u : Not (LMem d'' (dataVals u)) := fun hm =>
            hd''_not (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hm))))
          have hd''_m1 : Not (LMem d'' (dataVals ((u' ++ u'') ++ substData e e1 v ++ v))) := fun hm =>
            hd''_not (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hm))))
          have h1 := vulnerable_subst_prefix_preserve hinv (d := d) (d' := d'')
            (u := u) (m := u' ++ u'') (w1 := substData e e1 v) (w2 := v)
            hnot (safeReplacement_of_not_mem hd''_u) hd''_m1
          have h2 := vulnerable_subst_prefix_preserve hinv (d := d') (d' := d'')
            (u := substData d d' u) (m := u' ++ u'') (w1 := substData e e1 v) (w2 := v)
            hnot_d'_sub (safeReplacement_of_not_mem hd''_sub) hd''_m1
          rw [substData_trans_fresh u hnd'_u] at h2
          rw [List.append_assoc u u' u'']
          intro hbad
          have hbad1 := h1.mpr hbad
          have hbad2 := h2.mp hbad1
          rw [<- List.append_assoc (substData d d' u) u' u''] at hbad2
          exact he1.2.2.2.2.2 hbad2
    . rw [substData_of_not_mem hmd]

/-- Lemma 10 (Memorable): any `f`-memorable value of `u ++ u'` is either `f`-memorable in `u` or
    occurs in `u'`. -/
theorem lemma10_ext_memorable {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} {e : D} {u u' : Dataword Sigma D}
    (hm : Memorable f e (u ++ u')) : Memorable f e u \/ LMem e (dataVals u') := by
  by_cases hmem : LMem e (dataVals u')
  . exact Or.inr hmem
  . left
    cases hm with | intro v hv =>
    cases hv with | intro e' he' =>
    have hmu : LMem e (dataVals u) := by
      have hm_all := memorable_mem_dataVals (Exists.intro v (Exists.intro e' he'))
      simp only [LMem, dataVals, List.map_append, List.mem_append] at hm_all
      rcases hm_all with h1 | h2; exact h1; exact absurd h2 hmem
    have hsafe : SafeReplacement e e' u := by
      rcases safeReplacement_iff.mp he'.1 with h1 | h2 | h3
      . exact safeReplacement_iff.mpr (Or.inl h1)
      . exfalso; apply h2
        simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl hmu
      . refine safeReplacement_of_not_mem (fun h => h3 ?_)
        simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl h
    refine Exists.intro (u' ++ v) (Exists.intro e' (And.intro hsafe ?_))
    intro heq
    have h2 := lemma43_part2 f (u1 := substData e e' u) (u2 := u) (u := u') (v := v)
      (by simp only [substData, List.length_map, Int.sub_self, fOutLz, shiftFactored_zero]; exact heq)
    simp only [substData, List.length_map, Int.sub_self, fOutLz, shiftFactored_zero] at h2
    have hsub : substData e e' (u ++ u') = substData e e' u ++ u' := by
      rw [substData_append, substData_of_not_mem hmem]
    rw [hsub] at he'
    exact he'.2 h2

/-- Lemma 10 (Vulnerable): any `f`-vulnerable value of `u ++ u'` is either `f`-vulnerable in `u` or
    occurs in `u'`. -/
theorem lemma10_ext_vulnerable {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} {e : D} {u u' : Dataword Sigma D}
    (hv : Vulnerable f e (u ++ u')) : Vulnerable f e u \/ LMem e (dataVals u') := by
  by_cases hmem : LMem e (dataVals u')
  . exact Or.inr hmem
  . left
    cases hv with | intro u'' hu'' =>
    cases hu'' with | intro v hv1 =>
    cases hv1 with | intro e' he' =>
    have hneu'' : Not (LMem e (dataVals (u' ++ u''))) := by
      intro hm; simp only [LMem, dataVals, List.map_append, List.mem_append] at hm
      rcases hm with h1 | h2; exact hmem h1; exact he'.1 h2
    refine Exists.intro (u' ++ u'') (Exists.intro v (Exists.intro e' (And.intro hneu'' (And.intro ?_ ?_))))
    . simpa only [List.append_assoc] using he'.2.1
    . simpa only [List.append_assoc] using he'.2.2

/-- Appending a single element `[y]` to `dedupList` drops earlier occurrences of `y` and appends `y`. -/
theorem dedupList_append_singleton {alpha : Type} [DecidableEq alpha] (xs : List alpha) (y : alpha) :
    PNP.OlkhovskyO21LinConjGrammarCore.dedupList (xs ++ [y]) =
      (PNP.OlkhovskyO21LinConjGrammarCore.dedupList xs).filter (fun z => !decide (z = y)) ++ [y] := by
  induction xs with
  | nil => simp [PNP.OlkhovskyO21LinConjGrammarCore.dedupList]
  | cons x xs ih =>
      simp only [List.cons_append, PNP.OlkhovskyO21LinConjGrammarCore.dedupList.eq_2, ih]
      by_cases hxy : x = y
      . subst hxy
        have hmem : LMem x
            ((PNP.OlkhovskyO21LinConjGrammarCore.dedupList xs).filter (fun z => !decide (z = x)) ++ [x]) := by
          simp [LMem]
        simp only [LMem] at hmem
        simp only [hmem, ite_true]
        by_cases hxs : LMem x (PNP.OlkhovskyO21LinConjGrammarCore.dedupList xs)
        . simp only [LMem] at hxs; simp only [hxs, ite_true]
        . simp only [LMem] at hxs
          simp only [hxs, ite_false, List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      . have hiff : LMem x
            ((PNP.OlkhovskyO21LinConjGrammarCore.dedupList xs).filter (fun z => !decide (z = y)) ++ [y]) <->
            LMem x (PNP.OlkhovskyO21LinConjGrammarCore.dedupList xs) := by
          simp [LMem, hxy]
        by_cases hxs : LMem x (PNP.OlkhovskyO21LinConjGrammarCore.dedupList xs)
        . have hxs' := hiff.mpr hxs
          simp only [LMem] at hxs hxs'
          simp only [hxs, hxs', ite_true]
        . have hxs' : Not (LMem x
              ((PNP.OlkhovskyO21LinConjGrammarCore.dedupList xs).filter (fun z => !decide (z = y)) ++ [y])) :=
            fun h => hxs (hiff.mp h)
          simp only [LMem] at hxs hxs'
          simp only [hxs, hxs', ite_false, List.filter_cons, hxy, decide_false, Bool.not_false,
            ite_true, List.cons_append]

/-- Appending a single letter `(sigma, y)` moves `y` to the head of `uniqRevData`. -/
theorem uniqRevData_append_singleton {Sigma D : Type} [DecidableEq D]
    (u : Dataword Sigma D) (sigma : Sigma) (y : D) :
    uniqRevData (u ++ [(sigma, y)]) = y :: (uniqRevData u).filter (fun z => !decide (z = y)) := by
  unfold uniqRevData dataVals
  rw [List.map_append, List.map_cons, List.map_nil]
  rw [dedupList_append_singleton]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.filter_reverse]

/-- Extending `u` by one letter `(sigma, y)` computes `ifl` directly from `ifl f u` and `y`. -/
theorem ifl_append_singleton {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) (sigma : Sigma) (y : D) :
    ifl f (u ++ [(sigma, y)]) =
      let tail := (ifl f u).filter (fun z => !decide (z = y) &&
        @decide (Influencing f z (u ++ [(sigma, y)])) (Classical.propDecidable _))
      if @decide (Influencing f y (u ++ [(sigma, y)])) (Classical.propDecidable _) then
        y :: tail
      else
        tail := by
  unfold ifl
  rw [uniqRevData_append_singleton]
  simp only [List.filter_cons]
  have htail : ((uniqRevData u).filter (fun z => !decide (z = y))).filter
      (fun z => @decide (Influencing f z (u ++ [(sigma, y)])) (Classical.propDecidable _)) =
      ((uniqRevData u).filter (fun z => @decide (Influencing f z u) (Classical.propDecidable _))).filter
      (fun z => !decide (z = y) &&
        @decide (Influencing f z (u ++ [(sigma, y)])) (Classical.propDecidable _)) := by
    rw [List.filter_filter, List.filter_filter]
    refine List.filter_congr (fun z _ => ?_)
    by_cases hzy : z = y
    . simp [hzy]
    . simp only [hzy, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
      by_cases hinf : Influencing f z (u ++ [(sigma, y)])
      . have hinf_u : Influencing f z u := by
          rcases hinf with hm | hv
          . rcases lemma10_ext_memorable hm with h1 | h2
            . exact Or.inl h1
            . exfalso; simp only [LMem, dataVals, List.map_cons, List.map_nil, List.mem_singleton] at h2
              exact hzy h2
          . rcases lemma10_ext_vulnerable hv with h1 | h2
            . exact Or.inr h1
            . exfalso; simp only [LMem, dataVals, List.map_cons, List.map_nil, List.mem_singleton] at h2
              exact hzy h2
        rw [@decide_eq_true _ (Classical.propDecidable _) hinf,
            @decide_eq_true _ (Classical.propDecidable _) hinf_u, Bool.true_and]
      . rw [@decide_eq_false _ (Classical.propDecidable _) hinf, Bool.false_and]
  rw [htail]

/-- Option-returning accessor for the `i`-th influencing data value `delta_i(u)`. -/
noncomputable def nthInfl {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) (i : Nat) : Option D :=
  (ifl f u)[i]?

/-- Explicit-permutation version of Lemma 11(1): extending `EquivF` words by matching suffixes preserves
    `EquivF` with the same witnessing permutation `pi`. -/
theorem lemma11_part1_with {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {u1 u2 : Dataword Sigma D} {pi : DataPerm D}
    (hL : forall v, fOutLz f ((u1.length : Int) - (u2.length : Int)) (permWord pi u2) v = fOutL f u1 v)
    (haifl : aifl f (permWord pi u2) = aifl f u1)
    (hR : forall u v1 v2, fOutR f (u1 ++ u) v1 = fOutR f (u1 ++ u) v2 <->
      fOutR f (permWord pi u2 ++ u) v1 = fOutR f (permWord pi u2 ++ u) v2)
    (w : Dataword Sigma D) :
    (forall v, fOutLz f (((u1 ++ w).length : Int) - ((u2 ++ permWord pi.symm w).length : Int))
      (permWord pi (u2 ++ permWord pi.symm w)) v = fOutL f (u1 ++ w) v) /\
    aifl f (permWord pi (u2 ++ permWord pi.symm w)) = aifl f (u1 ++ w) /\
    (forall u v1 v2, fOutR f ((u1 ++ w) ++ u) v1 = fOutR f ((u1 ++ w) ++ u) v2 <->
      fOutR f (permWord pi (u2 ++ permWord pi.symm w) ++ u) v1 =
        fOutR f (permWord pi (u2 ++ permWord pi.symm w) ++ u) v2) := by
  have hstep : forall a : Prod Sigma D, forall x1 x2 : Dataword Sigma D,
      (forall v, fOutLz f ((x1.length : Int) - (x2.length : Int)) x2 v = fOutL f x1 v) ->
      aifl f x2 = aifl f x1 ->
      (forall u v1 v2, fOutR f (x1 ++ u) v1 = fOutR f (x1 ++ u) v2 <->
        fOutR f (x2 ++ u) v1 = fOutR f (x2 ++ u) v2) ->
      (forall v, fOutLz f (((x1 ++ [a]).length : Int) - ((x2 ++ [a]).length : Int)) (x2 ++ [a]) v =
        fOutL f (x1 ++ [a]) v) /\
      aifl f (x2 ++ [a]) = aifl f (x1 ++ [a]) /\
      (forall u v1 v2, fOutR f ((x1 ++ [a]) ++ u) v1 = fOutR f ((x1 ++ [a]) ++ u) v2 <->
        fOutR f ((x2 ++ [a]) ++ u) v1 = fOutR f ((x2 ++ [a]) ++ u) v2) := by
    intro a x1 x2 hxL hxaifl hxR
    cases a with | mk sigma y =>
    have hlen : ((x1 ++ [(sigma, y)]).length : Int) - ((x2 ++ [(sigma, y)]).length : Int) =
        (x1.length : Int) - (x2.length : Int) := by
      simp only [List.length_append, List.length_singleton]; omega
    have hL' : forall v, fOutLz f ((x1.length : Int) - (x2.length : Int)) (x2 ++ [(sigma, y)]) v =
        fOutL f (x1 ++ [(sigma, y)]) v := fun v => (lemma43_part2 f (hxL ([(sigma, y)] ++ v)).symm).symm
    have hmem_iff : forall d, Memorable f d (x1 ++ [(sigma, y)]) <-> Memorable f d (x2 ++ [(sigma, y)]) := by
      intro d
      constructor
      . intro hm
        cases memorable_fresh_witness hinv hm
            (d :: (dataVals (x1 ++ [(sigma, y)]) ++ dataVals (x2 ++ [(sigma, y)]))) with
        | intro v hv =>
        cases hv with | intro d' hd' =>
        have hnd'_1 : Not (LMem d' (dataVals (x1 ++ [(sigma, y)]))) := fun h =>
          hd'.1 (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl h)))
        have hnd'_2 : Not (LMem d' (dataVals (x2 ++ [(sigma, y)]))) := fun h =>
          hd'.1 (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h)))
        let tau := DataPerm.swap d d'
        have hsub1 : substData d d' (x1 ++ [(sigma, y)]) = permWord tau (x1 ++ [(sigma, y)]) :=
          (permWord_swap_eq_substData hnd'_1).symm
        have hsub2 : substData d d' (x2 ++ [(sigma, y)]) = permWord tau (x2 ++ [(sigma, y)]) :=
          (permWord_swap_eq_substData hnd'_2).symm
        refine Exists.intro v (Exists.intro d' (And.intro (safeReplacement_of_not_mem hnd'_2) ?_))
        intro hbad
        have h1 : fOutLz f ((x1.length : Int) - (x2.length : Int)) (substData d d' (x2 ++ [(sigma, y)])) v =
            fOutLz f ((x1.length : Int) - (x2.length : Int)) (x2 ++ [(sigma, y)]) v := by
          unfold fOutLz; rw [hbad]
        have hR_eq := hL' v
        have hL_eq : fOutLz f ((x1.length : Int) - (x2.length : Int)) (substData d d' (x2 ++ [(sigma, y)])) v =
            fOutL f (substData d d' (x1 ++ [(sigma, y)])) v := by
          rw [hsub1, hsub2]
          have hv_tau := hL' (permWord tau v)
          have harg := congrArg (permFactored tau) hv_tau
          have hR0 := lemma38_fOutLz_perm hinv tau 0 (x1 ++ [(sigma, y)]) (permWord tau v)
          simp only [fOutLz, shiftFactored_zero] at hR0
          rw [lemma38_fOutLz_perm hinv tau, hR0] at harg
          have hid := permWord_symm_apply tau v
          change permWord tau (permWord tau v) = v at hid
          rwa [hid] at harg
        rw [hL_eq, hR_eq] at h1
        exact hd'.2.2.2.2 h1
      . intro hm
        cases memorable_fresh_witness hinv hm
            (d :: (dataVals (x1 ++ [(sigma, y)]) ++ dataVals (x2 ++ [(sigma, y)]))) with
        | intro v hv =>
        cases hv with | intro d' hd' =>
        have hnd'_1 : Not (LMem d' (dataVals (x1 ++ [(sigma, y)]))) := fun h =>
          hd'.1 (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl h)))
        have hnd'_2 : Not (LMem d' (dataVals (x2 ++ [(sigma, y)]))) := fun h =>
          hd'.1 (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h)))
        let tau := DataPerm.swap d d'
        have hsub1 : substData d d' (x1 ++ [(sigma, y)]) = permWord tau (x1 ++ [(sigma, y)]) :=
          (permWord_swap_eq_substData hnd'_1).symm
        have hsub2 : substData d d' (x2 ++ [(sigma, y)]) = permWord tau (x2 ++ [(sigma, y)]) :=
          (permWord_swap_eq_substData hnd'_2).symm
        refine Exists.intro v (Exists.intro d' (And.intro (safeReplacement_of_not_mem hnd'_1) ?_))
        intro hbad
        have h1 : fOutLz f ((x1.length : Int) - (x2.length : Int)) (substData d d' (x2 ++ [(sigma, y)])) v =
            fOutLz f ((x1.length : Int) - (x2.length : Int)) (x2 ++ [(sigma, y)]) v := by
          have hL_eq : fOutLz f ((x1.length : Int) - (x2.length : Int)) (substData d d' (x2 ++ [(sigma, y)])) v =
              fOutL f (substData d d' (x1 ++ [(sigma, y)])) v := by
            rw [hsub1, hsub2]
            have hv_tau := hL' (permWord tau v)
            have harg := congrArg (permFactored tau) hv_tau
            have hR0 := lemma38_fOutLz_perm hinv tau 0 (x1 ++ [(sigma, y)]) (permWord tau v)
            simp only [fOutLz, shiftFactored_zero] at hR0
            rw [lemma38_fOutLz_perm hinv tau, hR0] at harg
            have hid := permWord_symm_apply tau v
            change permWord tau (permWord tau v) = v at hid
            rwa [hid] at harg
          rw [hL_eq, hL' v]; exact hbad
        unfold fOutLz at h1
        exact hd'.2.2.2.2 (shiftFactored_inj _ h1)
    have hvuln_iff : forall d, Vulnerable f d (x1 ++ [(sigma, y)]) <-> Vulnerable f d (x2 ++ [(sigma, y)]) := by
      intro d
      constructor
      . intro hv
        cases vulnerable_fresh_witness hinv hn hv
          (d :: (dataVals (x1 ++ [(sigma, y)]) ++ dataVals (x2 ++ [(sigma, y)]))) with
        | intro u'' hu'' =>
        cases hu'' with | intro v hv1 =>
        cases hv1 with | intro d' hd' =>
        have hnd'_2 : Not (LMem d' (dataVals (x2 ++ [(sigma, y)]))) := fun h =>
          hd'.1 (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h)))
        have hsafe2 : SafeReplacement d d' ((x2 ++ [(sigma, y)]) ++ u'' ++ v) := safeReplacement_of_not_mem (by
          intro hm
          rw [LMem, dataVals, List.map_append, List.mem_append, List.map_append, List.mem_append] at hm
          rcases hm with (h1 | h2) | h3
          . exact hnd'_2 h1
          . exact hd'.2.1 (by
              simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inr h2))
          . exact hd'.2.1 (by
              simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h3))
        refine Exists.intro u'' (Exists.intro v (Exists.intro d'
          (And.intro hd'.2.2.2.1 (And.intro hsafe2 ?_))))
        intro hbad
        rw [List.append_assoc x2 [(sigma, y)] u''] at hbad
        have hbad1 := (hxR ([(sigma, y)] ++ u'') (substData d d' v) v).mpr hbad
        rw [<- List.append_assoc] at hbad1
        exact hd'.2.2.2.2.2 hbad1
      . intro hv
        cases vulnerable_fresh_witness hinv hn hv
          (d :: (dataVals (x1 ++ [(sigma, y)]) ++ dataVals (x2 ++ [(sigma, y)]))) with
        | intro u'' hu'' =>
        cases hu'' with | intro v hv1 =>
        cases hv1 with | intro d' hd' =>
        have hnd'_1 : Not (LMem d' (dataVals (x1 ++ [(sigma, y)]))) := fun h =>
          hd'.1 (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl h)))
        have hsafe1 : SafeReplacement d d' ((x1 ++ [(sigma, y)]) ++ u'' ++ v) := safeReplacement_of_not_mem (by
          intro hm
          rw [LMem, dataVals, List.map_append, List.mem_append, List.map_append, List.mem_append] at hm
          rcases hm with (h1 | h2) | h3
          . exact hnd'_1 h1
          . exact hd'.2.1 (by
              simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inl (Or.inr h2))
          . exact hd'.2.1 (by
              simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr h3))
        refine Exists.intro u'' (Exists.intro v (Exists.intro d'
          (And.intro hd'.2.2.2.1 (And.intro hsafe1 ?_))))
        intro hbad
        rw [List.append_assoc x1 [(sigma, y)] u''] at hbad
        have hbad1 := (hxR ([(sigma, y)] ++ u'') (substData d d' v) v).mp hbad
        rw [<- List.append_assoc] at hbad1
        exact hd'.2.2.2.2.2 hbad1
    have hinf_iff : forall d, Influencing f d (x2 ++ [(sigma, y)]) <-> Influencing f d (x1 ++ [(sigma, y)]) := by
      intro d
      constructor
      . intro h; rcases h with hm | hv
        . exact Or.inl ((hmem_iff d).mpr hm)
        . exact Or.inr ((hvuln_iff d).mpr hv)
      . intro h; rcases h with hm | hv
        . exact Or.inl ((hmem_iff d).mp hm)
        . exact Or.inr ((hvuln_iff d).mp hv)
    have hifl_x : ifl f x2 = ifl f x1 := by
      rw [<- map_fst_aifl f x2, <- map_fst_aifl f x1, hxaifl]
    have haifl' : aifl f (x2 ++ [(sigma, y)]) = aifl f (x1 ++ [(sigma, y)]) := by
      have hifl' : ifl f (x2 ++ [(sigma, y)]) = ifl f (x1 ++ [(sigma, y)]) := by
        rw [ifl_append_singleton, ifl_append_singleton, hifl_x]
        have hfilt : (ifl f x1).filter (fun z => !decide (z = y) &&
            @decide (Influencing f z (x2 ++ [(sigma, y)])) (Classical.propDecidable _)) =
            (ifl f x1).filter (fun z => !decide (z = y) &&
            @decide (Influencing f z (x1 ++ [(sigma, y)])) (Classical.propDecidable _)) := by
          refine List.filter_congr (fun z _ => ?_)
          by_cases hzy : z = y
          . simp [hzy]
          . simp only [hzy, decide_false, Bool.not_false, Bool.true_and]
            by_cases h1 : Influencing f z (x1 ++ [(sigma, y)])
            . have h2 := (hinf_iff z).mpr h1
              rw [@decide_eq_true _ (Classical.propDecidable _) h2,
                  @decide_eq_true _ (Classical.propDecidable _) h1]
            . have h2 : Not (Influencing f z (x2 ++ [(sigma, y)])) := fun h => h1 ((hinf_iff z).mp h)
              rw [@decide_eq_false _ (Classical.propDecidable _) h2,
                  @decide_eq_false _ (Classical.propDecidable _) h1]
        rw [hfilt]
        by_cases hy1 : Influencing f y (x1 ++ [(sigma, y)])
        . have hy2 := (hinf_iff y).mpr hy1
          simp only [@decide_eq_true _ (Classical.propDecidable _) hy2,
            @decide_eq_true _ (Classical.propDecidable _) hy1, ite_true]
        . have hy2 : Not (Influencing f y (x2 ++ [(sigma, y)])) := fun h => hy1 ((hinf_iff y).mp h)
          simp only [@decide_eq_false _ (Classical.propDecidable _) hy2,
            @decide_eq_false _ (Classical.propDecidable _) hy1, Bool.false_eq_true, ite_false]
      unfold aifl; rw [hifl']
      congr 1; funext d
      by_cases hm1 : Memorable f d (x1 ++ [(sigma, y)]) <;>
        by_cases hv1 : Vulnerable f d (x1 ++ [(sigma, y)])
      . have hm2 := (hmem_iff d).mp hm1; have hv2 := (hvuln_iff d).mp hv1
        simp [inflTypeOf, hm1, hv1, hm2, hv2]
      . have hm2 := (hmem_iff d).mp hm1
        have hv2 : Not (Vulnerable f d (x2 ++ [(sigma, y)])) := fun h => hv1 ((hvuln_iff d).mpr h)
        simp [inflTypeOf, hm1, hv1, hm2, hv2]
      . have hm2 : Not (Memorable f d (x2 ++ [(sigma, y)])) := fun h => hm1 ((hmem_iff d).mpr h)
        simp [inflTypeOf, hm1, hm2]
      . have hm2 : Not (Memorable f d (x2 ++ [(sigma, y)])) := fun h => hm1 ((hmem_iff d).mpr h)
        simp [inflTypeOf, hm1, hm2]
    refine And.intro (fun v => by rw [hlen]; exact hL' v) (And.intro haifl' ?_)
    intro u v1 v2
    rw [List.append_assoc, List.append_assoc]
    exact hxR ([(sigma, y)] ++ u) v1 v2
  have hgen : forall w : Dataword Sigma D, forall x1 x2 : Dataword Sigma D,
      (forall v, fOutLz f ((x1.length : Int) - (x2.length : Int)) x2 v = fOutL f x1 v) ->
      aifl f x2 = aifl f x1 ->
      (forall u v1 v2, fOutR f (x1 ++ u) v1 = fOutR f (x1 ++ u) v2 <->
        fOutR f (x2 ++ u) v1 = fOutR f (x2 ++ u) v2) ->
      (forall v, fOutLz f (((x1 ++ w).length : Int) - ((x2 ++ w).length : Int)) (x2 ++ w) v =
        fOutL f (x1 ++ w) v) /\
      aifl f (x2 ++ w) = aifl f (x1 ++ w) /\
      (forall u v1 v2, fOutR f ((x1 ++ w) ++ u) v1 = fOutR f ((x1 ++ w) ++ u) v2 <->
        fOutR f ((x2 ++ w) ++ u) v1 = fOutR f ((x2 ++ w) ++ u) v2) := by
    intro w
    induction w with
    | nil =>
        intro x1 x2 hxL hxaifl hxR
        simpa [List.append_nil] using And.intro hxL (And.intro hxaifl hxR)
    | cons a w ih =>
        intro x1 x2 hxL hxaifl hxR
        have hs := hstep a x1 x2 hxL hxaifl hxR
        have hrec := ih (x1 ++ [a]) (x2 ++ [a]) hs.1 hs.2.1 hs.2.2
        simpa [List.append_assoc] using hrec
  have hL' : forall v, fOutLz f ((u1.length : Int) - ((permWord pi u2).length : Int))
      (permWord pi u2) v = fOutL f u1 v := by simpa [permWord_length] using hL
  have hres := hgen w u1 (permWord pi u2) hL' haifl hR
  simpa [permWord_append, permWord_apply_symm] using hres

/-- Lemma 11(1): extending `EquivF`-equivalent prefixes by matching suffixes preserves `EquivF`. -/
theorem lemma11_part1 {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2) (w : Dataword Sigma D) :
    Exists fun pi : DataPerm D => EquivF f (u1 ++ w) (u2 ++ permWord pi.symm w) := by
  cases heq with | intro pi hpi =>
  exact Exists.intro pi (Exists.intro pi (lemma11_part1_with hinv hn hpi.1 hpi.2.1 hpi.2.2 w))

/-- Helper for Lemma 11(2): appending a fresh value is `EquivF`-equivalent to appending any
    non-influencing value. -/
theorem equivF_append_singleton_non_infl {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {u : Dataword Sigma D} {sigma : Sigma} {d e' : D}
    (hnot : Not (Influencing f d u)) (hne' : Not (LMem e' (dataVals u))) :
    EquivF f (u ++ [(sigma, d)]) (u ++ [(sigma, e')]) := by
  let e := Infinite.fresh (d :: e' :: dataVals u)
  have he_not : Not (LMem e (d :: e' :: dataVals u)) := Infinite.fresh_not_mem _
  have hne_d : Not (e = d) := fun h => he_not (List.mem_cons.mpr (Or.inl h))
  have hne_e' : Not (e = e') := fun h => he_not (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl h)))
  have hne_u : Not (LMem e (dataVals u)) := fun h =>
    he_not (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  let pi := DataPerm.swap d e
  let u_sub := permWord pi u
  have hu_sub_eq : u_sub = substData d e u := permWord_swap_eq_substData hne_u
  have hfix : forall x, Influencing f x u -> pi.toFun x = x := by
    intro x hx
    exact DataPerm.swap_other (fun h => hnot (by rw [<- h]; exact hx))
      (fun h => hne_u (by
        rcases hx with hm | hv
        . rw [<- h]; exact memorable_mem_dataVals hm
        . rw [<- h]; exact lemma40_vulnerable_mem hinv hn hv))
  have h41 := lemma41_perm_non_infl hinv hn hfix
  have hR_sub : forall w v1 v2, fOutR f (u ++ w) v1 = fOutR f (u ++ w) v2 <->
      fOutR f (u_sub ++ w) v1 = fOutR f (u_sub ++ w) v2 := by
    intro w v1 v2
    rw [hu_sub_eq]
    by_cases hmd : LMem d (dataVals u)
    . let excl := dataVals u ++ (dataVals (substData d e u) ++ dataVals (w ++ v1 ++ v2))
      let d'' := Infinite.fresh excl
      have hd''_not : Not (LMem d'' excl) := Infinite.fresh_not_mem excl
      have hd''_u : Not (LMem d'' (dataVals u)) := fun hm =>
        hd''_not (List.mem_append.mpr (Or.inl hm))
      have hd''_sub : Not (LMem d'' (dataVals (substData d e u))) := fun hm =>
        hd''_not (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hm))))
      have hd''_w : Not (LMem d'' (dataVals (w ++ v1 ++ v2))) := fun hm =>
        hd''_not (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hm))))
      have hs_u : SafeReplacement d e u := safeReplacement_of_not_mem hne_u
      have hnot_e_sub : Not (Influencing f e (substData d e u)) := by
        intro hinf; rcases hinf with hm | hv
        . exact absurd (memorable_mem_dataVals ((lemma51_memorable_iff hinv hnot hs_u).mpr hm)) hne_u
        . exact absurd (lemma40_vulnerable_mem hinv hn ((lemma51_vulnerable_iff hinv hn hnot hs_u).mpr hv)) hne_u
      have h1 := vulnerable_subst_prefix_preserve hinv (d := d) (d' := d'')
        (u := u) (m := w) (w1 := v1) (w2 := v2) hnot (safeReplacement_of_not_mem hd''_u) hd''_w
      have h2 := vulnerable_subst_prefix_preserve hinv (d := e) (d' := d'')
        (u := substData d e u) (m := w) (w1 := v1) (w2 := v2) hnot_e_sub
        (safeReplacement_of_not_mem hd''_sub) hd''_w
      rw [substData_trans_fresh u hne_u] at h2
      exact Iff.trans h1.symm h2
    . rw [substData_of_not_mem hmd]
  have heq_sub_u : (forall v, fOutLz f ((u.length : Int) - (u_sub.length : Int)) (permWord (DataPerm.id D) u_sub) v =
        fOutL f u v) /\
      aifl f (permWord (DataPerm.id D) u_sub) = aifl f u /\
      (forall w v1 v2, fOutR f (u ++ w) v1 = fOutR f (u ++ w) v2 <->
        fOutR f (permWord (DataPerm.id D) u_sub ++ w) v1 = fOutR f (permWord (DataPerm.id D) u_sub ++ w) v2) := by
    refine And.intro (fun v => ?_) (And.intro ?_ ?_)
    . have hlen : (u.length : Int) - (u_sub.length : Int) = 0 := by
        simp [u_sub, permWord_length]
      rw [hlen, permWord_id, fOutLz, shiftFactored_zero]
      exact h41.1 v
    . rw [permWord_id]; exact h41.2
    . intro w v1 v2; rw [permWord_id]; exact hR_sub w v1 v2
  have hs1 : EquivF f (u ++ [(sigma, d)]) (u_sub ++ [(sigma, d)]) :=
    Exists.intro (DataPerm.id D) (by
      have hres := lemma11_part1_with hinv hn heq_sub_u.1 heq_sub_u.2.1 heq_sub_u.2.2 [(sigma, d)]
      simpa [permWord_id] using hres)
  let tau := DataPerm.swap d e'
  have hnd_sub : Not (LMem d (dataVals u_sub)) := by
    rw [hu_sub_eq]; exact not_mem_dataVals_substData hne_d u
  have hne'_sub : Not (LMem e' (dataVals u_sub)) := by
    rw [hu_sub_eq]; intro hmem
    simp only [LMem, dataVals, substData, List.map_map, List.mem_map] at hmem
    cases hmem with | intro p hp =>
    by_cases hpd : p.2 = d
    . simp only [Function.comp_def, hpd, ite_true] at hp; exact hne_e' hp.2
    . simp only [Function.comp_def, hpd, ite_false] at hp
      exact hne' (List.mem_map.mpr (Exists.intro p (And.intro hp.1 hp.2)))
  have htau_sub : permWord tau u_sub = u_sub := permWord_eq_self_of_id_on tau u_sub (fun x hx =>
    DataPerm.swap_other (fun h => hnd_sub (by rw [<- h]; exact hx))
      (fun h => hne'_sub (by rw [<- h]; exact hx)))
  have htau_eq : permWord tau (u_sub ++ [(sigma, d)]) = u_sub ++ [(sigma, e')] := by
    rw [permWord_append, htau_sub]; simp [permWord, tau, DataPerm.swap_left]
  have hs2 : EquivF f (u_sub ++ [(sigma, d)]) (u_sub ++ [(sigma, e')]) := by
    rw [<- htau_eq]; exact equivF_symm hinv (equivF_perm f tau (u_sub ++ [(sigma, d)]))
  have hs3 : EquivF f (u_sub ++ [(sigma, e')]) (u ++ [(sigma, e')]) := by
    have hs3' : EquivF f (u ++ [(sigma, e')]) (u_sub ++ [(sigma, e')]) :=
      Exists.intro (DataPerm.id D) (by
        have hres := lemma11_part1_with hinv hn heq_sub_u.1 heq_sub_u.2.1 heq_sub_u.2.2 [(sigma, e')]
        simpa [permWord_id] using hres)
    exact equivF_symm hinv hs3'
  exact equivF_trans hinv hs1 (equivF_trans hinv hs2 hs3)

/-- Lemma 11(2): appending non-influencing symbols to `EquivF`-equivalent prefixes preserves `EquivF`. -/
theorem lemma11_part2 {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {u1 u2 : Dataword Sigma D} {sigma : Sigma} {d1 d2 : D}
    (heq : EquivF f u1 u2)
    (h1 : Not (Influencing f d1 u1)) (h2 : Not (Influencing f d2 u2)) :
    EquivF f (u1 ++ [(sigma, d1)]) (u2 ++ [(sigma, d2)]) := by
  cases heq with | intro pi hpi =>
  let excl := d1 :: pi.toFun d2 :: (dataVals u1 ++ (dataVals u2).map pi.toFun)
  let e1 := Infinite.fresh excl
  have he1_not : Not (LMem e1 excl) := Infinite.fresh_not_mem excl
  have hne_e1u1 : Not (LMem e1 (dataVals u1)) := fun h =>
    he1_not (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl h))))
  have hne_e1piu2 : Not (LMem e1 ((dataVals u2).map pi.toFun)) := fun h =>
    he1_not (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h))))
  let e2 := pi.invFun e1
  have hne_e2u2 : Not (LMem e2 (dataVals u2)) := fun h => hne_e1piu2 (by
    rw [LMem, List.mem_map]
    simp only [LMem, dataVals, List.mem_map] at h
    cases h with | intro p hp =>
    have hp2 : LMem p.2 (dataVals u2) := List.mem_map.mpr (Exists.intro p (And.intro hp.1 rfl))
    refine Exists.intro p.2 (And.intro hp2 ?_)
    rw [hp.2]; exact pi.right_inv e1)
  have hs1 : EquivF f (u1 ++ [(sigma, d1)]) (u1 ++ [(sigma, e1)]) :=
    equivF_append_singleton_non_infl hinv hn h1 hne_e1u1
  have hs2 : EquivF f (u1 ++ [(sigma, e1)]) (u2 ++ [(sigma, e2)]) :=
    Exists.intro pi (by
      have hres := lemma11_part1_with hinv hn hpi.1 hpi.2.1 hpi.2.2 [(sigma, e1)]
      simpa [permWord, e2, DataPerm.symm] using hres)
  have hs3 : EquivF f (u2 ++ [(sigma, e2)]) (u2 ++ [(sigma, d2)]) :=
    equivF_symm hinv (equivF_append_singleton_non_infl hinv hn h2 hne_e2u2)
  exact equivF_trans hinv hs1 (equivF_trans hinv hs2 hs3)

end ReplacementAndCongruenceConsequences

end PNP.Praveen20
