/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20DatawordTransducerCore

/-!
# Fundamental Factored-Output Properties (Praveen 2020, Lemmas 40, 43, 45, 46)

Formalizes the origin-data localization and factored-output re-projection properties from
Section 4.1 and Appendix A of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. Origin-data localization (`dataVal_mem_of_mem_fOutR`, `dataVal_mem_of_mem_fOutMid`) and
   `lemma40_vulnerable_mem`.
2. Prefix/suffix re-factoring (`lemma43_part1` through `lemma43_part4`), right-context merge
   converse (`lemma45_merge_right`), and middle-block data bounds (`lemma46_mid_dataVals`).
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Fundamental Factored-Output Properties (`Lemmas 40, 43, 45, 46`) -/

section FactoredOutputLemmas

/-- Helper: every element occurring in `collapseAbstract xs` already occurred in `xs`. -/
theorem mem_of_mem_collapseAbstract {Gamma D : Type} {a : FactoredAtom Gamma D}
    {xs : List (FactoredAtom Gamma D)} (h : LMem a (collapseAbstract xs)) : LMem a xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
      simp only [collapseAbstract] at h
      cases x with
      | concrete g d o =>
          simp only [consCollapse, List.mem_cons] at h
          rcases h with rfl | h'
          . exact List.mem_cons_self ..
          . exact List.mem_cons_of_mem _ (ih h')
      | abstract u =>
          cases hc : collapseAbstract xs with
          | nil =>
              rw [hc] at h; simp only [consCollapse, List.mem_cons] at h
              rcases h with rfl | h'
              . exact List.mem_cons_self ..
              . cases h'
          | cons y ys =>
              rw [hc] at h
              cases y with
              | concrete _ _ _ =>
                  simp only [consCollapse] at h
                  rcases List.mem_cons.mp h with rfl | h'
                  . exact List.mem_cons_self ..
                  . exact List.mem_cons_of_mem _ (ih (by rw [hc]; exact h'))
              | abstract v =>
                  by_cases huv : u = v
                  . subst huv
                    simp only [consCollapse, ite_true] at h
                    rcases List.mem_cons.mp h with rfl | h'
                    . exact List.mem_cons_self ..
                    . exact List.mem_cons_of_mem _
                        (ih (by rw [hc]; exact List.mem_cons_of_mem _ h'))
                  . simp only [consCollapse, huv, ite_false] at h
                    rcases List.mem_cons.mp h with rfl | h'
                    . exact List.mem_cons_self ..
                    . exact List.mem_cons_of_mem _ (ih (by rw [hc]; exact h'))

/-- Helper: `LMem (.concrete g d o) (factorOut3 maskL maskM maskR nL nM out)` implies
    `LMem (g, d, o') out` with `o = Int.ofNat o'`. -/
theorem mem_concrete_of_factorOut3 {Gamma D : Type} {maskL maskM maskR : Bool} {nL nM : Nat}
    {out : OriginWord Gamma D} {g : Gamma} {d : D} {o : Int}
    (h : LMem (.concrete g d o) (factorOut3 maskL maskM maskR nL nM out)) :
    Exists fun o' : Nat => o = Int.ofNat o' /\ LMem (g, d, o') out /\
      ((o' <= nL /\ maskL = false) \/
       (Not (o' <= nL) /\ o' <= nL + nM /\ maskM = false) \/
       (Not (o' <= nL + nM) /\ maskR = false)) := by
  have hm := mem_of_mem_collapseAbstract h
  cases List.mem_map.mp hm with | intro t ht =>
  cases t with | mk gt rest =>
  cases rest with | mk dt ot =>
  have heq := ht.2
  unfold maskAtom3 at heq
  by_cases h1 : ot <= nL
  . simp only [h1, ite_true] at heq
    cases hml : maskL
    . simp only [hml, Bool.false_eq_true, ite_false] at heq
      cases heq
      exact Exists.intro ot (And.intro rfl (And.intro ht.1 (Or.inl (And.intro h1 rfl))))
    . simp only [hml, ite_true] at heq; cases heq
  . by_cases h2 : ot <= nL + nM
    . simp only [h1, ite_false, h2, ite_true] at heq
      cases hmm : maskM
      . simp only [hmm, Bool.false_eq_true, ite_false] at heq
        cases heq
        exact Exists.intro ot
          (And.intro rfl (And.intro ht.1 (Or.inr (Or.inl (And.intro h1 (And.intro h2 rfl))))))
      . simp only [hmm, ite_true] at heq; cases heq
    . simp only [h1, ite_false, h2, ite_false] at heq
      cases hmr : maskR
      . simp only [hmr, Bool.false_eq_true, ite_false] at heq
        cases heq
        exact Exists.intro ot
          (And.intro rfl (And.intro ht.1 (Or.inr (Or.inr (And.intro h2 rfl)))))
      . simp only [hmr, ite_true] at heq; cases heq

/-- Helper: if `(w1 ++ w2)[i - 1]? = some (s, d)` and `1 <= i <= w1.length`, then `d` occurs in `w1`. -/
private theorem mem_dataVals_of_getElem?_le {Sigma D : Type} {w1 w2 : Dataword Sigma D}
    {i : Nat} {s : Sigma} {d : D} (hi1 : 1 <= i) (hin : i <= w1.length)
    (hget : (w1 ++ w2)[i - 1]? = some (s, d)) : LMem d (dataVals w1) := by
  have hlt : i - 1 < w1.length := by omega
  have hlt2 : i - 1 < (w1 ++ w2).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt2, List.getElem_append_left hlt] at hget
  injection hget with hpair
  exact List.mem_map.mpr (Exists.intro (w1[i - 1]'hlt)
    (And.intro (List.getElem_mem hlt) (by rw [hpair])))

/-- Without data peeking, any concrete atom in `fOutR f u v` has data value in `u` and
    origin in `[1, |u|]`. -/
theorem dataVal_mem_of_mem_fOutR {Sigma Gamma D : Type} {f : Transduction Sigma Gamma D}
    (hn : WithoutDataPeeking f) {u v : Dataword Sigma D} {g : Gamma} {d : D} {o : Int}
    (h : LMem (.concrete g d o) (fOutR f u v)) :
    LMem d (dataVals u) /\ Exists fun o' : Nat => o = Int.ofNat o' /\ 1 <= o' /\ o' <= u.length := by
  unfold fOutR factorOut2 at h
  cases mem_concrete_of_factorOut3 h with | intro o' ho' =>
  have ho_le : o' <= u.length := by
    rcases ho'.2.2 with h1 | h2 | h3
    . exact h1.1
    . omega
    . cases h3.2
  have hv := f.origins_valid (u ++ v) g d o' ho'.2.1
  cases hn (u ++ v) g d o' ho'.2.1 with | intro i hi =>
  cases hi.2.2 with | intro s hs =>
  have hmem := mem_dataVals_of_getElem?_le hi.1 (Nat.le_trans hi.2.1 ho_le) hs
  exact And.intro hmem (Exists.intro o' (And.intro ho'.1 (And.intro hv.1 ho_le)))

/-- Without data peeking, any concrete atom in `fOutMid f u v w` has data value in `u ++ v` and
    origin in `[|u| + 1, |u| + |v|]`. -/
theorem dataVal_mem_of_mem_fOutMid {Sigma Gamma D : Type} {f : Transduction Sigma Gamma D}
    (hn : WithoutDataPeeking f) {u v w : Dataword Sigma D} {g : Gamma} {d : D} {o : Int}
    (h : LMem (.concrete g d o) (fOutMid f u v w)) :
    LMem d (dataVals (u ++ v)) /\
      Exists fun o' : Nat => o = Int.ofNat o' /\ u.length < o' /\ o' <= u.length + v.length := by
  unfold fOutMid at h
  cases mem_concrete_of_factorOut3 h with | intro o' ho' =>
  have hbounds : Not (o' <= u.length) /\ o' <= u.length + v.length := by
    rcases ho'.2.2 with h1 | h2 | h3
    . cases h1.2
    . exact And.intro h2.1 h2.2.1
    . cases h3.2
  cases hn (u ++ v ++ w) g d o' ho'.2.1 with | intro i hi =>
  cases hi.2.2 with | intro s hs =>
  have hs' : ((u ++ v) ++ w)[i - 1]? = some (s, d) := hs
  have hle : i <= (u ++ v).length := by simp only [List.length_append]; omega
  have hmem := mem_dataVals_of_getElem?_le hi.1 hle hs'
  exact And.intro hmem (Exists.intro o' (And.intro ho'.1 (And.intro (by omega) hbounds.2)))

/-- `permFactored pi xs = xs` whenever `pi` fixes every concrete data value in `xs`. -/
theorem permFactored_eq_self_of_id_on {Gamma D : Type} (pi : DataPerm D)
    (xs : List (FactoredAtom Gamma D))
    (hid : forall g d o, LMem (.concrete g d o) xs -> pi.toFun d = d) :
    permFactored pi xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have ih' := ih (fun g d o hm => hid g d o (List.mem_cons_of_mem _ hm))
      cases x with
      | abstract a =>
          change FactoredAtom.abstract a :: permFactored pi xs = FactoredAtom.abstract a :: xs
          rw [ih']
      | concrete g d o =>
          have hfx := hid g d o (List.mem_cons_self ..)
          change FactoredAtom.concrete g (pi.toFun d) o :: permFactored pi xs =
            FactoredAtom.concrete g d o :: xs
          rw [hfx, ih']

/-- `substData d d' w` never contains `d` when `d' != d`. -/
theorem not_mem_dataVals_substData {Sigma D : Type} [DecidableEq D] {d d' : D}
    (hne : Not (d' = d)) (w : Dataword Sigma D) : Not (LMem d (dataVals (substData d d' w))) := by
  intro hm
  simp only [dataVals, substData, List.map_map, List.mem_map] at hm
  cases hm with | intro p hp =>
  have hpeq : (if p.2 = d then d' else p.2) = d := hp.2
  by_cases hpd : p.2 = d
  . have h1 : (if p.2 = d then d' else p.2) = d' := by simp [hpd]
    rw [h1] at hpeq; exact hne hpeq
  . have h1 : (if p.2 = d then d' else p.2) = p.2 := by simp [hpd]
    rw [h1] at hpeq; exact hpd hpeq

/-- Lemma 40: for permutation-invariant `f` without data peeking, any `f`-vulnerable value in `u`
    must occur in `u`. -/
theorem lemma40_vulnerable_mem {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {d : D} {u : Dataword Sigma D} (hv : Vulnerable f d u) : LMem d (dataVals u) := by
  by_cases hmem : LMem d (dataVals u)
  . exact hmem
  . exfalso
    cases hv with | intro u' hu' =>
    cases hu' with | intro v hv1 =>
    cases hv1 with | intro d' hd' =>
    rcases safeReplacement_iff.mp hd'.2.1 with rfl | hd_not | hd'_not
    . rw [substData_self] at hd'; exact hd'.2.2 rfl
    . have hnv : Not (LMem d (dataVals v)) := fun hm => hd_not (by
        simp only [LMem, dataVals, List.map_append, List.mem_append]; exact Or.inr hm)
      rw [substData_of_not_mem hnv] at hd'; exact hd'.2.2 rfl
    . have hnuu' : Not (LMem d (dataVals (u ++ u'))) := by
        simp only [LMem, dataVals, List.map_append, List.mem_append]
        intro hm; rcases hm with hm1 | hm2
        . exact hmem hm1
        . exact hd'.1 hm2
      have hnuu'_d' : Not (LMem d' (dataVals (u ++ u'))) := fun hm => by
        simp only [LMem, dataVals, List.map_append, List.mem_append] at hm
        exact hd'_not (by
          simp only [LMem, dataVals, List.map_append, List.mem_append]
          exact Or.inl hm)
      have hnv_d' : Not (LMem d' (dataVals v)) := fun hm =>
        hd'_not (by
          simp only [LMem, dataVals, List.map_append, List.mem_append]
          exact Or.inr hm)
      let pi := DataPerm.swap d d'
      have hpi_uu' : permWord pi (u ++ u') = u ++ u' :=
        permWord_eq_self_of_id_on pi (u ++ u') (fun x hx => DataPerm.swap_other
          (fun h => hnuu' (by rw [<- h]; exact hx)) (fun h => hnuu'_d' (by rw [<- h]; exact hx)))
      have hpi_v : permWord pi v = substData d d' v := permWord_swap_eq_substData hnv_d'
      have hpi_out : permFactored pi (fOutR f (u ++ u') v) = fOutR f (u ++ u') v := by
        refine permFactored_eq_self_of_id_on pi (fOutR f (u ++ u') v) (fun g x o hmx => ?_)
        have hxd := (dataVal_mem_of_mem_fOutR hn hmx).1
        exact DataPerm.swap_other
          (fun h => hnuu' (by rw [<- h]; exact hxd)) (fun h => hnuu'_d' (by rw [<- h]; exact hxd))
      have h38 := lemma38_fOutR_perm hinv pi (u ++ u') v
      rw [hpi_uu', hpi_v, hpi_out] at h38
      exact hd'.2.2 h38.symm

/-- Helper for Lemma 43: relabels a factored list with a function fixing `.abstract`. -/
private theorem recollapse_factorOut3 {Gamma D : Type}
    (maskL1 maskM1 maskR1 maskL2 maskM2 maskR2 : Bool)
    (nL1 nM1 nL2 nM2 : Nat) (out : OriginWord Gamma D)
    (g : FactoredAtom Gamma D -> FactoredAtom Gamma D)
    (hgfix : forall a, g (.abstract a) = .abstract a)
    (hgmask : forall t, LMem t out ->
      g (maskAtom3 maskL1 maskM1 maskR1 nL1 nM1 t) = maskAtom3 maskL2 maskM2 maskR2 nL2 nM2 t) :
    collapseAbstract ((factorOut3 maskL1 maskM1 maskR1 nL1 nM1 out).map g) =
      factorOut3 maskL2 maskM2 maskR2 nL2 nM2 out := by
  unfold factorOut3
  rw [<- collapseAbstract_map_of_fix_abstract g hgfix]
  congr 1; rw [List.map_map]; exact List.map_congr_left (fun t ht => hgmask t ht)

/-- Helper: `shiftAtom z` commutes with threshold masking when `z = n1 - n2`. -/
private theorem recollapse_shift_factorOut3 {Gamma D : Type}
    (maskL1 maskM1 maskR1 maskL2 maskM2 maskR2 : Bool)
    (nL1 nM1 nL2 nM2 : Nat) (z : Int) (out : OriginWord Gamma D)
    (g : FactoredAtom Gamma D -> FactoredAtom Gamma D)
    (hgfix : forall a, g (.abstract a) = .abstract a)
    (hgmask : forall t, LMem t out ->
      g (shiftAtom z (maskAtom3 maskL1 maskM1 maskR1 nL1 nM1 t)) =
        shiftAtom z (maskAtom3 maskL2 maskM2 maskR2 nL2 nM2 t)) :
    collapseAbstract ((shiftFactored z (factorOut3 maskL1 maskM1 maskR1 nL1 nM1 out)).map g) =
      shiftFactored z (factorOut3 maskL2 maskM2 maskR2 nL2 nM2 out) := by
  unfold factorOut3
  rw [shiftFactored_collapseAbstract, <- collapseAbstract_map_of_fix_abstract g hgfix]
  rw [shiftFactored_collapseAbstract]
  congr 1; simp only [shiftFactored, List.map_map]; exact List.map_congr_left (fun t ht => hgmask t ht)

/-- Helper: mask concrete origins strictly above `cut` to `.abstract .right`. -/
private def maskAboveToRight {Gamma D : Type} (cut : Int) :
    FactoredAtom Gamma D -> FactoredAtom Gamma D
  | .concrete c d o => if o > cut then .abstract .right else .concrete c d o
  | .abstract a => .abstract a

/-- Helper: mask concrete origins at or below `cut` to `.abstract .left`. -/
private def maskLeToLeft {Gamma D : Type} (cut : Int) :
    FactoredAtom Gamma D -> FactoredAtom Gamma D
  | .concrete c d o => if o <= cut then .abstract .left else .concrete c d o
  | .abstract a => .abstract a

/-- Helper: `collapseAbstract ((fOutL f u1 (u ++ v)).map (maskAboveToRight cut)) = fOutMid f u1 u v`. -/
private theorem fOutL_map_maskAboveToRight {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u1 u v : Dataword Sigma D) :
    collapseAbstract ((fOutL f u1 (u ++ v)).map (maskAboveToRight (Int.ofNat (u1.length + u.length)))) =
      fOutMid f u1 u v := by
  unfold fOutL fOutMid factorOut2
  rw [List.append_assoc]
  refine recollapse_factorOut3 true false false true false true u1.length 0 u1.length u.length
    (f.run (u1 ++ (u ++ v))) (maskAboveToRight _) (fun _ => rfl) (fun t _ => ?_)
  unfold maskAtom3
  by_cases h1 : t.2.2 <= u1.length
  . simp [h1, maskAboveToRight]
  . by_cases h2 : t.2.2 <= u1.length + u.length
    . simp only [h1, Nat.add_zero, ite_false, h2, ite_true, Bool.false_eq_true, maskAboveToRight,
        Int.ofNat_eq_natCast]
      split <;> first | rfl | omega
    . simp only [h1, Nat.add_zero, ite_false, h2, ite_false, Bool.false_eq_true, maskAboveToRight,
        Int.ofNat_eq_natCast]
      split <;> first | rfl | omega

/-- Helper: `collapseAbstract ((fOutLz f z u2 (u ++ v)).map (maskAboveToRight cut)) = fOutMidz f z u2 u v`. -/
private theorem fOutLz_map_maskAboveToRight {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u1 u2 u v : Dataword Sigma D) :
    collapseAbstract ((fOutLz f ((u1.length : Int) - (u2.length : Int)) u2 (u ++ v)).map
        (maskAboveToRight (Int.ofNat (u1.length + u.length)))) =
      fOutMidz f ((u1.length : Int) - (u2.length : Int)) u2 u v := by
  unfold fOutLz fOutL fOutMidz fOutMid factorOut2
  rw [List.append_assoc]
  refine recollapse_shift_factorOut3 true false false true false true u2.length 0 u2.length u.length
    ((u1.length : Int) - (u2.length : Int)) (f.run (u2 ++ (u ++ v)))
    (maskAboveToRight _) (fun _ => rfl) (fun t _ => ?_)
  unfold maskAtom3 shiftAtom
  by_cases h1 : t.2.2 <= u2.length
  . simp [h1, maskAboveToRight]
  . by_cases h2 : t.2.2 <= u2.length + u.length
    . simp only [h1, Nat.add_zero, ite_false, h2, ite_true, Bool.false_eq_true, maskAboveToRight,
        Int.ofNat_eq_natCast]
      split <;> first | rfl | omega
    . simp only [h1, Nat.add_zero, ite_false, h2, ite_false, Bool.false_eq_true, maskAboveToRight,
        Int.ofNat_eq_natCast]
      split <;> first | rfl | omega

/-- Lemma 43(1): `f(u1_bar | u v) = f_z(u2_bar | u v)` implies
    `f(u1_bar | u | v_bar) = f_z(u2_bar | u | v_bar)` for `z = |u1| - |u2|`. -/
theorem lemma43_part1 {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    {u u1 u2 v : Dataword Sigma D}
    (h : fOutL f u1 (u ++ v) = fOutLz f ((u1.length : Int) - (u2.length : Int)) u2 (u ++ v)) :
    fOutMid f u1 u v = fOutMidz f ((u1.length : Int) - (u2.length : Int)) u2 u v := by
  have hc := congrArg (fun xs => collapseAbstract (xs.map (maskAboveToRight (Int.ofNat (u1.length + u.length))))) h
  rwa [fOutL_map_maskAboveToRight, fOutLz_map_maskAboveToRight] at hc

/-- Lemma 43(2): `f(u1_bar | u v) = f_z(u2_bar | u v)` implies
    `f((u1 u)_bar | v) = f_z((u2 u)_bar | v)` for `z = |u1| - |u2|`. -/
theorem lemma43_part2 {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    {u u1 u2 v : Dataword Sigma D}
    (h : fOutL f u1 (u ++ v) = fOutLz f ((u1.length : Int) - (u2.length : Int)) u2 (u ++ v)) :
    fOutL f (u1 ++ u) v =
      fOutLz f ((u1.length : Int) - (u2.length : Int)) (u2 ++ u) v := by
  let g := maskLeToLeft (Gamma := Gamma) (D := D) (Int.ofNat (u1.length + u.length))
  have hc := congrArg (fun xs => collapseAbstract (xs.map g)) h
  have hL : collapseAbstract ((fOutL f u1 (u ++ v)).map g) = fOutL f (u1 ++ u) v := by
    unfold fOutL factorOut2
    rw [List.append_assoc]
    refine recollapse_factorOut3 true false false true false false u1.length 0 (u1 ++ u).length 0
      (f.run (u1 ++ (u ++ v))) g (fun _ => rfl) (fun t _ => ?_)
    unfold maskAtom3
    by_cases h1 : t.2.2 <= u1.length
    . have h1u : t.2.2 <= (u1 ++ u).length := by simp only [List.length_append]; omega
      simp only [h1, ite_true, h1u, g, maskLeToLeft]
    . by_cases h2 : t.2.2 <= (u1 ++ u).length
      . simp only [h1, Nat.add_zero, ite_false, h2, ite_true, Bool.false_eq_true, g, maskLeToLeft,
          Int.ofNat_eq_natCast]
        simp only [List.length_append] at h2
        split <;> first | rfl | omega
      . simp only [h1, Nat.add_zero, ite_false, h2, Bool.false_eq_true, g, maskLeToLeft,
          Int.ofNat_eq_natCast]
        simp only [List.length_append] at h2
        split <;> first | rfl | omega
  have hR : collapseAbstract ((fOutLz f ((u1.length : Int) - (u2.length : Int)) u2 (u ++ v)).map g) =
      fOutLz f ((u1.length : Int) - (u2.length : Int)) (u2 ++ u) v := by
    unfold fOutLz fOutL factorOut2
    rw [List.append_assoc]
    refine recollapse_shift_factorOut3 true false false true false false u2.length 0
      (u2 ++ u).length 0 ((u1.length : Int) - (u2.length : Int))
      (f.run (u2 ++ (u ++ v))) g (fun _ => rfl) (fun t _ => ?_)
    unfold maskAtom3 shiftAtom
    by_cases h1 : t.2.2 <= u2.length
    . have h1u : t.2.2 <= (u2 ++ u).length := by simp only [List.length_append]; omega
      simp only [h1, ite_true, h1u, g, maskLeToLeft]
    . by_cases h2 : t.2.2 <= (u2 ++ u).length
      . simp only [h1, Nat.add_zero, ite_false, h2, ite_true, Bool.false_eq_true, g, maskLeToLeft,
          Int.ofNat_eq_natCast]
        simp only [List.length_append] at h2
        split <;> first | rfl | omega
      . simp only [h1, Nat.add_zero, ite_false, h2, ite_false, Bool.false_eq_true, g, maskLeToLeft,
          Int.ofNat_eq_natCast]
        simp only [List.length_append] at h2
        split <;> first | rfl | omega
  rw [hL, hR] at hc; exact hc

/-- Helper: `collapseAbstract ((fOutR f (u ++ v) w).map (maskAboveToRight (Int.ofNat u.length)))`
    equals `fOutR f u (v ++ w)`. -/
private theorem fOutR_map_maskAboveToRight {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u v w : Dataword Sigma D) :
    collapseAbstract ((fOutR f (u ++ v) w).map (maskAboveToRight (Int.ofNat u.length))) =
      fOutR f u (v ++ w) := by
  unfold fOutR factorOut2
  rw [List.append_assoc]
  refine recollapse_factorOut3 false false true false false true (u ++ v).length 0 u.length 0
    (f.run (u ++ (v ++ w))) (maskAboveToRight _) (fun _ => rfl) (fun t _ => ?_)
  unfold maskAtom3
  by_cases h1 : t.2.2 <= u.length
  . have h1uv : t.2.2 <= (u ++ v).length := by simp only [List.length_append]; omega
    simp only [h1uv, ite_true, h1, Bool.false_eq_true, ite_false, maskAboveToRight,
      Int.ofNat_eq_natCast]
    split <;> first | rfl | omega
  . by_cases h1uv : t.2.2 <= (u ++ v).length
    . simp only [h1uv, ite_true, Nat.add_zero, h1, ite_false, Bool.false_eq_true, maskAboveToRight,
        Int.ofNat_eq_natCast]
      split <;> first | rfl | omega
    . simp only [h1uv, Nat.add_zero, ite_false, h1, ite_true, maskAboveToRight]

/-- Helper: `collapseAbstract ((fOutR f (u ++ v) w).map (maskLeToLeft (Int.ofNat u.length))) = fOutMid f u v w`. -/
private theorem fOutR_map_maskLeToLeft {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u v w : Dataword Sigma D) :
    collapseAbstract ((fOutR f (u ++ v) w).map (maskLeToLeft (Int.ofNat u.length))) =
      fOutMid f u v w := by
  unfold fOutR fOutMid factorOut2
  refine recollapse_factorOut3 false false true true false true (u ++ v).length 0 u.length v.length
    (f.run (u ++ v ++ w)) (maskLeToLeft _) (fun _ => rfl) (fun t _ => ?_)
  unfold maskAtom3
  by_cases h1 : t.2.2 <= u.length
  . have h1uv : t.2.2 <= (u ++ v).length := by simp only [List.length_append]; omega
    simp only [h1uv, ite_true, h1, Bool.false_eq_true, ite_false, maskLeToLeft,
      Int.ofNat_eq_natCast]
    split <;> first | rfl | omega
  . by_cases h1uv : t.2.2 <= (u ++ v).length
    . have h2 : t.2.2 <= u.length + v.length := by simp only [List.length_append] at h1uv; exact h1uv
      simp only [h1uv, ite_true, Nat.add_zero, h1, ite_false, h2, Bool.false_eq_true, maskLeToLeft,
        Int.ofNat_eq_natCast]
      split <;> first | rfl | omega
    . have h2 : Not (t.2.2 <= u.length + v.length) := by simp only [List.length_append] at h1uv; exact h1uv
      simp [h1, h2, maskLeToLeft]

/-- Lemma 43(3): `f(u v | v1_bar) = f(u v | v2_bar)` implies `f(u | (v v1)_bar) = f(u | (v v2)_bar)`. -/
theorem lemma43_part3 {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    {u v v1 v2 : Dataword Sigma D}
    (h : fOutR f (u ++ v) v1 = fOutR f (u ++ v) v2) :
    fOutR f u (v ++ v1) = fOutR f u (v ++ v2) := by
  have hc := congrArg (fun xs => collapseAbstract (xs.map (maskAboveToRight (Int.ofNat u.length)))) h
  rwa [fOutR_map_maskAboveToRight, fOutR_map_maskAboveToRight] at hc

/-- Lemma 43(4): `f(u v | v1_bar) = f(u v | v2_bar)` implies
    `f(u_bar | v | v1_bar) = f(u_bar | v | v2_bar)`. -/
theorem lemma43_part4 {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    {u v v1 v2 : Dataword Sigma D}
    (h : fOutR f (u ++ v) v1 = fOutR f (u ++ v) v2) :
    fOutMid f u v v1 = fOutMid f u v v2 := by
  have hc := congrArg (fun xs => collapseAbstract (xs.map (maskLeToLeft (Int.ofNat u.length)))) h
  rwa [fOutR_map_maskLeToLeft, fOutR_map_maskLeToLeft] at hc

/-- Helper for Lemma 45: invariant that `xs` only uses `.abstract .right` with no adjacent duplicates. -/
private def onlyRightAbs {Gamma D : Type} : List (FactoredAtom Gamma D) -> Prop
  | [] => True
  | .concrete _ _ _ :: xs => onlyRightAbs xs
  | .abstract .right :: .abstract .right :: _ => False
  | .abstract .right :: xs => onlyRightAbs xs
  | .abstract _ :: _ => False

/-- Helper for Lemma 45: tail of a `onlyRightAbs` list also satisfies `onlyRightAbs`. -/
private theorem onlyRightAbs_tail {Gamma D : Type} {x : FactoredAtom Gamma D}
    {xs : List (FactoredAtom Gamma D)} (h : onlyRightAbs (x :: xs)) : onlyRightAbs xs := by
  cases x with
  | concrete _ _ _ => exact h
  | abstract a =>
      cases a with
      | left => exact False.elim h
      | middle => exact False.elim h
      | right =>
          cases xs with
          | nil => exact trivial
          | cons y ys =>
              cases y with
              | concrete _ _ _ => exact h
              | abstract b =>
                  cases b with
                  | left => exact False.elim h
                  | middle => exact False.elim h
                  | right => exact False.elim h

/-- Helper for Lemma 45: `fOutR` outputs always satisfy `onlyRightAbs`. -/
private theorem onlyRightAbs_fOutR {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    (u v : Dataword Sigma D) : onlyRightAbs (fOutR f u v) := by
  suffices h : forall xs : List (FactoredAtom Gamma D),
      (forall a, LMem a xs -> match a with
        | .concrete _ _ _ => True
        | .abstract .right => True
        | .abstract _ => False) ->
      onlyRightAbs (collapseAbstract xs) by
    refine h _ (fun a ha => ?_)
    cases List.mem_map.mp ha with | intro t ht =>
    rw [<- ht.2]; unfold maskAtom3
    by_cases h1 : t.2.2 <= u.length
    . simp only [h1, ite_true]; exact trivial
    . by_cases h2 : t.2.2 <= u.length + 0
      . simp only [h1, ite_false, h2, ite_true]; exact trivial
      . simp only [h1, ite_false, h2, ite_false]; exact trivial
  intro xs hx
  induction xs with
  | nil => exact trivial
  | cons x xs ih =>
      have hx0 := hx x (List.mem_cons_self ..)
      have hxt := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      simp only [collapseAbstract]
      cases x with
      | concrete _ _ _ => exact hxt
      | abstract b =>
          cases b with
          | left => exact False.elim hx0
          | middle => exact False.elim hx0
          | right =>
              cases hc : collapseAbstract xs with
              | nil => exact trivial
              | cons y ys =>
                  rw [hc] at hxt
                  cases y with
                  | concrete _ _ _ => exact hxt
                  | abstract c =>
                      cases c with
                      | left => exact False.elim hxt
                      | middle => exact False.elim hxt
                      | right => simp only [consCollapse, ite_true]; exact hxt

/-- Helper for Lemma 45: `collapseAbstract (xs.map (maskAboveToRight cut)) = []` implies `xs = []`. -/
private theorem nil_of_collapse_maskAboveToRight {Gamma D : Type} {cut : Int}
    {xs : List (FactoredAtom Gamma D)}
    (h : collapseAbstract (xs.map (maskAboveToRight cut)) = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
      simp only [List.map_cons, collapseAbstract] at h
      cases hx : maskAboveToRight cut x with
      | concrete _ _ _ => rw [hx] at h; simp [consCollapse] at h
      | abstract a =>
          rw [hx] at h
          cases hc : collapseAbstract (xs.map (maskAboveToRight cut)) with
          | nil => rw [hc] at h; simp [consCollapse] at h
          | cons y ys =>
              rw [hc] at h; cases y with
              | concrete _ _ _ => simp [consCollapse] at h
              | abstract b =>
                  by_cases hab : a = b <;> simp [consCollapse, hab] at h

/-- Helper for Lemma 45: `collapseAbstract (xs.map (maskLeToLeft cut)) = []` implies `xs = []`. -/
private theorem nil_of_collapse_maskLeToLeft {Gamma D : Type} {cut : Int}
    {xs : List (FactoredAtom Gamma D)}
    (h : collapseAbstract (xs.map (maskLeToLeft cut)) = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
      simp only [List.map_cons, collapseAbstract] at h
      cases hx : maskLeToLeft cut x with
      | concrete _ _ _ => rw [hx] at h; simp [consCollapse] at h
      | abstract a =>
          rw [hx] at h
          cases hc : collapseAbstract (xs.map (maskLeToLeft cut)) with
          | nil => rw [hc] at h; simp [consCollapse] at h
          | cons y ys =>
              rw [hc] at h; cases y with
              | concrete _ _ _ => simp [consCollapse] at h
              | abstract b =>
                  by_cases hab : a = b <;> simp [consCollapse, hab] at h

/-- Helper for Lemma 45: head characterization of `collapseAbstract (xs.map (maskAboveToRight cut))`. -/
private theorem head?_collapse_maskAboveToRight {Gamma D : Type} {cut : Int}
    {x : FactoredAtom Gamma D} {xs : List (FactoredAtom Gamma D)} (hor : onlyRightAbs (x :: xs)) :
    (match x with
      | .concrete g d o =>
          if o <= cut then
            (collapseAbstract ((x :: xs).map (maskAboveToRight cut))).head? = some (.concrete g d o)
          else
            (collapseAbstract ((x :: xs).map (maskAboveToRight cut))).head? = some (.abstract .right)
      | .abstract .right =>
          (collapseAbstract ((x :: xs).map (maskAboveToRight cut))).head? = some (.abstract .right)
      | .abstract _ => False) := by
  cases x with
  | concrete g d o =>
      by_cases hle : o <= cut
      . have hgt : Not (o > cut) := by omega
        simp only [hle, ite_true, List.map_cons, collapseAbstract, maskAboveToRight, hgt, ite_false,
          consCollapse, List.head?_cons]
      . have hgt : o > cut := by omega
        simp only [hle, ite_false, List.map_cons, collapseAbstract, maskAboveToRight, hgt, ite_true]
        cases hc : collapseAbstract (xs.map (maskAboveToRight cut)) with
        | nil => simp [consCollapse]
        | cons y ys =>
            cases y with
            | concrete _ _ _ => simp [consCollapse]
            | abstract b => by_cases hb : AbsOrigin.right = b <;> simp [consCollapse, hb]
  | abstract a =>
      cases a with
      | left => exact False.elim hor
      | middle => exact False.elim hor
      | right =>
          simp only [List.map_cons, collapseAbstract, maskAboveToRight]
          cases hc : collapseAbstract (xs.map (maskAboveToRight cut)) with
          | nil => simp [consCollapse]
          | cons y ys =>
              cases y with
              | concrete _ _ _ => simp [consCollapse]
              | abstract b => by_cases hb : AbsOrigin.right = b <;> simp [consCollapse, hb]

/-- Helper for Lemma 45: head characterization of `collapseAbstract (xs.map (maskLeToLeft cut))`. -/
private theorem head?_collapse_maskLeToLeft {Gamma D : Type} {cut : Int}
    {x : FactoredAtom Gamma D} {xs : List (FactoredAtom Gamma D)} (hor : onlyRightAbs (x :: xs)) :
    (match x with
      | .concrete g d o =>
          if o <= cut then
            (collapseAbstract ((x :: xs).map (maskLeToLeft cut))).head? = some (.abstract .left)
          else
            (collapseAbstract ((x :: xs).map (maskLeToLeft cut))).head? = some (.concrete g d o)
      | .abstract .right =>
          (collapseAbstract ((x :: xs).map (maskLeToLeft cut))).head? = some (.abstract .right)
      | .abstract _ => False) := by
  cases x with
  | concrete g d o =>
      by_cases hle : o <= cut
      . simp only [hle, ite_true, List.map_cons, collapseAbstract, maskLeToLeft]
        cases hc : collapseAbstract (xs.map (maskLeToLeft cut)) with
        | nil => simp [consCollapse]
        | cons y ys =>
            cases y with
            | concrete _ _ _ => simp [consCollapse]
            | abstract b => by_cases hb : AbsOrigin.left = b <;> simp [consCollapse, hb]
      . simp only [hle, ite_false, List.map_cons, collapseAbstract, maskLeToLeft, consCollapse,
          List.head?_cons]
  | abstract a =>
      cases a with
      | left => exact False.elim hor
      | middle => exact False.elim hor
      | right =>
          simp only [List.map_cons, collapseAbstract, maskLeToLeft]
          cases hc : collapseAbstract (xs.map (maskLeToLeft cut)) with
          | nil => simp [consCollapse]
          | cons y ys =>
              cases y with
              | concrete _ _ _ => simp [consCollapse]
              | abstract b => by_cases hb : AbsOrigin.right = b <;> simp [consCollapse, hb]

/-- Helper for Lemma 45: cancel `consCollapse (.abstract a)` when heads agree on `.abstract a`. -/
private theorem consCollapse_abstract_cancel {Gamma D : Type} (a : AbsOrigin)
    {l1 l2 : List (FactoredAtom Gamma D)}
    (heq : consCollapse (.abstract a) l1 = consCollapse (.abstract a) l2)
    (hhead : l1.head? = some (.abstract a) <-> l2.head? = some (.abstract a)) : l1 = l2 := by
  by_cases h1 : l1.head? = some (.abstract a)
  . have h2 := hhead.mp h1
    cases l1 with
    | nil => cases h1
    | cons x1 t1 =>
        cases l2 with
        | nil => cases h2
        | cons x2 t2 =>
            simp only [List.head?_cons, Option.some.injEq] at h1 h2
            subst h1; subst h2
            simpa [consCollapse] using heq
  . have h2 : Not (l2.head? = some (.abstract a)) := fun h => h1 (hhead.mpr h)
    have hnot : forall (l : List (FactoredAtom Gamma D)),
        Not (l.head? = some (.abstract a)) -> consCollapse (.abstract a) l = .abstract a :: l := by
      intro l hl; cases l with
      | nil => rfl
      | cons y ys =>
          cases y with
          | concrete _ _ _ => rfl
          | abstract b =>
              have hne : Not (a = b) := fun hab => hl (by simp [hab])
              simp [consCollapse, hne]
    rw [hnot l1 h1, hnot l2 h2] at heq
    exact (List.cons.inj heq).2

/-- Helper for Lemma 45: general list reconstruction from `maskAboveToRight` and `maskLeToLeft`. -/
private theorem eq_of_collapse_projections {Gamma D : Type} (cut : Int)
    (xs ys : List (FactoredAtom Gamma D))
    (hx : onlyRightAbs xs) (hy : onlyRightAbs ys)
    (hR : collapseAbstract (xs.map (maskAboveToRight cut)) =
          collapseAbstract (ys.map (maskAboveToRight cut)))
    (hL : collapseAbstract (xs.map (maskLeToLeft cut)) =
          collapseAbstract (ys.map (maskLeToLeft cut))) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.map_nil, collapseAbstract] at hL
      exact (nil_of_collapse_maskLeToLeft hL.symm).symm
  | cons x xs ih =>
      cases ys with
      | nil =>
          simp only [List.map_nil, collapseAbstract] at hL
          exact absurd (nil_of_collapse_maskLeToLeft hL) (by simp)
      | cons y ys =>
          have hx' : onlyRightAbs xs := onlyRightAbs_tail hx
          have hy' : onlyRightAbs ys := onlyRightAbs_tail hy
          have hAx := head?_collapse_maskAboveToRight (cut := cut) hx
          have hAy := head?_collapse_maskAboveToRight (cut := cut) hy
          have hBx := head?_collapse_maskLeToLeft (cut := cut) hx
          have hBy := head?_collapse_maskLeToLeft (cut := cut) hy
          have hheadA : (collapseAbstract ((x :: xs).map (maskAboveToRight cut))).head? =
              (collapseAbstract ((y :: ys).map (maskAboveToRight cut))).head? := congrArg List.head? hR
          have hheadB : (collapseAbstract ((x :: xs).map (maskLeToLeft cut))).head? =
              (collapseAbstract ((y :: ys).map (maskLeToLeft cut))).head? := congrArg List.head? hL
          have hxy : x = y := by
            cases x with
            | abstract ax =>
                cases ax with
                | left => exact False.elim hx
                | middle => exact False.elim hx
                | right =>
                    cases y with
                    | abstract ay =>
                        cases ay with
                        | left => exact False.elim hy
                        | middle => exact False.elim hy
                        | right => rfl
                    | concrete gy dy oy =>
                        by_cases hle : oy <= cut <;> simp only [hle, ite_true, ite_false] at hBy
                        . rw [hBx, hBy] at hheadB; cases hheadB
                        . rw [hBx, hBy] at hheadB; cases hheadB
            | concrete gx dx ox =>
                by_cases hxle : ox <= cut
                . simp only [hxle, ite_true] at hAx
                  cases y with
                  | abstract ay =>
                      cases ay with
                      | left => exact False.elim hy
                      | middle => exact False.elim hy
                      | right => rw [hAx, hAy] at hheadA; cases hheadA
                  | concrete gy dy oy =>
                      by_cases hyle : oy <= cut
                      . simp only [hyle, ite_true] at hAy
                        exact Option.some.inj (by rw [<- hAx, <- hAy]; exact hheadA)
                      . simp only [hyle, ite_false] at hAy
                        rw [hAx, hAy] at hheadA; cases hheadA
                . simp only [hxle, ite_false] at hBx
                  cases y with
                  | abstract ay =>
                      cases ay with
                      | left => exact False.elim hy
                      | middle => exact False.elim hy
                      | right => rw [hBx, hBy] at hheadB; cases hheadB
                  | concrete gy dy oy =>
                      by_cases hyle : oy <= cut
                      . simp only [hyle, ite_true] at hBy
                        rw [hBx, hBy] at hheadB; cases hheadB
                      . simp only [hyle, ite_false] at hBy
                        exact Option.some.inj (by rw [<- hBx, <- hBy]; exact hheadB)
          subst hxy
          have htail : forall (x0 : FactoredAtom Gamma D),
              onlyRightAbs (x0 :: xs) -> onlyRightAbs (x0 :: ys) ->
              collapseAbstract ((x0 :: xs).map (maskAboveToRight cut)) =
                collapseAbstract ((x0 :: ys).map (maskAboveToRight cut)) ->
              collapseAbstract ((x0 :: xs).map (maskLeToLeft cut)) =
                collapseAbstract ((x0 :: ys).map (maskLeToLeft cut)) ->
              collapseAbstract (xs.map (maskAboveToRight cut)) =
                collapseAbstract (ys.map (maskAboveToRight cut)) /\
              collapseAbstract (xs.map (maskLeToLeft cut)) =
                collapseAbstract (ys.map (maskLeToLeft cut)) := by
            intro x0 hx0 hy0 hR0 hL0
            have hheadL_of_R : collapseAbstract (xs.map (maskAboveToRight cut)) =
                collapseAbstract (ys.map (maskAboveToRight cut)) ->
                ((collapseAbstract (xs.map (maskLeToLeft cut))).head? = some (.abstract .left) <->
                 (collapseAbstract (ys.map (maskLeToLeft cut))).head? = some (.abstract .left)) := by
              intro hRt
              have hside : forall (zs : List (FactoredAtom Gamma D)), onlyRightAbs zs ->
                  ((collapseAbstract (zs.map (maskLeToLeft cut))).head? = some (.abstract .left) <->
                   Exists fun g => Exists fun d => Exists fun o =>
                     o <= cut /\ (collapseAbstract (zs.map (maskAboveToRight cut))).head? =
                       some (.concrete g d o)) := by
                intro zs hzs
                cases zs with
                | nil => simp [collapseAbstract]
                | cons z zs' =>
                    have hAz := head?_collapse_maskAboveToRight (cut := cut) hzs
                    have hBz := head?_collapse_maskLeToLeft (cut := cut) hzs
                    cases z with
                    | abstract az =>
                        cases az with
                        | left => exact False.elim hzs
                        | middle => exact False.elim hzs
                        | right =>
                            rw [hAz, hBz]
                            constructor
                            . intro hh; cases hh
                            . intro hh
                              cases hh with | intro _ hh1 =>
                              cases hh1 with | intro _ hh2 =>
                              cases hh2 with | intro _ hh3 =>
                              cases hh3.2
                    | concrete gz dz oz =>
                        by_cases hle : oz <= cut
                        . simp only [hle, ite_true] at hAz hBz
                          rw [hAz, hBz]
                          exact Iff.intro (fun _ => Exists.intro gz (Exists.intro dz (Exists.intro oz
                            (And.intro hle rfl)))) (fun _ => rfl)
                        . simp only [hle, ite_false] at hAz hBz
                          rw [hAz, hBz]
                          constructor
                          . intro hh; cases hh
                          . intro hh
                            cases hh with | intro _ hh1 =>
                            cases hh1 with | intro _ hh2 =>
                            cases hh2 with | intro _ hh3 =>
                            cases hh3.2
              rw [hside xs hx', hside ys hy', hRt]
            have hheadR_of_L : collapseAbstract (xs.map (maskLeToLeft cut)) =
                collapseAbstract (ys.map (maskLeToLeft cut)) ->
                ((collapseAbstract (xs.map (maskAboveToRight cut))).head? = some (.abstract .right) <->
                 (collapseAbstract (ys.map (maskAboveToRight cut))).head? = some (.abstract .right)) := by
              intro hLt
              have hside : forall (zs : List (FactoredAtom Gamma D)), onlyRightAbs zs ->
                  ((collapseAbstract (zs.map (maskAboveToRight cut))).head? = some (.abstract .right) <->
                   ((collapseAbstract (zs.map (maskLeToLeft cut))).head?.isSome /\
                    Not ((collapseAbstract (zs.map (maskLeToLeft cut))).head? = some (.abstract .left)))) := by
                intro zs hzs
                cases zs with
                | nil => simp [collapseAbstract]
                | cons z zs' =>
                    have hAz := head?_collapse_maskAboveToRight (cut := cut) hzs
                    have hBz := head?_collapse_maskLeToLeft (cut := cut) hzs
                    cases z with
                    | abstract az =>
                        cases az with
                        | left => exact False.elim hzs
                        | middle => exact False.elim hzs
                        | right => rw [hAz, hBz]; simp
                    | concrete gz dz oz =>
                        by_cases hle : oz <= cut
                        . simp only [hle, ite_true] at hAz hBz; rw [hAz, hBz]; simp
                        . simp only [hle, ite_false] at hAz hBz; rw [hAz, hBz]; simp
              rw [hside xs hx', hside ys hy', hLt]
            cases x0 with
            | concrete gx dx ox =>
                by_cases hle : ox <= cut
                . have hgt : Not (ox > cut) := by omega
                  simp only [List.map_cons, collapseAbstract, maskAboveToRight, hgt, ite_false,
                    consCollapse, List.cons.injEq] at hR0
                  have hRt := hR0.2
                  simp only [List.map_cons, collapseAbstract, maskLeToLeft, hle, ite_true] at hL0
                  exact And.intro hRt (consCollapse_abstract_cancel .left hL0 (hheadL_of_R hRt))
                . have hgt : ox > cut := by omega
                  simp only [List.map_cons, collapseAbstract, maskLeToLeft, hle, ite_false,
                    consCollapse, List.cons.injEq] at hL0
                  have hLt := hL0.2
                  simp only [List.map_cons, collapseAbstract, maskAboveToRight, hgt, ite_true] at hR0
                  exact And.intro (consCollapse_abstract_cancel .right hR0 (hheadR_of_L hLt)) hLt
            | abstract ax =>
                cases ax with
                | left => exact False.elim hx0
                | middle => exact False.elim hx0
                | right =>
                    have hnotR : forall zs : List (FactoredAtom Gamma D), onlyRightAbs (.abstract .right :: zs) ->
                        Not ((collapseAbstract (zs.map (maskLeToLeft cut))).head? = some (.abstract .right)) := by
                      intro zs hzs hhd
                      cases zs with
                      | nil => simp [collapseAbstract] at hhd
                      | cons z zs' =>
                          have hBz := head?_collapse_maskLeToLeft (cut := cut) (onlyRightAbs_tail hzs)
                          cases z with
                          | concrete _ _ oz =>
                              by_cases hle : oz <= cut
                              . simp only [hle, ite_true] at hBz; rw [hBz] at hhd; cases hhd
                              . simp only [hle, ite_false] at hBz; rw [hBz] at hhd; cases hhd
                          | abstract az =>
                              cases az with
                              | left => exact False.elim (onlyRightAbs_tail hzs)
                              | middle => exact False.elim (onlyRightAbs_tail hzs)
                              | right => exact False.elim hzs
                    have hL_eq : collapseAbstract (xs.map (maskLeToLeft cut)) =
                        collapseAbstract (ys.map (maskLeToLeft cut)) := by
                      simp only [List.map_cons, collapseAbstract, maskLeToLeft] at hL0
                      exact consCollapse_abstract_cancel .right hL0
                        (Iff.intro (fun h => absurd h (hnotR xs hx0)) (fun h => absurd h (hnotR ys hy0)))
                    simp only [List.map_cons, collapseAbstract, maskAboveToRight] at hR0
                    exact And.intro (consCollapse_abstract_cancel .right hR0 (hheadR_of_L hL_eq)) hL_eq
          have hsub := htail x hx hy hR hL
          congr 1; exact ih ys hx' hy' hsub.1 hsub.2

/-- Lemma 45: if `f(u_bar | v | w1_bar) = f(u_bar | v | w2_bar)` and
    `f(u | (v w1)_bar) = f(u | (v w2)_bar)`, then `f(u v | w1_bar) = f(u v | w2_bar)`. -/
theorem lemma45_merge_right {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    {u v w1 w2 : Dataword Sigma D}
    (hmid : fOutMid f u v w1 = fOutMid f u v w2)
    (hright : fOutR f u (v ++ w1) = fOutR f u (v ++ w2)) :
    fOutR f (u ++ v) w1 = fOutR f (u ++ v) w2 := by
  refine eq_of_collapse_projections (Int.ofNat u.length)
    (fOutR f (u ++ v) w1) (fOutR f (u ++ v) w2)
    (onlyRightAbs_fOutR f (u ++ v) w1) (onlyRightAbs_fOutR f (u ++ v) w2) ?_ ?_
  . rwa [fOutR_map_maskAboveToRight, fOutR_map_maskAboveToRight]
  . rwa [fOutR_map_maskLeToLeft, fOutR_map_maskLeToLeft]

/-- Lemma 46: without data peeking, every concrete data value occurring in
    `f(u_bar | (sigma, d) | v_bar)` is either `d` or `f`-memorable in `u`. -/
theorem lemma46_mid_dataVals {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hn : WithoutDataPeeking f)
    {u v : Dataword Sigma D} {sigma : Sigma} {d : D} {g : Gamma} {e : D} {o : Int}
    (hmem : LMem (.concrete g e o) (fOutMid f u [(sigma, d)] v)) :
    e = d \/ Memorable f e u := by
  have hm := dataVal_mem_of_mem_fOutMid hn hmem
  simp only [LMem, dataVals, List.map_append, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm.1 with hmu | rfl
  . by_cases hed : e = d
    . exact Or.inl hed
    . refine Or.inr (Exists.intro ((sigma, d) :: v) (Exists.intro (Infinite.fresh (dataVals u)) ?_))
      let e' := Infinite.fresh (dataVals u)
      have hne' : Not (LMem e' (dataVals u)) := Infinite.fresh_not_mem (dataVals u)
      have hne_ee' : Not (e' = e) := fun h => hne' (by rw [h]; exact hmu)
      refine And.intro (safeReplacement_of_not_mem hne') ?_
      intro heq
      have hsubLen : (substData e e' u).length = u.length := by simp [substData]
      have hmidEq := lemma43_part1 (u := [(sigma, d)]) f
        (by rw [show ((substData e e' u).length : Int) - (u.length : Int) = 0 by omega,
              fOutLz, shiftFactored_zero]
            exact heq)
      rw [show ((substData e e' u).length : Int) - (u.length : Int) = 0 by omega,
        fOutMidz, shiftFactored_zero] at hmidEq
      have hmemSub : LMem (.concrete g e o) (fOutMid f (substData e e' u) [(sigma, d)] v) := by
        rw [hmidEq]; exact hmem
      have hmSub := (dataVal_mem_of_mem_fOutMid hn hmemSub).1
      simp only [LMem, dataVals, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hmSub
      rcases hmSub with hsubu | heq'
      . exact not_mem_dataVals_substData hne_ee' u hsubu
      . exact hed heq'
  . exact Or.inl rfl

end FactoredOutputLemmas

end PNP.Praveen20
