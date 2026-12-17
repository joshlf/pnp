/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Slivovsky24QBFExpModelCore
import PNP.Slivovsky24SymInterpCore
import PNP.Slivovsky24CoordStratCore

/-!
# Slivovsky (SAT 2024): Coordinated Interpolation Correctness (`Proposition 13`)

This module completes Section 4.3 (`Proposition 13`) of Friedrich Slivovsky,
"Strategy Extraction by Interpolation", *SAT 2024*, LIPIcs Vol. 305, Article 28, pp. 28:1-28:20
(`doi:10.4230/LIPIcs.SAT.2024.28`), building on `PNP.Slivovsky24CoordStratCore`.

Specifically:
1. Full `CoordInv` preservation across `coordLevelStep` and `coordInterp` well-formedness/scoping.
2. Exact gate evaluation of `coordLineStep` and H-table agreement with `annMatchPrefix`.
3. Reverse-interpolant induction (`coordLevelOutputs_pointSem`), disjointness/monotonicity
   (`coordInterp_level0_excl`, `coordInterp_step_mono`, `coordInterp_excl`), and the main
   correctness theorems `prop13_coordInterp_is_nInterpolant` and `coordInterp_is_winningStrategy`.

All code uses pure Lean 4 core (`ml = 0`, `R = 0`, zero Mathlib imports).
-/

namespace PNP.Slivovsky24

open PNP.BussK14 (ite_true_of ite_false_of nat_strong_ind Clause Lit)

private theorem coordHStep_step {Phi : QBF} {pi : ExpResProof} {st : CoordState}
    {nodesNeg : List Gate} {outI negOut i m : Nat}
    (hinv : CoordInv Phi pi i st)
    (hnodes_st : Exists fun e : List Gate => nodesNeg = st.nodes ++ e)
    (hwf_n : wfNodes nodesNeg)
    (hout_gv : GateVarsIn nodesNeg (existBefore Phi (i + 1)) outI)
    (hneg_gv : GateVarsIn nodesNeg (existBefore Phi (i + 1)) negOut)
    (hneg_ev : forall tau, evalNode nodesNeg tau negOut = !(evalNode nodesNeg tau outI))
    {accH : Prod (List Gate) (List (List Nat))} {line : ExpResLine} {row : List Nat}
    (hm : m < pi.length) (hpi : pi[m]? = some line) (hrow : st.hTable[m]? = some row)
    (hrowlen : row.length = i + 1)
    (hrow_spec : forall t : Nat, t <= i -> GateVarsIn st.nodes (existBefore Phi t) (row.getD t 0) /\
      forall (tau : Nat -> Bool) (line' : ExpResLine), pi[m]? = some line' ->
        evalNode st.nodes tau (row.getD t 0) = annMatchPrefix (lineAnn line') st.nodes st.prevOuts tau t)
    (hext0 : Exists fun e : List Gate => accH.1 = [.const true, .const false] ++ e)
    (hwf : wfNodes accH.1) (hext_neg : Exists fun e : List Gate => accH.1 = nodesNeg ++ e)
    (hlen : accH.2.length = m)
    (hprev : forall r : Nat, r < m ->
      Exists fun row' : List Nat => accH.2[r]? = some row' /\ row'.length = i + 2 /\
        (forall t : Nat, t <= i -> Exists fun row0 : List Nat =>
          st.hTable[r]? = some row0 /\ row'.getD t 0 = row0.getD t 0) /\
        GateVarsIn accH.1 (existBefore Phi (i + 1)) (row'.getD (i + 1) 0) /\
        (forall (tau : Nat -> Bool) (line' : ExpResLine), pi[r]? = some line' ->
          evalNode accH.1 tau (row'.getD (i + 1) 0) =
            annMatchPrefix (lineAnn line') accH.1 (st.prevOuts ++ [outI]) tau (i + 1))) :
    let acc' := coordHStep i outI negOut accH (line, row)
    (Exists fun e : List Gate => acc'.1 = [.const true, .const false] ++ e) /\
      wfNodes acc'.1 /\ (Exists fun e : List Gate => acc'.1 = nodesNeg ++ e) /\ acc'.2.length = m + 1 /\
      forall r : Nat, r < m + 1 ->
        Exists fun row' : List Nat => acc'.2[r]? = some row' /\ row'.length = i + 2 /\
          (forall t : Nat, t <= i -> Exists fun row0 : List Nat =>
            st.hTable[r]? = some row0 /\ row'.getD t 0 = row0.getD t 0) /\
          GateVarsIn acc'.1 (existBefore Phi (i + 1)) (row'.getD (i + 1) 0) /\
          (forall (tau : Nat -> Bool) (line' : ExpResLine), pi[r]? = some line' ->
            evalNode acc'.1 tau (row'.getD (i + 1) 0) =
              annMatchPrefix (lineAnn line') acc'.1 (st.prevOuts ++ [outI]) tau (i + 1)) := by
  have hhi_st := (hrow_spec i (Nat.le_refl i)).1
  have hext_st : Exists fun e : List Gate => accH.1 = st.nodes ++ e := by
    match hext_neg, hnodes_st with
    | Exists.intro e1 he1, Exists.intro e2 he2 => exact Exists.intro (e2 ++ e1) (by rw [he1, he2, List.append_assoc])
  have hhi_acc : GateVarsIn accH.1 (existBefore Phi (i + 1)) (row.getD i 0) := by
    match hext_st with
    | Exists.intro e he => rw [he]; exact GateVarsIn.mono (fun _ => existBefore_mono (by omega)) hhi_st.append
  let cond := if (lineAnn line).getD i false then outI else negOut
  have hcond_n : GateVarsIn nodesNeg (existBefore Phi (i + 1)) cond := by
    dsimp only [cond]; cases (lineAnn line).getD i false <;> first | exact hneg_gv | exact hout_gv
  have hcond_acc : GateVarsIn accH.1 (existBefore Phi (i + 1)) cond := by
    match hext_neg with | Exists.intro en hen => rw [hen]; exact hcond_n.append
  have hg := wfNodes_gateVarsIn_append_list (gs := [.and (row.getD i 0) cond])
    (P := existBefore Phi (i + 1)) hwf (fun j hj => by
      have hj0 : j = 0 := by simp at hj; exact hj
      subst hj0; exact And.intro (Or.inl (And.intro hhi_acc.lt hhi_acc))
        (Or.inl (And.intro hcond_acc.lt hcond_acc)))
  dsimp only [coordHStep]
  match hext0, hext_neg with
  | Exists.intro e0 he0, Exists.intro en hen =>
    refine And.intro (Exists.intro (e0 ++ _) (by rw [he0, List.append_assoc]))
      (And.intro hg.1 (And.intro (Exists.intro (en ++ _) (by rw [hen, List.append_assoc]))
        (And.intro (by rw [List.length_append, hlen]; rfl) ?_)))
    intro r hr
    by_cases hrm : r < m
    . match hprev r hrm with
      | Exists.intro row' (And.intro hr' (And.intro hrl' (And.intro hrt (And.intro hrg hre)))) =>
        refine Exists.intro row' (And.intro (by rw [List.getElem?_append_left (by omega), hr'])
          (And.intro hrl' (And.intro hrt (And.intro hrg.append ?_))))
        intro tau line' hpi'
        rw [evalNode_append hwf tau hrg.lt, hre tau line' hpi']
        apply annMatchPrefix_congr; intro s hs
        have hsgv : GateVarsIn accH.1 (existBefore Phi (i + 1)) ((st.prevOuts ++ [outI]).getD s 0) := by
          by_cases hsi : s < i
          . have h1 : (st.prevOuts ++ [outI]).getD s 0 = st.prevOuts.getD s 0 := by
              dsimp only [List.getD]; rw [List.getElem?_append_left (by rw [hinv.2.2.2.1]; exact hsi)]
            rw [h1]; match hext_st with
            | Exists.intro e he =>
              rw [he]; exact GateVarsIn.mono (fun _ => existBefore_mono (by omega)) (hinv.2.2.2.2.1 s hsi).append
          . have hseq : s = i := by omega
            have h1 : (st.prevOuts ++ [outI]).getD s 0 = outI := by
              dsimp only [List.getD]; rw [hseq, List.getElem?_append_right (by rw [hinv.2.2.2.1]; exact Nat.le_refl _),
                hinv.2.2.2.1, Nat.sub_self]; rfl
            rw [h1, hen]; exact hout_gv.append
        exact (evalNode_append hwf tau hsgv.lt).symm
    . have hreq : r = m := by omega
      subst hreq
      refine Exists.intro (row ++ [accH.1.length])
        (And.intro (by rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_refl _), hlen, Nat.sub_self]; rfl)
          (And.intro (by rw [List.length_append, hrowlen]; rfl) (And.intro ?_ (And.intro ?_ ?_))))
      . intro t hti; refine Exists.intro row (And.intro hrow ?_)
        dsimp only [List.getD]; rw [List.getElem?_append_left (by omega)]
      . have h1 : (row ++ [accH.1.length]).getD (i + 1) 0 = accH.1.length := by
          dsimp only [List.getD]; rw [List.getElem?_append_right (by rw [hrowlen]; exact Nat.le_refl _),
            hrowlen, Nat.sub_self]; rfl
        rw [h1]
        have hg0 := hg.2 0 (by simp)
        dsimp only [cond] at hg0
        simpa using hg0
      . intro tau line' hpi'
        have hleq : line' = line := by rw [hpi] at hpi'; injection hpi' with heq; exact heq.symm
        subst hleq
        have h1 : (row ++ [accH.1.length]).getD (i + 1) 0 = accH.1.length := by
          dsimp only [List.getD]; rw [List.getElem?_append_right (by rw [hrowlen]; exact Nat.le_refl _),
            hrowlen, Nat.sub_self]; rfl
        dsimp only [cond] at hcond_acc
        rw [h1, evalNode_and (by simp) hhi_acc.lt hcond_acc.lt,
          evalNode_append hwf tau hhi_acc.lt, evalNode_append hwf tau hcond_acc.lt]
        have hhi_val : evalNode accH.1 tau (row.getD i 0) =
            annMatchPrefix (lineAnn line') (accH.1 ++ [.and (row.getD i 0) cond])
              (st.prevOuts ++ [outI]) tau i := by
          match hext_st with
          | Exists.intro es hes =>
            rw [hes, evalNode_append hinv.2.1 tau hhi_st.lt, (hrow_spec i (Nat.le_refl i)).2 tau line' hpi]
            apply annMatchPrefix_congr; intro s hs
            have hs_gv := hinv.2.2.2.2.1 s hs
            have hpo : (st.prevOuts ++ [outI]).getD s 0 = st.prevOuts.getD s 0 := by
              dsimp only [List.getD]; rw [List.getElem?_append_left (by rw [hinv.2.2.2.1]; exact hs)]
            rw [hpo, <- hes, evalNode_append hwf tau (by rw [hes]; exact hs_gv.append.lt),
              hes, evalNode_append hinv.2.1 tau hs_gv.lt]
        have hcond_val : evalNode accH.1 tau cond =
            ((lineAnn line').getD i false ==
              evalNode (accH.1 ++ [.and (row.getD i 0) cond]) tau ((st.prevOuts ++ [outI]).getD i 0)) := by
          have hpo_i : (st.prevOuts ++ [outI]).getD i 0 = outI := by
            dsimp only [List.getD]; rw [List.getElem?_append_right (by rw [hinv.2.2.2.1]; exact Nat.le_refl _),
              hinv.2.2.2.1, Nat.sub_self]; rfl
          have hout_acc : evalNode (accH.1 ++ [.and (row.getD i 0) cond]) tau outI = evalNode nodesNeg tau outI := by
            rw [evalNode_append hwf tau (by rw [hen]; exact hout_gv.append.lt), hen,
              evalNode_append hwf_n tau hout_gv.lt]
          rw [hpo_i, hout_acc, hen, evalNode_append hwf_n tau hcond_n.lt]
          dsimp only [cond]; cases (lineAnn line').getD i false
          . simp only [Bool.false_eq_true, ite_false, Bool.false_beq]; exact hneg_ev tau
          . simp only [ite_true, Bool.true_beq]
        dsimp only [annMatchPrefix]; rw [hhi_val, hcond_val]

private theorem coordLevelStep_inv {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi)
    {i : Nat} {st : CoordState} (hinv : CoordInv Phi pi i st) :
    CoordInv Phi pi (i + 1) (coordLevelStep Phi pi st i) := by
  have hpos : 0 < pi.length := by cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => simp
  have ho := coordLevelOutputs_wf_scope hv hinv
  let res1 := coordLevelOutputs Phi pi i st
  let outI := res1.2.1.getLastD 0
  let negOut := res1.1.length
  let nodesNeg := res1.1 ++ [.neg outI]
  have houtI_eq : outI = res1.2.1.getD (pi.length - 1) 0 := by
    have h1 := getLastD_eq_getD res1.2.1 (by rw [ho.2.2.1]; exact hpos); rwa [ho.2.2.1] at h1
  have houtI_gv : GateVarsIn res1.1 (existBefore Phi (i + 1)) outI := by
    rw [houtI_eq]; exact (ho.2.2.2.2.2 (pi.length - 1) (Nat.sub_lt hpos (by omega))).1
  have hneg_gv := wfNodes_gateVarsIn_append_list (gs := [.neg outI]) (P := existBefore Phi (i + 1))
    ho.2.1 (fun j hj => by
      have hj0 : j = 0 := by simp at hj; exact hj
      subst hj0
      exact Or.inl (And.intro houtI_gv.lt houtI_gv))
  have hneg_var : GateVarsIn nodesNeg (existBefore Phi (i + 1)) negOut := hneg_gv.2 0 (by simp)
  have hout_n : GateVarsIn nodesNeg (existBefore Phi (i + 1)) outI := houtI_gv.append
  have hext0_n : Exists fun e => nodesNeg = [.const true, .const false] ++ e := by
    match ho.1 with
    | Exists.intro e0 he0 =>
      exact Exists.intro (e0 ++ [.neg outI]) (by dsimp only [nodesNeg, res1]; rw [he0, List.append_assoc])
  have hnodes_st : Exists fun e => nodesNeg = st.nodes ++ e := by
    match ho.2.2.2.2.1 with
    | Exists.intro e1 he1 =>
      exact Exists.intro (e1 ++ [.neg outI]) (by dsimp only [nodesNeg, res1]; rw [he1, List.append_assoc])
  have hneg_ev : forall tau, evalNode nodesNeg tau negOut = !(evalNode nodesNeg tau outI) := by
    intro tau; dsimp only [nodesNeg, negOut]
    rw [evalNode_neg (by simp) houtI_gv.lt, evalNode_append ho.2.1 tau houtI_gv.lt]
  have hfold : forall m : Nat, m <= pi.length ->
      let accH := ((pi.zip st.hTable).take m).foldl (coordHStep i outI negOut) (nodesNeg, [])
      (Exists fun e : List Gate => accH.1 = [.const true, .const false] ++ e) /\
        wfNodes accH.1 /\ (Exists fun e : List Gate => accH.1 = nodesNeg ++ e) /\ accH.2.length = m /\
        forall r : Nat, r < m ->
          Exists fun row' : List Nat => accH.2[r]? = some row' /\ row'.length = i + 2 /\
            (forall t : Nat, t <= i -> Exists fun row0 : List Nat =>
              st.hTable[r]? = some row0 /\ row'.getD t 0 = row0.getD t 0) /\
            GateVarsIn accH.1 (existBefore Phi (i + 1)) (row'.getD (i + 1) 0) /\
            (forall (tau : Nat -> Bool) (line' : ExpResLine), pi[r]? = some line' ->
              evalNode accH.1 tau (row'.getD (i + 1) 0) =
                annMatchPrefix (lineAnn line') accH.1 (st.prevOuts ++ [outI]) tau (i + 1)) := by
    intro m; induction m with
    | zero =>
      intro _; exact And.intro hext0_n (And.intro hneg_gv.1 (And.intro (Exists.intro [] (by simp))
        (And.intro rfl (fun _ hr => by cases hr))))
    | succ m ih =>
      intro hm; have hm' : m < pi.length := by omega
      match ih (Nat.le_of_lt hm') with
      | And.intro he0 (And.intro hwf (And.intro hen (And.intro hlen hprev))) =>
        cases hpi : pi[m]? with
        | none =>
          have hs : (pi[m]?).isSome := by simp [hm']
          rw [hpi] at hs; cases hs
        | some line =>
          match hinv.2.2.2.2.2 m hm' with
          | Exists.intro row (And.intro hrow (And.intro hrowlen hrow_spec)) =>
            have hzip_len : (pi.zip st.hTable).length = pi.length := by rw [List.length_zip, hinv.2.2.1, Nat.min_self]
            have htake : (pi.zip st.hTable).take (m + 1) = (pi.zip st.hTable).take m ++ [(line, row)] := by
              have h1 := List.take_succ_eq_append_getElem (by rw [hzip_len]; exact hm')
              rw [List.getElem?_eq_some_iff] at hpi hrow
              cases hpi with | intro _ h1p => cases hrow with | intro _ h2r =>
              rw [List.getElem_zip, h1p, h2r] at h1; exact h1
            rw [htake, List.foldl_append]; dsimp only [List.foldl]
            exact coordHStep_step hinv hnodes_st hneg_gv.1 hout_n hneg_var hneg_ev
              hm' hpi hrow hrowlen hrow_spec he0 hwf hen hlen hprev
  have hpi := hfold pi.length (Nat.le_refl _)
  have hzip_len : (pi.zip st.hTable).length = pi.length := by rw [List.length_zip, hinv.2.2.1, Nat.min_self]
  have htk : (pi.zip st.hTable).take pi.length = pi.zip st.hTable :=
    List.take_of_length_le (by rw [hzip_len]; exact Nat.le_refl _)
  rw [htk] at hpi; dsimp only [coordLevelStep]
  match hpi with
  | And.intro he0 (And.intro hwf' (And.intro hen (And.intro hlen' hrows'))) =>
    have hext_st : Exists fun e =>
        ((pi.zip st.hTable).foldl (coordHStep i outI negOut) (nodesNeg, [])).1 = st.nodes ++ e := by
      match hen, hnodes_st with
      | Exists.intro e1 he1, Exists.intro e2 he2 => exact Exists.intro (e2 ++ e1) (by rw [he1, he2, List.append_assoc])
    refine And.intro he0 (And.intro hwf' (And.intro hlen' (And.intro (by rw [List.length_append, hinv.2.2.2.1]; rfl)
      (And.intro ?_ ?_))))
    . intro j hj
      by_cases hji : j < i
      . have h1 : (st.prevOuts ++ [outI]).getD j 0 = st.prevOuts.getD j 0 := by
          dsimp only [List.getD]; rw [List.getElem?_append_left (by rw [hinv.2.2.2.1]; exact hji)]
        rw [h1]; match hext_st with | Exists.intro e he => rw [he]; exact (hinv.2.2.2.2.1 j hji).append
      . have hjeq : j = i := by omega
        subst hjeq
        have h1 : (st.prevOuts ++ [outI]).getD j 0 = outI := by
          dsimp only [List.getD]; rw [List.getElem?_append_right (by rw [hinv.2.2.2.1]; exact Nat.le_refl _),
            hinv.2.2.2.1, Nat.sub_self]; rfl
        rw [h1]; match hen with | Exists.intro e he => rw [he]; exact hout_n.append
    . intro r hr
      match hrows' r hr with
      | Exists.intro row' (And.intro hr' (And.intro hrl' (And.intro hrt (And.intro hrg hre)))) =>
        refine Exists.intro row' (And.intro hr' (And.intro hrl' ?_))
        intro t ht
        by_cases hti : t <= i
        . match hrt t hti, hinv.2.2.2.2.2 r hr with
          | Exists.intro row (And.intro hrow hreq), Exists.intro row0 (And.intro hrow0 (And.intro _ hrow0_spec)) =>
            have hr_eq : row = row0 := by rw [hrow] at hrow0; injection hrow0
            subst hr_eq; have hgv0 := (hrow0_spec t hti).1
            refine And.intro (by rw [hreq]; match hext_st with | Exists.intro e he => rw [he]; exact hgv0.append) ?_
            intro tau line hpi'; rw [hreq]
            match hext_st with
            | Exists.intro e he =>
              rw [he, evalNode_append hinv.2.1 tau hgv0.lt, (hrow0_spec t hti).2 tau line hpi']
              apply annMatchPrefix_congr; intro s hs
              have hs' : s < i := Nat.lt_of_lt_of_le hs hti
              have hpo : (st.prevOuts ++ [outI]).getD s 0 = st.prevOuts.getD s 0 := by
                dsimp only [List.getD]; rw [List.getElem?_append_left (by rw [hinv.2.2.2.1]; exact hs')]
              rw [hpo, evalNode_append hinv.2.1 tau (hinv.2.2.2.2.1 s hs').lt]
        . have hteq : t = i + 1 := by omega
          subst hteq; exact And.intro hrg hre

private def coordStateAt (Phi : QBF) (pi : ExpResProof) (k : Nat) : CoordState :=
  (List.range k).foldl (coordLevelStep Phi pi)
    { nodes := [.const true, .const false], hTable := List.replicate pi.length [0], prevOuts := [] }

private theorem coordStateAt_inv {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi) (k : Nat) :
    CoordInv Phi pi k (coordStateAt Phi pi k) := by
  induction k with
  | zero =>
    dsimp only [coordStateAt]; rw [List.range_zero]; dsimp only [List.foldl]
    refine And.intro (Exists.intro [] rfl) (And.intro ?_ (And.intro (by simp) (And.intro rfl
      (And.intro (fun _ hj => by cases hj) ?_))))
    . intro idx hlt g hg
      rcases idx with _ | _ | idx
      . injection hg with h; subst h; trivial
      . injection hg with h; subst h; trivial
      . simp at hlt; omega
    . intro r hr
      refine Exists.intro [0] (And.intro (by simp [hr]) (And.intro rfl ?_))
      intro t ht; have ht0 : t = 0 := by omega
      subst ht0
      refine And.intro (gateVarsIn_const_true_zero (ext := []) rfl) ?_
      intro tau _ _; exact evalNode_const (by rfl)
  | succ k ih =>
    dsimp only [coordStateAt] at ih
    dsimp only [coordStateAt]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact coordLevelStep_inv hv ih

private theorem coordStateAt_prefix (Phi : QBF) (pi : ExpResProof) :
    forall n k : Nat, k <= n ->
      (Exists fun e : List Gate => (coordStateAt Phi pi n).nodes = (coordStateAt Phi pi k).nodes ++ e) /\
      (Exists fun e : List Nat => (coordStateAt Phi pi n).prevOuts = (coordStateAt Phi pi k).prevOuts ++ e) := by
  intro n
  induction n with
  | zero =>
    intro k hk; have hk0 : k = 0 := by omega
    subst hk0; exact And.intro (Exists.intro [] (by simp)) (Exists.intro [] (by simp))
  | succ n ih =>
    intro k hk
    by_cases hkn : k <= n
    . have hih := ih k hkn
      have hs : coordStateAt Phi pi (n + 1) = coordLevelStep Phi pi (coordStateAt Phi pi n) n := by
        dsimp only [coordStateAt]; rw [List.range_succ, List.foldl_append]; rfl
      rw [hs]
      match hih.1, coordLevelStep_nodes_ext Phi pi (coordStateAt Phi pi n) n, hih.2 with
      | Exists.intro e1 he1, Exists.intro e2 he2, Exists.intro eo heo =>
        refine And.intro (Exists.intro (e1 ++ e2) (by rw [he2, he1, List.append_assoc])) ?_
        dsimp only [coordLevelStep]
        exact Exists.intro (eo ++ [_]) (by rw [heo, List.append_assoc])
    . have hkeq : k = n + 1 := by omega
      subst hkeq; exact And.intro (Exists.intro [] (by simp)) (Exists.intro [] (by simp))

/-- `coordInterp Phi pi` is a structurally well-formed `CircDAG` for any valid `pi`. -/
theorem coordInterp_wf {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi) :
    (coordInterp Phi pi).wf := by
  dsimp only [coordInterp]
  split
  . exact And.intro (fun i hi => by simp at hi) (fun _ hm => by simp at hm)
  . have hinv := coordStateAt_inv hv Phi.univCount
    change CoordInv Phi pi Phi.univCount (coordInterpState Phi pi) at hinv
    refine And.intro hinv.2.1 ?_
    intro o ho
    rw [List.mem_iff_getElem] at ho
    match ho with
    | Exists.intro j (Exists.intro hj hjo) =>
      subst hjo
      have hj' : j < Phi.univCount := by rw [<- hinv.2.2.2.1]; exact hj
      have hgv := hinv.2.2.2.2.1 j hj'
      dsimp only [List.getD] at hgv
      rw [List.getElem?_eq_getElem hj] at hgv
      exact hgv.lt

/-- Coordinate `i < Phi.univCount` of `coordInterp Phi pi` depends only on `D_i cap E`. -/
theorem coordInterp_scope {Phi : QBF} (hvalid : IsValidQBF Phi) {pi : ExpResProof} (hv : pi.Valid Phi)
    {i : Nat} (hi : i < Phi.univCount) :
    GateVarsIn (coordInterp Phi pi).nodes
      (fun v => Phi.isExist v = true /\ Membership.mem (Phi.depVars (Phi.univVars.getD i 0)) v)
      ((coordInterp Phi pi).outputs.getD i 0) := by
  have hemp : (pi.isEmpty || Phi.univCount == 0) = false := by
    have h1 : pi.isEmpty = false := by cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => rfl
    have h2 : (Phi.univCount == 0) = false := by
      cases hu : Phi.univCount with | zero => rw [hu] at hi; cases hi | succ _ => rfl
    simp [h1, h2]
  dsimp only [coordInterp]; rw [hemp]; simp only [Bool.false_eq_true, ite_false]
  have hinv := coordStateAt_inv hv Phi.univCount
  change CoordInv Phi pi Phi.univCount (coordInterpState Phi pi) at hinv
  exact GateVarsIn.mono (fun _ hv' => (existBefore_succ_iff hvalid.1 hi).mp hv') (hinv.2.2.2.2.1 i hi)

private def PointSem (phi psi : QCNF) (rho : Nat -> Bool) (C : AnnClause) (b : Bool) : Prop :=
  (CNF.eval rho phi = true -> (restrictClause (CNF.vars phi) C.toBussClause).eval rho = true \/ b = true) /\
    (CNF.eval rho psi = true -> (restrictClause (CNF.vars psi) C.toBussClause).eval rho = true \/ b = false)

private theorem restrict_annResolvent_side {vs : List Nat} {piv : AnnVar} {c c1 c2 : AnnClause}
    {rho : Nat -> Bool} (heqv : AnnClause.eqv c (annResolvent piv c1 c2)) :
    (((restrictClause vs c1.toBussClause).eval rho = true /\
        (Not (Membership.mem vs piv.toNat) \/ rho piv.toNat = false)) ->
      (restrictClause vs c.toBussClause).eval rho = true) /\
    (((restrictClause vs c2.toBussClause).eval rho = true /\
        (Not (Membership.mem vs piv.toNat) \/ rho piv.toNat = true)) ->
      (restrictClause vs c.toBussClause).eval rho = true) := by
  have aux : forall (pos : Bool) (src : AnnClause),
      (forall al : AnnLit, Membership.mem src al -> al != { av := piv, pos := pos } ->
        Membership.mem c al) ->
      (restrictClause vs src.toBussClause).eval rho = true ->
      (Not (Membership.mem vs piv.toNat) \/ rho piv.toNat = !pos) ->
      (restrictClause vs c.toBussClause).eval rho = true := by
    intro pos src hsub hs hn
    rw [Clause.eval_eq_true_iff] at hs
    rw [Clause.eval_eq_true_iff]
    match hs with
    | Exists.intro l (And.intro hl hlt) =>
      have hl' := (mem_restrictClause_iff vs src.toBussClause l).mp hl
      dsimp only [AnnClause.toBussClause] at hl'
      rw [List.mem_map] at hl'
      match hl'.1 with
      | Exists.intro al (And.intro hal heql) =>
        subst heql
        have hne : al = { av := piv, pos := pos } -> False := by
          intro heq; subst heq
          cases hn with
          | inl hnv => exact hnv hl'.2
          | inr hrp =>
            dsimp only [Lit.eval, AnnLit.toBussLit] at hlt
            cases pos <;> simp at hrp hlt <;> rw [hrp] at hlt <;> cases hlt
        have hmc : Membership.mem c.toBussClause al.toBussLit := by
          dsimp only [AnnClause.toBussClause]
          rw [List.mem_map]
          exact Exists.intro al (And.intro (hsub al hal (bne_iff_ne.mpr hne)) rfl)
        exact Exists.intro al.toBussLit
          (And.intro ((mem_restrictClause_iff vs c.toBussClause _).mpr (And.intro hmc hl'.2)) hlt)
  refine And.intro (fun h => aux true c1 ?_ h.1 h.2) (fun h => aux false c2 ?_ h.1 h.2)
  . intro al hal hne; exact (heqv al).mpr (by simp [annResolvent, hal, hne])
  . intro al hal hne; exact (heqv al).mpr (by simp [annResolvent, hal, hne])

private theorem pointSem_ite {phi psi : QCNF} {rho : Nat -> Bool} {piv : AnnVar}
    {c l1 l2 : AnnClause} {b1 b2 : Bool}
    (hv : ValidAnnResStep piv l1 l2 c)
    (h1 : PointSem phi psi rho l1 b1) (h2 : PointSem phi psi rho l2 b2) :
    PointSem phi psi rho c (if !(rho piv.toNat) then b1 else b2) := by
  have hr := fun vs => restrict_annResolvent_side (vs := vs) (rho := rho) hv.2.2
  refine And.intro (fun hp => ?_) (fun hq => ?_)
  . cases hpv : rho piv.toNat
    . simp only [Bool.not_false, ite_true]
      cases (h1.1 hp) with
      | inl hc1 => exact Or.inl ((hr (CNF.vars phi)).1 (And.intro hc1 (Or.inr hpv)))
      | inr ht => exact Or.inr ht
    . simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases (h2.1 hp) with
      | inl hc2 => exact Or.inl ((hr (CNF.vars phi)).2 (And.intro hc2 (Or.inr hpv)))
      | inr ht => exact Or.inr ht
  . cases hpv : rho piv.toNat
    . simp only [Bool.not_false, ite_true]
      cases (h1.2 hq) with
      | inl hc1 => exact Or.inl ((hr (CNF.vars psi)).1 (And.intro hc1 (Or.inr hpv)))
      | inr hf => exact Or.inr hf
    . simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases (h2.2 hq) with
      | inl hc2 => exact Or.inl ((hr (CNF.vars psi)).2 (And.intro hc2 (Or.inr hpv)))
      | inr hf => exact Or.inr hf

private theorem pointSem_and {phi psi : QCNF} {rho : Nat -> Bool} {piv : AnnVar}
    {c l1 l2 : AnnClause} {b1 b2 : Bool}
    (hv : ValidAnnResStep piv l1 l2 c) (hnm : Not (Membership.mem (CNF.vars phi) piv.toNat))
    (h1 : PointSem phi psi rho l1 b1) (h2 : PointSem phi psi rho l2 b2) :
    PointSem phi psi rho c (b1 && b2) := by
  have hr := fun vs => restrict_annResolvent_side (vs := vs) (rho := rho) hv.2.2
  refine And.intro (fun hp => ?_) (fun hq => ?_)
  . cases (h1.1 hp) with
    | inl hc1 => exact Or.inl ((hr (CNF.vars phi)).1 (And.intro hc1 (Or.inl hnm)))
    | inr hb1 =>
      cases (h2.1 hp) with
      | inl hc2 => exact Or.inl ((hr (CNF.vars phi)).2 (And.intro hc2 (Or.inl hnm)))
      | inr hb2 => exact Or.inr (by simp [hb1, hb2])
  . cases hb1 : b1
    . exact Or.inr (by simp)
    . cases hb2 : b2
      . exact Or.inr (by simp)
      . have hc1 := match h1.2 hq with | Or.inl h => h | Or.inr h => by rw [hb1] at h; cases h
        have hc2 := match h2.2 hq with | Or.inl h => h | Or.inr h => by rw [hb2] at h; cases h
        cases hpv : rho piv.toNat
        . exact Or.inl ((hr (CNF.vars psi)).1 (And.intro hc1 (Or.inr hpv)))
        . exact Or.inl ((hr (CNF.vars psi)).2 (And.intro hc2 (Or.inr hpv)))

private theorem pointSem_or {phi psi : QCNF} {rho : Nat -> Bool} {piv : AnnVar}
    {c l1 l2 : AnnClause} {b1 b2 : Bool}
    (hv : ValidAnnResStep piv l1 l2 c) (hnm : Not (Membership.mem (CNF.vars psi) piv.toNat))
    (h1 : PointSem phi psi rho l1 b1) (h2 : PointSem phi psi rho l2 b2) :
    PointSem phi psi rho c (b1 || b2) := by
  have hr := fun vs => restrict_annResolvent_side (vs := vs) (rho := rho) hv.2.2
  refine And.intro (fun hp => ?_) (fun hq => ?_)
  . cases hb1 : b1
    . cases hb2 : b2
      . have hc1 := match h1.1 hp with | Or.inl h => h | Or.inr h => by rw [hb1] at h; cases h
        have hc2 := match h2.1 hp with | Or.inl h => h | Or.inr h => by rw [hb2] at h; cases h
        cases hpv : rho piv.toNat
        . exact Or.inl ((hr (CNF.vars phi)).1 (And.intro hc1 (Or.inr hpv)))
        . exact Or.inl ((hr (CNF.vars phi)).2 (And.intro hc2 (Or.inr hpv)))
      . exact Or.inr (by simp)
    . exact Or.inr (by simp)
  . cases (h1.2 hq) with
    | inl hc1 => exact Or.inl ((hr (CNF.vars psi)).1 (And.intro hc1 (Or.inl hnm)))
    | inr hb1 =>
      cases (h2.2 hq) with
      | inl hc2 => exact Or.inl ((hr (CNF.vars psi)).2 (And.intro hc2 (Or.inl hnm)))
      | inr hb2 => exact Or.inr (by simp [hb1, hb2])

private theorem mem_cnfVars_expFilter {Phi : QBF} {pred : List Bool -> Bool} {av : AnnVar}
    (hm : Membership.mem (CNF.vars (expFilter Phi pred).toBussCNF) av.toNat) :
    Exists fun mu : List Bool => mu.length = Phi.univCount /\ pred mu = true /\
      av.ann = mu.take (Phi.univBeforeCount av.var) := by
  rw [mem_cnfVars_iff] at hm
  match hm with
  | Exists.intro c0 (And.intro hc0 (Exists.intro l0 (And.intro hl0 hlv))) =>
    dsimp only [AnnCNF.toBussCNF, expFilter] at hc0; rw [List.mem_map] at hc0
    match hc0 with
    | Exists.intro ac (And.intro hac heqc) =>
      subst heqc; rw [List.mem_flatMap] at hac
      match hac with
      | Exists.intro mu (And.intro hmu hinst) =>
        rw [List.mem_filter, mem_allBoolLists] at hmu
        dsimp only [expAtAssign] at hinst; rw [List.mem_map] at hinst
        match hinst with
        | Exists.intro base (And.intro _ heq_ac) =>
          subst heq_ac; dsimp only [AnnClause.toBussClause, instClause] at hl0
          rw [List.mem_map] at hl0
          match hl0 with
          | Exists.intro al (And.intro hal heq_l0) =>
            rw [List.mem_map] at hal
            match hal with
            | Exists.intro ql (And.intro _ heq_al) =>
              subst heq_al; subst heq_l0; dsimp only [AnnLit.toBussLit] at hlv
              have hinj := AnnVar.toNat_inj hlv
              have hvar : ql.var = av.var := congrArg AnnVar.var hinj
              have hann : mu.take (Phi.univBeforeCount ql.var) = av.ann := congrArg AnnVar.ann hinj
              rw [hvar] at hann
              exact Exists.intro mu (And.intro hmu.1 (And.intro hmu.2 hann.symm))

private theorem tau_agree_of_unitClauses {Phi : QBF} (hvalid : IsValidQBF Phi)
    {i : Nat} (hi : i < Phi.univCount) (sigma : List Bool) (tau rho : Nat -> Bool)
    (htau : CNF.eval rho (tauUnitClauses Phi i sigma tau).toBussCNF = true)
    {v : Nat} (hv : existBefore Phi i v) :
    rho (annVarMap Phi sigma v) = tau v := by
  cases i with
  | zero => cases hv.2
  | succ m =>
    have hdom := (mem_tauDomain_succ_iff hvalid.1 (by omega)).mpr hv
    dsimp only [CNF.eval, AnnCNF.toBussCNF, tauUnitClauses] at htau; rw [List.all_eq_true] at htau
    have hc := htau [{ var := annVarMap Phi sigma v, pos := tau v }] (by
      rw [List.mem_map]
      refine Exists.intro [{ av := { var := v, ann := sigma.take (Phi.univBeforeCount v) }, pos := tau v }]
        (And.intro (by rw [List.mem_map]; exact Exists.intro v (And.intro hdom rfl)) rfl))
    dsimp only [Clause.eval] at hc; rw [List.any_cons, List.any_nil, Bool.or_false] at hc
    dsimp only [Lit.eval] at hc
    cases h1 : tau v <;> cases h2 : rho (annVarMap Phi sigma v) <;> simp_all

private def coordLevelOutputsAt (Phi : QBF) (pi : ExpResProof) (i : Nat) (st : CoordState) (m : Nat) :
    Prod (List Gate) (Prod (List Nat) (List Nat)) :=
  ((pi.zip st.hTable).take m).foldl (fun acc p => coordLineStep Phi i p.2 acc p.1) (st.nodes, [], [])

private theorem coordLevelOutputsAt_wf {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi)
    {i : Nat} {st : CoordState} (hinv : CoordInv Phi pi i st) :
    forall m : Nat, m <= pi.length ->
      let res := coordLevelOutputsAt Phi pi i st m
      (Exists fun ext : List Gate => res.1 = [.const true, .const false] ++ ext) /\
        wfNodes res.1 /\ res.2.1.length = m /\ res.2.2.length = m /\
        (Exists fun ext : List Gate => res.1 = st.nodes ++ ext) /\
        forall r : Nat, r < m ->
          GateVarsIn res.1 (existBefore Phi (i + 1)) (res.2.1.getD r 0) /\
          GateVarsIn res.1 (existBefore Phi (i + 1)) (res.2.2.getD r 0) := by
  intro m; induction m with
  | zero =>
    intro _; exact And.intro hinv.1 (And.intro hinv.2.1 (And.intro rfl (And.intro rfl
      (And.intro (Exists.intro [] (by simp [coordLevelOutputsAt])) (fun _ hr => by cases hr)))))
  | succ m ih =>
    intro hm; have hm' : m < pi.length := by omega
    match ih (Nat.le_of_lt hm') with
    | And.intro hext0 (And.intro hwf (And.intro hl1 (And.intro hl2 (And.intro hext_st hprev)))) =>
      cases hpi : pi[m]? with
      | none =>
        have hs : (pi[m]?).isSome := by simp [hm']
        rw [hpi] at hs; cases hs
      | some line =>
        match hinv.2.2.2.2.2 m hm' with
        | Exists.intro row (And.intro hrow (And.intro _ hrow_spec)) =>
          have hzip_len : (pi.zip st.hTable).length = pi.length := by rw [List.length_zip, hinv.2.2.1, Nat.min_self]
          have htake : (pi.zip st.hTable).take (m + 1) = (pi.zip st.hTable).take m ++ [(line, row)] := by
            have h1 := List.take_succ_eq_append_getElem (by rw [hzip_len]; exact hm')
            rw [List.getElem?_eq_some_iff] at hpi hrow
            cases hpi with | intro _ h1p => cases hrow with | intro _ h2r =>
            rw [List.getElem_zip, h1p, h2r] at h1; exact h1
          have hlift_row : forall t, t <= i ->
              GateVarsIn (coordLevelOutputsAt Phi pi i st m).1 (existBefore Phi (i + 1)) (row.getD t 0) := by
            intro t htle; match hext_st with
            | Exists.intro ext hext =>
              dsimp only [coordLevelOutputsAt] at hext; dsimp only [coordLevelOutputsAt]; rw [hext]
              exact GateVarsIn.mono (fun _ => existBefore_mono (by omega)) (hrow_spec t htle).1.append
          have hstep := coordLineStep_wf_step hv hm' hpi hext0 hwf hl1 hl2
            (hlift_row i (Nat.le_refl i)) (fun piv _ _ _ _ hk => hlift_row _ hk) hprev
          dsimp only [coordLevelOutputsAt] at hstep; dsimp only [coordLevelOutputsAt]
          rw [htake, List.foldl_append]; dsimp only [List.foldl]
          match hext_st, hstep.2.2.2.2.1 with
          | Exists.intro e1 he1, Exists.intro e2 he2 =>
            dsimp only [coordLevelOutputsAt] at he1
            exact And.intro hstep.1 (And.intro hstep.2.1 (And.intro hstep.2.2.1 (And.intro hstep.2.2.2.1
              (And.intro (Exists.intro (e1 ++ e2) (by rw [he2, he1, List.append_assoc])) hstep.2.2.2.2.2))))

private theorem coordLineStep_eval {Phi : QBF} {i m : Nat}
    {acc : Prod (List Gate) (Prod (List Nat) (List Nat))} {line : ExpResLine} {row : List Nat}
    (eta : Nat -> Bool)
    (he0 : Exists fun e : List Gate => acc.1 = [.const true, .const false] ++ e)
    (hwf : wfNodes acc.1) (hl1 : acc.2.1.length = m) (hl2 : acc.2.2.length = m)
    (hhi : row.getD i 0 < acc.1.length)
    (hhk : forall piv c li ri, line = .res piv c li ri -> Phi.univBeforeCount piv.var <= i ->
      row.getD (Phi.univBeforeCount piv.var) 0 < acc.1.length)
    (hpr : forall piv c li ri, line = .res piv c li ri ->
      acc.2.1.getD li 0 < acc.1.length /\ acc.2.1.getD ri 0 < acc.1.length /\
      acc.2.2.getD li 0 < acc.1.length /\ acc.2.2.getD ri 0 < acc.1.length) :
    let res := coordLineStep Phi i row acc line
    let gi := res.2.1.getD m 0; let gj := res.2.2.getD m 0
    match line with
    | .ax _ mu _ =>
      evalNode res.1 eta gi = (if !(mu.getD i false) then !(evalNode acc.1 eta (row.getD i 0)) else true) /\
      evalNode res.1 eta gj = (if !(mu.getD i false) then true else !(evalNode acc.1 eta (row.getD i 0)))
    | .res piv _ li ri =>
      let i1 := evalNode acc.1 eta (acc.2.1.getD li 0); let i2 := evalNode acc.1 eta (acc.2.1.getD ri 0)
      let j1 := evalNode acc.1 eta (acc.2.2.getD li 0); let j2 := evalNode acc.1 eta (acc.2.2.getD ri 0)
      if Phi.univBeforeCount piv.var <= i then
        let hk := evalNode acc.1 eta (row.getD (Phi.univBeforeCount piv.var) 0)
        evalNode res.1 eta gi = (if hk then (if !(eta piv.var) then i1 else i2) else (i1 && i2)) /\
        evalNode res.1 eta gj = (if hk then (if !(eta piv.var) then j1 else j2) else (j1 && j2))
      else if !(piv.ann.getD i false) then
        let hi := evalNode acc.1 eta (row.getD i 0)
        evalNode res.1 eta gi = (if hi then (i1 || i2) else (i1 && i2)) /\ evalNode res.1 eta gj = (j1 && j2)
      else
        let hi := evalNode acc.1 eta (row.getD i 0)
        evalNode res.1 eta gi = (i1 && i2) /\ evalNode res.1 eta gj = (if hi then (j1 || j2) else (j1 && j2)) := by
  have hget_ext : forall (gs : List Gate) (d : Nat), (hd : d < gs.length) ->
      (acc.1 ++ gs)[acc.1.length + d]? = some gs[d] := fun gs d hd => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem hd
  cases line with
  | ax _ mu _ =>
    dsimp only [coordLineStep]
    have hg0 : evalNode (acc.1 ++ [.neg (row.getD i 0)]) eta 0 = true := by
      match he0 with | Exists.intro e he => rw [he, List.append_assoc]; exact evalNode_const (by rfl)
    have hgn : evalNode (acc.1 ++ [.neg (row.getD i 0)]) eta acc.1.length = !(evalNode acc.1 eta (row.getD i 0)) := by
      rw [evalNode_neg (by simp) hhi, evalNode_append hwf eta hhi]
    have ha1 : (acc.2.1 ++ [acc.1.length]).getD m 0 = acc.1.length := by
      dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl1, Nat.sub_self]; rfl
    have ha2 : (acc.2.1 ++ [0]).getD m 0 = 0 := by
      dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl1, Nat.sub_self]; rfl
    have hb1 : (acc.2.2 ++ [0]).getD m 0 = 0 := by
      dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl2, Nat.sub_self]; rfl
    have hb2 : (acc.2.2 ++ [acc.1.length]).getD m 0 = acc.1.length := by
      dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl2, Nat.sub_self]; rfl
    cases hb : !(mu.getD i false)
    . simp only [Bool.false_eq_true, ite_false]; rw [ha2, hb2]; exact And.intro hg0 hgn
    . simp only [ite_true]; rw [ha1, hb1]; exact And.intro hgn hg0
  | res piv c li ri =>
    match hpr piv c li ri rfl with
    | And.intro hi1 (And.intro hi2 (And.intro hj1 hj2)) =>
      dsimp only [coordLineStep]
      by_cases hkle : Phi.univBeforeCount piv.var <= i
      . have hhk' := hhk piv c li ri rfl hkle
        let b := acc.1.length; let hk := row.getD (Phi.univBeforeCount piv.var) 0
        let i1 := acc.2.1.getD li 0; let i2 := acc.2.1.getD ri 0
        let j1 := acc.2.2.getD li 0; let j2 := acc.2.2.getD ri 0
        let gs : List Gate :=
          [ .var piv.var, .neg b, .ite (b + 1) i1 i2, .and i1 i2, .ite hk (b + 2) (b + 3)
          , .ite (b + 1) j1 j2, .and j1 j2, .ite hk (b + 5) (b + 6) ]
        have hg1 : (acc.2.1 ++ [b + 4]).getD m 0 = b + 4 := by
          dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl1, Nat.sub_self]; rfl
        have hg2 : (acc.2.2 ++ [b + 7]).getD m 0 = b + 7 := by
          dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl2, Nat.sub_self]; rfl
        have hget_b : forall (d : Nat) (hd : d < gs.length), (acc.1 ++ gs)[b + d]? = some gs[d] :=
          fun d hd => hget_ext gs d hd
        have hv0 : evalNode (acc.1 ++ gs) eta b = eta piv.var := by
          have h0 := hget_b 0 (by simp [gs]); simp only [Nat.add_zero] at h0; exact evalNode_var h0
        have hv1 : evalNode (acc.1 ++ gs) eta (b + 1) = !(eta piv.var) := by
          rw [evalNode_neg (hget_b 1 (by simp [gs])) (by omega), hv0]
        have hvi1 : evalNode (acc.1 ++ gs) eta i1 = evalNode acc.1 eta i1 := evalNode_append hwf eta hi1
        have hvi2 : evalNode (acc.1 ++ gs) eta i2 = evalNode acc.1 eta i2 := evalNode_append hwf eta hi2
        have hvj1 : evalNode (acc.1 ++ gs) eta j1 = evalNode acc.1 eta j1 := evalNode_append hwf eta hj1
        have hvj2 : evalNode (acc.1 ++ gs) eta j2 = evalNode acc.1 eta j2 := evalNode_append hwf eta hj2
        have hvhk : evalNode (acc.1 ++ gs) eta hk = evalNode acc.1 eta hk := evalNode_append hwf eta hhk'
        have hlt_b : forall d : Nat, d < gs.length -> forall x : Nat, x < acc.1.length -> x < b + d :=
          fun d _ x hx => by dsimp only [b]; omega
        have hv2 : evalNode (acc.1 ++ gs) eta (b + 2) =
            if !(eta piv.var) then evalNode acc.1 eta i1 else evalNode acc.1 eta i2 := by
          rw [evalNode_ite (hget_b 2 (by simp [gs])) (by omega)
            (hlt_b 2 (by simp [gs]) _ hi1) (hlt_b 2 (by simp [gs]) _ hi2), hv1, hvi1, hvi2]
        have hv3 : evalNode (acc.1 ++ gs) eta (b + 3) = (evalNode acc.1 eta i1 && evalNode acc.1 eta i2) := by
          rw [evalNode_and (hget_b 3 (by simp [gs]))
            (hlt_b 3 (by simp [gs]) _ hi1) (hlt_b 3 (by simp [gs]) _ hi2), hvi1, hvi2]
        have hv4 : evalNode (acc.1 ++ gs) eta (b + 4) =
            if evalNode acc.1 eta hk then (if !(eta piv.var) then evalNode acc.1 eta i1 else evalNode acc.1 eta i2)
            else (evalNode acc.1 eta i1 && evalNode acc.1 eta i2) := by
          rw [evalNode_ite (hget_b 4 (by simp [gs])) (hlt_b 4 (by simp [gs]) _ hhk')
            (by omega) (by omega), hvhk, hv2, hv3]
        have hv5 : evalNode (acc.1 ++ gs) eta (b + 5) =
            if !(eta piv.var) then evalNode acc.1 eta j1 else evalNode acc.1 eta j2 := by
          rw [evalNode_ite (hget_b 5 (by simp [gs])) (by omega)
            (hlt_b 5 (by simp [gs]) _ hj1) (hlt_b 5 (by simp [gs]) _ hj2), hv1, hvj1, hvj2]
        have hv6 : evalNode (acc.1 ++ gs) eta (b + 6) = (evalNode acc.1 eta j1 && evalNode acc.1 eta j2) := by
          rw [evalNode_and (hget_b 6 (by simp [gs]))
            (hlt_b 6 (by simp [gs]) _ hj1) (hlt_b 6 (by simp [gs]) _ hj2), hvj1, hvj2]
        have hv7 : evalNode (acc.1 ++ gs) eta (b + 7) =
            if evalNode acc.1 eta hk then (if !(eta piv.var) then evalNode acc.1 eta j1 else evalNode acc.1 eta j2)
            else (evalNode acc.1 eta j1 && evalNode acc.1 eta j2) := by
          rw [evalNode_ite (hget_b 7 (by simp [gs])) (hlt_b 7 (by simp [gs]) _ hhk')
            (by omega) (by omega), hvhk, hv5, hv6]
        simp only [hkle, ite_true]; exact And.intro (by rw [hg1]; exact hv4) (by rw [hg2]; exact hv7)
      . let b := acc.1.length; let hi := row.getD i 0
        let i1 := acc.2.1.getD li 0; let i2 := acc.2.1.getD ri 0
        let j1 := acc.2.2.getD li 0; let j2 := acc.2.2.getD ri 0
        simp only [hkle, ite_false]
        cases hpa : !(piv.ann.getD i false)
        . simp only [Bool.false_eq_true, ite_false]
          let gs : List Gate := [.and i1 i2, .or j1 j2, .and j1 j2, .ite hi (b + 1) (b + 2)]
          have hg1 : (acc.2.1 ++ [b]).getD m 0 = b := by
            dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl1, Nat.sub_self]; rfl
          have hg2 : (acc.2.2 ++ [b + 3]).getD m 0 = b + 3 := by
            dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl2, Nat.sub_self]; rfl
          have hget_b : forall (d : Nat) (hd : d < gs.length), (acc.1 ++ gs)[b + d]? = some gs[d] :=
            fun d hd => hget_ext gs d hd
          have hlt_b : forall d : Nat, d < gs.length -> forall x : Nat, x < acc.1.length -> x < b + d :=
            fun d _ x hx => by dsimp only [b]; omega
          have hv0 : evalNode (acc.1 ++ gs) eta b = (evalNode acc.1 eta i1 && evalNode acc.1 eta i2) := by
            have h0 := hget_b 0 (by simp [gs]); simp only [Nat.add_zero] at h0
            rw [evalNode_and h0 (hlt_b 0 (by simp [gs]) _ hi1) (hlt_b 0 (by simp [gs]) _ hi2),
              evalNode_append hwf eta hi1, evalNode_append hwf eta hi2]
          have hv1 : evalNode (acc.1 ++ gs) eta (b + 1) = (evalNode acc.1 eta j1 || evalNode acc.1 eta j2) := by
            rw [evalNode_or (hget_b 1 (by simp [gs])) (hlt_b 1 (by simp [gs]) _ hj1) (hlt_b 1 (by simp [gs]) _ hj2),
              evalNode_append hwf eta hj1, evalNode_append hwf eta hj2]
          have hv2 : evalNode (acc.1 ++ gs) eta (b + 2) = (evalNode acc.1 eta j1 && evalNode acc.1 eta j2) := by
            rw [evalNode_and (hget_b 2 (by simp [gs])) (hlt_b 2 (by simp [gs]) _ hj1) (hlt_b 2 (by simp [gs]) _ hj2),
              evalNode_append hwf eta hj1, evalNode_append hwf eta hj2]
          have hv3 : evalNode (acc.1 ++ gs) eta (b + 3) =
              if evalNode acc.1 eta hi then (evalNode acc.1 eta j1 || evalNode acc.1 eta j2)
              else (evalNode acc.1 eta j1 && evalNode acc.1 eta j2) := by
            rw [evalNode_ite (hget_b 3 (by simp [gs])) (hlt_b 3 (by simp [gs]) _ hhi)
              (by omega) (by omega), evalNode_append hwf eta hhi, hv1, hv2]
          exact And.intro (by rw [hg1]; exact hv0) (by rw [hg2]; exact hv3)
        . simp only [ite_true]
          let gs : List Gate := [.or i1 i2, .and i1 i2, .ite hi b (b + 1), .and j1 j2]
          have hg1 : (acc.2.1 ++ [b + 2]).getD m 0 = b + 2 := by
            dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl1, Nat.sub_self]; rfl
          have hg2 : (acc.2.2 ++ [b + 3]).getD m 0 = b + 3 := by
            dsimp only [List.getD]; rw [List.getElem?_append_right (by omega), hl2, Nat.sub_self]; rfl
          have hget_b : forall (d : Nat) (hd : d < gs.length), (acc.1 ++ gs)[b + d]? = some gs[d] :=
            fun d hd => hget_ext gs d hd
          have hlt_b : forall d : Nat, d < gs.length -> forall x : Nat, x < acc.1.length -> x < b + d :=
            fun d _ x hx => by dsimp only [b]; omega
          have hv0 : evalNode (acc.1 ++ gs) eta b = (evalNode acc.1 eta i1 || evalNode acc.1 eta i2) := by
            have h0 := hget_b 0 (by simp [gs]); simp only [Nat.add_zero] at h0
            rw [evalNode_or h0 (hlt_b 0 (by simp [gs]) _ hi1) (hlt_b 0 (by simp [gs]) _ hi2),
              evalNode_append hwf eta hi1, evalNode_append hwf eta hi2]
          have hv1 : evalNode (acc.1 ++ gs) eta (b + 1) = (evalNode acc.1 eta i1 && evalNode acc.1 eta i2) := by
            rw [evalNode_and (hget_b 1 (by simp [gs])) (hlt_b 1 (by simp [gs]) _ hi1) (hlt_b 1 (by simp [gs]) _ hi2),
              evalNode_append hwf eta hi1, evalNode_append hwf eta hi2]
          have hv2 : evalNode (acc.1 ++ gs) eta (b + 2) =
              if evalNode acc.1 eta hi then (evalNode acc.1 eta i1 || evalNode acc.1 eta i2)
              else (evalNode acc.1 eta i1 && evalNode acc.1 eta i2) := by
            rw [evalNode_ite (hget_b 2 (by simp [gs])) (hlt_b 2 (by simp [gs]) _ hhi)
              (by omega) (by omega), evalNode_append hwf eta hhi, hv0, hv1]
          have hv3 : evalNode (acc.1 ++ gs) eta (b + 3) = (evalNode acc.1 eta j1 && evalNode acc.1 eta j2) := by
            rw [evalNode_and (hget_b 3 (by simp [gs])) (hlt_b 3 (by simp [gs]) _ hj1) (hlt_b 3 (by simp [gs]) _ hj2),
              evalNode_append hwf eta hj1, evalNode_append hwf eta hj2]
          exact And.intro (by rw [hg1]; exact hv2) (by rw [hg2]; exact hv3)

private theorem coordLineStep_getD_lt (Phi : QBF) (i : Nat) (hRow : List Nat)
    (acc : Prod (List Gate) (Prod (List Nat) (List Nat))) (line : ExpResLine) {r : Nat}
    (h1 : r < acc.2.1.length) (h2 : r < acc.2.2.length) :
    (coordLineStep Phi i hRow acc line).2.1.getD r 0 = acc.2.1.getD r 0 /\
      (coordLineStep Phi i hRow acc line).2.2.getD r 0 = acc.2.2.getD r 0 := by
  have hgl : forall xs x, r < xs.length -> (xs ++ [x]).getD r 0 = xs.getD r 0 := fun xs x hr => by
    dsimp only [List.getD]; rw [List.getElem?_append_left hr]
  cases line with
  | ax _ mu _ => dsimp only [coordLineStep]; split <;> exact And.intro (hgl _ _ h1) (hgl _ _ h2)
  | res piv _ _ _ =>
    dsimp only [coordLineStep]; split
    . exact And.intro (hgl _ _ h1) (hgl _ _ h2)
    . split <;> exact And.intro (hgl _ _ h1) (hgl _ _ h2)

private theorem coordStateAt_hTable_eval {Phi : QBF} (hvalid : IsValidQBF Phi)
    {pi : ExpResProof} (hv : pi.Valid Phi) {i : Nat} (hi : i < Phi.univCount)
    (tau rho : Nat -> Bool)
    (htau : CNF.eval rho (tauUnitClauses Phi i (evalStratPrefix (coordInterp Phi pi) tau i) tau).toBussCNF = true)
    {r t : Nat} (hr : r < pi.length) (ht : t <= i) {row : List Nat}
    (hrow : (coordStateAt Phi pi i).hTable[r]? = some row) {line : ExpResLine} (hpi : pi[r]? = some line)
    {accNodes : List Gate} (hext : Exists fun e => accNodes = (coordStateAt Phi pi i).nodes ++ e) :
    evalNode accNodes (fun v => rho (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau i) v)) (row.getD t 0) =
      annMatchPrefix (lineAnn line) (coordStateAt Phi pi Phi.univCount).nodes
        (coordStateAt Phi pi Phi.univCount).prevOuts tau t := by
  have hinv := coordStateAt_inv hv i
  have hpref := coordStateAt_prefix Phi pi Phi.univCount i (Nat.le_of_lt hi)
  match hinv.2.2.2.2.2 r hr with
  | Exists.intro r0 (And.intro hr0 (And.intro _ hr0s)) =>
    have hreq : row = r0 := by rw [hrow] at hr0; injection hr0
    subst hreq; have hgv := (hr0s t ht).1
    match hext, hpref.1, hpref.2 with
    | Exists.intro e he, Exists.intro eg heg, Exists.intro eo heo =>
      rw [he, evalNode_append hinv.2.1 _ hgv.lt,
        evalNode_congr (GateVarsIn.mono (fun _ hx => existBefore_mono ht hx) hgv)
          (fun _ hx => tau_agree_of_unitClauses hvalid hi _ tau rho htau hx),
        (hr0s t ht).2 tau line hpi]
      apply annMatchPrefix_congr; intro s hs
      have hs' : s < i := Nat.lt_of_lt_of_le hs ht
      rw [heg, heo]
      have hpo : ((coordStateAt Phi pi i).prevOuts ++ eo).getD s 0 = (coordStateAt Phi pi i).prevOuts.getD s 0 := by
        dsimp only [List.getD]; rw [List.getElem?_append_left (by rw [hinv.2.2.2.1]; exact hs')]
      rw [hpo, evalNode_append hinv.2.1 tau (hinv.2.2.2.2.1 s hs').lt]

private theorem compatPrefix_eq_true_iff_annMatch {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi)
    {i : Nat} (hi : i < Phi.univCount) (tau : Nat -> Bool) {mu : List Bool} (hmu : i < mu.length) :
    annMatchPrefix mu (coordStateAt Phi pi Phi.univCount).nodes
      (coordStateAt Phi pi Phi.univCount).prevOuts tau i = true <->
      compatPrefix mu (evalStratPrefix (coordInterp Phi pi) tau i) = true := by
  have hemp : (pi.isEmpty || Phi.univCount == 0) = false := by
    have h1 : pi.isEmpty = false := by cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => rfl
    have h2 : (Phi.univCount == 0) = false := by
      cases hu : Phi.univCount with | zero => rw [hu] at hi; cases hi | succ _ => rfl
    simp [h1, h2]
  have hsig_len : (evalStratPrefix (coordInterp Phi pi) tau i).length = i := evalStratPrefix_length _ _ _
  rw [annMatchPrefix_eq_true_iff]; dsimp only [compatPrefix]; rw [beq_iff_eq, hsig_len]
  constructor
  . intro hm; apply List.ext_getElem (by rw [List.length_take, Nat.min_eq_left (by omega), hsig_len])
    intro s hs1 _; rw [List.getElem_take]
    have hsi : s < i := by rw [List.length_take, Nat.min_eq_left (by omega)] at hs1; exact hs1
    have hm' := hm s hsi
    have hget_l : mu[s] = mu.getD s false := by dsimp only [List.getD]; rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hget_r : (evalStratPrefix (coordInterp Phi pi) tau i)[s] =
        evalNode (coordStateAt Phi pi Phi.univCount).nodes tau
          ((coordStateAt Phi pi Phi.univCount).prevOuts.getD s 0) := by
      have h1 := evalStratPrefix_getD (coordInterp Phi pi) tau i s hsi
      have h2 : (evalStratPrefix (coordInterp Phi pi) tau i)[s] =
          (evalStratPrefix (coordInterp Phi pi) tau i).getD s false := by
        dsimp only [List.getD]; rw [List.getElem?_eq_getElem (by rw [hsig_len]; exact hsi)]; rfl
      rw [h2, h1]; dsimp only [coordInterp]; rw [hemp]; simp only [Bool.false_eq_true, ite_false]; rfl
    rw [hget_l, hget_r]; exact hm'
  . intro heq s hs
    have htk := congrArg (fun xs : List Bool => xs[s]?) heq
    rw [List.getElem?_take_of_lt hs, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by rw [hsig_len]; exact hs)] at htk
    have hgs : mu[s] = (evalStratPrefix (coordInterp Phi pi) tau i)[s] := by injection htk
    have hget_l : mu.getD s false = mu[s] := by dsimp only [List.getD]; rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hget_r : evalNode (coordStateAt Phi pi Phi.univCount).nodes tau
        ((coordStateAt Phi pi Phi.univCount).prevOuts.getD s 0) =
        (evalStratPrefix (coordInterp Phi pi) tau i)[s] := by
      have h1 := evalStratPrefix_getD (coordInterp Phi pi) tau i s hs
      have h2 : (evalStratPrefix (coordInterp Phi pi) tau i)[s] =
          (evalStratPrefix (coordInterp Phi pi) tau i).getD s false := by
        dsimp only [List.getD]; rw [List.getElem?_eq_getElem (by rw [hsig_len]; exact hs)]; rfl
      rw [h2, h1]; dsimp only [coordInterp]; rw [hemp]; simp only [Bool.false_eq_true, ite_false]; rfl
    rw [hget_l, hget_r, hgs]

private theorem compatPrefix_succ_iff {mu sigma : List Bool} {p : Bool} (hmu : sigma.length < mu.length) :
    compatPrefix mu (sigma ++ [p]) = true <-> (compatPrefix mu sigma = true /\ mu.getD sigma.length false = p) := by
  dsimp only [compatPrefix]; rw [beq_iff_eq, beq_iff_eq, List.length_append, List.length_cons, List.length_nil]
  constructor
  . intro h
    have h1 := congrArg (fun xs : List Bool => xs.take sigma.length) h
    rw [List.take_take, Nat.min_eq_left (by omega),
      List.take_append_of_le_length (Nat.le_refl _), List.take_length] at h1
    have h2 := congrArg (fun xs : List Bool => xs[sigma.length]?) h
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h2
    refine And.intro h1 ?_
    dsimp only [List.getD]; rw [h2]; rfl
  . intro h; have h1 := h.1; have h2 := h.2
    have htk : mu.take (sigma.length + 1) = mu.take sigma.length ++ [mu.getD sigma.length false] := by
      have ha := List.take_succ_eq_append_getElem hmu
      have hb : mu.getD sigma.length false = mu[sigma.length] := by
        dsimp only [List.getD]; rw [List.getElem?_eq_getElem hmu]; rfl
      rw [hb]; exact ha
    rw [htk, h1, h2]

private theorem coordLevelOutputs_pointSem {Phi : QBF} (hvalid : IsValidQBF Phi)
    {pi : ExpResProof} (hv : pi.Valid Phi) {i : Nat} (hi : i < Phi.univCount)
    (tau rho : Nat -> Bool) (p : Bool)
    (htau : CNF.eval rho (tauUnitClauses Phi i (evalStratPrefix (coordInterp Phi pi) tau i) tau).toBussCNF = true) :
    let st := coordStateAt Phi pi i
    let sigma := evalStratPrefix (coordInterp Phi pi) tau i
    let res1 := coordLevelOutputs Phi pi i st
    forall r : Nat, r < pi.length -> forall line : ExpResLine, pi[r]? = some line ->
      PointSem (expSlice Phi (sigma ++ [p])).toBussCNF
        (expDiff Phi (sigma ++ [p])).toBussCNF rho line.clause
        (evalNode res1.1 (fun v => rho (annVarMap Phi sigma v))
          (if p then res1.2.2.getD r 0 else res1.2.1.getD r 0)) := by
  let st := coordStateAt Phi pi i
  let sigma := evalStratPrefix (coordInterp Phi pi) tau i
  let rho_fn := fun v : Nat => rho (annVarMap Phi sigma v)
  have hinv := coordStateAt_inv hv i
  have hsig_len : sigma.length = i := evalStratPrefix_length _ _ _
  have hawf := coordLevelOutputsAt_wf hv hinv
  have hfold : forall m : Nat, m <= pi.length ->
      forall r : Nat, r < m -> forall line : ExpResLine, pi[r]? = some line ->
        PointSem (expSlice Phi (sigma ++ [p])).toBussCNF
          (expDiff Phi (sigma ++ [p])).toBussCNF rho line.clause
          (evalNode (coordLevelOutputsAt Phi pi i st m).1 rho_fn
            (if p then (coordLevelOutputsAt Phi pi i st m).2.2.getD r 0
             else (coordLevelOutputsAt Phi pi i st m).2.1.getD r 0)) := by
    intro m; induction m with
    | zero => intro _ r hr; cases hr
    | succ m ih =>
      intro hm; have hm' : m < pi.length := by omega
      have hih := ih (Nat.le_of_lt hm')
      have hw := hawf m (Nat.le_of_lt hm')
      dsimp only at hw
      let acc := coordLevelOutputsAt Phi pi i st m
      cases hpi : pi[m]? with
      | none =>
        have hs : (pi[m]?).isSome := by simp [hm']
        rw [hpi] at hs; cases hs
      | some line =>
        match hinv.2.2.2.2.2 m hm' with
        | Exists.intro row (And.intro hrow (And.intro _ hrow_spec)) =>
          have hzip_len : (pi.zip st.hTable).length = pi.length := by rw [List.length_zip, hinv.2.2.1, Nat.min_self]
          have htake : (pi.zip st.hTable).take (m + 1) = (pi.zip st.hTable).take m ++ [(line, row)] := by
            have h1 := List.take_succ_eq_append_getElem (by rw [hzip_len]; exact hm')
            rw [List.getElem?_eq_some_iff] at hpi hrow
            cases hpi with | intro _ h1p => cases hrow with | intro _ h2r =>
            rw [List.getElem_zip, h1p, h2r] at h1; exact h1
          have hstep_eq : coordLevelOutputsAt Phi pi i st (m + 1) = coordLineStep Phi i row acc line := by
            dsimp only [coordLevelOutputsAt, acc]; rw [htake, List.foldl_append]; rfl
          rw [hstep_eq]
          have hext := coordLineStep_nodes_ext Phi i row acc line
          intro r hr line' hpi'
          by_cases hrm : r < m
          . have hps := hih r hrm line' hpi'
            have hgi_lt : (if p then acc.2.2.getD r 0 else acc.2.1.getD r 0) < acc.1.length := by
              cases p <;> first | exact (hw.2.2.2.2.2 r hrm).1.lt | exact (hw.2.2.2.2.2 r hrm).2.lt
            have hgd := coordLineStep_getD_lt Phi i row acc line (by rw [hw.2.2.1]; exact hrm)
              (by rw [hw.2.2.2.1]; exact hrm)
            have hgd' : (if p then (coordLineStep Phi i row acc line).2.2.getD r 0
                else (coordLineStep Phi i row acc line).2.1.getD r 0) =
                (if p then acc.2.2.getD r 0 else acc.2.1.getD r 0) := by
              cases p <;> first | exact hgd.1 | exact hgd.2
            rw [hgd']
            match hext with
            | Exists.intro ext hext_eq => rw [hext_eq, evalNode_append hw.2.1 rho_fn hgi_lt]; exact hps
          . have hreq : r = m := by omega
            subst hreq
            have hleq : line' = line := by rw [hpi] at hpi'; injection hpi' with heq; exact heq.symm
            subst hleq
            have hhi_acc : row.getD i 0 < acc.1.length := by
              match hw.2.2.2.2.1 with
              | Exists.intro e he => rw [he]; exact (hrow_spec i (Nat.le_refl _)).1.append.lt
            have hhk_acc : forall piv c li ri, line' = .res piv c li ri -> Phi.univBeforeCount piv.var <= i ->
                row.getD (Phi.univBeforeCount piv.var) 0 < acc.1.length := by
              intro piv c li ri _ hk
              match hw.2.2.2.2.1 with
              | Exists.intro e he => rw [he]; exact (hrow_spec _ hk).1.append.lt
            have hpr_acc : forall piv c li ri, line' = .res piv c li ri ->
                acc.2.1.getD li 0 < acc.1.length /\ acc.2.1.getD ri 0 < acc.1.length /\
                acc.2.2.getD li 0 < acc.1.length /\ acc.2.2.getD ri 0 < acc.1.length := by
              intro piv c li ri heq; rw [heq] at hpi
              match hv.2 r hm' (.res piv c li ri) hpi with
              | And.intro hli (And.intro hri _) =>
                exact And.intro (hw.2.2.2.2.2 li hli).1.lt (And.intro (hw.2.2.2.2.2 ri hri).1.lt
                  (And.intro (hw.2.2.2.2.2 li hli).2.lt (hw.2.2.2.2.2 ri hri).2.lt))
            have hev := coordLineStep_eval rho_fn hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hhi_acc hhk_acc hpr_acc
            have hvm := hv.2 r hm' line' hpi
            cases line' with
            | ax base mu c =>
              match hvm with
              | And.intro hbase (And.intro hmlen (And.intro hsat hc)) =>
                have hhi_v : evalNode acc.1 rho_fn (row.getD i 0) =
                    annMatchPrefix mu (coordStateAt Phi pi Phi.univCount).nodes
                      (coordStateAt Phi pi Phi.univCount).prevOuts tau i :=
                  coordStateAt_hTable_eval hvalid hv hi tau rho htau hm' (Nat.le_refl _) hrow hpi hw.2.2.2.2.1
                have hcomp : compatPrefix mu (sigma ++ [p]) =
                    (evalNode acc.1 rho_fn (row.getD i 0) && (mu.getD i false == p)) := by
                  have h1 : compatPrefix mu (sigma ++ [p]) = true <->
                      (evalNode acc.1 rho_fn (row.getD i 0) = true /\ mu.getD i false = p) := by
                    rw [compatPrefix_succ_iff (by rw [hsig_len, hmlen]; exact hi), hsig_len, hhi_v,
                      compatPrefix_eq_true_iff_annMatch hv hi tau (by rw [hmlen]; exact hi)]
                  apply Bool.eq_iff_iff.mpr
                  rw [Bool.and_eq_true, beq_iff_eq]
                  exact h1
                have hside : evalNode (coordLineStep Phi i row acc (.ax base mu c)).1 rho_fn
                    (if p then (coordLineStep Phi i row acc (.ax base mu c)).2.2.getD r 0
                     else (coordLineStep Phi i row acc (.ax base mu c)).2.1.getD r 0) =
                    !(compatPrefix mu (sigma ++ [p])) := by
                  dsimp only at hev; rw [hcomp]
                  cases hp : p <;> simp only [Bool.false_eq_true, ite_false, ite_true]
                  . rw [hev.1]; cases mu.getD i false <;> cases evalNode acc.1 rho_fn (row.getD i 0) <;> rfl
                  . rw [hev.2]; cases mu.getD i false <;> cases evalNode acc.1 rho_fn (row.getD i 0) <;> rfl
                rw [hside]
                have hmem_ax : forall pred : List Bool -> Bool, pred mu = true ->
                    Membership.mem (expFilter Phi pred).toBussCNF c.toBussClause := by
                  intro pred hpr
                  have hinst : Membership.mem (expAtAssign Phi mu) c := by
                    dsimp only [expAtAssign]; rw [List.mem_map]
                    exact Exists.intro base (And.intro (List.mem_filter.mpr (And.intro hbase (by simp [hsat]))) hc.symm)
                  dsimp only [AnnCNF.toBussCNF, expFilter]; rw [List.mem_map]
                  exact Exists.intro c (And.intro (List.mem_flatMap.mpr (Exists.intro mu
                    (And.intro (List.mem_filter.mpr (And.intro ((mem_allBoolLists Phi.univCount mu).mpr hmlen) hpr))
                      hinst))) rfl)
                cases hcp : compatPrefix mu (sigma ++ [p])
                . exact And.intro (fun _ => Or.inr rfl) (fun hq => Or.inl (by
                    have hm := hmem_ax (fun x => !(compatPrefix x (sigma ++ [p]))) (by simp [hcp])
                    dsimp only [expFilter, AnnCNF.toBussCNF] at hm
                    dsimp only [expDiff, expFilter, AnnCNF.toBussCNF, ExpResLine.clause] at hq
                    dsimp only [expDiff, expFilter,
                      AnnCNF.toBussCNF, ExpResLine.clause]
                    rw [restrictClause_self_of_mem hm]
                    exact (List.all_eq_true.mp hq) c.toBussClause hm))
                . exact And.intro (fun hp => Or.inl (by
                    have hm := hmem_ax (fun x => compatPrefix x (sigma ++ [p])) hcp
                    dsimp only [expFilter, AnnCNF.toBussCNF] at hm
                    dsimp only [expSlice, expFilter, AnnCNF.toBussCNF, ExpResLine.clause] at hp
                    dsimp only [expSlice, expFilter,
                      AnnCNF.toBussCNF, ExpResLine.clause]
                    rw [restrictClause_self_of_mem hm]
                    exact (List.all_eq_true.mp hp) c.toBussClause hm)) (fun _ => Or.inr rfl)
            | res piv c li ri =>
              match hvm with
              | And.intro hli (And.intro hri (And.intro _ (And.intro hpiv_len
                  (Exists.intro l1 (Exists.intro l2 (And.intro hl1' (And.intro hl2' hstep))))))) =>
                have hs1 := hih li hli l1 hl1'
                have hs2 := hih ri hri l2 hl2'
                dsimp only at hev
                by_cases hkle : Phi.univBeforeCount piv.var <= i
                . simp only [hkle, ite_true] at hev
                  have hev_p : evalNode (coordLineStep Phi i row acc (.res piv c li ri)).1 rho_fn
                      (if p then (coordLineStep Phi i row acc (.res piv c li ri)).2.2.getD r 0
                       else (coordLineStep Phi i row acc (.res piv c li ri)).2.1.getD r 0) =
                      if evalNode acc.1 rho_fn (row.getD (Phi.univBeforeCount piv.var) 0) then
                        (if !(rho_fn piv.var) then
                          evalNode acc.1 rho_fn (if p then acc.2.2.getD li 0 else acc.2.1.getD li 0)
                        else evalNode acc.1 rho_fn (if p then acc.2.2.getD ri 0 else acc.2.1.getD ri 0))
                      else evalNode acc.1 rho_fn (if p then acc.2.2.getD li 0 else acc.2.1.getD li 0) &&
                        evalNode acc.1 rho_fn (if p then acc.2.2.getD ri 0 else acc.2.1.getD ri 0) := by
                    cases p <;> first | exact hev.1 | exact hev.2
                  rw [hev_p]
                  have hhk_v : evalNode acc.1 rho_fn (row.getD (Phi.univBeforeCount piv.var) 0) =
                      annMatchPrefix piv.ann (coordStateAt Phi pi Phi.univCount).nodes
                        (coordStateAt Phi pi Phi.univCount).prevOuts tau (Phi.univBeforeCount piv.var) :=
                    coordStateAt_hTable_eval hvalid hv hi tau rho htau hm' hkle hrow hpi hw.2.2.2.2.1
                  cases hbv : evalNode acc.1 rho_fn (row.getD (Phi.univBeforeCount piv.var) 0)
                  . simp only [Bool.false_eq_true, ite_false]
                    have hnm : Not (Membership.mem (CNF.vars (expSlice Phi (sigma ++ [p])).toBussCNF) piv.toNat) := by
                      intro hm
                      match mem_cnfVars_expFilter hm with
                      | Exists.intro mu (And.intro _ (And.intro hmu_c hpa)) =>
                        have htake_k : mu.take (Phi.univBeforeCount piv.var) =
                            (sigma ++ [p]).take (Phi.univBeforeCount piv.var) := by
                          dsimp only [compatPrefix] at hmu_c; rw [beq_iff_eq] at hmu_c
                          have h1 := congrArg (fun xs : List Bool => xs.take (Phi.univBeforeCount piv.var)) hmu_c
                          rwa [List.take_take, Nat.min_eq_left (by rw [List.length_append, hsig_len]; omega)] at h1
                        have htk_s : (sigma ++ [p]).take (Phi.univBeforeCount piv.var) =
                            sigma.take (Phi.univBeforeCount piv.var) :=
                          List.take_append_of_le_length (by rw [hsig_len]; exact hkle)
                        have hann_eq : piv.ann = sigma.take (Phi.univBeforeCount piv.var) := by rw [hpa, htake_k, htk_s]
                        have hmp : annMatchPrefix piv.ann (coordStateAt Phi pi Phi.univCount).nodes
                            (coordStateAt Phi pi Phi.univCount).prevOuts tau (Phi.univBeforeCount piv.var) = true := by
                          rw [annMatchPrefix_eq_true_iff]
                          intro s hs
                          have h1 := evalStratPrefix_getD (coordInterp Phi pi) tau i s (Nat.lt_of_lt_of_le hs hkle)
                          have hemp : (pi.isEmpty || Phi.univCount == 0) = false := by
                            have ha : pi.isEmpty = false := by
                              cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => rfl
                            have hb : (Phi.univCount == 0) = false := by
                              cases hu : Phi.univCount with | zero => rw [hu] at hi; cases hi | succ _ => rfl
                            simp [ha, hb]
                          have htk_el := congrArg (fun xs : List Bool => xs[s]?) hann_eq
                          rw [List.getElem?_eq_getElem (by rw [hpiv_len]; exact hs),
                            List.getElem?_take_of_lt hs, List.getElem?_eq_getElem (by rw [hsig_len]; omega)] at htk_el
                          have hps : piv.ann[s] = sigma[s] := by injection htk_el
                          have hg1 : piv.ann.getD s false = piv.ann[s] := by
                            dsimp only [List.getD]; rw [List.getElem?_eq_getElem (by rw [hpiv_len]; exact hs)]; rfl
                          have hg2 : sigma.getD s false = sigma[s] := by
                            dsimp only [List.getD]; rw [List.getElem?_eq_getElem (by rw [hsig_len]; omega)]; rfl
                          rw [hg1, hps, <- hg2]
                          have hco : (coordInterp Phi pi).nodes = (coordStateAt Phi pi Phi.univCount).nodes /\
                              (coordInterp Phi pi).outputs = (coordStateAt Phi pi Phi.univCount).prevOuts := by
                            dsimp only [coordInterp, coordInterpState]; rw [hemp]
                            simp only [Bool.false_eq_true, ite_false]; exact And.intro rfl rfl
                          rw [<- hco.1, <- hco.2, <- h1]
                        rw [hbv] at hhk_v; rw [hmp] at hhk_v; cases hhk_v
                    exact pointSem_and hstep hnm hs1 hs2
                  . simp only [ite_true]
                    have heq_ann : piv.ann = sigma.take (Phi.univBeforeCount piv.var) := by
                      rw [hbv] at hhk_v
                      have hm' := (annMatchPrefix_eq_true_iff _ _ _ _ _).mp hhk_v.symm
                      apply List.ext_getElem (by
                        rw [hpiv_len, List.length_take, Nat.min_eq_left (by rw [hsig_len]; exact hkle)])
                      intro s hs1' _
                      have hs_k : s < Phi.univBeforeCount piv.var := by rw [hpiv_len] at hs1'; exact hs1'
                      have h1 := evalStratPrefix_getD (coordInterp Phi pi) tau i s (Nat.lt_of_lt_of_le hs_k hkle)
                      have hemp : (pi.isEmpty || Phi.univCount == 0) = false := by
                        have ha : pi.isEmpty = false := by
                          cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => rfl
                        have hb : (Phi.univCount == 0) = false := by
                          cases hu : Phi.univCount with | zero => rw [hu] at hi; cases hi | succ _ => rfl
                        simp [ha, hb]
                      rw [List.getElem_take]
                      have hg1 : piv.ann[s] = piv.ann.getD s false := by
                        dsimp only [List.getD]; rw [List.getElem?_eq_getElem (by rw [hpiv_len]; exact hs_k)]; rfl
                      have hg2 : sigma[s] = sigma.getD s false := by
                        dsimp only [List.getD]; rw [List.getElem?_eq_getElem (by rw [hsig_len]; omega)]; rfl
                      rw [hg1, hg2]
                      have hco : (coordInterp Phi pi).nodes = (coordStateAt Phi pi Phi.univCount).nodes /\
                          (coordInterp Phi pi).outputs = (coordStateAt Phi pi Phi.univCount).prevOuts := by
                        dsimp only [coordInterp, coordInterpState]; rw [hemp]
                        simp only [Bool.false_eq_true, ite_false]; exact And.intro rfl rfl
                      have h1' : sigma.getD s false = evalNode (coordStateAt Phi pi Phi.univCount).nodes tau
                          ((coordStateAt Phi pi Phi.univCount).prevOuts.getD s 0) := by
                        rw [<- hco.1, <- hco.2, <- h1]
                      rw [h1']; exact hm' s hs_k
                    have hrfn : rho_fn piv.var = rho piv.toNat := by
                      dsimp only [rho_fn, annVarMap]; rw [<- heq_ann]
                    rw [hrfn]
                    exact pointSem_ite hstep hs1 hs2
                . have hlt_piv : i < Phi.univBeforeCount piv.var := by omega
                  have hhi_v : evalNode acc.1 rho_fn (row.getD i 0) =
                      annMatchPrefix piv.ann (coordStateAt Phi pi Phi.univCount).nodes
                        (coordStateAt Phi pi Phi.univCount).prevOuts tau i :=
                    coordStateAt_hTable_eval hvalid hv hi tau rho htau hm' (Nat.le_refl _) hrow hpi hw.2.2.2.2.1
                  have hcomp_p : compatPrefix piv.ann (sigma ++ [p]) =
                      (evalNode acc.1 rho_fn (row.getD i 0) && (piv.ann.getD i false == p)) := by
                    have h1 : compatPrefix piv.ann (sigma ++ [p]) = true <->
                        (evalNode acc.1 rho_fn (row.getD i 0) = true /\ piv.ann.getD i false = p) := by
                      rw [compatPrefix_succ_iff (by rw [hsig_len, hpiv_len]; exact hlt_piv), hsig_len, hhi_v,
                        compatPrefix_eq_true_iff_annMatch hv hi tau (by rw [hpiv_len]; exact hlt_piv)]
                    apply Bool.eq_iff_iff.mpr; rw [Bool.and_eq_true, beq_iff_eq]; exact h1
                  cases hcp : compatPrefix piv.ann (sigma ++ [p])
                  . have hnm : Not (Membership.mem (CNF.vars (expSlice Phi (sigma ++ [p])).toBussCNF) piv.toNat) := by
                      intro hm
                      match mem_cnfVars_expFilter hm with
                      | Exists.intro mu (And.intro _ (And.intro hmu_c hpa)) =>
                        have hle_p : (sigma ++ [p]).length <= piv.ann.length := by
                          rw [List.length_append, List.length_cons, List.length_nil, hsig_len, hpiv_len]; omega
                        dsimp only [compatPrefix] at hmu_c hcp
                        rw [hpa, <- hpiv_len, List.take_take, Nat.min_eq_left hle_p, hmu_c] at hcp; cases hcp
                    have hev_a : evalNode (coordLineStep Phi i row acc (.res piv c li ri)).1 rho_fn
                        (if p then (coordLineStep Phi i row acc (.res piv c li ri)).2.2.getD r 0
                         else (coordLineStep Phi i row acc (.res piv c li ri)).2.1.getD r 0) =
                        (evalNode acc.1 rho_fn (if p then acc.2.2.getD li 0 else acc.2.1.getD li 0) &&
                         evalNode acc.1 rho_fn (if p then acc.2.2.getD ri 0 else acc.2.1.getD ri 0)) := by
                      simp only [hkle, ite_false] at hev
                      rw [hcp] at hcomp_p
                      cases hp : p <;> simp only [Bool.false_eq_true, ite_false, ite_true]
                      . cases hpi_i : piv.ann.getD i false <;>
                          simp only [hp, hpi_i, Bool.not_false, Bool.not_true, Bool.false_eq_true,
                            ite_false, ite_true] at hev hcomp_p
                        . rw [hev.1]; cases hev_hi : evalNode acc.1 rho_fn (row.getD i 0)
                          . simp only [Bool.false_eq_true, ite_false]; rfl
                          . rw [hev_hi, beq_self_eq_true, Bool.true_and] at hcomp_p; cases hcomp_p
                        . exact hev.1
                      . cases hpi_i : piv.ann.getD i false <;>
                          simp only [hp, hpi_i, Bool.not_false, Bool.not_true, Bool.false_eq_true,
                            ite_false, ite_true] at hev hcomp_p
                        . exact hev.2
                        . rw [hev.2]; cases hev_hi : evalNode acc.1 rho_fn (row.getD i 0)
                          . simp only [Bool.false_eq_true, ite_false]; rfl
                          . rw [hev_hi, beq_self_eq_true, Bool.true_and] at hcomp_p; cases hcomp_p
                    rw [hev_a]; exact pointSem_and hstep hnm hs1 hs2
                  . have hnm : Not (Membership.mem (CNF.vars (expDiff Phi (sigma ++ [p])).toBussCNF) piv.toNat) := by
                      intro hm
                      match mem_cnfVars_expFilter hm with
                      | Exists.intro mu (And.intro _ (And.intro hmu_c hpa)) =>
                        have hle_p : (sigma ++ [p]).length <= piv.ann.length := by
                          rw [List.length_append, List.length_cons, List.length_nil, hsig_len, hpiv_len]; omega
                        dsimp only [compatPrefix] at hmu_c hcp
                        rw [hpa, <- hpiv_len, List.take_take, Nat.min_eq_left hle_p] at hcp
                        rw [hcp] at hmu_c; cases hmu_c
                    have hev_o : evalNode (coordLineStep Phi i row acc (.res piv c li ri)).1 rho_fn
                        (if p then (coordLineStep Phi i row acc (.res piv c li ri)).2.2.getD r 0
                         else (coordLineStep Phi i row acc (.res piv c li ri)).2.1.getD r 0) =
                        (evalNode acc.1 rho_fn (if p then acc.2.2.getD li 0 else acc.2.1.getD li 0) ||
                         evalNode acc.1 rho_fn (if p then acc.2.2.getD ri 0 else acc.2.1.getD ri 0)) := by
                      simp only [hkle, ite_false] at hev
                      rw [hcp] at hcomp_p
                      have hba := (Bool.and_eq_true _ _).mp hcomp_p.symm
                      rw [hba.1, beq_iff_eq.mp hba.2] at hev
                      cases p <;>
                        (simp only [Bool.not_false, Bool.not_true,
                            Bool.false_eq_true, ite_false, ite_true] at hev
                         simp only [Bool.false_eq_true, ite_false, ite_true])
                      . exact hev.1
                      . exact hev.2
                    rw [hev_o]; exact pointSem_or hstep hnm hs1 hs2
  have hpi := hfold pi.length (Nat.le_refl _)
  have hzip_len : (pi.zip st.hTable).length = pi.length := by rw [List.length_zip, hinv.2.2.1, Nat.min_self]
  have htk : (pi.zip st.hTable).take pi.length = pi.zip st.hTable :=
    List.take_of_length_le (by rw [hzip_len]; exact Nat.le_refl _)
  dsimp only [coordLevelOutputsAt] at hpi
  rwa [htk] at hpi

private theorem coordStateAt_hTable_eval_tau {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi)
    {i : Nat} (hi : i < Phi.univCount) (tau : Nat -> Bool) {r t : Nat} (hr : r < pi.length) (ht : t <= i)
    {row : List Nat} (hrow : (coordStateAt Phi pi i).hTable[r]? = some row)
    {line : ExpResLine} (hpi : pi[r]? = some line)
    {accNodes : List Gate} (hext : Exists fun e => accNodes = (coordStateAt Phi pi i).nodes ++ e) :
    evalNode accNodes tau (row.getD t 0) =
      annMatchPrefix (lineAnn line) (coordStateAt Phi pi Phi.univCount).nodes
        (coordStateAt Phi pi Phi.univCount).prevOuts tau t := by
  have hinv := coordStateAt_inv hv i
  have hpref := coordStateAt_prefix Phi pi Phi.univCount i (Nat.le_of_lt hi)
  match hinv.2.2.2.2.2 r hr with
  | Exists.intro r0 (And.intro hr0 (And.intro _ hr0s)) =>
    have hreq : row = r0 := by rw [hrow] at hr0; injection hr0
    subst hreq; have hgv := (hr0s t ht).1
    match hext, hpref.1, hpref.2 with
    | Exists.intro e he, Exists.intro eg heg, Exists.intro eo heo =>
      rw [he, evalNode_append hinv.2.1 tau hgv.lt, (hr0s t ht).2 tau line hpi]
      apply annMatchPrefix_congr; intro s hs
      have hs' : s < i := Nat.lt_of_lt_of_le hs ht
      rw [heg, heo]
      have hpo : ((coordStateAt Phi pi i).prevOuts ++ eo).getD s 0 = (coordStateAt Phi pi i).prevOuts.getD s 0 := by
        dsimp only [List.getD]; rw [List.getElem?_append_left (by rw [hinv.2.2.2.1]; exact hs')]
      rw [hpo, evalNode_append hinv.2.1 tau (hinv.2.2.2.2.1 s hs').lt]

private theorem coordInterp_level0_excl {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi)
    (eta : Nat -> Bool) :
    let res0 := coordLevelOutputs Phi pi 0 (coordStateAt Phi pi 0)
    forall r : Nat, r < pi.length ->
      evalNode res0.1 eta (res0.2.2.getD r 0) = !(evalNode res0.1 eta (res0.2.1.getD r 0)) := by
  let st0 := coordStateAt Phi pi 0
  have hinv := coordStateAt_inv hv 0
  have hawf := coordLevelOutputsAt_wf hv hinv
  have hfold : forall m : Nat, m <= pi.length ->
      forall r : Nat, r < m ->
        evalNode (coordLevelOutputsAt Phi pi 0 st0 m).1 eta ((coordLevelOutputsAt Phi pi 0 st0 m).2.2.getD r 0) =
          !(evalNode (coordLevelOutputsAt Phi pi 0 st0 m).1 eta
              ((coordLevelOutputsAt Phi pi 0 st0 m).2.1.getD r 0)) := by
    intro m; induction m with
    | zero => intro _ r hr; cases hr
    | succ m ih =>
      intro hm; have hm' : m < pi.length := by omega
      have hih := ih (Nat.le_of_lt hm')
      have hw := hawf m (Nat.le_of_lt hm')
      dsimp only at hw
      let acc := coordLevelOutputsAt Phi pi 0 st0 m
      cases hpi : pi[m]? with
      | none =>
        have hs : (pi[m]?).isSome := by simp [hm']
        rw [hpi] at hs; cases hs
      | some line =>
        match hinv.2.2.2.2.2 m hm' with
        | Exists.intro row (And.intro hrow _) =>
          have hzip_len : (pi.zip st0.hTable).length = pi.length := by rw [List.length_zip, hinv.2.2.1, Nat.min_self]
          have htake : (pi.zip st0.hTable).take (m + 1) = (pi.zip st0.hTable).take m ++ [(line, row)] := by
            have h1 := List.take_succ_eq_append_getElem (by rw [hzip_len]; exact hm')
            rw [List.getElem?_eq_some_iff] at hpi hrow
            cases hpi with | intro _ h1p => cases hrow with | intro _ h2r =>
            rw [List.getElem_zip, h1p, h2r] at h1; exact h1
          have hstep_eq : coordLevelOutputsAt Phi pi 0 st0 (m + 1) = coordLineStep Phi 0 row acc line := by
            dsimp only [coordLevelOutputsAt, acc]; rw [htake, List.foldl_append]; rfl
          rw [hstep_eq]
          intro r hr
          by_cases hrm : r < m
          . have hgd := coordLineStep_getD_lt Phi 0 row acc line (by rw [hw.2.2.1]; exact hrm)
              (by rw [hw.2.2.2.1]; exact hrm)
            rw [hgd.1, hgd.2]
            match coordLineStep_nodes_ext Phi 0 row acc line with
            | Exists.intro ext hext =>
              rw [hext, evalNode_append hw.2.1 eta (hw.2.2.2.2.2 r hrm).1.lt,
                evalNode_append hw.2.1 eta (hw.2.2.2.2.2 r hrm).2.lt]
              exact hih r hrm
          . have hreq : r = m := by omega
            subst hreq
            have hrow0 : row = [0] := by
              dsimp only [st0, coordStateAt] at hrow
              rw [List.range_zero, List.foldl] at hrow
              dsimp only at hrow; rw [List.getElem?_replicate] at hrow
              simp [hm'] at hrow; exact hrow.symm
            have hz : evalNode acc.1 eta 0 = true := by
              match hw.1 with | Exists.intro e he => rw [he]; exact evalNode_const (by rfl)
            have hzlt : 0 < acc.1.length := by match hw.1 with | Exists.intro e he => rw [he]; simp
            have hpr_acc : forall piv c li ri, line = .res piv c li ri ->
                acc.2.1.getD li 0 < acc.1.length /\ acc.2.1.getD ri 0 < acc.1.length /\
                acc.2.2.getD li 0 < acc.1.length /\ acc.2.2.getD ri 0 < acc.1.length := by
              intro piv c li ri heq; rw [heq] at hpi
              match hv.2 r hm' (.res piv c li ri) hpi with
              | And.intro hli (And.intro hri _) =>
                exact And.intro (hw.2.2.2.2.2 li hli).1.lt (And.intro (hw.2.2.2.2.2 ri hri).1.lt
                  (And.intro (hw.2.2.2.2.2 li hli).2.lt (hw.2.2.2.2.2 ri hri).2.lt))
            have hrow_lt : row.getD 0 0 < acc.1.length := by rw [hrow0]; exact hzlt
            have hev := coordLineStep_eval (Phi := Phi) (i := 0) (m := r) (acc := acc) (line := line)
              (row := row) eta hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1
              hrow_lt (fun _ _ _ _ _ hk => by rw [Nat.le_zero.mp hk]; exact hrow_lt) hpr_acc
            have hr0 : row.getD 0 0 = 0 := by rw [hrow0]; rfl
            cases line with
            | ax _ mu _ =>
              dsimp only at hev; rw [hev.1, hev.2, hr0, hz]
              cases !(mu.getD 0 false) <;> rfl
            | res piv c li ri =>
              dsimp only at hev
              match hv.2 r hm' (.res piv c li ri) hpi with
              | And.intro hli (And.intro hri _) =>
                have hi1 := hih li hli; have hi2 := hih ri hri
                by_cases hkle : Phi.univBeforeCount piv.var <= 0
                . simp only [hkle, ite_true] at hev
                  rw [hev.1, hev.2, Nat.le_zero.mp hkle, hr0, hz]
                  simp only [ite_true]; rw [hi1, hi2]
                  cases !(eta piv.var) <;> rfl
                . simp only [hkle, ite_false] at hev
                  rw [hr0, hz] at hev
                  simp only [eq_self, ite_true] at hev
                  cases hpa : !(piv.ann.getD 0 false)
                  . simp only [hpa, Bool.false_eq_true, ite_false] at hev
                    rw [hev.1, hev.2, hi1, hi2]
                    cases evalNode acc.1 eta (acc.2.1.getD li 0) <;>
                      cases evalNode acc.1 eta (acc.2.1.getD ri 0) <;> rfl
                  . simp only [hpa, ite_true] at hev
                    rw [hev.1, hev.2, hi1, hi2]
                    cases evalNode acc.1 eta (acc.2.1.getD li 0) <;>
                      cases evalNode acc.1 eta (acc.2.1.getD ri 0) <;> rfl
  have hpi := hfold pi.length (Nat.le_refl _)
  have hzip_len : (pi.zip st0.hTable).length = pi.length := by rw [List.length_zip, hinv.2.2.1, Nat.min_self]
  have htk : (pi.zip st0.hTable).take pi.length = pi.zip st0.hTable :=
    List.take_of_length_le (by rw [hzip_len]; exact Nat.le_refl _)
  dsimp only [coordLevelOutputsAt] at hpi
  rwa [htk] at hpi

private theorem coordInterp_step_mono {Phi : QBF} (hvalid : IsValidQBF Phi)
    {pi : ExpResProof} (hv : pi.Valid Phi) {m : Nat} (hm1 : m + 1 < Phi.univCount)
    (tau rho : Nat -> Bool)
    (htau : CNF.eval rho (tauUnitClauses Phi (m + 1)
      (evalStratPrefix (coordInterp Phi pi) tau (m + 1)) tau).toBussCNF = true) :
    let n := m + 1
    let stM := coordStateAt Phi pi m
    let stN := coordStateAt Phi pi n
    let resM := coordLevelOutputs Phi pi m stM
    let resN := coordLevelOutputs Phi pi n stN
    let rho_fn := fun v : Nat => rho (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau n) v)
    let p_prev := evalNode (coordInterp Phi pi).nodes tau ((coordInterp Phi pi).outputs.getD m 0)
    forall r : Nat, r < pi.length ->
      evalNode resN.1 rho_fn (resN.2.1.getD r 0) = true ->
      evalNode resN.1 rho_fn (resN.2.2.getD r 0) = true ->
      evalNode resM.1 tau (if p_prev then resM.2.2.getD r 0 else resM.2.1.getD r 0) = true := by
  let n := m + 1
  let stM := coordStateAt Phi pi m; let stN := coordStateAt Phi pi n
  let sigmaN := evalStratPrefix (coordInterp Phi pi) tau n
  let rho_fn := fun v : Nat => rho (annVarMap Phi sigmaN v)
  let p_prev := evalNode (coordInterp Phi pi).nodes tau ((coordInterp Phi pi).outputs.getD m 0)
  have hemp : (pi.isEmpty || Phi.univCount == 0) = false := by
    have ha : pi.isEmpty = false := by cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => rfl
    have hb : (Phi.univCount == 0) = false := by
      cases hu : Phi.univCount with | zero => rw [hu] at hm1; cases hm1 | succ _ => rfl
    simp [ha, hb]
  have hp_eq : p_prev = evalNode (coordStateAt Phi pi Phi.univCount).nodes tau
      ((coordStateAt Phi pi Phi.univCount).prevOuts.getD m 0) := by
    dsimp only [p_prev, coordInterp]; rw [hemp]; simp only [Bool.false_eq_true, ite_false]; rfl
  have hinvM := coordStateAt_inv hv m; have hinvN := coordStateAt_inv hv n
  have hawfM := coordLevelOutputsAt_wf hv hinvM; have hawfN := coordLevelOutputsAt_wf hv hinvN
  have hfold : forall k : Nat, k <= pi.length ->
      forall r : Nat, r < k ->
        evalNode (coordLevelOutputsAt Phi pi n stN k).1 rho_fn
          ((coordLevelOutputsAt Phi pi n stN k).2.1.getD r 0) = true ->
        evalNode (coordLevelOutputsAt Phi pi n stN k).1 rho_fn
          ((coordLevelOutputsAt Phi pi n stN k).2.2.getD r 0) = true ->
        evalNode (coordLevelOutputsAt Phi pi m stM k).1 tau
          (if p_prev then (coordLevelOutputsAt Phi pi m stM k).2.2.getD r 0
           else (coordLevelOutputsAt Phi pi m stM k).2.1.getD r 0) = true := by
    intro k; induction k with
    | zero => intro _ r hr; cases hr
    | succ k ih =>
      intro hk; have hk' : k < pi.length := by omega
      have hih := ih (Nat.le_of_lt hk')
      have hwM := hawfM k (Nat.le_of_lt hk'); have hwN := hawfN k (Nat.le_of_lt hk')
      dsimp only at hwM hwN
      let accM := coordLevelOutputsAt Phi pi m stM k; let accN := coordLevelOutputsAt Phi pi n stN k
      cases hpi : pi[k]? with
      | none =>
        have hs : (pi[k]?).isSome := by simp [hk']
        rw [hpi] at hs; cases hs
      | some line =>
        match hinvM.2.2.2.2.2 k hk', hinvN.2.2.2.2.2 k hk' with
        | Exists.intro rowM (And.intro hrowM (And.intro _ hrowM_s)),
          Exists.intro rowN (And.intro hrowN (And.intro _ hrowN_s)) =>
          have hzM : (pi.zip stM.hTable).length = pi.length := by rw [List.length_zip, hinvM.2.2.1, Nat.min_self]
          have hzN : (pi.zip stN.hTable).length = pi.length := by rw [List.length_zip, hinvN.2.2.1, Nat.min_self]
          have htM : (pi.zip stM.hTable).take (k + 1) = (pi.zip stM.hTable).take k ++ [(line, rowM)] := by
            have h1 := List.take_succ_eq_append_getElem (by rw [hzM]; exact hk')
            rw [List.getElem?_eq_some_iff] at hpi hrowM
            cases hpi with | intro _ h1p => cases hrowM with | intro _ h2r =>
            rw [List.getElem_zip, h1p, h2r] at h1; exact h1
          have htN : (pi.zip stN.hTable).take (k + 1) = (pi.zip stN.hTable).take k ++ [(line, rowN)] := by
            have h1 := List.take_succ_eq_append_getElem (by rw [hzN]; exact hk')
            rw [List.getElem?_eq_some_iff] at hpi hrowN
            cases hpi with | intro _ h1p => cases hrowN with | intro _ h2r =>
            rw [List.getElem_zip, h1p, h2r] at h1; exact h1
          have hseM : coordLevelOutputsAt Phi pi m stM (k + 1) = coordLineStep Phi m rowM accM line := by
            dsimp only [coordLevelOutputsAt, accM]; rw [htM, List.foldl_append]; rfl
          have hseN : coordLevelOutputsAt Phi pi n stN (k + 1) = coordLineStep Phi n rowN accN line := by
            dsimp only [coordLevelOutputsAt, accN]; rw [htN, List.foldl_append]; rfl
          rw [hseM, hseN]
          intro r hr hiN hjN
          by_cases hrk : r < k
          . have gdM := coordLineStep_getD_lt Phi m rowM accM line
              (by rw [hwM.2.2.1]; exact hrk) (by rw [hwM.2.2.2.1]; exact hrk)
            have gdN := coordLineStep_getD_lt Phi n rowN accN line
              (by rw [hwN.2.2.1]; exact hrk) (by rw [hwN.2.2.2.1]; exact hrk)
            rw [gdN.1] at hiN; rw [gdN.2] at hjN
            match coordLineStep_nodes_ext Phi m rowM accM line, coordLineStep_nodes_ext Phi n rowN accN line with
            | Exists.intro eM heM, Exists.intro eN heN =>
              rw [heN, evalNode_append hwN.2.1 rho_fn (hwN.2.2.2.2.2 r hrk).1.lt] at hiN
              rw [heN, evalNode_append hwN.2.1 rho_fn (hwN.2.2.2.2.2 r hrk).2.lt] at hjN
              have hm_gt : (if p_prev then (coordLineStep Phi m rowM accM line).2.2.getD r 0
                  else (coordLineStep Phi m rowM accM line).2.1.getD r 0) =
                  (if p_prev then accM.2.2.getD r 0 else accM.2.1.getD r 0) := by
                cases p_prev <;> first | exact gdM.1 | exact gdM.2
              have hm_lt : (if p_prev then accM.2.2.getD r 0 else accM.2.1.getD r 0) < accM.1.length := by
                cases p_prev <;> first | exact (hwM.2.2.2.2.2 r hrk).1.lt | exact (hwM.2.2.2.2.2 r hrk).2.lt
              rw [hm_gt, heM, evalNode_append hwM.2.1 tau hm_lt]
              exact hih r hrk hiN hjN
          . have hreq : r = k := by omega
            subst hreq
            have hhiM : rowM.getD m 0 < accM.1.length := by
              match hwM.2.2.2.2.1 with | Exists.intro e he => rw [he]; exact (hrowM_s m (Nat.le_refl _)).1.append.lt
            have hhiN : rowN.getD n 0 < accN.1.length := by
              match hwN.2.2.2.2.1 with | Exists.intro e he => rw [he]; exact (hrowN_s n (Nat.le_refl _)).1.append.lt
            have hhkM : forall piv c li ri, line = .res piv c li ri -> Phi.univBeforeCount piv.var <= m ->
                rowM.getD (Phi.univBeforeCount piv.var) 0 < accM.1.length := fun _ _ _ _ _ hk0 => by
              match hwM.2.2.2.2.1 with | Exists.intro e he => rw [he]; exact (hrowM_s _ hk0).1.append.lt
            have hhkN : forall piv c li ri, line = .res piv c li ri -> Phi.univBeforeCount piv.var <= n ->
                rowN.getD (Phi.univBeforeCount piv.var) 0 < accN.1.length := fun _ _ _ _ _ hk0 => by
              match hwN.2.2.2.2.1 with | Exists.intro e he => rw [he]; exact (hrowN_s _ hk0).1.append.lt
            have hprM : forall piv c li ri, line = .res piv c li ri ->
                accM.2.1.getD li 0 < accM.1.length /\ accM.2.1.getD ri 0 < accM.1.length /\
                accM.2.2.getD li 0 < accM.1.length /\ accM.2.2.getD ri 0 < accM.1.length := fun piv c li ri heq => by
              rw [heq] at hpi
              match hv.2 r hk' (.res piv c li ri) hpi with
              | And.intro hli (And.intro hri _) =>
                exact And.intro (hwM.2.2.2.2.2 li hli).1.lt (And.intro (hwM.2.2.2.2.2 ri hri).1.lt
                  (And.intro (hwM.2.2.2.2.2 li hli).2.lt (hwM.2.2.2.2.2 ri hri).2.lt))
            have hprN : forall piv c li ri, line = .res piv c li ri ->
                accN.2.1.getD li 0 < accN.1.length /\ accN.2.1.getD ri 0 < accN.1.length /\
                accN.2.2.getD li 0 < accN.1.length /\ accN.2.2.getD ri 0 < accN.1.length := fun piv c li ri heq => by
              rw [heq] at hpi
              match hv.2 r hk' (.res piv c li ri) hpi with
              | And.intro hli (And.intro hri _) =>
                exact And.intro (hwN.2.2.2.2.2 li hli).1.lt (And.intro (hwN.2.2.2.2.2 ri hri).1.lt
                  (And.intro (hwN.2.2.2.2.2 li hli).2.lt (hwN.2.2.2.2.2 ri hri).2.lt))
            have hevM := coordLineStep_eval tau hwM.1 hwM.2.1 hwM.2.2.1 hwM.2.2.2.1 hhiM hhkM hprM
            have hevN := coordLineStep_eval rho_fn hwN.1 hwN.2.1 hwN.2.2.1 hwN.2.2.2.1 hhiN hhkN hprN
            have h_rel : evalNode accN.1 rho_fn (rowN.getD n 0) =
                (evalNode accM.1 tau (rowM.getD m 0) && ((lineAnn line).getD m false == p_prev)) := by
              rw [coordStateAt_hTable_eval hvalid hv hm1 tau rho htau hk' (Nat.le_refl n) hrowN hpi hwN.2.2.2.2.1,
                coordStateAt_hTable_eval_tau hv (by omega) tau hk' (Nat.le_refl m) hrowM hpi hwM.2.2.2.2.1]
              dsimp only [n, annMatchPrefix]; rw [hp_eq]
            cases line with
            | ax _ mu _ =>
              dsimp only [lineAnn] at h_rel; dsimp only at hevM hevN
              rw [hevN.1] at hiN; rw [hevN.2] at hjN
              have hc_ax : evalNode accN.1 rho_fn (rowN.getD n 0) = true -> False := by
                intro ht; rw [ht] at hiN hjN
                cases hmu_n : mu.getD n false
                . rw [hmu_n] at hiN
                  simp only [Bool.not_false, eq_self, ite_true, Bool.not_true] at hiN
                  cases hiN
                . rw [hmu_n] at hjN
                  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hjN
              cases hm_p : p_prev
              . simp only [Bool.false_eq_true, ite_false]; rw [hevM.1]
                cases hmu_m : mu.getD m false
                . simp only [Bool.not_false, eq_self, ite_true]
                  cases heM : evalNode accM.1 tau (rowM.getD m 0)
                  . rfl
                  . exfalso; apply hc_ax; rw [h_rel, heM, hm_p, hmu_m]; rfl
                . simp only [Bool.not_true, Bool.false_eq_true, ite_false]
              . simp only [ite_true]; rw [hevM.2]
                cases hmu_m : mu.getD m false
                . simp only [Bool.not_false, eq_self, ite_true]
                . simp only [Bool.not_true, Bool.false_eq_true, ite_false]
                  cases heM : evalNode accM.1 tau (rowM.getD m 0)
                  . rfl
                  . exfalso; apply hc_ax; rw [h_rel, heM, hm_p, hmu_m]; rfl
            | res piv c li ri =>
              match hv.2 r hk' (.res piv c li ri) hpi with
              | And.intro hli (And.intro hri (And.intro hex _)) =>
                have h_k : forall hk0 : Phi.univBeforeCount piv.var <= m,
                    evalNode accN.1 rho_fn (rowN.getD (Phi.univBeforeCount piv.var) 0) =
                      evalNode accM.1 tau (rowM.getD (Phi.univBeforeCount piv.var) 0) := fun hk0 => by
                  rw [coordStateAt_hTable_eval hvalid hv hm1 tau rho htau hk'
                      (Nat.le_trans hk0 (Nat.le_succ _)) hrowN hpi hwN.2.2.2.2.1,
                    coordStateAt_hTable_eval_tau hv (by omega) tau hk' hk0 hrowM hpi hwM.2.2.2.2.1]
                dsimp only at hevM hevN; dsimp only [lineAnn] at h_rel
                by_cases hkm : Phi.univBeforeCount piv.var <= m
                . have hkn : Phi.univBeforeCount piv.var <= n := Nat.le_trans hkm (Nat.le_succ _)
                  have h_tau : rho_fn piv.var = tau piv.var :=
                    tau_agree_of_unitClauses hvalid hm1 _ tau rho htau (And.intro hex (Nat.lt_succ_of_le hkm))
                  simp only [hkm, hkn, ite_true] at hevM hevN
                  rw [hevN.1] at hiN; rw [hevN.2] at hjN
                  rw [h_k hkm, h_tau] at hiN hjN
                  cases hv_k : evalNode accM.1 tau (rowM.getD (Phi.univBeforeCount piv.var) 0)
                  . have hv_k' := hv_k; dsimp only [accM, stM] at hv_k'
                    simp only [hv_k, Bool.false_eq_true, ite_false] at hiN hjN
                    simp only [hv_k', Bool.false_eq_true, ite_false] at hevM
                    simp only [Bool.and_eq_true] at hiN hjN
                    have hhl := ih (Nat.le_of_lt hk') li hli hiN.1 hjN.1
                    have hhr := ih (Nat.le_of_lt hk') ri hri hiN.2 hjN.2
                    cases hp : p_prev
                    . rw [hp] at hhl hhr
                      simp only [Bool.false_eq_true, ite_false] at hhl hhr
                      simp only [Bool.false_eq_true, ite_false]
                      rw [hevM.1, Bool.and_eq_true]; exact And.intro hhl hhr
                    . rw [hp] at hhl hhr
                      simp only [ite_true] at hhl hhr
                      simp only [ite_true]
                      rw [hevM.2, Bool.and_eq_true]; exact And.intro hhl hhr
                  . have hv_k' := hv_k; dsimp only [accM, stM] at hv_k'
                    simp only [hv_k, ite_true] at hiN hjN
                    simp only [hv_k', eq_self, ite_true] at hevM
                    cases hp : p_prev
                    . simp only [Bool.false_eq_true, ite_false]; rw [hevM.1]
                      cases htv : !(tau piv.var) <;>
                        (simp only [htv, Bool.false_eq_true, ite_false, ite_true] at hiN hjN
                         simp only [Bool.false_eq_true, ite_false, ite_true])
                      . have h := ih (Nat.le_of_lt hk') ri hri hiN hjN
                        rw [hp] at h; simp only [Bool.false_eq_true, ite_false] at h; exact h
                      . have h := ih (Nat.le_of_lt hk') li hli hiN hjN
                        rw [hp] at h; simp only [Bool.false_eq_true, ite_false] at h; exact h
                    . simp only [ite_true]; rw [hevM.2]
                      cases htv : !(tau piv.var) <;>
                        (simp only [htv, Bool.false_eq_true, ite_false, ite_true] at hiN hjN
                         simp only [Bool.false_eq_true, ite_false, ite_true])
                      . have h := ih (Nat.le_of_lt hk') ri hri hiN hjN
                        rw [hp] at h; simp only [ite_true] at h; exact h
                      . have h := ih (Nat.le_of_lt hk') li hli hiN hjN
                        rw [hp] at h; simp only [ite_true] at h; exact h
                . simp only [hkm, ite_false] at hevM
                  by_cases hkn : Phi.univBeforeCount piv.var <= n
                  . have hkeq : Phi.univBeforeCount piv.var = n := by omega
                    simp only [hkn, ite_true] at hevN
                    rw [hevN.1, hkeq, h_rel] at hiN; rw [hevN.2, hkeq, h_rel] at hjN
                    have hc_l := ih (Nat.le_of_lt hk') li hli; have hc_r := ih (Nat.le_of_lt hk') ri hri
                    cases hg : (evalNode accM.1 tau (rowM.getD m 0) && (piv.ann.getD m false == p_prev))
                    . simp only [hg, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hiN hjN
                      have hl := hc_l hiN.1 hjN.1; have hr := hc_r hiN.2 hjN.2
                      cases hm_p : p_prev <;> cases hann : piv.ann.getD m false <;>
                        (simp only [hann, Bool.not_false, Bool.not_true,
                           Bool.false_eq_true, ite_false, ite_true] at hevM
                         simp only [Bool.false_eq_true, ite_false, ite_true])
                      . rw [hm_p, hann, beq_self_eq_true, Bool.and_true] at hg
                        rw [hm_p] at hl hr; simp only [Bool.false_eq_true, ite_false] at hl hr
                        rw [hevM.1, hg]; simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true]
                        exact And.intro hl hr
                      . rw [hm_p] at hl hr; simp only [Bool.false_eq_true, ite_false] at hl hr
                        rw [hevM.1, Bool.and_eq_true]; exact And.intro hl hr
                      . rw [hm_p] at hl hr; simp only [ite_true] at hl hr
                        rw [hevM.2, Bool.and_eq_true]; exact And.intro hl hr
                      . rw [hm_p, hann, beq_self_eq_true, Bool.and_true] at hg
                        rw [hm_p] at hl hr; simp only [ite_true] at hl hr
                        rw [hevM.2, hg]; simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true]
                        exact And.intro hl hr
                    . rw [Bool.and_eq_true, beq_iff_eq] at hg
                      simp only [hg.1, hg.2, beq_self_eq_true, Bool.and_self, ite_true] at hiN hjN
                      have hm_out : evalNode (coordLineStep Phi m rowM accM (.res piv c li ri)).1 tau
                          (if p_prev then (coordLineStep Phi m rowM accM (.res piv c li ri)).2.2.getD r 0
                           else (coordLineStep Phi m rowM accM (.res piv c li ri)).2.1.getD r 0) =
                          (evalNode accM.1 tau (if p_prev then accM.2.2.getD li 0 else accM.2.1.getD li 0) ||
                           evalNode accM.1 tau (if p_prev then accM.2.2.getD ri 0 else accM.2.1.getD ri 0)) := by
                        cases hp : p_prev
                        . have hgp : piv.ann.getD m false = false := by rw [hg.2, hp]
                          simp only [hgp, Bool.not_false, eq_self, ite_true] at hevM
                          simp only [Bool.false_eq_true, ite_false]
                          rw [hevM.1, hg.1]; simp only [eq_self, ite_true]; rfl
                        . have hgp : piv.ann.getD m false = true := by rw [hg.2, hp]
                          simp only [hgp, Bool.not_true, Bool.false_eq_true, ite_false] at hevM
                          simp only [ite_true]
                          rw [hevM.2, hg.1]; simp only [eq_self, ite_true]; rfl
                      rw [hm_out, Bool.or_eq_true]
                      cases hrv : !(rho_fn piv.var) <;>
                        simp only [hrv, Bool.false_eq_true, ite_false, ite_true] at hiN hjN
                      . exact Or.inr (hc_r hiN hjN)
                      . exact Or.inl (hc_l hiN hjN)
                  . simp only [hkn, ite_false] at hevN
                    have hc_l := ih (Nat.le_of_lt hk') li hli; have hc_r := ih (Nat.le_of_lt hk') ri hri
                    cases hg : (evalNode accM.1 tau (rowM.getD m 0) && (piv.ann.getD m false == p_prev))
                    . rw [h_rel, hg] at hevN
                      simp only [Bool.false_eq_true, ite_false] at hevN
                      cases hpan : !(piv.ann.getD n false) <;>
                        simp only [hpan, Bool.false_eq_true, ite_false, ite_true] at hevN
                      all_goals (
                        rw [hevN.1] at hiN; rw [hevN.2] at hjN
                        simp only [Bool.and_eq_true] at hiN hjN
                        have hl := hc_l hiN.1 hjN.1; have hr := hc_r hiN.2 hjN.2
                        have hm_and : evalNode (coordLineStep Phi m rowM accM (.res piv c li ri)).1 tau
                            (if p_prev then (coordLineStep Phi m rowM accM (.res piv c li ri)).2.2.getD r 0
                             else (coordLineStep Phi m rowM accM (.res piv c li ri)).2.1.getD r 0) =
                            (evalNode accM.1 tau (if p_prev then accM.2.2.getD li 0 else accM.2.1.getD li 0) &&
                             evalNode accM.1 tau (if p_prev then accM.2.2.getD ri 0 else accM.2.1.getD ri 0)) := by
                          cases hm_p : p_prev <;> cases hann : piv.ann.getD m false <;>
                            (simp only [hann, Bool.not_false, Bool.not_true,
                               Bool.false_eq_true, ite_false, ite_true] at hevM
                             simp only [Bool.false_eq_true, ite_false, ite_true])
                          . rw [hm_p, hann, beq_self_eq_true, Bool.and_true] at hg
                            rw [hevM.1, hg]; simp only [Bool.false_eq_true, ite_false]; rfl
                          . rw [hevM.1]
                          . rw [hevM.2]
                          . rw [hm_p, hann, beq_self_eq_true, Bool.and_true] at hg
                            rw [hevM.2, hg]; simp only [Bool.false_eq_true, ite_false]; rfl
                        rw [hm_and, Bool.and_eq_true]; exact And.intro hl hr)
                    . rw [Bool.and_eq_true, beq_iff_eq] at hg
                      have hm_out : evalNode (coordLineStep Phi m rowM accM (.res piv c li ri)).1 tau
                          (if p_prev then (coordLineStep Phi m rowM accM (.res piv c li ri)).2.2.getD r 0
                           else (coordLineStep Phi m rowM accM (.res piv c li ri)).2.1.getD r 0) =
                          (evalNode accM.1 tau (if p_prev then accM.2.2.getD li 0 else accM.2.1.getD li 0) ||
                           evalNode accM.1 tau (if p_prev then accM.2.2.getD ri 0 else accM.2.1.getD ri 0)) := by
                        cases hp : p_prev
                        . have hgp : piv.ann.getD m false = false := by rw [hg.2, hp]
                          simp only [hgp, Bool.not_false, eq_self, ite_true] at hevM
                          simp only [Bool.false_eq_true, ite_false]
                          rw [hevM.1, hg.1]; simp only [eq_self, ite_true]; rfl
                        . have hgp : piv.ann.getD m false = true := by rw [hg.2, hp]
                          simp only [hgp, Bool.not_true, Bool.false_eq_true, ite_false] at hevM
                          simp only [ite_true]
                          rw [hevM.2, hg.1]; simp only [eq_self, ite_true]; rfl
                      rw [hm_out, Bool.or_eq_true]
                      rw [h_rel] at hevN
                      simp only [hg.1, hg.2, beq_self_eq_true, Bool.and_self, ite_true] at hevN
                      cases hpan : !(piv.ann.getD n false) <;>
                        simp only [hpan, Bool.false_eq_true, ite_false, ite_true] at hevN
                      . rw [hevN.1] at hiN; rw [hevN.2] at hjN
                        simp only [Bool.and_eq_true] at hiN; simp only [Bool.or_eq_true] at hjN
                        cases hjN with
                        | inl h => exact Or.inl (hc_l hiN.1 h)
                        | inr h => exact Or.inr (hc_r hiN.2 h)
                      . rw [hevN.1] at hiN; rw [hevN.2] at hjN
                        simp only [Bool.and_eq_true] at hjN; simp only [Bool.or_eq_true] at hiN
                        cases hiN with
                        | inl h => exact Or.inl (hc_l h hjN.1)
                        | inr h => exact Or.inr (hc_r h hjN.2)
  have hpi := hfold pi.length (Nat.le_refl _)
  have hzM : (pi.zip stM.hTable).length = pi.length := by rw [List.length_zip, hinvM.2.2.1, Nat.min_self]
  have hzN : (pi.zip stN.hTable).length = pi.length := by rw [List.length_zip, hinvN.2.2.1, Nat.min_self]
  have htkM : (pi.zip stM.hTable).take pi.length = pi.zip stM.hTable :=
    List.take_of_length_le (by rw [hzM]; exact Nat.le_refl _)
  have htkN : (pi.zip stN.hTable).take pi.length = pi.zip stN.hTable :=
    List.take_of_length_le (by rw [hzN]; exact Nat.le_refl _)
  dsimp only [coordLevelOutputsAt] at hpi
  rwa [htkM, htkN] at hpi

private theorem coordInterp_excl {Phi : QBF} (hvalid : IsValidQBF Phi) {pi : ExpResProof}
    (hv : pi.Valid Phi) (tau : Nat -> Bool) :
    forall i : Nat, i < Phi.univCount ->
      forall rho : Nat -> Bool,
        CNF.eval rho (tauUnitClauses Phi i (evalStratPrefix (coordInterp Phi pi) tau i) tau).toBussCNF = true ->
        evalNode (coordLevelOutputs Phi pi i (coordStateAt Phi pi i)).1
          (fun v => rho (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau i) v))
          ((coordLevelOutputs Phi pi i (coordStateAt Phi pi i)).2.1.getLastD 0) = true ->
        evalNode (coordLevelOutputs Phi pi i (coordStateAt Phi pi i)).1
          (fun v => rho (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau i) v))
          ((coordLevelOutputs Phi pi i (coordStateAt Phi pi i)).2.2.getLastD 0) = false := by
  have hpos : 0 < pi.length := by cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => simp
  intro i
  induction i with
  | zero =>
    intro _ rho _ h1
    have hinv0 := coordStateAt_inv hv 0; have ho0 := coordLevelOutputs_wf_scope hv hinv0
    let res0 := coordLevelOutputs Phi pi 0 (coordStateAt Phi pi 0)
    have he1 : res0.2.1.getLastD 0 = res0.2.1.getD (pi.length - 1) 0 := by
      have h := getLastD_eq_getD res0.2.1 (by rw [ho0.2.2.1]; exact hpos); rwa [ho0.2.2.1] at h
    have he2 : res0.2.2.getLastD 0 = res0.2.2.getD (pi.length - 1) 0 := by
      have h := getLastD_eq_getD res0.2.2 (by rw [ho0.2.2.2.1]; exact hpos); rwa [ho0.2.2.2.1] at h
    change evalNode res0.1 (fun v => rho (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau 0) v))
        (res0.2.1.getLastD 0) = true at h1
    change evalNode res0.1 (fun v => rho (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau 0) v))
        (res0.2.2.getLastD 0) = false
    rw [he2]; rw [he1] at h1
    rw [coordInterp_level0_excl hv _ (pi.length - 1) (Nat.sub_lt hpos (by omega)), h1]; rfl
  | succ m ih =>
    intro hm1 rho htau h1
    have hm : m < Phi.univCount := Nat.lt_trans (Nat.lt_succ_self m) hm1
    have hinvM := coordStateAt_inv hv m; have hinvN := coordStateAt_inv hv (m + 1)
    have hoM := coordLevelOutputs_wf_scope hv hinvM; have hoN := coordLevelOutputs_wf_scope hv hinvN
    let resM := coordLevelOutputs Phi pi m (coordStateAt Phi pi m)
    let resN := coordLevelOutputs Phi pi (m + 1) (coordStateAt Phi pi (m + 1))
    have heN1 : resN.2.1.getLastD 0 = resN.2.1.getD (pi.length - 1) 0 := by
      have h := getLastD_eq_getD resN.2.1 (by rw [hoN.2.2.1]; exact hpos); rwa [hoN.2.2.1] at h
    have heN2 : resN.2.2.getLastD 0 = resN.2.2.getD (pi.length - 1) 0 := by
      have h := getLastD_eq_getD resN.2.2 (by rw [hoN.2.2.2.1]; exact hpos); rwa [hoN.2.2.2.1] at h
    have heM1 : resM.2.1.getLastD 0 = resM.2.1.getD (pi.length - 1) 0 := by
      have h := getLastD_eq_getD resM.2.1 (by rw [hoM.2.2.1]; exact hpos); rwa [hoM.2.2.1] at h
    have heM2 : resM.2.2.getLastD 0 = resM.2.2.getD (pi.length - 1) 0 := by
      have h := getLastD_eq_getD resM.2.2 (by rw [hoM.2.2.2.1]; exact hpos); rwa [hoM.2.2.2.1] at h
    change evalNode resN.1 (fun v => rho (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau (m + 1)) v))
        (resN.2.1.getLastD 0) = true at h1
    change evalNode resN.1 (fun v => rho (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau (m + 1)) v))
        (resN.2.2.getLastD 0) = false
    cases h2 : evalNode resN.1
        (fun v => rho (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau (m + 1)) v))
        (resN.2.2.getLastD 0)
    . rfl
    . exfalso
      rw [heN1] at h1; rw [heN2] at h2
      have hmono := coordInterp_step_mono hvalid hv hm1 tau rho htau (pi.length - 1) (Nat.sub_lt hpos (by omega)) h1 h2
      let p_prev := evalNode (coordInterp Phi pi).nodes tau ((coordInterp Phi pi).outputs.getD m 0)
      have hp_val : p_prev = evalNode resM.1 tau (resM.2.1.getLastD 0) := by
        have hpref := coordStateAt_prefix Phi pi Phi.univCount (m + 1) (Nat.le_of_lt hm1)
        have hs1 : coordStateAt Phi pi (m + 1) = coordLevelStep Phi pi (coordStateAt Phi pi m) m := by
          dsimp only [coordStateAt]; rw [List.range_succ, List.foldl_append]; rfl
        have hextM : Exists fun e => (coordStateAt Phi pi (m + 1)).nodes = resM.1 ++ e := by
          rw [hs1]; dsimp only [coordLevelStep]
          match foldl_nodes_append (B := List (List Nat)) (coordHStep m (resM.2.1.getLastD 0) resM.1.length)
              (fun _ _ => Exists.intro _ rfl) (pi.zip (coordStateAt Phi pi m).hTable)
              (resM.1 ++ [.neg (resM.2.1.getLastD 0)], []) with
          | Exists.intro e he => exact Exists.intro ([.neg (resM.2.1.getLastD 0)] ++ e) (by rw [he, List.append_assoc])
        have hemp : (pi.isEmpty || Phi.univCount == 0) = false := by
          have ha : pi.isEmpty = false := by cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => rfl
          have hb : (Phi.univCount == 0) = false := by
            cases hu : Phi.univCount with | zero => rw [hu] at hm1; cases hm1 | succ _ => rfl
          simp [ha, hb]
        have hout_m : (coordInterp Phi pi).outputs.getD m 0 = resM.2.1.getLastD 0 := by
          dsimp only [coordInterp]; rw [hemp]; simp only [Bool.false_eq_true, ite_false]
          change (coordStateAt Phi pi Phi.univCount).prevOuts.getD m 0 = _
          match hpref.2 with
          | Exists.intro eo heo =>
            rw [heo, hs1]; dsimp only [coordLevelStep]
            dsimp only [List.getD]
            rw [List.append_assoc, List.getElem?_append_right (by rw [hinvM.2.2.2.1]; exact Nat.le_refl _),
              hinvM.2.2.2.1, Nat.sub_self]
            rfl
        dsimp only [p_prev]; rw [hout_m]
        dsimp only [coordInterp]; rw [hemp]; simp only [Bool.false_eq_true, ite_false]
        change evalNode (coordStateAt Phi pi Phi.univCount).nodes tau _ = _
        match hpref.1, hextM with
        | Exists.intro e1 he1, Exists.intro e2 he2 =>
          have hgvM : GateVarsIn resM.1 (existBefore Phi (m + 1)) (resM.2.1.getLastD 0) := by
            rw [heM1]; exact (hoM.2.2.2.2.2 (pi.length - 1) (Nat.sub_lt hpos (by omega))).1
          rw [he1, he2, List.append_assoc, evalNode_append hoM.2.1 tau hgvM.lt]
      cases hp : evalNode (coordInterp Phi pi).nodes tau ((coordInterp Phi pi).outputs.getD m 0)
      . dsimp only [p_prev] at hp_val
        rw [hp] at hmono hp_val
        simp only [Bool.false_eq_true, ite_false] at hmono
        rw [heM1] at hp_val; rw [hmono] at hp_val; cases hp_val
      . dsimp only [p_prev] at hp_val
        rw [hp] at hmono hp_val
        simp only [ite_true] at hmono
        rw [<- heM2] at hmono
        let rho0 : Nat -> Bool := fun v => tau (decodeAnnVar v).var
        have htau0 : CNF.eval rho0
            (tauUnitClauses Phi m (evalStratPrefix (coordInterp Phi pi) tau m) tau).toBussCNF = true :=
          tauUnitClauses_eval_true Phi m _ tau rho0
            (fun e _ => by dsimp only [rho0, annVarMap]; rw [decodeAnnVar_toNat])
        have hfn0 : (fun v : Nat => rho0 (annVarMap Phi (evalStratPrefix (coordInterp Phi pi) tau m) v)) = tau := by
          funext v; dsimp only [rho0, annVarMap]; rw [decodeAnnVar_toNat]
        have hih_m := ih hm rho0 htau0
        rw [hfn0, hp_val.symm] at hih_m
        have hfalse := hih_m rfl
        rw [hmono] at hfalse; cases hfalse

/-- **Proposition 13:** For every valid `Phi` and `Exp+Res` refutation `pi` of `Phi`,
`coordInterp Phi pi` is an `n`-interpolant (`IsNInterpolant Phi (coordInterp Phi pi)`). -/
theorem prop13_coordInterp_is_nInterpolant {Phi : QBF} (hvalid : IsValidQBF Phi)
    {pi : ExpResProof} (href : pi.Refutes Phi) :
    IsNInterpolant Phi (coordInterp Phi pi) := by
  have hv := href.1
  have hpos : 0 < pi.length := by cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => simp
  have hne : (pi != []) = true := by cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => rfl
  refine And.intro (coordInterp_wf hv) (And.intro (coordInterp_outputs_length Phi hne)
    (And.intro (fun i hi => coordInterp_scope hvalid hv hi) ?_))
  intro tau i hi
  let S := coordInterp Phi pi; let sigma := evalStratPrefix S tau i
  have hgv_i := coordInterp_scope hvalid hv hi
  have hgv_s : GateVarsIn (mapGateVars (annVarMap Phi sigma) S.nodes)
      (scopeAnnVars Phi i sigma) (S.outputs.getD i 0) := by
    refine GateVarsIn.mono (fun w hw => ?_) (gateVarsIn_mapGateVars (annVarMap Phi sigma) hgv_i)
    match hw with
    | Exists.intro v (And.intro (And.intro hv1 hv2) hwe) =>
      exact Exists.intro v (And.intro hv1 (And.intro
        ((mem_depVars_exist_iff_univBeforeCount_le hvalid.1 hv1 hi).mp hv2) hwe.symm))
  have hemp : (pi.isEmpty || Phi.univCount == 0) = false := by
    have ha : pi.isEmpty = false := by cases pi with | nil => simp [ExpResProof.Valid] at hv | cons _ _ => rfl
    have hb : (Phi.univCount == 0) = false := by
      cases hu : Phi.univCount with | zero => rw [hu] at hi; cases hi | succ _ => rfl
    simp [ha, hb]
  let st := coordStateAt Phi pi i; let res := coordLevelOutputs Phi pi i st
  have hinv := coordStateAt_inv hv i; have ho := coordLevelOutputs_wf_scope hv hinv
  have hpref := coordStateAt_prefix Phi pi Phi.univCount (i + 1) hi
  have hs1 : coordStateAt Phi pi (i + 1) = coordLevelStep Phi pi st i := by
    dsimp only [coordStateAt]; rw [List.range_succ, List.foldl_append]; rfl
  have hextR : Exists fun e => (coordStateAt Phi pi (i + 1)).nodes = res.1 ++ e := by
    rw [hs1]; dsimp only [coordLevelStep]
    match foldl_nodes_append (B := List (List Nat)) (coordHStep i (res.2.1.getLastD 0) res.1.length)
        (fun _ _ => Exists.intro _ rfl) (pi.zip st.hTable) (res.1 ++ [.neg (res.2.1.getLastD 0)], []) with
    | Exists.intro e he => exact Exists.intro ([.neg (res.2.1.getLastD 0)] ++ e) (by rw [he, List.append_assoc])
  have hout_eq : S.outputs.getD i 0 = res.2.1.getLastD 0 := by
    dsimp only [S, coordInterp]; rw [hemp]; simp only [Bool.false_eq_true, ite_false]
    change (coordStateAt Phi pi Phi.univCount).prevOuts.getD i 0 = _
    match hpref.2 with
    | Exists.intro eo heo =>
      rw [heo, hs1]; dsimp only [coordLevelStep, List.getD]
      rw [List.append_assoc, List.getElem?_append_right (by rw [hinv.2.2.2.1]; exact Nat.le_refl _),
        hinv.2.2.2.1, Nat.sub_self]; rfl
  have hlast_e : Exists fun last : ExpResLine => pi[pi.length - 1]? = some last /\ last.clause = [] := by
    match href.2 with
    | Exists.intro last (And.intro hlast hc) =>
      rw [List.getLast?_eq_getElem?] at hlast; exact Exists.intro last (And.intro hlast hc)
  have heval_i : forall rho, evalNode (mapGateVars (annVarMap Phi sigma) S.nodes) rho (S.outputs.getD i 0) =
      evalNode res.1 (fun v => rho (annVarMap Phi sigma v)) (res.2.1.getLastD 0) := fun rho => by
    have hlt : S.outputs.getD i 0 < S.nodes.length := hgv_i.lt
    rw [evalNode_mapGateVars (annVarMap Phi sigma) (coordInterp_wf hv).1 rho hlt, hout_eq]
    dsimp only [S, coordInterp]; rw [hemp]; simp only [Bool.false_eq_true, ite_false]
    change evalNode (coordStateAt Phi pi Phi.univCount).nodes _ _ = _
    have hgv_r : GateVarsIn res.1 (existBefore Phi (i + 1)) (res.2.1.getLastD 0) := by
      have h1 := getLastD_eq_getD res.2.1 (by rw [ho.2.2.1]; exact hpos); rw [ho.2.2.1] at h1; rw [h1]
      exact (ho.2.2.2.2.2 (pi.length - 1) (Nat.sub_lt hpos (by omega))).1
    match hpref.1, hextR with
    | Exists.intro e1 he1, Exists.intro e2 he2 => rw [he1, he2, List.append_assoc, evalNode_append ho.2.1 _ hgv_r.lt]
  refine And.intro hgv_s (And.intro ?_ ?_)
  . intro rho hsig
    dsimp only [sigmaTauCNF, CNF.eval, AnnCNF.toBussCNF] at hsig
    rw [List.map_append, List.all_append, Bool.and_eq_true] at hsig
    match hlast_e with
    | Exists.intro last (And.intro hl hcl) =>
      have hps := coordLevelOutputs_pointSem hvalid hv hi tau rho false hsig.2
        (pi.length - 1) (Nat.sub_lt hpos (by omega)) last hl
      have he1 : res.2.1.getLastD 0 = res.2.1.getD (pi.length - 1) 0 := by
        have h := getLastD_eq_getD res.2.1 (by rw [ho.2.2.1]; exact hpos); rwa [ho.2.2.1] at h
      simp only [Bool.false_eq_true, ite_false] at hps
      rw [heval_i, he1]
      cases (hps.1 hsig.1) with
      | inl hc => rw [hcl] at hc; cases hc
      | inr ht => exact ht
  . intro rho hsig
    dsimp only [sigmaTauCNF, CNF.eval, AnnCNF.toBussCNF] at hsig
    rw [List.map_append, List.all_append, Bool.and_eq_true] at hsig
    match hlast_e with
    | Exists.intro last (And.intro hl hcl) =>
      have hps := coordLevelOutputs_pointSem hvalid hv hi tau rho true hsig.2
        (pi.length - 1) (Nat.sub_lt hpos (by omega)) last hl
      have he2 : res.2.2.getLastD 0 = res.2.2.getD (pi.length - 1) 0 := by
        have h := getLastD_eq_getD res.2.2 (by rw [ho.2.2.2.1]; exact hpos); rwa [ho.2.2.2.1] at h
      simp only [ite_true] at hps
      have hjt : evalNode res.1 (fun v => rho (annVarMap Phi sigma v)) (res.2.2.getLastD 0) = true := by
        rw [he2]; cases (hps.1 hsig.1) with | inl hc => rw [hcl] at hc; cases hc | inr ht => exact ht
      cases hcur : evalNode (mapGateVars (annVarMap Phi sigma) S.nodes) rho (S.outputs.getD i 0)
      . rfl
      . exfalso
        rw [heval_i] at hcur
        have hf := coordInterp_excl hvalid hv tau i hi rho hsig.2 hcur
        rw [hf] at hjt; cases hjt

/-- Coordinated strategy extraction (`Sections 4.2-4.3`): every `Exp+Res` refutation `pi` of a valid
QBF `Phi` yields an explicit `WinningStrategy` `coordInterp Phi pi` of gate size at most
`12 * pi.length * Phi.univCount`. -/
theorem coordInterp_is_winningStrategy {Phi : QBF} (hvalid : IsValidQBF Phi)
    {pi : ExpResProof} (href : pi.Refutes Phi) :
    WinningStrategy Phi (coordInterp Phi pi) :=
  prop9_nInterpolant_is_winningStrategy hvalid (expResProof_refutes_unsat href)
    (prop13_coordInterp_is_nInterpolant hvalid href)

end PNP.Slivovsky24

