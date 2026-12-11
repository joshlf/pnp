/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore
import PNP.MergeResolutionDAG

/-!
# Truncation & Ancestor Pruning of Restricted Merge Resolution DAGs (`[VLFK23, Lemma 5.6]`)

This module formalizes **`Lemma 5.6`** of Vinyals, Li, Fleming, Kolokolova, and Ganesh (*SAT 2023*,
`https://doi.org/10.4230/LIPIcs.SAT.2023.27`; preprint `arXiv:2304.09422v1`,
`https://doi.org/10.48550/arXiv.2304.09422`):

Given any `ExactGeneralRMADAG cnf` whose root depends on an `X`-axiom and satisfies `NoWReuse`,
and any `SubstWPres`-admissible restriction `ρ`, `lemma_5_6_pruneWOnly` finds the earliest
`X`-dependent node `C_t` whose restricted clause `D_t = s(C_t|_ρ)` is supported solely on `W'`
variables, and prunes to ancestors of `D_t` (`PruneWOnlyResult`) while preserving:

1. Validity against `cnf'` (`exactDAGNodesValid cnf' pNodes`);
2. Dependency on an `X'`-axiom (`last_depX`) and `W'`-support at the root (`last_isW`);
3. Ancestor reachability of every retained node (`all_ancestors`) and `outdegree ≤ 1` for every
   `W'`-supported derived node (`w_outdegree_le`);
4. Injective preimage tracking `origOf` (`orig_lt`, `orig_inj`, `orig_clause`, `orig_early_notW`,
   `orig_last_depX`, `orig_resolve`).
-/

set_option autoImplicit false

namespace PNP.MergeResolutionPrune

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.MergeResolutionCore
open PNP.MergeResolutionDAG

private def findFirstFrom (P : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, lo => if P lo then some lo else findFirstFrom P fuel (lo + 1)

private theorem findFirstFrom_spec (P : Nat → Bool) :
    ∀ fuel lo hi, lo ≤ hi → hi < lo + fuel → P hi = true →
      ∃ t, findFirstFrom P fuel lo = some t ∧ lo ≤ t ∧ t ≤ hi ∧ P t = true ∧
        ∀ j, lo ≤ j → j < t → P j = false
  | 0, _, _, _, hlt, _ => by omega
  | fuel + 1, lo, hi, hlo, hlt, hPhi => by
      dsimp only [findFirstFrom]
      cases hPlo : P lo with
      | true =>
          simp only [↓reduceIte]
          exact ⟨lo, rfl, Nat.le_refl _, hlo, hPlo, fun j hj1 hj2 => by omega⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : lo ≠ hi := fun heq => by rw [heq] at hPlo; rw [hPlo] at hPhi; cases hPhi
          obtain ⟨t, hf, ht1, ht2, hPt, hmin⟩ :=
            findFirstFrom_spec P fuel (lo + 1) hi (by omega) (by omega) hPhi
          refine ⟨t, hf, by omega, ht2, hPt, fun j hj1 hj2 => ?_⟩
          by_cases heq : j = lo
          · rw [heq]; exact hPlo
          · exact hmin j (by omega) hj2

/-- Output of `lemma_5_6_pruneWOnly`: a valid pruned resolution DAG `pNodes` derived from `cnf'`
whose final clause is `W'`-supported, depends on an `X'`-axiom, reaches every node, tracks
injective preimage indices `origOf` in `nodes`, and reuses no `W'`-supported derived node. -/
structure PruneWOnlyResult {n n' : Nat} (cnf' : CNF n') (nodes : List (ExactDAGNode n))
    (ρ : Fin n → Sum (Fin n') Bool) (isW : Fin n → Bool) (isW' : Fin n' → Bool) where
  pNodes : List (ExactDAGNode n')
  valid : exactDAGNodesValid cnf' pNodes
  nonempty : pNodes ≠ []
  resLe_bound : pNodes.countP exactDAGNodeIsResolve ≤ nodes.countP exactDAGNodeIsResolve
  lenLe_bound : pNodes.length ≤ nodes.length
  last_isW : isWClauseBool isW' (pNodes.getLast nonempty).clause = true
  last_depX : exactNodeDependsX isW' pNodes (pNodes.length - 1) = true
  all_ancestors : ∀ u < pNodes.length, ExactDAGAncestor pNodes u (pNodes.length - 1)
  w_outdegree_le : ∀ u, (hu : u < pNodes.length) →
    isWClauseBool isW' (pNodes[u]'hu).clause = true →
    (∃ iL iR v c, pNodes[u] = .resolveNode iL iR v c) →
    exactDAGOutdegree pNodes u ≤ 1
  origOf : Nat → Nat
  orig_lt : ∀ u' < pNodes.length, origOf u' < nodes.length
  orig_inj : ∀ u₁ u₂, u₁ < pNodes.length → u₂ < pNodes.length →
    origOf u₁ = origOf u₂ → u₁ = u₂
  orig_clause : ∀ u', (hu' : u' < pNodes.length) →
    ∃ c', clauseRestrictBool ρ (nodes[origOf u']'(orig_lt u' hu')).clause = some c' ∧
      ClauseSubset (pNodes[u']'hu').clause c'
  orig_early_notW : ∀ u', (hu' : u' < pNodes.length - 1) →
    exactNodeDependsX isW nodes (origOf u') = true →
    isWClauseBool isW' (pNodes[u']'(Nat.lt_of_lt_of_le hu' (Nat.sub_le _ _))).clause = false
  orig_last_depX : exactNodeDependsX isW nodes (origOf (pNodes.length - 1)) = true
  orig_resolve : ∀ u' iL' iR' piv' c', (hu' : u' < pNodes.length) →
    pNodes[u']'hu' = .resolveNode iL' iR' piv' c' →
    ∃ iL iR p cl p',
      nodes[origOf u']'(orig_lt u' hu') = .resolveNode iL iR p cl ∧ ρ p = .inl p' ∧
      (exactNodeDependsX isW nodes (origOf iL') = false → origOf iL' = iL) ∧
      (exactNodeDependsX isW nodes (origOf iR') = false → origOf iR' = iR)

private structure TruncSetup {n n' : Nat} {cnf : CNF n} {cnf' : CNF n'}
    (π : ExactGeneralRMADAG cnf) (ρ : Fin n → Sum (Fin n') Bool)
    (isW : Fin n → Bool) (isW' : Fin n' → Bool) where
  t : Nat
  u_t : Nat
  ht_lt : t < π.nodes.length
  ht_depX : exactNodeDependsX isW π.nodes t = true
  hmap_t : (substRun ρ π.nodes (t + 1)).idxMap[t]? = some (some u_t)
  hu_t : u_t < (substRun ρ π.nodes (t + 1)).sNodes.length
  hW_ut : isWClauseBool isW' ((substRun ρ π.nodes (t + 1)).sNodes[u_t]'hu_t).clause = true
  hlen_nodes : (substRun ρ π.nodes (t + 1)).sNodes.length = u_t + 1
  hemit_ut : (substRun ρ π.nodes (t + 1)).emitOrig[u_t]? = some t
  hnotW_lt : ∀ j < t, exactNodeDependsX isW π.nodes j = true →
    ∀ u, (substRun ρ π.nodes (t + 1)).idxMap[j]? = some (some u) →
      ∀ hu : u < (substRun ρ π.nodes (t + 1)).sNodes.length,
        isWClauseBool isW' ((substRun ρ π.nodes (t + 1)).sNodes[u]'hu).clause = false

private theorem lemma_5_6_findTrunc {n n' : Nat} {cnf : CNF n} {cnf' : CNF n'}
    (π : ExactGeneralRMADAG cnf) (ρ : Fin n → Sum (Fin n') Bool)
    (isW : Fin n → Bool) (isW' : Fin n' → Bool)
    (hwpres : SubstWPres cnf' π.nodes ρ isW isW')
    (h_last_depX : exactNodeDependsX isW π.nodes (π.nodes.length - 1) = true) :
    Nonempty (@TruncSetup n n' cnf cnf' π ρ isW isW') := by
  let stFull := substRun ρ π.nodes π.nodes.length
  have invFull := substRun_inv π.valid ρ isW isW' hwpres π.nodes.length (Nat.le_refl _)
  let isT : Nat → Bool := fun k =>
    exactNodeDependsX isW π.nodes k &&
    match stFull.idxMap[k]? with
    | some (some u) =>
        match stFull.sNodes[u]? with
        | some nd => isWClauseBool isW' nd.clause
        | none => false
    | _ => false
  have hlen_pos : 0 < π.nodes.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.nodes.length - 1 < π.nodes.length := by omega
  have hlast_cl : (π.nodes[π.nodes.length - 1]'hlast_lt).clause = [] := by
    simpa [List.getLast_eq_getElem] using π.last_nil
  have hlast_nil_eq : π.nodes[π.nodes.length - 1]? = some (π.nodes[π.nodes.length - 1]'hlast_lt) :=
    List.getElem?_eq_getElem hlast_lt
  have hsp_last := invFull.spec (π.nodes.length - 1) hlast_lt
  rw [hlast_nil_eq] at hsp_last
  have hrestr_nil : clauseRestrictBool ρ (π.nodes[π.nodes.length - 1]'hlast_lt).clause = some [] := by
    rw [hlast_cl]; rfl
  obtain ⟨uEnd, huEnd, hmap_end, hsub_end⟩ := hsp_last.2 [] hrestr_nil
  have hcl_end_nil : (stFull.sNodes[uEnd]'huEnd).clause = [] := by
    cases hc : (stFull.sNodes[uEnd]'huEnd).clause with
    | nil => rfl
    | cons lt _ =>
        have : lt ∈ [] := hsub_end lt (by rw [hc]; exact List.mem_cons_self)
        cases this
  have hT_last : isT (π.nodes.length - 1) = true := by
    dsimp only [isT]
    rw [h_last_depX, hmap_end]
    dsimp only
    rw [List.getElem?_eq_getElem huEnd]
    dsimp only
    rw [hcl_end_nil]; rfl
  obtain ⟨t, _, _, ht_le, hTt, hTmin⟩ :=
    findFirstFrom_spec isT π.nodes.length 0 (π.nodes.length - 1) (Nat.zero_le _) (by omega) hT_last
  have ht_lt : t < π.nodes.length := by omega
  have ht_depX : exactNodeDependsX isW π.nodes t = true := by
    dsimp only [isT] at hTt; exact (Bool.and_eq_true _ _ |>.mp hTt).1
  have ht_w : ∃ u_t, stFull.idxMap[t]? = some (some u_t) ∧
      ∃ hu_t : u_t < stFull.sNodes.length,
        isWClauseBool isW' (stFull.sNodes[u_t]'hu_t).clause = true := by
    dsimp only [isT] at hTt
    have hr := (Bool.and_eq_true _ _ |>.mp hTt).2
    cases hm : stFull.idxMap[t]? with
    | none => rw [hm] at hr; cases hr
    | some opt =>
        cases opt with
        | none => rw [hm] at hr; cases hr
        | some u =>
            rw [hm] at hr
            dsimp only at hr
            cases hs : stFull.sNodes[u]? with
            | none => rw [hs] at hr; cases hr
            | some nd =>
                rw [hs] at hr
                have hm_saved : stFull.idxMap[t]? = some (some u) := by rw [hm]
                have hu_lt : u < stFull.sNodes.length :=
                  invFull.idxLt t ht_lt u hm_saved
                have hnd_eq : stFull.sNodes[u]'hu_lt = nd :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hu_lt, hs])
                exact ⟨u, rfl, hu_lt, hnd_eq.symm ▸ hr⟩
  obtain ⟨u_t, hmap_t_full, hu_t_full, hW_ut_full⟩ := ht_w
  let st_t := substRun ρ π.nodes t
  let st_t1 := substRun ρ π.nodes (t + 1)
  have inv_t := substRun_inv π.valid ρ isW isW' hwpres t (Nat.le_of_lt ht_lt)
  have inv_t1 := substRun_inv π.valid ρ isW isW' hwpres (t + 1) ht_lt
  have hpref := substRun_prefix_eq ρ π.nodes (t + 1) π.nodes.length ht_lt
  have hmap_t_eq : st_t1.idxMap[t]? = stFull.idxMap[t]? := by
    have hlt_map : t < st_t1.idxMap.length := by rw [inv_t1.lenMap]; exact Nat.lt_succ_self t
    exact (hpref.2.2.2.2.2 t hlt_map).symm
  have hmap_t : st_t1.idxMap[t]? = some (some u_t) := hmap_t_eq.trans hmap_t_full
  have hu_t : u_t < st_t1.sNodes.length := inv_t1.idxLt t (Nat.lt_succ_self t) u_t hmap_t
  have hs_t_eq : stFull.sNodes[u_t]? = st_t1.sNodes[u_t]? := hpref.2.2.2.1 u_t hu_t
  have hnd_ut_eq : st_t1.sNodes[u_t]'hu_t = stFull.sNodes[u_t]'hu_t_full := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hu_t, ← hs_t_eq, List.getElem?_eq_getElem hu_t_full]
  have hW_ut : isWClauseBool isW' (st_t1.sNodes[u_t]'hu_t).clause = true := by
    rw [hnd_ut_eq]; exact hW_ut_full
  have hnotW_lt : ∀ j < t, exactNodeDependsX isW π.nodes j = true →
      ∀ u, st_t1.idxMap[j]? = some (some u) →
        ∀ hu : u < st_t1.sNodes.length,
          isWClauseBool isW' (st_t1.sNodes[u]'hu).clause = false := by
    intro j hj hdx u hj_map hu
    have hj_full : stFull.idxMap[j]? = some (some u) := by
      rw [hpref.2.2.2.2.2 j (by rw [inv_t1.lenMap]; omega)]; exact hj_map
    have hu_full : u < stFull.sNodes.length := Nat.lt_of_lt_of_le hu hpref.1
    have hnd_j_eq : stFull.sNodes[u]'hu_full = st_t1.sNodes[u]'hu := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hu_full, hpref.2.2.2.1 u hu, List.getElem?_eq_getElem hu]
    have hmin_j := hTmin j (Nat.zero_le j) hj
    dsimp only [isT] at hmin_j
    rw [hdx, hj_full] at hmin_j; dsimp only at hmin_j
    rw [List.getElem?_eq_getElem hu_full] at hmin_j; dsimp only at hmin_j
    rw [hnd_j_eq] at hmin_j
    cases hwj : isWClauseBool isW' (st_t1.sNodes[u]'hu).clause <;> simp_all
  have hno_collapse : ∀ {iX uX : Nat}, iX < t → exactNodeDependsX isW π.nodes iX = true →
      st_t.idxMap[iX]? = some (some uX) → uX < st_t.sNodes.length → uX = u_t → False := by
    intro iX uX hiX hdxX hmapX huX hueq
    have hpref_t := substRun_prefix_eq ρ π.nodes t (t + 1) (Nat.le_succ t)
    have hiX_lt1 : iX < st_t.idxMap.length := by rw [inv_t.lenMap]; exact hiX
    have hmapX1 : st_t1.idxMap[iX]? = some (some uX) := by
      rw [hpref_t.2.2.2.2.2 iX hiX_lt1]; exact hmapX
    have huX1 : uX < st_t1.sNodes.length := Nat.lt_of_lt_of_le huX hpref_t.1
    have hbad := hnotW_lt iX hiX hdxX uX hmapX1 huX1
    subst hueq
    rw [hW_ut] at hbad; cases hbad
  have hfresh : u_t = st_t.sNodes.length ∧ st_t1.sNodes.length = u_t + 1 ∧
      st_t1.emitOrig[u_t]? = some t := by
    have hstep_eq : st_t1 = substStep ρ t (π.nodes[t]'ht_lt) st_t := by
      dsimp only [st_t1, substRun]; rw [List.getElem?_eq_getElem ht_lt]
    have hnd_q_t : π.nodes[t]? = some (π.nodes[t]'ht_lt) := List.getElem?_eq_getElem ht_lt
    have hsp_t := inv_t1.spec t (Nat.lt_succ_self t)
    rw [hnd_q_t] at hsp_t
    have hc_not_none : clauseRestrictBool ρ (π.nodes[t]'ht_lt).clause ≠ none := fun hn => by
      have hbad := hsp_t.1 hn
      rw [hmap_t] at hbad; cases hbad
    cases hcr_t : clauseRestrictBool ρ (π.nodes[t]'ht_lt).clause with
    | none => exact absurd hcr_t hc_not_none
    | some c_t' =>
        cases hndt : π.nodes[t]'ht_lt with
        | axiomNode cl =>
            have hs_step : st_t1 =
                { sNodes := st_t.sNodes ++ [.axiomNode c_t']
                  idxMap := st_t.idxMap ++ [some st_t.sNodes.length]
                  emitOrig := st_t.emitOrig ++ [t] } := by
              rw [hstep_eq]; unfold substStep
              rw [hndt]; dsimp only [ExactDAGNode.clause]
              have hcl_cr : clauseRestrictBool ρ cl = some c_t' := by
                rw [← hcr_t, hndt]; rfl
              rw [hcl_cr]
            have hidx_r : st_t1.idxMap[t]? = some (some st_t.sNodes.length) := by
              rw [hs_step]
              dsimp only
              rw [List.getElem?_append_right (by rw [inv_t.lenMap]), inv_t.lenMap, Nat.sub_self]
              rfl
            rw [hmap_t] at hidx_r
            have hu_eq : u_t = st_t.sNodes.length := Option.some.inj (Option.some.inj hidx_r)
            refine ⟨hu_eq, ?_, ?_⟩
            · rw [hs_step]; dsimp only; rw [List.length_append, List.length_singleton, hu_eq]
            · rw [hs_step]; dsimp only
              rw [List.getElem?_append_right (by rw [inv_t.lenEmit, hu_eq]),
                inv_t.lenEmit, hu_eq, Nat.sub_self]; rfl
        | resolveNode iL iR p cl =>
            have hnd_r_q : π.nodes[t]? = some (.resolveNode iL iR p cl) := by
              rw [hnd_q_t, hndt]
            have hst := π.valid t ht_lt; rw [hndt] at hst
            obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hst
            have hiLt : iL < π.nodes.length := Nat.lt_trans hiL ht_lt
            have hiRt : iR < π.nodes.length := Nat.lt_trans hiR ht_lt
            have hnL_eq : π.nodes[iL]'hiLt = nL :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiLt, hnL])
            have hnR_eq : π.nodes[iR]'hiRt = nR :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiRt, hnR])
            have hntL := hnL_eq ▸ exactDAGNodesValid_isNonTaut π.valid hiLt
            have hntR := hnR_eq ▸ exactDAGNodesValid_isNonTaut π.valid hiRt
            have hcr_cl : clauseRestrictBool ρ cl = some c_t' := by
              have hceq : (π.nodes[t]'ht_lt).clause = cl := by rw [hndt]; rfl
              rw [← hceq]; exact hcr_t
            have hcr := clauseRestrict_resolve ρ hres hntL hntR hcr_cl
            have hspL := inv_t.spec iL hiL; rw [hnL] at hspL
            have hspR := inv_t.spec iR hiR; rw [hnR] at hspR
            have hs_st := hstep_eq
            rw [hstep_eq] at hmap_t
            unfold substStep at hmap_t
            rw [hndt] at hmap_t; dsimp only [ExactDAGNode.clause] at hmap_t
            rw [hcr_cl] at hmap_t
            dsimp only at hmap_t
            cases hLR : clauseRestrictBool ρ nL.clause with
            | none =>
                have hjL : st_t.idxMap[iL]?.join = none := by rw [hspL.1 hLR]; rfl
                obtain ⟨cR', hRsome, _⟩ := hcr.1 hLR
                obtain ⟨uR, huR, hgetR, _⟩ := hspR.2 cR' hRsome
                have hjR : st_t.idxMap[iR]?.join = some uR := by rw [hgetR]; rfl
                rw [hjL, hjR] at hmap_t
                dsimp only at hmap_t
                rw [List.getElem?_append_right (by rw [inv_t.lenMap]),
                  inv_t.lenMap, Nat.sub_self] at hmap_t
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hmap_t
                have hdxR : exactNodeDependsX isW π.nodes iR = true := by
                  cases hdx : exactNodeDependsX isW π.nodes iR with
                  | true => rfl
                  | false =>
                      have hwR := (hwpres.wClause iR hiRt hdx cR' (hnR_eq ▸ hRsome)).2
                      obtain ⟨p', hp_inl, _, hp_inj, _⟩ := hwR ⟨p, false⟩ (hnR_eq ▸ hres.2.1)
                      have hbad := subst_survive_no_cancel_when_piv_inj ρ true
                        (fun lt h1 hne => (hres.2.2 lt).mpr (Or.inl ⟨h1, hne⟩))
                        hres.1 hntL hp_inl hp_inj hLR
                      rw [hbad] at hcr_cl; cases hcr_cl
                exact absurd (hno_collapse hiR hdxR hgetR huR hmap_t) id
            | some cL' =>
                obtain ⟨uL, huL, hgetL, _⟩ := hspL.2 cL' hLR
                have hjL : st_t.idxMap[iL]?.join = some uL := by rw [hgetL]; rfl
                cases hRR : clauseRestrictBool ρ nR.clause with
                | none =>
                    have hjR : st_t.idxMap[iR]?.join = none := by rw [hspR.1 hRR]; rfl
                    rw [hjL, hjR] at hmap_t
                    dsimp only at hmap_t
                    rw [List.getElem?_append_right (by rw [inv_t.lenMap]),
                      inv_t.lenMap, Nat.sub_self] at hmap_t
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hmap_t
                    have hdxL : exactNodeDependsX isW π.nodes iL = true := by
                      cases hdx : exactNodeDependsX isW π.nodes iL with
                      | true => rfl
                      | false =>
                          have hwL := (hwpres.wClause iL hiLt hdx cL' (hnL_eq ▸ hLR)).2
                          obtain ⟨p', hp_inl, _, hp_inj, _⟩ := hwL ⟨p, true⟩ (hnL_eq ▸ hres.1)
                          have hbad := subst_survive_no_cancel_when_piv_inj ρ false
                            (fun lt h2 hne => (hres.2.2 lt).mpr (Or.inr ⟨h2, hne⟩))
                            hres.2.1 hntR hp_inl hp_inj hRR
                          rw [hbad] at hcr_cl; cases hcr_cl
                    exact absurd (hno_collapse hiL hdxL hgetL huL hmap_t) id
                | some cR' =>
                    obtain ⟨uR, huR, hgetR, _⟩ := hspR.2 cR' hRR
                    have hjR : st_t.idxMap[iR]?.join = some uR := by rw [hgetR]; rfl
                    obtain ⟨p', hp', hpL', hpR', _⟩ := hcr.2.2 cL' cR' hLR hRR
                    have hsL_q : st_t.sNodes[uL]? = some (st_t.sNodes[uL]'huL) :=
                      List.getElem?_eq_getElem huL
                    have hsR_q : st_t.sNodes[uR]? = some (st_t.sNodes[uR]'huR) :=
                      List.getElem?_eq_getElem huR
                    rw [hjL, hjR] at hmap_t
                    dsimp only at hmap_t
                    rw [hp', hsL_q, hsR_q] at hmap_t
                    by_cases hmL : memBool ⟨p', true⟩ (st_t.sNodes[uL]'huL).clause = false
                    · dsimp only at hmap_t
                      dsimp only [ExactDAGNode.clause] at hmL
                      simp only [hmL, Bool.not_false, ↓reduceIte] at hmap_t
                      rw [List.getElem?_append_right (by rw [inv_t.lenMap]),
                        inv_t.lenMap, Nat.sub_self] at hmap_t
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmap_t
                      have hdxL : exactNodeDependsX isW π.nodes iL = true := by
                        cases hdx : exactNodeDependsX isW π.nodes iL with
                        | true => rfl
                        | false =>
                            have hwL := inv_t.wExact iL hiL hdx
                            rw [hnL, hgetL] at hwL
                            obtain ⟨_, _, ⟨cL'', hLR'', heqv⟩, _, _⟩ := hwL
                            have hceq : cL'' = cL' := Option.some.inj (hLR''.symm.trans hLR)
                            have hmem : ⟨p', true⟩ ∈ (st_t.sNodes[uL]'huL).clause :=
                              (heqv ⟨p', true⟩).mpr (hceq ▸ hpL')
                            rw [← dagMemBool_eq_true] at hmem
                            dsimp only [ExactDAGNode.clause] at hmem
                            rw [hmem] at hmL; cases hmL
                      exact absurd (hno_collapse hiL hdxL hgetL huL hmap_t) id
                    · have hmL_t : memBool ⟨p', true⟩ (st_t.sNodes[uL]'huL).clause = true := by
                        cases hb : memBool ⟨p', true⟩ (st_t.sNodes[uL]'huL).clause <;> simp_all
                      dsimp only at hmap_t
                      dsimp only [ExactDAGNode.clause] at hmL_t
                      simp only [hmL_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmap_t
                      by_cases hmR : memBool ⟨p', false⟩ (st_t.sNodes[uR]'huR).clause = false
                      · dsimp only [ExactDAGNode.clause] at hmR
                        simp only [hmR, Bool.not_false, ↓reduceIte] at hmap_t
                        rw [List.getElem?_append_right (by rw [inv_t.lenMap]),
                          inv_t.lenMap, Nat.sub_self] at hmap_t
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at hmap_t
                        have hdxR : exactNodeDependsX isW π.nodes iR = true := by
                          cases hdx : exactNodeDependsX isW π.nodes iR with
                          | true => rfl
                          | false =>
                              have hwR := inv_t.wExact iR hiR hdx
                              rw [hnR, hgetR] at hwR
                              obtain ⟨_, _, ⟨cR'', hRR'', heqv⟩, _, _⟩ := hwR
                              have hceq : cR'' = cR' := Option.some.inj (hRR''.symm.trans hRR)
                              have hmem : ⟨p', false⟩ ∈ (st_t.sNodes[uR]'huR).clause :=
                                (heqv ⟨p', false⟩).mpr (hceq ▸ hpR')
                              rw [← dagMemBool_eq_true] at hmem
                              dsimp only [ExactDAGNode.clause] at hmem
                              rw [hmem] at hmR; cases hmR
                        exact absurd (hno_collapse hiR hdxR hgetR huR hmap_t) id
                      · have hmR_t : memBool ⟨p', false⟩ (st_t.sNodes[uR]'huR).clause = true := by
                          cases hb : memBool ⟨p', false⟩ (st_t.sNodes[uR]'huR).clause <;> simp_all
                        dsimp only [ExactDAGNode.clause] at hmR_t
                        simp only [hmR_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmap_t
                        rw [List.getElem?_append_right (by rw [inv_t.lenMap]),
                          inv_t.lenMap, Nat.sub_self] at hmap_t
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at hmap_t
                        have hu_eq : u_t = st_t.sNodes.length := hmap_t.symm
                        refine ⟨hu_eq, ?_, ?_⟩
                        · rw [hs_st]; unfold substStep
                          rw [hndt]; dsimp only [ExactDAGNode.clause]; rw [hcr_cl]
                          dsimp only; rw [hjL, hjR]; dsimp only; rw [hp', hsL_q, hsR_q]
                          dsimp only [ExactDAGNode.clause] at hmL_t hmR_t ⊢
                          simp only [hmL_t, hmR_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                            List.length_append, List.length_singleton, hu_eq]
                        · rw [hs_st]; unfold substStep
                          rw [hndt]; dsimp only [ExactDAGNode.clause]; rw [hcr_cl]
                          dsimp only; rw [hjL, hjR]; dsimp only; rw [hp', hsL_q, hsR_q]
                          dsimp only [ExactDAGNode.clause] at hmL_t hmR_t ⊢
                          simp only [hmL_t, hmR_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          rw [List.getElem?_append_right (by rw [inv_t.lenEmit, hu_eq]),
                            inv_t.lenEmit, hu_eq, Nat.sub_self]; rfl
  exact ⟨⟨t, u_t, ht_lt, ht_depX, hmap_t, hu_t, hW_ut, hfresh.2.1, hfresh.2.2, hnotW_lt⟩⟩

private theorem lemma_5_6_build {n n' : Nat} {cnf : CNF n} {cnf' : CNF n'}
    (π : ExactGeneralRMADAG cnf) (ρ : Fin n → Sum (Fin n') Bool)
    (isW : Fin n → Bool) (isW' : Fin n' → Bool)
    (hwpres : SubstWPres cnf' π.nodes ρ isW isW')
    (h_no_w_reuse : ∀ j, (hj : j < π.nodes.length) →
      exactNodeDependsX isW π.nodes j = false →
      (∃ iL iR v c, π.nodes[j] = .resolveNode iL iR v c) →
      exactDAGOutdegree π.nodes j ≤ 1)
    {t u_t : Nat} (ht_lt : t < π.nodes.length)
    (ht_depX : exactNodeDependsX isW π.nodes t = true)
    (st_t1 : SubstState n') (inv_t1 : SubstInv cnf' π.nodes ρ isW isW' (t + 1) st_t1)
    (hmap_t : st_t1.idxMap[t]? = some (some u_t))
    (hu_t : u_t < st_t1.sNodes.length)
    (hW_ut : isWClauseBool isW' (st_t1.sNodes[u_t]'hu_t).clause = true)
    (hlen_nodes : st_t1.sNodes.length = u_t + 1)
    (hemit_ut : st_t1.emitOrig[u_t]? = some t)
    (hlen_le_st : st_t1.sNodes.length ≤ t + 1)
    (hnotW_lt : ∀ j < t, exactNodeDependsX isW π.nodes j = true →
      ∀ u, st_t1.idxMap[j]? = some (some u) →
        ∀ hu : u < st_t1.sNodes.length,
          isWClauseBool isW' (st_t1.sNodes[u]'hu).clause = false) :
    Nonempty (PruneWOnlyResult cnf' π.nodes ρ isW isW') := by
  let nodes_t := st_t1.sNodes
  let pNodes := exactDAGPruneToAncestors nodes_t u_t
  have hu_t1 : u_t < nodes_t.length := hu_t
  have hpr_spec := prunePrefix_spec inv_t1.valid isW' u_t (u_t + 1) (by rw [hlen_nodes])
  have hut_anc : exactNodeIsAncestor nodes_t u_t u_t = true :=
    (exactNodeIsAncestor_iff inv_t1.valid u_t u_t).mpr (.refl u_t hu_t1)
  have hp_len : pNodes.length = pruneRemap nodes_t u_t u_t + 1 := by
    dsimp only [pNodes, exactDAGPruneToAncestors]
    rw [prunePrefix_length, pruneRemap_succ, hut_anc]; rfl
  have hp_ne : pNodes ≠ [] := by intro h; rw [h] at hp_len; cases hp_len
  have hlast_p : pNodes.length - 1 = pruneRemap nodes_t u_t u_t := by omega
  have hget_last : pNodes[pNodes.length - 1]? = some (pruneNode nodes_t u_t (nodes_t[u_t]'hu_t1)) := by
    rw [hlast_p]
    dsimp only [pNodes, exactDAGPruneToAncestors]
    rw [prunePrefix_getElem? nodes_t u_t (u_t + 1) u_t (by rw [hlen_nodes])
      (Nat.lt_succ_self u_t) hut_anc, List.getElem?_eq_getElem hu_t1]; rfl
  have hlast_cl_p : (pNodes.getLast hp_ne).clause = (nodes_t[u_t]'hu_t1).clause := by
    have hp_lt : pNodes.length - 1 < pNodes.length := by omega
    have hq : pNodes.getLast hp_ne = pNodes[pNodes.length - 1]'hp_lt :=
      List.getLast_eq_getElem hp_ne
    have hnd_e : pNodes[pNodes.length - 1]'hp_lt = pruneNode nodes_t u_t (nodes_t[u_t]'hu_t1) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hp_lt, hget_last])
    rw [hq, hnd_e]
    cases nodes_t[u_t]'hu_t1 <;> rfl
  let origOf : Nat → Nat := fun u' => (st_t1.emitOrig[pruneOrig nodes_t u_t u']?).getD 0
  have horigOf_u : ∀ u, (hu : u < u_t + 1) → exactNodeIsAncestor nodes_t u u_t = true →
      (hu_st : u < st_t1.sNodes.length) →
      origOf (pruneRemap nodes_t u_t u) = st_t1.emitOrig[u]'(inv_t1.lenEmit ▸ hu_st) := by
    intro u hu hua hu_st
    dsimp only [origOf]
    rw [pruneOrig_eq nodes_t u_t hu hua, List.getElem?_eq_getElem (inv_t1.lenEmit ▸ hu_st)]; rfl
  have horig_lt_fn : ∀ u' < pNodes.length, origOf u' < π.nodes.length := fun u' hu' => by
    obtain ⟨u, hu_u1, hua, rfl⟩ := prunePrefix_mem_exists nodes_t u_t (u_t + 1) u' hu'
    have hu_st : u < st_t1.sNodes.length := by rw [hlen_nodes] at *; exact hu_u1
    rw [horigOf_u u hu_u1 hua hu_st]
    exact Nat.lt_of_lt_of_le (inv_t1.emitOk.2.1 u hu_st).1 ht_lt
  refine ⟨{
    pNodes := pNodes
    valid := hpr_spec.1
    nonempty := hp_ne
    resLe_bound := by
      refine Nat.le_trans hpr_spec.2.1 ?_
      have htk : nodes_t.take (u_t + 1) = nodes_t := List.take_of_length_le (by rw [hlen_nodes])
      rw [htk]
      exact Nat.le_trans inv_t1.resLe (dagCountP_mono_list _ π.nodes (t + 1))
    lenLe_bound := by
      refine Nat.le_trans hpr_spec.2.2.1 ?_
      have h1 : u_t + 1 ≤ t + 1 := by rw [← hlen_nodes]; exact hlen_le_st
      exact Nat.le_trans h1 ht_lt
    last_isW := by rw [hlast_cl_p]; exact hW_ut
    last_depX := by
      rw [hlast_p]
      dsimp only [pNodes, exactDAGPruneToAncestors]
      rw [hpr_spec.2.2.2 u_t (Nat.lt_succ_self u_t) hut_anc]
      exact inv_t1.depX t (Nat.lt_succ_self t) ht_depX u_t hmap_t
    all_ancestors := fun u' hu' => by
      dsimp only [pNodes] at hu'
      obtain ⟨u, hu_u1, hua, rfl⟩ :=
        prunePrefix_mem_exists nodes_t u_t (u_t + 1) u' hu'
      rw [hlast_p]
      exact exactDAGPrune_ancestor_forward inv_t1.valid u_t hu_t1
        ((exactNodeIsAncestor_iff inv_t1.valid u u_t).mp hua) hut_anc
    w_outdegree_le := fun u' hu' hw' hres' => by
      obtain ⟨u, hu_u1, hua, rfl⟩ :=
        prunePrefix_mem_exists nodes_t u_t (u_t + 1) u' hu'
      have hu_nt : u < nodes_t.length := by rw [hlen_nodes]; exact hu_u1
      have hp_u : pNodes[pruneRemap nodes_t u_t u]? =
          some (pruneNode nodes_t u_t (nodes_t[u]'hu_nt)) := by
        dsimp only [pNodes, exactDAGPruneToAncestors]
        rw [prunePrefix_getElem? nodes_t u_t (u_t + 1) u (by rw [hlen_nodes]) hu_u1 hua,
          List.getElem?_eq_getElem hu_nt]; rfl
      have hp_eq : pNodes[pruneRemap nodes_t u_t u]'hu' =
          pruneNode nodes_t u_t (nodes_t[u]'hu_nt) :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hp_u])
      have hcl_u : (nodes_t[u]'hu_nt).clause = (pNodes[pruneRemap nodes_t u_t u]'hu').clause := by
        rw [hp_eq]; cases nodes_t[u]'hu_nt <;> rfl
      have hwu : isWClauseBool isW' (nodes_t[u]'hu_nt).clause = true := by
        rw [hcl_u]; exact hw'
      have hout_p : exactDAGOutdegree pNodes (pruneRemap nodes_t u_t u) ≤
          exactDAGOutdegree nodes_t u := by
        have htk : nodes_t.take (u_t + 1) = nodes_t := List.take_of_length_le (by rw [hlen_nodes])
        have ho := prunePrefix_outdegree inv_t1.valid isW' u_t (u_t + 1) (by rw [hlen_nodes]) u hu_u1 hua
        rwa [htk] at ho
      by_cases hu_eq : u = u_t
      · subst hu_eq
        have hz : exactDAGOutdegree nodes_t u = 0 := by
          unfold exactDAGOutdegree
          rw [List.countP_eq_zero]
          intro nd hnd
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hnd
          have hsj := inv_t1.valid j hj
          rw [hjeq] at hsj
          cases nd with
          | axiomNode _ => simp
          | resolveNode iL' iR' _ _ =>
              have hj_le : j ≤ u := by
                have hj_lt : j < u + 1 := by
                  have hln : nodes_t.length = u + 1 := hlen_nodes
                  dsimp only [nodes_t] at hln
                  rw [← hln]; exact hj
                omega
              have h1 : iL' < u := Nat.lt_of_lt_of_le hsj.1 hj_le
              have h2 : iR' < u := Nat.lt_of_lt_of_le hsj.2.1 hj_le
              simp [Nat.ne_of_lt h1, Nat.ne_of_lt h2]
        omega
      · have hu_lt : u < u_t := by omega
        have hu_st : u < st_t1.sNodes.length := Nat.lt_trans hu_lt hu_t
        have hNoLate : ∀ j < t + 1, st_t1.idxMap[j]? = some (some u) →
            exactNodeDependsX isW π.nodes j = false := by
          intro j hj hmap_j
          have hj_ne : j ≠ t := fun heq => by
            rw [heq, hmap_t] at hmap_j; cases hmap_j; omega
          have hj_lt : j < t := by omega
          cases hdx : exactNodeDependsX isW π.nodes j with
          | false => rfl
          | true =>
              have hbad := hnotW_lt j hj_lt hdx u hmap_j hu_st
              rw [hwu] at hbad; cases hbad
        have hout_t := subst_wOnly_outdegree_le ht_lt inv_t1 hu_st hNoLate
        let orig := st_t1.emitOrig[u]'(inv_t1.lenEmit ▸ hu_st)
        have horig_ok := inv_t1.emitOk.2.1 u hu_st
        have horig_lt : orig < t + 1 := horig_ok.1
        have horig_nodes : orig < π.nodes.length := Nat.lt_of_lt_of_le horig_lt ht_lt
        have horig_nw : exactNodeDependsX isW π.nodes orig = false :=
          hNoLate orig horig_lt horig_ok.2
        have hres_u : ∃ iL' iR' v' c', nodes_t[u]'hu_nt = .resolveNode iL' iR' v' c' := by
          obtain ⟨iL', iR', v', c', hpe⟩ := hres'
          rw [hp_eq] at hpe
          cases hnu : nodes_t[u]'hu_nt with
          | axiomNode _ => rw [hnu] at hpe; cases hpe
          | resolveNode a b v c => exact ⟨a, b, v, c, rfl⟩
        obtain ⟨iL', iR', v', c', hru⟩ := hres_u
        obtain ⟨iL, iR, p, cl, hnd_orig, _, _, _, _⟩ :=
          inv_t1.emitOk.2.2 u iL' iR' v' c' hu_st hru
        have hres_orig : ∃ a b p0 cl0, π.nodes[orig]'horig_nodes = .resolveNode a b p0 cl0 :=
          ⟨iL, iR, p, cl, Option.some.inj
            (by rw [← List.getElem?_eq_getElem horig_nodes, hnd_orig])⟩
        have hπ_out := h_no_w_reuse orig horig_nodes horig_nw hres_orig
        exact Nat.le_trans hout_p (Nat.le_trans hout_t hπ_out)
    origOf := origOf
    orig_lt := horig_lt_fn
    orig_inj := fun u₁ u₂ hu₁ hu₂ heq => by
      obtain ⟨a₁, ha₁_u1, haa₁, rfl⟩ := prunePrefix_mem_exists nodes_t u_t (u_t + 1) u₁ hu₁
      obtain ⟨a₂, ha₂_u1, haa₂, rfl⟩ := prunePrefix_mem_exists nodes_t u_t (u_t + 1) u₂ hu₂
      have ha₁_st : a₁ < st_t1.sNodes.length := by rw [hlen_nodes] at *; exact ha₁_u1
      have ha₂_st : a₂ < st_t1.sNodes.length := by rw [hlen_nodes] at *; exact ha₂_u1
      rw [horigOf_u a₁ ha₁_u1 haa₁ ha₁_st, horigOf_u a₂ ha₂_u1 haa₂ ha₂_st] at heq
      have ha_eq : a₁ = a₂ := List.Nodup.getElem_inj_iff inv_t1.emitOk.1 |>.mp heq
      rw [ha_eq]
    orig_clause := fun u' hu' => by
      obtain ⟨u, hu_u1, hua, rfl⟩ := prunePrefix_mem_exists nodes_t u_t (u_t + 1) u' hu'
      have hu_st : u < st_t1.sNodes.length := by rw [hlen_nodes] at *; exact hu_u1
      have horig_eq : origOf (pruneRemap nodes_t u_t u) =
          st_t1.emitOrig[u]'(inv_t1.lenEmit ▸ hu_st) := horigOf_u u hu_u1 hua hu_st
      have horig_ok := inv_t1.emitOk.2.1 u hu_st
      have hsp := inv_t1.spec _ horig_ok.1
      have horig_nd : π.nodes[origOf (pruneRemap nodes_t u_t u)]'(horig_lt_fn _ hu') =
          π.nodes[st_t1.emitOrig[u]'(inv_t1.lenEmit ▸ hu_st)]'
            (Nat.lt_of_lt_of_le horig_ok.1 ht_lt) := by
        simp only [horig_eq]
      rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le horig_ok.1 ht_lt)] at hsp
      dsimp only at hsp
      cases hcr : clauseRestrictBool ρ (π.nodes[st_t1.emitOrig[u]'(inv_t1.lenEmit ▸ hu_st)]'
          (Nat.lt_of_lt_of_le horig_ok.1 ht_lt)).clause with
      | none =>
          have hbad := hsp.1 hcr
          rw [horig_ok.2] at hbad; cases hbad
      | some c' =>
          obtain ⟨u0, hu0, hmap0, hsub0⟩ := hsp.2 c' hcr
          rw [horig_ok.2] at hmap0
          have hu0_eq : u0 = u := (Option.some.inj (Option.some.inj hmap0)).symm
          have hp_u : pNodes[pruneRemap nodes_t u_t u]? =
              some (pruneNode nodes_t u_t (nodes_t[u]'hu_st)) := by
            dsimp only [pNodes, exactDAGPruneToAncestors]
            rw [prunePrefix_getElem? nodes_t u_t (u_t + 1) u (by rw [hlen_nodes]) hu_u1 hua,
              List.getElem?_eq_getElem hu_st]; rfl
          have hcl_p : (pNodes[pruneRemap nodes_t u_t u]'hu').clause = (nodes_t[u]'hu_st).clause := by
            have he : pNodes[pruneRemap nodes_t u_t u]'hu' =
                pruneNode nodes_t u_t (nodes_t[u]'hu_st) :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hp_u])
            rw [he]; cases nodes_t[u]'hu_st <;> rfl
          have hsub_u : ClauseSubset (nodes_t[u]'hu_st).clause c' := by
            subst hu0_eq; exact hsub0
          refine ⟨c', ?_, ?_⟩
          · rw [horig_nd]; exact hcr
          · rw [hcl_p]; exact hsub_u
    orig_early_notW := fun u' hu' hdx => by
      obtain ⟨u, hu_u1, hua, rfl⟩ :=
        prunePrefix_mem_exists nodes_t u_t (u_t + 1) u' (Nat.lt_of_lt_of_le hu' (Nat.sub_le _ _))
      have hu_ne : u ≠ u_t := fun heq => by rw [heq, ← hlast_p] at hu'; exact Nat.lt_irrefl _ hu'
      have hu_lt : u < u_t := by omega
      have hu_st : u < st_t1.sNodes.length := Nat.lt_trans hu_lt hu_t
      rw [horigOf_u u hu_u1 hua hu_st] at hdx
      have horig_ok := inv_t1.emitOk.2.1 u hu_st
      have horig_ne : st_t1.emitOrig[u]'(inv_t1.lenEmit ▸ hu_st) ≠ t := fun heq => by
        have hm := horig_ok.2; rw [heq, hmap_t] at hm; cases hm; exact hu_ne rfl
      have horig_lt_t1 : st_t1.emitOrig[u]'(inv_t1.lenEmit ▸ hu_st) < t + 1 := horig_ok.1
      have horig_lt : st_t1.emitOrig[u]'(inv_t1.lenEmit ▸ hu_st) < t := by omega
      have hp_u : pNodes[pruneRemap nodes_t u_t u]? =
          some (pruneNode nodes_t u_t (nodes_t[u]'hu_st)) := by
        dsimp only [pNodes, exactDAGPruneToAncestors]
        rw [prunePrefix_getElem? nodes_t u_t (u_t + 1) u (by rw [hlen_nodes]) hu_u1 hua,
          List.getElem?_eq_getElem hu_st]; rfl
      have hu'_lt : pruneRemap nodes_t u_t u < pNodes.length := Nat.lt_of_lt_of_le hu' (Nat.sub_le _ _)
      have hcl_p : (pNodes[pruneRemap nodes_t u_t u]'hu'_lt).clause =
          (nodes_t[u]'hu_st).clause := by
        have he : pNodes[pruneRemap nodes_t u_t u]'hu'_lt =
            pruneNode nodes_t u_t (nodes_t[u]'hu_st) :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hu'_lt, hp_u])
        rw [he]; cases nodes_t[u]'hu_st <;> rfl
      rw [hcl_p]
      exact hnotW_lt _ horig_lt hdx u horig_ok.2 hu_st
    orig_last_depX := by
      rw [hlast_p, horigOf_u u_t (Nat.lt_succ_self u_t) hut_anc hu_t1]
      have heq_t : st_t1.emitOrig[u_t]'(inv_t1.lenEmit ▸ hu_t1) = t := Option.some.inj
        (by rw [← List.getElem?_eq_getElem (inv_t1.lenEmit ▸ hu_t1), hemit_ut])
      rw [heq_t]; exact ht_depX
    orig_resolve := fun u' iL' iR' piv' c' hu' hpe => by
      obtain ⟨u, hu_u1, hua, hu'_eq⟩ := prunePrefix_mem_exists nodes_t u_t (u_t + 1) u' hu'
      have hu_nt : u < nodes_t.length := by rw [hlen_nodes]; exact hu_u1
      subst hu'_eq
      have hp_u : pNodes[pruneRemap nodes_t u_t u]? =
          some (pruneNode nodes_t u_t (nodes_t[u]'hu_nt)) := by
        dsimp only [pNodes, exactDAGPruneToAncestors]
        rw [prunePrefix_getElem? nodes_t u_t (u_t + 1) u (by rw [hlen_nodes]) hu_u1 hua,
          List.getElem?_eq_getElem hu_nt]; rfl
      have hp_eq : pNodes[pruneRemap nodes_t u_t u]'hu' = pruneNode nodes_t u_t (nodes_t[u]'hu_nt) :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hp_u])
      rw [hp_eq] at hpe
      cases hnu : nodes_t[u]'hu_nt with
      | axiomNode _ => rw [hnu] at hpe; cases hpe
      | resolveNode iL_t iR_t v_t c_t =>
          rw [hnu] at hpe
          dsimp only [pruneNode] at hpe
          cases hpe
          have hst_u := inv_t1.valid u hu_nt; rw [hnu] at hst_u
          have hu_anc : ExactDAGAncestor nodes_t u u_t :=
            (exactNodeIsAncestor_iff inv_t1.valid u u_t).mp hua
          have hnu_q : nodes_t[u]? = some (.resolveNode iL_t iR_t piv' c') := by
            rw [List.getElem?_eq_getElem hu_nt, hnu]
          have haL : exactNodeIsAncestor nodes_t iL_t u_t = true :=
            (exactNodeIsAncestor_iff inv_t1.valid iL_t u_t).mpr
              (exactDAGAncestor_trans (.stepL hu_nt hnu_q (.refl iL_t (Nat.lt_trans hst_u.1 hu_nt)))
                hu_anc)
          have haR : exactNodeIsAncestor nodes_t iR_t u_t = true :=
            (exactNodeIsAncestor_iff inv_t1.valid iR_t u_t).mpr
              (exactDAGAncestor_trans (.stepR hu_nt hnu_q (.refl iR_t (Nat.lt_trans hst_u.2.1 hu_nt)))
                hu_anc)
          have hiLt_st : iL_t < st_t1.sNodes.length := Nat.lt_trans hst_u.1 hu_nt
          have hiRt_st : iR_t < st_t1.sNodes.length := Nat.lt_trans hst_u.2.1 hu_nt
          have hiLt_u1 : iL_t < u_t + 1 := by rw [← hlen_nodes]; exact hiLt_st
          have hiRt_u1 : iR_t < u_t + 1 := by rw [← hlen_nodes]; exact hiRt_st
          have horig_eq := horigOf_u u hu_u1 hua hu_nt
          have horigL_eq := horigOf_u iL_t hiLt_u1 haL hiLt_st
          have horigR_eq := horigOf_u iR_t hiRt_u1 haR hiRt_st
          obtain ⟨iL, iR, p, cl, hnd_orig, hiL_lt, hiR_lt, hmL, hmR⟩ :=
            inv_t1.emitOk.2.2 u iL_t iR_t piv' c' hu_nt hnu
          have horig_ok := inv_t1.emitOk.2.1 u hu_nt
          have horig_nodes : origOf (pruneRemap nodes_t u_t u) < π.nodes.length :=
            horig_lt_fn _ hu'
          have horig_nd : π.nodes[origOf (pruneRemap nodes_t u_t u)]'horig_nodes =
              .resolveNode iL iR p cl := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem horig_nodes, horig_eq, hnd_orig]
          have hv_orig := π.valid _ horig_nodes; rw [horig_nd] at hv_orig
          obtain ⟨hiL_o, hiR_o, nL, nR, hnL, hnR, hres_o, _⟩ := hv_orig
          have hiLn : iL < π.nodes.length := Nat.lt_trans hiL_o horig_nodes
          have hiRn : iR < π.nodes.length := Nat.lt_trans hiR_o horig_nodes
          have hnL_e : π.nodes[iL]'hiLn = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
          have hnR_e : π.nodes[iR]'hiRn = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
          have hntL : IsNonTaut nL.clause := by
            rw [← hnL_e]; exact exactDAGNodesValid_isNonTaut π.valid hiLn
          have hntR : IsNonTaut nR.clause := by
            rw [← hnR_e]; exact exactDAGNodesValid_isNonTaut π.valid hiRn
          have hcr_L : ∃ cL', clauseRestrictBool ρ nL.clause = some cL' := by
            have hspL := inv_t1.spec iL (Nat.lt_trans hiL_lt horig_ok.1)
            rw [hnL] at hspL
            cases hc : clauseRestrictBool ρ nL.clause with
            | none => have hb := hspL.1 hc; rw [hmL] at hb; cases hb
            | some cL' => exact ⟨cL', rfl⟩
          have hcr_R : ∃ cR', clauseRestrictBool ρ nR.clause = some cR' := by
            have hspR := inv_t1.spec iR (Nat.lt_trans hiR_lt horig_ok.1)
            rw [hnR] at hspR
            cases hc : clauseRestrictBool ρ nR.clause with
            | none => have hb := hspR.1 hc; rw [hmR] at hb; cases hb
            | some cR' => exact ⟨cR', rfl⟩
          have hcr_cl : ∃ c'', clauseRestrictBool ρ cl = some c'' := by
            have hspO := inv_t1.spec _ horig_ok.1
            rw [hnd_orig] at hspO
            cases hc : clauseRestrictBool ρ cl with
            | none => have hb := hspO.1 hc; rw [horig_ok.2] at hb; cases hb
            | some c'' => exact ⟨c'', rfl⟩
          obtain ⟨cL', hcL⟩ := hcr_L
          obtain ⟨cR', hcR⟩ := hcr_R
          obtain ⟨c'', hc''⟩ := hcr_cl
          obtain ⟨p', hp', _, _, _⟩ :=
            (clauseRestrict_resolve ρ hres_o hntL hntR hc'').2.2 cL' cR' hcL hcR
          have hmatch_uniq : ∀ {child_t child_orig : Nat}
              (hct : child_t < st_t1.sNodes.length) (hc_lt_u : child_t < u_t)
              (hmap_c : st_t1.idxMap[child_orig]? = some (some child_t))
              (hco_lt : child_orig < t + 1)
              (hnw_c : exactNodeDependsX isW π.nodes
                (st_t1.emitOrig[child_t]'(inv_t1.lenEmit ▸ hct)) = false),
              st_t1.emitOrig[child_t]'(inv_t1.lenEmit ▸ hct) = child_orig := by
            intro child_t child_orig hct hc_lt_u hmap_c hco_lt hnw_c
            have hc_ok := inv_t1.emitOk.2.1 child_t hct
            have hw_c := inv_t1.wExact _ hc_ok.1 hnw_c
            have hco_nodes : st_t1.emitOrig[child_t]'(inv_t1.lenEmit ▸ hct) < π.nodes.length :=
              Nat.lt_of_lt_of_le hc_ok.1 ht_lt
            rw [List.getElem?_eq_getElem hco_nodes, hc_ok.2] at hw_c
            obtain ⟨_, _, ⟨c_c', hcr_c', heqv_c⟩, _, huniq_c⟩ := hw_c
            rcases huniq_c child_orig hco_lt hmap_c with heq | hdx_co
            · exact heq.symm
            · exfalso
              have hco_ne : child_orig ≠ t := fun heq => by
                rw [heq, hmap_t] at hmap_c; cases hmap_c; omega
              have hco_lt_t : child_orig < t := by omega
              have hw_c_true : isWClauseBool isW' (st_t1.sNodes[child_t]'hct).clause = true := by
                have hwc := (hwpres.wClause _ hco_nodes hnw_c c_c' hcr_c').1
                unfold isWClauseBool at hwc ⊢
                rw [List.all_eq_true] at hwc ⊢
                intro lt hlt_m
                exact hwc lt ((heqv_c lt).mp hlt_m)
              have hbad := hnotW_lt child_orig hco_lt_t hdx_co child_t hmap_c hct
              rw [hw_c_true] at hbad; cases hbad
          refine ⟨iL, iR, p, cl, p', horig_nd, hp', fun hnwL => ?_, fun hnwR => ?_⟩
          · rw [horigL_eq] at hnwL ⊢
            exact hmatch_uniq hiLt_st (Nat.lt_of_lt_of_le hst_u.1 (by omega))
              hmL (Nat.lt_trans hiL_lt horig_ok.1) hnwL
          · rw [horigR_eq] at hnwR ⊢
            exact hmatch_uniq hiRt_st (Nat.lt_of_lt_of_le hst_u.2.1 (by omega))
              hmR (Nat.lt_trans hiR_lt horig_ok.1) hnwR
  }⟩

/-- **`[VLFK23, Lemma 5.6]`:** Truncates `s(π|_ρ)` at the earliest node `C_t` that depends on an
`X`-axiom and whose restricted clause is supported solely on `W'`, pruning to ancestors of `D_t`
to ensure every `W'`-supported derived node has outdegree `≤ 1`. -/
theorem lemma_5_6_pruneWOnly {n n' : Nat} {cnf : CNF n} {cnf' : CNF n'}
    (π : ExactGeneralRMADAG cnf) (ρ : Fin n → Sum (Fin n') Bool)
    (isW : Fin n → Bool) (isW' : Fin n' → Bool)
    (hwpres : SubstWPres cnf' π.nodes ρ isW isW')
    (h_last_depX : exactNodeDependsX isW π.nodes (π.nodes.length - 1) = true)
    (h_no_w_reuse : ∀ j, (hj : j < π.nodes.length) →
      exactNodeDependsX isW π.nodes j = false →
      (∃ iL iR v c, π.nodes[j] = .resolveNode iL iR v c) →
      exactDAGOutdegree π.nodes j ≤ 1) :
    Nonempty (PruneWOnlyResult cnf' π.nodes ρ isW isW') := by
  obtain ⟨tr⟩ := lemma_5_6_findTrunc π ρ isW isW' hwpres h_last_depX
  have inv_t1 := substRun_inv π.valid ρ isW isW' hwpres (tr.t + 1) tr.ht_lt
  have hle := substRun_sNodes_length_le ρ π.nodes (tr.t + 1)
  exact lemma_5_6_build π ρ isW isW' hwpres h_no_w_reuse tr.ht_lt tr.ht_depX
    (substRun ρ π.nodes (tr.t + 1)) inv_t1 tr.hmap_t tr.hu_t tr.hW_ut
    tr.hlen_nodes tr.hemit_ut hle tr.hnotW_lt

end PNP.MergeResolutionPrune
