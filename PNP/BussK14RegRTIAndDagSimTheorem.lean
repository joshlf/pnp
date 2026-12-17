/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussK14DagSimAndSubGraphCore

/-!
# `regRTI` Refutations of `Stone(G, m)` (`§4`, Theorem 1.15)

This module proves **Theorem 1.15** of Buss and Kołodziejczyk (LMCS 2014): for every Stone DAG `G`
and every `m ≥ G.N`, `Stone(G, m)` admits a strict non-degenerate `regRTI` refutation of size
`O(G.N^3 * m^4)` using zero Mathlib imports (`0`-Mathlib) and zero external black boxes.

## Main Components

1. **Equations `(4.6)`, `Lemma 4.13(b)`, and `Lemma 4.6` (`Section 1`):**
   - `buildEq46` (with `j'' = j_{ℓ'}` included `[BK14-P2-1]`), `buildB1SideTree` (`B_1 ∪ {1}`),
     and `buildNonExtendible` (`Lemma 4.6`, `O(N m^2)`).
2. **Green-Leaf Potential Bound and `Theorem 1.15` (`Section 2`):**
   - Depth-first `buildRegRTIAux` / `buildRegRTI`, learning potential bound `remBudget`, and
     **Theorem 1.15 (`bussK14_stone_regRTI_poly`)**.
-/

namespace PNP.BussK14

/-! ## Section 1: Equations `(4.6)`, `Lemma 4.13(b)`, and `Lemma 4.6` (`buildNonExtendible`) -/
private def eq46AxClause (i i' j' i'' j'' j : Nat) : Clause :=
  [npLit i' j', nrLit j', npLit i'' j'', nrLit j'', npLit i j, rLit j]

private theorem eq46AxClause_mem {G : StoneDAG} {m i i' j' i'' j'' j : Nat}
    (hi1 : 1 ≤ i) (hin : i ≤ G.n)
    (hpred : (i' = G.pred1 i ∧ i'' = G.pred2 i) ∨ (i' = G.pred2 i ∧ i'' = G.pred1 i))
    (hj'1 : 1 ≤ j') (hj'm : j' ≤ m) (hj''1 : 1 ≤ j'') (hj''m : j'' ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) (hn1 : j ≠ j') (hn2 : j ≠ j'') :
    ∃ g ∈ stoneClauses G m, Clause.Eqv (eq46AxClause i' i' j' i'' j'' j |> fun _ =>
      eq46AxClause i i' j' i'' j'' j) g := by
  rcases hpred with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨stoneIndClause G i j' j'' j,
      stoneIndClause_mem hi1 hin hj'1 hj'm hj''1 hj''m hj1 hjm hn1 hn2, Clause.eqv_refl _⟩
  · exact ⟨stoneIndClause G i j'' j' j,
      stoneIndClause_mem hi1 hin hj''1 hj''m hj'1 hj'm hj1 hjm hn2 hn1,
      stoneIndClause_swap_eqv G i j'' j' j⟩

private def eq46Steps (i i' j' i'' j : Nat) (sideRs : List Nat) (m : Nat) : List SpineStep :=
  (range1 m).map fun j'' =>
    if j'' == j then
      ⟨pLit i'' j'', [rLit j], threeLearnedLeaf i'' j''⟩
    else if j'' == j' || sideRs.contains j'' then
      ⟨pLit i'' j'', [npLit i' j', nrLit j', nrLit j'', npLit i j, rLit j],
        .axiomLeaf (eq46AxClause i i' j' i'' j'' j)⟩
    else
      let base := [npLit i' j', nrLit j', npLit i j, rLit j]
      ⟨pLit i'' j'', base,
        .node (nrLit j'') (base ++ [npLit i'' j''])
          (.axiomLeaf (eq46AxClause i i' j' i'' j'' j)) (threeLearnedLeaf i'' j'')⟩

/-- Construct eq. `(4.6)` derivation (`Lemma 4.13(b)`), including `j'' = j_{ℓ'}` (`[BK14-P2-1]`). -/
def buildEq46 (m i i' j' i'' j : Nat) (sideRs : List Nat) : ResTree :=
  resolveSpine [] (.axiomLeaf (stoneVertexClause m i'')) (eq46Steps i i' j' i'' j sideRs m)

private theorem buildEq46_spec {G : StoneDAG} {m i i' j' i'' j : Nat}
    {sideRs : List Nat} {learned : List Clause} {banned : List Nat}
    (hm2 : 2 ≤ m) (hi1 : 1 ≤ i) (hin : i ≤ G.n)
    (hpred : (i' = G.pred1 i ∧ i'' = G.pred2 i) ∨ (i' = G.pred2 i ∧ i'' = G.pred1 i))
    (hj'1 : 1 ≤ j') (hj'm : j' ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) (hjj' : j ≠ j')
    (hside_ok : ∀ k ∈ sideRs, 1 ≤ k ∧ k ≤ m ∧ k ≠ j)
    (h3'' : IsVertexThreeLearned (stoneClauses G m) learned m i'')
    (hb_p'' : ∀ k, (StoneVar.p i'' k).toNat ∉ banned)
    (hb_r : ∀ k, (StoneVar.r k).toNat ∈ banned → k = j ∨ k = j' ∨ k ∈ sideRs) :
    let t := buildEq46 m i i' j' i'' j sideRs
    t.ValidDeriv .regRTI (stoneClauses G m) learned ∧
    t.IsRegularFrom banned ∧
    Clause.Eqv t.root ([npLit i' j', nrLit j', npLit i j, rLit j] ++ sideRs.map nrLit) ∧
    (∀ v ∈ t.resolvedVars, (∃ k, 1 ≤ k ∧ k ≤ m ∧ v = (StoneVar.p i'' k).toNat) ∨
      (∃ k, 1 ≤ k ∧ k ≤ m ∧ k ≠ j ∧ k ≠ j' ∧ k ∉ sideRs ∧ v = (StoneVar.r k).toNat)) ∧
    t.size ≤ 4 * m + 1 := by
  intro t
  have hi''_le : i'' ≤ G.N := by
    have hp := G.pred_spec i hi1 hin
    rcases hpred with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hp.2.2.2.1
    · exact hp.2.1
  have hi''_1 : 1 ≤ i'' := by
    have hp := G.pred_spec i hi1 hin
    rcases hpred with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · omega
    · omega
  let steps := eq46Steps i i' j' i'' j sideRs m
  have hstep_piv : ∀ (k : Nat), ((if k == j then (⟨pLit i'' k, [rLit j], threeLearnedLeaf i'' k⟩ : SpineStep)
      else if k == j' || sideRs.contains k then
        ⟨pLit i'' k, [npLit i' j', nrLit j', nrLit k, npLit i j, rLit j],
          .axiomLeaf (eq46AxClause i i' j' i'' k j)⟩
      else ⟨pLit i'' k, [npLit i' j', nrLit j', npLit i j, rLit j],
        .node (nrLit k) ([npLit i' j', nrLit j', npLit i j, rLit j] ++ [npLit i'' k])
          (.axiomLeaf (eq46AxClause i i' j' i'' k j)) (threeLearnedLeaf i'' k)⟩) : SpineStep).piv =
      pLit i'' k := fun k => by
        by_cases h1 : k = j
        · rw [ite_true_of (by simp [h1])]
        · rw [ite_false_of (by simp [h1])]
          by_cases h2 : (k == j' || sideRs.contains k) = true
          · rw [ite_true_of h2]
          · rw [ite_false_of h2]
  have hsteps_map : steps.map (·.piv) = (range1 m).map (pLit i'') := by
    dsimp only [steps, eq46Steps]; rw [List.map_map]; apply List.map_congr_left; intro k _
    exact hstep_piv k
  have hnodup : (steps.map (·.piv.var)).Nodup := by
    have hmap : steps.map (·.piv.var) = (range1 m).map (fun k => (StoneVar.p i'' k).toNat) := by
      rw [show steps.map (·.piv.var) = (steps.map (·.piv)).map (·.var) by simp [List.map_map],
        hsteps_map, List.map_map]; rfl
    rw [hmap]
    refine nodup_map_of_inj (fun a b h => ?_) (nodup_map_of_inj (fun a b h => by omega)
      (List.nodup_range))
    have := StoneVar.toNat_inj h; cases this; rfl
  have hL_val : (ResTree.axiomLeaf (stoneVertexClause m i'')).ValidDeriv .regRTI (stoneClauses G m) learned :=
    ⟨stoneVertexClause m i'', stoneVertexClause_mem hi''_1 hi''_le, Clause.eqv_refl _⟩
  have hL_root : Clause.Eqv (ResTree.axiomLeaf (stoneVertexClause m i'')).root ([] ++ steps.map (·.piv)) := by
    rw [List.nil_append, hsteps_map]; exact Clause.eqv_refl _
  have hL_reg : (ResTree.axiomLeaf (stoneVertexClause m i'')).IsRegularFrom (banned ++ steps.map (·.piv.var)) := by
    trivial
  have hR_valid : ∀ st ∈ steps,
      st.tree.ValidDeriv .regRTI (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m i'')).postorderLearned .regRTI learned) ∧
      Clause.Eqv st.tree.root (st.side ++ [st.piv.neg]) := by
    intro st hst
    dsimp only [steps, eq46Steps] at hst; rw [List.mem_map] at hst; obtain ⟨j'', hj'', rfl⟩ := hst
    obtain ⟨hj''1, hj''m⟩ := mem_range1.mp hj''
    dsimp only [ResTree.postorderLearned, ResTree.learnedClauses, List.nil_append]
    by_cases hjj'' : j'' = j
    · subst hjj''; rw [ite_true_of (by simp)]
      refine ⟨threeLearnedLeaf_valid (h3'' j'' hj''1 hj''m), fun l => ?_⟩
      simp [threeLearnedLeaf, learnedVertexClause, ResTree.root, or_comm]
    · rw [ite_false_of (by simp [hjj''])]
      by_cases hside_j : (j'' == j' || sideRs.contains j'') = true
      · rw [ite_true_of hside_j]
        refine ⟨eq46AxClause_mem hi1 hin hpred hj'1 hj'm hj''1 hj''m hj1 hjm hjj' (Ne.symm hjj''),
          fun l => ?_⟩
        dsimp only [ResTree.root, eq46AxClause]; simp only [List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, pLit_neg]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        · rintro ((rfl | rfl | rfl | rfl | rfl) | rfl) <;> simp
      · rw [ite_false_of hside_j]
        have hj''_ne : j'' ≠ j' ∧ j'' ∉ sideRs := by
          simp only [Bool.or_eq_true, beq_iff_eq, contains_true_iff_mem, not_or] at hside_j; exact hside_j
        have hax := eq46AxClause_mem hi1 hin hpred hj'1 hj'm hj''1 hj''m hj1 hjm hjj' (Ne.symm hjj'')
        have h3 := threeLearnedLeaf_valid (mode := .regRTI) (h3'' j'' hj''1 hj''m)
        refine ⟨⟨hax, h3, ?_⟩, Clause.eqv_refl _⟩
        refine ⟨?_, ?_, by dsimp only [ResTree.root, eq46AxClause]; simp,
          by rw [nrLit_neg]; dsimp only [threeLearnedLeaf, learnedVertexClause, ResTree.root]; simp,
          fun l => ?_⟩
        · intro hm; rw [nrLit_neg] at hm; dsimp only [ResTree.root, eq46AxClause] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h | h <;> try (simp [nrLit, npLit, rLit] at h; done)
          have hv := congrArg Lit.var h; dsimp only [rLit, Lit.var] at hv
          exact hjj'' (StoneVar.r.inj (StoneVar.toNat_inj hv))
        · intro hm; dsimp only [threeLearnedLeaf, learnedVertexClause, ResTree.root] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h
          · have hv := congrArg Lit.var h; dsimp only [nrLit, npLit, Lit.var] at hv
            exact absurd hv.symm (pLit_var_ne_rLit_var _ _ _)
          · simp [nrLit, rLit] at h
        · rw [mem_resolventList_iff]
          dsimp only [eq46AxClause, threeLearnedLeaf, learnedVertexClause, ResTree.root]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ((rfl | rfl | rfl | rfl) | rfl)
            · left; exact ⟨Or.inl rfl, by simp [npLit, nrLit]⟩
            · left; exact ⟨Or.inr (Or.inl rfl), fun h => hj''_ne.1 (nrLit_inj.mp h).symm⟩
            · left; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [npLit, nrLit]⟩
            · left; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [rLit, nrLit]⟩
            · right; exact ⟨Or.inl rfl, by rw [nrLit_neg]; simp [npLit, rLit]⟩
          · rintro (⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr rfl
            · exact absurd rfl hne
            · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
            · exact Or.inr rfl
            · rw [nrLit_neg] at hne; exact absurd rfl hne
  have hR_reg : ∀ st ∈ steps, st.tree.IsRegularFrom
      (banned ++ st.piv.var :: ((steps.filter (fun s => s.piv.var != st.piv.var)).map (·.piv.var))) := by
    intro st hst
    dsimp only [steps, eq46Steps] at hst; rw [List.mem_map] at hst; obtain ⟨j'', _, rfl⟩ := hst
    by_cases hjj'' : j'' = j
    · rw [ite_true_of (by simp [hjj''])]; trivial
    · rw [ite_false_of (by simp [hjj''])]
      by_cases hside_j : (j'' == j' || sideRs.contains j'') = true
      · rw [ite_true_of hside_j]; trivial
      · rw [ite_false_of hside_j]
        have hj''_ne : j'' ≠ j' ∧ j'' ∉ sideRs := by
          simp only [Bool.or_eq_true, beq_iff_eq, contains_true_iff_mem, not_or] at hside_j; exact hside_j
        refine ⟨?_, trivial, trivial⟩
        simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, not_or]
        refine ⟨fun hm => ?_, fun hm => ?_, fun ⟨s, hs, hveq⟩ => ?_⟩
        · rcases hb_r j'' hm with rfl | rfl | hmem
          · exact hjj'' rfl
          · exact hj''_ne.1 rfl
          · exact hj''_ne.2 hmem
        · exact pLit_var_ne_rLit_var _ _ _ hm.symm
        · dsimp only [steps, eq46Steps] at hs; rw [List.mem_map] at hs
          obtain ⟨k, _, rfl⟩ := hs.1
          rw [hstep_piv] at hveq
          dsimp only [nrLit, pLit, Lit.var] at hveq; exact pLit_var_ne_rLit_var _ _ _ hveq
  have hi_ne_i'' : i ≠ i'' := by
    have hp := G.pred_spec i hi1 hin
    rcases hpred with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hi'_ne_i'' : i' ≠ i'' := by
    have hp := G.pred_spec i hi1 hin
    rcases hpred with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp.2.2.2.2
    · exact hp.2.2.2.2.symm
  have hsp := resolveSpine_valid_and_regular hL_root hL_val hL_reg hR_valid hR_reg hnodup
    (fun _ _ h => nomatch h)
    (fun st hst s' hs' hmem => by
      dsimp only [steps, eq46Steps] at hst hs'
      obtain ⟨k1, _, rfl⟩ := List.mem_map.mp hst; obtain ⟨k2, _, rfl⟩ := List.mem_map.mp hs'
      rw [hstep_piv] at hmem
      simp only [Clause.vars, List.mem_map] at hmem; obtain ⟨lit, hlit, heqv⟩ := hmem
      by_cases h2j : k2 = j
      · rw [ite_true_of (by simp [h2j])] at hlit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
        subst hlit; exact absurd heqv.symm (pLit_var_ne_rLit_var _ _ _)
      · rw [ite_false_of (by simp [h2j])] at hlit
        by_cases hs2 : (k2 == j' || sideRs.contains k2) = true
        · rw [ite_true_of hs2] at hlit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl | rfl | rfl | rfl
          · dsimp only [npLit, pLit, Lit.var] at heqv
            have := StoneVar.toNat_inj heqv; injection this with h; exact hi'_ne_i'' h
          · exact absurd heqv.symm (pLit_var_ne_rLit_var _ _ _)
          · exact absurd heqv.symm (pLit_var_ne_rLit_var _ _ _)
          · dsimp only [npLit, pLit, Lit.var] at heqv
            have := StoneVar.toNat_inj heqv; injection this with h; exact hi_ne_i'' h
          · exact absurd heqv.symm (pLit_var_ne_rLit_var _ _ _)
        · rw [ite_false_of hs2] at hlit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl | rfl | rfl
          · dsimp only [npLit, pLit, Lit.var] at heqv
            have := StoneVar.toNat_inj heqv; injection this with h; exact hi'_ne_i'' h
          · exact absurd heqv.symm (pLit_var_ne_rLit_var _ _ _)
          · dsimp only [npLit, pLit, Lit.var] at heqv
            have := StoneVar.toNat_inj heqv; injection this with h; exact hi_ne_i'' h
          · exact absurd heqv.symm (pLit_var_ne_rLit_var _ _ _))
    (fun st hst hm => by
      dsimp only [steps, eq46Steps] at hst; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hst
      rw [hstep_piv] at hm; exact hb_p'' k hm)
  refine ⟨hsp.1, hsp.2.1, Clause.eqv_trans (resolveSpine_root [] _ steps hL_root) ?_, ?_, ?_⟩
  · intro l
    simp only [List.nil_append, List.mem_flatMap, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨st, hst, hl⟩
      dsimp only [steps, eq46Steps] at hst; rw [List.mem_map] at hst; obtain ⟨j'', _, rfl⟩ := hst
      by_cases hjj'' : j'' = j
      · rw [ite_true_of (by simp [hjj''])] at hl; simp at hl; exact Or.inl (Or.inr (Or.inr (Or.inr hl)))
      · rw [ite_false_of (by simp [hjj''])] at hl
        by_cases hs2 : (j'' == j' || sideRs.contains j'') = true
        · rw [ite_true_of hs2] at hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · simp only [Bool.or_eq_true, beq_iff_eq, contains_true_iff_mem] at hs2
            rcases hs2 with rfl | hsr
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr ⟨j'', hsr, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
        · rw [ite_false_of hs2] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          exact Or.inl hl
    · let j0 := if j = 1 then 2 else 1
      have hj0 : 1 ≤ j0 ∧ j0 ≤ m ∧ j0 ≠ j := by dsimp only [j0]; split <;> omega
      have hj0_side : ∀ lit ∈ [npLit i' j', nrLit j', npLit i j], ∃ st ∈ steps, lit ∈ st.side := by
        intro lit hlit
        refine ⟨_, List.mem_map.mpr ⟨j0, mem_range1.mpr ⟨hj0.1, hj0.2.1⟩, rfl⟩, ?_⟩
        rw [ite_false_of (by simp [hj0.2.2])]
        by_cases hs2 : (j0 == j' || sideRs.contains j0) = true
        · rw [ite_true_of hs2]; simp at hlit ⊢; rcases hlit with rfl | rfl | rfl <;> simp
        · rw [ite_false_of hs2]; simp at hlit ⊢; rcases hlit with rfl | rfl | rfl <;> simp
      rintro ((rfl | rfl | rfl | rfl) | ⟨k, hk, rfl⟩)
      · exact hj0_side _ (by simp)
      · exact hj0_side _ (by simp)
      · exact hj0_side _ (by simp)
      · exact ⟨_, List.mem_map.mpr ⟨j, mem_range1.mpr ⟨hj1, hjm⟩, rfl⟩, by simp⟩
      · have hko := hside_ok k hk
        refine ⟨_, List.mem_map.mpr ⟨k, mem_range1.mpr ⟨hko.1, hko.2.1⟩, rfl⟩, ?_⟩
        rw [ite_false_of (by simp [hko.2.2]), ite_true_of (by simp [hk])]; simp
  · intro v hv
    rcases resolveSpine_resolvedVars [] _ steps v hv with hvL | ⟨st, hst, hvpiv | hvtree⟩
    · simp [ResTree.resolvedVars] at hvL
    · dsimp only [steps, eq46Steps] at hst; rw [List.mem_map] at hst; obtain ⟨k, hk, rfl⟩ := hst
      obtain ⟨hk1, hkm⟩ := mem_range1.mp hk; rw [hstep_piv] at hvpiv; left; exact ⟨k, hk1, hkm, hvpiv⟩
    · dsimp only [steps, eq46Steps] at hst; rw [List.mem_map] at hst; obtain ⟨k, hk, rfl⟩ := hst
      obtain ⟨hk1, hkm⟩ := mem_range1.mp hk
      by_cases hkj : k = j
      · rw [ite_true_of (by simp [hkj])] at hvtree; simp [threeLearnedLeaf, ResTree.resolvedVars] at hvtree
      · rw [ite_false_of (by simp [hkj])] at hvtree
        by_cases hs2 : (k == j' || sideRs.contains k) = true
        · rw [ite_true_of hs2] at hvtree; simp [ResTree.resolvedVars] at hvtree
        · rw [ite_false_of hs2] at hvtree; simp [ResTree.resolvedVars, threeLearnedLeaf] at hvtree
          have hne2 : k ≠ j' ∧ k ∉ sideRs := by
            simp only [Bool.or_eq_true, beq_iff_eq, contains_true_iff_mem, not_or] at hs2; exact hs2
          exact Or.inr ⟨k, hk1, hkm, hkj, hne2.1, hne2.2, hvtree⟩
  · dsimp only [t, buildEq46]; rw [resolveSpine_size]
    have hsum_gen : ∀ ss : List SpineStep, (∀ s ∈ ss, s.tree.size + 1 ≤ 4) →
        (ss.map (fun s => s.tree.size + 1)).sum ≤ 4 * ss.length := by
      intro ss hss
      induction ss with
      | nil => simp
      | cons s ss ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hss s (List.mem_cons_self ..); have := ih (fun x hx => hss x (List.mem_cons_of_mem _ hx)); omega
    have hsum : (steps.map (fun s => s.tree.size + 1)).sum ≤ 4 * steps.length := by
      apply hsum_gen; intro s hs; dsimp only [steps, eq46Steps] at hs; rw [List.mem_map] at hs
      obtain ⟨k, _, rfl⟩ := hs
      by_cases hkj : k = j
      · rw [ite_true_of (by simp [hkj])]; simp [threeLearnedLeaf, ResTree.size]
      · rw [ite_false_of (by simp [hkj])]
        by_cases hs2 : (k == j' || sideRs.contains k) = true
        · rw [ite_true_of hs2]; simp [ResTree.size]
        · rw [ite_false_of hs2]; simp [ResTree.size, threeLearnedLeaf]
    have hlen : steps.length = m := by dsimp only [steps, eq46Steps]; simp [length_range1]
    have : (ResTree.axiomLeaf (stoneVertexClause m i'')).size = 1 := rfl
    dsimp only [steps] at hsum hlen; rw [hlen] at hsum; omega

private theorem subGraphB_one_split {G : StoneDAG} {uc : UClause} (hs : uc.IsSorted)
    (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n) {t ℓ' : Nat}
    (ht : t < uc.length) (htB : inB G uc t = true)
    (hpred : (findVertexIdx uc (G.pred1 uc[t]!.1) = some ℓ' ∧ findVertexIdx uc (G.pred2 uc[t]!.1) = none) ∨
      (findVertexIdx uc (G.pred2 uc[t]!.1) = some ℓ' ∧ findVertexIdx uc (G.pred1 uc[t]!.1) = none)) :
    let bp' := inBPlus G uc ℓ'
    let s' := repIdx uc ℓ'
    t < ℓ' ∧ ℓ' < uc.length ∧
    Clause.Eqv (cClause G uc t)
      ([npLit uc[t]!.1 uc[t]!.2, npLit uc[ℓ']!.1 uc[ℓ']!.2] ++ if bp' then [] else cClause G uc s') ∧
    Clause.Eqv (eClause G uc t) (if bp' then [nrLit uc[ℓ']!.2] else eClause G uc s') := by
  intro bp' s'
  have hnb := (inB_props htB).2.1
  have hmb : maxBypasserIdx uc t = none := by
    dsimp only [isBypassed] at hnb; cases h : maxBypasserIdx uc t <;> simp_all
  have ht_dom := hdom uc[t]! (by rw [getElem!_pos uc t ht]; exact List.getElem_mem ht)
  have hGp := G.pred_spec uc[t]!.1 ht_dom.1 ht_dom.2
  have hf'_eq : findVertexIdx uc uc[ℓ']!.1 = some ℓ' ∧ ℓ' < uc.length ∧
      (uc[ℓ']!.1 = G.pred1 uc[t]!.1 ∨ uc[ℓ']!.1 = G.pred2 uc[t]!.1) := by
    rcases hpred with ⟨h1, _⟩ | ⟨h2, _⟩
    · have sp := findVertexIdx_spec h1
      exact ⟨by rw [sp.2]; exact h1, sp.1, Or.inl sp.2⟩
    · have sp := findVertexIdx_spec h2
      exact ⟨by rw [sp.2]; exact h2, sp.1, Or.inr sp.2⟩
  have h'_lt := hf'_eq.2.1
  have ht_lt' : t < ℓ' := by
    rcases Nat.lt_trichotomy t ℓ' with h | rfl | h
    · exact h
    · rcases hf'_eq.2.2 with heq | heq <;> omega
    · have := hs ℓ' t h ht; rcases hf'_eq.2.2 with heq | heq <;> omega
  have hdir_t : directSupportBIdxs G uc t t = [ℓ'] := by
    dsimp only [directSupportBIdxs]; rw [dite_eq_left ht, ite_false_of (by simp), hmb]
    rcases hpred with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> rw [h1, h2] <;> rfl
  have hmem' : ℓ' ∈ subGraphBFast G uc t :=
    subGraphBFast_closed hs hdom (subGraphBFast_self ht) (by rw [hdir_t]; exact List.mem_cons_self ..)
  have hlift : bp' = false → ∀ z ∈ subGraphBFast G uc ℓ', z ∈ subGraphBFast G uc t := by
    intro hnf
    have hnaB : inB G uc ℓ' = false := by
      dsimp only [bp', inBPlus] at hnf; cases h : inB G uc ℓ' <;> simp_all
    apply subGraphBFast_ind hs hdom _ hmem'
    intro x y hxa hxt hy
    have hle := (subGraphBFast_lt hs hdom h'_lt hxa).1
    have hxu := (subGraphBFast_lt hs hdom h'_lt hxa).2
    have hdir_x : y ∈ directSupportBIdxs G uc t x := by
      dsimp only [directSupportBIdxs] at hy ⊢; rw [dite_eq_left hxu] at hy ⊢
      have hstop : (x ≠ ℓ' && inB G uc x) = (x ≠ t && inB G uc x) := by
        by_cases hx' : x = ℓ'
        · subst hx'; simp [hnaB, show x ≠ t by omega]
        · simp [hx', show x ≠ t by omega]
      rw [← hstop]; exact hy
    exact subGraphBFast_closed hs hdom hxt hdir_x
  have hsplit : ∀ z ∈ subGraphBFast G uc t,
      z = t ∨ z = ℓ' ∨ (bp' = false ∧ z ∈ subGraphBFast G uc ℓ') := by
    apply subGraphBFast_ind hs hdom
      (fun z => z = t ∨ z = ℓ' ∨ (bp' = false ∧ z ∈ subGraphBFast G uc ℓ')) (Or.inl rfl)
    intro x y hxS hxP hy
    have hx_le := (subGraphBFast_lt hs hdom ht hxS).2
    rcases hxP with rfl | h1 | ⟨hbp, hx'⟩
    · rw [hdir_t] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; exact Or.inr (Or.inl hy)
    · rw [h1] at hy
      by_cases hbp : bp' = true
      · exfalso; dsimp only [bp', inBPlus] at hbp; dsimp only [directSupportBIdxs] at hy
        rw [dite_eq_left h'_lt] at hy
        by_cases hiB : inB G uc ℓ' = true
        · rw [ite_true_of (by simp [hiB, show ℓ' ≠ t by omega])] at hy; simp at hy
        · have hiBf : inB G uc ℓ' = false := by cases h : inB G uc ℓ' <;> simp_all
          rw [hiBf, Bool.false_or] at hbp; rw [ite_false_of (by simp [hiBf])] at hy
          cases hmb' : maxBypasserIdx uc ℓ' with
          | none => rw [hmb'] at hbp; contradiction
          | some mb => rw [hmb'] at hbp hy; dsimp only at hy; rw [ite_true_of hbp] at hy; simp at hy
      · have hnf : bp' = false := by cases h : bp' <;> simp_all
        have hnaB : inB G uc ℓ' = false := by
          dsimp only [bp', inBPlus] at hnf; cases h : inB G uc ℓ' <;> simp_all
        have hy' : y ∈ directSupportBIdxs G uc ℓ' ℓ' := by
          dsimp only [directSupportBIdxs] at hy ⊢; rw [dite_eq_left h'_lt] at hy ⊢
          rw [ite_false_of (by simp [hnaB])] at hy; simp at hy ⊢; exact hy
        exact Or.inr (Or.inr ⟨hnf, subGraphBFast_closed hs hdom (subGraphBFast_self h'_lt) hy'⟩)
    · have hnaB : inB G uc ℓ' = false := by
        dsimp only [bp', inBPlus] at hbp; cases h : inB G uc ℓ' <;> simp_all
      have hx_gt := (subGraphBFast_lt hs hdom h'_lt hx').1
      have hy' : y ∈ directSupportBIdxs G uc ℓ' x := by
        dsimp only [directSupportBIdxs] at hy ⊢; rw [dite_eq_left hx_le] at hy ⊢
        have hstop : (x ≠ t && inB G uc x) = (x ≠ ℓ' && inB G uc x) := by
          have hxt : x ≠ t := by omega
          by_cases hxℓ : x = ℓ'
          · subst hxℓ; simp [hnaB, hxt]
          · simp [hxℓ, hxt]
        rw [← hstop]; exact hy
      exact Or.inr (Or.inr ⟨hbp, subGraphBFast_closed hs hdom hx' hy'⟩)
  have hce_rep : bp' = false →
      Clause.Eqv (cClause G uc ℓ') (cClause G uc s') ∧ Clause.Eqv (eClause G uc ℓ') (eClause G uc s') :=
    fun hnf => by
      dsimp only [s', repIdx]
      cases hmb' : maxBypasserIdx uc ℓ' with
      | none => exact ⟨Clause.eqv_refl _, Clause.eqv_refl _⟩
      | some _ => exact c_e_clause_bypassed_eqv hs hdom h'_lt hnf hmb'
  have hsplit_eq : ∀ {l : Lit} {k : Nat} (hk : k < uc.length),
      (l ∈ cClause G uc k ↔ ∃ z ∈ subGraphBFast G uc k, z < uc.length ∧
        (isBypassed uc k && (z == k)) = false ∧ l = npLit uc[z]!.1 uc[z]!.2) ∧
      (l ∈ eClause G uc k ↔ ∃ z ∈ subGraphBFast G uc k, z < uc.length ∧
        inBPlus G uc z = true ∧ (inB G uc k && (z == k)) = false ∧ l = nrLit uc[z]!.2) := by
    intro l k _; refine ⟨?_, ?_⟩
    · dsimp only [cClause]; simp only [List.mem_map, List.mem_filter, List.mem_range,
        Bool.and_eq_true, Bool.not_eq_true', contains_true_iff_mem]
      exact ⟨fun ⟨z, ⟨hzr, hzs, hnot⟩, hzeq⟩ => ⟨z, hzs, hzr, hnot, hzeq.symm⟩,
        fun ⟨z, hzs, hzr, hnot, heq⟩ => ⟨z, ⟨hzr, hzs, hnot⟩, heq.symm⟩⟩
    · dsimp only [eClause]; simp only [List.mem_map, List.mem_filter, List.mem_range,
        Bool.and_eq_true, Bool.not_eq_true', contains_true_iff_mem]
      exact ⟨fun ⟨z, ⟨hzr, ⟨hzs, hzb⟩, hnot⟩, hzeq⟩ => ⟨z, hzs, hzr, hzb, hnot, hzeq.symm⟩,
        fun ⟨z, hzs, hzr, hzb, hnot, heq⟩ => ⟨z, ⟨hzr, ⟨hzs, hzb⟩, hnot⟩, heq.symm⟩⟩
  refine ⟨ht_lt', h'_lt, fun l => ?_, fun l => ?_⟩
  · rw [(hsplit_eq ht).1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨z, hzS, hz_lt, _, rfl⟩
      rcases hsplit z hzS with rfl | rfl | ⟨hnf, hz'⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · by_cases h : z = ℓ'
        · subst h; exact Or.inl (Or.inr rfl)
        · have hcz := (hsplit_eq h'_lt).1.mpr
            ⟨z, hz', hz_lt, by cases h' : isBypassed uc ℓ' <;> simp [h], rfl⟩
          exact Or.inr (by rw [ite_false_of (by simp [hnf])]; exact (hce_rep hnf).1 _ |>.mp hcz)
    · rintro ((rfl | rfl) | hsm)
      · exact ⟨t, subGraphBFast_self ht, ht, by simp [hnb], rfl⟩
      · exact ⟨ℓ', hmem', h'_lt, by simp [show ℓ' ≠ t by omega], rfl⟩
      · by_cases hbp : bp' = true
        · rw [ite_true_of hbp] at hsm; simp at hsm
        · have hnf : bp' = false := by cases h : bp' <;> simp_all
          rw [ite_false_of (by simp [hnf])] at hsm
          obtain ⟨z, hz, hz_lt, _, rfl⟩ := (hsplit_eq h'_lt).1.mp (((hce_rep hnf).1 l).mpr hsm)
          exact ⟨z, hlift hnf z hz, hz_lt,
            by have := (subGraphBFast_lt hs hdom h'_lt hz).1; simp [show z ≠ t by omega], rfl⟩
  · rw [(hsplit_eq ht).2]
    constructor
    · rintro ⟨z, hzS, hz_lt, hzb, hnt, rfl⟩
      rcases hsplit z hzS with hzt | rfl | ⟨hnf, hz'⟩
      · exfalso; rw [hzt, htB] at hnt; simp at hnt
      · by_cases hbp : bp' = true
        · rw [ite_true_of hbp]; exact List.mem_cons_self ..
        · have hnf : bp' = false := by cases h : bp' <;> simp_all
          dsimp only [bp'] at hnf; rw [hnf] at hzb; contradiction
      · rw [ite_false_of (by simp [hnf])]
        have hniB : inB G uc ℓ' = false := by
          dsimp only [bp', inBPlus] at hnf; cases h : inB G uc ℓ' <;> simp_all
        exact (hce_rep hnf).2 _ |>.mp ((hsplit_eq h'_lt).2.mpr ⟨z, hz', hz_lt, hzb, by simp [hniB], rfl⟩)
    · intro h
      by_cases hbp : bp' = true
      · rw [ite_true_of hbp] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h
        exact ⟨ℓ', hmem', h'_lt, hbp, by simp [htB, show ℓ' ≠ t by omega], rfl⟩
      · have hnf : bp' = false := by cases h' : bp' <;> simp_all
        rw [ite_false_of (by simp [hnf])] at h
        obtain ⟨z, hz, hz_lt, hzb, _, rfl⟩ := (hsplit_eq h'_lt).2.mp (((hce_rep hnf).2 l).mpr h)
        have := (subGraphBFast_lt hs hdom h'_lt hz).1
        exact ⟨z, hlift hnf z hz, hz_lt, hzb, by simp [htB, show z ≠ t by omega], rfl⟩

private def b1PredInfo (G : StoneDAG) (uc : UClause) (t : Nat) : Option (Nat × Nat × Nat) :=
  let i := uc[t]!.1
  match findVertexIdx uc (G.pred1 i), findVertexIdx uc (G.pred2 i) with
  | some ℓ', none => some (ℓ', G.pred1 i, G.pred2 i)
  | none, some ℓ' => some (ℓ', G.pred2 i, G.pred1 i)
  | _, _ => none

/-- Construct `regRTI` side derivation `L_{t_q}` (`Lemma 4.13(b)`) for `i_{t_q} ∈ B_1 ∪ {1}` (`q = r, 1 ∉ B`). -/
def buildB1SideTree (G : StoneDAG) (m : Nat) (uc : UClause)
    (t : Nat) (pref : List Nat) (isLast : Bool) (D : List DAGNode) (idxOf : Nat → Nat) : ResTree :=
  if isLast && !inB G uc 0 then
    dagToRegRTI D (idxOf t)
  else
    let i := uc[t]!.1
    let j := uc[t]!.2
    let sideRs := pref.map fun q => uc[q]!.2
    match b1PredInfo G uc t with
    | none => .axiomLeaf []
    | some (ℓ', i', i'') =>
      let eq := buildEq46 m i i' uc[ℓ']!.2 i'' j sideRs
      if inBPlus G uc ℓ' then eq
      else .node (nrLit uc[ℓ']!.2) (cClause G uc t ++ fClause G uc pref isLast ++ [rLit j])
        eq (dagToRegRTI D (idxOf (repIdx uc ℓ')))

private theorem buildB1SideTree_spec {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat} {learned : List Clause}
    {D : List DAGNode} {idxOf : Nat → Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (hne : uc ≠ [])
    (hno : chooseNextVertex G m L uc = none) (hm2 : 2 ≤ m)
    (hmatch : MapMatchesLearned G m learned L)
    (hD_len : D.length ≤ 3 * uc.length) (hD_wf : DAGWellFormed D)
    (hD_val : DAGValid (stoneClauses G m) [] D)
    (hD_nodes : ∀ ℓ, ℓ < uc.length → inBPlus G uc ℓ = false →
      idxOf ℓ < D.length ∧
      Clause.Eqv (dagClause D (idxOf ℓ)) (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) ∧
      dagHeight D (idxOf ℓ) ≤ 2 * (uc.length - 1 - ℓ) ∧
      DAGIsRegularFrom D (idxOf ℓ) [] ∧
      ∀ v ∈ dagResolvedVars D (idxOf ℓ), ∃ x, repIdx uc ℓ < x ∧ x < uc.length ∧
        isBypassed uc x = false ∧ inBPlus G uc x = false ∧ v = (StoneVar.r uc[x]!.2).toNat)
    {t : Nat} (ht_mem : t ∈ tIndices G uc) (ht_b2 : inB2 G uc t = false)
    {pref : List Nat} {isLast : Bool}
    (hpref : ∀ q ∈ pref, t < q ∧ inB G uc q = true)
    (hisLast : t = 0 ↔ isLast = true)
    (hpref_e : ∀ {l}, l ∈ eClause G uc t → l ∈ fClause G uc pref isLast)
    (h0_inBP : isLast = true → inB G uc 0 = false → inBPlus G uc 0 = false)
    {banned : List Nat}
    (hb_no_pred : ∀ p k, IsVertex3 L m G p → p ∉ poolDoms → (StoneVar.p p k).toNat ∉ banned)
    (hb_r : ∀ k, (StoneVar.r k).toNat ∈ banned → k = uc[t]!.2 ∨ ∃ q ∈ pref, k = uc[q]!.2) :
    let res := buildB1SideTree G m uc t pref isLast D idxOf
    res.ValidDeriv .regRTI (stoneClauses G m) learned ∧
    res.IsRegularFrom banned ∧
    Clause.Eqv res.root (cClause G uc t ++ fClause G uc pref isLast ++ [rLit uc[t]!.2]) ∧
    res.size ≤ 12 * G.n * G.n + 4 * m + 3 := by
  intro res
  have hwf' := hwf; dsimp only [WellFormedUnfinished] at hwf'; rw [ite_false_of hne] at hwf'
  obtain ⟨hs, h0, hmax, hst, _, _, _, _⟩ := hwf'
  have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp; rw [← hkeq, ← getElem!_pos uc k hk]
    have := UClause.idx_lt_vertex hs (fun _ => by omega) hk; have := UClause.le_maxDom hs hk; omega
  have huc_len_le : uc.length ≤ G.n := by
    have := UClause.length_le_maxDom hs (fun _ => by omega); omega
  have hD_val_mono : ∀ l0 : List Clause, DAGValid (stoneClauses G m) l0 D := fun l0 u hu => by
    have hv := hD_val u hu
    cases hn : D[u] with
    | axiomLeaf _ => rw [hn] at hv; exact hv
    | lemmaLeaf _ => rw [hn] at hv; exact Or.inl (hv.resolve_right (fun ⟨_, h, _⟩ => nomatch h))
    | node _ _ _ _ => rw [hn] at hv; exact hv
  have hnb_of_nbp : ∀ {z}, inBPlus G uc z = false → inB G uc z = false := fun {z} h => by
    dsimp only [inBPlus] at h; cases h' : inB G uc z <;> simp_all
  have ht_lt := (mem_tIndices_iff.mp ht_mem).1
  dsimp only [res, buildB1SideTree]
  by_cases hcase0 : (isLast && !inB G uc 0) = true
  · rw [ite_true_of hcase0]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcase0
    obtain ⟨rfl⟩ := hisLast.mpr hcase0.1
    have hnbp0 := h0_inBP hcase0.1 hcase0.2
    have h0D := hD_nodes 0 ht_lt hnbp0
    have hr0 := repIdx_props ht_lt hnbp0
    have hreg0 : DAGIsRegularFrom D (idxOf 0) banned := by
      apply dagIsRegularFrom_of_disjoint hD_wf _ h0D.2.2.2.1
      intro v hv hm
      obtain ⟨x, hx0, hx_lt, hx_nb, hx_nbp, rfl⟩ := h0D.2.2.2.2 v hv
      rcases hb_r uc[x]!.2 hm with heq | ⟨q, hq, heq⟩
      · have hne_s := nonBypassed_stone_ne_gt hr0.2.2.1 hr0.2.1 hx0 hx_lt
        rw [hr0.2.2.2.2] at hne_s; exact hne_s heq
      · exact nonBypassed_ne_inB hx_lt hx_nb (hnb_of_nbp hx_nbp) (hpref q hq).2 heq
    have hd := dagToRegRTI_valid hD_wf (hD_val_mono learned) h0D.1 banned hreg0
    have hf_eq : fClause G uc pref true = eClause G uc 0 := by
      dsimp only [fClause]; rw [ite_true_of (by simp [hcase0.2])]
    refine ⟨hd.1, hd.2.1, ?_, ?_⟩
    · rw [hcase0.1, hf_eq, hd.2.2.1]; exact h0D.2.1
    · have hh0 : dagHeight D (idxOf 0) ≤ 2 * uc.length := by have := h0D.2.2.1; omega
      have hsz := hd.2.2.2.2
      have hsz' : 2 * D.length * dagHeight D (idxOf 0) ≤ 12 * G.n * G.n := by
        calc 2 * D.length * dagHeight D (idxOf 0)
          _ ≤ 2 * (3 * uc.length) * (2 * uc.length) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hD_len) hh0
          _ = 12 * uc.length * uc.length := by
            rw [← Nat.mul_assoc 2 3, show 2 * 3 = 6 from rfl, ← Nat.mul_assoc (6 * uc.length) 2 uc.length,
              Nat.mul_right_comm 6 uc.length 2, show 6 * 2 = 12 from rfl]
          _ ≤ 12 * G.n * G.n := Nat.mul_le_mul (Nat.mul_le_mul_left 12 huc_len_le) huc_len_le
      exact Nat.le_trans hsz (Nat.le_trans (Nat.add_le_add_right hsz' 1) (by omega))
  · rw [ite_false_of hcase0]
    have htB : inB G uc t = true := by
      by_cases hb : inB G uc t = true
      · exact hb
      · exfalso; have htb : inB G uc t = false := by cases h : inB G uc t <;> simp_all
        rcases (mem_tIndices_iff.mp ht_mem).2 with h | rfl
        · rw [h] at htb; contradiction
        · have his := hisLast.mp rfl; rw [his, htb] at hcase0; simp at hcase0
    have hnb := (inB_props htB).2.1
    have ht_mem' : uc[t]! ∈ uc := by rw [getElem!_pos uc t ht_lt]; exact List.getElem_mem ht_lt
    have ht_j := hst uc[t]! ht_mem'
    have ht_i1 : 1 ≤ uc[t]!.1 := by have := UClause.idx_lt_vertex hs (fun _ => by omega) ht_lt; omega
    have ht_in : uc[t]!.1 ≤ G.n := by have := UClause.le_maxDom hs ht_lt; omega
    have hGp := G.pred_spec uc[t]!.1 ht_i1 ht_in
    have hmatch_pred : (∃ ℓ', findVertexIdx uc (G.pred1 uc[t]!.1) = some ℓ' ∧
        findVertexIdx uc (G.pred2 uc[t]!.1) = none) ∨
        (∃ ℓ', findVertexIdx uc (G.pred2 uc[t]!.1) = some ℓ' ∧
        findVertexIdx uc (G.pred1 uc[t]!.1) = none) := by
      have htB0 := htB; dsimp only [inB] at htB0; dsimp only [inB2] at ht_b2
      cases h1 : findVertexIdx uc (G.pred1 uc[t]!.1) with
      | some a => cases h2 : findVertexIdx uc (G.pred2 uc[t]!.1) with
        | some b => rw [h1, h2] at htB0; simp at htB0
        | none => exact Or.inl ⟨a, rfl, rfl⟩
      | none => cases h2 : findVertexIdx uc (G.pred2 uc[t]!.1) with
        | some b => exact Or.inr ⟨b, rfl, rfl⟩
        | none => rw [htB, h1, h2] at ht_b2; simp at ht_b2
    have hinfo : ∃ ℓ' i' i'', b1PredInfo G uc t = some (ℓ', i', i'') ∧
        ((i' = G.pred1 uc[t]!.1 ∧ i'' = G.pred2 uc[t]!.1) ∨
         (i' = G.pred2 uc[t]!.1 ∧ i'' = G.pred1 uc[t]!.1)) ∧
        ((findVertexIdx uc (G.pred1 uc[t]!.1) = some ℓ' ∧
          findVertexIdx uc (G.pred2 uc[t]!.1) = none) ∨
         (findVertexIdx uc (G.pred2 uc[t]!.1) = some ℓ' ∧
          findVertexIdx uc (G.pred1 uc[t]!.1) = none)) ∧
        findVertexIdx uc i' = some ℓ' ∧
        findVertexIdx uc i'' = none ∧ i'' ∈ [G.pred1 uc[t]!.1, G.pred2 uc[t]!.1] := by
      rcases hmatch_pred with ⟨ℓ', h1, h2⟩ | ⟨ℓ', h2, h1⟩
      · exact ⟨ℓ', G.pred1 uc[t]!.1, G.pred2 uc[t]!.1,
          by dsimp only [b1PredInfo]; rw [h1, h2], Or.inl ⟨rfl, rfl⟩, Or.inl ⟨h1, h2⟩, h1, h2, by simp⟩
      · exact ⟨ℓ', G.pred2 uc[t]!.1, G.pred1 uc[t]!.1,
          by dsimp only [b1PredInfo]; rw [h1, h2], Or.inr ⟨rfl, rfl⟩, Or.inr ⟨h2, h1⟩, h2, h1, by simp⟩
    obtain ⟨ℓ', i', i'', hb1_eq, hpred_lr, hpred_split, hfi', hi''_none, hi''_mem⟩ := hinfo
    rw [hb1_eq]; dsimp only
    let i := uc[t]!.1; let j := uc[t]!.2
    let sideRs := pref.map fun q => uc[q]!.2
    have hsp_one := subGraphB_one_split hs huc_dom ht_lt htB hpred_split
    have h'_lt := hsp_one.2.1
    have h'_dom_eq : uc[ℓ']!.1 = i' := (findVertexIdx_spec hfi').2
    let j' := uc[ℓ']!.2
    have hj'_mem : uc[ℓ']! ∈ uc := by rw [getElem!_pos uc ℓ' h'_lt]; exact List.getElem_mem h'_lt
    have h'_j := hst uc[ℓ']! hj'_mem
    have hjj' : j ≠ j' := (nonBypassed_stone_ne_gt hnb ht_lt hsp_one.1 h'_lt).symm
    have hside_ok : ∀ k ∈ sideRs, 1 ≤ k ∧ k ≤ m ∧ k ≠ j := fun k hk => by
      rw [List.mem_map] at hk; obtain ⟨q, hq, rfl⟩ := hk
      have ⟨hq_lt, hqB⟩ := hpref q hq
      have hq_lt_u := (inB_props hqB).1
      have hq_mem : uc[q]! ∈ uc := by rw [getElem!_pos uc q hq_lt_u]; exact List.getElem_mem hq_lt_u
      have hq_j := hst uc[q]! hq_mem
      exact ⟨hq_j.1, hq_j.2, nonBypassed_stone_ne_gt hnb ht_lt hq_lt hq_lt_u⟩
    obtain ⟨h3'', hnp''⟩ := nonExtendible_pred_isVertex3 hwf hne hno ht_lt hnb hi''_mem hi''_none
    have hi''_1 : 1 ≤ i'' := by rcases hpred_lr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hi''_le : i'' ≤ G.N := by
      rcases hpred_lr with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hGp.2.2.2.1
      · exact hGp.2.1
    have h3''_l := hmatch.isVertex3Learned hi''_1 h3'' hi''_le
    let banned' := (StoneVar.r j').toNat :: banned
    have hb_p'' : ∀ k, (StoneVar.p i'' k).toNat ∉ banned' := fun k hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · exact pLit_var_ne_rLit_var _ _ _ heq
      · exact hb_no_pred _ k h3'' hnp'' hm'
    have hb_r' : ∀ k, (StoneVar.r k).toNat ∈ banned' → k = j ∨ k = j' ∨ k ∈ sideRs := fun k hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · exact Or.inr (Or.inl (StoneVar.r.inj (StoneVar.toNat_inj heq)))
      · rcases hb_r k hm' with rfl | ⟨q, hq, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have heq46 := buildEq46_spec hm2 ht_i1 ht_in hpred_lr h'_j.1 h'_j.2 ht_j.1 ht_j.2 hjj' hside_ok
      h3''_l hb_p'' hb_r'
    have hf_eq : fClause G uc pref isLast = sideRs.map nrLit := by
      dsimp only [fClause, sideRs]; rw [ite_false_of hcase0, List.map_map]; rfl
    by_cases hbp' : inBPlus G uc ℓ' = true
    · rw [ite_true_of hbp']
      have heqv_c := hsp_one.2.2.1; have heqv_e := hsp_one.2.2.2
      rw [ite_true_of hbp'] at heqv_c heqv_e
      have hnr_j'_mem : nrLit j' ∈ sideRs.map nrLit := by
        rw [← hf_eq]; exact hpref_e ((heqv_e _).mpr (List.mem_cons_self ..))
      refine ⟨heq46.1, heq46.2.1.mono (fun _ h => List.mem_cons_of_mem _ h), ?_, ?_⟩
      · intro l
        have hl_eq := heq46.2.2.1 l; have hcl := heqv_c l
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl_eq hcl ⊢
        rw [hf_eq]
        constructor
        · intro hl
          rcases hl_eq.mp hl with (rfl | rfl | rfl | rfl) | hsr
          · exact Or.inl (Or.inl (hcl.mpr (Or.inr (congrArg (fun k => npLit k j') h'_dom_eq.symm))))
          · exact Or.inl (Or.inr hnr_j'_mem)
          · exact Or.inl (Or.inl (hcl.mpr (Or.inl rfl)))
          · exact Or.inr rfl
          · exact Or.inl (Or.inr hsr)
        · rintro ((hc | hs') | rfl)
          · rcases hcl.mp hc with rfl | rfl
            · exact hl_eq.mpr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
            · exact hl_eq.mpr (Or.inl (Or.inl (congrArg (fun k => npLit k j') h'_dom_eq)))
          · exact hl_eq.mpr (Or.inr hs')
          · exact hl_eq.mpr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · have hsz := heq46.2.2.2.2; dsimp only [sideRs] at hsz; omega
    · have hbp'_f : inBPlus G uc ℓ' = false := by cases h : inBPlus G uc ℓ' <;> simp_all
      rw [ite_false_of (by simp [hbp'_f])]
      let s' := repIdx uc ℓ'
      have hs'_p := repIdx_props h'_lt hbp'_f
      have hs'D := hD_nodes s' hs'_p.2.1 hs'_p.2.2.2.1
      have hs'_self_le : s' ≤ repIdx uc s' := (repIdx_props hs'_p.2.1 hs'_p.2.2.2.1).1
      have hreg_sub : DAGIsRegularFrom D (idxOf s') banned' := by
        apply dagIsRegularFrom_of_disjoint hD_wf _ hs'D.2.2.2.1
        intro v hv hm
        obtain ⟨x, hx_gt, hx_lt, hx_nb, hx_nbp, rfl⟩ := hs'D.2.2.2.2 v hv
        rcases List.mem_cons.mp hm with heq | hm'
        · have hx_gt' : s' < x := Nat.lt_of_le_of_lt hs'_self_le hx_gt
          have hne := nonBypassed_stone_ne_gt hs'_p.2.2.1 hs'_p.2.1 hx_gt' hx_lt
          rw [hs'_p.2.2.2.2] at hne; exact hne.symm (StoneVar.r.inj (StoneVar.toNat_inj heq)).symm
        · rcases hb_r uc[x]!.2 hm' with heq | ⟨q, hq, heq⟩
          · exact nonBypassed_ne_inB hx_lt hx_nb (hnb_of_nbp hx_nbp) htB heq
          · exact nonBypassed_ne_inB hx_lt hx_nb (hnb_of_nbp hx_nbp) (hpref q hq).2 heq
      have hd_sub := dagToRegRTI_valid hD_wf
        (hD_val_mono ((buildEq46 m i i' j' i'' j sideRs).postorderLearned .regRTI learned))
        hs'D.1 banned' hreg_sub
      have hpiv_nb : (nrLit j').var ∉ banned := fun hm => by
        rcases hb_r j' hm with heq | ⟨q, hq, heq⟩
        · exact hjj' heq.symm
        · have hne := nonBypassed_ne_inB hs'_p.2.1 hs'_p.2.2.1
            (hnb_of_nbp hs'_p.2.2.2.1) (hpref q hq).2
          rw [hs'_p.2.2.2.2] at hne; exact hne heq
      have heqv_c := hsp_one.2.2.1; have heqv_e := hsp_one.2.2.2
      rw [ite_false_of (by simp [hbp'_f])] at heqv_c heqv_e
      have hsub_r : Clause.Eqv (dagToRegRTI D (idxOf s')).root
          (cClause G uc s' ++ eClause G uc s' ++ [rLit j']) := by
        dsimp only [j']; rw [hd_sub.2.2.1, ← hs'_p.2.2.2.2]; exact hs'D.2.1
      have hnot_ns' : nrLit j' ∉ eClause G uc s' := by
        dsimp only [j']; rw [← hs'_p.2.2.2.2]
        exact (lit_notin_c_e_self hs huc_dom hs'_p.2.1 hs'_p.2.2.1 hs'_p.2.2.2.1).1
      have hrule : ValidRule .strict (nrLit j') (buildEq46 m i i' j' i'' j sideRs).root
          (dagToRegRTI D (idxOf s')).root (cClause G uc t ++ fClause G uc pref isLast ++ [rLit j]) := by
        refine ⟨?_, ?_, (heq46.2.2.1 _).mpr
            (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          (hsub_r _).mpr (by rw [nrLit_neg]; simp), fun l => ?_⟩
        · rw [nrLit_neg]; intro hm
          rcases List.mem_append.mp ((heq46.2.2.1 _).mp hm) with hb | hs'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with h | h | h | h <;> try (simp [rLit, npLit, nrLit] at h; done)
            exact hjj' (rLit_inj.mp h).symm
          · rw [List.mem_map] at hs'; obtain ⟨_, _, heq⟩ := hs'; simp [rLit, nrLit] at heq
        · intro hm
          rcases List.mem_append.mp ((hsub_r _).mp hm) with hce | hr
          · rcases List.mem_append.mp hce with hc | he
            · dsimp only [cClause] at hc; rw [List.mem_map] at hc
              obtain ⟨_, _, heq⟩ := hc; simp [npLit, nrLit] at heq
            · exact hnot_ns' he
          · simp at hr
        · rw [mem_resolventList_iff]
          have heq_l := heq46.2.2.1 l; have hsub_l := hsub_r l; have hc_l := heqv_c l
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            at heq_l hsub_l hc_l ⊢
          rw [hf_eq]
          constructor
          · rintro ((hc | hsr) | rfl)
            · rcases hc_l.mp hc with (rfl | rfl) | hcs
              · left; exact ⟨heq_l.mpr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))), by simp [npLit, nrLit]⟩
              · left; exact ⟨heq_l.mpr (Or.inl (Or.inl (congrArg (fun k => npLit k j') h'_dom_eq))),
                  by simp [npLit, nrLit]⟩
              · right; exact ⟨hsub_l.mpr (Or.inl (Or.inl hcs)), fun h => by
                  dsimp only [cClause] at hcs; rw [List.mem_map] at hcs
                  obtain ⟨_, _, heq⟩ := hcs; rw [nrLit_neg] at h; rw [h] at heq; simp [npLit, rLit] at heq⟩
            · left; refine ⟨heq_l.mpr (Or.inr hsr), fun h => ?_⟩
              rw [List.mem_map] at hsr; obtain ⟨k, hk, hkeq⟩ := hsr
              dsimp only [sideRs] at hk; rw [List.mem_map] at hk; obtain ⟨q, hq, rfl⟩ := hk
              have hne := nonBypassed_ne_inB hs'_p.2.1 hs'_p.2.2.1
                (hnb_of_nbp hs'_p.2.2.2.1) (hpref q hq).2
              rw [hs'_p.2.2.2.2] at hne; exact hne (nrLit_inj.mp (hkeq.trans h).symm)
            · left; exact ⟨heq_l.mpr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))), by simp [rLit, nrLit]⟩
          · rintro (⟨hlA, hneA⟩ | ⟨hlB, hneB⟩)
            · rcases heq_l.mp hlA with (rfl | rfl | rfl | rfl) | hsr
              · exact Or.inl (Or.inl (hc_l.mpr (Or.inl (Or.inr (congrArg (fun k => npLit k j') h'_dom_eq.symm)))))
              · exact absurd rfl hneA
              · exact Or.inl (Or.inl (hc_l.mpr (Or.inl (Or.inl rfl))))
              · exact Or.inr rfl
              · exact Or.inl (Or.inr hsr)
            · rcases hsub_l.mp hlB with (hcs | hes) | rfl
              · exact Or.inl (Or.inl (hc_l.mpr (Or.inr hcs)))
              · have he_t : l ∈ eClause G uc t := (heqv_e l).mpr hes
                exact Or.inl (Or.inr (hf_eq ▸ hpref_e he_t))
              · rw [nrLit_neg] at hneB; exact absurd rfl hneB
      refine ⟨⟨heq46.1, hd_sub.1, hrule⟩,
        ⟨hpiv_nb, heq46.2.1, hd_sub.2.1⟩, Clause.eqv_refl _, ?_⟩
      have hsz_eq := heq46.2.2.2.2
      have hsz_sub := hd_sub.2.2.2.2
      have hhs' : dagHeight D (idxOf s') ≤ 2 * uc.length := by have := hs'D.2.2.1; omega
      have hsz' : 2 * D.length * dagHeight D (idxOf s') ≤ 12 * G.n * G.n := by
        calc 2 * D.length * dagHeight D (idxOf s')
          _ ≤ 2 * (3 * uc.length) * (2 * uc.length) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hD_len) hhs'
          _ = 12 * uc.length * uc.length := by
            rw [← Nat.mul_assoc 2 3, show 2 * 3 = 6 from rfl, ← Nat.mul_assoc (6 * uc.length) 2 uc.length,
              Nat.mul_right_comm 6 uc.length 2, show 6 * 2 = 12 from rfl]
          _ ≤ 12 * G.n * G.n := Nat.mul_le_mul (Nat.mul_le_mul_left 12 huc_len_le) huc_len_le
      dsimp only [ResTree.size, sideRs, s', i, j, j'] at hsz_eq hsz_sub ⊢
      have hsz_sum := Nat.add_le_add hsz_eq (Nat.le_trans hsz_sub (Nat.add_le_add_right hsz' 1))
      omega

private theorem pairwise_lt_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact .nil
  | succ k ih =>
    rw [List.range_succ]
    exact List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun x hx y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; exact List.mem_range.mp hx⟩

private theorem tIndices_pairwise_gt (G : StoneDAG) (uc : UClause) :
    (tIndices G uc).Pairwise (· > ·) := by
  dsimp only [tIndices]
  rw [List.pairwise_reverse]
  simpa using (pairwise_lt_range uc.length).filter (fun ℓ => inB G uc ℓ || (ℓ == 0))

private theorem last_inB2 {G : StoneDAG} {uc : UClause} (hs : uc.IsSorted)
    (hmax : uc.maxDom ≤ G.n) (h0 : uc ≠ [] → uc[0]!.1 = 1) (h1 : 0 < uc.length) :
    inB2 G uc (uc.length - 1) = true := by
  have hlast_lt : uc.length - 1 < uc.length := by omega
  have hne : uc ≠ [] := by intro h; subst h; simp at h1
  have hdom_last : 1 ≤ uc[uc.length - 1]!.1 ∧ uc[uc.length - 1]!.1 ≤ G.n := by
    have := UClause.idx_lt_vertex hs (fun _ => by rw [h0 hne]; exact Nat.le_refl 1) hlast_lt
    have := UClause.le_maxDom hs hlast_lt
    omega
  have hnb : isBypassed uc (uc.length - 1) = false := by
    dsimp only [isBypassed]
    cases hm : maxBypasserIdx uc (uc.length - 1) with
    | none => rfl
    | some mb => have := mem_maxBypasserIdx hm; omega
  have hsp := G.pred_spec uc[uc.length - 1]!.1 hdom_last.1 hdom_last.2
  have hf_none : ∀ p, uc[uc.length - 1]!.1 < p → findVertexIdx uc p = none := fun p hp => by
    apply findVertexIdx_none_iff.mpr
    intro hmem
    rw [UClause.dom, List.mem_map] at hmem
    obtain ⟨q, hqm, rfl⟩ := hmem
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hqm
    have hk_le := UClause.isSorted_le hs (by omega : k ≤ uc.length - 1) hlast_lt
    rw [getElem!_pos uc k hk, hkeq] at hk_le
    omega
  have hb : inB G uc (uc.length - 1) = true := by
    dsimp only [inB]
    rw [decide_eq_true hlast_lt, hnb, hf_none _ hsp.1, hf_none _ hsp.2.2.1]
    rfl
  dsimp only [inB2]
  rw [hb, hf_none _ hsp.1, hf_none _ hsp.2.2.1]
  rfl

private theorem tIndices_head_tail {G : StoneDAG} {uc : UClause} (hs : uc.IsSorted)
    (hmax : uc.maxDom ≤ G.n) (h0 : uc ≠ [] → uc[0]!.1 = 1) (h1 : 1 < uc.length) :
    ∃ tail, tIndices G uc = (uc.length - 1) :: tail ∧ tail ≠ [] := by
  have hb2 : inB2 G uc (uc.length - 1) = true := last_inB2 hs hmax h0 (by omega)
  have hb : inB G uc (uc.length - 1) = true := by
    dsimp only [inB2] at hb2; simp only [Bool.and_eq_true] at hb2; exact hb2.1.1
  have hmem_last : uc.length - 1 ∈ tIndices G uc := mem_tIndices_iff.mpr ⟨by omega, Or.inl hb⟩
  have hmem_0 : 0 ∈ tIndices G uc := mem_tIndices_iff.mpr ⟨by omega, Or.inr rfl⟩
  cases hts : tIndices G uc with
  | nil => rw [hts] at hmem_0; simp at hmem_0
  | cons a rest =>
    have hpw := tIndices_pairwise_gt G uc
    rw [hts] at hpw hmem_last hmem_0
    have ha_lt := (mem_tIndices_iff.mp (by rw [hts]; exact List.mem_cons_self ..)).1
    have ha_eq : a = uc.length - 1 := by
      rcases List.mem_cons.mp hmem_last with h | h
      · exact h.symm
      · have := List.rel_of_pairwise_cons hpw h; omega
    subst ha_eq
    refine ⟨rest, rfl, fun hnil => ?_⟩
    subst hnil; simp at hmem_0; omega

private theorem cStarClause_cons_eqv {G : StoneDAG} {uc : UClause} (hne : uc ≠ []) (t : Nat)
    (rest : List Nat) :
    Clause.Eqv (cClause G uc t ++ cStarClause G uc rest) (cStarClause G uc (t :: rest)) := by
  cases huc : uc with
  | nil => exact absurd huc hne
  | cons p0 ps =>
    intro l
    dsimp only [cStarClause]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.flatMap_cons,
      List.mem_flatMap, or_left_comm]

private theorem stoneSink_eqv_bypass0 {G : StoneDAG} {uc : UClause} (hs : uc.IsSorted)
    (h0 : uc ≠ [] → uc[0]!.1 = 1) (hmax : uc.maxDom ≤ G.n) (hne : uc ≠ [])
    (hbp : inBPlus G uc 0 = true) (hnb : inB G uc 0 = false) (pref : List Nat) :
    Clause.Eqv (stoneSinkClause uc[0]!.2) (cStarClause G uc [0] ++ fClause G uc pref true) := by
  have huc_pos : 0 < uc.length := by cases uc with | nil => exact absurd rfl hne | cons _ _ => simp
  have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp; rw [← hkeq, ← getElem!_pos uc k hk]
    have := UClause.idx_lt_vertex hs (fun _ => by rw [h0 hne]; exact Nat.le_refl 1) hk
    have := UClause.le_maxDom hs hk; omega
  have hmb : ∃ mb, maxBypasserIdx uc 0 = some mb ∧ inB G uc mb = true := by
    dsimp only [inBPlus] at hbp; rw [hnb, Bool.false_or] at hbp
    cases hm : maxBypasserIdx uc 0 with
    | none => rw [hm] at hbp; contradiction
    | some mb => refine ⟨mb, rfl, by rw [hm] at hbp; exact hbp⟩
  obtain ⟨mb, hm, hmbB⟩ := hmb
  have hsub0 : ∀ z ∈ subGraphBFast G uc 0, z = 0 := by
    apply subGraphBFast_ind hs huc_dom (fun z => z = 0) rfl
    intro x y _ hx0 hy; subst hx0; dsimp only [directSupportBIdxs] at hy
    rw [dite_eq_left huc_pos, ite_false_of (by simp), hm] at hy
    dsimp only at hy
    rw [ite_true_of hmbB] at hy; simp at hy
  have hcc0 : cClause G uc 0 = [] := by
    dsimp only [cClause]
    suffices h : (List.range uc.length).filter (fun x =>
        (subGraphBFast G uc 0).contains x && !(isBypassed uc 0 && (x == 0))) = [] by
      rw [h]; rfl
    rw [List.filter_eq_nil_iff]
    intro x _
    simp only [Bool.and_eq_true, Bool.not_eq_true', contains_true_iff_mem, not_and]
    intro hxs
    rw [hsub0 x hxs, show isBypassed uc 0 = true by simp [isBypassed, hm]]; decide
  cases huc : uc with
  | nil => exact absurd huc hne
  | cons p0 ps =>
    intro l
    have h01' : p0.1 = 1 := by simpa [huc] using h0 hne
    dsimp only [stoneSinkClause, cStarClause, fClause]
    rw [← huc, ite_true_of (by simp [hnb])]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hcc0]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    dsimp only [eClause]
    simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', contains_true_iff_mem]
    constructor
    · rintro (rfl | rfl)
      · left; rw [h01', huc]; rfl
      · right; refine ⟨0, ⟨huc_pos, ⟨subGraphBFast_self huc_pos, hbp⟩, by simp [hnb]⟩, rfl⟩
    · rintro (rfl | ⟨x, ⟨_, ⟨hxB, _⟩, _⟩, rfl⟩)
      · left; rw [h01', huc]; rfl
      · right; rw [hsub0 x hxB]

private theorem chooseNextVertex_none_mono {G : StoneDAG} {m : Nat} {L₁ L₂ : Nat → Nat → Nat}
    {uc : UClause} (hle : ∀ a b, L₁ a b ≤ L₂ a b) (hno : chooseNextVertex G m L₁ uc = none) :
    chooseNextVertex G m L₂ uc = none := by
  by_cases hne : uc = []
  · subst hne; exact hno
  · dsimp only [chooseNextVertex] at hno ⊢
    rw [ite_false_of hne] at hno ⊢
    suffices hnil : ((List.range uc.length).flatMap (fun k =>
        if isBypassed uc k then []
        else [G.pred1 uc[k]!.1, G.pred2 uc[k]!.1].filter fun q =>
          decide (uc.maxDom < q ∧ q ≤ G.n ∧ !isVertex3Bool L₂ m G q))) = [] by
      rw [hnil]
    rw [List.flatMap_eq_nil_iff]
    intro k hk
    by_cases hbp : isBypassed uc k = true
    · simp [hbp]
    · rw [ite_false_of (by simp [hbp]), List.filter_eq_nil_iff]
      intro q hq hbad
      have hbad1 : decide (uc.maxDom < q ∧ q ≤ G.n ∧ !isVertex3Bool L₁ m G q) = true := by
        simp only [decide_eq_true_eq, Bool.not_eq_true'] at hbad ⊢
        refine ⟨hbad.1, hbad.2.1, ?_⟩
        cases h1 : isVertex3Bool L₁ m G q
        · rfl
        · have h3_2 : IsVertex3 L₂ m G q := by
            rcases isVertex3Bool_eq_true_iff.mp h1 with hsrc | hall
            · exact Or.inl hsrc
            · exact Or.inr fun j hj1 hjm => Nat.le_trans (hall j hj1 hjm) (hle q j)
          rw [isVertex3Bool_eq_true_iff.mpr h3_2] at hbad; simp at hbad
      have h1nil : ((List.range uc.length).flatMap (fun k =>
          if isBypassed uc k then []
          else [G.pred1 uc[k]!.1, G.pred2 uc[k]!.1].filter fun q =>
            decide (uc.maxDom < q ∧ q ≤ G.n ∧ !isVertex3Bool L₁ m G q))) = [] := by
        cases hc : ((List.range uc.length).flatMap (fun k =>
            if isBypassed uc k then []
            else [G.pred1 uc[k]!.1, G.pred2 uc[k]!.1].filter fun q =>
              decide (uc.maxDom < q ∧ q ≤ G.n ∧ !isVertex3Bool L₁ m G q))) with
        | nil => rfl
        | cons _ _ => rw [hc] at hno; simp at hno
      have hm1 := (List.flatMap_eq_nil_iff.mp h1nil) k hk
      rw [ite_false_of (by simp [hbp]), List.filter_eq_nil_iff] at hm1
      exact absurd hbad1 (hm1 q hq)

private theorem not_inB_and_byp_stone_ne {G : StoneDAG} {uc : UClause} {poolDoms : List Nat}
    {m : Nat} {L : Nat → Nat → Nat} (hwf : WellFormedUnfinished G m L uc poolDoms)
    (h1 : 1 < uc.length) (hnbp0 : inB G uc 0 = false → inBPlus G uc 0 = false)
    {q : Nat} (hq_pos : 0 < q) (hqB : inB G uc q = true) : uc[0]!.2 ≠ uc[q]!.2 := by
  have ⟨hq_lt, _, _⟩ := inB_props hqB
  by_cases hbp0 : isBypassed uc 0 = true
  · have hb0_f : inB G uc 0 = false := by
      cases h : inB G uc 0 with
      | false => rfl
      | true => have hnb0 := (inB_props h).2.1; rw [hnb0] at hbp0; contradiction
    have hnbp := hnbp0 hb0_f
    dsimp only [isBypassed] at hbp0
    cases hm : maxBypasserIdx uc 0 with
    | none => rw [hm] at hbp0; contradiction
    | some mb =>
      have hmb1 : mb = 1 := lemma411_b hwf h1 hm
      subst hmb1
      have hsp := mem_maxBypasserIdx hm
      have hb1_f : inB G uc 1 = false := by
        dsimp only [inBPlus] at hnbp; rw [hm] at hnbp; cases h : inB G uc 1 <;> simp_all
      rcases Nat.lt_trichotomy q 1 with hq0 | rfl | hq1
      · omega
      · rw [hqB] at hb1_f; contradiction
      · exact (hsp.2.2.2 q hq1 hq_lt).symm
  · have hnb0 : isBypassed uc 0 = false := by cases h : isBypassed uc 0 <;> simp_all
    exact (nonBypassed_stone_ne_gt hnb0 (by omega) hq_pos hq_lt).symm

private theorem lit_var_ne_of_p_r (i j k : Nat) : (npLit i j).var ≠ (rLit k).var := by
  intro h; simp [npLit, rLit, StoneVar.toNat] at h; omega

private theorem fig7SinkCombine {G : StoneDAG} {m : Nat} {uc : UClause} {learned : List Clause}
    {banned : List Nat} {leftT : ResTree} {target root : Clause}
    (hst0 : 1 ≤ uc[0]!.2 ∧ uc[0]!.2 ≤ m)
    (hL_val : leftT.ValidDeriv .regRTI (stoneClauses G m) learned)
    (hL_reg : leftT.IsRegularFrom ((rLit uc[0]!.2).var :: banned))
    (hL_root : Clause.Eqv leftT.root (target ++ [rLit uc[0]!.2]))
    (hL_no_neg : nrLit uc[0]!.2 ∉ target) (hL_np : ∀ l ∈ target, l ≠ rLit uc[0]!.2)
    (hpiv_nb : (rLit uc[0]!.2).var ∉ banned)
    (hroot_eqv : Clause.Eqv root ([npLit 1 uc[0]!.2] ++ target)) :
    let node := ResTree.node (rLit uc[0]!.2) root leftT (.axiomLeaf (stoneSinkClause uc[0]!.2))
    node.ValidDeriv .regRTI (stoneClauses G m) learned ∧
    node.IsRegularFrom banned ∧ Clause.Eqv node.root root ∧ node.size = leftT.size + 2 := by
  intro node
  have hsk_val : (ResTree.axiomLeaf (stoneSinkClause uc[0]!.2)).ValidDeriv .regRTI
      (stoneClauses G m) (leftT.postorderLearned .regRTI learned) :=
    ⟨stoneSinkClause uc[0]!.2, stoneSinkClause_mem hst0.1 hst0.2, Clause.eqv_refl _⟩
  have hrule : ValidRule .strict (rLit uc[0]!.2) leftT.root (stoneSinkClause uc[0]!.2) root := by
    refine ⟨?_, ?_, (hL_root _).mpr (by simp), by simp [stoneSinkClause, rLit_neg], fun l => ?_⟩
    · rw [rLit_neg]; intro hm
      rcases List.mem_append.mp ((hL_root _).mp hm) with ht | hr
      · exact hL_no_neg ht
      · simp [rLit, nrLit] at hr
    · intro hm; simp only [stoneSinkClause, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h
      · exact absurd h.symm (npLit_ne_rLit _ _ _)
      · exact absurd h.symm (nrLit_ne_rLit _ _)
    · rw [mem_resolventList_iff]
      have hrl := hroot_eqv l; have hLl := hL_root l
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        stoneSinkClause] at hrl hLl ⊢
      rw [hrl, hLl]
      constructor
      · rintro (rfl | ht)
        · right; exact ⟨Or.inl rfl, fun h => absurd (rLit_neg uc[0]!.2 ▸ h) (npLit_ne_nrLit _ _ _)⟩
        · left; exact ⟨Or.inl ht, hL_np l ht⟩
      · rintro (⟨hA | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
        · exact Or.inr hA
        · exact absurd rfl hne
        · exact Or.inl rfl
        · rw [rLit_neg] at hne; exact absurd rfl hne
  exact ⟨⟨hL_val, hsk_val, ValidRule.of_strict hrule⟩,
    ⟨hpiv_nb, hL_reg, by trivial⟩, Clause.eqv_refl _, by
    dsimp only [node, ResTree.size]; omega⟩

private theorem fig7StepCombine {G : StoneDAG} {m : Nat} {uc : UClause} {learned : List Clause}
    {banned : List Nat} {leftT rightT : ResTree} {t : Nat} {pref rest : List Nat}
    (hne : uc ≠ [])
    (hpref_sub : ∀ q ∈ pref, t < q ∧ inB G uc q = true) (htB : inB G uc t = true)
    (hL_val : leftT.ValidDeriv .regRTI (stoneClauses G m) learned)
    (hL_reg : leftT.IsRegularFrom ((rLit uc[t]!.2).var :: banned))
    (hL_root : Clause.Eqv leftT.root (cClause G uc t ++ fClause G uc pref false ++ [rLit uc[t]!.2]))
    (hR_val : rightT.ValidDeriv .regRTI (stoneClauses G m) (leftT.postorderLearned .regRTI learned))
    (hR_reg : rightT.IsRegularFrom ((rLit uc[t]!.2).var :: banned))
    (hR_root : Clause.Eqv rightT.root
      (cStarClause G uc rest ++ fClause G uc (pref ++ [t]) (rest.length == 1)))
    (hpiv_nb : (rLit uc[t]!.2).var ∉ banned)
    (hmem_nrR : nrLit uc[t]!.2 ∈ fClause G uc (pref ++ [t]) (rest.length == 1))
    (hsub_f : ∀ l ∈ fClause G uc (pref ++ [t]) (rest.length == 1),
      l ≠ nrLit uc[t]!.2 → l ∈ fClause G uc pref false)
    (root : Clause)
    (hroot_eqv : Clause.Eqv root (cStarClause G uc (t :: rest) ++ fClause G uc pref false)) :
    let node := ResTree.node (rLit uc[t]!.2) root leftT rightT
    node.ValidDeriv .regRTI (stoneClauses G m) learned ∧
    node.IsRegularFrom banned ∧ Clause.Eqv node.root root ∧
    node.size = leftT.size + rightT.size + 1 := by
  intro node
  have ⟨ht_lt, ht_nb, _⟩ := inB_props htB
  have hnot_nrL : nrLit uc[t]!.2 ∉ fClause G uc pref false := by
    intro hm
    dsimp only [fClause] at hm
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, List.mem_map] at hm
    obtain ⟨q, hq, heq⟩ := hm
    exact (nonBypassed_stone_ne_gt ht_nb ht_lt (hpref_sub q hq).1
      (inB_props (hpref_sub q hq).2).1) (nrLit_inj.mp heq)
  have hc_np : ∀ {c} {l}, l ∈ cClause G uc c → ∃ x y, l = npLit x y := fun {c} {l} hl => by
    dsimp only [cClause] at hl; rw [List.mem_map] at hl; obtain ⟨x, _, rfl⟩ := hl; exact ⟨_, _, rfl⟩
  have hf_nr : ∀ {p} {b} {l}, l ∈ fClause G uc p b → ∃ y, l = nrLit y := fun {p} {b} {l} hl => by
    dsimp only [fClause] at hl; split at hl
    · dsimp only [eClause] at hl; rw [List.mem_map] at hl; obtain ⟨x, _, rfl⟩ := hl; exact ⟨_, rfl⟩
    · rw [List.mem_map] at hl; obtain ⟨x, _, rfl⟩ := hl; exact ⟨_, rfl⟩
  have hcs_np : ∀ {s} {l}, l ∈ cStarClause G uc s → ∃ x y, l = npLit x y := fun {s} {l} hl => by
    cases huc : uc with
    | nil => exact absurd huc hne
    | cons p0 ps =>
      rw [huc] at hl; dsimp only [cStarClause] at hl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hl
      rcases hl with rfl | ⟨_, _, hl'⟩
      · exact ⟨_, _, rfl⟩
      · rw [← huc] at hl'; exact hc_np hl'
  have hmem_pivR : (rLit uc[t]!.2).neg ∈ rightT.root :=
    (hR_root _).mpr (List.mem_append_right _ (by rw [rLit_neg]; exact hmem_nrR))
  have hrule : ValidRule .strict (rLit uc[t]!.2) leftT.root rightT.root root := by
    refine ⟨?_, ?_, (hL_root _).mpr (by simp), hmem_pivR, fun l => ?_⟩
    · rw [rLit_neg]; intro hm
      rcases List.mem_append.mp ((hL_root _).mp hm) with hcf | hr
      · rcases List.mem_append.mp hcf with hc | hf
        · obtain ⟨_, _, heq⟩ := hc_np hc; exact absurd heq.symm (npLit_ne_nrLit _ _ _)
        · exact hnot_nrL hf
      · simp [rLit, nrLit] at hr
    · intro hm
      rcases List.mem_append.mp ((hR_root _).mp hm) with hcs | hf
      · obtain ⟨_, _, heq⟩ := hcs_np hcs; exact absurd heq.symm (npLit_ne_rLit _ _ _)
      · obtain ⟨_, heq⟩ := hf_nr hf; exact absurd heq.symm (nrLit_ne_rLit _ _)
    · rw [mem_resolventList_iff]
      have hrl := hroot_eqv l; have hLl := hL_root l; have hRl := hR_root l
      have hcs := @cStarClause_cons_eqv G uc hne t rest l
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrl hLl hRl ⊢
      rw [hrl, ← hcs]; simp only [List.mem_append]
      constructor
      · rintro ((hc | hcr) | hf)
        · left; refine ⟨hLl.mpr (Or.inl (Or.inl hc)), fun h => by
            obtain ⟨_, _, heq⟩ := hc_np hc; exact absurd (heq.symm.trans h) (npLit_ne_rLit _ _ _)⟩
        · right; refine ⟨hRl.mpr (Or.inl hcr), fun h => by
            obtain ⟨_, _, heq⟩ := hcs_np hcr
            rw [rLit_neg] at h; exact absurd (heq.symm.trans h) (npLit_ne_nrLit _ _ _)⟩
        · left; refine ⟨hLl.mpr (Or.inl (Or.inr hf)), fun h => by
            obtain ⟨_, heq⟩ := hf_nr hf; exact absurd (heq.symm.trans h) (nrLit_ne_rLit _ _)⟩
      · rintro (⟨hA, hneA⟩ | ⟨hB, hneB⟩)
        · rcases hLl.mp hA with (hc | hf) | rfl
          · exact Or.inl (Or.inl hc)
          · exact Or.inr hf
          · exact absurd rfl hneA
        · rcases hRl.mp hB with hcr | hf
          · exact Or.inl (Or.inr hcr)
          · exact Or.inr (hsub_f l hf (by rw [rLit_neg] at hneB; exact hneB))
  exact ⟨⟨hL_val, hR_val, ValidRule.of_strict hrule⟩,
    ⟨hpiv_nb, hL_reg, hR_reg⟩, Clause.eqv_refl _, by dsimp only [node, ResTree.size]; omega⟩

/-- Auxiliary helper building `L_{t_q} + R_{q+1}` along the remaining tail `suf` (`suf ≠ []`, ending in `0`)
of `tIndices G uc` (`Figure 7`). -/
def buildNonExtendibleTail (G : StoneDAG) (m : Nat) (L : Nat → Nat → Nat) (uc : UClause)
    (D : List DAGNode) (idxOf : Nat → Nat) : List Nat → List Nat → ResTree
  | _, [] => threeLearnedLeaf 0 0
  | pref, [t] =>
    if inBPlus G uc t && !inB G uc t then
      .axiomLeaf (stoneSinkClause uc[t]!.2)
    else
      let side := buildB1SideTree G m uc t pref true D idxOf
      .node (rLit uc[t]!.2) (cStarClause G uc [t] ++ fClause G uc pref true)
        side (.axiomLeaf (stoneSinkClause uc[t]!.2))
  | pref, t :: rest =>
    let side :=
      if inB2 G uc t then (buildB2SideTree G m L uc t pref).1
      else buildB1SideTree G m uc t pref false D idxOf
    let rightT := buildNonExtendibleTail G m L uc D idxOf (pref ++ [t]) rest
    .node (rLit uc[t]!.2) (cStarClause G uc (t :: rest) ++ fClause G uc pref false) side rightT

private theorem buildNonExtendibleTail_spec {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat} {learned : List Clause}
    {D : List DAGNode} {idxOf : Nat → Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (h1 : 1 < uc.length)
    (hno : chooseNextVertex G m L uc = none) (hm2 : 2 ≤ m)
    (hmatch : MapMatchesLearned G m learned L)
    (hD_len : D.length ≤ 3 * uc.length) (hD_wf : DAGWellFormed D)
    (hD_val : DAGValid (stoneClauses G m) [] D)
    (hD_nodes : ∀ ℓ, ℓ < uc.length → inBPlus G uc ℓ = false →
      idxOf ℓ < D.length ∧
      Clause.Eqv (dagClause D (idxOf ℓ)) (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) ∧
      dagHeight D (idxOf ℓ) ≤ 2 * (uc.length - 1 - ℓ) ∧
      DAGIsRegularFrom D (idxOf ℓ) [] ∧
      ∀ v ∈ dagResolvedVars D (idxOf ℓ), ∃ x, repIdx uc ℓ < x ∧ x < uc.length ∧
        isBypassed uc x = false ∧ inBPlus G uc x = false ∧ v = (StoneVar.r uc[x]!.2).toNat)
    {banned : List Nat}
    (hb_no_pred : ∀ p k, IsVertex3 L m G p → p ∉ poolDoms → (StoneVar.p p k).toNat ∉ banned)
    (hb_no_r : ∀ k, (StoneVar.r k).toNat ∉ banned)
    (suf pref : List Nat) (hsplit : pref ++ suf = tIndices G uc) (hsuf : suf ≠ []) :
    let res := buildNonExtendibleTail G m L uc D idxOf pref suf
    res.ValidDeriv .regRTI (stoneClauses G m) learned ∧
    res.IsRegularFrom (banned ++ pref.map (fun q => (StoneVar.r uc[q]!.2).toNat)) ∧
    Clause.Eqv res.root (cStarClause G uc suf ++ fClause G uc pref (suf.length == 1)) ∧
    res.size ≤ suf.length * (12 * G.n * G.n + 6 * m * m + 4 * m + 5) := by
  induction suf generalizing pref learned hmatch with
  | nil => exact absurd rfl hsuf
  | cons t rest ih =>
    have hwf' := hwf
    have hne : uc ≠ [] := by intro h; subst h; simp at h1
    dsimp only [WellFormedUnfinished] at hwf'; rw [ite_false_of hne] at hwf'
    obtain ⟨hs, h0, hmax, hst, _, _, _, _⟩ := hwf'
    have hpw := tIndices_pairwise_gt G uc
    have ht_tidx : t ∈ tIndices G uc := by
      rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have ht_lt := (mem_tIndices_iff.mp ht_tidx).1
    have hmem_0 : 0 ∈ tIndices G uc := mem_tIndices_iff.mpr ⟨by omega, Or.inr rfl⟩
    have hpref_gt : ∀ q ∈ pref, q ∈ tIndices G uc ∧ t < q ∧ inB G uc q = true := fun q hq => by
      have hqt : q ∈ tIndices G uc := by rw [← hsplit]; exact List.mem_append_left _ hq
      have hrel : q > t := by
        have hpw' := hpw; rw [← hsplit] at hpw'
        exact (List.pairwise_append.mp hpw').2.2 q hq t (List.mem_cons_self ..)
      have hqB : inB G uc q = true := by
        rcases (mem_tIndices_iff.mp hqt).2 with h | h
        · exact h
        · omega
      exact ⟨hqt, hrel, hqB⟩
    have hpref_sub : ∀ q ∈ pref, t < q ∧ inB G uc q = true := fun q hq => (hpref_gt q hq).2
    let ban1 := (rLit uc[t]!.2).var :: banned ++ pref.map (fun q => (StoneVar.r uc[q]!.2).toNat)
    have hban_pred : ∀ p k, IsVertex3 L m G p → p ∉ poolDoms →
        (StoneVar.p p k).toNat ∉ ban1 := fun p k h3 hnp hm => by
      rcases List.mem_cons.mp hm with heq | hm1
      · simp [rLit, StoneVar.toNat] at heq; omega
      · rcases List.mem_append.mp hm1 with hbm | hpm
        · exact hb_no_pred p k h3 hnp hbm
        · rw [List.mem_map] at hpm; obtain ⟨_, _, heq⟩ := hpm; simp [StoneVar.toNat] at heq; omega
    have hban_r : ∀ k, (StoneVar.r k).toNat ∈ ban1 →
        k = uc[t]!.2 ∨ ∃ q ∈ pref, k = uc[q]!.2 := fun k hk => by
      rcases List.mem_cons.mp hk with heq | hk1
      · exact Or.inl (StoneVar.r.inj (StoneVar.toNat_inj heq))
      · rcases List.mem_append.mp hk1 with hbm | hpm
        · exact absurd hbm (hb_no_r k)
        · rw [List.mem_map] at hpm; obtain ⟨q, hq, heq⟩ := hpm
          exact Or.inr ⟨q, hq, (StoneVar.r.inj (StoneVar.toNat_inj heq)).symm⟩
    cases rest with
    | nil =>
      have ht0 : t = 0 := by
        rcases List.mem_append.mp (hsplit ▸ hmem_0) with hp0 | ht0
        · have := (hpref_gt 0 hp0).2.1; omega
        · simp at ht0; exact ht0.symm
      subst ht0
      dsimp only [buildNonExtendibleTail]
      have hst0 := hst uc[0]! (by rw [getElem!_pos uc 0 (by omega)]; exact List.getElem_mem (by omega))
      by_cases hbp0 : (inBPlus G uc 0 && !inB G uc 0) = true
      · rw [ite_true_of hbp0]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbp0
        refine ⟨⟨stoneSinkClause uc[0]!.2, stoneSinkClause_mem hst0.1 hst0.2,
            Clause.eqv_refl _⟩,
          by trivial, ?_, by dsimp only [ResTree.size, List.length]; omega⟩
        simpa [ResTree.root, List.length] using
          stoneSink_eqv_bypass0 hs (fun _ => h0) hmax hne hbp0.1 hbp0.2 pref
      · rw [ite_false_of hbp0]
        have h0_inBP : true = true → inB G uc 0 = false → inBPlus G uc 0 = false := by
          intro _ hb0; cases h : inBPlus G uc 0 <;> simp_all
        have hpref_e : ∀ {l}, l ∈ eClause G uc 0 → l ∈ fClause G uc pref true := fun {l} hl => by
          dsimp only [fClause]
          by_cases hb0 : inB G uc 0 = true
          · rw [ite_false_of (by simp [hb0]), List.mem_map]
            obtain ⟨q, hq, hq0, rfl⟩ := lemma411_d hwf hne ht_tidx hl
            have hqp : q ∈ pref := by
              rcases List.mem_append.mp (hsplit ▸ hq) with h | h
              · exact h
              · simp at h; omega
            exact ⟨q, hqp, rfl⟩
          · rw [ite_true_of (by cases h : inB G uc 0 <;> simp_all)]; exact hl
        have hb1 := buildB1SideTree_spec hwf hne hno hm2 hmatch hD_len hD_wf hD_val hD_nodes
          ht_tidx (zero_not_inB2 hwf h1) hpref_sub ⟨fun _ => rfl, fun _ => rfl⟩
          hpref_e h0_inBP hban_pred hban_r
        have hne_0q : ∀ q ∈ pref, uc[0]!.2 ≠ uc[q]!.2 := fun q hq =>
          not_inB_and_byp_stone_ne hwf h1 (h0_inBP rfl) (hpref_gt q hq).2.1
            (hpref_gt q hq).2.2
        have hnot_nr : nrLit uc[0]!.2 ∉ cClause G uc 0 ++ fClause G uc pref true := by
          intro hm
          rcases List.mem_append.mp hm with hc | hf
          · dsimp only [cClause] at hc; rw [List.mem_map] at hc
            obtain ⟨_, _, heq⟩ := hc; exact absurd heq (npLit_ne_nrLit _ _ _)
          · dsimp only [fClause] at hf
            by_cases hb0 : inB G uc 0 = true
            · rw [ite_false_of (by simp [hb0]), List.mem_map] at hf
              obtain ⟨q, hq, heq⟩ := hf; exact hne_0q q hq (nrLit_inj.mp heq).symm
            · rw [ite_true_of (by cases h : inB G uc 0 <;> simp_all)] at hf
              obtain ⟨q, hq, hq0, heq⟩ := lemma411_d hwf hne ht_tidx hf
              have hqp : q ∈ pref := by
                rcases List.mem_append.mp (hsplit ▸ hq) with h | h
                · exact h
                · simp at h; omega
              exact hne_0q q hqp (nrLit_inj.mp heq)
        have hnp_r : ∀ l ∈ cClause G uc 0 ++ fClause G uc pref true, l ≠ rLit uc[0]!.2 :=
          fun l hl => by
          rcases List.mem_append.mp hl with hc | hf
          · dsimp only [cClause] at hc; rw [List.mem_map] at hc
            obtain ⟨_, _, rfl⟩ := hc; exact npLit_ne_rLit _ _ _
          · dsimp only [fClause] at hf; split at hf
            · dsimp only [eClause] at hf; rw [List.mem_map] at hf
              obtain ⟨_, _, rfl⟩ := hf; exact nrLit_ne_rLit _ _
            · rw [List.mem_map] at hf
              obtain ⟨_, _, rfl⟩ := hf; exact nrLit_ne_rLit _ _
        have hpiv_nb : (rLit uc[0]!.2).var ∉
            (banned ++ pref.map (fun q => (StoneVar.r uc[q]!.2).toNat)) := fun hm => by
          rcases List.mem_append.mp hm with hbm | hpm
          · exact hb_no_r uc[0]!.2 hbm
          · rw [List.mem_map] at hpm; obtain ⟨q, hq, heq⟩ := hpm
            exact hne_0q q hq (StoneVar.r.inj (StoneVar.toNat_inj heq)).symm
        have hroot_eqv : Clause.Eqv (cStarClause G uc [0] ++ fClause G uc pref true)
            ([npLit 1 uc[0]!.2] ++ (cClause G uc 0 ++ fClause G uc pref true)) := by
          cases huc : uc with
          | nil => exact absurd huc hne
          | cons p0 ps =>
            have hp01 : p0.1 = 1 := by simpa [huc] using h0
            intro l
            dsimp only [cStarClause]
            simp [hp01]
        have hcomb := fig7SinkCombine hst0 hb1.1 hb1.2.1 hb1.2.2.1 hnot_nr hnp_r hpiv_nb hroot_eqv
        refine ⟨hcomb.1, hcomb.2.1, ?_, ?_⟩
        · simpa [List.length] using hcomb.2.2.1
        · dsimp only [List.length]; omega
    | cons w rest' =>
      have ht_pos : 0 < t := by
        have hpw' := hpw; rw [← hsplit] at hpw'
        have htw := List.rel_of_pairwise_cons (List.pairwise_append.mp hpw').2.1
          (List.mem_cons_self ..)
        rcases List.mem_append.mp (hsplit ▸ hmem_0) with hp0 | hs0
        · have := (List.pairwise_append.mp hpw').2.2 0 hp0 t (List.mem_cons_self ..); omega
        · rcases List.mem_cons.mp hs0 with rfl | hwr
          · omega
          · exact List.rel_of_pairwise_cons (List.pairwise_append.mp hpw').2.1 hwr
      have htB : inB G uc t = true := by
        rcases (mem_tIndices_iff.mp ht_tidx).2 with h | h
        · exact h
        · omega
      have ⟨_, ht_nb, _⟩ := inB_props htB
      have hsplit' : (pref ++ [t]) ++ (w :: rest') = tIndices G uc := by
        rw [List.append_assoc]; exact hsplit
      dsimp only [buildNonExtendibleTail]
      let side := if inB2 G uc t then (buildB2SideTree G m L uc t pref).1
        else buildB1SideTree G m uc t pref false D idxOf
      have hside : side.ValidDeriv .regRTI (stoneClauses G m) learned ∧
          side.IsRegularFrom ban1 ∧
          Clause.Eqv side.root (cClause G uc t ++ fClause G uc pref false ++ [rLit uc[t]!.2]) ∧
          side.size ≤ 12 * G.n * G.n + 6 * m * m + 4 * m + 3 ∧
          (∀ d ∈ learned, d ∈ side.postorderLearned .regRTI learned) := by
        by_cases hb2 : inB2 G uc t = true
        · dsimp only [side]; rw [ite_true_of hb2]
          have hb2s := buildB2SideTree_spec hwf hne hno hm2 hmatch hb2 hpref_sub hban_pred hban_r
          refine ⟨hb2s.1, hb2s.2.1, ?_, by omega, fun d hd => ResTree.mem_postorderLearned_of_mem hd⟩
          have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp; rw [← hkeq, ← getElem!_pos uc k hk]
            have := UClause.idx_lt_vertex hs (fun _ => by rw [h0]; exact Nat.le_refl 1) hk
            have := UClause.le_maxDom hs hk; omega
          have hc := inB2_cClause_eqv hs huc_dom hb2
          intro l
          have hl := hb2s.2.2.1 l
          have hcl := hc l
          dsimp only [fClause]
          simp only [Bool.false_and, Bool.false_eq_true, ite_false, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hl hcl ⊢
          rw [hl, hcl]
          constructor
          · rintro (h | rfl | rfl)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr rfl
          · rintro ((rfl | h) | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl h
            · exact Or.inr (Or.inr rfl)
        · dsimp only [side]
          have hb2f : inB2 G uc t = false := by cases h : inB2 G uc t with | false => rfl | true => exact absurd h hb2
          rw [ite_false_of hb2]
          have hpref_e : ∀ {l}, l ∈ eClause G uc t → l ∈ fClause G uc pref false := fun {l} hl => by
            dsimp only [fClause]
            simp only [Bool.false_and, Bool.false_eq_true, ite_false, List.mem_map]
            obtain ⟨q, hq, hqt, rfl⟩ := lemma411_d hwf hne ht_tidx hl
            have hqp : q ∈ pref := by
              rcases List.mem_append.mp (hsplit ▸ hq) with h | hs'
              · exact h
              · rcases List.mem_cons.mp hs' with rfl | hwr
                · omega
                · have hpw' := hpw; rw [← hsplit] at hpw'
                  have := List.rel_of_pairwise_cons (List.pairwise_append.mp hpw').2.1 hwr; omega
            exact ⟨q, hqp, rfl⟩
          have hb1s := buildB1SideTree_spec hwf hne hno hm2 hmatch hD_len hD_wf hD_val hD_nodes
            ht_tidx hb2f hpref_sub ⟨fun h => absurd h (by omega), fun h => by simp at h⟩
            hpref_e (fun h => by simp at h) hban_pred hban_r
          exact ⟨hb1s.1, hb1s.2.1, hb1s.2.2.1, by omega,
            fun d hd => ResTree.mem_postorderLearned_of_mem hd⟩
      obtain ⟨hs_val, hs_reg, hs_root, hs_sz, hs_mono⟩ := hside
      have hih_r := ih (hmatch.mono hs_mono) (pref ++ [t]) hsplit' (List.cons_ne_nil _ _)
      have hpiv_nb : (rLit uc[t]!.2).var ∉
          (banned ++ pref.map (fun q => (StoneVar.r uc[q]!.2).toNat)) := fun hm => by
        rcases List.mem_append.mp hm with hbm | hpm
        · exact hb_no_r uc[t]!.2 hbm
        · rw [List.mem_map] at hpm; obtain ⟨q, hq, heq⟩ := hpm
          exact (nonBypassed_stone_ne_gt ht_nb ht_lt (hpref_sub q hq).1
            (inB_props (hpref_sub q hq).2).1) (StoneVar.r.inj (StoneVar.toNat_inj heq))
      have hreg_r : (buildNonExtendibleTail G m L uc D idxOf (pref ++ [t]) (w :: rest')).IsRegularFrom
          ban1 := by
        refine ResTree.IsRegularFrom.mono (fun v hv => ?_) hih_r.2.1
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_append_right _ (List.mem_map.mpr
            ⟨t, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩)
        · rcases List.mem_append.mp hv' with hbm | hpm
          · exact List.mem_append_left _ hbm
          · rw [List.mem_map] at hpm; obtain ⟨q, hq, rfl⟩ := hpm
            exact List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, rfl⟩)
      have hmem_nrR : nrLit uc[t]!.2 ∈
          fClause G uc (pref ++ [t]) ((w :: rest').length == 1) := by
        dsimp only [fClause]
        by_cases hc0 : ((w :: rest').length == 1 && !inB G uc 0) = true
        · rw [ite_true_of hc0]
          simp only [Bool.and_eq_true, beq_iff_eq, List.length_cons, Bool.not_eq_true'] at hc0
          have hw0 : w = 0 := by
            have hnil : rest' = [] := by
              cases rest' with | nil => rfl | cons _ _ => simp at hc0
            subst hnil
            rcases List.mem_append.mp (hsplit' ▸ hmem_0) with hpt | h0w
            · rcases List.mem_append.mp hpt with hp | ht'
              · have := (hpref_gt 0 hp).2.1; omega
              · simp at ht'; omega
            · simp at h0w; exact h0w.symm
          subst hw0
          have ht_min : ∀ z ∈ tIndices G uc, 0 < z → t ≤ z := fun z hz hz0 => by
            rcases List.mem_append.mp (hsplit ▸ hz) with hzp | hzs
            · exact Nat.le_of_lt (hpref_gt z hzp).2.1
            · rcases List.mem_cons.mp hzs with rfl | hzw
              · exact Nat.le_refl _
              · rcases List.mem_cons.mp hzw with rfl | hfalse
                · omega
                · have hnil : rest' = [] := by
                    cases rest' with | nil => rfl | cons _ _ => simp at hc0
                  subst hnil; simp at hfalse
          exact lemma411_c hwf hne ht_tidx ht_pos ht_min
        · rw [ite_false_of hc0, List.mem_map]
          exact ⟨t, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      have hsub_f : ∀ l ∈ fClause G uc (pref ++ [t]) ((w :: rest').length == 1),
          l ≠ nrLit uc[t]!.2 → l ∈ fClause G uc pref false := fun l hl hne_l => by
        dsimp only [fClause] at hl ⊢
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, List.mem_map]
        split at hl
        · obtain ⟨q, hq, hq0, rfl⟩ := lemma411_d hwf hne
            (mem_tIndices_iff.mpr ⟨by omega, Or.inr rfl⟩) hl
          rcases List.mem_append.mp (hsplit ▸ hq) with hqp | hqs
          · exact ⟨q, hqp, rfl⟩
          · rcases List.mem_cons.mp hqs with rfl | hqr
            · exact absurd rfl hne_l
            · have hpw' := hpw; rw [← hsplit] at hpw'
              have hrel := List.rel_of_pairwise_cons (List.pairwise_append.mp hpw').2.1 hqr
              next hc =>
                simp only [Bool.and_eq_true, beq_iff_eq, List.length_cons] at hc
                have hnil : rest' = [] := by
                  cases rest' with | nil => rfl | cons _ _ => simp at hc
                subst hnil
                have hw0 : w = 0 := by
                  rcases List.mem_append.mp (hsplit' ▸ hmem_0) with hpt | h0w
                  · rcases List.mem_append.mp hpt with hp | ht'
                    · have := (hpref_gt 0 hp).2.1; omega
                    · simp at ht'; omega
                  · simp at h0w; exact h0w.symm
                rcases List.mem_cons.mp hqr with rfl | hfalse
                · omega
                · simp at hfalse
        · rw [List.mem_map] at hl; obtain ⟨q, hq, rfl⟩ := hl
          rcases List.mem_append.mp hq with hqp | hqt
          · exact ⟨q, hqp, rfl⟩
          · simp at hqt; subst hqt; exact absurd rfl hne_l
      have hcomb := fig7StepCombine hne hpref_sub htB hs_val hs_reg hs_root hih_r.1 hreg_r
        hih_r.2.2.1 hpiv_nb hmem_nrR hsub_f
        (cStarClause G uc (t :: w :: rest') ++ fClause G uc pref false) (Clause.eqv_refl _)
      refine ⟨hcomb.1, hcomb.2.1, ?_, ?_⟩
      · simpa [List.length] using hcomb.2.2.1
      · have hsz := hih_r.2.2.2
        have hmul_s : (w :: rest').length * (12 * G.n * G.n + 6 * m * m + 4 * m + 5) +
            (12 * G.n * G.n + 6 * m * m + 4 * m + 5) =
            (t :: w :: rest').length * (12 * G.n * G.n + 6 * m * m + 4 * m + 5) := by
          rw [List.length_cons (a := t), Nat.add_mul, Nat.one_mul]
        dsimp only [ResTree.size, List.length, side] at hcomb hs_sz hsz hmul_s ⊢
        omega

/-- **`Lemma 4.6` (`Figure 7`):** construct a regular `regRTI` derivation `R_C` of a non-extendible
unfinished clause `uc`, upgrading `(uc.maxDom, uc.lastStone)` whenever `L uc.maxDom uc.lastStone < 3`. -/
def buildNonExtendible (G : StoneDAG) (m : Nat) (L : Nat → Nat → Nat) (uc : UClause) :
    ResTree × (Nat → Nat → Nat) :=
  if uc.length ≤ 1 then
    let res1 := buildB2SideTree G m L uc 0 []
    (.node (rLit uc[0]!.2) uc.toClause res1.1 (.axiomLeaf (stoneSinkClause uc[0]!.2)), res1.2)
  else
    let (D, idxOf) := buildSubGraphDAG G uc
    let t1 := uc.length - 1
    let res1 := buildB2SideTree G m L uc t1 []
    let rightT := buildNonExtendibleTail G m res1.2 uc D idxOf [t1] (tIndices G uc).tail
    (.node (rLit uc[t1]!.2) uc.toClause res1.1 rightT, res1.2)

private theorem buildNonExtendible_spec {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat} {learned : List Clause}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (hne : uc ≠ [])
    (hno : chooseNextVertex G m L uc = none) (hm2 : 2 ≤ m) (hNm : G.N ≤ m)
    (hmatch : MapMatchesLearned G m learned L)
    {banned : List Nat}
    (hb_pd : ∀ v ∈ banned, ∃ q ∈ poolDoms, ∃ s, v = (StoneVar.p q s).toNat) :
    let res := buildNonExtendible G m L uc
    res.1.ValidDeriv .regRTI (stoneClauses G m) learned ∧
    res.1.IsRegularFrom banned ∧
    Clause.Eqv res.1.root uc.toClause ∧
    res.1.size ≤ 22 * G.N * m * m ∧
    (∀ a b, L a b ≤ res.2 a b) ∧
    (∀ a b, res.2 a b ≠ L a b → a = uc.maxDom ∧ b = uc.lastStone) ∧
    (L uc.maxDom uc.lastStone < 3 → res.2 uc.maxDom uc.lastStone = L uc.maxDom uc.lastStone + 1) ∧
    MapMatchesLearned G m (res.1.postorderLearned .regRTI learned) res.2 := by
  intro res
  have hwf' := hwf
  dsimp only [WellFormedUnfinished] at hwf'; rw [ite_false_of hne] at hwf'
  obtain ⟨hs, h0, hmax, hst, _, _, _, _⟩ := hwf'
  have huc_pos : 0 < uc.length := by cases uc with | nil => exact absurd rfl hne | cons _ _ => simp
  have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp; rw [← hkeq, ← getElem!_pos uc k hk]
    have := UClause.idx_lt_vertex hs (fun _ => by rw [h0]; exact Nat.le_refl 1) hk
    have := UClause.le_maxDom hs hk; omega
  have huc_len_le : uc.length ≤ G.n := by
    have := UClause.length_le_maxDom hs (fun _ => by omega); omega
  have hgn_le_m : G.n ≤ m := Nat.le_trans (Nat.le_of_lt G.n_lt_N) hNm
  have hB_side_le : 12 * G.n * G.n + 6 * m * m + 4 * m + 5 ≤ 22 * m * m := by
    have hgn2 : 12 * G.n * G.n ≤ 12 * m * m :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 12 hgn_le_m) hgn_le_m
    have h4m : 4 * m + 5 ≤ 4 * m * m := by
      have : 4 * m * 2 ≤ 4 * m * m := Nat.mul_le_mul_left (4 * m) hm2
      omega
    have hsum : 12 * m * m + 6 * m * m + 4 * m * m = 22 * m * m := by simp only [← Nat.add_mul]
    omega
  have hmax_last : uc.maxDom = uc[uc.length - 1]!.1 ∧ uc.lastStone = uc[uc.length - 1]!.2 := by
    have hgl : uc.getLast? = some uc[uc.length - 1]! := by
      have : ∀ (l : UClause), l ≠ [] → l.getLast? = some l[l.length - 1]! := fun l => by
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons x xs ih =>
          intro _
          cases xs with
          | nil => simp
          | cons y ys => simpa [List.getLast?_cons_cons] using ih (List.cons_ne_nil _ _)
      exact this uc hne
    simp [UClause.maxDom, UClause.lastStone, hgl]
  have hb_no_pred_ban : ∀ {L' : Nat → Nat → Nat} {p k}, IsVertex3 L' m G p → p ∉ poolDoms →
      (StoneVar.p p k).toNat ∉ banned := fun {_ p k} _ hnp hm => by
    obtain ⟨q, hq, _, heq⟩ := hb_pd _ hm
    exact hnp (by rw [(StoneVar.p.inj (StoneVar.toNat_inj heq)).1]; exact hq)
  have hb_no_r : ∀ k, (StoneVar.r k).toNat ∉ banned := fun k hm => by
    obtain ⟨_, _, _, heq⟩ := hb_pd _ hm; simp [StoneVar.toNat] at heq; omega
  have hb_side_pred : ∀ (t : Nat) (p k : Nat), IsVertex3 L m G p → p ∉ poolDoms →
      (StoneVar.p p k).toNat ∉ ((rLit uc[t]!.2).var :: banned) :=
    fun _ _ _ h3 hnp hm => by
      rcases List.mem_cons.mp hm with heq | hbm
      · simp [rLit, StoneVar.toNat] at heq; omega
      · exact hb_no_pred_ban h3 hnp hbm
  have hb_side_r : ∀ (t : Nat) k, (StoneVar.r k).toNat ∈ ((rLit uc[t]!.2).var :: banned) →
      k = uc[t]!.2 ∨ ∃ q ∈ ([] : List Nat), k = uc[q]!.2 := fun _ k hk => by
    rcases List.mem_cons.mp hk with heq | hbm
    · exact Or.inl (StoneVar.r.inj (StoneVar.toNat_inj heq))
    · exact absurd hbm (hb_no_r k)
  have hup_last : ∀ (t : Nat), t = uc.length - 1 → L uc.maxDom uc.lastStone < 3 →
      (buildB2SideTree G m L uc t []).2 uc.maxDom uc.lastStone = L uc.maxDom uc.lastStone + 1 := by
    intro t ht hlt3
    subst ht
    dsimp only [buildB2SideTree]
    rw [List.isEmpty_nil, ite_true_of rfl, ← hmax_last.1, ← hmax_last.2, ite_true_of hlt3]
    dsimp only [bumpL]
    rw [ite_true_of ⟨rfl, rfl⟩]
    have := hmatch.1 uc.maxDom uc.lastStone
    omega
  dsimp only [res, buildNonExtendible]
  by_cases hlen1 : uc.length ≤ 1
  · rw [ite_true_of hlen1]
    have huc_len1 : uc.length = 1 := by omega
    have hb2 : inB2 G uc 0 = true := by
      simpa [huc_len1] using last_inB2 hs hmax (fun _ => h0) huc_pos
    have hb2s := buildB2SideTree_spec hwf hne hno hm2 hmatch hb2 (fun _ h => by simp at h)
      (hb_side_pred 0) (hb_side_r 0)
    have hst0 := hst uc[0]! (by rw [getElem!_pos uc 0 huc_pos]; exact List.getElem_mem huc_pos)
    have hL_root : Clause.Eqv (buildB2SideTree G m L uc 0 []).1.root
        ([npLit 1 uc[0]!.2] ++ [rLit uc[0]!.2]) := by
      intro l
      have hl := hb2s.2.2.1 l
      simp only [List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_append, h0] at hl ⊢
      rw [hl]
    have hnot_neg : nrLit uc[0]!.2 ∉ ([npLit 1 uc[0]!.2] : Clause) := by simp
    have hnp_r : ∀ l ∈ ([npLit 1 uc[0]!.2] : Clause), l ≠ rLit uc[0]!.2 := by
      intro l hl; simp at hl; subst hl; simp
    have hroot_eqv : Clause.Eqv uc.toClause ([npLit 1 uc[0]!.2] ++ [npLit 1 uc[0]!.2]) := by
      cases huc : uc with
      | nil => exact absurd huc hne
      | cons p0 ps =>
        have hps : ps = [] := by
          cases ps with
          | nil => rfl
          | cons _ _ => simp [huc] at huc_len1
        subst hps
        have hp01 : p0.1 = 1 := by simpa [huc] using h0
        intro l; dsimp only [UClause.toClause]; simp [hp01]
    have hcomb := fig7SinkCombine hst0 hb2s.1 hb2s.2.1 hL_root hnot_neg hnp_r
      (hb_no_r uc[0]!.2) hroot_eqv
    have hsz22 : (ResTree.node (rLit uc[0]!.2) uc.toClause (buildB2SideTree G m L uc 0 []).1
        (.axiomLeaf (stoneSinkClause uc[0]!.2))).size ≤ 22 * G.N * m * m := by
      have hs1 := hb2s.2.2.2.1
      have hm1 : 1 * (22 * m * m) ≤ G.N * (22 * m * m) := Nat.mul_le_mul_right _ G.N_pos
      have hmul_assoc : G.N * (22 * m * m) = 22 * G.N * m * m := by
        calc G.N * (22 * m * m) = G.N * (22 * (m * m)) := by rw [Nat.mul_assoc 22]
          _ = 22 * (G.N * (m * m)) := Nat.mul_left_comm G.N 22 (m * m)
          _ = 22 * G.N * m * m := by simp only [Nat.mul_assoc]
      have hm_le : 6 * m * m + 2 * m + 3 ≤ 22 * m * m := by
        have h1 : 2 * m + 3 ≤ 4 * m * m := by
          have : 4 * m * 2 ≤ 4 * m * m := Nat.mul_le_mul_left (4 * m) hm2
          omega
        have h2 : 10 * (m * m) ≤ 22 * (m * m) := Nat.mul_le_mul_right _ (by decide)
        have h3 : 6 * m * m + 4 * m * m = 10 * (m * m) := by
          simp only [← Nat.add_mul, Nat.mul_assoc]
        have h4 : 22 * m * m = 22 * (m * m) := Nat.mul_assoc 22 m m
        omega
      dsimp only [ResTree.size]
      calc 1 + (buildB2SideTree G m L uc 0 []).1.size + 1
        _ ≤ 6 * m * m + 2 * m + 3 := by omega
        _ ≤ 22 * m * m := hm_le
        _ = 1 * (22 * m * m) := (Nat.one_mul _).symm
        _ ≤ G.N * (22 * m * m) := hm1
        _ = 22 * G.N * m * m := hmul_assoc
    refine ⟨hcomb.1, hcomb.2.1, hcomb.2.2.1, hsz22, hb2s.2.2.2.2.1, fun a b hne' => ?_,
      hup_last 0 (by omega), ?_⟩
    · obtain ⟨ha, hb⟩ := hb2s.2.2.2.2.2.1 a b hne'
      exact ⟨ha.trans (by simp [hmax_last.1, huc_len1]),
        hb.trans (by simp [hmax_last.2, huc_len1])⟩
    · exact hb2s.2.2.2.2.2.2.mono fun d hd => by
        dsimp only [ResTree.postorderLearned] at hd ⊢
        rcases List.mem_append.mp hd with h1 | h0'
        · exact List.mem_append_left _ (ResTree.mem_learnedClauses_left h1)
        · exact List.mem_append_right _ h0'
  · rw [ite_false_of hlen1]
    have h1 : 1 < uc.length := by omega
    let t1 := uc.length - 1
    have hb2 : inB2 G uc t1 = true := last_inB2 hs hmax (fun _ => h0) huc_pos
    have hb1 : inB G uc t1 = true := by
      dsimp only [inB2] at hb2; simp only [Bool.and_eq_true] at hb2; exact hb2.1.1
    have hb2s := buildB2SideTree_spec hwf hne hno hm2 hmatch hb2 (fun _ h => by simp at h)
      (hb_side_pred t1) (hb_side_r t1)
    let L1 := (buildB2SideTree G m L uc t1 []).2
    let lrn1 := (buildB2SideTree G m L uc t1 []).1.postorderLearned .regRTI learned
    have hwf1 : WellFormedUnfinished G m L1 uc poolDoms := hwf.mono hb2s.2.2.2.2.1
    have hno1 : chooseNextVertex G m L1 uc = none := chooseNextVertex_none_mono hb2s.2.2.2.2.1 hno
    have hm1 : MapMatchesLearned G m lrn1 L1 := hb2s.2.2.2.2.2.2
    have hpred_mem : ∀ ℓ, ℓ < uc.length → isBypassed uc ℓ = false → inB G uc ℓ = false →
        findVertexIdx uc (G.pred1 uc[ℓ]!.1) ≠ none ∧ findVertexIdx uc (G.pred2 uc[ℓ]!.1) ≠ none :=
      fun ℓ hℓ hnb hnf => by
        dsimp only [inB] at hnf
        rw [decide_eq_true hℓ, hnb] at hnf
        simp only [Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at hnf
        exact ⟨fun h => by rw [h] at hnf; simp at hnf,
          fun h => by rw [h] at hnf; simp at hnf⟩
    have hD := buildSubGraphDAG_spec hs (fun _ => h0) hmax hst hpred_mem
    obtain ⟨tail, hts_eq, htail_ne⟩ := tIndices_head_tail hs hmax (fun _ => h0) h1
    have htail_eq : (tIndices G uc).tail = tail := by rw [hts_eq]; rfl
    have hsplit_t : [t1] ++ tail = tIndices G uc := by rw [hts_eq]; rfl
    have htail_spec := buildNonExtendibleTail_spec hwf1 h1 hno1 hm2 hm1 hD.1 hD.2.1 hD.2.2.1
      hD.2.2.2 (fun _ _ => hb_no_pred_ban) hb_no_r tail [t1] hsplit_t htail_ne
    have hreg_r : (buildNonExtendibleTail G m L1 uc (buildSubGraphDAG G uc).1
        (buildSubGraphDAG G uc).2 [t1] (tIndices G uc).tail).IsRegularFrom
        ((rLit uc[t1]!.2).var :: banned) := by
      rw [htail_eq]
      refine ResTree.IsRegularFrom.mono (fun v hv => ?_) htail_spec.2.1
      rcases List.mem_cons.mp hv with rfl | hbm
      · exact List.mem_append_right _ (by simp [rLit])
      · exact List.mem_append_left _ hbm
    have hmem_nrR : nrLit uc[t1]!.2 ∈
        fClause G uc ([] ++ [t1]) (tail.length == 1) := by
      dsimp only [fClause, List.nil_append]
      by_cases hc0 : ((tail.length == 1) && !inB G uc 0) = true
      · rw [ite_true_of hc0]
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc0
        have htail_0 : tail = [0] := by
          cases tail with
          | nil => exact absurd rfl htail_ne
          | cons a as =>
            have has : as = [] := by cases as with | nil => rfl | cons _ _ => simp at hc0
            subst has
            have hm0 : 0 ∈ tIndices G uc := mem_tIndices_iff.mpr ⟨by omega, Or.inr rfl⟩
            rw [hts_eq] at hm0
            rcases List.mem_cons.mp hm0 with h0t | ha
            · omega
            · simp at ha; subst ha; rfl
        have ht1_mem : t1 ∈ tIndices G uc := mem_tIndices_iff.mpr ⟨by omega, Or.inl hb1⟩
        have ht1_min : ∀ z ∈ tIndices G uc, 0 < z → t1 ≤ z := fun z hz hz0 => by
          rw [hts_eq, htail_0] at hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Nat.le_refl _
          · simp at hz'; omega
        exact lemma411_c hwf hne ht1_mem (by omega) ht1_min
      · rw [ite_false_of hc0]; simp
    have hsub_f : ∀ l ∈ fClause G uc ([] ++ [t1]) (tail.length == 1),
        l ≠ nrLit uc[t1]!.2 → l ∈ fClause G uc [] false := fun l hl hne_l => by
      dsimp only [fClause, List.nil_append] at hl
      split at hl
      · next hc0 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc0
        have htail_0 : tail = [0] := by
          cases tail with
          | nil => exact absurd rfl htail_ne
          | cons a as =>
            have has : as = [] := by cases as with | nil => rfl | cons _ _ => simp at hc0
            subst has
            have hm0 : 0 ∈ tIndices G uc := mem_tIndices_iff.mpr ⟨by omega, Or.inr rfl⟩
            rw [hts_eq] at hm0
            rcases List.mem_cons.mp hm0 with h0t | ha
            · omega
            · simp at ha; subst ha; rfl
        obtain ⟨q, hq, hq0, rfl⟩ := lemma411_d hwf hne
          (mem_tIndices_iff.mpr ⟨by omega, Or.inr rfl⟩) hl
        rw [hts_eq, htail_0] at hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd rfl hne_l
        · simp at hq'; omega
      · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
        obtain ⟨q, rfl, rfl⟩ := hl
        exact absurd rfl hne_l
    have hL_root : Clause.Eqv (buildB2SideTree G m L uc t1 []).1.root
        (cClause G uc t1 ++ fClause G uc [] false ++ [rLit uc[t1]!.2]) := by
      have hc := inB2_cClause_eqv hs huc_dom hb2
      intro l
      have hl := hb2s.2.2.1 l
      have hcl := hc l
      dsimp only [fClause]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false, List.map_nil, List.nil_append,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl hcl ⊢
      rw [hl, hcl]
    have hroot_eqv : Clause.Eqv uc.toClause
        (cStarClause G uc (t1 :: tail) ++ fClause G uc [] false) := by
      have hla := (lemma411_a hwf hne).2
      intro l
      dsimp only [fClause]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false, List.map_nil, List.append_nil]
      rw [← hts_eq]
      exact (hla l).symm
    have hcomb := fig7StepCombine hne (fun _ h => by simp at h) hb1 hb2s.1 hb2s.2.1 hL_root
      (by rw [htail_eq]; exact htail_spec.1) hreg_r
      (by rw [htail_eq]; exact htail_spec.2.2.1)
      (hb_no_r uc[t1]!.2) hmem_nrR hsub_f uc.toClause hroot_eqv
    have hts_len : (tIndices G uc).length ≤ G.N := by
      dsimp only [tIndices]; rw [List.length_reverse]
      exact Nat.le_trans (List.length_filter_le _ _)
        (by rw [List.length_range]; exact Nat.le_trans huc_len_le (Nat.le_of_lt G.n_lt_N))
    have htail_len : 1 + tail.length ≤ G.N := by
      have : (tIndices G uc).length = 1 + tail.length := by rw [hts_eq]; simp; omega
      omega
    have hsz22 : (ResTree.node (rLit uc[t1]!.2) uc.toClause
        (buildB2SideTree G m L uc t1 []).1
        (buildNonExtendibleTail G m L1 uc (buildSubGraphDAG G uc).1
          (buildSubGraphDAG G uc).2 [t1] (tIndices G uc).tail)).size ≤ 22 * G.N * m * m := by
      have hs1 := hb2s.2.2.2.1
      have hs2 := htail_spec.2.2.2
      have hb_m : 6 * m * m + 2 * m + 1 ≤ 12 * G.n * G.n + 6 * m * m + 4 * m + 4 := by omega
      have hmul : (1 + tail.length) * (12 * G.n * G.n + 6 * m * m + 4 * m + 5) ≤
          G.N * (22 * m * m) :=
        Nat.mul_le_mul htail_len hB_side_le
      have hmul_assoc : G.N * (22 * m * m) = 22 * G.N * m * m := by
        calc G.N * (22 * m * m) = G.N * (22 * (m * m)) := by rw [Nat.mul_assoc 22]
          _ = 22 * (G.N * (m * m)) := Nat.mul_left_comm G.N 22 (m * m)
          _ = 22 * G.N * m * m := by simp only [Nat.mul_assoc]
      dsimp only [ResTree.size]
      rw [htail_eq]
      dsimp only [L1] at hs2
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    refine ⟨hcomb.1, hcomb.2.1, hcomb.2.2.1, hsz22, hb2s.2.2.2.2.1, fun a b hne' => ?_,
      hup_last t1 rfl, ?_⟩
    · obtain ⟨ha, hb⟩ := hb2s.2.2.2.2.2.1 a b hne'
      exact ⟨ha.trans hmax_last.1.symm, hb.trans hmax_last.2.symm⟩
    · exact hm1.mono fun d hd => by
        dsimp only [ResTree.postorderLearned] at hd ⊢
        rcases List.mem_append.mp hd with h1' | h0'
        · exact List.mem_append_left _ (ResTree.mem_learnedClauses_left h1')
        · exact List.mem_append_right _ h0'

/-! ## Section 2: Green-Leaf Potential Bound and `Theorem 1.15` (`buildRegRTI`) -/

/-- Remaining learning budget `∑_{i=1}^n ∑_{j=1}^m (3 - min 3 (L i j))` (`≤ 3 * n * m`). -/
def remBudget (L : Nat → Nat → Nat) (n m : Nat) : Nat :=
  ((range1 n).map fun i => ((range1 m).map fun j => 3 - min 3 (L i j)).sum).sum

private theorem list_sum_le_of_map {α : Type _} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem list_sum_lt_of_mem {α : Type _} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) {a : α} (ha : a ∈ l) (hlt : f a + 1 ≤ g a) :
    (l.map f).sum + 1 ≤ (l.map g).sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hxs := list_sum_le_of_map xs f g (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega
    · have hx := h x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hmem
      omega

private theorem list_sum_map_le_const {α : Type _} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have ha := h a (List.mem_cons_self ..)
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- Upper bound `remBudget L n m ≤ 3 * n * m`. -/
theorem remBudget_le (L : Nat → Nat → Nat) (n m : Nat) : remBudget L n m ≤ 3 * n * m := by
  dsimp only [remBudget]
  have h1 : ∀ i ∈ range1 n, ((range1 m).map fun j => 3 - min 3 (L i j)).sum ≤ 3 * m := by
    intro i _
    calc ((range1 m).map fun j => 3 - min 3 (L i j)).sum
      _ ≤ 3 * (range1 m).length := list_sum_map_le_const _ _ 3 (fun _ _ => by omega)
      _ = 3 * m := by rw [length_range1]
  have h2 := list_sum_map_le_const (range1 n)
    (fun i => ((range1 m).map fun j => 3 - min 3 (L i j)).sum) (3 * m) h1
  rw [length_range1] at h2
  calc ((range1 n).map _).sum
    _ ≤ 3 * m * n := h2
    _ = 3 * n * m := by rw [Nat.mul_assoc, Nat.mul_comm m n, ← Nat.mul_assoc]

/-- Monotonicity of `remBudget` under pointwise non-decreasing learning maps. -/
theorem remBudget_mono {L₁ L₂ : Nat → Nat → Nat} (hle : ∀ a b, L₁ a b ≤ L₂ a b)
    (n m : Nat) : remBudget L₂ n m ≤ remBudget L₁ n m := by
  dsimp only [remBudget]
  refine list_sum_le_of_map _ _ _ fun i _ => list_sum_le_of_map _ _ _ fun j _ => ?_
  have := hle i j
  omega

/-- Strict drop of `remBudget` whenever `L₁ i j < L₂ i j` and `L₁ i j < 3`. -/
theorem remBudget_lt_of_strict {L₁ L₂ : Nat → Nat → Nat} (hle : ∀ a b, L₁ a b ≤ L₂ a b)
    {n m i j : Nat} (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hlt : L₁ i j < L₂ i j) (h3 : L₁ i j < 3) :
    remBudget L₂ n m + 1 ≤ remBudget L₁ n m := by
  dsimp only [remBudget]
  refine list_sum_lt_of_mem _ _ _ (fun a _ => list_sum_le_of_map _ _ _ fun b _ => ?_)
    (mem_range1.mpr ⟨hi1, hin⟩) ?_
  · have := hle a b; omega
  · refine list_sum_lt_of_mem _ _ _ (fun b _ => ?_) (mem_range1.mpr ⟨hj1, hjm⟩) ?_
    · have := hle i b; omega
    · omega

private theorem range1_nodup_local (m : Nat) : (range1 m).Nodup :=
  nodup_map_of_inj (fun a b h => by omega) List.nodup_range

private theorem nextUClause_props (G : StoneDAG) (uc : UClause) (iNext t : Nat) :
    nextUClause G uc iNext t ≠ [] ∧
    (nextUClause G uc iNext t).maxDom = iNext ∧
    (nextUClause G uc iNext t).lastStone = t ∧
    Clause.Eqv (nextUClause G uc iNext t).toClause
      ((nextCt G uc iNext t).toClause ++ [npLit iNext t]) := by
  have hdef : nextUClause G uc iNext t = nextCt G uc iNext t ++ [(iNext, t)] := rfl
  have hne : nextCt G uc iNext t ++ [(iNext, t)] ≠ [] := by
    cases nextCt G uc iNext t <;> simp
  have hgl : (nextCt G uc iNext t ++ [(iNext, t)]).getLast? = some (iNext, t) := by
    induction nextCt G uc iNext t with
    | nil => simp
    | cons x xs ih =>
      rw [List.cons_append]
      cases hxs : xs ++ [(iNext, t)] with
      | nil => simp at hxs
      | cons y ys =>
        rw [List.getLast?_cons_cons, ← hxs]
        exact ih
  rw [hdef]
  refine ⟨hne, ?_, ?_, ?_⟩
  · dsimp only [UClause.maxDom]; rw [hgl]
  · dsimp only [UClause.lastStone]; rw [hgl]
  · intro l; dsimp only [UClause.toClause]; rw [List.map_append]; rfl

private theorem exists_lt3_of_not_isVertex3 {L : Nat → Nat → Nat} {m : Nat} {G : StoneDAG}
    {i : Nat} (_hin : i ≤ G.n) (hn3 : ¬ IsVertex3 L m G i) :
    ∃ t ∈ range1 m, L i t < 3 := by
  cases hf : (range1 m).find? (fun j => decide (L i j < 3)) with
  | some t =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    exact ⟨t, hm, by simpa using hp⟩
  | none =>
    exfalso
    apply hn3
    refine Or.inr fun j hj1 hjm => ?_
    have hnone := List.find?_eq_none.mp hf j (mem_range1.mpr ⟨hj1, hjm⟩)
    simp only [decide_eq_true_eq] at hnone
    omega

/-- Left-to-right `Figure 6` stone fold across a remaining tail of `range1 m`, parameterized by the
recursive child builder `stepFn`. -/
def buildRegRTIFold (G : StoneDAG) (iNext : Nat) (uc : UClause)
    (stepFn : (Nat → Nat → Nat) → UClause → ResTree × (Nat → Nat → Nat))
    (base : Clause) (Lcur : Nat → Nat → Nat) (tLeft : ResTree) :
    List Nat → ResTree × (Nat → Nat → Nat)
  | [] => (tLeft, Lcur)
  | t :: rest =>
    let uc' := nextUClause G uc iNext t
    let child := stepFn Lcur uc'
    let nextBase := base ++ (nextCt G uc iNext t).toClause
    let node := ResTree.node (pLit iNext t) (nextBase ++ rest.map (pLit iNext)) tLeft child.1
    buildRegRTIFold G iNext uc stepFn nextBase child.2 node rest

private theorem buildRegRTIFold_spec {G : StoneDAG} {m iNext fuelChild : Nat}
    {uc : UClause} {poolDoms : List Nat} (_hm2 : 2 ≤ m) (_hNm : G.N ≤ m)
    (hi1 : 1 ≤ iNext) (hin : iNext ≤ G.n)
    (huc_gt : ∀ p ∈ uc, p.1 < iNext) (hpd_lt : ∀ q ∈ poolDoms, q < iNext)
    (stepFn : (Nat → Nat → Nat) → UClause → ResTree × (Nat → Nat → Nat))
    (hstep_spec : ∀ (Lcur : Nat → Nat → Nat) (learnedCur : List Clause)
        (bannedCur : List Nat) (t : Nat),
      1 ≤ t → t ≤ m →
      MapMatchesLearned G m learnedCur Lcur →
      WellFormedUnfinished G m Lcur (nextUClause G uc iNext t) (iNext :: poolDoms) →
      (∀ v ∈ bannedCur, ∃ q ∈ iNext :: poolDoms, ∃ s, v = (StoneVar.p q s).toNat) →
      let child := stepFn Lcur (nextUClause G uc iNext t)
      child.1.ValidDeriv .regRTI (stoneClauses G m) learnedCur ∧
      child.1.IsRegularFrom bannedCur ∧
      Clause.Eqv child.1.root (nextUClause G uc iNext t).toClause ∧
      (∀ a b, Lcur a b ≤ child.2 a b) ∧
      (Lcur iNext t < 3 → remBudget child.2 G.n m + 1 ≤ remBudget Lcur G.n m) ∧
      child.1.size ≤
        (fuelChild * m * (remBudget Lcur G.n m - remBudget child.2 G.n m) + 1) *
          (22 * G.N * m * m + m + 2) ∧
      MapMatchesLearned G m (child.1.postorderLearned .regRTI learnedCur) child.2)
    {L₀ : Nat → Nat → Nat} (hwf₀ : WellFormedUnfinished G m L₀ uc poolDoms)
    (hch₀ : chooseNextVertex G m L₀ uc = some iNext)
    (rem : List Nat) :
    ∀ (done : List Nat) (base : Clause) (Lcur : Nat → Nat → Nat)
      (learnedCur : List Clause) (banned : List Nat) (tLeft : ResTree),
      done ++ rem = range1 m → rem.Nodup →
      Clause.Eqv base (done.flatMap (fun s => (nextCt G uc iNext s).toClause)) →
      (∀ l ∈ base, ∃ p ∈ uc, l = npLit p.1 p.2) →
      (∀ a b, L₀ a b ≤ Lcur a b) →
      MapMatchesLearned G m (tLeft.postorderLearned .regRTI learnedCur) Lcur →
      (∀ v ∈ banned, ∃ q ∈ poolDoms, ∃ s, v = (StoneVar.p q s).toNat) →
      tLeft.ValidDeriv .regRTI (stoneClauses G m) learnedCur →
      tLeft.IsRegularFrom (banned ++ rem.map (fun s => (StoneVar.p iNext s).toNat)) →
      Clause.Eqv tLeft.root (base ++ rem.map (pLit iNext)) →
      let res := buildRegRTIFold G iNext uc stepFn base Lcur tLeft rem
      res.1.ValidDeriv .regRTI (stoneClauses G m) learnedCur ∧
      res.1.IsRegularFrom banned ∧
      Clause.Eqv res.1.root ((range1 m).flatMap (fun s => (nextCt G uc iNext s).toClause)) ∧
      (∀ a b, Lcur a b ≤ res.2 a b) ∧
      (∀ t', t' ∈ rem → Lcur iNext t' < 3 → remBudget res.2 G.n m + 1 ≤ remBudget Lcur G.n m) ∧
      res.1.size ≤ tLeft.size +
        (fuelChild * m * (remBudget Lcur G.n m - remBudget res.2 G.n m) + rem.length) *
          (22 * G.N * m * m + m + 2) + rem.length ∧
      MapMatchesLearned G m (res.1.postorderLearned .regRTI learnedCur) res.2 := by
  induction rem with
  | nil =>
    intro done base Lcur learnedCur banned tLeft hsplit _ hbase _ _ hm _ hLv hLr hLroot
    rw [List.append_nil] at hsplit; subst hsplit
    dsimp only [buildRegRTIFold]
    refine ⟨hLv, by simpa using hLr, Clause.eqv_trans (by simpa using hLroot) hbase,
      fun _ _ => Nat.le_refl _, fun _ ht => by simp at ht, by simp only [List.length_nil]; omega, hm⟩
  | cons t rest ih =>
    intro done base Lcur learnedCur banned tLeft hsplit hnd hbase hbase_lt hle₀ hm
      hb_pd hLv hLr hLroot
    dsimp only [buildRegRTIFold]
    rcases List.nodup_cons.mp hnd with ⟨ht_not_rest, hnd_rest⟩
    have ht_mem : t ∈ range1 m := by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨ht1, htm⟩ := mem_range1.mp ht_mem
    have hwf_child : WellFormedUnfinished G m Lcur (nextUClause G uc iNext t) (iNext :: poolDoms) :=
      nextUClause_wellFormed hwf₀ hle₀ hch₀ ht1 htm
    let ban_child := banned ++ (t :: rest).map (fun s => (StoneVar.p iNext s).toNat)
    have hban_child : ∀ v ∈ ban_child, ∃ q ∈ iNext :: poolDoms, ∃ s, v = (StoneVar.p q s).toNat := by
      intro v hv
      rcases List.mem_append.mp hv with hb | hp
      · obtain ⟨q, hq, s, rfl⟩ := hb_pd v hb
        exact ⟨q, List.mem_cons_of_mem _ hq, s, rfl⟩
      · rw [List.mem_map] at hp; obtain ⟨s, _, rfl⟩ := hp
        exact ⟨iNext, List.mem_cons_self .., s, rfl⟩
    have hcs := hstep_spec Lcur (tLeft.postorderLearned .regRTI learnedCur) ban_child t ht1 htm hm
      hwf_child hban_child
    have ht_not_banned : (StoneVar.p iNext t).toNat ∉ banned := fun hmem => by
      obtain ⟨q, hq, s, heq⟩ := hb_pd _ hmem
      have := hpd_lt q hq
      have hqi := (StoneVar.p.inj (StoneVar.toNat_inj heq)).1
      omega
    have huc_props := nextUClause_props G uc iNext t
    have hstep := fig6CombineStep hbase_lt huc_gt hLroot hLv hLr hcs.1 hcs.2.1
      (Clause.eqv_trans hcs.2.2.1 huc_props.2.2.2) ht_not_rest ht_not_banned
    let nextBase := base ++ (nextCt G uc iNext t).toClause
    let node := ResTree.node (pLit iNext t) (nextBase ++ rest.map (pLit iNext)) tLeft
      (stepFn Lcur (nextUClause G uc iNext t)).1
    have hsplit' : (done ++ [t]) ++ rest = range1 m := by rw [List.append_assoc]; exact hsplit
    have hbase' : Clause.Eqv nextBase ((done ++ [t]).flatMap (fun s => (nextCt G uc iNext s).toClause)) := by
      intro l; dsimp only [nextBase]
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [List.mem_append, hbase l]
    have hbase_lt' : ∀ l ∈ nextBase, ∃ p ∈ uc, l = npLit p.1 p.2 := fun l hl => by
      rcases List.mem_append.mp hl with hb | hct
      · exact hbase_lt l hb
      · dsimp only [UClause.toClause] at hct; rw [List.mem_map] at hct
        obtain ⟨p, hp, rfl⟩ := hct
        exact ⟨p, nextCt_subset hp, rfl⟩
    have hle₀' : ∀ a b, L₀ a b ≤ (stepFn Lcur (nextUClause G uc iNext t)).2 a b :=
      fun a b => Nat.le_trans (hle₀ a b) (hcs.2.2.2.1 a b)
    have hm_node : MapMatchesLearned G m (node.postorderLearned .regRTI learnedCur)
        (stepFn Lcur (nextUClause G uc iNext t)).2 :=
      MapMatchesLearned.mono hstep.2.2.2.1 hcs.2.2.2.2.2.2
    have hih := ih (done ++ [t]) nextBase (stepFn Lcur (nextUClause G uc iNext t)).2
      learnedCur banned node hsplit' hnd_rest hbase' hbase_lt'
      hle₀' hm_node hb_pd hstep.1 hstep.2.1 hstep.2.2.1
    dsimp only [nextBase, node] at hih
    refine ⟨hih.1, hih.2.1, hih.2.2.1,
      fun a b => Nat.le_trans (hcs.2.2.2.1 a b) (hih.2.2.2.1 a b), ?_, ?_, hih.2.2.2.2.2.2⟩
    · intro t' ht' h3'
      rcases List.mem_cons.mp ht' with rfl | hrest
      · have h1 := hcs.2.2.2.2.1 h3'
        have h2 := remBudget_mono hih.2.2.2.1 G.n m
        omega
      · by_cases hlt' : (stepFn Lcur (nextUClause G uc iNext t)).2 iNext t' < 3
        · have h1 := hih.2.2.2.2.1 t' hrest hlt'
          have h2 := remBudget_mono hcs.2.2.2.1 G.n m
          omega
        · have hstrict : Lcur iNext t' < (stepFn Lcur (nextUClause G uc iNext t)).2 iNext t' := by omega
          have ht'_mem : t' ∈ range1 m := by
            rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hrest)
          obtain ⟨ht'1, ht'm⟩ := mem_range1.mp ht'_mem
          have h1 := remBudget_lt_of_strict hcs.2.2.2.1 hi1 hin ht'1 ht'm hstrict h3'
          have h2 := remBudget_mono hih.2.2.2.1 G.n m
          omega
    · let res := buildRegRTIFold G iNext uc stepFn nextBase
        (stepFn Lcur (nextUClause G uc iNext t)).2 node rest
      let B := 22 * G.N * m * m + m + 2
      have hrb1 := remBudget_mono hcs.2.2.2.1 G.n m
      have hrb2 := remBudget_mono hih.2.2.2.1 G.n m
      have hsz_node : node.size = tLeft.size + (stepFn Lcur (nextUClause G uc iNext t)).1.size + 1 :=
        hstep.2.2.2.2
      dsimp only [node] at hsz_node
      have hsz_c := hcs.2.2.2.2.2.1
      have hsz_r := hih.2.2.2.2.2.1
      have hsub :
          (remBudget Lcur G.n m -
              remBudget (stepFn Lcur (nextUClause G uc iNext t)).2 G.n m) +
            (remBudget (stepFn Lcur (nextUClause G uc iNext t)).2 G.n m -
              remBudget res.2 G.n m) =
            remBudget Lcur G.n m - remBudget res.2 G.n m := by
        dsimp only [res, nextBase, node] at hrb2 ⊢; omega
      have hcoeff :
          (fuelChild * m * (remBudget Lcur G.n m -
              remBudget (stepFn Lcur (nextUClause G uc iNext t)).2 G.n m) + 1) +
            (fuelChild * m * (remBudget (stepFn Lcur (nextUClause G uc iNext t)).2 G.n m -
              remBudget res.2 G.n m) + rest.length) =
          fuelChild * m * (remBudget Lcur G.n m - remBudget res.2 G.n m) + (t :: rest).length := by
        rw [List.length_cons, ← hsub, Nat.mul_add (fuelChild * m)]
        omega
      have hmul_comb :
          (fuelChild * m * (remBudget Lcur G.n m -
              remBudget (stepFn Lcur (nextUClause G uc iNext t)).2 G.n m) + 1) * B +
            (fuelChild * m * (remBudget (stepFn Lcur (nextUClause G uc iNext t)).2 G.n m -
              remBudget res.2 G.n m) + rest.length) * B =
          (fuelChild * m * (remBudget Lcur G.n m - remBudget res.2 G.n m) + (t :: rest).length) * B := by
        rw [← Nat.add_mul, hcoeff]
      dsimp only [res, nextBase, node, B] at hsz_r hmul_comb ⊢
      rw [List.length_cons] at hmul_comb ⊢
      omega

/-- Mutual recursive `Figure 6` + `Lemma 4.6` builder for `uc ≠ []` (`Theorem 1.15`). -/
def buildRegRTIAux (G : StoneDAG) (m : Nat) :
    Nat → (Nat → Nat → Nat) → UClause → ResTree × (Nat → Nat → Nat)
  | 0, L, uc => buildNonExtendible G m L uc
  | fuel + 1, L, uc =>
    match chooseNextVertex G m L uc with
    | none => buildNonExtendible G m L uc
    | some iNext =>
      buildRegRTIFold G iNext uc (buildRegRTIAux G m fuel) [] L
        (.axiomLeaf (stoneVertexClause m iNext)) (range1 m)

private theorem buildRegRTIAux_spec {G : StoneDAG} {m : Nat} (hm2 : 2 ≤ m) (hNm : G.N ≤ m) :
    ∀ (fuel : Nat) (L : Nat → Nat → Nat) (uc : UClause) (poolDoms : List Nat)
      (learned : List Clause) (banned : List Nat),
      G.n - uc.maxDom ≤ fuel →
      uc ≠ [] →
      WellFormedUnfinished G m L uc poolDoms →
      MapMatchesLearned G m learned L →
      (∀ v ∈ banned, ∃ q ∈ poolDoms, ∃ s, v = (StoneVar.p q s).toNat) →
      let res := buildRegRTIAux G m fuel L uc
      res.1.ValidDeriv .regRTI (stoneClauses G m) learned ∧
      res.1.IsRegularFrom banned ∧
      Clause.Eqv res.1.root uc.toClause ∧
      (∀ a b, L a b ≤ res.2 a b) ∧
      (L uc.maxDom uc.lastStone < 3 → remBudget res.2 G.n m + 1 ≤ remBudget L G.n m) ∧
      res.1.size ≤
        (fuel * m * (remBudget L G.n m - remBudget res.2 G.n m) + 1) *
          (22 * G.N * m * m + m + 2) ∧
      MapMatchesLearned G m (res.1.postorderLearned .regRTI learned) res.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro L uc poolDoms learned banned hfuel hne hwf hmatch hb_pd
    have hwf' := hwf
    dsimp only [WellFormedUnfinished] at hwf'; rw [ite_false_of hne] at hwf'
    obtain ⟨hs, h0, hmax, hst, _, _, _, _⟩ := hwf'
    have hno : chooseNextVertex G m L uc = none := by
      cases hc : chooseNextVertex G m L uc with
      | none => rfl
      | some iNext =>
        have hsp := chooseNextVertex_spec hne hc
        omega
    have hne_spec := buildNonExtendible_spec hwf hne hno hm2 hNm hmatch hb_pd
    refine ⟨hne_spec.1, hne_spec.2.1, hne_spec.2.2.1, hne_spec.2.2.2.2.1, ?_, ?_,
      hne_spec.2.2.2.2.2.2.2⟩
    · intro h3
      have hup := hne_spec.2.2.2.2.2.2.1 h3
      have huc_pos : 0 < uc.length := by cases uc with | nil => exact absurd rfl hne | cons _ _ => simp
      have hgl : uc.getLast? = some uc[uc.length - 1]! := by
        have : ∀ (l : UClause), l ≠ [] → l.getLast? = some l[l.length - 1]! := fun l => by
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons x xs ih =>
            intro _; cases xs with
            | nil => simp
            | cons y ys => simpa [List.getLast?_cons_cons] using ih (List.cons_ne_nil _ _)
        exact this uc hne
      have hmax1 : 1 ≤ uc.maxDom := by
        have := UClause.idx_lt_vertex hs (fun _ => by rw [h0]; exact Nat.le_refl 1)
          (by omega : uc.length - 1 < uc.length)
        rw [UClause.maxDom_eq_last hne]; omega
      have hlast_st : 1 ≤ uc.lastStone ∧ uc.lastStone ≤ m := by
        have hm := hst uc[uc.length - 1]!
          (by rw [getElem!_pos uc (uc.length - 1) (by omega)]; exact List.getElem_mem (by omega))
        rw [UClause.lastStone_eq_last hne]; exact hm
      exact remBudget_lt_of_strict hne_spec.2.2.2.2.1 hmax1 hmax hlast_st.1 hlast_st.2
        (by omega) h3
    · have hsz := hne_spec.2.2.2.1
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      calc (buildRegRTIAux G m 0 L uc).1.size
        _ ≤ 22 * G.N * m * m + m + 2 := by dsimp only [buildRegRTIAux]; omega
  | succ fuel' ih =>
    intro L uc poolDoms learned banned hfuel hne hwf hmatch hb_pd
    have hwf' := hwf
    dsimp only [WellFormedUnfinished] at hwf'; rw [ite_false_of hne] at hwf'
    obtain ⟨hs, h0, hmax, hst, hpd, _, _, _⟩ := hwf'
    dsimp only [buildRegRTIAux]
    cases hch : chooseNextVertex G m L uc with
    | none =>
      have hne_spec := buildNonExtendible_spec hwf hne hch hm2 hNm hmatch hb_pd
      refine ⟨hne_spec.1, hne_spec.2.1, hne_spec.2.2.1, hne_spec.2.2.2.2.1, ?_, ?_,
        hne_spec.2.2.2.2.2.2.2⟩
      · intro h3
        have hup := hne_spec.2.2.2.2.2.2.1 h3
        have huc_pos : 0 < uc.length := by cases uc with | nil => exact absurd rfl hne | cons _ _ => simp
        have hgl : uc.getLast? = some uc[uc.length - 1]! := by
          have : ∀ (l : UClause), l ≠ [] → l.getLast? = some l[l.length - 1]! := fun l => by
            induction l with
            | nil => intro h; exact absurd rfl h
            | cons x xs ih =>
              intro _; cases xs with
              | nil => simp
              | cons y ys => simpa [List.getLast?_cons_cons] using ih (List.cons_ne_nil _ _)
          exact this uc hne
        have hmax1 : 1 ≤ uc.maxDom := by
          have := UClause.idx_lt_vertex hs (fun _ => by rw [h0]; exact Nat.le_refl 1)
            (by omega : uc.length - 1 < uc.length)
          rw [UClause.maxDom_eq_last hne]; omega
        have hlast_st : 1 ≤ uc.lastStone ∧ uc.lastStone ≤ m := by
          have hm := hst uc[uc.length - 1]!
            (by rw [getElem!_pos uc (uc.length - 1) (by omega)]; exact List.getElem_mem (by omega))
          rw [UClause.lastStone_eq_last hne]; exact hm
        exact remBudget_lt_of_strict hne_spec.2.2.2.2.1 hmax1 hmax hlast_st.1 hlast_st.2
          (by omega) h3
      · have hsz := hne_spec.2.2.2.1
        have hpos : 1 ≤ (fuel' + 1) * m * (remBudget L G.n m -
            remBudget (buildNonExtendible G m L uc).2 G.n m) + 1 := Nat.le_add_left 1 _
        calc (buildNonExtendible G m L uc).1.size
          _ ≤ 22 * G.N * m * m + m + 2 := by omega
          _ = 1 * (22 * G.N * m * m + m + 2) := (Nat.one_mul _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ hpos
    | some iNext =>
      obtain ⟨hi_gt, hi_le, hn3, _, _⟩ := chooseNextVertex_spec hne hch
      have hi1 : 1 ≤ iNext := by
        have huc_pos : 0 < uc.length := by cases uc with | nil => exact absurd rfl hne | cons _ _ => simp
        have h1' := UClause.idx_lt_vertex hs (fun _ => by rw [h0]; exact Nat.le_refl 1)
          (by omega : uc.length - 1 < uc.length)
        have hmax1 : 1 ≤ uc.maxDom := by
          have := UClause.maxDom_eq_last hne
          omega
        omega
      have huc_gt : ∀ p ∈ uc, p.1 < iNext := fun p hp => by
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
        have hle := UClause.le_maxDom hs hk
        rw [← hkeq, ← getElem!_pos uc k hk]
        omega
      have hpd_lt : ∀ q ∈ poolDoms, q < iNext := fun q hq => by
        have := (hpd q hq).2; omega
      have hstep_spec : ∀ (Lcur : Nat → Nat → Nat) (learnedCur : List Clause)
          (bannedCur : List Nat) (t : Nat),
          1 ≤ t → t ≤ m →
          MapMatchesLearned G m learnedCur Lcur →
          WellFormedUnfinished G m Lcur (nextUClause G uc iNext t) (iNext :: poolDoms) →
          (∀ v ∈ bannedCur, ∃ q ∈ iNext :: poolDoms, ∃ s, v = (StoneVar.p q s).toNat) →
          let child := buildRegRTIAux G m fuel' Lcur (nextUClause G uc iNext t)
          child.1.ValidDeriv .regRTI (stoneClauses G m) learnedCur ∧
          child.1.IsRegularFrom bannedCur ∧
          Clause.Eqv child.1.root (nextUClause G uc iNext t).toClause ∧
          (∀ a b, Lcur a b ≤ child.2 a b) ∧
          (Lcur iNext t < 3 → remBudget child.2 G.n m + 1 ≤ remBudget Lcur G.n m) ∧
          child.1.size ≤
            (fuel' * m * (remBudget Lcur G.n m - remBudget child.2 G.n m) + 1) *
              (22 * G.N * m * m + m + 2) ∧
          MapMatchesLearned G m (child.1.postorderLearned .regRTI learnedCur) child.2 := by
        intro Lcur learnedCur bannedCur t _ _ hm_c hwf_c hban_c
        have huc'_props := nextUClause_props G uc iNext t
        have hih := ih Lcur (nextUClause G uc iNext t) (iNext :: poolDoms) learnedCur bannedCur
          (by rw [huc'_props.2.1]; omega) huc'_props.1 hwf_c hm_c hban_c
        rw [huc'_props.2.1, huc'_props.2.2.1] at hih
        exact hih
      have hL_val : (ResTree.axiomLeaf (stoneVertexClause m iNext)).ValidDeriv .regRTI
          (stoneClauses G m) learned :=
        ⟨stoneVertexClause m iNext, stoneVertexClause_mem hi1 (Nat.le_trans hi_le (Nat.le_of_lt G.n_lt_N)),
          Clause.eqv_refl _⟩
      have hL_root : Clause.Eqv (ResTree.axiomLeaf (stoneVertexClause m iNext)).root
          ([] ++ (range1 m).map (pLit iNext)) := by
        intro l; dsimp only [ResTree.root, stoneVertexClause]; rw [List.nil_append]
      have hfold := buildRegRTIFold_spec hm2 hNm hi1 hi_le huc_gt hpd_lt (buildRegRTIAux G m fuel')
        hstep_spec hwf hch (range1 m) [] [] L learned banned
        (.axiomLeaf (stoneVertexClause m iNext)) (List.nil_append _) (range1_nodup_local m)
        (Clause.eqv_refl _) (fun _ h => by simp at h) (fun _ _ => Nat.le_refl _) hmatch hb_pd
        hL_val (by trivial) hL_root
      obtain ⟨t_star, ht_star_mem, ht_star_3⟩ := exists_lt3_of_not_isVertex3 hi_le hn3
      have hdrop : remBudget (buildRegRTIFold G iNext uc (buildRegRTIAux G m fuel') [] L
          (.axiomLeaf (stoneVertexClause m iNext)) (range1 m)).2 G.n m + 1 ≤
          remBudget L G.n m := hfold.2.2.2.2.1 t_star ht_star_mem ht_star_3
      refine ⟨hfold.1, hfold.2.1, Clause.eqv_trans hfold.2.2.1
        (fig6_union_eqv hwf hNm hi_gt hi_le), hfold.2.2.2.1, fun _ => hdrop, ?_,
        hfold.2.2.2.2.2.2⟩
      let B := 22 * G.N * m * m + m + 2
      let Δ := remBudget L G.n m - remBudget (buildRegRTIFold G iNext uc
        (buildRegRTIAux G m fuel') [] L (.axiomLeaf (stoneVertexClause m iNext)) (range1 m)).2 G.n m
      have hsz := hfold.2.2.2.2.2.1
      rw [length_range1] at hsz
      have h1d : 1 ≤ Δ := by dsimp only [Δ]; omega
      have hmd : m ≤ m * Δ := by
        calc m = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * Δ := Nat.mul_le_mul_left m h1d
      have hmb : m + 1 ≤ B := by dsimp only [B]; omega
      have hmul_le : (fuel' * m * Δ + m) * B + (m + 1) ≤
          (fuel' * m * Δ + m * Δ + 1) * B := by
        have h1 : (fuel' * m * Δ + m) * B ≤ (fuel' * m * Δ + m * Δ) * B :=
          Nat.mul_le_mul_right B (by omega)
        rw [Nat.add_mul (fuel' * m * Δ + m * Δ) 1 B, Nat.one_mul]
        omega
      have hrew : fuel' * m * Δ + m * Δ = (fuel' + 1) * m * Δ := by
        rw [Nat.add_mul fuel' 1 m, Nat.one_mul, Nat.add_mul (fuel' * m) m Δ]
      dsimp only [ResTree.size] at hsz
      dsimp only [B, Δ] at hmul_le hrew ⊢
      rw [← hrew]
      omega

/-- Top-level polynomial-size strict `regRTI` refutation builder for `Stone(G, m)`
(`Theorem 1.15`, `m ≥ G.N`). -/
def buildRegRTI (G : StoneDAG) (m : Nat) : ResTree :=
  if m ≤ 1 then stoneRefuteM1 G
  else if G.n = 0 then stoneRefuteN0 m
  else
    (buildRegRTIFold G 1 [] (buildRegRTIAux G m (G.n - 1)) [] (fun _ _ => 0)
      (.axiomLeaf (stoneVertexClause m 1)) (range1 m)).1

/-- **Theorem 1.15 (`BussK14`):** for every Stone DAG `G` and every `m ≥ G.N`, `Stone(G, m)`
admits a strict non-degenerate `regRTI` refutation of size at most `75 * G.N^3 * m^4`. -/
theorem bussK14_stone_regRTI_poly (G : StoneDAG) (m : Nat) (hNm : G.N ≤ m) :
    ∃ t : ResTree, IsRegRTI (stoneClauses G m) t [] ∧
      t.size ≤ 75 * (G.N * G.N * G.N) * (m * m * m * m) := by
  have hN1 : 1 ≤ G.N := G.N_pos
  have hm1 : 1 ≤ m := Nat.le_trans hN1 hNm
  by_cases hm_le1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    refine ⟨stoneRefuteM1 G, stoneRefuteM1_valid .regRTI G, ?_⟩
    rw [stoneRefuteM1_size]
    have hN3 : 1 ≤ G.N * G.N * G.N := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hN1 hN1) hN1; omega
    calc 7 ≤ 75 * 1 * 1 := by decide
      _ ≤ 75 * (G.N * G.N * G.N) * (1 * 1 * 1 * 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 75 hN3)
  · have hm2 : 2 ≤ m := by omega
    by_cases hn0 : G.n = 0
    · refine ⟨stoneRefuteN0 m, stoneRefuteN0_valid .regRTI G hn0 m hm1, ?_⟩
      rw [stoneRefuteN0_size]
      have hN3 : 1 ≤ G.N * G.N * G.N := by
        have := Nat.mul_le_mul (Nat.mul_le_mul hN1 hN1) hN1; omega
      have hm_m4 : 4 * m + 1 ≤ 75 * (m * m * m * m) := by
        have hm2' : m ≤ m * m := by
          calc m = m * 1 := (Nat.mul_one m).symm
            _ ≤ m * m := Nat.mul_le_mul_left m hm1
        have hm4' : m ≤ m * m * m * m := by
          calc m ≤ m * m := hm2'
            _ = (m * m) * 1 * 1 := by simp
            _ ≤ (m * m) * m * m := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm1) hm1
            _ = m * m * m * m := by simp only [Nat.mul_assoc]
        calc 4 * m + 1 ≤ 5 * m := by omega
          _ ≤ 75 * (m * m * m * m) := Nat.mul_le_mul (by decide) hm4'
      calc 4 * m + 1
        _ ≤ 75 * (m * m * m * m) := hm_m4
        _ = 75 * 1 * (m * m * m * m) := by simp
        _ ≤ 75 * (G.N * G.N * G.N) * (m * m * m * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 75 hN3)
    · have hn1 : 1 ≤ G.n := by omega
      let L₀ : Nat → Nat → Nat := fun _ _ => 0
      have hwf₀ : WellFormedUnfinished G m L₀ [] [] := by dsimp only [WellFormedUnfinished]; simp
      have hch₀ : chooseNextVertex G m L₀ [] = some 1 := by
        dsimp only [chooseNextVertex]; rw [ite_true_of rfl, ite_true_of hn1]
      have hm₀ : MapMatchesLearned G m [] L₀ := by
        refine ⟨fun _ _ => by decide, fun _ _ _ _ _ _ => ?_⟩
        exact ⟨fun h => by dsimp only [L₀] at h; omega, fun h => by dsimp only [L₀] at h; omega,
          fun h => by dsimp only [L₀] at h; omega⟩
      have hstep_spec : ∀ (Lcur : Nat → Nat → Nat) (learnedCur : List Clause)
          (bannedCur : List Nat) (t : Nat),
          1 ≤ t → t ≤ m →
          MapMatchesLearned G m learnedCur Lcur →
          WellFormedUnfinished G m Lcur (nextUClause G [] 1 t) (1 :: []) →
          (∀ v ∈ bannedCur, ∃ q ∈ 1 :: ([] : List Nat), ∃ s, v = (StoneVar.p q s).toNat) →
          let child := buildRegRTIAux G m (G.n - 1) Lcur (nextUClause G [] 1 t)
          child.1.ValidDeriv .regRTI (stoneClauses G m) learnedCur ∧
          child.1.IsRegularFrom bannedCur ∧
          Clause.Eqv child.1.root (nextUClause G [] 1 t).toClause ∧
          (∀ a b, Lcur a b ≤ child.2 a b) ∧
          (Lcur 1 t < 3 → remBudget child.2 G.n m + 1 ≤ remBudget Lcur G.n m) ∧
          child.1.size ≤
            ((G.n - 1) * m * (remBudget Lcur G.n m - remBudget child.2 G.n m) + 1) *
              (22 * G.N * m * m + m + 2) ∧
          MapMatchesLearned G m (child.1.postorderLearned .regRTI learnedCur) child.2 := by
        intro Lcur learnedCur bannedCur t _ _ hm_c hwf_c hban_c
        have huc'_props := nextUClause_props G [] 1 t
        have haux := buildRegRTIAux_spec hm2 hNm (G.n - 1) Lcur (nextUClause G [] 1 t) [1]
          learnedCur bannedCur (by rw [huc'_props.2.1]; exact Nat.le_refl _) huc'_props.1 hwf_c hm_c hban_c
        rw [huc'_props.2.1, huc'_props.2.2.1] at haux
        exact haux
      have hL_val : (ResTree.axiomLeaf (stoneVertexClause m 1)).ValidDeriv .regRTI
          (stoneClauses G m) [] :=
        ⟨stoneVertexClause m 1, stoneVertexClause_mem (Nat.le_refl 1) hN1, Clause.eqv_refl _⟩
      have hL_root : Clause.Eqv (ResTree.axiomLeaf (stoneVertexClause m 1)).root
          ([] ++ (range1 m).map (pLit 1)) := by
        intro l; dsimp only [ResTree.root, stoneVertexClause]; rw [List.nil_append]
      have hfold := buildRegRTIFold_spec hm2 hNm (Nat.le_refl 1) hn1 (fun _ h => by simp at h)
        (fun _ h => by simp at h) (buildRegRTIAux G m (G.n - 1)) hstep_spec hwf₀ hch₀ (range1 m)
        [] [] L₀ [] [] (.axiomLeaf (stoneVertexClause m 1)) (List.nil_append _)
        (range1_nodup_local m) (Clause.eqv_refl _) (fun _ h => by simp at h)
        (fun _ _ => Nat.le_refl _) hm₀ (fun _ h => by simp at h) hL_val (by trivial) hL_root
      have hroot_nil : Clause.Eqv
          (buildRegRTIFold G 1 [] (buildRegRTIAux G m (G.n - 1)) [] L₀
            (.axiomLeaf (stoneVertexClause m 1)) (range1 m)).1.root [] := by
        refine Clause.eqv_trans hfold.2.2.1 ?_
        intro l
        simp only [List.mem_flatMap, List.not_mem_nil, iff_false]
        rintro ⟨s, _, hl⟩
        have : nextCt G [] 1 s = [] := rfl
        rw [this] at hl; simp [UClause.toClause] at hl
      refine ⟨_, ⟨hfold.1, hfold.2.1, hroot_nil⟩, ?_⟩
      let res := buildRegRTIFold G 1 [] (buildRegRTIAux G m (G.n - 1)) [] L₀
        (.axiomLeaf (stoneVertexClause m 1)) (range1 m)
      let B := 22 * G.N * m * m + m + 2
      let Δ := remBudget L₀ G.n m - remBudget res.2 G.n m
      have h1_mem : 1 ∈ range1 m := mem_range1.mpr ⟨Nat.le_refl 1, hm1⟩
      have hdrop : remBudget res.2 G.n m + 1 ≤ remBudget L₀ G.n m :=
        hfold.2.2.2.2.1 1 h1_mem (by dsimp only [L₀]; decide)
      have hΔ_ge : 1 ≤ Δ := by dsimp only [Δ]; omega
      have hΔ_le : Δ ≤ 3 * G.N * m := by
        have hrb := remBudget_le L₀ G.n m
        have := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 3 (Nat.le_of_lt G.n_lt_N))
        dsimp only [Δ]; omega
      have hsz := hfold.2.2.2.2.2.1
      rw [length_range1] at hsz
      dsimp only [ResTree.size] at hsz
      have hB_le : B ≤ 23 * G.N * m * m := by
        have hm2_le : m + 2 ≤ m * m := by
          have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
          omega
        have hm_N : m + 2 ≤ G.N * (m * m) := by
          calc m + 2 ≤ m * m := hm2_le
            _ = 1 * (m * m) := (Nat.one_mul _).symm
            _ ≤ G.N * (m * m) := Nat.mul_le_mul_right _ hN1
        have hsum : 22 * G.N * (m * m) + G.N * (m * m) = 23 * G.N * (m * m) := by
          have : 22 * G.N + G.N = 23 * G.N := by omega
          rw [← Nat.add_mul, this]
        dsimp only [B]
        simp only [Nat.mul_assoc] at hsum ⊢
        omega
      have hmd : m ≤ m * Δ := by
        calc m = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * Δ := Nat.mul_le_mul_left m hΔ_ge
      have hcore : res.1.size ≤ ((G.n - 1) * m * Δ + m * Δ + 1) * B := by
        have h1 : ((G.n - 1) * m * Δ + m) * B ≤ ((G.n - 1) * m * Δ + m * Δ) * B :=
          Nat.mul_le_mul_right B (by omega)
        have hmb : m + 1 ≤ B := by dsimp only [B]; omega
        rw [Nat.add_mul ((G.n - 1) * m * Δ + m * Δ) 1 B, Nat.one_mul]
        dsimp only [res, B, Δ] at h1 ⊢
        omega
      have hrew : (G.n - 1) * m * Δ + m * Δ = G.n * m * Δ := by
        have hgn : (G.n - 1) * m + m = G.n * m := by
          cases hgn' : G.n with
          | zero => omega
          | succ k => rw [Nat.succ_sub_one, Nat.succ_mul]
        rw [← Nat.add_mul, hgn]
      have hgnΔ : G.n * m * Δ ≤ 3 * (G.N * G.N) * (m * m) := by
        have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right m (Nat.le_of_lt G.n_lt_N)) hΔ_le
        calc G.n * m * Δ ≤ G.N * m * (3 * G.N * m) := h1
          _ = 3 * (G.N * G.N) * (m * m) := by ac_rfl
      have hprod1 : (3 * (G.N * G.N) * (m * m) + 1) * (23 * G.N * m * m) =
          69 * (G.N * G.N * G.N) * (m * m * m * m) + 23 * G.N * (m * m) := by
        rw [Nat.add_mul, Nat.one_mul]
        have heq1 : 3 * (G.N * G.N) * (m * m) * (23 * G.N * m * m) =
            69 * (G.N * G.N * G.N) * (m * m * m * m) := by
          calc 3 * (G.N * G.N) * (m * m) * (23 * G.N * m * m)
            _ = (3 * 23) * (G.N * G.N * G.N) * (m * m * m * m) := by ac_rfl
            _ = 69 * (G.N * G.N * G.N) * (m * m * m * m) := rfl
        have heq2 : 23 * G.N * m * m = 23 * G.N * (m * m) := by simp only [Nat.mul_assoc]
        rw [heq1, heq2]
      have htail : 23 * G.N * (m * m) ≤ 6 * (G.N * G.N * G.N) * (m * m * m * m) := by
        have h4_m2 : 4 ≤ m * m := Nat.mul_le_mul hm2 hm2
        have h4_Nm : 4 ≤ G.N * G.N * (m * m) := by
          have := Nat.mul_le_mul (Nat.mul_le_mul hN1 hN1) h4_m2; omega
        calc 23 * G.N * (m * m) ≤ 24 * (G.N * (m * m)) := by simp only [Nat.mul_assoc]; omega
          _ = 6 * (4 * (G.N * (m * m))) := by ac_rfl
          _ ≤ 6 * ((G.N * G.N * (m * m)) * (G.N * (m * m))) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ h4_Nm)
          _ = 6 * (G.N * G.N * G.N) * (m * m * m * m) := by ac_rfl
      dsimp only [res] at hcore
      calc (buildRegRTIFold G 1 [] (buildRegRTIAux G m (G.n - 1)) [] L₀
            (.axiomLeaf (stoneVertexClause m 1)) (range1 m)).1.size
        _ ≤ (G.n * m * Δ + 1) * B := by rw [← hrew]; exact hcore
        _ ≤ (3 * (G.N * G.N) * (m * m) + 1) * (23 * G.N * m * m) :=
          Nat.mul_le_mul (by omega) hB_le
        _ = 69 * (G.N * G.N * G.N) * (m * m * m * m) + 23 * G.N * (m * m) := hprod1
        _ ≤ 69 * (G.N * G.N * G.N) * (m * m * m * m) + 6 * (G.N * G.N * G.N) * (m * m * m * m) :=
          Nat.add_le_add_left htail _
        _ = 75 * (G.N * G.N * G.N) * (m * m * m * m) := by
          simp only [Nat.mul_assoc]
          rw [← Nat.add_mul]

/-- Re-export of inline `0`-BB `[BHJ08] Theorem 3.3` (`dagToRegRTI`) valid with `size ≤ 2 * s * h + 1`. -/
theorem bussK14_bhj08_thm33 {Γ : List Clause} {learned0 : List Clause}
    {D : List DAGNode} (hwf : DAGWellFormed D) (hval : DAGValid Γ learned0 D)
    {u : Nat} (hu : u < D.length) (banned : List Nat) (hreg : DAGIsRegularFrom D u banned) :
    (dagToRegRTI D u).ValidDeriv .regRTI Γ learned0 ∧
    (dagToRegRTI D u).IsRegularFrom banned ∧
    Clause.Eqv (dagToRegRTI D u).root (dagClause D u) ∧
    (dagToRegRTI D u).size ≤ 2 * D.length * dagHeight D u + 1 := by
  have hv := dagToRegRTI_valid hwf hval hu banned hreg
  exact ⟨hv.1, hv.2.1, hv.2.2.1 ▸ Clause.eqv_refl _, hv.2.2.2.2⟩

/-- Re-export of **Theorem 1.14** (`Stone(G, m)` has `O(N m^3)` `regWRTL` and `PoolRes` refutations). -/
theorem bussK14_theorem114 (G : StoneDAG) (m : Nat) (hm : 1 ≤ m) :
    (∃ tW, IsRegWRTL (stoneClauses G m) tW [] ∧ tW.size ≤ 28 * G.N * (m * m * m)) ∧
    (∃ tP, IsPoolProof (stoneClauses G m) tP [] ∧ tP.size ≤ 28 * G.N * (m * m * m)) :=
  bussK14_stone_regWRTL_and_pool_poly G m hm

/-- Re-export of **Theorem 1.15** (`Stone(G, m)` has `O(N^3 m^4)` `regRTI` refutations for `m ≥ G.N`). -/
theorem bussK14_theorem115 (G : StoneDAG) (m : Nat) (hNm : G.N ≤ m) :
    ∃ t : ResTree, IsRegRTI (stoneClauses G m) t [] ∧
      t.size ≤ 75 * (G.N * G.N * G.N) * (m * m * m * m) :=
  bussK14_stone_regRTI_poly G m hNm

end PNP.BussK14
