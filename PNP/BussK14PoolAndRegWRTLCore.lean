/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussK14StoneAndResSystemsCore

/-!
# Polynomial `regWRTL` and `PoolRes` Refutations of `Stone(G, m)` (`§3`, Theorem 1.14)

This module constructs polynomial-size `regWRTL` and (via `prop18_regWRTL_to_pool_refut`) `PoolRes`
refutations of `Stone(G, m)` for every Stone DAG `G` and every `m ≥ 1`:
- `stoneRefuteM1`: `7`-node strict `regRTI` refutation for `m = 1` (zero induction clauses);
- `stoneRefuteN0`: `4 * m + 1`-node strict `regRTI` refutation for `n = 0`;
- `stoneRefuteN1`: `O(m^3)` `regWRTL` refutation for `n = 1, m ≥ 2`;
- `buildSegChain` + `buildTopClose`: `O(N m^3)` `regWRTL` refutation for `n ≥ 2, m ≥ 2`;
- `bussK14_stone_regWRTL_and_pool_poly`: unified **Theorem 1.14** for both `regWRTL` and `PoolRes`.
- `§4.1` preliminaries (`Section 6`): `UClause`, `closureFast`, `WellFormedUnfinished`,
  `nextUClause`, and **Claims 4.4–4.5** (`claim45_no_omitted`, `fig6_union_eqv`).
-/

namespace PNP.BussK14

/-! ### Section 1: Pure Core Helpers and Generalized Spine Combinators -/

private theorem range1_nodup (m : Nat) : (range1 m).Nodup := by
  dsimp only [range1]
  refine nodup_map_of_inj (fun a b h => by omega) List.nodup_range

/-! ### Section 2: `m = 1` (`7`-Node Strict `regRTI`) and `n = 0` Base Cases (`[BK14-E1]`) -/

/-- Explicit `7`-node strict `regRTI` refutation of `Stone(G, 1)` (`[BK14-E1]`), valid for all
Stone DAGs `G` (since `stoneIndClauses G 1 = []`, source `G.N > G.n` and sink `1` refute directly). -/
def stoneRefuteM1 (G : StoneDAG) : ResTree :=
  let leftTree := ResTree.node (pLit 1 1) [nrLit 1]
    (.axiomLeaf (stoneVertexClause 1 1))
    (.axiomLeaf (stoneSinkClause 1))
  let rightTree := ResTree.node (pLit G.N 1) [rLit 1]
    (.axiomLeaf (stoneVertexClause 1 G.N))
    (.axiomLeaf (stoneSourceClause G.N 1))
  .node (nrLit 1) [] leftTree rightTree

/-- Exact size `7` of `stoneRefuteM1 G`. -/
theorem stoneRefuteM1_size (G : StoneDAG) : (stoneRefuteM1 G).size = 7 := rfl

/-- `stoneRefuteM1 G` is a valid regular refutation of `stoneClauses G 1` in all four proof modes,
including strict `regRTI`. -/
theorem stoneRefuteM1_valid (mode : ProofMode) (G : StoneDAG) :
    IsProofOf mode (stoneClauses G 1) (stoneRefuteM1 G) [] := by
  have hN : 1 ≤ G.N := G.N_pos
  have h1L : ValidRule mode.rule (pLit 1 1) (stoneVertexClause 1 1) (stoneSinkClause 1) [nrLit 1] := by
    refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [stoneVertexClause, range1]
    · simp [stoneSinkClause]
    · simp [stoneVertexClause, range1]
    · simp [stoneSinkClause]
    · intro l
      rw [mem_resolventList_iff]
      simp only [stoneVertexClause, stoneSinkClause, range1, List.map_map, Function.comp,
        List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl
        exact Or.inr ⟨Or.inr rfl, nrLit_ne_npLit 1 1 1⟩
      · rintro (⟨⟨k, hk, rfl⟩, hne⟩ | ⟨rfl | rfl, hne⟩)
        · have hk0 : k = 0 := by omega
          subst hk0; exact absurd rfl hne
        · exact absurd rfl hne
        · rfl
  have h1R : ValidRule mode.rule (pLit G.N 1) (stoneVertexClause 1 G.N)
      (stoneSourceClause G.N 1) [rLit 1] := by
    refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [stoneVertexClause, range1]
    · simp [stoneSourceClause]
    · simp [stoneVertexClause, range1]
    · simp [stoneSourceClause]
    · intro l
      rw [mem_resolventList_iff]
      simp only [stoneVertexClause, stoneSourceClause, range1, List.map_map, Function.comp,
        List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl
        exact Or.inr ⟨Or.inr rfl, rLit_ne_npLit 1 G.N 1⟩
      · rintro (⟨⟨k, hk, rfl⟩, hne⟩ | ⟨rfl | rfl, hne⟩)
        · have hk0 : k = 0 := by omega
          subst hk0; exact absurd rfl hne
        · exact absurd rfl hne
        · rfl
  have hTop : ValidRule mode.rule (nrLit 1) [nrLit 1] [rLit 1] [] := by
    refine ValidRule.of_strict ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro l
    rw [mem_resolventList_iff]
    simp
  have hreg : (stoneRefuteM1 G).IsRegularFrom [] := by
    dsimp only [stoneRefuteM1, ResTree.IsRegularFrom]
    refine ⟨by simp, ⟨?_, trivial, trivial⟩, ⟨?_, trivial, trivial⟩⟩
    · intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact pLit_var_ne_rLit_var 1 1 1 hm
    · intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact pLit_var_ne_rLit_var G.N 1 1 hm
  refine ⟨⟨?_, ?_, hTop⟩, hreg, Clause.eqv_refl []⟩
  · refine ⟨⟨stoneVertexClause 1 1, stoneVertexClause_mem (Nat.le_refl 1) hN, Clause.eqv_refl _⟩,
      ⟨stoneSinkClause 1, stoneSinkClause_mem (Nat.le_refl 1) (Nat.le_refl 1), Clause.eqv_refl _⟩,
      h1L⟩
  · refine ⟨⟨stoneVertexClause 1 G.N, stoneVertexClause_mem hN (Nat.le_refl G.N), Clause.eqv_refl _⟩,
      ⟨stoneSourceClause G.N 1, stoneSourceClause_mem G.n_lt_N (Nat.le_refl G.N)
        (Nat.le_refl 1) (Nat.le_refl 1), Clause.eqv_refl _⟩,
      h1R⟩

/-- Step trees for `stoneRefuteN0`: when `G.n = 0`, vertex `1` is a source so
`stoneSourceClause 1 j` and `stoneSinkClause j` immediately yield `[npLit 1 j]`. -/
def stoneN0Step (j : Nat) : SpineStep :=
  { piv := pLit 1 j
    side := []
    tree := .node (rLit j) [npLit 1 j]
      (.axiomLeaf (stoneSourceClause 1 j))
      (.axiomLeaf (stoneSinkClause j)) }

/-- Explicit linear-size strict `regRTI` refutation when `G.n = 0`. -/
def stoneRefuteN0 (m : Nat) : ResTree :=
  resolveSpine [] (.axiomLeaf (stoneVertexClause m 1)) ((range1 m).map stoneN0Step)

/-- Exact size `4 * m + 1` of `stoneRefuteN0 m`. -/
theorem stoneRefuteN0_size (m : Nat) : (stoneRefuteN0 m).size = 4 * m + 1 := by
  dsimp only [stoneRefuteN0]
  rw [resolveSpine_size]
  dsimp only [ResTree.size]
  have hsum : ∀ (l : List Nat),
      ((l.map stoneN0Step).map (fun s => s.tree.size + 1)).sum = 4 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, ih]
      simp [stoneN0Step, ResTree.size]
      omega
  rw [hsum, length_range1]
  omega

/-- `stoneRefuteN0 m` is a valid regular refutation of `stoneClauses G m` in all proof modes when
`G.n = 0` and `1 ≤ m`. -/
theorem stoneRefuteN0_valid (mode : ProofMode) (G : StoneDAG) (hn0 : G.n = 0) (m : Nat)
    (_hm : 1 ≤ m) :
    IsProofOf mode (stoneClauses G m) (stoneRefuteN0 m) [] := by
  have hN : 1 ≤ G.N := G.N_pos
  have hL_root : Clause.Eqv (ResTree.axiomLeaf (stoneVertexClause m 1)).root
      ([] ++ ((range1 m).map stoneN0Step).map (·.piv)) := by
    intro l
    dsimp only [ResTree.root, stoneVertexClause]
    rw [List.nil_append, List.map_map]
    rfl
  have hax : (ResTree.axiomLeaf (stoneVertexClause m 1)).ValidDeriv mode (stoneClauses G m) [] :=
    ⟨stoneVertexClause m 1, stoneVertexClause_mem (Nat.le_refl 1) hN, Clause.eqv_refl _⟩
  have hnodup : (((range1 m).map stoneN0Step).map (·.piv.var)).Nodup := by
    rw [List.map_map]
    refine nodup_map_of_inj (fun a b h => ?_) (range1_nodup m)
    have hteq : (StoneVar.p 1 a).toNat = (StoneVar.p 1 b).toNat := h
    have hinj := StoneVar.toNat_inj hteq
    injection hinj with _ hab
  have hR_valid : ∀ st ∈ (range1 m).map stoneN0Step,
      st.tree.ValidDeriv mode (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m 1)).postorderLearned mode []) ∧
      Clause.Eqv st.tree.root (st.side ++ [st.piv.neg]) := by
    intro st hst
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
    have hsrc := stoneSourceClause_mem (G := G) (m := m) (i := 1) (j := j)
      (by omega) hN hj1 hjm
    have hsnk := stoneSinkClause_mem (G := G) (m := m) (j := j) hj1 hjm
    have hrule : ValidRule mode.rule (rLit j) (stoneSourceClause 1 j) (stoneSinkClause j)
        [npLit 1 j] := by
      refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [stoneSourceClause]
      · simp [stoneSinkClause]
      · simp [stoneSourceClause]
      · simp [stoneSinkClause]
      · intro l
        rw [mem_resolventList_iff]
        dsimp only [stoneSourceClause, stoneSinkClause]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro rfl
          exact Or.inl ⟨Or.inl rfl, npLit_ne_rLit 1 j j⟩
        · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
          · rfl
          · exact absurd rfl hne
          · rfl
          · exact absurd rfl hne
    refine ⟨⟨⟨stoneSourceClause 1 j, hsrc, Clause.eqv_refl _⟩,
      ⟨stoneSinkClause j, hsnk, Clause.eqv_refl _⟩, hrule⟩, Clause.eqv_refl _⟩
  have hR_reg : ∀ st ∈ (range1 m).map stoneN0Step,
      st.tree.IsRegularFrom ([] ++ st.piv.var ::
        ((((range1 m).map stoneN0Step).filter
          (fun s => s.piv.var != st.piv.var)).map (·.piv.var))) := by
    intro st hst
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hst
    dsimp only [stoneN0Step, ResTree.IsRegularFrom]
    refine ⟨?_, trivial, trivial⟩
    intro hmem
    simp only [List.nil_append, List.mem_cons, List.mem_map, List.mem_filter, stoneN0Step,
      pLit] at hmem
    rcases hmem with hm1 | ⟨s, ⟨hs_in, _⟩, hseq⟩
    · exact pLit_var_ne_rLit_var _ _ _ hm1.symm
    · obtain ⟨js, _, rfl⟩ := hs_in
      exact pLit_var_ne_rLit_var _ _ _ hseq
  have hsp := resolveSpine_valid_and_regular (mode := mode) (Γ := stoneClauses G m)
    (base := []) (tLeft := .axiomLeaf (stoneVertexClause m 1))
    (steps := (range1 m).map stoneN0Step) (learnedIn := []) (banned := [])
    hL_root hax trivial hR_valid hR_reg hnodup
    (fun _ _ hm => by simp [Clause.vars] at hm)
    (fun _ _ s' hs' hm => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs'
      simp [Clause.vars, stoneN0Step] at hm)
    (fun _ _ hm => False.elim (List.not_mem_nil hm))
  have hroot : Clause.Eqv (stoneRefuteN0 m).root [] := by
    dsimp only [stoneRefuteN0]
    have h1 := resolveSpine_root [] (.axiomLeaf (stoneVertexClause m 1))
      ((range1 m).map stoneN0Step) hL_root
    refine Clause.eqv_trans h1 ?_
    intro l
    simp only [List.nil_append, List.mem_flatMap, List.mem_map, stoneN0Step, List.not_mem_nil,
      iff_false]
    rintro ⟨s, ⟨q, _, rfl⟩, hl⟩
    exact False.elim (List.not_mem_nil hl)
  exact ⟨hsp.1, by simpa [stoneRefuteN0, Clause.vars] using hsp.2.1, hroot⟩

/-! ### Section 3: Vertex Gadgets and Segment Builders for `m ≥ 2` -/

/-- For any non-source vertex `i` and stone `j`, combines `buildLearnClause G m i j .k0`
(`¬p_{i,j} ∨ r_j`) with `stoneSinkClause j` (`¬p_{1,j} ∨ ¬r_j`) to yield `¬p_{i,j} ∨ ¬p_{1,j}`
while learning `¬p_{i,j} ∨ r_j` in `regWRTL`. -/
def learnAndSinkGadget (G : StoneDAG) (m i j : Nat) : ResTree :=
  .node (rLit j) [npLit i j, npLit 1 j]
    (buildLearnClause G m i j .k0)
    (.axiomLeaf (stoneSinkClause j))

/-- Specialized gadget at vertex `1` deriving the unit clause `[¬p_{1,j}]`. -/
def learnAndSinkUnit (G : StoneDAG) (m j : Nat) : ResTree :=
  .node (rLit j) [npLit 1 j]
    (buildLearnClause G m 1 j .k0)
    (.axiomLeaf (stoneSinkClause j))

/-- Size bound for `learnAndSinkGadget`. -/
theorem learnAndSinkGadget_size_le (G : StoneDAG) (m i j : Nat) :
    (learnAndSinkGadget G m i j).size ≤ 6 * m * m + 2 * m + 3 := by
  dsimp only [learnAndSinkGadget, ResTree.size]
  have hs := buildLearnClause_size_le G m i j .k0
  omega

/-- Size bound for `learnAndSinkUnit`. -/
theorem learnAndSinkUnit_size_le (G : StoneDAG) (m j : Nat) :
    (learnAndSinkUnit G m j).size ≤ 6 * m * m + 2 * m + 3 := by
  dsimp only [learnAndSinkUnit, ResTree.size]
  have hs := buildLearnClause_size_le G m 1 j .k0
  omega

/-- Pivot variables in `learnAndSinkGadget` belong strictly to predecessors of `i` (`> i`) and `r_*`. -/
theorem learnAndSinkGadget_resolvedVars (G : StoneDAG) (m i j : Nat)
    (hi1 : 1 ≤ i) (hin : i ≤ G.n) :
    ∀ v ∈ (learnAndSinkGadget G m i j).resolvedVars,
      (∃ u k, i < u ∧ u ≤ G.N ∧ v = (StoneVar.p u k).toNat) ∨
      (∃ k, v = (StoneVar.r k).toNat) := by
  intro v hv
  dsimp only [learnAndSinkGadget, ResTree.resolvedVars] at hv
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | hbl
  · exact Or.inr ⟨j, rfl⟩
  · have hpred := G.pred_spec i hi1 hin
    rcases buildLearnClauseSide_resolvedVars G m i j [] .k0 v hbl with
      ⟨k, _, _, rfl | rfl⟩ | ⟨k, _, _, rfl⟩
    · exact Or.inl ⟨G.pred1 i, k, hpred.1, hpred.2.1, rfl⟩
    · exact Or.inl ⟨G.pred2 i, k, hpred.2.2.1, hpred.2.2.2.1, rfl⟩
    · exact Or.inr ⟨k, rfl⟩

/-- Pivot variables in `learnAndSinkUnit` belong strictly to predecessors of `1` (`> 1`) and `r_*`. -/
theorem learnAndSinkUnit_resolvedVars (G : StoneDAG) (m j : Nat) (h1n : 1 ≤ G.n) :
    ∀ v ∈ (learnAndSinkUnit G m j).resolvedVars,
      (∃ u k, 1 < u ∧ u ≤ G.N ∧ v = (StoneVar.p u k).toNat) ∨
      (∃ k, v = (StoneVar.r k).toNat) := by
  intro v hv
  dsimp only [learnAndSinkUnit, ResTree.resolvedVars] at hv
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | hbl
  · exact Or.inr ⟨j, rfl⟩
  · have hpred := G.pred_spec 1 (Nat.le_refl 1) h1n
    rcases buildLearnClauseSide_resolvedVars G m 1 j [] .k0 v hbl with
      ⟨k, _, _, rfl | rfl⟩ | ⟨k, _, _, rfl⟩
    · exact Or.inl ⟨G.pred1 1, k, hpred.1, hpred.2.1, rfl⟩
    · exact Or.inl ⟨G.pred2 1, k, hpred.2.2.1, hpred.2.2.2.1, rfl⟩
    · exact Or.inr ⟨k, rfl⟩

/-- Validity, regularity, root clause, and `3`-learning property of `learnAndSinkGadget`. -/
theorem learnAndSinkGadget_valid {G : StoneDAG} {m i j : Nat} {learned : List Clause}
    (hi1 : 1 ≤ i) (hin : i ≤ G.n) (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (h3_1 : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred1 i))
    (h3_2 : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred2 i)) :
    (learnAndSinkGadget G m i j).ValidDeriv .regWRTL (stoneClauses G m) learned ∧
    (learnAndSinkGadget G m i j).IsRegularFrom [] ∧
    Clause.Eqv (learnAndSinkGadget G m i j).root [npLit i j, npLit 1 j] ∧
    IsClauseThreeLearned (stoneClauses G m)
      ((learnAndSinkGadget G m i j).learnedClauses .regWRTL) i j := by
  have hlc := buildLearnClauseSide_valid (mode := .regWRTL) (G := G) (m := m) (i := i) (j := j)
    (sideRs := []) (lvl := .k0) hi1 hin hm hj1 hjm
    (fun _ h => False.elim (List.not_mem_nil h)) (Or.inl rfl) h3_1 h3_2
  obtain ⟨hlv, hlr, hlroot, hlpost⟩ := hlc
  have hlearned_i : IsClauseThreeLearned (stoneClauses G m)
      ((buildLearnClause G m i j .k0).learnedClauses .regWRTL) i j := by
    have hnl : (buildLearnClause G m i j .k0).isLeaf = false := by
      dsimp only [buildLearnClause, buildLearnClauseSide]
      apply resolveSpine_isNode_of_ne_nil
      intro hnil
      have := congrArg List.length hnil
      simp [learnClauseSteps, length_range1] at this
      omega
    have hmem_root := ResTree.root_mem_learnedClauses_of_nonRTI
      (t := buildLearnClause G m i j .k0) (mode := .regWRTL) (by simp) hnl
    exact Or.inr ⟨_, hmem_root, Clause.eqv_symm (by simpa [buildLearnClause] using hlroot)⟩
  have hsnk : (ResTree.axiomLeaf (stoneSinkClause j)).ValidDeriv .regWRTL (stoneClauses G m)
      ((buildLearnClause G m i j .k0).postorderLearned .regWRTL learned) :=
    ⟨stoneSinkClause j, stoneSinkClause_mem hj1 hjm, Clause.eqv_refl _⟩
  have hrule : ValidRule ProofMode.regWRTL.rule (rLit j)
      (buildLearnClause G m i j .k0).root (ResTree.axiomLeaf (stoneSinkClause j)).root
      [npLit i j, npLit 1 j] := by
    dsimp only [ProofMode.rule, ResTree.root, stoneSinkClause]
    refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hmem
      have h1 := (hlroot (rLit j).neg).mp hmem
      simp only [List.map_nil, List.nil_append, learnedVertexClause, rLit_neg,
        List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h
      · exact nrLit_ne_npLit j i j h
      · exact nrLit_ne_rLit j j h
    · simp [rLit_ne_npLit, rLit_ne_nrLit]
    · exact (hlroot (rLit j)).mpr (by simp [learnedVertexClause])
    · simp
    · intro l
      rw [mem_resolventList_iff]
      constructor
      · intro hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact Or.inl ⟨(hlroot _).mpr (by simp [learnedVertexClause]), npLit_ne_rLit i j j⟩
        · exact Or.inr ⟨by simp, by simp⟩
      · rintro (⟨hlL, hne⟩ | ⟨hlR, hne⟩)
        · have h1 := (hlroot l).mp hlL
          simp only [List.map_nil, List.nil_append, learnedVertexClause, List.mem_cons,
            List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact List.mem_cons_self ..
          · exact absurd rfl hne
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlR
          rcases hlR with rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · exact absurd rfl hne
  have hreg_l : (buildLearnClause G m i j .k0).IsRegularFrom [(StoneVar.r j).toNat] := by
    refine ResTree.isRegularFrom_of_disjoint hlr ?_
    intro v hv hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    rcases buildLearnClauseSide_resolvedVars G m i j [] .k0 (StoneVar.r j).toNat hv with
      ⟨k, _, _, hk | hk⟩ | ⟨k, hkne, _, hk⟩
    · exact pLit_var_ne_rLit_var _ _ _ hk.symm
    · exact pLit_var_ne_rLit_var _ _ _ hk.symm
    · have := StoneVar.toNat_inj hk; injection this with hkj; exact hkne hkj.symm
  refine ⟨⟨hlv, hsnk, hrule⟩, ⟨by simp, hreg_l, trivial⟩, Clause.eqv_refl _, ?_⟩
  rcases hlearned_i with ⟨g, hg, hge⟩ | ⟨d, hd, hde⟩
  · exact Or.inl ⟨g, hg, hge⟩
  · exact Or.inr ⟨d, ResTree.mem_learnedClauses_left hd, hde⟩

/-- Validity, regularity, and unit root clause of `learnAndSinkUnit`. -/
theorem learnAndSinkUnit_valid {G : StoneDAG} {m j : Nat} {learned : List Clause}
    (h1n : 1 ≤ G.n) (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (h3_1 : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred1 1))
    (h3_2 : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred2 1)) :
    (learnAndSinkUnit G m j).ValidDeriv .regWRTL (stoneClauses G m) learned ∧
    (learnAndSinkUnit G m j).IsRegularFrom [] ∧
    Clause.Eqv (learnAndSinkUnit G m j).root [npLit 1 j] := by
  have hlc := buildLearnClauseSide_valid (mode := .regWRTL) (G := G) (m := m) (i := 1) (j := j)
    (sideRs := []) (lvl := .k0) (Nat.le_refl 1) h1n hm hj1 hjm
    (fun _ h => False.elim (List.not_mem_nil h)) (Or.inl rfl) h3_1 h3_2
  obtain ⟨hlv, hlr, hlroot, _⟩ := hlc
  have hsnk : (ResTree.axiomLeaf (stoneSinkClause j)).ValidDeriv .regWRTL (stoneClauses G m)
      ((buildLearnClause G m 1 j .k0).postorderLearned .regWRTL learned) :=
    ⟨stoneSinkClause j, stoneSinkClause_mem hj1 hjm, Clause.eqv_refl _⟩
  have hrule : ValidRule ProofMode.regWRTL.rule (rLit j)
      (buildLearnClause G m 1 j .k0).root (ResTree.axiomLeaf (stoneSinkClause j)).root
      [npLit 1 j] := by
    dsimp only [ProofMode.rule, ResTree.root, stoneSinkClause]
    refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hmem
      have h1 := (hlroot (rLit j).neg).mp hmem
      simp only [List.map_nil, List.nil_append, learnedVertexClause, rLit_neg,
        List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h
      · exact nrLit_ne_npLit j 1 j h
      · exact nrLit_ne_rLit j j h
    · simp [rLit_ne_npLit, rLit_ne_nrLit]
    · exact (hlroot (rLit j)).mpr (by simp [learnedVertexClause])
    · simp
    · intro l
      rw [mem_resolventList_iff]
      constructor
      · intro hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        exact Or.inl ⟨(hlroot _).mpr (by simp [learnedVertexClause]), npLit_ne_rLit 1 j j⟩
      · rintro (⟨hlL, hne⟩ | ⟨hlR, hne⟩)
        · have h1 := (hlroot l).mp hlL
          simp only [List.map_nil, List.nil_append, learnedVertexClause, List.mem_cons,
            List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact List.mem_cons_self ..
          · exact absurd rfl hne
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlR
          rcases hlR with rfl | rfl
          · exact List.mem_cons_self ..
          · exact absurd rfl hne
  have hreg_l : (buildLearnClause G m 1 j .k0).IsRegularFrom [(StoneVar.r j).toNat] := by
    refine ResTree.isRegularFrom_of_disjoint hlr ?_
    intro v hv hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    rcases buildLearnClauseSide_resolvedVars G m 1 j [] .k0 (StoneVar.r j).toNat hv with
      ⟨k, _, _, hk | hk⟩ | ⟨k, hkne, _, hk⟩
    · exact pLit_var_ne_rLit_var _ _ _ hk.symm
    · exact pLit_var_ne_rLit_var _ _ _ hk.symm
    · have := StoneVar.toNat_inj hk; injection this with hkj; exact hkne hkj.symm
  exact ⟨⟨hlv, hsnk, hrule⟩, ⟨by simp, hreg_l, trivial⟩, Clause.eqv_refl _⟩

/-- `regWRTL` refutation when `G.n = 1` and `2 ≤ m` (`[BK14-E1]`, Segment 1 without Segment 2). -/
def stoneRefuteN1 (G : StoneDAG) (m : Nat) : ResTree :=
  resolveSpine [] (.axiomLeaf (stoneVertexClause m 1))
    ((range1 m).map fun j => { piv := pLit 1 j, side := [], tree := learnAndSinkUnit G m j })

/-- Size bound of `stoneRefuteN1`. -/
theorem stoneRefuteN1_size_le (G : StoneDAG) (m : Nat) :
    (stoneRefuteN1 G m).size ≤ m * (6 * m * m + 2 * m + 4) + 1 := by
  dsimp only [stoneRefuteN1]
  rw [resolveSpine_size]
  dsimp only [ResTree.size]
  let stepFn : Nat → SpineStep := fun j =>
    { piv := pLit 1 j, side := [], tree := learnAndSinkUnit G m j }
  change 1 + ((List.map (fun s => s.tree.size + 1) ((range1 m).map stepFn)).sum) ≤
    m * (6 * m * m + 2 * m + 4) + 1
  have hsum : ∀ (l : List Nat),
      (List.map (fun s => s.tree.size + 1) (l.map stepFn)).sum ≤
        l.length * (6 * m * m + 2 * m + 4) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hs : (stepFn a).tree.size + 1 ≤ 6 * m * m + 2 * m + 4 :=
        Nat.succ_le_succ (learnAndSinkUnit_size_le G m a)
      omega
  have h1 := hsum (range1 m)
  rw [length_range1] at h1
  omega

/-- Validity and regularity of `stoneRefuteN1` when `G.n = 1` and `2 ≤ m`. -/
theorem stoneRefuteN1_valid (G : StoneDAG) (hn1 : G.n = 1) (m : Nat) (hm : 2 ≤ m) :
    IsRegWRTL (stoneClauses G m) (stoneRefuteN1 G m) [] := by
  have hN : 1 ≤ G.N := G.N_pos
  let steps : List SpineStep :=
    (range1 m).map fun j => { piv := pLit 1 j, side := [], tree := learnAndSinkUnit G m j }
  have hL_root : Clause.Eqv (ResTree.axiomLeaf (stoneVertexClause m 1)).root
      ([] ++ steps.map (·.piv)) := by
    intro l
    dsimp only [ResTree.root, stoneVertexClause, steps]
    rw [List.nil_append, List.map_map]
    rfl
  have hax : (ResTree.axiomLeaf (stoneVertexClause m 1)).ValidDeriv .regWRTL (stoneClauses G m) [] :=
    ⟨stoneVertexClause m 1, stoneVertexClause_mem (Nat.le_refl 1) hN, Clause.eqv_refl _⟩
  have hnodup : (steps.map (·.piv.var)).Nodup := by
    dsimp only [steps]
    rw [List.map_map]
    refine nodup_map_of_inj (fun a b h => ?_) (range1_nodup m)
    dsimp only [Function.comp, pLit] at h
    have hinj := StoneVar.toNat_inj h
    injection hinj with _ hab
  have hpred := G.pred_spec 1 (Nat.le_refl 1) (by omega)
  have hR_valid : ∀ st ∈ steps,
      st.tree.ValidDeriv .regWRTL (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m 1)).postorderLearned .regWRTL []) ∧
      Clause.Eqv st.tree.root (st.side ++ [st.piv.neg]) := by
    intro st hst
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
    have h3_1 : IsVertexThreeLearned (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m 1)).postorderLearned .regWRTL []) m (G.pred1 1) :=
      source_isThreeLearned (by omega) hpred.2.1 _
    have h3_2 : IsVertexThreeLearned (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m 1)).postorderLearned .regWRTL []) m (G.pred2 1) :=
      source_isThreeLearned (by omega) hpred.2.2.2.1 _
    have hu := learnAndSinkUnit_valid (by omega) hm hj1 hjm h3_1 h3_2
    exact ⟨hu.1, hu.2.2⟩
  have hR_reg : ∀ st ∈ steps, st.tree.IsRegularFrom ([] ++ st.piv.var ::
      ((steps.filter (fun s => s.piv.var != st.piv.var)).map (·.piv.var))) := by
    intro st hst
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
    have hu := learnAndSinkUnit_valid (G := G) (m := m) (j := j) (learned := [])
      (by omega) hm hj1 hjm
      (source_isThreeLearned (by omega) hpred.2.1 _)
      (source_isThreeLearned (by omega) hpred.2.2.2.1 _)
    refine ResTree.isRegularFrom_of_disjoint hu.2.1 ?_
    intro v hv hmem
    simp only [List.nil_append, List.mem_cons, List.mem_map, List.mem_filter, steps, pLit] at hmem
    rcases learnAndSinkUnit_resolvedVars G m j (by omega) v hv with
      ⟨u, k, hu1, _, rfl⟩ | ⟨k, rfl⟩
    · rcases hmem with h1 | ⟨s, ⟨hs_in, _⟩, hseq⟩
      · have hinj := StoneVar.toNat_inj h1; injection hinj with hu1'; omega
      · obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only at hseq
        have hinj := StoneVar.toNat_inj hseq; injection hinj with hu1'; omega
    · rcases hmem with h1 | ⟨s, ⟨hs_in, _⟩, hseq⟩
      · exact pLit_var_ne_rLit_var _ _ _ h1.symm
      · obtain ⟨js, _, rfl⟩ := hs_in
        exact pLit_var_ne_rLit_var _ _ _ hseq
  have hsp := resolveSpine_valid_and_regular (mode := .regWRTL) (Γ := stoneClauses G m)
    (base := []) (tLeft := .axiomLeaf (stoneVertexClause m 1))
    (steps := steps) (learnedIn := []) (banned := [])
    hL_root hax trivial hR_valid hR_reg hnodup
    (fun _ _ hm => by simp [Clause.vars] at hm)
    (fun _ _ s' hs' hm => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs'
      simp [Clause.vars] at hm)
    (fun _ _ hm => False.elim (List.not_mem_nil hm))
  have hroot : Clause.Eqv (stoneRefuteN1 G m).root [] := by
    dsimp only [stoneRefuteN1]
    have h1 := resolveSpine_root [] (.axiomLeaf (stoneVertexClause m 1)) steps hL_root
    refine Clause.eqv_trans h1 ?_
    intro l
    simp only [List.nil_append, List.mem_flatMap, List.mem_map, steps, List.not_mem_nil, iff_false]
    rintro ⟨s, ⟨q, _, rfl⟩, hl⟩
    exact False.elim (List.not_mem_nil hl)
  exact ⟨hsp.1, by simpa [stoneRefuteN1, Clause.vars] using hsp.2.1, hroot⟩

/-- Bottom segment (`i = G.n`, for `2 ≤ G.n`) deriving `[(npLit 1 1), ..., (npLit 1 m)]` from
`stoneVertexClause m G.n` and learning `3`-learnedness of vertex `G.n`. -/
def buildBottomSegment (G : StoneDAG) (m : Nat) : ResTree :=
  resolveSpine [] (.axiomLeaf (stoneVertexClause m G.n))
    ((range1 m).map fun j =>
      { piv := pLit G.n j, side := [npLit 1 j], tree := learnAndSinkGadget G m G.n j })

/-- Size bound for `buildBottomSegment`. -/
theorem buildBottomSegment_size_le (G : StoneDAG) (m : Nat) :
    (buildBottomSegment G m).size ≤ m * (6 * m * m + 2 * m + 4) + 1 := by
  dsimp only [buildBottomSegment]
  rw [resolveSpine_size]
  dsimp only [ResTree.size]
  let stepFn : Nat → SpineStep := fun j =>
    { piv := pLit G.n j, side := [npLit 1 j], tree := learnAndSinkGadget G m G.n j }
  change 1 + ((List.map (fun s => s.tree.size + 1) ((range1 m).map stepFn)).sum) ≤
    m * (6 * m * m + 2 * m + 4) + 1
  have hsum : ∀ (l : List Nat),
      (List.map (fun s => s.tree.size + 1) (l.map stepFn)).sum ≤
        l.length * (6 * m * m + 2 * m + 4) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hs : (stepFn a).tree.size + 1 ≤ 6 * m * m + 2 * m + 4 :=
        Nat.succ_le_succ (learnAndSinkGadget_size_le G m G.n a)
      omega
  have h1 := hsum (range1 m)
  rw [length_range1] at h1
  omega

/-- Pivot variables of `buildBottomSegment` involve only `p_{u, *}` (`G.n ≤ u ≤ G.N`) and `r_*`. -/
theorem buildBottomSegment_resolvedVars (G : StoneDAG) (m : Nat) (hn1 : 1 ≤ G.n) :
    ∀ v ∈ (buildBottomSegment G m).resolvedVars,
      (∃ u k, G.n ≤ u ∧ u ≤ G.N ∧ v = (StoneVar.p u k).toNat) ∨
      (∃ k, v = (StoneVar.r k).toNat) := by
  intro v hv
  dsimp only [buildBottomSegment] at hv
  rcases resolveSpine_resolvedVars _ _ _ v hv with hax | ⟨st, hst, hvs⟩
  · simp [ResTree.resolvedVars] at hax
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hst
    rcases hvs with rfl | htr
    · exact Or.inl ⟨G.n, j, Nat.le_refl G.n, Nat.le_of_lt G.n_lt_N, rfl⟩
    · rcases learnAndSinkGadget_resolvedVars G m G.n j hn1 (Nat.le_refl G.n) v htr with
        ⟨u, k, hgu, huN, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl ⟨u, k, Nat.le_of_lt hgu, huN, rfl⟩
      · exact Or.inr ⟨k, rfl⟩

/-- Specification of `buildBottomSegment`. -/
theorem buildBottomSegment_valid (G : StoneDAG) (hn2 : 2 ≤ G.n) (m : Nat) (hm : 2 ≤ m) :
    (buildBottomSegment G m).ValidDeriv .regWRTL (stoneClauses G m) [] ∧
    (buildBottomSegment G m).IsRegularFrom [] ∧
    Clause.Eqv (buildBottomSegment G m).root ((range1 m).map (npLit 1)) ∧
    (∀ u, G.n ≤ u → u ≤ G.N →
      IsVertexThreeLearned (stoneClauses G m) ((buildBottomSegment G m).learnedClauses .regWRTL) m u) := by
  have hn1 : 1 ≤ G.n := by omega
  have hN : G.n ≤ G.N := Nat.le_of_lt G.n_lt_N
  let steps : List SpineStep :=
    (range1 m).map fun j =>
      { piv := pLit G.n j, side := [npLit 1 j], tree := learnAndSinkGadget G m G.n j }
  have hL_root : Clause.Eqv (ResTree.axiomLeaf (stoneVertexClause m G.n)).root
      ([] ++ steps.map (·.piv)) := by
    intro l
    dsimp only [ResTree.root, stoneVertexClause, steps]
    rw [List.nil_append, List.map_map]
    rfl
  have hax : (ResTree.axiomLeaf (stoneVertexClause m G.n)).ValidDeriv .regWRTL (stoneClauses G m) [] :=
    ⟨stoneVertexClause m G.n, stoneVertexClause_mem hn1 hN, Clause.eqv_refl _⟩
  have hnodup : (steps.map (·.piv.var)).Nodup := by
    dsimp only [steps]
    rw [List.map_map]
    refine nodup_map_of_inj (fun a b h => ?_) (range1_nodup m)
    dsimp only [Function.comp, pLit] at h
    have hinj := StoneVar.toNat_inj h
    injection hinj with _ hab
  have hpred := G.pred_spec G.n hn1 (Nat.le_refl G.n)
  have hR_valid : ∀ st ∈ steps,
      st.tree.ValidDeriv .regWRTL (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m G.n)).postorderLearned .regWRTL []) ∧
      Clause.Eqv st.tree.root (st.side ++ [st.piv.neg]) := by
    intro st hst
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
    have hg := learnAndSinkGadget_valid (G := G) (m := m) (i := G.n) (j := j)
      (learned := (ResTree.axiomLeaf (stoneVertexClause m G.n)).postorderLearned .regWRTL [])
      hn1 (Nat.le_refl G.n) hm hj1 hjm
      (source_isThreeLearned hpred.1 hpred.2.1 _)
      (source_isThreeLearned hpred.2.2.1 hpred.2.2.2.1 _)
    refine ⟨hg.1, Clause.eqv_trans hg.2.2.1 ?_⟩
    intro l
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h) <;> first | exact Or.inr h | exact Or.inl h
    · rintro (h | h) <;> first | exact Or.inr h | exact Or.inl h
  have hR_reg : ∀ st ∈ steps, st.tree.IsRegularFrom ([] ++ st.piv.var ::
      ((steps.filter (fun s => s.piv.var != st.piv.var)).map (·.piv.var))) := by
    intro st hst
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
    have hg := learnAndSinkGadget_valid (G := G) (m := m) (i := G.n) (j := j) (learned := [])
      hn1 (Nat.le_refl G.n) hm hj1 hjm
      (source_isThreeLearned hpred.1 hpred.2.1 _)
      (source_isThreeLearned hpred.2.2.1 hpred.2.2.2.1 _)
    refine ResTree.isRegularFrom_of_disjoint hg.2.1 ?_
    intro v hv hmem
    simp only [List.nil_append, List.mem_cons, List.mem_map, List.mem_filter, steps, pLit] at hmem
    rcases learnAndSinkGadget_resolvedVars G m G.n j hn1 (Nat.le_refl G.n) v hv with
      ⟨u, k, hgu, _, rfl⟩ | ⟨k, rfl⟩
    · rcases hmem with h1 | ⟨s, ⟨hs_in, _⟩, hseq⟩
      · have hinj := StoneVar.toNat_inj h1; injection hinj with hun; omega
      · obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only at hseq
        have hinj := StoneVar.toNat_inj hseq; injection hinj with hun; omega
    · rcases hmem with h1 | ⟨s, ⟨hs_in, _⟩, hseq⟩
      · exact pLit_var_ne_rLit_var _ _ _ h1.symm
      · obtain ⟨js, _, rfl⟩ := hs_in
        exact pLit_var_ne_rLit_var _ _ _ hseq
  have hside_disj : ∀ st ∈ steps, ∀ s' ∈ steps, st.piv.var ∉ Clause.vars s'.side := by
    intro st hst s' hs' hmem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hst
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hs'
    rw [mem_vars_iff] at hmem
    obtain ⟨l, hl, hlv⟩ := hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    dsimp only [npLit, pLit] at hlv
    have hinj := StoneVar.toNat_inj hlv.symm
    injection hinj with h1n _
    omega
  have hsp := resolveSpine_valid_and_regular (mode := .regWRTL) (Γ := stoneClauses G m)
    (base := []) (tLeft := .axiomLeaf (stoneVertexClause m G.n))
    (steps := steps) (learnedIn := []) (banned := [])
    hL_root hax trivial hR_valid hR_reg hnodup
    (fun _ _ hm => by simp [Clause.vars] at hm) hside_disj
    (fun _ _ hm => False.elim (List.not_mem_nil hm))
  have hroot : Clause.Eqv (buildBottomSegment G m).root ((range1 m).map (npLit 1)) := by
    dsimp only [buildBottomSegment]
    have h1 := resolveSpine_root [] (.axiomLeaf (stoneVertexClause m G.n)) steps hL_root
    refine Clause.eqv_trans h1 ?_
    intro l
    simp only [List.nil_append, List.mem_flatMap, List.mem_map, steps]
    constructor
    · rintro ⟨s, ⟨q, hq, rfl⟩, hl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      exact ⟨q, hq, hl.symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨q, hq, rfl⟩, by simp⟩
  refine ⟨hsp.1, hsp.2.1, hroot, ?_⟩
  intro u hnu huN
  by_cases heq : u = G.n
  · subst heq
    intro j hj1 hjm
    have hst_in : SpineStep.mk (pLit G.n j) [npLit 1 j] (learnAndSinkGadget G m G.n j) ∈ steps :=
      List.mem_map.mpr ⟨j, mem_range1.mpr ⟨hj1, hjm⟩, rfl⟩
    have hg := learnAndSinkGadget_valid (G := G) (m := m) (i := G.n) (j := j)
      (learned := (ResTree.axiomLeaf (stoneVertexClause m G.n)).postorderLearned .regWRTL [])
      hn1 (Nat.le_refl G.n) hm hj1 hjm
      (source_isThreeLearned hpred.1 hpred.2.1 _)
      (source_isThreeLearned hpred.2.2.1 hpred.2.2.2.1 _)
    rcases hg.2.2.2 with ⟨g, hg_mem, hge⟩ | ⟨d, hd_mem, hde⟩
    · exact Or.inl ⟨g, hg_mem, hge⟩
    · exact Or.inr ⟨d, hsp.2.2 _ hst_in d hd_mem, hde⟩
  · exact source_isThreeLearned (by omega) huN _

/-- Single layer for middle vertex `i` (`2 ≤ i < G.n`) stacked atop `prev` using `keepClauseSpine`. -/
def addSegLayer (G : StoneDAG) (m i : Nat) (prev : ResTree) : ResTree :=
  keepClauseSpine ((range1 m).map (npLit 1)) prev
    ((range1 m).map fun j => (pLit i j, learnAndSinkGadget G m i j))

/-- Chain of segments for vertices `G.n, G.n - 1, ..., k` (`k ≥ 2`). -/
def buildSegChain (G : StoneDAG) (m k : Nat) : ResTree :=
  if _hk : G.n ≤ k then
    buildBottomSegment G m
  else
    addSegLayer G m k (buildSegChain G m (k + 1))
termination_by G.n - k
decreasing_by omega

/-- Size bound for `addSegLayer`. -/
theorem addSegLayer_size_le (G : StoneDAG) (m i : Nat) (prev : ResTree) :
    (addSegLayer G m i prev).size ≤ prev.size + m * (6 * m * m + 2 * m + 4) := by
  dsimp only [addSegLayer]
  rw [keepClauseSpine_size]
  let stepFn : Nat → Lit × ResTree := fun j => (pLit i j, learnAndSinkGadget G m i j)
  change prev.size + (List.map (fun s => s.2.size + 1) ((range1 m).map stepFn)).sum ≤
    prev.size + m * (6 * m * m + 2 * m + 4)
  have hsum : ∀ (l : List Nat),
      (List.map (fun s => s.2.size + 1) (l.map stepFn)).sum ≤
        l.length * (6 * m * m + 2 * m + 4) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hs : (stepFn a).2.size + 1 ≤ 6 * m * m + 2 * m + 4 :=
        Nat.succ_le_succ (learnAndSinkGadget_size_le G m i a)
      omega
  have h1 := hsum (range1 m)
  rw [length_range1] at h1
  omega

/-- Size bound for `buildSegChain G m k`. -/
theorem buildSegChain_size_le (G : StoneDAG) (m k : Nat) (hkn : k ≤ G.n) :
    (buildSegChain G m k).size ≤ (G.n + 1 - k) * (m * (6 * m * m + 2 * m + 4) + 1) := by
  let rec go (d cur : Nat) (hd : G.n - cur = d) (hcn : cur ≤ G.n) :
      (buildSegChain G m cur).size ≤ (G.n + 1 - cur) * (m * (6 * m * m + 2 * m + 4) + 1) := by
    unfold buildSegChain
    split
    · next hk =>
      have hbs := buildBottomSegment_size_le G m
      have h1 : 1 ≤ G.n + 1 - cur := by omega
      have hmul : 1 * (m * (6 * m * m + 2 * m + 4) + 1) ≤
          (G.n + 1 - cur) * (m * (6 * m * m + 2 * m + 4) + 1) :=
        Nat.mul_le_mul_right _ h1
      omega
    · next hk =>
      have hk_lt : cur < G.n := Nat.lt_of_not_le hk
      have ih := go (G.n - (cur + 1)) (cur + 1) rfl (by omega)
      have hadd := addSegLayer_size_le G m cur (buildSegChain G m (cur + 1))
      have hstep : G.n + 1 - cur = (G.n + 1 - (cur + 1)) + 1 := by omega
      rw [hstep, Nat.add_mul, Nat.one_mul]
      omega
  exact go (G.n - k) k rfl hkn

/-- Pivot variables in `buildSegChain G m k` satisfy `u ≥ k` (`p_{u, *}` or `r_*`). -/
theorem buildSegChain_resolvedVars (G : StoneDAG) (m k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ G.n) :
    ∀ v ∈ (buildSegChain G m k).resolvedVars,
      (∃ u r, k ≤ u ∧ u ≤ G.N ∧ v = (StoneVar.p u r).toNat) ∨
      (∃ r, v = (StoneVar.r r).toNat) := by
  let rec go (d cur : Nat) (hd : G.n - cur = d) (hc1 : 1 ≤ cur) (hcn : cur ≤ G.n) :
      ∀ v ∈ (buildSegChain G m cur).resolvedVars,
        (∃ u r, cur ≤ u ∧ u ≤ G.N ∧ v = (StoneVar.p u r).toNat) ∨
        (∃ r, v = (StoneVar.r r).toNat) := by
    intro v hv
    unfold buildSegChain at hv
    split at hv
    · next hk =>
      have hn1 : 1 ≤ G.n := by omega
      rcases buildBottomSegment_resolvedVars G m hn1 v hv with ⟨u, r, hnu, huN, rfl⟩ | ⟨r, rfl⟩
      · exact Or.inl ⟨u, r, by omega, huN, rfl⟩
      · exact Or.inr ⟨r, rfl⟩
    · next hk =>
      have hk_lt : cur < G.n := Nat.lt_of_not_le hk
      have hcN : cur ≤ G.N := Nat.le_trans hcn (Nat.le_of_lt G.n_lt_N)
      dsimp only [addSegLayer] at hv
      rcases keepClauseSpine_resolvedVars _ _ _ v hv with hprev | ⟨s, hs, hvs⟩
      · rcases go (G.n - (cur + 1)) (cur + 1) rfl (by omega) (by omega) v hprev with
          ⟨u, r, hku, huN, rfl⟩ | ⟨r, rfl⟩
        · exact Or.inl ⟨u, r, by omega, huN, rfl⟩
        · exact Or.inr ⟨r, rfl⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
        rcases hvs with rfl | htr
        · exact Or.inl ⟨cur, j, Nat.le_refl cur, hcN, rfl⟩
        · rcases learnAndSinkGadget_resolvedVars G m cur j hc1 hcn v htr with
            ⟨u, r, hku, huN, rfl⟩ | ⟨r, rfl⟩
          · exact Or.inl ⟨u, r, by omega, huN, rfl⟩
          · exact Or.inr ⟨r, rfl⟩
  exact go (G.n - k) k rfl hk1 hkn

/-- Full invariant specification of `buildSegChain G m k` for `2 ≤ k ≤ G.n` and `2 ≤ m`. -/
theorem buildSegChain_valid (G : StoneDAG) (hn2 : 2 ≤ G.n) (m : Nat) (hm : 2 ≤ m)
    (k : Nat) (hk2 : 2 ≤ k) (hkn : k ≤ G.n) :
    (buildSegChain G m k).ValidDeriv .regWRTL (stoneClauses G m) [] ∧
    (buildSegChain G m k).IsRegularFrom [] ∧
    Clause.Eqv (buildSegChain G m k).root ((range1 m).map (npLit 1)) ∧
    (∀ u, k ≤ u → u ≤ G.N →
      IsVertexThreeLearned (stoneClauses G m) ((buildSegChain G m k).learnedClauses .regWRTL) m u) := by
  let rec go (d k : Nat) (hd : G.n - k = d) (hk2 : 2 ≤ k) (hkn : k ≤ G.n) :
      (buildSegChain G m k).ValidDeriv .regWRTL (stoneClauses G m) [] ∧
      (buildSegChain G m k).IsRegularFrom [] ∧
      Clause.Eqv (buildSegChain G m k).root ((range1 m).map (npLit 1)) ∧
      (∀ u, k ≤ u → u ≤ G.N →
        IsVertexThreeLearned (stoneClauses G m) ((buildSegChain G m k).learnedClauses .regWRTL) m u) := by
    unfold buildSegChain
    split
    · next hk =>
      have hbs := buildBottomSegment_valid G hn2 m hm
      have hkeq : k = G.n := by omega
      subst hkeq
      exact hbs
    · next hk =>
      have hk_lt : k < G.n := Nat.lt_of_not_le hk
      have ih := go (G.n - (k + 1)) (k + 1) rfl (by omega) (by omega)
      obtain ⟨hp_v, hp_reg, hp_root, hp_3⟩ := ih
      let prev := buildSegChain G m (k + 1)
      let C := (range1 m).map (npLit 1)
      let steps : List (Lit × ResTree) :=
        (range1 m).map fun j => (pLit k j, learnAndSinkGadget G m k j)
      have hpred := G.pred_spec k (by omega) hkn
      have h3_1 : IsVertexThreeLearned (stoneClauses G m) (prev.learnedClauses .regWRTL) m (G.pred1 k) :=
        hp_3 (G.pred1 k) hpred.1 hpred.2.1
      have h3_2 : IsVertexThreeLearned (stoneClauses G m) (prev.learnedClauses .regWRTL) m (G.pred2 k) :=
        hp_3 (G.pred2 k) hpred.2.2.1 hpred.2.2.2.1
      have hL_reg : prev.IsRegularFrom ([] ++ steps.map (·.1.var)) := by
        refine ResTree.isRegularFrom_of_disjoint hp_reg ?_
        intro v hv hmem
        simp only [List.nil_append, List.mem_map, steps] at hmem
        obtain ⟨s, hs_in, hseq⟩ := hmem
        obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only [pLit] at hseq
        rcases buildSegChain_resolvedVars G m (k + 1) (by omega) (by omega) v hv with
          ⟨u, r, hku, _, rfl⟩ | ⟨r, rfl⟩
        · have hinj := StoneVar.toNat_inj hseq.symm; injection hinj with huk; omega
        · exact pLit_var_ne_rLit_var _ _ _ hseq
      have hR_valid : ∀ s ∈ steps, s.2.ValidDeriv .regWRTL (stoneClauses G m) (prev.learnedClauses .regWRTL) := by
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
        obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
        exact (learnAndSinkGadget_valid (by omega) hkn hm hj1 hjm h3_1 h3_2).1
      have hR_rule : ∀ s ∈ steps,
          s.1.neg ∉ C ∧ s.1 ∉ C ∧ s.1 ∉ s.2.root ∧ (∀ l ∈ s.2.root, l = s.1.neg ∨ l ∈ C) := by
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
        obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
        have hg := learnAndSinkGadget_valid (by omega) hkn hm hj1 hjm h3_1 h3_2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hmem
          obtain ⟨q, _, hq⟩ := List.mem_map.mp hmem
          dsimp only [npLit, pLit, Lit.neg] at hq
          have hveq : (StoneVar.p 1 q).toNat = (StoneVar.p k j).toNat := congrArg Lit.var hq
          have hinj := StoneVar.toNat_inj hveq
          injection hinj with h1k; omega
        · intro hmem
          obtain ⟨q, _, hq⟩ := List.mem_map.mp hmem
          exact (npLit_ne_pLit 1 q k j) hq
        · intro hmem
          have h1 := (hg.2.2.1 (pLit k j)).mp hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with h | h
          · exact npLit_ne_pLit k j k j h.symm
          · exact npLit_ne_pLit 1 j k j h.symm
        · intro l hl
          have h1 := (hg.2.2.1 l).mp hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_map.mpr ⟨j, mem_range1.mpr ⟨hj1, hjm⟩, rfl⟩)
      have hR_reg : ∀ s ∈ steps, s.2.IsRegularFrom ([] ++ steps.map (·.1.var)) := by
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
        obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
        have hg := learnAndSinkGadget_valid (by omega) hkn hm hj1 hjm h3_1 h3_2
        refine ResTree.isRegularFrom_of_disjoint hg.2.1 ?_
        intro v hv hmem
        simp only [List.nil_append, List.mem_map, steps] at hmem
        obtain ⟨s', hs_in, hseq⟩ := hmem
        obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only [pLit] at hseq
        rcases learnAndSinkGadget_resolvedVars G m k j (by omega) hkn v hv with
          ⟨u, r, hku, _, rfl⟩ | ⟨r, rfl⟩
        · have hinj := StoneVar.toNat_inj hseq.symm; injection hinj with huk; omega
        · exact pLit_var_ne_rLit_var _ _ _ hseq
      have hnodup : (steps.map (·.1.var)).Nodup := by
        dsimp only [steps]
        rw [List.map_map]
        refine nodup_map_of_inj (fun a b h => ?_) (range1_nodup m)
        dsimp only [Function.comp, pLit] at h
        have hinj := StoneVar.toNat_inj h
        injection hinj with _ hab
      have hsp := keepClauseSpine_valid_and_regular (Γ := stoneClauses G m)
        (C := C) (tLeft := prev) (steps := steps) (learnedIn := [])
        (baseLearned := prev.learnedClauses .regWRTL) (banned := [])
        hp_root hp_v hL_reg (fun d hd => List.mem_append_left _ hd)
        hR_valid hR_rule hR_reg hnodup (fun _ _ hm => False.elim (List.not_mem_nil hm))
      have hroot : Clause.Eqv (addSegLayer G m k prev).root C :=
        keepClauseSpine_root_eqv C prev steps hp_root
      refine ⟨hsp.1, hsp.2.1, hroot, ?_⟩
      intro u hku huN
      by_cases heq : u = k
      · subst heq
        intro j hj1 hjm
        have hs_in : (pLit u j, learnAndSinkGadget G m u j) ∈ steps :=
          List.mem_map.mpr ⟨j, mem_range1.mpr ⟨hj1, hjm⟩, rfl⟩
        have hg := learnAndSinkGadget_valid (by omega) hkn hm hj1 hjm h3_1 h3_2
        rcases hg.2.2.2 with ⟨g, hg_mem, hge⟩ | ⟨d, hd_mem, hde⟩
        · exact Or.inl ⟨g, hg_mem, hge⟩
        · exact Or.inr ⟨d, hsp.2.2 _ hs_in d hd_mem, hde⟩
      · intro j hj1 hjm
        rcases hp_3 u (by omega) huN j hj1 hjm with ⟨g, hg_mem, hge⟩ | ⟨d, hd_mem, hde⟩
        · exact Or.inl ⟨g, hg_mem, hge⟩
        · exact Or.inr ⟨d, keepClauseSpine_left_learned_mem C prev steps hd_mem, hde⟩
  exact go (G.n - k) k rfl hk2 hkn

/-- Left subtree of Segment `1` (`n ≥ 2, m ≥ 2`): eliminates `¬p_{1,2}, ..., ¬p_{1,m}` from `prev`
to leave `[¬p_{1,1}]` using `learnAndSinkUnit G m 1`. -/
def buildTopLeft (G : StoneDAG) (m : Nat) (prev : ResTree) : ResTree :=
  shrinkSpine [npLit 1 1] prev
    (((range1 m).filter (· != 1)).map fun j =>
      { piv := npLit 1 j, side := [], tree := learnAndSinkUnit G m 1 })

/-- Right subtree of Segment `1` (`n ≥ 2, m ≥ 2`): resolves `stoneVertexClause m 1` with
`learnAndSinkUnit G m j` for `2 ≤ j ≤ m` to leave `[p_{1,1}]`. -/
def buildTopRight (G : StoneDAG) (m : Nat) : ResTree :=
  resolveSpine [pLit 1 1] (.axiomLeaf (stoneVertexClause m 1))
    (((range1 m).filter (· != 1)).map fun j =>
      { piv := pLit 1 j, side := [], tree := learnAndSinkUnit G m j })

/-- Complete `regWRTL` refutation for `2 ≤ G.n` and `2 ≤ m` built atop `buildSegChain G m 2`. -/
def buildTopClose (G : StoneDAG) (m : Nat) : ResTree :=
  .node (npLit 1 1) [] (buildTopLeft G m (buildSegChain G m 2)) (buildTopRight G m)

/-- Size bound for `buildTopClose`. -/
theorem buildTopClose_size_le (G : StoneDAG) (hn2 : 2 ≤ G.n) (m : Nat) :
    (buildTopClose G m).size ≤ (G.n + 2) * (m * (6 * m * m + 2 * m + 4) + 1) := by
  have hseg := buildSegChain_size_le G m 2 hn2
  have hL : (buildTopLeft G m (buildSegChain G m 2)).size ≤
      (buildSegChain G m 2).size + m * (6 * m * m + 2 * m + 4) := by
    dsimp only [buildTopLeft]
    rw [shrinkSpine_size]
    let stepFn : Nat → SpineStep := fun j =>
      { piv := npLit 1 j, side := [], tree := learnAndSinkUnit G m 1 }
    change (buildSegChain G m 2).size +
        (List.map (fun s => s.tree.size + 1) (((range1 m).filter (· != 1)).map stepFn)).sum ≤
      (buildSegChain G m 2).size + m * (6 * m * m + 2 * m + 4)
    have hsum : ∀ (l : List Nat),
        (List.map (fun s => s.tree.size + 1) (l.map stepFn)).sum ≤
          l.length * (6 * m * m + 2 * m + 4) := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hs : (stepFn a).tree.size + 1 ≤ 6 * m * m + 2 * m + 4 :=
          Nat.succ_le_succ (learnAndSinkUnit_size_le G m 1)
        omega
    have hlen : ((range1 m).filter (· != 1)).length ≤ (range1 m).length :=
      List.length_filter_le _ _
    rw [length_range1] at hlen
    have h1 := hsum ((range1 m).filter (· != 1))
    have hmul : ((range1 m).filter (· != 1)).length * (6 * m * m + 2 * m + 4) ≤
        m * (6 * m * m + 2 * m + 4) :=
      Nat.mul_le_mul_right _ hlen
    omega
  have hR : (buildTopRight G m).size ≤ m * (6 * m * m + 2 * m + 4) + 1 := by
    dsimp only [buildTopRight]
    rw [resolveSpine_size]
    dsimp only [ResTree.size]
    let stepFn : Nat → SpineStep := fun j =>
      { piv := pLit 1 j, side := [], tree := learnAndSinkUnit G m j }
    change 1 + (List.map (fun s => s.tree.size + 1) (((range1 m).filter (· != 1)).map stepFn)).sum ≤
      m * (6 * m * m + 2 * m + 4) + 1
    have hsum : ∀ (l : List Nat),
        (List.map (fun s => s.tree.size + 1) (l.map stepFn)).sum ≤
          l.length * (6 * m * m + 2 * m + 4) := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hs : (stepFn a).tree.size + 1 ≤ 6 * m * m + 2 * m + 4 :=
          Nat.succ_le_succ (learnAndSinkUnit_size_le G m a)
        omega
    have hlen : ((range1 m).filter (· != 1)).length ≤ (range1 m).length :=
      List.length_filter_le _ _
    rw [length_range1] at hlen
    have h1 := hsum ((range1 m).filter (· != 1))
    have hmul : ((range1 m).filter (· != 1)).length * (6 * m * m + 2 * m + 4) ≤
        m * (6 * m * m + 2 * m + 4) :=
      Nat.mul_le_mul_right _ hlen
    omega
  dsimp only [buildTopClose, ResTree.size]
  let W := m * (6 * m * m + 2 * m + 4) + 1
  have hW : 1 ≤ W := by dsimp only [W]; omega
  have hseg' : (buildSegChain G m 2).size ≤ (G.n + 1 - 2) * W := hseg
  have hL' : (buildTopLeft G m (buildSegChain G m 2)).size ≤ (buildSegChain G m 2).size + W := by
    dsimp only [W]; omega
  have hR' : (buildTopRight G m).size ≤ W := hR
  have hsub : (G.n + 1 - 2) * W + 2 * W = (G.n + 1) * W := by
    have h1 : G.n + 1 - 2 + 2 = G.n + 1 := by omega
    rw [← Nat.add_mul, h1]
  have hmul2 : (G.n + 1) * W + 1 * W = (G.n + 2) * W := by
    rw [← Nat.add_mul]
  have hW1 : 1 * W = W := Nat.one_mul W
  change 1 + (buildTopLeft G m (buildSegChain G m 2)).size + (buildTopRight G m).size ≤ (G.n + 2) * W
  omega

/-- Validity and regularity of `buildTopClose G m` when `2 ≤ G.n` and `2 ≤ m`. -/
theorem buildTopClose_valid (G : StoneDAG) (hn2 : 2 ≤ G.n) (m : Nat) (hm : 2 ≤ m) :
    IsRegWRTL (stoneClauses G m) (buildTopClose G m) [] := by
  have hseg := buildSegChain_valid G hn2 m hm 2 (Nat.le_refl 2) hn2
  obtain ⟨hseg_v, hseg_reg, hseg_root, hseg_3⟩ := hseg
  let prev := buildSegChain G m 2
  let restJs := (range1 m).filter (· != 1)
  have hpred := G.pred_spec 1 (Nat.le_refl 1) (by omega)
  have h3_1 : IsVertexThreeLearned (stoneClauses G m) (prev.learnedClauses .regWRTL) m (G.pred1 1) :=
    hseg_3 (G.pred1 1) hpred.1 hpred.2.1
  have h3_2 : IsVertexThreeLearned (stoneClauses G m) (prev.learnedClauses .regWRTL) m (G.pred2 1) :=
    hseg_3 (G.pred2 1) hpred.2.2.1 hpred.2.2.2.1
  have hnodup_rest : restJs.Nodup := (range1_nodup m).filter _
  let stepsL : List SpineStep :=
    restJs.map fun j => { piv := npLit 1 j, side := [], tree := learnAndSinkUnit G m 1 }
  have hL_root : Clause.Eqv prev.root ([npLit 1 1] ++ stepsL.map (·.piv)) := by
    intro l
    refine Iff.trans (hseg_root l) ?_
    simp only [stepsL, restJs, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_cons, List.not_mem_nil, or_false, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases hq1 : q = 1
      · subst hq1; exact Or.inl rfl
      · exact Or.inr ⟨{ piv := npLit 1 q, side := [], tree := learnAndSinkUnit G m 1 },
          ⟨q, ⟨hq, hq1⟩, rfl⟩, rfl⟩
    · rintro (rfl | ⟨s, ⟨q, ⟨hq, _⟩, rfl⟩, rfl⟩)
      · exact ⟨1, mem_range1.mpr ⟨Nat.le_refl 1, by omega⟩, rfl⟩
      · exact ⟨q, hq, rfl⟩
  have hL_reg : prev.IsRegularFrom ([(StoneVar.p 1 1).toNat] ++ stepsL.map (·.piv.var)) := by
    refine ResTree.isRegularFrom_of_disjoint hseg_reg ?_
    intro v hv hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      stepsL, npLit] at hmem
    rcases buildSegChain_resolvedVars G m 2 (by omega) hn2 v hv with
      ⟨u, r, hu2, _, rfl⟩ | ⟨r, rfl⟩
    · rcases hmem with h1 | ⟨s, hs_in, hseq⟩
      · have hinj := StoneVar.toNat_inj h1.symm; injection hinj with hu1; omega
      · obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only [npLit] at hseq
        have hinj := StoneVar.toNat_inj hseq.symm; injection hinj with hu1; omega
    · rcases hmem with h1 | ⟨s, hs_in, hseq⟩
      · exact pLit_var_ne_rLit_var _ _ _ h1.symm
      · obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only [npLit] at hseq
        exact pLit_var_ne_rLit_var _ _ _ hseq
  have hL_nodup : (stepsL.map (·.piv.var)).Nodup := by
    dsimp only [stepsL]
    rw [List.map_map]
    refine nodup_map_of_inj (fun a b h => ?_) hnodup_rest
    dsimp only [Function.comp, npLit] at h
    have hinj := StoneVar.toNat_inj h
    injection hinj with _ hab
  have hL_R_valid : ∀ st ∈ stepsL,
      st.tree.ValidDeriv .regWRTL (stoneClauses G m) (prev.learnedClauses .regWRTL) ∧
      Clause.Eqv st.tree.root [npLit 1 1] := by
    intro st hst
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hst
    have hu := learnAndSinkUnit_valid (by omega) hm (Nat.le_refl 1) (by omega) h3_1 h3_2
    exact ⟨hu.1, hu.2.2⟩
  have hL_R_reg : ∀ st ∈ stepsL,
      st.tree.IsRegularFrom ([(StoneVar.p 1 1).toNat] ++ stepsL.map (·.piv.var)) := by
    intro st hst
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hst
    have hu := learnAndSinkUnit_valid (by omega) hm (Nat.le_refl 1) (by omega) h3_1 h3_2
    refine ResTree.isRegularFrom_of_disjoint hu.2.1 ?_
    intro v hv hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      stepsL, npLit] at hmem
    rcases learnAndSinkUnit_resolvedVars G m 1 (by omega) v hv with
      ⟨u, k, hu1, _, rfl⟩ | ⟨k, rfl⟩
    · rcases hmem with h1 | ⟨s, hs_in, hseq⟩
      · have hinj := StoneVar.toNat_inj h1.symm; injection hinj with hu1'; omega
      · obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only [npLit] at hseq
        have hinj := StoneVar.toNat_inj hseq.symm; injection hinj with hu1'; omega
    · rcases hmem with h1 | ⟨s, hs_in, hseq⟩
      · exact pLit_var_ne_rLit_var _ _ _ h1.symm
      · obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only [npLit] at hseq
        exact pLit_var_ne_rLit_var _ _ _ hseq
  have hL_base_disj : ∀ st ∈ stepsL, st.piv.var ∉ Clause.vars [npLit 1 1] := by
    intro st hst hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    have hjne : j ≠ 1 := by simpa [restJs] using (List.mem_filter.mp hj).2
    simp only [Clause.vars, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨l, rfl, hlv⟩ := hmem
    dsimp only [npLit] at hlv
    have hinj := StoneVar.toNat_inj hlv
    injection hinj with _ hj1
    exact hjne hj1.symm
  have hL_banned_disj : ∀ st ∈ stepsL, st.piv.var ∉ [(StoneVar.p 1 1).toNat] := by
    intro st hst hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    have hjne : j ≠ 1 := by simpa [restJs] using (List.mem_filter.mp hj).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    dsimp only [npLit] at hmem
    have hinj := StoneVar.toNat_inj hmem
    injection hinj with _ hj1
    exact hjne hj1
  have hL_sp := shrinkSpine_valid_and_regular (Γ := stoneClauses G m)
    (base := [npLit 1 1]) (tLeft := prev) (steps := stepsL) (learnedIn := [])
    (baseLearned := prev.learnedClauses .regWRTL) (banned := [(StoneVar.p 1 1).toNat])
    hL_root hseg_v hL_reg (fun d hd => List.mem_append_left _ hd)
    hL_R_valid hL_R_reg hL_nodup hL_base_disj hL_banned_disj
  have hL_final_root : Clause.Eqv (buildTopLeft G m prev).root [npLit 1 1] :=
    shrinkSpine_root [npLit 1 1] prev stepsL hL_root
  let learnedAfterL := (buildTopLeft G m prev).postorderLearned .regWRTL []
  have hprev_in_L : ∀ d ∈ prev.learnedClauses .regWRTL, d ∈ learnedAfterL := fun d hd =>
    List.mem_append_left _ (shrinkSpine_left_learned_mem [npLit 1 1] prev stepsL hd)
  have h3_1_R : IsVertexThreeLearned (stoneClauses G m) learnedAfterL m (G.pred1 1) := by
    intro j hj1 hjm
    exact (h3_1 j hj1 hjm).mono hprev_in_L
  have h3_2_R : IsVertexThreeLearned (stoneClauses G m) learnedAfterL m (G.pred2 1) := by
    intro j hj1 hjm
    exact (h3_2 j hj1 hjm).mono hprev_in_L
  let stepsR : List SpineStep :=
    restJs.map fun j => { piv := pLit 1 j, side := [], tree := learnAndSinkUnit G m j }
  have hR_ax_root : Clause.Eqv (ResTree.axiomLeaf (stoneVertexClause m 1)).root
      ([pLit 1 1] ++ stepsR.map (·.piv)) := by
    intro l
    dsimp only [ResTree.root, stoneVertexClause]
    simp only [stepsR, restJs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases hq1 : q = 1
      · subst hq1; exact Or.inl rfl
      · exact Or.inr ⟨{ piv := pLit 1 q, side := [], tree := learnAndSinkUnit G m q },
          ⟨q, ⟨hq, hq1⟩, rfl⟩, rfl⟩
    · rintro (rfl | ⟨s, ⟨q, ⟨hq, _⟩, rfl⟩, rfl⟩)
      · exact ⟨1, mem_range1.mpr ⟨Nat.le_refl 1, by omega⟩, rfl⟩
      · exact ⟨q, hq, rfl⟩
  have hR_ax : (ResTree.axiomLeaf (stoneVertexClause m 1)).ValidDeriv .regWRTL
      (stoneClauses G m) learnedAfterL :=
    ⟨stoneVertexClause m 1, stoneVertexClause_mem (Nat.le_refl 1) G.N_pos, Clause.eqv_refl _⟩
  have hR_nodup : (stepsR.map (·.piv.var)).Nodup := by
    dsimp only [stepsR]
    rw [List.map_map]
    refine nodup_map_of_inj (fun a b h => ?_) hnodup_rest
    dsimp only [Function.comp, pLit] at h
    have hinj := StoneVar.toNat_inj h
    injection hinj with _ hab
  have hR_valid : ∀ st ∈ stepsR,
      st.tree.ValidDeriv .regWRTL (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m 1)).postorderLearned .regWRTL learnedAfterL) ∧
      Clause.Eqv st.tree.root (st.side ++ [st.piv.neg]) := by
    intro st hst
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    have hj' := (List.mem_filter.mp hj).1
    obtain ⟨hj1, hjm⟩ := mem_range1.mp hj'
    have h3_1' : IsVertexThreeLearned (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m 1)).postorderLearned .regWRTL learnedAfterL)
        m (G.pred1 1) := by
      intro q hq1 hqm; exact (h3_1_R q hq1 hqm).mono (fun _ h => ResTree.mem_postorderLearned_of_mem h)
    have h3_2' : IsVertexThreeLearned (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m 1)).postorderLearned .regWRTL learnedAfterL)
        m (G.pred2 1) := by
      intro q hq1 hqm; exact (h3_2_R q hq1 hqm).mono (fun _ h => ResTree.mem_postorderLearned_of_mem h)
    have hu := learnAndSinkUnit_valid (by omega) hm hj1 hjm h3_1' h3_2'
    exact ⟨hu.1, hu.2.2⟩
  have hR_reg : ∀ st ∈ stepsR, st.tree.IsRegularFrom ([(StoneVar.p 1 1).toNat] ++ st.piv.var ::
      ((stepsR.filter (fun s => s.piv.var != st.piv.var)).map (·.piv.var))) := by
    intro st hst
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    obtain ⟨hj1, hjm⟩ := mem_range1.mp (List.mem_filter.mp hj).1
    have hu := learnAndSinkUnit_valid (by omega) hm hj1 hjm h3_1_R h3_2_R
    refine ResTree.isRegularFrom_of_disjoint hu.2.1 ?_
    intro v hv hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_filter, stepsR, pLit] at hmem
    rcases learnAndSinkUnit_resolvedVars G m j (by omega) v hv with
      ⟨u, k, hu1, _, rfl⟩ | ⟨k, rfl⟩
    · rcases hmem with h1 | h1 | ⟨s, ⟨hs_in, _⟩, hseq⟩
      · have hinj := StoneVar.toNat_inj h1; injection hinj with hu1'; omega
      · have hinj := StoneVar.toNat_inj h1; injection hinj with hu1'; omega
      · obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only at hseq
        have hinj := StoneVar.toNat_inj hseq; injection hinj with hu1'; omega
    · rcases hmem with h1 | h1 | ⟨s, ⟨hs_in, _⟩, hseq⟩
      · exact pLit_var_ne_rLit_var _ _ _ h1.symm
      · exact pLit_var_ne_rLit_var _ _ _ h1.symm
      · obtain ⟨js, _, rfl⟩ := hs_in
        dsimp only at hseq
        exact pLit_var_ne_rLit_var _ _ _ hseq
  have hR_base_disj : ∀ st ∈ stepsR, st.piv.var ∉ Clause.vars [pLit 1 1] := by
    intro st hst hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    have hjne : j ≠ 1 := by simpa [restJs] using (List.mem_filter.mp hj).2
    simp only [Clause.vars, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨l, rfl, hlv⟩ := hmem
    dsimp only [pLit] at hlv
    have hinj := StoneVar.toNat_inj hlv
    injection hinj with _ hj1
    exact hjne hj1.symm
  have hR_banned_disj : ∀ st ∈ stepsR, st.piv.var ∉ [(StoneVar.p 1 1).toNat] := by
    intro st hst hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    have hjne : j ≠ 1 := by simpa [restJs] using (List.mem_filter.mp hj).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    dsimp only [pLit] at hmem
    have hinj := StoneVar.toNat_inj hmem
    injection hinj with _ hj1
    exact hjne hj1
  have hR_sp := resolveSpine_valid_and_regular (mode := .regWRTL) (Γ := stoneClauses G m)
    (base := [pLit 1 1]) (tLeft := .axiomLeaf (stoneVertexClause m 1))
    (steps := stepsR) (learnedIn := learnedAfterL) (banned := [(StoneVar.p 1 1).toNat])
    hR_ax_root hR_ax trivial hR_valid hR_reg hR_nodup hR_base_disj
    (fun _ _ s' hs' hm => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs'; simp [Clause.vars] at hm)
    hR_banned_disj
  have hR_final_root : Clause.Eqv (buildTopRight G m).root [pLit 1 1] := by
    dsimp only [buildTopRight]
    have h1 := resolveSpine_root [pLit 1 1] (.axiomLeaf (stoneVertexClause m 1)) stepsR hR_ax_root
    refine Clause.eqv_trans h1 ?_
    intro l
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false, stepsR]
    constructor
    · rintro (rfl | ⟨s, ⟨q, _, rfl⟩, hl⟩)
      · exact rfl
      · exact False.elim (List.not_mem_nil hl)
    · rintro rfl
      exact Or.inl rfl
  have htop_rule : ValidRule ProofMode.regWRTL.rule (npLit 1 1)
      (buildTopLeft G m prev).root (buildTopRight G m).root [] := by
    refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hmem
      have h1 := (hL_final_root (npLit 1 1).neg).mp hmem
      simp only [npLit_neg, List.mem_cons, List.not_mem_nil, or_false] at h1
      exact pLit_ne_npLit 1 1 1 1 h1
    · intro hmem
      have h1 := (hR_final_root (npLit 1 1)).mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      exact npLit_ne_pLit 1 1 1 1 h1
    · exact (hL_final_root _).mpr (List.mem_cons_self ..)
    · exact (hR_final_root _).mpr (by simp)
    · intro l
      rw [mem_resolventList_iff]
      simp only [List.not_mem_nil, false_iff]
      rintro (⟨hlL, hne⟩ | ⟨hlR, hne⟩)
      · have h1 := (hL_final_root l).mp hlL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        exact hne h1
      · have h1 := (hR_final_root l).mp hlR
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        exact hne h1
  refine ⟨⟨hL_sp.1, hR_sp.1, htop_rule⟩, ?_, Clause.eqv_refl []⟩
  dsimp only [buildTopClose, ResTree.IsRegularFrom, Clause.vars]
  exact ⟨by simp, hL_sp.2, hR_sp.2.1⟩

/-! ### Section 4: Unified `Theorem 1.14` for `regWRTL` and `PoolRes` -/

/-- Complete `regWRTL` refutation of `Stone(G, m)` for all `G : StoneDAG` and `1 ≤ m`. -/
def stoneRefuteWRTL (G : StoneDAG) (m : Nat) : ResTree :=
  if m ≤ 1 then stoneRefuteM1 G
  else if G.n = 0 then stoneRefuteN0 m
  else if G.n = 1 then stoneRefuteN1 G m
  else buildTopClose G m

/-- `stoneRefuteWRTL G m` is a valid `regWRTL` refutation of `stoneClauses G m` for all `1 ≤ m`. -/
theorem stoneRefuteWRTL_valid (G : StoneDAG) (m : Nat) (hm : 1 ≤ m) :
    IsRegWRTL (stoneClauses G m) (stoneRefuteWRTL G m) [] := by
  dsimp only [stoneRefuteWRTL]
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    rw [ite_true_of hm1]
    exact stoneRefuteM1_valid .regWRTL G
  · rw [ite_false_of hm1]
    by_cases hn0 : G.n = 0
    · rw [ite_true_of hn0]
      exact stoneRefuteN0_valid .regWRTL G hn0 m hm
    · rw [ite_false_of hn0]
      by_cases hn1 : G.n = 1
      · rw [ite_true_of hn1]
        exact stoneRefuteN1_valid G hn1 m (by omega)
      · rw [ite_false_of hn1]
        exact buildTopClose_valid G (by omega) m (by omega)

/-- Size bound `(stoneRefuteWRTL G m).size ≤ 28 * G.N * (m * m * m)` for all `1 ≤ m`. -/
theorem stoneRefuteWRTL_size_le (G : StoneDAG) (m : Nat) (hm : 1 ≤ m) :
    (stoneRefuteWRTL G m).size ≤ 28 * G.N * (m * m * m) := by
  have hN : 1 ≤ G.N := G.N_pos
  have h1m3 : 1 ≤ m * m * m := by
    have h1 : 1 ≤ m * m := Nat.mul_le_mul hm hm
    exact Nat.mul_le_mul h1 hm
  dsimp only [stoneRefuteWRTL]
  by_cases hm1 : m ≤ 1
  · rw [ite_true_of hm1, stoneRefuteM1_size]
    have hm_eq : m = 1 := by omega
    subst hm_eq
    omega
  · rw [ite_false_of hm1]
    have hm2 : 2 ≤ m := by omega
    have hcore : m * (6 * m * m + 2 * m + 4) + 1 ≤ 9 * (m * m * m) := by
      have h2m : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
      have h4m : 4 ≤ m * m := Nat.mul_le_mul hm2 hm2
      have h6 : 6 * m * m = 6 * (m * m) := Nat.mul_assoc 6 m m
      have hstep : 6 * m * m + 2 * m + 4 ≤ 8 * (m * m) := by omega
      have hmul : m * (6 * m * m + 2 * m + 4) ≤ m * (8 * (m * m)) :=
        Nat.mul_le_mul_left m hstep
      have heq8 : m * (8 * (m * m)) = 8 * (m * m * m) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      omega
    by_cases hn0 : G.n = 0
    · rw [ite_true_of hn0, stoneRefuteN0_size]
      have h4 : 4 * m + 1 ≤ 9 * (m * m * m) := by
        have hm_le_m3 : m ≤ m * m * m := by
          calc m = m * 1 * 1 := by simp
            _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul_left m hm) hm
        omega
      have h9 : 9 * (m * m * m) ≤ 28 * G.N * (m * m * m) := by
        have h28 : 9 ≤ 28 * G.N := by omega
        exact Nat.mul_le_mul_right _ h28
      omega
    · rw [ite_false_of hn0]
      by_cases hn1 : G.n = 1
      · rw [ite_true_of hn1]
        have hs := stoneRefuteN1_size_le G m
        have h9 : 9 * (m * m * m) ≤ 28 * G.N * (m * m * m) := by
          have h28 : 9 ≤ 28 * G.N := by omega
          exact Nat.mul_le_mul_right _ h28
        omega
      · rw [ite_false_of hn1]
        have hs := buildTopClose_size_le G (by omega) m
        have hn2N : G.n + 2 ≤ 3 * G.N := by
          have h := G.n_lt_N
          omega
        have hmul1 : (G.n + 2) * (m * (6 * m * m + 2 * m + 4) + 1) ≤
            (G.n + 2) * (9 * (m * m * m)) :=
          Nat.mul_le_mul_left _ hcore
        have hmul2 : (G.n + 2) * (9 * (m * m * m)) ≤ (3 * G.N) * (9 * (m * m * m)) :=
          Nat.mul_le_mul_right _ hn2N
        have heq : (3 * G.N) * (9 * (m * m * m)) = 27 * G.N * (m * m * m) := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        have h27 : 27 * G.N * (m * m * m) ≤ 28 * G.N * (m * m * m) :=
          Nat.mul_le_mul_right _ (by omega)
        omega

/-- **Theorem 1.14 (Buss–Kołodziejczyk 2014):** For every Stone DAG `G` and every `1 ≤ m`,
`Stone(G, m)` admits polynomial-size (`≤ 28 * G.N * m^3`) refutations in both `regWRTL` and `PoolRes`. -/
theorem bussK14_stone_regWRTL_and_pool_poly (G : StoneDAG) (m : Nat) (hm : 1 ≤ m) :
    (∃ tW, IsRegWRTL (stoneClauses G m) tW [] ∧ tW.size ≤ 28 * G.N * (m * m * m)) ∧
    (∃ tP, IsPoolProof (stoneClauses G m) tP [] ∧ tP.size ≤ 28 * G.N * (m * m * m)) := by
  have hw := stoneRefuteWRTL_valid G m hm
  have hws := stoneRefuteWRTL_size_le G m hm
  obtain ⟨hp, hps⟩ := prop18_regWRTL_to_pool_refut hw
  exact ⟨⟨stoneRefuteWRTL G m, hw, hws⟩,
    ⟨regWRTLToPool (stoneRefuteWRTL G m), hp, Nat.le_trans hps hws⟩⟩

/-! ### Section 6: Unfinished Clauses (`Defs. 4.1–4.3`), `closureFast`, and `Claims 4.4–4.5` -/

/-- Unfinished clause `(4.1)` represented as an ordered list of `(vertex, stone)` pairs
`(i_1, j_1), ..., (i_k, j_k)` (`i_1 < ... < i_k`), interpreted as `⋁ ¬p_{i_ℓ, j_ℓ}`. -/
abbrev UClause := List (Nat × Nat)

/-- Propositional clause corresponding to an unfinished clause (`npLit i j` for each `(i, j)`). -/
def UClause.toClause (uc : UClause) : Clause :=
  uc.map (fun p => npLit p.1 p.2)

/-- Domain vertices `dom(C) = [i_1, ..., i_k]` of an unfinished clause. -/
def UClause.dom (uc : UClause) : List Nat :=
  uc.map (·.1)

/-- Maximum vertex `max dom(C)` (`0` when `uc = []`). -/
def UClause.maxDom (uc : UClause) : Nat :=
  match uc.getLast? with
  | some p => p.1
  | none => 0

/-- Stone chosen at the maximum vertex (`0` when `uc = []`). -/
def UClause.lastStone (uc : UClause) : Nat :=
  match uc.getLast? with
  | some p => p.2
  | none => 0

/-- Strict ascending ordering on vertex indices in an unfinished clause `(4.2)`. -/
def UClause.IsSorted (uc : UClause) : Prop :=
  ∀ ℓ₁ ℓ₂, ℓ₁ < ℓ₂ → ℓ₂ < uc.length → uc[ℓ₁]!.1 < uc[ℓ₂]!.1

/-- Monotonicity of vertices along a sorted `UClause`. -/
theorem UClause.isSorted_le {uc : UClause} (hs : uc.IsSorted)
    {ℓ₁ ℓ₂ : Nat} (h12 : ℓ₁ ≤ ℓ₂) (h2 : ℓ₂ < uc.length) : uc[ℓ₁]!.1 ≤ uc[ℓ₂]!.1 := by
  by_cases heq : ℓ₁ = ℓ₂
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (hs ℓ₁ ℓ₂ (by omega) h2)

/-- Injectivity of sorted index lookup on `UClause` vertices. -/
theorem UClause.isSorted_inj {uc : UClause} (hs : uc.IsSorted)
    {ℓ₁ ℓ₂ : Nat} (h1 : ℓ₁ < uc.length) (h2 : ℓ₂ < uc.length)
    (heq : uc[ℓ₁]!.1 = uc[ℓ₂]!.1) : ℓ₁ = ℓ₂ := by
  rcases Nat.lt_trichotomy ℓ₁ ℓ₂ with h | h | h
  · have := hs ℓ₁ ℓ₂ h h2; omega
  · exact h
  · have := hs ℓ₂ ℓ₁ h h1; omega

private theorem getLast?_eq_some_last {α : Type _} [Inhabited α] (l : List α) (hne : l ≠ []) :
    l.getLast? = some l[l.length - 1]! := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => simp [getElem!_pos]
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne'
      simp only [List.getLast?_cons_cons] at ih' ⊢
      rw [ih']
      simp only [List.length_cons, Nat.add_sub_cancel]
      rfl

/-- Maximum domain vertex equals the last entry when `uc ≠ []`. -/
theorem UClause.maxDom_eq_last {uc : UClause} (hne : uc ≠ []) :
    uc.maxDom = uc[uc.length - 1]!.1 := by
  dsimp only [UClause.maxDom]
  rw [getLast?_eq_some_last uc hne]

/-- Last stone equals the stone of the last entry when `uc ≠ []`. -/
theorem UClause.lastStone_eq_last {uc : UClause} (hne : uc ≠ []) :
    uc.lastStone = uc[uc.length - 1]!.2 := by
  dsimp only [UClause.lastStone]
  rw [getLast?_eq_some_last uc hne]

/-- Every vertex in a sorted `UClause` is at most `maxDom`. -/
theorem UClause.le_maxDom {uc : UClause} (hs : uc.IsSorted) {ℓ : Nat}
    (hℓ : ℓ < uc.length) : uc[ℓ]!.1 ≤ uc.maxDom := by
  have hne : uc ≠ [] := by intro h; subst h; simp at hℓ
  rw [UClause.maxDom_eq_last hne]
  exact UClause.isSorted_le hs (by omega) (by omega)

/-- Find the `0`-based index in `uc` of vertex `v`, if present. -/
def findVertexIdx (uc : UClause) (v : Nat) : Option Nat :=
  uc.findIdx? (fun p => p.1 == v)

/-- Specification of `findVertexIdx`: valid index and matching vertex. -/
theorem findVertexIdx_spec {uc : UClause} {v ℓ : Nat}
    (h : findVertexIdx uc v = some ℓ) :
    ℓ < uc.length ∧ uc[ℓ]!.1 = v := by
  dsimp only [findVertexIdx] at h
  have hlt : ℓ < uc.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
  have hmem := List.findIdx?_eq_some_iff_getElem.mp h
  have heq : uc[ℓ].1 = v := by simpa using hmem.2.1
  rw [getElem!_pos uc ℓ hlt]
  exact ⟨hlt, heq⟩

/-- Completeness of `findVertexIdx` on a sorted `UClause`. -/
theorem findVertexIdx_eq_some_of_sorted {uc : UClause} (hs : uc.IsSorted) {ℓ : Nat}
    (hℓ : ℓ < uc.length) : findVertexIdx uc uc[ℓ]!.1 = some ℓ := by
  dsimp only [findVertexIdx]
  cases hf : uc.findIdx? (fun p => p.1 == uc[ℓ]!.1) with
  | none =>
    have hnone := List.findIdx?_eq_none_iff.mp hf
    have hmem := hnone uc[ℓ] (List.getElem_mem hℓ)
    rw [getElem!_pos uc ℓ hℓ] at hmem
    simp at hmem
  | some k =>
    have hk := findVertexIdx_spec hf
    have hkeq : k = ℓ := UClause.isSorted_inj hs hk.1 hℓ hk.2
    subst hkeq; rfl

/-- Characterization of `findVertexIdx uc v = none` as `v ∉ uc.dom`. -/
theorem findVertexIdx_none_iff {uc : UClause} {v : Nat} :
    findVertexIdx uc v = none ↔ v ∉ uc.dom := by
  dsimp only [findVertexIdx, UClause.dom]
  rw [List.findIdx?_eq_none_iff, List.mem_map]
  constructor
  · intro h ⟨p, hp, hpv⟩
    have := h p hp
    simp [hpv] at this
  · intro h p hp
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro hpv
    exact h ⟨p, hp, hpv⟩

/-- Maximum index `ℓ' > ℓ` (`ℓ' < uc.length`) sharing the same stone `j_{ℓ'} = j_ℓ`
(`Definition 4.1`). -/
def maxBypasserIdx (uc : UClause) (ℓ : Nat) : Option Nat :=
  if _hℓ : ℓ < uc.length then
    let j := uc[ℓ]!.2
    ((List.range uc.length).filter (fun ℓ' => decide (ℓ < ℓ' ∧ uc[ℓ']!.2 == j))).getLast?
  else none

/-- Whether index `ℓ` is bypassed in `uc` (`Definition 4.1`). -/
def isBypassed (uc : UClause) (ℓ : Nat) : Bool :=
  (maxBypasserIdx uc ℓ).isSome

/-- Specification of `maxBypasserIdx uc ℓ = some ℓ'`. -/
theorem mem_maxBypasserIdx {uc : UClause} {ℓ ℓ' : Nat}
    (h : maxBypasserIdx uc ℓ = some ℓ') :
    ℓ < ℓ' ∧ ℓ' < uc.length ∧ uc[ℓ']!.2 = uc[ℓ]!.2 ∧
    ∀ ℓ'', ℓ' < ℓ'' → ℓ'' < uc.length → uc[ℓ'']!.2 ≠ uc[ℓ]!.2 := by
  dsimp only [maxBypasserIdx] at h
  split at h
  · next hℓ =>
    let xs := (List.range uc.length).filter (fun x => decide (ℓ < x ∧ uc[x]!.2 == uc[ℓ]!.2))
    have hne : xs ≠ [] := by
      intro he; change xs.getLast? = some ℓ' at h; rw [he] at h; simp at h
    have hlast := getLast?_eq_some_last xs hne
    change xs.getLast? = some ℓ' at h
    rw [hlast] at h
    injection h with hℓ'
    have hxs_pos : 0 < xs.length := by
      cases hxs : xs with
      | nil => exact absurd hxs hne
      | cons _ _ => simp
    have hmem : ℓ' ∈ xs := by
      rw [← hℓ', getElem!_pos xs (xs.length - 1) (by omega)]
      exact List.getElem_mem (by omega)
    have hf := List.mem_filter.mp hmem
    have hrange := List.mem_range.mp hf.1
    have hcond : ℓ < ℓ' ∧ uc[ℓ']!.2 = uc[ℓ]!.2 := by simpa using hf.2
    refine ⟨hcond.1, hrange, hcond.2, ?_⟩
    intro ℓ'' hgt hlt'' heq
    have hm'' : ℓ'' ∈ xs := List.mem_filter.mpr ⟨List.mem_range.mpr hlt'',
      by simpa [Nat.lt_trans hcond.1 hgt] using heq⟩
    have hsorted : xs.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have hidx : ∀ a b, a < b → b < xs.length → xs[a]! < xs[b]! := by
      intro a b hab hb
      have hget := List.pairwise_iff_getElem.mp hsorted a b (Nat.lt_trans hab hb) hb hab
      rwa [getElem!_pos xs a (Nat.lt_trans hab hb), getElem!_pos xs b hb]
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hm''
    have hidx_bang : xs[idx]! = ℓ'' := by rw [getElem!_pos xs idx hidx_lt]; exact hidx_eq
    by_cases hlast_idx : idx = xs.length - 1
    · have hget_last : xs[idx]! = xs[xs.length - 1]! := by congr 1
      rw [hidx_bang, hℓ'] at hget_last
      omega
    · have hlt_last := hidx idx (xs.length - 1) (by omega) (by omega)
      rw [hidx_bang, hℓ'] at hlt_last
      omega
  · contradiction

/-- Characterization of `maxBypasserIdx uc ℓ = none`. -/
theorem maxBypasserIdx_none_iff {uc : UClause} {ℓ : Nat} (hℓ : ℓ < uc.length) :
    maxBypasserIdx uc ℓ = none ↔ ∀ ℓ', ℓ < ℓ' → ℓ' < uc.length → uc[ℓ']!.2 ≠ uc[ℓ]!.2 := by
  dsimp only [maxBypasserIdx]
  rw [dite_eq_left hℓ]
  let xs := (List.range uc.length).filter (fun x => decide (ℓ < x ∧ uc[x]!.2 == uc[ℓ]!.2))
  change xs.getLast? = none ↔ _
  constructor
  · intro h ℓ' hgt hlt' heq
    have hnil : xs = [] := by
      cases hxs : xs with
      | nil => rfl
      | cons a as => rw [hxs] at h; simp at h
    have hm : ℓ' ∈ xs := List.mem_filter.mpr ⟨List.mem_range.mpr hlt', by simpa [hgt] using heq⟩
    rw [hnil] at hm
    contradiction
  · intro hall
    have hnil : xs = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      have hf := List.mem_filter.mp hx
      have hrange := List.mem_range.mp hf.1
      have hcond : ℓ < x ∧ uc[x]!.2 = uc[ℓ]!.2 := by simpa using hf.2
      exact hall x hcond.1 hrange hcond.2
    rw [hnil]; rfl

/-- A max-bypasser index is itself not bypassed. -/
theorem maxBypasser_not_bypassed {uc : UClause} {ℓ ℓ' : Nat}
    (h : maxBypasserIdx uc ℓ = some ℓ') : isBypassed uc ℓ' = false := by
  obtain ⟨_, hlt', heq, hall⟩ := mem_maxBypasserIdx h
  dsimp only [isBypassed]
  rw [(maxBypasserIdx_none_iff hlt').mpr (fun ℓ'' hgt hlt'' => by
    rw [heq]; exact hall ℓ'' hgt hlt'')]
  rfl

/-- Existence of a max-bypasser whenever a later index shares a stone. -/
theorem maxBypasser_of_same_stone {uc : UClause} {ℓ ℓ' : Nat}
    (hℓ : ℓ < uc.length) (hgt : ℓ < ℓ') (hlt' : ℓ' < uc.length)
    (hstone : uc[ℓ']!.2 = uc[ℓ]!.2) :
    ∃ m, maxBypasserIdx uc ℓ = some m ∧ ℓ' ≤ m := by
  cases hm : maxBypasserIdx uc ℓ with
  | none =>
    exact absurd hstone ((maxBypasserIdx_none_iff hℓ).mp hm ℓ' hgt hlt')
  | some m =>
    obtain ⟨_, _, _, hall⟩ := mem_maxBypasserIdx hm
    refine ⟨m, rfl, ?_⟩
    by_cases hle : ℓ' ≤ m
    · exact hle
    · exact absurd hstone (hall ℓ' (by omega) hlt')

/-- Indices in `uc` that directly support `ℓ` (`Definition 4.1`): either `maxBypasserIdx uc ℓ`
when bypassed, or the predecessor indices present in `uc` when not bypassed. -/
def directSupportIdxs (G : StoneDAG) (uc : UClause) (ℓ : Nat) : List Nat :=
  if _hℓ : ℓ < uc.length then
    match maxBypasserIdx uc ℓ with
    | some ℓ' => [ℓ']
    | none =>
      let p1 := G.pred1 uc[ℓ]!.1
      let p2 := G.pred2 uc[ℓ]!.1
      let l1 := match findVertexIdx uc p1 with | some a => [a] | none => []
      let l2 := match findVertexIdx uc p2 with | some b => [b] | none => []
      l1 ++ l2
  else []

/-- Direct support indices strictly increase within `uc.length`. -/
theorem directSupportIdxs_gt {G : StoneDAG} {uc : UClause}
    (hs : uc.IsSorted) (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n)
    {ℓ ℓ' : Nat} (hm : ℓ' ∈ directSupportIdxs G uc ℓ) :
    ℓ < ℓ' ∧ ℓ' < uc.length := by
  dsimp only [directSupportIdxs] at hm
  split at hm
  · next hℓ =>
    cases hmb : maxBypasserIdx uc ℓ with
    | some m =>
      rw [hmb] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      have hspec := mem_maxBypasserIdx hmb
      exact ⟨hspec.1, hspec.2.1⟩
    | none =>
      rw [hmb] at hm
      dsimp only at hm
      have hmemℓ : uc[ℓ]! ∈ uc := by rw [getElem!_pos uc ℓ hℓ]; exact List.getElem_mem hℓ
      have hbound := hdom uc[ℓ]! hmemℓ
      have hpred := G.pred_spec uc[ℓ]!.1 hbound.1 hbound.2
      rcases List.mem_append.mp hm with h1 | h2
      · cases hf1 : findVertexIdx uc (G.pred1 uc[ℓ]!.1) with
        | none => rw [hf1] at h1; simp at h1
        | some a =>
          rw [hf1] at h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1
          have ha := findVertexIdx_spec hf1
          have hltv : uc[ℓ]!.1 < uc[ℓ']!.1 := ha.2 ▸ hpred.1
          have hlt_idx : ℓ < ℓ' := by
            by_cases hle : ℓ' ≤ ℓ
            · have := UClause.isSorted_le hs hle hℓ; omega
            · omega
          exact ⟨hlt_idx, ha.1⟩
      · cases hf2 : findVertexIdx uc (G.pred2 uc[ℓ]!.1) with
        | none => rw [hf2] at h2; simp at h2
        | some b =>
          rw [hf2] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; subst h2
          have hb := findVertexIdx_spec hf2
          have hltv : uc[ℓ]!.1 < uc[ℓ']!.1 := hb.2 ▸ hpred.2.2.1
          have hlt_idx : ℓ < ℓ' := by
            by_cases hle : ℓ' ≤ ℓ
            · have := UClause.isSorted_le hs hle hℓ; omega
            · omega
          exact ⟨hlt_idx, hb.1⟩
  · simp at hm

/-- Generic `O(n^2)` ascending graph closure on `{0, ..., n - 1}` from `ℓ₀`. -/
def closureFast (n : Nat) (stepFn : Nat → List Nat) (ℓ₀ : Nat) : List Nat :=
  if ℓ₀ < n then
    (List.range n).foldl (fun acc x =>
      if acc.contains x then acc ++ (stepFn x).filter (fun y => !acc.contains y)
      else acc) [ℓ₀]
  else []

private theorem mem_foldl_closure_step (stepFn : Nat → List Nat) (acc : List Nat) (x y : Nat) :
    y ∈ (if acc.contains x then acc ++ (stepFn x).filter (fun z => !acc.contains z) else acc) ↔
    y ∈ acc ∨ (x ∈ acc ∧ y ∈ stepFn x) := by
  by_cases hcx : acc.contains x = true
  · have hxm : x ∈ acc := contains_true_iff_mem.mp hcx
    rw [ite_true_of hcx, List.mem_append, List.mem_filter]
    constructor
    · rintro (hya | ⟨hyd, _⟩)
      · exact Or.inl hya
      · exact Or.inr ⟨hxm, hyd⟩
    · rintro (hya | ⟨_, hyd⟩)
      · exact Or.inl hya
      · by_cases hy : acc.contains y = true
        · exact Or.inl (contains_true_iff_mem.mp hy)
        · have hyna : y ∉ acc := fun hm => hy (contains_true_iff_mem.mpr hm)
          exact Or.inr ⟨hyd, by simp [hyna]⟩
  · have hnx : x ∉ acc := fun hm => hcx (contains_true_iff_mem.mpr hm)
    rw [ite_false_of hcx]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨hx, _⟩ => absurd hx hnx)⟩

/-- Seed index `ℓ₀ < n` belongs to `closureFast n stepFn ℓ₀`. -/
theorem closureFast_self {n : Nat} {stepFn : Nat → List Nat} {ℓ₀ : Nat}
    (hℓ : ℓ₀ < n) : ℓ₀ ∈ closureFast n stepFn ℓ₀ := by
  dsimp only [closureFast]
  rw [ite_true_of hℓ]
  have hmono : ∀ (xs : List Nat) (acc : List Nat), ℓ₀ ∈ acc →
      ℓ₀ ∈ xs.foldl (fun a x => if a.contains x then
        a ++ (stepFn x).filter (fun y => !a.contains y) else a) acc := by
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons a as ih =>
      intro acc h; exact ih _ ((mem_foldl_closure_step stepFn acc a ℓ₀).mpr (Or.inl h))
  exact hmono (List.range n) [ℓ₀] (List.mem_cons_self ..)

/-- Forward closure of `closureFast n stepFn ℓ₀` under `stepFn`. -/
theorem closureFast_closed {n : Nat} {stepFn : Nat → List Nat}
    (hstep : ∀ {x y : Nat}, y ∈ stepFn x → x < y ∧ y < n)
    {ℓ₀ x y : Nat} (hx : x ∈ closureFast n stepFn ℓ₀) (hy : y ∈ stepFn x) :
    y ∈ closureFast n stepFn ℓ₀ := by
  by_cases hℓ : ℓ₀ < n
  · dsimp only [closureFast] at hx ⊢
    rw [ite_true_of hℓ] at hx ⊢
    have ⟨hxy, hyl⟩ := hstep hy
    have hxl : x < n := Nat.lt_trans hxy hyl
    let step : List Nat → Nat → List Nat := fun a z =>
      if a.contains z then a ++ (stepFn z).filter (fun w => !a.contains w) else a
    have hsplit : List.range n = List.range x ++ [x] ++
        ((List.range (n - (x + 1))).map (· + (x + 1))) := by
      have hrange : List.range n = List.range ((x + 1) + (n - (x + 1))) :=
        congrArg List.range (by omega)
      rw [hrange, List.range_add, List.range_succ]
      simp only [List.append_assoc]
      congr 2; apply List.map_congr_left; intro k _; omega
    have hmono : ∀ (xs : List Nat) (acc : List Nat) (z : Nat), z ∈ acc → z ∈ xs.foldl step acc := by
      intro xs; induction xs with
      | nil => intro acc z hz; exact hz
      | cons a as ih => intro acc z hz; exact ih _ z ((mem_foldl_closure_step stepFn acc a z).mpr (Or.inl hz))
    have hnotin : ∀ (xs : List Nat) (acc : List Nat) (z : Nat),
        (∀ w ∈ xs, z < w) → z ∈ xs.foldl step acc → z ∈ acc := by
      intro xs; induction xs with
      | nil => intro acc z _ hz; exact hz
      | cons a as ih =>
        intro acc z hw hz
        have h1 := ih (step acc a) z (fun w hwm => hw w (List.mem_cons_of_mem _ hwm)) hz
        rcases (mem_foldl_closure_step stepFn acc a z).mp h1 with hza | ⟨_, hzd⟩
        · exact hza
        · have hax := hw a (List.mem_cons_self ..); have := (hstep hzd).1; omega
    rw [hsplit, List.foldl_append, List.foldl_append] at hx ⊢
    change y ∈ ((List.range (n - (x + 1))).map (· + (x + 1))).foldl step
        (([x] : List Nat).foldl step ((List.range x).foldl step [ℓ₀]))
    change x ∈ ((List.range (n - (x + 1))).map (· + (x + 1))).foldl step
        (([x] : List Nat).foldl step ((List.range x).foldl step [ℓ₀])) at hx
    let acc₁ := (List.range x).foldl step [ℓ₀]
    let acc₂ := ([x] : List Nat).foldl step acc₁
    have hx_acc2 : x ∈ acc₂ := by
      apply hnotin ((List.range (n - (x + 1))).map (· + (x + 1))) acc₂ x ?_ hx
      intro w hw; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw; omega
    have hx_acc1 : x ∈ acc₁ := by
      dsimp only [acc₂, List.foldl_cons, List.foldl_nil] at hx_acc2
      rcases (mem_foldl_closure_step stepFn acc₁ x x).mp hx_acc2 with h1 | ⟨_, h2⟩
      · exact h1
      · have := (hstep h2).1; omega
    have hy_acc2 : y ∈ acc₂ := by
      dsimp only [acc₂, List.foldl_cons, List.foldl_nil]
      exact (mem_foldl_closure_step stepFn acc₁ x y).mpr (Or.inr ⟨hx_acc1, hy⟩)
    exact hmono ((List.range (n - (x + 1))).map (· + (x + 1))) acc₂ y hy_acc2
  · dsimp only [closureFast] at hx; rw [ite_false_of hℓ] at hx; simp at hx

/-- Induction principle along ascending `closureFast` steps. -/
theorem closureFast_ind {n : Nat} {stepFn : Nat → List Nat}
    (hstep : ∀ {x y : Nat}, y ∈ stepFn x → x < y ∧ y < n)
    {ℓ₀ : Nat} (P : Nat → Prop) (hbase : P ℓ₀)
    (hind : ∀ x y, x ∈ closureFast n stepFn ℓ₀ → P x → y ∈ stepFn x → P y) :
    ∀ z ∈ closureFast n stepFn ℓ₀, P z := by
  by_cases hℓ : ℓ₀ < n
  · let step : List Nat → Nat → List Nat := fun a x =>
      if a.contains x then a ++ (stepFn x).filter (fun y => !a.contains y) else a
    have hinv : ∀ (k : Nat), k ≤ n →
        ∀ z ∈ (List.range k).foldl step [ℓ₀], z ∈ closureFast n stepFn ℓ₀ ∧ P z := by
      intro k hk
      induction k with
      | zero =>
        intro z hz
        simp only [List.range_zero, List.foldl_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        subst hz; exact ⟨closureFast_self hℓ, hbase⟩
      | succ j ih =>
        intro z hz
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hz
        rcases (mem_foldl_closure_step stepFn ((List.range j).foldl step [ℓ₀]) j z).mp hz with
          hjz | ⟨hj_acc, hjz_dir⟩
        · exact ih (by omega) z hjz
        · obtain ⟨hj_supp, hj_p⟩ := ih (by omega) j hj_acc
          exact ⟨closureFast_closed hstep hj_supp hjz_dir, hind j z hj_supp hj_p hjz_dir⟩
    intro z hz
    dsimp only [closureFast] at hz; rw [ite_true_of hℓ] at hz
    exact (hinv n (Nat.le_refl _) z hz).2
  · intro z hz; dsimp only [closureFast] at hz; rw [ite_false_of hℓ] at hz; simp at hz

/-- Every member of `closureFast` lies in `[ℓ₀, n)`. -/
theorem closureFast_lt {n : Nat} {stepFn : Nat → List Nat}
    (hstep : ∀ {x y : Nat}, y ∈ stepFn x → x < y ∧ y < n)
    {ℓ₀ z : Nat} (hℓ : ℓ₀ < n) (hz : z ∈ closureFast n stepFn ℓ₀) : ℓ₀ ≤ z ∧ z < n :=
  closureFast_ind hstep (fun w => ℓ₀ ≤ w ∧ w < n) ⟨Nat.le_refl ℓ₀, hℓ⟩
    (fun _ _ _ ⟨hle, _⟩ hdir => by have := hstep hdir; exact ⟨by omega, this.2⟩) z hz

/-- Polynomial-time (`O(k^2)`) ascending closure computing `S_ℓ(uc)` (`Definition 4.1`). -/
def supportSetFast (G : StoneDAG) (uc : UClause) (ℓ : Nat) : List Nat :=
  closureFast uc.length (directSupportIdxs G uc) ℓ

/-- Seed index `ℓ < uc.length` belongs to `supportSetFast G uc ℓ`. -/
theorem supportSetFast_self {G : StoneDAG} {uc : UClause} {ℓ : Nat}
    (hℓ : ℓ < uc.length) : ℓ ∈ supportSetFast G uc ℓ :=
  closureFast_self hℓ

/-- Closure of `supportSetFast` under `directSupportIdxs`. -/
theorem supportSetFast_closed {G : StoneDAG} {uc : UClause}
    (hs : uc.IsSorted) (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n)
    {ℓ x y : Nat} (hx : x ∈ supportSetFast G uc ℓ) (hy : y ∈ directSupportIdxs G uc x) :
    y ∈ supportSetFast G uc ℓ :=
  closureFast_closed (directSupportIdxs_gt hs hdom) hx hy

/-- Induction principle for `supportSetFast`. -/
theorem supportSetFast_ind {G : StoneDAG} {uc : UClause}
    (hs : uc.IsSorted) (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n)
    {ℓ : Nat} (P : Nat → Prop) (hbase : P ℓ)
    (hstep : ∀ x y, x ∈ supportSetFast G uc ℓ → P x → y ∈ directSupportIdxs G uc x → P y) :
    ∀ z ∈ supportSetFast G uc ℓ, P z :=
  closureFast_ind (directSupportIdxs_gt hs hdom) P hbase hstep

/-- Every member of `supportSetFast G uc ℓ` lies in `[ℓ, uc.length)`. -/
theorem supportSetFast_lt {G : StoneDAG} {uc : UClause}
    (hs : uc.IsSorted) (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n)
    {ℓ z : Nat} (hℓ : ℓ < uc.length) (hz : z ∈ supportSetFast G uc ℓ) :
    ℓ ≤ z ∧ z < uc.length :=
  closureFast_lt (directSupportIdxs_gt hs hdom) hℓ hz

/-- Whether vertex `v` is `3`-learned under map `L` (`G.n < v` or `L v j ≥ 3` for `1 ≤ j ≤ m`). -/
def isVertex3Bool (L : Nat → Nat → Nat) (m : Nat) (G : StoneDAG) (v : Nat) : Bool :=
  decide (G.n < v) || (range1 m).all (fun j => decide (3 ≤ L v j))

/-- Propositional counterpart of `isVertex3Bool`. -/
def IsVertex3 (L : Nat → Nat → Nat) (m : Nat) (G : StoneDAG) (v : Nat) : Prop :=
  G.n < v ∨ ∀ j, 1 ≤ j → j ≤ m → 3 ≤ L v j

/-- Boolean correctness of `isVertex3Bool`. -/
theorem isVertex3Bool_eq_true_iff {L : Nat → Nat → Nat} {m : Nat} {G : StoneDAG} {v : Nat} :
    isVertex3Bool L m G v = true ↔ IsVertex3 L m G v := by
  dsimp only [isVertex3Bool, IsVertex3]
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, mem_range1, and_imp]

/-- Well-formedness invariant (`Definition 4.2`) for an unfinished clause `uc` and ancestor
branch-variable domain `poolDoms` under learning map `L`. -/
def WellFormedUnfinished (G : StoneDAG) (m : Nat) (L : Nat → Nat → Nat)
    (uc : UClause) (poolDoms : List Nat) : Prop :=
  if uc = [] then poolDoms = []
  else
    uc.IsSorted ∧
    uc[0]!.1 = 1 ∧
    uc.maxDom ≤ G.n ∧
    (∀ p ∈ uc, 1 ≤ p.2 ∧ p.2 ≤ m) ∧
    (∀ u ∈ poolDoms, 1 ≤ u ∧ u ≤ uc.maxDom) ∧
    (∀ u ∈ uc.dom, u ∈ poolDoms) ∧
    (∀ ℓ, ℓ < uc.length → isBypassed uc ℓ = false →
      (∀ p ∈ [G.pred1 uc[ℓ]!.1, G.pred2 uc[ℓ]!.1],
        p ∈ uc.dom ∨ (IsVertex3 L m G p ∧ p ∉ poolDoms) ∨
        (uc.maxDom < p ∧ p ≤ G.n ∧ ¬ IsVertex3 L m G p))) ∧
    (∀ ℓ, ℓ < uc.length → ℓ ∈ supportSetFast G uc 0)

/-- Constructive choice of the least extendible predecessor `i_{k+1}` (`Definition 4.3`), returning
`none` when `uc` is non-extendible. -/
def chooseNextVertex (G : StoneDAG) (m : Nat) (L : Nat → Nat → Nat) (uc : UClause) : Option Nat :=
  if uc = [] then
    if 1 ≤ G.n then some 1 else none
  else
    let cands := (List.range uc.length).flatMap fun ℓ =>
      if isBypassed uc ℓ then []
      else
        [G.pred1 uc[ℓ]!.1, G.pred2 uc[ℓ]!.1].filter fun p =>
          decide (uc.maxDom < p ∧ p ≤ G.n ∧ !isVertex3Bool L m G p)
    match cands with
    | [] => none
    | x :: xs => some (xs.foldl min x)

/-- Extendibility predicate (`Definition 4.3`): `chooseNextVertex` finds an extendible `i_{k+1}`. -/
def Extendible (G : StoneDAG) (m : Nat) (L : Nat → Nat → Nat) (uc : UClause) : Prop :=
  (chooseNextVertex G m L uc).isSome = true

/-- Specification of `chooseNextVertex`: least unbypassed non-`3`-learned predecessor. -/
theorem chooseNextVertex_spec {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {iNext : Nat} (hne : uc ≠ [])
    (hch : chooseNextVertex G m L uc = some iNext) :
    uc.maxDom < iNext ∧ iNext ≤ G.n ∧ ¬ IsVertex3 L m G iNext ∧
    (∃ ℓ, ℓ < uc.length ∧ isBypassed uc ℓ = false ∧
      (G.pred1 uc[ℓ]!.1 = iNext ∨ G.pred2 uc[ℓ]!.1 = iNext)) ∧
    (∀ ℓ, ℓ < uc.length → isBypassed uc ℓ = false →
      ∀ p ∈ [G.pred1 uc[ℓ]!.1, G.pred2 uc[ℓ]!.1],
        uc.maxDom < p → p ≤ G.n → ¬ IsVertex3 L m G p → iNext ≤ p) := by
  dsimp only [chooseNextVertex] at hch
  rw [ite_false_of hne] at hch
  let cands := (List.range uc.length).flatMap fun ℓ =>
    if isBypassed uc ℓ then []
    else [G.pred1 uc[ℓ]!.1, G.pred2 uc[ℓ]!.1].filter fun p =>
      decide (uc.maxDom < p ∧ p ≤ G.n ∧ !isVertex3Bool L m G p)
  have hmem_cands : ∀ y, y ∈ cands ↔ ∃ ℓ, ℓ < uc.length ∧ isBypassed uc ℓ = false ∧
      (y = G.pred1 uc[ℓ]!.1 ∨ y = G.pred2 uc[ℓ]!.1) ∧
      uc.maxDom < y ∧ y ≤ G.n ∧ ¬ IsVertex3 L m G y := by
    intro y
    dsimp only [cands]
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨ℓ, hℓ, hy⟩
      by_cases hb : isBypassed uc ℓ = true
      · rw [ite_true_of hb] at hy; simp at hy
      · rw [ite_false_of hb] at hy
        obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1
        simp only [decide_eq_true_eq, Bool.not_eq_true'] at hy2
        have hn3 : ¬ IsVertex3 L m G y := fun h3 => by
          have hb3 := isVertex3Bool_eq_true_iff.mpr h3
          rw [hb3] at hy2
          exact Bool.noConfusion hy2.2.2
        exact ⟨ℓ, hℓ, by cases h : isBypassed uc ℓ <;> simp_all, hy1, hy2.1, hy2.2.1, hn3⟩
    · rintro ⟨ℓ, hℓ, hb, hy, hgt, hle, hn3⟩
      refine ⟨ℓ, hℓ, ?_⟩
      rw [ite_false_of (by simp [hb])]
      refine List.mem_filter.mpr ⟨by simpa using hy, ?_⟩
      have hb3 : isVertex3Bool L m G y = false := by
        cases h : isVertex3Bool L m G y
        · rfl
        · exact absurd (isVertex3Bool_eq_true_iff.mp h) hn3
      simp [hgt, hle, hb3]
  cases hc : (List.flatMap (fun ℓ => if isBypassed uc ℓ then []
      else [G.pred1 uc[ℓ]!.1, G.pred2 uc[ℓ]!.1].filter fun p =>
        decide (uc.maxDom < p ∧ p ≤ G.n ∧ !isVertex3Bool L m G p)) (List.range uc.length)) with
  | nil => rw [hc] at hch; simp at hch
  | cons x xs =>
    rw [hc] at hch
    dsimp only at hch
    injection hch with hmin
    have hfold_mem : ∀ (l : List Nat) (init : Nat),
        l.foldl min init ∈ init :: l ∧ ∀ z ∈ init :: l, l.foldl min init ≤ z := by
      intro l
      induction l with
      | nil =>
        intro init; refine ⟨List.mem_cons_self .., fun z hz => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; exact Nat.le_refl _
      | cons a as ih =>
        intro init
        dsimp only [List.foldl_cons]
        obtain ⟨hm, hle⟩ := ih (min init a)
        refine ⟨?_, ?_⟩
        · rcases List.mem_cons.mp hm with heq | hmas
          · rw [heq]
            rcases Nat.le_total init a with h | h
            · rw [Nat.min_eq_left h]; exact List.mem_cons_self ..
            · rw [Nat.min_eq_right h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmas)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Nat.le_trans (hle _ (List.mem_cons_self ..)) (Nat.min_le_left _ _)
          · rcases List.mem_cons.mp hz' with rfl | hz''
            · exact Nat.le_trans (hle _ (List.mem_cons_self ..)) (Nat.min_le_right _ _)
            · exact hle z (List.mem_cons_of_mem _ hz'')
    obtain ⟨hmem_min, hle_min⟩ := hfold_mem xs x
    have hc' : cands = x :: xs := hc
    have hi_cands : iNext ∈ cands := by rw [hc', ← hmin]; exact hmem_min
    obtain ⟨ℓ, hℓ, hb, heq, hgt, hle, hn3⟩ := (hmem_cands iNext).mp hi_cands
    refine ⟨hgt, hle, hn3, ⟨ℓ, hℓ, hb, heq.imp Eq.symm Eq.symm⟩, ?_⟩
    intro ℓ' hℓ' hb' p hp hpgt hple hpn3
    have hpc : p ∈ cands := (hmem_cands p).mpr ⟨ℓ', hℓ', hb', by simpa using hp, hpgt, hple, hpn3⟩
    rw [hc'] at hpc
    rw [← hmin]
    exact hle_min p hpc

/-- Child unfinished clause `C_t, ¬p_{i_{k+1}, t}` in `Figure 6` (`Claim 4.4–4.5`). -/
def nextUClause (G : StoneDAG) (uc : UClause) (iNext t : Nat) : UClause :=
  let Dt := uc ++ [(iNext, t)]
  let S := supportSetFast G Dt 0
  let Ct := ((List.range uc.length).filter (fun ℓ => S.contains ℓ)).map (fun ℓ => uc[ℓ]!)
  Ct ++ [(iNext, t)]

private theorem directSupportIdxs_snoc_lt_bound {G : StoneDAG} {uc : UClause}
    (hs : UClause.IsSorted uc) (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n)
    {iNext t bound : Nat} (hi_gt : uc.maxDom < iNext)
    (hb : bound ≤ uc.length) (hnot : ∀ x, x < bound → uc[x]!.2 ≠ t)
    {x y : Nat} (hx : x < bound) (hy : y ∈ directSupportIdxs G uc x) :
    y ∈ directSupportIdxs G (uc ++ [(iNext, t)]) x := by
  let Dt : UClause := uc ++ [(iNext, t)]
  have hDt_len : Dt.length = uc.length + 1 := by simp [Dt]
  have hDt_lt : ∀ k, k < uc.length → Dt[k]! = uc[k]! := fun k hk => by
    dsimp only [Dt]; rw [getElem!_pos _ k (by rw [List.length_append]; omega),
      getElem!_pos uc k hk, List.getElem_append_left hk]
  have hDt_last : Dt[uc.length]! = (iNext, t) := by
    dsimp only [Dt]; rw [getElem!_pos _ uc.length (by rw [List.length_append]; simp),
      List.getElem_append_right (Nat.le_refl _)]; simp
  have hDt_sorted : UClause.IsSorted Dt := by
    intro a b hab hbl
    by_cases hbu : b < uc.length
    · rw [hDt_lt a (by omega), hDt_lt b hbu]; exact hs a b hab hbu
    · have hbeq : b = uc.length := by rw [hDt_len] at hbl; omega
      subst hbeq; rw [hDt_lt a (by omega), hDt_last]
      exact Nat.lt_of_le_of_lt (UClause.le_maxDom hs (by omega : a < uc.length)) hi_gt
  have hxu : x < uc.length := Nat.lt_of_lt_of_le hx hb
  have hy_lt : y < uc.length := (directSupportIdxs_gt hs hdom hy).2
  dsimp only [directSupportIdxs] at hy ⊢
  rw [dite_eq_left hxu] at hy
  rw [dite_eq_left (by rw [hDt_len]; omega : x < Dt.length)]
  cases hmb : maxBypasserIdx uc x with
  | some mb =>
    rw [hmb] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    obtain ⟨hxm, hml, hstone, hall⟩ := mem_maxBypasserIdx hmb
    have hsame : Dt[y]!.2 = Dt[x]!.2 := by rw [hDt_lt y hml, hDt_lt x hxu]; exact hstone
    obtain ⟨m', hmD, _⟩ := maxBypasser_of_same_stone (by rw [hDt_len]; omega) hxm
      (by rw [hDt_len]; omega) hsame
    have hm'l := (mem_maxBypasserIdx hmD).2.1
    have hm'eq : m' = y := by
      by_cases heq : y = m'
      · exact heq.symm
      · have hm'u : m' < uc.length := by
          by_cases hu : m' < uc.length
          · exact hu
          · have hmeq : m' = uc.length := by rw [hDt_len] at hm'l; omega
            have hs' := (mem_maxBypasserIdx hmD).2.2.1
            rw [hmeq, hDt_last, hDt_lt x hxu] at hs'
            exact False.elim (hnot x hx hs'.symm)
        have hs' := (mem_maxBypasserIdx hmD).2.2.1
        rw [hDt_lt m' hm'u, hDt_lt x hxu] at hs'
        by_cases hlt' : y < m'
        · exact False.elim (hall m' hlt' hm'u hs')
        · have hm'all := (mem_maxBypasserIdx hmD).2.2.2 y (by omega) (by rw [hDt_len]; omega)
          rw [hDt_lt y hml, hDt_lt x hxu] at hm'all
          exact False.elim (hm'all hstone)
    rw [hm'eq] at hmD; rw [hmD]; exact List.mem_cons_self ..
  | none =>
    rw [hmb] at hy
    have hmbD : maxBypasserIdx Dt x = none := by
      rw [maxBypasserIdx_none_iff (by rw [hDt_len]; omega)]
      intro ℓ' hgt hlt'
      by_cases hu : ℓ' < uc.length
      · rw [hDt_lt ℓ' hu, hDt_lt x hxu]; exact (maxBypasserIdx_none_iff hxu).mp hmb ℓ' hgt hu
      · have heq' : ℓ' = uc.length := by rw [hDt_len] at hlt'; omega
        subst heq'; rw [hDt_last, hDt_lt x hxu]; exact (hnot x hx).symm
    rw [hmbD, hDt_lt x hxu]
    dsimp only at hy ⊢
    have hfy : ∀ v, findVertexIdx uc v = some y → findVertexIdx Dt v = some y := fun v hf => by
      have hav := (findVertexIdx_spec hf).2
      rw [← hav, ← hDt_lt y hy_lt]
      exact findVertexIdx_eq_some_of_sorted hDt_sorted (by rw [hDt_len]; omega)
    rcases List.mem_append.mp hy with h1 | h2
    · apply List.mem_append_left
      cases hf1 : findVertexIdx uc (G.pred1 uc[x]!.1) with
      | none => rw [hf1] at h1; simp at h1
      | some a =>
        rw [hf1] at h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        subst h1; rw [hfy _ hf1]; exact List.mem_cons_self ..
    · apply List.mem_append_right
      cases hf2 : findVertexIdx uc (G.pred2 uc[x]!.1) with
      | none => rw [hf2] at h2; simp at h2
      | some b =>
        rw [hf2] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        subst h2; rw [hfy _ hf2]; exact List.mem_cons_self ..

/-- Sortedness and domain bounds preserved on appending `(iNext, t)`. -/
theorem UClause.snoc_sorted_dom {uc : UClause} {G : StoneDAG}
    (hs : UClause.IsSorted uc) (h0 : uc ≠ [] → uc[0]!.1 = 1) (hmax : uc.maxDom ≤ G.n)
    {iNext t : Nat} (hi_gt : uc.maxDom < iNext) (hi_le : iNext ≤ G.n) :
    UClause.IsSorted (uc ++ [(iNext, t)]) ∧
    (∀ p ∈ uc ++ [(iNext, t)], 1 ≤ p.1 ∧ p.1 ≤ G.n) ∧
    (∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n) := by
  have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
    have hne : uc ≠ [] := by intro h; subst h; simp at hk
    rw [← hkeq, ← getElem!_pos uc k hk]
    by_cases hk0 : k = 0
    · subst hk0; rw [h0 hne]; exact ⟨Nat.le_refl 1, by omega⟩
    · have := hs 0 k (by omega) hk
      have := UClause.le_maxDom hs hk
      rw [h0 hne] at *; omega
  have hDt_lt : ∀ k, k < uc.length → (uc ++ [(iNext, t)])[k]! = uc[k]! := fun k hk => by
    rw [getElem!_pos _ k (by rw [List.length_append]; omega), getElem!_pos uc k hk,
      List.getElem_append_left hk]
  have hDt_last : (uc ++ [(iNext, t)])[uc.length]! = (iNext, t) := by
    rw [getElem!_pos _ uc.length (by rw [List.length_append]; simp),
      List.getElem_append_right (Nat.le_refl _)]; simp
  have hDt_sorted : UClause.IsSorted (uc ++ [(iNext, t)]) := by
    intro a b hab hb
    by_cases hbu : b < uc.length
    · rw [hDt_lt a (by omega), hDt_lt b hbu]; exact hs a b hab hbu
    · have hbeq : b = uc.length := by rw [List.length_append] at hb; simp at hb; omega
      subst hbeq; rw [hDt_lt a (by omega), hDt_last]
      exact Nat.lt_of_le_of_lt (UClause.le_maxDom hs (by omega : a < uc.length)) hi_gt
  have hDt_dom : ∀ p ∈ uc ++ [(iNext, t)], 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    rcases List.mem_append.mp hp with hqu | hql
    · exact huc_dom p hqu
    · simp at hql; subst hql
      by_cases hne : uc = []
      · subst hne; simp [UClause.maxDom] at hi_gt; exact ⟨by omega, hi_le⟩
      · have hpos : 0 < uc.length := by cases uc <;> simp_all
        have := UClause.le_maxDom hs hpos
        have := hs 0
        have := h0 hne
        have : 1 ≤ uc.maxDom := by
          by_cases h1 : uc.length = 1
          · rw [UClause.maxDom_eq_last hne, h1, Nat.sub_self, h0 hne]; exact Nat.le_refl 1
          · have := hs 0 (uc.length - 1) (by omega) (by omega)
            rw [UClause.maxDom_eq_last hne]; omega
        exact ⟨by omega, hi_le⟩
  exact ⟨hDt_sorted, hDt_dom, huc_dom⟩

/-- **`Claim 4.4`:** the newly appended literal lies in the support set `S_0`. -/
theorem claim44_support_new {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat} {iNext t : Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms)
    (hiNext : if uc = [] then iNext = 1 ∧ 1 ≤ G.n else uc.maxDom < iNext ∧ iNext ≤ G.n ∧
      ∃ ℓ, ℓ < uc.length ∧ isBypassed uc ℓ = false ∧
        (G.pred1 uc[ℓ]!.1 = iNext ∨ G.pred2 uc[ℓ]!.1 = iNext)) :
    uc.length ∈ supportSetFast G (uc ++ [(iNext, t)]) 0 := by
  let Dt := uc ++ [(iNext, t)]
  by_cases hne : uc = []
  · subst hne; exact supportSetFast_self (by simp)
  · have hwf' := hwf
    dsimp only [WellFormedUnfinished] at hwf'
    rw [ite_false_of hne] at hwf'
    obtain ⟨hs, h0, hmax, _, _, _, _, hsupp⟩ := hwf'
    rw [ite_false_of hne] at hiNext
    obtain ⟨hi_gt, hi_le, ℓ_src, hℓ_src, hnb_src, hpred_src⟩ := hiNext
    obtain ⟨hDt_sorted, hDt_dom, huc_dom⟩ :=
      UClause.snoc_sorted_dom hs (fun _ => h0) hmax hi_gt hi_le
    have hDt_len : Dt.length = uc.length + 1 := by simp [Dt]
    have hDt_lt : ∀ k, k < uc.length → Dt[k]! = uc[k]! := fun k hk => by
      dsimp only [Dt]; rw [getElem!_pos _ k (by rw [List.length_append]; omega),
        getElem!_pos uc k hk, List.getElem_append_left hk]
    have hDt_last : Dt[uc.length]! = (iNext, t) := by
      dsimp only [Dt]; rw [getElem!_pos _ uc.length (by rw [List.length_append]; simp),
        List.getElem_append_right (Nat.le_refl _)]; simp
    let sameIdx := (List.range uc.length).filter (fun x => uc[x]!.2 == t)
    by_cases hsame : sameIdx = []
    · have hno_t : ∀ x, x < uc.length → uc[x]!.2 ≠ t := fun x hx heq => by
        have hm : x ∈ sameIdx := List.mem_filter.mpr ⟨List.mem_range.mpr hx, by simpa using heq⟩
        rw [hsame] at hm; simp at hm
      have hinS : ∀ z ∈ supportSetFast G uc 0, z ∈ supportSetFast G Dt 0 := by
        apply supportSetFast_ind hs huc_dom (fun z => z ∈ supportSetFast G Dt 0)
          (supportSetFast_self (by omega))
        intro x y hxu hxDt hy
        have hxl : x < uc.length := (supportSetFast_lt hs huc_dom (by omega) hxu).2
        exact supportSetFast_closed hDt_sorted hDt_dom hxDt
          (directSupportIdxs_snoc_lt_bound hs huc_dom hi_gt (Nat.le_refl _) hno_t hxl hy)
      have hsrc_S : ℓ_src ∈ supportSetFast G Dt 0 := hinS ℓ_src (hsupp ℓ_src hℓ_src)
      have hdir_last : uc.length ∈ directSupportIdxs G Dt ℓ_src := by
        dsimp only [directSupportIdxs]
        rw [dite_eq_left (by omega : ℓ_src < Dt.length)]
        have hmb_uc : maxBypasserIdx uc ℓ_src = none := by
          dsimp only [isBypassed] at hnb_src; cases hm : maxBypasserIdx uc ℓ_src <;> simp_all
        have hmb_Dt : maxBypasserIdx Dt ℓ_src = none := by
          rw [maxBypasserIdx_none_iff (by omega : ℓ_src < Dt.length)]
          intro ℓ' hgt hlt'
          by_cases hu : ℓ' < uc.length
          · rw [hDt_lt ℓ' hu, hDt_lt ℓ_src hℓ_src]; exact (maxBypasserIdx_none_iff hℓ_src).mp hmb_uc ℓ' hgt hu
          · have heq' : ℓ' = uc.length := by omega
            subst heq'; rw [hDt_last, hDt_lt ℓ_src hℓ_src]; exact (hno_t ℓ_src hℓ_src).symm
        rw [hmb_Dt, hDt_lt ℓ_src hℓ_src]
        have hf_last : findVertexIdx Dt iNext = some uc.length := by
          have : Dt[uc.length]!.1 = iNext := by rw [hDt_last]
          rw [← this]; exact findVertexIdx_eq_some_of_sorted hDt_sorted (by rw [hDt_len]; omega)
        rcases hpred_src with h1 | h2
        · apply List.mem_append_left; rw [h1, hf_last]; exact List.mem_cons_self ..
        · apply List.mem_append_right; rw [h2, hf_last]; exact List.mem_cons_self ..
      exact supportSetFast_closed hDt_sorted hDt_dom hsrc_S hdir_last
    · let x₀ := sameIdx.head (by intro h; exact hsame h)
      have hx₀_mem : x₀ ∈ sameIdx := List.head_mem _
      have hx₀_hf := List.mem_filter.mp hx₀_mem
      have hx₀_lt : x₀ < uc.length := List.mem_range.mp hx₀_hf.1
      have hx₀_stone : uc[x₀]!.2 = t := by simpa using hx₀_hf.2
      have hsorted_same : sameIdx.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
      have hx₀_least : ∀ x, x < x₀ → uc[x]!.2 ≠ t := fun x hxx0 heq => by
        have hxm : x ∈ sameIdx := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using heq⟩
        cases hsm : sameIdx with
        | nil => rw [hsm] at hx₀_mem; simp at hx₀_mem
        | cons a as =>
          have hax : x₀ = a := by dsimp only [x₀]; simp [hsm]
          rw [hsm] at hsorted_same hxm
          rcases List.mem_cons.mp hxm with rfl | hxas
          · omega
          · have := (List.pairwise_cons.mp hsorted_same).1 x hxas; omega
      have hsub_le : ∀ z ∈ supportSetFast G uc 0, z ≤ x₀ → z ∈ supportSetFast G Dt 0 := by
        apply supportSetFast_ind hs huc_dom (fun z => z ≤ x₀ → z ∈ supportSetFast G Dt 0)
          (fun _ => supportSetFast_self (by omega))
        intro x y _ hxP hyDir hy_le
        have hxy := (directSupportIdxs_gt hs huc_dom hyDir).1
        exact supportSetFast_closed hDt_sorted hDt_dom (hxP (by omega))
          (directSupportIdxs_snoc_lt_bound hs huc_dom hi_gt (Nat.le_of_lt hx₀_lt) hx₀_least
            (by omega) hyDir)
      have hx₀_in_S := hsub_le x₀ (hsupp x₀ hx₀_lt) (Nat.le_refl _)
      have hmb_x₀ : maxBypasserIdx Dt x₀ = some uc.length := by
        have hstD : Dt[uc.length]!.2 = Dt[x₀]!.2 := by rw [hDt_last, hDt_lt x₀ hx₀_lt, hx₀_stone]
        obtain ⟨m, hm, _⟩ := maxBypasser_of_same_stone (by omega : x₀ < Dt.length) hx₀_lt
          (by omega : uc.length < Dt.length) hstD
        have hm_lt := (mem_maxBypasserIdx hm).2.1
        have hmeq : m = uc.length := by omega
        subst hmeq; exact hm
      have hdir_x₀ : uc.length ∈ directSupportIdxs G Dt x₀ := by
        dsimp only [directSupportIdxs]; rw [dite_eq_left (by omega : x₀ < Dt.length), hmb_x₀]
        exact List.mem_cons_self ..
      exact supportSetFast_closed hDt_sorted hDt_dom hx₀_in_S hdir_x₀

/-- Index-vertex separation `ℓ + 1 ≤ uc[ℓ]!.1` in sorted `UClause`. -/
theorem UClause.idx_lt_vertex {uc : UClause} (hs : uc.IsSorted)
    (h0 : uc ≠ [] → 1 ≤ uc[0]!.1) {ℓ : Nat} (hℓ : ℓ < uc.length) :
    ℓ + 1 ≤ uc[ℓ]!.1 := by
  have hne : uc ≠ [] := by intro h; subst h; simp at hℓ
  induction ℓ with
  | zero => exact h0 hne
  | succ k ih =>
    have hk := ih (by omega)
    have hlt := hs k (k + 1) (by omega) hℓ
    omega

/-- Length of a sorted `UClause` is bounded by `maxDom`. -/
theorem UClause.length_le_maxDom {uc : UClause} (hs : uc.IsSorted)
    (h0 : uc ≠ [] → 1 ≤ uc[0]!.1) : uc.length ≤ uc.maxDom := by
  by_cases hne : uc = []
  · subst hne; simp [UClause.maxDom]
  · have hlen : 0 < uc.length := by cases uc <;> simp_all
    have h1 := UClause.idx_lt_vertex hs h0 (by omega : uc.length - 1 < uc.length)
    rw [UClause.maxDom_eq_last hne]
    omega

/-- Membership characterization for `UClause.dom`. -/
theorem UClause.mem_dom_iff {uc : UClause} {v : Nat} :
    v ∈ uc.dom ↔ ∃ ℓ, ℓ < uc.length ∧ uc[ℓ]!.1 = v := by
  dsimp only [UClause.dom]
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨ℓ, hℓ, by rw [getElem!_pos uc ℓ hℓ]⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact ⟨uc[ℓ]!, by rw [getElem!_pos uc ℓ hℓ]; exact List.getElem_mem hℓ, rfl⟩

/-- Monotonicity of `IsVertex3` under pointwise non-decreasing learning maps. -/
theorem IsVertex3.mono {L L' : Nat → Nat → Nat} {m : Nat} {G : StoneDAG} {v : Nat}
    (hle : ∀ i j, L i j ≤ L' i j) (h : IsVertex3 L m G v) : IsVertex3 L' m G v := by
  rcases h with hsrc | h3
  · exact Or.inl hsrc
  · exact Or.inr (fun j hj1 hjm => Nat.le_trans (h3 j hj1 hjm) (hle v j))

/-- Monotonicity of `WellFormedUnfinished` under non-decreasing learning maps. -/
theorem WellFormedUnfinished.mono {G : StoneDAG} {m : Nat} {L L' : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat} (hle : ∀ i j, L i j ≤ L' i j)
    (hwf : WellFormedUnfinished G m L uc poolDoms) :
    WellFormedUnfinished G m L' uc poolDoms := by
  dsimp only [WellFormedUnfinished] at hwf ⊢
  by_cases hne : uc = []
  · rw [ite_true_of hne] at hwf ⊢; exact hwf
  · rw [ite_false_of hne] at hwf ⊢
    obtain ⟨hs, h0, hmax, hst, hpd, hdom, hpred, hsupp⟩ := hwf
    refine ⟨hs, h0, hmax, hst, hpd, hdom, ?_, hsupp⟩
    intro ℓ hℓ hnb p hp
    rcases hpred ℓ hℓ hnb p hp with hpdom | ⟨h3, hnpd⟩ | ⟨hgt, hleG, hn3⟩
    · exact Or.inl hpdom
    · exact Or.inr (Or.inl ⟨h3.mono hle, hnpd⟩)
    · by_cases h3' : IsVertex3 L' m G p
      · have hnpd : p ∉ poolDoms := fun hmem => by
          have := (hpd p hmem).2
          omega
        exact Or.inr (Or.inl ⟨h3', hnpd⟩)
      · exact Or.inr (Or.inr ⟨hgt, hleG, h3'⟩)

/-- **`WellFormedUnfinished` step:** `nextUClause` preserves invariant `(4.2)`. -/
theorem nextUClause_wellFormed {G : StoneDAG} {m : Nat} {L L' : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat} {iNext t : Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms)
    (hle : ∀ i j, L i j ≤ L' i j)
    (hch : chooseNextVertex G m L uc = some iNext)
    (ht1 : 1 ≤ t) (htm : t ≤ m) :
    WellFormedUnfinished G m L' (nextUClause G uc iNext t) (iNext :: poolDoms) := by
  by_cases hne : uc = []
  · subst hne
    dsimp only [WellFormedUnfinished] at hwf
    rw [ite_true_of rfl] at hwf
    subst hwf
    dsimp only [chooseNextVertex] at hch
    rw [ite_true_of rfl] at hch
    have hgn : 1 ≤ G.n := by
      by_cases h : 1 ≤ G.n
      · exact h
      · rw [ite_false_of h] at hch; contradiction
    rw [ite_true_of hgn] at hch
    injection hch with hi1
    subst hi1
    simp only [nextUClause, WellFormedUnfinished, List.length_nil, List.range_zero,
      List.filter_nil, List.map_nil, List.nil_append]
    have hne' : ([(1, t)] : UClause) ≠ [] := List.cons_ne_nil _ _
    rw [ite_false_of hne']
    refine ⟨by intro a b ha hb; simp at hb; omega, rfl, by simp [UClause.maxDom, hgn],
      fun p hp => by simp at hp; subst hp; exact ⟨ht1, htm⟩,
      fun u hu => by { simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu; simp [UClause.maxDom] },
      fun u hu => by { simp [UClause.dom] at hu; subst hu; exact List.mem_cons_self .. },
      ?_, ?_⟩
    · intro ℓ hℓ _ p hp
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hℓ
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      simp only [List.getElem!_cons_zero] at hp
      have hsp := G.pred_spec 1 (Nat.le_refl 1) hgn
      have hlt_p : 1 < p := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hsp.1
        · exact hsp.2.2.1
      have hle_p : p ≤ G.N := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hsp.2.1
        · exact hsp.2.2.2.1
      have hnpd : p ∉ ([1] : List Nat) := by simp; omega
      by_cases h3 : IsVertex3 L' m G p
      · exact Or.inr (Or.inl ⟨h3, hnpd⟩)
      · have hp_le_n : p ≤ G.n := by
          by_cases hle : p ≤ G.n
          · exact hle
          · exact False.elim (h3 (Or.inl (by omega)))
        exact Or.inr (Or.inr ⟨by simp [UClause.maxDom]; exact hlt_p, hp_le_n, h3⟩)
    · intro ℓ hℓ
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hℓ
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      exact supportSetFast_self (by simp)
  · have hwf' := hwf
    dsimp only [WellFormedUnfinished] at hwf'
    rw [ite_false_of hne] at hwf'
    obtain ⟨hs, h0, hmax, hst, hpd, hdom, hpred, hsupp⟩ := hwf'
    obtain ⟨hi_gt, hi_le, hi_n3, hi_ex, hi_min⟩ := chooseNextVertex_spec hne hch
    let Dt := uc ++ [(iNext, t)]
    let S := supportSetFast G Dt 0
    let idxs := (List.range uc.length).filter (fun ℓ => S.contains ℓ)
    let Ct := idxs.map (fun ℓ => uc[ℓ]!)
    change WellFormedUnfinished G m L' (Ct ++ [(iNext, t)]) (iNext :: poolDoms)
    have hne' : Ct ++ [(iNext, t)] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    dsimp only [WellFormedUnfinished]
    rw [ite_false_of hne']
    have hidxs_pw : idxs.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have hidxs_lt : ∀ a ∈ idxs, a < uc.length := fun a ha =>
      List.mem_range.mp (List.mem_filter.mp ha).1
    have hidxs_S : ∀ a ∈ idxs, a ∈ S := fun a ha =>
      contains_true_iff_mem.mp (List.mem_filter.mp ha).2
    have hmem_idxs_of_S : ∀ a, a < uc.length → a ∈ S → a ∈ idxs := fun a ha hS =>
      List.mem_filter.mpr ⟨List.mem_range.mpr ha, contains_true_iff_mem.mpr hS⟩
    have huc_pos : 0 < uc.length := by
      cases uc with | nil => exact absurd rfl hne | cons _ _ => simp
    have h0_mem : 0 ∈ idxs :=
      hmem_idxs_of_S 0 huc_pos (supportSetFast_self (by simp [Dt]))
    have hDt_len : Dt.length = uc.length + 1 := by simp [Dt]
    have hDt_lt : ∀ ℓ, ℓ < uc.length → Dt[ℓ]! = uc[ℓ]! := fun ℓ hℓ => by
      dsimp only [Dt]
      rw [getElem!_pos _ ℓ (by rw [List.length_append]; omega), getElem!_pos uc ℓ hℓ,
        List.getElem_append_left hℓ]
    have hDt_last : Dt[uc.length]! = (iNext, t) := by
      dsimp only [Dt]
      rw [getElem!_pos _ uc.length (by rw [List.length_append]; simp),
        List.getElem_append_right (Nat.le_refl _)]
      simp
    have hDt_sorted : UClause.IsSorted Dt := by
      intro a b hab hb
      by_cases hbu : b < uc.length
      · rw [hDt_lt a (by omega), hDt_lt b hbu]; exact hs a b hab hbu
      · have hbeq : b = uc.length := by omega
        subst hbeq
        rw [hDt_lt a (by omega), hDt_last]
        have := UClause.le_maxDom hs (by omega : a < uc.length)
        omega
    have hDt_dom : ∀ p ∈ Dt, 1 ≤ p.1 ∧ p.1 ≤ G.n := by
      intro p hp
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
      rw [← hkeq, ← getElem!_pos Dt k hk]
      by_cases hk0 : k = 0
      · subst hk0; rw [hDt_lt 0 huc_pos, h0]; exact ⟨Nat.le_refl 1, by omega⟩
      · have hlt := hDt_sorted 0 k (by omega) hk
        rw [hDt_lt 0 huc_pos, h0] at hlt
        by_cases hku : k < uc.length
        · rw [hDt_lt k hku] at hlt ⊢; have := UClause.le_maxDom hs hku; omega
        · have hkeq' : k = uc.length := by omega
          subst hkeq'; rw [hDt_last]; exact ⟨by omega, hi_le⟩
    have hCt_len : Ct.length = idxs.length := List.length_map _
    have hCt_get : ∀ ℓ, ℓ < Ct.length → Ct[ℓ]! = uc[idxs[ℓ]!]! := fun ℓ hℓ => by
      dsimp only [Ct]
      rw [getElem!_pos _ ℓ hℓ, List.getElem_map, getElem!_pos idxs ℓ (by omega)]
    have hC_len : (Ct ++ [(iNext, t)]).length = Ct.length + 1 := by simp
    have hC_get_lt : ∀ ℓ, ℓ < Ct.length → (Ct ++ [(iNext, t)])[ℓ]! = uc[idxs[ℓ]!]! := fun ℓ hℓ => by
      rw [getElem!_pos _ ℓ (by rw [List.length_append]; omega), List.getElem_append_left hℓ,
        ← getElem!_pos Ct ℓ hℓ, hCt_get ℓ hℓ]
    have hC_get_last : (Ct ++ [(iNext, t)])[Ct.length]! = (iNext, t) := by
      rw [getElem!_pos _ Ct.length (by rw [List.length_append]; simp),
        List.getElem_append_right (Nat.le_refl _)]
      simp
    have hidxs_lt_gt : ∀ a b, a < b → b < idxs.length → idxs[a]! < idxs[b]! := fun a b hab hb => by
      have hpw := List.pairwise_iff_getElem.mp hidxs_pw a b (by omega) hb hab
      rwa [getElem!_pos idxs a (by omega), getElem!_pos idxs b hb]
    have hs' : UClause.IsSorted (Ct ++ [(iNext, t)]) := by
      intro a b hab hb
      by_cases hb_lt : b < Ct.length
      · rw [hC_get_lt a (by omega), hC_get_lt b hb_lt]
        exact hs idxs[a]! idxs[b]! (hidxs_lt_gt a b hab (by omega))
          (hidxs_lt idxs[b]! (by rw [getElem!_pos idxs b (by omega)]; exact List.getElem_mem (by omega)))
      · have hbeq : b = Ct.length := by omega
        subst hbeq
        rw [hC_get_lt a (by omega), hC_get_last]
        have ha_lt := hidxs_lt idxs[a]! (by
          rw [getElem!_pos idxs a (by omega)]; exact List.getElem_mem (by omega))
        have := UClause.le_maxDom hs ha_lt
        omega
    have h0' : (Ct ++ [(iNext, t)])[0]!.1 = 1 := by
      have hCt_pos : 0 < Ct.length := by
        rw [hCt_len]; cases hi : idxs with | nil => rw [hi] at h0_mem; simp at h0_mem | cons _ _ => simp
      rw [hC_get_lt 0 hCt_pos]
      have hidx0 : idxs[0]! = 0 := by
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp h0_mem
        by_cases hj0 : j = 0
        · subst hj0; rw [getElem!_pos idxs 0 hj_lt]; exact hj_eq
        · have := hidxs_lt_gt 0 j (by omega) hj_lt
          rw [getElem!_pos idxs j hj_lt, hj_eq] at this
          omega
      rw [hidx0, h0]
    have hmax_eq : UClause.maxDom (Ct ++ [(iNext, t)]) = iNext := by
      rw [UClause.maxDom_eq_last hne', hC_len, Nat.add_sub_cancel, hC_get_last]
    have hst' : ∀ p ∈ Ct ++ [(iNext, t)], 1 ≤ p.2 ∧ p.2 ≤ m := by
      intro p hp
      rcases List.mem_append.mp hp with hpC | hpL
      · rw [List.mem_map] at hpC
        obtain ⟨k, hk, rfl⟩ := hpC
        have hklt := hidxs_lt k hk
        exact hst _ (by rw [getElem!_pos uc k hklt]; exact List.getElem_mem hklt)
      · simp at hpL; subst hpL; exact ⟨ht1, htm⟩
    have hpd' : ∀ u ∈ iNext :: poolDoms, 1 ≤ u ∧ u ≤ UClause.maxDom (Ct ++ [(iNext, t)]) := by
      rw [hmax_eq]
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨by omega, Nat.le_refl _⟩
      · have := hpd u hu; omega
    have hdom' : ∀ u ∈ UClause.dom (Ct ++ [(iNext, t)]), u ∈ iNext :: poolDoms := by
      intro u hu
      obtain ⟨ℓ, hℓ, hℓu⟩ := UClause.mem_dom_iff.mp hu
      by_cases hℓ_lt : ℓ < Ct.length
      · rw [hC_get_lt ℓ hℓ_lt] at hℓu
        have hidx_lt := hidxs_lt idxs[ℓ]! (by
          rw [getElem!_pos idxs ℓ (by omega)]; exact List.getElem_mem (by omega))
        have hu_dom : u ∈ uc.dom := UClause.mem_dom_iff.mpr ⟨idxs[ℓ]!, hidx_lt, hℓu⟩
        exact List.mem_cons_of_mem _ (hdom u hu_dom)
      · have hℓeq : ℓ = Ct.length := by omega
        subst hℓeq; rw [hC_get_last] at hℓu; rw [← hℓu]; exact List.mem_cons_self ..
    let C' : UClause := Ct ++ [(iNext, t)]
    have hC'_len : C'.length = Ct.length + 1 := hC_len
    have hidxs_get_lt : ∀ k, k < idxs.length → idxs[k]! < uc.length := fun k hk =>
      hidxs_lt idxs[k]! (by rw [getElem!_pos idxs k hk]; exact List.getElem_mem hk)
    have hidxs_get_S : ∀ k, k < idxs.length → idxs[k]! ∈ S := fun k hk =>
      hidxs_S idxs[k]! (by rw [getElem!_pos idxs k hk]; exact List.getElem_mem hk)
    let φ (k : Nat) : Nat := if k < Ct.length then idxs[k]! else uc.length
    have hφ_mono : ∀ k₁ k₂, k₁ < k₂ → k₂ < C'.length → φ k₁ < φ k₂ := by
      intro k₁ k₂ h12 h2
      dsimp only [φ]
      rw [ite_true_of (by omega : k₁ < Ct.length)]
      by_cases h2c : k₂ < Ct.length
      · rw [ite_true_of h2c]; exact hidxs_lt_gt k₁ k₂ h12 (by omega)
      · rw [ite_false_of h2c]
        exact hidxs_get_lt k₁ (by omega)
    have hφ_inj : ∀ k₁ k₂, k₁ < C'.length → k₂ < C'.length → φ k₁ = φ k₂ → k₁ = k₂ := by
      intro k₁ k₂ h1 h2 heq
      rcases Nat.lt_trichotomy k₁ k₂ with h | h | h
      · have := hφ_mono k₁ k₂ h h2; omega
      · exact h
      · have := hφ_mono k₂ k₁ h h1; omega
    have hφ_S : ∀ k, k < C'.length → φ k ∈ S := by
      intro k hk
      dsimp only [φ]
      by_cases hkc : k < Ct.length
      · rw [ite_true_of hkc]; exact hidxs_get_S k (by omega)
      · rw [ite_false_of hkc]
        exact claim44_support_new hwf (by
          rw [ite_false_of hne]
          exact ⟨hi_gt, hi_le, hi_ex⟩)
    have hφ_elem : ∀ k, k < C'.length → C'[k]! = Dt[φ k]! := by
      intro k hk
      dsimp only [φ]
      by_cases hkc : k < Ct.length
      · rw [ite_true_of hkc, hC_get_lt k hkc, hDt_lt _ (hidxs_get_lt k (by omega))]
      · have hkeq : k = Ct.length := by omega
        subst hkeq
        rw [ite_false_of (Nat.lt_irrefl _), hC_get_last, hDt_last]
    have hS_inv : ∀ z ∈ S, ∃ k, k < C'.length ∧ φ k = z := by
      intro z hz
      have hlt := (supportSetFast_lt hDt_sorted hDt_dom (by simp [Dt]) hz).2
      rw [hDt_len] at hlt
      by_cases hzu : z < uc.length
      · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (hmem_idxs_of_S z hzu hz)
        refine ⟨k, by omega, ?_⟩
        dsimp only [φ]; rw [ite_true_of (by omega), getElem!_pos idxs k hk]; exact hkeq
      · refine ⟨Ct.length, by omega, ?_⟩
        dsimp only [φ]; rw [ite_false_of (Nat.lt_irrefl _)]; omega
    refine ⟨hs', h0', by omega, hst', hpd', hdom', ?_, ?_⟩
    · intro ℓ hℓ hnb p hp
      by_cases hℓ_lt : ℓ < Ct.length
      · let orig := idxs[ℓ]!
        have horig_lt : orig < uc.length := hidxs_get_lt ℓ (by omega)
        have hC_eq : C'[ℓ]! = uc[orig]! := hC_get_lt ℓ hℓ_lt
        rw [hC_eq] at hp
        have hnot_t : t ≠ uc[orig]!.2 := by
          intro heqt
          have hst_same : C'[Ct.length]!.2 = C'[ℓ]!.2 := by rw [hC_get_last, hC_eq, heqt]
          obtain ⟨mb, hmb, _⟩ := maxBypasser_of_same_stone hℓ hℓ_lt (by omega : Ct.length < C'.length)
            hst_same
          simp [isBypassed, hmb] at hnb
        have hmbDt_none : maxBypasserIdx Dt orig = none := by
          cases hmb : maxBypasserIdx Dt orig with
          | none => rfl
          | some mb =>
            obtain ⟨hm1, hm2, hm3, _⟩ := mem_maxBypasserIdx hmb
            have hmb_lt : mb < uc.length := by
              by_cases hmu : mb < uc.length
              · exact hmu
              · have hmeq : mb = uc.length := by omega
                subst hmeq; rw [hDt_last, hDt_lt orig horig_lt] at hm3
                exact absurd hm3 hnot_t
            have hmb_S : mb ∈ S := by
              have hdir : mb ∈ directSupportIdxs G Dt orig := by
                dsimp only [directSupportIdxs]; rw [dite_eq_left (by omega : orig < Dt.length), hmb]
                exact List.mem_cons_self ..
              exact supportSetFast_closed hDt_sorted hDt_dom (hidxs_get_S ℓ (by omega)) hdir
            obtain ⟨ℓ', hℓ'_lt, hℓ'_eq⟩ := List.mem_iff_getElem.mp (hmem_idxs_of_S mb hmb_lt hmb_S)
            have hℓ_lt_ℓ' : ℓ < ℓ' := by
              rcases Nat.lt_trichotomy ℓ ℓ' with h | rfl | h
              · exact h
              · dsimp only [orig] at hm1
                rw [getElem!_pos idxs ℓ (by omega), hℓ'_eq] at hm1
                exact absurd hm1 (Nat.lt_irrefl _)
              · have hgt := hidxs_lt_gt ℓ' ℓ h (by omega); rw [getElem!_pos idxs ℓ' hℓ'_lt] at hgt; omega
            have hsame : C'[ℓ']!.2 = C'[ℓ]!.2 := by
              rw [hC_get_lt ℓ' (by omega), hC_get_lt ℓ hℓ_lt, getElem!_pos idxs ℓ' hℓ'_lt, hℓ'_eq]
              rw [hDt_lt mb hmb_lt, hDt_lt orig horig_lt] at hm3
              exact hm3
            obtain ⟨mbC, hmbC, _⟩ := maxBypasser_of_same_stone hℓ hℓ_lt_ℓ' (by omega : ℓ' < C'.length) hsame
            simp [isBypassed, hmbC] at hnb
        have hnb_orig : isBypassed uc orig = false := by
          dsimp only [isBypassed]
          cases hmb : maxBypasserIdx uc orig with
          | none => rfl
          | some mb =>
            obtain ⟨hm1, hm2, hm3, _⟩ := mem_maxBypasserIdx hmb
            have hst_Dt : Dt[mb]!.2 = Dt[orig]!.2 := by rw [hDt_lt mb hm2, hDt_lt orig horig_lt]; exact hm3
            obtain ⟨mb', hmb', _⟩ := maxBypasser_of_same_stone (by omega : orig < Dt.length) hm1
              (by omega : mb < Dt.length) hst_Dt
            rw [hmbDt_none] at hmb'; contradiction
        rcases hpred orig horig_lt hnb_orig p hp with hpdom | ⟨h3, hnpd⟩ | ⟨hgt, hleG, hn3⟩
        · obtain ⟨a, ha, hau⟩ := UClause.mem_dom_iff.mp hpdom
          have hfa : findVertexIdx Dt p = some a := by
            rw [← hau, ← hDt_lt a ha]
            exact findVertexIdx_eq_some_of_sorted hDt_sorted (by omega)
          have had : a ∈ directSupportIdxs G Dt orig := by
            dsimp only [directSupportIdxs]
            rw [dite_eq_left (by omega : orig < Dt.length), hmbDt_none, hDt_lt orig horig_lt]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | h
            · apply List.mem_append_left; rw [← h, hfa]; exact List.mem_cons_self ..
            · apply List.mem_append_right; rw [← h, hfa]; exact List.mem_cons_self ..
          have haS : a ∈ S := supportSetFast_closed hDt_sorted hDt_dom (hidxs_get_S ℓ (by omega)) had
          obtain ⟨ℓa, hℓa_lt, hℓa_eq⟩ := List.mem_iff_getElem.mp (hmem_idxs_of_S a ha haS)
          apply Or.inl
          exact UClause.mem_dom_iff.mpr ⟨ℓa, by omega, by
            rw [hC_get_lt ℓa (by omega), getElem!_pos idxs ℓa hℓa_lt, hℓa_eq, hau]⟩
        · have hne_pi : p ≠ iNext := fun heq => hi_n3 (heq ▸ h3)
          exact Or.inr (Or.inl ⟨h3.mono hle, fun hm => by
            rcases List.mem_cons.mp hm with heq | hm'
            · exact hne_pi heq
            · exact hnpd hm'⟩)
        · have him := hi_min orig horig_lt hnb_orig p hp hgt hleG hn3
          by_cases hpeq : p = iNext
          · apply Or.inl
            exact UClause.mem_dom_iff.mpr ⟨Ct.length, by omega, by rw [hC_get_last, hpeq]⟩
          · have hpgt' : UClause.maxDom C' < p := by rw [hmax_eq]; omega
            by_cases h3' : IsVertex3 L' m G p
            · exact Or.inr (Or.inl ⟨h3', fun hm => by have := (hpd' p hm).2; omega⟩)
            · exact Or.inr (Or.inr ⟨hpgt', hleG, h3'⟩)
      · have hℓeq : ℓ = Ct.length := by omega
        subst hℓeq; rw [hC_get_last] at hp
        have hsp := G.pred_spec iNext (by omega) hi_le
        have hlt_p : UClause.maxDom C' < p := by
          rw [hmax_eq]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hsp.1
          · exact hsp.2.2.1
        have hle_p : p ≤ G.N := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hsp.2.1
          · exact hsp.2.2.2.1
        have hnpd : p ∉ iNext :: poolDoms := fun hm => by
          have h1 := (hpd' p hm).2
          have h2 := hlt_p
          dsimp only [C'] at h2
          rw [hmax_eq] at h1 h2
          omega
        by_cases h3' : IsVertex3 L' m G p
        · exact Or.inr (Or.inl ⟨h3', hnpd⟩)
        · have hp_le_n : p ≤ G.n := by
            by_cases hle : p ≤ G.n
            · exact hle
            · exact False.elim (h3' (Or.inl (by omega)))
          exact Or.inr (Or.inr ⟨hlt_p, hp_le_n, h3'⟩)
    · have hS_C : ∀ z ∈ S, ∃ k, k < C'.length ∧ φ k = z ∧ k ∈ supportSetFast G C' 0 := by
        apply supportSetFast_ind hDt_sorted hDt_dom
          (fun z => ∃ k, k < C'.length ∧ φ k = z ∧ k ∈ supportSetFast G C' 0)
        · refine ⟨0, by omega, ?_, supportSetFast_self (by omega)⟩
          have hCt_pos : 0 < Ct.length := by
            rw [hCt_len]; cases hi : idxs with | nil => rw [hi] at h0_mem; simp at h0_mem | cons _ _ => simp
          have hidx0 : idxs[0]! = 0 := by
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp h0_mem
            by_cases hj0 : j = 0
            · subst hj0; rw [getElem!_pos idxs 0 hj_lt]; exact hj_eq
            · have := hidxs_lt_gt 0 j (by omega) hj_lt
              rw [getElem!_pos idxs j hj_lt, hj_eq] at this; omega
          dsimp only [φ]; rw [ite_true_of hCt_pos, hidx0]
        · intro x y hxS ⟨k, hk_lt, hkx, hkC⟩ hy_dir
          have hyS : y ∈ S := supportSetFast_closed hDt_sorted hDt_dom hxS hy_dir
          obtain ⟨ky, hky_lt, hky⟩ := hS_inv y hyS
          have hxy := (directSupportIdxs_gt hDt_sorted hDt_dom hy_dir).1
          have hk_lt_ky : k < ky := by
            rcases Nat.lt_trichotomy k ky with h | rfl | h
            · exact h
            · rw [hkx] at hky; omega
            · have := hφ_mono ky k h hk_lt; omega
          have hφ_lt_fn : ∀ j, j < C'.length → φ j < Dt.length := by
            intro j hj
            dsimp only [φ]
            by_cases hjc : j < Ct.length
            · rw [ite_true_of hjc]
              exact Nat.lt_trans (hidxs_get_lt j (by omega)) (by omega)
            · rw [ite_false_of hjc]; omega
          have hC_dom : ∀ p ∈ C', 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
            rw [← getElem!_pos C' j hj, hφ_elem j hj]
            exact hDt_dom _ (by
              have hφl := hφ_lt_fn j hj
              rw [getElem!_pos Dt (φ j) hφl]; exact List.getElem_mem hφl)
          have hky_dir : ky ∈ directSupportIdxs G C' k := by
            dsimp only [directSupportIdxs] at hy_dir ⊢
            rw [dite_eq_left (hkx ▸ hφ_lt_fn k hk_lt)] at hy_dir
            rw [dite_eq_left hk_lt]
            cases hmb : maxBypasserIdx Dt x with
            | some mb =>
              rw [hmb] at hy_dir
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_dir
              subst hy_dir
              obtain ⟨_, _, hm3, hm4⟩ := mem_maxBypasserIdx hmb
              have hsame : C'[ky]!.2 = C'[k]!.2 := by
                rw [hφ_elem ky hky_lt, hφ_elem k hk_lt, hkx, hky]; exact hm3
              obtain ⟨mbC, hmbC, hle_mbC⟩ := maxBypasser_of_same_stone hk_lt hk_lt_ky hky_lt hsame
              have hm_lt_mbC := (mem_maxBypasserIdx hmbC).2.1
              have hm_eq_mbC : mbC = ky := by
                by_cases heq : ky = mbC
                · exact heq.symm
                · have hφ_gt := hφ_mono ky mbC (by omega) hm_lt_mbC
                  have hφ_lt := hφ_lt_fn mbC hm_lt_mbC
                  have hst_mbC := (mem_maxBypasserIdx hmbC).2.2.1
                  rw [hφ_elem mbC hm_lt_mbC, hφ_elem k hk_lt, hkx] at hst_mbC
                  exact False.elim (hm4 (φ mbC) (by rw [← hky]; exact hφ_gt) hφ_lt hst_mbC)
              rw [hm_eq_mbC] at hmbC
              rw [hmbC]
              exact List.mem_cons_self ..
            | none =>
              rw [hmb] at hy_dir
              have hmbC_none : maxBypasserIdx C' k = none := by
                rw [maxBypasserIdx_none_iff hk_lt]
                intro j hkj hj heq
                have hφ_gt := hφ_mono k j hkj hj
                have hφ_lt := hφ_lt_fn j hj
                rw [hφ_elem j hj, hφ_elem k hk_lt, hkx] at heq
                exact (maxBypasserIdx_none_iff (by omega : x < Dt.length)).mp hmb (φ j) (by omega) hφ_lt heq
              rw [hmbC_none]
              have hfx : ∀ v, findVertexIdx Dt v = some y → findVertexIdx C' v = some ky := by
                intro v hf
                have hvy := (findVertexIdx_spec hf).2
                rw [← hky, ← hφ_elem ky hky_lt] at hvy
                rw [← hvy]
                exact findVertexIdx_eq_some_of_sorted hs' hky_lt
              dsimp only at hy_dir ⊢
              rw [hφ_elem k hk_lt, hkx]
              rcases List.mem_append.mp hy_dir with h1 | h2
              · apply List.mem_append_left
                cases hf1 : findVertexIdx Dt (G.pred1 Dt[x]!.1) with
                | none => rw [hf1] at h1; simp at h1
                | some a =>
                  rw [hf1] at h1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                  subst h1; rw [hfx _ hf1]; exact List.mem_cons_self ..
              · apply List.mem_append_right
                cases hf2 : findVertexIdx Dt (G.pred2 Dt[x]!.1) with
                | none => rw [hf2] at h2; simp at h2
                | some b =>
                  rw [hf2] at h2
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  subst h2; rw [hfx _ hf2]; exact List.mem_cons_self ..
          exact ⟨ky, hky_lt, hky, supportSetFast_closed hs' hC_dom hkC hky_dir⟩
      intro ℓ hℓ
      obtain ⟨k, hk_lt, hk_eq, hkC⟩ := hS_C (φ ℓ) (hφ_S ℓ hℓ)
      have heq := hφ_inj k ℓ hk_lt hℓ hk_eq
      subst heq
      exact hkC

private theorem pigeonhole_not_mem : ∀ (l s : List Nat), l.Nodup → s.length < l.length →
    ∃ x ∈ l, x ∉ s
  | [], _, _, h => by simp at h
  | a :: as, s, hn, hlen => by
    have hnodup_as := (List.nodup_cons.mp hn).2
    by_cases ha : a ∈ s
    · let s' := s.erase a
      have hs'_len : s'.length = s.length - 1 := List.length_erase_of_mem ha
      have hs_pos : 0 < s.length := by cases s with | nil => simp at ha | cons _ _ => simp
      have hlen' : s'.length < as.length := by simp at hlen; omega
      obtain ⟨x, hxas, hxs'⟩ := pigeonhole_not_mem as s' hnodup_as hlen'
      refine ⟨x, List.mem_cons_of_mem _ hxas, fun hxs => ?_⟩
      have hxne : x ≠ a := fun heq => (List.nodup_cons.mp hn).1 (heq ▸ hxas)
      exact hxs' (List.mem_erase_of_ne hxne |>.mpr hxs)
    · exact ⟨a, List.mem_cons_self .., ha⟩

/-- Prefix clause `C_t` (`Claim 4.4`) kept by `nextUClause`: the indices of `uc` in `S_0(uc, (iNext, t))`. -/
def nextCt (G : StoneDAG) (uc : UClause) (iNext t : Nat) : UClause :=
  ((List.range uc.length).filter (fun ℓ => (supportSetFast G (uc ++ [(iNext, t)]) 0).contains ℓ)).map
    (fun ℓ => uc[ℓ]!)

/-- **`Claim 4.5` (`m ≥ G.N` witness):** when `G.N ≤ m` and `uc` is well-formed (`uc.maxDom < iNext ≤ G.n`),
there exists a stone `t ∈ range1 m` such that `nextCt G uc iNext t` preserves every literal of `uc`. -/
theorem claim45_no_omitted {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat} (hwf : WellFormedUnfinished G m L uc poolDoms)
    (hNm : G.N ≤ m) {iNext : Nat} (hi_gt : uc.maxDom < iNext) (hi_le : iNext ≤ G.n) :
    ∃ t ∈ range1 m, ∀ p ∈ uc, p ∈ nextCt G uc iNext t := by
  by_cases hne : uc = []
  · subst hne
    have hm1 : 1 ≤ m := Nat.le_trans G.N_pos hNm
    exact ⟨1, mem_range1.mpr ⟨Nat.le_refl 1, hm1⟩, fun _ hp => nomatch hp⟩
  · have hwf' := hwf
    dsimp only [WellFormedUnfinished] at hwf'
    rw [ite_false_of hne] at hwf'
    obtain ⟨hs, h0, hmax, _, _, _, _, hsupp⟩ := hwf'
    have huc_pos : 0 < uc.length := by
      cases uc with | nil => exact absurd rfl hne | cons _ _ => simp
    have hlen_lt : (uc.map (·.2)).length < (range1 m).length := by
      rw [List.length_map, length_range1]
      have hlen := UClause.length_le_maxDom hs (fun _ => by omega)
      have hn := G.n_lt_N
      omega
    have hnodup_r : (range1 m).Nodup :=
      nodup_map_of_inj (fun a b hab => by omega) List.nodup_range
    obtain ⟨t, ht_r, ht_not⟩ := pigeonhole_not_mem (range1 m) (uc.map (·.2)) hnodup_r hlen_lt
    refine ⟨t, ht_r, fun p hp => ?_⟩
    obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨hDt_sorted, hDt_dom, huc_dom⟩ :=
      UClause.snoc_sorted_dom hs (fun _ => h0) hmax hi_gt hi_le
    have ht_ne : ∀ k, k < uc.length → uc[k]!.2 ≠ t := fun k hk heq =>
      ht_not (List.mem_map.mpr ⟨uc[k]!, by rw [getElem!_pos uc k hk]; exact List.getElem_mem hk, heq⟩)
    have hsub_supp : ∀ x ∈ supportSetFast G uc 0, x ∈ supportSetFast G (uc ++ [(iNext, t)]) 0 := by
      apply supportSetFast_ind hs huc_dom (fun z => z ∈ supportSetFast G (uc ++ [(iNext, t)]) 0)
      · exact supportSetFast_self (by rw [List.length_append]; simp)
      · intro x y hxS hxDt hy_dir
        have hx_lt := (supportSetFast_lt hs huc_dom huc_pos hxS).2
        exact supportSetFast_closed hDt_sorted hDt_dom hxDt
          (directSupportIdxs_snoc_lt_bound hs huc_dom hi_gt (Nat.le_refl _) ht_ne hx_lt hy_dir)
    rw [← getElem!_pos uc ℓ₀ hℓ₀]
    dsimp only [nextCt]
    rw [List.mem_map]
    refine ⟨ℓ₀, List.mem_filter.mpr ⟨List.mem_range.mpr hℓ₀,
      contains_true_iff_mem.mpr (hsub_supp ℓ₀ (hsupp ℓ₀ hℓ₀))⟩, rfl⟩

/-- Every pair kept in `nextCt` belonged to the parent `UClause`. -/
theorem nextCt_subset {G : StoneDAG} {uc : UClause} {iNext t : Nat} {p : Nat × Nat}
    (hp : p ∈ nextCt G uc iNext t) : p ∈ uc := by
  dsimp only [nextCt] at hp
  rw [List.mem_map] at hp
  obtain ⟨ℓ, hℓ, rfl⟩ := hp
  have hlt := List.mem_range.mp (List.mem_filter.mp hℓ).1
  rw [getElem!_pos uc ℓ hlt]
  exact List.getElem_mem hlt

/-- **`Figure 6` union equivalence:** `⋃_{t=1}^m C_t` equals `uc.toClause` (`Claim 4.5`). -/
theorem fig6_union_eqv {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat} (hwf : WellFormedUnfinished G m L uc poolDoms)
    (hNm : G.N ≤ m) {iNext : Nat} (hi_gt : uc.maxDom < iNext) (hi_le : iNext ≤ G.n) :
    Clause.Eqv ((range1 m).flatMap (fun s => (nextCt G uc iNext s).toClause)) uc.toClause := by
  intro l
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨s, _, hl⟩
    dsimp only [UClause.toClause] at hl ⊢
    rw [List.mem_map] at hl ⊢
    obtain ⟨p, hp, rfl⟩ := hl
    exact ⟨p, nextCt_subset hp, rfl⟩
  · intro hl
    obtain ⟨t, ht_r, ht_all⟩ := claim45_no_omitted hwf hNm hi_gt hi_le
    refine ⟨t, ht_r, ?_⟩
    dsimp only [UClause.toClause] at hl ⊢
    rw [List.mem_map] at hl ⊢
    obtain ⟨p, hp, rfl⟩ := hl
    exact ⟨p, ht_all p hp, rfl⟩

/-- Set `B` (`Lemma 4.6`): non-bypassed indices `ℓ < uc.length` having a predecessor outside `uc.dom`. -/
def inB (G : StoneDAG) (uc : UClause) (ℓ : Nat) : Bool :=
  decide (ℓ < uc.length) && !isBypassed uc ℓ &&
  ((findVertexIdx uc (G.pred1 uc[ℓ]!.1)).isNone ||
    (findVertexIdx uc (G.pred2 uc[ℓ]!.1)).isNone)

/-- Subset `B_2 ⊆ B`: non-bypassed indices with **both** predecessors outside `uc.dom`. -/
def inB2 (G : StoneDAG) (uc : UClause) (ℓ : Nat) : Bool :=
  inB G uc ℓ &&
  (findVertexIdx uc (G.pred1 uc[ℓ]!.1)).isNone &&
  (findVertexIdx uc (G.pred2 uc[ℓ]!.1)).isNone

/-- Subset `B_1 = B \ B_2`: non-bypassed indices with **exactly one** predecessor outside `uc.dom`. -/
def inB1 (G : StoneDAG) (uc : UClause) (ℓ : Nat) : Bool :=
  inB G uc ℓ && !inB2 G uc ℓ

/-- Extended set `B^+` (`Lemma 4.6`): members of `B` plus indices bypassed by a max-bypasser in `B`. -/
def inBPlus (G : StoneDAG) (uc : UClause) (ℓ : Nat) : Bool :=
  inB G uc ℓ ||
  match maxBypasserIdx uc ℓ with
  | some mb => inB G uc mb
  | none => false

/-- Direct support indices for `S_{ℓ₀}^B(C)` (`Definition 4.7`) from index `x`. -/
def directSupportBIdxs (G : StoneDAG) (uc : UClause) (ℓ₀ x : Nat) : List Nat :=
  if _hx : x < uc.length then
    if x ≠ ℓ₀ && inB G uc x then []
    else
      match maxBypasserIdx uc x with
      | some mb => if inB G uc mb then [] else [mb]
      | none =>
        let l1 := match findVertexIdx uc (G.pred1 uc[x]!.1) with | some a => [a] | none => []
        let l2 := match findVertexIdx uc (G.pred2 uc[x]!.1) with | some b => [b] | none => []
        l1 ++ l2
  else []

/-- Subgraph `S_{ℓ₀}^B(C)` (`Definition 4.7`) computed in ascending index order. -/
def subGraphBFast (G : StoneDAG) (uc : UClause) (ℓ₀ : Nat) : List Nat :=
  closureFast uc.length (directSupportBIdxs G uc ℓ₀) ℓ₀

/-- Clause `C_ℓ` (`Definition 4.8`) for `ℓ < uc.length`. -/
def cClause (G : StoneDAG) (uc : UClause) (ℓ : Nat) : Clause :=
  let sb := subGraphBFast G uc ℓ
  let idxs := (List.range uc.length).filter (fun x =>
    sb.contains x && !(isBypassed uc ℓ && (x == ℓ)))
  idxs.map (fun x => npLit uc[x]!.1 uc[x]!.2)

/-- Clause `E_ℓ` (`Definition 4.10`) for `ℓ < uc.length`. -/
def eClause (G : StoneDAG) (uc : UClause) (ℓ : Nat) : Clause :=
  let sb := subGraphBFast G uc ℓ
  let idxs := (List.range uc.length).filter (fun x =>
    sb.contains x && inBPlus G uc x && !(inB G uc ℓ && (x == ℓ)))
  idxs.map (fun x => nrLit uc[x]!.2)

/-- Decreasing enumeration `t_1 > t_2 > ... > t_r = 0` of `B ∪ {0}` (`Lemma 4.6`). -/
def tIndices (G : StoneDAG) (uc : UClause) : List Nat :=
  ((List.range uc.length).filter (fun ℓ => inB G uc ℓ || (ℓ == 0))).reverse

/-- Clause `C_q^*` (`Definition 4.9`) parameterized by the remaining tail `suf = [t_{q+1}, ..., t_r]`. -/
def cStarClause (G : StoneDAG) (uc : UClause) (suf : List Nat) : Clause :=
  match uc with
  | [] => []
  | p0 :: _ => [npLit p0.1 p0.2] ++ suf.flatMap (fun t => cClause G uc t)

/-- Clause `F_q` (`Figure 7`): `[nrLit j_{t_1}, ..., nrLit j_{t_{q-1}}]` unless `q = r ∧ 0 ∉ B`,
in which case `F_r = E_0`. -/
def fClause (G : StoneDAG) (uc : UClause) (pref : List Nat) (isLast : Bool) : Clause :=
  if isLast && !inB G uc 0 then eClause G uc 0
  else pref.map (fun t => nrLit uc[t]!.2)

/-- Every index returned by `directSupportBIdxs` lies strictly above `x` and within `uc.length`. -/
theorem directSupportBIdxs_gt {G : StoneDAG} {uc : UClause} (hs : uc.IsSorted)
    (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n) {ℓ₀ x y : Nat}
    (hy : y ∈ directSupportBIdxs G uc ℓ₀ x) : x < y ∧ y < uc.length := by
  dsimp only [directSupportBIdxs] at hy
  split at hy
  · next hx =>
    by_cases hstop : (x ≠ ℓ₀ && inB G uc x) = true
    · rw [ite_true_of hstop] at hy; simp at hy
    · rw [ite_false_of hstop] at hy
      cases hmb : maxBypasserIdx uc x with
      | some mb =>
        rw [hmb] at hy
        dsimp only at hy
        by_cases hmbB : inB G uc mb = true
        · rw [ite_true_of hmbB] at hy; simp at hy
        · rw [ite_false_of hmbB] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy
          have hsp := mem_maxBypasserIdx hmb
          exact ⟨hsp.1, hsp.2.1⟩
      | none =>
        rw [hmb] at hy
        dsimp only at hy
        have hmemx : uc[x]! ∈ uc := by rw [getElem!_pos uc x hx]; exact List.getElem_mem hx
        have hbound := hdom uc[x]! hmemx
        have hpred := G.pred_spec uc[x]!.1 hbound.1 hbound.2
        rcases List.mem_append.mp hy with h1 | h2
        · cases hf1 : findVertexIdx uc (G.pred1 uc[x]!.1) with
          | none => rw [hf1] at h1; simp at h1
          | some a =>
            rw [hf1] at h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            subst h1
            have ha := findVertexIdx_spec hf1
            have : uc[x]!.1 < uc[y]!.1 := by rw [ha.2]; exact hpred.1
            have hlt : x < y := by
              rcases Nat.lt_trichotomy x y with h | rfl | h
              · exact h
              · omega
              · have := hs y x h hx; omega
            exact ⟨hlt, ha.1⟩
        · cases hf2 : findVertexIdx uc (G.pred2 uc[x]!.1) with
          | none => rw [hf2] at h2; simp at h2
          | some b =>
            rw [hf2] at h2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            subst h2
            have hb := findVertexIdx_spec hf2
            have : uc[x]!.1 < uc[y]!.1 := by rw [hb.2]; exact hpred.2.2.1
            have hlt : x < y := by
              rcases Nat.lt_trichotomy x y with h | rfl | h
              · exact h
              · omega
              · have := hs y x h hx; omega
            exact ⟨hlt, hb.1⟩
  · simp at hy

/-- `ℓ₀` belongs to `subGraphBFast G uc ℓ₀` whenever `ℓ₀ < uc.length`. -/
theorem subGraphBFast_self {G : StoneDAG} {uc : UClause} {ℓ₀ : Nat}
    (hℓ : ℓ₀ < uc.length) : ℓ₀ ∈ subGraphBFast G uc ℓ₀ :=
  closureFast_self hℓ

/-- Closure of `subGraphBFast G uc ℓ₀` under `directSupportBIdxs`. -/
theorem subGraphBFast_closed {G : StoneDAG} {uc : UClause}
    (hs : uc.IsSorted) (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n)
    {ℓ₀ x y : Nat} (hx : x ∈ subGraphBFast G uc ℓ₀)
    (hy : y ∈ directSupportBIdxs G uc ℓ₀ x) : y ∈ subGraphBFast G uc ℓ₀ :=
  closureFast_closed (directSupportBIdxs_gt hs hdom) hx hy

/-- Induction principle for `subGraphBFast G uc ℓ₀`. -/
theorem subGraphBFast_ind {G : StoneDAG} {uc : UClause}
    (hs : uc.IsSorted) (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n)
    {ℓ₀ : Nat} (P : Nat → Prop) (hbase : P ℓ₀)
    (hstep : ∀ x y, x ∈ subGraphBFast G uc ℓ₀ → P x → y ∈ directSupportBIdxs G uc ℓ₀ x → P y) :
    ∀ z ∈ subGraphBFast G uc ℓ₀, P z :=
  closureFast_ind (directSupportBIdxs_gt hs hdom) P hbase hstep

/-- Every element of `subGraphBFast G uc ℓ₀` satisfies `ℓ₀ ≤ z < uc.length`. -/
theorem subGraphBFast_lt {G : StoneDAG} {uc : UClause}
    (hs : uc.IsSorted) (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n)
    {ℓ₀ z : Nat} (hℓ : ℓ₀ < uc.length) (hz : z ∈ subGraphBFast G uc ℓ₀) :
    ℓ₀ ≤ z ∧ z < uc.length :=
  closureFast_lt (directSupportBIdxs_gt hs hdom) hℓ hz

/-- Membership characterization of `tIndices G uc`. -/
theorem mem_tIndices_iff {G : StoneDAG} {uc : UClause} {ℓ : Nat} :
    ℓ ∈ tIndices G uc ↔ ℓ < uc.length ∧ (inB G uc ℓ = true ∨ ℓ = 0) := by
  dsimp only [tIndices]
  rw [List.mem_reverse, List.mem_filter, List.mem_range]
  simp [Bool.or_eq_true]

/-- Unpacked properties of `inB G uc ℓ = true`. -/
theorem inB_props {G : StoneDAG} {uc : UClause} {ℓ : Nat} (hb : inB G uc ℓ = true) :
    ℓ < uc.length ∧ isBypassed uc ℓ = false ∧
    (findVertexIdx uc (G.pred1 uc[ℓ]!.1) = none ∨ findVertexIdx uc (G.pred2 uc[ℓ]!.1) = none) := by
  dsimp only [inB] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
    Option.isNone_iff_eq_none] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2⟩

/-- **Lemma 4.11(a):** every `ℓ > 0` lies in some `S_{t_q}^B`, so `C_0^*` equals `uc.toClause`. -/
theorem lemma411_a {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (hne : uc ≠ []) :
    (∀ ℓ, ℓ < uc.length → ℓ ≠ 0 → ∃ t ∈ tIndices G uc, ℓ ∈ subGraphBFast G uc t) ∧
    Clause.Eqv (cStarClause G uc (tIndices G uc)) uc.toClause := by
  have hwf' := hwf
  dsimp only [WellFormedUnfinished] at hwf'
  rw [ite_false_of hne] at hwf'
  obtain ⟨hs, h0, hmax, _, _, _, _, hsupp⟩ := hwf'
  have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
    rw [← hkeq, ← getElem!_pos uc k hk]
    have := UClause.idx_lt_vertex hs (fun _ => by omega) hk
    have := UClause.le_maxDom hs hk
    omega
  have huc_pos : 0 < uc.length := by cases uc with | nil => exact absurd rfl hne | cons _ _ => simp
  have hP : ∀ z ∈ supportSetFast G uc 0,
      z = 0 ∨ ∃ t ∈ tIndices G uc, t ≤ z ∧ z ∈ subGraphBFast G uc t := by
    apply supportSetFast_ind hs huc_dom
      (fun z => z = 0 ∨ ∃ t ∈ tIndices G uc, t ≤ z ∧ z ∈ subGraphBFast G uc t)
    · exact Or.inl rfl
    · intro x y hxS hxP hy_dir
      have hx_lt := (supportSetFast_lt hs huc_dom huc_pos hxS).2
      have ⟨hxy, hy_lt⟩ := directSupportIdxs_gt hs huc_dom hy_dir
      have hfrom : ∀ t, t ∈ tIndices G uc → t ≤ x → x ∈ subGraphBFast G uc t →
          (x = t ∨ inB G uc x = false) →
          ∃ t' ∈ tIndices G uc, t' ≤ y ∧ y ∈ subGraphBFast G uc t' := by
        intro t ht htx hxB hcond
        dsimp only [directSupportIdxs] at hy_dir
        rw [dite_eq_left hx_lt] at hy_dir
        cases hmb : maxBypasserIdx uc x with
        | some mb =>
          rw [hmb] at hy_dir
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_dir
          subst hy_dir
          by_cases hmbB : inB G uc y = true
          · exact ⟨y, mem_tIndices_iff.mpr ⟨hy_lt, Or.inl hmbB⟩, Nat.le_refl _,
              subGraphBFast_self hy_lt⟩
          · have hdirB : y ∈ directSupportBIdxs G uc t x := by
              dsimp only [directSupportBIdxs]
              rw [dite_eq_left hx_lt]
              have hstop : ¬ ((x ≠ t && inB G uc x) = true) := by
                rcases hcond with rfl | hnf
                · simp
                · simp [hnf]
              rw [ite_false_of hstop, hmb]
              dsimp only
              rw [ite_false_of (by cases h : inB G uc y <;> simp_all)]
              exact List.mem_cons_self ..
            exact ⟨t, ht, by omega, subGraphBFast_closed hs huc_dom hxB hdirB⟩
        | none =>
          rw [hmb] at hy_dir
          have hdirB : y ∈ directSupportBIdxs G uc t x := by
            dsimp only [directSupportBIdxs]
            rw [dite_eq_left hx_lt]
            have hstop : ¬ ((x ≠ t && inB G uc x) = true) := by
              rcases hcond with rfl | hnf
              · simp
              · simp [hnf]
            rw [ite_false_of hstop, hmb]
            exact hy_dir
          exact ⟨t, ht, by omega, subGraphBFast_closed hs huc_dom hxB hdirB⟩
      rcases hxP with rfl | ⟨t, ht, htx, hxB⟩
      · exact Or.inr (hfrom 0 (mem_tIndices_iff.mpr ⟨huc_pos, Or.inr rfl⟩) (Nat.zero_le 0)
          (subGraphBFast_self huc_pos) (Or.inl rfl))
      · by_cases hxB_in : inB G uc x = true
        · exact Or.inr (hfrom x (mem_tIndices_iff.mpr ⟨hx_lt, Or.inl hxB_in⟩) (Nat.le_refl x)
            (subGraphBFast_self hx_lt) (Or.inl rfl))
        · exact Or.inr (hfrom t ht htx hxB (Or.inr (by cases h : inB G uc x <;> simp_all)))
  have hcover : ∀ ℓ, ℓ < uc.length → ℓ ≠ 0 → ∃ t ∈ tIndices G uc, ℓ ∈ subGraphBFast G uc t := by
    intro ℓ hℓ hℓ0
    rcases hP ℓ (hsupp ℓ hℓ) with rfl | ⟨t, ht, _, hB⟩
    · exact absurd rfl hℓ0
    · exact ⟨t, ht, hB⟩
  refine ⟨hcover, ?_⟩
  cases huc : uc with
  | nil => exact absurd huc hne
  | cons p0 ps =>
    intro l
    dsimp only [cStarClause, cClause, UClause.toClause]
    rw [← huc]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_map]
    constructor
    · rintro (rfl | ⟨t, _, x, hx, rfl⟩)
      · exact ⟨p0, by rw [huc]; exact List.mem_cons_self .., rfl⟩
      · have hxl := List.mem_range.mp (List.mem_filter.mp hx).1
        exact ⟨uc[x]!, by rw [getElem!_pos uc x hxl]; exact List.getElem_mem hxl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨ℓ, hℓ, hℓeq⟩ := List.mem_iff_getElem.mp hp
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        left
        have hp0 : p = p0 := by rw [← hℓeq]; simp [huc]
        subst hp0; rfl
      · right
        obtain ⟨t, ht, hℓB⟩ := hcover ℓ hℓ hℓ0
        refine ⟨t, ht, ℓ, List.mem_filter.mpr ⟨List.mem_range.mpr hℓ, ?_⟩, ?_⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true', contains_true_iff_mem]
          refine ⟨hℓB, ?_⟩
          by_cases hbp : isBypassed uc t = true
          · have ht0 : t = 0 := by
              rcases (mem_tIndices_iff.mp ht).2 with hb | hz
              · rw [(inB_props hb).2.1] at hbp; contradiction
              · exact hz
            subst ht0
            simp [hbp, hℓ0]
          · simp [hbp]
        · rw [getElem!_pos uc ℓ hℓ, hℓeq]

/-- **Lemma 4.11(b):** if `0` is bypassed by a max-bypasser `mb`, then `mb = 1`. -/
theorem lemma411_b {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (h1 : 1 < uc.length)
    {mb : Nat} (hmb : maxBypasserIdx uc 0 = some mb) : mb = 1 := by
  have hwf' := hwf
  have hne : uc ≠ [] := by intro h; subst h; simp at h1
  dsimp only [WellFormedUnfinished] at hwf'
  rw [ite_false_of hne] at hwf'
  obtain ⟨hs, h0, hmax, _, _, _, _, hsupp⟩ := hwf'
  have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
    rw [← hkeq, ← getElem!_pos uc k hk]
    have := UClause.idx_lt_vertex hs (fun _ => by omega) hk
    have := UClause.le_maxDom hs hk
    omega
  have hP : ∀ z ∈ supportSetFast G uc 0, z = 0 ∨ mb ≤ z := by
    apply supportSetFast_ind hs huc_dom (fun z => z = 0 ∨ mb ≤ z) (Or.inl rfl)
    intro x y _ hxP hy_dir
    rcases hxP with rfl | hle
    · dsimp only [directSupportIdxs] at hy_dir
      rw [dite_eq_left (by omega : 0 < uc.length), hmb] at hy_dir
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_dir
      subst hy_dir; exact Or.inr (Nat.le_refl _)
    · have := (directSupportIdxs_gt hs huc_dom hy_dir).1
      exact Or.inr (by omega)
  have hm_pos := (mem_maxBypasserIdx hmb).1
  rcases hP 1 (hsupp 1 h1) with h0' | hle'
  · omega
  · omega

/-- **Lemma 4.11(c):** the minimal positive index `tprev ∈ tIndices` contributes `nrLit j_{tprev}`
to `E_0`. -/
theorem lemma411_c {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (hne : uc ≠ [])
    {tprev : Nat} (htp_mem : tprev ∈ tIndices G uc) (htp_pos : 0 < tprev)
    (htp_min : ∀ t ∈ tIndices G uc, 0 < t → tprev ≤ t) :
    nrLit uc[tprev]!.2 ∈ eClause G uc 0 := by
  have hwf' := hwf
  dsimp only [WellFormedUnfinished] at hwf'
  rw [ite_false_of hne] at hwf'
  obtain ⟨hs, h0, hmax, _, _, _, _, hsupp⟩ := hwf'
  have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
    rw [← hkeq, ← getElem!_pos uc k hk]
    have := UClause.idx_lt_vertex hs (fun _ => by omega) hk
    have := UClause.le_maxDom hs hk
    omega
  have htp_lt := (mem_tIndices_iff.mp htp_mem).1
  have htp_B : inB G uc tprev = true := by
    rcases (mem_tIndices_iff.mp htp_mem).2 with h | h
    · exact h
    · omega
  have hP : ∀ z ∈ supportSetFast G uc 0,
      (∃ w ∈ tIndices G uc, 0 < w ∧ w < z) ∨ z ∈ subGraphBFast G uc 0 ∨
      (inB G uc z = true ∧ ∃ x ∈ subGraphBFast G uc 0, maxBypasserIdx uc x = some z) := by
    apply supportSetFast_ind hs huc_dom
      (fun z => (∃ w ∈ tIndices G uc, 0 < w ∧ w < z) ∨ z ∈ subGraphBFast G uc 0 ∨
        (inB G uc z = true ∧ ∃ x ∈ subGraphBFast G uc 0, maxBypasserIdx uc x = some z))
    · exact Or.inr (Or.inl (subGraphBFast_self (by omega)))
    · intro x y hxS hxP hy_dir
      have hx_lt := (supportSetFast_lt hs huc_dom (by omega) hxS).2
      have ⟨hxy, hy_lt⟩ := directSupportIdxs_gt hs huc_dom hy_dir
      rcases hxP with ⟨w, hw, hw0, hwx⟩ | hxB | ⟨hxBin, x₀, hx₀B, hmb₀⟩
      · exact Or.inl ⟨w, hw, hw0, by omega⟩
      · by_cases hstop : (x ≠ 0 && inB G uc x) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq] at hstop
          exact Or.inl ⟨x, mem_tIndices_iff.mpr ⟨hx_lt, Or.inl hstop.2⟩, by omega, hxy⟩
        · dsimp only [directSupportIdxs] at hy_dir
          rw [dite_eq_left hx_lt] at hy_dir
          cases hmb : maxBypasserIdx uc x with
          | some mb =>
            rw [hmb] at hy_dir
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_dir
            subst hy_dir
            by_cases hyB : inB G uc y = true
            · exact Or.inr (Or.inr ⟨hyB, x, hxB, hmb⟩)
            · have hdirB : y ∈ directSupportBIdxs G uc 0 x := by
                dsimp only [directSupportBIdxs]
                rw [dite_eq_left hx_lt, ite_false_of hstop, hmb]
                dsimp only
                rw [ite_false_of hyB]
                exact List.mem_cons_self ..
              exact Or.inr (Or.inl (subGraphBFast_closed hs huc_dom hxB hdirB))
          | none =>
            rw [hmb] at hy_dir
            have hdirB : y ∈ directSupportBIdxs G uc 0 x := by
              dsimp only [directSupportBIdxs]
              rw [dite_eq_left hx_lt, ite_false_of hstop, hmb]
              exact hy_dir
            exact Or.inr (Or.inl (subGraphBFast_closed hs huc_dom hxB hdirB))
      · have hx_pos : 0 < x := by
          have := (mem_maxBypasserIdx hmb₀).1; omega
        exact Or.inl ⟨x, mem_tIndices_iff.mpr ⟨hx_lt, Or.inl hxBin⟩, hx_pos, hxy⟩
  have hemit : ∀ x, x < uc.length → x ∈ subGraphBFast G uc 0 → inBPlus G uc x = true →
      uc[x]!.2 = uc[tprev]!.2 → nrLit uc[tprev]!.2 ∈ eClause G uc 0 := by
    intro x hx hxB hxBp hxst
    dsimp only [eClause]
    rw [List.mem_map]
    refine ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr hx, ?_⟩, by rw [hxst]⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', contains_true_iff_mem]
    refine ⟨⟨hxB, hxBp⟩, ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hb0 : inB G uc 0 = true
      · exfalso
        have hst0 := hxst
        obtain ⟨mb, hmb, _⟩ := maxBypasser_of_same_stone hx htp_pos htp_lt hst0.symm
        have hnb0 := (inB_props hb0).2.1
        simp [isBypassed, hmb] at hnb0
      · cases h : inB G uc 0 <;> simp_all
    · simp [hx0]
  rcases hP tprev (hsupp tprev htp_lt) with ⟨w, hw, hw0, hwt⟩ | htpB | ⟨_, x, hxB, hmb⟩
  · have := htp_min w hw hw0; omega
  · exact hemit tprev htp_lt htpB (by simp [inBPlus, htp_B]) rfl
  · have hsp := mem_maxBypasserIdx hmb
    have hlt_x : x < uc.length := by omega
    have hxbp : inBPlus G uc x = true := by
      dsimp only [inBPlus]; rw [hmb]; simp [htp_B]
    exact hemit x hlt_x hxB hxbp hsp.2.2.1.symm

/-- **Lemma 4.11(d):** every literal in `E_t` equals `nrLit uc[q]!.2` for some `q ∈ tIndices`
with `t < q`. -/
theorem lemma411_d {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (hne : uc ≠ [])
    {t : Nat} (ht : t ∈ tIndices G uc) {l : Lit} (hl : l ∈ eClause G uc t) :
    ∃ q ∈ tIndices G uc, t < q ∧ l = nrLit uc[q]!.2 := by
  have hwf' := hwf
  dsimp only [WellFormedUnfinished] at hwf'
  rw [ite_false_of hne] at hwf'
  obtain ⟨hs, h0, hmax, _, _, _, _, _⟩ := hwf'
  have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
    rw [← hkeq, ← getElem!_pos uc k hk]
    have := UClause.idx_lt_vertex hs (fun _ => by omega) hk
    have := UClause.le_maxDom hs hk
    omega
  dsimp only [eClause] at hl
  rw [List.mem_map] at hl
  obtain ⟨x, hx, rfl⟩ := hl
  have hxf := List.mem_filter.mp hx
  have hx_lt := List.mem_range.mp hxf.1
  have hcond := hxf.2
  simp only [Bool.and_eq_true, Bool.not_eq_true', contains_true_iff_mem] at hcond
  obtain ⟨⟨hxB, hxBp⟩, hnotself⟩ := hcond
  have ht_lt := (mem_tIndices_iff.mp ht).1
  have htx_le := (subGraphBFast_lt hs huc_dom ht_lt hxB).1
  by_cases hx_in : inB G uc x = true
  · have hx_ne : x ≠ t := by
      intro heq; subst heq
      simp [hx_in] at hnotself
    exact ⟨x, mem_tIndices_iff.mpr ⟨hx_lt, Or.inl hx_in⟩, by omega, rfl⟩
  · dsimp only [inBPlus] at hxBp
    rw [show inB G uc x = false by cases h : inB G uc x <;> simp_all, Bool.false_or] at hxBp
    cases hmb : maxBypasserIdx uc x with
    | none => rw [hmb] at hxBp; contradiction
    | some mb =>
      rw [hmb] at hxBp
      have hsp := mem_maxBypasserIdx hmb
      exact ⟨mb, mem_tIndices_iff.mpr ⟨hsp.2.1, Or.inl hxBp⟩, by omega, by rw [hsp.2.2.1]⟩

/-- When `uc` is non-extendible, every missing predecessor of a non-bypassed vertex in `uc` is
`3`-learned and outside `poolDoms`. -/
theorem nonExtendible_pred_isVertex3 {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (hne : uc ≠ [])
    (hno : chooseNextVertex G m L uc = none) {ℓ p : Nat}
    (hℓ : ℓ < uc.length) (hnb : isBypassed uc ℓ = false)
    (hp : p ∈ [G.pred1 uc[ℓ]!.1, G.pred2 uc[ℓ]!.1]) (hnone : findVertexIdx uc p = none) :
    IsVertex3 L m G p ∧ p ∉ poolDoms := by
  have hwf' := hwf
  dsimp only [WellFormedUnfinished] at hwf'
  rw [ite_false_of hne] at hwf'
  have hpred := hwf'.2.2.2.2.2.2.1 ℓ hℓ hnb p hp
  rcases hpred with hpdom | hres | ⟨hgt, hle, hn3⟩
  · exact absurd hpdom (findVertexIdx_none_iff.mp hnone)
  · exact hres
  · exfalso
    · have hpc : p ∈ (List.range uc.length).flatMap (fun k =>
          if isBypassed uc k then []
          else [G.pred1 uc[k]!.1, G.pred2 uc[k]!.1].filter fun q =>
            decide (uc.maxDom < q ∧ q ≤ G.n ∧ !isVertex3Bool L m G q)) := by
        refine List.mem_flatMap.mpr ⟨ℓ, List.mem_range.mpr hℓ, ?_⟩
        rw [ite_false_of (by simp [hnb])]
        refine List.mem_filter.mpr ⟨hp, ?_⟩
        have hb3 : isVertex3Bool L m G p = false := by
          cases h : isVertex3Bool L m G p
          · rfl
          · exact absurd (isVertex3Bool_eq_true_iff.mp h) hn3
        simp [hgt, hle, hb3]
      cases hc : (List.range uc.length).flatMap (fun k =>
          if isBypassed uc k then []
          else [G.pred1 uc[k]!.1, G.pred2 uc[k]!.1].filter fun q =>
            decide (uc.maxDom < q ∧ q ≤ G.n ∧ !isVertex3Bool L m G q)) with
      | nil => rw [hc] at hpc; simp at hpc
      | cons a as =>
        dsimp only [chooseNextVertex] at hno
        rw [ite_false_of hne, hc] at hno
        simp at hno

/-- Index `0` is never in `B_2` when `1 < uc.length`. -/
theorem zero_not_inB2 {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (h1 : 1 < uc.length) :
    inB2 G uc 0 = false := by
  by_cases hb2 : inB2 G uc 0 = true
  · exfalso
    have hwf' := hwf
    have hne : uc ≠ [] := by intro h; subst h; simp at h1
    dsimp only [WellFormedUnfinished] at hwf'
    rw [ite_false_of hne] at hwf'
    obtain ⟨hs, h0, hmax, _, _, _, _, hsupp⟩ := hwf'
    have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
      rw [← hkeq, ← getElem!_pos uc k hk]
      have := UClause.idx_lt_vertex hs (fun _ => by omega) hk
      have := UClause.le_maxDom hs hk
      omega
    dsimp only [inB2] at hb2
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb2
    obtain ⟨⟨hb, hf1⟩, hf2⟩ := hb2
    have hnb := (inB_props hb).2.1
    have hmb : maxBypasserIdx uc 0 = none := by
      dsimp only [isBypassed] at hnb; cases hm : maxBypasserIdx uc 0 <;> simp_all
    have hP : ∀ z ∈ supportSetFast G uc 0, z = 0 := by
      apply supportSetFast_ind hs huc_dom (fun z => z = 0) rfl
      intro x y _ hx0 hy
      subst hx0
      dsimp only [directSupportIdxs] at hy
      rw [dite_eq_left (by omega : 0 < uc.length), hmb, hf1, hf2] at hy
      simp at hy
    have := hP 1 (hsupp 1 h1)
    omega
  · cases h : inB2 G uc 0 <;> simp_all

/-- Distinct stone labels for `b > a` when `a` is not bypassed. -/
theorem nonBypassed_stone_ne_gt {uc : UClause} {a b : Nat}
    (hnb : isBypassed uc a = false) (ha : a < uc.length) (hab : a < b) (hb : b < uc.length) :
    uc[b]!.2 ≠ uc[a]!.2 := by
  have hmb : maxBypasserIdx uc a = none := by
    dsimp only [isBypassed] at hnb; cases h : maxBypasserIdx uc a <;> simp_all
  exact (maxBypasserIdx_none_iff ha).mp hmb b hab hb

/-- Distinct stone labels between a non-bypassed vertex outside `B` and any vertex in `B`. -/
theorem nonBypassed_ne_inB {G : StoneDAG} {uc : UClause} {a b : Nat}
    (ha : a < uc.length) (hnba : isBypassed uc a = false) (hnaB : inB G uc a = false)
    (hbB : inB G uc b = true) : uc[a]!.2 ≠ uc[b]!.2 := by
  have ⟨hb_lt, hnbb, _⟩ := inB_props hbB
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · exact (nonBypassed_stone_ne_gt hnba ha h hb_lt).symm
  · rw [hbB] at hnaB; contradiction
  · exact nonBypassed_stone_ne_gt hnbb hb_lt h ha

/-- Clause `C_t` collapses to `[npLit uc[t]!.1 uc[t]!.2]` when `t ∈ B_2`. -/
theorem inB2_cClause_eqv {G : StoneDAG} {uc : UClause} (hs : uc.IsSorted)
    (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n) {t : Nat} (hb2 : inB2 G uc t = true) :
    Clause.Eqv (cClause G uc t) [npLit uc[t]!.1 uc[t]!.2] := by
  dsimp only [inB2] at hb2
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb2
  obtain ⟨⟨hb, hf1⟩, hf2⟩ := hb2
  obtain ⟨ht_lt, hnb, _⟩ := inB_props hb
  have hmb : maxBypasserIdx uc t = none := by
    dsimp only [isBypassed] at hnb; cases h : maxBypasserIdx uc t <;> simp_all
  have hP : ∀ z ∈ subGraphBFast G uc t, z = t := by
    apply subGraphBFast_ind hs hdom (fun z => z = t) rfl
    intro x y _ hxt hy
    subst hxt
    dsimp only [directSupportBIdxs] at hy
    rw [dite_eq_left ht_lt, ite_false_of (by simp), hmb, hf1, hf2] at hy
    simp at hy
  intro l
  dsimp only [cClause]
  simp only [List.mem_map, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, Bool.and_eq_true, Bool.not_eq_true', contains_true_iff_mem]
  constructor
  · rintro ⟨x, ⟨_, hxs, _⟩, rfl⟩
    rw [hP x hxs]
  · intro hl; subst hl
    refine ⟨t, ⟨ht_lt, subGraphBFast_self ht_lt, by simp [hnb]⟩, rfl⟩

end PNP.BussK14
