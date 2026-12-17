/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussK14PoolAndRegWRTLCore

/-!
# `[BHJ08]` DAG-to-`regRTI` Compiler and `S_ℓ^B` Subgraph DAGs (`§4.2–4.3`)

This module implements the inline `0`-BB `[BHJ08] Theorem 3.3` regular DAG-to-`regRTI` compiler
and the `Lemma 4.12` / `Lemma 4.13(a)` subgraph DAG builders for Buss and Kołodziejczyk (LMCS 2014).

## Main Components

1. **Inline `0`-BB `[BHJ08] Theorem 3.3` (`Section 1`):**
   - `DAGNode`, `DAGWellFormed`, `dagHeight`, lazy postorder DFS compiler `dagCompile` /
     `dagToRegRTI`, validity/regularity proofs, and exact `size ≤ 2 * s * h + 1`.
2. **Learning Match Invariant and `Figure 6` Spine (`Section 2`):**
   - `MapMatchesLearned`, bounded upgrade lemmas (`lvlOfNat`, `bumpL`), and `fig6CombineStep`.
3. **`Lemma 4.12` and `Lemma 4.13(a)` Builders (`Section 3`):**
   - `buildB2SideTree` (`B_2`), `repIdx`, and `buildSubGraphDAG` (`O(uc.length)` DAG construction).
-/

namespace PNP.BussK14
/-! ## Section 1: Inline `0`-BB `[BHJ08] Theorem 3.3` (`dagToRegRTI`) -/

/-- Node in a topological resolution DAG (`left, right < index`). -/
inductive DAGNode where
  | axiomLeaf (c : Clause)
  | lemmaLeaf (c : Clause)
  | node (piv : Lit) (c : Clause) (left right : Nat)
  deriving DecidableEq, Repr

/-- Clause labeling a `DAGNode`. -/
def DAGNode.clause : DAGNode → Clause
  | .axiomLeaf c => c
  | .lemmaLeaf c => c
  | .node _ c _ _ => c

/-- Clause labeling index `u` in `D` (or `[]` if out of bounds). -/
def dagClause (D : List DAGNode) (u : Nat) : Clause :=
  if hu : u < D.length then D[u].clause else []

/-- Topological well-formedness: every internal node points strictly backward (`left, right < u`). -/
def DAGWellFormed (D : List DAGNode) : Prop :=
  ∀ u (hu : u < D.length), match D[u] with
    | .axiomLeaf _ => True
    | .lemmaLeaf _ => True
    | .node _ _ l r => l < u ∧ r < u

/-- Combinatorial height of DAG node `u` (`0` on leaves, `1 + max h_l h_r` on internal nodes). -/
def dagHeight (D : List DAGNode) (u : Nat) : Nat :=
  if hu : u < D.length then
    match D[u] with
    | .axiomLeaf _ => 0
    | .lemmaLeaf _ => 0
    | .node _ _ l r =>
      if _hlt : l < u ∧ r < u then
        1 + max (dagHeight D l) (dagHeight D r)
      else 0
  else 0
termination_by u

/-- Lazy postorder DFS compiler converting a regular resolution DAG into a `regRTI` tree
(`[BHJ08] Theorem 3.3`). Nodes already derived as input subderivations (`u ∈ seen`) are reused
immediately as `lemmaLeaf`s. -/
def dagCompile (D : List DAGNode) (u : Nat) (seen : List Nat) : ResTree × List Nat :=
  if hu : u < D.length then
    match D[u] with
    | .axiomLeaf c => (.axiomLeaf c, seen)
    | .lemmaLeaf c => (.lemmaLeaf c, seen)
    | .node piv c l r =>
      if seen.contains u then
        (.lemmaLeaf c, seen)
      else if _hlt : l < u ∧ r < u then
        let (tl, seen₁) := dagCompile D l seen
        let (tr, seen₂) := dagCompile D r seen₁
        let t := ResTree.node piv c tl tr
        if t.isInputDeriv then (t, u :: seen₂) else (t, seen₂)
      else (.lemmaLeaf c, seen)
  else (.lemmaLeaf [], seen)
termination_by u

/-- Top-level `[BHJ08] Theorem 3.3` compiler `dagToRegRTI D u`. -/
def dagToRegRTI (D : List DAGNode) (u : Nat) : ResTree :=
  (dagCompile D u []).1

/-- Root clause of `dagCompile D u seen` matches `dagClause D u` when well-formed. -/
theorem dagCompile_root (D : List DAGNode) (hwf : DAGWellFormed D) (u : Nat) (seen : List Nat) :
    (dagCompile D u seen).1.root = dagClause D u := by
  unfold dagCompile dagClause
  by_cases hu : u < D.length
  · rw [dite_eq_left hu, dite_eq_left hu]
    cases hnode : D[u] with
    | axiomLeaf c => simp [DAGNode.clause, ResTree.root]
    | lemmaLeaf c => simp [DAGNode.clause, ResTree.root]
    | node piv c l r =>
      dsimp only
      have hlt : l < u ∧ r < u := by have := hwf u hu; rw [hnode] at this; exact this
      by_cases hcon : seen.contains u = true
      · rw [ite_true_of hcon]; simp [DAGNode.clause, ResTree.root]
      · rw [ite_false_of hcon, dite_eq_left hlt]
        split <;> simp [DAGNode.clause, ResTree.root]
  · rw [dite_eq_right hu, dite_eq_right hu]; rfl

private theorem dagCompile_seen_mono (D : List DAGNode) (u : Nat) (seen : List Nat) :
    ∀ v ∈ seen, v ∈ (dagCompile D u seen).2 := by
  induction u using nat_strong_ind generalizing seen with
  | h u ih =>
    intro v hv
    unfold dagCompile
    by_cases hu : u < D.length
    · rw [dite_eq_left hu]
      cases hnode : D[u] with
      | axiomLeaf _ => exact hv
      | lemmaLeaf _ => exact hv
      | node piv c l r =>
        dsimp only
        by_cases hcon : seen.contains u = true
        · rw [ite_true_of hcon]; exact hv
        · rw [ite_false_of hcon]
          by_cases hlt : l < u ∧ r < u
          · rw [dite_eq_left hlt]
            have hv1 := ih l hlt.1 seen v hv
            have hv2 := ih r hlt.2 (dagCompile D l seen).2 v hv1
            split
            · exact List.mem_cons_of_mem _ hv2
            · exact hv2
          · rw [dite_eq_right hlt]; exact hv
    · rw [dite_eq_right hu]; exact hv

private theorem dagCompile_seen_length_le (D : List DAGNode) (u : Nat) (seen : List Nat) :
    seen.length ≤ (dagCompile D u seen).2.length := by
  induction u using nat_strong_ind generalizing seen with
  | h u ih =>
    unfold dagCompile
    by_cases hu : u < D.length
    · rw [dite_eq_left hu]
      cases hnode : D[u] with
      | axiomLeaf _ => exact Nat.le_refl _
      | lemmaLeaf _ => exact Nat.le_refl _
      | node piv c l r =>
        dsimp only
        by_cases hcon : seen.contains u = true
        · rw [ite_true_of hcon]; exact Nat.le_refl _
        · rw [ite_false_of hcon]
          by_cases hlt : l < u ∧ r < u
          · rw [dite_eq_left hlt]
            have h1 := ih l hlt.1 seen
            have h2 := ih r hlt.2 (dagCompile D l seen).2
            split
            · exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_succ _)
            · exact Nat.le_trans h1 h2
          · rw [dite_eq_right hlt]; exact Nat.le_refl _
    · rw [dite_eq_right hu]; exact Nat.le_refl _

private theorem dagCompile_seen_bound (D : List DAGNode) (u : Nat) (seen : List Nat) :
    ∀ v ∈ (dagCompile D u seen).2, v ∈ seen ∨ (v ≤ u ∧ v < D.length) := by
  induction u using nat_strong_ind generalizing seen with
  | h u ih =>
    intro v hv
    unfold dagCompile at hv
    by_cases hu : u < D.length
    · rw [dite_eq_left hu] at hv
      cases hnode : D[u] with
      | axiomLeaf _ => rw [hnode] at hv; exact Or.inl hv
      | lemmaLeaf _ => rw [hnode] at hv; exact Or.inl hv
      | node piv c l r =>
        rw [hnode] at hv
        dsimp only at hv
        by_cases hcon : seen.contains u = true
        · rw [ite_true_of hcon] at hv; exact Or.inl hv
        · rw [ite_false_of hcon] at hv
          by_cases hlt : l < u ∧ r < u
          · rw [dite_eq_left hlt] at hv
            have hstep : v ∈ (dagCompile D r (dagCompile D l seen).2).2 ∨ v = u := by
              split at hv
              · rcases List.mem_cons.mp hv with rfl | hv'
                · exact Or.inr rfl
                · exact Or.inl hv'
              · exact Or.inl hv
            rcases hstep with hv2 | rfl
            · rcases ih r hlt.2 (dagCompile D l seen).2 v hv2 with hv1 | ⟨hvr, hvd⟩
              · rcases ih l hlt.1 seen v hv1 with hvs | ⟨hvl, hvd⟩
                · exact Or.inl hvs
                · exact Or.inr ⟨Nat.le_trans hvl (Nat.le_of_lt hlt.1), hvd⟩
              · exact Or.inr ⟨Nat.le_trans hvr (Nat.le_of_lt hlt.2), hvd⟩
            · exact Or.inr ⟨Nat.le_refl v, hu⟩
          · rw [dite_eq_right hlt] at hv; exact Or.inl hv
    · rw [dite_eq_right hu] at hv; exact Or.inl hv

private theorem dagCompile_seen_nodup (D : List DAGNode) (u : Nat) (seen : List Nat)
    (hn : seen.Nodup) (hlt_seen : ∀ v ∈ seen, v < D.length) :
    (dagCompile D u seen).2.Nodup ∧ ∀ v ∈ (dagCompile D u seen).2, v < D.length := by
  induction u using nat_strong_ind generalizing seen with
  | h u ih =>
    unfold dagCompile
    by_cases hu : u < D.length
    · rw [dite_eq_left hu]
      cases hnode : D[u] with
      | axiomLeaf _ => exact ⟨hn, hlt_seen⟩
      | lemmaLeaf _ => exact ⟨hn, hlt_seen⟩
      | node piv c l r =>
        dsimp only
        by_cases hcon : seen.contains u = true
        · rw [ite_true_of hcon]; exact ⟨hn, hlt_seen⟩
        · rw [ite_false_of hcon]
          by_cases hlt : l < u ∧ r < u
          · rw [dite_eq_left hlt]
            have hu_not_seen : u ∉ seen := by
              intro hm; exact hcon (contains_true_iff_mem.mpr hm)
            have ⟨hn1, hlt1⟩ := ih l hlt.1 seen hn hlt_seen
            have ⟨hn2, hlt2⟩ := ih r hlt.2 (dagCompile D l seen).2 hn1 hlt1
            have hu_not_2 : u ∉ (dagCompile D r (dagCompile D l seen).2).2 := by
              intro hm
              rcases dagCompile_seen_bound D r (dagCompile D l seen).2 u hm with hm1 | ⟨hle, _⟩
              · rcases dagCompile_seen_bound D l seen u hm1 with hms | ⟨hle, _⟩
                · exact hu_not_seen hms
                · omega
              · omega
            split
            · refine ⟨List.nodup_cons.mpr ⟨hu_not_2, hn2⟩, ?_⟩
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hu
              · exact hlt2 v hv'
            · exact ⟨hn2, hlt2⟩
          · rw [dite_eq_right hlt]; exact ⟨hn, hlt_seen⟩
    · rw [dite_eq_right hu]; exact ⟨hn, hlt_seen⟩

private theorem dagCompile_nonleaf_grows (D : List DAGNode) (u : Nat) (seen : List Nat)
    (hnl : (dagCompile D u seen).1.isLeaf = false) :
    seen.length < (dagCompile D u seen).2.length := by
  induction u using nat_strong_ind generalizing seen with
  | h u ih =>
    unfold dagCompile at hnl ⊢
    by_cases hu : u < D.length
    · rw [dite_eq_left hu] at hnl ⊢
      cases hnode : D[u] with
      | axiomLeaf _ => rw [hnode] at hnl; simp [ResTree.isLeaf] at hnl
      | lemmaLeaf _ => rw [hnode] at hnl; simp [ResTree.isLeaf] at hnl
      | node piv c l r =>
        rw [hnode] at hnl
        dsimp only at hnl ⊢
        by_cases hcon : seen.contains u = true
        · rw [ite_true_of hcon] at hnl; simp [ResTree.isLeaf] at hnl
        · rw [ite_false_of hcon] at hnl ⊢
          by_cases hlt : l < u ∧ r < u
          · rw [dite_eq_left hlt] at hnl ⊢
            let tl := (dagCompile D l seen).1
            let seen₁ := (dagCompile D l seen).2
            let tr := (dagCompile D r seen₁).1
            let seen₂ := (dagCompile D r seen₁).2
            have h1 := dagCompile_seen_length_le D l seen
            have h2 := dagCompile_seen_length_le D r seen₁
            by_cases hin : (ResTree.node piv c tl tr).isInputDeriv = true
            · rw [ite_true_of hin]
              dsimp only [List.length_cons, seen₁, seen₂] at h1 h2 ⊢
              omega
            · rw [ite_false_of hin]
              have hnotboth : ¬(tl.isLeaf = true ∧ tr.isLeaf = true) := fun ⟨hl, hr⟩ =>
                hin (ResTree.isInputDeriv_of_leaves hl hr)
              cases htl : tl.isLeaf
              · have hl := ih l hlt.1 seen htl
                dsimp only [seen₁, seen₂] at h1 h2 hl ⊢
                omega
              · cases htr : tr.isLeaf
                · have hr := ih r hlt.2 seen₁ htr
                  dsimp only [seen₁, seen₂] at h1 h2 hr ⊢
                  omega
                · exact absurd ⟨htl, htr⟩ hnotboth
          · rw [dite_eq_right hlt] at hnl; simp [ResTree.isLeaf] at hnl
    · rw [dite_eq_right hu] at hnl; simp [ResTree.isLeaf] at hnl

private theorem dagCompile_internalCount_le (D : List DAGNode) (u : Nat) (seen : List Nat) :
    (dagCompile D u seen).1.internalCount ≤
      ((dagCompile D u seen).2.length - seen.length) * dagHeight D u := by
  induction u using nat_strong_ind generalizing seen with
  | h u ih =>
    unfold dagCompile dagHeight
    by_cases hu : u < D.length
    · rw [dite_eq_left hu, dite_eq_left hu]
      cases hnode : D[u] with
      | axiomLeaf _ => simp [ResTree.internalCount]
      | lemmaLeaf _ => simp [ResTree.internalCount]
      | node piv c l r =>
        dsimp only
        by_cases hcon : seen.contains u = true
        · rw [ite_true_of hcon]; simp [ResTree.internalCount]
        · rw [ite_false_of hcon]
          by_cases hlt : l < u ∧ r < u
          · rw [dite_eq_left hlt, dite_eq_left hlt]
            let resL := dagCompile D l seen
            let resR := dagCompile D r resL.2
            let t := ResTree.node piv c resL.1 resR.1
            have h1 := dagCompile_seen_length_le D l seen
            have h2 := dagCompile_seen_length_le D r resL.2
            have hihL := ih l hlt.1 seen
            have hihR := ih r hlt.2 resL.2
            let h' := max (dagHeight D l) (dagHeight D r)
            have hLle : resL.1.internalCount ≤ (resL.2.length - seen.length) * h' :=
              Nat.le_trans hihL (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
            have hRle : resR.1.internalCount ≤ (resR.2.length - resL.2.length) * h' :=
              Nat.le_trans hihR (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
            have hadd_mul :
                (resL.2.length - seen.length) * h' + (resR.2.length - resL.2.length) * h' =
                (resR.2.length - seen.length) * h' := by
              rw [← Nat.add_mul]
              dsimp only [resL, resR] at h1 h2 ⊢
              congr 1
              omega
            have hadd_le : (dagCompile D l seen).1.internalCount +
                (dagCompile D r (dagCompile D l seen).2).1.internalCount ≤
                ((dagCompile D r (dagCompile D l seen).2).2.length - seen.length) *
                  max (dagHeight D l) (dagHeight D r) := by
              dsimp only [resL, resR, h'] at hadd_mul
              rw [← hadd_mul]
              exact Nat.add_le_add hLle hRle
            by_cases hin : t.isInputDeriv = true
            · rw [ite_true_of hin]
              dsimp only [t, resL, resR, h', ResTree.internalCount, List.length_cons]
              have hdiff : (dagCompile D r (dagCompile D l seen).2).2.length + 1 - seen.length =
                  ((dagCompile D r (dagCompile D l seen).2).2.length - seen.length) + 1 := by
                dsimp only [resL, resR] at h1 h2 ⊢
                omega
              rw [hdiff, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
              omega
            · rw [ite_false_of hin]
              dsimp only [t, resL, resR, h', ResTree.internalCount]
              have hnotboth : ¬((dagCompile D l seen).1.isLeaf = true ∧
                  (dagCompile D r (dagCompile D l seen).2).1.isLeaf = true) := fun ⟨hl, hr⟩ =>
                hin (ResTree.isInputDeriv_of_leaves hl hr)
              have hgrow : 1 ≤ (dagCompile D r (dagCompile D l seen).2).2.length - seen.length := by
                dsimp only [resL, resR] at h1 h2
                cases htl : (dagCompile D l seen).1.isLeaf
                · have hl := dagCompile_nonleaf_grows D l seen htl
                  omega
                · cases htr : (dagCompile D r (dagCompile D l seen).2).1.isLeaf
                  · have hr := dagCompile_nonleaf_grows D r (dagCompile D l seen).2 htr
                    omega
                  · exact absurd ⟨htl, htr⟩ hnotboth
              rw [Nat.mul_add, Nat.mul_one]
              omega
          · rw [dite_eq_right hlt]; simp [ResTree.internalCount]
    · rw [dite_eq_right hu, dite_eq_right hu]
      simp [ResTree.internalCount]

/-- **Inline `0`-BB `[BHJ08] Theorem 3.3` size bound:** `dagToRegRTI D u` has size at most
`2 * s * h + 1`, where `s = D.length` and `h = dagHeight D u`. -/
theorem dagToRegRTI_size_le (D : List DAGNode) (u : Nat) :
    (dagToRegRTI D u).size ≤ 2 * D.length * dagHeight D u + 1 := by
  dsimp only [dagToRegRTI]
  rw [ResTree.size_eq_two_mul_internal_add_one]
  have hic := dagCompile_internalCount_le D u []
  have ⟨hn, hlt⟩ := dagCompile_seen_nodup D u [] List.nodup_nil (fun _ h => nomatch h)
  have hlen : (dagCompile D u []).2.length ≤ D.length := nodup_length_le_of_lt hn hlt
  simp only [List.length_nil, Nat.sub_zero] at hic
  have hmul : (dagCompile D u []).1.internalCount ≤ D.length * dagHeight D u :=
    Nat.le_trans hic (Nat.mul_le_mul_right _ hlen)
  have hmul2 : 2 * (dagCompile D u []).1.internalCount ≤ 2 * (D.length * dagHeight D u) :=
    Nat.mul_le_mul_left 2 hmul
  rw [← Nat.mul_assoc] at hmul2
  omega

/-- Local resolution validity of a topological DAG `D` wrt clause set `Γ` and initial lemmas
`learnedInit`. -/
def DAGValid (Γ learnedInit : List Clause) (D : List DAGNode) : Prop :=
  ∀ u (hu : u < D.length), match D[u] with
    | .axiomLeaf c => ∃ g ∈ Γ, Clause.Eqv c g
    | .lemmaLeaf c => (∃ g ∈ Γ, Clause.Eqv c g) ∨ (∃ d ∈ learnedInit, Clause.Eqv c d)
    | .node piv c l r => ValidRule .strict piv (dagClause D l) (dagClause D r) c

private theorem dagCompile_valid_aux (Γ learnedInit : List Clause) (D : List DAGNode)
    (hwf : DAGWellFormed D) (hval : DAGValid Γ learnedInit D)
    (u : Nat) (hu : u < D.length) (seen : List Nat) (learnedIn : List Clause)
    (hinit : ∀ d ∈ learnedInit, ∃ d' ∈ learnedIn, Clause.Eqv d d')
    (hseen : ∀ v ∈ seen, ∃ d' ∈ learnedIn, Clause.Eqv (dagClause D v) d') :
    (dagCompile D u seen).1.ValidDeriv .regRTI Γ learnedIn ∧
    ∀ v ∈ (dagCompile D u seen).2,
      (∃ d' ∈ learnedIn, Clause.Eqv (dagClause D v) d') ∨
      (∃ d' ∈ (dagCompile D u seen).1.learnedClauses .regRTI, Clause.Eqv (dagClause D v) d') := by
  induction u using nat_strong_ind generalizing seen learnedIn with
  | h u ih =>
    unfold dagCompile
    rw [dite_eq_left hu]
    have hvu := hval u hu
    cases hnode : D[u] with
    | axiomLeaf c =>
      rw [hnode] at hvu
      exact ⟨hvu, fun v hv => Or.inl (hseen v hv)⟩
    | lemmaLeaf c =>
      rw [hnode] at hvu
      refine ⟨?_, fun v hv => Or.inl (hseen v hv)⟩
      rcases hvu with ⟨g, hg, hcg⟩ | ⟨d, hd, hcd⟩
      · exact Or.inl ⟨g, hg, hcg⟩
      · obtain ⟨d', hd', hdd'⟩ := hinit d hd
        exact Or.inr ⟨d', hd', Clause.eqv_trans hcd hdd'⟩
    | node piv c l r =>
      dsimp only
      have hlt : l < u ∧ r < u := by have := hwf u hu; rw [hnode] at this; exact this
      rw [hnode] at hvu
      by_cases hcon : seen.contains u = true
      · rw [ite_true_of hcon]
        have hum : u ∈ seen := contains_true_iff_mem.mp hcon
        obtain ⟨d', hd', hdd'⟩ := hseen u hum
        have hc_eq : c = dagClause D u := by simp [dagClause, hu, hnode, DAGNode.clause]
        exact ⟨Or.inr ⟨d', hd', hc_eq ▸ hdd'⟩, fun v hv => Or.inl (hseen v hv)⟩
      · rw [ite_false_of hcon, dite_eq_left hlt]
        have hl_lt : l < D.length := Nat.lt_trans hlt.1 hu
        have hr_lt : r < D.length := Nat.lt_trans hlt.2 hu
        have recL := ih l hlt.1 hl_lt seen learnedIn hinit hseen
        let resL := dagCompile D l seen
        have hinitR : ∀ d ∈ learnedInit,
            ∃ d' ∈ resL.1.postorderLearned .regRTI learnedIn, Clause.Eqv d d' := by
          intro d hd
          obtain ⟨d', hd', hdd'⟩ := hinit d hd
          exact ⟨d', ResTree.mem_postorderLearned_of_mem hd', hdd'⟩
        have hseenR : ∀ v ∈ resL.2,
            ∃ d' ∈ resL.1.postorderLearned .regRTI learnedIn, Clause.Eqv (dagClause D v) d' := by
          intro v hv
          rcases recL.2 v hv with ⟨d', hd', hdd'⟩ | ⟨d', hd', hdd'⟩
          · exact ⟨d', ResTree.mem_postorderLearned_of_mem hd', hdd'⟩
          · exact ⟨d', ResTree.mem_postorderLearned_of_learned hd', hdd'⟩
        have recR := ih r hlt.2 hr_lt resL.2 (resL.1.postorderLearned .regRTI learnedIn) hinitR hseenR
        let resR := dagCompile D r resL.2
        have hrl : resL.1.root = dagClause D l := dagCompile_root D hwf l seen
        have hrr : resR.1.root = dagClause D r := dagCompile_root D hwf r resL.2
        have hrule : ValidRule ProofMode.regRTI.rule piv resL.1.root resR.1.root c := by
          dsimp only [ProofMode.rule]
          rw [hrl, hrr]
          exact hvu
        let t := ResTree.node piv c resL.1 resR.1
        have htv : t.ValidDeriv .regRTI Γ learnedIn := ⟨recL.1, recR.1, hrule⟩
        have hseen2 : ∀ v ∈ resR.2,
            (∃ d' ∈ learnedIn, Clause.Eqv (dagClause D v) d') ∨
            (∃ d' ∈ t.learnedClauses .regRTI, Clause.Eqv (dagClause D v) d') := by
          intro v hv
          rcases recR.2 v hv with ⟨d', hd', hdd'⟩ | ⟨d', hd', hdd'⟩
          · dsimp only [ResTree.postorderLearned] at hd'
            rcases List.mem_append.mp hd' with hdl | hdin
            · exact Or.inr ⟨d', ResTree.mem_learnedClauses_left hdl, hdd'⟩
            · exact Or.inl ⟨d', hdin, hdd'⟩
          · exact Or.inr ⟨d', ResTree.mem_learnedClauses_right hd', hdd'⟩
        by_cases hin : t.isInputDeriv = true
        · rw [ite_true_of hin]
          refine ⟨htv, ?_⟩
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · have hc_eq : c = dagClause D v := by simp [dagClause, hu, hnode, DAGNode.clause]
            have hmem : c ∈ t.learnedClauses .regRTI :=
              ResTree.root_mem_learnedClauses_of_input (t := t) rfl hin
            exact Or.inr ⟨c, hmem, hc_eq ▸ Clause.eqv_refl c⟩
          · exact hseen2 v hv'
        · rw [ite_false_of hin]
          exact ⟨htv, hseen2⟩

/-- All pivot variables occurring in the sub-DAG rooted at `u`. -/
def dagResolvedVars (D : List DAGNode) (u : Nat) : List Nat :=
  if hu : u < D.length then
    match D[u] with
    | .axiomLeaf _ => []
    | .lemmaLeaf _ => []
    | .node piv _ l r =>
      if _hlt : l < u ∧ r < u then
        piv.var :: (dagResolvedVars D l ++ dagResolvedVars D r)
      else []
  else []
termination_by u

/-- Pathwise regularity predicate on a topological DAG `D` starting at `u`. -/
def DAGIsRegularFrom (D : List DAGNode) (u : Nat) (banned : List Nat) : Prop :=
  if hu : u < D.length then
    match D[u] with
    | .axiomLeaf _ => True
    | .lemmaLeaf _ => True
    | .node piv _ l r =>
      if _hlt : l < u ∧ r < u then
        piv.var ∉ banned ∧
        DAGIsRegularFrom D l (piv.var :: banned) ∧
        DAGIsRegularFrom D r (piv.var :: banned)
      else True
  else True
termination_by u

private theorem dagCompile_resolvedVars (D : List DAGNode) (hwf : DAGWellFormed D)
    (u : Nat) (seen : List Nat) :
    ∀ v ∈ (dagCompile D u seen).1.resolvedVars, v ∈ dagResolvedVars D u := by
  induction u using nat_strong_ind generalizing seen with
  | h u ih =>
    intro v hv
    unfold dagCompile at hv
    unfold dagResolvedVars
    by_cases hu : u < D.length
    · rw [dite_eq_left hu] at hv
      rw [dite_eq_left hu]
      cases hnode : D[u] with
      | axiomLeaf _ => rw [hnode] at hv; simp [ResTree.resolvedVars] at hv
      | lemmaLeaf _ => rw [hnode] at hv; simp [ResTree.resolvedVars] at hv
      | node piv c l r =>
        have hlt : l < u ∧ r < u := by have := hwf u hu; rw [hnode] at this; exact this
        rw [hnode] at hv
        dsimp only at hv ⊢
        rw [dite_eq_left hlt]
        by_cases hcon : seen.contains u = true
        · rw [ite_true_of hcon] at hv; simp [ResTree.resolvedVars] at hv
        · rw [ite_false_of hcon, dite_eq_left hlt] at hv
          have hv' : v ∈ (ResTree.node piv c (dagCompile D l seen).1
              (dagCompile D r (dagCompile D l seen).2).1).resolvedVars := by
            split at hv <;> exact hv
          dsimp only [ResTree.resolvedVars] at hv'
          simp only [List.mem_cons, List.mem_append] at hv' ⊢
          rcases hv' with rfl | hvl | hvr
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (ih l hlt.1 seen v hvl))
          · exact Or.inr (Or.inr (ih r hlt.2 (dagCompile D l seen).2 v hvr))
    · rw [dite_eq_right hu] at hv; simp [ResTree.resolvedVars] at hv

private theorem dagCompile_regular (D : List DAGNode) (hwf : DAGWellFormed D)
    (u : Nat) (seen : List Nat) (banned : List Nat)
    (hreg : DAGIsRegularFrom D u banned) :
    (dagCompile D u seen).1.IsRegularFrom banned := by
  induction u using nat_strong_ind generalizing seen banned with
  | h u ih =>
    unfold dagCompile
    unfold DAGIsRegularFrom at hreg
    by_cases hu : u < D.length
    · rw [dite_eq_left hu] at hreg ⊢
      cases hnode : D[u] with
      | axiomLeaf _ => trivial
      | lemmaLeaf _ => trivial
      | node piv c l r =>
        have hlt : l < u ∧ r < u := by have := hwf u hu; rw [hnode] at this; exact this
        rw [hnode] at hreg
        dsimp only at hreg ⊢
        rw [dite_eq_left hlt] at hreg
        by_cases hcon : seen.contains u = true
        · rw [ite_true_of hcon]; trivial
        · rw [ite_false_of hcon, dite_eq_left hlt]
          obtain ⟨hpiv, hrl, hrr⟩ := hreg
          have hlreg := ih l hlt.1 seen (piv.var :: banned) hrl
          have hrreg := ih r hlt.2 (dagCompile D l seen).2 (piv.var :: banned) hrr
          split <;> exact ⟨hpiv, hlreg, hrreg⟩
    · rw [dite_eq_right hu]; trivial

/-- Complete correctness theorem for `dagToRegRTI` (`[BHJ08] Theorem 3.3`): produces a valid
`regRTI` derivation of `dagClause D u` of size `≤ 2 * D.length * dagHeight D u + 1` using at
most the resolution variables of `D`. -/
theorem dagToRegRTI_valid {Γ learnedInit : List Clause} {D : List DAGNode}
    (hwf : DAGWellFormed D) (hval : DAGValid Γ learnedInit D)
    {u : Nat} (hu : u < D.length) (banned : List Nat)
    (hreg : DAGIsRegularFrom D u banned) :
    (dagToRegRTI D u).ValidDeriv .regRTI Γ learnedInit ∧
    (dagToRegRTI D u).IsRegularFrom banned ∧
    (dagToRegRTI D u).root = dagClause D u ∧
    (∀ v ∈ (dagToRegRTI D u).resolvedVars, v ∈ dagResolvedVars D u) ∧
    (dagToRegRTI D u).size ≤ 2 * D.length * dagHeight D u + 1 := by
  have hv := dagCompile_valid_aux Γ learnedInit D hwf hval u hu [] learnedInit
    (fun d hd => ⟨d, hd, Clause.eqv_refl d⟩) (fun _ h => nomatch h)
  exact ⟨hv.1, dagCompile_regular D hwf u [] banned hreg,
    dagCompile_root D hwf u [], dagCompile_resolvedVars D hwf u [], dagToRegRTI_size_le D u⟩

/-! ## Section 2: `Figure 6` Combinator, `S_ℓ^B`, and `Lemmas 4.6, 4.11–4.13` -/

/-- Postorder learned clauses from the right child persist in the parent node. -/
theorem postorderLearned_node_mem {mode : ProofMode} {piv : Lit} {c : Clause}
    {l r : ResTree} {learned0 : List Clause} {d : Clause}
    (hd : d ∈ r.postorderLearned mode (l.postorderLearned mode learned0)) :
    d ∈ (ResTree.node piv c l r).postorderLearned mode learned0 := by
  dsimp only [ResTree.postorderLearned] at hd ⊢
  rcases List.mem_append.mp hd with hdr | hdl0
  · exact List.mem_append_left _ (ResTree.mem_learnedClauses_right hdr)
  · rcases List.mem_append.mp hdl0 with hdl | hd0
    · exact List.mem_append_left _ (ResTree.mem_learnedClauses_left hdl)
    · exact List.mem_append_right _ hd0

/-- Combine one `Figure 6` branching step on literal `pLit iNext t` in `regRTI`. -/
theorem fig6CombineStep {Γ : List Clause} {G : StoneDAG} {uc : UClause}
    {base : Clause} {iNext t : Nat} {rest : List Nat}
    {tLeft childT : ResTree} {learned0 : List Clause} {banned : List Nat}
    (hbase_lt : ∀ l ∈ base, ∃ p ∈ uc, l = npLit p.1 p.2)
    (huc_gt : ∀ p ∈ uc, p.1 < iNext)
    (hL_root : Clause.Eqv tLeft.root (base ++ (t :: rest).map (pLit iNext)))
    (hL_valid : tLeft.ValidDeriv .regRTI Γ learned0)
    (hL_reg : tLeft.IsRegularFrom (banned ++ (t :: rest).map (fun s => (StoneVar.p iNext s).toNat)))
    (hR_valid : childT.ValidDeriv .regRTI Γ (tLeft.postorderLearned .regRTI learned0))
    (hR_reg : childT.IsRegularFrom (banned ++ (t :: rest).map (fun s => (StoneVar.p iNext s).toNat)))
    (hR_root : Clause.Eqv childT.root ((nextCt G uc iNext t).toClause ++ [npLit iNext t]))
    (ht_not_rest : t ∉ rest)
    (ht_not_banned : (StoneVar.p iNext t).toNat ∉ banned) :
    let nextRoot := (base ++ (nextCt G uc iNext t).toClause) ++ rest.map (pLit iNext)
    let node := ResTree.node (pLit iNext t) nextRoot tLeft childT
    node.ValidDeriv .regRTI Γ learned0 ∧
    node.IsRegularFrom (banned ++ rest.map (fun s => (StoneVar.p iNext s).toNat)) ∧
    Clause.Eqv node.root nextRoot ∧
    (∀ d ∈ childT.postorderLearned .regRTI (tLeft.postorderLearned .regRTI learned0),
      d ∈ node.postorderLearned .regRTI learned0) ∧
    node.size = tLeft.size + childT.size + 1 := by
  intro nextRoot node
  have hside_lt : ∀ l ∈ (nextCt G uc iNext t).toClause, ∃ p ∈ uc, l = npLit p.1 p.2 := by
    intro l hl
    dsimp only [UClause.toClause] at hl
    rw [List.mem_map] at hl
    obtain ⟨p, hp, rfl⟩ := hl
    exact ⟨p, nextCt_subset hp, rfl⟩
  have hnpiv_L : (pLit iNext t).neg ∉ tLeft.root := by
    intro hm
    rcases List.mem_append.mp ((hL_root _).mp hm) with hb | hp
    · obtain ⟨p, hp, heq⟩ := hbase_lt _ hb
      have := huc_gt p hp
      rw [pLit_neg] at heq
      have := npLit_inj.mp heq
      omega
    · rw [List.mem_map] at hp
      obtain ⟨s, _, hseq⟩ := hp
      rw [pLit_neg] at hseq
      simp [pLit, npLit] at hseq
  have hpiv_L : pLit iNext t ∈ tLeft.root :=
    (hL_root _).mpr (List.mem_append_right _ (List.mem_cons_self ..))
  have hpiv_R : pLit iNext t ∉ childT.root := by
    intro hm
    rcases List.mem_append.mp ((hR_root _).mp hm) with hs | hn
    · obtain ⟨p, _, heq⟩ := hside_lt _ hs
      simp [pLit, npLit] at heq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      simp [pLit, npLit] at hn
  have hnpiv_R : (pLit iNext t).neg ∈ childT.root :=
    (hR_root _).mpr (List.mem_append_right _ (by simp [pLit_neg]))
  have heqv_root : Clause.Eqv nextRoot (resolventList (pLit iNext t) tLeft.root childT.root) := by
    intro l
    rw [mem_resolventList_iff]
    dsimp only [nextRoot]
    constructor
    · intro hl
      rcases List.mem_append.mp hl with hb_side | hr
      · rcases List.mem_append.mp hb_side with hb | hs
        · refine Or.inl ⟨(hL_root l).mpr (List.mem_append_left _ hb), fun heq => ?_⟩
          obtain ⟨p, hp, hpeq⟩ := hbase_lt l hb
          rw [heq] at hpeq
          simp [pLit, npLit] at hpeq
        · refine Or.inr ⟨(hR_root l).mpr (List.mem_append_left _ hs), fun heq => ?_⟩
          obtain ⟨p, hp, hpeq⟩ := hside_lt l hs
          have := huc_gt p hp
          rw [heq, pLit_neg] at hpeq
          have := npLit_inj.mp hpeq
          omega
      · rw [List.mem_map] at hr
        obtain ⟨s, hs, rfl⟩ := hr
        refine Or.inl ⟨(hL_root _).mpr (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨s, hs, rfl⟩))), fun heq => ?_⟩
        have := (pLit_inj.mp heq).2
        subst this
        exact ht_not_rest hs
    · rintro (⟨hlL, hne⟩ | ⟨hlR, hne⟩)
      · rcases List.mem_append.mp ((hL_root l).mp hlL) with hb | hp
        · exact List.mem_append_left _ (List.mem_append_left _ hb)
        · simp only [List.map_cons, List.mem_cons, List.mem_map] at hp
          rcases hp with rfl | ⟨s, hs, rfl⟩
          · exact absurd rfl hne
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      · rcases List.mem_append.mp ((hR_root l).mp hlR) with hs | hn
        · exact List.mem_append_left _ (List.mem_append_right _ hs)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
          rw [hn, pLit_neg] at hne
          exact absurd rfl hne
  have hrule : ValidRule ProofMode.regRTI.rule (pLit iNext t) tLeft.root childT.root nextRoot :=
    ⟨hnpiv_L, hpiv_R, hpiv_L, hnpiv_R, heqv_root⟩
  have hval : node.ValidDeriv .regRTI Γ learned0 := ⟨hL_valid, hR_valid, hrule⟩
  have hpiv_notin : (pLit iNext t).var ∉
      banned ++ rest.map (fun s => (StoneVar.p iNext s).toNat) := by
    intro hm
    rcases List.mem_append.mp hm with hb | hr
    · exact ht_not_banned hb
    · rw [List.mem_map] at hr
      obtain ⟨s, hs, hseq⟩ := hr
      have hvar : StoneVar.p iNext s = StoneVar.p iNext t := StoneVar.toNat_inj hseq
      injection hvar with _ hst
      subst hst
      exact ht_not_rest hs
  have hsub_reg : ∀ v, v ∈ (pLit iNext t).var ::
      (banned ++ rest.map (fun s => (StoneVar.p iNext s).toNat)) →
      v ∈ banned ++ (t :: rest).map (fun s => (StoneVar.p iNext s).toNat) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact List.mem_append_right _ (List.mem_cons_self ..)
    · rcases List.mem_append.mp hv' with hb | hr
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
  have hreg : node.IsRegularFrom (banned ++ rest.map (fun s => (StoneVar.p iNext s).toNat)) :=
    ⟨hpiv_notin, hL_reg.mono hsub_reg, hR_reg.mono hsub_reg⟩
  refine ⟨hval, hreg, Clause.eqv_refl _, fun d hd => postorderLearned_node_mem hd, ?_⟩
  simp [node, ResTree.size]; omega

/-! ## Section 3: Subgraphs `S_ℓ^B`, Clauses `C_ℓ / C_q^* / E_ℓ / F_q`, and `Lemmas 4.6, 4.11–4.13` -/

/-- Agreement invariant between the computable learning level map `L` (`0..3`) and
`postorderLearned` clauses for `Stone(G, m)`. -/
def MapMatchesLearned (G : StoneDAG) (m : Nat) (learned : List Clause) (L : Nat → Nat → Nat) :
    Prop :=
  (∀ i j, L i j ≤ 3) ∧
  ∀ i j, 1 ≤ i → i ≤ G.n → 1 ≤ j → j ≤ m →
    (1 ≤ L i j → IsClauseOneLearned m G (stoneClauses G m) learned i j) ∧
    (2 ≤ L i j → IsClauseTwoLearned m G (stoneClauses G m) learned i j) ∧
    (3 ≤ L i j → IsClauseThreeLearned (stoneClauses G m) learned i j)

/-- Monotonicity of `MapMatchesLearned` under clause-list inclusion. -/
theorem MapMatchesLearned.mono {G : StoneDAG} {m : Nat} {l₁ l₂ : List Clause}
    {L : Nat → Nat → Nat} (hsub : ∀ d ∈ l₁, d ∈ l₂)
    (hm : MapMatchesLearned G m l₁ L) : MapMatchesLearned G m l₂ L := by
  refine ⟨hm.1, fun i j hi1 hin hj1 hjm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hm.2 i j hi1 hin hj1 hjm
  exact ⟨fun hk => fun j' j'' a b c d e f =>
      let ⟨x, hx, he⟩ := h1 hk j' j'' a b c d e f; ⟨x, hsub x hx, he⟩,
    fun hk => fun j'' a b c => let ⟨x, hx, he⟩ := h2 hk j'' a b c; ⟨x, hsub x hx, he⟩,
    fun hk => (h3 hk).mono hsub⟩

/-- Convert `IsVertex3` to `IsVertexThreeLearned` via `MapMatchesLearned`. -/
theorem MapMatchesLearned.isVertex3Learned {G : StoneDAG} {m : Nat}
    {learned : List Clause} {L : Nat → Nat → Nat} {p : Nat} (hp1 : 1 ≤ p)
    (hm : MapMatchesLearned G m learned L) (h3 : IsVertex3 L m G p) (hp : p ≤ G.N) :
    IsVertexThreeLearned (stoneClauses G m) learned m p := by
  rcases h3 with hsrc | hall
  · exact source_isThreeLearned hsrc hp learned
  · intro j hj1 hjm
    by_cases hpn : p ≤ G.n
    · exact (hm.2 p j hp1 hpn hj1 hjm).2.2 (hall j hj1 hjm)
    · exact source_isThreeLearned (by omega) hp learned j hj1 hjm

/-- Convert bounded learning count `k` (`0, 1, 2`) to `LearnLevel`. -/
def lvlOfNat (k : Nat) : LearnLevel :=
  if k = 0 then .k0 else if k = 1 then .k1 else .k2

/-- Increment the learning map entry `(i, j)` capped at `3`. -/
def bumpL (L : Nat → Nat → Nat) (i j : Nat) : Nat → Nat → Nat :=
  fun a b => if a = i ∧ b = j then min 3 (L i j + 1) else L a b

/-- `bumpL` is pointwise non-decreasing when capped at `3`. -/
theorem bumpL_ge {L : Nat → Nat → Nat} (i j a b : Nat) (hle3 : L i j ≤ 3) :
    L a b ≤ bumpL L i j a b := by
  dsimp only [bumpL]
  by_cases h : a = i ∧ b = j
  · rw [ite_true_of h]
    rcases h with ⟨rfl, rfl⟩
    omega
  · rw [ite_false_of h]; exact Nat.le_refl _

/-- Upgrade `(i, j)` in `L` and derive `learnedVertexClause i j` via `buildLearnClause`. -/
theorem MapMatchesLearned.upgrade {G : StoneDAG} {m : Nat} {learned : List Clause}
    {L : Nat → Nat → Nat} {i j : Nat}
    (hm_ge : 2 ≤ m) (hi1 : 1 ≤ i) (hin : i ≤ G.n) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hmatch : MapMatchesLearned G m learned L) (hlt3 : L i j < 3)
    (h3_1 : IsVertex3 L m G (G.pred1 i)) (h3_2 : IsVertex3 L m G (G.pred2 i)) :
    let t := buildLearnClause G m i j (lvlOfNat (L i j))
    t.ValidDeriv .regRTI (stoneClauses G m) learned ∧
    t.IsRegularFrom [] ∧
    Clause.Eqv t.root (learnedVertexClause i j) ∧
    (∀ v ∈ t.resolvedVars,
      (∃ k, 1 ≤ k ∧ k ≤ m ∧
        (v = (StoneVar.p (G.pred1 i) k).toNat ∨ v = (StoneVar.p (G.pred2 i) k).toNat)) ∨
      (∃ k, k ≠ j ∧ v = (StoneVar.r k).toNat)) ∧
    t.size ≤ 6 * m * m + 2 * m + 1 ∧
    MapMatchesLearned G m (t.postorderLearned .regRTI learned) (bumpL L i j) := by
  intro t
  have hsp := G.pred_spec i hi1 hin
  have h3_1' : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred1 i) := by
    rcases h3_1 with hsrc | hall
    · exact source_isThreeLearned hsrc hsp.2.1 learned
    · by_cases hpn : G.pred1 i ≤ G.n
      · exact fun q hq1 hqm => (hmatch.2 _ q (by omega) hpn hq1 hqm).2.2 (hall q hq1 hqm)
      · exact source_isThreeLearned (by omega) hsp.2.1 learned
  have h3_2' : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred2 i) := by
    rcases h3_2 with hsrc | hall
    · exact source_isThreeLearned hsrc hsp.2.2.2.1 learned
    · by_cases hpn : G.pred2 i ≤ G.n
      · exact fun q hq1 hqm => (hmatch.2 _ q (by omega) hpn hq1 hqm).2.2 (hall q hq1 hqm)
      · exact source_isThreeLearned (by omega) hsp.2.2.2.1 learned
  have hlvl : lvlOfNat (L i j) = .k0 ∨
      (lvlOfNat (L i j) = .k1 ∧ ([] : List Nat) = [] ∧
        IsClauseOneLearned m G (stoneClauses G m) learned i j) ∨
      (lvlOfNat (L i j) = .k2 ∧ ([] : List Nat) = [] ∧
        IsClauseTwoLearned m G (stoneClauses G m) learned i j) := by
    dsimp only [lvlOfNat]
    by_cases h0 : L i j = 0
    · rw [ite_true_of h0]; exact Or.inl rfl
    · rw [ite_false_of h0]
      by_cases h1 : L i j = 1
      · rw [ite_true_of h1]
        exact Or.inr (Or.inl ⟨rfl, rfl, (hmatch.2 i j hi1 hin hj1 hjm).1 (by omega)⟩)
      · rw [ite_false_of h1]
        have h2 : L i j = 2 := by omega
        exact Or.inr (Or.inr ⟨rfl, rfl, (hmatch.2 i j hi1 hin hj1 hjm).2.1 (by omega)⟩)
  have hval := buildLearnClauseSide_valid (mode := .regRTI) hi1 hin hm_ge hj1 hjm
    (fun _ h => by simp at h) hlvl h3_1' h3_2'
  have hrv : ∀ v ∈ t.resolvedVars,
      (∃ k, 1 ≤ k ∧ k ≤ m ∧
        (v = (StoneVar.p (G.pred1 i) k).toNat ∨ v = (StoneVar.p (G.pred2 i) k).toNat)) ∨
      (∃ k, k ≠ j ∧ v = (StoneVar.r k).toNat) := fun v hv => by
    rcases buildLearnClauseSide_resolvedVars G m i j [] (lvlOfNat (L i j)) v hv with
      h | ⟨k, hkne, _, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hkne, rfl⟩
  have hsub : ∀ d ∈ learned, d ∈ t.postorderLearned .regRTI learned := fun d hd =>
    ResTree.mem_postorderLearned_of_mem hd
  have hm_old := hmatch.mono hsub
  have hm_new : MapMatchesLearned G m (t.postorderLearned .regRTI learned) (bumpL L i j) := by
    refine ⟨fun a b => ?_, fun a b ha1 han hb1 hbm => ?_⟩
    · dsimp only [bumpL]
      by_cases hab : a = i ∧ b = j
      · rw [ite_true_of hab]; omega
      · rw [ite_false_of hab]; exact hmatch.1 a b
    · by_cases hab : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := hab
        have hbumpeq : bumpL L a b a b = L a b + 1 := by
          dsimp only [bumpL]; rw [ite_true_of ⟨rfl, rfl⟩]; omega
        rw [hbumpeq]
        obtain ⟨hold1, hold2, _⟩ := hm_old.2 a b ha1 han hb1 hbm
        obtain ⟨hnext1, hnext2, hnext3, _⟩ := hval.2.2.2 rfl
        dsimp only [lvlOfNat] at hnext1 hnext2 hnext3
        dsimp only [t, buildLearnClause] at hold1 hold2 ⊢
        by_cases h0 : L a b = 0
        · rw [h0]; rw [ite_true_of h0] at hnext1
          exact ⟨fun _ => hnext1 rfl, fun h => by omega, fun h => by omega⟩
        · by_cases h1 : L a b = 1
          · rw [h1] at hold1 ⊢; rw [ite_false_of h0, ite_true_of h1] at hnext2
            exact ⟨fun _ => hold1 (by omega), fun _ => hnext2 rfl, fun h => by omega⟩
          · have h2 : L a b = 2 := by omega
            rw [h2] at hold1 hold2 ⊢; rw [ite_false_of h0, ite_false_of h1] at hnext3
            exact ⟨fun _ => hold1 (by omega), fun _ => hold2 (by omega), fun _ => hnext3 rfl⟩
      · have hbumpeq : bumpL L i j a b = L a b := by dsimp only [bumpL]; rw [ite_false_of hab]
        rw [hbumpeq]
        exact hm_old.2 a b ha1 han hb1 hbm
  exact ⟨hval.1, hval.2.1, hval.2.2.1, hrv,
    buildLearnClause_size_le G m i j (lvlOfNat (L i j)), hm_new⟩

/-- **`Lemma 4.12`:** construct the `O(m^2)` `regRTI` side derivation `L_{t_q}` for `i_{t_q} ∈ B_2`,
upgrading `(uc.maxDom, uc.lastStone)` when `q = 1` (`pref = []`) and `L i_{t_1} j_{t_1} < 3`. -/
def buildB2SideTree (G : StoneDAG) (m : Nat) (L : Nat → Nat → Nat) (uc : UClause)
    (t : Nat) (pref : List Nat) : ResTree × (Nat → Nat → Nat) :=
  let i := uc[t]!.1
  let j := uc[t]!.2
  if pref.isEmpty then
    if L i j < 3 then
      (buildLearnClause G m i j (lvlOfNat (L i j)), bumpL L i j)
    else
      (threeLearnedLeaf i j, L)
  else
    (buildLearnClauseSide G m i j (pref.map fun q => uc[q]!.2) .k0, L)

/-- Correctness and `O(m^2)` size bound for `buildB2SideTree` (`Lemma 4.12`). -/
theorem buildB2SideTree_spec {G : StoneDAG} {m : Nat} {L : Nat → Nat → Nat}
    {uc : UClause} {poolDoms : List Nat} {learned : List Clause}
    (hwf : WellFormedUnfinished G m L uc poolDoms) (hne : uc ≠ [])
    (hno : chooseNextVertex G m L uc = none) (hm2 : 2 ≤ m)
    (hmatch : MapMatchesLearned G m learned L)
    {t : Nat} (hb2 : inB2 G uc t = true)
    {pref : List Nat} (hpref : ∀ q ∈ pref, t < q ∧ inB G uc q = true)
    {banned : List Nat}
    (hb_no_pred : ∀ p k, IsVertex3 L m G p → p ∉ poolDoms → (StoneVar.p p k).toNat ∉ banned)
    (hb_r : ∀ k, (StoneVar.r k).toNat ∈ banned →
      k = uc[t]!.2 ∨ ∃ q ∈ pref, k = uc[q]!.2) :
    let res := buildB2SideTree G m L uc t pref
    res.1.ValidDeriv .regRTI (stoneClauses G m) learned ∧
    res.1.IsRegularFrom banned ∧
    Clause.Eqv res.1.root (pref.map (fun q => nrLit uc[q]!.2) ++ [npLit uc[t]!.1 uc[t]!.2, rLit uc[t]!.2]) ∧
    res.1.size ≤ 6 * m * m + 2 * m + 1 ∧
    (∀ i j, L i j ≤ res.2 i j) ∧
    (∀ i j, res.2 i j ≠ L i j → i = uc[t]!.1 ∧ j = uc[t]!.2) ∧
    MapMatchesLearned G m (res.1.postorderLearned .regRTI learned) res.2 := by
  intro res
  have hwf' := hwf
  dsimp only [WellFormedUnfinished] at hwf'
  rw [ite_false_of hne] at hwf'
  obtain ⟨hs, h0, hmax, hst, _, _, _, _⟩ := hwf'
  have hb2' := hb2
  dsimp only [inB2] at hb2'
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb2'
  obtain ⟨⟨hb, hf1⟩, hf2⟩ := hb2'
  obtain ⟨ht_lt, hnb, _⟩ := inB_props hb
  have ht_mem : uc[t]! ∈ uc := by rw [getElem!_pos uc t ht_lt]; exact List.getElem_mem ht_lt
  have ht_j := hst uc[t]! ht_mem
  have ht_i1 : 1 ≤ uc[t]!.1 := by
    have := UClause.idx_lt_vertex hs (fun _ => by omega) ht_lt; omega
  have ht_in : uc[t]!.1 ≤ G.n := by have := UClause.le_maxDom hs ht_lt; omega
  have hsp := G.pred_spec uc[t]!.1 ht_i1 ht_in
  obtain ⟨h3_1, hnp1⟩ := nonExtendible_pred_isVertex3 hwf hne hno ht_lt hnb
    (List.mem_cons_self ..) hf1
  obtain ⟨h3_2, hnp2⟩ := nonExtendible_pred_isVertex3 hwf hne hno ht_lt hnb
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hf2
  dsimp only [res, buildB2SideTree]
  by_cases hp_nil : pref.isEmpty = true
  · have hpe : pref = [] := by cases pref <;> simp_all
    subst hpe
    simp only [List.isEmpty_nil, ite_true]
    by_cases hlt3 : L uc[t]!.1 uc[t]!.2 < 3
    · rw [ite_true_of hlt3]
      have hup := hmatch.upgrade hm2 ht_i1 ht_in ht_j.1 ht_j.2 hlt3 h3_1 h3_2
      refine ⟨hup.1, ?_, by simpa [learnedVertexClause] using hup.2.2.1, hup.2.2.2.2.1,
        fun a b => bumpL_ge _ _ a b (hmatch.1 _ _), fun a b hne' => ?_, hup.2.2.2.2.2⟩
      · apply ResTree.isRegularFrom_of_disjoint hup.2.1
        intro v hv hbnd
        rcases hup.2.2.2.1 v hv with ⟨k, _, _, rfl | rfl⟩ | ⟨k, hkne, rfl⟩
        · exact hb_no_pred _ k h3_1 hnp1 hbnd
        · exact hb_no_pred _ k h3_2 hnp2 hbnd
        · rcases hb_r k hbnd with heq | ⟨q, hq, _⟩
          · exact hkne heq
          · simp at hq
      · dsimp only [bumpL] at hne'
        by_cases hab : a = uc[t]!.1 ∧ b = uc[t]!.2
        · exact hab
        · rw [ite_false_of hab] at hne'; contradiction
    · rw [ite_false_of hlt3]
      have h3t : IsClauseThreeLearned (stoneClauses G m) learned uc[t]!.1 uc[t]!.2 :=
        (hmatch.2 uc[t]!.1 uc[t]!.2 ht_i1 ht_in ht_j.1 ht_j.2).2.2 (by omega)
      refine ⟨threeLearnedLeaf_valid h3t, by simp [threeLearnedLeaf, ResTree.IsRegularFrom],
        Clause.eqv_refl _, by dsimp only [threeLearnedLeaf, ResTree.size]; exact Nat.le_add_left 1 _,
        fun _ _ => Nat.le_refl _, fun _ _ h => absurd rfl h,
        hmatch.mono (fun d hd => ResTree.mem_postorderLearned_of_mem hd)⟩
  · rw [ite_false_of hp_nil]
    let sideRs := pref.map (fun q => uc[q]!.2)
    have hside : ∀ q ∈ sideRs, 1 ≤ q ∧ q ≤ m ∧ q ≠ uc[t]!.2 := by
      intro k hk
      rw [List.mem_map] at hk
      obtain ⟨q, hq, rfl⟩ := hk
      have ⟨hq_lt, hqB⟩ := hpref q hq
      have hq_mem : uc[q]! ∈ uc := by
        have := (inB_props hqB).1
        rw [getElem!_pos uc q this]; exact List.getElem_mem this
      have hq_st := hst uc[q]! hq_mem
      have hq_lt_u := (inB_props hqB).1
      exact ⟨hq_st.1, hq_st.2, nonBypassed_stone_ne_gt hnb ht_lt hq_lt hq_lt_u⟩
    have h3_1' := hmatch.isVertex3Learned (by omega) h3_1 hsp.2.1
    have h3_2' := hmatch.isVertex3Learned (by omega) h3_2 hsp.2.2.2.1
    have hval := buildLearnClauseSide_valid (mode := .regRTI) ht_i1 ht_in hm2 ht_j.1 ht_j.2
      hside (Or.inl rfl) h3_1' h3_2'
    refine ⟨hval.1, ?_, ?_, ?_, fun _ _ => Nat.le_refl _, fun _ _ h => absurd rfl h,
      hmatch.mono (fun d hd => ResTree.mem_postorderLearned_of_mem hd)⟩
    · apply ResTree.isRegularFrom_of_disjoint hval.2.1
      intro v hv hbnd
      rcases buildLearnClauseSide_resolvedVars G m uc[t]!.1 uc[t]!.2 sideRs .k0 v hv with
        ⟨k, _, _, rfl | rfl⟩ | ⟨k, hkne, hkns, rfl⟩
      · exact hb_no_pred _ k h3_1 hnp1 hbnd
      · exact hb_no_pred _ k h3_2 hnp2 hbnd
      · rcases hb_r k hbnd with heqt | ⟨q, hq, heqq⟩
        · exact hkne heqt
        · exact hkns (by subst heqq; exact List.mem_map.mpr ⟨q, hq, rfl⟩)
    · simpa [sideRs, List.map_map, Function.comp_def, learnedVertexClause] using hval.2.2.1
    · exact Nat.le_trans (buildLearnClauseSide_size_le G m uc[t]!.1 uc[t]!.2 sideRs .k0) (Nat.le_refl _)

/-- Representative non-bypassed index for `x`: `maxBypasserIdx uc x` if bypassed, else `x`. -/
def repIdx (uc : UClause) (x : Nat) : Nat :=
  match maxBypasserIdx uc x with
  | some mb => mb
  | none => x

/-- Structural invariants of `repIdx uc x` when `inBPlus G uc x = false`. -/
theorem repIdx_props {G : StoneDAG} {uc : UClause} {x : Nat} (hx : x < uc.length)
    (hnbp : inBPlus G uc x = false) :
    let s := repIdx uc x
    x ≤ s ∧ s < uc.length ∧ isBypassed uc s = false ∧ inBPlus G uc s = false ∧
    uc[s]!.2 = uc[x]!.2 := by
  dsimp only [repIdx]
  cases hmb : maxBypasserIdx uc x with
  | none =>
    have hnb : isBypassed uc x = false := by dsimp only [isBypassed]; rw [hmb]; rfl
    exact ⟨Nat.le_refl _, hx, hnb, hnbp, rfl⟩
  | some mb =>
    have hsp := mem_maxBypasserIdx hmb
    have hnbs := maxBypasser_not_bypassed hmb
    have hmb_notB : inB G uc mb = false := by
      dsimp only [inBPlus] at hnbp
      rw [hmb] at hnbp
      cases h : inB G uc mb <;> simp_all
    have hmb_notBp : inBPlus G uc mb = false := by
      dsimp only [inBPlus]
      have hmb_none : maxBypasserIdx uc mb = none := by
        dsimp only [isBypassed] at hnbs; cases h : maxBypasserIdx uc mb <;> simp_all
      rw [hmb_none, hmb_notB]; rfl
    exact ⟨Nat.le_of_lt hsp.1, hsp.2.1, hnbs, hmb_notBp, hsp.2.2.1⟩

/-- Single descending step building the shared regular DAG `D` for `S_ℓ^B` (`Lemma 4.13(a)`). -/
def stepSubGraphDAG (G : StoneDAG) (uc : UClause) (ℓ : Nat)
    (st : List DAGNode × (Nat → Nat)) : List DAGNode × (Nat → Nat) :=
  let D := st.1
  let idxOf := st.2
  if !(decide (ℓ < uc.length)) || inBPlus G uc ℓ then st
  else match maxBypasserIdx uc ℓ with
  | some mb => (D, fun x => if x = ℓ then idxOf mb else idxOf x)
  | none =>
    let i := uc[ℓ]!.1
    let j := uc[ℓ]!.2
    let i1 := G.pred1 i
    let i2 := G.pred2 i
    let ℓ1 := (findVertexIdx uc i1).getD 0
    let ℓ2 := (findVertexIdx uc i2).getD 0
    let j1 := uc[ℓ1]!.2
    let j2 := uc[ℓ2]!.2
    let axClause := stoneIndClause G i j1 j2 j
    let axIdx := D.length
    let axNode := DAGNode.axiomLeaf axClause
    let bp1 := inBPlus G uc ℓ1
    let bp2 := inBPlus G uc ℓ2
    let goalC := cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit j]
    if bp1 && bp2 then
      (D ++ [axNode], fun x => if x = ℓ then axIdx else idxOf x)
    else if !bp1 && !bp2 then
      let s1 := repIdx uc ℓ1
      let s2 := repIdx uc ℓ2
      if s1 == s2 then
        let n1 := DAGNode.node (nrLit uc[s1]!.2) goalC axIdx (idxOf s1)
        (D ++ [axNode, n1], fun x => if x = ℓ then axIdx + 1 else idxOf x)
      else
        let a := if s1 < s2 then s1 else s2
        let b := if s1 < s2 then s2 else s1
        let midC := resolventList (nrLit uc[b]!.2) axClause (dagClause D (idxOf b))
        let n1 := DAGNode.node (nrLit uc[b]!.2) midC axIdx (idxOf b)
        let n2 := DAGNode.node (nrLit uc[a]!.2) goalC (axIdx + 1) (idxOf a)
        (D ++ [axNode, n1, n2], fun x => if x = ℓ then axIdx + 2 else idxOf x)
    else
      let s := if bp1 then repIdx uc ℓ2 else repIdx uc ℓ1
      let n1 := DAGNode.node (nrLit uc[s]!.2) goalC axIdx (idxOf s)
      (D ++ [axNode, n1], fun x => if x = ℓ then axIdx + 1 else idxOf x)

/-- Build the shared regular resolution DAG `D` (`Lemma 4.13(a)`) over `uc.length - 1` down to `0`. -/
def buildSubGraphDAG (G : StoneDAG) (uc : UClause) : List DAGNode × (Nat → Nat) :=
  (List.range uc.length).reverse.foldl (fun st ℓ => stepSubGraphDAG G uc ℓ st) ([], fun _ => 0)

private theorem dagWellFormed_mono_append (D suf : List DAGNode) (hwf : DAGWellFormed D)
    (hsuf : ∀ (k : Nat) (hk : k < suf.length), match suf[k] with
      | .node _ _ l r => l < D.length + k ∧ r < D.length + k | _ => True) :
    DAGWellFormed (D ++ suf) := by
  intro u hu
  rw [List.length_append] at hu
  by_cases huD : u < D.length
  · have h1 := hwf u huD
    rw [List.getElem_append_left huD]
    cases hn : D[u] with
    | axiomLeaf _ => trivial
    | lemmaLeaf _ => trivial
    | node _ _ l r => rw [hn] at h1; exact h1
  · have hk : u - D.length < suf.length := by omega
    have h1 := hsuf (u - D.length) hk
    rw [List.getElem_append_right (by omega : D.length ≤ u)]
    cases hn : suf[u - D.length] with
    | axiomLeaf _ => trivial
    | lemmaLeaf _ => trivial
    | node _ _ l r => rw [hn] at h1; omega

private theorem dagCompile_props_append {D suf : List DAGNode} (hwf : DAGWellFormed D)
    {u : Nat} (hu : u < D.length) :
    dagClause (D ++ suf) u = dagClause D u ∧
    dagHeight (D ++ suf) u = dagHeight D u ∧
    dagResolvedVars (D ++ suf) u = dagResolvedVars D u ∧
    ∀ b, DAGIsRegularFrom (D ++ suf) u b ↔ DAGIsRegularFrom D u b := by
  induction u using nat_strong_ind with
  | h u ih =>
    have hD : u < (D ++ suf).length := by rw [List.length_append]; omega
    have heq : (D ++ suf)[u] = D[u] := List.getElem_append_left hu
    have hlt : ∀ a b c l r, D[u] = .node a b l r → l < u ∧ r < u := fun a b c l r h => by
      have := hwf u hu; rw [h] at this; exact this
    refine ⟨?_, ?_, ?_, fun b => ?_⟩
    · dsimp only [dagClause]; rw [dite_eq_left hD, dite_eq_left hu, heq]
    · unfold dagHeight; rw [dite_eq_left hD, dite_eq_left hu, heq]
      cases hn : D[u] with
      | axiomLeaf _ => rfl
      | lemmaLeaf _ => rfl
      | node _ _ l r =>
        obtain ⟨hl, hr⟩ := hlt _ _ _ _ _ hn
        dsimp only
        have hlt_lr : l < u ∧ r < u := ⟨hl, hr⟩
        rw [dite_eq_left hlt_lr, dite_eq_left hlt_lr, (ih l hl (by omega)).2.1, (ih r hr (by omega)).2.1]
    · unfold dagResolvedVars; rw [dite_eq_left hD, dite_eq_left hu, heq]
      cases hn : D[u] with
      | axiomLeaf _ => rfl
      | lemmaLeaf _ => rfl
      | node piv c l r =>
        obtain ⟨hl, hr⟩ := hlt _ _ _ _ _ hn
        dsimp only
        have hlt_lr : l < u ∧ r < u := ⟨hl, hr⟩
        rw [dite_eq_left hlt_lr, dite_eq_left hlt_lr, (ih l hl (by omega)).2.2.1, (ih r hr (by omega)).2.2.1]
    · unfold DAGIsRegularFrom; rw [dite_eq_left hD, dite_eq_left hu, heq]
      cases hn : D[u] with
      | axiomLeaf _ => simp
      | lemmaLeaf _ => simp
      | node piv c l r =>
        obtain ⟨hl, hr⟩ := hlt _ _ _ _ _ hn
        dsimp only
        have hlt_lr : l < u ∧ r < u := ⟨hl, hr⟩
        rw [dite_eq_left hlt_lr, dite_eq_left hlt_lr]
        exact and_congr Iff.rfl (and_congr ((ih l hl (by omega)).2.2.2 (piv.var :: b))
          ((ih r hr (by omega)).2.2.2 (piv.var :: b)))

private theorem dagResolvedVars_node {D : List DAGNode} (hwf : DAGWellFormed D)
    {u : Nat} (hu : u < D.length) {piv : Lit} {c : Clause} {l r : Nat}
    (hn : D[u] = .node piv c l r) :
    dagResolvedVars D u = piv.var :: (dagResolvedVars D l ++ dagResolvedVars D r) := by
  have hlt : l < u ∧ r < u := by have := hwf u hu; rw [hn] at this; exact this
  conv =>
    lhs
    unfold dagResolvedVars
  rw [dite_eq_left hu, hn]
  dsimp only
  rw [dite_eq_left hlt]

/-- Regularity of a DAG node from a banned list disjoint from its resolved variables. -/
theorem dagIsRegularFrom_of_disjoint_append {D : List DAGNode} (hwf : DAGWellFormed D)
    {u : Nat} (b₀ b : List Nat) (hreg : DAGIsRegularFrom D u b₀)
    (hdisj : ∀ v ∈ dagResolvedVars D u, v ∉ b) : DAGIsRegularFrom D u (b₀ ++ b) := by
  induction u using nat_strong_ind generalizing b₀ with
  | h u ih =>
    unfold DAGIsRegularFrom at hreg ⊢
    by_cases hu : u < D.length
    · rw [dite_eq_left hu] at hreg
      rw [dite_eq_left hu]
      cases hn : D[u] with
      | axiomLeaf _ => trivial
      | lemmaLeaf _ => trivial
      | node piv c l r =>
        have hlt : l < u ∧ r < u := by have := hwf u hu; rw [hn] at this; exact this
        rw [hn] at hreg; dsimp only at hreg ⊢
        rw [dite_eq_left hlt] at hreg; rw [dite_eq_left hlt]
        have hrv := dagResolvedVars_node hwf hu hn
        have hpiv : piv.var ∉ b₀ ++ b := fun hm =>
          (List.mem_append.mp hm).elim hreg.1
            (hdisj piv.var (by rw [hrv]; exact List.mem_cons_self ..))
        exact ⟨hpiv,
          ih l hlt.1 (piv.var :: b₀) hreg.2.1 (fun v hv => hdisj v
            (by rw [hrv]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv))),
          ih r hlt.2 (piv.var :: b₀) hreg.2.2 (fun v hv => hdisj v
            (by rw [hrv]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)))⟩
    · rw [dite_eq_right hu] at hreg; rw [dite_eq_right hu]; trivial

/-- Regularity of a DAG node from a banned list disjoint from its resolved variables. -/
theorem dagIsRegularFrom_of_disjoint {D : List DAGNode} (hwf : DAGWellFormed D)
    {u : Nat} (b : List Nat) (hreg : DAGIsRegularFrom D u [])
    (hdisj : ∀ v ∈ dagResolvedVars D u, v ∉ b) : DAGIsRegularFrom D u b :=
  dagIsRegularFrom_of_disjoint_append hwf [] b hreg hdisj

/-- Clause invariance of `cClause` and `eClause` when stepping to a non-inB max-bypasser. -/
theorem c_e_clause_bypassed_eqv {G : StoneDAG} {uc : UClause} (hs : uc.IsSorted)
    (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n) {ℓ mb : Nat} (hℓ : ℓ < uc.length)
    (hnbp : inBPlus G uc ℓ = false) (hmb : maxBypasserIdx uc ℓ = some mb) :
    Clause.Eqv (cClause G uc ℓ) (cClause G uc mb) ∧
    Clause.Eqv (eClause G uc ℓ) (eClause G uc mb) := by
  have hsp := mem_maxBypasserIdx hmb
  have hmb_notB : inB G uc mb = false := by
    dsimp only [inBPlus] at hnbp; rw [hmb] at hnbp; cases h : inB G uc mb <;> simp_all
  have hℓ_notB : inB G uc ℓ = false := by
    cases h : inB G uc ℓ with
    | false => rfl
    | true =>
      have hnb := (inB_props h).2.1
      simp [isBypassed, hmb] at hnb
  have hmb_dir : directSupportBIdxs G uc ℓ ℓ = [mb] := by
    dsimp only [directSupportBIdxs]
    rw [dite_eq_left hℓ, ite_false_of (by simp), hmb]
    dsimp only
    rw [ite_false_of (by simp [hmb_notB])]
  have hmb_in_S : mb ∈ subGraphBFast G uc ℓ :=
    subGraphBFast_closed hs hdom (subGraphBFast_self hℓ) (by rw [hmb_dir]; exact List.mem_cons_self ..)
  have hdir_sub : ∀ x y, ℓ < x → y ∈ directSupportBIdxs G uc mb x → y ∈ directSupportBIdxs G uc ℓ x := by
    intro x y hx hy
    dsimp only [directSupportBIdxs] at hy ⊢
    split at hy
    · next hxu =>
      rw [dite_eq_left hxu]
      have hstop1 : (x ≠ mb && inB G uc x) = (x ≠ ℓ && inB G uc x) := by
        by_cases hxmb : x = mb
        · subst hxmb; simp [hmb_notB, show x ≠ ℓ by omega]
        · have hneℓ : x ≠ ℓ := by omega
          simp [hxmb, hneℓ]
      rw [← hstop1]; exact hy
    · simp at hy
  have hsub1 : ∀ z ∈ subGraphBFast G uc mb, z ∈ subGraphBFast G uc ℓ :=
    subGraphBFast_ind hs hdom (fun z => z ∈ subGraphBFast G uc ℓ) hmb_in_S fun x y hxm hxℓ hy =>
      subGraphBFast_closed hs hdom hxℓ (hdir_sub x y (by
        have := (subGraphBFast_lt hs hdom hsp.2.1 hxm).1; omega) hy)
  have hdir_rev : ∀ x y, mb ≤ x → y ∈ directSupportBIdxs G uc ℓ x → y ∈ directSupportBIdxs G uc mb x := by
    intro x y hx hy
    dsimp only [directSupportBIdxs] at hy ⊢
    split at hy
    · next hxu =>
      rw [dite_eq_left hxu]
      have hstop1 : (x ≠ ℓ && inB G uc x) = (x ≠ mb && inB G uc x) := by
        by_cases hxmb : x = mb
        · subst hxmb; simp [hmb_notB, show x ≠ ℓ by omega]
        · have hneℓ : x ≠ ℓ := by omega
          simp [hxmb, hneℓ]
      rw [← hstop1]; exact hy
    · simp at hy
  have hsub2 : ∀ z ∈ subGraphBFast G uc ℓ, z = ℓ ∨ z ∈ subGraphBFast G uc mb := by
    apply subGraphBFast_ind hs hdom (fun z => z = ℓ ∨ z ∈ subGraphBFast G uc mb) (Or.inl rfl)
    intro x y hxℓ hxP hy
    rcases hxP with rfl | hxm
    · rw [hmb_dir] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; exact Or.inr (subGraphBFast_self hsp.2.1)
    · exact Or.inr (subGraphBFast_closed hs hdom hxm
        (hdir_rev x y (subGraphBFast_lt hs hdom hsp.2.1 hxm).1 hy))
  have hbpℓ : isBypassed uc ℓ = true := by dsimp only [isBypassed]; rw [hmb]; rfl
  have hbp_mb := maxBypasser_not_bypassed hmb
  refine ⟨fun l => ?_, fun l => ?_⟩
  · dsimp only [cClause]
    simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', contains_true_iff_mem]
    constructor
    · rintro ⟨x, ⟨hx, hxS, hnot⟩, rfl⟩
      rcases hsub2 x hxS with rfl | hxm
      · simp [hbpℓ] at hnot
      · refine ⟨x, ⟨hx, hxm, by simp [hbp_mb]⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxm, _⟩, rfl⟩
      have hxne : x ≠ ℓ := by have := (subGraphBFast_lt hs hdom hsp.2.1 hxm).1; omega
      exact ⟨x, ⟨hx, hsub1 x hxm, by simp [hxne]⟩, rfl⟩
  · dsimp only [eClause]
    simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', contains_true_iff_mem]
    constructor
    · rintro ⟨x, ⟨hx, ⟨hxS, hxbp⟩, _⟩, rfl⟩
      rcases hsub2 x hxS with rfl | hxm
      · rw [hnbp] at hxbp; contradiction
      · exact ⟨x, ⟨hx, ⟨hxm, hxbp⟩, by
          have : x ≠ mb ∨ inB G uc mb = false := Or.inr hmb_notB
          cases h : inB G uc mb <;> simp_all⟩, rfl⟩
    · rintro ⟨x, ⟨hx, ⟨hxm, hxbp⟩, _⟩, rfl⟩
      have hxne : x ≠ ℓ := by have := (subGraphBFast_lt hs hdom hsp.2.1 hxm).1; omega
      exact ⟨x, ⟨hx, ⟨hsub1 x hxm, hxbp⟩, by simp [hℓ_notB]⟩, rfl⟩

private theorem subGraphB_nonbypassed_split {G : StoneDAG} {uc : UClause} (hs : uc.IsSorted)
    (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n) {ℓ ℓ1 ℓ2 : Nat}
    (hℓ : ℓ < uc.length) (hnb : isBypassed uc ℓ = false) (hnotB : inB G uc ℓ = false)
    (hf1 : findVertexIdx uc (G.pred1 uc[ℓ]!.1) = some ℓ1)
    (hf2 : findVertexIdx uc (G.pred2 uc[ℓ]!.1) = some ℓ2) :
    let bp1 := inBPlus G uc ℓ1
    let bp2 := inBPlus G uc ℓ2
    let s1 := repIdx uc ℓ1
    let s2 := repIdx uc ℓ2
    Clause.Eqv (cClause G uc ℓ)
      ([npLit uc[ℓ]!.1 uc[ℓ]!.2, npLit uc[ℓ1]!.1 uc[ℓ1]!.2, npLit uc[ℓ2]!.1 uc[ℓ2]!.2] ++
        (if bp1 then [] else cClause G uc s1) ++ (if bp2 then [] else cClause G uc s2)) ∧
    Clause.Eqv (eClause G uc ℓ)
      ((if bp1 then [nrLit uc[ℓ1]!.2] else eClause G uc s1) ++
       (if bp2 then [nrLit uc[ℓ2]!.2] else eClause G uc s2)) := by
  intro bp1 bp2 s1 s2
  have hmb_ℓ : maxBypasserIdx uc ℓ = none := by
    dsimp only [isBypassed] at hnb; cases h : maxBypasserIdx uc ℓ <;> simp_all
  have h1_lt := (findVertexIdx_spec hf1).1
  have h2_lt := (findVertexIdx_spec hf2).1
  have hdir_ℓ : directSupportBIdxs G uc ℓ ℓ = [ℓ1, ℓ2] := by
    dsimp only [directSupportBIdxs]
    rw [dite_eq_left hℓ, ite_false_of (by simp), hmb_ℓ, hf1, hf2]; rfl
  have hmem1 : ℓ1 ∈ subGraphBFast G uc ℓ :=
    subGraphBFast_closed hs hdom (subGraphBFast_self hℓ) (by rw [hdir_ℓ]; exact List.mem_cons_self ..)
  have hmem2 : ℓ2 ∈ subGraphBFast G uc ℓ :=
    subGraphBFast_closed hs hdom (subGraphBFast_self hℓ)
      (by rw [hdir_ℓ]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hlt1 : ℓ < ℓ1 := (directSupportBIdxs_gt hs hdom (by rw [hdir_ℓ]; exact List.mem_cons_self ..)).1
  have hlt2 : ℓ < ℓ2 := (directSupportBIdxs_gt hs hdom
    (by rw [hdir_ℓ]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
  have hlift : ∀ ℓa, ℓ < ℓa → ℓa < uc.length → inBPlus G uc ℓa = false →
      ℓa ∈ subGraphBFast G uc ℓ → ∀ z ∈ subGraphBFast G uc ℓa, z ∈ subGraphBFast G uc ℓ := by
    intro ℓa hℓa hℓa_lt hbp hℓa_mem
    have hnaB : inB G uc ℓa = false := by
      dsimp only [inBPlus] at hbp; cases h : inB G uc ℓa <;> simp_all
    apply subGraphBFast_ind hs hdom _ hℓa_mem
    intro x y hxa hxℓ hy
    have hle := (subGraphBFast_lt hs hdom hℓa_lt hxa).1
    have hdir_x : y ∈ directSupportBIdxs G uc ℓ x := by
      dsimp only [directSupportBIdxs] at hy ⊢
      split at hy
      · next hxu =>
        rw [dite_eq_left hxu]
        have hstop : (x ≠ ℓa && inB G uc x) = (x ≠ ℓ && inB G uc x) := by
          by_cases hxeq : x = ℓa
          · subst hxeq; simp [hnaB, show x ≠ ℓ by omega]
          · simp [hxeq, show x ≠ ℓ by omega]
        rw [← hstop]; exact hy
      · simp at hy
    exact subGraphBFast_closed hs hdom hxℓ hdir_x
  have hside_branch : ∀ {ℓi x y : Nat}, ℓ < ℓi → ℓi < uc.length →
      (x = ℓi ∨ (inBPlus G uc ℓi = false ∧ x ∈ subGraphBFast G uc ℓi)) →
      y ∈ directSupportBIdxs G uc ℓ x → inBPlus G uc ℓi = false ∧ y ∈ subGraphBFast G uc ℓi := by
    intro ℓi x y hℓi hi_lt hx hy
    have hi_le : x < uc.length := by
      rcases hx with hxeq | ⟨_, hxS⟩
      · exact hxeq ▸ hi_lt
      · exact (subGraphBFast_lt hs hdom hi_lt hxS).2
    have hbp_f : inBPlus G uc ℓi = false := by
      rcases hx with hxeq | ⟨hbp, _⟩
      · rw [hxeq] at hy
        cases hbp : inBPlus G uc ℓi with
        | false => rfl
        | true =>
          dsimp only [inBPlus] at hbp; dsimp only [directSupportBIdxs] at hy; rw [dite_eq_left hi_lt] at hy
          by_cases hiB : inB G uc ℓi = true
          · rw [ite_true_of (by simp [hiB, show ℓi ≠ ℓ by omega])] at hy; simp at hy
          · have hiBf : inB G uc ℓi = false := by cases h : inB G uc ℓi <;> simp_all
            rw [hiBf, Bool.false_or] at hbp; rw [ite_false_of (by simp [hiBf])] at hy
            cases hmb : maxBypasserIdx uc ℓi with
            | none => rw [hmb] at hbp; contradiction
            | some mb => rw [hmb] at hbp hy; dsimp only at hy; rw [ite_true_of hbp] at hy; simp at hy
      · exact hbp
    have hiB_f : inB G uc ℓi = false := by
      dsimp only [inBPlus] at hbp_f; cases h : inB G uc ℓi <;> simp_all
    have hyi : y ∈ directSupportBIdxs G uc ℓi x := by
      dsimp only [directSupportBIdxs] at hy ⊢; rw [dite_eq_left hi_le] at hy ⊢
      have hstop : (x ≠ ℓ && inB G uc x) = (x ≠ ℓi && inB G uc x) := by
        by_cases hxeq : x = ℓi
        · rw [hxeq]; simp [hiB_f, show ℓi ≠ ℓ by omega]
        · have hx_gt : ℓi < x := by
            rcases hx with h1 | ⟨_, hxS⟩
            · exact absurd h1 hxeq
            · have := (subGraphBFast_lt hs hdom hi_lt hxS).1; omega
          simp [hxeq, show x ≠ ℓ by omega]
      rw [← hstop]; exact hy
    rcases hx with hxeq | ⟨_, hxS⟩
    · rw [hxeq] at hyi; exact ⟨hbp_f, subGraphBFast_closed hs hdom (subGraphBFast_self hi_lt) hyi⟩
    · exact ⟨hbp_f, subGraphBFast_closed hs hdom hxS hyi⟩
  have hsplit : ∀ z ∈ subGraphBFast G uc ℓ,
      z = ℓ ∨ z = ℓ1 ∨ z = ℓ2 ∨
      (bp1 = false ∧ z ∈ subGraphBFast G uc ℓ1) ∨
      (bp2 = false ∧ z ∈ subGraphBFast G uc ℓ2) := by
    apply subGraphBFast_ind hs hdom
      (fun z => z = ℓ ∨ z = ℓ1 ∨ z = ℓ2 ∨
        (bp1 = false ∧ z ∈ subGraphBFast G uc ℓ1) ∨
        (bp2 = false ∧ z ∈ subGraphBFast G uc ℓ2))
      (Or.inl rfl)
    intro x y _ hxP hy
    rcases hxP with rfl | h1 | h2 | ⟨hbp1, hx1⟩ | ⟨hbp2, hx2⟩
    · rw [hdir_ℓ] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hside_branch hlt1 h1_lt (Or.inl h1) hy))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hside_branch hlt2 h2_lt (Or.inl h2) hy))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hside_branch hlt1 h1_lt (Or.inr ⟨hbp1, hx1⟩) hy))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hside_branch hlt2 h2_lt (Or.inr ⟨hbp2, hx2⟩) hy))))
  have hce_rep : ∀ {ℓi : Nat}, ℓi < uc.length → inBPlus G uc ℓi = false →
      Clause.Eqv (cClause G uc ℓi) (cClause G uc (repIdx uc ℓi)) ∧
      Clause.Eqv (eClause G uc ℓi) (eClause G uc (repIdx uc ℓi)) := by
    intro ℓi hi_lt hnf
    dsimp only [repIdx]
    cases hmb : maxBypasserIdx uc ℓi with
    | none => exact ⟨Clause.eqv_refl _, Clause.eqv_refl _⟩
    | some mb => exact c_e_clause_bypassed_eqv hs hdom hi_lt hnf hmb
  have hsplit_eq : ∀ {l : Lit} {k : Nat} (hk : k < uc.length),
      (l ∈ cClause G uc k ↔ ∃ z ∈ subGraphBFast G uc k, z < uc.length ∧
        (isBypassed uc k && (z == k)) = false ∧ l = npLit uc[z]!.1 uc[z]!.2) ∧
      (l ∈ eClause G uc k ↔ ∃ z ∈ subGraphBFast G uc k, z < uc.length ∧
        inBPlus G uc z = true ∧ (inB G uc k && (z == k)) = false ∧ l = nrLit uc[z]!.2) := by
    intro l k _
    refine ⟨?_, ?_⟩
    · dsimp only [cClause]; simp only [List.mem_map, List.mem_filter, List.mem_range,
        Bool.and_eq_true, Bool.not_eq_true', contains_true_iff_mem]
      exact ⟨fun ⟨z, ⟨hzr, hzs, hnot⟩, hzeq⟩ => ⟨z, hzs, hzr, hnot, hzeq.symm⟩,
        fun ⟨z, hzs, hzr, hnot, heq⟩ => ⟨z, ⟨hzr, hzs, hnot⟩, heq.symm⟩⟩
    · dsimp only [eClause]; simp only [List.mem_map, List.mem_filter, List.mem_range,
        Bool.and_eq_true, Bool.not_eq_true', contains_true_iff_mem]
      exact ⟨fun ⟨z, ⟨hzr, ⟨hzs, hzb⟩, hnot⟩, hzeq⟩ => ⟨z, hzs, hzr, hzb, hnot, hzeq.symm⟩,
        fun ⟨z, hzs, hzr, hzb, hnot, heq⟩ => ⟨z, ⟨hzr, ⟨hzs, hzb⟩, hnot⟩, heq.symm⟩⟩
  have hsub_to_c : ∀ {ℓi z : Nat}, ℓi < uc.length → inBPlus G uc ℓi = false → z ≠ ℓi →
      z ∈ subGraphBFast G uc ℓi → z < uc.length →
      npLit uc[z]!.1 uc[z]!.2 ∈ cClause G uc (repIdx uc ℓi) := by
    intro ℓi z hi_lt hnf hne hzS hz_lt
    exact (hce_rep hi_lt hnf).1 _ |>.mp ((hsplit_eq hi_lt).1.mpr
      ⟨z, hzS, hz_lt, by cases h : isBypassed uc ℓi <;> simp [hne], rfl⟩)
  have hsub_from_c : ∀ {ℓi : Nat} {l : Lit}, ℓ < ℓi → ℓi < uc.length → ℓi ∈ subGraphBFast G uc ℓ →
      l ∈ (if inBPlus G uc ℓi then [] else cClause G uc (repIdx uc ℓi)) →
      ∃ z ∈ subGraphBFast G uc ℓ, z < uc.length ∧ (isBypassed uc ℓ && (z == ℓ)) = false ∧
        l = npLit uc[z]!.1 uc[z]!.2 := by
    intro ℓi l hℓi hi_lt hmem hi
    by_cases hbp : inBPlus G uc ℓi = true
    · rw [ite_true_of hbp] at hi; simp at hi
    · have hnf : inBPlus G uc ℓi = false := by cases h : inBPlus G uc ℓi <;> simp_all
      rw [ite_false_of (by simp [hnf])] at hi
      obtain ⟨z, hz, hz_lt, _, rfl⟩ := (hsplit_eq hi_lt).1.mp (((hce_rep hi_lt hnf).1 l).mpr hi)
      exact ⟨z, hlift ℓi hℓi hi_lt hnf hmem z hz, hz_lt,
        by have := (subGraphBFast_lt hs hdom hi_lt hz).1; simp [show z ≠ ℓ by omega], rfl⟩
  have hsub_to_e : ∀ {ℓi z : Nat}, ℓi < uc.length → inBPlus G uc ℓi = false →
      z ∈ subGraphBFast G uc ℓi → z < uc.length → inBPlus G uc z = true →
      nrLit uc[z]!.2 ∈ eClause G uc (repIdx uc ℓi) := by
    intro ℓi z hi_lt hnf hzS hz_lt hzb
    have hniB : inB G uc ℓi = false := by dsimp only [inBPlus] at hnf; cases h : inB G uc ℓi <;> simp_all
    exact (hce_rep hi_lt hnf).2 _ |>.mp ((hsplit_eq hi_lt).2.mpr ⟨z, hzS, hz_lt, hzb, by simp [hniB], rfl⟩)
  have hsub_from_e : ∀ {ℓi : Nat} {l : Lit}, ℓ < ℓi → ℓi < uc.length → ℓi ∈ subGraphBFast G uc ℓ →
      l ∈ (if inBPlus G uc ℓi then [nrLit uc[ℓi]!.2] else eClause G uc (repIdx uc ℓi)) →
      ∃ z ∈ subGraphBFast G uc ℓ, z < uc.length ∧ inBPlus G uc z = true ∧
        (inB G uc ℓ && (z == ℓ)) = false ∧ l = nrLit uc[z]!.2 := by
    intro ℓi l hℓi hi_lt hmem hi
    by_cases hbp : inBPlus G uc ℓi = true
    · rw [ite_true_of hbp] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
      exact ⟨ℓi, hmem, hi_lt, hbp, by simp [hnotB], rfl⟩
    · have hnf : inBPlus G uc ℓi = false := by cases h : inBPlus G uc ℓi <;> simp_all
      rw [ite_false_of (by simp [hnf])] at hi
      obtain ⟨z, hz, hz_lt, hzb, _, rfl⟩ := (hsplit_eq hi_lt).2.mp (((hce_rep hi_lt hnf).2 l).mpr hi)
      exact ⟨z, hlift ℓi hℓi hi_lt hnf hmem z hz, hz_lt, hzb, by simp [hnotB], rfl⟩
  refine ⟨fun l => ?_, fun l => ?_⟩
  · rw [(hsplit_eq hℓ).1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨z, hzS, hz_lt, _, rfl⟩
      rcases hsplit z hzS with rfl | rfl | rfl | ⟨hnf, hz1⟩ | ⟨hnf, hz2⟩
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
      · by_cases h : z = ℓ1
        · subst h; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (by rw [ite_false_of (by simp [hnf])]; exact hsub_to_c h1_lt hnf h hz1 hz_lt))
      · by_cases h : z = ℓ2
        · subst h; exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
        · exact Or.inr (by rw [ite_false_of (by simp [hnf])]; exact hsub_to_c h2_lt hnf h hz2 hz_lt)
    · rintro (((rfl | rfl | rfl) | h1) | h2)
      · exact ⟨ℓ, subGraphBFast_self hℓ, hℓ, by simp [hnb], rfl⟩
      · exact ⟨ℓ1, hmem1, h1_lt, by simp [show ℓ1 ≠ ℓ by omega], rfl⟩
      · exact ⟨ℓ2, hmem2, h2_lt, by simp [show ℓ2 ≠ ℓ by omega], rfl⟩
      · exact hsub_from_c hlt1 h1_lt hmem1 h1
      · exact hsub_from_c hlt2 h2_lt hmem2 h2
  · rw [(hsplit_eq hℓ).2, List.mem_append]
    constructor
    · rintro ⟨z, hzS, hz_lt, hzb, _, rfl⟩
      rcases hsplit z hzS with rfl | rfl | rfl | ⟨hnf, hz1⟩ | ⟨hnf, hz2⟩
      · exfalso; dsimp only [inBPlus] at hzb; rw [hmb_ℓ, hnotB] at hzb; contradiction
      · by_cases hbp : bp1 = true
        · left; rw [ite_true_of hbp]; exact List.mem_cons_self ..
        · have hnf : bp1 = false := by cases h : bp1 <;> simp_all
          dsimp only [bp1] at hnf; rw [hnf] at hzb; contradiction
      · by_cases hbp : bp2 = true
        · right; rw [ite_true_of hbp]; exact List.mem_cons_self ..
        · have hnf : bp2 = false := by cases h : bp2 <;> simp_all
          dsimp only [bp2] at hnf; rw [hnf] at hzb; contradiction
      · left; rw [ite_false_of (by simp [hnf])]; exact hsub_to_e h1_lt hnf hz1 hz_lt hzb
      · right; rw [ite_false_of (by simp [hnf])]; exact hsub_to_e h2_lt hnf hz2 hz_lt hzb
    · rintro (h1 | h2)
      · exact hsub_from_e hlt1 h1_lt hmem1 h1
      · exact hsub_from_e hlt2 h2_lt hmem2 h2

/-- Non-membership of `nrLit uc[x]!.2` and `rLit uc[x]!.2` in `eClause`/`cClause`. -/
theorem lit_notin_c_e_self {G : StoneDAG} {uc : UClause} (hs : uc.IsSorted)
    (hdom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n) {s : Nat} (hs_lt : s < uc.length)
    (hnb : isBypassed uc s = false) (hnbp : inBPlus G uc s = false) :
    nrLit uc[s]!.2 ∉ eClause G uc s ∧
    ∀ k, rLit k ∉ cClause G uc s ++ eClause G uc s := by
  refine ⟨fun hm => ?_, fun k hm => ?_⟩
  · dsimp only [eClause] at hm
    rw [List.mem_map] at hm
    obtain ⟨x, hx, heq⟩ := hm
    have hxf := List.mem_filter.mp hx
    have hxl := List.mem_range.mp hxf.1
    simp only [Bool.and_eq_true, contains_true_iff_mem] at hxf
    have hx_le := (subGraphBFast_lt hs hdom hs_lt hxf.2.1.1).1
    have hx_ne : x ≠ s := fun heq_x => by subst heq_x; rw [hxf.2.1.2] at hnbp; contradiction
    have hst := nrLit_inj.mp heq
    exact nonBypassed_stone_ne_gt hnb hs_lt (by omega) hxl hst
  · rcases List.mem_append.mp hm with hc | he
    · dsimp only [cClause] at hc; rw [List.mem_map] at hc; obtain ⟨_, _, heq⟩ := hc
      simp [npLit, rLit] at heq
    · dsimp only [eClause] at he; rw [List.mem_map] at he; obtain ⟨_, _, heq⟩ := he
      simp [nrLit, rLit] at heq

private theorem inBPlus_ne_stone {G : StoneDAG} {uc : UClause} {x y : Nat}
    (hx_lt : x < uc.length) (hy_lt : y < uc.length)
    (hxbp : inBPlus G uc x = true) (hy_nb : isBypassed uc y = false)
    (hy_nbp : inBPlus G uc y = false) : uc[x]!.2 ≠ uc[y]!.2 := by
  intro heq
  rcases Nat.lt_trichotomy y x with hlt | rfl | hgt
  · exact nonBypassed_stone_ne_gt hy_nb hy_lt hlt hx_lt heq
  · rw [hxbp] at hy_nbp; contradiction
  · cases hmb : maxBypasserIdx uc x with
    | none => exact (maxBypasserIdx_none_iff hx_lt).mp hmb y hgt hy_lt heq.symm
    | some mb =>
      have hsp := mem_maxBypasserIdx hmb
      have hnb_mb := maxBypasser_not_bypassed hmb
      have hmeq : uc[mb]!.2 = uc[y]!.2 := hsp.2.2.1.trans heq
      rcases Nat.lt_trichotomy y mb with hy_mb | rfl | hmb_y
      · exact nonBypassed_stone_ne_gt hy_nb hy_lt hy_mb hsp.2.1 hmeq
      · have hnotB : inB G uc y = false := by
          dsimp only [inBPlus] at hy_nbp
          have hmbn : maxBypasserIdx uc y = none := by
            dsimp only [isBypassed] at hy_nb; cases h' : maxBypasserIdx uc y <;> simp_all
          rw [hmbn] at hy_nbp; dsimp only at hy_nbp; cases h : inB G uc y <;> simp_all
        have hx_notB : inB G uc x = false := by
          cases h : inB G uc x with
          | false => rfl
          | true => have := (inB_props h).2.1; simp [isBypassed, hmb] at this
        dsimp only [inBPlus] at hxbp; rw [hmb, hx_notB] at hxbp; dsimp only at hxbp
        rw [hnotB] at hxbp; contradiction
      · exact nonBypassed_stone_ne_gt hnb_mb hsp.2.1 hmb_y hy_lt hmeq.symm

/-- Correctness, regularity, and `O(N)` DAG-size bound for `buildSubGraphDAG` (`Lemma 4.13(a)`). -/
theorem buildSubGraphDAG_spec {G : StoneDAG} {m : Nat} {uc : UClause}
    (hs : uc.IsSorted) (h0 : uc ≠ [] → uc[0]!.1 = 1) (hmax : uc.maxDom ≤ G.n)
    (hst : ∀ p ∈ uc, 1 ≤ p.2 ∧ p.2 ≤ m)
    (hpred_mem : ∀ ℓ, ℓ < uc.length → isBypassed uc ℓ = false → inB G uc ℓ = false →
      findVertexIdx uc (G.pred1 uc[ℓ]!.1) ≠ none ∧ findVertexIdx uc (G.pred2 uc[ℓ]!.1) ≠ none) :
    let res := buildSubGraphDAG G uc
    res.1.length ≤ 3 * uc.length ∧
    DAGWellFormed res.1 ∧
    DAGValid (stoneClauses G m) [] res.1 ∧
    ∀ ℓ, ℓ < uc.length → inBPlus G uc ℓ = false →
      res.2 ℓ < res.1.length ∧
      Clause.Eqv (dagClause res.1 (res.2 ℓ)) (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) ∧
      dagHeight res.1 (res.2 ℓ) ≤ 2 * (uc.length - 1 - ℓ) ∧
      DAGIsRegularFrom res.1 (res.2 ℓ) [] ∧
      ∀ v ∈ dagResolvedVars res.1 (res.2 ℓ), ∃ x, repIdx uc ℓ < x ∧ x < uc.length ∧
        isBypassed uc x = false ∧ inBPlus G uc x = false ∧ v = (StoneVar.r uc[x]!.2).toNat := by
  have huc_dom : ∀ p ∈ uc, 1 ≤ p.1 ∧ p.1 ≤ G.n := fun p hp => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
    have hne : uc ≠ [] := by intro h; subst h; simp at hk
    rw [← hkeq, ← getElem!_pos uc k hk]
    have := UClause.idx_lt_vertex hs (fun _ => by rw [h0 hne]; exact Nat.le_refl 1) hk
    have := UClause.le_maxDom hs hk
    omega
  let Inv (s : Nat) (st : List DAGNode × (Nat → Nat)) : Prop :=
    st.1.length ≤ 3 * (uc.length - s) ∧
    DAGWellFormed st.1 ∧
    DAGValid (stoneClauses G m) [] st.1 ∧
    ∀ ℓ, s ≤ ℓ → ℓ < uc.length → inBPlus G uc ℓ = false →
      st.2 ℓ < st.1.length ∧
      Clause.Eqv (dagClause st.1 (st.2 ℓ)) (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) ∧
      dagHeight st.1 (st.2 ℓ) ≤ 2 * (uc.length - 1 - ℓ) ∧
      DAGIsRegularFrom st.1 (st.2 ℓ) [] ∧
      ∀ v ∈ dagResolvedVars st.1 (st.2 ℓ), ∃ x, repIdx uc ℓ < x ∧ x < uc.length ∧
        isBypassed uc x = false ∧ inBPlus G uc x = false ∧ v = (StoneVar.r uc[x]!.2).toNat
  have hstep : ∀ ℓ st, ℓ < uc.length → Inv (ℓ + 1) st → Inv ℓ (stepSubGraphDAG G uc ℓ st) := by
    intro ℓ ⟨D, idxOf⟩ hℓ ⟨hlen, hwfD, hvalD, hnodes⟩
    dsimp only at hlen hwfD hvalD hnodes
    dsimp only [stepSubGraphDAG]
    have hdec : (!(decide (ℓ < uc.length)) || inBPlus G uc ℓ) = inBPlus G uc ℓ := by simp [hℓ]
    rw [hdec]
    by_cases hnbp : inBPlus G uc ℓ = true
    · rw [ite_true_of hnbp]
      dsimp only [Inv]
      refine ⟨by omega, hwfD, hvalD, fun k hk hku hkn => ?_⟩
      by_cases hke : k = ℓ
      · subst hke; rw [hnbp] at hkn; contradiction
      · exact hnodes k (by omega) hku hkn
    · have hnbp_f : inBPlus G uc ℓ = false := by cases h : inBPlus G uc ℓ <;> simp_all
      rw [ite_false_of (by simp [hnbp_f])]
      cases hmb : maxBypasserIdx uc ℓ with
      | some mb =>
        dsimp only
        dsimp only [Inv]
        have hsp := mem_maxBypasserIdx hmb
        have hmb_nf : inBPlus G uc mb = false := (repIdx_props hℓ hnbp_f).2.2.2.1 |> fun h => by
          simpa [repIdx, hmb] using h
        have ih_mb := hnodes mb (by omega) hsp.2.1 hmb_nf
        have hce := c_e_clause_bypassed_eqv hs huc_dom hℓ hnbp_f hmb
        refine ⟨by have hlen' : D.length ≤ 3 * (uc.length - (ℓ + 1)) := hlen; omega,
          hwfD, hvalD, fun k hk hku hkn => ?_⟩
        by_cases hke : k = ℓ
        · subst hke; rw [ite_true_of rfl]
          have hrep_mb : repIdx uc k = mb := by dsimp only [repIdx]; rw [hmb]
          have hmb_le := (repIdx_props hsp.2.1 hmb_nf).1
          refine ⟨ih_mb.1, Clause.eqv_trans ih_mb.2.1 (fun l => ?_),
            by have hhm : dagHeight D (idxOf mb) ≤ 2 * (uc.length - 1 - mb) := ih_mb.2.2.1; omega,
            ih_mb.2.2.2.1,
            fun v hv => let ⟨x, hx1, hx2, hx3, hx4, hx5⟩ := ih_mb.2.2.2.2 v hv
            ⟨x, by rw [hrep_mb]; omega, hx2, hx3, hx4, hx5⟩⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ((hc | he) | hr)
            · exact Or.inl (Or.inl ((hce.1 l).mpr hc))
            · exact Or.inl (Or.inr ((hce.2 l).mpr he))
            · rw [hsp.2.2.1] at hr; exact Or.inr hr
          · rintro ((hc | he) | hr)
            · exact Or.inl (Or.inl ((hce.1 l).mp hc))
            · exact Or.inl (Or.inr ((hce.2 l).mp he))
            · rw [← hsp.2.2.1] at hr; exact Or.inr hr
        · rw [ite_false_of hke]; exact hnodes k (by omega) hku hkn
      | none =>
        dsimp only
        have hnb : isBypassed uc ℓ = false := by dsimp only [isBypassed]; rw [hmb]; rfl
        have hnotB : inB G uc ℓ = false := by
          dsimp only [inBPlus] at hnbp_f; cases h : inB G uc ℓ <;> simp_all
        have hrep_eq : repIdx uc ℓ = ℓ := by dsimp only [repIdx]; rw [hmb]
        have hne_u : uc ≠ [] := by intro h; subst h; simp at hℓ
        have ⟨hne1, hne2⟩ := hpred_mem ℓ hℓ hnb hnotB
        obtain ⟨ℓ1, hf1⟩ : ∃ a, findVertexIdx uc (G.pred1 uc[ℓ]!.1) = some a := by
          cases h : findVertexIdx uc (G.pred1 uc[ℓ]!.1) with | none => contradiction | some a => exact ⟨a, rfl⟩
        obtain ⟨ℓ2, hf2⟩ : ∃ b, findVertexIdx uc (G.pred2 uc[ℓ]!.1) = some b := by
          cases h : findVertexIdx uc (G.pred2 uc[ℓ]!.1) with | none => contradiction | some b => exact ⟨b, rfl⟩
        have h1_sp := findVertexIdx_spec hf1
        have h2_sp := findVertexIdx_spec hf2
        have hℓ_dom := huc_dom uc[ℓ]! (by rw [getElem!_pos uc ℓ hℓ]; exact List.getElem_mem hℓ)
        have hGsp := G.pred_spec uc[ℓ]!.1 hℓ_dom.1 hℓ_dom.2
        have h1_gt : ℓ < ℓ1 := by
          rcases Nat.lt_trichotomy ℓ ℓ1 with h | rfl | h
          · exact h
          · have := h1_sp.2; have := hGsp; omega
          · have := hs ℓ1 ℓ h hℓ; rw [h1_sp.2] at this; omega
        have h2_gt : ℓ < ℓ2 := by
          rcases Nat.lt_trichotomy ℓ ℓ2 with h | rfl | h
          · exact h
          · have := h2_sp.2; have := hGsp; omega
          · have := hs ℓ2 ℓ h hℓ; rw [h2_sp.2] at this; omega
        have hℓ1_eq : (findVertexIdx uc (G.pred1 uc[ℓ]!.1)).getD 0 = ℓ1 := by rw [hf1]; rfl
        have hℓ2_eq : (findVertexIdx uc (G.pred2 uc[ℓ]!.1)).getD 0 = ℓ2 := by rw [hf2]; rfl
        have hsplit := subGraphB_nonbypassed_split hs huc_dom hℓ hnb hnotB hf1 hf2
        have hstℓ := hst uc[ℓ]! (by rw [getElem!_pos uc ℓ hℓ]; exact List.getElem_mem hℓ)
        have hst1 := hst uc[ℓ1]! (by rw [getElem!_pos uc ℓ1 h1_sp.1]; exact List.getElem_mem h1_sp.1)
        have hst2 := hst uc[ℓ2]! (by rw [getElem!_pos uc ℓ2 h2_sp.1]; exact List.getElem_mem h2_sp.1)
        let axClause := stoneIndClause G uc[ℓ]!.1 uc[ℓ1]!.2 uc[ℓ2]!.2 uc[ℓ]!.2
        have hj1_ne_j : uc[ℓ1]!.2 ≠ uc[ℓ]!.2 := nonBypassed_stone_ne_gt hnb hℓ h1_gt h1_sp.1
        have hj2_ne_j : uc[ℓ2]!.2 ≠ uc[ℓ]!.2 := nonBypassed_stone_ne_gt hnb hℓ h2_gt h2_sp.1
        have hax_mem : axClause ∈ stoneClauses G m :=
          stoneIndClause_mem hℓ_dom.1 hℓ_dom.2 hst1.1 hst1.2 hst2.1 hst2.2 hstℓ.1 hstℓ.2
            hj1_ne_j.symm hj2_ne_j.symm
        have hax_lits : npLit uc[ℓ]!.1 uc[ℓ]!.2 ∈ axClause ∧ npLit uc[ℓ1]!.1 uc[ℓ1]!.2 ∈ axClause ∧
            npLit uc[ℓ2]!.1 uc[ℓ2]!.2 ∈ axClause ∧ rLit uc[ℓ]!.2 ∈ axClause :=
          ⟨by dsimp only [axClause, stoneIndClause]; simp,
           by dsimp only [axClause, stoneIndClause]; rw [List.mem_cons]
              exact Or.inl (congrArg (fun k => npLit k uc[ℓ1]!.2) h1_sp.2),
           by dsimp only [axClause, stoneIndClause]; simp only [List.mem_cons]
              exact Or.inr (Or.inr (Or.inl (congrArg (fun k => npLit k uc[ℓ2]!.2) h2_sp.2))),
           by dsimp only [axClause, stoneIndClause]; simp⟩
        let bp1 := inBPlus G uc ℓ1
        let bp2 := inBPlus G uc ℓ2
        have hlift_node : ∀ (suf : List DAGNode) (f : Nat → Nat),
            suf.length ≤ 3 →
            (∀ (k : Nat) (hk : k < suf.length), match suf[k] with
              | .node _ _ l r => l < D.length + k ∧ r < D.length + k | _ => True) →
            (∀ (k : Nat) (hk : k < suf.length), match suf[k] with
              | .axiomLeaf c => ∃ g ∈ stoneClauses G m, Clause.Eqv c g
              | .lemmaLeaf c => (∃ g ∈ stoneClauses G m, Clause.Eqv c g) ∨
                  ∃ d ∈ ([] : List Clause), Clause.Eqv c d
              | .node piv c l r => ValidRule .strict piv (dagClause (D ++ suf) l)
                  (dagClause (D ++ suf) r) c) →
            f ℓ < D.length + suf.length →
            Clause.Eqv (dagClause (D ++ suf) (f ℓ))
              (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) →
            dagHeight (D ++ suf) (f ℓ) ≤ 2 * (uc.length - 1 - ℓ) →
            DAGIsRegularFrom (D ++ suf) (f ℓ) [] →
            (∀ v ∈ dagResolvedVars (D ++ suf) (f ℓ), ∃ x, repIdx uc ℓ < x ∧ x < uc.length ∧
              isBypassed uc x = false ∧ inBPlus G uc x = false ∧ v = (StoneVar.r uc[x]!.2).toNat) →
            (∀ k, k ≠ ℓ → f k = idxOf k) →
            Inv ℓ (D ++ suf, f) := by
          intro suf f hsl hwf_s hval_s hlt_f hcl_f hh_f hreg_f hrv_f hfk
          dsimp only [Inv]
          have hwf' := dagWellFormed_mono_append D suf hwfD hwf_s
          refine ⟨by rw [List.length_append]; omega, hwf', fun u hu => ?_, fun k hk hku hkn => ?_⟩
          · rw [List.length_append] at hu
            by_cases huD : u < D.length
            · rw [List.getElem_append_left huD]
              have hvu := hvalD u huD
              cases hn : D[u] with
              | axiomLeaf _ => rw [hn] at hvu; exact hvu
              | lemmaLeaf _ => rw [hn] at hvu; exact hvu
              | node piv c l r =>
                have hlt_u := hwfD u huD; rw [hn] at hlt_u hvu
                dsimp only
                rw [(dagCompile_props_append hwfD (by omega : l < D.length)).1,
                  (dagCompile_props_append hwfD (by omega : r < D.length)).1]
                exact hvu
            · have hku : u - D.length < suf.length := by omega
              rw [List.getElem_append_right (by omega : D.length ≤ u)]
              exact hval_s (u - D.length) hku
          · by_cases hke : k = ℓ
            · subst hke; exact ⟨by rw [List.length_append]; exact hlt_f, hcl_f, hh_f, hreg_f, hrv_f⟩
            · rw [hfk k hke]
              have ihk := hnodes k (by omega) hku hkn
              have hp := dagCompile_props_append hwfD ihk.1 (suf := suf)
              refine ⟨by rw [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
              · rw [hp.1]; exact ihk.2.1
              · rw [hp.2.1]; exact ihk.2.2.1
              · exact (hp.2.2.2 []).mpr ihk.2.2.2.1
              · rw [hp.2.2.1]; exact ihk.2.2.2.2
        have hsingle_ok : ∀ (s : Nat), ℓ < s → s < uc.length →
            isBypassed uc s = false → inBPlus G uc s = false →
            ValidRule .strict (nrLit uc[s]!.2) axClause (dagClause D (idxOf s))
              (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) →
            Inv ℓ (D ++ [DAGNode.axiomLeaf axClause, DAGNode.node (nrLit uc[s]!.2)
                (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) D.length (idxOf s)],
              fun x => if x = ℓ then D.length + 1 else idxOf x) := by
          intro s hs_gt hs_lt hs_nb hs_nbp hrule
          have ihs := hnodes s (by omega) hs_lt hs_nbp
          let n1 := DAGNode.node (nrLit uc[s]!.2)
            (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) D.length (idxOf s)
          let suf := [DAGNode.axiomLeaf axClause, n1]
          have hsuf_wf : ∀ (k : Nat) (hk : k < suf.length), match suf[k] with
              | .node _ _ l r => l < D.length + k ∧ r < D.length + k | _ => True := by
            intro k hk; by_cases hk0 : k = 0
            · subst hk0; trivial
            · have hk1 : k = 1 := by simp [suf] at hk; omega
              subst hk1; change D.length < D.length + 1 ∧ idxOf s < D.length + 1
              have := ihs.1; omega
          have hap := dagCompile_props_append hwfD ihs.1 (suf := suf)
          have hax_eq : dagClause (D ++ suf) D.length = axClause := by
            dsimp only [dagClause]; rw [dite_eq_left (by simp [suf]),
              List.getElem_append_right (Nat.le_refl _)]; simp [suf, DAGNode.clause]
          apply hlift_node suf (fun x => if x = ℓ then D.length + 1 else idxOf x) (by simp [suf]) hsuf_wf
            (fun k hk => by
              by_cases hk0 : k = 0
              · subst hk0; exact ⟨axClause, hax_mem, Clause.eqv_refl _⟩
              · have hk1 : k = 1 := by simp [suf] at hk; omega
                subst hk1
                change ValidRule .strict (nrLit uc[s]!.2) (dagClause (D ++ suf) D.length)
                  (dagClause (D ++ suf) (idxOf s)) (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2])
                rw [hax_eq, hap.1]; exact hrule)
            (by simp [suf]) _ _ _ _ (fun k hk => by simp [hk])
          · dsimp only [dagClause]; rw [ite_true_of rfl, dite_eq_left (by simp [suf]),
              List.getElem_append_right (by omega : D.length ≤ D.length + 1)]
            simp [Nat.add_sub_cancel_left, suf, n1, DAGNode.clause, Clause.eqv_refl]
          · unfold dagHeight; rw [ite_true_of rfl, dite_eq_left (by simp [suf]),
              List.getElem_append_right (by omega : D.length ≤ D.length + 1)]
            simp only [Nat.add_sub_cancel_left, suf, List.getElem_cons_succ, List.getElem_cons_zero, n1]
            rw [dite_eq_left (by have hlt := ihs.1; omega)]
            have hhax : dagHeight (D ++ suf) D.length = 0 := by
              unfold dagHeight; rw [dite_eq_left (by simp [suf]),
                List.getElem_append_right (Nat.le_refl _)]; simp [suf]
            rw [hhax, hap.2.1]; have := ihs.2.2.1; omega
          · unfold DAGIsRegularFrom; rw [ite_true_of rfl, dite_eq_left (by simp [suf]),
              List.getElem_append_right (by omega : D.length ≤ D.length + 1)]
            simp only [Nat.add_sub_cancel_left, suf, List.getElem_cons_succ, List.getElem_cons_zero, n1]
            rw [dite_eq_left (by have hlt := ihs.1; omega)]
            refine ⟨by simp, by unfold DAGIsRegularFrom; rw [dite_eq_left (by simp),
                List.getElem_append_right (Nat.le_refl _)]; simp, ?_⟩
            apply dagIsRegularFrom_of_disjoint (dagWellFormed_mono_append D _ hwfD hsuf_wf) _
              ((hap.2.2.2 []).mpr ihs.2.2.2.1)
            intro v hv hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
            rw [hap.2.2.1] at hv
            obtain ⟨x, hx1, hx2, _, _, heqv⟩ := ihs.2.2.2.2 _ hv
            have := (repIdx_props hs_lt hs_nbp).1
            exact nonBypassed_stone_ne_gt hs_nb hs_lt (by omega) hx2
              (StoneVar.r.inj (StoneVar.toNat_inj heqv.symm))
          · intro v hv
            unfold dagResolvedVars at hv
            rw [ite_true_of rfl, dite_eq_left (by simp [suf]),
              List.getElem_append_right (by omega : D.length ≤ D.length + 1)] at hv
            simp only [Nat.add_sub_cancel_left, suf, List.getElem_cons_succ, List.getElem_cons_zero, n1] at hv
            rw [dite_eq_left (by have hlt := ihs.1; omega)] at hv
            rcases List.mem_cons.mp hv with rfl | hrest
            · exact ⟨s, by rw [hrep_eq]; exact hs_gt, hs_lt, hs_nb, hs_nbp, rfl⟩
            · rcases List.mem_append.mp hrest with haxv | h1v
              · unfold dagResolvedVars at haxv; rw [dite_eq_left (by simp),
                  List.getElem_append_right (Nat.le_refl _)] at haxv; simp at haxv
              · rw [hap.2.2.1] at h1v
                obtain ⟨x, hx1, hx2, hx3, hx4, rfl⟩ := ihs.2.2.2.2 v h1v
                have := (repIdx_props hs_lt hs_nbp).1
                exact ⟨x, by rw [hrep_eq]; omega, hx2, hx3, hx4, rfl⟩
        rw [hℓ1_eq, hℓ2_eq]
        by_cases h2 : (bp1 && bp2) = true
        · rw [ite_true_of h2]
          simp only [Bool.and_eq_true] at h2
          apply hlift_node [DAGNode.axiomLeaf axClause] (fun x => if x = ℓ then D.length else idxOf x)
            (by simp) (fun k hk => by simp at hk; subst hk; trivial)
            (fun k hk => by simp at hk; subst hk; exact ⟨axClause, hax_mem, Clause.eqv_refl _⟩)
            (by simp) _ (by unfold dagHeight; simp) (by unfold DAGIsRegularFrom; simp)
            (fun v hv => by unfold dagResolvedVars at hv; simp at hv)
            (fun k hk => by simp [hk])
          dsimp only [dagClause]; rw [ite_true_of rfl, dite_eq_left (by simp),
            List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero, DAGNode.clause]
          intro l
          dsimp only [axClause, stoneIndClause]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          have hce_l := hsplit.1 l
          have hee_l := hsplit.2 l
          rw [ite_true_of h2.1, ite_true_of h2.2] at hce_l hee_l
          simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hce_l hee_l
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact Or.inl (Or.inl ((hce_l).mpr (Or.inr (Or.inl (congrArg (fun k => npLit k uc[ℓ1]!.2) h1_sp.2.symm)))))
            · exact Or.inl (Or.inr ((hee_l).mpr (Or.inl rfl)))
            · exact Or.inl (Or.inl ((hce_l).mpr (Or.inr (Or.inr (congrArg (fun k => npLit k uc[ℓ2]!.2) h2_sp.2.symm)))))
            · exact Or.inl (Or.inr ((hee_l).mpr (Or.inr rfl)))
            · exact Or.inl (Or.inl ((hce_l).mpr (Or.inl rfl)))
            · exact Or.inr rfl
          · rintro ((hc | he) | rfl)
            · rcases hce_l.mp hc with rfl | rfl | rfl
              · simp
              · rw [h1_sp.2]; simp
              · rw [h2_sp.2]; simp
            · rcases hee_l.mp he with rfl | rfl <;> simp
            · simp
        · rw [ite_false_of h2]
          by_cases h3 : (!bp1 && !bp2) = true
          · rw [ite_true_of h3]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
            let s1 := repIdx uc ℓ1
            let s2 := repIdx uc ℓ2
            have hs1_p := repIdx_props h1_sp.1 h3.1
            have hs2_p := repIdx_props h2_sp.1 h3.2
            have ih1 := hnodes s1 (by omega) hs1_p.2.1 hs1_p.2.2.2.1
            have ih2 := hnodes s2 (by omega) hs2_p.2.1 hs2_p.2.2.2.1
            have hns1 := lit_notin_c_e_self hs huc_dom hs1_p.2.1 hs1_p.2.2.1 hs1_p.2.2.2.1
            have hns2 := lit_notin_c_e_self hs huc_dom hs2_p.2.1 hs2_p.2.2.1 hs2_p.2.2.2.1
            by_cases hs12 : (s1 == s2) = true
            · rw [ite_true_of hs12]
              have hs_eq : s1 = s2 := by simpa using hs12
              have hst12_eq : uc[ℓ1]!.2 = uc[s1]!.2 := hs1_p.2.2.2.2.symm
              have hst22_eq : uc[ℓ2]!.2 = uc[s1]!.2 := by
                have h := hs2_p.2.2.2.2; change uc[s2]!.2 = uc[ℓ2]!.2 at h; rw [← h, ← hs_eq]
              have hrule1 : ValidRule .strict (nrLit uc[s1]!.2) axClause (dagClause D (idxOf s1))
                  (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) := by
                refine ⟨?_, ?_, ?_, (ih1.2.1 _).mpr (by simp), fun l => ?_⟩
                · rw [nrLit_neg]; dsimp only [axClause, stoneIndClause]
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  rintro (h | h | h | h | h | h) <;> try (simp [rLit, npLit, nrLit] at h; done)
                  exact hj1_ne_j (by rw [hst12_eq, rLit_inj.mp h])
                · intro hm
                  rcases List.mem_append.mp ((ih1.2.1 _).mp hm) with hc | hr
                  · rcases List.mem_append.mp hc with hc' | he'
                    · dsimp only [cClause] at hc'; rw [List.mem_map] at hc'
                      obtain ⟨_, _, heq⟩ := hc'; simp [npLit, nrLit] at heq
                    · exact hns1.1 he'
                  · simp at hr
                · dsimp only [axClause, stoneIndClause]; rw [hst12_eq]; simp
                · rw [mem_resolventList_iff]
                  have hce_l := hsplit.1 l; have hee_l := hsplit.2 l
                  rw [ite_false_of (fun h => Bool.false_ne_true (h3.1.symm.trans h)),
                    ite_false_of (fun h => Bool.false_ne_true (h3.2.symm.trans h))] at hce_l hee_l
                  have hb_eqv := ih1.2.1 l
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hce_l hee_l hb_eqv ⊢
                  constructor
                  · rintro ((hc | he) | rfl)
                    · rcases hce_l.mp hc with ((rfl | rfl | rfl) | hc1) | hc2
                      · left; exact ⟨hax_lits.1, by simp [npLit, nrLit]⟩
                      · left; exact ⟨hax_lits.2.1, by simp [npLit, nrLit]⟩
                      · left; exact ⟨hax_lits.2.2.1, by simp [npLit, nrLit]⟩
                      · right; exact ⟨hb_eqv.mpr (Or.inl (Or.inl hc1)), fun h =>
                          hns1.2 uc[s1]!.2 (List.mem_append_left _ (by rw [nrLit_neg] at h; exact h ▸ hc1))⟩
                      · right; change l ∈ cClause G uc s2 at hc2; rw [← hs_eq] at hc2
                        exact ⟨hb_eqv.mpr (Or.inl (Or.inl hc2)), fun h =>
                          hns1.2 uc[s1]!.2 (List.mem_append_left _ (by rw [nrLit_neg] at h; exact h ▸ hc2))⟩
                    · right; rcases hee_l.mp he with he1 | he2
                      · exact ⟨hb_eqv.mpr (Or.inl (Or.inr he1)), fun h =>
                          hns1.2 uc[s1]!.2 (List.mem_append_right _ (by rw [nrLit_neg] at h; exact h ▸ he1))⟩
                      · change l ∈ eClause G uc s2 at he2; rw [← hs_eq] at he2
                        exact ⟨hb_eqv.mpr (Or.inl (Or.inr he2)), fun h =>
                          hns1.2 uc[s1]!.2 (List.mem_append_right _ (by rw [nrLit_neg] at h; exact h ▸ he2))⟩
                    · left; exact ⟨hax_lits.2.2.2, by simp [rLit, nrLit]⟩
                  · rintro (⟨hlA, hneA⟩ | ⟨hlB, hneB⟩)
                    · dsimp only [axClause, stoneIndClause] at hlA
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlA
                      rcases hlA with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inl (Or.inr
                          (Or.inl (congrArg (fun k => npLit k uc[ℓ1]!.2) h1_sp.2.symm)))))))
                      · rw [hst12_eq] at hneA; exact absurd rfl hneA
                      · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inl (Or.inr
                          (Or.inr (congrArg (fun k => npLit k uc[ℓ2]!.2) h2_sp.2.symm)))))))
                      · rw [hst22_eq] at hneA; exact absurd rfl hneA
                      · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inl (Or.inl rfl)))))
                      · exact Or.inr rfl
                    · rcases hb_eqv.mp hlB with (hc | he) | rfl
                      · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inr hc))))
                      · exact Or.inl (Or.inr (hee_l.mpr (Or.inl he)))
                      · exact absurd rfl hneB
              exact hsingle_ok s1 (by omega) hs1_p.2.1 hs1_p.2.2.1 hs1_p.2.2.2.1 hrule1
            · rw [ite_false_of hs12]
              have hs_ne : s1 ≠ s2 := fun h => hs12 (by simp [h])
              let a := if s1 < s2 then s1 else s2
              let b := if s1 < s2 then s2 else s1
              have hab : a < b := by dsimp only [a, b]; by_cases h : s1 < s2 <;> simp [h] <;> omega
              have ha_p : ℓ < a ∧ a < uc.length ∧ isBypassed uc a = false ∧ inBPlus G uc a = false ∧
                  (a = s1 ∨ a = s2) := by
                dsimp only [a]; by_cases h : s1 < s2
                · rw [ite_true_of h]; exact ⟨by omega, hs1_p.2.1, hs1_p.2.2.1, hs1_p.2.2.2.1, Or.inl rfl⟩
                · rw [ite_false_of h]; exact ⟨by omega, hs2_p.2.1, hs2_p.2.2.1, hs2_p.2.2.2.1, Or.inr rfl⟩
              have hb_p : ℓ < b ∧ b < uc.length ∧ isBypassed uc b = false ∧ inBPlus G uc b = false ∧
                  (b = s1 ∨ b = s2) := by
                dsimp only [b]; by_cases h : s1 < s2
                · rw [ite_true_of h]; exact ⟨by omega, hs2_p.2.1, hs2_p.2.2.1, hs2_p.2.2.2.1, Or.inr rfl⟩
                · rw [ite_false_of h]; exact ⟨by omega, hs1_p.2.1, hs1_p.2.2.1, hs1_p.2.2.2.1, Or.inl rfl⟩
              have iha := hnodes a (by omega) ha_p.2.1 ha_p.2.2.2.1
              have ihb := hnodes b (by omega) hb_p.2.1 hb_p.2.2.2.1
              have hnsa := lit_notin_c_e_self hs huc_dom ha_p.2.1 ha_p.2.2.1 ha_p.2.2.2.1
              have hnsb := lit_notin_c_e_self hs huc_dom hb_p.2.1 hb_p.2.2.1 hb_p.2.2.2.1
              have hjab_ne : uc[b]!.2 ≠ uc[a]!.2 := nonBypassed_stone_ne_gt ha_p.2.2.1 ha_p.2.1 hab hb_p.2.1
              have hja_eq : nrLit uc[a]!.2 ∈ axClause ∧ uc[a]!.2 ≠ uc[ℓ]!.2 := by
                rcases ha_p.2.2.2.2 with ha1 | ha2
                · rw [ha1, hs1_p.2.2.2.2]; exact ⟨by dsimp only [axClause, stoneIndClause]; simp, hj1_ne_j⟩
                · rw [ha2, hs2_p.2.2.2.2]; exact ⟨by dsimp only [axClause, stoneIndClause]; simp, hj2_ne_j⟩
              have hjb_eq : nrLit uc[b]!.2 ∈ axClause ∧ uc[b]!.2 ≠ uc[ℓ]!.2 := by
                rcases hb_p.2.2.2.2 with hb1 | hb2
                · rw [hb1, hs1_p.2.2.2.2]; exact ⟨by dsimp only [axClause, stoneIndClause]; simp, hj1_ne_j⟩
                · rw [hb2, hs2_p.2.2.2.2]; exact ⟨by dsimp only [axClause, stoneIndClause]; simp, hj2_ne_j⟩
              let midC := resolventList (nrLit uc[b]!.2) axClause (dagClause D (idxOf b))
              let n1 := DAGNode.node (nrLit uc[b]!.2) midC D.length (idxOf b)
              let n2 := DAGNode.node (nrLit uc[a]!.2)
                (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) (D.length + 1) (idxOf a)
              let suf := [DAGNode.axiomLeaf axClause, n1, n2]
              have hsuf_wf : ∀ (k : Nat) (hk : k < suf.length), match suf[k] with
                  | .node _ _ l r => l < D.length + k ∧ r < D.length + k | _ => True := by
                intro k hk
                by_cases hk0 : k = 0
                · subst hk0; trivial
                · by_cases hk1 : k = 1
                  · subst hk1
                    change D.length < D.length + 1 ∧ idxOf b < D.length + 1
                    have hlt_b : idxOf b < D.length := ihb.1; omega
                  · have hk2 : k = 2 := by simp [suf] at hk; omega
                    subst hk2
                    change D.length + 1 < D.length + 2 ∧ idxOf a < D.length + 2
                    have hlt_a : idxOf a < D.length := iha.1; omega
              have hapa := dagCompile_props_append hwfD iha.1 (suf := suf)
              have hapb := dagCompile_props_append hwfD ihb.1 (suf := suf)
              have hax_eq : dagClause (D ++ suf) D.length = axClause := by
                dsimp only [dagClause]; rw [dite_eq_left (by simp [suf]),
                  List.getElem_append_right (Nat.le_refl _)]; simp [suf, DAGNode.clause]
              have hn1_eq : dagClause (D ++ suf) (D.length + 1) = midC := by
                dsimp only [dagClause]; rw [dite_eq_left (by simp [suf]),
                  List.getElem_append_right (by omega : D.length ≤ D.length + 1)]; simp [suf, n1, DAGNode.clause]
              have hrule_b : ValidRule .strict (nrLit uc[b]!.2) axClause (dagClause D (idxOf b)) midC := by
                refine ⟨?_, ?_, hjb_eq.1, (ihb.2.1 _).mpr (by simp), Clause.eqv_refl _⟩
                · rw [nrLit_neg]; dsimp only [axClause, stoneIndClause]
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  rintro (h | h | h | h | h | h) <;> try (simp [rLit, npLit, nrLit] at h; done)
                  exact hjb_eq.2 (rLit_inj.mp h)
                · intro hm
                  rcases List.mem_append.mp ((ihb.2.1 _).mp hm) with hc | hr
                  · rcases List.mem_append.mp hc with hc' | he'
                    · dsimp only [cClause] at hc'; rw [List.mem_map] at hc'
                      obtain ⟨_, _, heq⟩ := hc'; simp [npLit, nrLit] at heq
                    · exact hnsb.1 he'
                  · simp at hr
              have hnot_ab_e : nrLit uc[a]!.2 ∉ eClause G uc b := by
                intro hm
                dsimp only [eClause] at hm; rw [List.mem_map] at hm
                obtain ⟨x, hx, heq⟩ := hm
                have hxf := List.mem_filter.mp hx
                have hxl := List.mem_range.mp hxf.1
                simp only [Bool.and_eq_true, contains_true_iff_mem] at hxf
                have hx_ge := (subGraphBFast_lt hs huc_dom hb_p.2.1 hxf.2.1.1).1
                exact nonBypassed_stone_ne_gt ha_p.2.2.1 ha_p.2.1 (by omega) hxl (nrLit_inj.mp heq)
              have hrule_a : ValidRule .strict (nrLit uc[a]!.2) midC (dagClause D (idxOf a))
                  (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) := by
                refine ⟨?_, ?_, (mem_resolventList_iff.mpr (Or.inl ⟨hja_eq.1, fun h => hjab_ne (nrLit_inj.mp h).symm⟩)),
                  (iha.2.1 _).mpr (by simp), fun l => ?_⟩
                · rw [nrLit_neg]; intro hm
                  rcases mem_resolventList_iff.mp hm with ⟨hlA, _⟩ | ⟨hlB, _⟩
                  · dsimp only [axClause, stoneIndClause] at hlA
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlA
                    rcases hlA with h | h | h | h | h | h <;> try (simp [rLit, npLit, nrLit] at h; done)
                    exact hja_eq.2 (rLit_inj.mp h)
                  · rcases List.mem_append.mp ((ihb.2.1 _).mp hlB) with hc | hr
                    · exact hnsb.2 uc[a]!.2 hc
                    · rw [List.mem_singleton] at hr; exact hjab_ne (rLit_inj.mp hr).symm
                · intro hm
                  rcases List.mem_append.mp ((iha.2.1 _).mp hm) with hc | hr
                  · rcases List.mem_append.mp hc with hc' | he'
                    · dsimp only [cClause] at hc'; rw [List.mem_map] at hc'
                      obtain ⟨_, _, heq⟩ := hc'; simp [npLit, nrLit] at heq
                    · exact hnsa.1 he'
                  · simp at hr
                · rw [mem_resolventList_iff]
                  have hce_l := hsplit.1 l; have hee_l := hsplit.2 l
                  rw [ite_false_of (fun h => Bool.false_ne_true (h3.1.symm.trans h)),
                    ite_false_of (fun h => Bool.false_ne_true (h3.2.symm.trans h))] at hce_l hee_l
                  have hca_eqv := iha.2.1 l; have hcb_eqv := ihb.2.1 l
                  have hnr_not_c : ∀ {k j : Nat}, nrLit j ∉ cClause G uc k := by
                    intro k j hm; dsimp only [cClause] at hm; rw [List.mem_map] at hm
                    obtain ⟨_, _, heq⟩ := hm; simp [npLit, nrLit] at heq
                  have hc_ab : ∀ x, (x ∈ cClause G uc s1 ∨ x ∈ cClause G uc s2) ↔
                      (x ∈ cClause G uc b ∨ x ∈ cClause G uc a) := fun x => by
                    by_cases h : s1 < s2 <;> simp [a, b, h, or_comm]
                  have he_ab : ∀ x, (x ∈ eClause G uc s1 ∨ x ∈ eClause G uc s2) ↔
                      (x ∈ eClause G uc b ∨ x ∈ eClause G uc a) := fun x => by
                    by_cases h : s1 < s2 <;> simp [a, b, h, or_comm]
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                    at hce_l hee_l hca_eqv hcb_eqv ⊢
                  constructor
                  · rintro ((hc | he) | rfl)
                    · rcases hce_l.mp hc with ((rfl | rfl | rfl) | hc1) | hc2
                      · left; exact ⟨mem_resolventList_iff.mpr (Or.inl ⟨hax_lits.1,
                          by simp [npLit, nrLit]⟩), by simp [npLit, nrLit]⟩
                      · left; exact ⟨mem_resolventList_iff.mpr (Or.inl ⟨hax_lits.2.1,
                          by simp [npLit, nrLit]⟩), by simp [npLit, nrLit]⟩
                      · left; exact ⟨mem_resolventList_iff.mpr (Or.inl ⟨hax_lits.2.2.1,
                          by simp [npLit, nrLit]⟩), by simp [npLit, nrLit]⟩
                      · rcases (hc_ab l).mp (Or.inl hc1) with hcb | hca
                        · left; exact ⟨mem_resolventList_iff.mpr (Or.inr ⟨hcb_eqv.mpr (Or.inl (Or.inl hcb)),
                            fun h => hnsb.2 uc[b]!.2 (List.mem_append_left _ (by rw [nrLit_neg] at h; exact h ▸ hcb))⟩),
                            fun h => hnr_not_c (h ▸ hcb)⟩
                        · right; exact ⟨hca_eqv.mpr (Or.inl (Or.inl hca)), fun h =>
                            hnsa.2 uc[a]!.2 (List.mem_append_left _ (by rw [nrLit_neg] at h; exact h ▸ hca))⟩
                      · rcases (hc_ab l).mp (Or.inr hc2) with hcb | hca
                        · left; exact ⟨mem_resolventList_iff.mpr (Or.inr ⟨hcb_eqv.mpr (Or.inl (Or.inl hcb)),
                            fun h => hnsb.2 uc[b]!.2 (List.mem_append_left _ (by rw [nrLit_neg] at h; exact h ▸ hcb))⟩),
                            fun h => hnr_not_c (h ▸ hcb)⟩
                        · right; exact ⟨hca_eqv.mpr (Or.inl (Or.inl hca)), fun h =>
                            hnsa.2 uc[a]!.2 (List.mem_append_left _ (by rw [nrLit_neg] at h; exact h ▸ hca))⟩
                    · rcases (he_ab l).mp (hee_l.mp he) with heb | hea
                      · left; exact ⟨mem_resolventList_iff.mpr (Or.inr ⟨hcb_eqv.mpr (Or.inl (Or.inr heb)),
                          fun h => hnsb.2 uc[b]!.2 (List.mem_append_right _ (by rw [nrLit_neg] at h; exact h ▸ heb))⟩),
                          fun h => hnot_ab_e (h ▸ heb)⟩
                      · right; exact ⟨hca_eqv.mpr (Or.inl (Or.inr hea)), fun h =>
                          hnsa.2 uc[a]!.2 (List.mem_append_right _ (by rw [nrLit_neg] at h; exact h ▸ hea))⟩
                    · left; exact ⟨mem_resolventList_iff.mpr (Or.inl ⟨hax_lits.2.2.2,
                        by simp [rLit, nrLit]⟩), by simp [rLit, nrLit]⟩
                  · rintro (⟨hlM, hneM⟩ | ⟨hlA, hneA⟩)
                    · rcases mem_resolventList_iff.mp hlM with ⟨hlAx, hneAx⟩ | ⟨hlB, hneB⟩
                      · dsimp only [axClause, stoneIndClause] at hlAx
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlAx
                        rcases hlAx with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inl (Or.inr
                            (Or.inl (congrArg (fun k => npLit k uc[ℓ1]!.2) h1_sp.2.symm)))))))
                        · rw [← hs1_p.2.2.2.2] at hneM hneAx
                          by_cases hlt_s : s1 < s2
                          · have haeq : a = s1 := by simp [a, hlt_s]
                            rw [haeq] at hneM; exact absurd rfl hneM
                          · have hbeq : b = s1 := by simp [b, hlt_s]
                            rw [hbeq] at hneAx; exact absurd rfl hneAx
                        · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inl (Or.inr
                            (Or.inr (congrArg (fun k => npLit k uc[ℓ2]!.2) h2_sp.2.symm)))))))
                        · rw [← hs2_p.2.2.2.2] at hneM hneAx
                          by_cases hlt_s : s1 < s2
                          · have hbeq : b = s2 := by simp [b, hlt_s]
                            rw [hbeq] at hneAx; exact absurd rfl hneAx
                          · have haeq : a = s2 := by simp [a, hlt_s]
                            rw [haeq] at hneM; exact absurd rfl hneM
                        · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inl (Or.inl rfl)))))
                        · exact Or.inr rfl
                      · rcases hcb_eqv.mp hlB with (hc | he) | rfl
                        · rcases (hc_ab l).mpr (Or.inl hc) with h1 | h2
                          · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inr h1))))
                          · exact Or.inl (Or.inl (hce_l.mpr (Or.inr h2)))
                        · exact Or.inl (Or.inr (hee_l.mpr ((he_ab l).mpr (Or.inl he))))
                        · exact absurd rfl hneB
                    · rcases hca_eqv.mp hlA with (hc | he) | rfl
                      · rcases (hc_ab l).mpr (Or.inr hc) with h1 | h2
                        · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inr h1))))
                        · exact Or.inl (Or.inl (hce_l.mpr (Or.inr h2)))
                      · exact Or.inl (Or.inr (hee_l.mpr ((he_ab l).mpr (Or.inr he))))
                      · simp [nrLit_neg] at hneA
              apply hlift_node suf (fun x => if x = ℓ then D.length + 2 else idxOf x) (by simp [suf]) hsuf_wf
                (fun k hk => by
                  by_cases hk0 : k = 0
                  · subst hk0; exact ⟨axClause, hax_mem, Clause.eqv_refl _⟩
                  · by_cases hk1 : k = 1
                    · subst hk1
                      change ValidRule .strict (nrLit uc[b]!.2) (dagClause (D ++ suf) D.length)
                        (dagClause (D ++ suf) (idxOf b)) midC
                      rw [hax_eq, hapb.1]; exact hrule_b
                    · have hk2 : k = 2 := by simp [suf] at hk; omega
                      subst hk2
                      change ValidRule .strict (nrLit uc[a]!.2) (dagClause (D ++ suf) (D.length + 1))
                        (dagClause (D ++ suf) (idxOf a)) (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2])
                      rw [hn1_eq, hapa.1]; exact hrule_a)
                (by simp [suf]) _ _ _ _ (fun k hk => by simp [hk])
              · dsimp only [dagClause]; rw [ite_true_of rfl, dite_eq_left (by simp [suf]),
                  List.getElem_append_right (by omega : D.length ≤ D.length + 2)]
                simp [Nat.add_sub_cancel_left, suf, n2, DAGNode.clause, Clause.eqv_refl]
              · have h0h : dagHeight (D ++ suf) D.length = 0 := by
                  unfold dagHeight; rw [dite_eq_left (by simp [suf]),
                    List.getElem_append_right (Nat.le_refl _)]; simp [suf]
                have h1h : dagHeight (D ++ suf) (D.length + 1) ≤ 2 * (uc.length - 1 - b) + 1 := by
                  unfold dagHeight; rw [dite_eq_left (by simp [suf]),
                    List.getElem_append_right (by omega : D.length ≤ D.length + 1)]
                  simp only [Nat.add_sub_cancel_left, suf, List.getElem_cons_succ, List.getElem_cons_zero, n1]
                  rw [dite_eq_left (by have hlt_b : idxOf b < D.length := ihb.1; omega), h0h, hapb.2.1]
                  have := ihb.2.2.1; omega
                unfold dagHeight; rw [ite_true_of rfl, dite_eq_left (by simp [suf]),
                  List.getElem_append_right (by omega : D.length ≤ D.length + 2)]
                simp only [show D.length + 2 - D.length = 2 by omega, suf, List.getElem_cons_succ,
                  List.getElem_cons_zero, n2]
                rw [dite_eq_left (by have hlt_a : idxOf a < D.length := iha.1; omega), hapa.2.1]
                dsimp only [suf, n2] at h1h
                have := iha.2.2.1; have := ha_p.1; have := hb_p.1; have := hb_p.2.1; omega
              · unfold DAGIsRegularFrom; rw [ite_true_of rfl, dite_eq_left (by simp [suf]),
                  List.getElem_append_right (by omega : D.length ≤ D.length + 2)]
                simp only [show D.length + 2 - D.length = 2 by omega, suf, List.getElem_cons_succ,
                  List.getElem_cons_zero, n2]
                rw [dite_eq_left (by have hlt_a : idxOf a < D.length := iha.1; omega)]
                refine ⟨by simp, ?_, ?_⟩
                · unfold DAGIsRegularFrom; rw [dite_eq_left (by simp),
                    List.getElem_append_right (by omega : D.length ≤ D.length + 1)]
                  simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, n1]
                  rw [dite_eq_left (by have hlt_b : idxOf b < D.length := ihb.1; omega)]
                  refine ⟨fun hm => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      exact hjab_ne (StoneVar.r.inj (StoneVar.toNat_inj hm)),
                    by unfold DAGIsRegularFrom; rw [dite_eq_left (by simp),
                        List.getElem_append_right (Nat.le_refl _)]; simp, ?_⟩
                  apply dagIsRegularFrom_of_disjoint (dagWellFormed_mono_append D _ hwfD hsuf_wf) _
                    ((hapb.2.2.2 []).mpr ihb.2.2.2.1)
                  have hb_rep_le := (repIdx_props hb_p.2.1 hb_p.2.2.2.1).1
                  intro v hv hm; rw [hapb.2.2.1] at hv
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl
                  · obtain ⟨x, hx1, hx2, _, _, heqv⟩ := ihb.2.2.2.2 _ hv
                    exact nonBypassed_stone_ne_gt hb_p.2.2.1 hb_p.2.1 (by omega) hx2
                      (StoneVar.r.inj (StoneVar.toNat_inj heqv.symm))
                  · obtain ⟨x, hx1, hx2, _, _, heqv⟩ := ihb.2.2.2.2 _ hv
                    exact nonBypassed_stone_ne_gt ha_p.2.2.1 ha_p.2.1 (by omega) hx2
                      (StoneVar.r.inj (StoneVar.toNat_inj heqv.symm))
                · apply dagIsRegularFrom_of_disjoint (dagWellFormed_mono_append D _ hwfD hsuf_wf) _
                    ((hapa.2.2.2 []).mpr iha.2.2.2.1)
                  have ha_rep_le := (repIdx_props ha_p.2.1 ha_p.2.2.2.1).1
                  intro v hv hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
                  rw [hapa.2.2.1] at hv; obtain ⟨x, hx1, hx2, _, _, heqv⟩ := iha.2.2.2.2 _ hv
                  exact nonBypassed_stone_ne_gt ha_p.2.2.1 ha_p.2.1 (by omega) hx2
                    (StoneVar.r.inj (StoneVar.toNat_inj heqv.symm))
              · intro v hv; unfold dagResolvedVars at hv
                rw [ite_true_of rfl, dite_eq_left (by simp [suf]),
                  List.getElem_append_right (by omega : D.length ≤ D.length + 2)] at hv
                simp only [show D.length + 2 - D.length = 2 by omega, suf, List.getElem_cons_succ,
                  List.getElem_cons_zero, n2] at hv
                rw [dite_eq_left (by have hlt_a : idxOf a < D.length := iha.1; omega)] at hv
                rcases List.mem_cons.mp hv with rfl | hrest
                · exact ⟨a, by rw [hrep_eq]; exact ha_p.1,
                    ha_p.2.1, ha_p.2.2.1, ha_p.2.2.2.1, rfl⟩
                · rcases List.mem_append.mp hrest with h1v | hav
                  · unfold dagResolvedVars at h1v; rw [dite_eq_left (by simp),
                      List.getElem_append_right (by omega : D.length ≤ D.length + 1)] at h1v
                    simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, n1] at h1v
                    rw [dite_eq_left (by have hlt_b : idxOf b < D.length := ihb.1; omega)] at h1v
                    rcases List.mem_cons.mp h1v with rfl | hrest1
                    · exact ⟨b, by rw [hrep_eq]; exact hb_p.1,
                        hb_p.2.1, hb_p.2.2.1, hb_p.2.2.2.1, rfl⟩
                    · rcases List.mem_append.mp hrest1 with haxv | hbv
                      · unfold dagResolvedVars at haxv; rw [dite_eq_left (by simp),
                          List.getElem_append_right (Nat.le_refl _)] at haxv; simp at haxv
                      · rw [hapb.2.2.1] at hbv; obtain ⟨x, hx1, hx2, hx3, hx4, rfl⟩ := ihb.2.2.2.2 v hbv
                        have := (repIdx_props hb_p.2.1 hb_p.2.2.2.1).1
                        exact ⟨x, by rw [hrep_eq]; omega, hx2, hx3, hx4, rfl⟩
                  · rw [hapa.2.2.1] at hav; obtain ⟨x, hx1, hx2, hx3, hx4, rfl⟩ := iha.2.2.2.2 v hav
                    have := (repIdx_props ha_p.2.1 ha_p.2.2.2.1).1
                    exact ⟨x, by rw [hrep_eq]; omega, hx2, hx3, hx4, rfl⟩
          · rw [ite_false_of h3]
            have hbp12 : (bp1 = true ∧ bp2 = false) ∨ (bp1 = false ∧ bp2 = true) := by
              cases h1 : bp1 <;> cases h2b : bp2 <;> simp_all [bp1, bp2]
            let s := if bp1 then repIdx uc ℓ2 else repIdx uc ℓ1
            have hs_prop : ℓ < s ∧ s < uc.length ∧ isBypassed uc s = false ∧ inBPlus G uc s = false ∧
                nrLit uc[s]!.2 ∈ axClause ∧ uc[s]!.2 ≠ uc[ℓ]!.2 := by
              rcases hbp12 with ⟨h1t, h2f⟩ | ⟨h1f, h2t⟩
              · have hs2 := repIdx_props h2_sp.1 h2f
                have hseq : s = repIdx uc ℓ2 := by simp [s, h1t]
                rw [hseq]; refine ⟨by omega, hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, ?_, ?_⟩
                · rw [hs2.2.2.2.2]; dsimp only [axClause, stoneIndClause]; simp
                · rw [hs2.2.2.2.2]; exact hj2_ne_j
              · have hs1 := repIdx_props h1_sp.1 h1f
                have hseq : s = repIdx uc ℓ1 := by simp [s, h1f]
                rw [hseq]; refine ⟨by omega, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, ?_, ?_⟩
                · rw [hs1.2.2.2.2]; dsimp only [axClause, stoneIndClause]; simp
                · rw [hs1.2.2.2.2]; exact hj1_ne_j
            have ihs := hnodes s (by omega) hs_prop.2.1 hs_prop.2.2.2.1
            have hnss := lit_notin_c_e_self hs huc_dom hs_prop.2.1 hs_prop.2.2.1 hs_prop.2.2.2.1
            have hpos_ne_s : (if bp1 then uc[ℓ1]!.2 else uc[ℓ2]!.2) ≠ uc[s]!.2 := by
              rcases hbp12 with ⟨h1t, _⟩ | ⟨h1f, h2t⟩
              · rw [ite_true_of h1t]
                exact inBPlus_ne_stone h1_sp.1 hs_prop.2.1 h1t hs_prop.2.2.1 hs_prop.2.2.2.1
              · rw [ite_false_of (by simp [h1f])]
                exact inBPlus_ne_stone h2_sp.1 hs_prop.2.1 h2t hs_prop.2.2.1 hs_prop.2.2.2.1
            have hrule1 : ValidRule .strict (nrLit uc[s]!.2) axClause (dagClause D (idxOf s))
                (cClause G uc ℓ ++ eClause G uc ℓ ++ [rLit uc[ℓ]!.2]) := by
              refine ⟨?_, ?_, hs_prop.2.2.2.2.1, (ihs.2.1 _).mpr (by simp), fun l => ?_⟩
              · rw [nrLit_neg]; dsimp only [axClause, stoneIndClause]
                simp only [List.mem_cons, List.not_mem_nil, or_false]
                rintro (h | h | h | h | h | h) <;> try (simp [rLit, npLit, nrLit] at h; done)
                exact hs_prop.2.2.2.2.2 (rLit_inj.mp h)
              · intro hm; rcases List.mem_append.mp ((ihs.2.1 _).mp hm) with hc | hr
                · rcases List.mem_append.mp hc with hc' | he'
                  · dsimp only [cClause] at hc'; rw [List.mem_map] at hc'
                    obtain ⟨_, _, heq⟩ := hc'; simp [npLit, nrLit] at heq
                  · exact hnss.1 he'
                · simp at hr
              · rw [mem_resolventList_iff]
                have hce_l := hsplit.1 l; have hee_l := hsplit.2 l; have hcs_eqv := ihs.2.1 l
                have hce_4 : ∀ x, (x ∈ (if bp1 then [] else cClause G uc (repIdx uc ℓ1)) ∨
                    x ∈ (if bp2 then [] else cClause G uc (repIdx uc ℓ2))) ↔ x ∈ cClause G uc s := fun x => by
                  rcases hbp12 with ⟨h1t, h2f⟩ | ⟨h1f, h2t⟩
                  · rw [ite_true_of h1t, ite_false_of (fun h => Bool.false_ne_true (h2f.symm.trans h))]
                    simp [s, h1t]
                  · rw [ite_false_of (fun h => Bool.false_ne_true (h1f.symm.trans h)), ite_true_of h2t]
                    simp [s, h1f]
                have hee_4 : ∀ x, (x ∈ (if bp1 then [nrLit uc[ℓ1]!.2] else eClause G uc (repIdx uc ℓ1)) ∨
                    x ∈ (if bp2 then [nrLit uc[ℓ2]!.2] else eClause G uc (repIdx uc ℓ2))) ↔
                    x = nrLit (if bp1 then uc[ℓ1]!.2 else uc[ℓ2]!.2) ∨ x ∈ eClause G uc s := fun x => by
                  rcases hbp12 with ⟨h1t, h2f⟩ | ⟨h1f, h2t⟩
                  · rw [ite_true_of h1t, ite_false_of (fun h => Bool.false_ne_true (h2f.symm.trans h))]
                    simp [s, h1t]
                  · rw [ite_false_of (fun h => Bool.false_ne_true (h1f.symm.trans h)), ite_true_of h2t]
                    simp [s, h1f, or_comm]
                have hax_pos : nrLit (if bp1 then uc[ℓ1]!.2 else uc[ℓ2]!.2) ∈ axClause := by
                  rcases hbp12 with ⟨h1t, _⟩ | ⟨h1f, _⟩
                  · rw [ite_true_of h1t]; dsimp only [axClause, stoneIndClause]; simp
                  · rw [ite_false_of (by simp [h1f])]; dsimp only [axClause, stoneIndClause]; simp
                have hs_stone : uc[s]!.2 = if bp1 then uc[ℓ2]!.2 else uc[ℓ1]!.2 := by
                  rcases hbp12 with ⟨h1t, h2f⟩ | ⟨h1f, h2t⟩
                  · dsimp only [s]; rw [ite_true_of h1t, ite_true_of h1t]; exact (repIdx_props h2_sp.1 h2f).2.2.2.2
                  · dsimp only [s]; rw [ite_false_of (by simp [h1f]), ite_false_of (by simp [h1f])]
                    exact (repIdx_props h1_sp.1 h1f).2.2.2.2
                dsimp only [bp1, bp2] at hce_4 hee_4 hax_pos hs_stone hbp12
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hce_l hee_l hcs_eqv ⊢
                constructor
                · rintro ((hc | he) | rfl)
                  · rcases hce_l.mp hc with ((rfl | rfl | rfl) | hc1) | hc2
                    · left; exact ⟨hax_lits.1, by simp [npLit, nrLit]⟩
                    · left; exact ⟨hax_lits.2.1, by simp [npLit, nrLit]⟩
                    · left; exact ⟨hax_lits.2.2.1, by simp [npLit, nrLit]⟩
                    · have hc_s := (hce_4 l).mp (Or.inl hc1)
                      right; exact ⟨hcs_eqv.mpr (Or.inl (Or.inl hc_s)), fun h =>
                        hnss.2 uc[s]!.2 (List.mem_append_left _ (by rw [nrLit_neg] at h; exact h ▸ hc_s))⟩
                    · have hc_s := (hce_4 l).mp (Or.inr hc2)
                      right; exact ⟨hcs_eqv.mpr (Or.inl (Or.inl hc_s)), fun h =>
                        hnss.2 uc[s]!.2 (List.mem_append_left _ (by rw [nrLit_neg] at h; exact h ▸ hc_s))⟩
                  · rcases (hee_4 l).mp (hee_l.mp he) with rfl | hes
                    · left; exact ⟨hax_pos, fun h => hpos_ne_s (nrLit_inj.mp h)⟩
                    · right; exact ⟨hcs_eqv.mpr (Or.inl (Or.inr hes)), fun h =>
                        hnss.2 uc[s]!.2 (List.mem_append_right _ (by rw [nrLit_neg] at h; exact h ▸ hes))⟩
                  · left; exact ⟨hax_lits.2.2.2, by simp [rLit, nrLit]⟩
                · rintro (⟨hlA, hneA⟩ | ⟨hlB, hneB⟩)
                  · dsimp only [axClause, stoneIndClause] at hlA
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlA
                    rcases hlA with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inl (Or.inr
                        (Or.inl (congrArg (fun k => npLit k uc[ℓ1]!.2) h1_sp.2.symm)))))))
                    · rcases hbp12 with ⟨h1t, _⟩ | ⟨h1f, _⟩
                      · exact Or.inl (Or.inr (hee_l.mpr ((hee_4 _).mpr (Or.inl (by rw [ite_true_of h1t])))))
                      · have hsq := hs_stone; rw [ite_false_of (by simp [h1f])] at hsq
                        rw [hsq] at hneA; exact absurd rfl hneA
                    · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inl (Or.inr
                        (Or.inr (congrArg (fun k => npLit k uc[ℓ2]!.2) h2_sp.2.symm)))))))
                    · rcases hbp12 with ⟨h1t, _⟩ | ⟨h1f, _⟩
                      · have hsq := hs_stone; rw [ite_true_of h1t] at hsq
                        rw [hsq] at hneA; exact absurd rfl hneA
                      · exact Or.inl (Or.inr (hee_l.mpr ((hee_4 _).mpr (Or.inl (by
                          rw [ite_false_of (by simp [h1f])])))))
                    · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inl (Or.inl rfl)))))
                    · exact Or.inr rfl
                  · rcases hcs_eqv.mp hlB with (hc | he) | rfl
                    · rcases (hce_4 l).mpr hc with h1 | h2
                      · exact Or.inl (Or.inl (hce_l.mpr (Or.inl (Or.inr h1))))
                      · exact Or.inl (Or.inl (hce_l.mpr (Or.inr h2)))
                    · exact Or.inl (Or.inr (hee_l.mpr ((hee_4 l).mpr (Or.inr he))))
                    · exact absurd rfl hneB
            exact hsingle_ok s (by omega) hs_prop.2.1 hs_prop.2.2.1 hs_prop.2.2.2.1 hrule1
  have hdrop_rev : ∀ n k, k < n →
      ((List.range n).drop k).reverse = ((List.range n).drop (k + 1)).reverse ++ [k] := by
    intro n k hk
    have hdrop : (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hk]), List.getElem_range]
    rw [hdrop, List.reverse_cons]
  have hinv : ∀ d, d ≤ uc.length →
      Inv (uc.length - d) (((List.range uc.length).drop (uc.length - d)).reverse.foldl
        (fun st ℓ => stepSubGraphDAG G uc ℓ st) ([], fun _ => 0)) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, List.drop_of_length_le (by simp : (List.range uc.length).length ≤ uc.length),
        List.reverse_nil, List.foldl_nil]
      exact ⟨by simp, fun u hu => by simp at hu, fun u hu => by simp at hu, fun ℓ h1 h2 => by omega⟩
    | succ d ih =>
      have hlt : uc.length - (d + 1) < uc.length := by omega
      have hsq : uc.length - (d + 1) + 1 = uc.length - d := by omega
      rw [hdrop_rev uc.length (uc.length - (d + 1)) hlt, hsq, List.foldl_append]
      exact hstep _ _ hlt (hsq ▸ ih (by omega))
  have h0_inv := hinv uc.length (Nat.le_refl _)
  simp only [Nat.sub_self, List.drop_zero] at h0_inv
  exact ⟨h0_inv.1, h0_inv.2.1, h0_inv.2.2.1, fun ℓ hℓ hnb => h0_inv.2.2.2 ℓ (Nat.zero_le _) hℓ hnb⟩

end PNP.BussK14

