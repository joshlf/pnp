/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import PNP.IK22UFABackwardAndGraphCore

/-!
# Graph Clique–Coclique Product Bound and Split-Graph Lower Bound (IK22 Lemmas 7–9, Theorem 10)

Formalizes the extremal graph-theoretic engine of Emil Indzhev and Stefan Kiefer,
*"On Complementing Unambiguous Automata and Graphs With Many Cliques and Cocliques"*
(*Information Processing Letters* 177, 106270, 2022, `https://doi.org/10.1016/j.ipl.2022.106270`,
`https://arxiv.org/abs/2105.07470`), using strictly elementary `Nat` squared inequalities (no
square roots, logarithms, or measure-theoretic machinery):

1. **Disjoint Clique–Coclique Partitions (`ps_card_le`, `Lemma 7`):**
   Every vertex subset `S` admits at most `|S| + 1` partitions `(X, S \ X)` into a clique `X`
   and a coclique `S \ X`.
2. **Overlapping Clique–Coclique Covers (`rs_card_le`, `Lemma 8`):**
   Every `S` admits at most `2 * |S| + 1` pairs `(X, Y)` with `X ∪ Y = S`, `X` a clique, and
   `Y` a coclique.
3. **Clique–Coclique Product Bound (`cliques_mul_cocliques_le`, `Lemma 9`):**
   For every finite simple graph `G` on `n` vertices,
   `G.cliques.card * G.cocliques.card ≤ (n + 1) * 2 ^ n`, proved via the subset-complement
   involution `S ↦ U \ S` (`sum_powerset_two_mul_card_add_one`), and shown exact on the complete
   graph `K_n` (`completeGraph_cliques_mul_cocliques`).
4. **Upper and Tight Lower Bounds (`ik22_theorem10_graph_clique_coclique_bounds`, `Theorem 10`):**
   Every `n`-vertex graph satisfies `(min #cliques #cocliques)^2 ≤ (n + 1) * 2 ^ n`, and for
   every `n ≥ 0` a split graph `K_k ⊔ E_{n-k}` satisfies both
   `(n + 1) * 2 ^ n ≤ 4 * (#cliques)^2` and `(n + 1) * 2 ^ n ≤ 4 * (#cocliques)^2` via a pure
   `Nat.find` optimal `k ≤ n`.
-/

namespace PNP.IK22CliqueCocliqueProductBound

open scoped BigOperators
open PNP.IK22UFABackwardAndGraphCore

/-! ## Section 1: Disjoint Partitions (`P_S`, Lemma 7) and Overlapping Covers (`R_S`, Lemma 8) -/

section PartitionsAndCovers

/-- `P_S`: subsets `X ⊆ S` such that `X` is a clique and `S \ X` is a coclique. -/
def psSet {V : Type} [DecidableEq V] (G : IKGraph V) (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter (fun X => G.IsClique X ∧ G.IsCoclique (S \ X))

/-- Membership in `psSet G S`. -/
@[simp] theorem mem_psSet_iff {V : Type} [DecidableEq V]
    (G : IKGraph V) (S X : Finset V) :
    X ∈ psSet G S ↔ X ⊆ S ∧ G.IsClique X ∧ G.IsCoclique (S \ X) := by
  simp [psSet, Finset.mem_powerset]

private theorem card_filter_add_card_filter_not {α : Type} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp)
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Indzhev–Kiefer Lemma 7 (`lem:boundPS`):** `(psSet G S).card ≤ S.card + 1`. -/
theorem ps_card_le {V : Type} [DecidableEq V] (G : IKGraph V) (S : Finset V) :
    (psSet G S).card ≤ S.card + 1 := by
  induction S using Finset.induction_on with
  | empty =>
      have hsub : psSet G ∅ ⊆ {∅} := by
        intro X hX
        rw [mem_psSet_iff] at hX
        simp [Finset.subset_empty.mp hX.1]
      simpa using (Finset.card_le_card hsub)
  | @insert v S hv ih =>
      let P' := psSet G (insert v S)
      let A := P'.filter (fun X => v ∉ X)
      let B := P'.filter (fun X => v ∈ X)
      let B' := B.image (fun X => X.erase v)
      have hsplit : A.card + B.card = P'.card := by
        rw [Nat.add_comm]
        exact card_filter_add_card_filter_not P' (fun X => v ∈ X)
      have hB_card : B'.card = B.card := by
        refine Finset.card_image_of_injOn ?_
        intro X₁ hX₁ X₂ hX₂ heq
        simp only [B, Finset.mem_coe, Finset.mem_filter] at hX₁ hX₂
        have h1 : insert v (X₁.erase v) = X₁ := Finset.insert_erase hX₁.2
        have h2 : insert v (X₂.erase v) = X₂ := Finset.insert_erase hX₂.2
        rw [← h1, ← h2]
        exact congrArg (insert v) heq
      have hA_sub : A ⊆ psSet G S := by
        intro X hX
        simp only [A, P', Finset.mem_filter, mem_psSet_iff] at hX
        rcases hX with ⟨⟨hsub, hcl, hco⟩, hvX⟩
        rw [mem_psSet_iff]
        refine ⟨(Finset.subset_insert_iff_of_notMem hvX).mp hsub, hcl, ?_⟩
        refine G.isCoclique_subset (fun u hu => ?_) hco
        rw [Finset.mem_sdiff] at hu ⊢
        exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩
      have hB'_sub : B' ⊆ psSet G S := by
        intro X hX
        simp only [B', B, P', Finset.mem_image, Finset.mem_filter, mem_psSet_iff] at hX
        obtain ⟨X', ⟨⟨hsub', hcl', hco'⟩, hvX'⟩, rfl⟩ := hX
        rw [mem_psSet_iff]
        refine ⟨?_, G.isClique_subset (Finset.erase_subset v X') hcl', ?_⟩
        · intro u hu
          have hu' := Finset.mem_of_mem_erase hu
          have hne := Finset.ne_of_mem_erase hu
          exact (Finset.mem_insert.mp (hsub' hu')).resolve_left hne
        · refine G.isCoclique_subset (fun u hu => ?_) hco'
          rw [Finset.mem_sdiff] at hu ⊢
          refine ⟨Finset.mem_insert_of_mem hu.1, ?_⟩
          intro huX'
          apply hu.2
          exact Finset.mem_erase.mpr ⟨fun huv => hv (huv ▸ hu.1), huX'⟩
      have hinter_le : (A ∩ B').card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro X₁ hX₁ X₂ hX₂
        have heq_nb : ∀ X ∈ A ∩ B', X = S.filter (fun u => G.adj v u = true) := by
          intro X hX
          rw [Finset.mem_inter] at hX
          rcases hX with ⟨hXA, hXB⟩
          simp only [A, P', Finset.mem_filter, mem_psSet_iff] at hXA
          rcases hXA with ⟨⟨hsubA, _, hcoA⟩, hvX⟩
          simp only [B', B, P', Finset.mem_image, Finset.mem_filter, mem_psSet_iff] at hXB
          obtain ⟨X', ⟨⟨_, hcl', _⟩, hvX'⟩, hXeq⟩ := hXB
          have hXS : X ⊆ S := (Finset.subset_insert_iff_of_notMem hvX).mp hsubA
          ext u
          rw [Finset.mem_filter]
          constructor
          · intro huX
            have huS : u ∈ S := hXS huX
            have huv : u ≠ v := fun h => hv (h ▸ huS)
            have huX' : u ∈ X' := by rw [← hXeq] at huX; exact Finset.mem_of_mem_erase huX
            exact ⟨huS, hcl' v hvX' u huX' huv.symm⟩
          · rintro ⟨huS, hadj⟩
            by_contra huX
            have huv : v ≠ u := fun h => hv (h ▸ huS)
            have hv_sdiff : v ∈ insert v S \ X :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v S, hvX⟩
            have hu_sdiff : u ∈ insert v S \ X :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem huS, huX⟩
            have hfalse := hcoA v hv_sdiff u hu_sdiff huv
            rw [hadj] at hfalse
            cases hfalse
        exact (heq_nb X₁ hX₁).trans (heq_nb X₂ hX₂).symm
      have hunion_sub : A ∪ B' ⊆ psSet G S := Finset.union_subset hA_sub hB'_sub
      have hcard_union : (A ∪ B').card ≤ (psSet G S).card := Finset.card_le_card hunion_sub
      have hinc : A.card + B'.card = (A ∪ B').card + (A ∩ B').card :=
        (Finset.card_union_add_card_inter A B').symm
      rw [Finset.card_insert_of_notMem hv]
      change P'.card ≤ S.card + 1 + 1
      omega

/-- `R_S`: pairs `(X, Y) ∈ 2^S × 2^S` such that `X ∪ Y = S`, `X` is a clique, and `Y` is a
coclique. -/
def rsSet {V : Type} [DecidableEq V] (G : IKGraph V) (S : Finset V) :
    Finset (Finset V × Finset V) :=
  (S.powerset ×ˢ S.powerset).filter
    (fun p => p.1 ∪ p.2 = S ∧ G.IsClique p.1 ∧ G.IsCoclique p.2)

/-- Membership in `rsSet G S`. -/
@[simp] theorem mem_rsSet_iff {V : Type} [DecidableEq V]
    (G : IKGraph V) (S : Finset V) (p : Finset V × Finset V) :
    p ∈ rsSet G S ↔ p.1 ⊆ S ∧ p.2 ⊆ S ∧ p.1 ∪ p.2 = S ∧ G.IsClique p.1 ∧ G.IsCoclique p.2 := by
  simp only [rsSet, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  tauto

private def ovlPair {V : Type} [DecidableEq V] (G : IKGraph V) (S : Finset V) (v : V) :
    Finset V × Finset V :=
  (insert v (S.filter (fun u => G.adj v u = true)),
   insert v (S.filter (fun u => u ≠ v ∧ G.adj v u = false)))

/-- **Indzhev–Kiefer Lemma 8 (`lem:boundRS`):** `(rsSet G S).card ≤ 2 * S.card + 1`. -/
theorem rs_card_le {V : Type} [DecidableEq V] (G : IKGraph V) (S : Finset V) :
    (rsSet G S).card ≤ 2 * S.card + 1 := by
  let R := rsSet G S
  let R_disj := R.filter (fun p => Disjoint p.1 p.2)
  let R_ovl := R.filter (fun p => ¬ Disjoint p.1 p.2)
  have hsplit : R_disj.card + R_ovl.card = R.card :=
    card_filter_add_card_filter_not R (fun p : Finset V × Finset V => Disjoint p.1 p.2)
  have hdisj_le : R_disj.card ≤ (psSet G S).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      simp only [R_disj, R, Finset.mem_coe, Finset.mem_filter, mem_rsSet_iff] at hp
      rcases hp with ⟨⟨hp1, _, hunion, hcl, hco⟩, hdisj⟩
      rw [Finset.mem_coe, mem_psSet_iff]
      refine ⟨hp1, hcl, ?_⟩
      have hsdiff : S \ p.1 = p.2 := by
        rw [← hunion]
        exact Finset.union_sdiff_cancel_left hdisj
      rw [hsdiff]
      exact hco
    · intro p hp q hq hpq
      simp only [R_disj, R, Finset.mem_coe, Finset.mem_filter, mem_rsSet_iff] at hp hq
      have hp1_eq : p.1 = q.1 := hpq
      have hp2 : p.2 = S \ p.1 := by
        rw [← hp.1.2.2.1]
        exact (Finset.union_sdiff_cancel_left hp.2).symm
      have hq2 : q.2 = S \ q.1 := by
        rw [← hq.1.2.2.1]
        exact (Finset.union_sdiff_cancel_left hq.2).symm
      ext1
      · exact hp1_eq
      · rw [hp2, hq2, hp1_eq]
  have hovl_sub : R_ovl ⊆ S.image (ovlPair G S) := by
    intro p hp
    simp only [R_ovl, R, Finset.mem_filter, mem_rsSet_iff] at hp
    rcases hp with ⟨⟨hp1, hp2, hunion, hcl, hco⟩, hndisj⟩
    obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hndisj
    have hvS : v ∈ S := hp1 hv1
    rw [Finset.mem_image]
    refine ⟨v, hvS, ?_⟩
    rcases p with ⟨X, Y⟩
    dsimp only at hp1 hp2 hunion hcl hco hv1 hv2 hvS
    ext1
    · ext u
      simp only [ovlPair, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨huS, hadj⟩)
        · exact hv1
        · have huv : u ≠ v := by
            intro heq; subst heq; rw [G.loopless] at hadj; cases hadj
          have huY : u ∉ Y := by
            intro huY
            have hfalse := hco v hv2 u huY (Ne.symm huv)
            rw [hadj] at hfalse
            cases hfalse
          have huU : u ∈ X ∪ Y := hunion.symm ▸ huS
          exact (Finset.mem_union.mp huU).resolve_right huY
      · intro huX
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨hp1 huX, hcl v hv1 u huX (Ne.symm huv)⟩
    · ext u
      simp only [ovlPair, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨huS, huv, hadj⟩)
        · exact hv2
        · have huX : u ∉ X := by
            intro huX
            have htrue := hcl v hv1 u huX (Ne.symm huv)
            rw [hadj] at htrue
            cases htrue
          have huU : u ∈ X ∪ Y := hunion.symm ▸ huS
          exact (Finset.mem_union.mp huU).resolve_left huX
      · intro huY
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨hp2 huY, huv, hco v hv2 u huY (Ne.symm huv)⟩
  have hovl_le : R_ovl.card ≤ S.card :=
    (Finset.card_le_card hovl_sub).trans Finset.card_image_le
  have hps_le := ps_card_le G S
  change R.card ≤ 2 * S.card + 1
  omega

end PartitionsAndCovers

/-! ## Section 2: Sum Identity, Product Bound (Lemma 9), and Complete-Graph Tightness -/

section ProductBound

/-- Exact subset-sum identity: `∑ S ∈ U.powerset, (2 * S.card + 1) = (U.card + 1) * 2 ^ U.card`,
proved via the complement involution `S ↦ U \ S` on `U.powerset`. -/
theorem sum_powerset_two_mul_card_add_one {V : Type} [DecidableEq V] (U : Finset V) :
    ∑ S ∈ U.powerset, (2 * S.card + 1) = (U.card + 1) * 2 ^ U.card := by
  have hcomp : ∑ S ∈ U.powerset, (U \ S).card = ∑ S ∈ U.powerset, S.card := by
    refine Finset.sum_bij (fun S _ => U \ S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset] at hS ⊢
      exact Finset.sdiff_subset
    · intro S₁ hS₁ S₂ hS₂ h
      rw [Finset.mem_powerset] at hS₁ hS₂
      have h1 := Finset.sdiff_sdiff_eq_self hS₁
      have h2 := Finset.sdiff_sdiff_eq_self hS₂
      rw [← h1, ← h2]
      exact congrArg (U \ ·) h
    · intro S hS
      rw [Finset.mem_powerset] at hS
      exact ⟨U \ S, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hS⟩
    · intro _ _; rfl
  have hdouble :
      2 * (∑ S ∈ U.powerset, S.card) = U.card * 2 ^ U.card := by
    calc
      2 * (∑ S ∈ U.powerset, S.card)
          = (∑ S ∈ U.powerset, S.card) + (∑ S ∈ U.powerset, S.card) := by ring
      _ = (∑ S ∈ U.powerset, S.card) + (∑ S ∈ U.powerset, (U \ S).card) := by rw [hcomp]
      _ = ∑ S ∈ U.powerset, (S.card + (U \ S).card) := (Finset.sum_add_distrib).symm
      _ = ∑ _S ∈ U.powerset, U.card := by
            refine Finset.sum_congr rfl (fun S hS => ?_)
            rw [Finset.mem_powerset] at hS
            rw [Nat.add_comm S.card, Finset.card_sdiff_add_card_eq_card hS]
      _ = U.powerset.card * U.card := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 2 ^ U.card * U.card := by rw [Finset.card_powerset]
      _ = U.card * 2 ^ U.card := Nat.mul_comm _ _
  calc
    ∑ S ∈ U.powerset, (2 * S.card + 1)
        = (∑ S ∈ U.powerset, 2 * S.card) + ∑ _S ∈ U.powerset, 1 := Finset.sum_add_distrib
    _ = 2 * (∑ S ∈ U.powerset, S.card) + U.powerset.card := by
          rw [← Finset.mul_sum]; simp [Finset.sum_const, nsmul_eq_mul]
    _ = U.card * 2 ^ U.card + 2 ^ U.card := by rw [hdouble, Finset.card_powerset]
    _ = (U.card + 1) * 2 ^ U.card := by ring

/-- **Indzhev–Kiefer Lemma 9 (`lem:boundT`):** for every finite simple graph `G` on `V`,
`G.cliques.card * G.cocliques.card ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V`. -/
theorem cliques_mul_cocliques_le {V : Type} [Fintype V] [DecidableEq V] (G : IKGraph V) :
    G.cliques.card * G.cocliques.card ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V := by
  have hsub : G.cliques ×ˢ G.cocliques ⊆ (Finset.univ : Finset V).powerset.biUnion (rsSet G) := by
    rintro ⟨X, Y⟩ hXY
    rw [Finset.mem_product, IKGraph.mem_cliques, IKGraph.mem_cocliques] at hXY
    rw [Finset.mem_biUnion]
    refine ⟨X ∪ Y, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    rw [mem_rsSet_iff]
    exact ⟨Finset.subset_union_left, Finset.subset_union_right, rfl, hXY.1, hXY.2⟩
  calc
    G.cliques.card * G.cocliques.card
        = (G.cliques ×ˢ G.cocliques).card := (Finset.card_product G.cliques G.cocliques).symm
    _ ≤ ((Finset.univ : Finset V).powerset.biUnion (rsSet G)).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ (Finset.univ : Finset V).powerset, (rsSet G S).card := Finset.card_biUnion_le
    _ ≤ ∑ S ∈ (Finset.univ : Finset V).powerset, (2 * S.card + 1) :=
          Finset.sum_le_sum (fun S _ => rs_card_le G S)
    _ = ((Finset.univ : Finset V).card + 1) * 2 ^ (Finset.univ : Finset V).card :=
          sum_powerset_two_mul_card_add_one Finset.univ
    _ = (Fintype.card V + 1) * 2 ^ Fintype.card V := by rw [Finset.card_univ]

/-- The complete graph `K_n` on `Fin n`. -/
def completeGraph (n : ℕ) : IKGraph (Fin n) where
  adj i j := decide (i ≠ j)
  loopless i := by simp
  symm i j := by simp [ne_comm]

/-- Tightness of Lemma 9: the complete graph `K_n` has `2 ^ n` cliques and `n + 1` cocliques,
achieving exact equality `(completeGraph n).cliques.card * (completeGraph n).cocliques.card =
(n + 1) * 2 ^ n`. -/
theorem completeGraph_cliques_mul_cocliques (n : ℕ) :
    (completeGraph n).cliques.card = 2 ^ n ∧
      (completeGraph n).cocliques.card = n + 1 ∧
      (completeGraph n).cliques.card * (completeGraph n).cocliques.card = (n + 1) * 2 ^ n := by
  have hcl : (completeGraph n).cliques = Finset.univ := by
    ext X
    simp only [IKGraph.mem_cliques, Finset.mem_univ, iff_true]
    intro u _ v _ huv
    simp [completeGraph, huv]
  have hcl_card : (completeGraph n).cliques.card = 2 ^ n := by
    rw [hcl, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hco_bij : (completeGraph n).cocliques.card = n + 1 := by
    let f : Option (Fin n) → Finset (Fin n) := fun o =>
      match o with
      | none => ∅
      | some i => {i}
    have hbij : (completeGraph n).cocliques = Finset.univ.image f := by
      ext Y
      simp only [IKGraph.mem_cocliques, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hY
        by_cases hne : Y = ∅
        · exact ⟨none, hne.symm⟩
        · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          refine ⟨some i, ?_⟩
          ext j
          simp only [f, Finset.mem_singleton]
          constructor
          · rintro rfl; exact hi
          · intro hj
            by_contra hji
            have hfalse := hY j hj i hi hji
            simp [completeGraph, hji] at hfalse
      · rintro ⟨o, rfl⟩ u hu v hv huv
        cases o with
        | none => simp [f] at hu
        | some i =>
            simp only [f, Finset.mem_singleton] at hu hv
            subst hu hv
            exact False.elim (huv rfl)
    have hinj : Function.Injective f := by
      intro a b hab
      cases a <;> cases b
      · rfl
      · simp [f] at hab
      · simp [f] at hab
      · simp only [f, Finset.singleton_inj] at hab
        rw [hab]
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
  refine ⟨hcl_card, hco_bij, ?_⟩
  rw [hcl_card, hco_bij, Nat.mul_comm]

end ProductBound

/-! ## Section 3: Squared `Nat` Graph Bounds and Split-Graph Witness (Theorem 10) -/

section Theorem10

/-- Upper bound half of **Indzhev–Kiefer Theorem 10 (`thm:key-graph`)** in pure `Nat` squared
form: every finite simple graph on `V` has either `#cliques^2 ≤ (|V| + 1) * 2 ^ |V|` or
`#cocliques^2 ≤ (|V| + 1) * 2 ^ |V|`. -/
theorem cliques_or_cocliques_sq_le {V : Type} [Fintype V] [DecidableEq V] (G : IKGraph V) :
    G.cliques.card ^ 2 ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V ∨
      G.cocliques.card ^ 2 ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V := by
  have hprod := cliques_mul_cocliques_le G
  rcases le_total G.cliques.card G.cocliques.card with hle | hle
  · left
    calc
      G.cliques.card ^ 2 = G.cliques.card * G.cliques.card := sq _
      _ ≤ G.cliques.card * G.cocliques.card := Nat.mul_le_mul_left _ hle
      _ ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V := hprod
  · right
    calc
      G.cocliques.card ^ 2 = G.cocliques.card * G.cocliques.card := sq _
      _ ≤ G.cliques.card * G.cocliques.card := Nat.mul_le_mul_right _ hle
      _ ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V := hprod

/-- Minimum squared form of the upper bound: `(min #cliques #cocliques)^2 ≤ (|V| + 1) * 2 ^ |V|`. -/
theorem min_cliques_cocliques_sq_le {V : Type} [Fintype V] [DecidableEq V] (G : IKGraph V) :
    (min G.cliques.card G.cocliques.card) ^ 2 ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V := by
  rcases le_total G.cliques.card G.cocliques.card with hle | hle
  · rw [min_eq_left hle]
    calc
      G.cliques.card ^ 2 = G.cliques.card * G.cliques.card := sq _
      _ ≤ G.cliques.card * G.cocliques.card := Nat.mul_le_mul_left _ hle
      _ ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V := cliques_mul_cocliques_le G
  · rw [min_eq_right hle]
    calc
      G.cocliques.card ^ 2 = G.cocliques.card * G.cocliques.card := sq _
      _ ≤ G.cliques.card * G.cocliques.card := Nat.mul_le_mul_right _ hle
      _ ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V := cliques_mul_cocliques_le G

/-- The split graph `K_k ⊔ E_{n - k}` on `Fin n`: vertices `< k` form a clique and vertices
`≥ k` are isolated. -/
def splitGraph (n k : ℕ) : IKGraph (Fin n) where
  adj i j := decide (i ≠ j ∧ i.val < k ∧ j.val < k)
  loopless i := by simp
  symm i j := by
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨hne, hi, hj⟩; exact ⟨hne.symm, hj, hi⟩
    · rintro ⟨hne, hj, hi⟩; exact ⟨hne.symm, hi, hj⟩

/-- `splitGraph n k` has at least `2 ^ k` cliques whenever `k ≤ n`. -/
theorem splitGraph_cliques_ge {n k : ℕ} (hk : k ≤ n) :
    2 ^ k ≤ (splitGraph n k).cliques.card := by
  let emb : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  let f : Finset (Fin k) → Finset (Fin n) := fun X => X.map emb
  have hsub : Finset.univ.image f ⊆ (splitGraph n k).cliques := by
    intro X' hX'
    rw [Finset.mem_image] at hX'
    obtain ⟨X, _, rfl⟩ := hX'
    rw [IKGraph.mem_cliques]
    intro u hu v hv huv
    simp only [f, Finset.mem_map, emb] at hu hv
    obtain ⟨u', _, rfl⟩ := hu
    obtain ⟨v', _, rfl⟩ := hv
    have huv' : u' ≠ v' := fun h => huv (congrArg emb h)
    simp [splitGraph, huv', u'.isLt, v'.isLt]
  have hinj : Function.Injective f := Finset.map_injective emb
  calc
    2 ^ k = Fintype.card (Finset (Fin k)) := by rw [Fintype.card_finset, Fintype.card_fin]
    _ = (Finset.univ : Finset (Finset (Fin k))).card := (Finset.card_univ).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (splitGraph n k).cliques.card := Finset.card_le_card hsub

/-- `splitGraph n k` has at least `(k + 1) * 2 ^ (n - k)` cocliques whenever `k ≤ n`. -/
theorem splitGraph_cocliques_ge {n k : ℕ} (hk : k ≤ n) :
    (k + 1) * 2 ^ (n - k) ≤ (splitGraph n k).cocliques.card := by
  let tailEmb : Fin (n - k) ↪ Fin n :=
    ⟨fun t => ⟨k + t.val, by omega⟩, fun a b hab => by
      ext; have := congrArg Fin.val hab; dsimp at this; omega⟩
  let f : Option (Fin k) × Finset (Fin (n - k)) → Finset (Fin n) := fun p =>
    match p.1 with
    | none => p.2.map tailEmb
    | some j => insert (Fin.castLE hk j) (p.2.map tailEmb)
  have hsub : Finset.univ.image f ⊆ (splitGraph n k).cocliques := by
    intro Y hY
    rw [Finset.mem_image] at hY
    obtain ⟨⟨o, T⟩, _, rfl⟩ := hY
    rw [IKGraph.mem_cocliques]
    intro u hu v hv huv
    cases o with
    | none =>
        simp only [f, Finset.mem_map] at hu
        obtain ⟨u', _, rfl⟩ := hu
        have hu_ge : k ≤ (tailEmb u').val := by change k ≤ k + u'.val; omega
        simp [splitGraph]; intro _ hlt; omega
    | some j =>
        simp only [f, Finset.mem_insert, Finset.mem_map] at hu hv
        rcases hu with rfl | ⟨u', _, rfl⟩
        · rcases hv with rfl | ⟨v', _, rfl⟩
          · exact False.elim (huv rfl)
          · have hv_ge : k ≤ (tailEmb v').val := by change k ≤ k + v'.val; omega
            simp [splitGraph]; intro _; exact hv_ge
        · have hu_ge : k ≤ (tailEmb u').val := by change k ≤ k + u'.val; omega
          simp [splitGraph]; intro _ hlt; omega
  have hinj : Function.Injective f := by
    rintro ⟨o₁, T₁⟩ ⟨o₂, T₂⟩ hab
    have htail : ∀ (o : Option (Fin k)) (T : Finset (Fin (n - k))),
        (f (o, T)).filter (fun v : Fin n => k ≤ v.val) = T.map tailEmb := by
      intro o T
      cases o with
      | none =>
          ext v
          simp only [f, Finset.mem_filter, Finset.mem_map]
          constructor
          · rintro ⟨⟨t, ht, rfl⟩, _⟩; exact ⟨t, ht, rfl⟩
          · rintro ⟨t, ht, rfl⟩
            refine ⟨⟨t, ht, rfl⟩, ?_⟩
            change k ≤ k + t.val
            omega
      | some j =>
          ext v
          simp only [f, Finset.mem_filter, Finset.mem_insert, Finset.mem_map]
          constructor
          · rintro ⟨rfl | ⟨t, ht, rfl⟩, hge⟩
            · dsimp at hge; have := j.isLt; omega
            · exact ⟨t, ht, rfl⟩
          · rintro ⟨t, ht, rfl⟩
            refine ⟨Or.inr ⟨t, ht, rfl⟩, ?_⟩
            change k ≤ k + t.val
            omega
    have hT_eq : T₁.map tailEmb = T₂.map tailEmb := by
      rw [← htail o₁ T₁, ← htail o₂ T₂, hab]
    have hT : T₁ = T₂ := Finset.map_injective tailEmb hT_eq
    subst hT
    cases o₁ with
    | none =>
        cases o₂ with
        | none => rfl
        | some j₂ =>
            have hmem : Fin.castLE hk j₂ ∈ f (some j₂, T₁) := Finset.mem_insert_self _ _
            rw [← hab] at hmem
            simp only [f, Finset.mem_map, tailEmb] at hmem
            obtain ⟨t, _, ht⟩ := hmem
            have hval := congrArg Fin.val ht
            change k + t.val = j₂.val at hval
            have := j₂.isLt
            omega
    | some j₁ =>
        cases o₂ with
        | none =>
            have hmem : Fin.castLE hk j₁ ∈ f (some j₁, T₁) := Finset.mem_insert_self _ _
            rw [hab] at hmem
            simp only [f, Finset.mem_map, tailEmb] at hmem
            obtain ⟨t, _, ht⟩ := hmem
            have hval := congrArg Fin.val ht
            change k + t.val = j₁.val at hval
            have := j₁.isLt
            omega
        | some j₂ =>
            have hmem : Fin.castLE hk j₁ ∈ f (some j₁, T₁) := Finset.mem_insert_self _ _
            rw [hab] at hmem
            simp only [f, Finset.mem_insert, Finset.mem_map, tailEmb] at hmem
            rcases hmem with hj | ⟨t, _, ht⟩
            · have hval := congrArg Fin.val hj
              change j₁.val = j₂.val at hval
              have hj_eq : j₁ = j₂ := Fin.ext hval
              subst hj_eq
              rfl
            · have hval := congrArg Fin.val ht
              change k + t.val = j₁.val at hval
              have := j₁.isLt
              omega
  calc
    (k + 1) * 2 ^ (n - k)
        = Fintype.card (Option (Fin k) × Finset (Fin (n - k))) := by
            rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
              Fintype.card_finset, Fintype.card_fin]
    _ = (Finset.univ : Finset (Option (Fin k) × Finset (Fin (n - k)))).card :=
          (Finset.card_univ).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (splitGraph n k).cocliques.card := Finset.card_le_card hsub

private theorem nat_succ_le_four_mul_two_pow (n : ℕ) : n + 1 ≤ 4 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ']
      omega

/-- Pure-`Nat` optimal-split existence for `K_k ⊔ E_{n-k}`: for every `n ≥ 0`, there exists
`k ≤ n` satisfying both `(n + 1) * 2 ^ n ≤ 4 * (2 ^ k) ^ 2` and
`(n + 1) * 2 ^ n ≤ 4 * ((k + 1) * 2 ^ (n - k)) ^ 2`, eliminating square roots and logarithms. -/
theorem ik_optimal_split_k (n : ℕ) :
    ∃ k : ℕ, k ≤ n ∧
      (n + 1) * 2 ^ n ≤ 4 * (2 ^ k) ^ 2 ∧
      (n + 1) * 2 ^ n ≤ 4 * ((k + 1) * 2 ^ (n - k)) ^ 2 := by
  have hex : ∃ k : ℕ, (n + 1) * 2 ^ n ≤ 4 * (2 ^ k) ^ 2 := by
    refine ⟨n, ?_⟩
    have hlin := nat_succ_le_four_mul_two_pow n
    calc
      (n + 1) * 2 ^ n ≤ (4 * 2 ^ n) * 2 ^ n := Nat.mul_le_mul_right _ hlin
      _ = 4 * (2 ^ n) ^ 2 := by ring
  classical
  let k := Nat.find hex
  have hk_spec : (n + 1) * 2 ^ n ≤ 4 * (2 ^ k) ^ 2 := Nat.find_spec hex
  have hk_le_n : k ≤ n := by
    refine Nat.find_le ?_
    have hlin := nat_succ_le_four_mul_two_pow n
    calc
      (n + 1) * 2 ^ n ≤ (4 * 2 ^ n) * 2 ^ n := Nat.mul_le_mul_right _ hlin
      _ = 4 * (2 ^ n) ^ 2 := by ring
  have hpow_le : 2 ^ n ≤ (n + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have htwo_pow_n_lt : 2 ^ n < 2 ^ (2 * k + 2) := by
    have hle_pow : 4 * (2 ^ k) ^ 2 = 2 ^ (2 * k + 2) := by
      rw [← pow_mul, show k * 2 = 2 * k by ring, show (4 : ℕ) = 2 ^ 2 by decide,
        ← pow_add, Nat.add_comm]
    rw [hle_pow] at hk_spec
    by_contra hnot
    have hge : 2 * k + 2 ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_not_lt hnot)
    have hn_ge2 : 2 ≤ n := by omega
    have hlt1 : 2 ^ (2 * k + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hge
    have hlt2 : 2 ^ n < (n + 1) * 2 ^ n := by
      calc
        2 ^ n = 1 * 2 ^ n := (Nat.one_mul _).symm
        _ < (n + 1) * 2 ^ n := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by decide) n)
    omega
  have hn_lt : n < 2 * k + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp htwo_pow_n_lt
  have hlin_sq : (n + 1) ^ 2 ≤ 4 * (k + 1) ^ 2 := by
    have h1 : n + 1 ≤ 2 * (k + 1) := by omega
    calc
      (n + 1) ^ 2 = (n + 1) * (n + 1) := sq _
      _ ≤ (2 * (k + 1)) * (2 * (k + 1)) := Nat.mul_le_mul h1 h1
      _ = 4 * (k + 1) ^ 2 := by ring
  have hk_pow_le : 2 ^ (2 * k) ≤ (n + 1) * 2 ^ n := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, Nat.mul_zero, pow_zero]
      exact Nat.mul_pos (Nat.succ_pos n) (pow_pos (by decide) n)
    · have hmin := Nat.find_min hex (m := k - 1) (Nat.sub_lt hkpos (by decide))
      have hlt := Nat.lt_of_not_ge hmin
      have hpow_eq : 4 * (2 ^ (k - 1)) ^ 2 = 2 ^ (2 * k) := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
        congr 1
        omega
      rw [hpow_eq] at hlt
      exact Nat.le_of_lt hlt
  have hpos_k : 0 < 2 ^ (2 * k) := pow_pos (by decide) (2 * k)
  have hmul_eq : 2 ^ (2 * (n - k)) * 2 ^ (2 * k) = (2 ^ n) ^ 2 := by
    rw [← pow_add, show 2 * (n - k) + 2 * k = n * 2 by omega, pow_mul]
  have hco_sq : (n + 1) * 2 ^ n ≤ 4 * ((k + 1) * 2 ^ (n - k)) ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos_k
    calc
      ((n + 1) * 2 ^ n) * 2 ^ (2 * k)
          ≤ ((n + 1) * 2 ^ n) * ((n + 1) * 2 ^ n) := Nat.mul_le_mul_left _ hk_pow_le
      _ = (n + 1) ^ 2 * (2 ^ n) ^ 2 := by ring
      _ ≤ (4 * (k + 1) ^ 2) * (2 ^ n) ^ 2 := Nat.mul_le_mul_right _ hlin_sq
      _ = (4 * (k + 1) ^ 2) * (2 ^ (2 * (n - k)) * 2 ^ (2 * k)) := by rw [hmul_eq]
      _ = (4 * ((k + 1) * 2 ^ (n - k)) ^ 2) * 2 ^ (2 * k) := by
            rw [mul_pow, ← pow_mul, show (n - k) * 2 = 2 * (n - k) by ring]; ring
  exact ⟨k, hk_le_n, hk_spec, hco_sq⟩

/-- **Indzhev–Kiefer Theorem 10 (`thm:key-graph`):**
1. Any graph on `V` has `(#cliques)^2 ≤ (|V| + 1) * 2 ^ |V|` or
   `(#cocliques)^2 ≤ (|V| + 1) * 2 ^ |V|` (equivalently `(min #cliques #cocliques)^2 ≤ ...`).
2. For every `n ≥ 0`, `splitGraph n k` has at least `(1/2) * sqrt(n + 1) * 2^{n/2}` cliques and
   cocliques in pure squared `Nat` form (`(n + 1) * 2 ^ n ≤ 4 * (#cliques)^2` and
   `(n + 1) * 2 ^ n ≤ 4 * (#cocliques)^2`). -/
theorem ik22_theorem10_graph_clique_coclique_bounds :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : IKGraph V),
      G.cliques.card ^ 2 ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V ∨
        G.cocliques.card ^ 2 ≤ (Fintype.card V + 1) * 2 ^ Fintype.card V) ∧
    (∀ n : ℕ, ∃ G : IKGraph (Fin n),
      (n + 1) * 2 ^ n ≤ 4 * G.cliques.card ^ 2 ∧
      (n + 1) * 2 ^ n ≤ 4 * G.cocliques.card ^ 2) := by
  refine ⟨fun G => cliques_or_cocliques_sq_le G, fun n => ?_⟩
  obtain ⟨k, hk, hcl_k, hco_k⟩ := ik_optimal_split_k n
  refine ⟨splitGraph n k, ?_, ?_⟩
  · have hge := splitGraph_cliques_ge hk
    exact hcl_k.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hge 2))
  · have hge := splitGraph_cocliques_ge hk
    exact hco_k.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hge 2))

end Theorem10

end PNP.IK22CliqueCocliqueProductBound
