/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19ComposableTensorNetworkCore

/-!
# AKK '19 Module 2C-1: Branchwidth Homomorphism Contraction Evaluation & Stage-Fold Helpers

This helper module provides the inductive subnetwork bundle (`HomSubNet`), leaf construction
(`homSubNet_of_leaf`), arithmetic & stage-folding lemmas (`homNode_arith`,
`homNode_stageAB_fold`, `homNode_stageD_fold`), and exact tensor evaluation lemmas
(`homNode_evalLR0`, `homNode_evalCore`) supporting `arXiv Lemma 5.6` in
`PNP.AKK19BranchwidthHomomorphismContractionCore`, following Section 5.3 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19BranchwidthEvalHelpersCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.HK71BilinearTensorRankCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.AKK19ParametricMatMulYatesRyserCore
open PNP.AKK19ComposableTensorNetworkCore

/-! ## Section 1: Finite Index Cardinality, Arithmetic, & Generic Stage-Folding Lemmas -/

private theorem fin_filter_lt_card {m k : Nat} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m => i.1 < k).card = k := by
  have hEq : (Finset.univ.filter fun i : Fin m => i.1 < k) =
      (Finset.range k).attach.image fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
    exact ⟨fun h => ⟨⟨i.1, Finset.mem_range.mpr h⟩, rfl⟩,
      fun ⟨⟨x, hx⟩, hEq⟩ => by
        have := congrArg Fin.val hEq; dsimp at this; rw [← this]; exact Finset.mem_range.mp hx⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private theorem fin_filter_ge_card {m k : Nat} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m => k ≤ i.1).card = m - k := by
  have hSum : (Finset.univ.filter fun i : Fin m => i.1 < k).card +
      (Finset.univ.filter fun i : Fin m => k ≤ i.1).card = m := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
    have hU : (Finset.univ.filter fun i : Fin m => i.1 < k) ∪
        (Finset.univ.filter fun i : Fin m => k ≤ i.1) = Finset.univ := by
      ext i; simp; omega
    rw [hU, Finset.card_univ, Fintype.card_fin]
  rw [fin_filter_lt_card hk] at hSum
  omega

private theorem modePos_val_eq_of_eq {M : Type} {J : ModeTyping M} {S : Finset M}
    (p : ModePos J S) {a b : M} (h : a = b) (ha : a ∈ S) (hb : b ∈ S) :
    (p ⟨a, ha⟩).1 = (p ⟨b, hb⟩).1 := by
  subst h; rfl

private theorem mul_ite_one_zero {R : Type} [CommRing R] (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : R) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Arithmetic inequalities governing Stage A/B/C/D intermediate boundary volumes at an internal
branch-decomposition node with 3-way cut counts `(a, b, c, u)` bounded by width `w`. -/
theorem homNode_arith {q d a b c u w : Nat} (hd : q * q ≤ d) (hd1 : 1 ≤ d)
    (hab : a + b + u ≤ w) (hbc : b + c + u ≤ w) (hac : a + c + u ≤ w) :
    let m := min a (min b c)
    let F := d ^ m * q ^ ((a - m) + (b - m) + (c - m) + u)
    F * F ≤ d ^ w ∧
    (∀ j rem, j ≤ m → d ^ j * q ^ (2 * (m - j) + rem) ≤ d ^ m * q ^ rem) ∧
    (∀ j rem, j ≤ m → d ^ (m - j) * q ^ (2 * j + rem) ≤ d ^ m * q ^ rem) := by
  intro m F
  have hQ2 : q ^ 2 ≤ d := by rw [Nat.pow_two]; exact hd
  refine ⟨?_, ?_, ?_⟩
  · have hExp : (a - m) + (b - m) + (c - m) + u + 2 * m ≤ w := by omega
    calc F * F
        = (d ^ m * q ^ ((a - m) + (b - m) + (c - m) + u)) ^ 2 := (Nat.pow_two F).symm
      _ = d ^ (2 * m) * (q ^ 2) ^ ((a - m) + (b - m) + (c - m) + u) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m 2,
              Nat.mul_comm ((a - m) + (b - m) + (c - m) + u) 2, Nat.pow_mul q]
      _ ≤ d ^ (2 * m) * d ^ ((a - m) + (b - m) + (c - m) + u) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ2 _)
      _ = d ^ ((a - m) + (b - m) + (c - m) + u + 2 * m) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ d ^ w := Nat.pow_le_pow_right hd1 hExp
  · intro j rem hj
    calc d ^ j * q ^ (2 * (m - j) + rem)
        = d ^ j * (q ^ 2) ^ (m - j) * q ^ rem := by rw [Nat.pow_add, Nat.pow_mul]; ring
      _ ≤ d ^ j * d ^ (m - j) * q ^ rem :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ2 _))
      _ = d ^ m * q ^ rem := by rw [← Nat.pow_add, Nat.add_sub_cancel' hj]
  · intro j rem hj
    calc d ^ (m - j) * q ^ (2 * j + rem)
        = d ^ (m - j) * (q ^ 2) ^ j * q ^ rem := by rw [Nat.pow_add, Nat.pow_mul]; ring
      _ ≤ d ^ (m - j) * d ^ j * q ^ rem :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ2 _))
      _ = d ^ m * q ^ rem := by rw [← Nat.pow_add, Nat.sub_add_cancel hj]

/-- Generic stage-folding lemma covering Stages A (`vα`) and B (`vβ`):
folds `m` degree-3 vertices `vs[i]` (each incident to `{m1 i, m2 i, rM i}`, where `m1 i` and
`m2 i` are `q`-modes exclusive to `leafSet T0 ∪ {vs[i]}` and `rM i` is a `d`-mode) into a
socket-bearing base tree `T0` whose boundary is covered by `{m1 i, m2 i | i} ∪ Q_rem`, achieving
`amortizedCost ≤ max (amortizedCost T0) F`, `treeCost ≤ max (treeCost T0) (d * F)`, and final
boundary `⊆ Q_rem ∪ {rM i | i}`. -/
theorem homNode_stageAB_fold {R M : Type} [DecidableEq M] {J : ModeTyping M}
    {q d m rem F : Nat} (hq1 : 1 ≤ q) (hd1 : 1 ≤ d)
    (hArith : ∀ j, j ≤ m → d ^ j * q ^ (2 * (m - j) + rem) ≤ F)
    (D : HyperTensorNet R J) (sockSet : Finset Nat) (T0 : BTree Nat)
    (hSock0 : (leafSet T0 ∩ sockSet).Nonempty)
    (vOf : Fin m → Nat) (m1 m2 rM : Fin m → M) (Q_rem : Finset M)
    (hVNoSock : ∀ i : Fin m, vOf i ∉ sockSet)
    (hIncV : ∀ i : Fin m, D.inc (vOf i) = {m1 i, m2 i, rM i})
    (hLenQ : (∀ i, J.len (m1 i) = q ∧ J.len (m2 i) = q) ∧ ∀ e ∈ Q_rem, J.len e = q)
    (hLenD : ∀ i, J.len (rM i) = d)
    (hCardQRem : Q_rem.card ≤ rem)
    (hBnd0 : D.subBoundary (leafSet T0) ⊆
      Finset.univ.image m1 ∪ Finset.univ.image m2 ∪ Q_rem)
    (hExcl1 : ∀ i : Fin m, m1 i ∉ D.boundary ∧
      ∀ z ∈ D.verts \ (leafSet T0 ∪ {vOf i}), m1 i ∉ D.inc z)
    (hExcl2 : ∀ i : Fin m, m2 i ∉ D.boundary ∧
      ∀ z ∈ D.verts \ (leafSet T0 ∪ {vOf i}), m2 i ∉ D.inc z) :
    let vList : List Nat := (List.finRange m).map vOf
    let T' := foldLeftBTree.foldLeftBTreeAux T0 vList
    D.subBoundary (leafSet T') ⊆ Q_rem ∪ Finset.univ.image rM ∧
    D.amortizedCost sockSet T' ≤ max (D.amortizedCost sockSet T0) F ∧
    D.treeCost T' ≤ max (D.treeCost T0) (d * F) := by
  intro vList T'
  have hPrefix : ∀ k (hk : k ≤ m),
      let Wk := leafSet T0 ∪ (vList.take k).toFinset
      let Dk := (Finset.univ.filter (fun i : Fin m => i.1 < k)).image rM
      let Qk := (Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m1 ∪
        (Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m2 ∪ Q_rem
      D.subBoundary Wk ⊆ Qk ∪ Dk ∧ J.modeVol (Qk ∪ Dk) ≤ F := by
    intro k hk Wk Dk Qk
    have hInTake : ∀ i : Fin m, i.1 < k → vOf i ∈ Wk := fun i hik =>
      Finset.mem_union_right _ (List.mem_toFinset.mpr (by
        rw [show vList.take k = ((List.finRange m).take k).map vOf by simp [vList]]
        refine List.mem_map_of_mem ?_
        rw [List.mem_iff_getElem]; exact ⟨i.1, by simp [hk, hik], by simp⟩))
    have hNotBnd1 : ∀ i : Fin m, i.1 < k → m1 i ∉ D.subBoundary Wk := fun i hik hmem => by
      rcases ((D.mem_subBoundary Wk _).mp hmem).2 with hDB | ⟨z, hzDiff, hIncZ⟩
      · exact (hExcl1 i).1 hDB
      · exact (hExcl1 i).2 z (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzDiff).1,
          fun h => (Finset.mem_sdiff.mp hzDiff).2 (by
            rcases Finset.mem_union.mp h with h0 | hS
            · exact Finset.mem_union_left _ h0
            · rw [Finset.mem_singleton.mp hS]; exact hInTake i hik)⟩) hIncZ
    have hNotBnd2 : ∀ i : Fin m, i.1 < k → m2 i ∉ D.subBoundary Wk := fun i hik hmem => by
      rcases ((D.mem_subBoundary Wk _).mp hmem).2 with hDB | ⟨z, hzDiff, hIncZ⟩
      · exact (hExcl2 i).1 hDB
      · exact (hExcl2 i).2 z (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzDiff).1,
          fun h => (Finset.mem_sdiff.mp hzDiff).2 (by
            rcases Finset.mem_union.mp h with h0 | hS
            · exact Finset.mem_union_left _ h0
            · rw [Finset.mem_singleton.mp hS]; exact hInTake i hik)⟩) hIncZ
    have hSub : D.subBoundary Wk ⊆ Qk ∪ Dk := by
      intro e he
      have hU := D.subBoundary_union_sub (leafSet T0) (vList.take k).toFinset he
      rcases Finset.mem_union.mp hU with h0 | hv
      · rcases Finset.mem_union.mp (hBnd0 h0) with h12 | hQ
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
            by_cases hik : i.1 < k
            · exact False.elim (hNotBnd1 i hik he)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))))
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
            by_cases hik : i.1 < k
            · exact False.elim (hNotBnd2 i hik he)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hQ)
      · obtain ⟨_, z, hz, hIncZ⟩ := (D.mem_subModes _ _).mp (D.subBoundary_sub_subModes _ hv)
        have hzList := List.mem_toFinset.mp (Finset.mem_inter.mp hz).1
        rw [show vList.take k = ((List.finRange m).take k).map vOf by simp [vList]] at hzList
        obtain ⟨i, hiTake, rfl⟩ := List.mem_map.mp hzList
        have hik : i.1 < k := by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hiTake
          have hLen : ((List.finRange m).take k).length = k := by simp [hk]
          have hVal : idx = i.1 := by simpa [hLen] using congrArg Fin.val hget
          omega
        rw [hIncV i] at hIncZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIncZ
        rcases hIncZ with rfl | rfl | rfl
        · exact False.elim (hNotBnd1 i hik he)
        · exact False.elim (hNotBnd2 i hik he)
        · exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩))
    have hVol : J.modeVol (Qk ∪ Dk) ≤ F := by
      have h1 := modeVol_le_of_q_d_partition q d (Qk ∪ Dk) Qk Dk (Finset.Subset.refl _)
        (fun e he => by
          rcases Finset.mem_union.mp he with h12 | hQ
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact (hLenQ.1 i).1
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2; exact (hLenQ.1 i).2
          · exact hLenQ.2 e hQ)
        (fun e he => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hLenD i)
      have hCardDk : Dk.card ≤ k := le_trans Finset.card_image_le (le_of_eq (fin_filter_lt_card hk))
      have hCardQk : Qk.card ≤ 2 * (m - k) + rem := by
        have hU1 := Finset.card_union_le
          ((Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m1 ∪
           (Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m2) Q_rem
        have hU2 := Finset.card_union_le
          ((Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m1)
          ((Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m2)
        have hC1 : ((Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m1).card ≤ m - k :=
          le_trans Finset.card_image_le (le_of_eq (fin_filter_ge_card hk))
        have hC2 : ((Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m2).card ≤ m - k :=
          le_trans Finset.card_image_le (le_of_eq (fin_filter_ge_card hk))
        have hQkLe : Qk.card ≤
            ((Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m1 ∪
             (Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m2).card + Q_rem.card := hU1
        omega
      exact le_trans h1 (le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right hd1 hCardDk)
        (Nat.pow_le_pow_right hq1 hCardQk)) (hArith k hk))
    exact ⟨hSub, hVol⟩
  have hFold := foldLeftBTreeAux_cost_le D sockSet F (d * F) vList T0 hSock0
    (fun z hz => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact hVNoSock i)
    (fun k hk => by
      have hk' : k < m := by simpa [vList] using hk
      have h1 := hPrefix k (Nat.le_of_lt hk')
      have h2 := hPrefix (k + 1) hk'
      refine ⟨le_trans (J.modeVol_mono h1.1) h1.2, le_trans (J.modeVol_mono h2.1) h2.2, ?_⟩
      let ik : Fin m := ⟨k, hk'⟩
      have hGet : vList[k] = vOf ik := by simp [vList, ik]
      have hSing : D.subBoundary {vList[k]} ⊆ {m1 ik, m2 ik, rM ik} := by
        rw [hGet]; intro e he
        obtain ⟨_, z, hz, hIncZ⟩ := (D.mem_subModes _ _).mp (D.subBoundary_sub_subModes _ he)
        rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1, hIncV ik] at hIncZ; exact hIncZ
      let Dk := (Finset.univ.filter (fun i : Fin m => i.1 < k)).image rM
      let Qk := (Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m1 ∪
        (Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image m2 ∪ Q_rem
      have hUSub : D.subBoundary (leafSet T0 ∪ (vList.take k).toFinset) ∪ D.subBoundary {vList[k]} ⊆
          insert (rM ik) (Qk ∪ Dk) := by
        intro e he; rcases Finset.mem_union.mp he with hA | hB
        · exact Finset.mem_insert_of_mem (h1.1 hA)
        · have := hSing hB; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ ik, le_rfl⟩)))))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ ik, le_rfl⟩)))))
          · exact Finset.mem_insert_self _ _
      have hInsLe : J.modeVol (insert (rM ik) (Qk ∪ Dk)) ≤ d * J.modeVol (Qk ∪ Dk) := by
        by_cases hIn : rM ik ∈ Qk ∪ Dk
        · rw [Finset.insert_eq_of_mem hIn]; exact Nat.le_mul_of_pos_left _ hd1
        · have hP : J.modeVol (insert (rM ik) (Qk ∪ Dk)) = J.len (rM ik) * J.modeVol (Qk ∪ Dk) := by
            dsimp only [ModeTyping.modeVol]; exact Finset.prod_insert hIn
          rw [hP, hLenD ik]
      exact le_trans (J.modeVol_mono hUSub) (le_trans hInsLe (Nat.mul_le_mul_left d h1.2)))
  refine ⟨?_, hFold.1, hFold.2⟩
  have hLeafT' : leafSet T' = leafSet T0 ∪ (vList.take m).toFinset := by
    dsimp only [T']
    rw [leafSet, foldLeftBTreeAux_leaves, List.toFinset_append, ← leafSet,
      List.take_of_length_le (by simp [vList])]
  rw [hLeafT']
  refine Finset.Subset.trans (hPrefix m le_rfl).1 ?_
  intro e he
  rcases Finset.mem_union.mp he with hQ | hD
  · rcases Finset.mem_union.mp hQ with h12 | hQr
    · exfalso
      rcases Finset.mem_union.mp h12 with h1 | h2 <;>
        (obtain ⟨i, hi, _⟩ := Finset.mem_image.mp ‹_›; have := (Finset.mem_filter.mp hi).2; have := i.2; omega)
    · exact Finset.mem_union_left _ hQr
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Generic stage-folding lemma for Stage D (`vγ`):
folds `m` degree-3 vertices `vγ i` (incident to `{xO i, zO i, rM i}`, where `rM i` is exclusive
to `leafSet TMid ∪ {vγ i}`) into `TMid` (whose boundary is covered by `Q_remO ∪ {rM i | i}`),
achieving `amortizedCost ≤ max (amortizedCost TMid) F`, `treeCost ≤ max (treeCost TMid) (d * F)`,
and final boundary `⊆ {xO i, zO i | i} ∪ Q_remO`. -/
theorem homNode_stageD_fold {R M : Type} [DecidableEq M] {J : ModeTyping M}
    {q d m rem F : Nat} (hq1 : 1 ≤ q) (hd : q * q ≤ d) (hd1 : 1 ≤ d)
    (hArith : ∀ j, j ≤ m → d ^ (m - j) * q ^ (2 * j + rem) ≤ F)
    (D : HyperTensorNet R J) (sockSet : Finset Nat) (TMid : BTree Nat)
    (hSockMid : (leafSet TMid ∩ sockSet).Nonempty)
    (vOf : Fin m → Nat) (xO zO rM : Fin m → M) (Q_remO : Finset M)
    (hVNoSock : ∀ i : Fin m, vOf i ∉ sockSet)
    (hIncV : ∀ i : Fin m, D.inc (vOf i) = {xO i, zO i, rM i})
    (hLenQ : (∀ i, J.len (xO i) = q ∧ J.len (zO i) = q) ∧ ∀ e ∈ Q_remO, J.len e = q)
    (hLenD : ∀ i, J.len (rM i) = d)
    (hCardQRem : Q_remO.card ≤ rem)
    (hBndMid : D.subBoundary (leafSet TMid) ⊆ Q_remO ∪ Finset.univ.image rM)
    (hExclR : ∀ i : Fin m, rM i ∉ D.boundary ∧
      ∀ z ∈ D.verts \ (leafSet TMid ∪ {vOf i}), rM i ∉ D.inc z) :
    let vList : List Nat := (List.finRange m).map vOf
    let T' := foldLeftBTree.foldLeftBTreeAux TMid vList
    D.subBoundary (leafSet T') ⊆ Finset.univ.image xO ∪ Finset.univ.image zO ∪ Q_remO ∧
    D.amortizedCost sockSet T' ≤ max (D.amortizedCost sockSet TMid) F ∧
    D.treeCost T' ≤ max (D.treeCost TMid) (d * F) := by
  intro vList T'
  have hPrefix : ∀ k (hk : k ≤ m),
      let Wk := leafSet TMid ∪ (vList.take k).toFinset
      let Dk := (Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image rM
      let Qk := (Finset.univ.filter (fun i : Fin m => i.1 < k)).image xO ∪
        (Finset.univ.filter (fun i : Fin m => i.1 < k)).image zO ∪ Q_remO
      D.subBoundary Wk ⊆ Qk ∪ Dk ∧ J.modeVol (Qk ∪ Dk) ≤ F := by
    intro k hk Wk Dk Qk
    have hInTake : ∀ i : Fin m, i.1 < k → vOf i ∈ Wk := fun i hik =>
      Finset.mem_union_right _ (List.mem_toFinset.mpr (by
        rw [show vList.take k = ((List.finRange m).take k).map vOf by simp [vList]]
        refine List.mem_map_of_mem ?_
        rw [List.mem_iff_getElem]; exact ⟨i.1, by simp [hk, hik], by simp⟩))
    have hNotBndR : ∀ i : Fin m, i.1 < k → rM i ∉ D.subBoundary Wk := fun i hik hmem => by
      rcases ((D.mem_subBoundary Wk _).mp hmem).2 with hDB | ⟨z, hzDiff, hIncZ⟩
      · exact (hExclR i).1 hDB
      · exact (hExclR i).2 z (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzDiff).1,
          fun h => (Finset.mem_sdiff.mp hzDiff).2 (by
            rcases Finset.mem_union.mp h with h0 | hS
            · exact Finset.mem_union_left _ h0
            · rw [Finset.mem_singleton.mp hS]; exact hInTake i hik)⟩) hIncZ
    have hSub : D.subBoundary Wk ⊆ Qk ∪ Dk := by
      intro e he
      have hU := D.subBoundary_union_sub (leafSet TMid) (vList.take k).toFinset he
      rcases Finset.mem_union.mp hU with h0 | hv
      · rcases Finset.mem_union.mp (hBndMid h0) with hQ | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hQ)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
          by_cases hik : i.1 < k
          · exact False.elim (hNotBndR i hik he)
          · exact Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
      · obtain ⟨_, z, hz, hIncZ⟩ := (D.mem_subModes _ _).mp (D.subBoundary_sub_subModes _ hv)
        have hzList := List.mem_toFinset.mp (Finset.mem_inter.mp hz).1
        rw [show vList.take k = ((List.finRange m).take k).map vOf by simp [vList]] at hzList
        obtain ⟨i, hiTake, rfl⟩ := List.mem_map.mp hzList
        have hik : i.1 < k := by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hiTake
          have hLen : ((List.finRange m).take k).length = k := by simp [hk]
          have hVal : idx = i.1 := by simpa [hLen] using congrArg Fin.val hget
          omega
        rw [hIncV i] at hIncZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIncZ
        rcases hIncZ with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩))))
        · exact False.elim (hNotBndR i hik he)
    have hVol : J.modeVol (Qk ∪ Dk) ≤ F := by
      have h1 := modeVol_le_of_q_d_partition q d (Qk ∪ Dk) Qk Dk (Finset.Subset.refl _)
        (fun e he => by
          rcases Finset.mem_union.mp he with h12 | hQ
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact (hLenQ.1 i).1
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2; exact (hLenQ.1 i).2
          · exact hLenQ.2 e hQ)
        (fun e he => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hLenD i)
      have hCardDk : Dk.card ≤ m - k := le_trans Finset.card_image_le (le_of_eq (fin_filter_ge_card hk))
      have hCardQk : Qk.card ≤ 2 * k + rem := by
        have hU1 := Finset.card_union_le
          ((Finset.univ.filter (fun i : Fin m => i.1 < k)).image xO ∪
           (Finset.univ.filter (fun i : Fin m => i.1 < k)).image zO) Q_remO
        have hU2 := Finset.card_union_le
          ((Finset.univ.filter (fun i : Fin m => i.1 < k)).image xO)
          ((Finset.univ.filter (fun i : Fin m => i.1 < k)).image zO)
        have hC1 : ((Finset.univ.filter (fun i : Fin m => i.1 < k)).image xO).card ≤ k :=
          le_trans Finset.card_image_le (le_of_eq (fin_filter_lt_card hk))
        have hC2 : ((Finset.univ.filter (fun i : Fin m => i.1 < k)).image zO).card ≤ k :=
          le_trans Finset.card_image_le (le_of_eq (fin_filter_lt_card hk))
        have hQkLe : Qk.card ≤
            ((Finset.univ.filter (fun i : Fin m => i.1 < k)).image xO ∪
             (Finset.univ.filter (fun i : Fin m => i.1 < k)).image zO).card + Q_remO.card := hU1
        omega
      exact le_trans h1 (le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right hd1 hCardDk)
        (Nat.pow_le_pow_right hq1 hCardQk)) (hArith k hk))
    exact ⟨hSub, hVol⟩
  have hFold := foldLeftBTreeAux_cost_le D sockSet F (d * F) vList TMid hSockMid
    (fun z hz => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact hVNoSock i)
    (fun k hk => by
      have hk' : k < m := by simpa [vList] using hk
      have h1 := hPrefix k (Nat.le_of_lt hk')
      have h2 := hPrefix (k + 1) hk'
      refine ⟨le_trans (J.modeVol_mono h1.1) h1.2, le_trans (J.modeVol_mono h2.1) h2.2, ?_⟩
      let ik : Fin m := ⟨k, hk'⟩
      have hGet : vList[k] = vOf ik := by simp [vList, ik]
      have hSing : D.subBoundary {vList[k]} ⊆ {xO ik, zO ik, rM ik} := by
        rw [hGet]; intro e he
        obtain ⟨_, z, hz, hIncZ⟩ := (D.mem_subModes _ _).mp (D.subBoundary_sub_subModes _ he)
        rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1, hIncV ik] at hIncZ; exact hIncZ
      let Dk := (Finset.univ.filter (fun i : Fin m => k ≤ i.1)).image rM
      let Qk := (Finset.univ.filter (fun i : Fin m => i.1 < k)).image xO ∪
        (Finset.univ.filter (fun i : Fin m => i.1 < k)).image zO ∪ Q_remO
      have hUSub : D.subBoundary (leafSet TMid ∪ (vList.take k).toFinset) ∪ D.subBoundary {vList[k]} ⊆
          insert (xO ik) (insert (zO ik) (Qk ∪ Dk)) := by
        intro e he; rcases Finset.mem_union.mp he with hA | hB
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h1.1 hA))
        · have := hSing hB; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ ik, le_rfl⟩))))
      have hInsQ : ∀ (e0 : M) (S : Finset M), J.len e0 = q → J.modeVol (insert e0 S) ≤ q * J.modeVol S := by
        intro e0 S hL0
        by_cases hIn : e0 ∈ S
        · rw [Finset.insert_eq_of_mem hIn]; exact Nat.le_mul_of_pos_left _ hq1
        · have hP : J.modeVol (insert e0 S) = J.len e0 * J.modeVol S := by
            dsimp only [ModeTyping.modeVol]; exact Finset.prod_insert hIn
          rw [hP, hL0]
      calc J.modeVol (D.subBoundary (leafSet TMid ∪ (vList.take k).toFinset) ∪ D.subBoundary {vList[k]})
          ≤ J.modeVol (insert (xO ik) (insert (zO ik) (Qk ∪ Dk))) := J.modeVol_mono hUSub
        _ ≤ q * J.modeVol (insert (zO ik) (Qk ∪ Dk)) := hInsQ _ _ (hLenQ.1 ik).1
        _ ≤ q * (q * J.modeVol (Qk ∪ Dk)) := Nat.mul_le_mul_left q (hInsQ _ _ (hLenQ.1 ik).2)
        _ = (q * q) * J.modeVol (Qk ∪ Dk) := by ring
        _ ≤ d * F := Nat.mul_le_mul hd h1.2)
  refine ⟨?_, hFold.1, hFold.2⟩
  have hLeafT' : leafSet T' = leafSet TMid ∪ (vList.take m).toFinset := by
    dsimp only [T']
    rw [leafSet, foldLeftBTreeAux_leaves, List.toFinset_append, ← leafSet,
      List.take_of_length_le (by simp [vList])]
  rw [hLeafT']
  refine Finset.Subset.trans (hPrefix m le_rfl).1 ?_
  intro e he
  rcases Finset.mem_union.mp he with hQ | hD
  · rcases Finset.mem_union.mp hQ with h12 | hQr
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_right _ hQr
  · exfalso; obtain ⟨i, hi, _⟩ := Finset.mem_image.mp hD
    have := (Finset.mem_filter.mp hi).2; have := i.2; omega

/-! ## Section 2: Inductive Subnetwork Package & Node Composition -/

/-- Bundled inductive data for a subtree `t : BTree (Fin P.numE)` in the branch-decomposition
contraction network for `homCountMap R P q hq1`. -/
structure HomSubNet {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq1 : 1 ≤ q) (hd1 : 1 ≤ d) (w : Nat) (t : BTree (Fin P.numE)) (v0 m0 : Nat)
    (cutMode : Fin P.numV → Nat) where
  core : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
  hB : core.boundary = t.leaves.toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
    (cutBoundary P t.leaves).toFinset.image
      (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))
  v1 : Nat
  m1 : Nat
  T_core : BTree (Nat ⊕ Fin P.numE)
  M_int : Nat
  hv01 : v0 ≤ v1
  hm01 : m0 ≤ m1
  hMIntPos : 1 ≤ M_int
  hMIntSq : M_int * M_int ≤ d ^ w
  hVSub : core.verts ⊆ Finset.Ico v0 v1
  hInrM : ∀ n : Nat, Sum.inr n ∈ core.modes →
    (∃ v ∈ (cutBoundary P t.leaves).toFinset, cutMode v = n) ∨ n ∈ Finset.Ico m0 m1
  hInlM : ∀ p : Fin P.numE × Fin P.numV, Sum.inl p ∈ core.modes → p.1 ∈ t.leaves ∧ P.inc p.1 p.2 = true
  hLoop : core.IsLoopless
  hEval : ∀ i : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
      core.boundary,
    core.evalTensor i =
      if (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ t.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ t.leaves)
            (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
            (i ⟨Sum.inl (e₁, v), hB.symm ▸ Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr he1,
                Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩)⟩).1 =
            (i ⟨Sum.inl (e₂, v), hB.symm ▸ Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr he2,
                Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩)⟩).1) ∧
         (∀ (e : Fin P.numE) (he : e ∈ t.leaves) (v : Fin P.numV)
            (hv : P.inc e v = true) (hvc : v ∈ (cutBoundary P t.leaves).toFinset),
            (i ⟨Sum.inl (e, v), hB.symm ▸ Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
                Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)⟩).1 =
            (i ⟨Sum.inr (cutMode v), hB.symm ▸ Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hvc)⟩).1)
      then 1 else 0
  hTNd : T_core.leaves.Nodup
  hTL : T_core.leaves.toFinset = core.verts.image Sum.inl ∪ t.leaves.toFinset.image Sum.inr
  hCost : ∀ (D : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)))
      (sockId : Fin P.numE → Nat) (sockSet : Finset Nat),
    (∀ e ∈ t.leaves, sockId e ∈ D.verts ∧ D.inc (sockId e) = embedModes (homEdgeSocket P e)) →
    (∀ u ∈ core.verts, u ∈ D.verts ∧ D.inc u = core.inc u) →
    (∀ e₁ ∈ t.leaves, ∀ e₂ ∈ t.leaves, sockId e₁ = sockId e₂ → e₁ = e₂) →
    (∀ e ∈ t.leaves, ∀ u ∈ core.verts, sockId e ≠ u) →
    (∀ u ∈ core.verts, u ∉ sockSet) →
    (∀ e ∈ t.leaves, sockId e ∈ sockSet) →
    (∀ v ∈ (cutBoundary P t.leaves).toFinset, Sum.inr (cutMode v) ∈ D.boundary ∨
      ∃ z ∈ D.verts \ (core.verts ∪ t.leaves.toFinset.image sockId), Sum.inr (cutMode v) ∈ D.inc z) →
    (∀ m ∈ core.modes,
      m ∉ (cutBoundary P t.leaves).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) →
      m ∉ D.boundary ∧
      ∀ z ∈ D.verts \ (core.verts ∪ t.leaves.toFinset.image sockId), m ∉ D.inc z) →
    let T := btreeMap (Sum.elim id sockId) T_core
    let M_leaf := Finset.univ.sup (fun e' : Fin P.numE => q ^ (P.incVerts e').length)
    D.subBoundary (leafSet T) =
      (cutBoundary P t.leaves).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) ∧
    D.amortizedCost sockSet T ≤ max M_leaf M_int ∧
    D.treeCost T ≤ d * max M_leaf M_int

/-- Leaf case of the inductive `HomSubNet` construction for a single hyperedge `e : Fin P.numE`. -/
theorem homSubNet_of_leaf {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d) (w : Nat) (e : Fin P.numE) (v0 m0 : Nat)
    (cutMode : Fin P.numV → Nat)
    (hCutEven : ∀ v ∈ (cutBoundary P [e]).toFinset, cutMode v % 2 = 0)
    (hCutLt : ∀ v ∈ (cutBoundary P [e]).toFinset, cutMode v < m0) :
    Nonempty (HomSubNet (R := R) P (by omega : 1 ≤ q) (by nlinarith : 1 ≤ d) w (.leaf e) v0 m0 cutMode) := by
  have hq1 : 1 ≤ q := by omega
  have hd1 : 1 ≤ d := by nlinarith
  obtain ⟨core, hB, v1, m1, T_core, hv01, hm01, hVSub, hInrM, hInlM, hLoop, hEval, hTNd, hTL, hCost⟩ :=
    homSubNet_leaf (R := R) P hq hd e v0 m0 cutMode hCutEven hCutLt
  have hSockEq : (BTree.leaf e).leaves.toFinset.biUnion (fun e' => embedModes (homEdgeSocket P e')) =
      embedModes (homEdgeSocket P e) := by simp [BTree.leaves]
  have hB' : core.boundary = (BTree.leaf e).leaves.toFinset.biUnion (fun e' => embedModes (homEdgeSocket P e')) ∪
      (cutBoundary P (BTree.leaf e).leaves).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
    rw [hSockEq]; exact hB
  refine ⟨{
    core := core
    hB := hB'
    v1 := v1
    m1 := m1
    T_core := T_core
    M_int := 1
    hv01 := hv01
    hm01 := hm01
    hMIntPos := le_rfl
    hMIntSq := by simpa using Nat.one_le_pow w d hd1
    hVSub := hVSub
    hInrM := hInrM
    hInlM := fun p hp => by obtain ⟨rfl, hi⟩ := hInlM p hp; exact ⟨List.mem_singleton_self _, hi⟩
    hLoop := hLoop
    hEval := fun i => by
      rw [hEval i]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; apply h2; refine ⟨?_, ?_⟩
        · intro e₁ he1 e₂ he2 v hv1 hv2
          have he1' : e₁ = e := List.mem_singleton.mp he1
          have he2' : e₂ = e := List.mem_singleton.mp he2
          subst he1'; subst he2'; rfl
        · intro e' he' v hv hvc
          have heEq : e' = e := List.mem_singleton.mp he'
          subst heEq; exact h1 v hvc
      · exfalso; apply h1; intro v hvc
        have hIncV : P.inc e v = true := by
          obtain ⟨⟨e', he', hi'⟩, _⟩ := (mem_cutBoundary_iff P [e] v).mp (List.mem_toFinset.mp hvc)
          rw [List.mem_singleton.mp he'] at hi'; exact hi'
        exact h3.2 e (List.mem_singleton_self e) v hIncV hvc
      · rfl
    hTNd := hTNd
    hTL := by simpa [BTree.leaves] using hTL
    hCost := fun D sockId sockSet hS hC _ hDisj hCNS hSS hBA hIC => by
      have hImgEq : ([e] : List (Fin P.numE)).toFinset.image sockId = {sockId e} := by simp
      exact hCost D sockId sockSet (hS e List.mem_cons_self) hC (hDisj e List.mem_cons_self)
        hCNS (hSS e List.mem_cons_self)
        (fun v hvc => by simpa [BTree.leaves, hImgEq] using hBA v hvc)
        (fun m hm hnc => by simpa [BTree.leaves, hImgEq] using hIC m hm hnc)
  }⟩

/-- Unified exclusivity helper for the four split internal modes (`xLM, yLM, yRM, zRM`) of a
node's matrix-multiplication gadget batch inside any ambient network `D`. -/
theorem homNode_splitMode_excl {R : Type} [CommRing R] (P : FiniteHypergraph)
    {q d : Nat} (hq1 : 1 ≤ q) (hd1 : 1 ≤ d)
    (D : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)))
    (VAll VKeep : Finset Nat) (vVert : Nat)
    (eMode : (Fin P.numE × Fin P.numV) ⊕ Nat)
    (hOutAll : eMode ∉ D.boundary ∧ ∀ z ∈ D.verts \ VAll, eMode ∉ D.inc z)
    (hInAll : ∀ z ∈ VAll, z ∉ VKeep → z ≠ vVert → eMode ∉ D.inc z) :
    eMode ∉ D.boundary ∧ ∀ z ∈ D.verts \ (VKeep ∪ {vVert}), eMode ∉ D.inc z := by
  refine ⟨hOutAll.1, fun z hzDiff => ?_⟩
  obtain ⟨hzV, hzNK⟩ := Finset.mem_sdiff.mp hzDiff
  by_cases hzAll : z ∈ VAll
  · exact hInAll z hzAll (fun h => hzNK (Finset.mem_union_left _ h))
      (fun h => hzNK (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  · exact hOutAll.2 z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩)

open Classical in
/-- Helper proving `core_lr0.evalTensor` for the first merge `core_l ∪ core_r` eliminating
unmatched crossing modes `shYZSet = remCyz.image (Sum.inr ∘ shYZ)`. -/
theorem homNode_evalLR0 {R : Type} [CommRing R] (P : FiniteHypergraph) {q d w : Nat}
    (hq1 : 1 ≤ q) (hd1 : 1 ≤ d)
    (l r : BTree (Fin P.numE))
    (hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False)
    (v1 m1 v2 m2 : Nat) (cutMode cutMode_l cutMode_r : Fin P.numV → Nat)
    (L : HomSubNet (R := R) P hq1 hd1 w l v1 m1 cutMode_l)
    (Rnet : HomSubNet (R := R) P hq1 hd1 w r v2 m2 cutMode_r)
    (hDisjV_lr : Disjoint L.core.verts Rnet.core.verts)
    (hIntL_disj_R : Disjoint (L.core.modes \ L.core.boundary) Rnet.core.modes)
    (hIntR_disj_L : Disjoint (Rnet.core.modes \ Rnet.core.boundary) L.core.modes)
    {m : Nat} (vy : Fin m → Fin P.numV) (shYZ : Fin P.numV → Nat)
    (hShEven : ∀ v : Fin P.numV, shYZ v % 2 = 0)
    (hShInj : Function.Injective shYZ)
    (hCutLInj : ∀ v₁ ∈ (cutBoundary P l.leaves).toFinset, ∀ v₂ ∈ (cutBoundary P l.leaves).toFinset,
      cutMode_l v₁ = cutMode_l v₂ → v₁ = v₂)
    (hCutRInj : ∀ v₁ ∈ (cutBoundary P r.leaves).toFinset, ∀ v₂ ∈ (cutBoundary P r.leaves).toFinset,
      cutMode_r v₁ = cutMode_r v₂ → v₁ = v₂)
    (hCutEq_rem : ∀ v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset,
      (∀ i : Fin m, vy i ≠ v) → cutMode_l v = shYZ v ∧ cutMode_r v = shYZ v)
    (hCutEq_xyz : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
        (cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset,
      cutMode_l v = cutMode v ∧ cutMode_r v = cutMode v) :
    let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
    let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
    let C_y := (cutBoundary P l.leaves).toFinset
    let C_z := (cutBoundary P r.leaves).toFinset
    let remCyz := ((C_y ∩ C_z) \ C_x).filter fun v => ∀ i : Fin m, vy i ≠ v
    let shYZSet : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) := remCyz.image fun v => Sum.inr (shYZ v)
    let B_mid := (L.core.boundary ∪ Rnet.core.boundary) \ shYZSet
    let core_lr0 := disjointUnionCore L.core Rnet.core hDisjV_lr B_mid Finset.sdiff_subset
    shYZSet ⊆ L.core.boundary ∩ Rnet.core.boundary ∧
    ∀ pMid : ModePos J_ext core_lr0.boundary,
      core_lr0.evalTensor pMid =
        if (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves)
              (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (∀ i : Fin m, vy i ≠ v) →
              (pMid ⟨Sum.inl (e₁, v), Finset.mem_sdiff.mpr ⟨by
                rcases List.mem_append.mp he1 with h | h
                · exact Finset.mem_union_left _ (L.hB.symm ▸ Finset.mem_union_left _
                    (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr h,
                      Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩))
                · exact Finset.mem_union_right _ (Rnet.hB.symm ▸ Finset.mem_union_left _
                    (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr h,
                      Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩)),
                fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩⟩).1 =
              (pMid ⟨Sum.inl (e₂, v), Finset.mem_sdiff.mpr ⟨by
                rcases List.mem_append.mp he2 with h | h
                · exact Finset.mem_union_left _ (L.hB.symm ▸ Finset.mem_union_left _
                    (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr h,
                      Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩))
                · exact Finset.mem_union_right _ (Rnet.hB.symm ▸ Finset.mem_union_left _
                    (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr h,
                      Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩)),
                fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩⟩).1) ∧
           (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (pMid ⟨Sum.inl (e₁, v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
                (L.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr he1,
                  Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩)),
                fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩⟩).1 =
              (pMid ⟨Sum.inl (e₂, v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
                (L.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr he2,
                  Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩)),
                fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩⟩).1) ∧
           (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ r.leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (pMid ⟨Sum.inl (e₁, v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
                (Rnet.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr he1,
                  Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩)),
                fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩⟩).1 =
              (pMid ⟨Sum.inl (e₂, v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
                (Rnet.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr he2,
                  Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩)),
                fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩⟩).1) ∧
           (∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
              (hvy : v ∈ C_y) (hNotRem : v ∉ remCyz),
              (pMid ⟨Sum.inl (e, v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
                (L.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
                  Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)),
                fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩⟩).1 =
              (pMid ⟨Sum.inr (cutMode_l v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
                (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)),
                fun h => by
                  obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                  obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                  have hwy : w ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).1
                  have hvw : w = v := hCutLInj w hwy v hvy ((hCutEq_rem w hwyz hny).1.trans (Sum.inr.inj hEq))
                  exact hNotRem (hvw ▸ hw)⟩⟩).1) ∧
           (∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
              (hvz : v ∈ C_z) (hNotRem : v ∉ remCyz),
              (pMid ⟨Sum.inl (e, v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
                (Rnet.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
                  Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)),
                fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩⟩).1 =
              (pMid ⟨Sum.inr (cutMode_r v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
                (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz)),
                fun h => by
                  obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                  obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                  have hwz : w ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).2
                  have hvw : w = v := hCutRInj w hwz v hvz ((hCutEq_rem w hwyz hny).2.trans (Sum.inr.inj hEq))
                  exact hNotRem (hvw ▸ hw)⟩⟩).1)
        then 1 else 0 := by
  intro J_ext C_x C_y C_z remCyz shYZSet B_mid core_lr0
  have hShSub : shYZSet ⊆ L.core.boundary ∩ Rnet.core.boundary := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hvyz, hny⟩ := Finset.mem_filter.mp hv
    have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvyz).1).1
    have hvz : v ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvyz).1).2
    refine Finset.mem_inter.mpr ⟨L.hB.symm ▸ Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v, hvy, by rw [(hCutEq_rem v hvyz hny).1]⟩),
      Rnet.hB.symm ▸ Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v, hvz, by rw [(hCutEq_rem v hvyz hny).2]⟩)⟩
  refine ⟨hShSub, fun pMid => ?_⟩
  refine (disjointUnionCore_evalTensor L.core Rnet.core hDisjV_lr B_mid Finset.sdiff_subset
    hIntL_disj_R hIntR_disj_L pMid).trans ?_
  have hExistsEdgeL : ∀ v ∈ C_y, ∃ e ∈ l.leaves, P.inc e v = true := fun v hv =>
    ((mem_cutBoundary_iff P l.leaves v).mp (List.mem_toFinset.mp hv)).1
  have hKMid : (L.core.boundary ∪ Rnet.core.boundary) \ B_mid = shYZSet :=
    Finset.sdiff_sdiff_eq_self (Finset.Subset.trans hShSub
      (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left))
  have hExSh : ∀ mk : {x // x ∈ (L.core.boundary ∪ Rnet.core.boundary) \ B_mid},
      ∃ v ∈ remCyz, mk.1 = Sum.inr (shYZ v) := fun mk => by
    have hInSh : mk.1 ∈ shYZSet := by rw [← hKMid]; exact mk.2
    obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hInSh; exact ⟨v, hv, hEq.symm⟩
  let targetMid : ModePos J_ext ((L.core.boundary ∪ Rnet.core.boundary) \ B_mid) := fun mk =>
    let v := (hExSh mk).choose
    have hvy : v ∈ C_y :=
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hExSh mk).choose_spec.1).1).1).1
    let e₁ := (hExistsEdgeL v hvy).choose
    have hLenEq : J_ext.len (Sum.inl (e₁, v)) = J_ext.len mk.1 := by
      rw [(hExSh mk).choose_spec.2]; change q = homAuxLen q d (shYZ v); simp [homAuxLen, hShEven v]
    Fin.cast hLenEq (pMid ⟨Sum.inl (e₁, v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
      (L.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₁,
        List.mem_toFinset.mpr (hExistsEdgeL v hvy).choose_spec.1,
        Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, (hExistsEdgeL v hvy).choose_spec.2⟩, rfl⟩⟩)),
      fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩⟩)
  have hMemInlL : ∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true),
      (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_mid := fun e he v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (L.hB.symm ▸ Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
        Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)),
      fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩
  have hMemInlR : ∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true),
      (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_mid := fun e he v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Rnet.hB.symm ▸ Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
        Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)),
      fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩
  have hSubL : L.core.boundary ⊆ B_mid ∪ (L.core.boundary ∪ Rnet.core.boundary) \ B_mid := by
    rw [Finset.union_sdiff_of_subset Finset.sdiff_subset]; exact Finset.subset_union_left
  have hSubR : Rnet.core.boundary ⊆ B_mid ∪ (L.core.boundary ∪ Rnet.core.boundary) \ B_mid := by
    rw [Finset.union_sdiff_of_subset Finset.sdiff_subset]; exact Finset.subset_union_right
  have hSummand : ∀ k : ModePos J_ext ((L.core.boundary ∪ Rnet.core.boundary) \ B_mid),
      L.core.evalTensor (gluePos hSubL pMid k) *
      Rnet.core.evalTensor (gluePos hSubR pMid k) =
      if (k = targetMid ∧
          (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves)
             (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
             (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
             (∀ i : Fin m, vy i ≠ v) →
             (pMid ⟨Sum.inl (e₁, v),
               (List.mem_append.mp he1).elim (fun h => hMemInlL e₁ h v hv1) (fun h => hMemInlR e₁ h v hv1)⟩).1 =
             (pMid ⟨Sum.inl (e₂, v),
               (List.mem_append.mp he2).elim (fun h => hMemInlL e₂ h v hv2) (fun h => hMemInlR e₂ h v hv2)⟩).1) ∧
          (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves)
             (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
             (pMid ⟨Sum.inl (e₁, v), hMemInlL e₁ he1 v hv1⟩).1 =
             (pMid ⟨Sum.inl (e₂, v), hMemInlL e₂ he2 v hv2⟩).1) ∧
          (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ r.leaves)
             (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
             (pMid ⟨Sum.inl (e₁, v), hMemInlR e₁ he1 v hv1⟩).1 =
             (pMid ⟨Sum.inl (e₂, v), hMemInlR e₂ he2 v hv2⟩).1) ∧
          (∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
             (hvy : v ∈ C_y) (hNotRem : v ∉ remCyz),
             (pMid ⟨Sum.inl (e, v), hMemInlL e he v hv⟩).1 =
             (pMid ⟨Sum.inr (cutMode_l v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
               (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)),
               fun h => by
                 obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                 obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                 have hwy : w ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).1
                 exact hNotRem (hCutLInj w hwy v hvy ((hCutEq_rem w hwyz hny).1.trans (Sum.inr.inj hEq)) ▸ hw)⟩⟩).1) ∧
          (∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
             (hvz : v ∈ C_z) (hNotRem : v ∉ remCyz),
             (pMid ⟨Sum.inl (e, v), hMemInlR e he v hv⟩).1 =
             (pMid ⟨Sum.inr (cutMode_r v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
               (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz)),
               fun h => by
                 obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                 obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                 have hwz : w ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).2
                 exact hNotRem (hCutRInj w hwz v hvz ((hCutEq_rem w hwyz hny).2.trans (Sum.inr.inj hEq)) ▸ hw)⟩⟩).1))
      then 1 else 0 := by
    intro k
    rw [L.hEval, Rnet.hEval]
    have hGL : ∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
        (hIn : Sum.inl (e, v) ∈ L.core.boundary),
        (gluePos hSubL pMid k ⟨Sum.inl (e, v), hIn⟩).1 =
        (pMid ⟨Sum.inl (e, v), hMemInlL e he v hv⟩).1 := fun e he v hv _ => by
      simp only [gluePos, hMemInlL e he v hv, ↓reduceDIte]; rfl
    have hGR : ∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
        (hIn : Sum.inl (e, v) ∈ Rnet.core.boundary),
        (gluePos hSubR pMid k ⟨Sum.inl (e, v), hIn⟩).1 =
        (pMid ⟨Sum.inl (e, v), hMemInlR e he v hv⟩).1 := fun e he v hv _ => by
      simp only [gluePos, hMemInlR e he v hv, ↓reduceDIte]; rfl
    have hInBL : ∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true),
        (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ L.core.boundary := fun e he v hv =>
      L.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
        Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)
    have hInBR : ∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true),
        (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ Rnet.core.boundary := fun e he v hv =>
      Rnet.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
        Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)
    have hCutBL : ∀ v ∈ C_y, (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ L.core.boundary :=
      fun v hv => L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
    have hCutBR : ∀ v ∈ C_z, (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ Rnet.core.boundary :=
      fun v hv => Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
    have hIff :
        (((∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (gluePos hSubL pMid k ⟨Sum.inl (e₁, v), hInBL e₁ he1 v hv1⟩).1 =
              (gluePos hSubL pMid k ⟨Sum.inl (e₂, v), hInBL e₂ he2 v hv2⟩).1) ∧
          (∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true) (hvy : v ∈ C_y),
              (gluePos hSubL pMid k ⟨Sum.inl (e, v), hInBL e he v hv⟩).1 =
              (gluePos hSubL pMid k ⟨Sum.inr (cutMode_l v), hCutBL v hvy⟩).1)) ∧
         ((∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ r.leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (gluePos hSubR pMid k ⟨Sum.inl (e₁, v), hInBR e₁ he1 v hv1⟩).1 =
              (gluePos hSubR pMid k ⟨Sum.inl (e₂, v), hInBR e₂ he2 v hv2⟩).1) ∧
          (∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true) (hvz : v ∈ C_z),
              (gluePos hSubR pMid k ⟨Sum.inl (e, v), hInBR e he v hv⟩).1 =
              (gluePos hSubR pMid k ⟨Sum.inr (cutMode_r v), hCutBR v hvz⟩).1))) ↔
        (k = targetMid ∧
          (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves)
             (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
             (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
             (∀ i : Fin m, vy i ≠ v) →
             (pMid ⟨Sum.inl (e₁, v),
               (List.mem_append.mp he1).elim (fun h => hMemInlL e₁ h v hv1) (fun h => hMemInlR e₁ h v hv1)⟩).1 =
             (pMid ⟨Sum.inl (e₂, v),
               (List.mem_append.mp he2).elim (fun h => hMemInlL e₂ h v hv2) (fun h => hMemInlR e₂ h v hv2)⟩).1) ∧
          (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves)
             (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
             (pMid ⟨Sum.inl (e₁, v), hMemInlL e₁ he1 v hv1⟩).1 =
             (pMid ⟨Sum.inl (e₂, v), hMemInlL e₂ he2 v hv2⟩).1) ∧
          (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ r.leaves)
             (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
             (pMid ⟨Sum.inl (e₁, v), hMemInlR e₁ he1 v hv1⟩).1 =
             (pMid ⟨Sum.inl (e₂, v), hMemInlR e₂ he2 v hv2⟩).1) ∧
          (∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
             (hvy : v ∈ C_y) (hNotRem : v ∉ remCyz),
             (pMid ⟨Sum.inl (e, v), hMemInlL e he v hv⟩).1 =
             (pMid ⟨Sum.inr (cutMode_l v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
               (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)),
               fun h => by
                 obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                 obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                 have hwy : w ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).1
                 exact hNotRem (hCutLInj w hwy v hvy ((hCutEq_rem w hwyz hny).1.trans (Sum.inr.inj hEq)) ▸ hw)⟩⟩).1) ∧
          (∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
             (hvz : v ∈ C_z) (hNotRem : v ∉ remCyz),
             (pMid ⟨Sum.inl (e, v), hMemInlR e he v hv⟩).1 =
             (pMid ⟨Sum.inr (cutMode_r v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
               (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz)),
               fun h => by
                 obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                 obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                 have hwz : w ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).2
                 exact hNotRem (hCutRInj w hwz v hvz
                   ((hCutEq_rem w hwyz hny).2.trans (Sum.inr.inj hEq)) ▸ hw)⟩⟩).1)) := by
      constructor
      · rintro ⟨⟨hLL, hCL⟩, ⟨hRR, hCR⟩⟩
        have hLL' : ∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves)
            (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
            (pMid ⟨Sum.inl (e₁, v), hMemInlL e₁ he1 v hv1⟩).1 =
            (pMid ⟨Sum.inl (e₂, v), hMemInlL e₂ he2 v hv2⟩).1 := fun e₁ he1 e₂ he2 v hv1 hv2 => by
          have := hLL e₁ he1 e₂ he2 v hv1 hv2
          rw [hGL e₁ he1 v hv1 _, hGL e₂ he2 v hv2 _] at this; exact this
        have hRR' : ∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ r.leaves)
            (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
            (pMid ⟨Sum.inl (e₁, v), hMemInlR e₁ he1 v hv1⟩).1 =
            (pMid ⟨Sum.inl (e₂, v), hMemInlR e₂ he2 v hv2⟩).1 := fun e₁ he1 e₂ he2 v hv1 hv2 => by
          have := hRR e₁ he1 e₂ he2 v hv1 hv2
          rw [hGR e₁ he1 v hv1 _, hGR e₂ he2 v hv2 _] at this; exact this
        have hkEq : k = targetMid := by
          funext mk; apply Fin.ext
          let v := (hExSh mk).choose
          have hvRem : v ∈ remCyz := (hExSh mk).choose_spec.1
          have hmkEq : mk.1 = Sum.inr (shYZ v) := (hExSh mk).choose_spec.2
          obtain ⟨hvyz, hny⟩ := Finset.mem_filter.mp hvRem
          have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvyz).1).1
          let e₁ := (hExistsEdgeL v hvy).choose
          have hVal := hCL e₁ (hExistsEdgeL v hvy).choose_spec.1 v (hExistsEdgeL v hvy).choose_spec.2 hvy
          rw [hGL e₁ (hExistsEdgeL v hvy).choose_spec.1 v (hExistsEdgeL v hvy).choose_spec.2 _] at hVal
          have hNB : (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_mid := by
            rw [(hCutEq_rem v hvyz hny).1]
            exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ hvRem)
          simp only [gluePos, hNB, ↓reduceDIte] at hVal
          have hSub : (⟨Sum.inr (cutMode_l v), Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
              (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)), hNB⟩⟩ :
              {x // x ∈ (L.core.boundary ∪ Rnet.core.boundary) \ B_mid}) = mk :=
            Subtype.ext (by dsimp only; rw [(hCutEq_rem v hvyz hny).1, ← hmkEq])
          have hKmk : (k mk).1 = (pMid ⟨Sum.inl (e₁, v), hMemInlL e₁ (hExistsEdgeL v hvy).choose_spec.1 v
              (hExistsEdgeL v hvy).choose_spec.2⟩).1 := by
            rw [← hSub]; exact hVal.symm
          rw [hKmk]; dsimp only [targetMid, v, e₁]; rw [Fin.val_cast]
        have hBridge : ∀ (eL : Fin P.numE) (heL : eL ∈ l.leaves) (eR : Fin P.numE) (heR : eR ∈ r.leaves)
            (v : Fin P.numV) (hvL : P.inc eL v = true) (hvR : P.inc eR v = true), (∀ i : Fin m, vy i ≠ v) →
            (pMid ⟨Sum.inl (eL, v), hMemInlL eL heL v hvL⟩).1 =
            (pMid ⟨Sum.inl (eR, v), hMemInlR eR heR v hvR⟩).1 := fun eL heL eR heR v hvL hvR hny => by
          have hvy : v ∈ C_y := List.mem_toFinset.mpr ((mem_cutBoundary_iff P l.leaves v).mpr
            ⟨⟨eL, heL, hvL⟩, ⟨eR, fun h => hDisjLR eR h heR, hvR⟩⟩)
          have hvz : v ∈ C_z := List.mem_toFinset.mpr ((mem_cutBoundary_iff P r.leaves v).mpr
            ⟨⟨eR, heR, hvR⟩, ⟨eL, fun h => hDisjLR eL heL h, hvL⟩⟩)
          have hEqCut : cutMode_l v = cutMode_r v := by
            by_cases hvx : v ∈ C_x
            · have hxyz := hCutEq_xyz v (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvx, hvy⟩, hvz⟩)
              exact hxyz.1.trans hxyz.2.symm
            · have hrem := hCutEq_rem v (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvy, hvz⟩, hvx⟩) hny
              exact hrem.1.trans hrem.2.symm
          have h1 := hCL eL heL v hvL hvy; rw [hGL eL heL v hvL _] at h1
          have h2 := hCR eR heR v hvR hvz; rw [hGR eR heR v hvR _] at h2
          by_cases hbm : (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_mid
          · have hbm' : (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_mid := hEqCut ▸ hbm
            simp only [gluePos, hbm, hbm', ↓reduceDIte] at h1 h2
            exact h1.trans ((modePos_val_eq_of_eq pMid (congrArg Sum.inr hEqCut) _ _).trans h2.symm)
          · have hbm' : (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_mid := hEqCut ▸ hbm
            simp only [gluePos, hbm, hbm', ↓reduceDIte] at h1 h2
            exact h1.trans ((modePos_val_eq_of_eq k (congrArg Sum.inr hEqCut) _ _).trans h2.symm)
        refine ⟨hkEq, fun e₁ he1 e₂ he2 v hv1 hv2 hny => ?_, hLL', hRR',
          fun e he v hv hvy hNotRem => ?_, fun e he v hv hvz hNotRem => ?_⟩
        · rcases List.mem_append.mp he1 with h1L | h1R <;> rcases List.mem_append.mp he2 with h2L | h2R
          · exact hLL' e₁ h1L e₂ h2L v hv1 hv2
          · exact hBridge e₁ h1L e₂ h2R v hv1 hv2 hny
          · exact (hBridge e₂ h2L e₁ h1R v hv2 hv1 hny).symm
          · exact hRR' e₁ h1R e₂ h2R v hv1 hv2
        · have hInB : (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_mid :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
              (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)),
              fun h => by
                obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                have hwy : w ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).1
                exact hNotRem (hCutLInj w hwy v hvy ((hCutEq_rem w hwyz hny).1.trans (Sum.inr.inj hEq)) ▸ hw)⟩
          have := hCL e he v hv hvy; rw [hGL e he v hv _] at this
          simp only [gluePos, hInB, ↓reduceDIte] at this; exact this
        · have hInB : (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_mid :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
              (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz)),
              fun h => by
                obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                have hwz : w ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).2
                exact hNotRem (hCutRInj w hwz v hvz ((hCutEq_rem w hwyz hny).2.trans (Sum.inr.inj hEq)) ▸ hw)⟩
          have := hCR e he v hv hvz; rw [hGR e he v hv _] at this
          simp only [gluePos, hInB, ↓reduceDIte] at this; exact this
      · rintro ⟨rfl, hLR, hLL, hRR, hCL, hCR⟩
        refine ⟨⟨fun e₁ he1 e₂ he2 v hv1 hv2 => by
            rw [hGL e₁ he1 v hv1 _, hGL e₂ he2 v hv2 _]; exact hLL e₁ he1 e₂ he2 v hv1 hv2,
          fun e he v hv hvy => ?_⟩,
          ⟨fun e₁ he1 e₂ he2 v hv1 hv2 => by
            rw [hGR e₁ he1 v hv1 _, hGR e₂ he2 v hv2 _]; exact hRR e₁ he1 e₂ he2 v hv1 hv2,
          fun e he v hv hvz => ?_⟩⟩
        · rw [hGL e he v hv _]
          by_cases hRem : v ∈ remCyz
          · obtain ⟨hvyz, hny⟩ := Finset.mem_filter.mp hRem
            have hNB : (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_mid := by
              rw [(hCutEq_rem v hvyz hny).1]
              exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ hRem)
            have hInK : (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈
                (L.core.boundary ∪ Rnet.core.boundary) \ B_mid :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hCutBL v hvy), hNB⟩
            simp only [gluePos, hNB, ↓reduceDIte, targetMid, Fin.val_cast]
            have hEqV : (hExSh ⟨Sum.inr (cutMode_l v), hInK⟩).choose = v := by
              have hSpec := (hExSh ⟨Sum.inr (cutMode_l v), hInK⟩).choose_spec.2
              exact hShInj (((hCutEq_rem v hvyz hny).1.symm.trans (Sum.inr.inj hSpec)).symm)
            have hCast : ∀ (v' : Fin P.numV) (hv' : v' = v) (hvy' : v' ∈ C_y),
                (pMid ⟨Sum.inl ((hExistsEdgeL v' hvy').choose, v'),
                  hMemInlL _ (hExistsEdgeL v' hvy').choose_spec.1 v' (hExistsEdgeL v' hvy').choose_spec.2⟩).1 =
                (pMid ⟨Sum.inl ((hExistsEdgeL v hvy).choose, v),
                  hMemInlL _ (hExistsEdgeL v hvy).choose_spec.1 v (hExistsEdgeL v hvy).choose_spec.2⟩).1 :=
              fun _ hv' _ => by subst hv'; rfl
            rw [hCast _ hEqV (hEqV.symm ▸ hvy)]
            exact hLL e he _ (hExistsEdgeL v hvy).choose_spec.1 v hv (hExistsEdgeL v hvy).choose_spec.2
          · have hInB : (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_mid :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
                (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)),
                fun h => by
                  obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                  obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                  have hwy : w ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).1
                  exact hRem (hCutLInj w hwy v hvy ((hCutEq_rem w hwyz hny).1.trans (Sum.inr.inj hEq)) ▸ hw)⟩
            simp only [gluePos, hInB, ↓reduceDIte]; exact hCL e he v hv hvy hRem
        · rw [hGR e he v hv _]
          by_cases hRem : v ∈ remCyz
          · obtain ⟨hvyz, hny⟩ := Finset.mem_filter.mp hRem
            have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvyz).1).1
            have hNB : (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_mid := by
              rw [(hCutEq_rem v hvyz hny).2]
              exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ hRem)
            have hInK : (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈
                (L.core.boundary ∪ Rnet.core.boundary) \ B_mid :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hCutBR v hvz), hNB⟩
            simp only [gluePos, hNB, ↓reduceDIte, targetMid, Fin.val_cast]
            have hEqV : (hExSh ⟨Sum.inr (cutMode_r v), hInK⟩).choose = v := by
              have hSpec := (hExSh ⟨Sum.inr (cutMode_r v), hInK⟩).choose_spec.2
              exact hShInj (((hCutEq_rem v hvyz hny).2.symm.trans (Sum.inr.inj hSpec)).symm)
            have hCast : ∀ (v' : Fin P.numV) (hv' : v' = v) (hvy' : v' ∈ C_y),
                (pMid ⟨Sum.inl ((hExistsEdgeL v' hvy').choose, v'),
                  hMemInlL _ (hExistsEdgeL v' hvy').choose_spec.1 v' (hExistsEdgeL v' hvy').choose_spec.2⟩).1 =
                (pMid ⟨Sum.inl ((hExistsEdgeL v hvy).choose, v),
                  hMemInlL _ (hExistsEdgeL v hvy).choose_spec.1 v (hExistsEdgeL v hvy).choose_spec.2⟩).1 :=
              fun _ hv' _ => by subst hv'; rfl
            rw [hCast _ hEqV (hEqV.symm ▸ hvy)]
            exact hLR e (List.mem_append_right _ he) _
              (List.mem_append_left _ (hExistsEdgeL v hvy).choose_spec.1) v hv
              (hExistsEdgeL v hvy).choose_spec.2 hny
          · have hInB : (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_mid :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
                (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz)),
                fun h => by
                  obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
                  obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
                  have hwz : w ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).2
                  exact hRem (hCutRInj w hwz v hvz ((hCutEq_rem w hwyz hny).2.trans (Sum.inr.inj hEq)) ▸ hw)⟩
            simp only [gluePos, hInB, ↓reduceDIte]; exact hCR e he v hv hvz hRem
    rw [mul_ite_one_zero]
    exact if_congr hIff rfl rfl
  simp_rw [hSummand]
  exact sum_ite_pin _ targetMid _ _ (fun _ => Iff.rfl)

open Classical in
/-- Existence of the unique pinned `K_mm` assignment `tMM` for `homNode_evalCore`. -/
private theorem homNode_evalCore_target (P : FiniteHypergraph) {q d : Nat}
    (hq1 : 1 ≤ q) (hd1 : 1 ≤ d) (l r : BTree (Fin P.numE))
    (cutMode : Fin P.numV → Nat) {m : Nat} (vx vy vz : Fin m → Fin P.numV)
    (xLM yLM yRM zRM : Fin m → Nat)
    (hCutEven : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v % 2 = 0)
    (hvxMem : ∀ i : Fin m, vx i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P l.leaves).toFinset) \ (cutBoundary P r.leaves).toFinset)
    (hvyMem : ∀ i : Fin m, vy i ∈ ((cutBoundary P l.leaves).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P (l.leaves ++ r.leaves)).toFinset)
    (hvzMem : ∀ i : Fin m, vz i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P l.leaves).toFinset)
    (hSplitEven : ∀ i, xLM i % 2 = 0 ∧ yLM i % 2 = 0 ∧ yRM i % 2 = 0 ∧ zRM i % 2 = 0)
    (hSplitInj : Function.Injective xLM ∧ Function.Injective yLM ∧
      Function.Injective yRM ∧ Function.Injective zRM)
    (hSplitDisj : ∀ i j : Fin m,
      xLM i ≠ yLM j ∧ xLM i ≠ yRM j ∧ xLM i ≠ zRM j ∧
      yLM i ≠ yRM j ∧ yLM i ≠ zRM j ∧ yRM i ≠ zRM j)
    (B_lr0 B_mm B_out : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat))
    (hBOut : B_out = (l.leaves ++ r.leaves).toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)))
    (hBMM : B_mm = Finset.univ.biUnion fun i : Fin m =>
      ({Sum.inr (xLM i), Sum.inr (yLM i), Sum.inr (yRM i), Sum.inr (zRM i),
        Sum.inr (cutMode (vx i)), Sum.inr (cutMode (vz i))} : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat)))
    (hKMM_sub : (B_lr0 ∪ B_mm) \ B_out ⊆ B_lr0 ∩ B_mm)
    (i : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)) B_out) :
    let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
    let C_y := (cutBoundary P l.leaves).toFinset
    let K_mm := (B_lr0 ∪ B_mm) \ B_out
    ∃ tMM : ModePos J_ext K_mm,
      (∀ (j : Fin m) (hIn : Sum.inr (xLM j) ∈ K_mm) (hInB : Sum.inr (cutMode (vx j)) ∈ B_out),
        (tMM ⟨Sum.inr (xLM j), hIn⟩).1 = (i ⟨Sum.inr (cutMode (vx j)), hInB⟩).1) ∧
      (∀ (j : Fin m) (hIn : Sum.inr (yLM j) ∈ K_mm) (hvyY : vy j ∈ C_y)
         (e₁ : Fin P.numE), e₁ = (((mem_cutBoundary_iff P l.leaves (vy j)).mp (List.mem_toFinset.mp hvyY)).1).choose →
         ∀ (hInB : Sum.inl (e₁, vy j) ∈ B_out),
        (tMM ⟨Sum.inr (yLM j), hIn⟩).1 = (i ⟨Sum.inl (e₁, vy j), hInB⟩).1) ∧
      (∀ (j : Fin m) (hIn : Sum.inr (yRM j) ∈ K_mm) (hvyY : vy j ∈ C_y)
         (e₁ : Fin P.numE), e₁ = (((mem_cutBoundary_iff P l.leaves (vy j)).mp (List.mem_toFinset.mp hvyY)).1).choose →
         ∀ (hInB : Sum.inl (e₁, vy j) ∈ B_out),
        (tMM ⟨Sum.inr (yRM j), hIn⟩).1 = (i ⟨Sum.inl (e₁, vy j), hInB⟩).1) ∧
      (∀ (j : Fin m) (hIn : Sum.inr (zRM j) ∈ K_mm) (hInB : Sum.inr (cutMode (vz j)) ∈ B_out),
        (tMM ⟨Sum.inr (zRM j), hIn⟩).1 = (i ⟨Sum.inr (cutMode (vz j)), hInB⟩).1) := by
  intro J_ext C_y K_mm
  let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  have hExistsEdgeL : ∀ v ∈ C_y, ∃ e ∈ l.leaves, P.inc e v = true := fun v hv =>
    ((mem_cutBoundary_iff P l.leaves v).mp (List.mem_toFinset.mp hv)).1
  have hvyY : ∀ j : Fin m, vy j ∈ C_y := fun j =>
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvyMem j)).1).1
  have hMemInl : ∀ (e : Fin P.numE) (he : e ∈ l.leaves ++ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true),
      (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out := fun e he v hv =>
    hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
      Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)
  have hMemCut : ∀ v ∈ C_x, (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out :=
    fun v hv => hBOut.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  have hKMM_cases : ∀ mk : {x // x ∈ K_mm},
      (∃ j : Fin m, mk.1 = Sum.inr (xLM j)) ∨ (∃ j : Fin m, mk.1 = Sum.inr (yLM j)) ∨
      (∃ j : Fin m, mk.1 = Sum.inr (yRM j)) ∨ (∃ j : Fin m, mk.1 = Sum.inr (zRM j)) := by
    intro mk
    have hMM := (Finset.mem_inter.mp (hKMM_sub mk.2)).2
    rw [hBMM] at hMM
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hMM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h | h | h | h
    · exact Or.inl ⟨j, h⟩
    · exact Or.inr (Or.inl ⟨j, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, h⟩))
    · exfalso; apply (Finset.mem_sdiff.mp mk.2).2
      rw [h]; exact hMemCut _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem j)).1).1
    · exfalso; apply (Finset.mem_sdiff.mp mk.2).2
      rw [h]; exact hMemCut _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem j)).1).1
  let targetMM : ModePos J_ext K_mm := fun mk =>
    if h1 : ∃ j : Fin m, mk.1 = Sum.inr (xLM j) then
      let j := h1.choose
      have hvxX : vx j ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem j)).1).1
      have hLenEq : J_ext.len (Sum.inr (cutMode (vx j))) = J_ext.len mk.1 := by
        rw [h1.choose_spec]; change homAuxLen q d (cutMode (vx j)) = homAuxLen q d (xLM j)
        simp [homAuxLen, hCutEven _ hvxX, (hSplitEven j).1]
      Fin.cast hLenEq (i ⟨Sum.inr (cutMode (vx j)), hMemCut _ hvxX⟩)
    else if h2 : ∃ j : Fin m, mk.1 = Sum.inr (yLM j) then
      let j := h2.choose
      let e₁ := (hExistsEdgeL (vy j) (hvyY j)).choose
      have hLenEq : q = J_ext.len mk.1 := by
        rw [h2.choose_spec]; change q = homAuxLen q d (yLM j); simp [homAuxLen, (hSplitEven j).2.1]
      Fin.cast hLenEq (i ⟨Sum.inl (e₁, vy j), hMemInl e₁
        (List.mem_append_left _ (hExistsEdgeL (vy j) (hvyY j)).choose_spec.1) (vy j)
        (hExistsEdgeL (vy j) (hvyY j)).choose_spec.2⟩)
    else if h3 : ∃ j : Fin m, mk.1 = Sum.inr (yRM j) then
      let j := h3.choose
      let e₁ := (hExistsEdgeL (vy j) (hvyY j)).choose
      have hLenEq : q = J_ext.len mk.1 := by
        rw [h3.choose_spec]; change q = homAuxLen q d (yRM j); simp [homAuxLen, (hSplitEven j).2.2.1]
      Fin.cast hLenEq (i ⟨Sum.inl (e₁, vy j), hMemInl e₁
        (List.mem_append_left _ (hExistsEdgeL (vy j) (hvyY j)).choose_spec.1) (vy j)
        (hExistsEdgeL (vy j) (hvyY j)).choose_spec.2⟩)
    else
      have h4 : ∃ j : Fin m, mk.1 = Sum.inr (zRM j) := by
        rcases hKMM_cases mk with a | a | a | a
        · exact False.elim (h1 a)
        · exact False.elim (h2 a)
        · exact False.elim (h3 a)
        · exact a
      let j := h4.choose
      have hvzX : vz j ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem j)).1).1
      have hLenEq : J_ext.len (Sum.inr (cutMode (vz j))) = J_ext.len mk.1 := by
        rw [h4.choose_spec]; change homAuxLen q d (cutMode (vz j)) = homAuxLen q d (zRM j)
        simp [homAuxLen, hCutEven _ hvzX, (hSplitEven j).2.2.2]
      Fin.cast hLenEq (i ⟨Sum.inr (cutMode (vz j)), hMemCut _ hvzX⟩)
  refine ⟨targetMM, fun j hIn hInB => ?_, fun j hIn _ e₁ he1 hInB => ?_,
    fun j hIn _ e₁ he1 hInB => ?_, fun j hIn hInB => ?_⟩
  · have h1 : ∃ j' : Fin m, (Sum.inr (xLM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (xLM j') := ⟨j, rfl⟩
    have hEqJ : h1.choose = j := hSplitInj.1 (Sum.inr.inj h1.choose_spec).symm
    simp only [targetMM, h1, ↓reduceDIte]; rw [Fin.val_cast]
    exact modePos_val_eq_of_eq i (by rw [hEqJ]) _ hInB
  · have hN1 : ¬∃ j' : Fin m, (Sum.inr (yLM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (xLM j') :=
      fun ⟨j', hj'⟩ => (hSplitDisj j' j).1 (Sum.inr.inj hj').symm
    have h2 : ∃ j' : Fin m, (Sum.inr (yLM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (yLM j') := ⟨j, rfl⟩
    have hEqJ : h2.choose = j := hSplitInj.2.1 (Sum.inr.inj h2.choose_spec).symm
    simp only [targetMM, hN1, h2, ↓reduceDIte]
    subst he1
    have hCast : ∀ (j' : Fin m) (hj' : j' = j) (hB' : Sum.inl ((hExistsEdgeL (vy j') (hvyY j')).choose, vy j') ∈ B_out),
        (i ⟨Sum.inl ((hExistsEdgeL (vy j') (hvyY j')).choose, vy j'), hB'⟩).1 =
        (i ⟨Sum.inl ((hExistsEdgeL (vy j) (hvyY j)).choose, vy j), hInB⟩).1 :=
      fun _ hj' _ => by subst hj'; rfl
    exact hCast _ hEqJ _
  · have hN1 : ¬∃ j' : Fin m, (Sum.inr (yRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (xLM j') :=
      fun ⟨j', hj'⟩ => (hSplitDisj j' j).2.1 (Sum.inr.inj hj').symm
    have hN2 : ¬∃ j' : Fin m, (Sum.inr (yRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (yLM j') :=
      fun ⟨j', hj'⟩ => (hSplitDisj j' j).2.2.2.1 (Sum.inr.inj hj').symm
    have h3 : ∃ j' : Fin m, (Sum.inr (yRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (yRM j') := ⟨j, rfl⟩
    have hEqJ : h3.choose = j := hSplitInj.2.2.1 (Sum.inr.inj h3.choose_spec).symm
    simp only [targetMM, hN1, hN2, h3, ↓reduceDIte]
    subst he1
    have hCast : ∀ (j' : Fin m) (hj' : j' = j) (hB' : Sum.inl ((hExistsEdgeL (vy j') (hvyY j')).choose, vy j') ∈ B_out),
        (i ⟨Sum.inl ((hExistsEdgeL (vy j') (hvyY j')).choose, vy j'), hB'⟩).1 =
        (i ⟨Sum.inl ((hExistsEdgeL (vy j) (hvyY j)).choose, vy j), hInB⟩).1 :=
      fun _ hj' _ => by subst hj'; rfl
    exact hCast _ hEqJ _
  · have hN1 : ¬∃ j' : Fin m, (Sum.inr (zRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (xLM j') :=
      fun ⟨j', hj'⟩ => (hSplitDisj j' j).2.2.1 (Sum.inr.inj hj').symm
    have hN2 : ¬∃ j' : Fin m, (Sum.inr (zRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (yLM j') :=
      fun ⟨j', hj'⟩ => (hSplitDisj j' j).2.2.2.2.1 (Sum.inr.inj hj').symm
    have hN3 : ¬∃ j' : Fin m, (Sum.inr (zRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (yRM j') :=
      fun ⟨j', hj'⟩ => (hSplitDisj j' j).2.2.2.2.2 (Sum.inr.inj hj').symm
    simp only [targetMM, hN1, hN2, hN3, ↓reduceDIte]; rw [Fin.val_cast]
    have hEqJ : ∀ (h4' : ∃ j' : Fin m, (Sum.inr (zRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) = Sum.inr (zRM j')),
        h4'.choose = j := fun h4' => hSplitInj.2.2.2 (Sum.inr.inj h4'.choose_spec).symm
    exact modePos_val_eq_of_eq i (by rw [hEqJ _]) _ hInB

open Classical in
/-- Forward direction of the pinned-sum equivalence for `homNode_evalCore`. -/
private theorem homNode_evalCore_mp (P : FiniteHypergraph) {q d : Nat} (hq1 : 1 ≤ q) (hd1 : 1 ≤ d)
    (l r : BTree (Fin P.numE)) (m0 : Nat) (cutMode cutMode_l cutMode_r : Fin P.numV → Nat)
    {m : Nat} (vx vy vz : Fin m → Fin P.numV) (xLM yLM yRM zRM : Fin m → Nat)
    (hCutLt : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v < m0)
    (hvxMem : ∀ i : Fin m, vx i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P l.leaves).toFinset) \ (cutBoundary P r.leaves).toFinset)
    (hvyMem : ∀ i : Fin m, vy i ∈ ((cutBoundary P l.leaves).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P (l.leaves ++ r.leaves)).toFinset)
    (hvzMem : ∀ i : Fin m, vz i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P l.leaves).toFinset)
    (hCutL_vx : ∀ i, cutMode_l (vx i) = xLM i) (hCutL_vy : ∀ i, cutMode_l (vy i) = yLM i)
    (hCutR_vy : ∀ i, cutMode_r (vy i) = yRM i) (hCutR_vz : ∀ i, cutMode_r (vz i) = zRM i)
    (hCutL_keep : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vx i ≠ v) → cutMode_l v = cutMode v)
    (hCutR_keep : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vz i ≠ v) → cutMode_r v = cutMode v)
    (hSplitGe : ∀ i, m0 ≤ xLM i ∧ m0 ≤ yLM i ∧ m0 ≤ yRM i ∧ m0 ≤ zRM i)
    (B_lr0 B_mm B_out : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat))
    (hBOut : B_out = (l.leaves ++ r.leaves).toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)))
    (hBMM : B_mm = Finset.univ.biUnion fun i : Fin m =>
      ({Sum.inr (xLM i), Sum.inr (yLM i), Sum.inr (yRM i), Sum.inr (zRM i),
        Sum.inr (cutMode (vx i)), Sum.inr (cutMode (vz i))} : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat)))
    (hKMM_sub : (B_lr0 ∪ B_mm) \ B_out ⊆ B_lr0 ∩ B_mm)
    (hInlLR0 : ∀ (e : Fin P.numE), e ∈ l.leaves ++ r.leaves → ∀ (v : Fin P.numV), P.inc e v = true →
      (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_lr0)
    (hCutLInLR0 : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ i : Fin m, vy i ≠ w) →
      (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_lr0)
    (hCutRInLR0 : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ i : Fin m, vy i ≠ w) →
      (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_lr0)
    (i : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)) B_out)
    (k tMM : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
      ((B_lr0 ∪ B_mm) \ B_out))
    (hTarget_x : ∀ (j : Fin m) (hIn : Sum.inr (xLM j) ∈ (B_lr0 ∪ B_mm) \ B_out)
      (hInB : Sum.inr (cutMode (vx j)) ∈ B_out),
      (tMM ⟨Sum.inr (xLM j), hIn⟩).1 = (i ⟨Sum.inr (cutMode (vx j)), hInB⟩).1)
    (hTarget_yL : ∀ (j : Fin m) (hIn : Sum.inr (yLM j) ∈ (B_lr0 ∪ B_mm) \ B_out)
      (hvyY : vy j ∈ (cutBoundary P l.leaves).toFinset) (e₁ : Fin P.numE),
      e₁ = (((mem_cutBoundary_iff P l.leaves (vy j)).mp (List.mem_toFinset.mp hvyY)).1).choose →
      ∀ (hInB : Sum.inl (e₁, vy j) ∈ B_out), (tMM ⟨Sum.inr (yLM j), hIn⟩).1 = (i ⟨Sum.inl (e₁, vy j), hInB⟩).1)
    (hTarget_yR : ∀ (j : Fin m) (hIn : Sum.inr (yRM j) ∈ (B_lr0 ∪ B_mm) \ B_out)
      (hvyY : vy j ∈ (cutBoundary P l.leaves).toFinset) (e₁ : Fin P.numE),
      e₁ = (((mem_cutBoundary_iff P l.leaves (vy j)).mp (List.mem_toFinset.mp hvyY)).1).choose →
      ∀ (hInB : Sum.inl (e₁, vy j) ∈ B_out), (tMM ⟨Sum.inr (yRM j), hIn⟩).1 = (i ⟨Sum.inl (e₁, vy j), hInB⟩).1)
    (hTarget_z : ∀ (j : Fin m) (hIn : Sum.inr (zRM j) ∈ (B_lr0 ∪ B_mm) \ B_out)
      (hInB : Sum.inr (cutMode (vz j)) ∈ B_out),
      (tMM ⟨Sum.inr (zRM j), hIn⟩).1 = (i ⟨Sum.inr (cutMode (vz j)), hInB⟩).1)
    (hSubLR0 : B_lr0 ⊆ B_out ∪ ((B_lr0 ∪ B_mm) \ B_out))
    (hSubMM : B_mm ⊆ B_out ∪ ((B_lr0 ∪ B_mm) \ B_out))
    (hLR : ∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
      (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true), (∀ j : Fin m, vy j ≠ v) →
      (gluePos hSubLR0 i k ⟨Sum.inl (e₁, v), hInlLR0 e₁ he1 v hv1⟩).1 =
      (gluePos hSubLR0 i k ⟨Sum.inl (e₂, v), hInlLR0 e₂ he2 v hv2⟩).1)
    (hCL : ∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
      (hvy : v ∈ (cutBoundary P l.leaves).toFinset)
      (hNotRem : v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ j : Fin m, vy j ≠ w)),
      (gluePos hSubLR0 i k ⟨Sum.inl (e, v), hInlLR0 e (List.mem_append_left _ he) v hv⟩).1 =
      (gluePos hSubLR0 i k ⟨Sum.inr (cutMode_l v), hCutLInLR0 v hvy hNotRem⟩).1)
    (hCR : ∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
      (hvz : v ∈ (cutBoundary P r.leaves).toFinset)
      (hNotRem : v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ j : Fin m, vy j ≠ w)),
      (gluePos hSubLR0 i k ⟨Sum.inl (e, v), hInlLR0 e (List.mem_append_right _ he) v hv⟩).1 =
      (gluePos hSubLR0 i k ⟨Sum.inr (cutMode_r v), hCutRInLR0 v hvz hNotRem⟩).1)
    (hMM : ∀ j : Fin m,
      (gluePos hSubMM i k ⟨Sum.inr (xLM j), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 =
        (gluePos hSubMM i k ⟨Sum.inr (cutMode (vx j)),
          hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 ∧
      (gluePos hSubMM i k ⟨Sum.inr (yLM j), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 =
        (gluePos hSubMM i k ⟨Sum.inr (yRM j), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 ∧
      (gluePos hSubMM i k ⟨Sum.inr (zRM j), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 =
        (gluePos hSubMM i k ⟨Sum.inr (cutMode (vz j)),
          hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1) :
    k = tMM ∧
    (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
       (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
       (i ⟨Sum.inl (e₁, v), hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr he1,
         Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩)⟩).1 =
       (i ⟨Sum.inl (e₂, v), hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr he2,
         Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩)⟩).1) ∧
    (∀ (e : Fin P.numE) (he : e ∈ l.leaves ++ r.leaves) (v : Fin P.numV)
       (hv : P.inc e v = true) (hvc : v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset),
       (i ⟨Sum.inl (e, v), hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
         Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)⟩).1 =
       (i ⟨Sum.inr (cutMode v), hBOut.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc)⟩).1) := by
  let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  let C_y := (cutBoundary P l.leaves).toFinset
  let C_z := (cutBoundary P r.leaves).toFinset
  let C_yz := (C_y ∩ C_z) \ C_x
  let remCyz := C_yz.filter fun w => ∀ j : Fin m, vy j ≠ w
  let K_mm := (B_lr0 ∪ B_mm) \ B_out
  have hExistsEdgeL : ∀ v ∈ C_y, ∃ e ∈ l.leaves, P.inc e v = true := fun v hv =>
    ((mem_cutBoundary_iff P l.leaves v).mp (List.mem_toFinset.mp hv)).1
  have hvyY : ∀ j : Fin m, vy j ∈ C_y := fun j =>
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvyMem j)).1).1
  have hNotBOut : ∀ n : Nat, m0 ≤ n → (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
    intro n hn h; rw [hBOut] at h; rcases Finset.mem_union.mp h with hS | hC
    · obtain ⟨_, _, hme⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hme; cases hEq
    · obtain ⟨v, hvx, hEq⟩ := Finset.mem_image.mp hC
      have := hCutLt v hvx; have := Sum.inr.inj hEq; omega
  have hMemInl : ∀ (e : Fin P.numE) (he : e ∈ l.leaves ++ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true),
      (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out := fun e he v hv =>
    hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
      Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)
  have hMemCut : ∀ v ∈ C_x, (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out :=
    fun v hv => hBOut.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  have hK_x : ∀ j : Fin m, (Sum.inr (xLM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ K_mm := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩), hNotBOut _ (hSplitGe j).1⟩
  have hK_yL : ∀ j : Fin m, (Sum.inr (yLM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ K_mm := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩), hNotBOut _ (hSplitGe j).2.1⟩
  have hK_yR : ∀ j : Fin m, (Sum.inr (yRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ K_mm := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩), hNotBOut _ (hSplitGe j).2.2.1⟩
  have hK_z : ∀ j : Fin m, (Sum.inr (zRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ K_mm := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩), hNotBOut _ (hSplitGe j).2.2.2⟩
  have hKMM_cases : ∀ mk : {x // x ∈ K_mm},
      (∃ j : Fin m, mk.1 = Sum.inr (xLM j)) ∨ (∃ j : Fin m, mk.1 = Sum.inr (yLM j)) ∨
      (∃ j : Fin m, mk.1 = Sum.inr (yRM j)) ∨ (∃ j : Fin m, mk.1 = Sum.inr (zRM j)) := by
    intro mk
    have hMM' := (Finset.mem_inter.mp (hKMM_sub mk.2)).2
    rw [hBMM] at hMM'
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hMM'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h | h | h | h
    · exact Or.inl ⟨j, h⟩
    · exact Or.inr (Or.inl ⟨j, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, h⟩))
    · exfalso; apply (Finset.mem_sdiff.mp mk.2).2
      rw [h]; exact hMemCut _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem j)).1).1
    · exfalso; apply (Finset.mem_sdiff.mp mk.2).2
      rw [h]; exact hMemCut _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem j)).1).1
  have hGlueSock : ∀ (e : Fin P.numE) (he : e ∈ l.leaves ++ r.leaves) (v : Fin P.numV)
      (hv : P.inc e v = true) (hIn : Sum.inl (e, v) ∈ B_lr0),
      (gluePos hSubLR0 i k ⟨Sum.inl (e, v), hIn⟩).1 = (i ⟨Sum.inl (e, v), hMemInl e he v hv⟩).1 :=
    fun e he v hv _ => by simp only [gluePos, hMemInl e he v hv, ↓reduceDIte]
  have hMM_inK : ∀ (j : Fin m) (n : Nat) (hn : m0 ≤ n) (hIn : Sum.inr n ∈ B_mm),
      (gluePos hSubMM i k ⟨Sum.inr n, hIn⟩).1 =
      (k ⟨Sum.inr n, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hIn, hNotBOut n hn⟩⟩).1 :=
    fun _ n hn _ => by simp only [gluePos, hNotBOut n hn, ↓reduceDIte]
  have hMM_inB : ∀ (v : Fin P.numV) (hvx : v ∈ C_x) (hIn : Sum.inr (cutMode v) ∈ B_mm),
      (gluePos hSubMM i k ⟨Sum.inr (cutMode v), hIn⟩).1 = (i ⟨Sum.inr (cutMode v), hMemCut v hvx⟩).1 :=
    fun v hvx _ => by simp only [gluePos, hMemCut v hvx, ↓reduceDIte]
  have hMM' : ∀ j : Fin m,
      (k ⟨Sum.inr (xLM j), hK_x j⟩).1 =
        (i ⟨Sum.inr (cutMode (vx j)), hMemCut _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem j)).1).1⟩).1 ∧
      (k ⟨Sum.inr (yLM j), hK_yL j⟩).1 = (k ⟨Sum.inr (yRM j), hK_yR j⟩).1 ∧
      (k ⟨Sum.inr (zRM j), hK_z j⟩).1 =
        (i ⟨Sum.inr (cutMode (vz j)), hMemCut _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem j)).1).1⟩).1 := by
    intro j
    obtain ⟨h1, h2, h3⟩ := hMM j
    have hvxX : vx j ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem j)).1).1
    have hvzX : vz j ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem j)).1).1
    rw [hMM_inK j _ (hSplitGe j).1 _, hMM_inB (vx j) hvxX _] at h1
    rw [hMM_inK j _ (hSplitGe j).2.1 _, hMM_inK j _ (hSplitGe j).2.2.1 _] at h2
    rw [hMM_inK j _ (hSplitGe j).2.2.2 _, hMM_inB (vz j) hvzX _] at h3
    exact ⟨h1, h2, h3⟩
  have hL_y : ∀ j : Fin m, (k ⟨Sum.inr (yLM j), hK_yL j⟩).1 =
      (i ⟨Sum.inl ((hExistsEdgeL (vy j) (hvyY j)).choose, vy j),
        hMemInl _ (List.mem_append_left _ (hExistsEdgeL (vy j) (hvyY j)).choose_spec.1) _
          (hExistsEdgeL (vy j) (hvyY j)).choose_spec.2⟩).1 := fun j => by
    have hNotRem : vy j ∉ remCyz := fun h => (Finset.mem_filter.mp h).2 j rfl
    have hC := hCL _ (hExistsEdgeL (vy j) (hvyY j)).choose_spec.1 (vy j)
      (hExistsEdgeL (vy j) (hvyY j)).choose_spec.2 (hvyY j) hNotRem
    rw [hGlueSock _ (List.mem_append_left _ (hExistsEdgeL (vy j) (hvyY j)).choose_spec.1)
      (vy j) (hExistsEdgeL (vy j) (hvyY j)).choose_spec.2 _] at hC
    have hNB : (Sum.inr (cutMode_l (vy j)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
      rw [hCutL_vy j]; exact hNotBOut _ (hSplitGe j).2.1
    simp only [gluePos, hNB, ↓reduceDIte] at hC
    exact ((modePos_val_eq_of_eq k (congrArg Sum.inr (hCutL_vy j).symm) _ _).trans hC.symm)
  have hkEq : k = tMM := by
    funext mk; apply Fin.ext
    rcases hKMM_cases mk with ⟨j, hEq⟩ | ⟨j, hEq⟩ | ⟨j, hEq⟩ | ⟨j, hEq⟩
    · have hSub : mk = ⟨Sum.inr (xLM j), hK_x j⟩ := Subtype.ext hEq
      rw [hSub]; exact (hMM' j).1.trans (hTarget_x j _ _).symm
    · have hSub : mk = ⟨Sum.inr (yLM j), hK_yL j⟩ := Subtype.ext hEq
      rw [hSub]; exact (hL_y j).trans (hTarget_yL j _ (hvyY j) _ rfl _).symm
    · have hSub : mk = ⟨Sum.inr (yRM j), hK_yR j⟩ := Subtype.ext hEq
      rw [hSub]; exact ((hMM' j).2.1.symm.trans (hL_y j)).trans (hTarget_yR j _ (hvyY j) _ rfl _).symm
    · have hSub : mk = ⟨Sum.inr (zRM j), hK_z j⟩ := Subtype.ext hEq
      rw [hSub]; exact (hMM' j).2.2.trans (hTarget_z j _ _).symm
  refine ⟨hkEq, fun e₁ he1 e₂ he2 v hv1 hv2 => ?_, fun e he v hv hvc => ?_⟩
  · by_cases hExY : ∃ j : Fin m, vy j = v
    · obtain ⟨j, rfl⟩ := hExY
      have hvyZ : vy j ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvyMem j)).1).2
      have hNotRem : vy j ∉ remCyz := fun h => (Finset.mem_filter.mp h).2 j rfl
      have hEqL : ∀ (e : Fin P.numE) (he : e ∈ l.leaves) (hv : P.inc e (vy j) = true),
          (i ⟨Sum.inl (e, vy j), hMemInl e (List.mem_append_left _ he) (vy j) hv⟩).1 =
          (k ⟨Sum.inr (yLM j), hK_yL j⟩).1 := fun e he hv => by
        have hC := hCL e he (vy j) hv (hvyY j) hNotRem
        rw [hGlueSock e (List.mem_append_left _ he) (vy j) hv _] at hC
        have hNB : (Sum.inr (cutMode_l (vy j)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
          rw [hCutL_vy j]; exact hNotBOut _ (hSplitGe j).2.1
        simp only [gluePos, hNB, ↓reduceDIte] at hC
        exact hC.trans (modePos_val_eq_of_eq k (congrArg Sum.inr (hCutL_vy j)) _ _)
      have hEqR : ∀ (e : Fin P.numE) (he : e ∈ r.leaves) (hv : P.inc e (vy j) = true),
          (i ⟨Sum.inl (e, vy j), hMemInl e (List.mem_append_right _ he) (vy j) hv⟩).1 =
          (k ⟨Sum.inr (yLM j), hK_yL j⟩).1 := fun e he hv => by
        have hC := hCR e he (vy j) hv hvyZ hNotRem
        rw [hGlueSock e (List.mem_append_right _ he) (vy j) hv _] at hC
        have hNB : (Sum.inr (cutMode_r (vy j)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
          rw [hCutR_vy j]; exact hNotBOut _ (hSplitGe j).2.2.1
        simp only [gluePos, hNB, ↓reduceDIte] at hC
        exact hC.trans ((modePos_val_eq_of_eq k (congrArg Sum.inr (hCutR_vy j)) _ _).trans (hMM' j).2.1.symm)
      rcases List.mem_append.mp he1 with h1L | h1R <;> rcases List.mem_append.mp he2 with h2L | h2R
      · exact (hEqL e₁ h1L hv1).trans (hEqL e₂ h2L hv2).symm
      · exact (hEqL e₁ h1L hv1).trans (hEqR e₂ h2R hv2).symm
      · exact (hEqR e₁ h1R hv1).trans (hEqL e₂ h2L hv2).symm
      · exact (hEqR e₁ h1R hv1).trans (hEqR e₂ h2R hv2).symm
    · have hny : ∀ j : Fin m, vy j ≠ v := fun j hj => hExY ⟨j, hj⟩
      have := hLR e₁ he1 e₂ he2 v hv1 hv2 hny
      rw [hGlueSock e₁ he1 v hv1 _, hGlueSock e₂ he2 v hv2 _] at this; exact this
  · have hNotRem : v ∉ remCyz := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hvc
    have hNotYZ : v ∉ C_yz := fun h => (Finset.mem_sdiff.mp h).2 hvc
    rcases List.mem_append.mp he with hL | hR
    · have hvy : v ∈ C_y := by
        obtain ⟨_, ⟨eOut, heOut, hvOut⟩⟩ := (mem_cutBoundary_iff P (l.leaves ++ r.leaves) v).mp
          (List.mem_toFinset.mp hvc)
        exact List.mem_toFinset.mpr ((mem_cutBoundary_iff P l.leaves v).mpr
          ⟨⟨e, hL, hv⟩, ⟨eOut, fun h => heOut (List.mem_append_left _ h), hvOut⟩⟩)
      have hC := hCL e hL v hv hvy hNotRem
      rw [hGlueSock e (List.mem_append_left _ hL) v hv _] at hC
      by_cases hExX : ∃ j : Fin m, vx j = v
      · obtain ⟨j, rfl⟩ := hExX
        have hNB : (Sum.inr (cutMode_l (vx j)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
          rw [hCutL_vx j]; exact hNotBOut _ (hSplitGe j).1
        simp only [gluePos, hNB, ↓reduceDIte] at hC
        exact hC.trans ((modePos_val_eq_of_eq k (congrArg Sum.inr (hCutL_vx j)) _ _).trans (hMM' j).1)
      · have hEqC : cutMode_l v = cutMode v := hCutL_keep v hvy hNotYZ (fun j hj => hExX ⟨j, hj⟩)
        have hInB : (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out := by
          rw [hEqC]; exact hMemCut v hvc
        simp only [gluePos, hInB, ↓reduceDIte] at hC
        exact hC.trans (modePos_val_eq_of_eq i (congrArg Sum.inr hEqC) _ _)
    · have hvz : v ∈ C_z := by
        obtain ⟨_, ⟨eOut, heOut, hvOut⟩⟩ := (mem_cutBoundary_iff P (l.leaves ++ r.leaves) v).mp
          (List.mem_toFinset.mp hvc)
        exact List.mem_toFinset.mpr ((mem_cutBoundary_iff P r.leaves v).mpr
          ⟨⟨e, hR, hv⟩, ⟨eOut, fun h => heOut (List.mem_append_right _ h), hvOut⟩⟩)
      have hC := hCR e hR v hv hvz hNotRem
      rw [hGlueSock e (List.mem_append_right _ hR) v hv _] at hC
      by_cases hExZ : ∃ j : Fin m, vz j = v
      · obtain ⟨j, rfl⟩ := hExZ
        have hNB : (Sum.inr (cutMode_r (vz j)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
          rw [hCutR_vz j]; exact hNotBOut _ (hSplitGe j).2.2.2
        simp only [gluePos, hNB, ↓reduceDIte] at hC
        exact hC.trans ((modePos_val_eq_of_eq k (congrArg Sum.inr (hCutR_vz j)) _ _).trans (hMM' j).2.2)
      · have hEqC : cutMode_r v = cutMode v := hCutR_keep v hvz hNotYZ (fun j hj => hExZ ⟨j, hj⟩)
        have hInB : (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out := by
          rw [hEqC]; exact hMemCut v hvc
        simp only [gluePos, hInB, ↓reduceDIte] at hC
        exact hC.trans (modePos_val_eq_of_eq i (congrArg Sum.inr hEqC) _ _)

open Classical in
/-- Backward direction of the pinned-sum equivalence for `homNode_evalCore`. -/
private theorem homNode_evalCore_mpr (P : FiniteHypergraph) {q d : Nat} (hq1 : 1 ≤ q) (hd1 : 1 ≤ d)
    (l r : BTree (Fin P.numE)) (hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False)
    (m0 : Nat) (cutMode cutMode_l cutMode_r : Fin P.numV → Nat)
    {m : Nat} (vx vy vz : Fin m → Fin P.numV) (xLM yLM yRM zRM : Fin m → Nat)
    (hCutLt : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v < m0)
    (hvxMem : ∀ i : Fin m, vx i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P l.leaves).toFinset) \ (cutBoundary P r.leaves).toFinset)
    (hvyMem : ∀ i : Fin m, vy i ∈ ((cutBoundary P l.leaves).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P (l.leaves ++ r.leaves)).toFinset)
    (hvzMem : ∀ i : Fin m, vz i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P l.leaves).toFinset)
    (hCutL_vx : ∀ i, cutMode_l (vx i) = xLM i) (hCutL_vy : ∀ i, cutMode_l (vy i) = yLM i)
    (hCutR_vy : ∀ i, cutMode_r (vy i) = yRM i) (hCutR_vz : ∀ i, cutMode_r (vz i) = zRM i)
    (hCutL_keep : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vx i ≠ v) → cutMode_l v = cutMode v)
    (hCutR_keep : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vz i ≠ v) → cutMode_r v = cutMode v)
    (hSplitGe : ∀ i, m0 ≤ xLM i ∧ m0 ≤ yLM i ∧ m0 ≤ yRM i ∧ m0 ≤ zRM i)
    (B_lr0 B_mm B_out : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat))
    (hBOut : B_out = (l.leaves ++ r.leaves).toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)))
    (hBMM : B_mm = Finset.univ.biUnion fun i : Fin m =>
      ({Sum.inr (xLM i), Sum.inr (yLM i), Sum.inr (yRM i), Sum.inr (zRM i),
        Sum.inr (cutMode (vx i)), Sum.inr (cutMode (vz i))} : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat)))
    (hInlLR0 : ∀ (e : Fin P.numE), e ∈ l.leaves ++ r.leaves → ∀ (v : Fin P.numV), P.inc e v = true →
      (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_lr0)
    (hCutLInLR0 : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ i : Fin m, vy i ≠ w) →
      (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_lr0)
    (hCutRInLR0 : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ i : Fin m, vy i ≠ w) →
      (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_lr0)
    (i : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)) B_out)
    (tMM : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
      ((B_lr0 ∪ B_mm) \ B_out))
    (hTarget_x : ∀ (j : Fin m) (hIn : Sum.inr (xLM j) ∈ (B_lr0 ∪ B_mm) \ B_out)
      (hInB : Sum.inr (cutMode (vx j)) ∈ B_out),
      (tMM ⟨Sum.inr (xLM j), hIn⟩).1 = (i ⟨Sum.inr (cutMode (vx j)), hInB⟩).1)
    (hTarget_yL : ∀ (j : Fin m) (hIn : Sum.inr (yLM j) ∈ (B_lr0 ∪ B_mm) \ B_out)
      (hvyY : vy j ∈ (cutBoundary P l.leaves).toFinset) (e₁ : Fin P.numE),
      e₁ = (((mem_cutBoundary_iff P l.leaves (vy j)).mp (List.mem_toFinset.mp hvyY)).1).choose →
      ∀ (hInB : Sum.inl (e₁, vy j) ∈ B_out), (tMM ⟨Sum.inr (yLM j), hIn⟩).1 = (i ⟨Sum.inl (e₁, vy j), hInB⟩).1)
    (hTarget_yR : ∀ (j : Fin m) (hIn : Sum.inr (yRM j) ∈ (B_lr0 ∪ B_mm) \ B_out)
      (hvyY : vy j ∈ (cutBoundary P l.leaves).toFinset) (e₁ : Fin P.numE),
      e₁ = (((mem_cutBoundary_iff P l.leaves (vy j)).mp (List.mem_toFinset.mp hvyY)).1).choose →
      ∀ (hInB : Sum.inl (e₁, vy j) ∈ B_out), (tMM ⟨Sum.inr (yRM j), hIn⟩).1 = (i ⟨Sum.inl (e₁, vy j), hInB⟩).1)
    (hTarget_z : ∀ (j : Fin m) (hIn : Sum.inr (zRM j) ∈ (B_lr0 ∪ B_mm) \ B_out)
      (hInB : Sum.inr (cutMode (vz j)) ∈ B_out),
      (tMM ⟨Sum.inr (zRM j), hIn⟩).1 = (i ⟨Sum.inr (cutMode (vz j)), hInB⟩).1)
    (hSubLR0 : B_lr0 ⊆ B_out ∪ ((B_lr0 ∪ B_mm) \ B_out))
    (hSubMM : B_mm ⊆ B_out ∪ ((B_lr0 ∪ B_mm) \ B_out))
    (hEqAll : ∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
      (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
      (i ⟨Sum.inl (e₁, v), hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr he1,
        Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩)⟩).1 =
      (i ⟨Sum.inl (e₂, v), hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr he2,
        Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩)⟩).1)
    (hEqCut : ∀ (e : Fin P.numE) (he : e ∈ l.leaves ++ r.leaves) (v : Fin P.numV)
      (hv : P.inc e v = true) (hvc : v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset),
      (i ⟨Sum.inl (e, v), hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
        Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)⟩).1 =
      (i ⟨Sum.inr (cutMode v), hBOut.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc)⟩).1) :
    ((∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
        (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true), (∀ j : Fin m, vy j ≠ v) →
        (gluePos hSubLR0 i tMM ⟨Sum.inl (e₁, v), hInlLR0 e₁ he1 v hv1⟩).1 =
        (gluePos hSubLR0 i tMM ⟨Sum.inl (e₂, v), hInlLR0 e₂ he2 v hv2⟩).1) ∧
     (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves)
        (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
        (gluePos hSubLR0 i tMM ⟨Sum.inl (e₁, v), hInlLR0 e₁ (List.mem_append_left _ he1) v hv1⟩).1 =
        (gluePos hSubLR0 i tMM ⟨Sum.inl (e₂, v), hInlLR0 e₂ (List.mem_append_left _ he2) v hv2⟩).1) ∧
     (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ r.leaves)
        (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
        (gluePos hSubLR0 i tMM ⟨Sum.inl (e₁, v), hInlLR0 e₁ (List.mem_append_right _ he1) v hv1⟩).1 =
        (gluePos hSubLR0 i tMM ⟨Sum.inl (e₂, v), hInlLR0 e₂ (List.mem_append_right _ he2) v hv2⟩).1) ∧
     (∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
        (hvy : v ∈ (cutBoundary P l.leaves).toFinset)
        (hNotRem : v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
          (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ j : Fin m, vy j ≠ w)),
        (gluePos hSubLR0 i tMM ⟨Sum.inl (e, v), hInlLR0 e (List.mem_append_left _ he) v hv⟩).1 =
        (gluePos hSubLR0 i tMM ⟨Sum.inr (cutMode_l v), hCutLInLR0 v hvy hNotRem⟩).1) ∧
     (∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
        (hvz : v ∈ (cutBoundary P r.leaves).toFinset)
        (hNotRem : v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
          (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ j : Fin m, vy j ≠ w)),
        (gluePos hSubLR0 i tMM ⟨Sum.inl (e, v), hInlLR0 e (List.mem_append_right _ he) v hv⟩).1 =
        (gluePos hSubLR0 i tMM ⟨Sum.inr (cutMode_r v), hCutRInLR0 v hvz hNotRem⟩).1)) ∧
    (∀ j : Fin m,
      (gluePos hSubMM i tMM ⟨Sum.inr (xLM j), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 =
        (gluePos hSubMM i tMM ⟨Sum.inr (cutMode (vx j)),
          hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 ∧
      (gluePos hSubMM i tMM ⟨Sum.inr (yLM j), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 =
        (gluePos hSubMM i tMM ⟨Sum.inr (yRM j), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 ∧
      (gluePos hSubMM i tMM ⟨Sum.inr (zRM j), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1 =
        (gluePos hSubMM i tMM ⟨Sum.inr (cutMode (vz j)),
          hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩⟩).1) := by
  let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  let C_y := (cutBoundary P l.leaves).toFinset
  let C_z := (cutBoundary P r.leaves).toFinset
  let C_yz := (C_y ∩ C_z) \ C_x
  let K_mm := (B_lr0 ∪ B_mm) \ B_out
  have hExistsEdgeL : ∀ v ∈ C_y, ∃ e ∈ l.leaves, P.inc e v = true := fun v hv =>
    ((mem_cutBoundary_iff P l.leaves v).mp (List.mem_toFinset.mp hv)).1
  have hvyY : ∀ j : Fin m, vy j ∈ C_y := fun j =>
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvyMem j)).1).1
  have hNotBOut : ∀ n : Nat, m0 ≤ n → (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
    intro n hn h; rw [hBOut] at h; rcases Finset.mem_union.mp h with hS | hC
    · obtain ⟨_, _, hme⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hme; cases hEq
    · obtain ⟨v, hvx, hEq⟩ := Finset.mem_image.mp hC
      have := hCutLt v hvx; have := Sum.inr.inj hEq; omega
  have hMemInl : ∀ (e : Fin P.numE) (he : e ∈ l.leaves ++ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true),
      (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out := fun e he v hv =>
    hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
      Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)
  have hMemCut : ∀ v ∈ C_x, (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out :=
    fun v hv => hBOut.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  have hK_x : ∀ j : Fin m, (Sum.inr (xLM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ K_mm := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩), hNotBOut _ (hSplitGe j).1⟩
  have hK_yL : ∀ j : Fin m, (Sum.inr (yLM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ K_mm := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩), hNotBOut _ (hSplitGe j).2.1⟩
  have hK_yR : ∀ j : Fin m, (Sum.inr (yRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ K_mm := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩), hNotBOut _ (hSplitGe j).2.2.1⟩
  have hK_z : ∀ j : Fin m, (Sum.inr (zRM j) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ K_mm := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩), hNotBOut _ (hSplitGe j).2.2.2⟩
  have hGlueSock : ∀ (e : Fin P.numE) (he : e ∈ l.leaves ++ r.leaves) (v : Fin P.numV)
      (hv : P.inc e v = true) (hIn : Sum.inl (e, v) ∈ B_lr0),
      (gluePos hSubLR0 i tMM ⟨Sum.inl (e, v), hIn⟩).1 = (i ⟨Sum.inl (e, v), hMemInl e he v hv⟩).1 :=
    fun e he v hv _ => by simp only [gluePos, hMemInl e he v hv, ↓reduceDIte]
  have hMM_inK : ∀ (j : Fin m) (n : Nat) (hn : m0 ≤ n) (hIn : Sum.inr n ∈ B_mm),
      (gluePos hSubMM i tMM ⟨Sum.inr n, hIn⟩).1 =
      (tMM ⟨Sum.inr n, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hIn, hNotBOut n hn⟩⟩).1 :=
    fun _ n hn _ => by simp only [gluePos, hNotBOut n hn, ↓reduceDIte]
  have hMM_inB : ∀ (v : Fin P.numV) (hvx : v ∈ C_x) (hIn : Sum.inr (cutMode v) ∈ B_mm),
      (gluePos hSubMM i tMM ⟨Sum.inr (cutMode v), hIn⟩).1 = (i ⟨Sum.inr (cutMode v), hMemCut v hvx⟩).1 :=
    fun v hvx _ => by simp only [gluePos, hMemCut v hvx, ↓reduceDIte]
  refine ⟨⟨fun e₁ he1 e₂ he2 v hv1 hv2 _ => by
        rw [hGlueSock e₁ he1 v hv1 _, hGlueSock e₂ he2 v hv2 _]; exact hEqAll e₁ he1 e₂ he2 v hv1 hv2,
      fun e₁ he1 e₂ he2 v hv1 hv2 => by
        rw [hGlueSock e₁ (List.mem_append_left _ he1) v hv1 _, hGlueSock e₂ (List.mem_append_left _ he2) v hv2 _]
        exact hEqAll e₁ (List.mem_append_left _ he1) e₂ (List.mem_append_left _ he2) v hv1 hv2,
      fun e₁ he1 e₂ he2 v hv1 hv2 => by
        rw [hGlueSock e₁ (List.mem_append_right _ he1) v hv1 _, hGlueSock e₂ (List.mem_append_right _ he2) v hv2 _]
        exact hEqAll e₁ (List.mem_append_right _ he1) e₂ (List.mem_append_right _ he2) v hv1 hv2,
      fun e he v hv hvy hNotRem => ?_, fun e he v hv hvz hNotRem => ?_⟩, fun j => ?_⟩
  · rw [hGlueSock e (List.mem_append_left _ he) v hv _]
    by_cases hExX : ∃ j : Fin m, vx j = v
    · obtain ⟨j, rfl⟩ := hExX
      have hNB : (Sum.inr (cutMode_l (vx j)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
        rw [hCutL_vx j]; exact hNotBOut _ (hSplitGe j).1
      simp only [gluePos, hNB, ↓reduceDIte]
      have hE := hEqCut e (List.mem_append_left _ he) (vx j) hv
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem j)).1).1
      exact hE.trans ((hTarget_x j (hK_x j) _).symm.trans
        (modePos_val_eq_of_eq tMM (congrArg Sum.inr (hCutL_vx j).symm) _ _))
    · by_cases hExY : ∃ j : Fin m, vy j = v
      · obtain ⟨j, rfl⟩ := hExY
        have hNB : (Sum.inr (cutMode_l (vy j)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
          rw [hCutL_vy j]; exact hNotBOut _ (hSplitGe j).2.1
        simp only [gluePos, hNB, ↓reduceDIte]
        have hE := hEqAll e (List.mem_append_left _ he) _
          (List.mem_append_left _ (hExistsEdgeL (vy j) hvy).choose_spec.1) (vy j) hv
          (hExistsEdgeL (vy j) hvy).choose_spec.2
        exact hE.trans ((hTarget_yL j (hK_yL j) hvy _ rfl _).symm.trans
          (modePos_val_eq_of_eq tMM (congrArg Sum.inr (hCutL_vy j).symm) _ _))
      · have hNotYZ : v ∉ C_yz := fun h => hNotRem (Finset.mem_filter.mpr ⟨h, fun j hj => hExY ⟨j, hj⟩⟩)
        have hvc : v ∈ C_x := by
          by_contra hnx
          obtain ⟨_, ⟨eOut, heOut, hvOut⟩⟩ := (mem_cutBoundary_iff P l.leaves v).mp (List.mem_toFinset.mp hvy)
          have hvz : v ∈ C_z := by
            have hOutR : eOut ∈ r.leaves := by
              by_contra hnR
              exact hnx (List.mem_toFinset.mpr ((mem_cutBoundary_iff P (l.leaves ++ r.leaves) v).mpr
                ⟨⟨e, List.mem_append_left _ he, hv⟩,
                  ⟨eOut, fun h => (List.mem_append.mp h).elim heOut hnR, hvOut⟩⟩))
            exact List.mem_toFinset.mpr ((mem_cutBoundary_iff P r.leaves v).mpr
              ⟨⟨eOut, hOutR, hvOut⟩, ⟨e, fun h => hDisjLR e he h, hv⟩⟩)
          exact hNotYZ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvy, hvz⟩, hnx⟩)
        have hEqC : cutMode_l v = cutMode v := hCutL_keep v hvy hNotYZ (fun j hj => hExX ⟨j, hj⟩)
        have hInB : (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out := by
          rw [hEqC]; exact hMemCut v hvc
        simp only [gluePos, hInB, ↓reduceDIte]
        exact (hEqCut e (List.mem_append_left _ he) v hv hvc).trans
          (modePos_val_eq_of_eq i (congrArg Sum.inr hEqC.symm) _ _)
  · rw [hGlueSock e (List.mem_append_right _ he) v hv _]
    by_cases hExZ : ∃ j : Fin m, vz j = v
    · obtain ⟨j, rfl⟩ := hExZ
      have hNB : (Sum.inr (cutMode_r (vz j)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
        rw [hCutR_vz j]; exact hNotBOut _ (hSplitGe j).2.2.2
      simp only [gluePos, hNB, ↓reduceDIte]
      have hE := hEqCut e (List.mem_append_right _ he) (vz j) hv
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem j)).1).1
      exact hE.trans ((hTarget_z j (hK_z j) _).symm.trans
        (modePos_val_eq_of_eq tMM (congrArg Sum.inr (hCutR_vz j).symm) _ _))
    · by_cases hExY : ∃ j : Fin m, vy j = v
      · obtain ⟨j, rfl⟩ := hExY
        have hNB : (Sum.inr (cutMode_r (vy j)) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ B_out := by
          rw [hCutR_vy j]; exact hNotBOut _ (hSplitGe j).2.2.1
        simp only [gluePos, hNB, ↓reduceDIte]
        have hE := hEqAll e (List.mem_append_right _ he) _
          (List.mem_append_left _ (hExistsEdgeL (vy j) (hvyY j)).choose_spec.1) (vy j) hv
          (hExistsEdgeL (vy j) (hvyY j)).choose_spec.2
        exact hE.trans ((hTarget_yR j (hK_yR j) (hvyY j) _ rfl _).symm.trans
          (modePos_val_eq_of_eq tMM (congrArg Sum.inr (hCutR_vy j).symm) _ _))
      · have hNotYZ : v ∉ C_yz := fun h => hNotRem (Finset.mem_filter.mpr ⟨h, fun j hj => hExY ⟨j, hj⟩⟩)
        have hvc : v ∈ C_x := by
          by_contra hnx
          obtain ⟨_, ⟨eOut, heOut, hvOut⟩⟩ := (mem_cutBoundary_iff P r.leaves v).mp (List.mem_toFinset.mp hvz)
          have hvy : v ∈ C_y := by
            have hOutL : eOut ∈ l.leaves := by
              by_contra hnL
              exact hnx (List.mem_toFinset.mpr ((mem_cutBoundary_iff P (l.leaves ++ r.leaves) v).mpr
                ⟨⟨e, List.mem_append_right _ he, hv⟩,
                  ⟨eOut, fun h => (List.mem_append.mp h).elim hnL heOut, hvOut⟩⟩))
            exact List.mem_toFinset.mpr ((mem_cutBoundary_iff P l.leaves v).mpr
              ⟨⟨eOut, hOutL, hvOut⟩, ⟨e, fun h => hDisjLR e h he, hv⟩⟩)
          exact hNotYZ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvy, hvz⟩, hnx⟩)
        have hEqC : cutMode_r v = cutMode v := hCutR_keep v hvz hNotYZ (fun j hj => hExZ ⟨j, hj⟩)
        have hInB : (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out := by
          rw [hEqC]; exact hMemCut v hvc
        simp only [gluePos, hInB, ↓reduceDIte]
        exact (hEqCut e (List.mem_append_right _ he) v hv hvc).trans
          (modePos_val_eq_of_eq i (congrArg Sum.inr hEqC.symm) _ _)
  · have hvxX : vx j ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem j)).1).1
    have hvzX : vz j ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem j)).1).1
    have hInB_y : (Sum.inl ((hExistsEdgeL (vy j) (hvyY j)).choose, vy j) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ B_out :=
      hMemInl _ (List.mem_append_left _ (hExistsEdgeL (vy j) (hvyY j)).choose_spec.1) _
        (hExistsEdgeL (vy j) (hvyY j)).choose_spec.2
    rw [hMM_inK j _ (hSplitGe j).1 _, hMM_inB (vx j) hvxX _, hMM_inK j _ (hSplitGe j).2.1 _,
      hMM_inK j _ (hSplitGe j).2.2.1 _, hMM_inK j _ (hSplitGe j).2.2.2 _, hMM_inB (vz j) hvzX _]
    exact ⟨hTarget_x j (hK_x j) _,
      (hTarget_yL j (hK_yL j) (hvyY j) _ rfl hInB_y).trans (hTarget_yR j (hK_yR j) (hvyY j) _ rfl hInB_y).symm,
      hTarget_z j (hK_z j) _⟩

open Classical in
/-- Helper proving `core.evalTensor` for the second merge `core_lr0 ∪ core_mm` eliminating the
`4 * m` split modes `{xLM, yLM, yRM, zRM}` via the matrix-multiplication gadget batch `core_mm`. -/
theorem homNode_evalCore {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq1 : 1 ≤ q) (hd1 : 1 ≤ d)
    (l r : BTree (Fin P.numE))
    (hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False)
    (m0 : Nat) (cutMode cutMode_l cutMode_r : Fin P.numV → Nat)
    {m : Nat} (vx vy vz : Fin m → Fin P.numV)
    (xLM yLM yRM zRM : Fin m → Nat)
    (hCutEven : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v % 2 = 0)
    (hCutLt : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v < m0)
    (hvxMem : ∀ i : Fin m, vx i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P l.leaves).toFinset) \ (cutBoundary P r.leaves).toFinset)
    (hvyMem : ∀ i : Fin m, vy i ∈ ((cutBoundary P l.leaves).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P (l.leaves ++ r.leaves)).toFinset)
    (hvzMem : ∀ i : Fin m, vz i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P l.leaves).toFinset)
    (hCutL_vx : ∀ i, cutMode_l (vx i) = xLM i) (hCutL_vy : ∀ i, cutMode_l (vy i) = yLM i)
    (hCutR_vy : ∀ i, cutMode_r (vy i) = yRM i) (hCutR_vz : ∀ i, cutMode_r (vz i) = zRM i)
    (hCutL_keep : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vx i ≠ v) → cutMode_l v = cutMode v)
    (hCutR_keep : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vz i ≠ v) → cutMode_r v = cutMode v)
    (hSplitEven : ∀ i, xLM i % 2 = 0 ∧ yLM i % 2 = 0 ∧ yRM i % 2 = 0 ∧ zRM i % 2 = 0)
    (hSplitGe : ∀ i, m0 ≤ xLM i ∧ m0 ≤ yLM i ∧ m0 ≤ yRM i ∧ m0 ≤ zRM i)
    (hSplitInj : Function.Injective xLM ∧ Function.Injective yLM ∧
      Function.Injective yRM ∧ Function.Injective zRM)
    (hSplitDisj : ∀ i j : Fin m,
      xLM i ≠ yLM j ∧ xLM i ≠ yRM j ∧ xLM i ≠ zRM j ∧
      yLM i ≠ yRM j ∧ yLM i ≠ zRM j ∧ yRM i ≠ zRM j)
    (core_lr0 core_mm : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)))
    (hDisjV : Disjoint core_lr0.verts core_mm.verts)
    (hInt1 : Disjoint (core_lr0.modes \ core_lr0.boundary) core_mm.modes)
    (hInt2 : Disjoint (core_mm.modes \ core_mm.boundary) core_lr0.modes)
    (hBMM : core_mm.boundary = Finset.univ.biUnion fun i : Fin m =>
      ({Sum.inr (xLM i), Sum.inr (yLM i), Sum.inr (yRM i), Sum.inr (zRM i),
        Sum.inr (cutMode (vx i)), Sum.inr (cutMode (vz i))} : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat)))
    (B_out : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat))
    (hBOut : B_out = (l.leaves ++ r.leaves).toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset.image
        (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)))
    (hBxSub : B_out ⊆ core_lr0.boundary ∪ core_mm.boundary)
    (hKMM_sub : (core_lr0.boundary ∪ core_mm.boundary) \ B_out ⊆ core_lr0.boundary ∩ core_mm.boundary)
    (hInlLR0 : ∀ (e : Fin P.numE), e ∈ l.leaves ++ r.leaves → ∀ (v : Fin P.numV), P.inc e v = true →
      (Sum.inl (e, v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ core_lr0.boundary)
    (hCutLInLR0 : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ i : Fin m, vy i ≠ w) →
      (Sum.inr (cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ core_lr0.boundary)
    (hCutRInLR0 : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ i : Fin m, vy i ≠ w) →
      (Sum.inr (cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ core_lr0.boundary)
    (hEvalLR0 : ∀ pMid : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
        core_lr0.boundary,
      core_lr0.evalTensor pMid =
        if (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves)
              (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (∀ i : Fin m, vy i ≠ v) →
              (pMid ⟨Sum.inl (e₁, v), hInlLR0 e₁ he1 v hv1⟩).1 =
              (pMid ⟨Sum.inl (e₂, v), hInlLR0 e₂ he2 v hv2⟩).1) ∧
           (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (pMid ⟨Sum.inl (e₁, v), hInlLR0 e₁ (List.mem_append_left _ he1) v hv1⟩).1 =
              (pMid ⟨Sum.inl (e₂, v), hInlLR0 e₂ (List.mem_append_left _ he2) v hv2⟩).1) ∧
           (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ r.leaves) (e₂ : Fin P.numE) (he2 : e₂ ∈ r.leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (pMid ⟨Sum.inl (e₁, v), hInlLR0 e₁ (List.mem_append_right _ he1) v hv1⟩).1 =
              (pMid ⟨Sum.inl (e₂, v), hInlLR0 e₂ (List.mem_append_right _ he2) v hv2⟩).1) ∧
           (∀ (e : Fin P.numE) (he : e ∈ l.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
              (hvy : v ∈ (cutBoundary P l.leaves).toFinset)
              (hNotRem : v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
                (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ i : Fin m, vy i ≠ w)),
              (pMid ⟨Sum.inl (e, v), hInlLR0 e (List.mem_append_left _ he) v hv⟩).1 =
              (pMid ⟨Sum.inr (cutMode_l v), hCutLInLR0 v hvy hNotRem⟩).1) ∧
           (∀ (e : Fin P.numE) (he : e ∈ r.leaves) (v : Fin P.numV) (hv : P.inc e v = true)
              (hvz : v ∈ (cutBoundary P r.leaves).toFinset)
              (hNotRem : v ∉ (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
                (cutBoundary P (l.leaves ++ r.leaves)).toFinset).filter (fun w => ∀ i : Fin m, vy i ≠ w)),
              (pMid ⟨Sum.inl (e, v), hInlLR0 e (List.mem_append_right _ he) v hv⟩).1 =
              (pMid ⟨Sum.inr (cutMode_r v), hCutRInLR0 v hvz hNotRem⟩).1)
        then 1 else 0)
    (hEvalMM : ∀ p : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
        core_mm.boundary,
      core_mm.evalTensor p =
        if ∀ i : Fin m,
          (p ⟨Sum.inr (xLM i), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 =
            (p ⟨Sum.inr (cutMode (vx i)), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 ∧
          (p ⟨Sum.inr (yLM i), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 =
            (p ⟨Sum.inr (yRM i), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 ∧
          (p ⟨Sum.inr (zRM i), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1 =
            (p ⟨Sum.inr (cutMode (vz i)), hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩).1
        then 1 else 0) :
    let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
    let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
    let core := disjointUnionCore core_lr0 core_mm hDisjV B_out hBxSub
    ∀ i : ModePos J_ext core.boundary,
      core.evalTensor i =
        if (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves)
              (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
              (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
              (i ⟨Sum.inl (e₁, v), (hBOut.symm ▸ Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr he1,
                  Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩) : _ ∈ B_out)⟩).1 =
              (i ⟨Sum.inl (e₂, v), (hBOut.symm ▸ Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr he2,
                  Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩) : _ ∈ B_out)⟩).1) ∧
           (∀ (e : Fin P.numE) (he : e ∈ l.leaves ++ r.leaves) (v : Fin P.numV)
              (hv : P.inc e v = true) (hvc : v ∈ C_x),
              (i ⟨Sum.inl (e, v), (hBOut.symm ▸ Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
                  Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩) : _ ∈ B_out)⟩).1 =
              (i ⟨Sum.inr (cutMode v), (hBOut.symm ▸ Finset.mem_union_right _
                (Finset.mem_image_of_mem _ hvc) : _ ∈ B_out)⟩).1)
        then 1 else 0 := by
  intro J_ext C_x core i
  refine (disjointUnionCore_evalTensor core_lr0 core_mm hDisjV B_out hBxSub hInt1 hInt2 i).trans ?_
  let K_mm := (core_lr0.boundary ∪ core_mm.boundary) \ B_out
  have hSubLR0 : core_lr0.boundary ⊆ B_out ∪ K_mm := by
    rw [Finset.union_sdiff_of_subset hBxSub]; exact Finset.subset_union_left
  have hSubMM : core_mm.boundary ⊆ B_out ∪ K_mm := by
    rw [Finset.union_sdiff_of_subset hBxSub]; exact Finset.subset_union_right
  obtain ⟨tMM, hTarget_x, hTarget_yL, hTarget_yR, hTarget_z⟩ :=
    homNode_evalCore_target P hq1 hd1 l r cutMode vx vy vz xLM yLM yRM zRM
      hCutEven hvxMem hvyMem hvzMem hSplitEven hSplitInj hSplitDisj
      core_lr0.boundary core_mm.boundary B_out hBOut hBMM hKMM_sub i
  let P_goal : Prop :=
    (∀ (e₁ : Fin P.numE) (he1 : e₁ ∈ l.leaves ++ r.leaves)
       (e₂ : Fin P.numE) (he2 : e₂ ∈ l.leaves ++ r.leaves)
       (v : Fin P.numV) (hv1 : P.inc e₁ v = true) (hv2 : P.inc e₂ v = true),
       (i ⟨Sum.inl (e₁, v), (hBOut.symm ▸ Finset.mem_union_left _
         (Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr he1,
         Finset.mem_map.mpr ⟨(e₁, v), (mem_homEdgeSocket P e₁ _).mpr ⟨rfl, hv1⟩, rfl⟩⟩) : _ ∈ B_out)⟩).1 =
       (i ⟨Sum.inl (e₂, v), (hBOut.symm ▸ Finset.mem_union_left _
         (Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr he2,
         Finset.mem_map.mpr ⟨(e₂, v), (mem_homEdgeSocket P e₂ _).mpr ⟨rfl, hv2⟩, rfl⟩⟩) : _ ∈ B_out)⟩).1) ∧
    (∀ (e : Fin P.numE) (he : e ∈ l.leaves ++ r.leaves) (v : Fin P.numV)
       (hv : P.inc e v = true) (hvc : v ∈ C_x),
       (i ⟨Sum.inl (e, v), (hBOut.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
         Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩) : _ ∈ B_out)⟩).1 =
       (i ⟨Sum.inr (cutMode v), (hBOut.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc) : _ ∈ B_out)⟩).1)
  have hSummand : ∀ k : ModePos J_ext K_mm,
      core_lr0.evalTensor (gluePos hSubLR0 i k) * core_mm.evalTensor (gluePos hSubMM i k) =
      if (k = tMM ∧ P_goal) then 1 else 0 := fun k => by
    rw [hEvalLR0, hEvalMM, mul_ite_one_zero]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨⟨hLR, _, _, hCL, hCR⟩, hMM⟩
      exact homNode_evalCore_mp P hq1 hd1 l r m0 cutMode cutMode_l cutMode_r vx vy vz xLM yLM yRM zRM
        hCutLt hvxMem hvyMem hvzMem hCutL_vx hCutL_vy hCutR_vy hCutR_vz hCutL_keep hCutR_keep
        hSplitGe core_lr0.boundary core_mm.boundary B_out hBOut hBMM hKMM_sub hInlLR0 hCutLInLR0
        hCutRInLR0 i k tMM hTarget_x hTarget_yL hTarget_yR hTarget_z hSubLR0 hSubMM hLR hCL hCR hMM
    · rintro ⟨rfl, hAll, hCut⟩
      exact homNode_evalCore_mpr P hq1 hd1 l r hDisjLR m0 cutMode cutMode_l cutMode_r vx vy vz xLM yLM yRM zRM
        hCutLt hvxMem hvyMem hvzMem hCutL_vx hCutL_vy hCutR_vy hCutR_vz hCutL_keep hCutR_keep
        hSplitGe core_lr0.boundary core_mm.boundary B_out hBOut hBMM hInlLR0 hCutLInLR0 hCutRInLR0
        i k hTarget_x hTarget_yL hTarget_yR hTarget_z hSubLR0 hSubMM hAll hCut
  refine (Finset.sum_congr rfl fun k _ => hSummand k).trans ?_
  rw [Finset.sum_eq_single tMM]
  · exact if_congr (and_iff_right rfl) rfl rfl
  · intro k _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))


end PNP.AKK19BranchwidthEvalHelpersCore
