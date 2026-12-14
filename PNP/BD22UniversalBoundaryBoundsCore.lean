/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BD22DAGVisitBoundaryCore

/-!
# Bilardi-De Stefani (2022) Core II: Universal Boundary Bounds, Tightness, and Separation

This module formalizes the universal upper bounds on singleton and topological boundary complexity,
their existential tightness on `q`-pyramids and complete `q`-arborescences, the exponential
separation between `r^(top)` and `r^(sin)` boundary complexity, and concrete counterexample
controls for excluded edge cases from Gianfranco Bilardi and Lorenzo De Stefani,
*"The DAG Visit Approach for Pebbling and I/O Lower Bounds"* (*FSTTCS 2022*, LIPIcs Vol. 250,
Art. 7, pp. 7:1-7:23, `https://doi.org/10.4230/LIPIcs.FSTTCS.2022.7`; full version
`https://arxiv.org/abs/2210.01897`):

1. **Singleton-Rule Universal Upper Bound (`Section 1`, Theorem 10 / arXiv Theorem 14):**
   - Pure-`ℕ` squared-integer (zero radicals, zero real-analytic machinery) proof of
     `boundaryComplexity G (ruleSin G) ^ 2 <= 196 * G.maxOutDeg * Fintype.card V` (`c = 14`,
     `gamma = 3/4`), repairing both the omitted `+d_out` successor boundary term in Case 2.2.b
     and the Case 2.2.a root-peeling flaw via inclusive sub-DAGs `K_l = G_j.des u_l \ P_l` with
     inclusive `2 * |des(u_l)| <= n` and clean block-entry edge deletion.
2. **Topological-Rule Disjointness & Universal Upper Bounds (`Section 2`, Lemma 11 & Theorem 12):**
   - Lemma 11 (arXiv Lemma 15): pairwise disjointness of `r^(top)`-enabled reaches of distinct
     boundary vertices.
   - Theorem 12(a)/(b)/(c) (arXiv Theorem 16): `d_out = 0`, general chain-peeling for all
     `d_out <= 1` DAGs (including merging in-trees with `d_in >= 2`), pure-`ℕ` `D ^ (b - 1) <=
     n ^ (D - 1)` for `D >= 2` (with empty-remainder guard and elementary `D^(q-1) <= q^(D-1)`),
     and the exact `Real.logb 2` corollary.
3. **Existential Tightness & `r^(sin)` vs `r^(top)` Separation (`Section 3`):**
   - `q`-pyramids (`Lemma 8` & `Theorem 9` of full version): `b_{r^(sin)}(rev(qPyramid q b)) >=
     (q - 1) * (b - 1) + 1` matching `O(sqrt(d_out * n))`.
   - Complete `q`-arborescences (`Theorem 10` of full version): exact
     `b_{r^(top)}(qArbDAG q h) = (q - 1) * h + 1` matching `O((D / log D) * log n)` (upper bound
     via Theorem 9).
   - Chain-plus-arborescence separation DAG (`FSTTCS Figure 1` / `arXiv Figure 4`): exact
     `b_{r^(sin)}(fig4SepDAG h) = 2` (repairing FSTTCS's misprinted `1`) versus
     `b_{r^(top)}(fig4SepDAG h) = h + 1 = log_2(n + 2) - 1`.
4. **Counterexample Controls (`Section 4`):**
   - Pure-`ℚ` refutation of `c <= 13` (including `4*sqrt(2)+1`) in corrected Case 2.2.b and of
     `c = 14` with an extra `+1` peeling penalty, star `K_{1, d}` refutation of Case 2.2.a root
     peeling, 3-vertex merging in-tree control (`d_out = 1, d_in = 2`), and `fig4SepDAG 1`
     explicit control (`b_{r^(sin)} = 2 != 1`).
-/

set_option autoImplicit false

namespace PNP.BD22UniversalBoundaryBoundsCore

open PNP.BD22DAGVisitBoundaryCore

/-! ## Section 1: Singleton-Rule Universal Upper Bound (`b_{r^(sin)}(G)^2 ≤ 196 * d_out * n`) -/

/-- Pure-`ℕ` weighted Cauchy-Schwarz step combining the five Case 2.2.b boundary terms
(`|L(lo)|`, `|L(hi)|`, `m * d_out`, `d_out`, and recursive `b`) with `gamma = 3/4` and `c = 14`:
`(a₁ + a₂ + a₃ + a₄ + b)^2 ≤ 196 * X`, purely in integer arithmetic without radicals. -/
theorem bd22_case22b_nat_sq_bound {a₁ a₂ a₃ a₄ b X : ℕ}
    (h1 : 16 * a₁ ^ 2 ≤ 9 * X) (h2 : 16 * a₂ ^ 2 ≤ 9 * X)
    (h3 : 9 * a₃ ^ 2 ≤ 16 * X) (h4 : a₄ ^ 2 ≤ X)
    (hb : 2 * b ^ 2 ≤ 196 * X) :
    (a₁ + a₂ + a₃ + a₄ + b) ^ 2 ≤ 196 * X := by
  have hA : 36 * (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 529 * X := by
    zify at h1 h2 h3 h4 ⊢
    have hcs :
        144 * ((a₁ : ℤ) + a₂ + a₃ + a₄) ^ 2 ≤
          46 * (16 * (a₁ : ℤ) ^ 2 + 16 * a₂ ^ 2 + 9 * a₃ ^ 2 + 12 * a₄ ^ 2) := by
      nlinarith [sq_nonneg ((a₁ : ℤ) - a₂), sq_nonneg (16 * (a₁ : ℤ) - 9 * a₃),
        sq_nonneg (4 * (a₁ : ℤ) - 3 * a₄), sq_nonneg (16 * (a₂ : ℤ) - 9 * a₃),
        sq_nonneg (4 * (a₂ : ℤ) - 3 * a₄), sq_nonneg (3 * (a₃ : ℤ) - 4 * a₄)]
    nlinarith
  have hsum : 36 * 23 * 61 * ((a₁ + a₂ + a₃ + a₄) + b) ^ 2 ≤
      36 * 23 * 61 * (196 * X) := by
    zify at hA hb ⊢
    set A : ℤ := (a₁ : ℤ) + a₂ + a₃ + a₄
    have hcs2 : 36 * 23 * 61 * (A + (b : ℤ)) ^ 2 ≤
        84 * (61 * (36 * A ^ 2) + 23 * 36 * (b : ℤ) ^ 2) := by
      nlinarith [sq_nonneg (61 * A - 23 * (b : ℤ))]
    nlinarith
  exact Nat.le_of_mul_le_mul_left hsum (by decide)

/-- Iterated BFS ball of radius `k` from vertex `u` in `G`. -/
def bfsBall {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (u : V) : ℕ → Finset V
  | 0 => {u}
  | k + 1 => bfsBall G u k ∪ Finset.univ.filter fun w => ∃ x ∈ bfsBall G u k, G.edge x w = true

/-- Membership in `bfsBall G u 0`. -/
@[simp] theorem mem_bfsBall_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (u v : V) : v ∈ bfsBall G u 0 ↔ v = u := by
  simp [bfsBall]

/-- Membership in `bfsBall G u (k + 1)`. -/
theorem mem_bfsBall_succ {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (u v : V) (k : ℕ) :
    v ∈ bfsBall G u (k + 1) ↔ v ∈ bfsBall G u k ∨ ∃ x ∈ bfsBall G u k, G.edge x v = true := by
  simp [bfsBall]

/-- Every vertex reachable from `u` lies in `bfsBall G u k` for some `k`. -/
theorem exists_bfsBall_of_reach {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u v : V} (h : G.Reach u v) : ∃ k : ℕ, v ∈ bfsBall G u k := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hbc ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, (mem_bfsBall_succ G u _ k).mpr (Or.inr ⟨_, hk, hbc⟩)⟩

/-- In a DAG whose unique input is `u`, every vertex is reachable from `u`. -/
theorem reach_all_of_unique_input {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) (v : V) : G.Reach u v := by
  obtain ⟨w, hw, hrv⟩ := G.exists_input_reach v
  rw [huniq, Finset.mem_singleton] at hw
  exact hw ▸ hrv

/-- Shortest-path BFS distance from `u` in a unique-input DAG (`G.inputs = {u}`). -/
noncomputable def bfsDist {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) (v : V) : ℕ := by
  classical exact Nat.find (exists_bfsBall_of_reach G (reach_all_of_unique_input G huniq v))

/-- `bfsDist G huniq v = 0 ↔ v = u`. -/
theorem bfsDist_eq_zero_iff {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) (v : V) :
    bfsDist G huniq v = 0 ↔ v = u := by
  classical
  constructor
  · intro h0
    have hmem : v ∈ bfsBall G u (bfsDist G huniq v) :=
      Nat.find_spec (exists_bfsBall_of_reach G (reach_all_of_unique_input G huniq v))
    rw [h0, mem_bfsBall_zero] at hmem
    exact hmem
  · intro hv
    rw [hv]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (show u ∈ bfsBall G u 0 by simp))

/-- Every directed edge `(x, y)` increases `bfsDist` by at most `1`. -/
theorem bfsDist_le_succ_of_edge {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) {x y : V} (hxy : G.edge x y = true) :
    bfsDist G huniq y ≤ bfsDist G huniq x + 1 := by
  classical
  have hx : x ∈ bfsBall G u (bfsDist G huniq x) :=
    Nat.find_spec (exists_bfsBall_of_reach G (reach_all_of_unique_input G huniq x))
  exact Nat.find_min' _ ((mem_bfsBall_succ G u y _).mpr (Or.inr ⟨x, hx, hxy⟩))

/-- Every vertex `v` at `bfsDist v = d + 1` has a predecessor `p` at `bfsDist p = d`. -/
theorem exists_pred_bfsDist_pred {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) {v : V} {d : ℕ} (hv : bfsDist G huniq v = d + 1) :
    ∃ p ∈ G.pre v, bfsDist G huniq p = d := by
  classical
  have hmem : v ∈ bfsBall G u (d + 1) := by
    rw [← hv]
    exact Nat.find_spec (exists_bfsBall_of_reach G (reach_all_of_unique_input G huniq v))
  have hnot : v ∉ bfsBall G u d := by
    have hlt : d < Nat.find (exists_bfsBall_of_reach G (reach_all_of_unique_input G huniq v)) := by
      change d < bfsDist G huniq v; omega
    exact Nat.find_min (exists_bfsBall_of_reach G (reach_all_of_unique_input G huniq v)) hlt
  rcases (mem_bfsBall_succ G u v d).mp hmem with h1 | ⟨p, hp, hpv⟩
  · exact absurd h1 hnot
  · refine ⟨p, (G.mem_pre p v).mpr hpv, ?_⟩
    have hle : bfsDist G huniq p ≤ d := Nat.find_min' _ hp
    have hge := bfsDist_le_succ_of_edge G huniq hpv
    omega

/-- Level `i` of the BFS layering from `u`: `L(i) = { v | bfsDist v = i }`. -/
noncomputable def bfsLevel {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) (i : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v => bfsDist G huniq v = i

/-- Membership in `bfsLevel`. -/
@[simp] theorem mem_bfsLevel {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) (i : ℕ) (v : V) :
    v ∈ bfsLevel G huniq i ↔ bfsDist G huniq v = i := by
  classical simp [bfsLevel]

/-- `bfsLevel G huniq 0 = {u}`. -/
theorem bfsLevel_zero {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) : bfsLevel G huniq 0 = {u} := by
  ext v; simp [bfsDist_eq_zero_iff]

/-- Block sub-DAG `G_B'` on `B : Finset V` obtained from `G.induce B` by deleting all incoming
edges into entry layer `E ⊆ B`. Preserves acyclicity and `maxOutDeg`, and aligns inputs with `E`. -/
def blockEntrySubDAG {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (B E : Finset V) : VisitDAG { v : V // v ∈ B } where
  edge x y := G.edge x.1 y.1 && decide (y.1 ∉ E)
  rank x := G.rank x.1
  acyclic x y h := by
    simp only [Bool.and_eq_true] at h
    exact G.acyclic x.1 y.1 h.1

/-- `blockEntrySubDAG` has maximum out-degree at most `G.maxOutDeg`. -/
theorem blockEntrySubDAG_maxOutDeg_le {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (B E : Finset V) :
    (blockEntrySubDAG G B E).maxOutDeg ≤ G.maxOutDeg := by
  unfold VisitDAG.maxOutDeg
  rw [Finset.sup_le_iff]
  intro x _
  refine le_trans ?_ (G.card_suc_le_maxOutDeg x.1)
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro y hy
    have he := ((blockEntrySubDAG G B E).mem_suc x y).mp hy
    simp only [blockEntrySubDAG, Bool.and_eq_true] at he
    exact (G.mem_suc x.1 y.1).mpr he.1
  · intro a _ b _ h; exact Subtype.ext h

/-- Helper: given a DAG `H`, prefix `pref`, seeds `seeds` enabled by `pref` and disjoint from
`pref`, and an inclusive sub-DAG `r^(sin)`-visit bound `B` for each `K ⊆ H.des s`, visits
`⋃_{s ∈ seeds} H.des s` with boundary at every prefix bounded by `|pref.biUnion H.suc| + B`. -/
theorem singleton_inclusive_des_cover {V : Type} [Fintype V] [DecidableEq V] (H : VisitDAG V)
    {B : ℕ} (pref : List V) (hpref : IsVisitSeq H (ruleSin H) pref)
    (seeds : List V)
    (hseeds_en : ∀ s ∈ seeds, EnabledBy (ruleSin H) pref.toFinset s)
    (hseeds_disj : ∀ s ∈ seeds, Disjoint pref.toFinset (H.des s))
    (hseeds_ih : ∀ s ∈ seeds, ∀ (K : Finset V), K ⊆ H.des s →
      ∃ φ : List { z : V // z ∈ K }, IsVisit (H.induce K) (ruleSin (H.induce K)) φ ∧
        seqBoundaryComplexity (H.induce K) (ruleSin (H.induce K)) φ ≤ B) :
    ∃ ext : List V,
      IsVisitSeq H (ruleSin H) (pref ++ ext) ∧
      ext.toFinset = seeds.toFinset.biUnion H.des ∧
      ∀ k ≤ ext.length,
        (visitBoundary H (ruleSin H) (pref ++ ext.take k).toFinset).card ≤
          (pref.toFinset.biUnion H.suc).card + B := by
  induction seeds with
  | nil =>
      refine ⟨[], by simpa using hpref, by simp, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.take_zero, List.append_nil]
      have hsub : visitBoundary H (ruleSin H) pref.toFinset ⊆ pref.toFinset.biUnion H.suc := by
        intro w hw
        rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin] at hw
        rcases hw.2 with ⟨p, hp, hpp⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpp, (H.mem_suc p w).mpr ((H.mem_pre p w).mp hp)⟩
      exact le_trans (Finset.card_le_card hsub) (Nat.le_add_right _ _)
  | cons s ss ih =>
      obtain ⟨ext₁, hext₁_seq, hext₁_set, hext₁_b⟩ := ih
        (fun x hx => hseeds_en x (List.mem_cons_of_mem s hx))
        (fun x hx => hseeds_disj x (List.mem_cons_of_mem s hx))
        (fun x hx => hseeds_ih x (List.mem_cons_of_mem s hx))
      have hP₁_closed : ∀ x ∈ ext₁.toFinset, ∀ y, H.edge x y = true → y ∈ ext₁.toFinset := by
        intro x hx y hxy
        rw [hext₁_set, Finset.mem_biUnion] at hx ⊢
        rcases hx with ⟨t, ht, hxt⟩
        exact ⟨t, ht, (H.mem_des t y).mpr (H.reach_trans ((H.mem_des t x).mp hxt) (H.reach_of_edge hxy))⟩
      let K : Finset V := H.des s \ ext₁.toFinset
      have hK_sub : K ⊆ H.des s := Finset.sdiff_subset
      obtain ⟨φ, hφ_vis, hφ_b⟩ := hseeds_ih s (List.mem_cons_self ..) K hK_sub
      let φV : List V := φ.map Subtype.val
      have hφV_set : φV.toFinset = K := by
        ext x; simp only [φV, List.mem_toFinset, List.mem_map]
        exact ⟨fun ⟨y, _, h⟩ => h ▸ y.2, fun hx => ⟨⟨x, hx⟩, mem_of_isVisit hφ_vis ⟨x, hx⟩, rfl⟩⟩
      have hK_disj : Disjoint (pref ++ ext₁).toFinset K := by
        rw [List.toFinset_append, Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_of_subset_right hK_sub (hseeds_disj s (List.mem_cons_self ..)),
          Finset.disjoint_sdiff⟩
      have hKE_closed : ∀ x ∈ ext₁.toFinset ∪ K, ∀ y, H.edge x y = true → y ∈ ext₁.toFinset ∪ K := by
        intro x hx y hxy
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ (hP₁_closed x h1 y hxy)
        · have hy_des : y ∈ H.des s :=
            (H.mem_des s y).mpr (H.reach_trans ((H.mem_des s x).mp (hK_sub h2)) (H.reach_of_edge hxy))
          by_cases hy1 : y ∈ ext₁.toFinset
          · exact Finset.mem_union_left _ hy1
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy_des, hy1⟩)
      have hK_pred_in_K : ∀ (x : { z : V // z ∈ K }), x.1 ≠ s → ((H.induce K).pre x).Nonempty := by
        intro x hne
        have hpr : H.ProperReach s x.1 :=
          (H.properReach_iff_reach_ne s x.1).mpr ⟨(H.mem_des s x.1).mp (hK_sub x.2), hne.symm⟩
        cases hpr with
        | single hedge =>
            have hsK : s ∈ K := Finset.mem_sdiff.mpr ⟨H.self_mem_des s,
              fun hs1 => (Finset.mem_sdiff.mp x.2).2 (hP₁_closed s hs1 x.1 hedge)⟩
            exact ⟨⟨s, hsK⟩, ((H.induce K).mem_pre ⟨s, hsK⟩ x).mpr hedge⟩
        | tail hsm hmx =>
            have hmK : _ ∈ K := Finset.mem_sdiff.mpr ⟨(H.mem_des s _).mpr hsm.to_reflTransGen,
              fun hm1 => (Finset.mem_sdiff.mp x.2).2 (hP₁_closed _ hm1 x.1 hmx)⟩
            exact ⟨⟨_, hmK⟩, ((H.induce K).mem_pre ⟨_, hmK⟩ x).mpr hmx⟩
      have hnew_seq : IsVisitSeq H (ruleSin H) ((pref ++ ext₁) ++ φV) := by
        rw [isVisitSeq_append_iff]
        refine ⟨hext₁_seq, hφ_vis.1.1.map Subtype.val_injective, by simpa [hφV_set] using hK_disj, ?_⟩
        intro i hi
        have hi' : i < φ.length := by simpa [φV] using hi
        have hget : φV.get ⟨i, hi⟩ = (φ.get ⟨i, hi'⟩).1 := by simp [φV]
        rw [hget]
        let x := φ.get ⟨i, hi'⟩
        by_cases hxs : x.1 = s
        · rw [hxs]
          exact enabledBy_mono (fun z hz => Finset.mem_union_left _ (by simp [hz]))
            (hseeds_en s (List.mem_cons_self ..))
        · have hstep := (enabledBy_ruleSin _ _).mp (hφ_vis.1.2 i hi')
          rw [enabledBy_ruleSin]
          rcases hstep with hpre0 | ⟨p, hp, hptake⟩
          · exact absurd hpre0 (hK_pred_in_K x hxs).ne_empty
          · refine Or.inr ⟨p.1, (H.mem_pre p.1 x.1).mpr (((H.induce K).mem_pre p x).mp hp),
              Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)⟩
            dsimp only [φV]; rw [← List.map_take]
            exact List.mem_map_of_mem (List.mem_toFinset.mp hptake)
      refine ⟨ext₁ ++ φV, by simpa [List.append_assoc] using hnew_seq, ?_, ?_⟩
      · rw [List.toFinset_append, hext₁_set, hφV_set, List.toFinset_cons, Finset.biUnion_insert]
        ext x
        simp only [K, Finset.mem_union, Finset.mem_sdiff, hext₁_set]
        tauto
      · intro k hk
        by_cases hk1 : k ≤ ext₁.length
        · rw [List.take_append_of_le_length hk1]; exact hext₁_b k hk1
        · push Not at hk1
          let j := k - ext₁.length
          have hjle : j ≤ φ.length := by simp only [List.length_append, φV, List.length_map] at hk; omega
          have htk : (ext₁ ++ φV).take k = ext₁ ++ φV.take j := by
            rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hk1)]
          rw [htk, ← List.append_assoc]
          have hsub : visitBoundary H (ruleSin H) ((pref ++ ext₁) ++ φV.take j).toFinset ⊆
              (pref.toFinset.biUnion H.suc) ∪
                (visitBoundary (H.induce K) (ruleSin (H.induce K)) (φ.take j).toFinset).image Subtype.val := by
            intro w hw
            rw [mem_visitBoundary, List.toFinset_append, List.toFinset_append, nonemptyEnabledBy_ruleSin] at hw
            rcases hw with ⟨hw_not, ⟨p, hp, hpmem⟩⟩
            have hpw : H.edge p w = true := (H.mem_pre p w).mp hp
            rcases Finset.mem_union.mp hpmem with h12 | h3
            · rcases Finset.mem_union.mp h12 with hp_pref | hp_ext₁
              · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp_pref, (H.mem_suc p w).mpr hpw⟩)
              · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ (hP₁_closed p hp_ext₁ w hpw))) hw_not
            · dsimp only [φV] at h3; rw [← List.map_take] at h3
              rcases List.mem_map.mp (List.mem_toFinset.mp h3) with ⟨y, hy_take, rfl⟩
              have hw_in_KE := hKE_closed y.1 (Finset.mem_union_right _ y.2) w hpw
              have hw_not_ext₁ : w ∉ ext₁.toFinset := fun h =>
                hw_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
              have hwK : w ∈ K := (Finset.mem_union.mp hw_in_KE).resolve_left hw_not_ext₁
              refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w, hwK⟩, ?_, rfl⟩)
              rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin]
              refine ⟨fun hm => hw_not (Finset.mem_union_right _ (by
                dsimp only [φV]; rw [List.mem_toFinset, ← List.map_take]
                exact List.mem_map_of_mem (List.mem_toFinset.mp hm))),
                ⟨y, ((H.induce K).mem_pre y ⟨w, hwK⟩).mpr hpw, List.mem_toFinset.mpr hy_take⟩⟩
          calc (visitBoundary H (ruleSin H) ((pref ++ ext₁) ++ φV.take j).toFinset).card
              ≤ ((pref.toFinset.biUnion H.suc) ∪
                  (visitBoundary (H.induce K) (ruleSin (H.induce K))
                    (φ.take j).toFinset).image Subtype.val).card := Finset.card_le_card hsub
            _ ≤ (pref.toFinset.biUnion H.suc).card +
                  (visitBoundary (H.induce K) (ruleSin (H.induce K)) (φ.take j).toFinset).card :=
                le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
            _ ≤ (pref.toFinset.biUnion H.suc).card + B :=
                Nat.add_le_add_left (le_trans (card_visitBoundary_take_le _ _ φ hjle) hφ_b) _

/-- Helper for Theorem 10 Case 1 (multiple inputs): splits `G` into `D = G.des u` and `V \ D`,
gluing visits of `G.induce D` and `G.induce (V \ D)` with peak boundary `max b₁ b₂`. -/
theorem thm10_case1_glue {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (hu : u ∈ G.inputs) {ψ₁ : List { x : V // x ∈ G.des u }}
    {ψ₂ : List { x : V // x ∈ Finset.univ \ G.des u }}
    (hψ₁ : IsVisit (G.induce (G.des u)) (ruleSin _) ψ₁)
    (hψ₂ : IsVisit (G.induce (Finset.univ \ G.des u)) (ruleSin _) ψ₂) :
    IsVisit G (ruleSin G) (ψ₁.map Subtype.val ++ ψ₂.map Subtype.val) ∧
      seqBoundaryComplexity G (ruleSin G) (ψ₁.map Subtype.val ++ ψ₂.map Subtype.val) ≤
        max (seqBoundaryComplexity (G.induce (G.des u)) (ruleSin _) ψ₁)
          (seqBoundaryComplexity (G.induce (Finset.univ \ G.des u)) (ruleSin _) ψ₂) := by
  let D := G.des u
  let R := Finset.univ \ D
  let ψ₁V := ψ₁.map Subtype.val
  let ψ₂V := ψ₂.map Subtype.val
  have huD : u ∈ D := G.self_mem_des u
  have hD_closed : ∀ x ∈ D, ∀ y, G.edge x y = true → y ∈ D := fun x hx y hxy =>
    (G.mem_des u y).mpr (G.reach_trans ((G.mem_des u x).mp hx) (G.reach_of_edge hxy))
  have hψ₁V_seq : IsVisitSeq G (ruleSin G) ψ₁V := by
    refine ⟨hψ₁.1.1.map Subtype.val_injective, fun i hi => ?_⟩
    have hi' : i < ψ₁.length := by simpa [ψ₁V] using hi
    have hget : ψ₁V.get ⟨i, hi⟩ = (ψ₁.get ⟨i, hi'⟩).1 := by simp [ψ₁V]
    rw [hget]
    let x := ψ₁.get ⟨i, hi'⟩
    by_cases hxu : x.1 = u
    · rw [hxu, enabledBy_ruleSin]; exact Or.inl ((G.mem_inputs u).mp hu)
    · have hstep := (enabledBy_ruleSin _ _).mp (hψ₁.1.2 i hi')
      rw [enabledBy_ruleSin]
      rcases hstep with hpre0 | ⟨p, hp, hptake⟩
      · exfalso
        have hpr : G.ProperReach u x.1 :=
          (G.properReach_iff_reach_ne u x.1).mpr ⟨(G.mem_des u x.1).mp x.2, fun h => hxu h.symm⟩
        cases hpr with
        | single hedge =>
            let uD : { z : V // z ∈ D } := ⟨u, huD⟩
            exact Finset.notMem_empty uD (hpre0 ▸ ((G.induce D).mem_pre uD x).mpr hedge)
        | tail hum hmx =>
            let mD : { z : V // z ∈ D } := ⟨_, (G.mem_des u _).mpr hum.to_reflTransGen⟩
            exact Finset.notMem_empty mD (hpre0 ▸ ((G.induce D).mem_pre mD x).mpr hmx)
      · refine Or.inr ⟨p.1, (G.mem_pre p.1 x.1).mpr (((G.induce D).mem_pre p x).mp hp), ?_⟩
        dsimp only [ψ₁V]; rw [List.mem_toFinset, ← List.map_take]
        exact List.mem_map_of_mem (List.mem_toFinset.mp hptake)
  have hψ₁V_set : ψ₁V.toFinset = D := by
    ext x; simp only [ψ₁V, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨y, _, h⟩ => h ▸ y.2, fun hx => ⟨⟨x, hx⟩, mem_of_isVisit hψ₁ ⟨x, hx⟩, rfl⟩⟩
  have hfull_seq : IsVisitSeq G (ruleSin G) (ψ₁V ++ ψ₂V) := by
    rw [isVisitSeq_append_iff]
    refine ⟨hψ₁V_seq, hψ₂.1.1.map Subtype.val_injective, ?_, ?_⟩
    · rw [hψ₁V_set, Finset.disjoint_left]
      intro x hxD hx2
      rcases List.mem_map.mp (List.mem_toFinset.mp hx2) with ⟨y, _, rfl⟩
      exact (Finset.mem_sdiff.mp y.2).2 hxD
    · intro i hi
      have hi' : i < ψ₂.length := by simpa [ψ₂V] using hi
      have hget : ψ₂V.get ⟨i, hi⟩ = (ψ₂.get ⟨i, hi'⟩).1 := by simp [ψ₂V]
      rw [hget]
      let x := ψ₂.get ⟨i, hi'⟩
      have hstep := (enabledBy_ruleSin _ _).mp (hψ₂.1.2 i hi')
      rw [enabledBy_ruleSin]
      rcases hstep with hpre0 | ⟨p, hp, hptake⟩
      · refine Or.inl ?_
        ext p; simp only [VisitDAG.mem_pre, Finset.notMem_empty, iff_false]
        intro hpx
        have hpR : p ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hpD =>
          (Finset.mem_sdiff.mp x.2).2 (hD_closed p hpD x.1 hpx)⟩
        let pR : { z : V // z ∈ R } := ⟨p, hpR⟩
        exact Finset.notMem_empty pR (hpre0 ▸ ((G.induce R).mem_pre pR x).mpr hpx)
      · refine Or.inr ⟨p.1, (G.mem_pre p.1 x.1).mpr (((G.induce R).mem_pre p x).mp hp),
          Finset.mem_union_right _ ?_⟩
        dsimp only [ψ₂V]; rw [List.mem_toFinset, ← List.map_take]
        exact List.mem_map_of_mem (List.mem_toFinset.mp hptake)
  have hfull_len : (ψ₁V ++ ψ₂V).length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hfull_seq.1]
    have huniv : (ψ₁V ++ ψ₂V).toFinset = Finset.univ := by
      rw [List.toFinset_append, hψ₁V_set]
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hxD : x ∈ D
      · exact Or.inl hxD
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxD⟩
        exact Or.inr (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨⟨x, hxR⟩, mem_of_isVisit hψ₂ ⟨x, hxR⟩, rfl⟩))
    rw [huniv, Finset.card_univ]
  refine ⟨⟨hfull_seq, hfull_len⟩, ?_⟩
  rw [seqBoundaryComplexity_le_iff]
  intro i hi
  by_cases hi1 : i ≤ ψ₁V.length
  · rw [List.take_append_of_le_length hi1]
    have hi1' : i ≤ ψ₁.length := by simpa [ψ₁V] using hi1
    have hsub : visitBoundary G (ruleSin G) (ψ₁V.take i).toFinset ⊆
        (visitBoundary (G.induce D) (ruleSin _) (ψ₁.take i).toFinset).image Subtype.val := by
      intro w hw
      rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin] at hw
      rcases hw with ⟨hw_not, ⟨p, hp, hpm⟩⟩
      dsimp only [ψ₁V] at hpm; rw [← List.map_take] at hpm
      rcases List.mem_map.mp (List.mem_toFinset.mp hpm) with ⟨y, hy_take, rfl⟩
      have hwD : w ∈ D := hD_closed y.1 y.2 w ((G.mem_pre y.1 w).mp hp)
      refine Finset.mem_image.mpr ⟨⟨w, hwD⟩, ?_, rfl⟩
      rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin]
      refine ⟨fun hm => hw_not (by
          dsimp only [ψ₁V]; rw [List.mem_toFinset, ← List.map_take]
          exact List.mem_map_of_mem (List.mem_toFinset.mp hm)),
        ⟨y, ((G.induce D).mem_pre y ⟨w, hwD⟩).mpr ((G.mem_pre y.1 w).mp hp), List.mem_toFinset.mpr hy_take⟩⟩
    exact le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
      (le_trans (card_visitBoundary_take_le _ _ ψ₁ hi1') (Nat.le_max_left _ _))
  · push Not at hi1
    let j := i - ψ₁V.length
    have hjle : j ≤ ψ₂.length := by
      dsimp only [j, ψ₁V]
      simp only [List.length_append, List.length_map] at hi ⊢; omega
    rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hi1)]
    have hsub : visitBoundary G (ruleSin G) (ψ₁V ++ ψ₂V.take j).toFinset ⊆
        (visitBoundary (G.induce R) (ruleSin _) (ψ₂.take j).toFinset).image Subtype.val := by
      intro w hw
      rw [mem_visitBoundary, List.toFinset_append, hψ₁V_set, nonemptyEnabledBy_ruleSin] at hw
      rcases hw with ⟨hw_not, ⟨p, hp, hpm⟩⟩
      have hpw : G.edge p w = true := (G.mem_pre p w).mp hp
      rcases Finset.mem_union.mp hpm with hpD | hp2
      · exact absurd (Finset.mem_union_left _ (hD_closed p hpD w hpw)) hw_not
      · dsimp only [ψ₂V] at hp2; rw [← List.map_take] at hp2
        rcases List.mem_map.mp (List.mem_toFinset.mp hp2) with ⟨y, hy_take, rfl⟩
        have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hw_not (Finset.mem_union_left _ h)⟩
        refine Finset.mem_image.mpr ⟨⟨w, hwR⟩, ?_, rfl⟩
        rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin]
        refine ⟨fun hm => hw_not (Finset.mem_union_right _ (by
          dsimp only [ψ₂V]; rw [List.mem_toFinset, ← List.map_take]
          exact List.mem_map_of_mem (List.mem_toFinset.mp hm))),
          ⟨y, ((G.induce R).mem_pre y ⟨w, hwR⟩).mpr hpw, List.mem_toFinset.mpr hy_take⟩⟩
    exact le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
      (le_trans (card_visitBoundary_take_le _ _ ψ₂ hjle) (Nat.le_max_right _ _))

/-- Helper for Theorem 10 Case 2: non-bottleneck block height bound
`9 * (d_hi * d_out)^2 ≤ 16 * (d_out * n)`. -/
theorem thm10_block_height_bound {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) (lo d_hi : ℕ) (hVpos : 0 < Fintype.card V)
    (hnot_bot : ∀ t < d_hi,
      9 * (G.maxOutDeg * Fintype.card V) < 16 * (bfsLevel G huniq (lo + 1 + t)).card ^ 2) :
    9 * (d_hi * G.maxOutDeg) ^ 2 ≤ 16 * (G.maxOutDeg * Fintype.card V) := by
  by_cases hm0 : d_hi = 0
  · simp [hm0]
  · let lvlSet := Finset.range d_hi
    obtain ⟨t₀, ht₀, ht₀_min⟩ :=
      Finset.exists_min_image lvlSet (fun t => (bfsLevel G huniq (lo + 1 + t)).card)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
    let minL := (bfsLevel G huniq (lo + 1 + t₀)).card
    have hsum_le : d_hi * minL ≤ Fintype.card V := by
      have h1 : d_hi * minL ≤ ∑ t ∈ lvlSet, (bfsLevel G huniq (lo + 1 + t)).card := by
        calc d_hi * minL = ∑ _t ∈ lvlSet, minL := by simp [lvlSet]
          _ ≤ ∑ t ∈ lvlSet, (bfsLevel G huniq (lo + 1 + t)).card :=
              Finset.sum_le_sum fun t ht => ht₀_min t ht
      have h2 : (lvlSet.biUnion fun t => bfsLevel G huniq (lo + 1 + t)).card =
          ∑ t ∈ lvlSet, (bfsLevel G huniq (lo + 1 + t)).card := by
        apply Finset.card_biUnion
        intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        rw [mem_bfsLevel] at hxa hxb; omega
      exact le_trans h1 (h2 ▸ Finset.card_le_univ _)
    have hmin_gt : 9 * (G.maxOutDeg * Fintype.card V) < 16 * minL ^ 2 :=
      hnot_bot t₀ (Finset.mem_range.mp ht₀)
    have hmul1 : 9 * G.maxOutDeg * Fintype.card V * d_hi ^ 2 ≤ 16 * (d_hi * minL) ^ 2 := by
      have h' : (9 * (G.maxOutDeg * Fintype.card V)) * d_hi ^ 2 ≤ (16 * minL ^ 2) * d_hi ^ 2 :=
        Nat.mul_le_mul_right _ (le_of_lt hmin_gt)
      calc 9 * G.maxOutDeg * Fintype.card V * d_hi ^ 2
          ≤ 16 * minL ^ 2 * d_hi ^ 2 := by linarith
        _ = 16 * (d_hi * minL) ^ 2 := by ring
    have hmul2 : 16 * (d_hi * minL) ^ 2 ≤ 16 * Fintype.card V ^ 2 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hsum_le 2)
    have hdiv : 9 * G.maxOutDeg * d_hi ^ 2 ≤ 16 * Fintype.card V :=
      Nat.le_of_mul_le_mul_right (by nlinarith : 9 * G.maxOutDeg * d_hi ^ 2 * Fintype.card V ≤
        16 * Fintype.card V * Fintype.card V) hVpos
    calc 9 * (d_hi * G.maxOutDeg) ^ 2
        = G.maxOutDeg * (9 * G.maxOutDeg * d_hi ^ 2) := by ring
      _ ≤ G.maxOutDeg * (16 * Fintype.card V) := Nat.mul_le_mul_left G.maxOutDeg hdiv
      _ = 16 * (G.maxOutDeg * Fintype.card V) := by ring

/-- Helper for Theorem 10 Case 2.2.b: given a block sub-DAG `G_B` (`maxOutDeg ≤ D`, BFS levels
in `[lo, lo + d_hi]`) where some vertex `y` maximizes rank among `{v | |V| < 2 * |G_B.des v|}`,
and a bound `Bsub` for every half-sized induced sub-DAG of `G_B`, constructs an `r^(sin)`-visit
of `G_B` with boundary complexity at most `d_hi * D + D + Bsub`. -/
theorem thm10_block_case22b {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) {lo d_hi Bsub : ℕ}
    (B : Finset V) (hB : B = Finset.univ.filter fun v =>
      lo ≤ bfsDist G huniq v ∧ bfsDist G huniq v < lo + 1 + d_hi)
    (y : { v : V // v ∈ B })
    (hy_big : Fintype.card V < 2 * ((blockEntrySubDAG G B (bfsLevel G huniq lo)).des y).card)
    (hsuc_half : ∀ z ∈ (blockEntrySubDAG G B (bfsLevel G huniq lo)).suc y,
      2 * ((blockEntrySubDAG G B (bfsLevel G huniq lo)).des z).card ≤ Fintype.card V)
    (hhalf_ih : ∀ K : Finset { v : V // v ∈ B }, 2 * K.card ≤ Fintype.card V →
      ∃ φ : List { x : { v : V // v ∈ B } // x ∈ K },
        IsVisit ((blockEntrySubDAG G B (bfsLevel G huniq lo)).induce K) (ruleSin _) φ ∧
        seqBoundaryComplexity ((blockEntrySubDAG G B (bfsLevel G huniq lo)).induce K) (ruleSin _) φ ≤ Bsub) :
    ∃ φ : List { v : V // v ∈ B },
      IsVisit (blockEntrySubDAG G B (bfsLevel G huniq lo)) (ruleSin _) φ ∧
      seqBoundaryComplexity (blockEntrySubDAG G B (bfsLevel G huniq lo)) (ruleSin _) φ ≤
        d_hi * G.maxOutDeg + G.maxOutDeg + Bsub := by
  let Llo := bfsLevel G huniq lo
  let G_B := blockEntrySubDAG G B Llo
  have hGB_deg : G_B.maxOutDeg ≤ G.maxOutDeg := blockEntrySubDAG_maxOutDeg_le G B Llo
  have hmemB : ∀ v, v ∈ B ↔ lo ≤ bfsDist G huniq v ∧ bfsDist G huniq v < lo + 1 + d_hi := by
    intro v; rw [hB]; simp
  have hex_path : ∀ (s : ℕ) (w : { v : V // v ∈ B }), bfsDist G huniq w.1 = lo + s →
      ∃ π : List { v : V // v ∈ B }, IsVisitSeq G_B (ruleSin G_B) (π ++ [w]) ∧
        π.length = s ∧ ∀ x ∈ π, G_B.ProperReach x w := by
    intro s
    induction s with
    | zero =>
        intro w hw
        have hpre0 : G_B.pre w = ∅ := by
          ext p; simp only [VisitDAG.mem_pre, G_B, blockEntrySubDAG, Bool.and_eq_true,
            decide_eq_true_eq, Finset.notMem_empty, iff_false]
          intro h; exact h.2 ((mem_bfsLevel G huniq lo w.1).mpr (by omega))
        refine ⟨[], isVisitSeq_append_singleton (isVisitSeq_nil G_B _) List.not_mem_nil
          ((enabledBy_ruleSin _ _).mpr (Or.inl hpre0)), rfl, fun _ h => absurd h List.not_mem_nil⟩
    | succ s ihs =>
        intro w hw
        obtain ⟨p, hp, hpd⟩ := exists_pred_bfsDist_pred G huniq (d := lo + s) (by omega)
        have hwB := (hmemB w.1).mp w.2
        have hpB : p ∈ B := (hmemB p).mpr ⟨by omega, by omega⟩
        let p' : { v : V // v ∈ B } := ⟨p, hpB⟩
        have hp'w : G_B.edge p' w = true := by
          simp only [G_B, blockEntrySubDAG, Bool.and_eq_true, decide_eq_true_eq, Llo, mem_bfsLevel]
          exact ⟨(G.mem_pre p w.1).mp hp, by omega⟩
        obtain ⟨π', hπ'_seq, hπ'_len, hπ'_pr⟩ := ihs p' hpd
        have hw_not : w ∉ π' ++ [p'] := by
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · have := G_B.properReach_rank_lt (hπ'_pr w h1); have := G_B.acyclic p' w hp'w; omega
          · rw [List.mem_singleton.mp h2] at hp'w; exact Nat.lt_irrefl _ (G_B.acyclic p' p' hp'w)
        refine ⟨π' ++ [p'], isVisitSeq_append_singleton hπ'_seq hw_not
          ((enabledBy_ruleSin _ _).mpr (Or.inr ⟨p', (G_B.mem_pre p' w).mpr hp'w, by simp⟩)),
          by simp [hπ'_len], fun x hx => ?_⟩
        rcases List.mem_append.mp hx with h1 | h2
        · exact Relation.TransGen.tail (hπ'_pr x h1) hp'w
        · rw [List.mem_singleton.mp h2]; exact G_B.properReach_of_edge hp'w
  have hyB := (hmemB y.1).mp y.2
  obtain ⟨π, hπy_seq, hπ_len, hπ_pr⟩ := hex_path (bfsDist G huniq y.1 - lo) y (by omega)
  have hπ_len_le : π.length ≤ d_hi := by omega
  obtain ⟨ψ_y, hψy_seq, hψy_set, hψy_b⟩ :=
    singleton_inclusive_des_cover G_B (B := Bsub) (π ++ [y]) hπy_seq (G_B.suc y).toList
      (fun z hz => (enabledBy_ruleSin _ _).mpr (Or.inr ⟨y,
        (G_B.mem_pre y z).mpr ((G_B.mem_suc y z).mp (Finset.mem_toList.mp hz)), by simp⟩))
      (fun z hz => by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hyz := G_B.acyclic y z ((G_B.mem_suc y z).mp (Finset.mem_toList.mp hz))
        have hzx := G_B.reach_rank_le ((G_B.mem_des z x).mp hx2)
        rcases List.mem_append.mp (List.mem_toFinset.mp hx1) with hxπ | hxy
        · have := G_B.properReach_rank_lt (hπ_pr x hxπ); omega
        · rw [List.mem_singleton.mp hxy] at hzx; omega)
      (fun z hz K hKsub => hhalf_ih K
        (le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hKsub)) (hsuc_half z (Finset.mem_toList.mp hz))))
  have hDy_eq : insert y ψ_y.toFinset = G_B.des y := by
    rw [hψy_set]; ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList,
      VisitDAG.mem_suc, VisitDAG.mem_des]
    constructor
    · rintro (rfl | ⟨z, hyz, hzx⟩)
      · exact G_B.reach_refl x
      · exact G_B.reach_trans (G_B.reach_of_edge hyz) hzx
    · intro hyx
      cases Relation.ReflTransGen.cases_head hyx with
      | inl hEq => exact Or.inl hEq.symm
      | inr hstep => rcases hstep with ⟨z, hyz, hzx⟩; exact Or.inr ⟨z, hyz, hzx⟩
  let pref1 := (π ++ [y]) ++ ψ_y
  let W : Finset { v : V // v ∈ B } := Finset.univ \ pref1.toFinset
  have hW_half : 2 * W.card ≤ Fintype.card V := by
    have hDy_sub : G_B.des y ⊆ pref1.toFinset := by
      rw [← hDy_eq]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · simp [pref1]
      · simp [pref1, List.mem_toFinset.mp hx2]
    have h1 : W.card = Fintype.card { v : V // v ∈ B } - pref1.toFinset.card := by
      simp only [W, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have h2 := Finset.card_le_card hDy_sub
    have hB_le : Fintype.card { v : V // v ∈ B } ≤ Fintype.card V := by
      rw [Fintype.card_coe]; exact Finset.card_le_univ B
    have hy_big' : Fintype.card V < 2 * (G_B.des y).card := hy_big
    omega
  obtain ⟨ψ_W, hψW_vis, hψW_b⟩ := hhalf_ih W hW_half
  let ψWV := ψ_W.map Subtype.val
  have hfull_seq : IsVisitSeq G_B (ruleSin G_B) (pref1 ++ ψWV) := by
    rw [isVisitSeq_append_iff]
    refine ⟨hψy_seq, hψW_vis.1.1.map Subtype.val_injective, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases List.mem_map.mp (List.mem_toFinset.mp hx2) with ⟨z, _, rfl⟩
      exact (Finset.mem_sdiff.mp z.2).2 hx1
    · intro idx hidx
      have hidx' : idx < ψ_W.length := by simpa [ψWV] using hidx
      have hget : ψWV.get ⟨idx, hidx⟩ = (ψ_W.get ⟨idx, hidx'⟩).1 := by simp [ψWV]
      rw [hget]
      let z := ψ_W.get ⟨idx, hidx'⟩
      have hstep := (enabledBy_ruleSin _ _).mp (hψW_vis.1.2 idx hidx')
      rw [enabledBy_ruleSin]
      rcases hstep with hpre0 | ⟨p, hp, hptake⟩
      · by_cases hGpre : G_B.pre z.1 = ∅
        · exact Or.inl hGpre
        · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hGpre
          refine Or.inr ⟨p, hp, Finset.mem_union_left _ ?_⟩
          by_contra hpnot
          let pW : { x : { v : V // v ∈ B } // x ∈ W } :=
            ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpnot⟩⟩
          exact Finset.notMem_empty pW
            (hpre0 ▸ ((G_B.induce W).mem_pre pW z).mpr ((G_B.mem_pre p z.1).mp hp))
      · refine Or.inr ⟨p.1, (G_B.mem_pre p.1 z.1).mpr (((G_B.induce W).mem_pre p z).mp hp),
          Finset.mem_union_right _ ?_⟩
        dsimp only [ψWV]; rw [List.mem_toFinset, ← List.map_take]
        exact List.mem_map_of_mem (List.mem_toFinset.mp hptake)
  have hfull_len : (pref1 ++ ψWV).length = Fintype.card { v : V // v ∈ B } := by
    rw [← List.toFinset_card_of_nodup hfull_seq.1]
    have huniv : (pref1 ++ ψWV).toFinset = Finset.univ := by
      ext x; simp only [List.toFinset_append, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hx : x ∈ pref1.toFinset
      · exact Or.inl hx
      · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        exact Or.inr (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨⟨x, hxW⟩, mem_of_isVisit hψW_vis ⟨x, hxW⟩, rfl⟩))
    rw [huniv, Finset.card_univ]
  have hπ_suc_card : (π.toFinset.biUnion G_B.suc).card ≤ d_hi * G.maxOutDeg := by
    calc (π.toFinset.biUnion G_B.suc).card
        ≤ ∑ x ∈ π.toFinset, (G_B.suc x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ π.toFinset, G.maxOutDeg :=
          Finset.sum_le_sum fun x _ => le_trans (G_B.card_suc_le_maxOutDeg x) hGB_deg
      _ = π.toFinset.card * G.maxOutDeg := by simp
      _ ≤ d_hi * G.maxOutDeg := Nat.mul_le_mul_right _ (le_trans (List.toFinset_card_le π) hπ_len_le)
  have hπy_suc_card : ((π ++ [y]).toFinset.biUnion G_B.suc).card ≤ d_hi * G.maxOutDeg + G.maxOutDeg := by
    have hsub : (π ++ [y]).toFinset.biUnion G_B.suc ⊆ (π.toFinset.biUnion G_B.suc) ∪ G_B.suc y := by
      intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨x, hx, hxw⟩
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with h1 | rfl
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, h1, hxw⟩)
      · exact Finset.mem_union_right _ hxw
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add hπ_suc_card (le_trans (G_B.card_suc_le_maxOutDeg y) hGB_deg)))
  refine ⟨pref1 ++ ψWV, ⟨hfull_seq, hfull_len⟩, ?_⟩
  rw [seqBoundaryComplexity_le_iff]
  intro t ht
  by_cases ht1 : t ≤ (π ++ [y]).length
  · have htk : (pref1 ++ ψWV).take t = (π ++ [y]).take t := by
      dsimp only [pref1]; rw [List.append_assoc]; exact List.take_append_of_le_length ht1
    rw [htk]
    have hsub : visitBoundary G_B (ruleSin G_B) ((π ++ [y]).take t).toFinset ⊆
        (π ++ [y]).toFinset.biUnion G_B.suc := by
      intro w hw; rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin] at hw
      rcases hw.2 with ⟨p, hp, hpm⟩
      exact Finset.mem_biUnion.mpr ⟨p,
        List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hpm)),
        (G_B.mem_suc p w).mpr ((G_B.mem_pre p w).mp hp)⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans hπy_suc_card (Nat.le_add_right _ _))
  · by_cases ht2 : t ≤ pref1.length
    · have htk : (pref1 ++ ψWV).take t = (π ++ [y]) ++ ψ_y.take (t - (π ++ [y]).length) := by
        rw [List.take_append_of_le_length ht2]; dsimp only [pref1]
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [htk]
      have hle : t - (π ++ [y]).length ≤ ψ_y.length := by
        dsimp only [pref1] at ht2; rw [List.length_append] at ht2; omega
      exact le_trans (hψy_b _ hle) (Nat.add_le_add_right hπy_suc_card Bsub)
    · push Not at ht2
      let j := t - pref1.length
      have hjle : j ≤ ψ_W.length := by
        have hlen : (pref1 ++ ψWV).length = pref1.length + ψ_W.length := by simp [ψWV]
        omega
      rw [List.take_append, List.take_of_length_le (Nat.le_of_lt ht2)]
      have hsub : visitBoundary G_B (ruleSin G_B) (pref1 ++ ψWV.take j).toFinset ⊆
          (π.toFinset.biUnion G_B.suc) ∪
            (visitBoundary (G_B.induce W) (ruleSin _) (ψ_W.take j).toFinset).image Subtype.val := by
        intro w hw
        rw [mem_visitBoundary, List.toFinset_append, nonemptyEnabledBy_ruleSin] at hw
        rcases hw with ⟨hw_not, ⟨p, hp, hpmem⟩⟩
        have hpw : G_B.edge p w = true := (G_B.mem_pre p w).mp hp
        rcases Finset.mem_union.mp hpmem with hp1 | hp2
        · have hpπ : p ∈ π.toFinset := by
            simp only [pref1, List.toFinset_append, Finset.mem_union] at hp1
            rcases hp1 with h1 | h2
            · simp only [List.toFinset_cons, List.toFinset_nil,
                Finset.mem_insert, Finset.notMem_empty, or_false] at h1
              rcases h1 with hπp | hpy
              · exact hπp
              · exfalso
                rw [hpy] at hpw
                have hwD : w ∈ insert y ψ_y.toFinset := hDy_eq.symm ▸ (G_B.mem_des y w).mpr (G_B.reach_of_edge hpw)
                rcases Finset.mem_insert.mp hwD with rfl | hwψy
                · exact hw_not (by simp [pref1])
                · exact hw_not (by simp [pref1, List.mem_toFinset.mp hwψy])
            · exfalso
              have hwD : w ∈ insert y ψ_y.toFinset := hDy_eq.symm ▸
                (G_B.mem_des y w).mpr (G_B.reach_trans ((G_B.mem_des y p).mp (hDy_eq ▸ Finset.mem_insert_of_mem h2))
                  (G_B.reach_of_edge hpw))
              rcases Finset.mem_insert.mp hwD with rfl | hwψy
              · exact hw_not (by simp [pref1])
              · exact hw_not (by simp [pref1, List.mem_toFinset.mp hwψy])
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hpπ, (G_B.mem_suc p w).mpr hpw⟩)
        · dsimp only [ψWV] at hp2; rw [← List.map_take] at hp2
          rcases List.mem_map.mp (List.mem_toFinset.mp hp2) with ⟨q, hq_take, rfl⟩
          have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hw_not (Finset.mem_union_left _ h)⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w, hwW⟩, ?_, rfl⟩)
          rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin]
          refine ⟨fun hm => hw_not (Finset.mem_union_right _ (by
            dsimp only [ψWV]; rw [List.mem_toFinset, ← List.map_take]
            exact List.mem_map_of_mem (List.mem_toFinset.mp hm))),
            ⟨q, ((G_B.induce W).mem_pre q ⟨w, hwW⟩).mpr hpw, List.mem_toFinset.mpr hq_take⟩⟩
      have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hc2 : ((visitBoundary (G_B.induce W) (ruleSin _) (ψ_W.take j).toFinset).image Subtype.val).card ≤ Bsub :=
        le_trans Finset.card_image_le (le_trans (card_visitBoundary_take_le _ _ ψ_W hjle) hψW_b)
      exact le_trans (le_trans hc (Nat.add_le_add hπ_suc_card hc2)) (by omega)

/-- Helper for Theorem 10 Case 2: glues a block visit `φ_B` of `G_B = blockEntrySubDAG G B (L lo)`
onto `ψ_prev` (covering BFS levels `< lo`), bounding peak boundary by `max b(ψ_prev) (|L lo| + |L hi| + b(φ_B))`. -/
theorem thm10_glue_block {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {u : V} (huniq : G.inputs = {u}) {lo hi : ℕ} (hlohi : lo < hi)
    (B : Finset V) (hB : B = Finset.univ.filter fun v => lo ≤ bfsDist G huniq v ∧ bfsDist G huniq v < hi)
    {ψ_prev : List V} (hseq : IsVisitSeq G (ruleSin G) ψ_prev)
    (hset : ψ_prev.toFinset = Finset.univ.filter (fun v => bfsDist G huniq v < lo))
    {φ_B : List { v : V // v ∈ B }}
    (hφB : IsVisit (blockEntrySubDAG G B (bfsLevel G huniq lo)) (ruleSin _) φ_B) :
    IsVisitSeq G (ruleSin G) (ψ_prev ++ φ_B.map Subtype.val) ∧
      (ψ_prev ++ φ_B.map Subtype.val).toFinset = Finset.univ.filter (fun v => bfsDist G huniq v < hi) ∧
      seqBoundaryComplexity G (ruleSin G) (ψ_prev ++ φ_B.map Subtype.val) ≤
        max (seqBoundaryComplexity G (ruleSin G) ψ_prev)
          ((bfsLevel G huniq lo).card + (bfsLevel G huniq hi).card +
            seqBoundaryComplexity (blockEntrySubDAG G B (bfsLevel G huniq lo)) (ruleSin _) φ_B) := by
  let Llo := bfsLevel G huniq lo
  let Lhi := bfsLevel G huniq hi
  let G_B := blockEntrySubDAG G B Llo
  let φBV := φ_B.map Subtype.val
  have hmemB : ∀ v, v ∈ B ↔ lo ≤ bfsDist G huniq v ∧ bfsDist G huniq v < hi := fun v => by rw [hB]; simp
  have hGB_inputs : ∀ x : { v : V // v ∈ B }, G_B.pre x = ∅ → x.1 ∈ Llo := by
    intro x hpre0
    by_contra hnot
    have hxB := (hmemB x.1).mp x.2
    have hne : bfsDist G huniq x.1 ≠ lo := fun h => hnot ((mem_bfsLevel G huniq lo x.1).mpr h)
    obtain ⟨p, hp, hpd⟩ :=
      exists_pred_bfsDist_pred G huniq (v := x.1) (d := bfsDist G huniq x.1 - 1) (by omega)
    have hpB : p ∈ B := (hmemB p).mpr ⟨by omega, by omega⟩
    have hmem : ⟨p, hpB⟩ ∈ G_B.pre x := by
      rw [VisitDAG.mem_pre]; simp only [G_B, blockEntrySubDAG, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(G.mem_pre p x.1).mp hp, hnot⟩
    rw [hpre0] at hmem; exact Finset.notMem_empty _ hmem
  have hglue_seq : IsVisitSeq G (ruleSin G) (ψ_prev ++ φBV) := by
    rw [isVisitSeq_append_iff]
    refine ⟨hseq, hφB.1.1.map Subtype.val_injective, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases List.mem_map.mp (List.mem_toFinset.mp hx2) with ⟨y, _, rfl⟩
      rw [hset, Finset.mem_filter] at hx1; have := (hmemB y.1).mp y.2; omega
    · intro idx hidx
      have hidx' : idx < φ_B.length := by simpa [φBV] using hidx
      have hget : φBV.get ⟨idx, hidx⟩ = (φ_B.get ⟨idx, hidx'⟩).1 := by simp [φBV]
      rw [hget]
      let x := φ_B.get ⟨idx, hidx'⟩
      by_cases hxL : x.1 ∈ Llo
      · rw [enabledBy_ruleSin]
        by_cases hlo0 : lo = 0
        · rw [mem_bfsLevel, hlo0, bfsDist_eq_zero_iff] at hxL
          rw [hxL]; exact Or.inl ((G.mem_inputs u).mp (huniq ▸ Finset.mem_singleton_self u))
        · obtain ⟨p, hp, hpd⟩ := exists_pred_bfsDist_pred G huniq (v := x.1) (d := lo - 1)
            (by have := (mem_bfsLevel G huniq lo x.1).mp hxL; omega)
          exact Or.inr ⟨p, hp, Finset.mem_union_left _
            (by rw [hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)⟩
      · have hstep := (enabledBy_ruleSin _ _).mp (hφB.1.2 idx hidx')
        rw [enabledBy_ruleSin]
        rcases hstep with hpre0 | ⟨p, hp, hptake⟩
        · exact absurd (hGB_inputs x hpre0) hxL
        · have hpG : G.edge p.1 x.1 = true := by
            have he := (G_B.mem_pre p x).mp hp; simp only [G_B, blockEntrySubDAG, Bool.and_eq_true] at he; exact he.1
          refine Or.inr ⟨p.1, (G.mem_pre p.1 x.1).mpr hpG, Finset.mem_union_right _ ?_⟩
          dsimp only [φBV]; rw [List.mem_toFinset, ← List.map_take]
          exact List.mem_map_of_mem (List.mem_toFinset.mp hptake)
  have hglue_set : (ψ_prev ++ φBV).toFinset = Finset.univ.filter (fun v => bfsDist G huniq v < hi) := by
    rw [List.toFinset_append, hset]; ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, φBV, List.mem_toFinset, List.mem_map]
    constructor
    · rintro (hlt | ⟨y, _, rfl⟩)
      · omega
      · exact ((hmemB y.1).mp y.2).2
    · intro hlt
      by_cases hlo_x : bfsDist G huniq x < lo
      · exact Or.inl hlo_x
      · have hxB : x ∈ B := (hmemB x).mpr ⟨by omega, hlt⟩
        exact Or.inr ⟨⟨x, hxB⟩, mem_of_isVisit hφB ⟨x, hxB⟩, rfl⟩
  refine ⟨hglue_seq, hglue_set, ?_⟩
  rw [seqBoundaryComplexity_le_iff]
  intro t ht
  by_cases ht1 : t ≤ ψ_prev.length
  · rw [List.take_append_of_le_length ht1]
    exact le_trans (card_visitBoundary_take_le G (ruleSin G) ψ_prev ht1) (Nat.le_max_left _ _)
  · push Not at ht1
    let j := t - ψ_prev.length
    have hjle : j ≤ φ_B.length := by simp only [List.length_append, List.length_map] at ht; omega
    rw [List.take_append, List.take_of_length_le (Nat.le_of_lt ht1)]
    have hsub : visitBoundary G (ruleSin G) (ψ_prev ++ φBV.take j).toFinset ⊆
        Llo ∪ Lhi ∪ (visitBoundary G_B (ruleSin G_B) (φ_B.take j).toFinset).image Subtype.val := by
      intro w hw
      rw [mem_visitBoundary, List.toFinset_append, nonemptyEnabledBy_ruleSin] at hw
      rcases hw with ⟨hw_not, ⟨p, hp, hpmem⟩⟩
      have hpw : G.edge p w = true := (G.mem_pre p w).mp hp
      have hp_lt_hi : bfsDist G huniq p < hi := by
        rcases Finset.mem_union.mp hpmem with h1 | h2
        · rw [hset, Finset.mem_filter] at h1; omega
        · dsimp only [φBV] at h2; rw [← List.map_take] at h2
          rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨y, _, rfl⟩
          exact ((hmemB y.1).mp y.2).2
      have hw_ge_lo : lo ≤ bfsDist G huniq w := by
        by_contra hlt; push Not at hlt
        exact hw_not (Finset.mem_union_left _ (by rw [hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      have hw_le_hi : bfsDist G huniq w ≤ hi := by have := bfsDist_le_succ_of_edge G huniq hpw; omega
      by_cases hw_lo : bfsDist G huniq w = lo
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_bfsLevel G huniq lo w).mpr hw_lo))
      · by_cases hw_hi : bfsDist G huniq w = hi
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_bfsLevel G huniq hi w).mpr hw_hi))
        · have hwB : w ∈ B := (hmemB w).mpr ⟨hw_ge_lo, by omega⟩
          have hp2 : p ∈ (φBV.take j).toFinset := by
            rcases Finset.mem_union.mp hpmem with h1 | h2
            · rw [hset, Finset.mem_filter] at h1; have := bfsDist_le_succ_of_edge G huniq hpw; omega
            · exact h2
          dsimp only [φBV] at hp2; rw [← List.map_take] at hp2
          rcases List.mem_map.mp (List.mem_toFinset.mp hp2) with ⟨y, hy_take, rfl⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w, hwB⟩, ?_, rfl⟩)
          rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin]
          refine ⟨fun hm => hw_not (Finset.mem_union_right _ (by
            dsimp only [φBV]; rw [List.mem_toFinset, ← List.map_take]
            exact List.mem_map_of_mem (List.mem_toFinset.mp hm))),
            ⟨y, by rw [VisitDAG.mem_pre]; simp only [G_B, blockEntrySubDAG, Bool.and_eq_true, decide_eq_true_eq]
                   exact ⟨hpw, fun h => hw_lo ((mem_bfsLevel G huniq lo w).mp h)⟩,
              List.mem_toFinset.mpr hy_take⟩⟩
    refine le_trans ?_ (Nat.le_max_right _ _)
    calc (visitBoundary G (ruleSin G) (ψ_prev ++ φBV.take j).toFinset).card
        ≤ (Llo ∪ Lhi ∪ (visitBoundary G_B (ruleSin G_B) (φ_B.take j).toFinset).image Subtype.val).card :=
          Finset.card_le_card hsub
      _ ≤ Llo.card + Lhi.card + (visitBoundary G_B (ruleSin G_B) (φ_B.take j).toFinset).card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
      _ ≤ Llo.card + Lhi.card + seqBoundaryComplexity G_B (ruleSin G_B) φ_B :=
          Nat.add_le_add_left (card_visitBoundary_take_le _ _ φ_B hjle) _

/-- Theorem 10 (Bilardi-De Stefani 2022 / arXiv Theorem 14, repaired pure-`ℕ` version):
for EVERY DAG `G` with `n = Fintype.card V` vertices and maximum out-degree `d_out`,
there exists an `r^(sin)`-visit `ψ` with `b_{r^(sin)}(ψ)^2 ≤ 196 * (d_out * n)`. -/
theorem bd22_thm10_singleton_upper_bound_exists :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V),
      Fintype.card V ≤ n →
      ∃ ψ : List V, IsVisit G (ruleSin G) ψ ∧
        seqBoundaryComplexity G (ruleSin G) ψ ^ 2 ≤ 196 * (G.maxOutDeg * Fintype.card V) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro V _ _ G hcard
      by_cases hd0 : G.maxOutDeg = 0
      · obtain ⟨ψ, hψ, hEq⟩ := exists_optimal_visit G (ruleSin G)
        rw [boundaryComplexity_eq_zero_of_maxOutDeg_zero hd0] at hEq
        exact ⟨ψ, hψ, by simp [hEq]⟩
      by_cases hsmall : Fintype.card V ≤ 1
      · have hno : ∀ a b : V, G.edge a b = false := by
          intro a b; by_contra hne
          have ht : G.edge a b = true := by cases h' : G.edge a b <;> simp_all
          have hc := Finset.card_le_card (Finset.subset_univ ({a, b} : Finset V))
          rw [Finset.card_pair (G.ne_of_edge ht), Finset.card_univ] at hc; omega
        exact absurd (G.maxOutDeg_eq_zero_iff.mpr hno) hd0
      have hd_pos : 1 ≤ G.maxOutDeg := by omega
      have hV_ge2 : 2 ≤ Fintype.card V := by omega
      have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      by_cases huniq_card : G.inputs.card = 1
      · obtain ⟨u, huniq⟩ := Finset.card_eq_one.mp huniq_card
        let X := G.maxOutDeg * Fintype.card V
        let ls := Finset.univ.sup (bfsDist G huniq)
        let isBot : ℕ → Prop := fun i => 16 * (bfsLevel G huniq i).card ^ 2 ≤ 9 * X
        have hbot0 : isBot 0 := by dsimp [isBot, X]; rw [bfsLevel_zero G huniq, Finset.card_singleton]; nlinarith
        have hbot_end : isBot (ls + 1) := by
          dsimp [isBot]
          have hemp : bfsLevel G huniq (ls + 1) = ∅ := by
            ext v; simp only [mem_bfsLevel, Finset.notMem_empty, iff_false]
            have : bfsDist G huniq v ≤ ls := Finset.le_sup (f := bfsDist G huniq) (Finset.mem_univ v); omega
          simp [hemp]
        have hblocks : ∀ (rem lo : ℕ), lo ≤ ls + 1 → ls + 1 - lo ≤ rem → isBot lo →
            ∀ (ψ_prev : List V), IsVisitSeq G (ruleSin G) ψ_prev →
              ψ_prev.toFinset = Finset.univ.filter (fun v => bfsDist G huniq v < lo) →
              seqBoundaryComplexity G (ruleSin G) ψ_prev ^ 2 ≤ 196 * X →
              ∃ ψ : List V, IsVisit G (ruleSin G) ψ ∧ seqBoundaryComplexity G (ruleSin G) ψ ^ 2 ≤ 196 * X := by
          intro rem
          induction rem with
          | zero =>
              intro lo hlo hrem _ ψ_prev hseq hset hb
              have huniv : ψ_prev.toFinset = Finset.univ := by
                rw [hset]; ext v
                have : bfsDist G huniq v ≤ ls := Finset.le_sup (f := bfsDist G huniq) (Finset.mem_univ v)
                simp; omega
              exact ⟨ψ_prev, ⟨hseq, by rw [← List.toFinset_card_of_nodup hseq.1, huniv, Finset.card_univ]⟩, hb⟩
          | succ rem ihb =>
              intro lo hlo hrem hbot_lo ψ_prev hseq hset hb
              by_cases hdone : lo = ls + 1
              · have huniv : ψ_prev.toFinset = Finset.univ := by
                  rw [hset]; ext v
                  have : bfsDist G huniq v ≤ ls := Finset.le_sup (f := bfsDist G huniq) (Finset.mem_univ v)
                  simp [hdone]; omega
                exact ⟨ψ_prev, ⟨hseq, by rw [← List.toFinset_card_of_nodup hseq.1, huniv, Finset.card_univ]⟩, hb⟩
              · have hex_hi : ∃ d : ℕ, lo + 1 + d ≤ ls + 1 ∧ isBot (lo + 1 + d) :=
                  ⟨ls - lo, by omega, by convert hbot_end using 1; omega⟩
                classical
                let d_hi := Nat.find hex_hi
                have hd_spec := Nat.find_spec hex_hi
                let hi := lo + 1 + d_hi
                have hm_bound := thm10_block_height_bound G huniq lo d_hi (by omega) fun t ht => by
                  have hmin := Nat.find_min hex_hi ht; push Not at hmin; exact lt_of_not_ge (hmin (by omega))
                let B := Finset.univ.filter fun v => lo ≤ bfsDist G huniq v ∧ bfsDist G huniq v < hi
                let G_B := blockEntrySubDAG G B (bfsLevel G huniq lo)
                have hGB_deg : G_B.maxOutDeg ≤ G.maxOutDeg := blockEntrySubDAG_maxOutDeg_le G B _
                let Bsub := Nat.sqrt (98 * X)
                have hBsub_sq : 2 * Bsub ^ 2 ≤ 196 * X := by have := Nat.sqrt_le (98 * X); nlinarith
                have hhalf_ih : ∀ K : Finset { v : V // v ∈ B }, 2 * K.card ≤ Fintype.card V →
                    ∃ φ : List { x : { v : V // v ∈ B } // x ∈ K },
                      IsVisit (G_B.induce K) (ruleSin _) φ ∧
                        seqBoundaryComplexity (G_B.induce K) (ruleSin _) φ ≤ Bsub := by
                  intro K hKhalf
                  have hKlt : Fintype.card { x : { v : V // v ∈ B } // x ∈ K } < n := by rw [Fintype.card_coe]; omega
                  obtain ⟨φ, hφ_vis, hφ_b⟩ := ih _ hKlt (G_B.induce K) le_rfl
                  rw [Fintype.card_coe] at hφ_b
                  refine ⟨φ, hφ_vis, Nat.le_sqrt.mpr ?_⟩
                  have hdegK : (G_B.induce K).maxOutDeg ≤ G.maxOutDeg := le_trans (G_B.induce_maxOutDeg_le K) hGB_deg
                  have h1 : 2 * seqBoundaryComplexity (G_B.induce K) (ruleSin _) φ ^ 2 ≤ 196 * X := by
                    calc 2 * seqBoundaryComplexity (G_B.induce K) (ruleSin _) φ ^ 2
                        ≤ 2 * (196 * ((G_B.induce K).maxOutDeg * K.card)) := Nat.mul_le_mul_left 2 hφ_b
                      _ ≤ 2 * (196 * (G.maxOutDeg * K.card)) :=
                          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 196 (Nat.mul_le_mul_right _ hdegK))
                      _ = 196 * (G.maxOutDeg * (2 * K.card)) := by ring
                      _ ≤ 196 * X := Nat.mul_le_mul_left 196 (Nat.mul_le_mul_left _ hKhalf)
                  nlinarith
                have hGB_visit : ∃ φ_B : List { v : V // v ∈ B }, IsVisit G_B (ruleSin G_B) φ_B ∧
                    ((bfsLevel G huniq lo).card + (bfsLevel G huniq hi).card +
                      seqBoundaryComplexity G_B (ruleSin G_B) φ_B) ^ 2 ≤ 196 * X := by
                  by_cases hBhalf : 2 * B.card ≤ Fintype.card V
                  · have hBlt : Fintype.card { v : V // v ∈ B } < n := by rw [Fintype.card_coe]; omega
                    obtain ⟨φ_B, hφ_vis, hφ_b⟩ := ih _ hBlt G_B le_rfl
                    rw [Fintype.card_coe] at hφ_b
                    have hb2 : 2 * seqBoundaryComplexity G_B (ruleSin G_B) φ_B ^ 2 ≤ 196 * X := by
                      calc 2 * seqBoundaryComplexity G_B (ruleSin G_B) φ_B ^ 2
                          ≤ 2 * (196 * (G_B.maxOutDeg * B.card)) := Nat.mul_le_mul_left 2 hφ_b
                        _ ≤ 2 * (196 * (G.maxOutDeg * B.card)) :=
                            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 196 (Nat.mul_le_mul_right _ hGB_deg))
                        _ = 196 * (G.maxOutDeg * (2 * B.card)) := by ring
                        _ ≤ 196 * X := Nat.mul_le_mul_left 196 (Nat.mul_le_mul_left _ hBhalf)
                    refine ⟨φ_B, hφ_vis, ?_⟩
                    simpa using bd22_case22b_nat_sq_bound (a₃ := 0) (a₄ := 0) hbot_lo hd_spec.2 (by simp) (by simp) hb2
                  · by_cases h22a : ∀ w ∈ G_B.inputs, 2 * (G_B.des w).card ≤ Fintype.card V
                    · obtain ⟨ext, hext_seq, hext_set, hext_b⟩ :=
                        singleton_inclusive_des_cover G_B (B := Bsub) [] (isVisitSeq_nil G_B _) G_B.inputs.toList
                          (fun s hs =>
                            (enabledBy_ruleSin _ _).mpr (Or.inl ((G_B.mem_inputs s).mp (Finset.mem_toList.mp hs))))
                          (fun _ _ => by simp)
                          (fun s hs K hKsub => hhalf_ih K
                            (le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hKsub))
                              (h22a s (Finset.mem_toList.mp hs))))
                      have hext_seq' : IsVisitSeq G_B (ruleSin G_B) ext := by simpa using hext_seq
                      have hext_univ : ext.toFinset = Finset.univ := by
                        rw [hext_set]; ext x
                        simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList,
                          VisitDAG.mem_des, Finset.mem_univ, iff_true]
                        exact G_B.exists_input_reach x
                      have hext_bc : seqBoundaryComplexity G_B (ruleSin G_B) ext ≤ Bsub := by
                        rw [seqBoundaryComplexity_le_iff]; intro k hk; simpa using hext_b k hk
                      have hext_len : ext.length = Fintype.card { v : V // v ∈ B } := by
                        rw [← List.toFinset_card_of_nodup hext_seq'.1, hext_univ, Finset.card_univ]
                      refine ⟨ext, ⟨hext_seq', hext_len⟩, ?_⟩
                      have hb2 : 2 * seqBoundaryComplexity G_B (ruleSin G_B) ext ^ 2 ≤ 196 * X :=
                        le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hext_bc 2)) hBsub_sq
                      simpa using bd22_case22b_nat_sq_bound (a₃ := 0) (a₄ := 0)
                        hbot_lo hd_spec.2 (by simp) (by simp) hb2
                    · push Not at h22a
                      obtain ⟨u₁, _, hu₁_big⟩ := h22a
                      let Big := Finset.univ.filter fun v : { v : V // v ∈ B } => Fintype.card V < 2 * (G_B.des v).card
                      obtain ⟨y, hyBig, hymax⟩ := G_B.exists_max_rank_mem (S := Big)
                        ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁_big⟩⟩
                      have hsuc_half : ∀ z ∈ G_B.suc y, 2 * (G_B.des z).card ≤ Fintype.card V := by
                        intro z hz; by_contra hgt; push Not at hgt
                        have := hymax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
                        have := G_B.acyclic y z ((G_B.mem_suc y z).mp hz); omega
                      obtain ⟨φ_B, hφ_vis, hφ_b⟩ :=
                        thm10_block_case22b G huniq B rfl y (Finset.mem_filter.mp hyBig).2 hsuc_half hhalf_ih
                      refine ⟨φ_B, hφ_vis, ?_⟩
                      have hd_sq : G.maxOutDeg ^ 2 ≤ X := by
                        rw [pow_two]; exact Nat.mul_le_mul_left G.maxOutDeg G.maxOutDeg_le_card
                      have hcomb := bd22_case22b_nat_sq_bound hbot_lo hd_spec.2 hm_bound hd_sq hBsub_sq
                      have hφ_b' : seqBoundaryComplexity G_B (ruleSin G_B) φ_B ≤
                          d_hi * G.maxOutDeg + G.maxOutDeg + Bsub := hφ_b
                      have hle : (bfsLevel G huniq lo).card + (bfsLevel G huniq hi).card +
                          seqBoundaryComplexity G_B (ruleSin G_B) φ_B ≤
                          (bfsLevel G huniq lo).card + (bfsLevel G huniq hi).card +
                            d_hi * G.maxOutDeg + G.maxOutDeg + Bsub := by omega
                      exact le_trans (Nat.pow_le_pow_left hle 2) hcomb
                obtain ⟨φ_B, hφ_vis, hφ_sq⟩ := hGB_visit
                obtain ⟨hgs, hgt, hgb⟩ := thm10_glue_block G huniq (by omega : lo < hi) B rfl hseq hset hφ_vis
                have hgb_sq : seqBoundaryComplexity G (ruleSin G) (ψ_prev ++ φ_B.map Subtype.val) ^ 2 ≤ 196 * X := by
                  rcases le_total (seqBoundaryComplexity G (ruleSin G) ψ_prev)
                      ((bfsLevel G huniq lo).card + (bfsLevel G huniq hi).card +
                        seqBoundaryComplexity G_B (ruleSin G_B) φ_B) with hle | hle
                  · rw [max_eq_right hle] at hgb; exact le_trans (Nat.pow_le_pow_left hgb 2) hφ_sq
                  · rw [max_eq_left hle] at hgb; exact le_trans (Nat.pow_le_pow_left hgb 2) hb
                exact ihb hi hd_spec.1 (by omega) hd_spec.2 (ψ_prev ++ φ_B.map Subtype.val) hgs hgt hgb_sq
        exact hblocks (ls + 1) 0 (Nat.zero_le _) le_rfl hbot0 [] (isVisitSeq_nil G _) (by ext v; simp) (by simp)
      · obtain ⟨u, hu⟩ := G.inputs_nonempty
        obtain ⟨u', hu', hne_uu'⟩ := Finset.exists_mem_ne (show 1 < G.inputs.card by
          have := Finset.card_pos.mpr ⟨u, hu⟩; omega) u
        let D := G.des u
        let R := Finset.univ \ D
        have hu'_notD : u' ∉ D := by
          intro hmem
          cases (G.mem_des u u').mp hmem with
          | refl => exact hne_uu' rfl
          | tail _ hpu' =>
              exact Finset.notMem_empty _ ((G.mem_inputs u').mp hu' ▸ (G.mem_pre _ u').mpr hpu')
        have hD_lt : Fintype.card { x : V // x ∈ D } < n := by
          rw [Fintype.card_coe]
          have hc := Finset.card_le_card (show D ⊆ Finset.univ.erase u' from fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hu'_notD (h ▸ hx), Finset.mem_univ x⟩)
          rw [Finset.card_erase_of_mem (Finset.mem_univ u'), Finset.card_univ] at hc; omega
        have hR_lt : Fintype.card { x : V // x ∈ R } < n := by
          rw [Fintype.card_coe]
          have hc := Finset.card_le_card (show R ⊆ Finset.univ.erase u from fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ G.self_mem_des u), Finset.mem_univ x⟩)
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hc; omega
        obtain ⟨ψ₁, hψ₁_vis, hψ₁_b⟩ := ih _ hD_lt (G.induce D) le_rfl
        obtain ⟨ψ₂, hψ₂_vis, hψ₂_b⟩ := ih _ hR_lt (G.induce R) le_rfl
        obtain ⟨hfull_vis, hfull_bc⟩ := thm10_case1_glue G hu hψ₁_vis hψ₂_vis
        refine ⟨ψ₁.map Subtype.val ++ ψ₂.map Subtype.val, hfull_vis, ?_⟩
        have hb1 : seqBoundaryComplexity (G.induce D) (ruleSin _) ψ₁ ^ 2 ≤ 196 * (G.maxOutDeg * Fintype.card V) :=
          le_trans hψ₁_b (Nat.mul_le_mul_left 196 (Nat.mul_le_mul (G.induce_maxOutDeg_le D)
            (by rw [Fintype.card_coe]; exact Finset.card_le_univ D)))
        have hb2 : seqBoundaryComplexity (G.induce R) (ruleSin _) ψ₂ ^ 2 ≤ 196 * (G.maxOutDeg * Fintype.card V) :=
          le_trans hψ₂_b (Nat.mul_le_mul_left 196 (Nat.mul_le_mul (G.induce_maxOutDeg_le R)
            (by rw [Fintype.card_coe]; exact Finset.card_le_univ R)))
        rcases le_total (seqBoundaryComplexity (G.induce D) (ruleSin _) ψ₁)
            (seqBoundaryComplexity (G.induce R) (ruleSin _) ψ₂) with hle | hle
        · rw [max_eq_right hle] at hfull_bc; exact le_trans (Nat.pow_le_pow_left hfull_bc 2) hb2
        · rw [max_eq_left hle] at hfull_bc; exact le_trans (Nat.pow_le_pow_left hfull_bc 2) hb1

/-- Theorem 10 (Bilardi-De Stefani 2022 / arXiv Theorem 14):
universal singleton boundary complexity bound `b_{r^(sin)}(G)^2 ≤ 196 * d_out * n`. -/
theorem bd22_thm10_singleton_upper_bound {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) :
    boundaryComplexity G (ruleSin G) ^ 2 ≤ 196 * G.maxOutDeg * Fintype.card V := by
  obtain ⟨ψ, hψ, hb⟩ := bd22_thm10_singleton_upper_bound_exists (Fintype.card V) G le_rfl
  rw [mul_assoc]
  exact le_trans (Nat.pow_le_pow_left (boundaryComplexity_le_seq hψ) 2) hb

/-! ## Section 2: Topological-Rule Disjointness & Universal Bounds (Lemma 11 & Theorem 12) -/

/-- Any `r^(top)`-sequence `ψ` is downward-closed under ancestors. -/
theorem top_visitSeq_anc_subset {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {ψ : List V} (hψ : IsVisitSeq G (ruleTop G) ψ) {x y : V}
    (hx : x ∈ ψ.toFinset) (hreach : G.Reach y x) : y ∈ ψ.toFinset := by
  induction hreach with
  | refl => exact hx
  | @tail b c _ hbc ih =>
      apply ih
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      have hstep := (enabledBy_ruleTop _ _).mp (hψ.2 i hi)
      have hc : ψ.get ⟨i, hi⟩ = c := hget
      rw [hc] at hstep
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp (hstep ((G.mem_pre b c).mpr hbc))))

/-- Helper: in an `r^(top)`-sequence `ψ`, no boundary vertex `v ∈ B_{r^(top)}(ψ)` can be a proper
descendant of any unvisited vertex `u ∉ ψ`. -/
theorem not_properReach_of_mem_top_boundary {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {ψ : List V} (hψ : IsVisitSeq G (ruleTop G) ψ)
    {u v : V} (hu : u ∉ ψ.toFinset) (hv : v ∈ visitBoundary G (ruleTop G) ψ.toFinset) :
    ¬ G.ProperReach u v := by
  intro huv
  have hpre := (nonemptyEnabledBy_ruleTop _ _).mp ((mem_visitBoundary G (ruleTop G) ψ.toFinset v).mp hv).2
  cases huv with
  | single hedge => exact hu (hpre.2 ((G.mem_pre u v).mpr hedge))
  | tail hum hmv => exact hu (top_visitSeq_anc_subset hψ (hpre.2 ((G.mem_pre _ v).mpr hmv)) hum.to_reflTransGen)

/-- Lemma 11 / arXiv Lemma 15: for any `r^(top)`-sequence `ψ` and distinct vertices
`u, v ∈ B_{r^(top)}(ψ)`, their `r^(top)`-enabled reaches `reach(u | ψu)` and `reach(v | ψv)`
are disjoint. -/
theorem bd22_lem11_top_enabledReach_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {ψ : List V} (hψ : IsVisitSeq G (ruleTop G) ψ)
    {u v : V} (hu : u ∈ visitBoundary G (ruleTop G) ψ.toFinset)
    (hv : v ∈ visitBoundary G (ruleTop G) ψ.toFinset) (hne : u ≠ v) :
    Disjoint (enabledReach G (ruleTop G) (ψ ++ [u]) u)
      (enabledReach G (ruleTop G) (ψ ++ [v]) v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rcases (mem_enabledReach G (ruleTop G) (ψ ++ [u]) u w).mp hwu with ⟨ψ', hψ'_sub, hw_in, hseq⟩
  have hv_reach_w : G.Reach v w :=
    G.reach_of_properReach ((G.mem_properDes v w).mp
      (enabledReach_subset_properDes G (ruleTop G) (ψ ++ [v]) v hwv))
  have hv_in : v ∈ ((ψ ++ [u]) ++ ψ').toFinset :=
    top_visitSeq_anc_subset hseq (List.mem_toFinset.mpr (List.mem_append_right _ hw_in)) hv_reach_w
  rw [List.toFinset_append, List.toFinset_append] at hv_in
  rcases Finset.mem_union.mp hv_in with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · exact ((mem_visitBoundary G (ruleTop G) ψ.toFinset v).mp hv).1 h1
    · simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at h2
      exact hne h2.symm
  · exact not_properReach_of_mem_top_boundary hψ
      ((mem_visitBoundary G (ruleTop G) ψ.toFinset u).mp hu).1 hv ((G.mem_properDes u v).mp (hψ'_sub h3))

/-- Theorem 12(a) / arXiv Theorem 16(a): if `d_out = 0`, then `b_{r^(top)}(G) = 0`. -/
theorem bd22_thm12a_top_deg0 {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (h0 : G.maxOutDeg = 0) : boundaryComplexity G (ruleTop G) = 0 :=
  boundaryComplexity_eq_zero_of_maxOutDeg_zero h0 (ruleTop G)

/-- Theorem 12(b) / arXiv Theorem 16(b) (repaired chain-peeling for ALL `d_out ≤ 1` DAGs,
including merging in-trees with `d_in ≥ 2`): if `G.maxOutDeg ≤ 1`, then
`b_{r^(top)}(G) ≤ 1`. -/
theorem bd22_thm12b_top_deg1 {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (h1 : G.maxOutDeg ≤ 1) : boundaryComplexity G (ruleTop G) ≤ 1 := by
  have hloop : ∀ (rem : ℕ) (ψ₀ : List V),
      IsVisitSeq G (ruleTop G) ψ₀ → (visitBoundary G (ruleTop G) ψ₀.toFinset).card ≤ 1 →
      seqBoundaryComplexity G (ruleTop G) ψ₀ ≤ 1 → Fintype.card V - ψ₀.length ≤ rem →
      ∃ ψ : List V, IsVisit G (ruleTop G) ψ ∧ seqBoundaryComplexity G (ruleTop G) ψ ≤ 1 := by
    intro rem
    induction rem with
    | zero =>
        intro ψ₀ hψ₀ _ hb hrem
        have hle : ψ₀.length ≤ Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hψ₀.1]; exact Finset.card_le_univ _
        exact ⟨ψ₀, ⟨hψ₀, by omega⟩, hb⟩
    | succ rem ih =>
        intro ψ₀ hψ₀ hBcard hb hrem
        by_cases hdone : ψ₀.length = Fintype.card V
        · exact ⟨ψ₀, ⟨hψ₀, hdone⟩, hb⟩
        · have hle : ψ₀.length ≤ Fintype.card V := by
            rw [← List.toFinset_card_of_nodup hψ₀.1]; exact Finset.card_le_univ _
          have hex_next : ∃ v : V, v ∉ ψ₀ ∧ EnabledBy (ruleTop G) ψ₀.toFinset v ∧
              (visitBoundary G (ruleTop G) (ψ₀ ++ [v]).toFinset).card ≤ 1 := by
            by_cases hBne : (visitBoundary G (ruleTop G) ψ₀.toFinset).Nonempty
            · obtain ⟨w, hBeq⟩ := Finset.card_eq_one.mp (le_antisymm hBcard (Finset.card_pos.mpr hBne))
              have hwB := (mem_visitBoundary G (ruleTop G) ψ₀.toFinset w).mp (hBeq ▸ Finset.mem_singleton_self w)
              rw [nonemptyEnabledBy_ruleTop] at hwB
              refine ⟨w, fun h => hwB.1 (List.mem_toFinset.mpr h), (enabledBy_ruleTop _ _).mpr hwB.2.2, ?_⟩
              have hsub : visitBoundary G (ruleTop G) (ψ₀ ++ [w]).toFinset ⊆ G.suc w := by
                intro z hz; rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop] at hz
                have hzw : z ≠ w := fun h => hz.1 (by simp [h])
                have hw_pre : w ∈ G.pre z := by
                  by_contra hnot
                  have hpre0 : G.pre z ⊆ ψ₀.toFinset := fun p hp => by
                    have hp1 := hz.2.2 hp
                    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hp1
                    exact hp1.resolve_right (fun h => hnot (h ▸ hp))
                  have hzB : z ∈ visitBoundary G (ruleTop G) ψ₀.toFinset :=
                    (mem_visitBoundary G (ruleTop G) ψ₀.toFinset z).mpr
                      ⟨fun h => hz.1 (by simp [h]), (nonemptyEnabledBy_ruleTop _ _).mpr ⟨hz.2.1, hpre0⟩⟩
                  rw [hBeq, Finset.mem_singleton] at hzB; exact hzw hzB
                exact (G.mem_suc w z).mpr ((G.mem_pre w z).mp hw_pre)
              exact le_trans (Finset.card_le_card hsub) (le_trans (G.card_suc_le_maxOutDeg w) h1)
            · have hB0 := Finset.not_nonempty_iff_eq_empty.mp hBne
              let U := Finset.univ \ ψ₀.toFinset
              have hU_ne : U.Nonempty := by
                rw [← Finset.card_pos]
                have hc : U.card = Fintype.card V - ψ₀.length := by
                  simp only [U, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                    List.toFinset_card_of_nodup hψ₀.1]
                omega
              obtain ⟨v, hvU, hmin⟩ := G.exists_min_rank_mem hU_ne
              have hv_en : EnabledBy (ruleTop G) ψ₀.toFinset v := by
                rw [enabledBy_ruleTop]; intro p hp; by_contra hpnot
                have := G.acyclic p v ((G.mem_pre p v).mp hp)
                have := hmin p (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpnot⟩); omega
              refine ⟨v, fun h => (Finset.mem_sdiff.mp hvU).2 (List.mem_toFinset.mpr h), hv_en, ?_⟩
              have hsub : visitBoundary G (ruleTop G) (ψ₀ ++ [v]).toFinset ⊆ G.suc v := by
                intro z hz; rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop] at hz
                have hv_pre : v ∈ G.pre z := by
                  by_contra hnot
                  have hpre0 : G.pre z ⊆ ψ₀.toFinset := fun p hp => by
                    have hp1 := hz.2.2 hp
                    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hp1
                    exact hp1.resolve_right (fun h => hnot (h ▸ hp))
                  have hzB : z ∈ visitBoundary G (ruleTop G) ψ₀.toFinset :=
                    (mem_visitBoundary G (ruleTop G) ψ₀.toFinset z).mpr
                      ⟨fun h => hz.1 (by simp [h]), (nonemptyEnabledBy_ruleTop _ _).mpr ⟨hz.2.1, hpre0⟩⟩
                  rw [hB0] at hzB; exact Finset.notMem_empty z hzB
                exact (G.mem_suc v z).mpr ((G.mem_pre v z).mp hv_pre)
              exact le_trans (Finset.card_le_card hsub) (le_trans (G.card_suc_le_maxOutDeg v) h1)
          obtain ⟨v, hv_not, hv_en, hB1⟩ := hex_next
          have hb1 : seqBoundaryComplexity G (ruleTop G) (ψ₀ ++ [v]) ≤ 1 := by
            rw [seqBoundaryComplexity_le_iff]; intro i hi
            by_cases hil : i ≤ ψ₀.length
            · rw [List.take_append_of_le_length hil]; exact le_trans (card_visitBoundary_take_le _ _ ψ₀ hil) hb
            · have hiEq : i = (ψ₀ ++ [v]).length := by simp at hi ⊢; omega
              rw [hiEq, List.take_length]; exact hB1
          exact ih (ψ₀ ++ [v]) (isVisitSeq_append_singleton hψ₀ hv_not hv_en) hB1 hb1 (by simp; omega)
  obtain ⟨ψ, hψ, hb⟩ := hloop (Fintype.card V) [] (isVisitSeq_nil G _) (by simp) (by simp) (by simp)
  exact boundaryComplexity_le hψ hb

/-- If `G` has `G.maxOutDeg = 1`, then `b_{r^(top)}(G) = 1` exactly. -/
theorem bd22_thm12b_top_deg1_exact {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (h1 : G.maxOutDeg = 1) : boundaryComplexity G (ruleTop G) = 1 := by
  apply le_antisymm (bd22_thm12b_top_deg1 (le_of_eq h1))
  apply le_boundaryComplexity
  intro ψ hψ
  have hex : ∃ u w, G.edge u w = true := by
    by_contra hno; push Not at hno
    have := G.maxOutDeg_eq_zero_iff.mpr fun u w => by cases h : G.edge u w <;> simp_all
    omega
  obtain ⟨u0, w0, huw⟩ := hex
  have hex_i : ∃ i, ∃ hi : i < ψ.length, (G.pre (ψ.get ⟨i, hi⟩)).Nonempty := by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (mem_of_isVisit hψ w0)
    exact ⟨i, hi, ⟨u0, by change u0 ∈ G.pre (ψ[i]'hi); rw [hget]; exact (G.mem_pre u0 w0).mpr huw⟩⟩
  classical
  let i := Nat.find hex_i
  obtain ⟨hi, hpre_ne⟩ := Nat.find_spec hex_i
  have hw_not : ψ.get ⟨i, hi⟩ ∉ (ψ.take i).toFinset := by
    have hsp : ψ = ψ.take i ++ (ψ.get ⟨i, hi⟩ :: ψ.drop (i + 1)) := by
      have h' := (List.take_append_drop i ψ).symm; rw [List.drop_eq_getElem_cons hi] at h'; exact h'
    have hnd := hψ.1.1; rw [hsp, List.nodup_append] at hnd
    exact fun hm => hnd.2.2 _ (List.mem_toFinset.mp hm) _ (List.mem_cons_self ..) rfl
  have hmemB : ψ.get ⟨i, hi⟩ ∈ visitBoundary G (ruleTop G) (ψ.take i).toFinset :=
    (mem_visitBoundary G (ruleTop G) (ψ.take i).toFinset _).mpr
      ⟨hw_not, (nonemptyEnabledBy_ruleTop _ _).mpr ⟨hpre_ne, (enabledBy_ruleTop _ _).mp (hψ.1.2 i hi)⟩⟩
  exact le_trans (Finset.card_pos.mpr ⟨_, hmemB⟩) (card_visitBoundary_take_le _ _ ψ (Nat.le_of_lt hi))

/-- Elementary pure-`ℕ` inequality `(D + 1)^k ≤ (k + 1) * D^k` for `k ≤ D`. -/
theorem bd22_pow_succ_le_mul (D : ℕ) : ∀ k ≤ D, (D + 1) ^ k ≤ (k + 1) * D ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hk
      calc (D + 1) ^ (k + 1)
          = (D + 1) * (D + 1) ^ k := by ring
        _ ≤ (D + 1) * ((k + 1) * D ^ k) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = ((D + 1) * (k + 1)) * D ^ k := by ring
        _ ≤ ((k + 2) * D) * D ^ k := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (k + 2) * D ^ (k + 1) := by ring

/-- Pure-`ℕ` replacement for the calculus step in BD22 Theorem 12(c):
for all `2 ≤ q ≤ D`, `D ^ (q - 1) ≤ q ^ (D - 1)`. -/
theorem bd22_pow_ineq {q D : ℕ} (hq : 2 ≤ q) (hqD : q ≤ D) :
    D ^ (q - 1) ≤ q ^ (D - 1) := by
  induction hqD with
  | refl => exact le_rfl
  | @step m hqm ih =>
      have hqm' : q ≤ m := hqm
      have hstep := bd22_pow_succ_le_mul m (q - 1) (by omega)
      have hqEq : q - 1 + 1 = q := by omega
      rw [hqEq] at hstep
      have hm1 : m - 1 + 1 = m := by omega
      calc (m + 1) ^ (q - 1)
          ≤ q * m ^ (q - 1) := hstep
        _ ≤ q * q ^ (m - 1) := Nat.mul_le_mul_left q ih
        _ = q ^ (m - 1 + 1) := by rw [pow_succ, mul_comm]
        _ = q ^ m := by rw [hm1]

/-- Helper for Theorem 12(c): single boundary-drain step appending an `r^(top)`-visit `φ` of
`G.induce ({v} ∪ reach(v | P ++ [v]))` onto `P`, removing `v` from `B_{r^(top)}(P)` and bounding
boundary along `P ++ φ` by `max b(P) (|B(P) \ {v}| + b(φ))`. -/
theorem thm12c_drain_step {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {P : List V} (hP : IsVisitSeq G (ruleTop G) P)
    {v : V} (hvS : v ∈ visitBoundary G (ruleTop G) P.toFinset)
    {φ : List { x : V // x ∈ insert v (enabledReach G (ruleTop G) (P ++ [v]) v) }}
    (hφ : IsVisit (G.induce (insert v (enabledReach G (ruleTop G) (P ++ [v]) v))) (ruleTop _) φ) :
    IsVisitSeq G (ruleTop G) (P ++ φ.map Subtype.val) ∧
      visitBoundary G (ruleTop G) (P ++ φ.map Subtype.val).toFinset =
        (visitBoundary G (ruleTop G) P.toFinset).erase v ∧
      seqBoundaryComplexity G (ruleTop G) (P ++ φ.map Subtype.val) ≤
        max (seqBoundaryComplexity G (ruleTop G) P)
          (((visitBoundary G (ruleTop G) P.toFinset).erase v).card +
            seqBoundaryComplexity (G.induce _) (ruleTop _) φ) := by
  let S := visitBoundary G (ruleTop G) P.toFinset
  let Rv := enabledReach G (ruleTop G) (P ++ [v]) v
  let K := insert v Rv
  let vK : { x : V // x ∈ K } := ⟨v, Finset.mem_insert_self v _⟩
  have hK_notP : ∀ x ∈ K, x ∉ P.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxv | hxr
    · rw [hxv]; exact ((mem_visitBoundary G (ruleTop G) P.toFinset v).mp hvS).1
    · exact fun hxP => Finset.disjoint_left.mp (enabledReach_disjoint G (ruleTop G) (P ++ [v]) v)
        (by simp [hxP]) hxr
  have hPv_seq : IsVisitSeq G (ruleTop G) (P ++ [v]) :=
    isVisitSeq_append_singleton hP
      (fun h => ((mem_visitBoundary G (ruleTop G) P.toFinset v).mp hvS).1 (List.mem_toFinset.mpr h))
      ((enabledBy_ruleTop _ _).mpr ((nonemptyEnabledBy_ruleTop _ _).mp
        ((mem_visitBoundary G (ruleTop G) P.toFinset v).mp hvS).2).2)
  have hφ_ne : φ ≠ [] := by
    intro hnil
    have hlen := hφ.2; rw [hnil, List.length_nil, Fintype.card_coe] at hlen
    have hpos : 0 < (insert v (enabledReach G (ruleTop G) (P ++ [v]) v)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v _⟩
    omega
  cases hφ_eq : φ with
  | nil => exact absurd hφ_eq hφ_ne
  | cons head tail =>
      have hhead : head = vK := by
        by_contra hne
        have hstep0 := (enabledBy_ruleTop _ _).mp (hφ.1.2 0 (by rw [hφ_eq]; simp))
        simp only [hφ_eq, List.take_zero, List.toFinset_nil, List.get_eq_getElem, List.getElem_cons_zero] at hstep0
        have hpre0 : (G.induce K).pre head = ∅ := Finset.subset_empty.mp hstep0
        have hhead_r : head.1 ∈ Rv := (Finset.mem_insert.mp head.2).resolve_left (fun h => hne (Subtype.ext h))
        rcases (mem_enabledReach G (ruleTop G) (P ++ [v]) v head.1).mp hhead_r with ⟨ψ', hψ'_sub, hmem, hseq'⟩
        have hpr : G.ProperReach v head.1 := (G.mem_properDes v head.1).mp (hψ'_sub (List.mem_toFinset.mpr hmem))
        cases hpr with
        | single hedge => exact Finset.notMem_empty vK (hpre0 ▸ ((G.induce K).mem_pre vK head).mpr hedge)
        | tail hvm hmh =>
            have hm_in := top_visitSeq_anc_subset hseq'
              (List.mem_toFinset.mpr (List.mem_append_right _ hmem)) (G.reach_of_edge hmh)
            rw [List.toFinset_append] at hm_in
            rcases Finset.mem_union.mp hm_in with hm1 | hm2
            · simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hm1
              rcases hm1 with hmP | rfl
              · exact ((mem_visitBoundary G (ruleTop G) P.toFinset v).mp hvS).1
                  (top_visitSeq_anc_subset hP hmP hvm.to_reflTransGen)
              · exact Nat.lt_irrefl _ (G.properReach_rank_lt hvm)
            · have hmK : _ ∈ K := Finset.mem_insert_of_mem ((mem_enabledReach G (ruleTop G) (P ++ [v]) v _).mpr
                ⟨ψ', hψ'_sub, List.mem_toFinset.mp hm2, hseq'⟩)
              let mK : { x : V // x ∈ K } := ⟨_, hmK⟩
              exact Finset.notMem_empty mK (hpre0 ▸ ((G.induce K).mem_pre mK head).mpr hmh)
      subst hhead
      have htail_in_Rv : ∀ x ∈ tail, x.1 ∈ Rv := fun x hx =>
        (Finset.mem_insert.mp x.2).resolve_left fun hEq => by
          have hnd := hφ.1.1; rw [hφ_eq, List.nodup_cons] at hnd
          have hxEq : x = vK := Subtype.ext hEq
          exact hnd.1 (hxEq ▸ hx)
      let tailR : List { z : V // z ∈ Rv } := tail.pmap (fun x hx => ⟨x.1, hx⟩) htail_in_Rv
      have htailR_map : tailR.map Subtype.val = tail.map Subtype.val := by simp [tailR, List.map_pmap]
      have htailR_vis : IsVisit (G.induce Rv) (inducedRule G (ruleTop G) (P ++ [v]) v) tailR := by
        have hnd_tail : tail.Nodup := by have h := hφ.1.1; rw [hφ_eq, List.nodup_cons] at h; exact h.2
        have hnd_R : tailR.Nodup := List.Nodup.of_map Subtype.val (htailR_map ▸ hnd_tail.map Subtype.val_injective)
        refine ⟨⟨hnd_R, fun j hj => ?_⟩, ?_⟩
        · have hj' : j < tail.length := by simpa [tailR] using hj
          have hstep := (enabledBy_ruleTop _ _).mp (hφ.1.2 (j + 1) (by rw [hφ_eq]; simp; omega))
          have hget_φ : φ.get ⟨j + 1, by rw [hφ_eq]; simp; omega⟩ = tail.get ⟨j, hj'⟩ := by simp [hφ_eq]
          rw [hget_φ] at hstep
          let z := tailR.get ⟨j, hj⟩
          have hz_val : z.1 = (tail.get ⟨j, hj'⟩).1 := by simp [z, tailR]
          have hpre_diff : G.pre z.1 \ (P ++ [v]).toFinset ⊆ Rv := by
            intro p hp; rw [Finset.mem_sdiff] at hp
            rcases (mem_enabledReach G (ruleTop G) (P ++ [v]) v z.1).mp z.2 with ⟨ψ', hψ'_sub, hz_in, hseq'⟩
            have hp_in := top_visitSeq_anc_subset hseq'
              (List.mem_toFinset.mpr (List.mem_append_right _ hz_in)) (G.reach_of_edge ((G.mem_pre p z.1).mp hp.1))
            rw [List.toFinset_append] at hp_in
            exact (mem_enabledReach G (ruleTop G) (P ++ [v]) v p).mpr
              ⟨ψ', hψ'_sub, List.mem_toFinset.mp ((Finset.mem_union.mp hp_in).resolve_left hp.2), hseq'⟩
          let Q' : Finset { x : V // x ∈ Rv } := Finset.univ.filter fun u => u.1 ∈ G.pre z.1 \ (P ++ [v]).toFinset
          have hQ'img : Q'.image Subtype.val = G.pre z.1 \ (P ++ [v]).toFinset := by
            ext x; simp only [Q', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hx => ⟨⟨x, hpre_diff hx⟩, hx, rfl⟩⟩
          refine ⟨Q', (mem_inducedRule_iff G (ruleTop G) (P ++ [v]) v z Q').mpr
            ⟨G.pre z.1, Finset.mem_singleton_self _, hpre_diff, hQ'img⟩, ?_⟩
          intro p hp
          have hp_diff := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2
          have hp_tk := hstep (((G.induce K).mem_pre ⟨p.1, Finset.mem_insert_of_mem p.2⟩ (tail.get ⟨j, hj'⟩)).mpr
            (by dsimp only [VisitDAG.induce]; rw [← hz_val]; exact (G.mem_pre p.1 z.1).mp hp_diff.1))
          rw [hφ_eq, List.take_succ_cons, List.toFinset_cons] at hp_tk
          rcases Finset.mem_insert.mp hp_tk with hEq | hmem
          · have hpv : p.1 = v := congrArg Subtype.val hEq
            exact absurd (by simp [hpv]) hp_diff.2
          · have hp_map : p.1 ∈ (tail.take j).map Subtype.val := List.mem_map_of_mem (List.mem_toFinset.mp hmem)
            rw [List.map_take, ← htailR_map, ← List.map_take] at hp_map
            rcases List.mem_map.mp hp_map with ⟨p', hp', hEq⟩
            exact Subtype.ext hEq ▸ List.mem_toFinset.mpr hp'
        · have hK_card : K.card = Rv.card + 1 := Finset.card_insert_of_notMem fun h =>
            G.self_notMem_properDes v (enabledReach_subset_properDes G (ruleTop G) (P ++ [v]) v h)
          have hlen_φ := hφ.2
          rw [hφ_eq, List.length_cons, Fintype.card_coe, hK_card] at hlen_φ
          rw [Fintype.card_coe]; simp only [tailR, List.length_pmap]; omega
      have hP1_eq : P ++ φ.map Subtype.val = (P ++ [v]) ++ tailR.map Subtype.val := by
        rw [hφ_eq, List.map_cons, ← htailR_map]; simp [vK, List.append_assoc]
      have hP₁_seq : IsVisitSeq G (ruleTop G) (P ++ φ.map Subtype.val) :=
        hP1_eq ▸ bd22_lem8_append_isVisitSeq G (ruleTop G) hPv_seq v htailR_vis.1
      have hB_Pv_sub : visitBoundary G (ruleTop G) (P ++ [v]).toFinset ⊆ S.erase v ∪ Rv := by
        intro w hw; rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop] at hw
        by_cases hv_pre : v ∈ G.pre w
        · exact Finset.mem_union_right _ ((mem_enabledReach G (ruleTop G) (P ++ [v]) v w).mpr
            ⟨[w], by simp [VisitDAG.mem_properDes, G.properReach_of_edge ((G.mem_pre v w).mp hv_pre)],
              List.mem_singleton_self w, isVisitSeq_append_singleton hPv_seq
                (fun h => hw.1 (List.mem_toFinset.mpr h)) ((enabledBy_ruleTop _ _).mpr hw.2.2)⟩)
        · have hpreP : G.pre w ⊆ P.toFinset := fun p hp => by
            have hp1 := hw.2.2 hp
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hp1
            exact hp1.resolve_right (fun h => hv_pre (h ▸ hp))
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr
            ⟨fun h => hw.1 (by simp [h]), (mem_visitBoundary G (ruleTop G) P.toFinset w).mpr
              ⟨fun h => hw.1 (by simp [h]), (nonemptyEnabledBy_ruleTop _ _).mpr ⟨hw.2.1, hpreP⟩⟩⟩)
      have hB_P1_eq : visitBoundary G (ruleTop G) (P ++ φ.map Subtype.val).toFinset = S.erase v := by
        rw [hP1_eq]; ext w
        constructor
        · intro hw
          have hsub := bd22_lem8_boundary_subset G (ruleTop G) hPv_seq v htailR_vis.1 tailR.length
          rw [List.take_of_length_le (by simp), List.take_length, isVisit_toFinset_eq_univ htailR_vis,
            visitBoundary_univ, Finset.image_empty, Finset.union_empty] at hsub
          have hw1 := Finset.mem_sdiff.mp (hsub hw)
          exact (Finset.mem_union.mp (hB_Pv_sub hw1.1)).resolve_right fun h2 => hw1.2
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨w, h2⟩, mem_of_isVisit htailR_vis ⟨w, h2⟩, rfl⟩))
        · intro hw; rw [Finset.mem_erase] at hw
          have hwS := (mem_visitBoundary G (ruleTop G) P.toFinset w).mp hw.2
          rw [mem_visitBoundary]
          refine ⟨?_, nonemptyEnabledBy_mono (fun x hx => by simp [hx]) hwS.2⟩
          intro hwP1
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hwP1
          rcases hwP1 with (h1 | h2) | h3
          · exact hwS.1 h1
          · exact hw.1 h2
          · rcases List.mem_map.mp (List.mem_toFinset.mp h3) with ⟨z, _, rfl⟩
            exact not_properReach_of_mem_top_boundary hP
              ((mem_visitBoundary G (ruleTop G) P.toFinset v).mp hvS).1 hw.2
              ((G.mem_properDes v z.1).mp (enabledReach_subset_properDes G (ruleTop G) (P ++ [v]) v z.2))
      rw [← hφ_eq]
      refine ⟨hP₁_seq, hB_P1_eq, ?_⟩
      rw [seqBoundaryComplexity_le_iff]; intro t ht
      by_cases htP : t ≤ P.length
      · rw [List.take_append_of_le_length htP]
        exact le_trans (card_visitBoundary_take_le G (ruleTop G) P htP) (Nat.le_max_left _ _)
      · push Not at htP
        let j := t - (P.length + 1)
        have hjle : j ≤ tailR.length := by
          rw [hP1_eq] at ht; simp only [List.length_append, List.length_singleton, List.length_map] at ht; omega
        have htk : (P ++ φ.map Subtype.val).take t = (P ++ [v]) ++ (tailR.map Subtype.val).take j := by
          rw [hP1_eq, List.take_append, List.take_of_length_le (by simp; omega)]; simp [j]
        rw [htk]
        have hsub : visitBoundary G (ruleTop G) ((P ++ [v]) ++ (tailR.map Subtype.val).take j).toFinset ⊆
            S.erase v ∪ (visitBoundary (G.induce K) (ruleTop _) (φ.take (j + 1)).toFinset).image Subtype.val := by
          intro w hw
          rcases Finset.mem_union.mp (bd22_lem8_boundary_subset G (ruleTop G) hPv_seq v htailR_vis.1 j hw) with h1 | h2
          · rw [Finset.mem_sdiff] at h1
            rcases Finset.mem_union.mp (hB_Pv_sub h1.1) with hS' | hRv
            · exact Finset.mem_union_left _ hS'
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w, Finset.mem_insert_of_mem hRv⟩, ?_, rfl⟩)
              rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop]
              have hwB1 := (mem_visitBoundary G (ruleTop G) (P ++ [v]).toFinset w).mp h1.1
              have hpre1 := (nonemptyEnabledBy_ruleTop _ _).mp hwB1.2
              refine ⟨?_, ⟨vK, ?_⟩, ?_⟩
              · intro hm; rw [hφ_eq, List.take_succ_cons, List.toFinset_cons] at hm
                rcases Finset.mem_insert.mp hm with hEq | hm'
                · have hwv : w = v := congrArg Subtype.val hEq
                  exact hwB1.1 (by simp [hwv])
                · apply h1.2; rw [List.mem_toFinset, htailR_map, ← List.map_take]
                  exact List.mem_map_of_mem (List.mem_toFinset.mp hm')
              · by_contra hvnot
                have hpreP : G.pre w ⊆ P.toFinset := fun p hp => by
                  have hp1 := hpre1.2 hp
                  simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                    Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hp1
                  exact hp1.resolve_right fun h =>
                    hvnot (((G.induce K).mem_pre vK ⟨w, _⟩).mpr ((G.mem_pre v w).mp (h ▸ hp)))
                exact not_properReach_of_mem_top_boundary hP
                  ((mem_visitBoundary G (ruleTop G) P.toFinset v).mp hvS).1
                  ((mem_visitBoundary G (ruleTop G) P.toFinset w).mpr
                    ⟨fun h => hwB1.1 (by simp [h]), (nonemptyEnabledBy_ruleTop _ _).mpr ⟨hpre1.1, hpreP⟩⟩)
                  ((G.mem_properDes v w).mp (enabledReach_subset_properDes G (ruleTop G) (P ++ [v]) v hRv))
              · intro p hp
                have hp1 := hpre1.2 ((G.mem_pre p.1 w).mpr (((G.induce K).mem_pre p _).mp hp))
                simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                  Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hp1
                rcases hp1 with hpP | hpv
                · exact absurd hpP (hK_notP p.1 p.2)
                · rw [hφ_eq, List.take_succ_cons, List.toFinset_cons]
                  exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hpv))
          · rcases Finset.mem_image.mp h2 with ⟨z, hzB, rfl⟩
            rw [mem_visitBoundary] at hzB
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨z.1, Finset.mem_insert_of_mem z.2⟩, ?_, rfl⟩)
            rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop]
            rcases hzB.2 with ⟨Q', hQ', hQ'ne, hQ'sub⟩
            rcases (mem_inducedRule_iff G (ruleTop G) (P ++ [v]) v z Q').mp hQ' with ⟨Q, hQ, _, hQimg⟩
            have hQeq : Q = G.pre z.1 := Finset.mem_singleton.mp hQ
            subst hQeq
            refine ⟨?_, ?_, ?_⟩
            · intro hm; rw [hφ_eq, List.take_succ_cons, List.toFinset_cons] at hm
              rcases Finset.mem_insert.mp hm with hEq | hm'
              · have hzv : z.1 = v := congrArg Subtype.val hEq
                exact Finset.disjoint_right.mp (enabledReach_disjoint G (ruleTop G) (P ++ [v]) v) z.2
                  (by simp [hzv])
              · apply hzB.1
                have hzm : z.1 ∈ (tail.take j).map Subtype.val := List.mem_map_of_mem (List.mem_toFinset.mp hm')
                rw [List.map_take, ← htailR_map, ← List.map_take] at hzm
                rcases List.mem_map.mp hzm with ⟨z', hz', hEq⟩
                exact Subtype.ext hEq ▸ List.mem_toFinset.mpr hz'
            · obtain ⟨p, hp⟩ := hQ'ne
              have hp1 : p.1 ∈ G.pre z.1 \ (P ++ [v]).toFinset := hQimg ▸ Finset.mem_image_of_mem Subtype.val hp
              exact ⟨⟨p.1, Finset.mem_insert_of_mem p.2⟩,
                ((G.induce K).mem_pre _ _).mpr ((G.mem_pre p.1 z.1).mp (Finset.mem_sdiff.mp hp1).1)⟩
            · intro p hp
              have hpG : p.1 ∈ G.pre z.1 := (G.mem_pre p.1 z.1).mpr (((G.induce K).mem_pre p _).mp hp)
              by_cases hpPv : p.1 ∈ (P ++ [v]).toFinset
              · simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                  Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hpPv
                rcases hpPv with hpP | hpv
                · exact absurd hpP (hK_notP p.1 p.2)
                · rw [hφ_eq, List.take_succ_cons, List.toFinset_cons]
                  exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hpv))
              · have hpd : p.1 ∈ Q'.image Subtype.val := hQimg.symm ▸ Finset.mem_sdiff.mpr ⟨hpG, hpPv⟩
                rcases Finset.mem_image.mp hpd with ⟨p', hp', hEq⟩
                have hp_map : p.1 ∈ (tail.take j).map Subtype.val := by
                  rw [List.map_take, ← htailR_map, ← List.map_take]
                  exact hEq ▸ List.mem_map_of_mem (List.mem_toFinset.mp (hQ'sub hp'))
                rcases List.mem_map.mp hp_map with ⟨p'', hp'', hEq2⟩
                rw [hφ_eq, List.take_succ_cons, List.toFinset_cons]
                exact Finset.mem_insert_of_mem (Subtype.ext hEq2 ▸ List.mem_toFinset.mpr hp'')
        refine le_trans ?_ (Nat.le_max_right _ _)
        have hj1_le : j + 1 ≤ φ.length := by
          rw [hφ_eq, List.length_cons]
          have htl : tailR.length = tail.length := by simp [tailR]
          omega
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_left (le_trans Finset.card_image_le (card_visitBoundary_take_le _ _ φ hj1_le)) _))

/-- Helper for Theorem 12(c): appends an `r^(top)`-visit `ψ_W` of the remainder `W = V \ P`
when `B_{r^(top)}(P) = ∅`, bounding complexity by `max b(P) b(ψ_W)`. -/
theorem thm12c_append_rem {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {P : List V} (hP : IsVisitSeq G (ruleTop G) P)
    (hB0 : visitBoundary G (ruleTop G) P.toFinset = ∅)
    {ψ_W : List { x : V // x ∈ Finset.univ \ P.toFinset }}
    (hψW : IsVisit (G.induce (Finset.univ \ P.toFinset)) (ruleTop _) ψ_W) :
    IsVisit G (ruleTop G) (P ++ ψ_W.map Subtype.val) ∧
      seqBoundaryComplexity G (ruleTop G) (P ++ ψ_W.map Subtype.val) ≤
        max (seqBoundaryComplexity G (ruleTop G) P)
          (seqBoundaryComplexity (G.induce (Finset.univ \ P.toFinset)) (ruleTop _) ψ_W) := by
  let W := Finset.univ \ P.toFinset
  let ψWV := ψ_W.map Subtype.val
  have hfull_seq : IsVisitSeq G (ruleTop G) (P ++ ψWV) := by
    rw [isVisitSeq_append_iff]
    refine ⟨hP, hψW.1.1.map Subtype.val_injective, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hxP hx2
      rcases List.mem_map.mp (List.mem_toFinset.mp hx2) with ⟨y, _, rfl⟩
      exact (Finset.mem_sdiff.mp y.2).2 hxP
    · intro idx hidx
      have hidx' : idx < ψ_W.length := by simpa [ψWV] using hidx
      have hget : ψWV.get ⟨idx, hidx⟩ = (ψ_W.get ⟨idx, hidx'⟩).1 := by simp [ψWV]
      rw [hget, enabledBy_ruleTop]
      let z := ψ_W.get ⟨idx, hidx'⟩
      have hstep := (enabledBy_ruleTop _ _).mp (hψW.1.2 idx hidx')
      intro p hp
      by_cases hpP : p ∈ P.toFinset
      · exact Finset.mem_union_left _ hpP
      · have hp_tk := hstep (((G.induce W).mem_pre ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpP⟩⟩ z).mpr
          ((G.mem_pre p z.1).mp hp))
        refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
        dsimp only [ψWV]; rw [← List.map_take]; exact List.mem_map_of_mem (List.mem_toFinset.mp hp_tk)
  have hfull_len : (P ++ ψWV).length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hfull_seq.1]
    have huniv : (P ++ ψWV).toFinset = Finset.univ := by
      ext x; simp only [List.toFinset_append, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hxP : x ∈ P.toFinset
      · exact Or.inl hxP
      · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxP⟩
        exact Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨x, hxW⟩, mem_of_isVisit hψW ⟨x, hxW⟩, rfl⟩))
    rw [huniv, Finset.card_univ]
  refine ⟨⟨hfull_seq, hfull_len⟩, ?_⟩
  rw [seqBoundaryComplexity_le_iff]; intro t ht
  by_cases htP : t ≤ P.length
  · rw [List.take_append_of_le_length htP]
    exact le_trans (card_visitBoundary_take_le G (ruleTop G) P htP) (Nat.le_max_left _ _)
  · push Not at htP
    let j := t - P.length
    have hjle : j ≤ ψ_W.length := by simp only [List.length_append, List.length_map] at ht; omega
    rw [List.take_append, List.take_of_length_le (Nat.le_of_lt htP)]
    have hsub : visitBoundary G (ruleTop G) (P ++ ψWV.take j).toFinset ⊆
        (visitBoundary (G.induce W) (ruleTop _) (ψ_W.take j).toFinset).image Subtype.val := by
      intro w hw
      rw [mem_visitBoundary, List.toFinset_append, nonemptyEnabledBy_ruleTop] at hw
      have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => hw.1 (Finset.mem_union_left _ h)⟩
      refine Finset.mem_image.mpr ⟨⟨w, hwW⟩, ?_, rfl⟩
      rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop]
      refine ⟨fun hm => hw.1 (Finset.mem_union_right _ (by
        dsimp only [ψWV]; rw [List.mem_toFinset, ← List.map_take]
        exact List.mem_map_of_mem (List.mem_toFinset.mp hm))), ?_, ?_⟩
      · by_contra hnoW
        have hpreP : G.pre w ⊆ P.toFinset := fun p hp => by
          by_contra hpnot
          exact hnoW ⟨⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpnot⟩⟩,
            ((G.induce W).mem_pre _ _).mpr ((G.mem_pre p w).mp hp)⟩
        exact Finset.notMem_empty w (hB0 ▸ (mem_visitBoundary G (ruleTop G) P.toFinset w).mpr
          ⟨(Finset.mem_sdiff.mp hwW).2, (nonemptyEnabledBy_ruleTop _ _).mpr ⟨hw.2.1, hpreP⟩⟩)
      · intro p hp
        have hp1 := hw.2.2 ((G.mem_pre p.1 w).mpr (((G.induce W).mem_pre p ⟨w, hwW⟩).mp hp))
        rcases Finset.mem_union.mp hp1 with hpP | hp2
        · exact absurd hpP (Finset.mem_sdiff.mp p.2).2
        · dsimp only [ψWV] at hp2; rw [← List.map_take] at hp2
          rcases List.mem_map.mp (List.mem_toFinset.mp hp2) with ⟨q, hq, hEq⟩
          exact Subtype.ext hEq ▸ List.mem_toFinset.mpr hq
    exact le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
      (le_trans (card_visitBoundary_take_le _ _ ψ_W hjle) (Nat.le_max_right _ _))

/-- Pure-`ℕ` Theorem 12(c) / arXiv Theorem 16(c) (zero `Real.log`, with empty-remainder guard):
for every `D ≥ 2` and DAG `G` with `G.maxOutDeg ≤ D` and `n = Fintype.card V ≥ 1`, there exists
an `r^(top)`-visit `ψ` whose complexity `b := seqBoundaryComplexity G (ruleTop G) ψ` satisfies
`D ^ (b - 1) ≤ n ^ (D - 1)`. -/
theorem bd22_thm12c_top_nat_upper_bound_exists (D : ℕ) (hD : 2 ≤ D) :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V),
      1 ≤ Fintype.card V → Fintype.card V ≤ n → G.maxOutDeg ≤ D →
      ∃ ψ : List V, IsVisit G (ruleTop G) ψ ∧
        D ^ (seqBoundaryComplexity G (ruleTop G) ψ - 1) ≤ (Fintype.card V) ^ (D - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro V _ _ G hVpos hVle hdeg
      by_cases hV1 : Fintype.card V = 1
      · have hno : ∀ a b : V, G.edge a b = false := by
          intro a b; by_contra hne
          have ht : G.edge a b = true := by cases h' : G.edge a b <;> simp_all
          have hc := Finset.card_le_card (Finset.subset_univ ({a, b} : Finset V))
          rw [Finset.card_pair (G.ne_of_edge ht), Finset.card_univ] at hc; omega
        obtain ⟨ψ₀, hψ₀, hEq⟩ := exists_optimal_visit G (ruleTop G)
        rw [boundaryComplexity_eq_zero_of_maxOutDeg_zero (G.maxOutDeg_eq_zero_iff.mpr hno)] at hEq
        exact ⟨ψ₀, hψ₀, by simp [hEq, hV1]⟩
      have hneV : Nonempty V := Fintype.card_pos_iff.mp hVpos
      obtain ⟨u, hu⟩ := G.inputs_nonempty
      have hP0_seq : IsVisitSeq G (ruleTop G) [u] :=
        isVisitSeq_append_singleton (isVisitSeq_nil G _) List.not_mem_nil
          ((enabledBy_ruleTop _ _).mpr (by rw [(G.mem_inputs u).mp hu]; exact Finset.empty_subset _))
      have hB0_sub : visitBoundary G (ruleTop G) ([u] : List V).toFinset ⊆ G.suc u := by
        intro w hw; rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop] at hw
        obtain ⟨p, hp⟩ := hw.2.1
        have hp1 := hw.2.2 hp
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hp1
        exact hp1 ▸ (G.mem_suc p w).mpr ((G.mem_pre p w).mp hp)
      have hB0_card : (visitBoundary G (ruleTop G) ([u] : List V).toFinset).card ≤ D :=
        le_trans (Finset.card_le_card hB0_sub) (le_trans (G.card_suc_le_maxOutDeg u) hdeg)
      have hB0_lt : (visitBoundary G (ruleTop G) ([u] : List V).toFinset).card < Fintype.card V := by
        have hc := Finset.card_le_card (show visitBoundary G (ruleTop G) ([u] : List V).toFinset ⊆
          Finset.univ.erase u from fun w hw => Finset.mem_erase.mpr
            ⟨fun h => ((mem_visitBoundary G (ruleTop G) _ w).mp hw).1 (by simp [h]), Finset.mem_univ w⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hc; omega
      have hP0_bound : D ^ (seqBoundaryComplexity G (ruleTop G) [u] - 1) ≤ (Fintype.card V) ^ (D - 1) := by
        have hbc : seqBoundaryComplexity G (ruleTop G) [u] =
            (visitBoundary G (ruleTop G) ([u] : List V).toFinset).card := by
          unfold seqBoundaryComplexity
          rw [List.length_singleton, show Finset.range (1 + 1) = {0, 1} from rfl,
            Finset.sup_insert, Finset.sup_singleton]; simp
        rw [hbc]
        set k := (visitBoundary G (ruleTop G) ([u] : List V).toFinset).card
        by_cases hk : k ≤ 1
        · rw [show k - 1 = 0 by omega, pow_zero]; exact Nat.one_le_pow _ _ hVpos
        · exact le_trans (bd22_pow_ineq (by omega) hB0_card) (Nat.pow_le_pow_left (le_of_lt hB0_lt) (D - 1))
      have hdrain : ∀ (q : ℕ) (P : List V), IsVisitSeq G (ruleTop G) P → 1 ≤ P.length →
          (visitBoundary G (ruleTop G) P.toFinset).card = q → q ≤ D →
          D ^ (seqBoundaryComplexity G (ruleTop G) P - 1) ≤ (Fintype.card V) ^ (D - 1) →
          ∃ P' : List V, IsVisitSeq G (ruleTop G) P' ∧ 1 ≤ P'.length ∧
            visitBoundary G (ruleTop G) P'.toFinset = ∅ ∧
            D ^ (seqBoundaryComplexity G (ruleTop G) P' - 1) ≤ (Fintype.card V) ^ (D - 1) := by
        intro q
        induction q with
        | zero => intro P hP hP1 hBq _ hPb; exact ⟨P, hP, hP1, Finset.card_eq_zero.mp hBq, hPb⟩
        | succ q ihq =>
            intro P hP hP1 hBq hqD hPb
            set S := visitBoundary G (ruleTop G) P.toFinset
            let Kof : V → Finset V := fun w => insert w (enabledReach G (ruleTop G) (P ++ [w]) w)
            have hKof_sub : ∀ w ∈ S, Kof w ⊆ Finset.univ \ P.toFinset := fun w hw x hx => by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
              rcases Finset.mem_insert.mp hx with hxw | hxr
              · rw [hxw]; exact ((mem_visitBoundary G (ruleTop G) P.toFinset w).mp hw).1
              · exact fun hxP => Finset.disjoint_left.mp (enabledReach_disjoint G (ruleTop G) (P ++ [w]) w)
                  (by simp [hxP]) hxr
            have hKof_disj : Set.PairwiseDisjoint (↑S : Set V) Kof := by
              intro a ha b hb hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro x hxa hxb
              rcases Finset.mem_insert.mp hxa with rfl | hxr
              · rcases Finset.mem_insert.mp hxb with hEq | hxbr
                · exact hne hEq
                · exact not_properReach_of_mem_top_boundary hP
                    ((mem_visitBoundary G (ruleTop G) P.toFinset b).mp hb).1 ha
                    ((G.mem_properDes b x).mp (enabledReach_subset_properDes G (ruleTop G) (P ++ [b]) b hxbr))
              · rcases Finset.mem_insert.mp hxb with rfl | hxbr
                · exact not_properReach_of_mem_top_boundary hP
                    ((mem_visitBoundary G (ruleTop G) P.toFinset a).mp ha).1 hb
                    ((G.mem_properDes a x).mp (enabledReach_subset_properDes G (ruleTop G) (P ++ [a]) a hxr))
                · exact Finset.disjoint_left.mp (bd22_lem11_top_enabledReach_disjoint hP ha hb hne) hxr hxbr
            obtain ⟨v, hvS, hvmin⟩ :=
              Finset.exists_min_image S (fun w => (Kof w).card) (Finset.card_pos.mp (by rw [hBq]; omega))
            let K := Kof v
            have hqK_le : (q + 1) * K.card ≤ Fintype.card V - 1 := by
              have h1 : (q + 1) * K.card ≤ ∑ w ∈ S, (Kof w).card := by
                calc (q + 1) * K.card = ∑ _w ∈ S, K.card := by simp [hBq]
                  _ ≤ ∑ w ∈ S, (Kof w).card := Finset.sum_le_sum fun w hw => hvmin w hw
              have h2 : ∑ w ∈ S, (Kof w).card = (S.biUnion Kof).card := (Finset.card_biUnion hKof_disj).symm
              have h3 := Finset.card_le_card (Finset.biUnion_subset.mpr hKof_sub)
              have h4 : (Finset.univ \ P.toFinset).card = Fintype.card V - P.length := by
                simp only [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, List.toFinset_card_of_nodup hP.1]
              omega
            have hKpos : 1 ≤ Fintype.card { x : V // x ∈ K } := by
              rw [Fintype.card_coe]; exact Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v _⟩
            have hKlt : Fintype.card { x : V // x ∈ K } < n := by
              rw [Fintype.card_coe]
              have hle1 : K.card ≤ (q + 1) * K.card := Nat.le_mul_of_pos_left K.card (by omega)
              omega
            obtain ⟨φ, hφ_vis, hφ_b⟩ :=
              ih _ hKlt (G.induce K) hKpos le_rfl (le_trans (G.induce_maxOutDeg_le K) hdeg)
            obtain ⟨hP1_seq, hP1_B, hP1_bc⟩ := thm12c_drain_step G hP hvS hφ_vis
            have hSer : (S.erase v).card = q := by rw [Finset.card_erase_of_mem hvS, hBq]; omega
            let btop := seqBoundaryComplexity (G.induce K) (ruleTop _) φ
            have hq_btop : D ^ (q + btop - 1) ≤ (Fintype.card V) ^ (D - 1) := by
              rw [Fintype.card_coe] at hφ_b
              by_cases hq0 : q = 0
              · subst hq0; simp only [zero_add]
                exact le_trans hφ_b (Nat.pow_le_pow_left (by omega) (D - 1))
              · by_cases hb0 : btop = 0
                · rw [hb0, Nat.add_zero]
                  have hK1 : 1 ≤ K.card := Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v _⟩
                  have hqle : q + 1 ≤ (q + 1) * K.card := Nat.le_mul_of_pos_right (q + 1) hK1
                  exact le_trans (Nat.pow_le_pow_right (by omega) (by omega))
                    (le_trans (bd22_pow_ineq (by omega) hqD) (Nat.pow_le_pow_left (by omega) (D - 1)))
                · rw [show q + btop - 1 = q + (btop - 1) by omega, pow_add]
                  calc D ^ q * D ^ (btop - 1)
                      ≤ (q + 1) ^ (D - 1) * K.card ^ (D - 1) :=
                        Nat.mul_le_mul (bd22_pow_ineq (by omega) hqD) hφ_b
                    _ = ((q + 1) * K.card) ^ (D - 1) := (Nat.mul_pow (q + 1) K.card (D - 1)).symm
                    _ ≤ (Fintype.card V) ^ (D - 1) := Nat.pow_le_pow_left (by omega) (D - 1)
            have hP1_bound : D ^ (seqBoundaryComplexity G (ruleTop G) (P ++ φ.map Subtype.val) - 1) ≤
                (Fintype.card V) ^ (D - 1) := by
              rw [hSer] at hP1_bc
              rcases le_total (seqBoundaryComplexity G (ruleTop G) P) (q + btop) with hle | hle
              · rw [max_eq_right hle] at hP1_bc
                exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hP1_bc 1)) hq_btop
              · rw [max_eq_left hle] at hP1_bc
                exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hP1_bc 1)) hPb
            exact ihq (P ++ φ.map Subtype.val) hP1_seq (by simp; omega) (by rw [hP1_B, hSer]) (by omega) hP1_bound
      obtain ⟨P, hP_seq, hP_pos, hP_B0, hP_bound⟩ := hdrain _ [u] hP0_seq (by simp) rfl hB0_card hP0_bound
      let W := Finset.univ \ P.toFinset
      by_cases hW_emp : W = ∅
      · have huniv : P.toFinset = Finset.univ := by
          ext x; simp only [Finset.mem_univ, iff_true]; by_contra hxnot
          exact Finset.notMem_empty x (hW_emp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnot⟩)
        exact ⟨P, ⟨hP_seq, by rw [← List.toFinset_card_of_nodup hP_seq.1, huniv, Finset.card_univ]⟩, hP_bound⟩
      · have hW_pos : 1 ≤ Fintype.card { x : V // x ∈ W } := by
          rw [Fintype.card_coe]; exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hW_emp)
        have hW_lt : Fintype.card { x : V // x ∈ W } < n := by
          rw [Fintype.card_coe]
          have hc : W.card = Fintype.card V - P.length := by
            simp only [W, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, List.toFinset_card_of_nodup hP_seq.1]
          omega
        obtain ⟨ψ_W, hψW_vis, hψW_b⟩ := ih _ hW_lt (G.induce W) hW_pos le_rfl (le_trans (G.induce_maxOutDeg_le W) hdeg)
        obtain ⟨hfull_vis, hfull_bc⟩ := thm12c_append_rem G hP_seq hP_B0 hψW_vis
        refine ⟨P ++ ψ_W.map Subtype.val, hfull_vis, ?_⟩
        have hW_bound : D ^ (seqBoundaryComplexity (G.induce W) (ruleTop _) ψ_W - 1) ≤ (Fintype.card V) ^ (D - 1) := by
          rw [Fintype.card_coe] at hψW_b
          exact le_trans hψW_b (Nat.pow_le_pow_left (Finset.card_le_univ W) (D - 1))
        rcases le_total (seqBoundaryComplexity G (ruleTop G) P)
            (seqBoundaryComplexity (G.induce W) (ruleTop _) ψ_W) with hle | hle
        · rw [max_eq_right hle] at hfull_bc
          exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hfull_bc 1)) hW_bound
        · rw [max_eq_left hle] at hfull_bc
          exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hfull_bc 1)) hP_bound

/-- Pure-`ℕ` Theorem 12(c) / arXiv Theorem 16(c) directly on `boundaryComplexity G (ruleTop G)`. -/
theorem bd22_thm12c_top_nat_upper_bound {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {D : ℕ} (hD : 2 ≤ D) (hV : 1 ≤ Fintype.card V) (hdeg : G.maxOutDeg ≤ D) :
    D ^ (boundaryComplexity G (ruleTop G) - 1) ≤ (Fintype.card V) ^ (D - 1) := by
  obtain ⟨ψ, hψ, hb⟩ := bd22_thm12c_top_nat_upper_bound_exists D hD (Fintype.card V) G hV le_rfl hdeg
  exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right (boundaryComplexity_le_seq hψ) 1)) hb

/-- Real-logarithmic corollary of Theorem 12(c):
`b_{r^(top)}(G) ≤ ((D - 1) / log_2 D) * log_2 n + 1`. -/
theorem bd22_thm12c_top_log_corollary {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {D : ℕ} (hD : 2 ≤ D) (hV : 1 ≤ Fintype.card V) (hdeg : G.maxOutDeg ≤ D) :
    (boundaryComplexity G (ruleTop G) : ℝ) ≤
      ((D - 1 : ℕ) : ℝ) / Real.logb 2 (D : ℝ) * Real.logb 2 (Fintype.card V : ℝ) + 1 := by
  have hnat := bd22_thm12c_top_nat_upper_bound hD hV hdeg
  have hlog2D : 0 < Real.logb 2 (D : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < D by omega))
  have hlog2n_nn : 0 ≤ Real.logb 2 (Fintype.card V : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hV)
  by_cases hb0 : boundaryComplexity G (ruleTop G) = 0
  · rw [hb0, Nat.cast_zero]
    have hnn : 0 ≤ ((D - 1 : ℕ) : ℝ) / Real.logb 2 (D : ℝ) * Real.logb 2 (Fintype.card V : ℝ) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hlog2D)) hlog2n_nn
    linarith
  · have hb1 : 1 ≤ boundaryComplexity G (ruleTop G) := by omega
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hreal : (D : ℝ) ^ (boundaryComplexity G (ruleTop G) - 1) ≤ (Fintype.card V : ℝ) ^ (D - 1) := by
      exact_mod_cast hnat
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hDpos _) hreal
    rw [Real.logb_pow, Real.logb_pow] at hlog
    have hdiv : ((boundaryComplexity G (ruleTop G) - 1 : ℕ) : ℝ) ≤
        ((D - 1 : ℕ) : ℝ) / Real.logb 2 (D : ℝ) * Real.logb 2 (Fintype.card V : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2D]; linarith
    have hcast : ((boundaryComplexity G (ruleTop G) - 1 : ℕ) : ℝ) =
        (boundaryComplexity G (ruleTop G) : ℝ) - 1 := by rw [Nat.cast_sub hb1, Nat.cast_one]
    linarith

/-! ## Section 3: Existential Tightness (`q`-Pyramids, `q`-Arborescences) & Fig. 1/4 Separation -/

/-- Vertex type of the `q`-pyramid DAG of `b` layers (`l ∈ Fin b`, `j < (q - 1) * (b - 1 - l) + 1`).
Layer `0` is the bottom input layer; layer `b - 1` is the single apex output. -/
abbrev QPyramidVert (q b : ℕ) :=
  Σ l : Fin b, Fin ((q - 1) * (b - 1 - l.val) + 1)

/-- Extensionality for `QPyramidVert q b`. -/
theorem QPyramidVert.ext {q b : ℕ} {u v : QPyramidVert q b}
    (h1 : u.1.val = v.1.val) (h2 : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  dsimp only at h1 h2; obtain rfl : u1 = v1 := Fin.ext h1
  exact congrArg (Sigma.mk u1) (Fin.ext h2)

/-- The `q`-pyramid DAG of `b` layers (arXiv Definition 7):
vertex `(l + 1, j)` has predecessors `(l, j), (l, j + 1), ..., (l, j + q - 1)`. -/
def qPyramidDAG (q b : ℕ) : VisitDAG (QPyramidVert q b) where
  edge u v := decide (v.1.val = u.1.val + 1 ∧ v.2.val ≤ u.2.val ∧ u.2.val ≤ v.2.val + (q - 1))
  rank v := v.1.val
  acyclic u v h := by have hp := of_decide_eq_true h; omega

/-- Exact vertex count of `qPyramidDAG q b`: `2 * |V| = 2 * b + (q - 1) * b * (b - 1)`. -/
theorem card_qPyramidVert (q b : ℕ) :
    2 * Fintype.card (QPyramidVert q b) = 2 * b + (q - 1) * b * (b - 1) := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      have hsub : ∀ x : Fin b, b - (x.val + 1) = b - 1 - x.val := fun x => by omega
      simp_rw [hsub]
      rw [Nat.mul_add, ih]
      cases b with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Helper for `bd22_thm9_qPyramid_singleton_lb`: constructs a layer-by-layer path
`c : Fin b → ℕ` inside `S = (ψ.take istar).toFinset` from `v0 = ψ[istar]` (at layer `0`) up to
the apex `(b - 1, 0)`. -/
theorem qPyramid_extract_path {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b)
    {ψ : List (QPyramidVert q b)} (hψ : IsVisit (qPyramidDAG q b).rev (ruleSin _) ψ)
    {istar : ℕ} (histar : istar < ψ.length) (hbot : (ψ.get ⟨istar, histar⟩).1.val = 0) :
    ∃ c : Fin b → ℕ,
      (∀ l : Fin b, c l < (q - 1) * (b - 1 - l.val) + 1) ∧
      c ⟨0, by omega⟩ = (ψ.get ⟨istar, histar⟩).2.val ∧
      (∀ (l : Fin b) (hc : c l < (q - 1) * (b - 1 - l.val) + 1),
        0 < l.val → (⟨l, ⟨c l, hc⟩⟩ : QPyramidVert q b) ∈ (ψ.take istar).toFinset) ∧
      (∀ (l : ℕ) (hl : l + 1 < b),
        c ⟨l + 1, hl⟩ ≤ c ⟨l, by omega⟩ ∧ c ⟨l, by omega⟩ ≤ c ⟨l + 1, hl⟩ + (q - 1)) := by
  let G := (qPyramidDAG q b).rev
  let S := (ψ.take istar).toFinset
  have hbuild : ∀ (k : ℕ) (_ : 1 ≤ k) (hkb : k ≤ b),
      ∃ c : ℕ → ℕ,
        (∀ l < k, c l < (q - 1) * (b - 1 - l) + 1) ∧
        c 0 = (ψ.get ⟨istar, histar⟩).2.val ∧
        (∀ (l : ℕ) (hl : l < k) (hc : c l < (q - 1) * (b - 1 - l) + 1),
          0 < l → (⟨⟨l, by omega⟩, ⟨c l, hc⟩⟩ : QPyramidVert q b) ∈ S) ∧
        (∀ l, l + 1 < k → c (l + 1) ≤ c l ∧ c l ≤ c (l + 1) + (q - 1)) := by
    intro k
    induction k with
    | zero => intro h1; omega
    | succ k ihk =>
        intro _ hkb
        by_cases hk0 : k = 0
        · subst hk0
          set v0 := ψ.get ⟨istar, histar⟩
          refine ⟨fun _ => v0.2.val, fun l hl => ?_, rfl, fun l hl _ hpos => by omega, fun l hl => by omega⟩
          have hl0 : l = 0 := by omega
          subst hl0
          exact lt_of_lt_of_eq v0.2.isLt (by rw [hbot])
        · obtain ⟨c, hc_lt, hc0, hcS, hclink⟩ := ihk (by omega) (by omega)
          let u : QPyramidVert q b := ⟨⟨k - 1, by omega⟩, ⟨c (k - 1), hc_lt (k - 1) (by omega)⟩⟩
          have hu_eq0 : k - 1 = 0 → u = ψ.get ⟨istar, histar⟩ := fun hkm =>
            QPyramidVert.ext (by dsimp only [u]; omega) (by dsimp only [u]; rw [hkm, hc0])
          have hu_mem : u ∈ ψ := by
            by_cases hkm : k - 1 = 0
            · rw [hu_eq0 hkm]; exact List.getElem_mem histar
            · exact List.mem_of_mem_take (List.mem_toFinset.mp (hcS (k - 1) (by omega) _ (by omega)))
          obtain ⟨idx, hidx, hget_u⟩ := List.getElem_of_mem hu_mem
          have hidx_le : idx ≤ istar := by
            by_cases hkm : k - 1 = 0
            · have hEq : ψ[idx]'hidx = ψ[istar]'histar := by rw [hget_u, hu_eq0 hkm]; rfl
              exact le_of_eq (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hψ.1.1)
                (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨istar, histar⟩) hEq))
            · obtain ⟨j, hj, hjget⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hcS (k - 1) (by omega) _ (by omega)))
              have hlen : (ψ.take istar).length = min istar ψ.length := List.length_take
              have hEq : ψ[j]'(by omega) = ψ[idx]'hidx := by rw [← List.getElem_take (h := hj), hjget, hget_u]
              have hji := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hψ.1.1)
                (a₁ := ⟨j, by omega⟩) (a₂ := ⟨idx, hidx⟩) hEq)
              dsimp only at hji; omega
          have hstep := (enabledBy_ruleSin _ _).mp (hψ.1.2 idx hidx)
          have hget_u' : ψ.get ⟨idx, hidx⟩ = u := hget_u
          rw [hget_u'] at hstep
          have hpre_ne : (G.pre u).Nonempty := by
            let c' := min (c (k - 1)) ((q - 1) * (b - 1 - k))
            have hsub : (q - 1) * (b - 1 - (k - 1)) = (q - 1) * (b - 1 - k) + (q - 1) := by
              rw [show b - 1 - (k - 1) = (b - 1 - k) + 1 by omega, Nat.mul_add, Nat.mul_one]
            have hlt := hc_lt (k - 1) (by omega)
            have hc'_le1 : c' ≤ c (k - 1) := Nat.min_le_left _ _
            have hc'_le2 : c' ≤ (q - 1) * (b - 1 - k) := Nat.min_le_right _ _
            have hc'_ge : c (k - 1) ≤ c' + (q - 1) := by
              dsimp only [c']; rcases le_total (c (k - 1)) ((q - 1) * (b - 1 - k)) with hle | hle
              · rw [min_eq_left hle]; omega
              · rw [min_eq_right hle]; omega
            refine ⟨⟨⟨k, by omega⟩, ⟨c', by dsimp only; omega⟩⟩, ?_⟩
            rw [VisitDAG.mem_pre]; dsimp only [G, VisitDAG.rev, qPyramidDAG, u]
            simp only [decide_eq_true_eq]
            exact ⟨by omega, hc'_le1, hc'_ge⟩
          rcases hstep with hpre0 | ⟨p, hp, hptake⟩
          · exact absurd hpre0 hpre_ne.ne_empty
          · have hpG : G.edge p u = true := (G.mem_pre p u).mp hp
            simp only [G, VisitDAG.rev_edge, qPyramidDAG, decide_eq_true_eq] at hpG
            have hp_lvl : p.1.val = k := by dsimp only [u] at hpG; omega
            have hp_in_S : p ∈ S := by
              have htk : ψ.take idx <+: ψ.take istar := by
                rw [← Nat.min_eq_left hidx_le, ← List.take_take]; exact List.take_prefix _ _
              exact List.mem_toFinset.mpr (htk.subset (List.mem_toFinset.mp hptake))
            let c' : ℕ → ℕ := fun l => if l < k then c l else p.2.val
            refine ⟨c', fun l hl => ?_, by simp [c', show 0 < k by omega, hc0], fun l hl hc hpos => ?_, fun l hl => ?_⟩
            · dsimp only [c']; split_ifs with hlt
              · exact hc_lt l hlt
              · have hlk : l = k := by omega
                exact lt_of_lt_of_eq p.2.isLt (by rw [hp_lvl, hlk])
            · by_cases hlt : l < k
              · have hcl : c' l = c l := by simp [c', hlt]
                have hEq : (⟨⟨l, by omega⟩, ⟨c' l, hc⟩⟩ : QPyramidVert q b) =
                    ⟨⟨l, by omega⟩, ⟨c l, hc_lt l hlt⟩⟩ := QPyramidVert.ext rfl hcl
                exact hEq ▸ hcS l hlt (hc_lt l hlt) hpos
              · have hlk : l = k := by omega
                have hEq : (⟨⟨l, by omega⟩, ⟨c' l, hc⟩⟩ : QPyramidVert q b) = p :=
                  QPyramidVert.ext (by dsimp only; omega) (by dsimp only [c']; simp [hlt])
                exact hEq ▸ hp_in_S
            · by_cases hlt : l + 1 < k
              · simp only [c', hlt, show l < k by omega, ↓reduceIte]; exact hclink l hlt
              · have hlk : l = k - 1 := by omega
                have hltl : l < k := by omega
                dsimp only [c']; simp only [hlt, hltl, ↓reduceIte]
                rw [hlk]; dsimp only [u] at hpG; exact ⟨hpG.2.1, hpG.2.2⟩
  obtain ⟨c, hc_lt, hc0, hcS, hclink⟩ := hbuild b (by omega) le_rfl
  exact ⟨fun l => c l.val, fun l => hc_lt l.val l.isLt, hc0, fun l hc hp => hcS l.val l.isLt hc hp,
    fun l hl => hclink l hl⟩

/-- `q`-pyramid singleton-boundary lower bound (arXiv Lemma 8 & Theorem 9):
for `2 ≤ q` and `2 ≤ b`, every `r^(sin)`-visit of `(qPyramidDAG q b).rev` has boundary
complexity at least `(q - 1) * (b - 1) + 1`, matching `O(sqrt(d_out * n))`. -/
theorem bd22_thm9_qPyramid_singleton_lb {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) :
    (q - 1) * (b - 1) + 1 ≤ boundaryComplexity (qPyramidDAG q b).rev (ruleSin (qPyramidDAG q b).rev) := by
  apply le_boundaryComplexity
  intro ψ hψ
  let G := (qPyramidDAG q b).rev
  have hex_bot : ∃ i, ∃ hi : i < ψ.length, (ψ.get ⟨i, hi⟩).1.val = 0 := by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (mem_of_isVisit hψ (⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ : QPyramidVert q b))
    exact ⟨i, hi, by change (ψ[i]'hi).1.val = 0; rw [hget]⟩
  classical
  set istar := Nat.find hex_bot
  obtain ⟨histar, hbot_eq⟩ := Nat.find_spec hex_bot
  set S := (ψ.take istar).toFinset
  have hno_bot : ∀ w ∈ S, 0 < w.1.val := by
    intro w hw
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
    have hlen : (ψ.take istar).length = min istar ψ.length := List.length_take
    have hmin := Nat.find_min hex_bot (show j < istar by omega)
    push Not at hmin
    have hne0 := hmin (show j < ψ.length by omega)
    have hEq : ψ.get ⟨j, by omega⟩ = w := (List.getElem_take (h := hj)).symm.trans hget
    rw [hEq] at hne0; omega
  obtain ⟨c, hc_lt, hc0, hcS, hclink⟩ := qPyramid_extract_path hq hb hψ histar hbot_eq
  have hcapex : c ⟨b - 1, by omega⟩ = 0 := by
    have hlt := hc_lt ⟨b - 1, by omega⟩
    simp only [Nat.sub_self, Nat.mul_zero, zero_add] at hlt; omega
  have hv0_eq : (⟨⟨0, by omega⟩, ⟨c ⟨0, by omega⟩, hc_lt ⟨0, by omega⟩⟩⟩ : QPyramidVert q b) =
      ψ.get ⟨istar, histar⟩ := QPyramidVert.ext hbot_eq.symm hc0
  have hwit : ∀ m : Fin ((q - 1) * (b - 1) + 1),
      ∃ w ∈ visitBoundary G (ruleSin G) S,
        (m.val < c ⟨0, by omega⟩ → w.2.val = m.val ∧ w.2.val < c w.1) ∧
        (m.val = c ⟨0, by omega⟩ → w = ψ.get ⟨istar, histar⟩) ∧
        (c ⟨0, by omega⟩ < m.val → w.2.val + (q - 1) * w.1.val = m.val ∧ c w.1 < w.2.val) := by
    intro m
    by_cases hlt : m.val < c ⟨0, by omega⟩
    · have hex_l : ∃ l : ℕ, ∃ hl : l < b, c ⟨l, hl⟩ ≤ m.val :=
        ⟨b - 1, by omega, by rw [hcapex]; exact Nat.zero_le _⟩
      set ltop := Nat.find hex_l
      obtain ⟨hltop, hctop⟩ := Nat.find_spec hex_l
      change ltop < b at hltop
      change c ⟨ltop, hltop⟩ ≤ m.val at hctop
      have hltop_pos : 1 ≤ ltop := by
        by_contra h0; have hl0 : ltop = 0 := by omega
        have : c ⟨0, by omega⟩ ≤ m.val := by convert hctop using 2; exact Fin.ext hl0.symm
        omega
      have hbelow : ∀ (t : ℕ) (ht : t < ltop), m.val < c ⟨t, by omega⟩ := fun t ht => by
        have hmin := Nat.find_min hex_l ht; push Not at hmin; exact hmin (by omega)
      let ray : ∀ t, t < ltop → QPyramidVert q b := fun t ht =>
        ⟨⟨t, by omega⟩, ⟨m.val, lt_trans (hbelow t ht) (hc_lt ⟨t, by omega⟩)⟩⟩
      have hex_notS : ∃ d : ℕ, d < ltop ∧ ray (ltop - 1 - d) (by omega) ∉ S :=
        ⟨ltop - 1, by omega, fun h => by have := hno_bot _ h; simp [ray] at this⟩
      set d0 := Nat.find hex_notS
      obtain ⟨hd0_lt, hd0_notS⟩ := Nat.find_spec hex_notS
      change d0 < ltop at hd0_lt
      set t0 := ltop - 1 - d0
      have ht0_lt : t0 < ltop := by omega
      let w := ray t0 ht0_lt
      have hw_en : NonemptyEnabledBy (ruleSin G) S w := by
        rw [nonemptyEnabledBy_ruleSin]
        by_cases hd0 : d0 = 0
        · refine ⟨⟨⟨ltop, hltop⟩, ⟨c ⟨ltop, hltop⟩, hc_lt ⟨ltop, hltop⟩⟩⟩, ?_,
            hcS ⟨ltop, hltop⟩ _ (by dsimp only; omega)⟩
          rw [VisitDAG.mem_pre]
          dsimp only [G, VisitDAG.rev, qPyramidDAG, w, ray]
          simp only [decide_eq_true_eq]
          have hlink := (hclink (ltop - 1) (by omega)).2
          have hcm := hbelow (ltop - 1) (by omega)
          have hltEq : (⟨ltop - 1 + 1, by omega⟩ : Fin b) = ⟨ltop, hltop⟩ := Fin.ext (by dsimp only; omega)
          rw [hltEq] at hlink
          exact ⟨by omega, hctop, by omega⟩
        · have hprev_S : ray (t0 + 1) (by omega) ∈ S := by
            have hmin := Nat.find_min hex_notS (show d0 - 1 < d0 by omega); push Not at hmin
            have h1 := hmin (by omega)
            have hEq : ray (ltop - 1 - (d0 - 1)) (by omega) = ray (t0 + 1) (by omega) :=
              QPyramidVert.ext (by dsimp only [ray]; omega) rfl
            exact hEq ▸ h1
          refine ⟨ray (t0 + 1) (by omega), ?_, hprev_S⟩
          rw [VisitDAG.mem_pre]; dsimp only [G, VisitDAG.rev, qPyramidDAG, w, ray]
          simp only [decide_eq_true_eq]
          exact ⟨by simp, le_rfl, Nat.le_add_right _ _⟩
      exact ⟨w, (mem_visitBoundary G (ruleSin G) S w).mpr ⟨hd0_notS, hw_en⟩,
        fun _ => ⟨rfl, hbelow t0 ht0_lt⟩, fun h => by omega, fun h => by omega⟩
    · by_cases heq : m.val = c ⟨0, by omega⟩
      · set w := ψ.get ⟨istar, histar⟩
        have hw_en : NonemptyEnabledBy (ruleSin G) S w := by
          rw [nonemptyEnabledBy_ruleSin]
          refine ⟨⟨⟨1, by omega⟩, ⟨c ⟨1, by omega⟩, hc_lt ⟨1, by omega⟩⟩⟩, ?_,
            hcS ⟨1, by omega⟩ _ (by dsimp only; omega)⟩
          rw [VisitDAG.mem_pre, ← hv0_eq]
          dsimp only [G, VisitDAG.rev, qPyramidDAG]
          simp only [decide_eq_true_eq]
          exact ⟨by decide, (hclink 0 (by omega)).1, (hclink 0 (by omega)).2⟩
        exact ⟨w, (mem_visitBoundary G (ruleSin G) S w).mpr ⟨fun h => by have := hno_bot w h; omega, hw_en⟩,
          fun h => by omega, fun _ => rfl, fun h => by omega⟩
      · have hex_l : ∃ l : ℕ, ∃ hl : l < b, m.val ≤ c ⟨l, hl⟩ + (q - 1) * l :=
          ⟨b - 1, by omega, by have := m.isLt; omega⟩
        set ltop := Nat.find hex_l
        obtain ⟨hltop, hctop⟩ := Nat.find_spec hex_l
        change ltop < b at hltop
        change m.val ≤ c ⟨ltop, hltop⟩ + (q - 1) * ltop at hctop
        have hltop_pos : 1 ≤ ltop := by
          by_contra h0; have hl0 : ltop = 0 := by omega
          have h1 : m.val ≤ c ⟨0, by omega⟩ + (q - 1) * 0 := by
            have hEq : (⟨ltop, hltop⟩ : Fin b) = ⟨0, by omega⟩ := Fin.ext hl0
            rw [hEq] at hctop; rw [hl0] at hctop; exact hctop
          omega
        have hbelow : ∀ (t : ℕ) (ht : t < ltop), c ⟨t, by omega⟩ + (q - 1) * t < m.val := fun t ht => by
          have hmin := Nat.find_min hex_l ht; push Not at hmin; exact hmin (by omega)
        have hray_valid : ∀ t < ltop, m.val - (q - 1) * t < (q - 1) * (b - 1 - t) + 1 := fun t ht => by
          have hmul : (q - 1) * (b - 1 - t) + (q - 1) * t = (q - 1) * (b - 1) := by
            rw [← Nat.mul_add]; congr 1; omega
          have := m.isLt; omega
        let ray : ∀ t, t < ltop → QPyramidVert q b := fun t ht =>
          ⟨⟨t, by omega⟩, ⟨m.val - (q - 1) * t, hray_valid t ht⟩⟩
        have hex_notS : ∃ d : ℕ, d < ltop ∧ ray (ltop - 1 - d) (by omega) ∉ S :=
          ⟨ltop - 1, by omega, fun h => by have := hno_bot _ h; simp [ray] at this⟩
        set d0 := Nat.find hex_notS
        obtain ⟨hd0_lt, hd0_notS⟩ := Nat.find_spec hex_notS
        change d0 < ltop at hd0_lt
        set t0 := ltop - 1 - d0
        have ht0_lt : t0 < ltop := by omega
        let w := ray t0 ht0_lt
        have hw_en : NonemptyEnabledBy (ruleSin G) S w := by
          rw [nonemptyEnabledBy_ruleSin]
          by_cases hd0 : d0 = 0
          · refine ⟨⟨⟨ltop, hltop⟩, ⟨c ⟨ltop, hltop⟩, hc_lt ⟨ltop, hltop⟩⟩⟩, ?_,
              hcS ⟨ltop, hltop⟩ _ (by dsimp only; omega)⟩
            rw [VisitDAG.mem_pre]
            dsimp only [G, VisitDAG.rev, qPyramidDAG, w, ray]
            simp only [decide_eq_true_eq]
            have hlink := (hclink (ltop - 1) (by omega)).1
            have hbm := hbelow (ltop - 1) (by omega)
            have hltEq : (⟨ltop - 1 + 1, by omega⟩ : Fin b) = ⟨ltop, hltop⟩ := Fin.ext (by dsimp only; omega)
            rw [hltEq] at hlink
            have hmul : (q - 1) * ltop = (q - 1) * (ltop - 1) + (q - 1) := by
              conv_lhs => rw [show ltop = (ltop - 1) + 1 by omega]
              rw [Nat.mul_add, Nat.mul_one]
            have ht0_eq : t0 = ltop - 1 := by omega
            have hle1 : c ⟨ltop, hltop⟩ ≤ m.val - (q - 1) * t0 := by rw [ht0_eq]; omega
            have hle2 : m.val - (q - 1) * t0 ≤ c ⟨ltop, hltop⟩ + (q - 1) := by rw [ht0_eq]; omega
            exact ⟨by omega, hle1, hle2⟩
          · have hprev_S : ray (t0 + 1) (by omega) ∈ S := by
              have hmin := Nat.find_min hex_notS (show d0 - 1 < d0 by omega); push Not at hmin
              have h1 := hmin (by omega)
              have hEq : ray (ltop - 1 - (d0 - 1)) (by omega) = ray (t0 + 1) (by omega) :=
                QPyramidVert.ext (by dsimp only [ray]; omega) (by
                  dsimp only [ray]; rw [show ltop - 1 - (d0 - 1) = t0 + 1 by omega])
              exact hEq ▸ h1
            refine ⟨ray (t0 + 1) (by omega), ?_, hprev_S⟩
            rw [VisitDAG.mem_pre]; dsimp only [G, VisitDAG.rev, qPyramidDAG, w, ray]
            simp only [decide_eq_true_eq]
            have hbm := hbelow (t0 + 1) (by omega)
            have hmul : (q - 1) * (t0 + 1) = (q - 1) * t0 + (q - 1) := by ring
            exact ⟨by simp, by omega, by omega⟩
        have hbm0 := hbelow t0 ht0_lt
        exact ⟨w, (mem_visitBoundary G (ruleSin G) S w).mpr ⟨hd0_notS, hw_en⟩,
          fun h => by omega, fun h => by omega,
          fun _ => ⟨by dsimp [w, ray]; omega, by dsimp [w, ray]; omega⟩⟩
  let f : Fin ((q - 1) * (b - 1) + 1) → QPyramidVert q b := fun m => (hwit m).choose
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ hEq
    dsimp only [f] at hEq
    have hs1 := (hwit m₁).choose_spec.2
    have hs2 := (hwit m₂).choose_spec.2
    have hcontra : ∀ (w : QPyramidVert q b), w = ψ.get ⟨istar, histar⟩ → w.2.val = c w.1 := fun w hw => by
      rw [hw, ← hv0_eq]
    rcases lt_trichotomy m₁.val (c ⟨0, by omega⟩) with h1 | h1 | h1 <;>
    rcases lt_trichotomy m₂.val (c ⟨0, by omega⟩) with h2 | h2 | h2
    · exact Fin.ext (by rw [← (hs1.1 h1).1, hEq, (hs2.1 h2).1])
    · exfalso; have ha := (hs1.1 h1).2; have := hcontra _ (hEq.trans (hs2.2.1 h2)); omega
    · exfalso; have ha := (hs1.1 h1).2; have hb := (hs2.2.2 h2).2; rw [hEq] at ha; omega
    · exfalso; have hb := (hs2.1 h2).2; have := hcontra _ (hEq.symm.trans (hs1.2.1 h1)); omega
    · exact Fin.ext (h1.trans h2.symm)
    · exfalso; have hb := (hs2.2.2 h2).2; have := hcontra _ (hEq.symm.trans (hs1.2.1 h1)); omega
    · exfalso; have ha := (hs1.2.2 h1).2; have hb := (hs2.1 h2).2; rw [hEq] at ha; omega
    · exfalso; have ha := (hs1.2.2 h1).2; have := hcontra _ (hEq.trans (hs2.2.1 h2)); omega
    · exact Fin.ext (by rw [← (hs1.2.2 h1).1, hEq, (hs2.2.2 h2).1])
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) f
    (fun m _ => (hwit m).choose_spec.1) (fun a _ b _ h => hf_inj h)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  exact le_trans hc (card_visitBoundary_take_le G (ruleSin G) ψ (Nat.le_of_lt histar))

/-- Vertex type of the complete `q`-arborescence of height `h` (`l ∈ Fin (h + 1)`, `j ∈ Fin (q ^ l)`).
Level `0` is the root; level `h` holds the `q ^ h` leaves. -/
abbrev QArbVert (q h : ℕ) :=
  Σ l : Fin (h + 1), Fin (q ^ l.val)

/-- Extensionality for `QArbVert q h`. -/
theorem QArbVert.ext {q h : ℕ} {u v : QArbVert q h}
    (h1 : u.1.val = v.1.val) (h2 : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  dsimp only at h1 h2; obtain rfl : u1 = v1 := Fin.ext h1
  exact congrArg (Sigma.mk u1) (Fin.ext h2)

/-- Complete `q`-arborescence DAG of height `h` (out-tree: edges go from `(l, j)` to `(l + 1, j')`
whenever `j' / q = j`). -/
def qArbDAG (q h : ℕ) : VisitDAG (QArbVert q h) where
  edge u v := decide (v.1.val = u.1.val + 1 ∧ v.2.val / q = u.2.val)
  rank v := v.1.val
  acyclic u v h := by have hp := of_decide_eq_true h; omega

/-- Exact vertex count of `qArbDAG q h`: `(q - 1) * |V| + 1 = q ^ (h + 1)` (for `q ≥ 1`). -/
theorem card_qArbVert {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    (q - 1) * Fintype.card (QArbVert q h) + 1 = q ^ (h + 1) := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  induction h with
  | zero => simp; omega
  | succ h ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      have h1 : (q - 1) * ((∑ i : Fin (h + 1), q ^ i.val) + q ^ (h + 1)) + 1 =
          ((q - 1) * (∑ i : Fin (h + 1), q ^ i.val) + 1) + (q - 1) * q ^ (h + 1) := by ring
      rw [h1, ih]
      calc q ^ (h + 1) + (q - 1) * q ^ (h + 1)
          = (1 + (q - 1)) * q ^ (h + 1) := by ring
        _ = q * q ^ (h + 1) := by rw [show 1 + (q - 1) = q by omega]
        _ = q ^ (h + 1 + 1) := (pow_succ' q (h + 1)).symm

/-- `qArbDAG q h` has maximum out-degree at most `q`. -/
theorem qArbDAG_maxOutDeg_le {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    (qArbDAG q h).maxOutDeg ≤ q := by
  unfold VisitDAG.maxOutDeg
  rw [Finset.sup_le_iff]
  intro u _
  have hcard : ((qArbDAG q h).suc u).card ≤ (Finset.univ : Finset (Fin q)).card := by
    apply Finset.card_le_card_of_injOn (fun w : QArbVert q h => (⟨w.2.val % q, Nat.mod_lt _ (by omega)⟩ : Fin q))
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hEq
      have hae := of_decide_eq_true (((qArbDAG q h).mem_suc u a).mp ha)
      have hbe := of_decide_eq_true (((qArbDAG q h).mem_suc u b).mp hb)
      have hmod : a.2.val % q = b.2.val % q := congrArg Fin.val hEq
      have hval : a.2.val = b.2.val := by
        rw [← Nat.div_add_mod a.2.val q, ← Nat.div_add_mod b.2.val q, hae.2, hbe.2, hmod]
      exact QArbVert.ext (hae.1.trans hbe.1.symm) hval
  simpa using hcard

/-- `qArbDAG q h` has topological depth at most `h`. -/
theorem qArbDAG_dagDepth_le (q h : ℕ) : (qArbDAG q h).dagDepth ≤ h := by
  have haux : ∀ (d : ℕ) (v : QArbVert q h), h - v.1.val ≤ d → (qArbDAG q h).depthFrom v ≤ d := by
    intro d
    induction d with
    | zero =>
        intro v hv
        rw [(qArbDAG q h).depthFrom_eq v]
        have hemp : (qArbDAG q h).suc v = ∅ := by
          ext w; simp only [VisitDAG.mem_suc, qArbDAG, decide_eq_true_eq, Finset.notMem_empty, iff_false]
          intro hw; have := w.1.isLt; omega
        simp [hemp]
    | succ d ih =>
        intro v hv
        rw [(qArbDAG q h).depthFrom_eq v, Finset.sup_le_iff]
        intro w hw
        have hvw := of_decide_eq_true (((qArbDAG q h).mem_suc v w).mp hw)
        have := ih w (by omega); omega
  unfold VisitDAG.dagDepth
  rw [Finset.sup_le_iff]
  intro v _; exact haux h v (by omega)

/-- Subtree predicate in `qArbDAG q h`: `w` lies in the subtree rooted at `u`. -/
def inArbSubtree {q h : ℕ} (u w : QArbVert q h) : Prop :=
  u.1.val ≤ w.1.val ∧ w.2.val / q ^ (w.1.val - u.1.val) = u.2.val

/-- Complete `q`-arborescence upper bound (direct 4-line corollary of Theorem 9!):
`b_{r^(top)}(qArbDAG q h) ≤ (q - 1) * h + 1`. -/
theorem qArb_top_upper_bound {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    boundaryComplexity (qArbDAG q h) (ruleTop (qArbDAG q h)) ≤ (q - 1) * h + 1 := by
  have h1 := bd22_thm9_general_depth_upper_bound (qArbDAG q h) (ruleTop (qArbDAG q h))
  have h2 := Nat.sub_le_sub_right (qArbDAG_maxOutDeg_le hq h) 1
  have h3 := qArbDAG_dagDepth_le q h
  exact le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul h2 h3) 1)

/-- Complete `q`-arborescence topological boundary lower bound (arXiv Theorem 10):
for `2 ≤ q` and `1 ≤ h`, `b_{r^(top)}(qArbDAG q h) ≥ (q - 1) * h + 1`. -/
theorem qArb_top_lower_bound {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) :
    (q - 1) * h + 1 ≤ boundaryComplexity (qArbDAG q h) (ruleTop (qArbDAG q h)) := by
  apply le_boundaryComplexity
  intro ψ hψ
  have hex_leaf : ∃ i, ∃ hi : i < ψ.length, (ψ.get ⟨i, hi⟩).1.val = h := by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem
      (mem_of_isVisit hψ (⟨⟨h, Nat.lt_succ_self h⟩, ⟨0, pow_pos (by omega) h⟩⟩ : QArbVert q h))
    exact ⟨i, hi, by change (ψ[i]'hi).1.val = h; rw [hget]⟩
  classical
  set istar := Nat.find hex_leaf
  obtain ⟨histar, hleaf_eq⟩ := Nat.find_spec hex_leaf
  set S := (ψ.take istar).toFinset
  set vstar := ψ.get ⟨istar, histar⟩
  have hno_leaf : ∀ w ∈ S, w.1.val < h := by
    intro w hw
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
    have hlen : (ψ.take istar).length = min istar ψ.length := List.length_take
    have hmin := Nat.find_min hex_leaf (show j < istar by omega)
    push Not at hmin
    have hne := hmin (show j < ψ.length by omega)
    have hEq : ψ.get ⟨j, by omega⟩ = w := (List.getElem_take (h := hj)).symm.trans hget
    rw [hEq] at hne; have := w.1.isLt; omega
  let ancAt : ∀ l : Fin (h + 1), QArbVert q h := fun l =>
    ⟨l, ⟨vstar.2.val / q ^ (h - l.val), by
      have h1 : vstar.2.val < q ^ h := lt_of_lt_of_eq vstar.2.isLt (by rw [hleaf_eq])
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)]
      have hpow : q ^ l.val * q ^ (h - l.val) = q ^ h := by rw [← pow_add]; congr 1; omega
      rw [hpow]; exact h1⟩⟩
  have hanc_in_S : ∀ (l : Fin h), ancAt ⟨l.val, by omega⟩ ∈ S := by
    have hparent_S : ancAt ⟨h - 1, by omega⟩ ∈ S :=
      (enabledBy_ruleTop _ _).mp (hψ.1.2 istar histar)
        (((qArbDAG q h).mem_pre _ vstar).mpr (by
          simp only [qArbDAG, decide_eq_true_eq, ancAt]
          exact ⟨by omega, by rw [show h - (h - 1) = 1 by omega, pow_one]⟩))
    have haux : ∀ d (k : ℕ) (hk : k + d = h - 1),
        (qArbDAG q h).Reach (ancAt ⟨k, by omega⟩) (ancAt ⟨h - 1, by omega⟩) := by
      intro d
      induction d with
      | zero =>
          intro k hk
          have hEq : (⟨k, by omega⟩ : Fin (h + 1)) = ⟨h - 1, by omega⟩ := Fin.ext (by omega)
          rw [hEq]; exact (qArbDAG q h).reach_refl _
      | succ d ih =>
          intro k hk
          have hedge : (qArbDAG q h).edge (ancAt ⟨k, by omega⟩) (ancAt ⟨k + 1, by omega⟩) = true := by
            simp only [qArbDAG, decide_eq_true_eq, ancAt]
            refine ⟨by simp, ?_⟩
            rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
          exact (qArbDAG q h).reach_trans ((qArbDAG q h).reach_of_edge hedge) (ih (k + 1) (by omega))
    intro l
    exact top_visitSeq_anc_subset (isVisitSeq_take hψ.1 istar) hparent_S (haux (h - 1 - l.val) l.val (by omega))
  let sibDigit : Fin h → Fin (q - 1) → Fin q := fun l r =>
    let avoid := (ancAt ⟨l.val + 1, by omega⟩).2.val % q
    if r.val < avoid then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
  have hsib_ne : ∀ l r, (sibDigit l r).val ≠ (ancAt ⟨l.val + 1, by omega⟩).2.val % q := by
    intro l r; dsimp only [sibDigit]; split_ifs <;> dsimp only <;> omega
  have hsib_inj : ∀ l, Function.Injective (sibDigit l) := fun l r₁ r₂ hEq => by
    have hval := congrArg Fin.val hEq; dsimp only [sibDigit] at hval
    split_ifs at hval <;> dsimp only at hval <;> (apply Fin.ext; omega)
  let sibRoot : Fin h → Fin (q - 1) → QArbVert q h := fun l r =>
    ⟨⟨l.val + 1, by omega⟩, ⟨q * (ancAt ⟨l.val, by omega⟩).2.val + (sibDigit l r).val, by
      rw [pow_succ']; have := (ancAt ⟨l.val, by omega⟩).2.isLt; have := (sibDigit l r).isLt; nlinarith⟩⟩
  have hsib_wit : ∀ (l : Fin h) (r : Fin (q - 1)),
      ∃ w ∈ visitBoundary (qArbDAG q h) (ruleTop _) S, inArbSubtree (sibRoot l r) w := by
    intro l r
    let pathVert : ∀ t, t ≤ h - (l.val + 1) → QArbVert q h := fun t ht =>
      ⟨⟨l.val + 1 + t, by omega⟩, ⟨(sibRoot l r).2.val * q ^ t, by
        exact lt_of_lt_of_eq
          (Nat.mul_lt_mul_of_pos_right (sibRoot l r).2.isLt (pow_pos (by omega) t))
          (pow_add q (l.val + 1) t).symm⟩⟩
    have hex_notS : ∃ t, ∃ ht : t ≤ h - (l.val + 1), pathVert t ht ∉ S :=
      ⟨h - (l.val + 1), le_rfl, fun hm => by have := hno_leaf _ hm; dsimp [pathVert] at this; omega⟩
    set t0 := Nat.find hex_notS
    obtain ⟨ht0, ht0_notS⟩ := Nat.find_spec hex_notS
    let w := pathVert t0 ht0
    have hw_sub : inArbSubtree (sibRoot l r) w :=
      ⟨by dsimp [w, pathVert, sibRoot]; omega, by
        dsimp [w, pathVert, sibRoot]
        rw [show l.val + 1 + t0 - (l.val + 1) = t0 by omega, Nat.mul_div_cancel _ (pow_pos (by omega) t0)]⟩
    have hw_par : ∃ p ∈ S, (qArbDAG q h).pre w = {p} := by
      by_cases ht00 : t0 = 0
      · refine ⟨ancAt ⟨l.val, by omega⟩, hanc_in_S l, ?_⟩
        ext p
        simp only [VisitDAG.mem_pre, qArbDAG, decide_eq_true_eq, Finset.mem_singleton, w, pathVert,
          ht00, add_zero, pow_zero, mul_one, sibRoot]
        constructor
        · intro hp
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (sibDigit l r).isLt, Nat.add_zero] at hp
          exact QArbVert.ext (by dsimp only [ancAt]; omega) (by dsimp only [ancAt]; exact hp.2.symm)
        · rintro rfl; refine ⟨rfl, ?_⟩
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (sibDigit l r).isLt, Nat.add_zero]
      · have hprev_S : pathVert (t0 - 1) (by omega) ∈ S := by
          have hmin := Nat.find_min hex_notS (show t0 - 1 < t0 by omega); push Not at hmin
          exact hmin (by omega)
        refine ⟨pathVert (t0 - 1) (by omega), hprev_S, ?_⟩
        ext p
        simp only [VisitDAG.mem_pre, qArbDAG, decide_eq_true_eq, Finset.mem_singleton, w, pathVert]
        have hdiv : (sibRoot l r).2.val * q ^ t0 / q = (sibRoot l r).2.val * q ^ (t0 - 1) := by
          have hpow : q ^ t0 = q ^ (t0 - 1) * q := by
            conv_lhs => rw [show t0 = (t0 - 1) + 1 by omega]
            exact pow_succ q (t0 - 1)
          rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
        constructor
        · intro hp
          rw [hdiv] at hp
          exact QArbVert.ext (by dsimp only; omega) hp.2.symm
        · rintro rfl; exact ⟨by dsimp only; omega, hdiv⟩
    rcases hw_par with ⟨p, hpS, hpre_eq⟩
    exact ⟨w, (mem_visitBoundary (qArbDAG q h) (ruleTop _) S w).mpr
      ⟨ht0_notS, (nonemptyEnabledBy_ruleTop _ _).mpr ⟨hpre_eq ▸ Finset.singleton_nonempty p,
        hpre_eq ▸ Finset.singleton_subset_iff.mpr hpS⟩⟩, hw_sub⟩
  have hvstar_B : vstar ∈ visitBoundary (qArbDAG q h) (ruleTop _) S :=
    (mem_visitBoundary (qArbDAG q h) (ruleTop _) S vstar).mpr
      ⟨fun h => by have := hno_leaf vstar h; omega,
        (nonemptyEnabledBy_ruleTop _ _).mpr ⟨⟨ancAt ⟨h - 1, by omega⟩, ((qArbDAG q h).mem_pre _ vstar).mpr
          (by simp only [qArbDAG, decide_eq_true_eq, ancAt]
              exact ⟨by omega, by rw [show h - (h - 1) = 1 by omega, pow_one]⟩)⟩,
          (enabledBy_ruleTop _ _).mp (hψ.1.2 istar histar)⟩⟩
  let emb : Option (Fin h × Fin (q - 1)) → QArbVert q h
    | none => vstar
    | some (l, r) => (hsib_wit l r).choose
  have hsub_anc_eq : ∀ (l : Fin h) (r : Fin (q - 1)) (w : QArbVert q h), inArbSubtree (sibRoot l r) w →
      ∀ (k : ℕ) (hk : k ≤ l.val), w.2.val / q ^ (w.1.val - k) = (ancAt ⟨k, by omega⟩).2.val := by
    intro l r w ⟨hle, hdiv⟩ k hk
    dsimp [sibRoot] at hle hdiv
    rw [show w.1.val - k = (w.1.val - (l.val + 1)) + (l.val + 1 - k) by omega,
      pow_add, ← Nat.div_div_eq_div_mul, hdiv,
      show l.val + 1 - k = 1 + (l.val - k) by omega, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt (sibDigit l r).isLt, Nat.add_zero]
    dsimp [ancAt]; rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ hEq
    have hnot_vstar : ∀ l r, ¬ inArbSubtree (sibRoot l r) vstar := fun l r hsub => by
      have hdiv := hsub.2; dsimp [sibRoot] at hdiv
      rw [show vstar.1.val - (l.val + 1) = h - (l.val + 1) by rw [hleaf_eq]] at hdiv
      have hmod := congrArg (· % q) hdiv
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (sibDigit l r).isLt] at hmod
      exact hsib_ne l r hmod.symm
    cases x₁ with
    | none =>
        cases x₂ with
        | none => rfl
        | some lr =>
            dsimp only [emb] at hEq
            exact absurd (hEq ▸ (hsib_wit lr.1 lr.2).choose_spec.2) (hnot_vstar lr.1 lr.2)
    | some lr₁ =>
        cases x₂ with
        | none =>
            dsimp only [emb] at hEq
            exact absurd (hEq.symm ▸ (hsib_wit lr₁.1 lr₁.2).choose_spec.2) (hnot_vstar lr₁.1 lr₁.2)
        | some lr₂ =>
            have hsub1 := (hsib_wit lr₁.1 lr₁.2).choose_spec.2
            have hsub2 := (hsib_wit lr₂.1 lr₂.2).choose_spec.2
            change (hsib_wit lr₁.1 lr₁.2).choose = (hsib_wit lr₂.1 lr₂.2).choose at hEq
            rw [hEq] at hsub1
            rcases lt_trichotomy lr₁.1.val lr₂.1.val with hlt | heq | hgt
            · exfalso
              have h1 := hsub1.2; dsimp [sibRoot] at h1
              rw [hsub_anc_eq lr₂.1 lr₂.2 _ hsub2 (lr₁.1.val + 1) (by omega)] at h1
              have hmod := congrArg (· % q) h1
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (sibDigit lr₁.1 lr₁.2).isLt] at hmod
              exact hsib_ne lr₁.1 lr₁.2 hmod.symm
            · cases lr₁ with | mk l₁ r₁ => cases lr₂ with | mk l₂ r₂ =>
              have hlEq : l₁ = l₂ := Fin.ext heq; subst hlEq
              have h1 := hsub1.2; have h2 := hsub2.2; dsimp [sibRoot] at h1 h2; rw [h1] at h2
              have hmod := congrArg (· % q) h2
              rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (sibDigit l₁ r₁).isLt,
                Nat.mod_eq_of_lt (sibDigit l₁ r₂).isLt] at hmod
              have hrEq : r₁ = r₂ := hsib_inj l₁ (Fin.ext hmod); subst hrEq; rfl
            · exfalso
              have h2 := hsub2.2; dsimp [sibRoot] at h2
              rw [hsub_anc_eq lr₁.1 lr₁.2 _ hsub1 (lr₂.1.val + 1) (by omega)] at h2
              have hmod := congrArg (· % q) h2
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (sibDigit lr₂.1 lr₂.2).isLt] at hmod
              exact hsib_ne lr₂.1 lr₂.2 hmod.symm
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) emb
    (fun x _ => by cases x <;> [exact hvstar_B; exact (hsib_wit _ _).choose_spec.1])
    (fun a _ b _ h => hemb_inj h)
  have hcard_opt : Fintype.card (Option (Fin h × Fin (q - 1))) = (q - 1) * h + 1 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; ring
  rw [Finset.card_univ, hcard_opt] at hc
  exact le_trans hc (card_visitBoundary_take_le _ _ ψ (Nat.le_of_lt histar))

/-- Complete `q`-arborescence exact topological boundary complexity (arXiv Theorem 10):
for `2 ≤ q` and `1 ≤ h`, `b_{r^(top)}(qArbDAG q h) = (q - 1) * h + 1`. -/
theorem bd22_thm10_qArb_top_exact {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) :
    boundaryComplexity (qArbDAG q h) (ruleTop (qArbDAG q h)) = (q - 1) * h + 1 :=
  le_antisymm (qArb_top_upper_bound (by omega) h) (qArb_top_lower_bound hq hh)

/-- Bottom-up linear index `0 .. 2^(h+1) - 2` of a binary arborescence vertex `(l, j)`. -/
def fig4TreeIdx (h : ℕ) (v : QArbVert 2 h) : ℕ :=
  (2 ^ (h + 1) - 2 ^ (v.1.val + 1)) + v.2.val

/-- `fig4TreeIdx h v` strictly lies below `2 ^ (h + 1) - 1`. -/
theorem fig4TreeIdx_lt (h : ℕ) (v : QArbVert 2 h) : fig4TreeIdx h v < 2 ^ (h + 1) - 1 := by
  unfold fig4TreeIdx
  have h1 : 2 ^ (v.1.val + 1) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := v.2.isLt
  have h3 : 2 ^ (v.1.val + 1) = 2 ^ v.1.val + 2 ^ v.1.val := by rw [pow_succ]; ring
  have h4 : 1 ≤ 2 ^ v.1.val := Nat.one_le_pow _ _ (by decide)
  omega

/-- Every tree edge `(parent, child)` strictly decreases `fig4TreeIdx`. -/
theorem fig4TreeIdx_child_lt (h : ℕ) {u v : QArbVert 2 h}
    (huv : (qArbDAG 2 h).edge u v = true) : fig4TreeIdx h v < fig4TreeIdx h u := by
  have hp := of_decide_eq_true huv
  unfold fig4TreeIdx
  have h1 : 2 ^ (v.1.val + 1) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (u.1.val + 1) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hvlt := v.2.isLt
  have hpow : 2 ^ (v.1.val + 1) = 2 ^ (u.1.val + 1) + 2 ^ v.1.val := by
    rw [hp.1, pow_succ, pow_succ]; ring
  omega

/-- `fig4TreeIdx h` is injective on `QArbVert 2 h`. -/
theorem fig4TreeIdx_injective (h : ℕ) : Function.Injective (fig4TreeIdx h) := by
  intro u v hEq
  have hlevel : u.1 = v.1 := by
    by_contra hne
    have hlt_ord : ∀ a b : QArbVert 2 h, a.1.val < b.1.val → fig4TreeIdx h b < fig4TreeIdx h a := fun a b hab => by
      unfold fig4TreeIdx
      have ha : 2 ^ (b.1.val + 1) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 2 ^ (a.1.val + 1) ≤ 2 ^ b.1.val := Nat.pow_le_pow_right (by decide) (by omega)
      have hc : 2 ^ (b.1.val + 1) = 2 ^ b.1.val + 2 ^ b.1.val := by rw [pow_succ]; ring
      have hd := b.2.isLt; omega
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hlt_ord u v hlt; omega
    · have := hlt_ord v u hgt; omega
  exact QArbVert.ext (congrArg Fin.val hlevel) (by
    unfold fig4TreeIdx at hEq
    have hpow : 2 ^ (h + 1) - 2 ^ (u.1.val + 1) = 2 ^ (h + 1) - 2 ^ (v.1.val + 1) := by
      rw [congrArg Fin.val hlevel]
    omega)

/-- Vertex type of BD22 FSTTCS Figure 1 / arXiv Figure 4. -/
abbrev Fig4Vert (h : ℕ) :=
  Sum (Fin (2 ^ (h + 1) - 1)) (QArbVert 2 h)

/-- Exact vertex count of `Fig4Vert h`: `Fintype.card (Fig4Vert h) = 2 ^ (h + 2) - 2`. -/
theorem card_fig4Vert (h : ℕ) : Fintype.card (Fig4Vert h) = 2 ^ (h + 2) - 2 := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have htree := card_qArbVert (q := 2) (by decide) h
  simp only [show 2 - 1 = 1 by decide, one_mul] at htree
  have hpow : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by rw [pow_succ]; ring
  have hge : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by decide)
  omega

/-- `Nat.log 2 (Fintype.card (Fig4Vert h) + 2) - 1 = h + 1`. -/
theorem log2_card_fig4Vert (h : ℕ) : Nat.log 2 (Fintype.card (Fig4Vert h) + 2) - 1 = h + 1 := by
  rw [card_fig4Vert]
  have hge : 2 ≤ 2 ^ (h + 2) := by
    have : 2 ^ 1 ≤ 2 ^ (h + 2) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
  rw [Nat.sub_add_cancel hge, Nat.log_pow (by decide)]; omega

/-- BD22 FSTTCS Figure 1 / arXiv Figure 4 DAG separating `r^(sin)` (`= 2`) from `r^(top)` (`= h + 1`). -/
def fig4SepDAG (h : ℕ) : VisitDAG (Fig4Vert h) where
  edge u v :=
    match u, v with
    | .inl i, .inl j => decide (j.val = i.val + 1)
    | .inl i, .inr t => decide (i.val = fig4TreeIdx h t)
    | .inr _, .inl _ => false
    | .inr s, .inr t => (qArbDAG 2 h).edge s t
  rank u := match u with | .inl i => i.val | .inr t => (2 ^ (h + 1) - 1) + t.1.val
  acyclic u v huv := by
    cases u <;> cases v
    · simp only [decide_eq_true_eq] at huv; dsimp only; omega
    · simp only [decide_eq_true_eq] at huv; dsimp only; have := fig4TreeIdx_lt h ‹_›; omega
    · simp at huv
    · exact Nat.add_lt_add_left ((qArbDAG 2 h).acyclic _ _ huv) _

/-- Inverse bijection from chain index `i` to its paired arborescence vertex. -/
noncomputable def fig4TreeOfIdx (h : ℕ) : Fin (2 ^ (h + 1) - 1) → QArbVert 2 h := by
  classical
  have hbij : Function.Bijective (fun t : QArbVert 2 h =>
      (⟨fig4TreeIdx h t, fig4TreeIdx_lt h t⟩ : Fin (2 ^ (h + 1) - 1))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hEq => fig4TreeIdx_injective h (congrArg Fin.val hEq), ?_⟩
    rw [Fintype.card_fin]
    have ht := card_qArbVert (q := 2) (by decide) h
    simp only [show 2 - 1 = 1 by decide, one_mul] at ht; omega
  exact Function.surjInv hbij.2

/-- Round-trip identity `fig4TreeIdx h (fig4TreeOfIdx h i) = i.val`. -/
theorem fig4TreeIdx_ofIdx (h : ℕ) (i : Fin (2 ^ (h + 1) - 1)) :
    fig4TreeIdx h (fig4TreeOfIdx h i) = i.val := by
  classical
  have hbij : Function.Bijective (fun t : QArbVert 2 h =>
      (⟨fig4TreeIdx h t, fig4TreeIdx_lt h t⟩ : Fin (2 ^ (h + 1) - 1))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hEq => fig4TreeIdx_injective h (congrArg Fin.val hEq), ?_⟩
    rw [Fintype.card_fin]
    have ht := card_qArbVert (q := 2) (by decide) h
    simp only [show 2 - 1 = 1 by decide, one_mul] at ht; omega
  exact congrArg Fin.val (Function.surjInv_eq hbij.2 i)

/-- Exact singleton boundary complexity of `fig4SepDAG h` (`h ≥ 1`): `b_{r^(sin)}(fig4SepDAG h) = 2`
(repairing the misprinted `1` in FSTTCS 2022 line 552). -/
theorem bd22_fig4_singleton_exact {h : ℕ} (hh : 1 ≤ h) :
    boundaryComplexity (fig4SepDAG h) (ruleSin (fig4SepDAG h)) = 2 := by
  set N := 2 ^ (h + 1) - 1
  have hN_ge3 : 3 ≤ N := by
    have : 2 ^ 2 ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply le_antisymm
  · have hcard_eq : Fintype.card (Fig4Vert h) = 2 * N := by
      rw [card_fig4Vert]; have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by rw [pow_succ]; ring
      omega
    have hbuild : ∀ (m : ℕ), m ≤ N → ∃ l : List (Fig4Vert h),
        IsVisitSeq (fig4SepDAG h) (ruleSin _) l ∧ l.length = 2 * m ∧
        (∀ i : Fin N, Sum.inl i ∈ l.toFinset ↔ i.val < m) ∧
        (∀ t : QArbVert 2 h, Sum.inr t ∈ l.toFinset ↔ fig4TreeIdx h t < m) ∧
        seqBoundaryComplexity (fig4SepDAG h) (ruleSin _) l ≤ 2 := by
      intro m
      induction m with
      | zero => intro _; exact ⟨[], isVisitSeq_nil _ _, rfl, fun _ => by simp, fun _ => by simp, by simp⟩
      | succ m ihm =>
          intro hm
          obtain ⟨l, hl_seq, hl_len, hl_inl, hl_inr, hl_b⟩ := ihm (by omega)
          let cm : Fig4Vert h := Sum.inl ⟨m, by omega⟩
          let tm := fig4TreeOfIdx h ⟨m, by omega⟩
          have htm_idx : fig4TreeIdx h tm = m := fig4TreeIdx_ofIdx h ⟨m, by omega⟩
          have hcm_not : cm ∉ l := fun hc => by
            have := (hl_inl ⟨m, by omega⟩).mp (List.mem_toFinset.mpr hc); dsimp only at this; omega
          have hcm_en : EnabledBy (ruleSin (fig4SepDAG h)) l.toFinset cm := by
            rw [enabledBy_ruleSin]
            by_cases hm0 : m = 0
            · left; ext p; simp only [VisitDAG.mem_pre, fig4SepDAG, Finset.notMem_empty, iff_false]
              cases p <;> simp [cm, hm0]
            · right; exact ⟨Sum.inl ⟨m - 1, by omega⟩, by rw [VisitDAG.mem_pre]; simp [fig4SepDAG, cm]; omega,
                (hl_inl ⟨m - 1, by omega⟩).mpr (by dsimp only; omega)⟩
          have hl1_seq := isVisitSeq_append_singleton hl_seq hcm_not hcm_en
          have htm_not : Sum.inr tm ∉ l ++ [cm] := fun hc => by
            rcases List.mem_append.mp hc with h1 | h2
            · have := (hl_inr tm).mp (List.mem_toFinset.mpr h1); omega
            · have hEq := List.mem_singleton.mp h2; dsimp only [cm] at hEq; cases hEq
          have hl2_seq := isVisitSeq_append_singleton hl1_seq htm_not
            ((enabledBy_ruleSin _ _).mpr
              (Or.inr ⟨cm, by rw [VisitDAG.mem_pre]; simp [fig4SepDAG, cm, htm_idx], by simp⟩))
          have hB1 : (visitBoundary (fig4SepDAG h) (ruleSin _) (l ++ [cm]).toFinset).card ≤ 2 := by
            let cap : Finset (Fig4Vert h) := if hlt : m + 1 < N then {.inr tm, .inl ⟨m + 1, hlt⟩} else {.inr tm}
            have hsub : visitBoundary (fig4SepDAG h) (ruleSin _) (l ++ [cm]).toFinset ⊆ cap := by
              intro w hw; rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin] at hw
              rcases hw with ⟨hw_not, ⟨p, hp, hpm⟩⟩
              have hpw := ((fig4SepDAG h).mem_pre p w).mp hp
              cases p with
              | inl pi =>
                  have hpi_le : pi.val ≤ m := by
                    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hpm
                    rcases hpm with h1 | h2
                    · have := (hl_inl pi).mp h1; omega
                    · dsimp only [cm] at h2; have := congrArg Fin.val (Sum.inl.inj h2); dsimp only at this; omega
                  cases w with
                  | inl wi =>
                      simp only [fig4SepDAG, decide_eq_true_eq] at hpw
                      have hwi_ge : m < wi.val := by
                        by_contra hle; push Not at hle
                        by_cases hlt : wi.val < m
                        · exact hw_not (by simp [(hl_inl wi).mpr hlt])
                        · exact hw_not (by
                            have hwiEq : wi = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
                            simp [cm, hwiEq])
                      have hlt : m + 1 < N := by omega
                      simp only [cap, hlt, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
                      right; exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
                  | inr wt =>
                      simp only [fig4SepDAG, decide_eq_true_eq] at hpw
                      have hwt_ge : m ≤ fig4TreeIdx h wt := by
                        by_contra hlt; push Not at hlt; exact hw_not (by simp [(hl_inr wt).mpr hlt])
                      have hEq : wt = tm := fig4TreeIdx_injective h (by omega)
                      subst hEq; dsimp only [cap]; split_ifs <;> simp
              | inr pt =>
                  have hpt_lt : fig4TreeIdx h pt < m := by
                    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hpm
                    rcases hpm with h1 | h2
                    · exact (hl_inr pt).mp h1
                    · dsimp only [cm] at h2; cases h2
                  cases w with
                  | inl _ => simp [fig4SepDAG] at hpw
                  | inr wt =>
                      have := fig4TreeIdx_child_lt h hpw
                      exact absurd (by simp [(hl_inr wt).mpr (by omega)]) hw_not
            exact le_trans (Finset.card_le_card hsub) (by dsimp only [cap]; split_ifs; exact Finset.card_le_two; simp)
          have hB2 : (visitBoundary (fig4SepDAG h) (ruleSin _) ((l ++ [cm]) ++ [Sum.inr tm]).toFinset).card ≤ 2 := by
            let cap : Finset (Fig4Vert h) := if hlt : m + 1 < N then {.inl ⟨m + 1, hlt⟩} else ∅
            have hsub : visitBoundary (fig4SepDAG h) (ruleSin _) ((l ++ [cm]) ++ [Sum.inr tm]).toFinset ⊆ cap := by
              intro w hw; rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin] at hw
              rcases hw with ⟨hw_not, ⟨p, hp, hpm⟩⟩
              have hpw := ((fig4SepDAG h).mem_pre p w).mp hp
              cases p with
              | inl pi =>
                  have hpi_le : pi.val ≤ m := by
                    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hpm
                    rcases hpm with (h1 | h2) | h3
                    · have := (hl_inl pi).mp h1; omega
                    · dsimp only [cm] at h2; have := congrArg Fin.val (Sum.inl.inj h2); dsimp only at this; omega
                    · cases h3
                  cases w with
                  | inl wi =>
                      simp only [fig4SepDAG, decide_eq_true_eq] at hpw
                      have hwi_ge : m < wi.val := by
                        by_contra hle; push Not at hle
                        by_cases hlt : wi.val < m
                        · exact hw_not (by simp [(hl_inl wi).mpr hlt])
                        · exact hw_not (by
                            have hwiEq : wi = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
                            simp [cm, hwiEq])
                      have hlt : m + 1 < N := by omega
                      simp only [cap, hlt, ↓reduceDIte, Finset.mem_singleton]
                      exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
                  | inr wt =>
                      simp only [fig4SepDAG, decide_eq_true_eq] at hpw
                      by_cases hlt : fig4TreeIdx h wt < m
                      · exact absurd (by simp [(hl_inr wt).mpr hlt]) hw_not
                      · have hEq : wt = tm := fig4TreeIdx_injective h (by omega)
                        exact absurd (by simp [hEq]) hw_not
              | inr pt =>
                  have hpt_le : fig4TreeIdx h pt ≤ m := by
                    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hpm
                    rcases hpm with (h1 | h2) | h3
                    · exact le_of_lt ((hl_inr pt).mp h1)
                    · dsimp only [cm] at h2; cases h2
                    · rw [Sum.inr.inj h3, htm_idx]
                  cases w with
                  | inl _ => simp [fig4SepDAG] at hpw
                  | inr wt =>
                      have := fig4TreeIdx_child_lt h hpw
                      exact absurd (by simp [(hl_inr wt).mpr (by omega)]) hw_not
            exact le_trans (Finset.card_le_card hsub) (by dsimp only [cap]; split_ifs <;> simp)
          refine ⟨(l ++ [cm]) ++ [Sum.inr tm], hl2_seq, by simp [hl_len]; omega, ?_, ?_, ?_⟩
          · intro i; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, hl_inl]
            constructor
            · rintro ((h1 | h2) | h3)
              · omega
              · dsimp only [cm] at h2; have := congrArg Fin.val (Sum.inl.inj h2); dsimp only at this; omega
              · cases h3
            · intro hlt; by_cases hltm : i.val < m
              · exact Or.inl (Or.inl hltm)
              · exact Or.inl (Or.inr (congrArg Sum.inl (Fin.ext (by dsimp only; omega))))
          · intro t; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, hl_inr]
            constructor
            · rintro ((h1 | h2) | h3)
              · omega
              · dsimp only [cm] at h2; cases h2
              · rw [Sum.inr.inj h3, htm_idx]; omega
            · intro hlt; by_cases hltm : fig4TreeIdx h t < m
              · exact Or.inl (Or.inl hltm)
              · exact Or.inr (congrArg Sum.inr (fig4TreeIdx_injective h (by omega)))
          · rw [seqBoundaryComplexity_le_iff]; intro k hk
            by_cases hk0 : k ≤ l.length
            · rw [List.append_assoc, List.take_append_of_le_length hk0]
              exact le_trans (card_visitBoundary_take_le _ _ l hk0) hl_b
            · by_cases hk1 : k = l.length + 1
              · rw [hk1, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]; exact hB1
              · have hk2 : k = ((l ++ [cm]) ++ [Sum.inr tm]).length := by simp at hk ⊢; omega
                rw [hk2, List.take_length]; exact hB2
    obtain ⟨l, hl_seq, hl_len, _, _, hl_b⟩ := hbuild N le_rfl
    exact boundaryComplexity_le ⟨hl_seq, hl_len.trans hcard_eq.symm⟩ hl_b
  · apply le_boundaryComplexity
    intro ψ hψ
    have hψ_pos : 0 < ψ.length := by
      rw [hψ.2, card_fig4Vert]
      have : 2 ^ 3 ≤ 2 ^ (h + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hfirst : ψ.get ⟨0, hψ_pos⟩ = .inl ⟨0, by omega⟩ := by
      have hstep0 := (enabledBy_ruleSin _ _).mp (hψ.1.2 0 hψ_pos)
      simp only [List.take_zero, List.toFinset_nil, Finset.notMem_empty, and_false, exists_false, or_false] at hstep0
      cases hv : ψ.get ⟨0, hψ_pos⟩ with
      | inl i =>
          by_cases hi0 : i.val = 0
          · exact congrArg Sum.inl (Fin.ext hi0)
          · exfalso; rw [hv] at hstep0
            exact Finset.notMem_empty (Sum.inl ⟨i.val - 1, by omega⟩)
              (hstep0 ▸ ((fig4SepDAG h).mem_pre _ _).mpr (by simp [fig4SepDAG]; omega))
      | inr t =>
          exfalso; rw [hv] at hstep0
          exact Finset.notMem_empty (Sum.inl ⟨fig4TreeIdx h t, fig4TreeIdx_lt h t⟩)
            (hstep0 ▸ ((fig4SepDAG h).mem_pre _ _).mpr (by simp [fig4SepDAG]))
    have htake1 : (ψ.take 1).toFinset = {.inl ⟨0, by omega⟩} := by
      cases ψ with | nil => simp at hψ_pos | cons a as => have ha : a = .inl ⟨0, by omega⟩ := hfirst; simp [ha]
    let w₁ : Fig4Vert h := .inl ⟨1, by omega⟩
    let w₂ : Fig4Vert h := .inr (fig4TreeOfIdx h ⟨0, by omega⟩)
    have hsub : ({w₁, w₂} : Finset (Fig4Vert h)) ⊆
        visitBoundary (fig4SepDAG h) (ruleSin _) (ψ.take 1).toFinset := by
      intro x hx
      rw [htake1, mem_visitBoundary, nonemptyEnabledBy_ruleSin]
      rcases Finset.mem_insert.mp hx with rfl | h2
      · exact ⟨by simp [w₁, Fin.ext_iff], ⟨.inl ⟨0, by omega⟩, by rw [VisitDAG.mem_pre]; simp [fig4SepDAG, w₁],
          Finset.mem_singleton_self _⟩⟩
      · rw [Finset.mem_singleton.mp h2]
        exact ⟨by simp [w₂], ⟨.inl ⟨0, by omega⟩, by rw [VisitDAG.mem_pre]; simp [fig4SepDAG, w₂, fig4TreeIdx_ofIdx],
          Finset.mem_singleton_self _⟩⟩
    have hne12 : w₁ ≠ w₂ := fun hc => by dsimp only [w₁, w₂] at hc; cases hc
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne12] at hc
    exact le_trans hc (card_visitBoundary_take_le _ _ ψ hψ_pos)

/-- Helper for `bd22_fig4_top_exact`: in any `r^(top)`-visit `ψ` of `fig4SepDAG h`, every chain
vertex (`Sum.inl`) appears in the first `N = 2^(h+1) - 1` positions and every tree vertex
(`Sum.inr`) appears in the remaining `N` positions. -/
theorem fig4_top_chain_before_tree (h : ℕ) {ψ : List (Fig4Vert h)}
    (hψ : IsVisit (fig4SepDAG h) (ruleTop (fig4SepDAG h)) ψ) :
    ∀ (idx : ℕ) (hidx : idx < ψ.length),
      (2 ^ (h + 1) - 1 ≤ idx → ∃ t, ψ.get ⟨idx, hidx⟩ = .inr t) ∧
      (idx < 2 ^ (h + 1) - 1 → ∃ i, ψ.get ⟨idx, hidx⟩ = .inl i) := by
  set N := 2 ^ (h + 1) - 1
  have hN_pos : 1 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  let root : QArbVert 2 h := ⟨⟨0, Nat.succ_pos h⟩, ⟨0, by simp⟩⟩
  have hchain_root : ∀ i : Fin N, (fig4SepDAG h).Reach (.inl i) (.inr root) := by
    have haux : ∀ d (k : ℕ) (_ : k + d = N - 1), (fig4SepDAG h).Reach (.inl ⟨k, by omega⟩) (.inr root) := by
      intro d
      induction d with
      | zero =>
          intro k hk; apply (fig4SepDAG h).reach_of_edge
          simp only [fig4SepDAG, decide_eq_true_eq]; unfold fig4TreeIdx; dsimp [root]; omega
      | succ d ih =>
          intro k hk
          exact (fig4SepDAG h).reach_trans ((fig4SepDAG h).reach_of_edge (by simp [fig4SepDAG])) (ih (k + 1) (by omega))
    intro i; exact haux (N - 1 - i.val) i.val (by omega)
  have hroot_tree : ∀ t : QArbVert 2 h, (fig4SepDAG h).Reach (.inr root) (.inr t) := by
    have haux : ∀ (l : ℕ) (t : QArbVert 2 h), t.1.val = l → (fig4SepDAG h).Reach (.inr root) (.inr t) := by
      intro l
      induction l with
      | zero =>
          intro t ht
          have hEq : t = root := by
            have hjlt : t.2.val < 1 := lt_of_lt_of_eq t.2.isLt (by rw [ht, pow_zero])
            exact QArbVert.ext ht (by dsimp only [root]; omega)
          rw [hEq]; exact (fig4SepDAG h).reach_refl _
      | succ l ihl =>
          intro t ht
          let par : QArbVert 2 h := ⟨⟨l, by omega⟩, ⟨t.2.val / 2, by
            have h1 : t.2.val < 2 ^ (l + 1) := lt_of_lt_of_eq t.2.isLt (by rw [ht])
            rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact h1⟩⟩
          exact (fig4SepDAG h).reach_trans (ihl par rfl)
            ((fig4SepDAG h).reach_of_edge (by simp [fig4SepDAG, qArbDAG, par, ht]))
    intro t; exact haux t.1.val t rfl
  have hord : ∀ (a b : ℕ) (ha : a < ψ.length) (hb : b < ψ.length) (i : Fin N) (t : QArbVert 2 h),
      ψ.get ⟨a, ha⟩ = .inl i → ψ.get ⟨b, hb⟩ = .inr t → a < b := by
    intro a b ha hb i t hga hgb; by_contra hge; push Not at hge
    have hmem_b : Sum.inr t ∈ (ψ.take (b + 1)).toFinset := by
      rw [List.mem_toFinset]
      have hlt : b < (ψ.take (b + 1)).length := by rw [List.length_take]; omega
      have hEq : (ψ.take (b + 1))[b]'hlt = .inr t := by rw [List.getElem_take]; exact hgb
      rw [← hEq]; exact List.getElem_mem hlt
    have hi_in := top_visitSeq_anc_subset (isVisitSeq_take hψ.1 (b + 1)) hmem_b
      ((fig4SepDAG h).reach_trans (hchain_root i) (hroot_tree t))
    obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem (List.mem_toFinset.mp hi_in)
    have hlen : (ψ.take (b + 1)).length = min (b + 1) ψ.length := List.length_take
    have hEq : ψ[j]'(by omega) = ψ[a]'ha := by rw [← List.getElem_take (h := hj), hgetj]; exact hga.symm
    have hja := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hψ.1.1)
      (a₁ := ⟨j, by omega⟩) (a₂ := ⟨a, ha⟩) hEq)
    dsimp only at hja
    have hne : a ≠ b := fun hEqab => by subst hEqab; rw [hga] at hgb; cases hgb
    omega
  have htakeN : ∀ (idx : ℕ) (hidx : idx < ψ.length), idx < N → ∃ i, ψ.get ⟨idx, hidx⟩ = .inl i := by
    intro idx hidx hlt
    cases hv : ψ.get ⟨idx, hidx⟩ with
    | inl i => exact ⟨i, rfl⟩
    | inr t =>
        exfalso
        have hinj : ∀ i : Fin N, ∃ a : Fin idx, ψ.get ⟨a.val, by omega⟩ = .inl i := fun i => by
          obtain ⟨a, ha, hget⟩ := List.getElem_of_mem (mem_of_isVisit hψ (.inl i))
          exact ⟨⟨a, hord a idx ha hidx i t hget hv⟩, hget⟩
        let f : Fin N → Fin idx := fun i => (hinj i).choose
        have hf_inj : Function.Injective f := fun i₁ i₂ hEq => by
          dsimp only [f] at hEq
          have h1 := (hinj i₁).choose_spec; have h2 := (hinj i₂).choose_spec
          have hvalEq : (hinj i₁).choose.val = (hinj i₂).choose.val := congrArg Fin.val hEq
          have hidxEq : (⟨(hinj i₁).choose.val, by omega⟩ : Fin ψ.length) =
              ⟨(hinj i₂).choose.val, by omega⟩ := Fin.ext hvalEq
          rw [hidxEq] at h1
          exact Sum.inl.inj (h1.symm.trans h2)
        have hc := Fintype.card_le_of_injective f hf_inj; simp only [Fintype.card_fin] at hc; omega
  intro idx hidx
  refine ⟨fun hge => ?_, htakeN idx hidx⟩
  cases hv : ψ.get ⟨idx, hidx⟩ with
  | inr t => exact ⟨t, rfl⟩
  | inl i =>
      exfalso
      let g : Fin (N + 1) → Fin N := fun k =>
        if hk : k.val < N then (htakeN k.val (by omega) hk).choose else i
      have hg_inj : Function.Injective g := fun a b hEq => by
        have hget : ∀ k : Fin (N + 1),
            ψ.get ⟨if k.val < N then k.val else idx, by split_ifs <;> omega⟩ = .inl (g k) := fun k => by
          dsimp only [g]; split_ifs with hk
          · exact (htakeN k.val (by omega) hk).choose_spec
          · exact hv
        have hpos := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hψ.1.1)
          (a₁ := ⟨if a.val < N then a.val else idx, by split_ifs <;> omega⟩)
          (a₂ := ⟨if b.val < N then b.val else idx, by split_ifs <;> omega⟩)
          ((hget a).trans (by rw [hEq]; exact (hget b).symm)))
        dsimp at hpos; split_ifs at hpos <;> (apply Fin.ext; omega)
      have hc := Fintype.card_le_of_injective g hg_inj; simp only [Fintype.card_fin] at hc; omega

/-- Exact topological boundary complexity of `fig4SepDAG h` (`h ≥ 1`):
`b_{r^(top)}(fig4SepDAG h) = h + 1` (exponential separation from `b_{r^(sin)} = 2`). -/
theorem bd22_fig4_top_exact {h : ℕ} (hh : 1 ≤ h) :
    boundaryComplexity (fig4SepDAG h) (ruleTop (fig4SepDAG h)) = h + 1 := by
  let N := 2 ^ (h + 1) - 1
  have hN_pos : 1 ≤ N := by
    have : 2 ^ 2 ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega); dsimp [N]; omega
  apply le_antisymm
  · obtain ⟨φ, hφ_vis, hφ_eq⟩ := exists_optimal_visit (qArbDAG 2 h) (ruleTop _)
    have hφ_b : seqBoundaryComplexity (qArbDAG 2 h) (ruleTop _) φ ≤ h + 1 := by
      rw [hφ_eq, bd22_thm10_qArb_top_exact (q := 2) (by decide) hh]; omega
    let chain : List (Fig4Vert h) := (List.finRange N).map Sum.inl
    have hchain_seq : IsVisitSeq (fig4SepDAG h) (ruleTop _) chain := by
      refine ⟨(List.nodup_finRange N).map Sum.inl_injective, fun i hi => ?_⟩
      have hiN : i < N := by simpa [chain] using hi
      have hget : chain.get ⟨i, hi⟩ = .inl ⟨i, hiN⟩ := by simp [chain]
      rw [hget, enabledBy_ruleTop]; intro p hp; rw [VisitDAG.mem_pre] at hp
      cases p with
      | inr _ => simp [fig4SepDAG] at hp
      | inl pi =>
          simp only [fig4SepDAG, decide_eq_true_eq] at hp
          dsimp only [chain]; rw [List.mem_toFinset, ← List.map_take]
          refine List.mem_map_of_mem ?_
          have hlt' : pi.val < ((List.finRange N).take i).length := by
            rw [List.length_take, List.length_finRange]; omega
          have hEq : ((List.finRange N).take i)[pi.val]'hlt' = pi := by
            simp [List.getElem_take, List.getElem_finRange]
          rw [← hEq]; exact List.getElem_mem hlt'
    let φR : List (Fig4Vert h) := φ.map Sum.inr
    have hfull_seq : IsVisitSeq (fig4SepDAG h) (ruleTop _) (chain ++ φR) := by
      rw [isVisitSeq_append_iff]
      refine ⟨hchain_seq, hφ_vis.1.1.map Sum.inr_injective, ?_, ?_⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases List.mem_map.mp (List.mem_toFinset.mp hx1) with ⟨_, _, rfl⟩
        rcases List.mem_map.mp (List.mem_toFinset.mp hx2) with ⟨_, _, hEq⟩
        cases hEq
      · intro i hi
        have hi' : i < φ.length := by simpa [φR] using hi
        have hget : φR.get ⟨i, hi⟩ = .inr (φ.get ⟨i, hi'⟩) := by simp [φR]
        rw [hget, enabledBy_ruleTop]
        have hstep := (enabledBy_ruleTop _ _).mp (hφ_vis.1.2 i hi')
        intro p hp; rw [VisitDAG.mem_pre] at hp
        cases p with
        | inl pi => exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_finRange pi)))
        | inr pt =>
            have hpt := hstep (((qArbDAG 2 h).mem_pre pt _).mpr hp)
            refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
            dsimp only [φR]; rw [← List.map_take]; exact List.mem_map_of_mem (List.mem_toFinset.mp hpt)
    have hfull_len : (chain ++ φR).length = Fintype.card (Fig4Vert h) := by
      simp only [List.length_append, chain, φR, List.length_map, List.length_finRange, hφ_vis.2,
        Fintype.card_sum, Fintype.card_fin, N]
    apply boundaryComplexity_le ⟨hfull_seq, hfull_len⟩
    rw [seqBoundaryComplexity_le_iff]; intro k hk
    by_cases hk1 : k ≤ chain.length
    · rw [List.take_append_of_le_length hk1]
      have hkN : k ≤ N := by simpa [chain] using hk1
      by_cases hlt : k < N
      · have hsub : visitBoundary (fig4SepDAG h) (ruleTop _) (chain.take k).toFinset ⊆ {.inl ⟨k, hlt⟩} := by
          intro w hw; rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop] at hw
          cases w with
          | inl wi =>
              have hwi_ge : k ≤ wi.val := by
                by_contra hlti; push Not at hlti; apply hw.1
                dsimp only [chain]; rw [List.mem_toFinset, ← List.map_take]
                refine List.mem_map_of_mem ?_
                have hlt' : wi.val < ((List.finRange N).take k).length := by
                  rw [List.length_take, List.length_finRange]; omega
                have hEq : ((List.finRange N).take k)[wi.val]'hlt' = wi := by
                  simp [List.getElem_take, List.getElem_finRange]
                rw [← hEq]; exact List.getElem_mem hlt'
              obtain ⟨p, hp⟩ := hw.2.1; have hpm := hw.2.2 hp; rw [VisitDAG.mem_pre] at hp
              cases p with
              | inr _ => simp [fig4SepDAG] at hp
              | inl pi =>
                  simp only [fig4SepDAG, decide_eq_true_eq] at hp
                  dsimp only [chain] at hpm; rw [List.mem_toFinset, ← List.map_take] at hpm
                  rcases List.mem_map.mp hpm with ⟨pj, hpj, hEq⟩
                  have hpi_eq := Sum.inl.inj hEq; subst hpi_eq
                  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpj
                  have hlen : ((List.finRange N).take k).length = min k N := by simp
                  rw [List.getElem_take, List.getElem_finRange] at hget
                  have hget' : pj.val = idx := by simpa using congrArg Fin.val hget.symm
                  exact Finset.mem_singleton.mpr (congrArg Sum.inl (Fin.ext (by dsimp only; omega)))
          | inr wt =>
              exfalso
              by_cases hroot : wt.1.val = 0
              · have hidx_eq : fig4TreeIdx h wt = N - 1 := by
                  unfold fig4TreeIdx
                  have hpow : 2 ^ (wt.1.val + 1) = 2 := by rw [hroot]; rfl
                  have hlt1 : wt.2.val < 1 := lt_of_lt_of_eq wt.2.isLt (by rw [hroot, pow_zero])
                  dsimp [N]; omega
                have hmem := hw.2.2 (((fig4SepDAG h).mem_pre (.inl ⟨N - 1, by omega⟩) (.inr wt)).mpr
                  (by simp [fig4SepDAG, hidx_eq]))
                dsimp only [chain] at hmem; rw [List.mem_toFinset, ← List.map_take] at hmem
                rcases List.mem_map.mp hmem with ⟨pj, hpj, hEq⟩
                have hval := congrArg Fin.val (Sum.inl.inj hEq)
                dsimp only at hval
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpj
                have hlen : ((List.finRange N).take k).length = min k N := by simp
                rw [List.getElem_take, List.getElem_finRange] at hget
                have hget' : pj.val = idx := by simpa using congrArg Fin.val hget.symm
                omega
              · let par : QArbVert 2 h := ⟨⟨wt.1.val - 1, by omega⟩, ⟨wt.2.val / 2, by
                  have h1 := wt.2.isLt; rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
                  rw [show wt.1.val - 1 + 1 = wt.1.val by omega]; exact h1⟩⟩
                have hmem := hw.2.2 (((fig4SepDAG h).mem_pre (.inr par) (.inr wt)).mpr
                  (by simp [fig4SepDAG, qArbDAG, par]; omega))
                dsimp only [chain] at hmem; rw [List.mem_toFinset, ← List.map_take] at hmem
                rcases List.mem_map.mp hmem with ⟨_, _, hEq⟩; cases hEq
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · let root : QArbVert 2 h := ⟨⟨0, Nat.succ_pos h⟩, ⟨0, by simp⟩⟩
        have hsub : visitBoundary (fig4SepDAG h) (ruleTop _) (chain.take k).toFinset ⊆ {.inr root} := by
          intro w hw; rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop] at hw
          rw [List.take_of_length_le (by simp [chain]; omega)] at hw
          cases w with
          | inl wi => exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_finRange wi))) hw.1
          | inr wt =>
              by_cases hwt0 : wt.1.val = 0
              · have hEq : wt = root := by
                  have hlt1 : wt.2.val < 1 := lt_of_lt_of_eq wt.2.isLt (by rw [hwt0, pow_zero])
                  exact QArbVert.ext hwt0 (by dsimp only [root]; omega)
                exact Finset.mem_singleton.mpr (congrArg Sum.inr hEq)
              · exfalso
                let par : QArbVert 2 h := ⟨⟨wt.1.val - 1, by omega⟩, ⟨wt.2.val / 2, by
                  have h1 := wt.2.isLt; rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
                  rw [show wt.1.val - 1 + 1 = wt.1.val by omega]; exact h1⟩⟩
                have hmem := hw.2.2 (((fig4SepDAG h).mem_pre (.inr par) (.inr wt)).mpr
                  (by simp [fig4SepDAG, qArbDAG, par]; omega))
                rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨_, _, hEq⟩; cases hEq
        exact le_trans (Finset.card_le_card hsub) (by simp)
    · push Not at hk1
      let j := k - chain.length
      have hjle : j ≤ φ.length := by simp only [List.length_append, φR, List.length_map] at hk; omega
      rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hk1)]
      have hsub : visitBoundary (fig4SepDAG h) (ruleTop _) (chain ++ φR.take j).toFinset ⊆
          (visitBoundary (qArbDAG 2 h) (ruleTop _) (φ.take j).toFinset).image Sum.inr := by
        intro w hw; rw [mem_visitBoundary, List.toFinset_append, nonemptyEnabledBy_ruleTop] at hw
        cases w with
        | inl wi =>
            exact absurd (Finset.mem_union_left _
              (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_finRange wi)))) hw.1
        | inr wt =>
            have hwt_not : wt ∉ (φ.take j).toFinset := fun hm => hw.1 (Finset.mem_union_right _ (by
              dsimp only [φR]; rw [List.mem_toFinset, ← List.map_take]
              exact List.mem_map_of_mem (List.mem_toFinset.mp hm)))
            have hroot_in : (⟨⟨0, Nat.succ_pos h⟩, ⟨0, by simp⟩⟩ : QArbVert 2 h) ∈ (φ.take j).toFinset := by
              have hφ_pos : 0 < φ.length := by omega
              have h0 := (enabledBy_ruleTop _ _).mp (hφ_vis.1.2 0 hφ_pos)
              simp only [List.take_zero, List.toFinset_nil] at h0
              have h0_eq : φ.get ⟨0, hφ_pos⟩ = ⟨⟨0, Nat.succ_pos h⟩, ⟨0, by simp⟩⟩ := by
                cases hv : φ.get ⟨0, hφ_pos⟩ with | mk lv jv =>
                by_cases hlv0 : lv.val = 0
                · have hlv' : lv = ⟨0, Nat.succ_pos h⟩ := Fin.ext hlv0; subst hlv'; congr 1
                  have := jv.isLt; simp at this; exact Fin.ext (by omega)
                · exfalso; rw [hv] at h0
                  let par : QArbVert 2 h := ⟨⟨lv.val - 1, by omega⟩, ⟨jv.val / 2, by
                    have h1 := jv.isLt; rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
                    rw [show lv.val - 1 + 1 = lv.val by omega]; exact h1⟩⟩
                  exact Finset.notMem_empty par (h0 (((qArbDAG 2 h).mem_pre par _).mpr (by simp [qArbDAG, par]; omega)))
              have hlt0 : 0 < (φ.take j).length := by rw [List.length_take]; omega
              have hEq : (φ.take j)[0]'hlt0 = ⟨⟨0, Nat.succ_pos h⟩, ⟨0, by simp⟩⟩ := by
                rw [List.getElem_take]; exact h0_eq
              rw [List.mem_toFinset, ← hEq]; exact List.getElem_mem hlt0
            have hwt_pos : 0 < wt.1.val := by
              by_contra h0
              have hwt0 : wt.1.val = 0 := by omega
              have hlt1 : wt.2.val < 1 := lt_of_lt_of_eq wt.2.isLt (by rw [hwt0, pow_zero])
              have hwtEq : wt = ⟨⟨0, Nat.succ_pos h⟩, ⟨0, by simp⟩⟩ := QArbVert.ext hwt0 (by dsimp only; omega)
              exact hwt_not (hwtEq ▸ hroot_in)
            refine Finset.mem_image.mpr ⟨wt, ?_, rfl⟩
            rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop]
            refine ⟨hwt_not, ?_, ?_⟩
            · let par : QArbVert 2 h := ⟨⟨wt.1.val - 1, by omega⟩, ⟨wt.2.val / 2, by
                have h1 := wt.2.isLt; rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
                rw [show wt.1.val - 1 + 1 = wt.1.val by omega]; exact h1⟩⟩
              exact ⟨par, ((qArbDAG 2 h).mem_pre par wt).mpr (by simp [qArbDAG, par]; omega)⟩
            · intro p hp
              have hp1 := hw.2.2 (((fig4SepDAG h).mem_pre (.inr p) (.inr wt)).mpr (((qArbDAG 2 h).mem_pre p wt).mp hp))
              rcases Finset.mem_union.mp hp1 with h1 | h2
              · rcases List.mem_map.mp (List.mem_toFinset.mp h1) with ⟨_, _, hEq⟩; cases hEq
              · dsimp only [φR] at h2; rw [← List.map_take] at h2
                rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨q, hq, hEq⟩
                exact Sum.inr.inj hEq ▸ List.mem_toFinset.mpr hq
      exact le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
        (le_trans (card_visitBoundary_take_le _ _ φ hjle) hφ_b)
  · apply le_boundaryComplexity
    intro ψ hψ
    have hdrop_inr := fig4_top_chain_before_tree h hψ
    let φ : List (QArbVert 2 h) := (ψ.drop N).filterMap fun x => match x with | .inl _ => none | .inr t => some t
    have hψ_len : ψ.length = 2 * N := by
      rw [hψ.2, card_fig4Vert]; have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by rw [pow_succ]; ring
      dsimp [N]; omega
    have hdrop_map : ψ.drop N = φ.map Sum.inr := by
      have haux : ∀ l : List (Fig4Vert h), (∀ x ∈ l, ∃ t, x = .inr t) →
          l = (l.filterMap fun x => match x with | .inl _ => none | .inr t => some t).map Sum.inr := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a as ih =>
            intro hall; obtain ⟨t, rfl⟩ := hall a (List.mem_cons_self ..)
            simp only [List.filterMap_cons, List.map_cons]; congr 1
            exact ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
      apply haux; intro x hx
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
      have hj_len : (ψ.drop N).length = ψ.length - N := List.length_drop
      obtain ⟨t, ht⟩ := (hdrop_inr (N + j) (by omega)).1 (Nat.le_add_right N j)
      have hEq : ψ.get ⟨N + j, by omega⟩ = x := by
        change ψ[N + j]'(by omega) = x; rw [← List.getElem_drop (h := hj), hget]
      exact ⟨t, hEq.symm.trans ht⟩
    have hφ_vis : IsVisit (qArbDAG 2 h) (ruleTop _) φ := by
      have hnd_φ : φ.Nodup := by
        have hdrop_nd : (ψ.drop N).Nodup := hψ.1.1.sublist (List.drop_sublist N ψ)
        rw [hdrop_map] at hdrop_nd
        exact List.Nodup.of_map Sum.inr hdrop_nd
      have hlen_φ : φ.length = Fintype.card (QArbVert 2 h) := by
        have h1 : (ψ.drop N).length = φ.length := by rw [hdrop_map, List.length_map]
        rw [List.length_drop, hψ_len] at h1
        have ht := card_qArbVert (q := 2) (by decide) h; simp only [show 2 - 1 = 1 by decide, one_mul] at ht
        dsimp [N] at h1; omega
      refine ⟨⟨hnd_φ, fun j hj => ?_⟩, hlen_φ⟩
      rw [enabledBy_ruleTop]
      have hgt : N + j < ψ.length := by
        have h1 : (ψ.drop N).length = φ.length := by rw [hdrop_map, List.length_map]
        rw [List.length_drop] at h1; omega
      have hstep := (enabledBy_ruleTop _ _).mp (hψ.1.2 (N + j) hgt)
      have hget_ψ : ψ.get ⟨N + j, hgt⟩ = .inr (φ.get ⟨j, hj⟩) := by
        change ψ[N + j]'hgt = _
        rw [← List.getElem_drop (i := N) (j := j) (h := by rw [hdrop_map, List.length_map]; exact hj)]
        simp only [hdrop_map, List.getElem_map]; rfl
      rw [hget_ψ] at hstep
      intro p hp
      have hpm := hstep (((fig4SepDAG h).mem_pre (.inr p) (.inr _)).mpr (((qArbDAG 2 h).mem_pre p _).mp hp))
      have htk_sp : ψ.take (N + j) = ψ.take N ++ (φ.take j).map Sum.inr := by
        conv_lhs => rw [← List.take_append_drop N ψ, hdrop_map]
        rw [List.take_append, List.take_of_length_le (by rw [List.length_take]; omega),
          List.length_take, Nat.min_eq_left (by omega), Nat.add_sub_cancel_left, ← List.map_take]
      rw [htk_sp, List.toFinset_append] at hpm
      rcases Finset.mem_union.mp hpm with h1 | h2
      · exfalso; obtain ⟨a, ha, hgeta⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
        have hlen : (ψ.take N).length = min N ψ.length := List.length_take
        obtain ⟨i, hi⟩ := (hdrop_inr a (by omega)).2 (by omega)
        have hEq : ψ.get ⟨a, by omega⟩ = .inr p := (List.getElem_take (h := ha)).symm.trans hgeta
        rw [hi] at hEq; cases hEq
      · rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨q, hq, hEq⟩
        exact Sum.inr.inj hEq ▸ List.mem_toFinset.mpr hq
    have hlb : h + 1 ≤ seqBoundaryComplexity (qArbDAG 2 h) (ruleTop _) φ := by
      have := qArb_top_lower_bound (q := 2) (h := h) (by decide) hh
      have := boundaryComplexity_le_seq hφ_vis; omega
    have hcomp : seqBoundaryComplexity (qArbDAG 2 h) (ruleTop _) φ ≤
        seqBoundaryComplexity (fig4SepDAG h) (ruleTop _) ψ := by
      rw [seqBoundaryComplexity_le_iff]; intro j hj
      have hle_len : N + j ≤ ψ.length := by
        have h1 : (ψ.drop N).length = φ.length := by rw [hdrop_map, List.length_map]
        rw [List.length_drop] at h1; omega
      have htk_sp : ψ.take (N + j) = ψ.take N ++ (φ.take j).map Sum.inr := by
        conv_lhs => rw [← List.take_append_drop N ψ, hdrop_map]
        rw [List.take_append, List.take_of_length_le (by rw [List.length_take]; omega),
          List.length_take, Nat.min_eq_left (by omega), Nat.add_sub_cancel_left, ← List.map_take]
      have hall_inl : ∀ i : Fin N, Sum.inl i ∈ (ψ.take N).toFinset := fun i => by
        obtain ⟨a, ha, hgeta⟩ := List.getElem_of_mem (mem_of_isVisit hψ (.inl i))
        have halt : a < N := by
          by_contra hge; push Not at hge
          obtain ⟨t, ht⟩ := (hdrop_inr a ha).1 hge
          have : ψ.get ⟨a, ha⟩ = .inl i := hgeta
          rw [this] at ht; cases ht
        rw [List.mem_toFinset]
        have hlt' : a < (ψ.take N).length := by rw [List.length_take]; omega
        have hEq : (ψ.take N)[a]'hlt' = .inl i := by rw [List.getElem_take]; exact hgeta
        rw [← hEq]; exact List.getElem_mem hlt'
      have hsub : (visitBoundary (qArbDAG 2 h) (ruleTop _) (φ.take j).toFinset).image Sum.inr ⊆
          visitBoundary (fig4SepDAG h) (ruleTop _) (ψ.take (N + j)).toFinset := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨t, htB, rfl⟩
        rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop] at htB ⊢
        rw [htk_sp, List.toFinset_append]
        refine ⟨?_, ?_, ?_⟩
        · intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
          · obtain ⟨a, ha, hgeta⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
            have hlen : (ψ.take N).length = min N ψ.length := List.length_take
            obtain ⟨i, hi⟩ := (hdrop_inr a (by omega)).2 (by omega)
            have hEq : ψ.get ⟨a, by omega⟩ = .inr t := (List.getElem_take (h := ha)).symm.trans hgeta
            rw [hi] at hEq; cases hEq
          · rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨q, hq, hEq⟩
            exact htB.1 (Sum.inr.inj hEq ▸ List.mem_toFinset.mpr hq)
        · obtain ⟨p, hp⟩ := htB.2.1
          exact ⟨.inr p, ((fig4SepDAG h).mem_pre (.inr p) (.inr t)).mpr (((qArbDAG 2 h).mem_pre p t).mp hp)⟩
        · intro p hp; rw [VisitDAG.mem_pre] at hp
          cases p with
          | inl pi => exact Finset.mem_union_left _ (hall_inl pi)
          | inr pt =>
              exact Finset.mem_union_right _ (List.mem_toFinset.mpr
                (List.mem_map_of_mem (List.mem_toFinset.mp (htB.2.2 (((qArbDAG 2 h).mem_pre pt t).mpr hp)))))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Sum.inr_injective] at hc
      exact le_trans hc (card_visitBoundary_take_le _ _ ψ hle_len)
    exact le_trans hlb hcomp

/-! ## Section 4: Concrete Counterexample Controls for Excluded Edge Cases -/

/-- Pure-`ℚ` refutation of BD22 Theorem 10's published constant (`c = 4*sqrt(2) + 1 < 7`, and in
fact EVERY `c ≤ 13`) under the corrected Case 2.2.b recurrence `2*γ + 1/γ + 1 + c/√2 ≤ c`:
for every rational `γ > 0` and every `c ≤ 13`, the corrected recurrence fails. -/
theorem bd22_ctrl_E1_c13_fails (γ c : ℚ) (hγ : 0 < γ) (hc : c ≤ 13) :
    ¬ (2 * γ + 1 / γ + 1 ≤ c ∧ c ^ 2 ≤ 2 * (c - (2 * γ + 1 / γ + 1)) ^ 2) := by
  rintro ⟨hle, hsq⟩
  set s : ℚ := 2 * γ + 1 / γ
  have hs_pos : 0 < s := by positivity
  have hs_sq : 8 ≤ s ^ 2 := by
    have h1 : 0 ≤ (2 * γ - 1 / γ) ^ 2 := sq_nonneg _
    have h2 : (2 * γ + 1 / γ) ^ 2 - (2 * γ - 1 / γ) ^ 2 = 8 := by field_simp; ring
    linarith
  have hs_gt : (282 : ℚ) / 100 < s := by nlinarith
  nlinarith

/-- Pure-`ℚ` refutation of `c = 14` if Case 2.2.b incurs an extra `+1` peeling penalty (`+2`
instead of `+1`): for every rational `γ > 0`, `c = 14` fails `2*γ + 1/γ + 2 + c/√2 ≤ c`. -/
theorem bd22_ctrl_P2_1_extra_peel_breaks_c14 (γ : ℚ) (hγ : 0 < γ) :
    ¬ (2 * γ + 1 / γ + 2 ≤ 14 ∧ (14 : ℚ) ^ 2 ≤ 2 * (14 - (2 * γ + 1 / γ + 2)) ^ 2) := by
  rintro ⟨hle, hsq⟩
  set s : ℚ := 2 * γ + 1 / γ
  have hs_pos : 0 < s := by positivity
  have hs_sq : 8 ≤ s ^ 2 := by
    have h1 : 0 ≤ (2 * γ - 1 / γ) ^ 2 := sq_nonneg _
    have h2 : (2 * γ + 1 / γ) ^ 2 - (2 * γ - 1 / γ) ^ 2 = 8 := by field_simp; ring
    linarith
  nlinarith

/-- Star DAG `K_{1, d}` on `Fin (d + 1)`: vertex `0` has directed edges to `1, ..., d`. -/
def starDAG (d : ℕ) : VisitDAG (Fin (d + 1)) where
  edge u v := decide (u.val = 0 ∧ 0 < v.val)
  rank v := v.val
  acyclic u v h := by have hp := of_decide_eq_true h; omega

/-- Counterexample control: on `starDAG d` (`K_{1, d}`, `d ≥ 1`), `b_{r^(sin)}(starDAG d) = d`,
whereas the peeled sub-DAG on the `d` leaves has `b_{r^(sin)} = 0 < d`, refuting root peeling
in Case 2.2.a. -/
theorem bd22_ctrl_P2_1_star_peeling_fails {d : ℕ} (hd : 1 ≤ d) :
    boundaryComplexity (starDAG d) (ruleSin (starDAG d)) = d ∧
      boundaryComplexity ((starDAG d).induce (Finset.univ.filter fun v : Fin (d + 1) => 0 < v.val))
        (ruleSin _) = 0 := by
  constructor
  · apply le_antisymm
    · obtain ⟨ψ, hψ⟩ := exists_top_visit (starDAG d)
      apply boundaryComplexity_le (isVisit_of_top (ruleSin (starDAG d)) hψ)
      rw [seqBoundaryComplexity_le_iff]; intro i _
      have hsub : visitBoundary (starDAG d) (ruleSin _) (ψ.take i).toFinset ⊆
          Finset.univ.erase ⟨0, Nat.succ_pos d⟩ := by
        intro w hw; rw [mem_visitBoundary, nonemptyEnabledBy_ruleSin] at hw
        rcases hw.2 with ⟨p, hp, _⟩; rw [VisitDAG.mem_pre] at hp; simp only [starDAG, decide_eq_true_eq] at hp
        exact Finset.mem_erase.mpr
          ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ w⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc; omega
    · apply le_boundaryComplexity; intro ψ hψ
      have hpos : 0 < ψ.length := by rw [hψ.2, Fintype.card_fin]; omega
      have h0 : ψ.get ⟨0, hpos⟩ = ⟨0, Nat.succ_pos d⟩ := by
        have hs0 := (enabledBy_ruleSin _ _).mp (hψ.1.2 0 hpos)
        simp only [List.take_zero, List.toFinset_nil, Finset.notMem_empty, and_false, exists_false, or_false] at hs0
        by_contra hne
        exact Finset.notMem_empty (⟨0, Nat.succ_pos d⟩ : Fin (d + 1))
          (hs0 ▸ ((starDAG d).mem_pre _ _).mpr (by
            simp only [starDAG, decide_eq_true_eq]
            exact ⟨trivial, Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))⟩))
      have htk1 : (ψ.take 1).toFinset = {⟨0, Nat.succ_pos d⟩} := by
        cases ψ with | nil => simp at hpos | cons a as => have ha : a = ⟨0, Nat.succ_pos d⟩ := h0; simp [ha]
      have hB1 : visitBoundary (starDAG d) (ruleSin _) (ψ.take 1).toFinset =
          Finset.univ.erase ⟨0, Nat.succ_pos d⟩ := by
        ext w; rw [htk1, mem_visitBoundary, nonemptyEnabledBy_ruleSin, Finset.mem_erase]
        simp only [Finset.mem_singleton, Finset.mem_univ, and_true, exists_eq_right,
          VisitDAG.mem_pre, starDAG, decide_eq_true_eq, true_and]
        exact ⟨fun ⟨hne, _⟩ => hne, fun hne => ⟨hne, Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))⟩⟩
      have hcard : (visitBoundary (starDAG d) (ruleSin _) (ψ.take 1).toFinset).card = d := by
        rw [hB1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      exact le_trans (le_of_eq hcard.symm) (card_visitBoundary_take_le _ _ ψ hpos)
  · apply boundaryComplexity_eq_zero_of_maxOutDeg_zero
    rw [VisitDAG.maxOutDeg_eq_zero_iff]; intro u v
    simp only [VisitDAG.induce_edge, starDAG, decide_eq_false_iff_not, not_and]
    intro hu0; have := (Finset.mem_filter.mp u.2).2; omega

/-- 3-vertex merging in-tree (`0 → 2`, `1 → 2`): has `maxOutDeg = 1` and `maxInDeg = 2` (NOT a
disjoint collection of chains), while still satisfying `b_{r^(top)} = 1`. -/
def mergeInTree3 : VisitDAG (Fin 3) where
  edge u v := decide (u.val < 2 ∧ v.val = 2)
  rank v := v.val
  acyclic u v h := by have hp := of_decide_eq_true h; omega

/-- Counterexample control: `mergeInTree3` has `maxOutDeg = 1`, `maxInDeg = 2` (merging in-tree,
not disjoint chains), and exact `b_{r^(top)}(mergeInTree3) = 1`. -/
theorem bd22_ctrl_E3_mergeInTree3 :
    mergeInTree3.maxOutDeg = 1 ∧ mergeInTree3.maxInDeg = 2 ∧
      boundaryComplexity mergeInTree3 (ruleTop mergeInTree3) = 1 := by
  have hdeg : mergeInTree3.maxOutDeg = 1 := by
    apply le_antisymm
    · unfold VisitDAG.maxOutDeg; rw [Finset.sup_le_iff]; intro v _
      have hsub : mergeInTree3.suc v ⊆ {⟨2, by decide⟩} := fun w hw => by
        rw [VisitDAG.mem_suc] at hw; simp only [mergeInTree3, decide_eq_true_eq] at hw
        exact Finset.mem_singleton.mpr (Fin.ext hw.2)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · exact le_trans (Finset.card_pos.mpr ⟨⟨2, by decide⟩, by rw [VisitDAG.mem_suc]; simp [mergeInTree3]⟩)
        (mergeInTree3.card_suc_le_maxOutDeg ⟨0, by decide⟩)
  have hindeg : mergeInTree3.maxInDeg = 2 := by
    apply le_antisymm
    · unfold VisitDAG.maxInDeg; rw [Finset.sup_le_iff]; intro v _
      have hsub : mergeInTree3.pre v ⊆ {⟨0, by decide⟩, ⟨1, by decide⟩} := fun u hu => by
        rw [VisitDAG.mem_pre] at hu; simp only [mergeInTree3, decide_eq_true_eq] at hu
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases (show u.val = 0 ∨ u.val = 1 by omega) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    · have h2 : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 3)) ⊆ mergeInTree3.pre ⟨2, by decide⟩ := by
        intro u hu; rw [VisitDAG.mem_pre]; simp only [mergeInTree3, decide_eq_true_eq]
        rcases Finset.mem_insert.mp hu with rfl | h1
        · exact ⟨by decide, trivial⟩
        · rw [Finset.mem_singleton.mp h1]; exact ⟨by decide, trivial⟩
      have hc := Finset.card_le_card h2; rw [Finset.card_pair (by decide)] at hc
      exact le_trans hc (mergeInTree3.card_pre_le_maxInDeg ⟨2, by decide⟩)
  exact ⟨hdeg, hindeg, bd22_thm12b_top_deg1_exact hdeg⟩

/-- Counterexample control: `fig4SepDAG 1` (`6` vertices) explicitly satisfies
`b_{r^(sin)}(fig4SepDAG 1) = 2 ≠ 1` and `b_{r^(top)}(fig4SepDAG 1) = 2`. -/
theorem bd22_ctrl_E9_fig4_h1 :
    Fintype.card (Fig4Vert 1) = 6 ∧
      boundaryComplexity (fig4SepDAG 1) (ruleSin (fig4SepDAG 1)) = 2 ∧
      boundaryComplexity (fig4SepDAG 1) (ruleSin (fig4SepDAG 1)) ≠ 1 ∧
      boundaryComplexity (fig4SepDAG 1) (ruleTop (fig4SepDAG 1)) = 2 := by
  have h1 := card_fig4Vert 1
  have h2 := bd22_fig4_singleton_exact (h := 1) le_rfl
  have h3 := bd22_fig4_top_exact (h := 1) le_rfl
  exact ⟨by simp [h1], h2, by omega, h3⟩

end PNP.BD22UniversalBoundaryBoundsCore
