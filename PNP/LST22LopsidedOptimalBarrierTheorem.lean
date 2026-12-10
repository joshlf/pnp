/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LST22TreebiasDirichletCore
import PNP.LST22UPTAndIMMLopsidedCore
import PNP.LST22DyadicTightnessAndIMMLem7Core
import PNP.BDS22RelativeRankBarrierCore
import PNP.HeytingFPBinaryBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lopsided Set-Multilinear Optimal Depth-3 Bound and Higher-Depth Barrier (LST '22)

Complete formalization of Sections 4 and 5 of Nutan Limaye, Srikanth Srinivasan, and Sébastien
Tavenas (*On the Partial Derivative Method Applied to Lopsided Set-Multilinear Polynomials*,
*CCC 2022*, LIPIcs Vol. 234, Art. 32, `https://doi.org/10.4230/LIPIcs.CCC.2022.32`; full
ECCC Report TR22-090, `https://eccc.weizmann.ac.il/report/2022/090/`), together with exact
repairs of the paper's threshold edge cases and physical clocked `BinaryMachine` (`Type 0`)
witnesses:

1. **Structural Treebias Algebra (`Section 1`, `Lemmas 18–22`):**
   - `lst22_lemma18_grouping_paste` (arbitrary subtree substitution `Δ₁ + Δ₂` and
     sign-monochromatic leaf-splicing preserving depth when `1 ≤ T'.depth`),
   - `lst22_lemma19_preprocessing` (single-pass sign-monochromatic grouping with at most two
     blocks of `|∑ B| < 1 / 2`),
   - `lst22_lemma20_balanced_tree` (`‖W‖₁ ≤ L`, `|Sum W| ≤ 1` → depth-`Δ` tree with
     `Nodebias ≤ 5 · L^{1/Δ}`, plus pure-`ℚ` `5 · B` specialization for `L ≤ B ^ Δ`),
   - `lst22_lemma21_pasting` (common-root tree pasting),
   - `lst22_lemma22_balancing` (minimal balancing extension `W₁ ⊆ W₂ ⊆ W` with
     `‖W₂ \ W₁‖₁ ≤ |Sum W₁| + 1` and `|Sum W₂|, |Sum (W \ W₂)| ≤ 1`).
2. **Tight Depth-3 Upper Bound (`Section 2`, `Theorem 23` & `Lemma 24`):**
   - Exact depth-3 upper bound `Nodebias_3(W) ≤ 65536 · d^{1/4}` (`lst22_theorem23_depth3_nodebias_ub`)
     via `Lemma 24` (`d < 8 · (t - 1)^2 → 4 / (t - 1) < 12 / √d` via `128 < 144`) and
     two-phase greedy decomposition + halving recurrence.
3. **Companion Lower-Bound & Higher-Depth Module (`PNP.LST22HigherDepthBarrierCore`):**
   - Matching depth-3 lower bound `Proposition 25` (`Nodebias_3(W) ≥ d'^{1/4} / 4`, correcting the
     PDF `d'^{13/4}` misprint to `d'^{3/4}`), combined `Theorem 4` (`N^{Ω(d^{1/4})}` for `IMM`),
     higher-depth saturation (`Theorem 27`, `Lemma 28`, `[P2-E-TR22-6]` falsification + repair),
     and physical clocked `BinaryMachine` (`Type 0`) witnesses.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LST22LopsidedOptimalBarrierTheorem

open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.LST22TreebiasDirichletCore
open PNP.LST22UPTAndIMMLopsidedCore
open PNP.LST22DyadicTightnessAndIMMLem7Core

/-! ## Section 1: Structural `WTree` Combinatorics (`Lemmas 18–22`) -/

private theorem listMax_le_of_forall {xs : List Nat} {b : Nat} (hb : ∀ x ∈ xs, x ≤ b) :
    listMax xs ≤ b := by
  induction xs with
  | nil => simp [listMax]
  | cons a as ih =>
      simp only [listMax]
      exact Nat.max_le.mpr
        ⟨hb a List.mem_cons_self, ih fun x hx => hb x (List.mem_cons_of_mem a hx)⟩

private theorem list_sum_map_nonneg {α : Type*} (f : α → ℚ) (xs : List α)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_abs_sum_le_sum_abs {α : Type*} (f : α → ℚ) (xs : List α) :
    |(xs.map f).sum| ≤ (xs.map (fun x => |f x|)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private def substWTree {ι κ : Type} (sub : κ → WTree ι) : WTree κ → WTree ι
  | .leaf k => sub k
  | .node cs => .node (cs.map (substWTree sub))
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

@[simp] private theorem substWTree_leaf {ι κ : Type} (sub : κ → WTree ι) (k : κ) :
    substWTree sub (.leaf k) = sub k := by
  rw [substWTree]

@[simp] private theorem substWTree_node {ι κ : Type} (sub : κ → WTree ι) (cs : List (WTree κ)) :
    substWTree sub (.node cs) = .node (cs.map (substWTree sub)) := by
  rw [substWTree]

private theorem substWTree_nonEmpty {ι κ : Type} (sub : κ → WTree ι)
    {T' : WTree κ} (hT' : T'.NonEmptyChildren)
    (hsub : ∀ k ∈ T'.leafList, (sub k).NonEmptyChildren) :
    (substWTree sub T').NonEmptyChildren := by
  induction T' using WTree.ind with
  | leaf k => rw [substWTree_leaf]; exact hsub k (by simp)
  | node cs ih =>
      rw [WTree.nonEmptyChildren_node] at hT'
      rw [substWTree_node, WTree.nonEmptyChildren_node]
      refine ⟨by simp [hT'.1], fun c hc => ?_⟩
      rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
      refine ih c' hc' (hT'.2 c' hc') fun k hk => hsub k ?_
      rw [WTree.leafList_node, List.mem_flatten]
      exact ⟨c'.leafList, List.mem_map.mpr ⟨c', hc', rfl⟩, hk⟩

private theorem substWTree_depth_le {ι κ : Type} (sub : κ → WTree ι) (Δ₂ : Nat)
    (T' : WTree κ) (hsub : ∀ k ∈ T'.leafList, (sub k).depth ≤ Δ₂) :
    (substWTree sub T').depth ≤ T'.depth + Δ₂ := by
  induction T' using WTree.ind with
  | leaf k => simpa using hsub k (by simp)
  | node cs ih =>
      rw [substWTree_node, WTree.depth_node, WTree.depth_node, List.map_map]
      have hmax : listMax (cs.map (WTree.depth ∘ substWTree sub)) ≤
          listMax (cs.map WTree.depth) + Δ₂ := by
        refine listMax_le_of_forall fun d hd => ?_
        rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
        have hc_sub : ∀ k ∈ c.leafList, (sub k).depth ≤ Δ₂ := fun k hk => by
          refine hsub k ?_
          rw [WTree.leafList_node, List.mem_flatten]
          exact ⟨c.leafList, List.mem_map.mpr ⟨c, hc, rfl⟩, hk⟩
        exact (ih c hc hc_sub).trans
          (Nat.add_le_add_right (le_listMax (List.mem_map.mpr ⟨c, hc, rfl⟩)) Δ₂)
      omega

private theorem substWTree_leafList {ι κ : Type} (sub : κ → WTree ι) (T' : WTree κ) :
    (substWTree sub T').leafList = (T'.leafList.map (fun k => (sub k).leafList)).flatten := by
  induction T' using WTree.ind with
  | leaf k => simp
  | node cs ih =>
      rw [substWTree_node, WTree.leafList_node, WTree.leafList_node, List.map_flatten,
        List.flatten_flatten]
      simp only [List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      exact ih c hc

private theorem substWTree_sumVal {ι κ : Type} (α : ι → ℚ) (β : κ → ℚ)
    (sub : κ → WTree ι) (T' : WTree κ) (hsub : ∀ k ∈ T'.leafList, (sub k).sumVal α = β k) :
    (substWTree sub T').sumVal α = T'.sumVal β := by
  induction T' using WTree.ind with
  | leaf k => rw [substWTree_leaf, WTree.sumVal_leaf]; exact hsub k (by simp)
  | node cs ih =>
      rw [substWTree_node, WTree.sumVal_node, WTree.sumVal_node, List.map_map]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      refine ih c hc fun k hk => hsub k ?_
      rw [WTree.leafList_node, List.mem_flatten]
      exact ⟨c.leafList, List.mem_map.mpr ⟨c, hc, rfl⟩, hk⟩

private theorem substWTree_nodeBias_le {ι κ : Type} (α : ι → ℚ) (β : κ → ℚ)
    (sub : κ → WTree ι) {b₁ b₂ : ℚ} (T' : WTree κ)
    (hsub_sum : ∀ k ∈ T'.leafList, (sub k).sumVal α = β k)
    (hb₂ : ∀ k ∈ T'.leafList, (sub k).nodeBias α ≤ b₂)
    (hb₁ : T'.nodeBias β ≤ b₁) (hb₁_nn : 0 ≤ b₁) (_hb₂_nn : 0 ≤ b₂) :
    (substWTree sub T').nodeBias α ≤ max b₁ b₂ := by
  induction T' using WTree.ind with
  | leaf k =>
      simp only [substWTree_leaf]
      exact (hb₂ k (by simp)).trans (le_max_right _ _)
  | node cs ih =>
      rw [substWTree_node, WTree.nodeBias_node]
      rw [WTree.nodeBias_node] at hb₁
      have hroot : ((cs.map (substWTree sub)).map (fun c => |c.sumVal α|)).sum ≤ max b₁ b₂ := by
        simp only [List.map_map, Function.comp_def]
        have heq : cs.map (fun c => |(substWTree sub c).sumVal α|) =
            cs.map (fun c => |c.sumVal β|) :=
          List.map_congr_left fun c hc => by
            rw [substWTree_sumVal α β sub c fun k hk => by
              refine hsub_sum k ?_
              rw [WTree.leafList_node, List.mem_flatten]
              exact ⟨c.leafList, List.mem_map.mpr ⟨c, hc, rfl⟩, hk⟩]
        rw [heq]
        exact (le_trans (le_max_left _ _) hb₁).trans (le_max_left _ _)
      refine max_le hroot ?_
      refine (listMaxQ_le_iff (le_max_of_le_left hb₁_nn)).mpr fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
      rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
      have hc'_nb : c'.nodeBias β ≤ b₁ := by
        have hm := (listMaxQ_le_iff hb₁_nn).mp (le_trans (le_max_right _ _) hb₁)
        exact hm (c'.nodeBias β) (List.mem_map.mpr ⟨c', hc', rfl⟩)
      refine ih c' hc' ?_ ?_ hc'_nb
      · intro k hk
        refine hsub_sum k ?_
        rw [WTree.leafList_node, List.mem_flatten]
        exact ⟨c'.leafList, List.mem_map.mpr ⟨c', hc', rfl⟩, hk⟩
      · intro k hk
        refine hb₂ k ?_
        rw [WTree.leafList_node, List.mem_flatten]
        exact ⟨c'.leafList, List.mem_map.mpr ⟨c', hc', rfl⟩, hk⟩

private theorem flatMap_nodup_of_disjoint {ι κ : Type} [DecidableEq ι]
    {ks : List κ} (hk_nd : ks.Nodup) (ls : κ → List ι)
    (hls_nd : ∀ k ∈ ks, (ls k).Nodup)
    (hls_disj : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁ ≠ k₂ → Disjoint (ls k₁).toFinset (ls k₂).toFinset) :
    (ks.map ls).flatten.Nodup := by
  refine List.nodup_flatten.mpr ⟨?_, ?_⟩
  · intro l hl
    rcases List.mem_map.mp hl with ⟨k, hk, rfl⟩
    exact hls_nd k hk
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hk_nd
    intro k₁ k₂ hk₁ hk₂ hne x hx₁ hx₂
    exact Finset.disjoint_left.mp (hls_disj k₁ hk₁ k₂ hk₂ hne)
      (List.mem_toFinset.mpr hx₁) (List.mem_toFinset.mpr hx₂)

private theorem flatMap_toFinset {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (ks : List κ) (ls : κ → List ι) (fs : κ → Finset ι)
    (hfs : ∀ k ∈ ks, (ls k).toFinset = fs k) :
    (ks.map ls).flatten.toFinset = (ks.toFinset).biUnion fs := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
      simp only [List.map_cons, List.flatten_cons, List.toFinset_append, List.toFinset_cons,
        Finset.biUnion_insert, hfs k List.mem_cons_self]
      congr 1
      exact ih fun k' hk' => hfs k' (List.mem_cons_of_mem k hk')

private noncomputable def monoLeafSplice {ι κ : Type} [DecidableEq ι]
    (P : κ → Finset ι) : WTree κ → WTree ι
  | .leaf k => .node (P k |>.toList.map WTree.leaf)
  | .node cs =>
      .node ((cs.map fun c =>
        match c with
        | .leaf k => (P k).toList.map WTree.leaf
        | .node _ => [monoLeafSplice P c]).flatten)
  termination_by T => sizeOf T
  decreasing_by
    have := List.sizeOf_lt_of_mem ‹_›
    simp_wf
    omega

private theorem monoLeafSplice_spec {ι κ : Type} [DecidableEq ι]
    (α : ι → ℚ) (P : κ → Finset ι) {T' : WTree κ}
    (hP_ne : ∀ k ∈ T'.leafList, (P k).Nonempty)
    (hP_mono : ∀ k ∈ T'.leafList, (∀ i ∈ P k, 0 ≤ α i) ∨ (∀ i ∈ P k, α i ≤ 0))
    (hnec : T'.NonEmptyChildren) (hdep : 1 ≤ T'.depth) :
    (monoLeafSplice P T').NonEmptyChildren ∧
    (monoLeafSplice P T').depth ≤ T'.depth ∧
    (monoLeafSplice P T').leafList.Perm (T'.leafList.map (fun k => (P k).toList)).flatten ∧
    (monoLeafSplice P T').sumVal α = T'.sumVal (fun k => ∑ i ∈ P k, α i) ∧
    (monoLeafSplice P T').nodeBias α ≤ T'.nodeBias (fun k => ∑ i ∈ P k, α i) := by
  let grp : κ → ℚ := fun k => ∑ i ∈ P k, α i
  have hsum_leaf_list : ∀ k : κ, ((P k).toList.map (fun i => α i)).sum = grp k := fun k => by
    have h : ((P k).toList.map α).sum = ∑ i ∈ (P k).toList.toFinset, α i :=
      (List.sum_toFinset α (Finset.nodup_toList (P k))).symm
    rw [h, Finset.toList_toFinset]
  induction T' using WTree.ind with
  | leaf k => simp at hdep
  | node cs ih =>
      rw [WTree.nonEmptyChildren_node] at hnec
      rw [WTree.depth_node] at hdep ⊢
      let f : WTree κ → List (WTree ι) := fun c => match c with
        | .leaf k => (P k).toList.map WTree.leaf
        | .node _ => [monoLeafSplice P c]
      have hm_eq : monoLeafSplice P (.node cs) = .node ((cs.map f).flatten) := by
        conv_lhs => rw [monoLeafSplice]
      rw [hm_eq]
      have hc_mem_leaf : ∀ {c : WTree κ}, c ∈ cs → ∀ k ∈ c.leafList, k ∈ (WTree.node cs).leafList :=
        fun {c} hc k hk => by
          rw [WTree.leafList_node, List.mem_flatten]
          exact ⟨c.leafList, List.mem_map.mpr ⟨c, hc, rfl⟩, hk⟩
      have habs_leaf_list : ∀ k ∈ (WTree.node cs).leafList,
          (((P k).toList.map WTree.leaf).map (fun c => |c.sumVal α|)).sum = |grp k| := fun k hk => by
        rw [List.map_map]
        have hsum : (((P k).toList.map fun i => |α i|).sum) = |grp k| := by
          have hlist_abs : ((P k).toList.map fun i => |α i|).sum = ∑ i ∈ P k, |α i| := by
            have h := (List.sum_toFinset (fun i => |α i|) (Finset.nodup_toList (P k))).symm
            rw [h, Finset.toList_toFinset]
          rw [hlist_abs]
          rcases hP_mono k hk with hpos | hneg
          · have h1 : ∀ i ∈ P k, |α i| = α i := fun i hi => abs_of_nonneg (hpos i hi)
            rw [Finset.sum_congr rfl h1, abs_of_nonneg (Finset.sum_nonneg hpos)]
          · have h1 : ∀ i ∈ P k, |α i| = -α i := fun i hi => abs_of_nonpos (hneg i hi)
            have hsum_np : ∑ i ∈ P k, α i ≤ 0 := Finset.sum_nonpos hneg
            rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, abs_of_nonpos hsum_np]
        simpa [Function.comp_def, WTree.sumVal_leaf] using hsum
      have hsub_all : ∀ c ∈ cs,
          (∀ u ∈ f c, u.NonEmptyChildren) ∧
          (∀ u ∈ f c, u.depth ≤ c.depth) ∧
          ((f c).map WTree.leafList).flatten.Perm
            (c.leafList.map (fun k => (P k).toList)).flatten ∧
          ((f c).map (WTree.sumVal α)).sum = c.sumVal grp ∧
          ((f c).map (fun u => |u.sumVal α|)).sum = |c.sumVal grp| ∧
          (∀ u ∈ f c, u.nodeBias α ≤ c.nodeBias grp) := by
        intro c hc
        cases hcc : c with
        | leaf k =>
            have hk_top : k ∈ (WTree.node cs).leafList :=
              hc_mem_leaf hc k (by simp [hcc])
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro u hu
              simp only [f, List.mem_map] at hu
              rcases hu with ⟨i, _, rfl⟩
              exact WTree.nonEmptyChildren_leaf i
            · intro u hu
              simp only [f, List.mem_map] at hu
              rcases hu with ⟨i, _, rfl⟩
              simp
            · simp only [f, List.map_map, Function.comp_def, WTree.leafList_leaf,
                WTree.leafList_leaf, List.map_cons, List.map_nil, List.flatten_cons,
                List.flatten_nil, List.append_nil]
              clear * -
              induction (P k).toList with
              | nil => simp
              | cons a as ihl => simp [ihl]
            · simp only [f, List.map_map, Function.comp_def, WTree.sumVal_leaf]
              rw [hsum_leaf_list k]
            · simp only [f, WTree.sumVal_leaf]
              exact habs_leaf_list k hk_top
            · intro u hu
              simp only [f, List.mem_map] at hu
              rcases hu with ⟨i, _, rfl⟩
              simp [WTree.nodeBias_leaf]
        | node cs' =>
            have hnec' : c.NonEmptyChildren := hnec.2 c hc
            have hdep' : 1 ≤ c.depth := by rw [hcc, WTree.depth_node]; omega
            obtain ⟨h1, h2, h3, h4, h5⟩ := ih c hc
              (fun k hk => hP_ne k (hc_mem_leaf hc k hk))
              (fun k hk => hP_mono k (hc_mem_leaf hc k hk))
              hnec' hdep'
            simp only [f, hcc]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hcc ▸ h1
            · intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hcc ▸ h2
            · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
                List.append_nil]
              exact hcc ▸ h3
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              exact hcc ▸ h4
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              rw [← hcc, h4]
            · intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hcc ▸ h5
      have hf_ne : (cs.map f).flatten ≠ [] := by
        obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil cs hnec.1
        cases hc₀_eq : c₀ with
        | leaf k₀ =>
            have hk₀_top : k₀ ∈ (WTree.node cs).leafList :=
              hc_mem_leaf hc₀ k₀ (by simp [hc₀_eq])
            obtain ⟨x₀, hx₀⟩ := hP_ne k₀ hk₀_top
            intro hnil
            have hmem : WTree.leaf x₀ ∈ (cs.map f).flatten := by
              refine List.mem_flatten.mpr ⟨f c₀, List.mem_map.mpr ⟨c₀, hc₀, rfl⟩, ?_⟩
              simp [f, hc₀_eq]
              exact hx₀
            rw [hnil] at hmem; cases hmem
        | node cs₀ =>
            intro hnil
            have hmem : monoLeafSplice P (.node cs₀) ∈ (cs.map f).flatten := by
              refine List.mem_flatten.mpr ⟨f c₀, List.mem_map.mpr ⟨c₀, hc₀, rfl⟩, ?_⟩
              simp [f, hc₀_eq]
            rw [hnil] at hmem; cases hmem
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [WTree.nonEmptyChildren_node]
        refine ⟨hf_ne, fun u hu => ?_⟩
        rcases List.mem_flatten.mp hu with ⟨l, hl, hul⟩
        rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
        exact (hsub_all c hc).1 u hul
      · rw [WTree.depth_node]
        have hmax : listMax ((cs.map f).flatten.map WTree.depth) ≤ listMax (cs.map WTree.depth) := by
          refine listMax_le_of_forall fun d hd => ?_
          rcases List.mem_map.mp hd with ⟨u, hu, rfl⟩
          rcases List.mem_flatten.mp hu with ⟨l, hl, hul⟩
          rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
          exact ((hsub_all c hc).2.1 u hul).trans (le_listMax (List.mem_map.mpr ⟨c, hc, rfl⟩))
        omega
      · rw [WTree.leafList_node, WTree.leafList_node, List.map_flatten, List.flatten_flatten,
          List.map_flatten, List.flatten_flatten, List.map_map, List.map_map]
        clear * - hsub_all
        induction cs with
        | nil => simp
        | cons c cs' ihl =>
            simp only [List.map_cons, List.flatten_cons]
            refine List.Perm.append ?_ (ihl fun d hd => hsub_all d (List.mem_cons_of_mem c hd))
            exact (hsub_all c List.mem_cons_self).2.2.1
      · rw [WTree.sumVal_node, WTree.sumVal_node, List.map_flatten, List.sum_flatten]
        simp only [List.map_map, Function.comp_def]
        congr 1
        exact List.map_congr_left fun c hc => (hsub_all c hc).2.2.2.1
      · rw [WTree.nodeBias_node, WTree.nodeBias_node]
        have hroot_le : ((cs.map f).flatten.map (fun u => |u.sumVal α|)).sum ≤
            (cs.map (fun c => |c.sumVal grp|)).sum := by
          rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
          dsimp only [Function.comp_def]
          have heq : (cs.map fun x => ((f x).map (fun u => |u.sumVal α|)).sum) =
              cs.map (fun c => |c.sumVal grp|) :=
            List.map_congr_left fun c hc => (hsub_all c hc).2.2.2.2.1
          rw [heq]
        refine max_le (hroot_le.trans (le_max_left _ _)) ?_
        refine (listMaxQ_le_iff (le_max_of_le_left
          (list_sum_map_nonneg _ cs fun c _ => abs_nonneg _))).mpr fun y hy => ?_
        rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
        rcases List.mem_flatten.mp hu with ⟨l, hl, hul⟩
        rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
        exact ((hsub_all c hc).2.2.2.2.2 u hul).trans
          ((le_listMaxQ (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans (le_max_right _ _))

/-- Construct a trivial depth-`≤ 1` `WTree` covering a nonempty finset `S` with node bias and root
sum-of-absolutes both bounded by `∑ i ∈ S, |α i|`. -/
theorem depthOneTreeOn {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}
    (hS : S.Nonempty) :
    ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ 1 ∧ T.nodeBias α ≤ ∑ i ∈ S, |α i| := by
  rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr hS) with h1 | h2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1.symm
    refine ⟨.leaf i, ⟨WTree.nonEmptyChildren_leaf i, by simp, by simp⟩, by simp, ?_⟩
    simp [abs_nonneg]
  · refine ⟨.node (S.toList.map WTree.leaf), ?_, ?_, ?_⟩
    · have hll : (WTree.node (S.toList.map WTree.leaf)).leafList = S.toList := by
        rw [WTree.leafList_node, List.map_map]
        have hflat : ∀ l : List ι, (l.map (WTree.leafList ∘ WTree.leaf)).flatten = l := fun l => by
          induction l with | nil => rfl | cons a as ih => simp [ih]
        exact hflat S.toList
      refine ⟨?_, ?_, ?_⟩
      · rw [WTree.nonEmptyChildren_node]
        refine ⟨?_, fun c hc => by rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; simp⟩
        intro hemp
        obtain ⟨x, hx⟩ := hS
        have hmem := Finset.mem_toList.mpr hx
        have := congrArg List.length hemp
        simp only [List.length_map, List.length_nil] at this
        have hpos : 0 < S.toList.length := List.length_pos_of_mem hmem
        omega
      · rw [hll]; exact Finset.nodup_toList S
      · rw [hll]; exact Finset.toList_toFinset S
    · rw [WTree.depth_node, List.map_map]
      have hz : listMax (S.toList.map (WTree.depth ∘ WTree.leaf)) ≤ 0 :=
        listMax_le_of_forall fun d hd => by
          rcases List.mem_map.mp hd with ⟨x, _, rfl⟩; simp
      omega
    · rw [WTree.nodeBias_node]
      have hsum : (S.toList.map WTree.leaf |>.map (fun c : WTree ι => |c.sumVal α|)).sum =
          ∑ i ∈ S, |α i| := by
        rw [List.map_map]
        have h := (List.sum_toFinset (fun i => |α i|) (Finset.nodup_toList S)).symm
        rw [Finset.toList_toFinset] at h
        simp only [Function.comp_def, WTree.sumVal_leaf]
        exact h
      have hlm : listMaxQ ((S.toList.map WTree.leaf).map (WTree.nodeBias α)) ≤ ∑ i ∈ S, |α i| := by
        rw [List.map_map]
        refine (listMaxQ_le_iff (Finset.sum_nonneg fun i _ => abs_nonneg (α i))).mpr fun y hy => ?_
        rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
        simp only [Function.comp_def, WTree.nodeBias_leaf]
        exact Finset.sum_nonneg fun i _ => abs_nonneg (α i)
      exact max_le hsum.le hlm

/-- **`Lemma 18` (`lst22_lemma18_grouping_paste`, Part 1 + Part 2 `[E-TR22-4]`):**
Given a finite partition `P : κ → Finset ι` of `S` indexed by a finite set `K : Finset κ`
(every `P k` nonempty, pairwise disjoint on `K`, with `K.biUnion P = S`) and grouping weights
`grp k := ∑ i ∈ P k, α i`:
1. **(General substitution):** given a valid `K`-tree `T'` of depth `≤ Δ₁` and node bias `≤ b₁`
   and subtrees `sub k` valid on `P k` of depth `≤ Δ₂` and node bias `≤ b₂`, substitution yields a
   valid `S`-tree `T` of depth `≤ Δ₁ + Δ₂` and `T.nodeBias α ≤ max b₁ b₂`.
2. **(Sign-monochromatic splicing, `[E-TR22-4]`):** if every `P k` is sign-monochromatic and
   `1 ≤ T'.depth`, splicing leaves yields a valid `S`-tree `T` with `T.depth ≤ T'.depth` and
   `T.nodeBias α ≤ T'.nodeBias grp`. -/
theorem lst22_lemma18_grouping_paste {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (α : ι → ℚ) {S : Finset ι} {K : Finset κ} (P : κ → Finset ι)
    (_ : ∀ k ∈ K, (P k).Nonempty)
    (hP_disj : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
    (hP_cov : K.biUnion P = S) :
    (∀ {Δ₁ Δ₂ : Nat} {b₁ b₂ : ℚ}, 0 ≤ b₁ → 0 ≤ b₂ →
      ∀ (T' : WTree κ), T'.ValidOn K → T'.depth ≤ Δ₁ →
      T'.nodeBias (fun k => ∑ i ∈ P k, α i) ≤ b₁ →
      ∀ (sub : κ → WTree ι), (∀ k ∈ K, (sub k).ValidOn (P k)) →
      (∀ k ∈ K, (sub k).depth ≤ Δ₂) → (∀ k ∈ K, (sub k).nodeBias α ≤ b₂) →
      ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ Δ₁ + Δ₂ ∧ T.nodeBias α ≤ max b₁ b₂) ∧
    (∀ (_ : ∀ k ∈ K, (P k).Nonempty)
      (_ : ∀ k ∈ K, (∀ i ∈ P k, 0 ≤ α i) ∨ (∀ i ∈ P k, α i ≤ 0))
      (T' : WTree κ), T'.ValidOn K → 1 ≤ T'.depth →
      ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ T'.depth ∧
        T.nodeBias α ≤ T'.nodeBias (fun k => ∑ i ∈ P k, α i)) := by
  classical
  let grp : κ → ℚ := fun k => ∑ i ∈ P k, α i
  refine ⟨?_, ?_⟩
  · intro Δ₁ Δ₂ b₁ b₂ hb₁ hb₂ T' hVT' hDT' hnbT' sub hVsub hDsub hnb_sub
    have hK_mem : ∀ k ∈ T'.leafList, k ∈ K := fun k hk => by
      have hk' := List.mem_toFinset.mpr hk
      rw [hVT'.2.2] at hk'; exact hk'
    refine ⟨substWTree sub T', ?_, ?_, ?_⟩
    · refine ⟨substWTree_nonEmpty sub hVT'.1 (fun k hk => (hVsub k (hK_mem k hk)).1), ?_, ?_⟩
      · rw [substWTree_leafList]
        refine flatMap_nodup_of_disjoint hVT'.2.1 (fun k => (sub k).leafList)
          (fun k hk => (hVsub k (hK_mem k hk)).2.1) ?_
        intro k₁ hk₁ k₂ hk₂ hne
        have h1 := hK_mem k₁ hk₁; have h2 := hK_mem k₂ hk₂
        rw [(hVsub k₁ h1).2.2, (hVsub k₂ h2).2.2]
        exact hP_disj k₁ h1 k₂ h2 hne
      · rw [substWTree_leafList,
          flatMap_toFinset T'.leafList (fun k => (sub k).leafList) P
            (fun k hk => (hVsub k (hK_mem k hk)).2.2),
          hVT'.2.2, hP_cov]
    · exact (substWTree_depth_le sub Δ₂ T' (fun k hk => hDsub k (hK_mem k hk))).trans
        (Nat.add_le_add_right hDT' Δ₂)
    · refine substWTree_nodeBias_le α grp sub T' ?_ (fun k hk => hnb_sub k (hK_mem k hk))
        hnbT' hb₁ hb₂
      intro k hk
      exact WTree.sumVal_eq_finset_sum α (hVsub k (hK_mem k hk))
  · intro hP_ne hP_mono T' hVT' hdep
    have hK_mem : ∀ k ∈ T'.leafList, k ∈ K := fun k hk => by
      have hk' := List.mem_toFinset.mpr hk
      rw [hVT'.2.2] at hk'; exact hk'
    obtain ⟨hnec, hdep_le, hperm, hsum, hnb⟩ := monoLeafSplice_spec α P
      (fun k hk => hP_ne k (hK_mem k hk)) (fun k hk => hP_mono k (hK_mem k hk)) hVT'.1 hdep
    refine ⟨monoLeafSplice P T', ⟨hnec, ?_, ?_⟩, hdep_le, hnb⟩
    · rw [hperm.nodup_iff]
      refine flatMap_nodup_of_disjoint hVT'.2.1 (fun k => (P k).toList)
        (fun k _ => Finset.nodup_toList (P k)) ?_
      intro k₁ hk₁ k₂ hk₂ hne
      simpa using hP_disj k₁ (hK_mem k₁ hk₁) k₂ (hK_mem k₂ hk₂) hne
    · have hto : (monoLeafSplice P T').leafList.toFinset =
          (T'.leafList.map (fun k => (P k).toList)).flatten.toFinset := by
        ext x; simp only [List.mem_toFinset, hperm.mem_iff]
      rw [hto,
        flatMap_toFinset T'.leafList (fun k => (P k).toList) P (fun k _ => Finset.toList_toFinset _),
        hVT'.2.2, hP_cov]

private noncomputable def pairPackAux {ι : Type} [DecidableEq ι] (β : ι → ℚ) :
    List ι → List (Finset ι) × Finset ι
  | [] => ([], ∅)
  | x :: xs =>
      let res := pairPackAux β xs
      let cur' := insert x res.2
      if (∑ i ∈ cur', β i) < 1 / 2 then (res.1, cur')
      else (cur' :: res.1, ∅)

private theorem pairPackAux_spec {ι : Type} [DecidableEq ι] (β : ι → ℚ) (xs : List ι)
    (hnd : xs.Nodup) (hnn : ∀ x ∈ xs, 0 ≤ β x) (hlt : ∀ x ∈ xs, β x < 1 / 2) :
    let res := pairPackAux β xs
    (∀ B ∈ res.1, B.Nonempty ∧ 1 / 2 ≤ ∑ i ∈ B, β i ∧ ∑ i ∈ B, β i ≤ 1) ∧
    (∀ B ∈ res.1, B ⊆ xs.toFinset) ∧
    res.2 ⊆ xs.toFinset ∧
    (0 ≤ ∑ i ∈ res.2, β i ∧ ∑ i ∈ res.2, β i < 1 / 2) ∧
    (res.1.Pairwise Disjoint) ∧
    (∀ B ∈ res.1, Disjoint B res.2) ∧
    (res.2 ∪ res.1.foldr (· ∪ ·) ∅ = xs.toFinset) := by
  induction xs with
  | nil => simp [pairPackAux]
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 (fun y hy => hnn y (List.mem_cons_of_mem x hy))
        (fun y hy => hlt y (List.mem_cons_of_mem x hy))
      dsimp only [pairPackAux]
      set res := pairPackAux β xs
      set cur' := insert x res.2
      rcases ih' with ⟨hB_sum, hB_sub, hcur_sub, hcur_sum, hpw, hdisj_cur, hcov⟩
      have hx_nmem_cur : x ∉ res.2 := fun hx => hnd.1 (List.mem_toFinset.mp (hcur_sub hx))
      have hx_nmem_B : ∀ B ∈ res.1, x ∉ B := fun B hB hx =>
        hnd.1 (List.mem_toFinset.mp (hB_sub B hB hx))
      have hcur'_sum : ∑ i ∈ cur', β i = β x + ∑ i ∈ res.2, β i :=
        Finset.sum_insert hx_nmem_cur
      have hx_nn : 0 ≤ β x := hnn x List.mem_cons_self
      have hx_lt : β x < 1 / 2 := hlt x List.mem_cons_self
      by_cases hbranch : ∑ i ∈ cur', β i < 1 / 2
      · rw [ite_eq_left hbranch]
        refine ⟨hB_sum, fun B hB => (hB_sub B hB).trans (by simp), ?_, ?_, hpw, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · simp
          · rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem (hcur_sub hy)
        · exact ⟨by rw [hcur'_sum]; linarith [hcur_sum.1], hbranch⟩
        · intro B hB
          rw [Finset.disjoint_insert_right]
          exact ⟨hx_nmem_B B hB, hdisj_cur B hB⟩
        · simp only [List.toFinset_cons]
          rw [← hcov]
          ext y; simp [cur', or_assoc]
      · rw [ite_eq_right hbranch]
        have hhalf : 1 / 2 ≤ ∑ i ∈ cur', β i := le_of_not_gt hbranch
        have hle1 : ∑ i ∈ cur', β i ≤ 1 := by rw [hcur'_sum]; linarith [hcur_sum.2]
        refine ⟨?_, ?_, Finset.empty_subset _, ?_, ?_, fun _ _ => Finset.disjoint_empty_right _, ?_⟩
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB
          · exact ⟨Finset.insert_nonempty x res.2, hhalf, hle1⟩
          · exact hB_sum B hB
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · simp
            · rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem (hcur_sub hy)
          · exact (hB_sub B hB).trans (by simp)
        · simp
        · rw [List.pairwise_cons]
          refine ⟨fun B hB => ?_, hpw⟩
          rw [Finset.disjoint_insert_left]
          exact ⟨hx_nmem_B B hB, (hdisj_cur B hB).symm⟩
        · simp only [List.foldr_cons, Finset.empty_union, List.toFinset_cons]
          rw [← hcov]
          ext y; simp [cur', or_assoc]

private noncomputable def packNonnegBlocks {ι : Type} [DecidableEq ι] (β : ι → ℚ)
    (S : Finset ι) : List (Finset ι) :=
  let big := (S.filter fun i => 1 / 2 ≤ β i).toList.map fun i => ({i} : Finset ι)
  let small := S.filter fun i => β i < 1 / 2
  let res := pairPackAux β small.toList
  big ++ res.1 ++ (if res.2.Nonempty then [res.2] else [])

private theorem packNonnegBlocks_spec {ι : Type} [DecidableEq ι] (β : ι → ℚ)
    {S : Finset ι} (hnn : ∀ i ∈ S, 0 ≤ β i) (hle : ∀ i ∈ S, β i ≤ 1) :
    let P := packNonnegBlocks β S
    (∀ B ∈ P, B.Nonempty ∧ 0 ≤ ∑ i ∈ B, β i ∧ ∑ i ∈ B, β i ≤ 1) ∧
    (P.Pairwise Disjoint) ∧
    (P.foldr (· ∪ ·) ∅ = S) ∧
    (P.filter fun B => decide (∑ i ∈ B, β i < 1 / 2)).length ≤ 1 := by
  classical
  dsimp only [packNonnegBlocks]
  set big := (S.filter fun i => 1 / 2 ≤ β i).toList.map fun i => ({i} : Finset ι)
  set small := S.filter fun i => β i < 1 / 2
  set res := pairPackAux β small.toList
  have hs := pairPackAux_spec β small.toList (Finset.nodup_toList small)
    (fun y hy => hnn y (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).1)
    (fun y hy => (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2)
  dsimp only at hs
  rcases hs with ⟨hB_sum, hB_sub, hcur_sub, hcur_sum, hpw_res, hdisj_cur, hcov_res⟩
  have hcur_sub_sm : res.2 ⊆ small := by simpa [Finset.toList_toFinset] using hcur_sub
  have hB_sub_sm : ∀ B ∈ res.1, B ⊆ small := fun B hB => by
    simpa [Finset.toList_toFinset] using hB_sub B hB
  have hcov_sm : res.2 ∪ res.1.foldr (· ∪ ·) ∅ = small := by
    simpa [Finset.toList_toFinset] using hcov_res
  have hdisj_big_sm : ∀ i ∈ S.filter (fun i => 1 / 2 ≤ β i), ∀ B : Finset ι, B ⊆ small →
      Disjoint ({i} : Finset ι) B := by
    intro i hi B hB
    rw [Finset.disjoint_singleton_left]
    intro hib
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp (hB hib)).2
    linarith
  have hpw_big : big.Pairwise Disjoint := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun hne => Finset.disjoint_singleton.mpr hne)
      (Finset.nodup_toList _)
  have hpw_tail : (if res.2.Nonempty then [res.2] else ([] : List (Finset ι))).Pairwise Disjoint := by
    split_ifs <;> simp
  have hpw_mid : (res.1 ++ (if res.2.Nonempty then [res.2] else [])).Pairwise Disjoint := by
    rw [List.pairwise_append]
    refine ⟨hpw_res, hpw_tail, fun B hB C hC => ?_⟩
    split_ifs at hC with hne
    · simp only [List.mem_singleton] at hC; subst hC; exact hdisj_cur B hB
    · simp at hC
  have hpw_all : (big ++ res.1 ++ (if res.2.Nonempty then [res.2] else [])).Pairwise Disjoint := by
    rw [List.append_assoc, List.pairwise_append]
    refine ⟨hpw_big, hpw_mid, fun A hA B hB => ?_⟩
    rcases List.mem_map.mp hA with ⟨i, hi, rfl⟩
    have hi_sm : i ∈ S.filter (fun i => 1 / 2 ≤ β i) := Finset.mem_toList.mp hi
    rcases List.mem_append.mp hB with hB1 | hB2
    · exact hdisj_big_sm i hi_sm B (hB_sub_sm B hB1)
    · split_ifs at hB2 with hne
      · simp only [List.mem_singleton] at hB2; subst hB2; exact hdisj_big_sm i hi_sm res.2 hcur_sub_sm
      · simp at hB2
  have hfold_append : ∀ l₁ l₂ : List (Finset ι),
      (l₁ ++ l₂).foldr (· ∪ ·) ∅ = l₁.foldr (· ∪ ·) ∅ ∪ l₂.foldr (· ∪ ·) ∅ := fun l₁ l₂ => by
    induction l₁ with
    | nil => simp
    | cons a l ih => simp [ih, Finset.union_assoc]
  have hcov_big : big.foldr (· ∪ ·) ∅ = S.filter (fun i => 1 / 2 ≤ β i) := by
    have hmap : ∀ l : List ι,
        (l.map fun i => ({i} : Finset ι)).foldr (· ∪ ·) ∅ = l.toFinset := fun l => by
      induction l with
      | nil => simp
      | cons a l ih =>
          rw [List.map_cons, List.foldr_cons, ih, List.toFinset_cons, Finset.insert_eq]
    have hm := hmap (S.filter (fun i => 1 / 2 ≤ β i)).toList
    rw [Finset.toList_toFinset] at hm
    exact hm
  refine ⟨?_, hpw_all, ?_, ?_⟩
  · intro B hB
    rcases List.mem_append.mp hB with hB1 | hB2
    · rcases List.mem_append.mp hB1 with hbig | hres1
      · rcases List.mem_map.mp hbig with ⟨i, hi, rfl⟩
        have hi' := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
        exact ⟨Finset.singleton_nonempty i, by simpa using hnn i hi'.1, by simpa using hle i hi'.1⟩
      · have hb := hB_sum B hres1
        exact ⟨hb.1, by linarith [hb.2.1], hb.2.2⟩
    · split_ifs at hB2 with hne
      · simp only [List.mem_singleton] at hB2; subst hB2
        exact ⟨hne, hcur_sum.1, by linarith [hcur_sum.2]⟩
      · simp at hB2
  · rw [hfold_append, hfold_append, hcov_big, Finset.union_assoc]
    have htail_cov : res.1.foldr (· ∪ ·) ∅ ∪
        (if res.2.Nonempty then [res.2] else []).foldr (· ∪ ·) ∅ = small := by
      split_ifs with hne
      · simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
        rw [Finset.union_comm, hcov_sm]
      · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.empty_union] at hcov_sm
        simp only [List.foldr_nil, Finset.union_empty]
        exact hcov_sm
    rw [htail_cov]
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, small]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi; by_cases h12 : 1 / 2 ≤ β i
      · exact Or.inl ⟨hi, h12⟩
      · exact Or.inr ⟨hi, lt_of_not_ge h12⟩
  · have hf_big : (big.filter fun B => decide (∑ i ∈ B, β i < 1 / 2)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro B hB
      rcases List.mem_map.mp hB with ⟨i, hi, rfl⟩
      have hi' := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
      simp; linarith
    have hf_res1 : (res.1.filter fun B => decide (∑ i ∈ B, β i < 1 / 2)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro B hB
      have hb := (hB_sum B hB).2.1
      simp; linarith
    rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
      hf_big, hf_res1, zero_add, zero_add]
    split_ifs with hne
    · exact (List.length_filter_le _ [res.2]).trans_eq (by simp)
    · simp

/-- **`Lemma 19` (`lst22_lemma19_preprocessing`, Preprocessing Lemma):**
1. Any finite multiset `S` of weights `α i ∈ [-1, 1]` decomposes into a list of nonempty,
   pairwise-disjoint, sign-monochromatic blocks `P : List (Finset ι)` covering `S` such that every
   `B ∈ P` satisfies `|∑ i ∈ B, α i| ≤ 1` and at most `2` blocks satisfy `|∑ i ∈ B, α i| < 1 / 2`.
2. Any valid `Fin P.length`-tree `T'` on the grouping weights `grp k = ∑ i ∈ P[k], α i` of depth
   `1 ≤ T'.depth` yields a valid `S`-tree `T` of at most the same depth and node bias. -/
theorem lst22_lemma19_preprocessing {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}
    (hbnd : ∀ i ∈ S, |α i| ≤ 1) :
    ∃ P : List (Finset ι),
      (∀ B ∈ P, B.Nonempty ∧
        ((∀ i ∈ B, 0 ≤ α i) ∨ (∀ i ∈ B, α i ≤ 0)) ∧
        |∑ i ∈ B, α i| ≤ 1) ∧
      P.Pairwise Disjoint ∧
      P.foldr (· ∪ ·) ∅ = S ∧
      (P.filter fun B => decide (|∑ i ∈ B, α i| < 1 / 2)).length ≤ 2 ∧
      (∀ T' : WTree (Fin P.length), T'.ValidOn Finset.univ → 1 ≤ T'.depth →
        ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ T'.depth ∧
          T.nodeBias α ≤ T'.nodeBias (fun k => ∑ i ∈ P[k], α i)) := by
  classical
  let S_pos := S.filter fun i => 0 ≤ α i
  let S_neg := S.filter fun i => α i < 0
  let P_pos := packNonnegBlocks α S_pos
  let P_neg := packNonnegBlocks (fun i => -α i) S_neg
  have hpos := packNonnegBlocks_spec α (S := S_pos)
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi => (abs_le.mp (hbnd i (Finset.mem_filter.mp hi).1)).2)
  have hneg := packNonnegBlocks_spec (fun i => -α i) (S := S_neg)
    (fun i hi => by have := (Finset.mem_filter.mp hi).2; linarith)
    (fun i hi => by
      have := (abs_le.mp (hbnd i (Finset.mem_filter.mp hi).1)).1; linarith)
  dsimp only at hpos hneg
  rcases hpos with ⟨hp_sum, hp_pw, hp_cov, hp_cnt⟩
  rcases hneg with ⟨hn_sum, hn_pw, hn_cov, hn_cnt⟩
  have hmem_fold_sub : ∀ {L : List (Finset ι)} {B : Finset ι},
      B ∈ L → B ⊆ L.foldr (· ∪ ·) ∅ := fun {L B} hB i hi => by
    induction L with
    | nil => cases hB
    | cons a l ih =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inl hi
        · exact Or.inr (ih hB)
  have h_sub_pos : ∀ B ∈ P_pos, B ⊆ S_pos := fun B hB =>
    hp_cov ▸ hmem_fold_sub hB
  have h_sub_neg : ∀ B ∈ P_neg, B ⊆ S_neg := fun B hB =>
    hn_cov ▸ hmem_fold_sub hB
  have hpw_all : (P_pos ++ P_neg).Pairwise Disjoint := by
    rw [List.pairwise_append]
    refine ⟨hp_pw, hn_pw, fun A hA B hB => ?_⟩
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1 := (Finset.mem_filter.mp (h_sub_pos A hA hiA)).2
    have h2 := (Finset.mem_filter.mp (h_sub_neg B hB hiB)).2
    linarith
  have hfold_all : (P_pos ++ P_neg).foldr (· ∪ ·) ∅ = S := by
    have hfold_append : ∀ l₁ l₂ : List (Finset ι),
        (l₁ ++ l₂).foldr (· ∪ ·) ∅ = l₁.foldr (· ∪ ·) ∅ ∪ l₂.foldr (· ∪ ·) ∅ := fun l₁ l₂ => by
      induction l₁ with | nil => simp | cons a l ih => simp [ih, Finset.union_assoc]
    rw [hfold_append, hp_cov, hn_cov]
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, S_pos, S_neg]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi; by_cases h0 : 0 ≤ α i
      · exact Or.inl ⟨hi, h0⟩
      · exact Or.inr ⟨hi, lt_of_not_ge h0⟩
  have hblk_all : ∀ B ∈ P_pos ++ P_neg,
      B.Nonempty ∧ ((∀ i ∈ B, 0 ≤ α i) ∨ (∀ i ∈ B, α i ≤ 0)) ∧ |∑ i ∈ B, α i| ≤ 1 := by
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · have hb := hp_sum B hB
      refine ⟨hb.1, Or.inl fun i hi => (Finset.mem_filter.mp (h_sub_pos B hB hi)).2, ?_⟩
      rw [abs_of_nonneg hb.2.1]; exact hb.2.2
    · have hb := hn_sum B hB
      have hsum_neg : ∑ i ∈ B, -α i = -(∑ i ∈ B, α i) := by rw [Finset.sum_neg_distrib]
      rw [hsum_neg] at hb
      refine ⟨hb.1, Or.inr fun i hi => (Finset.mem_filter.mp (h_sub_neg B hB hi)).2.le, ?_⟩
      rw [abs_of_nonpos (by linarith [hb.2.1])]; exact hb.2.2
  have hcnt_all : ((P_pos ++ P_neg).filter fun B => decide (|∑ i ∈ B, α i| < 1 / 2)).length ≤ 2 := by
    rw [List.filter_append, List.length_append]
    have hp_f : (P_pos.filter fun B => decide (|∑ i ∈ B, α i| < 1 / 2)).length ≤ 1 := by
      have heq : P_pos.filter (fun B => decide (|∑ i ∈ B, α i| < 1 / 2)) =
          P_pos.filter (fun B => decide (∑ i ∈ B, α i < 1 / 2)) := by
        refine List.filter_congr fun B hB => ?_
        have hb := (hp_sum B hB).2.1
        simp [abs_of_nonneg hb]
      rw [heq]; exact hp_cnt
    have hn_f : (P_neg.filter fun B => decide (|∑ i ∈ B, α i| < 1 / 2)).length ≤ 1 := by
      have heq : P_neg.filter (fun B => decide (|∑ i ∈ B, α i| < 1 / 2)) =
          P_neg.filter (fun B => decide (∑ i ∈ B, -α i < 1 / 2)) := by
        refine List.filter_congr fun B hB => ?_
        have hb := (hn_sum B hB).2.1
        have hsum_neg : ∑ i ∈ B, -α i = -(∑ i ∈ B, α i) := by rw [Finset.sum_neg_distrib]
        rw [hsum_neg] at hb ⊢
        simp [abs_of_nonpos (by linarith [hb] : ∑ i ∈ B, α i ≤ 0)]
      rw [heq]; exact hn_cnt
    omega
  refine ⟨P_pos ++ P_neg, hblk_all, hpw_all, hfold_all, hcnt_all, ?_⟩
  intro T' hVT' hdep
  let P := P_pos ++ P_neg
  have hP_disj_idx : ∀ k₁ ∈ (Finset.univ : Finset (Fin P.length)),
      ∀ k₂ ∈ (Finset.univ : Finset (Fin P.length)), k₁ ≠ k₂ → Disjoint P[k₁] P[k₂] := by
    intro k₁ _ k₂ _ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hpw_all k₁.val k₂.val k₁.isLt k₂.isLt hlt
    · exact (List.pairwise_iff_getElem.mp hpw_all k₂.val k₁.val k₂.isLt k₁.isLt hlt).symm
  have hP_cov_idx : (Finset.univ : Finset (Fin P.length)).biUnion (fun k => P[k]) = S := by
    have hex_fold : ∀ {L : List (Finset ι)} {i : ι},
        i ∈ L.foldr (· ∪ ·) ∅ → ∃ B ∈ L, i ∈ B := fun {L i} hi => by
      induction L with
      | nil => simp at hi
      | cons a l ih =>
          simp only [List.foldr_cons, Finset.mem_union] at hi
          rcases hi with ha | hl
          · exact ⟨a, List.mem_cons_self, ha⟩
          · obtain ⟨B, hB, hiB⟩ := ih hl
            exact ⟨B, List.mem_cons_of_mem a hB, hiB⟩
    have hcov_fold : (Finset.univ : Finset (Fin P.length)).biUnion (fun k => P[k]) =
        P.foldr (· ∪ ·) ∅ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩
        exact hmem_fold_sub (List.getElem_mem k.isLt) hk
      · intro hi
        obtain ⟨B, hB, hiB⟩ := hex_fold hi
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
        exact ⟨⟨k, hk⟩, hiB⟩
    exact hcov_fold.trans hfold_all
  exact (lst22_lemma18_grouping_paste α (fun k : Fin P.length => P[k])
    (fun k _ => (hblk_all P[k] (List.getElem_mem k.isLt)).1)
    hP_disj_idx hP_cov_idx).2
    (fun k _ => (hblk_all P[k] (List.getElem_mem k.isLt)).1)
    (fun k _ => (hblk_all P[k] (List.getElem_mem k.isLt)).2.1) T' hVT' hdep

private noncomputable def pasteRootTrees {ι : Type} : List (WTree ι) → WTree ι :=
  fun ts => .node ((ts.map fun T => match T with | .leaf i => [.leaf i] | .node cs => cs).flatten)

/-- **`Lemma 21` (`lst22_lemma21_pasting`, Pasting Lemma):**
Given a finite partition `P : κ → Finset ι` of `S` indexed by a nonempty finset `K : Finset κ`
and valid `P k`-trees `sub k` of depth `≤ Δ` (`1 ≤ Δ`), node bias `≤ b k`, and root bias
`≤ b' k` (`|α i|` when `sub k = .leaf i`), identifying the roots yields a valid `S`-tree `T` of
depth `≤ Δ` and `T.nodeBias α ≤ max (∑ k ∈ K, b' k) (∑ k ∈ K, b k)` (so `≤ ∑ k ∈ K, b k` whenever
`b' k ≤ b k` and `0 ≤ b k`). -/
theorem lst22_lemma21_pasting {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (α : ι → ℚ) {S : Finset ι} {K : Finset κ} (hK : K.Nonempty) (P : κ → Finset ι)
    (hP_disj : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
    (hP_cov : K.biUnion P = S) {Δ : Nat} (hΔ : 1 ≤ Δ)
    (sub : κ → WTree ι) (b b' : κ → ℚ)
    (hb_nn : ∀ k ∈ K, 0 ≤ b k) (_ : ∀ k ∈ K, 0 ≤ b' k)
    (hVsub : ∀ k ∈ K, (sub k).ValidOn (P k))
    (hDsub : ∀ k ∈ K, (sub k).depth ≤ Δ)
    (hnb_sub : ∀ k ∈ K, (sub k).nodeBias α ≤ b k)
    (hroot_sub : ∀ k ∈ K,
      (match sub k with
        | .leaf i => |α i|
        | .node cs => (cs.map (fun c => |c.sumVal α|)).sum) ≤ b' k) :
    ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ Δ ∧
      T.nodeBias α ≤ max (∑ k ∈ K, b' k) (∑ k ∈ K, b k) := by
  classical
  let ks := K.toList
  let pieces : κ → List (WTree ι) := fun k => match sub k with
    | .leaf i => [.leaf i]
    | .node cs => cs
  let T := pasteRootTrees (ks.map sub)
  have hT_eq : T = .node ((ks.map pieces).flatten) := by
    simp only [T, pasteRootTrees, List.map_map, pieces]; rfl
  have hpiece_spec : ∀ k ∈ K,
      pieces k ≠ [] ∧
      (∀ c ∈ pieces k, c.NonEmptyChildren) ∧
      (∀ c ∈ pieces k, c.depth + 1 ≤ Δ) ∧
      ((pieces k).map WTree.leafList).flatten.Nodup ∧
      ((pieces k).map WTree.leafList).flatten.toFinset = P k ∧
      ((pieces k).map (fun c => |c.sumVal α|)).sum ≤ b' k ∧
      (∀ c ∈ pieces k, c.nodeBias α ≤ b k) := by
    intro k hk
    have hV := hVsub k hk
    have hD := hDsub k hk
    have hnb := hnb_sub k hk
    have hrt := hroot_sub k hk
    cases hsk : sub k with
    | leaf i =>
        have hV' := hV
        rw [hsk] at hV'
        refine ⟨by simp [pieces, hsk], fun c hc => ?_, fun c hc => ?_, ?_, ?_, ?_, fun c hc => ?_⟩
        · simp only [pieces, hsk, List.mem_singleton] at hc; subst hc; exact WTree.nonEmptyChildren_leaf i
        · simp only [pieces, hsk, List.mem_singleton] at hc; subst hc; simp [hΔ]
        · simp [pieces, hsk]
        · simpa [pieces, hsk, Finset.ext_iff] using hV'.2.2
        · simpa [pieces, hsk] using hrt
        · simp only [pieces, hsk, List.mem_singleton] at hc; subst hc
          simpa using hb_nn k hk
    | node cs =>
        have hV' := hV; rw [hsk] at hV'
        have hnec := hV'.1; rw [WTree.nonEmptyChildren_node] at hnec
        have hD' := hD; rw [hsk, WTree.depth_node] at hD'
        have hnb' := hnb; rw [hsk, WTree.nodeBias_node] at hnb'
        have hll := hV'.2.1; rw [WTree.leafList_node] at hll
        have hset := hV'.2.2; rw [WTree.leafList_node] at hset
        refine ⟨by simpa [pieces, hsk] using hnec.1,
          fun c hc => hnec.2 c (by simpa [pieces, hsk] using hc), ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc
          have hc' : c ∈ cs := by simpa [pieces, hsk] using hc
          have hcm : c.depth ≤ listMax (cs.map WTree.depth) :=
            le_listMax (List.mem_map.mpr ⟨c, hc', rfl⟩)
          omega
        · simpa [pieces, hsk] using hll
        · simpa [pieces, hsk] using hset
        · simpa [pieces, hsk] using hrt
        · intro c hc
          have hc' : c ∈ cs := by simpa [pieces, hsk] using hc
          have hm := (listMaxQ_le_iff (hb_nn k hk)).mp (le_trans (le_max_right _ _) hnb')
          exact hm (c.nodeBias α) (List.mem_map.mpr ⟨c, hc', rfl⟩)
  have hks_ne : ks ≠ [] := by
    intro hemp
    obtain ⟨k₀, hk₀⟩ := hK
    have hmem := Finset.mem_toList.mpr hk₀
    dsimp only [ks] at hemp
    rw [hemp] at hmem; cases hmem
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hT_eq, WTree.nonEmptyChildren_node]
    refine ⟨?_, fun c hc => ?_⟩
    · obtain ⟨k₀, hk₀⟩ := List.exists_mem_of_ne_nil ks hks_ne
      obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil _ (hpiece_spec k₀ (Finset.mem_toList.mp hk₀)).1
      intro hnil
      have hmem : c₀ ∈ (ks.map pieces).flatten :=
        List.mem_flatten.mpr ⟨pieces k₀, List.mem_map.mpr ⟨k₀, hk₀, rfl⟩, hc₀⟩
      rw [hnil] at hmem; cases hmem
    · rcases List.mem_flatten.mp hc with ⟨l, hl, hcl⟩
      rcases List.mem_map.mp hl with ⟨k, hk, rfl⟩
      exact (hpiece_spec k (Finset.mem_toList.mp hk)).2.1 c hcl
  · rw [hT_eq, WTree.leafList_node, List.map_flatten, List.flatten_flatten,
      List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    refine flatMap_nodup_of_disjoint (Finset.nodup_toList K) (fun k => ((pieces k).map WTree.leafList).flatten)
      (fun k hk => (hpiece_spec k (Finset.mem_toList.mp hk)).2.2.2.1) ?_
    intro k₁ hk₁ k₂ hk₂ hne
    have h1 := Finset.mem_toList.mp hk₁; have h2 := Finset.mem_toList.mp hk₂
    rw [(hpiece_spec k₁ h1).2.2.2.2.1, (hpiece_spec k₂ h2).2.2.2.2.1]
    exact hP_disj k₁ h1 k₂ h2 hne
  · rw [hT_eq, WTree.leafList_node, List.map_flatten, List.flatten_flatten,
      List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    rw [flatMap_toFinset ks (fun k => ((pieces k).map WTree.leafList).flatten) P
        (fun k hk => (hpiece_spec k (Finset.mem_toList.mp hk)).2.2.2.2.1),
      Finset.toList_toFinset, hP_cov]
  · rw [hT_eq, WTree.depth_node]
    have hmax : listMax ((ks.map pieces).flatten.map WTree.depth) + 1 ≤ Δ := by
      have h1 : listMax ((ks.map pieces).flatten.map WTree.depth) ≤ Δ - 1 := by
        refine listMax_le_of_forall fun d hd => ?_
        rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
        rcases List.mem_flatten.mp hc with ⟨l, hl, hcl⟩
        rcases List.mem_map.mp hl with ⟨k, hk, rfl⟩
        have hle := (hpiece_spec k (Finset.mem_toList.mp hk)).2.2.1 c hcl
        omega
      omega
    exact hmax
  · rw [hT_eq, WTree.nodeBias_node]
    have hsum_root : ((ks.map pieces).flatten.map (fun c => |c.sumVal α|)).sum ≤ ∑ k ∈ K, b' k := by
      rw [List.map_flatten, List.sum_flatten]
      simp only [List.map_map, Function.comp_def]
      have hlist : (ks.map (fun k => ((pieces k).map (fun c => |c.sumVal α|)).sum)).sum ≤
          (ks.map b').sum := by
        have hmem : ∀ k ∈ ks, ((pieces k).map (fun c => |c.sumVal α|)).sum ≤ b' k := fun k hk =>
          (hpiece_spec k (Finset.mem_toList.mp hk)).2.2.2.2.2.1
        clear * - hmem
        generalize ks = l at hmem ⊢
        induction l with
        | nil => simp
        | cons k kt ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hmem k List.mem_cons_self)
              (ih fun k' hk' => hmem k' (List.mem_cons_of_mem k hk'))
      have hkb : (ks.map b').sum = ∑ k ∈ K, b' k := by
        rw [(List.sum_toFinset b' (Finset.nodup_toList K)).symm, Finset.toList_toFinset]
      exact hlist.trans hkb.le
    refine max_le (hsum_root.trans (le_max_left _ _)) ?_
    have hB_nn : 0 ≤ ∑ k ∈ K, b k := Finset.sum_nonneg hb_nn
    refine (listMaxQ_le_iff (le_max_of_le_right hB_nn)).mpr fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
    rcases List.mem_flatten.mp hc with ⟨l, hl, hcl⟩
    rcases List.mem_map.mp hl with ⟨k, hk, rfl⟩
    have hk' := Finset.mem_toList.mp hk
    have hcb := (hpiece_spec k hk').2.2.2.2.2.2 c hcl
    have hble : b k ≤ ∑ k' ∈ K, b k' :=
      Finset.single_le_sum (fun k' hk'' => hb_nn k' hk'') hk'
    exact (hcb.trans hble).trans (le_max_right _ _)

private theorem lemma22_nonneg_aux {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}
    (hbnd : ∀ i ∈ S, |α i| ≤ 1) (hS_nn : 0 ≤ ∑ i ∈ S, α i) (hS_le : ∑ i ∈ S, α i ≤ 1)
    (W₁ : Finset ι) (hW₁ : W₁ ⊆ S) :
    ∃ W₂ : Finset ι, W₁ ⊆ W₂ ∧ W₂ ⊆ S ∧
      ∑ i ∈ W₂ \ W₁, |α i| ≤ |∑ i ∈ W₁, α i| + 1 ∧
      |∑ i ∈ W₂, α i| ≤ 1 ∧ |∑ i ∈ S \ W₂, α i| ≤ 1 := by
  classical
  have hS_split : ∀ U : Finset ι, U ⊆ S → ∑ i ∈ U, α i + ∑ i ∈ S \ U, α i = ∑ i ∈ S, α i :=
    fun U hU => (add_comm _ _).trans (Finset.sum_sdiff hU)
  by_cases hmid : 0 ≤ ∑ i ∈ W₁, α i ∧ ∑ i ∈ W₁, α i ≤ 1
  · refine ⟨W₁, Finset.Subset.rfl, hW₁, ?_, ?_, ?_⟩
    · rw [Finset.sdiff_self, Finset.sum_empty]
      linarith [abs_nonneg (∑ i ∈ W₁, α i)]
    · rw [abs_le]; exact ⟨by linarith [hmid.1], hmid.2⟩
    · have hs := hS_split W₁ hW₁
      rw [abs_le]; constructor <;> linarith [hmid.1, hmid.2, hS_nn, hS_le]
  · have hstep_gt : ∀ (m : Nat) (U : Finset ι), (S \ U).card = m → U ⊆ S →
        1 < ∑ i ∈ U, α i →
        ∃ W₂ : Finset ι, U ⊆ W₂ ∧ W₂ ⊆ S ∧
          0 ≤ ∑ i ∈ W₂, α i ∧ ∑ i ∈ W₂, α i ≤ 1 ∧
          ∑ i ∈ W₂ \ U, |α i| = ∑ i ∈ U, α i - ∑ i ∈ W₂, α i := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
          intro U hm hU hgt
          have hrem_neg : ∑ i ∈ S \ U, α i < 0 := by linarith [hS_split U hU]
          have hex : ∃ x ∈ S \ U, α x < 0 := by
            by_contra hnone; push Not at hnone
            linarith [Finset.sum_nonneg hnone]
          obtain ⟨x, hx, hx_neg⟩ := hex
          have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
          have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
          have hx_ge : -1 ≤ α x := (abs_le.mp (hbnd x hxS)).1
          let U' := insert x U
          have hU'S : U' ⊆ S := Finset.insert_subset_iff.mpr ⟨hxS, hU⟩
          have hsumU' : ∑ i ∈ U', α i = α x + ∑ i ∈ U, α i := Finset.sum_insert hxU
          have hU'_pos : 0 < ∑ i ∈ U', α i := by linarith
          have hcard : (S \ U').card < m := by
            rw [← hm, show S \ insert x U = (S \ U).erase x by ext y; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto]
            exact Finset.card_erase_lt_of_mem hx
          by_cases hle1 : ∑ i ∈ U', α i ≤ 1
          · refine ⟨U', Finset.subset_insert x U, hU'S, hU'_pos.le, hle1, ?_⟩
            have hsdiff : U' \ U = {x} := by
              ext y; simp only [U', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun hy => ⟨Or.inl hy, hy ▸ hxU⟩⟩
            rw [hsdiff, Finset.sum_singleton, abs_of_neg hx_neg, hsumU']; ring
          · have hgt1 : 1 < ∑ i ∈ U', α i := lt_of_not_ge hle1
            obtain ⟨W₂, hU'W₂, hW₂S, hW₂_nn, hW₂_le, hL1⟩ :=
              ih (S \ U').card hcard U' rfl hU'S hgt1
            have hsdiff_eq : W₂ \ U = insert x (W₂ \ U') := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, U']
              constructor
              · rintro ⟨hyW, hyU⟩
                by_cases hyx : y = x
                · exact Or.inl hyx
                · exact Or.inr ⟨hyW, fun h => h.elim hyx hyU⟩
              · rintro (hyx | ⟨hyW, hyU'⟩)
                · exact ⟨hyx ▸ hU'W₂ (Finset.mem_insert_self x U), hyx ▸ hxU⟩
                · exact ⟨hyW, fun hyU => hyU' (Or.inr hyU)⟩
            have hx_nmem_diff : x ∉ W₂ \ U' := fun h =>
              (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self x U)
            refine ⟨W₂, (Finset.subset_insert x U).trans hU'W₂, hW₂S, hW₂_nn, hW₂_le, ?_⟩
            rw [hsdiff_eq, Finset.sum_insert hx_nmem_diff, hL1, abs_of_neg hx_neg, hsumU']; ring
    have hstep_lt : ∀ (m : Nat) (U : Finset ι), (S \ U).card = m → U ⊆ S →
        ∑ i ∈ U, α i < 0 →
        ∃ W₂ : Finset ι, U ⊆ W₂ ∧ W₂ ⊆ S ∧
          0 ≤ ∑ i ∈ W₂, α i ∧ ∑ i ∈ W₂, α i ≤ 1 ∧
          ∑ i ∈ W₂ \ U, |α i| = ∑ i ∈ W₂, α i - ∑ i ∈ U, α i := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
          intro U hm hU hlt
          have hrem_pos : 0 < ∑ i ∈ S \ U, α i := by linarith [hS_split U hU]
          have hex : ∃ x ∈ S \ U, 0 < α x := by
            by_contra hnone; push Not at hnone
            linarith [Finset.sum_nonpos hnone]
          obtain ⟨x, hx, hx_pos⟩ := hex
          have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
          have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
          have hx_le : α x ≤ 1 := (abs_le.mp (hbnd x hxS)).2
          let U' := insert x U
          have hU'S : U' ⊆ S := Finset.insert_subset_iff.mpr ⟨hxS, hU⟩
          have hsumU' : ∑ i ∈ U', α i = α x + ∑ i ∈ U, α i := Finset.sum_insert hxU
          have hU'_le : ∑ i ∈ U', α i < 1 := by linarith
          have hcard : (S \ U').card < m := by
            rw [← hm, show S \ insert x U = (S \ U).erase x by ext y; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto]
            exact Finset.card_erase_lt_of_mem hx
          by_cases hnn' : 0 ≤ ∑ i ∈ U', α i
          · refine ⟨U', Finset.subset_insert x U, hU'S, hnn', hU'_le.le, ?_⟩
            have hsdiff : U' \ U = {x} := by
              ext y; simp only [U', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun hy => ⟨Or.inl hy, hy ▸ hxU⟩⟩
            rw [hsdiff, Finset.sum_singleton, abs_of_pos hx_pos, hsumU']; ring
          · have hlt' : ∑ i ∈ U', α i < 0 := lt_of_not_ge hnn'
            obtain ⟨W₂, hU'W₂, hW₂S, hW₂_nn, hW₂_le, hL1⟩ :=
              ih (S \ U').card hcard U' rfl hU'S hlt'
            have hsdiff_eq : W₂ \ U = insert x (W₂ \ U') := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, U']
              constructor
              · rintro ⟨hyW, hyU⟩
                by_cases hyx : y = x
                · exact Or.inl hyx
                · exact Or.inr ⟨hyW, fun h => h.elim hyx hyU⟩
              · rintro (hyx | ⟨hyW, hyU'⟩)
                · exact ⟨hyx ▸ hU'W₂ (Finset.mem_insert_self x U), hyx ▸ hxU⟩
                · exact ⟨hyW, fun hyU => hyU' (Or.inr hyU)⟩
            have hx_nmem_diff : x ∉ W₂ \ U' := fun h =>
              (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self x U)
            refine ⟨W₂, (Finset.subset_insert x U).trans hU'W₂, hW₂S, hW₂_nn, hW₂_le, ?_⟩
            rw [hsdiff_eq, Finset.sum_insert hx_nmem_diff, hL1, abs_of_pos hx_pos, hsumU']; ring
    rcases not_and_or.mp hmid with hlt0 | hgt1
    · obtain ⟨W₂, h1, h2, hnn2, hle2, hL1⟩ := hstep_lt (S \ W₁).card W₁ rfl hW₁ (lt_of_not_ge hlt0)
      refine ⟨W₂, h1, h2, ?_, ?_, ?_⟩
      · rw [hL1, abs_of_neg (lt_of_not_ge hlt0)]; linarith
      · rw [abs_le]; exact ⟨by linarith, hle2⟩
      · have hs := hS_split W₂ h2; rw [abs_le]; constructor <;> linarith
    · obtain ⟨W₂, h1, h2, hnn2, hle2, hL1⟩ := hstep_gt (S \ W₁).card W₁ rfl hW₁ (lt_of_not_ge hgt1)
      refine ⟨W₂, h1, h2, ?_, ?_, ?_⟩
      · rw [hL1, abs_of_pos (lt_trans zero_lt_one (lt_of_not_ge hgt1))]; linarith
      · rw [abs_le]; exact ⟨by linarith, hle2⟩
      · have hs := hS_split W₂ h2; rw [abs_le]; constructor <;> linarith

/-- **`Lemma 22` (`lst22_lemma22_balancing`, Balancing Lemma):**
Given `S` with `∀ i ∈ S, |α i| ≤ 1` and `|∑ i ∈ S, α i| ≤ 1`, and any subset `W₁ ⊆ S`, there exists
`W₁ ⊆ W₂ ⊆ S` such that `∑ i ∈ W₂ \ W₁, |α i| ≤ |∑ i ∈ W₁, α i| + 1`, `|∑ i ∈ W₂, α i| ≤ 1`,
and `|∑ i ∈ S \ W₂, α i| ≤ 1`. -/
theorem lst22_lemma22_balancing {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}
    (hbnd : ∀ i ∈ S, |α i| ≤ 1) (hsum : |∑ i ∈ S, α i| ≤ 1) (W₁ : Finset ι) (hW₁ : W₁ ⊆ S) :
    ∃ W₂ : Finset ι, W₁ ⊆ W₂ ∧ W₂ ⊆ S ∧
      ∑ i ∈ W₂ \ W₁, |α i| ≤ |∑ i ∈ W₁, α i| + 1 ∧
      |∑ i ∈ W₂, α i| ≤ 1 ∧ |∑ i ∈ S \ W₂, α i| ≤ 1 := by
  by_cases h0 : 0 ≤ ∑ i ∈ S, α i
  · exact lemma22_nonneg_aux α hbnd h0 (abs_le.mp hsum).2 W₁ hW₁
  · have hbnd' : ∀ i ∈ S, |-α i| ≤ 1 := fun i hi => by simpa using hbnd i hi
    have hsum_neg : ∑ i ∈ S, -α i = -(∑ i ∈ S, α i) := by rw [Finset.sum_neg_distrib]
    obtain ⟨W₂, h1, h2, h3, h4, h5⟩ := lemma22_nonneg_aux (fun i => -α i) hbnd'
      (by rw [hsum_neg]; linarith) (by rw [hsum_neg]; linarith [(abs_le.mp hsum).1]) W₁ hW₁
    refine ⟨W₂, h1, h2, ?_, ?_, ?_⟩
    · simpa only [abs_neg, Finset.sum_neg_distrib] using h3
    · simpa only [Finset.sum_neg_distrib, abs_neg] using h4
    · simpa only [Finset.sum_neg_distrib, abs_neg] using h5


private def pickPred {ι : Type} (p : ι → Bool) : List ι → Option ι
  | [] => none
  | x :: xs => if p x then some x else pickPred p xs

private theorem pickPred_mem {ι : Type} {p : ι → Bool} {xs : List ι} {x : ι}
    (h : pickPred p xs = some x) : x ∈ xs := by
  induction xs with
  | nil => simp [pickPred] at h
  | cons a as ih =>
      simp only [pickPred] at h
      split_ifs at h with ha
      · simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih h)

private theorem pickPred_true {ι : Type} {p : ι → Bool} {xs : List ι} {x : ι}
    (h : pickPred p xs = some x) : p x = true := by
  induction xs with
  | nil => simp [pickPred] at h
  | cons a as ih =>
      simp only [pickPred] at h
      split_ifs at h with ha
      · simp only [Option.some.injEq] at h; subst h; exact ha
      · exact ih h

private theorem pickPred_none {ι : Type} {p : ι → Bool} {xs : List ι}
    (h : pickPred p xs = none) : ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a as ih =>
      simp only [pickPred] at h
      by_cases ha : p a
      · simp [ha] at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Bool.eq_false_iff.mpr ha
        · exact ih h x hmem

private def greedyAltStep {ι : Type} [DecidableEq ι] (α : ι → ℚ) (pref : ℚ) (y : ι)
    (ys : List ι) : ι :=
  if pref < 0 then
    (pickPred (fun z => decide (0 ≤ α z)) (y :: ys)).getD y
  else
    (pickPred (fun z => decide (α z ≤ 0)) (y :: ys)).getD y

private theorem greedyAltStep_mem {ι : Type} [DecidableEq ι] (α : ι → ℚ) (pref : ℚ) (y : ι)
    (ys : List ι) : greedyAltStep α pref y ys ∈ y :: ys := by
  unfold greedyAltStep
  split_ifs
  · cases h : pickPred (fun z => decide (0 ≤ α z)) (y :: ys) with
    | none => simp
    | some x => simp only [Option.getD_some]; exact pickPred_mem h
  · cases h : pickPred (fun z => decide (α z ≤ 0)) (y :: ys) with
    | none => simp
    | some x => simp only [Option.getD_some]; exact pickPred_mem h

private noncomputable def greedyAltOrder {ι : Type} [DecidableEq ι] (α : ι → ℚ)
    (pref : ℚ) : List ι → List ι
  | [] => []
  | y :: ys =>
      let x := greedyAltStep α pref y ys
      x :: greedyAltOrder α (pref + α x) ((y :: ys).erase x)
  termination_by rem => rem.length
  decreasing_by
    have hmem := greedyAltStep_mem α pref y ys
    rw [List.length_erase_of_mem hmem]
    simp

private def GreedyInv {ι : Type} (α : ι → ℚ) : ℚ → List ι → Prop
  | _, [] => True
  | pref, x :: xs =>
      |pref| ≤ 1 ∧ |pref + α x| ≤ 1 ∧ (pref < 0 → 0 ≤ α x) ∧ GreedyInv α (pref + α x) xs

private theorem greedyAltOrder_spec_aux {ι : Type} [DecidableEq ι] (α : ι → ℚ) :
    ∀ (n : Nat) (pref : ℚ) (rem : List ι), rem.length = n →
      (∀ x ∈ rem, |α x| ≤ 1) → |pref| ≤ 1 →
      0 ≤ pref + (rem.map α).sum → pref + (rem.map α).sum ≤ 1 →
      (greedyAltOrder α pref rem).Perm rem ∧ GreedyInv α pref (greedyAltOrder α pref rem) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro pref rem hlen hbnd hpref hsum_nn hsum_le
      cases rem with
      | nil => rw [greedyAltOrder]; exact ⟨List.Perm.nil, trivial⟩
      | cons y ys =>
          rw [greedyAltOrder]
          let x := greedyAltStep α pref y ys
          have hx_mem : x ∈ y :: ys := greedyAltStep_mem α pref y ys
          have hx_bnd : |α x| ≤ 1 := hbnd x hx_mem
          have hperm_step : (y :: ys).Perm (x :: (y :: ys).erase x) :=
            List.perm_cons_erase hx_mem
          have hrem'_len : ((y :: ys).erase x).length = ys.length := by
            rw [List.length_erase_of_mem hx_mem]; simp
          have hlt_n : ((y :: ys).erase x).length < n := by
            rw [hrem'_len]; rw [← hlen]; simp
          have hsum_rem : ((x :: (y :: ys).erase x).map α).sum = ((y :: ys).map α).sum :=
            (hperm_step.map α).sum_eq.symm
          have hsum_eq : pref + α x + (((y :: ys).erase x).map α).sum =
              pref + ((y :: ys).map α).sum := by
            simp only [List.map_cons, List.sum_cons] at hsum_rem ⊢
            linarith
          have hstep_inv : |pref + α x| ≤ 1 ∧ (pref < 0 → 0 ≤ α x) := by
            by_cases hneg : pref < 0
            · have hstep_eq : x = (pickPred (fun z => decide (0 ≤ α z)) (y :: ys)).getD y := by
                simp [x, greedyAltStep, hneg]
              cases hp : pickPred (fun z => decide (0 ≤ α z)) (y :: ys) with
              | none =>
                  exfalso
                  have hall := pickPred_none hp
                  have hneg_all : ∀ z ∈ y :: ys, α z < 0 := fun z hz => by
                    have := hall z hz; simp at this; exact this
                  have hsum_np : ((y :: ys).map α).sum ≤ 0 := by
                    have hnn := list_sum_map_nonneg (fun z => -α z) (y :: ys)
                      (fun z hz => by linarith [hneg_all z hz])
                    have hmap_neg : ((y :: ys).map (fun z => -α z)).sum = -((y :: ys).map α).sum := by
                      induction (y :: ys) with
                      | nil => simp
                      | cons a l ihl => simp [ihl]; ring
                    linarith
                  linarith
              | some x₀ =>
                  have hx₀ : x = x₀ := by simp [hstep_eq, hp]
                  have h0x : 0 ≤ α x := by
                    have ht := pickPred_true hp
                    simp only [decide_eq_true_eq] at ht
                    exact hx₀ ▸ ht
                  have hx1 : α x ≤ 1 := (abs_le.mp hx_bnd).2
                  have hp1 : -1 ≤ pref := (abs_le.mp hpref).1
                  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun _ => h0x⟩
            · have hpos : 0 ≤ pref := le_of_not_gt hneg
              have hstep_eq : x = (pickPred (fun z => decide (α z ≤ 0)) (y :: ys)).getD y := by
                simp [x, greedyAltStep, hneg]
              cases hp : pickPred (fun z => decide (α z ≤ 0)) (y :: ys) with
              | some x₀ =>
                  have hx₀ : x = x₀ := by simp [hstep_eq, hp]
                  have hx_le0 : α x ≤ 0 := by
                    have ht := pickPred_true hp
                    simp only [decide_eq_true_eq] at ht
                    exact hx₀ ▸ ht
                  have hx_ge1 : -1 ≤ α x := (abs_le.mp hx_bnd).1
                  have hp1 : pref ≤ 1 := (abs_le.mp hpref).2
                  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun h => absurd h hneg⟩
              | none =>
                  have hall := pickPred_none hp
                  have hpos_all : ∀ z ∈ y :: ys, 0 < α z := fun z hz => by
                    have := hall z hz; simp at this; exact this
                  have h0x : 0 < α x := hpos_all x hx_mem
                  have hrem_nn : 0 ≤ (((y :: ys).erase x).map α).sum :=
                    list_sum_map_nonneg α _ fun z hz =>
                      (hpos_all z (List.mem_of_mem_erase hz)).le
                  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun h => absurd h hneg⟩
          have hbnd' : ∀ z ∈ (y :: ys).erase x, |α z| ≤ 1 := fun z hz =>
            hbnd z (List.mem_of_mem_erase hz)
          obtain ⟨ih_perm, ih_inv⟩ := ih ((y :: ys).erase x).length hlt_n (pref + α x)
            ((y :: ys).erase x) rfl hbnd' hstep_inv.1 (by linarith) (by linarith)
          exact ⟨(ih_perm.cons x).trans hperm_step.symm, hpref, hstep_inv.1, hstep_inv.2, ih_inv⟩

private noncomputable def cutGreedyPair {ι : Type} (α : ι → ℚ) (c : ℝ) (pref : ℚ)
    (cur : List ι) : List ι → List (List ι) × List ι
  | [] => ([], cur)
  | x :: xs =>
      let cur' := x :: cur
      let curSum' := (cur'.map α).sum
      let curL1' := (cur'.map (fun i => |(α i : ℝ)|)).sum
      if 0 ≤ pref + curSum' ∧ c ≤ curL1' then
        let rest := cutGreedyPair α c (pref + curSum') [] xs
        (cur' :: rest.1, rest.2)
      else
        cutGreedyPair α c pref cur' xs

private theorem cutGreedyPair_spec {ι : Type} (α : ι → ℚ) (c : ℝ) (hc : 0 < c) :
    ∀ (rem : List ι) (pref : ℚ) (cur : List ι),
      (∀ z ∈ cur, |α z| ≤ 1) → (∀ z ∈ rem, |α z| ≤ 1) →
      GreedyInv α (pref + (cur.map α).sum) rem →
      0 ≤ pref → pref ≤ 1 →
      |pref + (cur.map α).sum| ≤ 1 →
      0 ≤ pref + (cur.map α).sum + (rem.map α).sum →
      pref + (cur.map α).sum + (rem.map α).sum ≤ 1 →
      ((cur.map (fun i => |(α i : ℝ)|)).sum < c ∨
        (pref + (cur.map α).sum < 0 ∧
          (cur.map (fun i => |(α i : ℝ)|)).sum ≤ c + 2 + ((pref + (cur.map α).sum : ℚ) : ℝ))) →
      let res := cutGreedyPair α c pref cur rem
      (∀ B ∈ res.1, B ≠ [] ∧ c ≤ (B.map (fun i => |(α i : ℝ)|)).sum ∧
        (B.map (fun i => |(α i : ℝ)|)).sum ≤ c + 3 ∧ |((B.map α).sum)| ≤ 1) ∧
      ((res.2.map (fun i => |(α i : ℝ)|)).sum ≤ c + 3 ∧ |((res.2.map α).sum)| ≤ 1) ∧
      ((res.2 :: res.1).flatten.Perm (cur ++ rem)) := by
  intro rem
  induction rem with
  | nil =>
      intro pref cur _ _ _ hp0 hp1 _ htot0 htot1 hcut
      dsimp only [cutGreedyPair]
      have hcur_sum_nn : 0 ≤ pref + (cur.map α).sum := by simpa using htot0
      have hcur_sum_le : pref + (cur.map α).sum ≤ 1 := by simpa using htot1
      have hcur_L1 : (cur.map (fun i => |(α i : ℝ)|)).sum ≤ c + 3 := by
        rcases hcut with hlt | ⟨hneg, _⟩
        · linarith
        · linarith
      refine ⟨fun _ hB => False.elim (List.not_mem_nil hB),
        ⟨hcur_L1, abs_le.mpr ⟨by linarith, by linarith⟩⟩, by simp⟩
  | cons x xs ih =>
      intro pref cur hbnd_cur hbnd_rem hinv hp0 hp1 hcur_abs htot0 htot1 hcut
      dsimp only [GreedyInv] at hinv
      rcases hinv with ⟨_, hnext_abs, hx_neg_imp, hinv_xs⟩
      have hx_bnd : |α x| ≤ 1 := hbnd_rem x List.mem_cons_self
      have hx_bnd_r : |(α x : ℝ)| ≤ 1 := by exact_mod_cast hx_bnd
      have hbnd_xs : ∀ z ∈ xs, |α z| ≤ 1 := fun z hz =>
        hbnd_rem z (List.mem_cons_of_mem x hz)
      dsimp only [cutGreedyPair]
      set cur' := x :: cur
      have hcurSum' : (cur'.map α).sum = α x + (cur.map α).sum := by simp [cur']
      have hcurL1' : (cur'.map (fun i => |(α i : ℝ)|)).sum =
          |(α x : ℝ)| + (cur.map (fun i => |(α i : ℝ)|)).sum := by simp [cur']
      have hpref_next : pref + (cur'.map α).sum = (pref + (cur.map α).sum) + α x := by
        rw [hcurSum']; ring
      have hnext_abs' : |pref + (cur'.map α).sum| ≤ 1 := by rwa [hpref_next]
      have hcurL1'_bound : (cur'.map (fun i => |(α i : ℝ)|)).sum ≤
          c + 2 + ((pref + (cur'.map α).sum : ℚ) : ℝ) := by
        rcases hcut with hlt | ⟨hneg, hle⟩
        · have hge_m1 : (-1 : ℝ) ≤ ((pref + (cur'.map α).sum : ℚ) : ℝ) := by
            have := (abs_le.mp hnext_abs').1; exact_mod_cast this
          rw [hcurL1']; linarith
        · have hx0 : 0 ≤ α x := hx_neg_imp hneg
          have hx_abs_eq : |(α x : ℝ)| = (α x : ℝ) := abs_of_nonneg (by exact_mod_cast hx0)
          rw [hcurL1', hx_abs_eq, hpref_next]; push_cast at hle ⊢; linarith
      have hcurL1'_le3 : (cur'.map (fun i => |(α i : ℝ)|)).sum ≤ c + 3 := by
        have hle1 : ((pref + (cur'.map α).sum : ℚ) : ℝ) ≤ 1 := by
          exact_mod_cast (abs_le.mp hnext_abs').2
        linarith
      have htot0' : 0 ≤ pref + (cur'.map α).sum + (xs.map α).sum := by
        simp only [List.map_cons, List.sum_cons] at htot0; rw [hcurSum']; linarith
      have htot1' : pref + (cur'.map α).sum + (xs.map α).sum ≤ 1 := by
        simp only [List.map_cons, List.sum_cons] at htot1; rw [hcurSum']; linarith
      have hbnd_cur' : ∀ z ∈ cur', |α z| ≤ 1 := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx_bnd
        · exact hbnd_cur z hz
      by_cases hfl : 0 ≤ pref + (cur'.map α).sum ∧ c ≤ (cur'.map (fun i => |(α i : ℝ)|)).sum
      · rw [ite_eq_left hfl]
        have hp'0 : 0 ≤ pref + (cur'.map α).sum := hfl.1
        have hp'1 : pref + (cur'.map α).sum ≤ 1 := (abs_le.mp hnext_abs').2
        have hinv_nil : GreedyInv α ((pref + (cur'.map α).sum) + (List.map α []).sum) xs := by
          simpa [hpref_next] using hinv_xs
        have ih_res := ih (pref + (cur'.map α).sum) [] (fun _ h => by cases h) hbnd_xs
          hinv_nil hp'0 hp'1 (by simpa using hnext_abs') (by simpa using htot0')
          (by simpa using htot1') (Or.inl (by simp [hc]))
        dsimp only at ih_res
        refine ⟨?_, ih_res.2.1, ?_⟩
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB
          · exact ⟨by simp [cur'], hfl.2, hcurL1'_le3, abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · exact ih_res.1 B hB
        · have hp1 := ih_res.2.2
          simp only [List.nil_append] at hp1
          have hcons : ((cutGreedyPair α c (pref + (cur'.map α).sum) [] xs).2 :: cur' ::
              (cutGreedyPair α c (pref + (cur'.map α).sum) [] xs).1).flatten.Perm
              (cur' ++ xs) := by
            simp only [List.flatten_cons]
            have hsw : ((cutGreedyPair α c (pref + (cur'.map α).sum) [] xs).2 ++
                (cur' ++ (cutGreedyPair α c (pref + (cur'.map α).sum) [] xs).1.flatten)).Perm
                (cur' ++ ((cutGreedyPair α c (pref + (cur'.map α).sum) [] xs).2 ++
                  (cutGreedyPair α c (pref + (cur'.map α).sum) [] xs).1.flatten)) := by
              have hc1 : ((cutGreedyPair α c (pref + (cur'.map α).sum) [] xs).2 ++ cur').Perm
                  (cur' ++ (cutGreedyPair α c (pref + (cur'.map α).sum) [] xs).2) :=
                List.perm_append_comm
              simpa [List.append_assoc] using hc1.append_right
                ((cutGreedyPair α c (pref + (cur'.map α).sum) [] xs).1.flatten)
            refine hsw.trans (List.Perm.append_left cur' ?_)
            simpa [List.flatten_cons] using hp1
          have hrev : (cur' ++ xs).Perm (cur ++ x :: xs) := by
            have hc1 : ([x] ++ cur).Perm (cur ++ [x]) := List.perm_append_comm
            simpa [cur', List.append_assoc] using hc1.append_right xs
          exact hcons.trans hrev
      · rw [ite_eq_right hfl]
        have hcut' : (cur'.map (fun i => |(α i : ℝ)|)).sum < c ∨
            (pref + (cur'.map α).sum < 0 ∧
              (cur'.map (fun i => |(α i : ℝ)|)).sum ≤
                c + 2 + ((pref + (cur'.map α).sum : ℚ) : ℝ)) := by
          by_cases hlt : (cur'.map (fun i => |(α i : ℝ)|)).sum < c
          · exact Or.inl hlt
          · have hge : c ≤ (cur'.map (fun i => |(α i : ℝ)|)).sum := le_of_not_gt hlt
            have hneg' : pref + (cur'.map α).sum < 0 := by
              by_contra hnn; exact hfl ⟨le_of_not_gt hnn, hge⟩
            exact Or.inr ⟨hneg', hcurL1'_bound⟩
        have ih_res := ih pref cur' hbnd_cur' hbnd_xs
          (by simpa [hpref_next] using hinv_xs) hp0 hp1 hnext_abs' htot0' htot1' hcut'
        dsimp only at ih_res
        refine ⟨ih_res.1, ih_res.2.1, ?_⟩
        have hp1 := ih_res.2.2
        have hrev : (cur' ++ xs).Perm (cur ++ x :: xs) := by
          have hc1 : ([x] ++ cur).Perm (cur ++ [x]) := List.perm_append_comm
          simpa [cur', List.append_assoc] using hc1.append_right xs
        exact hp1.trans hrev

private theorem WTree.sumVal_neg {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    T.sumVal (fun i => -α i) = -T.sumVal α := by
  induction T using WTree.ind with
  | leaf i => simp
  | node cs ih =>
      rw [WTree.sumVal_node, WTree.sumVal_node]
      induction cs with
      | nil => simp
      | cons a as ihl =>
          simp only [List.map_cons, List.sum_cons, ih a List.mem_cons_self,
            ihl fun c hc => ih c (List.mem_cons_of_mem a hc)]
          ring

private theorem WTree.nodeBias_neg {ι : Type} (α : ι → ℚ) (T : WTree ι) :
    T.nodeBias (fun i => -α i) = T.nodeBias α := by
  induction T using WTree.ind with
  | leaf i => simp
  | node cs ih =>
      rw [WTree.nodeBias_node, WTree.nodeBias_node]
      have h1 : cs.map (fun c => |c.sumVal (fun i => -α i)|) = cs.map (fun c => |c.sumVal α|) :=
        List.map_congr_left fun c _ => by rw [WTree.sumVal_neg, abs_neg]
      have h2 : cs.map (WTree.nodeBias (fun i => -α i)) = cs.map (WTree.nodeBias α) :=
        List.map_congr_left fun c hc => ih c hc
      rw [h1, h2]

private theorem lemma20_aux {Δ : Nat} (hΔ : 1 ≤ Δ) :
    ∀ {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}, S.Nonempty → ∀ (L : ℝ),
      (∀ i ∈ S, |α i| ≤ 1) →
      ∑ i ∈ S, |(α i : ℝ)| ≤ L →
      |∑ i ∈ S, α i| ≤ 1 →
      ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ Δ ∧
        (T.nodeBias α : ℝ) ≤ 5 * L ^ (1 / (Δ : ℝ)) := by
  induction Δ using Nat.strong_induction_on with
  | _ Δ ih =>
      intro ι _ α S hS L hbnd hL1 hsum
      have hL_nn : 0 ≤ L := (Finset.sum_nonneg fun i _ => abs_nonneg (α i : ℝ)).trans hL1
      by_cases hbase : Δ = 1 ∨ L ≤ 5 * L ^ (1 / (Δ : ℝ))
      · obtain ⟨T, hVT, hDT, hnb⟩ := depthOneTreeOn α hS
        refine ⟨T, hVT, hDT.trans hΔ, ?_⟩
        have hnb_r : (T.nodeBias α : ℝ) ≤ ∑ i ∈ S, |(α i : ℝ)| := by exact_mod_cast hnb
        refine hnb_r.trans (hL1.trans ?_)
        rcases hbase with rfl | hle
        · simp only [Nat.cast_one, div_one, Real.rpow_one]
          linarith
        · exact hle
      · push Not at hbase
        rcases hbase with ⟨hΔ_ne1, hL_gt⟩
        have hΔ2 : 2 ≤ Δ := by omega
        have hL_pos : 0 < L := by
          by_contra hL0
          have hLeq : L = 0 := le_antisymm (le_of_not_gt hL0) hL_nn
          rw [hLeq] at hL_gt
          have hp0 : 0 ≤ 5 * (0 : ℝ) ^ (1 / (Δ : ℝ)) := by positivity
          linarith
        have hL_rpow_pos : 0 < L ^ (1 / (Δ : ℝ)) := Real.rpow_pos_of_pos hL_pos _
        have hL_gt1 : 1 < L := by
          by_contra hle1
          have h1 : L ≤ 1 := le_of_not_gt hle1
          have hexp : 1 / (Δ : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast hΔ)]; exact_mod_cast hΔ
          have hrp : L ≤ L ^ (1 / (Δ : ℝ)) := by
            by_cases hL0 : L = 0
            · linarith
            · nth_rw 1 [← Real.rpow_one L]
              exact Real.rpow_le_rpow_of_exponent_ge hL_pos h1 hexp
          linarith
        have hc_gt1 : 1 < L ^ (1 / (Δ : ℝ)) :=
          Real.one_lt_rpow hL_gt1 (by positivity)
        have hnonneg_case : ∀ (α₀ : ι → ℚ), (∀ i ∈ S, |α₀ i| ≤ 1) →
            (∑ i ∈ S, |(α₀ i : ℝ)| ≤ L) → 0 ≤ ∑ i ∈ S, α₀ i → ∑ i ∈ S, α₀ i ≤ 1 →
            ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ Δ ∧
              (T.nodeBias α₀ : ℝ) ≤ 5 * L ^ (1 / (Δ : ℝ)) := by
          intro α₀ hbnd₀ hL1₀ hsum0 hsum1
          let c : ℝ := 2 * L ^ (1 / (Δ : ℝ))
          have hc_pos : 0 < c := by positivity
          have hc_add3 : c + 3 ≤ 5 * L ^ (1 / (Δ : ℝ)) := by
            dsimp only [c]; linarith
          let ord := greedyAltOrder α₀ 0 S.toList
          have hS_sum_list : (S.toList.map α₀).sum = ∑ i ∈ S, α₀ i := by
            have h := (List.sum_toFinset α₀ (Finset.nodup_toList S)).symm
            rw [Finset.toList_toFinset] at h
            exact h
          have hord := greedyAltOrder_spec_aux α₀ S.toList.length 0 S.toList rfl
            (fun x hx => hbnd₀ x (Finset.mem_toList.mp hx)) (by simp)
            (by rw [zero_add, hS_sum_list]; exact hsum0)
            (by rw [zero_add, hS_sum_list]; exact hsum1)
          have hcut := cutGreedyPair_spec α₀ c hc_pos ord 0 [] (fun _ h => by cases h)
            (fun z hz => hbnd₀ z (Finset.mem_toList.mp (hord.1.subset hz)))
            (by simpa using hord.2) (le_refl 0) (by norm_num) (by norm_num)
            (by rw [zero_add, List.map_nil, List.sum_nil, zero_add,
              (hord.1.map α₀).sum_eq, hS_sum_list]; exact hsum0)
            (by rw [zero_add, List.map_nil, List.sum_nil, zero_add,
              (hord.1.map α₀).sum_eq, hS_sum_list]; exact hsum1)
            (Or.inl (by simp [hc_pos]))
          dsimp only at hcut
          set res := cutGreedyPair α₀ c 0 [] ord
          let blocks : List (List ι) := if res.2.isEmpty then res.1 else res.2 :: res.1
          have hblocks_ne_nil : blocks ≠ [] := by
            intro hemp
            have hperm_all : (res.2 :: res.1).flatten.Perm S.toList := by
              have hp0 : (res.2 :: res.1).flatten.Perm ([] ++ ord) := hcut.2.2
              have hp1 : (res.2 :: res.1).flatten.Perm ord := by simpa using hp0
              exact hp1.trans hord.1
            have hflat : (res.2 :: res.1).flatten = [] := by
              by_cases he : res.2.isEmpty
              · have h1 : blocks = res.1 := ite_eq_left he
                rw [h1] at hemp
                simp [List.isEmpty_iff.mp he, hemp]
              · have h1 : blocks = res.2 :: res.1 := ite_eq_right he
                rw [h1] at hemp; cases hemp
            rw [hflat] at hperm_all
            obtain ⟨x₀, hx₀⟩ := hS
            have hmem := hperm_all.symm.subset (Finset.mem_toList.mpr hx₀)
            cases hmem
          have hblocks_spec : ∀ B ∈ blocks, B ≠ [] ∧
              (B.map (fun i => |(α₀ i : ℝ)|)).sum ≤ c + 3 ∧ |(B.map α₀).sum| ≤ 1 := by
            intro B hB
            dsimp only [blocks] at hB
            split_ifs at hB with he
            · exact ⟨(hcut.1 B hB).1, (hcut.1 B hB).2.2.1, (hcut.1 B hB).2.2.2⟩
            · rcases List.mem_cons.mp hB with rfl | hB1
              · exact ⟨by simpa [List.isEmpty_iff] using he, hcut.2.1.1, hcut.2.1.2⟩
              · exact ⟨(hcut.1 B hB1).1, (hcut.1 B hB1).2.2.1, (hcut.1 B hB1).2.2.2⟩
          have hblocks_flat_perm : blocks.flatten.Perm S.toList := by
            have hp0 : (res.2 :: res.1).flatten.Perm S.toList := by
              have hp1 : (res.2 :: res.1).flatten.Perm ([] ++ ord) := hcut.2.2
              have hp2 : (res.2 :: res.1).flatten.Perm ord := by simpa using hp1
              exact hp2.trans hord.1
            dsimp only [blocks]
            split_ifs with he
            · simpa [List.isEmpty_iff.mp he] using hp0
            · exact hp0
          have hblocks_nd : blocks.flatten.Nodup := hblocks_flat_perm.nodup_iff.mpr (Finset.nodup_toList S)
          let Pfun : Fin blocks.length → Finset ι := fun k => blocks[k].toFinset
          have hP_nd : ∀ k : Fin blocks.length, blocks[k].Nodup := fun k =>
            (List.nodup_flatten.mp hblocks_nd).1 blocks[k] (List.getElem_mem k.isLt)
          have hP_ne : ∀ k ∈ (Finset.univ : Finset (Fin blocks.length)), (Pfun k).Nonempty := by
            intro k _
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil blocks[k]
              (hblocks_spec blocks[k] (List.getElem_mem k.isLt)).1
            exact ⟨x, List.mem_toFinset.mpr hx⟩
          have hP_disj : ∀ k₁ ∈ (Finset.univ : Finset (Fin blocks.length)),
              ∀ k₂ ∈ (Finset.univ : Finset (Fin blocks.length)), k₁ ≠ k₂ →
              Disjoint (Pfun k₁) (Pfun k₂) := by
            intro k₁ _ k₂ _ hne
            have hpw := (List.nodup_flatten.mp hblocks_nd).2
            rw [Finset.disjoint_left]
            intro i hi₁ hi₂
            have h1 := List.mem_toFinset.mp hi₁; have h2 := List.mem_toFinset.mp hi₂
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            · exact List.pairwise_iff_getElem.mp hpw k₁.val k₂.val k₁.isLt k₂.isLt hlt h1 h2
            · exact List.pairwise_iff_getElem.mp hpw k₂.val k₁.val k₂.isLt k₁.isLt hlt h2 h1
          have hP_cov : (Finset.univ : Finset (Fin blocks.length)).biUnion Pfun = S := by
            have h1 : ∀ i, i ∈ blocks.flatten ↔ i ∈ S.toList := fun i =>
              hblocks_flat_perm.mem_iff (a := i)
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Pfun, List.mem_toFinset]
            constructor
            · rintro ⟨k, hk⟩
              exact Finset.mem_toList.mp ((h1 i).mp (List.mem_flatten.mpr
                ⟨blocks[k], List.getElem_mem k.isLt, hk⟩))
            · intro hi
              obtain ⟨B, hB, hiB⟩ := List.mem_flatten.mp ((h1 i).mpr (Finset.mem_toList.mpr hi))
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
              exact ⟨⟨k, hk⟩, hiB⟩
          have hgrp_sum_eq : ∀ k : Fin blocks.length, ∑ i ∈ Pfun k, α₀ i = (blocks[k].map α₀).sum :=
            fun k => List.sum_toFinset α₀ (hP_nd k)
          have hgrp_L1_eq : ∀ k : Fin blocks.length,
              ∑ i ∈ Pfun k, |(α₀ i : ℝ)| = (blocks[k].map (fun i => |(α₀ i : ℝ)|)).sum :=
            fun k => List.sum_toFinset (fun i => |(α₀ i : ℝ)|) (hP_nd k)
          have hres1_len : (res.1.length : ℝ) * c ≤ L := by
            have hle_sum : (res.1.length : ℝ) * c ≤
                ∑ k : Fin blocks.length, ∑ i ∈ Pfun k, |(α₀ i : ℝ)| := by
              have hres1_sum : (res.1.length : ℝ) * c ≤
                  (res.1.map (fun B => (B.map (fun i => |(α₀ i : ℝ)|)).sum)).sum := by
                have hmem : ∀ B ∈ res.1, c ≤ (B.map (fun i => |(α₀ i : ℝ)|)).sum := fun B hB =>
                  (hcut.1 B hB).2.1
                clear * - hmem
                generalize res.1 = l at hmem ⊢
                induction l with
                | nil => simp
                | cons B Bs ihl =>
                    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
                      List.map_cons, List.sum_cons]
                    linarith [hmem B List.mem_cons_self,
                      ihl fun C hC => hmem C (List.mem_cons_of_mem B hC)]
              have hblocks_sum : (res.1.map (fun B => (B.map (fun i => |(α₀ i : ℝ)|)).sum)).sum ≤
                  (blocks.map (fun B => (B.map (fun i => |(α₀ i : ℝ)|)).sum)).sum := by
                dsimp only [blocks]
                split_ifs with he
                · exact le_rfl
                · simp only [List.map_cons, List.sum_cons]
                  refine le_add_of_nonneg_left ?_
                  clear * -
                  induction res.2 with
                  | nil => simp
                  | cons a l ihl => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (abs_nonneg _) ihl
              have hfin_sum : ∀ l : List (List ι),
                  (l.map (fun B => (B.map (fun i => |(α₀ i : ℝ)|)).sum)).sum =
                    ∑ k : Fin l.length, (l[k].map (fun i => |(α₀ i : ℝ)|)).sum := by
                intro l
                induction l with
                | nil => simp
                | cons a as ihl =>
                    rw [List.map_cons, List.sum_cons, ihl]
                    symm
                    let x : List (List ι) := a :: as
                    let f : Fin (as.length + 1) → ℝ := fun k =>
                      (x[k].map (fun i => |(α₀ i : ℝ)|)).sum
                    change ∑ k : Fin x.length, f k = _
                    exact Fin.sum_univ_succ f
              have hfin : (blocks.map (fun B => (B.map (fun i => |(α₀ i : ℝ)|)).sum)).sum =
                  ∑ k : Fin blocks.length, ∑ i ∈ Pfun k, |(α₀ i : ℝ)| := by
                rw [hfin_sum blocks]
                exact Finset.sum_congr rfl fun k _ => (hgrp_L1_eq k).symm
              linarith
            have hcov_L1 : ∑ k : Fin blocks.length, ∑ i ∈ Pfun k, |(α₀ i : ℝ)| =
                ∑ i ∈ S, |(α₀ i : ℝ)| := by
              rw [← hP_cov, Finset.sum_biUnion]
              intro k₁ _ k₂ _ hne; exact hP_disj k₁ (Finset.mem_univ _) k₂ (Finset.mem_univ _) hne
            linarith [hcov_L1]
          have hblocks_len_le : (blocks.length : ℝ) ≤ (res.1.length : ℝ) + 1 := by
            dsimp only [blocks]
            split_ifs <;> [linarith; simp]
          let L' : ℝ := L ^ (((Δ - 1 : Nat) : ℝ) / (Δ : ℝ))
          have hL'_pos : 0 < L' := Real.rpow_pos_of_pos hL_pos _
          have hL'_eq : L' * L ^ (1 / (Δ : ℝ)) = L := by
            dsimp only [L']
            rw [← Real.rpow_add hL_pos]
            have hsum_exp : (((Δ - 1 : Nat) : ℝ) / (Δ : ℝ)) + 1 / (Δ : ℝ) = 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
              field_simp; ring
            rw [hsum_exp, Real.rpow_one]
          have hL'_gt5 : 5 < L' := by
            have hmul : 5 * L ^ (1 / (Δ : ℝ)) < L' * L ^ (1 / (Δ : ℝ)) := by
              rw [hL'_eq]; exact hL_gt
            exact lt_of_mul_lt_mul_right hmul hL_rpow_pos.le
          have hlen_le_L' : (blocks.length : ℝ) ≤ L' := by
            have hLc : L / c = (1 / 2 : ℝ) * L' := by
              dsimp only [c]
              nth_rw 1 [← hL'_eq]
              rw [mul_div_mul_right _ _ hL_rpow_pos.ne']
              ring
            have hres1_half : (res.1.length : ℝ) ≤ (1 / 2 : ℝ) * L' := by
              rw [← hLc, le_div_iff₀ hc_pos]; exact hres1_len
            linarith
          have hL'_rpow : L' ^ (1 / ((Δ - 1 : Nat) : ℝ)) = L ^ (1 / (Δ : ℝ)) := by
            dsimp only [L']
            rw [← Real.rpow_mul hL_pos.le]
            congr 1
            have hΔ1_ne : ((Δ - 1 : Nat) : ℝ) ≠ 0 := by
              exact_mod_cast (by omega : Δ - 1 ≠ 0)
            field_simp
          let grp : Fin blocks.length → ℚ := fun k => ∑ i ∈ Pfun k, α₀ i
          have hgrp_bnd : ∀ k ∈ (Finset.univ : Finset (Fin blocks.length)), |grp k| ≤ 1 := by
            intro k _
            dsimp only [grp]
            rw [hgrp_sum_eq k]
            exact (hblocks_spec blocks[k] (List.getElem_mem k.isLt)).2.2
          have hgrp_L1 : ∑ k : Fin blocks.length, |(grp k : ℝ)| ≤ L' := by
            have hle1 : ∑ k : Fin blocks.length, |(grp k : ℝ)| ≤ ∑ _k : Fin blocks.length, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => by exact_mod_cast hgrp_bnd k (Finset.mem_univ k)
            have hcard : (∑ _k : Fin blocks.length, (1 : ℝ)) = (blocks.length : ℝ) := by simp
            exact hle1.trans (hcard ▸ hlen_le_L')
          have hgrp_sum : |∑ k : Fin blocks.length, grp k| ≤ 1 := by
            have heq : ∑ k : Fin blocks.length, grp k = ∑ i ∈ S, α₀ i := by
              rw [← hP_cov, Finset.sum_biUnion]
              intro k₁ _ k₂ _ hne; exact hP_disj k₁ (Finset.mem_univ _) k₂ (Finset.mem_univ _) hne
            rw [heq]
            exact abs_le.mpr ⟨by linarith, hsum1⟩
          have hblocks_ne_zero : 0 < blocks.length := List.length_pos_of_ne_nil hblocks_ne_nil
          let : Nonempty (Fin blocks.length) := ⟨⟨0, hblocks_ne_zero⟩⟩
          obtain ⟨T', hVT', hDT', hnbT'⟩ := ih (Δ - 1) (by omega) (by omega) grp
            (Finset.univ_nonempty) L' (fun k hk => hgrp_bnd k hk) hgrp_L1 hgrp_sum
          rw [hL'_rpow] at hnbT'
          have hsub_ex : ∀ k : Fin blocks.length,
              ∃ sub_k : WTree ι, sub_k.ValidOn (Pfun k) ∧ sub_k.depth ≤ 1 ∧
                (sub_k.nodeBias α₀ : ℝ) ≤ 5 * L ^ (1 / (Δ : ℝ)) := by
            intro k
            obtain ⟨Tk, hVk, hDk, hnbk⟩ := depthOneTreeOn α₀ (hP_ne k (Finset.mem_univ k))
            refine ⟨Tk, hVk, hDk, ?_⟩
            have hnbk_r : (Tk.nodeBias α₀ : ℝ) ≤ ∑ i ∈ Pfun k, |(α₀ i : ℝ)| := by
              have hq : Tk.nodeBias α₀ ≤ ∑ i ∈ Pfun k, |α₀ i| := hnbk
              have hr : (Tk.nodeBias α₀ : ℝ) ≤ ((∑ i ∈ Pfun k, |α₀ i| : ℚ) : ℝ) := by exact_mod_cast hq
              simpa using hr
            have hL1k : ∑ i ∈ Pfun k, |(α₀ i : ℝ)| ≤ c + 3 := by
              rw [hgrp_L1_eq k]
              exact (hblocks_spec blocks[k] (List.getElem_mem k.isLt)).2.1
            exact hnbk_r.trans (hL1k.trans hc_add3)
          choose sub hVsub hDsub hnb_sub using hsub_ex
          let b₁ : ℚ := T'.nodeBias grp
          let S_img : Finset ℚ :=
            (Finset.univ : Finset (Fin blocks.length)).image (fun k => (sub k).nodeBias α₀)
          have hS_img_ne : S_img.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
          let b₂ : ℚ := S_img.max' hS_img_ne
          have hb₁_nn : 0 ≤ b₁ := WTree.nodeBias_nonneg grp T'
          have hb₂_nn : 0 ≤ b₂ := by
            obtain ⟨k₀, _⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin blocks.length)).Nonempty)
            exact (WTree.nodeBias_nonneg α₀ (sub k₀)).trans
              (Finset.le_max' S_img ((sub k₀).nodeBias α₀)
                (Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, rfl⟩))
          have hb₂_le : ∀ k : Fin blocks.length, (sub k).nodeBias α₀ ≤ b₂ := fun k =>
            Finset.le_max' S_img ((sub k).nodeBias α₀)
              (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
          have hb₂_real : (b₂ : ℝ) ≤ 5 * L ^ (1 / (Δ : ℝ)) := by
            obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S_img hS_img_ne)
            change ((S_img.max' hS_img_ne : ℚ) : ℝ) ≤ _
            rw [← hk_eq]
            exact hnb_sub k
          obtain ⟨T, hVT, hDT, hnbT⟩ := (lst22_lemma18_grouping_paste α₀ Pfun hP_ne hP_disj
            hP_cov).1 hb₁_nn hb₂_nn T' hVT' hDT' le_rfl sub (fun k _ => hVsub k)
            (fun k _ => hDsub k) (fun k _ => hb₂_le k)
          refine ⟨T, hVT, hDT.trans (by omega), ?_⟩
          have hnbT_r : (T.nodeBias α₀ : ℝ) ≤ max (b₁ : ℝ) (b₂ : ℝ) := by
            have := (show (T.nodeBias α₀ : ℝ) ≤ ((max b₁ b₂ : ℚ) : ℝ) from by exact_mod_cast hnbT)
            simpa using this
          exact hnbT_r.trans (max_le hnbT' hb₂_real)
        by_cases h0 : 0 ≤ ∑ i ∈ S, α i
        · exact hnonneg_case α hbnd hL1 h0 (abs_le.mp hsum).2
        · have hbnd' : ∀ i ∈ S, |-α i| ≤ 1 := fun i hi => by simpa using hbnd i hi
          have hL1' : ∑ i ∈ S, |((-α i : ℚ) : ℝ)| ≤ L := by
            simpa only [Rat.cast_neg, abs_neg] using hL1
          have hsum_neg : ∑ i ∈ S, -α i = -(∑ i ∈ S, α i) := by rw [Finset.sum_neg_distrib]
          obtain ⟨T, hVT, hDT, hnb⟩ := hnonneg_case (fun i => -α i) hbnd' hL1'
            (by rw [hsum_neg]; linarith) (by rw [hsum_neg]; linarith [(abs_le.mp hsum).1])
          rw [WTree.nodeBias_neg] at hnb
          exact ⟨T, hVT, hDT, hnb⟩

/-- **`Lemma 20` (`lst22_lemma20_balanced_tree`):**
For any `Δ ≥ 1`, any finite set `S` with `∀ i ∈ S, |α i| ≤ 1`, `∑ i ∈ S, |α i| ≤ L`, and
`|∑ i ∈ S, α i| ≤ 1`, there exists a valid `S`-tree `T` of depth `≤ Δ` and
`(T.nodeBias α : ℝ) ≤ 5 · L ^ (1 / Δ)`. -/
theorem lst22_lemma20_balanced_tree {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}
    (hS : S.Nonempty) {Δ : Nat} (hΔ : 1 ≤ Δ) (L : ℝ)
    (hbnd : ∀ i ∈ S, |α i| ≤ 1) (hL1 : ∑ i ∈ S, |(α i : ℝ)| ≤ L) (hsum : |∑ i ∈ S, α i| ≤ 1) :
    ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ Δ ∧ (T.nodeBias α : ℝ) ≤ 5 * L ^ (1 / (Δ : ℝ)) :=
  lemma20_aux hΔ α hS L hbnd hL1 hsum

/-- **`Lemma 20` (`lst22_lemma20_balanced_tree_pow`, Pure-`ℚ` Specialization):**
Whenever `0 ≤ B` (`B : ℚ`) and `∑ i ∈ S, |α i| ≤ B ^ Δ`, there exists a valid `S`-tree `T` of
depth `≤ Δ` and `T.nodeBias α ≤ 5 · B`. -/
theorem lst22_lemma20_balanced_tree_pow {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}
    (hS : S.Nonempty) {Δ : Nat} (hΔ : 1 ≤ Δ) (B : ℚ) (hB : 0 ≤ B)
    (hbnd : ∀ i ∈ S, |α i| ≤ 1) (hL1 : ∑ i ∈ S, |α i| ≤ B ^ Δ) (hsum : |∑ i ∈ S, α i| ≤ 1) :
    ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ Δ ∧ T.nodeBias α ≤ 5 * B := by
  have hL1_r : ∑ i ∈ S, |(α i : ℝ)| ≤ (B : ℝ) ^ Δ := by
    have hq : ((∑ i ∈ S, |α i| : ℚ) : ℝ) ≤ ((B ^ Δ : ℚ) : ℝ) := by exact_mod_cast hL1
    simpa using hq
  obtain ⟨T, hVT, hDT, hnb⟩ := lst22_lemma20_balanced_tree α hS hΔ ((B : ℝ) ^ Δ) hbnd hL1_r hsum
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hrp : ((B : ℝ) ^ Δ) ^ (1 / (Δ : ℝ)) = (B : ℝ) := by
    rw [← Real.rpow_natCast (B : ℝ) Δ, ← Real.rpow_mul hB_nn]
    have hΔ_ne : (Δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
    rw [mul_one_div_cancel hΔ_ne, Real.rpow_one]
  rw [hrp] at hnb
  exact ⟨T, hVT, hDT, by exact_mod_cast hnb⟩

/-! ## Section 2: Tight Depth-3 `Θ(d^{1/4})` Bounds (`Theorem 4`, `Theorem 23`, `Lemma 24`, `Prop 25`) -/

private theorem rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_half_pow_two {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_three_quarters_mul_quarter {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
  by_cases hx0 : x = 0
  · subst hx0; norm_num
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [← Real.rpow_add hpos]; norm_num

private theorem rpow_half_mul_half {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  by_cases hx0 : x = 0
  · subst hx0; norm_num
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [← Real.rpow_add hpos]; norm_num

private theorem rpow_half_mul_quarter {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
  by_cases hx0 : x = 0
  · subst hx0; norm_num
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [← Real.rpow_add hpos]; norm_num

/-- **`Lemma 24` Rational Halving Bound (`lst22_lemma24_rat_bound`, `[E-TR22-5]`):**
Whenever `d < 8 · (t - 1)^2` with `2 ≤ t` and `0 < d`, `(4 : ℝ) / ((t : ℝ) - 1) < 12 / Real.sqrt d`
(via the exact integer gap `128 < 144`). -/
theorem lst22_lemma24_rat_bound {d t : Nat} (hd : 0 < d) (ht : 2 ≤ t)
    (hlt : d < 8 * (t - 1) ^ 2) :
    (4 : ℝ) / ((t : ℝ) - 1) < 12 / Real.sqrt d := by
  have h128 : (128 : ℝ) < 144 := by norm_num
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hd_r : (d : ℝ) < 8 * ((t : ℝ) - 1) ^ 2 := by
    have hq : (d : ℝ) < (((8 * (t - 1) ^ 2 : Nat) : ℝ)) := by exact_mod_cast hlt
    push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hq
    exact hq
  have hsq : 16 * (d : ℝ) < 144 * ((t : ℝ) - 1) ^ 2 := by nlinarith
  have h4s : 4 * Real.sqrt d < 12 * ((t : ℝ) - 1) := by
    have hsq' : (4 * Real.sqrt d) ^ 2 < (12 * ((t : ℝ) - 1)) ^ 2 := by
      have hs : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast Nat.zero_le d)
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq'
  rw [div_lt_div_iff₀ ht1_pos hsqrt_pos]
  linarith

/-- Integer `Nat.sqrt` halving helper: if `18 ≤ d` and `d / 2 < d₂ ≤ d`, then `t := Nat.sqrt d₂`
satisfies `2 ≤ t ≤ d`, `t ≤ Nat.sqrt d`, and `d < 8 · (t - 1)^2`. -/
theorem lst22_lemma24_sqrt_halving_bound {d d₂ : Nat} (hd18 : 18 ≤ d) (hlo : d / 2 < d₂)
    (hhi : d₂ ≤ d) :
    2 ≤ Nat.sqrt d₂ ∧ Nat.sqrt d₂ ≤ d ∧ (Nat.sqrt d₂ : ℝ) ≤ Real.sqrt d ∧
      d < 8 * (Nat.sqrt d₂ - 1) ^ 2 := by
  set s := Nat.sqrt d₂
  have hd₂9 : 9 ≤ d₂ := by omega
  have hs3 : 3 ≤ s := by
    change 3 ≤ Nat.sqrt d₂
    exact Nat.le_sqrt.mpr (by omega)
  have hs_succ : d₂ < (s + 1) ^ 2 := by simpa [Nat.pow_two] using Nat.lt_succ_sqrt d₂
  have h2d₂ : d < 2 * d₂ := by omega
  have h2_8 : 2 * (s + 1) ^ 2 ≤ 8 * (s - 1) ^ 2 := by
    have hlin : s + 1 ≤ 2 * (s - 1) := by omega
    nlinarith
  have hs_le_d : s ≤ d := (Nat.sqrt_le_self d₂).trans hhi
  have hs_real : (s : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt' (by positivity)]
    have hs_sq : s ^ 2 ≤ d₂ := by rw [Nat.pow_two]; exact Nat.sqrt_le d₂
    have : (s : ℝ) ^ 2 ≤ (d : ℝ) := by exact_mod_cast hs_sq.trans hhi
    linarith
  refine ⟨by omega, hs_le_d, hs_real, ?_⟩
  omega

/-- Preprocessed density lower bound (`[E-TR22-5]`): if `∀ i ∈ S, |α i| ≤ 1`, `|∑ i ∈ S, α i| ≤ 1`,
and at most `2` indices in `S` have `|α i| < 1 / 2`, then splitting `S` into nonnegative indices `P`
and negative indices `Q` obeys `(S.card - 4) / 3 ≤ P.card` and `(S.card - 4) / 3 ≤ Q.card`. -/
theorem lst22_preprocessed_pos_neg_cards {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}
    (hbnd : ∀ i ∈ S, |α i| ≤ 1) (hsum : |∑ i ∈ S, α i| ≤ 1)
    (hsmall : (S.filter fun i => |α i| < 1 / 2).card ≤ 2) :
    let P := S.filter fun i => 0 ≤ α i
    let Q := S.filter fun i => α i < 0
    Disjoint P Q ∧ P ∪ Q = S ∧ (∀ i ∈ P, 0 ≤ α i) ∧ (∀ j ∈ Q, α j ≤ 0) ∧
      (S.card - 4) / 3 ≤ P.card ∧ (S.card - 4) / 3 ≤ Q.card := by
  classical
  dsimp only
  set P := S.filter fun i => 0 ≤ α i
  set Q := S.filter fun i => α i < 0
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    have h1 := (Finset.mem_filter.mp hiP).2
    have h2 := (Finset.mem_filter.mp hiQ).2
    linarith
  have hunion : P ∪ Q = S := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, P, Q]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi; by_cases h0 : 0 ≤ α i
      · exact Or.inl ⟨hi, h0⟩
      · exact Or.inr ⟨hi, lt_of_not_ge h0⟩
  have hP_nn : ∀ i ∈ P, 0 ≤ α i := fun i hi => (Finset.mem_filter.mp hi).2
  have hQ_np : ∀ j ∈ Q, α j ≤ 0 := fun j hj => (Finset.mem_filter.mp hj).2.le
  set P_big := P.filter fun i => 1 / 2 ≤ α i
  set P_sm := P.filter fun i => α i < 1 / 2
  set Q_big := Q.filter fun j => α j ≤ -1 / 2
  set Q_sm := Q.filter fun j => -1 / 2 < α j
  have hP_disj_bs : Disjoint P_big P_sm := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    linarith
  have hP_cov_bs : P_big ∪ P_sm = P := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, P_big, P_sm]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi; by_cases h : 1 / 2 ≤ α i
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, lt_of_not_ge h⟩
  have hQ_disj_bs : Disjoint Q_big Q_sm := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    linarith
  have hQ_cov_bs : Q_big ∪ Q_sm = Q := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Q_big, Q_sm]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hj; by_cases h : α j ≤ -1 / 2
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, lt_of_not_ge h⟩
  have hP_part : P_big.card + P_sm.card = P.card := by
    rw [← Finset.card_union_of_disjoint hP_disj_bs, hP_cov_bs]
  have hQ_part : Q_big.card + Q_sm.card = Q.card := by
    rw [← Finset.card_union_of_disjoint hQ_disj_bs, hQ_cov_bs]
  have hcard_tot : P.card + Q.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsm_union : P_sm ∪ Q_sm ⊆ S.filter fun i => |α i| < 1 / 2 := by
    intro i hi
    rcases Finset.mem_union.mp hi with hiP | hiQ
    · have hi1 := Finset.mem_filter.mp hiP
      have hiP' := Finset.mem_filter.mp hi1.1
      exact Finset.mem_filter.mpr ⟨hiP'.1, by rw [abs_of_nonneg hiP'.2]; exact hi1.2⟩
    · have hi1 := Finset.mem_filter.mp hiQ
      have hiQ' := Finset.mem_filter.mp hi1.1
      exact Finset.mem_filter.mpr ⟨hiQ'.1, by rw [abs_of_neg hiQ'.2]; linarith [hi1.2]⟩
  have hsm_disj : Disjoint P_sm Q_sm :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsm_le2 : P_sm.card + Q_sm.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hsm_disj]
    exact (Finset.card_le_card hsm_union).trans hsmall
  have hsum_PQ : ∑ i ∈ P, α i + ∑ j ∈ Q, α j = ∑ i ∈ S, α i := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsum_P_bs : ∑ i ∈ P_big, α i + ∑ i ∈ P_sm, α i = ∑ i ∈ P, α i := by
    rw [← Finset.sum_union hP_disj_bs, hP_cov_bs]
  have hsum_Q_bs : ∑ j ∈ Q_big, α j + ∑ j ∈ Q_sm, α j = ∑ j ∈ Q, α j := by
    rw [← Finset.sum_union hQ_disj_bs, hQ_cov_bs]
  have hP_lo : (1 / 2 : ℚ) * (P_big.card : ℚ) ≤ ∑ i ∈ P, α i := by
    have h1 : (P_big.card : ℚ) * (1 / 2 : ℚ) ≤ ∑ i ∈ P_big, α i := by
      have h := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2 :
        ∀ i ∈ P_big, (1 / 2 : ℚ) ≤ α i)
      simp only [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    have h2 : 0 ≤ ∑ i ∈ P_sm, α i :=
      Finset.sum_nonneg fun i hi => hP_nn i (Finset.mem_filter.mp hi).1
    linarith
  have hP_hi : ∑ i ∈ P, α i ≤ (P_big.card : ℚ) + (1 / 2 : ℚ) * (P_sm.card : ℚ) := by
    have h1 : ∑ i ∈ P_big, α i ≤ (P_big.card : ℚ) := by
      have h := Finset.sum_le_sum (fun i hi => (abs_le.mp (hbnd i
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)).2 : ∀ i ∈ P_big, α i ≤ 1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact h
    have h2 : ∑ i ∈ P_sm, α i ≤ (P_sm.card : ℚ) * (1 / 2 : ℚ) := by
      have h := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le :
        ∀ i ∈ P_sm, α i ≤ 1 / 2)
      simp only [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    linarith
  have hQ_hi : ∑ j ∈ Q, α j ≤ -(1 / 2 : ℚ) * (Q_big.card : ℚ) := by
    have h1 : ∑ j ∈ Q_big, α j ≤ (Q_big.card : ℚ) * (-1 / 2 : ℚ) := by
      have h := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2 :
        ∀ j ∈ Q_big, α j ≤ -1 / 2)
      simp only [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    have h2 : ∑ j ∈ Q_sm, α j ≤ 0 :=
      Finset.sum_nonpos fun j hj => hQ_np j (Finset.mem_filter.mp hj).1
    linarith
  have hQ_lo : -(Q_big.card : ℚ) - (1 / 2 : ℚ) * (Q_sm.card : ℚ) ≤ ∑ j ∈ Q, α j := by
    have h1 : (Q_big.card : ℚ) * (-1 : ℚ) ≤ ∑ j ∈ Q_big, α j := by
      have h := Finset.sum_le_sum (fun j hj => (abs_le.mp (hbnd j
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)).1 : ∀ j ∈ Q_big, -1 ≤ α j)
      simp only [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    have h2 : (Q_sm.card : ℚ) * (-1 / 2 : ℚ) ≤ ∑ j ∈ Q_sm, α j := by
      have h := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2.le :
        ∀ j ∈ Q_sm, -1 / 2 ≤ α j)
      simp only [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    linarith
  have hS_le : S.card ≤ 3 * Q.card + 4 := by
    have h1 : (P_big.card : ℚ) ≤ 2 * (Q_big.card : ℚ) + (Q_sm.card : ℚ) + 2 := by
      linarith [(abs_le.mp hsum).2]
    have h1n : P_big.card ≤ 2 * Q_big.card + Q_sm.card + 2 := by exact_mod_cast h1
    omega
  have hS_leP : S.card ≤ 3 * P.card + 4 := by
    have h1 : (Q_big.card : ℚ) ≤ 2 * (P_big.card : ℚ) + (P_sm.card : ℚ) + 2 := by
      linarith [(abs_le.mp hsum).1]
    have h1n : Q_big.card ≤ 2 * P_big.card + P_sm.card + 2 := by exact_mod_cast h1
    omega
  exact ⟨hdisj, hunion, hP_nn, hQ_np, by omega, by omega⟩

/-- Lift `lst22_lemma9_generalized_dirichlet` from `Fin N` to an arbitrary finset `S : Finset ι`. -/
theorem lst22_dirichlet_on_finset {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S P Q : Finset ι}
    (hPS : P ⊆ S) (hQS : Q ⊆ S) (hdisj : Disjoint P Q)
    {d t : Nat} (hdP : d ≤ P.card) (hdQ : d ≤ Q.card)
    (hP_nn : ∀ i ∈ P, 0 ≤ α i) (hQ_np : ∀ j ∈ Q, α j ≤ 0)
    (hbnd : ∀ i ∈ P ∪ Q, |α i| ≤ 1) (ht2 : 2 ≤ t) (ht2d : t ≤ 2 * d) :
    ∃ T : Finset ι, T ⊆ P ∪ Q ∧ T.Nonempty ∧ T.card ≤ t ∧
      |∑ i ∈ T, α i| ≤ 4 / ((t : ℚ) - 1) := by
  classical
  let e : ↥S ≃ Fin S.card := S.equivFin
  let α' : Fin S.card → ℚ := fun k => α (e.symm k).1
  let P' : Finset (Fin S.card) := P.attach.image fun x => e ⟨x.1, hPS x.2⟩
  let Q' : Finset (Fin S.card) := Q.attach.image fun x => e ⟨x.1, hQS x.2⟩
  have hdisj' : Disjoint P' Q' := by
    rw [Finset.disjoint_left]
    intro k hkP hkQ
    rcases Finset.mem_image.mp hkP with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hkQ with ⟨y, hy, heq⟩
    have hsub := e.injective heq
    have hval : y.1 = x.1 := congrArg (fun z : ↥S => z.1) hsub
    exact Finset.disjoint_left.mp hdisj x.2 (hval.symm ▸ y.2)
  have hdP' : d ≤ P'.card := by
    have hinj : Function.Injective (fun x : ↥P => e ⟨x.1, hPS x.2⟩) := fun x y h =>
      Subtype.ext (congrArg (fun z : ↥S => z.1) (e.injective h))
    rw [Finset.card_image_of_injective P.attach hinj, Finset.card_attach]; exact hdP
  have hdQ' : d ≤ Q'.card := by
    have hinj : Function.Injective (fun x : ↥Q => e ⟨x.1, hQS x.2⟩) := fun x y h =>
      Subtype.ext (congrArg (fun z : ↥S => z.1) (e.injective h))
    rw [Finset.card_image_of_injective Q.attach hinj, Finset.card_attach]; exact hdQ
  have hP'_nn : ∀ k ∈ P', 0 ≤ α' k := fun k hk => by
    rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
    simpa [α'] using hP_nn x.1 x.2
  have hQ'_np : ∀ k ∈ Q', α' k ≤ 0 := fun k hk => by
    rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
    simpa [α'] using hQ_np x.1 x.2
  have hbnd' : ∀ k ∈ P' ∪ Q', |α' k| ≤ 1 := fun k hk => by
    rcases Finset.mem_union.mp hk with hkP | hkQ
    · rcases Finset.mem_image.mp hkP with ⟨x, _, rfl⟩
      simpa [α'] using hbnd x.1 (Finset.mem_union_left Q x.2)
    · rcases Finset.mem_image.mp hkQ with ⟨x, _, rfl⟩
      simpa [α'] using hbnd x.1 (Finset.mem_union_right P x.2)
  obtain ⟨T', hT'_sub, hT'_ne, hT'_card, hT'_sum⟩ :=
    lst22_lemma9_generalized_dirichlet α' P' Q' hdisj' hdP' hdQ' hP'_nn hQ'_np hbnd' ht2 ht2d
  let f : Fin S.card → ι := fun k => (e.symm k).1
  have hf_inj : Function.Injective f := fun k₁ k₂ h =>
    e.symm.injective (Subtype.ext h)
  refine ⟨T'.image f, ?_, Finset.image_nonempty.mpr hT'_ne,
    (Finset.card_image_le).trans hT'_card, ?_⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    rcases Finset.mem_union.mp (hT'_sub hk) with hkP | hkQ
    · rcases Finset.mem_image.mp hkP with ⟨x, _, rfl⟩
      simp only [f, Equiv.symm_apply_apply]
      exact Finset.mem_union_left Q x.2
    · rcases Finset.mem_image.mp hkQ with ⟨x, _, rfl⟩
      simp only [f, Equiv.symm_apply_apply]
      exact Finset.mem_union_right P x.2
  · have hsum_eq : ∑ i ∈ T'.image f, α i = ∑ k ∈ T', α' k := by
      rw [Finset.sum_image (fun k₁ _ k₂ _ h => hf_inj h)]
    rw [hsum_eq]; exact hT'_sum

/-- Predicate for a pairwise-disjoint Phase-1 packing of `S` at target size `d`: every block
`A ∈ pack` is nonempty with `A.card ≤ d^{1/4}` and `|∑ i ∈ A, α i| ≤ 12 · A.card / d^{1/2}`. -/
def IsPhase1Pack {ι : Type} (α : ι → ℚ) (d : Nat) (S : Finset ι)
    (pack : Finset (Finset ι)) : Prop :=
  (∀ A ∈ pack, A ⊆ S ∧ A.Nonempty ∧ (A.card : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) ∧
    |∑ i ∈ A, (α i : ℝ)| ≤ 12 * (A.card : ℝ) / Real.sqrt d) ∧
  (pack : Set (Finset ι)).PairwiseDisjoint id

/-- Predicate for a pairwise-disjoint Phase-2 packing of `S₁` at target size `d`: every block
`B ∈ pack` is nonempty with `B.card ≤ d^{1/2}` and `|∑ i ∈ B, α i| ≤ 12 · B.card / d^{3/4}`. -/
def IsPhase2Pack {ι : Type} (α : ι → ℚ) (d : Nat) (S₁ : Finset ι)
    (pack : Finset (Finset ι)) : Prop :=
  (∀ B ∈ pack, B ⊆ S₁ ∧ B.Nonempty ∧ (B.card : ℝ) ≤ Real.sqrt d ∧
    |∑ i ∈ B, (α i : ℝ)| ≤ 12 * (B.card : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ)) ∧
  (pack : Set (Finset ι)).PairwiseDisjoint id

/-- **`Lemma 24` (`lst22_lemma24_depth3_halving`, `[E-TR22-5]`):**
Given preprocessed `S` (`(S.filter (|α ·| < 1/2)).card ≤ 2`, `∀ i ∈ S, |α i| ≤ 1`, `|∑ S| ≤ 1`)
with `65536 < d` and `S.card ≤ d`, and maximal Phase-1 / Phase-2 balanced remainders
`S₁ = S \ W₁`, `S₂ = S₁ \ W₂`, the final remainder satisfies `S₂.card ≤ d / 2`. -/
theorem lst22_lemma24_depth3_halving {ι : Type} [DecidableEq ι] (α : ι → ℚ) {d : Nat}
    (hd : 65536 < d) {S : Finset ι} (hSd : S.card ≤ d)
    (hbnd : ∀ i ∈ S, |α i| ≤ 1) (_hsum : |∑ i ∈ S, α i| ≤ 1)
    (hsmall : (S.filter fun i => |α i| < 1 / 2).card ≤ 2)
    {𝒫₁ : Finset (Finset ι)} (hP1 : IsPhase1Pack α d S 𝒫₁)
    (hP1_max : ∀ T ⊆ S \ 𝒫₁.biUnion id, T.Nonempty → (T.card : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) →
      12 * (T.card : ℝ) / Real.sqrt d < |∑ i ∈ T, (α i : ℝ)|)
    {W₁ : Finset ι} (hW1_sub : 𝒫₁.biUnion id ⊆ W₁) (_hW1_S : W₁ ⊆ S)
    {𝒫₂ : Finset (Finset ι)} (hP2 : IsPhase2Pack α d (S \ W₁) 𝒫₂)
    (hP2_max : ∀ T ⊆ (S \ W₁) \ 𝒫₂.biUnion id, T.Nonempty → (T.card : ℝ) ≤ Real.sqrt d →
      12 * (T.card : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ) < |∑ i ∈ T, (α i : ℝ)|)
    {W₂ : Finset ι} (hW2_sub : 𝒫₂.biUnion id ⊆ W₂) (_hW2_S1 : W₂ ⊆ S \ W₁)
    (hS2_sum : |∑ i ∈ (S \ W₁) \ W₂, α i| ≤ 1) :
    ((S \ W₁) \ W₂).card ≤ d / 2 := by
  let _ := hP1
  let _ := hP2
  by_contra hgt
  have hd₂_gt : d / 2 < ((S \ W₁) \ W₂).card := lt_of_not_ge hgt
  set S₂ := (S \ W₁) \ W₂
  have hS₂_S : S₂ ⊆ S := (Finset.sdiff_subset).trans Finset.sdiff_subset
  have hS₂_le_d : S₂.card ≤ d := (Finset.card_le_card hS₂_S).trans hSd
  have hsmall₂ : (S₂.filter fun i => |α i| < 1 / 2).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hS₂_S)).trans hsmall
  have hbnd₂ : ∀ i ∈ S₂, |α i| ≤ 1 := fun i hi => hbnd i (hS₂_S hi)
  obtain ⟨hdisj, hunion, hP_nn, hQ_np, hd3P, hd3Q⟩ :=
    lst22_preprocessed_pos_neg_cards α hbnd₂ hS2_sum hsmall₂
  set P := S₂.filter fun i => 0 ≤ α i
  set Q := S₂.filter fun i => α i < 0
  have hPS : P ⊆ S₂ := Finset.filter_subset _ _
  have hQS : Q ⊆ S₂ := Finset.filter_subset _ _
  obtain ⟨ht2, ht_le_d, ht_sqrt, hlt_8⟩ :=
    lst22_lemma24_sqrt_halving_bound (by omega : 18 ≤ d) hd₂_gt hS₂_le_d
  set d₃ := (S₂.card - 4) / 3
  set t := Nat.sqrt S₂.card
  have ht2d : t ≤ 2 * d₃ := by
    have hS₂_32 : 32768 < S₂.card := by omega
    have hsq : t ^ 2 ≤ S₂.card := by rw [Nat.pow_two]; exact Nat.sqrt_le S₂.card
    have ht_lt : t ≤ S₂.card / 4 := by
      have : t * 4 ≤ S₂.card := by
        nlinarith [show 4 ≤ t by exact Nat.le_sqrt.mpr (by omega)]
      omega
    omega
  obtain ⟨T, hT_sub, hT_ne, hT_card, hT_sum⟩ := lst22_dirichlet_on_finset α hPS hQS hdisj
    hd3P hd3Q hP_nn hQ_np (fun i hi => hbnd₂ i (hunion ▸ hi)) ht2 ht2d
  have hT_S₂ : T ⊆ S₂ := hunion ▸ hT_sub
  have hT_real_sum : |∑ i ∈ T, (α i : ℝ)| < 12 / Real.sqrt d := by
    have hT_q : |∑ i ∈ T, (α i : ℝ)| ≤ (4 : ℝ) / ((t : ℝ) - 1) := by
      have hr : (|∑ i ∈ T, α i| : ℝ) ≤ ((4 / ((t : ℚ) - 1) : ℚ) : ℝ) := by exact_mod_cast hT_sum
      simpa using hr
    exact hT_q.trans_lt (lst22_lemma24_rat_bound (by omega : 0 < d) ht2 hlt_8)
  have hT_P1_sub : T ⊆ S \ 𝒫₁.biUnion id := by
    intro i hi
    have hiS₂ := hT_S₂ hi
    have hiS₁ := (Finset.mem_sdiff.mp hiS₂).1
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hiS₁).1, fun hu =>
      (Finset.mem_sdiff.mp hiS₁).2 (hW1_sub hu)⟩
  have hT_P2_sub : T ⊆ (S \ W₁) \ 𝒫₂.biUnion id := by
    intro i hi
    have hiS₂ := hT_S₂ hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hiS₂).1, fun hu =>
      (Finset.mem_sdiff.mp hiS₂).2 (hW2_sub hu)⟩
  have hT_card_pos : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT_ne
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hd_34_pos : 0 < (d : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  by_cases hle14 : (T.card : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ)
  · have hstrict := hP1_max T hT_P1_sub hT_ne hle14
    have hle12 : 12 / Real.sqrt d ≤ 12 * (T.card : ℝ) / Real.sqrt d :=
      div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
    linarith
  · have hgt14 : (d : ℝ) ^ (1 / 4 : ℝ) < (T.card : ℝ) := lt_of_not_ge hle14
    have hT_sqrt : (T.card : ℝ) ≤ Real.sqrt d :=
      (show (T.card : ℝ) ≤ (t : ℝ) by exact_mod_cast hT_card).trans ht_sqrt
    have hstrict := hP2_max T hT_P2_sub hT_ne hT_sqrt
    have hmul : (12 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) < 12 * (T.card : ℝ) := by linarith
    have h12_lt : 12 / Real.sqrt d < 12 * (T.card : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ) := by
      have hsqrt_eq : Real.sqrt d = (d : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow d
      rw [hsqrt_eq, div_lt_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _) hd_34_pos]
      have hlhs : 12 * (d : ℝ) ^ (3 / 4 : ℝ) = 12 * (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, mul_comm ((d : ℝ) ^ (1 / 4 : ℝ)), rpow_half_mul_quarter hd_nn]
      rw [hlhs]
      exact mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos (by positivity) _)
    linarith

private theorem exists_max_phase1_pack {ι : Type} [DecidableEq ι] (α : ι → ℚ) (d : Nat)
    (S : Finset ι) :
    ∃ 𝒫₁ : Finset (Finset ι), IsPhase1Pack α d S 𝒫₁ ∧
      ∀ T ⊆ S \ 𝒫₁.biUnion id, T.Nonempty → (T.card : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) →
        12 * (T.card : ℝ) / Real.sqrt d < |∑ i ∈ T, (α i : ℝ)| := by
  classical
  let valid := S.powerset.powerset.filter fun pack : Finset (Finset ι) =>
    (∀ A ∈ pack, A ⊆ S ∧ A.Nonempty ∧ (A.card : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) ∧
      |∑ i ∈ A, (α i : ℝ)| ≤ 12 * (A.card : ℝ) / Real.sqrt d) ∧
    (pack : Set (Finset ι)).PairwiseDisjoint id
  have hne_valid : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ h => absurd h (Finset.notMem_empty _), by rw [Finset.coe_empty]; exact Set.pairwiseDisjoint_empty⟩⟩
  obtain ⟨𝒫₁, h𝒫₁_mem, h𝒫₁_max⟩ := Finset.exists_max_image valid
    (fun pack : Finset (Finset ι) => (pack.biUnion id).card) hne_valid
  have hP1_cond := (Finset.mem_filter.mp h𝒫₁_mem).2
  refine ⟨𝒫₁, hP1_cond, fun T hTS hTne hTcard => ?_⟩
  by_contra hnot
  have hTle : |∑ i ∈ T, (α i : ℝ)| ≤ 12 * (T.card : ℝ) / Real.sqrt d := le_of_not_gt hnot
  have hT_sub_S : T ⊆ S := hTS.trans Finset.sdiff_subset
  have hT_disj : ∀ A ∈ 𝒫₁, Disjoint T A := fun A hA => by
    rw [Finset.disjoint_left]
    intro i hiT hiA
    exact (Finset.mem_sdiff.mp (hTS hiT)).2 (Finset.mem_biUnion.mpr ⟨A, hA, hiA⟩)
  have hT_nmem : T ∉ 𝒫₁ := fun hmem => by
    obtain ⟨i, hi⟩ := hTne
    exact Finset.disjoint_left.mp (hT_disj T hmem) hi hi
  let 𝒫₁' := insert T 𝒫₁
  have h𝒫₁'_mem : 𝒫₁' ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact Finset.mem_powerset.mpr hT_sub_S
      · exact Finset.mem_powerset.mpr (hP1_cond.1 A hA).1
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact ⟨hT_sub_S, hTne, hTcard, hTle⟩
      · exact hP1_cond.1 A hA
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hP1_cond.2, fun A hA _ => ?_⟩
      exact hT_disj A (Finset.mem_coe.mp hA)
  have hlt_card : (𝒫₁.biUnion id).card < (𝒫₁'.biUnion id).card := by
    rw [Finset.biUnion_insert, id_eq]
    obtain ⟨i₀, hi₀⟩ := hTne
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_right]
    exact ⟨i₀, Finset.mem_union_left _ hi₀, (Finset.mem_sdiff.mp (hTS hi₀)).2⟩
  exact absurd (h𝒫₁_max 𝒫₁' h𝒫₁'_mem) (not_le_of_gt hlt_card)

private theorem exists_max_phase2_pack {ι : Type} [DecidableEq ι] (α : ι → ℚ) (d : Nat)
    (S₁ : Finset ι) :
    ∃ 𝒫₂ : Finset (Finset ι), IsPhase2Pack α d S₁ 𝒫₂ ∧
      ∀ T ⊆ S₁ \ 𝒫₂.biUnion id, T.Nonempty → (T.card : ℝ) ≤ Real.sqrt d →
        12 * (T.card : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ) < |∑ i ∈ T, (α i : ℝ)| := by
  classical
  let valid := S₁.powerset.powerset.filter fun pack : Finset (Finset ι) =>
    (∀ B ∈ pack, B ⊆ S₁ ∧ B.Nonempty ∧ (B.card : ℝ) ≤ Real.sqrt d ∧
      |∑ i ∈ B, (α i : ℝ)| ≤ 12 * (B.card : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ)) ∧
    (pack : Set (Finset ι)).PairwiseDisjoint id
  have hne_valid : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ h => absurd h (Finset.notMem_empty _), by rw [Finset.coe_empty]; exact Set.pairwiseDisjoint_empty⟩⟩
  obtain ⟨𝒫₂, h𝒫₂_mem, h𝒫₂_max⟩ := Finset.exists_max_image valid
    (fun pack : Finset (Finset ι) => (pack.biUnion id).card) hne_valid
  have hP2_cond := (Finset.mem_filter.mp h𝒫₂_mem).2
  refine ⟨𝒫₂, hP2_cond, fun T hTS hTne hTcard => ?_⟩
  by_contra hnot
  have hTle : |∑ i ∈ T, (α i : ℝ)| ≤ 12 * (T.card : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ) := le_of_not_gt hnot
  have hT_sub_S1 : T ⊆ S₁ := hTS.trans Finset.sdiff_subset
  have hT_disj : ∀ B ∈ 𝒫₂, Disjoint T B := fun B hB => by
    rw [Finset.disjoint_left]
    intro i hiT hiB
    exact (Finset.mem_sdiff.mp (hTS hiT)).2 (Finset.mem_biUnion.mpr ⟨B, hB, hiB⟩)
  let 𝒫₂' := insert T 𝒫₂
  have h𝒫₂'_mem : 𝒫₂' ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact Finset.mem_powerset.mpr hT_sub_S1
      · exact Finset.mem_powerset.mpr (hP2_cond.1 B hB).1
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact ⟨hT_sub_S1, hTne, hTcard, hTle⟩
      · exact hP2_cond.1 B hB
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hP2_cond.2, fun B hB _ => ?_⟩
      exact hT_disj B (Finset.mem_coe.mp hB)
  have hlt_card : (𝒫₂.biUnion id).card < (𝒫₂'.biUnion id).card := by
    rw [Finset.biUnion_insert, id_eq]
    obtain ⟨i₀, hi₀⟩ := hTne
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_right]
    exact ⟨i₀, Finset.mem_union_left _ hi₀, (Finset.mem_sdiff.mp (hTS hi₀)).2⟩
  exact absurd (h𝒫₂_max 𝒫₂' h𝒫₂'_mem) (not_le_of_gt hlt_card)

private theorem theorem23_preprocessed_aux {n : Nat} :
    ∀ {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}, S.Nonempty →
      S.card ≤ n → (∀ i ∈ S, |α i| ≤ 1) → |∑ i ∈ S, α i| ≤ 1 →
      (S.filter fun i => |α i| < 1 / 2).card ≤ 2 →
      ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ 3 ∧
        (T.nodeBias α : ℝ) ≤ 65536 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro ι _ α S hS hSn hbnd hsum hsmall
      have hn_pos : 0 < n := lt_of_lt_of_le (Finset.card_pos.mpr hS) hSn
      by_cases hbase : n ≤ 65536
      · obtain ⟨T, hVT, hDT, hnb⟩ := depthOneTreeOn α hS
        refine ⟨T, hVT, hDT.trans (by omega), ?_⟩
        have hnb_r : (T.nodeBias α : ℝ) ≤ S.card := by
          have h1 : T.nodeBias α ≤ ∑ _i ∈ S, (1 : ℚ) :=
            hnb.trans (Finset.sum_le_sum fun i hi => hbnd i hi)
          have h2 : (T.nodeBias α : ℝ) ≤ ((∑ _i ∈ S, (1 : ℚ) : ℚ) : ℝ) := by exact_mod_cast h1
          simpa using h2
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast hn_pos) (by positivity)
        have hSn_r : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
        have hn_le : (n : ℝ) ≤ 65536 := by exact_mod_cast hbase
        nlinarith
      · have hn_gt : 65536 < n := lt_of_not_ge hbase
        have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have hn_14_gt16 : (16 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h16_4 : (16 : ℝ) ^ 4 < (n : ℝ) := by exact_mod_cast (by omega : 65536 < n)
          rw [← rpow_quarter_pow_four hn_r_pos.le] at h16_4
          exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h16_4
        have hn_12_gt256 : (256 : ℝ) < Real.sqrt n := by
          have : (256 : ℝ) ^ 2 < (n : ℝ) := by exact_mod_cast (by omega : 65536 < n)
          rw [← Real.sq_sqrt hn_r_pos.le] at this
          exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
        obtain ⟨𝒫₁, hP1, hP1_max⟩ := exists_max_phase1_pack α n S
        obtain ⟨W₁, hW1_sub, hW1_S, hW1_L1, hW1_sum, hS1_sum⟩ :=
          lst22_lemma22_balancing α hbnd hsum (𝒫₁.biUnion id) (by
            intro i hi; rcases Finset.mem_biUnion.mp hi with ⟨A, hA, hiA⟩; exact (hP1.1 A hA).1 hiA)
        let S₁ := S \ W₁
        obtain ⟨𝒫₂, hP2, hP2_max⟩ := exists_max_phase2_pack α n S₁
        have hbnd_S1 : ∀ i ∈ S₁, |α i| ≤ 1 := fun i hi => hbnd i (Finset.sdiff_subset hi)
        obtain ⟨W₂, hW2_sub, hW2_S1, hW2_L1, hW2_sum, hS2_sum⟩ :=
          lst22_lemma22_balancing α hbnd_S1 hS1_sum (𝒫₂.biUnion id) (by
            intro i hi; rcases Finset.mem_biUnion.mp hi with ⟨B, hB, hiB⟩; exact (hP2.1 B hB).1 hiB)
        let S₂ := S₁ \ W₂
        have hS2_card : S₂.card ≤ n / 2 :=
          lst22_lemma24_depth3_halving α hn_gt hSn hbnd hsum hsmall hP1 hP1_max hW1_sub hW1_S
            hP2 hP2_max hW2_sub hW2_S1 hS2_sum
        have hT1_ex : W₁.Nonempty → ∃ T₁ : WTree ι, T₁.ValidOn W₁ ∧ T₁.depth ≤ 3 ∧
            (T₁.nodeBias α : ℝ) ≤ 25 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          intro hW1_ne
          let W1' := W₁ \ 𝒫₁.biUnion id
          let K₁ := (𝒫₁.image (fun A => A)) ∪ (W1'.image (fun a => ({a} : Finset ι)))
          have hP1_cov_K : 𝒫₁.biUnion id ∪ W1' = W₁ :=
            Finset.union_sdiff_of_subset hW1_sub
          let P₁k : Finset ι → Finset ι := id
          have hK1_ne : K₁.Nonempty := by
            obtain ⟨i, hi⟩ := hW1_ne
            rw [← hP1_cov_K, Finset.mem_union] at hi
            rcases hi with hbi | hw1'
            · rcases Finset.mem_biUnion.mp hbi with ⟨A, hA, _⟩
              exact ⟨A, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩)⟩
            · exact ⟨{i}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hw1', rfl⟩)⟩
          have hK1_blk_ne : ∀ B ∈ K₁, (P₁k B).Nonempty := fun B hB => by
            rcases Finset.mem_union.mp hB with hB1 | hB2
            · rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩; exact (hP1.1 A hA).2.1
            · rcases Finset.mem_image.mp hB2 with ⟨a, _, rfl⟩; exact Finset.singleton_nonempty a
          have hK1_disj : ∀ B₁ ∈ K₁, ∀ B₂ ∈ K₁, B₁ ≠ B₂ → Disjoint (P₁k B₁) (P₁k B₂) := by
            intro B₁ hB1 B₂ hB2 hne
            rcases Finset.mem_union.mp hB1 with hB1a | hB1b <;> rcases Finset.mem_union.mp hB2 with hB2a | hB2b
            · rcases Finset.mem_image.mp hB1a with ⟨A₁, hA1, rfl⟩
              rcases Finset.mem_image.mp hB2a with ⟨A₂, hA2, rfl⟩
              exact hP1.2 hA1 hA2 hne
            · rcases Finset.mem_image.mp hB1a with ⟨A₁, hA1, rfl⟩
              rcases Finset.mem_image.mp hB2b with ⟨a₂, ha2, rfl⟩
              dsimp only [P₁k, id_eq]
              rw [Finset.disjoint_singleton_right]
              intro ha1
              exact (Finset.mem_sdiff.mp ha2).2 (Finset.mem_biUnion.mpr ⟨A₁, hA1, ha1⟩)
            · rcases Finset.mem_image.mp hB1b with ⟨a₁, ha1, rfl⟩
              rcases Finset.mem_image.mp hB2a with ⟨A₂, hA2, rfl⟩
              dsimp only [P₁k, id_eq]
              rw [Finset.disjoint_singleton_left]
              intro ha2
              exact (Finset.mem_sdiff.mp ha1).2 (Finset.mem_biUnion.mpr ⟨A₂, hA2, ha2⟩)
            · rcases Finset.mem_image.mp hB1b with ⟨a₁, _, rfl⟩
              rcases Finset.mem_image.mp hB2b with ⟨a₂, _, rfl⟩
              exact Finset.disjoint_singleton.mpr fun h => hne (by subst h; rfl)
          have hK1_cov : K₁.biUnion P₁k = W₁ := by
            rw [← hP1_cov_K]
            ext i
            rw [Finset.mem_biUnion, Finset.mem_union, Finset.mem_biUnion]
            constructor
            · rintro ⟨B, hB, hiB⟩
              rcases Finset.mem_union.mp hB with hB1 | hB2
              · rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩; exact Or.inl ⟨A, hA, hiB⟩
              · rcases Finset.mem_image.mp hB2 with ⟨a, ha, rfl⟩
                dsimp only [P₁k, id_eq] at hiB
                rw [Finset.mem_singleton] at hiB
                exact Or.inr (hiB ▸ ha)
            · rintro (⟨A, hA, hiA⟩ | ha)
              · exact ⟨A, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩), hiA⟩
              · exact ⟨{i}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, ha, rfl⟩),
                  Finset.mem_singleton_self i⟩
          let grp₁ : Finset ι → ℚ := fun B => ∑ i ∈ B, α i
          have hgrp₁_bnd : ∀ B ∈ K₁, |grp₁ B| ≤ 1 := by
            intro B hB
            rcases Finset.mem_union.mp hB with hB1 | hB2
            · rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩
              have hA_r := (hP1.1 A hA).2.2.2
              have hA_c := (hP1.1 A hA).2.2.1
              have hle : |∑ i ∈ A, (α i : ℝ)| ≤ 12 / (n : ℝ) ^ (1 / 4 : ℝ) := by
                have hsqrt_eq : Real.sqrt n = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_r_pos]; norm_num
                have hp : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_r_pos _
                calc |∑ i ∈ A, (α i : ℝ)|
                    ≤ 12 * (A.card : ℝ) / Real.sqrt n := hA_r
                  _ ≤ 12 * (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt n :=
                      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
                  _ = 12 / (n : ℝ) ^ (1 / 4 : ℝ) := by
                      rw [hsqrt_eq]; have := hp.ne'; field_simp
              have hlt1 : |∑ i ∈ A, (α i : ℝ)| ≤ 1 := hle.trans (by
                rw [div_le_one (Real.rpow_pos_of_pos hn_r_pos _)]; linarith)
              exact_mod_cast hlt1
            · rcases Finset.mem_image.mp hB2 with ⟨a, ha, rfl⟩
              simpa [grp₁] using hbnd a (hW1_S (Finset.sdiff_subset ha))
          have hgrp₁_sum : |∑ B ∈ K₁, grp₁ B| ≤ 1 := by
            have heq : ∑ B ∈ K₁, grp₁ B = ∑ i ∈ W₁, α i := by
              rw [← hK1_cov, Finset.sum_biUnion]
              · exact Finset.sum_congr rfl fun B _ => rfl
              · exact hK1_disj
            rw [heq]; exact hW1_sum
          have hK1_L1 : ∑ B ∈ K₁, |(grp₁ B : ℝ)| ≤ 25 * (n : ℝ) ^ (1 / 2 : ℝ) := by
            have hdisj_img : Disjoint (𝒫₁.image (fun A => A)) (W1'.image (fun a => ({a} : Finset ι))) := by
              rw [Finset.disjoint_left]
              intro B hB1 hB2
              rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩
              rcases Finset.mem_image.mp hB2 with ⟨a, ha, heq⟩
              have haA : a ∈ A := heq ▸ Finset.mem_singleton_self a
              exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr ⟨A, hA, haA⟩)
            have hsum_split : ∑ B ∈ K₁, |(grp₁ B : ℝ)| =
                ∑ A ∈ 𝒫₁, |∑ i ∈ A, (α i : ℝ)| + ∑ a ∈ W1', |(α a : ℝ)| := by
              dsimp only [K₁]
              rw [Finset.sum_union hdisj_img, Finset.sum_image (fun A _ B _ h => h),
                Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
              congr 1
              · refine Finset.sum_congr rfl fun A _ => by simp [grp₁]
              · refine Finset.sum_congr rfl fun a _ => by simp [grp₁]
            have hP1_sum_abs : ∑ A ∈ 𝒫₁, |∑ i ∈ A, (α i : ℝ)| ≤ 12 * Real.sqrt n := by
              have h1 : ∑ A ∈ 𝒫₁, |∑ i ∈ A, (α i : ℝ)| ≤ ∑ A ∈ 𝒫₁, 12 * (A.card : ℝ) / Real.sqrt n :=
                Finset.sum_le_sum fun A hA => (hP1.1 A hA).2.2.2
              have h2 : (∑ A ∈ 𝒫₁, 12 * (A.card : ℝ) / Real.sqrt n) =
                  12 * ((𝒫₁.biUnion id).card : ℝ) / Real.sqrt n := by
                rw [Finset.card_biUnion (fun A hA B hB hne => hP1.2 hA hB hne)]
                push_cast
                simp only [id_eq, Finset.mul_sum, ← Finset.sum_div]
              have h3 : ((𝒫₁.biUnion id).card : ℝ) ≤ (n : ℝ) := by
                have hc : (𝒫₁.biUnion id).card ≤ S.card := Finset.card_le_card (by
                  intro i hi; rcases Finset.mem_biUnion.mp hi with ⟨A, hA, hiA⟩; exact (hP1.1 A hA).1 hiA)
                exact_mod_cast hc.trans hSn
              have h4 : 12 * ((𝒫₁.biUnion id).card : ℝ) / Real.sqrt n ≤ 12 * (n : ℝ) / Real.sqrt n :=
                div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg n)
              have h5 : 12 * (n : ℝ) / Real.sqrt n = 12 * Real.sqrt n := by
                nth_rw 1 [← Real.sq_sqrt hn_r_pos.le]
                field_simp [Real.sqrt_ne_zero'.mpr hn_r_pos]
              linarith
            have hW1'_L1 : ∑ a ∈ W1', |(α a : ℝ)| ≤ |∑ A ∈ 𝒫₁, ∑ i ∈ A, (α i : ℝ)| + 1 := by
              have hq : ∑ a ∈ W1', |α a| ≤ |∑ i ∈ 𝒫₁.biUnion id, α i| + 1 := hW1_L1
              have hbi : ∑ i ∈ 𝒫₁.biUnion id, α i = ∑ A ∈ 𝒫₁, ∑ i ∈ A, α i := by
                rw [Finset.sum_biUnion (fun A hA B hB hne => hP1.2 hA hB hne)]; rfl
              rw [hbi] at hq
              have hr : ((∑ a ∈ W1', |α a| : ℚ) : ℝ) ≤
                  ((|∑ A ∈ 𝒫₁, ∑ i ∈ A, α i| + 1 : ℚ) : ℝ) := by exact_mod_cast hq
              simpa using hr
            have htri : |∑ A ∈ 𝒫₁, ∑ i ∈ A, (α i : ℝ)| ≤ ∑ A ∈ 𝒫₁, |∑ i ∈ A, (α i : ℝ)| := by
              simpa using Finset.abs_sum_le_sum_abs (fun A => ∑ i ∈ A, (α i : ℝ)) 𝒫₁
            rw [Real.sqrt_eq_rpow] at hP1_sum_abs
            have h12_nn : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow]; linarith
            rw [hsum_split]
            linarith
          obtain ⟨T', hVT', hDT', hnbT'⟩ := lst22_lemma20_balanced_tree grp₁ hK1_ne (by omega : 1 ≤ 2)
            (25 * (n : ℝ) ^ (1 / 2 : ℝ)) hgrp₁_bnd hK1_L1 hgrp₁_sum
          have hb1_r : (T'.nodeBias grp₁ : ℝ) ≤ 25 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            have h25 : (25 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / (2 : Nat) : ℝ) =
                5 * (n : ℝ) ^ (1 / 4 : ℝ) := by
              rw [Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
              have h5 : (25 : ℝ) ^ (1 / 2 : ℝ) = 5 := by
                rw [show (25 : ℝ) = 5 ^ 2 by norm_num, ← Real.rpow_natCast 5 2,
                  ← Real.rpow_mul (by norm_num)]
                norm_num
              have hq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_mul hn_r_pos.le]; norm_num
              rw [h5, hq]
            rw [h25] at hnbT'
            have hnn14 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hn_r_pos.le _
            linarith
          have hsub_ex : ∀ B ∈ K₁, ∃ subB : WTree ι, subB.ValidOn (P₁k B) ∧ subB.depth ≤ 1 ∧
              (subB.nodeBias α : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
            intro B hB
            obtain ⟨TB, hVB, hDB, hnbB⟩ := depthOneTreeOn α (hK1_blk_ne B hB)
            refine ⟨TB, hVB, hDB, ?_⟩
            rcases Finset.mem_union.mp hB with hB1 | hB2
            · rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩
              have hle_c : TB.nodeBias α ≤ A.card := by
                have h1 : TB.nodeBias α ≤ ∑ _i ∈ A, (1 : ℚ) :=
                  hnbB.trans (Finset.sum_le_sum fun i hi => hbnd i ((hP1.1 A hA).1 hi))
                simpa using h1
              have hr : (TB.nodeBias α : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hle_c
              exact hr.trans (hP1.1 A hA).2.2.1
            · rcases Finset.mem_image.mp hB2 with ⟨a, ha, rfl⟩
              have hle1 : TB.nodeBias α ≤ 1 := by
                dsimp only [P₁k, id_eq] at hnbB
                have h1 : TB.nodeBias α ≤ |α a| := by simpa using hnbB
                exact h1.trans (hbnd a (hW1_S (Finset.sdiff_subset ha)))
              have hr : (TB.nodeBias α : ℝ) ≤ 1 := by exact_mod_cast hle1
              linarith
          obtain ⟨i₀, _⟩ := hW1_ne
          let sub : Finset ι → WTree ι := fun B =>
            if hB : B ∈ K₁ then (hsub_ex B hB).choose else .leaf i₀
          have hVsub : ∀ B ∈ K₁, (sub B).ValidOn (P₁k B) := fun B hB => by
            dsimp only [sub]; rw [dite_eq_left hB]; exact (hsub_ex B hB).choose_spec.1
          have hDsub : ∀ B ∈ K₁, (sub B).depth ≤ 1 := fun B hB => by
            dsimp only [sub]; rw [dite_eq_left hB]; exact (hsub_ex B hB).choose_spec.2.1
          have hnb_sub_r : ∀ B ∈ K₁, ((sub B).nodeBias α : ℝ) ≤ 25 * (n : ℝ) ^ (1 / 4 : ℝ) :=
            fun B hB => by
              dsimp only [sub]; rw [dite_eq_left hB]
              have hle := (hsub_ex B hB).choose_spec.2.2
              linarith
          let S_img₁ : Finset ℚ := K₁.image (fun B => (sub B).nodeBias α)
          have hS_img₁_ne : S_img₁.Nonempty := Finset.image_nonempty.mpr hK1_ne
          let b₁' : ℚ := S_img₁.max' hS_img₁_ne
          have hb₁'_nn : 0 ≤ b₁' := by
            obtain ⟨B₀, hB₀⟩ := hK1_ne
            exact (WTree.nodeBias_nonneg α (sub B₀)).trans
              (Finset.le_max' S_img₁ ((sub B₀).nodeBias α) (Finset.mem_image.mpr ⟨B₀, hB₀, rfl⟩))
          have hb₁'_le : ∀ B ∈ K₁, (sub B).nodeBias α ≤ b₁' := fun B hB =>
            Finset.le_max' S_img₁ ((sub B).nodeBias α) (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
          have hb₁'_real : (b₁' : ℝ) ≤ 25 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            obtain ⟨B, hB, hBeq⟩ := Finset.mem_image.mp (Finset.max'_mem S_img₁ hS_img₁_ne)
            change ((S_img₁.max' hS_img₁_ne : ℚ) : ℝ) ≤ _
            rw [← hBeq]
            exact hnb_sub_r B hB
          obtain ⟨T₁, hVT1, hDT1, hnbT1⟩ := (lst22_lemma18_grouping_paste α P₁k hK1_blk_ne
            hK1_disj hK1_cov).1 (WTree.nodeBias_nonneg grp₁ T') hb₁'_nn T' hVT' hDT' le_rfl
            sub hVsub hDsub hb₁'_le
          refine ⟨T₁, hVT1, by omega, ?_⟩
          have hr : (T₁.nodeBias α : ℝ) ≤ max ((T'.nodeBias grp₁ : ℚ) : ℝ) (b₁' : ℝ) := by
            have hq : (T₁.nodeBias α : ℝ) ≤ ((max (T'.nodeBias grp₁) b₁' : ℚ) : ℝ) := by
              exact_mod_cast hnbT1
            simpa using hq
          exact hr.trans (max_le hb1_r hb₁'_real)
        have hT2_ex : W₂.Nonempty → ∃ T₂ : WTree ι, T₂.ValidOn W₂ ∧ T₂.depth ≤ 3 ∧
            (T₂.nodeBias α : ℝ) ≤ 25 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          intro hW2_ne
          let W2' := W₂ \ 𝒫₂.biUnion id
          let K₂ := (𝒫₂.image (fun B => B)) ∪ (W2'.image (fun b => ({b} : Finset ι)))
          have hP2_cov_K : 𝒫₂.biUnion id ∪ W2' = W₂ :=
            Finset.union_sdiff_of_subset hW2_sub
          let P₂k : Finset ι → Finset ι := id
          have hK2_ne : K₂.Nonempty := by
            obtain ⟨i, hi⟩ := hW2_ne
            rw [← hP2_cov_K, Finset.mem_union] at hi
            rcases hi with hbi | hw2'
            · rcases Finset.mem_biUnion.mp hbi with ⟨B, hB, _⟩
              exact ⟨B, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B, hB, rfl⟩)⟩
            · exact ⟨{i}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hw2', rfl⟩)⟩
          have hK2_blk_ne : ∀ B ∈ K₂, (P₂k B).Nonempty := fun B hB => by
            rcases Finset.mem_union.mp hB with hB1 | hB2
            · rcases Finset.mem_image.mp hB1 with ⟨B', hB', rfl⟩; exact (hP2.1 B' hB').2.1
            · rcases Finset.mem_image.mp hB2 with ⟨b, _, rfl⟩; exact Finset.singleton_nonempty b
          have hK2_disj : ∀ B₁ ∈ K₂, ∀ B₂ ∈ K₂, B₁ ≠ B₂ → Disjoint (P₂k B₁) (P₂k B₂) := by
            intro B₁ hB1 B₂ hB2 hne
            rcases Finset.mem_union.mp hB1 with hB1a | hB1b <;> rcases Finset.mem_union.mp hB2 with hB2a | hB2b
            · rcases Finset.mem_image.mp hB1a with ⟨A₁, hA1, rfl⟩
              rcases Finset.mem_image.mp hB2a with ⟨A₂, hA2, rfl⟩
              exact hP2.2 hA1 hA2 hne
            · rcases Finset.mem_image.mp hB1a with ⟨A₁, hA1, rfl⟩
              rcases Finset.mem_image.mp hB2b with ⟨a₂, ha2, rfl⟩
              dsimp only [P₂k, id_eq]
              rw [Finset.disjoint_singleton_right]
              intro ha1
              exact (Finset.mem_sdiff.mp ha2).2 (Finset.mem_biUnion.mpr ⟨A₁, hA1, ha1⟩)
            · rcases Finset.mem_image.mp hB1b with ⟨a₁, ha1, rfl⟩
              rcases Finset.mem_image.mp hB2a with ⟨A₂, hA2, rfl⟩
              dsimp only [P₂k, id_eq]
              rw [Finset.disjoint_singleton_left]
              intro ha2
              exact (Finset.mem_sdiff.mp ha1).2 (Finset.mem_biUnion.mpr ⟨A₂, hA2, ha2⟩)
            · rcases Finset.mem_image.mp hB1b with ⟨a₁, _, rfl⟩
              rcases Finset.mem_image.mp hB2b with ⟨a₂, _, rfl⟩
              exact Finset.disjoint_singleton.mpr fun h => hne (by subst h; rfl)
          have hK2_cov : K₂.biUnion P₂k = W₂ := by
            rw [← hP2_cov_K]
            ext i
            rw [Finset.mem_biUnion, Finset.mem_union, Finset.mem_biUnion]
            constructor
            · rintro ⟨B, hB, hiB⟩
              rcases Finset.mem_union.mp hB with hB1 | hB2
              · rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩; exact Or.inl ⟨A, hA, hiB⟩
              · rcases Finset.mem_image.mp hB2 with ⟨a, ha, rfl⟩
                dsimp only [P₂k, id_eq] at hiB
                rw [Finset.mem_singleton] at hiB
                exact Or.inr (hiB ▸ ha)
            · rintro (⟨A, hA, hiA⟩ | ha)
              · exact ⟨A, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩), hiA⟩
              · exact ⟨{i}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, ha, rfl⟩),
                  Finset.mem_singleton_self i⟩
          let grp₂ : Finset ι → ℚ := fun B => ∑ i ∈ B, α i
          have hK2_L1 : ∑ B ∈ K₂, |(grp₂ B : ℝ)| ≤ 25 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            have hdisj_img : Disjoint (𝒫₂.image (fun B => B)) (W2'.image (fun b => ({b} : Finset ι))) := by
              rw [Finset.disjoint_left]
              intro B hB1 hB2
              rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩
              rcases Finset.mem_image.mp hB2 with ⟨a, ha, heq⟩
              have haA : a ∈ A := heq ▸ Finset.mem_singleton_self a
              exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr ⟨A, hA, haA⟩)
            have hsum_split : ∑ B ∈ K₂, |(grp₂ B : ℝ)| =
                ∑ B ∈ 𝒫₂, |∑ i ∈ B, (α i : ℝ)| + ∑ b ∈ W2', |(α b : ℝ)| := by
              dsimp only [K₂]
              rw [Finset.sum_union hdisj_img, Finset.sum_image (fun A _ B _ h => h),
                Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
              congr 1
              · refine Finset.sum_congr rfl fun A _ => by simp [grp₂]
              · refine Finset.sum_congr rfl fun a _ => by simp [grp₂]
            have hP2_sum_abs : ∑ B ∈ 𝒫₂, |∑ i ∈ B, (α i : ℝ)| ≤ 12 * (n : ℝ) ^ (1 / 4 : ℝ) := by
              have h1 : ∑ B ∈ 𝒫₂, |∑ i ∈ B, (α i : ℝ)| ≤
                  ∑ B ∈ 𝒫₂, 12 * (B.card : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) :=
                Finset.sum_le_sum fun B hB => (hP2.1 B hB).2.2.2
              have h2 : (∑ B ∈ 𝒫₂, 12 * (B.card : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ)) =
                  12 * ((𝒫₂.biUnion id).card : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) := by
                rw [Finset.card_biUnion (fun A hA B hB hne => hP2.2 hA hB hne)]
                push_cast
                simp only [id_eq, Finset.mul_sum, ← Finset.sum_div]
              have h3 : ((𝒫₂.biUnion id).card : ℝ) ≤ (n : ℝ) := by
                have hc : (𝒫₂.biUnion id).card ≤ S.card := Finset.card_le_card (by
                  intro i hi; rcases Finset.mem_biUnion.mp hi with ⟨B, hB, hiB⟩
                  exact Finset.sdiff_subset ((hP2.1 B hB).1 hiB))
                exact_mod_cast hc.trans hSn
              have hd34_pos : 0 < (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hn_r_pos _
              have h4 : 12 * ((𝒫₂.biUnion id).card : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) ≤
                  12 * (n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hd34_pos.le
              have h5 : 12 * (n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) = 12 * (n : ℝ) ^ (1 / 4 : ℝ) := by
                nth_rw 1 [← rpow_three_quarters_mul_quarter hn_r_pos.le]
                have hne34 : (n : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := hd34_pos.ne'
                field_simp
              linarith
            have hW2'_L1 : ∑ b ∈ W2', |(α b : ℝ)| ≤ |∑ B ∈ 𝒫₂, ∑ i ∈ B, (α i : ℝ)| + 1 := by
              have hq : ∑ b ∈ W2', |α b| ≤ |∑ i ∈ 𝒫₂.biUnion id, α i| + 1 := hW2_L1
              have hbi : ∑ i ∈ 𝒫₂.biUnion id, α i = ∑ B ∈ 𝒫₂, ∑ i ∈ B, α i := by
                rw [Finset.sum_biUnion (fun A hA B hB hne => hP2.2 hA hB hne)]; rfl
              rw [hbi] at hq
              have hr : ((∑ b ∈ W2', |α b| : ℚ) : ℝ) ≤
                  ((|∑ B ∈ 𝒫₂, ∑ i ∈ B, α i| + 1 : ℚ) : ℝ) := by exact_mod_cast hq
              simpa using hr
            have htri : |∑ B ∈ 𝒫₂, ∑ i ∈ B, (α i : ℝ)| ≤ ∑ B ∈ 𝒫₂, |∑ i ∈ B, (α i : ℝ)| := by
              simpa using Finset.abs_sum_le_sum_abs (fun B => ∑ i ∈ B, (α i : ℝ)) 𝒫₂
            rw [hsum_split]
            linarith
          obtain ⟨T', hVT', hDT', hnbT'⟩ := depthOneTreeOn grp₂ hK2_ne
          have hnbT'_r : (T'.nodeBias grp₂ : ℝ) ≤ 25 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            have hr : (T'.nodeBias grp₂ : ℝ) ≤ ∑ B ∈ K₂, |(grp₂ B : ℝ)| := by
              have hq : (T'.nodeBias grp₂ : ℝ) ≤ ((∑ B ∈ K₂, |grp₂ B| : ℚ) : ℝ) := by
                exact_mod_cast hnbT'
              simpa using hq
            exact hr.trans hK2_L1
          have hsub_ex : ∀ B ∈ K₂, ∃ subB : WTree ι, subB.ValidOn (P₂k B) ∧ subB.depth ≤ 2 ∧
              (subB.nodeBias α : ℝ) ≤ 5 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            intro B hB
            rcases Finset.mem_union.mp hB with hB1 | hB2
            · rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩
              have hAbnd : ∀ i ∈ A, |α i| ≤ 1 := fun i hi =>
                hbnd i (Finset.sdiff_subset ((hP2.1 A hA).1 hi))
              have hAL1 : ∑ i ∈ A, |(α i : ℝ)| ≤ Real.sqrt n := by
                have h1 : ∑ i ∈ A, |(α i : ℝ)| ≤ ∑ _i ∈ A, (1 : ℝ) :=
                  Finset.sum_le_sum fun i hi => by exact_mod_cast hAbnd i hi
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
                exact h1.trans (hP2.1 A hA).2.2.1
              have hAsum : |∑ i ∈ A, α i| ≤ 1 := by
                have hA_r := (hP2.1 A hA).2.2.2
                have hA_c := (hP2.1 A hA).2.2.1
                have hd_14_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_r_pos _
                have hdiv : 12 * (A.card : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) ≤
                    12 * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  linarith [Real.sqrt_eq_rpow n]
                have hsimp : 12 * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) =
                    12 / (n : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [← rpow_half_mul_quarter hn_r_pos.le]
                  have hne12 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
                  field_simp
                have hlt1 : |∑ i ∈ A, (α i : ℝ)| ≤ 1 := by
                  refine (hA_r.trans hdiv).trans (by rw [hsimp, div_le_one hd_14_pos]; linarith)
                exact_mod_cast hlt1
              obtain ⟨TA, hVA, hDA, hnbA⟩ := lst22_lemma20_balanced_tree α (hP2.1 A hA).2.1
                (by omega : 1 ≤ 2) (Real.sqrt n) hAbnd hAL1 hAsum
              have hrp : (Real.sqrt n) ^ (1 / (2 : Nat) : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
                rw [Real.sqrt_eq_rpow, Nat.cast_ofNat, ← Real.rpow_mul hn_r_pos.le]; norm_num
              rw [hrp] at hnbA
              exact ⟨TA, hVA, hDA, hnbA⟩
            · rcases Finset.mem_image.mp hB2 with ⟨b, hb, rfl⟩
              have hV_b : (WTree.leaf b).ValidOn (P₂k {b}) :=
                ⟨WTree.nonEmptyChildren_leaf b, by simp, by dsimp only [P₂k, id_eq]; simp⟩
              refine ⟨.leaf b, hV_b, by simp, ?_⟩
              simp only [WTree.nodeBias_leaf, Rat.cast_zero]; positivity
          obtain ⟨i₀, _⟩ := hW2_ne
          let sub : Finset ι → WTree ι := fun B =>
            if hB : B ∈ K₂ then (hsub_ex B hB).choose else .leaf i₀
          have hVsub : ∀ B ∈ K₂, (sub B).ValidOn (P₂k B) := fun B hB => by
            dsimp only [sub]; rw [dite_eq_left hB]; exact (hsub_ex B hB).choose_spec.1
          have hDsub : ∀ B ∈ K₂, (sub B).depth ≤ 2 := fun B hB => by
            dsimp only [sub]; rw [dite_eq_left hB]; exact (hsub_ex B hB).choose_spec.2.1
          have hnb_sub_r : ∀ B ∈ K₂, ((sub B).nodeBias α : ℝ) ≤ 25 * (n : ℝ) ^ (1 / 4 : ℝ) :=
            fun B hB => by
              dsimp only [sub]; rw [dite_eq_left hB]
              have hle := (hsub_ex B hB).choose_spec.2.2
              linarith
          let S_img₂ : Finset ℚ := K₂.image (fun B => (sub B).nodeBias α)
          have hS_img₂_ne : S_img₂.Nonempty := Finset.image_nonempty.mpr hK2_ne
          let b₂' : ℚ := S_img₂.max' hS_img₂_ne
          have hb₂'_nn : 0 ≤ b₂' := by
            obtain ⟨B₀, hB₀⟩ := hK2_ne
            exact (WTree.nodeBias_nonneg α (sub B₀)).trans
              (Finset.le_max' S_img₂ ((sub B₀).nodeBias α) (Finset.mem_image.mpr ⟨B₀, hB₀, rfl⟩))
          have hb₂'_le : ∀ B ∈ K₂, (sub B).nodeBias α ≤ b₂' := fun B hB =>
            Finset.le_max' S_img₂ ((sub B).nodeBias α) (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
          have hb₂'_real : (b₂' : ℝ) ≤ 25 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            obtain ⟨B, hB, hBeq⟩ := Finset.mem_image.mp (Finset.max'_mem S_img₂ hS_img₂_ne)
            change ((S_img₂.max' hS_img₂_ne : ℚ) : ℝ) ≤ _
            rw [← hBeq]
            exact hnb_sub_r B hB
          obtain ⟨T₂, hVT2, hDT2, hnbT2⟩ := (lst22_lemma18_grouping_paste α P₂k hK2_blk_ne
            hK2_disj hK2_cov).1 (WTree.nodeBias_nonneg grp₂ T') hb₂'_nn T' hVT' hDT' le_rfl
            sub hVsub hDsub hb₂'_le
          refine ⟨T₂, hVT2, by omega, ?_⟩
          have hr : (T₂.nodeBias α : ℝ) ≤ max ((T'.nodeBias grp₂ : ℚ) : ℝ) (b₂' : ℝ) := by
            have hq : (T₂.nodeBias α : ℝ) ≤ ((max (T'.nodeBias grp₂) b₂' : ℚ) : ℝ) := by
              exact_mod_cast hnbT2
            simpa using hq
          exact hr.trans (max_le hnbT'_r hb₂'_real)
        have hT3_ex : S₂.Nonempty → ∃ T₃ : WTree ι, T₃.ValidOn S₂ ∧ T₃.depth ≤ 3 ∧
            (T₃.nodeBias α : ℝ) ≤ 65536 * ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ) := by
          intro hS2_ne
          have hS2_lt : n / 2 < n := by omega
          have hS2_S : S₂ ⊆ S := Finset.sdiff_subset.trans Finset.sdiff_subset
          exact ih (n / 2) hS2_lt α hS2_ne hS2_card (fun i hi => hbnd i (hS2_S hi))
            hS2_sum ((Finset.card_le_card (Finset.filter_subset_filter _ hS2_S)).trans hsmall)
        let P₃ : Fin 3 → Finset ι := fun j =>
          if j = 0 then W₁ else if j = 1 then W₂ else S₂
        let K₃ : Finset (Fin 3) := (Finset.univ : Finset (Fin 3)).filter fun j => (P₃ j).Nonempty
        have hK3_cov : K₃.biUnion P₃ = S := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, K₃, P₃]
          constructor
          · rintro ⟨j, ⟨_, hij⟩⟩
            fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte,
              Fin.mk_one, Fin.reduceFinMk] at hij
            · exact hW1_S hij
            · exact Finset.sdiff_subset (hW2_S1 hij)
            · exact Finset.sdiff_subset (Finset.sdiff_subset hij)
          · intro hiS
            by_cases hi1 : i ∈ W₁
            · exact ⟨0, ⟨i, hi1⟩, by simpa using hi1⟩
            · have hiS1 : i ∈ S₁ := Finset.mem_sdiff.mpr ⟨hiS, hi1⟩
              by_cases hi2 : i ∈ W₂
              · exact ⟨1, ⟨i, hi2⟩, by simpa using hi2⟩
              · have hiS2 : i ∈ S₂ := Finset.mem_sdiff.mpr ⟨hiS1, hi2⟩
                exact ⟨2, ⟨i, hiS2⟩, by simpa using hiS2⟩
        have hK3_ne : K₃.Nonempty := by
          obtain ⟨i, hi⟩ := hS
          rw [← hK3_cov, Finset.mem_biUnion] at hi
          exact ⟨hi.choose, hi.choose_spec.1⟩
        have hK3_disj : ∀ j₁ ∈ K₃, ∀ j₂ ∈ K₃, j₁ ≠ j₂ → Disjoint (P₃ j₁) (P₃ j₂) := by
          intro j₁ _ j₂ _ hne
          fin_cases j₁ <;> fin_cases j₂ <;> simp at hne ⊢
          all_goals dsimp only [P₃]; simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
            Fin.reduceFinMk, ↓reduceIte]
          · exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
              (Finset.mem_sdiff.mp (hW2_S1 hi2)).2 hi1
          · exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
              (Finset.mem_sdiff.mp (Finset.sdiff_subset hi2)).2 hi1
          · exact Finset.disjoint_left.mpr fun i hi2 hi1 =>
              (Finset.mem_sdiff.mp (hW2_S1 hi2)).2 hi1
          · exact Finset.disjoint_left.mpr fun i hi2 hi3 =>
              (Finset.mem_sdiff.mp hi3).2 hi2
          · exact Finset.disjoint_left.mpr fun i hi3 hi1 =>
              (Finset.mem_sdiff.mp (Finset.sdiff_subset hi3)).2 hi1
          · exact Finset.disjoint_left.mpr fun i hi3 hi2 =>
              (Finset.mem_sdiff.mp hi3).2 hi2
        have hsub3_ex : ∀ j ∈ K₃, ∃ Tj : WTree ι, Tj.ValidOn (P₃ j) ∧ Tj.depth ≤ 3 ∧
            (Tj.nodeBias α : ℝ) ≤ (if j = 0 then 25 * (n : ℝ) ^ (1 / 4 : ℝ)
              else if j = 1 then 25 * (n : ℝ) ^ (1 / 4 : ℝ)
              else 65536 * ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ)) := by
          intro j hj
          have hne := (Finset.mem_filter.mp hj).2
          fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, P₃] at hne ⊢; exact hT1_ex hne
          · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, P₃] at hne ⊢; exact hT2_ex hne
          · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, P₃] at hne ⊢; exact hT3_ex hne
        obtain ⟨i₀, _⟩ := hS
        let sub₃ : Fin 3 → WTree ι := fun j =>
          if hj : j ∈ K₃ then (hsub3_ex j hj).choose else .leaf i₀
        let b₃_fun : Fin 3 → ℚ := fun j =>
          if hj : j ∈ K₃ then max ((sub₃ j).nodeBias α) 1 else 0
        have hb₃_nn : ∀ j ∈ K₃, 0 ≤ b₃_fun j := fun j hj => by
          dsimp only [b₃_fun]; rw [dite_eq_left hj]; exact le_max_of_le_right zero_le_one
        have hVsub₃ : ∀ j ∈ K₃, (sub₃ j).ValidOn (P₃ j) := fun j hj => by
          dsimp only [sub₃]; rw [dite_eq_left hj]; exact (hsub3_ex j hj).choose_spec.1
        have hDsub₃ : ∀ j ∈ K₃, (sub₃ j).depth ≤ 3 := fun j hj => by
          dsimp only [sub₃]; rw [dite_eq_left hj]; exact (hsub3_ex j hj).choose_spec.2.1
        have hnbsub₃ : ∀ j ∈ K₃, (sub₃ j).nodeBias α ≤ b₃_fun j := fun j hj => by
          dsimp only [b₃_fun]; rw [dite_eq_left hj]; exact le_max_left _ _
        have hrootsub₃ : ∀ j ∈ K₃,
            (match sub₃ j with
              | .leaf i => |α i|
              | .node cs => (cs.map (fun c => |c.sumVal α|)).sum) ≤ b₃_fun j := by
          intro j hj
          have hPj_S : P₃ j ⊆ S := fun i hi => by
            rw [← hK3_cov]; exact Finset.mem_biUnion.mpr ⟨j, hj, hi⟩
          cases hsk : sub₃ j with
          | leaf i =>
              have hV := hVsub₃ j hj
              rw [hsk] at hV
              have hiS : i ∈ S := hPj_S (hV.2.2 ▸ (by simp [WTree.leafList_leaf]))
              dsimp only [b₃_fun]; rw [dite_eq_left hj]
              exact (hbnd i hiS).trans (le_max_right _ _)
          | node cs =>
              have hnb_le : (cs.map (fun c => |c.sumVal α|)).sum ≤ (sub₃ j).nodeBias α := by
                rw [hsk, WTree.nodeBias_node]; exact le_max_left _ _
              exact hnb_le.trans (hnbsub₃ j hj)
        obtain ⟨T, hVT, hDT, hnbT⟩ := lst22_lemma21_pasting α hK3_ne P₃ hK3_disj hK3_cov
          (by omega : 1 ≤ 3) sub₃ b₃_fun b₃_fun hb₃_nn hb₃_nn hVsub₃ hDsub₃ hnbsub₃ hrootsub₃
        have hsum_b₃ : (∑ j ∈ K₃, b₃_fun j : ℝ) ≤ 65536 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          have hnn_14 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hn_r_pos.le _
          have hle_split : ∑ j ∈ K₃, (b₃_fun j : ℝ) ≤
              ((if (0 : Fin 3) ∈ K₃ then 25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1 else 0) +
               (if (1 : Fin 3) ∈ K₃ then 25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1 else 0) +
               (if (2 : Fin 3) ∈ K₃ then 65536 * ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ) + 1 else 0)) := by
            have h012 : ∀ j ∈ K₃, (b₃_fun j : ℝ) ≤
                (if j = 0 then 25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1
                  else if j = 1 then 25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1
                  else 65536 * ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ) + 1) := by
              intro j hj
              dsimp only [b₃_fun]; rw [dite_eq_left hj]
              have hnb_r : (((sub₃ j).nodeBias α : ℚ) : ℝ) ≤
                  (if j = 0 then 25 * (n : ℝ) ^ (1 / 4 : ℝ)
                    else if j = 1 then 25 * (n : ℝ) ^ (1 / 4 : ℝ)
                    else 65536 * ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ)) := by
                dsimp only [sub₃]; rw [dite_eq_left hj]; exact (hsub3_ex j hj).choose_spec.2.2
              have hmax_r : ((max ((sub₃ j).nodeBias α) 1 : ℚ) : ℝ) =
                  max (((sub₃ j).nodeBias α : ℚ) : ℝ) 1 := by simp
              have hnn_n2 : 0 ≤ ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
              rw [hmax_r]
              split_ifs at hnb_r ⊢ <;> exact max_le (by linarith) (by linarith)
            have hsum_all : ∑ j ∈ K₃, (b₃_fun j : ℝ) ≤
                ∑ j ∈ (Finset.univ : Finset (Fin 3)),
                  (if j ∈ K₃ then (if j = 0 then 25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1
                    else if j = 1 then 25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1
                    else 65536 * ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ) + 1) else 0) := by
              rw [← Finset.sum_filter]
              have hfilt : (Finset.univ : Finset (Fin 3)).filter (fun j => j ∈ K₃) = K₃ := by
                ext j; simp
              rw [hfilt]
              exact Finset.sum_le_sum h012
            refine hsum_all.trans (le_of_eq ?_)
            have h10 : (1 : Fin 3) ≠ 0 := by decide
            have h20 : (2 : Fin 3) ≠ 0 := by decide
            have h21 : (2 : Fin 3) ≠ 1 := by decide
            rw [Fin.sum_univ_three]
            simp only [Fin.isValue, h10, h20, h21, ↓reduceIte, add_assoc]
          have hhalf_rpow : ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ) ≤
              (10 / 11 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            have hn2_nat : ((n / 2 : Nat) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : (n / 2) * 2 ≤ n)
            have hn2_le : ((n / 2 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by linarith
            have hstep1 : ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) / 2) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hn2_le (by positivity)
            have hdiv : ((n : ℝ) / 2) ^ (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
              rw [div_eq_mul_inv, mul_comm (n : ℝ) _, Real.mul_rpow (by norm_num) hn_r_pos.le]
              simp
            have h10_11 : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) ≤ (10 / 11 : ℝ) := by
              have hpow : ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < (10 / 11 : ℝ) ^ 4 := by
                rw [rpow_quarter_pow_four (by norm_num)]
                norm_num
              exact (lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow).le
            exact hstep1.trans (by rw [hdiv]; exact mul_le_mul_of_nonneg_right h10_11 (by positivity))
          have hit0 : (if (0 : Fin 3) ∈ K₃ then 25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1 else 0) ≤
              25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1 := by split_ifs <;> linarith
          have hit1 : (if (1 : Fin 3) ∈ K₃ then 25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1 else 0) ≤
              25 * (n : ℝ) ^ (1 / 4 : ℝ) + 1 := by split_ifs <;> linarith
          have hit2 : (if (2 : Fin 3) ∈ K₃ then 65536 * ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ) + 1 else 0) ≤
              65536 * ((10 / 11 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) + 1 := by
            have hnn_n2 : 0 ≤ ((n / 2 : Nat) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
            split_ifs <;> linarith
          linarith
        refine ⟨T, hVT, hDT, ?_⟩
        have hmax_le : max (∑ j ∈ K₃, b₃_fun j) (∑ j ∈ K₃, b₃_fun j) = ∑ j ∈ K₃, b₃_fun j :=
          max_self _
        rw [hmax_le] at hnbT
        have hr : (T.nodeBias α : ℝ) ≤ (∑ j ∈ K₃, b₃_fun j : ℝ) := by
          have hq : (T.nodeBias α : ℝ) ≤ ((∑ j ∈ K₃, b₃_fun j : ℚ) : ℝ) := by exact_mod_cast hnbT
          simpa using hq
        exact hr.trans hsum_b₃

/-- **`Theorem 23` (`lst22_theorem23_depth3_nodebias_ub`, `Nodebias_3 ≤ O(d^{1/4})`):**
For any `d ≥ 1` and any `α : Fin d → ℚ` with `∀ i, |α i| ≤ 1` and `|∑ i, α i| ≤ 1`, there
exists a valid, reduced, depth-`≤ 3` `WTree (Fin d)` covering `Finset.univ` with
`(T.nodeBias α : ℝ) ≤ 65536 · d^{1/4}`; consequently `(nodeBiasDelta 3 α : ℝ) ≤ 65536 · d^{1/4}`. -/
theorem lst22_theorem23_depth3_nodebias_ub {d : Nat} (hd : 1 ≤ d) (α : Fin d → ℚ)
    (hbnd : ∀ i : Fin d, |α i| ≤ 1) (hsum : |∑ i : Fin d, α i| ≤ 1) :
    ∃ T : WTree (Fin d), T.ValidOn Finset.univ ∧ T.Reduced ∧ T.depth ≤ 3 ∧
      (T.nodeBias α : ℝ) ≤ 65536 * (d : ℝ) ^ (1 / 4 : ℝ) ∧
      (nodeBiasDelta 3 α : ℝ) ≤ 65536 * (d : ℝ) ^ (1 / 4 : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨P, hP_blk, hP_pw, hP_cov, hP_small, hP_lift⟩ :=
    lst22_lemma19_preprocessing α (S := Finset.univ) (fun i _ => hbnd i)
  have h1_le_14 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by positivity)
  have hP_ne_len : 0 < P.length := by
    by_contra h0
    have hP0 : P = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hP0, List.foldr_nil] at hP_cov
    have hemp : Finset.univ = (∅ : Finset (Fin d)) := hP_cov.symm
    have hmem : (⟨0, hd⟩ : Fin d) ∈ (∅ : Finset (Fin d)) := hemp ▸ Finset.mem_univ _
    cases hmem
  let grp : Fin P.length → ℚ := fun k => ∑ i ∈ P[k], α i
  have hP_sum_eq : ∑ k : Fin P.length, grp k = ∑ i : Fin d, α i := by
    have hdisj : ∀ k₁ ∈ (Finset.univ : Finset (Fin P.length)),
        ∀ k₂ ∈ (Finset.univ : Finset (Fin P.length)), k₁ ≠ k₂ → Disjoint P[k₁] P[k₂] := by
      intro k₁ _ k₂ _ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hP_pw k₁.val k₂.val k₁.isLt k₂.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hP_pw k₂.val k₁.val k₂.isLt k₁.isLt hlt).symm
    have hcov_bi : (Finset.univ : Finset (Fin P.length)).biUnion (fun k => P[k]) = Finset.univ := by
      have hmem_sub : ∀ {L : List (Finset (Fin d))} {B : Finset (Fin d)},
          B ∈ L → B ⊆ L.foldr (· ∪ ·) ∅ := fun {L B} hB i hi => by
        induction L with
        | nil => cases hB
        | cons a l ih =>
            simp only [List.foldr_cons, Finset.mem_union]
            rcases List.mem_cons.mp hB with rfl | hB
            · exact Or.inl hi
            · exact Or.inr (ih hB)
      have hex_sub : ∀ {L : List (Finset (Fin d))} {i : Fin d},
          i ∈ L.foldr (· ∪ ·) ∅ → ∃ B ∈ L, i ∈ B := fun {L i} hi => by
        induction L with
        | nil => simp at hi
        | cons a l ih =>
            simp only [List.foldr_cons, Finset.mem_union] at hi
            rcases hi with ha | hl
            · exact ⟨a, List.mem_cons_self, ha⟩
            · obtain ⟨B, hB, hiB⟩ := ih hl
              exact ⟨B, List.mem_cons_of_mem a hB, hiB⟩
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨B, hB, hiB⟩ := hex_sub (hP_cov.symm ▸ Finset.mem_univ i)
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
      exact ⟨⟨k, hk⟩, hiB⟩
    rw [← hcov_bi, Finset.sum_biUnion hdisj]
  by_cases hP1 : P.length = 1
  · obtain ⟨B₀, hB₀⟩ := List.length_eq_one_iff.mp hP1
    have hB₀_mem : B₀ ∈ P := by rw [hB₀]; exact List.mem_cons_self
    have hB₀_eq : B₀ = Finset.univ := by
      simpa [hB₀] using hP_cov
    obtain ⟨T, hVT, hDT, hnb⟩ := depthOneTreeOn α (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
    have hmono := (hP_blk B₀ hB₀_mem).2.1
    have hL1_le1 : ∑ i : Fin d, |α i| ≤ 1 := by
      rw [← hB₀_eq]
      rcases hmono with hpos | hneg
      · have h1 : ∀ i ∈ B₀, |α i| = α i := fun i hi => abs_of_nonneg (hpos i hi)
        rw [Finset.sum_congr rfl h1, ← abs_of_nonneg (Finset.sum_nonneg hpos), hB₀_eq]
        exact hsum
      · have h1 : ∀ i ∈ B₀, |α i| = -α i := fun i hi => abs_of_nonpos (hneg i hi)
        rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib,
          ← abs_of_nonpos (Finset.sum_nonpos hneg), hB₀_eq]
        exact hsum
    have hnb1 : (T.nodeBias α : ℝ) ≤ 65536 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have hq : (T.nodeBias α : ℝ) ≤ 1 := by exact_mod_cast hnb.trans hL1_le1
      linarith
    have hVR := WTree.reduce_validOn hVT
    have hRR := WTree.reduce_reduced hVT.1
    have hDR := (WTree.reduce_depth_le T).trans (hDT.trans (by omega : 1 ≤ 3))
    have hnbR : (T.reduce.nodeBias α : ℝ) ≤ 65536 * (d : ℝ) ^ (1 / 4 : ℝ) :=
      (show (T.reduce.nodeBias α : ℝ) ≤ (T.nodeBias α : ℝ) from by
        exact_mod_cast WTree.reduce_nodeBias_le α T).trans hnb1
    have hdelta : (nodeBiasDelta 3 α : ℝ) ≤ 65536 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have hq : (nodeBiasDelta 3 α : ℝ) ≤ (T.reduce.nodeBias α : ℝ) := by
        exact_mod_cast nodeBiasDelta_le_of_valid hd (by omega) α hVR hRR hDR
      exact hq.trans hnbR
    exact ⟨T.reduce, hVR, hRR, hDR, hnbR, hdelta⟩
  · have hP2_len : 2 ≤ P.length := by omega
    have hP_le_d : P.length ≤ d := by
      let pick : Fin P.length → Fin d := fun k =>
        (hP_blk P[k] (List.getElem_mem k.isLt)).1.choose
      have hinj : Function.Injective pick := by
        intro k₁ k₂ heq
        by_contra hne
        have hdisj : Disjoint P[k₁] P[k₂] := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact List.pairwise_iff_getElem.mp hP_pw k₁.val k₂.val k₁.isLt k₂.isLt hlt
          · exact (List.pairwise_iff_getElem.mp hP_pw k₂.val k₁.val k₂.isLt k₁.isLt hlt).symm
        have h1 : pick k₁ ∈ P[k₁] := (hP_blk P[k₁] (List.getElem_mem k₁.isLt)).1.choose_spec
        have h2 : pick k₁ ∈ P[k₂] := heq ▸ (hP_blk P[k₂] (List.getElem_mem k₂.isLt)).1.choose_spec
        exact Finset.disjoint_left.mp hdisj h1 h2
      have hcard := Fintype.card_le_of_injective pick hinj
      simpa using hcard
    have hsmall_fin : (Finset.univ.filter fun k : Fin P.length => |grp k| < 1 / 2).card ≤ 2 := by
      let idxList := (List.finRange P.length).filter (fun k => decide (|grp k| < 1 / 2))
      have hmap_fr : (List.finRange P.length).map (fun k : Fin P.length => P[k]) = P := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2; simp
      have hfilt_eq : P.filter (fun B => decide (|∑ i ∈ B, α i| < 1 / 2)) =
          idxList.map (fun k : Fin P.length => P[k]) := by
        nth_rw 1 [← hmap_fr]
        rw [List.filter_map]
        rfl
      have hnodup_idx : idxList.Nodup := (List.nodup_finRange P.length).filter _
      have htoF : idxList.toFinset = Finset.univ.filter fun k : Fin P.length => |grp k| < 1 / 2 := by
        ext k; simp [idxList]
      calc (Finset.univ.filter fun k : Fin P.length => |grp k| < 1 / 2).card
          = idxList.toFinset.card := by rw [htoF]
        _ = idxList.length := List.toFinset_card_of_nodup hnodup_idx
        _ = (idxList.map (fun k : Fin P.length => P[k])).length := (List.length_map _).symm
        _ = (P.filter fun B => decide (|∑ i ∈ B, α i| < 1 / 2)).length := by rw [hfilt_eq]
        _ ≤ 2 := hP_small
    have : Nonempty (Fin P.length) := ⟨⟨0, hP_ne_len⟩⟩
    obtain ⟨T', hVT', hDT', hnbT'⟩ := theorem23_preprocessed_aux (n := P.length) grp Finset.univ_nonempty
      (by simp) (fun k _ => (hP_blk P[k] (List.getElem_mem k.isLt)).2.2)
      (by rw [hP_sum_eq]; exact hsum) hsmall_fin
    have hDT'_ge1 : 1 ≤ T'.depth := by
      cases hT' : T' with
      | leaf k =>
          exfalso
          have hls := hVT'.2.2
          rw [hT', WTree.leafList_leaf, List.toFinset_cons, List.toFinset_nil] at hls
          have hc := congrArg Finset.card hls
          simp at hc; omega
      | node _ => simp
    obtain ⟨T, hVT, hDT, hnbT⟩ := hP_lift T' hVT' hDT'_ge1
    have hle_d : (T.nodeBias α : ℝ) ≤ 65536 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have hq : (T.nodeBias α : ℝ) ≤ (T'.nodeBias grp : ℝ) := by exact_mod_cast hnbT
      have hpow : (P.length : ℝ) ^ (1 / 4 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP_le_d) (by positivity)
      linarith
    have hVR := WTree.reduce_validOn hVT
    have hRR := WTree.reduce_reduced hVT.1
    have hDR := (WTree.reduce_depth_le T).trans (hDT.trans hDT')
    have hnbR : (T.reduce.nodeBias α : ℝ) ≤ 65536 * (d : ℝ) ^ (1 / 4 : ℝ) :=
      (show (T.reduce.nodeBias α : ℝ) ≤ (T.nodeBias α : ℝ) from by
        exact_mod_cast WTree.reduce_nodeBias_le α T).trans hle_d
    have hdelta : (nodeBiasDelta 3 α : ℝ) ≤ 65536 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have hq : (nodeBiasDelta 3 α : ℝ) ≤ (T.reduce.nodeBias α : ℝ) := by
        exact_mod_cast nodeBiasDelta_le_of_valid hd (by omega) α hVR hRR hDR
      exact hq.trans hnbR
    exact ⟨T.reduce, hVR, hRR, hDR, hnbR, hdelta⟩

end PNP.LST22LopsidedOptimalBarrierTheorem

