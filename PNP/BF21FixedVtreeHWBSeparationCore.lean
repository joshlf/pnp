/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.BF21StructuredDDNNFAndSimpleSmoothCore

/-!
# Bollig & Farenholtz (`2021`) Errata Refutations & Fixed-Vtree `HWB` Separation (`Prop 4`)

This module formalizes the two explicit `Definition 6` / shell-restriction errata witnesses
(`[BF21-BUG-A]`, `[BF21-E1]`) together with **Proposition 4** of Beate Bollig and Martin
Farenholtz, *"On the Relation Between Structured d-DNNFs and SDDs"* (*Theory Comput. Syst.* 2021,
`https://arxiv.org/abs/1912.01430`, `doi:10.1007/s00224-020-10003-y`), establishing an exponential
fixed-vtree separation between `StructDDNNF_T` and `SDD_T` on `n = 10 * k` variables:

1. **Errata Witnesses (`[BF21-BUG-A]`, `[BF21-E1]`):**
   - `bf21_bugA_incomplete_smooth_refutation`: 4-variable counterexample showing smooth simple
     structured `d-DNNF`s failing `X'`-completeness collapse `frontierNodes = []`.
   - `bf21_e1_tautology_collapse_counterexample`: 2-variable counterexample showing syntactic
     `shell(v)` preserves `frontierNodes = [root]` whereas semantic tautology collapse breaks it.
2. **Wegener-Free `SDD_T` Exponential Lower Bound (`[BF21-E2]`):**
   - For `T = hwbSplitVtree k hk` (`n = 10 * k`, splitting `{0 .. 5k - 1}` vs `{5k .. 10k - 1}`),
     every `SDD` respecting `T` computing either `hwb (10 * k)` or `!hwb (10 * k)` has size at
     least `2 ^ (2 * k)` (`≥ 2 ^ (n / 5)` and `≥ 2 ^ (n / 5 - 1)`), via a direct `2 ^ (2 * k)`
     prefix-padding family and `partition_size_ge_distinct_cofactors`.
3. **`O(n^3)` Fixed-Vtree `StructDDNNF_T` Upper Bounds (`Prop 4` & `[BF21-BUG-B]`):**
   - Explicit `O(n^3)` `IsStructDDNNF (hwbSplitVtree k hk)` constructions for **both** `hwb (10 * k)`
     and `!hwb (10 * k)`, plus `bf21_bugB_complement_missing_zero_weight_refutation` refuting the
     unguarded negated-`hwb` sum lacking the `hammingWeight x = 0` term.
-/

set_option autoImplicit false

namespace PNP.BF21FixedVtreeHWBSeparationCore

open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.BF21StructuredDDNNFAndSimpleSmoothCore

/-! ## Section 1: Explicit `[BF21-BUG-A]` and `[BF21-E1]` Errata Counterexamples -/

/-- Extracts the two elements of a length-2 list `[a, b]` indexed by `p < q`. -/
private theorem fin2_idx {α : Type} (a b : α) {l : List α} (hl : l = [a, b])
    {p q : Fin l.length} (hpq : p < q) : l[p] = a ∧ l[q] = b := by
  subst hl; rcases p with ⟨_ | _ | p, hp⟩ <;> rcases q with ⟨_ | _ | q, hq⟩ <;>
    simp only [Fin.lt_def, List.length_cons, List.length_nil] at hpq hp hq <;>
    first | omega | exact ⟨rfl, rfl⟩

/-- Explicit 4-variable counterexample (`[BF21-BUG-A]`): two complementary simple, smooth,
reachable `IsStructDDNNF T D` DAGs that satisfy `Definition 6` without `X'`-completeness (`¬
IsVtreeCompleteSmooth T`), yet the frontier partition collapses (`frontierNodes = []`) on a
satisfying spliced assignment. -/
theorem bf21_bugA_incomplete_smooth_refutation :
    let T : Vtree 4 := .node (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))) (.leaf 3)
    let v : Vtree 4 := .node (.leaf 1) (.leaf 2)
    let D : NNF 4 :=
      ⟨[.lit 3 false, .lit 1 false, .lit 1 true, .orNode [1, 2], .andNode [0, 3],
        .lit 3 true, .andNode [5, 1], .orNode [4, 6]], 7⟩
    let Dbar : NNF 4 := ⟨[.lit 1 true, .lit 3 true, .andNode [0, 1]], 2⟩
    let p : Fin 4 → Bool := fun i => decide (i = 3)
    let y : Fin 4 → Bool := fun i => decide (i = 1)
    IsStructDDNNF T D ∧ IsSmooth D ∧ AllReachableNNF D ∧ IsSimpleNNF D ∧
    IsStructDDNNF T Dbar ∧ IsSmooth Dbar ∧ AllReachableNNF Dbar ∧ IsSimpleNNF Dbar ∧
    (∀ x : Fin 4 → Bool, evalNNF Dbar x = !evalNNF D x) ∧
    ¬IsVtreeCompleteSmooth T D ∧ ¬IsVtreeCompleteSmooth T Dbar ∧
    frontierNodes T Dbar v p = [] ∧
    evalNNF Dbar (BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign v.vars y p) = true := by
  intro T v D Dbar p y
  have hT : T.IsValid := by simp [T, Vtree.IsValid, Vtree.vars, Finset.disjoint_left]
  have hwfD : WellFormed D := ⟨by decide, fun i nd hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [D] at hi <;> subst hi <;> decide⟩
  have hwfDb : WellFormed Dbar := ⟨by decide, fun i nd hi => by
    rcases i with _ | _ | _ | i <;> simp [Dbar] at hi <;> subst hi <;> decide⟩
  have hvD0 : varsAt D.nodes 0 = {3} := varsAt_lit _ rfl
  have hvD1 : varsAt D.nodes 1 = {1} := varsAt_lit _ rfl
  have hvD2 : varsAt D.nodes 2 = {1} := varsAt_lit _ rfl
  have hvD3 : varsAt D.nodes 3 = {1} := by
    rw [varsAt_orNode (by rfl) (by decide)]; simp [unionFinsets, hvD1, hvD2]
  have hvD4 : varsAt D.nodes 4 = {1, 3} := by
    rw [varsAt_andNode (by rfl) (by decide)]; simp [unionFinsets, hvD0, hvD3, Finset.pair_comm]
  have hvD5 : varsAt D.nodes 5 = {3} := varsAt_lit _ rfl
  have hvD6 : varsAt D.nodes 6 = {1, 3} := by
    rw [varsAt_andNode (by rfl) (by decide)]; simp [unionFinsets, hvD5, hvD1, Finset.pair_comm]
  have hvD7 : varsAt D.nodes 7 = {1, 3} := by
    rw [varsAt_orNode (by rfl) (by decide)]; simp [unionFinsets, hvD4, hvD6]
  have hvDb0 : varsAt Dbar.nodes 0 = {1} := varsAt_lit _ rfl
  have hvDb1 : varsAt Dbar.nodes 1 = {3} := varsAt_lit _ rfl
  have hvDb2 : varsAt Dbar.nodes 2 = {1, 3} := by
    rw [varsAt_andNode (by rfl) (by decide)]; simp [unionFinsets, hvDb0, hvDb1]
  have heD0 (z : Fin 4 → Bool) : evalAt D.nodes z 0 = !z 3 := by rw [evalAt_lit D.nodes z rfl]; rfl
  have heD1 (z : Fin 4 → Bool) : evalAt D.nodes z 1 = !z 1 := by rw [evalAt_lit D.nodes z rfl]; rfl
  have heD2 (z : Fin 4 → Bool) : evalAt D.nodes z 2 = z 1 := by rw [evalAt_lit D.nodes z rfl]; rfl
  have heD3 (z : Fin 4 → Bool) : evalAt D.nodes z 3 = (!z 1 || z 1) := by
    rw [evalAt_orNode (by rfl) (by decide)]; simp [heD1, heD2]
  have heD4 (z : Fin 4 → Bool) : evalAt D.nodes z 4 = (!z 3 && (!z 1 || z 1)) := by
    rw [evalAt_andNode (by rfl) (by decide)]; simp [heD0, heD3]
  have heD5 (z : Fin 4 → Bool) : evalAt D.nodes z 5 = z 3 := by rw [evalAt_lit D.nodes z rfl]; rfl
  have heD6 (z : Fin 4 → Bool) : evalAt D.nodes z 6 = (z 3 && !z 1) := by
    rw [evalAt_andNode (by rfl) (by decide)]; simp [heD5, heD1]
  have heD7 (z : Fin 4 → Bool) : evalAt D.nodes z 7 = ((!z 3 && (!z 1 || z 1)) || (z 3 && !z 1)) := by
    rw [evalAt_orNode (by rfl) (by decide)]; simp [heD4, heD6]
  have heDb0 (z : Fin 4 → Bool) : evalAt Dbar.nodes z 0 = z 1 := by rw [evalAt_lit Dbar.nodes z rfl]; rfl
  have heDb1 (z : Fin 4 → Bool) : evalAt Dbar.nodes z 1 = z 3 := by rw [evalAt_lit Dbar.nodes z rfl]; rfl
  have heDb2 (z : Fin 4 → Bool) : evalAt Dbar.nodes z 2 = (z 1 && z 3) := by
    rw [evalAt_andNode (by rfl) (by decide)]; simp [heDb0, heDb1]
  have hR7 : 7 ∈ nnfReachableFrom D.nodes 7 := mem_nnfReachableFrom_self _ _
  have hR4 : 4 ∈ nnfReachableFrom D.nodes 7 :=
    nnfReachableFrom_child _ _ 7 hR7 _ rfl 4 (by simp [NNFNode.children]) (by omega)
  have hR6 : 6 ∈ nnfReachableFrom D.nodes 7 :=
    nnfReachableFrom_child _ _ 7 hR7 _ rfl 6 (by simp [NNFNode.children]) (by omega)
  have hR0 : 0 ∈ nnfReachableFrom D.nodes 7 :=
    nnfReachableFrom_child _ _ 4 hR4 _ rfl 0 (by simp [NNFNode.children]) (by omega)
  have hR3 : 3 ∈ nnfReachableFrom D.nodes 7 :=
    nnfReachableFrom_child _ _ 4 hR4 _ rfl 3 (by simp [NNFNode.children]) (by omega)
  have hR1 : 1 ∈ nnfReachableFrom D.nodes 7 :=
    nnfReachableFrom_child _ _ 3 hR3 _ rfl 1 (by simp [NNFNode.children]) (by omega)
  have hR2 : 2 ∈ nnfReachableFrom D.nodes 7 :=
    nnfReachableFrom_child _ _ 3 hR3 _ rfl 2 (by simp [NNFNode.children]) (by omega)
  have hR5 : 5 ∈ nnfReachableFrom D.nodes 7 :=
    nnfReachableFrom_child _ _ 6 hR6 _ rfl 5 (by simp [NNFNode.children]) (by omega)
  have hReachD : AllReachableNNF D := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | exact hR0 | exact hR1 | exact hR2 | exact hR3 | exact hR4 | exact hR5 | exact hR6 | exact hR7 |
        (exfalso; simp [D] at hi; omega)
  have hRb2 : 2 ∈ nnfReachableFrom Dbar.nodes 2 := mem_nnfReachableFrom_self _ _
  have hRb0 : 0 ∈ nnfReachableFrom Dbar.nodes 2 :=
    nnfReachableFrom_child _ _ 2 hRb2 _ rfl 0 (by simp [NNFNode.children]) (by omega)
  have hRb1 : 1 ∈ nnfReachableFrom Dbar.nodes 2 :=
    nnfReachableFrom_child _ _ 2 hRb2 _ rfl 1 (by simp [NNFNode.children]) (by omega)
  have hReachDb : AllReachableNNF Dbar := fun i hi => by
    rcases i with _ | _ | _ | i <;>
      first | exact hRb0 | exact hRb1 | exact hRb2 | (exfalso; simp [Dbar] at hi; omega)
  have hstD : IsStructDDNNF T D := by
    refine ⟨⟨hwfD, ?_, ?_⟩, ?_, hT, ?_, ?_⟩
    · intro i kids hi p' q' hpq
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [D] at hi <;> subst hi <;>
        (obtain ⟨h0, h1⟩ := fin2_idx _ _ rfl hpq; rw [h0, h1]; simp [hvD0, hvD3, hvD5, hvD1])
    · intro i kids hi p' q' hpq x
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [D] at hi <;> subst hi <;>
        (obtain ⟨h0, h1⟩ := fin2_idx _ _ rfl hpq; rw [h0, h1]
         first | (rw [heD1, heD2]; cases x 1 <;> simp) | (rw [heD4, heD6]; cases x 1 <;> cases x 3 <;> simp))
    · intro i kids hi; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [D] at hi <;> exact ⟨_, _, hi.symm⟩
    · intro i w pos hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [D] at hi <;>
        rcases hi with ⟨rfl, rfl⟩ <;> simp [T, Vtree.vars]
    · intro i l r hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [D] at hi <;>
        rcases hi with ⟨rfl, rfl⟩ <;>
        refine ⟨.node (.leaf 0) (.node (.leaf 1) (.leaf 2)), .leaf 3,
          Vtree.Subtree.refl _, Or.inr ⟨?_, ?_⟩⟩ <;> simp [hvD0, hvD3, hvD5, hvD1, Vtree.vars]
  have hstDb : IsStructDDNNF T Dbar := by
    refine ⟨⟨hwfDb, ?_, fun i kids hi => by rcases i with _ | _ | _ | i <;> simp [Dbar] at hi⟩,
      fun i kids hi => by rcases i with _ | _ | _ | i <;> simp [Dbar] at hi; exact ⟨0, 1, hi.symm⟩,
      hT, fun i w pos hi => by
        rcases i with _ | _ | _ | i <;> simp [Dbar] at hi <;> rcases hi with ⟨rfl, rfl⟩ <;> simp [T, Vtree.vars],
      fun i l r hi => by
        rcases i with _ | _ | _ | i <;> simp [Dbar] at hi; rcases hi with ⟨rfl, rfl⟩
        exact ⟨.node (.leaf 0) (.node (.leaf 1) (.leaf 2)), .leaf 3,
          Vtree.Subtree.refl _, Or.inl ⟨by simp [hvDb0, Vtree.vars], by simp [hvDb1, Vtree.vars]⟩⟩⟩
    intro i kids hi p' q' hpq
    rcases i with _ | _ | _ | i <;> simp [Dbar] at hi; subst hi
    obtain ⟨h0, h1⟩ := fin2_idx _ _ rfl hpq; rw [h0, h1]; simp [hvDb0, hvDb1]
  refine ⟨hstD, ?_, hReachD, ?_, hstDb, ?_, hReachDb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i kids hi c hc
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [D] at hi <;> subst hi <;>
      simp at hc <;> rcases hc with rfl | rfl <;> simp [hvD1, hvD2, hvD3, hvD4, hvD6, hvD7]
  · refine Or.inr ⟨hwfD, hReachD, fun i nd hi => ?_, fun i hi => ?_⟩
    · rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [D] at hi <;> subst hi <;>
        first | trivial |
          (refine ⟨by decide, fun c hc ⟨ks, hck⟩ => ?_⟩
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
           rcases hc with rfl | rfl <;> simp [D] at hck)
    · dsimp [D] at hi; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
      · exact ⟨⟨fun _ => false, by rw [heD0]; simp⟩, ⟨3, by rw [hvD0]; simp⟩⟩
      · exact ⟨⟨fun _ => false, by rw [heD1]; simp⟩, ⟨1, by rw [hvD1]; simp⟩⟩
      · exact ⟨⟨fun _ => true, by rw [heD2]⟩, ⟨1, by rw [hvD2]; simp⟩⟩
      · exact ⟨⟨fun _ => true, by rw [heD3]; simp⟩, ⟨1, by rw [hvD3]; simp⟩⟩
      · exact ⟨⟨fun _ => false, by rw [heD4]; simp⟩, ⟨1, by rw [hvD4]; simp⟩⟩
      · exact ⟨⟨fun _ => true, by rw [heD5]⟩, ⟨3, by rw [hvD5]; simp⟩⟩
      · exact ⟨⟨fun j => decide (j = 3), by rw [heD6]; simp⟩, ⟨1, by rw [hvD6]; simp⟩⟩
      · exact ⟨⟨fun _ => false, by rw [heD7]; simp⟩, ⟨1, by rw [hvD7]; simp⟩⟩
      · exfalso; omega
  · intro i kids hi; rcases i with _ | _ | _ | i <;> simp [Dbar] at hi
  · refine Or.inr ⟨hwfDb, hReachDb, fun i nd hi => by
      rcases i with _ | _ | _ | i <;> simp [Dbar] at hi <;> subst hi <;> trivial, fun i hi => ?_⟩
    dsimp [Dbar] at hi; rcases i with _ | _ | _ | i
    · exact ⟨⟨fun _ => true, by rw [heDb0]⟩, ⟨1, by rw [hvDb0]; simp⟩⟩
    · exact ⟨⟨fun _ => true, by rw [heDb1]⟩, ⟨3, by rw [hvDb1]; simp⟩⟩
    · exact ⟨⟨fun _ => true, by rw [heDb2]; simp⟩, ⟨1, by rw [hvDb2]; simp⟩⟩
    · exfalso; omega
  · intro x; change evalAt Dbar.nodes x 2 = !evalAt D.nodes x 7; rw [heDb2, heD7]; cases x 1 <;> cases x 3 <;> simp
  · intro hcs; have h0 : (0 : Fin 4) ∈ T.vars := by simp [T, Vtree.vars]
    rw [← hcs.2.2.2.1, hvD7] at h0; simp at h0
  · intro hcs; have h0 : (0 : Fin 4) ∈ T.vars := by simp [T, Vtree.vars]
    rw [← hcs.2.2.2.1, hvDb2] at h0; simp at h0
  · have hlc := T.lowestCover_spec hT (varsAt Dbar.nodes 2) ⟨1, by rw [hvDb2]; simp⟩
      (by rw [hvDb2]; simp [T, Vtree.vars, Finset.insert_subset_iff])
    have hd2 : dnodeOf T Dbar 2 = T := by
      rw [dnodeOf]
      rcases hlc.1 with hEq | hL | hR
      · exact hEq
      · exfalso; have h3 := hL.vars_subset (hlc.2.1 (show (3 : Fin 4) ∈ varsAt Dbar.nodes 2 by rw [hvDb2]; simp))
        simp [Vtree.vars] at h3
      · exfalso; have h1 := hR.vars_subset (hlc.2.1 (show (1 : Fin 4) ∈ varsAt Dbar.nodes 2 by rw [hvDb2]; simp))
        simp [Vtree.vars] at h1
    have hvsub : v.vars ⊆ T.vars := by simp [v, T, Vtree.vars, Finset.insert_subset_iff]
    have hneT : T ≠ v := by simp [T, v]
    have hnot0 : ¬(v.vars ⊆ varsAt Dbar.nodes 0) := fun hc => by
      have h2 := hc (show (2 : Fin 4) ∈ v.vars by simp [v, Vtree.vars]); rw [hvDb0] at h2; simp at h2
    have hnot1 : ¬(v.vars ⊆ varsAt Dbar.nodes 1) := fun hc => by
      have h2 := hc (show (2 : Fin 4) ∈ v.vars by simp [v, Vtree.vars]); rw [hvDb1] at h2; simp at h2
    dsimp only [frontierNodes, frontierNodesAux]
    rw [hd2]
    change (if T = v then [2] else if v.vars ⊆ T.vars then
      (if v.vars ⊆ varsAt Dbar.nodes 0 then _ else if v.vars ⊆ varsAt Dbar.nodes 1 then _ else [])
      else []).dedup = []
    simp [hneT, hvsub, hnot0, hnot1]
  · change evalAt Dbar.nodes (BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign v.vars y p) 2 = true
    rw [heDb2]; simp [BF21StructuredDDNNFAndSimpleSmoothCore.spliceAssign, v, Vtree.vars, y, p]

/-- Explicit 2-variable counterexample (`[BF21-E1]`): syntactic `shell(v)` restriction keeps
`frontierNodes T D T p = [D.root]` (`dnodeOf = T`), whereas collapsing tautology children shrinks
`dnodeOf` below `T` and destroys `T`-completeness. -/
theorem bf21_e1_tautology_collapse_counterexample :
    let T : Vtree 2 := .node (.leaf 0) (.leaf 1)
    let D : NNF 2 := ⟨[.lit 0 true, .lit 1 false, .lit 1 true, .orNode [1, 2], .andNode [0, 3]], 4⟩
    let Dcollapsed : NNF 2 := ⟨[.lit 0 true], 0⟩
    let p : Fin 2 → Bool := fun _ => true
    IsVtreeCompleteSmooth T D ∧ NoNestedOrNNF D ∧
    (∀ x : Fin 2 → Bool, evalNNF Dcollapsed x = evalNNF D x) ∧
    frontierNodes T D T p = [D.root] ∧
    ¬IsVtreeCompleteSmooth T Dcollapsed ∧ frontierNodes T Dcollapsed T p = [] := by
  intro T D Dcollapsed p
  have hT : T.IsValid := by simp [T, Vtree.IsValid, Vtree.vars]
  have hwfD : WellFormed D := ⟨by decide, fun i nd hi => by
    rcases i with _ | _ | _ | _ | _ | i <;> simp [D] at hi <;> subst hi <;> decide⟩
  have hv0 : varsAt D.nodes 0 = {0} := varsAt_lit _ rfl
  have hv1 : varsAt D.nodes 1 = {1} := varsAt_lit _ rfl
  have hv2 : varsAt D.nodes 2 = {1} := varsAt_lit _ rfl
  have hv3 : varsAt D.nodes 3 = {1} := by
    rw [varsAt_orNode (by rfl) (by decide)]; simp [unionFinsets, hv1, hv2]
  have hv4 : varsAt D.nodes 4 = {0, 1} := by
    rw [varsAt_andNode (by rfl) (by decide)]; simp [unionFinsets, hv0, hv3]
  have he0 (z : Fin 2 → Bool) : evalAt D.nodes z 0 = z 0 := by rw [evalAt_lit D.nodes z rfl]; rfl
  have he1 (z : Fin 2 → Bool) : evalAt D.nodes z 1 = !z 1 := by rw [evalAt_lit D.nodes z rfl]; rfl
  have he2 (z : Fin 2 → Bool) : evalAt D.nodes z 2 = z 1 := by rw [evalAt_lit D.nodes z rfl]; rfl
  have he3 (z : Fin 2 → Bool) : evalAt D.nodes z 3 = (!z 1 || z 1) := by
    rw [evalAt_orNode (by rfl) (by decide)]; simp [he1, he2]
  have he4 (z : Fin 2 → Bool) : evalAt D.nodes z 4 = (z 0 && (!z 1 || z 1)) := by
    rw [evalAt_andNode (by rfl) (by decide)]; simp [he0, he3]
  have hR4 : 4 ∈ nnfReachableFrom D.nodes 4 := mem_nnfReachableFrom_self _ _
  have hR0 : 0 ∈ nnfReachableFrom D.nodes 4 :=
    nnfReachableFrom_child _ _ 4 hR4 _ rfl 0 (by simp [NNFNode.children]) (by omega)
  have hR3 : 3 ∈ nnfReachableFrom D.nodes 4 :=
    nnfReachableFrom_child _ _ 4 hR4 _ rfl 3 (by simp [NNFNode.children]) (by omega)
  have hR1 : 1 ∈ nnfReachableFrom D.nodes 4 :=
    nnfReachableFrom_child _ _ 3 hR3 _ rfl 1 (by simp [NNFNode.children]) (by omega)
  have hR2 : 2 ∈ nnfReachableFrom D.nodes 4 :=
    nnfReachableFrom_child _ _ 3 hR3 _ rfl 2 (by simp [NNFNode.children]) (by omega)
  have hstD : IsStructDDNNF T D := by
    refine ⟨⟨hwfD, ?_, ?_⟩, ?_, hT, ?_, ?_⟩
    · intro i kids hi p' q' hpq
      rcases i with _ | _ | _ | _ | _ | i <;> simp [D] at hi; subst hi
      obtain ⟨h0, h1⟩ := fin2_idx _ _ rfl hpq; rw [h0, h1]; simp [hv0, hv3]
    · intro i kids hi p' q' hpq x
      rcases i with _ | _ | _ | _ | _ | i <;> simp [D] at hi; subst hi
      obtain ⟨h0, h1⟩ := fin2_idx _ _ rfl hpq; rw [h0, h1]; rw [he1, he2]; cases x 1 <;> simp
    · intro i kids hi; rcases i with _ | _ | _ | _ | _ | i <;> simp [D] at hi; exact ⟨0, 3, hi.symm⟩
    · intro i w pos hi
      rcases i with _ | _ | _ | _ | _ | i <;> simp [D] at hi <;> rcases hi with ⟨rfl, rfl⟩ <;> simp [T, Vtree.vars]
    · intro i l r hi
      rcases i with _ | _ | _ | _ | _ | i <;> simp [D] at hi; rcases hi with ⟨rfl, rfl⟩
      exact ⟨.leaf 0, .leaf 1, Vtree.Subtree.refl _,
        Or.inl ⟨by simp [hv0, Vtree.vars], by simp [hv3, Vtree.vars]⟩⟩
  have hVT : T.vars = ({0, 1} : Finset (Fin 2)) := by simp [T, Vtree.vars]
  have hd0 : dnodeOf T D 0 = .leaf 0 := by
    have hlc := T.lowestCover_spec hT (varsAt D.nodes 0) ⟨0, by rw [hv0]; simp⟩
      (by rw [hv0, hVT]; simp)
    rw [dnodeOf]; rcases hlc.1 with hEq | hL | hR
    · exfalso; exact (hlc.2.2.1 _ _ hEq).1 (by rw [hv0]; simp [Vtree.vars])
    · simpa [Vtree.Subtree] using hL
    · exfalso; have h0 := hR.vars_subset (hlc.2.1 (show (0 : Fin 2) ∈ varsAt D.nodes 0 by rw [hv0]; simp))
      simp [Vtree.vars] at h0
  have hd_leaf1 : ∀ i, varsAt D.nodes i = {1} → dnodeOf T D i = .leaf 1 := fun i hvi => by
    have hlc := T.lowestCover_spec hT (varsAt D.nodes i) ⟨1, by rw [hvi]; simp⟩
      (by rw [hvi, hVT]; simp)
    rw [dnodeOf]; rcases hlc.1 with hEq | hL | hR
    · exfalso; exact (hlc.2.2.1 _ _ hEq).2 (by rw [hvi]; simp [Vtree.vars])
    · exfalso; have h1 := hL.vars_subset (hlc.2.1 (show (1 : Fin 2) ∈ varsAt D.nodes i by rw [hvi]; simp))
      simp [Vtree.vars] at h1
    · simpa [Vtree.Subtree] using hR
  have hd4 : dnodeOf T D 4 = T := by
    have hlc := T.lowestCover_spec hT (varsAt D.nodes 4) ⟨0, by rw [hv4]; simp⟩
      (by rw [hv4, hVT])
    rw [dnodeOf]; rcases hlc.1 with hEq | hL | hR
    · exact hEq
    · exfalso; have h1 := hL.vars_subset (hlc.2.1 (show (1 : Fin 2) ∈ varsAt D.nodes 4 by rw [hv4]; simp))
      simp [Vtree.vars] at h1
    · exfalso; have h0 := hR.vars_subset (hlc.2.1 (show (0 : Fin 2) ∈ varsAt D.nodes 4 by rw [hv4]; simp))
      simp [Vtree.vars] at h0
  refine ⟨⟨hstD, ?_, fun i hi => ?_, by rw [hv4, hVT], fun i hi => ?_⟩, ?_, fun x => ?_, ?_, fun hcs => ?_, ?_⟩
  · intro i kids hi c hc
    rcases i with _ | _ | _ | _ | _ | i <;> simp [D] at hi; subst hi
    simp at hc; rcases hc with rfl | rfl <;> simp [hv1, hv2, hv3]
  · rcases i with _ | _ | _ | _ | _ | i <;>
      first | exact hR0 | exact hR1 | exact hR2 | exact hR3 | exact hR4 | (exfalso; dsimp [D] at hi; omega)
  · rcases i with _ | _ | _ | _ | _ | i
    · rw [hv0, hd0]; simp [Vtree.vars]
    · rw [hv1, hd_leaf1 1 hv1]; simp [Vtree.vars]
    · rw [hv2, hd_leaf1 2 hv2]; simp [Vtree.vars]
    · rw [hv3, hd_leaf1 3 hv3]; simp [Vtree.vars]
    · rw [hv4, hd4, hVT]
    · exfalso; dsimp [D] at hi; omega
  · intro i kids hi c hc ⟨ks', hck⟩
    rcases i with _ | _ | _ | _ | _ | i <;> simp [D] at hi; subst hi
    simp at hc; rcases hc with rfl | rfl <;> simp [D] at hck
  · change evalAt Dcollapsed.nodes x 0 = evalAt D.nodes x 4
    rw [evalAt_lit Dcollapsed.nodes x rfl, he4]; cases x 1 <;> simp
  · dsimp only [frontierNodes, frontierNodesAux]; simp [D, hd4]
  · have h1 : (1 : Fin 2) ∈ T.vars := by simp [T, Vtree.vars]
    have hcr := hcs.2.2.2.1; have hvc : varsAt Dcollapsed.nodes Dcollapsed.root = {0} := varsAt_lit _ rfl
    rw [← hcr, hvc] at h1; simp at h1
  · have hvc : varsAt Dcollapsed.nodes 0 = {0} := varsAt_lit _ rfl
    have hd0 : dnodeOf T Dcollapsed 0 = .leaf 0 := by
      simp [dnodeOf, hvc, T, Vtree.lowestCover, Vtree.vars]
    have hne : (Vtree.leaf 0 : Vtree 2) ≠ T := by simp [T]
    have hnot : ¬(T.vars ⊆ (Vtree.leaf 0 : Vtree 2).vars) := fun hc => by
      have : (1 : Fin 2) ∈ (Vtree.leaf 0 : Vtree 2).vars := hc (by simp [T, Vtree.vars])
      simp [Vtree.vars] at this
    dsimp only [frontierNodes, frontierNodesAux]
    simp only [Dcollapsed, hd0, hne, ↓reduceIte, hnot, List.dedup_nil]

/-! ## Section 2: Balanced Split Vtree & Wegener-Free `SDD_T` Exponential Lower Bound (`[BF21-E2]`) -/

/-- Right-linear vtree over `{start, ..., start + len - 1} ⊆ Fin n`. -/
def rangeRightVtree (n start : Nat) : (len : Nat) → start + len ≤ n → 0 < len → Vtree n
  | 0, _, hlen => False.elim (Nat.not_lt_zero _ hlen)
  | 1, _, _ => .leaf ⟨start, by omega⟩
  | m + 2, h, _ =>
      .node (.leaf ⟨start, by omega⟩) (rangeRightVtree n (start + 1) (m + 1) (by omega) (by omega))

/-- Exact variable support of `rangeRightVtree`. -/
theorem mem_rangeRightVtree_vars {n start len : Nat} (h : start + len ≤ n) (hlen : 0 < len)
    (w : Fin n) :
    w ∈ (rangeRightVtree n start len h hlen).vars ↔ start ≤ w.val ∧ w.val < start + len := by
  induction len generalizing start with
  | zero => exact absurd hlen (Nat.not_lt_zero _)
  | succ len ih =>
    cases len with
    | zero =>
      simp only [rangeRightVtree, Vtree.vars, Finset.mem_singleton, Fin.ext_iff]
      omega
    | succ m =>
      simp only [rangeRightVtree, Vtree.vars, Finset.mem_union, Finset.mem_singleton, ih]
      simp only [Fin.ext_iff]
      omega

/-- Every `rangeRightVtree` is a valid vtree with pairwise disjoint leaves. -/
theorem rangeRightVtree_isValid {n start len : Nat} (h : start + len ≤ n) (hlen : 0 < len) :
    (rangeRightVtree n start len h hlen).IsValid := by
  induction len generalizing start with
  | zero => exact absurd hlen (Nat.not_lt_zero _)
  | succ len ih =>
    cases len with
    | zero => simp [rangeRightVtree, Vtree.IsValid]
    | succ m =>
      refine ⟨trivial, ih (by omega) (by omega), Finset.disjoint_left.2 fun w hwL hwR => ?_⟩
      simp only [Vtree.vars, Finset.mem_singleton, Fin.ext_iff] at hwL
      rw [mem_rangeRightVtree_vars] at hwR
      omega

/-- Left half `T_L` (`{0 .. 5k - 1}`) of `hwbSplitVtree k hk`. -/
def hwbLeftVtree (k : Nat) (hk : 1 ≤ k) : Vtree (10 * k) :=
  rangeRightVtree (10 * k) 0 (5 * k) (by omega) (by omega)

/-- Right half `T_R` (`{5k .. 10k - 1}`) of `hwbSplitVtree k hk`. -/
def hwbRightVtree (k : Nat) (hk : 1 ≤ k) : Vtree (10 * k) :=
  rangeRightVtree (10 * k) (5 * k) (5 * k) (by omega) (by omega)

/-- Fixed vtree `T` on `n = 10 * k` variables whose root splits `{0 .. 5k - 1}` and `{5k .. 10k - 1}`. -/
def hwbSplitVtree (k : Nat) (hk : 1 ≤ k) : Vtree (10 * k) :=
  .node (hwbLeftVtree k hk) (hwbRightVtree k hk)

/-- Exact variable memberships in `hwbLeftVtree` and `hwbRightVtree`. -/
theorem mem_hwbLeftVtree_vars {k : Nat} (hk : 1 ≤ k) (w : Fin (10 * k)) :
    w ∈ (hwbLeftVtree k hk).vars ↔ w.val < 5 * k := by
  simp [hwbLeftVtree, mem_rangeRightVtree_vars]

/-- Exact variable membership in `hwbRightVtree`. -/
theorem mem_hwbRightVtree_vars {k : Nat} (hk : 1 ≤ k) (w : Fin (10 * k)) :
    w ∈ (hwbRightVtree k hk).vars ↔ 5 * k ≤ w.val := by
  rw [hwbRightVtree, mem_rangeRightVtree_vars]; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩

/-- `hwbSplitVtree k hk` is a valid vtree for every `k ≥ 1`. -/
theorem hwbSplitVtree_isValid {k : Nat} (hk : 1 ≤ k) : (hwbSplitVtree k hk).IsValid :=
  ⟨rangeRightVtree_isValid (by omega) (by omega),
   rangeRightVtree_isValid (by omega) (by omega),
   Finset.disjoint_left.2 fun w hwL hwR => by
     rw [mem_hwbLeftVtree_vars] at hwL; rw [mem_hwbRightVtree_vars] at hwR; omega⟩

/-- Hamming weight over the slice `[start, start + len) ⊆ Fin n`. -/
def sliceWeight {n : Nat} (x : Fin n → Bool) (start len : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin n => start ≤ i.val ∧ i.val < start + len ∧ x i = true).card

/-- Splice helper splitting `hammingWeight` across `[0, m)` and `[m, n)`. -/
theorem hammingWeight_split {n m : Nat} (hm : m ≤ n) (x : Fin n → Bool) :
    hammingWeight x = sliceWeight x 0 m + sliceWeight x m (n - m) := by
  unfold hammingWeight sliceWeight
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => 0 ≤ i.val ∧ i.val < 0 + m ∧ x i = true)
      (Finset.univ.filter fun i : Fin n => m ≤ i.val ∧ i.val < m + (n - m) ∧ x i = true) :=
    Finset.disjoint_left.2 fun i hi1 hi2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; rw [Finset.ext_iff]; intro i; have := i.isLt
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hxi : x i = true <;> simp [hxi]
  omega

/-- Auxiliary `2 ^ (2 * k)` witness assignment on `[0, 5k)` with constant left Hamming weight `2 * k`. -/
def hwbPrefixWitness (k : Nat) (a : Fin (2 * k) → Bool) : Fin (10 * k) → Bool :=
  let s := (Finset.univ.filter fun j : Fin (2 * k) => a j = true).card
  fun i =>
    if _ : i.val < 2 * k then decide (i.val < 2 * k - s)
    else if h2 : 3 * k ≤ i.val ∧ i.val < 5 * k then a ⟨i.val - 3 * k, by omega⟩
    else false

/-- Every `hwbPrefixWitness` sets bits only in `{0 .. 5k - 1}` and has exact Hamming weight `2 * k`. -/
theorem sliceWeight_hwbPrefixWitness {k : Nat} (_hk : 1 ≤ k) (a : Fin (2 * k) → Bool) :
    sliceWeight (hwbPrefixWitness k a) 0 (5 * k) = 2 * k ∧
    sliceWeight (hwbPrefixWitness k a) (5 * k) (5 * k) = 0 := by
  set s := (Finset.univ.filter fun j : Fin (2 * k) => a j = true).card
  have hsLe : s ≤ 2 * k := by
    calc s ≤ (Finset.univ : Finset (Fin (2 * k))).card := Finset.card_filter_le _ _
      _ = 2 * k := Fintype.card_fin _
  have hwR : sliceWeight (hwbPrefixWitness k a) (5 * k) (5 * k) = 0 := by
    rw [sliceWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    simp only [hwbPrefixWitness, show ¬(i.val < 2 * k) by omega, ↓reduceDIte,
      show ¬(3 * k ≤ i.val ∧ i.val < 5 * k) by omega] at h
    exact Bool.noConfusion h.2.2
  refine ⟨?_, hwR⟩
  have h1 : (Finset.univ.filter fun i : Fin (10 * k) =>
      0 ≤ i.val ∧ i.val < 0 + 5 * k ∧ hwbPrefixWitness k a i = true) =
      (Finset.univ.filter fun i : Fin (10 * k) => i.val < 2 * k - s) ∪
      (Finset.univ.filter fun i : Fin (10 * k) =>
        ∃ h : 3 * k ≤ i.val ∧ i.val < 5 * k, a ⟨i.val - 3 * k, by omega⟩ = true) := by
    rw [Finset.ext_iff]; intro i
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hwbPrefixWitness]
    constructor
    · rintro ⟨_, hi5, hwit⟩
      by_cases h1 : i.val < 2 * k
      · left; simp only [h1, ↓reduceDIte, decide_eq_true_eq] at hwit; exact hwit
      · by_cases h2 : 3 * k ≤ i.val ∧ i.val < 5 * k
        · right; simp only [h1, h2, ↓reduceDIte] at hwit; exact ⟨h2, hwit⟩
        · simp only [h1, h2, ↓reduceDIte] at hwit; exact absurd hwit Bool.false_ne_true
    · rintro (hi1 | ⟨h2, ha⟩)
      · refine ⟨Nat.zero_le _, by omega, ?_⟩
        simp only [show i.val < 2 * k by omega, ↓reduceDIte, decide_eq_true_iff]; exact hi1
      · refine ⟨Nat.zero_le _, by omega, ?_⟩
        simp only [show ¬(i.val < 2 * k) by omega, h2, ↓reduceDIte]; exact ha
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin (10 * k) => i.val < 2 * k - s)
      (Finset.univ.filter fun i : Fin (10 * k) =>
        ∃ h : 3 * k ≤ i.val ∧ i.val < 5 * k, a ⟨i.val - 3 * k, by omega⟩ = true) :=
    Finset.disjoint_left.2 fun i hi1 hi2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rcases hi2 with ⟨h2, _⟩; omega
  rw [sliceWeight, h1, Finset.card_union_of_disjoint hdisj]
  have hc1 : (Finset.univ.filter fun i : Fin (10 * k) => i.val < 2 * k - s).card = 2 * k - s := by
    let f : Fin (2 * k - s) → Fin (10 * k) := fun j => ⟨j.val, by omega⟩
    have hf : Function.Injective f := fun x y h => Fin.ext (Fin.mk.inj h)
    have him : Finset.univ.image f = Finset.univ.filter fun i : Fin (10 * k) => i.val < 2 * k - s := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
    rw [← him, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hc2 : (Finset.univ.filter fun i : Fin (10 * k) =>
      ∃ h : 3 * k ≤ i.val ∧ i.val < 5 * k, a ⟨i.val - 3 * k, by omega⟩ = true).card = s := by
    let g : { j : Fin (2 * k) // a j = true } → Fin (10 * k) := fun j => ⟨3 * k + j.1.val, by omega⟩
    have hg : Function.Injective g := fun x y h => Subtype.ext (Fin.ext (by
      have := Fin.mk.inj h; omega))
    have him : Finset.univ.image g = Finset.univ.filter fun i : Fin (10 * k) =>
        ∃ h : 3 * k ≤ i.val ∧ i.val < 5 * k, a ⟨i.val - 3 * k, by omega⟩ = true := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Subtype.exists]
      constructor
      · rintro ⟨j, hj, hEq⟩
        have hv : i.val = 3 * k + j.val := by rw [← hEq]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hidx : (⟨i.val - 3 * k, by omega⟩ : Fin (2 * k)) = j := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hj
      · rintro ⟨h2, ha⟩
        exact ⟨⟨i.val - 3 * k, by omega⟩, ha, Fin.ext (by dsimp only [g]; omega)⟩
    rw [← him, Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_subtype]
  rw [hc1, hc2]; omega

/-- **`[BF21-E2]` Wegener-Free Fixed-Vtree `SDD_T` Lower Bound (`≥ 2 ^ (n / 5)`):**
every `SDD` respecting `hwbSplitVtree k hk` (`n = 10 * k`, `k ≥ 1`) computing either `hwb (10 * k)`
or `!hwb (10 * k)` has size at least `2 ^ (2 * k)` (`≥ 2 ^ (n / 5 - 1)`), proved directly from
`partition_size_ge_distinct_cofactors` with zero central-binomial or Wegener machinery. -/
theorem bf21_e2_hwbSplit_sdd_exp_lb {k : Nat} (hk : 1 ≤ k) {G : SDD (10 * k)}
    (hresp : IsSDDRespecting (hwbSplitVtree k hk) G)
    (neg : Bool) (heval : ∀ x : Fin (10 * k) → Bool, evalSDD G x = Bool.xor neg (hwb (10 * k) x)) :
    2 ^ (2 * k) ≤ G.size ∧ 2 ^ (10 * k / 5 - 1) ≤ G.size := by
  have hrootLt : G.root < G.nodes.length := hresp.2.1.1
  have hrootResp : RespectsSubtree G.nodes (hwbSplitVtree k hk) G.root := hresp.2.2
  have hEq : ∀ x, evalSDDAt G.nodes x G.root = Bool.xor neg (hwb (10 * k) x) := heval
  have hXorInj : ∀ b₁ b₂ : Bool, Bool.xor neg b₁ ≠ Bool.xor neg b₂ → True := fun _ _ _ => trivial
  have hnotConst : ∀ b : Bool, G.nodes[G.root]? ≠ some (.const b) := fun b hnd => by
    have h0 := hEq (fun _ => false)
    have h1 := hEq (fun _ => true)
    have hw0 : hammingWeight (fun _ : Fin (10 * k) => false) = 0 := by
      simp [hammingWeight]
    have hw1 : hammingWeight (fun _ : Fin (10 * k) => true) = 10 * k := by
      simp [hammingWeight]
    have hv0 : hwb (10 * k) (fun _ => false) = false := by simp [hwb, hw0]
    have hv1 : hwb (10 * k) (fun _ => true) = true := by
      simp only [hwb, hw1, show 0 < 10 * k by omega, ↓reduceDIte]
    rw [evalSDDAt_const G.nodes _ hnd] at h0 h1
    rw [hv0] at h0; rw [hv1] at h1
    cases neg <;> simp_all
  have hnotLit : ∀ w pos, G.nodes[G.root]? ≠ some (.lit w pos) := fun w pos hnd => by
    let x0 : Fin (10 * k) → Bool := fun _ => false
    let x1 : Fin (10 * k) → Bool := fun i =>
      if w.val = 10 * k - 2 then decide (i.val < 10 * k - 2) else decide (i ≠ w)
    have hx0w : x0 w = false := rfl
    have hx1w : x1 w = false := by
      dsimp only [x1]; split_ifs with hw
      · simp [hw]
      · simp
    have hx1wt : hammingWeight x1 = if w.val = 10 * k - 2 then 10 * k - 2 else 10 * k - 1 := by
      dsimp only [x1]; split_ifs with hw
      · let f : Fin (10 * k - 2) → Fin (10 * k) := fun j => ⟨j.val, by omega⟩
        have hf : Function.Injective f := fun a b h => Fin.ext (Fin.mk.inj h)
        have him : Finset.univ.image f =
            Finset.univ.filter fun i : Fin (10 * k) => decide (i.val < 10 * k - 2) = true := by
          ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
        rw [hammingWeight, ← him, Finset.card_image_of_injective _ hf, Finset.card_fin]
      · have hfilt : (Finset.univ.filter fun i : Fin (10 * k) => decide (i ≠ w) = true) =
            Finset.univ.erase w := by
          ext i; simp [Finset.mem_erase, and_comm]
        rw [hammingWeight, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hx1hwb : hwb (10 * k) x1 = true := by
      dsimp only [hwb]
      have hpos : 0 < hammingWeight x1 := by rw [hx1wt]; split_ifs <;> omega
      simp only [hpos, ↓reduceDIte]
      by_cases hw : w.val = 10 * k - 2
      · have hwt : hammingWeight x1 = 10 * k - 2 := by rw [hx1wt]; simp [hw]
        dsimp only [x1]; simp only [hw, ↓reduceIte, decide_eq_true_eq]
        simp only [x1, hw, ↓reduceIte] at hwt; rw [hwt]; omega
      · have hwt : hammingWeight x1 = 10 * k - 1 := by rw [hx1wt]; simp [hw]
        dsimp only [x1]; simp only [hw, ↓reduceIte, decide_eq_true_eq]
        intro h; apply hw; have hv := congrArg Fin.val h
        simp only [x1, hw, ↓reduceIte] at hwt; dsimp at hv; rw [hwt] at hv; omega
    have hw0 : hammingWeight x0 = 0 := by simp [hammingWeight, x0]
    have hx0hwb : hwb (10 * k) x0 = false := by simp [hwb, hw0]
    have h0 := hEq x0; have h1 := hEq x1
    rw [evalSDDAt_lit G.nodes _ hnd] at h0 h1
    rw [hx0w] at h0; rw [hx1w] at h1
    rw [hx0hwb] at h0; rw [hx1hwb] at h1
    rw [h0] at h1; cases neg <;> simp at h1
  cases hnd : G.nodes[G.root]? with
  | none =>
    exfalso; have := List.getElem?_eq_getElem hrootLt; rw [this] at hnd; cases hnd
  | some nd =>
    cases nd with
    | const b => exact absurd hnd (hnotConst b)
    | lit w pos => exact absurd hnd (hnotLit w pos)
    | decomp u elems =>
      rw [RespectsSubtree, hnd] at hrootResp
      rcases hrootResp with ⟨huSub, l, r, huEq, helems, hpart⟩
      have huFull : u = hwbSplitVtree k hk := by
        rcases huSub with rfl | huL | huR
        · rfl
        · exfalso
          have hdep : DependsOnlyOn (fun x => evalSDDAt G.nodes x G.root) (hwbLeftVtree k hk).vars :=
            (by rw [RespectsSubtree, hnd]; exact ⟨huL, l, r, huEq, helems, hpart⟩ :
              RespectsSubtree G.nodes (hwbLeftVtree k hk) G.root).dependsOnlyOn
          let x1 : Fin (10 * k) → Bool := fun i => decide (i.val < 4 * k)
          let x2 : Fin (10 * k) → Bool := fun i => decide (i.val < 4 * k ∨ (5 * k ≤ i.val ∧ i.val < 6 * k))
          have hagree : ∀ w ∈ (hwbLeftVtree k hk).vars, x1 w = x2 w := fun w hw => by
            rw [mem_hwbLeftVtree_vars] at hw
            simp only [x1, x2, decide_eq_decide]; omega
          have heq12 := hdep x1 x2 hagree
          have hw1 : hammingWeight x1 = 4 * k := by
            let f : Fin (4 * k) → Fin (10 * k) := fun j => ⟨j.val, by omega⟩
            have him : Finset.univ.image f = Finset.univ.filter fun i : Fin (10 * k) => x1 i = true := by
              ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, x1, decide_eq_true_eq]
              exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
            rw [hammingWeight, ← him, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
              Finset.card_fin]
          have hw2 : hammingWeight x2 = 5 * k := by
            let f : Fin (5 * k) → Fin (10 * k) := fun j =>
              if h : j.val < 4 * k then ⟨j.val, by omega⟩ else ⟨k + j.val, by omega⟩
            have hf : Function.Injective f := fun a b h => Fin.ext (by
              simp only [f] at h; split_ifs at h with ha hb <;> have hv := Fin.mk.inj h <;> omega)
            have him : Finset.univ.image f = Finset.univ.filter fun i : Fin (10 * k) => x2 i = true := by
              ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, x2, decide_eq_true_eq]
              constructor
              · rintro ⟨j, hj⟩; rw [← hj]; simp only [f]; split_ifs with ha <;> dsimp <;> omega
              · rintro (hi | hi)
                · exact ⟨⟨i.val, by omega⟩, by simp only [f, show i.val < 4 * k by omega, ↓reduceDIte]⟩
                · exact ⟨⟨i.val - k, by omega⟩, by
                    simp only [f, show ¬(i.val - k < 4 * k) by omega, ↓reduceDIte]
                    ext; dsimp; omega⟩
            rw [hammingWeight, ← him, Finset.card_image_of_injective _ hf, Finset.card_fin]
          have hv1 : hwb (10 * k) x1 = true := by
            simp only [hwb, hw1, show 0 < 4 * k by omega, ↓reduceDIte, x1]
            simp [show 4 * k - 1 < 4 * k by omega]
          have hv2 : hwb (10 * k) x2 = false := by
            simp only [hwb, hw2, show 0 < 5 * k by omega, ↓reduceDIte, x2]
            simp [show ¬(5 * k - 1 < 4 * k) by omega, show ¬(5 * k ≤ 5 * k - 1) by omega]
          dsimp only at heq12
          rw [hEq x1, hEq x2, hv1, hv2] at heq12
          cases neg <;> simp at heq12
        · exfalso
          have hdep : DependsOnlyOn (fun x => evalSDDAt G.nodes x G.root) (hwbRightVtree k hk).vars :=
            (by rw [RespectsSubtree, hnd]; exact ⟨huR, l, r, huEq, helems, hpart⟩ :
              RespectsSubtree G.nodes (hwbRightVtree k hk) G.root).dependsOnlyOn
          let x1 : Fin (10 * k) → Bool := fun _ => false
          let x2 : Fin (10 * k) → Bool := fun i => decide (i.val < 5 * k)
          have hagree : ∀ w ∈ (hwbRightVtree k hk).vars, x1 w = x2 w := fun w hw => by
            rw [mem_hwbRightVtree_vars] at hw
            simp [x1, x2, show ¬(w.val < 5 * k) by omega]
          have heq12 := hdep x1 x2 hagree
          have hw1 : hammingWeight x1 = 0 := by simp [hammingWeight, x1]
          have hw2 : hammingWeight x2 = 5 * k := by
            let f : Fin (5 * k) → Fin (10 * k) := fun j => ⟨j.val, by omega⟩
            have him : Finset.univ.image f = Finset.univ.filter fun i : Fin (10 * k) => x2 i = true := by
              ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, x2, decide_eq_true_eq]
              exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
            rw [hammingWeight, ← him, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
              Finset.card_fin]
          have hv1 : hwb (10 * k) x1 = false := by simp [hwb, hw1]
          have hv2 : hwb (10 * k) x2 = true := by
            simp only [hwb, hw2, show 0 < 5 * k by omega, ↓reduceDIte, x2]
            simp [show 5 * k - 1 < 5 * k by omega]
          dsimp only at heq12
          rw [hEq x1, hEq x2, hv1, hv2] at heq12
          cases neg <;> simp at heq12
      subst huFull
      simp only [hwbSplitVtree, Vtree.node.injEq] at huEq
      rcases huEq with ⟨rfl, rfl⟩
      have hdisjLR : Disjoint (hwbLeftVtree k hk).vars (hwbRightVtree k hk).vars :=
        (hwbSplitVtree_isValid hk).2.2
      have hltE : ∀ e ∈ elems, e.1 < G.root ∧ e.2 < G.root := fun e he => by
        rcases helems e he with ⟨hp, hs, _⟩; exact ⟨hp, hs⟩
      have hdepP : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt G.nodes x e.1) (hwbLeftVtree k hk).vars :=
        fun e he => (helems e he).2.2.1.dependsOnlyOn
      have hdepS : ∀ e ∈ elems, DependsOnlyOn (fun x => evalSDDAt G.nodes x e.2) (hwbRightVtree k hk).vars :=
        fun e he => (helems e he).2.2.2.dependsOnlyOn
      have hinj : Function.Injective fun a : Fin (2 * k) → Bool =>
          cofactorOn (hwbLeftVtree k hk).vars (fun x => evalSDDAt G.nodes x G.root) (hwbPrefixWitness k a) := by
        intro a1 a2 hceq
        funext j
        by_contra hne
        let y : Fin (10 * k) → Bool := fun i => decide (5 * k ≤ i.val ∧ i.val < 5 * k + (k + 1 + j.val))
        let z1 : Fin (10 * k) → Bool := fun i =>
          if i ∈ (hwbLeftVtree k hk).vars then hwbPrefixWitness k a1 i else y i
        let z2 : Fin (10 * k) → Bool := fun i =>
          if i ∈ (hwbLeftVtree k hk).vars then hwbPrefixWitness k a2 i else y i
        have hzs (a : Fin (2 * k) → Bool) :
            hammingWeight (fun i => if i ∈ (hwbLeftVtree k hk).vars then hwbPrefixWitness k a i else y i) =
              3 * k + j.val + 1 := by
          let z : Fin (10 * k) → Bool := fun i =>
            if i ∈ (hwbLeftVtree k hk).vars then hwbPrefixWitness k a i else y i
          rw [hammingWeight_split (by omega : 5 * k ≤ 10 * k) z]
          have hL : sliceWeight z 0 (5 * k) = sliceWeight (hwbPrefixWitness k a) 0 (5 * k) := by
            simp only [sliceWeight]; congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, z]
            constructor
            · rintro ⟨_, hi5, hzi⟩
              have him := (mem_hwbLeftVtree_vars hk i).2 (by omega)
              simp only [him, ↓reduceIte] at hzi
              exact ⟨Nat.zero_le _, hi5, hzi⟩
            · rintro ⟨_, hi5, hzi⟩
              have him := (mem_hwbLeftVtree_vars hk i).2 (by omega)
              simp only [him, ↓reduceIte]
              exact ⟨Nat.zero_le _, hi5, hzi⟩
          have hR : sliceWeight z (5 * k) (10 * k - 5 * k) = k + 1 + j.val := by
            have hSub : 10 * k - 5 * k = 5 * k := by omega
            let f : Fin (k + 1 + j.val) → Fin (10 * k) := fun m => ⟨5 * k + m.val, by omega⟩
            have hf : Function.Injective f := fun u v h => Fin.ext (by have := Fin.mk.inj h; omega)
            have him : Finset.univ.image f = Finset.univ.filter fun i : Fin (10 * k) =>
                5 * k ≤ i.val ∧ i.val < 5 * k + (10 * k - 5 * k) ∧ z i = true := by
              ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, z]
              constructor
              · rintro ⟨m, hm⟩; rw [← hm]; dsimp only [f]
                have hnot : (⟨5 * k + m.val, by omega⟩ : Fin (10 * k)) ∉ (hwbLeftVtree k hk).vars := by
                  rw [mem_hwbLeftVtree_vars]; dsimp; omega
                simp only [hnot, ↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
                simp only [y, decide_eq_true_eq]; exact ⟨by omega, by omega⟩
              · rintro ⟨hi5, _, hzi⟩
                simp only [show i ∉ (hwbLeftVtree k hk).vars by rw [mem_hwbLeftVtree_vars]; omega, ↓reduceIte] at hzi
                simp only [y, decide_eq_true_eq] at hzi
                exact ⟨⟨i.val - 5 * k, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
            rw [sliceWeight, ← him, Finset.card_image_of_injective _ hf, Finset.card_fin]
          rw [hL, hR, (sliceWeight_hwbPrefixWitness hk a).1]; omega
        have hvz (a : Fin (2 * k) → Bool) :
            hwb (10 * k) (fun i => if i ∈ (hwbLeftVtree k hk).vars then hwbPrefixWitness k a i else y i) =
              a j := by
          let z := fun i => if i ∈ (hwbLeftVtree k hk).vars then hwbPrefixWitness k a i else y i
          change hwb (10 * k) z = a j
          have hw : hammingWeight z = 3 * k + j.val + 1 := hzs a
          have hwPos : 0 < hammingWeight z := by rw [hw]; omega
          simp only [hwb, hwPos, ↓reduceDIte]
          have hfin : (⟨hammingWeight z - 1, by have := hammingWeight_le z; omega⟩ : Fin (10 * k)) =
              ⟨3 * k + j.val, by omega⟩ := Fin.ext (by dsimp; rw [hw]; omega)
          rw [hfin]
          have hmem : (⟨3 * k + j.val, by omega⟩ : Fin (10 * k)) ∈ (hwbLeftVtree k hk).vars := by
            rw [mem_hwbLeftVtree_vars]; dsimp; omega
          have hnot : ¬((⟨3 * k + j.val, by omega⟩ : Fin (10 * k)).val < 2 * k) := by dsimp; omega
          have hin : 3 * k ≤ (⟨3 * k + j.val, by omega⟩ : Fin (10 * k)).val ∧
              (⟨3 * k + j.val, by omega⟩ : Fin (10 * k)).val < 5 * k := by dsimp; constructor <;> omega
          simp only [z, hmem, ↓reduceIte, hwbPrefixWitness, hnot, ↓reduceDIte, hin]
          exact congrArg a (Fin.ext (by dsimp; omega))
        have hcy := congrFun hceq y
        simp only [cofactorOn] at hcy
        rw [hEq, hEq, hvz a1, hvz a2] at hcy
        apply hne
        cases neg <;> simp_all
      have hcard := partition_size_ge_distinct_cofactors hdisjLR hnd hltE hdepP hdepS hpart
        (fun a => hwbPrefixWitness k a) hinj
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
      have hleElems : elems.length ≤ G.size := by
        have hmem : SDDNode.decomp (.node (hwbLeftVtree k hk) (hwbRightVtree k hk)) elems ∈ G.nodes :=
          List.mem_of_getElem? hnd
        have hds : elems.length ≤ G.decompSize := by
          rw [SDD.decompSize]
          exact List.le_sum_of_mem (List.mem_map.2 ⟨_, hmem, rfl⟩)
        exact Nat.le_trans hds (Nat.le_add_left _ _)
      have h1 : 2 ^ (2 * k) ≤ G.size := Nat.le_trans hcard hleElems
      have hpow : 10 * k / 5 - 1 ≤ 2 * k := by omega
      exact ⟨h1, Nat.le_trans (Nat.pow_le_pow_right (by omega) hpow) h1⟩

/-! ## Section 3: `O(n^3)` Fixed-Vtree `StructDDNNF_T` Construction (`Prop 4` & `[BF21-BUG-B]`) -/

/-- Every suffix of a `rangeRightVtree` is a `Vtree.Subtree` of the original tree. -/
theorem rangeRightVtree_suffix_subtree {n start len d : Nat} (h : start + len ≤ n) (hlen : 0 < len)
    (hd : d < len) :
    (rangeRightVtree n (start + d) (len - d) (by omega) (by omega)).Subtree
      (rangeRightVtree n start len h hlen) := by
  induction d generalizing start len with
  | zero => exact Vtree.Subtree.refl _
  | succ d ih =>
    rcases len with _ | _ | m
    · omega
    · omega
    · rw [rangeRightVtree]
      exact Or.inr (Or.inr (by
        convert ih (start := start + 1) (len := m + 1) (by omega) (by omega) (by omega) using 2 <;> omega))

/-- Splits `sliceWeight x start (m + 2)` at `start`. -/
theorem sliceWeight_succ {n start m : Nat} (h : start + (m + 2) ≤ n) (x : Fin n → Bool) :
    sliceWeight x start (m + 2) =
      (if x ⟨start, by omega⟩ then 1 else 0) + sliceWeight x (start + 1) (m + 1) := by
  let S := Finset.univ.filter fun i : Fin n => start ≤ i.val ∧ i.val < start + (m + 2) ∧ x i = true
  let T := Finset.univ.filter fun i : Fin n => start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1) ∧ x i = true
  let s0 : Fin n := ⟨start, by omega⟩
  have hs0Not : s0 ∉ T := by
    rw [Finset.mem_filter]; intro ⟨_, h1, _⟩; dsimp [s0] at h1; omega
  by_cases hx : x s0 = true
  · have hEq : S = insert s0 T := by
      rw [Finset.ext_iff]; intro i
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi1, hi2, hxi⟩
        by_cases hst : i.val = start
        · left; exact Fin.ext hst
        · right; exact ⟨by omega, by omega, hxi⟩
      · rintro (rfl | ⟨hi1, hi2, hxi⟩)
        · exact ⟨Nat.le_refl _, by dsimp [s0]; omega, hx⟩
        · exact ⟨by omega, by omega, hxi⟩
    change S.card = (if x s0 then 1 else 0) + T.card
    simp only [hx, ↓reduceIte, hEq, Finset.card_insert_of_notMem hs0Not]; omega
  · have hEq : S = T := by
      rw [Finset.ext_iff]; intro i
      rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi1, hi2, hxi⟩
        have hne : i.val ≠ start := fun he => by
          have : i = s0 := Fin.ext he
          rw [this] at hxi; exact hx hxi
        exact ⟨by omega, by omega, hxi⟩
      · rintro ⟨hi1, hi2, hxi⟩; exact ⟨by omega, by omega, hxi⟩
    change S.card = (if x s0 then 1 else 0) + T.card
    have hxf : x s0 = false := Bool.eq_false_iff.2 hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte, hEq, Nat.zero_add]

/-- Base-case `sliceWeight` over a 1-element slice. -/
theorem sliceWeight_one {n start : Nat} (h : start + 1 ≤ n) (x : Fin n → Bool) :
    sliceWeight x start 1 = if x ⟨start, by omega⟩ then 1 else 0 := by
  let s0 : Fin n := ⟨start, by omega⟩
  by_cases hx : x s0 = true
  · have hEq : (Finset.univ.filter fun i : Fin n => start ≤ i.val ∧ i.val < start + 1 ∧ x i = true) =
        {s0} := by
      rw [Finset.ext_iff]; intro i; rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, _⟩ => Fin.ext (by dsimp [s0]; omega),
        fun hi => hi ▸ ⟨Nat.le_refl _, by dsimp [s0]; omega, hx⟩⟩
    change (Finset.univ.filter fun i : Fin n => start ≤ i.val ∧ i.val < start + 1 ∧ x i = true).card =
      if x s0 then 1 else 0
    simp only [hEq, Finset.card_singleton, hx, ↓reduceIte]
  · have hEq : (Finset.univ.filter fun i : Fin n => start ≤ i.val ∧ i.val < start + 1 ∧ x i = true) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _ ⟨h1, h2, hxi⟩
      have : i = s0 := Fin.ext (by dsimp [s0]; omega)
      rw [this] at hxi; exact hx hxi
    change (Finset.univ.filter fun i : Fin n => start ≤ i.val ∧ i.val < start + 1 ∧ x i = true).card =
      if x s0 then 1 else 0
    have hxf : x s0 = false := Bool.eq_false_iff.2 hx
    simp only [hEq, Finset.card_empty, hxf, Bool.false_eq_true, ↓reduceIte]

/-- Upper bound `sliceWeight x start rem ≤ rem`. -/
theorem sliceWeight_le {n start rem : Nat} (h : start + rem ≤ n) (x : Fin n → Bool) :
    sliceWeight x start rem ≤ rem := by
  let f : Fin rem → Fin n := fun j => ⟨start + j.val, by omega⟩
  have hsub : (Finset.univ.filter fun i : Fin n => start ≤ i.val ∧ i.val < start + rem ∧ x i = true) ⊆
      Finset.univ.image f := by
    intro i hi; rw [Finset.mem_filter] at hi
    rw [Finset.mem_image]
    exact ⟨⟨i.val - start, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
  calc sliceWeight x start rem
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin rem)).card := Finset.card_image_le
    _ = rem := Fintype.card_fin rem

/-- Prefix table invariant for incremental structured `d-DNNF` table construction. -/
structure SegTableInv {n : Nat} (T : Vtree n) (nodes : List (NNFNode n)) : Prop where
  wf : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i
  bin : ∀ (i : Nat) (kids : List Nat), nodes[i]? = some (.andNode kids) → ∃ l r, kids = [l, r]
  det : ∀ (i : Nat) (kids : List Nat), nodes[i]? = some (.orNode kids) →
    ∀ (p q : Fin kids.length), p < q → ∀ x : Fin n → Bool,
      ¬(evalAt nodes x kids[p] = true ∧ evalAt nodes x kids[q] = true)
  respLit : ∀ (i : Nat) (w : Fin n) (pos : Bool), nodes[i]? = some (.lit w pos) → w ∈ T.vars
  respAnd : ∀ (i l r : Nat), nodes[i]? = some (.andNode [l, r]) →
    ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
      ((varsAt nodes l ⊆ vL.vars ∧ varsAt nodes r ⊆ vR.vars) ∨
       (varsAt nodes l ⊆ vR.vars ∧ varsAt nodes r ⊆ vL.vars))
  arityLe : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → nd.arity ≤ 2

/-- Converts a root-bounded `SegTableInv T G.nodes` into `IsStructDDNNF T G`. -/
theorem segTableInv_to_isStructDDNNF {n : Nat} {T : Vtree n} (hT : T.IsValid) {G : NNF n}
    (hinv : SegTableInv T G.nodes) (hroot : G.root < G.nodes.length) :
    IsStructDDNNF T G := by
  have hwf : WellFormed G := ⟨hroot, hinv.wf⟩
  have hbin : BinaryAndNNF G := hinv.bin
  have hresp : RespectsVtree T G := ⟨hT, hinv.respLit, hinv.respAnd⟩
  exact ⟨⟨hwf, isDecomposable_of_respectsVtree hbin hresp, hinv.det⟩, hbin, hresp⟩

/-- Empty table satisfies `SegTableInv T []`. -/
theorem segTableInv_nil {n : Nat} (T : Vtree n) : SegTableInv T [] :=
  ⟨fun i _ h => by simp at h, fun i _ h => by simp at h, fun i _ h => by simp at h,
   fun i _ _ h => by simp at h, fun i _ _ h => by simp at h, fun i _ h => by simp at h⟩

/-- Helper characterizing indices in `nodes ++ [nd]`. -/
private theorem getElem?_append_singleton {α : Type} (l : List α) (a : α) (i : Nat) (x : α)
    (h : (l ++ [a])[i]? = some x) :
    (i < l.length ∧ l[i]? = some x) ∨ (i = l.length ∧ a = x) := by
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi] at h; exact Or.inl ⟨hi, h⟩
  · have hge : l.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_append_right hge] at h
    rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      exact Or.inr ⟨rfl, h⟩
    · cases hk : i - l.length with
      | zero => omega
      | succ m =>
        rw [hk] at h; simp at h

/-- Appending a literal node `w ∈ T.vars` preserves `SegTableInv T`. -/
theorem segTableInv_push_lit {n : Nat} {T : Vtree n} {nodes : List (NNFNode n)}
    (hinv : SegTableInv T nodes) {w : Fin n} (pos : Bool) (hw : w ∈ T.vars) :
    SegTableInv T (nodes ++ [.lit w pos]) := by
  have hlen : (nodes ++ [.lit w pos])[nodes.length]? = some (.lit w pos) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i nd hm c hc
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨rfl, rfl⟩
    · exact hinv.wf i nd hi c hc
    · simp [NNFNode.children] at hc
  · intro i kids hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, hne⟩
    · exact hinv.bin i kids hi
    · cases hne
  · intro i kids hm p q hpq x
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨hi, hm'⟩ | ⟨_, hne⟩
    · have hpLt := Nat.lt_trans (hinv.wf i (.orNode kids) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (hinv.wf i (.orNode kids) hm' _ (List.getElem_mem q.isLt)) hi
      rw [evalAt_append_prefix nodes [.lit w pos] x kids[p] hpLt,
        evalAt_append_prefix nodes [.lit w pos] x kids[q] hqLt]
      exact hinv.det i kids hm' p q hpq x
    · cases hne
  · intro i w' pos' hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, hEq⟩
    · exact hinv.respLit i w' pos' hi
    · injection hEq with h1 _; rw [← h1]; exact hw
  · intro i l r hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨hi, hm'⟩ | ⟨_, hne⟩
    · have hlLt := Nat.lt_trans (hinv.wf i (.andNode [l, r]) hm' l (List.mem_cons_self ..)) hi
      have hrLt := Nat.lt_trans
        (hinv.wf i (.andNode [l, r]) hm' r (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hi
      rw [varsAt_append_prefix nodes [.lit w pos] l hlLt, varsAt_append_prefix nodes [.lit w pos] r hrLt]
      exact hinv.respAnd i l r hm'
    · cases hne
  · intro i nd hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, rfl⟩
    · exact hinv.arityLe i nd hi
    · simp [NNFNode.arity]

/-- Appending a binary `.andNode [l, r]` splitting across a subtree of `T` preserves `SegTableInv`. -/
theorem segTableInv_push_and {n : Nat} {T : Vtree n} {nodes : List (NNFNode n)}
    (hinv : SegTableInv T nodes) {l r : Nat} (hl : l < nodes.length) (hr : r < nodes.length)
    (hsplit : ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
      ((varsAt nodes l ⊆ vL.vars ∧ varsAt nodes r ⊆ vR.vars) ∨
       (varsAt nodes l ⊆ vR.vars ∧ varsAt nodes r ⊆ vL.vars))) :
    SegTableInv T (nodes ++ [.andNode [l, r]]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i nd hm c hc
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨rfl, rfl⟩
    · exact hinv.wf i nd hi c hc
    · simp only [NNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
  · intro i kids hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, hEq⟩
    · exact hinv.bin i kids hi
    · injection hEq with h1; exact ⟨l, r, h1.symm⟩
  · intro i kids hm p q hpq x
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨hi, hm'⟩ | ⟨_, hne⟩
    · have hpLt := Nat.lt_trans (hinv.wf i (.orNode kids) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (hinv.wf i (.orNode kids) hm' _ (List.getElem_mem q.isLt)) hi
      rw [evalAt_append_prefix nodes [.andNode [l, r]] x kids[p] hpLt,
        evalAt_append_prefix nodes [.andNode [l, r]] x kids[q] hqLt]
      exact hinv.det i kids hm' p q hpq x
    · cases hne
  · intro i w pos hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, hne⟩
    · exact hinv.respLit i w pos hi
    · cases hne
  · intro i l' r' hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨hi, hm'⟩ | ⟨_, hEq⟩
    · have hlLt := Nat.lt_trans (hinv.wf i (.andNode [l', r']) hm' l' (List.mem_cons_self ..)) hi
      have hrLt := Nat.lt_trans
        (hinv.wf i (.andNode [l', r']) hm' r' (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hi
      rw [varsAt_append_prefix nodes [.andNode [l, r]] l' hlLt,
        varsAt_append_prefix nodes [.andNode [l, r]] r' hrLt]
      exact hinv.respAnd i l' r' hm'
    · injection hEq with h1
      have hlEq : l = l' := (List.cons.inj h1).1
      have hrEq : r = r' := (List.cons.inj (List.cons.inj h1).2).1
      rw [← hlEq, ← hrEq, varsAt_append_prefix nodes [.andNode [l, r]] l hl,
        varsAt_append_prefix nodes [.andNode [l, r]] r hr]
      exact hsplit
  · intro i nd hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, rfl⟩
    · exact hinv.arityLe i nd hi
    · simp [NNFNode.arity]

/-- Appending a binary deterministic `.orNode [a, b]` preserves `SegTableInv T` (including `arity ≤ 2`). -/
theorem segTableInv_push_or2 {n : Nat} {T : Vtree n} {nodes : List (NNFNode n)}
    (hinv : SegTableInv T nodes) {a b : Nat} (ha : a < nodes.length) (hb : b < nodes.length)
    (hdet : ∀ x : Fin n → Bool, ¬(evalAt nodes x a = true ∧ evalAt nodes x b = true)) :
    SegTableInv T (nodes ++ [.orNode [a, b]]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i nd hm c hc
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨rfl, rfl⟩
    · exact hinv.wf i nd hi c hc
    · simp only [NNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
  · intro i kids hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, hne⟩
    · exact hinv.bin i kids hi
    · cases hne
  · intro i kids hm p q hpq x
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨hi, hm'⟩ | ⟨_, hEq⟩
    · have hpLt := Nat.lt_trans (hinv.wf i (.orNode kids) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (hinv.wf i (.orNode kids) hm' _ (List.getElem_mem q.isLt)) hi
      rw [evalAt_append_prefix nodes [.orNode [a, b]] x kids[p] hpLt,
        evalAt_append_prefix nodes [.orNode [a, b]] x kids[q] hqLt]
      exact hinv.det i kids hm' p q hpq x
    · injection hEq with h1; subst h1
      obtain ⟨h0, h1'⟩ := fin2_idx a b rfl hpq; rw [h0, h1']
      rw [evalAt_append_prefix nodes [.orNode [a, b]] x a ha,
        evalAt_append_prefix nodes [.orNode [a, b]] x b hb]
      exact hdet x
  · intro i w pos hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, hne⟩
    · exact hinv.respLit i w pos hi
    · cases hne
  · intro i l r hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨hi, hm'⟩ | ⟨_, hne⟩
    · have hlLt := Nat.lt_trans (hinv.wf i (.andNode [l, r]) hm' l (List.mem_cons_self ..)) hi
      have hrLt := Nat.lt_trans
        (hinv.wf i (.andNode [l, r]) hm' r (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hi
      rw [varsAt_append_prefix nodes [.orNode [a, b]] l hlLt,
        varsAt_append_prefix nodes [.orNode [a, b]] r hrLt]
      exact hinv.respAnd i l r hm'
    · cases hne
  · intro i nd hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, rfl⟩
    · exact hinv.arityLe i nd hi
    · simp [NNFNode.arity]

/-- Feasibility predicate for slice Hamming-weight DP state `(start, rem, c, w)`. -/
def isDPFeasible (start rem : Nat) (c : Option (Nat × Bool)) (w : Nat) : Bool :=
  decide (w ≤ rem) &&
  match c with
  | none => true
  | some (p, pos) =>
      if start ≤ p ∧ p < start + rem then
        if pos then decide (1 ≤ w) else decide (w + 1 ≤ rem)
      else true

/-- Constraint satisfaction predicate on slice `[start, start + rem)` for `c : Option (Nat × Bool)`. -/
def segConstraintOk {n : Nat} (x : Fin n → Bool) (start rem : Nat) : Option (Nat × Bool) → Prop
  | none => True
  | some (p, pos) => ∀ (hp : p < n), start ≤ p → p < start + rem → x ⟨p, hp⟩ = pos

/-- Boolean guard checking whether assigning bit `start = false` is consistent with `c`. -/
def segStepFalse (start : Nat) : Option (Nat × Bool) → Bool
  | some (p, true) => decide (start ≠ p)
  | _ => true

/-- Boolean guard checking whether assigning bit `start = true` is consistent with `c`. -/
def segStepTrue (start : Nat) : Option (Nat × Bool) → Bool
  | some (p, false) => decide (start ≠ p)
  | _ => true

/-- Emits up to 5 internal NNF nodes for weight `w` at level `(start, rem)`. -/
def addSegWeight {n : Nat} (acc : List (NNFNode n)) (start rem : Nat) (h : start + rem ≤ n)
    (hrem : 2 ≤ rem) (c : Option (Nat × Bool)) (childSlot : Nat → Nat) (w : Nat) :
    List (NNFNode n) × Nat :=
  let v : Fin n := ⟨start, by omega⟩
  let hasFalse : Bool :=
    segStepFalse start c && isDPFeasible (start + 1) (rem - 1) c w
  let hasTrue : Bool :=
    decide (1 ≤ w) && segStepTrue start c && isDPFeasible (start + 1) (rem - 1) c (w - 1)
  if hasFalse && hasTrue then
    let i0 := acc.length
    (acc ++ [.lit v false, .lit v true, .andNode [i0, childSlot w],
      .andNode [i0 + 1, childSlot (w - 1)], .orNode [i0 + 2, i0 + 3]], i0 + 4)
  else if hasFalse then
    let i0 := acc.length
    (acc ++ [.lit v false, .andNode [i0, childSlot w]], i0 + 1)
  else if hasTrue then
    let i0 := acc.length
    (acc ++ [.lit v true, .andNode [i0, childSlot (w - 1)]], i0 + 1)
  else
    (acc, 0)

/-- Emits NNF nodes for all weights `0 .. k` at level `(start, rem)`. -/
def addSegLoop {n : Nat} (acc : List (NNFNode n)) (start rem : Nat) (h : start + rem ≤ n)
    (hrem : 2 ≤ rem) (c : Option (Nat × Bool)) (childSlot : Nat → Nat) :
    Nat → List (NNFNode n) × (Nat → Nat)
  | 0 =>
      let (acc1, idx0) := addSegWeight acc start rem h hrem c childSlot 0
      (acc1, fun _ => idx0)
  | w + 1 =>
      let (acc1, map1) := addSegLoop acc start rem h hrem c childSlot w
      let (acc2, idx) := addSegWeight acc1 start rem h hrem c childSlot (w + 1)
      (acc2, fun u => if u = w + 1 then idx else map1 u)

/-- Bottom-up suffix DP building all feasible weight nodes on `[start, start + rem)`. -/
def buildSegDP {n : Nat} (acc : List (NNFNode n)) (start : Nat) :
    (rem : Nat) → start + rem ≤ n → 1 ≤ rem → Option (Nat × Bool) →
      List (NNFNode n) × (Nat → Nat)
  | 0, _, hrem, _ => False.elim (Nat.not_lt_zero _ hrem)
  | 1, h, _, c =>
      let v : Fin n := ⟨start, by omega⟩
      let acc1 := if isDPFeasible start 1 c 0 then acc ++ [.lit v false] else acc
      let idx0 := acc.length
      let acc2 := if isDPFeasible start 1 c 1 then acc1 ++ [.lit v true] else acc1
      let idx1 := acc1.length
      (acc2, fun w => if w = 0 then idx0 else idx1)
  | m + 2, h, _, c =>
      let (acc1, childMap) := buildSegDP acc (start + 1) (m + 1) (by omega) (by omega) c
      addSegLoop acc1 start (m + 2) h (by omega) c childMap (m + 2)

/-- Feasibility splitting lemma for one step of the segment weight DP. -/
private theorem dpStep_feasible_split (start m : Nat) (c : Option (Nat × Bool)) (w : Nat)
    (hf : isDPFeasible start (m + 2) c w = true) :
    (segStepFalse start c && isDPFeasible (start + 1) (m + 1) c w) = true ∨
    (decide (1 ≤ w) && segStepTrue start c && isDPFeasible (start + 1) (m + 1) c (w - 1)) = true := by
  cases c with
  | none =>
    simp only [isDPFeasible, segStepFalse, segStepTrue, Bool.and_eq_true, decide_eq_true_eq,
      Bool.true_and, and_true] at hf ⊢
    by_cases hwm : w ≤ m + 1
    · left; exact hwm
    · right; exact ⟨by omega, by omega⟩
  | some pp =>
    rcases pp with ⟨p, pos⟩
    cases pos
    · simp only [isDPFeasible, segStepFalse, segStepTrue, Bool.and_eq_true, decide_eq_true_eq,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hf ⊢
      rcases hf with ⟨hwLe, hc⟩
      split_ifs at hc with hin
      · simp only [decide_eq_true_eq] at hc
        by_cases hps : start = p
        · left; subst hps
          refine ⟨by omega, ?_⟩
          simp only [show ¬(start + 1 ≤ start ∧ start < start + 1 + (m + 1)) by omega, ↓reduceIte]
        · have hin' : start + 1 ≤ p ∧ p < start + 1 + (m + 1) := by omega
          by_cases hwm : w ≤ m
          · left; refine ⟨by omega, ?_⟩
            simp only [hin'.1, hin'.2, and_self, ↓reduceIte, decide_eq_true_eq]; omega
          · right; refine ⟨⟨by omega, hps⟩, by omega, ?_⟩
            simp only [hin'.1, hin'.2, and_self, ↓reduceIte, decide_eq_true_eq]; omega
      · have hout' : ¬(start + 1 ≤ p ∧ p < start + 1 + (m + 1)) := fun h => hin ⟨by omega, by omega⟩
        by_cases hwm : w ≤ m + 1
        · left; refine ⟨hwm, ?_⟩
          simp only [hout', ↓reduceIte]
        · right; refine ⟨⟨by omega, fun h => hin ⟨by omega, by omega⟩⟩, by omega, ?_⟩
          simp only [hout', ↓reduceIte]
    · simp only [isDPFeasible, segStepFalse, segStepTrue, Bool.and_eq_true, decide_eq_true_eq,
        ↓reduceIte] at hf ⊢
      rcases hf with ⟨hwLe, hc⟩
      split_ifs at hc with hin
      · simp only [decide_eq_true_eq] at hc
        by_cases hps : start = p
        · right; subst hps
          refine ⟨⟨hc, trivial⟩, by omega, ?_⟩
          simp only [show ¬(start + 1 ≤ start ∧ start < start + 1 + (m + 1)) by omega, ↓reduceIte]
        · have hin' : start + 1 ≤ p ∧ p < start + 1 + (m + 1) := by omega
          by_cases hwm : w ≤ m + 1
          · left; refine ⟨hps, hwm, ?_⟩
            simp only [hin'.1, hin'.2, and_self, ↓reduceIte, decide_eq_true_eq]; exact hc
          · right; refine ⟨⟨by omega, trivial⟩, by omega, ?_⟩
            simp only [hin'.1, hin'.2, and_self, ↓reduceIte, decide_eq_true_eq]; omega
      · have hout' : ¬(start + 1 ≤ p ∧ p < start + 1 + (m + 1)) := fun h => hin ⟨by omega, by omega⟩
        by_cases hwm : w ≤ m + 1
        · left; refine ⟨fun h => hin ⟨by omega, by omega⟩, hwm, ?_⟩
          simp only [hout', ↓reduceIte]
        · right; refine ⟨⟨by omega, trivial⟩, by omega, ?_⟩
          simp only [hout', ↓reduceIte]

/-- Index lookup in `acc ++ ext` at offset `k`. -/
private theorem getElem?_append_offset {α : Type} (acc ext : List α) {k : Nat} (hk : k < ext.length) :
    (acc ++ ext)[acc.length + k]? = some (ext[k]'hk) := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp [List.getElem?_eq_getElem hk]

/-- Specification of `addSegWeight`: preserves `SegTableInv T`, adds `≤ 5` nodes, and realizes
exact `(sliceWeight = w ∧ segConstraintOk)` whenever `isDPFeasible start rem c w = true`. -/
theorem addSegWeight_spec {n : Nat} {T : Vtree n} {acc : List (NNFNode n)}
    (hinv : SegTableInv T acc) {start rem : Nat} (h : start + rem ≤ n) (hrem : 2 ≤ rem)
    (c : Option (Nat × Bool)) {childMap : Nat → Nat}
    (hsubTree : (rangeRightVtree n start rem h (by omega)).Subtree T)
    (hchild : ∀ w', isDPFeasible (start + 1) (rem - 1) c w' = true →
      childMap w' < acc.length ∧
      varsAt acc (childMap w') ⊆ (rangeRightVtree n (start + 1) (rem - 1) (by omega) (by omega)).vars ∧
      ∀ x : Fin n → Bool, evalAt acc x (childMap w') = true ↔
        (sliceWeight x (start + 1) (rem - 1) = w' ∧ segConstraintOk x (start + 1) (rem - 1) c))
    (w : Nat) :
    let res := addSegWeight acc start rem h hrem c childMap w
    acc.length ≤ res.1.length ∧ res.1.length ≤ acc.length + 5 ∧
    (∀ j < acc.length, res.1[j]? = acc[j]?) ∧
    SegTableInv T res.1 ∧
    (isDPFeasible start rem c w = true →
      res.2 < res.1.length ∧
      varsAt res.1 res.2 ⊆ (rangeRightVtree n start rem h (by omega)).vars ∧
      ∀ x : Fin n → Bool, evalAt res.1 x res.2 = true ↔
        (sliceWeight x start rem = w ∧ segConstraintOk x start rem c)) := by
  have hm2 : ∃ m, rem = m + 2 := ⟨rem - 2, by omega⟩
  rcases hm2 with ⟨m, rfl⟩
  have htreeEq : rangeRightVtree n start (m + 2) h (by omega) =
      .node (.leaf ⟨start, by omega⟩) (rangeRightVtree n (start + 1) (m + 1) (by omega) (by omega)) :=
    rfl
  have hvSubT : (Vtree.node (.leaf ⟨start, by omega⟩)
      (rangeRightVtree n (start + 1) (m + 1) (by omega) (by omega))).Subtree T :=
    htreeEq ▸ hsubTree
  have hvInT : (⟨start, by omega⟩ : Fin n) ∈ T.vars := by
    apply hsubTree.vars_subset
    rw [mem_rangeRightVtree_vars]; exact ⟨Nat.le_refl _, by dsimp; omega⟩
  set v : Fin n := ⟨start, by omega⟩
  let hasFalse : Bool :=
    segStepFalse start c && isDPFeasible (start + 1) (m + 1) c w
  let hasTrue : Bool :=
    decide (1 ≤ w) && segStepTrue start c && isDPFeasible (start + 1) (m + 1) c (w - 1)
  have hFeasSplit : isDPFeasible start (m + 2) c w = true →
      hasFalse = true ∨ hasTrue = true := dpStep_feasible_split start m c w
  have hFalseEquiv : hasFalse = true → ∀ x : Fin n → Bool,
      (x v = false ∧ sliceWeight x (start + 1) (m + 1) = w ∧ segConstraintOk x (start + 1) (m + 1) c) ↔
      (x v = false ∧ sliceWeight x start (m + 2) = w ∧ segConstraintOk x start (m + 2) c) := by
    intro hf x
    simp only [hasFalse, Bool.and_eq_true] at hf
    have hsw := sliceWeight_succ h x
    constructor
    · rintro ⟨hxv, hwt, hcOk⟩
      refine ⟨hxv, by rw [hsw, hxv]; simp [hwt], ?_⟩
      cases c with
      | none => trivial
      | some pp =>
        rcases pp with ⟨p, pos⟩
        intro hp hp1 hp2
        by_cases hps : p = start
        · subst hps; have hxEq : (⟨p, hp⟩ : Fin n) = v := rfl
          rw [hxEq, hxv]; cases pos
          · rfl
          · exfalso; simp [segStepFalse] at hf
        · exact hcOk hp (by omega) (by omega)
    · rintro ⟨hxv, hwt, hcOk⟩
      refine ⟨hxv, by rw [hsw, hxv] at hwt; simp at hwt; exact hwt, ?_⟩
      cases c with
      | none => trivial
      | some pp =>
        rcases pp with ⟨p, pos⟩
        intro hp hp1 hp2; exact hcOk hp (by omega) (by omega)
  have hTrueEquiv : hasTrue = true → ∀ x : Fin n → Bool,
      (x v = true ∧ sliceWeight x (start + 1) (m + 1) = w - 1 ∧ segConstraintOk x (start + 1) (m + 1) c) ↔
      (x v = true ∧ sliceWeight x start (m + 2) = w ∧ segConstraintOk x start (m + 2) c) := by
    intro ht x
    simp only [hasTrue, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hsw := sliceWeight_succ h x
    constructor
    · rintro ⟨hxv, hwt, hcOk⟩
      refine ⟨hxv, by rw [hsw, hxv]; simp; omega, ?_⟩
      cases c with
      | none => trivial
      | some pp =>
        rcases pp with ⟨p, pos⟩
        intro hp hp1 hp2
        by_cases hps : p = start
        · subst hps; have hxEq : (⟨p, hp⟩ : Fin n) = v := rfl
          rw [hxEq, hxv]; cases pos
          · exfalso; simp [segStepTrue] at ht
          · rfl
        · exact hcOk hp (by omega) (by omega)
    · rintro ⟨hxv, hwt, hcOk⟩
      refine ⟨hxv, by rw [hsw, hxv] at hwt; simp at hwt; omega, ?_⟩
      cases c with
      | none => trivial
      | some pp =>
        rcases pp with ⟨p, pos⟩
        intro hp hp1 hp2; exact hcOk hp (by omega) (by omega)
  have hFalseEmpty : hasFalse = false → isDPFeasible start (m + 2) c w = true →
      ∀ x : Fin n → Bool, x v = false → ¬(sliceWeight x start (m + 2) = w ∧ segConstraintOk x start (m + 2) c) := by
    intro hnf hfeas x hxv ⟨hwt, hcOk⟩
    have hsw := sliceWeight_succ h x; rw [hxv] at hsw; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsw
    have hwt1 : sliceWeight x (start + 1) (m + 1) = w := by omega
    have hle1 : w ≤ m + 1 := by rw [← hwt1]; exact sliceWeight_le (by omega) x
    simp only [hasFalse, Bool.and_eq_false_eq_eq_false_or_eq_false] at hnf
    rcases hnf with hm | hinf
    · cases c with
      | none => simp [segStepFalse] at hm
      | some pp =>
        rcases pp with ⟨p, pos⟩
        by_cases hps : start = p
        · subst hps; have := hcOk (by omega) (Nat.le_refl _) (by omega)
          have hxEq : (⟨start, by omega⟩ : Fin n) = v := rfl
          rw [hxEq, hxv] at this
          (cases pos <;> simp [segStepFalse] at hm); exact Bool.false_ne_true this
        · cases pos <;> simp [hps, segStepFalse] at hm
    · cases c with
      | none => simp [isDPFeasible, hle1] at hinf
      | some pp =>
        rcases pp with ⟨p, pos⟩
        simp only [isDPFeasible, hle1, decide_true, Bool.true_and] at hinf
        split_ifs at hinf with hin hpos
        · subst hpos; simp only [decide_eq_false_iff_not, Nat.not_le] at hinf
          have hpv := hcOk (by omega) (by omega) (by omega)
          have hwtPos : 0 < sliceWeight x (start + 1) (m + 1) := by
            have : ⟨p, by omega⟩ ∈ Finset.univ.filter fun i : Fin n =>
                start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1) ∧ x i = true := by
              rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hin.1, hin.2, hpv⟩
            exact Finset.card_pos.2 ⟨_, this⟩
          omega
        · have hpf : pos = false := Bool.eq_false_iff.2 hpos
          subst hpf; simp only [decide_eq_false_iff_not, Nat.not_le] at hinf
          have hpv := hcOk (by omega) (by omega) (by omega)
          have hle2 : sliceWeight x (start + 1) (m + 1) ≤ m := by
            have hsub : (Finset.univ.filter fun i : Fin n =>
                start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1) ∧ x i = true) ⊆
                Finset.univ.erase ⟨p, by omega⟩ ∩
                  Finset.univ.filter fun i : Fin n => start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1) := by
              intro i hi; rw [Finset.mem_filter] at hi
              rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]
              refine ⟨⟨fun he => by rw [he, hpv] at hi; exact Bool.false_ne_true hi.2.2.2, Finset.mem_univ _⟩,
                Finset.mem_univ _, hi.2.1, hi.2.2.1⟩
            let g : Fin (m + 1) → Fin n := fun j => ⟨start + 1 + j.val, by omega⟩
            have hleTot : (Finset.univ.filter fun i : Fin n => start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1)).card ≤
                m + 1 := by
              have him : (Finset.univ.filter fun i : Fin n => start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1)) ⊆
                  Finset.univ.image g := by
                intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_image]
                exact ⟨⟨i.val - (start + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [g]; omega)⟩
              calc _ ≤ (Finset.univ.image g).card := Finset.card_le_card him
                _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
                _ = m + 1 := Fintype.card_fin _
            have hpMem : (⟨p, by omega⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n =>
                start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1) := by
              rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hin.1, hin.2⟩
            have hEraseCard : (Finset.univ.erase ⟨p, by omega⟩ ∩
                Finset.univ.filter fun i : Fin n => start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1)).card ≤ m := by
              have hEqE : (Finset.univ.erase ⟨p, by omega⟩ ∩
                  Finset.univ.filter fun i : Fin n => start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1)) =
                  (Finset.univ.filter fun i : Fin n =>
                    start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1)).erase ⟨p, by omega⟩ := by
                rw [Finset.ext_iff]; intro i; simp [Finset.mem_erase, and_comm]
              rw [hEqE, Finset.card_erase_of_mem hpMem]; omega
            exact Nat.le_trans (Finset.card_le_card hsub) hEraseCard
          omega
  have hTrueEmpty : hasTrue = false → isDPFeasible start (m + 2) c w = true →
      ∀ x : Fin n → Bool, x v = true → ¬(sliceWeight x start (m + 2) = w ∧ segConstraintOk x start (m + 2) c) := by
    intro hnt hfeas x hxv ⟨hwt, hcOk⟩
    have hsw := sliceWeight_succ h x; rw [hxv] at hsw; simp only [↓reduceIte] at hsw
    have hge1 : 1 ≤ w := by omega
    have hwt1 : sliceWeight x (start + 1) (m + 1) = w - 1 := by omega
    have hle1 : w - 1 ≤ m + 1 := by rw [← hwt1]; exact sliceWeight_le (by omega) x
    simp only [hasTrue, Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not] at hnt
    rcases hnt with ((hnot1 | hm) | hinf)
    · exact hnot1 hge1
    · cases c with
      | none => simp [segStepTrue] at hm
      | some pp =>
        rcases pp with ⟨p, pos⟩
        by_cases hps : start = p
        · subst hps; have := hcOk (by omega) (Nat.le_refl _) (by omega)
          have hxEq : (⟨start, by omega⟩ : Fin n) = v := rfl
          rw [hxEq, hxv] at this
          (cases pos <;> simp [segStepTrue] at hm); exact Bool.false_ne_true this.symm
        · cases pos <;> simp [hps, segStepTrue] at hm
    · cases c with
      | none => simp [isDPFeasible, hle1] at hinf
      | some pp =>
        rcases pp with ⟨p, pos⟩
        simp only [isDPFeasible, hle1, decide_true, Bool.true_and] at hinf
        split_ifs at hinf with hin hpos
        · subst hpos; simp only [decide_eq_false_iff_not, Nat.not_le] at hinf
          have hpv := hcOk (by omega) (by omega) (by omega)
          have hwtPos : 0 < sliceWeight x (start + 1) (m + 1) := by
            have : ⟨p, by omega⟩ ∈ Finset.univ.filter fun i : Fin n =>
                start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1) ∧ x i = true := by
              rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hin.1, hin.2, hpv⟩
            exact Finset.card_pos.2 ⟨_, this⟩
          omega
        · have hpf : pos = false := Bool.eq_false_iff.2 hpos
          subst hpf; simp only [decide_eq_false_iff_not, Nat.not_le] at hinf
          have hpv := hcOk (by omega) (by omega) (by omega)
          have hle2 : sliceWeight x (start + 1) (m + 1) ≤ m := by
            have hsub : (Finset.univ.filter fun i : Fin n =>
                start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1) ∧ x i = true) ⊆
                (Finset.univ.filter fun i : Fin n =>
                  start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1)).erase ⟨p, by omega⟩ := by
              intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_erase, Finset.mem_filter]
              exact ⟨fun he => by rw [he, hpv] at hi; exact Bool.false_ne_true hi.2.2.2,
                Finset.mem_univ _, hi.2.1, hi.2.2.1⟩
            let g : Fin (m + 1) → Fin n := fun j => ⟨start + 1 + j.val, by omega⟩
            have hleTot : (Finset.univ.filter fun i : Fin n =>
                start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1)).card ≤ m + 1 := by
              have him : (Finset.univ.filter fun i : Fin n => start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1)) ⊆
                  Finset.univ.image g := by
                intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_image]
                exact ⟨⟨i.val - (start + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [g]; omega)⟩
              calc _ ≤ (Finset.univ.image g).card := Finset.card_le_card him
                _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
                _ = m + 1 := Fintype.card_fin _
            have hpMem : (⟨p, by omega⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n =>
                start + 1 ≤ i.val ∧ i.val < start + 1 + (m + 1) := by
              rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hin.1, hin.2⟩
            have hcardE := Finset.card_erase_of_mem hpMem
            have hsubCard := Finset.card_le_card hsub
            change sliceWeight x (start + 1) (m + 1) ≤ _ at hsubCard
            omega
          omega
  dsimp only [addSegWeight]
  simp only [show (segStepFalse start c && isDPFeasible (start + 1) (m + 2 - 1) c w) = hasFalse from rfl,
    show (decide (1 ≤ w) && segStepTrue start c &&
      isDPFeasible (start + 1) (m + 2 - 1) c (w - 1)) = hasTrue from rfl]
  by_cases hF : hasFalse = true
  · by_cases hT : hasTrue = true
    · simp only [hF, hT, Bool.and_self, ↓reduceIte]
      have hFc := hchild w (by simp only [hasFalse, Bool.and_eq_true] at hF; exact hF.2)
      have hTc := hchild (w - 1) (by simp only [hasTrue, Bool.and_eq_true] at hT; exact hT.2)
      set a0 := acc.length
      let acc1 := acc ++ [.lit v false]
      let acc2 := acc1 ++ [.lit v true]
      let acc3 := acc2 ++ [.andNode [a0, childMap w]]
      let acc4 := acc3 ++ [.andNode [a0 + 1, childMap (w - 1)]]
      let acc5 := acc4 ++ [.orNode [a0 + 2, a0 + 3]]
      have hEq2 : acc2 = acc ++ [.lit v false, .lit v true] := by simp [acc2, acc1]
      have hEq3 : acc3 = acc ++ [.lit v false, .lit v true, .andNode [a0, childMap w]] := by
        simp [acc3, acc2, acc1]
      have hEq4 : acc4 = acc ++ [.lit v false, .lit v true, .andNode [a0, childMap w],
          .andNode [a0 + 1, childMap (w - 1)]] := by simp [acc4, acc3, acc2, acc1]
      have hApp : acc ++ [.lit v false, .lit v true, .andNode [a0, childMap w],
          .andNode [a0 + 1, childMap (w - 1)], .orNode [a0 + 2, a0 + 3]] = acc5 := by
        simp [acc5, acc4, acc3, acc2, acc1]
      rw [hApp]
      have hinv1 := segTableInv_push_lit hinv false hvInT
      have hinv2 := segTableInv_push_lit hinv1 true hvInT
      have hL1 : varsAt acc2 a0 ⊆ (Vtree.leaf v).vars := by
        have hget : acc2[a0]? = some (.lit v false) := by
          rw [hEq2]; exact getElem?_append_offset acc _ (k := 0) (by simp)
        rw [varsAt_lit _ hget]; simp [Vtree.vars]
      have hR1 : varsAt acc2 (childMap w) ⊆
          (rangeRightVtree n (start + 1) (m + 1) (by omega) (by omega)).vars := by
        rw [hEq2, varsAt_append_prefix acc _ (childMap w) hFc.1]; exact hFc.2.1
      have hinv3 := segTableInv_push_and hinv2 (by simp [a0])
        (by simp; omega) ⟨.leaf v, _, hvSubT, Or.inl ⟨hL1, hR1⟩⟩
      have hL2 : varsAt acc3 (a0 + 1) ⊆ (Vtree.leaf v).vars := by
        have hget : acc3[a0 + 1]? = some (.lit v true) := by
          rw [hEq3]; exact getElem?_append_offset acc _ (k := 1) (by simp)
        rw [varsAt_lit _ hget]; simp [Vtree.vars]
      have hR2 : varsAt acc3 (childMap (w - 1)) ⊆
          (rangeRightVtree n (start + 1) (m + 1) (by omega) (by omega)).vars := by
        rw [hEq3, varsAt_append_prefix acc _ (childMap (w - 1)) hTc.1]; exact hTc.2.1
      have hinv4 := segTableInv_push_and hinv3 (by simp [a0])
        (by simp; omega) ⟨.leaf v, _, hvSubT, Or.inl ⟨hL2, hR2⟩⟩
      have hg40 : acc4[a0]? = some (.lit v false) := by
        rw [hEq4]; exact getElem?_append_offset acc _ (k := 0) (by simp)
      have hg41 : acc4[a0 + 1]? = some (.lit v true) := by
        rw [hEq4]; exact getElem?_append_offset acc _ (k := 1) (by simp)
      have hg42 : acc4[a0 + 2]? = some (.andNode [a0, childMap w]) := by
        rw [hEq4]; exact getElem?_append_offset acc _ (k := 2) (by simp)
      have hg43 : acc4[a0 + 3]? = some (.andNode [a0 + 1, childMap (w - 1)]) := by
        rw [hEq4]; exact getElem?_append_offset acc _ (k := 3) (by simp)
      have hdet : ∀ x : Fin n → Bool, ¬(evalAt acc4 x (a0 + 2) = true ∧ evalAt acc4 x (a0 + 3) = true) := by
        intro x ⟨h2, h3⟩
        have hc2 := hinv4.wf (a0 + 2) _ hg42
        have hc3 := hinv4.wf (a0 + 3) _ hg43
        rw [evalAt_andNode hg42 hc2, List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, evalAt_lit _ _ hg40] at h2
        rw [evalAt_andNode hg43 hc3, List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, evalAt_lit _ _ hg41] at h3
        simp only [Bool.false_eq_true, ↓reduceIte] at h2; simp only [↓reduceIte] at h3
        rw [h3.1] at h2; exact absurd h2.1 (by simp)
      have hinv5 := segTableInv_push_or2 hinv4 (by simp [a0]) (by simp [a0]) hdet
      have hLen5 : acc5.length = a0 + 5 := by rw [← hApp]; simp [a0]
      have hg50 : acc5[a0]? = some (.lit v false) := by
        rw [← hApp]; exact getElem?_append_offset acc _ (k := 0) (by simp)
      have hg51 : acc5[a0 + 1]? = some (.lit v true) := by
        rw [← hApp]; exact getElem?_append_offset acc _ (k := 1) (by simp)
      have hg52 : acc5[a0 + 2]? = some (.andNode [a0, childMap w]) := by
        rw [← hApp]; exact getElem?_append_offset acc _ (k := 2) (by simp)
      have hg53 : acc5[a0 + 3]? = some (.andNode [a0 + 1, childMap (w - 1)]) := by
        rw [← hApp]; exact getElem?_append_offset acc _ (k := 3) (by simp)
      have hg54 : acc5[a0 + 4]? = some (.orNode [a0 + 2, a0 + 3]) := by
        rw [← hApp]; exact getElem?_append_offset acc _ (k := 4) (by simp)
      refine ⟨by omega, by omega,
        fun j hj => by rw [← hApp, List.getElem?_append_left hj], hinv5, fun _ => ?_⟩
      refine ⟨by omega, ?_, ?_⟩
      · have hc4 := hinv5.wf (a0 + 4) _ hg54
        have hc2 := hinv5.wf (a0 + 2) _ hg52
        have hc3 := hinv5.wf (a0 + 3) _ hg53
        rw [varsAt_orNode hg54 hc4]; simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
        rw [varsAt_andNode hg52 hc2, varsAt_andNode hg53 hc3]
        simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty,
          varsAt_lit _ hg50, varsAt_lit _ hg51]
        rw [← hApp, varsAt_append_prefix acc _ (childMap w) hFc.1,
          varsAt_append_prefix acc _ (childMap (w - 1)) hTc.1, htreeEq, Vtree.vars]
        exact Finset.union_subset
          (Finset.union_subset (by simp [Vtree.vars]) (hFc.2.1.trans Finset.subset_union_right))
          (Finset.union_subset (by simp [Vtree.vars]) (hTc.2.1.trans Finset.subset_union_right))
      · intro x
        have hc4 := hinv5.wf (a0 + 4) _ hg54
        have hc2 := hinv5.wf (a0 + 2) _ hg52
        have hc3 := hinv5.wf (a0 + 3) _ hg53
        rw [evalAt_orNode hg54 hc4, List.any_cons, List.any_cons, List.any_nil, Bool.or_false,
          evalAt_andNode hg52 hc2, evalAt_andNode hg53 hc3,
          List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
          List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
          evalAt_lit _ _ hg50, evalAt_lit _ _ hg51]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
        rw [← hApp, evalAt_append_prefix acc _ x (childMap w) hFc.1,
          evalAt_append_prefix acc _ x (childMap (w - 1)) hTc.1, hFc.2.2 x, hTc.2.2 x]
        simp only [show m + 2 - 1 = m + 1 from rfl]
        by_cases hxv : x v = true
        · have hxf : ¬(x v = false) := by simp [hxv]
          simp only [hxv, show (!true) = false from rfl, Bool.false_eq_true, false_and, false_or, true_and]
          exact ⟨fun h => ((hTrueEquiv hT x).1 ⟨hxv, h⟩).2,
            fun h => by simpa only [show m + 2 - 1 = m + 1 from rfl] using ((hTrueEquiv hT x).2 ⟨hxv, h⟩).2⟩
        · have hxf : x v = false := Bool.eq_false_iff.2 hxv
          simp only [hxv, show (!false) = true from rfl, Bool.false_eq_true, true_and, false_and, or_false]
          exact ⟨fun h => ((hFalseEquiv hF x).1 ⟨hxf, h⟩).2,
            fun h => by simpa only [show m + 2 - 1 = m + 1 from rfl] using ((hFalseEquiv hF x).2 ⟨hxf, h⟩).2⟩
    · have hTf : hasTrue = false := Bool.eq_false_iff.2 hT
      simp only [hF, hTf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hFc := hchild w (by simp only [hasFalse, Bool.and_eq_true] at hF; exact hF.2)
      set a0 := acc.length
      let acc1 := acc ++ [.lit v false]
      let acc2 := acc1 ++ [.andNode [a0, childMap w]]
      have hApp : acc ++ [.lit v false, .andNode [a0, childMap w]] = acc2 := by simp [acc1, acc2]
      rw [hApp]
      have hinv1 := segTableInv_push_lit hinv false hvInT
      have hL1 : varsAt acc1 a0 ⊆ (Vtree.leaf v).vars := by
        have hget : acc1[a0]? = some (.lit v false) := getElem?_append_offset acc _ (k := 0) (by simp)
        rw [varsAt_lit _ hget]; simp [Vtree.vars]
      have hR1 : varsAt acc1 (childMap w) ⊆
          (rangeRightVtree n (start + 1) (m + 1) (by omega) (by omega)).vars := by
        rw [varsAt_append_prefix acc _ (childMap w) hFc.1]; exact hFc.2.1
      have hinv2 := segTableInv_push_and hinv1 (by simp [a0]) (by simp; omega)
        ⟨.leaf v, _, hvSubT, Or.inl ⟨hL1, hR1⟩⟩
      have hg20 : acc2[a0]? = some (.lit v false) := by
        rw [← hApp]; exact getElem?_append_offset acc _ (k := 0) (by simp)
      have hg21 : acc2[a0 + 1]? = some (.andNode [a0, childMap w]) := by
        rw [← hApp]; exact getElem?_append_offset acc _ (k := 1) (by simp)
      refine ⟨by simp [acc2, acc1, a0], by simp [acc2, acc1, a0],
        fun j hj => by rw [← hApp, List.getElem?_append_left hj], hinv2, fun hf => ?_⟩
      refine ⟨by simp [acc2, acc1, a0], ?_, ?_⟩
      · rw [varsAt_andNode hg21 (hinv2.wf (a0 + 1) _ hg21)]
        simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty, varsAt_lit _ hg20]
        rw [← hApp, varsAt_append_prefix acc _ (childMap w) hFc.1, htreeEq, Vtree.vars]
        exact Finset.union_subset (by simp [Vtree.vars]) (hFc.2.1.trans Finset.subset_union_right)
      · intro x
        rw [evalAt_andNode hg21 (hinv2.wf (a0 + 1) _ hg21), List.all_cons, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, evalAt_lit _ _ hg20]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hApp, evalAt_append_prefix acc _ x (childMap w) hFc.1, hFc.2.2 x]
        simp only [show m + 2 - 1 = m + 1 from rfl]
        by_cases hxv : x v = true
        · simp only [hxv, Bool.not_true, Bool.false_eq_true, false_and, false_iff]
          exact hTrueEmpty (Bool.eq_false_iff.2 hT) hf x hxv
        · have hxf : x v = false := Bool.eq_false_iff.2 hxv
          simp only [hxf, Bool.not_false, true_and]
          exact ⟨fun h => ((hFalseEquiv hF x).1 ⟨hxf, h⟩).2,
            fun h => by simpa only [show m + 2 - 1 = m + 1 from rfl] using ((hFalseEquiv hF x).2 ⟨hxf, h⟩).2⟩
  · have hFf : hasFalse = false := Bool.eq_false_iff.2 hF
    by_cases hT : hasTrue = true
    · simp only [hFf, hT, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hTc := hchild (w - 1) (by simp only [hasTrue, Bool.and_eq_true] at hT; exact hT.2)
      set a0 := acc.length
      let acc1 := acc ++ [.lit v true]
      let acc2 := acc1 ++ [.andNode [a0, childMap (w - 1)]]
      have hApp : acc ++ [.lit v true, .andNode [a0, childMap (w - 1)]] = acc2 := by simp [acc1, acc2]
      rw [hApp]
      have hinv1 := segTableInv_push_lit hinv true hvInT
      have hL1 : varsAt acc1 a0 ⊆ (Vtree.leaf v).vars := by
        have hget : acc1[a0]? = some (.lit v true) := getElem?_append_offset acc _ (k := 0) (by simp)
        rw [varsAt_lit _ hget]; simp [Vtree.vars]
      have hR1 : varsAt acc1 (childMap (w - 1)) ⊆
          (rangeRightVtree n (start + 1) (m + 1) (by omega) (by omega)).vars := by
        rw [varsAt_append_prefix acc _ (childMap (w - 1)) hTc.1]; exact hTc.2.1
      have hinv2 := segTableInv_push_and hinv1 (by simp [a0]) (by simp; omega)
        ⟨.leaf v, _, hvSubT, Or.inl ⟨hL1, hR1⟩⟩
      have hg20 : acc2[a0]? = some (.lit v true) := by
        rw [← hApp]; exact getElem?_append_offset acc _ (k := 0) (by simp)
      have hg21 : acc2[a0 + 1]? = some (.andNode [a0, childMap (w - 1)]) := by
        rw [← hApp]; exact getElem?_append_offset acc _ (k := 1) (by simp)
      refine ⟨by simp [acc2, acc1, a0], by simp [acc2, acc1, a0],
        fun j hj => by rw [← hApp, List.getElem?_append_left hj], hinv2, fun hf => ?_⟩
      refine ⟨by simp [acc2, acc1, a0], ?_, ?_⟩
      · rw [varsAt_andNode hg21 (hinv2.wf (a0 + 1) _ hg21)]
        simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty, varsAt_lit _ hg20]
        rw [← hApp, varsAt_append_prefix acc _ (childMap (w - 1)) hTc.1, htreeEq, Vtree.vars]
        exact Finset.union_subset (by simp [Vtree.vars]) (hTc.2.1.trans Finset.subset_union_right)
      · intro x
        rw [evalAt_andNode hg21 (hinv2.wf (a0 + 1) _ hg21), List.all_cons, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, evalAt_lit _ _ hg20]
        simp only [↓reduceIte]
        rw [← hApp, evalAt_append_prefix acc _ x (childMap (w - 1)) hTc.1, hTc.2.2 x]
        simp only [show m + 2 - 1 = m + 1 from rfl]
        by_cases hxv : x v = true
        · simp only [hxv, true_and]
          exact ⟨fun h => ((hTrueEquiv hT x).1 ⟨hxv, h⟩).2,
            fun h => by simpa only [show m + 2 - 1 = m + 1 from rfl] using ((hTrueEquiv hT x).2 ⟨hxv, h⟩).2⟩
        · have hxf : x v = false := Bool.eq_false_iff.2 hxv
          simp only [hxf, Bool.false_eq_true, false_and, false_iff]
          exact hFalseEmpty hFf hf x hxf
    · have hTf : hasTrue = false := Bool.eq_false_iff.2 hT
      simp only [hFf, hTf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.le_refl _, by omega, fun _ _ => by simp, hinv, fun hf => ?_⟩
      rcases hFeasSplit hf with h1 | h2
      · exact absurd h1 (by simp [hFf])
      · exact absurd h2 (by simp [hTf])

/-- Specification of `addSegLoop`: builds weight entries `0 .. k`, preserving `SegTableInv` and adding
at most `5 * (k + 1)` nodes. -/
theorem addSegLoop_spec {n : Nat} {T : Vtree n} {acc : List (NNFNode n)}
    (hinv : SegTableInv T acc) {start rem : Nat} (h : start + rem ≤ n) (hrem : 2 ≤ rem)
    (c : Option (Nat × Bool)) {childMap : Nat → Nat}
    (hsubTree : (rangeRightVtree n start rem h (by omega)).Subtree T)
    (hchild : ∀ w', isDPFeasible (start + 1) (rem - 1) c w' = true →
      childMap w' < acc.length ∧
      varsAt acc (childMap w') ⊆ (rangeRightVtree n (start + 1) (rem - 1) (by omega) (by omega)).vars ∧
      ∀ x : Fin n → Bool, evalAt acc x (childMap w') = true ↔
        (sliceWeight x (start + 1) (rem - 1) = w' ∧ segConstraintOk x (start + 1) (rem - 1) c)) :
    ∀ k : Nat,
      let res := addSegLoop acc start rem h hrem c childMap k
      acc.length ≤ res.1.length ∧ res.1.length ≤ acc.length + 5 * (k + 1) ∧
      (∀ j < acc.length, res.1[j]? = acc[j]?) ∧
      SegTableInv T res.1 ∧
      ∀ w ≤ k, isDPFeasible start rem c w = true →
        res.2 w < res.1.length ∧
        varsAt res.1 (res.2 w) ⊆ (rangeRightVtree n start rem h (by omega)).vars ∧
        ∀ x : Fin n → Bool, evalAt res.1 x (res.2 w) = true ↔
          (sliceWeight x start rem = w ∧ segConstraintOk x start rem c) := by
  intro k
  induction k with
  | zero =>
    dsimp only [addSegLoop]
    have hs := addSegWeight_spec hinv h hrem c hsubTree hchild 0
    refine ⟨hs.1, by omega, hs.2.2.1, hs.2.2.2.1, fun w hw hfeas => ?_⟩
    have : w = 0 := by omega
    subst this; exact hs.2.2.2.2 hfeas
  | succ k ih =>
    dsimp only [addSegLoop]
    set res1 := addSegLoop acc start rem h hrem c childMap k
    have hchild1 : ∀ w', isDPFeasible (start + 1) (rem - 1) c w' = true →
        childMap w' < res1.1.length ∧
        varsAt res1.1 (childMap w') ⊆ (rangeRightVtree n (start + 1) (rem - 1) (by omega) (by omega)).vars ∧
        ∀ x : Fin n → Bool, evalAt res1.1 x (childMap w') = true ↔
          (sliceWeight x (start + 1) (rem - 1) = w' ∧ segConstraintOk x (start + 1) (rem - 1) c) := by
      intro w' hw'
      rcases hchild w' hw' with ⟨hlt, hv, hev⟩
      have hext : ∃ ext, res1.1 = acc ++ ext :=
        ⟨res1.1.drop acc.length, List.ext_getElem? fun i => by
          by_cases hi : i < acc.length
          · rw [List.getElem?_append_left hi, ih.2.2.1 i hi, List.getElem?_eq_getElem hi]
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hi), List.getElem?_drop]; congr; omega⟩
      rcases hext with ⟨ext, hextEq⟩
      refine ⟨by omega, by rw [hextEq, varsAt_append_prefix _ _ _ hlt]; exact hv, fun x => ?_⟩
      rw [hextEq, evalAt_append_prefix _ _ _ _ hlt]; exact hev x
    have hs := addSegWeight_spec ih.2.2.2.1 h hrem c hsubTree hchild1 (k + 1)
    refine ⟨Nat.le_trans ih.1 hs.1, by omega,
      fun j hj => by rw [hs.2.2.1 j (by omega), ih.2.2.1 j hj],
      hs.2.2.2.1, fun w hw hfeas => ?_⟩
    by_cases hwk : w = k + 1
    · subst hwk; simp only [↓reduceIte]; exact hs.2.2.2.2 hfeas
    · have hwLt : w ≤ k := by omega
      simp only [hwk, ↓reduceIte]
      have h1 := ih.2.2.2.2 w hwLt hfeas
      have hext2 : ∃ ext, (addSegWeight res1.1 start rem h hrem c childMap (k + 1)).1 = res1.1 ++ ext :=
        ⟨(addSegWeight res1.1 start rem h hrem c childMap (k + 1)).1.drop res1.1.length, List.ext_getElem? fun i => by
          by_cases hi : i < res1.1.length
          · rw [List.getElem?_append_left hi, hs.2.2.1 i hi, List.getElem?_eq_getElem hi]
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hi), List.getElem?_drop]; congr; omega⟩
      rcases hext2 with ⟨ext, hextEq⟩
      refine ⟨by omega, by rw [hextEq, varsAt_append_prefix _ _ _ h1.1]; exact h1.2.1, fun x => ?_⟩
      rw [hextEq, evalAt_append_prefix _ _ _ _ h1.1]; exact h1.2.2 x

/-- Full specification of `buildSegDP`: appends `≤ 5 * rem * (rem + 1)` nodes, preserves
`SegTableInv T`, and computes exact constrained slice Hamming weights on all feasible inputs. -/
theorem buildSegDP_spec {n : Nat} {T : Vtree n} {acc : List (NNFNode n)}
    (hinv : SegTableInv T acc) {start rem : Nat} (h : start + rem ≤ n) (hrem : 1 ≤ rem)
    (c : Option (Nat × Bool)) (hsubTree : (rangeRightVtree n start rem h hrem).Subtree T) :
    let res := buildSegDP acc start rem h hrem c
    acc.length ≤ res.1.length ∧ res.1.length ≤ acc.length + 5 * rem * (rem + 1) ∧
    (∀ j < acc.length, res.1[j]? = acc[j]?) ∧
    SegTableInv T res.1 ∧
    ∀ w, isDPFeasible start rem c w = true →
      res.2 w < res.1.length ∧
      varsAt res.1 (res.2 w) ⊆ (rangeRightVtree n start rem h hrem).vars ∧
      ∀ x : Fin n → Bool, evalAt res.1 x (res.2 w) = true ↔
        (sliceWeight x start rem = w ∧ segConstraintOk x start rem c) := by
  induction rem generalizing start acc with
  | zero => exact absurd hrem (Nat.not_lt_zero _)
  | succ rem ih =>
    cases rem with
    | zero =>
      dsimp only [buildSegDP]
      set v : Fin n := ⟨start, by omega⟩
      have hvInT : v ∈ T.vars := by
        apply hsubTree.vars_subset
        rw [mem_rangeRightVtree_vars]; exact ⟨Nat.le_refl _, by simp [v]⟩
      have htree1 : (rangeRightVtree n start 1 h hrem).vars = {v} := by
        simp [rangeRightVtree, Vtree.vars, v]
      by_cases hf0 : isDPFeasible start 1 c 0 = true
      · by_cases hf1 : isDPFeasible start 1 c 1 = true
        · simp only [hf0, hf1, ↓reduceIte]
          have hinv1 := segTableInv_push_lit hinv false hvInT
          have hinv2 := segTableInv_push_lit hinv1 true hvInT
          refine ⟨by simp, by simp,
            fun j hj => by rw [List.append_assoc]; exact List.getElem?_append_left hj, hinv2, fun w hw => ?_⟩
          have hwLe : w ≤ 1 := by simp only [isDPFeasible, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hwLe with rfl | rfl
          · simp only [↓reduceIte]
            have hg0 : (acc ++ [NNFNode.lit v false] ++ [NNFNode.lit v true])[acc.length]? =
                some (NNFNode.lit v false) := by
              rw [List.append_assoc]; exact getElem?_append_offset acc _ (k := 0) (by simp)
            refine ⟨by simp, by rw [varsAt_lit _ hg0, htree1], fun x => ?_⟩
            rw [evalAt_lit _ _ hg0, sliceWeight_one h x]; simp only [Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro hxv
              have hxf : x v = false := Bool.eq_false_iff.2 (by simpa using hxv)
              refine ⟨by simp [v, hxf], ?_⟩
              cases c with
              | none => trivial
              | some pp =>
                rcases pp with ⟨p, pos⟩
                intro hp hp1 hp2
                have hps : p = start := by omega
                subst p
                simp only [isDPFeasible, show start ≤ start ∧ start < start + 1 by omega] at hf0
                cases pos
                · exact hxf
                · simp at hf0
            · intro ⟨hsw, _⟩
              by_cases hxv : x v = true
              · simp [v, hxv] at hsw
              · simp [hxv]
          · simp only [Nat.one_ne_zero, ↓reduceIte]
            have hg1 : (acc ++ [NNFNode.lit v false] ++ [NNFNode.lit v true])[(acc ++ [NNFNode.lit v false]).length]? =
                some (NNFNode.lit v true) := by
              rw [List.getElem?_append_right (Nat.le_refl _)]; simp
            refine ⟨by simp, by rw [varsAt_lit _ hg1, htree1], fun x => ?_⟩
            rw [evalAt_lit _ _ hg1, sliceWeight_one h x]; simp only [↓reduceIte]
            constructor
            · intro hxv
              refine ⟨by simp [v, hxv], ?_⟩
              cases c with
              | none => trivial
              | some pp =>
                rcases pp with ⟨p, pos⟩
                intro hp hp1 hp2
                have hps : p = start := by omega
                subst p
                simp only [isDPFeasible, show start ≤ start ∧ start < start + 1 by omega] at hf1
                cases pos
                · simp at hf1
                · exact hxv
            · intro ⟨hsw, _⟩
              by_cases hxv : x v = true
              · exact hxv
              · simp [v, show x v = false from Bool.eq_false_iff.2 hxv] at hsw
        · have hf1f : isDPFeasible start 1 c 1 = false := Bool.eq_false_iff.2 hf1
          simp only [hf0, hf1f, Bool.false_eq_true, ↓reduceIte]
          have hinv1 := segTableInv_push_lit hinv false hvInT
          refine ⟨by simp, by simp, fun j hj => List.getElem?_append_left hj, hinv1, fun w hw => ?_⟩
          have hwLe : w ≤ 1 := by simp only [isDPFeasible, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hwLe with rfl | rfl
          · simp only [↓reduceIte]
            have hg0 : (acc ++ [NNFNode.lit v false])[acc.length]? = some (NNFNode.lit v false) := by
              exact getElem?_append_offset acc _ (k := 0) (by simp)
            refine ⟨by simp, by rw [varsAt_lit _ hg0, htree1], fun x => ?_⟩
            rw [evalAt_lit _ _ hg0, sliceWeight_one h x]; simp only [Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro hxv
              have hxf : x v = false := Bool.eq_false_iff.2 (by simpa using hxv)
              refine ⟨by simp [v, hxf], ?_⟩
              cases c with
              | none => trivial
              | some pp =>
                rcases pp with ⟨p, pos⟩
                intro hp hp1 hp2
                have hps : p = start := by omega
                subst p
                simp only [isDPFeasible, show start ≤ start ∧ start < start + 1 by omega] at hf0
                cases pos
                · exact hxf
                · simp at hf0
            · intro ⟨hsw, _⟩
              by_cases hxv : x v = true
              · simp [v, hxv] at hsw
              · simp [hxv]
          · exact absurd hw hf1
      · have hf0f : isDPFeasible start 1 c 0 = false := Bool.eq_false_iff.2 hf0
        by_cases hf1 : isDPFeasible start 1 c 1 = true
        · simp only [hf0f, hf1, Bool.false_eq_true, ↓reduceIte]
          have hinv1 := segTableInv_push_lit hinv true hvInT
          refine ⟨by simp, by simp, fun j hj => List.getElem?_append_left hj, hinv1, fun w hw => ?_⟩
          have hwLe : w ≤ 1 := by simp only [isDPFeasible, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hwLe with rfl | rfl
          · exact absurd hw hf0
          · simp only [Nat.one_ne_zero, ↓reduceIte]
            have hg1 : (acc ++ [NNFNode.lit v true])[acc.length]? = some (NNFNode.lit v true) := by
              exact getElem?_append_offset acc _ (k := 0) (by simp)
            refine ⟨by simp, by rw [varsAt_lit _ hg1, htree1], fun x => ?_⟩
            rw [evalAt_lit _ _ hg1, sliceWeight_one h x]; simp only [↓reduceIte]
            constructor
            · intro hxv
              refine ⟨by simp [v, hxv], ?_⟩
              cases c with
              | none => trivial
              | some pp =>
                rcases pp with ⟨p, pos⟩
                intro hp hp1 hp2
                have hps : p = start := by omega
                subst p
                simp only [isDPFeasible, show start ≤ start ∧ start < start + 1 by omega] at hf1
                cases pos
                · simp at hf1
                · exact hxv
            · intro ⟨hsw, _⟩
              by_cases hxv : x v = true
              · exact hxv
              · simp [v, show x v = false from Bool.eq_false_iff.2 hxv] at hsw
        · have hf1f : isDPFeasible start 1 c 1 = false := Bool.eq_false_iff.2 hf1
          simp only [hf0f, hf1f, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Nat.le_refl _, by omega, fun _ _ => by simp, hinv, fun w hw => ?_⟩
          have hwLe : w ≤ 1 := by simp only [isDPFeasible, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hwLe with rfl | rfl
          · exact absurd hw hf0
          · exact absurd hw hf1
    | succ m =>
      dsimp only [buildSegDP]
      have htreeR : (rangeRightVtree n (start + 1) (m + 1) (by omega) (by omega)).Subtree T := by
        have hsuf := rangeRightVtree_suffix_subtree (start := start) (len := m + 2) (d := 1) h hrem (by omega)
        have heq1 : rangeRightVtree n (start + 1) (m + 1) (by omega) (by omega) =
            rangeRightVtree n (start + 1) (m + 2 - 1) (by omega) (by omega) := rfl
        rw [heq1]; exact hsuf.trans hsubTree
      have ih1 := ih hinv (by omega) (by omega) htreeR
      set res1 := buildSegDP acc (start + 1) (m + 1) (by omega) (by omega) c
      have hchild : ∀ w', isDPFeasible (start + 1) (m + 2 - 1) c w' = true →
          res1.2 w' < res1.1.length ∧
          varsAt res1.1 (res1.2 w') ⊆
            (rangeRightVtree n (start + 1) (m + 2 - 1) (by omega) (by omega)).vars ∧
          ∀ x : Fin n → Bool, evalAt res1.1 x (res1.2 w') = true ↔
            (sliceWeight x (start + 1) (m + 2 - 1) = w' ∧ segConstraintOk x (start + 1) (m + 2 - 1) c) :=
        fun w' hw' => ih1.2.2.2.2 w' hw'
      have hloop := addSegLoop_spec ih1.2.2.2.1 h (by omega) c hsubTree hchild (m + 2)
      refine ⟨Nat.le_trans ih1.1 hloop.1, ?_,
        fun j hj => by rw [hloop.2.2.1 j (by omega), ih1.2.2.1 j hj],
        hloop.2.2.2.1, fun w hw => ?_⟩
      · calc (addSegLoop res1.1 start (m + 2) h (by omega) c res1.2 (m + 2)).1.length
            ≤ res1.1.length + 5 * (m + 2 + 1) := hloop.2.1
          _ ≤ acc.length + 5 * (m + 1) * (m + 1 + 1) + 5 * (m + 3) := by omega
          _ ≤ acc.length + 5 * (m + 2) * (m + 2 + 1) := by nlinarith
      · have hwLe : w ≤ m + 2 := by
          simp only [isDPFeasible, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.1
        exact hloop.2.2.2.2 w hwLe hw

/-- Builds `cnt` constrained DP tables over `[start, start + len)` for indices `base .. base + cnt - 1`. -/
def buildConstrainedTables {n : Nat} (acc : List (NNFNode n)) (start len : Nat) (h : start + len ≤ n)
    (hlen : 1 ≤ len) (pos : Bool) (base : Nat) : Nat → List (NNFNode n) × (Nat → Nat → Nat)
  | 0 => (acc, fun _ _ => 0)
  | m + 1 =>
      let (acc1, tbl1) := buildConstrainedTables acc start len h hlen pos base m
      let (acc2, sl) := buildSegDP acc1 start len h hlen (some (base + m, pos))
      (acc2, fun i w => if i = base + m then sl w else tbl1 i w)

/-- Specification of `buildConstrainedTables`. -/
theorem buildConstrainedTables_spec {n : Nat} {T : Vtree n} {acc : List (NNFNode n)}
    (hinv : SegTableInv T acc) {start len : Nat} (h : start + len ≤ n) (hlen : 1 ≤ len)
    (pos : Bool) (base : Nat) (hsubTree : (rangeRightVtree n start len h hlen).Subtree T) :
    ∀ cnt : Nat,
      let res := buildConstrainedTables acc start len h hlen pos base cnt
      acc.length ≤ res.1.length ∧ res.1.length ≤ acc.length + cnt * (5 * len * (len + 1)) ∧
      (∀ j < acc.length, res.1[j]? = acc[j]?) ∧
      SegTableInv T res.1 ∧
      ∀ i, base ≤ i → i < base + cnt → ∀ w,
        isDPFeasible start len (some (i, pos)) w = true →
          res.2 i w < res.1.length ∧
          varsAt res.1 (res.2 i w) ⊆ (rangeRightVtree n start len h hlen).vars ∧
          ∀ x : Fin n → Bool, evalAt res.1 x (res.2 i w) = true ↔
            (sliceWeight x start len = w ∧ segConstraintOk x start len (some (i, pos))) := by
  intro cnt
  induction cnt with
  | zero =>
    dsimp only [buildConstrainedTables]
    refine ⟨Nat.le_refl _, by simp, fun _ _ => rfl, hinv, fun i hi1 hi2 => by exfalso; omega⟩
  | succ m ih =>
    dsimp only [buildConstrainedTables]
    set res1 := buildConstrainedTables acc start len h hlen pos base m
    have hs := buildSegDP_spec ih.2.2.2.1 h hlen (some (base + m, pos)) hsubTree
    refine ⟨Nat.le_trans ih.1 hs.1, ?_,
      fun j hj => by rw [hs.2.2.1 j (by omega), ih.2.2.1 j hj],
      hs.2.2.2.1, fun i hi1 hi2 w hfeas => ?_⟩
    · calc (buildSegDP res1.1 start len h hlen (some (base + m, pos))).1.length
          ≤ res1.1.length + 5 * len * (len + 1) := hs.2.1
        _ ≤ acc.length + m * (5 * len * (len + 1)) + 5 * len * (len + 1) := by omega
        _ = acc.length + (m + 1) * (5 * len * (len + 1)) := by ring
    · by_cases him : i = base + m
      · subst him; simp only [↓reduceIte]; exact hs.2.2.2.2 w hfeas
      · simp only [him, ↓reduceIte]
        have hi2' : i < base + m := by omega
        have h1 := ih.2.2.2.2 i hi1 hi2' w hfeas
        have hext : ∃ ext, (buildSegDP res1.1 start len h hlen (some (base + m, pos))).1 = res1.1 ++ ext :=
          ⟨(buildSegDP res1.1 start len h hlen (some (base + m, pos))).1.drop res1.1.length,
            List.ext_getElem? fun j => by
              by_cases hj : j < res1.1.length
              · rw [List.getElem?_append_left hj, hs.2.2.1 j hj, List.getElem?_eq_getElem hj]
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hj), List.getElem?_drop]; congr; omega⟩
        rcases hext with ⟨ext, hextEq⟩
        refine ⟨by omega, by rw [hextEq, varsAt_append_prefix _ _ _ h1.1]; exact h1.2.1, fun x => ?_⟩
        rw [hextEq, evalAt_append_prefix _ _ _ _ h1.1]; exact h1.2.2 x

/-- Emits one root `.andNode` cell for `(wL, wR)` if valid and feasible. -/
def emitRootCell {k : Nat} (acc : List (NNFNode (10 * k))) (neg includeZero : Bool)
    (wLMap wRMap : Nat → Nat) (leftTbl rightTbl : Nat → Nat → Nat) (wL wR : Nat) :
    List (NNFNode (10 * k)) × Option (Nat × (Nat × Nat)) :=
  if wL + wR = 0 then
    if neg && includeZero then
      (acc ++ [.andNode [wLMap 0, wRMap 0]], some (acc.length, (0, 0)))
    else (acc, none)
  else
    let i := wL + wR - 1
    if i < 5 * k then
      if isDPFeasible 0 (5 * k) (some (i, !neg)) wL then
        (acc ++ [.andNode [leftTbl i wL, wRMap wR]], some (acc.length, (wL, wR)))
      else (acc, none)
    else if i < 10 * k then
      if isDPFeasible (5 * k) (5 * k) (some (i, !neg)) wR then
        (acc ++ [.andNode [wLMap wL, rightTbl i wR]], some (acc.length, (wL, wR)))
      else (acc, none)
    else (acc, none)

/-- Emits one row `wR = 0 .. rMax` at fixed `wL`. -/
def emitRootRow {k : Nat} (acc : List (NNFNode (10 * k))) (neg includeZero : Bool)
    (wLMap wRMap : Nat → Nat) (leftTbl rightTbl : Nat → Nat → Nat) (wL : Nat) :
    Nat → List (NNFNode (10 * k)) × List (Nat × (Nat × Nat))
  | 0 =>
      let (acc1, opt) := emitRootCell acc neg includeZero wLMap wRMap leftTbl rightTbl wL 0
      (acc1, opt.toList)
  | r + 1 =>
      let (acc1, ps1) := emitRootRow acc neg includeZero wLMap wRMap leftTbl rightTbl wL r
      let (acc2, opt) := emitRootCell acc1 neg includeZero wLMap wRMap leftTbl rightTbl wL (r + 1)
      (acc2, ps1 ++ opt.toList)

/-- Emits the `(5k + 1) × (5k + 1)` root grid over `wL = 0 .. lMax`, `wR = 0 .. 5k`. -/
def emitRootGrid {k : Nat} (acc : List (NNFNode (10 * k))) (neg includeZero : Bool)
    (wLMap wRMap : Nat → Nat) (leftTbl rightTbl : Nat → Nat → Nat) :
    Nat → List (NNFNode (10 * k)) × List (Nat × (Nat × Nat))
  | 0 => emitRootRow acc neg includeZero wLMap wRMap leftTbl rightTbl 0 (5 * k)
  | l + 1 =>
      let (acc1, ps1) := emitRootGrid acc neg includeZero wLMap wRMap leftTbl rightTbl l
      let (acc2, ps2) := emitRootRow acc1 neg includeZero wLMap wRMap leftTbl rightTbl (l + 1) (5 * k)
      (acc2, ps1 ++ ps2)

/-- Unified `O(n^3)` `NNF (10 * k)` construction for `hwb (10 * k)` (`neg = false, includeZero = false`),
`!hwb (10 * k)` (`neg = true, includeZero = true`), and the zero-weight-omitting bug witness
(`neg = true, includeZero = false`, `[BF21-BUG-B]`). -/
def buildHWBDDNNF (k : Nat) (hk : 1 ≤ k) (neg includeZero : Bool) : NNF (10 * k) :=
  let (acc1, wLMap) := buildSegDP [] 0 (5 * k) (by omega) (by omega) none
  let (acc2, wRMap) := buildSegDP acc1 (5 * k) (5 * k) (by omega) (by omega) none
  let (acc3, leftTbl) := buildConstrainedTables acc2 0 (5 * k) (by omega) (by omega) (!neg) 0 (5 * k)
  let (acc4, rightTbl) := buildConstrainedTables acc3 (5 * k) (5 * k) (by omega) (by omega) (!neg) (5 * k) (5 * k)
  let (acc5, pairs) := emitRootGrid acc4 neg includeZero wLMap wRMap leftTbl rightTbl (5 * k)
  ⟨acc5 ++ [.orNode (pairs.map Prod.fst)], acc5.length⟩

/-- Prefix-table lift helper: preserves indices, `varsAt`, and `evalAt`. -/
private theorem liftSegTable {n : Nat} {A B : List (NNFNode n)} (hlen : A.length ≤ B.length)
    (hget : ∀ j < A.length, B[j]? = A[j]?) {i : Nat} (hi : i < A.length) :
    i < B.length ∧ varsAt B i = varsAt A i ∧ ∀ x, evalAt B x i = evalAt A x i := by
  have hext : B = A ++ B.drop A.length := List.ext_getElem? fun j => by
    by_cases hj : j < A.length
    · rw [List.getElem?_append_left hj, hget j hj, List.getElem?_eq_getElem hj]
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj), List.getElem?_drop]; congr; omega
  refine ⟨by omega, ?_, fun x => ?_⟩
  · conv_lhs => rw [hext]
    exact varsAt_append_prefix A _ i hi
  · conv_lhs => rw [hext]
    exact evalAt_append_prefix A _ x i hi

/-- Feasibility witness lemma for `isDPFeasible`. -/
private theorem isDPFeasible_of_witness {n start len : Nat} (hlen : start + len ≤ n) {i : Nat}
    (hi1 : start ≤ i) (hi2 : i < start + len) {pos : Bool} {x : Fin n → Bool}
    (hx : x ⟨i, by omega⟩ = pos) :
    isDPFeasible start len (some (i, pos)) (sliceWeight x start len) = true := by
  have hle := sliceWeight_le hlen x
  cases pos
  · simp only [isDPFeasible, hle, decide_true, Bool.true_and, hi1, hi2, and_self, ↓reduceIte,
      Bool.false_eq_true, decide_eq_true_eq]
    have hsub : (Finset.univ.filter fun u : Fin n => start ≤ u.val ∧ u.val < start + len ∧ x u = true) ⊆
        (Finset.univ.filter fun u : Fin n => start ≤ u.val ∧ u.val < start + len).erase ⟨i, by omega⟩ := by
      intro u hu; rw [Finset.mem_filter] at hu; rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun he => by rw [he, hx] at hu; exact Bool.false_ne_true hu.2.2.2, Finset.mem_univ _, hu.2.1, hu.2.2.1⟩
    let g : Fin len → Fin n := fun j => ⟨start + j.val, by omega⟩
    have hleTot : (Finset.univ.filter fun u : Fin n => start ≤ u.val ∧ u.val < start + len).card ≤ len := by
      have him : (Finset.univ.filter fun u : Fin n => start ≤ u.val ∧ u.val < start + len) ⊆
          Finset.univ.image g := by
        intro u hu; rw [Finset.mem_filter] at hu; rw [Finset.mem_image]
        exact ⟨⟨u.val - start, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [g]; omega)⟩
      calc _ ≤ (Finset.univ.image g).card := Finset.card_le_card him
        _ ≤ (Finset.univ : Finset (Fin len)).card := Finset.card_image_le
        _ = len := Fintype.card_fin _
    have hiMem : (⟨i, by omega⟩ : Fin n) ∈
        Finset.univ.filter fun u : Fin n => start ≤ u.val ∧ u.val < start + len := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi1, hi2⟩
    have hcardE := Finset.card_erase_of_mem hiMem
    have hcard := Finset.card_le_card hsub
    change sliceWeight x start len ≤ _ at hcard; omega
  · simp only [isDPFeasible, hle, decide_true, Bool.true_and, hi1, hi2, and_self, ↓reduceIte,
      decide_eq_true_eq]
    have hiMem : (⟨i, by omega⟩ : Fin n) ∈
        Finset.univ.filter fun u : Fin n => start ≤ u.val ∧ u.val < start + len ∧ x u = true := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi1, hi2, hx⟩
    exact Finset.card_pos.2 ⟨_, hiMem⟩

/-- Target semantic condition of a root cell `(wL, wR)` in `buildHWBDDNNF`. -/
private def hwbCellCond (k : Nat) (neg includeZero : Bool) (wL wR : Nat) (x : Fin (10 * k) → Bool) : Prop :=
  sliceWeight x 0 (5 * k) = wL ∧ sliceWeight x (5 * k) (5 * k) = wR ∧
  if wL + wR = 0 then (neg = true ∧ includeZero = true)
  else ∃ hi : wL + wR - 1 < 10 * k, x ⟨wL + wR - 1, hi⟩ = !neg

/-- Specification of `emitRootCell` decoupled from `buildHWBDDNNF`. -/
private theorem emitRootCell_spec {k : Nat} (hk : 1 ≤ k) (neg includeZero : Bool)
    {base : List (NNFNode (10 * k))} {wLMap wRMap : Nat → Nat} {leftTbl rightTbl : Nat → Nat → Nat}
    (hwL4 : ∀ w ≤ 5 * k, wLMap w < base.length ∧
      varsAt base (wLMap w) ⊆ (hwbLeftVtree k hk).vars ∧
      ∀ x, evalAt base x (wLMap w) = true ↔ sliceWeight x 0 (5 * k) = w)
    (hwR4 : ∀ w ≤ 5 * k, wRMap w < base.length ∧
      varsAt base (wRMap w) ⊆ (hwbRightVtree k hk).vars ∧
      ∀ x, evalAt base x (wRMap w) = true ↔ sliceWeight x (5 * k) (5 * k) = w)
    (hlt4 : ∀ i (hi : i < 5 * k), ∀ w, isDPFeasible 0 (5 * k) (some (i, !neg)) w = true →
      leftTbl i w < base.length ∧
      varsAt base (leftTbl i w) ⊆ (hwbLeftVtree k hk).vars ∧
      ∀ x, evalAt base x (leftTbl i w) = true ↔
        (sliceWeight x 0 (5 * k) = w ∧ x ⟨i, by omega⟩ = !neg))
    (hrt4 : ∀ i, 5 * k ≤ i → ∀ (hi2 : i < 10 * k), ∀ w,
      isDPFeasible (5 * k) (5 * k) (some (i, !neg)) w = true →
      rightTbl i w < base.length ∧
      varsAt base (rightTbl i w) ⊆ (hwbRightVtree k hk).vars ∧
      ∀ x, evalAt base x (rightTbl i w) = true ↔
        (sliceWeight x (5 * k) (5 * k) = w ∧ x ⟨i, by omega⟩ = !neg))
    {acc : List (NNFNode (10 * k))} (hinv : SegTableInv (hwbSplitVtree k hk) acc)
    (hle : base.length ≤ acc.length) (hget : ∀ j < base.length, acc[j]? = base[j]?)
    (wL wR : Nat) (hwL : wL ≤ 5 * k) (hwR : wR ≤ 5 * k) :
    let res := emitRootCell acc neg includeZero wLMap wRMap leftTbl rightTbl wL wR
    acc.length ≤ res.1.length ∧ res.1.length ≤ acc.length + 1 ∧
    (∀ j < acc.length, res.1[j]? = acc[j]?) ∧
    SegTableInv (hwbSplitVtree k hk) res.1 ∧
    (∀ e ∈ res.2.toList, e.1 < res.1.length ∧ e.2 = (wL, wR) ∧
      ∀ x, evalAt res.1 x e.1 = true ↔ hwbCellCond k neg includeZero wL wR x) ∧
    (∀ x, hwbCellCond k neg includeZero wL wR x → ∃ e ∈ res.2.toList, evalAt res.1 x e.1 = true) := by
  dsimp only [emitRootCell]
  have hsplitSub : (Vtree.node (hwbLeftVtree k hk) (hwbRightVtree k hk)).Subtree (hwbSplitVtree k hk) :=
    Vtree.Subtree.refl _
  by_cases hz : wL + wR = 0
  · simp only [hz, ↓reduceIte]
    have hwL0 : wL = 0 := by omega
    have hwR0 : wR = 0 := by omega
    subst hwL0; subst hwR0
    by_cases hni : (neg && includeZero) = true
    · simp only [hni, ↓reduceIte]
      have hL0 := hwL4 0 hwL; have hR0 := hwR4 0 hwR
      have lL := liftSegTable hle hget hL0.1
      have lR := liftSegTable hle hget hR0.1
      have hinv1 := segTableInv_push_and hinv lL.1 lR.1
        ⟨_, _, hsplitSub, Or.inl ⟨lL.2.1.symm ▸ hL0.2.1, lR.2.1.symm ▸ hR0.2.1⟩⟩
      refine ⟨by simp, by simp, fun j hj => List.getElem?_append_left hj, hinv1, ?_, ?_⟩
      · intro e he; simp only [Option.toList_some, List.mem_singleton] at he; subst he
        refine ⟨by simp, rfl, fun x => ?_⟩
        have hg : (acc ++ [.andNode [wLMap 0, wRMap 0]])[acc.length]? =
            some (.andNode [wLMap 0, wRMap 0]) := getElem?_append_offset acc _ (k := 0) (by simp)
        rw [evalAt_andNode hg (hinv1.wf acc.length _ hg), List.all_cons, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, evalAt_append_prefix _ _ _ _ lL.1,
          evalAt_append_prefix _ _ _ _ lR.1, lL.2.2, lR.2.2, hL0.2.2, hR0.2.2]
        simp only [hwbCellCond, Nat.add_zero, ↓reduceIte, Bool.and_eq_true] at hni ⊢
        exact ⟨fun ⟨a, b⟩ => ⟨a, b, hni⟩, fun ⟨a, b, _⟩ => ⟨a, b⟩⟩
      · intro x hx
        refine ⟨(acc.length, (0, 0)), by simp, ?_⟩
        have hg : (acc ++ [.andNode [wLMap 0, wRMap 0]])[acc.length]? =
            some (.andNode [wLMap 0, wRMap 0]) := getElem?_append_offset acc _ (k := 0) (by simp)
        rw [evalAt_andNode hg (hinv1.wf acc.length _ hg), List.all_cons, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, evalAt_append_prefix _ _ _ _ lL.1,
          evalAt_append_prefix _ _ _ _ lR.1, lL.2.2, lR.2.2, hL0.2.2, hR0.2.2]
        exact ⟨hx.1, hx.2.1⟩
    · have hnif : (neg && includeZero) = false := Bool.eq_false_iff.2 hni
      simp only [hnif, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.le_refl _, by omega, fun _ _ => by simp, hinv, by simp, fun x hx => ?_⟩
      simp only [hwbCellCond, Nat.add_zero, ↓reduceIte] at hx
      simp [hx.2.2] at hni
  · simp only [hz, ↓reduceIte]
    set i := wL + wR - 1
    have hi10 : i < 10 * k := by omega
    by_cases hi5 : i < 5 * k
    · simp only [hi5, ↓reduceIte]
      by_cases hfeas : isDPFeasible 0 (5 * k) (some (i, !neg)) wL = true
      · simp only [hfeas, ↓reduceIte]
        have hLi := hlt4 i hi5 wL hfeas
        have hRi := hwR4 wR hwR
        have lL := liftSegTable hle hget hLi.1
        have lR := liftSegTable hle hget hRi.1
        have hinv1 := segTableInv_push_and hinv lL.1 lR.1
          ⟨_, _, hsplitSub, Or.inl ⟨lL.2.1.symm ▸ hLi.2.1, lR.2.1.symm ▸ hRi.2.1⟩⟩
        refine ⟨by simp, by simp, fun j hj => List.getElem?_append_left hj, hinv1, ?_, ?_⟩
        · intro e he; simp only [Option.toList_some, List.mem_singleton] at he; subst he
          refine ⟨by simp, rfl, fun x => ?_⟩
          have hg : (acc ++ [.andNode [leftTbl i wL, wRMap wR]])[acc.length]? =
              some (.andNode [leftTbl i wL, wRMap wR]) := getElem?_append_offset acc _ (k := 0) (by simp)
          rw [evalAt_andNode hg (hinv1.wf acc.length _ hg), List.all_cons, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true, evalAt_append_prefix _ _ _ _ lL.1,
            evalAt_append_prefix _ _ _ _ lR.1, lL.2.2, lR.2.2, hLi.2.2, hRi.2.2]
          simp only [hwbCellCond, hz, ↓reduceIte]
          exact ⟨fun ⟨⟨a1, a2⟩, b⟩ => ⟨a1, b, hi10, a2⟩, fun ⟨a1, b, _, a2⟩ => ⟨⟨a1, a2⟩, b⟩⟩
        · intro x hx
          simp only [hwbCellCond, hz, ↓reduceIte] at hx
          rcases hx with ⟨h1, h2, _, h3⟩
          refine ⟨(acc.length, (wL, wR)), by simp, ?_⟩
          have hg : (acc ++ [.andNode [leftTbl i wL, wRMap wR]])[acc.length]? =
              some (.andNode [leftTbl i wL, wRMap wR]) := getElem?_append_offset acc _ (k := 0) (by simp)
          rw [evalAt_andNode hg (hinv1.wf acc.length _ hg), List.all_cons, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true, evalAt_append_prefix _ _ _ _ lL.1,
            evalAt_append_prefix _ _ _ _ lR.1, lL.2.2, lR.2.2, hLi.2.2, hRi.2.2]
          exact ⟨⟨h1, h3⟩, h2⟩
      · have hfeaf : isDPFeasible 0 (5 * k) (some (i, !neg)) wL = false := Bool.eq_false_iff.2 hfeas
        simp only [hfeaf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Nat.le_refl _, by omega, fun _ _ => by simp, hinv, by simp, fun x hx => ?_⟩
        simp only [hwbCellCond, hz, ↓reduceIte] at hx
        rcases hx with ⟨h1, _, _, h3⟩
        exfalso
        have hok := isDPFeasible_of_witness (start := 0) (len := 5 * k) (by omega) (Nat.zero_le _) (by omega) h3
        rw [h1, hfeaf] at hok; cases hok
    · simp only [hi5, ↓reduceIte, hi10, ↓reduceIte]
      have hi5ge : 5 * k ≤ i := Nat.le_of_not_lt hi5
      by_cases hfeas : isDPFeasible (5 * k) (5 * k) (some (i, !neg)) wR = true
      · simp only [hfeas, ↓reduceIte]
        have hLi := hwL4 wL hwL
        have hRi := hrt4 i hi5ge hi10 wR hfeas
        have lL := liftSegTable hle hget hLi.1
        have lR := liftSegTable hle hget hRi.1
        have hinv1 := segTableInv_push_and hinv lL.1 lR.1
          ⟨_, _, hsplitSub, Or.inl ⟨lL.2.1.symm ▸ hLi.2.1, lR.2.1.symm ▸ hRi.2.1⟩⟩
        refine ⟨by simp, by simp, fun j hj => List.getElem?_append_left hj, hinv1, ?_, ?_⟩
        · intro e he; simp only [Option.toList_some, List.mem_singleton] at he; subst he
          refine ⟨by simp, rfl, fun x => ?_⟩
          have hg : (acc ++ [.andNode [wLMap wL, rightTbl i wR]])[acc.length]? =
              some (.andNode [wLMap wL, rightTbl i wR]) := getElem?_append_offset acc _ (k := 0) (by simp)
          rw [evalAt_andNode hg (hinv1.wf acc.length _ hg), List.all_cons, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true, evalAt_append_prefix _ _ _ _ lL.1,
            evalAt_append_prefix _ _ _ _ lR.1, lL.2.2, lR.2.2, hLi.2.2, hRi.2.2]
          simp only [hwbCellCond, hz, ↓reduceIte]
          exact ⟨fun ⟨a, ⟨b1, b2⟩⟩ => ⟨a, b1, hi10, b2⟩, fun ⟨a, b1, _, b2⟩ => ⟨a, ⟨b1, b2⟩⟩⟩
        · intro x hx
          simp only [hwbCellCond, hz, ↓reduceIte] at hx
          rcases hx with ⟨h1, h2, _, h3⟩
          refine ⟨(acc.length, (wL, wR)), by simp, ?_⟩
          have hg : (acc ++ [.andNode [wLMap wL, rightTbl i wR]])[acc.length]? =
              some (.andNode [wLMap wL, rightTbl i wR]) := getElem?_append_offset acc _ (k := 0) (by simp)
          rw [evalAt_andNode hg (hinv1.wf acc.length _ hg), List.all_cons, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true, evalAt_append_prefix _ _ _ _ lL.1,
            evalAt_append_prefix _ _ _ _ lR.1, lL.2.2, lR.2.2, hLi.2.2, hRi.2.2]
          exact ⟨h1, ⟨h2, h3⟩⟩
      · have hfeaf : isDPFeasible (5 * k) (5 * k) (some (i, !neg)) wR = false := Bool.eq_false_iff.2 hfeas
        simp only [hfeaf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Nat.le_refl _, by omega, fun _ _ => by simp, hinv, by simp, fun x hx => ?_⟩
        simp only [hwbCellCond, hz, ↓reduceIte] at hx
        rcases hx with ⟨_, h2, _, h3⟩
        exfalso
        have hok := isDPFeasible_of_witness (start := 5 * k) (len := 5 * k) (by omega) hi5ge (by omega) h3
        rw [h2, hfeaf] at hok; cases hok

/-- Specification of `emitRootRow` decoupled from `buildHWBDDNNF`. -/
private theorem emitRootRow_spec {k : Nat} (hk : 1 ≤ k) (neg includeZero : Bool)
    {base : List (NNFNode (10 * k))} {wLMap wRMap : Nat → Nat} {leftTbl rightTbl : Nat → Nat → Nat}
    (hwL4 : ∀ w ≤ 5 * k, wLMap w < base.length ∧
      varsAt base (wLMap w) ⊆ (hwbLeftVtree k hk).vars ∧
      ∀ x, evalAt base x (wLMap w) = true ↔ sliceWeight x 0 (5 * k) = w)
    (hwR4 : ∀ w ≤ 5 * k, wRMap w < base.length ∧
      varsAt base (wRMap w) ⊆ (hwbRightVtree k hk).vars ∧
      ∀ x, evalAt base x (wRMap w) = true ↔ sliceWeight x (5 * k) (5 * k) = w)
    (hlt4 : ∀ i (hi : i < 5 * k), ∀ w, isDPFeasible 0 (5 * k) (some (i, !neg)) w = true →
      leftTbl i w < base.length ∧
      varsAt base (leftTbl i w) ⊆ (hwbLeftVtree k hk).vars ∧
      ∀ x, evalAt base x (leftTbl i w) = true ↔
        (sliceWeight x 0 (5 * k) = w ∧ x ⟨i, by omega⟩ = !neg))
    (hrt4 : ∀ i, 5 * k ≤ i → ∀ (hi2 : i < 10 * k), ∀ w,
      isDPFeasible (5 * k) (5 * k) (some (i, !neg)) w = true →
      rightTbl i w < base.length ∧
      varsAt base (rightTbl i w) ⊆ (hwbRightVtree k hk).vars ∧
      ∀ x, evalAt base x (rightTbl i w) = true ↔
        (sliceWeight x (5 * k) (5 * k) = w ∧ x ⟨i, by omega⟩ = !neg))
    {acc : List (NNFNode (10 * k))} (hinv : SegTableInv (hwbSplitVtree k hk) acc)
    (hle : base.length ≤ acc.length) (hget : ∀ j < base.length, acc[j]? = base[j]?)
    (wL : Nat) (hwL : wL ≤ 5 * k) (r : Nat) (hr : r ≤ 5 * k) :
    let res := emitRootRow acc neg includeZero wLMap wRMap leftTbl rightTbl wL r
    acc.length ≤ res.1.length ∧ res.1.length ≤ acc.length + (r + 1) ∧
    res.2.length ≤ r + 1 ∧
    (∀ j < acc.length, res.1[j]? = acc[j]?) ∧
    SegTableInv (hwbSplitVtree k hk) res.1 ∧
    (∀ e ∈ res.2, e.1 < res.1.length ∧ e.2.1 = wL ∧ e.2.2 ≤ r ∧
      ∀ x, evalAt res.1 x e.1 = true ↔ hwbCellCond k neg includeZero wL e.2.2 x) ∧
    (res.2.map Prod.snd).Nodup ∧
    ∀ wR ≤ r, ∀ x, hwbCellCond k neg includeZero wL wR x → ∃ e ∈ res.2, evalAt res.1 x e.1 = true := by
  induction r generalizing acc with
  | zero =>
    dsimp only [emitRootRow]
    have hc := emitRootCell_spec hk neg includeZero hwL4 hwR4 hlt4 hrt4 hinv hle hget wL 0 hwL (Nat.zero_le _)
    refine ⟨hc.1, hc.2.1,
      by cases (emitRootCell acc neg includeZero wLMap wRMap leftTbl rightTbl wL 0).2 <;> simp,
      hc.2.2.1, hc.2.2.2.1, ?_, ?_, fun wR hwR x hx => ?_⟩
    · intro e he; rcases hc.2.2.2.2.1 e he with ⟨h1, h2, h3⟩
      exact ⟨h1, by rw [h2], by rw [h2], by rw [h2]; exact h3⟩
    · cases (emitRootCell acc neg includeZero wLMap wRMap leftTbl rightTbl wL 0).2 <;> simp
    · have : wR = 0 := by omega
      subst this; exact hc.2.2.2.2.2 x hx
  | succ r ih =>
    dsimp only [emitRootRow]
    have ih1 := ih hinv hle hget (by omega)
    set r1 := emitRootRow acc neg includeZero wLMap wRMap leftTbl rightTbl wL r
    have hget1 : ∀ j < base.length, r1.1[j]? = base[j]? := fun j hj => by
      rw [ih1.2.2.2.1 j (by omega), hget j hj]
    have hc := emitRootCell_spec hk neg includeZero hwL4 hwR4 hlt4 hrt4 ih1.2.2.2.2.1 (by omega) hget1
      wL (r + 1) hwL hr
    set r2 := emitRootCell r1.1 neg includeZero wLMap wRMap leftTbl rightTbl wL (r + 1)
    have hl : r2.2.toList.length ≤ 1 := by cases r2.2 <;> simp
    refine ⟨Nat.le_trans ih1.1 hc.1, by omega, by simp; omega,
      fun j hj => by rw [hc.2.2.1 j (by omega), ih1.2.2.2.1 j hj], hc.2.2.2.1, ?_, ?_, fun wR hwR x hx => ?_⟩
    · intro e he; simp only [List.mem_append] at he
      rcases he with he1 | he2
      · rcases ih1.2.2.2.2.2.1 e he1 with ⟨h1, h2, h3, h4⟩
        have l1 := liftSegTable hc.1 hc.2.2.1 h1
        exact ⟨l1.1, h2, by omega, fun x => by rw [l1.2.2, h4]⟩
      · rcases hc.2.2.2.2.1 e he2 with ⟨h1, h2, h3⟩
        exact ⟨h1, by rw [h2], by rw [h2], by rw [h2]; exact h3⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨ih1.2.2.2.2.2.2.1, by cases r2.2 <;> simp, fun p hp q hq heq => ?_⟩
      simp only [List.mem_map] at hp hq
      rcases hp with ⟨e1, he1, rfl⟩; rcases hq with ⟨e2, he2, rfl⟩
      have h1 := (ih1.2.2.2.2.2.1 e1 he1).2.2.1
      have h2 := (hc.2.2.2.2.1 e2 he2).2.1
      rw [heq, h2] at h1; omega
    · by_cases hwr : wR ≤ r
      · rcases ih1.2.2.2.2.2.2.2 wR hwr x hx with ⟨e, he, hev⟩
        have h1 := (ih1.2.2.2.2.2.1 e he).1
        have l1 := liftSegTable hc.1 hc.2.2.1 h1
        exact ⟨e, List.mem_append_left _ he, by rw [l1.2.2, hev]⟩
      · have : wR = r + 1 := by omega
        subst this
        rcases hc.2.2.2.2.2 x hx with ⟨e, he, hev⟩
        exact ⟨e, List.mem_append_right _ he, hev⟩

/-- Specification of `emitRootGrid` decoupled from `buildHWBDDNNF`. -/
private theorem emitRootGrid_spec {k : Nat} (hk : 1 ≤ k) (neg includeZero : Bool)
    {base : List (NNFNode (10 * k))} (hinvBase : SegTableInv (hwbSplitVtree k hk) base)
    {wLMap wRMap : Nat → Nat} {leftTbl rightTbl : Nat → Nat → Nat}
    (hwL4 : ∀ w ≤ 5 * k, wLMap w < base.length ∧
      varsAt base (wLMap w) ⊆ (hwbLeftVtree k hk).vars ∧
      ∀ x, evalAt base x (wLMap w) = true ↔ sliceWeight x 0 (5 * k) = w)
    (hwR4 : ∀ w ≤ 5 * k, wRMap w < base.length ∧
      varsAt base (wRMap w) ⊆ (hwbRightVtree k hk).vars ∧
      ∀ x, evalAt base x (wRMap w) = true ↔ sliceWeight x (5 * k) (5 * k) = w)
    (hlt4 : ∀ i (hi : i < 5 * k), ∀ w, isDPFeasible 0 (5 * k) (some (i, !neg)) w = true →
      leftTbl i w < base.length ∧
      varsAt base (leftTbl i w) ⊆ (hwbLeftVtree k hk).vars ∧
      ∀ x, evalAt base x (leftTbl i w) = true ↔
        (sliceWeight x 0 (5 * k) = w ∧ x ⟨i, by omega⟩ = !neg))
    (hrt4 : ∀ i, 5 * k ≤ i → ∀ (hi2 : i < 10 * k), ∀ w,
      isDPFeasible (5 * k) (5 * k) (some (i, !neg)) w = true →
      rightTbl i w < base.length ∧
      varsAt base (rightTbl i w) ⊆ (hwbRightVtree k hk).vars ∧
      ∀ x, evalAt base x (rightTbl i w) = true ↔
        (sliceWeight x (5 * k) (5 * k) = w ∧ x ⟨i, by omega⟩ = !neg))
    (l : Nat) (hl : l ≤ 5 * k) :
    let res := emitRootGrid base neg includeZero wLMap wRMap leftTbl rightTbl l
    base.length ≤ res.1.length ∧ res.1.length ≤ base.length + (l + 1) * (5 * k + 1) ∧
    res.2.length ≤ (l + 1) * (5 * k + 1) ∧
    (∀ j < base.length, res.1[j]? = base[j]?) ∧
    SegTableInv (hwbSplitVtree k hk) res.1 ∧
    (∀ e ∈ res.2, e.1 < res.1.length ∧ e.2.1 ≤ l ∧ e.2.2 ≤ 5 * k ∧
      ∀ x, evalAt res.1 x e.1 = true ↔ hwbCellCond k neg includeZero e.2.1 e.2.2 x) ∧
    (res.2.map Prod.snd).Nodup ∧
    ∀ wL ≤ l, ∀ wR ≤ 5 * k, ∀ x, hwbCellCond k neg includeZero wL wR x → ∃ e ∈ res.2, evalAt res.1 x e.1 = true := by
  induction l with
  | zero =>
    dsimp only [emitRootGrid]
    have hr0 := emitRootRow_spec hk neg includeZero hwL4 hwR4 hlt4 hrt4 hinvBase (Nat.le_refl _) (fun _ _ => rfl)
      0 hl (5 * k) (Nat.le_refl _)
    refine ⟨hr0.1, by simp only [Nat.zero_add, Nat.one_mul]; exact hr0.2.1,
      by simp only [Nat.zero_add, Nat.one_mul]; exact hr0.2.2.1,
      hr0.2.2.2.1, hr0.2.2.2.2.1, fun e he => ?_, hr0.2.2.2.2.2.2.1, fun wL hwL wR hwR x hx => ?_⟩
    · rcases hr0.2.2.2.2.2.1 e he with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by rw [h2], h3, fun x => by rw [h2]; exact h4 x⟩
    · have : wL = 0 := by omega
      subst this; exact hr0.2.2.2.2.2.2.2 wR hwR x hx
  | succ l ih =>
    dsimp only [emitRootGrid]
    have ih1 := ih (by omega)
    set g1 := emitRootGrid base neg includeZero wLMap wRMap leftTbl rightTbl l
    have hr1 := emitRootRow_spec hk neg includeZero hwL4 hwR4 hlt4 hrt4 ih1.2.2.2.2.1 ih1.1 ih1.2.2.2.1
      (l + 1) hl (5 * k) (Nat.le_refl _)
    refine ⟨Nat.le_trans ih1.1 hr1.1, by nlinarith [ih1.2.1, hr1.2.1], by simp; nlinarith [ih1.2.2.1, hr1.2.2.1],
      fun j hj => by rw [hr1.2.2.2.1 j (by omega), ih1.2.2.2.1 j hj], hr1.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro e he; simp only [List.mem_append] at he
      rcases he with he1 | he2
      · rcases ih1.2.2.2.2.2.1 e he1 with ⟨h1, h2, h3, h4⟩
        have l1 := liftSegTable hr1.1 hr1.2.2.2.1 h1
        exact ⟨l1.1, by omega, h3, fun x => by rw [l1.2.2, h4]⟩
      · rcases hr1.2.2.2.2.2.1 e he2 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, by rw [h2], h3, fun x => by rw [h2]; exact h4 x⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨ih1.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.1, fun p hp q hq heq => ?_⟩
      simp only [List.mem_map] at hp hq
      rcases hp with ⟨e1, he1, rfl⟩; rcases hq with ⟨e2, he2, rfl⟩
      have h1 := (ih1.2.2.2.2.2.1 e1 he1).2.1
      have h2 := (hr1.2.2.2.2.2.1 e2 he2).2.1
      rw [heq, h2] at h1; omega
    · intro wL hwL wR hwR x hx
      by_cases hwl : wL ≤ l
      · rcases ih1.2.2.2.2.2.2.2 wL hwl wR hwR x hx with ⟨e, he, hev⟩
        have h1 := (ih1.2.2.2.2.2.1 e he).1
        have l1 := liftSegTable hr1.1 hr1.2.2.2.1 h1
        exact ⟨e, List.mem_append_left _ he, by rw [l1.2.2, hev]⟩
      · have : wL = l + 1 := by omega
        subst this
        rcases hr1.2.2.2.2.2.2.2 wR hwR x hx with ⟨e, he, hev⟩
        exact ⟨e, List.mem_append_right _ he, hev⟩

/-- Correctness, structural soundness (`IsStructDDNNF (hwbSplitVtree k hk)`), and `O(n^3)`
node/edge bounds for `buildHWBDDNNF k hk neg includeZero`. -/
theorem buildHWBDDNNF_spec (k : Nat) (hk : 1 ≤ k) (neg includeZero : Bool) :
    let G := buildHWBDDNNF k hk neg includeZero
    IsStructDDNNF (hwbSplitVtree k hk) G ∧
    G.nodes.length ≤ 2 * (10 * k) ^ 3 ∧
    G.edgeSize ≤ 7 * (10 * k) ^ 3 ∧
    ∀ x : Fin (10 * k) → Bool,
      evalNNF G x = true ↔
        ((hammingWeight x = 0 ∧ neg = true ∧ includeZero = true) ∨
         (0 < hammingWeight x ∧ Bool.xor neg (hwb (10 * k) x) = true)) := by
  intro G
  have hT := hwbSplitVtree_isValid hk
  have hLsub : (rangeRightVtree (10 * k) 0 (5 * k) (by omega) (by omega)).Subtree (hwbSplitVtree k hk) :=
    Or.inr (Or.inl (Vtree.Subtree.refl _))
  have hRsub : (rangeRightVtree (10 * k) (5 * k) (5 * k) (by omega) (by omega)).Subtree (hwbSplitVtree k hk) :=
    Or.inr (Or.inr (Vtree.Subtree.refl _))
  have hwLSpec := buildSegDP_spec (segTableInv_nil (hwbSplitVtree k hk)) (by omega : 0 + 5 * k ≤ 10 * k)
    (by omega : 1 ≤ 5 * k) none hLsub
  set res1 := buildSegDP ([] : List (NNFNode (10 * k))) 0 (5 * k) (by omega) (by omega) none
  have hwRSpec := buildSegDP_spec hwLSpec.2.2.2.1 (by omega : 5 * k + 5 * k ≤ 10 * k)
    (by omega : 1 ≤ 5 * k) none hRsub
  set res2 := buildSegDP res1.1 (5 * k) (5 * k) (by omega) (by omega) none
  have hlTSpec := buildConstrainedTables_spec hwRSpec.2.2.2.1 (by omega : 0 + 5 * k ≤ 10 * k)
    (by omega : 1 ≤ 5 * k) (!neg) 0 hLsub (5 * k)
  set res3 := buildConstrainedTables res2.1 0 (5 * k) (by omega) (by omega) (!neg) 0 (5 * k)
  have hrTSpec := buildConstrainedTables_spec hlTSpec.2.2.2.1 (by omega : 5 * k + 5 * k ≤ 10 * k)
    (by omega : 1 ≤ 5 * k) (!neg) (5 * k) hRsub (5 * k)
  set res4 := buildConstrainedTables res3.1 (5 * k) (5 * k) (by omega) (by omega) (!neg) (5 * k) (5 * k)
  have hwL4 : ∀ w ≤ 5 * k, res1.2 w < res4.1.length ∧
      varsAt res4.1 (res1.2 w) ⊆ (hwbLeftVtree k hk).vars ∧
      ∀ x, evalAt res4.1 x (res1.2 w) = true ↔ sliceWeight x 0 (5 * k) = w := fun w hw => by
    have hb := hwLSpec.2.2.2.2 w (by simp [isDPFeasible, hw])
    have l1 := liftSegTable hwRSpec.1 hwRSpec.2.2.1 hb.1
    have l2 := liftSegTable hlTSpec.1 hlTSpec.2.2.1 l1.1
    have l3 := liftSegTable hrTSpec.1 hrTSpec.2.2.1 l2.1
    refine ⟨l3.1, ?_, fun x => ?_⟩
    · rw [l3.2.1, l2.2.1, l1.2.1]; exact hb.2.1
    · rw [l3.2.2, l2.2.2, l1.2.2, hb.2.2]; simp [segConstraintOk]
  have hwR4 : ∀ w ≤ 5 * k, res2.2 w < res4.1.length ∧
      varsAt res4.1 (res2.2 w) ⊆ (hwbRightVtree k hk).vars ∧
      ∀ x, evalAt res4.1 x (res2.2 w) = true ↔ sliceWeight x (5 * k) (5 * k) = w := fun w hw => by
    have hb := hwRSpec.2.2.2.2 w (by simp [isDPFeasible, hw])
    have l2 := liftSegTable hlTSpec.1 hlTSpec.2.2.1 hb.1
    have l3 := liftSegTable hrTSpec.1 hrTSpec.2.2.1 l2.1
    refine ⟨l3.1, ?_, fun x => ?_⟩
    · rw [l3.2.1, l2.2.1]; exact hb.2.1
    · rw [l3.2.2, l2.2.2, hb.2.2]; simp [segConstraintOk]
  have hlt4 : ∀ i (hi : i < 5 * k), ∀ w, isDPFeasible 0 (5 * k) (some (i, !neg)) w = true →
      res3.2 i w < res4.1.length ∧
      varsAt res4.1 (res3.2 i w) ⊆ (hwbLeftVtree k hk).vars ∧
      ∀ x, evalAt res4.1 x (res3.2 i w) = true ↔
        (sliceWeight x 0 (5 * k) = w ∧ x ⟨i, by omega⟩ = !neg) := fun i hi w hfeas => by
    have hb := hlTSpec.2.2.2.2 i (Nat.zero_le _) (by omega) w hfeas
    have l3 := liftSegTable hrTSpec.1 hrTSpec.2.2.1 hb.1
    refine ⟨l3.1, ?_, fun x => ?_⟩
    · rw [l3.2.1]; exact hb.2.1
    · rw [l3.2.2, hb.2.2]; simp only [segConstraintOk]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 (by omega) (Nat.zero_le _) (by omega)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun _ _ _ => h2⟩⟩
  have hrt4 : ∀ i, 5 * k ≤ i → ∀ (hi2 : i < 10 * k), ∀ w, isDPFeasible (5 * k) (5 * k) (some (i, !neg)) w = true →
      res4.2 i w < res4.1.length ∧
      varsAt res4.1 (res4.2 i w) ⊆ (hwbRightVtree k hk).vars ∧
      ∀ x, evalAt res4.1 x (res4.2 i w) = true ↔
        (sliceWeight x (5 * k) (5 * k) = w ∧ x ⟨i, by omega⟩ = !neg) := fun i hi1 hi2 w hfeas => by
    have hb := hrTSpec.2.2.2.2 i hi1 (by omega) w hfeas
    refine ⟨hb.1, hb.2.1, fun x => ?_⟩
    rw [hb.2.2]; simp only [segConstraintOk]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 (by omega) hi1 (by omega)⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun _ _ _ => h2⟩⟩
  have hgFinal := emitRootGrid_spec hk neg includeZero hrTSpec.2.2.2.1 hwL4 hwR4 hlt4 hrt4 (5 * k) (Nat.le_refl _)
  set grid := emitRootGrid res4.1 neg includeZero res1.2 res2.2 res3.2 res4.2 (5 * k)
  set acc5 := grid.1
  set pairs := grid.2
  have hGeq : G = ⟨acc5 ++ [.orNode (pairs.map Prod.fst)], acc5.length⟩ := rfl
  have hinv5 := hgFinal.2.2.2.2.1
  have hRootWf : ∀ c ∈ pairs.map Prod.fst, c < acc5.length := by
    intro c hc; simp only [List.mem_map] at hc
    rcases hc with ⟨e, he, rfl⟩; exact (hgFinal.2.2.2.2.2.1 e he).1
  have hWf : WellFormed G := by
    rw [hGeq]; refine ⟨by simp, fun i nd hm c hc => ?_⟩
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨rfl, rfl⟩
    · exact hinv5.wf i nd hi c hc
    · exact hRootWf c hc
  have hBin : BinaryAndNNF G := by
    rw [hGeq]; intro i kids hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, hne⟩
    · exact hinv5.bin i kids hi
    · cases hne
  have hRespLit : ∀ (i : Nat) (w : Fin (10 * k)) (pos : Bool),
      G.nodes[i]? = some (.lit w pos) → w ∈ (hwbSplitVtree k hk).vars := by
    rw [hGeq]; intro i w pos hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨_, hi⟩ | ⟨_, hne⟩
    · exact hinv5.respLit i w pos hi
    · cases hne
  have hRespAnd : ∀ i l r : Nat, G.nodes[i]? = some (.andNode [l, r]) →
      ∃ vL vR : Vtree (10 * k), (Vtree.node vL vR).Subtree (hwbSplitVtree k hk) ∧
        ((varsAt G.nodes l ⊆ vL.vars ∧ varsAt G.nodes r ⊆ vR.vars) ∨
         (varsAt G.nodes l ⊆ vR.vars ∧ varsAt G.nodes r ⊆ vL.vars)) := by
    rw [hGeq]; intro i l r hm
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨hi, hm'⟩ | ⟨_, hne⟩
    · have hlLt := Nat.lt_trans (hinv5.wf i (.andNode [l, r]) hm' l (List.mem_cons_self ..)) hi
      have hrLt := Nat.lt_trans
        (hinv5.wf i (.andNode [l, r]) hm' r (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hi
      dsimp only
      rw [varsAt_append_prefix acc5 _ l hlLt, varsAt_append_prefix acc5 _ r hrLt]
      exact hinv5.respAnd i l r hm'
    · cases hne
  have hResp : RespectsVtree (hwbSplitVtree k hk) G := ⟨hT, hRespLit, hRespAnd⟩
  have hDet : IsDeterministic G := by
    rw [hGeq]; intro i kids hm p q hpq x
    rcases getElem?_append_singleton _ _ _ _ hm with ⟨hi, hm'⟩ | ⟨_, hEq⟩
    · have hpLt := Nat.lt_trans (hinv5.wf i (.orNode kids) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (hinv5.wf i (.orNode kids) hm' _ (List.getElem_mem q.isLt)) hi
      dsimp only
      rw [evalAt_append_prefix acc5 _ x kids[p] hpLt, evalAt_append_prefix acc5 _ x kids[q] hqLt]
      exact hinv5.det i kids hm' p q hpq x
    · injection hEq with hKids
      have hpLt : p.val < pairs.length := by simpa [← hKids] using p.isLt
      have hqLt : q.val < pairs.length := by simpa [← hKids] using q.isLt
      have h1 : kids[p] = pairs[p.val].1 := by subst hKids; simp
      have h2 : kids[q] = pairs[q.val].1 := by subst hKids; simp
      have hcP := hgFinal.2.2.2.2.2.1 pairs[p.val] (List.getElem_mem hpLt)
      have hcQ := hgFinal.2.2.2.2.2.1 pairs[q.val] (List.getElem_mem hqLt)
      rw [h1, h2]
      dsimp only
      rw [evalAt_append_prefix acc5 _ x _ hcP.1, evalAt_append_prefix acc5 _ x _ hcQ.1]
      intro ⟨hEp, hEq'⟩
      rw [hcP.2.2.2 x] at hEp; rw [hcQ.2.2.2 x] at hEq'
      have hPairEq : pairs[p.val].2 = pairs[q.val].2 := by
        ext <;> simp only [← hEp.1, ← hEq'.1, ← hEp.2.1, ← hEq'.2.1]
      have hNodup := hgFinal.2.2.2.2.2.2.1
      have hIdx : (pairs.map Prod.snd)[p.val]'(by simpa using hpLt) =
          (pairs.map Prod.snd)[q.val]'(by simpa using hqLt) := by
        simp [hPairEq]
      have hne : p.val ≠ q.val := Nat.ne_of_lt hpq
      have hFinEq : (⟨p.val, by simpa using hpLt⟩ : Fin (pairs.map Prod.snd).length) =
          ⟨q.val, by simpa using hqLt⟩ := (List.nodup_iff_injective_getElem.1 hNodup) hIdx
      exact hne (Fin.mk.inj hFinEq)
  have hStruct : IsStructDDNNF (hwbSplitVtree k hk) G :=
    ⟨⟨hWf, isDecomposable_of_respectsVtree hBin hResp, hDet⟩, hBin, hResp⟩
  have hLenBound : G.nodes.length ≤ 2 * (10 * k) ^ 3 := by
    have h1 := hwLSpec.2.1
    have h2 := hwRSpec.2.1
    have h3 := hlTSpec.2.1
    have h4 := hrTSpec.2.1
    have h5 := hgFinal.2.1
    have hG : G.nodes.length = acc5.length + 1 := by rw [hGeq]; simp
    have h0 : ([] : List (NNFNode (10 * k))).length = 0 := rfl
    nlinarith [pow_three (10 * k)]
  have hEdgeBound : G.edgeSize ≤ 7 * (10 * k) ^ 3 := by
    have hsumLe : ∀ l : List (NNFNode (10 * k)), (∀ nd ∈ l, nd.arity ≤ 2) →
        (l.map NNFNode.arity).sum ≤ 2 * l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hl a (List.mem_cons_self ..)
        have ht := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
        omega
    have hAll : ∀ nd ∈ acc5, nd.arity ≤ 2 := fun nd hnd => by
      rcases List.getElem_of_mem hnd with ⟨i, hi, rfl⟩
      exact hinv5.arityLe i _ (List.getElem?_eq_getElem hi)
    have hAccSum := hsumLe acc5 hAll
    have hRootAr : (NNFNode.orNode (n := 10 * k) (pairs.map Prod.fst)).arity ≤ (5 * k + 1) * (5 * k + 1) := by
      simp [NNFNode.arity]; exact hgFinal.2.2.1
    have hEdge : G.edgeSize = (acc5.length + 1) + ((acc5.map NNFNode.arity).sum +
        (NNFNode.orNode (n := 10 * k) (pairs.map Prod.fst)).arity) := by
      rw [NNF.edgeSize, hGeq]; simp [List.map_append]
    have hG : G.nodes.length = acc5.length + 1 := by rw [hGeq]; simp
    have hpow : (10 * k) ^ 3 = 1000 * (k * k * k) := by ring
    nlinarith [show k ≤ k * k from by nlinarith, show k * k ≤ k * k * k from by nlinarith]
  refine ⟨hStruct, hLenBound, hEdgeBound, fun x => ?_⟩
  have hgRoot : G.nodes[G.root]? = some (.orNode (pairs.map Prod.fst)) := by rw [hGeq]; simp
  have hcRoot : ∀ c ∈ pairs.map Prod.fst, c < G.root := by rw [hGeq]; exact hRootWf
  rw [evalNNF, evalAt_orNode hgRoot hcRoot, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hcx⟩
    simp only [List.mem_map] at hc
    rcases hc with ⟨e, he, rfl⟩
    have hc1 := hgFinal.2.2.2.2.2.1 e he
    rw [hGeq] at hcx; dsimp only at hcx
    rw [evalAt_append_prefix acc5 _ x e.1 hc1.1, hc1.2.2.2 x] at hcx
    rcases hcx with ⟨h1, h2, h3⟩
    have hsplit := hammingWeight_split (by omega : 5 * k ≤ 10 * k) x
    have hsub : 10 * k - 5 * k = 5 * k := by omega
    rw [hsub, h1, h2] at hsplit
    by_cases hz : e.2.1 + e.2.2 = 0
    · simp only [hz, ↓reduceIte] at h3
      left; exact ⟨by omega, h3.1, h3.2⟩
    · simp only [hz, ↓reduceIte] at h3
      rcases h3 with ⟨hi, hxi⟩
      right
      have hpos : 0 < hammingWeight x := by omega
      refine ⟨hpos, ?_⟩
      simp only [hwb, hpos, ↓reduceDIte]
      have hidxEq : (⟨hammingWeight x - 1, by have := hammingWeight_le x; omega⟩ : Fin (10 * k)) =
          ⟨e.2.1 + e.2.2 - 1, hi⟩ := Fin.ext (by dsimp; omega)
      rw [hidxEq, hxi]
      cases neg <;> simp
  · rintro (⟨hw0, hneg, hinc⟩ | ⟨hpos, hxor⟩)
    · have hsplit := hammingWeight_split (by omega : 5 * k ≤ 10 * k) x
      have hsub : 10 * k - 5 * k = 5 * k := by omega
      rw [hsub, hw0] at hsplit
      have hL0 : sliceWeight x 0 (5 * k) = 0 := by omega
      have hR0 : sliceWeight x (5 * k) (5 * k) = 0 := by omega
      have hcond : hwbCellCond k neg includeZero 0 0 x := ⟨hL0, hR0, by simp [hneg, hinc]⟩
      rcases hgFinal.2.2.2.2.2.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _) x hcond with ⟨e, he, hev⟩
      have hc1 := hgFinal.2.2.2.2.2.1 e he
      refine ⟨e.1, List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩
      rw [hGeq]; dsimp only
      rw [evalAt_append_prefix acc5 _ x e.1 hc1.1]; exact hev
    · set wL := sliceWeight x 0 (5 * k)
      set wR := sliceWeight x (5 * k) (5 * k)
      have hwL : wL ≤ 5 * k := sliceWeight_le (by omega) x
      have hwR : wR ≤ 5 * k := sliceWeight_le (by omega) x
      have hsplit := hammingWeight_split (by omega : 5 * k ≤ 10 * k) x
      have hsub : 10 * k - 5 * k = 5 * k := by omega
      rw [hsub] at hsplit
      have hnz : wL + wR ≠ 0 := by omega
      have hi : wL + wR - 1 < 10 * k := by omega
      have hxi : x ⟨wL + wR - 1, hi⟩ = !neg := by
        simp only [hwb, hpos, ↓reduceDIte] at hxor
        have hidxEq : (⟨hammingWeight x - 1, by have := hammingWeight_le x; omega⟩ : Fin (10 * k)) =
            ⟨wL + wR - 1, hi⟩ := Fin.ext (by dsimp; omega)
        rw [hidxEq] at hxor
        cases neg <;> simp_all
      have hcond : hwbCellCond k neg includeZero wL wR x :=
        ⟨rfl, rfl, by simp only [hnz, ↓reduceIte]; exact ⟨hi, hxi⟩⟩
      rcases hgFinal.2.2.2.2.2.2.2 wL hwL wR hwR x hcond with ⟨e, he, hev⟩
      have hc1 := hgFinal.2.2.2.2.2.1 e he
      refine ⟨e.1, List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩
      rw [hGeq]; dsimp only
      rw [evalAt_append_prefix acc5 _ x e.1 hc1.1]; exact hev

/-- **Proposition 4 (`Bollig–Farenholtz 2021` Fixed-Vtree `HWB` Separation):**
for every `n = 10 * k` (`k ≥ 1`) and fixed split vtree `T = hwbSplitVtree k hk`:
1. Both `hwb (10 * k)` and `!hwb (10 * k)` admit explicit `IsStructDDNNF T` DAGs of size `O(n^3)`
   (`≤ 2 * n ^ 3` nodes and `≤ 7 * n ^ 3` edge-size).
2. Every `SDD` respecting `T` that computes either `hwb (10 * k)` or `!hwb (10 * k)` has size at
   least `2 ^ (2 * k)` (`≥ 2 ^ (n / 5 - 1)`). -/
theorem bf21_prop4_fixed_vtree_hwb_and_not_hwb (k : Nat) (hk : 1 ≤ k) :
    let T := hwbSplitVtree k hk
    (∃ Ghwb : NNF (10 * k), IsStructDDNNF T Ghwb ∧
      (∀ x : Fin (10 * k) → Bool, evalNNF Ghwb x = hwb (10 * k) x) ∧
      Ghwb.nodes.length ≤ 2 * (10 * k) ^ 3 ∧ Ghwb.edgeSize ≤ 7 * (10 * k) ^ 3) ∧
    (∃ Gnot : NNF (10 * k), IsStructDDNNF T Gnot ∧
      (∀ x : Fin (10 * k) → Bool, evalNNF Gnot x = !hwb (10 * k) x) ∧
      Gnot.nodes.length ≤ 2 * (10 * k) ^ 3 ∧ Gnot.edgeSize ≤ 7 * (10 * k) ^ 3) ∧
    (∀ G : SDD (10 * k), IsSDDRespecting T G →
      ((∀ x, evalSDD G x = hwb (10 * k) x) ∨ (∀ x, evalSDD G x = !hwb (10 * k) x)) →
      2 ^ (2 * k) ≤ G.size ∧ 2 ^ (10 * k / 5 - 1) ≤ G.size) := by
  intro T
  have hh := buildHWBDDNNF_spec k hk false false
  have hn := buildHWBDDNNF_spec k hk true true
  refine ⟨⟨buildHWBDDNNF k hk false false, hh.1, fun x => ?_, hh.2.1, hh.2.2.1⟩,
    ⟨buildHWBDDNNF k hk true true, hn.1, fun x => ?_, hn.2.1, hn.2.2.1⟩,
    fun G hresp hOr => ?_⟩
  · apply Bool.eq_iff_iff.2
    rw [hh.2.2.2 x]
    constructor
    · rintro (⟨_, h1, _⟩ | ⟨_, hx⟩)
      · cases h1
      · simpa using hx
    · intro hx
      have hpos : 0 < hammingWeight x := by
        by_contra h0; have hz : hammingWeight x = 0 := by omega
        simp [hwb, hz] at hx
      right; exact ⟨hpos, by simpa using hx⟩
  · apply Bool.eq_iff_iff.2
    rw [hn.2.2.2 x]
    constructor
    · rintro (⟨hw0, _, _⟩ | ⟨_, hx⟩)
      · simp [hwb, hw0]
      · simpa using hx
    · intro hx
      by_cases hw0 : hammingWeight x = 0
      · exact Or.inl ⟨hw0, rfl, rfl⟩
      · exact Or.inr ⟨by omega, by simpa using hx⟩
  · rcases hOr with hev | hev
    · exact bf21_e2_hwbSplit_sdd_exp_lb hk hresp false fun x => by simp [hev x]
    · exact bf21_e2_hwbSplit_sdd_exp_lb hk hresp true fun x => by simp [hev x]

/-- **`[BF21-BUG-B]` Refutation:** omitting the `hammingWeight x = 0` term from the explicit
`!hwb (10 * k)` disjunction (`includeZero = false`) agrees on every nonzero-weight input, yet fails
on the all-zero assignment `x = fun _ => false` (returning `false` while `!hwb = true`). -/
theorem bf21_bugB_complement_missing_zero_weight_refutation (k : Nat) (hk : 1 ≤ k) :
    let Gbug := buildHWBDDNNF k hk true false
    IsStructDDNNF (hwbSplitVtree k hk) Gbug ∧
    (∀ x : Fin (10 * k) → Bool, 0 < hammingWeight x → evalNNF Gbug x = !hwb (10 * k) x) ∧
    evalNNF Gbug (fun _ => false) = false ∧
    !hwb (10 * k) (fun _ => false) = true := by
  intro Gbug
  have hb := buildHWBDDNNF_spec k hk true false
  refine ⟨hb.1, fun x hpos => ?_, ?_, ?_⟩
  · apply Bool.eq_iff_iff.2
    rw [hb.2.2.2 x]
    constructor
    · rintro (⟨_, _, hinc⟩ | ⟨_, hx⟩)
      · cases hinc
      · simpa using hx
    · intro hx; exact Or.inr ⟨hpos, by simpa using hx⟩
  · apply Bool.eq_false_iff.2
    dsimp only [Gbug]
    rw [ne_eq, hb.2.2.2 (fun _ => false)]
    rintro (⟨_, _, hinc⟩ | ⟨hpos, _⟩)
    · cases hinc
    · have hw0 : hammingWeight (fun _ : Fin (10 * k) => false) = 0 := by simp [hammingWeight]
      omega
  · have hw0 : hammingWeight (fun _ : Fin (10 * k) => false) = 0 := by simp [hammingWeight]
    simp [hwb, hw0]

end PNP.BF21FixedVtreeHWBSeparationCore
