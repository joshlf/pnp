/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Razgon25MainstreamDNNFCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision-DNNF Normalization, `M_u` Additivity, and Light/Heavy Orientation (`BLRS13` §3)

Formalizes the structural preprocessing, AND-node counting (`M_u`), and light/heavy edge
orientation of Section 3 of Paul Beame, Jerry Li, Sudeepa Roy, and Dan Suciu, *Lower Bounds for
Exact Model Counting and Applications in Probabilistic Databases* (`https://arxiv.org/abs/1309.6815`):

1. **Sub-DAG Reachability & AND-Gate Counts (`reachNodes`, `subAndNodes`, `andCountAt`):**
   - Computes bottom-up node reachability `reachNodes B u` and sub-DAG AND-gate sets
     `subAndNodes B u`, proving `andCountAt B u + 1 ≤ (reachNodes B u).card ≤ B.size` and
     `andCountAt B B.root ≤ B.conjCount`.
2. **Elimination of Variable-Free AND-Children (`NoVarFreeConjChild`, `normalizeDecDNNF`):**
   - `WellFormedDecDNNF` permits `.conj` gates whose children mention zero variables, breaking both
     `M_u = 1 + M_{v1} + M_{v2}` and `2^L ≤ M + 1` via shared variable-free sub-DAGs (witnessed
     explicitly by the `7`-node `varFreeLadder` counterexample: `M = 5`, `L = 3`, `2^3 = 8 > 6`).
   - `normalizeDecDNNF` eliminates all variable-free `.conj` children in a single linear pass
     preserving `WellFormedDecDNNF`, `size`, `conjCount ≤`, and exact evaluation `evalDecDNNF`.
3. **Additivity & Light/Heavy Edge Orientation (`lightChildOf`, `heavyChildOf`, `lightDepth`):**
   - Under `WellFormedDecDNNF B = true` and `NoVarFreeConjChild B = true`, shared descendants of
     `.conj c₀ c₁` contain zero variables and hence zero `.conj` gates, yielding
     `andCountAt B u = 1 + andCountAt B c₀ + andCountAt B c₁` and `2 ^ maxLightDepth B ≤ M + 1`.
-/

set_option autoImplicit false

namespace PNP.DecDNNFToOneNBPCore

open PNP.FiniteSearch
open PNP.Razgon25MainstreamDNNFCore

/-! ## Section 1: Bottom-Up Reachability, `M_u`, and Tree Weight -/

/-- Predicate returning `true` iff `nd` is a conjunction node `.conj _ _`. -/
def decDNNFNodeIsConj {n : Nat} : DecDNNFNode n → Bool
  | .conj _ _ => true
  | _ => false

/-- Single-step bottom-up reachable node-index set for node `idx` given prior reach sets. -/
def decDNNFNodeReach {n : Nat} (prevReach : List (Finset Nat)) (idx : Nat) :
    DecDNNFNode n → Finset Nat
  | .falseSink => {idx}
  | .trueSink => {idx}
  | .branch _ lo hi => insert idx (prevReach.getD lo ∅ ∪ prevReach.getD hi ∅)
  | .conj c₀ c₁ => insert idx (prevReach.getD c₀ ∅ ∪ prevReach.getD c₁ ∅)

/-- Accumulate reachable node-index sets across a list of `DecDNNFNode`s. -/
def decDNNFReachRun {n : Nat} :
    List (Finset Nat) → List (DecDNNFNode n) → List (Finset Nat)
  | prev, [] => prev
  | prev, nd :: rest => decDNNFReachRun (prev ++ [decDNNFNodeReach prev prev.length nd]) rest

/-- Set of node indices reachable in the sub-DAG `D_u` rooted at `u` in `B : DecDNNF n`. -/
def reachNodes {n : Nat} (B : DecDNNF n) (u : Nat) : Finset Nat :=
  (decDNNFReachRun [] B.nodes).getD u ∅

/-- Set of `.conj` gate indices reachable in the sub-DAG `D_u` rooted at `u`. -/
def subAndNodes {n : Nat} (B : DecDNNF n) (u : Nat) : Finset Nat :=
  (reachNodes B u).filter fun j => decDNNFNodeIsConj (B.nodes.getD j .falseSink)

/-- Count `M_u` of `.conj` gates in the sub-DAG `D_u` rooted at `u`. -/
def andCountAt {n : Nat} (B : DecDNNF n) (u : Nat) : Nat :=
  (subAndNodes B u).card

private theorem decDNNFReachRun_length {n : Nat} (prev : List (Finset Nat))
    (ns : List (DecDNNFNode n)) :
    (decDNNFReachRun prev ns).length = prev.length + ns.length := by
  induction ns generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [decDNNFReachRun]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem decDNNFReachRun_getElem?_prefix {n : Nat} (prev : List (Finset Nat))
    (ns : List (DecDNNFNode n)) {i : Nat} (hi : i < prev.length) :
    let res := decDNNFReachRun prev ns
    res[i]? = prev[i]? := by
  induction ns generalizing prev with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (prev ++ [decDNNFNodeReach prev prev.length nd]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [decDNNFReachRun] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem decDNNFReachRun_append {n : Nat} (prev : List (Finset Nat))
    (ns₁ ns₂ : List (DecDNNFNode n)) :
    decDNNFReachRun prev (ns₁ ++ ns₂) = decDNNFReachRun (decDNNFReachRun prev ns₁) ns₂ := by
  induction ns₁ generalizing prev with
  | nil => rfl
  | cons nd ns ih => exact ih _

private theorem decDNNFReachRun_getD_step {n : Nat} (nodes : List (DecDNNFNode n))
    {i : Nat} (hi : i < nodes.length) :
    (decDNNFReachRun [] nodes).getD i ∅ =
      decDNNFNodeReach (decDNNFReachRun [] (nodes.take i)) i (nodes.getD i .falseSink) ∧
    (decDNNFReachRun [] (nodes.take i)).length = i ∧
    ∀ j < i, (decDNNFReachRun [] (nodes.take i)).getD j ∅ =
      (decDNNFReachRun [] nodes).getD j ∅ := by
  have hsplit : nodes = nodes.take i ++ (nodes.getD i .falseSink :: nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i nodes).symm
    have hdrop : nodes.drop i = nodes[i] :: nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : nodes.getD i .falseSink = nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  have htake_len : (nodes.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hpre_len : (decDNNFReachRun [] (nodes.take i)).length = i := by
    rw [decDNNFReachRun_length, List.length_nil, Nat.zero_add, htake_len]
  refine ⟨?_, hpre_len, fun j hj => ?_⟩
  · conv_lhs => rw [hsplit]
    rw [decDNNFReachRun_append, show decDNNFReachRun (decDNNFReachRun [] (nodes.take i))
        (nodes.getD i .falseSink :: nodes.drop (i + 1)) =
      decDNNFReachRun (decDNNFReachRun [] (nodes.take i) ++
        [decDNNFNodeReach (decDNNFReachRun [] (nodes.take i))
          (decDNNFReachRun [] (nodes.take i)).length (nodes.getD i .falseSink)])
        (nodes.drop (i + 1)) from rfl]
    rw [hpre_len, List.getD_eq_getElem?_getD]
    have hlt1 : i < (decDNNFReachRun [] (nodes.take i) ++
        [decDNNFNodeReach (decDNNFReachRun [] (nodes.take i)) i
          (nodes.getD i .falseSink)]).length := by
      rw [List.length_append, List.length_singleton, hpre_len]; exact Nat.lt_succ_self i
    rw [decDNNFReachRun_getElem?_prefix _ (nodes.drop (i + 1)) hlt1,
      List.getElem?_append_right (Nat.le_of_eq hpre_len), hpre_len, Nat.sub_self,
      List.getElem?_cons_zero]
    rfl
  · conv_rhs => rw [hsplit]
    rw [decDNNFReachRun_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      decDNNFReachRun_getElem?_prefix _ (nodes.getD i .falseSink :: nodes.drop (i + 1))
        (hpre_len.symm ▸ hj)]

/-- Exact recursive expansion of `reachNodes B i` at a valid node index `i < B.nodes.length`. -/
theorem reachNodes_step {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true)
    {i : Nat} (hi : i < B.nodes.length) :
    reachNodes B i =
      match B.nodes.getD i .falseSink with
      | .falseSink => {i}
      | .trueSink => {i}
      | .branch _ lo hi_c => insert i (reachNodes B lo ∪ reachNodes B hi_c)
      | .conj c₀ c₁ => insert i (reachNodes B c₀ ∪ reachNodes B c₁) := by
  obtain ⟨hstep, _, hpre_get⟩ := decDNNFReachRun_getD_step B.nodes hi
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 i hi
  dsimp only [reachNodes]
  rw [hstep]
  rcases hnd : B.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
  · rfl
  · rfl
  · rw [hnd] at ha
    dsimp only [decDNNFNodeReach]
    rw [hpre_get lo ha.1, hpre_get hi_c ha.2.1]
  · rw [hnd] at ha
    dsimp only [decDNNFNodeReach]
    rw [hpre_get c₀ ha.1, hpre_get c₁ ha.2.1]

/-- Every valid node belongs to its own sub-DAG `reachNodes B i`. -/
theorem mem_reachNodes_self {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true)
    {i : Nat} (hi : i < B.nodes.length) : i ∈ reachNodes B i := by
  rw [reachNodes_step hwf hi]
  cases B.nodes.getD i .falseSink <;> simp

/-- Topological monotonicity: every node reachable in `D_i` has index `≤ i`. -/
theorem le_of_mem_reachNodes {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true) :
    ∀ {i : Nat}, i < B.nodes.length → ∀ {j : Nat}, j ∈ reachNodes B i → j ≤ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi j hj
      rw [reachNodes_step hwf hi] at hj
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 i hi
      rcases hnd : B.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
      · rw [hnd] at hj; simp only [Finset.mem_singleton] at hj; omega
      · rw [hnd] at hj; simp only [Finset.mem_singleton] at hj; omega
      · rw [hnd] at hj ha
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact le_rfl
        · rcases Finset.mem_union.mp hmem with hlo | hhi
          · exact le_trans (ih lo ha.1 (lt_trans ha.1 hi) hlo) (Nat.le_of_lt ha.1)
          · exact le_trans (ih hi_c ha.2.1 (lt_trans ha.2.1 hi) hhi) (Nat.le_of_lt ha.2.1)
      · rw [hnd] at hj ha
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact le_rfl
        · rcases Finset.mem_union.mp hmem with hc0 | hc1
          · exact le_trans (ih c₀ ha.1 (lt_trans ha.1 hi) hc0) (Nat.le_of_lt ha.1)
          · exact le_trans (ih c₁ ha.2.1 (lt_trans ha.2.1 hi) hc1) (Nat.le_of_lt ha.2.1)

/-- Transitivity of sub-DAG reachability: `j ∈ reachNodes B i → reachNodes B j ⊆ reachNodes B i`. -/
theorem reachNodes_subset_of_mem {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true) :
    ∀ {i : Nat}, i < B.nodes.length → ∀ {j : Nat}, j ∈ reachNodes B i →
      reachNodes B j ⊆ reachNodes B i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi j hj
      have hr := reachNodes_step hwf hi
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 i hi
      rcases hnd : B.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
      · rw [hr, hnd] at hj; simp only [Finset.mem_singleton] at hj; subst hj; exact Finset.Subset.refl _
      · rw [hr, hnd] at hj; simp only [Finset.mem_singleton] at hj; subst hj; exact Finset.Subset.refl _
      · rw [hr, hnd] at hj
        rw [hnd] at ha
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact Finset.Subset.refl _
        · rcases Finset.mem_union.mp hmem with hlo | hhi
          · have hsub := ih lo ha.1 (lt_trans ha.1 hi) hlo
            exact fun k hk => by
              rw [hr, hnd]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hsub hk))
          · have hsub := ih hi_c ha.2.1 (lt_trans ha.2.1 hi) hhi
            exact fun k hk => by
              rw [hr, hnd]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hsub hk))
      · rw [hr, hnd] at hj
        rw [hnd] at ha
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact Finset.Subset.refl _
        · rcases Finset.mem_union.mp hmem with hc0 | hc1
          · have hsub := ih c₀ ha.1 (lt_trans ha.1 hi) hc0
            exact fun k hk => by
              rw [hr, hnd]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hsub hk))
          · have hsub := ih c₁ ha.2.1 (lt_trans ha.2.1 hi) hc1
            exact fun k hk => by
              rw [hr, hnd]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hsub hk))

/-- Every node reachable in `D_i` has variable support contained in `varsAt B i`. -/
theorem varsAt_subset_of_mem_reachNodes {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) :
    ∀ {i : Nat}, i < B.nodes.length → ∀ {j : Nat}, j ∈ reachNodes B i →
      varsAt B j ⊆ varsAt B i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi j hj
      have hr := reachNodes_step hwf hi
      have hv := varsAt_step hwf hi
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 i hi
      rcases hnd : B.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
      · rw [hr, hnd] at hj; simp only [Finset.mem_singleton] at hj; subst hj; exact Finset.Subset.refl _
      · rw [hr, hnd] at hj; simp only [Finset.mem_singleton] at hj; subst hj; exact Finset.Subset.refl _
      · rw [hr, hnd] at hj; rw [hnd] at ha hv
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact Finset.Subset.refl _
        · rcases Finset.mem_union.mp hmem with hlo | hhi
          · exact fun x hx => by
              rw [hv]
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (ih lo ha.1 (lt_trans ha.1 hi) hlo hx))
          · exact fun x hx => by
              rw [hv]
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (ih hi_c ha.2.1 (lt_trans ha.2.1 hi) hhi hx))
      · rw [hr, hnd] at hj; rw [hnd] at ha hv
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact Finset.Subset.refl _
        · rcases Finset.mem_union.mp hmem with hc0 | hc1
          · exact fun x hx => by
              rw [hv]
              exact Finset.mem_union_left _ (ih c₀ ha.1 (lt_trans ha.1 hi) hc0 hx)
          · exact fun x hx => by
              rw [hv]
              exact Finset.mem_union_right _ (ih c₁ ha.2.1 (lt_trans ha.2.1 hi) hc1 hx)

/-- Every valid sub-DAG `D_i` contains at least one non-`.conj` node. -/
theorem exists_nonConj_in_reachNodes {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) :
    ∀ {i : Nat}, i < B.nodes.length →
      ∃ w ∈ reachNodes B i, w < B.nodes.length ∧
        decDNNFNodeIsConj (B.nodes.getD w .falseSink) = false := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      have hr := reachNodes_step hwf hi
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 i hi
      rcases hnd : B.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
      · exact ⟨i, mem_reachNodes_self hwf hi, hi, by rw [hnd]; rfl⟩
      · exact ⟨i, mem_reachNodes_self hwf hi, hi, by rw [hnd]; rfl⟩
      · exact ⟨i, mem_reachNodes_self hwf hi, hi, by rw [hnd]; rfl⟩
      · rw [hnd] at ha
        obtain ⟨w, hw_r, hw_lt, hw_nc⟩ := ih c₀ ha.1 (lt_trans ha.1 hi)
        refine ⟨w, ?_, hw_lt, hw_nc⟩
        rw [hr, hnd]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw_r)

/-- Every sub-DAG `D_i` has `M_i + 1 ≤ |reachNodes B i|`. -/
theorem andCountAt_add_one_le_reachNodes {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) {i : Nat} (hi : i < B.nodes.length) :
    andCountAt B i + 1 ≤ (reachNodes B i).card := by
  obtain ⟨w, hw_r, _, hw_nc⟩ := exists_nonConj_in_reachNodes hwf hi
  have hw_not_mem : w ∉ subAndNodes B i := by
    simp only [subAndNodes, Finset.mem_filter, hw_nc]
    intro h; cases h.2
  have hsub : subAndNodes B i ⊆ (reachNodes B i).erase w := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨fun h => hw_not_mem (h ▸ hj), hj'.1⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hw_r] at hle
  have hpos : 0 < (reachNodes B i).card := Finset.card_pos.mpr ⟨w, hw_r⟩
  dsimp only [andCountAt]
  omega

/-- Every node reachable from `i < B.nodes.length` lies in `Finset.range B.nodes.length`. -/
theorem reachNodes_subset_range {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) {i : Nat} (hi : i < B.nodes.length) :
    reachNodes B i ⊆ Finset.range B.nodes.length := fun _ hj =>
  Finset.mem_range.mpr (lt_of_le_of_lt (le_of_mem_reachNodes hwf hi hj) hi)

/-- Total non-triviality bound: `M_{root} + 1 ≤ B.size`. -/
theorem andCountAt_root_add_one_le_size {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) :
    andCountAt B B.root + 1 ≤ B.size := by
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  have h1 := andCountAt_add_one_le_reachNodes hwf hroot
  have h2 := Finset.card_le_card (reachNodes_subset_range hwf hroot)
  rw [Finset.card_range] at h2
  exact le_trans h1 h2

private theorem card_range_filter_getD {α : Type} (xs : List α) (d : α) (p : α → Bool) :
    ((Finset.range xs.length).filter fun j => p (xs.getD j d)).card =
      (xs.filter p).length := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
      rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
      have heq_pre : ∀ j ∈ Finset.range xs.length,
          (xs ++ [x]).getD j d = xs.getD j d := by
        intro j hj
        have hj' : j < xs.length := Finset.mem_range.mp hj
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
      have hfilt_eq :
          (Finset.range xs.length).filter (fun j => p ((xs ++ [x]).getD j d)) =
          (Finset.range xs.length).filter (fun j => p (xs.getD j d)) := by
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hj, hp⟩; exact ⟨hj, by rwa [heq_pre j hj] at hp⟩
        · rintro ⟨hj, hp⟩; exact ⟨hj, by rwa [heq_pre j hj]⟩
      have hlast : (xs ++ [x]).getD xs.length d = x := by
        simp [List.getD_eq_getElem?_getD]
      have hnot : xs.length ∉ (Finset.range xs.length).filter
          (fun j => p ((xs ++ [x]).getD j d)) := by
        simp [Finset.mem_filter, Finset.mem_range]
      rw [List.filter_append]
      cases hpx : p x
      · rw [hlast, hpx]
        simp only [Bool.false_eq_true, ↓reduceIte, hfilt_eq, ih, List.filter_cons, hpx,
          List.length_append, List.filter_nil, List.length_nil, Nat.add_zero]
      · have hnot' : xs.length ∉ (Finset.range xs.length).filter (fun j => p (xs.getD j d)) := by
          rw [← hfilt_eq]; exact hnot
        rw [hlast, hpx]
        simp only [↓reduceIte, hfilt_eq, Finset.card_insert_of_notMem hnot', ih,
          List.filter_cons, hpx, List.length_append, List.filter_nil, List.length_cons,
          List.length_nil, Nat.zero_add]

/-- Sub-DAG AND-gate count `M_u` never exceeds total `B.conjCount`. -/
theorem andCountAt_le_conjCount {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) {u : Nat} (hu : u < B.nodes.length) :
    andCountAt B u ≤ B.conjCount := by
  have hsub : subAndNodes B u ⊆
      (Finset.range B.nodes.length).filter fun j =>
        decDNNFNodeIsConj (B.nodes.getD j .falseSink) := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨reachNodes_subset_range hwf hu hj'.1, hj'.2⟩
  have hle := Finset.card_le_card hsub
  rw [card_range_filter_getD] at hle
  exact hle

/-- Monotonicity of `M_u` along sub-DAG reachability: `v ∈ reachNodes B u → M_v ≤ M_u`. -/
theorem andCountAt_le_of_mem_reachNodes {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) {u : Nat} (hu : u < B.nodes.length)
    {v : Nat} (hv : v ∈ reachNodes B u) :
    andCountAt B v ≤ andCountAt B u := by
  have hsub : subAndNodes B v ⊆ subAndNodes B u :=
    Finset.filter_subset_filter _ (reachNodes_subset_of_mem hwf hu hv)
  exact Finset.card_le_card hsub

/-- Constructive sub-DAG DAG-weight `wt D u`, strictly positive and strictly decreasing along
every edge (used for global topological ranking of the compression state space). -/
def nodeWeight {n : Nat} (B : DecDNNF n) : Nat → Nat
  | u =>
      if _ : u < B.nodes.length then
        match B.nodes.getD u .falseSink with
        | .falseSink => 1
        | .trueSink => 1
        | .branch _ lo hi =>
            if _ : lo < u ∧ hi < u then 1 + max (nodeWeight B lo) (nodeWeight B hi) else 1
        | .conj c₀ c₁ =>
            if _ : c₀ < u ∧ c₁ < u then 1 + nodeWeight B c₀ + nodeWeight B c₁ else 1
      else 1
termination_by u => u

/-- Single-step unfolding equation for `nodeWeight B u` on a `WellFormedDecDNNF`. -/
theorem nodeWeight_step {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true)
    {u : Nat} (hu : u < B.nodes.length) :
    nodeWeight B u =
      match B.nodes.getD u .falseSink with
      | .falseSink => 1
      | .trueSink => 1
      | .branch _ lo hi => 1 + max (nodeWeight B lo) (nodeWeight B hi)
      | .conj c₀ c₁ => 1 + nodeWeight B c₀ + nodeWeight B c₁ := by
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
  conv_lhs => unfold nodeWeight
  simp only [hu, ↓reduceDIte]
  rcases hnd : B.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨c₀, c₁⟩
  · rfl
  · rfl
  · rw [hnd] at ha; simp only [ha.1, ha.2.1, and_self, ↓reduceDIte]
  · rw [hnd] at ha; simp only [ha.1, ha.2.1, and_self, ↓reduceDIte]

/-- Every node weight is strictly positive (`1 ≤ nodeWeight B u`). -/
theorem one_le_nodeWeight {n : Nat} (B : DecDNNF n) (u : Nat) : 1 ≤ nodeWeight B u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
      rw [nodeWeight]
      split_ifs with hu
      · cases hnd : B.nodes.getD u .falseSink with
        | falseSink => exact le_rfl
        | trueSink => exact le_rfl
        | branch _ lo hi =>
            dsimp only
            split_ifs with hlt
            · have := ih lo hlt.1; omega
            · exact le_rfl
        | conj c₀ c₁ =>
            dsimp only
            split_ifs with hlt
            · have h0 := ih c₀ hlt.1; have h1 := ih c₁ hlt.2; omega
            · exact le_rfl
      · exact le_rfl

/-! ## Section 2: `[BLRS13-E2]` Variable-Free AND-Child Normalization & Ladder Refutation -/

/-- Decidable check forbidding variable-free `.conj` children (`[BLRS13-E2]`). -/
def NoVarFreeConjChild {n : Nat} (B : DecDNNF n) : Bool :=
  (List.range B.nodes.length).all fun i =>
    match B.nodes.getD i .falseSink with
    | .conj c₀ c₁ => decide (0 < (varsAt B c₀).card) && decide (0 < (varsAt B c₁).card)
    | _ => true

/-- Characterization of `NoVarFreeConjChild B = true` at every valid `.conj` node. -/
theorem noVarFreeConjChild_iff {n : Nat} {B : DecDNNF n} :
    NoVarFreeConjChild B = true ↔
      ∀ i : Nat, i < B.nodes.length →
        match B.nodes.getD i .falseSink with
        | .conj c₀ c₁ => (varsAt B c₀).Nonempty ∧ (varsAt B c₁).Nonempty
        | _ => True := by
  dsimp only [NoVarFreeConjChild]
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have h1 := h i (List.mem_range.mpr hi)
    cases hnd : B.nodes.getD i .falseSink with
    | falseSink => trivial
    | trueSink => trivial
    | branch _ _ _ => trivial
    | conj c₀ c₁ =>
        rw [hnd] at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.card_pos] at h1
        exact h1
  · intro h i hi
    have hi' := List.mem_range.mp hi
    have h1 := h i hi'
    cases hnd : B.nodes.getD i .falseSink with
    | falseSink => rfl
    | trueSink => rfl
    | branch _ _ _ => rfl
    | conj c₀ c₁ =>
        rw [hnd] at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.card_pos]
        exact h1

/-- Single-node normalization eliminating variable-free `.conj` children in place without
changing topological indices or increasing node count or `.conj` count. -/
def normalizeNodeStep {n : Nat} (prevNodes : List (DecDNNFNode n))
    (prevVars : List (Finset (Fin n))) (prevEvalF : List Bool) :
    DecDNNFNode n → DecDNNFNode n
  | .falseSink => .falseSink
  | .trueSink => .trueSink
  | .branch v lo hi => .branch v lo hi
  | .conj c₀ c₁ =>
      if _ : c₀ < prevNodes.length ∧ c₁ < prevNodes.length then
        if 0 < (prevVars.getD c₀ ∅).card && 0 < (prevVars.getD c₁ ∅).card then
          .conj c₀ c₁
        else if (prevVars.getD c₀ ∅).card = 0 then
          if prevEvalF.getD c₀ false then prevNodes.getD c₁ .falseSink else .falseSink
        else
          if prevEvalF.getD c₁ false then prevNodes.getD c₀ .falseSink else .falseSink
      else .falseSink

/-- Sequential accumulator pass for `normalizeDecDNNF`. -/
def normalizeNodesAcc {n : Nat} :
    List (DecDNNFNode n) → List (Finset (Fin n)) → List Bool →
      List (DecDNNFNode n) → List (DecDNNFNode n)
  | prevNodes, _, _, [] => prevNodes
  | prevNodes, prevVars, prevEvalF, nd :: rest =>
      let nd' := normalizeNodeStep prevNodes prevVars prevEvalF nd
      normalizeNodesAcc (prevNodes ++ [nd'])
        (prevVars ++ [decDNNFNodeVars prevVars nd'])
        (prevEvalF ++ [nd'.evalStep (fun _ => false) prevEvalF])
        rest

/-- Linear-time normalization eliminating `[BLRS13-E2]` variable-free `.conj` children on any
`WellFormedDecDNNF`. -/
def normalizeDecDNNF {n : Nat} (B : DecDNNF n) : DecDNNF n :=
  { nodes := normalizeNodesAcc [] [] [] B.nodes, root := B.root }

private structure NormAccInv {n : Nat} (B : DecDNNF n)
    (prevNodes : List (DecDNNFNode n)) (prevVars : List (Finset (Fin n)))
    (prevEvalF : List Bool) : Prop where
  len_le : prevNodes.length ≤ B.nodes.length
  vars_eq : prevVars = decDNNFVarsRun [] prevNodes
  evalF_eq : prevEvalF = evalDecDNNFNodes (fun _ => false) prevNodes []
  valid : decDNNFNodesValid [] prevNodes = true
  no_vf : ∀ j < prevNodes.length,
    match prevNodes.getD j .falseSink with
    | .conj a b =>
        0 < ((decDNNFVarsRun [] prevNodes).getD a ∅).card ∧
        0 < ((decDNNFVarsRun [] prevNodes).getD b ∅).card
    | _ => True
  vars_sub : ∀ j < prevNodes.length, (decDNNFVarsRun [] prevNodes).getD j ∅ ⊆ varsAt B j
  eval_eq : ∀ j < prevNodes.length, ∀ x : Assignment n,
    (evalDecDNNFNodes x prevNodes []).getD j false = evalAt B j x
  conj_le : (prevNodes.filter decDNNFNodeIsConj).length ≤
    ((B.nodes.take prevNodes.length).filter decDNNFNodeIsConj).length

private theorem decDNNFVarsRun_len_nil {n : Nat} (ns : List (DecDNNFNode n)) :
    (decDNNFVarsRun [] ns).length = ns.length := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
      have : decDNNFVarsRun [] (xs ++ [x]) =
          decDNNFVarsRun [] xs ++ [decDNNFNodeVars (decDNNFVarsRun [] xs) x] := by
        clear ih
        suffices h : ∀ p, decDNNFVarsRun p (xs ++ [x]) =
            decDNNFVarsRun p xs ++ [decDNNFNodeVars (decDNNFVarsRun p xs) x] from h []
        intro p
        induction xs generalizing p with
        | nil => rfl
        | cons y ys ihy => exact ihy _
      rw [this, List.length_append, List.length_singleton, List.length_append,
        List.length_singleton, ih]

private theorem decDNNFVarsRun_append_one {n : Nat} (ns : List (DecDNNFNode n))
    (nd : DecDNNFNode n) :
    decDNNFVarsRun [] (ns ++ [nd]) =
      decDNNFVarsRun [] ns ++ [decDNNFNodeVars (decDNNFVarsRun [] ns) nd] := by
  suffices h : ∀ p, decDNNFVarsRun p (ns ++ [nd]) =
      decDNNFVarsRun p ns ++ [decDNNFNodeVars (decDNNFVarsRun p ns) nd] from h []
  intro p
  induction ns generalizing p with
  | nil => rfl
  | cons y ys ih => exact ih _

private theorem decDNNFNodesValid_append_one {n : Nat} (ns : List (DecDNNFNode n))
    (nd : DecDNNFNode n) :
    decDNNFNodesValid [] (ns ++ [nd]) =
      (decDNNFNodesValid [] ns && decDNNFNodeValid (decDNNFVarsRun [] ns) nd) := by
  suffices h : ∀ p pv, pv = decDNNFVarsRun p ns →
      decDNNFNodesValid p (ns ++ [nd]) =
        (decDNNFNodesValid p ns && decDNNFNodeValid pv nd) from
    h [] (decDNNFVarsRun [] ns) rfl
  intro p pv hpv
  induction ns generalizing p pv with
  | nil =>
      subst hpv
      simp [decDNNFNodesValid]
  | cons y ys ih =>
      simp only [List.cons_append, decDNNFNodesValid, Bool.and_assoc]
      congr 1
      apply ih
      simpa [decDNNFVarsRun] using hpv

private theorem evalDecDNNFNodes_append_one {n : Nat} (x : Assignment n)
    (ns : List (DecDNNFNode n)) (nd : DecDNNFNode n) :
    evalDecDNNFNodes x (ns ++ [nd]) [] =
      evalDecDNNFNodes x ns [] ++ [nd.evalStep x (evalDecDNNFNodes x ns [])] := by
  dsimp only [evalDecDNNFNodes]
  rw [List.foldl_append]
  rfl

private theorem evalDecDNNFNodes_len_nil {n : Nat} (x : Assignment n)
    (ns : List (DecDNNFNode n)) :
    (evalDecDNNFNodes x ns []).length = ns.length := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs y ih =>
      rw [evalDecDNNFNodes_append_one, List.length_append, List.length_singleton,
        List.length_append, List.length_singleton, ih]

private theorem evalDecDNNFNodes_getD_lt {n : Nat} (x : Assignment n)
    (ns : List (DecDNNFNode n)) (nd : DecDNNFNode n) {j : Nat} (hj : j < ns.length) :
    (evalDecDNNFNodes x (ns ++ [nd]) []).getD j false =
      (evalDecDNNFNodes x ns []).getD j false := by
  rw [evalDecDNNFNodes_append_one]
  have hlen : j < (evalDecDNNFNodes x ns []).length := by
    rw [evalDecDNNFNodes_len_nil]; exact hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

private theorem evalDecDNNFNodes_getD_last {n : Nat} (x : Assignment n)
    (ns : List (DecDNNFNode n)) (nd : DecDNNFNode n) :
    (evalDecDNNFNodes x (ns ++ [nd]) []).getD ns.length false =
      nd.evalStep x (evalDecDNNFNodes x ns []) := by
  rw [evalDecDNNFNodes_append_one]
  have hlen : (evalDecDNNFNodes x ns []).length = ns.length := evalDecDNNFNodes_len_nil x ns
  simp [List.getD_eq_getElem?_getD, hlen]

private theorem decDNNFVarsRun_getD_lt {n : Nat} (ns : List (DecDNNFNode n))
    (nd : DecDNNFNode n) {j : Nat} (hj : j < ns.length) :
    (decDNNFVarsRun [] (ns ++ [nd])).getD j ∅ =
      (decDNNFVarsRun [] ns).getD j ∅ := by
  rw [decDNNFVarsRun_append_one]
  have hlen : j < (decDNNFVarsRun [] ns).length := by
    rw [decDNNFVarsRun_len_nil]; exact hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

private theorem decDNNFVarsRun_getD_last {n : Nat} (ns : List (DecDNNFNode n))
    (nd : DecDNNFNode n) :
    (decDNNFVarsRun [] (ns ++ [nd])).getD ns.length ∅ =
      decDNNFNodeVars (decDNNFVarsRun [] ns) nd := by
  rw [decDNNFVarsRun_append_one]
  have hlen : (decDNNFVarsRun [] ns).length = ns.length := decDNNFVarsRun_len_nil ns
  simp [List.getD_eq_getElem?_getD, hlen]

private theorem evalAt_const_of_vars_empty {n : Nat} {ns : List (DecDNNFNode n)}
    (hvalid : decDNNFNodesValid [] ns = true) {c : Nat} (hc : c < ns.length)
    (hempty : ((decDNNFVarsRun [] ns).getD c ∅).card = 0) (x : Assignment n) :
    (evalDecDNNFNodes x ns []).getD c false =
      (evalDecDNNFNodes (fun _ => false) ns []).getD c false := by
  let B' : DecDNNF n := { nodes := ns, root := c }
  have hwf' : WellFormedDecDNNF B' = true := by
    dsimp only [WellFormedDecDNNF, B']
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc, hvalid⟩
  have hv_empty : varsAt B' c = ∅ := Finset.card_eq_zero.mp hempty
  exact evalAt_depends_only_on_varsAt hwf' c hc x (fun _ => false)
    fun v hv => by rw [hv_empty] at hv; cases hv

private theorem normAccInv_step {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true)
    {prevNodes : List (DecDNNFNode n)} {prevVars : List (Finset (Fin n))}
    {prevEvalF : List Bool} {nd : DecDNNFNode n} {rest : List (DecDNNFNode n)}
    (hinv : NormAccInv B prevNodes prevVars prevEvalF)
    (hdrop : B.nodes.drop prevNodes.length = nd :: rest) :
    let nd' := normalizeNodeStep prevNodes prevVars prevEvalF nd
    NormAccInv B (prevNodes ++ [nd'])
      (prevVars ++ [decDNNFNodeVars prevVars nd'])
      (prevEvalF ++ [nd'.evalStep (fun _ => false) prevEvalF]) := by
  intro nd'
  let k := prevNodes.length
  have hk_lt : k < B.nodes.length := by
    by_contra hge
    have hge' : B.nodes.length ≤ k := Nat.le_of_not_lt hge
    have hnil : B.nodes.drop k = [] := List.drop_of_length_le hge'
    rw [hdrop] at hnil; cases hnil
  have hnd_eq : B.nodes.getD k .falseSink = nd := by
    have hget : B.nodes[k]'hk_lt = nd := by
      have hd := List.drop_eq_getElem_cons hk_lt
      rw [hdrop] at hd
      exact (List.cons.inj hd).1.symm
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, hget]
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 k hk_lt
  rw [hnd_eq] at ha
  have hlen_next : (prevNodes ++ [nd']).length = k + 1 := by
    rw [List.length_append, List.length_singleton]
  have hv_pref_len : prevVars.length = k := by
    rw [hinv.vars_eq, decDNNFVarsRun_len_nil]
  have hef_pref_len : prevEvalF.length = k := by
    rw [hinv.evalF_eq, evalDecDNNFNodes_len_nil]
  have hvars_eq_next :
      prevVars ++ [decDNNFNodeVars prevVars nd'] = decDNNFVarsRun [] (prevNodes ++ [nd']) := by
    rw [hinv.vars_eq, decDNNFVarsRun_append_one]
  have hevalF_eq_next :
      prevEvalF ++ [nd'.evalStep (fun _ => false) prevEvalF] =
        evalDecDNNFNodes (fun _ => false) (prevNodes ++ [nd']) [] := by
    rw [hinv.evalF_eq, evalDecDNNFNodes_append_one]
  have hcopy_props : ∀ c : Nat, c < k →
      decDNNFNodeValid prevVars (prevNodes.getD c .falseSink) = true ∧
      (∀ a b : Nat, prevNodes.getD c .falseSink = .conj a b →
        0 < ((decDNNFVarsRun [] (prevNodes ++ [nd'])).getD a ∅).card ∧
        0 < ((decDNNFVarsRun [] (prevNodes ++ [nd'])).getD b ∅).card) ∧
      decDNNFNodeVars prevVars (prevNodes.getD c .falseSink) = prevVars.getD c ∅ ∧
      (∀ x : Assignment n, (prevNodes.getD c .falseSink).evalStep x (evalDecDNNFNodes x prevNodes []) =
        (evalDecDNNFNodes x prevNodes []).getD c false) := by
    intro c hc
    let B' : DecDNNF n := { nodes := prevNodes, root := c }
    have hwf' : WellFormedDecDNNF B' = true := by
      dsimp only [WellFormedDecDNNF, B']
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc, hinv.valid⟩
    have ha' := (wellFormedDecDNNF_iff.mp hwf').2 c hc
    have hnv' := hinv.no_vf c hc
    have hv_step' := varsAt_step hwf' hc
    have hev_step' : ∀ x, (evalDecDNNFNodes x prevNodes []).getD c false =
        match prevNodes.getD c .falseSink with
        | .falseSink => false
        | .trueSink => true
        | .branch v lo hi =>
            if x v then (evalDecDNNFNodes x prevNodes []).getD hi false
            else (evalDecDNNFNodes x prevNodes []).getD lo false
        | .conj a b =>
            (evalDecDNNFNodes x prevNodes []).getD a false &&
            (evalDecDNNFNodes x prevNodes []).getD b false :=
      fun x => evalAt_step x hwf' hc
    refine ⟨?_, ?_, ?_, fun x => ?_⟩
    · rw [hinv.vars_eq]
      rcases hndc : prevNodes.getD c .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨a, b⟩
      · rfl
      · rfl
      · rw [hndc] at ha'
        simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, decDNNFVarsRun_len_nil]
        exact ⟨⟨⟨lt_trans ha'.1 hc, lt_trans ha'.2.1 hc⟩, ha'.2.2.1⟩, ha'.2.2.2⟩
      · rw [hndc] at ha'
        simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, decDNNFVarsRun_len_nil]
        exact ⟨⟨lt_trans ha'.1 hc, lt_trans ha'.2.1 hc⟩,
          Finset.disjoint_iff_inter_eq_empty.mp ha'.2.2⟩
    · intro a b hab
      rw [hab] at ha' hnv'
      rw [decDNNFVarsRun_getD_lt prevNodes nd' (lt_trans ha'.1 hc),
        decDNNFVarsRun_getD_lt prevNodes nd' (lt_trans ha'.2.1 hc)]
      exact hnv'
    · rw [hinv.vars_eq]
      rcases hndc : prevNodes.getD c .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨a, b⟩
      · rw [hndc] at hv_step'; exact hv_step'.symm
      · rw [hndc] at hv_step'; exact hv_step'.symm
      · rw [hndc] at hv_step'; exact hv_step'.symm
      · rw [hndc] at hv_step'; exact hv_step'.symm
    · have hs := hev_step' x
      rcases hndc : prevNodes.getD c .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨a, b⟩
      · rw [hndc] at hs; exact hs.symm
      · rw [hndc] at hs; exact hs.symm
      · rw [hndc] at hs; exact hs.symm
      · rw [hndc] at hs; exact hs.symm
  have htake_succ : B.nodes.take (k + 1) = B.nodes.take k ++ [nd] := by
    have htk : ∀ {α : Type} (xs : List α) (m : Nat) (hm : m < xs.length),
        xs.take (m + 1) = xs.take m ++ [xs[m]] := by
      intro α xs; induction xs with
      | nil => intro m hm; cases hm
      | cons y ys ihy =>
          intro m hm; cases m with
          | zero => rfl
          | succ m' =>
              simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
              congr 1; exact ihy m' (Nat.lt_of_succ_lt_succ hm)
    have hget : B.nodes[k]'hk_lt = nd := by
      have hd := List.drop_eq_getElem_cons hk_lt
      rw [hdrop] at hd
      exact (List.cons.inj hd).1.symm
    simpa [hget] using htk B.nodes k hk_lt
  have hvalid_next : decDNNFNodeValid prevVars nd' = true →
      decDNNFNodesValid [] (prevNodes ++ [nd']) = true := fun hstep => by
    rw [decDNNFNodesValid_append_one, hinv.valid, Bool.true_and, ← hinv.vars_eq, hstep]
  have hno_vf_of : (∀ a b : Nat, nd' = .conj a b →
      0 < ((decDNNFVarsRun [] (prevNodes ++ [nd'])).getD a ∅).card ∧
      0 < ((decDNNFVarsRun [] (prevNodes ++ [nd'])).getD b ∅).card) →
      ∀ j < (prevNodes ++ [nd']).length,
        match (prevNodes ++ [nd']).getD j .falseSink with
        | .conj a b =>
            0 < ((decDNNFVarsRun [] (prevNodes ++ [nd'])).getD a ∅).card ∧
            0 < ((decDNNFVarsRun [] (prevNodes ++ [nd'])).getD b ∅).card
        | _ => True := fun hlast j hj => by
    rw [hlen_next] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | rfl
    · have hget_j : (prevNodes ++ [nd']).getD j .falseSink = prevNodes.getD j .falseSink := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
      rw [hget_j]
      have hnvj := hinv.no_vf j hjlt
      let B' : DecDNNF n := { nodes := prevNodes, root := j }
      have hwf' : WellFormedDecDNNF B' = true := by
        dsimp only [WellFormedDecDNNF, B']; rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hjlt, hinv.valid⟩
      have ha' := (wellFormedDecDNNF_iff.mp hwf').2 j hjlt
      rcases hndj : prevNodes.getD j .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨a, b⟩
      · trivial
      · trivial
      · trivial
      · rw [hndj] at ha' hnvj
        dsimp only
        rw [decDNNFVarsRun_getD_lt prevNodes nd' (lt_trans ha'.1 hjlt),
          decDNNFVarsRun_getD_lt prevNodes nd' (lt_trans ha'.2.1 hjlt)]
        exact hnvj
    · have hget_k : (prevNodes ++ [nd']).getD k .falseSink = nd' := by
        simp [k, List.getD_eq_getElem?_getD]
      rw [hget_k]
      cases hnd'_eq : nd'
      · trivial
      · trivial
      · trivial
      · next a b =>
          dsimp only
          have hh := hlast a b hnd'_eq
          rw [hnd'_eq] at hh
          exact hh
  have hvars_sub_of : decDNNFNodeVars prevVars nd' ⊆ varsAt B k →
      ∀ j < (prevNodes ++ [nd']).length,
        (decDNNFVarsRun [] (prevNodes ++ [nd'])).getD j ∅ ⊆ varsAt B j := fun hlast j hj => by
    rw [hlen_next] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | rfl
    · rw [decDNNFVarsRun_getD_lt prevNodes nd' hjlt]; exact hinv.vars_sub j hjlt
    · rw [decDNNFVarsRun_getD_last, ← hinv.vars_eq]; exact hlast
  have heval_eq_of : (∀ x : Assignment n,
      nd'.evalStep x (evalDecDNNFNodes x prevNodes []) = evalAt B k x) →
      ∀ j < (prevNodes ++ [nd']).length, ∀ x : Assignment n,
        (evalDecDNNFNodes x (prevNodes ++ [nd']) []).getD j false = evalAt B j x := by
    intro hlast j hj x
    rw [hlen_next] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | rfl
    · rw [evalDecDNNFNodes_getD_lt x prevNodes nd' hjlt]; exact hinv.eval_eq j hjlt x
    · rw [evalDecDNNFNodes_getD_last x prevNodes nd']; exact hlast x
  have hconj_le_of : (decDNNFNodeIsConj nd' = true → decDNNFNodeIsConj nd = true) →
      ((prevNodes ++ [nd']).filter decDNNFNodeIsConj).length ≤
        ((B.nodes.take (prevNodes ++ [nd']).length).filter decDNNFNodeIsConj).length := by
    intro himp
    rw [hlen_next, htake_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    have hstep_c : ([nd'].filter decDNNFNodeIsConj).length ≤ ([nd].filter decDNNFNodeIsConj).length := by
      cases h1 : decDNNFNodeIsConj nd' with
      | false => simp [h1]
      | true => have h2 := himp h1; simp [h1, h2]
    exact Nat.add_le_add hinv.conj_le hstep_c
  have hlen_le_next : (prevNodes ++ [nd']).length ≤ B.nodes.length := by
    rw [hlen_next]; exact hk_lt
  rcases nd with _ | _ | ⟨v, lo, hi⟩ | ⟨c₀, c₁⟩
  · have hnd' : nd' = .falseSink := rfl
    refine ⟨hlen_le_next, hvars_eq_next, hevalF_eq_next, hvalid_next (by simp only [hnd']; rfl),
      hno_vf_of (fun _ _ h => by rw [hnd'] at h; cases h),
      hvars_sub_of (by simp only [hnd']; exact Finset.empty_subset _),
      heval_eq_of (fun x => by simp only [hnd']; rw [evalAt_step x hwf hk_lt, hnd_eq]; rfl),
      hconj_le_of (fun h => by simp only [hnd'] at h; cases h)⟩
  · have hnd' : nd' = .trueSink := rfl
    refine ⟨hlen_le_next, hvars_eq_next, hevalF_eq_next, hvalid_next (by simp only [hnd']; rfl),
      hno_vf_of (fun _ _ h => by rw [hnd'] at h; cases h),
      hvars_sub_of (by simp only [hnd']; exact Finset.empty_subset _),
      heval_eq_of (fun x => by simp only [hnd']; rw [evalAt_step x hwf hk_lt, hnd_eq]; rfl),
      hconj_le_of (fun h => by simp only [hnd'] at h; cases h)⟩
  · have hnd' : nd' = .branch v lo hi := rfl
    have hstep_v : decDNNFNodeValid prevVars (.branch v lo hi) = true := by
      simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, hv_pref_len]
      have hsub_lo : prevVars.getD lo ∅ ⊆ varsAt B lo := by
        rw [hinv.vars_eq]; exact hinv.vars_sub lo ha.1
      have hsub_hi : prevVars.getD hi ∅ ⊆ varsAt B hi := by
        rw [hinv.vars_eq]; exact hinv.vars_sub hi ha.2.1
      exact ⟨⟨⟨ha.1, ha.2.1⟩, fun hm => ha.2.2.1 (hsub_lo hm)⟩,
        fun hm => ha.2.2.2 (hsub_hi hm)⟩
    have hvars_k : decDNNFNodeVars prevVars (.branch v lo hi) ⊆ varsAt B k := by
      rw [varsAt_step hwf hk_lt, hnd_eq]
      dsimp only [decDNNFNodeVars]
      have hsub_lo : prevVars.getD lo ∅ ⊆ varsAt B lo := by
        rw [hinv.vars_eq]; exact hinv.vars_sub lo ha.1
      have hsub_hi : prevVars.getD hi ∅ ⊆ varsAt B hi := by
        rw [hinv.vars_eq]; exact hinv.vars_sub hi ha.2.1
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hmem
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_union.mp hmem with hl | hh
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hsub_lo hl))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hsub_hi hh))
    have hev_k : ∀ x, DecDNNFNode.evalStep x (evalDecDNNFNodes x prevNodes []) (.branch v lo hi) =
        evalAt B k x := fun x => by
      rw [evalAt_step x hwf hk_lt, hnd_eq]
      dsimp only [DecDNNFNode.evalStep]
      rw [hinv.eval_eq lo ha.1 x, hinv.eval_eq hi ha.2.1 x]
    refine ⟨hlen_le_next, hvars_eq_next, hevalF_eq_next, hvalid_next (by simp only [hnd']; exact hstep_v),
      hno_vf_of (fun _ _ h => by rw [hnd'] at h; cases h),
      hvars_sub_of (by simp only [hnd']; exact hvars_k),
      heval_eq_of (fun x => by simp only [hnd']; exact hev_k x),
      hconj_le_of (fun h => by simp only [hnd'] at h; cases h)⟩
  · have hcc : c₀ < k ∧ c₁ < k := ⟨ha.1, ha.2.1⟩
    by_cases hpos : 0 < (prevVars.getD c₀ ∅).card ∧ 0 < (prevVars.getD c₁ ∅).card
    · have hnd' : nd' = .conj c₀ c₁ := by
        dsimp only [nd', normalizeNodeStep]
        simp only [k, hcc, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, hpos, and_self,
          ↓reduceIte]
      have hstep_v : decDNNFNodeValid prevVars (.conj c₀ c₁) = true := by
        simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, hv_pref_len]
        have hsub0 : prevVars.getD c₀ ∅ ⊆ varsAt B c₀ := by
          rw [hinv.vars_eq]; exact hinv.vars_sub c₀ ha.1
        have hsub1 : prevVars.getD c₁ ∅ ⊆ varsAt B c₁ := by
          rw [hinv.vars_eq]; exact hinv.vars_sub c₁ ha.2.1
        exact ⟨hcc, Finset.disjoint_iff_inter_eq_empty.mp (ha.2.2.mono hsub0 hsub1)⟩
      have hno_vf_k :
          0 < ((decDNNFVarsRun [] (prevNodes ++ [nd'])).getD c₀ ∅).card ∧
          0 < ((decDNNFVarsRun [] (prevNodes ++ [nd'])).getD c₁ ∅).card := by
        rw [decDNNFVarsRun_getD_lt prevNodes nd' ha.1,
          decDNNFVarsRun_getD_lt prevNodes nd' ha.2.1, ← hinv.vars_eq]
        exact hpos
      have hvars_k : decDNNFNodeVars prevVars (.conj c₀ c₁) ⊆ varsAt B k := by
        rw [varsAt_step hwf hk_lt, hnd_eq]
        dsimp only [decDNNFNodeVars]
        have hsub0 : prevVars.getD c₀ ∅ ⊆ varsAt B c₀ := by
          rw [hinv.vars_eq]; exact hinv.vars_sub c₀ ha.1
        have hsub1 : prevVars.getD c₁ ∅ ⊆ varsAt B c₁ := by
          rw [hinv.vars_eq]; exact hinv.vars_sub c₁ ha.2.1
        exact Finset.union_subset_union hsub0 hsub1
      have hev_k : ∀ x, DecDNNFNode.evalStep x (evalDecDNNFNodes x prevNodes []) (.conj c₀ c₁) =
          evalAt B k x := fun x => by
        rw [evalAt_step x hwf hk_lt, hnd_eq]
        dsimp only [DecDNNFNode.evalStep]
        rw [hinv.eval_eq c₀ ha.1 x, hinv.eval_eq c₁ ha.2.1 x]
      refine ⟨hlen_le_next, hvars_eq_next, hevalF_eq_next, hvalid_next (by simp only [hnd']; exact hstep_v),
        hno_vf_of (fun a b h => by rw [hnd'] at h; cases h; exact hno_vf_k),
        hvars_sub_of (by simp only [hnd']; exact hvars_k),
        heval_eq_of (fun x => by simp only [hnd']; exact hev_k x),
        hconj_le_of (fun _ => rfl)⟩
    · by_cases h0 : (prevVars.getD c₀ ∅).card = 0
      · have hpos_b : (0 < (prevVars.getD c₀ ∅).card && 0 < (prevVars.getD c₁ ∅).card) = false := by
          rw [h0]; rfl
        have hc0_const : ∀ x : Assignment n,
            evalAt B c₀ x = prevEvalF.getD c₀ false := fun x => by
          rw [← hinv.eval_eq c₀ ha.1 x, hinv.evalF_eq]
          exact evalAt_const_of_vars_empty hinv.valid ha.1 (hinv.vars_eq ▸ h0) x
        cases hf0 : prevEvalF.getD c₀ false
        · have hnd' : nd' = .falseSink := by
            dsimp only [nd', normalizeNodeStep]
            simp only [show c₀ < prevNodes.length from hcc.1,
              show c₁ < prevNodes.length from hcc.2, and_self, ↓reduceDIte,
              h0, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hf0]
          refine ⟨hlen_le_next, hvars_eq_next, hevalF_eq_next,
            hvalid_next (by simp only [hnd']; rfl),
            hno_vf_of (fun _ _ h => by rw [hnd'] at h; cases h),
            hvars_sub_of (by simp only [hnd']; exact Finset.empty_subset _),
            heval_eq_of (fun x => by
              simp only [hnd']; rw [evalAt_step x hwf hk_lt, hnd_eq]; dsimp only
              rw [hc0_const x, hf0]; rfl),
            hconj_le_of (fun h => by simp only [hnd'] at h; cases h)⟩
        · have hnd' : nd' = prevNodes.getD c₁ .falseSink := by
            dsimp only [nd', normalizeNodeStep]
            simp only [show c₀ < prevNodes.length from hcc.1,
              show c₁ < prevNodes.length from hcc.2, and_self, ↓reduceDIte,
              h0, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hf0]
          obtain ⟨hc_v, hc_nv, hc_vars, hc_ev⟩ := hcopy_props c₁ ha.2.1
          have hvars_k : decDNNFNodeVars prevVars nd' ⊆ varsAt B k := by
            rw [hnd', hc_vars, varsAt_step hwf hk_lt, hnd_eq, hinv.vars_eq]
            dsimp only
            exact Finset.Subset.trans (hinv.vars_sub c₁ ha.2.1) Finset.subset_union_right
          have hev_k : ∀ x, nd'.evalStep x (evalDecDNNFNodes x prevNodes []) = evalAt B k x :=
            fun x => by
              rw [hnd', hc_ev x, hinv.eval_eq c₁ ha.2.1 x, evalAt_step x hwf hk_lt, hnd_eq]
              dsimp only
              rw [hc0_const x, hf0]
              rfl
          refine ⟨hlen_le_next, hvars_eq_next, hevalF_eq_next, hvalid_next (hnd' ▸ hc_v),
            hno_vf_of (fun a b hab => hc_nv a b (hnd'.symm.trans hab)),
            hvars_sub_of hvars_k, heval_eq_of hev_k,
            hconj_le_of (fun _ => rfl)⟩
      · have h1 : (prevVars.getD c₁ ∅).card = 0 := by omega
        have hc1_const : ∀ x : Assignment n,
            evalAt B c₁ x = prevEvalF.getD c₁ false := fun x => by
          rw [← hinv.eval_eq c₁ ha.2.1 x, hinv.evalF_eq]
          exact evalAt_const_of_vars_empty hinv.valid ha.2.1 (hinv.vars_eq ▸ h1) x
        cases hf1 : prevEvalF.getD c₁ false
        · have hnd' : nd' = .falseSink := by
            dsimp only [nd', normalizeNodeStep]
            simp only [show c₀ < prevNodes.length from hcc.1,
              show c₁ < prevNodes.length from hcc.2, and_self, ↓reduceDIte,
              h1, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              h0, hf1]
          refine ⟨hlen_le_next, hvars_eq_next, hevalF_eq_next,
            hvalid_next (by simp only [hnd']; rfl),
            hno_vf_of (fun _ _ h => by rw [hnd'] at h; cases h),
            hvars_sub_of (by simp only [hnd']; exact Finset.empty_subset _),
            heval_eq_of (fun x => by
              simp only [hnd']
              rw [evalAt_step x hwf hk_lt, hnd_eq]; dsimp only
              rw [hc1_const x, hf1, Bool.and_false]; rfl),
            hconj_le_of (fun h => by simp only [hnd'] at h; cases h)⟩
        · have hnd' : nd' = prevNodes.getD c₀ .falseSink := by
            dsimp only [nd', normalizeNodeStep]
            simp only [show c₀ < prevNodes.length from hcc.1,
              show c₁ < prevNodes.length from hcc.2, and_self, ↓reduceDIte,
              h1, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              h0, hf1]
          obtain ⟨hc_v, hc_nv, hc_vars, hc_ev⟩ := hcopy_props c₀ ha.1
          have hvars_k : decDNNFNodeVars prevVars nd' ⊆ varsAt B k := by
            rw [hnd', hc_vars, varsAt_step hwf hk_lt, hnd_eq, hinv.vars_eq]
            dsimp only
            exact Finset.Subset.trans (hinv.vars_sub c₀ ha.1) Finset.subset_union_left
          have hev_k : ∀ x, nd'.evalStep x (evalDecDNNFNodes x prevNodes []) = evalAt B k x :=
            fun x => by
              rw [hnd', hc_ev x, hinv.eval_eq c₀ ha.1 x, evalAt_step x hwf hk_lt, hnd_eq]
              dsimp only
              rw [hc1_const x, hf1, Bool.and_true]
          refine ⟨hlen_le_next, hvars_eq_next, hevalF_eq_next, hvalid_next (hnd' ▸ hc_v),
            hno_vf_of (fun a b hab => hc_nv a b (hnd'.symm.trans hab)),
            hvars_sub_of hvars_k, heval_eq_of hev_k,
            hconj_le_of (fun _ => rfl)⟩

private theorem normalizeNodesAcc_spec {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true)
    (rest : List (DecDNNFNode n))
    (prevNodes : List (DecDNNFNode n)) (prevVars : List (Finset (Fin n))) (prevEvalF : List Bool)
    (hinv : NormAccInv B prevNodes prevVars prevEvalF)
    (hrest : B.nodes.drop prevNodes.length = rest) :
    let res := normalizeNodesAcc prevNodes prevVars prevEvalF rest
    res.length = B.nodes.length ∧
    decDNNFNodesValid [] res = true ∧
    (∀ j < res.length,
      match res.getD j .falseSink with
      | .conj a b =>
          0 < ((decDNNFVarsRun [] res).getD a ∅).card ∧
          0 < ((decDNNFVarsRun [] res).getD b ∅).card
      | _ => True) ∧
    (∀ j < res.length, ∀ x : Assignment n,
      (evalDecDNNFNodes x res []).getD j false = evalAt B j x) ∧
    (res.filter decDNNFNodeIsConj).length ≤ (B.nodes.filter decDNNFNodeIsConj).length := by
  induction rest generalizing prevNodes prevVars prevEvalF with
  | nil =>
      have hlen_eq : prevNodes.length = B.nodes.length := by
        have hdrop_len : (B.nodes.drop prevNodes.length).length = 0 := by rw [hrest]; rfl
        rw [List.length_drop] at hdrop_len
        have := hinv.len_le
        omega
      refine ⟨hlen_eq, hinv.valid, hinv.no_vf, hinv.eval_eq, ?_⟩
      simpa [normalizeNodesAcc, hlen_eq] using hinv.conj_le
  | cons nd rest ih =>
      have hinv' := normAccInv_step hwf hinv hrest
      have hk_lt : prevNodes.length < B.nodes.length := by
        by_contra hge
        have hnil := List.drop_of_length_le (Nat.le_of_not_lt hge)
        rw [hrest] at hnil; cases hnil
      have hdrop' : B.nodes.drop (prevNodes ++ [normalizeNodeStep prevNodes prevVars prevEvalF nd]).length =
          rest := by
        rw [List.length_append, List.length_singleton]
        have hd := List.drop_eq_getElem_cons hk_lt
        rw [hrest] at hd
        exact (List.cons.inj hd).2.symm
      exact ih _ _ _ hinv' hdrop'

/-- Exact specification of `normalizeDecDNNF` (`[BLRS13-E2]` elimination):
preserves well-formedness, eliminates all variable-free `.conj` children, preserves `size`,
never increases `conjCount`, and computes the exact same Boolean function on all assignments. -/
theorem normalizeDecDNNF_spec {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true) :
    WellFormedDecDNNF (normalizeDecDNNF B) = true ∧
    NoVarFreeConjChild (normalizeDecDNNF B) = true ∧
    (normalizeDecDNNF B).size = B.size ∧
    (normalizeDecDNNF B).conjCount ≤ B.conjCount ∧
    ∀ x : Assignment n, evalDecDNNF (normalizeDecDNNF B) x = evalDecDNNF B x := by
  have hinit : NormAccInv B [] [] [] :=
    { len_le := Nat.zero_le _
      vars_eq := rfl
      evalF_eq := rfl
      valid := rfl
      no_vf := fun _ h => by cases h
      vars_sub := fun _ h => by cases h
      eval_eq := fun _ h => by cases h
      conj_le := le_rfl }
  have hres := normalizeNodesAcc_spec hwf B.nodes [] [] [] hinit rfl
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  refine ⟨?_, ?_, hres.1, hres.2.2.2.2, fun x => hres.2.2.2.1 B.root (hres.1.symm ▸ hroot) x⟩
  · dsimp only [WellFormedDecDNNF, normalizeDecDNNF]
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hres.1.symm ▸ hroot, hres.2.1⟩
  · rw [noVarFreeConjChild_iff]
    intro i hi
    have h1 := hres.2.2.1 i hi
    rcases hnd : (normalizeDecDNNF B).nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨a, b⟩
    · trivial
    · trivial
    · trivial
    · dsimp only [normalizeDecDNNF] at hnd
      rw [hnd] at h1
      dsimp only [varsAt, normalizeDecDNNF]
      exact ⟨Finset.card_pos.mp h1.1, Finset.card_pos.mp h1.2⟩

/-! ## Section 3: Light/Heavy Edge Orientation, `M_u` Additivity, & `2^L ≤ M + 1` -/

/-- Light child `v₁` of a `.conj c₀ c₁` gate at node `u` (`M_{v₁} ≤ M_{v₂}`). -/
def lightChildOf {n : Nat} (B : DecDNNF n) (u : Nat) : Nat :=
  match B.nodes.getD u .falseSink with
  | .conj c₀ c₁ => if andCountAt B c₀ ≤ andCountAt B c₁ then c₀ else c₁
  | _ => u

/-- Heavy child `v₂` of a `.conj c₀ c₁` gate at node `u` (`M_{v₁} ≤ M_{v₂}`). -/
def heavyChildOf {n : Nat} (B : DecDNNF n) (u : Nat) : Nat :=
  match B.nodes.getD u .falseSink with
  | .conj c₀ c₁ => if andCountAt B c₀ ≤ andCountAt B c₁ then c₁ else c₀
  | _ => u

/-- Under `WellFormedDecDNNF` and `NoVarFreeConjChild`, the two children of any `.conj` node
share zero `.conj` gates (`Disjoint (subAndNodes B c₀) (subAndNodes B c₁)`). -/
theorem disjoint_subAndNodes_of_conj {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) (hnvf : NoVarFreeConjChild B = true)
    {u : Nat} (hu : u < B.nodes.length) {c₀ c₁ : Nat}
    (hnd : B.nodes.getD u .falseSink = .conj c₀ c₁) :
    Disjoint (subAndNodes B c₀) (subAndNodes B c₁) := by
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
  rw [hnd] at ha
  rw [Finset.disjoint_left]
  intro w hw0 hw1
  have hw0' := Finset.mem_filter.mp hw0
  have hw1' := Finset.mem_filter.mp hw1
  have hw_lt : w < B.nodes.length :=
    lt_of_le_of_lt (le_of_mem_reachNodes hwf (lt_trans ha.1 hu) hw0'.1) (lt_trans ha.1 hu)
  have hw_vars_0 := varsAt_subset_of_mem_reachNodes hwf (lt_trans ha.1 hu) hw0'.1
  have hw_vars_1 := varsAt_subset_of_mem_reachNodes hwf (lt_trans ha.2.1 hu) hw1'.1
  have hw_empty : varsAt B w = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x hx =>
      Finset.disjoint_left.mp ha.2.2 (hw_vars_0 hx) (hw_vars_1 hx)
  have hnv := (noVarFreeConjChild_iff.mp hnvf) w hw_lt
  rcases hwn : B.nodes.getD w .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨a, b⟩
  · have hwc := hw0'.2; rw [hwn] at hwc; cases hwc
  · have hwc := hw0'.2; rw [hwn] at hwc; cases hwc
  · have hwc := hw0'.2; rw [hwn] at hwc; cases hwc
  · rw [hwn] at hnv
    have hsub_a : varsAt B a ⊆ varsAt B w := by
      rw [varsAt_step hwf hw_lt, hwn]; exact Finset.subset_union_left
    obtain ⟨x, hx⟩ := hnv.1
    have hxw : x ∈ varsAt B w := hsub_a hx
    rw [hw_empty] at hxw
    cases hxw

/-- Exact `M_u` additivity (`[BLRS13-E2]`): under `WellFormedDecDNNF` and `NoVarFreeConjChild`,
every `.conj c₀ c₁` gate satisfies `M_u = 1 + M_{c₀} + M_{c₁}`. -/
theorem andCountAt_conj_eq {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) (hnvf : NoVarFreeConjChild B = true)
    {u : Nat} (hu : u < B.nodes.length) {c₀ c₁ : Nat}
    (hnd : B.nodes.getD u .falseSink = .conj c₀ c₁) :
    andCountAt B u = 1 + andCountAt B c₀ + andCountAt B c₁ := by
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
  rw [hnd] at ha
  have hdisj := disjoint_subAndNodes_of_conj hwf hnvf hu hnd
  have hu_not_0 : u ∉ subAndNodes B c₀ := fun hm => by
    have hle := le_of_mem_reachNodes hwf (lt_trans ha.1 hu) (Finset.mem_filter.mp hm).1
    omega
  have hu_not_1 : u ∉ subAndNodes B c₁ := fun hm => by
    have hle := le_of_mem_reachNodes hwf (lt_trans ha.2.1 hu) (Finset.mem_filter.mp hm).1
    omega
  have hset : subAndNodes B u = insert u (subAndNodes B c₀ ∪ subAndNodes B c₁) := by
    ext j
    simp only [subAndNodes, reachNodes_step hwf hu, hnd, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_union]
    constructor
    · rintro ⟨rfl | hmem, hjc⟩
      · exact Or.inl rfl
      · rcases hmem with h0 | h1
        · exact Or.inr (Or.inl ⟨h0, hjc⟩)
        · exact Or.inr (Or.inr ⟨h1, hjc⟩)
    · rintro (rfl | ⟨h0, hjc⟩ | ⟨h1, hjc⟩)
      · exact ⟨Or.inl rfl, by rw [hnd]; rfl⟩
      · exact ⟨Or.inr (Or.inl h0), hjc⟩
      · exact ⟨Or.inr (Or.inr h1), hjc⟩
  have hu_not_u : u ∉ subAndNodes B c₀ ∪ subAndNodes B c₁ := by
    simp [hu_not_0, hu_not_1]
  dsimp only [andCountAt]
  rw [hset, Finset.card_insert_of_notMem hu_not_u, Finset.card_union_of_disjoint hdisj]
  omega

/-- Light and heavy children of a `.conj` node are distinct indices and satisfy
`M_{light} ≤ M_{heavy}` and `2 * M_{light} + 1 ≤ M_u`. -/
theorem lightHeavy_props {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) (hnvf : NoVarFreeConjChild B = true)
    {u : Nat} (hu : u < B.nodes.length) {c₀ c₁ : Nat}
    (hnd : B.nodes.getD u .falseSink = .conj c₀ c₁) :
    let v₁ := lightChildOf B u
    let v₂ := heavyChildOf B u
    ((v₁ = c₀ ∧ v₂ = c₁) ∨ (v₁ = c₁ ∧ v₂ = c₀)) ∧
    v₁ < u ∧ v₂ < u ∧ v₁ ≠ v₂ ∧
    andCountAt B v₁ ≤ andCountAt B v₂ ∧
    andCountAt B u = 1 + andCountAt B v₁ + andCountAt B v₂ ∧
    2 * andCountAt B v₁ + 1 ≤ andCountAt B u ∧
    Disjoint (varsAt B v₁) (varsAt B v₂) := by
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
  have hnv := (noVarFreeConjChild_iff.mp hnvf) u hu
  have hadd := andCountAt_conj_eq hwf hnvf hu hnd
  rw [hnd] at ha hnv
  have hne : c₀ ≠ c₁ := fun h => by
    subst h
    obtain ⟨x, hx⟩ := hnv.1
    exact Finset.disjoint_left.mp ha.2.2 hx hx
  dsimp only [lightChildOf, heavyChildOf]
  rw [hnd]
  dsimp only
  split_ifs with hle
  · refine ⟨Or.inl ⟨rfl, rfl⟩, ha.1, ha.2.1, hne, hle, hadd, by omega, ha.2.2⟩
  · refine ⟨Or.inr ⟨rfl, rfl⟩, ha.2.1, ha.1, hne.symm, by omega, by omega, by omega, ha.2.2.symm⟩

/-- Maximum number of light edges on any path from node `u` to a leaf in `B`. -/
def lightDepth {n : Nat} (B : DecDNNF n) : Nat → Nat
  | u =>
      if _ : u < B.nodes.length then
        match B.nodes.getD u .falseSink with
        | .falseSink => 0
        | .trueSink => 0
        | .branch _ lo hi =>
            if _ : lo < u ∧ hi < u then max (lightDepth B lo) (lightDepth B hi) else 0
        | .conj c₀ c₁ =>
            if _ : c₀ < u ∧ c₁ < u then
              if andCountAt B c₀ ≤ andCountAt B c₁ then
                max (lightDepth B c₀ + 1) (lightDepth B c₁)
              else
                max (lightDepth B c₁ + 1) (lightDepth B c₀)
            else 0
      else 0
termination_by u => u

/-- Parameter `L = lightDepth B B.root`: maximum light edges on any root-to-leaf path. -/
def maxLightDepth {n : Nat} (B : DecDNNF n) : Nat :=
  lightDepth B B.root

/-- Exact recursive expansion of `lightDepth B u` at a valid node `u < B.nodes.length`. -/
theorem lightDepth_step {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true)
    {u : Nat} (hu : u < B.nodes.length) :
    lightDepth B u =
      match B.nodes.getD u .falseSink with
      | .falseSink => 0
      | .trueSink => 0
      | .branch _ lo hi => max (lightDepth B lo) (lightDepth B hi)
      | .conj _ _ => max (lightDepth B (lightChildOf B u) + 1) (lightDepth B (heavyChildOf B u)) := by
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
  conv_lhs => unfold lightDepth
  simp only [hu, ↓reduceDIte]
  rcases hnd : B.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨c₀, c₁⟩
  · rfl
  · rfl
  · rw [hnd] at ha; simp only [ha.1, ha.2.1, and_self, ↓reduceDIte]
  · rw [hnd] at ha
    simp only [ha.1, ha.2.1, and_self, ↓reduceDIte, lightChildOf, heavyChildOf, hnd]
    split_ifs <;> rfl

/-- Fundamental light-depth inequality (`[BLRS13-E2]`): `2 ^ lightDepth B u ≤ M_u + 1`. -/
theorem two_pow_lightDepth_le {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) (hnvf : NoVarFreeConjChild B = true) :
    ∀ u : Nat, u < B.nodes.length → 2 ^ lightDepth B u ≤ andCountAt B u + 1 := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
      have hld := lightDepth_step hwf hu
      rcases hnd : B.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨c₀, c₁⟩
      · rw [hld, hnd]; norm_num
      · rw [hld, hnd]; norm_num
      · rw [hld, hnd]; dsimp only
        rw [hnd] at ha
        have hlo_m : andCountAt B lo ≤ andCountAt B u := by
          apply andCountAt_le_of_mem_reachNodes hwf hu
          rw [reachNodes_step hwf hu, hnd]
          exact Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (mem_reachNodes_self hwf (lt_trans ha.1 hu)))
        have hhi_m : andCountAt B hi ≤ andCountAt B u := by
          apply andCountAt_le_of_mem_reachNodes hwf hu
          rw [reachNodes_step hwf hu, hnd]
          exact Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (mem_reachNodes_self hwf (lt_trans ha.2.1 hu)))
        have ihlo := ih lo ha.1 (lt_trans ha.1 hu)
        have ihhi := ih hi ha.2.1 (lt_trans ha.2.1 hu)
        by_cases hmx : lightDepth B lo ≤ lightDepth B hi
        · rw [max_eq_right hmx]; exact le_trans ihhi (by omega)
        · have hmx' : lightDepth B hi ≤ lightDepth B lo := Nat.le_of_not_le hmx
          rw [max_eq_left hmx']; exact le_trans ihlo (by omega)
      · obtain ⟨_, hv1, hv2, _, hle, hadd, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
        rw [hld, hnd]; dsimp only
        have ih1 := ih (lightChildOf B u) hv1 (lt_trans hv1 hu)
        have ih2 := ih (heavyChildOf B u) hv2 (lt_trans hv2 hu)
        by_cases hmx : lightDepth B (lightChildOf B u) + 1 ≤ lightDepth B (heavyChildOf B u)
        · rw [max_eq_right hmx]; exact le_trans ih2 (by omega)
        · have hmx' : lightDepth B (heavyChildOf B u) ≤ lightDepth B (lightChildOf B u) + 1 :=
            Nat.le_of_not_le hmx
          rw [max_eq_left hmx', Nat.pow_succ]
          exact le_trans (Nat.mul_le_mul_right 2 ih1) (by omega)

/-- Global light-depth bound `2 ^ L ≤ M + 1 ≤ N` for normalized `DecDNNF`s. -/
theorem two_pow_maxLightDepth_le {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) (hnvf : NoVarFreeConjChild B = true) :
    2 ^ maxLightDepth B ≤ andCountAt B B.root + 1 ∧
    andCountAt B B.root + 1 ≤ B.size ∧
    maxLightDepth B ≤ Nat.log 2 B.size := by
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  have h1 := two_pow_lightDepth_le hwf hnvf B.root hroot
  have h2 := andCountAt_root_add_one_le_size hwf
  have h3 : maxLightDepth B ≤ Nat.log 2 B.size := by
    have hpow : 2 ^ maxLightDepth B ≤ B.size := le_trans h1 h2
    exact Nat.le_log_of_pow_le (by decide) hpow
  exact ⟨h1, h2, h3⟩

/-- Concrete `[BLRS13-E2]` parallel variable-free ladder counterexample (`7` nodes, `M = 5`,
`L = 3`): satisfies `WellFormedDecDNNF = true`, violates `NoVarFreeConjChild`, violates
`M_6 = 1 + M_4 + M_5` (`5 ≠ 7`), and violates `2 ^ L ≤ M + 1` (`8 > 6`). -/
def varFreeLadder : DecDNNF 1 :=
  { nodes :=
      [ .falseSink    -- 0: a₀
      , .trueSink     -- 1: b₀
      , .conj 0 1     -- 2: a₁
      , .conj 1 0     -- 3: b₁
      , .conj 2 3     -- 4: a₂
      , .conj 3 2     -- 5: b₂
      , .conj 4 5 ]   -- 6: root
    root := 6 }

/-- Kernel-checked certification of the `[BLRS13-E2]` variable-free ladder counterexample,
and its repair by `normalizeDecDNNF`. -/
theorem varFreeLadder_refutation_and_repair :
    WellFormedDecDNNF varFreeLadder = true ∧
    NoVarFreeConjChild varFreeLadder = false ∧
    andCountAt varFreeLadder 6 = 5 ∧
    andCountAt varFreeLadder 4 = 3 ∧
    andCountAt varFreeLadder 5 = 3 ∧
    andCountAt varFreeLadder 6 ≠ 1 + andCountAt varFreeLadder 4 + andCountAt varFreeLadder 5 ∧
    maxLightDepth varFreeLadder = 3 ∧
    andCountAt varFreeLadder 6 + 1 < 2 ^ maxLightDepth varFreeLadder ∧
    NoVarFreeConjChild (normalizeDecDNNF varFreeLadder) = true ∧
    2 ^ maxLightDepth (normalizeDecDNNF varFreeLadder) ≤
      andCountAt (normalizeDecDNNF varFreeLadder) (normalizeDecDNNF varFreeLadder).root + 1 := by
  have hwf : WellFormedDecDNNF varFreeLadder = true := by decide
  have hnvf : NoVarFreeConjChild varFreeLadder = false := by decide
  have hm6 : andCountAt varFreeLadder 6 = 5 := by decide
  have hm4 : andCountAt varFreeLadder 4 = 3 := by decide
  have hm5 : andCountAt varFreeLadder 5 = 3 := by decide
  have hld : maxLightDepth varFreeLadder = 3 := by
    have h0 : lightDepth varFreeLadder 0 = 0 := by
      rw [lightDepth_step hwf (by decide)]; rfl
    have h1 : lightDepth varFreeLadder 1 = 0 := by
      rw [lightDepth_step hwf (by decide)]; rfl
    have h2 : lightDepth varFreeLadder 2 = 1 := by
      rw [lightDepth_step hwf (by decide)]
      have hl2 : lightChildOf varFreeLadder 2 = 0 := by decide
      have hh2 : heavyChildOf varFreeLadder 2 = 1 := by decide
      rw [hl2, hh2, h0, h1]; rfl
    have h3 : lightDepth varFreeLadder 3 = 1 := by
      rw [lightDepth_step hwf (by decide)]
      have hl3 : lightChildOf varFreeLadder 3 = 1 := by decide
      have hh3 : heavyChildOf varFreeLadder 3 = 0 := by decide
      rw [hl3, hh3, h1, h0]; rfl
    have h4 : lightDepth varFreeLadder 4 = 2 := by
      rw [lightDepth_step hwf (by decide)]
      have hl4 : lightChildOf varFreeLadder 4 = 2 := by decide
      have hh4 : heavyChildOf varFreeLadder 4 = 3 := by decide
      rw [hl4, hh4, h2, h3]; rfl
    have h5 : lightDepth varFreeLadder 5 = 2 := by
      rw [lightDepth_step hwf (by decide)]
      have hl5 : lightChildOf varFreeLadder 5 = 3 := by decide
      have hh5 : heavyChildOf varFreeLadder 5 = 2 := by decide
      rw [hl5, hh5, h3, h2]; rfl
    have h6 : lightDepth varFreeLadder 6 = 3 := by
      rw [lightDepth_step hwf (by decide)]
      have hl6 : lightChildOf varFreeLadder 6 = 4 := by decide
      have hh6 : heavyChildOf varFreeLadder 6 = 5 := by decide
      rw [hl6, hh6, h4, h5]; rfl
    exact h6
  have hnorm := normalizeDecDNNF_spec hwf
  have hnorm_ld := two_pow_maxLightDepth_le hnorm.1 hnorm.2.1
  refine ⟨hwf, hnvf, hm6, hm4, hm5, by omega, hld, by rw [hm6, hld]; decide,
    hnorm.2.1, hnorm_ld.1⟩

end PNP.DecDNNFToOneNBPCore
