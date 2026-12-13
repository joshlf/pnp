/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore
import PNP.XCD12SDDCanonicityAndApplyCore

/-!
# Bollig & Farenholtz (`2021`) Structured `d-DNNF`s, Simplicity, Smoothing & Shell Partitions

This module establishes the foundational structured `d-DNNF` theory for Beate Bollig and Martin
Farenholtz, *"On the Relation Between Structured d-DNNFs and SDDs"* (*Theory Comput. Syst.* 2021,
`https://arxiv.org/abs/1912.01430`, `doi:10.1007/s00224-020-10003-y`), building directly on the
concrete `NNF`/`d-DNNF` DAGs of `PNP.DM02KnowledgeCompilationMapCore` (`doi:10.1613/jair.989`) and
the `Vtree`/`SDD` core of `PNP.XCD12SDDCanonicityAndApplyCore` (`doi:10.1609/aaai.v26i1.8221`):

1. **Structured `d-DNNF`s, Vtree Normalization & Vtree Restriction:**
   - Binary-conjunction `BinaryAndNNF` and vtree-respecting `RespectsVtree T G` (`IsStructDDNNF`),
     a direct linear-size `sddToDDNNF_isStructDDNNF` bridge from `XCD12`, `normalizeVtree`
     (`|vL.vars| ≤ |vR.vars|`), and `restrictVtree` onto active variables.
2. **Reachability Compaction & Simplicity Normalization (`Definition 13`):**
   - `nnfReachableFrom`, `compactReachableNNF`, `IsSimpleNNF` (constant-free except trivial root,
     no nested or unary `∨`-gates, every vertex satisfiable with nonempty `varsAt`), and the
     polynomial-size bottom-up simplifier `simpleStructDDNNF`.
3. **Vtree-Complete Smoothing Invariants & Witness Certificates:**
   - `dnodeOf T G i`, `IsVtreeCompleteSmooth` (`[BF21-BUG-A]` repair), `NoNestedOrNNF`, and
     1-certificate soundness (`IsCertificate1`, `bf21_fact1_certificate1_sound`; the explicit
     compiler `smoothStructDDNNF` sits in `BF21StructDDNNFToSDDSimulationCore` for `Lemma 2`).
4. **Syntactic Shell Restrictions, `Propositions 2–3`, & Errata Witnesses:**
   - Syntactic `shell(v)` restriction `frontierNodes` (propagating strictly from constants and
     `shell(v)` literals without collapsing smooth tautology fillers), `bf21_prop2_frontier_disjoint`,
     `bf21_prop3_frontier_partition`, `exists_shell_witness_for_node`, and explicit refutations of
     incomplete smoothness (`Definition 6` without `X'`-completeness) and naive tautology collapse.
-/

set_option autoImplicit false

namespace PNP.BF21StructuredDDNNFAndSimpleSmoothCore

open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore

/-! ## Section 1: Structured `d-DNNF`, Vtree Normalization & Vtree Restriction -/

/-- An `NNF n` has binary conjunctions (`BinaryAndNNF`) iff every `andNode` has exactly two
children `[l, r]`. -/
def BinaryAndNNF {n : Nat} (G : NNF n) : Prop :=
  ∀ (i : Nat) (kids : List Nat), G.nodes[i]? = some (.andNode kids) →
    ∃ l r : Nat, kids = [l, r]

/-- An `NNF n` respects a valid `Vtree n` (`RespectsVtree T G`) iff every literal leaf variable lies
in `T.vars` and every binary `andNode [l, r]` splits its child variables across the left and right
subtrees of some internal node `.node vL vR` of `T` (in either orientation). -/
def RespectsVtree {n : Nat} (T : Vtree n) (G : NNF n) : Prop :=
  T.IsValid ∧
  (∀ (i : Nat) (w : Fin n) (pos : Bool), G.nodes[i]? = some (.lit w pos) → w ∈ T.vars) ∧
  (∀ (i : Nat) (l r : Nat), G.nodes[i]? = some (.andNode [l, r]) →
    ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
      ((varsAt G.nodes l ⊆ vL.vars ∧ varsAt G.nodes r ⊆ vR.vars) ∨
       (varsAt G.nodes l ⊆ vR.vars ∧ varsAt G.nodes r ⊆ vL.vars)))

/-- **Structured `d-DNNF` (`d-DNNF_T`):** a well-formed, deterministic, binary-conjunction NNF DAG
respecting a valid vtree `T`. -/
def IsStructDDNNF {n : Nat} (T : Vtree n) (G : NNF n) : Prop :=
  IsDDNNF G ∧ BinaryAndNNF G ∧ RespectsVtree T G

/-- `BinaryAndNNF` and `RespectsVtree` imply `IsDecomposable` automatically when `T.IsValid`. -/
theorem isDecomposable_of_respectsVtree {n : Nat} {T : Vtree n} {G : NNF n}
    (hbin : BinaryAndNNF G) (hresp : RespectsVtree T G) : IsDecomposable G := by
  intro i kids hnd p q hpq
  rcases hbin i kids hnd with ⟨l, r, rfl⟩
  have hp0 : p.val = 0 := by
    have := p.isLt; have := q.isLt
    simp only [List.length_cons, List.length_nil] at *; omega
  have hq1 : q.val = 1 := by
    have := p.isLt; have := q.isLt
    simp only [List.length_cons, List.length_nil] at *; omega
  have hpE : ([l, r])[p] = l := by change ([l, r])[p.val]'p.isLt = l; simp [hp0]
  have hqE : ([l, r])[q] = r := by change ([l, r])[q.val]'q.isLt = r; simp [hq1]
  rw [hpE, hqE]
  rcases hresp.2.2 i l r hnd with ⟨vL, vR, hsub, hdir⟩
  have hdisj := (hsub.isValid hresp.1).2.2
  rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact hdisj.mono hl hr
  · exact hdisj.symm.mono hl hr

/-- Every vertex in a `WellFormed` `NNF` respecting `T` has `varsAt ⊆ T.vars`. -/
theorem varsAt_subset_vtree_of_respects {n : Nat} {T : Vtree n} {G : NNF n}
    (hwf : WellFormed G) (hbin : BinaryAndNNF G) (hresp : RespectsVtree T G) :
    ∀ i : Nat, varsAt G.nodes i ⊆ T.vars := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [varsAt]
    cases hnd : G.nodes[i]? with
    | none => exact Finset.empty_subset _
    | some nd =>
      cases nd with
      | const _ => exact Finset.empty_subset _
      | lit w pos =>
        rw [Finset.singleton_subset_iff]
        exact hresp.2.1 i w pos hnd
      | andNode kids =>
        rcases hbin i kids hnd with ⟨l, r, rfl⟩
        have hlt := hwf.2 i (.andNode [l, r]) hnd
        have hltL : l < i := hlt l (List.mem_cons_self ..)
        have hltR : r < i := hlt r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        intro w hw
        rcases (mem_unionFinsets [l, r] _ w).1 hw with ⟨c, hc, hwc⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hcl | hcr
        · rw [hcl] at hwc; simp only [hltL, ↓reduceDIte] at hwc; exact ih l hltL hwc
        · rw [hcr] at hwc; simp only [hltR, ↓reduceDIte] at hwc; exact ih r hltR hwc
      | orNode kids =>
        have hlt := hwf.2 i (.orNode kids) hnd
        intro w hw
        rcases (mem_unionFinsets kids _ w).1 hw with ⟨c, hc, hwc⟩
        have hci := hlt c hc
        simp only [hci, ↓reduceDIte] at hwc
        exact ih c hci hwc

/-- Number of nodes (leaves plus internal nodes) in a `Vtree n`. -/
def vtreeSize {n : Nat} : Vtree n → Nat
  | .leaf _ => 1
  | .node l r => 1 + vtreeSize l + vtreeSize r

/-- Every `Vtree` has `1 ≤ vtreeSize v`. -/
theorem vtreeSize_pos {n : Nat} (v : Vtree n) : 1 ≤ vtreeSize v := by
  cases v with
  | leaf _ => simp [vtreeSize]
  | node l r => simp [vtreeSize]; omega

/-- Every valid `Vtree` satisfies `vtreeSize v = 2 * v.vars.card - 1`. -/
theorem vtreeSize_eq_two_mul_card_sub_one {n : Nat} {v : Vtree n} (hv : v.IsValid) :
    vtreeSize v = 2 * v.vars.card - 1 := by
  induction v with
  | leaf w => simp [vtreeSize, Vtree.vars]
  | node l r ihl ihr =>
    have h1 := ihl hv.1
    have h2 := ihr hv.2.1
    have hneL : 1 ≤ l.vars.card := Finset.card_pos.2 l.vars_nonempty
    have hneR : 1 ≤ r.vars.card := Finset.card_pos.2 r.vars_nonempty
    have hc : (Vtree.node l r).vars.card = l.vars.card + r.vars.card := by
      rw [Vtree.vars, Finset.card_union_of_disjoint hv.2.2]
    simp only [vtreeSize]
    omega

/-- Total internal nodes plus leaves bounded by `2 * n` when `T.IsValid`. -/
theorem vtreeSize_le_two_mul_n {n : Nat} {v : Vtree n} (hv : v.IsValid) :
    vtreeSize v ≤ 2 * n := by
  have hle := vtreeSize_eq_two_mul_card_sub_one hv
  have hcard : v.vars.card ≤ n := by
    calc v.vars.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  omega

/-- Normalizes a vtree (`Bollig–Farenholtz §4.2`) so every internal node `.node l r` has
`l.vars.card ≤ r.vars.card`. -/
def normalizeVtree {n : Nat} : Vtree n → Vtree n
  | .leaf w => .leaf w
  | .node l r =>
      let l' := normalizeVtree l
      let r' := normalizeVtree r
      if r'.vars.card < l'.vars.card then .node r' l' else .node l' r'

/-- Predicate stating every internal node `.node l r` of `T` satisfies `l.vars.card ≤ r.vars.card`. -/
def VtreeNormalized {n : Nat} : Vtree n → Prop
  | .leaf _ => True
  | .node l r => VtreeNormalized l ∧ VtreeNormalized r ∧ l.vars.card ≤ r.vars.card

/-- Exact variable set invariance of `normalizeVtree`. -/
theorem normalizeVtree_vars {n : Nat} (T : Vtree n) :
    (normalizeVtree T).vars = T.vars := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    dsimp only [normalizeVtree]
    split_ifs <;> simp [Vtree.vars, ihl, ihr, Finset.union_comm]

/-- `normalizeVtree` preserves `vtreeSize` identically. -/
theorem normalizeVtree_vtreeSize {n : Nat} (T : Vtree n) :
    vtreeSize (normalizeVtree T) = vtreeSize T := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    dsimp only [normalizeVtree]
    split_ifs <;> (simp only [vtreeSize, ihl, ihr]; try omega)

/-- Every subtree `(Vtree.node vL vR)` of `T` maps to either `(Vtree.node (normalizeVtree vL)
(normalizeVtree vR))` or its swap as a subtree of `normalizeVtree T`. -/
theorem normalizeVtree_subtree {n : Nat} {vL vR T : Vtree n}
    (h : (Vtree.node vL vR).Subtree T) :
    (Vtree.node (normalizeVtree vL) (normalizeVtree vR)).Subtree (normalizeVtree T) ∨
    (Vtree.node (normalizeVtree vR) (normalizeVtree vL)).Subtree (normalizeVtree T) := by
  induction T with
  | leaf _ => simp [Vtree.Subtree] at h
  | node l r ihl ihr =>
    rcases h with heq | hl | hr
    · cases heq
      dsimp only [normalizeVtree]
      split_ifs
      · right; exact Vtree.Subtree.refl _
      · left; exact Vtree.Subtree.refl _
    · dsimp only [normalizeVtree]
      split_ifs
      · rcases ihl hl with h1 | h2
        · left; exact Or.inr (Or.inr h1)
        · right; exact Or.inr (Or.inr h2)
      · rcases ihl hl with h1 | h2
        · left; exact Or.inr (Or.inl h1)
        · right; exact Or.inr (Or.inl h2)
    · dsimp only [normalizeVtree]
      split_ifs
      · rcases ihr hr with h1 | h2
        · left; exact Or.inr (Or.inl h1)
        · right; exact Or.inr (Or.inl h2)
      · rcases ihr hr with h1 | h2
        · left; exact Or.inr (Or.inr h1)
        · right; exact Or.inr (Or.inr h2)

/-- Complete specification of `normalizeVtree`: preserves `IsValid`, `CoversAll`, `vars`,
establishes `VtreeNormalized`, and preserves `IsStructDDNNF`. -/
theorem normalizeVtree_spec {n : Nat} (T : Vtree n) (hT : T.IsValid) :
    (normalizeVtree T).IsValid ∧
    VtreeNormalized (normalizeVtree T) ∧
    (normalizeVtree T).vars = T.vars ∧
    (T.CoversAll → (normalizeVtree T).CoversAll) ∧
    (∀ G : NNF n, IsStructDDNNF T G → IsStructDDNNF (normalizeVtree T) G) := by
  have hval : ∀ U : Vtree n, U.IsValid →
      (normalizeVtree U).IsValid ∧ VtreeNormalized (normalizeVtree U) := by
    intro U hU
    induction U with
    | leaf _ => exact ⟨trivial, trivial⟩
    | node l r ihl ihr =>
      have hl := ihl hU.1
      have hr := ihr hU.2.1
      have hdisj : Disjoint (normalizeVtree l).vars (normalizeVtree r).vars := by
        rw [normalizeVtree_vars, normalizeVtree_vars]; exact hU.2.2
      dsimp only [normalizeVtree]
      split_ifs with hlt
      · exact ⟨⟨hr.1, hl.1, hdisj.symm⟩, ⟨hr.2, hl.2, by omega⟩⟩
      · exact ⟨⟨hl.1, hr.1, hdisj⟩, ⟨hl.2, hr.2, by omega⟩⟩
  rcases hval T hT with ⟨hvN, hnN⟩
  refine ⟨hvN, hnN, normalizeVtree_vars T, fun hcov => ?_, fun G hG => ?_⟩
  · unfold Vtree.CoversAll at hcov ⊢; rw [normalizeVtree_vars, hcov]
  · refine ⟨hG.1, hG.2.1, hvN, fun i w pos hw => ?_, fun i l r hlr => ?_⟩
    · rw [normalizeVtree_vars]; exact hG.2.2.2.1 i w pos hw
    · rcases hG.2.2.2.2 i l r hlr with ⟨vL, vR, hsub, hdir⟩
      rcases normalizeVtree_subtree hsub with hN | hN
      · refine ⟨normalizeVtree vL, normalizeVtree vR, hN, ?_⟩
        rw [normalizeVtree_vars, normalizeVtree_vars]; exact hdir
      · refine ⟨normalizeVtree vR, normalizeVtree vL, hN, ?_⟩
        rw [normalizeVtree_vars, normalizeVtree_vars]
        exact hdir.symm

/-- Restricts a `Vtree n` to variables in `S : Finset (Fin n)` by dropping leaves outside `S` and
collapsing single-child internal nodes. -/
def restrictVtree {n : Nat} (S : Finset (Fin n)) : Vtree n → Option (Vtree n)
  | .leaf w => if w ∈ S then some (.leaf w) else none
  | .node l r =>
      match restrictVtree S l, restrictVtree S r with
      | none, none => none
      | some l', none => some l'
      | none, some r' => some r'
      | some l', some r' => some (.node l' r')

/-- `restrictVtree S T = none` iff `S` is disjoint from `T.vars`. -/
theorem restrictVtree_eq_none_iff {n : Nat} (S : Finset (Fin n)) (T : Vtree n) :
    restrictVtree S T = none ↔ Disjoint S T.vars := by
  induction T with
  | leaf w =>
    simp only [restrictVtree, Vtree.vars, Finset.disjoint_singleton_right]
    by_cases hw : w ∈ S <;> simp [hw]
  | node l r ihl ihr =>
    simp only [restrictVtree, Vtree.vars, Finset.disjoint_union_right]
    cases hrl : restrictVtree S l <;> cases hrr : restrictVtree S r
    · simp only [true_iff]; exact ⟨ihl.1 hrl, ihr.1 hrr⟩
    · constructor
      · intro h; cases h
      · rintro ⟨_, h2⟩; have := ihr.2 h2; rw [hrr] at this; cases this
    · constructor
      · intro h; cases h
      · rintro ⟨h1, _⟩; have := ihl.2 h1; rw [hrl] at this; cases this
    · constructor
      · intro h; cases h
      · rintro ⟨h1, _⟩; have := ihl.2 h1; rw [hrl] at this; cases this

/-- If `restrictVtree S T = some T'` and `T.IsValid`, then `T'.IsValid` and `T'.vars = S ∩ T.vars`. -/
theorem restrictVtree_isValid_and_vars {n : Nat} (S : Finset (Fin n)) (T : Vtree n)
    (hT : T.IsValid) {T' : Vtree n} (h : restrictVtree S T = some T') :
    T'.IsValid ∧ T'.vars = S ∩ T.vars := by
  induction T generalizing T' with
  | leaf w =>
    simp only [restrictVtree] at h
    split_ifs at h with hw
    cases h
    refine ⟨trivial, ?_⟩
    ext u; simp [Vtree.vars, hw]
  | node l r ihl ihr =>
    simp only [restrictVtree] at h
    cases hrl : restrictVtree S l <;> cases hrr : restrictVtree S r <;> rw [hrl, hrr] at h
    · cases h
    · cases h
      obtain ⟨hvR, hvarsR⟩ := ihr hT.2.1 hrr
      have hdisjL := (restrictVtree_eq_none_iff S l).1 hrl
      refine ⟨hvR, ?_⟩
      rw [hvarsR, Vtree.vars, Finset.inter_union_distrib_left,
        Finset.disjoint_iff_inter_eq_empty.1 hdisjL, Finset.empty_union]
    · cases h
      obtain ⟨hvL, hvarsL⟩ := ihl hT.1 hrl
      have hdisjR := (restrictVtree_eq_none_iff S r).1 hrr
      refine ⟨hvL, ?_⟩
      rw [hvarsL, Vtree.vars, Finset.inter_union_distrib_left,
        Finset.disjoint_iff_inter_eq_empty.1 hdisjR, Finset.union_empty]
    · cases h
      obtain ⟨hvL, hvarsL⟩ := ihl hT.1 hrl
      obtain ⟨hvR, hvarsR⟩ := ihr hT.2.1 hrr
      have hdisjLR : Disjoint (S ∩ l.vars) (S ∩ r.vars) :=
        hT.2.2.mono Finset.inter_subset_right Finset.inter_subset_right
      refine ⟨⟨hvL, hvR, by rw [hvarsL, hvarsR]; exact hdisjLR⟩, ?_⟩
      rw [Vtree.vars, hvarsL, hvarsR, Vtree.vars, Finset.inter_union_distrib_left]

/-- `restrictVtree` maps any subtree `(Vtree.node vL vR)` of `T` whose both branches meet `S`
to a subtree `.node vL' vR'` of `T'`. -/
theorem restrictVtree_subtree {n : Nat} (S : Finset (Fin n)) {vL vR T T' : Vtree n}
    (hsub : (Vtree.node vL vR).Subtree T) (hT : restrictVtree S T = some T')
    (hvL : (S ∩ vL.vars).Nonempty) (hvR : (S ∩ vR.vars).Nonempty) :
    ∃ vL' vR' : Vtree n,
      restrictVtree S vL = some vL' ∧ restrictVtree S vR = some vR' ∧
      (Vtree.node vL' vR').Subtree T' := by
  induction T generalizing T' with
  | leaf _ => simp [Vtree.Subtree] at hsub
  | node l r ihl ihr =>
    rcases hsub with heq | hl | hr
    · cases heq
      simp only [restrictVtree] at hT
      have hnl : ¬Disjoint S vL.vars := Finset.not_disjoint_iff_nonempty_inter.2 hvL
      have hnr : ¬Disjoint S vR.vars := Finset.not_disjoint_iff_nonempty_inter.2 hvR
      cases hrl : restrictVtree S vL with
      | none => exact absurd ((restrictVtree_eq_none_iff S vL).1 hrl) hnl
      | some l' =>
        cases hrr : restrictVtree S vR with
        | none => exact absurd ((restrictVtree_eq_none_iff S vR).1 hrr) hnr
        | some r' =>
          rw [hrl, hrr] at hT; cases hT
          exact ⟨l', r', rfl, rfl, Vtree.Subtree.refl _⟩
    · simp only [restrictVtree] at hT
      have hneL : (S ∩ l.vars).Nonempty := by
        rcases hvL with ⟨w, hw⟩
        exact ⟨w, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hw).1,
          (Finset.subset_union_left.trans hl.vars_subset) (Finset.mem_inter.1 hw).2⟩⟩
      have hnl : ¬Disjoint S l.vars := Finset.not_disjoint_iff_nonempty_inter.2 hneL
      cases hrl : restrictVtree S l with
      | none => exact absurd ((restrictVtree_eq_none_iff S l).1 hrl) hnl
      | some l' =>
        obtain ⟨vL', vR', h1, h2, h3⟩ := ihl hl hrl
        cases hrr : restrictVtree S r <;> rw [hrl, hrr] at hT <;> cases hT
        · exact ⟨vL', vR', h1, h2, h3⟩
        · exact ⟨vL', vR', h1, h2, Or.inr (Or.inl h3)⟩
    · simp only [restrictVtree] at hT
      have hneR : (S ∩ r.vars).Nonempty := by
        rcases hvR with ⟨w, hw⟩
        exact ⟨w, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hw).1,
          (Finset.subset_union_right.trans hr.vars_subset) (Finset.mem_inter.1 hw).2⟩⟩
      have hnr : ¬Disjoint S r.vars := Finset.not_disjoint_iff_nonempty_inter.2 hneR
      cases hrr : restrictVtree S r with
      | none => exact absurd ((restrictVtree_eq_none_iff S r).1 hrr) hnr
      | some r' =>
        obtain ⟨vL', vR', h1, h2, h3⟩ := ihr hr hrr
        cases hrl : restrictVtree S l <;> rw [hrl, hrr] at hT <;> cases hT
        · exact ⟨vL', vR', h1, h2, h3⟩
        · exact ⟨vL', vR', h1, h2, Or.inr (Or.inr h3)⟩

/-- Any `IsStructDDNNF T G` whose vertex supports lie in `S` and whose conjunction children have
nonempty variable sets preserves `IsStructDDNNF` under `restrictVtree S T`. -/
theorem isStructDDNNF_restrictVtree {n : Nat} {S : Finset (Fin n)} {T T' : Vtree n}
    {G : NNF n} (hG : IsStructDDNNF T G) (hT' : restrictVtree S T = some T')
    (hsubS : ∀ i : Nat, varsAt G.nodes i ⊆ S)
    (hneAnd : ∀ i l r : Nat, G.nodes[i]? = some (NNFNode.andNode [l, r]) →
      (varsAt G.nodes l).Nonempty ∧ (varsAt G.nodes r).Nonempty) :
    IsStructDDNNF T' G := by
  obtain ⟨hvT', hvarsT'⟩ := restrictVtree_isValid_and_vars S T hG.2.2.1 hT'
  refine ⟨hG.1, hG.2.1, hvT', ?_, ?_⟩
  · intro i w pos hnd
    have hwT : w ∈ T.vars := hG.2.2.2.1 i w pos hnd
    have hwS : w ∈ S := hsubS i (by rw [varsAt_lit _ hnd]; exact Finset.mem_singleton_self w)
    rw [hvarsT', Finset.mem_inter]; exact ⟨hwS, hwT⟩
  · intro i l r hnd
    rcases hG.2.2.2.2 i l r hnd with ⟨vL, vR, hsub, hdir⟩
    obtain ⟨hneL, hneR⟩ := hneAnd i l r hnd
    have hlt := hG.1.1.2 i (.andNode [l, r]) hnd
    have hlSubS : varsAt G.nodes l ⊆ S := hsubS l
    have hrSubS : varsAt G.nodes r ⊆ S := hsubS r
    rcases hdir with ⟨hlV, hrV⟩ | ⟨hlV, hrV⟩
    · have hmL : (S ∩ vL.vars).Nonempty := by
        rcases hneL with ⟨w, hw⟩; exact ⟨w, Finset.mem_inter.2 ⟨hlSubS hw, hlV hw⟩⟩
      have hmR : (S ∩ vR.vars).Nonempty := by
        rcases hneR with ⟨w, hw⟩; exact ⟨w, Finset.mem_inter.2 ⟨hrSubS hw, hrV hw⟩⟩
      rcases restrictVtree_subtree S hsub hT' hmL hmR with ⟨vL', vR', hL', hR', hsub'⟩
      have hvalidSub := hsub.isValid hG.2.2.1
      obtain ⟨_, hvL'⟩ := restrictVtree_isValid_and_vars S vL hvalidSub.1 hL'
      obtain ⟨_, hvR'⟩ := restrictVtree_isValid_and_vars S vR hvalidSub.2.1 hR'
      exact ⟨vL', vR', hsub', Or.inl ⟨by rw [hvL']; exact Finset.subset_inter hlSubS hlV,
        by rw [hvR']; exact Finset.subset_inter hrSubS hrV⟩⟩
    · have hmL : (S ∩ vR.vars).Nonempty := by
        rcases hneL with ⟨w, hw⟩; exact ⟨w, Finset.mem_inter.2 ⟨hlSubS hw, hlV hw⟩⟩
      have hmR : (S ∩ vL.vars).Nonempty := by
        rcases hneR with ⟨w, hw⟩; exact ⟨w, Finset.mem_inter.2 ⟨hrSubS hw, hrV hw⟩⟩
      rcases restrictVtree_subtree S hsub hT' hmR hmL with ⟨vL', vR', hL', hR', hsub'⟩
      have hvalidSub := hsub.isValid hG.2.2.1
      obtain ⟨_, hvL'⟩ := restrictVtree_isValid_and_vars S vL hvalidSub.1 hL'
      obtain ⟨_, hvR'⟩ := restrictVtree_isValid_and_vars S vR hvalidSub.2.1 hR'
      exact ⟨vL', vR', hsub', Or.inr ⟨by rw [hvR']; exact Finset.subset_inter hlSubS hlV,
        by rw [hvL']; exact Finset.subset_inter hrSubS hrV⟩⟩

/-! ### Direct `XCD12` Bridge: `sddToDDNNF` Produces `IsStructDDNNF` -/

/-- Table invariant showing `sddToDDNNFLoop` preserves `BinaryAndNNF` and `RespectsVtree`. -/
private structure StructTableInv {n : Nat} (T : Vtree n) (nodes : List (NNFNode n)) : Prop where
  wf : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i
  bin : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.andNode ks) → ∃ l r, ks = [l, r]
  litIn : ∀ (i : Nat) (w : Fin n) (pos : Bool), nodes[i]? = some (.lit w pos) → w ∈ T.vars
  andSub : ∀ (i l r : Nat), nodes[i]? = some (.andNode [l, r]) →
    ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
      varsAt nodes l ⊆ vL.vars ∧ varsAt nodes r ⊆ vR.vars

private theorem StructTableInv.push {n : Nat} {T : Vtree n} {nodes : List (NNFNode n)}
    (h : StructTableInv T nodes) (nd : NNFNode n)
    (hchild : ∀ c ∈ nd.children, c < nodes.length)
    (hbinNew : ∀ ks, nd = .andNode ks → ∃ l r, ks = [l, r])
    (hlitNew : ∀ w pos, nd = .lit w pos → w ∈ T.vars)
    (handNew : ∀ l r, nd = .andNode [l, r] →
      ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
        varsAt nodes l ⊆ vL.vars ∧ varsAt nodes r ⊆ vR.vars) :
    StructTableInv T (nodes ++ [nd]) := by
  have hgetEnd : (nodes ++ [nd])[nodes.length]? = some nd := by simp
  have hlt_or_eq : ∀ {i} {m}, (nodes ++ [nd])[i]? = some m →
      (i < nodes.length ∧ nodes[i]? = some m) ∨ (i = nodes.length ∧ m = nd) := by
    intro i m hm; by_cases hi : i < nodes.length
    · left; rw [List.getElem?_append_left hi] at hm; exact ⟨hi, hm⟩
    · have hieq : i = nodes.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hm; cases hm
      subst i; rw [hgetEnd, Option.some.injEq] at hm; exact Or.inr ⟨rfl, hm.symm⟩
  refine ⟨fun i m hm c hc => ?_, fun i ks hm => ?_, fun i w pos hm => ?_, fun i l r hm => ?_⟩
  · rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.wf i m hm' c hc
    · exact hchild c hc
  · rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.bin i ks hm'
    · exact hbinNew ks rfl
  · rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.litIn i w pos hm'
    · exact hlitNew w pos rfl
  · rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hlLt := Nat.lt_trans (h.wf i (.andNode [l, r]) hm' l (List.mem_cons_self ..)) hi
      have hrLt := Nat.lt_trans (h.wf i (.andNode [l, r]) hm' r
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hi
      rw [varsAt_append_prefix nodes [nd] l hlLt, varsAt_append_prefix nodes [nd] r hrLt]
      exact h.andSub i l r hm'
    · have hlLt := hchild l (by rw [← hndEq]; exact List.mem_cons_self ..)
      have hrLt := hchild r (by rw [← hndEq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [varsAt_append_prefix nodes [nd] l hlLt, varsAt_append_prefix nodes [nd] r hrLt]
      exact handNew l r hndEq.symm

private theorem appendSDDElems_struct_spec {n : Nat} {T : Vtree n}
    (acc : List (NNFNode n)) (mapIdx : List Nat) (elems : List (Nat × Nat))
    (vL vR : Vtree n) (hsub : (Vtree.node vL vR).Subtree T)
    (hinv : StructTableInv T acc)
    (helemOk : ∀ e ∈ elems,
      let pm := mapIdx.getD e.1 0
      let sm := mapIdx.getD e.2 0
      pm < acc.length ∧ sm < acc.length ∧
      varsAt acc pm ⊆ vL.vars ∧ varsAt acc sm ⊆ vR.vars) :
    let res := appendSDDElems acc mapIdx elems
    (∃ ext, res.1 = acc ++ ext) ∧
    res.1.length = acc.length + elems.length ∧
    res.2.length = elems.length ∧
    StructTableInv T res.1 ∧
    (∀ (p : Fin elems.length) (hp : p.val < res.2.length),
      let idx := res.2[p.val]'hp
      idx < res.1.length ∧
      varsAt res.1 idx =
        varsAt acc (mapIdx.getD (elems[p.val]'p.isLt).1 0) ∪
        varsAt acc (mapIdx.getD (elems[p.val]'p.isLt).2 0)) := by
  induction elems generalizing acc with
  | nil =>
    refine ⟨⟨[], by simp [appendSDDElems]⟩, by simp [appendSDDElems], rfl, hinv, fun p => Fin.elim0 p⟩
  | cons e rest ih =>
    rcases e with ⟨p, s⟩
    rcases helemOk (p, s) (List.mem_cons_self ..) with ⟨hpLt, hsLt, hvL, hvR⟩
    let pm := mapIdx.getD p 0
    let sm := mapIdx.getD s 0
    let acc1 := acc ++ [.andNode [pm, sm]]
    have hinv1 : StructTableInv T acc1 :=
      hinv.push (.andNode [pm, sm])
        (fun c hc => by simp [NNFNode.children] at hc; rcases hc with rfl | rfl <;> omega)
        (fun ks hk => by cases hk; exact ⟨pm, sm, rfl⟩)
        (fun _ _ h => by cases h)
        (fun l r h => by cases h; exact ⟨vL, vR, hsub, hvL, hvR⟩)
    have hrestOk : ∀ e' ∈ rest,
        mapIdx.getD e'.1 0 < acc1.length ∧ mapIdx.getD e'.2 0 < acc1.length ∧
        varsAt acc1 (mapIdx.getD e'.1 0) ⊆ vL.vars ∧ varsAt acc1 (mapIdx.getD e'.2 0) ⊆ vR.vars :=
      fun e' he' => by
        rcases helemOk e' (List.mem_cons_of_mem _ he') with ⟨h1, h2, h3, h4⟩
        refine ⟨by simp only [acc1, List.length_append, List.length_cons, List.length_nil]; omega,
          by simp only [acc1, List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_⟩
        · rw [varsAt_append_prefix acc _ _ h1]; exact h3
        · rw [varsAt_append_prefix acc _ _ h2]; exact h4
    have hih := ih acc1 hinv1 hrestOk
    rcases hres : appendSDDElems acc1 mapIdx rest with ⟨acc2, idxs2⟩
    rw [hres] at hih
    rcases hih with ⟨⟨ext2, hext2⟩, hlen2, h2len, hinv2, hmem2⟩
    dsimp only at hext2 hlen2 h2len hinv2 hmem2
    have hstepA : appendSDDElems acc mapIdx ((p, s) :: rest) = (acc2, acc.length :: idxs2) := by
      simp only [appendSDDElems]
      change (let (a2, r2) := appendSDDElems acc1 mapIdx rest; (a2, acc.length :: r2)) = _
      rw [hres]
    rw [hstepA]; dsimp only
    have hget1 : acc1[acc.length]? = some (.andNode [pm, sm]) := by simp [acc1]
    have hlt1 : ∀ c ∈ ([pm, sm] : List Nat), c < acc.length := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> omega
    refine ⟨⟨[.andNode [pm, sm]] ++ ext2, by rw [hext2, List.append_assoc]⟩,
      by simp only [acc1, List.length_append, List.length_cons, List.length_nil] at hlen2 ⊢; omega,
      by simp [h2len], hinv2, fun q hq => ?_⟩
    rcases q with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      have hlen1 : acc.length < acc1.length := by simp [acc1]
      change acc.length < acc2.length ∧
        varsAt acc2 acc.length = varsAt acc (mapIdx.getD p 0) ∪ varsAt acc (mapIdx.getD s 0)
      refine ⟨by rw [hext2, List.length_append]; omega, ?_⟩
      rw [hext2, varsAt_append_prefix acc1 ext2 acc.length hlen1, varsAt_andNode hget1 hlt1]
      simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      change varsAt (acc ++ _) pm ∪ varsAt (acc ++ _) sm = _
      rw [varsAt_append_prefix acc _ pm hpLt, varsAt_append_prefix acc _ sm hsLt]
    | succ k' =>
      have hkR : k' < rest.length := Nat.lt_of_succ_lt_succ hidx
      have hm := hmem2 ⟨k', hkR⟩ (Nat.lt_of_succ_lt_succ hq)
      rcases helemOk rest[k'] (List.mem_cons_of_mem _ (List.getElem_mem hkR)) with ⟨h1, h2, _, _⟩
      refine ⟨hm.1, ?_⟩
      change varsAt acc2 (idxs2[k']'(Nat.lt_of_succ_lt_succ hq)) = _; rw [hm.2]
      change varsAt (acc ++ _) _ ∪ varsAt (acc ++ _) _ = _
      rw [varsAt_append_prefix acc _ _ h1, varsAt_append_prefix acc _ _ h2]; rfl

private theorem sddToDDNNFLoop_struct_spec {n : Nat} {T : Vtree n} {G : SDD n}
    (h : IsSDDRespecting T G) (k : Nat) (hk : k ≤ G.nodes.length) :
    let reach := sddReachableFrom G.nodes G.root
    let res := sddToDDNNFLoop G reach k [] []
    res.2.length = k ∧
    StructTableInv T res.1 ∧
    (∀ (i : Nat), i < k → ∀ (hi2 : i < res.2.length),
      let idx := res.2[i]'hi2
      idx < res.1.length ∧
      (i ∈ reach → ∀ w : Vtree n, RespectsSubtree G.nodes w i → varsAt res.1 idx ⊆ w.vars)) := by
  set reach := sddReachableFrom G.nodes G.root
  dsimp only
  induction k with
  | zero =>
    refine ⟨rfl, ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩, fun _ hi => by omega⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hmapLen, hinv0, hmapSpec⟩
    rcases hprev : sddToDDNNFLoop G reach k [] [] with ⟨acc0, map0⟩
    rw [hprev] at hmapLen hinv0 hmapSpec
    dsimp only at hmapLen hinv0 hmapSpec
    have hgetk : G.nodes[k]? = some (G.nodes[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hstepOld : ∀ (ext : List (NNFNode n)) (newIdx i : Nat) (hi : i < k)
        (hi2 : i < (map0 ++ [newIdx]).length),
        let idx := (map0 ++ [newIdx])[i]'hi2
        idx < (acc0 ++ ext).length ∧
        (i ∈ reach → ∀ w : Vtree n, RespectsSubtree G.nodes w i →
          varsAt (acc0 ++ ext) idx ⊆ w.vars) := by
      intro ext newIdx i hi hi2
      have hik' : i < map0.length := by omega
      have hm := hmapSpec i hi hik'
      have hidxEq : (map0 ++ [newIdx])[i]'hi2 = map0[i]'hik' := List.getElem_append_left hik'
      dsimp only; rw [hidxEq]
      refine ⟨by rw [List.length_append]; have := hm.1; omega, fun hir w hw => ?_⟩
      rw [varsAt_append_prefix acc0 ext _ hm.1]; exact hm.2 hir w hw
    by_cases hkr : k ∈ reach
    · cases hnd : G.nodes[k]? with
      | none => rw [hgetk] at hnd; cases hnd
      | some nd =>
        cases nd with
        | const b =>
          have hstep : sddToDDNNFLoop G reach (k + 1) [] [] =
              (acc0 ++ [.const b], map0 ++ [acc0.length]) := by
            simp [sddToDDNNFLoop, hprev, hkr, hnd]
          rw [hstep]
          have hgetNew : (acc0 ++ [.const b])[acc0.length]? = some (.const b) := by simp
          refine ⟨by simp [hmapLen],
            hinv0.push (.const b) (by intro _ h; cases h) (by intro _ h; cases h)
              (by intro _ _ h; cases h) (by intro _ _ h; cases h),
            fun i hi hi2 => ?_⟩
          by_cases hik : i < k
          · exact hstepOld [.const b] acc0.length i hik hi2
          · have hieq : i = k := by omega
            subst i
            have hgetEnd : (map0 ++ [acc0.length])[k]'hi2 = acc0.length := by
              rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
            dsimp only; rw [hgetEnd]
            exact ⟨by simp, fun _ _ _ => by rw [varsAt_const _ hgetNew]; exact Finset.empty_subset _⟩
        | lit var pos =>
          have hstep : sddToDDNNFLoop G reach (k + 1) [] [] =
              (acc0 ++ [.lit var pos], map0 ++ [acc0.length]) := by
            simp [sddToDDNNFLoop, hprev, hkr, hnd]
          rw [hstep]
          rcases respectsSubtree_of_mem_sddReachableFrom G.nodes G.root T h.2.2 k hkr with
            ⟨wk, hwkSub, hwkResp⟩
          rw [RespectsSubtree, hnd] at hwkResp
          have hvarInT : var ∈ T.vars := hwkSub.vars_subset hwkResp
          have hgetNew : (acc0 ++ [.lit var pos])[acc0.length]? = some (.lit var pos) := by simp
          refine ⟨by simp [hmapLen],
            hinv0.push (.lit var pos) (by intro _ h; cases h) (by intro _ h; cases h)
              (fun w' _ h => by cases h; exact hvarInT) (by intro _ _ h; cases h),
            fun i hi hi2 => ?_⟩
          by_cases hik : i < k
          · exact hstepOld [.lit var pos] acc0.length i hik hi2
          · have hieq : i = k := by omega
            subst i
            have hgetEnd : (map0 ++ [acc0.length])[k]'hi2 = acc0.length := by
              rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
            dsimp only; rw [hgetEnd]
            refine ⟨by simp, fun _ w hw => ?_⟩
            rw [RespectsSubtree, hnd] at hw
            rw [varsAt_lit _ hgetNew, Finset.singleton_subset_iff]; exact hw
        | decomp u elems =>
          rcases respectsSubtree_of_mem_sddReachableFrom G.nodes G.root T h.2.2 k hkr with
            ⟨wk, hwkSub, hwkResp⟩
          rw [RespectsSubtree, hnd] at hwkResp
          rcases hwkResp with ⟨huSub, l, r, rfl, helems, _⟩
          have hgetD : ∀ c (hc : c < k), map0.getD c 0 = map0[c]'(by omega) := fun c hc => by
            have hcM : c < map0.length := by omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcM]
          have helemReach : ∀ e ∈ elems, e.1 ∈ reach ∧ e.2 ∈ reach := fun e he => by
            rcases helems e he with ⟨hp, hs, _, _⟩
            exact sddReachableFrom_child G.nodes G.root k hkr (.node l r) elems hnd e he hp hs
          have helemOk : ∀ e ∈ elems,
              map0.getD e.1 0 < acc0.length ∧ map0.getD e.2 0 < acc0.length ∧
              varsAt acc0 (map0.getD e.1 0) ⊆ l.vars ∧ varsAt acc0 (map0.getD e.2 0) ⊆ r.vars := by
            intro e he
            rcases helems e he with ⟨hp, hs, hpl, hsr⟩
            obtain ⟨hrp, hrs⟩ := helemReach e he
            rw [hgetD e.1 hp, hgetD e.2 hs]
            have hmp := hmapSpec e.1 hp (by omega)
            have hms := hmapSpec e.2 hs (by omega)
            exact ⟨hmp.1, hms.1, hmp.2 hrp l hpl, hms.2 hrs r hsr⟩
          have happ := appendSDDElems_struct_spec acc0 map0 elems l r (huSub.trans hwkSub) hinv0 helemOk
          rcases hres1 : appendSDDElems acc0 map0 elems with ⟨acc1, andIdxs⟩
          rw [hres1] at happ
          rcases happ with ⟨⟨ext1, hext1⟩, _, handLen, hinv1, hmem1⟩
          dsimp only at hext1 handLen hinv1 hmem1
          have hstep : sddToDDNNFLoop G reach (k + 1) [] [] =
              (acc1 ++ [.orNode andIdxs], map0 ++ [acc1.length]) := by
            simp [sddToDDNNFLoop, hprev, hkr, hnd, hres1]
          rw [hstep]
          have handLt : ∀ c ∈ andIdxs, c < acc1.length := fun c hc => by
            rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
            exact (hmem1 ⟨idx, by omega⟩ hidx).1
          have hinv2 : StructTableInv T (acc1 ++ [.orNode andIdxs]) :=
            hinv1.push (.orNode andIdxs) handLt (by intro _ h; cases h)
              (by intro _ _ h; cases h) (by intro _ _ h; cases h)
          have hgetNew : (acc1 ++ [.orNode andIdxs])[acc1.length]? = some (.orNode andIdxs) := by simp
          refine ⟨by simp [hmapLen], hinv2, fun i hi hi2 => ?_⟩
          by_cases hik : i < k
          · have h12 : acc1 ++ [.orNode andIdxs] = acc0 ++ (ext1 ++ [.orNode andIdxs]) := by
              rw [hext1, List.append_assoc]
            rw [h12]; exact hstepOld (ext1 ++ [.orNode andIdxs]) acc1.length i hik hi2
          · have hieq : i = k := by omega
            subst i
            have hgetEnd : (map0 ++ [acc1.length])[k]'hi2 = acc1.length := by
              rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
            dsimp only; rw [hgetEnd]
            refine ⟨by simp, fun _ w hw => ?_⟩
            rw [RespectsSubtree, hnd] at hw
            rcases hw with ⟨huSubW, l', r', hlrEq, _, _⟩; cases hlrEq
            rw [varsAt_orNode hgetNew handLt]; intro var hvar
            rcases (mem_unionFinsets andIdxs _ var).1 hvar with ⟨c, hc, hvc⟩
            rcases List.getElem_of_mem hc with ⟨idx, hidx, rfl⟩
            have hidxE : idx < elems.length := by omega
            have hm := hmem1 ⟨idx, hidxE⟩ hidx
            rw [varsAt_append_prefix acc1 _ _ hm.1, hm.2, Finset.mem_union] at hvc
            rcases helems elems[idx] (List.getElem_mem hidxE) with ⟨hp, hs, hpl, hsr⟩
            obtain ⟨hrp, hrs⟩ := helemReach elems[idx] (List.getElem_mem hidxE)
            rw [hgetD _ hp, hgetD _ hs] at hvc
            rcases hvc with hvL | hvR
            · exact huSubW.vars_subset (Finset.mem_union_left _
                ((hmapSpec _ hp (by omega)).2 hrp l hpl hvL))
            · exact huSubW.vars_subset (Finset.mem_union_right _
                ((hmapSpec _ hs (by omega)).2 hrs r hsr hvR))
    · have hstep : sddToDDNNFLoop G reach (k + 1) [] [] =
          (acc0 ++ [.const false], map0 ++ [acc0.length]) := by
        simp [sddToDDNNFLoop, hprev, hkr]
      rw [hstep]
      refine ⟨by simp [hmapLen],
        hinv0.push (.const false) (by intro _ h; cases h) (by intro _ h; cases h)
          (by intro _ _ h; cases h) (by intro _ _ h; cases h),
        fun i hi hi2 => ?_⟩
      by_cases hik : i < k
      · exact hstepOld [.const false] acc0.length i hik hi2
      · have hieq : i = k := by omega
        subst i
        have hgetEnd : (map0 ++ [acc0.length])[k]'hi2 = acc0.length := by
          rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
        dsimp only; rw [hgetEnd]
        exact ⟨by simp, fun hir => absurd hir hkr⟩

/-- **Direct `XCD12` Bridge:** every vtree-respecting `SDD` (`IsSDDRespecting T G`) compiles via
`sddToDDNNF G` into an equivalent `IsStructDDNNF T` of size `≤ G.size` (`edgeSize ≤ 4 * G.size`). -/
theorem sddToDDNNF_isStructDDNNF {n : Nat} {T : Vtree n} {G : SDD n}
    (h : IsSDDRespecting T G) :
    IsStructDDNNF T (sddToDDNNF G) ∧
    (sddToDDNNF G).size ≤ G.size ∧
    (sddToDDNNF G).edgeSize ≤ 4 * G.size ∧
    ∀ x : Fin n → Bool, evalNNF (sddToDDNNF G) x = evalSDD G x := by
  have hsp := sddToDDNNF_spec h
  have hst := sddToDDNNFLoop_struct_spec h G.nodes.length (Nat.le_refl _)
  rcases hres : sddToDDNNFLoop G (sddReachableFrom G.nodes G.root) G.nodes.length [] [] with
    ⟨ns, mp⟩
  dsimp only at hst
  rw [hres] at hst
  rcases hst with ⟨_, hinv, _⟩
  have hEq : sddToDDNNF G = ⟨ns, mp.getD G.root 0⟩ := by simp [sddToDDNNF, hres]
  refine ⟨⟨hsp.1, ?_, h.1, ?_, ?_⟩, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
  · intro i kids hnd; rw [hEq] at hnd; exact hinv.bin i kids hnd
  · intro i w pos hnd; rw [hEq] at hnd; exact hinv.litIn i w pos hnd
  · intro i l r hnd; rw [hEq] at hnd
    rcases hinv.andSub i l r hnd with ⟨vL, vR, hsub, hl, hr⟩
    exact ⟨vL, vR, hsub, Or.inl ⟨by rw [hEq]; exact hl, by rw [hEq]; exact hr⟩⟩

/-! ## Section 2: Reachability Compaction & Simplicity Normalization (`Definition 13`) -/

/-- Downward-reachable vertex indices from vertex `i` in a topologically ordered `NNFNode n` table. -/
def nnfReachableFrom {n : Nat} (nodes : List (NNFNode n)) (i : Nat) : List Nat :=
  match nodes[i]? with
  | some (.andNode kids) | some (.orNode kids) =>
      i :: kids.flatMap fun c => if _hc : c < i then nnfReachableFrom nodes c else []
  | _ => [i]
termination_by i

/-- Every vertex `i` is reachable from itself under `nnfReachableFrom`. -/
theorem mem_nnfReachableFrom_self {n : Nat} (nodes : List (NNFNode n)) (i : Nat) :
    i ∈ nnfReachableFrom nodes i := by
  rw [nnfReachableFrom]; cases nodes[i]? with
  | none => simp
  | some nd => cases nd <;> simp

/-- Every vertex in `nnfReachableFrom nodes i` is at most `i`. -/
theorem nnfReachableFrom_le {n : Nat} (nodes : List (NNFNode n)) (i : Nat) :
    ∀ u ∈ nnfReachableFrom nodes i, u ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro u hu; rw [nnfReachableFrom] at hu
    cases hnd : nodes[i]? with
    | none => simp [hnd] at hu; omega
    | some nd =>
      cases nd with
      | const _ | lit _ _ => simp [hnd] at hu; omega
      | andNode kids | orNode kids =>
        simp only [hnd, List.mem_cons, List.mem_flatMap] at hu
        rcases hu with rfl | ⟨c, _, hc⟩
        · exact Nat.le_refl _
        · split_ifs at hc with hci
          · exact Nat.le_trans (ih c hci u hc) (Nat.le_of_lt hci)
          · cases hc

/-- Reachability is closed under taking strictly smaller children of `andNode` / `orNode`. -/
theorem nnfReachableFrom_child {n : Nat} (nodes : List (NNFNode n)) (i : Nat) :
    ∀ k ∈ nnfReachableFrom nodes i, ∀ nd : NNFNode n, nodes[k]? = some nd →
      ∀ c ∈ nd.children, c < k → c ∈ nnfReachableFrom nodes i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro k hk nd hnk c hc hck; rw [nnfReachableFrom] at hk ⊢
    cases hni : nodes[i]? with
    | none =>
      simp only [hni, List.mem_singleton] at hk; subst hk; rw [hni] at hnk; cases hnk
    | some ndi =>
      simp only [hni] at hk ⊢
      cases ndi with
      | const _ | lit _ _ =>
        simp only [List.mem_singleton] at hk; subst hk; rw [hni] at hnk; cases hnk
        simp [NNFNode.children] at hc
      | andNode kids =>
        rcases List.mem_cons.1 hk with rfl | hkChild
        · rw [hni, Option.some.injEq] at hnk; subst hnk
          exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, by simp [hck, mem_nnfReachableFrom_self]⟩)
        · rcases List.mem_flatMap.1 hkChild with ⟨c', hc', hkIn⟩
          split_ifs at hkIn with hc'i
          · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c', hc',
              by simp [hc'i]; exact ih c' hc'i k hkIn nd hnk c hc hck⟩)
          · cases hkIn
      | orNode kids =>
        rcases List.mem_cons.1 hk with rfl | hkChild
        · rw [hni, Option.some.injEq] at hnk; subst hnk
          exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, by simp [hck, mem_nnfReachableFrom_self]⟩)
        · rcases List.mem_flatMap.1 hkChild with ⟨c', hc', hkIn⟩
          split_ifs at hkIn with hc'i
          · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c', hc',
              by simp [hc'i]; exact ih c' hc'i k hkIn nd hnk c hc hck⟩)
          · cases hkIn

/-- Every vertex in `G.nodes` is downward-reachable from `G.root`. -/
def AllReachableNNF {n : Nat} (G : NNF n) : Prop :=
  ∀ i : Nat, i < G.nodes.length → i ∈ nnfReachableFrom G.nodes G.root

/-- Remaps child indices inside an `NNFNode n` using index table `mp`. -/
def remapNNFNode {n : Nat} (mp : List Nat) : NNFNode n → NNFNode n
  | .const b => .const b
  | .lit v pos => .lit v pos
  | .andNode kids => .andNode (kids.map fun c => mp.getD c 0)
  | .orNode kids => .orNode (kids.map fun c => mp.getD c 0)

/-- `remapNNFNode` preserves node arity identically. -/
@[simp] theorem remapNNFNode_arity {n : Nat} (mp : List Nat) (nd : NNFNode n) :
    (remapNNFNode mp nd).arity = nd.arity := by
  cases nd <;> simp [remapNNFNode, NNFNode.arity]

/-- `remapNNFNode` agrees when `mp` is extended by appending entries after `k` whenever all
children of `nd` are `< k`. -/
theorem remapNNFNode_append_eq {n : Nat} (mp ext : List Nat) (nd : NNFNode n)
    (hlt : ∀ c ∈ nd.children, c < mp.length) :
    remapNNFNode (mp ++ ext) nd = remapNNFNode mp nd := by
  cases nd with
  | const _ | lit _ _ => rfl
  | andNode kids =>
    simp only [remapNNFNode, NNFNode.andNode.injEq]
    refine List.map_congr_left fun c hc => ?_
    have hcm := hlt c hc
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hcm]
  | orNode kids =>
    simp only [remapNNFNode, NNFNode.orNode.injEq]
    refine List.map_congr_left fun c hc => ?_
    have hcm := hlt c hc
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hcm]

/-- Bottom-up loop for `compactReachableNNF` keeping only vertices in `reach`. -/
def compactReachableLoop {n : Nat} (G : NNF n) (reach : List Nat) :
    Nat → List (NNFNode n) × List Nat
  | 0 => ([], [])
  | k + 1 =>
      let (acc0, map0) := compactReachableLoop G reach k
      if k ∈ reach then
        let nd' := match G.nodes[k]? with
          | some nd => remapNNFNode map0 nd
          | none => .const false
        (acc0 ++ [nd'], map0 ++ [acc0.length])
      else
        (acc0, map0 ++ [0])

/-- Compacts a `WellFormed` `NNF n` to vertices downward-reachable from `G.root`. -/
def compactReachableNNF {n : Nat} (G : NNF n) : NNF n :=
  let reach := nnfReachableFrom G.nodes G.root
  let (acc, mapIdx) := compactReachableLoop G reach G.nodes.length
  ⟨acc, mapIdx.getD G.root 0⟩

/-- Specification of `compactReachableLoop` preserving node syntax, semantics, variable support,
arities, and vertex origin correspondence. -/
theorem compactReachableLoop_spec {n : Nat} {G : NNF n} (hwf : WellFormed G)
    (k : Nat) (hk : k ≤ G.nodes.length) :
    let reach := nnfReachableFrom G.nodes G.root
    let res := compactReachableLoop G reach k
    res.2.length = k ∧
    res.1.length ≤ k ∧
    (res.1.map NNFNode.arity).sum ≤ ((G.nodes.take k).map NNFNode.arity).sum ∧
    (∀ (i : Nat) (nd : NNFNode n), res.1[i]? = some nd → ∀ c ∈ nd.children, c < i) ∧
    (∀ (i : Nat), i < k → ∀ (hi2 : i < res.2.length), i ∈ reach →
      let idx := res.2[i]'hi2
      idx < res.1.length ∧
      res.1[idx]? = (G.nodes[i]?).map (remapNNFNode res.2) ∧
      (∀ x, evalAt res.1 x idx = evalAt G.nodes x i) ∧
      varsAt res.1 idx = varsAt G.nodes i) ∧
    (∀ idx : Nat, idx < res.1.length → ∃ i : Nat, i < k ∧ i ∈ reach ∧
      ∃ hi2 : i < res.2.length, res.2[i]'hi2 = idx) := by
  set reach := nnfReachableFrom G.nodes G.root
  induction k with
  | zero =>
    dsimp only
    refine ⟨rfl, Nat.le_refl _, by simp [compactReachableLoop], ?_, ?_, ?_⟩
    · intro i nd h; simp [compactReachableLoop] at h
    · intro i hi; omega
    · intro idx h; simp [compactReachableLoop] at h
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hmapLen, hlenLe, harLe, hwf0, hspec0, horig0⟩
    rcases hprev : compactReachableLoop G reach k with ⟨acc0, map0⟩
    rw [hprev] at hmapLen hlenLe harLe hwf0 hspec0 horig0
    dsimp only at hmapLen hlenLe harLe hwf0 hspec0 horig0
    have hsumTake : ((G.nodes.take (k + 1)).map NNFNode.arity).sum =
        ((G.nodes.take k).map NNFNode.arity).sum + (G.nodes[k]'(by omega)).arity := by
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append]; simp
    have hgetk : G.nodes[k]? = some (G.nodes[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hremapExt : ∀ {i : Nat} {nd : NNFNode n} (ext : List Nat),
        i < k → G.nodes[i]? = some nd → remapNNFNode (map0 ++ ext) nd = remapNNFNode map0 nd := by
      intro i nd ext hi hnd
      exact remapNNFNode_append_eq map0 ext nd fun c hc => by
        have := hwf.2 i nd hnd c hc; omega
    by_cases hkr : k ∈ reach
    · let nd' := match G.nodes[k]? with
        | some nd => remapNNFNode map0 nd
        | none => .const false
      have hstep : compactReachableLoop G reach (k + 1) =
          (acc0 ++ [nd'], map0 ++ [acc0.length]) := by
        simp [compactReachableLoop, hprev, hkr, nd']
      dsimp only; rw [hstep]
      have hgetNew : (acc0 ++ [nd'])[acc0.length]? = some nd' := by simp
      have harNd : nd'.arity = (G.nodes[k]'(by omega)).arity := by
        cases hgk : G.nodes[k]? with
        | none => rw [hgetk] at hgk; cases hgk
        | some nd =>
          have hndEq : G.nodes[k]'(by omega) = nd := by rw [hgetk, Option.some.injEq] at hgk; exact hgk
          rw [hndEq]; dsimp only [nd']; rw [hgk]; simp
      have hchildLt : ∀ c ∈ nd'.children, c < acc0.length := by
        cases hgk : G.nodes[k]? with
        | none => rw [hgetk] at hgk; cases hgk
        | some nd =>
          have hch := hwf.2 k nd hgk
          dsimp only [nd']; rw [hgk]
          cases nd with
          | const _ | lit _ _ => simp [remapNNFNode, NNFNode.children]
          | andNode kids | orNode kids =>
            intro c hc
            simp only [remapNNFNode, NNFNode.children, List.mem_map] at hc
            rcases hc with ⟨d, hd, rfl⟩
            have hdLt : d < k := hch d hd
            have hdR : d ∈ reach := nnfReachableFrom_child G.nodes G.root k hkr _ hgk d hd hdLt
            have hm := hspec0 d hdLt (by omega) hdR
            have hgetD : map0.getD d 0 = map0[d]'(by omega) := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : d < map0.length)]
            rw [hgetD]; exact hm.1
      have hwf1 : ∀ (i : Nat) (nd : NNFNode n), (acc0 ++ [nd'])[i]? = some nd → ∀ c ∈ nd.children, c < i := by
        intro i nd hnd c hc
        by_cases hi : i < acc0.length
        · rw [List.getElem?_append_left hi] at hnd; exact hwf0 i nd hnd c hc
        · have hieq : i = acc0.length := by
            by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hnd; cases hnd
          subst i; rw [hgetNew, Option.some.injEq] at hnd; subst hnd; exact hchildLt c hc
      refine ⟨by simp [hmapLen], by simp; omega,
        by rw [hsumTake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, harNd]; omega,
        hwf1, fun i hi hi2 hir => ?_, fun idx hidx => ?_⟩
      · by_cases hik : i < k
        · have hi0 : i < map0.length := by omega
          have hm := hspec0 i hik hi0 hir
          have hidxEq : (map0 ++ [acc0.length])[i]'hi2 = map0[i]'hi0 := List.getElem_append_left hi0
          dsimp only; rw [hidxEq]
          refine ⟨by simp; omega, ?_, fun x => by rw [evalAt_append_prefix acc0 _ x _ hm.1, hm.2.2.1],
            by rw [varsAt_append_prefix acc0 _ _ hm.1, hm.2.2.2]⟩
          rw [List.getElem?_append_left hm.1, hm.2.1]
          cases hgi : G.nodes[i]? with
          | none => rfl
          | some nd => simp only [Option.map_some, Option.some.injEq]; exact (hremapExt _ hik hgi).symm
        · have hieq : i = k := by omega
          subst i
          have hgetEnd : (map0 ++ [acc0.length])[k]'hi2 = acc0.length := by
            rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
          dsimp only; rw [hgetEnd]
          have hgetNode : (acc0 ++ [nd'])[acc0.length]? =
              (G.nodes[k]?).map (remapNNFNode (map0 ++ [acc0.length])) := by
            rw [hgetNew]
            cases hgk : G.nodes[k]? with
            | none => rw [hgetk] at hgk; cases hgk
            | some nd =>
              simp only [Option.map_some, Option.some.injEq]
              dsimp only [nd']; rw [hgk]
              exact (remapNNFNode_append_eq map0 [acc0.length] nd
                (fun c hc => by have := hwf.2 k nd hgk c hc; omega)).symm
          refine ⟨by simp, hgetNode, fun x => ?_, ?_⟩
          · cases hgk : G.nodes[k]? with
            | none => rw [hgetk] at hgk; cases hgk
            | some nd =>
              have hnd' : nd' = remapNNFNode map0 nd := by dsimp only [nd']; rw [hgk]
              have hgetK' : (acc0 ++ [nd'])[acc0.length]? = some (remapNNFNode map0 nd) := by
                rw [hgetNew, hnd']
              have hch := hwf.2 k nd hgk
              cases nd with
              | const b =>
                simp only [remapNNFNode] at hgetK'
                rw [evalAt_const _ _ hgetK', evalAt_const _ _ hgk]
              | lit v pos =>
                simp only [remapNNFNode] at hgetK'
                rw [evalAt_lit _ _ hgetK', evalAt_lit _ _ hgk]
              | andNode kids =>
                simp only [remapNNFNode] at hgetK'
                have hltNew : ∀ c ∈ kids.map (fun c => map0.getD c 0), c < acc0.length := by
                  have h' := hchildLt; rw [hnd', remapNNFNode] at h'; exact h'
                rw [evalAt_andNode hgetK' hltNew, evalAt_andNode hgk hch, List.all_map]
                apply Bool.eq_iff_iff.2; simp only [List.all_eq_true, Function.comp_apply]
                constructor <;> intro hAll c hc
                · have hck := hch c hc
                  have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
                  have hm := hspec0 c hck (by omega) hcR
                  have hgetD : map0.getD c 0 = map0[c]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < map0.length)]
                  have h1 := hAll c hc; rw [hgetD, evalAt_append_prefix acc0 _ x _ hm.1, hm.2.2.1] at h1
                  exact h1
                · have hck := hch c hc
                  have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
                  have hm := hspec0 c hck (by omega) hcR
                  have hgetD : map0.getD c 0 = map0[c]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < map0.length)]
                  rw [hgetD, evalAt_append_prefix acc0 _ x _ hm.1, hm.2.2.1]; exact hAll c hc
              | orNode kids =>
                simp only [remapNNFNode] at hgetK'
                have hltNew : ∀ c ∈ kids.map (fun c => map0.getD c 0), c < acc0.length := by
                  have h' := hchildLt; rw [hnd', remapNNFNode] at h'; exact h'
                rw [evalAt_orNode hgetK' hltNew, evalAt_orNode hgk hch, List.any_map]
                apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Function.comp_apply]
                constructor <;> rintro ⟨c, hc, hval⟩
                · have hck := hch c hc
                  have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
                  have hm := hspec0 c hck (by omega) hcR
                  have hgetD : map0.getD c 0 = map0[c]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < map0.length)]
                  rw [hgetD, evalAt_append_prefix acc0 _ x _ hm.1, hm.2.2.1] at hval; exact ⟨c, hc, hval⟩
                · have hck := hch c hc
                  have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
                  have hm := hspec0 c hck (by omega) hcR
                  have hgetD : map0.getD c 0 = map0[c]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < map0.length)]
                  exact ⟨c, hc, by rw [hgetD, evalAt_append_prefix acc0 _ x _ hm.1, hm.2.2.1]; exact hval⟩
          · cases hgk : G.nodes[k]? with
            | none => rw [hgetk] at hgk; cases hgk
            | some nd =>
              have hnd' : nd' = remapNNFNode map0 nd := by dsimp only [nd']; rw [hgk]
              have hgetK' : (acc0 ++ [nd'])[acc0.length]? = some (remapNNFNode map0 nd) := by
                rw [hgetNew, hnd']
              have hch := hwf.2 k nd hgk
              cases nd with
              | const b =>
                simp only [remapNNFNode] at hgetK'
                rw [varsAt_const _ hgetK', varsAt_const _ hgk]
              | lit v pos =>
                simp only [remapNNFNode] at hgetK'
                rw [varsAt_lit _ hgetK', varsAt_lit _ hgk]
              | andNode kids =>
                simp only [remapNNFNode] at hgetK'
                have hltNew : ∀ c ∈ kids.map (fun c => map0.getD c 0), c < acc0.length := by
                  have h' := hchildLt; rw [hnd', remapNNFNode] at h'; exact h'
                rw [varsAt_andNode hgetK' hltNew, varsAt_andNode hgk hch]
                ext w; simp only [mem_unionFinsets, List.mem_map]
                constructor
                · rintro ⟨d, ⟨c, hc, rfl⟩, hw⟩
                  have hck := hch c hc
                  have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
                  have hm := hspec0 c hck (by omega) hcR
                  have hgetD : map0.getD c 0 = map0[c]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < map0.length)]
                  rw [hgetD, varsAt_append_prefix acc0 _ _ hm.1, hm.2.2.2] at hw
                  exact ⟨c, hc, hw⟩
                · rintro ⟨c, hc, hw⟩
                  have hck := hch c hc
                  have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
                  have hm := hspec0 c hck (by omega) hcR
                  have hgetD : map0.getD c 0 = map0[c]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < map0.length)]
                  exact ⟨map0.getD c 0, ⟨c, hc, rfl⟩,
                    by rw [hgetD, varsAt_append_prefix acc0 _ _ hm.1, hm.2.2.2]; exact hw⟩
              | orNode kids =>
                simp only [remapNNFNode] at hgetK'
                have hltNew : ∀ c ∈ kids.map (fun c => map0.getD c 0), c < acc0.length := by
                  have h' := hchildLt; rw [hnd', remapNNFNode] at h'; exact h'
                rw [varsAt_orNode hgetK' hltNew, varsAt_orNode hgk hch]
                ext w; simp only [mem_unionFinsets, List.mem_map]
                constructor
                · rintro ⟨d, ⟨c, hc, rfl⟩, hw⟩
                  have hck := hch c hc
                  have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
                  have hm := hspec0 c hck (by omega) hcR
                  have hgetD : map0.getD c 0 = map0[c]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < map0.length)]
                  rw [hgetD, varsAt_append_prefix acc0 _ _ hm.1, hm.2.2.2] at hw
                  exact ⟨c, hc, hw⟩
                · rintro ⟨c, hc, hw⟩
                  have hck := hch c hc
                  have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
                  have hm := hspec0 c hck (by omega) hcR
                  have hgetD : map0.getD c 0 = map0[c]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < map0.length)]
                  exact ⟨map0.getD c 0, ⟨c, hc, rfl⟩,
                    by rw [hgetD, varsAt_append_prefix acc0 _ _ hm.1, hm.2.2.2]; exact hw⟩
      · by_cases hidx0 : idx < acc0.length
        · rcases horig0 idx hidx0 with ⟨i, hik, hir, hi0, heq⟩
          refine ⟨i, by omega, hir, by simp; omega, ?_⟩
          rw [List.getElem_append_left hi0]; exact heq
        · have hieq : idx = acc0.length := by simp at hidx; omega
          subst idx
          refine ⟨k, Nat.lt_succ_self k, hkr, by simp [hmapLen], ?_⟩
          rw [List.getElem_append_right (by omega : map0.length ≤ k)]; simp [hmapLen]
    · have hstep : compactReachableLoop G reach (k + 1) = (acc0, map0 ++ [0]) := by
        simp [compactReachableLoop, hprev, hkr]
      dsimp only; rw [hstep]
      refine ⟨by simp [hmapLen], Nat.le_trans hlenLe (Nat.le_succ k),
        by change (acc0.map NNFNode.arity).sum ≤ _; rw [hsumTake]; omega,
        hwf0, fun i hi hi2 hir => ?_, fun idx hidx => ?_⟩
      · have hik : i < k := by
          by_contra hge; have : i = k := by omega
          subst this; exact hkr hir
        have hi0 : i < map0.length := by omega
        have hm := hspec0 i hik hi0 hir
        have hidxEq : (map0 ++ [0])[i]'hi2 = map0[i]'hi0 := List.getElem_append_left hi0
        dsimp only; rw [hidxEq]
        refine ⟨hm.1, ?_, hm.2.2⟩
        rw [hm.2.1]
        cases hgi : G.nodes[i]? with
        | none => rfl
        | some nd => simp only [Option.map_some, Option.some.injEq]; exact (hremapExt _ hik hgi).symm
      · rcases horig0 idx hidx with ⟨i, hik, hir, hi0, heq⟩
        refine ⟨i, by omega, hir, by simp; omega, ?_⟩
        rw [List.getElem_append_left hi0]; exact heq

/-- Reachability map correspondence for `compactReachableNNF`: if `u ∈ nnfReachableFrom G.nodes k`
and `k ∈ nnfReachableFrom G.nodes G.root`, then `mp[u] ∈ nnfReachableFrom nodes' mp[k]`. -/
private theorem compactReachable_mem_reach {n : Nat} {G : NNF n}
    {mp : List Nat} {nodes' : List (NNFNode n)}
    (hmpLen : mp.length = G.nodes.length)
    (hwf' : ∀ (i : Nat) (nd : NNFNode n), nodes'[i]? = some nd → ∀ c ∈ nd.children, c < i)
    (hchar : ∀ (i : Nat) (hi : i < G.nodes.length), i ∈ nnfReachableFrom G.nodes G.root →
      nodes'[mp[i]'(hmpLen ▸ hi)]? = (G.nodes[i]?).map (remapNNFNode mp))
    (k : Nat) (hk : k < G.nodes.length) (hkR : k ∈ nnfReachableFrom G.nodes G.root)
    {u : Nat} (hu : u ∈ nnfReachableFrom G.nodes k) :
    ∃ (huLt : u < G.nodes.length),
      mp[u]'(hmpLen ▸ huLt) ∈ nnfReachableFrom nodes' (mp[k]'(hmpLen ▸ hk)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have huLe : u ≤ k := nnfReachableFrom_le G.nodes k u hu
    have huLt : u < G.nodes.length := Nat.lt_of_le_of_lt huLe hk
    refine ⟨huLt, ?_⟩
    rw [nnfReachableFrom] at hu ⊢
    have hgetK : G.nodes[k]? = some (G.nodes[k]'hk) := List.getElem?_eq_getElem hk
    have hchK := hchar k hk hkR
    rw [hgetK, Option.map_some] at hchK
    rw [hchK]
    cases hgk : G.nodes[k]'hk with
    | const _ | lit _ _ =>
      rw [hgk] at hgetK; simp only [hgetK, List.mem_singleton] at hu; subst hu
      simp [remapNNFNode]
    | andNode kids =>
      rw [hgk] at hgetK; simp only [hgetK, List.mem_cons, List.mem_flatMap] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      · exact List.mem_cons_self ..
      · split_ifs at huc with hck
        · have hcR := nnfReachableFrom_child G.nodes G.root k hkR _ hgetK c hc hck
          obtain ⟨_, hm⟩ := ih c hck (Nat.lt_trans hck hk) hcR huc
          have hcM : c < mp.length := hmpLen ▸ Nat.lt_trans hck hk
          have hgetD : mp.getD c 0 = mp[c]'hcM := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcM]
          have hlt : mp[c]'hcM < mp[k]'(hmpLen ▸ hk) := by
            have hmemC : mp[c]'hcM ∈ NNFNode.children (remapNNFNode mp (NNFNode.andNode kids : NNFNode n)) := by
              simp only [remapNNFNode, NNFNode.children, List.mem_map]
              exact ⟨c, hc, hgetD⟩
            exact hwf' _ _ hchK _ (by simpa [hgk] using hmemC)
          simp only [remapNNFNode, List.mem_cons, List.mem_flatMap]
          right
          refine ⟨mp.getD c 0, List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩
          rw [hgetD]; simp [hlt, hm]
        · cases huc
    | orNode kids =>
      rw [hgk] at hgetK; simp only [hgetK, List.mem_cons, List.mem_flatMap] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      · exact List.mem_cons_self ..
      · split_ifs at huc with hck
        · have hcR := nnfReachableFrom_child G.nodes G.root k hkR _ hgetK c hc hck
          obtain ⟨_, hm⟩ := ih c hck (Nat.lt_trans hck hk) hcR huc
          have hcM : c < mp.length := hmpLen ▸ Nat.lt_trans hck hk
          have hgetD : mp.getD c 0 = mp[c]'hcM := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcM]
          have hlt : mp[c]'hcM < mp[k]'(hmpLen ▸ hk) := by
            have hmemC : mp[c]'hcM ∈ NNFNode.children (remapNNFNode mp (NNFNode.orNode kids : NNFNode n)) := by
              simp only [remapNNFNode, NNFNode.children, List.mem_map]
              exact ⟨c, hc, hgetD⟩
            exact hwf' _ _ hchK _ (by simpa [hgk] using hmemC)
          simp only [remapNNFNode, List.mem_cons, List.mem_flatMap]
          right
          refine ⟨mp.getD c 0, List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩
          rw [hgetD]; simp [hlt, hm]
        · cases huc

/-- Complete specification of `compactReachableNNF`: preserves `IsStructDDNNF T`, `IsSmooth`,
`evalNNF`, `varsNNF`, shrinks size/edgeSize, establishes `AllReachableNNF`, and links every
vertex in `G'` to its reachable origin vertex in `G`. -/
theorem compactReachableNNF_spec {n : Nat} {T : Vtree n} {G : NNF n}
    (h : IsStructDDNNF T G) :
    let G' := compactReachableNNF G
    IsStructDDNNF T G' ∧ AllReachableNNF G' ∧
    G'.size ≤ G.size ∧ G'.edgeSize ≤ G.edgeSize ∧
    (IsSmooth G → IsSmooth G') ∧
    (∀ x, evalNNF G' x = evalNNF G x) ∧
    varsNNF G' = varsNNF G ∧
    (∀ i : Nat, i < G'.nodes.length → ∃ orig : Nat, orig < G.nodes.length ∧
      orig ∈ nnfReachableFrom G.nodes G.root ∧
      (∀ x, evalAt G'.nodes x i = evalAt G.nodes x orig) ∧
      varsAt G'.nodes i = varsAt G.nodes orig ∧
      G'.nodes[i]? = (G.nodes[orig]?).map
        (remapNNFNode (compactReachableLoop G (nnfReachableFrom G.nodes G.root) G.nodes.length).2)) ∧
    (∀ orig : Nat, orig < G.nodes.length → orig ∈ nnfReachableFrom G.nodes G.root →
      let mp := (compactReachableLoop G (nnfReachableFrom G.nodes G.root) G.nodes.length).2
      mp.getD orig 0 < G'.nodes.length ∧
      G'.nodes[mp.getD orig 0]? = (G.nodes[orig]?).map (remapNNFNode mp)) := by
  have hwf := h.1.1
  have hsp := compactReachableLoop_spec hwf G.nodes.length (Nat.le_refl _)
  rcases hres : compactReachableLoop G (nnfReachableFrom G.nodes G.root) G.nodes.length with ⟨acc, mp⟩
  dsimp only at hsp
  rw [hres] at hsp
  rcases hsp with ⟨hmpLen, hlenLe, harLe, hwfAcc, hspec, horig⟩
  dsimp only at hmpLen hlenLe harLe hwfAcc hspec horig
  have htake : G.nodes.take G.nodes.length = G.nodes := List.take_length
  rw [htake] at harLe
  have hrootR : G.root ∈ nnfReachableFrom G.nodes G.root := mem_nnfReachableFrom_self G.nodes G.root
  have hgetD : ∀ c (hc : c < G.nodes.length), mp.getD c 0 = mp[c]'(by omega) := fun c hc => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < mp.length)]
  have hrootSpec := hspec G.root hwf.1 (by rw [hmpLen]; exact hwf.1) hrootR
  have hG'eq : compactReachableNNF G = ⟨acc, mp.getD G.root 0⟩ := by simp [compactReachableNNF, hres]
  have hwfG' : WellFormed (compactReachableNNF G) := by
    rw [hG'eq]; refine ⟨?_, hwfAcc⟩
    change mp.getD G.root 0 < acc.length; rw [hgetD G.root hwf.1]; exact hrootSpec.1
  have hbinG' : BinaryAndNNF (compactReachableNNF G) := by
    intro i kids hnd; rw [hG'eq] at hnd
    have hiLt : i < acc.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
    rcases horig i hiLt with ⟨orig, horigLt, horigR, horigMp, hmpEq⟩
    have hm := hspec orig horigLt horigMp horigR
    dsimp only at hnd; rw [← hmpEq, hm.2.1] at hnd
    cases hgo : G.nodes[orig]? with
    | none => rw [hgo] at hnd; cases hnd
    | some nd =>
      rw [hgo, Option.map_some, Option.some.injEq] at hnd
      cases nd with
      | const _ | lit _ _ | orNode _ => simp [remapNNFNode] at hnd
      | andNode ks =>
        simp only [remapNNFNode, NNFNode.andNode.injEq] at hnd
        rcases h.2.1 orig ks hgo with ⟨l, r, rfl⟩
        rw [← hnd]; exact ⟨mp.getD l 0, mp.getD r 0, rfl⟩
  have hrespG' : RespectsVtree T (compactReachableNNF G) := by
    refine ⟨h.2.2.1, fun i w pos hnd => ?_, fun i l r hnd => ?_⟩
    · rw [hG'eq] at hnd
      have hiLt : i < acc.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
      rcases horig i hiLt with ⟨orig, horigLt, horigR, horigMp, hmpEq⟩
      have hm := hspec orig horigLt horigMp horigR
      dsimp only at hnd; rw [← hmpEq, hm.2.1] at hnd
      cases hgo : G.nodes[orig]? with
      | none => rw [hgo] at hnd; cases hnd
      | some nd =>
        rw [hgo, Option.map_some, Option.some.injEq] at hnd
        cases nd with
        | const _ | andNode _ | orNode _ => simp [remapNNFNode] at hnd
        | lit w0 pos0 =>
          simp only [remapNNFNode, NNFNode.lit.injEq] at hnd; obtain ⟨hwEq, _⟩ := hnd
          rw [← hwEq]; exact h.2.2.2.1 orig w0 pos0 hgo
    · rw [hG'eq] at hnd
      have hiLt : i < acc.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
      rcases horig i hiLt with ⟨orig, horigLt, horigR, horigMp, hmpEq⟩
      have hm := hspec orig horigLt horigMp horigR
      dsimp only at hnd; rw [← hmpEq, hm.2.1] at hnd
      cases hgo : G.nodes[orig]? with
      | none => rw [hgo] at hnd; cases hnd
      | some nd =>
        rw [hgo, Option.map_some, Option.some.injEq] at hnd
        cases nd with
        | const _ | lit _ _ | orNode _ => simp [remapNNFNode] at hnd
        | andNode ks =>
          rcases h.2.1 orig ks hgo with ⟨l0, r0, rfl⟩
          simp only [remapNNFNode, List.map_cons, List.map_nil, NNFNode.andNode.injEq,
            List.cons.injEq, and_true] at hnd
          rcases hnd with ⟨hlEq, hrEq⟩
          have hch := hwf.2 orig (.andNode [l0, r0]) hgo
          have hlLt := hch l0 (List.mem_cons_self ..)
          have hrLt := hch r0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hlR := nnfReachableFrom_child G.nodes G.root orig horigR _ hgo l0 (List.mem_cons_self ..) hlLt
          have hrR := nnfReachableFrom_child G.nodes G.root orig horigR _ hgo r0
            (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hrLt
          have hml := hspec l0 (Nat.lt_trans hlLt horigLt) (by omega) hlR
          have hmr := hspec r0 (Nat.lt_trans hrLt horigLt) (by omega) hrR
          have hlVars : varsAt (compactReachableNNF G).nodes l = varsAt G.nodes l0 := by
            rw [hG'eq, ← hlEq, hgetD l0 (Nat.lt_trans hlLt horigLt)]; exact hml.2.2.2
          have hrVars : varsAt (compactReachableNNF G).nodes r = varsAt G.nodes r0 := by
            rw [hG'eq, ← hrEq, hgetD r0 (Nat.lt_trans hrLt horigLt)]; exact hmr.2.2.2
          rw [hlVars, hrVars]
          exact h.2.2.2.2 orig l0 r0 hgo
  have hdetG' : IsDeterministic (compactReachableNNF G) := by
    intro i kids hnd p q hpq x
    rw [hG'eq] at hnd
    have hiLt : i < acc.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
    rcases horig i hiLt with ⟨orig, horigLt, horigR, horigMp, hmpEq⟩
    have hm := hspec orig horigLt horigMp horigR
    dsimp only at hnd; rw [← hmpEq, hm.2.1] at hnd
    cases hgo : G.nodes[orig]? with
    | none => rw [hgo] at hnd; cases hnd
    | some nd =>
      rw [hgo, Option.map_some, Option.some.injEq] at hnd
      cases nd with
      | const _ | lit _ _ | andNode _ => simp [remapNNFNode] at hnd
      | orNode ks =>
        simp only [remapNNFNode, NNFNode.orNode.injEq] at hnd
        have hlenEq : kids.length = ks.length := by rw [← hnd, List.length_map]
        have hpKs : p.val < ks.length := hlenEq ▸ p.isLt
        have hqKs : q.val < ks.length := hlenEq ▸ q.isLt
        have hch := hwf.2 orig (.orNode ks) hgo
        have hpLt := hch ks[p.val] (List.getElem_mem hpKs)
        have hqLt := hch ks[q.val] (List.getElem_mem hqKs)
        have hpR := nnfReachableFrom_child G.nodes G.root orig horigR _ hgo _ (List.getElem_mem hpKs) hpLt
        have hqR := nnfReachableFrom_child G.nodes G.root orig horigR _ hgo _ (List.getElem_mem hqKs) hqLt
        have hmpP := hspec _ (Nat.lt_trans hpLt horigLt) (by omega) hpR
        have hmpQ := hspec _ (Nat.lt_trans hqLt horigLt) (by omega) hqR
        have hpKid : kids[p] = mp[ks[p.val]]'(by omega) := by
          change kids[p.val]'p.isLt = _
          simp only [← hnd, List.getElem_map]
          exact hgetD _ (Nat.lt_trans hpLt horigLt)
        have hqKid : kids[q] = mp[ks[q.val]]'(by omega) := by
          change kids[q.val]'q.isLt = _
          simp only [← hnd, List.getElem_map]
          exact hgetD _ (Nat.lt_trans hqLt horigLt)
        rw [hG'eq]; dsimp only
        rw [hpKid, hqKid, hmpP.2.2.1 x, hmpQ.2.2.1 x]
        exact h.1.2.2 orig ks hgo ⟨p.val, hpKs⟩ ⟨q.val, hqKs⟩ hpq x
  have hdecG' : IsDecomposable (compactReachableNNF G) :=
    isDecomposable_of_respectsVtree hbinG' hrespG'
  have hreachG' : AllReachableNNF (compactReachableNNF G) := by
    intro idx hidx
    rw [hG'eq] at hidx ⊢
    rcases horig idx hidx with ⟨orig, horigLt, horigR, horigMp, hmpEq⟩
    have hcm := compactReachable_mem_reach hmpLen hwfAcc
      (fun j hj hjR => (hspec j hj (by omega) hjR).2.1) G.root hwf.1 hrootR horigR
    rw [← hmpEq, hgetD G.root hwf.1]; exact hcm.2
  refine ⟨⟨⟨hwfG', hdecG', hdetG'⟩, hbinG', hrespG'⟩, hreachG', ?_, ?_, ?_, fun x => ?_, ?_, ?_, ?_⟩
  · rw [hG'eq]; exact hlenLe
  · rw [hG'eq]
    change acc.length + (acc.map NNFNode.arity).sum ≤ G.nodes.length + (G.nodes.map NNFNode.arity).sum
    omega
  · intro hsm i kids hnd c hc
    rw [hG'eq] at hnd ⊢
    have hiLt : i < acc.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
    rcases horig i hiLt with ⟨orig, horigLt, horigR, horigMp, hmpEq⟩
    have hm := hspec orig horigLt horigMp horigR
    dsimp only at hnd; rw [← hmpEq, hm.2.1] at hnd
    cases hgo : G.nodes[orig]? with
    | none => rw [hgo] at hnd; cases hnd
    | some nd =>
      rw [hgo, Option.map_some, Option.some.injEq] at hnd
      cases nd with
      | const _ | lit _ _ | andNode _ => simp [remapNNFNode] at hnd
      | orNode ks =>
        simp only [remapNNFNode, NNFNode.orNode.injEq] at hnd
        rw [← hnd, List.mem_map] at hc
        rcases hc with ⟨d, hd, rfl⟩
        have hdLt := hwf.2 orig (.orNode ks) hgo d hd
        have hdR := nnfReachableFrom_child G.nodes G.root orig horigR _ hgo d hd hdLt
        have hmd := hspec d (Nat.lt_trans hdLt horigLt) (by omega) hdR
        rw [hgetD d (Nat.lt_trans hdLt horigLt), hmd.2.2.2, ← hmpEq, hm.2.2.2]
        exact hsm orig ks hgo d hd
  · rw [hG'eq]; change evalAt acc x (mp.getD G.root 0) = evalAt G.nodes x G.root
    rw [hgetD G.root hwf.1]; exact hrootSpec.2.2.1 x
  · rw [hG'eq]; change varsAt acc (mp.getD G.root 0) = varsAt G.nodes G.root
    rw [hgetD G.root hwf.1]; exact hrootSpec.2.2.2
  · intro i hi
    rw [hG'eq] at hi ⊢
    rcases horig i hi with ⟨orig, horigLt, horigR, horigMp, hmpEq⟩
    have hm := hspec orig horigLt horigMp horigR
    refine ⟨orig, horigLt, horigR, fun x => ?_, ?_, ?_⟩
    · rw [← hmpEq]; exact hm.2.2.1 x
    · rw [← hmpEq]; exact hm.2.2.2
    · rw [← hmpEq, hm.2.1]
  · intro orig horigLt horigR
    have hm := hspec orig horigLt (by omega) horigR
    rw [hG'eq]; dsimp only
    rw [hgetD orig horigLt]; exact ⟨hm.1, hm.2.1⟩

/-- **Definition 13 (`Bollig–Farenholtz §4.2` Simplicity):** an `NNF` DAG is simple iff either it is
a single constant root `⟨[.const b], 0⟩`, or it is well-formed and all-reachable with no `.const`
vertices, every `orNode` having `≥ 2` non-`orNode` children, and every vertex satisfiable with
nonempty variable support. -/
def IsSimpleNNF {n : Nat} (G : NNF n) : Prop :=
  (∃ b : Bool, G = ⟨[.const b], 0⟩) ∨
  (WellFormed G ∧ AllReachableNNF G ∧
    (∀ (i : Nat) (nd : NNFNode n), G.nodes[i]? = some nd →
      match nd with
      | .const _ => False
      | .lit _ _ => True
      | .andNode _ => True
      | .orNode kids => 2 ≤ kids.length ∧ ∀ c ∈ kids, ¬∃ ks : List Nat, G.nodes[c]? = some (.orNode ks)) ∧
    (∀ i : Nat, i < G.nodes.length → (∃ x : Fin n → Bool, evalAt G.nodes x i = true) ∧
      (varsAt G.nodes i).Nonempty))

/-- Reference emitted per vertex during bottom-up simplicity normalization (`simpleLoop`). -/
inductive SimpRef where
  | const (b : Bool)
  | node (idx : Nat)
  deriving DecidableEq, Repr

/-- Boolean value of a `SimpRef` against an `NNFNode` table `acc` under assignment `x`. -/
def SimpRef.eval {n : Nat} (acc : List (NNFNode n)) (x : Fin n → Bool) : SimpRef → Bool
  | .const b => b
  | .node idx => evalAt acc x idx

/-- Variable support of a `SimpRef` against an `NNFNode` table `acc`. -/
def SimpRef.vars {n : Nat} (acc : List (NNFNode n)) : SimpRef → Finset (Fin n)
  | .const _ => ∅
  | .node idx => varsAt acc idx

/-- Expands one `SimpRef` child of an `orNode`, dropping `.const false` and flattening nested
`orNode` children in `acc`. -/
def simpExpandOrChild {n : Nat} (acc : List (NNFNode n)) : SimpRef → List Nat
  | .const _ => []
  | .node idx =>
      match acc[idx]? with
      | some (.orNode gk) => gk
      | _ => [idx]

/-- Bottom-up simplicity normalization pass (`simpleStructDDNNF`) over reachable vertices. -/
def simpleLoop {n : Nat} (G : NNF n) (reach : List Nat) :
    Nat → List (NNFNode n) × List SimpRef
  | 0 => ([], [])
  | k + 1 =>
      let (acc0, refs0) := simpleLoop G reach k
      if k ∈ reach then
        match G.nodes[k]? with
        | none => (acc0, refs0 ++ [.const false])
        | some (.const b) => (acc0, refs0 ++ [.const b])
        | some (.lit v pos) => (acc0 ++ [.lit v pos], refs0 ++ [.node acc0.length])
        | some (.andNode [l, r]) =>
            let rl := refs0.getD l (.const false)
            let rr := refs0.getD r (.const false)
            match rl, rr with
            | .const false, _ => (acc0, refs0 ++ [.const false])
            | _, .const false => (acc0, refs0 ++ [.const false])
            | .const true, _ => (acc0, refs0 ++ [rr])
            | _, .const true => (acc0, refs0 ++ [rl])
            | .node l', .node r' => (acc0 ++ [.andNode [l', r']], refs0 ++ [.node acc0.length])
        | some (.andNode _) => (acc0, refs0 ++ [.const false])
        | some (.orNode kids) =>
            let crefs := kids.map fun c => refs0.getD c (.const false)
            if crefs.any (fun r => r == .const true) then
              (acc0, refs0 ++ [.const true])
            else
              let flat := crefs.flatMap (simpExpandOrChild acc0)
              match flat with
              | [] => (acc0, refs0 ++ [.const false])
              | [c'] => (acc0, refs0 ++ [.node c'])
              | _ => (acc0 ++ [.orNode flat], refs0 ++ [.node acc0.length])
      else
        (acc0, refs0 ++ [.const false])

private theorem simpleLoop_succ {n : Nat} (G : NNF n) (reach : List Nat) (k : Nat) :
    simpleLoop G reach (k + 1) =
      let (acc0, refs0) := simpleLoop G reach k
      if k ∈ reach then
        match G.nodes[k]? with
        | none => (acc0, refs0 ++ [.const false])
        | some (.const b) => (acc0, refs0 ++ [.const b])
        | some (.lit v pos) => (acc0 ++ [.lit v pos], refs0 ++ [.node acc0.length])
        | some (.andNode [l, r]) =>
            let rl := refs0.getD l (.const false)
            let rr := refs0.getD r (.const false)
            match rl, rr with
            | .const false, _ => (acc0, refs0 ++ [.const false])
            | _, .const false => (acc0, refs0 ++ [.const false])
            | .const true, _ => (acc0, refs0 ++ [rr])
            | _, .const true => (acc0, refs0 ++ [rl])
            | .node l', .node r' => (acc0 ++ [.andNode [l', r']], refs0 ++ [.node acc0.length])
        | some (.andNode _) => (acc0, refs0 ++ [.const false])
        | some (.orNode kids) =>
            let crefs := kids.map fun c => refs0.getD c (.const false)
            if crefs.any (fun r => r == .const true) then
              (acc0, refs0 ++ [.const true])
            else
              let flat := crefs.flatMap (simpExpandOrChild acc0)
              match flat with
              | [] => (acc0, refs0 ++ [.const false])
              | [c'] => (acc0, refs0 ++ [.node c'])
              | _ => (acc0 ++ [.orNode flat], refs0 ++ [.node acc0.length])
      else
        (acc0, refs0 ++ [.const false]) := rfl

/-- **Simplicity Compiler (`Definition 13`):** eliminates internal constants, nested disjunctions,
and unary disjunctions from any `IsStructDDNNF T G`. -/
def simpleStructDDNNF {n : Nat} (G : NNF n) : NNF n :=
  let reach := nnfReachableFrom G.nodes G.root
  let (acc, refs) := simpleLoop G reach G.nodes.length
  match refs.getD G.root (.const false) with
  | .const b => ⟨[.const b], 0⟩
  | .node r => compactReachableNNF ⟨acc, r⟩

/-- Table invariant maintained throughout `simpleLoop` for vertices in `acc`. -/
private structure SimpleTableInv {n : Nat} (T : Vtree n) (acc : List (NNFNode n)) : Prop where
  dag : ∀ (i : Nat) (nd : NNFNode n), acc[i]? = some nd → ∀ c ∈ nd.children, c < i
  bin : ∀ (i : Nat) (kids : List Nat), acc[i]? = some (NNFNode.andNode kids) → ∃ l r, kids = [l, r]
  noConstOr : ∀ (i : Nat) (nd : NNFNode n), acc[i]? = some nd →
    match nd with
    | .const _ => False
    | .lit _ _ => True
    | .andNode _ => True
    | .orNode kids => 2 ≤ kids.length ∧ ∀ c ∈ kids, ¬∃ ks : List Nat, acc[c]? = some (.orNode ks)
  sat : ∀ i : Nat, i < acc.length →
    (∃ x : Fin n → Bool, evalAt acc x i = true) ∧ (varsAt acc i).Nonempty
  litIn : ∀ (i : Nat) (w : Fin n) (pos : Bool), acc[i]? = some (NNFNode.lit w pos) → w ∈ T.vars
  andSub : ∀ (i l r : Nat), acc[i]? = some (NNFNode.andNode [l, r]) →
    ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
      ((varsAt acc l ⊆ vL.vars ∧ varsAt acc r ⊆ vR.vars) ∨
       (varsAt acc l ⊆ vR.vars ∧ varsAt acc r ⊆ vL.vars))
  det : ∀ (i : Nat) (kids : List Nat), acc[i]? = some (NNFNode.orNode kids) →
    ∀ (p q : Fin kids.length), p.val < q.val →
      ∀ x : Fin n → Bool, ¬(evalAt acc x kids[p] = true ∧ evalAt acc x kids[q] = true)

private theorem SimpleTableInv.push {n : Nat} {T : Vtree n} {acc : List (NNFNode n)}
    (h : SimpleTableInv T acc) (nd : NNFNode n)
    (hch : ∀ c ∈ nd.children, c < acc.length)
    (hbin : ∀ ks, nd = .andNode ks → ∃ l r, ks = [l, r])
    (hnoCO : match nd with
      | .const _ => False
      | .lit _ _ => True
      | .andNode _ => True
      | .orNode kids => 2 ≤ kids.length ∧ ∀ c ∈ kids, ¬∃ ks : List Nat, acc[c]? = some (.orNode ks))
    (hsat : (∃ x : Fin n → Bool, evalAt (acc ++ [nd]) x acc.length = true) ∧
      (varsAt (acc ++ [nd]) acc.length).Nonempty)
    (hlit : ∀ w pos, nd = .lit w pos → w ∈ T.vars)
    (hand : ∀ l r, nd = .andNode [l, r] →
      ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
        ((varsAt acc l ⊆ vL.vars ∧ varsAt acc r ⊆ vR.vars) ∨
         (varsAt acc l ⊆ vR.vars ∧ varsAt acc r ⊆ vL.vars)))
    (hdet : ∀ kids, nd = .orNode kids → ∀ (p q : Fin kids.length), p.val < q.val →
      ∀ x : Fin n → Bool, ¬(evalAt acc x kids[p] = true ∧ evalAt acc x kids[q] = true)) :
    SimpleTableInv T (acc ++ [nd]) := by
  have hge : ∀ i nd', (acc ++ [nd])[i]? = some nd' → i < acc.length ∨ i = acc.length ∧ nd' = nd := by
    intro i nd' hi
    by_cases hlt : i < acc.length
    · exact Or.inl hlt
    · have hieq : i = acc.length := by
        by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
      subst i; simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
  refine ⟨fun i nd' hnd' c hc => ?_, fun i ks hnd' => ?_, fun i nd' hnd' => ?_, fun i hi => ?_,
    fun i w pos hnd' => ?_, fun i l r hnd' => ?_, fun i ks hnd' p q hpq x => ?_⟩
  · rcases hge i nd' hnd' with hlt | ⟨rfl, rfl⟩
    · rw [List.getElem?_append_left hlt] at hnd'; exact h.dag i nd' hnd' c hc
    · exact hch c hc
  · rcases hge i (.andNode ks) hnd' with hlt | ⟨_, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'; exact h.bin i ks hnd'
    · exact hbin ks heq.symm
  · rcases hge i nd' hnd' with hlt | ⟨hiEq, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'
      have h0 := h.noConstOr i nd' hnd'
      cases nd' with
      | const _ => exact h0
      | lit _ _ | andNode _ => trivial
      | orNode kids =>
        refine ⟨h0.1, fun c hc ⟨ks, hcks⟩ => ?_⟩
        have hcl : c < i := h.dag i (.orNode kids) hnd' c hc
        have hca : c < acc.length := Nat.lt_trans hcl hlt
        rw [List.getElem?_append_left hca] at hcks
        exact h0.2 c hc ⟨ks, hcks⟩
    · subst hiEq; cases heq
      cases nd with
      | const _ => exact hnoCO
      | lit _ _ | andNode _ => trivial
      | orNode kids =>
        refine ⟨hnoCO.1, fun c hc ⟨ks, hcks⟩ => ?_⟩
        have hca : c < acc.length := hch c hc
        rw [List.getElem?_append_left hca] at hcks
        exact hnoCO.2 c hc ⟨ks, hcks⟩
  · by_cases hlt : i < acc.length
    · rcases h.sat i hlt with ⟨⟨x, hx⟩, hne⟩
      refine ⟨⟨x, ?_⟩, ?_⟩
      · rw [evalAt_append_prefix acc _ x i hlt]; exact hx
      · rw [varsAt_append_prefix acc _ i hlt]; exact hne
    · have hieq : i = acc.length := by simp at hi; omega
      subst i; exact hsat
  · rcases hge i (.lit w pos) hnd' with hlt | ⟨_, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'; exact h.litIn i w pos hnd'
    · exact hlit w pos heq.symm
  · rcases hge i (.andNode [l, r]) hnd' with hlt | ⟨_, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'
      rcases h.andSub i l r hnd' with ⟨vL, vR, hsub, hdir⟩
      have hch' := h.dag i (.andNode [l, r]) hnd'
      have hlA := Nat.lt_trans (hch' l (List.mem_cons_self ..)) hlt
      have hrA := Nat.lt_trans (hch' r (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hlt
      rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact ⟨vL, vR, hsub, Or.inl ⟨by rw [varsAt_append_prefix acc _ l hlA]; exact hl,
          by rw [varsAt_append_prefix acc _ r hrA]; exact hr⟩⟩
      · exact ⟨vL, vR, hsub, Or.inr ⟨by rw [varsAt_append_prefix acc _ l hlA]; exact hl,
          by rw [varsAt_append_prefix acc _ r hrA]; exact hr⟩⟩
    · rcases hand l r heq.symm with ⟨vL, vR, hsub, hdir⟩
      have hlA : l < acc.length := hch l (by simp [NNFNode.children, ← heq])
      have hrA : r < acc.length := hch r (by simp [NNFNode.children, ← heq])
      rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact ⟨vL, vR, hsub, Or.inl ⟨by rw [varsAt_append_prefix acc _ l hlA]; exact hl,
          by rw [varsAt_append_prefix acc _ r hrA]; exact hr⟩⟩
      · exact ⟨vL, vR, hsub, Or.inr ⟨by rw [varsAt_append_prefix acc _ l hlA]; exact hl,
          by rw [varsAt_append_prefix acc _ r hrA]; exact hr⟩⟩
  · rcases hge i (.orNode ks) hnd' with hlt | ⟨_, heq⟩
    · rw [List.getElem?_append_left hlt] at hnd'
      have hch' := h.dag i (.orNode ks) hnd'
      have hpA := Nat.lt_trans (hch' ks[p] (List.getElem_mem p.isLt)) hlt
      have hqA := Nat.lt_trans (hch' ks[q] (List.getElem_mem q.isLt)) hlt
      rw [evalAt_append_prefix acc _ x _ hpA, evalAt_append_prefix acc _ x _ hqA]
      exact h.det i ks hnd' p q hpq x
    · have hpA : ks[p] < acc.length := hch ks[p] (by rw [← heq]; exact List.getElem_mem p.isLt)
      have hqA : ks[q] < acc.length := hch ks[q] (by rw [← heq]; exact List.getElem_mem q.isLt)
      rw [evalAt_append_prefix acc _ x _ hpA, evalAt_append_prefix acc _ x _ hqA]
      exact hdet ks heq.symm p q hpq x

/-- Union of `SimpRef.vars acc` over a list of `SimpRef` values. -/
private def simpsVars {n : Nat} (acc : List (NNFNode n)) : List SimpRef → Finset (Fin n)
  | [] => ∅
  | r :: rs => r.vars acc ∪ simpsVars acc rs

private theorem expandOrList_spec {n : Nat} {T : Vtree n} {acc : List (NNFNode n)}
    (hinv : SimpleTableInv T acc) (crefs : List SimpRef)
    (hnoTrue : ¬crefs.any (fun r => r == .const true))
    (hrOk : ∀ r ∈ crefs, match r with | .const _ => True | .node idx => idx < acc.length)
    (hdisj : ∀ (p q : Fin crefs.length), p.val < q.val →
      ∀ x : Fin n → Bool, ¬(crefs[p].eval acc x = true ∧ crefs[q].eval acc x = true)) :
    let flat := crefs.flatMap (simpExpandOrChild acc)
    (∀ c ∈ flat, c < acc.length ∧ ¬∃ ks : List Nat, acc[c]? = some (.orNode ks)) ∧
    (∀ x : Fin n → Bool, flat.any (evalAt acc x) = crefs.any (fun r => r.eval acc x)) ∧
    flat.Pairwise (fun a b => ∀ x : Fin n → Bool, ¬(evalAt acc x a = true ∧ evalAt acc x b = true)) ∧
    (∀ c ∈ flat, varsAt acc c ⊆ simpsVars acc crefs) := by
  induction crefs with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _; rfl
    · exact List.Pairwise.nil
    · intro _ h; cases h
  | cons r rs ih =>
    have hnoTrueR : r ≠ .const true := by
      intro heq; apply hnoTrue; simp [heq]
    have hnoTrueRs : ¬rs.any (fun s => s == .const true) := by
      intro h; apply hnoTrue; simp [h]
    have hdisjRs : ∀ (p q : Fin rs.length), p.val < q.val →
        ∀ x, ¬(rs[p].eval acc x = true ∧ rs[q].eval acc x = true) :=
      fun p q hpq x => hdisj ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩
        ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩ (Nat.succ_lt_succ hpq) x
    rcases ih hnoTrueRs (fun s hs => hrOk s (List.mem_cons_of_mem _ hs)) hdisjRs with
      ⟨hboundRs, hevalRs, hdetRs, hvarsRs⟩
    have hhead : (∀ c ∈ simpExpandOrChild acc r, c < acc.length ∧
          ¬∃ ks, acc[c]? = some (.orNode ks)) ∧
        (∀ x, (simpExpandOrChild acc r).any (evalAt acc x) = r.eval acc x) ∧
        (simpExpandOrChild acc r).Pairwise (fun a b =>
          ∀ x, ¬(evalAt acc x a = true ∧ evalAt acc x b = true)) ∧
        (∀ c ∈ simpExpandOrChild acc r, varsAt acc c ⊆ r.vars acc) := by
      cases r with
      | const b =>
        have hb : b = false := by cases b <;> simp_all
        subst hb
        refine ⟨(fun _ h => by cases h), (fun _ => rfl), List.Pairwise.nil, (fun _ h => by cases h)⟩
      | node idx =>
        have hidx : idx < acc.length := hrOk (.node idx) (List.mem_cons_self ..)
        cases hget : acc[idx]? with
        | none => rw [List.getElem?_eq_none_iff] at hget; omega
        | some nd =>
          cases nd with
          | const _ | lit _ _ | andNode _ =>
            simp only [simpExpandOrChild, hget]
            refine ⟨fun c hc => ?_, fun x => ?_, List.pairwise_singleton _ _, fun c hc => ?_⟩
            · simp only [List.mem_singleton] at hc; subst hc
              exact ⟨hidx, fun ⟨ks, hk⟩ => by rw [hget] at hk; cases hk⟩
            · simp [SimpRef.eval]
            · simp only [List.mem_singleton] at hc; subst hc; exact Finset.Subset.rfl
          | orNode gk =>
            simp only [simpExpandOrChild, hget]
            have hch := hinv.dag idx (.orNode gk) hget
            have hnc := hinv.noConstOr idx (.orNode gk) hget
            have hdt := hinv.det idx gk hget
            refine ⟨fun c hc => ⟨Nat.lt_trans (hch c hc) hidx, hnc.2 c hc⟩, fun x => ?_,
              List.pairwise_iff_getElem.2 (fun p q hp hq hpq x => hdt ⟨p, hp⟩ ⟨q, hq⟩ hpq x),
              fun c hc => ?_⟩
            · simp only [SimpRef.eval]; rw [evalAt_orNode hget hch]
            · simp only [SimpRef.vars]; rw [varsAt_orNode hget hch]
              intro w hw; exact (mem_unionFinsets gk _ w).2 ⟨c, hc, hw⟩
    rcases hhead with ⟨hboundR, hevalR, hdetR, hvarsR⟩
    simp only [List.flatMap_cons]
    refine ⟨fun c hc => ?_, fun x => ?_, ?_, fun c hc => ?_⟩
    · rcases List.mem_append.1 hc with h1 | h2
      · exact hboundR c h1
      · exact hboundRs c h2
    · rw [List.any_append, hevalR x, hevalRs x, List.any_cons]
    · rw [List.pairwise_append]
      refine ⟨hdetR, hdetRs, fun a ha b hb x ⟨haT, hbT⟩ => ?_⟩
      have hrTrue : r.eval acc x = true := by
        rw [← hevalR x]; exact List.any_eq_true.2 ⟨a, ha, haT⟩
      have hrsTrue : rs.any (fun s => s.eval acc x) = true := by
        rw [← hevalRs x]; exact List.any_eq_true.2 ⟨b, hb, hbT⟩
      rcases List.any_eq_true.1 hrsTrue with ⟨s, hs, hsTrue⟩
      rcases List.getElem_of_mem hs with ⟨j, hj, rfl⟩
      exact hdisj ⟨0, Nat.succ_pos _⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩ (Nat.succ_pos j) x
        ⟨hrTrue, hsTrue⟩
    · rcases List.mem_append.1 hc with h1 | h2
      · exact (hvarsR c h1).trans Finset.subset_union_left
      · exact (hvarsRs c h2).trans Finset.subset_union_right

/-- Coincidence lemma for `evalAt`: vertices depend only on variables in `varsAt`. -/
theorem evalAt_eq_of_agree {n : Nat} (nodes : List (NNFNode n)) (i : Nat) {x y : Fin n → Bool}
    (h : ∀ v ∈ varsAt nodes i, x v = y v) :
    evalAt nodes x i = evalAt nodes y i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [evalAt, evalAt]; rw [varsAt] at h
    cases hnd : nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ => rfl
      | lit v pos =>
        have hv : x v = y v := h v (by simp [hnd])
        cases pos <;> simp [hv]
      | andNode kids =>
        simp only [hnd] at h ⊢
        apply Bool.eq_iff_iff.2; simp only [List.all_eq_true]
        constructor <;> intro ha c hc
        · split_ifs with hci
          · have hsub : ∀ v ∈ varsAt nodes c, x v = y v := fun v hv =>
              h v ((mem_unionFinsets kids _ v).2 ⟨c, hc, by simp [hci, hv]⟩)
            rw [← ih c hci hsub]; exact (by simpa [hci] using ha c hc)
          · exact (by simpa [hci] using ha c hc)
        · split_ifs with hci
          · have hsub : ∀ v ∈ varsAt nodes c, x v = y v := fun v hv =>
              h v ((mem_unionFinsets kids _ v).2 ⟨c, hc, by simp [hci, hv]⟩)
            rw [ih c hci hsub]; exact (by simpa [hci] using ha c hc)
          · exact (by simpa [hci] using ha c hc)
      | orNode kids =>
        simp only [hnd] at h ⊢
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true]
        constructor <;> rintro ⟨c, hc, hvc⟩ <;> refine ⟨c, hc, ?_⟩
        · split_ifs at hvc with hci
          simp only [hci, ↓reduceDIte]
          have hsub : ∀ v ∈ varsAt nodes c, x v = y v := fun v hv =>
            h v ((mem_unionFinsets kids _ v).2 ⟨c, hc, by simp [hci, hv]⟩)
          rw [← ih c hci hsub]; exact hvc
        · split_ifs at hvc with hci
          simp only [hci, ↓reduceDIte]
          have hsub : ∀ v ∈ varsAt nodes c, x v = y v := fun v hv =>
            h v ((mem_unionFinsets kids _ v).2 ⟨c, hc, by simp [hci, hv]⟩)
          rw [ih c hci hsub]; exact hvc

private theorem simpleLoop_spec {n : Nat} {T : Vtree n} {G : NNF n}
    (h : IsStructDDNNF T G) (k : Nat) (hk : k ≤ G.nodes.length) :
    let reach := nnfReachableFrom G.nodes G.root
    let res := simpleLoop G reach k
    res.2.length = k ∧
    res.1.length ≤ k ∧
    SimpleTableInv T res.1 ∧
    (∀ i : Nat, i < k → ∀ (hi2 : i < res.2.length), i ∈ reach →
      (∀ x : Fin n → Bool, res.2[i].eval res.1 x = evalAt G.nodes x i) ∧
      res.2[i].vars res.1 ⊆ varsAt G.nodes i ∧
      match res.2[i] with
      | .const _ => True
      | .node idx => idx < res.1.length) := by
  set reach := nnfReachableFrom G.nodes G.root
  have hwf := h.1.1
  induction k with
  | zero =>
    dsimp only
    refine ⟨rfl, Nat.le_refl _, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ hlt; cases hlt
      · intro _ _ _ hd; cases hd
      · intro _ _ _ hd; cases hd
      · intro _ _ hd; cases hd
    · intro _ hi; omega
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hLen, hSz, hInv, hSpec⟩
    rcases hprev : simpleLoop G reach k with ⟨acc0, refs0⟩
    rw [hprev] at hLen hSz hInv hSpec
    dsimp only at hLen hSz hInv hSpec
    have hgetk : G.nodes[k]? = some (G.nodes[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hgetRef : ∀ i (hi : i < k),
        (refs0 ++ [SimpRef.const false])[i]? = refs0[i]? := fun i hi =>
      List.getElem?_append_left (by omega)
    have hgetD0 : ∀ c (hc : c < k), refs0.getD c (.const false) = refs0[c]'(by omega) := fun c hc => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < refs0.length)]
    have hinvAppend : ∀ {nd : NNFNode n} (hpush : SimpleTableInv T (acc0 ++ [nd])),
        (∀ r : SimpRef, (match r with | .const _ => True | .node idx => idx < acc0.length) →
          (∀ x, r.eval (acc0 ++ [nd]) x = r.eval acc0 x) ∧
          r.vars (acc0 ++ [nd]) = r.vars acc0) := by
      intro _ _ r hr
      cases r with
      | const b => exact ⟨fun _ => rfl, rfl⟩
      | node idx =>
        exact ⟨fun x => evalAt_append_prefix acc0 _ x idx hr,
          varsAt_append_prefix acc0 _ idx hr⟩
    by_cases hkr : k ∈ reach
    · cases hgk : G.nodes[k]? with
      | none => rw [hgetk] at hgk; cases hgk
      | some nd =>
        have hch := hwf.2 k nd hgk
        cases nd with
        | const b =>
          have hstep : simpleLoop G reach (k + 1) = (acc0, refs0 ++ [.const b]) := by
            simp [simpleLoop, hprev, hkr, hgk]
          dsimp only; rw [hstep]
          refine ⟨by simp [hLen], Nat.le_trans hSz (Nat.le_succ k), hInv, fun i hi hi2 hir => ?_⟩
          by_cases hik : i < k
          · have hi0 : i < refs0.length := by omega
            have hm := hSpec i hik hi0 hir
            have hidxEq : (refs0 ++ [.const b])[i]'hi2 = refs0[i]'hi0 := List.getElem_append_left hi0
            dsimp only; rw [hidxEq]; exact hm
          · have hieq : i = k := by omega
            subst i
            have hidxEq : (refs0 ++ [.const b])[k]'hi2 = .const b := by
              rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
            dsimp only; rw [hidxEq]
            exact ⟨fun x => by rw [evalAt_const _ _ hgk]; rfl, Finset.empty_subset _, trivial⟩
        | lit v pos =>
          have hstep : simpleLoop G reach (k + 1) = (acc0 ++ [.lit v pos], refs0 ++ [.node acc0.length]) := by
            simp [simpleLoop, hprev, hkr, hgk]
          have hltV : v ∈ T.vars := h.2.2.2.1 k v pos hgk
          have hsatL : (∃ x : Fin n → Bool, evalAt (acc0 ++ [.lit v pos]) x acc0.length = true) ∧
              (varsAt (acc0 ++ [.lit v pos]) acc0.length).Nonempty := by
            have hgetNew : (acc0 ++ [NNFNode.lit v pos])[acc0.length]? = some (.lit v pos) := by simp
            refine ⟨⟨fun _ => pos, ?_⟩, ?_⟩
            · rw [evalAt_lit _ _ hgetNew]; cases pos <;> simp
            · rw [varsAt_lit _ hgetNew]; exact ⟨v, Finset.mem_singleton_self v⟩
          have hInv1 : SimpleTableInv T (acc0 ++ [.lit v pos]) :=
            hInv.push (.lit v pos) (fun _ h => by simp [NNFNode.children] at h)
              (fun _ h => by cases h) trivial hsatL
              (fun w0 pos0 h => by cases h; exact hltV)
              (fun _ _ h => by cases h) (fun _ h => by cases h)
          dsimp only; rw [hstep]
          refine ⟨by simp [hLen], by simp; omega, hInv1, fun i hi hi2 hir => ?_⟩
          by_cases hik : i < k
          · have hi0 : i < refs0.length := by omega
            have hm := hSpec i hik hi0 hir
            have hidxEq : (refs0 ++ [.node acc0.length])[i]'hi2 = refs0[i]'hi0 := List.getElem_append_left hi0
            dsimp only; rw [hidxEq]
            have ha := hinvAppend hInv1 (refs0[i]'hi0) hm.2.2
            exact ⟨fun x => by rw [ha.1 x]; exact hm.1 x, by rw [ha.2]; exact hm.2.1,
              by cases hr0 : refs0[i]'hi0 <;> simp [hr0] at hm ⊢; exact Nat.lt_trans hm.2.2 (by simp)⟩
          · have hieq : i = k := by omega
            subst i
            have hidxEq : (refs0 ++ [.node acc0.length])[k]'hi2 = .node acc0.length := by
              rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
            have hgetNew : (acc0 ++ [NNFNode.lit v pos])[acc0.length]? = some (.lit v pos) := by simp
            dsimp only; rw [hidxEq]
            refine ⟨fun x => ?_, ?_, by simp⟩
            · simp only [SimpRef.eval]; rw [evalAt_lit _ _ hgetNew, evalAt_lit _ _ hgk]
            · simp only [SimpRef.vars]; rw [varsAt_lit _ hgetNew, varsAt_lit _ hgk]
        | andNode kids =>
          rcases h.2.1 k kids hgk with ⟨l, r, rfl⟩
          have hltL : l < k := hch l (List.mem_cons_self ..)
          have hltR : r < k := hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hlR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk l (List.mem_cons_self ..) hltL
          have hrR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk r
            (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hltR
          have hmL := hSpec l hltL (by omega) hlR
          have hmR := hSpec r hltR (by omega) hrR
          have hrl : refs0.getD l (.const false) = refs0[l]'(by omega) := hgetD0 l hltL
          have hrr : refs0.getD r (.const false) = refs0[r]'(by omega) := hgetD0 r hltR
          have hevalK : ∀ x : Fin n → Bool,
              evalAt G.nodes x k = ((refs0.getD l (.const false)).eval acc0 x &&
                (refs0.getD r (.const false)).eval acc0 x) := fun x => by
            rw [evalAt_andNode hgk hch]
            simp only [List.all_cons, List.all_nil, Bool.and_true]
            rw [hrl, hrr, ← hmL.1 x, ← hmR.1 x]
          have hvarsK : varsAt G.nodes k = varsAt G.nodes l ∪ varsAt G.nodes r := by
            rw [varsAt_andNode hgk hch]
            simp [unionFinsets, List.foldr_cons, List.foldr_nil]
          cases hL : refs0.getD l (.const false) with
          | const bl =>
            cases bl
            · have hstep : simpleLoop G reach (k + 1) = (acc0, refs0 ++ [.const false]) := by
                dsimp only [simpleLoop]; rw [hprev]; simp only [hkr, ↓reduceIte, hgk, hL]
              dsimp only; rw [hstep]
              refine ⟨by simp [hLen], Nat.le_trans hSz (Nat.le_succ k), hInv, fun i hi hi2 hir => ?_⟩
              by_cases hik : i < k
              · have hi0 : i < refs0.length := by omega
                have hidxEq : (refs0 ++ [.const false])[i]'hi2 = refs0[i]'hi0 := List.getElem_append_left hi0
                dsimp only; rw [hidxEq]; exact hSpec i hik hi0 hir
              · have hieq : i = k := by omega
                subst i
                have hidxEq : (refs0 ++ [.const false])[k]'hi2 = .const false := by
                  rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
                dsimp only; rw [hidxEq]
                refine ⟨fun x => ?_, Finset.empty_subset _, trivial⟩
                rw [hevalK x, hL]; rfl
            · have hstep : simpleLoop G reach (k + 1) =
                  (acc0, refs0 ++ [refs0.getD r (.const false)]) := by
                dsimp only [simpleLoop]; rw [hprev]; simp only [hkr, ↓reduceIte, hgk, hL]
                cases hR : refs0.getD r (.const false) with
                | const br => cases br <;> rfl
                | node _ => rfl
              dsimp only; rw [hstep]
              refine ⟨by simp [hLen], Nat.le_trans hSz (Nat.le_succ k), hInv, fun i hi hi2 hir => ?_⟩
              by_cases hik : i < k
              · have hi0 : i < refs0.length := by omega
                have hidxEq : (refs0 ++ [refs0.getD r (.const false)])[i]'hi2 = refs0[i]'hi0 :=
                  List.getElem_append_left hi0
                dsimp only; rw [hidxEq]; exact hSpec i hik hi0 hir
              · have hieq : i = k := by omega
                subst i
                have hidxEq : (refs0 ++ [refs0.getD r (.const false)])[k]'hi2 = refs0.getD r (.const false) := by
                  rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
                dsimp only; rw [hidxEq, hrr]
                refine ⟨fun x => ?_, ?_, hmR.2.2⟩
                · rw [hevalK x, hL, hrr]; rfl
                · rw [hvarsK]; exact hmR.2.1.trans Finset.subset_union_right
          | node l' =>
            cases hR : refs0.getD r (.const false) with
            | const br =>
              cases br
              · have hstep : simpleLoop G reach (k + 1) = (acc0, refs0 ++ [.const false]) := by
                  dsimp only [simpleLoop]; rw [hprev]; simp only [hkr, ↓reduceIte, hgk, hL, hR]
                dsimp only; rw [hstep]
                refine ⟨by simp [hLen], Nat.le_trans hSz (Nat.le_succ k), hInv, fun i hi hi2 hir => ?_⟩
                by_cases hik : i < k
                · have hi0 : i < refs0.length := by omega
                  have hidxEq : (refs0 ++ [.const false])[i]'hi2 = refs0[i]'hi0 := List.getElem_append_left hi0
                  dsimp only; rw [hidxEq]; exact hSpec i hik hi0 hir
                · have hieq : i = k := by omega
                  subst i
                  have hidxEq : (refs0 ++ [.const false])[k]'hi2 = .const false := by
                    rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
                  dsimp only; rw [hidxEq]
                  refine ⟨fun x => ?_, Finset.empty_subset _, trivial⟩
                  rw [hevalK x, hR]; simp [SimpRef.eval]
              · have hstep : simpleLoop G reach (k + 1) = (acc0, refs0 ++ [.node l']) := by
                  dsimp only [simpleLoop]; rw [hprev]; simp only [hkr, ↓reduceIte, hgk, hL, hR]
                dsimp only; rw [hstep]
                refine ⟨by simp [hLen], Nat.le_trans hSz (Nat.le_succ k), hInv, fun i hi hi2 hir => ?_⟩
                by_cases hik : i < k
                · have hi0 : i < refs0.length := by omega
                  have hidxEq : (refs0 ++ [.node l'])[i]'hi2 = refs0[i]'hi0 := List.getElem_append_left hi0
                  dsimp only; rw [hidxEq]; exact hSpec i hik hi0 hir
                · have hieq : i = k := by omega
                  subst i
                  have hidxEq : (refs0 ++ [.node l'])[k]'hi2 = .node l' := by
                    rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
                  dsimp only; rw [hidxEq]
                  have hlLtA : l' < acc0.length := by rw [← hrl, hL] at hmL; exact hmL.2.2
                  refine ⟨fun x => ?_, ?_, hlLtA⟩
                  · rw [hevalK x, hL, hR]; simp [SimpRef.eval]
                  · rw [hvarsK]; rw [← hrl, hL] at hmL; exact hmL.2.1.trans Finset.subset_union_left
            | node r' =>
              have hlLtA : l' < acc0.length := by rw [← hrl, hL] at hmL; exact hmL.2.2
              have hrLtA : r' < acc0.length := by rw [← hrr, hR] at hmR; exact hmR.2.2
              have hlVarsSub : varsAt acc0 l' ⊆ varsAt G.nodes l := by
                rw [← hrl, hL] at hmL; exact hmL.2.1
              have hrVarsSub : varsAt acc0 r' ⊆ varsAt G.nodes r := by
                rw [← hrr, hR] at hmR; exact hmR.2.1
              rcases h.2.2.2.2 k l r hgk with ⟨vL0, vR0, hsub0, hdir0⟩
              have handPush : ∀ l1 r1 : Nat,
                  (NNFNode.andNode [l', r'] : NNFNode n) = NNFNode.andNode [l1, r1] →
                  ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
                    ((varsAt acc0 l1 ⊆ vL.vars ∧ varsAt acc0 r1 ⊆ vR.vars) ∨
                     (varsAt acc0 l1 ⊆ vR.vars ∧ varsAt acc0 r1 ⊆ vL.vars)) := by
                intro l1 r1 heq; cases heq
                rcases hdir0 with ⟨hlv, hrv⟩ | ⟨hlv, hrv⟩
                · exact ⟨vL0, vR0, hsub0, Or.inl ⟨hlVarsSub.trans hlv, hrVarsSub.trans hrv⟩⟩
                · exact ⟨vL0, vR0, hsub0, Or.inr ⟨hlVarsSub.trans hlv, hrVarsSub.trans hrv⟩⟩
              have hsatA : (∃ x : Fin n → Bool,
                    evalAt (acc0 ++ [.andNode [l', r']]) x acc0.length = true) ∧
                  (varsAt (acc0 ++ [.andNode [l', r']]) acc0.length).Nonempty := by
                rcases hInv.sat l' hlLtA with ⟨⟨xL, hxL⟩, hvLne⟩
                rcases hInv.sat r' hrLtA with ⟨⟨xR, hxR⟩, _⟩
                have hgetNew : (acc0 ++ [NNFNode.andNode [l', r']])[acc0.length]? =
                    some (.andNode [l', r']) := by simp
                have hchNew : ∀ c ∈ ([l', r'] : List Nat), c < acc0.length := fun c hc => by
                  simp at hc; rcases hc with rfl | rfl <;> omega
                have hpair : ∀ {A B : Finset (Fin n)}, Disjoint A B →
                    varsAt acc0 l' ⊆ A → varsAt acc0 r' ⊆ B →
                    (∃ x : Fin n → Bool, evalAt (acc0 ++ [.andNode [l', r']]) x acc0.length = true) ∧
                    (varsAt (acc0 ++ [.andNode [l', r']]) acc0.length).Nonempty := by
                  intro A B hdisj hA hB
                  let x : Fin n → Bool := fun w => if w ∈ A then xL w else xR w
                  refine ⟨⟨x, ?_⟩, ?_⟩
                  · rw [evalAt_andNode hgetNew hchNew]
                    have hxL' : evalAt acc0 x l' = true := by
                      rw [evalAt_eq_of_agree acc0 l' (fun w hw => ?_)]; exact hxL
                      simp [x, hA hw]
                    have hxR' : evalAt acc0 x r' = true := by
                      rw [evalAt_eq_of_agree acc0 r' (fun w hw => ?_)]; exact hxR
                      have hwNA : w ∉ A := Finset.disjoint_right.1 hdisj (hB hw)
                      simp [x, hwNA]
                    simp [evalAt_append_prefix acc0 _ x l' hlLtA,
                      evalAt_append_prefix acc0 _ x r' hrLtA, hxL', hxR']
                  · rw [varsAt_andNode hgetNew hchNew]
                    rcases hvLne with ⟨w, hw⟩
                    exact ⟨w, (mem_unionFinsets [l', r'] _ w).2 ⟨l', List.mem_cons_self ..,
                      by rw [varsAt_append_prefix acc0 _ l' hlLtA]; exact hw⟩⟩
                rcases hdir0 with ⟨hlv, hrv⟩ | ⟨hlv, hrv⟩
                · exact hpair (hsub0.isValid h.2.2.1).2.2 (hlVarsSub.trans hlv) (hrVarsSub.trans hrv)
                · exact hpair (hsub0.isValid h.2.2.1).2.2.symm (hlVarsSub.trans hlv) (hrVarsSub.trans hrv)
              have hInv1 : SimpleTableInv T (acc0 ++ [.andNode [l', r']]) :=
                hInv.push (.andNode [l', r'])
                  (fun c hc => by simp [NNFNode.children] at hc; rcases hc with rfl | rfl <;> omega)
                  (fun ks hk => by cases hk; exact ⟨l', r', rfl⟩)
                  trivial hsatA (fun _ _ h => by cases h) handPush (fun _ h => by cases h)
              have hstep : simpleLoop G reach (k + 1) =
                  (acc0 ++ [.andNode [l', r']], refs0 ++ [.node acc0.length]) := by
                rw [simpleLoop_succ, hprev]; simp only [hkr, ↓reduceIte, hgk, hL, hR]
              dsimp only; rw [hstep]
              refine ⟨by simp [hLen], by simp; omega, hInv1, fun i hi hi2 hir => ?_⟩
              by_cases hik : i < k
              · have hi0 : i < refs0.length := by omega
                have hm := hSpec i hik hi0 hir
                have hidxEq : (refs0 ++ [.node acc0.length])[i]'hi2 = refs0[i]'hi0 :=
                  List.getElem_append_left hi0
                dsimp only; rw [hidxEq]
                have ha := hinvAppend hInv1 (refs0[i]'hi0) hm.2.2
                exact ⟨fun x => by rw [ha.1 x]; exact hm.1 x, by rw [ha.2]; exact hm.2.1,
                  by cases hr0 : refs0[i]'hi0 <;> simp [hr0] at hm ⊢; exact Nat.lt_trans hm.2.2 (by simp)⟩
              · have hieq : i = k := by omega
                subst i
                have hidxEq : (refs0 ++ [.node acc0.length])[k]'hi2 = .node acc0.length := by
                  rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
                have hgetNew : (acc0 ++ [NNFNode.andNode [l', r']])[acc0.length]? =
                    some (.andNode [l', r']) := by simp
                have hchNew : ∀ c ∈ ([l', r'] : List Nat), c < acc0.length := fun c hc => by
                  simp at hc; rcases hc with rfl | rfl <;> omega
                dsimp only; rw [hidxEq]
                refine ⟨fun x => ?_, ?_, by simp⟩
                · simp only [SimpRef.eval]
                  rw [evalAt_andNode hgetNew hchNew]
                  simp only [List.all_cons, List.all_nil, Bool.and_true]
                  rw [evalAt_append_prefix acc0 _ x l' hlLtA,
                    evalAt_append_prefix acc0 _ x r' hrLtA, hevalK x, hL, hR]
                  simp [SimpRef.eval]
                · simp only [SimpRef.vars]
                  rw [varsAt_andNode hgetNew hchNew, hvarsK]
                  intro w hw
                  rcases (mem_unionFinsets [l', r'] _ w).1 hw with ⟨c, hc, hwc⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                  rcases hc with hcl | hcr
                  · rw [hcl, varsAt_append_prefix acc0 _ l' hlLtA] at hwc
                    exact Finset.mem_union_left _ (hlVarsSub hwc)
                  · rw [hcr, varsAt_append_prefix acc0 _ r' hrLtA] at hwc
                    exact Finset.mem_union_right _ (hrVarsSub hwc)
        | orNode kids =>
          set crefs := kids.map fun c => refs0.getD c (.const false)
          have hcrefsOk : ∀ sr ∈ crefs, match sr with
              | .const _ => True | .node idx => idx < acc0.length := by
            intro sr hsr
            rcases List.mem_map.1 hsr with ⟨c, hc, rfl⟩
            have hck := hch c hc
            have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
            have hm := hSpec c hck (by omega) hcR
            rw [hgetD0 c hck]; exact hm.2.2
          have hevalC : ∀ x : Fin n → Bool,
              evalAt G.nodes x k = crefs.any (fun sr => sr.eval acc0 x) := fun x => by
            rw [evalAt_orNode hgk hch, List.any_map]
            apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Function.comp_apply]
            constructor <;> rintro ⟨c, hc, hval⟩ <;> refine ⟨c, hc, ?_⟩
            · have hck := hch c hc
              have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
              have hm := hSpec c hck (by omega) hcR
              rw [hgetD0 c hck, hm.1 x]; exact hval
            · have hck := hch c hc
              have hcR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc hck
              have hm := hSpec c hck (by omega) hcR
              rw [hgetD0 c hck, hm.1 x] at hval; exact hval
          have hdisjC : ∀ (p q : Fin crefs.length), p.val < q.val →
              ∀ x : Fin n → Bool, ¬(crefs[p].eval acc0 x = true ∧ crefs[q].eval acc0 x = true) := by
            intro p q hpq x
            have hlenEq : crefs.length = kids.length := List.length_map ..
            have hpK : p.val < kids.length := hlenEq ▸ p.isLt
            have hqK : q.val < kids.length := hlenEq ▸ q.isLt
            have hpLt := hch kids[p.val] (List.getElem_mem hpK)
            have hqLt := hch kids[q.val] (List.getElem_mem hqK)
            have hpR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk _ (List.getElem_mem hpK) hpLt
            have hqR := nnfReachableFrom_child G.nodes G.root k hkr _ hgk _ (List.getElem_mem hqK) hqLt
            have hmP := hSpec _ hpLt (by omega) hpR
            have hmQ := hSpec _ hqLt (by omega) hqR
            have hpEq : crefs[p] = refs0[kids[p.val]]'(by omega) := by
              change (kids.map _)[p.val]'p.isLt = _; rw [List.getElem_map]; exact hgetD0 _ hpLt
            have hqEq : crefs[q] = refs0[kids[q.val]]'(by omega) := by
              change (kids.map _)[q.val]'q.isLt = _; rw [List.getElem_map]; exact hgetD0 _ hqLt
            rw [hpEq, hqEq, hmP.1 x, hmQ.1 x]
            exact h.1.2.2 k kids hgk ⟨p.val, hpK⟩ ⟨q.val, hqK⟩ hpq x
          have hvarsC : simpsVars acc0 crefs ⊆ varsAt G.nodes k := by
            have go : ∀ (ls : List Nat) (hl : ∀ c ∈ ls, c < k ∧ c ∈ reach),
                simpsVars acc0 (ls.map fun c => refs0.getD c (.const false)) ⊆
                  unionFinsets ls (varsAt G.nodes) := by
              intro ls hl w hw
              induction ls with
              | nil => simp [simpsVars] at hw
              | cons c cs ihs =>
                simp only [List.map_cons, simpsVars, Finset.mem_union] at hw
                rcases hw with hw1 | hw2
                · have hck := (hl c (List.mem_cons_self ..)).1
                  have hcR := (hl c (List.mem_cons_self ..)).2
                  have hm := hSpec c hck (by omega) hcR
                  rw [hgetD0 c hck] at hw1
                  exact (mem_unionFinsets (c :: cs) _ w).2 ⟨c, List.mem_cons_self .., hm.2.1 hw1⟩
                · have hw2' := ihs (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) hw2
                  rcases (mem_unionFinsets cs _ w).1 hw2' with ⟨c', hc', hwc'⟩
                  exact (mem_unionFinsets (c :: cs) _ w).2 ⟨c', List.mem_cons_of_mem _ hc', hwc'⟩
            rw [varsAt_orNode hgk hch]
            exact go kids fun c hc =>
              ⟨hch c hc, nnfReachableFrom_child G.nodes G.root k hkr _ hgk c hc (hch c hc)⟩
          by_cases hHasTrue : crefs.any (fun r => r == .const true) = true
          · have hstep : simpleLoop G reach (k + 1) = (acc0, refs0 ++ [.const true]) := by
              rw [simpleLoop_succ, hprev]; simp only [hkr, ↓reduceIte, hgk]
              have hct : (kids.map fun c => refs0.getD c (.const false)).any
                  (fun r => r == .const true) = true := hHasTrue
              simp only [hct, ↓reduceIte]
            dsimp only; rw [hstep]
            refine ⟨by simp [hLen], Nat.le_trans hSz (Nat.le_succ k), hInv, fun i hi hi2 hir => ?_⟩
            by_cases hik : i < k
            · have hi0 : i < refs0.length := by omega
              have hidxEq : (refs0 ++ [.const true])[i]'hi2 = refs0[i]'hi0 := List.getElem_append_left hi0
              dsimp only; rw [hidxEq]; exact hSpec i hik hi0 hir
            · have hieq : i = k := by omega
              subst i
              have hidxEq : (refs0 ++ [.const true])[k]'hi2 = .const true := by
                rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
              dsimp only; rw [hidxEq]
              refine ⟨fun x => ?_, Finset.empty_subset _, trivial⟩
              rw [hevalC x]; symm
              rcases List.any_eq_true.1 hHasTrue with ⟨sr, hsr, hsrEq⟩
              have hsrT : sr = .const true := beq_iff_eq.1 hsrEq
              subst hsrT
              exact List.any_eq_true.2 ⟨.const true, hsr, rfl⟩
          · have hNoTrue : ¬crefs.any (fun r => r == .const true) := by simp [hHasTrue]
            have hexp := expandOrList_spec hInv crefs hNoTrue hcrefsOk hdisjC
            dsimp only at hexp
            rcases hexp with ⟨hflatBound, hflatEval, hflatDet, hflatVars⟩
            set flat := crefs.flatMap (simpExpandOrChild acc0)
            have hHasFalse : (kids.map fun c => refs0.getD c (.const false)).any
                (fun r => r == .const true) = false := Bool.eq_false_iff.2 hHasTrue
            have hflatEq : (kids.map fun c => refs0.getD c (.const false)).flatMap
                (simpExpandOrChild acc0) = flat := rfl
            cases hflat : flat with
            | nil =>
              have hstep : simpleLoop G reach (k + 1) = (acc0, refs0 ++ [.const false]) := by
                rw [simpleLoop_succ, hprev]; simp only [hkr, ↓reduceIte, hgk]
                simp only [hHasFalse, Bool.false_eq_true, ↓reduceIte, hflatEq, hflat]
              dsimp only; rw [hstep]
              refine ⟨by simp [hLen], Nat.le_trans hSz (Nat.le_succ k), hInv, fun i hi hi2 hir => ?_⟩
              by_cases hik : i < k
              · have hi0 : i < refs0.length := by omega
                have hidxEq : (refs0 ++ [.const false])[i]'hi2 = refs0[i]'hi0 :=
                  List.getElem_append_left hi0
                dsimp only; rw [hidxEq]; exact hSpec i hik hi0 hir
              · have hieq : i = k := by omega
                subst i
                have hidxEq : (refs0 ++ [.const false])[k]'hi2 = .const false := by
                  rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
                dsimp only; rw [hidxEq]
                refine ⟨fun x => ?_, Finset.empty_subset _, trivial⟩
                rw [hevalC x, ← hflatEval x, hflat]; rfl
            | cons c0 tl =>
              cases tl with
              | nil =>
                have hc0Mem : c0 ∈ flat := by rw [hflat]; exact List.mem_cons_self ..
                have hc0B := (hflatBound c0 hc0Mem).1
                have hstep : simpleLoop G reach (k + 1) = (acc0, refs0 ++ [.node c0]) := by
                  rw [simpleLoop_succ, hprev]; simp only [hkr, ↓reduceIte, hgk]
                  simp only [hHasFalse, Bool.false_eq_true, ↓reduceIte, hflatEq, hflat]
                dsimp only; rw [hstep]
                refine ⟨by simp [hLen], Nat.le_trans hSz (Nat.le_succ k), hInv, fun i hi hi2 hir => ?_⟩
                by_cases hik : i < k
                · have hi0 : i < refs0.length := by omega
                  have hidxEq : (refs0 ++ [.node c0])[i]'hi2 = refs0[i]'hi0 :=
                    List.getElem_append_left hi0
                  dsimp only; rw [hidxEq]; exact hSpec i hik hi0 hir
                · have hieq : i = k := by omega
                  subst i
                  have hidxEq : (refs0 ++ [.node c0])[k]'hi2 = .node c0 := by
                    rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
                  dsimp only; rw [hidxEq]
                  refine ⟨fun x => ?_, ?_, hc0B⟩
                  · rw [hevalC x, ← hflatEval x, hflat]; simp [SimpRef.eval]
                  · simp only [SimpRef.vars]; exact (hflatVars c0 hc0Mem).trans hvarsC
              | cons c1 tl2 =>
                have hc0Mem : c0 ∈ flat := by rw [hflat]; exact List.mem_cons_self ..
                have hc0B := (hflatBound c0 hc0Mem).1
                have hlenGe2 : 2 ≤ flat.length := by rw [hflat]; simp
                have hsatO : (∃ x : Fin n → Bool,
                      evalAt (acc0 ++ [.orNode flat]) x acc0.length = true) ∧
                    (varsAt (acc0 ++ [.orNode flat]) acc0.length).Nonempty := by
                  rcases hInv.sat c0 hc0B with ⟨⟨x0, hx0⟩, ⟨w0, hw0⟩⟩
                  have hgetNew : (acc0 ++ [NNFNode.orNode flat])[acc0.length]? = some (.orNode flat) := by simp
                  have hchNew : ∀ c ∈ flat, c < acc0.length := fun c hc => (hflatBound c hc).1
                  refine ⟨⟨x0, ?_⟩, ⟨w0, ?_⟩⟩
                  · rw [evalAt_orNode hgetNew hchNew]
                    exact List.any_eq_true.2 ⟨c0, hc0Mem,
                      by rw [evalAt_append_prefix acc0 _ x0 c0 hc0B]; exact hx0⟩
                  · rw [varsAt_orNode hgetNew hchNew]
                    exact (mem_unionFinsets flat _ w0).2 ⟨c0, hc0Mem,
                      by rw [varsAt_append_prefix acc0 _ c0 hc0B]; exact hw0⟩
                have hInv1 : SimpleTableInv T (acc0 ++ [.orNode flat]) :=
                  hInv.push (.orNode flat)
                    (fun c hc => (hflatBound c hc).1)
                    (fun _ h => by cases h)
                    ⟨hlenGe2, fun c hc => (hflatBound c hc).2⟩
                    hsatO (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                    (fun ks heq p q hpq x => by
                      cases heq; exact (List.pairwise_iff_getElem.1 hflatDet) p.val q.val p.isLt q.isLt hpq x)
                have hstep : simpleLoop G reach (k + 1) =
                    (acc0 ++ [.orNode flat], refs0 ++ [.node acc0.length]) := by
                  rw [simpleLoop_succ, hprev]; simp only [hkr, ↓reduceIte, hgk]
                  simp only [hHasFalse, Bool.false_eq_true, ↓reduceIte, hflatEq, hflat]
                dsimp only; rw [hstep]
                refine ⟨by simp [hLen], by simp; omega, hInv1, fun i hi hi2 hir => ?_⟩
                by_cases hik : i < k
                · have hi0 : i < refs0.length := by omega
                  have hidxEq : (refs0 ++ [.node acc0.length])[i]'hi2 = refs0[i]'hi0 :=
                    List.getElem_append_left hi0
                  dsimp only; rw [hidxEq]
                  have ha := hinvAppend hInv1 (refs0[i]'hi0) (hSpec i hik hi0 hir).2.2
                  have hm := hSpec i hik hi0 hir
                  exact ⟨fun x => by rw [ha.1 x]; exact hm.1 x, by rw [ha.2]; exact hm.2.1,
                    by cases hr0 : refs0[i]'hi0 <;> simp [hr0] at hm ⊢; exact Nat.lt_trans hm.2.2 (by simp)⟩
                · have hieq : i = k := by omega
                  subst i
                  have hidxEq : (refs0 ++ [.node acc0.length])[k]'hi2 = .node acc0.length := by
                    rw [List.getElem_append_right (by omega : refs0.length ≤ k)]; simp [hLen]
                  have hgetNew : (acc0 ++ [NNFNode.orNode flat])[acc0.length]? =
                      some (.orNode flat) := by simp
                  have hchNew : ∀ c ∈ flat, c < acc0.length := fun c hc => (hflatBound c hc).1
                  dsimp only; rw [hidxEq]
                  refine ⟨fun x => ?_, ?_, by simp⟩
                  · simp only [SimpRef.eval]
                    rw [evalAt_orNode hgetNew hchNew, hevalC x, ← hflatEval x]
                    apply Bool.eq_iff_iff.2; simp only [List.any_eq_true]
                    constructor <;> rintro ⟨c, hc, hval⟩ <;> refine ⟨c, hc, ?_⟩
                    · rw [evalAt_append_prefix acc0 _ x c (hflatBound c hc).1] at hval; exact hval
                    · rw [evalAt_append_prefix acc0 _ x c (hflatBound c hc).1]; exact hval
                  · simp only [SimpRef.vars]
                    rw [varsAt_orNode hgetNew hchNew]
                    intro w hw
                    rcases (mem_unionFinsets flat _ w).1 hw with ⟨c, hc, hwc⟩
                    rw [varsAt_append_prefix acc0 _ c (hflatBound c hc).1] at hwc
                    exact hvarsC (hflatVars c hc hwc)
    · have hstep : simpleLoop G reach (k + 1) = (acc0, refs0 ++ [.const false]) := by
        simp [simpleLoop, hprev, hkr]
      dsimp only; rw [hstep]
      refine ⟨by simp [hLen], Nat.le_trans hSz (Nat.le_succ k), hInv, fun i hi hi2 hir => ?_⟩
      have hik : i < k := by
        by_contra hge; have : i = k := by omega
        subst this; exact hkr hir
      have hi0 : i < refs0.length := by omega
      have hidxEq : (refs0 ++ [.const false])[i]'hi2 = refs0[i]'hi0 := List.getElem_append_left hi0
      dsimp only; rw [hidxEq]; exact hSpec i hik hi0 hir

/-- Helper: every `NNF` vertex with `SimpleTableInv T acc` yields `IsStructDDNNF T ⟨acc, root⟩`. -/
private theorem isStructDDNNF_of_simpleTableInv {n : Nat} {T : Vtree n}
    (hT : T.IsValid) {acc : List (NNFNode n)} {root : Nat}
    (hinv : SimpleTableInv T acc) (hroot : root < acc.length) :
    IsStructDDNNF T ⟨acc, root⟩ :=
  have hwf : WellFormed ⟨acc, root⟩ := ⟨hroot, hinv.dag⟩
  have hresp : RespectsVtree T ⟨acc, root⟩ := ⟨hT, hinv.litIn, hinv.andSub⟩
  ⟨⟨hwf, isDecomposable_of_respectsVtree hinv.bin hresp, hinv.det⟩, hinv.bin, hresp⟩

private theorem nodup_of_lt_ne {α : Type*} : ∀ l : List α,
    (∀ (p q : Fin l.length), p.val < q.val → l[p] ≠ l[q]) → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: xs, hp => List.nodup_cons.2 ⟨fun hx => by
      rcases List.getElem_of_mem hx with ⟨j, hj, hxj⟩
      exact hp ⟨0, Nat.succ_pos _⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩ (Nat.succ_pos j) hxj.symm,
    nodup_of_lt_ne xs fun p q hpq =>
      hp ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩
        (Nat.succ_lt_succ hpq)⟩

/-- Complete specification of `simpleStructDDNNF`: outputs a simple `IsStructDDNNF T` DAG of size
at most `G.size`, edgeSize at most `G.size * (G.size + 1)`, identical semantics, and subset
variable support. -/
theorem simpleStructDDNNF_spec {n : Nat} {T : Vtree n} {G : NNF n} (h : IsStructDDNNF T G) :
    let G' := simpleStructDDNNF G
    IsStructDDNNF T G' ∧ IsSimpleNNF G' ∧
    G'.size ≤ G.size ∧ G'.edgeSize ≤ G.size * (G.size + 1) ∧
    (∀ x : Fin n → Bool, evalNNF G' x = evalNNF G x) ∧
    varsNNF G' ⊆ varsNNF G := by
  have hwf := h.1.1
  have hsp := simpleLoop_spec h G.nodes.length (Nat.le_refl _)
  rcases hres : simpleLoop G (nnfReachableFrom G.nodes G.root) G.nodes.length with ⟨acc, refs⟩
  dsimp only at hsp; rw [hres] at hsp
  rcases hsp with ⟨hLen, hSz, hInv, hSpec⟩
  dsimp only at hLen hSz hInv hSpec
  have hrootR : G.root ∈ nnfReachableFrom G.nodes G.root := mem_nnfReachableFrom_self G.nodes G.root
  have hm := hSpec G.root hwf.1 (by rw [hLen]; exact hwf.1) hrootR
  have hgetD : refs.getD G.root (.const false) = refs[G.root]'(by rw [hLen]; exact hwf.1) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hLen]; exact hwf.1)]
  cases hrootRef : refs.getD G.root (.const false) with
  | const b =>
    have hEq : simpleStructDDNNF G = ⟨[.const b], 0⟩ := by
      dsimp only [simpleStructDDNNF]; rw [hres]; dsimp only; rw [hrootRef]
    have hwfC : WellFormed (⟨[.const b], 0⟩ : NNF n) := ⟨Nat.zero_lt_one, fun i nd hi c hc => by
      have hi0 : i = 0 := by cases i with | zero => rfl | succ m => simp at hi
      subst hi0; simp at hi; subst hi; simp [NNFNode.children] at hc⟩
    have hddC : IsDDNNF (⟨[.const b], 0⟩ : NNF n) :=
      ⟨hwfC, fun i _ hi => by cases i <;> simp at hi,
        fun i _ hi => by cases i <;> simp at hi⟩
    have hstC : IsStructDDNNF T (⟨[.const b], 0⟩ : NNF n) :=
      ⟨hddC, fun i _ hi => by cases i <;> simp at hi,
        ⟨h.2.2.1, fun i _ _ hi => by cases i <;> simp at hi,
          fun i _ _ hi => by cases i <;> simp at hi⟩⟩
    have hGsize : 1 ≤ G.size := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hwf.1)
    dsimp only; rw [hEq]
    refine ⟨hstC, Or.inl ⟨b, rfl⟩, hGsize, ?_, fun x => ?_, ?_⟩
    · change 1 + 0 ≤ G.size * (G.size + 1)
      calc 1 + 0 = 1 * 1 := rfl
        _ ≤ G.size * (G.size + 1) := Nat.mul_le_mul hGsize (by omega)
    · rw [← hgetD, hrootRef] at hm
      change evalAt ([NNFNode.const b] : List (NNFNode n)) x 0 = evalAt G.nodes x G.root
      rw [evalAt_const _ x (rfl : ([NNFNode.const b] : List (NNFNode n))[0]? = some (.const b))]
      exact hm.1 x
    · change varsAt ([NNFNode.const b] : List (NNFNode n)) 0 ⊆ _
      rw [varsAt_const _ (rfl : ([NNFNode.const b] : List (NNFNode n))[0]? = some (.const b))]
      exact Finset.empty_subset _
  | node r =>
    have hrLt : r < acc.length := by rw [← hgetD, hrootRef] at hm; exact hm.2.2
    have hstructRaw : IsStructDDNNF T ⟨acc, r⟩ :=
      isStructDDNNF_of_simpleTableInv h.2.2.1 hInv hrLt
    have hcomp := compactReachableNNF_spec hstructRaw
    have hEq : simpleStructDDNNF G = compactReachableNNF ⟨acc, r⟩ := by
      dsimp only [simpleStructDDNNF]; rw [hres]; dsimp only; rw [hrootRef]
    dsimp only at hcomp
    rcases hcomp with ⟨hcStruct, hcReach, hcSz, _, _, hcEval, hcVars, hcOrig, hcFwd⟩
    set G' := compactReachableNNF ⟨acc, r⟩
    set mp := (compactReachableLoop ⟨acc, r⟩ (nnfReachableFrom acc r) acc.length).2
    have hsatG' : ∀ i : Nat, i < G'.nodes.length →
        (∃ x : Fin n → Bool, evalAt G'.nodes x i = true) ∧ (varsAt G'.nodes i).Nonempty := by
      intro i hi
      rcases hcOrig i hi with ⟨orig, horigLt, _, hev, hvs, _⟩
      rcases hInv.sat orig horigLt with ⟨⟨x, hx⟩, hv⟩
      exact ⟨⟨x, by rw [hev x]; exact hx⟩, by rw [hvs]; exact hv⟩
    have hsimpG' : IsSimpleNNF G' := by
      right
      refine ⟨hcStruct.1.1, hcReach, fun i nd hnd => ?_, hsatG'⟩
      have hiLt : i < G'.nodes.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnd; cases hnd
      rcases hcOrig i hiLt with ⟨orig, horigLt, horigR, _, _, hndEq⟩
      rw [hndEq] at hnd
      cases hgo : acc[orig]? with
      | none => rw [hgo] at hnd; cases hnd
      | some nd0 =>
        rw [hgo, Option.map_some, Option.some.injEq] at hnd
        have hno0 := hInv.noConstOr orig nd0 hgo
        subst hnd
        cases nd0 with
        | const _ => exact hno0
        | lit _ _ | andNode _ => simp [remapNNFNode]
        | orNode ks =>
          simp only [remapNNFNode]
          refine ⟨by simp [hno0.1], fun c hc ⟨ks', hcks'⟩ => ?_⟩
          rcases List.mem_map.1 hc with ⟨d, hd, rfl⟩
          have hdLt : d < orig := hInv.dag orig (.orNode ks) hgo d hd
          have hdR : d ∈ nnfReachableFrom acc r :=
            nnfReachableFrom_child acc r orig horigR _ hgo d hd hdLt
          rcases hcFwd d (Nat.lt_trans hdLt horigLt) hdR with ⟨_, hdEq⟩
          rw [hdEq] at hcks'
          cases hgd : acc[d]? with
          | none => rw [hgd] at hcks'; cases hcks'
          | some ndD =>
            rw [hgd, Option.map_some, Option.some.injEq] at hcks'
            cases ndD with
            | const _ | lit _ _ | andNode _ => simp [remapNNFNode] at hcks'
            | orNode dks => exact hno0.2 d hd ⟨dks, hgd⟩
    have hG'size : G'.size ≤ G.size := le_trans hcSz hSz
    have harityLe : ∀ nd ∈ G'.nodes, nd.arity ≤ G'.nodes.length := by
      intro nd hndMem
      rcases List.getElem_of_mem hndMem with ⟨i, hiLt, rfl⟩
      have hgetI : G'.nodes[i]? = some (G'.nodes[i]'hiLt) := List.getElem?_eq_getElem hiLt
      cases hnd : G'.nodes[i]'hiLt with
      | const _ | lit _ _ => simp [NNFNode.arity]
      | andNode ks =>
        rw [hnd] at hgetI
        rcases hcStruct.2.1 i ks hgetI with ⟨l, r, rfl⟩
        have hch := hcStruct.1.1.2 i (.andNode [l, r]) hgetI
        have hltL : l < i := hch l (List.mem_cons_self ..)
        have hltR : r < i := hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hne : l ≠ r := by
          intro hlr; subst hlr
          have hdisj := hcStruct.1.2.1 i [l, l] hgetI ⟨0, by simp⟩ ⟨1, by simp⟩ Nat.zero_lt_one
          have hnon := (hsatG' l (Nat.lt_trans hltL hiLt)).2
          rcases hnon with ⟨w, hw⟩
          exact Finset.disjoint_left.1 hdisj hw hw
        simp only [NNFNode.arity, List.length_cons, List.length_nil]
        omega
      | orNode ks =>
        rw [hnd] at hgetI
        have hch := hcStruct.1.1.2 i (.orNode ks) hgetI
        have hnodup : ks.Nodup := by
          apply nodup_of_lt_ne ks
          intro p q hpq heq
          have hpLt : ks[p] < G'.nodes.length := Nat.lt_trans (hch ks[p] (List.getElem_mem p.isLt)) hiLt
          rcases (hsatG' ks[p] hpLt).1 with ⟨x, hx⟩
          have hdet := hcStruct.1.2.2 i ks hgetI p q hpq x
          apply hdet
          refine ⟨hx, ?_⟩
          rw [← heq]; exact hx
        have hsub : ks.toFinset ⊆ Finset.range G'.nodes.length := fun c hc =>
          Finset.mem_range.2 (Nat.lt_trans (hch c (List.mem_toFinset.1 hc)) hiLt)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, List.toFinset_card_of_nodup hnodup] at hle
        exact hle
    have hsumLe : ∀ (l : List (NNFNode n)),
        (∀ nd ∈ l, nd.arity ≤ G'.nodes.length) →
        (l.map NNFNode.arity).sum ≤ l.length * G'.nodes.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons nd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hl nd (List.mem_cons_self ..)
        have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        omega
    have hG'edge : G'.edgeSize ≤ G.size * (G.size + 1) := by
      have h1 := hsumLe G'.nodes harityLe
      have h2 : G'.size ≤ G.size := hG'size
      change G'.nodes.length + (G'.nodes.map NNFNode.arity).sum ≤ G.size * (G.size + 1)
      calc G'.nodes.length + (G'.nodes.map NNFNode.arity).sum
          ≤ G'.nodes.length + G'.nodes.length * G'.nodes.length := by omega
        _ = G'.nodes.length * (G'.nodes.length + 1) := by ring
        _ ≤ G.size * (G.size + 1) := Nat.mul_le_mul h2 (Nat.succ_le_succ h2)
    have hG'eval : ∀ x : Fin n → Bool, evalNNF G' x = evalNNF G x := fun x => by
      rw [hcEval x]
      change evalAt acc x r = evalAt G.nodes x G.root
      rw [← hgetD, hrootRef] at hm; exact hm.1 x
    have hG'vars : varsNNF G' ⊆ varsNNF G := by
      rw [hcVars]
      change varsAt acc r ⊆ varsAt G.nodes G.root
      rw [← hgetD, hrootRef] at hm; exact hm.2.1
    dsimp only; rw [hEq]
    exact ⟨hcStruct, hsimpG', hG'size, hG'edge, hG'eval, hG'vars⟩

/-! ## Section 3: Vtree-Complete Smoothing & 1-Certificates (`Definition 6`, `Fact 1`) -/

/-- The unique lowest vtree node `T.lowestCover (varsAt G.nodes i)` covering vertex `i`'s variables. -/
def dnodeOf {n : Nat} (T : Vtree n) (G : NNF n) (i : Nat) : Vtree n :=
  T.lowestCover (varsAt G.nodes i)

/-- Every subtree of a valid `Vtree` satisfies `u.vars ⊆ w.vars → u.Subtree w ∨ Disjoint` via
`Vtree.lowestCover_spec`: helper showing `u.Subtree w → w.Subtree u → u = w`. -/
theorem vtree_subtree_antisymm {n : Nat} {u w : Vtree n}
    (huw : u.Subtree w) (hwu : w.Subtree u) : u = w := by
  have hle : ∀ {a b : Vtree n}, a.Subtree b → vtreeSize a ≤ vtreeSize b := by
    intro a b hab
    induction b with
    | leaf x => simp only [Vtree.Subtree] at hab; subst hab; exact Nat.le_refl _
    | node l r ihl ihr =>
      rcases hab with rfl | hl | hr
      · exact Nat.le_refl _
      · have := ihl hl; simp only [vtreeSize]; omega
      · have := ihr hr; simp only [vtreeSize]; omega
  have heqSz : vtreeSize u = vtreeSize w := Nat.le_antisymm (hle huw) (hle hwu)
  cases w with
  | leaf x => simp only [Vtree.Subtree] at huw; exact huw
  | node l r =>
    rcases huw with rfl | hl | hr
    · rfl
    · have := hle hl; simp only [vtreeSize] at heqSz; omega
    · have := hle hr; simp only [vtreeSize] at heqSz; omega

/-- First leaf variable occurring in a `Vtree n`. -/
def vtreeFirstVar {n : Nat} : Vtree n → Fin n
  | .leaf w => w
  | .node l _ => vtreeFirstVar l

/-- Subtree ordering on valid subtrees is determined by variable subset inclusion:
if both `u` and `b` are subtrees of a valid `a` and `u.vars ⊆ b.vars`, then `u.Subtree b`. -/
theorem vtree_subtree_of_vars_subset {n : Nat} : ∀ {a : Vtree n}, a.IsValid →
    ∀ {u b : Vtree n}, u.Subtree a → b.Subtree a → u.vars ⊆ b.vars → u.Subtree b
  | .leaf w, _, u, b, hu, hb, _ => by
    simp only [Vtree.Subtree] at hu hb; rw [hu, hb]; exact Vtree.Subtree.refl _
  | .node l r, ha, u, b, hu, hb, hub => by
    rcases hb with rfl | hbl | hbr
    · exact hu
    · rcases hu with rfl | hul | hur
      · exfalso
        rcases r.vars_nonempty with ⟨w, hw⟩
        have hwB : w ∈ b.vars := hub (by simp [Vtree.vars, hw])
        have hwL : w ∈ l.vars := hbl.vars_subset hwB
        exact Finset.disjoint_left.1 ha.2.2 hwL hw
      · exact vtree_subtree_of_vars_subset ha.1 hul hbl hub
      · exfalso
        rcases u.vars_nonempty with ⟨w, hw⟩
        have hwL : w ∈ l.vars := hbl.vars_subset (hub hw)
        have hwR : w ∈ r.vars := hur.vars_subset hw
        exact Finset.disjoint_left.1 ha.2.2 hwL hwR
    · rcases hu with rfl | hul | hur
      · exfalso
        rcases l.vars_nonempty with ⟨w, hw⟩
        have hwB : w ∈ b.vars := hub (by simp [Vtree.vars, hw])
        have hwR : w ∈ r.vars := hbr.vars_subset hwB
        exact Finset.disjoint_left.1 ha.2.2 hw hwR
      · exfalso
        rcases u.vars_nonempty with ⟨w, hw⟩
        have hwR : w ∈ r.vars := hbr.vars_subset (hub hw)
        have hwL : w ∈ l.vars := hul.vars_subset hw
        exact Finset.disjoint_left.1 ha.2.2 hwL hwR
      · exact vtree_subtree_of_vars_subset ha.2.1 hur hbr hub

/-- If `u` is a subtree of a valid `T` and `S = u.vars`, then `T.lowestCover S = u`. -/
theorem lowestCover_of_subtree_vars {n : Nat} {T u : Vtree n}
    (hT : T.IsValid) (hu : u.Subtree T) :
    T.lowestCover u.vars = u := by
  have hlc := T.lowestCover_spec hT u.vars u.vars_nonempty hu.vars_subset
  exact vtree_subtree_antisymm ((hlc.2.2.2 u hu).1 Finset.Subset.rfl)
    (vtree_subtree_of_vars_subset hT hu hlc.1 hlc.2.1)

/-- Left child of a subtree of `T` is a subtree of `T`. -/
theorem vtree_subtree_left {n : Nat} {l r T : Vtree n}
    (h : (Vtree.node l r).Subtree T) : l.Subtree T :=
  have hl : l.Subtree (.node l r) := Or.inr (Or.inl (Vtree.Subtree.refl l))
  Vtree.Subtree.trans hl h

/-- Right child of a subtree of `T` is a subtree of `T`. -/
theorem vtree_subtree_right {n : Nat} {l r T : Vtree n}
    (h : (Vtree.node l r).Subtree T) : r.Subtree T :=
  have hr : r.Subtree (.node l r) := Or.inr (Or.inr (Vtree.Subtree.refl r))
  Vtree.Subtree.trans hr h

/-- Every variable in a valid vtree `T` corresponds to a leaf subtree of `T`. -/
theorem vtree_leaf_subtree_of_mem {n : Nat} {T : Vtree n} {w : Fin n}
    (hT : T.IsValid) (hw : w ∈ T.vars) : (Vtree.leaf w).Subtree T := by
  induction T with
  | leaf u =>
    simp only [Vtree.vars, Finset.mem_singleton] at hw; subst hw; exact Vtree.Subtree.refl _
  | node l r ihl ihr =>
    simp only [Vtree.vars, Finset.mem_union] at hw
    rcases hw with h | h
    · exact (ihl hT.1 h).trans (Or.inr (Or.inl (Vtree.Subtree.refl _)))
    · exact (ihr hT.2.1 h).trans (Or.inr (Or.inr (Vtree.Subtree.refl _)))

/-- Subtree relation is monotone with respect to `vtreeSize`. -/
theorem vtreeSize_le_of_subtree {n : Nat} : ∀ {u v : Vtree n},
    u.Subtree v → vtreeSize u ≤ vtreeSize v
  | _, .leaf _, h => by simp [Vtree.Subtree] at h; subst h; exact Nat.le_refl _
  | _, .node l r, h => by
    rcases h with rfl | hl | hr
    · exact Nat.le_refl _
    · have := vtreeSize_le_of_subtree hl; simp [vtreeSize]; omega
    · have := vtreeSize_le_of_subtree hr; simp [vtreeSize]; omega

/-- For any `IsStructDDNNF T G`, if vertex `i` has nonempty support then `dnodeOf T G i` is a
subtree of `T` covering `varsAt G.nodes i`, and for any binary `andNode [l, r]` whose children
have nonempty support, `dnodeOf T G i` equals the parent vtree split `.node vL vR`. -/
theorem dnodeOf_props {n : Nat} {T : Vtree n} {G : NNF n} (h : IsStructDDNNF T G) :
    (∀ i : Nat, (varsAt G.nodes i).Nonempty →
      (dnodeOf T G i).Subtree T ∧ varsAt G.nodes i ⊆ (dnodeOf T G i).vars) ∧
    (∀ i l r : Nat, G.nodes[i]? = some (NNFNode.andNode [l, r]) →
      (varsAt G.nodes l).Nonempty → (varsAt G.nodes r).Nonempty →
      ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧ dnodeOf T G i = .node vL vR ∧
        ((varsAt G.nodes l ⊆ vL.vars ∧ varsAt G.nodes r ⊆ vR.vars) ∨
         (varsAt G.nodes l ⊆ vR.vars ∧ varsAt G.nodes r ⊆ vL.vars))) := by
  refine ⟨fun i hne => ?_, fun i l r hnd hlne hrne => ?_⟩
  · have hsubT : varsAt G.nodes i ⊆ T.vars := varsAt_subset_vtree_of_respects h.1.1 h.2.1 h.2.2 i
    have hlc := T.lowestCover_spec h.2.2.1 (varsAt G.nodes i) hne hsubT
    exact ⟨hlc.1, hlc.2.1⟩
  · rcases h.2.2.2.2 i l r hnd with ⟨vL, vR, hsub, hdir⟩
    have hlt := h.1.1.2 i (.andNode [l, r]) hnd
    have hvars : varsAt G.nodes i = varsAt G.nodes l ∪ varsAt G.nodes r := by
      rw [varsAt_andNode hnd hlt]; simp [unionFinsets, List.foldr_cons, List.foldr_nil]
    have hsubT : varsAt G.nodes i ⊆ (Vtree.node vL vR).vars := by
      rw [hvars, Vtree.vars]
      rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact Finset.union_subset_union hl hr
      · exact (Finset.union_subset_union hl hr).trans
          (fun w hw => by simp only [Finset.mem_union] at hw ⊢; exact hw.symm)
    have hlc1 : (dnodeOf T G i).Subtree (Vtree.node vL vR) :=
      ((T.lowestCover_spec h.2.2.1 (varsAt G.nodes i)
        (by rw [hvars]; exact hlne.mono Finset.subset_union_left)
        (hsubT.trans hsub.vars_subset)).2.2.2 (Vtree.node vL vR) hsub).1 hsubT
    have hcov : varsAt G.nodes i ⊆ (dnodeOf T G i).vars :=
      (T.lowestCover_spec h.2.2.1 (varsAt G.nodes i)
        (by rw [hvars]; exact hlne.mono Finset.subset_union_left)
        (hsubT.trans hsub.vars_subset)).2.1
    have hval := hsub.isValid h.2.2.1
    have heq : dnodeOf T G i = .node vL vR := by
      rcases hlc1 with heq0 | hll | hrr
      · exact heq0
      · exfalso
        rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rcases hrne with ⟨w, hw⟩
          have hwL := hll.vars_subset (hcov (by rw [hvars]; exact Finset.mem_union_right _ hw))
          exact Finset.disjoint_left.1 hval.2.2 hwL (hr hw)
        · rcases hlne with ⟨w, hw⟩
          have hwL := hll.vars_subset (hcov (by rw [hvars]; exact Finset.mem_union_left _ hw))
          exact Finset.disjoint_left.1 hval.2.2 hwL (hl hw)
      · exfalso
        rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rcases hlne with ⟨w, hw⟩
          have hwR := hrr.vars_subset (hcov (by rw [hvars]; exact Finset.mem_union_left _ hw))
          exact Finset.disjoint_left.1 hval.2.2 (hl hw) hwR
        · rcases hrne with ⟨w, hw⟩
          have hwR := hrr.vars_subset (hcov (by rw [hvars]; exact Finset.mem_union_right _ hw))
          exact Finset.disjoint_left.1 hval.2.2 (hr hw) hwR
    exact ⟨vL, vR, hsub, heq, hdir⟩

/-- Vtree-complete smoothness (`[BF21-BUG-A]` repair of `Definition 6`): `G` is a structured
`d-DNNF` respecting `T`, smooth and all-reachable, with root support covering all of `T.vars` and
every vertex `i` covering the exact variable set `(dnodeOf T G i).vars`. -/
def IsVtreeCompleteSmooth {n : Nat} (T : Vtree n) (G : NNF n) : Prop :=
  IsStructDDNNF T G ∧ IsSmooth G ∧ AllReachableNNF G ∧
  varsAt G.nodes G.root = T.vars ∧
  (∀ i : Nat, i < G.nodes.length → varsAt G.nodes i = (dnodeOf T G i).vars)

/-- A structured `d-DNNF` satisfies `NoNestedOrNNF` when no disjunction has a disjunction child. -/
def NoNestedOrNNF {n : Nat} (G : NNF n) : Prop :=
  ∀ (i : Nat) (kids : List Nat), G.nodes[i]? = some (.orNode kids) →
    ∀ c ∈ kids, ¬∃ ks : List Nat, G.nodes[c]? = some (.orNode ks)

/-- Every non-constant `IsSimpleNNF G` satisfies `NoNestedOrNNF G` and nonempty vertex supports. -/
theorem isSimpleNNF_props {n : Nat} {G : NNF n} (hs : IsSimpleNNF G)
    (hnc : ¬∃ b : Bool, G = ⟨[.const b], 0⟩) :
    NoNestedOrNNF G ∧ AllReachableNNF G ∧
    (∀ i : Nat, i < G.nodes.length → (varsAt G.nodes i).Nonempty) ∧
    (∀ (i : Nat) (b : Bool), G.nodes[i]? ≠ some (NNFNode.const b)) := by
  rcases hs with hconst | ⟨_, hreach, hnd, hsat⟩
  · exact absurd hconst hnc
  · refine ⟨fun (i : Nat) (kids : List Nat) hi => (hnd i (.orNode kids) hi).2, hreach,
      fun i hi => (hsat i hi).2, fun (i : Nat) (b : Bool) hi => hnd i (NNFNode.const b) hi⟩

/-- **1-Certificate (`Bollig–Farenholtz §2.2`):** a pair `(vertexSet, rootVars)` representing a
deterministic tree-like witnessing derivation inside a `d-DNNF` DAG on assignment `x`: every
`lit` matches `x`, every `andNode [l, r]` carries both children, and every `orNode` carries
exactly one child. -/
def IsCertificate1 {n : Nat} (G : NNF n) (x : Fin n → Bool) (C : Finset Nat) : Prop :=
  G.root ∈ C ∧
  (∀ i ∈ C, i < G.nodes.length ∧
    match G.nodes[i]? with
    | some (.const true) => True
    | some (.const false) => False
    | some (.lit w pos) => x w = pos
    | some (.andNode [l, r]) => l ∈ C ∧ r ∈ C
    | some (.andNode _) => False
    | some (.orNode kids) => ∃! c, c ∈ kids ∧ c ∈ C
    | none => False)

/-- **Fact 1 (`Bollig–Farenholtz §2.2`):** every 1-certificate `C` for `(G, x)` certifies
`evalNNF G x = true`. -/
theorem bf21_fact1_certificate1_sound {n : Nat} {G : NNF n} (hwf : WellFormed G)
    {x : Fin n → Bool} {C : Finset Nat} (hC : IsCertificate1 G x C) :
    evalNNF G x = true := by
  have hsub : ∀ i : Nat, i ∈ C → evalAt G.nodes x i = true := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      obtain ⟨_, hnd⟩ := hC.2 i hi
      cases hgi : G.nodes[i]? with
      | none => simp [hgi] at hnd
      | some nd =>
        have hch := hwf.2 i nd hgi
        simp only [hgi] at hnd
        cases nd with
        | const b => cases b <;> [exact False.elim hnd; exact evalAt_const _ _ hgi]
        | lit w pos =>
          rw [evalAt_lit _ _ hgi]; cases pos <;> simp_all
        | andNode ks =>
          rcases ks with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> simp at hnd
          obtain ⟨hl, hr⟩ := hnd
          have hltL : l < i := hch l (List.mem_cons_self ..)
          have hltR : r < i := hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          rw [evalAt_andNode hgi hch]; simp [ih l hltL hl, ih r hltR hr]
        | orNode ks =>
          rcases hnd with ⟨c, ⟨hc, hcC⟩, _⟩
          have hltC := hch c hc
          rw [evalAt_orNode hgi hch]
          exact List.any_eq_true.2 ⟨c, hc, ih c hltC hcC⟩
  exact hsub G.root hC.1

/-! ## Section 4: Syntactic Shell Restrictions, `Propositions 2–3`, & Errata Witnesses -/

/-- Every vertex `i < G.nodes.length` of `G` evaluates to `true` on at least one assignment. -/
def AllSatNNF {n : Nat} (G : NNF n) : Prop :=
  ∀ i : Nat, i < G.nodes.length → ∃ x : Fin n → Bool, evalAt G.nodes x i = true

/-- Every non-constant `IsSimpleNNF G` satisfies `AllSatNNF G`. -/
theorem allSatNNF_of_isSimpleNNF {n : Nat} {G : NNF n} (hs : IsSimpleNNF G)
    (hnc : ¬∃ b : Bool, G = ⟨[.const b], 0⟩) : AllSatNNF G := by
  rcases hs with hconst | ⟨_, _, _, hsat⟩
  · exact absurd hconst hnc
  · exact fun i hi => (hsat i hi).1

/-- Splices partial assignment `p` on `S` with external assignment `q` outside `S`. -/
def spliceAssign {n : Nat} (S : Finset (Fin n)) (p q : Fin n → Bool) : Fin n → Bool :=
  fun w => if w ∈ S then p w else q w

private theorem spliceAssign_eq_left {n : Nat} {S : Finset (Fin n)} {G : NNF n}
    {i : Nat} (hsub : varsAt G.nodes i ⊆ S) (p q : Fin n → Bool) :
    evalAt G.nodes (spliceAssign S p q) i = evalAt G.nodes p i := by
  apply evalAt_eq_of_agree_on_varsAt; intro w hw; simp [spliceAssign, hsub hw]

private theorem spliceAssign_eq_right {n : Nat} {S : Finset (Fin n)} {G : NNF n}
    {i : Nat} (hdisj : Disjoint (varsAt G.nodes i) S) (p q : Fin n → Bool) :
    evalAt G.nodes (spliceAssign S p q) i = evalAt G.nodes q i := by
  apply evalAt_eq_of_agree_on_varsAt; intro w hw
  simp [spliceAssign, Finset.disjoint_left.1 hdisj hw]

/-- Structural child vtree identities for `IsVtreeCompleteSmooth T G`. -/
theorem isVtreeCompleteSmooth_props {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) :
    (∀ i : Nat, i < G.nodes.length → (dnodeOf T G i).Subtree T) ∧
    (∀ (i : Nat) (kids : List Nat), G.nodes[i]? = some (.orNode kids) → i < G.nodes.length →
      ∀ c ∈ kids, c < i ∧ dnodeOf T G c = dnodeOf T G i) ∧
    (∀ i l r : Nat, G.nodes[i]? = some (.andNode [l, r]) → i < G.nodes.length →
      l < i ∧ r < i ∧ ∃ vL vR : Vtree n, (Vtree.node vL vR).Subtree T ∧
        dnodeOf T G i = .node vL vR ∧
        ((dnodeOf T G l = vL ∧ dnodeOf T G r = vR) ∨
         (dnodeOf T G l = vR ∧ dnodeOf T G r = vL))) ∧
    (∀ (i : Nat) (w : Fin n) (pos : Bool), G.nodes[i]? = some (.lit w pos) →
      dnodeOf T G i = .leaf w) := by
  have hst := hcs.1
  have hwf := hst.1.1
  have hT := hst.2.2.1
  have hne : ∀ i, i < G.nodes.length → (varsAt G.nodes i).Nonempty := fun i hi => by
    rw [hcs.2.2.2.2 i hi]; exact Vtree.vars_nonempty _
  refine ⟨fun i hi => (dnodeOf_props hst).1 i (hne i hi) |>.1, fun i kids hgi hi c hc => ?_,
    fun i l r hgi hi => ?_, fun i w pos hgi => ?_⟩
  · have hlt := hwf.2 i (.orNode kids) hgi c hc
    refine ⟨hlt, ?_⟩
    have hsm := hcs.2.1 i kids hgi c hc
    simp only [dnodeOf, hsm]
  · have hch := hwf.2 i (.andNode [l, r]) hgi
    have hlk : l < i := hch l (List.mem_cons_self ..)
    have hrk : r < i := hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases (dnodeOf_props hst).2 i l r hgi (hne l (by omega)) (hne r (by omega)) with
      ⟨vL, vR, hsubU, hdEq, hdir⟩
    have hval := hsubU.isValid hT
    have hvU : varsAt G.nodes l ∪ varsAt G.nodes r = vL.vars ∪ vR.vars := by
      have hva := varsAt_andNode hgi hch
      simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty] at hva
      rw [← hva, hcs.2.2.2.2 i hi, hdEq, Vtree.vars]
    have hEqExact (A B X Y : Finset (Fin n)) (hD : Disjoint X Y) (hU : A ∪ B = X ∪ Y)
        (hA : A ⊆ X) (hB : B ⊆ Y) : A = X ∧ B = Y := by
      refine ⟨Finset.Subset.antisymm hA fun w hw => ?_, Finset.Subset.antisymm hB fun w hw => ?_⟩
      · rcases Finset.mem_union.1 (hU ▸ Finset.mem_union_left _ hw) with ha | hb
        · exact ha
        · exact absurd (hB hb) (Finset.disjoint_left.1 hD hw)
      · rcases Finset.mem_union.1 (hU ▸ Finset.mem_union_right _ hw) with ha | hb
        · exact absurd (hA ha) (Finset.disjoint_right.1 hD hw)
        · exact hb
    have hvLsub := vtree_subtree_left hsubU
    have hvRsub := vtree_subtree_right hsubU
    refine ⟨hlk, hrk, vL, vR, hsubU, hdEq, ?_⟩
    rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · obtain ⟨hAl, hBr⟩ := hEqExact _ _ _ _ hval.2.2 hvU hl hr
      exact Or.inl ⟨by simp [dnodeOf, hAl, lowestCover_of_subtree_vars hT hvLsub],
        by simp [dnodeOf, hBr, lowestCover_of_subtree_vars hT hvRsub]⟩
    · obtain ⟨hAl, hBr⟩ := hEqExact _ _ _ _ hval.2.2.symm
        (hvU.trans (Finset.union_comm vL.vars vR.vars)) hl hr
      exact Or.inr ⟨by simp [dnodeOf, hAl, lowestCover_of_subtree_vars hT hvRsub],
        by simp [dnodeOf, hBr, lowestCover_of_subtree_vars hT hvLsub]⟩
  · have hwT := hst.2.2.2.1 i w pos hgi
    rw [dnodeOf, varsAt_lit _ hgi]
    exact lowestCover_of_subtree_vars hT (vtree_leaf_subtree_of_mem hT hwT)

/-- Syntactic `shell(v)` restriction step with explicit `fuel` (`[BF21-E1]`): returns the list of
frontier vertices with `dnodeOf T G f = v` surviving assignment `p` on `shell(v)`, without ever
collapsing tautology children. -/
def frontierNodesAux {n : Nat} (T : Vtree n) (G : NNF n) (v : Vtree n)
    (p : Fin n → Bool) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, i =>
      if dnodeOf T G i = v then [i]
      else if v.vars ⊆ (dnodeOf T G i).vars then
        match G.nodes[i]? with
        | some (.andNode [l, r]) =>
            if v.vars ⊆ varsAt G.nodes l then
              if evalAt G.nodes p r then frontierNodesAux T G v p fuel l else []
            else if v.vars ⊆ varsAt G.nodes r then
              if evalAt G.nodes p l then frontierNodesAux T G v p fuel r else []
            else []
        | some (.orNode kids) => kids.flatMap (frontierNodesAux T G v p fuel)
        | _ => []
      else []

/-- Deduplicated syntactic `shell(v)` frontier nodes `F_v(p)` for `(T, G, v, p)` from `G.root`. -/
def frontierNodes {n : Nat} (T : Vtree n) (G : NNF n) (v : Vtree n)
    (p : Fin n → Bool) : List Nat :=
  (frontierNodesAux T G v p (G.nodes.length + 1) G.root).dedup

private theorem list_flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), list_flatMap_congr t fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- `frontierNodesAux` is independent of `fuel` once `i < fuel`. -/
theorem frontierNodesAux_eq_of_le {n : Nat} {T : Vtree n} {G : NNF n} (hwf : WellFormed G)
    (v : Vtree n) (p : Fin n → Bool) :
    ∀ (i fuel₁ fuel₂ : Nat), i < fuel₁ → i < fuel₂ →
      frontierNodesAux T G v p fuel₁ i = frontierNodesAux T G v p fuel₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro fuel₁ fuel₂ hf₁ hf₂
    rcases fuel₁ with _ | f₁; · omega
    rcases fuel₂ with _ | f₂; · omega
    dsimp only [frontierNodesAux]
    split_ifs
    · rfl
    · cases hgi : G.nodes[i]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode ks =>
          rcases ks with _ | ⟨l, _ | ⟨r, _ | _⟩⟩ <;> try rfl
          dsimp only
          have hch := hwf.2 i (.andNode [l, r]) hgi
          have hl : l < i := hch l (List.mem_cons_self ..)
          have hr : r < i := hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          split_ifs <;> [exact ih l hl f₁ f₂ (by omega) (by omega); rfl;
            exact ih r hr f₁ f₂ (by omega) (by omega); rfl; rfl]
        | orNode kids =>
          have hch := hwf.2 i (.orNode kids) hgi
          dsimp only; exact list_flatMap_congr kids fun c hc => by
            have hci : c < i := hch c hc
            exact ih c hci f₁ f₂ (by omega) (by omega)
    · rfl

private theorem frontierNodesAux_agree_vars {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) (v : Vtree n)
    (p₁ p₂ : Fin n → Bool) :
    ∀ (fuel i : Nat) (u : Vtree n), i < G.nodes.length → (dnodeOf T G i).Subtree u →
      (∀ w ∈ u.vars, p₁ w = p₂ w) →
      frontierNodesAux T G v p₁ fuel i = frontierNodesAux T G v p₂ fuel i := by
  have props := isVtreeCompleteSmooth_props hcs
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ fuel ih =>
    intro i u hi hiu hag
    dsimp only [frontierNodesAux]
    split_ifs
    · rfl
    · cases hgi : G.nodes[i]? with
      | none => rfl
      | some nd =>
        cases nd with
        | const _ | lit _ _ => rfl
        | andNode ks =>
          rcases hcs.1.2.1 i ks hgi with ⟨l, r, rfl⟩
          rcases props.2.2.1 i l r hgi hi with ⟨hlk, hrk, vL, vR, _, hdEq, hdir⟩
          have hvLsub : (dnodeOf T G l).Subtree u := by
            rcases hdir with ⟨hl, _⟩ | ⟨hl, _⟩ <;> rw [hl] <;>
              [exact vtree_subtree_left (hdEq ▸ hiu); exact vtree_subtree_right (hdEq ▸ hiu)]
          have hvRsub : (dnodeOf T G r).Subtree u := by
            rcases hdir with ⟨_, hr⟩ | ⟨_, hr⟩ <;> rw [hr] <;>
              [exact vtree_subtree_right (hdEq ▸ hiu); exact vtree_subtree_left (hdEq ▸ hiu)]
          have hlAg : evalAt G.nodes p₁ l = evalAt G.nodes p₂ l :=
            evalAt_eq_of_agree_on_varsAt G.nodes l p₁ p₂ fun w hw => by
              apply hag; rw [hcs.2.2.2.2 l (by omega)] at hw; exact hvLsub.vars_subset hw
          have hrAg : evalAt G.nodes p₁ r = evalAt G.nodes p₂ r :=
            evalAt_eq_of_agree_on_varsAt G.nodes r p₁ p₂ fun w hw => by
              apply hag; rw [hcs.2.2.2.2 r (by omega)] at hw; exact hvRsub.vars_subset hw
          dsimp only; rw [hlAg, hrAg]
          split_ifs
          · exact ih l u (by omega) hvLsub hag
          · rfl
          · exact ih r u (by omega) hvRsub hag
          · rfl
          · rfl
        | orNode kids =>
          dsimp only
          exact list_flatMap_congr kids fun c hc => by
            rcases props.2.1 i kids hgi hi c hc with ⟨hci, hcd⟩
            exact ih c u (by omega) (hcd ▸ hiu) hag
    · rfl

private theorem frontierNodesAux_spec {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) {v : Vtree n} (hv : v.Subtree T)
    (p y : Fin n → Bool) :
    ∀ (i fuel : Nat), i < G.nodes.length → i < fuel → v.vars ⊆ (dnodeOf T G i).vars →
      (∀ f ∈ frontierNodesAux T G v p fuel i, f < G.nodes.length ∧ dnodeOf T G f = v) ∧
      (∀ f₁ ∈ frontierNodesAux T G v p fuel i, ∀ f₂ ∈ frontierNodesAux T G v p fuel i,
        f₁ ≠ f₂ → ¬(evalAt G.nodes y f₁ = true ∧ evalAt G.nodes y f₂ = true)) ∧
      (evalAt G.nodes (spliceAssign v.vars y p) i = true ↔
        ∃ f ∈ frontierNodesAux T G v p fuel i, evalAt G.nodes y f = true) := by
  have props := isVtreeCompleteSmooth_props hcs
  have hwf := hcs.1.1.1
  have hT := hcs.1.2.2.1
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro fuel hi hfl hsubV
    rcases fuel with _ | fuel; · omega
    dsimp only [frontierNodesAux]
    by_cases heq : dnodeOf T G i = v
    · simp only [heq, ↓reduceIte]
      have hlft : varsAt G.nodes i ⊆ v.vars := by rw [hcs.2.2.2.2 i hi, heq]
      refine ⟨fun f hf => by simp at hf; subst hf; exact ⟨hi, heq⟩,
        fun f₁ hf₁ f₂ hf₂ hne => by simp at hf₁ hf₂; subst hf₁ hf₂; exact absurd rfl hne, ?_⟩
      rw [spliceAssign_eq_left hlft]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
    · simp only [heq, ↓reduceIte, hsubV]
      cases hgi : G.nodes[i]? with
      | none =>
        exfalso; have := List.getElem?_eq_getElem hi; rw [this] at hgi; cases hgi
      | some nd =>
        cases nd with
        | const b =>
          exfalso; have hve := hcs.2.2.2.2 i hi; rw [varsAt_const _ hgi] at hve
          exact absurd hve.symm (Vtree.vars_nonempty _).ne_empty
        | lit w pos =>
          exfalso
          have hdw := props.2.2.2 i w pos hgi
          have hvt : v.Subtree (.leaf w) := hdw ▸ vtree_subtree_of_vars_subset hT hv (props.1 i hi) hsubV
          simp only [Vtree.Subtree] at hvt
          exact heq (hdw.trans hvt.symm)
        | andNode ks =>
          rcases hcs.1.2.1 i ks hgi with ⟨l, r, rfl⟩
          rcases props.2.2.1 i l r hgi hi with ⟨hlk, hrk, vL, vR, hsubU, hdEq, hdir⟩
          have huVal := hsubU.isValid hT
          have hvt : v.Subtree (.node vL vR) :=
            hdEq ▸ vtree_subtree_of_vars_subset hT hv (props.1 i hi) hsubV
          have hvLR : v.Subtree vL ∨ v.Subtree vR := by
            rcases hvt with rfl | h1 | h2
            · exact absurd hdEq heq
            · exact Or.inl h1
            · exact Or.inr h2
          have hAndSide : ∀ (s o : Nat) (hsLt : s < i) (hoLt : o < i)
              (hvs : v.vars ⊆ (dnodeOf T G s).vars) (hDisjO : Disjoint (varsAt G.nodes o) v.vars)
              (hEvI : evalAt G.nodes (spliceAssign v.vars y p) i =
                (evalAt G.nodes (spliceAssign v.vars y p) s &&
                 evalAt G.nodes (spliceAssign v.vars y p) o)),
              (∀ f ∈ (if evalAt G.nodes p o then frontierNodesAux T G v p fuel s else []),
                f < G.nodes.length ∧ dnodeOf T G f = v) ∧
              (∀ f₁ ∈ (if evalAt G.nodes p o then frontierNodesAux T G v p fuel s else []),
                ∀ f₂ ∈ (if evalAt G.nodes p o then frontierNodesAux T G v p fuel s else []),
                f₁ ≠ f₂ → ¬(evalAt G.nodes y f₁ = true ∧ evalAt G.nodes y f₂ = true)) ∧
              (evalAt G.nodes (spliceAssign v.vars y p) i = true ↔
                ∃ f ∈ (if evalAt G.nodes p o then frontierNodesAux T G v p fuel s else []),
                  evalAt G.nodes y f = true) := by
            intro s o hsLt hoLt hvs hDisjO hEvI
            rcases ih s hsLt fuel (by omega) (by omega) hvs with ⟨h1, h2, h3⟩
            have hoEv : evalAt G.nodes (spliceAssign v.vars y p) o = evalAt G.nodes p o :=
              spliceAssign_eq_right hDisjO _ _
            cases hp : evalAt G.nodes p o
            · simp [hp, hEvI, hoEv]
            · simp only [hp, ↓reduceIte, hEvI, hoEv, Bool.and_true]; exact ⟨h1, h2, h3⟩
          have hch := hwf.2 i (.andNode [l, r]) hgi
          have hEvLR : evalAt G.nodes (spliceAssign v.vars y p) i =
              (evalAt G.nodes (spliceAssign v.vars y p) l &&
               evalAt G.nodes (spliceAssign v.vars y p) r) := by
            rw [evalAt_andNode hgi hch]; simp
          have hEvRL : evalAt G.nodes (spliceAssign v.vars y p) i =
              (evalAt G.nodes (spliceAssign v.vars y p) r &&
               evalAt G.nodes (spliceAssign v.vars y p) l) := by
            rw [hEvLR, Bool.and_comm]
          have hvl := hcs.2.2.2.2 l (by omega)
          have hvr := hcs.2.2.2.2 r (by omega)
          dsimp only
          rcases hvLR with hL | hR <;> rcases hdir with ⟨hdl, hdr⟩ | ⟨hdl, hdr⟩
          · have hsubL : v.vars ⊆ varsAt G.nodes l := by rw [hvl, hdl]; exact hL.vars_subset
            have hDisjR : Disjoint (varsAt G.nodes r) v.vars := by
              rw [hvr, hdr]; exact Finset.disjoint_of_subset_right hL.vars_subset huVal.2.2.symm
            simpa [hsubL] using hAndSide l r hlk hrk (by rw [hdl]; exact hL.vars_subset) hDisjR hEvLR
          · have hnotL : ¬(v.vars ⊆ varsAt G.nodes l) := fun hc => by
              rcases v.vars_nonempty with ⟨w, hw⟩
              exact Finset.disjoint_left.1 huVal.2.2 (hL.vars_subset hw) (by rw [hvl, hdl] at hc; exact hc hw)
            have hsubR : v.vars ⊆ varsAt G.nodes r := by rw [hvr, hdr]; exact hL.vars_subset
            have hDisjL : Disjoint (varsAt G.nodes l) v.vars := by
              rw [hvl, hdl]; exact Finset.disjoint_of_subset_right hL.vars_subset huVal.2.2.symm
            simpa [hnotL, hsubR] using
              hAndSide r l hrk hlk (by rw [hdr]; exact hL.vars_subset) hDisjL hEvRL
          · have hnotL : ¬(v.vars ⊆ varsAt G.nodes l) := fun hc => by
              rcases v.vars_nonempty with ⟨w, hw⟩
              exact Finset.disjoint_left.1 huVal.2.2 (by rw [hvl, hdl] at hc; exact hc hw) (hR.vars_subset hw)
            have hsubR : v.vars ⊆ varsAt G.nodes r := by rw [hvr, hdr]; exact hR.vars_subset
            have hDisjL : Disjoint (varsAt G.nodes l) v.vars := by
              rw [hvl, hdl]; exact Finset.disjoint_of_subset_right hR.vars_subset huVal.2.2
            simpa [hnotL, hsubR] using
              hAndSide r l hrk hlk (by rw [hdr]; exact hR.vars_subset) hDisjL hEvRL
          · have hsubL : v.vars ⊆ varsAt G.nodes l := by rw [hvl, hdl]; exact hR.vars_subset
            have hDisjR : Disjoint (varsAt G.nodes r) v.vars := by
              rw [hvr, hdr]; exact Finset.disjoint_of_subset_right hR.vars_subset huVal.2.2
            simpa [hsubL] using hAndSide l r hlk hrk (by rw [hdl]; exact hR.vars_subset) hDisjR hEvLR
        | orNode kids =>
          have hch := hwf.2 i (.orNode kids) hgi
          have hcSpec : ∀ c ∈ kids,
              (∀ f ∈ frontierNodesAux T G v p fuel c, f < G.nodes.length ∧ dnodeOf T G f = v) ∧
              (∀ f₁ ∈ frontierNodesAux T G v p fuel c, ∀ f₂ ∈ frontierNodesAux T G v p fuel c,
                f₁ ≠ f₂ → ¬(evalAt G.nodes y f₁ = true ∧ evalAt G.nodes y f₂ = true)) ∧
              (evalAt G.nodes (spliceAssign v.vars y p) c = true ↔
                ∃ f ∈ frontierNodesAux T G v p fuel c, evalAt G.nodes y f = true) := fun c hc => by
            rcases props.2.1 i kids hgi hi c hc with ⟨hci, hcd⟩
            exact ih c hci fuel (by omega) (by omega) (hcd ▸ hsubV)
          refine ⟨fun f hf => ?_, fun f₁ hf₁ f₂ hf₂ hne => ?_, ?_⟩
          · rcases List.mem_flatMap.1 hf with ⟨c, hc, hfc⟩
            exact (hcSpec c hc).1 f hfc
          · rcases List.mem_flatMap.1 hf₁ with ⟨c₁, hc₁, hfc₁⟩
            rcases List.mem_flatMap.1 hf₂ with ⟨c₂, hc₂, hfc₂⟩
            by_cases hceq : c₁ = c₂
            · subst hceq; exact (hcSpec c₁ hc₁).2.1 f₁ hfc₁ f₂ hfc₂ hne
            · intro ⟨hy₁, hy₂⟩
              have hx₁ := (hcSpec c₁ hc₁).2.2.2 ⟨f₁, hfc₁, hy₁⟩
              have hx₂ := (hcSpec c₂ hc₂).2.2.2 ⟨f₂, hfc₂, hy₂⟩
              rcases List.mem_iff_getElem.1 hc₁ with ⟨i₁, hi₁, rfl⟩
              rcases List.mem_iff_getElem.1 hc₂ with ⟨i₂, hi₂, rfl⟩
              have hine : i₁ ≠ i₂ := fun hieq => by subst hieq; exact hceq rfl
              rcases Nat.lt_or_gt_of_ne hine with hlt | hlt
              · exact hcs.1.1.2.2 i kids hgi ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hlt _ ⟨hx₁, hx₂⟩
              · exact hcs.1.1.2.2 i kids hgi ⟨i₂, hi₂⟩ ⟨i₁, hi₁⟩ hlt _ ⟨hx₂, hx₁⟩
          · rw [evalAt_orNode hgi hch, List.any_eq_true]
            constructor
            · rintro ⟨c, hc, hcx⟩
              rcases (hcSpec c hc).2.2.1 hcx with ⟨f, hfc, hfy⟩
              exact ⟨f, List.mem_flatMap.2 ⟨c, hc, hfc⟩, hfy⟩
            · rintro ⟨f, hf, hfy⟩
              rcases List.mem_flatMap.1 hf with ⟨c, hc, hfc⟩
              exact ⟨c, hc, (hcSpec c hc).2.2.2 ⟨f, hfc, hfy⟩⟩

/-- **Proposition 2 (`Bollig–Farenholtz §4.1`):** for any `IsVtreeCompleteSmooth T G`, subtree
`v.Subtree T`, and shell assignment `p`, `frontierNodes T G v p` is duplicate-free, every node
`f ∈ frontierNodes T G v p` satisfies `dnodeOf T G f = v` (`varsAt G.nodes f = v.vars`), and
distinct frontier nodes accept disjoint assignments on `v.vars`. -/
theorem bf21_prop2_frontier_disjoint {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) {v : Vtree n} (hv : v.Subtree T) (p : Fin n → Bool) :
    (frontierNodes T G v p).Nodup ∧
    (∀ f ∈ frontierNodes T G v p,
      f < G.nodes.length ∧ dnodeOf T G f = v ∧ varsAt G.nodes f = v.vars) ∧
    (∀ f₁ ∈ frontierNodes T G v p, ∀ f₂ ∈ frontierNodes T G v p,
      f₁ ≠ f₂ → ∀ y : Fin n → Bool, ¬(evalAt G.nodes y f₁ = true ∧ evalAt G.nodes y f₂ = true)) := by
  have hrootLt : G.root < G.nodes.length := hcs.1.1.1.1
  have hrootV : v.vars ⊆ (dnodeOf T G G.root).vars := by
    rw [← hcs.2.2.2.2 G.root hrootLt, hcs.2.2.2.1]; exact hv.vars_subset
  refine ⟨List.nodup_dedup _, fun f hf => ?_, fun f₁ hf₁ f₂ hf₂ hne y => ?_⟩
  · have hsp := (frontierNodesAux_spec hcs hv p (fun _ => false) G.root (G.nodes.length + 1)
      hrootLt (by omega) hrootV).1 f (List.mem_dedup.1 hf)
    exact ⟨hsp.1, hsp.2, by rw [hcs.2.2.2.2 f hsp.1, hsp.2]⟩
  · exact (frontierNodesAux_spec hcs hv p y G.root (G.nodes.length + 1)
      hrootLt (by omega) hrootV).2.1 f₁ (List.mem_dedup.1 hf₁) f₂ (List.mem_dedup.1 hf₂) hne

/-- **Proposition 3 (`Bollig–Farenholtz §4.1`):** under any shell assignment `p`, evaluating `G`
on `spliceAssign v.vars y p` equals `true` iff there is a unique surviving node
`f ∈ frontierNodes T G v p` evaluating to `true` on `y`. -/
theorem bf21_prop3_frontier_partition {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) {v : Vtree n} (hv : v.Subtree T) (p y : Fin n → Bool) :
    evalNNF G (spliceAssign v.vars y p) = true ↔
      ∃! f : Nat, f ∈ frontierNodes T G v p ∧ evalAt G.nodes y f = true := by
  have hrootLt : G.root < G.nodes.length := hcs.1.1.1.1
  have hrootV : v.vars ⊆ (dnodeOf T G G.root).vars := by
    rw [← hcs.2.2.2.2 G.root hrootLt, hcs.2.2.2.1]; exact hv.vars_subset
  have hsp := frontierNodesAux_spec hcs hv p y G.root (G.nodes.length + 1)
    hrootLt (by omega) hrootV
  change evalAt G.nodes (spliceAssign v.vars y p) G.root = true ↔ _
  rw [hsp.2.2]
  constructor
  · rintro ⟨f, hf, hyf⟩
    refine ⟨f, ⟨List.mem_dedup.2 hf, hyf⟩, fun f' ⟨hf', hyf'⟩ => ?_⟩
    by_contra hne
    exact hsp.2.1 f' (List.mem_dedup.1 hf') f hf hne ⟨hyf', hyf⟩
  · rintro ⟨f, ⟨hf, hyf⟩, _⟩
    exact ⟨f, List.mem_dedup.1 hf, hyf⟩

private theorem mem_nnfReachableFrom_vars_subset {n : Nat} {G : NNF n} (hwf : WellFormed G) :
    ∀ (s j : Nat), s < G.nodes.length → j ∈ nnfReachableFrom G.nodes s →
      varsAt G.nodes j ⊆ varsAt G.nodes s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro j hs hj
    rw [nnfReachableFrom] at hj
    cases hgs : G.nodes[s]? with
    | none => rw [hgs] at hj; simp only [List.mem_singleton] at hj; subst hj; exact Finset.Subset.rfl
    | some nd =>
      rw [hgs] at hj; cases nd with
      | const _ | lit _ _ => simp only [List.mem_singleton] at hj; subst hj; exact Finset.Subset.rfl
      | andNode kids =>
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj'; · exact Finset.Subset.rfl
        · rcases List.mem_flatMap.1 hj' with ⟨c, hc, hjc⟩
          have hcs := hwf.2 s (.andNode kids) hgs c hc
          simp only [hcs, ↓reduceDIte] at hjc
          exact (ih c hcs j (by omega) hjc).trans (varsAt_child_subset hwf hgs hc)
      | orNode kids =>
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj'; · exact Finset.Subset.rfl
        · rcases List.mem_flatMap.1 hj' with ⟨c, hc, hjc⟩
          have hcs := hwf.2 s (.orNode kids) hgs c hc
          simp only [hcs, ↓reduceDIte] at hjc
          exact (ih c hcs j (by omega) hjc).trans (varsAt_child_subset hwf hgs hc)

private theorem exists_shell_witness_aux {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) (hnn : NoNestedOrNNF G) (hsat : AllSatNNF G)
    {v : Vtree n} (hv : v.Subtree T) :
    ∀ (s j : Nat), s < G.nodes.length → j < G.nodes.length →
      j ∈ nnfReachableFrom G.nodes s → v.vars ⊆ (dnodeOf T G s).vars → dnodeOf T G j = v →
      (∃ p : Fin n → Bool, j ∈ frontierNodesAux T G v p (s + 1) s) ∨
      (∃ u : Nat, ∃ kids : List Nat, u < G.nodes.length ∧
        u ∈ nnfReachableFrom G.nodes s ∧ G.nodes[u]? = some (.orNode kids) ∧ j ∈ kids ∧
        dnodeOf T G u = v ∧ ∃ p : Fin n → Bool, u ∈ frontierNodesAux T G v p (s + 1) s) := by
  have props := isVtreeCompleteSmooth_props hcs
  have hwf := hcs.1.1.1
  have hT := hcs.1.2.2.1
  have andDisjChild : ∀ {a l r j : Nat} {vL vR : Vtree n},
      G.nodes[a]? = some (.andNode [l, r]) → a < G.nodes.length → j < G.nodes.length →
      dnodeOf T G j = v → (Vtree.node vL vR).Subtree T → dnodeOf T G a = .node vL vR →
      ((dnodeOf T G l = vL ∧ dnodeOf T G r = vR) ∨
       (dnodeOf T G l = vR ∧ dnodeOf T G r = vL)) →
      ∀ c ∈ ([l, r] : List Nat), j ∈ nnfReachableFrom G.nodes c →
      dnodeOf T G a ≠ v := by
    intro a l r j' _ _ hga ha hj' hdj' hsubU hdEq hdir c hc hjc heq
    have hch := hwf.2 a (.andNode [l, r]) hga
    have hltC := hch c hc
    have hvarJ : v.vars ⊆ varsAt G.nodes c := by
      rw [← hdj', ← hcs.2.2.2.2 j' hj']
      exact mem_nnfReachableFrom_vars_subset hwf c j' (by omega) hjc
    have hlk := hch l (List.mem_cons_self ..); have hrk := hch r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have huVal := hsubU.isValid hT
    have hAbs : ∀ {u1 u2 : Vtree n} {c1 : Nat}, Disjoint u1.vars u2.vars →
        u1.vars ∪ u2.vars ⊆ v.vars → v.vars ⊆ (dnodeOf T G c1).vars → dnodeOf T G c1 = u1 → False := by
      intro u1 u2 c1 hD hU hsub hEq1
      rcases u2.vars_nonempty with ⟨w', hw'⟩
      have hw1 : w' ∈ (dnodeOf T G c1).vars := hsub (hU (Finset.mem_union_right _ hw'))
      rw [hEq1] at hw1; exact Finset.disjoint_left.1 hD hw1 hw'
    have hvSub : (dnodeOf T G a).vars ⊆ v.vars := by rw [heq]
    rw [hdEq] at hvSub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hce | hce <;> rcases hdir with ⟨hdl, hdr⟩ | ⟨hdl, hdr⟩
    · exact hAbs huVal.2.2 (by simpa [Vtree.vars] using hvSub)
        (by rw [← hcs.2.2.2.2 l (by omega), ← hce]; exact hvarJ) hdl
    · exact hAbs huVal.2.2.symm (by simpa [Vtree.vars, Finset.union_comm] using hvSub)
        (by rw [← hcs.2.2.2.2 l (by omega), ← hce]; exact hvarJ) hdl
    · exact hAbs huVal.2.2.symm (by simpa [Vtree.vars, Finset.union_comm] using hvSub)
        (by rw [← hcs.2.2.2.2 r (by omega), ← hce]; exact hvarJ) hdr
    · exact hAbs huVal.2.2 (by simpa [Vtree.vars] using hvSub)
        (by rw [← hcs.2.2.2.2 r (by omega), ← hce]; exact hvarJ) hdr
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro j hs hj hjR hsubS hdj
    by_cases heq : dnodeOf T G s = v
    · by_cases hjs : j = s
      · subst hjs; exact Or.inl ⟨fun _ => false, by simp [frontierNodesAux, heq]⟩
      · rw [nnfReachableFrom] at hjR
        cases hgs : G.nodes[s]? with
        | none => rw [hgs] at hjR; simp only [List.mem_singleton] at hjR; exact absurd hjR hjs
        | some nd =>
          rw [hgs] at hjR; cases nd with
          | const _ | lit _ _ =>
            simp only [List.mem_singleton] at hjR; exact absurd hjR hjs
          | andNode ks =>
            exfalso
            rcases hcs.1.2.1 s ks hgs with ⟨l, r, rfl⟩
            simp only [List.mem_cons] at hjR
            rcases hjR with rfl | hjR'; · exact absurd rfl hjs
            rcases List.mem_flatMap.1 hjR' with ⟨c, hc, hjc⟩
            have hcsLt := hwf.2 s (.andNode [l, r]) hgs c hc
            simp only [hcsLt, ↓reduceDIte] at hjc
            rcases props.2.2.1 s l r hgs hs with ⟨_, _, vL, vR, hsubU, hdEq, hdir⟩
            exact andDisjChild hgs hs hj hdj hsubU hdEq hdir c hc hjc heq
          | orNode kids =>
            simp only [List.mem_cons] at hjR
            rcases hjR with rfl | hjR'; · exact absurd rfl hjs
            rcases List.mem_flatMap.1 hjR' with ⟨c, hc, hjc⟩
            have hsc : c < s := hwf.2 s (.orNode kids) hgs c hc
            simp only [hsc, ↓reduceDIte] at hjc
            have hcd : dnodeOf T G c = v := (props.2.1 s kids hgs hs c hc).2.trans heq
            have hjcEq : j = c := by
              cases hgc : G.nodes[c]? with
              | none => rw [List.getElem?_eq_getElem (by omega : c < G.nodes.length)] at hgc; cases hgc
              | some ndC =>
                rw [nnfReachableFrom, hgc] at hjc; cases ndC with
                | const _ =>
                  have := hcs.2.2.2.2 c (by omega); rw [varsAt_const _ hgc] at this
                  exact absurd this.symm (Vtree.vars_nonempty _).ne_empty
                | lit _ _ => simp only [List.mem_singleton] at hjc; exact hjc
                | orNode _ => exact absurd ⟨_, hgc⟩ (hnn s kids hgs c hc)
                | andNode ksC =>
                  simp only [List.mem_cons] at hjc
                  rcases hjc with rfl | hjc'; · rfl
                  · exfalso; rcases List.mem_flatMap.1 hjc' with ⟨d, hd', hjd⟩
                    rcases hcs.1.2.1 c ksC hgc with ⟨lC, rC, rfl⟩
                    have hdcLt := hwf.2 c (.andNode [lC, rC]) hgc d hd'
                    simp only [hdcLt, ↓reduceDIte] at hjd
                    rcases props.2.2.1 c lC rC hgc (by omega) with
                      ⟨_, _, vLC, vRC, hsubUC, hdEqC, hdirC⟩
                    exact andDisjChild hgc (by omega) hj hdj hsubUC hdEqC hdirC d hd' hjd hcd
            subst hjcEq
            exact Or.inr ⟨s, kids, hs, mem_nnfReachableFrom_self _ _, hgs, hc, heq, fun _ => false,
              by simp [frontierNodesAux, heq]⟩
    · have hneqJS : j ≠ s := fun h => by subst h; exact heq hdj
      rw [nnfReachableFrom] at hjR
      cases hgs : G.nodes[s]? with
      | none => rw [hgs] at hjR; simp only [List.mem_singleton] at hjR; exact absurd hjR hneqJS
      | some nd =>
        rw [hgs] at hjR; cases nd with
        | const _ | lit _ _ =>
          simp only [List.mem_singleton] at hjR; exact absurd hjR hneqJS
        | orNode kids =>
          simp only [List.mem_cons] at hjR
          rcases hjR with rfl | hjR'; · exact absurd rfl hneqJS
          rcases List.mem_flatMap.1 hjR' with ⟨c, hc, hjc⟩
          have hcsLt := hwf.2 s (.orNode kids) hgs c hc
          simp only [hcsLt, ↓reduceDIte] at hjc
          have hcd : dnodeOf T G c = dnodeOf T G s := (props.2.1 s kids hgs hs c hc).2
          have liftOr : ∀ p, ∀ w ∈ frontierNodesAux T G v p (c + 1) c,
              w ∈ frontierNodesAux T G v p (s + 1) s := fun p w hw => by
            dsimp only [frontierNodesAux]
            simp only [heq, ↓reduceIte, hsubS, hgs]
            exact List.mem_flatMap.2 ⟨c, hc,
              (frontierNodesAux_eq_of_le hwf v p c s (c + 1) (by omega) (by omega)).symm ▸ hw⟩
          rcases ih c hcsLt j (by omega) hj hjc (hcd ▸ hsubS) hdj with
            ⟨p, hp⟩ | ⟨u, ks', huLt, huR, hgu, hju, hdu, p, hp⟩
          · exact Or.inl ⟨p, liftOr p j hp⟩
          · exact Or.inr ⟨u, ks', huLt, by
              rw [nnfReachableFrom, hgs]; simp only [List.mem_cons]; right
              exact List.mem_flatMap.2 ⟨c, hc, by simp only [hcsLt, ↓reduceDIte]; exact huR⟩,
              hgu, hju, hdu, p, liftOr p u hp⟩
        | andNode ks =>
          rcases hcs.1.2.1 s ks hgs with ⟨l, r, rfl⟩
          simp only [List.mem_cons] at hjR
          rcases hjR with rfl | hjR'; · exact absurd rfl hneqJS
          rcases List.mem_flatMap.1 hjR' with ⟨c, hc, hjc⟩
          have hcLt := hwf.2 s (.andNode [l, r]) hgs c hc
          simp only [hcLt, ↓reduceDIte] at hjc
          rcases props.2.2.1 s l r hgs hs with ⟨hlk, hrk, vL, vR, hsubU, hdEq, hdir⟩
          have huVal := hsubU.isValid hT
          have hvt : v.Subtree (.node vL vR) :=
            hdEq ▸ vtree_subtree_of_vars_subset hT hv (props.1 s hs) hsubS
          have hvLR : v.Subtree vL ∨ v.Subtree vR := by
            rcases hvt with rfl | h1 | h2
            · exact absurd hdEq heq
            · exact Or.inl h1
            · exact Or.inr h2
          have hvarJ : v.vars ⊆ varsAt G.nodes c := by
            rw [← hdj, ← hcs.2.2.2.2 j hj]
            exact mem_nnfReachableFrom_vars_subset hwf c j (by omega) hjc
          have hvl := hcs.2.2.2.2 l (by omega)
          have hvr := hcs.2.2.2.2 r (by omega)
          have doSide : ∀ (s1 o1 : Nat), c = s1 → s1 < s → o1 < s →
              v.vars ⊆ varsAt G.nodes s1 → Disjoint (varsAt G.nodes o1) (dnodeOf T G s1).vars →
              (∀ p' : Fin n → Bool, evalAt G.nodes p' o1 = true →
                frontierNodesAux T G v p' (s + 1) s = frontierNodesAux T G v p' s s1) →
              (∃ p, j ∈ frontierNodesAux T G v p (s + 1) s) ∨
              (∃ u ks', u < G.nodes.length ∧ u ∈ nnfReachableFrom G.nodes s ∧
                G.nodes[u]? = some (.orNode ks') ∧ j ∈ ks' ∧ dnodeOf T G u = v ∧
                ∃ p, u ∈ frontierNodesAux T G v p (s + 1) s) := by
            intro s1 o1 hcs1 hs1 ho1 hvs1 hdisjO hStep
            subst c
            have hvs1' : v.vars ⊆ (dnodeOf T G s1).vars := by
              rw [← hcs.2.2.2.2 s1 (by omega)]; exact hvs1
            rcases hsat o1 (by omega) with ⟨q, hqo⟩
            have mkP : ∀ p0 : Fin n → Bool,
                ∃ p, evalAt G.nodes p o1 = true ∧
                  frontierNodesAux T G v p s s1 = frontierNodesAux T G v p0 (s1 + 1) s1 := fun p0 => by
              refine ⟨spliceAssign (dnodeOf T G s1).vars p0 q, ?_, ?_⟩
              · rw [spliceAssign_eq_right hdisjO]; exact hqo
              · rw [frontierNodesAux_agree_vars hcs v _ p0 s s1 (dnodeOf T G s1) (by omega)
                    (Vtree.Subtree.refl _) (fun w hw => by simp [spliceAssign, hw])]
                exact frontierNodesAux_eq_of_le hwf v p0 s1 s (s1 + 1) (by omega) (by omega)
            rcases ih s1 hs1 j (by omega) hj hjc hvs1' hdj with
              ⟨p0, hp0⟩ | ⟨u, ks', huLt, huR, hgu, hju, hdu, p0, hp0⟩
            · rcases mkP p0 with ⟨p, hpo, hag⟩
              exact Or.inl ⟨p, by rw [hStep p hpo, hag]; exact hp0⟩
            · rcases mkP p0 with ⟨p, hpo, hag⟩
              exact Or.inr ⟨u, ks', huLt, by
                rw [nnfReachableFrom, hgs]; simp only [List.mem_cons]; right
                exact List.mem_flatMap.2 ⟨s1, hc, by simp only [hs1, ↓reduceDIte]; exact huR⟩,
                hgu, hju, hdu, p, by rw [hStep p hpo, hag]; exact hp0⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases v.vars_nonempty with ⟨w0, hw0⟩
          have runBranch : ∀ {u1 u2 : Vtree n}, v.Subtree u1 → Disjoint u1.vars u2.vars →
              ((dnodeOf T G l = u1 ∧ dnodeOf T G r = u2) ∨
               (dnodeOf T G l = u2 ∧ dnodeOf T G r = u1)) →
              (∃ p, j ∈ frontierNodesAux T G v p (s + 1) s) ∨
              (∃ u ks', u < G.nodes.length ∧ u ∈ nnfReachableFrom G.nodes s ∧
                G.nodes[u]? = some (.orNode ks') ∧ j ∈ ks' ∧ dnodeOf T G u = v ∧
                ∃ p, u ∈ frontierNodesAux T G v p (s + 1) s) := by
            intro u1 u2 hvu1 hDisj hdir'
            rcases hdir' with ⟨hdl, hdr⟩ | ⟨hdl, hdr⟩
            · have hsubL : v.vars ⊆ varsAt G.nodes l := by rw [hvl, hdl]; exact hvu1.vars_subset
              rcases hc with hcl | hcr
              · exact doSide l r hcl hlk hrk hsubL (by rw [hvr, hdl, hdr]; exact hDisj.symm)
                  (fun p' hp' => by
                    dsimp only [frontierNodesAux]
                    simp only [heq, ↓reduceIte, hsubS, hgs, hsubL, hp'])
              · exfalso; have h1 := hvarJ hw0; rw [hcr, hvr, hdr] at h1
                exact Finset.disjoint_left.1 hDisj (hvu1.vars_subset hw0) h1
            · have hsubR : v.vars ⊆ varsAt G.nodes r := by rw [hvr, hdr]; exact hvu1.vars_subset
              have hnotL : ¬(v.vars ⊆ varsAt G.nodes l) := fun hc' => by
                have := hc' hw0; rw [hvl, hdl] at this
                exact Finset.disjoint_left.1 hDisj (hvu1.vars_subset hw0) this
              rcases hc with hcl | hcr
              · exfalso; have h1 := hvarJ hw0; rw [hcl, hvl, hdl] at h1
                exact Finset.disjoint_left.1 hDisj (hvu1.vars_subset hw0) h1
              · exact doSide r l hcr hrk hlk hsubR (by rw [hvl, hdl, hdr]; exact hDisj.symm)
                  (fun p' hp' => by
                    dsimp only [frontierNodesAux]
                    simp only [heq, ↓reduceIte, hsubS, hgs, hnotL, hsubR, hp'])
          rcases hvLR with hL | hR
          · exact runBranch hL huVal.2.2 hdir
          · exact runBranch hR huVal.2.2.symm hdir.symm

/-- **Shell Realizability (`exists_shell_witness_for_node`):** for any `IsVtreeCompleteSmooth T G`,
`NoNestedOrNNF G`, `AllSatNNF G`, subtree `v.Subtree T`, and reachable vertex `f` with
`dnodeOf T G f = v`, either `f` appears directly in `frontierNodes T G v p` for some shell
assignment `p`, or `f` is a child of a disjunction `u` at `v` appearing in `frontierNodes T G v p`. -/
theorem exists_shell_witness_for_node {n : Nat} {T : Vtree n} {G : NNF n}
    (hcs : IsVtreeCompleteSmooth T G) (hnn : NoNestedOrNNF G) (hsat : AllSatNNF G)
    {v : Vtree n} (hv : v.Subtree T) {f : Nat} (hf : f < G.nodes.length)
    (hfReach : f ∈ nnfReachableFrom G.nodes G.root) (hd : dnodeOf T G f = v) :
    (∃ p : Fin n → Bool, f ∈ frontierNodes T G v p) ∨
    (∃ u : Nat, ∃ kids : List Nat, u < G.nodes.length ∧
      G.nodes[u]? = some (.orNode kids) ∧ f ∈ kids ∧ dnodeOf T G u = v ∧
      ∃ p : Fin n → Bool, u ∈ frontierNodes T G v p) := by
  have hrootLt : G.root < G.nodes.length := hcs.1.1.1.1
  have hrootV : v.vars ⊆ (dnodeOf T G G.root).vars := by
    rw [← hcs.2.2.2.2 G.root hrootLt, hcs.2.2.2.1]; exact hv.vars_subset
  rcases exists_shell_witness_aux hcs hnn hsat hv G.root f hrootLt hf hfReach hrootV hd with
    ⟨p, hp⟩ | ⟨u, kids, huLt, _, hgu, hju, hdu, p, hp⟩
  · refine Or.inl ⟨p, List.mem_dedup.2 ?_⟩
    rw [frontierNodesAux_eq_of_le hcs.1.1.1 v p G.root (G.nodes.length + 1) (G.root + 1)
      (by omega) (by omega)]; exact hp
  · refine Or.inr ⟨u, kids, huLt, hgu, hju, hdu, p, List.mem_dedup.2 ?_⟩
    rw [frontierNodesAux_eq_of_le hcs.1.1.1 v p G.root (G.nodes.length + 1) (G.root + 1)
      (by omega) (by omega)]; exact hp

end PNP.BF21StructuredDDNNFAndSimpleSmoothCore


