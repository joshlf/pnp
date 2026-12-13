/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DecDNNFToOneNBPCore
import PNP.ReadOnceNBPProofCore
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.2 `(u, s)` Compression, `Lemma 4.2`, and Deterministic `1-BP` Emission (`BLRS13` §4.2–4.3)

Formalizes the Section 4.2 state space, edge transitions, no-op elimination, and `Lemma 4.2`
of Beame, Li, Roy, & Suciu (`https://arxiv.org/abs/1309.6815`):

1. **Rooted Paths & Stack State Space (`DecDNNFPath`, `ValidStack`, `S_at`):**
   - Models each light-edge set `s ∈ S(u)` canonically as a strictly increasing stack
     `s : List Nat` of light-edge source `.conj` indices (`lightStack`), proving stack order
     uniqueness (`stack_eq_of_toFinset_eq`) and the exact path-length bound
     `s.length + lightDepth D u ≤ maxLightDepth D`.
   - Computes the exact state family `S_at D u` top-down (`s ∈ S_at D u ↔ ∃ P, P.lightStack = s`).
2. **Transitions (`FStep`), Global Acyclicity (`stateRank`), & Read-Once (`Lemma 4.2`):**
   - Defines Type 1 (`.conj` light push), Type 2 (`.branch` neutral), and Type 3 (`1`-sink pop
     to `heavyChildOf`, unique even when `1`-sinks are shared) transitions `FStep`.
   - Proves `stateRank` strictly decreases along every `FStep` (acyclic) and proves the
     `Lemma 4.2` non-repetition invariant (`lemma4_2_no_var_repeat_along_FPath`): no variable
     queried at `(u, s)` appears in `varsAt D v` for any state `(v, s')` reachable via `≥ 1` step.
3. **No-Op Elimination into Deterministic `WellFormedOneNBP` (`compileDecDNNFToOneNBP`):**
   - Contracts Type 1 and Type 3 no-op states via `resolveNoop`, orders non-no-op states by
     `stateRank`, and emits a deterministic `WellFormedOneNBP` (`isDet = true`) closing the
     converse of `OneNBP.toDecDNNF`.
-/

set_option autoImplicit false

namespace PNP.DecDNNFToOneNBPCompression

open PNP.FiniteSearch
open PNP.ReadOnceNBPProofCore
open PNP.Razgon25MainstreamDNNFCore
open PNP.DecDNNFToOneNBPCore

/-! ## Section 1: Rooted Paths, Canonical Light-Edge Stacks, & `S(u)` -/

/-- State `(u, s)` of the Section 4.2 compression DAG (`u` = node index, `s` = stack of
light-edge source `.conj` indices from `u` back toward `D.root`). -/
abbrev FState := Nat × List Nat

/-- Inductive directed path in `D : DecDNNF n` from `u₀` to `u`, recording light/heavy choices. -/
inductive DecDNNFPath {n : Nat} (D : DecDNNF n) : Nat → Nat → Type where
  | start (u : Nat) : DecDNNFPath D u u
  | branchLo {u₀ u : Nat} (P : DecDNNFPath D u₀ u) (hu : u < D.nodes.length)
      (v : Fin n) (lo hi : Nat) (hnd : D.nodes.getD u .falseSink = .branch v lo hi) :
      DecDNNFPath D u₀ lo
  | branchHi {u₀ u : Nat} (P : DecDNNFPath D u₀ u) (hu : u < D.nodes.length)
      (v : Fin n) (lo hi : Nat) (hnd : D.nodes.getD u .falseSink = .branch v lo hi) :
      DecDNNFPath D u₀ hi
  | conjLight {u₀ u : Nat} (P : DecDNNFPath D u₀ u) (hu : u < D.nodes.length)
      (c₀ c₁ : Nat) (hnd : D.nodes.getD u .falseSink = .conj c₀ c₁) :
      DecDNNFPath D u₀ (lightChildOf D u)
  | conjHeavy {u₀ u : Nat} (P : DecDNNFPath D u₀ u) (hu : u < D.nodes.length)
      (c₀ c₁ : Nat) (hnd : D.nodes.getD u .falseSink = .conj c₀ c₁) :
      DecDNNFPath D u₀ (heavyChildOf D u)

/-- Reverse-path-ordered list of light-edge source `.conj` indices along `P` (head is the
topologically last light edge on `P`). -/
@[simp] def DecDNNFPath.lightStack {n : Nat} {D : DecDNNF n} :
    {u₀ u : Nat} → DecDNNFPath D u₀ u → List Nat
  | _, _, .start _ => []
  | _, _, .branchLo P _ _ _ _ _ => P.lightStack
  | _, _, .branchHi P _ _ _ _ _ => P.lightStack
  | _, _, @DecDNNFPath.conjLight _ _ _ u P _ _ _ _ => u :: P.lightStack
  | _, _, .conjHeavy P _ _ _ _ => P.lightStack

/-- Predicate asserting that every internal step source node on `P` is `≥ m`. -/
@[simp] def DecDNNFPath.allSourcesGe {n : Nat} {D : DecDNNF n} (m : Nat) :
    {u₀ u : Nat} → DecDNNFPath D u₀ u → Prop
  | _, _, .start _ => True
  | _, _, @DecDNNFPath.branchLo _ _ _ u P _ _ _ _ _ => m ≤ u ∧ P.allSourcesGe m
  | _, _, @DecDNNFPath.branchHi _ _ _ u P _ _ _ _ _ => m ≤ u ∧ P.allSourcesGe m
  | _, _, @DecDNNFPath.conjLight _ _ _ u P _ _ _ _ => m ≤ u ∧ P.allSourcesGe m
  | _, _, @DecDNNFPath.conjHeavy _ _ _ u P _ _ _ _ => m ≤ u ∧ P.allSourcesGe m

/-- Every node `u` reached by `P : DecDNNFPath D u₀ u` satisfies `u ≤ u₀` (when `u₀ < len`). -/
theorem DecDNNFPath.end_le_start {n : Nat} {D : DecDNNF n} (hwf : WellFormedDecDNNF D = true)
    (hnvf : NoVarFreeConjChild D = true) :
    ∀ {u₀ u : Nat}, u₀ < D.nodes.length → DecDNNFPath D u₀ u → u ≤ u₀ ∧ u < D.nodes.length := by
  intro u₀ u hu0 P
  induction P with
  | start => exact ⟨le_rfl, hu0⟩
  | branchLo _ hu _ lo _ hnd ih =>
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 _ hu
      rw [hnd] at ha
      have h1 := ih.1
      exact ⟨le_trans (Nat.le_of_lt ha.1) h1, lt_trans ha.1 hu⟩
  | branchHi _ hu _ _ hi hnd ih =>
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 _ hu
      rw [hnd] at ha
      have h1 := ih.1
      exact ⟨le_trans (Nat.le_of_lt ha.2.1) h1, lt_trans ha.2.1 hu⟩
  | conjLight _ hu c₀ c₁ hnd ih =>
      obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
      exact ⟨le_trans (Nat.le_of_lt hv1) ih.1, lt_trans hv1 hu⟩
  | conjHeavy _ hu c₀ c₁ hnd ih =>
      obtain ⟨_, _, hv2, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
      exact ⟨le_trans (Nat.le_of_lt hv2) ih.1, lt_trans hv2 hu⟩

/-- Inductive stack invariant `ValidStack D w s`: `w` lies in `D_{light(z)}` for the top
light edge `z` of `s`, and `z` recursively satisfies `ValidStack D z t`. -/
def ValidStack {n : Nat} (D : DecDNNF n) : Nat → List Nat → Prop
  | _, [] => True
  | w, z :: t =>
      z < D.nodes.length ∧
      decDNNFNodeIsConj (D.nodes.getD z .falseSink) = true ∧
      w ∈ reachNodes D (lightChildOf D z) ∧
      ValidStack D z t

/-- Complete reachability invariant for a Section 4.2 state `(u, s)`: `u` and every `z ∈ s`
are reachable from `D.root`, and `ValidStack D u s` holds. -/
structure ReachableStackState {n : Nat} (D : DecDNNF n) (st : FState) : Prop where
  mem_root : st.1 ∈ reachNodes D D.root
  lt_len : st.1 < D.nodes.length
  stack_root : ∀ z ∈ st.2, z ∈ reachNodes D D.root
  valid_stack : ValidStack D st.1 st.2

/-- Every node on a valid stack satisfies `w < z` for its head `z`. -/
theorem validStack_lt_head {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {w z : Nat} {t : List Nat} (hvs : ValidStack D w (z :: t)) :
    w < z := by
  obtain ⟨hz_lt, hz_conj, hw_mem, _⟩ := hvs
  rcases hnd : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨c₀, c₁⟩
  · rw [hnd] at hz_conj; cases hz_conj
  · rw [hnd] at hz_conj; cases hz_conj
  · rw [hnd] at hz_conj; cases hz_conj
  · obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz_lt hnd
    have hle := le_of_mem_reachNodes hwf (lt_trans hv1 hz_lt) hw_mem
    exact lt_of_le_of_lt hle hv1

/-- Every valid stack `s` is strictly increasing (`List.Pairwise (· < ·) s`). -/
theorem validStack_pairwise_lt {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true) :
    ∀ {w : Nat} {s : List Nat}, ValidStack D w s → s.Pairwise (· < ·) := by
  intro w s
  induction s generalizing w with
  | nil => intro _; exact List.Pairwise.nil
  | cons z t ih =>
      intro hvs
      have hlt_all : ∀ z' ∈ t, z < z' := by
        have hpw := ih hvs.2.2.2
        cases t with
        | nil => intro _ hm; cases hm
        | cons z₁ t₁ =>
            have hz1 : z < z₁ := validStack_lt_head hwf hnvf hvs.2.2.2
            intro z' hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hz1
            · exact lt_trans hz1 ((List.pairwise_cons.mp hpw).1 z' hm')
      exact List.pairwise_cons.mpr ⟨hlt_all, ih hvs.2.2.2⟩

/-- Every valid stack is duplicate-free (`s.Nodup`). -/
theorem validStack_nodup {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {w : Nat} {s : List Nat} (hvs : ValidStack D w s) :
    s.Nodup :=
  (validStack_pairwise_lt hwf hnvf hvs).imp Nat.ne_of_lt

private theorem pairwise_lt_eq_of_toFinset_eq :
    ∀ {s₁ s₂ : List Nat}, s₁.Pairwise (· < ·) → s₂.Pairwise (· < ·) →
      s₁.toFinset = s₂.toFinset → s₁ = s₂ := by
  intro s₁
  induction s₁ with
  | nil =>
      intro s₂ _ _ heq
      cases s₂ with
      | nil => rfl
      | cons b bs =>
          have hb : b ∈ (∅ : Finset Nat) := by
            rw [← List.toFinset_nil, heq]; exact List.mem_toFinset.mpr List.mem_cons_self
          cases hb
  | cons a as ih =>
      intro s₂ hp1 hp2 heq
      cases s₂ with
      | nil =>
          have ha : a ∈ (∅ : Finset Nat) := by
            rw [← List.toFinset_nil, ← heq]; exact List.mem_toFinset.mpr List.mem_cons_self
          cases ha
      | cons b bs =>
          obtain ⟨ha_lt, hpas⟩ := List.pairwise_cons.mp hp1
          obtain ⟨hb_lt, hpbs⟩ := List.pairwise_cons.mp hp2
          have ha_in : a ∈ (b :: bs) :=
            List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr List.mem_cons_self)
          have hb_in : b ∈ (a :: as) :=
            List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
          have hab : a = b := by
            rcases List.mem_cons.mp ha_in with rfl | ha_bs
            · rfl
            · rcases List.mem_cons.mp hb_in with rfl | hb_as
              · rfl
              · exact False.elim (Nat.lt_asymm (ha_lt b hb_as) (hb_lt a ha_bs))
          subst hab
          have has_not : a ∉ as := fun hm => Nat.lt_irrefl a (ha_lt a hm)
          have hbs_not : a ∉ bs := fun hm => Nat.lt_irrefl a (hb_lt a hm)
          have hsub : as.toFinset = bs.toFinset := by
            ext x
            have hmem : x ∈ (a :: as).toFinset ↔ x ∈ (a :: bs).toFinset := by rw [heq]
            simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hmem ⊢
            by_cases hxa : x = a
            · subst hxa; exact ⟨fun h => False.elim (has_not h), fun h => False.elim (hbs_not h)⟩
            · simpa [hxa] using hmem
          rw [ih hpas hpbs hsub]

/-- **Stack Uniqueness (BLRS13 §4.2):** any two valid stacks with identical light-edge sets
(`s₁.toFinset = s₂.toFinset`) are literally equal as ordered stacks (`s₁ = s₂`). -/
theorem stack_eq_of_toFinset_eq {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {u₁ u₂ : Nat} {s₁ s₂ : List Nat} (hv1 : ValidStack D u₁ s₁) (hv2 : ValidStack D u₂ s₂)
    (heq : s₁.toFinset = s₂.toFinset) :
    s₁ = s₂ :=
  pairwise_lt_eq_of_toFinset_eq
    (validStack_pairwise_lt hwf hnvf hv1) (validStack_pairwise_lt hwf hnvf hv2) heq

private theorem lightChildOf_mem_reachNodes {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {u c₀ c₁ : Nat} (hu : u < D.nodes.length) (hnd : D.nodes.getD u .falseSink = .conj c₀ c₁) :
    lightChildOf D u ∈ reachNodes D u := by
  obtain ⟨hcases, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
  rw [reachNodes_step hwf hu, hnd]
  rcases hcases with ⟨hl, _⟩ | ⟨hl, _⟩
  · have hlt : c₀ < D.nodes.length := lt_trans (hl ▸ hv1) hu
    rw [hl]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_reachNodes_self hwf hlt))
  · have hlt : c₁ < D.nodes.length := lt_trans (hl ▸ hv1) hu
    rw [hl]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_reachNodes_self hwf hlt))

private theorem heavyChildOf_mem_reachNodes {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {u c₀ c₁ : Nat} (hu : u < D.nodes.length) (hnd : D.nodes.getD u .falseSink = .conj c₀ c₁) :
    heavyChildOf D u ∈ reachNodes D u := by
  obtain ⟨hcases, _, hv2, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
  rw [reachNodes_step hwf hu, hnd]
  rcases hcases with ⟨_, hh⟩ | ⟨_, hh⟩
  · have hlt : c₁ < D.nodes.length := lt_trans (hh ▸ hv2) hu
    rw [hh]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_reachNodes_self hwf hlt))
  · have hlt : c₀ < D.nodes.length := lt_trans (hh ▸ hv2) hu
    rw [hh]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_reachNodes_self hwf hlt))

/-- Every element `z` of a valid stack `ValidStack D w s` satisfies `w ∈ reachNodes D (lightChild z)`. -/
theorem validStack_mem_reachNodes_all {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true) :
    ∀ {w : Nat} {s : List Nat}, ValidStack D w s →
      ∀ z ∈ s, z < D.nodes.length ∧ decDNNFNodeIsConj (D.nodes.getD z .falseSink) = true ∧
        w ∈ reachNodes D (lightChildOf D z) := by
  intro w s
  induction s generalizing w with
  | nil => intro _ _ hz; cases hz
  | cons z₀ t ih =>
      intro hvs z hz
      obtain ⟨hz0_lt, hz0_conj, hw_z0, hvs_t⟩ := hvs
      rcases List.mem_cons.mp hz with rfl | hz_t
      · exact ⟨hz0_lt, hz0_conj, hw_z0⟩
      · obtain ⟨hz_lt, hz_conj, hz0_z⟩ := ih hvs_t z hz_t
        refine ⟨hz_lt, hz_conj, ?_⟩
        rcases hnd : D.nodes.getD z₀ .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨c₀, c₁⟩
        · rw [hnd] at hz0_conj; cases hz0_conj
        · rw [hnd] at hz0_conj; cases hz0_conj
        · rw [hnd] at hz0_conj; cases hz0_conj
        · obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz0_lt hnd
          have hv1_in_z0 : lightChildOf D z₀ ∈ reachNodes D z₀ :=
            lightChildOf_mem_reachNodes hwf hnvf hz0_lt hnd
          have hw_in_z0 : w ∈ reachNodes D z₀ :=
            reachNodes_subset_of_mem hwf hz0_lt hv1_in_z0 hw_z0
          rcases hndz : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨a, b⟩
          · rw [hndz] at hz_conj; cases hz_conj
          · rw [hndz] at hz_conj; cases hz_conj
          · rw [hndz] at hz_conj; cases hz_conj
          · obtain ⟨_, hzv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz_lt hndz
            exact reachNodes_subset_of_mem hwf (lt_trans hzv1 hz_lt) hz0_z hw_in_z0

/-- Light depth is monotone under sub-DAG reachability:
`j ∈ reachNodes D u → lightDepth D j ≤ lightDepth D u`. -/
theorem lightDepth_le_of_mem_reachNodes {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true) :
    ∀ {u : Nat}, u < D.nodes.length → ∀ {j : Nat}, j ∈ reachNodes D u →
      lightDepth D j ≤ lightDepth D u := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu j hj
      have hr := reachNodes_step hwf hu
      have hld := lightDepth_step hwf hu
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
      rcases hnd : D.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨c₀, c₁⟩
      · rw [hr, hnd] at hj; simp only [Finset.mem_singleton] at hj; subst hj; exact le_rfl
      · rw [hr, hnd] at hj; simp only [Finset.mem_singleton] at hj; subst hj; exact le_rfl
      · rw [hr, hnd] at hj
        rw [hnd] at ha
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact le_rfl
        · rw [hld, hnd]; dsimp only
          rcases Finset.mem_union.mp hmem with hl | hh
          · exact le_trans (ih lo ha.1 (lt_trans ha.1 hu) hl) (le_max_left _ _)
          · exact le_trans (ih hi ha.2.1 (lt_trans ha.2.1 hu) hh) (le_max_right _ _)
      · obtain ⟨hcases, hv1, hv2, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
        rw [hr, hnd] at hj
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact le_rfl
        · rw [hld, hnd]; dsimp only
          have hmem' : j ∈ reachNodes D (lightChildOf D u) ∨
              j ∈ reachNodes D (heavyChildOf D u) := by
            rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
            · exact Finset.mem_union.mp hmem
            · exact (Finset.mem_union.mp hmem).symm
          rcases hmem' with hl | hh
          · exact le_trans (ih _ hv1 (lt_trans hv1 hu) hl)
              (le_trans (Nat.le_succ _) (le_max_left _ _))
          · exact le_trans (ih _ hv2 (lt_trans hv2 hu) hh) (le_max_right _ _)

/-- Exact stack-length and light-depth conservation bound for any `ReachableStackState`:
`s.length + lightDepth D u ≤ maxLightDepth D`, hence `s.length ≤ maxLightDepth D`. -/
theorem stack_length_add_lightDepth_le {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true) :
    ∀ {u : Nat} {s : List Nat},
      u ∈ reachNodes D D.root → (∀ z ∈ s, z ∈ reachNodes D D.root) → ValidStack D u s →
      s.length + lightDepth D u ≤ maxLightDepth D := by
  intro u s
  induction s generalizing u with
  | nil =>
      intro hu _ _
      have hroot := (wellFormedDecDNNF_iff.mp hwf).1
      simpa [maxLightDepth] using lightDepth_le_of_mem_reachNodes hwf hnvf hroot hu
  | cons z t ih =>
      intro _ hsr hvs
      obtain ⟨hz_lt, hz_conj, hu_z, hvs_t⟩ := hvs
      have hz_r : z ∈ reachNodes D D.root := hsr z List.mem_cons_self
      have ht_r : ∀ z' ∈ t, z' ∈ reachNodes D D.root := fun z' hz' =>
        hsr z' (List.mem_cons_of_mem z hz')
      have hih := ih hz_r ht_r hvs_t
      rcases hnd : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨c₀, c₁⟩
      · rw [hnd] at hz_conj; cases hz_conj
      · rw [hnd] at hz_conj; cases hz_conj
      · rw [hnd] at hz_conj; cases hz_conj
      · obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz_lt hnd
        have h1 : lightDepth D u ≤ lightDepth D (lightChildOf D z) :=
          lightDepth_le_of_mem_reachNodes hwf hnvf (lt_trans hv1 hz_lt) hu_z
        have h2 : lightDepth D (lightChildOf D z) + 1 ≤ lightDepth D z := by
          rw [lightDepth_step hwf hz_lt, hnd]; dsimp only; exact le_max_left _ _
        simp only [List.length_cons]
        omega

/-- Every stack element of a `ReachableStackState` belongs to `subAndNodes D D.root`. -/
theorem stack_toFinset_subset_subAndNodes {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {st : FState} (hr : ReachableStackState D st) :
    st.2.toFinset ⊆ subAndNodes D D.root := by
  intro z hz
  have hz' := List.mem_toFinset.mp hz
  have hmem_r := hr.stack_root z hz'
  have hconj := (validStack_mem_reachNodes_all hwf hnvf hr.valid_stack z hz').2.1
  exact Finset.mem_filter.mpr ⟨hmem_r, hconj⟩

/-- Every rooted path `P : DecDNNFPath D D.root u` produces a valid `ReachableStackState`. -/
theorem reachableStackState_of_path {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {u : Nat} (P : DecDNNFPath D D.root u) :
    ReachableStackState D (u, P.lightStack) := by
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  induction P with
  | start =>
      simpa [DecDNNFPath.lightStack] using
        (⟨mem_reachNodes_self hwf hroot, hroot, (fun _ h => by cases h), trivial⟩ :
          ReachableStackState D (D.root, []))
  | branchLo P hu _ lo hi hnd ih =>
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 _ hu
      rw [hnd] at ha
      have hlo_r : lo ∈ reachNodes D D.root := by
        refine reachNodes_subset_of_mem hwf hroot ih.mem_root ?_
        rw [reachNodes_step hwf hu, hnd]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (mem_reachNodes_self hwf (lt_trans ha.1 hu)))
      have hvs : ValidStack D lo P.lightStack := by
        cases hs : P.lightStack with
        | nil => trivial
        | cons z t =>
            have h1 := ih.valid_stack; rw [hs] at h1
            obtain ⟨hz_lt, hz_conj, hu_z, hvs_t⟩ := h1
            refine ⟨hz_lt, hz_conj, ?_, hvs_t⟩
            rcases hndz : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨a, b⟩
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz_lt hndz
              refine reachNodes_subset_of_mem hwf (lt_trans hv1 hz_lt) hu_z ?_
              rw [reachNodes_step hwf hu, hnd]
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (mem_reachNodes_self hwf (lt_trans ha.1 hu)))
      simpa [DecDNNFPath.lightStack] using
        (⟨hlo_r, lt_trans ha.1 hu, ih.stack_root, hvs⟩ : ReachableStackState D (lo, P.lightStack))
  | branchHi P hu _ lo hi hnd ih =>
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 _ hu
      rw [hnd] at ha
      have hhi_r : hi ∈ reachNodes D D.root := by
        refine reachNodes_subset_of_mem hwf hroot ih.mem_root ?_
        rw [reachNodes_step hwf hu, hnd]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (mem_reachNodes_self hwf (lt_trans ha.2.1 hu)))
      have hvs : ValidStack D hi P.lightStack := by
        cases hs : P.lightStack with
        | nil => trivial
        | cons z t =>
            have h1 := ih.valid_stack; rw [hs] at h1
            obtain ⟨hz_lt, hz_conj, hu_z, hvs_t⟩ := h1
            refine ⟨hz_lt, hz_conj, ?_, hvs_t⟩
            rcases hndz : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨a, b⟩
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz_lt hndz
              refine reachNodes_subset_of_mem hwf (lt_trans hv1 hz_lt) hu_z ?_
              rw [reachNodes_step hwf hu, hnd]
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (mem_reachNodes_self hwf (lt_trans ha.2.1 hu)))
      simpa [DecDNNFPath.lightStack] using
        (⟨hhi_r, lt_trans ha.2.1 hu, ih.stack_root, hvs⟩ : ReachableStackState D (hi, P.lightStack))
  | @conjLight u_c P hu c₀ c₁ hnd ih =>
      obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
      have hv1_r : lightChildOf D u_c ∈ reachNodes D D.root :=
        reachNodes_subset_of_mem hwf hroot ih.mem_root (lightChildOf_mem_reachNodes hwf hnvf hu hnd)
      have hres_cl : ReachableStackState D (lightChildOf D u_c, u_c :: P.lightStack) := by
        refine ⟨hv1_r, lt_trans hv1 hu, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ih.mem_root
          · exact ih.stack_root z hz'
        · exact ⟨hu, by rw [hnd]; rfl, mem_reachNodes_self hwf (lt_trans hv1 hu), ih.valid_stack⟩
      simpa [DecDNNFPath.lightStack] using hres_cl
  | @conjHeavy u_c P hu c₀ c₁ hnd ih =>
      obtain ⟨_, _, hv2, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
      have hv2_r : heavyChildOf D u_c ∈ reachNodes D D.root :=
        reachNodes_subset_of_mem hwf hroot ih.mem_root (heavyChildOf_mem_reachNodes hwf hnvf hu hnd)
      have hvs : ValidStack D (heavyChildOf D u_c) P.lightStack := by
        cases hs : P.lightStack with
        | nil => trivial
        | cons z t =>
            have h1 := ih.valid_stack; rw [hs] at h1
            obtain ⟨hz_lt, hz_conj, hu_z, hvs_t⟩ := h1
            refine ⟨hz_lt, hz_conj, ?_, hvs_t⟩
            rcases hndz : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨a, b⟩
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · obtain ⟨_, hzv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz_lt hndz
              refine reachNodes_subset_of_mem hwf (lt_trans hzv1 hz_lt) hu_z
                (heavyChildOf_mem_reachNodes hwf hnvf hu hnd)
      simpa [DecDNNFPath.lightStack] using
        (⟨hv2_r, lt_trans hv2 hu, ih.stack_root, hvs⟩ :
          ReachableStackState D (heavyChildOf D u_c, P.lightStack))

private theorem path_pop_last_light {n : Nat} {D : DecDNNF n} :
    ∀ {u₀ u : Nat} (P : DecDNNFPath D u₀ u) {z : Nat} {s' : List Nat},
      P.lightStack = z :: s' →
      z < D.nodes.length ∧ ∃ c₀ c₁ : Nat,
        D.nodes.getD z .falseSink = .conj c₀ c₁ ∧
        ∃ Pz : DecDNNFPath D u₀ z, Pz.lightStack = s' := by
  intro u₀ u P
  induction P with
  | start => intro _ _ h; simp only [DecDNNFPath.lightStack] at h; cases h
  | branchLo P hu _ _ _ _ ih =>
      intro z s' h
      simp only [DecDNNFPath.lightStack] at h
      exact ih h
  | branchHi P hu _ _ _ _ ih =>
      intro z s' h
      simp only [DecDNNFPath.lightStack] at h
      exact ih h
  | @conjLight u_c P hu c₀ c₁ hnd _ =>
      intro z s' h
      simp only [DecDNNFPath.lightStack, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hu, c₀, c₁, hnd, P, rfl⟩
  | conjHeavy P hu _ _ _ ih =>
      intro z s' h
      simp only [DecDNNFPath.lightStack] at h
      exact ih h

/-! ## Section 2: Computable Top-Down Enumeration of `S(u)` -/

/-- Initial stack table seeding `D.root` with the empty stack `[]`. -/
def initSTable {n : Nat} (D : DecDNNF n) : List (List (List Nat)) :=
  (List.range D.nodes.length).map fun i => if i = D.root then [[]] else []

/-- Propagate deduplicated light stacks from node `k` to its children in `tbl`. -/
def pushStacksAt {n : Nat} (D : DecDNNF n) (tbl : List (List (List Nat))) (k : Nat) :
    List (List (List Nat)) :=
  let ss := (tbl.getD k []).dedup
  if ss.isEmpty then tbl
  else
    match D.nodes.getD k .falseSink with
    | .falseSink => tbl
    | .trueSink => tbl
    | .branch _ lo hi =>
        let t1 := tbl.set lo (tbl.getD lo [] ++ ss).dedup
        t1.set hi (t1.getD hi [] ++ ss).dedup
    | .conj _ _ =>
        let v₁ := lightChildOf D k
        let v₂ := heavyChildOf D k
        let t1 := tbl.set v₁ (tbl.getD v₁ [] ++ ss.map (k :: ·)).dedup
        t1.set v₂ (t1.getD v₂ [] ++ ss).dedup

/-- Top-down dynamic program accumulating `S(u)` across node indices `m - 1` down to `0`. -/
def buildSTableAux {n : Nat} (D : DecDNNF n) :
    Nat → List (List (List Nat)) → List (List (List Nat))
  | 0, tbl => tbl
  | k + 1, tbl => buildSTableAux D k (pushStacksAt D tbl k)

/-- Full stack table `S(u)` for all nodes `u < D.nodes.length`. -/
def computeSTable {n : Nat} (D : DecDNNF n) : List (List (List Nat)) :=
  buildSTableAux D D.nodes.length (initSTable D)

/-- Deduplicated list of canonical light-edge stacks `S(u)` reachable from `D.root` to `u`. -/
def stacksAt {n : Nat} (D : DecDNNF n) (u : Nat) : List (List Nat) :=
  ((computeSTable D).getD u []).dedup

private theorem getD_set_self {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) (v d : α) :
    (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private theorem getD_set_ne {α : Type} (xs : List α) {i j : Nat} (hne : i ≠ j) (v d : α) :
    (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem DecDNNFPath.allSourcesGe_lift {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {k : Nat} :
    ∀ {b : Nat} (Q : DecDNNFPath D D.root b),
      k + 1 ≤ b → Q.allSourcesGe k → Q.allSourcesGe (k + 1) := by
  intro b Q
  induction Q with
  | start => intro _ _; simp only [DecDNNFPath.allSourcesGe]
  | @branchLo q Q' hq' _ lo' _ hndq ih =>
      intro hbk hqge
      have haq := (wellFormedDecDNNF_iff.mp hwf).2 _ hq'
      rw [hndq] at haq
      have hqk : k + 1 ≤ q := by omega
      simp only [DecDNNFPath.allSourcesGe] at hqge ⊢
      exact ⟨hqk, ih hqk hqge.2⟩
  | @branchHi q Q' hq' _ _ hi' hndq ih =>
      intro hbk hqge
      have haq := (wellFormedDecDNNF_iff.mp hwf).2 _ hq'
      rw [hndq] at haq
      have hqk : k + 1 ≤ q := by omega
      simp only [DecDNNFPath.allSourcesGe] at hqge ⊢
      exact ⟨hqk, ih hqk hqge.2⟩
  | @conjLight q Q' hq' _ _ hndq ih =>
      intro hbk hqge
      obtain ⟨_, hqv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hq' hndq
      have hqk : k + 1 ≤ q := by omega
      simp only [DecDNNFPath.allSourcesGe] at hqge ⊢
      exact ⟨hqk, ih hqk hqge.2⟩
  | @conjHeavy q Q' hq' _ _ hndq ih =>
      intro hbk hqge
      obtain ⟨_, _, hqv2, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hq' hndq
      have hqk : k + 1 ≤ q := by omega
      simp only [DecDNNFPath.allSourcesGe] at hqge ⊢
      exact ⟨hqk, ih hqk hqge.2⟩

private structure STableInv {n : Nat} (D : DecDNNF n) (m : Nat)
    (tbl : List (List (List Nat))) : Prop where
  len_eq : tbl.length = D.nodes.length
  sound : ∀ u < D.nodes.length, ∀ s ∈ tbl.getD u [],
    ∃ P : DecDNNFPath D D.root u, P.lightStack = s
  complete : ∀ u < D.nodes.length, ∀ P : DecDNNFPath D D.root u,
    P.allSourcesGe m → P.lightStack ∈ tbl.getD u []

private theorem pushStacksAt_spec {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {k : Nat} (hk : k < D.nodes.length) {tbl : List (List (List Nat))}
    (hinv : STableInv D (k + 1) tbl) :
    STableInv D k (pushStacksAt D tbl k) := by
  let ss := (tbl.getD k []).dedup
  have hmono_set : ∀ (t : List (List (List Nat))) (idx : Nat) (extra : List (List Nat))
      (u : Nat) (s : List Nat),
      t.length = D.nodes.length → u < D.nodes.length →
      s ∈ t.getD u [] → s ∈ (t.set idx (t.getD idx [] ++ extra).dedup).getD u [] := by
    intro t idx extra u s htlen hu hs
    by_cases heq : idx = u
    · subst heq
      rw [getD_set_self t (htlen.symm ▸ hu), List.mem_dedup]
      exact List.mem_append_left _ hs
    · rw [getD_set_ne t heq]; exact hs
  have hcomplete_of_mono :
      (∀ u < D.nodes.length, ∀ s ∈ tbl.getD u [], s ∈ (pushStacksAt D tbl k).getD u []) →
      (∀ (u : Nat) (P : DecDNNFPath D D.root u) (s : List Nat),
        tbl.getD k [] ≠ [] → s ∈ tbl.getD k [] →
        (∃ v lo hi, u = lo ∧ D.nodes.getD k .falseSink = .branch v lo hi ∧
          P.lightStack = s) ∨
        (∃ v lo hi, u = hi ∧ D.nodes.getD k .falseSink = .branch v lo hi ∧
          P.lightStack = s) ∨
        (∃ c₀ c₁, u = lightChildOf D k ∧ D.nodes.getD k .falseSink = .conj c₀ c₁ ∧
          P.lightStack = k :: s) ∨
        (∃ c₀ c₁, u = heavyChildOf D k ∧ D.nodes.getD k .falseSink = .conj c₀ c₁ ∧
          P.lightStack = s) →
        P.lightStack ∈ (pushStacksAt D tbl k).getD u []) := by
    intro _ u P s hne hs hcases
    have hk_ne : ss.isEmpty = false := by
      cases hss : ss.isEmpty with
      | false => rfl
      | true =>
          have he := List.isEmpty_iff.mp hss
          have hmem : s ∈ ss := List.mem_dedup.mpr hs
          rw [he] at hmem; cases hmem
    have hss_eq : ((tbl.getD k []).dedup).isEmpty = false := hk_ne
    dsimp only [pushStacksAt]
    simp only [hss_eq, Bool.false_eq_true, ↓reduceIte]
    rcases hcases with ⟨v, lo, hi, rfl, hnd, hps⟩ |
      ⟨v, lo, hi, rfl, hnd, hps⟩ |
      ⟨c₀, c₁, rfl, hnd, hps⟩ |
      ⟨c₀, c₁, rfl, hnd, hps⟩
    · have ha := (wellFormedDecDNNF_iff.mp hwf).2 k hk
      rw [hnd] at ha ⊢
      dsimp only
      have hlo_lt : u < tbl.length := hinv.len_eq ▸ lt_trans ha.1 hk
      by_cases heq : hi = u
      · rw [heq, getD_set_self _ (by rw [List.length_set]; exact hlo_lt), List.mem_dedup]
        exact List.mem_append_left _ (by
          rw [getD_set_self _ hlo_lt, List.mem_dedup]
          exact List.mem_append_right _ (hps ▸ List.mem_dedup.mpr hs))
      · rw [getD_set_ne _ heq, getD_set_self _ hlo_lt, List.mem_dedup]
        exact List.mem_append_right _ (hps ▸ List.mem_dedup.mpr hs)
    · have ha := (wellFormedDecDNNF_iff.mp hwf).2 k hk
      rw [hnd] at ha ⊢
      dsimp only
      have hhi_lt : u < (tbl.set lo (tbl.getD lo [] ++ ss).dedup).length := by
        rw [List.length_set, hinv.len_eq]; exact lt_trans ha.2.1 hk
      rw [getD_set_self _ hhi_lt, List.mem_dedup]
      exact List.mem_append_right _ (hps ▸ List.mem_dedup.mpr hs)
    · obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hk hnd
      rw [hnd]; dsimp only
      have hv1_lt : lightChildOf D k < tbl.length := hinv.len_eq ▸ lt_trans hv1 hk
      have hne : heavyChildOf D k ≠ lightChildOf D k :=
        (lightHeavy_props hwf hnvf hk hnd).2.2.2.1.symm
      rw [getD_set_ne _ hne, getD_set_self _ hv1_lt, List.mem_dedup]
      exact List.mem_append_right _ (hps ▸ List.mem_map.mpr ⟨s, List.mem_dedup.mpr hs, rfl⟩)
    · obtain ⟨_, _, hv2, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hk hnd
      rw [hnd]; dsimp only
      have hv2_lt : heavyChildOf D k < (tbl.set (lightChildOf D k)
          (tbl.getD (lightChildOf D k) [] ++ ss.map (k :: ·)).dedup).length := by
        rw [List.length_set, hinv.len_eq]; exact lt_trans hv2 hk
      rw [getD_set_self _ hv2_lt, List.mem_dedup]
      exact List.mem_append_right _ (hps ▸ List.mem_dedup.mpr hs)
  have hlen : (pushStacksAt D tbl k).length = D.nodes.length := by
    dsimp only [pushStacksAt]
    split_ifs
    · exact hinv.len_eq
    · cases D.nodes.getD k .falseSink with
      | falseSink => exact hinv.len_eq
      | trueSink => exact hinv.len_eq
      | branch _ lo hi => simp [List.length_set, hinv.len_eq]
      | conj _ _ => simp [List.length_set, hinv.len_eq]
  have hmono : ∀ u < D.nodes.length, ∀ s ∈ tbl.getD u [],
      s ∈ (pushStacksAt D tbl k).getD u [] := by
    intro u hu s hs
    dsimp only [pushStacksAt]
    split_ifs
    · exact hs
    · cases hnd : D.nodes.getD k .falseSink with
      | falseSink => exact hs
      | trueSink => exact hs
      | branch _ lo hi =>
          refine hmono_set _ hi _ u s (by rw [List.length_set, hinv.len_eq]) hu ?_
          exact hmono_set tbl lo _ u s hinv.len_eq hu hs
      | conj _ _ =>
          refine hmono_set _ (heavyChildOf D k) _ u s (by rw [List.length_set, hinv.len_eq]) hu ?_
          exact hmono_set tbl (lightChildOf D k) _ u s hinv.len_eq hu hs
  have hsound : ∀ u < D.nodes.length, ∀ s ∈ (pushStacksAt D tbl k).getD u [],
      ∃ P : DecDNNFPath D D.root u, P.lightStack = s := by
    intro u hu s hs
    dsimp only [pushStacksAt] at hs
    split_ifs at hs with hem
    · exact hinv.sound u hu s hs
    · cases hnd : D.nodes.getD k .falseSink with
      | falseSink => rw [hnd] at hs; exact hinv.sound u hu s hs
      | trueSink => rw [hnd] at hs; exact hinv.sound u hu s hs
      | branch v lo hi =>
          rw [hnd] at hs; dsimp only at hs
          have ha := (wellFormedDecDNNF_iff.mp hwf).2 k hk
          rw [hnd] at ha
          let t1 := tbl.set lo (tbl.getD lo [] ++ ss).dedup
          have hs1 : ∀ u' < D.nodes.length, ∀ s' ∈ t1.getD u' [],
              ∃ P : DecDNNFPath D D.root u', P.lightStack = s' := by
            intro u' hu' s' hs'
            by_cases heq : lo = u'
            · subst heq
              rw [getD_set_self _ (hinv.len_eq.symm ▸ hu'), List.mem_dedup] at hs'
              rcases List.mem_append.mp hs' with hpre | hadd
              · exact hinv.sound _ hu' s' hpre
              · obtain ⟨P, hP⟩ := hinv.sound k hk s' (List.mem_dedup.mp hadd)
                exact ⟨DecDNNFPath.branchLo P hk v _ hi hnd, by
                  simpa [DecDNNFPath.lightStack] using hP⟩
            · rw [getD_set_ne _ heq] at hs'
              exact hinv.sound u' hu' s' hs'
          by_cases heq : hi = u
          · subst heq
            have hhi_lt : hi < t1.length := by rw [List.length_set, hinv.len_eq]; exact hu
            rw [getD_set_self _ hhi_lt, List.mem_dedup] at hs
            rcases List.mem_append.mp hs with hpre | hadd
            · exact hs1 _ hu s hpre
            · obtain ⟨P, hP⟩ := hinv.sound k hk s (List.mem_dedup.mp hadd)
              exact ⟨DecDNNFPath.branchHi P hk v lo _ hnd, by
                simpa [DecDNNFPath.lightStack] using hP⟩
          · rw [getD_set_ne _ heq] at hs
            exact hs1 u hu s hs
      | conj c₀ c₁ =>
          rw [hnd] at hs; dsimp only at hs
          obtain ⟨_, hv1, hv2, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hk hnd
          let v₁ := lightChildOf D k
          let v₂ := heavyChildOf D k
          let t1 := tbl.set v₁ (tbl.getD v₁ [] ++ ss.map (k :: ·)).dedup
          have hs1 : ∀ u' < D.nodes.length, ∀ s' ∈ t1.getD u' [],
              ∃ P : DecDNNFPath D D.root u', P.lightStack = s' := by
            intro u' hu' s' hs'
            by_cases heq : v₁ = u'
            · subst heq
              rw [getD_set_self _ (hinv.len_eq.symm ▸ hu'), List.mem_dedup] at hs'
              rcases List.mem_append.mp hs' with hpre | hadd
              · exact hinv.sound _ hu' s' hpre
              · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hadd
                obtain ⟨P, hP⟩ := hinv.sound k hk s₀ (List.mem_dedup.mp hs₀)
                exact ⟨DecDNNFPath.conjLight P hk c₀ c₁ hnd, by simp [DecDNNFPath.lightStack, hP]⟩
            · rw [getD_set_ne _ heq] at hs'
              exact hinv.sound u' hu' s' hs'
          by_cases heq : v₂ = u
          · subst heq
            have hv2_lt : v₂ < t1.length := by rw [List.length_set, hinv.len_eq]; exact hu
            rw [getD_set_self _ hv2_lt, List.mem_dedup] at hs
            rcases List.mem_append.mp hs with hpre | hadd
            · exact hs1 _ hu s hpre
            · obtain ⟨P, hP⟩ := hinv.sound k hk s (List.mem_dedup.mp hadd)
              exact ⟨DecDNNFPath.conjHeavy P hk c₀ c₁ hnd, by
                simpa [DecDNNFPath.lightStack] using hP⟩
          · rw [getD_set_ne _ heq] at hs
            exact hs1 u hu s hs
  have hcomplete : ∀ u < D.nodes.length, ∀ P : DecDNNFPath D D.root u,
      P.allSourcesGe k → P.lightStack ∈ (pushStacksAt D tbl k).getD u [] := by
    intro u hu P hge
    have hstep_from_k : ∀ {p : Nat} (P₀ : DecDNNFPath D D.root p),
        p = k → P₀.allSourcesGe k → P₀.allSourcesGe (k + 1) := by
      intro p P₀ hp hge0
      subst hp
      cases P₀ with
      | start => simp only [DecDNNFPath.allSourcesGe]
      | @branchLo p' P' hp' _ lo _ hnd' =>
          have ha' := (wellFormedDecDNNF_iff.mp hwf).2 _ hp'
          rw [hnd'] at ha'
          simp only [DecDNNFPath.allSourcesGe] at hge0 ⊢
          exact ⟨by omega, DecDNNFPath.allSourcesGe_lift hwf hnvf P' (by omega) hge0.2⟩
      | @branchHi p' P' hp' _ _ _ hnd' =>
          have ha' := (wellFormedDecDNNF_iff.mp hwf).2 _ hp'
          rw [hnd'] at ha'
          simp only [DecDNNFPath.allSourcesGe] at hge0 ⊢
          exact ⟨by omega, DecDNNFPath.allSourcesGe_lift hwf hnvf P' (by omega) hge0.2⟩
      | @conjLight p' P' hp' _ _ hnd' =>
          obtain ⟨_, hv1', _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hp' hnd'
          simp only [DecDNNFPath.allSourcesGe] at hge0 ⊢
          exact ⟨by omega, DecDNNFPath.allSourcesGe_lift hwf hnvf P' (by omega) hge0.2⟩
      | @conjHeavy p' P' hp' _ _ hnd' =>
          obtain ⟨_, _, hv2', _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hp' hnd'
          simp only [DecDNNFPath.allSourcesGe] at hge0 ⊢
          exact ⟨by omega, DecDNNFPath.allSourcesGe_lift hwf hnvf P' (by omega) hge0.2⟩
    cases P with
    | start =>
        exact hmono D.root hu _ (hinv.complete D.root hu (.start D.root) (by simp))
    | @branchLo p P' hp v _ hi hnd =>
        simp only [DecDNNFPath.allSourcesGe] at hge
        rcases Nat.lt_or_eq_of_le hge.1 with hgt | rfl
        · exact hmono u hu _
            (hinv.complete u hu (DecDNNFPath.branchLo P' hp v u hi hnd) (by
              simp only [DecDNNFPath.allSourcesGe]
              exact ⟨hgt, DecDNNFPath.allSourcesGe_lift hwf hnvf P' hgt hge.2⟩))
        · have hs := hinv.complete k hk P' (hstep_from_k P' rfl hge.2)
          have hne : tbl.getD k [] ≠ [] := fun hm => by rw [hm] at hs; cases hs
          exact hcomplete_of_mono hmono u (DecDNNFPath.branchLo P' hk v u hi hnd) P'.lightStack
            hne hs (Or.inl ⟨v, u, hi, rfl, hnd, by simp [DecDNNFPath.lightStack]⟩)
    | @branchHi p P' hp v lo _ hnd =>
        simp only [DecDNNFPath.allSourcesGe] at hge
        rcases Nat.lt_or_eq_of_le hge.1 with hgt | rfl
        · exact hmono u hu _
            (hinv.complete u hu (DecDNNFPath.branchHi P' hp v lo u hnd) (by
              simp only [DecDNNFPath.allSourcesGe]
              exact ⟨hgt, DecDNNFPath.allSourcesGe_lift hwf hnvf P' hgt hge.2⟩))
        · have hs := hinv.complete k hk P' (hstep_from_k P' rfl hge.2)
          have hne : tbl.getD k [] ≠ [] := fun hm => by rw [hm] at hs; cases hs
          exact hcomplete_of_mono hmono u (DecDNNFPath.branchHi P' hk v lo u hnd) P'.lightStack
            hne hs (Or.inr (Or.inl ⟨v, lo, u, rfl, hnd, by simp [DecDNNFPath.lightStack]⟩))
    | @conjLight p P' hp c₀ c₁ hnd =>
        simp only [DecDNNFPath.allSourcesGe] at hge
        rcases Nat.lt_or_eq_of_le hge.1 with hgt | rfl
        · exact hmono (lightChildOf D p) hu _
            (hinv.complete (lightChildOf D p) hu (DecDNNFPath.conjLight P' hp c₀ c₁ hnd) (by
              simp only [DecDNNFPath.allSourcesGe]
              exact ⟨hgt, DecDNNFPath.allSourcesGe_lift hwf hnvf P' hgt hge.2⟩))
        · have hs := hinv.complete k hk P' (hstep_from_k P' rfl hge.2)
          have hne : tbl.getD k [] ≠ [] := fun hm => by rw [hm] at hs; cases hs
          exact hcomplete_of_mono hmono (lightChildOf D k) (DecDNNFPath.conjLight P' hk c₀ c₁ hnd)
            P'.lightStack hne hs (Or.inr (Or.inr (Or.inl ⟨c₀, c₁, rfl, hnd, by
              simp [DecDNNFPath.lightStack]⟩)))
    | @conjHeavy p P' hp c₀ c₁ hnd =>
        simp only [DecDNNFPath.allSourcesGe] at hge
        rcases Nat.lt_or_eq_of_le hge.1 with hgt | rfl
        · exact hmono (heavyChildOf D p) hu _
            (hinv.complete (heavyChildOf D p) hu (DecDNNFPath.conjHeavy P' hp c₀ c₁ hnd) (by
              simp only [DecDNNFPath.allSourcesGe]
              exact ⟨hgt, DecDNNFPath.allSourcesGe_lift hwf hnvf P' hgt hge.2⟩))
        · have hs := hinv.complete k hk P' (hstep_from_k P' rfl hge.2)
          have hne : tbl.getD k [] ≠ [] := fun hm => by rw [hm] at hs; cases hs
          exact hcomplete_of_mono hmono (heavyChildOf D k) (DecDNNFPath.conjHeavy P' hk c₀ c₁ hnd)
            P'.lightStack hne hs (Or.inr (Or.inr (Or.inr ⟨c₀, c₁, rfl, hnd, by
              simp [DecDNNFPath.lightStack]⟩)))
  exact ⟨hlen, hsound, hcomplete⟩

/-- Exact characterization of `stacksAt D u` (`S(u)`):
`s ∈ stacksAt D u ↔ ∃ P : DecDNNFPath D D.root u, P.lightStack = s`. -/
theorem mem_stacksAt_iff_path {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {u : Nat} (hu : u < D.nodes.length) (s : List Nat) :
    s ∈ stacksAt D u ↔ ∃ P : DecDNNFPath D D.root u, P.lightStack = s := by
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  have hinit : STableInv D D.nodes.length (initSTable D) := by
    refine ⟨by simp [initSTable], ?_, ?_⟩
    · intro u' hu' s' hs'
      simp only [initSTable, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hu', Option.map_some, Option.getD_some] at hs'
      split_ifs at hs' with heq
      · subst heq
        simp only [List.mem_singleton] at hs'; subst hs'
        exact ⟨DecDNNFPath.start D.root, by simp [DecDNNFPath.lightStack]⟩
      · cases hs'
    · intro u' hu' P hge
      cases P with
      | start =>
          simp only [initSTable, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hu', Option.map_some, Option.getD_some, ↓reduceIte,
            DecDNNFPath.lightStack, List.mem_singleton]
      | branchLo _ hp _ _ _ _ =>
          simp only [DecDNNFPath.allSourcesGe] at hge
          exact False.elim (Nat.not_le_of_gt hp hge.1)
      | branchHi _ hp _ _ _ _ =>
          simp only [DecDNNFPath.allSourcesGe] at hge
          exact False.elim (Nat.not_le_of_gt hp hge.1)
      | conjLight _ hp _ _ _ =>
          simp only [DecDNNFPath.allSourcesGe] at hge
          exact False.elim (Nat.not_le_of_gt hp hge.1)
      | conjHeavy _ hp _ _ _ =>
          simp only [DecDNNFPath.allSourcesGe] at hge
          exact False.elim (Nat.not_le_of_gt hp hge.1)
  have hbuild : ∀ (m : Nat) (hm : m ≤ D.nodes.length) (tbl : List (List (List Nat))),
      STableInv D m tbl → STableInv D 0 (buildSTableAux D m tbl) := by
    intro m
    induction m with
    | zero => intro _ _ h; exact h
    | succ k ih =>
        intro hk tbl htbl
        exact ih (Nat.le_of_lt hk) _ (pushStacksAt_spec hwf hnvf hk htbl)
  have hfinal := hbuild D.nodes.length le_rfl (initSTable D) hinit
  dsimp only [stacksAt, computeSTable]
  rw [List.mem_dedup]
  refine ⟨fun hs => hfinal.sound u hu s hs, ?_⟩
  rintro ⟨P, rfl⟩
  exact hfinal.complete u hu P (by
    have hall0 : ∀ {a b : Nat} (Q : DecDNNFPath D a b), Q.allSourcesGe 0 := fun Q => by
      induction Q with
      | start => simp only [DecDNNFPath.allSourcesGe]
      | branchLo _ _ _ _ _ _ ih =>
          simp only [DecDNNFPath.allSourcesGe]
          exact ⟨Nat.zero_le _, ih⟩
      | branchHi _ _ _ _ _ _ ih =>
          simp only [DecDNNFPath.allSourcesGe]
          exact ⟨Nat.zero_le _, ih⟩
      | conjLight _ _ _ _ _ ih =>
          simp only [DecDNNFPath.allSourcesGe]
          exact ⟨Nat.zero_le _, ih⟩
      | conjHeavy _ _ _ _ _ ih =>
          simp only [DecDNNFPath.allSourcesGe]
          exact ⟨Nat.zero_le _, ih⟩
    exact hall0 P)

/-- Every state `(u, s)` with `s ∈ stacksAt D u` is a valid `ReachableStackState`. -/
theorem reachableStackState_of_mem_stacksAt {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {u : Nat} (hu : u < D.nodes.length) {s : List Nat} (hs : s ∈ stacksAt D u) :
    ReachableStackState D (u, s) := by
  obtain ⟨P, rfl⟩ := (mem_stacksAt_iff_path hwf hnvf hu s).mp hs
  exact reachableStackState_of_path hwf hnvf P

/-- Every stack in `stacksAt D u` is duplicate-free (`(stacksAt D u).Nodup`). -/
theorem stacksAt_nodup {n : Nat} (D : DecDNNF n) (u : Nat) : (stacksAt D u).Nodup :=
  List.nodup_dedup _

/-! ## Section 3: Section 4.2 Transitions, `stateRank` Acyclicity, & `Lemma 4.2` -/

/-- Exact global topological rank of state `(u, s)`: strictly decreases along every Type 1,
Type 2, and Type 3 transition of `F`. -/
def stateRank {n : Nat} (D : DecDNNF n) (st : FState) : Nat :=
  nodeWeight D st.1 + (st.2.map fun z => nodeWeight D (heavyChildOf D z)).sum

/-- Directed transitions of the Section 4.2 intermediate FBDD-with-noops `F` (Type 1 light
edge, Type 2 neutral branch edges, Type 3 unique `1`-sink pop to `heavyChildOf`). -/
inductive FStep {n : Nat} (D : DecDNNF n) : FState → FState → Prop where
  | type1Light {u : Nat} {s : List Nat} (hu : u < D.nodes.length)
      {c₀ c₁ : Nat} (hnd : D.nodes.getD u .falseSink = .conj c₀ c₁) :
      FStep D (u, s) (lightChildOf D u, u :: s)
  | type2Lo {u : Nat} {s : List Nat} (hu : u < D.nodes.length)
      {v : Fin n} {lo hi : Nat} (hnd : D.nodes.getD u .falseSink = .branch v lo hi) :
      FStep D (u, s) (lo, s)
  | type2Hi {u : Nat} {s : List Nat} (hu : u < D.nodes.length)
      {v : Fin n} {lo hi : Nat} (hnd : D.nodes.getD u .falseSink = .branch v lo hi) :
      FStep D (u, s) (hi, s)
  | type3Heavy {w z : Nat} {s' : List Nat} (hw : w < D.nodes.length)
      (hnd : D.nodes.getD w .falseSink = .trueSink)
      (hz : z < D.nodes.length) (hconj : decDNNFNodeIsConj (D.nodes.getD z .falseSink) = true) :
      FStep D (w, z :: s') (heavyChildOf D z, s')

/-- Non-empty directed path (`≥ 1` step) in `F`. -/
inductive FPathPlus {n : Nat} (D : DecDNNF n) : FState → FState → Prop where
  | single {st₁ st₂ : FState} (h : FStep D st₁ st₂) : FPathPlus D st₁ st₂
  | tail {st₁ st₂ st₃ : FState} (hp : FPathPlus D st₁ st₂) (h : FStep D st₂ st₃) :
      FPathPlus D st₁ st₃

/-- Every Section 4.2 edge `FStep D st₁ st₂` strictly decreases `stateRank D`. -/
theorem stateRank_lt_of_FStep {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {st₁ st₂ : FState} (hstep : FStep D st₁ st₂) :
    stateRank D st₂ < stateRank D st₁ := by
  cases hstep with
  | @type1Light u s hu c₀ c₁ hnd =>
      obtain ⟨hcases, _, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
      dsimp only [stateRank]
      rw [nodeWeight_step hwf hu, hnd]
      dsimp only
      simp only [List.map_cons, List.sum_cons]
      have hsum_lt : nodeWeight D c₀ + nodeWeight D c₁ < 1 + nodeWeight D c₀ + nodeWeight D c₁ := by
        rw [Nat.add_assoc 1 (nodeWeight D c₀) (nodeWeight D c₁), Nat.add_comm 1]
        exact Nat.lt_succ_self _
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, ← Nat.add_assoc (nodeWeight D c₀) (nodeWeight D c₁)]
        exact Nat.add_lt_add_right hsum_lt _
      · rw [h1, h2, ← Nat.add_assoc (nodeWeight D c₁) (nodeWeight D c₀),
          Nat.add_comm (nodeWeight D c₁) (nodeWeight D c₀)]
        exact Nat.add_lt_add_right hsum_lt _
  | @type2Lo u s hu v lo hi hnd =>
      dsimp only [stateRank]
      rw [nodeWeight_step hwf hu, hnd]
      dsimp only
      exact Nat.add_lt_add_right
        (Nat.lt_of_le_of_lt (le_max_left _ _) (Nat.lt_add_of_pos_left Nat.one_pos)) _
  | @type2Hi u s hu v lo hi hnd =>
      dsimp only [stateRank]
      rw [nodeWeight_step hwf hu, hnd]
      dsimp only
      exact Nat.add_lt_add_right
        (Nat.lt_of_le_of_lt (le_max_right _ _) (Nat.lt_add_of_pos_left Nat.one_pos)) _
  | @type3Heavy w z s' hw hnd hz _ =>
      dsimp only [stateRank]
      rw [nodeWeight_step hwf hw, hnd]
      dsimp only
      simp only [List.map_cons, List.sum_cons]
      have hpos := one_le_nodeWeight D (heavyChildOf D z)
      omega

/-- Every non-empty path `FPathPlus D st₁ st₂` strictly decreases `stateRank D`. -/
theorem stateRank_lt_of_FPathPlus {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {st₁ st₂ : FState} (hp : FPathPlus D st₁ st₂) :
    stateRank D st₂ < stateRank D st₁ := by
  induction hp with
  | single h => exact stateRank_lt_of_FStep hwf hnvf h
  | tail _ h ih => exact lt_trans (stateRank_lt_of_FStep hwf hnvf h) ih

/-- **Acyclicity (`Lemma 4.2` Part 1):** `F` contains no directed cycles (`¬ FPathPlus D st st`). -/
theorem fPathPlus_irrefl {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    (st : FState) : ¬ FPathPlus D st st := fun hp =>
  Nat.lt_irrefl _ (stateRank_lt_of_FPathPlus hwf hnvf hp)

/-- Cleanliness invariant for `Lemma 4.2`: variable `X` appears neither in `varsAt D st.1` nor
in `varsAt D (heavyChildOf D z)` for any pending heavy child `z ∈ st.2`. -/
def CleanState {n : Nat} (D : DecDNNF n) (X : Fin n) (st : FState) : Prop :=
  X ∉ varsAt D st.1 ∧ ∀ z ∈ st.2, X ∉ varsAt D (heavyChildOf D z)

/-- Every transition `FStep` preserves `CleanState D X`. -/
theorem cleanState_of_FStep {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {X : Fin n} {st₁ st₂ : FState} (hstep : FStep D st₁ st₂) (hc : CleanState D X st₁) :
    CleanState D X st₂ := by
  cases hstep with
  | @type1Light u s hu c₀ c₁ hnd =>
      obtain ⟨hcases, _, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
      have hv_u := varsAt_step hwf hu
      rw [hnd] at hv_u
      have hsub1 : varsAt D (lightChildOf D u) ⊆ varsAt D u := by
        rw [hv_u]
        rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      have hsub2 : varsAt D (heavyChildOf D u) ⊆ varsAt D u := by
        rw [hv_u]
        rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
        · exact Finset.subset_union_right
        · exact Finset.subset_union_left
      refine ⟨fun hm => hc.1 (hsub1 hm), fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact fun hm => hc.1 (hsub2 hm)
      · exact hc.2 z hz'
  | @type2Lo u s hu v lo hi hnd =>
      have hv_u := varsAt_step hwf hu
      rw [hnd] at hv_u
      have hsub : varsAt D lo ⊆ varsAt D u := by
        rw [hv_u]; exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
      exact ⟨fun hm => hc.1 (hsub hm), hc.2⟩
  | @type2Hi u s hu v lo hi hnd =>
      have hv_u := varsAt_step hwf hu
      rw [hnd] at hv_u
      have hsub : varsAt D hi ⊆ varsAt D u := by
        rw [hv_u]; exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
      exact ⟨fun hm => hc.1 (hsub hm), hc.2⟩
  | type3Heavy _ _ _ _ =>
      exact ⟨hc.2 _ List.mem_cons_self, fun z hz => hc.2 z (List.mem_cons_of_mem _ hz)⟩

/-- **`Lemma 4.2` Main Claim (`lemma4_2_no_var_repeat_along_FPath`):**
If `(u, s)` is reachable, `u` is a `.branch X lo hi` node, and `(u, s) →⁺ (v, s')` in `F`,
then `X ∉ varsAt D v` (yielding both acyclicity and the read-once property). -/
theorem lemma4_2_no_var_repeat_along_FPath {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {u : Nat} {s : List Nat} (hr : ReachableStackState D (u, s))
    {X : Fin n} {lo hi : Nat} (hnd : D.nodes.getD u .falseSink = .branch X lo hi)
    {st : FState} (hp : FPathPlus D (u, s) st) :
    X ∉ varsAt D st.1 ∧ ∀ z ∈ st.2, X ∉ varsAt D (heavyChildOf D z) := by
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hr.lt_len
  rw [hnd] at ha
  have hX_u : X ∈ varsAt D u := by
    rw [varsAt_step hwf hr.lt_len, hnd]; exact Finset.mem_insert_self _ _
  have hclean_stack : ∀ z ∈ s, X ∉ varsAt D (heavyChildOf D z) := by
    intro z hz
    obtain ⟨hz_lt, hz_conj, hu_z⟩ := validStack_mem_reachNodes_all hwf hnvf hr.valid_stack z hz
    rcases hndz : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨c₀, c₁⟩
    · rw [hndz] at hz_conj; cases hz_conj
    · rw [hndz] at hz_conj; cases hz_conj
    · rw [hndz] at hz_conj; cases hz_conj
    · obtain ⟨_, hv1, _, _, _, _, _, hdisj⟩ := lightHeavy_props hwf hnvf hz_lt hndz
      have hX_v1 : X ∈ varsAt D (lightChildOf D z) :=
        varsAt_subset_of_mem_reachNodes hwf (lt_trans hv1 hz_lt) hu_z hX_u
      exact Finset.disjoint_left.mp hdisj hX_v1
  have hstep1 : ∀ st₂ : FState, FStep D (u, s) st₂ → CleanState D X st₂ := by
    intro st₂ hstep
    cases hstep with
    | type1Light _ hnd1 => rw [hnd] at hnd1; cases hnd1
    | type2Lo _ hnd2 =>
        rw [hnd] at hnd2; cases hnd2
        exact ⟨ha.2.2.1, hclean_stack⟩
    | type2Hi _ hnd2 =>
        rw [hnd] at hnd2; cases hnd2
        exact ⟨ha.2.2.2, hclean_stack⟩
    | type3Heavy _ hnd3 _ _ => rw [hnd] at hnd3; cases hnd3
  induction hp with
  | single h => exact hstep1 _ h
  | tail _ h ih => exact cleanState_of_FStep hwf hnvf h ih

/-- **Unique Type 3 Outgoing Child (`BLRS13` §4.2, even with shared `1`-sinks):**
every no-op state `(u, s)` has at most one outgoing `FStep` child. -/
theorem fStep_deterministic_of_noop {n : Nat} {D : DecDNNF n}
    {st st₁ st₂ : FState}
    (h1 : FStep D st st₁) (h2 : FStep D st st₂)
    (hnonbranch : ∀ v lo hi, D.nodes.getD st.1 .falseSink ≠ .branch v lo hi) :
    st₁ = st₂ := by
  cases h1 with
  | type1Light _ hnd1 =>
      cases h2 with
      | type1Light _ _ => rfl
      | type2Lo _ hnd2 => rw [hnd1] at hnd2; cases hnd2
      | type2Hi _ hnd2 => rw [hnd1] at hnd2; cases hnd2
      | type3Heavy _ hnd2 _ _ => rw [hnd1] at hnd2; cases hnd2
  | type2Lo _ hnd1 => exact False.elim (hnonbranch _ _ _ hnd1)
  | type2Hi _ hnd1 => exact False.elim (hnonbranch _ _ _ hnd1)
  | type3Heavy _ hnd1 _ _ =>
      cases h2 with
      | type1Light _ hnd2 => rw [hnd1] at hnd2; cases hnd2
      | type2Lo _ hnd2 => rw [hnd1] at hnd2; cases hnd2
      | type2Hi _ hnd2 => rw [hnd1] at hnd2; cases hnd2
      | type3Heavy _ _ _ _ => rfl

/-! ## Section 4: No-Op Elimination & Emission as Deterministic `WellFormedOneNBP` -/

/-- Decidable check identifying no-op states of `F`: `.conj` nodes and `.trueSink` nodes with
non-empty pending light stack `s ≠ []`. -/
def isNoop {n : Nat} (D : DecDNNF n) (st : FState) : Bool :=
  if _ : st.1 < D.nodes.length then
    match D.nodes.getD st.1 .falseSink with
    | .conj _ _ => true
    | .trueSink => !st.2.isEmpty
    | _ => false
  else false

/-- Unique next state along the Section 4.2 no-op edge out of `st`, when `isNoop D st = true`. -/
def noopNext {n : Nat} (D : DecDNNF n) (st : FState) : FState :=
  match D.nodes.getD st.1 .falseSink with
  | .conj _ _ => (lightChildOf D st.1, st.1 :: st.2)
  | .trueSink =>
      match st.2 with
      | z :: s' => (heavyChildOf D z, s')
      | [] => st
  | _ => st

/-- Eliminate no-ops by contracting each state `st` along its unique chain of Type 1 / Type 3
edges, terminating via `stateRank D st`. -/
def resolveNoop {n : Nat} (D : DecDNNF n) : FState → FState
  | st =>
      if _h : isNoop D st = true ∧ stateRank D (noopNext D st) < stateRank D st then
        resolveNoop D (noopNext D st)
      else st
termination_by st => stateRank D st
decreasing_by exact _h.2

private theorem fPathPlus_trans {n : Nat} {D : DecDNNF n} {a b c : FState}
    (hab : FPathPlus D a b) (hbc : FPathPlus D b c) : FPathPlus D a c := by
  induction hbc with
  | single hs => exact FPathPlus.tail hab hs
  | tail _ hs ih => exact FPathPlus.tail ih hs

/-- A single `FStep` preserves `ReachableStackState`. -/
theorem reachableStackState_of_FStep {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {st₁ st₂ : FState} (hr : ReachableStackState D st₁) (hstep : FStep D st₁ st₂) :
    ReachableStackState D st₂ := by
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  cases hstep with
  | @type1Light u s hu c₀ c₁ hnd =>
      obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hu hnd
      have hv1_r : lightChildOf D u ∈ reachNodes D D.root :=
        reachNodes_subset_of_mem hwf hroot hr.mem_root (lightChildOf_mem_reachNodes hwf hnvf hu hnd)
      refine ⟨hv1_r, lt_trans hv1 hu, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hr.mem_root
        · exact hr.stack_root z hz'
      · exact ⟨hu, by rw [hnd]; rfl, mem_reachNodes_self hwf (lt_trans hv1 hu), hr.valid_stack⟩
  | @type2Lo u s hu v lo hi hnd =>
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
      rw [hnd] at ha
      have hlo_r : lo ∈ reachNodes D D.root := by
        refine reachNodes_subset_of_mem hwf hroot hr.mem_root ?_
        rw [reachNodes_step hwf hu, hnd]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (mem_reachNodes_self hwf (lt_trans ha.1 hu)))
      have hvs : ValidStack D lo s := by
        cases hs : s with
        | nil => trivial
        | cons z t =>
            have h1 := hr.valid_stack; rw [hs] at h1
            obtain ⟨hz_lt, hz_conj, hu_z, hvs_t⟩ := h1
            refine ⟨hz_lt, hz_conj, ?_, hvs_t⟩
            rcases hndz : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨a, b⟩
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz_lt hndz
              refine reachNodes_subset_of_mem hwf (lt_trans hv1 hz_lt) hu_z ?_
              rw [reachNodes_step hwf hu, hnd]
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (mem_reachNodes_self hwf (lt_trans ha.1 hu)))
      exact ⟨hlo_r, lt_trans ha.1 hu, hr.stack_root, hvs⟩
  | @type2Hi u s hu v lo hi hnd =>
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
      rw [hnd] at ha
      have hhi_r : hi ∈ reachNodes D D.root := by
        refine reachNodes_subset_of_mem hwf hroot hr.mem_root ?_
        rw [reachNodes_step hwf hu, hnd]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (mem_reachNodes_self hwf (lt_trans ha.2.1 hu)))
      have hvs : ValidStack D hi s := by
        cases hs : s with
        | nil => trivial
        | cons z t =>
            have h1 := hr.valid_stack; rw [hs] at h1
            obtain ⟨hz_lt, hz_conj, hu_z, hvs_t⟩ := h1
            refine ⟨hz_lt, hz_conj, ?_, hvs_t⟩
            rcases hndz : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨a, b⟩
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · rw [hndz] at hz_conj; cases hz_conj
            · obtain ⟨_, hv1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz_lt hndz
              refine reachNodes_subset_of_mem hwf (lt_trans hv1 hz_lt) hu_z ?_
              rw [reachNodes_step hwf hu, hnd]
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (mem_reachNodes_self hwf (lt_trans ha.2.1 hu)))
      exact ⟨hhi_r, lt_trans ha.2.1 hu, hr.stack_root, hvs⟩
  | @type3Heavy w z s' hw _ hz hconj =>
      rcases hndz : D.nodes.getD z .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨c₀, c₁⟩
      · rw [hndz] at hconj; cases hconj
      · rw [hndz] at hconj; cases hconj
      · rw [hndz] at hconj; cases hconj
      · obtain ⟨_, _, hv2, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz hndz
        have hz_r : z ∈ reachNodes D D.root := hr.stack_root z List.mem_cons_self
        have hv2_r : heavyChildOf D z ∈ reachNodes D D.root :=
          reachNodes_subset_of_mem hwf hroot hz_r (heavyChildOf_mem_reachNodes hwf hnvf hz hndz)
        have hvs : ValidStack D (heavyChildOf D z) s' := by
          have hvs_z := hr.valid_stack.2.2.2
          cases hs' : s' with
          | nil => trivial
          | cons z' t' =>
              rw [hs'] at hvs_z
              obtain ⟨hz'_lt, hz'_conj, hz_z', hvs_t'⟩ := hvs_z
              refine ⟨hz'_lt, hz'_conj, ?_, hvs_t'⟩
              rcases hndz' : D.nodes.getD z' .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨a, b⟩
              · rw [hndz'] at hz'_conj; cases hz'_conj
              · rw [hndz'] at hz'_conj; cases hz'_conj
              · rw [hndz'] at hz'_conj; cases hz'_conj
              · obtain ⟨_, hz'v1, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hz'_lt hndz'
                exact reachNodes_subset_of_mem hwf (lt_trans hz'v1 hz'_lt) hz_z'
                  (heavyChildOf_mem_reachNodes hwf hnvf hz hndz)
        exact ⟨hv2_r, lt_trans hv2 hz, fun y hy => hr.stack_root y (List.mem_cons_of_mem z hy), hvs⟩

/-- Whenever `ReachableStackState D st` and `isNoop D st = true`, `(st, noopNext D st)` is an
`FStep` edge and `resolveNoop D st = resolveNoop D (noopNext D st)`. -/
theorem resolveNoop_step_of_isNoop {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {st : FState} (hr : ReachableStackState D st) (hn : isNoop D st = true) :
    FStep D st (noopNext D st) ∧
    stateRank D (noopNext D st) < stateRank D st ∧
    resolveNoop D st = resolveNoop D (noopNext D st) := by
  have hstep : FStep D st (noopNext D st) := by
    dsimp only [isNoop] at hn
    simp only [hr.lt_len, ↓reduceDIte] at hn
    rcases st with ⟨u, s⟩
    rcases hnd : D.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨c₀, c₁⟩
    · rw [hnd] at hn; cases hn
    · rw [hnd] at hn
      cases s with
      | nil => simp at hn
      | cons z s' =>
          have hvs := hr.valid_stack
          dsimp only [noopNext]
          rw [hnd]
          exact FStep.type3Heavy hr.lt_len hnd hvs.1 hvs.2.1
    · rw [hnd] at hn; cases hn
    · dsimp only [noopNext]
      rw [hnd]
      exact FStep.type1Light hr.lt_len hnd
  have hlt := stateRank_lt_of_FStep hwf hnvf hstep
  have heq : resolveNoop D st = resolveNoop D (noopNext D st) := by
    conv_lhs => unfold resolveNoop; dsimp only
    split_ifs with hc
    · rfl
    · exact False.elim (hc ⟨hn, hlt⟩)
  exact ⟨hstep, hlt, heq⟩

private theorem noopNext_mem_stacksAt {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {st : FState} (hr : ReachableStackState D st) (hn : isNoop D st = true)
    (hs : st.2 ∈ stacksAt D st.1)
    {st' : FState} (hr_next : ReachableStackState D st') (hnext : st' = noopNext D st) :
    st'.2 ∈ stacksAt D st'.1 := by
  subst hnext
  obtain ⟨P, hP⟩ := (mem_stacksAt_iff_path hwf hnvf hr.lt_len st.2).mp hs
  rw [mem_stacksAt_iff_path hwf hnvf hr_next.lt_len]
  dsimp only [isNoop] at hn
  simp only [hr.lt_len, ↓reduceDIte] at hn
  rcases st with ⟨u, s⟩
  rcases hnd : D.nodes.getD u .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨c₀, c₁⟩
  · rw [hnd] at hn; cases hn
  · rw [hnd] at hn
    cases s with
    | nil => simp at hn
    | cons z s' =>
        dsimp only [noopNext]; rw [hnd]
        obtain ⟨hz', c₀, c₁, hndz, Pz, hPz⟩ := path_pop_last_light P hP
        exact ⟨DecDNNFPath.conjHeavy Pz hz' c₀ c₁ hndz, by
          simpa [DecDNNFPath.lightStack] using hPz⟩
  · rw [hnd] at hn; cases hn
  · dsimp only [noopNext]; rw [hnd]
    exact ⟨DecDNNFPath.conjLight P hr.lt_len c₀ c₁ hnd, by simp [DecDNNFPath.lightStack, hP]⟩

/-- Full specification of `resolveNoop`: lands on a non-no-op `ReachableStackState`, preserves
`stacksAt` membership, and defines either `st = target` or `FPathPlus D st target`. -/
theorem resolveNoop_spec {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true) :
    ∀ (rk : Nat) (st : FState), stateRank D st = rk →
      ReachableStackState D st → st.2 ∈ stacksAt D st.1 →
      let res := resolveNoop D st
      ReachableStackState D res ∧
      isNoop D res = false ∧
      res.2 ∈ stacksAt D res.1 ∧
      (st = res ∨ FPathPlus D st res) := by
  intro rk
  induction rk using Nat.strongRecOn with
  | ind rk ih =>
      intro st hrk hr hs_mem
      by_cases hn : isNoop D st = true
      · obtain ⟨hstep, hlt, heq⟩ := resolveNoop_step_of_isNoop hwf hnvf hr hn
        have hr_next := reachableStackState_of_FStep hwf hnvf hr hstep
        have hs_next : (noopNext D st).2 ∈ stacksAt D (noopNext D st).1 :=
          noopNext_mem_stacksAt hwf hnvf hr hn hs_mem hr_next rfl
        have hsub := ih (stateRank D (noopNext D st)) (hrk ▸ hlt) (noopNext D st) rfl hr_next hs_next
        dsimp only at hsub ⊢
        rw [heq]
        refine ⟨hsub.1, hsub.2.1, hsub.2.2.1, Or.inr ?_⟩
        rcases hsub.2.2.2 with heq2 | hp2
        · rw [← heq2]; exact FPathPlus.single hstep
        · exact fPathPlus_trans (FPathPlus.single hstep) hp2
      · have hnf : isNoop D st = false := Bool.eq_false_of_not_eq_true hn
        have hres : resolveNoop D st = st := by
          conv_lhs => unfold resolveNoop; dsimp only
          split_ifs with hc
          · exact False.elim (hn hc.1)
          · rfl
        rw [hres]
        exact ⟨hr, hnf, hs_mem, Or.inl rfl⟩

/-- Flat list of all Section 4.2 states `(u, s)` with `s ∈ S(u)`. -/
def noopStates {n : Nat} (D : DecDNNF n) : List FState :=
  (List.range D.nodes.length).flatMap fun u =>
    (stacksAt D u).map fun s => (u, s)

/-- `noopStates D` is duplicate-free (`Nodup`). -/
theorem noopStates_nodup {n : Nat} (D : DecDNNF n) : (noopStates D).Nodup := by
  dsimp only [noopStates]
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (stacksAt_nodup D u).map (fun s₁ s₂ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne ?_
  intro u₁ _ u₂ _ hne st h1 h2
  obtain ⟨s₁, _, h1'⟩ := List.mem_map.mp h1
  obtain ⟨s₂, _, h2'⟩ := List.mem_map.mp h2
  exact hne (congrArg Prod.fst (h1'.trans h2'.symm))

/-- Membership characterization for `noopStates D`: `(u, s) ∈ noopStates D ↔ u < D.nodes.length ∧ s ∈ stacksAt D u`. -/
theorem mem_noopStates_iff {n : Nat} (D : DecDNNF n) (st : FState) :
    st ∈ noopStates D ↔ st.1 < D.nodes.length ∧ st.2 ∈ stacksAt D st.1 := by
  simp only [noopStates, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨u, hu, s, hs, rfl⟩; exact ⟨hu, hs⟩
  · rintro ⟨hu, hs⟩; exact ⟨st.1, hu, st.2, hs, Prod.ext rfl rfl⟩

/-- Insertion helper sorting `FState`s in ascending order of `stateRank D`. -/
def insertByRank {n : Nat} (D : DecDNNF n) (x : FState) : List FState → List FState
  | [] => [x]
  | y :: ys => if stateRank D x ≤ stateRank D y then x :: y :: ys else y :: insertByRank D x ys

/-- Sort a list of `FState`s in ascending order of `stateRank D`. -/
def sortByRank {n : Nat} (D : DecDNNF n) : List FState → List FState
  | [] => []
  | x :: xs => insertByRank D x (sortByRank D xs)

private theorem mem_insertByRank {n : Nat} (D : DecDNNF n) (x y : FState) (ys : List FState) :
    y ∈ insertByRank D x ys ↔ y = x ∨ y ∈ ys := by
  induction ys with
  | nil => simp [insertByRank]
  | cons z zs ih =>
      dsimp only [insertByRank]
      split_ifs
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        tauto

private theorem pairwise_insertByRank {n : Nat} (D : DecDNNF n) (x : FState) (ys : List FState)
    (hpw : ys.Pairwise (fun a b => stateRank D a ≤ stateRank D b)) :
    (insertByRank D x ys).Pairwise (fun a b => stateRank D a ≤ stateRank D b) := by
  induction ys with
  | nil => exact List.pairwise_singleton _ _
  | cons z zs ih =>
      dsimp only [insertByRank]
      obtain ⟨hz_zs, hp_zs⟩ := List.pairwise_cons.mp hpw
      split_ifs with hle
      · rw [List.pairwise_cons]
        exact ⟨fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hle
          · exact le_trans hle (hz_zs w hw'), hpw⟩
      · rw [List.pairwise_cons]
        refine ⟨fun w hw => ?_, ih hp_zs⟩
        rw [mem_insertByRank] at hw
        rcases hw with rfl | hw'
        · omega
        · exact hz_zs w hw'

private theorem nodup_insertByRank {n : Nat} (D : DecDNNF n) (x : FState) (ys : List FState)
    (hnd : ys.Nodup) (hx : x ∉ ys) : (insertByRank D x ys).Nodup := by
  induction ys with
  | nil => exact List.nodup_singleton x
  | cons z zs ih =>
      dsimp only [insertByRank]
      obtain ⟨hz_zs, hnd_zs⟩ := List.nodup_cons.mp hnd
      have hxz : x ≠ z := fun h => hx (h ▸ List.mem_cons_self)
      have hxzs : x ∉ zs := fun h => hx (List.mem_cons_of_mem z h)
      split_ifs
      · exact List.nodup_cons.mpr ⟨hx, hnd⟩
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd_zs hxzs⟩
        rw [mem_insertByRank] at hm
        rcases hm with rfl | hm'
        · exact hxz rfl
        · exact hz_zs hm'

/-- Topologically sorted list of non-no-op states of `F` (`stateRank`-ascending). -/
def nonNoopStatesSorted {n : Nat} (D : DecDNNF n) : List FState :=
  sortByRank D ((noopStates D).filter fun st => !(isNoop D st))

/-- Membership characterization for `nonNoopStatesSorted D`. -/
theorem mem_nonNoopStatesSorted_iff {n : Nat} (D : DecDNNF n) (st : FState) :
    st ∈ nonNoopStatesSorted D ↔
      st.1 < D.nodes.length ∧ st.2 ∈ stacksAt D st.1 ∧ isNoop D st = false := by
  have hmem_sort : ∀ (xs : List FState) (y : FState), y ∈ sortByRank D xs ↔ y ∈ xs := by
    intro xs y
    induction xs with
    | nil => simp [sortByRank]
    | cons z zs ih =>
        dsimp only [sortByRank]
        rw [mem_insertByRank, List.mem_cons, ih]
  dsimp only [nonNoopStatesSorted]
  rw [hmem_sort, List.mem_filter, mem_noopStates_iff]
  simp only [Bool.not_eq_true', and_assoc]

/-- `nonNoopStatesSorted D` is `Nodup` and sorted by `stateRank D`. -/
theorem nonNoopStatesSorted_props {n : Nat} (D : DecDNNF n) :
    (nonNoopStatesSorted D).Nodup ∧
    (nonNoopStatesSorted D).Pairwise (fun a b => stateRank D a ≤ stateRank D b) ∧
    (nonNoopStatesSorted D).length ≤ (noopStates D).length := by
  have hmem_sort : ∀ (xs : List FState) (y : FState), y ∈ sortByRank D xs ↔ y ∈ xs := by
    intro xs y
    induction xs with
    | nil => simp [sortByRank]
    | cons z zs ih =>
        dsimp only [sortByRank]
        rw [mem_insertByRank, List.mem_cons, ih]
  have hlen_ins : ∀ (x : FState) (ys : List FState),
      (insertByRank D x ys).length = ys.length + 1 := by
    intro x ys; induction ys with
    | nil => rfl
    | cons z zs ih =>
        dsimp only [insertByRank]; split_ifs <;> simp [ih]
  have hlen_sort : ∀ (xs : List FState), (sortByRank D xs).length = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons z zs ih => dsimp only [sortByRank]; rw [hlen_ins, ih]; rfl
  have hsort : ∀ (xs : List FState), xs.Nodup →
      (sortByRank D xs).Nodup ∧
      (sortByRank D xs).Pairwise (fun a b => stateRank D a ≤ stateRank D b) := by
    intro xs hnd
    induction xs with
    | nil => exact ⟨List.nodup_nil, List.Pairwise.nil⟩
    | cons z zs ih =>
        obtain ⟨hz_zs, hnd_zs⟩ := List.nodup_cons.mp hnd
        obtain ⟨h1, h2⟩ := ih hnd_zs
        exact ⟨nodup_insertByRank D z _ h1 (fun hm => hz_zs ((hmem_sort zs z).mp hm)),
          pairwise_insertByRank D z _ h2⟩
  obtain ⟨h1, h2⟩ := hsort _ ((noopStates_nodup D).filter _)
  refine ⟨h1, h2, ?_⟩
  dsimp only [nonNoopStatesSorted]
  rw [hlen_sort]
  exact List.length_filter_le _ _

/-- Index of state `st` inside `nonNoopStatesSorted D`. -/
def stateIdx {n : Nat} (D : DecDNNF n) (st : FState) : Nat :=
  (nonNoopStatesSorted D).idxOf st

private theorem idxOf_lt_of_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α}
    (hx : x ∈ xs) : xs.idxOf x < xs.length :=
  List.idxOf_lt_length_iff.mpr hx

private theorem getD_of_idxOf {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x d : α}
    (hx : x ∈ xs) : xs.getD (xs.idxOf x) d = x := by
  have hlt := idxOf_lt_of_mem hx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_idxOf hlt

private theorem idxOf_getElem_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, xs.Nodup → ∀ {i : Nat} (hi : i < xs.length), xs.idxOf (xs[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: xs, hnd, 0, _ => by simp [List.idxOf_cons_self]
  | a :: xs, hnd, i + 1, hi => by
      obtain ⟨ha, hnd_xs⟩ := List.nodup_cons.mp hnd
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hne : (a == xs[i]'hi') = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        exact ha (heq ▸ List.getElem_mem hi')
      simpa [List.idxOf_cons, hne] using idxOf_getElem_of_nodup hnd_xs hi'

private theorem idxOf_lt_of_rank_lt {n : Nat} {D : DecDNNF n} {a b : FState}
    (ha : a ∈ nonNoopStatesSorted D) (hb : b ∈ nonNoopStatesSorted D)
    (hlt : stateRank D a < stateRank D b) :
    stateIdx D a < stateIdx D b := by
  have hpw := (nonNoopStatesSorted_props D).2.1
  let L := nonNoopStatesSorted D
  let i := L.idxOf a
  let j := L.idxOf b
  have hi : i < L.length := idxOf_lt_of_mem ha
  have hj : j < L.length := idxOf_lt_of_mem hb
  have hai : L[i] = a := List.getElem_idxOf hi
  have hbj : L[j] = b := List.getElem_idxOf hj
  by_contra hge
  have hji : j ≤ i := Nat.le_of_not_lt hge
  rcases Nat.lt_or_eq_of_le hji with hjlt | hjeq
  · have hle := (List.pairwise_iff_getElem.mp hpw) j i hj hi hjlt
    rw [hbj, hai] at hle
    omega
  · have heq : a = b := by simp only [hjeq] at hbj; exact hai.symm.trans hbj
    subst heq
    exact Nat.lt_irrefl _ hlt

/-- Translate a non-no-op `FState` `(u, s)` into a deterministic `OneNBPNode n`, wiring branch
children through `resolveNoop` to their indices in `nonNoopStatesSorted D`. -/
def compileStateToOneNBPNode {n : Nat} (D : DecDNNF n) (st : FState) : OneNBPNode n :=
  match D.nodes.getD st.1 .falseSink with
  | .falseSink => .falseSink
  | .trueSink => .trueSink
  | .branch v lo hi =>
      .branch v (stateIdx D (resolveNoop D (lo, st.2))) (stateIdx D (resolveNoop D (hi, st.2)))
  | .conj _ _ => .falseSink

/-- Exact BLRS13 Section 4.2 compression of a normalized `DecDNNF n` into a deterministic
read-once branching program (`OneNBP n` with `isDet = true`). -/
def compileDecDNNFToOneNBP {n : Nat} (D : DecDNNF n) : OneNBP n where
  nodes := (nonNoopStatesSorted D).map (compileStateToOneNBPNode D)
  root := stateIdx D (resolveNoop D (D.root, []))

/-- `compileDecDNNFToOneNBP D` is strictly deterministic (`OneNBP.isDet = true`). -/
theorem compileDecDNNFToOneNBP_isDet {n : Nat} (D : DecDNNF n) :
    (compileDecDNNFToOneNBP D).isDet = true := by
  simp only [compileDecDNNFToOneNBP, OneNBP.isDet, List.all_map, List.all_eq_true]
  intro st _
  dsimp only [Function.comp_apply, compileStateToOneNBPNode]
  cases D.nodes.getD st.1 .falseSink <;> rfl

/-- Node-count upper bound: `(compileDecDNNFToOneNBP D).size ≤ (noopStates D).length`. -/
theorem compileDecDNNFToOneNBP_size_le_noopStates {n : Nat} (D : DecDNNF n) :
    (compileDecDNNFToOneNBP D).size ≤ (noopStates D).length := by
  dsimp only [OneNBP.size, compileDecDNNFToOneNBP]
  rw [List.length_map]
  exact (nonNoopStatesSorted_props D).2.2

private theorem oneNBPQueriedRun_length {n : Nat} (prev : List (List (Fin n)))
    (ns : List (OneNBPNode n)) :
    (oneNBPQueriedRun prev ns).length = prev.length + ns.length := by
  induction ns generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [oneNBPQueriedRun]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem oneNBPQueriedRun_getElem?_prefix {n : Nat} (prev : List (List (Fin n)))
    (ns : List (OneNBPNode n)) {i : Nat} (hi : i < prev.length) :
    let res := oneNBPQueriedRun prev ns
    res[i]? = prev[i]? := by
  induction ns generalizing prev with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (prev ++ [oneNBPNodeVars prev nd]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [oneNBPQueriedRun] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem oneNBPQueriedRun_append {n : Nat} (prev : List (List (Fin n)))
    (ns₁ ns₂ : List (OneNBPNode n)) :
    oneNBPQueriedRun prev (ns₁ ++ ns₂) = oneNBPQueriedRun (oneNBPQueriedRun prev ns₁) ns₂ := by
  induction ns₁ generalizing prev with
  | nil => rfl
  | cons nd ns ih => exact ih _

private theorem oneNBPQueriedRun_getD_step_aux {n : Nat} (nodes : List (OneNBPNode n))
    {i : Nat} (hi : i < nodes.length) :
    (oneNBPQueriedRun [] nodes).getD i [] =
      oneNBPNodeVars (oneNBPQueriedRun [] (nodes.take i)) (nodes.getD i .falseSink) ∧
    (oneNBPQueriedRun [] (nodes.take i)).length = i ∧
    ∀ j, j < i → (oneNBPQueriedRun [] (nodes.take i)).getD j [] =
      (oneNBPQueriedRun [] nodes).getD j [] := by
  have hsplit : nodes = nodes.take i ++ (nodes.getD i .falseSink :: nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i nodes).symm
    have hdrop : nodes.drop i = nodes[i] :: nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : nodes.getD i .falseSink = nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  have htake_len : (nodes.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hpre_len : (oneNBPQueriedRun [] (nodes.take i)).length = i := by
    rw [oneNBPQueriedRun_length, List.length_nil, Nat.zero_add, htake_len]
  refine ⟨?_, hpre_len, fun j hj => ?_⟩
  · conv_lhs => rw [hsplit]
    rw [oneNBPQueriedRun_append, show oneNBPQueriedRun (oneNBPQueriedRun [] (nodes.take i))
        (nodes.getD i .falseSink :: nodes.drop (i + 1)) =
      oneNBPQueriedRun (oneNBPQueriedRun [] (nodes.take i) ++
        [oneNBPNodeVars (oneNBPQueriedRun [] (nodes.take i)) (nodes.getD i .falseSink)])
        (nodes.drop (i + 1)) from rfl]
    rw [List.getD_eq_getElem?_getD]
    rw [oneNBPQueriedRun_getElem?_prefix _ (nodes.drop (i + 1))
      (by rw [List.length_append, List.length_singleton, hpre_len]; exact Nat.lt_succ_self i),
      List.getElem?_append_right (Nat.le_of_eq hpre_len), hpre_len, Nat.sub_self,
      List.getElem?_cons_zero]
    rfl
  · conv_rhs => rw [hsplit]
    rw [oneNBPQueriedRun_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [oneNBPQueriedRun_getElem?_prefix _ (nodes.getD i .falseSink :: nodes.drop (i + 1))
      (hpre_len.symm ▸ hj)]

/-- Every variable collected in `oneNBPQueriedRun` at compiled node `i` is the branch variable
of some non-no-op state `st'` strictly reachable in `FPathPlus` from `st = nonNoopStatesSorted[i]`. -/
theorem compileDecDNNFToOneNBP_queried_reach {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true) :
    let N := compileDecDNNFToOneNBP D
    ∀ i : Nat, i < N.nodes.length →
      ∀ x ∈ (oneNBPQueriedRun [] N.nodes).getD i [],
        let st := (nonNoopStatesSorted D).getD i (0, [])
        ∃ st' : FState, st' ∈ nonNoopStatesSorted D ∧
          (st = st' ∨ FPathPlus D st st') ∧
          ∃ lo' hi' : Nat, D.nodes.getD st'.1 .falseSink = .branch x lo' hi' := by
  intro N i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi x hx st
      have hiL : i < (nonNoopStatesSorted D).length := by
        simpa [N, compileDecDNNFToOneNBP, List.length_map] using hi
      have hst_mem : st ∈ nonNoopStatesSorted D := by
        dsimp only [st]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
        exact List.getElem_mem hiL
      have hst_props := (mem_nonNoopStatesSorted_iff D st).mp hst_mem
      have hr_st := reachableStackState_of_mem_stacksAt hwf hnvf hst_props.1 hst_props.2.1
      have hgetN : N.nodes.getD i .falseSink = compileStateToOneNBPNode D st := by
        simp only [N, compileDecDNNFToOneNBP, st, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hiL]
        rfl
      have hstep_q : (oneNBPQueriedRun [] N.nodes).getD i [] =
          oneNBPNodeVars (oneNBPQueriedRun [] (N.nodes.take i)) (N.nodes.getD i .falseSink) :=
        (oneNBPQueriedRun_getD_step_aux N.nodes hi).1
      have hpre_get : ∀ j < i, (oneNBPQueriedRun [] (N.nodes.take i)).getD j [] =
          (oneNBPQueriedRun [] N.nodes).getD j [] :=
        (oneNBPQueriedRun_getD_step_aux N.nodes hi).2.2
      rw [hstep_q, hgetN] at hx
      dsimp only [compileStateToOneNBPNode] at hx
      rcases hnd : D.nodes.getD st.1 .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
      · rw [hnd] at hx; cases hx
      · rw [hnd] at hx; cases hx
      · rw [hnd] at hx
        dsimp only [oneNBPNodeVars] at hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨st, hst_mem, Or.inl rfl, lo, hi_c, hnd⟩
        · have hlo_step : FStep D st (lo, st.2) := FStep.type2Lo hr_st.lt_len hnd
          have hhi_step : FStep D st (hi_c, st.2) := FStep.type2Hi hr_st.lt_len hnd
          have hr_lo := reachableStackState_of_FStep hwf hnvf hr_st hlo_step
          have hr_hi := reachableStackState_of_FStep hwf hnvf hr_st hhi_step
          have hs_lo : (lo, st.2).2 ∈ stacksAt D (lo, st.2).1 := by
            obtain ⟨P, hP⟩ := (mem_stacksAt_iff_path hwf hnvf hr_st.lt_len st.2).mp hst_props.2.1
            rw [mem_stacksAt_iff_path hwf hnvf hr_lo.lt_len]
            exact ⟨DecDNNFPath.branchLo P hr_st.lt_len v lo hi_c hnd, by
              simpa [DecDNNFPath.lightStack] using hP⟩
          have hs_hi : (hi_c, st.2).2 ∈ stacksAt D (hi_c, st.2).1 := by
            obtain ⟨P, hP⟩ := (mem_stacksAt_iff_path hwf hnvf hr_st.lt_len st.2).mp hst_props.2.1
            rw [mem_stacksAt_iff_path hwf hnvf hr_hi.lt_len]
            exact ⟨DecDNNFPath.branchHi P hr_st.lt_len v lo hi_c hnd, by
              simpa [DecDNNFPath.lightStack] using hP⟩
          have hres_lo := resolveNoop_spec hwf hnvf (stateRank D (lo, st.2)) (lo, st.2) rfl hr_lo hs_lo
          have hres_hi := resolveNoop_spec hwf hnvf (stateRank D (hi_c, st.2)) (hi_c, st.2) rfl hr_hi hs_hi
          let stLo := resolveNoop D (lo, st.2)
          let stHi := resolveNoop D (hi_c, st.2)
          have hmem_lo : stLo ∈ nonNoopStatesSorted D :=
            (mem_nonNoopStatesSorted_iff D stLo).mpr ⟨hres_lo.1.lt_len, hres_lo.2.2.1, hres_lo.2.1⟩
          have hmem_hi : stHi ∈ nonNoopStatesSorted D :=
            (mem_nonNoopStatesSorted_iff D stHi).mpr ⟨hres_hi.1.lt_len, hres_hi.2.2.1, hres_hi.2.1⟩
          have hrank_lo : stateRank D stLo < stateRank D st := by
            have hstep_rk := stateRank_lt_of_FStep hwf hnvf hlo_step
            rcases hres_lo.2.2.2 with heq | hp
            · dsimp only [stLo]; rw [← heq]; exact hstep_rk
            · exact lt_trans (stateRank_lt_of_FPathPlus hwf hnvf hp) hstep_rk
          have hrank_hi : stateRank D stHi < stateRank D st := by
            have hstep_rk := stateRank_lt_of_FStep hwf hnvf hhi_step
            rcases hres_hi.2.2.2 with heq | hp
            · dsimp only [stHi]; rw [← heq]; exact hstep_rk
            · exact lt_trans (stateRank_lt_of_FPathPlus hwf hnvf hp) hstep_rk
          have hidx_lo : stateIdx D stLo < i := by
            have hst_idx : stateIdx D st = i := by
              dsimp only [stateIdx, st]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
              exact idxOf_getElem_of_nodup (nonNoopStatesSorted_props D).1 hiL
            rw [← hst_idx]
            exact idxOf_lt_of_rank_lt hmem_lo hst_mem hrank_lo
          have hidx_hi : stateIdx D stHi < i := by
            have hst_idx : stateIdx D st = i := by
              dsimp only [stateIdx, st]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
              exact idxOf_getElem_of_nodup (nonNoopStatesSorted_props D).1 hiL
            rw [← hst_idx]
            exact idxOf_lt_of_rank_lt hmem_hi hst_mem hrank_hi
          have lift_path : ∀ {a b : FState}, FPathPlus D st a → (a = b ∨ FPathPlus D a b) →
              FPathPlus D st b := by
            intro a b ha hab
            rcases hab with rfl | hb
            · exact ha
            · induction hb with
              | single hs => exact FPathPlus.tail ha hs
              | tail _ hs ihp => exact FPathPlus.tail ihp hs
          have hpath_lo : FPathPlus D st stLo :=
            lift_path (FPathPlus.single hlo_step) hres_lo.2.2.2
          have hpath_hi : FPathPlus D st stHi :=
            lift_path (FPathPlus.single hhi_step) hres_hi.2.2.2
          rcases List.mem_append.mp hmem with hxl | hxh
          · rw [hpre_get (stateIdx D stLo) hidx_lo] at hxl
            obtain ⟨st', hst', hp', lo', hi', hnd'⟩ :=
              ih (stateIdx D stLo) hidx_lo (lt_trans hidx_lo hi) x hxl
            have hget_lo : (nonNoopStatesSorted D).getD (stateIdx D stLo) (0, []) = stLo :=
              getD_of_idxOf hmem_lo
            rw [hget_lo] at hp'
            have hp_full : FPathPlus D st st' := by
              rcases hp' with rfl | hp''
              · exact hpath_lo
              · exact lift_path hpath_lo (Or.inr hp'')
            exact ⟨st', hst', Or.inr hp_full, lo', hi', hnd'⟩
          · rw [hpre_get (stateIdx D stHi) hidx_hi] at hxh
            obtain ⟨st', hst', hp', lo', hi', hnd'⟩ :=
              ih (stateIdx D stHi) hidx_hi (lt_trans hidx_hi hi) x hxh
            have hget_hi : (nonNoopStatesSorted D).getD (stateIdx D stHi) (0, []) = stHi :=
              getD_of_idxOf hmem_hi
            rw [hget_hi] at hp'
            have hp_full : FPathPlus D st st' := by
              rcases hp' with rfl | hp''
              · exact hpath_hi
              · exact lift_path hpath_hi (Or.inr hp'')
            exact ⟨st', hst', Or.inr hp_full, lo', hi', hnd'⟩
      · have hn_true : isNoop D st = true := by
          dsimp only [isNoop]
          simp only [hr_st.lt_len, ↓reduceDIte]
          rw [hnd]
        rw [hst_props.2.2] at hn_true
        cases hn_true

/-- **`Lemma 4.2` Main Theorem (`compileDecDNNFToOneNBP_wellFormed`):**
For any normalized `DecDNNF` (`WellFormedDecDNNF D = true`, `NoVarFreeConjChild D = true`),
`compileDecDNNFToOneNBP D` is a deterministic `WellFormedOneNBP` (`isDet = true`). -/
theorem compileDecDNNFToOneNBP_wellFormed {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true) :
    WellFormedOneNBP (compileDecDNNFToOneNBP D) = true ∧
    (compileDecDNNFToOneNBP D).isDet = true := by
  let N := compileDecDNNFToOneNBP D
  refine ⟨?_, compileDecDNNFToOneNBP_isDet D⟩
  rw [wellFormedOneNBP_iff]
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  have hr_root : ReachableStackState D (D.root, []) := by
    simpa [DecDNNFPath.lightStack] using reachableStackState_of_path hwf hnvf (DecDNNFPath.start D.root)
  have hs_root : ([] : List Nat) ∈ stacksAt D D.root :=
    (mem_stacksAt_iff_path hwf hnvf hroot []).mpr
      ⟨DecDNNFPath.start D.root, by simp [DecDNNFPath.lightStack]⟩
  have hres_root := resolveNoop_spec hwf hnvf (stateRank D (D.root, [])) (D.root, []) rfl
    hr_root hs_root
  have hmem_root : resolveNoop D (D.root, []) ∈ nonNoopStatesSorted D :=
    (mem_nonNoopStatesSorted_iff D _).mpr
      ⟨hres_root.1.lt_len, hres_root.2.2.1, hres_root.2.1⟩
  have hlen_N : N.nodes.length = (nonNoopStatesSorted D).length := List.length_map _
  refine ⟨by simpa [N, compileDecDNNFToOneNBP, hlen_N, stateIdx] using idxOf_lt_of_mem hmem_root,
    fun i hi => ?_⟩
  have hiL : i < (nonNoopStatesSorted D).length := hlen_N ▸ hi
  let st := (nonNoopStatesSorted D).getD i (0, [])
  have hst_mem : st ∈ nonNoopStatesSorted D := by
    dsimp only [st]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
    exact List.getElem_mem hiL
  have hst_props := (mem_nonNoopStatesSorted_iff D st).mp hst_mem
  have hr_st := reachableStackState_of_mem_stacksAt hwf hnvf hst_props.1 hst_props.2.1
  have hgetN : N.nodes.getD i .falseSink = compileStateToOneNBPNode D st := by
    simp only [N, compileDecDNNFToOneNBP, st, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hiL]
    rfl
  rw [hgetN]
  dsimp only [compileStateToOneNBPNode]
  rcases hnd : D.nodes.getD st.1 .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
  · trivial
  · trivial
  · have hlo_step : FStep D st (lo, st.2) := FStep.type2Lo hr_st.lt_len hnd
    have hhi_step : FStep D st (hi_c, st.2) := FStep.type2Hi hr_st.lt_len hnd
    have hr_lo := reachableStackState_of_FStep hwf hnvf hr_st hlo_step
    have hr_hi := reachableStackState_of_FStep hwf hnvf hr_st hhi_step
    have hs_lo : (lo, st.2).2 ∈ stacksAt D (lo, st.2).1 := by
      obtain ⟨P, hP⟩ := (mem_stacksAt_iff_path hwf hnvf hr_st.lt_len st.2).mp hst_props.2.1
      rw [mem_stacksAt_iff_path hwf hnvf hr_lo.lt_len]
      exact ⟨DecDNNFPath.branchLo P hr_st.lt_len v lo hi_c hnd, by
        simpa [DecDNNFPath.lightStack] using hP⟩
    have hs_hi : (hi_c, st.2).2 ∈ stacksAt D (hi_c, st.2).1 := by
      obtain ⟨P, hP⟩ := (mem_stacksAt_iff_path hwf hnvf hr_st.lt_len st.2).mp hst_props.2.1
      rw [mem_stacksAt_iff_path hwf hnvf hr_hi.lt_len]
      exact ⟨DecDNNFPath.branchHi P hr_st.lt_len v lo hi_c hnd, by
        simpa [DecDNNFPath.lightStack] using hP⟩
    have hres_lo := resolveNoop_spec hwf hnvf (stateRank D (lo, st.2)) (lo, st.2) rfl hr_lo hs_lo
    have hres_hi := resolveNoop_spec hwf hnvf (stateRank D (hi_c, st.2)) (hi_c, st.2) rfl hr_hi hs_hi
    let stLo := resolveNoop D (lo, st.2)
    let stHi := resolveNoop D (hi_c, st.2)
    have hmem_lo : stLo ∈ nonNoopStatesSorted D :=
      (mem_nonNoopStatesSorted_iff D stLo).mpr ⟨hres_lo.1.lt_len, hres_lo.2.2.1, hres_lo.2.1⟩
    have hmem_hi : stHi ∈ nonNoopStatesSorted D :=
      (mem_nonNoopStatesSorted_iff D stHi).mpr ⟨hres_hi.1.lt_len, hres_hi.2.2.1, hres_hi.2.1⟩
    have hrank_lo : stateRank D stLo < stateRank D st := by
      have hstep_rk := stateRank_lt_of_FStep hwf hnvf hlo_step
      rcases hres_lo.2.2.2 with heq | hp
      · dsimp only [stLo]; rw [← heq]; exact hstep_rk
      · exact lt_trans (stateRank_lt_of_FPathPlus hwf hnvf hp) hstep_rk
    have hrank_hi : stateRank D stHi < stateRank D st := by
      have hstep_rk := stateRank_lt_of_FStep hwf hnvf hhi_step
      rcases hres_hi.2.2.2 with heq | hp
      · dsimp only [stHi]; rw [← heq]; exact hstep_rk
      · exact lt_trans (stateRank_lt_of_FPathPlus hwf hnvf hp) hstep_rk
    have hst_idx : stateIdx D st = i := by
      dsimp only [stateIdx, st]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
      exact idxOf_getElem_of_nodup (nonNoopStatesSorted_props D).1 hiL
    have hidx_lo : stateIdx D stLo < i := by
      rw [← hst_idx]; exact idxOf_lt_of_rank_lt hmem_lo hst_mem hrank_lo
    have hidx_hi : stateIdx D stHi < i := by
      rw [← hst_idx]; exact idxOf_lt_of_rank_lt hmem_hi hst_mem hrank_hi
    have lift_path : ∀ {a b : FState}, FPathPlus D st a → (a = b ∨ FPathPlus D a b) →
        FPathPlus D st b := by
      intro a b ha hab
      rcases hab with rfl | hb
      · exact ha
      · induction hb with
        | single hs => exact FPathPlus.tail ha hs
        | tail _ hs ihp => exact FPathPlus.tail ihp hs
    have hpath_lo : FPathPlus D st stLo := lift_path (FPathPlus.single hlo_step) hres_lo.2.2.2
    have hpath_hi : FPathPlus D st stHi := lift_path (FPathPlus.single hhi_step) hres_hi.2.2.2
    refine ⟨hidx_lo, hidx_hi, ?_, ?_⟩
    · intro hv_mem
      obtain ⟨st', hst', hp', lo', hi', hnd'⟩ :=
        compileDecDNNFToOneNBP_queried_reach hwf hnvf (stateIdx D stLo)
          (lt_trans hidx_lo hi) v hv_mem
      have hget_lo : (nonNoopStatesSorted D).getD (stateIdx D stLo) (0, []) = stLo :=
        getD_of_idxOf hmem_lo
      rw [hget_lo] at hp'
      have hp_full : FPathPlus D st st' := by
        rcases hp' with rfl | hp''
        · exact hpath_lo
        · exact lift_path hpath_lo (Or.inr hp'')
      have hclaim := (lemma4_2_no_var_repeat_along_FPath hwf hnvf hr_st hnd hp_full).1
      have hst'_lt := ((mem_nonNoopStatesSorted_iff D st').mp hst').1
      have hv_st' : v ∈ varsAt D st'.1 := by
        rw [varsAt_step hwf hst'_lt, hnd']; exact Finset.mem_insert_self _ _
      exact hclaim hv_st'
    · intro hv_mem
      obtain ⟨st', hst', hp', lo', hi', hnd'⟩ :=
        compileDecDNNFToOneNBP_queried_reach hwf hnvf (stateIdx D stHi)
          (lt_trans hidx_hi hi) v hv_mem
      have hget_hi : (nonNoopStatesSorted D).getD (stateIdx D stHi) (0, []) = stHi :=
        getD_of_idxOf hmem_hi
      rw [hget_hi] at hp'
      have hp_full : FPathPlus D st st' := by
        rcases hp' with rfl | hp''
        · exact hpath_hi
        · exact lift_path hpath_hi (Or.inr hp'')
      have hclaim := (lemma4_2_no_var_repeat_along_FPath hwf hnvf hr_st hnd hp_full).1
      have hst'_lt := ((mem_nonNoopStatesSorted_iff D st').mp hst').1
      have hv_st' : v ∈ varsAt D st'.1 := by
        rw [varsAt_step hwf hst'_lt, hnd']; exact Finset.mem_insert_self _ _
      exact hclaim hv_st'
  · have hn_true : isNoop D st = true := by
      dsimp only [isNoop]
      simp only [hr_st.lt_len, ↓reduceDIte]
      rw [hnd]
    rw [hst_props.2.2] at hn_true
    cases hn_true

end PNP.DecDNNFToOneNBPCompression
