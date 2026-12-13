/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Combinatorics.Enumerative.Stirling
import PNP.PetrovOkhotin2NFAtoUFACore

/-!
# Petrov–Okhotin (2024) Lower Bound: Ordered Prefix Table Matrix Rank and Stirling Count

Formalizes Sections 3.2–3.5 of Semyon Petrov and Alexander Okhotin, *"A Lower Bound on the State
Complexity of Transforming Two-Way Nondeterministic Finite Automata to Unambiguous Finite
Automata"* (`https://arxiv.org/abs/2412.06283`, 2024; DLT 2025,
`doi:10.1007/978-3-032-01475-7_8`):

1. **Bipartite Edge-Addition Identity & Matrix Reduction (`Lemmas 2–3`, `Theorem 1`):**
   - `bipHasPath_four_term` (`Lemma 2`) and `prefixTable_four_term` (`Lemma 3`): for any
     unordered cross-pair `(u₁, v₁), (u₂, v₂)` in `f`, row `M_f = M_{f_e} + M_{f_{e'}} - M_{f_{e+e'}}`
     over `ℚ` with strictly larger edge counts.
   - `rank_universalMatrix_eq_orderedMatrix` (`Theorem 1`): `rank_ℚ M^{(n)} = rank_ℚ K^{(n)}`.
2. **Ordered Prefix Table Layer Structure (`Lemma 4`, `Lemma 5`):**
   - `isOrderedPrefix_iff_subset_total` (`Lemma 4`): `f` is ordered iff its image subsets form a chain.
   - `orderedRank`, `player`, `slayer`, `mem_iff_slayer_le_player`, and
     `orderedRank_eq_complement_matrix_rank` (`Lemma 5`, `rank f = rank (J - M(f))`).
3. **Full Linear Independence of `K^{(n)}` (`Lemma 6`, `Theorem 2`, `Corollary 1`):**
   - `BreaksThrough`, `DropsDown`, `divergence_breakthrough` (`Lemma 6`), and layer-gadget
     suffix tables `layerSuffixTable` (`Claims 1–5`, repairing the paper's implicit assumption
     `PL_{f₀}(s(f)) = 0` by routing the initial step via `f(s(f)) ⊆ f(s(f₀))` and tracking
     post-`V₀` `L`-reachability).
   - `orderedMatrix_row_linearIndependent` (`Theorem 2`) and
     `universalMatrix_rank_eq_card_ordered` (`Corollary 1`).
4. **Stirling Enumeration & Repaired `Theorem 5` (`Lemmas 7–12`, `Theorems 3–5`):**
   - `orderedPrefixTable_card_eq_po24Bound` (`Theorem 3`): exact enumeration
     `∑_{k=1}^n (k-1)! k! {n \brace k} {n+1 \brace k}` (fixing the printed `P(n+1) → P(k+1)` and
     `id_{P'_{n,k}} → id_{S'_{n,k}}` typos, with `k ≥ 1` `Nat` guard).
   - `po24_2nfa_to_ufa_lower_bound` (`Theorem 4`): every UFA equivalent to `universal2NFA n hn`
     requires at least `po24Bound n` states.
   - Repaired `Theorem 5`: `{n+1 \brace n} = (n+1)n/2` yields `((n+1)/2)(n!)^2 ≤ po24Bound n` for
     `n ≥ 1` (correcting the printed `((n-1)/2)(n!)^2` off-by-one), strictly exceeding `2^n · n!`
     and `2n · n!` for all `n ≥ 3`.
-/

namespace PNP.OrderedPrefixTableRankTheorem

open PNP.RS59FiniteAutomataCore
open PNP.PetrovOkhotin2NFAtoUFACore

/-! ## Section 1: Four-Term Bipartite Identity & Matrix Reduction (Lemmas 2–3, Theorem 1) -/

section BipartiteFourTerm

variable {U V : Type}

/-- Adds a single forward arc `(u, v)` to a bipartite graph `G`. -/
def bipAddEdge [DecidableEq U] [DecidableEq V] (G : BipGraph U V) (u : U) (v : V) :
    BipGraph U V where
  lr := fun x => if x = u then insert v (G.lr u) else G.lr x
  rl := G.rl

/-- Adds two forward arcs `(u₁, v₂)` and `(u₂, v₁)` to `G`. -/
def bipAddTwoEdges [DecidableEq U] [DecidableEq V] (G : BipGraph U V)
    (u₁ : U) (v₂ : V) (u₂ : U) (v₁ : V) : BipGraph U V :=
  bipAddEdge (bipAddEdge G u₁ v₂) u₂ v₁

/-- Right-to-`A` reachability starting from a right-part vertex `v`. -/
def bipHasFromR (G : BipGraph U V) (v : V) (A : Finset V) : Prop :=
  v ∈ A ∨ ∃ k u, u ∈ G.rl v ∧ G.HasPathSteps k u A

private theorem mem_bipAddEdge_lr [DecidableEq U] [DecidableEq V] (G : BipGraph U V)
    (a : U) (b : V) (x : U) (w : V) :
    w ∈ (bipAddEdge G a b).lr x ↔ (x = a ∧ w = b) ∨ w ∈ G.lr x := by
  simp only [bipAddEdge]
  by_cases h : x = a
  · subst h; simp [Finset.mem_insert]
  · simp [h]

private theorem mem_bipAddTwoEdges_lr [DecidableEq U] [DecidableEq V] (G : BipGraph U V)
    (a : U) (b : V) (a' : U) (b' : V) (x : U) (w : V) :
    w ∈ (bipAddTwoEdges G a b a' b').lr x ↔
      (x = a ∧ w = b) ∨ (x = a' ∧ w = b') ∨ w ∈ G.lr x := by
  simp only [bipAddTwoEdges, mem_bipAddEdge_lr]
  tauto

private theorem reachLSteps_mono_lr {G₁ G₂ : BipGraph U V}
    (hlr : ∀ x, G₁.lr x ⊆ G₂.lr x) (hrl : G₁.rl = G₂.rl)
    {k : ℕ} {a b : U} (h : G₁.ReachLSteps k a b) : G₂.ReachLSteps k a b := by
  induction h with
  | zero u => exact BipGraph.ReachLSteps.zero u
  | step ha hb _ ih =>
      exact BipGraph.ReachLSteps.step (hlr _ ha) (hrl ▸ hb) ih

private theorem hasPathSteps_mono_lr {G₁ G₂ : BipGraph U V}
    (hlr : ∀ x, G₁.lr x ⊆ G₂.lr x) (hrl : G₁.rl = G₂.rl)
    {k : ℕ} {s : U} {A : Finset V} (h : G₁.HasPathSteps k s A) : G₂.HasPathSteps k s A := by
  obtain ⟨u, v, hr, hvu, hvA⟩ := h
  exact ⟨u, v, reachLSteps_mono_lr hlr hrl hr, hlr _ hvu, hvA⟩

private theorem hasPath_mono_lr {G₁ G₂ : BipGraph U V}
    (hlr : ∀ x, G₁.lr x ⊆ G₂.lr x) (hrl : G₁.rl = G₂.rl)
    {s : U} {A : Finset V} (h : G₁.HasPath s A) : G₂.HasPath s A :=
  let ⟨k, hk⟩ := h; ⟨k, hasPathSteps_mono_lr hlr hrl hk⟩

private theorem bipAddEdge_lr_superset [DecidableEq U] [DecidableEq V] (G : BipGraph U V) (u : U)
    (v : V) (x : U) : G.lr x ⊆ (bipAddEdge G u v).lr x := by
  intro w hw
  exact (mem_bipAddEdge_lr G u v x w).mpr (Or.inr hw)

private theorem hasPath_of_reach_lr_fromR {G : BipGraph U V} {k : ℕ} {s u : U} {v : V}
    {A : Finset V} (hr : G.ReachLSteps k s u) (hvu : v ∈ G.lr u) (hfrom : bipHasFromR G v A) :
    G.HasPath s A := by
  rcases hfrom with hvA | ⟨k', u₁, hu₁, u₂, v₂, hr', hv₂, hv₂A⟩
  · exact ⟨k, u, v, hr, hvu, hvA⟩
  · exact ⟨k + 1 + k', u₂, v₂, (hr.snoc hvu hu₁).trans hr', hv₂, hv₂A⟩

private theorem bipAddEdge_first_new [DecidableEq U] [DecidableEq V] (G : BipGraph U V)
    (a : U) (b : V) {A : Finset V} :
    ∀ {k : ℕ} {s : U},
      (bipAddEdge G a b).HasPathSteps k s A → ¬ G.HasPath s A →
      ∃ k₁, k₁ ≤ k ∧ G.ReachLSteps k₁ s a
  | 0, s, ⟨u, v, hr, hvu, hvA⟩, hno => by
      cases hr
      by_cases hG : v ∈ G.lr s
      · exact absurd ⟨0, s, v, BipGraph.ReachLSteps.zero s, hG, hvA⟩ hno
      · rcases (mem_bipAddEdge_lr G a b s v).mp hvu with ⟨rfl, _⟩ | hmem
        · exact ⟨0, le_refl 0, BipGraph.ReachLSteps.zero s⟩
        · exact absurd hmem hG
  | k + 1, s, ⟨u, v, hr, hvu, hvA⟩, hno => by
      cases hr with
      | @step _ _ u₁ _ v₀ h1 h2 hrest =>
          by_cases hG : v₀ ∈ G.lr s
          · have hno1 : ¬ G.HasPath u₁ A := by
              intro ⟨m, um, vm, hrm, hvm, hvAm⟩
              exact hno ⟨m + 1, um, vm, BipGraph.ReachLSteps.step hG h2 hrm, hvm, hvAm⟩
            obtain ⟨k₁, hle, hr₁⟩ := bipAddEdge_first_new G a b ⟨u, v, hrest, hvu, hvA⟩ hno1
            exact ⟨k₁ + 1, Nat.succ_le_succ hle, BipGraph.ReachLSteps.step hG h2 hr₁⟩
          · rcases (mem_bipAddEdge_lr G a b s v₀).mp h1 with ⟨rfl, _⟩ | hmem
            · exact ⟨0, Nat.zero_le _, BipGraph.ReachLSteps.zero s⟩
            · exact absurd hmem hG

private theorem bipAddEdge_last_new [DecidableEq U] [DecidableEq V] (G : BipGraph U V)
    (a : U) (b : V) {A : Finset V} :
    ∀ {k : ℕ} {s : U},
      (bipAddEdge G a b).HasPathSteps k s A → ¬ G.HasPath s A →
      bipHasFromR G b A
  | 0, s, ⟨u, v, hr, hvu, hvA⟩, hno => by
      cases hr
      by_cases hG : v ∈ G.lr s
      · exact absurd ⟨0, s, v, BipGraph.ReachLSteps.zero s, hG, hvA⟩ hno
      · rcases (mem_bipAddEdge_lr G a b s v).mp hvu with ⟨_, rfl⟩ | hmem
        · exact Or.inl hvA
        · exact absurd hmem hG
  | k + 1, s, ⟨u, v, hr, hvu, hvA⟩, hno => by
      cases hr with
      | @step _ _ u₁ _ v₀ h1 h2 hrest =>
          by_cases hG1 : G.HasPath u₁ A
          · by_cases hG0 : v₀ ∈ G.lr s
            · obtain ⟨m, um, vm, hrm, hvm, hvAm⟩ := hG1
              exact absurd ⟨m + 1, um, vm, BipGraph.ReachLSteps.step hG0 h2 hrm, hvm, hvAm⟩ hno
            · rcases (mem_bipAddEdge_lr G a b s v₀).mp h1 with ⟨_, rfl⟩ | hmem
              · obtain ⟨m, hm⟩ := hG1
                exact Or.inr ⟨m, u₁, h2, hm⟩
              · exact absurd hmem hG0
          · exact bipAddEdge_last_new G a b ⟨u, v, hrest, hvu, hvA⟩ hG1

private theorem bipAddTwoEdges_first_split [DecidableEq U] [DecidableEq V] (G : BipGraph U V)
    (u₁ : U) (v₂ : V) (u₂ : U) (v₁ : V) {A : Finset V} :
    ∀ {k : ℕ} {s : U},
      (bipAddTwoEdges G u₁ v₂ u₂ v₁).HasPathSteps k s A →
      ¬ (bipAddEdge G u₁ v₂).HasPath s A → ¬ (bipAddEdge G u₂ v₁).HasPath s A →
      ∃ (a a' : U) (b b' : V) (k₁ k₂ : ℕ) (u_next : U),
        ((a = u₁ ∧ b = v₂ ∧ a' = u₂ ∧ b' = v₁) ∨
         (a = u₂ ∧ b = v₁ ∧ a' = u₁ ∧ b' = v₂)) ∧
        k₁ + 1 + k₂ = k ∧
        G.ReachLSteps k₁ s a ∧
        u_next ∈ G.rl b ∧
        (bipAddTwoEdges G u₁ v₂ u₂ v₁).HasPathSteps k₂ u_next A
  | 0, s, ⟨u, v, hr, hvu, hvA⟩, hno1, hno2 => by
      cases hr
      exfalso
      rcases (mem_bipAddTwoEdges_lr G u₁ v₂ u₂ v₁ s v).mp hvu with
        ⟨hsu, hvv⟩ | ⟨hsu, hvv⟩ | hG
      · exact hno1 ⟨0, s, v, BipGraph.ReachLSteps.zero s,
          (mem_bipAddEdge_lr G u₁ v₂ s v).mpr (Or.inl ⟨hsu, hvv⟩), hvA⟩
      · exact hno2 ⟨0, s, v, BipGraph.ReachLSteps.zero s,
          (mem_bipAddEdge_lr G u₂ v₁ s v).mpr (Or.inl ⟨hsu, hvv⟩), hvA⟩
      · exact hno1 ⟨0, s, v, BipGraph.ReachLSteps.zero s,
          bipAddEdge_lr_superset G u₁ v₂ s hG, hvA⟩
  | k + 1, s, ⟨u, v, hr, hvu, hvA⟩, hno1, hno2 => by
      cases hr with
      | @step _ _ u_mid _ v₀ h1 h2 hrest =>
          by_cases hG : v₀ ∈ G.lr s
          · have hn1 : ¬ (bipAddEdge G u₁ v₂).HasPath u_mid A := by
              intro ⟨m, um, vm, hrm, hvm, hvAm⟩
              exact hno1 ⟨m + 1, um, vm,
                BipGraph.ReachLSteps.step (bipAddEdge_lr_superset G u₁ v₂ s hG) h2 hrm, hvm, hvAm⟩
            have hn2 : ¬ (bipAddEdge G u₂ v₁).HasPath u_mid A := by
              intro ⟨m, um, vm, hrm, hvm, hvAm⟩
              exact hno2 ⟨m + 1, um, vm,
                BipGraph.ReachLSteps.step (bipAddEdge_lr_superset G u₂ v₁ s hG) h2 hrm, hvm, hvAm⟩
            obtain ⟨a, a', b, b', k₁, k₂, u_next, hcase, hsum, hpref, hmid, hsuf⟩ :=
              bipAddTwoEdges_first_split G u₁ v₂ u₂ v₁ ⟨u, v, hrest, hvu, hvA⟩ hn1 hn2
            exact ⟨a, a', b, b', k₁ + 1, k₂, u_next, hcase, by omega,
              BipGraph.ReachLSteps.step hG h2 hpref, hmid, hsuf⟩
          · rcases (mem_bipAddTwoEdges_lr G u₁ v₂ u₂ v₁ s v₀).mp h1 with
              ⟨hsu, hvv⟩ | ⟨hsu, hvv⟩ | hmem
            · exact ⟨u₁, u₂, v₂, v₁, 0, k, u_mid, Or.inl ⟨rfl, rfl, rfl, rfl⟩,
                by omega, hsu ▸ BipGraph.ReachLSteps.zero s, hvv ▸ h2, u, v, hrest, hvu, hvA⟩
            · exact ⟨u₂, u₁, v₁, v₂, 0, k, u_mid, Or.inr ⟨rfl, rfl, rfl, rfl⟩,
                by omega, hsu ▸ BipGraph.ReachLSteps.zero s, hvv ▸ h2, u, v, hrest, hvu, hvA⟩
            · exact absurd hmem hG

private theorem bipAddTwoEdges_avoid_or_restart [DecidableEq U] [DecidableEq V] (G : BipGraph U V)
    (a : U) (b : V) (a' : U) (b' : V) {A : Finset V} :
    ∀ {m : ℕ} {x : U},
      (bipAddTwoEdges G a b a' b').HasPathSteps m x A →
      (∃ m' ≤ m, (bipAddTwoEdges G a b a' b').HasPathSteps m' a A) ∨
        (bipAddEdge G a' b').HasPathSteps m x A
  | 0, x, ⟨u, v, hr, hvu, hvA⟩ => by
      cases hr
      rcases (mem_bipAddTwoEdges_lr G a b a' b' x v).mp hvu with
        ⟨hxa, hvb⟩ | ⟨hxa', hvb'⟩ | hG
      · exact Or.inl ⟨0, le_refl 0, a, b, BipGraph.ReachLSteps.zero a,
          (mem_bipAddTwoEdges_lr G a b a' b' a b).mpr (Or.inl ⟨rfl, rfl⟩), hvb ▸ hvA⟩
      · exact Or.inr ⟨x, v, BipGraph.ReachLSteps.zero x,
          (mem_bipAddEdge_lr G a' b' x v).mpr (Or.inl ⟨hxa', hvb'⟩), hvA⟩
      · exact Or.inr ⟨x, v, BipGraph.ReachLSteps.zero x,
          bipAddEdge_lr_superset G a' b' x hG, hvA⟩
  | m + 1, x, ⟨u, v, hr, hvu, hvA⟩ => by
      cases hr with
      | @step _ _ u₁ _ v₀ h1 h2 hrest =>
          by_cases h1' : v₀ ∈ (bipAddEdge G a' b').lr x
          · rcases bipAddTwoEdges_avoid_or_restart G a b a' b' ⟨u, v, hrest, hvu, hvA⟩ with
              ⟨m', hm', hm_path⟩ | h_avoid
            · exact Or.inl ⟨m', Nat.le_succ_of_le hm', hm_path⟩
            · obtain ⟨um, vm, hrm, hvm, hvAm⟩ := h_avoid
              exact Or.inr ⟨um, vm, BipGraph.ReachLSteps.step h1' h2 hrm, hvm, hvAm⟩
          · left
            rcases (mem_bipAddTwoEdges_lr G a b a' b' x v₀).mp h1 with
              ⟨hxa, _⟩ | ⟨hxa', hvb'⟩ | hG
            · have h1_a : v₀ ∈ (bipAddTwoEdges G a b a' b').lr a := by
                rw [congrArg (fun z => (bipAddTwoEdges G a b a' b').lr z) hxa.symm]
                exact h1
              exact ⟨m + 1, le_refl _, u, v,
                BipGraph.ReachLSteps.step h1_a h2 hrest, hvu, hvA⟩
            · exact absurd ((mem_bipAddEdge_lr G a' b' x v₀).mpr (Or.inl ⟨hxa', hvb'⟩)) h1'
            · exact absurd (bipAddEdge_lr_superset G a' b' x hG) h1'

private theorem bipAddTwoEdges_comm [DecidableEq U] [DecidableEq V] (G : BipGraph U V)
    (u₁ : U) (v₂ : V) (u₂ : U) (v₁ : V) :
    bipAddTwoEdges G u₁ v₂ u₂ v₁ = bipAddTwoEdges G u₂ v₁ u₁ v₂ := by
  have hlr : (bipAddTwoEdges G u₁ v₂ u₂ v₁).lr = (bipAddTwoEdges G u₂ v₁ u₁ v₂).lr := by
    funext x; ext w; simp only [mem_bipAddTwoEdges_lr]; tauto
  have hrl : (bipAddTwoEdges G u₁ v₂ u₂ v₁).rl = (bipAddTwoEdges G u₂ v₁ u₁ v₂).rl := rfl
  cases h1 : bipAddTwoEdges G u₁ v₂ u₂ v₁
  cases h2 : bipAddTwoEdges G u₂ v₁ u₁ v₂
  rw [h1, h2] at hlr hrl
  simp only at hlr hrl
  subst hlr hrl
  rfl

private theorem bipAddTwoEdges_no_neither_contra [DecidableEq U] [DecidableEq V]
    (G : BipGraph U V) (s : U) (A : Finset V) (a a' : U) (b b' : V)
    (h11 : b' ∈ G.lr a)
    (hG : ¬ G.HasPath s A)
    (h1 : ¬ (bipAddEdge G a b).HasPath s A)
    (_h12 : (bipAddTwoEdges G a b a' b').HasPath s A)
    {k₁ k₂ : ℕ} {u_next : U}
    (hmin : ∀ m < k₁ + 1 + k₂, ¬ (bipAddTwoEdges G a b a' b').HasPathSteps m s A)
    (hpref : G.ReachLSteps k₁ s a)
    (hmid : u_next ∈ G.rl b)
    (hsuf : (bipAddTwoEdges G a b a' b').HasPathSteps k₂ u_next A) :
    False := by
  have hno_G_next : ¬ G.HasPath u_next A := by
    intro ⟨m, um, vm, hrm, hvm, hvAm⟩
    have hpref' := reachLSteps_mono_lr (bipAddEdge_lr_superset G a b) rfl hpref
    have hrm' := reachLSteps_mono_lr (bipAddEdge_lr_superset G a b) rfl hrm
    exact h1 ⟨k₁ + 1 + m, um, vm,
      (hpref'.snoc ((mem_bipAddEdge_lr G a b a b).mpr (Or.inl ⟨rfl, rfl⟩)) hmid).trans hrm',
      bipAddEdge_lr_superset G a b _ hvm, hvAm⟩
  have hsteps_other : (bipAddEdge G a' b').HasPathSteps k₂ u_next A := by
    rcases bipAddTwoEdges_avoid_or_restart G a b a' b' hsuf with
      ⟨m', hm', hm_path⟩ | h_avoid
    · have hlt : k₁ + m' < k₁ + 1 + k₂ := by omega
      obtain ⟨um, vm, hrm, hvm, hvAm⟩ := hm_path
      have hpath : (bipAddTwoEdges G a b a' b').HasPathSteps (k₁ + m') s A :=
        ⟨um, vm, (reachLSteps_mono_lr (fun x => le_trans (bipAddEdge_lr_superset G a b x)
          (bipAddEdge_lr_superset (bipAddEdge G a b) a' b' x)) rfl hpref).trans hrm,
          hvm, hvAm⟩
      exact absurd hpath (hmin (k₁ + m') hlt)
    · exact h_avoid
  have hfrom := bipAddEdge_last_new G a' b' hsteps_other hno_G_next
  exact hG (hasPath_of_reach_lr_fromR hpref h11 hfrom)

/-- **Lemma 2 (`lesser_inclusion_exclusion_formula`):** Adding two cross-edges `e = (u₁, v₂)`
and `e' = (u₂, v₁)` where `(u₁, v₁)` and `(u₂, v₂)` are already present preserves the four-term
`HasPath` balance `HasPath(G) + HasPath(G + e + e') = HasPath(G + e) + HasPath(G + e')`. -/
theorem bipHasPath_four_term [DecidableEq U] [DecidableEq V] (G : BipGraph U V)
    (s : U) (A : Finset V) {u₁ u₂ : U} {v₁ v₂ : V}
    (h11 : v₁ ∈ G.lr u₁) (h22 : v₂ ∈ G.lr u₂) :
    (by classical exact if G.HasPath s A then (1 : ℚ) else 0) +
    (by classical exact if (bipAddTwoEdges G u₁ v₂ u₂ v₁).HasPath s A then (1 : ℚ) else 0) =
    (by classical exact if (bipAddEdge G u₁ v₂).HasPath s A then (1 : ℚ) else 0) +
    (by classical exact if (bipAddEdge G u₂ v₁).HasPath s A then (1 : ℚ) else 0) := by
  classical
  have hmono1 : G.HasPath s A → (bipAddEdge G u₁ v₂).HasPath s A :=
    hasPath_mono_lr (bipAddEdge_lr_superset G u₁ v₂) rfl
  have hmono2 : G.HasPath s A → (bipAddEdge G u₂ v₁).HasPath s A :=
    hasPath_mono_lr (bipAddEdge_lr_superset G u₂ v₁) rfl
  have hmono12 : (bipAddEdge G u₁ v₂).HasPath s A → (bipAddTwoEdges G u₁ v₂ u₂ v₁).HasPath s A :=
    hasPath_mono_lr (bipAddEdge_lr_superset (bipAddEdge G u₁ v₂) u₂ v₁) rfl
  have hmono21 : (bipAddEdge G u₂ v₁).HasPath s A → (bipAddTwoEdges G u₁ v₂ u₂ v₁).HasPath s A := by
    intro h
    have h' := hasPath_mono_lr (bipAddEdge_lr_superset (bipAddEdge G u₂ v₁) u₁ v₂) rfl h
    change (bipAddTwoEdges G u₂ v₁ u₁ v₂).HasPath s A at h'
    rwa [bipAddTwoEdges_comm] at h'
  by_cases hG : G.HasPath s A
  · have h1 := hmono1 hG
    have h2 := hmono2 hG
    have h12 := hmono12 h1
    simp only [hG, h1, h2, h12, ↓reduceIte]
  · by_cases h12 : (bipAddTwoEdges G u₁ v₂ u₂ v₁).HasPath s A
    · by_cases h1 : (bipAddEdge G u₁ v₂).HasPath s A
      · by_cases h2 : (bipAddEdge G u₂ v₁).HasPath s A
        · exfalso
          obtain ⟨k₁, _, hr₁⟩ := bipAddEdge_first_new G u₁ v₂ (Classical.choose_spec h1) hG
          have hfrom := bipAddEdge_last_new G u₂ v₁ (Classical.choose_spec h2) hG
          exact hG (hasPath_of_reach_lr_fromR hr₁ h11 hfrom)
        · simp only [hG, h12, h1, h2, ↓reduceIte]
          norm_num
      · by_cases h2 : (bipAddEdge G u₂ v₁).HasPath s A
        · simp only [hG, h12, h1, h2, ↓reduceIte]
        · exfalso
          let k := Nat.find h12
          have hk : (bipAddTwoEdges G u₁ v₂ u₂ v₁).HasPathSteps k s A := Nat.find_spec h12
          obtain ⟨a, a', b, b', k₁, k₂, u_next, hcase, hsum, hpref, hmid, hsuf⟩ :=
            bipAddTwoEdges_first_split G u₁ v₂ u₂ v₁ hk h1 h2
          have hmin : ∀ m < k₁ + 1 + k₂, ¬ (bipAddTwoEdges G u₁ v₂ u₂ v₁).HasPathSteps m s A :=
            fun m hm => Nat.find_min h12 (by omega)
          rcases hcase with ⟨ha, hb, ha', hb'⟩ | ⟨ha, hb, ha', hb'⟩
          · rw [ha] at hpref
            rw [hb] at hmid
            exact bipAddTwoEdges_no_neither_contra G s A u₁ u₂ v₂ v₁ h11 hG h1 h12 hmin hpref
              hmid hsuf
          · rw [ha] at hpref
            rw [hb] at hmid
            have h12' : (bipAddTwoEdges G u₂ v₁ u₁ v₂).HasPath s A := by
              rwa [bipAddTwoEdges_comm]
            have hmin' : ∀ m < k₁ + 1 + k₂,
                ¬ (bipAddTwoEdges G u₂ v₁ u₁ v₂).HasPathSteps m s A := by
              intro m hm hpath
              rw [bipAddTwoEdges_comm] at hpath
              exact hmin m hm hpath
            have hsuf' : (bipAddTwoEdges G u₂ v₁ u₁ v₂).HasPathSteps k₂ u_next A := by
              rwa [bipAddTwoEdges_comm] at hsuf
            exact bipAddTwoEdges_no_neither_contra G s A u₂ u₁ v₁ v₂ h22 hG h2 h12' hmin' hpref
              hmid hsuf'
    · have h1 : ¬ (bipAddEdge G u₁ v₂).HasPath s A := fun h => h12 (hmono12 h)
      have h2 : ¬ (bipAddEdge G u₂ v₁).HasPath s A := fun h => h12 (hmono21 h)
      simp only [hG, h12, h1, h2, ↓reduceIte]

end BipartiteFourTerm

section TableReduction

/-- Augments prefix table `f` by inserting `v` into `f u`. -/
def addPrefixEntry {n : ℕ} (f : PrefixTable n) (u v : Fin n)
    (hu : ¬ f.IsStart u) : PrefixTable n where
  toFun := fun x => if x = u then insert v (f u) else f x
  nonempty' := fun x => by
    split_ifs with h
    · exact ⟨v, Finset.mem_insert_self _ _⟩
    · exact f.nonempty' x
  has_start' := by
    refine ⟨f.startState, fun j => ?_⟩
    have hne : f.startState ≠ u := fun heq => hu (heq ▸ f.startState_isStart)
    simp only [hne, ↓reduceIte]
    split_ifs with hj
    · exact Finset.Subset.trans (f.startState_subset u) (Finset.subset_insert _ _)
    · exact f.startState_subset j

private theorem not_isStart_of_cross {n : ℕ} (f : PrefixTable n) {u₁ u₂ v₁ v₂ : Fin n}
    (hv1 : v₁ ∈ f u₁) (hv2 : v₂ ∈ f u₂) (hn12 : v₂ ∉ f u₁) (hn21 : v₁ ∉ f u₂) :
    ¬ f.IsStart u₁ ∧ ¬ f.IsStart u₂ := by
  constructor
  · intro hs; exact hn21 (hs u₂ hv1)
  · intro hs; exact hn12 (hs u₁ hv2)

private theorem addPrefixEntry_startState {n : ℕ} (f : PrefixTable n) {u v : Fin n}
    (hu : ¬ f.IsStart u) :
    (addPrefixEntry f u v hu).startState = f.startState := by
  have hne : f.startState ≠ u := fun heq => hu (heq ▸ f.startState_isStart)
  have his : (addPrefixEntry f u v hu).IsStart f.startState := by
    intro j
    simp only [addPrefixEntry, hne, ↓reduceIte]
    split_ifs with hj
    · exact Finset.Subset.trans (f.startState_subset u) (Finset.subset_insert _ _)
    · exact f.startState_subset j
  have his_old : f.IsStart (addPrefixEntry f u v hu).startState := by
    intro j
    have h2 := (addPrefixEntry f u v hu).startState_subset f.startState
    have hstart_eq : (addPrefixEntry f u v hu) f.startState = f f.startState := by
      simp [addPrefixEntry, hne]
    rw [hstart_eq] at h2
    refine Finset.Subset.trans (fun x hx => h2 ?_) (f.startState_subset j)
    change x ∈ (if (addPrefixEntry f u v hu).startState = u then insert v (f u)
      else f (addPrefixEntry f u v hu).startState)
    split_ifs with h'
    · rw [← h']; exact Finset.mem_insert_of_mem hx
    · exact hx
  exact le_antisymm ((addPrefixEntry f u v hu).startState_le his) (f.startState_le his_old)

private theorem addPrefixEntry_edgeCount_gt {n : ℕ} (f : PrefixTable n) {u v : Fin n}
    (hu : ¬ f.IsStart u) (hnv : v ∉ f u) :
    f.edgeCount < (addPrefixEntry f u v hu).edgeCount := by
  unfold PrefixTable.edgeCount
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨u, Finset.mem_univ u, ?_⟩
  · simp only [addPrefixEntry]
    split_ifs with hx
    · subst hx; exact Finset.card_le_card (Finset.subset_insert _ _)
    · exact le_refl _
  · simp [addPrefixEntry, Finset.card_insert_of_notMem hnv]

private theorem addPrefixEntry_add_not_isStart {n : ℕ} (f : PrefixTable n)
    {u₁ u₂ v₁ v₂ : Fin n} (hu12 : u₁ ≠ u₂)
    (hv1 : v₁ ∈ f u₁) (hv2 : v₂ ∈ f u₂) (hn12 : v₂ ∉ f u₁) (hn21 : v₁ ∉ f u₂) :
    let hnot := not_isStart_of_cross f hv1 hv2 hn12 hn21
    ¬ (addPrefixEntry f u₁ v₂ hnot.1).IsStart u₂ := by
  intro hnot hs2
  have h1 : (addPrefixEntry f u₁ v₂ hnot.1) u₂ = f u₂ := by
    simp [addPrefixEntry, hu12.symm]
  have hsub := hs2 f.startState
  rw [h1] at hsub
  have hstart_ne : f.startState ≠ u₁ := fun heq => hnot.1 (heq ▸ f.startState_isStart)
  have h2 : (addPrefixEntry f u₁ v₂ hnot.1) f.startState = f f.startState := by
    simp [addPrefixEntry, hstart_ne]
  rw [h2] at hsub
  exact hnot.2 (fun j => Finset.Subset.trans hsub (f.startState_subset j))

private theorem edgeCount_le_sq {n : ℕ} (f : PrefixTable n) :
    f.edgeCount ≤ n * n := by
  unfold PrefixTable.edgeCount
  calc ∑ u : Fin n, (f u).card ≤ ∑ _u : Fin n, n :=
        Finset.sum_le_sum (fun u _ => by simpa using (f u).card_le_univ)
    _ = n * n := by simp [Finset.sum_const]

/-- Ordered prefix table predicate: `f` has no incomparable crossing pair `(u₁, v₁), (u₂, v₂)`. -/
def IsOrderedPrefix {n : ℕ} (f : PrefixTable n) : Prop :=
  ¬ ∃ u₁ u₂ v₁ v₂ : Fin n,
    u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ v₁ ∈ f u₁ ∧ v₂ ∈ f u₂ ∧ v₂ ∉ f u₁ ∧ v₁ ∉ f u₂

/-- Decidability of `IsOrderedPrefix`. -/
instance decidableIsOrderedPrefix {n : ℕ} (f : PrefixTable n) : Decidable (IsOrderedPrefix f) :=
  inferInstanceAs (Decidable (¬ ∃ u₁ u₂ v₁ v₂ : Fin n,
    u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ v₁ ∈ f u₁ ∧ v₂ ∈ f u₂ ∧ v₂ ∉ f u₁ ∧ v₁ ∉ f u₂))

/-- Subtype of ordered prefix tables on `[n]`. -/
abbrev OrderedPrefixTable (n : ℕ) := { f : PrefixTable n // IsOrderedPrefix f }

/-- Reduced matrix `K^{(n)}` restricting `universalMatrix n` to ordered prefix-table rows. -/
noncomputable def orderedMatrix (n : ℕ) :
    Matrix (OrderedPrefixTable n) (SuffixTable n) ℚ :=
  (universalMatrix n).submatrix Subtype.val id

/-- **Lemma 3 (`lesser_inclusion_exclusion_formula_for_tables`):** Every non-ordered prefix table
`f` has row `M^{(n)}_f = M^{(n)}_{f_e} + M^{(n)}_{f_{e'}} - M^{(n)}_{f_{e+e'}}`, where `f_e`,
`f_{e'}`, and `f_{e+e'}` all have strictly greater `edgeCount` than `f`. -/
theorem prefixTable_four_term {n : ℕ} (f : PrefixTable n) {u₁ u₂ v₁ v₂ : Fin n}
    (hu : u₁ ≠ u₂) (hv1 : v₁ ∈ f u₁) (hv2 : v₂ ∈ f u₂) (hn12 : v₂ ∉ f u₁) (hn21 : v₁ ∉ f u₂) :
    let hnot := not_isStart_of_cross f hv1 hv2 hn12 hn21
    let fe := addPrefixEntry f u₁ v₂ hnot.1
    let fe' := addPrefixEntry f u₂ v₁ hnot.2
    let fee' := addPrefixEntry fe u₂ v₁
      (addPrefixEntry_add_not_isStart f hu hv1 hv2 hn12 hn21)
    f.edgeCount < fe.edgeCount ∧ f.edgeCount < fe'.edgeCount ∧ f.edgeCount < fee'.edgeCount ∧
    (universalMatrix n).row f + (universalMatrix n).row fee' =
      (universalMatrix n).row fe + (universalMatrix n).row fe' := by
  intro hnot fe fe' fee'
  refine ⟨addPrefixEntry_edgeCount_gt f hnot.1 hn12,
    addPrefixEntry_edgeCount_gt f hnot.2 hn21,
    Nat.lt_trans (addPrefixEntry_edgeCount_gt f hnot.1 hn12)
      (addPrefixEntry_edgeCount_gt fe _ (by simp [fe, addPrefixEntry, hu.symm, hn21])),
    ?_⟩
  ext g
  simp only [Matrix.row_apply, Pi.add_apply, universalMatrix, Matrix.of_apply]
  have hs_e : fe.startState = f.startState := addPrefixEntry_startState f hnot.1
  have hs_e' : fe'.startState = f.startState := addPrefixEntry_startState f hnot.2
  have hs_ee' : fee'.startState = f.startState := by
    rw [addPrefixEntry_startState fe _, hs_e]
  have hge : tableGraph fe g = bipAddEdge (tableGraph f g) u₁ v₂ := by
    cases g; rfl
  have hge' : tableGraph fe' g = bipAddEdge (tableGraph f g) u₂ v₁ := by
    cases g; rfl
  have hgee' : tableGraph fee' g = bipAddTwoEdges (tableGraph f g) u₁ v₂ u₂ v₁ := by
    cases g; rfl
  unfold tableAccepts
  rw [hs_e, hs_e', hs_ee', hge, hge', hgee']
  exact bipHasPath_four_term (tableGraph f g) f.startState g.acceptSet hv1 hv2

/-- **Theorem 1 (`matrix_reduction_theorem`):** Removing all non-ordered prefix-table rows from
`M^{(n)}` preserves matrix rank over `ℚ`: `rank_ℚ M^{(n)} = rank_ℚ K^{(n)}`. -/
theorem rank_universalMatrix_eq_orderedMatrix (n : ℕ) :
    (universalMatrix n).rank = (orderedMatrix n).rank := by
  classical
  suffices hspan : Submodule.span ℚ (Set.range (universalMatrix n).row) =
      Submodule.span ℚ (Set.range (orderedMatrix n).row) by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hspan]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    suffices ∀ (d : ℕ) (f : PrefixTable n), n * n - f.edgeCount ≤ d →
        (universalMatrix n).row f ∈ Submodule.span ℚ (Set.range (orderedMatrix n).row) from
      this (n * n - f.edgeCount) f (le_refl _)
    intro d
    induction d with
    | zero =>
        intro f hd
        by_cases hord : IsOrderedPrefix f
        · exact Submodule.subset_span ⟨⟨f, hord⟩, rfl⟩
        · exfalso
          obtain ⟨u₁, u₂, v₁, v₂, hu, _, hv1, hv2, hn12, hn21⟩ := by
            unfold IsOrderedPrefix at hord; push Not at hord; exact hord
          have h1 := (prefixTable_four_term f hu hv1 hv2 hn12 hn21).1
          have hle := edgeCount_le_sq
            (addPrefixEntry f u₁ v₂ (not_isStart_of_cross f hv1 hv2 hn12 hn21).1)
          have hle0 := edgeCount_le_sq f
          omega
    | succ d ih =>
        intro f hd
        by_cases hord : IsOrderedPrefix f
        · exact Submodule.subset_span ⟨⟨f, hord⟩, rfl⟩
        · obtain ⟨u₁, u₂, v₁, v₂, hu, _, hv1, hv2, hn12, hn21⟩ := by
            unfold IsOrderedPrefix at hord; push Not at hord; exact hord
          let hnot := not_isStart_of_cross f hv1 hv2 hn12 hn21
          let fe := addPrefixEntry f u₁ v₂ hnot.1
          let fe' := addPrefixEntry f u₂ v₁ hnot.2
          let fee' := addPrefixEntry fe u₂ v₁
            (addPrefixEntry_add_not_isStart f hu hv1 hv2 hn12 hn21)
          obtain ⟨h1, h2, h3, hrow⟩ := prefixTable_four_term f hu hv1 hv2 hn12 hn21
          change f.edgeCount < fe.edgeCount at h1
          change f.edgeCount < fe'.edgeCount at h2
          change f.edgeCount < fee'.edgeCount at h3
          have hle0 := edgeCount_le_sq f
          have h_e := ih fe (by have := edgeCount_le_sq fe; omega)
          have h_e' := ih fe' (by have := edgeCount_le_sq fe'; omega)
          have h_ee' := ih fee' (by have := edgeCount_le_sq fee'; omega)
          have hsub : (universalMatrix n).row f =
              (universalMatrix n).row fe + (universalMatrix n).row fe' -
              (universalMatrix n).row fee' :=
            eq_sub_of_add_eq hrow
          rw [hsub]
          exact Submodule.sub_mem _ (Submodule.add_mem _ h_e h_e') h_ee'
  · rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact Submodule.subset_span ⟨f.val, rfl⟩

end TableReduction

/-! ## Section 2: Structure, Layers, and Rank of Ordered Prefix Tables (Lemmas 4–5) -/

/-- **Lemma 4 (`ordered_prefix_table_lemma`):** A prefix table `f` is ordered iff every pair of
rows `f i, f j` is comparable under subset inclusion. -/
theorem isOrderedPrefix_iff_subset_total {n : ℕ} (f : PrefixTable n) :
    IsOrderedPrefix f ↔ ∀ i j : Fin n, f i ⊆ f j ∨ f j ⊆ f i := by
  constructor
  · intro hord i j
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    obtain ⟨v₁, hv11, hv12⟩ := Finset.not_subset.mp h1
    obtain ⟨v₂, hv22, hv21⟩ := Finset.not_subset.mp h2
    have hij : i ≠ j := fun heq => hv12 (heq ▸ hv11)
    have hv12_ne : v₁ ≠ v₂ := fun heq => hv21 (heq ▸ hv11)
    exact hord ⟨i, j, v₁, v₂, hij, hv12_ne, hv11, hv22, hv21, hv12⟩
  · rintro htot ⟨u₁, u₂, v₁, v₂, _, _, hv11, hv22, hv21, hv12⟩
    rcases htot u₁ u₂ with hsub | hsub
    · exact hv12 (hsub hv11)
    · exact hv21 (hsub hv22)

/-- Distinct proper image subsets `{ f u | u ∈ [n] } \ { [n] }` of a prefix table `f`. -/
def distinctImages {n : ℕ} (f : PrefixTable n) : Finset (Finset (Fin n)) :=
  (Finset.univ.image f.toFun).erase Finset.univ

/-- Combinatorial rank `rank f` of an ordered prefix table: number of distinct rows `f u ≠ [n]`. -/
def orderedRank {n : ℕ} (f : PrefixTable n) : ℕ :=
  (distinctImages f).card

/-- Prefix layer `PL_f(u)`: number of strictly smaller proper images of `f` below `f u`. -/
def player {n : ℕ} (f : PrefixTable n) (u : Fin n) : ℕ :=
  ((distinctImages f).filter (· ⊂ f u)).card

/-- Suffix layer `SL_f(v)`: number of proper images of `f` not containing `v`. -/
def slayer {n : ℕ} (f : PrefixTable n) (v : Fin n) : ℕ :=
  ((distinctImages f).filter (v ∉ ·)).card

/-- Prefix layer never exceeds `orderedRank f`. -/
theorem player_le_orderedRank {n : ℕ} (f : PrefixTable n) (u : Fin n) :
    player f u ≤ orderedRank f :=
  Finset.card_filter_le _ _

/-- Suffix layer never exceeds `orderedRank f`. -/
theorem slayer_le_orderedRank {n : ℕ} (f : PrefixTable n) (v : Fin n) :
    slayer f v ≤ orderedRank f :=
  Finset.card_filter_le _ _

/-- `player f u = orderedRank f` iff `f u = Finset.univ`. -/
theorem player_eq_orderedRank_iff {n : ℕ} (f : PrefixTable n) (u : Fin n) :
    player f u = orderedRank f ↔ f u = Finset.univ := by
  constructor
  · intro h
    have hsub : (distinctImages f).filter (· ⊂ f u) = distinctImages f :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
    by_contra hne
    have hmem : f u ∈ distinctImages f :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
    have hlt := (Finset.mem_filter.mp (hsub ▸ hmem)).2
    exact (lt_irrefl _) hlt
  · intro huniv
    have hsub : (distinctImages f).filter (· ⊂ f u) = distinctImages f := by
      refine Finset.filter_true_of_mem (fun S hS => ?_)
      rw [huniv]
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, (Finset.mem_erase.mp hS).1⟩
    simp [player, orderedRank, hsub]

/-- `player f u < orderedRank f` iff `f u ≠ Finset.univ`. -/
theorem player_lt_orderedRank_iff {n : ℕ} (f : PrefixTable n) (u : Fin n) :
    player f u < orderedRank f ↔ f u ≠ Finset.univ := by
  have hle := player_le_orderedRank f u
  have hiff := player_eq_orderedRank_iff f u
  exact ⟨fun h heq => absurd (hiff.mpr heq) (ne_of_lt h),
    fun hne => lt_of_le_of_ne hle (fun heq => hne (hiff.mp heq))⟩

/-- For an ordered prefix table `f`, prefix-layer order coincides with subset inclusion. -/
theorem player_le_iff_subset {n : ℕ} (f : PrefixTable n) (hf : IsOrderedPrefix f) (u₁ u₂ : Fin n) :
    player f u₁ ≤ player f u₂ ↔ f u₁ ⊆ f u₂ := by
  have htot := (isOrderedPrefix_iff_subset_total f).mp hf
  constructor
  · intro hle
    rcases htot u₁ u₂ with h12 | h21
    · exact h12
    · by_cases heq : f u₂ = f u₁
      · rw [heq]
      · have hss : f u₂ ⊂ f u₁ := Finset.ssubset_iff_subset_ne.mpr ⟨h21, heq⟩
        have hlt : player f u₂ < player f u₁ := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro S hS
            rw [Finset.mem_filter] at hS ⊢
            exact ⟨hS.1, lt_trans hS.2 hss⟩
          · intro heqf
            have hne2 : f u₂ ≠ Finset.univ := by
              intro hu2
              have : f u₁ ⊆ f u₂ := hu2 ▸ Finset.subset_univ _
              exact heq (Finset.Subset.antisymm h21 this)
            have hmem2 : f u₂ ∈ distinctImages f :=
              Finset.mem_erase.mpr ⟨hne2, Finset.mem_image_of_mem _ (Finset.mem_univ u₂)⟩
            have hmem_in : f u₂ ∈ (distinctImages f).filter (· ⊂ f u₁) :=
              Finset.mem_filter.mpr ⟨hmem2, hss⟩
            rw [← heqf, Finset.mem_filter] at hmem_in
            exact (lt_irrefl _) hmem_in.2
        omega
  · intro hsub
    refine Finset.card_le_card (fun S hS => ?_)
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, Finset.ssubset_of_ssubset_of_subset hS.2 hsub⟩

/-- For an ordered prefix table `f`, `player f u₁ = player f u₂` iff `f u₁ = f u₂`. -/
theorem player_eq_iff_eq {n : ℕ} (f : PrefixTable n) (hf : IsOrderedPrefix f) (u₁ u₂ : Fin n) :
    player f u₁ = player f u₂ ↔ f u₁ = f u₂ := by
  constructor
  · intro heq
    exact Finset.Subset.antisymm
      ((player_le_iff_subset f hf u₁ u₂).mp heq.le)
      ((player_le_iff_subset f hf u₂ u₁).mp heq.ge)
  · intro heq; simp [player, heq]

/-- Layer membership equivalence: `v ∈ f u ↔ slayer f v ≤ player f u`. -/
theorem mem_iff_slayer_le_player {n : ℕ} (f : PrefixTable n) (hf : IsOrderedPrefix f)
    (u v : Fin n) : v ∈ f u ↔ slayer f v ≤ player f u := by
  have htot := (isOrderedPrefix_iff_subset_total f).mp hf
  constructor
  · intro hvu
    refine Finset.card_le_card (fun S hS => ?_)
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨hS.1, ?_⟩
    obtain ⟨_, hSimg⟩ := Finset.mem_erase.mp hS.1
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hSimg
    rcases htot w u with hwu | huw
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hwu, fun heq => hS.2 (heq ▸ hvu)⟩
    · exact absurd (huw hvu) hS.2
  · intro hle
    by_contra hnot
    have hne : f u ≠ Finset.univ := fun huniv => hnot (huniv ▸ Finset.mem_univ v)
    have hmem : f u ∈ distinctImages f :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
    have hss : (distinctImages f).filter (· ⊂ f u) ⊂ (distinctImages f).filter (v ∉ ·) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun S hS => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter] at hS ⊢
        exact ⟨hS.1, fun hvS => hnot (hS.2.subset hvS)⟩
      · have h1 : f u ∈ (distinctImages f).filter (v ∉ ·) := Finset.mem_filter.mpr ⟨hmem, hnot⟩
        rw [← heq, Finset.mem_filter] at h1
        exact (lt_irrefl _) h1.2
    exact absurd hle (Nat.not_le_of_gt (Finset.card_lt_card hss))

/-- The starting state `f.startState` always lies in prefix layer `0`. -/
theorem player_startState {n : ℕ} (f : PrefixTable n) :
    player f f.startState = 0 := by
  have hemp : (distinctImages f).filter (· ⊂ f f.startState) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro S hS hss
    obtain ⟨_, hSimg⟩ := Finset.mem_erase.mp hS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hSimg
    exact absurd (f.startState_subset j) (not_le_of_gt hss)
  simp [player, hemp]

/-- Every layer `0 ≤ i < orderedRank f` is occupied by at least one prefix state `u`. -/
theorem exists_player_eq {n : ℕ} (f : PrefixTable n) (hf : IsOrderedPrefix f)
    {i : ℕ} (hi : i < orderedRank f) : ∃ u : Fin n, player f u = i := by
  let idx : { S : Finset (Fin n) // S ∈ distinctImages f } → Fin (orderedRank f) :=
    fun S => ⟨((distinctImages f).filter (· ⊂ S.1)).card, by
      have hsub : (distinctImages f).filter (· ⊂ S.1) ⊂ distinctImages f :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
          let s0 : Finset (Fin n) := S.1
          have hmem : s0 ∈ distinctImages f := S.2
          rw [← heq] at hmem
          exact (lt_irrefl _) (Finset.mem_filter.mp hmem).2⟩
      exact Finset.card_lt_card hsub⟩
  have hinj : Function.Injective idx := by
    rintro ⟨S₁, hS1⟩ ⟨S₂, hS2⟩ heq
    have hcard : ((distinctImages f).filter (· ⊂ S₁)).card =
        ((distinctImages f).filter (· ⊂ S₂)).card := congrArg Fin.val heq
    obtain ⟨_, h1img⟩ := Finset.mem_erase.mp hS1
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1img
    obtain ⟨_, h2img⟩ := Finset.mem_erase.mp hS2
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp h2img
    have hpeq : player f u₁ = player f u₂ := hcard
    exact Subtype.ext ((player_eq_iff_eq f hf u₁ u₂).mp hpeq)
  have hbij : Function.Bijective idx :=
    (Fintype.bijective_iff_injective_and_card idx).mpr
      ⟨hinj, by rw [Fintype.card_coe, Fintype.card_fin]; rfl⟩
  obtain ⟨⟨S, hS⟩, hidx⟩ := hbij.2 ⟨i, hi⟩
  obtain ⟨_, hSimg⟩ := Finset.mem_erase.mp hS
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hSimg
  exact ⟨u, congrArg Fin.val hidx⟩

/-- Every nonzero suffix layer `j + 1` (`j < orderedRank f`) contains at least one element `v`. -/
theorem exists_slayer_eq_succ {n : ℕ} (f : PrefixTable n) (hf : IsOrderedPrefix f)
    {j : ℕ} (hj : j < orderedRank f) : ∃ v : Fin n, slayer f v = j + 1 := by
  obtain ⟨u, hu⟩ := exists_player_eq f hf hj
  have hne_univ : f u ≠ Finset.univ := (player_lt_orderedRank_iff f u).mp (hu ▸ hj)
  by_cases hj1 : j + 1 < orderedRank f
  · obtain ⟨u', hu'⟩ := exists_player_eq f hf hj1
    have hss : f u ⊂ f u' := by
      have hle : f u ⊆ f u' := (player_le_iff_subset f hf u u').mp (by omega)
      have hne : f u ≠ f u' := fun h => by
        have := (player_eq_iff_eq f hf u u').mpr h; omega
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hle, hne⟩
    obtain ⟨v, hvu', hvnu⟩ := Finset.not_subset.mp (not_le_of_gt hss)
    have h1 : slayer f v ≤ j + 1 := hu' ▸ (mem_iff_slayer_le_player f hf u' v).mp hvu'
    have h2 : ¬ (slayer f v ≤ j) := fun h =>
      hvnu ((mem_iff_slayer_le_player f hf u v).mpr (hu ▸ h))
    exact ⟨v, by omega⟩
  · obtain ⟨v, _, hvnu⟩ := Finset.not_subset.mp (fun h => hne_univ (Finset.eq_univ_iff_forall.mpr
      (fun x => h (Finset.mem_univ x))))
    have h1 : slayer f v ≤ orderedRank f := slayer_le_orderedRank f v
    have h2 : ¬ (slayer f v ≤ j) := fun h =>
      hvnu ((mem_iff_slayer_le_player f hf u v).mpr (hu ▸ h))
    exact ⟨v, by omega⟩

/-- For `n ≥ 1`, every ordered prefix table has `orderedRank f < n`. -/
theorem orderedRank_lt_of_pos {n : ℕ} (hn : 0 < n) (f : PrefixTable n) (hf : IsOrderedPrefix f) :
    orderedRank f < n := by
  let S₀ := f f.startState
  have hS0 : S₀.Nonempty := f.nonempty' f.startState
  let pick : Fin (orderedRank f) → { v : Fin n // v ∉ S₀ } := fun j =>
    let v := Classical.choose (exists_slayer_eq_succ f hf j.isLt)
    ⟨v, fun hvS0 => by
      have hv := Classical.choose_spec (exists_slayer_eq_succ f hf j.isLt)
      have hle := (mem_iff_slayer_le_player f hf f.startState v).mp hvS0
      change slayer f v ≤ player f f.startState at hle
      rw [player_startState, hv] at hle
      omega⟩
  have hinj : Function.Injective pick := by
    intro j₁ j₂ heq
    have h1 := Classical.choose_spec (exists_slayer_eq_succ f hf j₁.isLt)
    have h2 := Classical.choose_spec (exists_slayer_eq_succ f hf j₂.isLt)
    have hveq : (pick j₁).1 = (pick j₂).1 := congrArg Subtype.val heq
    dsimp only [pick] at hveq
    rw [hveq, h2] at h1
    exact Fin.ext (by omega)
  have hle : orderedRank f ≤ Fintype.card { v : Fin n // v ∉ S₀ } := by
    simpa using Fintype.card_le_of_injective pick hinj
  have hcard : Fintype.card { v : Fin n // v ∉ S₀ } = n - S₀.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hpos : 1 ≤ S₀.card := Finset.Nonempty.card_pos hS0
  omega

/-- **Lemma 5 (`ordered_prefix_table_rank_lemma`):** The combinatorial rank `orderedRank f`
equals the `ℚ`-rank of the complement matrix `J - M(f)` (`1` iff `j ∉ f i`). -/
theorem orderedRank_eq_complement_matrix_rank {n : ℕ} (f : PrefixTable n)
    (hf : IsOrderedPrefix f) :
    orderedRank f = (Matrix.of (fun i j : Fin n => if j ∈ f i then (0 : ℚ) else 1)).rank := by
  let A : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of (fun i j : Fin n => if j ∈ f i then (0 : ℚ) else 1)
  apply le_antisymm
  · by_cases hk : orderedRank f = 0
    · simp [hk]
    · let u : Fin (orderedRank f) → Fin n := fun i =>
        Classical.choose (exists_player_eq f hf i.isLt)
      let v : Fin (orderedRank f) → Fin n := fun j =>
        Classical.choose (exists_slayer_eq_succ f hf j.isLt)
      let sub : Matrix (Fin (orderedRank f)) (Fin (orderedRank f)) ℚ := A.submatrix u v
      have hsub_tri : sub.IsUpperTriangular := by
        intro i j hij
        have hu := Classical.choose_spec (exists_player_eq f hf i.isLt)
        have hv := Classical.choose_spec (exists_slayer_eq_succ f hf j.isLt)
        have hmem : v j ∈ f (u i) := by
          rw [mem_iff_slayer_le_player f hf]
          change slayer f (Classical.choose _) ≤ player f (Classical.choose _)
          rw [hu, hv]
          exact hij
        simp [sub, A, hmem]
      have hdiag : ∀ i : Fin (orderedRank f), sub i i = 1 := by
        intro i
        have hu := Classical.choose_spec (exists_player_eq f hf i.isLt)
        have hv := Classical.choose_spec (exists_slayer_eq_succ f hf i.isLt)
        have hnmem : v i ∉ f (u i) := by
          rw [mem_iff_slayer_le_player f hf]
          change ¬ (slayer f (Classical.choose _) ≤ player f (Classical.choose _))
          rw [hu, hv]
          omega
        simp [sub, A, hnmem]
      have hdet : sub.det ≠ 0 := by
        rw [Matrix.det_of_isUpperTriangular hsub_tri]
        simp [hdiag]
      have hrank_sub : sub.rank = orderedRank f := by
        simpa using Matrix.rank_of_det_ne_zero hdet
      exact hrank_sub ▸ Matrix.rank_submatrix_le A u v
  · rw [Matrix.rank_eq_finrank_span_row]
    let rowOf : Finset (Fin n) → (Fin n → ℚ) := fun S j => if j ∈ S then 0 else 1
    have hspan_le : Submodule.span ℚ (Set.range A.row) ≤
        Submodule.span ℚ (rowOf '' (distinctImages f : Set (Finset (Fin n)))) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : f i = Finset.univ
      · have h0 : A.row i = 0 := by
          ext j; simp [A, hi]
        rw [h0]
        exact Submodule.zero_mem _
      · have hmem : f i ∈ distinctImages f :=
          Finset.mem_erase.mpr ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have heq : A.row i = rowOf (f i) := by ext j; rfl
        rw [heq]
        exact Submodule.subset_span ⟨f i, hmem, rfl⟩
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range A.row))
        ≤ Module.finrank ℚ (Submodule.span ℚ (rowOf '' (distinctImages f : Set (Finset (Fin n))))) :=
          Submodule.finrank_mono hspan_le
      _ ≤ ((distinctImages f).image rowOf).card := by
          rw [← Finset.coe_image]
          simpa using finrank_span_le_card (R := ℚ)
            (((distinctImages f).image rowOf : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))
      _ ≤ (distinctImages f).card := Finset.card_image_le

/-! ## Section 3: Linear Independence of Ordered Prefix Rows (Lemma 6, Theorem 2, Corollary 1) -/

section LinearIndependence

/-- Layer breakthrough predicate: `f` breaks through layer `i` of `f₀` if some state `u` with
`player f₀ u ≤ i` maps under `f` to some vertex `v` with `slayer f₀ v > i`. -/
def BreaksThrough {n : ℕ} (f₀ f : PrefixTable n) (i : ℕ) : Prop :=
  ∃ u : Fin n, player f₀ u ≤ i ∧ ∃ v ∈ f u, i < slayer f₀ v

/-- Decidability of `BreaksThrough`. -/
instance decidableBreaksThrough {n : ℕ} (f₀ f : PrefixTable n) (i : ℕ) :
    Decidable (BreaksThrough f₀ f i) :=
  inferInstanceAs (Decidable (∃ u : Fin n, player f₀ u ≤ i ∧ ∃ v ∈ f u, i < slayer f₀ v))

/-- Layer drop-down predicate: `f` drops down at layer `i` of `f₀` if every state `u` with
`player f₀ u ≤ i` maps under `f` strictly below suffix layer `i` (`slayer f₀ v < i`). -/
def DropsDown {n : ℕ} (f₀ f : PrefixTable n) (i : ℕ) : Prop :=
  ∀ u : Fin n, player f₀ u ≤ i → ∀ v ∈ f u, slayer f₀ v < i

/-- Decidability of `DropsDown`. -/
instance decidableDropsDown {n : ℕ} (f₀ f : PrefixTable n) (i : ℕ) :
    Decidable (DropsDown f₀ f i) :=
  inferInstanceAs (Decidable (∀ u : Fin n, player f₀ u ≤ i → ∀ v ∈ f u, slayer f₀ v < i))

/-- The set `α(f) ⊆ {0, ..., orderedRank f₀ - 1}` of prefix layers of `f₀` at which `f` breaks
through. -/
def breakthroughSet {n : ℕ} (f₀ f : PrefixTable n) : Finset ℕ :=
  (Finset.range (orderedRank f₀)).filter (BreaksThrough f₀ f)

private def profileCount {n : ℕ} (f : PrefixTable n) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => (f u).card ≤ t)).card

private def profileWeight {n : ℕ} (f : PrefixTable n) : ℕ :=
  ∑ t ∈ Finset.range (n + 1), (n + 1) ^ (n - t) * profileCount f t

private theorem profileCount_le {n : ℕ} (f : PrefixTable n) (t : ℕ) :
    profileCount f t ≤ n := by
  calc profileCount f t ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

private theorem base_tail_bound (n d : ℕ) :
    ∑ j ∈ Finset.range d, (n + 1) ^ j * n < (n + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ]
      calc (∑ j ∈ Finset.range d, (n + 1) ^ j * n) + (n + 1) ^ d * n
          < (n + 1) ^ d + (n + 1) ^ d * n := by linarith
        _ = (n + 1) ^ d * (n + 1) := by ring

private theorem profileWeight_lt_of_prefix_le {n : ℕ} {f₀ f : PrefixTable n} {T : ℕ}
    (hT : T ≤ n)
    (hle : ∀ t ≤ T, profileCount f₀ t ≤ profileCount f t)
    (hlt : profileCount f₀ T < profileCount f T) :
    profileWeight f₀ < profileWeight f := by
  let diff := (Finset.range (T + 1)).filter (fun t => profileCount f₀ t ≠ profileCount f t)
  have hdiff_ne : diff.Nonempty :=
    ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self T), ne_of_lt hlt⟩⟩
  let t₁ := diff.min' hdiff_ne
  have ht1_mem : t₁ ∈ diff := Finset.min'_mem diff hdiff_ne
  have ht1_le_T : t₁ ≤ T := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp ht1_mem).1
    omega
  have ht1_le_n : t₁ ≤ n := le_trans ht1_le_T hT
  have ht1_eq : ∀ t < t₁, profileCount f₀ t = profileCount f t := by
    intro t ht
    by_contra hne
    have hmem : t ∈ diff :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    exact absurd (Finset.min'_le diff t hmem) (Nat.not_le_of_gt ht)
  have ht1_lt : profileCount f₀ t₁ < profileCount f t₁ :=
    lt_of_le_of_ne (hle t₁ ht1_le_T) (Finset.mem_filter.mp ht1_mem).2
  let w : ℕ → ℕ := fun t => (n + 1) ^ (n - t)
  have hsplit : ∀ g : PrefixTable n,
      profileWeight g =
        (∑ t ∈ Finset.range t₁, w t * profileCount g t) +
        w t₁ * profileCount g t₁ +
        ∑ t ∈ Finset.Ico (t₁ + 1) (n + 1), w t * profileCount g t := by
    intro g
    unfold profileWeight
    have h1 : Finset.range (n + 1) = Finset.range (t₁ + 1) ∪ Finset.Ico (t₁ + 1) (n + 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (t₁ + 1)) (Finset.Ico (t₁ + 1) (n + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
  have hpre : ∑ t ∈ Finset.range t₁, w t * profileCount f₀ t =
      ∑ t ∈ Finset.range t₁, w t * profileCount f t := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [ht1_eq t (Finset.mem_range.mp ht)]
  have htail : ∑ t ∈ Finset.Ico (t₁ + 1) (n + 1), w t * profileCount f₀ t < w t₁ := by
    calc ∑ t ∈ Finset.Ico (t₁ + 1) (n + 1), w t * profileCount f₀ t
        ≤ ∑ t ∈ Finset.Ico (t₁ + 1) (n + 1), (n + 1) ^ (n - t) * n := by
          refine Finset.sum_le_sum (fun t _ => Nat.mul_le_mul_left _ (profileCount_le f₀ t))
      _ = ∑ j ∈ Finset.range (n - t₁), (n + 1) ^ j * n := by
          refine Finset.sum_nbij' (fun t => n - t) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_Ico] at ht
            rw [Finset.mem_range]
            omega
          · intro j hj
            rw [Finset.mem_range] at hj
            rw [Finset.mem_Ico]
            omega
          · intro t ht
            rw [Finset.mem_Ico] at ht
            omega
          · intro j hj
            rw [Finset.mem_range] at hj
            omega
          · intro t _
            rfl
      _ < (n + 1) ^ (n - t₁) := base_tail_bound n (n - t₁)
  have hmid : w t₁ * profileCount f₀ t₁ + w t₁ ≤ w t₁ * profileCount f t₁ := by
    calc w t₁ * profileCount f₀ t₁ + w t₁
        = w t₁ * (profileCount f₀ t₁ + 1) := by ring
      _ ≤ w t₁ * profileCount f t₁ := Nat.mul_le_mul_left _ ht1_lt
  rw [hsplit f₀, hsplit f, hpre]
  omega

private theorem alpha_empty_eq_f0 {n : ℕ} {f₀ f : PrefixTable n}
    (hf₀ : IsOrderedPrefix f₀) (hw : profileWeight f ≤ profileWeight f₀)
    (hemp : breakthroughSet f₀ f = ∅) :
    f = f₀ := by
  have hsub : ∀ u : Fin n, f u ⊆ f₀ u := by
    intro u v hvu
    by_cases hu : player f₀ u < orderedRank f₀
    · have hnbt : ¬ BreaksThrough f₀ f (player f₀ u) := by
        intro hbt
        have hmem : player f₀ u ∈ breakthroughSet f₀ f :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hbt⟩
        rw [hemp] at hmem
        simp at hmem
      have hle : slayer f₀ v ≤ player f₀ u := by
        by_contra hgt
        exact hnbt ⟨u, le_refl _, v, hvu, Nat.lt_of_not_le hgt⟩
      exact (mem_iff_slayer_le_player f₀ hf₀ u v).mpr hle
    · have heq : player f₀ u = orderedRank f₀ :=
        le_antisymm (player_le_orderedRank f₀ u) (Nat.le_of_not_lt hu)
      rw [player_eq_orderedRank_iff] at heq
      rw [heq]
      exact Finset.mem_univ v
  by_contra hne
  have hdiff : ∃ u : Fin n, (f u).card < (f₀ u).card := by
    by_contra hno
    push Not at hno
    apply hne
    ext u v
    have heq : f u = f₀ u := Finset.eq_of_subset_of_card_le (hsub u) (hno u)
    rw [heq]
  obtain ⟨u₀, hu₀⟩ := hdiff
  let T := (f u₀).card
  have hT : T ≤ n := by simpa [T] using (f u₀).card_le_univ
  have hle_cnt : ∀ t ≤ T, profileCount f₀ t ≤ profileCount f t := by
    intro t _
    refine Finset.card_le_card (fun u hu => ?_)
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ u, le_trans (Finset.card_le_card (hsub u)) hu.2⟩
  have hlt_cnt : profileCount f₀ T < profileCount f T := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩)
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ u, le_trans (Finset.card_le_card (hsub u)) hu.2⟩
    · have hu0_mem : u₀ ∈ Finset.univ.filter (fun u : Fin n => (f u).card ≤ T) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, le_refl _⟩
      rw [← heq, Finset.mem_filter] at hu0_mem
      omega
  exact absurd (profileWeight_lt_of_prefix_le hT hle_cnt hlt_cnt) (Nat.not_lt_of_ge hw)

/-- **Lemma 6 (`divergence_breakthrough`):** Every `f ≠ f₀` whose `profileWeight` does not
exceed `f₀` breaks through in `f₀` strictly below the earliest drop-down layer `m ≤ orderedRank f₀`
(with `m = orderedRank f₀` when no layer `< orderedRank f₀` drops down). -/
theorem divergence_breakthrough {n : ℕ} {f₀ f : PrefixTable n}
    (hf₀ : IsOrderedPrefix f₀) (hw : profileWeight f ≤ profileWeight f₀) (hne : f ≠ f₀) :
    ∃ m ≤ orderedRank f₀,
      (m < orderedRank f₀ → DropsDown f₀ f m) ∧
      (∀ j < m, ¬ DropsDown f₀ f j) ∧
      ((breakthroughSet f₀ f) ∩ Finset.range m).Nonempty := by
  let D := (Finset.range (orderedRank f₀)).filter (DropsDown f₀ f)
  by_cases hD : D.Nonempty
  · let m := D.min' hD
    have hm_mem : m ∈ D := Finset.min'_mem D hD
    have hm_lt : m < orderedRank f₀ := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_dd : DropsDown f₀ f m := (Finset.mem_filter.mp hm_mem).2
    have hmin : ∀ j < m, ¬ DropsDown f₀ f j := by
      intro j hj hdd
      have hj_mem : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hj hm_lt), hdd⟩
      exact absurd (Finset.min'_le D j hj_mem) (Nat.not_le_of_gt hj)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      obtain ⟨v, hv⟩ := f.nonempty' f₀.startState
      have hbad := hm_dd f₀.startState (by rw [player_startState, hm0]) v hv
      omega
    have hbt_ne : ((breakthroughSet f₀ f) ∩ Finset.range m).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub_lt : ∀ u : Fin n, player f₀ u < m → f u ⊆ f₀ u := by
        intro u hu v hvu
        have hnbt : ¬ BreaksThrough f₀ f (player f₀ u) := by
          intro hbt
          have hmem : player f₀ u ∈ (breakthroughSet f₀ f) ∩ Finset.range m :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (lt_trans hu hm_lt), hbt⟩, Finset.mem_range.mpr hu⟩
          rw [hemp] at hmem
          simp at hmem
        have hle : slayer f₀ v ≤ player f₀ u := by
          by_contra hgt
          exact hnbt ⟨u, le_refl _, v, hvu, Nat.lt_of_not_le hgt⟩
        exact (mem_iff_slayer_le_player f₀ hf₀ u v).mpr hle
      obtain ⟨wstar, hwstar⟩ := exists_player_eq f₀ hf₀ (show m - 1 < orderedRank f₀ by omega)
      obtain ⟨ustar, hustar⟩ := exists_player_eq f₀ hf₀ hm_lt
      let T := (f₀ wstar).card
      have hT : T ≤ n := by simpa [T] using (f₀ wstar).card_le_univ
      have hle_cnt : ∀ t ≤ T, profileCount f₀ t ≤ profileCount f t := by
        intro t ht
        refine Finset.card_le_card (fun u hu => ?_)
        rw [Finset.mem_filter] at hu ⊢
        have hu_lt : player f₀ u < m := by
          by_contra hge
          have hle_p : player f₀ wstar ≤ player f₀ u := by omega
          have hss : f₀ wstar ⊂ f₀ u := Finset.ssubset_iff_subset_ne.mpr
            ⟨(player_le_iff_subset f₀ hf₀ wstar u).mp hle_p, fun heq => by
              have := (player_eq_iff_eq f₀ hf₀ wstar u).mpr heq; omega⟩
          have hcard : T < (f₀ u).card := Finset.card_lt_card hss
          omega
        exact ⟨Finset.mem_univ u, le_trans (Finset.card_le_card (hsub_lt u hu_lt)) hu.2⟩
      have hlt_cnt : profileCount f₀ T < profileCount f T := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩)
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          have hu_lt : player f₀ u < m := by
            by_contra hge
            have hle_p : player f₀ wstar ≤ player f₀ u := by omega
            have hss : f₀ wstar ⊂ f₀ u := Finset.ssubset_iff_subset_ne.mpr
              ⟨(player_le_iff_subset f₀ hf₀ wstar u).mp hle_p, fun heq' => by
                have := (player_eq_iff_eq f₀ hf₀ wstar u).mpr heq'; omega⟩
            have hcard : T < (f₀ u).card := Finset.card_lt_card hss
            omega
          exact ⟨Finset.mem_univ u, le_trans (Finset.card_le_card (hsub_lt u hu_lt)) hu.2⟩
        · have hustar_sub : f ustar ⊆ f₀ wstar := by
            intro v hv
            have hsl := hm_dd ustar (by rw [hustar]) v hv
            rw [mem_iff_slayer_le_player f₀ hf₀ wstar v, hwstar]
            omega
          have hustar_mem : ustar ∈ Finset.univ.filter (fun u : Fin n => (f u).card ≤ T) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ ustar, Finset.card_le_card hustar_sub⟩
          rw [← heq, Finset.mem_filter] at hustar_mem
          have hss : f₀ wstar ⊂ f₀ ustar := Finset.ssubset_iff_subset_ne.mpr
            ⟨(player_le_iff_subset f₀ hf₀ wstar ustar).mp (by omega), fun heq' => by
              have := (player_eq_iff_eq f₀ hf₀ wstar ustar).mpr heq'; omega⟩
          have hcard : T < (f₀ ustar).card := Finset.card_lt_card hss
          omega
      exact absurd (profileWeight_lt_of_prefix_le hT hle_cnt hlt_cnt) (Nat.not_lt_of_ge hw)
    exact ⟨m, le_of_lt hm_lt, fun _ => hm_dd, hmin, hbt_ne⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    have hnd : ∀ j < orderedRank f₀, ¬ DropsDown f₀ f j := by
      intro j hj hdd
      have hj_mem : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hdd⟩
      rw [hD] at hj_mem
      simp at hj_mem
    have hbt_ne : (breakthroughSet f₀ f).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hne (alpha_empty_eq_f0 hf₀ hw hemp)
    exact ⟨orderedRank f₀, le_refl _, fun hlt => absurd hlt (lt_irrefl _), hnd,
      Finset.Nonempty.mono (fun x hx => Finset.mem_inter.mpr ⟨hx, (Finset.mem_filter.mp hx).1⟩)
        hbt_ne⟩

/-- The layer-separating suffix table `g_I` parameterized by a set `I ⊆ range (orderedRank f₀)`
of active barrier layers of an ordered prefix table `f₀`. -/
def layerSuffixTable {n : ℕ} (f₀ : PrefixTable n) (hf₀ : IsOrderedPrefix f₀)
    (I : Finset ℕ) (hI : I ⊆ Finset.range (orderedRank f₀)) : SuffixTable n where
  toFun := fun v =>
    if ∀ i ∈ I, i < slayer f₀ v then none
    else if slayer f₀ v ∈ I then some (Finset.univ.filter (fun u : Fin n => player f₀ u ≤ slayer f₀ v))
    else some (Finset.univ.filter (fun u : Fin n => player f₀ u ≤ slayer f₀ v + 1))
  has_accept' := by
    by_cases hk : orderedRank f₀ = 0
    · have hI_emp : I = ∅ := by
        rw [hk, Finset.range_zero] at hI
        exact Finset.subset_empty.mp hI
      refine ⟨f₀.startState, ?_⟩
      have hcond : ∀ i ∈ I, i < slayer f₀ f₀.startState := by simp [hI_emp]
      change (if ∀ i ∈ I, i < slayer f₀ f₀.startState then (none : Option (Finset (Fin n)))
        else if slayer f₀ f₀.startState ∈ I then
          some (Finset.univ.filter (fun u : Fin n => player f₀ u ≤ slayer f₀ f₀.startState))
        else some (Finset.univ.filter (fun u : Fin n => player f₀ u ≤ slayer f₀ f₀.startState + 1))).isNone =
          true
      split_ifs; rfl
    · have hk_pos : 0 < orderedRank f₀ := Nat.pos_of_ne_zero hk
      obtain ⟨v, hv⟩ := exists_slayer_eq_succ f₀ hf₀ (show orderedRank f₀ - 1 < orderedRank f₀ by omega)
      have hv_eq : slayer f₀ v = orderedRank f₀ := by omega
      have hcond : ∀ i ∈ I, i < slayer f₀ v := by
        intro i hi
        rw [hv_eq]
        exact Finset.mem_range.mp (hI hi)
      refine ⟨v, ?_⟩
      split_ifs; rfl

/-- **Claim 1:** `v ∈ (layerSuffixTable f₀ hf₀ I hI).acceptSet` iff `∀ i ∈ I, i < slayer f₀ v`. -/
theorem acceptSet_layerSuffixTable {n : ℕ} (f₀ : PrefixTable n) (hf₀ : IsOrderedPrefix f₀)
    (I : Finset ℕ) (hI : I ⊆ Finset.range (orderedRank f₀)) (v : Fin n) :
    v ∈ (layerSuffixTable f₀ hf₀ I hI).acceptSet ↔ ∀ i ∈ I, i < slayer f₀ v := by
  rw [SuffixTable.mem_acceptSet_iff]
  unfold layerSuffixTable
  simp only
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩
  · exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩

/-- Reversed step helper on `BipGraph.ReachLSteps`: every nonempty reach path ends with an `(L→R, R→L)`
step from some penultimate vertex. -/
theorem reachLSteps_exists_snoc {U V : Type} {G : BipGraph U V} {m : ℕ} {s u : U}
    (h : G.ReachLSteps (m + 1) s u) :
    ∃ u' v, G.ReachLSteps m s u' ∧ v ∈ G.lr u' ∧ u ∈ G.rl v := by
  induction m generalizing s with
  | zero =>
      cases h with
      | @step _ _ u₁ _ v h1 h2 hrest =>
          cases hrest
          exact ⟨s, v, BipGraph.ReachLSteps.zero s, h1, h2⟩
  | succ m ih =>
      cases h with
      | @step _ _ u₁ _ v₀ h1 h2 hrest =>
          obtain ⟨u', v, hr', hv', hu'⟩ := ih hrest
          exact ⟨u', v, BipGraph.ReachLSteps.step h1 h2 hr', hv', hu'⟩

private theorem reachLSteps_invariant {n : ℕ} {f f₀ : PrefixTable n} (hf₀ : IsOrderedPrefix f₀)
    {I : Finset ℕ} (hI : I ⊆ Finset.range (orderedRank f₀)) {i : ℕ}
    (hnot_drop_step : ∀ u v w, (u = f.startState ∨ player f₀ u ≤ i) → v ∈ f u →
      w ∈ (layerSuffixTable f₀ hf₀ I hI).targets v → player f₀ w ≤ i)
    {k : ℕ} {u : Fin n} (hr : (tableGraph f (layerSuffixTable f₀ hf₀ I hI)).ReachLSteps k f.startState u) :
    u = f.startState ∨ player f₀ u ≤ i := by
  let gI := layerSuffixTable f₀ hf₀ I hI
  suffices ∀ (k : ℕ) (s u : Fin n),
      (s = f.startState ∨ player f₀ s ≤ i) →
      (tableGraph f gI).ReachLSteps k s u →
      u = f.startState ∨ player f₀ u ≤ i from
    this k f.startState u (Or.inl rfl) hr
  intro k₀ s₀ u₀ hs hreach
  induction hreach with
  | zero _ => exact hs
  | @step _ s₁ u₁ u₂ v h1 h2 _ ih =>
      apply ih
      right
      exact hnot_drop_step s₁ v u₁ hs h1 h2

/-- **Claim 2 (`dropsDown_tableAccepts_false`):** If `f` drops down at a layer `i ≤ m` for some
`m ∈ I`, then `tableAccepts f (layerSuffixTable f₀ hf₀ I hI)` is false. -/
theorem dropsDown_tableAccepts_false {n : ℕ} {f f₀ : PrefixTable n} (hf₀ : IsOrderedPrefix f₀)
    {I : Finset ℕ} (hI : I ⊆ Finset.range (orderedRank f₀)) {i m : ℕ}
    (hmI : m ∈ I) (him : i ≤ m) (hdd : DropsDown f₀ f i) :
    ¬ tableAccepts f (layerSuffixTable f₀ hf₀ I hI) := by
  let gI := layerSuffixTable f₀ hf₀ I hI
  have hlt_v : ∀ {u v : Fin n}, (u = f.startState ∨ player f₀ u ≤ i) → v ∈ f u → slayer f₀ v < i := by
    intro u v hu hv
    rcases hu with rfl | hpu
    · exact hdd f₀.startState (by rw [player_startState]; exact Nat.zero_le i)
        v (f.startState_subset f₀.startState hv)
    · exact hdd u hpu v hv
  have hinv : ∀ {k : ℕ} {u : Fin n}, (tableGraph f gI).ReachLSteps k f.startState u →
      u = f.startState ∨ player f₀ u ≤ i := by
    intro k u hr
    refine reachLSteps_invariant hf₀ hI (fun u' v w hu' hvu hwg => ?_) hr
    have hsl : slayer f₀ v < i := hlt_v hu' hvu
    have hna : v ∉ gI.acceptSet := by
      rw [acceptSet_layerSuffixTable]
      intro hall
      have hlt := hall m hmI
      omega
    rw [SuffixTable.mem_acceptSet_iff] at hna
    have htargets : gI.targets v =
        (if slayer f₀ v ∈ I then Finset.univ.filter (fun z => player f₀ z ≤ slayer f₀ v)
        else Finset.univ.filter (fun z => player f₀ z ≤ slayer f₀ v + 1)) := by
      have hna' : ¬ ∀ j ∈ I, j < slayer f₀ v := by
        intro hall
        have hlt := hall m hmI
        omega
      unfold gI SuffixTable.targets layerSuffixTable
      simp only [hna', ↓reduceIte]
      split_ifs <;> rfl
    rw [htargets] at hwg
    split_ifs at hwg
    · have := (Finset.mem_filter.mp hwg).2; omega
    · have := (Finset.mem_filter.mp hwg).2; omega
  rintro ⟨k, u, v, hr, hvu, hacc⟩
  have hsl : slayer f₀ v < i := hlt_v (hinv hr) hvu
  rw [acceptSet_layerSuffixTable] at hacc
  have := hacc m hmI
  omega

/-- **Claim 3 (`not_dropsDown_tableAccepts_iff`):** When `f` does not drop down at any layer `j`
at or below any element of `I`, `tableAccepts f (layerSuffixTable f₀ hf₀ I hI)` holds iff
`I ⊆ breakthroughSet f₀ f`. -/
theorem not_dropsDown_tableAccepts_iff {n : ℕ} {f f₀ : PrefixTable n} (hf₀ : IsOrderedPrefix f₀)
    {I : Finset ℕ} (hI : I ⊆ Finset.range (orderedRank f₀))
    (hnd : ∀ j, (∃ m ∈ I, j ≤ m) → ¬ DropsDown f₀ f j) :
    tableAccepts f (layerSuffixTable f₀ hf₀ I hI) ↔ I ⊆ breakthroughSet f₀ f := by
  classical
  let gI := layerSuffixTable f₀ hf₀ I hI
  constructor
  · intro hacc i hiI
    refine Finset.mem_filter.mpr ⟨hI hiI, ?_⟩
    by_contra hnbt
    have hstep : ∀ u, player f₀ u ≤ i → ∀ v ∈ f u, slayer f₀ v ≤ i := by
      intro u hu v hv
      by_contra hgt
      exact hnbt ⟨u, hu, v, hv, Nat.lt_of_not_le hgt⟩
    have hinv_v : ∀ {u v : Fin n}, (u = f.startState ∨ player f₀ u ≤ i) → v ∈ f u → slayer f₀ v ≤ i := by
      intro u v hu hv
      rcases hu with rfl | hpu
      · exact hstep f₀.startState (by rw [player_startState]; exact Nat.zero_le i)
          v (f.startState_subset f₀.startState hv)
      · exact hstep u hpu v hv
    have hinv : ∀ {k : ℕ} {u : Fin n}, (tableGraph f gI).ReachLSteps k f.startState u →
        u = f.startState ∨ player f₀ u ≤ i := by
      intro k u hr
      refine reachLSteps_invariant hf₀ hI (fun u' v w hu' hvu hwg => ?_) hr
      have hsl : slayer f₀ v ≤ i := hinv_v hu' hvu
      have hna : ¬ ∀ j ∈ I, j < slayer f₀ v := fun hall => by
        have := hall i hiI; omega
      have htargets : gI.targets v =
          (if slayer f₀ v ∈ I then Finset.univ.filter (fun z => player f₀ z ≤ slayer f₀ v)
          else Finset.univ.filter (fun z => player f₀ z ≤ slayer f₀ v + 1)) := by
        unfold gI SuffixTable.targets layerSuffixTable
        simp only [hna, ↓reduceIte]
        split_ifs <;> rfl
      rw [htargets] at hwg
      split_ifs at hwg with hmem
      · exact le_trans (Finset.mem_filter.mp hwg).2 hsl
      · have hsl_lt : slayer f₀ v < i := lt_of_le_of_ne hsl (fun heq => hmem (heq ▸ hiI))
        exact le_trans (Finset.mem_filter.mp hwg).2 hsl_lt
    obtain ⟨k, u, v, hr, hvu, hvacc⟩ := hacc
    have hsl := hinv_v (hinv hr) hvu
    rw [acceptSet_layerSuffixTable] at hvacc
    have := hvacc i hiI
    omega
  · intro hI_bt
    by_cases hI_emp : I = ∅
    · obtain ⟨v, hv⟩ := f.nonempty' f.startState
      refine ⟨0, f.startState, v, BipGraph.ReachLSteps.zero _, hv, ?_⟩
      rw [acceptSet_layerSuffixTable]
      simp [hI_emp]
    · have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI_emp
      let m := I.max' hI_ne
      have hm_mem : m ∈ I := Finset.max'_mem I hI_ne
      have hm_lt : m < orderedRank f₀ := Finset.mem_range.mp (hI hm_mem)
      by_contra hno
      let Ureach : Finset (Fin n) :=
        Finset.univ.filter (fun u => ∃ k, (tableGraph f gI).ReachLSteps k f.startState u)
      let V₀ : Finset (Fin n) :=
        Finset.univ.filter (fun v => ∃ u ∈ Ureach, v ∈ f u)
      let U₁ : Finset (Fin n) :=
        Finset.univ.filter (fun u => ∃ v ∈ V₀, u ∈ gI.targets v)
      have hUreach_start : f.startState ∈ Ureach :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, BipGraph.ReachLSteps.zero _⟩
      have hV0_ne : V₀.Nonempty := by
        obtain ⟨v, hv⟩ := f.nonempty' f.startState
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, f.startState, hUreach_start, hv⟩⟩
      have hV0_nacc : ∀ v ∈ V₀, v ∉ gI.acceptSet := by
        intro v hv hvacc
        obtain ⟨u, hu, hvu⟩ := (Finset.mem_filter.mp hv).2
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hu).2
        exact hno ⟨k, u, v, hk, hvu, hvacc⟩
      have hU1_sub_reach : U₁ ⊆ Ureach := by
        intro u₁ hu₁
        obtain ⟨v, hv, hu₁v⟩ := (Finset.mem_filter.mp hu₁).2
        obtain ⟨u, hu, hvu⟩ := (Finset.mem_filter.mp hv).2
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, k + 1, hk.snoc hvu hu₁v⟩
      have htargets_eq : ∀ v ∉ gI.acceptSet, ∃ b ≤ m,
          gI.targets v = Finset.univ.filter (fun u => player f₀ u ≤ b) ∧
          (slayer f₀ v ≤ b) ∧ (slayer f₀ v ∉ I → slayer f₀ v + 1 ≤ b) := by
        intro v hvna
        rw [acceptSet_layerSuffixTable] at hvna
        push Not at hvna
        obtain ⟨i₀, hi0I, hi0le⟩ := hvna
        have hi0_le_m : i₀ ≤ m := Finset.le_max' I i₀ hi0I
        by_cases hslI : slayer f₀ v ∈ I
        · refine ⟨slayer f₀ v, Finset.le_max' I _ hslI, ?_, le_refl _, fun h => absurd hslI h⟩
          have hna' : ¬ ∀ j ∈ I, j < slayer f₀ v := fun hall => by
            have := hall i₀ hi0I; omega
          unfold gI SuffixTable.targets layerSuffixTable
          simp only [hna', hslI, ↓reduceIte]
        · have hne : slayer f₀ v ≠ i₀ := fun heq => hslI (heq ▸ hi0I)
          refine ⟨slayer f₀ v + 1, by omega, ?_, Nat.le_succ _, fun _ => le_refl _⟩
          have hna' : ¬ ∀ j ∈ I, j < slayer f₀ v := fun hall => by
            have := hall i₀ hi0I; omega
          unfold gI SuffixTable.targets layerSuffixTable
          simp only [hna', hslI, ↓reduceIte]
      have hU1_ne : U₁.Nonempty := by
        obtain ⟨v₀, hv₀⟩ := hV0_ne
        obtain ⟨b, _, htb, _, _⟩ := htargets_eq v₀ (hV0_nacc v₀ hv₀)
        have hf0_in : f₀.startState ∈ gI.targets v₀ := by
          rw [htb, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [player_startState]; exact Nat.zero_le b⟩
        exact ⟨f₀.startState, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀, hv₀, hf0_in⟩⟩
      let rU := (U₁.image (player f₀)).max' (Finset.Nonempty.image hU1_ne _)
      have hrU_mem : rU ∈ U₁.image (player f₀) := Finset.max'_mem _ _
      obtain ⟨ustar, hustar_U1, hustar_eq⟩ := Finset.mem_image.mp hrU_mem
      have hrU_le_m : rU ≤ m := by
        obtain ⟨v, hv, huv⟩ := (Finset.mem_filter.mp hustar_U1).2
        obtain ⟨b, hbm, htb, _, _⟩ := htargets_eq v (hV0_nacc v hv)
        rw [htb, Finset.mem_filter] at huv
        omega
      have hrU_lt_k : rU < orderedRank f₀ := lt_of_le_of_lt hrU_le_m hm_lt
      have hU1_eq : U₁ = Finset.univ.filter (fun u => player f₀ u ≤ rU) := by
        ext u
        simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, huv⟩
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hv, huv⟩))
        · intro hle
          obtain ⟨v, hv, huv⟩ := (Finset.mem_filter.mp hustar_U1).2
          obtain ⟨b, _, htb, _, _⟩ := htargets_eq v (hV0_nacc v hv)
          rw [htb, Finset.mem_filter] at huv
          have hu_in : u ∈ gI.targets v := by
            rw [htb, Finset.mem_filter]
            exact ⟨Finset.mem_univ u, by omega⟩
          exact ⟨v, hv, hu_in⟩
      have hex_step : ∃ u' : Fin n, player f₀ u' ≤ rU ∧ ∃ v' ∈ f u',
          (rU ∈ I → rU + 1 ≤ slayer f₀ v') ∧ (rU ∉ I → rU ≤ slayer f₀ v') := by
        by_cases hrI : rU ∈ I
        · obtain ⟨u', hu', v', hv', hsl⟩ :=
            (Finset.mem_filter.mp (hI_bt hrI)).2
          exact ⟨u', hu', v', hv', fun _ => hsl, fun h => absurd hrI h⟩
        · have hnd_r : ¬ DropsDown f₀ f rU := hnd rU ⟨m, hm_mem, hrU_le_m⟩
          unfold DropsDown at hnd_r
          push Not at hnd_r
          obtain ⟨u', hu', v', hv', hsl⟩ := hnd_r
          exact ⟨u', hu', v', hv', fun h => absurd h hrI, fun _ => hsl⟩
      obtain ⟨u', hu', v', hv', hgt1, hgt0⟩ := hex_step
      have hu'_reach : u' ∈ Ureach := hU1_sub_reach (by rw [hU1_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hu'⟩)
      have hv'_V0 : v' ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v', u', hu'_reach, hv'⟩
      have hv'_nacc : v' ∉ gI.acceptSet := hV0_nacc v' hv'_V0
      obtain ⟨b, _, htb, hsb1, hsb0⟩ := htargets_eq v' hv'_nacc
      have hb_ge : rU + 1 ≤ b := by
        by_cases hrI : rU ∈ I
        · exact le_trans (hgt1 hrI) hsb1
        · have hsl_ge := hgt0 hrI
          by_cases hslI : slayer f₀ v' ∈ I
          · have hsl_ne : slayer f₀ v' ≠ rU := fun heq => hrI (heq ▸ hslI)
            have hsl_gt : rU < slayer f₀ v' := lt_of_le_of_ne hsl_ge hsl_ne.symm
            omega
          · exact le_trans (Nat.succ_le_succ hsl_ge) (hsb0 hslI)
      by_cases hk1 : rU + 1 < orderedRank f₀
      · obtain ⟨u_next, hu_next⟩ := exists_player_eq f₀ hf₀ hk1
        have hu_next_U1 : u_next ∈ U₁ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v', hv'_V0, ?_⟩
          rw [htb, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by omega⟩
        rw [hU1_eq, Finset.mem_filter] at hu_next_U1
        omega
      · have hr_eq : rU + 1 = orderedRank f₀ := by omega
        have hm_eq : m = rU := by omega
        have hgt_r : rU < slayer f₀ v' := by
          by_cases hrI : rU ∈ I
          · exact hgt1 hrI
          · exact absurd (hm_eq ▸ hm_mem) hrI
        have hacc_v' : v' ∈ gI.acceptSet := by
          rw [acceptSet_layerSuffixTable]
          intro j hj
          have hj_le := Finset.le_max' I j hj
          change j ≤ m at hj_le
          omega
        exact hv'_nacc hacc_v'

private theorem finset_sum_powerset_neg_one (S : Finset ℕ) :
    ∑ I ∈ S.powerset, (-1 : ℚ) ^ I.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hne : insert a S ≠ ∅ := Finset.insert_ne_empty a S
      simp only [hne, ↓reduceIte]
      rw [Finset.powerset_insert, Finset.sum_union]
      · have himg : ∑ I ∈ S.powerset.image (insert a), (-1 : ℚ) ^ I.card =
            - ∑ I ∈ S.powerset, (-1 : ℚ) ^ I.card := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun I hI => ?_)
            have haI : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
            rw [Finset.card_insert_of_notMem haI, pow_succ]
            ring
          · intro I₁ hI₁ I₂ hI₂ heq
            have ha1 : a ∉ I₁ := fun h => ha (Finset.mem_powerset.mp hI₁ h)
            have ha2 : a ∉ I₂ := fun h => ha (Finset.mem_powerset.mp hI₂ h)
            ext x
            by_cases hx : x = a
            · subst hx; simp [ha1, ha2]
            · have := congrArg (x ∈ ·) heq
              simpa [Finset.mem_insert, hx] using this
        rw [himg, add_neg_cancel]
      · rw [Finset.disjoint_left]
        intro I hI1 hI2
        obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI2
        exact ha (Finset.mem_powerset.mp hI1 (Finset.mem_insert_self a J))

/-- **Claim 4 (`finset_inclusion_exclusion_superset`):** Summing `(-1)^|I|` over subsets
`I ⊆ U` satisfying `I ⊆ A` (equivalently restricting to `I ⊆ A ∩ U`) yields `1` iff
`A ∩ U = ∅`, and `0` otherwise. -/
theorem finset_inclusion_exclusion_superset (U A : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    (hP : ∀ I ∈ U.powerset, P I ↔ I ⊆ A) :
    ∑ I ∈ U.powerset, (-1 : ℚ) ^ I.card * (if P I then 1 else 0) =
      if A ∩ U = ∅ then 1 else 0 := by
  calc ∑ I ∈ U.powerset, (-1 : ℚ) ^ I.card * (if P I then 1 else 0)
      = ∑ I ∈ U.powerset, (if I ⊆ A then (-1 : ℚ) ^ I.card else 0) := by
          refine Finset.sum_congr rfl (fun I hI => ?_)
          have hiff := hP I hI
          by_cases h : P I
          · simp [h, hiff.mp h]
          · have h' : ¬ I ⊆ A := fun hsub => h (hiff.mpr hsub)
            simp [h, h']
    _ = ∑ I ∈ (A ∩ U).powerset, (-1 : ℚ) ^ I.card := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext I
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          tauto
    _ = if A ∩ U = ∅ then 1 else 0 := finset_sum_powerset_neg_one (A ∩ U)

/-- **Claim 5:** Under `profileWeight f ≤ profileWeight f₀`, `breakthroughSet f₀ f = ∅` iff
`f = f₀`. -/
theorem breakthroughSet_empty_iff {n : ℕ} {f₀ f : PrefixTable n} (hf₀ : IsOrderedPrefix f₀)
    (hw : profileWeight f ≤ profileWeight f₀) :
    breakthroughSet f₀ f = ∅ ↔ f = f₀ := by
  constructor
  · exact alpha_empty_eq_f0 hf₀ hw
  · rintro rfl
    unfold breakthroughSet
    rw [Finset.filter_eq_empty_iff]
    rintro i _ ⟨u, hu, v, hv, hgt⟩
    have hle := (mem_iff_slayer_le_player f hf₀ u v).mp hv
    omega

private theorem not_dropsDown_self {n : ℕ} (f₀ : PrefixTable n) (hf₀ : IsOrderedPrefix f₀)
    {j : ℕ} (hj : j < orderedRank f₀) : ¬ DropsDown f₀ f₀ j := by
  intro hdd
  obtain ⟨u, hu⟩ := exists_player_eq f₀ hf₀ hj
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · obtain ⟨v, hv⟩ := f₀.nonempty' u
    have := hdd u (by rw [hu]) v hv
    omega
  · obtain ⟨v, hv⟩ := exists_slayer_eq_succ f₀ hf₀ (show j - 1 < orderedRank f₀ by omega)
    have hv_eq : slayer f₀ v = j := by omega
    have hvu : v ∈ f₀ u := (mem_iff_slayer_le_player f₀ hf₀ u v).mpr (by rw [hu, hv_eq])
    have := hdd u (by rw [hu]) v hvu
    omega

/-- **Theorem 2 (`linear_independence_theorem`):** The rows of `orderedMatrix n` are linearly
independent over `ℚ`. -/
theorem orderedMatrix_row_linearIndependent (n : ℕ) :
    LinearIndependent ℚ (orderedMatrix n).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  let S : Finset (OrderedPrefixTable n) := Finset.univ.filter (fun f => c f ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨f, hf⟩ := hnot
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩⟩
  obtain ⟨f₀, hf0_mem, hf0_max⟩ := Finset.exists_max_image S (fun f => profileWeight f.1) hS
  have hc_f0 : c f₀ ≠ 0 := (Finset.mem_filter.mp hf0_mem).2
  let k := orderedRank f₀.1
  let U := Finset.range k
  let gOf : Finset ℕ → SuffixTable n := fun I =>
    layerSuffixTable f₀.1 f₀.2 (I ∩ U) Finset.inter_subset_right
  have hzero_g : ∀ g : SuffixTable n, ∑ f ∈ S, c f * orderedMatrix n f g = 0 := by
    intro g
    have hpt := congrFun hc g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hpt
    calc ∑ f ∈ S, c f * orderedMatrix n f g
        = ∑ f : OrderedPrefixTable n, c f * orderedMatrix n f g := by
          refine Finset.sum_subset (Finset.subset_univ S) (fun f _ hf => ?_)
          have hcf : c f = 0 := by
            by_contra hne
            exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne⟩)
          simp [hcf]
      _ = 0 := hpt
  have hdouble :
      ∑ I ∈ U.powerset, (-1 : ℚ) ^ I.card *
        (∑ f ∈ S, c f * orderedMatrix n f (gOf I)) = 0 := by
    refine Finset.sum_eq_zero (fun I _ => ?_)
    rw [hzero_g (gOf I), mul_zero]
  have hswap :
      ∑ f ∈ S, c f * (∑ I ∈ U.powerset, (-1 : ℚ) ^ I.card * orderedMatrix n f (gOf I)) = 0 := by
    calc ∑ f ∈ S, c f * (∑ I ∈ U.powerset, (-1 : ℚ) ^ I.card * orderedMatrix n f (gOf I))
        = ∑ f ∈ S, ∑ I ∈ U.powerset, (-1 : ℚ) ^ I.card * (c f * orderedMatrix n f (gOf I)) := by
            refine Finset.sum_congr rfl (fun f _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun I _ => by ring)
      _ = ∑ I ∈ U.powerset, ∑ f ∈ S, (-1 : ℚ) ^ I.card * (c f * orderedMatrix n f (gOf I)) :=
            Finset.sum_comm
      _ = ∑ I ∈ U.powerset, (-1 : ℚ) ^ I.card * (∑ f ∈ S, c f * orderedMatrix n f (gOf I)) := by
            refine Finset.sum_congr rfl (fun I _ => (Finset.mul_sum _ _ _).symm)
      _ = 0 := hdouble
  have hterm : ∀ f ∈ S,
      (∑ I ∈ U.powerset, (-1 : ℚ) ^ I.card * orderedMatrix n f (gOf I)) =
        if f = f₀ then 1 else 0 := by
    intro f hfS
    have hmat_entry : ∀ I : Finset ℕ, orderedMatrix n f (gOf I) =
        if tableAccepts f.1 (gOf I) then 1 else 0 := by
      intro I
      rfl
    simp_rw [hmat_entry]
    by_cases hfeq : f = f₀
    · subst hfeq
      have hP : ∀ I ∈ U.powerset, tableAccepts f.1 (gOf I) ↔ I ⊆ (∅ : Finset ℕ) := by
        intro I hIU
        have hIU_sub : I ⊆ U := Finset.mem_powerset.mp hIU
        have hinter : I ∩ U = I := Finset.inter_eq_left.mpr hIU_sub
        have hnd : ∀ j, (∃ m ∈ I ∩ U, j ≤ m) → ¬ DropsDown f.1 f.1 j := by
          rintro j ⟨m, hm, hjm⟩
          have hmU : m < orderedRank f.1 := Finset.mem_range.mp (Finset.inter_subset_right hm)
          exact not_dropsDown_self f.1 f.2 (lt_of_le_of_lt hjm hmU)
        have hiff := not_dropsDown_tableAccepts_iff f.2 Finset.inter_subset_right hnd
        have hemp : breakthroughSet f.1 f.1 = ∅ :=
          (breakthroughSet_empty_iff f.2 (le_refl _)).mpr rfl
        dsimp only [gOf]
        rw [hiff, hinter, hemp]
      rw [finset_inclusion_exclusion_superset U ∅ (fun I => tableAccepts f.1 (gOf I)) hP]
      simp
    · have hne : f.1 ≠ f₀.1 := fun h => hfeq (Subtype.ext h)
      have hw : profileWeight f.1 ≤ profileWeight f₀.1 := hf0_max f hfS
      obtain ⟨m, hm_le, hm_dd, hm_min, hbt_ne⟩ := divergence_breakthrough f₀.2 hw hne
      let A := (breakthroughSet f₀.1 f.1) ∩ Finset.range m
      have hP : ∀ I ∈ U.powerset, tableAccepts f.1 (gOf I) ↔ I ⊆ A := by
        intro I hIU
        have hIU_sub : I ⊆ U := Finset.mem_powerset.mp hIU
        have hinter : I ∩ U = I := Finset.inter_eq_left.mpr hIU_sub
        by_cases hIm : I ⊆ Finset.range m
        · have hnd : ∀ j, (∃ x ∈ I ∩ U, j ≤ x) → ¬ DropsDown f₀.1 f.1 j := by
            rintro j ⟨x, hx, hjx⟩
            have hx_lt : x < m := Finset.mem_range.mp (hIm (Finset.inter_subset_left hx))
            exact hm_min j (lt_of_le_of_lt hjx hx_lt)
          have hiff := not_dropsDown_tableAccepts_iff f₀.2 Finset.inter_subset_right hnd
          dsimp only [gOf]
          rw [hiff, hinter]
          exact ⟨fun hsub => Finset.subset_inter hsub hIm,
            fun hsub => le_trans hsub Finset.inter_subset_left⟩
        · have hex : ∃ x ∈ I, m ≤ x := by
            by_contra hno
            push Not at hno
            exact hIm (fun x hx => Finset.mem_range.mpr (hno x hx))
          obtain ⟨x, hxI, hmx⟩ := hex
          have hxU : x < orderedRank f₀.1 := Finset.mem_range.mp (hIU_sub hxI)
          have hm_lt : m < orderedRank f₀.1 := lt_of_le_of_lt hmx hxU
          have hdd_m : DropsDown f₀.1 f.1 m := hm_dd hm_lt
          have hfalse : ¬ tableAccepts f.1 (gOf I) :=
            dropsDown_tableAccepts_false f₀.2 Finset.inter_subset_right
              (Finset.mem_inter.mpr ⟨hxI, hIU_sub hxI⟩) hmx hdd_m
          have hnot_sub : ¬ I ⊆ A := fun hsub =>
            hIm (le_trans hsub Finset.inter_subset_right)
          exact ⟨fun h => absurd h hfalse, fun h => absurd h hnot_sub⟩
      rw [finset_inclusion_exclusion_superset U A (fun I => tableAccepts f.1 (gOf I)) hP]
      have hAU_ne : A ∩ U ≠ ∅ := by
        have hA_sub : A ⊆ U := by
          intro x hx
          exact Finset.mem_range.mpr (lt_of_lt_of_le
            (Finset.mem_range.mp (Finset.mem_inter.mp hx).2) hm_le)
        rw [Finset.inter_eq_left.mpr hA_sub]
        exact Finset.nonempty_iff_ne_empty.mp hbt_ne
      simp [hfeq, hAU_ne]
  have hsum_single : ∑ f ∈ S, c f * (if f = f₀ then (1 : ℚ) else 0) = c f₀ := by
    calc ∑ f ∈ S, c f * (if f = f₀ then (1 : ℚ) else 0)
        = ∑ f ∈ S, (if f = f₀ then c f else 0) := by
            refine Finset.sum_congr rfl (fun f _ => by split_ifs <;> simp)
      _ = c f₀ := by simp [Finset.sum_ite_eq', hf0_mem]
  have h0 : c f₀ = 0 := by
    calc c f₀
        = ∑ f ∈ S, c f * (if f = f₀ then (1 : ℚ) else 0) := hsum_single.symm
      _ = ∑ f ∈ S, c f * (∑ I ∈ U.powerset, (-1 : ℚ) ^ I.card * orderedMatrix n f (gOf I)) := by
          refine Finset.sum_congr rfl (fun f hf => ?_)
          rw [hterm f hf]
      _ = 0 := hswap
  exact hc_f0 h0

/-- Rank of `orderedMatrix n` equals the exact cardinality of `OrderedPrefixTable n`. -/
theorem orderedMatrix_rank_eq_card (n : ℕ) :
    (orderedMatrix n).rank = Fintype.card (OrderedPrefixTable n) := by
  rw [Matrix.rank_eq_finrank_span_row]
  simpa using finrank_span_eq_card (R := ℚ) (orderedMatrix_row_linearIndependent n)

/-- **Corollary 1:** `rank_ℚ M^{(n)} = |OrderedPrefixTable n|`. -/
theorem universalMatrix_rank_eq_card_ordered (n : ℕ) :
    (universalMatrix n).rank = Fintype.card (OrderedPrefixTable n) := by
  rw [rank_universalMatrix_eq_orderedMatrix, orderedMatrix_rank_eq_card]

end LinearIndependence

/-! ## Section 4: Counting Ordered Prefix Tables and Lower Bounds (Lemmas 7–12, Theorems 3–5) -/

section CountingOrderedTables

/-- Surjective maps `Fin m → Fin k`. -/
abbrev Surj (m k : ℕ) := { σ : Fin m → Fin k // Function.Surjective σ }

private theorem fin_eq_castSucc_or_last {m : ℕ} (j : Fin (m + 1)) :
    (∃ i : Fin m, j = i.castSucc) ∨ j = Fin.last m := by
  by_cases h : j.val < m
  · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by simp only [Fin.val_last]; omega))

/-- Exact Stirling count of surjections: `|Surj m k| = k! * Nat.stirlingSecond m k`. -/
theorem surj_card_eq (m k : ℕ) :
    Fintype.card (Surj m k) = Nat.factorial k * Nat.stirlingSecond m k := by
  classical
  induction m generalizing k with
  | zero =>
      cases k with
      | zero =>
          have h1 : Fintype.card (Surj 0 0) = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun y => Fin.elim0 y⟩,
              fun ⟨_, _⟩ => Subtype.ext (funext (fun x => Fin.elim0 x))⟩
          simp [h1]
      | succ k =>
          have h0 : IsEmpty (Surj 0 (k + 1)) := ⟨fun ⟨f, hf⟩ => by
            obtain ⟨x, _⟩ := hf 0
            exact Fin.elim0 x⟩
          simp [Fintype.card_eq_zero]
  | succ m ih =>
      cases k with
      | zero =>
          have h0 : IsEmpty (Surj (m + 1) 0) := ⟨fun ⟨f, _⟩ => Fin.elim0 (f 0)⟩
          simp [Fintype.card_eq_zero]
      | succ k =>
          let L := { σ : Surj (m + 1) (k + 1) // Function.Surjective (Fin.init σ.1) }
          let R := { σ : Surj (m + 1) (k + 1) // ¬ Function.Surjective (Fin.init σ.1) }
          have hsplit : Fintype.card (Surj (m + 1) (k + 1)) = Fintype.card L + Fintype.card R := by
            rw [← Fintype.card_sum]
            refine Fintype.card_congr
              { toFun := fun σ =>
                  if h : Function.Surjective (Fin.init σ.1) then Sum.inl ⟨σ, h⟩
                  else Sum.inr ⟨σ, h⟩
                invFun := Sum.elim Subtype.val Subtype.val
                left_inv := fun σ => by by_cases h : Function.Surjective (Fin.init σ.1) <;> simp [h]
                right_inv := fun
                  | .inl ⟨σ, h⟩ => by simp [h]
                  | .inr ⟨σ, h⟩ => by simp [h] }
          have hL_eq : Fintype.card L = Fintype.card (Surj m (k + 1) × Fin (k + 1)) := by
            refine Fintype.card_congr
              { toFun := fun ⟨σ, h⟩ => (⟨Fin.init σ.1, h⟩, σ.1 (Fin.last m))
                invFun := fun (τ, c) =>
                  ⟨⟨Fin.snoc τ.1 c, fun y => by
                    obtain ⟨i, hi⟩ := τ.2 y
                    exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]; exact hi⟩⟩,
                    fun y => by
                      obtain ⟨i, hi⟩ := τ.2 y
                      exact ⟨i, by simp [Fin.init, Fin.snoc_castSucc, hi]⟩⟩
                left_inv := fun ⟨⟨f, hf⟩, h⟩ => by
                  apply Subtype.ext; apply Subtype.ext
                  ext j
                  rcases fin_eq_castSucc_or_last j with ⟨i, rfl⟩ | rfl
                  · simp [Fin.init, Fin.snoc_castSucc]
                  · simp [Fin.snoc_last]
                right_inv := fun (⟨τ, hτ⟩, c) => by
                  ext1
                  · apply Subtype.ext
                    ext i
                    simp [Fin.init, Fin.snoc_castSucc]
                  · simp [Fin.snoc_last] }
          have hR_not_range : ∀ (σ : R) (i : Fin m), Fin.init σ.1.1 i ≠ σ.1.1 (Fin.last m) := by
            intro ⟨⟨f, hsurj⟩, hn⟩ i heq
            apply hn
            intro y
            obtain ⟨j, hj⟩ := hsurj y
            rcases fin_eq_castSucc_or_last j with ⟨i', rfl⟩ | rfl
            · exact ⟨i', hj⟩
            · exact ⟨i, by simpa [Fin.init] using heq.trans hj⟩
          have hR_surj_above : ∀ (σ : R) (y : Fin (k + 1)), y ≠ σ.1.1 (Fin.last m) →
              ∃ i : Fin m, Fin.init σ.1.1 i = y := by
            intro ⟨⟨f, hsurj⟩, _⟩ y hy
            obtain ⟨j, hj⟩ := hsurj y
            rcases fin_eq_castSucc_or_last j with ⟨i, rfl⟩ | rfl
            · exact ⟨i, hj⟩
            · exact absurd hj.symm hy
          let mkR : Fin (k + 1) × Surj m k → R := fun (c, τ) =>
            let f : Fin (m + 1) → Fin (k + 1) := Fin.snoc (c.succAbove ∘ τ.1) c
            have hf : Function.Surjective f := by
              intro y
              by_cases hy : y = c
              · exact ⟨Fin.last m, by simp [f, hy]⟩
              · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hy
                obtain ⟨i, hi⟩ := τ.2 z
                refine ⟨i.castSucc, ?_⟩
                dsimp only [f]
                rw [Fin.snoc_castSucc]
                exact (congrArg c.succAbove hi).trans hz
            have hn : ¬ Function.Surjective (Fin.init f) := by
              intro hinit
              obtain ⟨i, hi⟩ := hinit c
              have h1 : Fin.init f i = c.succAbove (τ.1 i) := by
                simp [f, Fin.init, Fin.snoc_castSucc]
              exact Fin.succAbove_ne c (τ.1 i) (h1.symm.trans hi)
            ⟨⟨f, hf⟩, hn⟩
          have hR_eq : Fintype.card R = Fintype.card (Fin (k + 1) × Surj m k) := by
            refine Fintype.card_congr
              { toFun := fun σ =>
                  let c := σ.1.1 (Fin.last m)
                  let τ : Fin m → Fin k := fun i =>
                    Classical.choose (Fin.exists_succAbove_eq (hR_not_range σ i))
                  have hτ : Function.Surjective τ := by
                    intro z
                    obtain ⟨i, hi⟩ := hR_surj_above σ (c.succAbove z) (Fin.succAbove_ne c z)
                    refine ⟨i, Fin.succAbove_right_injective (p := c) ?_⟩
                    exact (Classical.choose_spec (Fin.exists_succAbove_eq (hR_not_range σ i))).trans hi
                  (c, ⟨τ, hτ⟩)
                invFun := mkR
                left_inv := fun ⟨⟨f, hf⟩, hn⟩ => by
                  apply Subtype.ext; apply Subtype.ext
                  funext j
                  rcases fin_eq_castSucc_or_last j with ⟨i, rfl⟩ | rfl
                  · dsimp only [mkR]
                    rw [Fin.snoc_castSucc]
                    change _ = Fin.init f i
                    exact Classical.choose_spec (Fin.exists_succAbove_eq
                      (hR_not_range ⟨⟨f, hf⟩, hn⟩ i))
                  · simp [mkR]
                right_inv := fun (c, τ) => by
                  ext1
                  · simp [mkR]
                  · apply Subtype.ext
                    funext i
                    refine Fin.succAbove_right_injective (p := c) ?_
                    dsimp only
                    have hspec := Classical.choose_spec (Fin.exists_succAbove_eq
                      (hR_not_range (mkR (c, τ)) i))
                    have hlast : (mkR (c, τ)).1.1 (Fin.last m) = c := by
                      simp [mkR, Fin.snoc_last]
                    let tau := Classical.choose (Fin.exists_succAbove_eq (hR_not_range (mkR (c, τ)) i))
                    have h1 : c.succAbove tau =
                        ((mkR (c, τ)).1.1 (Fin.last m)).succAbove tau :=
                      congrArg (fun x => x.succAbove tau) hlast.symm
                    exact h1.trans (hspec.trans (by simp [mkR, Fin.init, Fin.snoc_castSucc])) }
          rw [hsplit, hL_eq, hR_eq, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
            ih (k + 1), ih k, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
          ring

/-- Prefix-layer functions `ρ : Fin n → Fin k` hitting every proper layer `0, ..., k - 2`. -/
abbrev ValidPrefixLayerFn (n k : ℕ) :=
  { ρ : Fin n → Fin k // ∀ j : Fin (k - 1), ∃ u : Fin n, (ρ u).val = j.val }

/-- **Lemma 11 (`num_valid_prefix_layer_functions`):**
`|ValidPrefixLayerFn n (r + 1)| = r! * Nat.stirlingSecond (n + 1) (r + 1)`. -/
theorem validPrefixLayerFn_card (n r : ℕ) :
    Fintype.card (ValidPrefixLayerFn n (r + 1)) =
      Nat.factorial r * Nat.stirlingSecond (n + 1) (r + 1) := by
  classical
  have heq : Fintype.card (ValidPrefixLayerFn n (r + 1)) =
      Fintype.card (Surj n (r + 1) ⊕ Surj n r) := by
    refine Fintype.card_congr
      { toFun := fun ⟨ρ, hρ⟩ =>
          if hlast : ∃ u : Fin n, ρ u = Fin.last r then
            Sum.inl ⟨ρ, fun y => by
              by_cases hy : y = Fin.last r
              · exact hy ▸ hlast
              · have hlt : y.val < r := by
                  have hne : y.val ≠ r := fun h => hy (Fin.ext h)
                  omega
                obtain ⟨u, hu⟩ := hρ ⟨y.val, by simp; exact hlt⟩
                exact ⟨u, Fin.ext hu⟩⟩
          else
            Sum.inr ⟨fun u => ⟨(ρ u).val, by
              have hne : (ρ u).val ≠ r := fun h => hlast ⟨u, Fin.ext h⟩
              omega⟩,
              fun j => by
                obtain ⟨u, hu⟩ := hρ ⟨j.val, by simp⟩
                exact ⟨u, Fin.ext hu⟩⟩
        invFun := fun
          | .inl ⟨ρ, hsurj⟩ => ⟨ρ, fun j => by
              obtain ⟨u, hu⟩ := hsurj ⟨j.val, by simp only [Nat.add_sub_cancel] at j; omega⟩
              exact ⟨u, congrArg Fin.val hu⟩⟩
          | .inr ⟨τ, hsurj⟩ => ⟨fun u => ⟨(τ u).val, Nat.lt_succ_of_lt (τ u).isLt⟩, fun j => by
              obtain ⟨u, hu⟩ := hsurj ⟨j.val, by simp⟩
              exact ⟨u, congrArg Fin.val hu⟩⟩
        left_inv := fun ⟨ρ, hρ⟩ => by
          by_cases hlast : ∃ u : Fin n, ρ u = Fin.last r
          · simp [hlast]
          · simp [hlast]
        right_inv := fun
          | .inl ⟨ρ, hsurj⟩ => by
              have hlast : ∃ u : Fin n, ρ u = Fin.last r := hsurj (Fin.last r)
              simp [hlast]
          | .inr ⟨τ, hsurj⟩ => by
              have hno : ¬ ∃ u : Fin n, (⟨(τ u).val, Nat.lt_succ_of_lt (τ u).isLt⟩ : Fin (r + 1)) =
                  Fin.last r := by
                rintro ⟨u, hu⟩
                have := congrArg Fin.val hu
                simp only [Fin.val_last] at this
                omega
              simp [hno] }
  rw [heq, Fintype.card_sum, surj_card_eq, surj_card_eq, Nat.stirlingSecond_succ_succ,
    Nat.factorial_succ]
  ring

/-- Strictly increasing nested sequences of `k` subsets `S 0 ⊂ ... ⊂ S (k - 1) = Finset.univ`
with `k > 0` and `(S 0).Nonempty`. -/
@[ext]
structure ValidNestedSeq (n k : ℕ) where
  -- Nested sequence `S 0 ⊂ ... ⊂ S (k - 1)` of subsets of `Fin n`.
  seq : Fin k → Finset (Fin n)
  -- Nonzero chain length `k > 0`.
  pos' : 0 < k
  -- Initial subset `S 0` is nonempty.
  nonempty_zero' : (seq ⟨0, pos'⟩).Nonempty
  -- Strict subset inclusion along indices `0..k-1`.
  strictMono' : StrictMono seq
  -- Top subset covers all elements `Fin n`.
  top_univ' : seq ⟨k - 1, Nat.sub_lt pos' Nat.one_pos⟩ = Finset.univ

/-- Decidable equality on `ValidNestedSeq n k`. -/
instance decidableEqValidNestedSeq (n k : ℕ) : DecidableEq (ValidNestedSeq n k) := fun a b =>
  if h : a.seq = b.seq then isTrue (ValidNestedSeq.ext h)
  else isFalse (fun hab => h (congrArg ValidNestedSeq.seq hab))

private theorem validNestedSeq_mem_nonempty {n r : ℕ} (S : ValidNestedSeq n (r + 1)) (v : Fin n) :
    (Finset.univ.filter (fun j : Fin (r + 1) => v ∈ S.seq j)).Nonempty := by
  refine ⟨Fin.last r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have htop := S.top_univ'
  have hlast : (⟨r + 1 - 1, Nat.sub_lt S.pos' Nat.one_pos⟩ : Fin (r + 1)) = Fin.last r :=
    Fin.ext (by simp)
  rw [hlast] at htop
  rw [htop]
  exact Finset.mem_univ v

private def validNestedSeqToSurj (n r : ℕ) (S : ValidNestedSeq n (r + 1)) : Surj n (r + 1) :=
  ⟨fun v => (Finset.univ.filter (fun j : Fin (r + 1) => v ∈ S.seq j)).min'
    (validNestedSeq_mem_nonempty S v),
  fun j => by
    by_cases hj : j.val = 0
    · obtain ⟨v, hv⟩ := S.nonempty_zero'
      have hmin := Finset.min'_le (Finset.univ.filter (fun k : Fin (r + 1) => v ∈ S.seq k))
        ⟨0, Nat.zero_lt_succ r⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      refine ⟨v, Fin.ext (by
        have : ((Finset.univ.filter (fun k : Fin (r + 1) => v ∈ S.seq k)).min'
            (validNestedSeq_mem_nonempty S v)).val = 0 :=
          Nat.eq_zero_of_le_zero (by simpa using hmin)
        exact this.trans hj.symm)⟩
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
      let j0 : Fin (r + 1) := ⟨j.val - 1, by omega⟩
      have hjlt : j0 < j := Fin.mk_lt_mk.mpr (by omega)
      have hss : S.seq j0 ⊂ S.seq j := S.strictMono' hjlt
      obtain ⟨v, hvj, hvj0⟩ := Finset.not_subset.mp (not_le_of_gt hss)
      have hmem_j : j ∈ Finset.univ.filter (fun k : Fin (r + 1) => v ∈ S.seq k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
      have hmin_le : (Finset.univ.filter (fun k : Fin (r + 1) => v ∈ S.seq k)).min'
          (validNestedSeq_mem_nonempty S v) ≤ j :=
        Finset.min'_le _ _ hmem_j
      have hmin_ge : j ≤ (Finset.univ.filter (fun k : Fin (r + 1) => v ∈ S.seq k)).min'
          (validNestedSeq_mem_nonempty S v) := by
        by_contra hlt
        push Not at hlt
        let k0 := (Finset.univ.filter (fun k : Fin (r + 1) => v ∈ S.seq k)).min'
          (validNestedSeq_mem_nonempty S v)
        have hk0_mem : v ∈ S.seq k0 :=
          (Finset.mem_filter.mp (Finset.min'_mem _ (validNestedSeq_mem_nonempty S v))).2
        have hk0_le : k0 ≤ j0 := Fin.mk_le_mk.mpr (by have := Fin.mk_lt_mk.mp hlt; omega)
        exact hvj0 (S.strictMono'.monotone hk0_le hk0_mem)
      exact ⟨v, le_antisymm hmin_le hmin_ge⟩⟩

private def surjToValidNestedSeq (n r : ℕ) (σ : Surj n (r + 1)) : ValidNestedSeq n (r + 1) where
  seq := fun j => Finset.univ.filter (fun v : Fin n => σ.1 v ≤ j)
  pos' := Nat.zero_lt_succ r
  nonempty_zero' := by
    obtain ⟨v, hv⟩ := σ.2 ⟨0, Nat.zero_lt_succ r⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]⟩⟩
  strictMono' := fun j₁ j₂ hlt => Finset.ssubset_iff_subset_ne.mpr
    ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (Finset.mem_filter.mp hv).2 (le_of_lt hlt)⟩,
    fun heq => by
      dsimp only at heq
      obtain ⟨v, hv⟩ := σ.2 j₂
      have hmem : v ∈ Finset.univ.filter (fun v : Fin n => σ.1 v ≤ j₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.le⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact absurd (hv ▸ hmem.2) (not_le_of_gt hlt)⟩
  top_univ' := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Fin.mk_le_mk.mpr (by omega)

private theorem surjToValidNestedSeq_mem {n r : ℕ} (σ : Surj n (r + 1)) (j : Fin (r + 1))
    (v : Fin n) : v ∈ (surjToValidNestedSeq n r σ).seq j ↔ σ.1 v ≤ j := by
  simp [surjToValidNestedSeq]

private def validNestedSeqEquivSurj (n r : ℕ) : ValidNestedSeq n (r + 1) ≃ Surj n (r + 1) where
  toFun := validNestedSeqToSurj n r
  invFun := surjToValidNestedSeq n r
  left_inv S := by
    ext j v
    rw [surjToValidNestedSeq_mem]
    dsimp only [validNestedSeqToSurj]
    constructor
    · intro hle
      have hmin_mem : v ∈ S.seq ((Finset.univ.filter (fun k : Fin (r + 1) => v ∈ S.seq k)).min'
          (validNestedSeq_mem_nonempty S v)) :=
        (Finset.mem_filter.mp (Finset.min'_mem _ (validNestedSeq_mem_nonempty S v))).2
      exact S.strictMono'.monotone hle hmin_mem
    · intro hv
      exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  right_inv σ := by
    apply Subtype.ext
    funext v
    dsimp only [validNestedSeqToSurj]
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le _ (σ.1 v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (surjToValidNestedSeq_mem σ (σ.1 v) v).mpr (le_refl _)⟩)
    · have hmem := (Finset.mem_filter.mp (Finset.min'_mem _
        (validNestedSeq_mem_nonempty (surjToValidNestedSeq n r σ) v))).2
      exact (surjToValidNestedSeq_mem σ _ v).mp hmem

instance fintypeValidNestedSeq (n r : ℕ) : Fintype (ValidNestedSeq n (r + 1)) :=
  Fintype.ofEquiv (Surj n (r + 1)) (validNestedSeqEquivSurj n r).symm

/-- **Lemma 12 (`num_valid_nested_sequences`):**
`|ValidNestedSeq n (r + 1)| = (r + 1)! * Nat.stirlingSecond n (r + 1)`. -/
theorem validNestedSeq_card (n r : ℕ) :
    Fintype.card (ValidNestedSeq n (r + 1)) =
      Nat.factorial (r + 1) * Nat.stirlingSecond n (r + 1) := by
  rw [Fintype.card_congr (validNestedSeqEquivSurj n r), surj_card_eq]

private theorem fin_filter_lt_card (r m : ℕ) (hm : m ≤ r) :
    ((Finset.univ : Finset (Fin r)).filter (fun j : Fin r => j.val < m)).card = m := by
  rw [← Fintype.card_coe]
  calc Fintype.card { j : Fin r // j ∈ (Finset.univ : Finset (Fin r)).filter (fun j : Fin r => j.val < m) }
      = Fintype.card (Fin m) :=
        Fintype.card_congr
          { toFun := fun j => ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩
            invFun := fun x => ⟨⟨x.val, lt_of_lt_of_le x.isLt hm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    _ = m := Fintype.card_fin m

/-- Ordered prefix tables on `[n]` of combinatorial rank `r`. -/
abbrev OrderedOfRank (n r : ℕ) := { f : OrderedPrefixTable n // orderedRank f.1 = r }

/-- **Lemmas 7–10 (`ordered_prefix_tables_bijection`):** Ordered prefix tables of rank `r` are
in canonical bijection with `ValidPrefixLayerFn n (r + 1) × ValidNestedSeq n (r + 1)`. -/
def orderedOfRankEquivPair (n r : ℕ) :
    OrderedOfRank n r ≃ ValidPrefixLayerFn n (r + 1) × ValidNestedSeq n (r + 1) where
  toFun f :=
    let ρ : ValidPrefixLayerFn n (r + 1) :=
      ⟨fun u => ⟨player f.1.1 u,
          Nat.lt_succ_of_le ((player_le_orderedRank f.1.1 u).trans_eq f.2)⟩,
        fun j => by
          have hj : j.val < orderedRank f.1.1 := by
            rw [f.2]
            exact Nat.lt_of_lt_of_le j.isLt (by rw [Nat.add_sub_cancel])
          obtain ⟨u, hu⟩ := exists_player_eq f.1.1 f.1.2 hj
          exact ⟨u, hu⟩⟩
    let S : ValidNestedSeq n (r + 1) :=
      { seq := fun j => Finset.univ.filter (fun v : Fin n => slayer f.1.1 v ≤ j.val)
        pos' := Nat.zero_lt_succ r
        nonempty_zero' := by
          obtain ⟨v, hv⟩ := f.1.1.nonempty' f.1.1.startState
          have hle := (mem_iff_slayer_le_player f.1.1 f.1.2 f.1.1.startState v).mp hv
          rw [player_startState] at hle
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hle⟩⟩
        strictMono' := fun j₁ j₂ hlt => Finset.ssubset_iff_subset_ne.mpr
          ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            le_trans (Finset.mem_filter.mp hv).2 (le_of_lt (Fin.mk_lt_mk.mp hlt))⟩,
          fun heq => by
            dsimp only at heq
            have hj1_lt : j₁.val < orderedRank f.1.1 := by
              rw [f.2]; have := Fin.mk_lt_mk.mp hlt; omega
            obtain ⟨v, hv⟩ := exists_slayer_eq_succ f.1.1 f.1.2 hj1_lt
            have hmem2 : v ∈ Finset.univ.filter (fun v : Fin n => slayer f.1.1 v ≤ j₂.val) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Fin.mk_lt_mk.mp hlt; omega⟩
            rw [← heq, Finset.mem_filter] at hmem2
            omega⟩
        top_univ' := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := slayer_le_orderedRank f.1.1 v
          rw [f.2] at this
          simpa using this }
    (ρ, S)
  invFun p :=
    let ρ := p.1
    let S := p.2
    let huniv : S.seq (Fin.last r) = Finset.univ := by
      have htop := S.top_univ'
      have hlast : (⟨r + 1 - 1, Nat.sub_lt S.pos' Nat.one_pos⟩ : Fin (r + 1)) = Fin.last r :=
        Fin.ext (by simp)
      rwa [hlast] at htop
    have hn_pos : 0 < n := by
      obtain ⟨v, _⟩ := S.nonempty_zero'
      exact v.pos
    have hhas_start : ∃ s : Fin n, ∀ j : Fin n, S.seq (ρ.1 s) ⊆ S.seq (ρ.1 j) := by
      obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ (fun u => (ρ.1 u).val)
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      exact ⟨s, fun j => S.strictMono'.monotone (Fin.mk_le_mk.mpr (hs j (Finset.mem_univ j)))⟩
    let ft : PrefixTable n :=
      { toFun := fun u => S.seq (ρ.1 u)
        nonempty' := fun u => S.nonempty_zero'.mono
          (S.strictMono'.monotone (Fin.zero_le (ρ.1 u)))
        has_start' := hhas_start }
    have hord : IsOrderedPrefix ft := by
      rw [isOrderedPrefix_iff_subset_total]
      intro i j
      rcases le_total (ρ.1 i) (ρ.1 j) with h | h
      · exact Or.inl (S.strictMono'.monotone h)
      · exact Or.inr (S.strictMono'.monotone h)
    have hrank : orderedRank ft = r := by
      have himg : distinctImages ft = Finset.univ.image (fun j : Fin r => S.seq j.castSucc) := by
        ext T
        simp only [distinctImages, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, u, rfl⟩
          have hu_lt : (ρ.1 u).val < r := by
            by_contra hge
            have hlast : ρ.1 u = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
            apply hne
            change S.seq (ρ.1 u) = Finset.univ
            rw [hlast, huniv]
          exact ⟨⟨(ρ.1 u).val, hu_lt⟩, by congr 1⟩
        · rintro ⟨j, rfl⟩
          have hj_ne : S.seq j.castSucc ≠ Finset.univ := by
            rw [← huniv]
            exact ne_of_lt (S.strictMono' (Fin.castSucc_lt_last j))
          obtain ⟨u, hu⟩ := ρ.2 ⟨j.val, by simp only [Nat.add_sub_cancel]; exact j.isLt⟩
          refine ⟨hj_ne, u, ?_⟩
          change S.seq (ρ.1 u) = S.seq j.castSucc
          congr 1
          exact Fin.ext hu
      unfold orderedRank
      have hinj : Function.Injective (fun j : Fin r => S.seq j.castSucc) :=
        S.strictMono'.injective.comp (Fin.castSucc_injective r)
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    ⟨⟨ft, hord⟩, hrank⟩
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext; apply PrefixTable.ext
    ext u v
    dsimp only
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_iff_slayer_le_player f.1.1 f.1.2 u v).symm
  right_inv p := by
    rcases p with ⟨ρ, S⟩
    dsimp only
    let ft : PrefixTable n :=
      { toFun := fun u => S.seq (ρ.1 u)
        nonempty' := fun u => S.nonempty_zero'.mono
          (S.strictMono'.monotone (Fin.zero_le (ρ.1 u)))
        has_start' := by
          obtain ⟨v, _⟩ := S.nonempty_zero'
          obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ (fun u => (ρ.1 u).val)
            ⟨⟨0, v.pos⟩, Finset.mem_univ _⟩
          exact ⟨s, fun j => S.strictMono'.monotone (Fin.mk_le_mk.mpr (hs j (Finset.mem_univ j)))⟩ }
    have himg : distinctImages ft = Finset.univ.image (fun j : Fin r => S.seq j.castSucc) := by
      have huniv : S.seq (Fin.last r) = Finset.univ := by
        have htop := S.top_univ'
        have hlast : (⟨r + 1 - 1, Nat.sub_lt S.pos' Nat.one_pos⟩ : Fin (r + 1)) = Fin.last r :=
          Fin.ext (by simp)
        rwa [hlast] at htop
      ext T
      simp only [distinctImages, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, u, rfl⟩
        have hu_lt : (ρ.1 u).val < r := by
          by_contra hge
          have hlast : ρ.1 u = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
          apply hne
          change S.seq (ρ.1 u) = Finset.univ
          rw [hlast, huniv]
        exact ⟨⟨(ρ.1 u).val, hu_lt⟩, by congr 1⟩
      · rintro ⟨j, rfl⟩
        have hj_ne : S.seq j.castSucc ≠ Finset.univ := by
          rw [← huniv]
          exact ne_of_lt (S.strictMono' (Fin.castSucc_lt_last j))
        obtain ⟨u, hu⟩ := ρ.2 ⟨j.val, by simp only [Nat.add_sub_cancel]; exact j.isLt⟩
        refine ⟨hj_ne, u, ?_⟩
        change S.seq (ρ.1 u) = S.seq j.castSucc
        congr 1
        exact Fin.ext hu
    ext1
    · apply Subtype.ext
      ext u
      change player ft u = (ρ.1 u).val
      unfold player
      rw [himg]
      have hfil : (Finset.univ.image (fun j : Fin r => S.seq j.castSucc)).filter
          (· ⊂ S.seq (ρ.1 u)) =
          (Finset.univ.filter (fun j : Fin r => j.val < (ρ.1 u).val)).image
            (fun j : Fin r => S.seq j.castSucc) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, rfl⟩, hss⟩
          have hlt : j.castSucc < ρ.1 u := by
            by_contra hge
            exact absurd (S.strictMono'.monotone (le_of_not_gt hge)) (not_le_of_gt hss)
          exact ⟨j, hlt, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j, rfl⟩, S.strictMono' hj⟩
      change ((Finset.univ.image (fun j : Fin r => S.seq j.castSucc)).filter
          (· ⊂ S.seq (ρ.1 u))).card = (ρ.1 u).val
      have hinj : Function.Injective (fun j : Fin r => S.seq j.castSucc) :=
        S.strictMono'.injective.comp (Fin.castSucc_injective r)
      rw [hfil, Finset.card_image_of_injective _ hinj]
      exact fin_filter_lt_card r (ρ.1 u).val (Nat.le_of_lt_succ (ρ.1 u).isLt)
    · ext k v
      dsimp only
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsl_eq : slayer ft v =
          (Finset.univ.filter (fun j : Fin r => v ∉ S.seq j.castSucc)).card := by
        unfold slayer
        rw [himg]
        have hfil : (Finset.univ.image (fun j : Fin r => S.seq j.castSucc)).filter (v ∉ ·) =
            (Finset.univ.filter (fun j : Fin r => v ∉ S.seq j.castSucc)).image
              (fun j : Fin r => S.seq j.castSucc) := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, rfl⟩, hv⟩
            exact ⟨j, hv, rfl⟩
          · rintro ⟨j, hv, rfl⟩
            exact ⟨⟨j, rfl⟩, hv⟩
        have hinj : Function.Injective (fun j : Fin r => S.seq j.castSucc) :=
          S.strictMono'.injective.comp (Fin.castSucc_injective r)
        rw [hfil, Finset.card_image_of_injective _ hinj]
      rw [hsl_eq]
      constructor
      · intro hle
        by_contra hv_not
        have huniv : S.seq (Fin.last r) = Finset.univ := by
          have htop := S.top_univ'
          have hlast : (⟨r + 1 - 1, Nat.sub_lt S.pos' Nat.one_pos⟩ : Fin (r + 1)) = Fin.last r :=
            Fin.ext (by simp)
          rwa [hlast] at htop
        have hk_lt : k.val < r := by
          by_contra hge
          have hlast : k = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
          apply hv_not
          rw [hlast, huniv]
          exact Finset.mem_univ v
        have hsub : Finset.univ.filter (fun j : Fin r => j.val < k.val + 1) ⊆
            Finset.univ.filter (fun j : Fin r => v ∉ S.seq j.castSucc) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, fun hmem => hv_not ?_⟩
          have hj_le : j.castSucc ≤ k := Fin.mk_le_mk.mpr (by omega)
          exact S.strictMono'.monotone hj_le hmem
        have hcard_le := Finset.card_le_card hsub
        rw [fin_filter_lt_card r (k.val + 1) (by omega)] at hcard_le
        omega
      · intro hvk
        have hsub : Finset.univ.filter (fun j : Fin r => v ∉ S.seq j.castSucc) ⊆
            Finset.univ.filter (fun j : Fin r => j.val < k.val) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          have hk_le : k ≤ j.castSucc := Fin.mk_le_mk.mpr (by omega)
          exact hj.2 (S.strictMono'.monotone hk_le hvk)
        have hcard_le := Finset.card_le_card hsub
        by_cases hkr : k.val ≤ r
        · rw [fin_filter_lt_card r k.val hkr] at hcard_le
          exact hcard_le
        · omega

/-- Exact Petrov–Okhotin lower-bound function
`b(n) = ∑_{k=1}^n (k-1)! k! {n brace k} {n+1 brace k}`. -/
def po24Bound (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n,
    Nat.factorial (k - 1) * Nat.factorial k * Nat.stirlingSecond n k * Nat.stirlingSecond (n + 1) k

/-- Zero-indexed shift:
`po24Bound n = ∑_{r ∈ range n} r! (r+1)! {n brace r+1} {n+1 brace r+1}`. -/
theorem po24Bound_eq_range (n : ℕ) :
    po24Bound n =
      ∑ r ∈ Finset.range n,
        Nat.factorial r * Nat.factorial (r + 1) *
          Nat.stirlingSecond n (r + 1) * Nat.stirlingSecond (n + 1) (r + 1) := by
  unfold po24Bound
  refine Finset.sum_nbij' (fun k => k - 1) (fun r => r + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro r _
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]

/-- **Theorem 3 (`number_of_ordered_prefix_tables`):** `|OrderedPrefixTable n| = po24Bound n`. -/
theorem orderedPrefixTable_card_eq_po24Bound (n : ℕ) :
    Fintype.card (OrderedPrefixTable n) = po24Bound n := by
  by_cases hn : n = 0
  · subst hn
    have h0 : IsEmpty (OrderedPrefixTable 0) := ⟨fun f => Fin.elim0 f.1.startState⟩
    simp [po24Bound, Fintype.card_eq_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have heq : OrderedPrefixTable n ≃ Σ r : Fin n, OrderedOfRank n r.val :=
      { toFun := fun f => ⟨⟨orderedRank f.1, orderedRank_lt_of_pos hn_pos f.1 f.2⟩, ⟨f, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun p => by
          rcases p with ⟨r, ⟨f, hfr⟩⟩
          have hre : (⟨orderedRank f.1, orderedRank_lt_of_pos hn_pos f.1 f.2⟩ : Fin n) = r :=
            Fin.ext hfr
          cases hre
          rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma, po24Bound_eq_range]
    rw [Fin.sum_univ_eq_sum_range (fun r => Fintype.card (OrderedOfRank n r))]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Fintype.card_congr (orderedOfRankEquivPair n r), Fintype.card_prod,
      validPrefixLayerFn_card, validNestedSeq_card]
    ring

/-- **Theorem 4 (`two_way_nfa_to_ufa_lower_bound`):** For `n ≥ 1`, any UFA recognizing
`L(universal2NFA n hn)` requires at least `po24Bound n` states. -/
theorem po24_2nfa_to_ufa_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type} [Fintype Q]
    (U : RS59NFA Q (UniversalSym n)) (hU : IsUnambiguousNFA U)
    (hL : ∀ w, U.accepts w ↔ (universal2NFA n hn).accepts w) :
    po24Bound n ≤ Fintype.card Q := by
  calc po24Bound n = Fintype.card (OrderedPrefixTable n) :=
        (orderedPrefixTable_card_eq_po24Bound n).symm
    _ = (universalMatrix n).rank := (universalMatrix_rank_eq_card_ordered n).symm
    _ ≤ Fintype.card Q := universal2NFA_ufa_rank_lower_bound hn U hU hL

private theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right]
      cases m with
      | zero => decide
      | succ k =>
          have ih' : 2 * (k + 1).choose 2 = (k + 1) * k := by simpa using ih
          calc 2 * ((k + 1) + (k + 1).choose 2)
              = 2 * (k + 1).choose 2 + 2 * (k + 1) := by ring
            _ = (k + 1) * k + 2 * (k + 1) := by rw [ih']
            _ = (k + 2) * (k + 1) := by ring

/-- **Theorem 5 (repaired Stirling `k = n` bound):** For all `n ≥ 1`,
`(n + 1) * (Nat.factorial n)^2 ≤ 2 * po24Bound n`, repairing the paper's `((n - 1)/2)(n!)^2`
typo via `Nat.stirlingSecond (n + 1) n = (n + 1).choose 2`. -/
theorem two_mul_po24Bound_ge {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) * (Nat.factorial n) ^ 2 ≤ 2 * po24Bound n := by
  have hterm : Nat.factorial (n - 1) * Nat.factorial n *
      Nat.stirlingSecond n n * Nat.stirlingSecond (n + 1) n ≤ po24Bound n :=
    Finset.single_le_sum (f := fun k =>
        Nat.factorial (k - 1) * Nat.factorial k *
          Nat.stirlingSecond n k * Nat.stirlingSecond (n + 1) k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hn, le_refl n⟩)
  have hst1 : Nat.stirlingSecond n n = 1 := Nat.stirlingSecond_self n
  have hst2 : Nat.stirlingSecond (n + 1) n = (n + 1).choose 2 :=
    Nat.stirlingSecond_succ_self_left n
  have htwo_choose : 2 * (n + 1).choose 2 = (n + 1) * n := by
    simpa [Nat.add_sub_cancel] using two_mul_choose_two (n + 1)
  have hfac : n * Nat.factorial (n - 1) = Nat.factorial n := by
    cases n with
    | zero => omega
    | succ m => exact (Nat.factorial_succ m).symm
  calc (n + 1) * (Nat.factorial n) ^ 2
      = Nat.factorial n * Nat.factorial (n - 1) * ((n + 1) * n) := by
          calc (n + 1) * (Nat.factorial n) ^ 2
              = Nat.factorial n * ((n + 1) * (n * Nat.factorial (n - 1))) := by
                  rw [hfac]; ring
            _ = Nat.factorial n * Nat.factorial (n - 1) * ((n + 1) * n) := by ring
    _ = 2 * (Nat.factorial (n - 1) * Nat.factorial n * 1 * (n + 1).choose 2) := by
          rw [← htwo_choose]; ring
    _ = 2 * (Nat.factorial (n - 1) * Nat.factorial n *
          Nat.stirlingSecond n n * Nat.stirlingSecond (n + 1) n) := by
          rw [hst1, hst2]
    _ ≤ 2 * po24Bound n := Nat.mul_le_mul_left 2 hterm

/-- Rational form of the repaired Theorem 5 lower bound:
`((n + 1 : ℚ) / 2) * ((Nat.factorial n : ℚ) ^ 2) ≤ (po24Bound n : ℚ)`. -/
theorem po24Bound_ge_rat {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℚ) / 2) * (Nat.factorial n : ℚ) ^ 2 ≤ (po24Bound n : ℚ) := by
  have hnat : ((n + 1 : ℚ) * (Nat.factorial n : ℚ) ^ 2) ≤ 2 * (po24Bound n : ℚ) := by
    exact_mod_cast two_mul_po24Bound_ge hn
  linarith

private theorem two_pow_succ_lt_succ_mul_factorial {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (n + 1) < (n + 1) * Nat.factorial n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      calc 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
        _ < 2 * ((k + 1) * Nat.factorial k) := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ < (k + 2) * ((k + 1) * Nat.factorial k) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (Nat.factorial_pos k))
        _ = (k + 1 + 1) * Nat.factorial (k + 1) := by rw [Nat.factorial_succ]

/-- Exponential-factorial separation for all `n ≥ 3`:
`2 ^ n * Nat.factorial n < po24Bound n`. -/
theorem po24Bound_gt_two_pow_mul_factorial {n : ℕ} (hn : 3 ≤ n) :
    2 ^ n * Nat.factorial n < po24Bound n := by
  have h1 : 2 ^ (n + 1) < (n + 1) * Nat.factorial n := two_pow_succ_lt_succ_mul_factorial hn
  have h2 : 2 * (2 ^ n * Nat.factorial n) < (n + 1) * (Nat.factorial n) ^ 2 := by
    calc 2 * (2 ^ n * Nat.factorial n) = 2 ^ (n + 1) * Nat.factorial n := by ring
      _ < ((n + 1) * Nat.factorial n) * Nat.factorial n :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.factorial_pos n)
      _ = (n + 1) * (Nat.factorial n) ^ 2 := by ring
  have h3 := two_mul_po24Bound_ge (show 1 ≤ n by omega)
  omega

/-- Classical `2n · n!` barrier separation for all `n ≥ 3`:
`2 * n * Nat.factorial n < po24Bound n`. -/
theorem po24Bound_gt_two_mul_n_mul_factorial {n : ℕ} (hn : 3 ≤ n) :
    2 * n * Nat.factorial n < po24Bound n := by
  have hpow : ∀ m : ℕ, 3 ≤ m → 2 * m < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        calc 2 * (k + 1) = 2 * k + 2 := by ring
          _ < 2 ^ k + 2 ^ k := by
              have h4 : 4 ≤ 2 ^ k := by
                calc 4 ≤ 2 ^ 3 := by decide
                  _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
              omega
          _ = 2 ^ (k + 1) := by ring
  have hlt : 2 * n * Nat.factorial n < 2 ^ n * Nat.factorial n :=
    Nat.mul_lt_mul_of_pos_right (hpow n hn) (Nat.factorial_pos n)
  exact lt_trans hlt (po24Bound_gt_two_pow_mul_factorial hn)

/-- Concrete exact values and Theorem 5 erratum witness for `n = 1, 2, 3, 4`:
`Nat.stirlingSecond 3 2 = 3` (not `1`) and `(3 + 1) * (Nat.factorial 3)^2 = 144 ≤ 230 = 2 * po24Bound 3`. -/
theorem po24_erratum_thm5_witness :
    po24Bound 1 = 1 ∧ po24Bound 2 = 7 ∧ po24Bound 3 = 115 ∧ po24Bound 4 = 3451 ∧
    Nat.stirlingSecond 3 2 = 3 ∧ (3 + 1) * (Nat.factorial 3) ^ 2 ≤ 2 * po24Bound 3 := by
  decide

end CountingOrderedTables

end PNP.OrderedPrefixTableRankTheorem
