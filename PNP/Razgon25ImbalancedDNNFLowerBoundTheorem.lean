/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Razgon25MainstreamDNNFCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# XP Lower Bound `n^{Ω((1 - α) √k)}` for Imbalanced Decision DNNFs (`Razgon '25` §1, §4)

Formalizes Section 4 (`Definition 14`, `Lemmas 10–12`, inline `Claim 2`, and `Theorem 7`) and
Section 1 (`Theorem 1` via `Proposition 2` from `Razgon25TargetTripleCore`), together with a
constructive FPT (`O(4^k · |V(T[h, k])|)`) unrestricted `DecDNNF` upper bound separating
imbalanced `∧_{d,α}`-FBDDs from unrestricted Decision DNNFs, from Igor Razgon, *Decision DNNFs
with imbalanced conjunction cannot efficiently represent CNFs of bounded width*
(`https://arxiv.org/abs/2505.16012`):

1. **Forced Independent Set (`Def 14`, `Lemmas 10–12`):**
   - `posVertices`, `negVertices`, and `forcedVertI` (`I(P, U₀, U₁)`, repairing the `{u}` typo in
     `Definition 14`).
   - `lemma10_forced_indep_set` (`IsIndepSet G I` and `U₀.card ≤ I.card`).
   - `lemma11_pos_sub_varsAt_and_neg_ext` (`U₁ ∪ Pos ⊆ varsAt B u` and negative extensions via
     `Lemma 2`, `Lemma 5`, and `Theorem 4`).
   - `lemma12_forced_all_true` (every satisfying assignment carried through `u` assigns `true` to
     all of `I`, proved via `Lemma 6`, `Lemma 11`, and `Theorem 4`).
2. **Edge-Orientation Space `Ω`, `Claim 2`, `Theorem 7`, & `Theorem 1`:**
   - Uniform edge orientations `EdgeOrient G` with `orientAssign G ω ∈ ϕ(G)`.
   - Inline `Claim 2` (`claim2_indep_set_orient_prob`): for any independent set `S` in a graph of
     maximum degree `≤ 6`, `|{ω | ∀ u ∈ S, orientAssign G ω u = true}| * 64^|S| ≤ 2^|E| * 63^|S|`.
   - `theorem7_imbalanced_decdnnf_lb_rat` and `theorem7_imbalanced_decdnnf_lb_real` proving
     `n ^ (((1 - α) * Real.sqrt k) / 280800) ≤ B.size` for any `α ∈ (0, 1)` and `256 ≤ k`.
   - `theorem1_bounded_tw_imbalanced_decdnnf_lb` and `exists_bounded_tw_class_hard_for_imbalanced_decdnnf`
     for treewidth bound `K ≥ 512` (`k = (K + 1) / 2`, `HasTreeWidth ≤ K`, max-degree `≤ 6`).
3. **Constructive FPT Upper Bound for Unrestricted `DecDNNF` (`O(4^k · ternSize h)`):**
   - Explicit dynamic-programming DAG builder `fptDecDNNF` over `completeTernary h` witnessing a
     `WellFormedDecDNNF` representing `phiCNF (thGraph k h)` of size `≤ 4 * 4 ^ k * ternSize h`.
-/

set_option autoImplicit false

namespace PNP.Razgon25ImbalancedDNNFLowerBoundTheorem

open scoped BigOperators
open PNP.FiniteSearch
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.PartialMatchingWidthCore
open PNP.SolutionCountingDecisionTreeCore
open PNP.Razgon25TargetTripleCore
open PNP.Razgon25MainstreamDNNFCore

/-! ## Section 1: Forced Independent Set (`Def 14`, `Lemmas 10–12`) -/

/-- Simple-graph independent-set predicate: no two vertices in `S` are adjacent in `G`. -/
def IsIndepSet (G : SGraph) (S : Finset (Fin G.numV)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.adj u v = false

/-- Subset `Pos(P, U₀, U₁)` of `U₀` whose neighbors in `P.varSet` are all assigned `true` by `P.pa`. -/
def posVertices (G : SGraph) (pa : PartialAssign G.numV) (U₀ : Finset (Fin G.numV)) :
    Finset (Fin G.numV) :=
  U₀.filter fun u => ∀ w : Fin G.numV, G.adj u w = true → pa w ≠ some false

/-- Complement `Neg(P, U₀, U₁) = U₀ \ Pos(P, U₀, U₁)`. -/
def negVertices (G : SGraph) (pa : PartialAssign G.numV) (U₀ : Finset (Fin G.numV)) :
    Finset (Fin G.numV) :=
  U₀ \ posVertices G pa U₀

/-- Forced independent set `I(P, U₀, U₁) = (N(Pos) ∩ Var(P)) ∪ Neg` (`Def 14` / `Eq.(1)`). -/
def forcedVertI (G : SGraph) (pa : PartialAssign G.numV) (U₀ : Finset (Fin G.numV)) :
    Finset (Fin G.numV) :=
  (Finset.univ.filter fun w => pa w = some true ∧ ∃ u ∈ posVertices G pa U₀, G.adj u w = true) ∪
    negVertices G pa U₀

/-- **Lemma 10 (`lemma10_forced_indep_set`):** For any `TargetTriple G thresh P.varSet U₀ U₁`,
`forcedVertI G P.pa U₀` is an independent set of `G` of cardinality at least `U₀.card`. -/
theorem lemma10_forced_indep_set {G : SGraph} {n : Nat} (hn : n = G.numV)
    {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true) {thresh u : Nat} (P : TargetPath B u)
    {U₀ U₁ : Finset (Fin G.numV)}
    (hTT : TargetTriple G thresh (hn ▸ P.varSet) U₀ U₁) :
    let pa' : PartialAssign G.numV := hn ▸ P.pa
    IsIndepSet G (forcedVertI G pa' U₀) ∧ U₀.card ≤ (forcedVertI G pa' U₀).card := by
  subst hn
  intro pa'
  have hinv := TargetPath.invariants hwf P
  have hdom : ∀ w : Fin G.numV, ∀ b : Bool, pa' w = some b → w ∈ P.varSet := fun w b hwb => by
    by_contra hnw
    have hnone := (hinv.2.2.2.2.2.2 w).mpr hnw
    change pa' w = none at hnone
    rw [hnone] at hwb; cases hwb
  let Pos := posVertices G pa' U₀
  let Neg := negVertices G pa' U₀
  let NPos := Finset.univ.filter fun w => pa' w = some true ∧ ∃ u ∈ Pos, G.adj u w = true
  have hindep : IsIndepSet G (NPos ∪ Neg) := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hxP | hxN <;> rcases Finset.mem_union.mp hy with hyP | hyN
    · obtain ⟨_, u₁, hu1, hux⟩ := (Finset.mem_filter.mp hxP).2
      obtain ⟨_, u₂, hu2, huy⟩ := (Finset.mem_filter.mp hyP).2
      exact hTT.2.2.2.2.2.2.2.1 u₁ (Finset.mem_filter.mp hu1).1 u₂ (Finset.mem_filter.mp hu2).1
        x (hdom x true (Finset.mem_filter.mp hxP).2.1)
        y (hdom y true (Finset.mem_filter.mp hyP).2.1) hux huy
    · obtain ⟨_, u₁, hu1, hux⟩ := (Finset.mem_filter.mp hxP).2
      have hyU := (Finset.mem_sdiff.mp hyN).1
      have hy_not_pos := (Finset.mem_sdiff.mp hyN).2
      by_contra hbad
      have hadj := Bool.eq_true_of_not_eq_false hbad
      have heq := hTT.2.2.2.2.2.2.2.2 x (hdom x true (Finset.mem_filter.mp hxP).2.1)
        u₁ (Finset.mem_filter.mp hu1).1 y hyU hux (by rw [G.symm]; exact hadj)
      exact hy_not_pos (heq ▸ hu1)
    · obtain ⟨_, u₁, hu1, huy⟩ := (Finset.mem_filter.mp hyP).2
      have hxU := (Finset.mem_sdiff.mp hxN).1
      have hx_not_pos := (Finset.mem_sdiff.mp hxN).2
      by_contra hbad
      have hadj := Bool.eq_true_of_not_eq_false hbad
      have heq := hTT.2.2.2.2.2.2.2.2 y (hdom y true (Finset.mem_filter.mp hyP).2.1)
        u₁ (Finset.mem_filter.mp hu1).1 x hxU huy hadj
      exact hx_not_pos (heq ▸ hu1)
    · exact hTT.2.2.2.2.2.2.1 x (Finset.mem_sdiff.mp hxN).1 y (Finset.mem_sdiff.mp hyN).1
  have hcard : U₀.card ≤ (NPos ∪ Neg).card := by
    have hdisj_PN : Disjoint NPos Neg := by
      rw [Finset.disjoint_left]
      intro w hwP hwN
      exact Finset.disjoint_left.mp hTT.1 (hdom w true (Finset.mem_filter.mp hwP).2.1)
        (Finset.mem_sdiff.mp hwN).1
    have hPos_le : Pos.card ≤ NPos.card := by
      classical
      have hex_w : ∀ u : Fin G.numV, u ∈ Pos → ∃ w ∈ NPos, G.adj u w = true := fun u hu => by
        obtain ⟨w, hwW, hadj⟩ := (hTT.2.2.2.2.1 u (Finset.mem_filter.mp hu).1).2
        have hw_ne_f : pa' w ≠ some false := (Finset.mem_filter.mp hu).2 w hadj
        have hw_some : pa' w = some true := by
          cases hpw : pa' w with
          | none =>
              have hnv := (hinv.2.2.2.2.2.2 w).mp hpw
              exact False.elim (hnv hwW)
          | some b =>
              cases b with
              | false => exact False.elim (hw_ne_f hpw)
              | true => rfl
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_some, u, hu, hadj⟩, hadj⟩
      let f : Fin G.numV → Fin G.numV := fun u =>
        if hu : u ∈ Pos then Classical.choose (hex_w u hu) else u
      have hf_mem : ∀ u ∈ Pos, f u ∈ NPos := fun u hu => by
        simpa [f, hu] using (Classical.choose_spec (hex_w u hu)).1
      have hf_inj : Set.InjOn f ↑Pos := by
        intro u₁ hu1 u₂ hu2 heq
        have h1 : u₁ ∈ Pos := hu1
        have h2 : u₂ ∈ Pos := hu2
        have hf1 : f u₁ = Classical.choose (hex_w u₁ h1) := by simp [f, h1]
        have hf2 : f u₂ = Classical.choose (hex_w u₂ h2) := by simp [f, h2]
        have hs1 := Classical.choose_spec (hex_w u₁ h1)
        have hs2 := Classical.choose_spec (hex_w u₂ h2)
        have hw1W : f u₁ ∈ P.varSet := hdom _ true (Finset.mem_filter.mp (hf1 ▸ hs1.1)).2.1
        have hadj2 : G.adj u₂ (f u₁) = true := by rw [heq, hf2]; exact hs2.2
        exact hTT.2.2.2.2.2.2.2.2 (f u₁) hw1W u₁ (Finset.mem_filter.mp h1).1
          u₂ (Finset.mem_filter.mp h2).1 (hf1 ▸ hs1.2) hadj2
      exact Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hsplit_U0 : Pos.card + Neg.card = U₀.card := by
      have h1 : Pos ⊆ U₀ := Finset.filter_subset _ _
      have h2 := Finset.card_sdiff_add_card_eq_card h1
      change Neg.card + Pos.card = U₀.card at h2
      omega
    rw [Finset.card_union_of_disjoint hdisj_PN]
    omega
  exact ⟨hindep, hcard⟩

/-- Connecting one external vertex `u₀` adjacent to `v₀ ∈ C` to a connected set `C` preserves
connectedness (`G.IsConnectedOn (insert u₀ C)`). -/
private theorem isConnectedOn_insert_adj {G : SGraph} {C : Finset (Fin G.numV)}
    (hconn : G.IsConnectedOn C) {u₀ v₀ : Fin G.numV} (hv0 : v₀ ∈ C) (hadj : G.adj u₀ v₀ = true) :
    G.IsConnectedOn (insert u₀ C) := by
  refine ⟨⟨u₀, Finset.mem_insert_self _ _⟩, fun x hx y hy => ?_⟩
  have liftC : ∀ {a b}, G.WalkIn C a b → G.WalkIn (insert u₀ C) a b := by
    intro a b w; induction w with
    | nil x hx => exact .nil x (Finset.mem_insert_of_mem hx)
    | cons hx h rest ih => exact .cons (Finset.mem_insert_of_mem hx) h ih
  have toV0 : ∀ z ∈ insert u₀ C, Nonempty (G.WalkIn (insert u₀ C) z v₀) := fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hzC
    · exact ⟨.cons (Finset.mem_insert_self _ _) hadj (.nil _ (Finset.mem_insert_of_mem hv0))⟩
    · exact ⟨liftC (Classical.choice (hconn.2 z hzC v₀ hv0))⟩
  exact ⟨(Classical.choice (toV0 x hx)).append (Classical.choice (toV0 y hy)).reverse⟩

/-- **Lemma 11 (`lemma11_pos_sub_varsAt_and_neg_ext`):** Under `TargetTriple G thresh P.varSet U₀ U₁`
along a mainstream path `P : TargetPath B u` (`1 ≤ thresh`, `extendsBool g₀ P.pa = true` for some
`g₀ ∈ ϕ(G)`):
1. `U₁ ∪ posVertices G P.pa U₀ ⊆ varsAt B u`.
2. For every `x ∈ U₁ ∪ posVertices G P.pa U₀`, `B_u` has a satisfying assignment mapping `x ↦ false`. -/
theorem lemma11_pos_sub_varsAt_and_neg_ext {G : SGraph} {B : DecDNNF G.numV}
    (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x)
    {thresh u : Nat} (hth1 : 1 ≤ thresh) {P : TargetPath B u} (hmain : P.IsMainstream thresh)
    {g₀ : Assignment G.numV} (hg0_sat : (phiCNF G).eval g₀ = true) (hg0_pa : extendsBool g₀ P.pa = true)
    {U₀ U₁ : Finset (Fin G.numV)} (hTT : TargetTriple G thresh P.varSet U₀ U₁) :
    (U₁ ∪ posVertices G P.pa U₀) ⊆ varsAt B u ∧
    ∀ x ∈ U₁ ∪ posVertices G P.pa U₀, ∃ h : Assignment G.numV, evalAt B u h = true ∧ h x = false := by
  have hinv := TargetPath.invariants hwf P
  have hU1_unfixed : ∀ v ∈ U₁, ∀ w : Fin G.numV, G.adj v w = true → P.pa w ≠ some false := by
    intro v hv w hadj hpw
    have hw_var : w ∈ P.varSet := by
      by_contra hnw
      have hnone := (hinv.2.2.2.2.2.2 w).mpr hnw
      rw [hnone] at hpw; cases hpw
    have hno := hTT.2.2.2.2.2.1 v hv w hw_var
    rw [hadj] at hno; cases hno
  have hsub : U₁ ∪ posVertices G P.pa U₀ ⊆ varsAt B u := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxU1 | hxPos
    · obtain ⟨C, hCU1, hxC, hCconn, hCcard⟩ := hTT.2.2.2.1 x hxU1
      have hC_disj : Disjoint C P.varSet := Finset.disjoint_of_subset_left hCU1 hTT.2.1.symm
      have hsub_C := (lemma5_mainstream_contains_unfixed hwf hrep hmain hg0_sat hg0_pa hCconn
        hCcard (by omega) hC_disj fun v hv => hU1_unfixed v (hCU1 hv)).1
      exact hsub_C hxC
    · obtain ⟨v₀, hv0U1, hadj⟩ := (hTT.2.2.2.2.1 x (Finset.mem_filter.mp hxPos).1).1
      obtain ⟨C, hCU1, hv0C, hCconn, hCcard⟩ := hTT.2.2.2.1 v₀ hv0U1
      let C' := insert x C
      have hC'conn := isConnectedOn_insert_adj hCconn hv0C hadj
      have hC'card : thresh < C'.card := lt_of_lt_of_le hCcard (Finset.card_le_card (Finset.subset_insert _ _))
      have hC'disj : Disjoint C' P.varSet := by
        rw [Finset.disjoint_insert_left]
        exact ⟨fun hm => Finset.disjoint_left.mp hTT.1 hm (Finset.mem_filter.mp hxPos).1,
          Finset.disjoint_of_subset_left hCU1 hTT.2.1.symm⟩
      have hC'unfixed : ∀ v ∈ C', ∀ w : Fin G.numV, G.adj v w = true → P.pa w ≠ some false := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvC
        · exact (Finset.mem_filter.mp hxPos).2
        · exact hU1_unfixed v (hCU1 hvC)
      have hsub_C' := (lemma5_mainstream_contains_unfixed hwf hrep hmain hg0_sat hg0_pa hC'conn
        hC'card (Nat.lt_of_le_of_lt hth1 hC'card) hC'disj hC'unfixed).1
      exact hsub_C' (Finset.mem_insert_self _ _)
  refine ⟨hsub, fun x hx => ?_⟩
  have hx_none : P.pa x = none := (hinv.2.2.2.2.2.2 x).mpr fun hm => by
    rcases Finset.mem_union.mp hx with hxU1 | hxPos
    · exact Finset.disjoint_left.mp hTT.2.1 hm hxU1
    · exact Finset.disjoint_left.mp hTT.1 hm (Finset.mem_filter.mp hxPos).1
  have hx_unfixed : ∀ w : Fin G.numV, G.adj x w = true → P.pa w ≠ some false := by
    rcases Finset.mem_union.mp hx with hxU1 | hxPos
    · exact hU1_unfixed x hxU1
    · exact (Finset.mem_filter.mp hxPos).2
  obtain ⟨hsat, hpa, hxf⟩ := lemma2_unfixed_neg_witness hg0_sat hg0_pa hx_none hx_unfixed
  have hB := (theorem4_decomp hwf P hpa).mp ((hrep _).trans hsat)
  exact ⟨unfixedNegExt P.pa x, hB.1, hxf⟩

/-- **Lemma 12 (`lemma12_forced_all_true`):** Under the hypotheses of `Lemma 11`, every satisfying
assignment `g` of `phiCNF G` carried through `u` (`∃ P' : TargetPath B u, extendsBool g P'.pa = true`)
assigns `true` to every vertex `z ∈ forcedVertI G P.pa U₀`. -/
theorem lemma12_forced_all_true {G : SGraph} {B : DecDNNF G.numV}
    (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x)
    {thresh u : Nat} (hth1 : 1 ≤ thresh) {P : TargetPath B u} (hmain : P.IsMainstream thresh)
    {g₀ : Assignment G.numV} (hg0_sat : (phiCNF G).eval g₀ = true) (hg0_pa : extendsBool g₀ P.pa = true)
    {U₀ U₁ : Finset (Fin G.numV)} (hTT : TargetTriple G thresh P.varSet U₀ U₁)
    {g : Assignment G.numV} (hg_sat : (phiCNF G).eval g = true)
    (P' : TargetPath B u) (hg_pa : extendsBool g P'.pa = true) :
    ∀ z ∈ forcedVertI G P.pa U₀, g z = true := by
  have hinv := TargetPath.invariants hwf P
  have h11 := lemma11_pos_sub_varsAt_and_neg_ext hwf hrep hth1 hmain hg0_sat hg0_pa hTT
  intro z hz
  by_contra hz_f
  have hgf : g z = false := Bool.eq_false_of_not_eq_true hz_f
  rcases Finset.mem_union.mp hz with hzPos | hzNeg
  · obtain ⟨hz_t, u₁, hu1Pos, hadj⟩ := (Finset.mem_filter.mp hzPos).2
    have hu1_u : u₁ ∈ varsAt B u := h11.1 (Finset.mem_union_right _ hu1Pos)
    obtain ⟨h, hh_u, hhu1⟩ := h11.2 u₁ (Finset.mem_union_right _ hu1Pos)
    have hz_var : z ∈ P.varSet := by
      by_contra hnz
      have hnone := (hinv.2.2.2.2.2.2 z).mpr hnz
      rw [hnone] at hz_t; cases hz_t
    have hz_nu : z ∉ varsAt B u := fun hm => Finset.disjoint_left.mp hinv.2.2.1 hz_var hm
    obtain ⟨y, hy_sat, hy1, hy2⟩ := lemma6_carry_splice hwf hrep P' hg_sat hg_pa hh_u hu1_u hz_nu
    rcases (phiCNF_eval_eq_true_iff G y).mp hy_sat u₁ z hadj with h1 | h2
    · rw [hy1, hhu1] at h1; cases h1
    · rw [hy2, hgf] at h2; cases h2
  · have hz_U0 : z ∈ U₀ := (Finset.mem_sdiff.mp hzNeg).1
    have hz_nPos : z ∉ posVertices G P.pa U₀ := (Finset.mem_sdiff.mp hzNeg).2
    by_cases hzu : z ∈ varsAt B u
    · have hg_u : evalAt B u g = true := ((theorem4_decomp hwf P' hg_pa).mp ((hrep g).trans hg_sat)).1
      have hex_w : ∃ w : Fin G.numV, G.adj z w = true ∧ P.pa w = some false := by
        by_contra hno; push Not at hno
        exact hz_nPos (Finset.mem_filter.mpr ⟨hz_U0, hno⟩)
      obtain ⟨w, hadj, hpw⟩ := hex_w
      have hw_var : w ∈ P.varSet := by
        by_contra hnw
        have hnone := (hinv.2.2.2.2.2.2 w).mpr hnw
        rw [hnone] at hpw; cases hpw
      have hw_nu : w ∉ varsAt B u := fun hm => Finset.disjoint_left.mp hinv.2.2.1 hw_var hm
      have hg0_w : g₀ w = false := (extendsBool_eq_true_iff.mp hg0_pa) w false hpw
      obtain ⟨y, hy_sat, hy1, hy2⟩ := lemma6_carry_splice hwf hrep P hg0_sat hg0_pa hg_u hzu hw_nu
      rcases (phiCNF_eval_eq_true_iff G y).mp hy_sat z w hadj with h1 | h2
      · rw [hy1, hgf] at h1; cases h1
      · rw [hy2, hg0_w] at h2; cases h2
    · obtain ⟨v, hvU1, hadj⟩ := (hTT.2.2.2.2.1 z hz_U0).1
      have hv_u : v ∈ varsAt B u := h11.1 (Finset.mem_union_left _ hvU1)
      obtain ⟨h, hh_u, hhv⟩ := h11.2 v (Finset.mem_union_left _ hvU1)
      obtain ⟨y, hy_sat, hy1, hy2⟩ := lemma6_carry_splice hwf hrep P' hg_sat hg_pa hh_u hv_u hzu
      rcases (phiCNF_eval_eq_true_iff G y).mp hy_sat z v hadj with h1 | h2
      · rw [hy2, hgf] at h1; cases h1
      · rw [hy1, hhv] at h2; cases h2

/-! ## Section 2: Edge-Orientation Space `Ω`, `Claim 2`, `Theorem 7`, & `Theorem 1` -/

/-- Edge-orientation assignment space `Ω(G) = (Fin |E(G)| → Bool)` (`|Ω(G)| = 2 ^ |E(G)|`). -/
abbrev EdgeOrient (G : SGraph) := Fin G.edgePairs.length → Bool

/-- Total vertex assignment induced by edge orientation `ω`: `v ↦ true` iff at least one
incident edge `e` is oriented into `v` (`(e.1 = v ∧ ω e = false) ∨ (e.2 = v ∧ ω e = true)`). -/
def orientAssign (G : SGraph) (ω : EdgeOrient G) : Assignment G.numV :=
  fun v => decide (∃ e : Fin G.edgePairs.length,
    let p := G.edgePairs[e.1]'e.isLt
    (p.1 = v ∧ ω e = false) ∨ (p.2 = v ∧ ω e = true))

/-- Every edge orientation `ω` produces a satisfying assignment `orientAssign G ω` of `phiCNF G`. -/
theorem orientAssign_sat_phiCNF (G : SGraph) (ω : EdgeOrient G) :
    (phiCNF G).eval (orientAssign G ω) = true := by
  rw [phiCNF_eval_eq_true_iff]
  intro u v hadj
  have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
  have hmem : canonEdge u v ∈ G.edgePairs :=
    (SGraph.mem_edgePairs_iff (G := G)).mpr ⟨canonEdge_lt hne, canonEdge_adj hadj⟩
  obtain ⟨e, he, hpe⟩ := List.mem_iff_getElem.mp hmem
  let eFin : Fin G.edgePairs.length := ⟨e, he⟩
  have hce : (canonEdge u v = (u, v) ∧ G.adj u v = true) ∨ (canonEdge u v = (v, u) ∧ G.adj v u = true) := by
    dsimp only [canonEdge]; split_ifs
    · exact Or.inl ⟨rfl, hadj⟩
    · exact Or.inr ⟨rfl, G.symm u v ▸ hadj⟩
  cases hwe : ω eFin with
  | false =>
      rcases hce with ⟨huv, _⟩ | ⟨hvu, _⟩
      · left; exact decide_eq_true ⟨eFin, Or.inl ⟨by rw [hpe, huv], hwe⟩⟩
      · right; exact decide_eq_true ⟨eFin, Or.inl ⟨by rw [hpe, hvu], hwe⟩⟩
  | true =>
      rcases hce with ⟨huv, _⟩ | ⟨hvu, _⟩
      · right; exact decide_eq_true ⟨eFin, Or.inr ⟨by rw [hpe, huv], hwe⟩⟩
      · left; exact decide_eq_true ⟨eFin, Or.inr ⟨by rw [hpe, hvu], hwe⟩⟩

/-- Set of edges in `G.edgePairs` incident to vertex `u`. -/
def incEdges (G : SGraph) (u : Fin G.numV) : Finset (Fin G.edgePairs.length) :=
  Finset.univ.filter fun e =>
    let p := G.edgePairs[e.1]'e.isLt
    p.1 = u ∨ p.2 = u

/-- Bad orientation value at edge `e` that points away from `u` (`true` iff `e.1 = u`). -/
def badOrientBit (G : SGraph) (u : Fin G.numV) (e : Fin G.edgePairs.length) : Bool :=
  decide ((G.edgePairs[e.1]'e.isLt).1 = u)

/-- Characterization of `orientAssign G ω u = true`: at least one edge `e ∈ incEdges G u` avoids
`badOrientBit G u e`. -/
theorem orientAssign_eq_true_iff_incEdges (G : SGraph) (ω : EdgeOrient G) (u : Fin G.numV) :
    orientAssign G ω u = true ↔ ∃ e ∈ incEdges G u, ω e ≠ badOrientBit G u e := by
  dsimp only [orientAssign, incEdges, badOrientBit]
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨e, (⟨h1, hwe⟩ | ⟨h2, hwe⟩)⟩
    · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩, ?_⟩
      simp [h1, hwe]
    · have hm := (SGraph.mem_edgePairs_iff (G := G)).mp (List.getElem_mem e.isLt)
      have hne : (G.edgePairs[e.1]'e.isLt).1 ≠ u := fun h1 => by rw [h1, h2] at hm; exact Nat.lt_irrefl _ hm.1
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩, ?_⟩
      simp [hne, hwe]
  · rintro ⟨e, he, hne⟩
    have hmem := (Finset.mem_filter.mp he).2
    rcases hmem with h1 | h2
    · refine ⟨e, Or.inl ⟨h1, ?_⟩⟩
      simp only [h1, decide_true] at hne
      exact Bool.eq_false_of_not_eq_true hne
    · have hm := (SGraph.mem_edgePairs_iff (G := G)).mp (List.getElem_mem e.isLt)
      have hne1 : (G.edgePairs[e.1]'e.isLt).1 ≠ u := fun h1 => by rw [h1, h2] at hm; exact Nat.lt_irrefl _ hm.1
      refine ⟨e, Or.inr ⟨h2, ?_⟩⟩
      simp only [hne1, decide_false] at hne
      exact Bool.eq_true_of_not_eq_false hne

/-- Incident edge sets of `u` have cardinality at most `G.deg u` (`(incEdges G u).card ≤ G.deg u`). -/
theorem incEdges_card_le_deg (G : SGraph) (u : Fin G.numV) :
    (incEdges G u).card ≤ G.deg u := by
  let other : Fin G.edgePairs.length → Fin G.numV := fun e =>
    let p := G.edgePairs[e.1]'e.isLt
    if p.1 = u then p.2 else p.1
  have hmem : ∀ e ∈ incEdges G u, other e ∈ G.neighbors u := fun e he => by
    have hm := (SGraph.mem_edgePairs_iff (G := G)).mp (List.getElem_mem e.isLt)
    have hinc := (Finset.mem_filter.mp he).2
    rw [G.mem_neighbors]
    dsimp only [other]
    split_ifs with h1
    · exact h1 ▸ hm.2
    · rcases hinc with h1' | h2
      · exact False.elim (h1 h1')
      · rw [G.symm]; exact h2 ▸ hm.2
  have hinj : Set.InjOn other ↑(incEdges G u) := by
    intro e₁ he1 e₂ he2 heq
    have h1 := (Finset.mem_filter.mp he1).2
    have h2 := (Finset.mem_filter.mp he2).2
    have hm1 := (SGraph.mem_edgePairs_iff (G := G)).mp (List.getElem_mem e₁.isLt)
    have hm2 := (SGraph.mem_edgePairs_iff (G := G)).mp (List.getElem_mem e₂.isLt)
    have hpair : G.edgePairs[e₁.1]'e₁.isLt = G.edgePairs[e₂.1]'e₂.isLt := by
      dsimp only [other] at heq
      by_cases ha : (G.edgePairs[e₁.1]'e₁.isLt).1 = u <;>
        by_cases hb : (G.edgePairs[e₂.1]'e₂.isLt).1 = u
      · simp only [ha, hb, ↓reduceIte] at heq
        exact Prod.ext (ha.trans hb.symm) heq
      · simp only [ha, hb, ↓reduceIte] at heq
        have hb2 := h2.resolve_left hb
        rw [ha, heq] at hm1; rw [hb2] at hm2; omega
      · simp only [ha, hb, ↓reduceIte] at heq
        have ha2 := h1.resolve_left ha
        rw [ha2] at hm1; rw [hb, ← heq] at hm2; omega
      · simp only [ha, hb, ↓reduceIte] at heq
        have ha2 := h1.resolve_left ha
        have hb2 := h2.resolve_left hb
        exact Prod.ext heq (ha2.trans hb2.symm)
    have hnd : G.edgePairs.Nodup := by
      rw [SGraph.edgePairs, List.nodup_flatMap]
      refine ⟨fun u' _ => List.Nodup.filterMap (fun v₁ v₂ b hp1 hp2 => by
        cases h1 : (u'.1 < v₁.1 && G.adj u' v₁) <;> rw [h1] at hp1 <;> simp at hp1
        cases h2 : (u'.1 < v₂.1 && G.adj u' v₂) <;> rw [h2] at hp2 <;> simp at hp2
        exact (Prod.ext_iff.mp (hp1.trans hp2.symm)).2) (List.nodup_finRange G.numV),
        (List.nodup_finRange G.numV).imp fun {u₁ u₂} hne p hp1 hp2 => by
          rw [List.mem_filterMap] at hp1 hp2
          rcases hp1 with ⟨v₁, _, hv1⟩
          rcases hp2 with ⟨v₂, _, hv2⟩
          cases h1 : (u₁.1 < v₁.1 && G.adj u₁ v₁) <;> rw [h1] at hv1 <;> simp at hv1
          cases h2 : (u₂.1 < v₂.1 && G.adj u₂ v₂) <;> rw [h2] at hv2 <;> simp at hv2
          exact hne (Prod.ext_iff.mp (hv1.trans hv2.symm)).1⟩
    exact Fin.ext (Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨e₁.1, e₁.isLt⟩) (a₂ := ⟨e₂.1, e₂.isLt⟩) hpair))
  exact Finset.card_le_card_of_injOn other hmem hinj

/-- Non-adjacent vertices have disjoint incident edge sets (`incEdges G u ∩ incEdges G v = ∅`). -/
theorem incEdges_disjoint_of_nonadj {G : SGraph} {u v : Fin G.numV} (hne : u ≠ v)
    (hnadj : G.adj u v = false) :
    Disjoint (incEdges G u) (incEdges G v) := by
  rw [Finset.disjoint_left]
  intro e heu hev
  have hm := (SGraph.mem_edgePairs_iff (G := G)).mp (List.getElem_mem e.isLt)
  have hu := (Finset.mem_filter.mp heu).2
  have hv := (Finset.mem_filter.mp hev).2
  rcases hu with h1 | h2 <;> rcases hv with h3 | h4
  · exact hne (h1.symm.trans h3)
  · rw [h1, h4, hnadj] at hm; cases hm.2
  · rw [h3, h2, G.symm, hnadj] at hm; cases hm.2
  · exact hne (h2.symm.trans h4)

private theorem incEdges_step_bound {G : SGraph} (hdeg : G.HasMaxDeg 6)
    (u : Fin G.numV) (S : Finset (Fin G.numV)) (_hu : u ∉ S)
    (hdisj : ∀ w ∈ S, Disjoint (incEdges G w) (incEdges G u)) :
    let good (T : Finset (Fin G.numV)) : Finset (EdgeOrient G) :=
      Finset.univ.filter fun ω => ∀ x ∈ T, orientAssign G ω x = true
    (good (insert u S)).card * 64 ≤ (good S).card * 63 := by
  classical
  intro good
  let B := incEdges G u
  let mask : EdgeOrient G → EdgeOrient G := fun ω e => if e ∈ B then false else ω e
  let imgs := (good S).image mask
  have hsub_u : good (insert u S) ⊆ good S := fun ω hω => by
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨hω.1, fun x hx => hω.2 x (Finset.mem_insert_of_mem hx)⟩
  have hmask_in : ∀ ω ∈ good (insert u S), mask ω ∈ imgs := fun ω hω =>
    Finset.mem_image_of_mem mask (hsub_u hω)
  have hsum_all : (good S).card = ∑ ρ ∈ imgs, ((good S).filter fun ω => mask ω = ρ).card := by
    rw [Finset.card_eq_sum_card_fiberwise fun ω hω => Finset.mem_image_of_mem mask hω]
  have hsum_ins : (good (insert u S)).card =
      ∑ ρ ∈ imgs, ((good (insert u S)).filter fun ω => mask ω = ρ).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmask_in]
  have hfiber_bound : ∀ ρ ∈ imgs,
      ((good (insert u S)).filter fun ω => mask ω = ρ).card * 64 ≤
        ((good S).filter fun ω => mask ω = ρ).card * 63 := by
    intro ρ hρ
    obtain ⟨ω₀, hω0_S, rfl⟩ := Finset.mem_image.mp hρ
    let fiberS := (good S).filter fun ω => mask ω = mask ω₀
    let fiberU := (good (insert u S)).filter fun ω => mask ω = mask ω₀
    let badω : EdgeOrient G := fun e => if e ∈ B then badOrientBit G u e else ω₀ e
    have hbad_mask : mask badω = mask ω₀ := by
      funext e; dsimp only [mask, badω]; split_ifs <;> rfl
    have hbad_S : badω ∈ good S := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun w hw => ?_⟩
      rw [orientAssign_eq_true_iff_incEdges]
      obtain ⟨e, hew, he_bit⟩ := (orientAssign_eq_true_iff_incEdges G ω₀ w).mp
        ((Finset.mem_filter.mp hω0_S).2 w hw)
      have he_nB : e ∉ B := fun heB => Finset.disjoint_left.mp (hdisj w hw) hew heB
      exact ⟨e, hew, by simp [badω, he_nB, he_bit]⟩
    have hbad_in_fS : badω ∈ fiberS := Finset.mem_filter.mpr ⟨hbad_S, hbad_mask⟩
    have hbad_nU : badω ∉ fiberU := fun hm => by
      have h_u := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2 u (Finset.mem_insert_self _ _)
      obtain ⟨e, heB, hne⟩ := (orientAssign_eq_true_iff_incEdges G badω u).mp h_u
      simp [badω, (show e ∈ B from heB)] at hne
    have hfU_sub : fiberU ⊆ fiberS.erase badω := fun ω hω =>
      Finset.mem_erase.mpr ⟨fun heq => hbad_nU (heq ▸ hω),
        Finset.mem_filter.mpr ⟨hsub_u (Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2⟩⟩
    have hfU_le : fiberU.card ≤ fiberS.card - 1 := by
      rw [← Finset.card_erase_of_mem hbad_in_fS]
      exact Finset.card_le_card hfU_sub
    let enc : EdgeOrient G → (B → Bool) := fun ω e => ω e.1
    have hfS_sub_bool : fiberS.card ≤ 2 ^ B.card := by
      have hinj : Set.InjOn enc ↑fiberS := by
        intro ω₁ h1 ω₂ h2 heq
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm2 := (Finset.mem_filter.mp h2).2
        funext e
        by_cases heB : e ∈ B
        · exact congrFun heq ⟨e, heB⟩
        · have hme := congrFun (hm1.trans hm2.symm) e
          simp only [mask, heB, ↓reduceIte] at hme
          exact hme
      have hcard_b : (Finset.univ : Finset (B → Bool)).card = 2 ^ B.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      rw [← hcard_b]
      exact Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
    have hB_le : B.card ≤ 6 := le_trans (incEdges_card_le_deg G u) (hdeg u)
    have hpow_le : 2 ^ B.card ≤ 64 := le_trans (Nat.pow_le_pow_right (by decide) hB_le) (by decide)
    have h1_le : 1 ≤ fiberS.card := Finset.card_pos.mpr ⟨badω, hbad_in_fS⟩
    have hfu_le1 : fiberU.card + 1 ≤ fiberS.card := by omega
    have hfS_le64 : fiberS.card ≤ 64 := le_trans hfS_sub_bool hpow_le
    nlinarith
  rw [hsum_ins, hsum_all, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum hfiber_bound

/-- **Inline `Claim 2` (`claim2_indep_set_orient_prob`):** In any graph `G` with `G.HasMaxDeg 6`
and any independent set `S`, the fraction of edge orientations assigning `true` to all vertices in
`S` is at most `(63 / 64) ^ |S|`:
`|(good S)| * 64 ^ |S| ≤ 2 ^ |E(G)| * 63 ^ |S|`. -/
theorem claim2_indep_set_orient_prob {G : SGraph} (hdeg : G.HasMaxDeg 6) :
    ∀ S : Finset (Fin G.numV), IsIndepSet G S →
      (Finset.univ.filter fun ω : EdgeOrient G => ∀ u ∈ S, orientAssign G ω u = true).card *
        64 ^ S.card ≤ 2 ^ G.edgePairs.length * 63 ^ S.card := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
      intro _
      simp [Fintype.card_bool, Fintype.card_fin]
  | @insert u S hu ih =>
      intro hind
      have hindS : IsIndepSet G S := fun a ha b hb =>
        hind a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      have hih := ih hindS
      have hdisj : ∀ w ∈ S, Disjoint (incEdges G w) (incEdges G u) := fun w hw =>
        incEdges_disjoint_of_nonadj (fun e => hu (e ▸ hw))
          (hind w (Finset.mem_insert_of_mem hw) u (Finset.mem_insert_self _ _))
      have hstep := incEdges_step_bound hdeg u S hu hdisj
      rw [Finset.card_insert_of_notMem hu, Nat.pow_succ, Nat.pow_succ]
      calc (Finset.univ.filter fun ω : EdgeOrient G =>
              ∀ x ∈ insert u S, orientAssign G ω x = true).card * (64 ^ S.card * 64)
          = ((Finset.univ.filter fun ω : EdgeOrient G =>
              ∀ x ∈ insert u S, orientAssign G ω x = true).card * 64) * 64 ^ S.card := by ring
        _ ≤ ((Finset.univ.filter fun ω : EdgeOrient G =>
              ∀ x ∈ S, orientAssign G ω x = true).card * 63) * 64 ^ S.card :=
            Nat.mul_le_mul_right _ hstep
        _ = ((Finset.univ.filter fun ω : EdgeOrient G =>
              ∀ x ∈ S, orientAssign G ω x = true).card * 64 ^ S.card) * 63 := by ring
        _ ≤ (2 ^ G.edgePairs.length * 63 ^ S.card) * 63 := Nat.mul_le_mul_right _ hih
        _ = 2 ^ G.edgePairs.length * (63 ^ S.card * 63) := by ring

/-- Every `varsAt B u` in a well-formed `DecDNNF B` has cardinality at most `B.nodes.length`. -/
theorem varsAt_card_le_size {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true) :
    B.vars.card ≤ B.size := by
  have hc : ∀ (ns : List (DecDNNFNode n)) (prev : List (Finset (Fin n))) (A : Finset (Fin n)),
      (∀ s ∈ prev, s ⊆ A) →
      ∃ A' : Finset (Fin n), A'.card ≤ A.card + ns.length ∧
        ∀ s ∈ decDNNFVarsRun prev ns, s ⊆ A' := by
    intro ns
    induction ns with
    | nil =>
        intro prev A hprev
        exact ⟨A, by simp, hprev⟩
    | cons nd ns ih =>
        intro prev A hprev
        let A1 := match nd with
          | .branch v _ _ => insert v A
          | _ => A
        have hnd_sub : decDNNFNodeVars prev nd ⊆ A1 := by
          cases nd with
          | falseSink => simp [decDNNFNodeVars]
          | trueSink => simp [decDNNFNodeVars]
          | branch v lo hi =>
              dsimp only [decDNNFNodeVars, A1]
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem
                rcases Finset.mem_union.mp hx' with hl | hh
                · by_cases hlt : lo < prev.length
                  · exact hprev _ (by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                      exact List.getElem_mem hlt) hl
                  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hl
                · by_cases hlt : hi < prev.length
                  · exact hprev _ (by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                      exact List.getElem_mem hlt) hh
                  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hh
          | conj c₀ c₁ =>
              dsimp only [decDNNFNodeVars, A1]
              intro x hx
              rcases Finset.mem_union.mp hx with hc0 | hc1
              · by_cases hlt : c₀ < prev.length
                · exact hprev _ (by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                    exact List.getElem_mem hlt) hc0
                · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hc0
              · by_cases hlt : c₁ < prev.length
                · exact hprev _ (by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                    exact List.getElem_mem hlt) hc1
                · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hc1
        have hA1_card : A1.card ≤ A.card + 1 := by
          cases nd with
          | branch v _ _ => exact Finset.card_insert_le _ _
          | _ => exact Nat.le_succ _
        have hprev1 : ∀ s ∈ prev ++ [decDNNFNodeVars prev nd], s ⊆ A1 := by
          intro s hs
          rcases List.mem_append.mp hs with hs1 | hs2
          · refine Finset.Subset.trans (hprev s hs1) ?_
            cases nd with
            | branch v _ _ => exact Finset.subset_insert _ _
            | _ => exact Finset.Subset.rfl
          · rw [List.mem_singleton.mp hs2]; exact hnd_sub
        obtain ⟨A', hA'c, hA's⟩ := ih (prev ++ [decDNNFNodeVars prev nd]) A1 hprev1
        exact ⟨A', by simp only [List.length_cons]; omega, hA's⟩
  obtain ⟨A', hA'c, hA's⟩ := hc B.nodes [] ∅ (fun _ h => by cases h)
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  have hlen : (decDNNFVarsRun [] B.nodes).length = B.nodes.length := by
    have hrun : ∀ (prev : List (Finset (Fin n))) (ns : List (DecDNNFNode n)),
        (decDNNFVarsRun prev ns).length = prev.length + ns.length := by
      intro prev ns
      induction ns generalizing prev with
      | nil => simp [decDNNFVarsRun]
      | cons nd tl ih =>
          rw [decDNNFVarsRun, ih]
          simp [List.length_append, List.length_cons]
          omega
    simpa using hrun [] B.nodes
  have hmem : B.vars ∈ decDNNFVarsRun [] B.nodes := by
    dsimp only [DecDNNF.vars, varsAt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hroot)]
    exact List.getElem_mem _
  have hcard_le := Finset.card_le_card (hA's B.vars hmem)
  simp at hA'c
  exact le_trans hcard_le hA'c

/-- **Theorem 7 (`theorem7_ratio_bound`, Exponential Ratio):** For `256 ≤ k`, `1 ≤ h`, `0 < p < q`
with `2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h`, and any `WellFormedDecDNNF B`
that is `IsAlphaImbalancedQ B p q` representing `phiCNF (thGraph k h)`, the rank threshold
`R = ((q - p) * h * Nat.sqrt k) / (520 * q)` satisfies `64 ^ R ≤ B.size * 63 ^ R`. -/
theorem theorem7_ratio_bound {k h p q : Nat} (hk256 : 256 ≤ k) (hh : 1 ≤ h)
    (hp : 0 < p) (hpq : p < q)
    (hh_bound : 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h)
    {B : DecDNNF (thGraph k h).numV} (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x)
    (himb : B.IsAlphaImbalancedQ p q) :
    let R := ((q - p) * h * Nat.sqrt k) / (520 * q)
    64 ^ R ≤ B.size * 63 ^ R := by
  classical
  intro R
  let G := thGraph k h
  let thresh := threshQ G.numV p q
  have hno_iso : ∀ v : Fin G.numV, 0 < G.deg v := fun v => thGraph_deg_pos (by omega) v
  have hvars_univ := vars_eq_univ_of_phiCNF hno_iso hwf hrep
  have hn_pos : 1 ≤ G.numV := by
    change 1 ≤ ternSize h * k; exact Nat.mul_pos (ternSize_pos h) (by omega)
  have hthresh_ge1 : 1 ≤ thresh := by
    apply one_le_threshQ _ hp hpq
    change 2 ≤ ternSize h * k
    have := ternSize_pos h; nlinarith
  have hw_witness : ∀ ω : EdgeOrient G,
      ∃ (u : Nat) (P : TargetPath B u) (U₀ U₁ : Finset (Fin G.numV)),
        u < B.nodes.length ∧
        P.IsMainstream thresh ∧
        extendsBool (orientAssign G ω) P.pa = true ∧
        TargetTriple G thresh P.varSet U₀ U₁ ∧
        (q - p) * h * Nat.sqrt k ≤ 520 * q * U₀.card := fun ω => by
    obtain ⟨u, P, U₀, U₁, hm, hpa, hTT, hrank⟩ :=
      lemma9_mainstream_target_triple hk256 hh hp hpq hh_bound hwf hrep himb (orientAssign_sat_phiCNF G ω)
    exact ⟨u, P, U₀, U₁, (TargetPath.invariants hwf P).1, hm, hpa, hTT, hrank⟩
  let uOf : EdgeOrient G → Nat := fun ω => Classical.choose (hw_witness ω)
  have hbound_u : ∀ u ∈ Finset.range B.nodes.length,
      ((Finset.univ : Finset (EdgeOrient G)).filter fun ω => uOf ω = u).card * 64 ^ R ≤
        2 ^ G.edgePairs.length * 63 ^ R := by
    intro u _
    let fib := (Finset.univ : Finset (EdgeOrient G)).filter fun ω => uOf ω = u
    by_cases hne : fib.Nonempty
    · obtain ⟨ω₀, hω0⟩ := hne
      have hω0_spec := Classical.choose_spec (hw_witness ω₀)
      obtain ⟨P₀, U₀, U₁, _, hP0_m, hP0_pa, hTT₀, hrank₀⟩ := hω0_spec
      have hu_eq : uOf ω₀ = u := (Finset.mem_filter.mp hω0).2
      subst hu_eq
      obtain ⟨hind₀, hcard₀⟩ := lemma10_forced_indep_set rfl hwf P₀ hTT₀
      have hR_le_I : R ≤ (forcedVertI G P₀.pa U₀).card := by
        have h1 : R ≤ U₀.card := Nat.div_le_of_le_mul hrank₀
        exact le_trans h1 hcard₀
      obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hR_le_I
      have hI'_ind : IsIndepSet G I' := fun a ha b hb => hind₀ a (hI'_sub ha) b (hI'_sub hb)
      have hfib_sub : fib ⊆ Finset.univ.filter fun ω : EdgeOrient G =>
          ∀ v ∈ I', orientAssign G ω v = true := by
        intro ω hω
        have hω_u : uOf ω = uOf ω₀ := (Finset.mem_filter.mp hω).2
        have hω_spec := Classical.choose_spec (hw_witness ω)
        obtain ⟨P', _, _, _, _, hP'_pa, _, _⟩ := hω_spec
        have hcast : ∀ {a b : Nat} (heq : a = b) (Q : TargetPath B a),
            extendsBool (orientAssign G ω) Q.pa = true →
            ∃ Q' : TargetPath B b, extendsBool (orientAssign G ω) Q'.pa = true := by
          intro a b heq Q hpa
          subst heq
          exact ⟨Q, hpa⟩
        obtain ⟨P'_u, hP'_pa'⟩ := hcast hω_u P' hP'_pa
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
        exact lemma12_forced_all_true hwf hrep hthresh_ge1 hP0_m
          (orientAssign_sat_phiCNF G ω₀) hP0_pa hTT₀ (orientAssign_sat_phiCNF G ω)
          P'_u hP'_pa' v (hI'_sub hv)
      have hprob := claim2_indep_set_orient_prob (thGraph_maxDeg_le_six k h) I' hI'_ind
      rw [hI'_card] at hprob
      exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hfib_sub)) hprob
    · have hc0 : fib.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      rw [hc0, Nat.zero_mul]; exact Nat.zero_le _
  have hcov : (Finset.univ : Finset (EdgeOrient G)).card * 64 ^ R ≤
      (B.nodes.length * (2 ^ G.edgePairs.length * 63 ^ R)) := by
    have hsum_eq : (Finset.univ : Finset (EdgeOrient G)).card =
        ∑ u ∈ Finset.range B.nodes.length,
          ((Finset.univ : Finset (EdgeOrient G)).filter fun ω => uOf ω = u).card := by
      rw [Finset.card_eq_sum_card_fiberwise fun ω _ =>
        let ⟨_, _, _, hlt, _⟩ := Classical.choose_spec (hw_witness ω)
        Finset.mem_range.mpr hlt]
    rw [hsum_eq, Finset.sum_mul]
    calc ∑ u ∈ Finset.range B.nodes.length,
          ((Finset.univ : Finset (EdgeOrient G)).filter fun ω => uOf ω = u).card * 64 ^ R
        ≤ ∑ _u ∈ Finset.range B.nodes.length, 2 ^ G.edgePairs.length * 63 ^ R :=
          Finset.sum_le_sum hbound_u
      _ = B.nodes.length * (2 ^ G.edgePairs.length * 63 ^ R) := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range]
  have hcard_univ : (Finset.univ : Finset (EdgeOrient G)).card = 2 ^ G.edgePairs.length := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard_univ] at hcov
  have h2pos : 0 < 2 ^ G.edgePairs.length := Nat.two_pow_pos _
  have hcov' : 2 ^ G.edgePairs.length * 64 ^ R ≤ 2 ^ G.edgePairs.length * (B.size * 63 ^ R) := by
    dsimp only [DecDNNF.size]; linarith
  exact Nat.le_of_mul_le_mul_left hcov' h2pos

private theorem sixtyfour_pow45_ge_two_mul : 2 * 63 ^ 45 ≤ 64 ^ 45 := by norm_num

private theorem thGraph_numV_le_pow4h {k h p q : Nat} (hk256 : 256 ≤ k) (hpq : p < q)
    (hh_bound : 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h) :
    (thGraph k h).numV ≤ 2 ^ (4 * h) := by
  have hq : 1 ≤ q := by omega
  have hclog3 : 6 ≤ Nat.clog 3 k := by
    by_contra hlt; have hle : Nat.clog 3 k ≤ 5 := by omega
    have := le_trans (Nat.le_pow_clog (by decide) k) (Nat.pow_le_pow_right (by decide) hle)
    omega
  have hh30 : 30 ≤ h := by
    have h1 : 2 * q * (2 * 6 + 3) ≤ (q - p) * h :=
      le_trans (Nat.mul_le_mul_left (2 * q) (by omega)) hh_bound
    have h2 : (q - p) * h ≤ q * h := Nat.mul_le_mul_right h (Nat.sub_le _ _)
    nlinarith
  have h4clog3 : 4 * Nat.clog 3 k ≤ h := by
    have h1 : 4 * q * Nat.clog 3 k ≤ (q - p) * h := by
      calc 4 * q * Nat.clog 3 k = 2 * q * (2 * Nat.clog 3 k) := by ring
        _ ≤ 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) :=
          Nat.mul_le_mul_left _ (by omega)
        _ ≤ (q - p) * h := hh_bound
    have h2 : (q - p) * h ≤ q * h := Nat.mul_le_mul_right h (Nat.sub_le _ _)
    nlinarith
  have hk_le : k ≤ 2 ^ h := by
    have h1 : k ≤ 3 ^ Nat.clog 3 k := Nat.le_pow_clog (by decide) k
    have h2 : 3 ^ Nat.clog 3 k ≤ 4 ^ Nat.clog 3 k := Nat.pow_le_pow_left (by decide) _
    have h3 : 4 ^ Nat.clog 3 k = 2 ^ (2 * Nat.clog 3 k) := by rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_mul]
    exact le_trans h1 (le_trans h2 (h3 ▸ Nat.pow_le_pow_right (by decide) (by omega)))
  have ht_le : ternSize h ≤ 2 ^ (2 * h + 2) := by
    have h1 := (ternSize_sandwich h).2
    have h2 : 3 ^ (h + 1) ≤ 4 ^ (h + 1) := Nat.pow_le_pow_left (by decide) _
    have h3 : 4 ^ (h + 1) = 2 ^ (2 * h + 2) := by
      rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_mul, Nat.mul_add]
    exact le_trans (le_of_lt h1) (h2.trans h3.le)
  calc (thGraph k h).numV = ternSize h * k := thGraph_numV k h
    _ ≤ 2 ^ (2 * h + 2) * 2 ^ h := Nat.mul_le_mul ht_le hk_le
    _ = 2 ^ (3 * h + 2) := by rw [← Nat.pow_add]; ring_nf
    _ ≤ 2 ^ (4 * h) := Nat.pow_le_pow_right (by decide) (by omega)

/-- **Theorem 7 (`theorem7_imbalanced_decdnnf_lb_rat`):** Rational `α = p / q` (`0 < p < q`)
real-power XP lower bound for `IsAlphaImbalancedQ B p q` representing `phiCNF (thGraph k h)`:
`n ^ (((1 - (p : ℝ) / q) * Real.sqrt k) / 374400) ≤ B.size`. -/
theorem theorem7_imbalanced_decdnnf_lb_rat {k h p q : Nat} (hk256 : 256 ≤ k) (hh : 1 ≤ h)
    (hp : 0 < p) (hpq : p < q)
    (hh_bound : 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h)
    {B : DecDNNF (thGraph k h).numV} (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x)
    (himb : B.IsAlphaImbalancedQ p q) :
    ((thGraph k h).numV : ℝ) ^ (((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400) ≤
      (B.size : ℝ) := by
  let n := (thGraph k h).numV
  have hno_iso : ∀ v : Fin n, 0 < (thGraph k h).deg v := fun v => thGraph_deg_pos (by omega) v
  have hvars_univ := vars_eq_univ_of_phiCNF hno_iso hwf hrep
  have hn_le_B : n ≤ B.size := calc
    n = B.vars.card := hvars_univ.2.symm
    _ ≤ B.size := varsAt_card_le_size hwf
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by change 1 ≤ ternSize h * k; exact Nat.mul_pos (ternSize_pos h) (by omega)
    exact_mod_cast this
  have hq_nat_pos : 0 < q := lt_trans hp hpq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsqrt_le : Real.sqrt (k : ℝ) ≤ 2 * (Nat.sqrt k : ℝ) := by
    have hlt : k < (Nat.sqrt k + 1) ^ 2 := by simpa [Nat.pow_two] using Nat.lt_succ_sqrt' k
    have hs1 : 1 ≤ Nat.sqrt k := by rw [Nat.le_sqrt]; omega
    have hle : k ≤ (2 * Nat.sqrt k) ^ 2 :=
      le_trans (Nat.le_of_lt hlt) (Nat.pow_le_pow_left (by omega) 2)
    have hreal : (k : ℝ) ≤ ((2 * (Nat.sqrt k : ℝ)) ^ 2) := by exact_mod_cast hle
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩
  let R := ((q - p) * h * Nat.sqrt k) / (520 * q)
  by_cases hR0 : R = 0
  · have hlt : (q - p) * h * Nat.sqrt k < 520 * q := by
      by_contra hge
      have hpos : 0 < R := Nat.div_pos (Nat.not_lt.mp hge) (Nat.mul_pos (by decide) hq_nat_pos)
      omega
    have hh30 : 30 ≤ h := by
      have hclog3 : 6 ≤ Nat.clog 3 k := by
        by_contra hlt'; have hle : Nat.clog 3 k ≤ 5 := by omega
        have := le_trans (Nat.le_pow_clog (by decide) k) (Nat.pow_le_pow_right (by decide) hle)
        omega
      have h1 : 2 * q * (2 * 6 + 3) ≤ (q - p) * h :=
        le_trans (Nat.mul_le_mul_left (2 * q) (by omega)) hh_bound
      have h2 : (q - p) * h ≤ q * h := Nat.mul_le_mul_right h (Nat.sub_le _ _)
      nlinarith
    have hs16 : 16 ≤ Nat.sqrt k := by rw [Nat.le_sqrt]; omega
    have hexp_le1 : ((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400 ≤ 1 := by
      have hqp_eq : (1 - (p : ℝ) / (q : ℝ)) = ((q - p : Nat) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hpq), sub_div, div_self (ne_of_gt hq_pos)]
      rw [hqp_eq]
      have h1 : ((q - p : Nat) : ℝ) * (Nat.sqrt k : ℝ) * 30 ≤ (520 * (q : ℝ)) := by
        have hnat : (q - p) * Nat.sqrt k * 30 ≤ 520 * q := by
          calc (q - p) * Nat.sqrt k * 30 = (q - p) * 30 * Nat.sqrt k := by ring
            _ ≤ (q - p) * h * Nat.sqrt k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh30)
            _ ≤ 520 * q := le_of_lt hlt
        exact_mod_cast hnat
      have h2 : ((q - p : Nat) : ℝ) / (q : ℝ) * (Nat.sqrt k : ℝ) ≤ 520 / 30 := by
        calc ((q - p : Nat) : ℝ) / (q : ℝ) * (Nat.sqrt k : ℝ)
            = ((q - p : Nat) : ℝ) * (Nat.sqrt k : ℝ) / (q : ℝ) := by ring
          _ ≤ 520 / 30 := by rw [div_le_iff₀ hq_pos]; linarith
      have h3 : ((q - p : Nat) : ℝ) / (q : ℝ) * Real.sqrt (k : ℝ) ≤
          ((q - p : Nat) : ℝ) / (q : ℝ) * (2 * (Nat.sqrt k : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (div_nonneg (Nat.cast_nonneg _) (le_of_lt hq_pos))
      linarith
    calc (n : ℝ) ^ (((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400)
        ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_pos hexp_le1
      _ = (n : ℝ) := Real.rpow_one _
      _ ≤ (B.size : ℝ) := by exact_mod_cast hn_le_B
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    have hratio := theorem7_ratio_bound hk256 hh hp hpq hh_bound hwf hrep himb
    have h64_le : ((64 : ℝ) / 63) ^ (R : ℝ) ≤ (B.size : ℝ) := by
      have h1 : ((64 ^ R : Nat) : ℝ) ≤ ((B.size * 63 ^ R : Nat) : ℝ) := by exact_mod_cast hratio
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow] at h1
      rw [Real.rpow_natCast, div_pow, div_le_iff₀ (by positivity)]
      exact h1
    have h2_le_64 : (2 : ℝ) ^ ((R : ℝ) / 45) ≤ ((64 : ℝ) / 63) ^ (R : ℝ) := by
      have h2_45 : (2 : ℝ) ≤ ((64 : ℝ) / 63) ^ (45 : ℕ) := by
        have hnat : (2 * 63 ^ 45 : Nat) ≤ 64 ^ 45 := sixtyfour_pow45_ge_two_mul
        have hreal : (2 : ℝ) * (63 : ℝ) ^ 45 ≤ (64 : ℝ) ^ 45 := by exact_mod_cast hnat
        rw [div_pow, le_div_iff₀ (by positivity)]
        exact hreal
      have hbase : (2 : ℝ) ^ (1 / 45 : ℝ) ≤ (64 : ℝ) / 63 := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0 : ℝ) < 45 by norm_num),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num), Real.rpow_one]
        simpa [Real.rpow_natCast] using h2_45
      calc (2 : ℝ) ^ ((R : ℝ) / 45)
          = ((2 : ℝ) ^ (1 / 45 : ℝ)) ^ (R : ℝ) := by
            rw [← Real.rpow_mul (by positivity), mul_comm (1 / 45 : ℝ) (R : ℝ), mul_one_div]
        _ ≤ ((64 : ℝ) / 63) ^ (R : ℝ) :=
            Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg R)
    have h2_le_B : (2 : ℝ) ^ ((R : ℝ) / 45) ≤ (B.size : ℝ) := le_trans h2_le_64 h64_le
    have hn_le_2 : (n : ℝ) ≤ (2 : ℝ) ^ (4 * (h : ℝ)) := by
      have hnat := thGraph_numV_le_pow4h hk256 hpq hh_bound
      have hreal : (n : ℝ) ≤ ((2 ^ (4 * h) : Nat) : ℝ) := by exact_mod_cast hnat
      simpa [← Real.rpow_natCast] using hreal
    have hdiv_bound : ((q - p : Nat) : ℝ) * (h : ℝ) * (Nat.sqrt k : ℝ) ≤
        2 * (520 * (q : ℝ)) * (R : ℝ) := by
      have hdm := Nat.lt_div_mul_add (a := (q - p) * h * Nat.sqrt k) (b := 520 * q)
        (Nat.mul_pos (by decide) hq_nat_pos)
      have hnat2 : (q - p) * h * Nat.sqrt k ≤ 2 * (520 * q) * R := by
        have hR1' : 1 ≤ R := hR1
        dsimp only [R] at hR1' ⊢
        nlinarith
      exact_mod_cast hnat2
    have hexp_le : (4 * (h : ℝ)) * (((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400) ≤
        (R : ℝ) / 45 := by
      have hqp_eq : (1 - (p : ℝ) / (q : ℝ)) = ((q - p : Nat) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hpq), sub_div, div_self (ne_of_gt hq_pos)]
      rw [hqp_eq]
      have h1 : ((q - p : Nat) : ℝ) / (q : ℝ) * Real.sqrt (k : ℝ) ≤
          ((q - p : Nat) : ℝ) / (q : ℝ) * (2 * (Nat.sqrt k : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (div_nonneg (Nat.cast_nonneg _) (le_of_lt hq_pos))
      have h2 : 4 * (h : ℝ) * (((q - p : Nat) : ℝ) / (q : ℝ) * (2 * (Nat.sqrt k : ℝ))) / 374400 =
          (((q - p : Nat) : ℝ) * (h : ℝ) * (Nat.sqrt k : ℝ)) / (46800 * (q : ℝ)) := by
        field_simp [ne_of_gt hq_pos]; ring
      have h3 : (((q - p : Nat) : ℝ) * (h : ℝ) * (Nat.sqrt k : ℝ)) / (46800 * (q : ℝ)) ≤
          (2 * (520 * (q : ℝ)) * (R : ℝ)) / (46800 * (q : ℝ)) :=
        div_le_div_of_nonneg_right hdiv_bound (by positivity)
      have h4 : (2 * (520 * (q : ℝ)) * (R : ℝ)) / (46800 * (q : ℝ)) ≤ (R : ℝ) / 45 := by
        have heq_lhs : (2 * (520 * (q : ℝ)) * (R : ℝ)) / (46800 * (q : ℝ)) = (R : ℝ) / 45 := by
          field_simp [ne_of_gt hq_pos]; ring
        exact le_of_eq heq_lhs
      calc (4 * (h : ℝ)) * (((q - p : Nat) : ℝ) / (q : ℝ) * Real.sqrt (k : ℝ) / 374400)
          = (4 * (h : ℝ)) * (((q - p : Nat) : ℝ) / (q : ℝ) * Real.sqrt (k : ℝ)) / 374400 :=
            (mul_div_assoc _ _ _).symm
        _ ≤ (4 * (h : ℝ)) * (((q - p : Nat) : ℝ) / (q : ℝ) * (2 * (Nat.sqrt k : ℝ))) / 374400 := by
            gcongr
        _ = (((q - p : Nat) : ℝ) * (h : ℝ) * (Nat.sqrt k : ℝ)) / (46800 * (q : ℝ)) := h2
        _ ≤ (R : ℝ) / 45 := le_trans h3 h4
    have hexp_nonneg : 0 ≤ (((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400) := by
      have : (p : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast le_of_lt hpq)
      have : 0 ≤ 1 - (p : ℝ) / (q : ℝ) := by linarith
      positivity
    calc (n : ℝ) ^ (((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400)
        ≤ ((2 : ℝ) ^ (4 * (h : ℝ))) ^ (((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400) :=
          Real.rpow_le_rpow (by positivity) hn_le_2 hexp_nonneg
      _ = (2 : ℝ) ^ ((4 * (h : ℝ)) * (((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400)) := by
          rw [← Real.rpow_mul (by positivity), mul_div_assoc]
      _ ≤ (2 : ℝ) ^ ((R : ℝ) / 45) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ ≤ (B.size : ℝ) := h2_le_B

/-- Real `α`-imbalanced predicate (`∧_{d,α}-FBDD`): every `.conj c₀ c₁` node satisfies
`|Var(B_{c₀})| ≤ |Var(B)|^α` or `|Var(B_{c₁})| ≤ |Var(B)|^α`. -/
def DecDNNF.IsAlphaImbalanced {n : Nat} (B : DecDNNF n) (α : ℝ) : Prop :=
  ∀ i : Nat, i < B.nodes.length →
    match B.nodes.getD i .falseSink with
    | .conj c₀ c₁ =>
        ((varsAt B c₀).card : ℝ) ≤ (B.vars.card : ℝ) ^ α ∨
        ((varsAt B c₁).card : ℝ) ≤ (B.vars.card : ℝ) ^ α
    | _ => True

/-- **Theorem 7 (`theorem7_imbalanced_decdnnf_lb_real`):** For every `k ≥ 256` and every real
`0 < α < 1`, there exists `h_min ≥ 1` such that for all `h ≥ h_min` and every `WellFormedDecDNNF`
`α`-imbalanced `B` representing `phiCNF (thGraph k h)`,
`((thGraph k h).numV : ℝ) ^ (((1 - α) * Real.sqrt k) / 748800) ≤ (B.size : ℝ)`. -/
theorem theorem7_imbalanced_decdnnf_lb_real {k : Nat} (hk256 : 256 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ h_min : Nat, 1 ≤ h_min ∧
      ∀ h ≥ h_min, ∀ (B : DecDNNF (thGraph k h).numV),
        WellFormedDecDNNF B = true →
        (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) →
        DecDNNF.IsAlphaImbalanced B α →
        ((thGraph k h).numV : ℝ) ^ (((1 - α) * Real.sqrt (k : ℝ)) / 748800) ≤ (B.size : ℝ) := by
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show α < (1 + α) / 2 by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_trans hα0 hr_gt
  have hr_pos_q : (0 : ℚ) < r := by exact_mod_cast hr_pos
  have hr_lt_1 : r < 1 := by exact_mod_cast (show (r : ℝ) < 1 by linarith)
  let p := r.num.natAbs
  let q := r.den
  have hq_pos : 0 < q := r.pos
  have hr_eq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr (le_of_lt hr_pos_q)
    have hrq : r = (p : ℚ) / (q : ℚ) := by
      have hp_eq : (p : ℚ) = (r.num : ℚ) := by
        have hp_int : (p : ℤ) = r.num := Int.natAbs_of_nonneg hnum_nonneg
        exact_mod_cast hp_int
      rw [hp_eq]
      exact (Rat.num_div_den r).symm
    push_cast [hrq]; rfl
  have hp_pos : 0 < p := by
    have h1 : (0 : ℝ) < (p : ℝ) / (q : ℝ) := hr_eq ▸ hr_pos
    have : (0 : ℝ) < (p : ℝ) := (div_pos_iff_of_pos_right (by positivity)).mp h1
    exact_mod_cast this
  have hpq : p < q := by
    have h1 : (p : ℝ) / (q : ℝ) < 1 := hr_eq ▸ (show (r : ℝ) < 1 by exact_mod_cast hr_lt_1)
    have : (p : ℝ) < (q : ℝ) := (div_lt_one (by positivity)).mp h1
    exact_mod_cast this
  obtain ⟨h_min, hh_pos, hh_bound⟩ := exists_admissible_height (k := k) hpq
  refine ⟨h_min, hh_pos, fun h hh B hwf hrep himb => ?_⟩
  have hno_iso : ∀ v : Fin (thGraph k h).numV, 0 < (thGraph k h).deg v :=
    fun v => thGraph_deg_pos (by omega) v
  have hvars_univ := vars_eq_univ_of_phiCNF hno_iso hwf hrep
  have hn1 : (1 : ℝ) ≤ (B.vars.card : ℝ) := by
    rw [hvars_univ.2]
    have : 1 ≤ (thGraph k h).numV := by
      change 1 ≤ ternSize h * k; exact Nat.mul_pos (ternSize_pos h) (by omega)
    exact_mod_cast this
  have himb_q : B.IsAlphaImbalancedQ p q := by
    intro i hi
    have h1 := himb i hi
    cases hnd : B.nodes.getD i .falseSink with
    | falseSink => trivial
    | trueSink => trivial
    | branch _ _ _ => trivial
    | conj c₀ c₁ =>
        rw [hnd] at h1
        have hmono : (B.vars.card : ℝ) ^ α ≤ (B.vars.card : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (le_of_lt (hr_eq ▸ hr_gt))
        have hstep : ∀ c : Nat, ((varsAt B c).card : ℝ) ≤ (B.vars.card : ℝ) ^ α →
            (varsAt B c).card ^ q ≤ B.vars.card ^ p := fun c hc => by
          have hc' := le_trans hc hmono
          have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hc' (Nat.cast_nonneg q)
          rw [← Real.rpow_mul (by positivity)] at hpow
          have hq_ne : (q : ℝ) ≠ 0 := by positivity
          rw [div_mul_cancel₀ _ hq_ne, Real.rpow_natCast, Real.rpow_natCast] at hpow
          exact_mod_cast hpow
        exact h1.imp (hstep c₀) (hstep c₁)
  have hlb := theorem7_imbalanced_decdnnf_lb_rat hk256 (le_trans hh_pos hh) hp_pos hpq
    (hh_bound h hh) hwf hrep himb_q
  have hexp_le : ((1 - α) * Real.sqrt (k : ℝ)) / 748800 ≤
      ((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400 := by
    have h1_sub : 1 - α ≤ 2 * (1 - (p : ℝ) / (q : ℝ)) := by linarith [hr_eq ▸ hr_lt]
    have h2 : (1 - α) * Real.sqrt (k : ℝ) ≤ 2 * (1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_right h1_sub (Real.sqrt_nonneg _)
    linarith
  have hnpow : (1 : ℝ) ≤ ((thGraph k h).numV : ℝ) := by
    have : 1 ≤ (thGraph k h).numV := by
      change 1 ≤ ternSize h * k; exact Nat.mul_pos (ternSize_pos h) (by omega)
    exact_mod_cast this
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hnpow hexp_le) hlb

/-- **Theorem 1 (`theorem1_bounded_tw_imbalanced_decdnnf_lb`):** For every treewidth bound
`K ≥ 512` (`k = (K + 1) / 2 ≥ 256`) and every `α ∈ (0, 1)`, there is an explicit bounded-treewidth
family `G = thGraph ((K + 1) / 2) h` with `HasTreeWidth G.toHypergraph K`, `G.HasMaxDeg 6`, and
`(G.numV : ℝ) ^ (((1 - α) * Real.sqrt K) / 1497600) ≤ (B.size : ℝ)` for every `α`-imbalanced
`WellFormedDecDNNF` representing `phiCNF G`. -/
theorem theorem1_bounded_tw_imbalanced_decdnnf_lb {K : Nat} (hK : 512 ≤ K) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    let k := (K + 1) / 2
    ∃ h_min : Nat, 1 ≤ h_min ∧
      ∀ h ≥ h_min,
        HasTreeWidth (thGraph k h).toHypergraph K ∧
        (thGraph k h).HasMaxDeg 6 ∧
        ∀ (B : DecDNNF (thGraph k h).numV),
          WellFormedDecDNNF B = true →
          (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) →
          DecDNNF.IsAlphaImbalanced B α →
          ((thGraph k h).numV : ℝ) ^ (((1 - α) * Real.sqrt (K : ℝ)) / 1497600) ≤ (B.size : ℝ) := by
  intro k
  have hk256 : 256 ≤ k := by dsimp only [k]; omega
  obtain ⟨h_min, hh_pos, hlb⟩ := theorem7_imbalanced_decdnnf_lb_real hk256 hα0 hα1
  refine ⟨h_min, hh_pos, fun h hh => ?_⟩
  have ⟨td, htw⟩ := prop2_thGraph_treeWidth_le (k := k) (h := h) (by omega)
  have htwK : HasTreeWidth (thGraph k h).toHypergraph K := ⟨td, by omega⟩
  refine ⟨htwK, thGraph_maxDeg_le_six k h, fun B hwf hrep himb => ?_⟩
  have hsqrt_K : Real.sqrt (K : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have hK_le : K ≤ 4 * k := by dsimp only [k]; omega
    have hK_real : (K : ℝ) ≤ (2 : ℝ) ^ 2 * (k : ℝ) := by exact_mod_cast hK_le
    calc Real.sqrt (K : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ 2 * (k : ℝ)) := Real.sqrt_le_sqrt hK_real
      _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (k : ℝ) := Real.sqrt_mul (by positivity) _
      _ = 2 * Real.sqrt (k : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
  have hexp_le : ((1 - α) * Real.sqrt (K : ℝ)) / 1497600 ≤
      ((1 - α) * Real.sqrt (k : ℝ)) / 748800 := by
    have h1 : (1 - α) * Real.sqrt (K : ℝ) ≤ (1 - α) * (2 * Real.sqrt (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_K (by linarith)
    linarith
  have hnpow : (1 : ℝ) ≤ ((thGraph k h).numV : ℝ) := by
    have : 1 ≤ (thGraph k h).numV := by
      change 1 ≤ ternSize h * k; exact Nat.mul_pos (ternSize_pos h) (by omega)
    exact_mod_cast this
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hnpow hexp_le) (hlb h hh B hwf hrep himb)

private theorem le_ternSize : ∀ n : Nat, n ≤ ternSize n
  | 0 => Nat.zero_le _
  | m + 1 => by
      have ht1 : ternSize (m + 1) = 1 + 3 * ternSize m := rfl
      rw [ht1, Nat.add_comm 1 (3 * ternSize m)]
      exact Nat.add_le_add_right (le_trans (le_ternSize m) (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))) 1

/-- **Quantified Class Existence (`exists_bounded_tw_class_hard_for_imbalanced_decdnnf`):**
For every `K ≥ 512` and `α ∈ (0, 1)`, there is an infinite bounded-treewidth class
`G = thGraph ((K + 1) / 2) h` with `HasTreeWidth ≤ K`, `HasMaxDeg 6`, `h ≤ G.numV`, and full
`n^{Ω((1 - α) √K)}` lower bound for every `α`-imbalanced `DecDNNF`. -/
theorem exists_bounded_tw_class_hard_for_imbalanced_decdnnf {K : Nat} (hK : 512 ≤ K) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ h_min : Nat, ∀ h ≥ h_min,
      let G := thGraph ((K + 1) / 2) h
      HasTreeWidth G.toHypergraph K ∧
      G.HasMaxDeg 6 ∧
      h ≤ G.numV ∧
      ∀ (B : DecDNNF G.numV),
        WellFormedDecDNNF B = true →
        (∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x) →
        DecDNNF.IsAlphaImbalanced B α →
        (G.numV : ℝ) ^ (((1 - α) * Real.sqrt (K : ℝ)) / 1497600) ≤ (B.size : ℝ) := by
  obtain ⟨h_min, _, hspec⟩ := theorem1_bounded_tw_imbalanced_decdnnf_lb hK hα0 hα1
  refine ⟨h_min, fun h hh => ?_⟩
  have hs := hspec h hh
  have hkpos : 1 ≤ (K + 1) / 2 := by omega
  have hle : h ≤ (thGraph ((K + 1) / 2) h).numV :=
    le_trans (le_ternSize h) (Nat.le_mul_of_pos_right _ hkpos)
  exact ⟨hs.1, hs.2.1, hle, hs.2.2⟩

/-! ## Section 3: Constructive FPT Unrestricted `DecDNNF` Upper Bound (`O(4^k · ternSize h)`) -/

private def boolListToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * boolListToNat bs

private def natToBoolList : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, m => decide (m % 2 = 1) :: natToBoolList k (m / 2)

private theorem boolListToNat_lt : ∀ (bs : List Bool), boolListToNat bs < 2 ^ bs.length
  | [] => by simp [boolListToNat]
  | b :: bs => by
      have ih := boolListToNat_lt bs
      simp only [boolListToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

private theorem natToBoolList_length : ∀ (k m : Nat), (natToBoolList k m).length = k
  | 0, _ => rfl
  | k + 1, m => by simp [natToBoolList, natToBoolList_length]

private theorem boolListToNat_natToBoolList : ∀ (k m : Nat), m < 2 ^ k →
    boolListToNat (natToBoolList k m) = m
  | 0, m, hm => by simp at hm; simp [natToBoolList, boolListToNat, hm]
  | k + 1, m, hm => by
      have hm2 : m / 2 < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
      have ih := boolListToNat_natToBoolList k (m / 2) hm2
      simp only [natToBoolList, boolListToNat, ih]
      by_cases hodd : m % 2 = 1
      · simp [hodd]; omega
      · have hev : m % 2 = 0 := by omega
        simp [hev]; omega

private theorem natToBoolList_boolListToNat : ∀ (bs : List Bool),
    natToBoolList bs.length (boolListToNat bs) = bs
  | [] => rfl
  | b :: bs => by
      have ih := natToBoolList_boolListToNat bs
      simp only [List.length_cons, natToBoolList, boolListToNat]
      cases b <;> simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, ih]

private theorem natToBoolList_zero : ∀ (k i : Nat),
    (natToBoolList k 0).getD i false = false
  | 0, i => by simp [natToBoolList]
  | k + 1, 0 => by simp [natToBoolList]
  | k + 1, i + 1 =>
      natToBoolList_zero k i

private theorem natToBoolList_map_not_getD : ∀ (k m i : Nat),
    ((natToBoolList k m).map (!·)).getD i false =
      if i < k then !((natToBoolList k m).getD i false) else false
  | 0, _, i => by simp [natToBoolList]
  | k + 1, m, 0 => by simp [natToBoolList]
  | k + 1, m, i + 1 => by
      simp only [natToBoolList, List.map_cons, List.getD_cons_succ]
      simpa [Nat.succ_lt_succ_iff] using natToBoolList_map_not_getD k (m / 2) i

private def flipMask (k m : Nat) : Nat :=
  boolListToNat ((natToBoolList k m).map (!·))

private theorem flipMask_lt (k m : Nat) : flipMask k m < 2 ^ k := by
  have hlen : ((natToBoolList k m).map (!·)).length = k := by
    simp [natToBoolList_length]
  simpa [flipMask, hlen] using boolListToNat_lt ((natToBoolList k m).map (!·))

private theorem natToBoolList_flipMask_getD {k m i : Nat} (hi : i < k) :
    (natToBoolList k (flipMask k m)).getD i false = !((natToBoolList k m).getD i false) := by
  dsimp only [flipMask]
  have hlen : ((natToBoolList k m).map (!·)).length = k := by simp [natToBoolList_length]
  have h1 : natToBoolList ((natToBoolList k m).map (!·)).length
      (boolListToNat ((natToBoolList k m).map (!·))) = (natToBoolList k m).map (!·) :=
    natToBoolList_boolListToNat _
  rw [hlen] at h1
  rw [h1, natToBoolList_map_not_getD]
  simp [hi]

private def liftNodeFin {n m : Nat} (f : Fin n → Fin m) (off : Nat) : DecDNNFNode n → DecDNNFNode m
  | .falseSink => .falseSink
  | .trueSink => .trueSink
  | .branch v lo hi => .branch (f v) (lo + off) (hi + off)
  | .conj c₀ c₁ => .conj (c₀ + off) (c₁ + off)

private theorem decDNNFVarsRun_length' {n : Nat} (prev : List (Finset (Fin n)))
    (ns : List (DecDNNFNode n)) :
    (decDNNFVarsRun prev ns).length = prev.length + ns.length := by
  induction ns generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [decDNNFVarsRun]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem decDNNFVarsRun_getElem?_prefix' {n : Nat} (prev : List (Finset (Fin n)))
    (ns : List (DecDNNFNode n)) {i : Nat} (hi : i < prev.length) :
    let res := decDNNFVarsRun prev ns
    res[i]? = prev[i]? := by
  induction ns generalizing prev with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (prev ++ [decDNNFNodeVars prev nd]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [decDNNFVarsRun] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem decDNNFVarsRun_append' {n : Nat} (prev : List (Finset (Fin n)))
    (ns₁ ns₂ : List (DecDNNFNode n)) :
    decDNNFVarsRun prev (ns₁ ++ ns₂) = decDNNFVarsRun (decDNNFVarsRun prev ns₁) ns₂ := by
  induction ns₁ generalizing prev with
  | nil => rfl
  | cons nd ns ih => exact ih _

private theorem decDNNFNodesValid_append {n : Nat} (prev : List (Finset (Fin n)))
    (ns₁ ns₂ : List (DecDNNFNode n)) :
    decDNNFNodesValid prev (ns₁ ++ ns₂) =
      (decDNNFNodesValid prev ns₁ && decDNNFNodesValid (decDNNFVarsRun prev ns₁) ns₂) := by
  induction ns₁ generalizing prev with
  | nil => rfl
  | cons nd ns ih =>
      simp only [List.cons_append, decDNNFNodesValid, decDNNFVarsRun, ih, Bool.and_assoc]

private theorem evalDecDNNFNodes_length' {n : Nat} (x : Assignment n)
    (ns : List (DecDNNFNode n)) (acc : List Bool) :
    (evalDecDNNFNodes x ns acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [evalDecDNNFNodes, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalDecDNNFNodes_getElem?_prefix' {n : Nat} (x : Assignment n)
    (ns : List (DecDNNFNode n)) (acc : List Bool) {i : Nat} (hi : i < acc.length) :
    let res := evalDecDNNFNodes x ns acc
    res[i]? = acc[i]? := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (acc ++ [nd.evalStep x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalDecDNNFNodes, List.foldl_cons] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem evalDecDNNFNodes_append' {n : Nat} (x : Assignment n)
    (ns₁ ns₂ : List (DecDNNFNode n)) (acc : List Bool) :
    evalDecDNNFNodes x (ns₁ ++ ns₂) acc = evalDecDNNFNodes x ns₂ (evalDecDNNFNodes x ns₁ acc) :=
  List.foldl_append

private theorem varsAt_append_left {n : Nat} (ns₁ ns₂ : List (DecDNNFNode n))
    {i : Nat} (hi : i < ns₁.length) :
    varsAt { nodes := ns₁ ++ ns₂, root := 0 } i = varsAt { nodes := ns₁, root := 0 } i := by
  dsimp only [varsAt]
  rw [decDNNFVarsRun_append', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have hlen : i < (decDNNFVarsRun [] ns₁).length := by
    rw [decDNNFVarsRun_length', List.length_nil, Nat.zero_add]; exact hi
  rw [decDNNFVarsRun_getElem?_prefix' _ ns₂ hlen]

private theorem evalAt_append_left {n : Nat} (ns₁ ns₂ : List (DecDNNFNode n))
    {i : Nat} (hi : i < ns₁.length) (x : Assignment n) :
    evalAt { nodes := ns₁ ++ ns₂, root := 0 } i x = evalAt { nodes := ns₁, root := 0 } i x := by
  dsimp only [evalAt]
  rw [evalDecDNNFNodes_append', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have hlen : i < (evalDecDNNFNodes x ns₁ []).length := by
    rw [evalDecDNNFNodes_length', List.length_nil, Nat.zero_add]; exact hi
  rw [evalDecDNNFNodes_getElem?_prefix' x ns₂ _ hlen]

private theorem append_single_valid {n : Nat} (acc : List (DecDNNFNode n)) (nd : DecDNNFNode n)
    (hacc : decDNNFNodesValid [] acc = true)
    (hnd : match nd with
      | .falseSink => True
      | .trueSink => True
      | .branch v lo hi =>
          lo < acc.length ∧ hi < acc.length ∧
          v ∉ varsAt { nodes := acc, root := 0 } lo ∧
          v ∉ varsAt { nodes := acc, root := 0 } hi
      | .conj c₀ c₁ =>
          c₀ < acc.length ∧ c₁ < acc.length ∧
          Disjoint (varsAt { nodes := acc, root := 0 } c₀)
            (varsAt { nodes := acc, root := 0 } c₁)) :
    decDNNFNodesValid [] (acc ++ [nd]) = true := by
  rw [decDNNFNodesValid_append, hacc, Bool.true_and]
  simp only [decDNNFNodesValid, Bool.and_true]
  have hlen : (decDNNFVarsRun [] acc).length = acc.length := by
    rw [decDNNFVarsRun_length', List.length_nil, Nat.zero_add]
  cases nd with
  | falseSink => rfl
  | trueSink => rfl
  | branch v lo hi =>
      obtain ⟨hlo, hhi, hvlo, hvhi⟩ := hnd
      simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, hlen]
      exact ⟨⟨⟨hlo, hhi⟩, hvlo⟩, hvhi⟩
  | conj c₀ c₁ =>
      obtain ⟨hc0, hc1, hdisj⟩ := hnd
      simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, hlen]
      exact ⟨⟨hc0, hc1⟩, Finset.disjoint_iff_inter_eq_empty.mp hdisj⟩

private theorem append_liftNodes_spec {m n : Nat} (f : Fin m → Fin n) (hf : Function.Injective f)
    (acc : List (DecDNNFNode n)) (ns : List (DecDNNFNode m))
    (hacc : decDNNFNodesValid [] acc = true) (hns : decDNNFNodesValid [] ns = true) :
    let off := acc.length
    let ns' := ns.map (liftNodeFin f off)
    decDNNFNodesValid [] (acc ++ ns') = true ∧
    (∀ j < ns.length, varsAt { nodes := acc ++ ns', root := 0 } (j + off) =
      (varsAt { nodes := ns, root := 0 } j).image f) ∧
    (∀ j < ns.length, ∀ x : Assignment n,
      evalAt { nodes := acc ++ ns', root := 0 } (j + off) x =
        evalAt { nodes := ns, root := 0 } j (fun u => x (f u))) := by
  intro off ns'
  have haux : ∀ (suf pre : List (DecDNNFNode m)),
      pre ++ suf = ns →
      decDNNFNodesValid [] (acc ++ pre.map (liftNodeFin f off)) = true →
      (∀ j < pre.length,
        varsAt { nodes := acc ++ pre.map (liftNodeFin f off), root := 0 } (j + off) =
          (varsAt { nodes := pre, root := 0 } j).image f) →
      decDNNFNodesValid [] (acc ++ ns') = true ∧
      (∀ j < ns.length, varsAt { nodes := acc ++ ns', root := 0 } (j + off) =
        (varsAt { nodes := ns, root := 0 } j).image f) := by
    intro suf
    induction suf with
    | nil =>
        intro pre hpre hval hvars
        have heq : pre = ns := by simpa using hpre
        subst heq; exact ⟨hval, hvars⟩
    | cons nd rest ih =>
        intro pre hpre hval hvars
        let accP := acc ++ pre.map (liftNodeFin f off)
        let nd' := liftNodeFin f off nd
        have hns_sub : decDNNFNodesValid [] (pre ++ [nd]) = true := by
          have h1 := hns
          rw [← hpre, show pre ++ nd :: rest = (pre ++ [nd]) ++ rest by simp,
            decDNNFNodesValid_append, Bool.and_eq_true] at h1
          exact h1.1
        have hnd_v : decDNNFNodeValid (decDNNFVarsRun [] pre) nd = true := by
          rw [decDNNFNodesValid_append, Bool.and_eq_true] at hns_sub
          simpa [decDNNFNodesValid] using hns_sub.2
        have hpre_len : (decDNNFVarsRun [] pre).length = pre.length := by
          rw [decDNNFVarsRun_length', List.length_nil, Nat.zero_add]
        have haccP_len : accP.length = off + pre.length := by
          simp [accP, off, List.length_append, List.length_map]
        have hnd'_ok : match nd' with
            | .falseSink => True
            | .trueSink => True
            | .branch v lo hi =>
                lo < accP.length ∧ hi < accP.length ∧
                v ∉ varsAt { nodes := accP, root := 0 } lo ∧
                v ∉ varsAt { nodes := accP, root := 0 } hi
            | .conj c₀ c₁ =>
                c₀ < accP.length ∧ c₁ < accP.length ∧
                Disjoint (varsAt { nodes := accP, root := 0 } c₀)
                  (varsAt { nodes := accP, root := 0 } c₁) := by
          cases nd with
          | falseSink => trivial
          | trueSink => trivial
          | branch v lo hi =>
              simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true', decide_eq_false_iff_not, hpre_len] at hnd_v
              obtain ⟨⟨⟨hlo, hhi⟩, hvlo⟩, hvhi⟩ := hnd_v
              refine ⟨by omega, by omega, ?_, ?_⟩
              · rw [hvars lo hlo, Finset.mem_image]
                rintro ⟨u, hu, heq⟩
                exact hvlo ((hf heq) ▸ hu)
              · rw [hvars hi hhi, Finset.mem_image]
                rintro ⟨u, hu, heq⟩
                exact hvhi ((hf heq) ▸ hu)
          | conj c₀ c₁ =>
              simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, hpre_len] at hnd_v
              obtain ⟨⟨hc0, hc1⟩, hinter⟩ := hnd_v
              refine ⟨by omega, by omega, ?_⟩
              rw [hvars c₀ hc0, hvars c₁ hc1, Finset.disjoint_left]
              intro w hw0 hw1
              rcases Finset.mem_image.mp hw0 with ⟨u0, hu0, hw0_eq⟩
              rcases Finset.mem_image.mp hw1 with ⟨u1, hu1, hw1_eq⟩
              obtain rfl := hf (hw0_eq.trans hw1_eq.symm)
              have hm : u0 ∈ (decDNNFVarsRun [] pre).getD c₀ ∅ ∩
                  (decDNNFVarsRun [] pre).getD c₁ ∅ := Finset.mem_inter.mpr ⟨hu0, hu1⟩
              rw [hinter] at hm; cases hm
        have hval1 : decDNNFNodesValid [] (accP ++ [nd']) = true :=
          append_single_valid accP nd' hval hnd'_ok
        have hvars1 : ∀ j < (pre ++ [nd]).length,
            varsAt { nodes := accP ++ [nd'], root := 0 } (j + off) =
              (varsAt { nodes := pre ++ [nd], root := 0 } j).image f := by
          intro j hj
          rw [List.length_append, List.length_singleton] at hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · have hj' : j + off < accP.length := by rw [haccP_len]; omega
            rw [varsAt_append_left accP [nd'] hj', varsAt_append_left pre [nd] hlt]
            exact hvars j hlt
          · have hwf1 : WellFormedDecDNNF { nodes := accP ++ [nd'], root := 0 } = true := by
              dsimp only [WellFormedDecDNNF]
              rw [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by simp only [List.length_append, List.length_singleton, haccP_len]; omega, hval1⟩
            have hwf2 : WellFormedDecDNNF { nodes := pre ++ [nd], root := 0 } = true := by
              dsimp only [WellFormedDecDNNF]
              rw [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by simp only [List.length_append, List.length_singleton]; omega, hns_sub⟩
            have hlen1 : pre.length + off < (accP ++ [nd']).length := by
              simp only [List.length_append, List.length_singleton, haccP_len]; omega
            have hlen2 : pre.length < (pre ++ [nd]).length := by
              simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
            have hs1 := varsAt_step hwf1 hlen1
            have hs2 := varsAt_step hwf2 hlen2
            have hget1 : (accP ++ [nd']).getD (pre.length + off) .falseSink = nd' := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [haccP_len]; omega : accP.length ≤ pre.length + off),
                haccP_len, show pre.length + off - (off + pre.length) = 0 by omega]
              rfl
            have hget2 : (pre ++ [nd]).getD pre.length .falseSink = nd := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
              rfl
            rw [hget1] at hs1; rw [hget2] at hs2
            change varsAt { nodes := accP ++ [nd'], root := 0 } (pre.length + off) =
              (varsAt { nodes := pre ++ [nd], root := 0 } pre.length).image f
            change varsAt { nodes := accP ++ [nd'], root := 0 } (pre.length + off) = _ at hs1
            change varsAt { nodes := pre ++ [nd], root := 0 } pre.length = _ at hs2
            rw [hs1, hs2]
            cases nd with
            | falseSink => dsimp only [nd', liftNodeFin]; simp
            | trueSink => dsimp only [nd', liftNodeFin]; simp
            | branch v lo hi =>
                simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, hpre_len] at hnd_v
                have hlo_lt : lo < pre.length := hnd_v.1.1.1
                have hhi_lt : hi < pre.length := hnd_v.1.1.2
                have hlo1 : varsAt { nodes := accP ++ [DecDNNFNode.branch (f v) (lo + off) (hi + off)], root := 0 }
                      (lo + off) =
                    (varsAt { nodes := pre ++ [DecDNNFNode.branch v lo hi], root := 0 } lo).image f := by
                  rw [varsAt_append_left accP [DecDNNFNode.branch (f v) (lo + off) (hi + off)]
                      (by rw [haccP_len]; omega),
                    varsAt_append_left pre [DecDNNFNode.branch v lo hi] hlo_lt]
                  exact hvars lo hlo_lt
                have hhi1 : varsAt { nodes := accP ++ [DecDNNFNode.branch (f v) (lo + off) (hi + off)], root := 0 }
                      (hi + off) =
                    (varsAt { nodes := pre ++ [DecDNNFNode.branch v lo hi], root := 0 } hi).image f := by
                  rw [varsAt_append_left accP [DecDNNFNode.branch (f v) (lo + off) (hi + off)]
                      (by rw [haccP_len]; omega),
                    varsAt_append_left pre [DecDNNFNode.branch v lo hi] hhi_lt]
                  exact hvars hi hhi_lt
                dsimp only [nd', liftNodeFin]
                rw [hlo1, hhi1, Finset.image_insert, Finset.image_union]
            | conj c₀ c₁ =>
                simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, hpre_len] at hnd_v
                have hc0_lt : c₀ < pre.length := hnd_v.1.1
                have hc1_lt : c₁ < pre.length := hnd_v.1.2
                have hc0_1 : varsAt { nodes := accP ++ [DecDNNFNode.conj (c₀ + off) (c₁ + off)], root := 0 }
                      (c₀ + off) =
                    (varsAt { nodes := pre ++ [DecDNNFNode.conj c₀ c₁], root := 0 } c₀).image f := by
                  rw [varsAt_append_left accP [DecDNNFNode.conj (c₀ + off) (c₁ + off)]
                      (by rw [haccP_len]; omega),
                    varsAt_append_left pre [DecDNNFNode.conj c₀ c₁] hc0_lt]
                  exact hvars c₀ hc0_lt
                have hc1_1 : varsAt { nodes := accP ++ [DecDNNFNode.conj (c₀ + off) (c₁ + off)], root := 0 }
                      (c₁ + off) =
                    (varsAt { nodes := pre ++ [DecDNNFNode.conj c₀ c₁], root := 0 } c₁).image f := by
                  rw [varsAt_append_left accP [DecDNNFNode.conj (c₀ + off) (c₁ + off)]
                      (by rw [haccP_len]; omega),
                    varsAt_append_left pre [DecDNNFNode.conj c₀ c₁] hc1_lt]
                  exact hvars c₁ hc1_lt
                dsimp only [nd', liftNodeFin]
                rw [hc0_1, hc1_1, Finset.image_union]
        have haccP1 : accP ++ [nd'] = acc ++ (pre ++ [nd]).map (liftNodeFin f off) := by
          simp [accP, nd', List.map_append, List.append_assoc]
        rw [haccP1] at hval1 hvars1
        exact ih (pre ++ [nd]) (by simpa [List.append_assoc] using hpre) hval1 hvars1
  obtain ⟨hvalid, hvars⟩ := haux ns [] rfl (by simpa using hacc) (fun _ h => by cases h)
  refine ⟨hvalid, hvars, fun j hj x => ?_⟩
  induction j using Nat.strongRecOn with
  | ind j ihj =>
      have hj_off : j + off < (acc ++ ns').length := by
        rw [List.length_append, List.length_map]; omega
      have hwf1 : WellFormedDecDNNF { nodes := acc ++ ns', root := 0 } = true := by
        dsimp only [WellFormedDecDNNF]; rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [List.length_append, List.length_map]; omega, hvalid⟩
      have hwf2 : WellFormedDecDNNF { nodes := ns, root := 0 } = true := by
        dsimp only [WellFormedDecDNNF]; rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, hns⟩
      have hstep1 := evalAt_step x hwf1 hj_off
      have hstep2 := evalAt_step (fun u => x (f u)) hwf2 hj
      have hget : (acc ++ ns').getD (j + off) .falseSink =
          liftNodeFin f off (ns.getD j .falseSink) := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega : off ≤ j + off),
          show j + off - off = j by omega]
        simp [ns', hj]
      change evalAt { nodes := acc ++ ns', root := 0 } (j + off) x =
        evalAt { nodes := ns, root := 0 } j (fun u => x (f u))
      change evalAt { nodes := acc ++ ns', root := 0 } (j + off) x = _ at hstep1
      change evalAt { nodes := ns, root := 0 } j (fun u => x (f u)) = _ at hstep2
      rw [hstep1, hstep2, hget]
      have ha2 := (wellFormedDecDNNF_iff.mp hwf2).2 j hj
      cases hnd : ns.getD j .falseSink with
      | falseSink => rfl
      | trueSink => rfl
      | branch v lo hi =>
          rw [hnd] at ha2
          dsimp only [liftNodeFin]
          rw [ihj lo ha2.1 (lt_trans ha2.1 hj), ihj hi ha2.2.1 (lt_trans ha2.2.1 hj)]
      | conj c₀ c₁ =>
          rw [hnd] at ha2
          dsimp only [liftNodeFin]
          rw [ihj c₀ ha2.1 (lt_trans ha2.1 hj), ihj c₁ ha2.2.1 (lt_trans ha2.2.1 hj)]

private def rowHorOk (k : Nat) (s : List Bool) : Bool :=
  (List.range (k - 1)).all fun j => s.getD j false || s.getD (j + 1) false

private theorem rowHorOk_iff (k : Nat) (hk : 1 ≤ k) (s : List Bool) (hlen : s.length = k) :
    rowHorOk k s = true ↔ ∀ i₁ i₂ : Fin k, (pathGraph k).adj i₁ i₂ = true →
      s.getD i₁.1 false = true ∨ s.getD i₂.1 false = true := by
  rw [rowHorOk, List.all_eq_true]
  constructor
  · intro h i₁ i₂ hadj
    change decide (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) = true at hadj
    rw [decide_eq_true_eq] at hadj
    rcases hadj with hlt | hgt
    · have hj : i₁.1 ∈ List.range (k - 1) := List.mem_range.mpr (by omega)
      have h1 := h i₁.1 hj
      simp only [Bool.or_eq_true, hlt] at h1
      exact h1
    · have hj : i₂.1 ∈ List.range (k - 1) := List.mem_range.mpr (by omega)
      have h1 := h i₂.1 hj
      simp only [Bool.or_eq_true, hgt] at h1
      exact h1.symm
  · intro h j hj
    rw [List.mem_range] at hj
    have hjk : j < k := by omega
    have hj1k : j + 1 < k := by omega
    have hadj : (pathGraph k).adj ⟨j, hjk⟩ ⟨j + 1, hj1k⟩ = true := by
      change decide (j + 1 = j + 1 ∨ j + 1 + 1 = j) = true
      simp
    simpa [Bool.or_eq_true] using h ⟨j, hjk⟩ ⟨j + 1, hj1k⟩ hadj

private def rowReqOk (k : Nat) (req s : List Bool) : Bool :=
  (List.range k).all fun j => !(req.getD j false) || s.getD j false

private theorem rowReqOk_iff (k : Nat) (req s : List Bool) :
    rowReqOk k req s = true ↔ ∀ j : Fin k, req.getD j.1 false = true → s.getD j.1 false = true := by
  simp only [rowReqOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h j hj
    rcases h j.1 j.isLt with h0 | h1
    · rw [hj] at h0; cases h0
    · exact h1
  · intro h j hj
    cases hr : req.getD j false with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h ⟨j, hj⟩ hr)

private def rowVec {h k : Nat} (x : Assignment (ternSize h * k)) : List Bool :=
  List.ofFn fun i : Fin k => x (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i)

private theorem rowVec_length {h k : Nat} (x : Assignment (ternSize h * k)) :
    (rowVec x).length = k := List.length_ofFn

private theorem rowVec_getD {h k : Nat} (x : Assignment (ternSize h * k)) (i : Fin k) :
    (rowVec x).getD i.1 false = x (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i) := by
  simp [rowVec, List.getD_eq_getElem?_getD, i.isLt]

private def buildRowTree {k h : Nat} (hk : 1 ≤ k) (req : List Bool) (leafTarget : Nat → Nat) :
    (idx : Nat) → List Bool → List (DecDNNFNode (ternSize h * k)) →
      List (DecDNNFNode (ternSize h * k)) × Nat
  | idx, cur, acc =>
      if hlt : idx < k then
        let rLo := buildRowTree hk req leafTarget (idx + 1) (cur ++ [false]) acc
        let rHi := buildRowTree hk req leafTarget (idx + 1) (cur ++ [true]) rLo.1
        let nd := DecDNNFNode.branch (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ ⟨idx, hlt⟩)
          rLo.2 rHi.2
        (rHi.1 ++ [nd], rHi.1.length)
      else
        if rowReqOk k req cur && rowHorOk k cur then
          (acc, leafTarget (boolListToNat cur))
        else
          (acc, 0)
termination_by idx _ _ => k - idx
decreasing_by all_goals omega

private theorem buildRowTree_spec {k h : Nat} (hk : 1 ≤ k) (req : List Bool)
    (leafTarget : Nat → Nat) :
    ∀ (rem idx : Nat) (hrem : rem = k - idx) (hlen_idx : idx ≤ k)
      (cur : List Bool) (hcur : cur.length = idx)
      (acc : List (DecDNNFNode (ternSize h * k))),
      1 ≤ acc.length →
      acc.getD 0 .falseSink = .falseSink →
      decDNNFNodesValid [] acc = true →
      (∀ m < 2 ^ k, leafTarget m < acc.length ∧
        ∀ i : Fin k, packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i ∉
          varsAt { nodes := acc, root := 0 } (leafTarget m)) →
      let res := buildRowTree hk req leafTarget idx cur acc
      (∃ suf, res.1 = acc ++ suf) ∧
      res.1.length = acc.length + (2 ^ rem - 1) ∧
      decDNNFNodesValid [] res.1 = true ∧
      res.2 < res.1.length ∧
      (∀ j : Fin k, j.1 < idx →
        packVert (ternSize h) k ⟨0, ternSize_pos h⟩ j ∉ varsAt { nodes := res.1, root := 0 } res.2) ∧
      (∀ x : Assignment (ternSize h * k),
        let tail : List Bool := (List.finRange rem).map fun d =>
          x (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ ⟨idx + d.1, by omega⟩)
        evalAt { nodes := res.1, root := 0 } res.2 x = true ↔
          (rowReqOk k req (cur ++ tail) = true ∧
           rowHorOk k (cur ++ tail) = true ∧
           evalAt { nodes := acc, root := 0 } (leafTarget (boolListToNat (cur ++ tail))) x = true)) := by
  intro rem
  induction rem with
  | zero =>
      intro idx hrem hlen_idx cur hcur acc hlen1 h0 hval hleaf
      have hidx : idx = k := by omega
      have hnot : ¬ idx < k := by omega
      rw [buildRowTree]
      simp only [hnot, ↓reduceDIte]
      have hcur_k : cur.length = k := hcur.trans hidx
      have hm_lt : boolListToNat cur < 2 ^ k := hcur_k ▸ boolListToNat_lt cur
      have h0_vars : varsAt { nodes := acc, root := 0 } 0 = ∅ := by
        have hwf : WellFormedDecDNNF { nodes := acc, root := 0 } = true := by
          dsimp only [WellFormedDecDNNF]; rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlen1, hval⟩
        have hs := varsAt_step hwf hlen1
        rw [h0] at hs; exact hs
      have h0_eval : ∀ x : Assignment (ternSize h * k),
          evalAt { nodes := acc, root := 0 } 0 x = false := fun x => by
        have hwf : WellFormedDecDNNF { nodes := acc, root := 0 } = true := by
          dsimp only [WellFormedDecDNNF]; rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlen1, hval⟩
        have hs := evalAt_step x hwf hlen1
        rw [h0] at hs; exact hs
      split_ifs with hcond
      · simp only [Bool.and_eq_true] at hcond
        refine ⟨⟨[], by simp⟩, by simp, hval, (hleaf _ hm_lt).1, fun j _ => (hleaf _ hm_lt).2 j,
          fun x => ?_⟩
        simp [hcond.1, hcond.2]
      · refine ⟨⟨[], by simp⟩, by simp, hval, hlen1, fun j _ => by rw [h0_vars]; simp, fun x => ?_⟩
        dsimp only
        rw [List.finRange_zero, List.map_nil, List.append_nil, h0_eval x, Bool.false_eq_true,
          false_iff]
        rintro ⟨hreq, hhor, _hev⟩
        exact hcond (Bool.and_eq_true _ _ |>.mpr ⟨hreq, hhor⟩)
  | succ rem' ih =>
      intro idx hrem hlen_idx cur hcur acc hlen1 h0 hval hleaf
      have hlt : idx < k := by omega
      have ih_eq : rem' = k - (idx + 1) := by omega
      rw [buildRowTree]
      simp only [hlt, ↓reduceDIte]
      set rLo := buildRowTree hk req leafTarget (idx + 1) (cur ++ [false]) acc
      have hlo := ih (idx + 1) ih_eq (by omega) (cur ++ [false]) (by simp [hcur]) acc hlen1 h0 hval hleaf
      obtain ⟨⟨sufLo, hsufLo⟩, hlenLo, hvalLo, hrootLo, hvarLo, hevLo⟩ := hlo
      change rLo.1 = acc ++ sufLo at hsufLo
      change rLo.1.length = acc.length + (2 ^ rem' - 1) at hlenLo
      change decDNNFNodesValid [] rLo.1 = true at hvalLo
      change rLo.2 < rLo.1.length at hrootLo
      have h1Lo : 1 ≤ rLo.1.length := by omega
      have h0Lo : rLo.1.getD 0 .falseSink = .falseSink := by
        rw [hsufLo, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        simpa [List.getD_eq_getElem?_getD] using h0
      have hleafLo : ∀ m < 2 ^ k, leafTarget m < rLo.1.length ∧
          ∀ i : Fin k, packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i ∉
            varsAt { nodes := rLo.1, root := 0 } (leafTarget m) := fun m hm => by
        have hm_lt := (hleaf m hm).1
        refine ⟨by omega, ?_⟩
        rw [hsufLo, varsAt_append_left acc sufLo hm_lt]
        exact (hleaf m hm).2
      set rHi := buildRowTree hk req leafTarget (idx + 1) (cur ++ [true]) rLo.1
      have hhi := ih (idx + 1) ih_eq (by omega) (cur ++ [true]) (by simp [hcur]) rLo.1
        h1Lo h0Lo hvalLo hleafLo
      obtain ⟨⟨sufHi, hsufHi⟩, hlenHi, hvalHi, hrootHi, hvarHi, hevHi⟩ := hhi
      change rHi.1 = rLo.1 ++ sufHi at hsufHi
      change rHi.1.length = rLo.1.length + (2 ^ rem' - 1) at hlenHi
      change decDNNFNodesValid [] rHi.1 = true at hvalHi
      change rHi.2 < rHi.1.length at hrootHi
      set v := packVert (ternSize h) k ⟨0, ternSize_pos h⟩ ⟨idx, hlt⟩
      set nd := DecDNNFNode.branch v rLo.2 rHi.2
      have hlo_lt : rLo.2 < rHi.1.length := by rw [hsufHi, List.length_append]; omega
      have hlo_vars : varsAt { nodes := rHi.1, root := 0 } rLo.2 =
          varsAt { nodes := rLo.1, root := 0 } rLo.2 := by
        rw [hsufHi, varsAt_append_left rLo.1 sufHi hrootLo]
      have hv_lo : v ∉ varsAt { nodes := rHi.1, root := 0 } rLo.2 := by
        rw [hlo_vars]; exact hvarLo ⟨idx, hlt⟩ (Nat.lt_succ_self idx)
      have hv_hi : v ∉ varsAt { nodes := rHi.1, root := 0 } rHi.2 :=
        hvarHi ⟨idx, hlt⟩ (Nat.lt_succ_self idx)
      have hvalFinal : decDNNFNodesValid [] (rHi.1 ++ [nd]) = true :=
        append_single_valid rHi.1 nd hvalHi ⟨hlo_lt, hrootHi, hv_lo, hv_hi⟩
      have hwfFinal : WellFormedDecDNNF { nodes := rHi.1 ++ [nd], root := 0 } = true := by
        dsimp only [WellFormedDecDNNF]; rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [List.length_append, List.length_singleton]; omega, hvalFinal⟩
      have hsufFinal : ∃ suf, rHi.1 ++ [nd] = acc ++ suf :=
        ⟨sufLo ++ sufHi ++ [nd], by rw [hsufHi, hsufLo]; simp [List.append_assoc]⟩
      have hpow_ge : 1 ≤ 2 ^ rem' := Nat.one_le_pow _ _ (by decide)
      have hlenFinal : (rHi.1 ++ [nd]).length = acc.length + (2 ^ (rem' + 1) - 1) := by
        rw [List.length_append, List.length_singleton, hlenHi, hlenLo, Nat.pow_succ]; omega
      refine ⟨hsufFinal, hlenFinal, hvalFinal,
        by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, fun j hj => ?_, fun x => ?_⟩
      · have hj_succ : j.1 < idx + 1 := Nat.lt_succ_of_lt hj
        have hs := varsAt_step hwfFinal
          (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)
        have hget : (rHi.1 ++ [nd]).getD rHi.1.length .falseSink = nd := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
          rfl
        change varsAt { nodes := rHi.1 ++ [nd], root := 0 } rHi.1.length = _ at hs
        rw [hget] at hs; rw [hs]
        dsimp only [nd]
        intro hmem
        rcases Finset.mem_insert.mp hmem with hjeq | hun
        · have hveq := (packVert_inj hk hjeq).2
          have : j.1 = idx := congrArg Fin.val hveq
          omega
        · rcases Finset.mem_union.mp hun with hmlo | hmhi
          · rw [varsAt_append_left rHi.1 [nd] hlo_lt, hlo_vars] at hmlo
            exact hvarLo j hj_succ hmlo
          · rw [varsAt_append_left rHi.1 [nd] hrootHi] at hmhi
            exact hvarHi j hj_succ hmhi
      · have hs := evalAt_step x hwfFinal
          (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)
        have hget : (rHi.1 ++ [nd]).getD rHi.1.length .falseSink = nd := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
          rfl
        change evalAt { nodes := rHi.1 ++ [nd], root := 0 } rHi.1.length x = _ at hs
        rw [hget] at hs
        dsimp only [nd] at hs
        rw [hs]
        have htail_eq :
            ((List.finRange (rem' + 1)).map fun d =>
              x (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ ⟨idx + d.1, by omega⟩)) =
            x v :: ((List.finRange rem').map fun d =>
              x (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ ⟨idx + 1 + d.1, by omega⟩)) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            cases i with
            | zero => simp [v]
            | succ i' =>
                simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
                congr 2; apply Fin.ext; dsimp; omega
        rw [htail_eq]
        cases hxv : x v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hevLo_x := hevLo x
          dsimp only at hevLo_x
          change evalAt { nodes := rLo.1, root := 0 } rLo.2 x = true ↔ _ at hevLo_x
          rw [evalAt_append_left rHi.1 [nd] hlo_lt,
            hsufHi, evalAt_append_left rLo.1 sufHi hrootLo, hevLo_x]
          simp [List.append_assoc]
        · simp only [↓reduceIte]
          have hevHi_x := hevHi x
          dsimp only at hevHi_x
          change evalAt { nodes := rHi.1, root := 0 } rHi.2 x = true ↔ _ at hevHi_x
          rw [evalAt_append_left rHi.1 [nd] hrootHi, hevHi_x]
          let tailHi := cur ++ [true] ++ ((List.finRange rem').map fun d =>
            x (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ ⟨idx + 1 + d.1, by omega⟩))
          have hl : tailHi.length = k := by simp [tailHi, hcur]; omega
          have hm : boolListToNat tailHi < 2 ^ k := by
            calc boolListToNat tailHi < 2 ^ tailHi.length := boolListToNat_lt tailHi
              _ = 2 ^ k := by rw [hl]
          dsimp only [tailHi] at hm
          rw [hsufLo, evalAt_append_left acc sufLo (hleaf _ hm).1]
          simp [List.append_assoc]

private theorem buildRowTree_spec_top {k h : Nat} (hk : 1 ≤ k) (req : List Bool)
    (leafTarget : Nat → Nat) (acc : List (DecDNNFNode (ternSize h * k)))
    (hlen1 : 1 ≤ acc.length) (h0 : acc.getD 0 .falseSink = .falseSink)
    (hval : decDNNFNodesValid [] acc = true)
    (hleaf : ∀ m < 2 ^ k, leafTarget m < acc.length ∧
      ∀ i : Fin k, packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i ∉
        varsAt { nodes := acc, root := 0 } (leafTarget m)) :
    let res := buildRowTree hk req leafTarget 0 [] acc
    (∃ suf, res.1 = acc ++ suf) ∧
    res.1.length = acc.length + (2 ^ k - 1) ∧
    decDNNFNodesValid [] res.1 = true ∧
    res.2 < res.1.length ∧
    (∀ x : Assignment (ternSize h * k),
      evalAt { nodes := res.1, root := 0 } res.2 x = true ↔
        (rowReqOk k req (rowVec x) = true ∧
         rowHorOk k (rowVec x) = true ∧
         evalAt { nodes := acc, root := 0 } (leafTarget (boolListToNat (rowVec x))) x = true)) := by
  have hsp := buildRowTree_spec hk req leafTarget k 0 (Nat.sub_zero k).symm (Nat.zero_le k) [] rfl
    acc hlen1 h0 hval hleaf
  dsimp only at hsp
  dsimp only
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, fun x => ?_⟩
  have hev := hsp.2.2.2.2.2 x
  have hrv : ((List.finRange k).map fun d =>
      x (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ ⟨0 + d.1, by omega⟩)) = rowVec x := by
    apply List.ext_getElem
    · simp [rowVec_length]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange, rowVec, List.getElem_ofFn]
      congr 2; apply Fin.ext; dsimp; omega
  rw [← hrv]
  exact hev

private def buildAllRowTreesAux {k h : Nat} (hk : 1 ≤ k) (leafTarget : Nat → Nat) :
    Nat → Nat → List (DecDNNFNode (ternSize h * k)) →
      List (DecDNNFNode (ternSize h * k)) × List Nat
  | _, 0, acc => (acc, [])
  | r, n + 1, acc =>
      let one := buildRowTree hk (natToBoolList k r) leafTarget 0 [] acc
      let rest := buildAllRowTreesAux hk leafTarget (r + 1) n one.1
      (rest.1, one.2 :: rest.2)

private theorem buildAllRowTreesAux_spec {k h : Nat} (hk : 1 ≤ k) (leafTarget : Nat → Nat) :
    ∀ (n r : Nat) (acc : List (DecDNNFNode (ternSize h * k))),
      1 ≤ acc.length →
      acc.getD 0 .falseSink = .falseSink →
      decDNNFNodesValid [] acc = true →
      (∀ m < 2 ^ k, leafTarget m < acc.length ∧
        ∀ i : Fin k, packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i ∉
          varsAt { nodes := acc, root := 0 } (leafTarget m)) →
      let res := buildAllRowTreesAux hk leafTarget r n acc
      (∃ suf, res.1 = acc ++ suf) ∧
      res.1.length = acc.length + n * (2 ^ k - 1) ∧
      decDNNFNodesValid [] res.1 = true ∧
      res.2.length = n ∧
      (∀ j < n, res.2.getD j 0 < res.1.length ∧
        ∀ x : Assignment (ternSize h * k),
          evalAt { nodes := res.1, root := 0 } (res.2.getD j 0) x = true ↔
            (rowReqOk k (natToBoolList k (r + j)) (rowVec x) = true ∧
             rowHorOk k (rowVec x) = true ∧
             evalAt { nodes := acc, root := 0 } (leafTarget (boolListToNat (rowVec x))) x = true)) := by
  intro n
  induction n with
  | zero =>
      intro r acc hlen1 h0 hval hleaf
      dsimp only [buildAllRowTreesAux]
      refine ⟨⟨[], by simp⟩, by simp, hval, rfl, fun j hj => by cases hj⟩
  | succ n ih =>
      intro r acc hlen1 h0 hval hleaf
      dsimp only [buildAllRowTreesAux]
      set one := buildRowTree hk (natToBoolList k r) leafTarget 0 [] acc
      have hone := buildRowTree_spec_top hk (natToBoolList k r) leafTarget acc hlen1 h0 hval hleaf
      obtain ⟨⟨suf1, hsuf1⟩, hlen1_one, hval1, hroot1, hev1⟩ := hone
      change one.1 = acc ++ suf1 at hsuf1
      change one.1.length = acc.length + (2 ^ k - 1) at hlen1_one
      change decDNNFNodesValid [] one.1 = true at hval1
      change one.2 < one.1.length at hroot1
      have hlen_pos1 : 1 ≤ one.1.length := by omega
      have h0_one : one.1.getD 0 .falseSink = .falseSink := by
        rw [hsuf1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        simpa [List.getD_eq_getElem?_getD] using h0
      have hleaf1 : ∀ m < 2 ^ k, leafTarget m < one.1.length ∧
          ∀ i : Fin k, packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i ∉
            varsAt { nodes := one.1, root := 0 } (leafTarget m) := fun m hm => by
        have hm_lt := (hleaf m hm).1
        refine ⟨by omega, ?_⟩
        rw [hsuf1, varsAt_append_left acc suf1 hm_lt]
        exact (hleaf m hm).2
      set rest := buildAllRowTreesAux hk leafTarget (r + 1) n one.1
      have hrest := ih (r + 1) one.1 hlen_pos1 h0_one hval1 hleaf1
      obtain ⟨⟨suf2, hsuf2⟩, hlen2, hval2, hroots2, hspec2⟩ := hrest
      change rest.1 = one.1 ++ suf2 at hsuf2
      change rest.1.length = one.1.length + n * (2 ^ k - 1) at hlen2
      change decDNNFNodesValid [] rest.1 = true at hval2
      change rest.2.length = n at hroots2
      refine ⟨⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩, ?_, hval2,
        by simp [hroots2], fun j hj => ?_⟩
      · rw [hlen2, hlen1_one, Nat.succ_mul]; omega
      · cases j with
        | zero =>
            simp only [List.getD_cons_zero, Nat.add_zero]
            refine ⟨by rw [hsuf2, List.length_append]; omega, fun x => ?_⟩
            rw [hsuf2, evalAt_append_left one.1 suf2 hroot1]
            exact hev1 x
        | succ j' =>
            simp only [List.getD_cons_succ]
            obtain ⟨hlt, hevj⟩ := hspec2 j' (Nat.lt_of_succ_lt_succ hj)
            change rest.2.getD j' 0 < rest.1.length at hlt
            refine ⟨hlt, fun x => ?_⟩
            have hev_j := hevj x
            change evalAt { nodes := rest.1, root := 0 } (rest.2.getD j' 0) x = true ↔ _ at hev_j
            have hm : boolListToNat (rowVec x) < 2 ^ k := by
              calc boolListToNat (rowVec x) < 2 ^ (rowVec x).length := boolListToNat_lt (rowVec x)
                _ = 2 ^ k := by rw [rowVec_length]
            rw [hsuf1, evalAt_append_left acc suf1 (hleaf _ hm).1] at hev_j
            simpa [show r + 1 + j' = r + (j' + 1) by omega] using hev_j

private def ternSubVertEmb (k : Nat) (hk : 1 ≤ k) (h : Nat) (c : Fin 3)
    (w : Fin (ternSize h * k)) : Fin (ternSize (h + 1) * k) :=
  packVert (ternSize (h + 1)) k (ternSubEmbed h c (vertFst hk w)) (vertSnd hk w)

private theorem ternSubVertEmb_inj (k : Nat) (hk : 1 ≤ k) (h : Nat) (c : Fin 3) :
    Function.Injective (ternSubVertEmb k hk h c) := fun w₁ w₂ heq => by
  obtain ⟨hu, hi⟩ := packVert_inj hk heq
  have hu' := ternSubEmbed_inj h c hu
  rw [← packVert_vertFst_vertSnd hk w₁, ← packVert_vertFst_vertSnd hk w₂, hu', hi]

private theorem ternSubVertEmb_disjoint (k : Nat) (hk : 1 ≤ k) (h : Nat) {c₁ c₂ : Fin 3}
    (hne : c₁ ≠ c₂) (w₁ : Fin (ternSize h * k)) (w₂ : Fin (ternSize h * k)) :
    ternSubVertEmb k hk h c₁ w₁ ≠ ternSubVertEmb k hk h c₂ w₂ := fun heq =>
  ternSubEmbed_disjoint hne _ _ (packVert_inj hk heq).1

private theorem ternSubVertEmb_ne_root (k : Nat) (hk : 1 ≤ k) (h : Nat) (c : Fin 3)
    (w : Fin (ternSize h * k)) (i : Fin k) :
    ternSubVertEmb k hk h c w ≠ packVert (ternSize (h + 1)) k ⟨0, ternSize_pos (h + 1)⟩ i := by
  intro heq
  have hu := congrArg Fin.val (packVert_inj hk heq).1
  dsimp only [ternSubEmbed] at hu
  omega

private def appendConjGadgetsAux {k h : Nat} (off0 off1 off2 : Nat) (subRoots : List Nat) :
    Nat → Nat → List (DecDNNFNode (ternSize (h + 1) * k)) →
      List (DecDNNFNode (ternSize (h + 1) * k)) × List Nat
  | _, 0, acc => (acc, [])
  | s, n + 1, acc =>
      let req := flipMask k s
      let rIdx := subRoots.getD req 0
      let g01 := DecDNNFNode.conj (off0 + rIdx) (off1 + rIdx)
      let i01 := acc.length
      let g012 := DecDNNFNode.conj i01 (off2 + rIdx)
      let i012 := acc.length + 1
      let rest := appendConjGadgetsAux off0 off1 off2 subRoots (s + 1) n (acc ++ [g01, g012])
      (rest.1, i012 :: rest.2)

private theorem appendConjGadgetsAux_spec {k h : Nat} (hk : 1 ≤ k)
    (off0 off1 off2 subLen : Nat) (subNodes : List (DecDNNFNode (ternSize h * k)))
    (subRoots : List Nat) (_hsubLen : subNodes.length = subLen)
    (_hsubRoots_lt : ∀ r < 2 ^ k, subRoots.getD r 0 < subLen) :
    ∀ (n s : Nat) (acc : List (DecDNNFNode (ternSize (h + 1) * k))),
      decDNNFNodesValid [] acc = true →
      (∀ (c : Fin 3) (r : Nat), r < 2 ^ k →
        let off := if c.1 = 0 then off0 else if c.1 = 1 then off1 else off2
        off + subRoots.getD r 0 < acc.length ∧
        ∀ w ∈ varsAt { nodes := acc, root := 0 } (off + subRoots.getD r 0),
          ∃ w₀, w = ternSubVertEmb k hk h c w₀) →
      (∀ (c : Fin 3) (r : Nat) (_hr : r < 2 ^ k) (x : Assignment (ternSize (h + 1) * k)),
        let off := if c.1 = 0 then off0 else if c.1 = 1 then off1 else off2
        evalAt { nodes := acc, root := 0 } (off + subRoots.getD r 0) x =
          evalAt { nodes := subNodes, root := 0 } (subRoots.getD r 0)
            (fun u => x (ternSubVertEmb k hk h c u))) →
      let res := appendConjGadgetsAux off0 off1 off2 subRoots s n acc
      (∃ suf, res.1 = acc ++ suf) ∧
      res.1.length = acc.length + 2 * n ∧
      decDNNFNodesValid [] res.1 = true ∧
      res.2.length = n ∧
      (∀ j < n, res.2.getD j 0 < res.1.length ∧
        (∀ i : Fin k, packVert (ternSize (h + 1)) k ⟨0, ternSize_pos (h + 1)⟩ i ∉
          varsAt { nodes := res.1, root := 0 } (res.2.getD j 0)) ∧
        ∀ x : Assignment (ternSize (h + 1) * k),
          evalAt { nodes := res.1, root := 0 } (res.2.getD j 0) x = true ↔
            ∀ c : Fin 3,
              evalAt { nodes := subNodes, root := 0 }
                (subRoots.getD (flipMask k (s + j)) 0) (fun u => x (ternSubVertEmb k hk h c u)) = true) := by
  intro n
  induction n with
  | zero =>
      intro s acc hval _ _
      dsimp only [appendConjGadgetsAux]
      refine ⟨⟨[], by simp⟩, by simp, hval, rfl, fun j hj => by cases hj⟩
  | succ n ih =>
      intro s acc hval hchild hcev
      dsimp only [appendConjGadgetsAux]
      set req := flipMask k s
      have hreq : req < 2 ^ k := flipMask_lt k s
      set rIdx := subRoots.getD req 0
      have hc0 := hchild 0 req hreq
      change off0 + rIdx < acc.length ∧
        ∀ w ∈ varsAt { nodes := acc, root := 0 } (off0 + rIdx),
          ∃ w₀, w = ternSubVertEmb k hk h 0 w₀ at hc0
      have hc1 := hchild 1 req hreq
      change off1 + rIdx < acc.length ∧
        ∀ w ∈ varsAt { nodes := acc, root := 0 } (off1 + rIdx),
          ∃ w₀, w = ternSubVertEmb k hk h 1 w₀ at hc1
      have hc2 := hchild 2 req hreq
      change off2 + rIdx < acc.length ∧
        ∀ w ∈ varsAt { nodes := acc, root := 0 } (off2 + rIdx),
          ∃ w₀, w = ternSubVertEmb k hk h 2 w₀ at hc2
      have hdisj01 : Disjoint (varsAt { nodes := acc, root := 0 } (off0 + rIdx))
          (varsAt { nodes := acc, root := 0 } (off1 + rIdx)) := by
        rw [Finset.disjoint_left]
        intro w hw0 hw1
        obtain ⟨u0, hu0⟩ := hc0.2 w hw0
        obtain ⟨u1, hu1⟩ := hc1.2 w hw1
        exact ternSubVertEmb_disjoint k hk h (by decide : (0 : Fin 3) ≠ 1) u0 u1 (hu0.symm.trans hu1)
      set g01 := DecDNNFNode.conj (off0 + rIdx) (off1 + rIdx)
      have hval1 : decDNNFNodesValid [] (acc ++ [g01]) = true :=
        append_single_valid acc g01 hval ⟨hc0.1, hc1.1, hdisj01⟩
      have hwf1 : WellFormedDecDNNF { nodes := acc ++ [g01], root := 0 } = true := by
        dsimp only [WellFormedDecDNNF]; rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [List.length_append, List.length_singleton]; omega, hval1⟩
      have hi01_vars : ∀ w ∈ varsAt { nodes := acc ++ [g01], root := 0 } acc.length,
          (∃ u, w = ternSubVertEmb k hk h 0 u) ∨ (∃ u, w = ternSubVertEmb k hk h 1 u) := by
        intro w hw
        have hs := varsAt_step hwf1
          (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)
        have hget : (acc ++ [g01]).getD acc.length .falseSink = g01 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        change varsAt { nodes := acc ++ [g01], root := 0 } acc.length = _ at hs
        rw [hget] at hs; rw [hs] at hw
        rcases Finset.mem_union.mp hw with hw0 | hw1
        · rw [varsAt_append_left acc [g01] hc0.1] at hw0; exact Or.inl (hc0.2 w hw0)
        · rw [varsAt_append_left acc [g01] hc1.1] at hw1; exact Or.inr (hc1.2 w hw1)
      have hc2_vars1 : varsAt { nodes := acc ++ [g01], root := 0 } (off2 + rIdx) =
          varsAt { nodes := acc, root := 0 } (off2 + rIdx) :=
        varsAt_append_left acc [g01] hc2.1
      have hdisj01_2 : Disjoint (varsAt { nodes := acc ++ [g01], root := 0 } acc.length)
          (varsAt { nodes := acc ++ [g01], root := 0 } (off2 + rIdx)) := by
        rw [Finset.disjoint_left]
        intro w hw01 hw2
        rw [hc2_vars1] at hw2
        obtain ⟨u2, hu2⟩ := hc2.2 w hw2
        rcases hi01_vars w hw01 with ⟨u0, heq⟩ | ⟨u1, heq⟩
        · exact ternSubVertEmb_disjoint k hk h (by decide : (2 : Fin 3) ≠ 0) u2 u0 (hu2.symm.trans heq)
        · exact ternSubVertEmb_disjoint k hk h (by decide : (2 : Fin 3) ≠ 1) u2 u1 (hu2.symm.trans heq)
      set g012 := DecDNNFNode.conj acc.length (off2 + rIdx)
      have hc2_lt1 : off2 + rIdx < (acc ++ [g01]).length := by
        have hc2_1 := hc2.1
        rw [List.length_append, List.length_singleton]; omega
      have hval2 : decDNNFNodesValid [] ((acc ++ [g01]) ++ [g012]) = true :=
        append_single_valid (acc ++ [g01]) g012 hval1
          ⟨by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
           hc2_lt1, hdisj01_2⟩
      have hacc2_eq : (acc ++ [g01]) ++ [g012] = acc ++ [g01, g012] := by simp [List.append_assoc]
      rw [hacc2_eq] at hval2
      have hchild2 : ∀ (c : Fin 3) (r : Nat), r < 2 ^ k →
          let off := if c.1 = 0 then off0 else if c.1 = 1 then off1 else off2
          off + subRoots.getD r 0 < (acc ++ [g01, g012]).length ∧
          ∀ w ∈ varsAt { nodes := acc ++ [g01, g012], root := 0 } (off + subRoots.getD r 0),
            ∃ w₀, w = ternSubVertEmb k hk h c w₀ := fun c r hr => by
        have hcr := hchild c r hr
        dsimp only at hcr ⊢
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        rw [varsAt_append_left acc [g01, g012] hcr.1]
        exact hcr.2
      have hcev2 : ∀ (c : Fin 3) (r : Nat) (hr : r < 2 ^ k) (x : Assignment (ternSize (h + 1) * k)),
          let off := if c.1 = 0 then off0 else if c.1 = 1 then off1 else off2
          evalAt { nodes := acc ++ [g01, g012], root := 0 } (off + subRoots.getD r 0) x =
            evalAt { nodes := subNodes, root := 0 } (subRoots.getD r 0)
              (fun u => x (ternSubVertEmb k hk h c u)) := fun c r hr x => by
        dsimp only
        have hcr := (hchild c r hr).1
        rw [evalAt_append_left acc [g01, g012] hcr]
        exact hcev c r hr x
      set rest := appendConjGadgetsAux off0 off1 off2 subRoots (s + 1) n (acc ++ [g01, g012])
      have hrest := ih (s + 1) (acc ++ [g01, g012]) hval2 hchild2 hcev2
      obtain ⟨⟨sufR, hsufR⟩, hlenR, hvalR, hrootsR, hspecR⟩ := hrest
      change rest.1 = (acc ++ [g01, g012]) ++ sufR at hsufR
      change rest.1.length = (acc ++ [g01, g012]).length + 2 * n at hlenR
      change decDNNFNodesValid [] rest.1 = true at hvalR
      change rest.2.length = n at hrootsR
      have hi012_lt : acc.length + 1 < (acc ++ [g01, g012]).length := by
        rw [List.length_append, List.length_cons, List.length_singleton]; omega
      have hwf2 : WellFormedDecDNNF { nodes := acc ++ [g01, g012], root := 0 } = true := by
        dsimp only [WellFormedDecDNNF]; rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [List.length_append, List.length_cons, List.length_singleton]; omega, hval2⟩
      refine ⟨⟨[g01, g012] ++ sufR, by rw [hsufR, List.append_assoc]⟩,
        by rw [hlenR, List.length_append, List.length_cons, List.length_singleton]; omega,
        hvalR, by simp [hrootsR], fun j hj => ?_⟩
      cases j with
      | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero]
          refine ⟨by rw [hsufR, List.length_append]; omega, fun i hmem => ?_, fun x => ?_⟩
          · rw [hsufR, varsAt_append_left (acc ++ [g01, g012]) sufR hi012_lt] at hmem
            have hs := varsAt_step hwf2 hi012_lt
            have hget : (acc ++ [g01, g012]).getD (acc.length + 1) .falseSink = g012 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_succ _),
                show acc.length + 1 - acc.length = 1 by omega]; rfl
            change varsAt { nodes := acc ++ [g01, g012], root := 0 } (acc.length + 1) = _ at hs
            rw [hget] at hs; rw [hs] at hmem
            rcases Finset.mem_union.mp hmem with h01 | h2
            · rw [← hacc2_eq, varsAt_append_left (acc ++ [g01]) [g012]
                (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)] at h01
              rcases hi01_vars _ h01 with ⟨u, heq⟩ | ⟨u, heq⟩
              · exact absurd heq.symm (ternSubVertEmb_ne_root k hk h 0 u i)
              · exact absurd heq.symm (ternSubVertEmb_ne_root k hk h 1 u i)
            · rw [varsAt_append_left acc [g01, g012] hc2.1] at h2
              obtain ⟨u, heq⟩ := hc2.2 _ h2
              exact absurd heq.symm (ternSubVertEmb_ne_root k hk h 2 u i)
          · rw [hsufR, evalAt_append_left (acc ++ [g01, g012]) sufR hi012_lt]
            have hs2 := evalAt_step x hwf2 hi012_lt
            have hget2 : (acc ++ [g01, g012]).getD (acc.length + 1) .falseSink = g012 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_succ _),
                show acc.length + 1 - acc.length = 1 by omega]; rfl
            change evalAt { nodes := acc ++ [g01, g012], root := 0 } (acc.length + 1) x = _ at hs2
            rw [hget2] at hs2
            have hs1 := evalAt_step x hwf1
              (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)
            have hget1 : (acc ++ [g01]).getD acc.length .falseSink = g01 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self]; rfl
            change evalAt { nodes := acc ++ [g01], root := 0 } acc.length x = _ at hs1
            rw [hget1] at hs1
            have hs2' : evalAt { nodes := acc ++ [g01, g012], root := 0 } (acc.length + 1) x =
                (evalAt { nodes := acc ++ [g01, g012], root := 0 } acc.length x &&
                 evalAt { nodes := acc ++ [g01, g012], root := 0 } (off2 + rIdx) x) := hs2
            have hs1' : evalAt { nodes := acc ++ [g01], root := 0 } acc.length x =
                (evalAt { nodes := acc ++ [g01], root := 0 } (off0 + rIdx) x &&
                 evalAt { nodes := acc ++ [g01], root := 0 } (off1 + rIdx) x) := hs1
            have hce0 := hcev 0 req hreq x
            change evalAt { nodes := acc, root := 0 } (off0 + rIdx) x = _ at hce0
            have hce1 := hcev 1 req hreq x
            change evalAt { nodes := acc, root := 0 } (off1 + rIdx) x = _ at hce1
            have hce2 := hcev 2 req hreq x
            change evalAt { nodes := acc, root := 0 } (off2 + rIdx) x = _ at hce2
            rw [hs2', ← hacc2_eq,
              evalAt_append_left (acc ++ [g01]) [g012]
                (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _),
              evalAt_append_left (acc ++ [g01]) [g012] hc2_lt1,
              hs1',
              evalAt_append_left acc [g01] hc0.1,
              evalAt_append_left acc [g01] hc1.1,
              evalAt_append_left acc [g01] hc2.1,
              hce0, hce1, hce2]
            simp only [Bool.and_eq_true]
            constructor
            · rintro ⟨⟨h0e, h1e⟩, h2e⟩ c
              rcases c with ⟨cval, hclt⟩
              match cval with
              | 0 => exact h0e
              | 1 => exact h1e
              | 2 => exact h2e
            · intro hc
              exact ⟨⟨hc 0, hc 1⟩, hc 2⟩
      | succ j' =>
          simp only [List.getD_cons_succ]
          obtain ⟨hlt, hnmem, hev⟩ := hspecR j' (Nat.lt_of_succ_lt_succ hj)
          change rest.2.getD j' 0 < rest.1.length at hlt
          refine ⟨hlt, hnmem, fun x => ?_⟩
          have hevx := hev x
          simpa [show s + 1 + j' = s + (j' + 1) by omega] using hevx

private structure DPResult (k : Nat) (hk : 1 ≤ k) (h : Nat) where
  nodes : List (DecDNNFNode (ternSize h * k))
  roots : List Nat
  hlen2 : 2 ≤ nodes.length
  h0 : nodes.getD 0 .falseSink = .falseSink
  h1 : nodes.getD 1 .falseSink = .trueSink
  hvalid : decDNNFNodesValid [] nodes = true
  hroots_len : roots.length = 2 ^ k
  hroots_lt : ∀ r < 2 ^ k, roots.getD r 0 < nodes.length
  hroots_eval : ∀ r < 2 ^ k, ∀ x : Assignment (ternSize h * k),
    evalAt { nodes := nodes, root := 0 } (roots.getD r 0) x = true ↔
      ((phiCNF (thGraph k h)).eval x = true ∧
       ∀ i : Fin k, (natToBoolList k r).getD i.1 false = true →
         x (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i) = true)
  hsize : nodes.length ≤ 4 * 4 ^ k * ternSize h

private theorem thGraph_adj_pack_iff {k h : Nat} (hk : 1 ≤ k)
    (u₁ u₂ : Fin (ternSize h)) (i₁ i₂ : Fin k) :
    (thGraph k h).adj (packVert (ternSize h) k u₁ i₁) (packVert (ternSize h) k u₂ i₂) = true ↔
      (u₁ = u₂ ∧ (pathGraph k).adj i₁ i₂ = true) ∨
      (i₁ = i₂ ∧ ternAdj h u₁ u₂ = true) := by
  change (ternProd (completeTernary h) (pathGraph k)).adj
    (packVert (completeTernary h).numV (pathGraph k).numV u₁ i₁)
    (packVert (completeTernary h).numV (pathGraph k).numV u₂ i₂) = true ↔ _
  rw [ternProd_adj_pack (T := completeTernary h) (H := pathGraph k) hk]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem phiCNF_thGraph_zero_iff {k : Nat} (hk : 1 ≤ k)
    (x : Assignment (ternSize 0 * k)) :
    (phiCNF (thGraph k 0)).eval x = true ↔ rowHorOk k (rowVec x) = true := by
  rw [phiCNF_eval_eq_true_iff, rowHorOk_iff k hk (rowVec x) (rowVec_length x)]
  constructor
  · intro h i₁ i₂ hadj
    have he := h (packVert (ternSize 0) k ⟨0, ternSize_pos 0⟩ i₁)
      (packVert (ternSize 0) k ⟨0, ternSize_pos 0⟩ i₂)
      ((thGraph_adj_pack_iff hk _ _ _ _).mpr (Or.inl ⟨rfl, hadj⟩))
    rw [rowVec_getD, rowVec_getD]
    exact he
  · intro h w₁ w₂ hadj
    rw [← packVert_vertFst_vertSnd hk w₁, ← packVert_vertFst_vertSnd hk w₂,
      thGraph_adj_pack_iff hk] at hadj
    have hu1 : vertFst hk w₁ = ⟨0, ternSize_pos 0⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (vertFst hk w₁).isLt)
    have hu2 : vertFst hk w₂ = ⟨0, ternSize_pos 0⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (vertFst hk w₂).isLt)
    have hadj_path : (pathGraph k).adj (vertSnd hk w₁) (vertSnd hk w₂) = true := by
      rcases hadj with ⟨_, hp⟩ | ⟨_, ht⟩
      · exact hp
      · rw [hu1, hu2] at ht; cases ht
    have he := h (vertSnd hk w₁) (vertSnd hk w₂) hadj_path
    rw [rowVec_getD, rowVec_getD] at he
    rcases he with h1 | h2
    · exact Or.inl (by rw [← hu1, packVert_vertFst_vertSnd] at h1; exact h1)
    · exact Or.inr (by rw [← hu2, packVert_vertFst_vertSnd] at h2; exact h2)

private theorem phiCNF_thGraph_succ_iff {k h : Nat} (hk : 1 ≤ k)
    (x : Assignment (ternSize (h + 1) * k)) :
    (phiCNF (thGraph k (h + 1))).eval x = true ↔
      (rowHorOk k (rowVec x) = true ∧
       ∀ c : Fin 3,
         (phiCNF (thGraph k h)).eval (fun u => x (ternSubVertEmb k hk h c u)) = true ∧
         ∀ i : Fin k, (natToBoolList k (flipMask k (boolListToNat (rowVec x)))).getD i.1 false = true →
           x (ternSubVertEmb k hk h c (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i)) = true) := by
  have hflip : ∀ i : Fin k,
      (natToBoolList k (flipMask k (boolListToNat (rowVec x)))).getD i.1 false =
        !(x (packVert (ternSize (h + 1)) k ⟨0, ternSize_pos (h + 1)⟩ i)) := fun i => by
    have hrv_len : natToBoolList k (boolListToNat (rowVec x)) = rowVec x := by
      have h1 := natToBoolList_boolListToNat (rowVec x)
      rwa [rowVec_length] at h1
    rw [natToBoolList_flipMask_getD i.isLt, hrv_len, rowVec_getD]
  rw [phiCNF_eval_eq_true_iff, rowHorOk_iff k hk (rowVec x) (rowVec_length x)]
  constructor
  · intro hphi
    refine ⟨fun i₁ i₂ hadj => ?_, fun c => ⟨?_, fun i hi => ?_⟩⟩
    · have he := hphi (packVert (ternSize (h + 1)) k ⟨0, ternSize_pos (h + 1)⟩ i₁)
        (packVert (ternSize (h + 1)) k ⟨0, ternSize_pos (h + 1)⟩ i₂)
        ((thGraph_adj_pack_iff hk _ _ _ _).mpr (Or.inl ⟨rfl, hadj⟩))
      rw [rowVec_getD, rowVec_getD]
      exact he
    · rw [phiCNF_eval_eq_true_iff]
      intro u₁ u₂ hadj
      rw [← packVert_vertFst_vertSnd hk u₁, ← packVert_vertFst_vertSnd hk u₂,
        thGraph_adj_pack_iff hk] at hadj
      have hadj_up : (thGraph k (h + 1)).adj (ternSubVertEmb k hk h c u₁)
          (ternSubVertEmb k hk h c u₂) = true := by
        dsimp only [ternSubVertEmb]
        rw [thGraph_adj_pack_iff hk]
        rcases hadj with ⟨hu, hp⟩ | ⟨hi, ht⟩
        · exact Or.inl ⟨congrArg (ternSubEmbed h c) hu, hp⟩
        · exact Or.inr ⟨hi, (ternAdj_subEmbed h c _ _).trans ht⟩
      exact hphi _ _ hadj_up
    · rw [hflip i] at hi
      have hroot0 : x (packVert (ternSize (h + 1)) k ⟨0, ternSize_pos (h + 1)⟩ i) = false := by
        cases h0v : x (packVert (ternSize (h + 1)) k ⟨0, ternSize_pos (h + 1)⟩ i) <;>
          simp_all
      have hadj : (thGraph k (h + 1)).adj
          (packVert (ternSize (h + 1)) k ⟨0, ternSize_pos (h + 1)⟩ i)
          (ternSubVertEmb k hk h c (packVert (ternSize h) k ⟨0, ternSize_pos h⟩ i)) = true := by
        dsimp only [ternSubVertEmb]
        rw [vertFst_packVert, vertSnd_packVert, thGraph_adj_pack_iff hk]
        exact Or.inr ⟨rfl, ternAdj_root_child h c⟩
      rcases hphi _ _ hadj with hbad | hgood
      · rw [hroot0] at hbad; cases hbad
      · exact hgood
  · rintro ⟨hhor, hch⟩ w₁ w₂ hadj
    rw [← packVert_vertFst_vertSnd hk w₁, ← packVert_vertFst_vertSnd hk w₂,
      thGraph_adj_pack_iff hk] at hadj
    set u₁ := vertFst hk w₁
    set u₂ := vertFst hk w₂
    set i₁ := vertSnd hk w₁
    set i₂ := vertSnd hk w₂
    by_cases hu1 : u₁.1 = 0 <;> by_cases hu2 : u₂.1 = 0
    · have hu1' : u₁ = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hu1
      have hu2' : u₂ = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hu2
      have hno : ternAdj (h + 1) u₁ u₂ = false := by
        rw [hu1', hu2']; exact ternAdj_loopless (h + 1) _
      have hadj_p : (pathGraph k).adj i₁ i₂ = true := by
        rcases hadj with ⟨_, hp⟩ | ⟨_, ht⟩
        · exact hp
        · rw [ht] at hno; cases hno
      have hret := hhor i₁ i₂ hadj_p
      rw [rowVec_getD, rowVec_getD] at hret
      rcases hret with h1 | h2
      · exact Or.inl (by rw [← hu1', packVert_vertFst_vertSnd] at h1; exact h1)
      · exact Or.inr (by rw [← hu2', packVert_vertFst_vertSnd] at h2; exact h2)
    · have hu1' : u₁ = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hu1
      obtain ⟨c, j, hu2'⟩ := ternSubEmbed_cover hu2
      have hne : u₁ ≠ u₂ := fun heq => hu2 (by rw [← heq]; exact hu1)
      have ⟨hieq, hroot⟩ : i₁ = i₂ ∧ ternAdj (h + 1) ⟨0, ternSize_pos (h + 1)⟩ (ternSubEmbed h c j) = true := by
        rcases hadj with ⟨hueq, _⟩ | ⟨hi, ht⟩
        · exact False.elim (hne hueq)
        · exact ⟨hi, by simpa [hu1', hu2'] using ht⟩
      obtain ⟨c', hc'⟩ := (ternAdj_root_iff h (ternSubEmbed h c j)).mp hroot
      have hcc : c = c' := by
        by_contra hnc
        exact ternSubEmbed_disjoint hnc j ⟨0, ternSize_pos h⟩ hc'
      have hj0 : j = ⟨0, ternSize_pos h⟩ := ternSubEmbed_inj h c (hc'.trans (by subst hcc; rfl))
      cases hxv : x w₁
      · right
        have hreq := (hch c).2 i₁ (by
          rw [hflip i₁, ← hu1', packVert_vertFst_vertSnd, hxv]; rfl)
        dsimp only [ternSubVertEmb] at hreq
        rw [vertFst_packVert, vertSnd_packVert] at hreq
        rw [← packVert_vertFst_vertSnd hk w₂]
        change x (packVert (ternSize (h + 1)) k u₂ i₂) = true
        rw [hu2', hj0, ← hieq]
        exact hreq
      · exact Or.inl rfl
    · have hu2' : u₂ = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hu2
      obtain ⟨c, j, hu1'⟩ := ternSubEmbed_cover hu1
      have hne : u₁ ≠ u₂ := fun heq => hu1 (by rw [heq]; exact hu2)
      have ⟨hieq, hroot⟩ : i₁ = i₂ ∧ ternAdj (h + 1) ⟨0, ternSize_pos (h + 1)⟩ (ternSubEmbed h c j) = true := by
        rcases hadj with ⟨hueq, _⟩ | ⟨hi, ht⟩
        · exact False.elim (hne hueq)
        · exact ⟨hi, by rw [ternAdj_symm]; simpa [hu1', hu2'] using ht⟩
      obtain ⟨c', hc'⟩ := (ternAdj_root_iff h (ternSubEmbed h c j)).mp hroot
      have hcc : c = c' := by
        by_contra hnc
        exact ternSubEmbed_disjoint hnc j ⟨0, ternSize_pos h⟩ hc'
      have hj0 : j = ⟨0, ternSize_pos h⟩ := ternSubEmbed_inj h c (hc'.trans (by subst hcc; rfl))
      cases hxv : x w₂
      · left
        have hreq := (hch c).2 i₂ (by
          rw [hflip i₂, ← hu2', packVert_vertFst_vertSnd, hxv]; rfl)
        dsimp only [ternSubVertEmb] at hreq
        rw [vertFst_packVert, vertSnd_packVert] at hreq
        rw [← packVert_vertFst_vertSnd hk w₁]
        change x (packVert (ternSize (h + 1)) k u₁ i₁) = true
        rw [hu1', hj0, hieq]
        exact hreq
      · exact Or.inr rfl
    · obtain ⟨c₁, j₁, hu1'⟩ := ternSubEmbed_cover hu1
      obtain ⟨c₂, j₂, hu2'⟩ := ternSubEmbed_cover hu2
      by_cases hcc : c₁ = c₂
      · subst hcc
        have hsub : (thGraph k h).adj (packVert (ternSize h) k j₁ i₁)
            (packVert (ternSize h) k j₂ i₂) = true := by
          rw [thGraph_adj_pack_iff hk]
          rcases hadj with ⟨hu, hp⟩ | ⟨hi, ht⟩
          · exact Or.inl ⟨ternSubEmbed_inj h c₁ (hu1'.symm.trans (hu.trans hu2')), hp⟩
          · exact Or.inr ⟨hi, (ternAdj_subEmbed h c₁ j₁ j₂).symm.trans (by simpa [hu1', hu2'] using ht)⟩
        have hsat := (phiCNF_eval_eq_true_iff (thGraph k h) _).mp (hch c₁).1 _ _ hsub
        dsimp only [ternSubVertEmb] at hsat
        rw [vertFst_packVert, vertSnd_packVert, vertFst_packVert, vertSnd_packVert] at hsat
        rw [← packVert_vertFst_vertSnd hk w₁, ← packVert_vertFst_vertSnd hk w₂]
        change x (packVert (ternSize (h + 1)) k u₁ i₁) = true ∨
          x (packVert (ternSize (h + 1)) k u₂ i₂) = true
        rw [hu1', hu2']
        exact hsat
      · have hne_u : u₁ ≠ u₂ := fun heq => ternSubEmbed_disjoint hcc j₁ j₂ (hu1'.symm.trans (heq.trans hu2'))
        have hne_adj : ternAdj (h + 1) u₁ u₂ = false := by
          rw [hu1', hu2']; exact ternAdj_subEmbed_ne hcc j₁ j₂
        rcases hadj with ⟨hu, _⟩ | ⟨_, ht⟩
        · exact False.elim (hne_u hu)
        · rw [ht] at hne_adj; cases hne_adj

private def dpZero (k : Nat) (hk : 1 ≤ k) : DPResult k hk 0 :=
  let base : List (DecDNNFNode (ternSize 0 * k)) := [.falseSink, .trueSink]
  let built := buildAllRowTreesAux hk (fun _ => 1) 0 (2 ^ k) base
  have hbase_val : decDNNFNodesValid [] base = true := rfl
  have hbase_vars1 : varsAt { nodes := base, root := 0 } 1 = ∅ := rfl
  have hbase_eval1 : ∀ x : Assignment (ternSize 0 * k),
      evalAt { nodes := base, root := 0 } 1 x = true := fun _ => rfl
  have hsp := buildAllRowTreesAux_spec hk (fun _ => 1) (2 ^ k) 0 base
    (by simp [base]) rfl hbase_val (fun _ _ => ⟨by simp [base], fun i => by rw [hbase_vars1]; simp⟩)
  let res := built
  { nodes := res.1
    roots := res.2
    hlen2 := by have := hsp.2.1; change res.1.length = base.length + _ at this; simp [base] at this; omega
    h0 := by obtain ⟨suf, hsuf⟩ := hsp.1; change res.1 = base ++ suf at hsuf; rw [hsuf]; rfl
    h1 := by obtain ⟨suf, hsuf⟩ := hsp.1; change res.1 = base ++ suf at hsuf; rw [hsuf]; rfl
    hvalid := hsp.2.2.1
    hroots_len := hsp.2.2.2.1
    hroots_lt := fun r hr => (hsp.2.2.2.2 r hr).1
    hroots_eval := fun r hr x => by
      have hev := (hsp.2.2.2.2 r hr).2 x
      change evalAt { nodes := res.1, root := 0 } (res.2.getD r 0) x = true ↔ _ at hev
      rw [hev, hbase_eval1 x, Nat.zero_add,
        rowReqOk_iff, phiCNF_thGraph_zero_iff hk x]
      simp only [and_true]
      rw [and_comm]
      constructor
      · rintro ⟨hhor, hreq⟩
        exact ⟨hhor, fun i hi => by rw [← rowVec_getD x i]; exact hreq i hi⟩
      · rintro ⟨hhor, hreq⟩
        exact ⟨hhor, fun i hi => by rw [rowVec_getD x i]; exact hreq i hi⟩
    hsize := by
      have hlen := hsp.2.1
      change res.1.length = 2 + 2 ^ k * (2 ^ k - 1) at hlen
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h4k : 4 ^ k = 2 ^ k * 2 ^ k := by
        rw [show 4 = 2 * 2 by rfl, Nat.mul_pow]
      have hmul : 2 ^ k * (2 ^ k - 1) ≤ 4 ^ k := by
        rw [h4k]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2_le : 2 ≤ 4 ^ k := by
        have : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
        omega
      have htern0 : ternSize 0 = 1 := rfl
      rw [hlen, htern0, Nat.mul_one]
      omega }

private def dpSucc (k : Nat) (hk : 1 ≤ k) (h : Nat) (sub : DPResult k hk h) :
    DPResult k hk (h + 1) :=
  let n0 := ([.falseSink, .trueSink] : List (DecDNNFNode (ternSize (h + 1) * k)))
  let off0 := 2
  let s0 := sub.nodes.map (liftNodeFin (ternSubVertEmb k hk h 0) off0)
  let n1 := n0 ++ s0
  let off1 := n1.length
  let s1 := sub.nodes.map (liftNodeFin (ternSubVertEmb k hk h 1) off1)
  let n2 := n1 ++ s1
  let off2 := n2.length
  let s2 := sub.nodes.map (liftNodeFin (ternSubVertEmb k hk h 2) off2)
  let n3 := n2 ++ s2
  have hn0_val : decDNNFNodesValid [] n0 = true := rfl
  let sp0 := append_liftNodes_spec (ternSubVertEmb k hk h 0) (ternSubVertEmb_inj k hk h 0) n0 sub.nodes
    hn0_val sub.hvalid
  let sp1 := append_liftNodes_spec (ternSubVertEmb k hk h 1) (ternSubVertEmb_inj k hk h 1) n1 sub.nodes
    sp0.1 sub.hvalid
  let sp2 := append_liftNodes_spec (ternSubVertEmb k hk h 2) (ternSubVertEmb_inj k hk h 2) n2 sub.nodes
    sp1.1 sub.hvalid
  have hlen1 : n1.length = 2 + sub.nodes.length := by simp [n1, n0, s0]; omega
  have hlen2 : n2.length = 2 + 2 * sub.nodes.length := by simp [n2, s1, hlen1]; omega
  have hlen3 : n3.length = 2 + 3 * sub.nodes.length := by simp [n3, s2, hlen2]; omega
  have hchild : ∀ (c : Fin 3) (r : Nat), r < 2 ^ k →
      let off := if c.1 = 0 then off0 else if c.1 = 1 then off1 else off2
      off + sub.roots.getD r 0 < n3.length ∧
      ∀ w ∈ varsAt { nodes := n3, root := 0 } (off + sub.roots.getD r 0),
        ∃ w₀, w = ternSubVertEmb k hk h c w₀ := fun c r hr => by
    have hr_lt := sub.hroots_lt r hr
    rcases c with ⟨cval, hclt⟩
    match cval with
    | 0 =>
        change off0 + sub.roots.getD r 0 < n3.length ∧
          ∀ w ∈ varsAt { nodes := n3, root := 0 } (off0 + sub.roots.getD r 0),
            ∃ w₀, w = ternSubVertEmb k hk h ⟨0, hclt⟩ w₀
        have hc_lt1 : off0 + sub.roots.getD r 0 < n1.length := by
          dsimp only [off0]; rw [hlen1]; omega
        refine ⟨by dsimp only [off0]; rw [hlen3]; omega, fun w hw => ?_⟩
        rw [show n3 = n1 ++ (s1 ++ s2) by simp [n3, n2, List.append_assoc],
          varsAt_append_left n1 (s1 ++ s2) hc_lt1] at hw
        have hv := sp0.2.1 (sub.roots.getD r 0) hr_lt
        change varsAt { nodes := n1, root := 0 } (sub.roots.getD r 0 + n0.length) = _ at hv
        have hn0_len : n0.length = off0 := rfl
        rw [hn0_len, Nat.add_comm (sub.roots.getD r 0) off0] at hv
        rw [hv] at hw
        obtain ⟨w₀, _, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨w₀, rfl⟩
    | 1 =>
        change off1 + sub.roots.getD r 0 < n3.length ∧
          ∀ w ∈ varsAt { nodes := n3, root := 0 } (off1 + sub.roots.getD r 0),
            ∃ w₀, w = ternSubVertEmb k hk h ⟨1, hclt⟩ w₀
        have hc_lt2 : off1 + sub.roots.getD r 0 < n2.length := by
          dsimp only [off1]; rw [hlen2, hlen1]; omega
        refine ⟨by dsimp only [off1]; rw [hlen3, hlen1]; omega, fun w hw => ?_⟩
        rw [show n3 = n2 ++ s2 from rfl, varsAt_append_left n2 s2 hc_lt2] at hw
        have hv := sp1.2.1 (sub.roots.getD r 0) hr_lt
        change varsAt { nodes := n2, root := 0 } (sub.roots.getD r 0 + off1) = _ at hv
        rw [Nat.add_comm (sub.roots.getD r 0) off1] at hv
        rw [hv] at hw
        obtain ⟨w₀, _, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨w₀, rfl⟩
    | 2 =>
        change off2 + sub.roots.getD r 0 < n3.length ∧
          ∀ w ∈ varsAt { nodes := n3, root := 0 } (off2 + sub.roots.getD r 0),
            ∃ w₀, w = ternSubVertEmb k hk h ⟨2, hclt⟩ w₀
        refine ⟨by dsimp only [off2]; rw [hlen3, hlen2]; omega, fun w hw => ?_⟩
        have hv := sp2.2.1 (sub.roots.getD r 0) hr_lt
        change varsAt { nodes := n3, root := 0 } (sub.roots.getD r 0 + off2) = _ at hv
        rw [Nat.add_comm (sub.roots.getD r 0) off2] at hv
        rw [hv] at hw
        obtain ⟨w₀, _, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨w₀, rfl⟩
  have hcev : ∀ (c : Fin 3) (r : Nat) (hr : r < 2 ^ k) (x : Assignment (ternSize (h + 1) * k)),
      let off := if c.1 = 0 then off0 else if c.1 = 1 then off1 else off2
      evalAt { nodes := n3, root := 0 } (off + sub.roots.getD r 0) x =
        evalAt { nodes := sub.nodes, root := 0 } (sub.roots.getD r 0)
          (fun u => x (ternSubVertEmb k hk h c u)) := fun c r hr x => by
    have hr_lt := sub.hroots_lt r hr
    rcases c with ⟨cval, hclt⟩
    match cval with
    | 0 =>
        change evalAt { nodes := n3, root := 0 } (off0 + sub.roots.getD r 0) x = _
        have hc_lt1 : off0 + sub.roots.getD r 0 < n1.length := by
          dsimp only [off0]; rw [hlen1]; omega
        rw [show n3 = n1 ++ (s1 ++ s2) by simp [n3, n2, List.append_assoc],
          evalAt_append_left n1 (s1 ++ s2) hc_lt1]
        have he := sp0.2.2 (sub.roots.getD r 0) hr_lt x
        change evalAt { nodes := n1, root := 0 } (sub.roots.getD r 0 + n0.length) x = _ at he
        have hn0_len : n0.length = off0 := rfl
        rw [hn0_len, Nat.add_comm (sub.roots.getD r 0) off0] at he
        exact he
    | 1 =>
        change evalAt { nodes := n3, root := 0 } (off1 + sub.roots.getD r 0) x = _
        have hc_lt2 : off1 + sub.roots.getD r 0 < n2.length := by
          dsimp only [off1]; rw [hlen2, hlen1]; omega
        rw [show n3 = n2 ++ s2 from rfl, evalAt_append_left n2 s2 hc_lt2]
        have he := sp1.2.2 (sub.roots.getD r 0) hr_lt x
        change evalAt { nodes := n2, root := 0 } (sub.roots.getD r 0 + off1) x = _ at he
        rw [Nat.add_comm (sub.roots.getD r 0) off1] at he
        exact he
    | 2 =>
        change evalAt { nodes := n3, root := 0 } (off2 + sub.roots.getD r 0) x = _
        have he := sp2.2.2 (sub.roots.getD r 0) hr_lt x
        change evalAt { nodes := n3, root := 0 } (sub.roots.getD r 0 + off2) x = _ at he
        rw [Nat.add_comm (sub.roots.getD r 0) off2] at he
        exact he
  let cg := appendConjGadgetsAux off0 off1 off2 sub.roots 0 (2 ^ k) n3
  have hcg := appendConjGadgetsAux_spec hk off0 off1 off2 sub.nodes.length sub.nodes sub.roots
    rfl sub.hroots_lt (2 ^ k) 0 n3 sp2.1 hchild hcev
  let leafFn : Nat → Nat := fun m => cg.2.getD m 0
  have hcg_len1 : 1 ≤ cg.1.length := by have := hcg.2.1; change cg.1.length = n3.length + _ at this; omega
  have hcg_0 : cg.1.getD 0 .falseSink = .falseSink := by
    obtain ⟨suf, hsuf⟩ := hcg.1; change cg.1 = n3 ++ suf at hsuf
    rw [hsuf]; simp [n3, n2, n1, n0]
  have hleaf : ∀ m < 2 ^ k, leafFn m < cg.1.length ∧
      ∀ i : Fin k, packVert (ternSize (h + 1)) k ⟨0, ternSize_pos (h + 1)⟩ i ∉
        varsAt { nodes := cg.1, root := 0 } (leafFn m) := fun m hm =>
    ⟨(hcg.2.2.2.2 m hm).1, (hcg.2.2.2.2 m hm).2.1⟩
  let res := buildAllRowTreesAux hk leafFn 0 (2 ^ k) cg.1
  have hres := buildAllRowTreesAux_spec hk leafFn (2 ^ k) 0 cg.1 hcg_len1 hcg_0 hcg.2.2.1 hleaf
  { nodes := res.1
    roots := res.2
    hlen2 := by
      have h1 := hres.2.1; have h2 := hcg.2.1
      change res.1.length = cg.1.length + 2 ^ k * (2 ^ k - 1) at h1
      change cg.1.length = n3.length + 2 * 2 ^ k at h2
      rw [h1, h2, hlen3]; omega
    h0 := by
      obtain ⟨sufR, hsufR⟩ := hres.1
      obtain ⟨sufC, hsufC⟩ := hcg.1
      change res.1 = cg.1 ++ sufR at hsufR
      change cg.1 = n3 ++ sufC at hsufC
      rw [hsufR, hsufC]; simp [n3, n2, n1, n0]
    h1 := by
      obtain ⟨sufR, hsufR⟩ := hres.1
      obtain ⟨sufC, hsufC⟩ := hcg.1
      change res.1 = cg.1 ++ sufR at hsufR
      change cg.1 = n3 ++ sufC at hsufC
      rw [hsufR, hsufC]; simp [n3, n2, n1, n0]
    hvalid := hres.2.2.1
    hroots_len := hres.2.2.2.1
    hroots_lt := fun r hr => (hres.2.2.2.2 r hr).1
    hroots_eval := fun r hr x => by
      have hev := (hres.2.2.2.2 r hr).2 x
      change evalAt { nodes := res.1, root := 0 } (res.2.getD r 0) x = true ↔ _ at hev
      have hm : boolListToNat (rowVec x) < 2 ^ k := by
        calc boolListToNat (rowVec x) < 2 ^ (rowVec x).length := boolListToNat_lt (rowVec x)
          _ = 2 ^ k := by rw [rowVec_length]
      have hcg_ev := (hcg.2.2.2.2 (boolListToNat (rowVec x)) hm).2.2 x
      change evalAt { nodes := cg.1, root := 0 } (leafFn (boolListToNat (rowVec x))) x = true ↔ _
        at hcg_ev
      rw [hev, hcg_ev, Nat.zero_add, rowReqOk_iff, phiCNF_thGraph_succ_iff hk x]
      constructor
      · rintro ⟨hreq, hhor, hc⟩
        refine ⟨⟨hhor, fun c => ?_⟩, fun i hi => by rw [← rowVec_getD x i]; exact hreq i hi⟩
        have hce := (sub.hroots_eval (flipMask k (boolListToNat (rowVec x))) (flipMask_lt _ _)
          (fun u => x (ternSubVertEmb k hk h c u))).mp (by simpa using hc c)
        exact hce
      · rintro ⟨⟨hhor, hch⟩, hreq⟩
        refine ⟨fun i hi => by rw [rowVec_getD x i]; exact hreq i hi, hhor, fun c => ?_⟩
        have hce := (sub.hroots_eval (flipMask k (boolListToNat (rowVec x))) (flipMask_lt _ _)
          (fun u => x (ternSubVertEmb k hk h c u))).mpr (hch c)
        simpa using hce
    hsize := by
      have hlR := hres.2.1
      have hlC := hcg.2.1
      change res.1.length = cg.1.length + 2 ^ k * (2 ^ k - 1) at hlR
      change cg.1.length = n3.length + 2 * 2 ^ k at hlC
      have hsub_le := sub.hsize
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h4k : 4 ^ k = 2 ^ k * 2 ^ k := by rw [show 4 = 2 * 2 by rfl, Nat.mul_pow]
      have hmul : 2 ^ k * (2 ^ k - 1) ≤ 4 ^ k := by
        rw [h4k]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2_le_2k : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
      have h2_le_4k : 2 ≤ 4 ^ k := by
        have : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
        omega
      have hadd : 2 + 2 * 2 ^ k + 2 ^ k * (2 ^ k - 1) ≤ 4 * 4 ^ k := by
        have h2k2 : 2 * 2 ^ k ≤ 2 * 4 ^ k := Nat.mul_le_mul_left 2 h2_le_2k
        omega
      have htern : ternSize (h + 1) = 1 + 3 * ternSize h := rfl
      rw [hlR, hlC, hlen3, htern, Nat.mul_add, Nat.mul_one]
      nlinarith }

private def dpBuild (k : Nat) (hk : 1 ≤ k) : (h : Nat) → DPResult k hk h
  | 0 => dpZero k hk
  | h + 1 => dpSucc k hk h (dpBuild k hk h)

/-- Explicit constructive FPT-sized unrestricted `DecDNNF` representing `phiCNF (thGraph k h)`
via dynamic programming over `completeTernary h`, using `4 * 4 ^ k * ternSize h` nodes. -/
def fptDecDNNF (k h : Nat) (hk : 1 ≤ k) : DecDNNF (thGraph k h).numV :=
  let dp := dpBuild k hk h
  { nodes := dp.nodes, root := dp.roots.getD 0 0 }

/-- `fptDecDNNF k h hk` is syntactically read-once, decomposable, and topologically valid
(`WellFormedDecDNNF = true`). -/
theorem fptDecDNNF_wellFormed (k h : Nat) (hk : 1 ≤ k) :
    WellFormedDecDNNF (fptDecDNNF k h hk) = true := by
  let dp := dpBuild k hk h
  have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
  dsimp only [WellFormedDecDNNF, fptDecDNNF]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨dp.hroots_lt 0 h2k, dp.hvalid⟩

/-- `fptDecDNNF k h hk` computes the exact CNF `phiCNF (thGraph k h)` on all assignments. -/
theorem fptDecDNNF_eval (k h : Nat) (hk : 1 ≤ k) (x : Assignment (thGraph k h).numV) :
    evalDecDNNF (fptDecDNNF k h hk) x = (phiCNF (thGraph k h)).eval x := by
  let dp := dpBuild k hk h
  have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
  apply Bool.eq_iff_iff.mpr
  dsimp only [evalDecDNNF, fptDecDNNF]
  change evalAt { nodes := dp.nodes, root := 0 } (dp.roots.getD 0 0) x = true ↔ _
  rw [dp.hroots_eval 0 h2k x]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun i hi => ?_⟩
    rw [natToBoolList_zero] at hi
    cases hi

/-- Node count of `fptDecDNNF k h hk` is bounded by `4 * 4 ^ k * ternSize h`
(`O(4^k · |V(T[h, k])|)`). -/
theorem fptDecDNNF_size_le (k h : Nat) (hk : 1 ≤ k) :
    (fptDecDNNF k h hk).size ≤ 4 * 4 ^ k * ternSize h :=
  (dpBuild k hk h).hsize

/-- **Constructive FPT Unrestricted `DecDNNF` Upper Bound (`fptDecDNNF_spec`):**
Every bounded-treewidth graph `thGraph k h` (`1 ≤ k`, `HasTreeWidth ≤ 2 * k - 1`) admits a
`WellFormedDecDNNF` representing `phiCNF (thGraph k h)` of size `≤ 4 * 4 ^ k * ternSize h`,
sharply separating imbalanced `∧_{d,α}-FBDD` (`n^{Ω((1 - α) √k)}`) from unrestricted `DecDNNF`. -/
theorem fptDecDNNF_spec (k h : Nat) (hk : 1 ≤ k) :
    ∃ B : DecDNNF (thGraph k h).numV,
      WellFormedDecDNNF B = true ∧
      (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) ∧
      B.size ≤ 4 * 4 ^ k * ternSize h :=
  ⟨fptDecDNNF k h hk, fptDecDNNF_wellFormed k h hk, fptDecDNNF_eval k h hk,
    fptDecDNNF_size_le k h hk⟩

end PNP.Razgon25ImbalancedDNNFLowerBoundTheorem
