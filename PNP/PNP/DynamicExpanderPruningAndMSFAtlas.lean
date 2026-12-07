/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGIKSExpanderRIP1Core
import PNP.BSWWidthSizeAndExpanderRes
import PNP.CGLNPS20DetExpanderDynamicMSFTheorem
import PNP.ExpanderSoSLowerBounds
import PNP.ExpanderSpacePRGINW94Atlas
import PNP.GUV09UnbalancedExpanderCore
import PNP.GrandBarrierSynthesis
import PNP.KRV09CutMatchingExpanderDecompCore
import PNP.SW19ExpanderPruningUnitFlowCore

/-!
# Dynamic Expander Pruning, Balanced Cut Hierarchies, and Static Expander Bridges Atlas

This integration module unites the three dynamic expander-decomposition, online expander-pruning,
and subpolynomial worst-case dynamic minimum spanning forest (`MSF`) cores (`KRV '09`, `SW '19`,
`CGLNPS '20`, and `WN '17` / `NS '17` / `NSW '17`) and establishes direct structural bridges to
five static expander pillars across pseudorandomness, coding/compressed sensing, and proof
complexity (`INW '94` spectral space PRGs, `GUV '09` lossless unbalanced condensers, `BGIKS '08`
`ℓ₁`-RIP sparse recovery, Sum-of-Squares / Sherali–Adams boundary-expander lower bounds, and
Ben-Sasson–Wigderson DAG-Resolution expander lower bounds), using zero direct `Mathlib.*` imports.

1. **Bridge 1 — `INW '94` Spectral Expanders to Cheeger `FlowGraph` Conductance and `SW '19`
   Online Expander Pruning (`Section 1`):**
   - Constructs the symmetrized loop-free undirected flow graph `labelledToFlowGraph G` of any
     `INW94SpectralExpanderCore.LabelledGraph V L`.
   - Proves degree domination `(labelledToFlowGraph G).deg u ≤ |L|` (`labelledToFlowGraph_deg_le`),
     exact cut conservation under `InRegular G` (`labelledToFlowGraph_boundary_eq`), and the
     spectral-to-conductance Cheeger lower bound
     `IsSpectral G lam → lam ≤ 1 → (labelledToFlowGraph G).IsPhiExpander ((1 - lam) / 2)`
     (`isSpectral_implies_flowGraph_phiExpander`).
   - Instantiates this bridge directly on the algebraic `INW '94` `cubeExpander` family
     (`inw94_cubeExpander_online_pruning_bridge`), proving that for every `m` and `t ≥ 1`,
     `labelledToFlowGraph (cubeExpander m (Nat.log 2 m + 1 + t))` has conductance at least
     `(1 - 1 / 2^t) / 2 ≥ 1 / 4` and survives arbitrary adversarial edge-deletion sequences
     within budget under `sw19_online_expander_pruning` with surviving conductance at least
     `(1 - 1 / 2^t) / 12 ≥ 1 / 24`.
2. **Bridge 2 — `GUV '09` and `BGIKS '08` Unbalanced Bipartite Vertex Expanders to Incidence
   `FlowGraph (L ⊕ R)` Cut Lower Bounds (`Section 2`):**
   - Lifts any left-`D`-regular bipartite graph `Γ : L → D → R` to an undirected bipartite
     incidence graph `bipartiteToFlowGraph Γ : FlowGraph (L ⊕ R)` whose edge weights match
     `BGIKSExpanderRIP1Core.expanderMatrix Γ`.
   - Proves exact left degree and volume regularity (`bipartiteToFlowGraph_deg_inl`,
     `bipartiteToFlowGraph_vol_left`) and the vertex-expansion cut lower bound
     `(1 - ε) * |D| * |S| - |T| ≤ (bipartiteToFlowGraph Γ).boundary (S.image Sum.inl ∪ T.image Sum.inr)`
     (`bipartite_expander_flowGraph_boundary_lb`), pairing directly with `GUV '09` Parvaresh–Vardy
     lossless condensers and `BGIKS '08` `RIP-1` / Basis Pursuit sparse recovery
     (`guv09_bgiks08_unbalanced_expander_bridge`).
3. **Bridge 3 — Static Proof-Complexity Boundary Expanders vs. Dynamic Conductance Maintenance
   and Over-Budget Collapse (`Section 3`):**
   - Unites static `2^{Ω(n)}` boundary-expander proof-size lower bounds in Sum-of-Squares,
     Sherali–Adams, and DAG-Resolution (`ExpanderSoSLowerBounds`, `BSWWidthSizeAndExpanderRes`)
     with dynamic `SW '19` conductance preservation under `W_T ≤ φ * totalVol / 20` versus
     over-budget bisection disconnection (`proof_complexity_static_vs_dynamic_pruning_bridge`).
4. **Unconditional Four-Pillar Synthesis and Single Isolated Grand-Barrier Capstone
   (`Section 4`):**
   - `dynamic_expander_pruning_and_msf_atlas` synthesizes all four pillars unconditionally.
   - `dynamic_expander_pruning_and_grand_barrier_capstone` isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to one final
     capstone pairing the unconditional synthesis with `GrandBarrierSynthesis`.

## References

- Rohit Khandekar, Satish Rao, and Umesh Vazirani (2009), *Graph partitioning using single
  commodity flows*, *Journal of the ACM* 56(4):Article 19 (`doi:10.1145/1538902.1538903`).
- Thatchaphol Saranurak and Di Wang (2019), *Expander Decomposition and Pruning: Faster,
  Stronger, and Simpler*, *SODA 2019*, pp. 2616–2635 (`doi:10.1137/1.9781611975482.162`).
- Julia Chuzhoy, Yu Gao, Jason Li, Danupon Nanongkai, Richard Peng, and Thatchaphol Saranurak
  (2020), *A Deterministic Algorithm for Balanced Cut with Applications to Dynamic Connectivity,
  Flows, and Beyond*, *FOCS 2020*, pp. 1158–1167 (`doi:10.1109/FOCS46700.2020.00111`).
- Christian Wulff-Nilsen (2017), *Fully-dynamic minimum spanning forest with improved worst-case
  update time*, *STOC 2017*, pp. 1130–1143 (`doi:10.1145/3055399.3055415`).
- Danupon Nanongkai and Thatchaphol Saranurak (2017), *Dynamic spanning forest with worst-case
  update time: adaptive, Las Vegas, and O(n^{1/2 - ε})-time*, *STOC 2017*, pp. 1122–1129
  (`doi:10.1145/3055399.3055447`).
- Danupon Nanongkai, Thatchaphol Saranurak, and Christian Wulff-Nilsen (2017), *Dynamic Minimum
  Spanning Forest with Subpolynomial Worst-Case Update Time*, *FOCS 2017*, pp. 950–961
  (`doi:10.1109/FOCS.2017.92`).
-/

set_option autoImplicit false

namespace PNP.DynamicExpanderPruningAndMSFAtlas

open Finset
open PNP.KRV09CutMatchingExpanderDecompCore
open PNP.SW19ExpanderPruningUnitFlowCore
open PNP.CGLNPS20DetExpanderDynamicMSFTheorem
open PNP.INW94SpectralExpanderCore

/-! ## Section 1: Bridge 1 — `INW '94` spectral expanders to `FlowGraph` conductance & pruning -/

section SpectralToPruningBridge

-- Expressing a real-cast filter cardinality as an indicator sum without global `simp` scans.
private theorem card_filter_eq_sum_ite {α : Type} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) = ∑ a : α, if P a then (1 : ℝ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> norm_num

/-- Symmetrized loop-free undirected `FlowGraph V` induced by a `LabelledGraph V L`: for `u ≠ v`,
`w u v` averages the directed label multiplicity from `u` to `v` and from `v` to `u`. -/
noncomputable def labelledToFlowGraph {V L : Type} [Fintype L] [DecidableEq V]
    (G : LabelledGraph V L) : FlowGraph V where
  w := fun u v =>
    if u = v then 0
    else (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) +
          ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) / 2
  w_symm := fun u v => by
    by_cases h : u = v
    · subst h; simp only [↓reduceIte]
    · have h' : v ≠ u := Ne.symm h
      simp only [eq_false h, eq_false h', ↓reduceIte]
      ring
  w_nonneg := fun u v => by
    split_ifs
    · exact le_rfl
    · positivity
  w_self := fun u => by simp only [↓reduceIte]

/-- Monotonicity of `IsSpectral G lam` in the spectral bound `lam₁ ≤ lam₂`. -/
theorem isSpectral_mono {V L : Type} [Fintype V] [Fintype L]
    {G : LabelledGraph V L} {lam₁ lam₂ : ℝ}
    (hG : IsSpectral G lam₁) (hle : lam₁ ≤ lam₂) :
    IsSpectral G lam₂ := by
  refine ⟨le_trans hG.1 hle, hG.2.1, fun g hg0 => ?_⟩
  have h1 := hG.2.2 g hg0
  have havg_nn : 0 ≤ avg (fun u => g u ^ 2) := avg_nonneg fun u => sq_nonneg (g u)
  have hsq_le : lam₁ ^ 2 ≤ lam₂ ^ 2 := by nlinarith [hG.1]
  exact le_trans h1 (mul_le_mul_of_nonneg_right hsq_le havg_nn)

-- Partitioning labels `e : L` by target `G.nbr u e = v ∈ A`.
private theorem sum_card_nbr_eq_mem {V L : Type} [Fintype L] [DecidableEq V]
    (G : LabelledGraph V L) (u : V) (A : Finset V) :
    (∑ v ∈ A, ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ)) =
      ((Finset.univ.filter fun e : L => G.nbr u e ∈ A).card : ℝ) := by
  rw [card_filter_eq_sum_ite]
  have hpt : ∀ v : V, ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) =
      ∑ e : L, if G.nbr u e = v then (1 : ℝ) else 0 :=
    fun v => card_filter_eq_sum_ite _
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hmem : G.nbr u e ∈ A
  · simp only [eq_true hmem, ↓reduceIte]
    rw [Finset.sum_eq_single (G.nbr u e)]
    · simp only [↓reduceIte]
    · intro v _ hne
      have hne' : G.nbr u e ≠ v := Ne.symm hne
      simp only [eq_false hne', ↓reduceIte]
    · intro hnot
      exact absurd hmem hnot
  · simp only [eq_false hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hne : G.nbr u e ≠ v := fun hEq => hmem (hEq ▸ hv)
    simp only [eq_false hne, ↓reduceIte]

-- Unnormalized sum form of `InRegular G`: `∑_{u, e} g (G.nbr u e) = |L| * ∑_u g u`.
private theorem inRegular_sum_nbr_eq {V L : Type} [Fintype V] [Fintype L]
    [Nonempty V] [Nonempty L] {G : LabelledGraph V L} (hreg : InRegular G) (g : V → ℝ) :
    (∑ u : V, ∑ e : L, g (G.nbr u e)) = (Fintype.card L : ℝ) * ∑ u : V, g u := by
  have hV : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hL : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : (∑ u : V, (∑ e : L, g (G.nbr u e)) / (Fintype.card L : ℝ)) / (Fintype.card V : ℝ) =
      (∑ u : V, g u) / (Fintype.card V : ℝ) := hreg g
  rw [← Finset.sum_div] at h
  have h1 : (∑ u : V, ∑ e : L, g (G.nbr u e)) / (Fintype.card L : ℝ) = ∑ u : V, g u := by
    have hmul := congrArg (fun x => x * (Fintype.card V : ℝ)) h
    rwa [div_mul_cancel₀ _ (ne_of_gt hV), div_mul_cancel₀ _ (ne_of_gt hV)] at hmul
  have hmul2 := congrArg (fun x => x * (Fintype.card L : ℝ)) h1
  rw [div_mul_cancel₀ _ (ne_of_gt hL)] at hmul2
  linarith

/-- Under `InRegular G`, every vertex degree in `labelledToFlowGraph G` is at most `|L|`
(with the gap accounting solely for removed self-loops). -/
theorem labelledToFlowGraph_deg_le {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [Nonempty V] [Nonempty L] {G : LabelledGraph V L} (hreg : InRegular G) (u : V) :
    (labelledToFlowGraph G).deg u ≤ (Fintype.card L : ℝ) := by
  unfold FlowGraph.deg labelledToFlowGraph
  dsimp only
  have hpt : ∀ v : V,
      (if u = v then (0 : ℝ)
       else (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) +
             ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) / 2) ≤
      (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) +
       ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) / 2 := by
    intro v
    split_ifs
    · positivity
    · exact le_rfl
  have hle := Finset.sum_le_sum (s := Finset.univ) fun v _ => hpt v
  have hout : (∑ v : V, ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ)) =
      (Fintype.card L : ℝ) := by
    rw [sum_card_nbr_eq_mem G u Finset.univ, card_filter_eq_sum_ite]
    have hall : ∀ e : L, (if G.nbr u e ∈ (Finset.univ : Finset V) then (1 : ℝ) else 0) = 1 :=
      fun e => by simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [hall]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hin : (∑ v : V, ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) =
      (Fintype.card L : ℝ) := by
    have hsum := inRegular_sum_nbr_eq hreg (fun x => if x = u then (1 : ℝ) else 0)
    have hrhs : (∑ x : V, if x = u then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte]
      · intro x _ hne; simp only [eq_false hne, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    rw [hrhs, mul_one] at hsum
    have hlhs : (∑ v : V, ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) =
        ∑ v : V, ∑ e : L, if G.nbr v e = u then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun v _ => card_filter_eq_sum_ite _
    rw [hlhs, hsum]
  have hsum_half : (∑ v : V,
      (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) +
       ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) / 2) =
      (Fintype.card L : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hout, hin]
    ring
  linarith

/-- Under `InRegular G`, the volume of any subset `S : Finset V` in `labelledToFlowGraph G`
satisfies `vol S ≤ |L| * |S|`. -/
theorem labelledToFlowGraph_vol_le {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [Nonempty V] [Nonempty L] {G : LabelledGraph V L} (hreg : InRegular G) (S : Finset V) :
    (labelledToFlowGraph G).vol S ≤ (Fintype.card L : ℝ) * (S.card : ℝ) := by
  unfold FlowGraph.vol
  calc (∑ u ∈ S, (labelledToFlowGraph G).deg u)
      ≤ ∑ _u ∈ S, (Fintype.card L : ℝ) :=
        Finset.sum_le_sum fun u _ => labelledToFlowGraph_deg_le hreg u
    _ = (Fintype.card L : ℝ) * (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Under `InRegular G`, the undirected cut boundary `(labelledToFlowGraph G).boundary S`
equals the exact count of directed labelled edges leaving `S` into `Sᶜ`. -/
theorem labelledToFlowGraph_boundary_eq {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [Nonempty V] [Nonempty L] {G : LabelledGraph V L} (hreg : InRegular G) (S : Finset V) :
    (labelledToFlowGraph G).boundary S =
      ∑ u ∈ S, ((Finset.univ.filter fun e : L => G.nbr u e ∈ Sᶜ).card : ℝ) := by
  unfold FlowGraph.boundary FlowGraph.cut labelledToFlowGraph
  dsimp only
  have hno_diag : ∀ u ∈ S, ∀ v ∈ Sᶜ,
      (if u = v then (0 : ℝ)
       else (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) +
             ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) / 2) =
      (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) +
       ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) / 2 := by
    intro u hu v hv
    have hne : u ≠ v := fun hEq => (Finset.mem_compl.mp hv) (hEq ▸ hu)
    simp only [eq_false hne, ↓reduceIte]
  have h1 : (∑ u ∈ S, ∑ v ∈ Sᶜ,
      (if u = v then (0 : ℝ)
       else (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) +
             ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) / 2)) =
      ((∑ u ∈ S, ∑ v ∈ Sᶜ, ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ)) +
       (∑ u ∈ S, ∑ v ∈ Sᶜ, ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ))) / 2 := by
    have hcongr : (∑ u ∈ S, ∑ v ∈ Sᶜ,
        (if u = v then (0 : ℝ)
         else (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) +
               ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) / 2)) =
        ∑ u ∈ S, ∑ v ∈ Sᶜ,
          (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) +
           ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) / 2 :=
      Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hno_diag u hu v hv
    rw [hcongr]
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [h1]
  have hout : (∑ u ∈ S, ∑ v ∈ Sᶜ, ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ)) =
      ∑ u ∈ S, ((Finset.univ.filter fun e : L => G.nbr u e ∈ Sᶜ).card : ℝ) :=
    Finset.sum_congr rfl fun u _ => sum_card_nbr_eq_mem G u Sᶜ
  have hin : (∑ u ∈ S, ∑ v ∈ Sᶜ, ((Finset.univ.filter fun e : L => G.nbr v e = u).card : ℝ)) =
      ∑ v ∈ Sᶜ, ((Finset.univ.filter fun e : L => G.nbr v e ∈ S).card : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => sum_card_nbr_eq_mem G v S
  have hsum_indS : (∑ x : V, if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← card_filter_eq_sum_ite]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hbal : (∑ v ∈ Sᶜ, ((Finset.univ.filter fun e : L => G.nbr v e ∈ S).card : ℝ)) =
      ∑ u ∈ S, ((Finset.univ.filter fun e : L => G.nbr u e ∈ Sᶜ).card : ℝ) := by
    have hregS := inRegular_sum_nbr_eq hreg (fun x => if x ∈ S then (1 : ℝ) else 0)
    rw [hsum_indS] at hregS
    have hlhs : (∑ u : V, ∑ e : L, if G.nbr u e ∈ S then (1 : ℝ) else 0) =
        (∑ u ∈ S, ((Finset.univ.filter fun e : L => G.nbr u e ∈ S).card : ℝ)) +
        (∑ v ∈ Sᶜ, ((Finset.univ.filter fun e : L => G.nbr v e ∈ S).card : ℝ)) := by
      rw [← Finset.sum_add_sum_compl S]
      congr 1
      · exact Finset.sum_congr rfl fun u _ => (card_filter_eq_sum_ite _).symm
      · exact Finset.sum_congr rfl fun v _ => (card_filter_eq_sum_ite _).symm
    rw [hlhs] at hregS
    have hpartS : ∀ u ∈ S,
        ((Finset.univ.filter fun e : L => G.nbr u e ∈ S).card : ℝ) +
        ((Finset.univ.filter fun e : L => G.nbr u e ∈ Sᶜ).card : ℝ) =
        (Fintype.card L : ℝ) := by
      intro u _
      rw [card_filter_eq_sum_ite, card_filter_eq_sum_ite, ← Finset.sum_add_distrib]
      have h1 : ∀ e : L,
          ((if G.nbr u e ∈ S then (1 : ℝ) else 0) +
           (if G.nbr u e ∈ Sᶜ then (1 : ℝ) else 0)) = 1 := by
        intro e
        by_cases he : G.nbr u e ∈ S
        · have hnc : G.nbr u e ∉ Sᶜ := fun hc => (Finset.mem_compl.mp hc) he
          simp only [eq_true he, eq_false hnc, ↓reduceIte]; ring
        · have hc : G.nbr u e ∈ Sᶜ := Finset.mem_compl.mpr he
          simp only [eq_false he, eq_true hc, ↓reduceIte]; ring
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsum_part : (∑ u ∈ S, ((Finset.univ.filter fun e : L => G.nbr u e ∈ S).card : ℝ)) +
        (∑ u ∈ S, ((Finset.univ.filter fun e : L => G.nbr u e ∈ Sᶜ).card : ℝ)) =
        (Fintype.card L : ℝ) * (S.card : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpartS,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  rw [hout, hin, hbal]
  ring

-- Conductance lower bound on a subset `T` already satisfying `T.card ≤ Tᶜ.card`.
private theorem isSpectral_boundary_small_side {V L : Type}
    [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
    {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (hlam1 : lam ≤ 1)
    (T : Finset V) (hT_card_le : T.card ≤ Tᶜ.card) :
    ((1 - lam) / 2) * ((Fintype.card L : ℝ) * (T.card : ℝ)) ≤
      (labelledToFlowGraph G).boundary T := by
  have hreg : InRegular G := hG.2.1
  have hmix : HasMixing G lam := expander_mixing_lemma hG
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hL_pos : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  let indT : V → ℝ := fun u => if u ∈ T then 1 else 0
  let p : ℝ := avg indT
  have hp_eq : p = (T.card : ℝ) / (Fintype.card V : ℝ) := by
    change (∑ u : V, if u ∈ T then (1 : ℝ) else 0) / (Fintype.card V : ℝ) = _
    congr 1
    rw [← card_filter_eq_sum_ite]
    congr 2
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hp_nn : 0 ≤ p := by rw [hp_eq]; positivity
  have hp_half : p ≤ 1 / 2 := by
    rw [hp_eq, div_le_iff₀ hV_pos]
    have hsum_card : T.card + Tᶜ.card = Fintype.card V := Finset.card_add_card_compl T
    have h2T : 2 * T.card ≤ Fintype.card V := by omega
    have h2T_real : (2 : ℝ) * (T.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2T
    linarith
  let h : V → ℝ := fun u => indT u - p
  have havg_h : avg h = 0 := by
    change avg (fun u => indT u - p) = 0
    rw [avg_sub, avg_const]
    exact sub_self p
  have havg_h2 : avg (fun u => h u ^ 2) = p * (1 - p) := by
    have hpt : ∀ u : V, h u ^ 2 = (1 - 2 * p) * indT u + p ^ 2 := by
      intro u
      change ((if u ∈ T then (1 : ℝ) else 0) - p) ^ 2 =
        (1 - 2 * p) * (if u ∈ T then (1 : ℝ) else 0) + p ^ 2
      split_ifs <;> ring
    simp_rw [hpt]
    rw [avg_add, avg_const_mul, avg_const]
    change (1 - 2 * p) * p + p ^ 2 = p * (1 - p)
    ring
  have hp1p_nn : 0 ≤ p * (1 - p) := mul_nonneg hp_nn (by linarith)
  have hedge_h : avg (fun u => avg (fun e => h u * h (G.nbr u e))) =
      avg (fun u => avg (fun e => indT u * indT (G.nbr u e))) - p ^ 2 := by
    have hpt : ∀ (u : V) (e : L),
        h u * h (G.nbr u e) =
        (indT u * indT (G.nbr u e) - p * indT u) + (-p * indT (G.nbr u e) + p ^ 2) := by
      intro u e; change (indT u - p) * (indT (G.nbr u e) - p) = _; ring
    simp_rw [hpt, avg_add, avg_sub]
    have h1 : avg (fun u => avg (fun _e : L => p * indT u)) = p ^ 2 := by
      have inner_c : (fun u => avg (fun _e : L => p * indT u)) = fun u => p * indT u := by
        funext u; exact avg_const _
      rw [inner_c, avg_const_mul]
      change p * p = p ^ 2; ring
    have h2 : avg (fun u => avg (fun e : L => -p * indT (G.nbr u e))) = -(p ^ 2) := by
      have inner_w : (fun u => avg (fun e : L => -p * indT (G.nbr u e))) =
          fun u => -p * walk G indT u := by
        funext u; exact avg_const_mul (-p) _
      rw [inner_w, avg_const_mul, hreg indT]
      change -p * p = -(p ^ 2); ring
    have h3 : avg (fun _u : V => avg (fun _e : L => p ^ 2)) = p ^ 2 := by
      have inner_c : (fun _u : V => avg (fun _e : L => p ^ 2)) = fun _u : V => p ^ 2 := by
        funext _; exact avg_const _
      rw [inner_c, avg_const]
    rw [h1, h2, h3]
    ring
  have hmix_hh := hmix h h
  rw [havg_h, mul_zero, sub_zero, havg_h2, mul_assoc, Real.mul_self_sqrt hp1p_nn, hedge_h]
    at hmix_hh
  have hstay_le : avg (fun u => avg (fun e => indT u * indT (G.nbr u e))) ≤
      p ^ 2 + lam * (p * (1 - p)) := by
    have habs := le_abs_self (avg (fun u => avg (fun e => indT u * indT (G.nbr u e))) - p ^ 2)
    linarith
  let indTc : V → ℝ := fun u => if u ∈ Tᶜ then 1 else 0
  have hpart_ind : avg (fun u => avg (fun e => indT u * indT (G.nbr u e))) +
      avg (fun u => avg (fun e => indT u * indTc (G.nbr u e))) = p := by
    rw [← avg_add]
    have hinner : (fun u => avg (fun e => indT u * indT (G.nbr u e)) +
        avg (fun e => indT u * indTc (G.nbr u e))) = indT := by
      funext u
      rw [← avg_add]
      have hpt : (fun e : L => indT u * indT (G.nbr u e) + indT u * indTc (G.nbr u e)) =
          fun _e : L => indT u := by
        funext e
        change (indT u) * (if G.nbr u e ∈ T then (1 : ℝ) else 0) +
          (indT u) * (if G.nbr u e ∈ Tᶜ then (1 : ℝ) else 0) = indT u
        by_cases he : G.nbr u e ∈ T
        · have hnc : G.nbr u e ∉ Tᶜ := fun hc => (Finset.mem_compl.mp hc) he
          simp only [eq_true he, eq_false hnc, ↓reduceIte]; ring
        · have hc : G.nbr u e ∈ Tᶜ := Finset.mem_compl.mpr he
          simp only [eq_false he, eq_true hc, ↓reduceIte]; ring
      rw [hpt, avg_const]
    rw [hinner]
  have hbd_avg : avg (fun u => avg (fun e => indT u * indTc (G.nbr u e))) =
      (labelledToFlowGraph G).boundary T / ((Fintype.card V : ℝ) * (Fintype.card L : ℝ)) := by
    rw [labelledToFlowGraph_boundary_eq hreg T]
    change (∑ u : V, (∑ e : L, indT u * indTc (G.nbr u e)) / (Fintype.card L : ℝ)) /
        (Fintype.card V : ℝ) = _
    rw [← Finset.sum_div, div_div, mul_comm (Fintype.card L : ℝ) (Fintype.card V : ℝ)]
    congr 1
    rw [← Finset.sum_add_sum_compl T]
    have hcompl_zero : ∑ u ∈ Tᶜ, (∑ e : L, indT u * indTc (G.nbr u e)) = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun e _ => ?_
      have hnot : u ∉ T := Finset.mem_compl.mp hu
      change (if u ∈ T then (1 : ℝ) else 0) * indTc (G.nbr u e) = 0
      simp only [eq_false hnot, ↓reduceIte, zero_mul]
    rw [hcompl_zero, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_eq : indT u = 1 := by
      change (if u ∈ T then (1 : ℝ) else 0) = 1
      simp only [eq_true hu, ↓reduceIte]
    simp_rw [hu_eq, one_mul]
    exact (card_filter_eq_sum_ite (fun e : L => G.nbr u e ∈ Tᶜ)).symm
  have hcross_ge : ((1 - lam) / 2) * p ≤
      avg (fun u => avg (fun e => indT u * indTc (G.nbr u e))) := by
    have h1 : (1 - lam) * (p * (1 - p)) ≤
        avg (fun u => avg (fun e => indT u * indTc (G.nbr u e))) := by linarith
    have h2 : ((1 - lam) / 2) * p ≤ (1 - lam) * (p * (1 - p)) := by
      have h1mlam : 0 ≤ (1 - lam) * p := mul_nonneg (by linarith) hp_nn
      have h1mp : (1 / 2 : ℝ) ≤ 1 - p := by linarith
      calc ((1 - lam) / 2) * p
          = ((1 - lam) * p) * (1 / 2) := by ring
        _ ≤ ((1 - lam) * p) * (1 - p) := mul_le_mul_of_nonneg_left h1mp h1mlam
        _ = (1 - lam) * (p * (1 - p)) := by ring
    exact le_trans h2 h1
  rw [hbd_avg, hp_eq] at hcross_ge
  have hVL_pos : 0 < (Fintype.card V : ℝ) * (Fintype.card L : ℝ) := mul_pos hV_pos hL_pos
  have hmul := mul_le_mul_of_nonneg_right hcross_ge (le_of_lt hVL_pos)
  have hrhs : (labelledToFlowGraph G).boundary T /
      ((Fintype.card V : ℝ) * (Fintype.card L : ℝ)) *
      ((Fintype.card V : ℝ) * (Fintype.card L : ℝ)) =
      (labelledToFlowGraph G).boundary T :=
    div_mul_cancel₀ _ (ne_of_gt hVL_pos)
  have hlhs : (1 - lam) / 2 * ((T.card : ℝ) / (Fintype.card V : ℝ)) *
      ((Fintype.card V : ℝ) * (Fintype.card L : ℝ)) =
      ((1 - lam) / 2) * ((Fintype.card L : ℝ) * (T.card : ℝ)) := by
    calc (1 - lam) / 2 * ((T.card : ℝ) / (Fintype.card V : ℝ)) *
          ((Fintype.card V : ℝ) * (Fintype.card L : ℝ))
        = ((1 - lam) / 2 * (Fintype.card L : ℝ)) *
          (((T.card : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) := by ring
      _ = ((1 - lam) / 2 * (Fintype.card L : ℝ)) * (T.card : ℝ) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hV_pos)]
      _ = ((1 - lam) / 2) * ((Fintype.card L : ℝ) * (T.card : ℝ)) := by ring
  linarith

/-- **Spectral-to-Conductance Cheeger Bridge (`isSpectral_implies_flowGraph_phiExpander`):**
Every `lam`-spectral `LabelledGraph V L` with `lam ≤ 1` induces an undirected `FlowGraph V`
with conductance at least `(1 - lam) / 2` (`IsPhiExpander ((1 - lam) / 2)`). -/
theorem isSpectral_implies_flowGraph_phiExpander {V L : Type}
    [Fintype V] [DecidableEq V] [Fintype L] [Nonempty V] [Nonempty L]
    {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) :
    (labelledToFlowGraph G).IsPhiExpander ((1 - lam) / 2) := by
  have hphi_nn : 0 ≤ (1 - lam) / 2 := by linarith
  refine ⟨hphi_nn, fun S => ?_⟩
  by_cases hcard : S.card ≤ Sᶜ.card
  · have hbd := isSpectral_boundary_small_side hG hlam1 S hcard
    have hvol : min ((labelledToFlowGraph G).vol S) ((labelledToFlowGraph G).vol Sᶜ) ≤
        (Fintype.card L : ℝ) * (S.card : ℝ) :=
      le_trans (min_le_left _ _) (labelledToFlowGraph_vol_le hG.2.1 S)
    exact le_trans (mul_le_mul_of_nonneg_left hvol hphi_nn) hbd
  · have hcard' : Sᶜ.card ≤ Sᶜᶜ.card := by
      rw [compl_compl]; omega
    have hbd := isSpectral_boundary_small_side hG hlam1 Sᶜ hcard'
    rw [(labelledToFlowGraph G).boundary_compl S] at hbd
    have hvol : min ((labelledToFlowGraph G).vol S) ((labelledToFlowGraph G).vol Sᶜ) ≤
        (Fintype.card L : ℝ) * (Sᶜ.card : ℝ) :=
      le_trans (min_le_right _ _) (labelledToFlowGraph_vol_le hG.2.1 Sᶜ)
    exact le_trans (mul_le_mul_of_nonneg_left hvol hphi_nn) hbd

/-- **Bridge 1 Theorem (`inw94_cubeExpander_online_pruning_bridge`):**
For every dimension `m : ℕ` and spectral parameter `t ≥ 1`, the explicit `INW '94` algebraic
expander `G_inw = cubeExpander m (Nat.log 2 m + 1 + t)` satisfies:
1. Its symmetrized `FlowGraph` is a `φ_t`-expander with `φ_t = (1 - 1 / 2^t) / 2 ≥ 1 / 4`;
2. Under any adversarial edge-deletion sequence `ds` within budget
   `deletedPrefixWeight ds ds.length ≤ φ_t * totalVol / 20`, `SW '19` online expander pruning
   maintains a monotone nested pruned sequence `P_0 = ∅ ⊆ ... ⊆ P_T` whose surviving induced
   subgraph retains conductance at least `φ_t / 6 ≥ 1 / 24`. -/
theorem inw94_cubeExpander_online_pruning_bridge (m t : ℕ) (ht : 1 ≤ t) :
    let ℓ := Nat.log 2 m + 1 + t
    let H := labelledToFlowGraph (cubeExpander m ℓ)
    let φ : ℝ := (1 - 1 / (2 : ℝ) ^ t) / 2
    1 / 4 ≤ φ ∧ φ ≤ 1 ∧
    H.IsPhiExpander φ ∧
    (∀ ds : List (EdgeDeletion (Cube m)),
      (∀ u v, (deletedPrefixGraph ds ds.length).w u v ≤ H.w u v) →
      deletedPrefixWeight ds ds.length ≤ φ * H.totalVol / 20 →
      ∃ (P : Fin (ds.length + 1) → Finset (Cube m))
        (hD : ∀ i : Fin (ds.length + 1), ∀ u v, (deletedPrefixGraph ds i.val).w u v ≤ H.w u v),
        P ⟨0, Nat.zero_lt_succ _⟩ = ∅ ∧
        (∀ i j : Fin (ds.length + 1), i.val ≤ j.val → P i ⊆ P j) ∧
        (∀ i : Fin (ds.length + 1),
          H.vol (P i) ≤ (8 / φ) * deletedPrefixWeight ds i.val ∧
          H.boundary (P i) ≤ 4 * deletedPrefixWeight ds i.val ∧
          (H.subGraph (deletedPrefixGraph ds i.val) (hD i)).IsInducedPhiExpander
            (P i)ᶜ (φ / 6))) := by
  intro ℓ H φ
  have hspec_pair := exists_cube_expander_small_lambda m t
  have hspec_2t : IsSpectral (cubeExpander m ℓ) (1 / (2 : ℝ) ^ t) :=
    isSpectral_mono hspec_pair.1 hspec_pair.2.1
  have h2t_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
    have hnat : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    have hreal : ((2 ^ 1 : ℕ) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [pow_one, Nat.cast_pow, Nat.cast_ofNat] using hreal
  have hinv_le_half : 1 / (2 : ℝ) ^ t ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h2t_ge2
  have hinv_nn : 0 ≤ 1 / (2 : ℝ) ^ t := by positivity
  have hφ_ge : 1 / 4 ≤ φ := by change (1 / 4 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ t) / 2; linarith
  have hφ_le1 : φ ≤ 1 := by change (1 - 1 / (2 : ℝ) ^ t) / 2 ≤ 1; linarith
  have hφ_pos : 0 < φ := by linarith
  have hexp : H.IsPhiExpander φ :=
    isSpectral_implies_flowGraph_phiExpander hspec_2t (by linarith)
  refine ⟨hφ_ge, hφ_le1, hexp, fun ds hdom hbud => ?_⟩
  exact sw19_online_expander_pruning H hφ_pos hφ_le1 hexp ds hdom hbud

end SpectralToPruningBridge

/-! ## Section 2: Bridge 2 — `GUV '09` & `BGIKS '08` unbalanced expanders to `FlowGraph (L ⊕ R)` -/

section UnbalancedBipartiteBridge

/-- Undirected bipartite incidence `FlowGraph (L ⊕ R)` induced by a left-`D`-regular bipartite
neighbor map `Γ : L → D → R`, with cross-edge weights matching
`BGIKSExpanderRIP1Core.expanderMatrix Γ`. -/
def bipartiteToFlowGraph {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) : FlowGraph (L ⊕ R) where
  w := fun u v =>
    match u, v with
    | Sum.inl x, Sum.inr y => ((Finset.univ.filter fun d : D => Γ x d = y).card : ℝ)
    | Sum.inr y, Sum.inl x => ((Finset.univ.filter fun d : D => Γ x d = y).card : ℝ)
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inr _, Sum.inr _ => 0
  w_symm := fun u v => by cases u <;> cases v <;> rfl
  w_nonneg := fun u v => by cases u <;> cases v <;> positivity
  w_self := fun u => by cases u <;> rfl

/-- Exact left-degree regularity of `bipartiteToFlowGraph Γ`: every left vertex `Sum.inl x` has
degree `|D|`. -/
theorem bipartiteToFlowGraph_deg_inl {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [DecidableEq R]
    (Γ : L → D → R) (x : L) :
    (bipartiteToFlowGraph Γ).deg (Sum.inl x) = (Fintype.card D : ℝ) := by
  unfold FlowGraph.deg bipartiteToFlowGraph
  dsimp only
  rw [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add]
  have hcard : ∀ y : R,
      ((Finset.univ.filter fun d : D => Γ x d = y).card : ℝ) =
      ∑ d : D, if Γ x d = y then (1 : ℝ) else 0 :=
    fun _ => card_filter_eq_sum_ite _
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hpt : ∀ d : D, (∑ y : R, if Γ x d = y then (1 : ℝ) else 0) = 1 := fun d => by
    rw [Finset.sum_eq_single (Γ x d)]
    · simp only [↓reduceIte]
    · intro y _ hne; have hne' : Γ x d ≠ y := Ne.symm hne; simp only [eq_false hne', ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ (Γ x d)) hnot
  simp_rw [hpt]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Exact volume of any lifted left vertex subset `S.image Sum.inl` in `bipartiteToFlowGraph Γ`. -/
theorem bipartiteToFlowGraph_vol_left {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [DecidableEq L] [DecidableEq R]
    (Γ : L → D → R) (S : Finset L) :
    (bipartiteToFlowGraph Γ).vol (S.image Sum.inl) = (Fintype.card D : ℝ) * (S.card : ℝ) := by
  unfold FlowGraph.vol
  rw [Finset.sum_image fun x _ y _ h => Sum.inl.inj h]
  simp_rw [bipartiteToFlowGraph_deg_inl]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Bipartite Vertex-Expander Cut Lower Bound (`bipartite_expander_flowGraph_boundary_lb`):**
If `Γ : L → D → R` is a `(K, (1 - ε) * |D|)`-vertex expander (`BGIKSExpanderRIP1Core.IsVertexExpander`),
then for every left subset `S : Finset L` with `S.card ≤ K` and every right subset `T : Finset R`,
the undirected cut boundary of `S.image Sum.inl ∪ T.image Sum.inr` in `bipartiteToFlowGraph Γ`
is at least `(1 - ε) * |D| * |S| - |T|`. -/
theorem bipartite_expander_flowGraph_boundary_lb {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [DecidableEq L] [DecidableEq R]
    {Γ : L → D → R} {K : Nat} {ε : ℚ}
    (hexp : PNP.BGIKSExpanderRIP1Core.IsVertexExpander Γ K ((1 - ε) * (Fintype.card D : ℚ)))
    {S : Finset L} (hSK : S.card ≤ K) (T : Finset R) :
    (1 - (ε : ℝ)) * (Fintype.card D : ℝ) * (S.card : ℝ) - (T.card : ℝ) ≤
      (bipartiteToFlowGraph Γ).boundary (S.image Sum.inl ∪ T.image Sum.inr) := by
  let U : Finset (L ⊕ R) := S.image Sum.inl ∪ T.image Sum.inr
  let N_out : Finset R := PNP.BGIKSExpanderRIP1Core.neighborSet Γ S \ T
  have hsub_compl : N_out.image Sum.inr ⊆ Uᶜ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
    have hrNotT : r ∉ T := (Finset.mem_sdiff.mp hr).2
    refine Finset.mem_compl.mpr fun hmemU => ?_
    rcases Finset.mem_union.mp hmemU with hl | hr'
    · rcases Finset.mem_image.mp hl with ⟨x, _, hEq⟩
      cases hEq
    · rcases Finset.mem_image.mp hr' with ⟨r', hr'T, hEq⟩
      exact hrNotT ((Sum.inr.inj hEq) ▸ hr'T)
  have hhit : ∀ r ∈ N_out, (1 : ℝ) ≤ ∑ u ∈ U, (bipartiteToFlowGraph Γ).w u (Sum.inr r) := by
    intro r hr
    have hrN : r ∈ PNP.BGIKSExpanderRIP1Core.neighborSet Γ S := (Finset.mem_sdiff.mp hr).1
    obtain ⟨x, hxS, d, hxd⟩ := (PNP.BGIKSExpanderRIP1Core.mem_neighborSet_iff Γ S r).mp hrN
    have hxU : (Sum.inl x : L ⊕ R) ∈ U :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hxS)
    have hd_mem : d ∈ (Finset.univ.filter fun d' : D => Γ x d' = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, hxd⟩
    have hcard_ge1 : 1 ≤ (Finset.univ.filter fun d' : D => Γ x d' = r).card :=
      Finset.card_pos.mpr ⟨d, hd_mem⟩
    have hw_ge1 : (1 : ℝ) ≤ (bipartiteToFlowGraph Γ).w (Sum.inl x) (Sum.inr r) := by
      unfold bipartiteToFlowGraph; dsimp only
      exact_mod_cast hcard_ge1
    exact le_trans hw_ge1
      (Finset.single_le_sum (fun u _ => (bipartiteToFlowGraph Γ).w_nonneg u (Sum.inr r)) hxU)
  have hbd_ge_Nout : (N_out.card : ℝ) ≤ (bipartiteToFlowGraph Γ).boundary U := by
    unfold FlowGraph.boundary FlowGraph.cut
    rw [Finset.sum_comm]
    calc (N_out.card : ℝ)
        = ∑ _r ∈ N_out, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ r ∈ N_out, ∑ u ∈ U, (bipartiteToFlowGraph Γ).w u (Sum.inr r) :=
          Finset.sum_le_sum hhit
      _ = ∑ v ∈ N_out.image Sum.inr, ∑ u ∈ U, (bipartiteToFlowGraph Γ).w u v := by
          rw [Finset.sum_image fun a _ b _ h => Sum.inr.inj h]
      _ ≤ ∑ v ∈ Uᶜ, ∑ u ∈ U, (bipartiteToFlowGraph Γ).w u v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_compl fun v _ _ =>
            Finset.sum_nonneg fun u _ => (bipartiteToFlowGraph Γ).w_nonneg u v
  have hcard_sdiff_nat :
      (PNP.BGIKSExpanderRIP1Core.neighborSet Γ S).card ≤ N_out.card + T.card := by
    have hsub : PNP.BGIKSExpanderRIP1Core.neighborSet Γ S ⊆ N_out ∪ T := by
      intro r hr
      by_cases hrT : r ∈ T
      · exact Finset.mem_union_right _ hrT
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr, hrT⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le N_out T)
  have hcard_sdiff :
      ((PNP.BGIKSExpanderRIP1Core.neighborSet Γ S).card : ℝ) - (T.card : ℝ) ≤ (N_out.card : ℝ) := by
    have hreal : ((PNP.BGIKSExpanderRIP1Core.neighborSet Γ S).card : ℝ) ≤
        (N_out.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hcard_sdiff_nat
    linarith
  have hexp_rat := hexp S hSK
  have hexp_real : (1 - (ε : ℝ)) * (Fintype.card D : ℝ) * (S.card : ℝ) ≤
      ((PNP.BGIKSExpanderRIP1Core.neighborSet Γ S).card : ℝ) := by
    exact_mod_cast hexp_rat
  linarith

/-- **Bridge 2 Theorem (`guv09_bgiks08_unbalanced_expander_bridge`):**
Unites:
1. The `GUV '09` exact equivalence between `(K, (1 - ε) * |D|)`-unbalanced vertex expansion and
   flat `ε`-lossless condensing (`GUV09UnbalancedExpanderCore.guv09_expander_iff_flat_lossless_condenser`);
2. The `BGIKS '08` unbalanced vertex-expander `RIP-1` and signed `ℓ₁`-Null Space Property /
   Basis Pursuit sparse-recovery pipeline (`bgiks08_expander_rip1`, `bgiks08_expander_signed_l1_nsp`)
   paired with our bipartite incidence `FlowGraph (L ⊕ R)` cut lower bound
   (`bipartite_expander_flowGraph_boundary_lb`);
3. The `Ω(k²)` binary `{0, 1}` `ℓ₂` `RIP-2` measurement barrier (`zeroOne_l2_rip_omega_k_sq`). -/
theorem guv09_bgiks08_unbalanced_expander_bridge :
    -- (1) GUV '09 unbalanced vertex expansion ↔ flat lossless condenser equivalence
    (∀ {L D R : Type} [Fintype L] [Fintype D] [Fintype R] [Nonempty D]
      [DecidableEq L] [DecidableEq R] (Γ : L → D → R) {K : Nat} {ε : ℚ}
      (hK : 1 ≤ K), K * Fintype.card D ≤ Fintype.card R →
      ((∀ S : Finset L, S.card = K →
          ((1 - ε) * (Fintype.card D : ℚ)) * (K : ℚ) ≤
            ((PNP.GUV09UnbalancedExpanderCore.neighborSet Γ S).card : ℚ)) ↔
       (∀ (S : Finset L) (hScard : S.card = K),
          ∃ Z : PNP.NisanZuckermanExtractorCore.Dist R,
            PNP.NisanZuckermanExtractorCore.HasMaxProb Z
              ((1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ))) ∧
            PNP.NisanZuckermanExtractorCore.tvDist
              (PNP.GUV09UnbalancedExpanderCore.condenseOutput Γ
                (PNP.GUV09UnbalancedExpanderCore.unifOn S
                  (Finset.card_pos.mp
                    (Nat.lt_of_lt_of_le Nat.zero_lt_one (hScard.symm ▸ hK))))) Z ≤ ε))) ∧
    -- (2) BGIKS '08 vertex expansion → RIP-1 + signed ℓ₁-NSP + FlowGraph (L ⊕ R) cut bound
    (∀ {L D R : Type} [Fintype L] [Fintype D] [Fintype R] [DecidableEq L] [DecidableEq R]
      (Γ : L → D → R) (k : Nat) (ε : ℚ),
      0 < Fintype.card D → 0 ≤ ε → ε < 1 / 6 →
      PNP.BGIKSExpanderRIP1Core.IsVertexExpander Γ (2 * k)
        ((1 - ε) * (Fintype.card D : ℚ)) →
      PNP.BGIKSExpanderRIP1Core.HasRIP1
        (PNP.BGIKSExpanderRIP1Core.expanderMatrix Γ) (2 * k) (ε : ℝ) (Fintype.card D : ℝ) ∧
      PNP.BGIKSExpanderRIP1Core.HasSignedL1NSP
        (PNP.BGIKSExpanderRIP1Core.expanderMatrix Γ) k (2 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
      ∀ (S : Finset L) (T : Finset R), S.card ≤ 2 * k →
        (1 - (ε : ℝ)) * (Fintype.card D : ℝ) * (S.card : ℝ) - (T.card : ℝ) ≤
          (bipartiteToFlowGraph Γ).boundary (S.image Sum.inl ∪ T.image Sum.inr)) ∧
    -- (3) Binary `{0, 1}` `ℓ₂` RIP-2 `Ω(k²)` measurement barrier (`zeroOne_l2_rip_omega_k_sq`)
    (∀ {m n k : Nat} (B : Fin m → Fin n → ℝ)
      (h01 : PNP.BGIKSExpanderRIP1Core.IsZeroOneMatrix B)
      (hk2 : 2 ≤ k) (hkn : k ≤ n) {δ s : ℝ},
      0 ≤ δ → δ < 1 → 0 < s →
      PNP.BGIKSExpanderRIP1Core.HasRIP2 B k δ s →
      n * PNP.BGIKSExpanderRIP1Core.dMin B (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans hk2 hkn)) ≥ k * m →
      (1 - δ) ^ 2 * ((k - 1 : Nat) : ℝ) ^ 2 ≤ 2 * δ * (1 + δ) * (m : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L D R _ _ _ _ _ _ Γ K ε hK hcap
    exact PNP.GUV09UnbalancedExpanderCore.guv09_expander_iff_flat_lossless_condenser Γ hK hcap
  · intro L D R _ _ _ _ _ Γ k ε hD hε0 hε16 hexp
    refine ⟨PNP.BGIKSExpanderRIP1Core.bgiks08_expander_rip1 hε0 hexp,
      (PNP.BGIKSExpanderRIP1Core.bgiks08_expander_signed_l1_nsp hD hε0 hε16 hexp).1,
      fun S T hS => bipartite_expander_flowGraph_boundary_lb hexp hS T⟩
  · intro m n k B h01 hk2 hkn δ s hδ0 hδ1 hs hrip hguard
    exact (PNP.BGIKSExpanderRIP1Core.zeroOne_l2_rip_omega_k_sq
      B h01 hk2 hkn hδ0 hδ1 hs hrip hguard).2.2

end UnbalancedBipartiteBridge

/-! ## Section 3: Bridge 3 — Static proof-complexity expanders vs. dynamic online pruning -/

section ProofComplexityVsDynamicPruning

/-- **Bridge 3 Theorem (`proof_complexity_static_vs_dynamic_pruning_bridge`):**
Contrasts static boundary-expander `2^{Ω(n)}` proof-complexity lower bounds across Sum-of-Squares
(`ExpanderSoSLowerBounds.expander_sos_exp_monomial_size_lb`), Sherali–Adams
(`ExpanderSoSLowerBounds.expander_sa_exp_size_lb`), and DAG-Resolution
(`BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb`) with dynamic `SW '19`
conductance preservation (`Φ ≥ φ / 6` on `V \ P_t` within the `W_T ≤ φ * totalVol / 20` deletion
budget) versus over-budget bisection collapse (`sw19_circ12_overbudget_decide_witness`). -/
theorem proof_complexity_static_vs_dynamic_pruning_bridge :
    -- (1) Exponential Sum-of-Squares monomial/size lower bound on boundary-expander `𝔽₂` systems
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n → ∀ b : Fin (2 * n) → Bool,
      (∀ x : Fin n → Bool,
        PNP.ExtendedFregeTFNPWitnessing.f2MatVec
          (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
      (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
        (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : PNP.SumOfSquaresCoreAndDuality.SoSProof
          (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
            (PNP.ABSRWGenerator.explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
    -- (2) Exponential Sherali–Adams size lower bound on boundary-expander `𝔽₂` systems
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n → ∀ b : Fin (2 * n) → Bool,
      (∀ x : Fin n → Bool,
        PNP.ExtendedFregeTFNPWitnessing.f2MatVec
          (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
      (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
        (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : PNP.SheraliAdamsCore.SAProof
          (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
            (PNP.ABSRWGenerator.explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
    -- (3) Exponential DAG-Resolution lower bounds across expander `k`-CNF families
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.BoundaryExpanderKCNFCore.expanderMod3CNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size)) ∧
    -- (4) Within-budget `SW '19` conductance survival vs. over-budget `C_12` bisection collapse
    ((∑ u ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)),
        ∑ v ∈ ({6, 7, 8, 9, 10, 11} : Finset (Fin 12)),
          if circ12Del1Adj u v then 1 else 0) = 12 ∧
     (∑ u ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)),
        ∑ v ∈ ({6, 7, 8, 9, 10, 11} : Finset (Fin 12)),
          if circ12DelBisectAdj u v then 1 else 0) = 0) :=
  ⟨PNP.ExpanderSoSLowerBounds.expander_sos_exp_monomial_size_lb,
   PNP.ExpanderSoSLowerBounds.expander_sa_exp_size_lb,
   PNP.BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb,
   ⟨sw19_circ12_overbudget_decide_witness.2.2.2.2.1,
    sw19_circ12_overbudget_decide_witness.2.2.2.2.2.2.1⟩⟩

end ProofComplexityVsDynamicPruning

/-! ## Section 4: Unconditional four-pillar synthesis and isolated grand-barrier capstone -/

section FourPillarSynthesisAndCapstone

/-- **Unconditional Four-Pillar Dynamic Expander Pruning and MSF Atlas
(`dynamic_expander_pruning_and_msf_atlas`):**
Zero-assumption synthesis uniting:
1. **Pillar I (`KRV '09`):** `O(log² n)` cut-matching potential decay, recursive `O(φ m log m)`
   expander decomposition, and `Fin 4` `C_4` `decide` witness;
2. **Pillar II (`SW '19`):** Deterministic online expander pruning (`Φ_surv ≥ φ / 6`,
   `vol(P_t) ≤ (8 / φ) W_t`, `boundary(P_t) ≤ 4 W_t`, monotone nested `P_0 ⊆ ... ⊆ P_T`),
   and `K_6` / `C_12` `decide` witnesses;
3. **Pillar III (`CGLNPS '20` & `WN '17` / `NS '17` / `NSW '17`):** Subpolynomial
   `2^{O(√(log n log log n))} < n^{1/2 - δ}` dominance, MSF threshold subforest equivalence,
   double-buffered worst-case de-amortization, and `Fin 6` adaptive bridge-replacement MSF
   `decide` witness;
4. **Pillar IV (Static-to-Dynamic Bridges):** `INW '94` spectral `cubeExpander` → Cheeger
   conductance → `SW '19` online pruning, `GUV '09` + `BGIKS '08` unbalanced vertex-expander
   `RIP-1` / `FlowGraph (L ⊕ R)` cut bounds, and `SoS` / `SA` / `DAG-Res` static vs. dynamic
   pruning contrast. -/
theorem dynamic_expander_pruning_and_msf_atlas :
    -- Pillar I: KRV '09 cut-matching round ceiling & recursive expander decomposition
    ((∀ {n T : ℕ} {c : ℝ}, 2 ≤ n → 0 < c →
        (2 * Real.log (n : ℝ) ^ 2 + Real.log 16 * Real.log (n : ℝ)) / c ≤ (T : ℝ) →
        ((n : ℝ) - 1) * Real.exp (-(c / Real.log (n : ℝ)) * (T : ℝ)) ≤ 1 / (16 * (n : ℝ))) ∧
     (∀ {V : Type} [Fintype V] [DecidableEq V] (G : FlowGraph V) {φ : ℝ},
        0 < φ → (∀ u v, G.w u v = 0 ∨ 1 ≤ G.w u v) →
        ∃ D : ExpanderDecomp G φ,
          D.interCut ≤ (φ / Real.log 2) * G.totalVol * Real.log (max 1 G.totalVol)) ∧
     (fin4ScaledPotential 0 = 48 ∧ fin4ScaledPotential 1 = 16 ∧ fin4ScaledPotential 2 = 0)) ∧
    -- Pillar II: SW '19 deterministic online expander pruning & K_6 witness
    ((∀ {V : Type} [Fintype V] [DecidableEq V] (G : FlowGraph V) {φ : ℝ},
        0 < φ → φ ≤ 1 → G.IsPhiExpander φ →
        ∀ ds : List (EdgeDeletion V),
          (∀ u v, (deletedPrefixGraph ds ds.length).w u v ≤ G.w u v) →
          deletedPrefixWeight ds ds.length ≤ φ * G.totalVol / 20 →
          ∃ (P : Fin (ds.length + 1) → Finset V)
            (hD : ∀ i : Fin (ds.length + 1), ∀ u v, (deletedPrefixGraph ds i.val).w u v ≤ G.w u v),
            P ⟨0, Nat.zero_lt_succ _⟩ = ∅ ∧
            (∀ i j : Fin (ds.length + 1), i.val ≤ j.val → P i ⊆ P j) ∧
            (∀ i : Fin (ds.length + 1),
              G.vol (P i) ≤ (8 / φ) * deletedPrefixWeight ds i.val ∧
              G.boundary (P i) ≤ 4 * deletedPrefixWeight ds i.val ∧
              (G.subGraph (deletedPrefixGraph ds i.val) (hD i)).IsInducedPhiExpander
                (P i)ᶜ (φ / 6))) ∧
     (∀ S : Finset (Fin 6), S ⊆ ({4} : Finset (Fin 6))ᶜ →
        min (fin6Cut k6Del2Adj S ({4} : Finset (Fin 6))ᶜ)
          (fin6Cut k6Del2Adj (({4} : Finset (Fin 6))ᶜ \ S) ({4} : Finset (Fin 6))ᶜ) ≤
        10 * fin6Cut k6Del2Adj S (({4} : Finset (Fin 6))ᶜ \ S))) ∧
    -- Pillar III: CGLNPS '20 & WN/NS/NSW '17 subpolynomial hierarchy and dynamic MSF
    ((∀ {C δ : ℝ}, 0 < C → 0 < δ → δ < 1 / 2 →
        ∃ N₀ : ℝ, 1 < N₀ ∧ ∀ n ≥ N₀,
          (2 : ℝ) ^ (C * Real.sqrt (Real.log n * Real.log (Real.log n))) < n ^ (1 / 2 - δ) ∧
          n ^ (1 / 2 - δ) < n ^ (1 / 2 : ℝ)) ∧
     (∀ {V : Type} [Fintype V] [DecidableEq V] {G : FlowGraph V} {wt : V → V → ℝ}
        (hwt : ∀ u v, wt u v = wt v u) {F : Finset (V × V)},
        IsMSF G wt F → ∀ (W : ℝ) (u v : V),
          FlowReach (edgeSetGraph (thresholdSubforest wt W F)) u v ↔
          FlowReach (thresholdGraph G wt hwt W) u v) ∧
     (∀ {R W_prune : ℝ} {B : ℕ}, 0 ≤ R → 0 ≤ W_prune → 1 ≤ B →
        ∀ t : ℕ, (DoubleBufferState.run R B t).activeAge < 2 * B ∧
          (DoubleBufferState.run R B t).stepWork W_prune ≤ R / (B : ℝ) + 2 * W_prune) ∧
     ((( [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)).map
          fun e => fin6TwoClusterWt e.1 e.2).sum = 7 ∧
      (( [(0, 1), (1, 2), (1, 4), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)).map
          fun e => fin6TwoClusterWt e.1 e.2).sum = 9)) ∧
    -- Pillar IV: Static-to-dynamic bridges across INW '94, GUV '09, BGIKS '08, SoS/SA, & BSW
    ((∀ (m t : ℕ), 1 ≤ t →
        (labelledToFlowGraph (cubeExpander m (Nat.log 2 m + 1 + t))).IsPhiExpander
          ((1 - 1 / (2 : ℝ) ^ t) / 2)) ∧
     (∀ {L D R : Type} [Fintype L] [Fintype D] [Fintype R] [DecidableEq L] [DecidableEq R]
        (Γ : L → D → R) (K : Nat) (ε : ℚ),
        PNP.BGIKSExpanderRIP1Core.IsVertexExpander Γ K ((1 - ε) * (Fintype.card D : ℚ)) →
        ∀ (S : Finset L) (T : Finset R), S.card ≤ K →
          (1 - (ε : ℝ)) * (Fintype.card D : ℝ) * (S.card : ℝ) - (T.card : ℝ) ≤
            (bipartiteToFlowGraph Γ).boundary (S.image Sum.inl ∪ T.image Sum.inr)) ∧
     (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
        ∀ π : PNP.DAGResolutionWidthSize.DAGResProof
            (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n),
          n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro n T c hn hc hT
    exact krv_log_sq_rounds_bound hn hc hT
  · intro V _ _ G φ hφ hunit
    exact exists_expander_decomposition G hφ hunit
  · exact ⟨krv09_fin4_decide_witnesses.2.2.1,
      krv09_fin4_decide_witnesses.2.2.2.1,
      krv09_fin4_decide_witnesses.2.2.2.2.1⟩
  · intro V _ _ G φ hφ0 hφ1 hexp ds hdom hbud
    exact sw19_online_expander_pruning G hφ0 hφ1 hexp ds hdom hbud
  · exact sw19_k6_monotone_pruning_decide_witness.2.2.2.2.2.2.2.2
  · intro C δ hC hδ0 hδ1
    exact nsw17_beats_poly_half_barrier hC hδ0 hδ1
  · intro V _ _ G wt hwt F hmsf W u v
    exact msf_preserves_threshold_connectivity hwt hmsf W u v
  · intro R W_prune B hR hW hB t
    have h := double_buffer_worst_case_deamortization hR hW hB t
    exact ⟨h.1, h.2.2⟩
  · exact ⟨cglnps20_nsw17_fin6_dynamic_msf_decide_witness.2.2.2.2.2.2.2.1,
      cglnps20_nsw17_fin6_dynamic_msf_decide_witness.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro m t ht
    exact (inw94_cubeExpander_online_pruning_bridge m t ht).2.2.1
  · intro L D R _ _ _ _ _ Γ K ε hexp S T hSK
    exact bipartite_expander_flowGraph_boundary_lb hexp hSK T
  · obtain ⟨C, hC, hall⟩ := proof_complexity_static_vs_dynamic_pruning_bridge.2.2.1
    exact ⟨C, hC, fun n hn => (hall n hn).2.2⟩

/-- **Optional Grand-Barrier Capstone (`dynamic_expander_pruning_and_grand_barrier_capstone`):**
Isolates the single metamathematical consistency hypothesis
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final theorem,
combining the unconditional `INW '94` → `SW '19` online expander-pruning bridge, the
`NSW '17` / `CGLNPS '20` subpolynomial `2^{O(√(log n log log n))} < n^{1/2 - δ}` dominance, and
the `MSF` weight-threshold connectivity equivalence with `GrandBarrierSynthesis`'s
relativization and white-box non-extensionality barrier synthesis. -/
theorem dynamic_expander_pruning_and_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Unconditional dynamic expander pruning, subpolynomial hierarchy, & INW '94 bridge
    ((∀ (m t : ℕ), 1 ≤ t →
        (labelledToFlowGraph (cubeExpander m (Nat.log 2 m + 1 + t))).IsPhiExpander
          ((1 - 1 / (2 : ℝ) ^ t) / 2)) ∧
     (∀ {C δ : ℝ}, 0 < C → 0 < δ → δ < 1 / 2 →
        ∃ N₀ : ℝ, 1 < N₀ ∧ ∀ n ≥ N₀,
          (2 : ℝ) ^ (C * Real.sqrt (Real.log n * Real.log (Real.log n))) < n ^ (1 / 2 - δ) ∧
          n ^ (1 / 2 - δ) < n ^ (1 / 2 : ℝ)) ∧
     (∀ {V : Type} [Fintype V] [DecidableEq V] {G : FlowGraph V} {wt : V → V → ℝ}
        (hwt : ∀ u v, wt u v = wt v u) {F : Finset (V × V)},
        IsMSF G wt F → ∀ (W : ℝ) (u v : V),
          FlowReach (edgeSetGraph (thresholdSubforest wt W F)) u v ↔
          FlowReach (thresholdGraph G wt hwt W) u v)) ∧
    -- (B) Four-barrier and white-box non-extensionality synthesis (`GrandBarrierSynthesis`)
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨⟨dynamic_expander_pruning_and_msf_atlas.2.2.2.1,
    dynamic_expander_pruning_and_msf_atlas.2.2.1.1,
    dynamic_expander_pruning_and_msf_atlas.2.2.1.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1⟩

end FourPillarSynthesisAndCapstone

end PNP.DynamicExpanderPruningAndMSFAtlas
