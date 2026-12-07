/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.BCMMSubcriticalColoringWidthLB

/-!
# Beame–Impagliazzo–Sabharwal Independent-Set & Vertex-Cover Resolution Lower-Bound Engine

Formalizes the deterministic sparse-graph Resolution lower-bound engine of Beame, Impagliazzo, and
Sabharwal (*CCC 2001* / *Computational Complexity* 16(3):245–297, 2007) for `indSetCNF G k`,
`indSetFuncCNF G k`, `vertexCoverDualCNF G (n - k)`, and `vertexCoverCNF G (n - k)`:

1. **BIS Bounded-Neighborhood Sparsity & Deterministic Greedy Independent Sets (`Section 1`):**
   - Defines the closed neighborhood `closedNbrs G I` and the BIS local neighborhood-sparsity
     invariant `IsBISSparseGraph G r a b` (`b * |N_G[I]| ≤ a * n` for every `I` with `|I| ≤ r`).
   - Proves `hasMaxDeg_implies_bisSparse` (bounded-degree graphs satisfy `IsBISSparseGraph`) and
     the deterministic greedy lower bound `exists_indSet_in_large_subset_of_sparse`: every vertex
     subset `W` of size `≥ n / 2` in a graph with `edgeCount G ≤ Δ * n` contains an independent
     set of size `≥ n / (36 * Δ)`.

2. **Unconditional `TreeRes` & `DPLL` Prover–Delayer Lower Bounds (`Section 2`):**
   - Proves `bis_indSet_treeRes_choose_lb`: whenever every partial independent set of size `< k`
     leaves at least `m` free vertices outside its closed neighborhood, every
     `TreeResProof (indSetFuncCNF G k)` (and `indSetCNF G k`, `vertexCoverDualCNF G (n - k)`) has
     at least `Nat.choose (m + (k - 1)) (k - 1)` leaves via Pascal's-triangle Prover–Delayer
     induction.
   - Deduces both unconditional `2 ^ (k - 1)` (`bis_indSet_treeRes_exp_lb`) and
     `(m / (k - 1) + 1) ^ (k - 1)` (`n ^ Ω(k)` on sparse graphs, `bis_indSet_treeRes_poly_k_lb`)
     lower bounds, lifted directly to `DPLLRefutation` (`bis_indSet_dpll_lb`).

3. **BIS Partial-Independent-Set Restriction & Bottleneck-Width Engine (`Section 3`):**
   - For any partial independent-set restriction `ρ` of length `t`, defines `SlotImplies G ρ R' S c`
     over all valid partial independent-set assignments extending `ρ` by at most `R'` slots, and
     proves `bis_indSet_bottleneck_of_restriction`: every `DAGResProof (indSetFuncCNF G k)`
     contains a clause `c` not satisfied by `ρ` that either has `≥ R' / 4 + 1` alive slots each
     carrying `≥ 3 * n / 4` positive literals (`GoodPosSlots`), or has `≥ R' / 2 + 1` alive slots
     carrying negative literals (`NegSlots`).
   - Proves the parallel bottleneck theorem `bis_vertexCover_bottleneck_of_restriction` directly on
     the explicit monotone edge-cover + cardinality encoding `vertexCoverCNF G (n - k)` under joint
     cover-deletion and partial-independent-set restrictions `(D, ρ)`.

4. **Martingale Survival Bounds & Unconditional `2 ^ Ω(n / Δ ^ 2)` `DAGRes` / `CDCL` LBs
   (`Section 4`):**
   - Proves the sequential martingale survival bound `probSurvive_le_pow` for `indSetFuncCNF` and
     `vcProbSurvive_le_pow` for `vertexCoverCNF`, yielding:
     - `bis_indSet_dagRes_exp_lb`: unconditional `2 ^ (n / (134217728 * Δ ^ 2))` `DAGRes` and
       `TreeRes` size lower bounds for `indSetCNF G k`, `indSetFuncCNF G k`, and
       `vertexCoverDualCNF G (n - k)`;
     - `bis_vertexCover_dagRes_exp_lb`: unconditional `2 ^ (n / (268435456 * Δ ^ 2))` `DAGRes` and
       `TreeRes` size lower bounds directly for `vertexCoverCNF G (n - k)`;
     - `bis_sparse_family_exp_dagRes_and_cdcl_lb`: `2 ^ Ω(n)` `DAGRes`, `TreeRes`, and
       `CDCL + Restarts` (`CDCLRefutation`) lower bounds for sparse BIS graph families.

## References

- Paul Beame, Russell Impagliazzo, and Ashish Sabharwal (2007), *"The Resolution Complexity of
  Independent Sets and Vertex Covers in Random Graphs"*, *Computational Complexity*
  16(3):245–297 (`doi:10.1007/s00037-007-0230-0`; conf. *CCC 2001*).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  *J. ACM* 48(2):149–169 (`doi:10.1145/375827.375835`).
- Knot Pipatsrisawat and Adnan Darwiche (2011), *"The power of clause-learning SAT solvers as
  resolution engines"*, *Artif. Intell.* 175(2):512–525.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BISIndependentSetWidthAndSizeLB

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BCMMSubcriticalColoringWidthLB
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLRestartsEquivDAGRes (cdcl_equiv_dagRes)
open PNP.CDCLAssertingLearningCore (CDCLRefutation)

/-! ## Section 1: BIS Bounded-Neighborhood Sparsity & Deterministic Greedy Independent Sets -/

/-- Closed neighborhood `N_G[I]` of a vertex set `I : Finset (Fin n)`: all vertices belonging to
`I` or adjacent to at least one vertex in `I`. -/
def closedNbrs {n : Nat} (G : SimpleGraphSpec n) (I : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun u => u ∈ I ∨ ∃ w ∈ I, G.adj w u = true

/-- Membership characterization for `closedNbrs G I`. -/
@[simp] theorem mem_closedNbrs_iff {n : Nat} (G : SimpleGraphSpec n) (I : Finset (Fin n))
    (u : Fin n) :
    u ∈ closedNbrs G I ↔ u ∈ I ∨ ∃ w ∈ I, G.adj w u = true := by
  simp [closedNbrs]

/-- Every vertex set is contained in its closed neighborhood. -/
theorem subset_closedNbrs {n : Nat} (G : SimpleGraphSpec n) (I : Finset (Fin n)) :
    I ⊆ closedNbrs G I := fun _ hu => (mem_closedNbrs_iff G I _).mpr (Or.inl hu)

/-- `closedNbrs G` is monotone under subset inclusion. -/
theorem closedNbrs_mono {n : Nat} (G : SimpleGraphSpec n) {I J : Finset (Fin n)} (h : I ⊆ J) :
    closedNbrs G I ⊆ closedNbrs G J := by
  intro u hu
  rcases (mem_closedNbrs_iff G I u).mp hu with huI | ⟨w, hwI, hadj⟩
  · exact (mem_closedNbrs_iff G J u).mpr (Or.inl (h huI))
  · exact (mem_closedNbrs_iff G J u).mpr (Or.inr ⟨w, h hwI, hadj⟩)

/-- The closed neighborhood of the empty set is empty. -/
@[simp] theorem closedNbrs_empty {n : Nat} (G : SimpleGraphSpec n) :
    closedNbrs G ∅ = ∅ := by
  ext u
  simp

/-- Closed neighborhood of a union equals the union of closed neighborhoods. -/
theorem closedNbrs_union {n : Nat} (G : SimpleGraphSpec n) (I J : Finset (Fin n)) :
    closedNbrs G (I ∪ J) = closedNbrs G I ∪ closedNbrs G J := by
  ext u
  simp only [mem_closedNbrs_iff, Finset.mem_union]
  constructor
  · rintro ((h | h) | ⟨w, hw | hw, hadj⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨w, hw, hadj⟩)
    · exact Or.inr (Or.inr ⟨w, hw, hadj⟩)
  · rintro ((h | ⟨w, hw, hadj⟩) | (h | ⟨w, hw, hadj⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨w, Or.inl hw, hadj⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨w, Or.inr hw, hadj⟩

/-- Inserting a vertex `v ∉ closedNbrs G I` into an independent set `I` produces an independent
set. -/
theorem isIndSet_insert_of_not_mem_closedNbrs {n : Nat} {G : SimpleGraphSpec n}
    {I : Finset (Fin n)} (hI : IsIndSet G I) {v : Fin n} (hv : v ∉ closedNbrs G I) :
    IsIndSet G (insert v I) := by
  intro u hu w hw
  rcases Finset.mem_insert.mp hu with hu_eq | huI
  · rcases Finset.mem_insert.mp hw with hw_eq | hwI
    · rw [hu_eq, hw_eq]; exact G.irrefl v
    · rw [hu_eq]
      cases hadj : G.adj v w with
      | false => rfl
      | true =>
          exfalso
          exact hv ((mem_closedNbrs_iff G I v).mpr (Or.inr ⟨w, hwI, by rw [G.symm]; exact hadj⟩))
  · rcases Finset.mem_insert.mp hw with hw_eq | hwI
    · rw [hw_eq]
      cases hadj : G.adj u v with
      | false => rfl
      | true =>
          exfalso
          exact hv ((mem_closedNbrs_iff G I v).mpr (Or.inr ⟨u, huI, hadj⟩))
    · exact hI u huI w hwI

/-- **BIS Local Neighborhood-Sparsity Invariant (`IsBISSparseGraph G r a b`):**
every vertex subset `I ⊆ Fin n` of size `|I| ≤ r` has closed neighborhood of size at most
`(a / b) * n` (`b * |N_G[I]| ≤ a * n`). -/
def IsBISSparseGraph {n : Nat} (G : SimpleGraphSpec n) (r a b : Nat) : Prop :=
  ∀ I : Finset (Fin n), I.card ≤ r → b * (closedNbrs G I).card ≤ a * n

/-- Every bounded-degree graph (`HasMaxDeg G D`) with `b * (D + 1) * r ≤ a * n` satisfies
`IsBISSparseGraph G r a b`. -/
theorem hasMaxDeg_implies_bisSparse {n r D a b : Nat} {G : SimpleGraphSpec n}
    (hdeg : HasMaxDeg G D) (hcap : b * (D + 1) * r ≤ a * n) :
    IsBISSparseGraph G r a b := by
  intro I hIr
  have hsub : closedNbrs G I ⊆ I.biUnion (fun w => insert w (nbrs G w).toFinset) := by
    intro u hu
    rcases (mem_closedNbrs_iff G I u).mp hu with huI | ⟨w, hwI, hadj⟩
    · exact Finset.mem_biUnion.mpr ⟨u, huI, Finset.mem_insert_self u _⟩
    · refine Finset.mem_biUnion.mpr ⟨w, hwI, Finset.mem_insert_of_mem ?_⟩
      rw [List.mem_toFinset, mem_nbrs_iff]
      exact hadj
  have hcard : (closedNbrs G I).card ≤ (D + 1) * I.card := by
    calc (closedNbrs G I).card
        ≤ (I.biUnion (fun w => insert w (nbrs G w).toFinset)).card := Finset.card_le_card hsub
      _ ≤ ∑ w ∈ I, (insert w (nbrs G w).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ I, (D + 1) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have h1 : (insert w (nbrs G w).toFinset).card ≤ (nbrs G w).toFinset.card + 1 :=
            Finset.card_insert_le _ _
          have h2 : (nbrs G w).toFinset.card ≤ (nbrs G w).length := List.toFinset_card_le _
          have h3 : (nbrs G w).length ≤ D := hdeg w
          omega
      _ = I.card * (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (D + 1) * I.card := Nat.mul_comm _ _
  calc b * (closedNbrs G I).card
      ≤ b * ((D + 1) * I.card) := Nat.mul_le_mul_left b hcard
    _ = b * (D + 1) * I.card := by ring
    _ ≤ b * (D + 1) * r := Nat.mul_le_mul_left _ hIr
    _ ≤ a * n := hcap

/-- Deterministic greedy independent-set bound on any induced subgraph `G[W]` of max induced degree
`≤ D`: `W` contains an independent set `I ⊆ W` satisfying `W.card ≤ (D + 1) * I.card`. -/
theorem exists_indSet_of_maxDeg_subset {n D : Nat} (G : SimpleGraphSpec n) :
    ∀ (m : Nat) (W : Finset (Fin n)), W.card ≤ m →
      (∀ v ∈ W, inducedDeg G W v ≤ D) →
      ∃ I : Finset (Fin n), I ⊆ W ∧ IsIndSet G I ∧ W.card ≤ (D + 1) * I.card := by
  intro m
  induction m with
  | zero =>
      intro W hW _
      have h0 : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
      subst h0
      exact ⟨∅, Finset.empty_subset _, (fun _ hu => by cases hu), by simp⟩
  | succ m ih =>
      intro W hWm hdeg
      by_cases hemp : W = ∅
      · subst hemp
        exact ⟨∅, Finset.empty_subset _, (fun _ hu => by cases hu), by simp⟩
      · obtain ⟨v, hvW⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let nbrW : Finset (Fin n) := W.filter fun u => G.adj v u = true
        let rem : Finset (Fin n) := W \ insert v nbrW
        have hrem_sub : rem ⊆ W := Finset.sdiff_subset
        have hv_not_rem : v ∉ rem := by simp [rem]
        have hrem_lt : rem.card < W.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hrem_sub, fun heq => hv_not_rem (heq ▸ hvW)⟩)
        have hrem_deg : ∀ u ∈ rem, inducedDeg G rem u ≤ D := by
          intro u hu
          have hsub : rem.filter (fun w => G.adj u w = true) ⊆
              W.filter (fun w => G.adj u w = true) :=
            Finset.filter_subset_filter _ hrem_sub
          exact le_trans (Finset.card_le_card hsub) (hdeg u (hrem_sub hu))
        obtain ⟨I, hIsub, hIind, hIcard⟩ := ih rem (by omega) hrem_deg
        have hv_not_nbr : v ∉ closedNbrs G I := by
          intro hmem
          rcases (mem_closedNbrs_iff G I v).mp hmem with hvI | ⟨w, hwI, hadj⟩
          · exact hv_not_rem (hIsub hvI)
          · have hwRem : w ∈ rem := hIsub hwI
            simp only [rem, nbrW, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter] at hwRem
            exact hwRem.2 (Or.inr ⟨hwRem.1, by rw [G.symm]; exact hadj⟩)
        refine ⟨insert v I, Finset.insert_subset_iff.mpr ⟨hvW, Finset.Subset.trans hIsub hrem_sub⟩,
          isIndSet_insert_of_not_mem_closedNbrs hIind hv_not_nbr, ?_⟩
        have hv_not_I : v ∉ I := fun hvI => hv_not_nbr (subset_closedNbrs G I hvI)
        rw [Finset.card_insert_of_notMem hv_not_I]
        have hWsub : W ⊆ rem ∪ insert v nbrW := by
          intro u hu
          by_cases h : u ∈ insert v nbrW
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, h⟩)
        have hWle : W.card ≤ rem.card + (insert v nbrW).card :=
          le_trans (Finset.card_le_card hWsub) (Finset.card_union_le _ _)
        have hnbr_le : (insert v nbrW).card ≤ D + 1 := by
          have h1 : (insert v nbrW).card ≤ nbrW.card + 1 := Finset.card_insert_le _ _
          have h2 : nbrW.card = inducedDeg G W v := rfl
          have h3 : inducedDeg G W v ≤ D := hdeg v hvW
          omega
        calc W.card ≤ rem.card + (D + 1) := by omega
          _ ≤ (D + 1) * I.card + (D + 1) := by omega
          _ = (D + 1) * (I.card + 1) := by ring

/-- **Deterministic Sparse-Subgraph Independent-Set Bound (`exists_indSet_in_large_subset_of_sparse`):**
in any graph `G : SimpleGraphSpec n` with `edgeCount G ≤ Δ * n` (`1 ≤ Δ`, `1 ≤ n`), every vertex
subset `W` of size `|W| ≥ n / 2` (`n ≤ 2 * W.card`) contains an independent set `I ⊆ W` of size
at least `n / (36 * Δ)`. -/
theorem exists_indSet_in_large_subset_of_sparse {n Δ : Nat} (G : SimpleGraphSpec n)
    (hΔ : 1 ≤ Δ) (_hn : 1 ≤ n) (hedge : edgeCount G ≤ Δ * n)
    (W : Finset (Fin n)) (hW : n ≤ 2 * W.card) :
    ∃ I : Finset (Fin n), I ⊆ W ∧ IsIndSet G I ∧ n / (36 * Δ) ≤ I.card := by
  let D : Nat := 8 * Δ
  let W0 : Finset (Fin n) := lowDegVertices G W (D + 1)
  have hlow := lowDegVertices_card_lb G W (D + 1)
  have hindE : inducedEdgeCount G W ≤ Δ * n := le_trans (inducedEdgeCount_le_edgeCount G W) hedge
  have hW0_lb : W.card ≤ 2 * W0.card := by
    have h2E : 2 * inducedEdgeCount G W ≤ 2 * (Δ * n) := Nat.mul_le_mul_left 2 hindE
    have h4W : 2 * (Δ * n) ≤ 4 * Δ * W.card := by
      calc 2 * (Δ * n) = Δ * (2 * n) := by ring
        _ ≤ Δ * (2 * (2 * W.card)) := Nat.mul_le_mul_left Δ (by omega)
        _ = 4 * Δ * W.card := by ring
    have hmul : (4 * Δ + 1) * W.card ≤ (8 * Δ + 1) * W0.card := by
      have hD : (D + 1) * W.card = (4 * Δ + 1) * W.card + (4 * Δ) * W.card := by
        dsimp only [D]; ring
      dsimp only [W0, D] at hlow hD ⊢
      linarith
    have hcmp : 2 * (4 * Δ + 1) ≥ 8 * Δ + 1 := by omega
    by_contra hlt
    have hgt : 2 * W0.card < W.card := by omega
    have h1 : (8 * Δ + 1) * W0.card ≤ 2 * (4 * Δ + 1) * W0.card :=
      Nat.mul_le_mul_right W0.card hcmp
    have h2 : 2 * (4 * Δ + 1) * W0.card = (4 * Δ + 1) * (2 * W0.card) := by ring
    have h3 : (4 * Δ + 1) * (2 * W0.card) < (4 * Δ + 1) * W.card :=
      Nat.mul_lt_mul_of_pos_left hgt (by omega)
    omega
  have hW0_deg : ∀ v ∈ W0, inducedDeg G W0 v ≤ D := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    have hsub : W0.filter (fun u => G.adj v u = true) ⊆ W.filter (fun u => G.adj v u = true) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ W)
    have hle : inducedDeg G W0 v ≤ inducedDeg G W v := Finset.card_le_card hsub
    omega
  obtain ⟨I, hIsub0, hIind, hIcard⟩ := exists_indSet_of_maxDeg_subset G W0.card W0 (Nat.le_refl _) hW0_deg
  refine ⟨I, Finset.Subset.trans hIsub0 (Finset.filter_subset _ W), hIind, ?_⟩
  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 36 * Δ)]
  have h1 : n ≤ 4 * (D + 1) * I.card := by
    calc n ≤ 2 * W.card := hW
      _ ≤ 2 * (2 * W0.card) := Nat.mul_le_mul_left 2 hW0_lb
      _ ≤ 2 * (2 * ((D + 1) * I.card)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hIcard)
      _ = 4 * (D + 1) * I.card := by ring
  have h2 : 4 * (D + 1) ≤ 36 * Δ := by dsimp only [D]; omega
  calc n ≤ 4 * (D + 1) * I.card := h1
    _ ≤ (36 * Δ) * I.card := Nat.mul_le_mul_right I.card h2
    _ ≤ (36 * Δ) * I.card + (36 * Δ - 1) := Nat.le_add_right _ _

/-! ## Section 2: Unconditional `TreeRes` & `DPLL` Prover–Delayer Lower Bounds -/

/-- Partial independent-set state `f : Fin k → Option (Fin n)` with injective non-adjacent image. -/
private def IsPartialIS {n k : Nat} (G : SimpleGraphSpec n) (f : Fin k → Option (Fin n)) : Prop :=
  (∀ i j : Fin k, ∀ v : Fin n, f i = some v → f j = some v → i = j) ∧
  (∀ i j : Fin k, ∀ u v : Fin n, i ≠ j → f i = some u → f j = some v → G.adj u v = false)

private def partialDom {n k : Nat} (f : Fin k → Option (Fin n)) : Finset (Fin k) :=
  Finset.univ.filter fun i => (f i).isSome

private def partialImg {n k : Nat} (f : Fin k → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ i : Fin k, f i = some v

private theorem partialImg_card_le_dom {n k : Nat} (f : Fin k → Option (Fin n)) :
    (partialImg f).card ≤ (partialDom f).card := by
  classical
  have hsub : partialImg f ⊆ (partialDom f).biUnion (fun i =>
      match f i with | none => ∅ | some v => {v}) := by
    intro v hv
    simp only [partialImg, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨i, hi⟩ := hv
    refine Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩
    · simp [partialDom, hi]
    · simp [hi]
  calc (partialImg f).card
      ≤ ((partialDom f).biUnion (fun i => match f i with | none => ∅ | some v => {v})).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ partialDom f, (match f i with | none => (∅ : Finset (Fin n)) | some v => {v}).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ partialDom f, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases f i <;> simp
    _ = (partialDom f).card := by simp

/-- A literal `l : Lit (k * n)` is falsified by Prover–Delayer state `(f, F)` when either `l` is
a negative literal on an assigned pair `(i, v)` (`f i = some v`), or `l` is a positive literal on
an excluded pair `(i, v)` (slot `i` already took a different vertex, or `v` is blocked by
`N_G[img(f)]` or `F i`). -/
private def LitFalsifiedByState {n k : Nat} (G : SimpleGraphSpec n)
    (f : Fin k → Option (Fin n)) (F : Fin k → Finset (Fin n)) (l : Lit (k * n)) : Prop :=
  let i := (decodeIndVar l.var).1
  let v := (decodeIndVar l.var).2
  match l.sign with
  | false => f i = some v
  | true => (∃ u : Fin n, f i = some u ∧ u ≠ v) ∨
      (f i = none ∧ (v ∈ closedNbrs G (partialImg f) ∨ v ∈ F i))

private def ClauseFalsifiedByState {n k : Nat} (G : SimpleGraphSpec n)
    (f : Fin k → Option (Fin n)) (F : Fin k → Finset (Fin n)) (c : Clause (k * n)) : Prop :=
  ∀ l ∈ c, LitFalsifiedByState G f F l

private theorem treeRes_pascal_lb {n k m : Nat} (G : SimpleGraphSpec n)
    (hfree : ∀ I : Finset (Fin n), I.card < k → (closedNbrs G I).card + m ≤ n) :
    ∀ (t : TreeResTree (k * n)),
      t.isValid (indSetFuncCNF G k) = true →
      ∀ (f : Fin k → Option (Fin n)) (F : Fin k → Finset (Fin n)) (r a : Nat),
        IsPartialIS G f →
        (partialDom f).card + r + 1 = k →
        (∑ i ∈ Finset.univ \ partialDom f, (F i).card) + a ≤ m →
        ClauseFalsifiedByState G f F t.rootClause →
        Nat.choose (r + a) r ≤ t.leaves := by
  intro t
  induction t with
  | leaf c =>
      intro hv f F r a hpar hdom hforb hfals
      cases a with
      | zero =>
          simp only [Nat.add_zero, Nat.choose_self, TreeResTree.leaves]
          exact Nat.le_refl 1
      | succ a' =>
          exfalso
          simp only [TreeResTree.isValid, decide_eq_true_eq] at hv
          rcases (mem_indSetFuncCNF_iff G c).mp hv with hbase | ⟨i, u, v, huv, rfl⟩
          · rcases (mem_indSetCNF_iff G c).mp hbase with ⟨i, rfl⟩ | ⟨i, j, u, v, hij, hconf, rfl⟩
            · cases hfi : f i with
              | some u =>
                  have hl := hfals ⟨indVar n i u, true⟩
                    (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
                  simp only [LitFalsifiedByState, decodeIndVar_indVar, hfi] at hl
                  rcases hl with ⟨w, hw, hne⟩ | ⟨hc, _⟩
                  · exact hne (Option.some.inj hw).symm
                  · cases hc
              | none =>
                  have himg_lt : (partialImg f).card < k :=
                    lt_of_le_of_lt (partialImg_card_le_dom f) (by omega)
                  have hnbr := hfree (partialImg f) himg_lt
                  have hi_open : i ∈ Finset.univ \ partialDom f := by
                    simp [partialDom, hfi]
                  have hFi_le : (F i).card ≤ ∑ j ∈ Finset.univ \ partialDom f, (F j).card :=
                    Finset.single_le_sum (f := fun j => (F j).card) (fun _ _ => Nat.zero_le _) hi_open
                  have hunion_lt : (closedNbrs G (partialImg f) ∪ F i).card < n := by
                    have hu := Finset.card_union_le (closedNbrs G (partialImg f)) (F i)
                    omega
                  have hex_free : ∃ v : Fin n, v ∉ closedNbrs G (partialImg f) ∪ F i := by
                    by_contra hall
                    have hsub : (Finset.univ : Finset (Fin n)) ⊆ closedNbrs G (partialImg f) ∪ F i := by
                      intro v _
                      by_contra hnot
                      exact hall ⟨v, hnot⟩
                    have hle := Finset.card_le_card hsub
                    rw [Finset.card_univ, Fintype.card_fin] at hle
                    omega
                  obtain ⟨v, hv_free⟩ := hex_free
                  have hl := hfals ⟨indVar n i v, true⟩
                    (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
                  simp only [LitFalsifiedByState, decodeIndVar_indVar, hfi] at hl
                  rcases hl with ⟨_, hc, _⟩ | ⟨_, hmem⟩
                  · cases hc
                  · exact hv_free (Finset.mem_union.mpr hmem)
            · have h1 := hfals ⟨indVar n i u, false⟩ (by simp [TreeResTree.rootClause, indConflictClause])
              have h2 := hfals ⟨indVar n j v, false⟩ (by simp [TreeResTree.rootClause, indConflictClause])
              simp only [LitFalsifiedByState, decodeIndVar_indVar] at h1 h2
              have hne_ij : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
              rcases hconf with rfl | hadj
              · exact hne_ij (hpar.1 i j u h1 h2)
              · have hf := hpar.2 i j u v hne_ij h1 h2
                rw [hadj] at hf
                cases hf
          · have h1 := hfals ⟨indVar n i u, false⟩ (by simp [TreeResTree.rootClause, indAtMostOneClause])
            have h2 := hfals ⟨indVar n i v, false⟩ (by simp [TreeResTree.rootClause, indAtMostOneClause])
            simp only [LitFalsifiedByState, decodeIndVar_indVar] at h1 h2
            have heq : u = v := Option.some.inj (h1.symm.trans h2)
            exact Nat.ne_of_lt huv (congrArg Fin.val heq)
  | resolve pv c tL tR ihL ihR =>
      intro hv f F r a hpar hdom hforb hfals
      cases a with
      | zero =>
          rw [Nat.add_zero, Nat.choose_self]
          exact TreeResTree.one_le_leaves _
      | succ a' =>
          cases r with
          | zero =>
              rw [Nat.choose_zero_right]
              exact TreeResTree.one_le_leaves _
          | succ r' =>
              simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
              let i := (decodeIndVar pv).1
              let v := (decodeIndVar pv).2
              have hpv : indVar n i v = pv := indVar_decodeIndVar pv
              have hL_from : LitFalsifiedByState G f F ⟨pv, true⟩ →
                  ClauseFalsifiedByState G f F tL.rootClause := by
                intro hlt l hl
                rcases hsubL l hl with rfl | hc
                · exact hlt
                · exact hfals l hc
              have hR_from : LitFalsifiedByState G f F ⟨pv, false⟩ →
                  ClauseFalsifiedByState G f F tR.rootClause := by
                intro hlt l hl
                rcases hsubR l hl with rfl | hc
                · exact hlt
                · exact hfals l hc
              by_cases hRnow : f i = some v
              · have hRf : ClauseFalsifiedByState G f F tR.rootClause :=
                  hR_from (by simpa [LitFalsifiedByState, i, v] using hRnow)
                have hle := ihR hrv f F (r' + 1) (a' + 1) hpar hdom hforb hRf
                simp only [TreeResTree.leaves]
                omega
              · by_cases hLnow : LitFalsifiedByState G f F ⟨pv, true⟩
                · have hLf : ClauseFalsifiedByState G f F tL.rootClause := hL_from hLnow
                  have hle := ihL hlv f F (r' + 1) (a' + 1) hpar hdom hforb hLf
                  simp only [TreeResTree.leaves]
                  omega
                · -- Pivot `(i, v)` is completely free: branch into both children!
                  have hfi_none : f i = none := by
                    cases hfi : f i with
                    | none => rfl
                    | some u =>
                        exfalso
                        have hne : u ≠ v := fun heq => hRnow (heq ▸ hfi)
                        exact hLnow (Or.inl ⟨u, hfi, hne⟩)
                  have hv_not_nbr : v ∉ closedNbrs G (partialImg f) := fun hm =>
                    hLnow (Or.inr ⟨hfi_none, Or.inl hm⟩)
                  have hv_not_F : v ∉ F i := fun hm =>
                    hLnow (Or.inr ⟨hfi_none, Or.inr hm⟩)
                  -- Left child (`x_{i, v} = false`): insert `v` into `F i`.
                  let F' : Fin k → Finset (Fin n) := fun j => if j = i then insert v (F i) else F j
                  have hF'_sum : (∑ j ∈ Finset.univ \ partialDom f, (F' j).card) + a' ≤ m := by
                    have hi_open : i ∈ Finset.univ \ partialDom f := by simp [partialDom, hfi_none]
                    have hsum_eq : ∑ j ∈ Finset.univ \ partialDom f, (F' j).card =
                        (∑ j ∈ Finset.univ \ partialDom f, (F j).card) + 1 := by
                      rw [← Finset.add_sum_erase _ _ hi_open, ← Finset.add_sum_erase _ _ hi_open]
                      have hrest : ∑ j ∈ (Finset.univ \ partialDom f).erase i, (F' j).card =
                          ∑ j ∈ (Finset.univ \ partialDom f).erase i, (F j).card := by
                        refine Finset.sum_congr rfl fun j hj => ?_
                        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
                        simp [F', hne]
                      rw [hrest]
                      simp only [F', ↓reduceIte, Finset.card_insert_of_notMem hv_not_F]
                      omega
                    omega
                  have hLf' : ClauseFalsifiedByState G f F' tL.rootClause := by
                    intro l hl
                    rcases hsubL l hl with rfl | hc
                    · simp only [LitFalsifiedByState, i, v, F', ↓reduceIte]
                      exact Or.inr ⟨hfi_none, Or.inr (Finset.mem_insert_self v _)⟩
                    · have hprev := hfals l hc
                      cases hls : l.sign with
                      | false => simpa [LitFalsifiedByState, hls] using hprev
                      | true =>
                          simp only [LitFalsifiedByState, hls] at hprev ⊢
                          rcases hprev with h1 | ⟨h2, h3 | h4⟩
                          · exact Or.inl h1
                          · exact Or.inr ⟨h2, Or.inl h3⟩
                          · refine Or.inr ⟨h2, Or.inr ?_⟩
                            dsimp only [F']
                            split_ifs with heq
                            · exact Finset.mem_insert_of_mem (heq ▸ h4)
                            · exact h4
                  have hL_lb := ihL hlv f F' (r' + 1) a' hpar hdom hF'_sum hLf'
                  -- Right child (`x_{i, v} = true`): assign `f' i = some v`.
                  let f' : Fin k → Option (Fin n) := fun j => if j = i then some v else f j
                  have hpar' : IsPartialIS G f' := by
                    constructor
                    · intro j₁ j₂ w h1 h2
                      dsimp only [f'] at h1 h2
                      by_cases hj1 : j₁ = i <;> by_cases hj2 : j₂ = i
                      · exact hj1.trans hj2.symm
                      · simp only [hj1, hj2, ↓reduceIte] at h1 h2
                        have hw : w = v := (Option.some.inj h1).symm
                        subst hw
                        exfalso
                        exact hv_not_nbr (subset_closedNbrs G (partialImg f)
                          (by simp [partialImg]; exact ⟨j₂, h2⟩))
                      · simp only [hj1, hj2, ↓reduceIte] at h1 h2
                        have hw : w = v := (Option.some.inj h2).symm
                        subst hw
                        exfalso
                        exact hv_not_nbr (subset_closedNbrs G (partialImg f)
                          (by simp [partialImg]; exact ⟨j₁, h1⟩))
                      · simp only [hj1, hj2, ↓reduceIte] at h1 h2
                        exact hpar.1 j₁ j₂ w h1 h2
                    · intro j₁ j₂ u₁ u₂ hne h1 h2
                      dsimp only [f'] at h1 h2
                      by_cases hj1 : j₁ = i <;> by_cases hj2 : j₂ = i
                      · exact False.elim (hne (hj1.trans hj2.symm))
                      · simp only [hj1, hj2, ↓reduceIte] at h1 h2
                        have hu1 : u₁ = v := (Option.some.inj h1).symm
                        rw [hu1]
                        cases hadj : G.adj v u₂ with
                        | false => rfl
                        | true =>
                            exfalso
                            exact hv_not_nbr ((mem_closedNbrs_iff G (partialImg f) v).mpr
                              (Or.inr ⟨u₂, by simp [partialImg]; exact ⟨j₂, h2⟩,
                                by rw [G.symm]; exact hadj⟩))
                      · simp only [hj1, hj2, ↓reduceIte] at h1 h2
                        have hu2 : u₂ = v := (Option.some.inj h2).symm
                        rw [hu2]
                        cases hadj : G.adj u₁ v with
                        | false => rfl
                        | true =>
                            exfalso
                            exact hv_not_nbr ((mem_closedNbrs_iff G (partialImg f) v).mpr
                              (Or.inr ⟨u₁, by simp [partialImg]; exact ⟨j₁, h1⟩, hadj⟩))
                      · simp only [hj1, hj2, ↓reduceIte] at h1 h2
                        exact hpar.2 j₁ j₂ u₁ u₂ hne h1 h2
                  have hdom_eq : partialDom f' = insert i (partialDom f) := by
                    ext j
                    simp only [partialDom, f', Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert]
                    by_cases hj : j = i
                    · subst hj; simp
                    · simp [hj]
                  have hi_not_dom : i ∉ partialDom f := by simp [partialDom, hfi_none]
                  have hdom' : (partialDom f').card + r' + 1 = k := by
                    rw [hdom_eq, Finset.card_insert_of_notMem hi_not_dom]; omega
                  have hforb' : (∑ j ∈ Finset.univ \ partialDom f', (F j).card) + (a' + 1) ≤ m := by
                    have hsub : Finset.univ \ partialDom f' ⊆ Finset.univ \ partialDom f := by
                      intro j hj
                      simp only [hdom_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
                        Finset.mem_insert, not_or] at hj ⊢
                      exact hj.2
                    have hle := Finset.sum_le_sum_of_subset (f := fun j => (F j).card) hsub
                    omega
                  have himg_sub : partialImg f ⊆ partialImg f' := by
                    intro w hw
                    simp only [partialImg, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                    obtain ⟨j, hj⟩ := hw
                    refine ⟨j, ?_⟩
                    have hne : j ≠ i := fun h => by subst h; rw [hfi_none] at hj; cases hj
                    simp [f', hne, hj]
                  have hRf' : ClauseFalsifiedByState G f' F tR.rootClause := by
                    intro l hl
                    rcases hsubR l hl with rfl | hc
                    · simp [LitFalsifiedByState, i, v, f']
                    · have hprev := hfals l hc
                      cases hls : l.sign with
                      | false =>
                          simp only [LitFalsifiedByState, hls] at hprev ⊢
                          have hne : (decodeIndVar l.var).1 ≠ i := fun h => by
                            rw [h, hfi_none] at hprev; cases hprev
                          simp [f', hne, hprev]
                      | true =>
                          simp only [LitFalsifiedByState, hls] at hprev ⊢
                          by_cases heq : (decodeIndVar l.var).1 = i
                          · rcases hprev with ⟨u, hu, _⟩ | ⟨_, hblk⟩
                            · rw [heq, hfi_none] at hu; cases hu
                            · refine Or.inl ⟨v, by simp [f', heq], ?_⟩
                              intro hveq
                              rcases hblk with hnbr | hF
                              · exact hv_not_nbr (hveq ▸ hnbr)
                              · exact hv_not_F (hveq ▸ (heq ▸ hF))
                          · rcases hprev with ⟨u, hu, hne⟩ | ⟨hnone, hblk⟩
                            · exact Or.inl ⟨u, by simp [f', heq, hu], hne⟩
                            · refine Or.inr ⟨by simp [f', heq, hnone], ?_⟩
                              rcases hblk with hnbr | hF
                              · exact Or.inl (closedNbrs_mono G himg_sub hnbr)
                              · exact Or.inr hF
                  have hR_lb := ihR hrv f' F r' (a' + 1) hpar' hdom' hforb' hRf'
                  have hcomb : Nat.choose ((r' + 1) + (a' + 1)) (r' + 1) =
                      Nat.choose ((r' + 1) + a') (r' + 1) + Nat.choose (r' + (a' + 1)) r' := by
                    have h1 : (r' + 1) + (a' + 1) = ((r' + 1) + a') + 1 := by omega
                    have h2 : r' + (a' + 1) = (r' + 1) + a' := by omega
                    rw [h1, Nat.choose_succ_succ, h2, Nat.add_comm]
                  simp only [TreeResTree.leaves]
                  omega

/-- Elementary integer binomial lower bound: `(m / r + 1) ^ r ≤ Nat.choose (m + r) r` for `1 ≤ r`. -/
theorem div_add_one_pow_le_choose (m r : Nat) (_hr : 1 ≤ r) :
    (m / r + 1) ^ r ≤ Nat.choose (m + r) r := by
  have hgen : ∀ (q t : Nat), (q + 1) ^ t ≤ Nat.choose (q * t + t) t := by
    intro q t
    induction t with
    | zero => simp
    | succ t ih =>
        have hfact : Nat.choose (q * (t + 1) + (t + 1)) (t + 1) * (t + 1) =
            (q * (t + 1) + (t + 1)) * Nat.choose (q * (t + 1) + t) t := by
          have h := Nat.add_one_mul_choose_eq (q * (t + 1) + t) t
          have heq : q * (t + 1) + t + 1 = q * (t + 1) + (t + 1) := by omega
          rw [heq] at h
          linarith
        have hmono : Nat.choose (q * t + t) t ≤ Nat.choose (q * (t + 1) + t) t :=
          Nat.choose_le_choose t (by nlinarith)
        have hmul : (q + 1) ^ (t + 1) * (t + 1) ≤
            Nat.choose (q * (t + 1) + (t + 1)) (t + 1) * (t + 1) := by
          rw [hfact]
          have hq : q * (t + 1) + (t + 1) = (q + 1) * (t + 1) := by ring
          rw [hq, Nat.pow_succ]
          calc (q + 1) ^ t * (q + 1) * (t + 1)
              = (q + 1) * (t + 1) * (q + 1) ^ t := by ring
            _ ≤ (q + 1) * (t + 1) * Nat.choose (q * t + t) t := Nat.mul_le_mul_left _ ih
            _ ≤ (q + 1) * (t + 1) * Nat.choose (q * (t + 1) + t) t := Nat.mul_le_mul_left _ hmono
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos t)
  have hle : (m / r) * r + r ≤ m + r := by
    have := Nat.div_mul_le_self m r
    omega
  exact le_trans (hgen (m / r) r) (Nat.choose_le_choose r hle)

/-- **Unconditional `TreeRes` Prover–Delayer Lower Bound (`bis_indSet_treeRes_choose_lb`):**
if every vertex set `I` of size `< k` (`1 ≤ k`) leaves at least `m` vertices outside `N_G[I]`,
then EVERY `TreeResProof` of `indSetFuncCNF G k` (and hence `indSetCNF G k` and
`vertexCoverDualCNF G (n - k)`) has at least `Nat.choose (m + (k - 1)) (k - 1)` leaves and nodes. -/
theorem bis_indSet_treeRes_choose_lb {n k m : Nat} (G : SimpleGraphSpec n)
    (hk : 1 ≤ k) (hfree : ∀ I : Finset (Fin n), I.card < k → (closedNbrs G I).card + m ≤ n) :
    (∀ t : TreeResProof (indSetFuncCNF G k),
      Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.leaves ∧
      Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.size) ∧
    (∀ t : TreeResProof (indSetCNF G k),
      Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.leaves ∧
      Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.size) := by
  have hfunc : ∀ t : TreeResProof (indSetFuncCNF G k),
      Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.leaves ∧
      Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.size := by
    intro t
    have hpar : IsPartialIS G (fun _ : Fin k => (none : Option (Fin n))) :=
      ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
    have hdom : (partialDom (fun _ : Fin k => (none : Option (Fin n)))).card + (k - 1) + 1 = k := by
      have hemp : partialDom (fun _ : Fin k => (none : Option (Fin n))) = ∅ := by
        ext i; simp [partialDom]
      rw [hemp, Finset.card_empty]; omega
    have hforb : (∑ _i ∈ Finset.univ \ partialDom (fun _ : Fin k => (none : Option (Fin n))),
        (∅ : Finset (Fin n)).card) + m ≤ m := by simp
    have hfals : ClauseFalsifiedByState G (fun _ => none) (fun _ => ∅) t.tree.rootClause := by
      rw [t.root_nil]; intro _ h; cases h
    have hlb := treeRes_pascal_lb G hfree t.tree t.valid _ _ (k - 1) m hpar hdom hforb hfals
    rw [Nat.add_comm (k - 1) m] at hlb
    exact ⟨hlb, le_trans hlb t.tree.leaves_le_size⟩
  have htree_sub : ∀ (tr : TreeResTree (k * n)),
      tr.isValid (indSetCNF G k) = true → tr.isValid (indSetFuncCNF G k) = true := by
    intro tr
    induction tr with
    | leaf c =>
        simp only [TreeResTree.isValid, decide_eq_true_eq]
        exact List.mem_append_left _
    | resolve v c l r ihL ihR =>
        simp only [TreeResTree.isValid, Bool.and_eq_true]
        intro h
        exact ⟨⟨⟨⟨⟨ihL h.1.1.1.1.1, ihR h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  refine ⟨hfunc, fun t => hfunc ⟨t.tree, htree_sub t.tree t.valid, t.root_nil⟩⟩

/-- **Unconditional `2 ^ Ω(k)` & `n ^ Ω(k)` `TreeRes` / `DPLL` Lower Bound (`bis_indSet_treeRes_and_dpll_lb`):**
under `IsBISSparseGraph G k 1 2` (`|N_G[I]| ≤ n / 2` for `|I| ≤ k`, `2 ≤ k`), every `TreeResProof`
and `DPLLRefutation` of `indSetCNF G k` has at least `((n / 2) / (k - 1) + 1) ^ (k - 1)` leaves
(hence `n ^ Ω(k)` for small `k`, and `2 ^ (k - 1)` whenever `2 * (k - 1) ≤ n`). -/
theorem bis_indSet_treeRes_and_dpll_lb {n k : Nat} (G : SimpleGraphSpec n)
    (hk : 2 ≤ k) (hsp : IsBISSparseGraph G k 1 2) :
    (∀ t : TreeResProof (indSetCNF G k),
      ((n / 2) / (k - 1) + 1) ^ (k - 1) ≤ t.tree.leaves ∧
      ((n / 2) / (k - 1) + 1) ^ (k - 1) ≤ t.tree.size) ∧
    (∀ d : DPLLRefutation (indSetCNF G k),
      ((n / 2) / (k - 1) + 1) ^ (k - 1) ≤ d.tree.leaves) ∧
    (2 * (k - 1) ≤ n →
      (∀ t : TreeResProof (indSetCNF G k), 2 ^ (k - 1) ≤ t.tree.leaves) ∧
      (∀ d : DPLLRefutation (indSetCNF G k), 2 ^ (k - 1) ≤ d.tree.leaves)) := by
  have hfree : ∀ I : Finset (Fin n), I.card < k → (closedNbrs G I).card + (n / 2) ≤ n := by
    intro I hI
    have hb := hsp I (Nat.le_of_lt hI)
    omega
  have hch := (bis_indSet_treeRes_choose_lb G (by omega) hfree).2
  have hpow := div_add_one_pow_le_choose (n / 2) (k - 1) (by omega)
  have htree : ∀ t : TreeResProof (indSetCNF G k),
      ((n / 2) / (k - 1) + 1) ^ (k - 1) ≤ t.tree.leaves ∧
      ((n / 2) / (k - 1) + 1) ^ (k - 1) ≤ t.tree.size :=
    fun t => ⟨le_trans hpow (hch t).1, le_trans hpow (hch t).2⟩
  have hdpll : ∀ d : DPLLRefutation (indSetCNF G k),
      ((n / 2) / (k - 1) + 1) ^ (k - 1) ≤ d.tree.leaves := fun d =>
    le_trans (htree d.toTreeRes).1 (dpllToTreeRes_leaves_le d.tree (emptyAssign _))
  refine ⟨htree, hdpll, fun h2k => ?_⟩
  have hbase : 2 ≤ (n / 2) / (k - 1) + 1 := by
    have h1 : k - 1 ≤ n / 2 := by omega
    have h2 : 1 ≤ (n / 2) / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have h2pow : 2 ^ (k - 1) ≤ ((n / 2) / (k - 1) + 1) ^ (k - 1) := Nat.pow_le_pow_left hbase (k - 1)
  exact ⟨fun t => le_trans h2pow (htree t).1, fun d => le_trans h2pow (hdpll d)⟩

/-! ## Section 3: BIS Partial-Independent-Set Restriction & Bottleneck-Width Engine -/

/-- A list `ρ : List (Fin k × Fin n)` is a valid partial independent-set restriction of `G` when
its slots are pairwise distinct and its vertices are pairwise distinct and non-adjacent in `G`. -/
def ValidPartialIS {n k : Nat} (G : SimpleGraphSpec n) (ρ : List (Fin k × Fin n)) : Prop :=
  (ρ.map Prod.fst).Nodup ∧
  (ρ.map Prod.snd).Nodup ∧
  ∀ p ∈ ρ, ∀ q ∈ ρ, p ≠ q → G.adj p.2 q.2 = false

/-- Slot domain of a partial restriction `ρ`. -/
def restrDom {n k : Nat} (ρ : List (Fin k × Fin n)) : Finset (Fin k) :=
  (ρ.map Prod.fst).toFinset

/-- Vertex image of a partial restriction `ρ`. -/
def restrImg {n k : Nat} (ρ : List (Fin k × Fin n)) : Finset (Fin n) :=
  (ρ.map Prod.snd).toFinset

/-- Surviving vertices outside the closed neighborhood of `restrImg ρ`. -/
def availVerts {n k : Nat} (G : SimpleGraphSpec n) (ρ : List (Fin k × Fin n)) : Finset (Fin n) :=
  Finset.univ \ closedNbrs G (restrImg ρ)

private theorem restrDom_card_le {n k : Nat} (ρ : List (Fin k × Fin n)) :
    (restrDom ρ).card ≤ ρ.length := by
  calc (restrDom ρ).card ≤ (ρ.map Prod.fst).length := List.toFinset_card_le _
    _ = ρ.length := List.length_map _

private theorem restrImg_card_le {n k : Nat} (ρ : List (Fin k × Fin n)) :
    (restrImg ρ).card ≤ ρ.length := by
  calc (restrImg ρ).card ≤ (ρ.map Prod.snd).length := List.toFinset_card_le _
    _ = ρ.length := List.length_map _

private theorem validPartialIS_cons {n k : Nat} {G : SimpleGraphSpec n}
    {ρ : List (Fin k × Fin n)} (hρ : ValidPartialIS G ρ)
    {i : Fin k} (hi : i ∉ restrDom ρ) {v : Fin n} (hv : v ∈ availVerts G ρ) :
    ValidPartialIS G ((i, v) :: ρ) := by
  have hv_not_nbr : v ∉ closedNbrs G (restrImg ρ) := (Finset.mem_sdiff.mp hv).2
  have hv_not_img : v ∉ restrImg ρ := fun hm => hv_not_nbr (subset_closedNbrs G (restrImg ρ) hm)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hi (List.mem_toFinset.mpr hm), hρ.1⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hv_not_img (List.mem_toFinset.mpr hm), hρ.2.1⟩
  · intro p hp q hq hne
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · exact False.elim (hne rfl)
    · cases hadj : G.adj v q.2 with
      | false => rfl
      | true =>
          exfalso
          have hq_img : q.2 ∈ restrImg ρ :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq', rfl⟩)
          exact hv_not_nbr ((mem_closedNbrs_iff G (restrImg ρ) v).mpr
            (Or.inr ⟨q.2, hq_img, by rw [G.symm]; exact hadj⟩))
    · cases hadj : G.adj p.2 v with
      | false => rfl
      | true =>
          exfalso
          have hp_img : p.2 ∈ restrImg ρ :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp', rfl⟩)
          exact hv_not_nbr ((mem_closedNbrs_iff G (restrImg ρ) v).mpr (Or.inr ⟨p.2, hp_img, hadj⟩))
    · exact hρ.2.2 p hp' q hq' hne

/-- Canonical assignment of a partial independent-set map `f : Fin k → Option (Fin n)`. -/
def partialToAssign {n k : Nat} (f : Fin k → Option (Fin n)) : Assignment (k * n) :=
  fun x => decide (f (decodeIndVar x).1 = some (decodeIndVar x).2)

@[simp] private theorem partialToAssign_indVar {n k : Nat} (f : Fin k → Option (Fin n))
    (i : Fin k) (v : Fin n) :
    partialToAssign f (indVar n i v) = decide (f i = some v) := by
  simp [partialToAssign, decodeIndVar_indVar]

/-- Predicate asserting that a partial independent set `f` extends `ρ` by at most `R'` slots. -/
private def ExtendsIS {n k : Nat} (G : SimpleGraphSpec n) (ρ : List (Fin k × Fin n))
    (R' : Nat) (f : Fin k → Option (Fin n)) : Prop :=
  IsPartialIS G f ∧
  (∀ p ∈ ρ, f p.1 = some p.2) ∧
  (partialDom f \ restrDom ρ).card ≤ R'

/-- Semantic implication from a set of alive slots `S ⊆ Finset.univ \ restrDom ρ` to a clause `c`
under partial restriction `ρ` and extension budget `R'`. -/
private def SlotImplies {n k : Nat} (G : SimpleGraphSpec n) (ρ : List (Fin k × Fin n))
    (R' : Nat) (S : Finset (Fin k)) (c : Clause (k * n)) : Prop :=
  ∀ f : Fin k → Option (Fin n), ExtendsIS G ρ R' f → S ⊆ partialDom f →
    c.eval (partialToAssign f) = true

/-- Clause `c` is directly satisfied (killed) by the slot assignments of `ρ`. -/
def IsHit {n k : Nat} (ρ : List (Fin k × Fin n)) (c : Clause (k * n)) : Prop :=
  ∃ p ∈ ρ, ⟨indVar n p.1 p.2, true⟩ ∈ c ∨ ∃ u : Fin n, u ≠ p.2 ∧ ⟨indVar n p.1 u, false⟩ ∈ c

/-- Decidability of `IsHit ρ c`. -/
instance instDecidableIsHit {n k : Nat} (ρ : List (Fin k × Fin n)) (c : Clause (k * n)) :
    Decidable (IsHit ρ c) := by
  unfold IsHit
  infer_instance

/-- Alive slots `i : Fin k` in which `c` contains at least `(3 / 4) * n` positive literals. -/
def GoodPosSlots {n k : Nat} (c : Clause (k * n)) : Finset (Fin k) :=
  Finset.univ.filter fun i =>
    3 * n ≤ 4 * (Finset.univ.filter fun v : Fin n => ⟨indVar n i v, true⟩ ∈ c).card

/-- Slots `i : Fin k` in which `c` contains at least one negative literal `¬x_{i, v}`. -/
def NegSlots {n k : Nat} (c : Clause (k * n)) : Finset (Fin k) :=
  Finset.univ.filter fun i => ∃ v : Fin n, ⟨indVar n i v, false⟩ ∈ c

private theorem isHit_implies_slotImplies_empty {n k : Nat} {G : SimpleGraphSpec n}
    {ρ : List (Fin k × Fin n)} {R' : Nat} {c : Clause (k * n)} (hhit : IsHit ρ c) :
    SlotImplies G ρ R' ∅ c := by
  intro f hf _
  rcases hhit with ⟨p, hp, hpos | ⟨u, hne, hneg⟩⟩
  · rw [Clause.eval_eq_true_iff]
    refine ⟨⟨indVar n p.1 p.2, true⟩, hpos, ?_⟩
    simp [Lit.eval, hf.2.1 p hp]
  · rw [Clause.eval_eq_true_iff]
    refine ⟨⟨indVar n p.1 u, false⟩, hneg, ?_⟩
    have hfu : f p.1 ≠ some u := fun heq => hne (Option.some.inj ((hf.2.1 p hp).symm.trans heq)).symm
    simp [Lit.eval, hfu]

private theorem axiom_slotImplies_small {n k : Nat} (G : SimpleGraphSpec n)
    (ρ : List (Fin k × Fin n)) (R' : Nat) {c : Clause (k * n)} (hc : c ∈ indSetFuncCNF G k) :
    ∃ S : Finset (Fin k), S ⊆ Finset.univ \ restrDom ρ ∧ S.card ≤ 1 ∧ SlotImplies G ρ R' S c := by
  rcases (mem_indSetFuncCNF_iff G c).mp hc with hbase | ⟨i, u, v, huv, rfl⟩
  · rcases (mem_indSetCNF_iff G c).mp hbase with ⟨i, rfl⟩ | ⟨i, j, u, v, hij, hconf, rfl⟩
    · by_cases hi : i ∈ restrDom ρ
      · refine ⟨∅, Finset.empty_subset _, by simp, fun f hf _ => ?_⟩
        rw [restrDom, List.mem_toFinset, List.mem_map] at hi
        rcases hi with ⟨p, hp, rfl⟩
        rw [Clause.eval_eq_true_iff]
        refine ⟨⟨indVar n p.1 p.2, true⟩, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩, ?_⟩
        simp [Lit.eval, hf.2.1 p hp]
      · refine ⟨{i}, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩),
          by simp, fun f _ hS => ?_⟩
        have hidom : i ∈ partialDom f := hS (Finset.mem_singleton_self i)
        simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hidom
        obtain ⟨v, hv⟩ := hidom
        rw [Clause.eval_eq_true_iff]
        refine ⟨⟨indVar n i v, true⟩, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, ?_⟩
        simp [Lit.eval, hv]
    · refine ⟨∅, Finset.empty_subset _, by simp, fun f hf _ => ?_⟩
      rw [Clause.eval_eq_true_iff]
      by_cases hiu : f i = some u
      · refine ⟨⟨indVar n j v, false⟩, by simp [indConflictClause], ?_⟩
        have hjv : f j ≠ some v := by
          intro hfj
          have hne_ij : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
          rcases hconf with rfl | hadj
          · exact hne_ij (hf.1.1 i j u hiu hfj)
          · have hfalse := hf.1.2 i j u v hne_ij hiu hfj
            rw [hadj] at hfalse; cases hfalse
        simp [Lit.eval, hjv]
      · refine ⟨⟨indVar n i u, false⟩, by simp [indConflictClause], ?_⟩
        simp [Lit.eval, hiu]
  · refine ⟨∅, Finset.empty_subset _, by simp, fun f _ _ => ?_⟩
    rw [Clause.eval_eq_true_iff]
    by_cases hiu : f i = some u
    · refine ⟨⟨indVar n i v, false⟩, by simp [indAtMostOneClause], ?_⟩
      have hiv : f i ≠ some v := fun hfv =>
        Nat.ne_of_lt huv (congrArg Fin.val (Option.some.inj (hiu.symm.trans hfv)))
      simp [Lit.eval, hiv]
    · refine ⟨⟨indVar n i u, false⟩, by simp [indAtMostOneClause], ?_⟩
      simp [Lit.eval, hiu]

private theorem exists_extendsIS_on_set {n k R' : Nat} {G : SimpleGraphSpec n}
    {ρ : List (Fin k × Fin n)} (hρ : ValidPartialIS G ρ)
    {I₀ : Finset (Fin n)} (hI₀_sub : I₀ ⊆ availVerts G ρ) (hI₀_ind : IsIndSet G I₀)
    (hI₀_card : R' ≤ I₀.card)
    {S : Finset (Fin k)} (hS_disj : S ⊆ Finset.univ \ restrDom ρ) (hS_card : S.card ≤ R') :
    ∃ f : Fin k → Option (Fin n),
      ExtendsIS G ρ R' f ∧ S ⊆ partialDom f ∧ ∀ i v, f i = some v → v ∈ I₀ ∨ (i, v) ∈ ρ := by
  classical
  obtain ⟨I₁, hI₁_sub, hI₁_card⟩ := Finset.exists_subset_card_eq (le_trans hS_card hI₀_card)
  have hbij : Nonempty (S ≃ I₁) := Fintype.card_eq.mp (by simp [hI₁_card])
  obtain ⟨e⟩ := hbij
  let f : Fin k → Option (Fin n) := fun i =>
    if hS : i ∈ S then some (e ⟨i, hS⟩).val
    else match ρ.find? (fun p => decide (p.1 = i)) with
      | some p => some p.2
      | none => none
  have hf_ρ : ∀ p ∈ ρ, f p.1 = some p.2 := by
    intro p hp
    have hp_not_S : p.1 ∉ S := fun hm =>
      (Finset.mem_sdiff.mp (hS_disj hm)).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    have hfind : ∃ q ∈ ρ, q.1 = p.1 ∧ ρ.find? (fun r => decide (r.1 = p.1)) = some q := by
      cases hq : ρ.find? (fun r => decide (r.1 = p.1)) with
      | none =>
          exfalso
          have h := List.find?_eq_none.mp hq p hp
          simp at h
      | some q =>
          have hqt := List.find?_some (p := fun r : Fin k × Fin n => decide (r.1 = p.1)) hq
          exact ⟨q, List.mem_of_find?_eq_some hq, of_decide_eq_true hqt, rfl⟩
    obtain ⟨q, hq_mem, hq_fst, hq_eq⟩ := hfind
    have hqp : q = p := by
      -- Both `q` and `p` lie in `ρ` with `q.1 = p.1`, and `(ρ.map Prod.fst).Nodup`.
      have hnod := hρ.1
      clear hq_eq hp_not_S f e I₁ hI₁_sub hI₁_card hS_disj hS_card hI₀_sub
      induction ρ with
      | nil => cases hp
      | cons r rs ih =>
          rw [List.map_cons, List.nodup_cons] at hnod
          rcases List.mem_cons.mp hq_mem with rfl | hq' <;> rcases List.mem_cons.mp hp with rfl | hp'
          · rfl
          · exfalso; exact hnod.1 (List.mem_map.mpr ⟨p, hp', hq_fst.symm⟩)
          · exfalso; exact hnod.1 (List.mem_map.mpr ⟨q, hq', hq_fst⟩)
          · exact ih ⟨hnod.2, (List.nodup_cons.mp (by simpa using hρ.2.1)).2,
              fun a ha b hb hne => hρ.2.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hne⟩
              hp' hq' hnod.2
    subst hqp
    simp [f, hp_not_S, hq_eq]
  have hf_case : ∀ i v, f i = some v →
      (∃ hS : i ∈ S, v = (e ⟨i, hS⟩).val) ∨ (i ∉ S ∧ (i, v) ∈ ρ) := by
    intro i v hfv
    dsimp only [f] at hfv
    split_ifs at hfv with hiS
    · exact Or.inl ⟨hiS, (Option.some.inj hfv).symm⟩
    · cases hq : ρ.find? (fun r => decide (r.1 = i)) with
      | none => rw [hq] at hfv; cases hfv
      | some q =>
          rw [hq] at hfv
          have hqv : q.2 = v := Option.some.inj hfv
          have hqt := List.find?_some (p := fun r : Fin k × Fin n => decide (r.1 = i)) hq
          have hqi : q.1 = i := of_decide_eq_true hqt
          have hqmem : q ∈ ρ := List.mem_of_find?_eq_some hq
          have hqeq : q = (i, v) := Prod.ext hqi hqv
          exact Or.inr ⟨hiS, hqeq ▸ hqmem⟩
  have hI₁_avail : ∀ v ∈ I₁, v ∈ availVerts G ρ := fun v hv => hI₀_sub (hI₁_sub hv)
  have hpar : IsPartialIS G f := by
    constructor
    · intro i j v hi hj
      rcases hf_case i v hi with ⟨hiS, hvi⟩ | ⟨_, hiρ⟩ <;>
        rcases hf_case j v hj with ⟨hjS, hvj⟩ | ⟨_, hjρ⟩
      · have hsub : (e ⟨i, hiS⟩ : I₁) = e ⟨j, hjS⟩ := Subtype.ext (hvi.symm.trans hvj)
        exact congrArg Subtype.val (e.injective hsub)
      · exfalso
        have hv_av := hI₁_avail _ (e ⟨i, hiS⟩).property
        have hv_img : (e ⟨i, hiS⟩).val ∈ restrImg ρ :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨(j, v), hjρ, hvi⟩)
        exact (Finset.mem_sdiff.mp hv_av).2 (subset_closedNbrs G (restrImg ρ) hv_img)
      · exfalso
        have hv_av := hI₁_avail _ (e ⟨j, hjS⟩).property
        have hv_img : (e ⟨j, hjS⟩).val ∈ restrImg ρ :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, v), hiρ, hvj⟩)
        exact (Finset.mem_sdiff.mp hv_av).2 (subset_closedNbrs G (restrImg ρ) hv_img)
      · by_contra hne
        have hnod := hρ.2.1
        clear hf_case hf_ρ f e I₁ hI₁_sub hI₁_card hS_disj hS_card hI₁_avail hi hj hI₀_sub
        induction ρ with
        | nil => cases hiρ
        | cons r rs ih =>
            rw [List.map_cons, List.nodup_cons] at hnod
            rcases List.mem_cons.mp hiρ with rfl | hi' <;> rcases List.mem_cons.mp hjρ with heq | hj'
            · exact hne (Prod.mk.inj heq).1.symm
            · exact hnod.1 (List.mem_map.mpr ⟨(j, v), hj', rfl⟩)
            · have : r.2 = v := (Prod.mk.inj heq).2.symm
              exact hnod.1 (List.mem_map.mpr ⟨(i, v), hi', this.symm⟩)
            · exact ih ⟨(List.nodup_cons.mp (by simpa using hρ.1)).2, hnod.2,
                fun a ha b hb hne' => hρ.2.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hne'⟩
                hi' hj' hnod.2
    · intro i j u v hne hi hj
      rcases hf_case i u hi with ⟨hiS, rfl⟩ | ⟨_, hiρ⟩ <;>
        rcases hf_case j v hj with ⟨hjS, rfl⟩ | ⟨_, hjρ⟩
      · exact hI₀_ind _ (hI₁_sub (e ⟨i, hiS⟩).property) _ (hI₁_sub (e ⟨j, hjS⟩).property)
      · cases hadj : G.adj (e ⟨i, hiS⟩).val v with
        | false => rfl
        | true =>
            exfalso
            have hv_img : v ∈ restrImg ρ :=
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨(j, v), hjρ, rfl⟩)
            exact (Finset.mem_sdiff.mp (hI₁_avail _ (e ⟨i, hiS⟩).property)).2
              ((mem_closedNbrs_iff G (restrImg ρ) _).mpr (Or.inr ⟨v, hv_img, by rw [G.symm]; exact hadj⟩))
      · cases hadj : G.adj u (e ⟨j, hjS⟩).val with
        | false => rfl
        | true =>
            exfalso
            have hu_img : u ∈ restrImg ρ :=
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, u), hiρ, rfl⟩)
            exact (Finset.mem_sdiff.mp (hI₁_avail _ (e ⟨j, hjS⟩).property)).2
              ((mem_closedNbrs_iff G (restrImg ρ) _).mpr (Or.inr ⟨u, hu_img, hadj⟩))
      · exact hρ.2.2 (i, u) hiρ (j, v) hjρ (fun heq => hne (Prod.mk.inj heq).1)
  have hdom_sub : partialDom f \ restrDom ρ ⊆ S := by
    intro i hi
    simp only [partialDom, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.isSome_iff_exists] at hi
    obtain ⟨⟨v, hv⟩, hnotρ⟩ := hi
    rcases hf_case i v hv with ⟨hiS, _⟩ | ⟨_, hiρ⟩
    · exact hiS
    · exact False.elim (hnotρ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, v), hiρ, rfl⟩)))
  refine ⟨f, ⟨hpar, hf_ρ, le_trans (Finset.card_le_card hdom_sub) hS_card⟩,
    (fun i hiS => by simp [partialDom, f, hiS]), fun i v hv => ?_⟩
  rcases hf_case i v hv with ⟨hiS, rfl⟩ | ⟨_, hiρ⟩
  · exact Or.inl (hI₁_sub (e ⟨i, hiS⟩).property)
  · exact Or.inr hiρ

private theorem isPartialIS_update_some {n k : Nat} {G : SimpleGraphSpec n}
    {f₁ : Fin k → Option (Fin n)} (hpar₁ : IsPartialIS G f₁)
    (i : Fin k) {v : Fin n} (hv : v ∉ closedNbrs G (partialImg f₁)) :
    IsPartialIS G (fun j => if j = i then some v else f₁ j) := by
  constructor
  · intro j₁ j₂ w h1 h2
    by_cases hj1 : j₁ = i <;> by_cases hj2 : j₂ = i
    · exact hj1.trans hj2.symm
    · simp only [hj1, hj2, ↓reduceIte] at h1 h2
      have hw : w = v := (Option.some.inj h1).symm; subst hw
      exact False.elim (hv (subset_closedNbrs G _ (by simp [partialImg]; exact ⟨j₂, h2⟩)))
    · simp only [hj1, hj2, ↓reduceIte] at h1 h2
      have hw : w = v := (Option.some.inj h2).symm; subst hw
      exact False.elim (hv (subset_closedNbrs G _ (by simp [partialImg]; exact ⟨j₁, h1⟩)))
    · simp only [hj1, hj2, ↓reduceIte] at h1 h2; exact hpar₁.1 j₁ j₂ w h1 h2
  · intro j₁ j₂ u₁ u₂ hne h1 h2
    by_cases hj1 : j₁ = i <;> by_cases hj2 : j₂ = i
    · exact False.elim (hne (hj1.trans hj2.symm))
    · simp only [hj1, hj2, ↓reduceIte] at h1 h2
      have hu1 : u₁ = v := (Option.some.inj h1).symm; subst hu1
      cases hadj : G.adj u₁ u₂ with
      | false => rfl
      | true =>
          exfalso
          exact hv ((mem_closedNbrs_iff G _ u₁).mpr
            (Or.inr ⟨u₂, by simp [partialImg]; exact ⟨j₂, h2⟩, by rw [G.symm]; exact hadj⟩))
    · simp only [hj1, hj2, ↓reduceIte] at h1 h2
      have hu2 : u₂ = v := (Option.some.inj h2).symm; subst hu2
      cases hadj : G.adj u₁ u₂ with
      | false => rfl
      | true =>
          exfalso
          exact hv ((mem_closedNbrs_iff G _ u₂).mpr
            (Or.inr ⟨u₁, by simp [partialImg]; exact ⟨j₁, h1⟩, hadj⟩))
    · simp only [hj1, hj2, ↓reduceIte] at h1 h2; exact hpar₁.2 j₁ j₂ u₁ u₂ hne h1 h2

private theorem dagSteps_first_nonSmall {n V k R' : Nat} {F : CNF V}
    {dom : Finset (Fin k)} {Pred : (Fin k → Option (Fin n)) → Prop}
    {toAss : (Fin k → Option (Fin n)) → Assignment V}
    (hR'4 : 4 ≤ R')
    (hax : ∀ {c : Clause V}, c ∈ F →
      ∃ S : Finset (Fin k), S ⊆ Finset.univ \ dom ∧ S.card ≤ 1 ∧
        ∀ f, Pred f → S ⊆ partialDom f → c.eval (toAss f) = true) :
    ∀ (prev : List (Clause V)) (steps : List (DAGResStep V)),
      dagStepsValid F prev steps = true →
      (∀ c ∈ prev, ∃ S : Finset (Fin k), S ⊆ Finset.univ \ dom ∧ S.card ≤ R' / 4 ∧
        ∀ f, Pred f → S ⊆ partialDom f → c.eval (toAss f) = true) →
      (∃ step ∈ steps, ¬ ∃ S : Finset (Fin k), S ⊆ Finset.univ \ dom ∧ S.card ≤ R' / 4 ∧
        ∀ f, Pred f → S ⊆ partialDom f → step.clause.eval (toAss f) = true) →
      ∃ step ∈ steps,
        (¬ ∃ S : Finset (Fin k), S ⊆ Finset.univ \ dom ∧ S.card ≤ R' / 4 ∧
          ∀ f, Pred f → S ⊆ partialDom f → step.clause.eval (toAss f) = true) ∧
        ∃ S : Finset (Fin k), S ⊆ Finset.univ \ dom ∧ S.card ≤ R' / 2 ∧
          ∀ f, Pred f → S ⊆ partialDom f → step.clause.eval (toAss f) = true := by
  classical
  intro prev steps
  induction steps generalizing prev with
  | nil => intro _ _ ⟨_, hm, _⟩; cases hm
  | cons st ss ih =>
      intro hv hprev hex
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      by_cases hst : ∃ S : Finset (Fin k), S ⊆ Finset.univ \ dom ∧ S.card ≤ R' / 4 ∧
          ∀ f, Pred f → S ⊆ partialDom f → st.clause.eval (toAss f) = true
      · have hprev' : ∀ c ∈ prev ++ [st.clause],
            ∃ S : Finset (Fin k), S ⊆ Finset.univ \ dom ∧ S.card ≤ R' / 4 ∧
              ∀ f, Pred f → S ⊆ partialDom f → c.eval (toAss f) = true := fun c hc => by
          rcases List.mem_append.mp hc with h | h
          · exact hprev c h
          · simp only [List.mem_singleton] at h; subst h; exact hst
        have htail : ∃ step ∈ ss,
            ¬ ∃ S : Finset (Fin k), S ⊆ Finset.univ \ dom ∧ S.card ≤ R' / 4 ∧
              ∀ f, Pred f → S ⊆ partialDom f → step.clause.eval (toAss f) = true := by
          rcases hex with ⟨step, hm, hns⟩
          rcases List.mem_cons.mp hm with rfl | ht
          · exact False.elim (hns hst)
          · exact ⟨step, ht, hns⟩
        obtain ⟨step, hm, hns, hS⟩ := ih (prev ++ [st.clause]) hv.2 hprev' htail
        exact ⟨step, List.mem_cons_of_mem _ hm, hns, hS⟩
      · refine ⟨st, List.mem_cons_self, hst, ?_⟩
        cases st with
        | axiomClause c =>
            simp only [DAGResStep.isValid, decide_eq_true_eq] at hv
            obtain ⟨S, hSub, hSc, hSi⟩ := hax hv.1
            exact False.elim (hst ⟨S, hSub, by omega, hSi⟩)
        | weaken idx c =>
            simp only [DAGResStep.isValid] at hv
            cases hget : prev[idx]? with
            | none => rw [hget] at hv; cases hv.1
            | some c₀ =>
                rw [hget] at hv
                obtain ⟨S, hSub, hSc, hSi⟩ := hprev c₀ (List.mem_of_getElem? hget)
                refine False.elim (hst ⟨S, hSub, hSc, fun f hf hSf => ?_⟩)
                obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ _).mp (hSi f hf hSf)
                have hlc : l ∈ c := of_decide_eq_true ((List.all_eq_true.mp hv.1) l hl)
                exact (Clause.eval_eq_true_iff _ _).mpr ⟨l, hlc, hev⟩
        | resolve v iL iR c =>
            simp only [DAGResStep.isValid] at hv
            cases hL : prev[iL]? with
            | none => rw [hL] at hv; cases hv.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hv; cases hv.1
                | some cR =>
                    rw [hL, hR] at hv
                    simp only [Bool.and_eq_true] at hv
                    obtain ⟨S₁, hSub1, hSc1, hSi1⟩ := hprev cL (List.mem_of_getElem? hL)
                    obtain ⟨S₂, hSub2, hSc2, hSi2⟩ := hprev cR (List.mem_of_getElem? hR)
                    refine ⟨S₁ ∪ S₂, Finset.union_subset hSub1 hSub2, ?_, fun f hf hSf => ?_⟩
                    · have hu := Finset.card_union_le S₁ S₂; omega
                    · have h1 := hSi1 f hf (Finset.Subset.trans Finset.subset_union_left hSf)
                      have h2 := hSi2 f hf (Finset.Subset.trans Finset.subset_union_right hSf)
                      cases hfv : toAss f v with
                      | false =>
                          obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ _).mp h1
                          rcases (Bool.or_eq_true _ _).mp ((List.all_eq_true.mp hv.1.1.2) l hl) with
                            heq | hmem
                          · rw [of_decide_eq_true heq] at hev; simp [Lit.eval, hfv] at hev
                          · exact (Clause.eval_eq_true_iff _ _).mpr ⟨l, of_decide_eq_true hmem, hev⟩
                      | true =>
                          obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ _).mp h2
                          rcases (Bool.or_eq_true _ _).mp ((List.all_eq_true.mp hv.1.2) l hl) with
                            heq | hmem
                          · rw [of_decide_eq_true heq] at hev; simp [Lit.eval, hfv] at hev
                          · exact (Clause.eval_eq_true_iff _ _).mpr ⟨l, of_decide_eq_true hmem, hev⟩

/-- **BIS Restriction Bottleneck-Width Theorem (`bis_indSet_bottleneck_of_restriction`):**
under any valid partial independent-set restriction `ρ` (`|ρ| + R' ≤ R`, `4 ≤ R'`,
`IsBISSparseGraph G R 1 4`) such that `availVerts G ρ` still contains an independent set of size
`R'`, every `DAGResProof (indSetFuncCNF G k)` contains a clause `c` not hit by `ρ` with either
`≥ R' / 4 + 1` alive `GoodPosSlots` or `≥ R' / 2 + 1` alive `NegSlots`. -/
theorem bis_indSet_bottleneck_of_restriction {n k R R' : Nat} (G : SimpleGraphSpec n)
    (ρ : List (Fin k × Fin n)) (hρ : ValidPartialIS G ρ)
    (hR'4 : 4 ≤ R') (hsum : ρ.length + R' ≤ R) (hsp : IsBISSparseGraph G R 1 4)
    (hI₀ : ∃ I₀ : Finset (Fin n), I₀ ⊆ availVerts G ρ ∧ IsIndSet G I₀ ∧ R' ≤ I₀.card)
    (π : DAGResProof (indSetFuncCNF G k)) :
    ∃ step ∈ π.steps,
      ¬ IsHit ρ step.clause ∧
      (R' / 4 + 1 ≤ (GoodPosSlots step.clause \ restrDom ρ).card ∨
       R' / 2 + 1 ≤ (NegSlots step.clause \ restrDom ρ).card) := by
  classical
  obtain ⟨I₀, hI₀_sub, hI₀_ind, hI₀_card⟩ := hI₀
  let Small : Clause (k * n) → Prop :=
    fun c => ∃ S : Finset (Fin k), S ⊆ Finset.univ \ restrDom ρ ∧ S.card ≤ R' / 4 ∧
      SlotImplies G ρ R' S c
  have hnil_not_small : ¬ Small [] := by
    rintro ⟨S, hSsub, hScard, hSimp⟩
    obtain ⟨f, hf, hSdom, _⟩ := exists_extendsIS_on_set hρ hI₀_sub hI₀_ind hI₀_card hSsub (by omega)
    have ht := hSimp f hf hSdom
    simp [Clause.eval] at ht
  have hex_bad : ∃ step ∈ π.steps, ¬ Small step.clause := by
    refine ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, ?_⟩
    rw [π.last_nil]; exact hnil_not_small
  obtain ⟨step, hstep_mem, hnotSmall, hexS⟩ :=
    dagSteps_first_nonSmall (n := n) (Pred := ExtendsIS G ρ R') (toAss := partialToAssign)
      hR'4 (axiom_slotImplies_small G ρ R') [] π.steps π.valid (fun _ h => by cases h) hex_bad
  have hnotHit : ¬ IsHit ρ step.clause := fun hhit =>
    hnotSmall ⟨∅, Finset.empty_subset _, by simp, isHit_implies_slotImplies_empty hhit⟩
  -- Pick minimum-cardinality `S*` implying `step.clause`.
  let P : Nat → Prop := fun m => ∃ S : Finset (Fin k), S ⊆ Finset.univ \ restrDom ρ ∧
    S.card = m ∧ SlotImplies G ρ R' S step.clause
  have hexP : ∃ m : Nat, P m := by
    rcases hexS with ⟨S, hSub, _, hSi⟩
    exact ⟨S.card, S, hSub, rfl, hSi⟩
  obtain ⟨Sstar, hSsub, hScard_eq, hSimp⟩ := Nat.find_spec hexP
  rcases hexS with ⟨S₀, hS₀sub, hS₀c, hS₀i⟩
  have hS_le : Sstar.card ≤ R' / 2 := by
    rw [hScard_eq]; exact le_trans (Nat.find_min' hexP ⟨S₀, hS₀sub, rfl, hS₀i⟩) hS₀c
  have hS_gt : R' / 4 + 1 ≤ Sstar.card := by
    by_contra hlt
    exact hnotSmall ⟨Sstar, hSsub, by omega, hSimp⟩
  have hS_min : ∀ i ∈ Sstar, ¬ SlotImplies G ρ R' (Sstar.erase i) step.clause := by
    intro i hi himp
    have hlt : (Sstar.erase i).card < Nat.find hexP := by
      rw [← hScard_eq]; exact Finset.card_erase_lt_of_mem hi
    exact Nat.find_min hexP hlt
      ⟨Sstar.erase i, Finset.Subset.trans (Finset.erase_subset i Sstar) hSsub, rfl, himp⟩
  -- For any `i ∈ Sstar`, either `i ∈ GoodPosSlots step.clause` or `NegSlots \ restrDom ρ` has size `≥ R' / 2 + 1`.
  have hper_slot : ∀ i ∈ Sstar,
      i ∈ GoodPosSlots step.clause ∨ R' / 2 + 1 ≤ (NegSlots step.clause \ restrDom ρ).card := by
    intro i hiS
    have hex_f : ∃ f : Fin k → Option (Fin n), ExtendsIS G ρ R' f ∧
        Sstar.erase i ⊆ partialDom f ∧ step.clause.eval (partialToAssign f) = false := by
      by_contra hnone
      apply hS_min i hiS
      intro f hf hdom
      by_contra hne
      exact hnone ⟨f, hf, hdom, Bool.eq_false_of_not_eq_true hne⟩
    obtain ⟨f, hf, hdom_er, hfalse⟩ := hex_f
    have hi_none : f i = none := by
      cases hfi : f i with
      | none => rfl
      | some v =>
          exfalso
          have hsub : Sstar ⊆ partialDom f := by
            intro j hj
            by_cases hji : j = i
            · subst hji; simp [partialDom, hfi]
            · exact hdom_er (Finset.mem_erase.mpr ⟨hji, hj⟩)
          have ht := hSimp f hf hsub
          rw [ht] at hfalse; cases hfalse
    -- Helper: given `f₁` extending `ρ` with `|dom f₁ \ restrDom ρ| < R'`, `f₁ i = none`,
    -- `Sstar.erase i ⊆ dom f₁`, and `eval f₁ = false`, every `v ∉ N_G[img f₁]` must appear positively.
    have hgood_of_strict : ∀ f₁ : Fin k → Option (Fin n),
        IsPartialIS G f₁ → (∀ p ∈ ρ, f₁ p.1 = some p.2) →
        (partialDom f₁ \ restrDom ρ).card < R' → f₁ i = none →
        Sstar.erase i ⊆ partialDom f₁ → step.clause.eval (partialToAssign f₁) = false →
        i ∈ GoodPosSlots step.clause := by
      intro f₁ hpar₁ hρ₁ hlt₁ hi₁ hdom₁ hfalse₁
      have hpos_mem : ∀ v : Fin n, v ∉ closedNbrs G (partialImg f₁) →
          ⟨indVar n i v, true⟩ ∈ step.clause := by
        intro v hv
        let f₂ : Fin k → Option (Fin n) := fun j => if j = i then some v else f₁ j
        have hpar₂ : IsPartialIS G f₂ := isPartialIS_update_some hpar₁ i hv
        have hi_not_ρ : i ∉ restrDom ρ := (Finset.mem_sdiff.mp (hSsub hiS)).2
        have hρ₂ : ∀ p ∈ ρ, f₂ p.1 = some p.2 := by
          intro p hp
          have hne : p.1 ≠ i := fun h => hi_not_ρ (h ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
          simp [f₂, hne, hρ₁ p hp]
        have hdom₂_sub : partialDom f₂ \ restrDom ρ ⊆ insert i (partialDom f₁ \ restrDom ρ) := by
          intro j hj
          simp only [partialDom, f₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert] at hj ⊢
          by_cases hji : j = i
          · exact Or.inl hji
          · simp only [hji, ↓reduceIte] at hj
            exact Or.inr hj
        have hcard₂ : (partialDom f₂ \ restrDom ρ).card ≤ R' := by
          have h1 := Finset.card_le_card hdom₂_sub
          have h2 := Finset.card_insert_le i (partialDom f₁ \ restrDom ρ)
          omega
        have hSdom₂ : Sstar ⊆ partialDom f₂ := by
          intro j hj
          by_cases hji : j = i
          · subst hji; simp [partialDom, f₂]
          · have h1 := hdom₁ (Finset.mem_erase.mpr ⟨hji, hj⟩)
            simp only [partialDom, f₂, Finset.mem_filter, Finset.mem_univ, true_and, hji, ↓reduceIte] at h1 ⊢
            exact h1
        have htrue₂ := hSimp f₂ ⟨hpar₂, hρ₂, hcard₂⟩ hSdom₂
        obtain ⟨l, hl_mem, hl_ev⟩ := (Clause.eval_eq_true_iff _ _).mp htrue₂
        by_cases hleq : l = ⟨indVar n i v, true⟩
        · exact hleq ▸ hl_mem
        · exfalso
          have hdiff : l.eval (partialToAssign f₁) = true := by
            by_cases hvar : l.var = indVar n i v
            · have hsign : l.sign = false := by
                cases hs : l.sign with
                | false => rfl
                | true => exact False.elim (hleq (by cases l; simp_all))
              have hf2v : partialToAssign f₂ l.var = true := by simp [hvar, f₂]
              simp [Lit.eval, hsign, hf2v] at hl_ev
            · have heq_val : partialToAssign f₂ l.var = partialToAssign f₁ l.var := by
                dsimp only [partialToAssign, f₂]
                by_cases h1 : (decodeIndVar l.var).1 = i
                · have h2 : (decodeIndVar l.var).2 ≠ v := fun heq => hvar (by
                    rw [← indVar_decodeIndVar l.var, h1, heq])
                  simp [h1, hi₁, h2.symm]
                · simp [h1]
              simpa [Lit.eval, heq_val] using hl_ev
          have hc1 := (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl_mem, hdiff⟩
          rw [hc1] at hfalse₁; cases hfalse₁
      have himg_card : (partialImg f₁).card ≤ R := by
        have hdom_le : (partialDom f₁).card ≤ (restrDom ρ).card + (partialDom f₁ \ restrDom ρ).card := by
          have hsub : partialDom f₁ ⊆ restrDom ρ ∪ (partialDom f₁ \ restrDom ρ) := by
            intro j hj
            by_cases h : j ∈ restrDom ρ
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, h⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have h1 := partialImg_card_le_dom f₁
        have h2 := restrDom_card_le ρ
        omega
      have hnbr_ub := hsp (partialImg f₁) himg_card
      have hsub_pos : Finset.univ \ closedNbrs G (partialImg f₁) ⊆
          Finset.univ.filter (fun v : Fin n => ⟨indVar n i v, true⟩ ∈ step.clause) := by
        intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hv ⊢
        exact hpos_mem v hv
      have hcard_free : (Finset.univ \ closedNbrs G (partialImg f₁)).card =
          n - (closedNbrs G (partialImg f₁)).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle_pos := Finset.card_le_card hsub_pos
      rw [hcard_free] at hle_pos
      have hnbr_le_n : (closedNbrs G (partialImg f₁)).card ≤ n := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (closedNbrs G (partialImg f₁))
      simp only [GoodPosSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    by_cases hlt : (partialDom f \ restrDom ρ).card < R'
    · exact Or.inl (hgood_of_strict f hf.1 hf.2.1 hlt hi_none hdom_er hfalse)
    · have heqR' : (partialDom f \ restrDom ρ).card = R' := by have := hf.2.2; omega
      let T : Finset (Fin k) := (partialDom f \ restrDom ρ) \ (Sstar.erase i)
      have hT_card : R' / 2 + 1 ≤ T.card := by
        have hsub : T ∪ (Sstar.erase i) ⊇ partialDom f \ restrDom ρ := by
          intro j hj
          by_cases h : j ∈ Sstar.erase i
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, h⟩)
        have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le T (Sstar.erase i))
        have her : (Sstar.erase i).card = Sstar.card - 1 := Finset.card_erase_of_mem hiS
        omega
      by_cases hex_drop : ∃ j ∈ T,
          step.clause.eval (partialToAssign (fun s => if s = j then none else f s)) = false
      · obtain ⟨j, hjT, hfalse_j⟩ := hex_drop
        let f₁ : Fin k → Option (Fin n) := fun s => if s = j then none else f s
        have hj_dom : j ∈ partialDom f \ restrDom ρ := (Finset.mem_sdiff.mp hjT).1
        have hj_not_er : j ∉ Sstar.erase i := (Finset.mem_sdiff.mp hjT).2
        have hj_not_ρ : j ∉ restrDom ρ := (Finset.mem_sdiff.mp hj_dom).2
        have hpar₁ : IsPartialIS G f₁ := by
          refine ⟨fun a b w h1 h2 => ?_, fun a b u w hne h1 h2 => ?_⟩
          · dsimp only [f₁] at h1 h2
            split_ifs at h1 h2
            exact hf.1.1 a b w h1 h2
          · dsimp only [f₁] at h1 h2
            split_ifs at h1 h2
            exact hf.1.2 a b u w hne h1 h2
        have hρ₁ : ∀ p ∈ ρ, f₁ p.1 = some p.2 := by
          intro p hp
          have hne : p.1 ≠ j := fun h => hj_not_ρ (h ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
          simp [f₁, hne, hf.2.1 p hp]
        have hdom₁_eq : partialDom f₁ \ restrDom ρ = (partialDom f \ restrDom ρ).erase j := by
          ext s
          simp only [partialDom, f₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          by_cases hsj : s = j
          · subst hsj; simp
          · simp [hsj]
        have hlt₁ : (partialDom f₁ \ restrDom ρ).card < R' := by
          rw [hdom₁_eq, ← heqR']; exact Finset.card_erase_lt_of_mem hj_dom
        have hi₁ : f₁ i = none := by dsimp only [f₁]; split_ifs <;> simp [hi_none]
        have hdom₁ : Sstar.erase i ⊆ partialDom f₁ := by
          intro s hs
          have hsj : s ≠ j := fun h => hj_not_er (h ▸ hs)
          have h1 := hdom_er hs
          simp only [partialDom, f₁, Finset.mem_filter, Finset.mem_univ, true_and, hsj, ↓reduceIte] at h1 ⊢
          exact h1
        exact Or.inl (hgood_of_strict f₁ hpar₁ hρ₁ hlt₁ hi₁ hdom₁ hfalse_j)
      · right
        have hT_sub : T ⊆ NegSlots step.clause \ restrDom ρ := by
          intro j hjT
          have hj_dom : j ∈ partialDom f \ restrDom ρ := (Finset.mem_sdiff.mp hjT).1
          have hj_not_ρ : j ∉ restrDom ρ := (Finset.mem_sdiff.mp hj_dom).2
          have hj_in : j ∈ partialDom f := (Finset.mem_sdiff.mp hj_dom).1
          simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hj_in
          obtain ⟨v, hfv⟩ := hj_in
          let f₁ : Fin k → Option (Fin n) := fun s => if s = j then none else f s
          have htrue₁ : step.clause.eval (partialToAssign f₁) = true := by
            cases hev : step.clause.eval (partialToAssign f₁) with
            | true => rfl
            | false => exact False.elim (hex_drop ⟨j, hjT, hev⟩)
          obtain ⟨l, hl_mem, hl_ev⟩ := (Clause.eval_eq_true_iff _ _).mp htrue₁
          have hneg : l = ⟨indVar n j v, false⟩ := by
            by_contra hne
            have hsame : l.eval (partialToAssign f) = true := by
              by_cases hvar : l.var = indVar n j v
              · have hsign : l.sign = true := by
                  cases hs : l.sign with
                  | true => rfl
                  | false => exact False.elim (hne (by cases l; simp_all))
                have hf1v : partialToAssign f₁ l.var = false := by simp [hvar, f₁]
                simp [Lit.eval, hsign, hf1v] at hl_ev
              · have heq_val : partialToAssign f₁ l.var = partialToAssign f l.var := by
                  dsimp only [partialToAssign, f₁]
                  by_cases h1 : (decodeIndVar l.var).1 = j
                  · have h2 : (decodeIndVar l.var).2 ≠ v := fun heq => hvar (by
                      rw [← indVar_decodeIndVar l.var, h1, heq])
                    simp [h1, hfv, h2.symm]
                  · simp [h1]
                simpa [Lit.eval, heq_val] using hl_ev
            have hc := (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl_mem, hsame⟩
            rw [hc] at hfalse; cases hfalse
          refine Finset.mem_sdiff.mpr ⟨?_, hj_not_ρ⟩
          simp only [NegSlots, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨v, hneg ▸ hl_mem⟩
        exact le_trans hT_card (Finset.card_le_card hT_sub)
  refine ⟨step, hstep_mem, hnotHit, ?_⟩
  by_cases hneg_big : R' / 2 + 1 ≤ (NegSlots step.clause \ restrDom ρ).card
  · exact Or.inr hneg_big
  · left
    have hS_good : Sstar ⊆ GoodPosSlots step.clause \ restrDom ρ := by
      intro i hiS
      refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp (hSsub hiS)).2⟩
      rcases hper_slot i hiS with hg | hn
      · exact hg
      · exact False.elim (hneg_big hn)
    exact le_trans hS_gt (Finset.card_le_card hS_good)

/-! ### Parallel Bottleneck Engine for Explicit Vertex-Cover `vertexCoverCNF G (n - k)` -/

/-- Canonical assignment of `vertexCoverCNF G (n - k)` induced by a partial independent set
`f : Fin k → Option (Fin n)` (putting all non-image vertices into the cover: `y_v = true` iff
`v ∉ img(f)`, `z_{i, v} = true` iff `f i = some v`). -/
def partialToVCAssign {n k : Nat} (f : Fin k → Option (Fin n)) : Assignment (n + k * n) :=
  fun x =>
    if hx : x.val < n then
      decide (∀ i : Fin k, f i ≠ some ⟨x.val, hx⟩)
    else
      let y : Fin (k * n) := ⟨x.val - n, by omega⟩
      decide (f (decodeIndVar y).1 = some (decodeIndVar y).2)

@[simp] private theorem partialToVCAssign_vcVertexVar {n k : Nat} (f : Fin k → Option (Fin n))
    (v : Fin n) :
    partialToVCAssign f (vcVertexVar v) = decide (∀ i : Fin k, f i ≠ some v) := by
  by_cases h : ∀ i : Fin k, f i ≠ some v <;> simp [partialToVCAssign, vcVertexVar, v.isLt, Fin.eta, h]

@[simp] private theorem partialToVCAssign_vcSelVar {n k : Nat} (f : Fin k → Option (Fin n))
    (i : Fin k) (v : Fin n) :
    partialToVCAssign f (vcSelVar i v) = decide (f i = some v) := by
  have hnot : ¬ (n + (indVar n i v).val < n) := by omega
  simp [partialToVCAssign, vcSelVar, hnot, decodeIndVar_indVar]

/-- Available vertices for joint `(D, ρ)` vertex-cover restriction: outside `D ∪ N_G[img(ρ)]`. -/
def vcAvailVerts {n k : Nat} (G : SimpleGraphSpec n) (D : Finset (Fin n))
    (ρ : List (Fin k × Fin n)) : Finset (Fin n) :=
  Finset.univ \ (D ∪ closedNbrs G (restrImg ρ))

/-- Clause `c : Clause (n + k * n)` is directly satisfied by a joint `(D, ρ)` cover-deletion and
partial-IS restriction. -/
def IsVCHit {n k : Nat} (D : Finset (Fin n)) (ρ : List (Fin k × Fin n))
    (c : Clause (n + k * n)) : Prop :=
  (∃ w ∈ D, ⟨vcVertexVar w, true⟩ ∈ c ∨ ∃ j : Fin k, ⟨vcSelVar j w, false⟩ ∈ c) ∨
  (∃ p ∈ ρ, ⟨vcSelVar p.1 p.2, true⟩ ∈ c ∨ ⟨vcVertexVar p.2, false⟩ ∈ c ∨
    ∃ u : Fin n, u ≠ p.2 ∧ ⟨vcSelVar p.1 u, false⟩ ∈ c)

/-- Decidability of `IsVCHit D ρ c`. -/
instance instDecidableIsVCHit {n k : Nat} (D : Finset (Fin n)) (ρ : List (Fin k × Fin n))
    (c : Clause (n + k * n)) : Decidable (IsVCHit D ρ c) := by
  unfold IsVCHit
  infer_instance

/-- Slots `i : Fin k` in which `c` contains `≥ (5 / 8) * n` vertices `v` with either `z_{i, v}` or
`¬y_v` appearing in `c`. -/
def VCGoodPosSlots {n k : Nat} (c : Clause (n + k * n)) : Finset (Fin k) :=
  Finset.univ.filter fun i =>
    5 * n ≤ 8 * (Finset.univ.filter fun v : Fin n =>
      ⟨vcSelVar i v, true⟩ ∈ c ∨ ⟨vcVertexVar v, false⟩ ∈ c).card

/-- Vertices `v : Fin n` killed when `v` is forced into the vertex cover (`y_v ∈ c` or
`¬z_{j, v} ∈ c`). -/
def VCNegVerts {n k : Nat} (c : Clause (n + k * n)) : Finset (Fin n) :=
  Finset.univ.filter fun v =>
    ⟨vcVertexVar v, true⟩ ∈ c ∨ ∃ j : Fin k, ⟨vcSelVar j v, false⟩ ∈ c

private def ExtendsVC {n k : Nat} (G : SimpleGraphSpec n) (D : Finset (Fin n))
    (ρ : List (Fin k × Fin n)) (R' : Nat) (f : Fin k → Option (Fin n)) : Prop :=
  IsPartialIS G f ∧
  (∀ p ∈ ρ, f p.1 = some p.2) ∧
  (∀ w ∈ D, ∀ i : Fin k, f i ≠ some w) ∧
  (partialDom f \ restrDom ρ).card ≤ R'

private def VCSlotImplies {n k : Nat} (G : SimpleGraphSpec n) (D : Finset (Fin n))
    (ρ : List (Fin k × Fin n)) (R' : Nat) (S : Finset (Fin k))
    (c : Clause (n + k * n)) : Prop :=
  ∀ f : Fin k → Option (Fin n), ExtendsVC G D ρ R' f → S ⊆ partialDom f →
    c.eval (partialToVCAssign f) = true

private theorem vcHit_implies_slotImplies_empty {n k : Nat} {G : SimpleGraphSpec n}
    {D : Finset (Fin n)} {ρ : List (Fin k × Fin n)} {R' : Nat} {c : Clause (n + k * n)}
    (hhit : IsVCHit D ρ c) : VCSlotImplies G D ρ R' ∅ c := by
  intro f hf _
  rw [Clause.eval_eq_true_iff]
  rcases hhit with ⟨w, hwD, hpos | ⟨j, hneg⟩⟩ | ⟨p, hp, h1 | h2 | ⟨u, hne, h3⟩⟩
  · refine ⟨⟨vcVertexVar w, true⟩, hpos, ?_⟩
    simp [Lit.eval, hf.2.2.1 w hwD]
  · refine ⟨⟨vcSelVar j w, false⟩, hneg, ?_⟩
    simp [Lit.eval, hf.2.2.1 w hwD j]
  · refine ⟨⟨vcSelVar p.1 p.2, true⟩, h1, ?_⟩
    simp [Lit.eval, hf.2.1 p hp]
  · refine ⟨⟨vcVertexVar p.2, false⟩, h2, ?_⟩
    have hnot : ¬ ∀ i : Fin k, f i ≠ some p.2 := fun hall => hall p.1 (hf.2.1 p hp)
    simp [Lit.eval, hnot]
  · refine ⟨⟨vcSelVar p.1 u, false⟩, h3, ?_⟩
    have hne' : f p.1 ≠ some u := fun heq =>
      hne (Option.some.inj ((hf.2.1 p hp).symm.trans heq)).symm
    simp [Lit.eval, hne']

/-- Direct `k`-selector-slot view of `vertexCoverCNF G (n - k)` with explicit `n + k * n`
variables (`vertexCoverCNF G s = vcCNFOf G (n - s)` definitionally). -/
def vcCNFOf {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (n + k * n) :=
  ((orderedEdges G).map fun e => vcEdgeClause e.1 e.2) ++
  ((List.finRange k).flatMap fun i => (List.finRange n).map fun v => vcLinkClause i v) ++
  ((List.finRange k).map vcSelTotalityClause) ++
  ((List.finRange k).flatMap fun i =>
    ((List.finRange k).filter fun j => decide (i.val < j.val)).flatMap fun j =>
      (List.finRange n).map fun v => vcSelInjClause i j v)

private theorem cast_vc_dagRes_size {n m k : Nat} (G : SimpleGraphSpec n) (h : m = k)
    (π : DAGResProof (vcCNFOf G m)) :
    ∃ π' : DAGResProof (vcCNFOf G k), π'.size = π.size := by
  subst h
  exact ⟨π, rfl⟩

/-- **BIS Bottleneck-Width Theorem for `vertexCoverCNF G (n - k)` (`bis_vertexCover_bottleneck_of_restriction`):**
under a joint cover-deletion set `D` (`8 * |D| ≤ n`) and partial-IS restriction `ρ` (`|ρ| + R' ≤ R`,
`4 ≤ R'`, `IsBISSparseGraph G R 1 4`) where `vcAvailVerts G D ρ` contains an independent set of
size `R'`, every `DAGResProof (vcCNFOf G k)` contains a clause `c` not hit by `(D, ρ)` with either
`≥ R' / 4 + 1` alive `VCGoodPosSlots` or `≥ R' / 2 + 1` vertices in
`VCNegVerts c ∩ vcAvailVerts G D ρ`. -/
theorem bis_vertexCover_bottleneck_of_restriction {n k R R' : Nat} (G : SimpleGraphSpec n)
    (D : Finset (Fin n)) (ρ : List (Fin k × Fin n))
    (hρ : ValidPartialIS G ρ) (hdisj : Disjoint D (restrImg ρ))
    (hD : 8 * D.card ≤ n) (hR'4 : 4 ≤ R') (hsum : ρ.length + R' ≤ R)
    (hsp : IsBISSparseGraph G R 1 4)
    (hI₀ : ∃ I₀ : Finset (Fin n), I₀ ⊆ vcAvailVerts G D ρ ∧ IsIndSet G I₀ ∧ R' ≤ I₀.card)
    (π : DAGResProof (vcCNFOf G k)) :
    ∃ step ∈ π.steps,
      ¬ IsVCHit D ρ step.clause ∧
      (R' / 4 + 1 ≤ (VCGoodPosSlots step.clause \ restrDom ρ).card ∨
       R' / 2 + 1 ≤ (VCNegVerts step.clause ∩ vcAvailVerts G D ρ).card) := by
  classical
  have hax_small : ∀ {c : Clause (n + k * n)}, c ∈ vcCNFOf G k →
      ∃ S : Finset (Fin k), S ⊆ Finset.univ \ restrDom ρ ∧ S.card ≤ 1 ∧ VCSlotImplies G D ρ R' S c := by
    intro c hc
    dsimp only [vcCNFOf] at hc
    rcases List.mem_append.mp hc with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨⟨u, v⟩, huv, rfl⟩
          have hadj : G.adj u v = true := ((mem_orderedEdges_iff G u v).mp huv).2
          refine ⟨∅, Finset.empty_subset _, by simp, fun f hf _ => ?_⟩
          rw [Clause.eval_eq_true_iff]
          by_cases hu : ∀ i : Fin k, f i ≠ some u
          · exact ⟨⟨vcVertexVar u, true⟩, by simp [vcEdgeClause], by simp [Lit.eval, hu]⟩
          · push Not at hu; obtain ⟨i, hi⟩ := hu
            refine ⟨⟨vcVertexVar v, true⟩, by simp [vcEdgeClause], ?_⟩
            have hv : ∀ j : Fin k, f j ≠ some v := by
              intro j hj
              by_cases hij : i = j
              · subst hij
                have heq : u = v := Option.some.inj (hi.symm.trans hj)
                subst heq; rw [G.irrefl u] at hadj; cases hadj
              · have hfa := hf.1.2 i j u v hij hi hj
                rw [hadj] at hfa; cases hfa
            simp [Lit.eval, hv]
        · rcases List.mem_flatMap.mp h2 with ⟨i, _, h2'⟩
          rcases List.mem_map.mp h2' with ⟨v, _, rfl⟩
          refine ⟨∅, Finset.empty_subset _, by simp, fun f _ _ => ?_⟩
          rw [Clause.eval_eq_true_iff]
          by_cases hv : f i = some v
          · refine ⟨⟨vcVertexVar v, false⟩, by simp [vcLinkClause], ?_⟩
            have hnot : ¬ ∀ j : Fin k, f j ≠ some v := fun hall => hall i hv
            simp [Lit.eval, hnot]
          · exact ⟨⟨vcSelVar i v, false⟩, by simp [vcLinkClause], by simp [Lit.eval, hv]⟩
      · rcases List.mem_map.mp h3 with ⟨i, _, rfl⟩
        by_cases hi : i ∈ restrDom ρ
        · refine ⟨∅, Finset.empty_subset _, by simp, fun f hf _ => ?_⟩
          rw [restrDom, List.mem_toFinset, List.mem_map] at hi
          rcases hi with ⟨p, hp, rfl⟩
          rw [Clause.eval_eq_true_iff]
          refine ⟨⟨vcSelVar p.1 p.2, true⟩, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩, ?_⟩
          simp [Lit.eval, hf.2.1 p hp]
        · refine ⟨{i}, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩),
            by simp, fun f _ hS => ?_⟩
          have hidom := hS (Finset.mem_singleton_self i)
          simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hidom
          obtain ⟨v, hv⟩ := hidom
          rw [Clause.eval_eq_true_iff]
          refine ⟨⟨vcSelVar i v, true⟩, List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩, ?_⟩
          simp [Lit.eval, hv]
    · rcases List.mem_flatMap.mp h4 with ⟨i, _, h4a⟩
      rcases List.mem_flatMap.mp h4a with ⟨j, hj, h4b⟩
      rcases List.mem_map.mp h4b with ⟨v, _, rfl⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
      refine ⟨∅, Finset.empty_subset _, by simp, fun f hf _ => ?_⟩
      rw [Clause.eval_eq_true_iff]
      by_cases hi : f i = some v
      · refine ⟨⟨vcSelVar j v, false⟩, by simp [vcSelInjClause], ?_⟩
        have hfj : f j ≠ some v := fun hjv =>
          Nat.ne_of_lt hj (congrArg Fin.val (hf.1.1 i j v hi hjv))
        simp [Lit.eval, hfj]
      · exact ⟨⟨vcSelVar i v, false⟩, by simp [vcSelInjClause], by simp [Lit.eval, hi]⟩
  obtain ⟨I₀, hI₀_sub, hI₀_ind, hI₀_card⟩ := hI₀
  have hI₀_av : I₀ ⊆ availVerts G ρ := fun v hv => by
    have h := Finset.mem_sdiff.mp (hI₀_sub hv)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hm => h.2 (Finset.mem_union_right _ hm)⟩
  let Small : Clause (n + k * n) → Prop :=
    fun c => ∃ S : Finset (Fin k), S ⊆ Finset.univ \ restrDom ρ ∧ S.card ≤ R' / 4 ∧
      VCSlotImplies G D ρ R' S c
  have hnil_not_small : ¬ Small [] := by
    rintro ⟨S, hSsub, hScard, hSimp⟩
    obtain ⟨fD, hfD, hSdom, hfD_img⟩ := exists_extendsIS_on_set hρ hI₀_av hI₀_ind hI₀_card hSsub (by omega)
    have hfD_notD : ∀ w ∈ D, ∀ i : Fin k, fD i ≠ some w := fun w hwD i hfw => by
      rcases hfD_img i w hfw with hwI | hiρ
      · exact (Finset.mem_sdiff.mp (hI₀_sub hwI)).2 (Finset.mem_union_left _ hwD)
      · exact Finset.disjoint_left.mp hdisj hwD (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, w), hiρ, rfl⟩))
    have ht := hSimp fD ⟨hfD.1, hfD.2.1, hfD_notD, hfD.2.2⟩ hSdom
    simp [Clause.eval] at ht
  have hex_bad : ∃ step ∈ π.steps, ¬ Small step.clause := by
    refine ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, ?_⟩
    rw [π.last_nil]; exact hnil_not_small
  obtain ⟨step, hstep_mem, hnotSmall, hexS⟩ :=
    dagSteps_first_nonSmall (n := n) (Pred := ExtendsVC G D ρ R') (toAss := partialToVCAssign)
      hR'4 hax_small [] π.steps π.valid (fun _ h => by cases h) hex_bad
  have hnotHit : ¬ IsVCHit D ρ step.clause := fun hhit =>
    hnotSmall ⟨∅, Finset.empty_subset _, by simp, vcHit_implies_slotImplies_empty hhit⟩
  let P : Nat → Prop := fun m => ∃ S : Finset (Fin k), S ⊆ Finset.univ \ restrDom ρ ∧
    S.card = m ∧ VCSlotImplies G D ρ R' S step.clause
  have hexP : ∃ m : Nat, P m := by
    rcases hexS with ⟨S, hSub, _, hSi⟩
    exact ⟨S.card, S, hSub, rfl, hSi⟩
  obtain ⟨Sstar, hSsub, hScard_eq, hSimp⟩ := Nat.find_spec hexP
  rcases hexS with ⟨S₀, hS₀sub, hS₀c, hS₀i⟩
  have hS_le : Sstar.card ≤ R' / 2 := by
    rw [hScard_eq]; exact le_trans (Nat.find_min' hexP ⟨S₀, hS₀sub, rfl, hS₀i⟩) hS₀c
  have hS_gt : R' / 4 + 1 ≤ Sstar.card := by
    by_contra hlt; exact hnotSmall ⟨Sstar, hSsub, by omega, hSimp⟩
  have hS_min : ∀ i ∈ Sstar, ¬ VCSlotImplies G D ρ R' (Sstar.erase i) step.clause := by
    intro i hi himp
    have hlt : (Sstar.erase i).card < Nat.find hexP := by
      rw [← hScard_eq]; exact Finset.card_erase_lt_of_mem hi
    exact Nat.find_min hexP hlt
      ⟨Sstar.erase i, Finset.Subset.trans (Finset.erase_subset i Sstar) hSsub, rfl, himp⟩
  have hper_slot : ∀ i ∈ Sstar,
      i ∈ VCGoodPosSlots step.clause ∨
      R' / 2 + 1 ≤ (VCNegVerts step.clause ∩ vcAvailVerts G D ρ).card := by
    intro i hiS
    have hex_f : ∃ f : Fin k → Option (Fin n), ExtendsVC G D ρ R' f ∧
        Sstar.erase i ⊆ partialDom f ∧ step.clause.eval (partialToVCAssign f) = false := by
      by_contra hnone
      apply hS_min i hiS
      intro f hf hdom
      by_contra hne
      exact hnone ⟨f, hf, hdom, Bool.eq_false_of_not_eq_true hne⟩
    obtain ⟨f, hf, hdom_er, hfalse⟩ := hex_f
    have hi_none : f i = none := by
      cases hfi : f i with
      | none => rfl
      | some v =>
          exfalso
          have hsub : Sstar ⊆ partialDom f := fun j hj => by
            by_cases hji : j = i
            · subst hji; simp [partialDom, hfi]
            · exact hdom_er (Finset.mem_erase.mpr ⟨hji, hj⟩)
          have ht := hSimp f hf hsub
          rw [ht] at hfalse; cases hfalse
    have hgood_of_strict : ∀ f₁ : Fin k → Option (Fin n),
        ExtendsVC G D ρ R' f₁ → (partialDom f₁ \ restrDom ρ).card < R' → f₁ i = none →
        Sstar.erase i ⊆ partialDom f₁ → step.clause.eval (partialToVCAssign f₁) = false →
        i ∈ VCGoodPosSlots step.clause := by
      intro f₁ hf₁ hlt₁ hi₁ hdom₁ hfalse₁
      have hpos_mem : ∀ v : Fin n, v ∉ D ∪ closedNbrs G (partialImg f₁) →
          ⟨vcSelVar i v, true⟩ ∈ step.clause ∨ ⟨vcVertexVar v, false⟩ ∈ step.clause := by
        intro v hv
        have hv_notD : v ∉ D := fun hm => hv (Finset.mem_union_left _ hm)
        have hv_notN : v ∉ closedNbrs G (partialImg f₁) := fun hm => hv (Finset.mem_union_right _ hm)
        let f₂ : Fin k → Option (Fin n) := fun j => if j = i then some v else f₁ j
        have hpar₂ : IsPartialIS G f₂ := isPartialIS_update_some hf₁.1 i hv_notN
        have hi_not_ρ : i ∉ restrDom ρ := (Finset.mem_sdiff.mp (hSsub hiS)).2
        have hρ₂ : ∀ p ∈ ρ, f₂ p.1 = some p.2 := fun p hp => by
          have hne : p.1 ≠ i := fun h => hi_not_ρ (h ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
          simp [f₂, hne, hf₁.2.1 p hp]
        have hnotD₂ : ∀ w ∈ D, ∀ j : Fin k, f₂ j ≠ some w := fun w hwD j hfj => by
          dsimp only [f₂] at hfj
          split_ifs at hfj with hji
          · exact hv_notD (Option.some.inj hfj ▸ hwD)
          · exact hf₁.2.2.1 w hwD j hfj
        have hdom₂_sub : partialDom f₂ \ restrDom ρ ⊆ insert i (partialDom f₁ \ restrDom ρ) := by
          intro j hj
          simp only [partialDom, f₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert] at hj ⊢
          by_cases hji : j = i
          · exact Or.inl hji
          · simp only [hji, ↓reduceIte] at hj; exact Or.inr hj
        have hcard₂ : (partialDom f₂ \ restrDom ρ).card ≤ R' := by
          have h1 := Finset.card_le_card hdom₂_sub
          have h2 := Finset.card_insert_le i (partialDom f₁ \ restrDom ρ)
          omega
        have hSdom₂ : Sstar ⊆ partialDom f₂ := fun j hj => by
          by_cases hji : j = i
          · subst hji; simp [partialDom, f₂]
          · have h1 := hdom₁ (Finset.mem_erase.mpr ⟨hji, hj⟩)
            simp only [partialDom, f₂, Finset.mem_filter, Finset.mem_univ, true_and, hji, ↓reduceIte] at h1 ⊢
            exact h1
        have htrue₂ := hSimp f₂ ⟨hpar₂, hρ₂, hnotD₂, hcard₂⟩ hSdom₂
        obtain ⟨l, hl_mem, hl_ev⟩ := (Clause.eval_eq_true_iff _ _).mp htrue₂
        by_cases h1 : l = ⟨vcSelVar i v, true⟩
        · exact Or.inl (h1 ▸ hl_mem)
        · by_cases h2 : l = ⟨vcVertexVar v, false⟩
          · exact Or.inr (h2 ▸ hl_mem)
          · exfalso
            have hsame : l.eval (partialToVCAssign f₁) = true := by
              by_cases hlt_n : l.var.val < n
              · let w : Fin n := ⟨l.var.val, hlt_n⟩
                have hvar_eq : l.var = vcVertexVar w := Fin.ext rfl
                by_cases hwv : w = v
                · subst hwv
                  have hsign : l.sign = true := by
                    cases hs : l.sign with
                    | true => rfl
                    | false => exact False.elim (h2 (by cases l; simp_all))
                  have hnot : ¬ ∀ j : Fin k, f₂ j ≠ some w := fun hall => hall i (by simp [f₂])
                  simp only [Lit.eval] at hl_ev
                  rw [hvar_eq] at hl_ev
                  simp [hsign, hnot] at hl_ev
                · have heq_val : partialToVCAssign f₂ l.var = partialToVCAssign f₁ l.var := by
                    rw [hvar_eq, partialToVCAssign_vcVertexVar, partialToVCAssign_vcVertexVar]
                    congr 1; apply propext
                    constructor
                    · intro hall j hfj
                      by_cases hji : j = i
                      · subst hji; rw [hi₁] at hfj; cases hfj
                      · exact hall j (by simp [f₂, hji, hfj])
                    · intro hall j hfj
                      dsimp only [f₂] at hfj
                      split_ifs at hfj with hji
                      · exact hwv (Option.some.inj hfj).symm
                      · exact hall j hfj
                  simpa [Lit.eval, heq_val] using hl_ev
              · let y : Fin (k * n) := ⟨l.var.val - n, by omega⟩
                let j := (decodeIndVar y).1
                let w := (decodeIndVar y).2
                have hvar_eq : l.var = vcSelVar j w := by
                  apply Fin.ext
                  dsimp only [vcSelVar]
                  have := congrArg Fin.val (indVar_decodeIndVar y)
                  dsimp only [j, w, y] at this ⊢
                  omega
                by_cases hpair : j = i ∧ w = v
                · obtain ⟨hj, hw⟩ := hpair
                  have hsign : l.sign = false := by
                    cases hs : l.sign with
                    | false => rfl
                    | true => exact False.elim (h1 (by cases l; simp_all))
                  simp only [Lit.eval] at hl_ev
                  rw [hvar_eq, hj, hw] at hl_ev
                  simp [hsign, f₂] at hl_ev
                · have heq_val : partialToVCAssign f₂ l.var = partialToVCAssign f₁ l.var := by
                    rw [hvar_eq, partialToVCAssign_vcSelVar, partialToVCAssign_vcSelVar]
                    by_cases hji : j = i
                    · have hwv : w ≠ v := fun hw => hpair ⟨hji, hw⟩
                      rw [hji]; simp [f₂, hi₁, hwv.symm]
                    · simp [f₂, hji]
                  simpa [Lit.eval, heq_val] using hl_ev
            have hc1 := (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl_mem, hsame⟩
            rw [hc1] at hfalse₁; cases hfalse₁
      have himg_card : (partialImg f₁).card ≤ R := by
        have hdom_le : (partialDom f₁).card ≤ (restrDom ρ).card + (partialDom f₁ \ restrDom ρ).card := by
          have hsub : partialDom f₁ ⊆ restrDom ρ ∪ (partialDom f₁ \ restrDom ρ) := fun j hj => by
            by_cases h : j ∈ restrDom ρ
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, h⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have h1 := partialImg_card_le_dom f₁
        have h2 := restrDom_card_le ρ
        omega
      have hnbr_ub := hsp (partialImg f₁) himg_card
      have hunion_ub : 8 * (D ∪ closedNbrs G (partialImg f₁)).card ≤ 3 * n := by
        have hu := Finset.card_union_le D (closedNbrs G (partialImg f₁))
        omega
      have hsub_pos : Finset.univ \ (D ∪ closedNbrs G (partialImg f₁)) ⊆
          Finset.univ.filter (fun v : Fin n =>
            ⟨vcSelVar i v, true⟩ ∈ step.clause ∨ ⟨vcVertexVar v, false⟩ ∈ step.clause) := by
        intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hv ⊢
        exact hpos_mem v hv
      have hcard_free : (Finset.univ \ (D ∪ closedNbrs G (partialImg f₁))).card =
          n - (D ∪ closedNbrs G (partialImg f₁)).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle_pos := Finset.card_le_card hsub_pos
      rw [hcard_free] at hle_pos
      have hu_le_n : (D ∪ closedNbrs G (partialImg f₁)).card ≤ n := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (D ∪ closedNbrs G (partialImg f₁))
      simp only [VCGoodPosSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    by_cases hlt : (partialDom f \ restrDom ρ).card < R'
    · exact Or.inl (hgood_of_strict f hf hlt hi_none hdom_er hfalse)
    · have heqR' : (partialDom f \ restrDom ρ).card = R' := by have := hf.2.2.2; omega
      let T : Finset (Fin k) := (partialDom f \ restrDom ρ) \ (Sstar.erase i)
      have hT_card : R' / 2 + 1 ≤ T.card := by
        have hsub : T ∪ (Sstar.erase i) ⊇ partialDom f \ restrDom ρ := fun j hj => by
          by_cases h : j ∈ Sstar.erase i
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, h⟩)
        have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le T (Sstar.erase i))
        have her : (Sstar.erase i).card = Sstar.card - 1 := Finset.card_erase_of_mem hiS
        omega
      by_cases hex_drop : ∃ j ∈ T,
          step.clause.eval (partialToVCAssign (fun s => if s = j then none else f s)) = false
      · obtain ⟨j, hjT, hfalse_j⟩ := hex_drop
        let f₁ : Fin k → Option (Fin n) := fun s => if s = j then none else f s
        have hj_dom := (Finset.mem_sdiff.mp hjT).1
        have hj_not_er := (Finset.mem_sdiff.mp hjT).2
        have hj_not_ρ := (Finset.mem_sdiff.mp hj_dom).2
        have hpar₁ : IsPartialIS G f₁ := by
          refine ⟨fun a b w h1 h2 => ?_, fun a b u w hne h1 h2 => ?_⟩
          · dsimp only [f₁] at h1 h2; split_ifs at h1 h2; exact hf.1.1 a b w h1 h2
          · dsimp only [f₁] at h1 h2; split_ifs at h1 h2; exact hf.1.2 a b u w hne h1 h2
        have hρ₁ : ∀ p ∈ ρ, f₁ p.1 = some p.2 := fun p hp => by
          have hne : p.1 ≠ j := fun h => hj_not_ρ (h ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
          simp [f₁, hne, hf.2.1 p hp]
        have hnotD₁ : ∀ w ∈ D, ∀ s : Fin k, f₁ s ≠ some w := fun w hwD s hfs => by
          dsimp only [f₁] at hfs; split_ifs at hfs
          exact hf.2.2.1 w hwD s hfs
        have hdom₁_eq : partialDom f₁ \ restrDom ρ = (partialDom f \ restrDom ρ).erase j := by
          ext s
          simp only [partialDom, f₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          by_cases hsj : s = j
          · subst hsj; simp
          · simp [hsj]
        have hlt₁ : (partialDom f₁ \ restrDom ρ).card < R' := by
          rw [hdom₁_eq, ← heqR']; exact Finset.card_erase_lt_of_mem hj_dom
        have hi₁ : f₁ i = none := by dsimp only [f₁]; split_ifs <;> simp [hi_none]
        have hdom₁ : Sstar.erase i ⊆ partialDom f₁ := fun s hs => by
          have hsj : s ≠ j := fun h => hj_not_er (h ▸ hs)
          have h1 := hdom_er hs
          simp only [partialDom, f₁, Finset.mem_filter, Finset.mem_univ, true_and, hsj, ↓reduceIte] at h1 ⊢
          exact h1
        exact Or.inl (hgood_of_strict f₁ ⟨hpar₁, hρ₁, hnotD₁, Nat.le_of_lt hlt₁⟩ hlt₁ hi₁ hdom₁ hfalse_j)
      · right
        -- Every `j ∈ T` has `f j = some v_j` with `v_j ∈ VCNegVerts step.clause ∩ vcAvailVerts G D ρ`,
        -- and `j ↦ v_j` is injective on `T`!
        have hval_T : ∀ j ∈ T, ∃ v : Fin n, f j = some v ∧
            v ∈ VCNegVerts step.clause ∩ vcAvailVerts G D ρ := by
          intro j hjT
          have hj_dom := (Finset.mem_sdiff.mp hjT).1
          have hj_not_ρ := (Finset.mem_sdiff.mp hj_dom).2
          have hj_in := (Finset.mem_sdiff.mp hj_dom).1
          simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hj_in
          obtain ⟨v, hfv⟩ := hj_in
          refine ⟨v, hfv, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · let f₁ : Fin k → Option (Fin n) := fun s => if s = j then none else f s
            have htrue₁ : step.clause.eval (partialToVCAssign f₁) = true := by
              cases hev : step.clause.eval (partialToVCAssign f₁) with
              | true => rfl
              | false => exact False.elim (hex_drop ⟨j, hjT, hev⟩)
            obtain ⟨l, hl_mem, hl_ev⟩ := (Clause.eval_eq_true_iff _ _).mp htrue₁
            simp only [VCNegVerts, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h1 : l = ⟨vcVertexVar v, true⟩
            · exact Or.inl (h1 ▸ hl_mem)
            · by_cases h2 : l = ⟨vcSelVar j v, false⟩
              · exact Or.inr ⟨j, h2 ▸ hl_mem⟩
              · exfalso
                have hsame : l.eval (partialToVCAssign f) = true := by
                  by_cases hlt_n : l.var.val < n
                  · let w : Fin n := ⟨l.var.val, hlt_n⟩
                    have hvar_eq : l.var = vcVertexVar w := Fin.ext rfl
                    by_cases hwv : w = v
                    · subst hwv
                      have hsign : l.sign = false := by
                        cases hs : l.sign with
                        | false => rfl
                        | true => exact False.elim (h1 (by cases l; simp_all))
                      have hall₁ : ∀ s : Fin k, f₁ s ≠ some w := fun s hfs => by
                        dsimp only [f₁] at hfs; split_ifs at hfs with hsj
                        exact hsj (hf.1.1 s j w hfs hfv)
                      simp only [Lit.eval] at hl_ev
                      rw [hvar_eq] at hl_ev
                      simp [hsign, hall₁] at hl_ev
                    · have heq_val : partialToVCAssign f₁ l.var = partialToVCAssign f l.var := by
                        rw [hvar_eq, partialToVCAssign_vcVertexVar, partialToVCAssign_vcVertexVar]
                        congr 1; apply propext
                        constructor
                        · intro hall s hfs
                          by_cases hsj : s = j
                          · subst hsj; exact hwv (Option.some.inj (hfv.symm.trans hfs)).symm
                          · exact hall s (by simp [f₁, hsj, hfs])
                        · intro hall s hfs
                          dsimp only [f₁] at hfs; split_ifs at hfs
                          exact hall s hfs
                      simpa [Lit.eval, heq_val] using hl_ev
                  · let y : Fin (k * n) := ⟨l.var.val - n, by omega⟩
                    let s := (decodeIndVar y).1
                    let w := (decodeIndVar y).2
                    have hvar_eq : l.var = vcSelVar s w := by
                      apply Fin.ext
                      dsimp only [vcSelVar]
                      have := congrArg Fin.val (indVar_decodeIndVar y)
                      dsimp only [s, w, y] at this ⊢; omega
                    by_cases hpair : s = j ∧ w = v
                    · obtain ⟨hsj, hwv⟩ := hpair
                      have hsign : l.sign = true := by
                        cases hs : l.sign with
                        | true => rfl
                        | false => exact False.elim (h2 (by cases l; simp_all))
                      simp only [Lit.eval] at hl_ev
                      rw [hvar_eq, hsj, hwv] at hl_ev
                      simp [hsign, f₁] at hl_ev
                    · have heq_val : partialToVCAssign f₁ l.var = partialToVCAssign f l.var := by
                        rw [hvar_eq, partialToVCAssign_vcSelVar, partialToVCAssign_vcSelVar]
                        by_cases hsj : s = j
                        · have hwv : w ≠ v := fun hw => hpair ⟨hsj, hw⟩
                          rw [hsj]; simp [f₁, hfv, hwv.symm]
                        · simp [f₁, hsj]
                      simpa [Lit.eval, heq_val] using hl_ev
                have hc := (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl_mem, hsame⟩
                rw [hc] at hfalse; cases hfalse
          · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hm => ?_⟩
            rcases Finset.mem_union.mp hm with hvD | hvN
            · exact hf.2.2.1 v hvD j hfv
            · rcases (mem_closedNbrs_iff G (restrImg ρ) v).mp hvN with hvI | ⟨w, hwI, hadj⟩
              · rw [restrImg, List.mem_toFinset, List.mem_map] at hvI
                rcases hvI with ⟨p, hp, rfl⟩
                have hjeq := hf.1.1 j p.1 p.2 hfv (hf.2.1 p hp)
                exact hj_not_ρ (hjeq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
              · rw [restrImg, List.mem_toFinset, List.mem_map] at hwI
                rcases hwI with ⟨p, hp, rfl⟩
                have hne : p.1 ≠ j := fun h =>
                  hj_not_ρ (h ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
                have hfa := hf.1.2 p.1 j p.2 v hne (hf.2.1 p hp) hfv
                rw [hadj] at hfa; cases hfa
        -- Injectivity of `j ↦ v_j` gives `T.card ≤ (VCNegVerts step.clause ∩ vcAvailVerts G D ρ).card`.
        have hn_pos : 0 < n := by
          have hI₀_le : I₀.card ≤ n := by
            simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ I₀
          omega
        let g : Fin k → Fin n := fun j =>
          if h : j ∈ T then Classical.choose (hval_T j h) else ⟨0, hn_pos⟩
        have hg_inj : Set.InjOn g T := by
          intro j₁ hj₁ j₂ hj₂ heq
          have hj₁' : j₁ ∈ T := Finset.mem_coe.mp hj₁
          have hj₂' : j₂ ∈ T := Finset.mem_coe.mp hj₂
          have h1 := (Classical.choose_spec (hval_T j₁ hj₁')).1
          have h2 := (Classical.choose_spec (hval_T j₂ hj₂')).1
          have hg1 : g j₁ = Classical.choose (hval_T j₁ hj₁') := by simp [g, hj₁']
          have hg2 : g j₂ = Classical.choose (hval_T j₂ hj₂') := by simp [g, hj₂']
          rw [hg1, hg2] at heq
          exact hf.1.1 j₁ j₂ _ h1 (heq ▸ h2)
        have hg_sub : T.image g ⊆ VCNegVerts step.clause ∩ vcAvailVerts G D ρ := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          simp only [g, hj, ↓reduceDIte]
          exact (Classical.choose_spec (hval_T j hj)).2
        calc R' / 2 + 1 ≤ T.card := hT_card
          _ = (T.image g).card := (Finset.card_image_of_injOn hg_inj).symm
          _ ≤ (VCNegVerts step.clause ∩ vcAvailVerts G D ρ).card := Finset.card_le_card hg_sub
  refine ⟨step, hstep_mem, hnotHit, ?_⟩
  by_cases hneg_big : R' / 2 + 1 ≤ (VCNegVerts step.clause ∩ vcAvailVerts G D ρ).card
  · exact Or.inr hneg_big
  · left
    have hS_good : Sstar ⊆ VCGoodPosSlots step.clause \ restrDom ρ := fun i hiS => by
      refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp (hSsub hiS)).2⟩
      rcases hper_slot i hiS with hg | hn
      · exact hg
      · exact False.elim (hneg_big hn)
    exact le_trans hS_gt (Finset.card_le_card hS_good)

/-! ## Section 4: Martingale Survival Bounds & Unconditional `2 ^ Ω(n / Δ ^ 2)` LBs -/

/-- Exact sequential-tree probability `probEvent G pred rem ρ` that a uniformly sampled `rem`-step
independent-set extension of `ρ` satisfies `pred`. -/
noncomputable def probEvent {n k : Nat} (G : SimpleGraphSpec n)
    (pred : List (Fin k × Fin n) → Prop) [DecidablePred pred] :
    Nat → List (Fin k × Fin n) → ℝ
  | 0, ρ => if pred ρ then 1 else 0
  | rem + 1, ρ =>
      let S := (Finset.univ : Finset (Fin k)) \ restrDom ρ
      let A := availVerts G ρ
      (1 / ((S.card : ℝ) * (A.card : ℝ))) *
        ∑ i ∈ S, ∑ v ∈ A, probEvent G pred rem ((i, v) :: ρ)

private theorem probEvent_nonneg {n k : Nat} (G : SimpleGraphSpec n)
    (pred : List (Fin k × Fin n) → Prop) [DecidablePred pred] :
    ∀ (rem : Nat) (ρ : List (Fin k × Fin n)), 0 ≤ probEvent G pred rem ρ
  | 0, ρ => by dsimp only [probEvent]; split_ifs <;> norm_num
  | rem + 1, ρ => by
      dsimp only [probEvent]
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => probEvent_nonneg G pred rem _

private theorem probEvent_eq_one_of_all {n k R : Nat} (G : SimpleGraphSpec n)
    (pred : List (Fin k × Fin n) → Prop) [DecidablePred pred]
    (hsp : IsBISSparseGraph G R 1 4) (hn : 4 ≤ n) :
    ∀ (rem : Nat) (ρ : List (Fin k × Fin n)),
      ValidPartialIS G ρ → ρ.length + rem ≤ R → ρ.length + rem ≤ k →
      (∀ ρ' : List (Fin k × Fin n), ValidPartialIS G ρ' → ρ'.length = ρ.length + rem → pred ρ') →
      probEvent G pred rem ρ = 1 := by
  intro rem
  induction rem with
  | zero =>
      intro ρ hρ _ _ hall
      simp [probEvent, hall ρ hρ rfl]
  | succ rem ih =>
      intro ρ hρ hsum hk hall
      dsimp only [probEvent]
      let S := (Finset.univ : Finset (Fin k)) \ restrDom ρ
      let A := availVerts G ρ
      have hS_pos : 0 < S.card := by
        have hdom := restrDom_card_le ρ
        have hc : S.card = k - (restrDom ρ).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hA_pos : 0 < A.card := by
        have himg := restrImg_card_le ρ
        have hnbr := hsp (restrImg ρ) (by omega)
        have hc : A.card = n - (closedNbrs G (restrImg ρ)).card := by
          dsimp only [A, availVerts]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hterm : ∀ i ∈ S, ∀ v ∈ A, probEvent G pred rem ((i, v) :: ρ) = 1 := by
        intro i hi v hv
        have hρ' := validPartialIS_cons hρ (Finset.mem_sdiff.mp hi).2 hv
        exact ih ((i, v) :: ρ) hρ' (by simp; omega) (by simp; omega)
          (fun ρ' hρ' hlen => hall ρ' hρ' (by simp at hlen; omega))
      have hsum_eq : ∑ i ∈ S, ∑ v ∈ A, probEvent G pred rem ((i, v) :: ρ) =
          (S.card : ℝ) * (A.card : ℝ) := by
        calc ∑ i ∈ S, ∑ v ∈ A, probEvent G pred rem ((i, v) :: ρ)
            = ∑ i ∈ S, ∑ _v ∈ A, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun v hv => hterm i hi v hv
          _ = (S.card : ℝ) * (A.card : ℝ) := by simp
      change (1 / ((S.card : ℝ) * (A.card : ℝ))) *
          ∑ i ∈ S, ∑ v ∈ A, probEvent G pred rem ((i, v) :: ρ) = 1
      rw [hsum_eq]
      have hne : ((S.card : ℝ) * (A.card : ℝ)) ≠ 0 := by positivity
      field_simp [hne]

private theorem probEvent_mono {n k : Nat} (G : SimpleGraphSpec n)
    (p q : List (Fin k × Fin n) → Prop) [DecidablePred p] [DecidablePred q]
    (himp : ∀ ρ, p ρ → q ρ) :
    ∀ (rem : Nat) (ρ : List (Fin k × Fin n)),
      probEvent G p rem ρ ≤ probEvent G q rem ρ
  | 0, ρ => by
      dsimp only [probEvent]
      split_ifs with hp hq
      · exact le_rfl
      · exact False.elim (hq (himp ρ hp))
      · norm_num
      · exact le_rfl
  | rem + 1, ρ => by
      dsimp only [probEvent]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => probEvent_mono G p q himp rem _

private theorem probEvent_or_le {n k : Nat} (G : SimpleGraphSpec n)
    (p q : List (Fin k × Fin n) → Prop) [DecidablePred p] [DecidablePred q] :
    ∀ (rem : Nat) (ρ : List (Fin k × Fin n)),
      probEvent G (fun ρ => p ρ ∨ q ρ) rem ρ ≤ probEvent G p rem ρ + probEvent G q rem ρ
  | 0, ρ => by
      dsimp only [probEvent]
      by_cases hp : p ρ <;> by_cases hq : q ρ <;> simp [hp, hq]
  | rem + 1, ρ => by
      dsimp only [probEvent]
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => probEvent_or_le G p q rem _

private theorem probEvent_exists_list_le {n k : Nat} {α : Type} (G : SimpleGraphSpec n)
    (L : List α) (P : α → List (Fin k × Fin n) → Prop) [∀ a, DecidablePred (P a)] :
    ∀ (rem : Nat) (ρ : List (Fin k × Fin n)),
      probEvent G (fun ρ => ∃ a ∈ L, P a ρ) rem ρ ≤ (L.map fun a => probEvent G (P a) rem ρ).sum := by
  induction L with
  | nil =>
      intro rem ρ
      have hzero : ∀ (r : Nat) (σ : List (Fin k × Fin n)),
          probEvent G (fun ρ => ∃ a ∈ ([] : List α), P a ρ) r σ = 0 := by
        intro r
        induction r with
        | zero => intro σ; simp [probEvent]
        | succ r ihr =>
            intro σ; dsimp only [probEvent]
            have hinner : ∑ i ∈ (Finset.univ : Finset (Fin k)) \ restrDom σ,
                ∑ v ∈ availVerts G σ, probEvent G (fun ρ => ∃ a ∈ ([] : List α), P a ρ) r ((i, v) :: σ) = 0 :=
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ihr _
            rw [hinner, mul_zero]
      rw [hzero]; simp
  | cons a as ih =>
      intro rem ρ
      have hle1 : probEvent G (fun ρ => ∃ x ∈ a :: as, P x ρ) rem ρ ≤
          probEvent G (fun ρ => P a ρ ∨ ∃ x ∈ as, P x ρ) rem ρ :=
        probEvent_mono G _ _ (fun σ ⟨x, hx, hP⟩ => by
          rcases List.mem_cons.mp hx with rfl | htail
          · exact Or.inl hP
          · exact Or.inr ⟨x, htail, hP⟩) rem ρ
      have hle2 := probEvent_or_le G (P a) (fun ρ => ∃ x ∈ as, P x ρ) rem ρ
      have hle3 := ih rem ρ
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- **Core Martingale Survival Bound (`probSurvive_le_pow`):**
for any fixed clause `c`, fixed slot set `W ⊆ Fin k`, and threshold `w₀ ≤ k` such that every
slot `i ∈ W` kills `c` on at least half of `availVerts G ρ` (whenever `|ρ| ≤ R`), the survival
probability over `rem` steps is at most `(1 - w₀ / (2 * k)) ^ rem`. -/
private theorem probSurvive_le_pow {n k R w₀ : Nat} (G : SimpleGraphSpec n)
    (hsp : IsBISSparseGraph G R 1 4) (hn : 4 ≤ n) (hw₀k : w₀ ≤ k) (hk1 : 1 ≤ k)
    (c : Clause (k * n)) (W : Finset (Fin k))
    (hkill : ∀ (ρ : List (Fin k × Fin n)), ρ.length ≤ R →
      ∀ i ∈ W, (availVerts G ρ).card ≤
        2 * ((availVerts G ρ).filter fun v => IsHit ((i, v) :: ρ) c).card) :
    ∀ (rem : Nat) (ρ : List (Fin k × Fin n)),
      ρ.length + rem ≤ R → ρ.length + rem ≤ k →
      probEvent G (fun σ => ¬ IsHit σ c ∧ w₀ ≤ (W \ restrDom σ).card) rem ρ ≤
        (1 - (w₀ : ℝ) / (2 * (k : ℝ))) ^ rem := by
  intro rem
  let B : ℝ := 1 - (w₀ : ℝ) / (2 * (k : ℝ))
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]
    have h1 : (w₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hw₀k
    have h2 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have : (w₀ : ℝ) / (2 * (k : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀] <;> linarith
    linarith
  have hzero_of_bad : ∀ (r : Nat) (σ : List (Fin k × Fin n)),
      (IsHit σ c ∨ (W \ restrDom σ).card < w₀) →
      probEvent G (fun τ => ¬ IsHit τ c ∧ w₀ ≤ (W \ restrDom τ).card) r σ = 0 := by
    intro r
    induction r with
    | zero =>
        intro σ hbad
        dsimp only [probEvent]
        split_ifs with h
        · exfalso; rcases hbad with h1 | h2; exact h.1 h1; omega
        · rfl
    | succ r ihr =>
        intro σ hbad
        dsimp only [probEvent]
        have hinner : ∑ i ∈ (Finset.univ : Finset (Fin k)) \ restrDom σ,
            ∑ v ∈ availVerts G σ,
              probEvent G (fun τ => ¬ IsHit τ c ∧ w₀ ≤ (W \ restrDom τ).card) r ((i, v) :: σ) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v _ => ihr ((i, v) :: σ) ?_
          rcases hbad with ⟨p, hp, hhit⟩ | hlt
          · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, hhit⟩
          · right
            have hsub : W \ restrDom ((i, v) :: σ) ⊆ W \ restrDom σ := by
              intro j hj
              simp only [restrDom, List.map_cons, List.toFinset_cons, Finset.mem_sdiff,
                Finset.mem_insert, not_or] at hj ⊢
              exact ⟨hj.1, hj.2.2⟩
            exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt
        rw [hinner, mul_zero]
  induction rem with
  | zero =>
      intro ρ _ _
      dsimp only [probEvent]
      split_ifs <;> norm_num
  | succ rem ih =>
      intro ρ hsum hk
      by_cases hbad : IsHit ρ c ∨ (W \ restrDom ρ).card < w₀
      · rw [hzero_of_bad (rem + 1) ρ hbad]
        exact pow_nonneg hB_nonneg (rem + 1)
      · push Not at hbad
        obtain ⟨hnotHit, hMge⟩ := hbad
        dsimp only [probEvent]
        let S := (Finset.univ : Finset (Fin k)) \ restrDom ρ
        let A := availVerts G ρ
        let M := W \ restrDom ρ
        have hMsub : M ⊆ S := fun i hi =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩
        have hS_pos : 0 < S.card := by
          have hdom := restrDom_card_le ρ
          have hc : S.card = k - (restrDom ρ).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        have hS_le_k : S.card ≤ k := by
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
        have hA_pos : 0 < A.card := by
          have himg := restrImg_card_le ρ
          have hnbr := hsp (restrImg ρ) (by omega)
          have hc : A.card = n - (closedNbrs G (restrImg ρ)).card := by
            dsimp only [A, availVerts]
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        let surv : List (Fin k × Fin n) → Prop := fun τ => ¬ IsHit τ c ∧ w₀ ≤ (W \ restrDom τ).card
        have hstep_le : ∀ i ∈ S, ∀ v ∈ A, probEvent G surv rem ((i, v) :: ρ) ≤ B ^ rem :=
          fun i _ v _ => ih ((i, v) :: ρ) (by simp; omega) (by simp; omega)
        have hinner_all : ∀ i ∈ S, ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ) ≤ (A.card : ℝ) * B ^ rem := by
          intro i hi
          calc ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ)
              ≤ ∑ _v ∈ A, B ^ rem := Finset.sum_le_sum fun v hv => hstep_le i hi v hv
            _ = (A.card : ℝ) * B ^ rem := by simp
        have hinner_M : ∀ i ∈ M,
            ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ) ≤ ((A.card : ℝ) / 2) * B ^ rem := by
          intro i hiM
          have hiW : i ∈ W := (Finset.mem_sdiff.mp hiM).1
          let K := A.filter fun v => IsHit ((i, v) :: ρ) c
          let U := A.filter fun v => ¬ IsHit ((i, v) :: ρ) c
          have hpart : K.card + U.card = A.card := by
            have hd : Disjoint K U := Finset.disjoint_left.mpr fun v hv1 hv2 =>
              (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
            have hu : K ∪ U = A := by
              ext v; simp only [K, U, Finset.mem_union, Finset.mem_filter]
              by_cases h : IsHit ((i, v) :: ρ) c <;> simp [h]
            rw [← Finset.card_union_of_disjoint hd, hu]
          have hK2 := hkill ρ (by omega) i hiW
          have hU_le : 2 * U.card ≤ A.card := by dsimp only [A, K] at hpart hK2 ⊢; omega
          have hU_R : (U.card : ℝ) ≤ (A.card : ℝ) / 2 := by
            have : (2 : ℝ) * (U.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hU_le
            linarith
          have hsplit : ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ) =
              ∑ v ∈ U, probEvent G surv rem ((i, v) :: ρ) := by
            have hu : K ∪ U = A := by
              ext v; simp only [K, U, Finset.mem_union, Finset.mem_filter]
              by_cases h : IsHit ((i, v) :: ρ) c <;> simp [h]
            have hd : Disjoint K U := Finset.disjoint_left.mpr fun v hv1 hv2 =>
              (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
            rw [← hu, Finset.sum_union hd]
            have hK0 : ∑ v ∈ K, probEvent G surv rem ((i, v) :: ρ) = 0 :=
              Finset.sum_eq_zero fun v hv => hzero_of_bad rem _ (Or.inl (Finset.mem_filter.mp hv).2)
            rw [hK0, zero_add]
          rw [hsplit]
          calc ∑ v ∈ U, probEvent G surv rem ((i, v) :: ρ)
              ≤ ∑ _v ∈ U, B ^ rem := Finset.sum_le_sum fun v hv =>
                hstep_le i (hMsub hiM) v (Finset.mem_filter.mp hv).1
            _ = (U.card : ℝ) * B ^ rem := by simp
            _ ≤ ((A.card : ℝ) / 2) * B ^ rem :=
                mul_le_mul_of_nonneg_right hU_R (pow_nonneg hB_nonneg rem)
        have hSsplit : S = (S \ M) ∪ M := (Finset.sdiff_union_of_subset hMsub).symm
        have hSdisj : Disjoint (S \ M) M := Finset.sdiff_disjoint
        have hScard_eq : (S \ M).card + M.card = S.card := by
          rw [← Finset.card_union_of_disjoint hSdisj, ← hSsplit]
        have htot : ∑ i ∈ S, ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ) ≤
            (((S.card : ℝ) - (M.card : ℝ) / 2) * (A.card : ℝ)) * B ^ rem := by
          have hsum_split : ∑ i ∈ S, ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ) =
              (∑ i ∈ S \ M, ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ)) +
              (∑ i ∈ M, ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ)) := by
            rw [← Finset.sum_union hSdisj, ← hSsplit]
          rw [hsum_split]
          have h1 : ∑ i ∈ S \ M, ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ) ≤
              ((S \ M).card : ℝ) * ((A.card : ℝ) * B ^ rem) := by
            calc _ ≤ ∑ _i ∈ S \ M, ((A.card : ℝ) * B ^ rem) :=
                  Finset.sum_le_sum fun i hi => hinner_all i (Finset.mem_sdiff.mp hi).1
              _ = ((S \ M).card : ℝ) * ((A.card : ℝ) * B ^ rem) := by simp
          have h2 : ∑ i ∈ M, ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ) ≤
              (M.card : ℝ) * (((A.card : ℝ) / 2) * B ^ rem) := by
            calc _ ≤ ∑ _i ∈ M, (((A.card : ℝ) / 2) * B ^ rem) :=
                  Finset.sum_le_sum fun i hi => hinner_M i hi
              _ = (M.card : ℝ) * (((A.card : ℝ) / 2) * B ^ rem) := by simp
          have hcardR : ((S \ M).card : ℝ) + (M.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hScard_eq
          have halg : ((S \ M).card : ℝ) * ((A.card : ℝ) * B ^ rem) +
              (M.card : ℝ) * (((A.card : ℝ) / 2) * B ^ rem) =
              (((S.card : ℝ) - (M.card : ℝ) / 2) * (A.card : ℝ)) * B ^ rem := by
            rw [← hcardR]; ring
          linarith
        have hSA_pos : (0 : ℝ) < (S.card : ℝ) * (A.card : ℝ) := by positivity
        have hratio : ((S.card : ℝ) - (M.card : ℝ) / 2) / (S.card : ℝ) ≤ B := by
          dsimp only [B]
          have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
          have hSkR : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS_le_k
          have hMR : (w₀ : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hMge
          have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have hfrac : (w₀ : ℝ) / (2 * (k : ℝ)) ≤ (M.card : ℝ) / (2 * (S.card : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have heq : ((S.card : ℝ) - (M.card : ℝ) / 2) / (S.card : ℝ) =
              1 - (M.card : ℝ) / (2 * (S.card : ℝ)) := by
            field_simp [hSR.ne']
          linarith
        calc (1 / ((S.card : ℝ) * (A.card : ℝ))) *
              ∑ i ∈ S, ∑ v ∈ A, probEvent G surv rem ((i, v) :: ρ)
            ≤ (1 / ((S.card : ℝ) * (A.card : ℝ))) *
                ((((S.card : ℝ) - (M.card : ℝ) / 2) * (A.card : ℝ)) * B ^ rem) :=
              mul_le_mul_of_nonneg_left htot (by positivity)
          _ = (((S.card : ℝ) - (M.card : ℝ) / 2) / (S.card : ℝ)) * B ^ rem := by
              have hAne : (A.card : ℝ) ≠ 0 := by positivity
              have hSne : (S.card : ℝ) ≠ 0 := by positivity
              field_simp [hAne, hSne]
          _ ≤ B * B ^ rem := mul_le_mul_of_nonneg_right hratio (pow_nonneg hB_nonneg rem)
          _ = B ^ (rem + 1) := by rw [pow_succ']

/-- Elementary real-to-Nat conversion: if `1 ≤ 2 * S * (1 - w / (2 * k)) ^ t` (`1 ≤ k`, `w ≤ k`),
then `2 ^ ((t * w) / (2 * k) - 1) ≤ S`. -/
private theorem nat_exp_lb_of_one_sub_pow_le {S t w k : Nat} (hk : 1 ≤ k) (hwk : w ≤ k)
    (h1 : (1 : ℝ) ≤ 2 * (S : ℝ) * (1 - (w : ℝ) / (2 * (k : ℝ))) ^ t) :
    2 ^ ((t * w) / (2 * k) - 1) ≤ S := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hwkR : (w : ℝ) ≤ (k : ℝ) := by exact_mod_cast hwk
  have hbase_nn : 0 ≤ 1 - (w : ℝ) / (2 * (k : ℝ)) := by
    have : (w : ℝ) / (2 * (k : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀] <;> linarith
    linarith
  have hx : 1 - (w : ℝ) / (2 * (k : ℝ)) ≤ Real.exp (- ((w : ℝ) / (2 * (k : ℝ)))) := by
    have h := Real.add_one_le_exp (- ((w : ℝ) / (2 * (k : ℝ))))
    linarith
  have hpow : (1 - (w : ℝ) / (2 * (k : ℝ))) ^ t ≤ Real.exp (- ((t : ℝ) * (w : ℝ) / (2 * (k : ℝ)))) := by
    calc (1 - (w : ℝ) / (2 * (k : ℝ))) ^ t
        ≤ (Real.exp (- ((w : ℝ) / (2 * (k : ℝ))))) ^ t := pow_le_pow_left₀ hbase_nn hx t
      _ = Real.exp ((t : ℝ) * (- ((w : ℝ) / (2 * (k : ℝ))))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (- ((t : ℝ) * (w : ℝ) / (2 * (k : ℝ)))) := by ring_nf
  have h2S : Real.exp ((t : ℝ) * (w : ℝ) / (2 * (k : ℝ))) ≤ 2 * (S : ℝ) := by
    have hpos : 0 < Real.exp ((t : ℝ) * (w : ℝ) / (2 * (k : ℝ))) := Real.exp_pos _
    have hmul : 1 ≤ 2 * (S : ℝ) * Real.exp (- ((t : ℝ) * (w : ℝ) / (2 * (k : ℝ)))) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hinv : Real.exp (- ((t : ℝ) * (w : ℝ) / (2 * (k : ℝ)))) *
        Real.exp ((t : ℝ) * (w : ℝ) / (2 * (k : ℝ))) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have h2leE : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set q : Nat := (t * w) / (2 * k)
  have hq_le : (q : ℝ) ≤ (t : ℝ) * (w : ℝ) / (2 * (k : ℝ)) := by
    have hnat : q * (2 * k) ≤ t * w := Nat.div_mul_le_self (t * w) (2 * k)
    have hR : (q : ℝ) * (2 * (k : ℝ)) ≤ (t : ℝ) * (w : ℝ) := by exact_mod_cast hnat
    exact (le_div_iff₀ (by positivity)).mpr hR
  have h2q : (2 : ℝ) ^ q ≤ 2 * (S : ℝ) := by
    calc (2 : ℝ) ^ q ≤ (Real.exp 1) ^ q := pow_le_pow_left₀ (by norm_num) h2leE q
      _ = Real.exp (q : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp ((t : ℝ) * (w : ℝ) / (2 * (k : ℝ))) := Real.exp_le_exp.mpr hq_le
      _ ≤ 2 * (S : ℝ) := h2S
  cases hq : q with
  | zero =>
      simp only [Nat.zero_sub, Nat.pow_zero]
      by_contra h0
      have hS0 : S = 0 := by omega
      subst hS0
      simp at h1
      linarith
  | succ q' =>
      simp only [Nat.add_sub_cancel]
      rw [hq, pow_succ'] at h2q
      have hR' : ((2 ^ q' : Nat) : ℝ) ≤ (S : ℝ) := by
        have : (2 : ℝ) ^ q' ≤ (S : ℝ) := by linarith
        simpa using this
      exact_mod_cast hR'

/-- **Unconditional BIS `DAGRes` & `TreeRes` Exponential Lower Bound (`bis_indSet_dagRes_exp_lb`):**
for any graph `G : SimpleGraphSpec n` with `edgeCount G ≤ Δ * n` (`1 ≤ Δ`, `8192 * Δ ≤ n`),
`IsBISSparseGraph G (n / (512 * Δ)) 1 4`, and `n / (512 * Δ) ≤ k ≤ n`:
1. Every `DAGResProof` of `indSetCNF G k`, `indSetFuncCNF G k`, or `vertexCoverDualCNF G (n - k)`
   has size at least `2 ^ (n / (134217728 * Δ ^ 2))`;
2. Every `TreeResProof` of `indSetCNF G k` has size at least `2 ^ (n / (134217728 * Δ ^ 2))`. -/
theorem bis_indSet_dagRes_exp_lb {n k Δ : Nat} (G : SimpleGraphSpec n)
    (hΔ : 1 ≤ Δ) (hn : 8192 * Δ ≤ n) (hedge : edgeCount G ≤ Δ * n)
    (hsp : IsBISSparseGraph G (n / (512 * Δ)) 1 4)
    (hk_lo : n / (512 * Δ) ≤ k) (hk_hi : k ≤ n) :
    (∀ π : DAGResProof (indSetFuncCNF G k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
    (∀ π : DAGResProof (indSetCNF G k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
    (∀ π : DAGResProof (vertexCoverDualCNF G (n - k)), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
    (∀ t : TreeResProof (indSetCNF G k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size) := by
  set R : Nat := n / (512 * Δ)
  have hR_ge : 16 ≤ R := (Nat.le_div_iff_mul_le (by omega : 0 < 512 * Δ)).mpr (by linarith)
  set t : Nat := R / 2
  set R' : Nat := R / 2
  set w₀ : Nat := R' / 4
  have hR'4 : 4 ≤ R' := by omega
  have hk1 : 1 ≤ k := by omega
  have hn4 : 4 ≤ n := by omega
  have hw₀k : w₀ ≤ k := by omega
  have hfunc : ∀ π : DAGResProof (indSetFuncCNF G k), 2 ^ ((t * w₀) / (2 * k) - 1) ≤ π.size := by
    intro π
    let BadStep : DAGResStep (k * n) → List (Fin k × Fin n) → Prop := fun st ρ =>
      ¬ IsHit ρ st.clause ∧
      (w₀ ≤ (GoodPosSlots st.clause \ restrDom ρ).card ∨ w₀ ≤ (NegSlots st.clause \ restrDom ρ).card)
    have hall_bad : ∀ ρ : List (Fin k × Fin n), ValidPartialIS G ρ → ρ.length = t →
        ∃ st ∈ π.steps, BadStep st ρ := by
      intro ρ hρ hlen
      have hAv_large : n ≤ 2 * (availVerts G ρ).card := by
        have himg := restrImg_card_le ρ
        have hnbr := hsp (restrImg ρ) (by omega)
        have hc : (availVerts G ρ).card = n - (closedNbrs G (restrImg ρ)).card := by
          unfold availVerts
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨I₀, hI₀_sub, hI₀_ind, hI₀_card⟩ :=
        exists_indSet_in_large_subset_of_sparse G hΔ (by omega) hedge (availVerts G ρ) hAv_large
      have hR'_le_I₀ : R' ≤ I₀.card := by
        have hdiv : n / (512 * Δ) ≤ n / (36 * Δ) := Nat.div_le_div_left (by omega) (by omega)
        omega
      obtain ⟨st, hst_mem, hnotHit, hwidth⟩ :=
        bis_indSet_bottleneck_of_restriction G ρ hρ hR'4 (by omega) hsp
          ⟨I₀, hI₀_sub, hI₀_ind, hR'_le_I₀⟩ π
      refine ⟨st, hst_mem, hnotHit, ?_⟩
      rcases hwidth with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hone : probEvent G (fun ρ => ∃ st ∈ π.steps, BadStep st ρ) t [] = 1 :=
      probEvent_eq_one_of_all G _ hsp hn4 t [] ⟨List.nodup_nil, List.nodup_nil, (fun _ h => by cases h)⟩
        (by simp; omega) (by simp; omega) (fun ρ hρ hlen => hall_bad ρ hρ (by simpa using hlen))
    have hsum_le := probEvent_exists_list_le G π.steps BadStep t []
    have hstep_ub : ∀ st ∈ π.steps,
        probEvent G (BadStep st) t [] ≤ 2 * (1 - (w₀ : ℝ) / (2 * (k : ℝ))) ^ t := by
      intro st _
      have hmono' : probEvent G (BadStep st) t [] ≤
          probEvent G (fun ρ =>
            (¬ IsHit ρ st.clause ∧ w₀ ≤ (GoodPosSlots st.clause \ restrDom ρ).card) ∨
            (¬ IsHit ρ st.clause ∧ w₀ ≤ (NegSlots st.clause \ restrDom ρ).card)) t [] :=
        probEvent_mono G _ _ (fun ρ ⟨hn, h⟩ => h.elim (fun a => Or.inl ⟨hn, a⟩) (fun b => Or.inr ⟨hn, b⟩)) t []
      have hor := probEvent_or_le G
        (fun ρ => ¬ IsHit ρ st.clause ∧ w₀ ≤ (GoodPosSlots st.clause \ restrDom ρ).card)
        (fun ρ => ¬ IsHit ρ st.clause ∧ w₀ ≤ (NegSlots st.clause \ restrDom ρ).card) t []
      have hpos_ub := probSurvive_le_pow G hsp hn4 hw₀k hk1 st.clause (GoodPosSlots st.clause)
        (fun ρ hρlen i hiG => by
          simp only [GoodPosSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hiG
          have himg := restrImg_card_le ρ
          have hnbr := hsp (restrImg ρ) (by omega)
          let P := Finset.univ.filter fun v : Fin n => ⟨indVar n i v, true⟩ ∈ st.clause
          let K := (availVerts G ρ).filter fun v => IsHit ((i, v) :: ρ) st.clause
          have hsub : P \ closedNbrs G (restrImg ρ) ⊆ K := by
            intro v hv
            simp only [P, K, availVerts, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact ⟨hv.2, ⟨(i, v), List.mem_cons_self, Or.inl hv.1⟩⟩
          have hPcard : P.card ≤ (P \ closedNbrs G (restrImg ρ)).card + (closedNbrs G (restrImg ρ)).card := by
            have hu : P ⊆ (P \ closedNbrs G (restrImg ρ)) ∪ closedNbrs G (restrImg ρ) := fun v hv => by
              by_cases h : v ∈ closedNbrs G (restrImg ρ)
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
            exact le_trans (Finset.card_le_card hu) (Finset.card_union_le _ _)
          have hKle := Finset.card_le_card hsub
          have hAle : (availVerts G ρ).card ≤ n := by
            simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (availVerts G ρ)
          dsimp only [P, K] at hPcard hKle hiG ⊢
          omega)
        t [] (by simp; omega) (by simp; omega)
      have hneg_ub := probSurvive_le_pow G hsp hn4 hw₀k hk1 st.clause (NegSlots st.clause)
        (fun ρ hρlen i hiN => by
          simp only [NegSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hiN
          obtain ⟨v₀, hv₀⟩ := hiN
          let K := (availVerts G ρ).filter fun v => IsHit ((i, v) :: ρ) st.clause
          have hsub : (availVerts G ρ).erase v₀ ⊆ K := by
            intro v hv
            obtain ⟨hne, hvA⟩ := Finset.mem_erase.mp hv
            exact Finset.mem_filter.mpr ⟨hvA, ⟨(i, v), List.mem_cons_self, Or.inr ⟨v₀, hne.symm, hv₀⟩⟩⟩
          have hKle := Finset.card_le_card hsub
          have her : (availVerts G ρ).card - 1 ≤ ((availVerts G ρ).erase v₀).card :=
            Finset.pred_card_le_card_erase
          have himg := restrImg_card_le ρ
          have hnbr := hsp (restrImg ρ) (by omega)
          have hAv_ge : 2 ≤ (availVerts G ρ).card := by
            have hc : (availVerts G ρ).card = n - (closedNbrs G (restrImg ρ)).card := by
              unfold availVerts
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            omega
          dsimp only [K] at hKle ⊢
          omega)
        t [] (by simp; omega) (by simp; omega)
      linarith
    have hlist_ub : (π.steps.map fun st => probEvent G (BadStep st) t []).sum ≤
        (π.size : ℝ) * (2 * (1 - (w₀ : ℝ) / (2 * (k : ℝ))) ^ t) := by
      have hgen : ∀ (L : List (DAGResStep (k * n))) (B : ℝ),
          (∀ st ∈ L, probEvent G (BadStep st) t [] ≤ B) →
          (L.map fun st => probEvent G (BadStep st) t []).sum ≤ (L.length : ℝ) * B := by
        intro L B hB
        induction L with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := hB x List.mem_cons_self
            have h2 := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
            linarith
      simpa [DAGResProof.size] using hgen π.steps _ hstep_ub
    have hineq : (1 : ℝ) ≤ 2 * (π.size : ℝ) * (1 - (w₀ : ℝ) / (2 * (k : ℝ))) ^ t := by linarith
    exact nat_exp_lb_of_one_sub_pow_le hk1 hw₀k hineq
  have hexp_lb : n / (134217728 * Δ ^ 2) ≤ (t * w₀) / (2 * k) - 1 := by
    by_cases hbig : 134217728 * Δ ^ 2 ≤ n
    · have hR_mul : n < (R + 1) * (512 * Δ) := by
        dsimp only [R]
        have h := Nat.lt_div_mul_add (a := n) (b := 512 * Δ) (by omega)
        linarith
      have hn_le_R : n ≤ 1024 * Δ * R := by
        have h1 : R + 1 ≤ 2 * R := by omega
        calc n ≤ (R + 1) * (512 * Δ) := hR_mul.le
          _ ≤ (2 * R) * (512 * Δ) := Nat.mul_le_mul_right _ h1
          _ = 1024 * Δ * R := by ring
      have htw : R ^ 2 ≤ 32 * (t * w₀) := by
        have h1 : 2 * R ≤ 5 * t := by omega
        have h2 : R ≤ 12 * w₀ := by omega
        have h3 : 2 * R ^ 2 ≤ 2 * (32 * (t * w₀)) := by
          calc 2 * R ^ 2 = (2 * R) * R := by ring
            _ ≤ (5 * t) * (12 * w₀) := Nat.mul_le_mul h1 h2
            _ = 60 * (t * w₀) := by ring
            _ ≤ 64 * (t * w₀) := Nat.mul_le_mul_right _ (by decide)
            _ = 2 * (32 * (t * w₀)) := by ring
        exact Nat.le_of_mul_le_mul_left h3 (by decide : 0 < 2)
      set q := n / (134217728 * Δ ^ 2)
      have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hbig)
      have hq_mul : q * (134217728 * Δ ^ 2) ≤ n := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le n (134217728 * Δ ^ 2)
      have h2q : (q + 1) * (67108864 * Δ ^ 2) ≤ n := by
        have : q + 1 ≤ 2 * q := by omega
        calc (q + 1) * (67108864 * Δ ^ 2)
            ≤ (2 * q) * (67108864 * Δ ^ 2) := Nat.mul_le_mul_right _ this
          _ = q * (134217728 * Δ ^ 2) := by ring
          _ ≤ n := hq_mul
      have hq_le : q + 1 ≤ (t * w₀) / (2 * k) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]
        have hsc : (q + 1) * (2 * k) * (32 * (1024 * Δ) ^ 2) ≤ (t * w₀) * (32 * (1024 * Δ) ^ 2) := by
          calc (q + 1) * (2 * k) * (32 * (1024 * Δ) ^ 2)
              ≤ (q + 1) * (2 * n) * (32 * (1024 * Δ) ^ 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hk_hi))
            _ = ((q + 1) * (67108864 * Δ ^ 2)) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n h2q
            _ ≤ (1024 * Δ * R) * (1024 * Δ * R) := Nat.mul_le_mul hn_le_R hn_le_R
            _ = R ^ 2 * (1024 * Δ) ^ 2 := by ring
            _ ≤ (32 * (t * w₀)) * (1024 * Δ) ^ 2 := Nat.mul_le_mul_right _ htw
            _ = (t * w₀) * (32 * (1024 * Δ) ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_right hsc (by positivity)
      omega
    · have h0 : n / (134217728 * Δ ^ 2) = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0]
      exact Nat.zero_le _
  have hfunc' : ∀ π : DAGResProof (indSetFuncCNF G k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size :=
    fun π => le_trans (Nat.pow_le_pow_right (by decide) hexp_lb) (hfunc π)
  have hbase : ∀ π : DAGResProof (indSetCNF G k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size := fun π => by
    have h := hfunc' (dagResProof_indSet_to_func π)
    simpa [(dagResProof_indSet_to_func_bounds π).1] using h
  have hdual : ∀ π : DAGResProof (vertexCoverDualCNF G (n - k)),
      2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size := fun π => by
    have h := hbase (dagResProof_vertexCoverDual_to_indSet hk_hi π)
    simpa [(dagResProof_vertexCoverDual_to_indSet_bounds hk_hi π).1] using h
  have htree : ∀ tr : TreeResProof (indSetCNF G k),
      2 ^ (n / (134217728 * Δ ^ 2)) ≤ tr.tree.size := fun tr => by
    obtain ⟨π, hsz, _⟩ := treeRes_embeds_in_dagRes tr
    exact le_trans (hbase π) hsz
  exact ⟨hfunc', hbase, hdual, htree⟩

/-- Two-move joint `(D, ρ)` sequential-tree probability for `vertexCoverCNF G (n - k)`: each step
picks a cover-deletion vertex `w ∈ vcAvailVerts G D ρ`, then picks a slot `i ∉ restrDom ρ` and an
independent-set vertex `v ∈ (vcAvailVerts G D ρ).erase w`. -/
noncomputable def vcProbEvent {n k : Nat} (G : SimpleGraphSpec n)
    (pred : Finset (Fin n) → List (Fin k × Fin n) → Prop) [∀ D, DecidablePred (pred D)] :
    Nat → Finset (Fin n) → List (Fin k × Fin n) → ℝ
  | 0, D, ρ => if pred D ρ then 1 else 0
  | rem + 1, D, ρ =>
      let A1 := vcAvailVerts G D ρ
      let S := (Finset.univ : Finset (Fin k)) \ restrDom ρ
      (1 / (A1.card : ℝ)) * ∑ w ∈ A1,
        let A2 := A1.erase w
        (1 / ((S.card : ℝ) * (A2.card : ℝ))) *
          ∑ i ∈ S, ∑ v ∈ A2, vcProbEvent G pred rem (insert w D) ((i, v) :: ρ)

private theorem vcProbEvent_eq_one_of_all {n k R : Nat} (G : SimpleGraphSpec n)
    (pred : Finset (Fin n) → List (Fin k × Fin n) → Prop) [∀ D, DecidablePred (pred D)]
    (hsp : IsBISSparseGraph G R 1 4) (_hn : 16 ≤ n) :
    ∀ (rem : Nat) (D : Finset (Fin n)) (ρ : List (Fin k × Fin n)),
      ValidPartialIS G ρ → Disjoint D (restrImg ρ) →
      8 * (D.card + rem) ≤ n → ρ.length + rem ≤ R → ρ.length + rem ≤ k →
      (∀ D' ρ', ValidPartialIS G ρ' → Disjoint D' (restrImg ρ') →
        D'.card ≤ D.card + rem → ρ'.length = ρ.length + rem → pred D' ρ') →
      vcProbEvent G pred rem D ρ = 1 := by
  intro rem
  induction rem with
  | zero =>
      intro D ρ hρ hdisj _ _ _ hall
      simp [vcProbEvent, hall D ρ hρ hdisj (by omega) rfl]
  | succ rem ih =>
      intro D ρ hρ hdisj hD hsum hk hall
      dsimp only [vcProbEvent]
      let A1 := vcAvailVerts G D ρ
      let S := (Finset.univ : Finset (Fin k)) \ restrDom ρ
      have himg := restrImg_card_le ρ
      have hnbr := hsp (restrImg ρ) (by omega)
      have hA1_ge : 2 ≤ A1.card := by
        have hc : A1.card = n - (D ∪ closedNbrs G (restrImg ρ)).card := by
          dsimp only [A1, vcAvailVerts]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hu := Finset.card_union_le D (closedNbrs G (restrImg ρ))
        omega
      have hS_pos : 0 < S.card := by
        have hdom := restrDom_card_le ρ
        have hc : S.card = k - (restrDom ρ).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hterm : ∀ w ∈ A1,
          (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
            ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G pred rem (insert w D) ((i, v) :: ρ) = 1 := by
        intro w hw
        have hA2_pos : 0 < (A1.erase w).card := by
          rw [Finset.card_erase_of_mem hw]; omega
        have hinner : ∀ i ∈ S, ∀ v ∈ A1.erase w,
            vcProbEvent G pred rem (insert w D) ((i, v) :: ρ) = 1 := by
          intro i hi v hv
          obtain ⟨hvw, hvA1⟩ := Finset.mem_erase.mp hv
          have hv_av : v ∈ availVerts G ρ := by
            have h := Finset.mem_sdiff.mp hvA1
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hm => h.2 (Finset.mem_union_right _ hm)⟩
          have hρ' := validPartialIS_cons hρ (Finset.mem_sdiff.mp hi).2 hv_av
          have hdisj' : Disjoint (insert w D) (restrImg ((i, v) :: ρ)) := by
            rw [Finset.disjoint_left]
            intro x hx hxI
            simp only [restrImg, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hx hxI
            rcases hx with rfl | hxD <;> rcases hxI with rfl | hxρ
            · exact hvw rfl
            · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ (subset_closedNbrs G _ hxρ))
            · exact (Finset.mem_sdiff.mp hvA1).2 (Finset.mem_union_left _ hxD)
            · exact Finset.disjoint_left.mp hdisj hxD hxρ
          have hD' : (insert w D).card ≤ D.card + 1 := Finset.card_insert_le w D
          exact ih (insert w D) ((i, v) :: ρ) hρ' hdisj' (by omega) (by simp; omega) (by simp; omega)
            (fun D' ρ' hρ'' hdj'' hDc'' hlen'' => hall D' ρ' hρ'' hdj'' (by omega) (by simp at hlen''; omega))
        have hsum_eq : ∑ i ∈ S, ∑ v ∈ A1.erase w,
            vcProbEvent G pred rem (insert w D) ((i, v) :: ρ) = (S.card : ℝ) * ((A1.erase w).card : ℝ) := by
          calc _ = ∑ i ∈ S, ∑ _v ∈ A1.erase w, (1 : ℝ) :=
                Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun v hv => hinner i hi v hv
            _ = (S.card : ℝ) * ((A1.erase w).card : ℝ) := by simp
        rw [hsum_eq]
        have hne : ((S.card : ℝ) * ((A1.erase w).card : ℝ)) ≠ 0 := by positivity
        field_simp [hne]
      have houter : ∑ w ∈ A1, (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
          ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G pred rem (insert w D) ((i, v) :: ρ) = (A1.card : ℝ) := by
        calc _ = ∑ _w ∈ A1, (1 : ℝ) := Finset.sum_congr rfl hterm
          _ = (A1.card : ℝ) := by simp
      change (1 / (A1.card : ℝ)) *
          ∑ w ∈ A1, (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
            ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G pred rem (insert w D) ((i, v) :: ρ) = 1
      rw [houter]
      have hA1ne : (A1.card : ℝ) ≠ 0 := by positivity
      field_simp [hA1ne]

private theorem vcProbEvent_mono {n k : Nat} (G : SimpleGraphSpec n)
    (p q : Finset (Fin n) → List (Fin k × Fin n) → Prop)
    [∀ D, DecidablePred (p D)] [∀ D, DecidablePred (q D)]
    (himp : ∀ D ρ, p D ρ → q D ρ) :
    ∀ (rem : Nat) (D : Finset (Fin n)) (ρ : List (Fin k × Fin n)),
      vcProbEvent G p rem D ρ ≤ vcProbEvent G q rem D ρ
  | 0, D, ρ => by
      dsimp only [vcProbEvent]
      split_ifs with hp hq
      · exact le_rfl
      · exact False.elim (hq (himp D ρ hp))
      · norm_num
      · exact le_rfl
  | rem + 1, D, ρ => by
      dsimp only [vcProbEvent]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => ?_)
        (by positivity)
      exact vcProbEvent_mono G p q himp rem _ _

private theorem vcProbEvent_or_le {n k : Nat} (G : SimpleGraphSpec n)
    (p q : Finset (Fin n) → List (Fin k × Fin n) → Prop)
    [∀ D, DecidablePred (p D)] [∀ D, DecidablePred (q D)] :
    ∀ (rem : Nat) (D : Finset (Fin n)) (ρ : List (Fin k × Fin n)),
      vcProbEvent G (fun D ρ => p D ρ ∨ q D ρ) rem D ρ ≤
        vcProbEvent G p rem D ρ + vcProbEvent G q rem D ρ
  | 0, D, ρ => by
      dsimp only [vcProbEvent]
      by_cases hp : p D ρ <;> by_cases hq : q D ρ <;> simp [hp, hq]
  | rem + 1, D, ρ => by
      dsimp only [vcProbEvent]
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => vcProbEvent_or_le G p q rem _ _

private theorem vcProbEvent_exists_list_le {n k : Nat} {α : Type} (G : SimpleGraphSpec n)
    (L : List α) (P : α → Finset (Fin n) → List (Fin k × Fin n) → Prop)
    [∀ a D, DecidablePred (P a D)] :
    ∀ (rem : Nat) (D : Finset (Fin n)) (ρ : List (Fin k × Fin n)),
      vcProbEvent G (fun D ρ => ∃ a ∈ L, P a D ρ) rem D ρ ≤
        (L.map fun a => vcProbEvent G (P a) rem D ρ).sum := by
  induction L with
  | nil =>
      intro rem D ρ
      have hzero : ∀ (r : Nat) (D' : Finset (Fin n)) (σ : List (Fin k × Fin n)),
          vcProbEvent G (fun D ρ => ∃ a ∈ ([] : List α), P a D ρ) r D' σ = 0 := by
        intro r
        induction r with
        | zero => intro D' σ; simp [vcProbEvent]
        | succ r ihr =>
            intro D' σ; dsimp only [vcProbEvent]
            have h1 : ∀ w ∈ vcAvailVerts G D' σ,
                (1 / (((Finset.univ \ restrDom σ).card : ℝ) * (((vcAvailVerts G D' σ).erase w).card : ℝ))) *
                  ∑ i ∈ Finset.univ \ restrDom σ, ∑ v ∈ (vcAvailVerts G D' σ).erase w,
                    vcProbEvent G (fun D ρ => ∃ a ∈ ([] : List α), P a D ρ) r (insert w D') ((i, v) :: σ) = 0 :=
              fun w _ => by
                rw [Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ihr _ _, mul_zero]
            rw [Finset.sum_eq_zero h1, mul_zero]
      rw [hzero]; simp
  | cons a as ih =>
      intro rem D ρ
      have h1 := vcProbEvent_mono G (fun D ρ => ∃ x ∈ a :: as, P x D ρ)
        (fun D ρ => P a D ρ ∨ ∃ x ∈ as, P x D ρ)
        (fun D σ ⟨x, hx, hP⟩ => (List.mem_cons.mp hx).elim (fun h => Or.inl (h ▸ hP)) (fun ht => Or.inr ⟨x, ht, hP⟩))
        rem D ρ
      have h2 := vcProbEvent_or_le G (P a) (fun D ρ => ∃ x ∈ as, P x D ρ) rem D ρ
      have h3 := ih rem D ρ
      simp only [List.map_cons, List.sum_cons]
      linarith

private theorem vcProbSurvive_pos_le {n k R w₀ : Nat} (G : SimpleGraphSpec n)
    (hsp : IsBISSparseGraph G R 1 4) (hn : 16 ≤ n) (hw₀k : w₀ ≤ k) (hk1 : 1 ≤ k)
    (c : Clause (n + k * n)) :
    ∀ (rem : Nat) (D : Finset (Fin n)) (ρ : List (Fin k × Fin n)),
      8 * (D.card + rem) ≤ n → ρ.length + rem ≤ R → ρ.length + rem ≤ k →
      vcProbEvent G (fun D' σ => ¬ IsVCHit D' σ c ∧ w₀ ≤ (VCGoodPosSlots c \ restrDom σ).card)
        rem D ρ ≤ (1 - (w₀ : ℝ) / (4 * (k : ℝ))) ^ rem := by
  intro rem
  let B : ℝ := 1 - (w₀ : ℝ) / (4 * (k : ℝ))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have h1 : (w₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hw₀k
    have h2 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have : (w₀ : ℝ) / (4 * (k : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀] <;> linarith
    linarith
  have hzero : ∀ (r : Nat) (D' : Finset (Fin n)) (σ : List (Fin k × Fin n)),
      (IsVCHit D' σ c ∨ (VCGoodPosSlots c \ restrDom σ).card < w₀) →
      vcProbEvent G (fun D'' τ => ¬ IsVCHit D'' τ c ∧ w₀ ≤ (VCGoodPosSlots c \ restrDom τ).card)
        r D' σ = 0 := by
    intro r
    induction r with
    | zero =>
        intro D' σ hbad
        dsimp only [vcProbEvent]
        split_ifs with h
        · exfalso; rcases hbad with h1 | h2; exact h.1 h1; omega
        · rfl
    | succ r ihr =>
        intro D' σ hbad
        dsimp only [vcProbEvent]
        have h1 : ∀ w ∈ vcAvailVerts G D' σ,
            (1 / (((Finset.univ \ restrDom σ).card : ℝ) * (((vcAvailVerts G D' σ).erase w).card : ℝ))) *
              ∑ i ∈ Finset.univ \ restrDom σ, ∑ v ∈ (vcAvailVerts G D' σ).erase w,
                vcProbEvent G _ r (insert w D') ((i, v) :: σ) = 0 := fun w _ => by
          rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v _ => ihr _ _ (by
            rcases hbad with (⟨u, hu, huH⟩ | ⟨p, hp, hpH⟩) | hlt
            · exact Or.inl (Or.inl ⟨u, Finset.mem_insert_of_mem hu, huH⟩)
            · exact Or.inl (Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpH⟩)
            · right
              have hsub : VCGoodPosSlots c \ restrDom ((i, v) :: σ) ⊆ VCGoodPosSlots c \ restrDom σ :=
                fun j hj => by
                  simp only [restrDom, List.map_cons, List.toFinset_cons, Finset.mem_sdiff,
                    Finset.mem_insert, not_or] at hj ⊢
                  exact ⟨hj.1, hj.2.2⟩
              exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt), mul_zero]
        rw [Finset.sum_eq_zero h1, mul_zero]
  induction rem with
  | zero => intro D ρ _ _ _; dsimp only [vcProbEvent]; split_ifs <;> norm_num
  | succ rem ih =>
      intro D ρ hD hsum hk
      by_cases hbad : IsVCHit D ρ c ∨ (VCGoodPosSlots c \ restrDom ρ).card < w₀
      · rw [hzero (rem + 1) D ρ hbad]; exact pow_nonneg hB_nn (rem + 1)
      · push Not at hbad
        obtain ⟨_, hMge⟩ := hbad
        dsimp only [vcProbEvent]
        let A1 := vcAvailVerts G D ρ
        let S := (Finset.univ : Finset (Fin k)) \ restrDom ρ
        let M := VCGoodPosSlots c \ restrDom ρ
        have hMsub : M ⊆ S := fun i hi =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩
        have himg := restrImg_card_le ρ
        have hnbr := hsp (restrImg ρ) (by omega)
        have hA1_ge : 2 ≤ A1.card := by
          have hc : A1.card = n - (D ∪ closedNbrs G (restrImg ρ)).card := by
            dsimp only [A1, vcAvailVerts]
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hu := Finset.card_union_le D (closedNbrs G (restrImg ρ))
          omega
        have hS_pos : 0 < S.card := by
          have hdom := restrDom_card_le ρ
          have hc : S.card = k - (restrDom ρ).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        have hS_le_k : S.card ≤ k := by
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
        let surv : Finset (Fin n) → List (Fin k × Fin n) → Prop :=
          fun D' σ => ¬ IsVCHit D' σ c ∧ w₀ ≤ (VCGoodPosSlots c \ restrDom σ).card
        have hper_w : ∀ w ∈ A1,
            (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
              ∑ i ∈ S, ∑ v ∈ A1.erase w,
                vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) ≤ B ^ (rem + 1) := by
          intro w hw
          let A2 := A1.erase w
          have hA2_pos : 0 < A2.card := by rw [Finset.card_erase_of_mem hw]; omega
          have hA2_le_n : A2.card ≤ n := by
            simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ A2
          have hstep : ∀ i ∈ S, ∀ v ∈ A2,
              vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) ≤ B ^ rem := fun i _ v _ =>
            ih (insert w D) ((i, v) :: ρ) (by have := Finset.card_insert_le w D; omega)
              (by simp; omega) (by simp; omega)
          have hinner_all : ∀ i ∈ S,
              ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) ≤ (A2.card : ℝ) * B ^ rem :=
            fun i hi => by
              calc _ ≤ ∑ _v ∈ A2, B ^ rem := Finset.sum_le_sum fun v hv => hstep i hi v hv
                _ = (A2.card : ℝ) * B ^ rem := by simp
          have hinner_M : ∀ i ∈ M,
              ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) ≤
                (3 * (A2.card : ℝ) / 4) * B ^ rem := by
            intro i hiM
            have hiG : i ∈ VCGoodPosSlots c := (Finset.mem_sdiff.mp hiM).1
            simp only [VCGoodPosSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hiG
            let P := Finset.univ.filter fun v : Fin n => ⟨vcSelVar i v, true⟩ ∈ c ∨ ⟨vcVertexVar v, false⟩ ∈ c
            let K := A2.filter fun v => IsVCHit (insert w D) ((i, v) :: ρ) c
            let U := A2.filter fun v => ¬ IsVCHit (insert w D) ((i, v) :: ρ) c
            have hKsub : P \ (insert w (D ∪ closedNbrs G (restrImg ρ))) ⊆ K := by
              intro v hv
              obtain ⟨hvP, hvNot⟩ := Finset.mem_sdiff.mp hv
              simp only [Finset.mem_insert, not_or] at hvNot
              have hvA2 : v ∈ A2 := Finset.mem_erase.mpr ⟨hvNot.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvNot.2⟩⟩
              refine Finset.mem_filter.mpr ⟨hvA2, Or.inr ⟨(i, v), List.mem_cons_self, ?_⟩⟩
              rcases (Finset.mem_filter.mp hvP).2 with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
            have hKcard : n ≤ 4 * K.card := by
              have h1 := Finset.card_le_card hKsub
              have h2 : P.card ≤ (P \ (insert w (D ∪ closedNbrs G (restrImg ρ)))).card +
                  (insert w (D ∪ closedNbrs G (restrImg ρ))).card := by
                have hu : P ⊆ (P \ insert w (D ∪ closedNbrs G (restrImg ρ))) ∪
                    insert w (D ∪ closedNbrs G (restrImg ρ)) := fun v hv => by
                  by_cases h : v ∈ insert w (D ∪ closedNbrs G (restrImg ρ))
                  · exact Finset.mem_union_right _ h
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
                exact le_trans (Finset.card_le_card hu) (Finset.card_union_le _ _)
              have h3 := Finset.card_insert_le w (D ∪ closedNbrs G (restrImg ρ))
              have h4 := Finset.card_union_le D (closedNbrs G (restrImg ρ))
              dsimp only [P] at h1 h2
              omega
            have hpart : K.card + U.card = A2.card := by
              have hd : Disjoint K U := Finset.disjoint_left.mpr fun v hv1 hv2 =>
                (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
              have hu : K ∪ U = A2 := by
                ext v; simp only [K, U, Finset.mem_union, Finset.mem_filter]
                by_cases h : IsVCHit (insert w D) ((i, v) :: ρ) c <;> simp [h]
              rw [← Finset.card_union_of_disjoint hd, hu]
            have hU_le : 4 * U.card ≤ 3 * A2.card := by omega
            have hU_R : (U.card : ℝ) ≤ 3 * (A2.card : ℝ) / 4 := by
              have : (4 : ℝ) * (U.card : ℝ) ≤ 3 * (A2.card : ℝ) := by exact_mod_cast hU_le
              linarith
            have hsplit : ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) =
                ∑ v ∈ U, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) := by
              have hu : K ∪ U = A2 := by
                ext v; simp only [K, U, Finset.mem_union, Finset.mem_filter]
                by_cases h : IsVCHit (insert w D) ((i, v) :: ρ) c <;> simp [h]
              have hd : Disjoint K U := Finset.disjoint_left.mpr fun v hv1 hv2 =>
                (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
              rw [← hu, Finset.sum_union hd]
              rw [Finset.sum_eq_zero fun v hv => hzero rem _ _ (Or.inl (Finset.mem_filter.mp hv).2), zero_add]
            rw [hsplit]
            calc _ ≤ ∑ _v ∈ U, B ^ rem :=
                  Finset.sum_le_sum fun v hv => hstep i (hMsub hiM) v (Finset.mem_filter.mp hv).1
              _ = (U.card : ℝ) * B ^ rem := by simp
              _ ≤ (3 * (A2.card : ℝ) / 4) * B ^ rem :=
                  mul_le_mul_of_nonneg_right hU_R (pow_nonneg hB_nn rem)
          have hSsplit : S = (S \ M) ∪ M := (Finset.sdiff_union_of_subset hMsub).symm
          have hSdisj : Disjoint (S \ M) M := Finset.sdiff_disjoint
          have hScard_eq : (S \ M).card + M.card = S.card := by
            rw [← Finset.card_union_of_disjoint hSdisj, ← hSsplit]
          have htot : ∑ i ∈ S, ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) ≤
              (((S.card : ℝ) - (M.card : ℝ) / 4) * (A2.card : ℝ)) * B ^ rem := by
            have hsum_split : ∑ i ∈ S, ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) =
                (∑ i ∈ S \ M, ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ)) +
                (∑ i ∈ M, ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ)) := by
              rw [← Finset.sum_union hSdisj, ← hSsplit]
            rw [hsum_split]
            have h1 : ∑ i ∈ S \ M, ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) ≤
                ((S \ M).card : ℝ) * ((A2.card : ℝ) * B ^ rem) := by
              calc _ ≤ ∑ _i ∈ S \ M, ((A2.card : ℝ) * B ^ rem) :=
                    Finset.sum_le_sum fun i hi => hinner_all i (Finset.mem_sdiff.mp hi).1
                _ = ((S \ M).card : ℝ) * ((A2.card : ℝ) * B ^ rem) := by simp
            have h2 : ∑ i ∈ M, ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) ≤
                (M.card : ℝ) * ((3 * (A2.card : ℝ) / 4) * B ^ rem) := by
              calc _ ≤ ∑ _i ∈ M, ((3 * (A2.card : ℝ) / 4) * B ^ rem) :=
                    Finset.sum_le_sum fun i hi => hinner_M i hi
                _ = (M.card : ℝ) * ((3 * (A2.card : ℝ) / 4) * B ^ rem) := by simp
            have hcardR : ((S \ M).card : ℝ) + (M.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hScard_eq
            have halg : ((S \ M).card : ℝ) * ((A2.card : ℝ) * B ^ rem) +
                (M.card : ℝ) * ((3 * (A2.card : ℝ) / 4) * B ^ rem) =
                (((S.card : ℝ) - (M.card : ℝ) / 4) * (A2.card : ℝ)) * B ^ rem := by
              rw [← hcardR]; ring
            linarith
          have hratio : ((S.card : ℝ) - (M.card : ℝ) / 4) / (S.card : ℝ) ≤ B := by
            dsimp only [B]
            have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
            have hSkR : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS_le_k
            have hMR : (w₀ : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hMge
            have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
            have hfrac : (w₀ : ℝ) / (4 * (k : ℝ)) ≤ (M.card : ℝ) / (4 * (S.card : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
            have heq : ((S.card : ℝ) - (M.card : ℝ) / 4) / (S.card : ℝ) =
                1 - (M.card : ℝ) / (4 * (S.card : ℝ)) := by field_simp [hSR.ne']
            linarith
          calc (1 / ((S.card : ℝ) * (A2.card : ℝ))) *
                ∑ i ∈ S, ∑ v ∈ A2, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ)
              ≤ (1 / ((S.card : ℝ) * (A2.card : ℝ))) *
                  ((((S.card : ℝ) - (M.card : ℝ) / 4) * (A2.card : ℝ)) * B ^ rem) :=
                mul_le_mul_of_nonneg_left htot (by positivity)
            _ = (((S.card : ℝ) - (M.card : ℝ) / 4) / (S.card : ℝ)) * B ^ rem := by
                have hA2ne : (A2.card : ℝ) ≠ 0 := by positivity
                have hSne : (S.card : ℝ) ≠ 0 := by positivity
                field_simp [hA2ne, hSne]
            _ ≤ B * B ^ rem := mul_le_mul_of_nonneg_right hratio (pow_nonneg hB_nn rem)
            _ = B ^ (rem + 1) := by rw [pow_succ']
        calc (1 / (A1.card : ℝ)) * ∑ w ∈ A1,
              (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
                ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ)
            ≤ (1 / (A1.card : ℝ)) * ∑ _w ∈ A1, B ^ (rem + 1) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_w) (by positivity)
          _ = B ^ (rem + 1) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              have hA1ne : (A1.card : ℝ) ≠ 0 := by positivity
              field_simp [hA1ne]

private theorem vcProbSurvive_neg_le {n k R w₀ : Nat} (G : SimpleGraphSpec n)
    (hsp : IsBISSparseGraph G R 1 4) (hn : 16 ≤ n) (hw₀n : w₀ ≤ n)
    (c : Clause (n + k * n)) :
    ∀ (rem : Nat) (D : Finset (Fin n)) (ρ : List (Fin k × Fin n)),
      8 * (D.card + rem) ≤ n → ρ.length + rem ≤ R → ρ.length + rem ≤ k →
      vcProbEvent G (fun D' σ => ¬ IsVCHit D' σ c ∧ w₀ ≤ (VCNegVerts c ∩ vcAvailVerts G D' σ).card)
        rem D ρ ≤ (1 - (w₀ : ℝ) / (n : ℝ)) ^ rem := by
  intro rem
  let B : ℝ := 1 - (w₀ : ℝ) / (n : ℝ)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have h1 : (w₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw₀n
    have h2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have : (w₀ : ℝ) / (n : ℝ) ≤ 1 := (div_le_one h2).mpr h1
    linarith
  have hzero : ∀ (r : Nat) (D' : Finset (Fin n)) (σ : List (Fin k × Fin n)),
      (IsVCHit D' σ c ∨ (VCNegVerts c ∩ vcAvailVerts G D' σ).card < w₀) →
      vcProbEvent G (fun D'' τ => ¬ IsVCHit D'' τ c ∧ w₀ ≤ (VCNegVerts c ∩ vcAvailVerts G D'' τ).card)
        r D' σ = 0 := by
    intro r
    induction r with
    | zero =>
        intro D' σ hbad
        dsimp only [vcProbEvent]
        split_ifs with h
        · exfalso; rcases hbad with h1 | h2; exact h.1 h1; omega
        · rfl
    | succ r ihr =>
        intro D' σ hbad
        dsimp only [vcProbEvent]
        have h1 : ∀ w ∈ vcAvailVerts G D' σ,
            (1 / (((Finset.univ \ restrDom σ).card : ℝ) * (((vcAvailVerts G D' σ).erase w).card : ℝ))) *
              ∑ i ∈ Finset.univ \ restrDom σ, ∑ v ∈ (vcAvailVerts G D' σ).erase w,
                vcProbEvent G _ r (insert w D') ((i, v) :: σ) = 0 := fun w _ => by
          rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v _ => ihr _ _ (by
            rcases hbad with (⟨u, hu, huH⟩ | ⟨p, hp, hpH⟩) | hlt
            · exact Or.inl (Or.inl ⟨u, Finset.mem_insert_of_mem hu, huH⟩)
            · exact Or.inl (Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpH⟩)
            · right
              have hsub : VCNegVerts c ∩ vcAvailVerts G (insert w D') ((i, v) :: σ) ⊆
                  VCNegVerts c ∩ vcAvailVerts G D' σ := by
                intro x hx
                obtain ⟨hxN, hxA⟩ := Finset.mem_inter.mp hx
                refine Finset.mem_inter.mpr ⟨hxN, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hm => ?_⟩⟩
                apply (Finset.mem_sdiff.mp hxA).2
                rcases Finset.mem_union.mp hm with hD' | hNbr
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hD')
                · refine Finset.mem_union_right _ (closedNbrs_mono G ?_ hNbr)
                  intro z hz
                  simp only [restrImg, List.map_cons, List.toFinset_cons, Finset.mem_insert]
                  exact Or.inr hz
              exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt), mul_zero]
        rw [Finset.sum_eq_zero h1, mul_zero]
  induction rem with
  | zero => intro D ρ _ _ _; dsimp only [vcProbEvent]; split_ifs <;> norm_num
  | succ rem ih =>
      intro D ρ hD hsum hk
      by_cases hbad : IsVCHit D ρ c ∨ (VCNegVerts c ∩ vcAvailVerts G D ρ).card < w₀
      · rw [hzero (rem + 1) D ρ hbad]; exact pow_nonneg hB_nn (rem + 1)
      · push Not at hbad
        obtain ⟨_, hKge⟩ := hbad
        dsimp only [vcProbEvent]
        let A1 := vcAvailVerts G D ρ
        let S := (Finset.univ : Finset (Fin k)) \ restrDom ρ
        let K := VCNegVerts c ∩ A1
        have hKsub : K ⊆ A1 := Finset.inter_subset_right
        have himg := restrImg_card_le ρ
        have hnbr := hsp (restrImg ρ) (by omega)
        have hA1_ge : 2 ≤ A1.card := by
          have hc : A1.card = n - (D ∪ closedNbrs G (restrImg ρ)).card := by
            dsimp only [A1, vcAvailVerts]
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hu := Finset.card_union_le D (closedNbrs G (restrImg ρ))
          omega
        have hA1_le_n : A1.card ≤ n := by
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ A1
        have hS_pos : 0 < S.card := by
          have hdom := restrDom_card_le ρ
          have hc : S.card = k - (restrDom ρ).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        let surv : Finset (Fin n) → List (Fin k × Fin n) → Prop :=
          fun D' σ => ¬ IsVCHit D' σ c ∧ w₀ ≤ (VCNegVerts c ∩ vcAvailVerts G D' σ).card
        have hper_w_all : ∀ w ∈ A1,
            (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
              ∑ i ∈ S, ∑ v ∈ A1.erase w,
                vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) ≤ B ^ rem := by
          intro w hw
          have hA2_pos : 0 < (A1.erase w).card := by rw [Finset.card_erase_of_mem hw]; omega
          calc (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
                ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ)
              ≤ (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
                  ∑ _i ∈ S, ∑ _v ∈ A1.erase w, B ^ rem :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ =>
                  ih (insert w D) ((i, v) :: ρ) (by have := Finset.card_insert_le w D; omega)
                    (by simp; omega) (by simp; omega)) (by positivity)
            _ = B ^ rem := by
                simp only [Finset.sum_const, nsmul_eq_mul]
                have hne : ((S.card : ℝ) * ((A1.erase w).card : ℝ)) ≠ 0 := by positivity
                field_simp [hne]
        have hper_w_K : ∀ w ∈ K,
            (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
              ∑ i ∈ S, ∑ v ∈ A1.erase w,
                vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) = 0 := by
          intro w hwK
          have hwNeg : w ∈ VCNegVerts c := (Finset.mem_inter.mp hwK).1
          have hhit : ∀ (i : Fin k) (v : Fin n), IsVCHit (insert w D) ((i, v) :: ρ) c := fun i v =>
            Or.inl ⟨w, Finset.mem_insert_self w D, (Finset.mem_filter.mp hwNeg).2⟩
          rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v _ =>
            hzero rem _ _ (Or.inl (hhit i v)), mul_zero]
        have hAsplit : A1 = (A1 \ K) ∪ K := (Finset.sdiff_union_of_subset hKsub).symm
        have hAdisj : Disjoint (A1 \ K) K := Finset.sdiff_disjoint
        have hAcard_eq : (A1 \ K).card + K.card = A1.card := by
          rw [← Finset.card_union_of_disjoint hAdisj, ← hAsplit]
        have hsum_ub : ∑ w ∈ A1, (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
            ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) ≤
            ((A1 \ K).card : ℝ) * B ^ rem := by
          have hsum_split :
              ∑ w ∈ A1, (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
                ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ) =
              (∑ w ∈ A1 \ K, (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
                ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ)) +
              (∑ w ∈ K, (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
                ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ)) := by
            rw [← Finset.sum_union hAdisj, ← hAsplit]
          rw [hsum_split, Finset.sum_eq_zero hper_w_K, add_zero]
          calc _ ≤ ∑ _w ∈ A1 \ K, B ^ rem :=
                Finset.sum_le_sum fun w hw => hper_w_all w (Finset.mem_sdiff.mp hw).1
            _ = ((A1 \ K).card : ℝ) * B ^ rem := by simp
        have hratio : ((A1 \ K).card : ℝ) / (A1.card : ℝ) ≤ B := by
          dsimp only [B]
          have hA1R : (0 : ℝ) < (A1.card : ℝ) := by exact_mod_cast (by omega : 0 < A1.card)
          have hA1n : (A1.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA1_le_n
          have hKR : (w₀ : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hKge
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hcardR : ((A1 \ K).card : ℝ) + (K.card : ℝ) = (A1.card : ℝ) := by exact_mod_cast hAcard_eq
          have hfrac : (w₀ : ℝ) / (n : ℝ) ≤ (K.card : ℝ) / (A1.card : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          have heq : ((A1 \ K).card : ℝ) / (A1.card : ℝ) = 1 - (K.card : ℝ) / (A1.card : ℝ) := by
            have : ((A1 \ K).card : ℝ) = (A1.card : ℝ) - (K.card : ℝ) := by linarith
            rw [this]; field_simp [hA1R.ne']
          linarith
        calc (1 / (A1.card : ℝ)) * ∑ w ∈ A1,
              (1 / ((S.card : ℝ) * ((A1.erase w).card : ℝ))) *
                ∑ i ∈ S, ∑ v ∈ A1.erase w, vcProbEvent G surv rem (insert w D) ((i, v) :: ρ)
            ≤ (1 / (A1.card : ℝ)) * (((A1 \ K).card : ℝ) * B ^ rem) :=
              mul_le_mul_of_nonneg_left hsum_ub (by positivity)
          _ = (((A1 \ K).card : ℝ) / (A1.card : ℝ)) * B ^ rem := by ring
          _ ≤ B * B ^ rem := mul_le_mul_of_nonneg_right hratio (pow_nonneg hB_nn rem)
          _ = B ^ (rem + 1) := by rw [pow_succ']

/-- **Unconditional BIS `vertexCoverCNF` Exponential `DAGRes` Lower Bound
(`bis_vertexCover_dagRes_exp_lb`):**
under the exact same sparse-graph invariants as `bis_indSet_dagRes_exp_lb`, every `DAGResProof` of
the explicit monotone edge-cover + cardinality encoding `vertexCoverCNF G (n - k)` (and every
`TreeResProof`) requires size `≥ 2 ^ (n / (268435456 * Δ ^ 2))`. -/
theorem bis_vertexCover_dagRes_exp_lb {n k Δ : Nat} (G : SimpleGraphSpec n)
    (hΔ : 1 ≤ Δ) (hn : 8192 * Δ ≤ n) (hedge : edgeCount G ≤ Δ * n)
    (hsp : IsBISSparseGraph G (n / (512 * Δ)) 1 4)
    (hk_lo : n / (512 * Δ) ≤ k) (hk_hi : k ≤ n) :
    (∀ π : DAGResProof (vertexCoverCNF G (n - k)), 2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
    (∀ t : TreeResProof (vertexCoverCNF G (n - k)), 2 ^ (n / (268435456 * Δ ^ 2)) ≤ t.tree.size) := by
  have hmain : ∀ π : DAGResProof (vertexCoverCNF G (n - k)),
      2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size := by
    intro π
    obtain ⟨π', hpeq⟩ := cast_vc_dagRes_size G (show n - (n - k) = k by omega) π
    suffices hlb : 2 ^ (n / (268435456 * Δ ^ 2)) ≤ π'.size by
      exact hpeq ▸ hlb
    set R : Nat := n / (512 * Δ)
    have hR_ge : 16 ≤ R := (Nat.le_div_iff_mul_le (by omega : 0 < 512 * Δ)).mpr (by linarith)
    set t : Nat := R / 2
    set R' : Nat := R / 2
    set w₀ : Nat := R' / 4
    have hR'4 : 4 ≤ R' := by omega
    have hk1 : 1 ≤ k := by omega
    have hn16 : 16 ≤ n := by omega
    have hw₀k : w₀ ≤ k := by omega
    have hw₀n : w₀ ≤ n := by omega
    have h8t : 8 * t ≤ n := by
      have h1 : 512 * Δ * R ≤ n := Nat.mul_div_le n (512 * Δ)
      have h2 : 8 * t ≤ 4 * R := by omega
      have h3 : 4 * R ≤ 512 * Δ * R := Nat.mul_le_mul_right R (by omega)
      omega
    let BadStep : DAGResStep (n + k * n) → Finset (Fin n) → List (Fin k × Fin n) → Prop :=
      fun st D ρ => ¬ IsVCHit D ρ st.clause ∧
        (w₀ ≤ (VCGoodPosSlots st.clause \ restrDom ρ).card ∨
         w₀ ≤ (VCNegVerts st.clause ∩ vcAvailVerts G D ρ).card)
    have hall_bad : ∀ D ρ, ValidPartialIS G ρ → Disjoint D (restrImg ρ) →
        D.card ≤ t → ρ.length = t → ∃ st ∈ π'.steps, BadStep st D ρ := by
      intro D ρ hρ hdisj hDcard hlen
      have hAv_large : n ≤ 2 * (vcAvailVerts G D ρ).card := by
        have himg := restrImg_card_le ρ
        have hnbr := hsp (restrImg ρ) (by omega)
        have hu := Finset.card_union_le D (closedNbrs G (restrImg ρ))
        have hc : (vcAvailVerts G D ρ).card = n - (D ∪ closedNbrs G (restrImg ρ)).card := by
          unfold vcAvailVerts
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨I₀, hI₀_sub, hI₀_ind, hI₀_card⟩ :=
        exists_indSet_in_large_subset_of_sparse G hΔ (by omega) hedge (vcAvailVerts G D ρ) hAv_large
      have hR'_le_I₀ : R' ≤ I₀.card := by
        have hdiv : n / (512 * Δ) ≤ n / (36 * Δ) := Nat.div_le_div_left (by omega) (by omega)
        omega
      obtain ⟨st, hst_mem, hnotHit, hwidth⟩ :=
        bis_vertexCover_bottleneck_of_restriction G D ρ hρ hdisj (by omega) hR'4 (by omega) hsp
          ⟨I₀, hI₀_sub, hI₀_ind, hR'_le_I₀⟩ π'
      refine ⟨st, hst_mem, hnotHit, ?_⟩
      rcases hwidth with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hone : vcProbEvent G (fun D ρ => ∃ st ∈ π'.steps, BadStep st D ρ) t ∅ [] = 1 :=
      vcProbEvent_eq_one_of_all G _ hsp hn16 t ∅ []
        ⟨List.nodup_nil, List.nodup_nil, (fun _ h => by cases h)⟩
        (Finset.disjoint_empty_left _) (by simp; omega) (by simp; omega) (by simp; omega)
        (fun D ρ hρ hdj hDc hlen => hall_bad D ρ hρ hdj (by simpa using hDc) (by simpa using hlen))
    have hsum_le := vcProbEvent_exists_list_le G π'.steps BadStep t ∅ []
    have hstep_ub : ∀ st ∈ π'.steps,
        vcProbEvent G (BadStep st) t ∅ [] ≤ 2 * (1 - (w₀ : ℝ) / (4 * (n : ℝ))) ^ t := by
      intro st _
      have hmono := vcProbEvent_mono G (BadStep st)
        (fun D ρ => (¬ IsVCHit D ρ st.clause ∧ w₀ ≤ (VCGoodPosSlots st.clause \ restrDom ρ).card) ∨
          (¬ IsVCHit D ρ st.clause ∧ w₀ ≤ (VCNegVerts st.clause ∩ vcAvailVerts G D ρ).card))
        (fun D ρ ⟨hn, h⟩ => h.elim (fun a => Or.inl ⟨hn, a⟩) (fun b => Or.inr ⟨hn, b⟩)) t ∅ []
      have hor := vcProbEvent_or_le G
        (fun D ρ => ¬ IsVCHit D ρ st.clause ∧ w₀ ≤ (VCGoodPosSlots st.clause \ restrDom ρ).card)
        (fun D ρ => ¬ IsVCHit D ρ st.clause ∧ w₀ ≤ (VCNegVerts st.clause ∩ vcAvailVerts G D ρ).card)
        t ∅ []
      have hpos := vcProbSurvive_pos_le G hsp hn16 hw₀k hk1 st.clause t ∅ []
        (by simp; omega) (by simp; omega) (by simp; omega)
      have hneg := vcProbSurvive_neg_le G hsp hn16 hw₀n st.clause t ∅ []
        (by simp; omega) (by simp; omega) (by simp; omega)
      have hbase_le1 : 1 - (w₀ : ℝ) / (4 * (k : ℝ)) ≤ 1 - (w₀ : ℝ) / (4 * (n : ℝ)) := by
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_hi
        have : (w₀ : ℝ) / (4 * (n : ℝ)) ≤ (w₀ : ℝ) / (4 * (k : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      have hbase_le2 : 1 - (w₀ : ℝ) / (n : ℝ) ≤ 1 - (w₀ : ℝ) / (4 * (n : ℝ)) := by
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have : (w₀ : ℝ) / (4 * (n : ℝ)) ≤ (w₀ : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      have hnn1 : 0 ≤ 1 - (w₀ : ℝ) / (4 * (k : ℝ)) := by
        have h1 : (w₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hw₀k
        have h2 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have : (w₀ : ℝ) / (4 * (k : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀] <;> linarith
        linarith
      have hnn2 : 0 ≤ 1 - (w₀ : ℝ) / (n : ℝ) := by
        have h1 : (w₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw₀n
        have h2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have : (w₀ : ℝ) / (n : ℝ) ≤ 1 := (div_le_one h2).mpr h1
        linarith
      have hp1 := le_trans hpos (pow_le_pow_left₀ hnn1 hbase_le1 t)
      have hp2 := le_trans hneg (pow_le_pow_left₀ hnn2 hbase_le2 t)
      linarith
    have hlist_ub : (π'.steps.map fun st => vcProbEvent G (BadStep st) t ∅ []).sum ≤
        (π'.size : ℝ) * (2 * (1 - (w₀ : ℝ) / (4 * (n : ℝ))) ^ t) := by
      have hgen : ∀ (L : List (DAGResStep (n + k * n))) (B : ℝ),
          (∀ st ∈ L, vcProbEvent G (BadStep st) t ∅ [] ≤ B) →
          (L.map fun st => vcProbEvent G (BadStep st) t ∅ []).sum ≤ (L.length : ℝ) * B := by
        intro L B hB
        induction L with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := hB x List.mem_cons_self
            have h2 := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
            linarith
      simpa [DAGResProof.size] using hgen π'.steps _ hstep_ub
    have hineq : (1 : ℝ) ≤ 2 * (π'.size : ℝ) * (1 - (w₀ : ℝ) / (2 * ((2 * n : Nat) : ℝ))) ^ t := by
      have heq : (2 : ℝ) * ((2 * n : Nat) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
      rw [heq]; linarith
    have hnat := nat_exp_lb_of_one_sub_pow_le (k := 2 * n) (by omega) (by omega) hineq
    have hexp_lb : n / (268435456 * Δ ^ 2) ≤ (t * w₀) / (2 * (2 * n)) - 1 := by
      by_cases hbig : 268435456 * Δ ^ 2 ≤ n
      · have hR_mul : n < (R + 1) * (512 * Δ) := by
          dsimp only [R]
          have h := Nat.lt_div_mul_add (a := n) (b := 512 * Δ) (by omega)
          linarith
        have hn_le_R : n ≤ 1024 * Δ * R := by
          have h1 : R + 1 ≤ 2 * R := by omega
          calc n ≤ (R + 1) * (512 * Δ) := hR_mul.le
            _ ≤ (2 * R) * (512 * Δ) := Nat.mul_le_mul_right _ h1
            _ = 1024 * Δ * R := by ring
        have htw : R ^ 2 ≤ 32 * (t * w₀) := by
          have h1 : 2 * R ≤ 5 * t := by omega
          have h2 : R ≤ 12 * w₀ := by omega
          have h3 : 2 * R ^ 2 ≤ 2 * (32 * (t * w₀)) := by
            calc 2 * R ^ 2 = (2 * R) * R := by ring
              _ ≤ (5 * t) * (12 * w₀) := Nat.mul_le_mul h1 h2
              _ = 60 * (t * w₀) := by ring
              _ ≤ 64 * (t * w₀) := Nat.mul_le_mul_right _ (by decide)
              _ = 2 * (32 * (t * w₀)) := by ring
          exact Nat.le_of_mul_le_mul_left h3 (by decide : 0 < 2)
        set q := n / (268435456 * Δ ^ 2)
        have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hbig)
        have hq_mul : q * (268435456 * Δ ^ 2) ≤ n := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le n (268435456 * Δ ^ 2)
        have h2q : (q + 1) * (134217728 * Δ ^ 2) ≤ n := by
          have : q + 1 ≤ 2 * q := by omega
          calc (q + 1) * (134217728 * Δ ^ 2)
              ≤ (2 * q) * (134217728 * Δ ^ 2) := Nat.mul_le_mul_right _ this
            _ = q * (268435456 * Δ ^ 2) := by ring
            _ ≤ n := hq_mul
        have hq_le : q + 1 ≤ (t * w₀) / (2 * (2 * n)) := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * (2 * n))]
          have hsc : (q + 1) * (2 * (2 * n)) * (32 * (1024 * Δ) ^ 2) ≤
              (t * w₀) * (32 * (1024 * Δ) ^ 2) := by
            calc (q + 1) * (2 * (2 * n)) * (32 * (1024 * Δ) ^ 2)
                = ((q + 1) * (134217728 * Δ ^ 2)) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n h2q
              _ ≤ (1024 * Δ * R) * (1024 * Δ * R) := Nat.mul_le_mul hn_le_R hn_le_R
              _ = R ^ 2 * (1024 * Δ) ^ 2 := by ring
              _ ≤ (32 * (t * w₀)) * (1024 * Δ) ^ 2 := Nat.mul_le_mul_right _ htw
              _ = (t * w₀) * (32 * (1024 * Δ) ^ 2) := by ring
          exact Nat.le_of_mul_le_mul_right hsc (by positivity)
        omega
      · have h0 : n / (268435456 * Δ ^ 2) = 0 := Nat.div_eq_of_lt (by omega)
        rw [h0]; exact Nat.zero_le _
    exact le_trans (Nat.pow_le_pow_right (by decide) hexp_lb) hnat
  refine ⟨hmain, fun t => ?_⟩
  obtain ⟨π, hsz, _⟩ := treeRes_embeds_in_dagRes t
  exact le_trans (hmain π) hsz

private theorem poly5_le_two_pow_of_ge (x : Nat) (hx : 32 ≤ x) : x ^ 5 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
      have hlin : 32 * (x + 1) ≤ 33 * x := by omega
      have h5 : (x + 1) ^ 5 ≤ 2 * x ^ 5 := by
        have hp : (32 * (x + 1)) ^ 5 ≤ (33 * x) ^ 5 := Nat.pow_le_pow_left hlin 5
        have h1 : 33554432 * (x + 1) ^ 5 ≤ 33554432 * (2 * x ^ 5) := by
          calc 33554432 * (x + 1) ^ 5 = (32 * (x + 1)) ^ 5 := by ring
            _ ≤ (33 * x) ^ 5 := hp
            _ = 39135393 * x ^ 5 := by ring
            _ ≤ 67108864 * x ^ 5 := Nat.mul_le_mul_right _ (by decide)
            _ = 33554432 * (2 * x ^ 5) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 33554432)
      calc (x + 1) ^ 5 ≤ 2 * x ^ 5 := h5
        _ ≤ 2 * 2 ^ x := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (x + 1) := by rw [Nat.pow_succ]; ring

private theorem exp_lb_of_pSimulates_poly4 {S T : CNFProofSystem} (hsim : PSimulates S T)
    (V : Nat → Nat) (F_fam : (n : Nat) → CNF (V n))
    {A B N₀ : Nat} (hB : 1 ≤ B)
    (hpoly : ∀ n : Nat, V n + cnfSize (F_fam n) + 2 ≤ A * (n + 2) ^ 4)
    (hexp : ∀ n : Nat, N₀ ≤ n → ∀ π' : S.Proof (F_fam n), 2 ^ (n / B) ≤ S.size π') :
    ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n → ∀ π : T.Proof (F_fam n), 2 ^ (n / C) ≤ T.size π := by
  obtain ⟨c, d, htr⟩ := hsim
  let K : Nat := max 1 d
  have hK1 : 1 ≤ K := le_max_left 1 d
  have hdK : d ≤ K := le_max_right 1 d
  let C₁ : Nat := 2 * B * K
  have hC₁ : 2 ≤ C₁ := by dsimp only [C₁]; nlinarith
  let M_a : Nat := (A + 1) * (2 * C₁) ^ 4
  let C : Nat := max (max N₀ C₁) (max (C₁ * (32 + M_a)) (2 * B * (c + K + 4)))
  have hC1 : 1 ≤ C := le_trans (by omega : 1 ≤ C₁) (le_trans (le_max_right N₀ C₁) (le_max_left _ _))
  refine ⟨C, hC1, fun n hn π => ?_⟩
  have hN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ C₁) (le_max_left _ _)) hn
  have hC₁_le_C : C₁ ≤ C := le_trans (le_max_right N₀ C₁) (le_max_left _ _)
  have hdiv_le : n / C ≤ n / C₁ := Nat.div_le_div_left hC₁_le_C (by omega)
  by_contra hlt
  have hsz_lt : T.size π < 2 ^ (n / C₁) :=
    lt_of_lt_of_le (Nat.lt_of_not_le hlt) (Nat.pow_le_pow_right (by decide) hdiv_le)
  set q : Nat := n / C₁
  have hq_ge : 32 + M_a ≤ q :=
    (Nat.le_div_iff_mul_le (by omega : 0 < C₁)).mpr (by
      have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      linarith)
  have hpoly_le : A * (n + 2) ^ 4 ≤ 2 ^ q := by
    have hn_le : n + 2 ≤ 2 * C₁ * q := by
      have h1 : n < (q + 1) * C₁ := by
        dsimp only [q]; have := Nat.lt_div_mul_add (a := n) (b := C₁) (by omega); linarith
      have h5 : n + 2 ≤ (q + 2) * C₁ := by
        have : (q + 1) * C₁ + C₁ = (q + 2) * C₁ := by ring
        omega
      have h7 : q + 2 ≤ 2 * q := by omega
      calc n + 2 ≤ (q + 2) * C₁ := h5
        _ ≤ (2 * q) * C₁ := Nat.mul_le_mul_right C₁ h7
        _ = 2 * C₁ * q := by ring
    have hq5 : q ^ 5 ≤ 2 ^ q := poly5_le_two_pow_of_ge q (by omega)
    calc A * (n + 2) ^ 4
        ≤ (A + 1) * (2 * C₁ * q) ^ 4 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hn_le 4)
      _ = M_a * q ^ 4 := by dsimp only [M_a]; ring
      _ ≤ q * q ^ 4 := Nat.mul_le_mul_right (q ^ 4) (by omega)
      _ = q ^ 5 := by ring
      _ ≤ 2 ^ q := hq5
  obtain ⟨π', hπ'_ub⟩ := htr π
  have hπ'_lb : 2 ^ (n / B) ≤ S.size π' := hexp n hN₀ π'
  have hbase_le : T.size π + cnfSize (F_fam n) + V n + 2 ≤ 2 ^ (q + 1) := by
    have h1 := hpoly n
    rw [Nat.pow_succ]; omega
  have hpow_le : (T.size π + cnfSize (F_fam n) + V n + 2) ^ d ≤ 2 ^ (K * (q + 1)) := by
    calc (T.size π + cnfSize (F_fam n) + V n + 2) ^ d
        ≤ (2 ^ (q + 1)) ^ d := Nat.pow_le_pow_left hbase_le d
      _ = 2 ^ ((q + 1) * d) := (Nat.pow_mul 2 (q + 1) d).symm
      _ ≤ 2 ^ (K * (q + 1)) := Nat.pow_le_pow_right (by decide) (by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_right (q + 1) hdK)
  have hKq_le : K * q ≤ n / (2 * B) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * B)]
    have h1 : q * C₁ ≤ n := Nat.div_mul_le_self n C₁
    have h2 : (K * q) * (2 * B) = q * C₁ := by dsimp only [C₁]; ring
    omega
  have hc_lt : c < 2 ^ c := Nat.lt_two_pow_self
  have hhalf_ge : c + K + 4 ≤ n / (2 * B) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * B)).mpr (by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      linarith)
  have hexp_lt : c + K * (q + 1) ≤ n / B := by
    have h2div : 2 * (n / (2 * B)) ≤ n / B := by
      have : 2 * B = B * 2 := Nat.mul_comm 2 B
      rw [this, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le (n / B) 2
    have hKq1 : K * (q + 1) = K * q + K := by ring
    omega
  have hupper : S.size π' < 2 ^ (n / B) := by
    calc S.size π'
        ≤ c * (T.size π + cnfSize (F_fam n) + V n + 2) ^ d := hπ'_ub
      _ ≤ c * 2 ^ (K * (q + 1)) := Nat.mul_le_mul_left c hpow_le
      _ < 2 ^ c * 2 ^ (K * (q + 1)) := Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (by decide))
      _ = 2 ^ (c + K * (q + 1)) := (Nat.pow_add 2 c (K * (q + 1))).symm
      _ ≤ 2 ^ (n / B) := Nat.pow_le_pow_right (by decide) hexp_lt
  omega

/-- **BIS Exponential `DAGRes`, `TreeRes`, & `CDCL + Restarts` Lower Bounds for Sparse Families
(`bis_sparse_family_exp_dagRes_and_cdcl_lb`):**
for any fixed `Δ ≥ 1`, threshold `n₀`, and graph/target family `(G_fam n, k_fam n)` satisfying
`edgeCount (G_fam n) ≤ Δ * n`, `IsBISSparseGraph (G_fam n) (n / (512 * Δ)) 1 4`, and
`n / (512 * Δ) ≤ k_fam n ≤ n` for all `n ≥ n₀`:
1. Every `DAGResProof` of `indSetCNF`, `indSetFuncCNF`, `vertexCoverDualCNF`, or `vertexCoverCNF`
   and every `TreeResProof` requires size `2 ^ Ω(n)`;
2. Every `CDCL + Restarts` refutation (`CDCLRefutation`) of `indSetCNF (G_fam n) (k_fam n)` and
   of `vertexCoverCNF (G_fam n) (n - k_fam n)` requires exponential size `2 ^ (n / C)`. -/
theorem bis_sparse_family_exp_dagRes_and_cdcl_lb {Δ n₀ : Nat} (hΔ : 1 ≤ Δ)
    (G_fam : (n : Nat) → SimpleGraphSpec n) (k_fam : (n : Nat) → Nat)
    (hedge : ∀ n : Nat, edgeCount (G_fam n) ≤ Δ * n)
    (hsparse : ∀ n : Nat, n₀ ≤ n → IsBISSparseGraph (G_fam n) (n / (512 * Δ)) 1 4)
    (hk_lo : ∀ n : Nat, n₀ ≤ n → n / (512 * Δ) ≤ k_fam n)
    (hk_hi : ∀ n : Nat, k_fam n ≤ n) :
    (∀ n : Nat, max n₀ (8192 * Δ) ≤ n →
      (∀ π : DAGResProof (indSetCNF (G_fam n) (k_fam n)),
        2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (vertexCoverDualCNF (G_fam n) (n - k_fam n)),
        2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (vertexCoverCNF (G_fam n) (n - k_fam n)),
        2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
      (∀ t : TreeResProof (indSetCNF (G_fam n) (k_fam n)),
        2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size)) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ∀ π : CDCLRefutation (indSetCNF (G_fam n) (k_fam n)), 2 ^ (n / C) ≤ π.size) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ∀ π : CDCLRefutation (vertexCoverCNF (G_fam n) (n - k_fam n)), 2 ^ (n / C) ≤ π.size) := by
  have hmain : ∀ n : Nat, max n₀ (8192 * Δ) ≤ n →
      (∀ π : DAGResProof (indSetCNF (G_fam n) (k_fam n)),
        2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (vertexCoverDualCNF (G_fam n) (n - k_fam n)),
        2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (vertexCoverCNF (G_fam n) (n - k_fam n)),
        2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
      (∀ t : TreeResProof (indSetCNF (G_fam n) (k_fam n)),
        2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size) := by
    intro n hn
    have h1 := bis_indSet_dagRes_exp_lb (G_fam n) hΔ (le_trans (le_max_right _ _) hn) (hedge n)
      (hsparse n (le_trans (le_max_left _ _) hn)) (hk_lo n (le_trans (le_max_left _ _) hn)) (hk_hi n)
    have h2 := bis_vertexCover_dagRes_exp_lb (G_fam n) hΔ (le_trans (le_max_right _ _) hn) (hedge n)
      (hsparse n (le_trans (le_max_left _ _) hn)) (hk_lo n (le_trans (le_max_left _ _) hn)) (hk_hi n)
    exact ⟨h1.2.1, h1.2.2.1, h2.1, h1.2.2.2⟩
  refine ⟨hmain, ?_, ?_⟩
  · refine exp_lb_of_pSimulates_poly4 cdcl_equiv_dagRes.2
      (fun n => k_fam n * n) (fun n => indSetCNF (G_fam n) (k_fam n))
      (A := 6) (B := 134217728 * Δ ^ 2) (N₀ := max n₀ (8192 * Δ))
      (Nat.mul_pos (by decide) (Nat.pow_pos hΔ)) ?_ (fun n hn π => (hmain n hn).1 π)
    intro n
    have hk := hk_hi n
    have hcs := cnfSize_indSetCNF_le (G_fam n) (k := k_fam n)
    have hkn : k_fam n * n ≤ (n + 2) ^ 2 := by nlinarith
    have hkn1 : k_fam n * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
    have hkk : k_fam n * k_fam n ≤ (n + 2) ^ 2 := by nlinarith
    have hnn : n * n ≤ (n + 2) ^ 2 := by nlinarith
    have h4 : 3 * k_fam n * k_fam n * n * n ≤ 3 * (n + 2) ^ 4 := by
      have : k_fam n * k_fam n * (n * n) ≤ (n + 2) ^ 2 * (n + 2) ^ 2 := Nat.mul_le_mul hkk hnn
      have hEq1 : 3 * k_fam n * k_fam n * n * n = 3 * (k_fam n * k_fam n * (n * n)) := by ring
      have hEq2 : 3 * ((n + 2) ^ 2 * (n + 2) ^ 2) = 3 * (n + 2) ^ 4 := by ring
      omega
    have hsq : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h2le : 2 ≤ (n + 2) ^ 4 := le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) 4)
    omega
  · refine exp_lb_of_pSimulates_poly4 cdcl_equiv_dagRes.2
      (fun n => n + (n - (n - k_fam n)) * n) (fun n => vertexCoverCNF (G_fam n) (n - k_fam n))
      (A := 3 * Δ + 10) (B := 268435456 * Δ ^ 2) (N₀ := max n₀ (8192 * Δ))
      (Nat.mul_pos (by decide) (Nat.pow_pos hΔ)) ?_ (fun n hn π => (hmain n hn).2.2.1 π)
    intro n
    have hcs := cnfSize_vertexCoverCNF_le (G_fam n) (s := n - k_fam n)
    have he := hedge n
    set m := n - (n - k_fam n)
    have hm : m ≤ n := Nat.sub_le n _
    have h1 : n + m * n ≤ (n + 2) ^ 4 := by
      have : n + m * n ≤ (n + 2) ^ 2 := by nlinarith
      exact le_trans this (Nat.pow_le_pow_right (by omega) (by decide))
    have h2 : 3 * edgeCount (G_fam n) ≤ 3 * Δ * (n + 2) ^ 4 := by
      have hA : edgeCount (G_fam n) ≤ Δ * (n + 2) ^ 4 :=
        le_trans he (Nat.mul_le_mul_left Δ (le_trans (by omega : n ≤ n + 2)
          (Nat.le_self_pow (by decide : 4 ≠ 0) (n + 2))))
      linarith
    have h3 : 3 * m * n ≤ 3 * (n + 2) ^ 4 := by
      have : m * n ≤ (n + 2) ^ 4 := le_trans (by nlinarith : m * n ≤ (n + 2) ^ 2)
        (Nat.pow_le_pow_right (by omega) (by decide))
      have hEq : 3 * m * n = 3 * (m * n) := by ring
      omega
    have h4 : m * (n + 1) ≤ (n + 2) ^ 4 :=
      le_trans (by nlinarith : m * (n + 1) ≤ (n + 2) ^ 2)
        (Nat.pow_le_pow_right (by omega) (by decide))
    have h5 : 3 * m * m * n ≤ 3 * (n + 2) ^ 4 := by
      have hmm : m * m ≤ (n + 2) ^ 2 := by nlinarith
      have hmn : m * m * n ≤ (n + 2) ^ 2 * (n + 2) ^ 2 :=
        Nat.mul_le_mul hmm (by nlinarith)
      have hEq1 : 3 * m * m * n = 3 * (m * m * n) := by ring
      have hEq2 : (n + 2) ^ 2 * (n + 2) ^ 2 = (n + 2) ^ 4 := by ring
      omega
    have h6 : 2 ≤ (n + 2) ^ 4 := le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) 4)
    have htot : (3 * Δ + 10) * (n + 2) ^ 4 = 3 * Δ * (n + 2) ^ 4 + 10 * (n + 2) ^ 4 := by ring
    dsimp only [m] at h1 h3 h4 h5
    linarith

end PNP.BISIndependentSetWidthAndSizeLB

