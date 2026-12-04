/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.PGroup
import PNP.Luks82PermutationGroupTowerCore
import PNP.Luks82BoundedDegreeColorIsoCore
import PNP.Luks82BoundedValenceGIInPTheorem
import PNP.GraphOrderingPrincipleCore
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.BISIndependentSetWidthAndSizeLB
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import PNP.ObliviousTMCircuitPF79Atlas
import PNP.OptimalProofSystems

/-!
# Grand Atlas: Luks (1982) Bounded-Valence Graph Isomorphism in Polynomial Time

Unifies the four-module Lean 4 formalization of Eugene M. Luks's group-theoretic polynomial-time
algorithm for bounded-valence Graph Isomorphism (*JCSS* 25(1):42–65, 1982,
`doi:10.1016/0022-0000(82)90009-5`; *FOCS 1980*, pp. 42–49, `doi:10.1109/sfcs.1980.24`) with the
repository's graph proof-complexity, circuit, self-reducibility, and barrier infrastructure:

1. **Sims Permutation-Group Tower & Luks `ColorIso` Engine (`Luks82TowerAndColorIsoPackage`):**
   - Pointwise-stabilizer chain `G = G^(0) ≥ G^(1) ≥ … ≥ G^(n) = {1}`, Sims Strong Generating
     Sets (`|SGS| ≤ n(n - 1)/2`), `O(n²)` sifting (`siftSGS`), polynomial generating-set filter
     (`simsFilter`), and Schreier's Lemma for bounded-index subgroups (`schreierGenerators`).
   - Coset structure of `Iso_G(x, y)`, Luks's orbit-chain and block-imprimitivity recurrences,
     complete closure theory of the composition-factor class `Γ_d`, unconditional `≤ |B|²` leaf
     bound for `2`-group `ColorIso`, and `≤ |B|^{c + 1}` leaf bound for general `Γ_d` groups
     under an explicit primitive-group order bound (`PrimitiveGammaDOrderBound`).

2. **Tutte–Luks Edge-Stabilizer Tower & Bounded-Valence `GI` (`Luks82BoundedValenceGIPackage`):**
   - Exact BFS-ball stabilizer tower `layerAut`, unconditional `Γ_{d - 1}` membership for every
     connected graph of maximum degree `≤ d` (`d ≥ 3`), and Tutte–Luks elementary abelian
     `2`-group layer kernels yielding `IsPGroup 2 (edgeAut G u v)` for all trivalent (`Δ ≤ 3`)
     graphs.
   - Two-stage BFS extension (`stageA` on `d`-tuples, `stageB` on intra-shell pairs), degree- and
     connectedness-preserving subdivision-bridge reduction `bridgeGraph`, flagship polynomial-call
     theorems for trivalent and general bounded-valence `GI`, and non-vacuity/sharpness witnesses
     (`K_4`, `Q_3`, non-isomorphic `K_{3, 3}` vs. `Prism_3`, and `K_5` proving `Δ ≤ 3` is exact).

3. **Graph Representation Bijection, Isomorphism Invariance, & Proof-Complexity Contrast
   (`Luks82GraphProofComplexityBridgePackage`):**
   - Exact round-trip bijection between Mathlib's `SimpleGraph (Fin n)` (with `[DecidableRel]`)
     and `PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n`, preserving maximum degree
     (`HasMaxDeg ↔ HasMaxDegree`) and connectedness (`GraphConnected ↔ SimpleGraph.Connected`).
   - Graph-isomorphism invariance of independent-set number `indNumber`, vertex-cover number
     `vertexCoverNumber`, `HasMaxDeg`, and local neighborhood sparsity `IsBISSparseGraph`.
   - Direct embedding of the repository's explicit degree-`≤ 22` connected vertex expander
     `explicitMGTGraph n` (`n ≥ 64`) into Luks's `Γ_{21}` tower (`explicitMGTGraph_edgeAut_in_gamma21`).
   - Structural contrast on bounded-degree graphs: Luks's polynomial-call `GI_d` algorithm vs.
     Beame–Impagliazzo–Sabharwal `2 ^ Ω(n)` `DAGRes` / `CDCL + Restarts` proof-complexity lower
     bounds on independent sets and vertex covers (`graph_independent_set_proof_complexity_grand_atlas`).

4. **Complexity-Class & Barrier Landscape Integration (`Luks82ComplexityBarrierBridgePackage`):**
   - Integrates Luks's polynomial-call bounded-valence `GI` framework with `InP → InPPoly` and
     witness-circuit Karp–Lipton collapse (`PNP.ConstructiveKarpLipton`), multitape-to-circuit
     simulation (`PNP.ObliviousTMCircuitPF79Atlas`), `P` closure under complement vs. Cook–Reckhow
     `coNP` (`PNP.OptimalProofSystems`), `QBF` self-reducibility vs. non-uniform oracle barriers
     (`PNP.SelfReduciblePSPACE`), and the choice-free constructive separation panorama
     (`PNP.GrandBarrierSynthesis`).

## Honest Scope & Boundaries

- **Cost Model:** Polynomial complexity is mechanized at the algorithmic group-operation and
  recursive-call level: `O(n²)` point evaluations per Sims sift, `≤ n(n - 1)/2` strong generators,
  `≤ |B|²` leaves for `2`-group `ColorIso`, and `≤ (3 n / 2) · (2 n + 2) · ((2 n + 2)^6 + (2 n + 2)^4)`
  total leaves for connected trivalent `GI` (and polynomial `(2 n + 2)^{d(c + 1)}` per layer for
  general `Δ ≤ d`). Bit-level compilation of Sims–Luks permutation arithmetic onto a single-tape
  `BinaryMachine` is not claimed here.
- **Trivalent (`Δ ≤ 3`) vs. General Bounded Valence (`Δ ≤ d`, `d ≥ 4`):**
  For `Δ ≤ 3`, the entire proof — including `IsPGroup 2 (edgeAut G u v)`, index-`2` block systems
  for transitive `2`-groups, and the `≤ |B|²` recursive-call bound — is 100% elementary with zero
  external hypotheses. For general `d ≥ 4`, `InGammaD (d - 1) (edgeAut G u v)` and the Stage-A/B
  `ColorIso` reductions are proved completely without extra assumptions, while the polynomial
  recursive-call bound `≤ |B|^{c + 1}` takes the Babai–Cameron–Pálfy (1982) primitive-group order
  bound (`PrimitiveGammaDOrderBound (d - 1) c`) as an explicit, named mathematical hypothesis.
- **General Graph Isomorphism:** Testing isomorphism of arbitrary unbounded-degree graphs in
  polynomial time remains open; Babai's quasipolynomial-time (`exp((log n)^{O(1)})`) algorithm
  (STOC 2016) builds directly on Luks's group-theoretic paradigm as a separate later milestone.

## References

- Eugene M. Luks (1982), *J. Comput. System Sci.* 25(1):42–65,
  `doi:10.1016/0022-0000(82)90009-5` (*FOCS 1980*, pp. 42–49, `doi:10.1109/sfcs.1980.24`).
- Charles C. Sims (1970), *Computational Problems in Abstract Algebra*, pp. 169–183.
- W. T. Tutte (1947), *Proc. Cambridge Philos. Soc.* 43(4):459–474.
- László Babai, Peter J. Cameron, and Péter P. Pálfy (1982), *J. London Math. Soc.* (2)
  26(3):401–406.
- László Babai (2016), *Proc. 48th ACM STOC*, pp. 684–697, `doi:10.1145/2897518.2897542`.
-/

set_option autoImplicit false

namespace PNP.BoundedValenceGILuks82Atlas

open scoped Classical
open PNP.Luks82PermutationGroupTowerCore
open PNP.Luks82BoundedDegreeColorIsoCore
open PNP.Luks82BoundedValenceGIInPTheorem
open PNP.GraphOrderingPrincipleCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.BISIndependentSetWidthAndSizeLB
open PNP.GraphIndependentSetProofComplexityAtlas

/-! ## Section 1: Exact Graph Bijection (`SimpleGraph ↔ SimpleGraphSpec`) & Isomorphism Invariance -/

/-- Convert a decidable Mathlib `SimpleGraph (Fin n)` into a `SimpleGraphSpec n`. -/
def simpleGraphToSpec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SimpleGraphSpec n where
  adj u v := decide (G.Adj u v)
  symm u v := Bool.eq_iff_iff.mpr (by simp [G.adj_comm])
  irrefl u := by simp

/-- Convert a `SimpleGraphSpec n` into a Mathlib `SimpleGraph (Fin n)`. -/
def specToSimpleGraph {n : ℕ} (S : SimpleGraphSpec n) : SimpleGraph (Fin n) where
  Adj u v := S.adj u v = true
  symm := ⟨fun u v h => by rw [S.symm v u]; exact h⟩
  loopless := ⟨fun u h => by rw [S.irrefl u] at h; exact Bool.false_ne_true h⟩

/-- Decidability of adjacency in `specToSimpleGraph S`. -/
instance {n : ℕ} (S : SimpleGraphSpec n) : DecidableRel (specToSimpleGraph S).Adj := fun u v =>
  inferInstanceAs (Decidable (S.adj u v = true))

/-- Round-trip identity `specToSimpleGraph (simpleGraphToSpec G) = G`. -/
theorem specToSimpleGraph_simpleGraphToSpec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    specToSimpleGraph (simpleGraphToSpec G) = G := by
  ext u v
  simp [specToSimpleGraph, simpleGraphToSpec]

/-- Round-trip identity `simpleGraphToSpec (specToSimpleGraph S) = S`. -/
theorem simpleGraphToSpec_specToSimpleGraph {n : ℕ} (S : SimpleGraphSpec n) :
    simpleGraphToSpec (specToSimpleGraph S) = S := by
  cases S with
  | mk adj symm irrefl =>
    dsimp only [simpleGraphToSpec, specToSimpleGraph]
    congr
    funext u v
    exact Bool.decide_eq_true

/-- Exact neighbor-count identity `(nbrs (simpleGraphToSpec G) u).length = (G.neighborFinset u).card`. -/
theorem nbrs_length_eq_neighborFinset_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) :
    (nbrs (simpleGraphToSpec G) u).length = (G.neighborFinset u).card := by
  have hnd : (nbrs (simpleGraphToSpec G) u).Nodup := nodup_nbrs (simpleGraphToSpec G) u
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp [mem_nbrs_iff, simpleGraphToSpec, G.mem_neighborFinset]

/-- Exact maximum-degree equivalence `HasMaxDeg (simpleGraphToSpec G) d ↔ HasMaxDegree G d`. -/
theorem hasMaxDeg_simpleGraphToSpec_iff {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    HasMaxDeg (simpleGraphToSpec G) d ↔ HasMaxDegree G d := by
  constructor
  · intro h u
    rw [← nbrs_length_eq_neighborFinset_card G u]
    exact h u
  · intro h u
    rw [nbrs_length_eq_neighborFinset_card G u]
    exact h u

/-- Exact maximum-degree equivalence on `SimpleGraphSpec n` via `specToSimpleGraph`. -/
theorem hasMaxDegree_specToSimpleGraph_iff {n d : ℕ} (S : SimpleGraphSpec n) :
    HasMaxDegree (specToSimpleGraph S) d ↔ HasMaxDeg S d := by
  have h := hasMaxDeg_simpleGraphToSpec_iff (d := d) (specToSimpleGraph S)
  rw [simpleGraphToSpec_specToSimpleGraph S] at h
  exact h.symm

/-- Exact connectivity equivalence `GraphConnected (simpleGraphToSpec G) ↔ G.Connected` (for `n ≥ 1`). -/
theorem graphConnected_simpleGraphToSpec_iff {n : ℕ} [Nonempty (Fin n)]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    GraphConnected (simpleGraphToSpec G) ↔ G.Connected := by
  constructor
  · intro hconn
    refine ⟨fun u v => ?_⟩
    have hreach := hconn u v
    induction hreach with
    | refl _ => exact SimpleGraph.Reachable.refl _
    | @step a b _ _ hadj _ ih =>
      have hGadj : G.Adj a b := by simpa [simpleGraphToSpec] using hadj
      exact hGadj.reachable.trans ih
  · intro hconn u v
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact GraphReachIn.refl rfl
    | cons hadj _ ih =>
      exact GraphReachIn.step rfl (by simpa [simpleGraphToSpec] using hadj) ih

/-- Exact connectivity equivalence on `SimpleGraphSpec n` via `specToSimpleGraph` (for `n ≥ 1`). -/
theorem connected_specToSimpleGraph_iff {n : ℕ} [Nonempty (Fin n)] (S : SimpleGraphSpec n) :
    (specToSimpleGraph S).Connected ↔ GraphConnected S := by
  have h := graphConnected_simpleGraphToSpec_iff (specToSimpleGraph S)
  rw [simpleGraphToSpec_specToSimpleGraph S] at h
  exact h.symm

/-- Graph isomorphism preserves `HasMaxDegree`. -/
theorem iso_preserves_hasMaxDegree {n d : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    HasMaxDegree G d ↔ HasMaxDegree H d := by
  have hcard : ∀ u : Fin n, (H.neighborFinset (φ u)).card = (G.neighborFinset u).card := by
    intro u
    have himg : (G.neighborFinset u).image φ = H.neighborFinset (φ u) := by
      ext y
      simp only [Finset.mem_image, G.mem_neighborFinset, H.mem_neighborFinset]
      constructor
      · rintro ⟨x, hux, rfl⟩; exact φ.map_rel_iff.mpr hux
      · intro hy; exact ⟨φ.symm y, φ.map_rel_iff.mp (by simpa using hy), φ.apply_symm_apply y⟩
    rw [← himg, Finset.card_image_of_injective _ φ.injective]
  constructor
  · intro hG v
    have hv := hcard (φ.symm v)
    rw [φ.apply_symm_apply] at hv
    rw [hv]; exact hG (φ.symm v)
  · intro hH u
    rw [← hcard u]; exact hH (φ u)

/-- Graph isomorphism preserves independent sets (`IsIndSet`) via image `S.image φ`. -/
theorem iso_preserves_isIndSet {n : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (S : Finset (Fin n)) :
    IsIndSet (simpleGraphToSpec H) (S.image φ) ↔ IsIndSet (simpleGraphToSpec G) S := by
  constructor
  · intro hH u hu v hv
    have h1 := hH (φ u) (Finset.mem_image_of_mem φ hu) (φ v) (Finset.mem_image_of_mem φ hv)
    simpa [simpleGraphToSpec, φ.map_rel_iff] using h1
  · intro hG x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have h1 := hG u hu v hv
    simpa [simpleGraphToSpec, φ.map_rel_iff] using h1

/-- Graph isomorphism preserves existence of a `k`-element independent set (`HasIndSet`). -/
theorem iso_preserves_hasIndSet {n k : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    HasIndSet (simpleGraphToSpec G) k ↔ HasIndSet (simpleGraphToSpec H) k := by
  constructor
  · rintro ⟨S, hcard, hind⟩
    refine ⟨S.image φ, ?_, (iso_preserves_isIndSet φ S).mpr hind⟩
    rw [Finset.card_image_of_injective _ φ.injective, hcard]
  · rintro ⟨T, hcard, hind⟩
    refine ⟨T.image φ.symm, ?_, (iso_preserves_isIndSet φ.symm T).mpr hind⟩
    rw [Finset.card_image_of_injective _ φ.symm.injective, hcard]

/-- Graph isomorphism preserves the independence number `indNumber` exactly. -/
theorem iso_preserves_indNumber {n : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    indNumber (simpleGraphToSpec G) = indNumber (simpleGraphToSpec H) := by
  apply Nat.le_antisymm
  · have hG : HasIndSet (simpleGraphToSpec G) (indNumber (simpleGraphToSpec G)) :=
      (hasIndSet_iff_le_indNumber _).mpr le_rfl
    exact (hasIndSet_iff_le_indNumber _).mp ((iso_preserves_hasIndSet φ).mp hG)
  · have hH : HasIndSet (simpleGraphToSpec H) (indNumber (simpleGraphToSpec H)) :=
      (hasIndSet_iff_le_indNumber _).mpr le_rfl
    exact (hasIndSet_iff_le_indNumber _).mp ((iso_preserves_hasIndSet φ).mpr hH)

/-- Graph isomorphism preserves the minimum vertex-cover number `vertexCoverNumber` exactly. -/
theorem iso_preserves_vertexCoverNumber {n : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    vertexCoverNumber (simpleGraphToSpec G) = vertexCoverNumber (simpleGraphToSpec H) := by
  have h1 := indNumber_add_vertexCoverNumber (simpleGraphToSpec G)
  have h2 := indNumber_add_vertexCoverNumber (simpleGraphToSpec H)
  have hind := iso_preserves_indNumber φ
  omega

/-- Graph isomorphism preserves local BIS neighborhood sparsity (`IsBISSparseGraph`). -/
theorem iso_preserves_isBISSparseGraph {n r a b : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    IsBISSparseGraph (simpleGraphToSpec G) r a b ↔
      IsBISSparseGraph (simpleGraphToSpec H) r a b := by
  have hclosed : ∀ (ψ : G ≃g H) (I : Finset (Fin n)),
      closedNbrs (simpleGraphToSpec H) (I.image ψ) =
        (closedNbrs (simpleGraphToSpec G) I).image ψ := by
    intro ψ I
    ext y
    simp only [Finset.mem_image, mem_closedNbrs_iff, simpleGraphToSpec, decide_eq_true_eq]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨w, ⟨u, hu, rfl⟩, hadj⟩)
      · exact ⟨u, Or.inl hu, rfl⟩
      · refine ⟨ψ.symm y, Or.inr ⟨u, hu, ?_⟩, ψ.apply_symm_apply y⟩
        exact ψ.map_rel_iff.mp (by simpa using hadj)
    · rintro ⟨x, hx | ⟨u, hu, hadj⟩, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨ψ u, ⟨u, hu, rfl⟩, ψ.map_rel_iff.mpr hadj⟩
  constructor
  · intro hG J hJr
    let I := J.image φ.symm
    have hIcard : I.card ≤ r := by
      simpa [I, Finset.card_image_of_injective _ φ.symm.injective] using hJr
    have hJeq : I.image φ = J := by
      ext y
      simp only [I, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hy; exact ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩
    have hc : (closedNbrs (simpleGraphToSpec H) J).card =
        (closedNbrs (simpleGraphToSpec G) I).card := by
      rw [← hJeq, hclosed φ I, Finset.card_image_of_injective _ φ.injective]
    rw [hc]
    exact hG I hIcard
  · intro hH I hIr
    let J := I.image φ
    have hJcard : J.card ≤ r := by
      simpa [J, Finset.card_image_of_injective _ φ.injective] using hIr
    have hc : (closedNbrs (simpleGraphToSpec G) I).card =
        (closedNbrs (simpleGraphToSpec H) J).card := by
      rw [hclosed φ I, Finset.card_image_of_injective _ φ.injective]
    rw [hc]
    exact hH J hJcard

/-- **Live Expander Bridge (`explicitMGTGraph_edgeAut_in_gamma21`):**
For every `n ≥ 64`, the repository's explicit connected degree-`≤ 22` vertex expander
`explicitMGTGraph n` (`PNP.GraphOrderingPrincipleCore`) converts via `specToSimpleGraph` into a
connected graph of maximum degree `≤ 22` whose edge automorphism group around edge `{0, 1}` lies
unconditionally in Luks's composition-factor class `Γ_{21}` (`InGammaD 21`). -/
theorem explicitMGTGraph_edgeAut_in_gamma21 (n : ℕ) (hn : 64 ≤ n) :
    let G := specToSimpleGraph (explicitMGTGraph n)
    let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    HasMaxDegree G 22 ∧
    G.Connected ∧
    G.Adj u v ∧
    IsGraphVertexExpander (explicitMGTGraph n) 31 ∧
    InGammaD 21 (edgeAut G u v) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G := specToSimpleGraph (explicitMGTGraph n)
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have hdeg : HasMaxDegree G 22 :=
    (hasMaxDegree_specToSimpleGraph_iff (explicitMGTGraph n)).mpr (explicitMGTGraph_deg_le_22 n hn)
  have hconn : G.Connected :=
    (connected_specToSimpleGraph_iff (explicitMGTGraph n)).mpr
      (explicitMGTGraph_connected n (by omega))
  have huv : G.Adj u v := by
    change (explicitMGTGraph n).adj u v = true
    dsimp only [explicitMGTGraph, cycleAdj, u, v]
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    simp [hne, hmod]
  have hexp : IsGraphVertexExpander (explicitMGTGraph n) 31 :=
    explicitMGTGraph_vertexExpander n hn
  have hgam : InGammaD 21 (edgeAut G u v) :=
    luks82_bounded_valence_aut_edge_in_gammaD (d := 22) (by omega) G hconn huv hdeg
  exact ⟨hdeg, hconn, huv, hexp, hgam⟩

/-! ## Section 2: Bundled Theorem Packages & Grand Atlas -/

/-- Bundled package for Module 1 (`Luks82PermutationGroupTowerCore`) and Module 2
(`Luks82BoundedDegreeColorIsoCore`): Sims SGS, sifting, Schreier's Lemma, Luks `ColorIso`
recurrences, `Γ_d` closure, and unconditional `2`-group / parametric `Γ_d` polynomial call bounds. -/
structure Luks82TowerAndColorIsoPackage : Prop where
  -- Sims SGS existence with `≤ n(n - 1)/2` generators and exact subgroup generation.
  sims_sgs_poly :
    ∀ {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))),
      ∃ S : Finset (Equiv.Perm (Fin n)),
        S.card ≤ n * (n - 1) / 2 ∧ Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = G
  -- Exact sifting membership decision in `≤ n²` point evaluations.
  sift_exact_and_poly :
    ∀ {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} (T : StrongGeneratingTable G)
      (g : Equiv.Perm (Fin n)),
      (siftSGS T g = true ↔ g ∈ G) ∧ siftSGSPointEvals T g ≤ n ^ 2
  -- Schreier's Lemma polynomial generator bound for bounded-index subgroups.
  schreier_sims_poly :
    ∀ {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (H : Subgroup G)
      (S : Finset G) (_hS : Subgroup.closure (S : Set G) = ⊤) (T : RightCosetTransversal H),
      (schreierGenerators T S).card ≤ H.index * S.card ∧
      Subgroup.closure (schreierGenerators T S : Set G) = H
  -- Coset structure of `ColorIso`: either empty or a right coset of `colorAut`.
  colorIso_coset_structure :
    ∀ {n : ℕ} {C : Type} (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Fin n))
      (hB : IsDomainInvariant G B) (x y : Fin n → C),
      colorIsoOn G B x y = ∅ ∨
        ∃ σ ∈ colorIsoOn G B x y,
          colorIsoOn G B x y = {g | ∃ h ∈ colorAut G B hB x, g = h * σ}
  -- Equivalence `Γ_2 ↔ finite 2-group`.
  gamma_two_iff_two_group :
    ∀ {G : Type} [Group G] [Finite G], InGammaD 2 G ↔ IsPGroup 2 G
  -- Unconditional `O(|B|²)` recursive-call theorem for `2`-group `ColorIso`.
  two_group_colorIso_poly :
    ∀ {n : ℕ} {C : Type} (x y : Fin n → C) (G : Subgroup (Equiv.Perm (Fin n)))
      (τ : Equiv.Perm (Fin n)) (B : Finset (Fin n)),
      IsDomainInvariant G B → B.Nonempty → IsPGroup 2 G →
      ∃ t : LuksColorIsoTree x y G τ B,
        cosetOfOption t.eval = colorIsoCoset G τ B x y ∧
        t.leafCount ≤ B.card ^ 2 ∧ t.nodeCount ≤ 3 * B.card ^ 2 - 2 * B.card
  -- General `Γ_d` polynomial-call theorem under `PrimitiveGammaDOrderBound d c`.
  gammaD_colorIso_poly :
    ∀ {d c n : ℕ} {C : Type} (_hc : 1 ≤ c) (_hBCP : PrimitiveGammaDOrderBound d c)
      (x y : Fin n → C) (G : Subgroup (Equiv.Perm (Fin n)))
      (τ : Equiv.Perm (Fin n)) (B : Finset (Fin n)),
      IsDomainInvariant G B → B.Nonempty → InGammaD d G →
      ∃ t : LuksColorIsoTree x y G τ B,
        cosetOfOption t.eval = colorIsoCoset G τ B x y ∧
        t.leafCount ≤ B.card ^ (c + 1) ∧
        t.nodeCount ≤ 3 * B.card ^ (c + 1) - 2 * B.card

/-- Bundled package for Module 3 (`Luks82BoundedValenceGIInPTheorem`): Tutte–Luks trivalent
`2`-group theorem, general `Γ_{d - 1}` tower, bridge reduction, flagship trivalent & bounded-degree
`GI` theorems, and concrete witnesses `K_4`, `Q_3`, `K_{3, 3}` vs. `Prism_3`, and `K_5` sharpness. -/
structure Luks82BoundedValenceGIPackage : Prop where
  -- Tutte–Luks unconditional `2`-group edge stabilizer for connected trivalent graphs.
  trivalent_edgeAut_two_group :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u v : Fin n},
      G.Connected → G.Adj u v → HasMaxDegree G 3 →
      IsPGroup 2 (edgeAut G u v) ∧ ∀ r : ℕ, ∀ g : (restrictLayer G u v r).ker, g * g = 1
  -- Unconditional `Γ_{d - 1}` edge stabilizer for every connected max-degree-`d` graph (`d ≥ 3`).
  bounded_valence_edgeAut_gammaD :
    ∀ {n d : ℕ}, 3 ≤ d → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u v : Fin n},
      G.Connected → G.Adj u v → HasMaxDegree G d →
      InGammaD (d - 1) (edgeAut G u v)
  -- Exact subdivision-bridge swap ↔ isomorphism equivalence.
  bridge_swap_iff_iso :
    ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) {u v u' v' : Fin n},
      G.Connected → G.Adj u v → H.Adj u' v' →
      ((∃ g ∈ edgeAut (bridgeGraph G H u v u' v') (bridgeSG n) (bridgeSH n),
          g (bridgeSG n) = bridgeSH n) ↔
        ∃ φ : G ≃g H, (φ u = u' ∧ φ v = v') ∨ (φ u = v' ∧ φ v = u'))
  -- Flagship unconditional polynomial-call theorem for connected trivalent `GI`.
  trivalent_gi_poly :
    ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
      {u v : Fin n}, G.Connected → H.Connected → G.Adj u v →
      HasMaxDegree G 3 → HasMaxDegree H 3 →
      H.edgeFinset.card ≤ 3 * n / 2 ∧
      (Nonempty (G ≃g H) ↔
        ∃ e' ∈ H.edgeFinset, ∃ u' v' : Fin n, e' = s(u', v') ∧
          ∃ g ∈ edgeAut (bridgeGraph G H u v u' v') (bridgeSG n) (bridgeSH n),
            g (bridgeSG n) = bridgeSH n) ∧
      (∀ e' ∈ H.edgeFinset, ∀ u' v' : Fin n, e' = s(u', v') →
        let B := bridgeGraph G H u v u' v'
        IsPGroup 2 (edgeAut B (bridgeSG n) (bridgeSH n)) ∧
        bfsBall B (bridgeSG n) (bridgeSH n) (2 * n + 2) = Finset.univ ∧
        ∃ layerLeaves : Fin (2 * n + 2) → ℕ,
          (∀ r : Fin (2 * n + 2), layerLeaves r ≤ (2 * n + 2) ^ 6 + (2 * n + 2) ^ 4) ∧
          (∑ r : Fin (2 * n + 2), layerLeaves r) ≤
            (2 * n + 2) * ((2 * n + 2) ^ 6 + (2 * n + 2) ^ 4))
  -- Concrete non-vacuity witnesses (`K_4`, `Q_3`, `K_{3, 3}` vs `Prism_3`) and `K_5` sharpness.
  concrete_witnesses :
    (Nat.card (edgeAut (SimpleGraph.completeGraph (Fin 4)) 0 1) = 4 ∧
      Nat.card (graphAut (SimpleGraph.completeGraph (Fin 4))) = 24) ∧
    (Nat.card (edgeAut cubeGraphQ3 0 1) = 4 ∧ Nat.card (graphAut cubeGraphQ3) = 48) ∧
    (IsEmpty (k33Graph ≃g triPrismGraph) ∧
      IsPGroup 2 (edgeAut k33Graph 0 3) ∧ IsPGroup 2 (edgeAut triPrismGraph 0 3)) ∧
    (Nat.card (edgeAut (SimpleGraph.completeGraph (Fin 5)) 0 1) = 12 ∧
      ¬ IsPGroup 2 (edgeAut (SimpleGraph.completeGraph (Fin 5)) 0 1) ∧
      InGammaD 3 (edgeAut (SimpleGraph.completeGraph (Fin 5)) 0 1))

/-- Bundled bridge connecting Luks's bounded-valence `GI` framework with the live
`SimpleGraphSpec` / independent-set / vertex-cover / BIS Resolution & `CDCL` proof-complexity
atlas (`PNP.GraphOrderingPrincipleCore`, `PNP.IndependentSetAndVertexCoverCNFCore`,
`PNP.BISIndependentSetWidthAndSizeLB`, `PNP.GraphIndependentSetProofComplexityAtlas`). -/
structure Luks82GraphProofComplexityBridgePackage : Prop where
  -- Exact `SimpleGraph ↔ SimpleGraphSpec` degree preservation.
  maxDeg_bijection :
    ∀ {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasMaxDeg (simpleGraphToSpec G) d ↔ HasMaxDegree G d
  -- Graph-isomorphism invariance of `indNumber`, `vertexCoverNumber`, and `IsBISSparseGraph`.
  iso_invariance :
    ∀ {n r a b : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj],
      (G ≃g H) →
      indNumber (simpleGraphToSpec G) = indNumber (simpleGraphToSpec H) ∧
      vertexCoverNumber (simpleGraphToSpec G) = vertexCoverNumber (simpleGraphToSpec H) ∧
      (IsBISSparseGraph (simpleGraphToSpec G) r a b ↔
        IsBISSparseGraph (simpleGraphToSpec H) r a b)
  -- Live bounded-degree expander `explicitMGTGraph n` (`n ≥ 64`) lies in Luks's `Γ_{21}` tower.
  explicit_expander_in_gamma21 :
    ∀ (n : ℕ) (hn : 64 ≤ n),
      InGammaD 21 (edgeAut (specToSimpleGraph (explicitMGTGraph n)) ⟨0, by omega⟩ ⟨1, by omega⟩)
  -- Bounded-degree graphs automatically satisfy BIS sparsity and inherit the full BIS atlas.
  bounded_deg_bis_sparse :
    ∀ {n r D a b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasMaxDegree G D → b * (D + 1) * r ≤ a * n →
      IsBISSparseGraph (simpleGraphToSpec G) r a b
  -- Full live Graph Independent-Set & Vertex-Cover Proof-Complexity Grand Atlas (`2^Ω(n)` LBs).
  bis_grand_atlas : GraphIndependentSetProofComplexityAtlasPackage

/-- Bundled bridge situating Luks (1982) inside the repository's circuit, complement-closure,
self-reducibility, and grand barrier infrastructure (`PNP.ConstructiveKarpLipton`,
`PNP.ObliviousTMCircuitPF79Atlas`, `PNP.OptimalProofSystems`, `PNP.SelfReduciblePSPACE`,
`PNP.GrandBarrierSynthesis`). -/
structure Luks82ComplexityBarrierBridgePackage : Prop where
  -- Uniform `P` embeds into `P/poly`, and `SAT ∈ P/poly` triggers constructive Karp–Lipton collapse.
  karp_lipton_bridge :
    (∀ L : PNP.ConstructiveKarpLipton.Word → Bool,
      PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : ℕ, ∀ (n₁ n₂ : ℕ) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : ℕ) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.ConstructiveKarpLipton.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (PNP.ConstructiveKarpLipton.wordAssignment
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu))) = true)
  -- Uniform `P` is closed under complement (`InP (¬L) ↔ InP L`, `coSatWord ↔ satWord`).
  complement_closure_bridge :
    (∀ L : PNP.SATCertificate.Word → Bool,
      PNP.SATCertificate.InP (fun x => !L x) ↔ PNP.SATCertificate.InP L) ∧
    (PNP.SATCertificate.InP PNP.OptimalProofSystems.coSatWord ↔
      PNP.SATCertificate.InP PNP.SATCertificate.satWord)
  -- Pippenger–Fischer oblivious multitape-TM to `P/poly` circuit bridge (`T(n) log T(n)`).
  pf79_circuit_bridge :
    ∀ {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : PNP.PippengerFischerObliviousTMCore.MultiTapeTM k Q Γ) (T : ℕ → ℕ)
      (L : PNP.OracleCircuit.Word → Bool) (c e : ℕ),
      (∀ n, T n ≤ c * (n + 1) ^ e) →
      (∀ x, L x = M.accepts x (T x.length)) →
      PNP.ConstructiveKarpLipton.InPPoly L
  -- `QBF` collapsing-oracle non-uniformity vs. Luks's uniform stabilizer-chain self-reduction.
  qbf_self_reducible_bridge :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF
  -- Unconditional choice-free constructive separations (`¬InPPoly diagonalHardLang`, `Σ₃^p`, `Σ₂^p`).
  grand_barrier_choice_free_core :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ c k : ℕ,
      PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
      ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))

/-- **Master Atlas Package (`Luks82BoundedValenceGIAtlasPackage`):** unites all four packages
into a single kernel-checked structure. -/
structure Luks82BoundedValenceGIAtlasPackage : Prop where
  -- Sims SGS / Schreier–Sims tower and Luks `ColorIso` divide-and-conquer engine.
  towerAndColorIso : Luks82TowerAndColorIsoPackage
  -- Tutte–Luks `2`-group & `Γ_{d - 1}` bounded-valence `GI` theorems and witnesses.
  boundedValenceGI : Luks82BoundedValenceGIPackage
  -- Exact `SimpleGraph ↔ SimpleGraphSpec` bijection, expander bridge, and BIS contrast.
  graphProofComplexityBridge : Luks82GraphProofComplexityBridgePackage
  -- Circuit, complement-closure, self-reducibility, and grand barrier integration.
  complexityBarrierBridge : Luks82ComplexityBarrierBridgePackage

/-- Constructive instantiation of `Luks82TowerAndColorIsoPackage`. -/
theorem luks82_tower_and_colorIso_package : Luks82TowerAndColorIsoPackage where
  sims_sgs_poly := fun {_} G => by
    obtain ⟨S, hcard, hcl, _⟩ := exists_sims_sgs_card_le G
    exact ⟨S, hcard, hcl⟩
  sift_exact_and_poly := fun {_ _} T g => ⟨siftSGS_mem_iff T g, siftSGSPointEvals_le T g⟩
  schreier_sims_poly := fun {_} _ _ S hS T =>
    ⟨schreier_generators_card_le T S, schreier_generators_generate_stab T hS⟩
  colorIso_coset_structure := fun {_ _} _ _ hB x y => colorIso_is_coset hB x y
  gamma_two_iff_two_group := fun {_ _ _} => inGammaD_two_iff_isTwoGroup
  two_group_colorIso_poly := fun {_ _} x y G τ B hB hne h2 =>
    luks82_two_group_colorIso_poly x y G τ B hB hne h2
  gammaD_colorIso_poly := fun {_ _ _ _} hc hBCP x y G τ B hB hne hG =>
    luks82_gammaD_colorIso_poly hc hBCP x y G τ B hB hne hG

/-- Constructive instantiation of `Luks82BoundedValenceGIPackage`. -/
theorem luks82_bounded_valence_gi_package : Luks82BoundedValenceGIPackage where
  trivalent_edgeAut_two_group := fun {_} G _ {_ _} hconn huv hdeg =>
    ⟨(luks82_trivalent_aut_edge_is_two_group G hconn huv hdeg).1,
     fun r g => trivalent_restrictLayer_ker_sq_eq_one G huv hdeg r g⟩
  bounded_valence_edgeAut_gammaD := fun {_ _} hd G _ {_ _} hconn huv hdeg =>
    luks82_bounded_valence_aut_edge_in_gammaD hd G hconn huv hdeg
  bridge_swap_iff_iso := fun {_} G H {_ _ _ _} hG huv huv' =>
    bridgeGraph_swap_iff_iso_sending_edge G H hG huv huv'
  trivalent_gi_poly := fun {_} G H _ _ {_ _} hG hH huv hGd hHd =>
    luks82_trivalent_gi_in_poly_calls G H hG hH huv hGd hHd
  concrete_witnesses :=
    ⟨⟨witness_K4_trivalent.2.2.2.1, witness_K4_trivalent.2.2.2.2.1⟩,
     ⟨witness_Q3_cube_trivalent.2.2.2.1, witness_Q3_cube_trivalent.2.2.2.2.1⟩,
     ⟨witness_K33_vs_triPrism.2.2.2.2.2.2.1,
      witness_K33_vs_triPrism.2.2.2.2.2.2.2.1,
      witness_K33_vs_triPrism.2.2.2.2.2.2.2.2⟩,
     ⟨witness_K5_degree_four_sharpness.2.2.2.1,
      witness_K5_degree_four_sharpness.2.2.2.2.1,
      witness_K5_degree_four_sharpness.2.2.2.2.2⟩⟩

/-- Constructive instantiation of `Luks82GraphProofComplexityBridgePackage`. -/
theorem luks82_graph_proof_complexity_bridge_package : Luks82GraphProofComplexityBridgePackage where
  maxDeg_bijection := fun {_ _} G _ => hasMaxDeg_simpleGraphToSpec_iff G
  iso_invariance := fun {_ _ _ _ _ _} _ _ φ =>
    ⟨iso_preserves_indNumber φ,
     iso_preserves_vertexCoverNumber φ,
     iso_preserves_isBISSparseGraph φ⟩
  explicit_expander_in_gamma21 := fun n hn => (explicitMGTGraph_edgeAut_in_gamma21 n hn).2.2.2.2
  bounded_deg_bis_sparse := fun {_ _ _ _ _} G _ hdeg hcap =>
    hasMaxDeg_implies_bisSparse ((hasMaxDeg_simpleGraphToSpec_iff G).mpr hdeg) hcap
  bis_grand_atlas := graph_independent_set_proof_complexity_grand_atlas

/-- Constructive instantiation of `Luks82ComplexityBarrierBridgePackage`. -/
theorem luks82_complexity_barrier_bridge_package : Luks82ComplexityBarrierBridgePackage where
  karp_lipton_bridge :=
    ⟨fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
     fun h => PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 h⟩
  complement_closure_bridge :=
    ⟨PNP.OptimalProofSystems.inP_complement_iff,
     PNP.OptimalProofSystems.inP_coSatWord_iff_inP_satWord⟩
  pf79_circuit_bridge := fun M T L c e hT hL =>
    PNP.ObliviousTMCircuitPF79Atlas.multitape_polytime_in_ppoly M T L c e hT hL
  qbf_self_reducible_bridge := PNP.SelfReduciblePSPACE.bstarQBF_collapsing
  grand_barrier_choice_free_core :=
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩

/-- **Grand Bounded-Valence Graph Isomorphism Atlas (`luks82_bounded_valence_gi_grand_atlas`):**
Master Lean 4 unification of Eugene M. Luks's polynomial-time bounded-valence Graph Isomorphism
theory (1982) — Sims SGS/Schreier–Sims towers, Luks `ColorIso` divide-and-conquer, Tutte–Luks
`2`-group and `Γ_{d - 1}` edge-stabilizer towers, concrete witnesses (`K_4`, `Q_3`, `K_{3, 3}` vs.
`Prism_3`, `K_5` sharpness), exact `SimpleGraphSpec` isomorphism invariance and `explicitMGTGraph`
`Γ_{21}` embedding, BIS `2 ^ Ω(n)` independent-set proof-complexity contrast, and the repository's
circuit, complement-closure, self-reducibility, and grand barrier landscape. -/
theorem luks82_bounded_valence_gi_grand_atlas : Luks82BoundedValenceGIAtlasPackage where
  towerAndColorIso := luks82_tower_and_colorIso_package
  boundedValenceGI := luks82_bounded_valence_gi_package
  graphProofComplexityBridge := luks82_graph_proof_complexity_bridge_package
  complexityBarrierBridge := luks82_complexity_barrier_bridge_package

end PNP.BoundedValenceGILuks82Atlas
