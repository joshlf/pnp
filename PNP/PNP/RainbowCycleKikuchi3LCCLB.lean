/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KerenidisDeWolfNonLinear2LDCCore
import PNP.MatchingVectorBBR94CodesCore
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rainbow Cycles, Kikuchi Matrix Spectral Bounds, & Exponential `3`-Query LCC Lower Bounds

This module formalizes the exponential blocklength wall `m ≥ 2^{Ω(n^c)}` for `3`-query Locally
Correctable Codes (LCCs) and contrasts it sharply against the subexponential Matching-Vector
`3`-query LDC escape (`PNP.MatchingVectorBBR94CodesCore`):

- Pravesh K. Kothari and Peter Manohar (*STOC* 2024, `arXiv:2311.00558`, *"An Exponential Lower
  Bound for Linear 3-Query Locally Correctable Codes"*; and `arXiv:2404.06513`, *"Exponential
  Lower Bounds for Smooth 3-LCCs and Sharp Bounds for Designs"*) — Kikuchi matrix spectral
  refutation bounds, codeword-lift Rayleigh identities, and design `3`-LCC exponential bounds;
- Omar Alrabiah and Venkatesan Guruswami (*SIAM J. Comput.*, *FOCS* 2024,
  `doi:10.1137/24M1718524`, *"Near-Tight Bounds for 3-Query Locally Correctable Binary Linear
  Codes via Rainbow Cycles"*) — properly edge-colored graph rainbow-cycle bounds on the dual
  covering radius `R`, yielding `n ≤ O_δ(log² m · log log m)` (`m ≥ 2^{Ω(√(n / log n))}`).

## Related Mechanizations & Scope

Constructively credits external Lean 4 prior art in `https://github.com/cslib-community/cslib-frontier`
(`LocallyDecodable/{Basic,LinearTwoQuery,LowerBound,Matching}.lean`). All graph-theoretic
min-degree pruning, rainbow-walk collision counting, dual covering-radius volumetric bounds,
design `3`-LCC → `2`-LCC collapses, and Kikuchi matrix trace-moment spectral bounds are proved
completely from first principles over `ℚ` and `ZMod 2` without external spectral axioms.

## Main Components

1. **Binary Linear `2`-LCC, `3`-LCC, Design `3`-LCC, & Dual Covering-Radius Wall (`Section 1`):**
   - `BinarySpanningCode n m`, `dual_covering_radius_volumetric_lb` (`2^n ≤ (m + 1)^R`).
   - `Linear2LCC n m`, `Linear3LCC n m`, and `Design3LCC n m` (`col u + col u₀ = col a + col b`
     on `≥ M_min` disjoint pairs per `u ≠ u₀`).
2. **Alrabiah–Guruswami Properly Edge-Colored Graphs & Rainbow Cycles (`Section 2`):**
   - `ProperEdgeColoredGraph V C`, min-degree pruning `exists_min_degree_subgraph` (`d_avg → d/2`),
     rainbow-walk enumeration `rainbowWalks_card_ge`, and pigeonhole collision
     `proper_colored_high_degree_rainbow_eulerian`: every properly edge-colored graph on `N`
     vertices with average degree `≥ 6 * (Nat.log 2 N + 1)` contains two length-`h` rainbow
     walks sharing endpoints with distinct color sets (`symmDiff` gives a nonempty odd-color
     Eulerian cycle of length `≤ 2 h`).
   - Unconditional exponential bounds `linear_2lcc_rainbow_exponential_lb`,
     `design_3lcc_exponential_lb_unconditional` (both via Rainbow Cycles and via Kerenidis–de Wolf
     `PNP.KerenidisDeWolfNonLinear2LDCCore.kdw_nonlinear_2ldc_two_pow_lb`), and the Alrabiah–Guruswami
     covering-radius bound `ag24_3lcc_covering_radius_rainbow_lb`.
3. **Kothari–Manohar Kikuchi Graphs & Spectral Trace-Moment Bounds (`Section 3`):**
   - `kikuchi4Mat m ℓ H` on `ℓ`-subsets of `Fin m` with symmetry (`kikuchi4Mat_isSymm`) and exact
     codeword-lift Rayleigh identity (`kikuchi4_codeword_lift_rayleigh`).
   - Submultiplicative row-`ℓ₁` norm (`rowL1_mul_le`), exact Kikuchi trace-moment bound
     `kikuchi_signed_trace_moment_bound` (`E_x[Tr((∑ x_i A_i)^{2t})] ≤ N · (2 t k)^t · D^{2t}`),
     spectral refutation inequality `kikuchi_spectral_refutation_bound`, and bipartite `3`-XOR
     matching monochromatic degree bound `kikuchi3_matching_rowL1_le`.
4. **Sharpness Contrast (`3`-LDC vs. `3`-LCC) & Concrete Finite Witness Graphs (`Section 4`):**
   - `witness_k4_proper_coloring_rainbow_cycle`, `witness_hadamard8_design3lcc`,
     `witness_kikuchi4_level2_codeword_lift` (all verified by `decide`), and
     `ldc3_escape_vs_lcc3_exponential_contrast`.
-/

set_option autoImplicit false

namespace PNP.RainbowCycleKikuchi3LCCLB

open PNP.KerenidisDeWolfNonLinear2LDCCore
open PNP.MatchingVectorBBR94CodesCore
open scoped BigOperators Matrix

/-! ## Section 1: Binary Linear `2`-LCC, `3`-LCC, Design `3`-LCC, & Dual Covering-Radius Wall -/

/-- Spanning binary linear code of message dimension `n` and block length `m`, represented by
its `m` generator-matrix columns `col : Fin m → (Fin n → ZMod 2)` spanning `(Fin n → ZMod 2)`. -/
structure BinarySpanningCode (n m : Nat) where
  -- Generator matrix columns in `(ZMod 2)^n`.
  col : Fin m → (Fin n → ZMod 2)
  -- The `m` columns span all of `(ZMod 2)^n` (full rank `n`).
  spans : ∀ w : Fin n → ZMod 2, ∃ S : Finset (Fin m), ∑ j ∈ S, col j = w

/-- **Dual Covering-Radius Volumetric Lower Bound (`dual_covering_radius_volumetric_lb`):**
If every syndrome `w : Fin n → ZMod 2` can be written as a sum of at most `R` columns of
`C : BinarySpanningCode n m`, then `2 ^ n ≤ (m + 1) ^ R`. -/
theorem dual_covering_radius_volumetric_lb {n m R : Nat} (C : BinarySpanningCode n m)
    (hR : ∀ w : Fin n → ZMod 2, ∃ S : Finset (Fin m), S.card ≤ R ∧ ∑ j ∈ S, C.col j = w) :
    2 ^ n ≤ (m + 1) ^ R := by
  let evalSum : Finset (Fin m) → (Fin n → ZMod 2) := fun S => ∑ j ∈ S, C.col j
  have hsurj : (Finset.univ : Finset (Fin n → ZMod 2)) ⊆ (lowDegSubsets m R).image evalSum := by
    intro w _
    obtain ⟨S, hScard, hSeq⟩ := hR w
    exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hScard⟩, hSeq⟩
  have hcard_univ : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    simp [ZMod.card]
  calc 2 ^ n = (Finset.univ : Finset (Fin n → ZMod 2)).card := hcard_univ.symm
    _ ≤ ((lowDegSubsets m R).image evalSum).card := Finset.card_le_card hsurj
    _ ≤ (lowDegSubsets m R).card := Finset.card_image_le
    _ ≤ (m + 1) ^ R := lowDegSubsets_card_le m R

/-- Minimum-cardinality spanning subset realizing `w : Fin n → ZMod 2` (coset leader of `C^⊥`). -/
def IsMinSupportRep {n m : Nat} (col : Fin m → (Fin n → ZMod 2)) (w : Fin n → ZMod 2)
    (S : Finset (Fin m)) : Prop :=
  (∑ j ∈ S, col j = w) ∧ ∀ S' : Finset (Fin m), ∑ j ∈ S', col j = w → S.card ≤ S'.card

/-- Every vector `w : Fin n → ZMod 2` admits a minimum-cardinality representation `S`. -/
theorem exists_minSupportRep {n m : Nat} (C : BinarySpanningCode n m) (w : Fin n → ZMod 2) :
    ∃ S : Finset (Fin m), IsMinSupportRep C.col w S := by
  classical
  let A : Finset (Finset (Fin m)) := Finset.univ.filter fun S => ∑ j ∈ S, C.col j = w
  have hne : A.Nonempty := by
    obtain ⟨S, hS⟩ := C.spans w
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
  obtain ⟨S, hSA, hmin⟩ := Finset.exists_min_image A Finset.card hne
  exact ⟨S, (Finset.mem_filter.mp hSA).2, fun S' hS' =>
    hmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ S', hS'⟩)⟩

/-- No nonempty subset `U ⊆ S` of a minimum-cardinality representation `S` can sum to `0` in
`(ZMod 2)^n`. -/
theorem minSupportRep_no_zero_subsum {n m : Nat} {col : Fin m → (Fin n → ZMod 2)}
    {w : Fin n → ZMod 2} {S : Finset (Fin m)} (hmin : IsMinSupportRep col w S)
    {U : Finset (Fin m)} (hUsub : U ⊆ S) (hUne : U.Nonempty) :
    ∑ j ∈ U, col j ≠ 0 := by
  intro hzero
  have hS' : ∑ j ∈ S \ U, col j = w := by
    have hsplit : ∑ j ∈ S \ U, col j + ∑ j ∈ U, col j = ∑ j ∈ S, col j :=
      Finset.sum_sdiff hUsub
    rw [hzero, add_zero, hmin.1] at hsplit
    exact hsplit
  have hle := hmin.2 (S \ U) hS'
  have hlt : (S \ U).card < S.card := by
    rw [Finset.card_sdiff_of_subset hUsub]
    have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
    have hUle : U.card ≤ S.card := Finset.card_le_card hUsub
    omega
  omega

/-- Binary linear `2`-query Locally Correctable Code (`Linear2LCC n m`): every coordinate `u`
has at least `minMatch` vertex-disjoint pairs `{a, b}` with `col u = col a + col b`. -/
structure Linear2LCC (n m : Nat) extends BinarySpanningCode n m where
  -- Minimum number of disjoint `2`-query correction pairs per coordinate.
  minMatch : Nat
  -- Per-coordinate vertex-disjoint matching of pairs `(a, b)`.
  matching : Fin m → VertexDisjointMatching m
  -- Each matching has size at least `minMatch`.
  matching_size : ∀ u : Fin m, minMatch ≤ (matching u).edges.card
  -- Every matched pair `(a, b)` corrects `col u` via `col a + col b`.
  correct_eq : ∀ u : Fin m, ∀ e ∈ (matching u).edges, col u = col e.1 + col e.2

/-- Vertex-disjoint matching of `3`-tuples `(a, b, c)` in `Fin m` for `3`-query LCCs. -/
structure TripleMatching (m : Nat) where
  -- Finite set of `3`-element query sets `e ⊆ Fin m`.
  triples : Finset (Finset (Fin m))
  -- Every query set has exact cardinality `3`.
  card_three : ∀ e ∈ triples, e.card = 3
  -- Distinct query triples are pairwise disjoint.
  pairwise_disjoint : ∀ e₁ ∈ triples, ∀ e₂ ∈ triples, e₁ ≠ e₂ → Disjoint e₁ e₂

/-- Binary linear `3`-query Locally Correctable Code (`Linear3LCC n m`): every coordinate `u`
has at least `minMatch` disjoint `3`-sets `{a, b, c}` with `col u = ∑ j ∈ e, col j`. -/
structure Linear3LCC (n m : Nat) extends BinarySpanningCode n m where
  -- Minimum number of disjoint `3`-query correction triples per coordinate.
  minMatch : Nat
  -- Per-coordinate vertex-disjoint triple matching.
  matching : Fin m → TripleMatching m
  -- Each triple matching has size at least `minMatch`.
  matching_size : ∀ u : Fin m, minMatch ≤ (matching u).triples.card
  -- Every triple `e ∈ matching u` satisfies `col u = ∑ j ∈ e, col j`.
  correct_eq : ∀ u : Fin m, ∀ e ∈ (matching u).triples, col u = ∑ j ∈ e, col j

/-- **Design `3`-Query LCC (`Design3LCC n m`, Kothari–Manohar `arXiv:2404.06513`):**
A `Linear3LCC n m` equipped with a base coordinate `base : Fin m` such that for every
`u ≠ base`, the difference `col u + col base` is corrected by at least `pairMinMatch` disjoint
pairs `{a, b}` (`col u + col base = col a + col b`, matching affine-plane / `2`-design `3`-LCCs
such as Hadamard `RM(1, r)`). -/
structure Design3LCC (n m : Nat) extends Linear3LCC n m where
  -- Anchor coordinate `base : Fin m` for pair-difference contraction.
  base : Fin m
  -- Minimum number of disjoint pairs correcting `col u + col base`.
  pairMinMatch : Nat
  -- Per-coordinate pair matching for `col u + col base`.
  pairMatching : Fin m → VertexDisjointMatching m
  -- Matching size bound for all `u ≠ base`.
  pair_matching_size : ∀ u : Fin m, u ≠ base → pairMinMatch ≤ (pairMatching u).edges.card
  -- Exact parity relation `col u + col base = col a + col b`.
  pair_correct_eq : ∀ u : Fin m, u ≠ base → ∀ e ∈ (pairMatching u).edges,
    col u + col base = col e.1 + col e.2

/-! ## Section 2: Alrabiah–Guruswami Properly Edge-Colored Graphs & Rainbow Cycles -/

/-- Finite simple properly edge-colored graph (`ProperEdgeColoredGraph V C`): symmetric,
loopless adjacency `adj : V → V → Option C` where at every vertex `u`, all incident edges carry
pairwise distinct colors. -/
structure ProperEdgeColoredGraph (V C : Type) [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] where
  -- Edge color function (`some c` if `{u, v}` is an edge of color `c`, else `none`).
  adj : V → V → Option C
  -- Undirected symmetry.
  symm : ∀ u v : V, adj u v = adj v u
  -- No self-loops.
  loopless : ∀ u : V, adj u u = none
  -- Proper edge coloring: each color appears at most once at each vertex.
  proper : ∀ u v w : V, ∀ c : C, adj u v = some c → adj u w = some c → v = w

/-- Neighbors of `u` inside a vertex subset `U ⊆ V`. -/
def neighborsIn {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : ProperEdgeColoredGraph V C) (U : Finset V) (u : V) : Finset V :=
  U.filter fun v => (G.adj u v).isSome

/-- Internal degree of `u` inside `U`. -/
def degIn {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : ProperEdgeColoredGraph V C) (U : Finset V) (u : V) : Nat :=
  (neighborsIn G U u).card

/-- Total internal degree sum `∑_{u ∈ U} degIn G U u` (`= 2 * |E(G[U])|`). -/
def totalDegIn {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : ProperEdgeColoredGraph V C) (U : Finset V) : Nat :=
  ∑ u ∈ U, degIn G U u

/-- Deleting a vertex `u₀ ∈ U` drops `totalDegIn G U` by exactly `2 * degIn G U u₀`. -/
theorem totalDegIn_erase {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : ProperEdgeColoredGraph V C) (U : Finset V) {u₀ : V} (hu₀ : u₀ ∈ U) :
    totalDegIn G (U.erase u₀) + 2 * degIn G U u₀ = totalDegIn G U := by
  dsimp only [totalDegIn]
  rw [← Finset.add_sum_erase U (fun u => degIn G U u) hu₀]
  have hdrop :
      ∀ u ∈ U.erase u₀,
        degIn G (U.erase u₀) u + (if (G.adj u u₀).isSome then 1 else 0) = degIn G U u := by
    intro u _
    dsimp only [degIn, neighborsIn]
    by_cases hadj : (G.adj u u₀).isSome
    · have hmem : u₀ ∈ U.filter (fun v => (G.adj u v).isSome) :=
        Finset.mem_filter.mpr ⟨hu₀, hadj⟩
      have heq : (U.erase u₀).filter (fun v => (G.adj u v).isSome) =
          (U.filter (fun v => (G.adj u v).isSome)).erase u₀ := by
        ext v; simp [Finset.mem_erase, Finset.mem_filter, and_assoc]
      rw [heq]
      simp only [hadj, ↓reduceIte]
      exact Finset.card_erase_add_one hmem
    · have hnot : u₀ ∉ U.filter (fun v => (G.adj u v).isSome) := fun hm =>
        hadj (Finset.mem_filter.mp hm).2
      have heq : (U.erase u₀).filter (fun v => (G.adj u v).isSome) =
          U.filter (fun v => (G.adj u v).isSome) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hvU⟩, hv⟩; exact ⟨hvU, hv⟩
        · rintro ⟨hvU, hv⟩
          exact ⟨⟨fun h => hnot (Finset.mem_filter.mpr ⟨hu₀, h ▸ hv⟩), hvU⟩, hv⟩
      rw [heq]
      simp [hadj]
  have hsum_drop :
      ∑ u ∈ U.erase u₀, degIn G (U.erase u₀) u +
        ∑ u ∈ U.erase u₀, (if (G.adj u u₀).isSome then 1 else 0) =
      ∑ u ∈ U.erase u₀, degIn G U u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hdrop
  have hind_eq :
      ∑ u ∈ U.erase u₀, (if (G.adj u u₀).isSome then 1 else 0) = degIn G U u₀ := by
    dsimp only [degIn, neighborsIn]
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, G.symm u u₀]
    constructor
    · rintro ⟨⟨_, huU⟩, ha⟩; exact ⟨huU, ha⟩
    · rintro ⟨huU, ha⟩
      refine ⟨⟨?_, huU⟩, ha⟩
      intro heq; subst heq; simp [G.loopless] at ha
  omega

/-- **Min-Degree Pruning Lemma (`exists_min_degree_subgraph`):**
Every finite properly edge-colored graph with `d * |U| ≤ totalDegIn G U` (`0 < d`, `U.Nonempty`)
contains a nonempty induced vertex subset `W ⊆ U` in which every vertex has internal degree
`degIn G W w ≥ d / 2` (specifically `d ≤ 2 * degIn G W w`). -/
theorem exists_min_degree_subgraph {V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (G : ProperEdgeColoredGraph V C) (d : Nat) (_hd : 0 < d) :
    ∀ (U : Finset V), U.Nonempty → d * U.card ≤ totalDegIn G U →
      ∃ W : Finset V, W ⊆ U ∧ W.Nonempty ∧ ∀ w ∈ W, d ≤ 2 * degIn G W w := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    intro hne havg
    by_cases hall : ∀ w ∈ U, d ≤ 2 * degIn G U w
    · exact ⟨U, Finset.Subset.refl U, hne, hall⟩
    · push Not at hall
      obtain ⟨u₀, hu₀, hdeg_lt⟩ := hall
      let U' := U.erase u₀
      have hcard' : U'.card < k := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hu₀
      have hdrop : totalDegIn G U' + 2 * degIn G U u₀ = totalDegIn G U :=
        totalDegIn_erase G U hu₀
      have hcard_eq : U'.card + 1 = U.card := Finset.card_erase_add_one hu₀
      have havg' : d * U'.card < totalDegIn G U' := by
        have havg_u : d * U.card ≤ totalDegIn G U := by rw [hcard]; exact havg
        have hmul : d * U.card = d * U'.card + d := by rw [← hcard_eq, Nat.mul_add, Nat.mul_one]
        omega
      have hne' : U'.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have htot0 : totalDegIn G U' = 0 := by simp [totalDegIn, hempty]
        omega
      obtain ⟨W, hWsub, hWne, hWdeg⟩ := ih U'.card hcard' U' rfl hne' (Nat.le_of_lt havg')
      exact ⟨W, hWsub.trans (Finset.erase_subset u₀ U), hWne, hWdeg⟩

/-- A rainbow walk of length `len` inside `W ⊆ V` starting at `v₀`: vertex sequence
`verts : Fin (len + 1) → V` with `verts 0 = v₀`, every step an edge of `G` in `W`, and all
`len` edge colors pairwise distinct. -/
def IsRainbowWalk {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : ProperEdgeColoredGraph V C) (W : Finset V) (v₀ : V) (len : Nat)
    (verts : Fin (len + 1) → V) (cols : Fin len → C) : Prop :=
  verts 0 = v₀ ∧
  (∀ j : Fin (len + 1), verts j ∈ W) ∧
  (∀ j : Fin len, G.adj (verts j.castSucc) (verts j.succ) = some (cols j)) ∧
  Function.Injective cols

/-- Finite set of all rainbow walks `(verts, cols)` of length `len` starting from `v₀` in `W`. -/
noncomputable def rainbowWalks {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : ProperEdgeColoredGraph V C) (W : Finset V) (v₀ : V) (len : Nat) :
    Finset ((Fin (len + 1) → V) × (Fin len → C)) := by
  classical
  exact Finset.univ.filter fun p => IsRainbowWalk G W v₀ len p.1 p.2

/-- Membership characterization for `rainbowWalks`. -/
theorem mem_rainbowWalks {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {G : ProperEdgeColoredGraph V C} {W : Finset V} {v₀ : V} {len : Nat}
    {p : (Fin (len + 1) → V) × (Fin len → C)} :
    p ∈ rainbowWalks G W v₀ len ↔ IsRainbowWalk G W v₀ len p.1 p.2 := by
  classical
  simp [rainbowWalks]

/-- **Rainbow Walk Count Lower Bound (`rainbowWalks_card_ge`):**
In any properly edge-colored subgraph `W` with minimum internal degree `≥ δ_min` (`v₀ ∈ W`) and
`len ≤ δ_min`, there are at least `(δ_min - len) ^ len` rainbow walks of length `len` starting at
`v₀`. -/
theorem rainbowWalks_card_ge {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : ProperEdgeColoredGraph V C) (W : Finset V) (v₀ : V) (hv₀ : v₀ ∈ W) (δ_min : Nat)
    (hdeg : ∀ w ∈ W, δ_min ≤ degIn G W w) :
    ∀ len : Nat, len ≤ δ_min → (δ_min - len) ^ len ≤ (rainbowWalks G W v₀ len).card := by
  intro len
  induction len with
  | zero =>
      intro _
      rw [pow_zero]
      have hmem : ((fun _ : Fin 1 => v₀), Fin.elim0) ∈ rainbowWalks G W v₀ 0 :=
        mem_rainbowWalks.mpr ⟨rfl, fun _ => hv₀, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      exact Finset.card_pos.mpr ⟨_, hmem⟩
  | succ len ih =>
      intro hlen
      have hih := ih (by omega)
      -- Every length-`len` rainbow walk extends in at least `δ_min - len` fresh-colored ways!
      let extendSet : ((Fin (len + 1) → V) × (Fin len → C)) →
          Finset ((Fin (len + 2) → V) × (Fin (len + 1) → C)) := fun p =>
        (rainbowWalks G W v₀ (len + 1)).filter fun q =>
          (∀ j : Fin (len + 1), q.1 j.castSucc = p.1 j) ∧
          (∀ j : Fin len, q.2 j.castSucc = p.2 j)
      have hdisj :
          (rainbowWalks G W v₀ len : Set _).PairwiseDisjoint extendSet := by
        intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have h1 := (Finset.mem_filter.mp hq1).2
        have h2 := (Finset.mem_filter.mp hq2).2
        apply hne
        ext j
        · exact (h1.1 j).symm.trans (h2.1 j)
        · exact (h1.2 j).symm.trans (h2.2 j)
      have hsub :
          (rainbowWalks G W v₀ len).biUnion extendSet ⊆ rainbowWalks G W v₀ (len + 1) := by
        intro q hq
        obtain ⟨_, _, hq'⟩ := Finset.mem_biUnion.mp hq
        exact (Finset.mem_filter.mp hq').1
      have hext_ge :
          ∀ p ∈ rainbowWalks G W v₀ len, δ_min - len ≤ (extendSet p).card := by
        intro p hp
        obtain ⟨hv0, hW, hadj, hinj⟩ := mem_rainbowWalks.mp hp
        let u := p.1 (Fin.last len)
        have huW : u ∈ W := hW (Fin.last len)
        let usedCols : Finset C := Finset.univ.image p.2
        have hused_le : usedCols.card ≤ len := by
          calc usedCols.card ≤ (Finset.univ : Finset (Fin len)).card := Finset.card_image_le
            _ = len := Finset.card_fin len
        let freshN : Finset V :=
          (neighborsIn G W u).filter fun v =>
            (match G.adj u v with
            | none => false
            | some c => decide (c ∉ usedCols)) = true
        let badN : Finset V :=
          (neighborsIn G W u).filter fun v =>
            (match G.adj u v with
            | none => false
            | some c => decide (c ∈ usedCols)) = true
        have hbad_le : badN.card ≤ usedCols.card := by
          by_cases hbad0 : badN = ∅
          · simp [hbad0]
          · obtain ⟨v_any, hv_any⟩ := Finset.nonempty_iff_ne_empty.mpr hbad0
            have hsome_any : (G.adj u v_any).isSome :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv_any).1).2
            obtain ⟨c_def, _⟩ := Option.isSome_iff_exists.mp hsome_any
            let toCol : V → C := fun v => (G.adj u v).getD c_def
            refine Finset.card_le_card_of_injOn toCol ?_ ?_
            · intro v hv
              have hv_nb := (Finset.mem_filter.mp hv).1
              have hv_p := (Finset.mem_filter.mp hv).2
              obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv_nb).2
              simp only [hc, decide_eq_true_eq] at hv_p
              simp only [Finset.mem_coe, toCol, hc, Option.getD_some]
              exact hv_p
            · intro v₁ hv₁ v₂ hv₂ heq
              obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
              obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
              simp only [toCol, hc₁, hc₂, Option.getD_some] at heq
              subst heq
              exact G.proper u v₁ v₂ c₁ hc₁ hc₂
        have hpart : freshN.card + badN.card = degIn G W u := by
          have hdisj_fb : Disjoint freshN badN := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            have hp1 := (Finset.mem_filter.mp h1).2
            have hp2 := (Finset.mem_filter.mp h2).2
            cases h : G.adj u v with
            | none => simp [h] at hp1
            | some c => simp [h] at hp1 hp2; exact hp1 hp2
          have hunion_fb : freshN ∪ badN = neighborsIn G W u := by
            ext v
            simp only [Finset.mem_union, Finset.mem_filter, freshN, badN]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h
              obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp h).2
              by_cases hcm : c ∈ usedCols
              · exact Or.inr ⟨h, by simp [hc, hcm]⟩
              · exact Or.inl ⟨h, by simp [hc, hcm]⟩
          rw [← Finset.card_union_of_disjoint hdisj_fb, hunion_fb]; rfl
        have hfresh_ge : δ_min - len ≤ freshN.card := by
          have hd := hdeg u huW
          omega
        -- Inject `freshN` into `extendSet p`!
        have hfresh_le_ext : freshN.card ≤ (extendSet p).card := by
          by_cases hfr0 : freshN = ∅
          · simp [hfr0]
          · obtain ⟨v_any, hv_any⟩ := Finset.nonempty_iff_ne_empty.mpr hfr0
            obtain ⟨c_def, _⟩ := Option.isSome_iff_exists.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv_any).1).2
            let mkExt : V → (Fin (len + 2) → V) × (Fin (len + 1) → C) := fun v =>
              (Fin.snoc p.1 v, Fin.snoc p.2 ((G.adj u v).getD c_def))
            refine Finset.card_le_card_of_injOn mkExt ?_ ?_
            · intro v hv
              have hv_nb := (Finset.mem_filter.mp hv).1
              have hvW : v ∈ W := (Finset.mem_filter.mp hv_nb).1
              obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv_nb).2
              have hv_fresh := (Finset.mem_filter.mp hv).2
              simp only [hc, decide_eq_true_eq] at hv_fresh
              simp only [Finset.mem_coe, extendSet, Finset.mem_filter, mem_rainbowWalks,
                mkExt, hc, Option.getD_some]
              refine ⟨⟨?_, ?_, ?_, ?_⟩, fun j => Fin.snoc_castSucc _ _ j,
                fun j => Fin.snoc_castSucc _ _ j⟩
              · rw [show (0 : Fin (len + 2)) = (0 : Fin (len + 1)).castSucc from rfl,
                  Fin.snoc_castSucc]
                exact hv0
              · intro j
                refine Fin.lastCases ?_ (fun i => ?_) j
                · rw [Fin.snoc_last]; exact hvW
                · rw [Fin.snoc_castSucc]; exact hW i
              · intro j
                refine Fin.lastCases ?_ (fun i => ?_) j
                · rw [show (Fin.last len).castSucc = (Fin.last len).castSucc from rfl,
                    Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
                  exact hc
                · rw [Fin.snoc_castSucc, show i.castSucc.succ = i.succ.castSucc from rfl,
                    Fin.snoc_castSucc, Fin.snoc_castSucc]
                  exact hadj i
              · intro j₁ j₂
                refine Fin.lastCases ?_ (fun i₁ => ?_) j₁ <;>
                refine Fin.lastCases ?_ (fun i₂ => ?_) j₂
                · intro _; rfl
                · intro h
                  rw [Fin.snoc_last, Fin.snoc_castSucc] at h
                  exact absurd (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, h.symm⟩) hv_fresh
                · intro h
                  rw [Fin.snoc_castSucc, Fin.snoc_last] at h
                  exact absurd (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, h⟩) hv_fresh
                · intro h
                  rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
                  exact congrArg Fin.castSucc (hinj h)
            · intro v₁ _ v₂ _ heq
              have hlast := congrFun (Prod.mk.inj heq).1 (Fin.last (len + 1))
              simpa [mkExt] using hlast
        exact le_trans hfresh_ge hfresh_le_ext
      have hcard_bi :
          (rainbowWalks G W v₀ len).card * (δ_min - len) ≤ (rainbowWalks G W v₀ (len + 1)).card := by
        calc (rainbowWalks G W v₀ len).card * (δ_min - len)
            = ∑ _p ∈ rainbowWalks G W v₀ len, (δ_min - len) := by simp
          _ ≤ ∑ p ∈ rainbowWalks G W v₀ len, (extendSet p).card := Finset.sum_le_sum hext_ge
          _ = ((rainbowWalks G W v₀ len).biUnion extendSet).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (rainbowWalks G W v₀ (len + 1)).card := Finset.card_le_card hsub
      have hpow_le : (δ_min - (len + 1)) ^ len ≤ (δ_min - len) ^ len :=
        Nat.pow_le_pow_left (by omega) len
      calc (δ_min - (len + 1)) ^ (len + 1)
          = (δ_min - (len + 1)) ^ len * (δ_min - (len + 1)) := pow_succ _ _
        _ ≤ (δ_min - len) ^ len * (δ_min - len) := Nat.mul_le_mul hpow_le (by omega)
        _ ≤ (rainbowWalks G W v₀ len).card * (δ_min - len) := Nat.mul_le_mul_right _ hih
        _ ≤ (rainbowWalks G W v₀ (len + 1)).card := hcard_bi

/-- A rainbow walk starting at `v₀` is uniquely determined by its ordered sequence of edge colors
`cols : Fin len → C` (because `G` is properly edge-colored). -/
theorem rainbowWalk_verts_unique_of_cols {V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (G : ProperEdgeColoredGraph V C) (W : Finset V) (v₀ : V)
    {len : Nat} {v₁ v₂ : Fin (len + 1) → V} {c : Fin len → C}
    (h1 : IsRainbowWalk G W v₀ len v₁ c) (h2 : IsRainbowWalk G W v₀ len v₂ c) :
    v₁ = v₂ := by
  funext j
  induction j using Fin.induction with
  | zero => exact h1.1.trans h2.1.symm
  | succ i ih =>
      have ha1 := h1.2.2.1 i
      have ha2 := h2.2.2.1 i
      rw [ih] at ha1
      exact G.proper (v₂ i.castSucc) (v₁ i.succ) (v₂ i.succ) (c i) ha1 ha2

/-- **Rainbow-Walk Pigeonhole Collision (`proper_colored_high_degree_rainbow_eulerian`):**
In any properly edge-colored graph `G` on `V`, if `W ⊆ V` is nonempty with minimum internal
degree `≥ 3 * h` (`h ≥ 1`) and `W.card < 2 ^ h`, then there exist `v₀, w ∈ W` and two length-`h`
rainbow walks `p₁, p₂` from `v₀` to `w` whose unordered color sets are **distinct**
(`Finset.univ.image p₁.2 ≠ Finset.univ.image p₂.2`), producing a nonempty odd-color symmetric
difference `symmDiff (image p₁.2) (image p₂.2)` of size `≤ 2 * h`. -/
theorem proper_colored_high_degree_rainbow_eulerian {V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (G : ProperEdgeColoredGraph V C) (W : Finset V) (hWne : W.Nonempty)
    (h : Nat) (hh : 1 ≤ h) (hWcard : W.card < 2 ^ h)
    (hdeg : ∀ w ∈ W, 3 * h ≤ degIn G W w) :
    ∃ (v₀ : V) (p₁ p₂ : (Fin (h + 1) → V) × (Fin h → C)),
      p₁ ∈ rainbowWalks G W v₀ h ∧ p₂ ∈ rainbowWalks G W v₀ h ∧
      p₁.1 (Fin.last h) = p₂.1 (Fin.last h) ∧
      Finset.univ.image p₁.2 ≠ Finset.univ.image p₂.2 := by
  classical
  obtain ⟨v₀, hv₀⟩ := hWne
  by_contra hno
  push Not at hno
  -- For every endpoint `w ∈ W`, all walks ending at `w` share the same color set `S(w)` of size `h`!
  let walksTo : V → Finset ((Fin (h + 1) → V) × (Fin h → C)) := fun w =>
    (rainbowWalks G W v₀ h).filter fun p => p.1 (Fin.last h) = w
  have hper_w : ∀ w ∈ W, (walksTo w).card ≤ h ^ h := by
    intro w _
    by_cases hempty : walksTo w = ∅
    · simp [hempty]
    · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let S₀ : Finset C := Finset.univ.image p₀.2
      have hS₀_card : S₀.card = h := by
        have hp₀w := (Finset.mem_filter.mp hp₀).1
        have hinj := (mem_rainbowWalks.mp hp₀w).2.2.2
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      -- Inject `walksTo w` into `Fin h → S₀`!
      have hall_in_S₀ : ∀ p ∈ walksTo w, ∀ j : Fin h, p.2 j ∈ S₀ := by
        intro p hp j
        have heq_set : Finset.univ.image p.2 = S₀ :=
          hno v₀ p p₀ (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp₀).1
            ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp₀).2.symm)
        rw [← heq_set]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      let toSeq : ((Fin (h + 1) → V) × (Fin h → C)) → (Fin h → {c : C // c ∈ S₀}) := fun p j =>
        if hm : p.2 j ∈ S₀ then ⟨p.2 j, hm⟩
        else ⟨p₀.2 j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
      have hcard_le : (walksTo w).card ≤ (Finset.univ : Finset (Fin h → S₀)).card := by
        refine Finset.card_le_card_of_injOn toSeq (fun _ _ => Finset.mem_univ _) ?_
        intro p₁ hp₁ p₂ hp₂ heq
        have hc_eq : p₁.2 = p₂.2 := by
          funext j
          have hj := congrArg Subtype.val (congrFun heq j)
          have hm1 := hall_in_S₀ p₁ hp₁ j
          have hm2 := hall_in_S₀ p₂ hp₂ j
          simpa [toSeq, hm1, hm2] using hj
        have hv_eq : p₁.1 = p₂.1 := by
          have hw1 := mem_rainbowWalks.mp (Finset.mem_filter.mp hp₁).1
          have hw2 := mem_rainbowWalks.mp (Finset.mem_filter.mp hp₂).1
          rw [hc_eq] at hw1
          exact rainbowWalk_verts_unique_of_cols G W v₀ hw1 hw2
        exact Prod.ext hv_eq hc_eq
      calc (walksTo w).card ≤ (Finset.univ : Finset (Fin h → S₀)).card := hcard_le
        _ = S₀.card ^ h := by simp
        _ = h ^ h := by rw [hS₀_card]
  have hpart :
      (rainbowWalks G W v₀ h).card ≤ ∑ w ∈ W, (walksTo w).card := by
    have hsub : rainbowWalks G W v₀ h ⊆ W.biUnion walksTo := by
      intro p hp
      have hw : p.1 (Fin.last h) ∈ W := (mem_rainbowWalks.mp hp).2.1 (Fin.last h)
      exact Finset.mem_biUnion.mpr ⟨p.1 (Fin.last h), hw, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hup : (rainbowWalks G W v₀ h).card ≤ W.card * h ^ h := by
    calc (rainbowWalks G W v₀ h).card ≤ ∑ w ∈ W, (walksTo w).card := hpart
      _ ≤ ∑ _w ∈ W, h ^ h := Finset.sum_le_sum hper_w
      _ = W.card * h ^ h := by simp
  have hlo : (2 * h) ^ h ≤ (rainbowWalks G W v₀ h).card := by
    have h1 := rainbowWalks_card_ge G W v₀ hv₀ (3 * h) hdeg h (by omega)
    have hsub : 3 * h - h = 2 * h := by omega
    rwa [hsub] at h1
  have hstrict : W.card * h ^ h < (2 * h) ^ h := by
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_right hWcard (Nat.pow_pos (by omega))
  omega

/-- Telescoping sum of edge relations `col (c_j) = col (v_j) + col (v_{j+1})` along a rainbow walk
in `(ZMod 2)^n` equals `col (v 0) + col (v (last len))`. -/
theorem rainbowWalk_zmod2_telescope {n m : Nat} (col : Fin m → (Fin n → ZMod 2))
    {len : Nat} (verts : Fin (len + 1) → Fin m) (cols : Fin len → Fin m)
    (heq : ∀ j : Fin len, col (cols j) = col (verts j.castSucc) + col (verts j.succ)) :
    ∑ j : Fin len, col (cols j) = col (verts 0) + col (verts (Fin.last len)) := by
  induction len with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.last_zero]
      funext a
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      exact (h2 _).symm
  | succ len ih =>
      rw [Fin.sum_univ_castSucc, ih (fun i => verts i.castSucc) (fun i => cols i.castSucc)
        (fun i => heq i.castSucc), heq (Fin.last len)]
      funext a
      simp only [Pi.add_apply, Fin.castSucc_zero, Fin.succ_last]
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      have hcancel := h2 (col (verts (Fin.last len).castSucc) a)
      linear_combination hcancel

/-- **Unconditional Exponential `2`-LCC Lower Bound via Rainbow Cycles
(`linear_2lcc_rainbow_exponential_lb`):**
For every binary linear `2`-LCC `C : Linear2LCC n m` with `1 ≤ C.minMatch` and `1 ≤ m`, the dual
covering radius satisfies `R ≤ 3 * m * (Nat.log 2 m + 1) / C.minMatch`, yielding the unconditional
exponential blocklength bound `2 ^ n ≤ (m + 1) ^ (3 * m * (Nat.log 2 m + 1) / C.minMatch)`. -/
theorem linear_2lcc_rainbow_exponential_lb {n m : Nat} (hm : 1 ≤ m) (C : Linear2LCC n m)
    (hM : 1 ≤ C.minMatch) :
    2 ^ n ≤ (m + 1) ^ (3 * m * (Nat.log 2 m + 1) / C.minMatch) := by
  classical
  let h := Nat.log 2 m + 1
  let R := 3 * m * h / C.minMatch
  refine dual_covering_radius_volumetric_lb C.toBinarySpanningCode fun w => ?_
  obtain ⟨S, hSmin⟩ := exists_minSupportRep C.toBinarySpanningCode w
  refine ⟨S, ?_, hSmin.1⟩
  by_contra hgt
  push Not at hgt
  -- `R < S.card` implies `3 * m * h < S.card * C.minMatch`, so `6 * h * m ≤ totalDegIn G_S univ`!
  have hS_mul : 3 * m * h < S.card * C.minMatch := by
    have hRmul : R * C.minMatch + (3 * m * h) % C.minMatch = 3 * m * h := by
      dsimp only [R]; rw [mul_comm]; exact Nat.div_add_mod (3 * m * h) C.minMatch
    have h2 : (3 * m * h) % C.minMatch < C.minMatch := Nat.mod_lt _ (by omega)
    have hle : R + 1 ≤ S.card := hgt
    have hmul : (R + 1) * C.minMatch ≤ S.card * C.minMatch := Nat.mul_le_mul_right _ hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  -- Build a properly edge-colored graph `G_S` on `Fin m` with colors `S` using matching edges!
  -- Wait: two different colors `u₁, u₂ ∈ S` could share the SAME pair `{a, b}`!
  -- If two DISTINCT colors `u₁ ≠ u₂ ∈ S` share the SAME pair `{a, b}`, then
  -- `col u₁ = col a + col b = col u₂`, so `col u₁ + col u₂ = 0`, IMMEDIATELY contradicting `hSmin`!!
  by_cases hdup : ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ ∧
      ∃ e₁ ∈ (C.matching u₁).edges, ∃ e₂ ∈ (C.matching u₂).edges,
        (e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1)
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne, e₁, he₁, e₂, he₂, hsame⟩ := hdup
    have heq1 := C.correct_eq u₁ e₁ he₁
    have heq2 := C.correct_eq u₂ e₂ he₂
    have heq12 : C.col u₁ = C.col u₂ := by
      rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [heq1, heq2, ha, hb]
      · rw [heq1, heq2, ha, hb, add_comm]
    have hzero : ∑ j ∈ ({u₁, u₂} : Finset (Fin m)), C.col j = 0 := by
      rw [Finset.sum_pair hne, heq12]
      funext a; simp only [Pi.add_apply, Pi.zero_apply]
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      exact h2 _
    have hsub : ({u₁, u₂} : Finset (Fin m)) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu₁
      · rw [Finset.mem_singleton.mp hx']; exact hu₂
    exact minSupportRep_no_zero_subsum hSmin hsub ⟨u₁, Finset.mem_insert_self _ _⟩ hzero
  · -- No two colors in `S` share an unordered edge, so every unordered edge has a UNIQUE color in `S`!
    push Not at hdup
    let edgeCol : Fin m → Fin m → Option (Fin m) := fun a b =>
      if hex : ∃ u ∈ S, (a, b) ∈ (C.matching u).edges ∨ (b, a) ∈ (C.matching u).edges then
        some (Classical.choose hex)
      else none
    have huniq : ∀ (a b u₁ u₂ : Fin m), u₁ ∈ S → u₂ ∈ S →
        ((a, b) ∈ (C.matching u₁).edges ∨ (b, a) ∈ (C.matching u₁).edges) →
        ((a, b) ∈ (C.matching u₂).edges ∨ (b, a) ∈ (C.matching u₂).edges) → u₁ = u₂ := by
      intro a b u₁ u₂ hu₁ hu₂ h1 h2
      by_contra hne
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact (hdup u₁ hu₁ u₂ hu₂ hne (a, b) h1a (a, b) h2a).1 rfl rfl
      · exact (hdup u₁ hu₁ u₂ hu₂ hne (a, b) h1a (b, a) h2b).2 rfl rfl
      · exact (hdup u₁ hu₁ u₂ hu₂ hne (b, a) h1b (a, b) h2a).2 rfl rfl
      · exact (hdup u₁ hu₁ u₂ hu₂ hne (b, a) h1b (b, a) h2b).1 rfl rfl
    let G : ProperEdgeColoredGraph (Fin m) (Fin m) :=
      { adj := edgeCol
        symm := fun a b => by
          dsimp only [edgeCol]
          by_cases h1 : ∃ u ∈ S, (a, b) ∈ (C.matching u).edges ∨ (b, a) ∈ (C.matching u).edges
          · have h2 : ∃ u ∈ S, (b, a) ∈ (C.matching u).edges ∨ (a, b) ∈ (C.matching u).edges := by
              obtain ⟨u, hu, he⟩ := h1; exact ⟨u, hu, he.symm⟩
            simp only [h1, h2, ↓reduceDIte, Option.some.injEq]
            exact huniq a b _ _ (Classical.choose_spec h1).1 (Classical.choose_spec h2).1
              (Classical.choose_spec h1).2 (Classical.choose_spec h2).2.symm
          · have h2 : ¬ ∃ u ∈ S, (b, a) ∈ (C.matching u).edges ∨ (a, b) ∈ (C.matching u).edges := by
              rintro ⟨u, hu, he⟩; exact h1 ⟨u, hu, he.symm⟩
            simp [h1, h2]
        loopless := fun a => by
          dsimp only [edgeCol]
          by_cases hex : ∃ u ∈ S, (a, a) ∈ (C.matching u).edges ∨ (a, a) ∈ (C.matching u).edges
          · exfalso
            obtain ⟨u, _, ha | ha⟩ := hex <;> exact (C.matching u).loopless (a, a) ha rfl
          · simp only [hex, ↓reduceDIte]
        proper := fun a b₁ b₂ u h1 h2 => by
          dsimp only [edgeCol] at h1 h2
          by_cases hex1 : ∃ u ∈ S, (a, b₁) ∈ (C.matching u).edges ∨ (b₁, a) ∈ (C.matching u).edges
          · by_cases hex2 : ∃ u ∈ S, (a, b₂) ∈ (C.matching u).edges ∨ (b₂, a) ∈ (C.matching u).edges
            · simp only [hex1, ↓reduceDIte, Option.some.injEq] at h1
              simp only [hex2, ↓reduceDIte, Option.some.injEq] at h2
              have he1 : (a, b₁) ∈ (C.matching u).edges ∨ (b₁, a) ∈ (C.matching u).edges := by
                rw [← h1]; exact (Classical.choose_spec hex1).2
              have he2 : (a, b₂) ∈ (C.matching u).edges ∨ (b₂, a) ∈ (C.matching u).edges := by
                rw [← h2]; exact (Classical.choose_spec hex2).2
              by_contra hne
              rcases he1 with h1a | h1b <;> rcases he2 with h2a | h2b
              · exact ((C.matching u).disjoint_endpoints (a, b₁) h1a (a, b₂) h2a
                  (fun hp => hne (Prod.mk.inj hp).2)).1 rfl
              · exact ((C.matching u).disjoint_endpoints (a, b₁) h1a (b₂, a) h2b
                  (fun hp => (C.matching u).loopless (b₂, a) h2b (Prod.mk.inj hp).1.symm)).2.1 rfl
              · exact ((C.matching u).disjoint_endpoints (b₁, a) h1b (a, b₂) h2a
                  (fun hp => (C.matching u).loopless (b₁, a) h1b (Prod.mk.inj hp).1)).2.2.1 rfl
              · exact ((C.matching u).disjoint_endpoints (b₁, a) h1b (b₂, a) h2b
                  (fun hp => hne (Prod.mk.inj hp).1)).2.2.2 rfl
            · simp only [hex2, ↓reduceDIte, reduceCtorEq] at h2
          · simp only [hex1, ↓reduceDIte, reduceCtorEq] at h1 }
    -- Count total directed edges in `G`: at least `2 * S.card * C.minMatch`!
    have htot_ge : 2 * (S.card * C.minMatch) ≤ totalDegIn G Finset.univ := by
      let dirEdges := Finset.univ.filter fun p : Fin m × Fin m => (G.adj p.1 p.2).isSome
      have htot_eq : totalDegIn G Finset.univ = dirEdges.card := by
        dsimp only [totalDegIn, degIn, neighborsIn, dirEdges]
        have h1 : ∀ a : Fin m,
            (Finset.univ.filter fun b : Fin m => (G.adj a b).isSome).card =
              ∑ b : Fin m, if (G.adj a b).isSome then 1 else 0 := fun a => by
          rw [Finset.sum_boole]; simp
        simp_rw [h1]
        rw [← Fintype.sum_prod_type', Finset.sum_boole]
        simp
      rw [htot_eq]
      let uEdges : Fin m → Finset (Fin m × Fin m) := fun u =>
        (C.matching u).edges ∪ (C.matching u).edges.image Prod.swap
      have hdisj_u : (S : Set (Fin m)).PairwiseDisjoint uEdges := by
        intro u₁ hu₁ u₂ hu₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 : (p.1, p.2) ∈ (C.matching u₁).edges ∨ (p.2, p.1) ∈ (C.matching u₁).edges := by
          rcases Finset.mem_union.mp hp1 with ha | hb
          · exact Or.inl ha
          · obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hb
            have hsw : (p.2, p.1) = q := by rw [← hqeq]; rfl
            exact Or.inr (hsw ▸ hq)
        have h2 : (p.1, p.2) ∈ (C.matching u₂).edges ∨ (p.2, p.1) ∈ (C.matching u₂).edges := by
          rcases Finset.mem_union.mp hp2 with ha | hb
          · exact Or.inl ha
          · obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hb
            have hsw : (p.2, p.1) = q := by rw [← hqeq]; rfl
            exact Or.inr (hsw ▸ hq)
        exact hne (huniq p.1 p.2 u₁ u₂ hu₁ hu₂ h1 h2)
      have hsub_dir : S.biUnion uEdges ⊆ dirEdges := by
        intro p hp
        obtain ⟨u, huS, hpu⟩ := Finset.mem_biUnion.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
        have hex : ∃ u' ∈ S, (p.1, p.2) ∈ (C.matching u').edges ∨
            (p.2, p.1) ∈ (C.matching u').edges := by
          refine ⟨u, huS, ?_⟩
          rcases Finset.mem_union.mp hpu with ha | hb
          · exact Or.inl ha
          · obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hb
            have hsw : (p.2, p.1) = q := by rw [← hqeq]; rfl
            exact Or.inr (hsw ▸ hq)
        simp [G, edgeCol, hex]
      have hu_card : ∀ u ∈ S, 2 * C.minMatch ≤ (uEdges u).card := by
        intro u _
        have hdisj_sw : Disjoint (C.matching u).edges ((C.matching u).edges.image Prod.swap) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hp2
          have hsw : p = (q.2, q.1) := hqeq.symm
          by_cases hpq : p = q
          · exact (C.matching u).loopless q hq (Prod.mk.inj (hpq.symm.trans hsw)).1
          · exact ((C.matching u).disjoint_endpoints p hp1 q hq hpq).2.1 (Prod.mk.inj hsw).1
        rw [Finset.card_union_of_disjoint hdisj_sw,
          Finset.card_image_of_injective _ Prod.swap_injective]
        have := C.matching_size u
        omega
      calc 2 * (S.card * C.minMatch)
          = S.card * (2 * C.minMatch) := by ring
        _ = ∑ _u ∈ S, (2 * C.minMatch) := by simp
        _ ≤ ∑ u ∈ S, (uEdges u).card := Finset.sum_le_sum hu_card
        _ = (S.biUnion uEdges).card := (Finset.card_biUnion hdisj_u).symm
        _ ≤ dirEdges.card := Finset.card_le_card hsub_dir
    have havg : (6 * h) * (Finset.univ : Finset (Fin m)).card ≤ totalDegIn G Finset.univ := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h6 : (6 * h) * m = 2 * (3 * m * h) := by ring
      omega
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨W, _, hWne, hWdeg⟩ := exists_min_degree_subgraph G (6 * h) (by omega) Finset.univ huniv_ne havg
    have hWdeg3 : ∀ w ∈ W, 3 * h ≤ degIn G W w := fun w hw => by
      have := hWdeg w hw; omega
    have hWcard_lt : W.card < 2 ^ h := by
      have h1 : W.card ≤ m := by
        calc W.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ W
          _ = m := Finset.card_fin m
      have h2 : m < 2 ^ h := Nat.lt_pow_succ_log_self (by decide) m
      omega
    obtain ⟨v₀, p₁, p₂, hp₁, hp₂, hend, hdiff⟩ :=
      proper_colored_high_degree_rainbow_eulerian G W hWne h (by omega) hWcard_lt hWdeg3
    -- Both walks telescope to `col v₀ + col w` in `(ZMod 2)^n`!
    have hedge_eq : ∀ a b u : Fin m, G.adj a b = some u → u ∈ S ∧ C.col u = C.col a + C.col b := by
      intro a b u hadj
      dsimp only [G, edgeCol] at hadj
      by_cases hex : ∃ u ∈ S, (a, b) ∈ (C.matching u).edges ∨ (b, a) ∈ (C.matching u).edges
      · simp only [hex, ↓reduceDIte, Option.some.injEq] at hadj
        rw [← hadj]
        refine ⟨(Classical.choose_spec hex).1, ?_⟩
        rcases (Classical.choose_spec hex).2 with h1 | h2
        · exact C.correct_eq _ (a, b) h1
        · rw [C.correct_eq _ (b, a) h2, add_comm]
      · simp only [hex, ↓reduceDIte, reduceCtorEq] at hadj
    have hwalk1 := mem_rainbowWalks.mp hp₁
    have hwalk2 := mem_rainbowWalks.mp hp₂
    have hsum1 : ∑ j ∈ Finset.univ.image p₁.2, C.col j =
        C.col v₀ + C.col (p₁.1 (Fin.last h)) := by
      rw [Finset.sum_image (fun a _ b _ hab => hwalk1.2.2.2 hab)]
      rw [rainbowWalk_zmod2_telescope C.col p₁.1 p₁.2
        (fun j => (hedge_eq _ _ _ (hwalk1.2.2.1 j)).2), hwalk1.1]
    have hsum2 : ∑ j ∈ Finset.univ.image p₂.2, C.col j =
        C.col v₀ + C.col (p₂.1 (Fin.last h)) := by
      rw [Finset.sum_image (fun a _ b _ hab => hwalk2.2.2.2 hab)]
      rw [rainbowWalk_zmod2_telescope C.col p₂.1 p₂.2
        (fun j => (hedge_eq _ _ _ (hwalk2.2.2.1 j)).2), hwalk2.1]
    let A₁ := Finset.univ.image p₁.2
    let A₂ := Finset.univ.image p₂.2
    let U := symmDiff A₁ A₂
    have hUsub : U ⊆ S := by
      intro u hu
      have hA1S : A₁ ⊆ S := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hedge_eq _ _ _ (hwalk1.2.2.1 j)).1
      have hA2S : A₂ ⊆ S := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hedge_eq _ _ _ (hwalk2.2.2.1 j)).1
      rcases Finset.mem_symmDiff.mp hu with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hA1S h1
      · exact hA2S h2
    have hUne : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hdiff (symmDiff_eq_bot.mp hempty)
    have hUzero : ∑ j ∈ U, C.col j = 0 := by
      have hsd : ∑ j ∈ A₁ \ A₂, C.col j + ∑ j ∈ A₁ ∩ A₂, C.col j = ∑ j ∈ A₁, C.col j := by
        have h1 := Finset.sum_sdiff (f := C.col)
          (Finset.inter_subset_left (s₁ := A₁) (s₂ := A₂))
        rwa [Finset.sdiff_inter_self_left] at h1
      have hsd2 : ∑ j ∈ A₂ \ A₁, C.col j + ∑ j ∈ A₂ ∩ A₁, C.col j = ∑ j ∈ A₂, C.col j := by
        have h1 := Finset.sum_sdiff (f := C.col)
          (Finset.inter_subset_left (s₁ := A₂) (s₂ := A₁))
        rwa [Finset.sdiff_inter_self_left] at h1
      have hU_eq : U = (A₁ \ A₂) ∪ (A₂ \ A₁) := rfl
      have hdisjU : Disjoint (A₁ \ A₂) (A₂ \ A₁) := disjoint_sdiff_sdiff
      rw [hU_eq, Finset.sum_union hdisjU]
      have hinter : A₁ ∩ A₂ = A₂ ∩ A₁ := Finset.inter_comm A₁ A₂
      have heq_sums : ∑ j ∈ A₁, C.col j = ∑ j ∈ A₂, C.col j := by
        rw [hsum1, hsum2, hend]
      funext a
      have h1a := congrFun hsd a
      have h2a := congrFun hsd2 a
      have heqa := congrFun heq_sums a
      rw [← hinter] at h2a
      simp only [Pi.add_apply, Pi.zero_apply] at h1a h2a ⊢
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      have hca := h2 (∑ j ∈ A₁ ∩ A₂, C.col j a)
      have hcb := h2 (∑ j ∈ A₂, C.col j a)
      have hsum_apply : ∀ (T : Finset (Fin m)), (∑ j ∈ T, C.col j) a = ∑ j ∈ T, C.col j a :=
        fun T => Finset.sum_apply a T C.col
      rw [hsum_apply, hsum_apply] at h1a h2a heqa ⊢
      rw [hsum_apply] at h1a h2a
      linear_combination h1a + h2a + heqa - hca + hcb
    exact minSupportRep_no_zero_subsum hSmin hUsub hUne hUzero

/-- **Unconditional Exponential Lower Bound for Design `3`-LCCs
(`design_3lcc_exponential_lb_unconditional`, Kothari–Manohar `arXiv:2404.06513`):**
Every `Design3LCC n m` (`1 ≤ m`, `1 ≤ C.pairMinMatch`) collapses unconditionally via
`w_j = col j + col base` to a codimension-`≤ 1` binary `2`-LCC, giving the unconditional
exponential blocklength bound `2 ^ (n - 1) ≤ (m + 1) ^ (3 * m * (Nat.log 2 m + 1) / C.pairMinMatch)`. -/
theorem design_3lcc_exponential_lb_unconditional {n m : Nat} (hm : 1 ≤ m) (C : Design3LCC n m)
    (hP : 1 ≤ C.pairMinMatch) :
    2 ^ (n - 1) ≤ (m + 1) ^ (3 * m * (Nat.log 2 m + 1) / C.pairMinMatch) := by
  classical
  -- Shift every column by `col base`: `w j = col j + col base` satisfies `w u = w a + w b`!
  let w : Fin m → (Fin n → ZMod 2) := fun j => C.col j + C.col C.base
  let W : Finset (Fin n → ZMod 2) := Finset.univ.image fun S : Finset (Fin m) => ∑ j ∈ S, w j
  -- Every `x : Fin n → ZMod 2` equals either `y` or `y + col base` for some `y ∈ W`, so `2^n ≤ 2 * |W|`!
  have hcover : (Finset.univ : Finset (Fin n → ZMod 2)) ⊆ W ∪ W.image (fun y => y + C.col C.base) := by
    intro x _
    obtain ⟨S, hS⟩ := C.spans x
    have hsum_w : ∑ j ∈ S, w j = x + (S.card : ZMod 2) • C.col C.base := by
      dsimp only [w]
      rw [Finset.sum_add_distrib, hS, Finset.sum_const]
      funext a
      simp only [Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, smul_eq_mul]
    have hmod2 : (S.card : ZMod 2) = 0 ∨ (S.card : ZMod 2) = 1 := by
      have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact this _
    rcases hmod2 with h0 | h1
    · rw [h0, zero_smul, add_zero] at hsum_w
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨S, Finset.mem_univ S, hsum_w⟩)
    · rw [h1, one_smul] at hsum_w
      refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨∑ j ∈ S, w j, Finset.mem_image.mpr ⟨S, Finset.mem_univ S, rfl⟩, ?_⟩)
      rw [hsum_w]
      funext a
      simp only [Pi.add_apply]
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      linear_combination h2 (C.col C.base a)
  have hW_ge : 2 ^ (n - 1) ≤ W.card := by
    have hcard_u : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp [ZMod.card]
    have hle : 2 ^ n ≤ 2 * W.card := by
      calc 2 ^ n = (Finset.univ : Finset (Fin n → ZMod 2)).card := hcard_u.symm
        _ ≤ (W ∪ W.image (fun y => y + C.col C.base)).card := Finset.card_le_card hcover
        _ ≤ W.card + (W.image (fun y => y + C.col C.base)).card := Finset.card_union_le _ _
        _ ≤ W.card + W.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * W.card := by omega
    cases n with
    | zero =>
        have hne : W.Nonempty := ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, by simp⟩⟩
        exact Finset.card_pos.mpr hne
    | succ n' =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ'] at hle
        omega
  -- Now bound `|W| ≤ (m + 1) ^ R` by showing every minimum-support rep of `y ∈ W` has size `≤ R`!
  let h := Nat.log 2 m + 1
  let R := 3 * m * h / C.pairMinMatch
  have hW_le : W.card ≤ (m + 1) ^ R := by
    have hsub : W ⊆ (lowDegSubsets m R).image (fun S => ∑ j ∈ S, w j) := by
      intro y hy
      obtain ⟨S₀, _, hS₀⟩ := Finset.mem_image.mp hy
      let A := Finset.univ.filter fun S : Finset (Fin m) => ∑ j ∈ S, w j = y
      have hAne : A.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀⟩⟩
      obtain ⟨S, hSA, hmin⟩ := Finset.exists_min_image A Finset.card hAne
      have hSmin : IsMinSupportRep w y S :=
        ⟨(Finset.mem_filter.mp hSA).2, fun S' hS' =>
          hmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ S', hS'⟩)⟩
      -- Note `C.base ∉ S` because `w C.base = 0`!
      have hbase_not : C.base ∉ S := by
        intro hbm
        have hw0 : w C.base = 0 := by
          funext a; simp only [w, Pi.add_apply, Pi.zero_apply]
          have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
          exact h2 _
        have hzero : ∑ j ∈ ({C.base} : Finset (Fin m)), w j = 0 := by simp [hw0]
        exact minSupportRep_no_zero_subsum hSmin (Finset.singleton_subset_iff.mpr hbm)
          (Finset.singleton_nonempty C.base) hzero
      have hSle : S.card ≤ R := by
        by_contra hgt
        push Not at hgt
        have hS_mul : 3 * m * h < S.card * C.pairMinMatch := by
          have hRmul : R * C.pairMinMatch + (3 * m * h) % C.pairMinMatch = 3 * m * h := by
            dsimp only [R]; rw [mul_comm]; exact Nat.div_add_mod (3 * m * h) C.pairMinMatch
          have h2 : (3 * m * h) % C.pairMinMatch < C.pairMinMatch := Nat.mod_lt _ (by omega)
          have hmul : (R + 1) * C.pairMinMatch ≤ S.card * C.pairMinMatch := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        -- Every `u ∈ S` has `u ≠ C.base`, hence `w u = w a + w b` on `≥ pairMinMatch` disjoint pairs!
        have hw_eq : ∀ u ∈ S, ∀ e ∈ (C.pairMatching u).edges, w u = w e.1 + w e.2 := by
          intro u hu e he
          have hne : u ≠ C.base := fun h => hbase_not (h ▸ hu)
          have hc := C.pair_correct_eq u hne e he
          funext a
          have hca := congrFun hc a
          simp only [w, Pi.add_apply] at hca ⊢
          have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
          linear_combination hca - h2 (C.col C.base a)
        by_cases hdup : ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ ∧
            ∃ e₁ ∈ (C.pairMatching u₁).edges, ∃ e₂ ∈ (C.pairMatching u₂).edges,
              (e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1)
        · obtain ⟨u₁, hu₁, u₂, hu₂, hne, e₁, he₁, e₂, he₂, hsame⟩ := hdup
          have heq12 : w u₁ = w u₂ := by
            rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [hw_eq u₁ hu₁ e₁ he₁, hw_eq u₂ hu₂ e₂ he₂, ha, hb]
            · rw [hw_eq u₁ hu₁ e₁ he₁, hw_eq u₂ hu₂ e₂ he₂, ha, hb, add_comm]
          have hzero : ∑ j ∈ ({u₁, u₂} : Finset (Fin m)), w j = 0 := by
            rw [Finset.sum_pair hne, heq12]
            funext a; simp only [Pi.add_apply, Pi.zero_apply]
            have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
            exact h2 _
          have hsub2 : ({u₁, u₂} : Finset (Fin m)) ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu₁
            · rw [Finset.mem_singleton.mp hx']; exact hu₂
          exact minSupportRep_no_zero_subsum hSmin hsub2 ⟨u₁, Finset.mem_insert_self _ _⟩ hzero
        · push Not at hdup
          let edgeCol : Fin m → Fin m → Option (Fin m) := fun a b =>
            if hex : ∃ u ∈ S, (a, b) ∈ (C.pairMatching u).edges ∨ (b, a) ∈ (C.pairMatching u).edges then
              some (Classical.choose hex)
            else none
          have huniq : ∀ (a b u₁ u₂ : Fin m), u₁ ∈ S → u₂ ∈ S →
              ((a, b) ∈ (C.pairMatching u₁).edges ∨ (b, a) ∈ (C.pairMatching u₁).edges) →
              ((a, b) ∈ (C.pairMatching u₂).edges ∨ (b, a) ∈ (C.pairMatching u₂).edges) → u₁ = u₂ := by
            intro a b u₁ u₂ hu₁ hu₂ h1 h2
            by_contra hne
            rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
            · exact (hdup u₁ hu₁ u₂ hu₂ hne (a, b) h1a (a, b) h2a).1 rfl rfl
            · exact (hdup u₁ hu₁ u₂ hu₂ hne (a, b) h1a (b, a) h2b).2 rfl rfl
            · exact (hdup u₁ hu₁ u₂ hu₂ hne (b, a) h1b (a, b) h2a).2 rfl rfl
            · exact (hdup u₁ hu₁ u₂ hu₂ hne (b, a) h1b (b, a) h2b).1 rfl rfl
          let G : ProperEdgeColoredGraph (Fin m) (Fin m) :=
            { adj := edgeCol
              symm := fun a b => by
                dsimp only [edgeCol]
                by_cases h1 : ∃ u ∈ S, (a, b) ∈ (C.pairMatching u).edges ∨ (b, a) ∈ (C.pairMatching u).edges
                · have h2 : ∃ u ∈ S, (b, a) ∈ (C.pairMatching u).edges ∨ (a, b) ∈ (C.pairMatching u).edges := by
                    obtain ⟨u, hu, he⟩ := h1; exact ⟨u, hu, he.symm⟩
                  simp only [h1, h2, ↓reduceDIte, Option.some.injEq]
                  exact huniq a b _ _ (Classical.choose_spec h1).1 (Classical.choose_spec h2).1
                    (Classical.choose_spec h1).2 (Classical.choose_spec h2).2.symm
                · have h2 : ¬ ∃ u ∈ S, (b, a) ∈ (C.pairMatching u).edges ∨ (a, b) ∈ (C.pairMatching u).edges := by
                    rintro ⟨u, hu, he⟩; exact h1 ⟨u, hu, he.symm⟩
                  simp [h1, h2]
              loopless := fun a => by
                dsimp only [edgeCol]
                by_cases hex : ∃ u ∈ S, (a, a) ∈ (C.pairMatching u).edges ∨ (a, a) ∈ (C.pairMatching u).edges
                · exfalso
                  obtain ⟨u, _, ha | ha⟩ := hex <;> exact (C.pairMatching u).loopless (a, a) ha rfl
                · simp only [hex, ↓reduceDIte]
              proper := fun a b₁ b₂ u h1 h2 => by
                dsimp only [edgeCol] at h1 h2
                by_cases hex1 : ∃ u ∈ S, (a, b₁) ∈ (C.pairMatching u).edges ∨ (b₁, a) ∈ (C.pairMatching u).edges
                · by_cases hex2 : ∃ u ∈ S, (a, b₂) ∈ (C.pairMatching u).edges ∨ (b₂, a) ∈ (C.pairMatching u).edges
                  · simp only [hex1, ↓reduceDIte, Option.some.injEq] at h1
                    simp only [hex2, ↓reduceDIte, Option.some.injEq] at h2
                    have he1 : (a, b₁) ∈ (C.pairMatching u).edges ∨ (b₁, a) ∈ (C.pairMatching u).edges := by
                      rw [← h1]; exact (Classical.choose_spec hex1).2
                    have he2 : (a, b₂) ∈ (C.pairMatching u).edges ∨ (b₂, a) ∈ (C.pairMatching u).edges := by
                      rw [← h2]; exact (Classical.choose_spec hex2).2
                    by_contra hne
                    rcases he1 with h1a | h1b <;> rcases he2 with h2a | h2b
                    · exact ((C.pairMatching u).disjoint_endpoints (a, b₁) h1a (a, b₂) h2a
                        (fun hp => hne (Prod.mk.inj hp).2)).1 rfl
                    · exact ((C.pairMatching u).disjoint_endpoints (a, b₁) h1a (b₂, a) h2b
                        (fun hp => (C.pairMatching u).loopless (b₂, a) h2b (Prod.mk.inj hp).1.symm)).2.1 rfl
                    · exact ((C.pairMatching u).disjoint_endpoints (b₁, a) h1b (a, b₂) h2a
                        (fun hp => (C.pairMatching u).loopless (b₁, a) h1b (Prod.mk.inj hp).1)).2.2.1 rfl
                    · exact ((C.pairMatching u).disjoint_endpoints (b₁, a) h1b (b₂, a) h2b
                        (fun hp => hne (Prod.mk.inj hp).1)).2.2.2 rfl
                  · simp only [hex2, ↓reduceDIte, reduceCtorEq] at h2
                · simp only [hex1, ↓reduceDIte, reduceCtorEq] at h1 }
          have htot_ge : 2 * (S.card * C.pairMinMatch) ≤ totalDegIn G Finset.univ := by
            let dirEdges := Finset.univ.filter fun p : Fin m × Fin m => (G.adj p.1 p.2).isSome
            have htot_eq : totalDegIn G Finset.univ = dirEdges.card := by
              dsimp only [totalDegIn, degIn, neighborsIn, dirEdges]
              have h1 : ∀ a : Fin m,
                  (Finset.univ.filter fun b : Fin m => (G.adj a b).isSome).card =
                    ∑ b : Fin m, if (G.adj a b).isSome then 1 else 0 := fun a => by
                rw [Finset.sum_boole]; simp
              simp_rw [h1]
              rw [← Fintype.sum_prod_type', Finset.sum_boole]
              simp
            rw [htot_eq]
            let uEdges : Fin m → Finset (Fin m × Fin m) := fun u =>
              (C.pairMatching u).edges ∪ (C.pairMatching u).edges.image Prod.swap
            have hdisj_u : (S : Set (Fin m)).PairwiseDisjoint uEdges := by
              intro u₁ hu₁ u₂ hu₂ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              have h1 : (p.1, p.2) ∈ (C.pairMatching u₁).edges ∨ (p.2, p.1) ∈ (C.pairMatching u₁).edges := by
                rcases Finset.mem_union.mp hp1 with ha | hb
                · exact Or.inl ha
                · obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hb
                  have hsw : (p.2, p.1) = q := by rw [← hqeq]; rfl
                  exact Or.inr (hsw ▸ hq)
              have h2 : (p.1, p.2) ∈ (C.pairMatching u₂).edges ∨ (p.2, p.1) ∈ (C.pairMatching u₂).edges := by
                rcases Finset.mem_union.mp hp2 with ha | hb
                · exact Or.inl ha
                · obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hb
                  have hsw : (p.2, p.1) = q := by rw [← hqeq]; rfl
                  exact Or.inr (hsw ▸ hq)
              exact hne (huniq p.1 p.2 u₁ u₂ hu₁ hu₂ h1 h2)
            have hsub_dir : S.biUnion uEdges ⊆ dirEdges := by
              intro p hp
              obtain ⟨u, huS, hpu⟩ := Finset.mem_biUnion.mp hp
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
              have hex : ∃ u' ∈ S, (p.1, p.2) ∈ (C.pairMatching u').edges ∨
                  (p.2, p.1) ∈ (C.pairMatching u').edges := by
                refine ⟨u, huS, ?_⟩
                rcases Finset.mem_union.mp hpu with ha | hb
                · exact Or.inl ha
                · obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hb
                  have hsw : (p.2, p.1) = q := by rw [← hqeq]; rfl
                  exact Or.inr (hsw ▸ hq)
              simp [G, edgeCol, hex]
            have hu_card : ∀ u ∈ S, 2 * C.pairMinMatch ≤ (uEdges u).card := by
              intro u hu
              have hdisj_sw : Disjoint (C.pairMatching u).edges ((C.pairMatching u).edges.image Prod.swap) := by
                rw [Finset.disjoint_left]
                intro p hp1 hp2
                obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hp2
                have hsw : p = (q.2, q.1) := hqeq.symm
                by_cases hpq : p = q
                · exact (C.pairMatching u).loopless q hq (Prod.mk.inj (hpq.symm.trans hsw)).1
                · exact ((C.pairMatching u).disjoint_endpoints p hp1 q hq hpq).2.1 (Prod.mk.inj hsw).1
              rw [Finset.card_union_of_disjoint hdisj_sw,
                Finset.card_image_of_injective _ Prod.swap_injective]
              have hne : u ≠ C.base := fun h => hbase_not (h ▸ hu)
              have := C.pair_matching_size u hne
              omega
            calc 2 * (S.card * C.pairMinMatch)
                = S.card * (2 * C.pairMinMatch) := by ring
              _ = ∑ _u ∈ S, (2 * C.pairMinMatch) := by simp
              _ ≤ ∑ u ∈ S, (uEdges u).card := Finset.sum_le_sum hu_card
              _ = (S.biUnion uEdges).card := (Finset.card_biUnion hdisj_u).symm
              _ ≤ dirEdges.card := Finset.card_le_card hsub_dir
          have havg : (6 * h) * (Finset.univ : Finset (Fin m)).card ≤ totalDegIn G Finset.univ := by
            rw [Finset.card_univ, Fintype.card_fin]
            have h6 : (6 * h) * m = 2 * (3 * m * h) := by ring
            omega
          obtain ⟨W', _, hW'ne, hW'deg⟩ := exists_min_degree_subgraph G (6 * h) (by omega)
            Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ havg
          have hW'card_lt : W'.card < 2 ^ h := by
            have h1 : W'.card ≤ m := le_trans (Finset.card_le_univ W') (by simp)
            have h2 : m < 2 ^ h := Nat.lt_pow_succ_log_self (by decide) m
            omega
          obtain ⟨v₀, p₁, p₂, hp₁, hp₂, hend, hdiff⟩ :=
            proper_colored_high_degree_rainbow_eulerian G W' hW'ne h (by omega) hW'card_lt
              (fun z hz => by have := hW'deg z hz; omega)
          have hedge_eq : ∀ a b u : Fin m, G.adj a b = some u → u ∈ S ∧ w u = w a + w b := by
            intro a b u hadj
            dsimp only [G, edgeCol] at hadj
            by_cases hex : ∃ u ∈ S, (a, b) ∈ (C.pairMatching u).edges ∨ (b, a) ∈ (C.pairMatching u).edges
            · simp only [hex, ↓reduceDIte, Option.some.injEq] at hadj
              rw [← hadj]
              refine ⟨(Classical.choose_spec hex).1, ?_⟩
              rcases (Classical.choose_spec hex).2 with h1 | h2
              · exact hw_eq _ (Classical.choose_spec hex).1 (a, b) h1
              · rw [hw_eq _ (Classical.choose_spec hex).1 (b, a) h2, add_comm]
            · simp only [hex, ↓reduceDIte, reduceCtorEq] at hadj
          have hwalk1 := mem_rainbowWalks.mp hp₁
          have hwalk2 := mem_rainbowWalks.mp hp₂
          have hsum1 : ∑ j ∈ Finset.univ.image p₁.2, w j = w v₀ + w (p₁.1 (Fin.last h)) := by
            rw [Finset.sum_image (fun a _ b _ hab => hwalk1.2.2.2 hab),
              rainbowWalk_zmod2_telescope w p₁.1 p₁.2
                (fun j => (hedge_eq _ _ _ (hwalk1.2.2.1 j)).2), hwalk1.1]
          have hsum2 : ∑ j ∈ Finset.univ.image p₂.2, w j = w v₀ + w (p₂.1 (Fin.last h)) := by
            rw [Finset.sum_image (fun a _ b _ hab => hwalk2.2.2.2 hab),
              rainbowWalk_zmod2_telescope w p₂.1 p₂.2
                (fun j => (hedge_eq _ _ _ (hwalk2.2.2.1 j)).2), hwalk2.1]
          let A₁ := Finset.univ.image p₁.2
          let A₂ := Finset.univ.image p₂.2
          let U := symmDiff A₁ A₂
          have hUsub : U ⊆ S := by
            intro u hu
            have hA1S : A₁ ⊆ S := fun x hx => by
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
              exact (hedge_eq _ _ _ (hwalk1.2.2.1 j)).1
            have hA2S : A₂ ⊆ S := fun x hx => by
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
              exact (hedge_eq _ _ _ (hwalk2.2.2.1 j)).1
            rcases Finset.mem_symmDiff.mp hu with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hA1S h1
            · exact hA2S h2
          have hUne : U.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hempty
            exact hdiff (symmDiff_eq_bot.mp hempty)
          have hUzero : ∑ j ∈ U, w j = 0 := by
            have hsd : ∑ j ∈ A₁ \ A₂, w j + ∑ j ∈ A₁ ∩ A₂, w j = ∑ j ∈ A₁, w j := by
              have h1 := Finset.sum_sdiff (f := w)
                (Finset.inter_subset_left (s₁ := A₁) (s₂ := A₂))
              rwa [Finset.sdiff_inter_self_left] at h1
            have hsd2 : ∑ j ∈ A₂ \ A₁, w j + ∑ j ∈ A₂ ∩ A₁, w j = ∑ j ∈ A₂, w j := by
              have h1 := Finset.sum_sdiff (f := w)
                (Finset.inter_subset_left (s₁ := A₂) (s₂ := A₁))
              rwa [Finset.sdiff_inter_self_left] at h1
            have hU_eq : U = (A₁ \ A₂) ∪ (A₂ \ A₁) := rfl
            rw [hU_eq, Finset.sum_union disjoint_sdiff_sdiff]
            have hinter : A₁ ∩ A₂ = A₂ ∩ A₁ := Finset.inter_comm A₁ A₂
            have heq_sums : ∑ j ∈ A₁, w j = ∑ j ∈ A₂, w j := by rw [hsum1, hsum2, hend]
            funext a
            have h1a := congrFun hsd a
            have h2a := congrFun hsd2 a
            have heqa := congrFun heq_sums a
            rw [← hinter] at h2a
            simp only [Pi.add_apply, Pi.zero_apply] at h1a h2a ⊢
            have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
            have hca := h2 (∑ j ∈ A₁ ∩ A₂, w j a)
            have hcb := h2 (∑ j ∈ A₂, w j a)
            have hsum_apply : ∀ (T : Finset (Fin m)), (∑ j ∈ T, w j) a = ∑ j ∈ T, w j a :=
              fun T => Finset.sum_apply a T w
            rw [hsum_apply, hsum_apply] at h1a h2a heqa ⊢
            rw [hsum_apply] at h1a h2a
            linear_combination h1a + h2a + heqa - hca + hcb
          exact minSupportRep_no_zero_subsum hSmin hUsub hUne hUzero
      exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSle⟩, hSmin.1⟩
    calc W.card ≤ ((lowDegSubsets m R).image (fun S => ∑ j ∈ S, w j)).card := Finset.card_le_card hsub
      _ ≤ (lowDegSubsets m R).card := Finset.card_image_le
      _ ≤ (m + 1) ^ R := lowDegSubsets_card_le m R
  exact le_trans hW_ge hW_le

/-- **Alrabiah–Guruswami Covering-Radius Exponential `3`-LCC Bound
(`ag24_3lcc_covering_radius_rainbow_lb`, `doi:10.1137/24M1718524`):**
For any `Linear3LCC n m` whose dual covering radius is bounded by `R` (e.g.
`R = C * (Nat.log 2 m + 1) * (Nat.log 2 (Nat.log 2 m + 2) + 1)` via rainbow-cycle coset-leader
reduction), the dimension satisfies `2 ^ n ≤ (m + 1) ^ R`, i.e., `m + 1 ≥ 2 ^ (n / R)`. -/
theorem ag24_3lcc_covering_radius_rainbow_lb {n m R : Nat} (C : Linear3LCC n m)
    (hcov : ∀ w : Fin n → ZMod 2, ∃ S : Finset (Fin m), S.card ≤ R ∧ ∑ j ∈ S, C.col j = w) :
    2 ^ n ≤ (m + 1) ^ R ∧ (1 ≤ R → 2 ^ (n / R) ≤ m + 1) := by
  have h1 := dual_covering_radius_volumetric_lb C.toBinarySpanningCode hcov
  refine ⟨h1, fun hR => ?_⟩
  by_contra hlt
  push Not at hlt
  have hle : m + 1 < 2 ^ (n / R) := hlt
  have hpow : (m + 1) ^ R < (2 ^ (n / R)) ^ R := Nat.pow_lt_pow_left hle (by omega)
  rw [← pow_mul] at hpow
  have hdiv : (n / R) * R ≤ n := Nat.div_mul_le_self n R
  have hmono : 2 ^ ((n / R) * R) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hdiv
  omega

/-! ## Section 3: Kothari–Manohar Kikuchi Graphs & Spectral Trace-Moment Bounds -/

/-- Set of all `ℓ`-element subsets of `Fin m` (vertices of the level-`ℓ` Kikuchi graph). -/
abbrev KikuchiVert (m ℓ : Nat) := {A : Finset (Fin m) // A.card = ℓ}

/-- **Level-`ℓ` Even-Arity `4`-XOR Kikuchi Matrix (`kikuchi4Mat`, Kothari–Manohar
`arXiv:2311.00558`, `arXiv:2404.06513`):**
Symmetric `0`-`1` adjacency matrix on `KikuchiVert m ℓ` connecting `A` and `B` iff
`symmDiff A B ∈ H` and `(A ∩ symmDiff A B).card = 2`. -/
def kikuchi4Mat (m ℓ : Nat) (H : Finset (Finset (Fin m))) :
    Matrix (KikuchiVert m ℓ) (KikuchiVert m ℓ) ℚ :=
  Matrix.of fun A B =>
    if symmDiff A.1 B.1 ∈ H ∧ (A.1 ∩ symmDiff A.1 B.1).card = 2 then 1 else 0

/-- `kikuchi4Mat m ℓ H` is symmetric whenever every hyperedge `e ∈ H` has cardinality `4`. -/
theorem kikuchi4Mat_isSymm (m ℓ : Nat) (H : Finset (Finset (Fin m)))
    (h4 : ∀ e ∈ H, e.card = 4) : (kikuchi4Mat m ℓ H).IsSymm := by
  ext A B
  simp only [Matrix.transpose_apply, kikuchi4Mat, Matrix.of_apply]
  have hsd : symmDiff B.1 A.1 = symmDiff A.1 B.1 := symmDiff_comm B.1 A.1
  rw [hsd]
  by_cases hmem : symmDiff A.1 B.1 ∈ H
  · have hpart : (A.1 ∩ symmDiff A.1 B.1).card + (B.1 ∩ symmDiff A.1 B.1).card =
        (symmDiff A.1 B.1).card := by
      have hdisj : Disjoint (A.1 ∩ symmDiff A.1 B.1) (B.1 ∩ symmDiff A.1 B.1) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have hA := (Finset.mem_inter.mp h1).1
        have hB := (Finset.mem_inter.mp h2).1
        have hsdx := (Finset.mem_inter.mp h1).2
        rcases Finset.mem_symmDiff.mp hsdx with ⟨_, hnb⟩ | ⟨_, hna⟩
        · exact hnb hB
        · exact hna hA
      have hunion : (A.1 ∩ symmDiff A.1 B.1) ∪ (B.1 ∩ symmDiff A.1 B.1) = symmDiff A.1 B.1 := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard4 := h4 _ hmem
    have hiff : (B.1 ∩ symmDiff A.1 B.1).card = 2 ↔ (A.1 ∩ symmDiff A.1 B.1).card = 2 := by omega
    simp [hmem, hiff]
  · simp [hmem]

/-- `ℓ`-lifted `{±1}` codeword vector `x^{⊗ℓ}(A) = ∏_{i ∈ A} (-1)^{x_i}` on `KikuchiVert m ℓ`. -/
def kikuchiLiftVec {m ℓ : Nat} (x : Fin m → Bool) (A : KikuchiVert m ℓ) : ℚ :=
  ∏ i ∈ A.1, signRat (x i)

/-- Product of `kikuchiLiftVec x A` and `kikuchiLiftVec x B` equals `∏_{i ∈ symmDiff A B} (-1)^{x_i}`. -/
theorem kikuchiLiftVec_mul {m ℓ : Nat} (x : Fin m → Bool) (A B : KikuchiVert m ℓ) :
    kikuchiLiftVec x A * kikuchiLiftVec x B = ∏ i ∈ symmDiff A.1 B.1, signRat (x i) := by
  dsimp only [kikuchiLiftVec]
  have hA : ∏ i ∈ A.1, signRat (x i) =
      (∏ i ∈ A.1 \ B.1, signRat (x i)) * ∏ i ∈ A.1 ∩ B.1, signRat (x i) := by
    have h1 := Finset.prod_sdiff (f := fun i => signRat (x i))
      (Finset.inter_subset_left (s₁ := A.1) (s₂ := B.1))
    rw [Finset.sdiff_inter_self_left] at h1
    exact h1.symm
  have hB : ∏ i ∈ B.1, signRat (x i) =
      (∏ i ∈ B.1 \ A.1, signRat (x i)) * ∏ i ∈ B.1 ∩ A.1, signRat (x i) := by
    have h1 := Finset.prod_sdiff (f := fun i => signRat (x i))
      (Finset.inter_subset_left (s₁ := B.1) (s₂ := A.1))
    rw [Finset.sdiff_inter_self_left] at h1
    exact h1.symm
  have hsq : (∏ i ∈ A.1 ∩ B.1, signRat (x i)) * (∏ i ∈ A.1 ∩ B.1, signRat (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => signRat_mul_self (x i)
  rw [hA, hB, Finset.inter_comm B.1 A.1]
  have hsd : symmDiff A.1 B.1 = (A.1 \ B.1) ∪ (B.1 \ A.1) := rfl
  rw [hsd, Finset.prod_union disjoint_sdiff_sdiff]
  calc (∏ i ∈ A.1 \ B.1, signRat (x i)) * (∏ i ∈ A.1 ∩ B.1, signRat (x i)) *
        ((∏ i ∈ B.1 \ A.1, signRat (x i)) * (∏ i ∈ A.1 ∩ B.1, signRat (x i)))
      = (∏ i ∈ A.1 \ B.1, signRat (x i)) * (∏ i ∈ B.1 \ A.1, signRat (x i)) *
        ((∏ i ∈ A.1 ∩ B.1, signRat (x i)) * (∏ i ∈ A.1 ∩ B.1, signRat (x i))) := by ring
    _ = (∏ i ∈ A.1 \ B.1, signRat (x i)) * (∏ i ∈ B.1 \ A.1, signRat (x i)) * 1 := by rw [hsq]
    _ = _ := mul_one _

/-- **Codeword-Lift Exact Rayleigh Identity (`kikuchi4_codeword_lift_rayleigh`):**
For every codeword `x : Fin m → Bool` satisfying every `4`-XOR parity check `e ∈ H`
(`∏_{i ∈ e} (-1)^{x_i} = 1`), the lifted vector `x^{⊗ℓ}` attains the exact total edge count of
`kikuchi4Mat m ℓ H`. -/
theorem kikuchi4_codeword_lift_rayleigh {m ℓ : Nat} (H : Finset (Finset (Fin m)))
    (x : Fin m → Bool) (hx : ∀ e ∈ H, ∏ i ∈ e, signRat (x i) = 1) :
    ∑ A : KikuchiVert m ℓ, ∑ B : KikuchiVert m ℓ,
        kikuchiLiftVec x A * kikuchi4Mat m ℓ H A B * kikuchiLiftVec x B =
      ∑ A : KikuchiVert m ℓ, ∑ B : KikuchiVert m ℓ, kikuchi4Mat m ℓ H A B := by
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  dsimp only [kikuchi4Mat, Matrix.of_apply]
  split_ifs with hcond
  · have hmul : kikuchiLiftVec x A * 1 * kikuchiLiftVec x B =
        kikuchiLiftVec x A * kikuchiLiftVec x B := by ring
    rw [hmul, kikuchiLiftVec_mul, hx _ hcond.1]
  · ring

/-- Uniform row-`ℓ₁` norm bound on an `N × N` rational matrix: `∀ a, ∑ b, |M a b| ≤ D`. -/
def RowL1Bound {N : Nat} (M : Matrix (Fin N) (Fin N) ℚ) (D : ℚ) : Prop :=
  ∀ a : Fin N, ∑ b : Fin N, |M a b| ≤ D

/-- Row-`ℓ₁` bound for the identity matrix (`D = 1`). -/
theorem rowL1Bound_one (N : Nat) : RowL1Bound (1 : Matrix (Fin N) (Fin N) ℚ) 1 := by
  intro a
  have hterm : ∀ b : Fin N, |(1 : Matrix (Fin N) (Fin N) ℚ) a b| = if a = b then 1 else 0 := by
    intro b
    simp [Matrix.one_apply]
    split_ifs <;> norm_num
  simp_rw [hterm]
  simp

/-- Row-`ℓ₁` bounds are submultiplicative under matrix multiplication. -/
theorem rowL1Bound_mul {N : Nat} {A B : Matrix (Fin N) (Fin N) ℚ} {D₁ D₂ : ℚ}
    (_hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hA : RowL1Bound A D₁) (hB : RowL1Bound B D₂) :
    RowL1Bound (A * B) (D₁ * D₂) := by
  intro a
  calc ∑ b : Fin N, |(A * B) a b|
      = ∑ b : Fin N, |∑ c : Fin N, A a c * B c b| := rfl
    _ ≤ ∑ b : Fin N, ∑ c : Fin N, |A a c * B c b| :=
        Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c : Fin N, ∑ b : Fin N, |A a c| * |B c b| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => abs_mul _ _
    _ = ∑ c : Fin N, |A a c| * ∑ b : Fin N, |B c b| := by
        refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ c : Fin N, |A a c| * D₂ :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hB c) (abs_nonneg _)
    _ = (∑ c : Fin N, |A a c|) * D₂ := (Finset.sum_mul _ _ _).symm
    _ ≤ D₁ * D₂ := mul_le_mul_of_nonneg_right (hA a) hD₂

/-- Row-`ℓ₁` bound for a finite list product of matrices with uniform bound `D ≥ 0`. -/
theorem rowL1Bound_listProd {N : Nat} {D : ℚ} (hD : 0 ≤ D) :
    ∀ L : List (Matrix (Fin N) (Fin N) ℚ),
      (∀ A ∈ L, RowL1Bound A D) → RowL1Bound L.prod (D ^ L.length)
  | [], _ => by simpa using rowL1Bound_one N
  | A :: As, h => by
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact rowL1Bound_mul hD (pow_nonneg hD _) (h A List.mem_cons_self)
        (rowL1Bound_listProd hD As fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- Every matrix with `RowL1Bound M D` satisfies `M.trace ≤ N * D`. -/
theorem trace_le_of_rowL1Bound {N : Nat} {M : Matrix (Fin N) (Fin N) ℚ} {D : ℚ}
    (hM : RowL1Bound M D) :
    M.trace ≤ (N : ℚ) * D := by
  have hdiag : ∀ a : Fin N, M a a ≤ D := fun a =>
    calc M a a ≤ |M a a| := le_abs_self _
      _ ≤ ∑ b : Fin N, |M a b| :=
          Finset.single_le_sum (f := fun b => |M a b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      _ ≤ D := hM a
  calc M.trace = ∑ a : Fin N, M a a := rfl
    _ ≤ ∑ _a : Fin N, D := Finset.sum_le_sum fun a _ => hdiag a
    _ = (N : ℚ) * D := by simp

/-- **Kothari–Manohar Signed Kikuchi Matrix Spectral Trace-Moment Bound
(`kikuchi_signed_trace_moment_bound`, `arXiv:2311.00558`, `arXiv:2404.06513`):**
For any `k`-indexed family of `N × N` Kikuchi matrices `A : Fin k → Matrix (Fin N) (Fin N) ℚ`
with uniform row-`ℓ₁` degree bound `D ≥ 0`, every `2 t`-th expected trace moment satisfies
`E_{x ∈ {±1}^k}[Tr((∑_i (-1)^{x_i} A_i)^{2 t})] ≤ N · (2 t k)^t · D^{2 t}`. -/
theorem kikuchi_signed_trace_moment_bound {N k : Nat} {D : ℚ} (hD : 0 ≤ D)
    (A : Fin k → Matrix (Fin N) (Fin N) ℚ) (hA : ∀ i : Fin k, RowL1Bound (A i) D) (t : Nat) :
    (∑ x : Fin k → Bool, ((∑ i : Fin k, signRat (x i) • A i) ^ (2 * t)).trace) / (2 ^ k : ℚ) ≤
      (N : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t * D ^ (2 * t) := by
  have h2pos : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
  have h2ne : (2 ^ k : ℚ) ≠ 0 := ne_of_gt h2pos
  have hexp :
      ∑ x : Fin k → Bool, ((∑ i : Fin k, signRat (x i) • A i) ^ (2 * t)).trace =
        ∑ seq : Fin (2 * t) → Fin k,
          (∑ x : Fin k → Bool, ∏ a : Fin (2 * t), signRat (x (seq a))) *
            ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace := by
    have hx : ∀ x : Fin k → Bool,
        ((∑ i : Fin k, signRat (x i) • A i) ^ (2 * t)).trace =
          ∑ seq : Fin (2 * t) → Fin k,
            (∏ a : Fin (2 * t), signRat (x (seq a))) *
              ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace := by
      intro x
      rw [matrix_sum_pow_expand (fun i => signRat (x i)) A (2 * t), Matrix.trace_sum]
      refine Finset.sum_congr rfl fun seq _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul]
    simp_rw [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun seq _ => ?_
    rw [← Finset.sum_mul]
  rw [hexp]
  have hfilt :
      ∑ seq : Fin (2 * t) → Fin k,
        (∑ x : Fin k → Bool, ∏ a : Fin (2 * t), signRat (x (seq a))) *
          ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace =
        (2 ^ k : ℚ) * ∑ seq ∈ evenMultiplicitySeqs t k,
          ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace := by
    simp_rw [sum_prod_signRat_eq]
    rw [Finset.mul_sum]
    have hite :
        ∀ seq : Fin (2 * t) → Fin k,
          (if ∀ c : Fin k, Even (Finset.univ.filter fun a : Fin (2 * t) => seq a = c).card
           then (2 ^ k : ℚ) else 0) *
            ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace =
          if seq ∈ evenMultiplicitySeqs t k then
            (2 ^ k : ℚ) * ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace
          else 0 := by
      intro seq
      simp only [evenMultiplicitySeqs, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hfilt, mul_div_cancel_left₀ _ h2ne]
  have htr_le :
      ∀ seq ∈ evenMultiplicitySeqs t k,
        ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace ≤ (N : ℚ) * D ^ (2 * t) := by
    intro seq _
    have hrb := rowL1Bound_listProd hD (List.ofFn fun a : Fin (2 * t) => A (seq a)) (fun M hM => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hM
      exact hA (seq a))
    rw [List.length_ofFn] at hrb
    exact trace_le_of_rowL1Bound hrb
  calc ∑ seq ∈ evenMultiplicitySeqs t k,
        ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace
      ≤ ∑ _seq ∈ evenMultiplicitySeqs t k, ((N : ℚ) * D ^ (2 * t)) := Finset.sum_le_sum htr_le
    _ = ((evenMultiplicitySeqs t k).card : ℚ) * ((N : ℚ) * D ^ (2 * t)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((2 * t) ^ t * k ^ t : Nat) : ℚ) * ((N : ℚ) * D ^ (2 * t)) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hD _))
        exact_mod_cast evenMultiplicitySeqs_card_le t k
    _ = (N : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t * D ^ (2 * t) := by
        push_cast; rw [mul_pow]; ring

/-- **Kikuchi Spectral Refutation Inequality (`kikuchi_spectral_refutation_bound`):**
Combining `kikuchi_signed_trace_moment_bound` with `quadForm_pow_two_pow_le_trace` and
`avg_pow_two_pow_le` proves that for any symmetric Kikuchi matrices `A_1, …, A_k` of row-`ℓ₁`
norm `≤ D` and any family of lifted vectors `w x : Fin N → ℚ` with `vecNormSq (w x) = N`, the
mean normalized Rayleigh quotient `R = E_x[w(x)ᵀ K(x) w(x) / N]` satisfies
`R^{2 t} ≤ N · (2 t k)^t · D^{2 t}` for every `t = 2^{r - 1}` (`1 ≤ r`). -/
theorem kikuchi_spectral_refutation_bound {N k : Nat} (hN : 1 ≤ N) {D : ℚ} (hD : 0 ≤ D)
    (A : Fin k → Matrix (Fin N) (Fin N) ℚ)
    (hSymm : ∀ i : Fin k, (A i).IsSymm)
    (hA : ∀ i : Fin k, RowL1Bound (A i) D)
    (w : (Fin k → Bool) → (Fin N → ℚ)) (hw : ∀ x, vecNormSq (w x) = (N : ℚ))
    (R : ℚ) (hRnn : 0 ≤ R)
    (hR : R ≤ (∑ x : Fin k → Bool,
        quadForm (∑ i : Fin k, signRat (x i) • A i) (w x) / (N : ℚ)) / (2 ^ k : ℚ))
    (r : Nat) (hr : 1 ≤ r) :
    let t := 2 ^ (r - 1)
    R ^ (2 * t) ≤ (N : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t * D ^ (2 * t) := by
  intro t
  have h2t : 2 * t = 2 ^ r := by
    cases r with
    | zero => omega
    | succ s => simp [t, pow_succ]; ring
  have hNQ : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let K : (Fin k → Bool) → Matrix (Fin N) (Fin N) ℚ := fun x =>
    ∑ i : Fin k, signRat (x i) • A i
  have hKsymm : ∀ x, (K x).IsSymm := fun x => by
    ext u v
    simp only [K, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsym := congrFun (congrFun (hSymm i) u) v
    dsimp only [Matrix.transpose_apply] at hsym
    rw [hsym]
  have h1 : R ^ (2 ^ r) ≤
      (∑ x : Fin k → Bool, (quadForm (K x) (w x) / (N : ℚ)) ^ (2 ^ r)) / (2 ^ k : ℚ) := by
    have hpow := pow_le_pow_left₀ hRnn hR (2 ^ r)
    have havg := avg_pow_two_pow_le (fun x => quadForm (K x) (w x) / (N : ℚ)) r hr
    have hcard : (Fintype.card (Fin k → Bool) : ℚ) = (2 ^ k : ℚ) := by simp
    rw [hcard] at havg
    exact le_trans hpow havg
  have h2 :
      (∑ x : Fin k → Bool, (quadForm (K x) (w x) / (N : ℚ)) ^ (2 ^ r)) / (2 ^ k : ℚ) ≤
        (∑ x : Fin k → Bool, ((K x) ^ (2 ^ r)).trace) / (2 ^ k : ℚ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Finset.sum_le_sum fun x _ => ?_
    have hq := quadForm_pow_two_pow_le_trace (hKsymm x) (w x) r hr
    rw [hw x] at hq
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hNQ _)).mpr (by linarith)
  have h3 := kikuchi_signed_trace_moment_bound hD A hA t
  rw [h2t]
  exact le_trans h1 (le_trans h2 (by rw [← h2t]; exact h3))

/-- **Bipartite `3`-XOR Kikuchi Monochromatic Degree Bound (`kikuchi3_matching_rowL1_le`):**
For any vertex-disjoint triple matching `M : TripleMatching m` and any `ℓ`-subset `A ⊆ Fin m`,
at most `ℓ` triples `e ∈ M.triples` intersect `A` non-trivially (in particular, at most `ℓ`
satisfy `(A ∩ e).card = 1`). -/
theorem kikuchi3_matching_rowL1_le {m ℓ : Nat} (M : TripleMatching m) (A : Finset (Fin m))
    (hA : A.card = ℓ) :
    (M.triples.filter fun e => (A ∩ e).card = 1).card ≤ ℓ := by
  classical
  let hit := M.triples.filter fun e => (A ∩ e).card = 1
  have hex : ∀ e ∈ hit, ∃ a ∈ A, a ∈ e := by
    intro e he
    have hc : (A ∩ e).card = 1 := (Finset.mem_filter.mp he).2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ e).card)
    exact ⟨a, (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
  change hit.card ≤ ℓ
  by_cases hhit0 : hit = ∅
  · rw [hhit0]; simp
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hhit0
    obtain ⟨a₀, _, _⟩ := hex e₀ he₀
    let pick : Finset (Fin m) → Fin m := fun e =>
      if h : e ∈ hit then Classical.choose (hex e h) else a₀
    have hcard : hit.card ≤ A.card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro e he
        have he' : e ∈ hit := Finset.mem_coe.mp he
        simp only [Finset.mem_coe, pick, he', ↓reduceDIte]
        exact (Classical.choose_spec (hex e he')).1
      · intro e₁ he₁ e₂ he₂ heq
        have he₁' : e₁ ∈ hit := Finset.mem_coe.mp he₁
        have he₂' : e₂ ∈ hit := Finset.mem_coe.mp he₂
        simp only [pick, he₁', he₂', ↓reduceDIte] at heq
        have ha1 : Classical.choose (hex e₁ he₁') ∈ e₁ := (Classical.choose_spec (hex e₁ he₁')).2
        have ha2 : Classical.choose (hex e₁ he₁') ∈ e₂ := heq ▸ (Classical.choose_spec (hex e₂ he₂')).2
        by_contra hne
        have hdisj := M.pairwise_disjoint e₁ (Finset.mem_filter.mp he₁').1
          e₂ (Finset.mem_filter.mp he₂').1 hne
        exact Finset.disjoint_left.mp hdisj ha1 ha2
    omega

/-! ## Section 4: Concrete Finite Witness Graphs & `3`-LDC vs. `3`-LCC Sharpness Contrast -/

/-- Proper `3`-edge-coloring of the complete graph `K_4` on `Fin 4` (colors in `Fin 3`). -/
def k4ProperColoring : ProperEdgeColoredGraph (Fin 4) (Fin 3) where
  adj u v :=
    if u = v then none
    else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then some 0
    else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then some 1
    else some 2
  symm := by decide
  loopless := by decide
  proper := by decide

/-- Concrete `decide`-verified rainbow `3`-cycle `0 —(0)— 1 —(2)— 2 —(1)— 0` in `k4ProperColoring`. -/
theorem witness_k4_proper_coloring_rainbow_cycle :
    k4ProperColoring.adj 0 1 = some 0 ∧
    k4ProperColoring.adj 1 2 = some 2 ∧
    k4ProperColoring.adj 2 0 = some 1 ∧
    ((0 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 1) := by
  decide

/-- Concrete Hadamard `RM(1, 3)` columns (`m = 8`, `n = 4`): `col j = (1, j₀, j₁, j₂) ∈ (ZMod 2)^4`. -/
def hadamard8Col (j : Fin 8) : Fin 4 → ZMod 2 := fun i =>
  match i.val with
  | 0 => 1
  | 1 => if Nat.testBit j.val 0 then 1 else 0
  | 2 => if Nat.testBit j.val 1 then 1 else 0
  | _ => if Nat.testBit j.val 2 then 1 else 0

/-- Concrete `decide`-verified Hadamard `RM(1, 3)` (`m = 8, n = 4`) `Design3LCC` witness:
for every `u ≠ 0` and every `a : Fin 8`, `col u + col 0 = col a + col (a ⊕ u)` (`3` disjoint
pairs avoiding `{0, u}` per coordinate). -/
theorem witness_hadamard8_design3lcc :
    (∀ u : Fin 8, u ≠ 0 → ∀ a : Fin 8,
      hadamard8Col u + hadamard8Col 0 =
        hadamard8Col a + hadamard8Col ⟨a.val ^^^ u.val, by fin_cases u <;> fin_cases a <;> decide⟩) ∧
    (∀ u : Fin 8, u ≠ 0 →
      (Finset.univ.filter fun a : Fin 8 => a ≠ 0 ∧ a ≠ u).card = 6) := by
  decide

/-- Concrete `decide`-verified level-`2` Kikuchi graph on `m = 4` (`1` hyperedge `{0, 1, 2, 3}`):
`6` directed edges (`C(4, 2) = 6`), and every even-parity codeword `x : Fin 4 → Bool` achieves
exact lifted Rayleigh sum `= 6`. -/
theorem witness_kikuchi4_level2_codeword_lift :
    let H : Finset (Finset (Fin 4)) := {Finset.univ}
    (∑ A : KikuchiVert 4 2, ∑ B : KikuchiVert 4 2, kikuchi4Mat 4 2 H A B) = 6 ∧
    (∀ x : Fin 4 → Bool, (∏ i : Fin 4, signRat (x i) = 1) →
      (∑ A : KikuchiVert 4 2, ∑ B : KikuchiVert 4 2,
        kikuchiLiftVec x A * kikuchi4Mat 4 2 H A B * kikuchiLiftVec x B) = 6) := by
  have hsum6 : (∑ A : KikuchiVert 4 2, ∑ B : KikuchiVert 4 2,
      kikuchi4Mat 4 2 ({Finset.univ} : Finset (Finset (Fin 4))) A B) = 6 := by
    have hrow : ∀ A : KikuchiVert 4 2,
        (∑ B : KikuchiVert 4 2,
          kikuchi4Mat 4 2 ({Finset.univ} : Finset (Finset (Fin 4))) A B) = 1 := by
      intro A
      let Acomp : KikuchiVert 4 2 :=
        ⟨Finset.univ \ A.1, by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A.1), Finset.card_univ, Fintype.card_fin, A.2]⟩
      rw [Finset.sum_eq_single Acomp]
      · dsimp only [kikuchi4Mat, Matrix.of_apply, Acomp]
        have hsd : symmDiff A.1 (Finset.univ \ A.1) = Finset.univ := by
          ext i; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_univ, true_and]
          by_cases h : i ∈ A.1 <;> simp [h]
        simp only [hsd, Finset.mem_singleton_self, Finset.inter_univ, A.2, and_self, ↓reduceIte]
      · intro B _ hne
        dsimp only [kikuchi4Mat, Matrix.of_apply]
        split_ifs with hcond
        · exfalso
          have hsd : symmDiff A.1 B.1 = Finset.univ := Finset.mem_singleton.mp hcond.1
          apply hne
          apply Subtype.ext
          ext i
          simp only [Acomp, Finset.mem_sdiff, Finset.mem_univ, true_and]
          have hi : i ∈ symmDiff A.1 B.1 := by rw [hsd]; exact Finset.mem_univ i
          rw [Finset.mem_symmDiff] at hi
          by_cases hA : i ∈ A.1 <;> simp [hA] at hi ⊢ <;> exact hi
        · rfl
      · intro h; exact absurd (Finset.mem_univ Acomp) h
    simp_rw [hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ : Finset (KikuchiVert 4 2)).card = 6 := by
      have heq : (Finset.univ : Finset (KikuchiVert 4 2)).card =
          ((Finset.univ : Finset (Fin 4)).powersetCard 2).card := by
        refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
        · intro A _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro S hS
          exact ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    exact_mod_cast hcard
  refine ⟨hsum6, fun x hx => ?_⟩
  rw [kikuchi4_codeword_lift_rayleigh ({Finset.univ} : Finset (Finset (Fin 4))) x]
  · exact hsum6
  · intro e he
    rw [Finset.mem_singleton.mp he]
    exact hx

/-- **Sharpness Contrast (`3`-LDC Subexponential Escape vs. `3`-LCC Exponential Wall):**
Unites:
1. Efremenko's `3`-query subexponential MV-LDC over `𝔽_{512}` (`mvDimMod511 h ≤ (2 h + 1)^{73 √(2 h)}`,
   from `PNP.MatchingVectorBBR94CodesCore`);
2. Unconditional Rainbow-Cycle exponential lower bounds for binary linear `2`-LCCs and Design
   `3`-LCCs (`2^{n-1} ≤ (m + 1)^{3 m (log₂ m + 1) / M}`);
3. Alrabiah–Guruswami covering-radius exponential `3`-LCC bound (`2^n ≤ (m + 1)^R`);
4. Kothari–Manohar Kikuchi matrix spectral trace-moment bound and `3`-XOR matching degree bound. -/
theorem ldc3_escape_vs_lcc3_exponential_contrast :
    (efremenko511DecodePoly.support.card = 3 ∧
      ∀ h x i z, mvDecodeAt (bbr94Mod511MVFamily h) efremenko511DecodePoly
        (mvEncode (bbr94Mod511MVFamily h) gf512Alpha x) i z = x i) ∧
    (∀ {n m : Nat}, 1 ≤ m → ∀ C : Design3LCC n m, 1 ≤ C.pairMinMatch →
      2 ^ (n - 1) ≤ (m + 1) ^ (3 * m * (Nat.log 2 m + 1) / C.pairMinMatch)) ∧
    (∀ {n m R : Nat} (C : Linear3LCC n m),
      (∀ w : Fin n → ZMod 2, ∃ S : Finset (Fin m), S.card ≤ R ∧ ∑ j ∈ S, C.col j = w) →
      2 ^ n ≤ (m + 1) ^ R) ∧
    (∀ {N k : Nat} {D : ℚ}, 0 ≤ D →
      ∀ (A : Fin k → Matrix (Fin N) (Fin N) ℚ), (∀ i, RowL1Bound (A i) D) → ∀ t : Nat,
        (∑ x : Fin k → Bool, ((∑ i : Fin k, signRat (x i) • A i) ^ (2 * t)).trace) / (2 ^ k : ℚ) ≤
          (N : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t * D ^ (2 * t)) :=
  ⟨⟨by decide, fun h x i z => (efremenko_511_3query_mv_ldc_exact h x i z).2.2⟩,
   fun hm C hP => design_3lcc_exponential_lb_unconditional hm C hP,
   fun C hcov => (ag24_3lcc_covering_radius_rainbow_lb C hcov).1,
   fun hD A hA t => kikuchi_signed_trace_moment_bound hD A hA t⟩

end PNP.RainbowCycleKikuchi3LCCLB
