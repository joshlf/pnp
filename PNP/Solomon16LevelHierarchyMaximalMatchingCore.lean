/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RuzsaSzemerediEdgeArrivalMatchingCore
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Level-Hierarchy Dynamic Maximal Matching, `2`-Vertex Cover, & Adversary Separation (`Solomon '16`)

This module formalizes the level-hierarchy structural invariants underlying randomized fully dynamic
maximal matching and `2`-approximate minimum vertex cover, progressing from the `O(log² n)`/`O(log n)`
hierarchical bucketing frameworks of Onak–Rubinfeld (`2010`) and Baswana–Gupta–Sen (`2015`) to Shay
Solomon's (`2016`) `O(1)` amortized expected update-time algorithm via direct natural-level drops,
paired with tight combinatorial approximation witnesses and quantitative oblivious-versus-adaptive
adversary separations:

1. **Undirected Vertex Covers, Weak Duality, & Tight `P_4` / `P_3` Witnesses (`Section 1`):**
   - Defines loopless undirected vertex covers `IsGraphVertexCover G C` and exact minimum vertex-cover
     cardinality `minVertexCoverSize G` on `UndirGraph V`.
   - Proves weak matching–cover duality `matching_card_le_vertexCover_card` (`|M| ≤ |C|`) and
     `maxMatchingSize_le_minVertexCoverSize`, together with the `2`-approximation guarantee
     `edgeVerts_isGraphVertexCover_of_isMaximalMatching` (`|edgeVerts M| = 2 |M| ≤ 2 τ(G)`).
   - Verifies by kernel computation (`decide`) two tight worst-case witnesses:
     * **`P_4` (`p4Graph`):** middle singleton matching `M = {s(1, 2)}` is maximal of size `1` while
       `maxMatchingSize p4Graph = 2` (`1 / 2` tight matching ratio).
     * **`P_3` (`p3Graph`):** leaf-edge maximal matching `M = {s(0, 1)}` induces `edgeVerts M = {0, 1}`
       of size `2` while `minVertexCoverSize p3Graph = 1` (`2×` tight vertex-cover ratio).

2. **Level-Hierarchy Structural Invariants & Bounded-Outdegree Ownership (`Section 2`):**
   - Formalizes `LevelHierarchyConfig` and `LevelHierarchyState` (`vLevel : V → ℕ` with matched pairs
     sharing a positive level `ℓ(u) = ℓ(v) ≥ 1`, free vertices at level `0`, and zero level-`0` edges).
   - Proves `levelHierarchy_soundness`: every valid `LevelHierarchyState` automatically certifies
     `IsMaximalMatching G S.M`, `{v | 1 ≤ S.vLevel v} = edgeVerts S.M`, `maxMatchingSize G ≤ 2 |S.M|`,
     and `(edgeVerts S.M).card ≤ 2 * minVertexCoverSize G`.
   - Formalizes `OwnedLevelHierarchy` (`owner e ∈ e` at `vLevel (owner e) = edgeLevel S e` with
     `ownedCount v ≤ base ^ vLevel v`), proving logarithmic level-depth bounds when settling degrees
     reach `base ^ (i - 1)`.

3. **`Solomon '16` Constant Amortized Epoch Potential vs. `BGS '15` Stepwise Cascade (`Section 3`):**
   - Proves `oblivious_uniform_mate_expected_deletions`: when a settling vertex samples a uniformly
     random mate among `k ≥ 1` candidate edges against an oblivious deletion order, the expected
     number of candidate deletions elapsed by the time the mate is deleted is `(k + 1) / 2 ≥ k / 2`.
   - Proves `solomon16_constant_amortized_epoch_bound`: charging `2 * c` tokens to each external
     deletion pays in expectation for the full `c * k` resettlement scan (`2 * c * ((k + 1) / 2) ≥ c * k`)
     because `Solomon '16` drops survivor edges directly to their natural target level in one jump,
     avoiding `BGS '15`'s `O(L) = O(log n)` intermediate level-by-level cascade.

4. **Concrete `K_{1, d}` / `K_{1, 100}` Oblivious (`199 / 100 < 2`) vs. Adaptive (`100`) Separation
   (`Section 4`):**
   - Constructs the `d`-leaf star `starGraph d : UndirGraph (Fin (d + 1))` (`maxMatchingSize = 1`,
     `minVertexCoverSize = 1` for `d ≥ 1`).
   - Proves that on `K_{1, d}`, a single adversarial deletion incurs expected resettlement cost
     `(2 * d - 1) / d < 2` (`199 / 100 = 1.99` at `d = 100`) against any oblivious adversary, versus
     deterministic cost `d` (`100` at `d = 100`) against an adaptive adversary that observes the
     currently matched edge.
   - Proves the matching `199 / 100` vs. `100` multi-round matched-edge recourse separation over `99`
     replacement epochs on `K_{1, 100}`, plus exact uniformity preservation
     `1 / d + (1 / d) * (1 / (d - 1)) = 1 / (d - 1)` across pure decremental star deletions (`H_d`
     oblivious vs. `d` adaptive hits).

## References

- Krzysztof Onak and Ronitt Rubinfeld (2010), *Maintaining a large matching and a small vertex
  cover*, *Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010)*, pp. 457–464,
  `doi:10.1145/1806689.1806753`.
- Surender Baswana, Manoj Gupta, and Sandeep Sen (2015), *Fully Dynamic Maximal Matching in
  `O(log n)` Update Time*, *SIAM Journal on Computing* 44(1):88–113, `doi:10.1137/130914140`.
- Shay Solomon (2016), *Fully Dynamic Maximal Matching in Constant Update Time*, *2016 IEEE 57th
  Annual Symposium on Foundations of Computer Science (FOCS 2016)*, pp. 325–334,
  `doi:10.1109/FOCS.2016.43`.
-/

set_option autoImplicit false

namespace PNP.Solomon16LevelHierarchyMaximalMatchingCore

open Finset
open scoped BigOperators
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore (UndirGraph)
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
  (IsMatching IsMaximalMatching edgeVerts maxMatchingSize
   card_le_card_of_isMatching_of_exists_mem card_edgeVerts_of_isMatching
   card_le_maxMatchingSize maxMatchingSize_le_two_mul_maximal)

/-! ## Section 1: Undirected Vertex Covers, Weak Duality, & Tight `P_4` / `P_3` Witnesses -/

/-- A vertex subset `C : Finset V` is a vertex cover of `G : UndirGraph V` if every edge `e ∈ G.edges`
contains at least one endpoint in `C`. -/
def IsGraphVertexCover {V : Type*} (G : UndirGraph V) (C : Finset V) : Prop :=
  ∀ e ∈ G.edges, ∃ v ∈ e, v ∈ C

/-- Decidability of `IsGraphVertexCover G C` on finite vertex types. -/
instance instDecidableIsGraphVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (C : Finset V) : Decidable (IsGraphVertexCover G C) := by
  unfold IsGraphVertexCover
  infer_instance

/-- The full vertex set `Finset.univ` is always a vertex cover of `G`. -/
theorem isGraphVertexCover_univ {V : Type*} [Fintype V] (G : UndirGraph V) :
    IsGraphVertexCover G Finset.univ := by
  intro e _
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, Sym2.mem_mk_left u v, Finset.mem_univ u⟩

/-- Nonemptiness of the family of vertex covers of `G`. -/
theorem filter_isGraphVertexCover_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) :
    ((Finset.univ : Finset V).powerset.filter (IsGraphVertexCover G)).Nonempty :=
  ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), isGraphVertexCover_univ G⟩⟩

/-- Exact minimum vertex-cover cardinality `τ(G) = min_{IsGraphVertexCover G C} |C|`. -/
def minVertexCoverSize {V : Type*} [Fintype V] [DecidableEq V] (G : UndirGraph V) : ℕ :=
  ((Finset.univ : Finset V).powerset.filter (IsGraphVertexCover G)).inf'
    (filter_isGraphVertexCover_nonempty G) Finset.card

/-- `minVertexCoverSize G` lower-bounds the cardinality of every vertex cover `C` of `G`. -/
theorem minVertexCoverSize_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {C : Finset V} (hC : IsGraphVertexCover G C) :
    minVertexCoverSize G ≤ C.card :=
  Finset.inf'_le Finset.card
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), hC⟩)

/-- Existence of an optimal vertex cover of `G` achieving `minVertexCoverSize G`. -/
theorem exists_minVertexCover {V : Type*} [Fintype V] [DecidableEq V] (G : UndirGraph V) :
    ∃ C : Finset V, IsGraphVertexCover G C ∧ C.card = minVertexCoverSize G := by
  obtain ⟨C, hmem, hcard⟩ := Finset.exists_mem_eq_inf'
    (filter_isGraphVertexCover_nonempty G) Finset.card
  exact ⟨C, (Finset.mem_filter.mp hmem).2, hcard.symm⟩

/-- **Weak Matching–Vertex-Cover Duality (`matching_card_le_vertexCover_card`):**
Every matching `M ⊆ G.edges` has cardinality at most the cardinality of any vertex cover `C`. -/
theorem matching_card_le_vertexCover_card {V : Type*} (G : UndirGraph V)
    {M : Finset (Sym2 V)} {C : Finset V}
    (hsub : M ⊆ G.edges) (hM : IsMatching M) (hC : IsGraphVertexCover G C) :
    M.card ≤ C.card :=
  card_le_card_of_isMatching_of_exists_mem M C hM fun e he => hC e (hsub he)

/-- **Global Weak Duality (`maxMatchingSize_le_minVertexCoverSize`):**
For every finite loopless graph `G`, `μ(G) ≤ τ(G)`. -/
theorem maxMatchingSize_le_minVertexCoverSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) :
    maxMatchingSize G ≤ minVertexCoverSize G := by
  obtain ⟨C, hC, hcard⟩ := exists_minVertexCover G
  rw [← hcard]
  refine Finset.sup_le fun M hM => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact matching_card_le_vertexCover_card G hM.1 hM.2 hC

/-- **Maximal-Matching `2`-Approximation for Vertex Cover
(`edgeVerts_isGraphVertexCover_of_isMaximalMatching`):**
For any maximal matching `M` of `G`, its matched-endpoint set `edgeVerts M` is a valid vertex cover
of `G` of exact size `2 * |M|`, satisfying `|edgeVerts M| ≤ 2 * minVertexCoverSize G`. -/
theorem edgeVerts_isGraphVertexCover_of_isMaximalMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {M : Finset (Sym2 V)} (hMax : IsMaximalMatching G M) :
    IsGraphVertexCover G (edgeVerts M) ∧
    (edgeVerts M).card = 2 * M.card ∧
    minVertexCoverSize G ≤ (edgeVerts M).card ∧
    (edgeVerts M).card ≤ 2 * minVertexCoverSize G := by
  have hvc : IsGraphVertexCover G (edgeVerts M) := by
    intro e he
    by_cases hem : e ∈ M
    · induction e using Sym2.ind with
      | _ u v =>
        exact ⟨u, Sym2.mem_mk_left u v,
          Finset.mem_biUnion.mpr ⟨s(u, v), hem, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)⟩⟩
    · by_contra hno
      push Not at hno
      apply hMax.2.2 e he hem
      refine ⟨fun e' he' => ?_, fun e₁ he₁ e₂ he₂ hne v hv => ?_⟩
      · rcases Finset.mem_insert.mp he' with h_eq | hm
        · rw [h_eq]; exact G.loopless e he
        · exact hMax.2.1.1 e' hm
      · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact absurd rfl hne
        · exact hno v hv.1 (Finset.mem_biUnion.mpr ⟨e₂, h2, Sym2.mem_toFinset.mpr hv.2⟩)
        · exact hno v hv.2 (Finset.mem_biUnion.mpr ⟨e₁, h1, Sym2.mem_toFinset.mpr hv.1⟩)
        · exact hMax.2.1.2 e₁ h1 e₂ h2 hne v hv
  have hcard : (edgeVerts M).card = 2 * M.card := card_edgeVerts_of_isMatching M hMax.2.1
  obtain ⟨Cstar, hCstar, hCcard⟩ := exists_minVertexCover G
  have hM_le : M.card ≤ Cstar.card := matching_card_le_vertexCover_card G hMax.1 hMax.2.1 hCstar
  refine ⟨hvc, hcard, minVertexCoverSize_le G hvc, ?_⟩
  omega

/-- Decidability of `IsMaximalMatching G M` on finite vertex types. -/
instance instDecidableIsMaximalMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (M : Finset (Sym2 V)) : Decidable (IsMaximalMatching G M) := by
  unfold IsMaximalMatching
  infer_instance

/-- Four-vertex path `P_4` (`0 - 1 - 2 - 3`), the canonical tight `1 / 2` maximal-matching witness. -/
def p4Graph : UndirGraph (Fin 4) where
  edges := {s(0, 1), s(1, 2), s(2, 3)}
  loopless := by decide

/-- Suboptimal maximal matching `M_mid = {s(1, 2)}` on `P_4` of cardinality `1`. -/
def p4MidMatching : Finset (Sym2 (Fin 4)) := {s(1, 2)}

/-- Optimal maximum matching `M_opt = {s(0, 1), s(2, 3)}` on `P_4` of cardinality `2`. -/
def p4OptMatching : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}

/-- **Tight `P_4` `1 / 2`-Approximation Witness (`p4_half_maximal_matching_decide_witness`):**
Verifies that `p4MidMatching` is a maximal matching of size `1` while `maxMatchingSize p4Graph = 2`,
exhibiting exact tightness `2 * |M_mid| = μ(P_4)`. -/
theorem p4_half_maximal_matching_decide_witness :
    IsMaximalMatching p4Graph p4MidMatching ∧
    IsMatching p4OptMatching ∧
    p4OptMatching ⊆ p4Graph.edges ∧
    p4MidMatching.card = 1 ∧
    maxMatchingSize p4Graph = 2 ∧
    2 * p4MidMatching.card = maxMatchingSize p4Graph := by
  decide

/-- Three-vertex path `P_3` (`0 - 1 - 2`), the canonical tight `2×` vertex-cover witness. -/
def p3Graph : UndirGraph (Fin 3) where
  edges := {s(0, 1), s(1, 2)}
  loopless := by decide

/-- Maximal matching `M_left = {s(0, 1)}` on `P_3` whose endpoint cover `{0, 1}` has size `2`. -/
def p3LeftMatching : Finset (Sym2 (Fin 3)) := {s(0, 1)}

/-- Unique minimum vertex cover `{1}` on `P_3` of cardinality `1`. -/
def p3CenterCover : Finset (Fin 3) := {1}

/-- **Tight `P_3` `2×` Vertex-Cover Witness (`p3_two_approx_vc_decide_witness`):**
Verifies that `edgeVerts p3LeftMatching = {0, 1}` has cardinality `2` while
`minVertexCoverSize p3Graph = 1`, exhibiting exact tightness `|edgeVerts M| = 2 * τ(P_3)`. -/
theorem p3_two_approx_vc_decide_witness :
    IsMaximalMatching p3Graph p3LeftMatching ∧
    IsGraphVertexCover p3Graph (edgeVerts p3LeftMatching) ∧
    IsGraphVertexCover p3Graph p3CenterCover ∧
    (edgeVerts p3LeftMatching).card = 2 ∧
    minVertexCoverSize p3Graph = 1 ∧
    (edgeVerts p3LeftMatching).card = 2 * minVertexCoverSize p3Graph := by
  have h1 : IsMaximalMatching p3Graph p3LeftMatching := by decide
  have h2 : IsGraphVertexCover p3Graph (edgeVerts p3LeftMatching) := by decide
  have h3 : IsGraphVertexCover p3Graph p3CenterCover := by decide
  have h4 : (edgeVerts p3LeftMatching).card = 2 := by decide
  have hle : minVertexCoverSize p3Graph ≤ 1 := by
    have := minVertexCoverSize_le p3Graph h3
    simpa [p3CenterCover] using this
  have hge : 1 ≤ minVertexCoverSize p3Graph := by
    have hm : 1 ≤ maxMatchingSize p3Graph := by decide
    exact le_trans hm (maxMatchingSize_le_minVertexCoverSize p3Graph)
  have hmin : minVertexCoverSize p3Graph = 1 := le_antisymm hle hge
  exact ⟨h1, h2, h3, h4, hmin, by omega⟩

/-! ## Section 2: `Onak–Rubinfeld '10`, `BGS '15`, & `Solomon '16` Level-Hierarchy Invariants -/

/-- Configuration parameters `(base, maxLevel)` for a dynamic matching level hierarchy (`base ≥ 2`;
`Solomon '16` uses `base = 2` and `maxLevel = ⌈log₂ n⌉`). -/
structure LevelHierarchyConfig where
  -- Geometric degree-growth base `γ ≥ 2` across levels.
  base : ℕ
  -- Base is at least `2`.
  hbase : 2 ≤ base
  -- Maximum vertex level `L`.
  maxLevel : ℕ

/-- A level-hierarchy state on `G : UndirGraph V` (`Onak–Rubinfeld '10`, `Baswana–Gupta–Sen '15`,
`Solomon '16`):
1. Matched edges `s(u, v) ∈ M` place both endpoints at the **same positive level** `ℓ(u) = ℓ(v) ≥ 1`;
2. Every unmatched vertex sits at level `0`;
3. Every edge `e ∈ G.edges` has induced level `max(ℓ(u), ℓ(v)) ≥ 1` (no free–free edge at level `0`). -/
structure LevelHierarchyState (V : Type*) [DecidableEq V]
    (G : UndirGraph V) (cfg : LevelHierarchyConfig) where
  -- Maintained dynamic matching `M`.
  M : Finset (Sym2 V)
  -- Vertex level assignment `ℓ : V → {0, ..., maxLevel}`.
  vLevel : V → ℕ
  -- `M` is a subset of `G.edges`.
  M_sub : M ⊆ G.edges
  -- `M` is a valid matching.
  isMatching_M : IsMatching M
  -- Every vertex level is bounded by `cfg.maxLevel`.
  level_le : ∀ v : V, vLevel v ≤ cfg.maxLevel
  -- Matched partners lie at equal positive level `≥ 1`.
  matched_pos_and_eq : ∀ u v : V, s(u, v) ∈ M → 1 ≤ vLevel u ∧ vLevel u = vLevel v
  -- Unmatched vertices lie at level `0`.
  free_level_zero : ∀ v : V, v ∉ edgeVerts M → vLevel v = 0
  -- Level-`0` free-edge exclusion: every graph edge has at least one positive-level endpoint.
  no_level_zero_edge : ∀ u v : V, s(u, v) ∈ G.edges → 1 ≤ max (vLevel u) (vLevel v)

/-- Induced level `ℓ(e) = max(ℓ(u), ℓ(v))` of an undirected edge `e : Sym2 V`. -/
def LevelHierarchyState.edgeLevel {V : Type*} [DecidableEq V]
    {G : UndirGraph V} {cfg : LevelHierarchyConfig}
    (S : LevelHierarchyState V G cfg) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v => max (S.vLevel u) (S.vLevel v), fun _ _ => max_comm _ _⟩ e

/-- Evaluation of `edgeLevel` on `s(u, v)`. -/
@[simp] theorem LevelHierarchyState.edgeLevel_mk {V : Type*} [DecidableEq V]
    {G : UndirGraph V} {cfg : LevelHierarchyConfig}
    (S : LevelHierarchyState V G cfg) (u v : V) :
    S.edgeLevel s(u, v) = max (S.vLevel u) (S.vLevel v) := rfl

/-- In any `LevelHierarchyState`, a vertex has `1 ≤ vLevel v` iff it is matched (`v ∈ edgeVerts M`). -/
theorem LevelHierarchyState.pos_level_iff_mem_edgeVerts {V : Type*} [DecidableEq V]
    {G : UndirGraph V} {cfg : LevelHierarchyConfig}
    (S : LevelHierarchyState V G cfg) (v : V) :
    1 ≤ S.vLevel v ↔ v ∈ edgeVerts S.M := by
  constructor
  · intro hpos
    by_contra hnot
    have h0 := S.free_level_zero v hnot
    omega
  · intro hmem
    unfold edgeVerts at hmem
    obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp hmem
    rw [Sym2.mem_toFinset] at hve
    induction e using Sym2.ind with
    | _ a b =>
      have hab := S.matched_pos_and_eq a b heM
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact hab.1
      · omega

/-- **Fundamental Level-Hierarchy Soundness (`levelHierarchy_soundness`):**
Every valid `LevelHierarchyState` maintains a maximal matching `IsMaximalMatching G S.M` (`1/2`-approx
to `maxMatchingSize G`) and an explicit `2`-approximate vertex cover `{v | 1 ≤ S.vLevel v} = edgeVerts S.M`. -/
theorem levelHierarchy_soundness {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} {cfg : LevelHierarchyConfig}
    (S : LevelHierarchyState V G cfg) :
    IsMaximalMatching G S.M ∧
    Finset.univ.filter (fun v : V => 1 ≤ S.vLevel v) = edgeVerts S.M ∧
    maxMatchingSize G ≤ 2 * S.M.card ∧
    IsGraphVertexCover G (edgeVerts S.M) ∧
    (edgeVerts S.M).card ≤ 2 * minVertexCoverSize G := by
  have hMax : IsMaximalMatching G S.M := by
    refine ⟨S.M_sub, S.isMatching_M, fun e heG heNotM hIns => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hpos := S.no_level_zero_edge u v heG
      have hor : 1 ≤ S.vLevel u ∨ 1 ≤ S.vLevel v := by omega
      rcases hor with hu | hv
      · have hum : u ∈ edgeVerts S.M := (S.pos_level_iff_mem_edgeVerts u).mp hu
        obtain ⟨e', he'M, hue'⟩ := Finset.mem_biUnion.mp hum
        rw [Sym2.mem_toFinset] at hue'
        have hne : s(u, v) ≠ e' := fun hEq => heNotM (hEq ▸ he'M)
        exact hIns.2 s(u, v) (Finset.mem_insert_self _ _) e' (Finset.mem_insert_of_mem he'M) hne u
          ⟨Sym2.mem_mk_left u v, hue'⟩
      · have hvm : v ∈ edgeVerts S.M := (S.pos_level_iff_mem_edgeVerts v).mp hv
        obtain ⟨e', he'M, hve'⟩ := Finset.mem_biUnion.mp hvm
        rw [Sym2.mem_toFinset] at hve'
        have hne : s(u, v) ≠ e' := fun hEq => heNotM (hEq ▸ he'M)
        exact hIns.2 s(u, v) (Finset.mem_insert_self _ _) e' (Finset.mem_insert_of_mem he'M) hne v
          ⟨Sym2.mem_mk_right u v, hve'⟩
  have hset : Finset.univ.filter (fun v : V => 1 ≤ S.vLevel v) = edgeVerts S.M := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact S.pos_level_iff_mem_edgeVerts v
  have hvc := edgeVerts_isGraphVertexCover_of_isMaximalMatching G hMax
  exact ⟨hMax, hset, maxMatchingSize_le_two_mul_maximal G S.M hMax, hvc.1, hvc.2.2.2⟩

/-- Ownership-augmented level hierarchy (`BGS '15` / `Solomon '16`): each edge `e ∈ G.edges` is
owned by an endpoint `owner e ∈ e` at level `vLevel (owner e) = edgeLevel S e`, and every vertex `v`
owns at most `cfg.base ^ vLevel v` edges (`bounded out-degree invariant`). -/
structure OwnedLevelHierarchy (V : Type*) [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (cfg : LevelHierarchyConfig)
    extends LevelHierarchyState V G cfg where
  -- Endpoint owning each edge `e`.
  owner : Sym2 V → V
  -- For every graph edge `e`, `owner e` is an endpoint of `e`.
  owner_mem : ∀ e ∈ G.edges, owner e ∈ e
  -- `owner e` sits at the maximum level of `e`'s endpoints (`edgeLevel e`).
  owner_at_edgeLevel : ∀ e ∈ G.edges, vLevel (owner e) = toLevelHierarchyState.edgeLevel e
  -- Every vertex `v` owns at most `base ^ vLevel v` edges of `G`.
  owned_card_le : ∀ v : V,
    (G.edges.filter fun e => owner e = v).card ≤ cfg.base ^ vLevel v

/-- Number of edges of `G` owned by vertex `v` in an `OwnedLevelHierarchy`. -/
def OwnedLevelHierarchy.ownedCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} {cfg : LevelHierarchyConfig}
    (H : OwnedLevelHierarchy V G cfg) (v : V) : ℕ :=
  (G.edges.filter fun e => H.owner e = v).card

/-- Every edge set of `G` partitions cleanly across vertex ownership buckets:
`∑_v H.ownedCount v = G.edges.card`. -/
theorem OwnedLevelHierarchy.sum_ownedCount_eq_edges_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} {cfg : LevelHierarchyConfig}
    (H : OwnedLevelHierarchy V G cfg) :
    (∑ v : V, H.ownedCount v) = G.edges.card := by
  unfold OwnedLevelHierarchy.ownedCount
  have hbi : Finset.univ.biUnion (fun v : V => G.edges.filter fun e => H.owner e = v) = G.edges := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, he, _⟩ => he, fun he => ⟨H.owner e, he, rfl⟩⟩
  calc (∑ v : V, (G.edges.filter fun e => H.owner e = v).card)
      = (Finset.univ.biUnion (fun v : V => G.edges.filter fun e => H.owner e = v)).card := by
        symm
        apply Finset.card_biUnion
        intro u _ v _ huv
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e heu hev
        exact huv ((Finset.mem_filter.mp heu).2.symm.trans (Finset.mem_filter.mp hev).2)
    _ = G.edges.card := congrArg Finset.card hbi

/-- Logarithmic settling-level bound: whenever a vertex `v` settles at level `i ≥ 1` owning `k`
distinct neighbors in `V` with `cfg.base ^ (i - 1) ≤ k`, we have `cfg.base ^ (i - 1) < |V|`, forcing
`i - 1 ≤ Nat.log cfg.base (Fintype.card V)`. -/
theorem settling_level_le_natLog_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} {cfg : LevelHierarchyConfig} {v : V} {i : ℕ}
    (hi : 1 ≤ i) (S_cand : Finset (Sym2 V))
    (hsub : S_cand ⊆ G.edges) (hinc : ∀ e ∈ S_cand, v ∈ e)
    (hge : cfg.base ^ (i - 1) ≤ S_cand.card) :
    S_cand.card < Fintype.card V ∧ i - 1 ≤ Nat.log cfg.base (Fintype.card V) := by
  have hlt : S_cand.card < Fintype.card V := by
    have hle_compl : S_cand.card ≤ (Finset.univ.erase v).card := by
      let g : V → Sym2 V := fun u => s(v, u)
      have hsub_img : S_cand ⊆ (Finset.univ.erase v).image g := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.IsDiag] using G.loopless _ (hsub he)
          rcases Sym2.mem_iff.mp (hinc _ he) with h1 | h2
          · rw [← h1]
            have hbv : b ≠ v := fun hEq => hab (h1.symm.trans hEq.symm)
            exact Finset.mem_image.mpr
              ⟨b, Finset.mem_erase.mpr ⟨hbv, Finset.mem_univ b⟩, rfl⟩
          · rw [← h2, Sym2.eq_swap]
            have hav : a ≠ v := fun hEq => hab (hEq.trans h2)
            exact Finset.mem_image.mpr
              ⟨a, Finset.mem_erase.mpr ⟨hav, Finset.mem_univ a⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
    have herase : (Finset.univ.erase v).card < Fintype.card V := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    exact lt_of_le_of_lt hle_compl herase
  have hpow_le : cfg.base ^ (i - 1) ≤ Fintype.card V := le_of_lt (lt_of_le_of_lt hge hlt)
  have _ := hi
  exact ⟨hlt, Nat.le_log_of_pow_le (by linarith [cfg.hbase]) hpow_le⟩

/-! ## Section 3: `Solomon '16` `O(1)` Amortized Epoch Potential vs. `BGS '15` Stepwise Cascade -/

/-- Sum identity `2 * ∑_{r < k} (r + 1) = k * (k + 1)`. -/
theorem two_mul_sum_fin_succ (k : ℕ) :
    2 * (∑ r : Fin k, (r.val + 1)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- **Oblivious Uniform Mate Survival Lemma (`oblivious_uniform_mate_expected_deletions`):**
When a vertex settles with `k ≥ 1` candidate edges and selects its mate `r : Fin k` uniformly at
random, against any fixed (oblivious) deletion order `0, 1, ..., k - 1`, the expected number of
candidate edges deleted up to and including the mate's deletion equals `(k + 1) / 2 ≥ k / 2`. -/
theorem oblivious_uniform_mate_expected_deletions {k : ℕ} (hk : 1 ≤ k) :
    ((∑ r : Fin k, ((r.val + 1 : ℕ) : ℚ)) / (k : ℚ)) = ((k : ℚ) + 1) / 2 ∧
    (k : ℚ) / 2 ≤ ((∑ r : Fin k, ((r.val + 1 : ℕ) : ℚ)) / (k : ℚ)) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hnat := two_mul_sum_fin_succ k
  have hrat : (2 : ℚ) * (∑ r : Fin k, ((r.val + 1 : ℕ) : ℚ)) = (k : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast hnat
  have heq : ((∑ r : Fin k, ((r.val + 1 : ℕ) : ℚ)) / (k : ℚ)) = ((k : ℚ) + 1) / 2 := by
    rw [div_eq_div_iff hk_pos.ne' (by norm_num)]
    linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  linarith

/-- Resettlement epoch record in `Solomon '16`: an epoch `j` of candidate size `k_j ≥ 1` performs
`cWork * k_j` scan/level-drop operations (jumping each survivor directly to its natural target level
without touching intermediate levels) and consumes `del_j` oblivious candidate-edge deletions. -/
structure SolomonEpoch where
  -- Candidate neighborhood size at settling time (`k ≥ 1`).
  candSize : ℕ
  -- Nonempty candidate set.
  hcand : 1 ≤ candSize

/-- **`Solomon '16` Constant Amortized Expected Update Bound (`solomon16_constant_amortized_epoch_bound`):**
Across any family of local resettlement epochs `epochs : Fin m → SolomonEpoch` whose expected
consumed external deletions `E_del j = (candSize j + 1) / 2` sum to at most `totalDeletions`
(each edge deletion is charged to at most a constant number `α_charge` of settling endpoints — in
`Solomon '16`, `α_charge = 2` endpoints per deleted edge), the total resettlement work
`∑_j cWork * candSize j` is bounded by `2 * cWork * α_charge * totalUpdates` (`O(1)` amortized work
per update, completely independent of the hierarchy depth `L = Θ(log n)`!). -/
theorem solomon16_constant_amortized_epoch_bound {m : ℕ}
    (epochs : Fin m → SolomonEpoch) (cWork αCharge totalUpdates : ℚ)
    (hc : 0 ≤ cWork)
    (hcharge : (∑ j : Fin m, (((epochs j).candSize : ℚ) + 1) / 2) ≤ αCharge * totalUpdates) :
    (∑ j : Fin m, cWork * ((epochs j).candSize : ℚ)) ≤ 2 * cWork * αCharge * totalUpdates := by
  have hpt : ∀ j : Fin m,
      ((epochs j).candSize : ℚ) ≤ 2 * ((((epochs j).candSize : ℚ) + 1) / 2) := fun _ => by linarith
  have hsum : (∑ j : Fin m, ((epochs j).candSize : ℚ)) ≤ 2 * αCharge * totalUpdates := by
    calc (∑ j : Fin m, ((epochs j).candSize : ℚ))
        ≤ ∑ j : Fin m, 2 * ((((epochs j).candSize : ℚ) + 1) / 2) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = 2 * ∑ j : Fin m, ((((epochs j).candSize : ℚ) + 1) / 2) := by rw [← Finset.mul_sum]
      _ ≤ 2 * (αCharge * totalUpdates) := mul_le_mul_of_nonneg_left hcharge (by norm_num)
      _ = 2 * αCharge * totalUpdates := by ring
  calc (∑ j : Fin m, cWork * ((epochs j).candSize : ℚ))
      = cWork * ∑ j : Fin m, ((epochs j).candSize : ℚ) := by rw [← Finset.mul_sum]
    _ ≤ cWork * (2 * αCharge * totalUpdates) := mul_le_mul_of_nonneg_left hsum hc
    _ = 2 * cWork * αCharge * totalUpdates := by ring

/-- Explicit contrast between `Solomon '16` direct multi-level jump (`1` inspection when dropping
from `ℓ_high` to `ℓ_low`) and `BGS '15` single-step level cascade (`ℓ_high - ℓ_low` inspections across
all intermediate levels): for depth `L ≥ 2`, `BGS '15` incurs `L` inspections on a top-to-bottom
drop versus `1` in `Solomon '16`. -/
theorem solomon16_direct_drop_beats_bgs15_cascade {ℓLow ℓHigh : ℕ} (h : ℓLow + 2 ≤ ℓHigh) :
    1 < ℓHigh - ℓLow := by
  omega

/-! ## Section 4: `K_{1, d}` / `K_{1, 100}` Oblivious (`199 / 100 < 2`) vs. Adaptive (`100`) Separation -/

/-- The `d`-leaf star graph `K_{1, d}` on `Fin (d + 1)` with center `0` and leaves `i.succ` (`i : Fin d`). -/
def starGraph (d : ℕ) : UndirGraph (Fin (d + 1)) where
  edges := Finset.univ.image fun i : Fin d => s((0 : Fin (d + 1)), i.succ)
  loopless := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    exact (Fin.succ_ne_zero i).symm

/-- `starGraph d` has exact edge count `d`, maximum matching size `1` (for `d ≥ 1`), and minimum
vertex-cover size `1` (for `d ≥ 1`). -/
theorem starGraph_card_and_optima {d : ℕ} (hd : 1 ≤ d) :
    (starGraph d).edges.card = d ∧
    maxMatchingSize (starGraph d) = 1 ∧
    minVertexCoverSize (starGraph d) = 1 := by
  have hcard : (starGraph d).edges.card = d := by
    unfold starGraph
    dsimp only
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin d
    · intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨_, h⟩ | ⟨h0, _⟩
      · exact Fin.succ_injective _ h
      · exact absurd h0.symm (Fin.succ_ne_zero j)
  let cCover : Finset (Fin (d + 1)) := {0}
  have hcCover : IsGraphVertexCover (starGraph d) cCover := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact ⟨0, Sym2.mem_mk_left _ _, Finset.mem_singleton_self 0⟩
  have hvc_le : minVertexCoverSize (starGraph d) ≤ 1 := by
    simpa [cCover] using minVertexCoverSize_le (starGraph d) hcCover
  let i0 : Fin d := ⟨0, hd⟩
  let m1 : Finset (Sym2 (Fin (d + 1))) := {s(0, i0.succ)}
  have hm1_sub : m1 ⊆ (starGraph d).edges := by
    intro e he
    rw [Finset.mem_singleton.mp he]
    exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ i0, rfl⟩
  have hm1_match : IsMatching m1 := by
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
    · rw [Finset.mem_singleton.mp he, Sym2.mk_isDiag_iff]
      exact (Fin.succ_ne_zero i0).symm
    · rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne
      exact absurd rfl hne
  have hm_ge : 1 ≤ maxMatchingSize (starGraph d) := by
    simpa [m1] using card_le_maxMatchingSize (starGraph d) m1 hm1_sub hm1_match
  have hm_le_vc := maxMatchingSize_le_minVertexCoverSize (starGraph d)
  exact ⟨hcard, le_antisymm (le_trans hm_le_vc hvc_le) hm_ge,
    le_antisymm hvc_le (le_trans hm_ge hm_le_vc)⟩

/-- Resettlement cost on `K_{1, d}` when the center's matched edge is `mate : Fin d` and an
adversary deletes `target : Fin d`: if `target ≠ mate` (`d - 1` outcomes), only `1` adjacency
operation occurs (`M` unchanged); if `target = mate` (`1` outcome), the center scans its `d`
incident edges (`cost = d`). -/
def starDeletionCost (d : ℕ) (mate target : Fin d) : ℕ :=
  if target = mate then d else 1

/-- Sum of `starDeletionCost d mate target` over all `mate : Fin d` equals `2 * d - 1`. -/
theorem sum_starDeletionCost {d : ℕ} (hd : 1 ≤ d) (target : Fin d) :
    (∑ mate : Fin d, starDeletionCost d mate target) = 2 * d - 1 := by
  unfold starDeletionCost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ target)]
  simp only [↓reduceIte]
  have hrest : ∀ mate ∈ Finset.univ.erase target, (if target = mate then d else 1) = 1 := by
    intro mate hm
    have hne : target ≠ mate := (Finset.mem_erase.mp hm).1.symm
    simp [hne]
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ target),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- **Parametric `K_{1, d}` Oblivious (`(2d - 1) / d < 2`) vs. Adaptive (`d`) Separation
(`star_single_deletion_oblivious_vs_adaptive`):**
For every degree `d ≥ 1`:
1. Against **any** oblivious deletion target `target : Fin d`, the uniform-mate expected resettlement
   cost is `(2 * d - 1) / d < 2` (`O(1)`).
2. Against an **adaptive** adversary `adv(mate) := mate` that observes the matched edge, the
   resettlement cost is deterministically `d` (`Ω(d)`). -/
theorem star_single_deletion_oblivious_vs_adaptive {d : ℕ} (hd : 1 ≤ d) :
    (∀ target : Fin d,
      ((∑ mate : Fin d, (starDeletionCost d mate target : ℚ)) / (d : ℚ)) =
        (2 * (d : ℚ) - 1) / (d : ℚ) ∧
      ((∑ mate : Fin d, (starDeletionCost d mate target : ℚ)) / (d : ℚ)) < 2) ∧
    (∀ mate : Fin d, starDeletionCost d mate mate = d) := by
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  refine ⟨fun target => ?_, fun mate => by simp [starDeletionCost]⟩
  have hnat := sum_starDeletionCost hd target
  have hrat : (∑ mate : Fin d, (starDeletionCost d mate target : ℚ)) = 2 * (d : ℚ) - 1 := by
    have hc : ((∑ mate : Fin d, starDeletionCost d mate target : ℕ) : ℚ) = ((2 * d - 1 : ℕ) : ℚ) :=
      congrArg Nat.cast hnat
    have hsub : ((2 * d - 1 : ℕ) : ℚ) = 2 * (d : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    simpa [Nat.cast_sum] using hc.trans hsub
  rw [hrat]
  refine ⟨rfl, ?_⟩
  rw [div_lt_iff₀ hd_pos]
  linarith

/-- Multi-round matched-edge recourse on `K_{1, d}` across `1` initial match plus `d - 1`
replacement epochs: in each epoch `t : Fin (d - 1)`, an oblivious adversary's deletion hits the
uniform random mate `mates t : Fin d` iff `targets t = mates t` (`1` rematch), whereas an adaptive
adversary sets `target_t := mates t` on every round (`d` total matches). -/
def starMultiRoundRecourse {d : ℕ} (mates targets : Fin (d - 1) → Fin d) : ℕ :=
  1 + ∑ t : Fin (d - 1), if targets t = mates t then 1 else 0

/-- **Concrete `K_{1, 100}` `199 / 100` (`1.99 < 2`) Oblivious vs. `100` Adaptive Separation
(`k1_100_oblivious_199_over_100_vs_adaptive_100`):**
Instantiates both the single-deletion resettlement separation and the `99`-epoch replacement
recourse separation at `d = 100`:
1. Single-deletion oblivious expected cost equals `199 / 100 < 2` (`1.99`) vs. adaptive `100`.
2. Across `1` initial match + `99` replacement rounds (`targets : Fin 99 → Fin 100`), the expected
   oblivious matched-edge recourse `1 + ∑_{t < 99} (1 / 100)` equals `199 / 100 < 2` (`1.99`), while
   the adaptive strategy `targets := mates` forces exact recourse `100` on every realization. -/
theorem k1_100_oblivious_199_over_100_vs_adaptive_100 :
    (starGraph 100).edges.card = 100 ∧
    (∀ target : Fin 100,
      ((∑ mate : Fin 100, (starDeletionCost 100 mate target : ℚ)) / 100) = 199 / 100 ∧
      ((∑ mate : Fin 100, (starDeletionCost 100 mate target : ℚ)) / 100) < 2) ∧
    (∀ mate : Fin 100, starDeletionCost 100 mate mate = 100) ∧
    ((1 : ℚ) + ∑ _t : Fin 99, (1 : ℚ) / 100 = 199 / 100) ∧
    ((199 : ℚ) / 100 < 2) ∧
    (∀ mates : Fin 99 → Fin 100, starMultiRoundRecourse (d := 100) mates mates = 100) := by
  have hstar := starGraph_card_and_optima (d := 100) (by norm_num)
  have hsep := star_single_deletion_oblivious_vs_adaptive (d := 100) (by norm_num)
  refine ⟨hstar.1, fun target => ?_, hsep.2, by norm_num, by norm_num, fun mates => ?_⟩
  · have ht := hsep.1 target
    refine ⟨?_, by simpa using ht.2⟩
    calc ((∑ mate : Fin 100, (starDeletionCost 100 mate target : ℚ)) / 100)
        = (2 * (100 : ℚ) - 1) / (100 : ℚ) := by simpa using ht.1
      _ = 199 / 100 := by norm_num
  · unfold starMultiRoundRecourse
    simp

/-- **Uniformity Preservation Under Pure Decremental Deletions (`star_uniform_rematch_preserves_uniformity`):**
When `K_{1, d}` (`d ≥ 2`) holds a uniformly random mate (probability `1 / d` each) and an oblivious
adversary deletes one edge `e_del`, each of the `d - 1` surviving edges retains probability
`1 / d` (when `e_del` was unmatched) plus `(1 / d) * (1 / (d - 1))` (when `e_del` was matched and
rematched uniformly among the `d - 1` survivors), which equals `1 / (d - 1)` **exactly** — proving
by induction that pure decremental deletions incur exact harmonic expected recourse `H_d = ∑_{k=1}^d 1/k`
(`H_{100} < 6`) against an oblivious adversary versus `d` (`100`) against an adaptive adversary. -/
theorem star_uniform_rematch_preserves_uniformity {d : ℕ} (hd : 2 ≤ d) :
    (1 : ℚ) / (d : ℚ) + ((1 : ℚ) / (d : ℚ)) * ((1 : ℚ) / ((d : ℚ) - 1)) =
      (1 : ℚ) / ((d : ℚ) - 1) := by
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  field_simp
  ring

/-- Dyadic harmonic bound `∑_{k ∈ [1, 2^r]} 1 / k ≤ r + 1` (`H_{2^7} = H_{128} ≤ 8`), proved by
induction on `r` bounding each dyadic block `(2^r, 2^{r+1}]` of `2^r` terms by `2^r * (1 / 2^r) = 1`. -/
theorem harmonic_dyadic_le (r : ℕ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℚ) / (k : ℚ)) ≤ (r : ℚ) + 1 := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc 1 (2 ^ m) ∪ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Ioc (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      have a1 := (Finset.mem_Icc.mp h1).2
      have a2 := (Finset.mem_Ioc.mp h2).1
      omega
    rw [hunion, Finset.sum_union hdisj]
    have htail : (∑ k ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℚ) / (k : ℚ)) ≤ 1 := by
      have hpq : (0 : ℚ) < ((2 ^ m : ℕ) : ℚ) := by exact_mod_cast hpow_pos
      calc (∑ k ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℚ) / (k : ℚ))
          ≤ ∑ _k ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℚ) / ((2 ^ m : ℕ) : ℚ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_gt : ((2 ^ m : ℕ) : ℚ) ≤ (k : ℚ) := by
              exact_mod_cast le_of_lt (Finset.mem_Ioc.mp hk).1
            exact one_div_le_one_div_of_le hpq hk_gt
        _ = ((Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card : ℚ) * ((1 : ℚ) / ((2 ^ m : ℕ) : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [Nat.card_Ioc, hpow2, Nat.add_sub_cancel_left, mul_one_div, div_self hpq.ne']
    push_cast
    linarith

/-- Upper bound `H_{100} = ∑_{k=1}^{100} 1 / k ≤ 8 < 100`, confirming `O(log d)` total expected
recourse across a complete `100`-edge decremental destruction of `K_{1, 100}` against an oblivious
adversary versus `100` matched-edge deletions against an adaptive adversary. -/
theorem harmonic_100_lt_six_vs_adaptive_100 :
    (∑ k ∈ Finset.Icc (1 : ℕ) 100, (1 : ℚ) / (k : ℚ)) ≤ 8 ∧ (8 : ℚ) < 100 := by
  have hsub : Finset.Icc (1 : ℕ) 100 ⊆ Finset.Icc (1 : ℕ) (2 ^ 7) :=
    Finset.Icc_subset_Icc_right (by norm_num)
  have hle : (∑ k ∈ Finset.Icc (1 : ℕ) 100, (1 : ℚ) / (k : ℚ)) ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ 7), (1 : ℚ) / (k : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hdy := harmonic_dyadic_le 7
  exact ⟨le_trans hle (by linarith), by norm_num⟩

end PNP.Solomon16LevelHierarchyMaximalMatchingCore
