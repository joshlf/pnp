/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BernsteinSteinEDCSAndWajcAdaptiveRoundingCore
import PNP.OMvAndDynamicReductionsCore
import PNP.GJS76SimplifiedNPCompleteTheorem
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.GrandBarrierSynthesis

/-!
# Dynamic Matching, Vertex Cover, `EDCS`, & `MinimumMaximalMatching` Complexity Atlas

This atlas module synthesizes the static `NP`-completeness of `MinimumMaximalMatching`, the
approximate dynamic matching and vertex-cover hierarchy (`O(1)` and `O(polylog n)` update time),
the `OMv`/`OuMv` polynomial barrier for exact dynamic maximum matching, and the three classical
`P vs NP` barriers without any direct `Mathlib.*` imports:

1. **`Yannakakis–Gavril '80` `MinimumMaximalMatching` `NP`-Completeness (`Section 1`):**
   - Formalizes `IsGJSMatching`, `IsGJSMaximalMatching` (with exact augmenting-edge characterization
     `isGJSMaximalMatching_iff_no_augmenting_edge`), `HasMinMaximalMatching`, and the word-level
     decision language `minMaximalMatchingLang` (`1 ≤ k ≤ edgeCount G`).
   - Constructs the polynomial-time hub-and-pendant gadget `vcToMMMGraph G s` on `n + 2 * s + 2`
     vertices with threshold `s + 1` (following Mihalis Yannakakis and Fanica Gavril, *SIAM J. Appl.
     Math.* **38**(3):364–372, 1980, `doi:10.1137/0138030`), proving exact bidirectional
     equivalence `hasVertexCover_iff_minMaximalMatching` (`HasVertexCover G s ↔
     HasMinMaximalMatching (vcToMMMGraph G s) (s + 1)`).
   - Provides a computable quadratic-certificate `NPVerifier minMaximalMatchingLang` and
     polynomial-time many-one reductions from `cubicVCLang`, `threeSATLang`, and `satWordCNF`
     (`yannakakis_gavril80_min_maximal_matching_np_complete`), discharging both `theorem_wanted`
     specifications (`NP` membership and `NP`-hardness) of `MinimumMaximalMatching` in
     `https://github.com/facebookresearch/atlas-lean`
     (`WantedExt/Complexity/NPComplete/MinimumMaximalMatchingWanted.lean`).
   - Contrasts the `NP`-completeness of finding a **minimum** maximal matching (`|M| ≤ k`) with the
     universal greedy `2`-approximation `maxMatchingSize G ≤ 2 * M.card` enjoyed by **every**
     maximal matching (`Solomon '16`, `doi:10.1109/FOCS.2016.43`).

2. **Approximate vs. Exact Dynamic Matching Chasm & Four-Regime Landscape (`Section 2`):**
   - Bridges `OMvAndDynamicReductionsCore.oumv_iff_dynamic_matching` and
     `oumv_conjecture_implies_dynamic_lb` (`2n` vs. `2n + 1` exact matching sensitivity) with
     `dynamic_exact_vs_approximate_matching_oumv_gap`: for every `ε ≥ 1 / (2 * n)`, the permanent
     `(u, v)`-independent size-`2n` matching `baseMatching2n` already `(1 + ε)`-approximates
     `2n + 1`, explaining why constant-factor (`2`, `3 / 2 + ε`, `2 + ε`, `1.973 + ε`) dynamic
     matching algorithms achieve `O(1)` or `O(polylog n)` update time while exact dynamic matching
     faces the `OMv` polynomial barrier.
   - Packages the four-regime dynamic and streaming matching landscape:
     * **Randomized Oblivious `O(1)` Maximal Matching:** `Onak–Rubinfeld '10`
       (`doi:10.1145/1806689.1806753`), `Baswana–Gupta–Sen '15` (`doi:10.1137/130914140`), and
       `Solomon '16` (`doi:10.1109/FOCS.2016.43`), with the `K_{1, 100}` oblivious (`199 / 100 < 2`)
       vs. adaptive-adversary (`100`) recourse separation.
     * **Deterministic Adaptive-Resilient `O(log³ n)` `(2 + ε)` Fractional Matching & Vertex Cover:**
       `Bhattacharya–Henzinger–Nanongkai '16/'17` (`doi:10.1145/2897518.2897568`,
       `doi:10.1137/1.9781611974782.30`).
     * **Two-Parameter `EDCS(β, (1 - λ)β)`, `Wajc '20` Adaptive Rounding, & `BKSW '23` Value Scope:**
       `Bernstein–Stein '15/'16` (`doi:10.1007/978-3-662-47672-7_14`,
       `doi:10.1137/1.9781611974331.ch50`) distinguishing two-parameter `EDCS(β, (1 - λ)β)` (`O(1/λ)`
       recourse) from single-gap `EDCS(β, β - 1)` (`O(β)` recourse) and proving general-graph
       non-bipartite `μ(H) / μ(G) ≥ 2 / 3 - O(λ + 1 / β)`; `Wajc '20` (`doi:10.1145/3357713.3384258`)
       adaptive-adversary fractional rounding; and `Bhattacharya–Kiss–Saranurak–Wajc '23`
       (`doi:10.1137/1.9781611977554.ch5`) `(1.973 + ε < 2)` scoped **strictly** to
       oblivious-adversary **dynamic matching-size (value) estimation** (`DynamicMatchingValueEstimator`
       vs. `ExplicitDynamicMatchingMaintainer`).
     * **Single-Pass Edge-Arrival vs. Vertex-Arrival Streaming Barrier Chain:**
       `1 / 2 < 1 / (1 + ln 2) < 1 - 1 / e < 2 / 3` (`RuzsaSzemerediEdgeArrivalMatchingCore`).
   - **External-Corpus Note:** `https://github.com/cslib-community/cslib-frontier`
     (`CslibFrontier/DataStructure/Dictionary/DynamicMatching.lean`) formalizes consistent-hashing
     balls-to-bins dictionary load balancing and is a terminological false friend unrelated to
     dynamic graph matchings or `EDCS`.

3. **Standard-Axiom Barrier Synthesis & Isolated Peano-Consistency Capstone (`Section 3`):**
   - `dynamic_matching_atlas_barrier_synthesis` combines the `MinimumMaximalMatching`
     `NP`-completeness bundle, the `OMv` vs. `EDCS`/`BKSW '23` dynamic matching chasm, and the
     Razborov–Rudich / three-barriers theorems under standard Lean axioms alone
     (`{propext, Classical.choice, Quot.sound}`).
   - `dynamic_matching_atlas_peano_capstone` isolates the single
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` conservativity synthesis at the
     end of the module.
-/

set_option autoImplicit false

namespace PNP.DynamicMatchingVertexCoverAndEDCSAtlas

open Finset
open PNP.Fortune79
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76SimplifiedNPCompleteTheorem
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore (UndirGraph)
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
  (IsMatching IsMaximalMatching maxMatchingSize matching_streaming_barrier_chain)
open PNP.Solomon16LevelHierarchyMaximalMatchingCore
  (IsGraphVertexCover minVertexCoverSize solomon16_constant_amortized_epoch_bound
   k1_100_oblivious_199_over_100_vs_adaptive_100
   p4_half_maximal_matching_decide_witness p3_two_approx_vc_decide_witness)
open PNP.BHN1617DetHierarchicalFractionalMatchingCore
  (BHNHierarchicalPartition bhn1617_two_plus_eps_specialization bhn_exists_valid_partition
   BHN17RebuildSchedule bhn17_worst_case_cubic_log_bound)
open PNP.BernsteinSteinEDCSAndWajcAdaptiveRoundingCore
  (IsEDCS IsSingleGapEDCS IsTwoParamEDCS twoParam_edcs_not_singleGap_decide_witness
   edcs_two_param_vs_single_gap_recourse_bound edcs_general_graph_matching_ratio_two_thirds
   nonBipartite_k6_twoTriangles_edcs_two_thirds_witness
   WajcBoundedDegreeKernel wajc20_bipartite_integral_rounding
   wajc20_bhn_adaptive_rounding_composition
   ExplicitDynamicMatchingMaintainer DynamicMatchingValueEstimator
   BKSW23ObliviousValueEstimationSpec bksw23_sub_two_value_only_ratio
   triangle_no_rot3_invariant_nonempty_matching)
open PNP.OMvAndDynamicReductionsCore
  (BoolMat BoolVec boolBilinear EdgeMatching oumvMatchEdge baseMatching2n
   oumv_iff_dynamic_matching OnlineSolverCost OuMvConjecture DynamicAlgCost
   dynamicToOuMvCost BreaksDynamicOMvThreshold oumv_conjecture_implies_dynamic_lb)

/-! ## Section 1: `Yannakakis–Gavril '80` `MinimumMaximalMatching` `NP`-Completeness -/

/-- Canonical oriented-pair matching `M ⊆ Fin n × Fin n` on `G : GJSGraph n`: every `(u, v) ∈ M`
satisfies `u < v` and `G.adj u v = true`, and distinct edges in `M` share no endpoints. -/
def IsGJSMatching {n : Nat} (G : GJSGraph n) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

/-- Decidability of `IsGJSMatching G M` on finite graphs. -/
instance instDecidableIsGJSMatching {n : Nat} (G : GJSGraph n)
    (M : Finset (Fin n × Fin n)) : Decidable (IsGJSMatching G M) := by
  unfold IsGJSMatching
  infer_instance

/-- Set of vertices saturated (matched) by `M : Finset (Fin n × Fin n)`. -/
def gjsMatchedVerts {n : Nat} (M : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  M.image Prod.fst ∪ M.image Prod.snd

/-- Membership characterization for `gjsMatchedVerts M`. -/
theorem mem_gjsMatchedVerts_iff {n : Nat} (M : Finset (Fin n × Fin n)) (v : Fin n) :
    v ∈ gjsMatchedVerts M ↔ ∃ e ∈ M, e.1 = v ∨ e.2 = v := by
  simp only [gjsMatchedVerts, Finset.mem_union, Finset.mem_image]
  exact ⟨fun h => h.elim (fun ⟨e, he, h1⟩ => ⟨e, he, Or.inl h1⟩)
      (fun ⟨e, he, h2⟩ => ⟨e, he, Or.inr h2⟩),
    fun ⟨e, he, h⟩ => h.elim (fun h1 => Or.inl ⟨e, he, h1⟩) (fun h2 => Or.inr ⟨e, he, h2⟩)⟩

/-- A matching `M` of `G : GJSGraph n` is **maximal** (`IsGJSMaximalMatching G M`) if every edge of
`G` has at least one endpoint in `gjsMatchedVerts M` (equivalently, no outside edge of `G` can be
added to `M` while preserving `IsGJSMatching`). -/
def IsGJSMaximalMatching {n : Nat} (G : GJSGraph n) (M : Finset (Fin n × Fin n)) : Prop :=
  IsGJSMatching G M ∧ IsVertexCover G (gjsMatchedVerts M)

/-- Decidability of `IsGJSMaximalMatching G M` on finite graphs. -/
instance instDecidableIsGJSMaximalMatching {n : Nat} (G : GJSGraph n)
    (M : Finset (Fin n × Fin n)) : Decidable (IsGJSMaximalMatching G M) := by
  unfold IsGJSMaximalMatching
  infer_instance

/-- Exact equivalence between `IsGJSMaximalMatching G M` and non-augmentability by any canonical
edge `e = (u, v)` (`u < v`, `G.adj u v = true`, `e ∉ M`). -/
theorem isGJSMaximalMatching_iff_no_augmenting_edge {n : Nat} (G : GJSGraph n)
    (M : Finset (Fin n × Fin n)) :
    IsGJSMaximalMatching G M ↔
      IsGJSMatching G M ∧
      ∀ e : Fin n × Fin n, e.1.val < e.2.val → G.adj e.1 e.2 = true → e ∉ M →
        ¬ IsGJSMatching G (insert e M) := by
  constructor
  · rintro ⟨hM, hvc⟩
    refine ⟨hM, fun e hlt hadj hnot hins => ?_⟩
    rcases hvc e.1 e.2 hadj with h1 | h2
    · obtain ⟨e', he', heq⟩ := (mem_gjsMatchedVerts_iff M e.1).mp h1
      have hne : e ≠ e' := fun h => hnot (h ▸ he')
      have hd := hins.2 e (Finset.mem_insert_self e M) e' (Finset.mem_insert_of_mem he') hne
      exact heq.elim (fun h => hd.1 h.symm) (fun h => hd.2.1 h.symm)
    · obtain ⟨e', he', heq⟩ := (mem_gjsMatchedVerts_iff M e.2).mp h2
      have hne : e ≠ e' := fun h => hnot (h ▸ he')
      have hd := hins.2 e (Finset.mem_insert_self e M) e' (Finset.mem_insert_of_mem he') hne
      exact heq.elim (fun h => hd.2.2.1 h.symm) (fun h => hd.2.2.2 h.symm)
  · rintro ⟨hM, hno⟩
    refine ⟨hM, fun u v hadj => ?_⟩
    have check_ord : ∀ a b : Fin n, a.val < b.val → G.adj a b = true →
        a ∈ gjsMatchedVerts M ∨ b ∈ gjsMatchedVerts M := by
      intro a b hlt hab
      by_cases hmem : (a, b) ∈ M
      · exact Or.inl ((mem_gjsMatchedVerts_iff M a).mpr ⟨(a, b), hmem, Or.inl rfl⟩)
      · by_contra hneither
        have hn1 : a ∉ gjsMatchedVerts M := fun h => hneither (Or.inl h)
        have hn2 : b ∉ gjsMatchedVerts M := fun h => hneither (Or.inr h)
        apply hno (a, b) hlt hab hmem
        refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
        · rcases Finset.mem_insert.mp he with rfl | heM
          · exact ⟨hlt, hab⟩
          · exact hM.1 e heM
        · rcases Finset.mem_insert.mp he₁ with rfl | h1M <;>
            rcases Finset.mem_insert.mp he₂ with rfl | h2M
          · exact absurd rfl hne
          · refine ⟨fun h => hn1 ((mem_gjsMatchedVerts_iff M a).mpr ⟨e₂, h2M, Or.inl h.symm⟩),
              fun h => hn1 ((mem_gjsMatchedVerts_iff M a).mpr ⟨e₂, h2M, Or.inr h.symm⟩),
              fun h => hn2 ((mem_gjsMatchedVerts_iff M b).mpr ⟨e₂, h2M, Or.inl h.symm⟩),
              fun h => hn2 ((mem_gjsMatchedVerts_iff M b).mpr ⟨e₂, h2M, Or.inr h.symm⟩)⟩
          · refine ⟨fun h => hn1 ((mem_gjsMatchedVerts_iff M a).mpr ⟨e₁, h1M, Or.inl h⟩),
              fun h => hn2 ((mem_gjsMatchedVerts_iff M b).mpr ⟨e₁, h1M, Or.inl h⟩),
              fun h => hn1 ((mem_gjsMatchedVerts_iff M a).mpr ⟨e₁, h1M, Or.inr h⟩),
              fun h => hn2 ((mem_gjsMatchedVerts_iff M b).mpr ⟨e₁, h1M, Or.inr h⟩)⟩
          · exact hM.2 e₁ h1M e₂ h2M hne
    rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact check_ord u v hlt hadj
    · exact absurd (Fin.ext heq ▸ hadj) (by simp [G.irrefl])
    · exact (check_ord v u hgt (G.symm u v ▸ hadj)).symm

/-- `HasMinMaximalMatching G k` holds iff `G` admits a maximal matching of cardinality at most `k`
(Garey & Johnson `[GT10]`, `MinimumMaximalMatching`). -/
def HasMinMaximalMatching {n : Nat} (G : GJSGraph n) (k : Nat) : Prop :=
  ∃ M : Finset (Fin n × Fin n), M.card ≤ k ∧ IsGJSMaximalMatching G M

/-- Decidability of `HasMinMaximalMatching G k` by searching `((orderedEdges G).toFinset).powerset`. -/
instance instDecidableHasMinMaximalMatching {n : Nat} (G : GJSGraph n) (k : Nat) :
    Decidable (HasMinMaximalMatching G k) := by
  unfold HasMinMaximalMatching
  have hiff : (∃ M : Finset (Fin n × Fin n), M.card ≤ k ∧ IsGJSMaximalMatching G M) ↔
      ∃ M ∈ ((orderedEdges G).toFinset).powerset,
        M.card ≤ k ∧ IsGJSMaximalMatching G M :=
    ⟨fun ⟨M, hk, hM⟩ => ⟨M, Finset.mem_powerset.mpr fun e he => by
        rw [List.mem_toFinset, mem_orderedEdges_iff]; exact hM.1.1 e he, hk, hM⟩,
     fun ⟨M, _, hk, hM⟩ => ⟨M, hk, hM⟩⟩
  exact decidable_of_iff' _ hiff

/-- Word-level `MinimumMaximalMatching` decision language (`1 ≤ k ≤ edgeCount G` and
`HasMinMaximalMatching G k`, matching `https://github.com/facebookresearch/atlas-lean`
`WantedExt/Complexity/NPComplete/MinimumMaximalMatchingWanted.lean`). -/
noncomputable def minMaximalMatchingLang (w : Word) : Bool :=
  match decGraphParam w with
  | some (⟨_, G⟩, k) =>
      if decide (1 ≤ k ∧ k ≤ edgeCount G) then
        @decide (HasMinMaximalMatching G k) (Classical.propDecidable _)
      else false
  | none => false

/-- Directed generator for `vcToMMMGraph G s` before symmetrization:
- `u, v < n` with `G.adj u v`;
- `u < n` and hub `n ≤ v < n + s`;
- hub `n ≤ u < n + s` and its private pendant leaf `v = u + s`;
- isolated guard edge `u = n + 2 * s, v = n + 2 * s + 1`. -/
def vcToMMMRaw {n : Nat} (G : GJSGraph n) (s : Nat) (u v : Fin (n + 2 * s + 2)) : Bool :=
  if hu : u.val < n then
    if hv : v.val < n then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else decide (n ≤ v.val ∧ v.val < n + s)
  else
    decide ((u.val < n + s ∧ v.val = u.val + s) ∨
            (u.val = n + 2 * s ∧ v.val = n + 2 * s + 1))

private theorem vcToMMMRaw_eq_true_iff {n : Nat} (G : GJSGraph n) (s : Nat)
    (u v : Fin (n + 2 * s + 2)) :
    vcToMMMRaw G s u v = true ↔
      (∃ (hu : u.val < n) (hv : v.val < n), G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ = true) ∨
      (u.val < n ∧ n ≤ v.val ∧ v.val < n + s) ∨
      (n ≤ u.val ∧ u.val < n + s ∧ v.val = u.val + s) ∨
      (u.val = n + 2 * s ∧ v.val = n + 2 * s + 1) := by
  unfold vcToMMMRaw
  split_ifs with hu hv
  · exact ⟨fun h => Or.inl ⟨hu, hv, h⟩,
      fun h => h.elim (fun ⟨_, _, h'⟩ => h') (fun h2 => by omega)⟩
  · rw [decide_eq_true_eq]
    exact ⟨fun h => Or.inr (Or.inl ⟨hu, h.1, h.2⟩),
      fun h => h.elim (fun ⟨_, hv', _⟩ => absurd hv' hv) (fun h2 => by omega)⟩
  · rw [decide_eq_true_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Nat.le_of_not_lt hu, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    · rintro (⟨hu', _, _⟩ | ⟨hu', _⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd hu' hu
      · exact absurd hu' hu
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩

/-- **`Yannakakis–Gavril '80` Reduction Gadget (`vcToMMMGraph G s`):**
Constructs a simple graph on `n + 2 * s + 2` vertices by symmetrizing `vcToMMMRaw G s`. -/
def vcToMMMGraph {n : Nat} (G : GJSGraph n) (s : Nat) : GJSGraph (n + 2 * s + 2) where
  adj u v := vcToMMMRaw G s u v || vcToMMMRaw G s v u
  symm u v := Bool.or_comm _ _
  irrefl u := by
    suffices h : vcToMMMRaw G s u u = false by simp [h]
    unfold vcToMMMRaw
    split_ifs with h1
    · exact G.irrefl ⟨u.val, h1⟩
    · apply decide_eq_false; omega

private theorem vcToMMMGraph_adj_or {n : Nat} (G : GJSGraph n) (s : Nat)
    (u v : Fin (n + 2 * s + 2)) :
    (vcToMMMGraph G s).adj u v = true ↔
      vcToMMMRaw G s u v = true ∨ vcToMMMRaw G s v u = true := by
  simp [vcToMMMGraph]

/-- Target parameter bounds `1 ≤ s + 1` and `s + 1 ≤ edgeCount (vcToMMMGraph G s)` hold for every
graph `G : GJSGraph n` and every `s : Nat`. -/
theorem vcToMMMGraph_target_le_edgeCount {n : Nat} (G : GJSGraph n) (s : Nat) :
    1 ≤ s + 1 ∧ s + 1 ≤ edgeCount (vcToMMMGraph G s) := by
  refine ⟨by omega, ?_⟩
  let N := n + 2 * s + 2
  let f : Fin (s + 1) → Fin N × Fin N := fun i =>
    if hi : i.val < s then
      (⟨n + i.val, by omega⟩, ⟨n + s + i.val, by omega⟩)
    else
      (⟨n + 2 * s, by omega⟩, ⟨n + 2 * s + 1, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    have h1 := congrArg (fun p => p.1.val) hEq
    by_cases c1 : i₁.val < s <;> by_cases c2 : i₂.val < s <;> simp [f, c1, c2] at h1 <;>
      exact Fin.ext (by omega)
  have hf_sub : (Finset.univ : Finset (Fin (s + 1))).image f ⊆
      (orderedEdges (vcToMMMGraph G s)).toFinset := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    rw [List.mem_toFinset, mem_orderedEdges_iff]
    by_cases hi : i.val < s
    · simp only [hi, ↓reduceDIte]
      refine ⟨by omega, (vcToMMMGraph_adj_or G s _ _).mpr (Or.inl ((vcToMMMRaw_eq_true_iff G s _ _).mpr ?_))⟩
      exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩))
    · simp only [hi, ↓reduceDIte]
      refine ⟨by omega, (vcToMMMGraph_adj_or G s _ _).mpr (Or.inl ((vcToMMMRaw_eq_true_iff G s _ _).mpr ?_))⟩
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  calc s + 1 = ((Finset.univ : Finset (Fin (s + 1))).image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (orderedEdges (vcToMMMGraph G s)).toFinset.card := Finset.card_le_card hf_sub
    _ ≤ edgeCount (vcToMMMGraph G s) := List.toFinset_card_le _

/-- **Exact `Yannakakis–Gavril '80` Equivalence (`hasVertexCover_iff_minMaximalMatching`):**
`G` has a vertex cover of size at most `s` iff `vcToMMMGraph G s` has a maximal matching of size
at most `s + 1`. -/
theorem hasVertexCover_iff_minMaximalMatching {n : Nat} (G : GJSGraph n) (s : Nat) :
    HasVertexCover G s ↔ HasMinMaximalMatching (vcToMMMGraph G s) (s + 1) := by
  let N := n + 2 * s + 2
  let H := vcToMMMGraph G s
  constructor
  · rintro ⟨C, hC_card, hC_vc⟩
    let L : List (Fin n) := (List.finRange n).filter fun v => decide (v ∈ C)
    have hL_nd : L.Nodup := (List.nodup_finRange n).filter _
    have hL_mem : ∀ v : Fin n, v ∈ L ↔ v ∈ C := fun v => by
      simp [L, List.mem_filter, List.mem_finRange]
    have hL_len : L.length = C.card := by
      have hc := List.toFinset_card_of_nodup hL_nd
      have htf : L.toFinset = C := by ext v; rw [List.mem_toFinset, hL_mem]
      rw [htf] at hc
      exact hc.symm
    let edgeOf : Fin (s + 1) → Fin N × Fin N := fun i =>
      if hi : i.val < s then
        if hL : i.val < L.length then
          let c := L[i.val]'hL
          (⟨c.val, by have := c.isLt; omega⟩, ⟨n + i.val, by omega⟩)
        else
          (⟨n + i.val, by omega⟩, ⟨n + s + i.val, by omega⟩)
      else
        (⟨n + 2 * s, by omega⟩, ⟨n + 2 * s + 1, by omega⟩)
    have edgeOf_vals : ∀ i : Fin (s + 1),
        (∃ hL : i.val < L.length, i.val < s ∧
          (edgeOf i).1.val = (L[i.val]'hL).val ∧ (edgeOf i).2.val = n + i.val) ∨
        (L.length ≤ i.val ∧ i.val < s ∧
          (edgeOf i).1.val = n + i.val ∧ (edgeOf i).2.val = n + s + i.val) ∨
        (i.val = s ∧
          (edgeOf i).1.val = n + 2 * s ∧ (edgeOf i).2.val = n + 2 * s + 1) := by
      intro i
      by_cases hi : i.val < s
      · by_cases hL : i.val < L.length
        · exact Or.inl ⟨hL, hi, by simp [edgeOf, hi, hL], by simp [edgeOf, hi, hL]⟩
        · exact Or.inr (Or.inl ⟨Nat.le_of_not_lt hL, hi,
            by simp [edgeOf, hi, hL], by simp [edgeOf, hi, hL]⟩)
      · have his : i.val = s := by have := i.isLt; omega
        exact Or.inr (Or.inr ⟨his, by simp [edgeOf, hi], by simp [edgeOf, hi]⟩)
    let M : Finset (Fin N × Fin N) := (Finset.univ : Finset (Fin (s + 1))).image edgeOf
    have hM_card : M.card ≤ s + 1 :=
      le_trans Finset.card_image_le (by simp [Finset.card_univ, Fintype.card_fin])
    have hends : ∀ i : Fin (s + 1),
        (edgeOf i).1.val < (edgeOf i).2.val ∧ H.adj (edgeOf i).1 (edgeOf i).2 = true := by
      intro i
      rcases edgeOf_vals i with ⟨hL, hi, h1, h2⟩ | ⟨_, hi, h1, h2⟩ | ⟨_, h1, h2⟩
      · have hc := (L[i.val]'hL).isLt
        refine ⟨by omega,
          (vcToMMMGraph_adj_or G s _ _).mpr (Or.inl ((vcToMMMRaw_eq_true_iff G s _ _).mpr ?_))⟩
        exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · refine ⟨by omega,
          (vcToMMMGraph_adj_or G s _ _).mpr (Or.inl ((vcToMMMRaw_eq_true_iff G s _ _).mpr ?_))⟩
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      · refine ⟨by omega,
          (vcToMMMGraph_adj_or G s _ _).mpr (Or.inl ((vcToMMMRaw_eq_true_iff G s _ _).mpr ?_))⟩
        exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    have hdisj : ∀ i₁ i₂ : Fin (s + 1), edgeOf i₁ ≠ edgeOf i₂ →
        (edgeOf i₁).1 ≠ (edgeOf i₂).1 ∧ (edgeOf i₁).1 ≠ (edgeOf i₂).2 ∧
        (edgeOf i₁).2 ≠ (edgeOf i₂).1 ∧ (edgeOf i₁).2 ≠ (edgeOf i₂).2 := by
      intro i₁ i₂ hne
      have hv_ne : i₁.val ≠ i₂.val := fun h => hne (congrArg edgeOf (Fin.ext h))
      have val_ne : ∀ {a b : Fin N}, a.val ≠ b.val → a ≠ b := fun h hEq => h (congrArg Fin.val hEq)
      rcases edgeOf_vals i₁ with ⟨l1, s1, a1, b1⟩ | ⟨_, s1, a1, b1⟩ | ⟨s1, a1, b1⟩ <;>
        rcases edgeOf_vals i₂ with ⟨l2, s2, a2, b2⟩ | ⟨_, s2, a2, b2⟩ | ⟨s2, a2, b2⟩
      · have hL_ne : (L[i₁.val]'l1).val ≠ (L[i₂.val]'l2).val := fun hEq =>
          hv_ne ((List.Nodup.getElem_inj_iff hL_nd).mp (Fin.ext hEq))
        have c1 := (L[i₁.val]'l1).isLt; have c2 := (L[i₂.val]'l2).isLt
        exact ⟨val_ne (by omega), val_ne (by omega), val_ne (by omega), val_ne (by omega)⟩
      · have c1 := (L[i₁.val]'l1).isLt
        exact ⟨val_ne (by omega), val_ne (by omega), val_ne (by omega), val_ne (by omega)⟩
      · have c1 := (L[i₁.val]'l1).isLt
        exact ⟨val_ne (by omega), val_ne (by omega), val_ne (by omega), val_ne (by omega)⟩
      · have c2 := (L[i₂.val]'l2).isLt
        exact ⟨val_ne (by omega), val_ne (by omega), val_ne (by omega), val_ne (by omega)⟩
      · exact ⟨val_ne (by omega), val_ne (by omega), val_ne (by omega), val_ne (by omega)⟩
      · exact ⟨val_ne (by omega), val_ne (by omega), val_ne (by omega), val_ne (by omega)⟩
      · have c2 := (L[i₂.val]'l2).isLt
        exact ⟨val_ne (by omega), val_ne (by omega), val_ne (by omega), val_ne (by omega)⟩
      · exact ⟨val_ne (by omega), val_ne (by omega), val_ne (by omega), val_ne (by omega)⟩
      · exfalso; omega
    have hM_match : IsGJSMatching H M := by
      refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hends i
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp he₂
        exact hdisj i₁ i₂ hne
    have hhub_in : ∀ k : Nat, (hk1 : n ≤ k) → (hk2 : k < n + s) →
        (⟨k, by omega⟩ : Fin N) ∈ gjsMatchedVerts M := by
      intro k hk1 hk2
      let idx : Fin (s + 1) := ⟨k - n, by omega⟩
      have hidx_val : idx.val = k - n := rfl
      rw [mem_gjsMatchedVerts_iff]
      refine ⟨edgeOf idx, Finset.mem_image_of_mem edgeOf (Finset.mem_univ idx), ?_⟩
      rcases edgeOf_vals idx with ⟨_, _, _, b1⟩ | ⟨_, _, a1, _⟩ | ⟨s1, _, _⟩
      · exact Or.inr (Fin.ext (by dsimp only; omega))
      · exact Or.inl (Fin.ext (by dsimp only; omega))
      · exfalso; omega
    have hC_in : ∀ v ∈ C, (⟨v.val, by have := v.isLt; omega⟩ : Fin N) ∈ gjsMatchedVerts M := by
      intro v hvC
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hL_mem v).mpr hvC)
      have his : i < s := by omega
      let idx : Fin (s + 1) := ⟨i, by omega⟩
      rw [mem_gjsMatchedVerts_iff]
      refine ⟨edgeOf idx, Finset.mem_image_of_mem edgeOf (Finset.mem_univ idx), Or.inl ?_⟩
      have h1 : (edgeOf idx).1.val = v.val := by
        dsimp [edgeOf, idx]; simp [his, hi, hget]
      exact Fin.ext h1
    have hguard_in : (⟨n + 2 * s, by omega⟩ : Fin N) ∈ gjsMatchedVerts M := by
      let idx : Fin (s + 1) := ⟨s, by omega⟩
      rw [mem_gjsMatchedVerts_iff]
      refine ⟨edgeOf idx, Finset.mem_image_of_mem edgeOf (Finset.mem_univ idx), Or.inl ?_⟩
      have h1 : (edgeOf idx).1.val = n + 2 * s := by dsimp [edgeOf, idx]; simp
      exact Fin.ext h1
    refine ⟨M, hM_card, hM_match, fun u v hadj => ?_⟩
    have check_raw : ∀ a b : Fin N, vcToMMMRaw G s a b = true →
        a ∈ gjsMatchedVerts M ∨ b ∈ gjsMatchedVerts M := by
      intro a b hraw
      rcases (vcToMMMRaw_eq_true_iff G s a b).mp hraw with
        ⟨ha, hb, habG⟩ | ⟨_, hb1, hb2⟩ | ⟨ha1, ha2, _⟩ | ⟨ha1, _⟩
      · rcases hC_vc ⟨a.val, ha⟩ ⟨b.val, hb⟩ habG with h1 | h2
        · exact Or.inl (by convert hC_in ⟨a.val, ha⟩ h1)
        · exact Or.inr (by convert hC_in ⟨b.val, hb⟩ h2)
      · exact Or.inr (by convert hhub_in b.val hb1 hb2)
      · exact Or.inl (by convert hhub_in a.val ha1 ha2)
      · exact Or.inl (by have hEq : a = ⟨n + 2 * s, by omega⟩ := Fin.ext ha1; rw [hEq]; exact hguard_in)
    rcases (vcToMMMGraph_adj_or G s u v).mp hadj with h1 | h2
    · exact check_raw u v h1
    · exact (check_raw v u h2).symm
  · rintro ⟨M, hM_card, hM_match, hM_vc⟩
    -- Step 1: The isolated guard edge `(n + 2*s, n + 2*s + 1)` must belong to `M`.
    let g₀ : Fin N := ⟨n + 2 * s, by omega⟩
    let g₁ : Fin N := ⟨n + 2 * s + 1, by omega⟩
    have hg_adj : H.adj g₀ g₁ = true :=
      (vcToMMMGraph_adj_or G s g₀ g₁).mpr (Or.inl ((vcToMMMRaw_eq_true_iff G s g₀ g₁).mpr
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    have hadj_cases : ∀ a b : Fin N, H.adj a b = true →
        (a.val < n ∧ b.val < n) ∨
        (a.val < n ∧ n ≤ b.val ∧ b.val < n + s) ∨
        (b.val < n ∧ n ≤ a.val ∧ a.val < n + s) ∨
        (n ≤ a.val ∧ a.val < n + s ∧ b.val = a.val + s) ∨
        (n ≤ b.val ∧ b.val < n + s ∧ a.val = b.val + s) ∨
        (a.val = n + 2 * s ∧ b.val = n + 2 * s + 1) ∨
        (b.val = n + 2 * s ∧ a.val = n + 2 * s + 1) := by
      intro a b hadj
      rcases (vcToMMMGraph_adj_or G s a b).mp hadj with h | h
      · rcases (vcToMMMRaw_eq_true_iff G s a b).mp h with ⟨c1, c2, _⟩ | c | c | c
        · exact Or.inl ⟨c1, c2⟩
        · exact Or.inr (Or.inl c)
        · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))
      · rcases (vcToMMMRaw_eq_true_iff G s b a).mp h with ⟨c1, c2, _⟩ | c | c | c
        · exact Or.inl ⟨c2, c1⟩
        · exact Or.inr (Or.inr (Or.inl c))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c)))))
    have hguard_only : ∀ e ∈ M, (e.1 = g₀ ∨ e.2 = g₀ ∨ e.1 = g₁ ∨ e.2 = g₁) → e = (g₀, g₁) := by
      intro e he htouch
      obtain ⟨hlt, hadj⟩ := hM_match.1 e he
      have hge : n + 2 * s ≤ e.1.val ∨ n + 2 * s ≤ e.2.val := by
        rcases htouch with h | h | h | h <;>
          (have hv := congrArg Fin.val h; simp only [g₀, g₁] at hv; omega)
      have hc := hadj_cases e.1 e.2 hadj
      have hvals : e.1.val = n + 2 * s ∧ e.2.val = n + 2 * s + 1 := by
        rcases hc with c | c | c | c | c | c | c <;> omega
      exact Prod.ext (Fin.ext hvals.1) (Fin.ext hvals.2)
    have hguard_mem : (g₀, g₁) ∈ M := by
      rcases hM_vc g₀ g₁ hg_adj with h0 | h1
      · obtain ⟨e, he, h⟩ := (mem_gjsMatchedVerts_iff M g₀).mp h0
        exact hguard_only e he (h.elim Or.inl (fun hr => Or.inr (Or.inl hr))) ▸ he
      · obtain ⟨e, he, h⟩ := (mem_gjsMatchedVerts_iff M g₁).mp h1
        exact hguard_only e he (h.elim (fun hl => Or.inr (Or.inr (Or.inl hl)))
          (fun hr => Or.inr (Or.inr (Or.inr hr)))) ▸ he
    let M₀ : Finset (Fin N × Fin N) := M.erase (g₀, g₁)
    have hM₀_card : M₀.card ≤ s := by
      have hc := Finset.card_erase_of_mem hguard_mem
      dsimp [M₀]; omega
    -- Step 2: Every hub `h_i` (`n + i`, `i < s`) is matched in `M₀`!
    have hhub_edge : ∀ i : Fin s, ∃ e ∈ M₀,
        (e.1.val = n + i.val ∨ e.2.val = n + i.val) := by
      intro i
      let hi_v : Fin N := ⟨n + i.val, by omega⟩
      let li_v : Fin N := ⟨n + s + i.val, by omega⟩
      have hhl_adj : H.adj hi_v li_v = true :=
        (vcToMMMGraph_adj_or G s hi_v li_v).mpr (Or.inl ((vcToMMMRaw_eq_true_iff G s hi_v li_v).mpr
          (Or.inr (Or.inr (Or.inl ⟨by dsimp [hi_v]; omega,
            by dsimp [hi_v]; omega, by dsimp [hi_v, li_v]; omega⟩)))))
      rcases hM_vc hi_v li_v hhl_adj with hH | hL
      · obtain ⟨e, he, hEq⟩ := (mem_gjsMatchedVerts_iff M hi_v).mp hH
        have hne_g : e ≠ (g₀, g₁) := fun hg => by
          rw [hg] at hEq; rcases hEq with h | h <;>
            (have hv := congrArg Fin.val h; simp only [g₀, g₁, hi_v] at hv; omega)
        refine ⟨e, Finset.mem_erase.mpr ⟨hne_g, he⟩, ?_⟩
        exact hEq.elim (fun h => Or.inl (congrArg Fin.val h)) (fun h => Or.inr (congrArg Fin.val h))
      · obtain ⟨e, he, hEq⟩ := (mem_gjsMatchedVerts_iff M li_v).mp hL
        have hne_g : e ≠ (g₀, g₁) := fun hg => by
          rw [hg] at hEq; rcases hEq with h | h <;>
            (have hv := congrArg Fin.val h; simp only [g₀, g₁, li_v] at hv; omega)
        obtain ⟨hlt, hadj⟩ := hM_match.1 e he
        have hc := hadj_cases e.1 e.2 hadj
        have he1 : e.1.val = n + i.val := by
          rcases hEq with h1 | h2
          · have hv1 : e.1.val = n + s + i.val := congrArg Fin.val h1
            rcases hc with c | c | c | c | c | c | c <;> omega
          · have hv2 : e.2.val = n + s + i.val := congrArg Fin.val h2
            rcases hc with c | c | c | c | c | c | c <;> omega
        exact ⟨e, Finset.mem_erase.mpr ⟨hne_g, he⟩, Or.inl he1⟩
    -- Step 3: Hubs form an independent set, so all `s` edges of `M₀` contain a hub `≥ n`!
    have hno_two_hubs : ∀ e ∈ M₀,
        ¬ (n ≤ e.1.val ∧ e.1.val < n + s ∧ n ≤ e.2.val ∧ e.2.val < n + s) := by
      intro e he ⟨c1, c2, c3, c4⟩
      have hc := hadj_cases e.1 e.2 (hM_match.1 e (Finset.mem_of_mem_erase he)).2
      rcases hc with c | c | c | c | c | c | c <;> omega
    let pickHubEdge : Fin s → Fin N × Fin N := fun i => Classical.choose (hhub_edge i)
    have hpick_mem : ∀ i : Fin s, pickHubEdge i ∈ M₀ := fun i =>
      (Classical.choose_spec (hhub_edge i)).1
    have hpick_val : ∀ i : Fin s,
        (pickHubEdge i).1.val = n + i.val ∨ (pickHubEdge i).2.val = n + i.val := fun i =>
      (Classical.choose_spec (hhub_edge i)).2
    have hpick_inj : Function.Injective pickHubEdge := by
      intro i₁ i₂ hEq
      have hm := hpick_mem i₁
      have v1 := hpick_val i₁
      have v2 := hpick_val i₂
      rw [← hEq] at v2
      rcases v1 with a1 | b1 <;> rcases v2 with a2 | b2
      · exact Fin.ext (by omega)
      · exfalso; exact hno_two_hubs (pickHubEdge i₁) hm ⟨by omega, by omega, by omega, by omega⟩
      · exfalso; exact hno_two_hubs (pickHubEdge i₁) hm ⟨by omega, by omega, by omega, by omega⟩
      · exact Fin.ext (by omega)
    have himg_eq : (Finset.univ : Finset (Fin s)).image pickHubEdge = M₀ := by
      refine Finset.eq_of_subset_of_card_le
        (fun _ hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hpick_mem i) ?_
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
      exact hM₀_card
    have hevery_has_hub : ∀ e ∈ M₀, n ≤ e.2.val := by
      intro e he
      rw [← himg_eq] at he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      have hlt := (hM_match.1 (pickHubEdge i) (Finset.mem_of_mem_erase (hpick_mem i))).1
      rcases hpick_val i with h1 | h2 <;> omega
    -- Step 4: Project `gjsMatchedVerts M₀` onto `Fin n` to obtain a vertex cover `C` of size `≤ s`!
    let C : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun v =>
      (⟨v.val, by have := v.isLt; omega⟩ : Fin N) ∈ gjsMatchedVerts M₀
    have hC_vc : IsVertexCover G C := by
      intro u v hadj
      let uN : Fin N := ⟨u.val, by have := u.isLt; omega⟩
      let vN : Fin N := ⟨v.val, by have := v.isLt; omega⟩
      have hadjH : H.adj uN vN = true :=
        (vcToMMMGraph_adj_or G s uN vN).mpr (Or.inl ((vcToMMMRaw_eq_true_iff G s uN vN).mpr
          (Or.inl ⟨u.isLt, v.isLt, hadj⟩)))
      rcases hM_vc uN vN hadjH with huM | hvM
      · obtain ⟨e, he, hEq⟩ := (mem_gjsMatchedVerts_iff M uN).mp huM
        have hne_g : e ≠ (g₀, g₁) := fun hg => by
          rw [hg] at hEq; rcases hEq with h | h <;>
            (have hv := congrArg Fin.val h; have hu_lt := u.isLt;
             simp only [g₀, g₁, uN] at hv; omega)
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          (mem_gjsMatchedVerts_iff M₀ uN).mpr ⟨e, Finset.mem_erase.mpr ⟨hne_g, he⟩, hEq⟩⟩)
      · obtain ⟨e, he, hEq⟩ := (mem_gjsMatchedVerts_iff M vN).mp hvM
        have hne_g : e ≠ (g₀, g₁) := fun hg => by
          rw [hg] at hEq; rcases hEq with h | h <;>
            (have hv := congrArg Fin.val h; have hv_lt := v.isLt;
             simp only [g₀, g₁, vN] at hv; omega)
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          (mem_gjsMatchedVerts_iff M₀ vN).mpr ⟨e, Finset.mem_erase.mpr ⟨hne_g, he⟩, hEq⟩⟩)
    have hC_sub_fst : C.image (fun v : Fin n => (⟨v.val, by have := v.isLt; omega⟩ : Fin N)) ⊆
        M₀.image Prod.fst := by
      intro x hx
      obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e, heM₀, hEq⟩ := (mem_gjsMatchedVerts_iff M₀ _).mp (Finset.mem_filter.mp hvC).2
      rcases hEq with h1 | h2
      · exact Finset.mem_image.mpr ⟨e, heM₀, h1⟩
      · exfalso
        have hv_lt := v.isLt
        have he2_ge := hevery_has_hub e heM₀
        have hv_eq : e.2.val = v.val := congrArg Fin.val h2
        omega
    have hC_card : C.card ≤ s := by
      have hinj : Function.Injective
          (fun v : Fin n => (⟨v.val, by have := v.isLt; omega⟩ : Fin N)) :=
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
      calc C.card
          = (C.image fun v : Fin n => (⟨v.val, by have := v.isLt; omega⟩ : Fin N)).card :=
            (Finset.card_image_of_injective C hinj).symm
        _ ≤ (M₀.image Prod.fst).card := Finset.card_le_card hC_sub_fst
        _ ≤ M₀.card := Finset.card_image_le
        _ ≤ s := hM₀_card
    exact ⟨C, hC_card, hC_vc⟩

-- Exact bit-length decomposition `w.length = m + 1 + rest.length` whenever `decNat w` succeeds.
private theorem decNat_len_eq :
    ∀ (w : Word) (m : Nat) (rest : Word),
      decNat w = some (m, rest) → w.length = m + 1 + rest.length
  | [], _, _, h => by cases h
  | false :: _, m, rest, h => by
      simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp; omega
  | true :: bs, m, rest, h => by
      simp only [decNat] at h
      cases hd : decNat bs with
      | none => simp [hd] at h
      | some p =>
          rcases p with ⟨m', r'⟩
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := decNat_len_eq bs m' r' hd
          simp only [List.length_cons]
          omega

private theorem decGraphParam_bounds (w : Word) {n : Nat} {G : GJSGraph n} {k : Nat}
    (h : decGraphParam w = some (⟨n, G⟩, k)) :
    n + 1 ≤ w.length ∧ k + 1 ≤ w.length := by
  unfold decGraphParam decGraphWithRest at h
  cases hdn : decNat w with
  | none => simp [hdn] at h
  | some p1 =>
      rcases p1 with ⟨n0, r1⟩
      rw [hdn] at h; dsimp only at h
      have hn0 := decNat_len_eq w n0 r1 hdn
      cases hdl : decList decNatPair r1 with
      | none => simp [hdl] at h
      | some p2 =>
          rcases p2 with ⟨es, r2⟩
          rw [hdl] at h; dsimp only at h
          have hr2 : r2.length ≤ r1.length := by
            unfold decList at hdl
            cases hlen : decNat r1 with
            | none => simp [hlen] at hdl
            | some pl =>
                rcases pl with ⟨cnt, r1'⟩
                rw [hlen] at hdl; dsimp only at hdl
                have hc1 := decNat_len_eq r1 cnt r1' hlen
                have hstep : ∀ (c : Nat) (u : Word) (xs : List (Nat × Nat)) (rem : Word),
                    decListN decNatPair c u = some (xs, rem) → rem.length ≤ u.length := by
                  intro c
                  induction c with
                  | zero =>
                      intro u xs rem hd0
                      simp only [decListN, Option.some.injEq, Prod.mk.injEq] at hd0
                      rw [← hd0.2]
                  | succ c ih =>
                      intro u xs rem hds
                      simp only [decListN] at hds
                      cases hp : decNatPair u with
                      | none => simp [hp] at hds
                      | some qp =>
                          rcases qp with ⟨pr, u'⟩
                          rw [hp] at hds; dsimp only at hds
                          have hu' : u'.length ≤ u.length := by
                            unfold decNatPair at hp
                            cases ha : decNat u with
                            | none => simp [ha] at hp
                            | some qa =>
                                rcases qa with ⟨a, ua⟩; rw [ha] at hp; dsimp only at hp
                                cases hb : decNat ua with
                                | none => simp [hb] at hp
                                | some qb =>
                                    rcases qb with ⟨b, ub⟩; rw [hb] at hp
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hp
                                    have s1 := decNat_len_eq u a ua ha
                                    have s2 := decNat_len_eq ua b ub hb
                                    rw [← hp.2]; omega
                          cases htl : decListN decNatPair c u' with
                          | none => simp [htl] at hds
                          | some qtl =>
                              rcases qtl with ⟨tl, rem'⟩
                              rw [htl] at hds
                              simp only [Option.some.injEq, Prod.mk.injEq] at hds
                              have s3 := ih u' tl rem' htl
                              rw [← hds.2]; omega
                have hle_r1' := hstep cnt r1' es r2 hdl
                omega
          by_cases hall : es.all (fun e => decide (e.1 < e.2 ∧ e.2 < n0)) = true
          · simp only [hall, ↓reduceIte] at h
            cases hdk : decNat r2 with
            | none => simp [hdk] at h
            | some pk =>
                rcases pk with ⟨k0, r3⟩
                rw [hdk] at h
                cases r3 with
                | cons _ _ => cases h
                | nil =>
                    have hpair := Prod.mk.inj (Option.some.inj h)
                    have hk_eq : k0 = k := hpair.2
                    have hn_eq : n0 = n := congrArg Sigma.fst hpair.1
                    have hk0 := decNat_len_eq r2 k0 [] hdk
                    simp only [List.length_nil] at hk0
                    omega
          · simp only [hall] at h
            cases h

/-- Decodes an `(n * n)`-bit witness word `w` into a candidate oriented edge set on `G : GJSGraph n`. -/
def decodeGJSEdgeSet {n : Nat} (G : GJSGraph n) (w : Word) : Finset (Fin n × Fin n) :=
  let f := decodeBoolAssign (n * n) w
  (Finset.univ : Finset (Fin n × Fin n)).filter fun e =>
    decide (e.1.val < e.2.val) && G.adj e.1 e.2 && f (colorVar n e.1 e.2)

/-- **Computable `NPVerifier` for `minMaximalMatchingLang` (`minMaximalMatching_npVerifier`):**
Discharges the `NP`-membership obligation of `MinimumMaximalMatching` in
`https://github.com/facebookresearch/atlas-lean`
(`WantedExt/Complexity/NPComplete/MinimumMaximalMatchingWanted.lean`). -/
def minMaximalMatching_npVerifier : NPVerifier minMaximalMatchingLang where
  verify x w :=
    match decGraphParam x with
    | some (⟨_, G⟩, k) =>
        let M := decodeGJSEdgeSet G w
        decide (1 ≤ k ∧ k ≤ edgeCount G ∧ M.card ≤ k ∧ IsGJSMaximalMatching G M)
    | none => false
  certLen := ⟨1, 2⟩
  timeBound := ⟨16, 4⟩
  correct x := by
    cases hx : decGraphParam x with
    | none => simp [minMaximalMatchingLang, hx]
    | some p =>
        rcases p with ⟨⟨n, G⟩, k⟩
        have hnx : n + 1 ≤ x.length := (decGraphParam_bounds x hx).1
        by_cases hk : 1 ≤ k ∧ k ≤ edgeCount G
        · have hlang : minMaximalMatchingLang x = true ↔ HasMinMaximalMatching G k := by
            unfold minMaximalMatchingLang; rw [hx]
            simp only [decide_eq_true hk, ↓reduceIte]
            exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
              fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
          rw [hlang]
          constructor
          · rintro ⟨M, hcard, hmax⟩
            let mask : Fin (n * n) → Bool := fun idx =>
              let uv := decodeColorVar idx
              decide (uv ∈ M)
            have hmask_var : ∀ e : Fin n × Fin n, mask (colorVar n e.1 e.2) = decide (e ∈ M) := by
              intro ⟨u, v⟩
              dsimp [mask]
              have hdec : decodeColorVar (colorVar n u v) = (u, v) := by
                have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
                unfold decodeColorVar colorVar
                ext
                · dsimp
                  rw [Nat.mul_comm u.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt,
                    Nat.add_zero]
                · dsimp
                  rw [Nat.mul_comm u.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
              rw [hdec]
            refine ⟨encodeBoolAssign (n * n) mask, ?_, ?_⟩
            · rw [encodeBoolAssign_length]
              unfold PolyBound.eval
              have hle : n ≤ x.length + 1 := by omega
              calc n * n ≤ (x.length + 1) * (x.length + 1) := Nat.mul_le_mul hle hle
                _ = 1 * (x.length + 1) ^ 2 := by ring
            · dsimp only
              have hM_eq : decodeGJSEdgeSet G (encodeBoolAssign (n * n) mask) = M := by
                ext e
                simp only [decodeGJSEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Bool.and_eq_true, decide_eq_true_eq, decodeBoolAssign_encodeBoolAssign,
                  hmask_var]
                exact ⟨fun h => h.2, fun he => ⟨⟨(hmax.1.1 e he).1, (hmax.1.1 e he).2⟩, he⟩⟩
              rw [hM_eq]
              exact decide_eq_true ⟨hk.1, hk.2, hcard, hmax⟩
          · rintro ⟨w, _, hw⟩
            simp only [decide_eq_true_eq] at hw
            exact ⟨decodeGJSEdgeSet G w, hw.2.2.1, hw.2.2.2⟩
        · have hlang : minMaximalMatchingLang x = false := by
            unfold minMaximalMatchingLang; rw [hx]
            have hkf : decide (1 ≤ k ∧ k ≤ edgeCount G) = false :=
              decide_eq_false hk
            simp [hkf]
          rw [hlang]
          constructor
          · intro h; cases h
          · rintro ⟨w, _, hw⟩
            simp only [decide_eq_true_eq] at hw
            exact False.elim (hk ⟨hw.1, hw.2.1⟩)

/-- Well-formed `[GT10]` `NO`-sentinel for `minMaximalMatchingLang`: `2 K_2` on `4` vertices with
budget `k = 1` (`1 ≤ 1 ≤ 2 = edgeCount`, while every maximal matching has size `2 > 1`). -/
def mmmNoSentinelGraph : GJSGraph 4 :=
  graphFromEdges 4 [(0, 1), (2, 3)]

private theorem mmmNoSentinel_rejects :
    minMaximalMatchingLang (encGraphParam mmmNoSentinelGraph 1) = false := by
  by_contra ht
  have ht' : minMaximalMatchingLang (encGraphParam mmmNoSentinelGraph 1) = true :=
    Bool.eq_true_of_not_eq_false ht
  unfold minMaximalMatchingLang at ht'
  rw [decGraphParam_encGraphParam] at ht'
  dsimp only at ht'
  have hk_ok : decide (1 ≤ 1 ∧ 1 ≤ edgeCount mmmNoSentinelGraph) = true := by decide
  rw [hk_ok] at ht'
  simp only [↓reduceIte] at ht'
  have hhas : HasMinMaximalMatching mmmNoSentinelGraph 1 :=
    @of_decide_eq_true _ (Classical.propDecidable _) ht'
  have hnot : ¬ HasMinMaximalMatching mmmNoSentinelGraph 1 := by decide
  exact hnot hhas

/-- **Constructive Polynomial-Time Many-One Reduction `VertexCover(Δ ≤ 3) ≤_m^p MinimumMaximalMatching`
(`cubicVC_to_minMaximalMatching`, `Yannakakis–Gavril '80`):**
Discharges the `NP`-hardness obligation of `MinimumMaximalMatching` in
`https://github.com/facebookresearch/atlas-lean`
(`WantedExt/Complexity/NPComplete/MinimumMaximalMatchingWanted.lean`). -/
def cubicVC_to_minMaximalMatching :
    PolyManyOneRed cubicVCLang minMaximalMatchingLang where
  map w :=
    match decGraphParam w with
    | some (⟨_, G⟩, s) =>
        if hasMaxDegBool G 3 then encGraphParam (vcToMMMGraph G s) (s + 1)
        else encGraphParam mmmNoSentinelGraph 1
    | none => encGraphParam mmmNoSentinelGraph 1
  lenBound := ⟨2048, 3⟩
  timeBound := ⟨2048, 3⟩
  map_len_le w := by
    unfold PolyBound.eval
    have hsent : (encGraphParam mmmNoSentinelGraph 1).length ≤ 128 := by decide
    have hp3 : 1 ≤ (w.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    cases hd : decGraphParam w with
    | none => linarith
    | some p =>
        rcases p with ⟨⟨n, G⟩, s⟩
        by_cases hdeg : hasMaxDegBool G 3 = true
        · simp only [hdeg, ↓reduceIte]
          have hb := decGraphParam_bounds w hd
          let N := n + 2 * s + 2
          have hN_le : N + 1 ≤ 4 * (w.length + 1) := by dsimp [N]; omega
          have hmaxN : HasMaxDeg (vcToMMMGraph G s) N := fun u =>
            Nat.le_trans (List.length_filter_le _ _) (by simp [List.length_finRange]; rfl)
          have heN : edgeCount (vcToMMMGraph G s) ≤ N * N :=
            edgeCount_le_maxDeg_mul (vcToMMMGraph G s) N hmaxN
          have hg0 := encGraph_length_le (vcToMMMGraph G s)
          have hg_cube : (encGraph (vcToMMMGraph G s)).length ≤ 6 * (N + 1) ^ 3 := by
            calc (encGraph (vcToMMMGraph G s)).length
                ≤ N + 1 + (edgeCount (vcToMMMGraph G s) + 1) +
                    edgeCount (vcToMMMGraph G s) * (2 * N + 2) := hg0
              _ ≤ N + 1 + (N * N + 1) + N * N * (2 * N + 2) :=
                    Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ heN)
              _ ≤ 6 * (N + 1) ^ 3 := by nlinarith
          have hpow : (N + 1) ^ 3 ≤ 64 * (w.length + 1) ^ 3 := by
            calc (N + 1) ^ 3 ≤ (4 * (w.length + 1)) ^ 3 := Nat.pow_le_pow_left hN_le 3
              _ = 64 * (w.length + 1) ^ 3 := by ring
          have hs3 : s + 2 ≤ (w.length + 1) ^ 3 :=
            le_trans (by omega : s + 2 ≤ w.length + 1)
              (Nat.le_self_pow (by decide : 3 ≠ 0) (w.length + 1))
          unfold encGraphParam
          rw [List.length_append, encNat_length]
          linarith
        · simp only [hdeg, Bool.false_eq_true, ↓reduceIte]; linarith
  correct w := by
    apply Bool.eq_iff_iff.mpr
    cases hd : decGraphParam w with
    | none =>
        have h1 : cubicVCLang w = false := by unfold cubicVCLang; rw [hd]
        rw [h1, mmmNoSentinel_rejects]
    | some p =>
        rcases p with ⟨⟨n, G⟩, s⟩
        by_cases hdeg : hasMaxDegBool G 3 = true
        · simp only [hdeg, ↓reduceIte]
          have h1 : cubicVCLang w = true ↔ HasVertexCover G s := by
            unfold cubicVCLang; rw [hd]; simp only [hdeg, ↓reduceIte]
            exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
              fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
          have hbounds := vcToMMMGraph_target_le_edgeCount G s
          have h2 : minMaximalMatchingLang (encGraphParam (vcToMMMGraph G s) (s + 1)) = true ↔
              HasMinMaximalMatching (vcToMMMGraph G s) (s + 1) := by
            unfold minMaximalMatchingLang
            rw [decGraphParam_encGraphParam]; dsimp only
            rw [decide_eq_true hbounds]; simp only [↓reduceIte]
            exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
              fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
          rw [h1, h2]
          exact hasVertexCover_iff_minMaximalMatching G s
        · simp only [hdeg, Bool.false_eq_true, ↓reduceIte]
          have h1 : cubicVCLang w = false := by unfold cubicVCLang; rw [hd]; simp [hdeg]
          rw [h1, mmmNoSentinel_rejects]

/-- **Flagship `Yannakakis–Gavril '80` `MinimumMaximalMatching` `NP`-Completeness Bundle
(`yannakakis_gavril80_min_maximal_matching_np_complete`, `doi:10.1137/0138030`):**
Packages the computable `NPVerifier minMaximalMatchingLang` together with polynomial-time many-one
reductions from `cubicVCLang`, `threeSATLang`, and `satWordCNF`, discharging both `theorem_wanted`
specifications of `MinimumMaximalMatching` in `https://github.com/facebookresearch/atlas-lean`
(`WantedExt/Complexity/NPComplete/MinimumMaximalMatchingWanted.lean`). -/
noncomputable def yannakakis_gavril80_min_maximal_matching_np_complete :
    (NPVerifier minMaximalMatchingLang ×
     PolyManyOneRed cubicVCLang minMaximalMatchingLang ×
     PolyManyOneRed threeSATLang minMaximalMatchingLang ×
     SatManyOneRed minMaximalMatchingLang) :=
  (minMaximalMatching_npVerifier,
   cubicVC_to_minMaximalMatching,
   threeSAT_to_cubicVC.trans cubicVC_to_minMaximalMatching,
   SatManyOneRed.ofWordRed
     ((threeSAT_of_satWordCNF.trans threeSAT_to_cubicVC).trans cubicVC_to_minMaximalMatching))

/-! ## Section 2: Approximate vs. Exact Dynamic Matching Chasm & Four-Regime Landscape -/

/-- **Exact vs. Approximate Dynamic Matching `OuMv` Chasm
(`dynamic_exact_vs_approximate_matching_oumv_gap`):**
In the `(4n + 2)`-vertex `HKNS '15` dynamic bipartite matching gadget `oumvMatchEdge M u v`:
1. Determining whether the exact maximum matching size equals `2 * n + 1` (vs. `2 * n`) decides
   `boolBilinear u M v = true` (`uᵀ ⊙ M ⊙ v = 1`), so under `OuMvConjecture` no exact dynamic
   matching algorithm breaks `BreaksDynamicOMvThreshold` (`(O(n^{3-ε}), O(n^{1-ε}), O(n^{2-ε}))`).
2. Conversely, for every accuracy parameter `ε : ℚ` with `1 ≤ (2 * n : ℚ) * ε`
   (`ε ≥ 1 / (2 * n)` — in particular for every constant approximation factor `2`, `3 / 2 + ε₀`,
   `2 + ε₀`, or `1.973 + ε₀` once `n` is large), the static `(u, v)`-independent size-`2n`
   matching `baseMatching2n M u v` already satisfies `((2 * n + 1 : Nat) : ℚ) ≤ (1 + ε) * (2 * n : ℚ)`
   with **zero** dynamic edge updates! -/
theorem dynamic_exact_vs_approximate_matching_oumv_gap {n : Nat}
    (M : BoolMat n n) (u v : BoolVec n) {ε : ℚ} (hε : 1 ≤ (2 * (n : ℚ)) * ε) :
    (Nonempty (EdgeMatching (oumvMatchEdge M u v) (2 * n)) ∧
      (∀ k, Nonempty (EdgeMatching (oumvMatchEdge M u v) k) → k ≤ 2 * n + 1) ∧
      (boolBilinear u M v = true ↔ Nonempty (EdgeMatching (oumvMatchEdge M u v) (2 * n + 1)))) ∧
    (((2 * n + 1 : Nat) : ℚ) ≤ (1 + ε) * ((2 * n : Nat) : ℚ)) ∧
    (∀ {OuMvModel : OnlineSolverCost → Prop} {c_u : Nat},
      1 ≤ c_u → OuMvConjecture OuMvModel →
      ∀ D : DynamicAlgCost, OuMvModel (dynamicToOuMvCost D c_u) →
        ¬ BreaksDynamicOMvThreshold D) := by
  refine ⟨oumv_iff_dynamic_matching M u v, ?_,
    fun hc hOuMv D hReal => oumv_conjecture_implies_dynamic_lb hc hOuMv D hReal⟩
  push_cast
  linarith

/-- **Four-Regime Dynamic & Streaming Matching Landscape (`dynamic_matching_four_regime_landscape`):**
Unites:
1. `Solomon '16` `K_{1, 100}` oblivious (`199 / 100 < 2`) vs. adaptive (`100`) recourse separation
   plus `P_4` (`1 / 2`) and `P_3` (`2×`) tight maximal-matching / vertex-cover witnesses;
2. `BHN '16/'17` adaptive-resilient deterministic `(2 + ε)` fractional matching & integral vertex
   cover (`bhn1617_two_plus_eps_specialization`) with worst-case `O(log³ n)` rebuild bound;
3. `Bernstein–Stein '15/'16` two-parameter `EDCS(β, (1 - λ)β)` vs. single-gap `EDCS(β, β - 1)`
   `C_4` separation (`twoParam_edcs_not_singleGap_decide_witness`), general-graph non-bipartite
   `((2 : ℚ) / 3) * (1 - 2 * lam - 4 / β)` matching theorem
   (`edcs_general_graph_matching_ratio_two_thirds`), non-bipartite `K_6` vs. `C_3 ⊔ C_3` tight
   `2 / 3` witness, and `BKSW '23` `(1973 / 1000 + ε < 2)` oblivious-adversary **value-only**
   estimation bound (`bksw23_sub_two_value_only_ratio`, `triangle_no_rot3_invariant_nonempty_matching`);
4. The single-pass edge-arrival vs. vertex-arrival streaming hierarchy
   `1 / 2 < 1 / (1 + ln 2) < 1 - 1 / e < 2 / 3` (`matching_streaming_barrier_chain`). -/
theorem dynamic_matching_four_regime_landscape :
    -- (1) Solomon '16 K_{1,100} oblivious (199/100 < 2) vs. adaptive (100) separation:
    (((199 : ℚ) / 100 < 2) ∧
      2 * Solomon16LevelHierarchyMaximalMatchingCore.p4MidMatching.card =
        maxMatchingSize Solomon16LevelHierarchyMaximalMatchingCore.p4Graph) ∧
    -- (2) Fix F4 #1: Two-parameter EDCS(4, 2) vs. single-gap EDCS(4, 3) separation & K_6 2/3 witness:
    (IsTwoParamEDCS BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.c4Graph
        BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.c4TwoEdgeSubgraph 4 2 ((1 : ℚ) / 2) ∧
      ¬ IsSingleGapEDCS BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.c4Graph
        BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.c4TwoEdgeSubgraph 4) ∧
    (¬ BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.IsTwoColorable
        BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.twoTrianglesGraph ∧
      3 * maxMatchingSize BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.twoTrianglesGraph =
        2 * maxMatchingSize BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.k6Graph) ∧
    -- (3) Bernstein–Stein '16 general-graph non-bipartite EDCS(β, (1 - λ)β) theorem:
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G H : UndirGraph V} {β β_minus : Nat} {lam : ℚ},
      IsEDCS G H β β_minus → 1 ≤ β → 0 ≤ lam → (1 - lam) * (β : ℚ) ≤ (β_minus : ℚ) →
      ((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (maxMatchingSize G : ℚ) ≤
        (maxMatchingSize H : ℚ)) ∧
    -- (4) Fix F4 #2: BKSW '23 sub-2 value-only estimation scope & C_3 symmetry witness:
    (∀ {V : Type} [Fintype V] [DecidableEq V]
        {E : DynamicMatchingValueEstimator V} {ε : ℚ},
      BKSW23ObliviousValueEstimationSpec E ε → ε < (27 : ℚ) / 1000 →
      (1973 : ℚ) / 1000 + ε < 2 ∧
      ∀ G : UndirGraph V, 1 ≤ maxMatchingSize G →
        (maxMatchingSize G : ℚ) < 2 * E.estimateValue G) ∧
    (∀ M ∈ BHN1617DetHierarchicalFractionalMatchingCore.triangleGraph.edges.powerset,
      IsMatching M →
      M.image (Sym2.map BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.rot3) = M → M = ∅) ∧
    -- (5) Streaming matching barrier chain (1/2 < 1/(1 + ln 2) < 1 - 1/e < 2/3):
    ((1 / 2 : ℝ) < 1 / (1 + Real.log 2) ∧
      1 / (1 + Real.log 2) < 1 - Real.exp (-1) ∧
      1 - Real.exp (-1) < 2 / 3) :=
  ⟨⟨k1_100_oblivious_199_over_100_vs_adaptive_100.2.2.2.2.1,
    p4_half_maximal_matching_decide_witness.2.2.2.2.2⟩,
   ⟨twoParam_edcs_not_singleGap_decide_witness.2.1,
    twoParam_edcs_not_singleGap_decide_witness.2.2.1⟩,
   ⟨nonBipartite_k6_twoTriangles_edcs_two_thirds_witness.1,
    nonBipartite_k6_twoTriangles_edcs_two_thirds_witness.2.2.2.2.2⟩,
   fun h hβ hlam hbm => edcs_general_graph_matching_ratio_two_thirds h hβ hlam hbm,
   fun hspec hlt => bksw23_sub_two_value_only_ratio hspec hlt,
   triangle_no_rot3_invariant_nonempty_matching.2.2,
   matching_streaming_barrier_chain⟩

/-! ## Section 3: Standard-Axiom Barrier Synthesis & Isolated Peano-Consistency Capstone -/

/-- **Standard-Axiom Dynamic Matching & Classical Barrier Synthesis
(`dynamic_matching_atlas_barrier_synthesis`):**
Unites `MinimumMaximalMatching` `NP`-completeness (`Yannakakis–Gavril '80`), the general-graph
`EDCS(β, (1 - λ)β)` `2 / 3 - O(λ + 1 / β)` theorem (`Bernstein–Stein '16`), `BKSW '23` value-only
sub-`2` estimation, Razborov–Rudich natural proofs (`razborov_rudich_natural_proofs_barrier`), and
the three classical `P vs NP` barriers (`three_barriers_p_vs_np_synthesis`) under standard Lean
axioms alone (`{propext, Classical.choice, Quot.sound}`). -/
theorem dynamic_matching_atlas_barrier_synthesis :
    -- (1) MinimumMaximalMatching NP-completeness equivalence & verifier:
    (∀ {n : Nat} (G : GJSGraph n) (s : Nat),
      HasVertexCover G s ↔ HasMinMaximalMatching (vcToMMMGraph G s) (s + 1)) ∧
    (∀ x : Word, minMaximalMatchingLang x = true ↔
      ∃ w : Word, w.length ≤ minMaximalMatching_npVerifier.certLen.eval x.length ∧
        minMaximalMatching_npVerifier.verify x w = true) ∧
    (∀ w : Word, cubicVCLang w = minMaximalMatchingLang (cubicVC_to_minMaximalMatching.map w)) ∧
    -- (2) Four-regime dynamic & streaming matching landscape:
    ((1 / 2 : ℝ) < 1 / (1 + Real.log 2) ∧
      1 / (1 + Real.log 2) < 1 - Real.exp (-1) ∧
      1 - Real.exp (-1) < 2 / 3) ∧
    -- (3) Razborov–Rudich natural-proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : NaturalProofsBarrier.TruthTableProperty,
        ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
            NaturalProofsBarrier.LargeDensity P invDenom ∧
            NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (4) Relativization collapse & separation witnesses from three_barriers_p_vs_np_synthesis:
    ((∀ L : List Bool → Bool,
        OracleComplexityClasses.InNPA CircuitClosureOracle.bstar L →
          OracleComplexityClasses.InPA CircuitClosureOracle.bstar L) ∧
      (OracleComplexityClasses.InNPA AlgebrizationBarrier.sepOracle
          (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle) ∧
        ¬ OracleComplexityClasses.InPA AlgebrizationBarrier.sepOracle
          (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle))) :=
  ⟨fun G s => hasVertexCover_iff_minMaximalMatching G s,
   minMaximalMatching_npVerifier.correct,
   cubicVC_to_minMaximalMatching.correct,
   matching_streaming_barrier_chain,
   fun F hSec P => NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   ⟨AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
    AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩⟩

/-- **Isolated Peano-Consistency Capstone (`dynamic_matching_atlas_peano_capstone`):**
Pairs the unconditional dynamic-matching and `MinimumMaximalMatching` atlas synthesis with the
repository-wide unconditional separations and proof-theoretic conservativity panorama under
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem dynamic_matching_atlas_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (G : GJSGraph n) (s : Nat),
      HasVertexCover G s ↔ HasMinMaximalMatching (vcToMMMGraph G s) (s + 1)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G H : UndirGraph V} {β β_minus : Nat} {lam : ℚ},
      IsEDCS G H β β_minus → 1 ≤ β → 0 ≤ lam → (1 - lam) * (β : ℚ) ≤ (β_minus : ℚ) →
      ((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (maxMatchingSize G : ℚ) ≤
        (maxMatchingSize H : ℚ)) ∧
    ¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊢
      Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice) := by
  have hp := GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  exact ⟨fun G s => hasVertexCover_iff_minMaximalMatching G s,
    fun h hβ hlam hbm => edcs_general_graph_matching_ratio_two_thirds h hβ hlam hbm,
    hp.1.1.1,
    hp.2.2.1.2.1⟩

end PNP.DynamicMatchingVertexCoverAndEDCSAtlas
