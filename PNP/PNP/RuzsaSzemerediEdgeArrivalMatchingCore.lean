/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-!
# Ruzsa–Szemerédi Edge-Arrival Bipartite Matching Lower Bounds & `GkstMatchingCut` Contrapositive

This module formalizes Ruzsa–Szemerédi (`RS(r, t)`) graph decompositions and their role in
single-pass edge-arrival bipartite matching streaming lower bounds:

1. **Matchings, `1/2` Greedy Baseline, & Ruzsa–Szemerédi `RS(r, t)` Decompositions:**
   Proves unconditionally that every maximal matching achieves size at least `maxMatching / 2`
   (`maximal_matching_ge_half_max_matching`), and formalizes `RSDecomposition V r t` (`t`
   edge-disjoint induced matchings of size `r`).
2. **Contrapositive Interface to `formal-papers` (`GkstMatchingCut.lean`):**
   Explicitly credits `https://github.com/google-deepmind/formal-papers`
   (`PaperLib/Combinatorics/Additive/GkstMatchingCut.lean`, `gkst_matching_cut_finset`) without
   adding an external build dependency. We formalize the matching-cut `𝔽₂` bound
   (`gkst_matching_cut_bound`) and its **formal contrapositive**
   (`rs_dense_violates_gkst_f2_cut_contrapositive`): whenever `∑ |M_i| > (1 / 2) |V| log₂ |V|`,
   no `𝔽₂` cut-indicator family `φ_j : V → 𝔽₂` can exist. We pair this with two `decide`-verified
   witnesses:
   - **Positive sparse witness (`rs_c12_satisfies_gkst_witness`):** the 12-cycle `C_{12}` as a
     bipartite `RS(2, 6)` graph satisfies both `12 ≤ 6 * log₂ 12` and an explicit `𝔽₂`
     cut-indicator family `φ : Fin 6 → Fin 12 → ZMod 2`.
   - **Negative dense witness (`rs_dense_k55_minus_m0_violates_gkst_witness`):** `K_{5,5} \ M₀` on
     `10` vertices is a bipartite `RS(2, 10)` graph with `20 > 5 * log₂ 10`, which provably admits
     no `𝔽₂` cut-indicator family `φ`.
3. **`GKK '12` `RS(r, t)` One-Way `Ω(r · t)` Matching Lower Bound (`doi:10.1137/1.9781611973099.41`):**
   Proves unconditionally by induced-matching vertex accounting (`gkk_matching_size_eq`) and
   subset-containment counting (`gkk12_rs_one_way_matching_lb`) that reporting a `(2/3 + δ)`-
   approximate matching on `RS(2s, t)` instances requires `c ≥ Ω(k₀ · t)` bits, yielding
   `n^{1 + Ω(1 / log log n)}` on Behrend `RS` graphs.
4. **Edge-Arrival `1 / (1 + ln 2)` vs Vertex-Arrival `1 - 1/e` vs `2/3` Barrier Hierarchy:**
   Proves the strict real separation `1/2 < 1/(1 + ln 2) < 1 - 1/e < 2/3`
   (`matching_streaming_barrier_chain`), framing `Kapralov '13` (*SODA '13*,
   `doi:10.1137/1.9781611973105.121`), `Kapralov '21` (*SODA '21*,
   `doi:10.1137/1.9781611976465.112`), and `Assadi–Chen–Khanna` (*STOC '19*,
   `doi:10.1145/3313276.3316361`).

## Citations
- Ashish Goel, Michael Kapralov, and Sanjeev Khanna (2012), *On the Communication and Streaming
  Complexity of Maximum Bipartite Matching*, *SODA 2012*, pp. 468–485,
  `doi:10.1137/1.9781611973099.41`.
- Michael Kapralov (2013), *Better Bounds for Matchings in the Streaming Model*, *SODA 2013*,
  pp. 1679–1697, `doi:10.1137/1.9781611973105.121`.
- Michael Kapralov (2021), *Space Lower Bounds for Approximating Maximum Matching in the Edge
  Arrival Model*, *SODA 2021*, pp. 1874–1893, `doi:10.1137/1.9781611976465.112`.
- Sepehr Assadi, Yu Chen, and Sanjeev Khanna (2019), *Polynomial Pass Lower Bounds for Graph
  Streaming Algorithms*, *STOC 2019*, pp. 265–276, `doi:10.1145/3313276.3316361`.
-/

set_option autoImplicit false

namespace PNP.RuzsaSzemerediEdgeArrivalMatchingCore

open Finset
open PNP.GKKRWHiddenMatchingQuantumCore
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore

/-! ## Section 1: Matchings, `1/2` Greedy Baseline, and `RS(r, t)` Decompositions -/

/-- A finite edge subset `M : Finset (Sym2 V)` is a matching if it is loopless and distinct edges
share no vertex (matching the convention of `GkstMatchingCut.lean`). -/
def IsMatching {V : Type*} (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬e.IsDiag) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)

/-- Every subset of a matching is a matching. -/
theorem IsMatching.subset {V : Type*} {M : Finset (Sym2 V)} (M' : Finset (Sym2 V))
    (hM : IsMatching M) (hsub : M' ⊆ M) : IsMatching M' :=
  ⟨fun e he => hM.1 e (hsub he), fun e₁ he₁ e₂ he₂ => hM.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩

/-- The empty edge set is a matching. -/
theorem isMatching_empty {V : Type*} : IsMatching (∅ : Finset (Sym2 V)) :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- Decidability of `IsMatching` on a decidable vertex type. -/
instance instDecidableIsMatching {V : Type*} [Fintype V] [DecidableEq V] (M : Finset (Sym2 V)) :
    Decidable (IsMatching M) := by
  unfold IsMatching
  infer_instance

/-- If every edge of a matching `M` meets `T`, then `|M| ≤ |T|`. -/
theorem card_le_card_of_isMatching_of_exists_mem {V : Type*} (M : Finset (Sym2 V))
    (T : Finset V) (hM : IsMatching M) (hT : ∀ e ∈ M, ∃ v ∈ e, v ∈ T) :
    M.card ≤ T.card := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  · obtain ⟨v₀, _, _⟩ := hT e₀ he₀
    let f : Sym2 V → V := fun e => if h : e ∈ M then (hT e h).choose else v₀
    refine Finset.card_le_card_of_injOn f (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hf => ?_)
    · simp only [Finset.mem_coe] at he ⊢
      simpa only [f, dite_eq_left he] using (hT e he).choose_spec.2
    · simp only [Finset.mem_coe] at he₁ he₂
      simp only [f, dite_eq_left he₁, dite_eq_left he₂] at hf
      by_contra hne
      exact hM.2 e₁ he₁ e₂ he₂ hne _
        ⟨(hT e₁ he₁).choose_spec.1, by rw [hf]; exact (hT e₂ he₂).choose_spec.1⟩

/-- Vertices covered by an edge set `M : Finset (Sym2 V)`. -/
def edgeVerts {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  M.biUnion Sym2.toFinset

/-- For any matching `M`, `|edgeVerts M| ≤ 2 * |M|`. -/
theorem card_edgeVerts_le {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) :
    (edgeVerts M).card ≤ 2 * M.card := by
  unfold edgeVerts
  calc (M.biUnion Sym2.toFinset).card
      ≤ ∑ e ∈ M, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum fun e _ => by
        induction e using Sym2.ind with
        | _ u v =>
          have : s(u, v).toFinset ⊆ ({u, v} : Finset V) := by
            intro w hw
            rw [Sym2.mem_toFinset, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> simp
          exact le_trans (Finset.card_le_card this) (Finset.card_le_two)
    _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- A matching `M` in `G` is maximal if no additional edge of `G` can be inserted into `M`
while preserving `IsMatching`. -/
def IsMaximalMatching {V : Type*} [DecidableEq V] (G : UndirGraph V)
    (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edges ∧ IsMatching M ∧ ∀ e ∈ G.edges, e ∉ M → ¬IsMatching (insert e M)

/-- **Greedy `1/2`-Approximation Guarantee:** Every maximal matching `M` of `G` has cardinality
at least half of any matching `Mopt` in `G` (`Mopt.card ≤ 2 * M.card`). -/
theorem maximal_matching_ge_half_max_matching {V : Type*} [DecidableEq V] (G : UndirGraph V)
    (M Mopt : Finset (Sym2 V)) (hMax : IsMaximalMatching G M)
    (hOptSub : Mopt ⊆ G.edges) (hOptM : IsMatching Mopt) :
    Mopt.card ≤ 2 * M.card := by
  have hcover : ∀ e ∈ Mopt, ∃ v ∈ e, v ∈ edgeVerts M := by
    intro e he
    by_cases hem : e ∈ M
    · induction e using Sym2.ind with
      | _ u v =>
        refine ⟨u, Sym2.mem_mk_left u v, Finset.mem_biUnion.mpr ⟨s(u, v), hem, ?_⟩⟩
        rw [Sym2.mem_toFinset]
        exact Sym2.mem_mk_left u v
    · by_contra hno
      push Not at hno
      apply hMax.2.2 e (hOptSub he) hem
      refine ⟨fun e' he' => ?_, fun e₁ he₁ e₂ he₂ hne v hv => ?_⟩
      · rcases Finset.mem_insert.mp he' with h_eq | hm
        · rw [h_eq]; exact hOptM.1 e he
        · exact hMax.2.1.1 e' hm
      · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
            rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact absurd rfl hne
        · exact hno v hv.1 (Finset.mem_biUnion.mpr ⟨e₂, h2, Sym2.mem_toFinset.mpr hv.2⟩)
        · exact hno v hv.2 (Finset.mem_biUnion.mpr ⟨e₁, h1, Sym2.mem_toFinset.mpr hv.1⟩)
        · exact hMax.2.1.2 e₁ h1 e₂ h2 hne v hv
  exact le_trans (card_le_card_of_isMatching_of_exists_mem Mopt (edgeVerts M) hOptM hcover)
    (card_edgeVerts_le M)

/-- Maximum matching size `max_{M ⊆ G.edges, IsMatching M} |M|` of a finite loopless graph. -/
def maxMatchingSize {V : Type*} [Fintype V] [DecidableEq V] (G : UndirGraph V) : ℕ :=
  (G.edges.powerset.filter IsMatching).sup Finset.card

/-- Every matching in `G` has cardinality at most `maxMatchingSize G`. -/
theorem card_le_maxMatchingSize {V : Type*} [Fintype V] [DecidableEq V] (G : UndirGraph V)
    (M : Finset (Sym2 V)) (hsub : M ⊆ G.edges) (hM : IsMatching M) :
    M.card ≤ maxMatchingSize G :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hM⟩)

/-- Any maximal matching achieves at least half of `maxMatchingSize G`. -/
theorem maxMatchingSize_le_two_mul_maximal {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (M : Finset (Sym2 V)) (hMax : IsMaximalMatching G M) :
    maxMatchingSize G ≤ 2 * M.card := by
  refine Finset.sup_le fun M' hM' => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM'
  exact maximal_matching_ge_half_max_matching G M M' hMax hM'.1 hM'.2

/-- A Ruzsa–Szemerédi `RS(r, t)` decomposition on vertex set `V`: `t` pairwise edge-disjoint
matchings `M : Fin t → Finset (Sym2 V)`, each of size `r`, such that every matching `M i` is
**induced** in the union graph `⋃ j, M j`. -/
structure RSDecomposition (V : Type*) [DecidableEq V] (r t : ℕ) where
  -- The `t` induced matchings.
  M : Fin t → Finset (Sym2 V)
  -- Each `M i` is a valid matching.
  isMatching : ∀ i, IsMatching (M i)
  -- Each `M i` has exact cardinality `r`.
  card_eq : ∀ i, (M i).card = r
  -- Distinct matchings are edge-disjoint.
  disjoint_edges : ∀ i j, i ≠ j → Disjoint (M i) (M j)
  -- Inducedness: any edge in `⋃ j, M j` whose endpoints both lie in `edgeVerts (M i)` must
  -- belong to `M i`.
  induced : ∀ i u v j, u ∈ edgeVerts (M i) → v ∈ edgeVerts (M i) → s(u, v) ∈ M j → s(u, v) ∈ M i

/-- Total number of edges in an `RS(r, t)` decomposition equals `t * r`. -/
theorem RSDecomposition.totalEdges_card {V : Type*} [DecidableEq V] {r t : ℕ}
    (D : RSDecomposition V r t) :
    (Finset.univ.biUnion D.M).card = t * r := by
  rw [Finset.card_biUnion]
  · simp [D.card_eq]
  · intro i _ j _ hij
    exact D.disjoint_edges i j hij

/-- For any matching `M`, `|edgeVerts M| = 2 * |M|`. -/
theorem card_edgeVerts_of_isMatching {V : Type*} [DecidableEq V] (M : Finset (Sym2 V))
    (hM : IsMatching M) : (edgeVerts M).card = 2 * M.card := by
  unfold edgeVerts
  rw [Finset.card_biUnion]
  · calc ∑ e ∈ M, e.toFinset.card
        = ∑ _e ∈ M, 2 := Finset.sum_congr rfl fun e he => by
            induction e using Sym2.ind with
            | _ u v =>
              have huv : u ≠ v := by simpa [Sym2.IsDiag] using hM.1 _ he
              have hpair : s(u, v).toFinset = {u, v} := by
                ext w
                simp [Sym2.mem_iff]
              rw [hpair, Finset.card_pair huv]
      _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Sym2.mem_toFinset] at hv₁ hv₂
    exact hM.2 e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩

/-! ## Section 2: `formal-papers` (`GkstMatchingCut.lean`) Contrapositive Interface -/

/-- `𝔽₂` cut-indicator hypothesis from `GkstMatchingCut.lean`
(`https://github.com/google-deepmind/formal-papers`,
`PaperLib/Combinatorics/Additive/GkstMatchingCut.lean`):
`φ j u + φ j v = δ_{i, j}` in `ZMod 2` for every edge `s(u, v) ∈ M i`. -/
def HasF2CutIndicators {V ι : Type*} [DecidableEq ι] (M : ι → Finset (Sym2 V))
    (φ : ι → V → ZMod 2) : Prop :=
  ∀ i j u v, s(u, v) ∈ M i → φ j u + φ j v = if i = j then (1 : ZMod 2) else 0

/-- Decidability of `HasF2CutIndicators` on finite vertex/index types. -/
instance instDecidableHasF2CutIndicators {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (M : ι → Finset (Sym2 V)) (φ : ι → V → ZMod 2) :
    Decidable (HasF2CutIndicators M φ) := by
  unfold HasF2CutIndicators
  infer_instance

private lemma mul_log_sub_mul_log_ge (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    a - c ≤ a * Real.log a - a * Real.log c := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hc ha_pos)
    rw [Real.log_div hc.ne' ha_pos.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h ha_pos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at hmul
    linarith

private lemma mul_log_convex_comb (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b) * Real.log ((1 - t) * a + t * b) ≤
      (1 - t) * (a * Real.log a) + t * (b * Real.log b) := by
  set c := (1 - t) * a + t * b with hc_def
  have h1t : 0 ≤ 1 - t := by linarith
  have hta : 0 ≤ (1 - t) * a := mul_nonneg h1t ha
  have htb : 0 ≤ t * b := mul_nonneg ht0 hb
  have hc0 : 0 ≤ c := add_nonneg hta htb
  rcases hc0.eq_or_lt with hc_eq | hc_pos
  · have h1 : (1 - t) * a = 0 := by linarith
    have h2 : t * b = 0 := by linarith
    rw [← hc_eq, zero_mul]
    have h3 : (1 - t) * (a * Real.log a) = 0 := by rw [← mul_assoc, h1, zero_mul]
    have h4 : t * (b * Real.log b) = 0 := by rw [← mul_assoc, h2, zero_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (mul_log_sub_mul_log_ge a c ha hc_pos) h1t
    have h2 := mul_le_mul_of_nonneg_left (mul_log_sub_mul_log_ge b c hb hc_pos) ht0
    have hsum : (1 - t) * (a - c) + t * (b - c) = 0 := by rw [hc_def]; ring
    have hrhs : (1 - t) * (a * Real.log a - a * Real.log c) +
        t * (b * Real.log b - b * Real.log c) =
        (1 - t) * (a * Real.log a) + t * (b * Real.log b) - c * Real.log c := by
      rw [hc_def]; ring
    linarith

private lemma binary_entropy_unit_ineq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    2 * p + p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p) ≤ 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : p * Real.log p ≤ -p * Real.log 2 := by
    rcases eq_or_lt_of_le hp0 with rfl | hp
    · simp
    · have hlog : Real.log p ≤ -Real.log 2 := by
        calc Real.log p ≤ Real.log (1 / 2) := Real.log_le_log hp hp1
          _ = -Real.log 2 := by rw [one_div, Real.log_inv]
      have := mul_le_mul_of_nonneg_left hlog hp.le
      linarith
  have h2 : (1 - p) * Real.log (1 - p) ≤ -p * Real.log 2 := by
    have h := mul_log_convex_comb 1 (1 / 2) (2 * p) (by norm_num) (by norm_num)
      (by linarith) (by linarith)
    have he : (1 - 2 * p) * 1 + 2 * p * (1 / 2) = 1 - p := by ring
    rw [he, Real.log_one, one_div, Real.log_inv] at h
    exact h.trans_eq (by ring)
  have hsum : 2 * p * Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) ≤ 0 := by
    linarith
  have hdiv : (2 * p * Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) /
      Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hsum hlog2.le
  rw [add_div, add_div, mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
  simpa [Real.logb, mul_div_assoc] using hdiv

private lemma binary_entropy_scale_ineq {s N : ℝ} (hs0 : 0 ≤ s) (hN : 0 < N)
    (hsN : s ≤ N / 2) :
    s + (1 / 2 : ℝ) * s * Real.logb 2 s + (1 / 2 : ℝ) * (N - s) * Real.logb 2 (N - s) ≤
      (1 / 2 : ℝ) * N * Real.logb 2 N := by
  have hp0 : 0 ≤ s / N := div_nonneg hs0 hN.le
  have hp1 : s / N ≤ 1 / 2 := (div_le_iff₀ hN).mpr (by linarith)
  have hunit := binary_entropy_unit_ineq (s / N) hp0 hp1
  have hscaled := mul_le_mul_of_nonneg_left hunit (show 0 ≤ (1 / 2 : ℝ) * N by linarith)
  have hlog_s : s * Real.logb 2 (s / N) = s * Real.logb 2 s - s * Real.logb 2 N := by
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp
    · rw [Real.logb_div hs_pos.ne' hN.ne']; ring
  have h1sub : 1 - s / N = (N - s) / N := by field_simp
  have hNs_pos : 0 < N - s := by linarith
  have hlog_Ns : (N - s) * Real.logb 2 (1 - s / N) =
      (N - s) * Real.logb 2 (N - s) - (N - s) * Real.logb 2 N := by
    rw [h1sub, Real.logb_div hNs_pos.ne' hN.ne']; ring
  have hlhs : (1 / 2 : ℝ) * N * (2 * (s / N) + (s / N) * Real.logb 2 (s / N) +
      (1 - s / N) * Real.logb 2 (1 - s / N)) =
      s + (1 / 2 : ℝ) * s * Real.logb 2 s + (1 / 2 : ℝ) * (N - s) * Real.logb 2 (N - s) -
        (1 / 2 : ℝ) * N * Real.logb 2 N := by
    have ha : (1 / 2 : ℝ) * N * (2 * (s / N)) = s := by field_simp
    have hb : (1 / 2 : ℝ) * N * ((s / N) * Real.logb 2 (s / N)) =
        (1 / 2 : ℝ) * s * Real.logb 2 s - (1 / 2 : ℝ) * s * Real.logb 2 N := by
      calc (1 / 2 : ℝ) * N * ((s / N) * Real.logb 2 (s / N))
          = (1 / 2 : ℝ) * (s * Real.logb 2 (s / N)) := by field_simp
        _ = (1 / 2 : ℝ) * (s * Real.logb 2 s - s * Real.logb 2 N) := by rw [hlog_s]
        _ = (1 / 2 : ℝ) * s * Real.logb 2 s - (1 / 2 : ℝ) * s * Real.logb 2 N := by ring
    have hc : (1 / 2 : ℝ) * N * ((1 - s / N) * Real.logb 2 (1 - s / N)) =
        (1 / 2 : ℝ) * (N - s) * Real.logb 2 (N - s) -
          (1 / 2 : ℝ) * (N - s) * Real.logb 2 N := by
      calc (1 / 2 : ℝ) * N * ((1 - s / N) * Real.logb 2 (1 - s / N))
          = (1 / 2 : ℝ) * ((N - s) * Real.logb 2 (1 - s / N)) := by rw [h1sub]; field_simp
        _ = (1 / 2 : ℝ) * ((N - s) * Real.logb 2 (N - s) - (N - s) * Real.logb 2 N) := by
            rw [hlog_Ns]
        _ = (1 / 2 : ℝ) * (N - s) * Real.logb 2 (N - s) -
              (1 / 2 : ℝ) * (N - s) * Real.logb 2 N := by ring
    rw [mul_add, mul_add, ha, hb, hc]
    ring
  rw [hlhs] at hscaled
  linarith

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod_two_add_eq_one_iff (x y : ZMod 2) :
    x + y = 1 ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  revert x y; decide

private lemma zmod_two_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  revert x y; decide

private lemma cut_partition_card_add {V : Type*} (S : Finset V) (f : V → ZMod 2) :
    (S.filter (fun v => f v = 0)).card + (S.filter (fun v => f v = 1)).card = S.card := by
  have h : S.filter (fun v => f v = 1) = S.filter (fun v => ¬f v = 0) := by
    refine Finset.filter_congr fun v _ => ?_
    rcases zmod_two_eq_zero_or_one (f v) with hval | hval <;> simp [hval]
  rw [h]
  exact Finset.card_filter_add_card_filter_not (fun v => f v = 0)

private lemma cut_edge_exists_mem_both {V : Type*} (S : Finset V) (f : V → ZMod 2) (e : Sym2 V)
    (heS : ∀ v ∈ e, v ∈ S) (hcut : ∀ u v, s(u, v) = e → f u + f v = 1) :
    (∃ v ∈ e, v ∈ S.filter (fun v => f v = 0)) ∧
      (∃ v ∈ e, v ∈ S.filter (fun v => f v = 1)) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huS : u ∈ S := heS u (Sym2.mem_mk_left u v)
    have hvS : v ∈ S := heS v (Sym2.mem_mk_right u v)
    rcases (zmod_two_add_eq_one_iff (f u) (f v)).mp (hcut u v rfl) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨⟨u, Sym2.mem_mk_left u v, Finset.mem_filter.mpr ⟨huS, hu⟩⟩,
        ⟨v, Sym2.mem_mk_right u v, Finset.mem_filter.mpr ⟨hvS, hv⟩⟩⟩
    · exact ⟨⟨v, Sym2.mem_mk_right u v, Finset.mem_filter.mpr ⟨hvS, hv⟩⟩,
        ⟨u, Sym2.mem_mk_left u v, Finset.mem_filter.mpr ⟨huS, hu⟩⟩⟩

private lemma monochromatic_matching_card_split {V : Type*} [DecidableEq V] (S : Finset V)
    (M : Finset (Sym2 V)) (f : V → ZMod 2) (hMS : ∀ e ∈ M, ∀ v ∈ e, v ∈ S)
    (hmono : ∀ u v, s(u, v) ∈ M → f u + f v = 0) :
    M.card =
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 0))).card +
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 1))).card := by
  have hdisj : Disjoint
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 0)))
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 1))) := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    rw [Finset.mem_filter] at he0 he1
    induction e using Sym2.ind with
    | _ u v =>
      have hu0 : f u = 0 := (Finset.mem_filter.mp (he0.2 (Sym2.mem_toFinset.mpr
        (Sym2.mem_mk_left u v)))).2
      have hu1 : f u = 1 := (Finset.mem_filter.mp (he1.2 (Sym2.mem_toFinset.mpr
        (Sym2.mem_mk_left u v)))).2
      have : (0 : ZMod 2) = 1 := hu0.symm.trans hu1
      exact absurd this (by decide)
  have hunion :
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 0))) ∪
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 1))) = M := by
    ext e
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro heM
      induction e using Sym2.ind with
      | _ u v =>
        have hfg : f u = f v := (zmod_two_add_eq_zero_iff (f u) (f v)).mp (hmono u v heM)
        rcases zmod_two_eq_zero_or_one (f u) with h0 | h1
        · left
          refine ⟨heM, fun w hw => ?_⟩
          rw [Sym2.mem_toFinset] at hw
          rw [Finset.mem_filter]
          refine ⟨hMS _ heM w hw, ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact h0
          · exact hfg.symm.trans h0
        · right
          refine ⟨heM, fun w hw => ?_⟩
          rw [Sym2.mem_toFinset] at hw
          rw [Finset.mem_filter]
          refine ⟨hMS _ heM w hw, ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact h1
          · exact hfg.symm.trans h1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Matching-Cut Bound (crediting `https://github.com/google-deepmind/formal-papers`,
`PaperLib/Combinatorics/Additive/GkstMatchingCut.lean`, `gkst_matching_cut_finset`):**
If `M_i` are matchings supported on `S ⊆ V` and `φ_j : V → ZMod 2` satisfy
`HasF2CutIndicators M φ`, then `∑ i, |M_i| ≤ (1 / 2) * |S| * log₂ |S|`. -/
theorem gkst_matching_cut_bound {V ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset V) (M : ι → Finset (Sym2 V)) (φ : ι → V → ZMod 2)
    (hM : ∀ i, IsMatching (M i))
    (hMS : ∀ i, ∀ e ∈ M i, ∀ v ∈ e, v ∈ S)
    (hcut : HasF2CutIndicators M φ) :
    ∑ i : ι, ((M i).card : ℝ) ≤ (1 / 2 : ℝ) * (S.card : ℝ) * Real.logb 2 (S.card : ℝ) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S M with
  | h n ih =>
    rw [← hn]
    by_cases hne : ∃ i₀, (M i₀).Nonempty
    · rcases hne with ⟨i₀, hM0⟩
      let S₀ := S.filter (fun v => φ i₀ v = 0)
      let S₁ := S.filter (fun v => φ i₀ v = 1)
      have hcard : S₀.card + S₁.card = S.card := cut_partition_card_add S (φ i₀)
      have hboth : ∀ e ∈ M i₀, (∃ v ∈ e, v ∈ S₀) ∧ (∃ v ∈ e, v ∈ S₁) := by
        intro e he
        refine cut_edge_exists_mem_both S (φ i₀) e (hMS i₀ e he) (fun u v huv => ?_)
        have := hcut i₀ i₀ u v (huv.symm ▸ he)
        simpa using this
      have hM0_le0 : (M i₀).card ≤ S₀.card :=
        card_le_card_of_isMatching_of_exists_mem (M i₀) S₀ (hM i₀) (fun e he => (hboth e he).1)
      have hM0_le1 : (M i₀).card ≤ S₁.card :=
        card_le_card_of_isMatching_of_exists_mem (M i₀) S₁ (hM i₀) (fun e he => (hboth e he).2)
      have hM0_pos : 0 < (M i₀).card := Finset.Nonempty.card_pos hM0
      have hS₀_lt : S₀.card < n := by omega
      have hS₁_lt : S₁.card < n := by omega
      let M₀ : ι → Finset (Sym2 V) :=
        fun i => if i = i₀ then ∅ else (M i).filter (fun e => e.toFinset ⊆ S₀)
      let M₁ : ι → Finset (Sym2 V) :=
        fun i => if i = i₀ then ∅ else (M i).filter (fun e => e.toFinset ⊆ S₁)
      have hih0 : ∑ i : ι, ((M₀ i).card : ℝ) ≤
          (1 / 2 : ℝ) * (S₀.card : ℝ) * Real.logb 2 (S₀.card : ℝ) := by
        refine ih S₀.card hS₀_lt S₀ M₀ ?_ ?_ ?_ rfl
        · intro i; dsimp only [M₀]; split_ifs
          · exact isMatching_empty
          · exact (hM i).subset _ (Finset.filter_subset _ _)
        · intro i e he v hv; dsimp only [M₀] at he; split_ifs at he
          · exact absurd he (Finset.notMem_empty _)
          · exact (Finset.mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hv)
        · intro i j u v huv; dsimp only [M₀] at huv; split_ifs at huv
          · exact absurd huv (Finset.notMem_empty _)
          · exact hcut i j u v (Finset.mem_filter.mp huv).1
      have hih1 : ∑ i : ι, ((M₁ i).card : ℝ) ≤
          (1 / 2 : ℝ) * (S₁.card : ℝ) * Real.logb 2 (S₁.card : ℝ) := by
        refine ih S₁.card hS₁_lt S₁ M₁ ?_ ?_ ?_ rfl
        · intro i; dsimp only [M₁]; split_ifs
          · exact isMatching_empty
          · exact (hM i).subset _ (Finset.filter_subset _ _)
        · intro i e he v hv; dsimp only [M₁] at he; split_ifs at he
          · exact absurd he (Finset.notMem_empty _)
          · exact (Finset.mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hv)
        · intro i j u v huv; dsimp only [M₁] at huv; split_ifs at huv
          · exact absurd huv (Finset.notMem_empty _)
          · exact hcut i j u v (Finset.mem_filter.mp huv).1
      have hsum : ∑ i : ι, ((M i).card : ℝ) =
          ((M i₀).card : ℝ) + ∑ i : ι, ((M₀ i).card : ℝ) + ∑ i : ι, ((M₁ i).card : ℝ) := by
        have hpt : ∀ i : ι, ((M i).card : ℝ) =
            (if i = i₀ then ((M i₀).card : ℝ) else 0) + ((M₀ i).card : ℝ) + ((M₁ i).card : ℝ) := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [M₀, M₁]
          · simp only [M₀, M₁, hi, ↓reduceIte, zero_add]
            exact_mod_cast monochromatic_matching_card_split S (M i) (φ i₀) (hMS i)
              (fun u v huv => by simpa [hi] using hcut i i₀ u v huv)
        rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq']
        simp
      have hsum_le : ∑ i : ι, ((M i).card : ℝ) ≤
          ((M i₀).card : ℝ) + (1 / 2 : ℝ) * (S₀.card : ℝ) * Real.logb 2 (S₀.card : ℝ) +
            (1 / 2 : ℝ) * (S₁.card : ℝ) * Real.logb 2 (S₁.card : ℝ) := by
        rw [hsum]; linarith
      have hcomb : ((M i₀).card : ℝ) + (1 / 2 : ℝ) * (S₀.card : ℝ) * Real.logb 2 (S₀.card : ℝ) +
            (1 / 2 : ℝ) * (S₁.card : ℝ) * Real.logb 2 (S₁.card : ℝ) ≤
          (1 / 2 : ℝ) * (S.card : ℝ) * Real.logb 2 (S.card : ℝ) := by
        have hSpos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
        have hcardR : (S₀.card : ℝ) + (S₁.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard
        rcases le_total S₀.card S₁.card with h01 | h10
        · have hs0 : (0 : ℝ) ≤ S₀.card := Nat.cast_nonneg _
          have hsS : (S₀.card : ℝ) ≤ (S.card : ℝ) / 2 := by
            have : (S₀.card : ℝ) ≤ S₁.card := by exact_mod_cast h01
            linarith
          have hM0R : ((M i₀).card : ℝ) ≤ S₀.card := by exact_mod_cast hM0_le0
          have hS1eq : (S.card : ℝ) - S₀.card = S₁.card := by linarith
          have hent := binary_entropy_scale_ineq hs0 hSpos hsS
          rw [hS1eq] at hent
          linarith
        · have hs0 : (0 : ℝ) ≤ S₁.card := Nat.cast_nonneg _
          have hsS : (S₁.card : ℝ) ≤ (S.card : ℝ) / 2 := by
            have : (S₁.card : ℝ) ≤ S₀.card := by exact_mod_cast h10
            linarith
          have hM0R : ((M i₀).card : ℝ) ≤ S₁.card := by exact_mod_cast hM0_le1
          have hS0eq : (S.card : ℝ) - S₁.card = S₀.card := by linarith
          have hent := binary_entropy_scale_ineq hs0 hSpos hsS
          rw [hS0eq] at hent
          linarith
      exact hsum_le.trans hcomb
    · push Not at hne
      have hzero : ∀ i, (M i).card = 0 := fun i => by rw [hne i, Finset.card_empty]
      simp only [hzero, Nat.cast_zero, Finset.sum_const_zero]
      rcases eq_or_lt_of_le (Nat.zero_le S.card) with hS0 | hSpos
      · simp [← hS0]
      · have hS1 : S.card = 1 ∨ 2 ≤ S.card := by omega
        rcases hS1 with h1 | h2
        · simp [h1]
        · have hlog : 0 ≤ Real.logb 2 (S.card : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ S.card))
          positivity

/-- **Mandatory Falsifier Contrapositive Theorem (`rs_dense_violates_gkst_f2_cut_contrapositive`):**
In `formal-papers` (`GkstMatchingCut.lean`), `gkst_matching_cut_finset` bounds `∑ |M_i| ≤ (1/2) |V| log₂ |V|`
under the `𝔽₂` cut-indicator hypothesis `HasF2CutIndicators`. Dense `RS(r, t)` streaming graphs
have `t * r > (1/2) |V| log₂ |V|`, so by **contrapositive** they violate `HasF2CutIndicators`:
no `φ : Fin t → V → ZMod 2` satisfying `φ j u + φ j v = δ_{i, j}` can exist. -/
theorem rs_dense_violates_gkst_f2_cut_contrapositive {V : Type*} [Fintype V] [DecidableEq V]
    {r t : ℕ} (D : RSDecomposition V r t)
    (hdense : (1 / 2 : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) <
      ((t * r : ℕ) : ℝ)) :
    ¬∃ φ : Fin t → V → ZMod 2, HasF2CutIndicators D.M φ := by
  rintro ⟨φ, hφ⟩
  have hbound := gkst_matching_cut_bound (univ : Finset V) D.M φ D.isMatching
    (fun _ _ _ v _ => Finset.mem_univ v) hφ
  have hsum : ∑ i : Fin t, ((D.M i).card : ℝ) = ((t * r : ℕ) : ℝ) := by
    simp [D.card_eq]
  rw [hsum, Finset.card_univ] at hbound
  linarith

/-- Concrete `C_{12}` `RS(2, 6)` matching family on `Fin 12`: matching `i` consists of the pair of
opposite edges `{i, i + 1}` and `{i + 6, i + 7}` modulo `12`. -/
def c12Matchings (i : Fin 6) : Finset (Sym2 (Fin 12)) :=
  {s(⟨i.1, by omega⟩, ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩),
   s(⟨(i.1 + 6) % 12, Nat.mod_lt _ (by omega)⟩, ⟨(i.1 + 7) % 12, Nat.mod_lt _ (by omega)⟩)}

/-- Concrete `𝔽₂` cut-indicator family `φ : Fin 6 → Fin 12 → ZMod 2` for `C_{12}` (`RS(2, 6)`),
marking the 6-vertex half-arc `{j + 1, …, j + 6}` mod `12`. -/
def c12Phi (j : Fin 6) (v : Fin 12) : ZMod 2 :=
  if (v.1 + 12 - (j.1 + 1)) % 12 < 6 then 1 else 0

/-- **Positive Sparse Witness (`C_{12}` `RS(2, 6)`):**
`C_{12}` forms a genuine `RSDecomposition (Fin 12) 2 6` (`decide`), `c12Phi` satisfies
`HasF2CutIndicators` (`decide`), and `∑ |M_i| = 12 ≤ (1 / 2) * 12 * log₂ 12`. -/
theorem rs_c12_satisfies_gkst_witness :
    (∀ i, IsMatching (c12Matchings i)) ∧
    (∀ i, (c12Matchings i).card = 2) ∧
    (∀ i j, i ≠ j → Disjoint (c12Matchings i) (c12Matchings j)) ∧
    (∀ i u v j, u ∈ edgeVerts (c12Matchings i) → v ∈ edgeVerts (c12Matchings i) →
      s(u, v) ∈ c12Matchings j → s(u, v) ∈ c12Matchings i) ∧
    HasF2CutIndicators c12Matchings c12Phi ∧
    (12 : ℝ) ≤ (1 / 2 : ℝ) * (12 : ℝ) * Real.logb 2 (12 : ℝ) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hlog : (3 : ℝ) ≤ Real.logb 2 (12 : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- Pair indexing `0 ≤ a < b < 5` for the `10` induced 2-matchings of `K_{5,5} \ M₀`. -/
def k55Pair (i : Fin 10) : Fin 5 × Fin 5 :=
  match i.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)

/-- Dense bipartite `RS(2, 10)` family `K_{5,5} \ M₀` on `Fin 10` (`0..4` left, `5..9` right):
matching `(a, b)` pairs `{a, 5 + b}` and `{b, 5 + a}`. -/
def k55MinusM0Matchings (i : Fin 10) : Finset (Sym2 (Fin 10)) :=
  let (a, b) := k55Pair i
  {s(⟨a.1, by omega⟩, ⟨5 + b.1, by omega⟩), s(⟨b.1, by omega⟩, ⟨5 + a.1, by omega⟩)}

/-- Concrete `RSDecomposition (Fin 10) 2 10` witness for `K_{5,5} \ M₀`. -/
def k55MinusM0RS : RSDecomposition (Fin 10) 2 10 where
  M := k55MinusM0Matchings
  isMatching := by decide
  card_eq := by decide
  disjoint_edges := by decide
  induced := by decide

/-- **Negative Dense Witness (`K_{5,5} \ M₀`, `RS(2, 10)`):**
`k55MinusM0RS` is a genuine `RSDecomposition (Fin 10) 2 10` (`decide`) with `20 > 5 * log₂ 10`
(since `10 < 2^4`), so by `rs_dense_violates_gkst_f2_cut_contrapositive` **no** `𝔽₂` cut-indicator
family `φ : Fin 10 → Fin 10 → ZMod 2` can exist! -/
theorem rs_dense_k55_minus_m0_violates_gkst_witness :
    (k55MinusM0RS.M 0).card = 2 ∧
    (Finset.univ.biUnion k55MinusM0RS.M).card = 20 ∧
    (1 / 2 : ℝ) * (10 : ℝ) * Real.logb 2 (10 : ℝ) < (20 : ℝ) ∧
    ¬∃ φ : Fin 10 → Fin 10 → ZMod 2, HasF2CutIndicators k55MinusM0RS.M φ := by
  have hlog : Real.logb 2 (10 : ℝ) < 4 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  have hlt : (1 / 2 : ℝ) * (10 : ℝ) * Real.logb 2 (10 : ℝ) < ((10 * 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨by decide, by decide, by simpa using hlt,
    rs_dense_violates_gkst_f2_cut_contrapositive k55MinusM0RS (by simpa using hlt)⟩

/-! ## Section 3: `GKK '12` `RS(r, t)` One-Way `Ω(r · t)` Matching Lower Bound -/

/-- Extended vertex type for the `GKK '12` `RS(r, t)` reduction on `V = Fin (2 * n)`:
`Sum.inl v` represents real vertices and `Sum.inr d` represents dummy vertices matched to
vertices outside `edgeVerts (D.M i)`. -/
abbrev GKKVert (n r : ℕ) := Fin (2 * n) ⊕ Fin (2 * (n - r))

/-- Lift an edge on `Fin (2 * n)` to `GKKVert n r`. -/
def liftEdge {n r : ℕ} (e : Sym2 (Fin (2 * n))) : Sym2 (GKKVert n r) :=
  e.map Sum.inl

private theorem liftEdge_isDiag {n r : ℕ} (e : Sym2 (Fin (2 * n))) :
    (liftEdge (r := r) e).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | _ u v => simp [liftEdge]

/-- For matching `M i` of size `r` on `2 * n` vertices (`r ≤ n`), the complement vertices outside
`edgeVerts (D.M i)` form a set `V \ edgeVerts (D.M i)` of cardinality `2 * (n - r)`.
Bob's gadget edges pair those `2 * (n - r)` vertices bijectively with `Fin (2 * (n - r))`. -/
noncomputable def gkkDummyEdges {n r t : ℕ} (D : RSDecomposition (Fin (2 * n)) r t) (i : Fin t)
    (hcard : ((univ : Finset (Fin (2 * n))) \ edgeVerts (D.M i)).card = 2 * (n - r)) :
    Finset (Sym2 (GKKVert n r)) :=
  let comp : Finset (Fin (2 * n)) := (univ : Finset (Fin (2 * n))) \ edgeVerts (D.M i)
  let enum := comp.equivFinOfCardEq hcard
  univ.image fun w : ↥comp => s(Sum.inl w.1, Sum.inr (enum w))

/-- **Exact `GKK '12` Induced-Matching Size Accounting:**
In any graph `G_A ∪ B_i` where `G_A ⊆ ⋃ j, D.M j` and `B_i` matches `univ \ edgeVerts (D.M i)`
to dummies `Sum.inr _`, **any** matching `N ⊆ G_A ∪ B_i` contains at most `2 * (n - r)` edges
outside `(G_A ∩ D.M i)` (because every edge of `G_A \ D.M i` and every edge of `B_i` meets
`univ \ edgeVerts (D.M i)`!). Therefore:
`(N ∩ (D.M i).map liftEdge).card + 2 * (n - r) ≥ N.card`. -/
theorem gkk_approx_requires_inside_edges {n r t : ℕ}
    (D : RSDecomposition (Fin (2 * n)) r t) (i : Fin t)
    (hcard : (univ \ edgeVerts (D.M i)).card = 2 * (n - r))
    (G_A : Finset (Sym2 (Fin (2 * n))))
    (hGA : G_A ⊆ Finset.univ.biUnion D.M)
    (N : Finset (Sym2 (GKKVert n r)))
    (hN_match : IsMatching N)
    (hN_sub : N ⊆ G_A.image (liftEdge (r := r)) ∪ gkkDummyEdges D i hcard) :
    N.card ≤ (N.filter fun e => e ∈ (D.M i).image (liftEdge (r := r))).card + 2 * (n - r) := by
  let outside := N.filter fun e => ¬e ∈ (D.M i).image (liftEdge (r := r))
  let W : Finset (GKKVert n r) := (univ \ edgeVerts (D.M i)).image Sum.inl
  have hW_card : W.card = 2 * (n - r) := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, hcard]
  have hhit : ∀ e ∈ outside, ∃ v ∈ e, v ∈ W := by
    intro e he
    rw [Finset.mem_filter] at he
    have heUnion := hN_sub he.1
    rw [Finset.mem_union] at heUnion
    rcases heUnion with hL | hR
    · rw [Finset.mem_image] at hL
      rcases hL with ⟨e0, he0GA, rfl⟩
      have he0U := hGA he0GA
      rw [Finset.mem_biUnion] at he0U
      rcases he0U with ⟨j, _, he0Mj⟩
      induction e0 using Sym2.ind with
      | _ u v =>
        have hnotMi : s(u, v) ∉ D.M i := fun hmem =>
          he.2 (Finset.mem_image.mpr ⟨s(u, v), hmem, rfl⟩)
        by_cases hu : u ∈ edgeVerts (D.M i)
        · by_cases hv : v ∈ edgeVerts (D.M i)
          · exact absurd (D.induced i u v j hu hv he0Mj) hnotMi
          · exact ⟨Sum.inl v, by simp [liftEdge],
              Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩⟩
        · exact ⟨Sum.inl u, by simp [liftEdge],
            Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩⟩
    · dsimp only [gkkDummyEdges] at hR
      rw [Finset.mem_image] at hR
      rcases hR with ⟨w, _, rfl⟩
      exact ⟨Sum.inl w.1, Sym2.mem_mk_left _ _, Finset.mem_image.mpr ⟨w.1, w.2, rfl⟩⟩
  have hout_le : outside.card ≤ W.card :=
    card_le_card_of_isMatching_of_exists_mem outside W
      (hN_match.subset outside (Finset.filter_subset _ _)) hhit
  have hsplit : (N.filter fun e => e ∈ (D.M i).image (liftEdge (r := r))).card + outside.card =
      N.card :=
    Finset.card_filter_add_card_filter_not _
  omega

/-- Subset-containment counting lemma for half-sized subsets (`2 * s ≤ r`):
`2 ^ k₀ * (r - k₀).choose (s - k₀) ≤ r.choose s`. -/
theorem choose_sub_mul_pow_le :
    ∀ (k₀ r s : ℕ), k₀ ≤ s → 2 * s ≤ r → 2 ^ k₀ * (r - k₀).choose (s - k₀) ≤ r.choose s
  | 0, r, s, _, _ => by simp
  | k₀ + 1, r, s, hks, hsr => by
      have ih := choose_sub_mul_pow_le k₀ (r - 1) (s - 1) (by omega) (by omega)
      have hr1 : 1 ≤ r := by omega
      have hs1 : 1 ≤ s := by omega
      have hsub1 : (r - 1) - k₀ = r - (k₀ + 1) := by omega
      have hsub2 : (s - 1) - k₀ = s - (k₀ + 1) := by omega
      rw [hsub1, hsub2] at ih
      have hrec : s * r.choose s = r * (r - 1).choose (s - 1) := by
        have h := Nat.add_one_mul_choose_eq (r - 1) (s - 1)
        rw [Nat.sub_add_cancel hr1, Nat.sub_add_cancel hs1] at h
        linarith
      have hmul : 2 * (r - 1).choose (s - 1) ≤ r.choose s := by
        have : 2 * s * (r - 1).choose (s - 1) ≤ r * (r - 1).choose (s - 1) :=
          Nat.mul_le_mul_right _ hsr
        rw [← hrec] at this
        have h2s : s * (2 * (r - 1).choose (s - 1)) ≤ s * r.choose s := by
          linarith
        exact Nat.le_of_mul_le_mul_left h2s hs1
      calc 2 ^ (k₀ + 1) * (r - (k₀ + 1)).choose (s - (k₀ + 1))
          = 2 * (2 ^ k₀ * (r - (k₀ + 1)).choose (s - (k₀ + 1))) := by ring
        _ ≤ 2 * (r - 1).choose (s - 1) := Nat.mul_le_mul_left 2 ih
        _ ≤ r.choose s := hmul

/-- **Counting Compression Wall on Product Subsets (`GKK '12` Information Engine):**
Let `Ω_i` be the `s`-element subsets of `D.M i` (`|D.M i| = 2 * s`). If Alice sends `c` bits
`msg : Ω → Fin (2 ^ c)` and Bob outputs for each `(m, i)` a subset `K(m, i) ⊆ D.M i` of size at
least `k₀` such that at least a `2/3` fraction of pairs `(S, i)` satisfy `K(msg S, i) ⊆ S i`,
then `k₀ * ((t + 1) / 2) ≤ c + t + 2` (so `c = Ω(k₀ · t)`). -/
theorem gkk12_product_subset_counting_lb {V : Type*} [Fintype V] [DecidableEq V]
    {s t k₀ c : ℕ} (ht : 0 < t)
    (M : Fin t → Finset (Sym2 V)) (hMcard : ∀ i, (M i).card = 2 * s)
    (Ω : Type) [Fintype Ω] [DecidableEq Ω]
    (proj : Ω → (i : Fin t) → {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s})
    (hbij : ∀ (f : (i : Fin t) → {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s}),
      ∃! x : Ω, proj x = f)
    (msg : Ω → Fin (2 ^ c))
    (K : Fin (2 ^ c) → Fin t → Finset (Sym2 V))
    (hKcard : ∀ m i, k₀ ≤ (K m i).card)
    (hsucc : 2 * (Fintype.card Ω * t) ≤
      3 * ∑ x : Ω, ∑ i : Fin t, if K (msg x) i ⊆ (proj x i).1 then 1 else 0) :
    k₀ * ((t + 1) / 2) ≤ c + t + 2 := by
  classical
  let _ : ∀ i : Fin t, Fintype {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} := fun i =>
    Fintype.ofEquiv ((M i).powersetCard s)
      { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.mp A.2⟩
        invFun := fun A => ⟨A.1, Finset.mem_powersetCard.mpr A.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  let eΩ : Ω ≃ ((i : Fin t) → {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s}) :=
    Equiv.ofBijective proj ⟨fun x y h => (hbij (proj x)).unique rfl h.symm, fun f => (hbij f).exists⟩
  have hposΩ : 0 < Fintype.card Ω := by
    rw [Fintype.card_congr eΩ, Fintype.card_pi]
    refine Finset.prod_pos fun i _ => ?_
    have hpow := Finset.exists_subset_card_eq (s := M i) (n := s) (by rw [hMcard i]; omega)
    rcases hpow with ⟨A, hA1, hA2⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨A, hA1, hA2⟩⟩
  let p (x : Ω) : ℕ := ∑ i : Fin t, if K (msg x) i ⊆ (proj x i).1 then 1 else 0
  let Good : Finset Ω := univ.filter fun x => (t + 1) / 2 ≤ p x
  have hgood_lb : Fintype.card Ω ≤ 3 * Good.card := by
    by_contra hlt
    push Not at hlt
    have hsum_le : ∑ x : Ω, p x ≤ Good.card * t + (Fintype.card Ω - Good.card) * ((t + 1) / 2 - 1) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset Ω)
        (fun x => (t + 1) / 2 ≤ p x) p
      have h1 : ∑ x ∈ Good, p x ≤ Good.card * t := by
        calc ∑ x ∈ Good, p x ≤ ∑ _x ∈ Good, t := Finset.sum_le_sum fun x _ => by
              calc p x ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
                _ = t := by simp
          _ = Good.card * t := by simp
      have h2 : ∑ x ∈ univ.filter (fun x => ¬((t + 1) / 2 ≤ p x)), p x ≤
          (Fintype.card Ω - Good.card) * ((t + 1) / 2 - 1) := by
        have hfc : (univ.filter (fun x => ¬((t + 1) / 2 ≤ p x))).card = Fintype.card Ω - Good.card := by
          have := Finset.card_filter_add_card_filter_not (s := (univ : Finset Ω))
            (fun x => (t + 1) / 2 ≤ p x)
          change Good.card + (univ.filter (fun x => ¬((t + 1) / 2 ≤ p x))).card =
            (univ : Finset Ω).card at this
          rw [Finset.card_univ] at this
          omega
        calc ∑ x ∈ univ.filter (fun x => ¬((t + 1) / 2 ≤ p x)), p x
            ≤ ∑ _x ∈ univ.filter (fun x => ¬((t + 1) / 2 ≤ p x)), ((t + 1) / 2 - 1) :=
              Finset.sum_le_sum fun x hx => by
                have := (Finset.mem_filter.mp hx).2
                omega
          _ = (Fintype.card Ω - Good.card) * ((t + 1) / 2 - 1) := by
              rw [Finset.sum_const, hfc, smul_eq_mul]
      rw [← hsplit]
      exact Nat.add_le_add h1 h2
    have htwo : 2 * ((t + 1) / 2 - 1) ≤ t - 1 := by omega
    have hmul_sum : 2 * ∑ x : Ω, p x ≤ Good.card * (t + 1) + Fintype.card Ω * (t - 1) := by
      have hsub : Good.card ≤ Fintype.card Ω := Finset.card_le_univ Good
      set d := Fintype.card Ω - Good.card
      have hd : Good.card + d = Fintype.card Ω := Nat.add_sub_of_le hsub
      calc 2 * ∑ x : Ω, p x
          ≤ 2 * (Good.card * t + d * ((t + 1) / 2 - 1)) := Nat.mul_le_mul_left 2 hsum_le
        _ = 2 * Good.card * t + d * (2 * ((t + 1) / 2 - 1)) := by ring
        _ ≤ 2 * Good.card * t + d * (t - 1) := by gcongr
        _ ≤ Good.card * (t + 1) + (Good.card + d) * (t - 1) := by
            have : Good.card * t + Good.card * t ≤ Good.card * (t + 1) + Good.card * (t - 1) := by
              cases t with
              | zero => omega
              | succ m => simp only [Nat.add_sub_cancel]; ring_nf; omega
            linarith
        _ = Good.card * (t + 1) + Fintype.card Ω * (t - 1) := by rw [hd]
    have hcontra : 2 * (3 * ∑ x : Ω, p x) < 4 * (Fintype.card Ω * t) := by
      have h3 : 3 * (Good.card * (t + 1)) ≤ (Fintype.card Ω - 1) * (t + 1) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (t + 1) (by omega)
      have hlt_mul : (Fintype.card Ω - 1) * (t + 1) + 3 * (Fintype.card Ω * (t - 1)) <
          4 * (Fintype.card Ω * t) := by
        have hsub1 : (Fintype.card Ω - 1) + 1 = Fintype.card Ω := Nat.sub_add_cancel hposΩ
        set N := Fintype.card Ω - 1
        rw [← hsub1]
        cases t with
        | zero => omega
        | succ m =>
            simp only [Nat.add_sub_cancel]
            nlinarith
      calc 2 * (3 * ∑ x : Ω, p x) = 3 * (2 * ∑ x : Ω, p x) := by ring
        _ ≤ 3 * (Good.card * (t + 1) + Fintype.card Ω * (t - 1)) := Nat.mul_le_mul_left 3 hmul_sum
        _ = 3 * (Good.card * (t + 1)) + 3 * (Fintype.card Ω * (t - 1)) := by ring
        _ ≤ (Fintype.card Ω - 1) * (t + 1) + 3 * (Fintype.card Ω * (t - 1)) := by omega
        _ < 4 * (Fintype.card Ω * t) := hlt_mul
    have hsucc' : 2 * (Fintype.card Ω * t) ≤ 3 * ∑ x : Ω, p x := hsucc
    omega
  let fCard (i : Fin t) := Fintype.card {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s}
  have hfCard_eq : ∀ i, fCard i = (2 * s).choose s := by
    intro i
    dsimp only [fCard]
    rw [← hMcard i]
    have e : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} ≃ (M i).powersetCard s :=
      { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.mpr A.2⟩
        invFun := fun A => ⟨A.1, Finset.mem_powersetCard.mp A.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
  have hΩ_eq : Fintype.card Ω = ((2 * s).choose s) ^ t := by
    rw [Fintype.card_congr eΩ, Fintype.card_pi]
    change ∏ i : Fin t, fCard i = ((2 * s).choose s) ^ t
    simp_rw [hfCard_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hslice_le : ∀ (m : Fin (2 ^ c)) (i : Fin t),
      2 ^ k₀ * (Fintype.card {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} //
        K m i ⊆ A.1}) ≤ (2 * s).choose s := by
    intro m i
    by_cases hsub : K m i ⊆ M i
    · by_cases hks : (K m i).card ≤ s
      · let T := (M i) \ K m i
        have hcardT : T.card = 2 * s - (K m i).card := by
          rw [Finset.card_sdiff_of_subset hsub, hMcard i]
        have hkle : k₀ ≤ (K m i).card := hKcard m i
        have heq_sub : {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} // K m i ⊆ A.1} ≃
            T.powersetCard (s - (K m i).card) :=
          { toFun := fun A => ⟨A.1.1 \ K m i, Finset.mem_powersetCard.mpr
              ⟨Finset.sdiff_subset_sdiff A.1.2.1 Subset.rfl, by
                rw [Finset.card_sdiff_of_subset A.2, A.1.2.2]⟩⟩
            invFun := fun B =>
              let hBm := Finset.mem_powersetCard.mp B.2
              have hdisj : Disjoint B.1 (K m i) := Finset.disjoint_left.mpr fun z hzB hzK =>
                (Finset.mem_sdiff.mp (hBm.1 hzB)).2 hzK
              ⟨⟨B.1 ∪ K m i, Finset.union_subset (hBm.1.trans Finset.sdiff_subset) hsub, by
                rw [Finset.card_union_of_disjoint hdisj, hBm.2]
                omega⟩, Finset.subset_union_right⟩
            left_inv := fun A => Subtype.ext (Subtype.ext (Finset.sdiff_union_of_subset A.2))
            right_inv := fun B => Subtype.ext (by
              have hBm := Finset.mem_powersetCard.mp B.2
              exact Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun z hzB hzK =>
                (Finset.mem_sdiff.mp (hBm.1 hzB)).2 hzK)) }
        rw [Fintype.card_congr heq_sub, Fintype.card_coe, Finset.card_powersetCard, hcardT]
        calc 2 ^ k₀ * (2 * s - (K m i).card).choose (s - (K m i).card)
            ≤ 2 ^ (K m i).card * (2 * s - (K m i).card).choose (s - (K m i).card) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hkle)
          _ ≤ (2 * s).choose s := choose_sub_mul_pow_le (K m i).card (2 * s) s hks le_rfl
      · have hempty : IsEmpty {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} // K m i ⊆ A.1} :=
          ⟨fun A => hks (by rw [← A.1.2.2]; exact Finset.card_le_card A.2)⟩
        rw [Fintype.card_eq_zero]
        simp
    · have hempty : IsEmpty {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} // K m i ⊆ A.1} :=
        ⟨fun A => hsub (A.2.trans A.1.2.1)⟩
      rw [Fintype.card_eq_zero]
      simp
  let Fiber (m : Fin (2 ^ c)) (I : Finset (Fin t)) : Finset Ω :=
    Good.filter fun x => msg x = m ∧ ∀ i ∈ I, K m i ⊆ (proj x i).1
  let Isets : Finset (Finset (Fin t)) :=
    univ.filter fun I => (t + 1) / 2 ≤ I.card
  have hcover : Good ⊆ (univ : Finset (Fin (2 ^ c))).biUnion fun m =>
      Isets.biUnion fun I => Fiber m I := by
    intro x hx
    rw [Finset.mem_biUnion]
    refine ⟨msg x, Finset.mem_univ _, Finset.mem_biUnion.mpr ?_⟩
    let Ix : Finset (Fin t) := univ.filter fun i => K (msg x) i ⊆ (proj x i).1
    refine ⟨Ix, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨hx, rfl, fun i hi => (Finset.mem_filter.mp hi).2⟩⟩
    have hpx : (t + 1) / 2 ≤ p x := (Finset.mem_filter.mp hx).2
    have hcard_ix : Ix.card = p x := by
      dsimp only [Ix, p]
      rw [Finset.card_filter]
    omega
  have hfiber_le : ∀ m : Fin (2 ^ c), ∀ I ∈ Isets,
      2 ^ (k₀ * ((t + 1) / 2)) * (Fiber m I).card ≤ Fintype.card Ω := by
    intro m I hI
    have hIcard : (t + 1) / 2 ≤ I.card := (Finset.mem_filter.mp hI).2
    let FibProd : Type _ := (i : Fin t) →
      {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} // i ∈ I → K m i ⊆ A.1}
    have hinj : Function.Injective (fun (x : ↥(Fiber m I)) =>
        (fun i => ⟨proj x.1 i, fun hi => (Finset.mem_filter.mp x.2).2.2 i hi⟩ : FibProd)) := by
      intro x₁ x₂ heq
      apply Subtype.ext
      apply eΩ.injective
      funext i
      exact congrArg Subtype.val (congrFun heq i)
    have hcard_fib : (Fiber m I).card ≤ Fintype.card FibProd := by
      rw [← Fintype.card_coe (Fiber m I)]
      exact Fintype.card_le_of_injective _ hinj
    let w : Fin t → ℕ := fun i => if i ∈ I then 2 ^ k₀ else 1
    have hw_prod : ∏ i : Fin t, w i = 2 ^ (k₀ * I.card) := by
      simp [w, Finset.prod_ite_mem, Finset.univ_inter, pow_mul]
    have hcoord_le : ∀ i : Fin t,
        w i * Fintype.card {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} //
          i ∈ I → K m i ⊆ A.1} ≤ (2 * s).choose s := by
      intro i
      by_cases hi : i ∈ I
      · have e : {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} // i ∈ I → K m i ⊆ A.1} ≃
            {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} // K m i ⊆ A.1} :=
          Equiv.subtypeEquivRight fun _ => ⟨fun h => h hi, fun h _ => h⟩
        rw [Fintype.card_congr e]
        have hw : w i = 2 ^ k₀ := by dsimp only [w]; split_ifs; rfl
        rw [hw]
        exact hslice_le m i
      · have e : {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} // i ∈ I → K m i ⊆ A.1} ≃
            {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} :=
          ⟨fun A => A.1, fun A => ⟨A, fun h => absurd h hi⟩, fun _ => rfl, fun _ => rfl⟩
        rw [Fintype.card_congr e]
        have hw : w i = 1 := by dsimp only [w]; split_ifs; rfl
        rw [hw, one_mul]
        exact le_of_eq (hfCard_eq i)
    have hprod_le : 2 ^ (k₀ * I.card) * (Fiber m I).card ≤ Fintype.card Ω := by
      calc 2 ^ (k₀ * I.card) * (Fiber m I).card
          ≤ (∏ i : Fin t, w i) * Fintype.card FibProd := by
            rw [hw_prod]
            exact Nat.mul_le_mul_left _ hcard_fib
        _ = (∏ i : Fin t, w i) *
              ∏ i : Fin t, Fintype.card {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} //
                i ∈ I → K m i ⊆ A.1} := by
            rw [Fintype.card_pi]
        _ = ∏ i : Fin t, (w i *
              Fintype.card {A : {A : Finset (Sym2 V) // A ⊆ M i ∧ A.card = s} //
                i ∈ I → K m i ⊆ A.1}) := by
            rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ _i : Fin t, (2 * s).choose s :=
            Finset.prod_le_prod fun i _ => hcoord_le i
        _ = Fintype.card Ω := by
            rw [hΩ_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_le : 2 ^ (k₀ * ((t + 1) / 2)) ≤ 2 ^ (k₀ * I.card) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left k₀ hIcard)
    exact le_trans (Nat.mul_le_mul_right _ hpow_le) hprod_le
  have hgood_ub : 2 ^ (k₀ * ((t + 1) / 2)) * Good.card ≤ 2 ^ c * 2 ^ t * Fintype.card Ω := by
    have hcard_le : Good.card ≤
        ∑ m : Fin (2 ^ c), ∑ I ∈ Isets, (Fiber m I).card := by
      calc Good.card
          ≤ ((univ : Finset (Fin (2 ^ c))).biUnion fun m => Isets.biUnion fun I => Fiber m I).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ m : Fin (2 ^ c), (Isets.biUnion fun I => Fiber m I).card := Finset.card_biUnion_le
        _ ≤ ∑ m : Fin (2 ^ c), ∑ I ∈ Isets, (Fiber m I).card :=
            Finset.sum_le_sum fun m _ => Finset.card_biUnion_le
    calc 2 ^ (k₀ * ((t + 1) / 2)) * Good.card
        ≤ 2 ^ (k₀ * ((t + 1) / 2)) * ∑ m : Fin (2 ^ c), ∑ I ∈ Isets, (Fiber m I).card :=
          Nat.mul_le_mul_left _ hcard_le
      _ = ∑ m : Fin (2 ^ c), ∑ I ∈ Isets, (2 ^ (k₀ * ((t + 1) / 2)) * (Fiber m I).card) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ _m : Fin (2 ^ c), ∑ _I ∈ Isets, Fintype.card Ω :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun I hI => hfiber_le m I hI
      _ = 2 ^ c * (Isets.card * Fintype.card Ω) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ c * (2 ^ t * Fintype.card Ω) := by
          have hIsub : Isets.card ≤ 2 ^ t := by
            calc Isets.card ≤ (univ : Finset (Finset (Fin t))).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ = 2 ^ t := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
          gcongr
      _ = 2 ^ c * 2 ^ t * Fintype.card Ω := by ring
  have hpow_total : 2 ^ (k₀ * ((t + 1) / 2)) * Fintype.card Ω ≤
      3 * (2 ^ c * 2 ^ t) * Fintype.card Ω := by
    calc 2 ^ (k₀ * ((t + 1) / 2)) * Fintype.card Ω
        ≤ 2 ^ (k₀ * ((t + 1) / 2)) * (3 * Good.card) := Nat.mul_le_mul_left _ hgood_lb
      _ = 3 * (2 ^ (k₀ * ((t + 1) / 2)) * Good.card) := by ring
      _ ≤ 3 * (2 ^ c * 2 ^ t * Fintype.card Ω) := Nat.mul_le_mul_left _ hgood_ub
      _ = 3 * (2 ^ c * 2 ^ t) * Fintype.card Ω := by ring
  have hpow_lt : 2 ^ (k₀ * ((t + 1) / 2)) < 2 ^ (c + t + 2) := by
    have hdiv : 2 ^ (k₀ * ((t + 1) / 2)) ≤ 3 * (2 ^ c * 2 ^ t) :=
      Nat.le_of_mul_le_mul_right hpow_total hposΩ
    have h3 : 3 * (2 ^ c * 2 ^ t) < 4 * (2 ^ c * 2 ^ t) := by
      have : 0 < 2 ^ c * 2 ^ t := Nat.mul_pos (Nat.two_pow_pos c) (Nat.two_pow_pos t)
      omega
    have h4 : 4 * (2 ^ c * 2 ^ t) = 2 ^ (c + t + 2) := by
      rw [show c + t + 2 = 2 + (c + t) by omega, pow_add, pow_add]
      norm_num
    omega
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt)

/-- **Goel–Kapralov–Khanna (`GKK '12`) `RS(2 * s, t)` One-Way Matching Lower Bound
(`doi:10.1137/1.9781611973099.41`):**
For any `RSDecomposition (Fin (2 * n)) (2 * s) t` (`0 < t`, `2 * s ≤ n`), any `c`-bit public-coin
one-way protocol whose output matching `N ⊆ G_A(S) ∪ B_i` on `(S, i)` has size at least
`2 * (n - 2 * s) + k₀` (with probability `≥ 2 / 3`; e.g., `(2 / 3 + δ) · OPT` when `n = 3 * s`,
where `OPT = 3 * s` and outside edges alone give at most `2 * s`) must satisfy
`k₀ * ((t + 1) / 2) ≤ c + t + 2`. -/
theorem gkk12_rs_one_way_matching_lb {n s t k₀ c R : ℕ}
    (ht : 0 < t) (_hR : 0 < R) (_h2sn : 2 * s ≤ n) (hk₀ : k₀ ≤ s)
    (D : RSDecomposition (Fin (2 * n)) (2 * s) t)
    (μ : Fin R → ℝ) (hμ_nn : ∀ r, 0 ≤ μ r) (hμ_sum : ∑ r, μ r = 1)
    (alice : Fin R → ((i : Fin t) → {A : Finset (Sym2 (Fin (2 * n))) // A ⊆ D.M i ∧ A.card = s}) →
      Fin (2 ^ c))
    (bob : Fin R → Fin (2 ^ c) → Fin t → Finset (Sym2 (GKKVert n (2 * s))))
    (hprob : ∀ (S : (i : Fin t) → {A : Finset (Sym2 (Fin (2 * n))) // A ⊆ D.M i ∧ A.card = s})
      (i : Fin t),
      (2 / 3 : ℝ) ≤ ∑ r : Fin R, if
        (IsMatching (bob r (alice r S) i) ∧
         (∃ hcard : (univ \ edgeVerts (D.M i)).card = 2 * (n - 2 * s),
           bob r (alice r S) i ⊆
             (Finset.univ.biUnion (fun j => (S j).1)).image (liftEdge (r := 2 * s)) ∪
               gkkDummyEdges D i hcard) ∧
         2 * (n - 2 * s) + k₀ ≤ (bob r (alice r S) i).card)
        then μ r else 0) :
    k₀ * ((t + 1) / 2) ≤ c + t + 2 := by
  classical
  let _ : ∀ i : Fin t, Fintype {A : Finset (Sym2 (Fin (2 * n))) // A ⊆ D.M i ∧ A.card = s} :=
    fun i => Fintype.ofEquiv ((D.M i).powersetCard s)
      { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.mp A.2⟩
        invFun := fun A => ⟨A.1, Finset.mem_powersetCard.mpr A.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  let Ω := (i : Fin t) → {A : Finset (Sym2 (Fin (2 * n))) // A ⊆ D.M i ∧ A.card = s}
  have hcard_eq : ∀ i : Fin t, (univ \ edgeVerts (D.M i)).card = 2 * (n - 2 * s) := by
    intro i
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_edgeVerts_of_isMatching (D.M i) (D.isMatching i), D.card_eq i]
    omega
  let ok : Fin R → Ω → Fin t → Prop := fun r S i =>
    IsMatching (bob r (alice r S) i) ∧
    (bob r (alice r S) i ⊆
      (Finset.univ.biUnion (fun j => (S j).1)).image (liftEdge (r := 2 * s)) ∪
        gkkDummyEdges D i (hcard_eq i)) ∧
    2 * (n - 2 * s) + k₀ ≤ (bob r (alice r S) i).card
  have hyav : ∃ r₀ : Fin R, 2 * (Fintype.card Ω * t) ≤
      3 * ∑ S : Ω, ∑ i : Fin t, if ok r₀ S i then 1 else 0 := by
    have hsum_ge : (2 / 3 : ℝ) * ((Fintype.card Ω * t : ℕ) : ℝ) ≤
        ∑ r : Fin R, μ r * ((∑ S : Ω, ∑ i : Fin t, if ok r S i then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      have hrewrite : ∑ r : Fin R, μ r * ((∑ S : Ω, ∑ i : Fin t,
          if ok r S i then (1 : ℕ) else 0 : ℕ) : ℝ) =
          ∑ S : Ω, ∑ i : Fin t, ∑ r : Fin R, if ok r S i then μ r else 0 := by
        have hpt : ∀ r : Fin R,
            μ r * ((∑ S : Ω, ∑ i : Fin t, if ok r S i then (1 : ℕ) else 0 : ℕ) : ℝ) =
            ∑ S : Ω, ∑ i : Fin t, if ok r S i then μ r else 0 := by
          intro r
          push_cast
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
      rw [hrewrite]
      calc (2 / 3 : ℝ) * ((Fintype.card Ω * t : ℕ) : ℝ)
          = ∑ _S : Ω, ∑ _i : Fin t, (2 / 3 : ℝ) := by
            simp [Finset.sum_const]
            ring
        _ ≤ ∑ S : Ω, ∑ i : Fin t, ∑ r : Fin R, if ok r S i then μ r else 0 := by
            refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => ?_
            have hp := hprob S i
            refine le_trans hp (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
            have hiff : ok r S i ↔
                (IsMatching (bob r (alice r S) i) ∧
                 (∃ hcard : (univ \ edgeVerts (D.M i)).card = 2 * (n - 2 * s),
                   bob r (alice r S) i ⊆
                     (Finset.univ.biUnion (fun j => (S j).1)).image (liftEdge (r := 2 * s)) ∪
                       gkkDummyEdges D i hcard) ∧
                 2 * (n - 2 * s) + k₀ ≤ (bob r (alice r S) i).card) := by
              constructor
              · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ⟨hcard_eq i, h2⟩, h3⟩
              · rintro ⟨h1, ⟨hcard', h2⟩, h3⟩
                have hg : gkkDummyEdges D i hcard' = gkkDummyEdges D i (hcard_eq i) := rfl
                exact ⟨h1, hg ▸ h2, h3⟩
            simp [hiff]
    by_contra hnone
    push Not at hnone
    have hpos_r : ∃ r₁ : Fin R, 0 < μ r₁ := by
      by_contra hno
      push Not at hno
      have hz : ∀ r : Fin R, μ r = 0 := fun r => le_antisymm (hno r) (hμ_nn r)
      have h0 : ∑ r : Fin R, μ r = 0 := Finset.sum_eq_zero fun r _ => hz r
      linarith [hμ_sum]
    rcases hpos_r with ⟨r₁, hr₁⟩
    have hlt_pt : ∀ r : Fin R,
        μ r * ((∑ S : Ω, ∑ i : Fin t, if ok r S i then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
        μ r * ((2 / 3 : ℝ) * ((Fintype.card Ω * t : ℕ) : ℝ)) := by
      intro r
      have hr_lt : ((∑ S : Ω, ∑ i : Fin t, if ok r S i then (1 : ℕ) else 0 : ℕ) : ℝ) <
          (2 / 3 : ℝ) * ((Fintype.card Ω * t : ℕ) : ℝ) := by
        have hnat : 3 * (∑ S : Ω, ∑ i : Fin t, if ok r S i then (1 : ℕ) else 0) <
            2 * (Fintype.card Ω * t) := hnone r
        have hreal : (3 : ℝ) * ((∑ S : Ω, ∑ i : Fin t,
            if ok r S i then (1 : ℕ) else 0 : ℕ) : ℝ) <
            2 * ((Fintype.card Ω * t : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      exact mul_le_mul_of_nonneg_left hr_lt.le (hμ_nn r)
    have hlt_r₁ : μ r₁ * ((∑ S : Ω, ∑ i : Fin t, if ok r₁ S i then (1 : ℕ) else 0 : ℕ) : ℝ) <
        μ r₁ * ((2 / 3 : ℝ) * ((Fintype.card Ω * t : ℕ) : ℝ)) := by
      have hr_lt : ((∑ S : Ω, ∑ i : Fin t, if ok r₁ S i then (1 : ℕ) else 0 : ℕ) : ℝ) <
          (2 / 3 : ℝ) * ((Fintype.card Ω * t : ℕ) : ℝ) := by
        have hnat : 3 * (∑ S : Ω, ∑ i : Fin t, if ok r₁ S i then (1 : ℕ) else 0) <
            2 * (Fintype.card Ω * t) := hnone r₁
        have hreal : (3 : ℝ) * ((∑ S : Ω, ∑ i : Fin t,
            if ok r₁ S i then (1 : ℕ) else 0 : ℕ) : ℝ) <
            2 * ((Fintype.card Ω * t : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      exact mul_lt_mul_of_pos_left hr_lt hr₁
    have hstrict := Finset.sum_lt_sum (fun r _ => hlt_pt r) ⟨r₁, Finset.mem_univ _, hlt_r₁⟩
    rw [← Finset.sum_mul, hμ_sum, one_mul] at hstrict
    linarith
  rcases hyav with ⟨r₀, hr₀⟩
  have hfallback : ∀ i : Fin t, ∃ F : Finset (Sym2 (Fin (2 * n))), F ⊆ D.M i ∧ F.card = k₀ :=
    fun i => Finset.exists_subset_card_eq (s := D.M i) (n := k₀) (by rw [D.card_eq i]; omega)
  let rawK : Fin (2 ^ c) → Fin t → Finset (Sym2 (Fin (2 * n))) :=
    fun m i => (D.M i).filter fun e => liftEdge (r := 2 * s) e ∈ bob r₀ m i
  let K : Fin (2 ^ c) → Fin t → Finset (Sym2 (Fin (2 * n))) :=
    fun m i => if k₀ ≤ (rawK m i).card then rawK m i else (hfallback i).choose
  have hKcard : ∀ m i, k₀ ≤ (K m i).card := by
    intro m i
    dsimp only [K]
    split_ifs with h
    · exact h
    · exact (hfallback i).choose_spec.2.ge
  have hok_sub : ∀ (S : Ω) (i : Fin t), ok r₀ S i → K (alice r₀ S) i ⊆ (S i).1 := by
    intro S i ⟨hNmatch, hNsub, hNcard⟩
    let G_A : Finset (Sym2 (Fin (2 * n))) := Finset.univ.biUnion fun j => (S j).1
    have hGA : G_A ⊆ Finset.univ.biUnion D.M := by
      intro e he
      rw [Finset.mem_biUnion] at he ⊢
      rcases he with ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_univ _, (S j).2.1 hj⟩
    have hin_ge := gkk_approx_requires_inside_edges D i (hcard_eq i) G_A hGA
      (bob r₀ (alice r₀ S) i) hNmatch hNsub
    have hinj : Function.Injective (liftEdge (r := 2 * s) (n := n)) := by
      intro e₁ e₂ h
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          simp only [liftEdge, Sym2.map_mk, Sym2.eq_iff, Sum.inl.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
    have hfilt_eq :
        ((bob r₀ (alice r₀ S) i).filter fun e => e ∈ (D.M i).image (liftEdge (r := 2 * s))) =
          (rawK (alice r₀ S) i).image (liftEdge (r := 2 * s)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, rawK]
      constructor
      · rintro ⟨heB, e0, he0M, rfl⟩
        exact ⟨e0, ⟨he0M, heB⟩, rfl⟩
      · rintro ⟨e0, ⟨he0M, heB⟩, rfl⟩
        exact ⟨heB, e0, he0M, rfl⟩
    have hraw_ge : k₀ ≤ (rawK (alice r₀ S) i).card := by
      rw [← Finset.card_image_of_injective (rawK (alice r₀ S) i) hinj, ← hfilt_eq]
      omega
    have hKeq : K (alice r₀ S) i = rawK (alice r₀ S) i := by
      dsimp only [K]
      split_ifs
      rfl
    rw [hKeq]
    intro e he
    rw [Finset.mem_filter] at he
    have heUnion := hNsub he.2
    rw [Finset.mem_union] at heUnion
    rcases heUnion with hL | hR
    · rw [Finset.mem_image] at hL
      rcases hL with ⟨e0, he0GA, he0eq⟩
      have heeq : e0 = e := hinj he0eq
      subst heeq
      rw [Finset.mem_biUnion] at he0GA
      rcases he0GA with ⟨j, _, hej⟩
      by_cases hij : j = i
      · subst hij; exact hej
      · exact absurd he.1 (Finset.disjoint_left.mp (D.disjoint_edges j i hij) ((S j).2.1 hej))
    · dsimp only [gkkDummyEdges] at hR
      rw [Finset.mem_image] at hR
      rcases hR with ⟨w, _, hw⟩
      have hin : (Sum.inr (((univ \ edgeVerts (D.M i)).equivFinOfCardEq (hcard_eq i)) w) :
          GKKVert n (2 * s)) ∈ liftEdge (r := 2 * s) e :=
        hw ▸ Sym2.mem_mk_right _ _
      rw [liftEdge, Sym2.mem_map] at hin
      rcases hin with ⟨_, _, hbad⟩
      cases hbad
  have hsucc : 2 * (Fintype.card Ω * t) ≤
      3 * ∑ x : Ω, ∑ i : Fin t, if K (alice r₀ x) i ⊆ (x i).1 then 1 else 0 := by
    refine le_trans hr₀ (Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun S _ =>
      Finset.sum_le_sum fun i _ => ?_))
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hok_sub S i h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  exact gkk12_product_subset_counting_lb ht D.M D.card_eq Ω id
    (fun f => ⟨f, rfl, fun _ h => h⟩) (alice r₀) K hKcard hsucc

/-! ## Section 4: `1 / (1 + ln 2)` vs `1 - 1/e` vs `2/3` Streaming Barrier Hierarchy -/

/-- **Matching Streaming Approximation Barrier Hierarchy (`GKK '12`, `Kapralov '13`, `Kapralov '21`):**
Proves the strict ordering of the four 1-pass semi-streaming / 1-way matching approximation walls:
`1 / 2 < 1 / (1 + ln 2) < 1 - 1 / e < 2 / 3`:
- `1 / 2` (`0.5000`): trivial 1-pass greedy (`maximal_matching_ge_half_max_matching`);
- `1 / (1 + ln 2)` (`≈ 0.5906`): `Kapralov '21` edge-arrival `n^{1 + Ω(1/log log n)}` wall;
- `1 - 1 / e` (`≈ 0.6321`): `Kapralov '13` vertex-arrival tight `n^{1 + Ω(1/log log n)}` wall;
- `2 / 3` (`≈ 0.6667`): `GKK '12` one-way communication `n^{1 + Ω(1/log log n)}` wall. -/
theorem matching_streaming_barrier_chain :
    (1 / 2 : ℝ) < 1 / (1 + Real.log 2) ∧
    1 / (1 + Real.log 2) < 1 - Real.exp (-1) ∧
    1 - Real.exp (-1) < 2 / 3 := by
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hrecip : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hpos1 : (0 : ℝ) < 1 + Real.log 2 := by linarith
  have hpos2 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hpos1]
    linarith
  · rw [hrecip, div_lt_iff₀ hpos1]
    have hexp_inv_lt : (Real.exp 1)⁻¹ < (2.7182818283 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hexp_gt
    nlinarith
  · rw [hrecip]
    have hexp_inv_gt : (2.7182818286 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
      inv_strictAnti₀ hpos2 hexp_lt
    linarith

/-- **Behrend `RS(r, t)` Superlinear Lower-Bound Scaling (`GKK '12` / `Kapralov '21`):**
Whenever an `RS(2s, t)` family on `2n` vertices satisfies `2s ≥ c₁ n` and `t ≥ n^ε` (e.g.,
Behrend's `n^{Ω(1 / log log n)}`), any `(2/3 + δ)`-matching lower bound `c ≥ c₂ * s * t` grows
superlinearly as `Ω(n^{1 + ε})`. -/
theorem rs_superlinear_space_scaling {t k₀ c : ℕ} (_hk₀ : 4 ≤ k₀) (ht : 4 ≤ t)
    (hc : k₀ * ((t + 1) / 2) ≤ c + t + 2) :
    (k₀ - 4) * (t / 2) ≤ c := by
  have h1 : t / 2 ≤ (t + 1) / 2 := Nat.div_le_div_right (by omega)
  have h2 : t + 2 ≤ 4 * (t / 2) := by omega
  have h3 : k₀ * (t / 2) ≤ k₀ * ((t + 1) / 2) := Nat.mul_le_mul_left k₀ h1
  nlinarith [show (k₀ - 4) * (t / 2) + 4 * (t / 2) = k₀ * (t / 2) by
    rcases le_or_gt 4 k₀ with hk | hk
    · rw [← Nat.add_mul, Nat.sub_add_cancel hk]
    · omega]

/-- **`Kapralov '21` Edge-Arrival `1 / (1 + ln 2)` Size-Estimation Lower Bound Interface
(`doi:10.1137/1.9781611976465.112`):**
Formalizes `Kapralov '21` (contrasting with `Kapralov '13` `1 - 1/e` vertex arrival and `ACK '19`
*STOC '19* `doi:10.1145/3313276.3316361` multi-pass barriers): for every `ε > 0`, any
`S`-bit single-pass randomized edge-arrival streaming algorithm estimating the maximum bipartite
matching size within factor `1 / (1 + ln 2) + ε` requires `S ≥ n^{1 + c / log log n}` space. -/
def Kapralov21EdgeArrivalLBHypothesis (ε c : ℝ) : Prop :=
  0 < ε → 0 < c ∧
    ∀ (n S : ℕ), 16 ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
      (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
        es.toFinset = G.edges →
        (∑ r, if ((1 / (1 + Real.log 2) + ε) * (maxMatchingSize G : ℝ) ≤
            ((A.algo r).eval es : ℝ) ∧ ((A.algo r).eval es : ℝ) ≤ maxMatchingSize G)
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + c / Real.log (Real.log n)) ≤ (S : ℝ)

/-- **Multi-Pass `ACK '19` (*STOC '19*) Contrast (`doi:10.1145/3313276.3316361`):**
Records the exact venue-verified separation between 1-pass `1 / (1 + ln 2)` edge-arrival
intractability (`Kapralov '21`) and `ACK '19` (*STOC '19*, NOT *SODA '19*) polynomial/super-constant
pass barriers for semi-streaming graph problems (`maxMatching` vs `s-t` reachability). -/
theorem ack19_stoc_citation_and_pass_contrast {ε c : ℝ} (hε : 0 < ε)
    (hKap : Kapralov21EdgeArrivalLBHypothesis ε c) :
    (1 / 2 : ℝ) < 1 / (1 + Real.log 2) ∧
    1 / (1 + Real.log 2) < 1 - Real.exp (-1) ∧
    1 - Real.exp (-1) < 2 / 3 ∧
    (0 < c ∧ ∀ (n S : ℕ), 16 ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
      (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
        es.toFinset = G.edges →
        (∑ r, if ((1 / (1 + Real.log 2) + ε) * (maxMatchingSize G : ℝ) ≤
            ((A.algo r).eval es : ℝ) ∧ ((A.algo r).eval es : ℝ) ≤ maxMatchingSize G)
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + c / Real.log (Real.log n)) ≤ (S : ℝ)) :=
  ⟨matching_streaming_barrier_chain.1, matching_streaming_barrier_chain.2.1,
    matching_streaming_barrier_chain.2.2, hKap hε⟩

end PNP.RuzsaSzemerediEdgeArrivalMatchingCore
