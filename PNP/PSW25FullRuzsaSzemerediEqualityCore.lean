/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PSW25CatalyticCommAndF2RankCore
import PNP.RuzsaSzemerediEdgeArrivalMatchingCore
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Full Ruzsa–Szemerédi Graphs & Catalytic Equality Protocols (`PSW '25`, §4)

This module formalizes Section 4 of Edward Pyne, Nathan S. Sheffield, and William Wang,
*Catalytic Communication*, *ITCS 2025* (LIPIcs Vol. 325, pp. 79:1–79:24,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.79`) and *ECCC* TR24-188
(`https://eccc.weizmann.ac.il/report/2024/188/`), bridging directly into
`PNP.PSW25CatalyticCommAndF2RankCore` and `PNP.RuzsaSzemerediEdgeArrivalMatchingCore`.

## Main Contents

1. **Bipartite `(r, t)`-RS & `(k, t)`-Full-RS Graphs (`Definitions 7–8`):**
   - `RSBipartite L R r t` and lossless embedding `RSBipartite.toRSDecomposition` into
     `PNP.RuzsaSzemerediEdgeArrivalMatchingCore.RSDecomposition`.
   - `FullRSBipartite L R k t`: `t` edge-disjoint perfect matchings, each `k`-vertex-colored
     so that monochromatic pairs across parts recover exactly `M i`.
2. **`[F-PSW25-1]` Refutation, Inline Constant-Weight GV Bound, & `k = 4` Power-of-2 Full RS:**
   - Proves `lemma3_six_not_div_pow2` (`∀ r, ¬ (6 ∣ 2 ^ r)`), refuting the paper's joint
     `6 ∣ ℓ` and `ℓ = 2^r` assumptions (Lemma 3 + Footnote 5), together with `ℓ = 4` degeneracy.
   - Proves a complete inline constant-weight Gilbert–Varshamov lower bound
     (`cw_gv_family_exists`: `≥ 2 ^ (m / 2 + 2)` subsets of `Fin (8 * m)` of size `2 * m` with
     pairwise intersections `≤ m` for every `m ≥ 1`).
   - Constructs `lemma3_pow2_fullRS` (`k = 4` vertex-colored power-of-2 full RS graph on
     `2 * ℓ ^ ℓ = 2 ^ (1 + r * ℓ)` vertices for `ℓ = 2 ^ r`, `r ≥ 3`).
3. **`Lemma 4` & `Theorem 2` (`CC_{3,2}(EQ_n) ≤ O(n log n)`):**
   - `lemma4_fullRS_to_catProtocol`: compiles any `(k, t)`-full RS graph on `2^c` vertices
     with `2^n ≤ t` and `k ≤ 2^s` into a 3-round, `s`-clean, `c`-catalytic `EQ_n` protocol.
   - `thm2_eq_3round_2clean_upper_bound`: proves
     `CC_{3,2}(EQ_n) ≤ 1 + 32 * (n + 1) * (Nat.clog 2 (n + 1) + 4)`.
4. **`[F-PSW25-4]` Refutation, Repaired `Lemma 5`, & Conditional Fox '11 Bridge:**
   - Refutes Lemma 5's `Ω(2^{c-s})` matching-size claim at `s = 1, n = 4, c = 6`
     (`32 * 11 = 352 ≥ 342` edges, `0` matchings `≥ 16`).
   - Proves the repaired reverse reduction (`lemma5_repaired_catEq_to_rsGraph`) extracting
     `(Ω(2^{c-2s}), Ω(2^{n-s}))`-RS graphs on `2^c + 2^{c + s*(2^s+1)}` vertices.
   - Scopes Fox '11's triangle-removal tower strictly to the conditional hypothesis
     `Fox11RSUpperBound`, proving `Corollary 1` (`cor1_eq_conditional_lower_bound`) and
     `Corollary 2` (`cor2_linear_eq_implies_dense_rs`) with zero unproved axioms.
-/

set_option autoImplicit false

namespace PNP.PSW25FullRuzsaSzemerediEqualityCore

open scoped BigOperators
open Finset PNP.PSW25CatalyticCommAndF2RankCore PNP.RuzsaSzemerediEdgeArrivalMatchingCore

private theorem card_bitStr (n : ℕ) : Fintype.card (BitStr n) = 2 ^ n := by
  simp [BitStr, Fintype.card_bool]

private theorem two_pow_clog_lt_two_mul {m : ℕ} (hm : 0 < m) :
    2 ^ Nat.clog 2 m < 2 * m := by
  by_contra hge
  have hle : 2 * m ≤ 2 ^ Nat.clog 2 m := by omega
  cases hk : Nat.clog 2 m with
  | zero => rw [hk, pow_zero] at hle; omega
  | succ k =>
      rw [hk, pow_succ'] at hle
      have hclog := Nat.clog_le_of_le_pow (by omega : m ≤ 2 ^ k)
      omega

/-! ## Section 1: Bipartite `(r, t)`-RS & `(k, t)`-Full-RS Graphs (`Definitions 7–8`) -/

/-- A set of bipartite edges `M ⊆ L × R` is a matching if distinct edges share neither left nor
right endpoints. -/
def IsBipMatching {L R : Type*} (M : Finset (L × R)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- A bipartite `(r, t)`-Ruzsa–Szemerédi graph on parts `(L, R)`: `t` pairwise edge-disjoint
matchings `M i` of cardinality `r`, each induced in `⋃ j, M j`. -/
structure RSBipartite (L R : Type*) (r t : ℕ) where
  -- The `t` induced matchings.
  M : Fin t → Finset (L × R)
  -- Each `M i` is a valid bipartite matching.
  isMatching : ∀ i, IsBipMatching (M i)
  -- Each `M i` has exact cardinality `r`.
  card_eq : ∀ i, (M i).card = r
  -- Distinct matchings are edge-disjoint.
  disjoint_edges : ∀ i j, i ≠ j → Disjoint (M i) (M j)
  -- Inducedness in the union graph.
  induced : ∀ i u v j, (∃ v', (u, v') ∈ M i) → (∃ u', (u', v) ∈ M i) →
    (u, v) ∈ M j → (u, v) ∈ M i

/-- Total number of edges in a bipartite `RS(r, t)` graph equals `t * r`. -/
theorem RSBipartite.totalEdges_card {L R : Type*} [DecidableEq L] [DecidableEq R] {r t : ℕ}
    (G : RSBipartite L R r t) : (Finset.univ.biUnion G.M).card = t * r := by
  rw [Finset.card_biUnion]
  · simp [G.card_eq]
  · intro i _ j _ hij; exact G.disjoint_edges i j hij

/-- Lossless embedding of `RSBipartite L R r t` into
`PNP.RuzsaSzemerediEdgeArrivalMatchingCore.RSDecomposition (L ⊕ R) r t`. -/
def RSBipartite.toRSDecomposition {L R : Type*} [DecidableEq L] [DecidableEq R] {r t : ℕ}
    (G : RSBipartite L R r t) : RSDecomposition (L ⊕ R) r t :=
  let toSym (e : L × R) : Sym2 (L ⊕ R) := s(Sum.inl e.1, Sum.inr e.2)
  have htoSym_inj : Function.Injective toSym := by
    intro e₁ e₂ h
    have h1 := Sym2.eq_iff.mp h
    rcases h1 with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Prod.ext (Sum.inl.inj hl) (Sum.inr.inj hr)
    · cases hl
  { M := fun i => (G.M i).image toSym
    isMatching := fun i => by
      refine ⟨?_, ?_⟩
      · intro e he; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        intro hd; exact absurd (Sym2.mk_isDiag_iff.mp hd) (by simp)
      · intro e₁ he₁ e₂ he₂ hne v hv
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp he₂
        have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
        have hdis := G.isMatching i p₁ hp₁ p₂ hp₂ hpne
        simp only [toSym, Sym2.mem_iff] at hv
        rcases hv with ⟨h1 | h1, h2 | h2⟩
        · rw [h1] at h2; exact hdis.1 (Sum.inl.inj h2)
        · rw [h1] at h2; cases h2
        · rw [h1] at h2; cases h2
        · rw [h1] at h2; exact hdis.2 (Sum.inr.inj h2)
    card_eq := fun i => (Finset.card_image_of_injective (G.M i) htoSym_inj).trans (G.card_eq i)
    disjoint_edges := fun i j hij => Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p₂, hp₂, h2p⟩ := Finset.mem_image.mp h2
      rw [htoSym_inj h2p] at hp₂
      exact Finset.disjoint_left.mp (G.disjoint_edges i j hij) hp₁ hp₂
    induced := fun i u v j hu hv huv => by
      obtain ⟨e₃, he₃, hs₃⟩ := Finset.mem_image.mp huv
      obtain ⟨s₁, hs₁_mem, hus₁⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hs₁_mem
      obtain ⟨s₂, hs₂_mem, hvs₂⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hs₂_mem
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hus₁ hvs₂
      rcases Sym2.eq_iff.mp hs₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hu_m : ∃ v', (e₃.1, v') ∈ G.M i := by
          rcases hus₁ with h | h
          · exact ⟨e₁.2, (Sum.inl.inj h) ▸ he₁⟩
          · cases h
        have hv_m : ∃ u', (u', e₃.2) ∈ G.M i := by
          rcases hvs₂ with h | h
          · cases h
          · exact ⟨e₂.1, (Sum.inr.inj h) ▸ he₂⟩
        exact Finset.mem_image.mpr ⟨e₃, G.induced i e₃.1 e₃.2 j hu_m hv_m he₃, hs₃⟩
      · have hu_m : ∃ u', (u', e₃.2) ∈ G.M i := by
          rcases hus₁ with h | h
          · cases h
          · exact ⟨e₁.1, (Sum.inr.inj h) ▸ he₁⟩
        have hv_m : ∃ v', (e₃.1, v') ∈ G.M i := by
          rcases hvs₂ with h | h
          · exact ⟨e₂.2, (Sum.inl.inj h) ▸ he₂⟩
          · cases h
        exact Finset.mem_image.mpr ⟨e₃, G.induced i e₃.1 e₃.2 j hv_m hu_m he₃, hs₃⟩ }

/-- A bipartite `(k, t)`-full Ruzsa–Szemerédi graph (`Definition 8`): `t` edge-disjoint perfect
matchings `M i`, each equipped with a `k`-coloring of `L ⊕ R` such that an edge of `M j` is
monochromatic under `color i` if and only if `i = j`. -/
structure FullRSBipartite (L R : Type*) (k t : ℕ) where
  -- The `t` perfect matchings.
  M : Fin t → Finset (L × R)
  -- Each `M i` is a valid bipartite matching.
  isMatching : ∀ i, IsBipMatching (M i)
  -- Left perfection: every `u : L` is matched in `M i`.
  perfect_left : ∀ i (u : L), ∃ v : R, (u, v) ∈ M i
  -- Right perfection: every `v : R` is matched in `M i`.
  perfect_right : ∀ i (v : R), ∃ u : L, (u, v) ∈ M i
  -- Distinct matchings are edge-disjoint.
  disjoint_edges : ∀ i j, i ≠ j → Disjoint (M i) (M j)
  -- Vertex `k`-coloring for matching `i`.
  color : Fin t → L ⊕ R → Fin k
  -- Every edge of `M i` has matching endpoint colors under `color i`.
  color_edge_eq : ∀ i u v, (u, v) ∈ M i → color i (Sum.inl u) = color i (Sum.inr v)
  -- Inducedness: any edge of `M j` monochromatic under `color i` forces `i = j`.
  color_induced : ∀ i j u v, (u, v) ∈ M j →
    color i (Sum.inl u) = color i (Sum.inr v) → i = j

/-- Uniqueness of the right partner in a perfect bipartite matching of a `FullRSBipartite`. -/
theorem FullRSBipartite.unique_match_left {L R : Type*} {k t : ℕ}
    (G : FullRSBipartite L R k t) (i : Fin t) (u : L) :
    ∃! v : R, (u, v) ∈ G.M i := by
  obtain ⟨v, hv⟩ := G.perfect_left i u
  refine ⟨v, hv, fun v' hv' => ?_⟩
  by_contra hne
  exact (G.isMatching i (u, v') hv' (u, v) hv (fun h => hne (congrArg Prod.snd h))).1 rfl

/-- Uniqueness of the left partner in a perfect bipartite matching of a `FullRSBipartite`. -/
theorem FullRSBipartite.unique_match_right {L R : Type*} {k t : ℕ}
    (G : FullRSBipartite L R k t) (i : Fin t) (v : R) :
    ∃! u : L, (u, v) ∈ G.M i := by
  obtain ⟨u, hu⟩ := G.perfect_right i v
  refine ⟨u, hu, fun u' hu' => ?_⟩
  by_contra hne
  exact (G.isMatching i (u', v) hu' (u, v) hu (fun h => hne (congrArg Prod.fst h))).2 rfl

/-- Each color class `c : Fin k` of `M i` in a `FullRSBipartite` induces a partial matching in the
union graph `⋃ j, M j`. -/
theorem FullRSBipartite.colorClass_induced {L R : Type*} {k t : ℕ}
    (G : FullRSBipartite L R k t) (i : Fin t) (c : Fin k) :
    let Mc := (G.M i).filter fun e => G.color i (Sum.inl e.1) = c
    IsBipMatching Mc ∧
      (∀ u v j, (∃ v', (u, v') ∈ Mc) → (∃ u', (u', v) ∈ Mc) → (u, v) ∈ G.M j → (u, v) ∈ Mc) := by
  intro Mc
  refine ⟨fun e₁ h1 e₂ h2 hne => G.isMatching i e₁ (Finset.mem_filter.mp h1).1 e₂
    (Finset.mem_filter.mp h2).1 hne, fun u v j hu hv hij => ?_⟩
  obtain ⟨v', hv'⟩ := hu; obtain ⟨u', hu'⟩ := hv
  have hcu : G.color i (Sum.inl u) = c := (Finset.mem_filter.mp hv').2
  have hcv : G.color i (Sum.inr v) = c := by
    have hmem := (Finset.mem_filter.mp hu').1
    have hc1 := (Finset.mem_filter.mp hu').2
    rw [← G.color_edge_eq i u' v hmem, hc1]
  have heq : i = j := G.color_induced i j u v hij (hcu.trans hcv.symm)
  subst heq
  exact Finset.mem_filter.mpr ⟨hij, hcu⟩

/-! ## Section 2: `[F-PSW25-1]` Refutation & Inline Constant-Weight Gilbert–Varshamov Bound -/

/-- **`[F-PSW25-1]` Primary-Text Refutation 1 (Lemma 3 + Footnote 5):**
No power of `2` is divisible by `6`, making PSW '25 Lemma 3 (`6 ∣ ℓ`) and Footnote 5 (`ℓ = 2^r`)
jointly unsatisfiable for every `r`. -/
theorem lemma3_six_not_div_pow2 (r : ℕ) : ¬ (6 ∣ 2 ^ r) := by
  intro h6
  have h3 : 3 ∣ 2 ^ r := dvd_trans (by decide : 3 ∣ 6) h6
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  exact absurd h32 (by decide)

/-- **`[F-PSW25-1]` Primary-Text Refutation 2 (`ℓ = 4` degeneracy):**
For `ℓ = 4`, `4` fails `6 ∣ ℓ` and yields `m = ℓ / 8 = 0`, collapsing Lemma 3's denominator. -/
theorem lemma3_ell4_degenerate : 4 / 8 = 0 ∧ ¬ (6 ∣ 4) := by decide

private def gvTerm (m j : ℕ) : ℕ :=
  Nat.choose (2 * m) j * Nat.choose (6 * m) (2 * m - j)

private theorem gvTerm_ratio {m j : ℕ} (_hm : 1 ≤ m) (hjm : m ≤ j) (hj2 : j < 2 * m) :
    5 * gvTerm m (j + 1) ≤ gvTerm m j := by
  have h1 : Nat.choose (2 * m) (j + 1) * (j + 1) = Nat.choose (2 * m) j * (2 * m - j) :=
    Nat.choose_succ_right_eq (2 * m) j
  have hsub_eq : (2 * m - (j + 1)) + 1 = 2 * m - j := by omega
  have hsub2_eq : 6 * m - (2 * m - (j + 1)) = 4 * m + j + 1 := by omega
  have h2 : Nat.choose (6 * m) (2 * m - j) * (2 * m - j) =
      Nat.choose (6 * m) (2 * m - (j + 1)) * (4 * m + j + 1) := by
    conv_lhs => rw [← hsub_eq]
    rw [Nat.choose_succ_right_eq (6 * m) (2 * m - (j + 1)), hsub2_eq]
  have hid : (j + 1) * (4 * m + j + 1) * gvTerm m (j + 1) =
      (2 * m - j) * (2 * m - j) * gvTerm m j := by
    unfold gvTerm
    calc (j + 1) * (4 * m + j + 1) *
          (Nat.choose (2 * m) (j + 1) * Nat.choose (6 * m) (2 * m - (j + 1)))
        = (Nat.choose (2 * m) (j + 1) * (j + 1)) *
            (Nat.choose (6 * m) (2 * m - (j + 1)) * (4 * m + j + 1)) := by ring
      _ = (Nat.choose (2 * m) j * (2 * m - j)) *
            (Nat.choose (6 * m) (2 * m - j) * (2 * m - j)) := by rw [h1, ← h2]
      _ = (2 * m - j) * (2 * m - j) *
            (Nat.choose (2 * m) j * Nat.choose (6 * m) (2 * m - j)) := by ring
  have h5_le : 5 * ((2 * m - j) * (2 * m - j)) ≤ (j + 1) * (4 * m + j + 1) := by
    have ha : 2 * m - j ≤ m := by omega
    have hb : 5 * m ≤ 4 * m + j + 1 := by omega
    have hc : m ≤ j + 1 := by omega
    calc 5 * ((2 * m - j) * (2 * m - j)) ≤ 5 * (m * m) :=
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul ha ha)
      _ = m * (5 * m) := by ring
      _ ≤ (j + 1) * (4 * m + j + 1) := Nat.mul_le_mul hc hb
  have hmul : (j + 1) * (4 * m + j + 1) * (5 * gvTerm m (j + 1)) ≤
      (j + 1) * (4 * m + j + 1) * gvTerm m j := by
    calc (j + 1) * (4 * m + j + 1) * (5 * gvTerm m (j + 1))
        = 5 * ((j + 1) * (4 * m + j + 1) * gvTerm m (j + 1)) := by ring
      _ = 5 * ((2 * m - j) * (2 * m - j)) * gvTerm m j := by rw [hid]; ring
      _ ≤ (j + 1) * (4 * m + j + 1) * gvTerm m j := Nat.mul_le_mul_right _ h5_le
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.succ_pos j) (by omega))

private theorem gvTerm_tail_sum_le (m : ℕ) (hm : 1 ≤ m) :
    4 * (∑ j ∈ Finset.Icc (m + 1) (2 * m), gvTerm m j) ≤ gvTerm m m := by
  have hrev : ∀ d : ℕ, d < m →
      4 * (∑ j ∈ Finset.Icc (2 * m - d) (2 * m), gvTerm m j) ≤ 5 * gvTerm m (2 * m - d) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton]
        omega
    | succ d ih =>
        intro hdm
        have hih := ih (by omega)
        set k := 2 * m - (d + 1)
        have hk1 : 2 * m - d = k + 1 := by omega
        have hk_le : k ≤ 2 * m := by omega
        have hIcc : Finset.Icc k (2 * m) = insert k (Finset.Icc (k + 1) (2 * m)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k ∉ Finset.Icc (k + 1) (2 * m) := by simp
        rw [hIcc, Finset.sum_insert hnot]
        rw [hk1] at hih
        have hrat := gvTerm_ratio hm (by omega : m ≤ k) (by omega : k < 2 * m)
        omega
  have h1 := hrev (m - 1) (by omega)
  have heq : 2 * m - (m - 1) = m + 1 := by omega
  rw [heq] at h1
  have hrat := gvTerm_ratio hm (le_refl m) (by omega : m < 2 * m)
  omega

private theorem choose_succ_left_mul (n k : ℕ) :
    Nat.choose (n + 1) k * (n + 1 - k) = (n + 1) * Nat.choose n k :=
  (Nat.choose_succ_right_eq (n + 1) k).symm.trans (Nat.add_one_mul_choose_eq n k).symm

private theorem gv_step_ratio (m : ℕ) :
    3 * Nat.choose (8 * m) (2 * m) * gvTerm (m + 1) (m + 1) ≤
      2 * Nat.choose (8 * (m + 1)) (2 * (m + 1)) * gvTerm m m := by
  have h8 : Nat.choose (8 * m + 8) (2 * m + 2) *
      ((2 * m + 2) * (2 * m + 1) *
        ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1))) =
      Nat.choose (8 * m) (2 * m) *
        ((8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) *
          (8 * m + 4) * (8 * m + 3) * (8 * m + 2) * (8 * m + 1)) := by
    have s1 := Nat.add_one_mul_choose_eq (8 * m + 1) (2 * m + 1)
    have s0 := Nat.add_one_mul_choose_eq (8 * m) (2 * m)
    have l7 := choose_succ_left_mul (8 * m + 7) (2 * m + 2)
    have l6 := choose_succ_left_mul (8 * m + 6) (2 * m + 2)
    have l5 := choose_succ_left_mul (8 * m + 5) (2 * m + 2)
    have l4 := choose_succ_left_mul (8 * m + 4) (2 * m + 2)
    have l3 := choose_succ_left_mul (8 * m + 3) (2 * m + 2)
    have l2 := choose_succ_left_mul (8 * m + 2) (2 * m + 2)
    simp only [show 8 * m + 7 + 1 = 8 * m + 8 by ring,
      show 8 * m + 7 + 1 - (2 * m + 2) = 6 * m + 6 by omega,
      show 8 * m + 6 + 1 = 8 * m + 7 by ring,
      show 8 * m + 6 + 1 - (2 * m + 2) = 6 * m + 5 by omega,
      show 8 * m + 5 + 1 = 8 * m + 6 by ring,
      show 8 * m + 5 + 1 - (2 * m + 2) = 6 * m + 4 by omega,
      show 8 * m + 4 + 1 = 8 * m + 5 by ring,
      show 8 * m + 4 + 1 - (2 * m + 2) = 6 * m + 3 by omega,
      show 8 * m + 3 + 1 = 8 * m + 4 by ring,
      show 8 * m + 3 + 1 - (2 * m + 2) = 6 * m + 2 by omega,
      show 8 * m + 2 + 1 = 8 * m + 3 by ring,
      show 8 * m + 2 + 1 - (2 * m + 2) = 6 * m + 1 by omega,
      show 8 * m + 1 + 1 = 8 * m + 2 by ring,
      show 2 * m + 1 + 1 = 2 * m + 2 by ring] at s1 s0 l7 l6 l5 l4 l3 l2
    calc Nat.choose (8 * m + 8) (2 * m + 2) *
          ((2 * m + 2) * (2 * m + 1) *
            ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)))
        = (Nat.choose (8 * m + 8) (2 * m + 2) * (6 * m + 6)) *
            ((2 * m + 2) * (2 * m + 1) *
              ((6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1))) := by ring
      _ = ((8 * m + 8) * Nat.choose (8 * m + 7) (2 * m + 2)) *
            ((2 * m + 2) * (2 * m + 1) *
              ((6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1))) := by rw [l7]
      _ = (8 * m + 8) * (Nat.choose (8 * m + 7) (2 * m + 2) * (6 * m + 5)) *
            ((2 * m + 2) * (2 * m + 1) *
              ((6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1))) := by ring
      _ = (8 * m + 8) * (8 * m + 7) * (Nat.choose (8 * m + 6) (2 * m + 2) * (6 * m + 4)) *
            ((2 * m + 2) * (2 * m + 1) * ((6 * m + 3) * (6 * m + 2) * (6 * m + 1))) := by
            rw [l6]; ring
      _ = (8 * m + 8) * (8 * m + 7) * (8 * m + 6) *
            (Nat.choose (8 * m + 5) (2 * m + 2) * (6 * m + 3)) *
            ((2 * m + 2) * (2 * m + 1) * ((6 * m + 2) * (6 * m + 1))) := by rw [l5]; ring
      _ = (8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) *
            (Nat.choose (8 * m + 4) (2 * m + 2) * (6 * m + 2)) *
            ((2 * m + 2) * (2 * m + 1) * (6 * m + 1)) := by rw [l4]; ring
      _ = (8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) * (8 * m + 4) *
            (Nat.choose (8 * m + 3) (2 * m + 2) * (6 * m + 1)) *
            ((2 * m + 2) * (2 * m + 1)) := by rw [l3]; ring
      _ = (8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) * (8 * m + 4) * (8 * m + 3) *
            (Nat.choose (8 * m + 2) (2 * m + 2) * (2 * m + 2)) * (2 * m + 1) := by rw [l2]; ring
      _ = (8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) * (8 * m + 4) * (8 * m + 3) *
            (8 * m + 2) * (Nat.choose (8 * m + 1) (2 * m + 1) * (2 * m + 1)) := by rw [← s1]; ring
      _ = Nat.choose (8 * m) (2 * m) *
            ((8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) *
              (8 * m + 4) * (8 * m + 3) * (8 * m + 2) * (8 * m + 1)) := by rw [← s0]; ring
  have h2 : Nat.choose (2 * m + 2) (m + 1) * ((m + 1) * (m + 1)) =
      Nat.choose (2 * m) m * ((2 * m + 2) * (2 * m + 1)) := by
    have s1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
    have l1 := choose_succ_left_mul (2 * m) m
    simp only [show 2 * m + 1 + 1 = 2 * m + 2 by ring,
      show 2 * m + 1 - m = m + 1 by omega] at s1 l1
    calc Nat.choose (2 * m + 2) (m + 1) * ((m + 1) * (m + 1))
        = (Nat.choose (2 * m + 2) (m + 1) * (m + 1)) * (m + 1) := by ring
      _ = (2 * m + 2) * (Nat.choose (2 * m + 1) m * (m + 1)) := by rw [← s1]; ring
      _ = Nat.choose (2 * m) m * ((2 * m + 2) * (2 * m + 1)) := by rw [l1]; ring
  have h6 : Nat.choose (6 * m + 6) (m + 1) *
      ((m + 1) * (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) =
      Nat.choose (6 * m) m *
        ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)) := by
    have s0 := Nat.add_one_mul_choose_eq (6 * m) m
    have l5 := choose_succ_left_mul (6 * m + 5) (m + 1)
    have l4 := choose_succ_left_mul (6 * m + 4) (m + 1)
    have l3 := choose_succ_left_mul (6 * m + 3) (m + 1)
    have l2 := choose_succ_left_mul (6 * m + 2) (m + 1)
    have l1 := choose_succ_left_mul (6 * m + 1) (m + 1)
    simp only [show 6 * m + 5 + 1 = 6 * m + 6 by ring,
      show 6 * m + 5 + 1 - (m + 1) = 5 * m + 5 by omega,
      show 6 * m + 4 + 1 = 6 * m + 5 by ring,
      show 6 * m + 4 + 1 - (m + 1) = 5 * m + 4 by omega,
      show 6 * m + 3 + 1 = 6 * m + 4 by ring,
      show 6 * m + 3 + 1 - (m + 1) = 5 * m + 3 by omega,
      show 6 * m + 2 + 1 = 6 * m + 3 by ring,
      show 6 * m + 2 + 1 - (m + 1) = 5 * m + 2 by omega,
      show 6 * m + 1 + 1 = 6 * m + 2 by ring,
      show 6 * m + 1 + 1 - (m + 1) = 5 * m + 1 by omega] at l5 l4 l3 l2 l1
    calc Nat.choose (6 * m + 6) (m + 1) *
          ((m + 1) * (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1))
        = (Nat.choose (6 * m + 6) (m + 1) * (5 * m + 5)) *
            ((m + 1) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by ring
      _ = (6 * m + 6) * (Nat.choose (6 * m + 5) (m + 1) * (5 * m + 4)) *
            ((m + 1) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by rw [l5]; ring
      _ = (6 * m + 6) * (6 * m + 5) * (Nat.choose (6 * m + 4) (m + 1) * (5 * m + 3)) *
            ((m + 1) * (5 * m + 2) * (5 * m + 1)) := by rw [l4]; ring
      _ = (6 * m + 6) * (6 * m + 5) * (6 * m + 4) *
            (Nat.choose (6 * m + 3) (m + 1) * (5 * m + 2)) *
            ((m + 1) * (5 * m + 1)) := by rw [l3]; ring
      _ = (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) *
            (Nat.choose (6 * m + 2) (m + 1) * (5 * m + 1)) * (m + 1) := by rw [l2]; ring
      _ = (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) *
            (Nat.choose (6 * m + 1) (m + 1) * (m + 1)) := by rw [l1]; ring
      _ = Nat.choose (6 * m) m *
            ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) *
              (6 * m + 1)) := by rw [← s0]; ring
  set N := (2 * m + 2) * (2 * m + 1) *
    ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1))
  set D := (m + 1) * (m + 1) *
    ((m + 1) * (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1))
  have hNpos : 0 < N := by positivity
  have hDpos : 0 < D := by positivity
  have hpoly : 27 * (2 * m + 1) *
        ((6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)) ^ 2 +
      (216000 + 6809760 * m + 89179968 * m ^ 2 + 648032816 * m ^ 3 + 2919461280 * m ^ 4 +
       8577576400 * m ^ 5 + 16736883264 * m ^ 6 + 21520138368 * m ^ 7 + 17530863360 * m ^ 8 +
       8214376960 * m ^ 9 + 1702345728 * m ^ 10 + 11626496 * m ^ 11) =
      20 * (m + 1) *
        ((8 * m + 7) * (8 * m + 6) * (8 * m + 5) * (8 * m + 3) * (8 * m + 2) * (8 * m + 1)) *
        ((5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by ring
  have hpoly_le : 27 * (2 * m + 1) *
        ((6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)) ^ 2 ≤
      20 * (m + 1) *
        ((8 * m + 7) * (8 * m + 6) * (8 * m + 5) * (8 * m + 3) * (8 * m + 2) * (8 * m + 1)) *
        ((5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by
    rw [← hpoly]; exact Nat.le_add_right _ _
  have hc_factor : 3 * N * N ≤
      2 * ((8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) *
        (8 * m + 4) * (8 * m + 3) * (8 * m + 2) * (8 * m + 1)) * D := by
    set L_cmn := 16 * (m + 1) ^ 4 * (2 * m + 1) * (m + 1) * (6 * m + 6) *
      (2 * m + 2) * 1 -- regroup cleanly
    calc 3 * N * N
        = 16 * (m + 1) ^ 4 * (2 * m + 1) *
            (27 * (2 * m + 1) *
              ((6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)) ^ 2) := by
            dsimp only [N]; ring
      _ ≤ 16 * (m + 1) ^ 4 * (2 * m + 1) *
            (20 * (m + 1) *
              ((8 * m + 7) * (8 * m + 6) * (8 * m + 5) * (8 * m + 3) *
                (8 * m + 2) * (8 * m + 1)) *
              ((5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1))) :=
            Nat.mul_le_mul_left _ hpoly_le
      _ = 2 * ((8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) *
            (8 * m + 4) * (8 * m + 3) * (8 * m + 2) * (8 * m + 1)) * D := by
            dsimp only [D]; ring
  have hmul : N * D * (3 * Nat.choose (8 * m) (2 * m) * gvTerm (m + 1) (m + 1)) ≤
      N * D * (2 * Nat.choose (8 * (m + 1)) (2 * (m + 1)) * gvTerm m m) := by
    have h8_eq : 8 * (m + 1) = 8 * m + 8 := by ring
    have h2_eq : 2 * (m + 1) = 2 * m + 2 := by ring
    have h6_eq : 6 * (m + 1) - (m + 1) = 5 * m + 5 := by omega
    have h22_eq : 2 * (m + 1) - (m + 1) = m + 1 := by omega
    have lhs_rw : N * D * (3 * Nat.choose (8 * m) (2 * m) * gvTerm (m + 1) (m + 1)) =
        (Nat.choose (8 * m) (2 * m) * gvTerm m m) * (3 * N * N) := by
      unfold gvTerm; rw [h22_eq, show 6 * (m + 1) = 6 * m + 6 by ring, show 2 * m - m = m by omega]
      calc N * D * (3 * Nat.choose (8 * m) (2 * m) *
              (Nat.choose (2 * m + 2) (m + 1) * Nat.choose (6 * m + 6) (m + 1)))
          = 3 * Nat.choose (8 * m) (2 * m) * N *
              ((Nat.choose (2 * m + 2) (m + 1) * ((m + 1) * (m + 1))) *
               (Nat.choose (6 * m + 6) (m + 1) *
                 ((m + 1) * (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) *
                   (5 * m + 1)))) := by
              dsimp only [D]; ring
        _ = 3 * Nat.choose (8 * m) (2 * m) * N *
              ((Nat.choose (2 * m) m * ((2 * m + 2) * (2 * m + 1))) *
               (Nat.choose (6 * m) m *
                 ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) *
                   (6 * m + 1)))) := by rw [h2, h6]
        _ = (Nat.choose (8 * m) (2 * m) *
              (Nat.choose (2 * m) m * Nat.choose (6 * m) m)) * (3 * N * N) := by
              dsimp only [N]; ring
    have rhs_rw : N * D * (2 * Nat.choose (8 * (m + 1)) (2 * (m + 1)) * gvTerm m m) =
        (Nat.choose (8 * m) (2 * m) * gvTerm m m) *
          (2 * ((8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) *
            (8 * m + 4) * (8 * m + 3) * (8 * m + 2) * (8 * m + 1)) * D) := by
      rw [h8_eq, h2_eq]
      calc N * D * (2 * Nat.choose (8 * m + 8) (2 * m + 2) * gvTerm m m)
          = 2 * (Nat.choose (8 * m + 8) (2 * m + 2) * N) * gvTerm m m * D := by ring
        _ = (Nat.choose (8 * m) (2 * m) * gvTerm m m) *
              (2 * ((8 * m + 8) * (8 * m + 7) * (8 * m + 6) * (8 * m + 5) *
                (8 * m + 4) * (8 * m + 3) * (8 * m + 2) * (8 * m + 1)) * D) := by
              rw [h8]; ring
    rw [lhs_rw, rhs_rw]
    exact Nat.mul_le_mul_left _ hc_factor
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hNpos hDpos)

private theorem gv_choose_ge_gvTerm (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (m / 2) * gvTerm m m ≤ Nat.choose (8 * m) (2 * m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
      · decide
      · decide
      · have hm2 : 1 ≤ m - 2 := by omega
        have hih := ih (m - 2) (by omega) hm2
        set k := m - 2
        have hmeq : m = k + 2 := by omega
        rw [hmeq]
        have r1 := gv_step_ratio k
        have r2 := gv_step_ratio (k + 1)
        have htm1_pos : 0 < gvTerm (k + 1) (k + 1) := by
          unfold gvTerm
          exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
        have htot1_pos : 0 < Nat.choose (8 * (k + 1)) (2 * (k + 1)) :=
          Nat.choose_pos (by omega)
        have h9_4 : 9 * Nat.choose (8 * k) (2 * k) * gvTerm (k + 2) (k + 2) ≤
            4 * Nat.choose (8 * (k + 2)) (2 * (k + 2)) * gvTerm k k := by
          have hmul : (Nat.choose (8 * (k + 1)) (2 * (k + 1)) * gvTerm (k + 1) (k + 1)) *
                (9 * Nat.choose (8 * k) (2 * k) * gvTerm (k + 2) (k + 2)) ≤
              (Nat.choose (8 * (k + 1)) (2 * (k + 1)) * gvTerm (k + 1) (k + 1)) *
                (4 * Nat.choose (8 * (k + 2)) (2 * (k + 2)) * gvTerm k k) := by
            calc (Nat.choose (8 * (k + 1)) (2 * (k + 1)) * gvTerm (k + 1) (k + 1)) *
                  (9 * Nat.choose (8 * k) (2 * k) * gvTerm (k + 2) (k + 2))
                = (3 * Nat.choose (8 * k) (2 * k) * gvTerm (k + 1) (k + 1)) *
                    (3 * Nat.choose (8 * (k + 1)) (2 * (k + 1)) * gvTerm (k + 2) (k + 2)) := by
                    ring
              _ ≤ (2 * Nat.choose (8 * (k + 1)) (2 * (k + 1)) * gvTerm k k) *
                    (2 * Nat.choose (8 * (k + 2)) (2 * (k + 2)) * gvTerm (k + 1) (k + 1)) :=
                    Nat.mul_le_mul r1 r2
              _ = (Nat.choose (8 * (k + 1)) (2 * (k + 1)) * gvTerm (k + 1) (k + 1)) *
                    (4 * Nat.choose (8 * (k + 2)) (2 * (k + 2)) * gvTerm k k) := by ring
          exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos htot1_pos htm1_pos)
        have htm_pos : 0 < gvTerm k k := by
          unfold gvTerm; exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
        have hpow_eq : 2 ^ ((k + 2) / 2) = 2 * 2 ^ (k / 2) := by
          rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ']
        rw [hpow_eq]
        have hmul_fin : 4 * gvTerm k k * (2 * 2 ^ (k / 2) * gvTerm (k + 2) (k + 2)) ≤
            4 * gvTerm k k * Nat.choose (8 * (k + 2)) (2 * (k + 2)) := by
          calc 4 * gvTerm k k * (2 * 2 ^ (k / 2) * gvTerm (k + 2) (k + 2))
              = 8 * (2 ^ (k / 2) * gvTerm k k) * gvTerm (k + 2) (k + 2) := by ring
            _ ≤ 9 * Nat.choose (8 * k) (2 * k) * gvTerm (k + 2) (k + 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hih)
            _ ≤ 4 * Nat.choose (8 * (k + 2)) (2 * (k + 2)) * gvTerm k k := h9_4
            _ = 4 * gvTerm k k * Nat.choose (8 * (k + 2)) (2 * (k + 2)) := by ring
        exact Nat.le_of_mul_le_mul_left hmul_fin (Nat.mul_pos (by decide) htm_pos)

/-- **Inline Constant-Weight Gilbert–Varshamov Lower Bound (`[F-PSW25-1]`):**
For every `m ≥ 1`, there exists a family `𝒮` of at least `2 ^ (m / 2 + 2)` subsets of
`Fin (8 * m)` such that each `S ∈ 𝒮` has size `2 * m` and all distinct pairs satisfy
`(S ∩ T).card ≤ m`. -/
theorem cw_gv_family_exists (m : ℕ) (hm : 1 ≤ m) :
    ∃ 𝒮 : Finset (Finset (Fin (8 * m))),
      2 ^ (m / 2 + 2) ≤ 𝒮.card ∧
      (∀ S ∈ 𝒮, S.card = 2 * m) ∧
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → (S ∩ T).card ≤ m) := by
  let U : Finset (Finset (Fin (8 * m))) := Finset.univ.powersetCard (2 * m)
  let badBall (S : Finset (Fin (8 * m))) : Finset (Finset (Fin (8 * m))) :=
    U.filter fun T => m + 1 ≤ (S ∩ T).card
  have hU_card : U.card = Nat.choose (8 * m) (2 * m) := by
    simp [U, Finset.card_powersetCard, Fintype.card_fin]
  have hbad_bound : ∀ S ∈ U, 4 * (badBall S).card ≤ gvTerm m m := by
    intro S hSU
    have hSc : S.card = 2 * m := (Finset.mem_powersetCard.mp hSU).2
    have hcomp_c : (Finset.univ \ S).card = 6 * m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
        hSc]
      omega
    have hun_bad : badBall S = (Finset.Icc (m + 1) (2 * m)).biUnion
        fun j => U.filter fun T => (S ∩ T).card = j := by
      ext T; simp only [badBall, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hTU, hge⟩
        have hle : (S ∩ T).card ≤ 2 * m :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq hSc
        exact ⟨(S ∩ T).card, ⟨hge, hle⟩, hTU, rfl⟩
      · rintro ⟨j, ⟨hj, _⟩, hTU, heq⟩; exact ⟨hTU, heq ▸ hj⟩
    have hcard_j : ∀ j ∈ Finset.Icc (m + 1) (2 * m),
        (U.filter fun T => (S ∩ T).card = j).card ≤ gvTerm m j := by
      intro j _
      let tgt := (S.powersetCard j) ×ˢ ((Finset.univ \ S).powersetCard (2 * m - j))
      let phi : Finset (Fin (8 * m)) → Finset (Fin (8 * m)) × Finset (Fin (8 * m)) :=
        fun T => (S ∩ T, T \ S)
      have hphi_inj : Set.InjOn phi ↑(U.filter fun T => (S ∩ T).card = j) := by
        intro T₁ _ T₂ _ heq
        have hA := congrArg Prod.fst heq
        have hB := congrArg Prod.snd heq
        dsimp only [phi] at hA hB
        ext x; by_cases hx : x ∈ S
        · have h := Finset.ext_iff.mp hA x; simp only [Finset.mem_inter, hx, true_and] at h; exact h
        · have h := Finset.ext_iff.mp hB x; simp only [Finset.mem_sdiff, hx, not_false_eq_true,
            and_true] at h; exact h
      have hphi_sub : (U.filter fun T => (S ∩ T).card = j).image phi ⊆ tgt := by
        intro p hp
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hp
        have hTU := (Finset.mem_filter.mp hT).1
        have hj_eq := (Finset.mem_filter.mp hT).2
        have hTc : T.card = 2 * m := (Finset.mem_powersetCard.mp hTU).2
        have hdisj : Disjoint (S ∩ T) (T \ S) := Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
        have hun : (S ∩ T) ∪ (T \ S) = T := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hx : x ∈ S; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨h, hx⟩
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hun, hTc, hj_eq] at hsum
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hj_eq⟩,
          Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            (Finset.mem_sdiff.mp hx).2⟩, by dsimp only [phi]; omega⟩⟩
      calc (U.filter fun T => (S ∩ T).card = j).card
          = ((U.filter fun T => (S ∩ T).card = j).image phi).card :=
              (Finset.card_image_of_injOn hphi_inj).symm
        _ ≤ tgt.card := Finset.card_le_card hphi_sub
        _ = gvTerm m j := by
              simp [tgt, Finset.card_product, Finset.card_powersetCard, hSc, hcomp_c, gvTerm]
    have hdisj_Icc : (Finset.Icc (m + 1) (2 * m) : Set ℕ).PairwiseDisjoint
        fun j => U.filter fun T => (S ∩ T).card = j := fun j₁ _ j₂ _ hne =>
      Finset.disjoint_left.mpr fun T h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hbad_le : (badBall S).card ≤ ∑ j ∈ Finset.Icc (m + 1) (2 * m), gvTerm m j := by
      rw [hun_bad, Finset.card_biUnion hdisj_Icc]
      exact Finset.sum_le_sum hcard_j
    exact le_trans (Nat.mul_le_mul_left 4 hbad_le) (gvTerm_tail_sum_le m hm)
  have hbuild : ∀ k : ℕ, k ≤ 2 ^ (m / 2 + 2) →
      ∃ F : Finset (Finset (Fin (8 * m))), F.card = k ∧ F ⊆ U ∧
        ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ m := by
    intro k hk
    induction k with
    | zero => exact ⟨∅, rfl, Finset.empty_subset _, fun _ h => by cases h⟩
    | succ k ih =>
        obtain ⟨F, hFc, hFU, hFind⟩ := ih (by omega)
        have htm_pos : 0 < gvTerm m m := by
          unfold gvTerm; exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
        have hbi_lt : (F.biUnion badBall).card < U.card := by
          have h4bi : 4 * (F.biUnion badBall).card ≤ F.card * gvTerm m m := by
            calc 4 * (F.biUnion badBall).card
                ≤ 4 * ∑ S ∈ F, (badBall S).card :=
                  Nat.mul_le_mul_left 4 Finset.card_biUnion_le
              _ = ∑ S ∈ F, 4 * (badBall S).card := Finset.mul_sum _ _ _
              _ ≤ ∑ _S ∈ F, gvTerm m m := Finset.sum_le_sum fun S hSF => hbad_bound S (hFU hSF)
              _ = F.card * gvTerm m m := by simp [smul_eq_mul]
          have hlt4 : F.card * gvTerm m m < 4 * U.card := by
            have hlt_pow : F.card < 2 ^ (m / 2 + 2) := by omega
            calc F.card * gvTerm m m
                < 2 ^ (m / 2 + 2) * gvTerm m m := Nat.mul_lt_mul_of_pos_right hlt_pow htm_pos
              _ = 4 * (2 ^ (m / 2) * gvTerm m m) := by rw [pow_add]; ring
              _ ≤ 4 * U.card := Nat.mul_le_mul_left 4 (hU_card ▸ gv_choose_ge_gvTerm m hm)
          omega
        have hne : (U \ F.biUnion badBall).Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          have hc := Finset.card_le_card hem; omega
        obtain ⟨T, hTm⟩ := hne
        have hTU := (Finset.mem_sdiff.mp hTm).1
        have hTnB := (Finset.mem_sdiff.mp hTm).2
        have hTnF : T ∉ F := fun hTF => by
          apply hTnB
          refine Finset.mem_biUnion.mpr ⟨T, hTF, Finset.mem_filter.mpr ⟨hTU, ?_⟩⟩
          rw [Finset.inter_self, (Finset.mem_powersetCard.mp hTU).2]; omega
        refine ⟨insert T F, by rw [Finset.card_insert_of_notMem hTnF, hFc],
          Finset.insert_subset_iff.mpr ⟨hTU, hFU⟩, fun S hS T' hT' hne' => ?_⟩
        rw [Finset.mem_insert] at hS hT'
        rcases hS with rfl | hSF <;> rcases hT' with rfl | hT'F
        · exact absurd rfl hne'
        · have hnot : S ∉ badBall T' := fun hb => hTnB (Finset.mem_biUnion.mpr ⟨T', hT'F, hb⟩)
          simp only [badBall, Finset.mem_filter, not_and, not_le] at hnot
          rw [Finset.inter_comm]; exact Nat.lt_succ_iff.mp (hnot hTU)
        · have hnot : T' ∉ badBall S := fun hb => hTnB (Finset.mem_biUnion.mpr ⟨S, hSF, hb⟩)
          simp only [badBall, Finset.mem_filter, not_and, not_le] at hnot
          exact Nat.lt_succ_iff.mp (hnot hTU)
        · exact hFind S hSF T' hT'F hne'
  obtain ⟨𝒮, h𝒮c, h𝒮U, h𝒮int⟩ := hbuild (2 ^ (m / 2 + 2)) (le_refl _)
  exact ⟨𝒮, h𝒮c.symm.le, fun S hS => (Finset.mem_powersetCard.mp (h𝒮U hS)).2, h𝒮int⟩

/-! ## Section 3: Repaired `k = 4` Power-of-2 Full RS Graph, `Lemma 4`, & `Theorem 2` -/

/-- **Repaired Lemma 3 (`[F-PSW25-1]` `k = 4` Power-of-2 Full RS Graph):**
For every `r ≥ 3` (`ℓ = 2^r`, `m = ℓ / 8 = 2^{r-3} ≥ 1`), there exists a
`(4, 2 ^ (m / 2 + 2))`-full Ruzsa–Szemerédi graph on `2 * ℓ ^ ℓ = 2 ^ (1 + r * ℓ)` vertices
(identified with two copies of `Fin ℓ → Fin ℓ`). -/
theorem lemma3_pow2_fullRS (r : ℕ) (hr : 3 ≤ r) :
    let ℓ := 2 ^ r
    let m := ℓ / 8
    ∃ (t : ℕ) (_ : 2 ^ (m / 2 + 2) ≤ t)
      (_ : Nonempty (FullRSBipartite (Fin ℓ → Fin ℓ) (Fin ℓ → Fin ℓ) 4 t)),
      Fintype.card (Fin ℓ → Fin ℓ) + Fintype.card (Fin ℓ → Fin ℓ) = 2 ^ (1 + r * ℓ) := by
  intro ℓ m
  have hℓ_eq : ℓ = 8 * m := by
    have hpow : 2 ^ r = 8 * 2 ^ (r - 3) := by
      have hr3 : r = 3 + (r - 3) := by omega
      conv_lhs => rw [hr3, pow_add]
      ring
    dsimp only [ℓ, m]; omega
  have hm_pos : 1 ≤ m := by
    have : 8 ≤ ℓ := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hr)
    omega
  have hℓ_pos : 0 < ℓ := by omega
  obtain ⟨𝒮, h𝒮c, h𝒮sz, h𝒮int⟩ := cw_gv_family_exists m hm_pos
  let fCast : Fin (8 * m) ↪ Fin ℓ := ⟨Fin.cast hℓ_eq.symm, Fin.cast_injective _⟩
  let S_cast (S : Finset (Fin (8 * m))) : Finset (Fin ℓ) := S.map fCast
  let 𝒮' : Finset (Finset (Fin ℓ)) := 𝒮.image S_cast
  have hS_cast_inj : Function.Injective S_cast := fun S₁ S₂ h => by
    ext j; have hmem := Finset.ext_iff.mp h (fCast j)
    simpa [S_cast] using hmem
  have h𝒮'_card : 𝒮'.card = 𝒮.card := Finset.card_image_of_injective 𝒮 hS_cast_inj
  have h𝒮'_sz : ∀ S ∈ 𝒮', S.card = 2 * m := fun S hS => by
    obtain ⟨S0, hS0, rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.card_map]; exact h𝒮sz S0 hS0
  have h𝒮'_int : ∀ S ∈ 𝒮', ∀ T ∈ 𝒮', S ≠ T → (S ∩ T).card ≤ m := fun S hS T hT hne => by
    obtain ⟨S0, hS0, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨T0, hT0, rfl⟩ := Finset.mem_image.mp hT
    have h0ne : S0 ≠ T0 := fun h => hne (h ▸ rfl)
    have hinter : (S_cast S0 ∩ S_cast T0).card ≤ (S0 ∩ T0).card := by
      let to0 : Fin ℓ → Fin (8 * m) := Fin.cast hℓ_eq
      have hsub : (S_cast S0 ∩ S_cast T0).image to0 ⊆ S0 ∩ T0 := fun j hj => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
        simp only [S_cast, Finset.mem_map] at h1 h2
        obtain ⟨a, ha, rfl⟩ := h1
        obtain ⟨b, hb, hbe⟩ := h2
        have hba : b = a := Fin.ext (by simpa [fCast] using congrArg Fin.val hbe)
        exact Finset.mem_inter.mpr ⟨by simpa [to0, fCast] using ha,
          by subst hba; simpa [to0, fCast] using hb⟩
      have hinj : Function.Injective to0 := Fin.cast_injective _
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card hsub
    exact le_trans hinter (h𝒮int S0 hS0 T0 hT0 h0ne)
  let t := 𝒮'.card
  let eIdx : Fin t ≃ 𝒮' := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒮')).symm
  let fam (i : Fin t) : Finset (Fin ℓ) := (eIdx i).1
  have hfam_inj : Function.Injective fam := fun i j hij => eIdx.injective (Subtype.ext hij)
  have hfam_mem : ∀ i, fam i ∈ 𝒮' := fun i => (eIdx i).2
  let V := Fin ℓ → Fin ℓ
  let step (T : Finset (Fin ℓ)) (x : V) : V := fun i =>
    ⟨((x i).val + if i ∈ T then 1 else 0) % ℓ, Nat.mod_lt _ hℓ_pos⟩
  have hstep_inj : ∀ T, Function.Injective (step T) := fun T x y h => funext fun i => by
    have hi := congrArg Fin.val (congrFun h i)
    dsimp only [step] at hi
    by_cases hT : i ∈ T
    · simp only [hT, ↓reduceIte] at hi
      have hx := (x i).isLt; have hy := (y i).isLt
      have hxy : (x i).val = (y i).val := by
        by_cases hxm : (x i).val + 1 < ℓ <;> by_cases hym : (y i).val + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hym] at hi; omega
        · rw [Nat.mod_eq_of_lt hxm, show (y i).val + 1 = ℓ by omega, Nat.mod_self] at hi; omega
        · rw [Nat.mod_eq_of_lt hym, show (x i).val + 1 = ℓ by omega, Nat.mod_self] at hi; omega
        · omega
      exact Fin.ext hxy
    · simp only [hT, ↓reduceIte, add_zero, Nat.mod_eq_of_lt (x i).isLt,
        Nat.mod_eq_of_lt (y i).isLt] at hi
      exact Fin.ext hi
  have hstep_surj : ∀ T, Function.Surjective (step T) :=
    fun T => Finite.surjective_of_injective (hstep_inj T)
  let M_of (i : Fin t) : Finset (V × V) := Finset.univ.image fun x : V => (x, step (fam i) x)
  have hM_mem : ∀ i u v, (u, v) ∈ M_of i ↔ v = step (fam i) u := fun i u v => by
    simp only [M_of, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨x, hx, hv⟩ => hx ▸ hv.symm, fun h => ⟨u, rfl, h.symm⟩⟩
  let sumS (S : Finset (Fin ℓ)) (x : V) : ℕ := ∑ k ∈ S, (x k).val
  have hsumS_step : ∀ S T : Finset (Fin ℓ), ∀ x : V,
      ∃ w : ℕ, sumS S (step T x) + w * ℓ = sumS S x + (S ∩ T).card := fun S T x => by
    let wrap := (S.filter fun k => k ∈ T ∧ (x k).val + 1 = ℓ).card
    refine ⟨wrap, ?_⟩
    have hsplit : ∀ k ∈ S, (step T x k).val +
        (if k ∈ T ∧ (x k).val + 1 = ℓ then ℓ else 0) =
        (x k).val + (if k ∈ T then 1 else 0) := fun k _ => by
      dsimp only [step]
      by_cases hkT : k ∈ T
      · by_cases hwrap : (x k).val + 1 = ℓ
        · simp [hkT, hwrap]
        · have hlt : (x k).val + 1 < ℓ := lt_of_le_of_ne (x k).isLt hwrap
          simp [hkT, hwrap, Nat.mod_eq_of_lt hlt]
      · simp [hkT, Nat.mod_eq_of_lt (x k).isLt]
    have hsum := Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hwrap_sum : ∑ k ∈ S, (if k ∈ T ∧ (x k).val + 1 = ℓ then ℓ else 0) = wrap * ℓ := by
      have hf : ∀ k ∈ S, (if k ∈ T ∧ (x k).val + 1 = ℓ then ℓ else 0) =
          (if k ∈ T ∧ (x k).val + 1 = ℓ then 1 else 0) * ℓ := fun k _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hf, ← Finset.sum_mul, ← Finset.card_filter]
    have hinter_sum : ∑ k ∈ S, (if k ∈ T then 1 else 0) = (S ∩ T).card := by
      rw [← Finset.card_filter]; congr 1
    rw [hwrap_sum, hinter_sum] at hsum
    exact hsum
  let colorFn (i : Fin t) : V ⊕ V → Fin 4 := fun z => match z with
    | Sum.inl x => ⟨(sumS (fam i) x / m) % 4, Nat.mod_lt _ (by decide)⟩
    | Sum.inr y => ⟨(sumS (fam i) y / m + 2) % 4, Nat.mod_lt _ (by decide)⟩
  have hdiv_step : ∀ (i j : Fin t) (x : V),
      ∃ q_next, (sumS (fam i) (step (fam j) x) / m) % 4 = q_next % 4 ∧
        q_next = (sumS (fam i) x + (fam i ∩ fam j).card) / m := fun i j x => by
    obtain ⟨w, hw⟩ := hsumS_step (fam i) (fam j) x
    have hmod8 : sumS (fam i) (step (fam j) x) / m + 8 * w =
        (sumS (fam i) x + (fam i ∩ fam j).card) / m := by
      rw [← hw, show w * ℓ = m * (8 * w) by rw [hℓ_eq]; ring]
      rw [Nat.add_mul_div_left _ _ hm_pos]
    refine ⟨(sumS (fam i) x + (fam i ∩ fam j).card) / m, ?_, rfl⟩
    rw [← hmod8, show 8 * w = 4 * (2 * w) by ring, Nat.add_mul_mod_self_left]
  let G : FullRSBipartite V V 4 t := {
    M := M_of
    isMatching := fun i e₁ h1 e₂ h2 hne => by
      rw [hM_mem] at h1 h2
      refine ⟨fun heq => hne (Prod.ext heq (h1.trans (heq ▸ h2).symm)),
        fun heq => hne (Prod.ext (hstep_inj (fam i) (h1.symm.trans (heq ▸ h2))) heq)⟩
    perfect_left := fun i u => ⟨step (fam i) u, (hM_mem i u _).mpr rfl⟩
    perfect_right := fun i v => by
      obtain ⟨u, rfl⟩ := hstep_surj (fam i) v
      exact ⟨u, (hM_mem i u _).mpr rfl⟩
    disjoint_edges := fun i j hij => by
      refine Finset.disjoint_left.mpr ?_
      intro e h1 h2
      rcases e with ⟨u, v⟩
      rw [hM_mem] at h1 h2
      have hst : step (fam i) u = step (fam j) u := h1.symm.trans h2
      have heq_fam : fam i = fam j := by
        ext k; have hk := congrArg Fin.val (congrFun hst k)
        dsimp only [step] at hk
        have hlt_u : (u k).val < ℓ := (u k).isLt
        have h2le : 2 < ℓ := by omega
        by_cases hi : k ∈ fam i <;> by_cases hj : k ∈ fam j
        · exact ⟨fun _ => hj, fun _ => hi⟩
        · simp only [hi, ↓reduceIte, hj, add_zero, Nat.mod_eq_of_lt hlt_u] at hk
          by_cases hwrap : (u k).val + 1 < ℓ
          · rw [Nat.mod_eq_of_lt hwrap] at hk; omega
          · rw [show (u k).val + 1 = ℓ by omega, Nat.mod_self] at hk; omega
        · simp only [hi, ↓reduceIte, hj, add_zero, Nat.mod_eq_of_lt hlt_u] at hk
          by_cases hwrap : (u k).val + 1 < ℓ
          · rw [Nat.mod_eq_of_lt hwrap] at hk; omega
          · rw [show (u k).val + 1 = ℓ by omega, Nat.mod_self] at hk; omega
        · exact ⟨fun h => absurd h hi, fun h => absurd h hj⟩
      exact hij (hfam_inj heq_fam)
    color := colorFn
    color_edge_eq := fun i u v huv => by
      rw [hM_mem] at huv; subst huv
      obtain ⟨qn, hmod, hqn⟩ := hdiv_step i i u
      have hcard : (fam i ∩ fam i).card = 2 * m := by
        rw [Finset.inter_self]; exact h𝒮'_sz _ (hfam_mem i)
      have hqn_eq : qn = sumS (fam i) u / m + 2 := by
        rw [hqn, hcard, show sumS (fam i) u + 2 * m = sumS (fam i) u + m * 2 by ring,
          Nat.add_mul_div_left _ _ hm_pos]
      apply Fin.ext; dsimp only [colorFn]
      rw [Nat.add_mod, hmod, ← Nat.add_mod, hqn_eq,
        show (sumS (fam i) u / m + 2 + 2) = sumS (fam i) u / m + 4 * 1 by ring,
        Nat.add_mul_mod_self_left]
    color_induced := fun i j u v huv hceq => by
      rw [hM_mem] at huv; subst huv
      by_contra hne
      obtain ⟨qn, hmod, hqn⟩ := hdiv_step i j u
      have hint_le : (fam i ∩ fam j).card ≤ m :=
        h𝒮'_int _ (hfam_mem i) _ (hfam_mem j) (fun h => hne (hfam_inj h))
      have hmod_le : qn = sumS (fam i) u / m ∨ qn = sumS (fam i) u / m + 1 := by
        have hdm : sumS (fam i) u = (sumS (fam i) u / m) * m + sumS (fam i) u % m := by
          rw [Nat.mul_comm _ m]; exact (Nat.div_add_mod _ _).symm
        have hrem : sumS (fam i) u % m < m := Nat.mod_lt _ hm_pos
        rw [hqn]
        have hl : (sumS (fam i) u / m) * m ≤ sumS (fam i) u + (fam i ∩ fam j).card := by omega
        have hu : sumS (fam i) u + (fam i ∩ fam j).card <
            (sumS (fam i) u / m + 2) * m := by nlinarith
        have hq_lo := (Nat.le_div_iff_mul_le hm_pos).mpr hl
        have hq_hi := (Nat.div_lt_iff_lt_mul hm_pos).mpr hu
        omega
      have hval := congrArg Fin.val hceq
      dsimp only [colorFn] at hval
      rw [Nat.add_mod, hmod, ← Nat.add_mod] at hval
      have hm4 : sumS (fam i) u / m % 4 < 4 := Nat.mod_lt _ (by decide)
      rcases hmod_le with hq | hq <;> rw [hq] at hval <;> omega }
  have hcard_V : Fintype.card V + Fintype.card V = 2 ^ (1 + r * ℓ) := by
    have hV : Fintype.card V = 2 ^ (r * ℓ) := by
      simp only [V, Fintype.card_fun, Fintype.card_fin]
      rw [show ℓ = 2 ^ r from rfl, ← pow_mul]
    rw [hV, pow_add, pow_one]; ring
  exact ⟨t, by dsimp only [t]; rw [h𝒮'_card]; exact h𝒮c, ⟨G⟩, hcard_V⟩

/-- **Lemma 4 (`fullRS → CC_{3,s}(EQ_n)`):**
Any `(k, t)`-full Ruzsa–Szemerédi graph on `2^c` vertices with `2^n ≤ t` and `k ≤ 2^s` compiles
into a 3-round, `s`-clean, `c`-catalytic protocol computing `EQ_n`. -/
theorem lemma4_fullRS_to_catProtocol {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {k t c n s : ℕ}
    (G : FullRSBipartite L R k t)
    (hV : Fintype.card L + Fintype.card R = 2 ^ c)
    (hn : 2 ^ n ≤ t) (hk : k ≤ 2 ^ s) :
    HasCatProtocol (eqFn n) 3 s c := by
  classical
  let eV : BitStr c ≃ L ⊕ R :=
    Fintype.equivOfCardEq (by simp only [card_bitStr, Fintype.card_sum, hV])
  let eN : BitStr n ≃ Fin (2 ^ n) :=
    Fintype.equivOfCardEq ((card_bitStr n).trans (Fintype.card_fin _).symm)
  let σ : BitStr n → Fin t := fun x => Fin.castLE hn (eN x)
  have hσ_inj : Function.Injective σ := fun x₁ x₂ h =>
    eN.injective (Fin.castLE_injective hn h)
  let eS : BitStr s ≃ Fin (2 ^ s) :=
    Fintype.equivOfCardEq ((card_bitStr s).trans (Fintype.card_fin _).symm)
  let μ : Fin k → BitStr s := fun w => eS.symm (Fin.castLE hk w)
  have hμ_inj : Function.Injective μ := fun w₁ w₂ h =>
    Fin.castLE_injective hk (eS.symm.injective h)
  let matchStep (i : Fin t) (z : L ⊕ R) : L ⊕ R := match z with
    | Sum.inl u => Sum.inr (Classical.choose (G.perfect_left i u))
    | Sum.inr v => Sum.inl (Classical.choose (G.perfect_right i v))
  have hmatch_edge : ∀ i z, match z with
      | Sum.inl u => ∃ v, matchStep i z = Sum.inr v ∧ (u, v) ∈ G.M i
      | Sum.inr v => ∃ u, matchStep i z = Sum.inl u ∧ (u, v) ∈ G.M i := fun i z => by
    cases z with
    | inl u => exact ⟨_, rfl, Classical.choose_spec (G.perfect_left i u)⟩
    | inr v => exact ⟨_, rfl, Classical.choose_spec (G.perfect_right i v)⟩
  have hmatch_invol : ∀ i z, matchStep i (matchStep i z) = z := fun i z => by
    cases z with
    | inl u =>
        let v := Classical.choose (G.perfect_left i u)
        have hv : (u, v) ∈ G.M i := Classical.choose_spec (G.perfect_left i u)
        let u' := Classical.choose (G.perfect_right i v)
        have hu' : (u', v) ∈ G.M i := Classical.choose_spec (G.perfect_right i v)
        have hu_eq : u' = u := by
          obtain ⟨u0, _, huniq⟩ := G.unique_match_right i v
          exact (huniq u' hu').trans (huniq u hv).symm
        change Sum.inl u' = Sum.inl u; rw [hu_eq]
    | inr v =>
        let u := Classical.choose (G.perfect_right i v)
        have hu : (u, v) ∈ G.M i := Classical.choose_spec (G.perfect_right i v)
        let v' := Classical.choose (G.perfect_left i u)
        have hv' : (u, v') ∈ G.M i := Classical.choose_spec (G.perfect_left i u)
        have hv_eq : v' = v := by
          obtain ⟨v0, _, huniq⟩ := G.unique_match_left i u
          exact (huniq v' hv').trans (huniq v hu).symm
        change Sum.inr v' = Sum.inr v; rw [hv_eq]
  let P : CatProtocol (BitStr n) (BitStr n) 3 s c := {
    aliceStep := fun _ x ⟨τ, ω⟩ => (eV.symm (matchStep (σ x) (eV τ)), ω)
    bobStep := fun _ y ⟨τ, _⟩ => (τ, μ (G.color (σ y) (eV τ)))
    aliceOut := fun _ _ => false
    bobOut := fun y ⟨τ, ω⟩ => decide (ω = μ (G.color (σ y) (eV τ))) }
  have hrun_three : ∀ x y τ, P.runRounds x y τ =
      P.aliceStep 2 x (P.bobStep 1 y (P.aliceStep 0 x (τ, fun _ => false))) := fun x y τ => by
    simp [CatProtocol.runRounds, List.finRange_succ, List.finRange_zero, CatProtocol.runStep]
  refine ⟨P, fun x y τ => ?_⟩
  rw [hrun_three x y τ]
  have hreset : P.aliceStep 2 x (P.bobStep 1 y (P.aliceStep 0 x (τ, fun _ => false))) =
      (τ, μ (G.color (σ y) (matchStep (σ x) (eV τ)))) := by
    dsimp only [P]
    simp only [Equiv.apply_symm_apply, hmatch_invol]
    congr 1; exact eV.symm_apply_apply τ
  refine ⟨by rw [hreset], ?_⟩
  simp only [CatProtocol.eval, hrun_three x y τ, hreset]
  dsimp only [P, eqFn]
  have hmod : ¬ (3 % 2 = 0) := by decide
  simp only [hmod, ↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro heq
    have hce : G.color (σ y) (matchStep (σ x) (eV τ)) = G.color (σ y) (eV τ) := hμ_inj heq
    cases hz : eV τ with
    | inl u =>
        obtain ⟨v, hmv, huv⟩ := hmatch_edge (σ x) (Sum.inl u)
        rw [hz, hmv] at hce
        exact hσ_inj (G.color_induced (σ y) (σ x) u v huv hce.symm).symm
    | inr v =>
        obtain ⟨u, hmu, huv⟩ := hmatch_edge (σ x) (Sum.inr v)
        rw [hz, hmu] at hce
        exact hσ_inj (G.color_induced (σ y) (σ x) u v huv hce).symm
  · intro hxy; subst hxy; congr 1
    cases hz : eV τ with
    | inl u =>
        obtain ⟨v, hmv, huv⟩ := hmatch_edge (σ x) (Sum.inl u)
        rw [hmv]; exact (G.color_edge_eq (σ x) u v huv).symm
    | inr v =>
        obtain ⟨u, hmu, huv⟩ := hmatch_edge (σ x) (Sum.inr v)
        rw [hmu]; exact G.color_edge_eq (σ x) u v huv

/-- **Theorem 2 (`CC_{3,2}(EQ_n) = O(n log n)`):**
For every `n : ℕ`, `EQ_n` admits a 3-round, 2-clean catalytic protocol using at most
`1 + 32 * (n + 1) * (Nat.clog 2 (n + 1) + 4)` catalytic bits (unconditionally). -/
theorem thm2_eq_3round_2clean_upper_bound (n : ℕ) :
    ∃ c : ℕ, c ≤ 1 + 32 * (n + 1) * (Nat.clog 2 (n + 1) + 4) ∧
      HasCatProtocol (eqFn n) 3 2 c := by
  let r := Nat.clog 2 (16 * (n + 1))
  have hr_ge : 4 ≤ r := by
    have h16 : 2 ^ 4 ≤ 16 * (n + 1) := by omega
    have hpow : 16 * (n + 1) ≤ 2 ^ r := Nat.le_pow_clog (by decide) _
    by_contra hlt
    have hlt4 : r ≤ 3 := by omega
    have h2 : 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hlt4
    omega
  have hr3 : 3 ≤ r := by omega
  let ℓ := 2 ^ r
  let m := ℓ / 8
  obtain ⟨t, ht_ge, ⟨G⟩, hcard_V⟩ := lemma3_pow2_fullRS r hr3
  have hm_ge : 2 * (n + 1) ≤ m := by
    have hpow : 16 * (n + 1) ≤ ℓ := Nat.le_pow_clog (by decide) _
    dsimp only [m]; omega
  have hn_le_t : 2 ^ n ≤ t := by
    have hn_le_m2 : n ≤ m / 2 + 2 := by omega
    exact le_trans (Nat.pow_le_pow_right (by decide) hn_le_m2) ht_ge
  have hprot : HasCatProtocol (eqFn n) 3 2 (1 + r * ℓ) :=
    lemma4_fullRS_to_catProtocol G hcard_V hn_le_t (by decide : 4 ≤ 2 ^ 2)
  have hℓ_lt : ℓ ≤ 32 * (n + 1) := by
    have hlt := two_pow_clog_lt_two_mul (by omega : 0 < 16 * (n + 1))
    dsimp only [ℓ, r]; omega
  have hr_le : r ≤ Nat.clog 2 (n + 1) + 4 := by
    apply Nat.clog_le_of_le_pow
    have h := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
    rw [pow_add]; calc 16 * (n + 1) ≤ 16 * 2 ^ Nat.clog 2 (n + 1) := Nat.mul_le_mul_left 16 h
      _ = 2 ^ Nat.clog 2 (n + 1) * 2 ^ 4 := by ring
  have hc_le : 1 + r * ℓ ≤ 1 + 32 * (n + 1) * (Nat.clog 2 (n + 1) + 4) := by
    have hmul : r * ℓ ≤ (Nat.clog 2 (n + 1) + 4) * (32 * (n + 1)) :=
      Nat.mul_le_mul hr_le hℓ_lt
    linarith
  exact ⟨1 + r * ℓ, hc_le, hprot⟩

/-- Explicit upper bound corollary on `ccCat (eqFn n) 3 2`. -/
theorem ccCat_eqFn_le (n : ℕ) :
    ccCat (eqFn n) 3 2 ≤ 1 + 32 * (n + 1) * (Nat.clog 2 (n + 1) + 4) := by
  obtain ⟨c, hc, hprot⟩ := thm2_eq_3round_2clean_upper_bound n
  exact le_trans (ccCat_le_of_has (eqFn n) 3 2 c hprot) hc

/-! ## Section 4: `[F-PSW25-4]` Refutation, Repaired `Lemma 5`, & Conditional Fox '11 Bridge -/

/-- **`[F-PSW25-4]` Primary-Text Refutation (Lemma 5 L926 `Ω(2^{c-s})` Claim):**
At `s = 1, n = 4, c = 6`, `|X| = 16, |L| = 64`, `2^{s} / (2^s + 1)` leaves at least
`⌈16 * 64 / 3⌉ = 342` good pairs partitioned into `16 * 2 = 32` matchings. Even `32` matchings
of uniform size `11` total `352 ≥ 342` edges, yet every matching has size `11 < 16 = 2^{c-2s}`
and `2 * 11 = 22 < 32 = 2^{c-s}`. -/
theorem lemma5_claim_2c_minus_s_refuted :
    ∃ (M : Fin 32 → ℕ),
      (∀ i, M i = 11) ∧
      2 ^ (4 + 6) ≤ (2 ^ 1 + 1) * ∑ i, M i ∧
      ∀ i, M i < 2 ^ (6 - 2 * 1) ∧ 2 * M i < 2 ^ (6 - 1) := by
  refine ⟨fun _ => 11, fun _ => rfl, by decide, fun _ => ?_⟩
  simp only; decide

/-- **Repaired `Lemma 5` (`[F-PSW25-4]` `Ω(2^{c-2s})`, `Ω(2^{n-s})`):**
From any 3-round, `s`-clean, `c`-catalytic protocol for `EQ_n` satisfying
`2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ c` and `2 * (2 ^ s + 1) ≤ 2 ^ n`, Markov averaging
produces a bipartite `(r, t)`-RS graph on `2^c + 2^{c + s * (2^s + 1)}` vertices with
`r = 2^c / (2^{s+1} * (2^s + 1))` and `t = 2^n / (2 * (2^s + 1))`. -/
theorem lemma5_repaired_catEq_to_rsGraph {n s c : ℕ}
    (hc : HasCatProtocol (eqFn n) 3 s c)
    (hc_guard : 2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ c)
    (hn_guard : 2 * (2 ^ s + 1) ≤ 2 ^ n) :
    let r := 2 ^ c / (2 ^ (s + 1) * (2 ^ s + 1))
    let t := 2 ^ n / (2 * (2 ^ s + 1))
    1 ≤ r ∧ 1 ≤ t ∧
      Nonempty (RSBipartite (BitStr c) (BitStr (c + s * (2 ^ s + 1))) r t) := by
  classical
  intro r t
  have hr_pos : 1 ≤ r := Nat.div_pos hc_guard
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.succ_pos _))
  have ht_pos : 1 ≤ t := Nat.div_pos hn_guard (Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos _))
  obtain ⟨Q, hbad⟩ := lemma6_sometimes_one_way hc
  let L := BitStr c
  let R := BitStr (c + s * (2 ^ s + 1))
  let Mfull (p : BitStr n × BitStr s) : Finset (L × R) :=
    (Finset.univ.filter fun τ : L =>
      ¬ Q.IsBad (eqFn n) p.1 τ ∧ Q.betaRem p.1 (Q.alpha p.1 τ) = p.2).image
      (fun τ => (τ, Q.alpha p.1 τ))
  have hMfull_match : ∀ p, IsBipMatching (Mfull p) := by
    intro p e₁ h1 e₂ h2 hne
    obtain ⟨τ₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨τ₂, _, rfl⟩ := Finset.mem_image.mp h2
    have hτne : τ₁ ≠ τ₂ := fun h => hne (by rw [h])
    exact ⟨hτne, fun h => hτne (Q.alpha_inj p.1 h)⟩
  have hMfull_disj : ∀ p₁ p₂, p₁ ≠ p₂ → Disjoint (Mfull p₁) (Mfull p₂) := by
    intro p₁ p₂ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨τ₁, hm₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨τ₂, hm₂, heq⟩ := Finset.mem_image.mp h2
    have hτ : τ₁ = τ₂ := (congrArg Prod.fst heq).symm
    have hγ : Q.alpha p₁.1 τ₁ = Q.alpha p₂.1 τ₂ := (congrArg Prod.snd heq).symm
    subst hτ
    have hnb1 := (Finset.mem_filter.mp hm₁).2.1
    have hω1 := (Finset.mem_filter.mp hm₁).2.2
    have hnb2 := (Finset.mem_filter.mp hm₂).2.1
    have hω2 := (Finset.mem_filter.mp hm₂).2.2
    by_cases hx : p₁.1 = p₂.1
    · have hp_x : p₁.1 = p₂.1 := hx
      rw [← hx] at hγ hω2
      rw [Q.alpha_inj p₁.1 hγ] at hω1
      exact hne (Prod.ext hp_x (hω1.symm.trans hω2))
    · have h1_eval : Q.betaOut p₂.1 τ₁ (Q.betaRem p₂.1 (Q.alpha p₁.1 τ₁)) = eqFn n p₁.1 p₂.1 := by
        by_contra hc1; exact hnb1 ⟨p₂.1, hc1⟩
      have h2_eval : Q.betaOut p₂.1 τ₁ (Q.betaRem p₂.1 (Q.alpha p₂.1 τ₁)) = eqFn n p₂.1 p₂.1 := by
        by_contra hc2; exact hnb2 ⟨p₂.1, hc2⟩
      rw [hγ] at h1_eval
      have heq01 := h1_eval.symm.trans h2_eval
      simp only [eqFn, decide_eq_false_iff_not.mpr hx] at heq01
      cases heq01
  have hMfull_ind : ∀ p₁ u v p₂, (∃ v', (u, v') ∈ Mfull p₁) → (∃ u', (u', v) ∈ Mfull p₁) →
      (u, v) ∈ Mfull p₂ → (u, v) ∈ Mfull p₁ := by
    intro p₁ u v p₂ hu hv h2
    obtain ⟨v', hv'⟩ := hu
    obtain ⟨u', hu'⟩ := hv
    obtain ⟨τu, hmu, heu⟩ := Finset.mem_image.mp hv'
    obtain ⟨τv, hmv, hev⟩ := Finset.mem_image.mp hu'
    obtain ⟨τ2, hm2, he2⟩ := Finset.mem_image.mp h2
    have hτu : τu = u := congrArg Prod.fst heu
    have hv_eq : v = Q.alpha p₁.1 τv := (congrArg Prod.snd hev).symm
    have hτ2 : τ2 = u := congrArg Prod.fst he2
    have hv2 : v = Q.alpha p₂.1 τ2 := (congrArg Prod.snd he2).symm
    rw [hτu] at hmu
    rw [hτ2] at hm2 hv2
    have hv_rem : Q.betaRem p₁.1 v = p₁.2 := by
      rw [hv_eq]; exact (Finset.mem_filter.mp hmv).2.2
    have hnb1 := (Finset.mem_filter.mp hmu).2.1
    have hnb2 := (Finset.mem_filter.mp hm2).2.1
    by_cases hx : p₁.1 = p₂.1
    · have hp_eq : p₁ = p₂ := Prod.ext hx (by
        have h2' := (Finset.mem_filter.mp hm2).2.2
        rw [← hx] at h2'
        rw [← hv_rem, hv2, ← hx]
        exact h2')
      rwa [hp_eq]
    · exfalso
      have h1_eval : Q.betaOut p₁.1 u (Q.betaRem p₁.1 (Q.alpha p₂.1 u)) =
          eqFn n p₂.1 p₁.1 := by
        by_contra hc1; exact hnb2 ⟨p₁.1, hc1⟩
      have h2_eval : Q.betaOut p₁.1 u (Q.betaRem p₁.1 (Q.alpha p₁.1 u)) =
          eqFn n p₁.1 p₁.1 := by
        by_contra hc2; exact hnb1 ⟨p₁.1, hc2⟩
      rw [← hv2, hv_rem, ← (Finset.mem_filter.mp hmu).2.2] at h1_eval
      have heq01 := h1_eval.symm.trans h2_eval
      simp only [eqFn, decide_eq_false_iff_not.mpr (Ne.symm hx)] at heq01
      cases heq01
  have hMfull_le : ∀ p, (Mfull p).card ≤ 2 ^ c := fun p => by
    calc (Mfull p).card
        ≤ (Finset.univ.filter fun τ : L =>
            ¬ Q.IsBad (eqFn n) p.1 τ ∧ Q.betaRem p.1 (Q.alpha p.1 τ) = p.2).card :=
          Finset.card_image_le
      _ ≤ (Finset.univ : Finset L).card := Finset.card_filter_le _ _
      _ = 2 ^ c := by simp [L]
  let GoodPairs := Finset.univ.filter fun q : BitStr n × L => ¬ Q.IsBad (eqFn n) q.1 q.2
  let BadPairs := Finset.univ.filter fun q : BitStr n × L => Q.IsBad (eqFn n) q.1 q.2
  have hsum_gb : GoodPairs.card + BadPairs.card = 2 ^ n * 2 ^ c := by
    have hdisj : Disjoint GoodPairs BadPairs := Finset.disjoint_left.mpr fun q h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun : GoodPairs ∪ BadPairs = Finset.univ := by
      ext q; simp only [GoodPairs, BadPairs, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      exact Classical.em (¬ Q.IsBad (eqFn n) q.1 q.2) |>.imp id not_not.mp
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_prod]
    simp [L]
  have hgood_lb : 2 ^ n * 2 ^ c ≤ (2 ^ s + 1) * GoodPairs.card := by
    have hc_X : Fintype.card (BitStr n) = 2 ^ n := card_bitStr n
    rw [hc_X] at hbad
    nlinarith
  have hgood_sum : ∑ p : BitStr n × BitStr s, (Mfull p).card = GoodPairs.card := by
    have hinj_map : ∀ p, (Mfull p).card =
        (Finset.univ.filter fun τ : L =>
          ¬ Q.IsBad (eqFn n) p.1 τ ∧ Q.betaRem p.1 (Q.alpha p.1 τ) = p.2).card := fun p =>
      Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
    have hsum_eq : ∑ p : BitStr n × BitStr s, (Mfull p).card =
        ∑ x : BitStr n, ∑ ω : BitStr s,
          (Finset.univ.filter fun τ : L =>
            ¬ Q.IsBad (eqFn n) x τ ∧ Q.betaRem x (Q.alpha x τ) = ω).card := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ω _ => hinj_map (x, ω)
    have hx_fib : ∀ x : BitStr n,
        ∑ ω : BitStr s, (Finset.univ.filter fun τ : L =>
            ¬ Q.IsBad (eqFn n) x τ ∧ Q.betaRem x (Q.alpha x τ) = ω).card =
          (Finset.univ.filter fun τ : L => ¬ Q.IsBad (eqFn n) x τ).card := fun x => by
      have hdisj_ω : Set.PairwiseDisjoint ↑(Finset.univ : Finset (BitStr s)) (fun ω =>
          Finset.univ.filter fun τ : L =>
            ¬ Q.IsBad (eqFn n) x τ ∧ Q.betaRem x (Q.alpha x τ) = ω) := fun ω₁ _ ω₂ _ hne =>
        Finset.disjoint_left.mpr fun τ h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      rw [← Finset.card_biUnion hdisj_ω]
      congr 1; ext τ; simp
    rw [hsum_eq]
    calc ∑ x : BitStr n, ∑ ω : BitStr s,
          (Finset.univ.filter fun τ : L =>
            ¬ Q.IsBad (eqFn n) x τ ∧ Q.betaRem x (Q.alpha x τ) = ω).card
        = ∑ x : BitStr n, (Finset.univ.filter fun τ : L => ¬ Q.IsBad (eqFn n) x τ).card :=
          Finset.sum_congr rfl fun x _ => hx_fib x
      _ = (Finset.univ.filter fun q : BitStr n × L => ¬ Q.IsBad (eqFn n) q.1 q.2).card := by
          let fPair (x : BitStr n) : L ↪ BitStr n × L :=
            ⟨fun τ => (x, τ), fun _ _ h => (Prod.ext_iff.mp h).2⟩
          have hdisj_x : Set.PairwiseDisjoint ↑(Finset.univ : Finset (BitStr n)) (fun x =>
              (Finset.univ.filter fun τ : L => ¬ Q.IsBad (eqFn n) x τ).map (fPair x)) :=
            fun x₁ _ x₂ _ hne => Finset.disjoint_left.mpr fun q h1 h2 => by
              obtain ⟨τ₁, _, rfl⟩ := Finset.mem_map.mp h1
              obtain ⟨τ₂, _, hq⟩ := Finset.mem_map.mp h2
              exact hne (congrArg Prod.fst hq).symm
          have hmap_card : ∀ x : BitStr n,
              (Finset.univ.filter fun τ : L => ¬ Q.IsBad (eqFn n) x τ).card =
                ((Finset.univ.filter fun τ : L => ¬ Q.IsBad (eqFn n) x τ).map (fPair x)).card :=
            fun x => (Finset.card_map (fPair x)).symm
          simp_rw [hmap_card, ← Finset.card_biUnion hdisj_x]
          congr 1; ext ⟨x, τ⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
            true_and]
          exact ⟨fun ⟨a, b, hb, hab⟩ => by
              have hax : a = x := congrArg Prod.fst hab
              have hbτ : b = τ := congrArg Prod.snd hab
              subst hax; subst hbτ; exact hb,
            fun h => ⟨x, τ, h, rfl⟩⟩
  let Heavy := (Finset.univ : Finset (BitStr n × BitStr s)).filter fun p => r ≤ (Mfull p).card
  let Light := (Finset.univ : Finset (BitStr n × BitStr s)) \ Heavy
  have hsum_hl : ∑ p ∈ Heavy, (Mfull p).card + ∑ p ∈ Light, (Mfull p).card = GoodPairs.card := by
    rw [← hgood_sum]
    have hs := Finset.sum_sdiff (f := fun p => (Mfull p).card) (Finset.subset_univ Heavy)
    dsimp only [Light]
    omega
  have hlight_ub : 2 * (2 ^ s + 1) * ∑ p ∈ Light, (Mfull p).card ≤ 2 ^ n * 2 ^ c := by
    have h1 : ∑ p ∈ Light, (Mfull p).card ≤ Light.card * r := by
      calc ∑ p ∈ Light, (Mfull p).card
          ≤ ∑ _p ∈ Light, r := Finset.sum_le_sum fun p hp => by
              have hnot : ¬ r ≤ (Mfull p).card := fun hge =>
                (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
              omega
        _ = Light.card * r := by simp [smul_eq_mul]
    have hcard_light : Light.card ≤ 2 ^ n * 2 ^ s := by
      calc Light.card ≤ (Finset.univ : Finset (BitStr n × BitStr s)).card := Finset.card_le_univ _
        _ = 2 ^ n * 2 ^ s := by simp [Fintype.card_prod]
    have hmul_r : 2 * (2 ^ s + 1) * (2 ^ s * r) ≤ 2 ^ c := by
      have hEq : 2 * (2 ^ s + 1) * (2 ^ s * r) =
          (2 ^ (s + 1) * (2 ^ s + 1)) * (2 ^ c / (2 ^ (s + 1) * (2 ^ s + 1))) := by
        dsimp only [r]; rw [pow_succ]; ring
      rw [hEq]
      exact Nat.mul_div_le _ _
    calc 2 * (2 ^ s + 1) * ∑ p ∈ Light, (Mfull p).card
        ≤ 2 * (2 ^ s + 1) * (Light.card * r) := Nat.mul_le_mul_left _ h1
      _ ≤ 2 * (2 ^ s + 1) * (2 ^ n * 2 ^ s * r) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right r hcard_light)
      _ = 2 ^ n * (2 * (2 ^ s + 1) * (2 ^ s * r)) := by ring
      _ ≤ 2 ^ n * 2 ^ c := Nat.mul_le_mul_left _ hmul_r
  have hheavy_lb : 2 ^ n * 2 ^ c ≤ 2 * (2 ^ s + 1) * ∑ p ∈ Heavy, (Mfull p).card := by
    have h2 : 2 * (2 ^ n * 2 ^ c) ≤
        2 * (2 ^ s + 1) * ∑ p ∈ Heavy, (Mfull p).card +
          2 * (2 ^ s + 1) * ∑ p ∈ Light, (Mfull p).card := by
      calc 2 * (2 ^ n * 2 ^ c) ≤ 2 * ((2 ^ s + 1) * GoodPairs.card) :=
            Nat.mul_le_mul_left 2 hgood_lb
        _ = 2 * (2 ^ s + 1) * (∑ p ∈ Heavy, (Mfull p).card + ∑ p ∈ Light, (Mfull p).card) := by
            rw [hsum_hl]; ring
        _ = _ := by ring
    omega
  have hheavy_ub : ∑ p ∈ Heavy, (Mfull p).card ≤ Heavy.card * 2 ^ c := by
    calc ∑ p ∈ Heavy, (Mfull p).card
        ≤ ∑ _p ∈ Heavy, 2 ^ c := Finset.sum_le_sum fun p _ => hMfull_le p
      _ = Heavy.card * 2 ^ c := by simp [smul_eq_mul]
  have hpow_c_pos : 0 < 2 ^ c := Nat.pow_pos (by decide)
  have hheavy_card_mul : 2 ^ n ≤ 2 * (2 ^ s + 1) * Heavy.card := by
    have hmul : 2 ^ n * 2 ^ c ≤ (2 * (2 ^ s + 1) * Heavy.card) * 2 ^ c := by
      calc 2 ^ n * 2 ^ c
          ≤ 2 * (2 ^ s + 1) * ∑ p ∈ Heavy, (Mfull p).card := hheavy_lb
        _ ≤ 2 * (2 ^ s + 1) * (Heavy.card * 2 ^ c) := Nat.mul_le_mul_left _ hheavy_ub
        _ = (2 * (2 ^ s + 1) * Heavy.card) * 2 ^ c := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpow_c_pos
  have ht_le : t ≤ Heavy.card := by
    dsimp only [t]
    exact Nat.div_le_of_le_mul (by linarith)
  let eH : Fin Heavy.card ≃ Heavy := (Fintype.equivFinOfCardEq (Fintype.card_coe Heavy)).symm
  let pickP (i : Fin t) : BitStr n × BitStr s := (eH (Fin.castLE ht_le i)).1
  have hpickP_inj : Function.Injective pickP := fun i j hij =>
    Fin.castLE_injective ht_le (eH.injective (Subtype.ext hij))
  have hpickP_heavy : ∀ i, r ≤ (Mfull (pickP i)).card := fun i =>
    (Finset.mem_filter.mp (eH (Fin.castLE ht_le i)).2).2
  let trim (i : Fin t) : { S : Finset (L × R) // S ⊆ Mfull (pickP i) ∧ S.card = r } :=
    let ex := Finset.exists_subset_card_eq (hpickP_heavy i)
    ⟨Classical.choose ex, Classical.choose_spec ex⟩
  let G : RSBipartite L R r t := {
    M := fun i => (trim i).1
    isMatching := fun i e₁ h1 e₂ h2 hne =>
      hMfull_match (pickP i) e₁ ((trim i).2.1 h1) e₂ ((trim i).2.1 h2) hne
    card_eq := fun i => (trim i).2.2
    disjoint_edges := fun i j hij =>
      Finset.disjoint_left.mpr fun e h1 h2 =>
        Finset.disjoint_left.mp (hMfull_disj (pickP i) (pickP j) (fun h => hij (hpickP_inj h)))
          ((trim i).2.1 h1) ((trim j).2.1 h2)
    induced := fun i u v j hu hv huv => by
      obtain ⟨v', hv'⟩ := hu
      obtain ⟨u', hu'⟩ := hv
      have huv_full : (u, v) ∈ Mfull (pickP i) :=
        hMfull_ind (pickP i) u v (pickP j)
          ⟨v', (trim i).2.1 hv'⟩ ⟨u', (trim i).2.1 hu'⟩ ((trim j).2.1 huv)
      have hv_eq : v = v' := by
        by_contra hne
        have hm := hMfull_match (pickP i) (u, v) huv_full (u, v') ((trim i).2.1 hv')
          (fun h => hne (congrArg Prod.snd h))
        exact hm.1 rfl
      exact hv_eq ▸ hv' }
  exact ⟨hr_pos, ht_pos, ⟨G⟩⟩

/-- Conditional **Fox '11** bipartite Ruzsa–Szemerédi upper bound parameterized by a
super-constant function `tower : ℕ → ℕ`: for every ratio `α ≥ 1`, every `(r, t)`-bipartite RS
graph on `N ≥ N₀` vertices with `N ≤ α * r` satisfies `t * tower N ≤ C * N`. -/
def Fox11RSUpperBound (tower : ℕ → ℕ) : Prop :=
  ∀ α : ℕ, 1 ≤ α → ∃ N₀ C : ℕ, 1 ≤ C ∧
    ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] {r t : ℕ},
      RSBipartite L R r t →
      N₀ ≤ Fintype.card L + Fintype.card R →
      Fintype.card L + Fintype.card R ≤ α * r →
      t * tower (Fintype.card L + Fintype.card R) ≤ C * (Fintype.card L + Fintype.card R)

/-- Auxiliary bound: for `N` vertices in `lemma5_repaired_catEq_to_rsGraph`, if `s` and `c`
satisfy `hc_guard` then `N ≤ α_s * r`. -/
theorem rsGraph_linear_ratio_of_catEq {s c : ℕ}
    (hc_guard : 2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ c) :
    let r := 2 ^ c / (2 ^ (s + 1) * (2 ^ s + 1))
    let N := Fintype.card (BitStr c) + Fintype.card (BitStr (c + s * (2 ^ s + 1)))
    let α := 2 * (1 + 2 ^ (s * (2 ^ s + 1))) * (2 ^ (s + 1) * (2 ^ s + 1))
    1 ≤ α ∧ N ≤ α * r := by
  intro r N α
  have h1 : 1 ≤ α := by
    have ha : 1 ≤ 1 + 2 ^ (s * (2 ^ s + 1)) := Nat.le_add_right 1 _
    have hb : 1 ≤ 2 ^ (s + 1) * (2 ^ s + 1) :=
      Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.succ_pos _)
    dsimp only [α]
    exact Nat.mul_pos (Nat.mul_pos (by decide) ha) hb
  have hd_pos : 0 < 2 ^ (s + 1) * (2 ^ s + 1) :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.succ_pos _)
  have hr_pos : 1 ≤ r := Nat.div_pos hc_guard hd_pos
  have h2c_le : 2 ^ c ≤ 2 * (2 ^ (s + 1) * (2 ^ s + 1)) * r := by
    have hdm := Nat.div_add_mod (2 ^ c) (2 ^ (s + 1) * (2 ^ s + 1))
    have hmod : 2 ^ c % (2 ^ (s + 1) * (2 ^ s + 1)) < 2 ^ (s + 1) * (2 ^ s + 1) :=
      Nat.mod_lt _ hd_pos
    dsimp only [r] at *
    nlinarith
  have hN_eq : N = (1 + 2 ^ (s * (2 ^ s + 1))) * 2 ^ c := by
    simp only [N, card_bitStr, pow_add]; ring
  refine ⟨h1, ?_⟩
  rw [hN_eq]
  calc (1 + 2 ^ (s * (2 ^ s + 1))) * 2 ^ c
      ≤ (1 + 2 ^ (s * (2 ^ s + 1))) * (2 * (2 ^ (s + 1) * (2 ^ s + 1)) * r) :=
          Nat.mul_le_mul_left _ h2c_le
    _ = α * r := by dsimp only [α]; ring

/-- **Corollary 1 (Conditional Lower Bound `CC_{3,s}(EQ_n) ≥ n + Ω(log^* n)`):**
Under `Fox11RSUpperBound tower` for any diverging `tower : ℕ → ℕ` (every target `M` is
eventually exceeded by `tower N`), for every constant `s` and every additive gap `gap : ℕ`,
all sufficiently large `n` satisfy `n + gap ≤ c` for every `c` with
`HasCatProtocol (eqFn n) 3 s c`. Zero unproved axioms: Fox '11 enters solely as `hFox`. -/
theorem cor1_eq_conditional_lower_bound {tower : ℕ → ℕ}
    (hFox : Fox11RSUpperBound tower)
    (htow : ∀ M : ℕ, ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → M ≤ tower N)
    (s gap : ℕ) :
    ∃ n₀ : ℕ, ∀ n c : ℕ, n₀ ≤ n → HasCatProtocol (eqFn n) 3 s c → n + gap ≤ c := by
  let α := 2 * (1 + 2 ^ (s * (2 ^ s + 1))) * (2 ^ (s + 1) * (2 ^ s + 1))
  have hα : 1 ≤ α := (rsGraph_linear_ratio_of_catEq (s := s) (c := 2 * s + 2) (by
      have : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
        rw [pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := s); omega
      calc 2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ (s + 1) * 2 ^ (s + 1) := Nat.mul_le_mul_left _ this
        _ = 2 ^ (2 * s + 2) := by rw [← pow_add]; congr 1; ring)).1
  obtain ⟨N₀, C, hC, hRS⟩ := hFox α hα
  let K := 4 * (2 ^ s + 1) * C * (1 + 2 ^ (s * (2 ^ s + 1)))
  have hK_pos : 1 ≤ K := by
    have ha : 1 ≤ 4 * (2 ^ s + 1) := le_trans (by decide : 1 ≤ 4)
      (Nat.le_mul_of_pos_right 4 (Nat.succ_pos _))
    have hb : 1 ≤ 1 + 2 ^ (s * (2 ^ s + 1)) := Nat.le_add_right 1 _
    dsimp only [K]
    exact Nat.mul_pos (Nat.mul_pos ha hC) hb
  obtain ⟨N₁, hN₁⟩ := htow (K * 2 ^ gap)
  let c_floor := Nat.max (2 * s + 2) (N₀ + N₁)
  let n₀ := Nat.max (gap + c_floor + 1) (s + 2)
  refine ⟨n₀, fun n c hn hc => ?_⟩
  let c' := Nat.max c c_floor
  have hc' : HasCatProtocol (eqFn n) 3 s c' :=
    hasCatProtocol_mono_c (Nat.le_max_left c _) hc
  have hc'_guard : 2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ c' := by
    have h2 : 2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ (2 * s + 2) := by
      have : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
        rw [pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := s); omega
      calc 2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ (s + 1) * 2 ^ (s + 1) := Nat.mul_le_mul_left _ this
        _ = 2 ^ (2 * s + 2) := by rw [← pow_add]; congr 1; ring
    have hc_ge : 2 * s + 2 ≤ c' := le_trans (Nat.le_max_left _ _) (Nat.le_max_right c _)
    exact le_trans h2 (Nat.pow_le_pow_right (by decide) hc_ge)
  have hn_guard : 2 * (2 ^ s + 1) ≤ 2 ^ n := by
    have h2 : 2 * (2 ^ s + 1) ≤ 2 ^ (s + 2) := by
      rw [show s + 2 = 1 + (s + 1) by omega, pow_add, pow_one, pow_succ]
      have := Nat.pow_pos (by decide : 0 < 2) (n := s); omega
    have hsn : s + 2 ≤ n := le_trans (Nat.le_max_right _ _) hn
    exact le_trans h2 (Nat.pow_le_pow_right (by decide) hsn)
  obtain ⟨_, ht_pos, ⟨G⟩⟩ := lemma5_repaired_catEq_to_rsGraph hc' hc'_guard hn_guard
  let N := Fintype.card (BitStr c') + Fintype.card (BitStr (c' + s * (2 ^ s + 1)))
  have hN_eq : N = (1 + 2 ^ (s * (2 ^ s + 1))) * 2 ^ c' := by
    simp only [N, card_bitStr, pow_add]; ring
  have hN_ge_pow : 2 ^ c' ≤ N := by
    have : 1 ≤ 1 + 2 ^ (s * (2 ^ s + 1)) := Nat.le_add_right 1 _
    rw [hN_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hcf_pow : c_floor ≤ 2 ^ c' := by
    have h1 : c_floor ≤ 2 ^ c_floor := (Nat.lt_pow_self (by decide : 1 < 2)).le
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right c _))
  have hN₀ : N₀ ≤ N := le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _)) hcf_pow) hN_ge_pow
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _)) hcf_pow) hN_ge_pow
  obtain ⟨_, hN_rat⟩ := rsGraph_linear_ratio_of_catEq (s := s) hc'_guard
  have hfox_bd := hRS G hN₀ hN_rat
  have htow_bd : K * 2 ^ gap ≤ tower N := hN₁ N hN₁'
  have h2n_le : 2 ^ n ≤ 4 * (2 ^ s + 1) * (2 ^ n / (2 * (2 ^ s + 1))) := by
    have hd : 0 < 2 * (2 ^ s + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    have hdm := Nat.div_add_mod (2 ^ n) (2 * (2 ^ s + 1))
    have hmod := Nat.mod_lt (2 ^ n) hd
    have hq_pos : 1 ≤ 2 ^ n / (2 * (2 ^ s + 1)) := ht_pos
    nlinarith
  have hmul_gap : 2 ^ n * (K * 2 ^ gap) ≤ K * 2 ^ c' := by
    calc 2 ^ n * (K * 2 ^ gap)
        ≤ 2 ^ n * tower N := Nat.mul_le_mul_left _ htow_bd
      _ ≤ (4 * (2 ^ s + 1) * (2 ^ n / (2 * (2 ^ s + 1)))) * tower N := Nat.mul_le_mul_right _ h2n_le
      _ = 4 * (2 ^ s + 1) * ((2 ^ n / (2 * (2 ^ s + 1))) * tower N) := by ring
      _ ≤ 4 * (2 ^ s + 1) * (C * N) := Nat.mul_le_mul_left _ hfox_bd
      _ = K * 2 ^ c' := by rw [hN_eq]; dsimp only [K]; ring
  have hpow_le : 2 ^ (n + gap) ≤ 2 ^ c' := by
    have hK_mul : K * 2 ^ (n + gap) ≤ K * 2 ^ c' := by
      calc K * 2 ^ (n + gap) = 2 ^ n * (K * 2 ^ gap) := by rw [pow_add]; ring
        _ ≤ K * 2 ^ c' := hmul_gap
    exact Nat.le_of_mul_le_mul_left hK_mul hK_pos
  have hle_c' : n + gap ≤ c' :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  have hc_eq : c' = c := by
    by_contra hne
    have hlt : c < c_floor := by
      by_contra hge
      exact hne (Nat.max_eq_left (by omega))
    have h1 : c' = c_floor := Nat.max_eq_right hlt.le
    have h2 : gap + c_floor + 1 ≤ n := le_trans (Nat.le_max_left _ _) hn
    omega
  omega

/-- **Corollary 2 (Barrier-Breaking RS Graphs from Linear `EQ_n` Protocols):**
If `EQ_n` admits 3-round `s`-clean catalytic protocols with linear catalytic space `K * n`
(`1 ≤ K`), then for every sufficiently large `n` there exists a bipartite `(r, t)`-RS graph
(and hence an `RSDecomposition` via `RSBipartite.toRSDecomposition`) on
`N = (1 + 2^{s*(2^s+1)}) * 2^{K*n}` vertices with linear matching size `N ≤ α_s * r` and
polynomial matching count `N ≤ β_s * t ^ K`. -/
theorem cor2_linear_eq_implies_dense_rs (s K : ℕ) (hK : 1 ≤ K)
    (hLin : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → HasCatProtocol (eqFn n) 3 s (K * n)) :
    let α := 2 * (1 + 2 ^ (s * (2 ^ s + 1))) * (2 ^ (s + 1) * (2 ^ s + 1))
    let β := (1 + 2 ^ (s * (2 ^ s + 1))) * (4 * (2 ^ s + 1)) ^ K
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ (L R : Type) (_ : Fintype L) (_ : Fintype R) (_ : DecidableEq L) (_ : DecidableEq R)
        (r t : ℕ) (_G : RSBipartite L R r t),
        1 ≤ r ∧ 1 ≤ t ∧
        Fintype.card L + Fintype.card R ≤ α * r ∧
        Fintype.card L + Fintype.card R ≤ β * t ^ K := by
  intro α β
  obtain ⟨n₁, hn₁⟩ := hLin
  let n₀ := Nat.max n₁ (2 * s + 2)
  refine ⟨n₀, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hn2 : 2 * s + 2 ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hprot := hn₁ n hn1
  have hc_guard : 2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ (K * n) := by
    have h1 : 2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ (2 * s + 2) := by
      have : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
        rw [pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := s); omega
      calc 2 ^ (s + 1) * (2 ^ s + 1) ≤ 2 ^ (s + 1) * 2 ^ (s + 1) := Nat.mul_le_mul_left _ this
        _ = 2 ^ (2 * s + 2) := by rw [← pow_add]; congr 1; ring
    have hkn : 2 * s + 2 ≤ K * n := le_trans hn2 (Nat.le_mul_of_pos_left n hK)
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) hkn)
  have hn_guard : 2 * (2 ^ s + 1) ≤ 2 ^ n := by
    have h2 : 2 * (2 ^ s + 1) ≤ 2 ^ (s + 2) := by
      rw [show s + 2 = 1 + (s + 1) by omega, pow_add, pow_one, pow_succ]
      have := Nat.pow_pos (by decide : 0 < 2) (n := s); omega
    exact le_trans h2 (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hr_pos, ht_pos, ⟨G⟩⟩ := lemma5_repaired_catEq_to_rsGraph hprot hc_guard hn_guard
  obtain ⟨_, hα⟩ := rsGraph_linear_ratio_of_catEq (s := s) hc_guard
  let r := 2 ^ (K * n) / (2 ^ (s + 1) * (2 ^ s + 1))
  let t := 2 ^ n / (2 * (2 ^ s + 1))
  have h2n_le : 2 ^ n ≤ 4 * (2 ^ s + 1) * t := by
    have hd : 0 < 2 * (2 ^ s + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    have hdm := Nat.div_add_mod (2 ^ n) (2 * (2 ^ s + 1))
    have hmod := Nat.mod_lt (2 ^ n) hd
    have hq_pos : 1 ≤ t := ht_pos
    dsimp only [t] at *
    nlinarith
  have hN_eq : Fintype.card (BitStr (K * n)) + Fintype.card (BitStr (K * n + s * (2 ^ s + 1))) =
      (1 + 2 ^ (s * (2 ^ s + 1))) * 2 ^ (K * n) := by
    simp only [card_bitStr, pow_add]; ring
  have hβ : Fintype.card (BitStr (K * n)) + Fintype.card (BitStr (K * n + s * (2 ^ s + 1))) ≤
      β * t ^ K := by
    rw [hN_eq]
    have hpow : 2 ^ (K * n) ≤ (4 * (2 ^ s + 1)) ^ K * t ^ K := by
      rw [show K * n = n * K by ring, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left h2n_le K
    calc (1 + 2 ^ (s * (2 ^ s + 1))) * 2 ^ (K * n)
        ≤ (1 + 2 ^ (s * (2 ^ s + 1))) * ((4 * (2 ^ s + 1)) ^ K * t ^ K) :=
          Nat.mul_le_mul_left _ hpow
      _ = β * t ^ K := by dsimp only [β]; ring
  exact ⟨BitStr (K * n), BitStr (K * n + s * (2 ^ s + 1)), inferInstance, inferInstance,
    inferInstance, inferInstance, r, t, G, hr_pos, ht_pos, hα, hβ⟩

end PNP.PSW25FullRuzsaSzemerediEqualityCore