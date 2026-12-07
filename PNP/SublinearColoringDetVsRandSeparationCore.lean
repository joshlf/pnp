/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PaletteSparsificationConflictAndACDCore

/-!
# Single-Pass Streaming `(Δ + 1)`-Coloring Separation (`ACS '22` Det `Ω(n²)` vs. Rand `Õ(n)`)

This module formalizes the **single-pass graph-streaming space separation** between deterministic
and randomized `(Δ + 1)`-vertex coloring proved by Sepehr Assadi, Andrew Chen, and Glenn Sun
(*STOC '22*, `doi:10.1145/3519935.3520016`), together with their two-pass deterministic
`O(Δ²)`-coloring product-refinement theorem and sublinear query / `MPC` corollaries:

1. **Single-Pass Edge-Arrival Streaming Model & `K_4` `1`-Bit Failure Witness (`Section 1`):**
   - Defines canonical undirected stream tokens `EdgeToken n`, simple edge-arrival streams
     `streamGraph σ`, and `S`-bit **deterministic single-pass** streaming `q`-coloring machines
     `DetSinglePassColorStreamAlgo n q S`.
   - Proves prefix-state composition (`det_singlePass_same_state_same_suffix_coloring`): any two
     prefix streams colliding in memory state `A.run σ₁ = A.run σ₂` force identical output colorings
     on every valid suffix stream `σ_B`.
   - Proves constructively (`acs22_no_1bit_det_singlePass_3coloring_on_4verts`) that decomposing
     `K_4` into its three `1`-regular matchings `M_0, M_1, M_2` prevents **any** `1`-bit (`2`-state)
     deterministic single-pass streaming algorithm from `3`-coloring all `4`-vertex graphs of
     maximum degree `≤ 2`.
2. **Unconditional `ACS '22` Deterministic Single-Pass `Ω(n²)` Space Lower Bound (`Section 2`):**
   - Proves the finite **Non-Edge Compression Lemma** (`acs22_nonEdge_compression_bound`) over the
     dyadic `G(n, 1/16)` distribution (`EdgeCoins n := EdgeToken n → Fin 16`): any summary fiber
     avoiding `M` missing edges covers at most `(15 / 16)^M` of the sample space, so
     `2^B * |avoidingCoins Miss| < |EdgeCoins|` whenever `12 * B ≤ Miss.card` (`2 * 15^12 < 16^12`).
   - Proves the exact **Binomial Exponential-Moment Degree Concentration Bound**
     (`acs22_goodCoins_at_least_half`) in pure `ℕ` arithmetic (`4 * 17^8 ≤ 7 * 16^8` and
     `8 * t * 7^t ≤ 8^t` for `t ≥ 55`): at least half of all `G(8t, 1/16)` graphs have maximum
     degree `≤ t`.
   - Proves **Markov Dense-Core Extraction** (`acs22_markov_dense_core_extraction`) and **Adaptive
     Missing-Edge Clique Completion** (`acs22_det_singlePass_deltaPlusOne_omega_n_sq_space`): on
     `n = 8 * t` vertices (`t ≥ 55`) with maximum degree `Δ = 2 * t`, **every** deterministic
     single-pass streaming `(Δ + 1)`-coloring algorithm satisfies `t^2 < 12 * (S + 1)`, i.e.,
     `n^2 < 768 * (S + 1)` (**`S = Ω(n²)` single-pass streaming space**).
3. **Randomized `Õ(n)` Single-Pass Contrast, `2`-Pass Deterministic `O(Δ²)` Redemption, & Sublinear
   Query / `MPC` Corollaries (`Section 3`):**
   - Contrasts deterministic single-pass `Ω(n²)` space directly against randomized single-pass
     palette sparsification (`rand_singlePass_palette_sparsification_space_separation`), which
     buffers only `conflictEdges G L` (`E[|E_conflict|] ≤ n * s^2 / 2 = O(n log^2 n)` edges,
     strictly smaller than the deterministic `n^2 / 768 - 1` bit lower bound at logarithmic `s`).
   - Formalizes `ACS '22` Theorem 1 (`acs22_twoPass_product_refinement_proper_coloring`): refining
     any Pass-1 `q₁`-coloring `C₁` (whose `O(n)` monochromatic edges `monoSubgraph G C₁` are stored
     and `(Δ + 1)`-colored by `C₂` in Pass 2) via the product map `(C₁(v), C₂(v))` yields a proper
     `(q₁ * (Δ + 1))`-coloring (`O(Δ²)` colors in `2` deterministic passes).
   - Proves color-bucket routing load and pairwise query-check conservation (`ay26_mpc_bucket_load`)
     underlying `Assadi–Yazdanyar '26` sublinear-query and `MPC` `(Δ + 1)`-coloring.

## References

- Sepehr Assadi, Andrew Chen, and Glenn Sun (2022), *"Deterministic graph coloring in the streaming
  model"*, *Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC '22)*,
  pp. 464–477 (`doi:10.1145/3519935.3520016`).
- Sepehr Assadi and Helia Yazdanyar (2026), *"Simple Sublinear Algorithms for (Δ+1) Vertex Coloring
  via Asymmetric Palette Sparsification"*, *TheoretiCS*, Vol. 5 (`doi:10.46298/theoretics.26.3`).
- Noga Alon and Sepehr Assadi (2020), *"Palette Sparsification Beyond (Δ+1) Vertex Coloring"*,
  *APPROX/RANDOM 2020*, LIPIcs Vol. 176, Article 6, pp. 6:1–6:22,
  https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-176
-/

set_option autoImplicit false

namespace PNP.SublinearColoringDetVsRandSeparationCore

open scoped BigOperators
open PNP.PaletteSparsificationConflictAndACDCore

/-! ## Section 1: Single-Pass Edge-Arrival Streaming Model & `K_4` `1`-Bit Failure Witness -/

/-- Canonical undirected edge token `{ (u, v) : Fin n × Fin n // u < v }`. -/
abbrev EdgeToken (n : ℕ) : Type :=
  { e : Fin n × Fin n // e.1 < e.2 }

/-- Endpoint-incidence predicate checking whether `e : EdgeToken n` connects `u` and `v`. -/
def EdgeToken.Connects {n : ℕ} (e : EdgeToken n) (u v : Fin n) : Prop :=
  (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)

/-- Decidable instance for `EdgeToken.Connects`. -/
instance {n : ℕ} (e : EdgeToken n) (u v : Fin n) : Decidable (e.Connects u v) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- Undirected `SimpleGraph (Fin n)` induced by an arrival stream `σ : List (EdgeToken n)`. -/
def streamGraph {n : ℕ} (σ : List (EdgeToken n)) : SimpleGraph (Fin n) where
  Adj u v := ∃ e ∈ σ, e.Connects u v
  symm := ⟨fun _ _ ⟨e, he, hconn⟩ => ⟨e, he, hconn.symm⟩⟩
  loopless := ⟨fun v ⟨e, _, hconn⟩ => by
    rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (ne_of_lt e.2) (h1.trans h2.symm)⟩

/-- Decidable adjacency instance for `streamGraph σ`. -/
instance {n : ℕ} (σ : List (EdgeToken n)) : DecidableRel (streamGraph σ).Adj := fun u v =>
  inferInstanceAs (Decidable (∃ e ∈ σ, e.Connects u v))

/-- Undirected `SimpleGraph (Fin n)` induced by a finite edge-token set `E : Finset (EdgeToken n)`. -/
def edgeSetGraph {n : ℕ} (E : Finset (EdgeToken n)) : SimpleGraph (Fin n) where
  Adj u v := ∃ e ∈ E, e.Connects u v
  symm := ⟨fun _ _ ⟨e, he, hconn⟩ => ⟨e, he, hconn.symm⟩⟩
  loopless := ⟨fun v ⟨e, _, hconn⟩ => by
    rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (ne_of_lt e.2) (h1.trans h2.symm)⟩

/-- Decidable adjacency instance for `edgeSetGraph E`. -/
instance {n : ℕ} (E : Finset (EdgeToken n)) : DecidableRel (edgeSetGraph E).Adj := fun u v =>
  inferInstanceAs (Decidable (∃ e ∈ E, e.Connects u v))

/-- Streaming `E.toList` induces the exact graph `edgeSetGraph E`. -/
theorem streamGraph_toList_eq_edgeSetGraph {n : ℕ} (E : Finset (EdgeToken n)) :
    streamGraph E.toList = edgeSetGraph E := by
  ext u v
  simp [streamGraph, edgeSetGraph]

/-- Equality of `SimpleGraph`s implies equality of vertex degrees regardless of `DecidableRel`
instances. -/
theorem simpleGraph_degree_congr {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (v : Fin n) :
    G₁.degree v = G₂.degree v := by
  subst h
  unfold SimpleGraph.degree
  congr 1
  ext u
  simp

/-- Concatenating `E_A.toList ++ E_B.toList` for disjoint token sets yields a duplicate-free stream
whose induced graph is `edgeSetGraph (E_A ∪ E_B)`. -/
theorem stream_append_disjoint_toList {n : ℕ} {E_A E_B : Finset (EdgeToken n)}
    (hdisj : Disjoint E_A E_B) :
    (E_A.toList ++ E_B.toList).Nodup ∧
      streamGraph (E_A.toList ++ E_B.toList) = edgeSetGraph (E_A ∪ E_B) := by
  constructor
  · rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun e₁ heA e₂ heB heq => ?_⟩
    subst heq
    rw [Finset.mem_toList] at heA heB
    exact Finset.disjoint_left.mp hdisj heA heB
  · ext u v
    simp [streamGraph, edgeSetGraph]

/-- **Deterministic Single-Pass Graph-Streaming Coloring Machine
(`DetSinglePassColorStreamAlgo n q S`):**
Processes a single pass of arriving edges using an `S`-bit state (`Fin (2 ^ S)`) and deterministically
decodes the final `S`-bit state into a `q`-coloring `Fin n → Fin q`. -/
structure DetSinglePassColorStreamAlgo (n q S : ℕ) where
  -- Initial `S`-bit memory state prior to any edge arrivals.
  init : Fin (2 ^ S)
  -- Single-pass deterministic state transition on observing edge token `e`.
  step : Fin (2 ^ S) → EdgeToken n → Fin (2 ^ S)
  -- Deterministic post-stream decoder producing a vertex `q`-coloring from the final state.
  decode : Fin (2 ^ S) → Fin n → Fin q

/-- Memory state of `A` after scanning stream `σ` in a single pass. -/
def DetSinglePassColorStreamAlgo.run {n q S : ℕ} (A : DetSinglePassColorStreamAlgo n q S)
    (σ : List (EdgeToken n)) : Fin (2 ^ S) :=
  σ.foldl A.step A.init

/-- Output `q`-coloring of `A` at the end of single-pass stream `σ`. -/
def DetSinglePassColorStreamAlgo.output {n q S : ℕ} (A : DetSinglePassColorStreamAlgo n q S)
    (σ : List (EdgeToken n)) : Fin n → Fin q :=
  A.decode (A.run σ)

/-- **Single-Pass State Collision Invariance (`det_singlePass_same_state_same_suffix_coloring`):**
If two prefix streams `σ₁` and `σ₂` leave deterministic single-pass machine `A` in the same `S`-bit
memory state, then for **every** suffix stream `σ_B`, `A` outputs the exact same coloring on
`σ₁ ++ σ_B` and `σ₂ ++ σ_B`. -/
theorem det_singlePass_same_state_same_suffix_coloring {n q S : ℕ}
    (A : DetSinglePassColorStreamAlgo n q S) {σ₁ σ₂ : List (EdgeToken n)}
    (hstate : A.run σ₁ = A.run σ₂) (σ_B : List (EdgeToken n)) :
    A.output (σ₁ ++ σ_B) = A.output (σ₂ ++ σ_B) := by
  unfold DetSinglePassColorStreamAlgo.output
  unfold DetSinglePassColorStreamAlgo.run at hstate ⊢
  rw [List.foldl_append, List.foldl_append, hstate]

/-- Single-pass correctness contract on all duplicate-free `n`-vertex streams of maximum degree
at most `Δ`. -/
def DetSinglePassColorStreamAlgo.IsCorrectOnMaxDeg {n q S : ℕ}
    (A : DetSinglePassColorStreamAlgo n q S) (Δ : ℕ) : Prop :=
  ∀ σ : List (EdgeToken n),
    σ.Nodup →
    (∀ v : Fin n, (streamGraph σ).degree v ≤ Δ) →
    IsProperGraphColoring (streamGraph σ) q (A.output σ)

/-- The three edge-disjoint `1`-regular perfect matchings `M_0, M_1, M_2` partitioning `E(K_4)`. -/
def k4MatchingStream : Fin 3 → List (EdgeToken 4)
  | ⟨0, _⟩ => [⟨(0, 1), by decide⟩, ⟨(2, 3), by decide⟩]
  | ⟨1, _⟩ => [⟨(0, 2), by decide⟩, ⟨(1, 3), by decide⟩]
  | ⟨2, _⟩ => [⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩]

/-- Missing third index in `Fin 3` distinct from `a` and `b`. -/
def thirdIdx3 (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

/-- Choice-free `decide` verification of the `K_4 = M_0 ⊔ M_1 ⊔ M_2` `4`-cycle / `K_4` properties:
for every distinct pair `a ≠ b : Fin 3` and complement `c = thirdIdx3 a b`:
1. Both `M_a ++ M_c` and `M_b ++ M_c` are duplicate-free streams of maximum degree `≤ 2`;
2. Every pair of distinct vertices `u ≠ v : Fin 4` is adjacent in `streamGraph (M_a ++ M_c)` or in
   `streamGraph (M_b ++ M_c)`. -/
theorem k4_matching_complement_forms_c4_and_covers_k4 :
    ∀ a b : Fin 3, a ≠ b →
      let c := thirdIdx3 a b
      (k4MatchingStream a ++ k4MatchingStream c).Nodup ∧
      (k4MatchingStream b ++ k4MatchingStream c).Nodup ∧
      (∀ v : Fin 4, (streamGraph (k4MatchingStream a ++ k4MatchingStream c)).degree v ≤ 2) ∧
      (∀ v : Fin 4, (streamGraph (k4MatchingStream b ++ k4MatchingStream c)).degree v ≤ 2) ∧
      (∀ u v : Fin 4, u ≠ v →
        (streamGraph (k4MatchingStream a ++ k4MatchingStream c)).Adj u v ∨
        (streamGraph (k4MatchingStream b ++ k4MatchingStream c)).Adj u v) := by
  decide

/-- **Concrete `1`-Bit Single-Pass Deterministic `(Δ + 1)`-Coloring Impossibility
(`acs22_no_1bit_det_singlePass_3coloring_on_4verts`):**
No `1`-bit (`2`-state) deterministic single-pass streaming algorithm can properly `(Δ + 1) = 3`-color
all `4`-vertex graphs of maximum degree `≤ Δ = 2`. -/
theorem acs22_no_1bit_det_singlePass_3coloring_on_4verts
    (A : DetSinglePassColorStreamAlgo 4 3 1) :
    ¬ A.IsCorrectOnMaxDeg 2 := by
  intro hcorr
  have hpig : ∃ a b : Fin 3, a ≠ b ∧
      A.run (k4MatchingStream a) = A.run (k4MatchingStream b) := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hinj : Function.Injective (fun a : Fin 3 => A.run (k4MatchingStream a)) := by
      intro a b heq
      by_contra hne
      exact hno a b hne heq
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  rcases hpig with ⟨a, b, hne, hstate⟩
  let c := thirdIdx3 a b
  have hk4 := k4_matching_complement_forms_c4_and_covers_k4 a b hne
  have hout_eq :
      A.output (k4MatchingStream a ++ k4MatchingStream c) =
        A.output (k4MatchingStream b ++ k4MatchingStream c) :=
    det_singlePass_same_state_same_suffix_coloring A hstate (k4MatchingStream c)
  let χ := A.output (k4MatchingStream a ++ k4MatchingStream c)
  have hprop_a : IsProperGraphColoring
      (streamGraph (k4MatchingStream a ++ k4MatchingStream c)) 3 χ :=
    hcorr _ hk4.1 hk4.2.2.1
  have hprop_b : IsProperGraphColoring
      (streamGraph (k4MatchingStream b ++ k4MatchingStream c)) 3 χ := by
    dsimp [χ]
    rw [hout_eq]
    exact hcorr _ hk4.2.1 hk4.2.2.2.1
  have hinj_χ : Function.Injective χ := by
    intro u v heq
    by_contra huv
    rcases hk4.2.2.2.2 u v huv with hadj_a | hadj_b
    · exact hprop_a hadj_a heq
    · exact hprop_b hadj_b heq
  have hcard := Fintype.card_le_of_injective χ hinj_χ
  simp at hcard

/-! ## Section 2: Unconditional `ACS '22` Single-Pass Deterministic `Ω(n²)` Space Theorem -/

/-- Dyadic `G(n, 1/16)` sample space: each canonical undirected edge token `e : EdgeToken n` flips a
uniform `Fin 16` coin (`e` is present in the graph iff `ω e = 0`). -/
abbrev EdgeCoins (n : ℕ) : Type :=
  EdgeToken n → Fin 16

/-- Active edge-token set sampled by coin configuration `ω : EdgeCoins n`. -/
def coinEdgeSet {n : ℕ} (ω : EdgeCoins n) : Finset (EdgeToken n) :=
  Finset.univ.filter fun e : EdgeToken n => ω e = 0

/-- Subset of coin configurations `ω : EdgeCoins n` avoiding every edge in `Miss` (`ω e ≠ 0` for all
`e ∈ Miss`). -/
def avoidingCoins {n : ℕ} (Miss : Finset (EdgeToken n)) : Finset (EdgeCoins n) :=
  Finset.univ.filter fun ω : EdgeCoins n => ∀ e ∈ Miss, ω e ≠ 0

/-- Exact product identity: `16 ^ Miss.card * (avoidingCoins Miss).card = 15 ^ Miss.card * |EdgeCoins n|`. -/
theorem sixteen_pow_mul_avoidingCoins_card {n : ℕ} (Miss : Finset (EdgeToken n)) :
    16 ^ Miss.card * (avoidingCoins Miss).card =
      15 ^ Miss.card * Fintype.card (EdgeCoins n) := by
  let S_e : EdgeToken n → Finset (Fin 16) := fun e =>
    if e ∈ Miss then (Finset.univ : Finset (Fin 16)).erase 0 else Finset.univ
  have heq : avoidingCoins Miss = Fintype.piFinset S_e := by
    ext ω
    simp only [avoidingCoins, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      S_e]
    constructor
    · intro hav e
      by_cases he : e ∈ Miss
      · simp [he, hav e he]
      · simp [he]
    · intro hpi e he
      have h := hpi e
      simp [he] at h
      exact h
  have hcard_Se : ∀ e : EdgeToken n, (S_e e).card = if e ∈ Miss then 15 else 16 := by
    intro e
    dsimp [S_e]
    split_ifs <;> decide
  rw [heq, Fintype.card_piFinset]
  simp_rw [hcard_Se, Finset.prod_ite]
  have hcomp : (Finset.univ.filter (fun e : EdgeToken n => e ∉ Miss)).card + Miss.card =
      Fintype.card (EdgeToken n) := by
    have h1 : Finset.univ.filter (fun e : EdgeToken n => e ∉ Miss) = Finset.univ \ Miss := by
      ext e; simp
    rw [h1, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Miss), Finset.card_univ]
  simp only [Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    16 ^ Miss.card * (15 ^ Miss.card * 16 ^ (Finset.univ.filter (fun e => e ∉ Miss)).card)
        = 15 ^ Miss.card * (16 ^ ((Finset.univ.filter (fun e => e ∉ Miss)).card + Miss.card)) := by
        rw [Nat.pow_add]; ring
    _ = 15 ^ Miss.card * Fintype.card (EdgeCoins n) := by
        rw [hcomp]; simp [EdgeCoins]

/-- **`ACS '22` Non-Edge Compression Lemma (`acs22_nonEdge_compression_bound`):**
Whenever `12 * B ≤ Miss.card` (using `2 * 15^12 < 16^12`), at most a `< 2^{-B}` fraction of
`EdgeCoins n` avoids all edges in `Miss`:
`2 ^ B * (avoidingCoins Miss).card < Fintype.card (EdgeCoins n)`. -/
theorem acs22_nonEdge_compression_bound {n B : ℕ} {Miss : Finset (EdgeToken n)}
    (hB : 0 < B) (hcard : 12 * B ≤ Miss.card) :
    2 ^ B * (avoidingCoins Miss).card < Fintype.card (EdgeCoins n) := by
  rcases Finset.exists_subset_card_eq hcard with ⟨Miss₀, hsub, hcard₀⟩
  have hav_le : (avoidingCoins Miss).card ≤ (avoidingCoins Miss₀).card := by
    refine Finset.card_le_card fun ω hω => ?_
    simp only [avoidingCoins, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact fun e he => hω e (hsub he)
  have h15_16 : 2 * 15 ^ 12 < 16 ^ 12 := by norm_num
  have hpowB : (2 * 15 ^ 12) ^ B < (16 ^ 12) ^ B :=
    Nat.pow_lt_pow_left h15_16 (Nat.ne_of_gt hB)
  have hpow_exp : 2 ^ B * 15 ^ (12 * B) < 16 ^ (12 * B) := by
    calc
      2 ^ B * 15 ^ (12 * B) = 2 ^ B * (15 ^ 12) ^ B := by rw [← Nat.pow_mul]
      _ = (2 * 15 ^ 12) ^ B := by rw [Nat.mul_pow]
      _ < (16 ^ 12) ^ B := hpowB
      _ = 16 ^ (12 * B) := by rw [← Nat.pow_mul]
  have hid := sixteen_pow_mul_avoidingCoins_card Miss₀
  rw [hcard₀] at hid
  have hΩ_pos : 0 < Fintype.card (EdgeCoins n) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  have h16_pos : 0 < 16 ^ (12 * B) := Nat.pow_pos (by omega)
  have hmul :
      16 ^ (12 * B) * (2 ^ B * (avoidingCoins Miss₀).card) <
        16 ^ (12 * B) * Fintype.card (EdgeCoins n) := by
    calc
      16 ^ (12 * B) * (2 ^ B * (avoidingCoins Miss₀).card)
          = 2 ^ B * (16 ^ (12 * B) * (avoidingCoins Miss₀).card) := by ring
      _ = (2 ^ B * 15 ^ (12 * B)) * Fintype.card (EdgeCoins n) := by rw [hid]; ring
      _ < 16 ^ (12 * B) * Fintype.card (EdgeCoins n) :=
          Nat.mul_lt_mul_of_pos_right hpow_exp hΩ_pos
  have hlt₀ : 2 ^ B * (avoidingCoins Miss₀).card < Fintype.card (EdgeCoins n) :=
    Nat.lt_of_mul_lt_mul_left hmul
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ B) hav_le) hlt₀

/-- Edge tokens in `EdgeToken n` incident to vertex `v : Fin n`. -/
def incTokens {n : ℕ} (v : Fin n) : Finset (EdgeToken n) :=
  Finset.univ.filter fun e : EdgeToken n => e.1.1 = v ∨ e.1.2 = v

/-- Number of edges in `E : Finset (EdgeToken n)` incident to `v : Fin n`. -/
def tokenDeg {n : ℕ} (E : Finset (EdgeToken n)) (v : Fin n) : ℕ :=
  (E.filter fun e : EdgeToken n => e.1.1 = v ∨ e.1.2 = v).card

/-- `tokenDeg E v` coincides identically with `(edgeSetGraph E).degree v`. -/
theorem edgeSetGraph_degree_eq_tokenDeg {n : ℕ} (E : Finset (EdgeToken n)) (v : Fin n) :
    (edgeSetGraph E).degree v = tokenDeg E v := by
  rw [← (edgeSetGraph E).card_neighborFinset_eq_degree v]
  unfold tokenDeg
  refine Finset.card_bij
    (fun (u : Fin n) (hu : u ∈ (edgeSetGraph E).neighborFinset v) =>
      have hne : u ≠ v := ((edgeSetGraph E).ne_of_adj
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)).symm
      if hlt : u < v then ⟨(u, v), hlt⟩
      else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩)
    ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨e, heE, hconn⟩
    dsimp only
    split_ifs with hlt
    · rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; exact lt_asymm e.2 (by simpa [h1, h2] using hlt)
      · have he_eq : (⟨(u, v), hlt⟩ : EdgeToken n) = e := Subtype.ext (Prod.ext h1.symm h2.symm)
        rw [he_eq]
        exact Finset.mem_filter.mpr ⟨heE, Or.inr h2⟩
    · rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hne : u ≠ v := by rw [← h2, ← h1]; exact (ne_of_lt e.2).symm
        have he_eq : (⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩ : EdgeToken n) = e :=
          Subtype.ext (Prod.ext h1.symm h2.symm)
        rw [he_eq]
        exact Finset.mem_filter.mpr ⟨heE, Or.inl h1⟩
      · exfalso
        have hlt' : u < v := by simpa [h1, h2] using e.2
        exact hlt hlt'
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    split_ifs at heq with h1 h2 h2
    · exact (Prod.mk.inj (Subtype.ext_iff.mp heq)).1
    · have hv := (Prod.mk.inj (Subtype.ext_iff.mp heq)).1
      exfalso; exact (ne_of_lt h1) hv
    · have hv := (Prod.mk.inj (Subtype.ext_iff.mp heq)).1
      exfalso; exact (ne_of_lt h2) hv.symm
    · exact (Prod.mk.inj (Subtype.ext_iff.mp heq)).2
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, h1 | h2⟩
    · refine ⟨e.1.2, ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        exact ⟨e, heE, Or.inl ⟨h1, rfl⟩⟩
      · have hnot : ¬ e.1.2 < v := not_lt.mpr (le_of_lt (h1 ▸ e.2))
        dsimp only
        by_cases hlt : e.1.2 < v
        · exact (hnot hlt).elim
        · simp only [hlt, ↓reduceDIte]
          exact Subtype.ext (Prod.ext h1.symm rfl)
    · refine ⟨e.1.1, ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        exact ⟨e, heE, Or.inr ⟨rfl, h2⟩⟩
      · have hlt : e.1.1 < v := h2 ▸ e.2
        dsimp only
        simp only [hlt, ↓reduceDIte]
        exact Subtype.ext (Prod.ext rfl h2.symm)

/-- For disjoint `E_A, E_B : Finset (EdgeToken n)`, `tokenDeg (E_A ∪ E_B) v = tokenDeg E_A v + tokenDeg E_B v`. -/
theorem tokenDeg_union_disjoint {n : ℕ} {E_A E_B : Finset (EdgeToken n)}
    (hdisj : Disjoint E_A E_B) (v : Fin n) :
    tokenDeg (E_A ∪ E_B) v = tokenDeg E_A v + tokenDeg E_B v := by
  unfold tokenDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)]

/-- Every vertex `v : Fin n` (`n ≥ 1`) has `(incTokens v).card = n - 1`. -/
theorem incTokens_card_eq_pred {n : ℕ} (v : Fin n) :
    (incTokens v).card = n - 1 := by
  have htop : edgeSetGraph (Finset.univ : Finset (EdgeToken n)) = ⊤ := by
    ext u w
    simp only [edgeSetGraph, Finset.mem_univ, true_and, SimpleGraph.top_adj]
    constructor
    · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ne_of_lt e.2
      · exact (ne_of_lt e.2).symm
    · intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨⟨(u, w), hlt⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨(w, u), hgt⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hdeg := edgeSetGraph_degree_eq_tokenDeg (Finset.univ : Finset (EdgeToken n)) v
  have hcongr := simpleGraph_degree_congr htop v
  rw [hcongr] at hdeg
  unfold tokenDeg at hdeg
  unfold incTokens
  rw [← hdeg, ← (⊤ : SimpleGraph (Fin n)).card_neighborFinset_eq_degree v]
  have hnb : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext u
    simp [eq_comm]
  rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- Exact handshaking sum over any subset `E : Finset (EdgeToken n)`:
`∑ v : Fin n, tokenDeg E v = 2 * E.card`. -/
theorem sum_tokenDeg_eq_two_mul_card {n : ℕ} (E : Finset (EdgeToken n)) :
    ∑ v : Fin n, tokenDeg E v = 2 * E.card := by
  unfold tokenDeg
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hpair : ∀ e : EdgeToken n,
      (∑ x : Fin n, if e.1.1 = x ∨ e.1.2 = x then 1 else 0) = 2 := by
    intro e
    have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    have hset : (Finset.univ.filter fun x : Fin n => e.1.1 = x ∨ e.1.2 = x) =
        ({e.1.1, e.1.2} : Finset (Fin n)) := by
      ext x
      simp [eq_comm]
    rw [← Finset.card_filter, hset, Finset.card_pair hne]
  simp_rw [hpair, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Exponential moment identity for `tokenDeg (coinEdgeSet ω) v`:
`16 ^ (incTokens v).card * ∑ ω : EdgeCoins n, 2 ^ (tokenDeg (coinEdgeSet ω) v) =
  17 ^ (incTokens v).card * |EdgeCoins n|`. -/
theorem sixteen_pow_mul_exp_moment_tokenDeg {n : ℕ} (v : Fin n) :
    16 ^ (incTokens v).card *
        (∑ ω : EdgeCoins n, 2 ^ tokenDeg (coinEdgeSet ω) v) =
      17 ^ (incTokens v).card * Fintype.card (EdgeCoins n) := by
  let f : EdgeToken n → Fin 16 → ℕ := fun e c =>
    if e ∈ incTokens v ∧ c = 0 then 2 else 1
  have hterm : ∀ ω : EdgeCoins n,
      (∏ e : EdgeToken n, f e (ω e)) = 2 ^ tokenDeg (coinEdgeSet ω) v := by
    intro ω
    dsimp [f]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    unfold tokenDeg coinEdgeSet incTokens
    congr 1
    congr 1
    ext e
    simp [and_comm]
  have hsum_f : ∀ e : EdgeToken n, (∑ c : Fin 16, f e c) = if e ∈ incTokens v then 17 else 16 := by
    intro e
    by_cases he : e ∈ incTokens v
    · dsimp [f]; simp only [he, true_and]; decide
    · dsimp [f]; simp [he]
  have hprod_sum :
      (∑ ω : EdgeCoins n, 2 ^ tokenDeg (coinEdgeSet ω) v) =
        ∏ e : EdgeToken n, (if e ∈ incTokens v then 17 else 16) := by
    simp_rw [← hterm]
    rw [← Fintype.prod_sum f]
    exact Finset.prod_congr rfl fun e _ => hsum_f e
  rw [hprod_sum, Finset.prod_ite]
  simp only [Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcomp :
      (Finset.univ.filter (fun e : EdgeToken n => e ∉ incTokens v)).card + (incTokens v).card =
        Fintype.card (EdgeToken n) := by
    have h1 : Finset.univ.filter (fun e : EdgeToken n => e ∉ incTokens v) =
        Finset.univ \ incTokens v := by
      ext e; simp
    rw [h1, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  calc
    16 ^ (incTokens v).card *
        (17 ^ (incTokens v).card *
          16 ^ (Finset.univ.filter (fun e : EdgeToken n => e ∉ incTokens v)).card)
        = 17 ^ (incTokens v).card *
            16 ^ ((Finset.univ.filter (fun e : EdgeToken n => e ∉ incTokens v)).card +
              (incTokens v).card) := by
        rw [Nat.pow_add]; ring
    _ = 17 ^ (incTokens v).card * Fintype.card (EdgeCoins n) := by
        rw [hcomp]; simp [EdgeCoins]

/-- Inductive exponential domination: for all `t ≥ 55`, `8 * t * 7 ^ t ≤ 8 ^ t`. -/
theorem eight_mul_t_mul_seven_pow_le_eight_pow {t : ℕ} (ht : 55 ≤ t) :
    8 * t * 7 ^ t ≤ 8 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 7 * (k + 1) ≤ 8 * k := by omega
    calc
      8 * (k + 1) * 7 ^ (k + 1) = 8 * (7 * (k + 1)) * 7 ^ k := by rw [Nat.pow_succ]; ring
      _ ≤ 8 * (8 * k) * 7 ^ k :=
          Nat.mul_le_mul_right (7 ^ k) (Nat.mul_le_mul_left 8 hstep)
      _ = 8 * (8 * k * 7 ^ k) := by ring
      _ ≤ 8 * 8 ^ k := Nat.mul_le_mul_left 8 ih
      _ = 8 ^ (k + 1) := by rw [Nat.pow_succ]; ring

/-- Subset of `EdgeCoins (8 * t)` producing graphs of maximum degree `≤ t`. -/
def goodCoins (t : ℕ) : Finset (EdgeCoins (8 * t)) :=
  Finset.univ.filter fun ω : EdgeCoins (8 * t) =>
    ∀ v : Fin (8 * t), tokenDeg (coinEdgeSet ω) v ≤ t

/-- **Degree-Concentration Lemma (`acs22_goodCoins_at_least_half`):**
For every `t ≥ 55`, at least half of all configurations in `EdgeCoins (8 * t)` have maximum degree
`≤ t` (`Fintype.card (EdgeCoins (8 * t)) ≤ 2 * (goodCoins t).card`). -/
theorem acs22_goodCoins_at_least_half {t : ℕ} (ht : 55 ≤ t) :
    Fintype.card (EdgeCoins (8 * t)) ≤ 2 * (goodCoins t).card := by
  let Ω := Fintype.card (EdgeCoins (8 * t))
  let BadV : Fin (8 * t) → Finset (EdgeCoins (8 * t)) := fun v =>
    Finset.univ.filter fun ω : EdgeCoins (8 * t) => t + 1 ≤ tokenDeg (coinEdgeSet ω) v
  have hsingle : ∀ v : Fin (8 * t), 2 * 8 ^ t * (BadV v).card ≤ 7 ^ t * Ω := by
    intro v
    have hcard_inc : (incTokens v).card = 8 * t - 1 := incTokens_card_eq_pred v
    have hmarkov :
        2 ^ (t + 1) * (BadV v).card ≤
          ∑ ω : EdgeCoins (8 * t), 2 ^ tokenDeg (coinEdgeSet ω) v := by
      calc
        2 ^ (t + 1) * (BadV v).card = ∑ _ω ∈ BadV v, 2 ^ (t + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ ω ∈ BadV v, 2 ^ tokenDeg (coinEdgeSet ω) v := by
            refine Finset.sum_le_sum fun ω hω => ?_
            simp only [BadV, Finset.mem_filter, Finset.mem_univ, true_and] at hω
            exact Nat.pow_le_pow_right (by omega) hω
        _ ≤ ∑ ω : EdgeCoins (8 * t), 2 ^ tokenDeg (coinEdgeSet ω) v :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hexp := sixteen_pow_mul_exp_moment_tokenDeg v
    rw [hcard_inc] at hexp
    have h16_split : 16 ^ (8 * t) = 16 * 16 ^ (8 * t - 1) := by
      have hpos : 8 * t = (8 * t - 1) + 1 := by omega
      conv_lhs => rw [hpos, Nat.pow_succ]
      ring
    have h17_split : 16 * 17 ^ (8 * t - 1) ≤ 17 ^ (8 * t) := by
      have hpos : 8 * t = (8 * t - 1) + 1 := by omega
      conv_rhs => rw [hpos, Nat.pow_succ]
      have h16_17 : 16 ≤ 17 := by omega
      calc
        16 * 17 ^ (8 * t - 1) ≤ 17 * 17 ^ (8 * t - 1) :=
            Nat.mul_le_mul_right _ h16_17
        _ = 17 ^ (8 * t - 1) * 17 := by ring
    have hstep1 :
        16 ^ (8 * t) * (2 ^ (t + 1) * (BadV v).card) ≤ 17 ^ (8 * t) * Ω := by
      calc
        16 ^ (8 * t) * (2 ^ (t + 1) * (BadV v).card)
            ≤ 16 ^ (8 * t) * (∑ ω : EdgeCoins (8 * t), 2 ^ tokenDeg (coinEdgeSet ω) v) :=
            Nat.mul_le_mul_left _ hmarkov
        _ = 16 * (16 ^ (8 * t - 1) *
              (∑ ω : EdgeCoins (8 * t), 2 ^ tokenDeg (coinEdgeSet ω) v)) := by
            rw [h16_split]; ring
        _ = (16 * 17 ^ (8 * t - 1)) * Ω := by rw [hexp]; ring
        _ ≤ 17 ^ (8 * t) * Ω := Nat.mul_le_mul_right Ω h17_split
    have hbase47 : 4 * 17 ^ 8 ≤ 7 * 16 ^ 8 := by norm_num
    have hpow47 : 4 ^ t * 17 ^ (8 * t) ≤ 7 ^ t * 16 ^ (8 * t) := by
      calc
        4 ^ t * 17 ^ (8 * t) = (4 * 17 ^ 8) ^ t := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ (7 * 16 ^ 8) ^ t := Nat.pow_le_pow_left hbase47 t
        _ = 7 ^ t * 16 ^ (8 * t) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    have h4_2 : 4 ^ t * 2 ^ (t + 1) = 2 * 8 ^ t := by
      calc
        4 ^ t * 2 ^ (t + 1) = 2 * (4 ^ t * 2 ^ t) := by rw [Nat.pow_succ]; ring
        _ = 2 * (4 * 2) ^ t := by rw [← Nat.mul_pow]
        _ = 2 * 8 ^ t := by norm_num
    have hmul16 :
        16 ^ (8 * t) * (2 * 8 ^ t * (BadV v).card) ≤ 16 ^ (8 * t) * (7 ^ t * Ω) := by
      calc
        16 ^ (8 * t) * (2 * 8 ^ t * (BadV v).card)
            = 4 ^ t * (16 ^ (8 * t) * (2 ^ (t + 1) * (BadV v).card)) := by
            rw [← h4_2]; ring
        _ ≤ 4 ^ t * (17 ^ (8 * t) * Ω) := Nat.mul_le_mul_left (4 ^ t) hstep1
        _ = (4 ^ t * 17 ^ (8 * t)) * Ω := by ring
        _ ≤ (7 ^ t * 16 ^ (8 * t)) * Ω := Nat.mul_le_mul_right Ω hpow47
        _ = 16 ^ (8 * t) * (7 ^ t * Ω) := by ring
    exact Nat.le_of_mul_le_mul_left hmul16 (Nat.pow_pos (by omega))
  let AllBad : Finset (EdgeCoins (8 * t)) := Finset.univ.biUnion BadV
  have hcomp_good : (goodCoins t).card + AllBad.card = Ω := by
    have hsdiff : goodCoins t = Finset.univ \ AllBad := by
      ext ω
      simp only [goodCoins, AllBad, BadV, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_biUnion, not_exists, not_le]
      constructor <;> intro h v
      · have hv := h v; omega
      · have hv := h v; omega
    rw [hsdiff]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ AllBad)
  have hall_le : 2 * AllBad.card ≤ Ω := by
    have hsum_bad :
        2 * 8 ^ t * AllBad.card ≤ (8 * t * 7 ^ t) * Ω := by
      calc
        2 * 8 ^ t * AllBad.card
            ≤ 2 * 8 ^ t * (∑ v : Fin (8 * t), (BadV v).card) :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ v : Fin (8 * t), 2 * 8 ^ t * (BadV v).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _v : Fin (8 * t), 7 ^ t * Ω := Finset.sum_le_sum fun v _ => hsingle v
        _ = (8 * t * 7 ^ t) * Ω := by simp [Nat.mul_assoc]
    have ht_dom := eight_mul_t_mul_seven_pow_le_eight_pow ht
    have h8 : 8 ^ t * (2 * AllBad.card) ≤ 8 ^ t * Ω := by
      calc
        8 ^ t * (2 * AllBad.card) = 2 * 8 ^ t * AllBad.card := by ring
        _ ≤ (8 * t * 7 ^ t) * Ω := hsum_bad
        _ ≤ 8 ^ t * Ω := Nat.mul_le_mul_right Ω ht_dom
    exact Nat.le_of_mul_le_mul_left h8 (Nat.pow_pos (by omega))
  omega

/-- **Markov Dense-Core Extraction (`acs22_markov_dense_core_extraction`):**
If `Miss : Finset (EdgeToken (8 * t))` (`t ≥ 1`) satisfies `Miss.card ≤ t ^ 2`, then the set of
vertices `Core := {v | tokenDeg Miss v ≤ t}` has cardinality strictly greater than `6 * t`
(in particular `2 * t + 2 ≤ Core.card`). -/
theorem acs22_markov_dense_core_extraction {t : ℕ} (ht : 1 ≤ t)
    {Miss : Finset (EdgeToken (8 * t))} (hmiss : Miss.card ≤ t ^ 2) :
    let Core := (Finset.univ : Finset (Fin (8 * t))).filter (fun v => tokenDeg Miss v ≤ t)
    6 * t < Core.card ∧ 2 * t + 2 ≤ Core.card := by
  intro Core
  let Heavy := (Finset.univ : Finset (Fin (8 * t))).filter (fun v => ¬ tokenDeg Miss v ≤ t)
  have hpart : Core.card + Heavy.card = 8 * t := by
    have h1 : Heavy = Finset.univ \ Core := by
      ext v; simp [Heavy, Core]
    rw [add_comm, h1, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Core),
      Finset.card_univ, Fintype.card_fin]
  have hheavy_sum : (t + 1) * Heavy.card ≤ 2 * t ^ 2 := by
    calc
      (t + 1) * Heavy.card = ∑ _v ∈ Heavy, (t + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ Heavy, tokenDeg Miss v := by
          refine Finset.sum_le_sum fun v hv => ?_
          simp only [Heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          omega
      _ ≤ ∑ v : Fin (8 * t), tokenDeg Miss v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * Miss.card := sum_tokenDeg_eq_two_mul_card Miss
      _ ≤ 2 * t ^ 2 := Nat.mul_le_mul_left 2 hmiss
  have hheavy_lt : Heavy.card < 2 * t := by
    by_contra hge
    have hle : 2 * t ≤ Heavy.card := not_lt.mp hge
    have hmul : (t + 1) * (2 * t) ≤ (t + 1) * Heavy.card := Nat.mul_le_mul_left (t + 1) hle
    nlinarith
  refine ⟨by omega, by omega⟩

/-- **Assadi–Chen–Sun (2022) Single-Pass Deterministic `(Δ + 1)`-Coloring `Ω(n²)` Space Theorem
(`acs22_det_singlePass_deltaPlusOne_omega_n_sq_space`):**
For every `t ≥ 55`, on `n = 8 * t` vertices with maximum degree `Δ = 2 * t` and `(Δ + 1) = 2 * t + 1`
colors, **every** deterministic single-pass streaming algorithm `A` that properly `(Δ + 1)`-colors
all duplicate-free streams of maximum degree `≤ Δ` satisfies:
`t ^ 2 < 12 * (S + 1)` (equivalently `n ^ 2 < 768 * (S + 1)`, i.e., `S = Ω(n²)` bits of single-pass
streaming space). -/
theorem acs22_det_singlePass_deltaPlusOne_omega_n_sq_space {t S : ℕ} (ht : 55 ≤ t)
    (A : DetSinglePassColorStreamAlgo (8 * t) (2 * t + 1) S)
    (hcorr : A.IsCorrectOnMaxDeg (2 * t)) :
    t ^ 2 < 12 * (S + 1) ∧ (8 * t) ^ 2 < 768 * (S + 1) := by
  have hmain : t ^ 2 < 12 * (S + 1) := by
    by_contra hle_space
    have hspace : 12 * (S + 1) ≤ t ^ 2 := not_lt.mp hle_space
    let Ω := Fintype.card (EdgeCoins (8 * t))
    have hΩ_pos : 0 < Ω := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
    have hgood := acs22_goodCoins_at_least_half ht
    let Fiber : Fin (2 ^ S) → Finset (EdgeCoins (8 * t)) := fun st =>
      (goodCoins t).filter fun ω => A.run (coinEdgeSet ω).toList = st
    have hsum_fibers : ∑ st : Fin (2 ^ S), (Fiber st).card = (goodCoins t).card := by
      have hbi : (Finset.univ : Finset (Fin (2 ^ S))).biUnion Fiber = goodCoins t := by
        ext ω
        simp [Fiber]
      rw [← hbi, Finset.card_biUnion]
      intro s₁ _ s₂ _ hne
      show Disjoint (Fiber s₁) (Fiber s₂)
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      simp only [Fiber, Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
    have hex_st : ∃ st : Fin (2 ^ S), Ω ≤ 2 ^ (S + 1) * (Fiber st).card := by
      by_contra hno
      simp only [not_exists, not_le] at hno
      have hsum_lt :
          ∑ st : Fin (2 ^ S), 2 ^ (S + 1) * (Fiber st).card <
            ∑ _st : Fin (2 ^ S), Ω := by
        refine Finset.sum_lt_sum_of_nonempty
          ⟨⟨0, Nat.pow_pos (by omega)⟩, Finset.mem_univ _⟩ fun st _ => hno st
      rw [← Finset.mul_sum, hsum_fibers] at hsum_lt
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      have hpow_succ : 2 ^ (S + 1) * (goodCoins t).card = 2 ^ S * (2 * (goodCoins t).card) := by
        rw [Nat.pow_succ]; ring
      have hge : 2 ^ S * Ω ≤ 2 ^ (S + 1) * (goodCoins t).card := by
        rw [hpow_succ]
        exact Nat.mul_le_mul_left (2 ^ S) hgood
      omega
    rcases hex_st with ⟨st_star, hfiber_large⟩
    have hfiber_nonempty : (Fiber st_star).Nonempty := by
      apply Finset.card_pos.mp
      by_contra h0
      have hc0 : (Fiber st_star).card = 0 := by omega
      rw [hc0, mul_zero] at hfiber_large
      omega
    let Miss : Finset (EdgeToken (8 * t)) :=
      Finset.univ.filter fun e => ∀ ω ∈ Fiber st_star, e ∉ coinEdgeSet ω
    have hsub_av : Fiber st_star ⊆ avoidingCoins Miss := by
      intro ω hω
      simp only [avoidingCoins, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e heM
      simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and] at heM
      have hnot := heM ω hω
      simpa [coinEdgeSet] using hnot
    have hmiss_lt : Miss.card < 12 * (S + 1) := by
      by_contra hgeM
      have hleM : 12 * (S + 1) ≤ Miss.card := not_lt.mp hgeM
      have hcomp := acs22_nonEdge_compression_bound (B := S + 1) (by omega) hleM
      have hfib_le : 2 ^ (S + 1) * (Fiber st_star).card ≤ 2 ^ (S + 1) * (avoidingCoins Miss).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub_av)
      omega
    have hmiss_le_t2 : Miss.card ≤ t ^ 2 := le_trans (le_of_lt hmiss_lt) hspace
    let Core : Finset (Fin (8 * t)) :=
      Finset.univ.filter fun v => tokenDeg Miss v ≤ t
    have hcore_size : 2 * t + 2 ≤ Core.card :=
      (acs22_markov_dense_core_extraction (by omega) hmiss_le_t2).2
    let E_Bob : Finset (EdgeToken (8 * t)) :=
      Miss.filter fun e => e.1.1 ∈ Core ∧ e.1.2 ∈ Core
    let χ_star : Fin (8 * t) → Fin (2 * t + 1) :=
      A.decode (E_Bob.toList.foldl A.step st_star)
    have hrun_ω : ∀ ω ∈ Fiber st_star,
        IsProperGraphColoring (edgeSetGraph (coinEdgeSet ω ∪ E_Bob)) (2 * t + 1) χ_star := by
      intro ω hω
      have hdisj : Disjoint (coinEdgeSet ω) E_Bob := by
        rw [Finset.disjoint_left]
        intro e heω heB
        have heM : e ∈ Miss := (Finset.mem_filter.mp heB).1
        simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and] at heM
        exact heM ω hω heω
      have ⟨hnodup, hgraph⟩ := stream_append_disjoint_toList hdisj
      have hdeg_le : ∀ v : Fin (8 * t),
          (streamGraph ((coinEdgeSet ω).toList ++ E_Bob.toList)).degree v ≤ 2 * t := by
        intro v
        rw [simpleGraph_degree_congr hgraph v, edgeSetGraph_degree_eq_tokenDeg,
          tokenDeg_union_disjoint hdisj]
        have hω_good : tokenDeg (coinEdgeSet ω) v ≤ t := by
          have hg : ω ∈ goodCoins t := (Finset.mem_filter.mp hω).1
          simp only [goodCoins, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          exact hg v
        have hBob_le : tokenDeg E_Bob v ≤ t := by
          by_cases hvC : v ∈ Core
          · have hsubB : E_Bob ⊆ Miss := Finset.filter_subset _ _
            have hleM : tokenDeg E_Bob v ≤ tokenDeg Miss v :=
              Finset.card_le_card (Finset.filter_subset_filter _ hsubB)
            have hv_le : tokenDeg Miss v ≤ t := (Finset.mem_filter.mp hvC).2
            exact le_trans hleM hv_le
          · have h0 : tokenDeg E_Bob v = 0 := by
              unfold tokenDeg
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e heB hinc
              have hboth := (Finset.mem_filter.mp heB).2
              rcases hinc with rfl | rfl
              · exact hvC hboth.1
              · exact hvC hboth.2
            omega
        omega
      have hprop := hcorr ((coinEdgeSet ω).toList ++ E_Bob.toList) hnodup hdeg_le
      rw [hgraph] at hprop
      have hout_eq : A.output ((coinEdgeSet ω).toList ++ E_Bob.toList) = χ_star := by
        unfold DetSinglePassColorStreamAlgo.output DetSinglePassColorStreamAlgo.run χ_star
        rw [List.foldl_append]
        have hst : (coinEdgeSet ω).toList.foldl A.step A.init = st_star :=
          (Finset.mem_filter.mp hω).2
        rw [hst]
      rwa [hout_eq] at hprop
    have hinj_core : Set.InjOn χ_star Core := by
      intro u hu v hv heq
      by_contra huv
      have htok :
          ∃ e : EdgeToken (8 * t), e.1.1 ∈ Core ∧ e.1.2 ∈ Core ∧ e.Connects u v := by
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact ⟨⟨(u, v), hlt⟩, hu, hv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨(v, u), hgt⟩, hv, hu, Or.inr ⟨rfl, rfl⟩⟩
      rcases htok with ⟨e_uv, he1, he2, hconn⟩
      by_cases heM : e_uv ∈ Miss
      · rcases hfiber_nonempty with ⟨ω₀, hω₀⟩
        have heB : e_uv ∈ E_Bob := Finset.mem_filter.mpr ⟨heM, he1, he2⟩
        have hadj : (edgeSetGraph (coinEdgeSet ω₀ ∪ E_Bob)).Adj u v :=
          ⟨e_uv, Finset.mem_union_right _ heB, hconn⟩
        exact hrun_ω ω₀ hω₀ hadj heq
      · simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          not_not] at heM
        rcases heM with ⟨ω₁, hω₁, he_in⟩
        have hadj : (edgeSetGraph (coinEdgeSet ω₁ ∪ E_Bob)).Adj u v :=
          ⟨e_uv, Finset.mem_union_left _ he_in, hconn⟩
        exact hrun_ω ω₁ hω₁ hadj heq
    have hcard_le : Core.card ≤ 2 * t + 1 := by
      calc
        Core.card = (Core.image χ_star).card := (Finset.card_image_of_injOn hinj_core).symm
        _ ≤ Fintype.card (Fin (2 * t + 1)) := Finset.card_le_univ _
        _ = 2 * t + 1 := Fintype.card_fin _
    omega
  refine ⟨hmain, ?_⟩
  nlinarith

/-! ## Section 3: Randomized `Õ(n)` Contrast, `2`-Pass `O(Δ²)` Redemption, & `MPC` Corollaries -/

/-- **Single-Pass Streaming Deterministic `Ω(n²)` vs. Randomized `Õ(n)` Separation
(`rand_singlePass_palette_sparsification_space_separation`):**
At scale `n = 8 * t` (`t ≥ 55`, `Δ = 2 * t`), every deterministic single-pass `(Δ + 1)`-coloring
algorithm requires `S` bits with `t^2 < 12 * (S + 1)` (`S ≥ t^2 / 12`), whereas single-pass
randomized palette sparsification with list size `s₀` buffers at most `(n * s₀^2) / 2 = 4 * t * s₀^2`
expected conflict edges (strictly smaller than the deterministic lower bound `t^2 / 12` whenever
`48 * s₀^2 < t`, i.e. for all logarithmic list budgets `s₀ = O(log n)` at large `t`). -/
theorem rand_singlePass_palette_sparsification_space_separation {t S s₀ : ℕ}
    (ht : 55 ≤ t) (hlog_regime : 48 * s₀ ^ 2 < t)
    (A : DetSinglePassColorStreamAlgo (8 * t) (2 * t + 1) S)
    (hcorr : A.IsCorrectOnMaxDeg (2 * t))
    (G : SimpleGraph (Fin (8 * t))) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin (8 * t), G.degree v ≤ 2 * t) :
    let s : Fin (8 * t) → ℕ := fun _ => s₀
    let Ω := Fintype.card (AsymListSample (8 * t) (2 * t + 1) s)
    ((∑ ω : AsymListSample (8 * t) (2 * t + 1) s,
        (conflictEdges G (sampledLists ω)).card : ℕ) : ℚ) / (Ω : ℚ) <
      ((S : ℚ) + 1) := by
  intro s Ω
  have hdet := (acs22_det_singlePass_deltaPlusOne_omega_n_sq_space ht A hcorr).1
  have hrand := symmetric_expected_conflict_edges_le G hdeg s₀
  have hlt_nat : 4 * t * s₀ ^ 2 * 12 < t ^ 2 := by nlinarith
  have hlt_q : (4 : ℚ) * (t : ℚ) * ((s₀ : ℚ) ^ 2) < ((t : ℚ) ^ 2) / 12 := by
    have hq : (4 : ℚ) * (t : ℚ) * ((s₀ : ℚ) ^ 2) * 12 < ((t : ℚ) ^ 2) := by exact_mod_cast hlt_nat
    linarith
  have hdet_q : ((t : ℚ) ^ 2) / 12 < (S : ℚ) + 1 := by
    have hq : ((t : ℚ) ^ 2) < 12 * ((S : ℚ) + 1) := by exact_mod_cast hdet
    linarith
  have heq_rhs : ((8 * t : ℕ) : ℚ) * ((s₀ : ℚ) ^ 2) / 2 = (4 : ℚ) * (t : ℚ) * ((s₀ : ℚ) ^ 2) := by
    push_cast; ring
  calc
    ((∑ ω : AsymListSample (8 * t) (2 * t + 1) s,
        (conflictEdges G (sampledLists ω)).card : ℕ) : ℚ) / (Ω : ℚ)
        ≤ ((8 * t : ℕ) : ℚ) * ((s₀ : ℚ) ^ 2) / 2 := hrand
    _ = (4 : ℚ) * (t : ℚ) * ((s₀ : ℚ) ^ 2) := heq_rhs
    _ < ((t : ℚ) ^ 2) / 12 := hlt_q
    _ < (S : ℚ) + 1 := hdet_q

/-- Subgraph of monochromatic edges of `G` under a coarse Pass-1 `q₁`-coloring `C₁ : Fin n → Fin q₁`. -/
def monoSubgraph {n q₁ : ℕ} (G : SimpleGraph (Fin n)) (C₁ : Fin n → Fin q₁) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ C₁ u = C₁ v
  symm := ⟨fun _ _ ⟨hadj, heq⟩ => ⟨hadj.symm, heq.symm⟩⟩
  loopless := ⟨fun v ⟨hadj, _⟩ => G.loopless.irrefl v hadj⟩

/-- Bijective product color encoding `(c₁, c₂) ↦ c₁ * q₂ + c₂ ∈ Fin (q₁ * q₂)`. -/
def prodColor {q₁ q₂ : ℕ} (c₁ : Fin q₁) (c₂ : Fin q₂) : Fin (q₁ * q₂) :=
  ⟨c₁.1 * q₂ + c₂.1, by
    calc
      c₁.1 * q₂ + c₂.1 < c₁.1 * q₂ + q₂ := Nat.add_lt_add_left c₂.2 _
      _ = (c₁.1 + 1) * q₂ := by ring
      _ ≤ q₁ * q₂ := Nat.mul_le_mul_right q₂ c₁.2⟩

/-- **`ACS '22` Two-Pass Deterministic Product-Refinement Theorem
(`acs22_twoPass_product_refinement_proper_coloring`):**
If Pass 1 finds a coarse `q₁`-coloring `C₁` (`q₁ = O(Δ)`) with `O(n)` monochromatic edges and
Pass 2 properly `q₂`-colors `monoSubgraph G C₁` (`q₂ = Δ + 1`), then `v ↦ prodColor (C₁ v) (C₂ v)`
is a proper `(q₁ * q₂)`-coloring (`O(Δ²)` colors) of the entire graph `G`. -/
theorem acs22_twoPass_product_refinement_proper_coloring {n q₁ q₂ : ℕ}
    (G : SimpleGraph (Fin n)) (C₁ : Fin n → Fin q₁) (C₂ : Fin n → Fin q₂)
    (hmono : IsProperGraphColoring (monoSubgraph G C₁) q₂ C₂) :
    IsProperGraphColoring G (q₁ * q₂) (fun v => prodColor (C₁ v) (C₂ v)) := by
  intro u v hadj heq
  have hval : (C₁ u).1 * q₂ + (C₂ u).1 = (C₁ v).1 * q₂ + (C₂ v).1 := congrArg Fin.val heq
  have hq₂ : 0 < q₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) (C₂ u).2
  have hc₁ : C₁ u = C₁ v := by
    apply Fin.ext
    have hdiv := congrArg (· / q₂) hval
    rw [Nat.mul_comm (C₁ u).1 q₂, Nat.mul_add_div hq₂, Nat.div_eq_of_lt (C₂ u).2, Nat.add_zero,
      Nat.mul_comm (C₁ v).1 q₂, Nat.mul_add_div hq₂, Nat.div_eq_of_lt (C₂ v).2,
      Nat.add_zero] at hdiv
    exact hdiv
  have hc₂ : C₂ u = C₂ v := by
    apply Fin.ext
    have hmod := congrArg (· % q₂) hval
    rw [Nat.mul_comm (C₁ u).1 q₂, Nat.mul_add_mod, Nat.mod_eq_of_lt (C₂ u).2,
      Nat.mul_comm (C₁ v).1 q₂, Nat.mul_add_mod, Nat.mod_eq_of_lt (C₂ v).2] at hmod
    exact hmod
  exact hmono ⟨hadj, hc₁⟩ hc₂

/-- Color-bucket vertex set `colorBucket L c := {v | c ∈ L v}` routed to machine `c` in `MPC` /
sublinear pair-query palette sparsification (`Assadi–Yazdanyar '26`). -/
def colorBucket {n q : ℕ} (L : PaletteLists n q) (c : Fin q) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => c ∈ L v

/-- **`MPC` & Sublinear Query Color-Bucket Conservation (`ay26_mpc_bucket_load_and_cover`):**
1. Total routed vertex-color messages across all `q` buckets equals `∑_v |L(v)|` (`O(n log n)`);
2. Every conflict edge `(u, v) ∈ conflictEdges G L` co-resides inside at least one shared color
   bucket `colorBucket L c`. -/
theorem ay26_mpc_bucket_load_and_cover {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : PaletteLists n q) :
    (∑ c : Fin q, (colorBucket L c).card = ∑ v : Fin n, (L v).card) ∧
    (∀ e ∈ conflictEdges G L, ∃ c : Fin q, e.1 ∈ colorBucket L c ∧ e.2 ∈ colorBucket L c) := by
  constructor
  · unfold colorBucket
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp
  · intro e he
    simp only [conflictEdges, Finset.mem_filter, Finset.not_disjoint_iff] at he
    rcases he.2 with ⟨c, hc1, hc2⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩⟩

end PNP.SublinearColoringDetVsRandSeparationCore
