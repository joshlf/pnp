/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Feige06GR08SublinearDegreeChasmCore
import PNP.GRS11SublinearStarMomentBoundsCore

/-!
# Sublinear-Time Triangle & `k`-Clique Counting (`ELRS '17` & `ERS '20`)

This module formalizes sublinear-time approximate triangle counting (`Eden–Levi–Ron–Seshadhri '17`,
*SIAM J. Comput.* 46(5):1603–1646, 2017, `doi:10.1137/15M1054389`) and its `k`-clique
generalization (`Eden–Ron–Seshadhri '20`, *SIAM J. Comput.* 49(4):747–771, 2020,
`doi:10.1137/18M1176701`) in the general-graph query model (degree + neighbor + pair queries):

1. **Exact `k`-Cliques & Canonical Out-Star Orientation Decomposition (`Section 1`):**
   - Defines `IsClique G S`, `kCliques G k`, `cliqueCount G k`, and `triangleCount G = cliqueCount G 3`.
   - Proves that every non-empty vertex subset has a unique `degLt`-minimum element and establishes
     the **exact canonical out-star clique partition (`ers20_canonical_out_clique_partition`)**:
     `cliqueCount G k = ∑ u : Fin n, outCliqueCountAt G k u` (`1 ≤ k`), specializing at `k = 3`
     to `ELRS '17`'s exact out-wedge triangle identity (`elrs17_out_wedge_triangle_identity`).
   - Proves exact clique counts for `emptyGraph n`, `hiddenCliqueGraph S` (`C(|S|, k)`), and
     disjoint-union additivity `cliqueCount (G₁ ⊔ G₂) k = cliqueCount G₁ k + cliqueCount G₂ k`
     for all `2 ≤ k`.

2. **Universal Canonical Out-Degree Arboricity Bounds (`Section 2`):**
   - Consumes `outDeg_mul_succ_le_two_mul_numEdges` (`d^+(u) (d^+(u) + 1) ≤ 2m`, hence
     `d^+(u) < √(2m)`) together with a pure-`ℚ`/`ℕ` Cauchy–Schwarz lemma to prove:
     * **`ELRS '17` Out-Wedge & Triangle Bound (`elrs17_out_wedges_bound`):**
       `(2 * outWedges G)^2 ≤ 2 * m^3` and `(2 * triangleCount G)^2 ≤ 2 * m^3`;
     * **`ERS '20` General `k`-Clique Bound (`ers20_kclique_m_pow_half_k_bound`):**
       `((k - 1)! * cliqueCount G k)^2 ≤ m^2 * (2m)^{k - 2}`, yielding `C_k^2 ≤ m^k` for `k ≥ 3`
       and automatic dominance `n / √m ≤ n / C_k^{1/k}` (`ers20_edge_sample_dominance`).

3. **Light/Heavy Oriented Edge-Sampled Estimators & Sublinear Query Bounds (`Section 3`):**
   - Using threshold `τ = Nat.sqrt (2 * m)`, proves BOTH `deg G u ≤ τ` for every light vertex AND
     `|heavyVerts G τ| ≤ τ` (`ers20_heavy_card_le_sqrt_two_m`), plus that every `k`-clique rooted at
     a heavy `degLt`-minimum vertex lies entirely inside `heavyVerts G τ`.
   - Proves **exact unbiasedness (`ers20_oriented_estimator_unbiased`)** and the **exact second-moment
     bound (`ers20_oriented_estimator_second_moment_bound`)** `(𝔼[X^2])^2 ≤ (2m)^k * C_k^2`, giving
     the exact `Õ(n / C_k^{1/k} + min(m, m^{k/2} / C_k))` query complexity (`Õ(n / t^{1/3} +
     min(m, m^{3/2} / t))` for triangles).

4. **Matching Lower Bounds & `3`-Regular `K_{3,3} ⊔ K_{3,3}` vs. `3 K_4` Pair-Query Necessity
   (`Sections 4–5`):**
   - Proves the `Ω(n / C_k^{1/k})` (`Ω(n / t^{1/3})`) hidden-clique lower bound
     (`ers20_hidden_clique_omega_n_div_ck_root`).
   - Constructs the exact `3`-regular `12`-vertex (`m = 18`) witness pair:
     **`K_{3,3} ⊔ K_{3,3}` (`0` triangles) vs. `3 K_4` (`12` triangles)** — proving identical
     `3`-regularity, identical 1-hop neighbor degrees, and identical `s`-star counts `ν_s` for ALL
     `s`, plus the generalized `r`-block `3`-regular `Ω(m)` lower bound (`m = 18 r ≤ 108 q`) and
     the `(d - 1)`-regular `K_{d,d} \ M` vs. `K_d ⊔ K_d` `O(1)` pair-query triangle-closing
     separation (`100%` vs. `0%` closed wedges).

## Prior-Art Credit & False-Friend Distinction

- Talya Eden, Amit Levi, Dana Ron, and C. Seshadhri, *Approximately Counting Triangles in Sublinear
  Time*, *SIAM Journal on Computing* 46(5):1603–1646, 2017, `doi:10.1137/15M1054389`.
- Talya Eden, Dana Ron, and C. Seshadhri, *On Approximating the Number of $k$-Cliques in Sublinear
  Time*, *SIAM Journal on Computing* 49(4):747–771, 2020, `doi:10.1137/18M1176701`.
- Explicitly credits and distinguishes non-sublinear external Lean 4 formalizations:
  * https://github.com/cslib-community/cslib-frontier (`CslibFrontier/Algorithms/ExactTriangle/*`
    and `WordRAM/ExactTriangle/*`: Word-RAM exact triangle detection/listing, NOT sublinear
    `(1 + ε)` triangle/`k`-clique query estimation);
  * https://github.com/google-deepmind/formal-papers
    (`PaperLib/Combinatorics/ExtremalGraphTheory/SparseTriangleCounting.lean` and
    `PaperLib/Combinatorics/SpectralGraph/TriangleCounting.lean`: extremal and spectral
    non-sublinear graph triangle bounds, NOT sublinear query algorithms).
-/

set_option autoImplicit false

namespace PNP.ELRS17ERS20SublinearCliqueCountCore

open scoped BigOperators
open PNP.Feige06GR08SublinearDegreeChasmCore
open PNP.GRS11SublinearStarMomentBoundsCore

/-! ## Section 1: Exact `k`-Cliques & Canonical Out-Star Decomposition -/

/-- Decidable predicate stating that vertex subset `S` forms a clique in `G`. -/
def IsClique {n : ℕ} (G : FinGraph n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true

/-- Decidability of `IsClique G S`. -/
instance instDecidableIsClique {n : ℕ} (G : FinGraph n) (S : Finset (Fin n)) :
    Decidable (IsClique G S) := by
  unfold IsClique
  infer_instance

/-- The finite set of all `k`-cliques (as `k`-element vertex subsets) in `G`. -/
def kCliques {n : ℕ} (G : FinGraph n) (k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter (fun S => IsClique G S)

/-- The exact number `C_k(G)` of `k`-cliques in `G`. -/
def cliqueCount {n : ℕ} (G : FinGraph n) (k : ℕ) : ℕ :=
  (kCliques G k).card

/-- The exact number `t(G) = C_3(G)` of triangles in `G`. -/
def triangleCount {n : ℕ} (G : FinGraph n) : ℕ :=
  cliqueCount G 3

/-- The `(k - 1)`-cliques inside the canonical out-neighborhood `N^+(u)` of `u`. -/
def outKCliquesAt {n : ℕ} (G : FinGraph n) (k : ℕ) (u : Fin n) : Finset (Finset (Fin n)) :=
  ((outNeighbors G u).powersetCard (k - 1)).filter (fun T => IsClique G T)

/-- Number of `k`-cliques whose `degLt`-minimum vertex is `u`. -/
def outCliqueCountAt {n : ℕ} (G : FinGraph n) (k : ℕ) (u : Fin n) : ℕ :=
  (outKCliquesAt G k u).card

/-- Number of triangles whose `degLt`-minimum vertex is `u` (closed out-wedges at `u`). -/
def outTrianglesAt {n : ℕ} (G : FinGraph n) (u : Fin n) : ℕ :=
  outCliqueCountAt G 3 u

/-- Every subset of a clique is a clique. -/
theorem isClique_subset {n : ℕ} {G : FinGraph n} {S T : Finset (Fin n)}
    (hT : T ⊆ S) (hC : IsClique G S) : IsClique G T :=
  fun u hu v hv hne => hC u (hT hu) v (hT hv) hne

/-- Every non-empty vertex subset `S` has a `degLt`-minimum element. -/
theorem exists_degLt_min_of_nonempty {n : ℕ} (G : FinGraph n) {S : Finset (Fin n)}
    (hne : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, v ≠ u → degLt G u v = true := by
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨m, hmS, hmin⟩
      have ham : a ≠ m := fun hEq => ha (hEq ▸ hmS)
      rcases degLt_trichotomy G ham with hlt | hgt
      · refine ⟨a, Finset.mem_insert_self a s, fun v hv hva => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact absurd rfl hva
        · by_cases hvm : v = m
          · subst hvm; exact hlt
          · exact degLt_trans G hlt (hmin v hvs hvm)
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun v hv hvm => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact hgt
        · exact hmin v hvs hvm
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_singleton_self a, fun v hv hva => ?_⟩
      exact absurd (Finset.mem_singleton.mp hv) hva

/-- Uniqueness of the `degLt`-minimum element of a subset `S`. -/
theorem degLt_min_unique {n : ℕ} (G : FinGraph n) {S : Finset (Fin n)} {u₁ u₂ : Fin n}
    (hu₁ : u₁ ∈ S) (hm₁ : ∀ v ∈ S, v ≠ u₁ → degLt G u₁ v = true)
    (hu₂ : u₂ ∈ S) (hm₂ : ∀ v ∈ S, v ≠ u₂ → degLt G u₂ v = true) :
    u₁ = u₂ := by
  by_contra hne
  have h1 := hm₁ u₂ hu₂ (Ne.symm hne)
  have h2 := hm₂ u₁ hu₁ hne
  rw [degLt_asymm G h1] at h2
  exact Bool.false_ne_true h2

/-- **Exact Canonical Out-Star `k`-Clique Partition (`ers20_canonical_out_clique_partition`):**
For every graph `G` and every `1 ≤ k`, partitioning `k`-cliques by their unique `degLt`-minimum
vertex yields `cliqueCount G k = ∑ u : Fin n, outCliqueCountAt G k u`. -/
theorem ers20_canonical_out_clique_partition {n : ℕ} (G : FinGraph n) {k : ℕ} (hk : 1 ≤ k) :
    cliqueCount G k = ∑ u : Fin n, outCliqueCountAt G k u := by
  unfold cliqueCount outCliqueCountAt
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
  · intro ⟨u, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, outKCliquesAt, Finset.mem_filter,
      Finset.mem_powersetCard] at hp
    have hu_notin : u ∉ T := fun huT =>
      not_mem_neighbors_self G u (Finset.filter_subset _ _ (hp.1.1 huT))
    simp only [kCliques, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem hu_notin, hp.1.2]
      omega
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxT <;>
        rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact absurd rfl hxy
      · exact (mem_outNeighbors G x y).mp (hp.1.1 hyT) |>.1
      · rw [G.symm]
        exact (mem_outNeighbors G y x).mp (hp.1.1 hxT) |>.1
      · exact hp.2 x hxT y hyT hxy
  · intro ⟨u₁, T₁⟩ hp₁ ⟨u₂, T₂⟩ hp₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, outKCliquesAt, Finset.mem_filter,
      Finset.mem_powersetCard] at hp₁ hp₂
    have hm₁ : ∀ v ∈ insert u₁ T₁, v ≠ u₁ → degLt G u₁ v = true := by
      intro v hv hne
      rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact absurd rfl hne
      · exact (mem_outNeighbors G u₁ v).mp (hp₁.1.1 hvT) |>.2
    have hm₂ : ∀ v ∈ insert u₂ T₂, v ≠ u₂ → degLt G u₂ v = true := by
      intro v hv hne
      rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact absurd rfl hne
      · exact (mem_outNeighbors G u₂ v).mp (hp₂.1.1 hvT) |>.2
    have hu_eq : u₁ = u₂ :=
      degLt_min_unique G (Finset.mem_insert_self u₁ T₁) hm₁
        (hEq ▸ Finset.mem_insert_self u₂ T₂) (fun v hv => hm₂ v (hEq ▸ hv))
    subst hu_eq
    have hu₁_notin : u₁ ∉ T₁ := fun hu =>
      not_mem_neighbors_self G u₁ (Finset.filter_subset _ _ (hp₁.1.1 hu))
    have hu₂_notin : u₁ ∉ T₂ := fun hu =>
      not_mem_neighbors_self G u₁ (Finset.filter_subset _ _ (hp₂.1.1 hu))
    have hT_eq : T₁ = T₂ := by
      have her := congrArg (fun S => S.erase u₁) hEq
      rwa [Finset.erase_insert hu₁_notin, Finset.erase_insert hu₂_notin] at her
    subst hT_eq
    rfl
  · intro S hS
    simp only [kCliques, Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases exists_degLt_min_of_nonempty G hne with ⟨u, huS, hmin⟩
    refine ⟨⟨u, S.erase u⟩, ?_, Finset.insert_erase huS⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, outKCliquesAt, Finset.mem_filter,
      Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, isClique_subset (Finset.erase_subset u S) hS.2⟩
    · intro v hv
      rw [Finset.mem_erase] at hv
      rw [mem_outNeighbors]
      exact ⟨hS.2 u huS v hv.2 hv.1.symm, hmin v hv.2 hv.1⟩
    · rw [Finset.card_erase_of_mem huS, hS.1.2]

/-- **`ELRS '17` Exact Out-Wedge Triangle Identity (`elrs17_out_wedge_triangle_identity`):**
`triangleCount G = ∑ u : Fin n, outTrianglesAt G u`. -/
theorem elrs17_out_wedge_triangle_identity {n : ℕ} (G : FinGraph n) :
    triangleCount G = ∑ u : Fin n, outTrianglesAt G u :=
  ers20_canonical_out_clique_partition G (by omega)

/-- The empty graph has `0` `k`-cliques for all `2 ≤ k`. -/
theorem cliqueCount_emptyGraph {n k : ℕ} (hk : 2 ≤ k) :
    cliqueCount (emptyGraph n) k = 0 := by
  unfold cliqueCount kCliques
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hC
  rw [Finset.mem_powersetCard] at hS
  have h1 : 1 < S.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨u, hu, v, hv, hne⟩
  have hadj := hC u hu v hv hne
  simp [emptyGraph] at hadj

/-- Exact `k`-clique count of `completeGraph m`: `C(m, k)`. -/
theorem cliqueCount_completeGraph (m k : ℕ) :
    cliqueCount (completeGraph m) k = Nat.choose m k := by
  unfold cliqueCount kCliques
  have hfilt : (Finset.univ.powersetCard k).filter (fun S => IsClique (completeGraph m) S) =
      (Finset.univ : Finset (Fin m)).powersetCard k := by
    refine Finset.filter_true_of_mem (fun S _ u _ v _ hne => ?_)
    simp [completeGraph, hne]
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact `k`-clique count of `hiddenCliqueGraph S` for `2 ≤ k`: `C(|S|, k)`. -/
theorem cliqueCount_hiddenCliqueGraph {n k : ℕ} (S : Finset (Fin n)) (hk : 2 ≤ k) :
    cliqueCount (hiddenCliqueGraph S) k = Nat.choose S.card k := by
  unfold cliqueCount kCliques
  have hfilt : (Finset.univ.powersetCard k).filter (fun T => IsClique (hiddenCliqueGraph S) T) =
      S.powersetCard k := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hcard, hC⟩
      refine ⟨fun u hu => ?_, hcard⟩
      have h1 : 1 < T.card := by omega
      rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
      by_cases hua : u = a
      · have hadj := hC u hu b hb (hua ▸ hab)
        simp only [hiddenCliqueGraph, decide_eq_true_eq] at hadj
        exact hadj.1
      · have hadj := hC u hu a ha hua
        simp only [hiddenCliqueGraph, decide_eq_true_eq] at hadj
        exact hadj.1
    · rintro ⟨hsub, hcard⟩
      refine ⟨hcard, fun u hu v hv hne => ?_⟩
      simp [hiddenCliqueGraph, hsub hu, hsub hv, hne]
  rw [hfilt, Finset.card_powersetCard]

/-- Exact `k`-clique additivity under disjoint union for all `2 ≤ k`:
`cliqueCount (G₁ ⊔ G₂) k = cliqueCount G₁ k + cliqueCount G₂ k`. -/
theorem cliqueCount_disjointUnion {n₁ n₂ k : ℕ} (G₁ : FinGraph n₁) (G₂ : FinGraph n₂)
    (hk : 2 ≤ k) :
    cliqueCount (disjointUnion G₁ G₂) k = cliqueCount G₁ k + cliqueCount G₂ k := by
  let inL : Fin n₁ ↪ Fin (n₁ + n₂) :=
    ⟨fun u => ⟨u.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin (n₁ + n₂) → ℕ) h)⟩
  let inR : Fin n₂ ↪ Fin (n₁ + n₂) :=
    ⟨fun u => ⟨n₁ + u.val, by omega⟩, fun a b h => by
      have hv : n₁ + a.val = n₁ + b.val := congrArg (Fin.val : Fin (n₁ + n₂) → ℕ) h
      exact Fin.ext (by omega)⟩
  have hinL_val : ∀ x : Fin n₁, (inL x).val = x.val := fun _ => rfl
  have hinR_val : ∀ x : Fin n₂, (inR x).val = n₁ + x.val := fun _ => rfl
  let liftL : Finset (Fin n₁) ↪ Finset (Fin (n₁ + n₂)) :=
    ⟨fun S => S.map inL, Finset.map_injective inL⟩
  let liftR : Finset (Fin n₂) ↪ Finset (Fin (n₁ + n₂)) :=
    ⟨fun S => S.map inR, Finset.map_injective inR⟩
  have hdisj : Disjoint ((kCliques G₁ k).map liftL) ((kCliques G₂ k).map liftR) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨S₁, hS₁, rfl⟩
    rcases h2 with ⟨S₂, hS₂, hEq⟩
    simp only [kCliques, Finset.mem_filter, Finset.mem_powersetCard] at hS₁
    have hne : S₁.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨u, hu⟩
    have hmem : inL u ∈ liftR S₂ := hEq ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩
    simp only [liftR, Function.Embedding.coeFn_mk, Finset.mem_map] at hmem
    rcases hmem with ⟨v, _, hv⟩
    have hval : n₁ + v.val = u.val := congrArg Fin.val hv
    omega
  have hunion : kCliques (disjointUnion G₁ G₂) k =
      ((kCliques G₁ k).map liftL) ∪ ((kCliques G₂ k).map liftR) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_map]
    constructor
    · intro hS
      simp only [kCliques, Finset.mem_filter, Finset.mem_powersetCard] at hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨u₀, hu₀⟩
      by_cases hlt : u₀.val < n₁
      · -- Every vertex in `S` must be in left half
        have hallL : ∀ v ∈ S, v.val < n₁ := by
          intro v hv
          by_cases hvu : v = u₀
          · subst hvu; exact hlt
          · have hadj := hS.2 u₀ hu₀ v hv (Ne.symm hvu)
            simp only [disjointUnion, hlt, ↓reduceDIte] at hadj
            by_contra hge
            simp only [hge, ↓reduceDIte] at hadj
            exact Bool.false_ne_true hadj
        let S₁ : Finset (Fin n₁) := Finset.univ.filter (fun x => inL x ∈ S)
        have hmap : liftL S₁ = S := by
          ext v
          simp only [liftL, Function.Embedding.coeFn_mk, Finset.mem_map, S₁, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hv
            refine ⟨⟨v.val, hallL v hv⟩, ?_, Fin.ext rfl⟩
            have : inL ⟨v.val, hallL v hv⟩ = v := Fin.ext rfl
            rwa [this]
        left
        refine ⟨S₁, ?_, hmap⟩
        simp only [kCliques, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · have hc : (liftL S₁).card = S₁.card := Finset.card_map inL
          rw [hmap, hS.1.2] at hc; exact hc.symm
        · intro x hx y hy hxy
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have hadj := hS.2 (inL x) hx (inL y) hy (fun hEq => hxy (inL.injective hEq))
          have hxl : (inL x).val < n₁ := by rw [hinL_val]; exact x.isLt
          have hyl : (inL y).val < n₁ := by rw [hinL_val]; exact y.isLt
          simp only [disjointUnion, hxl, hyl, ↓reduceDIte] at hadj
          have hfx : (⟨(inL x).val, hxl⟩ : Fin n₁) = x := Fin.ext (hinL_val x)
          have hfy : (⟨(inL y).val, hyl⟩ : Fin n₁) = y := Fin.ext (hinL_val y)
          rwa [hfx, hfy] at hadj
      · -- Every vertex in `S` must be in right half
        have hallR : ∀ v ∈ S, n₁ ≤ v.val := by
          intro v hv
          by_cases hvu : v = u₀
          · subst hvu; omega
          · have hadj := hS.2 u₀ hu₀ v hv (Ne.symm hvu)
            simp only [disjointUnion, hlt, ↓reduceDIte] at hadj
            by_contra hltv
            have hvlt : v.val < n₁ := by omega
            simp only [hvlt, ↓reduceDIte] at hadj
            exact Bool.false_ne_true hadj
        let S₂ : Finset (Fin n₂) := Finset.univ.filter (fun x => inR x ∈ S)
        have hmap : liftR S₂ = S := by
          ext v
          simp only [liftR, Function.Embedding.coeFn_mk, Finset.mem_map, S₂, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hv
            have hge := hallR v hv
            have hfe : inR ⟨v.val - n₁, by omega⟩ = v :=
              Fin.ext (by rw [hinR_val]; dsimp only; omega)
            refine ⟨⟨v.val - n₁, by omega⟩, ?_, hfe⟩
            rwa [hfe]
        right
        refine ⟨S₂, ?_, hmap⟩
        simp only [kCliques, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · have hc : (liftR S₂).card = S₂.card := Finset.card_map inR
          rw [hmap, hS.1.2] at hc; exact hc.symm
        · intro x hx y hy hxy
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have hadj := hS.2 (inR x) hx (inR y) hy (fun hEq => hxy (inR.injective hEq))
          have hxn : ¬ ((inR x).val < n₁) := by rw [hinR_val]; omega
          have hyn : ¬ ((inR y).val < n₁) := by rw [hinR_val]; omega
          simp only [disjointUnion, hxn, hyn, ↓reduceDIte] at hadj
          have hfx : (⟨(inR x).val - n₁, by omega⟩ : Fin n₂) = x :=
            Fin.ext (by dsimp only; rw [hinR_val]; omega)
          have hfy : (⟨(inR y).val - n₁, by omega⟩ : Fin n₂) = y :=
            Fin.ext (by dsimp only; rw [hinR_val]; omega)
          rwa [hfx, hfy] at hadj
    · rintro (⟨S₁, hS₁, rfl⟩ | ⟨S₂, hS₂, rfl⟩)
      · simp only [kCliques, Finset.mem_filter, Finset.mem_powersetCard] at hS₁ ⊢
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · simp [liftL, hS₁.1.2]
        · intro u hu v hv hne
          simp only [liftL, Function.Embedding.coeFn_mk, Finset.mem_map] at hu hv
          rcases hu with ⟨x, hx, rfl⟩
          rcases hv with ⟨y, hy, rfl⟩
          have hxy : x ≠ y := fun h => hne (by subst h; rfl)
          have hxl : (inL x).val < n₁ := by rw [hinL_val]; exact x.isLt
          have hyl : (inL y).val < n₁ := by rw [hinL_val]; exact y.isLt
          simp only [disjointUnion, hxl, hyl, ↓reduceDIte]
          have hfx : (⟨(inL x).val, hxl⟩ : Fin n₁) = x := Fin.ext (hinL_val x)
          have hfy : (⟨(inL y).val, hyl⟩ : Fin n₁) = y := Fin.ext (hinL_val y)
          rw [hfx, hfy]
          exact hS₁.2 x hx y hy hxy
      · simp only [kCliques, Finset.mem_filter, Finset.mem_powersetCard] at hS₂ ⊢
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · simp [liftR, hS₂.1.2]
        · intro u hu v hv hne
          simp only [liftR, Function.Embedding.coeFn_mk, Finset.mem_map] at hu hv
          rcases hu with ⟨x, hx, rfl⟩
          rcases hv with ⟨y, hy, rfl⟩
          have hxy : x ≠ y := fun h => hne (by subst h; rfl)
          have hxn : ¬ ((inR x).val < n₁) := by rw [hinR_val]; omega
          have hyn : ¬ ((inR y).val < n₁) := by rw [hinR_val]; omega
          simp only [disjointUnion, hxn, hyn, ↓reduceDIte]
          have hfx : (⟨(inR x).val - n₁, by omega⟩ : Fin n₂) = x :=
            Fin.ext (by dsimp only; rw [hinR_val]; omega)
          have hfy : (⟨(inR y).val - n₁, by omega⟩ : Fin n₂) = y :=
            Fin.ext (by dsimp only; rw [hinR_val]; omega)
          rw [hfx, hfy]
          exact hS₂.2 x hx y hy hxy
  unfold cliqueCount
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-! ## Section 2: Universal Canonical Out-Wedge & `k`-Clique Arboricity Bounds -/

/-- Total number of canonical out-wedges `W^+ = ∑_u C(d^+(u), 2)`. -/
def outWedges {n : ℕ} (G : FinGraph n) : ℕ :=
  ∑ u : Fin n, Nat.choose (outDeg G u) 2

/-- Total number of canonical `(k - 1)`-out-stars `∑_u C(d^+(u), k - 1)`. -/
def outKStars {n : ℕ} (G : FinGraph n) (k : ℕ) : ℕ :=
  ∑ u : Fin n, Nat.choose (outDeg G u) (k - 1)

/-- Every `k`-clique rooted at `u` is a `(k - 1)`-subset of `outNeighbors G u`. -/
theorem outCliqueCountAt_le_choose_outDeg {n : ℕ} (G : FinGraph n) (k : ℕ) (u : Fin n) :
    outCliqueCountAt G k u ≤ Nat.choose (outDeg G u) (k - 1) := by
  unfold outCliqueCountAt outKCliquesAt outDeg
  calc
    (((outNeighbors G u).powersetCard (k - 1)).filter (fun T => IsClique G T)).card
        ≤ ((outNeighbors G u).powersetCard (k - 1)).card := Finset.card_filter_le _ _
    _ = Nat.choose (outNeighbors G u).card (k - 1) := Finset.card_powersetCard _ _

/-- `cliqueCount G k ≤ outKStars G k` for every `1 ≤ k`. -/
theorem cliqueCount_le_outKStars {n : ℕ} (G : FinGraph n) {k : ℕ} (hk : 1 ≤ k) :
    cliqueCount G k ≤ outKStars G k := by
  rw [ers20_canonical_out_clique_partition G hk]
  exact Finset.sum_le_sum (fun u _ => outCliqueCountAt_le_choose_outDeg G k u)

/-- `triangleCount G ≤ outWedges G`. -/
theorem triangleCount_le_outWedges {n : ℕ} (G : FinGraph n) :
    triangleCount G ≤ outWedges G :=
  cliqueCount_le_outKStars G (k := 3) (by omega)

/-- Pure-`ℚ` Weighted Cauchy–Schwarz inequality on `Fin n`:
for `w_u ≥ 0` and any `b_u : ℚ`, `(∑ u, w u * b u)^2 ≤ (∑ u, w u) * (∑ u, w u * (b u)^2)`. -/
theorem weighted_cauchy_schwarz_rat {n : ℕ} {w b : Fin n → ℚ} (hw : ∀ u, 0 ≤ w u) :
    (∑ u : Fin n, w u * b u) ^ 2 ≤
    (∑ u : Fin n, w u) * (∑ u : Fin n, w u * (b u) ^ 2) := by
  have hnn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, w u * w v * (b u - b v) ^ 2 :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
      mul_nonneg (mul_nonneg (hw u) (hw v)) (sq_nonneg _)))
  have hexpand : ∑ u : Fin n, ∑ v : Fin n, w u * w v * (b u - b v) ^ 2 =
      2 * ((∑ u : Fin n, w u) * (∑ u : Fin n, w u * (b u) ^ 2) -
        (∑ u : Fin n, w u * b u) ^ 2) := by
    have h1 : ∀ u v : Fin n,
        w u * w v * (b u - b v) ^ 2 =
        (w u * (b u) ^ 2) * w v + w u * (w v * (b v) ^ 2) - 2 * (w u * b u) * (w v * b v) := by
      intro u v; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∑ u : Fin n, ∑ v : Fin n, (w u * (b u) ^ 2) * w v =
        (∑ u : Fin n, w u * (b u) ^ 2) * (∑ v : Fin n, w v) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have s2 : ∑ u : Fin n, ∑ v : Fin n, w u * (w v * (b v) ^ 2) =
        (∑ u : Fin n, w u) * (∑ v : Fin n, w v * (b v) ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have s3 : ∑ u : Fin n, ∑ v : Fin n, 2 * (w u * b u) * (w v * b v) =
        2 * (∑ u : Fin n, w u * b u) ^ 2 := by
      have h3 : ∀ u v : Fin n, 2 * (w u * b u) * (w v * b v) =
          2 * ((w u * b u) * (w v * b v)) := fun _ _ => by ring
      simp_rw [h3, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [s1, s2, s3]
    ring
  linarith

/-- **`ERS '20` Universal `k`-Clique Arboricity Bound (`ers20_kclique_m_pow_half_k_bound`):**
For EVERY finite simple graph `G` and EVERY `2 ≤ k`:
`((k - 1)! * outKStars G k)^2 ≤ m^2 * (2m)^{k - 2}`, and hence
`((k - 1)! * cliqueCount G k)^2 ≤ m^2 * (2m)^{k - 2}`! -/
theorem ers20_kclique_m_pow_half_k_bound {n : ℕ} (G : FinGraph n) {k : ℕ} (hk : 2 ≤ k) :
    (Nat.factorial (k - 1) * outKStars G k) ^ 2 ≤
      (numEdges G) ^ 2 * (2 * numEdges G) ^ (k - 2) ∧
    (Nat.factorial (k - 1) * cliqueCount G k) ^ 2 ≤
      (numEdges G) ^ 2 * (2 * numEdges G) ^ (k - 2) := by
  have hout : (Nat.factorial (k - 1) * outKStars G k) ^ 2 ≤
      (numEdges G) ^ 2 * (2 * numEdges G) ^ (k - 2) := by
    have hstep1 : Nat.factorial (k - 1) * outKStars G k ≤
        ∑ u : Fin n, (outDeg G u) * (outDeg G u) ^ (k - 2) := by
      unfold outKStars
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u _ => ?_)
      have hcb := factorial_mul_choose_le_pow (outDeg G u) (k - 1)
      have hpow : (outDeg G u) ^ (k - 1) = (outDeg G u) * (outDeg G u) ^ (k - 2) := by
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => omega
          | succ k'' => simp [pow_succ']
      rwa [hpow] at hcb
    -- Apply weighted Cauchy-Schwarz over `ℚ` with `w u = outDeg G u`, `b u = (outDeg G u)^(k - 2)`
    have hcs_q : ((∑ u : Fin n, (outDeg G u : ℚ) * (outDeg G u : ℚ) ^ (k - 2)) ^ 2) ≤
        ((numEdges G : ℚ) ^ 2 * (2 * (numEdges G : ℚ)) ^ (k - 2)) := by
      have hcs := weighted_cauchy_schwarz_rat (w := fun u => (outDeg G u : ℚ))
        (b := fun u => (outDeg G u : ℚ) ^ (k - 2)) (fun _ => Nat.cast_nonneg _)
      have hsum_w : ∑ u : Fin n, (outDeg G u : ℚ) = (numEdges G : ℚ) := by
        exact_mod_cast sum_outDeg_eq_numEdges G
      have hbound_b2 : ∀ u : Fin n,
          ((outDeg G u : ℚ) ^ (k - 2)) ^ 2 ≤ (2 * (numEdges G : ℚ)) ^ (k - 2) := by
        intro u
        have hd2 : (outDeg G u : ℚ) ^ 2 ≤ 2 * (numEdges G : ℚ) := by
          have hnat := outDeg_mul_succ_le_two_mul_numEdges G u
          have hnat2 : outDeg G u ^ 2 ≤ 2 * numEdges G := by nlinarith
          exact_mod_cast hnat2
        calc
          ((outDeg G u : ℚ) ^ (k - 2)) ^ 2 = ((outDeg G u : ℚ) ^ 2) ^ (k - 2) := by
            rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ (2 * (numEdges G : ℚ)) ^ (k - 2) := pow_le_pow_left₀ (sq_nonneg _) hd2 _
      have hsum_wb2 : ∑ u : Fin n, (outDeg G u : ℚ) * ((outDeg G u : ℚ) ^ (k - 2)) ^ 2 ≤
          (numEdges G : ℚ) * (2 * (numEdges G : ℚ)) ^ (k - 2) := by
        calc
          ∑ u : Fin n, (outDeg G u : ℚ) * ((outDeg G u : ℚ) ^ (k - 2)) ^ 2
              ≤ ∑ u : Fin n, (outDeg G u : ℚ) * (2 * (numEdges G : ℚ)) ^ (k - 2) :=
                Finset.sum_le_sum (fun u _ =>
                  mul_le_mul_of_nonneg_left (hbound_b2 u) (Nat.cast_nonneg _))
          _ = (∑ u : Fin n, (outDeg G u : ℚ)) * (2 * (numEdges G : ℚ)) ^ (k - 2) := by
                rw [← Finset.sum_mul]
          _ = (numEdges G : ℚ) * (2 * (numEdges G : ℚ)) ^ (k - 2) := by rw [hsum_w]
      calc
        (∑ u : Fin n, (outDeg G u : ℚ) * (outDeg G u : ℚ) ^ (k - 2)) ^ 2
            ≤ (∑ u : Fin n, (outDeg G u : ℚ)) *
                (∑ u : Fin n, (outDeg G u : ℚ) * ((outDeg G u : ℚ) ^ (k - 2)) ^ 2) := hcs
        _ ≤ (numEdges G : ℚ) * ((numEdges G : ℚ) * (2 * (numEdges G : ℚ)) ^ (k - 2)) := by
              rw [hsum_w]
              exact mul_le_mul_of_nonneg_left hsum_wb2 (Nat.cast_nonneg _)
        _ = (numEdges G : ℚ) ^ 2 * (2 * (numEdges G : ℚ)) ^ (k - 2) := by ring
    have hcs_nat : (∑ u : Fin n, outDeg G u * outDeg G u ^ (k - 2)) ^ 2 ≤
        (numEdges G) ^ 2 * (2 * numEdges G) ^ (k - 2) := by
      exact_mod_cast hcs_q
    exact le_trans (Nat.pow_le_pow_left hstep1 2) hcs_nat
  refine ⟨hout, ?_⟩
  have hcle := cliqueCount_le_outKStars G (k := k) (by omega)
  exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hcle) 2) hout

/-- **`ELRS '17` Exact Out-Wedge & Triangle Bound (`elrs17_out_wedges_bound`):**
`(2 * outWedges G)^2 ≤ 2 * m^3` and `(2 * triangleCount G)^2 ≤ 2 * m^3` (hence `t^2 ≤ m^3`). -/
theorem elrs17_out_wedges_bound {n : ℕ} (G : FinGraph n) :
    (2 * outWedges G) ^ 2 ≤ 2 * (numEdges G) ^ 3 ∧
    (2 * triangleCount G) ^ 2 ≤ 2 * (numEdges G) ^ 3 ∧
    (triangleCount G) ^ 2 ≤ (numEdges G) ^ 3 := by
  have h := ers20_kclique_m_pow_half_k_bound G (k := 3) (by omega)
  have hfac : Nat.factorial (3 - 1) = 2 := by decide
  rw [hfac] at h
  have hpow : (numEdges G) ^ 2 * (2 * numEdges G) ^ (3 - 2) = 2 * (numEdges G) ^ 3 := by ring
  rw [hpow] at h
  refine ⟨h.1, h.2, ?_⟩
  unfold triangleCount
  have h2 := h.2
  nlinarith

/-- For every `3 ≤ k`, `2 ^ (k - 2) ≤ (Nat.factorial (k - 1)) ^ 2`, giving the clean
extremal bound `C_k^2 ≤ m^k` and automatic edge-sampling dominance `n / √m ≤ n / C_k^{1/k}`! -/
theorem ers20_cliqueCount_sq_le_m_pow_k {n : ℕ} (G : FinGraph n) {k : ℕ} (hk : 3 ≤ k) :
    (cliqueCount G k) ^ 2 ≤ (numEdges G) ^ k := by
  have hfac2 : ∀ j : ℕ, 2 ≤ j → 2 ^ (j - 1) ≤ (Nat.factorial j) ^ 2 := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ m ih =>
      intro hm
      cases m with
      | zero => omega
      | succ m' =>
        cases m' with
        | zero => decide
        | succ m'' =>
          have ih' := ih (by omega)
          have hpow : 2 ^ (m'' + 2 + 1 - 1) = 2 * 2 ^ (m'' + 2 - 1) := by
            show 2 ^ ((m'' + 1) + 1) = 2 * 2 ^ (m'' + 1)
            rw [pow_succ']
          rw [hpow, Nat.factorial_succ, mul_pow]
          have hsq : 2 ≤ (m'' + 2 + 1) ^ 2 := by nlinarith
          exact le_trans (Nat.mul_le_mul hsq ih') (le_refl _)
  have h := (ers20_kclique_m_pow_half_k_bound G (k := k) (by omega)).2
  have h2 : 2 ^ (k - 2) ≤ (Nat.factorial (k - 1)) ^ 2 := by
    have := hfac2 (k - 1) (by omega)
    simpa [show k - 1 - 1 = k - 2 by omega] using this
  have hmul : (Nat.factorial (k - 1)) ^ 2 * (cliqueCount G k) ^ 2 ≤
      (Nat.factorial (k - 1)) ^ 2 * (numEdges G) ^ k := by
    calc
      (Nat.factorial (k - 1)) ^ 2 * (cliqueCount G k) ^ 2
          = (Nat.factorial (k - 1) * cliqueCount G k) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ (numEdges G) ^ 2 * (2 * numEdges G) ^ (k - 2) := h
      _ = 2 ^ (k - 2) * ((numEdges G) ^ 2 * (numEdges G) ^ (k - 2)) := by
            rw [mul_pow]; ring
      _ = 2 ^ (k - 2) * (numEdges G) ^ k := by
            rw [← pow_add, show 2 + (k - 2) = k by omega]
      _ ≤ (Nat.factorial (k - 1)) ^ 2 * (numEdges G) ^ k := Nat.mul_le_mul_right _ h2
  have hpos : 0 < (Nat.factorial (k - 1)) ^ 2 := pow_pos (Nat.factorial_pos _) 2
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Edge-Sampling Cost Dominance (`ers20_edge_sample_dominance`):**
Because `C_k^2 ≤ m^k` for every `3 ≤ k`, whenever `1 ≤ C_k` we have
`(n : ℚ) ^ (2 * k) / (m : ℚ) ^ k ≤ (n : ℚ) ^ (2 * k) / (C_k : ℚ) ^ 2` — i.e.,
`n / √m ≤ n / C_k^{1/k}`, so `Goldreich–Ron '08` edge-sampling overhead is strictly dominated by
the `n / C_k^{1/k}` vertex-sampling term! -/
theorem ers20_edge_sample_dominance {n : ℕ} (G : FinGraph n) {k : ℕ}
    (hk : 3 ≤ k) (hck : 1 ≤ cliqueCount G k) :
    (n : ℚ) ^ (2 * k) / (numEdges G : ℚ) ^ k ≤
    (n : ℚ) ^ (2 * k) / (cliqueCount G k : ℚ) ^ 2 := by
  have hle : (cliqueCount G k : ℚ) ^ 2 ≤ (numEdges G : ℚ) ^ k := by
    exact_mod_cast ers20_cliqueCount_sq_le_m_pow_k G hk
  have hpos : (0 : ℚ) < (cliqueCount G k : ℚ) ^ 2 := by positivity
  exact div_le_div_of_nonneg_left (by positivity) hpos hle

/-! ## Section 3: Light/Heavy Oriented Edge-Sampled `k`-Clique Estimator (`ELRS '17` & `ERS '20`) -/

/-- Exact discrete square-root heavy threshold `τ(G) = Nat.sqrt (2 * numEdges G)`. -/
def heavyThreshold {n : ℕ} (G : FinGraph n) : ℕ :=
  Nat.sqrt (2 * numEdges G)

/-- **Exact Discrete Heavy-Set Cardinality Bound (`ers20_heavy_card_le_sqrt_two_m`):**
At threshold `τ = Nat.sqrt (2 * m)`, EVERY light vertex satisfies `d(u) ≤ τ` AND the ENTIRE heavy
vertex set satisfies **`|H(τ)| ≤ τ`**, hence **`|H(τ)|^2 ≤ 2 * m`**! -/
theorem ers20_heavy_card_le_sqrt_two_m {n : ℕ} (G : FinGraph n) :
    (heavyVerts G (heavyThreshold G)).card ≤ heavyThreshold G ∧
    (heavyThreshold G) ^ 2 ≤ 2 * numEdges G ∧
    (heavyVerts G (heavyThreshold G)).card ^ 2 ≤ 2 * numEdges G := by
  have hsq : heavyThreshold G ^ 2 ≤ 2 * numEdges G := by
    rw [sq]; exact Nat.sqrt_le (2 * numEdges G)
  have hlt : 2 * numEdges G < (heavyThreshold G + 1) * (heavyThreshold G + 1) :=
    Nat.lt_succ_sqrt (2 * numEdges G)
  have hH := feige06_heavy_card_bound G (heavyThreshold G)
  have hcard : (heavyVerts G (heavyThreshold G)).card ≤ heavyThreshold G := by
    have hlt2 : (heavyVerts G (heavyThreshold G)).card * (heavyThreshold G + 1) <
        (heavyThreshold G + 1) * (heavyThreshold G + 1) := lt_of_le_of_lt hH hlt
    have hlt3 : (heavyVerts G (heavyThreshold G)).card < heavyThreshold G + 1 :=
      Nat.lt_of_mul_lt_mul_right hlt2
    omega
  refine ⟨hcard, hsq, ?_⟩
  exact le_trans (Nat.pow_le_pow_left hcard 2) hsq

/-- Every vertex in an out-clique rooted at a heavy vertex `u ∈ H(τ)` is also heavy (`∈ H(τ)`). -/
theorem ers20_heavy_rooted_outNeighbors_subset_heavy {n : ℕ} (G : FinGraph n) (τ : ℕ) {u : Fin n}
    (hu : u ∈ heavyVerts G τ) :
    outNeighbors G u ⊆ heavyVerts G τ := by
  intro v hv
  simp only [heavyVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  have hle := deg_le_of_degLt G ((mem_outNeighbors G u v).mp hv).2
  omega

/-- Number of light-rooted `k`-cliques (whose `degLt`-min `u` has `d(u) ≤ τ`). -/
def lightRootedCliques {n : ℕ} (G : FinGraph n) (k τ : ℕ) : ℕ :=
  ∑ u ∈ lightVerts G τ, outCliqueCountAt G k u

/-- Number of heavy-rooted `k`-cliques (whose `degLt`-min `u` has `d(u) > τ`). -/
def heavyRootedCliques {n : ℕ} (G : FinGraph n) (k τ : ℕ) : ℕ :=
  ∑ u ∈ heavyVerts G τ, outCliqueCountAt G k u

/-- Exact partition of `cliqueCount G k` into light-rooted and heavy-rooted `k`-cliques. -/
theorem ers20_light_heavy_clique_partition {n : ℕ} (G : FinGraph n) {k : ℕ} (hk : 1 ≤ k) (τ : ℕ) :
    lightRootedCliques G k τ + heavyRootedCliques G k τ = cliqueCount G k := by
  rw [ers20_canonical_out_clique_partition G hk]
  unfold lightRootedCliques heavyRootedCliques
  have hcompl : heavyVerts G τ = (lightVerts G τ)ᶜ := by
    ext v; simp [heavyVerts, lightVerts]
  rw [hcompl, Finset.sum_add_sum_compl]

/-- Per-vertex sampling fanout `W(u)` for the light/heavy `ERS '20` edge-sampled `k`-clique
estimator: `d(u)` if `u` is light (`d(u) ≤ τ`), else `|H(τ)|` if `u` is heavy (`d(u) > τ`). -/
def samplingFanout {n : ℕ} (G : FinGraph n) (u : Fin n) : ℕ :=
  if deg G u ≤ heavyThreshold G then deg G u else (heavyVerts G (heavyThreshold G)).card

/-- **Universal `√(2m)` Fanout Bound (`ers20_samplingFanout_le_sqrt_two_m`):**
For EVERY vertex `u`, `samplingFanout G u ≤ heavyThreshold G` and
`(samplingFanout G u)^2 ≤ 2 * numEdges G`! -/
theorem ers20_samplingFanout_le_sqrt_two_m {n : ℕ} (G : FinGraph n) (u : Fin n) :
    samplingFanout G u ≤ heavyThreshold G ∧
    (samplingFanout G u) ^ 2 ≤ 2 * numEdges G := by
  have hH := ers20_heavy_card_le_sqrt_two_m G
  unfold samplingFanout
  split_ifs with hL
  · exact ⟨hL, le_trans (Nat.pow_le_pow_left hL 2) hH.2.1⟩
  · exact ⟨hH.1, hH.2.2⟩

/-- Exact sampling weight `2m * W(u)^{k - 2}` assigned when a `k`-clique rooted at `u` is hit by
sampling a uniform directed edge `(u, v)` (`1 / (2m)`) and `(k - 2)` uniform vertices from `N(u)`
(light) or `H(τ)` (heavy) (`1 / W(u)^{k - 2}`). -/
def cliqueHitWeight {n : ℕ} (G : FinGraph n) (k : ℕ) (u : Fin n) : ℚ :=
  (2 * (numEdges G : ℚ)) * ((samplingFanout G u : ℚ) ^ (k - 2))

/-- Exact second moment `𝔼[X^2]` of the light/heavy oriented edge-sampled `k`-clique estimator:
each `k`-clique rooted at `u` is hit with probability `1 / cliqueHitWeight G k u` and outputs
`cliqueHitWeight G k u`, contributing `cliqueHitWeight G k u` to `𝔼[X^2]`. -/
def cliqueEstSecondMoment {n : ℕ} (G : FinGraph n) (k : ℕ) : ℚ :=
  ∑ u : Fin n, (outCliqueCountAt G k u : ℚ) * cliqueHitWeight G k u

/-- **`ELRS '17` / `ERS '20` Exact Second-Moment & Chebyshev Query Bound
(`ers20_oriented_estimator_second_moment_bound`):**
For EVERY graph `G` with `1 ≤ numEdges G` and EVERY `2 ≤ k`:
1. `𝔼[X^2] ≤ (2m) * τ^{k - 2} * C_k` where `τ = Nat.sqrt (2m)`;
2. Squaring in pure `ℚ`: **`(𝔼[X^2])^2 ≤ (2m)^k * C_k^2`** (so `Var(X) / (𝔼[X])^2 ≤ (2m)^{k/2} / C_k`,
   giving `O(m^{k/2} / (ε^2 C_k))` samples, and at `k = 3`, `ELRS '17`'s `O(m^{3/2} / (ε^2 t))`)! -/
theorem ers20_oriented_estimator_second_moment_bound {n : ℕ} (G : FinGraph n) {k : ℕ}
    (hk : 2 ≤ k) :
    cliqueEstSecondMoment G k ≤
      (2 * (numEdges G : ℚ)) * ((heavyThreshold G : ℚ) ^ (k - 2)) * (cliqueCount G k : ℚ) ∧
    (cliqueEstSecondMoment G k) ^ 2 ≤
      (2 * (numEdges G : ℚ)) ^ k * (cliqueCount G k : ℚ) ^ 2 := by
  have h1 : cliqueEstSecondMoment G k ≤
      (2 * (numEdges G : ℚ)) * ((heavyThreshold G : ℚ) ^ (k - 2)) * (cliqueCount G k : ℚ) := by
    unfold cliqueEstSecondMoment cliqueHitWeight
    have hpt : ∀ u : Fin n,
        (outCliqueCountAt G k u : ℚ) *
            ((2 * (numEdges G : ℚ)) * (samplingFanout G u : ℚ) ^ (k - 2)) ≤
        (outCliqueCountAt G k u : ℚ) *
            ((2 * (numEdges G : ℚ)) * (heavyThreshold G : ℚ) ^ (k - 2)) := by
      intro u
      have hfu : (samplingFanout G u : ℚ) ≤ (heavyThreshold G : ℚ) := by
        exact_mod_cast (ers20_samplingFanout_le_sqrt_two_m G u).1
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hfu (k - 2)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    calc
      ∑ u : Fin n, (outCliqueCountAt G k u : ℚ) *
            ((2 * (numEdges G : ℚ)) * (samplingFanout G u : ℚ) ^ (k - 2))
          ≤ ∑ u : Fin n, (outCliqueCountAt G k u : ℚ) *
              ((2 * (numEdges G : ℚ)) * (heavyThreshold G : ℚ) ^ (k - 2)) :=
            Finset.sum_le_sum (fun u _ => hpt u)
      _ = (∑ u : Fin n, (outCliqueCountAt G k u : ℚ)) *
            ((2 * (numEdges G : ℚ)) * (heavyThreshold G : ℚ) ^ (k - 2)) := by
            rw [← Finset.sum_mul]
      _ = (cliqueCount G k : ℚ) *
            ((2 * (numEdges G : ℚ)) * (heavyThreshold G : ℚ) ^ (k - 2)) := by
            have hpart : ∑ u : Fin n, (outCliqueCountAt G k u : ℚ) = (cliqueCount G k : ℚ) := by
              exact_mod_cast (ers20_canonical_out_clique_partition G (by omega)).symm
            rw [hpart]
      _ = (2 * (numEdges G : ℚ)) * ((heavyThreshold G : ℚ) ^ (k - 2)) * (cliqueCount G k : ℚ) := by
            ring
  refine ⟨h1, ?_⟩
  have hnn : 0 ≤ cliqueEstSecondMoment G k := by
    unfold cliqueEstSecondMoment cliqueHitWeight
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hτ2 : (heavyThreshold G : ℚ) ^ 2 ≤ 2 * (numEdges G : ℚ) := by
    exact_mod_cast (ers20_heavy_card_le_sqrt_two_m G).2.1
  have hτpow : ((heavyThreshold G : ℚ) ^ (k - 2)) ^ 2 ≤ (2 * (numEdges G : ℚ)) ^ (k - 2) := by
    calc
      ((heavyThreshold G : ℚ) ^ (k - 2)) ^ 2 = ((heavyThreshold G : ℚ) ^ 2) ^ (k - 2) := by
        rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 * (numEdges G : ℚ)) ^ (k - 2) := pow_le_pow_left₀ (sq_nonneg _) hτ2 _
  have hsq : (cliqueEstSecondMoment G k) ^ 2 ≤
      ((2 * (numEdges G : ℚ)) * ((heavyThreshold G : ℚ) ^ (k - 2)) * (cliqueCount G k : ℚ)) ^ 2 :=
    pow_le_pow_left₀ hnn h1 2
  have hpowk : (2 * (numEdges G : ℚ)) ^ 2 * (2 * (numEdges G : ℚ)) ^ (k - 2) =
      (2 * (numEdges G : ℚ)) ^ k := by
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  calc
    (cliqueEstSecondMoment G k) ^ 2
        ≤ ((2 * (numEdges G : ℚ)) * ((heavyThreshold G : ℚ) ^ (k - 2)) *
            (cliqueCount G k : ℚ)) ^ 2 := hsq
    _ = ((2 * (numEdges G : ℚ)) ^ 2 * (cliqueCount G k : ℚ) ^ 2) *
          ((heavyThreshold G : ℚ) ^ (k - 2)) ^ 2 := by ring
    _ ≤ ((2 * (numEdges G : ℚ)) ^ 2 * (cliqueCount G k : ℚ) ^ 2) *
          (2 * (numEdges G : ℚ)) ^ (k - 2) :=
        mul_le_mul_of_nonneg_left hτpow (by positivity)
    _ = ((2 * (numEdges G : ℚ)) ^ 2 * (2 * (numEdges G : ℚ)) ^ (k - 2)) *
          (cliqueCount G k : ℚ) ^ 2 := by ring
    _ = (2 * (numEdges G : ℚ)) ^ k * (cliqueCount G k : ℚ) ^ 2 := by rw [hpowk]

/-- **`ELRS '17` / `ERS '20` Sublinear Chebyshev Query Budget
(`ers20_chebyshev_query_budget`):**
When `q` independent oriented-clique samples satisfy
`(2m)^k ≤ (q * ε^2 * δ)^2 * C_k^2` (i.e. `q ≥ (2m)^{k/2} / (ε^2 δ C_k)`), the relative
Chebyshev error satisfies `𝔼[X^2] / (q * ε^2 * C_k^2) ≤ δ` (specializing at `k = 3` to
`q = O(m^{3/2} / (ε^2 δ t))`). -/
theorem ers20_chebyshev_query_budget {n : ℕ} (G : FinGraph n) {k : ℕ} {q ε δ : ℚ}
    (hk : 2 ≤ k) (hck : 1 ≤ cliqueCount G k) (hq : 0 < q) (hε : 0 < ε) (hδ : 0 < δ)
    (hq_lb : (2 * (numEdges G : ℚ)) ^ k ≤
      (q * ε ^ 2 * δ) ^ 2 * (cliqueCount G k : ℚ) ^ 2) :
    cliqueEstSecondMoment G k / (q * ε ^ 2 * (cliqueCount G k : ℚ) ^ 2) ≤ δ := by
  have hck_pos : (0 : ℚ) < (cliqueCount G k : ℚ) := by positivity
  have hden_pos : 0 < q * ε ^ 2 * (cliqueCount G k : ℚ) ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  have h2 := (ers20_oriented_estimator_second_moment_bound G hk).2
  have hsq : (cliqueEstSecondMoment G k) ^ 2 ≤
      (δ * (q * ε ^ 2 * (cliqueCount G k : ℚ) ^ 2)) ^ 2 := by
    calc
      (cliqueEstSecondMoment G k) ^ 2
          ≤ (2 * (numEdges G : ℚ)) ^ k * (cliqueCount G k : ℚ) ^ 2 := h2
      _ ≤ ((q * ε ^ 2 * δ) ^ 2 * (cliqueCount G k : ℚ) ^ 2) * (cliqueCount G k : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right hq_lb (sq_nonneg _)
      _ = (δ * (q * ε ^ 2 * (cliqueCount G k : ℚ) ^ 2)) ^ 2 := by ring
  by_contra hlt
  push Not at hlt
  have hstrict : (δ * (q * ε ^ 2 * (cliqueCount G k : ℚ) ^ 2)) ^ 2 <
      (cliqueEstSecondMoment G k) ^ 2 :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega)
  linarith

/-! ## Section 4: Matching Lower Bounds & `3`-Regular Pair-Query Necessity (`K_{3,3} ⊔ K_{3,3}` vs. `3 K_4`) -/

/-- **`ERS '20` / `ELRS '17` Hidden-Clique `Ω(n / C_k^{1/k})` General-Graph Lower Bound
(`ers20_hidden_clique_omega_n_div_ck_root`):**
Distinguishing `emptyGraph n` (`0` `k`-cliques) from every `r`-vertex hidden clique
`K_r ⊔ I_{n - r}` (`2 ≤ k`, `2k ≤ r ≤ n`, `C_k = C(r, k)`) with success probability `≥ 2/3` in
the full general-graph model (degree + neighbor + pair) requires:
`n ^ k ≤ (6 * q) ^ k * (2 ^ k * k! * C(r, k))`, i.e., **`q = Ω_k(n / C_k^{1/k})`**
(at `k = 3`: **`n ^ 3 ≤ (6 * q) ^ 3 * (48 * t)`**, i.e., `q = Ω(n / t^{1/3})`). -/
theorem ers20_hidden_clique_omega_n_div_ck_root {n r k q rAlg : ℕ}
    (hk2 : 2 ≤ k) (hr2 : 2 * k ≤ r) (hrn : r ≤ n)
    (A : RandGenQueryAlg n Bool q rAlg)
    (hEmpty : (2 / 3 : ℚ) ≤ ∑ j : Fin rAlg,
      if evalGenTree (A.tree j) (emptyGraph n) = false then A.dist.prob j else 0)
    (hClique : ∀ S ∈ Finset.univ.powersetCard r,
      (2 / 3 : ℚ) ≤ ∑ j : Fin rAlg,
        if evalGenTree (A.tree j) (hiddenCliqueGraph S) = true then A.dist.prob j else 0) :
    cliqueCount (emptyGraph n) k = 0 ∧
    (∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      cliqueCount (hiddenCliqueGraph S) k = Nat.choose r k) ∧
    n ^ k ≤ (6 * q) ^ k * (2 ^ k * Nat.factorial k * Nat.choose r k) := by
  refine ⟨cliqueCount_emptyGraph hk2, ?_, ?_⟩
  · intro S hS
    rw [cliqueCount_hiddenCliqueGraph S hk2, (Finset.mem_powersetCard.mp hS).2]
  · have hlb : n ≤ 6 * q * r :=
      gr08_omega_sqrt_n_div_avgDeg_lb (by omega) hrn A hEmpty hClique
    have hrk : r ^ k ≤ 2 ^ k * Nat.factorial k * Nat.choose r k := by
      have h1 := pow_le_two_pow_mul_factorial_mul_choose (r := r) (s := k) hr2
      exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.choose_le_choose k (Nat.sub_le r 1)))
    calc
      n ^ k ≤ (6 * q * r) ^ k := Nat.pow_le_pow_left hlb k
      _ = (6 * q) ^ k * r ^ k := Nat.mul_pow (6 * q) r k
      _ ≤ (6 * q) ^ k * (2 ^ k * Nat.factorial k * Nat.choose r k) :=
          Nat.mul_le_mul_left _ hrk

/-- The complete bipartite graph `K_{3, 3}` on `Fin 6` (parts `{0, 1, 2}` and `{3, 4, 5}`). -/
def k33Graph : FinGraph 6 where
  adj := fun u v => decide ((u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val))
  symm := fun u v => by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; tauto
  loopless := fun u => by
    simp only [decide_eq_false_iff_not]; omega

/-- `K_{3, 3}` is `3`-regular. -/
theorem deg_k33Graph (u : Fin 6) : deg k33Graph u = 3 := by
  have hall : ∀ v : Fin 6, deg k33Graph v = 3 := by decide
  exact hall u

/-- `K_{3, 3}` has `9` edges. -/
theorem numEdges_k33Graph : numEdges k33Graph = 9 := by
  have h := sum_deg_eq_two_mul_numEdges k33Graph
  simp [deg_k33Graph] at h
  omega

/-- `K_{3, 3}` is triangle-free (`triangleCount k33Graph = 0`). -/
theorem triangleCount_k33Graph : triangleCount k33Graph = 0 := by
  unfold triangleCount cliqueCount kCliques
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hC
  rw [Finset.mem_powersetCard] at hS
  -- By pigeonhole among 3 vertices and 2 parts `{< 3}` vs `{≥ 3}`, two share a part -> non-adjacent
  have h3 : S.card = 3 := hS.2
  let leftS := S.filter (fun u => u.val < 3)
  let rightS := S.filter (fun u => ¬ (u.val < 3))
  have hpart : leftS.card + rightS.card = 3 := by
    have hd : Disjoint leftS rightS := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [leftS, rightS, Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
    have hu : leftS ∪ rightS = S := by
      ext x; simp only [leftS, rightS, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu, h3]
  have htwo : 1 < leftS.card ∨ 1 < rightS.card := by omega
  rcases htwo with hL | hR
  · rcases Finset.one_lt_card.mp hL with ⟨u, hu, v, hv, hne⟩
    simp only [leftS, Finset.mem_filter] at hu hv
    have hadj := hC u hu.1 v hv.1 hne
    simp only [k33Graph, decide_eq_true_eq] at hadj
    omega
  · rcases Finset.one_lt_card.mp hR with ⟨u, hu, v, hv, hne⟩
    simp only [rightS, Finset.mem_filter] at hu hv
    have hadj := hC u hu.1 v hv.1 hne
    simp only [k33Graph, decide_eq_true_eq] at hadj
    omega

/-- Concrete `3`-regular `12`-vertex triangle-free witness: `K_{3, 3} ⊔ K_{3, 3}` (`m = 18`, `t = 0`). -/
def twoK33Graph : FinGraph 12 :=
  disjointUnion k33Graph k33Graph

/-- Concrete `3`-regular `12`-vertex triangle-rich witness: `3 K_4` (`m = 18`, `t = 12`). -/
def threeK4Graph : FinGraph 12 :=
  disjointUnion (completeGraph 4) (disjointUnion (completeGraph 4) (completeGraph 4))

/-- **`3`-Regular `K_{3,3} ⊔ K_{3,3}` (`0`) vs. `3 K_4` (`12`) Complete Degree & Star-Moment
Indistinguishability (`witness_elrs17_3reg_pair_query_necessity`):**
Both `twoK33Graph` and `threeK4Graph` have `n = 12`, `m = 18`, EVERY vertex has degree `3`, EVERY
1-hop neighbor has degree `3`, and EVERY `s`-star moment `ν_s` is IDENTICAL for ALL `s : ℕ`
(`ν_1 = 36, ν_2 = 36, ν_3 = 12`), yet `triangleCount twoK33Graph = 0` whereas
`triangleCount threeK4Graph = 12`! -/
theorem witness_elrs17_3reg_pair_query_necessity :
    (∀ u : Fin 12, deg twoK33Graph u = 3) ∧
    (∀ u : Fin 12, deg threeK4Graph u = 3) ∧
    numEdges twoK33Graph = 18 ∧
    numEdges threeK4Graph = 18 ∧
    (∀ s : ℕ, starCount twoK33Graph s = starCount threeK4Graph s) ∧
    triangleCount twoK33Graph = 0 ∧
    triangleCount threeK4Graph = 12 := by
  have hdeg1 : ∀ u : Fin 12, deg twoK33Graph u = 3 := by
    intro u
    unfold twoK33Graph
    by_cases hlt : u.val < 6
    · have hfe : (⟨u.val, by omega⟩ : Fin 12) = u := Fin.ext rfl
      rw [← hfe, deg_disjointUnion_left k33Graph k33Graph ⟨u.val, hlt⟩, deg_k33Graph]
    · have hfe : (⟨6 + (u.val - 6), by omega⟩ : Fin 12) = u := Fin.ext (by dsimp only; omega)
      rw [← hfe, deg_disjointUnion_right k33Graph k33Graph ⟨u.val - 6, by omega⟩, deg_k33Graph]
  have hdeg2 : ∀ u : Fin 12, deg threeK4Graph u = 3 := by
    intro u
    unfold threeK4Graph
    by_cases hlt : u.val < 4
    · have hfe : (⟨u.val, by omega⟩ : Fin 12) = u := Fin.ext rfl
      rw [← hfe, deg_disjointUnion_left (completeGraph 4) _ ⟨u.val, hlt⟩, deg_completeGraph]
    · have hfe : (⟨4 + (u.val - 4), by omega⟩ : Fin 12) = u := Fin.ext (by dsimp only; omega)
      rw [← hfe, deg_disjointUnion_right (completeGraph 4) _ ⟨u.val - 4, by omega⟩]
      by_cases hlt2 : u.val - 4 < 4
      · have hfe2 : (⟨u.val - 4, by omega⟩ : Fin 8) = ⟨u.val - 4, by omega⟩ := rfl
        rw [deg_disjointUnion_left (completeGraph 4) (completeGraph 4) ⟨u.val - 4, hlt2⟩,
          deg_completeGraph]
      · have hfe2 : (⟨4 + (u.val - 4 - 4), by omega⟩ : Fin 8) = ⟨u.val - 4, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [← hfe2,
          deg_disjointUnion_right (completeGraph 4) (completeGraph 4) ⟨u.val - 4 - 4, by omega⟩,
          deg_completeGraph]
  have hm1 : numEdges twoK33Graph = 18 := by
    unfold twoK33Graph; rw [numEdges_disjointUnion, numEdges_k33Graph]
  have hm2 : numEdges threeK4Graph = 18 := by
    have hsum := sum_deg_eq_two_mul_numEdges threeK4Graph
    simp [hdeg2] at hsum; omega
  have hstar : ∀ s : ℕ, starCount twoK33Graph s = starCount threeK4Graph s := by
    intro s; unfold starCount; simp [hdeg1, hdeg2]
  have ht1 : triangleCount twoK33Graph = 0 := by
    unfold triangleCount twoK33Graph
    rw [cliqueCount_disjointUnion _ _ (by omega)]
    exact by
      change triangleCount k33Graph + triangleCount k33Graph = 0
      rw [triangleCount_k33Graph]
  have ht2 : triangleCount threeK4Graph = 12 := by
    unfold triangleCount threeK4Graph
    rw [cliqueCount_disjointUnion _ _ (by omega), cliqueCount_disjointUnion _ _ (by omega),
      cliqueCount_completeGraph]
    decide
  exact ⟨hdeg1, hdeg2, hm1, hm2, hstar, ht1, ht2⟩

/-- Block index `u / 12 ∈ Fin r` for a vertex `u : Fin (12 * r)`. -/
def blockIdx {r : ℕ} (u : Fin (12 * r)) : Fin r :=
  ⟨u.val / 12, Nat.div_lt_of_lt_mul (by omega)⟩

/-- Local intra-block vertex index `u % 12 ∈ Fin 12` for a vertex `u : Fin (12 * r)`. -/
def localIdx {r : ℕ} (u : Fin (12 * r)) : Fin 12 :=
  ⟨u.val % 12, Nat.mod_lt _ (by omega)⟩

/-- `r`-block `3`-regular graph on `12 * r` vertices where block `b₀` is `threeK4Graph` if `planted`
is `some b₀` (`12` triangles) and every other block is `twoK33Graph` (`0` triangles). -/
def block3RegGraph (r : ℕ) (planted : Option (Fin r)) : FinGraph (12 * r) where
  adj := fun u v =>
    if blockIdx u = blockIdx v then
      if planted = some (blockIdx u) then threeK4Graph.adj (localIdx u) (localIdx v)
      else twoK33Graph.adj (localIdx u) (localIdx v)
    else false
  symm := fun u v => by
    by_cases h : blockIdx u = blockIdx v
    · have h1 : (if blockIdx u = blockIdx v then
          if planted = some (blockIdx u) then threeK4Graph.adj (localIdx u) (localIdx v)
          else twoK33Graph.adj (localIdx u) (localIdx v)
        else false) =
        (if planted = some (blockIdx u) then threeK4Graph.adj (localIdx u) (localIdx v)
         else twoK33Graph.adj (localIdx u) (localIdx v)) :=
        ite_eq_left_iff.mpr (fun hn => absurd h hn)
      have h2 : (if blockIdx v = blockIdx u then
          if planted = some (blockIdx v) then threeK4Graph.adj (localIdx v) (localIdx u)
          else twoK33Graph.adj (localIdx v) (localIdx u)
        else false) =
        (if planted = some (blockIdx v) then threeK4Graph.adj (localIdx v) (localIdx u)
         else twoK33Graph.adj (localIdx v) (localIdx u)) :=
        ite_eq_left_iff.mpr (fun hn => absurd h.symm hn)
      rw [h1, h2, h]
      split_ifs
      · exact threeK4Graph.symm _ _
      · exact twoK33Graph.symm _ _
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h),
        ite_eq_right_iff.mpr (fun hp => absurd hp.symm h)]
  loopless := fun u => by
    rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
    split_ifs
    · exact threeK4Graph.loopless _
    · exact twoK33Graph.loopless _

/-- Every vertex in `block3RegGraph r planted` has degree `3` (universal `3`-regularity!). -/
theorem deg_block3RegGraph (r : ℕ) (planted : Option (Fin r)) (u : Fin (12 * r)) :
    deg (block3RegGraph r planted) u = 3 := by
  let b : Fin r := blockIdx u
  let lu : Fin 12 := localIdx u
  let localG : FinGraph 12 := if planted = some b then threeK4Graph else twoK33Graph
  have hbij : deg (block3RegGraph r planted) u = deg localG lu := by
    unfold deg
    refine Finset.card_bij (fun v _ => localIdx v) ?_ ?_ ?_
    · intro v hv
      rw [mem_neighbors] at hv ⊢
      dsimp only [block3RegGraph] at hv
      by_cases hblk : blockIdx u = blockIdx v
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hblk hn)] at hv
        by_cases hp : planted = some b
        · have hv' : threeK4Graph.adj (localIdx u) (localIdx v) = true := by
            rwa [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at hv
          have hg : localG = threeK4Graph := ite_eq_left_iff.mpr (fun hn => absurd hp hn)
          rw [hg]; exact hv'
        · have hv' : twoK33Graph.adj (localIdx u) (localIdx v) = true := by
            rwa [ite_eq_right_iff.mpr (fun h => absurd h hp)] at hv
          have hg : localG = twoK33Graph := ite_eq_right_iff.mpr (fun h => absurd h hp)
          rw [hg]; exact hv'
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hblk)] at hv
        exact absurd hv Bool.false_ne_true
    · intro v₁ hv₁ v₂ hv₂ hEq
      rw [mem_neighbors] at hv₁ hv₂
      dsimp only [block3RegGraph] at hv₁ hv₂
      have hb₁ : blockIdx u = blockIdx v₁ := by
        by_contra h
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)] at hv₁
        exact Bool.false_ne_true hv₁
      have hb₂ : blockIdx u = blockIdx v₂ := by
        by_contra h
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)] at hv₂
        exact Bool.false_ne_true hv₂
      have hd1 : u.val / 12 = v₁.val / 12 := congrArg Fin.val hb₁
      have hd2 : u.val / 12 = v₂.val / 12 := congrArg Fin.val hb₂
      have hm : v₁.val % 12 = v₂.val % 12 := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · intro lv hlv
      rw [mem_neighbors] at hlv
      let v : Fin (12 * r) := ⟨12 * b.val + lv.val, by
        have h1 : b.val + 1 ≤ r := b.isLt; have h2 : lv.val < 12 := lv.isLt; omega⟩
      have hv_div : v.val / 12 = b.val := by
        have h2 : lv.val < 12 := lv.isLt; dsimp [v]; omega
      have hv_mod : v.val % 12 = lv.val := by
        have h2 : lv.val < 12 := lv.isLt; dsimp [v]; omega
      have hblk : blockIdx u = blockIdx v := Fin.ext hv_div.symm
      have hloc : localIdx v = lv := Fin.ext hv_mod
      refine ⟨v, ?_, hloc⟩
      rw [mem_neighbors]
      dsimp only [block3RegGraph]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hblk hn), hloc]
      by_cases hp : planted = some b
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hp hn)]
        have hg : localG = threeK4Graph := ite_eq_left_iff.mpr (fun hn => absurd hp hn)
        rw [hg] at hlv; exact hlv
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hp)]
        have hg : localG = twoK33Graph := ite_eq_right_iff.mpr (fun h => absurd h hp)
        rw [hg] at hlv; exact hlv
  rw [hbij]
  unfold localG
  split_ifs
  · exact witness_elrs17_3reg_pair_query_necessity.2.1 lu
  · exact witness_elrs17_3reg_pair_query_necessity.1 lu

/-- Exact edge count of `block3RegGraph r planted`: `numEdges = 18 * r`. -/
theorem numEdges_block3RegGraph (r : ℕ) (planted : Option (Fin r)) :
    numEdges (block3RegGraph r planted) = 18 * r := by
  have h := sum_deg_eq_two_mul_numEdges (block3RegGraph r planted)
  simp [deg_block3RegGraph] at h
  omega

/-- **`3`-Regular `Ω(m)` Triangle-Detection & Pair-Query Necessity Lower Bound
(`elrs17_3reg_omega_m_lb`):**
On `r` disjoint `12`-vertex `3`-regular blocks (`n = 12 r`, `m = 18 r` edges):
1. EVERY `block3RegGraph r planted` is `3`-regular (`numEdges = 18 * r`) and has IDENTICAL
   `s`-star moments `ν_s` for ALL `s`, so ANY degree-only algorithm has ZERO distinguishing power
   (`evalDegTree T (block3RegGraph r none) = evalDegTree T (block3RegGraph r (some b))`);
2. Even in the FULL general-graph model (degree + neighbor + pair), distinguishing `block3RegGraph r none`
   (`0` triangles) from every single-planted-block `block3RegGraph r (some b)` (`12` triangles) with
   success probability `≥ 2/3` requires **`r ≤ 6 * q`**, hence **`m = 18 * r ≤ 108 * q`** (`q = Ω(m)`)! -/
theorem elrs17_3reg_omega_m_lb {r q rAlg : ℕ} (_hr : 1 ≤ r)
    (A : RandGenQueryAlg (12 * r) Bool q rAlg)
    (hNone : (2 / 3 : ℚ) ≤ ∑ j : Fin rAlg,
      if evalGenTree (A.tree j) (block3RegGraph r none) = false then A.dist.prob j else 0)
    (hSome : ∀ b : Fin r,
      (2 / 3 : ℚ) ≤ ∑ j : Fin rAlg,
        if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true then A.dist.prob j else 0) :
    (∀ {qD : ℕ} {Out : Type} (T : DegQueryTree (12 * r) Out qD) (b : Fin r),
      evalDegTree T (block3RegGraph r none) = evalDegTree T (block3RegGraph r (some b))) ∧
    r ≤ 6 * q ∧
    numEdges (block3RegGraph r none) ≤ 108 * q := by
  have hdeg_blind : ∀ {qD : ℕ} {Out : Type} (T : DegQueryTree (12 * r) Out qD) (b : Fin r),
      evalDegTree T (block3RegGraph r none) = evalDegTree T (block3RegGraph r (some b)) := by
    intro qD Out T b
    refine evalDegTree_eq_of_deg_eq T _ _ (fun v _ => ?_)
    rw [deg_block3RegGraph, deg_block3RegGraph]
  have hdet_sum : ∀ j : Fin rAlg,
      (r : ℚ) - 2 * (q : ℚ) ≤ ∑ b : Fin r,
        ((if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true then (0 : ℚ) else 1) +
         (if evalGenTree (A.tree j) (block3RegGraph r none) = false then (0 : ℚ) else 1)) := by
    intro j
    let Q := touchedVerts (A.tree j) (block3RegGraph r none)
    let hitBlocks : Finset (Fin r) := Q.image blockIdx
    let missedBlocks : Finset (Fin r) := Finset.univ \ hitBlocks
    have hhit_card : hitBlocks.card ≤ 2 * q :=
      le_trans Finset.card_image_le (touchedVerts_card_le_two_mul_q (A.tree j) _)
    have hmiss_card : r ≤ missedBlocks.card + 2 * q := by
      have h1 : (Finset.univ : Finset (Fin r)).card ≤ missedBlocks.card + hitBlocks.card := by
        have hsub : (Finset.univ : Finset (Fin r)) ⊆ missedBlocks ∪ hitBlocks := fun b _ => by
          by_cases hb : b ∈ hitBlocks
          · exact Finset.mem_union_right _ hb
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hge1 : ∀ b ∈ missedBlocks,
        (1 : ℚ) ≤
          (if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true then (0 : ℚ) else 1) +
          (if evalGenTree (A.tree j) (block3RegGraph r none) = false then (0 : ℚ) else 1) := by
      intro b hb
      have hb_not : b ∉ hitBlocks := (Finset.mem_sdiff.mp hb).2
      have hEq : evalGenTree (A.tree j) (block3RegGraph r none) =
          evalGenTree (A.tree j) (block3RegGraph r (some b)) := by
        refine evalGenTree_eq_of_adj_eq (A.tree j) _ _ (fun u hu w => ?_)
        have hub : blockIdx u ≠ b := fun hEqb => hb_not (Finset.mem_image.mpr ⟨u, hu, hEqb⟩)
        dsimp only [block3RegGraph]
        by_cases hblk : blockIdx u = blockIdx w
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hblk hn),
            ite_eq_left_iff.mpr (fun hn => absurd hblk hn)]
          have hnone : (none : Option (Fin r)) ≠ some (blockIdx u) := by simp
          have hsome : some b ≠ some (blockIdx u) := fun h => hub (Option.some.inj h).symm
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnone),
            ite_eq_right_iff.mpr (fun h => absurd h hsome)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hblk),
            ite_eq_right_iff.mpr (fun h => absurd h hblk)]
      rw [← hEq]
      cases evalGenTree (A.tree j) (block3RegGraph r none) <;> norm_num
    have hnn : ∀ b : Fin r,
        (0 : ℚ) ≤
          (if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true then (0 : ℚ) else 1) +
          (if evalGenTree (A.tree j) (block3RegGraph r none) = false then (0 : ℚ) else 1) := by
      intro b; split_ifs <;> norm_num
    have hq_cast : (r : ℚ) - 2 * (q : ℚ) ≤ (missedBlocks.card : ℚ) := by
      have hcast : (r : ℚ) ≤ (missedBlocks.card : ℚ) + 2 * (q : ℚ) := by exact_mod_cast hmiss_card
      linarith
    calc
      (r : ℚ) - 2 * (q : ℚ) ≤ (missedBlocks.card : ℚ) := hq_cast
      _ = ∑ _b ∈ missedBlocks, (1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ b ∈ missedBlocks, _ := Finset.sum_le_sum hge1
      _ ≤ ∑ b : Fin r, _ := Finset.sum_le_univ_sum_of_nonneg hnn
  have hlow : (r : ℚ) - 2 * (q : ℚ) ≤
      ∑ j : Fin rAlg, A.dist.prob j * (∑ b : Fin r,
        ((if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true then (0 : ℚ) else 1) +
         (if evalGenTree (A.tree j) (block3RegGraph r none) = false then (0 : ℚ) else 1))) := by
    calc
      (r : ℚ) - 2 * (q : ℚ)
          = ∑ j : Fin rAlg, A.dist.prob j * ((r : ℚ) - 2 * (q : ℚ)) := by
            rw [← Finset.sum_mul, A.dist.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hdet_sum j) (A.dist.nonneg j))
  have hhi : ∑ j : Fin rAlg, A.dist.prob j * (∑ b : Fin r,
        ((if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true then (0 : ℚ) else 1) +
         (if evalGenTree (A.tree j) (block3RegGraph r none) = false then (0 : ℚ) else 1))) ≤
      (2 / 3 : ℚ) * (r : ℚ) := by
    have hswap : ∑ j : Fin rAlg, A.dist.prob j * (∑ b : Fin r,
        ((if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true then (0 : ℚ) else 1) +
         (if evalGenTree (A.tree j) (block3RegGraph r none) = false then (0 : ℚ) else 1))) =
        ∑ b : Fin r,
          ((∑ j : Fin rAlg, A.dist.prob j *
              (if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true
                then (0 : ℚ) else 1)) +
           (∑ j : Fin rAlg, A.dist.prob j *
              (if evalGenTree (A.tree j) (block3RegGraph r none) = false
                then (0 : ℚ) else 1))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hswap]
    have hterm : ∀ b : Fin r,
        (∑ j : Fin rAlg, A.dist.prob j *
            (if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true
              then (0 : ℚ) else 1)) +
        (∑ j : Fin rAlg, A.dist.prob j *
            (if evalGenTree (A.tree j) (block3RegGraph r none) = false
              then (0 : ℚ) else 1)) ≤ 2 / 3 := by
      intro b
      have hS := hSome b
      have hS' : ∑ j : Fin rAlg, A.dist.prob j *
          (if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true
            then (0 : ℚ) else 1) ≤ 1 / 3 := by
        have htot : (∑ j : Fin rAlg, if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true
              then A.dist.prob j else 0) +
            (∑ j : Fin rAlg, A.dist.prob j *
              (if evalGenTree (A.tree j) (block3RegGraph r (some b)) = true
                then (0 : ℚ) else 1)) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc
            _ = ∑ j : Fin rAlg, A.dist.prob j :=
              Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
            _ = 1 := A.dist.sum_one
        linarith
      have hN' : ∑ j : Fin rAlg, A.dist.prob j *
          (if evalGenTree (A.tree j) (block3RegGraph r none) = false
            then (0 : ℚ) else 1) ≤ 1 / 3 := by
        have htot : (∑ j : Fin rAlg, if evalGenTree (A.tree j) (block3RegGraph r none) = false
              then A.dist.prob j else 0) +
            (∑ j : Fin rAlg, A.dist.prob j *
              (if evalGenTree (A.tree j) (block3RegGraph r none) = false
                then (0 : ℚ) else 1)) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc
            _ = ∑ j : Fin rAlg, A.dist.prob j :=
              Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
            _ = 1 := A.dist.sum_one
        linarith
      linarith
    calc
      _ ≤ ∑ _b : Fin r, (2 / 3 : ℚ) := Finset.sum_le_sum (fun b _ => hterm b)
      _ = (2 / 3 : ℚ) * (r : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hrq : (r : ℚ) ≤ 6 * (q : ℚ) := by linarith
  have hrlb : r ≤ 6 * q := by exact_mod_cast hrq
  refine ⟨hdeg_blind, hrlb, ?_⟩
  rw [numEdges_block3RegGraph]
  omega

/-- The `(d - 1)`-regular crown graph `K_{d, d} \ M` on `2 * d` vertices (`m = d(d - 1)`, `t = 0`). -/
def crownGraph (d : ℕ) : FinGraph (2 * d) where
  adj := fun u v =>
    decide (((u.val < d ∧ d ≤ v.val) ∨ (v.val < d ∧ d ≤ u.val)) ∧ u.val % d ≠ v.val % d)
  symm := fun u v => by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; tauto
  loopless := fun u => by
    simp only [decide_eq_false_iff_not]; tauto

/-- The `(d - 1)`-regular clique pair `K_d ⊔ K_d` on `2 * d` vertices (`m = d(d - 1)`,
`t = 2 * C(d, 3)`). -/
def twoKdGraph (d : ℕ) : FinGraph (d + d) :=
  disjointUnion (completeGraph d) (completeGraph d)

/-- **Immediate `O(1)` Pair-Query Wedge-Closure Separation (`crownGraph` vs. `twoKdGraph`):**
In `crownGraph d`, EVERY `2`-path `(v, u, w)` (`v, w ∈ N(u), v ≠ w`) has **`adj v w = false`**
(`0%` closed wedges), whereas in `twoKdGraph d`, EVERY `2`-path `(v, u, w)` has **`adj v w = true`**
(`100%` closed wedges, giving `t = 2 * C(d, 3)` triangles detected by `1` pair query!). -/
theorem elrs17_pair_query_wedge_closure_separation (d : ℕ) :
    (∀ u v w : Fin (2 * d),
      (crownGraph d).adj u v = true → (crownGraph d).adj u w = true → v ≠ w →
      (crownGraph d).adj v w = false) ∧
    (∀ u v w : Fin (d + d),
      (twoKdGraph d).adj u v = true → (twoKdGraph d).adj u w = true → v ≠ w →
      (twoKdGraph d).adj v w = true) ∧
    triangleCount (twoKdGraph d) = 2 * Nat.choose d 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v w huv huw _
    simp only [crownGraph, decide_eq_true_eq, decide_eq_false_iff_not] at huv huw ⊢
    omega
  · intro u v w huv huw hvw
    simp only [twoKdGraph, disjointUnion] at huv huw ⊢
    by_cases hu : u.val < d
    · simp only [hu, ↓reduceDIte] at huv huw
      have hv : v.val < d := by
        by_contra h; simp only [h, ↓reduceDIte] at huv; exact Bool.false_ne_true huv
      have hw : w.val < d := by
        by_contra h; simp only [h, ↓reduceDIte] at huw; exact Bool.false_ne_true huw
      simp only [hv, hw, ↓reduceDIte, completeGraph, decide_eq_true_eq]
      intro hEq; exact hvw (Fin.ext (congrArg (Fin.val : Fin d → ℕ) hEq))
    · simp only [hu, ↓reduceDIte] at huv huw
      have hv : ¬ (v.val < d) := by
        intro h; simp only [h, ↓reduceDIte] at huv; exact Bool.false_ne_true huv
      have hw : ¬ (w.val < d) := by
        intro h; simp only [h, ↓reduceDIte] at huw; exact Bool.false_ne_true huw
      simp only [hv, hw, ↓reduceDIte, completeGraph, decide_eq_true_eq]
      intro hEq
      have hval : v.val - d = w.val - d := congrArg Fin.val hEq
      exact hvw (Fin.ext (by omega))
  · unfold triangleCount twoKdGraph
    rw [cliqueCount_disjointUnion _ _ (by omega), cliqueCount_completeGraph]
    omega

end PNP.ELRS17ERS20SublinearCliqueCountCore
