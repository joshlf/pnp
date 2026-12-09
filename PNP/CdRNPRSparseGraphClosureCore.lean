/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCMMSubcriticalColoringWidthLB

/-!
# Locally Sparse Graph Closure and Structured Colouring Core

Formalizes the combinatorial graph-closure machinery of Conneryd, de Rezende, Nordström, Pang,
and Risse (*FOCS 2023*, `doi:10.1109/FOCS57990.2023.00007`) for locally `(ℓ, 1 / (3 * Δ))`-sparse
simple graphs:

1. **Fractional Edge Sparsity & Local 3-Colourability (`Section 1`):**
   - `IsEdgeSparse G ℓ num den` encodes exact rational `(ℓ, num / den)`-sparsity: every vertex
     subset `U` of size `|U| ≤ ℓ` satisfies `den * |E(G[U])| ≤ (den + num) * |U|`.
   - Proves Lemma 2.6 (`isEdgeSparse_local_threeColorable`): whenever `2 * num < den` (`ε < 1/2`),
     every induced subgraph `G[U]` on `|U| ≤ ℓ` vertices is properly 3-colourable.
   - Exhibits `K_4` (`completeGraph4_sparse_half_not_threeColorable`) showing the strict threshold
     `ε < 1/2` is sharp.
   - Proves general `k`-degeneracy greedy colouring (`isDegenerate_implies_kColorable`) and the
     vertex-order descendant geometric-sum bound (`descSet_card_le_of_maxDeg`) with explicit
     `Δ ≥ 2` guard and `Δ = 1, a = 3` boundary counterexample.

2. **Hop- and Lasso-Free Unique Closure (`Section 2`):**
   - Defines closed vertex sets (`IsClosed`, Definition 5.1) forbidding decreasing edges out of `W`,
     2-, 3-, and 4-hops (paths or cycles), and paw-graph lassos.
   - Proves intersection closure (`isClosed_inter`) and existence and uniqueness of the closure
     `closure G ord U` (Proposition 5.2), together with monotonicity and idempotence.

3. **Star Contraction & Structured 3-Colouring (`Section 3`):**
   - Proves that for closed `W`, the exterior neighbourhood `N_{U \ W}(W)` is independent, every
     vertex in it has a unique neighbour in `W`, and its outer stars `B_u` are pairwise disjoint
     induced stars.
   - Contracts the stars `B_u` into `contractStarsGraph` and proves Lemma 5.3
     (`lemma5_3_structured_threeColoring`): `G[U \ (W ∪ N_U(W))]` admits a proper 3-colouring
     making every `N_{U \ W}(u)` (`u ∈ N_{U \ W}(W)`) monochromatic.

4. **Closure Descendant Representation & Linear Size Bound (`Section 4`):**
   - Proves the density-gain step (Claim 5.6) for every 2-, 3-, 4-hop or lasso attached along
     shortest decreasing paths, and deduces Lemma 5.4 (`lemma5_4_closure_eq_desc_small`): for
     `a ≥ 2` and `(ℓ, 1 / (3 * a))`-sparse `G`, `closure G ord U = descSet G ord Z` for a set `Z`
     with `U ⊆ Z` and `|Z| ≤ 25 * |U|`.

## References

- Jonas Conneryd, Susanna F. de Rezende, Jakob Nordström, Shuo Pang, and Kilian Risse (2023),
  *Graph Colouring Is Hard on Average for Polynomial Calculus and Nullstellensatz*,
  *FOCS 2023*, `doi:10.1109/FOCS57990.2023.00007`.
-/

set_option autoImplicit false

namespace PNP.CdRNPRSparseGraphClosureCore

open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BCMMSubcriticalColoringWidthLB

/-! ## Section 1: Fractional Edge Sparsity, Lemma 2.6, & Vertex Linear Orders -/

/-- A simple graph `G` on `n` vertices is `(ℓ, num / den)`-edge-sparse when every vertex subset
`U ⊆ Fin n` of size at most `ℓ` satisfies `den * |E(G[U])| ≤ (den + num) * |U|`. -/
def IsEdgeSparse {n : Nat} (G : SimpleGraphSpec n) (ℓ num den : Nat) : Prop :=
  ∀ U : Finset (Fin n), U.card ≤ ℓ → den * inducedEdgeCount G U ≤ (den + num) * U.card

/-- Monotonicity of `IsEdgeSparse` in the radius `ℓ` and rational excess `num / den`. -/
theorem isEdgeSparse_mono {n : Nat} {G : SimpleGraphSpec n} {ℓ₁ ℓ₂ num₁ den₁ num₂ den₂ : Nat}
    (h : IsEdgeSparse G ℓ₁ num₁ den₁) (hℓ : ℓ₂ ≤ ℓ₁) (hden₁ : 0 < den₁)
    (hratio : num₁ * den₂ ≤ num₂ * den₁) :
    IsEdgeSparse G ℓ₂ num₂ den₂ := by
  intro U hU
  have h1 : den₁ * inducedEdgeCount G U ≤ (den₁ + num₁) * U.card := h U (le_trans hU hℓ)
  have hmul : den₁ * (den₂ * inducedEdgeCount G U) ≤ den₁ * ((den₂ + num₂) * U.card) := by
    calc den₁ * (den₂ * inducedEdgeCount G U)
        = den₂ * (den₁ * inducedEdgeCount G U) := by ring
      _ ≤ den₂ * ((den₁ + num₁) * U.card) := Nat.mul_le_mul_left den₂ h1
      _ = (den₁ * den₂ + num₁ * den₂) * U.card := by ring
      _ ≤ (den₁ * den₂ + num₂ * den₁) * U.card :=
          Nat.mul_le_mul_right U.card (Nat.add_le_add_left hratio _)
      _ = den₁ * ((den₂ + num₂) * U.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hden₁

/-- Every subset `U` satisfying `2 * |E(G[U])| < k * |U|` contains a vertex of induced
degree strictly less than `k`. -/
theorem exists_inducedDeg_lt_of_two_mul_edges_lt {n k : Nat} (G : SimpleGraphSpec n)
    (U : Finset (Fin n)) (h : 2 * inducedEdgeCount G U < k * U.card) :
    ∃ v ∈ U, inducedDeg G U v < k := by
  by_contra hall
  push Not at hall
  have hsum : k * U.card ≤ ∑ v ∈ U, inducedDeg G U v := by
    calc k * U.card = ∑ _v ∈ U, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ U, inducedDeg G U v := Finset.sum_le_sum hall
  rw [sum_inducedDeg_eq_two_mul_inducedEdgeCount] at hsum
  omega

/-- General `k`-degeneracy greedy colouring: if `0 < k` and every nonempty subset `W ⊆ U` satisfies
`2 * |E(G[W])| < k * |W|`, then `G[U]` admits a proper `k`-colouring. -/
theorem isProperOn_of_two_mul_edges_lt {n k : Nat} (G : SimpleGraphSpec n) (hk : 0 < k)
    (U : Finset (Fin n))
    (hdeg : ∀ W : Finset (Fin n), W ⊆ U → W.Nonempty → 2 * inducedEdgeCount G W < k * W.card) :
    ∃ χ : Fin n → Fin k, IsProperOn G U χ := by
  classical
  have aux : ∀ m : Nat, ∀ W : Finset (Fin n), W.card = m →
      (∀ T : Finset (Fin n), T ⊆ W → T.Nonempty → 2 * inducedEdgeCount G T < k * T.card) →
      ∃ χ : Fin n → Fin k, IsProperOn G W χ := by
    intro m
    induction m with
    | zero =>
        intro W hcard _
        have hW : W = ∅ := Finset.card_eq_zero.mp hcard
        subst hW
        exact ⟨fun _ => ⟨0, hk⟩, fun _ hu => absurd hu (Finset.notMem_empty _)⟩
    | succ m ih =>
        intro W hcard hWdeg
        have hne : W.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hvW, hvdeg⟩ := exists_inducedDeg_lt_of_two_mul_edges_lt G W
          (hWdeg W (Finset.Subset.refl W) hne)
        let W' := W.erase v
        have hcard' : W'.card = m := by
          rw [Finset.card_erase_of_mem hvW, hcard]
          omega
        obtain ⟨χ', hχ'⟩ := ih W' hcard' (fun T hT => hWdeg T (hT.trans (Finset.erase_subset v W)))
        let nbrsInW := W.filter (fun u => G.adj v u = true)
        let usedColors : Finset (Fin k) := nbrsInW.image χ'
        have hcard_used : usedColors.card < k := by
          have h1 : usedColors.card ≤ nbrsInW.card := Finset.card_image_le
          exact lt_of_le_of_lt h1 hvdeg
        have hex_free : ∃ c : Fin k, c ∉ usedColors := by
          by_contra hno
          push Not at hno
          have hsub : (Finset.univ : Finset (Fin k)) ⊆ usedColors :=
            fun c _ => hno c
          have hle : k ≤ usedColors.card := by
            simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
          omega
        obtain ⟨c₀, hc₀⟩ := hex_free
        refine ⟨fun u => if u = v then c₀ else χ' u, ?_⟩
        intro a ha b hb hadj
        by_cases hav : a = v
        · subst hav
          have hbv : b ≠ a := fun h => by
            subst h
            rw [G.irrefl] at hadj
            cases hadj
          simp only [↓reduceIte, hbv]
          intro heq
          apply hc₀
          refine Finset.mem_image.mpr ⟨b, ?_, heq.symm⟩
          exact Finset.mem_filter.mpr ⟨hb, hadj⟩
        · by_cases hbv : b = v
          · subst hbv
            simp only [hav, ↓reduceIte]
            intro heq
            apply hc₀
            refine Finset.mem_image.mpr ⟨a, ?_, heq⟩
            exact Finset.mem_filter.mpr ⟨ha, by rw [G.symm]; exact hadj⟩
          · simp only [hav, hbv, ↓reduceIte]
            exact hχ' a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hadj
  exact aux U.card U rfl hdeg

/-- Global `k`-degeneracy implies `k`-colourability: if `0 < k` and every nonempty vertex subset
`W` satisfies `2 * |E(G[W])| < k * |W|`, then `G` is `k`-colourable. -/
theorem isDegenerate_implies_kColorable {n k : Nat} (G : SimpleGraphSpec n) (hk : 0 < k)
    (hdeg : ∀ W : Finset (Fin n), W.Nonempty → 2 * inducedEdgeCount G W < k * W.card) :
    IsKColorable G k := by
  obtain ⟨χ, hχ⟩ := isProperOn_of_two_mul_edges_lt G hk Finset.univ (fun W _ hne => hdeg W hne)
  exact ⟨χ, (isProperOn_univ_iff G χ).mp hχ⟩

/-- **Lemma 2.6 (Local 3-Colourability of Sparse Graphs):** if `G` is `(ℓ, num / den)`-sparse with
`2 * num < den` (`ε < 1/2`), then every induced subgraph `G[U]` of size `|U| ≤ ℓ` is properly
3-colourable. -/
theorem isEdgeSparse_local_threeColorable {n ℓ num den : Nat} (G : SimpleGraphSpec n)
    (hsparse : IsEdgeSparse G ℓ num den) (heps : 2 * num < den)
    (U : Finset (Fin n)) (hU : U.card ≤ ℓ) :
    ∃ χ : Fin n → Fin 3, IsProperOn G U χ := by
  apply isProperOn_of_two_mul_edges_lt G (by decide : 0 < 3) U
  intro W hWU hWne
  have hWcard : W.card ≤ ℓ := le_trans (Finset.card_le_card hWU) hU
  have hsp : den * inducedEdgeCount G W ≤ (den + num) * W.card := hsparse W hWcard
  have hpos : 0 < W.card := Finset.card_pos.mpr hWne
  have hmul : den * (2 * inducedEdgeCount G W) < den * (3 * W.card) := by
    calc den * (2 * inducedEdgeCount G W)
        = 2 * (den * inducedEdgeCount G W) := by ring
      _ ≤ 2 * ((den + num) * W.card) := Nat.mul_le_mul_left 2 hsp
      _ = (2 * den + 2 * num) * W.card := by ring
      _ < (2 * den + den) * W.card :=
          Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left heps (2 * den)) hpos
      _ = den * (3 * W.card) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Corollary of Lemma 2.6 for any `k ≥ 3`: an `(ℓ, num / den)`-sparse graph with `2 * num < den`
is locally `k`-colourable on every subset `U` of size `|U| ≤ ℓ`. -/
theorem isEdgeSparse_local_kColorable {n ℓ num den k : Nat} (G : SimpleGraphSpec n)
    (hsparse : IsEdgeSparse G ℓ num den) (heps : 2 * num < den) (hk : 3 ≤ k)
    (U : Finset (Fin n)) (hU : U.card ≤ ℓ) :
    ∃ χ : Fin n → Fin k, IsProperOn G U χ := by
  obtain ⟨χ, hχ⟩ := isEdgeSparse_local_threeColorable G hsparse heps U hU
  refine ⟨fun v => Fin.castLE hk (χ v), fun u hu v hv hadj heq => ?_⟩
  exact hχ u hu v hv hadj (Fin.ext (by simpa using congrArg Fin.val heq))

/-- The complete graph `K_4` on `Fin 4`. -/
def completeGraph4 : SimpleGraphSpec 4 where
  adj := fun u v => decide (u ≠ v)
  symm := fun u v => by
    simp only [ne_eq, decide_eq_decide]
    exact ne_comm
  irrefl := fun u => by simp

/-- Sharpness of the strict inequality `ε < 1/2` in Lemma 2.6: `K_4` is `(4, 1/2)`-sparse
(`2 * |E(U)| ≤ 3 * |U|` for every `U ⊆ Fin 4`), yet `K_4` is not 3-colourable. -/
theorem completeGraph4_sparse_half_not_threeColorable :
    IsEdgeSparse completeGraph4 4 1 2 ∧ ¬ IsKColorable completeGraph4 3 := by
  constructor
  · intro U _
    have hdeg : ∀ v ∈ U, inducedDeg completeGraph4 U v ≤ U.card - 1 := by
      intro v hv
      have hsub : U.filter (fun u => completeGraph4.adj v u = true) ⊆ U.erase v := by
        intro u hu
        simp only [Finset.mem_filter, completeGraph4, ne_eq, decide_eq_true_eq] at hu
        exact Finset.mem_erase.mpr ⟨Ne.symm hu.2, hu.1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv] at hcard
      exact hcard
    have hsum : 2 * inducedEdgeCount completeGraph4 U ≤ U.card * (U.card - 1) := by
      rw [← sum_inducedDeg_eq_two_mul_inducedEdgeCount]
      calc ∑ v ∈ U, inducedDeg completeGraph4 U v
          ≤ ∑ _v ∈ U, (U.card - 1) := Finset.sum_le_sum hdeg
        _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hU4 : U.card ≤ 4 := le_trans (Finset.card_le_univ U) (by simp)
    have hmul : U.card * (U.card - 1) ≤ 3 * U.card := by
      have h3 : U.card - 1 ≤ 3 := by omega
      calc U.card * (U.card - 1) ≤ U.card * 3 := Nat.mul_le_mul_left _ h3
        _ = 3 * U.card := Nat.mul_comm _ _
    exact le_trans hsum hmul
  · rintro ⟨χ, hχ⟩
    have hinj : Function.Injective χ := by
      intro u v heq
      by_contra hne
      have hadj : completeGraph4.adj u v = true := by simp [completeGraph4, hne]
      exact hχ u v hadj heq
    have hcard := Fintype.card_le_of_injective χ hinj
    simp at hcard

/-- A strict linear order on the vertex set `Fin n`. -/
structure VertexOrder (n : Nat) where
  lt : Fin n → Fin n → Prop
  irrefl : ∀ v, ¬ lt v v
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, a ≠ b → lt a b ∨ lt b a

/-- Asymmetry of a `VertexOrder`. -/
theorem VertexOrder.asymm {n : Nat} (ord : VertexOrder n) {a b : Fin n} (h : ord.lt a b) :
    ¬ ord.lt b a :=
  fun hba => ord.irrefl a (ord.trans h hba)

/-- Distinctness from strict vertex ordering. -/
theorem VertexOrder.ne_of_lt {n : Nat} (ord : VertexOrder n) {a b : Fin n} (h : ord.lt a b) :
    a ≠ b :=
  fun heq => ord.irrefl a (heq ▸ h)

/-- A decreasing path in `G` with respect to `ord` is a nonempty vertex list whose consecutive
elements are adjacent in `G` and strictly decreasing under `ord.lt`. -/
inductive IsDecPath {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) :
    List (Fin n) → Prop where
  | single (v : Fin n) : IsDecPath G ord [v]
  | cons {u v : Fin n} {tl : List (Fin n)} :
      G.adj u v = true → ord.lt v u → IsDecPath G ord (v :: tl) →
      IsDecPath G ord (u :: v :: tl)

/-- Every decreasing path is nonempty. -/
theorem IsDecPath.ne_nil {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {P : List (Fin n)} (hP : IsDecPath G ord P) : P ≠ [] := by
  cases hP <;> simp

/-- Every vertex in a decreasing path is less than or equal to its head under `ord`. -/
theorem IsDecPath.lt_or_eq_head {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n} :
    ∀ {u : Fin n} {tl : List (Fin n)}, IsDecPath G ord (u :: tl) →
      ∀ w ∈ u :: tl, w = u ∨ ord.lt w u := by
  have aux : ∀ {P : List (Fin n)}, IsDecPath G ord P →
      ∀ {u : Fin n} {tl : List (Fin n)}, P = u :: tl →
      ∀ w ∈ u :: tl, w = u ∨ ord.lt w u := by
    intro P hP
    induction hP with
    | single v =>
        intro u tl heq w hw
        injection heq with hu htl
        subst hu; subst htl
        rw [List.mem_singleton] at hw
        exact Or.inl hw
    | @cons a b rest hadj hlt hrest ih =>
        intro u tl heq w hw
        injection heq with hu htl
        subst hu; subst htl
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inl rfl
        · rcases ih rfl w hw' with rfl | hwb
          · exact Or.inr hlt
          · exact Or.inr (ord.trans hwb hlt)
  intro u tl hP
  exact aux hP rfl

/-- Every decreasing path has pairwise distinct vertices (`Nodup`). -/
theorem IsDecPath.nodup {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {P : List (Fin n)} (hP : IsDecPath G ord P) : P.Nodup := by
  induction hP with
  | single v => exact List.nodup_singleton v
  | @cons a b rest hadj hlt hrest ih =>
      rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro ha
      rcases hrest.lt_or_eq_head a ha with rfl | hab
      · exact ord.irrefl a hlt
      · exact ord.asymm hlt hab

/-- Concatenation of two decreasing paths sharing an endpoint is a decreasing path. -/
theorem IsDecPath.append_at {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n} :
    ∀ {P₁ : List (Fin n)} {v : Fin n} {tl₂ : List (Fin n)},
      IsDecPath G ord P₁ → P₁.getLast? = some v → IsDecPath G ord (v :: tl₂) →
      IsDecPath G ord (P₁ ++ tl₂) := by
  intro P₁ v tl₂ hP₁ hlast hP₂
  induction hP₁ with
  | single u =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simpa using hP₂
  | @cons a b rest hadj hlt hrest ih =>
      have hlast' : (b :: rest).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hlast
      have htail := ih hlast'
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast'
          subst hlast'
          simpa using IsDecPath.cons hadj hlt hP₂
      | cons c cs =>
          exact IsDecPath.cons hadj hlt htail

/-- Any suffix `v :: rest` of a decreasing path is itself a decreasing path. -/
theorem IsDecPath.suffix {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n} :
    ∀ {P : List (Fin n)} {v : Fin n}, IsDecPath G ord P → v ∈ P →
      ∃ rest : List (Fin n), IsDecPath G ord (v :: rest) ∧
        (v :: rest).getLast? = P.getLast? ∧
        (∀ x ∈ v :: rest, x ∈ P) ∧ (v :: rest).length ≤ P.length := by
  intro P v hP hv
  induction hP with
  | single u =>
      rw [List.mem_singleton] at hv
      subst hv
      exact ⟨[], IsDecPath.single v, rfl, fun _ hx => hx, le_rfl⟩
  | @cons a b rest hadj hlt hrest ih =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨b :: rest, IsDecPath.cons hadj hlt hrest, rfl, fun _ hx => hx, le_rfl⟩
      · obtain ⟨s, hs, hlast, hsub, hlen⟩ := ih hv'
        refine ⟨s, hs, ?_, fun x hx => List.mem_cons_of_mem a (hsub x hx), ?_⟩
        · simpa [List.getLast?_cons_cons] using hlast
        · simp only [List.length_cons] at hlen ⊢
          omega

/-- Predicate asserting that `v` is a descendant of `u` along a decreasing path in `G`. -/
def IsDescendant {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) (u v : Fin n) : Prop :=
  ∃ P : List (Fin n), IsDecPath G ord P ∧ P.head? = some u ∧ P.getLast? = some v

/-- Every vertex is a descendant of itself. -/
theorem isDescendant_refl {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) (u : Fin n) :
    IsDescendant G ord u u :=
  ⟨[u], IsDecPath.single u, rfl, rfl⟩

/-- Descendant relation is transitive. -/
theorem isDescendant_trans {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n} {a b c : Fin n}
    (hab : IsDescendant G ord a b) (hbc : IsDescendant G ord b c) :
    IsDescendant G ord a c := by
  rcases hab with ⟨P₁, hP₁, hhead₁, hlast₁⟩
  rcases hbc with ⟨P₂, hP₂, hhead₂, hlast₂⟩
  cases P₂ with
  | nil => exact absurd rfl hP₂.ne_nil
  | cons x tl₂ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead₂
      subst hhead₂
      refine ⟨P₁ ++ tl₂, hP₁.append_at hlast₁ hP₂, ?_, ?_⟩
      · cases P₁ with
        | nil => exact absurd rfl hP₁.ne_nil
        | cons y ys => simpa using hhead₁
      · cases tl₂ with
        | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast₂
            subst hlast₂
            simpa using hlast₁
        | cons z zs =>
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z zs)]
            simpa [List.getLast?_cons_cons] using hlast₂

/-- Taking a single decreasing edge extends descendancy. -/
theorem isDescendant_of_step {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n} {u v : Fin n}
    (hadj : G.adj u v = true) (hlt : ord.lt v u) :
    IsDescendant G ord u v :=
  ⟨[u, v], IsDecPath.cons hadj hlt (IsDecPath.single v), rfl, rfl⟩

/-- The set `Desc(U)` of all descendants of vertices in `U` under `ord`. -/
noncomputable def descSet {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∃ u ∈ U, IsDescendant G ord u v

/-- Membership characterization for `descSet`. -/
theorem mem_descSet_iff {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) (v : Fin n) :
    v ∈ descSet G ord U ↔ ∃ u ∈ U, IsDescendant G ord u v := by
  classical
  simp [descSet]

/-- Every set is contained in its set of descendants. -/
theorem subset_descSet {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) : U ⊆ descSet G ord U :=
  fun u hu => (mem_descSet_iff G ord U u).mpr ⟨u, hu, isDescendant_refl G ord u⟩

/-- `descSet` is monotone. -/
theorem descSet_mono {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    {U₁ U₂ : Finset (Fin n)} (h : U₁ ⊆ U₂) :
    descSet G ord U₁ ⊆ descSet G ord U₂ := by
  intro v hv
  rcases (mem_descSet_iff G ord U₁ v).mp hv with ⟨u, hu, hd⟩
  exact (mem_descSet_iff G ord U₂ v).mpr ⟨u, h hu, hd⟩

/-- `descSet` is idempotent. -/
theorem descSet_idem {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) : descSet G ord (descSet G ord U) = descSet G ord U := by
  apply Finset.Subset.antisymm
  · intro w hw
    rcases (mem_descSet_iff G ord _ w).mp hw with ⟨v, hv, hvw⟩
    rcases (mem_descSet_iff G ord U v).mp hv with ⟨u, hu, huv⟩
    exact (mem_descSet_iff G ord U w).mpr ⟨u, hu, isDescendant_trans huv hvw⟩
  · exact subset_descSet G ord _

/-- `descSet` commutes with finite union. -/
theorem descSet_union {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U₁ U₂ : Finset (Fin n)) :
    descSet G ord (U₁ ∪ U₂) = descSet G ord U₁ ∪ descSet G ord U₂ := by
  ext v
  simp only [mem_descSet_iff, Finset.mem_union]
  constructor
  · rintro ⟨u, hu | hu, hd⟩
    · exact Or.inl ⟨u, hu, hd⟩
    · exact Or.inr ⟨u, hu, hd⟩
  · rintro (⟨u, hu, hd⟩ | ⟨u, hu, hd⟩)
    · exact ⟨u, Or.inl hu, hd⟩
    · exact ⟨u, Or.inr hu, hd⟩

/-- `descSet` of the empty set is empty. -/
theorem descSet_empty {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) :
    descSet G ord ∅ = ∅ := by
  ext v
  simp [mem_descSet_iff]

/-- `descSet G ord U` is closed under decreasing edges. -/
theorem descSet_step_mem {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) {u v : Fin n} (hu : u ∈ descSet G ord U)
    (hadj : G.adj u v = true) (hlt : ord.lt v u) :
    v ∈ descSet G ord U := by
  rcases (mem_descSet_iff G ord U u).mp hu with ⟨s, hs, hsu⟩
  exact (mem_descSet_iff G ord U v).mpr ⟨s, hs, isDescendant_trans hsu (isDescendant_of_step hadj hlt)⟩

/-- Geometric sum bound `∑_{j < a} Δ^j ≤ 2 * Δ^{a - 1}` requiring the explicit `2 ≤ Δ` guard. -/
theorem geom_sum_le_two_mul_pow {Δ a : Nat} (hΔ : 2 ≤ Δ) (ha : 1 ≤ a) :
    (∑ j ∈ Finset.range a, Δ ^ j) ≤ 2 * Δ ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [Finset.sum_range_succ, Nat.add_sub_cancel]
        have hih := ih hk
        have hstep : 2 * Δ ^ (k - 1) ≤ Δ ^ k := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hk1, pow_succ, mul_comm]
          exact Nat.mul_le_mul_right _ hΔ
        omega

/-- Sharpness of the `2 ≤ Δ` guard in `geom_sum_le_two_mul_pow`: at `Δ = 1, a = 3`,
`∑_{j < 3} 1^j = 3 > 2 = 2 * 1^2`. -/
theorem geom_sum_fails_at_deg_one :
    2 * (1 : Nat) ^ (3 - 1) < ∑ j ∈ Finset.range 3, (1 : Nat) ^ j := by
  decide

/-- Descendant cardinality bound outside a downward-closed set `T`: if `2 ≤ Δ`, `Desc(T) ⊆ T`,
every vertex of `V \ T` has at most `Δ` neighbours in `V \ T`, and every decreasing path in
`G[V \ T]` has at most `a` vertices (`a ≥ 1`), then any `Z ⊇ T` satisfies
`|Desc(Z)| ≤ 2 * Δ ^ (a - 1) * |Z|`. -/
theorem descSet_card_le_of_maxDeg {n Δ a : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (T Z : Finset (Fin n)) (hΔ : 2 ≤ Δ) (ha : 1 ≤ a) (hTZ : T ⊆ Z)
    (hTdesc : ∀ u ∈ T, ∀ v : Fin n, G.adj u v = true → ord.lt v u → v ∈ T)
    (hmaxDeg : ∀ v : Fin n, v ∉ T → inducedDeg G (Finset.univ \ T) v ≤ Δ)
    (hpathLen : ∀ P : List (Fin n), IsDecPath G ord P → (∀ v ∈ P, v ∉ T) → P.length ≤ a) :
    (descSet G ord Z).card ≤ 2 * Δ ^ (a - 1) * Z.card := by
  classical
  -- Vertices reachable from `u ∉ T` in `G[V \ T]` by a decreasing path of at most `d + 1` vertices.
  let reach : Nat → Fin n → Finset (Fin n) := fun d u =>
    Finset.univ.filter fun w => ∃ P : List (Fin n),
      IsDecPath G ord P ∧ P.head? = some u ∧ P.getLast? = some w ∧
      (∀ x ∈ P, x ∉ T) ∧ P.length ≤ d + 1
  have hreach_card : ∀ d : Nat, ∀ u : Fin n, u ∉ T →
      (reach d u).card ≤ ∑ j ∈ Finset.range (d + 1), Δ ^ j := by
    intro d
    induction d with
    | zero =>
        intro u _
        have hsub : reach 0 u ⊆ {u} := by
          intro w hw
          simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rcases hw with ⟨P, hP, hhead, hlast, _, hlen⟩
          cases P with
          | nil => exact absurd rfl hP.ne_nil
          | cons x xs =>
              cases xs with
              | nil =>
                  simp only [List.head?_cons, Option.some.injEq] at hhead
                  simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                  rw [Finset.mem_singleton, ← hlast, hhead]
              | cons y ys =>
                  simp at hlen
        simpa using Finset.card_le_card hsub
    | succ d ih =>
        intro u huT
        let outN : Finset (Fin n) := (Finset.univ \ T).filter fun v => G.adj u v = true
        have hsub : reach (d + 1) u ⊆ insert u (outN.biUnion (fun v => reach d v)) := by
          intro w hw
          simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rcases hw with ⟨P, hP, hhead, hlast, hnotT, hlen⟩
          cases P with
          | nil => exact absurd rfl hP.ne_nil
          | cons x xs =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              cases xs with
              | nil =>
                  simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                  subst hlast
                  exact Finset.mem_insert_self _ _
              | cons y ys =>
                  cases hP with
                  | cons hadj hlt hrest =>
                      apply Finset.mem_insert_of_mem
                      refine Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩
                      · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                          hnotT y (List.mem_cons_of_mem x (List.mem_cons_self ..))⟩, hadj⟩
                      · simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
                        refine ⟨y :: ys, hrest, rfl, ?_, fun z hz => hnotT z (List.mem_cons_of_mem x hz), ?_⟩
                        · simpa [List.getLast?_cons_cons] using hlast
                        · simp only [List.length_cons] at hlen ⊢
                          omega
        have hout_card : outN.card ≤ Δ := hmaxDeg u huT
        have hbi : (outN.biUnion (fun v => reach d v)).card ≤
            Δ * ∑ j ∈ Finset.range (d + 1), Δ ^ j := by
          calc (outN.biUnion (fun v => reach d v)).card
              ≤ ∑ v ∈ outN, (reach d v).card := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ outN, (∑ j ∈ Finset.range (d + 1), Δ ^ j) := by
                apply Finset.sum_le_sum
                intro v hv
                have hvT : v ∉ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
                exact ih v hvT
            _ = outN.card * ∑ j ∈ Finset.range (d + 1), Δ ^ j := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ Δ * ∑ j ∈ Finset.range (d + 1), Δ ^ j :=
                Nat.mul_le_mul_right _ hout_card
        have hgeom : 1 + Δ * ∑ j ∈ Finset.range (d + 1), Δ ^ j =
            ∑ j ∈ Finset.range (d + 2), Δ ^ j := by
          conv_rhs => rw [Finset.sum_range_succ', pow_zero]
          rw [Finset.mul_sum]
          have hcongr : ∑ x ∈ Finset.range (d + 1), Δ * Δ ^ x =
              ∑ x ∈ Finset.range (d + 1), Δ ^ (x + 1) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [pow_succ, mul_comm]
          rw [hcongr, add_comm]
        calc (reach (d + 1) u).card
            ≤ (insert u (outN.biUnion (fun v => reach d v))).card := Finset.card_le_card hsub
          _ ≤ (outN.biUnion (fun v => reach d v)).card + 1 := Finset.card_insert_le _ _
          _ ≤ Δ * (∑ j ∈ Finset.range (d + 1), Δ ^ j) + 1 := Nat.add_le_add_right hbi 1
          _ = ∑ j ∈ Finset.range (d + 2), Δ ^ j := by rw [add_comm, hgeom]
  -- Every vertex `w ∈ Desc(Z)` either belongs to `T` or lies in `reach (a - 1) u` for `u ∈ Z \ T`.
  have hT_closed_path : ∀ P : List (Fin n), IsDecPath G ord P →
      ∀ u ∈ P, u ∈ T → ∀ v, P.getLast? = some v → v ∈ T := by
    intro P hP
    induction hP with
    | single x =>
        intro u hu huT v hv
        rw [List.mem_singleton] at hu
        simp only [List.getLast?_singleton, Option.some.injEq] at hv
        subst hu; subst hv; exact huT
    | @cons x y ys hadj hlt hrest ih =>
        intro u hu huT v hv
        have hv' : (y :: ys).getLast? = some v := by simpa [List.getLast?_cons_cons] using hv
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ih y (List.mem_cons_self ..) (hTdesc u huT y hadj hlt) v hv'
        · exact ih u hu' huT v hv'
  have hcover : descSet G ord Z ⊆ T ∪ (Z \ T).biUnion (fun u => reach (a - 1) u) := by
    intro w hw
    by_cases hwT : w ∈ T
    · exact Finset.mem_union_left _ hwT
    · apply Finset.mem_union_right
      rcases (mem_descSet_iff G ord Z w).mp hw with ⟨u, huZ, P, hP, hhead, hlast⟩
      have hnotT : ∀ x ∈ P, x ∉ T := fun x hx hxT => hwT (hT_closed_path P hP x hx hxT w hlast)
      have hu_mem : u ∈ P := by
        cases P with
        | nil => exact absurd rfl hP.ne_nil
        | cons x xs =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead; exact List.mem_cons_self ..
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huZ, hnotT u hu_mem⟩, ?_⟩
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlen : P.length ≤ a := hpathLen P hP hnotT
      exact ⟨P, hP, hhead, hlast, hnotT, by omega⟩
  have hcard_bi : ((Z \ T).biUnion (fun u => reach (a - 1) u)).card ≤
      2 * Δ ^ (a - 1) * (Z \ T).card := by
    calc ((Z \ T).biUnion (fun u => reach (a - 1) u)).card
        ≤ ∑ u ∈ Z \ T, (reach (a - 1) u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Z \ T, (2 * Δ ^ (a - 1)) := by
          apply Finset.sum_le_sum
          intro u hu
          have h1 := hreach_card (a - 1) u (Finset.mem_sdiff.mp hu).2
          have h2 : a - 1 + 1 = a := by omega
          rw [h2] at h1
          exact le_trans h1 (geom_sum_le_two_mul_pow hΔ ha)
      _ = 2 * Δ ^ (a - 1) * (Z \ T).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpow_ge : 1 ≤ 2 * Δ ^ (a - 1) := by
    have hp : 1 ≤ Δ ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hsplit : T.card + (Z \ T).card = Z.card := by
    rw [Finset.card_sdiff_of_subset hTZ]
    have hle := Finset.card_le_card hTZ
    omega
  calc (descSet G ord Z).card
      ≤ (T ∪ (Z \ T).biUnion (fun u => reach (a - 1) u)).card := Finset.card_le_card hcover
    _ ≤ T.card + ((Z \ T).biUnion (fun u => reach (a - 1) u)).card := Finset.card_union_le _ _
    _ ≤ T.card + 2 * Δ ^ (a - 1) * (Z \ T).card := Nat.add_le_add_left hcard_bi _
    _ ≤ 2 * Δ ^ (a - 1) * T.card + 2 * Δ ^ (a - 1) * (Z \ T).card :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left T.card (by omega)) _
    _ = 2 * Δ ^ (a - 1) * (T.card + (Z \ T).card) := by ring
    _ = 2 * Δ ^ (a - 1) * Z.card := by rw [hsplit]

/-! ## Section 2: Hop- and Lasso-Free Closure (Definition 5.1 & Proposition 5.2) -/

/-- **Definition 5.1 (Closed Vertex Set):** `W ⊆ Fin n` is closed in `(G, ord)` when it is closed
under decreasing edges (`Desc(W) = W`) and admits no 2-hop, 3-hop (path or 3-cycle), 4-hop (path
or 4-cycle), or paw-graph lasso with endpoints in `W` and internal vertices outside `W`. -/
structure IsClosed {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (W : Finset (Fin n)) : Prop where
  descClosed : ∀ u ∈ W, ∀ v : Fin n, G.adj u v = true → ord.lt v u → v ∈ W
  no2Hop : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x : Fin n, x ∉ W →
    G.adj w₁ x = true → G.adj x w₂ = true → w₁ = w₂
  no3Hop : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x y : Fin n, x ∉ W → y ∉ W → x ≠ y →
    G.adj w₁ x = true → G.adj x y = true → G.adj y w₂ = true → False
  no4Hop : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x y z : Fin n,
    x ∉ W → y ∉ W → z ∉ W → x ≠ y → y ≠ z → x ≠ z →
    G.adj w₁ x = true → G.adj x y = true → G.adj y z = true → G.adj z w₂ = true → False
  noLasso : ∀ w ∈ W, ∀ x y z : Fin n,
    x ∉ W → y ∉ W → z ∉ W → x ≠ y → y ≠ z → x ≠ z →
    G.adj w x = true → G.adj x y = true → G.adj y z = true → G.adj z x = true → False

/-- `descSet G ord W = W` whenever `W` is closed. -/
theorem IsClosed.descSet_eq {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {W : Finset (Fin n)} (hW : IsClosed G ord W) :
    descSet G ord W = W := by
  have hpath : ∀ P : List (Fin n), IsDecPath G ord P →
      ∀ u, P.head? = some u → u ∈ W → ∀ v, P.getLast? = some v → v ∈ W := by
    intro P hP
    induction hP with
    | single a =>
        intro u hu huW v hv
        simp only [List.head?_cons, Option.some.injEq] at hu
        simp only [List.getLast?_singleton, Option.some.injEq] at hv
        subst hu; subst hv; exact huW
    | @cons a b rest hadj hlt hrest ih =>
        intro u hu huW v hv
        simp only [List.head?_cons, Option.some.injEq] at hu
        subst hu
        have hv' : (b :: rest).getLast? = some v := by simpa [List.getLast?_cons_cons] using hv
        exact ih b rfl (hW.descClosed a huW b hadj hlt) v hv'
  apply Finset.Subset.antisymm
  · intro v hv
    rcases (mem_descSet_iff G ord W v).mp hv with ⟨u, huW, P, hP, hhead, hlast⟩
    exact hpath P hP u hhead huW v hlast
  · exact subset_descSet G ord W

/-- The full vertex set `Finset.univ` is closed. -/
theorem isClosed_univ {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) :
    IsClosed G ord Finset.univ where
  descClosed := fun _ _ v _ _ => Finset.mem_univ v
  no2Hop := fun _ _ _ _ x hx => absurd (Finset.mem_univ x) hx
  no3Hop := fun _ _ _ _ x _ hx => absurd (Finset.mem_univ x) hx
  no4Hop := fun _ _ _ _ x _ _ hx => absurd (Finset.mem_univ x) hx
  noLasso := fun _ _ x _ _ hx => absurd (Finset.mem_univ x) hx

/-- The empty vertex set `∅` is closed. -/
theorem isClosed_empty {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) :
    IsClosed G ord ∅ where
  descClosed := fun _ hu => absurd hu (Finset.notMem_empty _)
  no2Hop := fun _ hw₁ => absurd hw₁ (Finset.notMem_empty _)
  no3Hop := fun _ hw₁ => absurd hw₁ (Finset.notMem_empty _)
  no4Hop := fun _ hw₁ => absurd hw₁ (Finset.notMem_empty _)
  noLasso := fun _ hw => absurd hw (Finset.notMem_empty _)

/-- The intersection of two closed vertex sets is closed (key step of Proposition 5.2). -/
theorem isClosed_inter {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {W₁ W₂ : Finset (Fin n)} (h₁ : IsClosed G ord W₁) (h₂ : IsClosed G ord W₂) :
    IsClosed G ord (W₁ ∩ W₂) where
  descClosed := fun u hu v hadj hlt => by
    rcases Finset.mem_inter.mp hu with ⟨hu₁, hu₂⟩
    exact Finset.mem_inter.mpr ⟨h₁.descClosed u hu₁ v hadj hlt, h₂.descClosed u hu₂ v hadj hlt⟩
  no2Hop := fun w₁ hw₁ w₂ hw₂ x hx h1 h2 => by
    rcases Finset.mem_inter.mp hw₁ with ⟨hw₁₁, hw₁₂⟩
    rcases Finset.mem_inter.mp hw₂ with ⟨hw₂₁, hw₂₂⟩
    by_cases hx₁ : x ∈ W₁
    · have hx₂ : x ∉ W₂ := fun h => hx (Finset.mem_inter.mpr ⟨hx₁, h⟩)
      exact h₂.no2Hop w₁ hw₁₂ w₂ hw₂₂ x hx₂ h1 h2
    · exact h₁.no2Hop w₁ hw₁₁ w₂ hw₂₁ x hx₁ h1 h2
  no3Hop := fun w₁ hw₁ w₂ hw₂ x y hx hy hxy h1 h2 h3 => by
    rcases Finset.mem_inter.mp hw₁ with ⟨hw₁₁, hw₁₂⟩
    rcases Finset.mem_inter.mp hw₂ with ⟨hw₂₁, hw₂₂⟩
    by_cases hx₁ : x ∈ W₁ <;> by_cases hy₁ : y ∈ W₁
    · have hx₂ : x ∉ W₂ := fun h => hx (Finset.mem_inter.mpr ⟨hx₁, h⟩)
      have hy₂ : y ∉ W₂ := fun h => hy (Finset.mem_inter.mpr ⟨hy₁, h⟩)
      exact h₂.no3Hop w₁ hw₁₂ w₂ hw₂₂ x y hx₂ hy₂ hxy h1 h2 h3
    · have hx₂ : x ∉ W₂ := fun h => hx (Finset.mem_inter.mpr ⟨hx₁, h⟩)
      have heq : x = w₂ := h₁.no2Hop x hx₁ w₂ hw₂₁ y hy₁ h2 h3
      exact hx₂ (heq ▸ hw₂₂)
    · have hy₂ : y ∉ W₂ := fun h => hy (Finset.mem_inter.mpr ⟨hy₁, h⟩)
      have heq : w₁ = y := h₁.no2Hop w₁ hw₁₁ y hy₁ x hx₁ h1 h2
      exact hy₂ (heq ▸ hw₁₂)
    · exact h₁.no3Hop w₁ hw₁₁ w₂ hw₂₁ x y hx₁ hy₁ hxy h1 h2 h3
  no4Hop := fun w₁ hw₁ w₂ hw₂ x y z hx hy hz hxy hyz hxz h1 h2 h3 h4 => by
    rcases Finset.mem_inter.mp hw₁ with ⟨hw₁₁, hw₁₂⟩
    rcases Finset.mem_inter.mp hw₂ with ⟨hw₂₁, hw₂₂⟩
    by_cases hx₁ : x ∈ W₁ <;> by_cases hy₁ : y ∈ W₁ <;> by_cases hz₁ : z ∈ W₁
    · have hx₂ : x ∉ W₂ := fun h => hx (Finset.mem_inter.mpr ⟨hx₁, h⟩)
      have hy₂ : y ∉ W₂ := fun h => hy (Finset.mem_inter.mpr ⟨hy₁, h⟩)
      have hz₂ : z ∉ W₂ := fun h => hz (Finset.mem_inter.mpr ⟨hz₁, h⟩)
      exact h₂.no4Hop w₁ hw₁₂ w₂ hw₂₂ x y z hx₂ hy₂ hz₂ hxy hyz hxz h1 h2 h3 h4
    · have hy₂ : y ∉ W₂ := fun h => hy (Finset.mem_inter.mpr ⟨hy₁, h⟩)
      have heq : y = w₂ := h₁.no2Hop y hy₁ w₂ hw₂₁ z hz₁ h3 h4
      exact hy₂ (heq ▸ hw₂₂)
    · exact hxz (h₁.no2Hop x hx₁ z hz₁ y hy₁ h2 h3)
    · exact h₁.no3Hop x hx₁ w₂ hw₂₁ y z hy₁ hz₁ hyz h2 h3 h4
    · have hy₂ : y ∉ W₂ := fun h => hy (Finset.mem_inter.mpr ⟨hy₁, h⟩)
      have heq : w₁ = y := h₁.no2Hop w₁ hw₁₁ y hy₁ x hx₁ h1 h2
      exact hy₂ (heq ▸ hw₁₂)
    · have hy₂ : y ∉ W₂ := fun h => hy (Finset.mem_inter.mpr ⟨hy₁, h⟩)
      have heq : w₁ = y := h₁.no2Hop w₁ hw₁₁ y hy₁ x hx₁ h1 h2
      exact hy₂ (heq ▸ hw₁₂)
    · exact h₁.no3Hop w₁ hw₁₁ z hz₁ x y hx₁ hy₁ hxy h1 h2 h3
    · exact h₁.no4Hop w₁ hw₁₁ w₂ hw₂₁ x y z hx₁ hy₁ hz₁ hxy hyz hxz h1 h2 h3 h4
  noLasso := fun w hw x y z hx hy hz hxy hyz hxz h1 h2 h3 h4 => by
    rcases Finset.mem_inter.mp hw with ⟨hw₁, hw₂⟩
    by_cases hx₁ : x ∈ W₁ <;> by_cases hy₁ : y ∈ W₁ <;> by_cases hz₁ : z ∈ W₁
    · have hx₂ : x ∉ W₂ := fun h => hx (Finset.mem_inter.mpr ⟨hx₁, h⟩)
      have hy₂ : y ∉ W₂ := fun h => hy (Finset.mem_inter.mpr ⟨hy₁, h⟩)
      have hz₂ : z ∉ W₂ := fun h => hz (Finset.mem_inter.mpr ⟨hz₁, h⟩)
      exact h₂.noLasso w hw₂ x y z hx₂ hy₂ hz₂ hxy hyz hxz h1 h2 h3 h4
    · exact hxy (h₁.no2Hop x hx₁ y hy₁ z hz₁ (by rw [G.symm]; exact h4) (by rw [G.symm]; exact h3))
    · exact hxz (h₁.no2Hop x hx₁ z hz₁ y hy₁ h2 h3)
    · exact h₁.no3Hop x hx₁ x hx₁ y z hy₁ hz₁ hyz h2 h3 h4
    · have hy₂ : y ∉ W₂ := fun h => hy (Finset.mem_inter.mpr ⟨hy₁, h⟩)
      have heq : w = y := h₁.no2Hop w hw₁ y hy₁ x hx₁ h1 h2
      exact hy₂ (heq ▸ hw₂)
    · have hy₂ : y ∉ W₂ := fun h => hy (Finset.mem_inter.mpr ⟨hy₁, h⟩)
      have heq : w = y := h₁.no2Hop w hw₁ y hy₁ x hx₁ h1 h2
      exact hy₂ (heq ▸ hw₂)
    · have hz₂ : z ∉ W₂ := fun h => hz (Finset.mem_inter.mpr ⟨hz₁, h⟩)
      have heq : w = z := h₁.no2Hop w hw₁ z hz₁ x hx₁ h1 (by rw [G.symm]; exact h4)
      exact hz₂ (heq ▸ hw₂)
    · exact h₁.noLasso w hw₁ x y z hx₁ hy₁ hz₁ hxy hyz hxz h1 h2 h3 h4

/-- The unique minimal closed superset `Cl(U)` of `U` in `(G, ord)`, constructed directly as the
intersection of all closed supersets of `U`. -/
noncomputable def closure {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∀ W : Finset (Fin n), U ⊆ W → IsClosed G ord W → v ∈ W

/-- Membership characterization for `closure G ord U`. -/
theorem mem_closure_iff {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) (v : Fin n) :
    v ∈ closure G ord U ↔ ∀ W : Finset (Fin n), U ⊆ W → IsClosed G ord W → v ∈ W := by
  classical
  simp [closure]

/-- Every set is contained in its closure. -/
theorem subset_closure {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) : U ⊆ closure G ord U :=
  fun _ hu => (mem_closure_iff G ord U _).mpr fun _ hUW _ => hUW hu

/-- Minimality of `closure G ord U`: every closed superset of `U` contains `closure G ord U`. -/
theorem closure_minimal {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {U W : Finset (Fin n)} (hUW : U ⊆ W) (hW : IsClosed G ord W) :
    closure G ord U ⊆ W :=
  fun v hv => (mem_closure_iff G ord U v).mp hv W hUW hW

/-- The closure of any vertex set is itself closed. -/
theorem isClosed_closure {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) : IsClosed G ord (closure G ord U) := by
  classical
  let fam : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun W => U ⊆ W ∧ IsClosed G ord W
  have hclosed_fold : ∀ L : List (Finset (Fin n)),
      (∀ W ∈ L, IsClosed G ord W) →
      IsClosed G ord (L.foldr (· ∩ ·) Finset.univ) := by
    intro L
    induction L with
    | nil => intro _; exact isClosed_univ G ord
    | cons A rest ih =>
        intro hall
        exact isClosed_inter (hall A (List.mem_cons_self ..))
          (ih fun W hW => hall W (List.mem_cons_of_mem A hW))
  have hmem_fold : ∀ L : List (Finset (Fin n)), ∀ v : Fin n,
      v ∈ L.foldr (· ∩ ·) Finset.univ ↔ ∀ W ∈ L, v ∈ W := by
    intro L
    induction L with
    | nil => intro v; simp
    | cons A rest ih =>
        intro v
        simp only [List.foldr_cons, Finset.mem_inter, List.mem_cons, forall_eq_or_imp, ih v]
  have heq : closure G ord U = fam.toList.foldr (· ∩ ·) Finset.univ := by
    ext v
    rw [mem_closure_iff, hmem_fold fam.toList v]
    constructor
    · intro h W hW
      have hW' := Finset.mem_toList.mp hW
      rcases (Finset.mem_filter.mp hW').2 with ⟨hUW, hWc⟩
      exact h W hUW hWc
    · intro h W hUW hWc
      exact h W (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ W, hUW, hWc⟩))
  rw [heq]
  exact hclosed_fold fam.toList (fun W hW => (Finset.mem_filter.mp (Finset.mem_toList.mp hW)).2.2)

/-- **Proposition 5.2 (Unique Closure):** a set `W` is a minimal closed superset of `U` if and
only if `W = closure G ord U`. -/
theorem closure_unique {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U W : Finset (Fin n)) :
    (U ⊆ W ∧ IsClosed G ord W ∧
      ∀ W' : Finset (Fin n), U ⊆ W' → IsClosed G ord W' → W ⊆ W') ↔
      W = closure G ord U := by
  constructor
  · rintro ⟨hUW, hW, hmin⟩
    exact Finset.Subset.antisymm (hmin _ (subset_closure G ord U) (isClosed_closure G ord U))
      (closure_minimal hUW hW)
  · rintro rfl
    exact ⟨subset_closure G ord U, isClosed_closure G ord U, fun _ hUW hW => closure_minimal hUW hW⟩

/-- Monotonicity of `closure`. -/
theorem closure_mono {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    {U₁ U₂ : Finset (Fin n)} (h : U₁ ⊆ U₂) :
    closure G ord U₁ ⊆ closure G ord U₂ :=
  closure_minimal (h.trans (subset_closure G ord U₂)) (isClosed_closure G ord U₂)

/-- Idempotence of `closure`. -/
theorem closure_idem {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) : closure G ord (closure G ord U) = closure G ord U :=
  Finset.Subset.antisymm
    (closure_minimal (Finset.Subset.refl _) (isClosed_closure G ord U))
    (subset_closure G ord _)

/-- Closure of the empty set is empty. -/
theorem closure_empty {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) :
    closure G ord ∅ = ∅ :=
  Finset.Subset.antisymm (closure_minimal (Finset.empty_subset _) (isClosed_empty G ord))
    (Finset.empty_subset _)

/-- Closure of a union contains the union of closures. -/
theorem closure_union_superset {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (A B : Finset (Fin n)) :
    closure G ord A ∪ closure G ord B ⊆ closure G ord (A ∪ B) :=
  Finset.union_subset (closure_mono G ord Finset.subset_union_left)
    (closure_mono G ord Finset.subset_union_right)

/-- `descSet G ord U ⊆ closure G ord U`. -/
theorem descSet_subset_closure {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (U : Finset (Fin n)) : descSet G ord U ⊆ closure G ord U := by
  have h := descSet_mono G ord (subset_closure G ord U)
  rwa [(isClosed_closure G ord U).descSet_eq] at h

/-- If `W ⊆ C` with `C` closed, then every vertex of any 2-hop, 3-hop, 4-hop, or lasso with
respect to `W` already belongs to `C`. -/
theorem hop_lasso_mem_of_subset_closed {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {W C : Finset (Fin n)} (hWC : W ⊆ C) (hC : IsClosed G ord C) :
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ x : Fin n,
      G.adj w₁ x = true → G.adj x w₂ = true → x ∈ C) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x y : Fin n, x ∉ W → y ∉ W → x ≠ y →
      G.adj w₁ x = true → G.adj x y = true → G.adj y w₂ = true → x ∈ C ∧ y ∈ C) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x y z : Fin n, x ∉ W → y ∉ W → z ∉ W →
      x ≠ y → y ≠ z → x ≠ z →
      G.adj w₁ x = true → G.adj x y = true → G.adj y z = true → G.adj z w₂ = true →
      x ∈ C ∧ y ∈ C ∧ z ∈ C) ∧
    (∀ w ∈ W, ∀ x y z : Fin n, x ∉ W → y ∉ W → z ∉ W →
      x ≠ y → y ≠ z → x ≠ z →
      G.adj w x = true → G.adj x y = true → G.adj y z = true → G.adj z x = true →
      x ∈ C ∧ y ∈ C ∧ z ∈ C) := by
  have h2 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ x : Fin n,
      G.adj w₁ x = true → G.adj x w₂ = true → x ∈ C := by
    intro w₁ hw₁ w₂ hw₂ hne x h1 h2
    by_contra hxC
    exact hne (hC.no2Hop w₁ (hWC hw₁) w₂ (hWC hw₂) x hxC h1 h2)
  have h3 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x y : Fin n, x ∉ W → y ∉ W → x ≠ y →
      G.adj w₁ x = true → G.adj x y = true → G.adj y w₂ = true → x ∈ C ∧ y ∈ C := by
    intro w₁ hw₁ w₂ hw₂ x y hxW hyW hxy h1 h2 h3
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · exact ⟨hxC, hyC⟩
    · exfalso
      have heq : x = w₂ := hC.no2Hop x hxC w₂ (hWC hw₂) y hyC h2 h3
      exact hxW (heq ▸ hw₂)
    · exfalso
      have heq : w₁ = y := hC.no2Hop w₁ (hWC hw₁) y hyC x hxC h1 h2
      exact hyW (heq ▸ hw₁)
    · exact absurd (hC.no3Hop w₁ (hWC hw₁) w₂ (hWC hw₂) x y hxC hyC hxy h1 h2 h3) False.elim
  have h4 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x y z : Fin n, x ∉ W → y ∉ W → z ∉ W →
      x ≠ y → y ≠ z → x ≠ z →
      G.adj w₁ x = true → G.adj x y = true → G.adj y z = true → G.adj z w₂ = true →
      x ∈ C ∧ y ∈ C ∧ z ∈ C := by
    intro w₁ hw₁ w₂ hw₂ x y z hxW hyW hzW hxy hyz hxz h1 h2 h3 h4
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C <;> by_cases hzC : z ∈ C
    · exact ⟨hxC, hyC, hzC⟩
    · exfalso; exact hyW ((hC.no2Hop y hyC w₂ (hWC hw₂) z hzC h3 h4) ▸ hw₂)
    · exfalso; exact hxz (hC.no2Hop x hxC z hzC y hyC h2 h3)
    · exact False.elim (hC.no3Hop x hxC w₂ (hWC hw₂) y z hyC hzC hyz h2 h3 h4)
    · exfalso; exact hyW ((hC.no2Hop w₁ (hWC hw₁) y hyC x hxC h1 h2) ▸ hw₁)
    · exfalso; exact hyW ((hC.no2Hop w₁ (hWC hw₁) y hyC x hxC h1 h2) ▸ hw₁)
    · exact False.elim (hC.no3Hop w₁ (hWC hw₁) z hzC x y hxC hyC hxy h1 h2 h3)
    · exact False.elim (hC.no4Hop w₁ (hWC hw₁) w₂ (hWC hw₂) x y z hxC hyC hzC hxy hyz hxz h1 h2 h3 h4)
  have hl : ∀ w ∈ W, ∀ x y z : Fin n, x ∉ W → y ∉ W → z ∉ W →
      x ≠ y → y ≠ z → x ≠ z →
      G.adj w x = true → G.adj x y = true → G.adj y z = true → G.adj z x = true →
      x ∈ C ∧ y ∈ C ∧ z ∈ C := by
    intro w hw x y z hxW hyW hzW hxy hyz hxz h1 h2 h3 h4
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C <;> by_cases hzC : z ∈ C
    · exact ⟨hxC, hyC, hzC⟩
    · exfalso
      exact hxy (hC.no2Hop x hxC y hyC z hzC (by rw [G.symm]; exact h4) (by rw [G.symm]; exact h3))
    · exfalso; exact hxz (hC.no2Hop x hxC z hzC y hyC h2 h3)
    · exact False.elim (hC.no3Hop x hxC x hxC y z hyC hzC hyz h2 h3 h4)
    · exfalso; exact hyW ((hC.no2Hop w (hWC hw) y hyC x hxC h1 h2) ▸ hw)
    · exfalso; exact hyW ((hC.no2Hop w (hWC hw) y hyC x hxC h1 h2) ▸ hw)
    · exfalso
      exact hzW ((hC.no2Hop w (hWC hw) z hzC x hxC h1 (by rw [G.symm]; exact h4)) ▸ hw)
    · exact False.elim (hC.noLasso w (hWC hw) x y z hxC hyC hzC hxy hyz hxz h1 h2 h3 h4)
  exact ⟨h2, h3, h4, hl⟩

/-! ## Section 3: Star Contraction & Structured 3-Colouring Outside a Closed Set (Lemma 5.3) -/

/-- Exterior neighbourhood `N_{U \ W}(W)` of `W` inside `U \ W`. -/
noncomputable def extNbrs {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact (U \ W).filter fun u => ∃ w ∈ W, G.adj w u = true

/-- Membership characterization for `extNbrs G U W`. -/
theorem mem_extNbrs_iff {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) (u : Fin n) :
    u ∈ extNbrs G U W ↔ u ∈ U ∧ u ∉ W ∧ ∃ w ∈ W, G.adj w u = true := by
  classical
  simp [extNbrs, Finset.mem_sdiff, and_assoc]

/-- Neighbours `N_{U \ W}(u)` of a vertex `u` inside `U \ W`. -/
def starLeaves {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) (u : Fin n) :
    Finset (Fin n) :=
  (U \ W).filter fun x => G.adj u x = true

/-- Membership characterization for `starLeaves G U W u`. -/
theorem mem_starLeaves_iff {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) (u x : Fin n) :
    x ∈ starLeaves G U W u ↔ x ∈ U ∧ x ∉ W ∧ G.adj u x = true := by
  simp [starLeaves, Finset.mem_sdiff, and_assoc]

/-- Star vertex set `B_u = {u} ∪ N_{U \ W}(u)`. -/
def starVerts {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) (u : Fin n) :
    Finset (Fin n) :=
  insert u (starLeaves G U W u)

/-- Because a closed set `W` has no 2-hops, every `u ∈ N_{U \ W}(W)` has a unique neighbour in `W`. -/
theorem extNbrs_unique_nbr_in_W {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {U W : Finset (Fin n)} (hW : IsClosed G ord W) {u w₁ w₂ : Fin n}
    (hu : u ∈ extNbrs G U W) (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W)
    (h1 : G.adj w₁ u = true) (h2 : G.adj w₂ u = true) : w₁ = w₂ :=
  hW.no2Hop w₁ hw₁ w₂ hw₂ u ((mem_extNbrs_iff G U W u).mp hu).2.1 h1 (by rw [G.symm]; exact h2)

/-- Because a closed set `W` has no 3-hops, `N_{U \ W}(W)` is an independent set. -/
theorem extNbrs_indep {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {U W : Finset (Fin n)} (hW : IsClosed G ord W) {u₁ u₂ : Fin n}
    (hu₁ : u₁ ∈ extNbrs G U W) (hu₂ : u₂ ∈ extNbrs G U W) : G.adj u₁ u₂ = false := by
  cases hadj : G.adj u₁ u₂
  · rfl
  · exfalso
    rcases (mem_extNbrs_iff G U W u₁).mp hu₁ with ⟨_, hu₁W, w₁, hw₁, h1⟩
    rcases (mem_extNbrs_iff G U W u₂).mp hu₂ with ⟨_, hu₂W, w₂, hw₂, h2⟩
    have hne : u₁ ≠ u₂ := fun h => by subst h; rw [G.irrefl] at hadj; cases hadj
    exact hW.no3Hop w₁ hw₁ w₂ hw₂ u₁ u₂ hu₁W hu₂W hne h1 hadj (by rw [G.symm]; exact h2)

/-- For closed `W` and `u ∈ N_{U \ W}(W)`, the leaves `N_{U \ W}(u)` are disjoint from
`N_{U \ W}(W)`. -/
theorem starLeaves_disjoint_extNbrs {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {U W : Finset (Fin n)} (hW : IsClosed G ord W) {u : Fin n} (hu : u ∈ extNbrs G U W) :
    Disjoint (starLeaves G U W u) (extNbrs G U W) := by
  rw [Finset.disjoint_left]
  intro x hx hxS
  have hadj := ((mem_starLeaves_iff G U W u x).mp hx).2.2
  rw [extNbrs_indep hW hu hxS] at hadj
  cases hadj

/-- Because a closed set `W` has no lassos, `N_{U \ W}(u)` is an independent set for every
`u ∈ N_{U \ W}(W)`. -/
theorem starLeaves_indep {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {U W : Finset (Fin n)} (hW : IsClosed G ord W) {u : Fin n} (hu : u ∈ extNbrs G U W)
    {x y : Fin n} (hx : x ∈ starLeaves G U W u) (hy : y ∈ starLeaves G U W u) :
    G.adj x y = false := by
  cases hadj : G.adj x y
  · rfl
  · exfalso
    rcases (mem_extNbrs_iff G U W u).mp hu with ⟨_, huW, w, hw, hwu⟩
    rcases (mem_starLeaves_iff G U W u x).mp hx with ⟨_, hxW, hux⟩
    rcases (mem_starLeaves_iff G U W u y).mp hy with ⟨_, hyW, huy⟩
    have hux_ne : u ≠ x := fun h => by subst h; rw [G.irrefl] at hux; cases hux
    have hxy_ne : x ≠ y := fun h => by subst h; rw [G.irrefl] at hadj; cases hadj
    have huy_ne : u ≠ y := fun h => by subst h; rw [G.irrefl] at huy; cases huy
    exact hW.noLasso w hw u x y huW hxW hyW hux_ne hxy_ne huy_ne
      hwu hux hadj (by rw [G.symm]; exact huy)

/-- Because a closed set `W` has no 3- or 4-hops, the stars `B_u` for distinct `u ∈ N_{U \ W}(W)`
are pairwise vertex-disjoint. -/
theorem starVerts_disjoint {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {U W : Finset (Fin n)} (hW : IsClosed G ord W) {u₁ u₂ : Fin n}
    (hu₁ : u₁ ∈ extNbrs G U W) (hu₂ : u₂ ∈ extNbrs G U W) (hne : u₁ ≠ u₂) :
    Disjoint (starVerts G U W u₁) (starVerts G U W u₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_insert.mp hx₁ with rfl | hx₁L <;> rcases Finset.mem_insert.mp hx₂ with hx2 | hx₂L
  · exact hne hx2
  · exact Finset.disjoint_left.mp (starLeaves_disjoint_extNbrs hW hu₂) hx₂L hu₁
  · subst hx2
    exact Finset.disjoint_left.mp (starLeaves_disjoint_extNbrs hW hu₁) hx₁L hu₂
  · rcases (mem_extNbrs_iff G U W u₁).mp hu₁ with ⟨_, hu₁W, w₁, hw₁, h1⟩
    rcases (mem_extNbrs_iff G U W u₂).mp hu₂ with ⟨_, hu₂W, w₂, hw₂, h2⟩
    rcases (mem_starLeaves_iff G U W u₁ x).mp hx₁L with ⟨_, hxW, hux₁⟩
    rcases (mem_starLeaves_iff G U W u₂ x).mp hx₂L with ⟨_, _, hux₂⟩
    have h1x : u₁ ≠ x := fun h => by subst h; rw [G.irrefl] at hux₁; cases hux₁
    have hx2 : x ≠ u₂ := fun h => by subst h; rw [G.irrefl] at hux₂; cases hux₂
    exact hW.no4Hop w₁ hw₁ w₂ hw₂ u₁ x u₂ hu₁W hxW hu₂W h1x hx2 hne
      h1 hux₁ (by rw [G.symm]; exact hux₂) (by rw [G.symm]; exact h2)

/-- Representative vertex set `V'` of the star-contracted graph `G'` inside `U \ W`: each star
`B_u` (`u ∈ N_{U \ W}(W)`) is represented by its center `u`, and each remaining vertex in
`(U \ W) \ ⋃ B_u` represents itself. -/
noncomputable def contractVerts {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact extNbrs G U W ∪
    (U \ W).filter fun v => ∀ u ∈ extNbrs G U W, v ∉ starVerts G U W u

/-- Preimage cluster of a vertex `a ∈ contractVerts G U W` under star contraction. -/
noncomputable def clusterOf {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) := by
  classical
  exact if a ∈ extNbrs G U W then starVerts G U W a else {a}

/-- The clusters `{clusterOf G U W a | a ∈ contractVerts G U W}` are pairwise disjoint when `W` is
closed. -/
theorem clusterOf_disjoint {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {U W : Finset (Fin n)} (hW : IsClosed G ord W) {a b : Fin n}
    (ha : a ∈ contractVerts G U W) (hb : b ∈ contractVerts G U W) (hne : a ≠ b) :
    Disjoint (clusterOf G U W a) (clusterOf G U W b) := by
  classical
  dsimp only [clusterOf]
  by_cases haS : a ∈ extNbrs G U W <;> by_cases hbS : b ∈ extNbrs G U W
  · simp only [haS, hbS, ↓reduceIte]
    exact starVerts_disjoint hW haS hbS hne
  · simp only [haS, hbS, ↓reduceIte, Finset.disjoint_singleton_right]
    rcases Finset.mem_union.mp hb with hbS' | hbR
    · exact absurd hbS' hbS
    · exact (Finset.mem_filter.mp hbR).2 a haS
  · simp only [haS, hbS, ↓reduceIte, Finset.disjoint_singleton_left]
    rcases Finset.mem_union.mp ha with haS' | haR
    · exact absurd haS' haS
    · exact (Finset.mem_filter.mp haR).2 b hbS
  · simp only [haS, hbS, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_singleton]
    exact hne

/-- Every vertex of `U \ W` lies in `clusterOf G U W a` for some `a ∈ contractVerts G U W`. -/
theorem exists_cluster_mem {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) {v : Fin n}
    (hv : v ∈ U \ W) : ∃ a ∈ contractVerts G U W, v ∈ clusterOf G U W a := by
  classical
  by_cases hex : ∃ u ∈ extNbrs G U W, v ∈ starVerts G U W u
  · rcases hex with ⟨u, huS, hvu⟩
    refine ⟨u, Finset.mem_union_left _ huS, ?_⟩
    simp [clusterOf, huS, hvu]
  · push Not at hex
    refine ⟨v, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hex⟩), ?_⟩
    have hvS : v ∉ extNbrs G U W := fun hvS => hex v hvS (Finset.mem_insert_self v _)
    simp [clusterOf, hvS]

/-- Every cluster of a representative in `contractVerts G U W` is contained in `U \ W`. -/
theorem clusterOf_subset_sdiff {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) {a : Fin n}
    (ha : a ∈ contractVerts G U W) : clusterOf G U W a ⊆ U \ W := by
  classical
  dsimp only [clusterOf]
  split_ifs with haS
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxL
    · rcases (mem_extNbrs_iff G U W x).mp haS with ⟨hxU, hxW, _⟩
      exact Finset.mem_sdiff.mpr ⟨hxU, hxW⟩
    · exact (Finset.mem_filter.mp hxL).1
  · rcases Finset.mem_union.mp ha with haS' | haR
    · exact absurd haS' haS
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp haR).1

/-- The star-contracted simple graph `G'` on `contractVerts G U W ⊆ Fin n`. -/
noncomputable def contractStarsGraph {n : Nat} (G : SimpleGraphSpec n) (U W : Finset (Fin n)) :
    SimpleGraphSpec n where
  adj := fun a b => by
    classical
    exact decide (a ∈ contractVerts G U W ∧ b ∈ contractVerts G U W ∧ a ≠ b ∧
      ∃ x ∈ clusterOf G U W a, ∃ y ∈ clusterOf G U W b, G.adj x y = true)
  symm := fun a b => by
    classical
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨ha, hb, hne, x, hx, y, hy, hadj⟩
      exact ⟨hb, ha, hne.symm, y, hy, x, hx, by rw [G.symm]; exact hadj⟩
    · rintro ⟨hb, ha, hne, y, hy, x, hx, hadj⟩
      exact ⟨ha, hb, hne.symm, x, hx, y, hy, by rw [G.symm]; exact hadj⟩
  irrefl := fun a => by
    classical
    simp

/-- Preimage vertex and edge accounting under star contraction: for any subset
`T' ⊆ contractVerts G U W` with preimage `T = T'.biUnion (clusterOf G U W)` and
`s = ∑ a ∈ T' ∩ extNbrs G U W, (starLeaves G U W a).card`, we have `|T| = |T'| + s` and
`|E(G'[T'])| + s ≤ |E(G[T])|`. -/
theorem contractStarsGraph_preimage_bounds {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {U W : Finset (Fin n)} (hW : IsClosed G ord W)
    (T' : Finset (Fin n)) (hT' : T' ⊆ contractVerts G U W) :
    let T := T'.biUnion (clusterOf G U W)
    let s := ∑ a ∈ T' ∩ extNbrs G U W, (starLeaves G U W a).card
    T ⊆ U \ W ∧ T.card = T'.card + s ∧
      inducedEdgeCount (contractStarsGraph G U W) T' + s ≤ inducedEdgeCount G T := by
  classical
  intro T s
  have hT_sub : T ⊆ U \ W := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨a, haT', hva⟩
    exact clusterOf_subset_sdiff G U W (hT' haT') hva
  have hcard_cluster : ∀ a ∈ T', (clusterOf G U W a).card =
      1 + if a ∈ extNbrs G U W then (starLeaves G U W a).card else 0 := by
    intro a _
    dsimp only [clusterOf]
    split_ifs with haS
    · dsimp only [starVerts]
      have hnot : a ∉ starLeaves G U W a := fun h => by
        have hadj := ((mem_starLeaves_iff G U W a a).mp h).2.2
        rw [G.irrefl] at hadj; cases hadj
      rw [Finset.card_insert_of_notMem hnot, add_comm]
    · simp
  have hT_card : T.card = T'.card + s := by
    rw [Finset.card_biUnion]
    · calc ∑ a ∈ T', (clusterOf G U W a).card
          = ∑ a ∈ T', (1 + if a ∈ extNbrs G U W then (starLeaves G U W a).card else 0) :=
              Finset.sum_congr rfl hcard_cluster
        _ = (∑ _a ∈ T', 1) +
              ∑ a ∈ T', (if a ∈ extNbrs G U W then (starLeaves G U W a).card else 0) :=
              Finset.sum_add_distrib
        _ = T'.card + ∑ a ∈ T' ∩ extNbrs G U W, (starLeaves G U W a).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter]
              rfl
    · intro a ha b hb hne
      exact clusterOf_disjoint hW (hT' ha) (hT' hb) hne
  -- Orient any adjacent pair `(x, y)` into an ordered pair with `first.val < second.val`.
  let orient : Fin n × Fin n → Fin n × Fin n := fun p =>
    if p.1.val < p.2.val then (p.1, p.2) else (p.2, p.1)
  -- For each contracted edge `e = (a, b) ∈ inducedEdges G' T'`, pick one witnessing edge in `G[T]`.
  let crossWitness : Fin n × Fin n → Fin n × Fin n := fun e =>
    if h : e ∈ inducedEdges (contractStarsGraph G U W) T' then
      have hadj : (contractStarsGraph G U W).adj e.1 e.2 = true :=
        (Finset.mem_filter.mp h).2.2.2.2
      have hex : ∃ x ∈ clusterOf G U W e.1, ∃ y ∈ clusterOf G U W e.2, G.adj x y = true := by
        simp only [contractStarsGraph, decide_eq_true_eq] at hadj
        exact hadj.2.2.2
      let x := Classical.choose hex
      let y := Classical.choose (Classical.choose_spec hex).2
      orient (x, y)
    else e
  let crossSet : Finset (Fin n × Fin n) :=
    (inducedEdges (contractStarsGraph G U W) T').image crossWitness
  -- Internal star edges `orient (a, x)` for `a ∈ T' ∩ extNbrs G U W`, `x ∈ starLeaves G U W a`.
  let starPairs : Finset (Σ _ : Fin n, Fin n) :=
    (T' ∩ extNbrs G U W).sigma (fun a => starLeaves G U W a)
  let starEdge : (Σ _ : Fin n, Fin n) → Fin n × Fin n := fun p => orient (p.1, p.2)
  let starSet : Finset (Fin n × Fin n) := starPairs.image starEdge
  -- Every vertex in `T` uniquely determines its cluster representative in `T'`.
  have hrep_uniq : ∀ {a b v : Fin n}, a ∈ T' → b ∈ T' →
      v ∈ clusterOf G U W a → v ∈ clusterOf G U W b → a = b := by
    intro a b v ha hb hva hvb
    by_contra hne
    exact Finset.disjoint_left.mp (clusterOf_disjoint hW (hT' ha) (hT' hb) hne) hva hvb
  have hcross_sub : crossSet ⊆ inducedEdges G T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    simp only [crossWitness, he, ↓reduceDIte]
    have he' := (Finset.mem_filter.mp he).2
    have hadj : (contractStarsGraph G U W).adj e.1 e.2 = true := he'.2.2.2
    have hex : ∃ x ∈ clusterOf G U W e.1, ∃ y ∈ clusterOf G U W e.2, G.adj x y = true := by
      simp only [contractStarsGraph, decide_eq_true_eq] at hadj
      exact hadj.2.2.2
    let x := Classical.choose hex
    have hx : x ∈ clusterOf G U W e.1 := (Classical.choose_spec hex).1
    let y := Classical.choose (Classical.choose_spec hex).2
    have hy : y ∈ clusterOf G U W e.2 := (Classical.choose_spec (Classical.choose_spec hex).2).1
    have hxy : G.adj x y = true := (Classical.choose_spec (Classical.choose_spec hex).2).2
    have hne : x ≠ y := fun h => by rw [h, G.irrefl] at hxy; cases hxy
    have hxT : x ∈ T := Finset.mem_biUnion.mpr ⟨e.1, he'.1, hx⟩
    have hyT : y ∈ T := Finset.mem_biUnion.mpr ⟨e.2, he'.2.1, hy⟩
    change orient (x, y) ∈ inducedEdges G T
    dsimp only [orient]
    split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT, hyT, hlt, hxy⟩
    · have hgt : y.val < x.val := by
        have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyT, hxT, hgt, by rw [G.symm]; exact hxy⟩
  have hcross_card : crossSet.card = (inducedEdges (contractStarsGraph G U W) T').card := by
    apply Finset.card_image_of_injOn
    intro e₁ he₁ e₂ he₂ heq
    have he₁m : e₁ ∈ inducedEdges (contractStarsGraph G U W) T' := Finset.mem_coe.mp he₁
    have he₂m : e₂ ∈ inducedEdges (contractStarsGraph G U W) T' := Finset.mem_coe.mp he₂
    have he₁' := (Finset.mem_filter.mp he₁m).2
    have he₂' := (Finset.mem_filter.mp he₂m).2
    simp only [crossWitness, he₁m, he₂m, ↓reduceDIte] at heq
    have hex₁ : ∃ x ∈ clusterOf G U W e₁.1, ∃ y ∈ clusterOf G U W e₁.2, G.adj x y = true := by
      have h := he₁'.2.2.2; simp only [contractStarsGraph, decide_eq_true_eq] at h; exact h.2.2.2
    have hex₂ : ∃ x ∈ clusterOf G U W e₂.1, ∃ y ∈ clusterOf G U W e₂.2, G.adj x y = true := by
      have h := he₂'.2.2.2; simp only [contractStarsGraph, decide_eq_true_eq] at h; exact h.2.2.2
    set x₁ := Classical.choose hex₁
    set y₁ := Classical.choose (Classical.choose_spec hex₁).2
    set x₂ := Classical.choose hex₂
    set y₂ := Classical.choose (Classical.choose_spec hex₂).2
    have hx₁ : x₁ ∈ clusterOf G U W e₁.1 := (Classical.choose_spec hex₁).1
    have hy₁ : y₁ ∈ clusterOf G U W e₁.2 := (Classical.choose_spec (Classical.choose_spec hex₁).2).1
    have hx₂ : x₂ ∈ clusterOf G U W e₂.1 := (Classical.choose_spec hex₂).1
    have hy₂ : y₂ ∈ clusterOf G U W e₂.2 := (Classical.choose_spec (Classical.choose_spec hex₂).2).1
    have hcases : (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
      dsimp only [orient] at heq
      split_ifs at heq with h1 h2
      · exact Or.inl (Prod.mk.inj heq)
      · exact Or.inr ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
      · exact Or.inr ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
      · exact Or.inl ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
    rcases hcases with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
    · have h1 := hrep_uniq he₁'.1 he₂'.1 hx₁ (hx_eq ▸ hx₂)
      have h2 := hrep_uniq he₁'.2.1 he₂'.2.1 hy₁ (hy_eq ▸ hy₂)
      exact Prod.ext h1 h2
    · have h1 := hrep_uniq he₁'.1 he₂'.2.1 hx₁ (hx_eq ▸ hy₂)
      have h2 := hrep_uniq he₁'.2.1 he₂'.1 hy₁ (hy_eq ▸ hx₂)
      have hlt₁ : e₁.1.val < e₁.2.val := he₁'.2.2.1
      have hlt₂ : e₂.1.val < e₂.2.val := he₂'.2.2.1
      rw [h1, h2] at hlt₁
      omega
  have hstar_sub : starSet ⊆ inducedEdges G T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨a, x⟩, hax, rfl⟩
    rcases Finset.mem_sigma.mp hax with ⟨ha, hxL⟩
    rcases Finset.mem_inter.mp ha with ⟨haT', haS⟩
    have haCl : a ∈ clusterOf G U W a := by simp [clusterOf, haS, starVerts]
    have hxCl : x ∈ clusterOf G U W a := by simp [clusterOf, haS, starVerts, hxL]
    have haT : a ∈ T := Finset.mem_biUnion.mpr ⟨a, haT', haCl⟩
    have hxT : x ∈ T := Finset.mem_biUnion.mpr ⟨a, haT', hxCl⟩
    have hax_adj : G.adj a x = true := ((mem_starLeaves_iff G U W a x).mp hxL).2.2
    have hne : a ≠ x := fun h => by subst h; rw [G.irrefl] at hax_adj; cases hax_adj
    dsimp only [starEdge, orient]
    split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haT, hxT, hlt, hax_adj⟩
    · have hgt : x.val < a.val := by
        have hne' : a.val ≠ x.val := fun h => hne (Fin.ext h)
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT, haT, hgt, by rw [G.symm]; exact hax_adj⟩
  have hstar_card : starSet.card = s := by
    have hinj : starSet.card = starPairs.card := by
      apply Finset.card_image_of_injOn
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨ha₁, hx₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨ha₂, hx₂⟩
      rcases Finset.mem_inter.mp ha₁ with ⟨ha₁T', ha₁S⟩
      rcases Finset.mem_inter.mp ha₂ with ⟨ha₂T', ha₂S⟩
      have hcases : (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1) := by
        dsimp only [starEdge, orient] at heq
        split_ifs at heq with h1 h2
        · exact Or.inl (Prod.mk.inj heq)
        · exact Or.inr ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
        · exact Or.inr ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
        · exact Or.inl ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases p₁; cases p₂; dsimp only at h1 h2; subst h1; subst h2; rfl
      · exfalso
        exact Finset.disjoint_left.mp (starLeaves_disjoint_extNbrs hW ha₂S) hx₂ (h1 ▸ ha₁S)
    rw [hinj, Finset.card_sigma]
  have hdisj : Disjoint crossSet starSet := by
    rw [Finset.disjoint_left]
    intro p hpC hpS
    rcases Finset.mem_image.mp hpC with ⟨e, he, rfl⟩
    rcases Finset.mem_image.mp hpS with ⟨⟨a, x⟩, hax, heq⟩
    rcases Finset.mem_sigma.mp hax with ⟨ha, hxL⟩
    rcases Finset.mem_inter.mp ha with ⟨haT', haS⟩
    have he' := (Finset.mem_filter.mp he).2
    simp only [crossWitness, he, ↓reduceDIte] at heq
    have hex : ∃ u ∈ clusterOf G U W e.1, ∃ v ∈ clusterOf G U W e.2, G.adj u v = true := by
      have h := he'.2.2.2; simp only [contractStarsGraph, decide_eq_true_eq] at h; exact h.2.2.2
    set u := Classical.choose hex
    set v := Classical.choose (Classical.choose_spec hex).2
    have hu : u ∈ clusterOf G U W e.1 := (Classical.choose_spec hex).1
    have hv : v ∈ clusterOf G U W e.2 := (Classical.choose_spec (Classical.choose_spec hex).2).1
    have haCl : a ∈ clusterOf G U W a := by simp [clusterOf, haS, starVerts]
    have hxCl : x ∈ clusterOf G U W a := by simp [clusterOf, haS, starVerts, hxL]
    have hcases : (a = u ∧ x = v) ∨ (a = v ∧ x = u) := by
      dsimp only [starEdge, orient] at heq
      split_ifs at heq with h1 h2
      · exact Or.inl (Prod.mk.inj heq)
      · exact Or.inr ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
      · exact Or.inr ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
      · exact Or.inl ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
    rcases hcases with ⟨ha_eq, hx_eq⟩ | ⟨ha_eq, hx_eq⟩
    · have h1 := hrep_uniq haT' he'.1 haCl (ha_eq ▸ hu)
      have h2 := hrep_uniq haT' he'.2.1 hxCl (hx_eq ▸ hv)
      have hlt : e.1.val < e.2.val := he'.2.2.1
      rw [← h1, ← h2] at hlt
      exact Nat.lt_irrefl _ hlt
    · have h1 := hrep_uniq haT' he'.2.1 haCl (ha_eq ▸ hv)
      have h2 := hrep_uniq haT' he'.1 hxCl (hx_eq ▸ hu)
      have hlt : e.1.val < e.2.val := he'.2.2.1
      rw [← h1, ← h2] at hlt
      exact Nat.lt_irrefl _ hlt
  have hedge_le : inducedEdgeCount (contractStarsGraph G U W) T' + s ≤ inducedEdgeCount G T := by
    calc inducedEdgeCount (contractStarsGraph G U W) T' + s
        = crossSet.card + starSet.card := by rw [hcross_card, hstar_card]; rfl
      _ = (crossSet ∪ starSet).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (inducedEdges G T).card := Finset.card_le_card (Finset.union_subset hcross_sub hstar_sub)
      _ = inducedEdgeCount G T := rfl
  exact ⟨hT_sub, hT_card, hedge_le⟩

/-- **Lemma 5.3 (Structured 3-Colouring Outside a Closed Set):**
Suppose `G` is `(ℓ, 1 / (3 * Δ))`-sparse, `W` is closed, `|U| ≤ ℓ`, and every `u ∈ N_{U \ W}(W)`
has induced degree in `G[U \ W]` bounded either by `Δ` (with `3 ≤ Δ`) or by `Δ - 1` (with `1 ≤ Δ`).
Then `G[U \ (W ∪ N_U(W))]` admits a proper 3-colouring `χ` such that for every `u ∈ N_{U \ W}(W)`,
the neighbourhood `N_{U \ W}(u)` is monochromatic under `χ`. -/
theorem lemma5_3_structured_threeColoring {n ℓ Δ : Nat} (G : SimpleGraphSpec n)
    (ord : VertexOrder n) (U W : Finset (Fin n))
    (hsparse : IsEdgeSparse G ℓ 1 (3 * Δ)) (hU : U.card ≤ ℓ) (hW : IsClosed G ord W)
    (hdeg_guard : (3 ≤ Δ ∧ ∀ u ∈ extNbrs G U W, inducedDeg G (U \ W) u ≤ Δ) ∨
      (1 ≤ Δ ∧ ∀ u ∈ extNbrs G U W, inducedDeg G (U \ W) u ≤ Δ - 1)) :
    ∃ χ : Fin n → Fin 3,
      IsProperOn G ((U \ W) \ extNbrs G U W) χ ∧
      ∀ u ∈ extNbrs G U W, ∃ c : Fin 3, ∀ x ∈ starLeaves G U W u, χ x = c := by
  classical
  let G' := contractStarsGraph G U W
  let V' := contractVerts G U W
  have hdeg_G' : ∀ T' : Finset (Fin n), T' ⊆ V' → T'.Nonempty →
      2 * inducedEdgeCount G' T' < 3 * T'.card := by
    intro T' hT' hne
    obtain ⟨hT_sub, hT_card, hedge_le⟩ := contractStarsGraph_preimage_bounds hW T' hT'
    let T := T'.biUnion (clusterOf G U W)
    let s := ∑ a ∈ T' ∩ extNbrs G U W, (starLeaves G U W a).card
    have hT_le_ell : T.card ≤ ℓ := le_trans (Finset.card_le_card (hT_sub.trans Finset.sdiff_subset)) hU
    have hsp : (3 * Δ) * inducedEdgeCount G T ≤ (3 * Δ + 1) * T.card := hsparse T hT_le_ell
    have hpos : 0 < T'.card := Finset.card_pos.mpr hne
    have hmul_base : (3 * Δ) * (inducedEdgeCount G' T' + s) ≤ (3 * Δ + 1) * (T'.card + s) := by
      rw [← hT_card]
      exact le_trans (Nat.mul_le_mul_left _ hedge_le) hsp
    have hsub_s : (3 * Δ) * inducedEdgeCount G' T' ≤ (3 * Δ + 1) * T'.card + s := by
      have h1 : (3 * Δ) * inducedEdgeCount G' T' + (3 * Δ) * s ≤
          (3 * Δ + 1) * T'.card + s + (3 * Δ) * s := by
        calc (3 * Δ) * inducedEdgeCount G' T' + (3 * Δ) * s
            = (3 * Δ) * (inducedEdgeCount G' T' + s) := by ring
          _ ≤ (3 * Δ + 1) * (T'.card + s) := hmul_base
          _ = (3 * Δ + 1) * T'.card + s + (3 * Δ) * s := by ring
      exact Nat.le_of_add_le_add_right h1
    rcases hdeg_guard with ⟨hΔ3, hdeg⟩ | ⟨hΔ1, hdeg⟩
    · have hs_le : s ≤ Δ * T'.card := by
        calc s = ∑ a ∈ T' ∩ extNbrs G U W, (starLeaves G U W a).card := rfl
          _ ≤ ∑ _a ∈ T' ∩ extNbrs G U W, Δ := by
              apply Finset.sum_le_sum
              intro a ha
              exact hdeg a (Finset.mem_inter.mp ha).2
          _ = (T' ∩ extNbrs G U W).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ T'.card * Δ := Nat.mul_le_mul_right Δ (Finset.card_le_card Finset.inter_subset_left)
          _ = Δ * T'.card := mul_comm _ _
      have hlt : (3 * Δ) * (2 * inducedEdgeCount G' T') < (3 * Δ) * (3 * T'.card) := by
        calc (3 * Δ) * (2 * inducedEdgeCount G' T')
            = 2 * ((3 * Δ) * inducedEdgeCount G' T') := by ring
          _ ≤ 2 * ((3 * Δ + 1) * T'.card + s) := Nat.mul_le_mul_left 2 hsub_s
          _ ≤ 2 * ((3 * Δ + 1) * T'.card + Δ * T'.card) :=
              Nat.mul_le_mul_left 2 (Nat.add_le_add_left hs_le _)
          _ = (8 * Δ + 2) * T'.card := by ring
          _ < (9 * Δ) * T'.card := Nat.mul_lt_mul_of_pos_right (by omega) hpos
          _ = (3 * Δ) * (3 * T'.card) := by ring
      exact Nat.lt_of_mul_lt_mul_left hlt
    · have hs_le : s ≤ (Δ - 1) * T'.card := by
        calc s = ∑ a ∈ T' ∩ extNbrs G U W, (starLeaves G U W a).card := rfl
          _ ≤ ∑ _a ∈ T' ∩ extNbrs G U W, (Δ - 1) := by
              apply Finset.sum_le_sum
              intro a ha
              exact hdeg a (Finset.mem_inter.mp ha).2
          _ = (T' ∩ extNbrs G U W).card * (Δ - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ T'.card * (Δ - 1) :=
              Nat.mul_le_mul_right (Δ - 1) (Finset.card_le_card Finset.inter_subset_left)
          _ = (Δ - 1) * T'.card := mul_comm _ _
      have hcomb : (3 * Δ + 1) * T'.card + (Δ - 1) * T'.card = (4 * Δ) * T'.card := by
        have hsum : (3 * Δ + 1) + (Δ - 1) = 4 * Δ := by omega
        rw [← add_mul, hsum]
      have hlt : (3 * Δ) * (2 * inducedEdgeCount G' T') < (3 * Δ) * (3 * T'.card) := by
        calc (3 * Δ) * (2 * inducedEdgeCount G' T')
            = 2 * ((3 * Δ) * inducedEdgeCount G' T') := by ring
          _ ≤ 2 * ((3 * Δ + 1) * T'.card + s) := Nat.mul_le_mul_left 2 hsub_s
          _ ≤ 2 * ((3 * Δ + 1) * T'.card + (Δ - 1) * T'.card) :=
              Nat.mul_le_mul_left 2 (Nat.add_le_add_left hs_le _)
          _ = 2 * ((4 * Δ) * T'.card) := by rw [hcomb]
          _ = (8 * Δ) * T'.card := by ring
          _ < (9 * Δ) * T'.card := Nat.mul_lt_mul_of_pos_right (by omega) hpos
          _ = (3 * Δ) * (3 * T'.card) := by ring
      exact Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨χ', hχ'⟩ := isProperOn_of_two_mul_edges_lt G' (by decide : 0 < 3) V' hdeg_G'
  -- Map each vertex `v ∈ U \ W` to its unique cluster representative in `V'`.
  let rep : Fin n → Fin n := fun v =>
    if hv : v ∈ U \ W then Classical.choose (exists_cluster_mem G U W hv) else v
  have hrep_spec : ∀ {v : Fin n} (hv : v ∈ U \ W),
      rep v ∈ V' ∧ v ∈ clusterOf G U W (rep v) := fun hv => by
    simp only [rep, hv, ↓reduceDIte]
    exact Classical.choose_spec (exists_cluster_mem G U W hv)
  have hrep_eq_of_mem : ∀ {v a : Fin n} (hv : v ∈ U \ W),
      a ∈ V' → v ∈ clusterOf G U W a → rep v = a := by
    intro v a hv ha hva
    obtain ⟨hrV, hvr⟩ := hrep_spec hv
    by_contra hne
    exact Finset.disjoint_left.mp (clusterOf_disjoint hW hrV ha hne) hvr hva
  refine ⟨fun v => χ' (rep v), ?_, ?_⟩
  · intro x hx y hy hadj
    rcases Finset.mem_sdiff.mp hx with ⟨hxUW, hxS⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hyUW, hyS⟩
    obtain ⟨hrxV, hxr⟩ := hrep_spec hxUW
    obtain ⟨hryV, hyr⟩ := hrep_spec hyUW
    have hrep_ne : rep x ≠ rep y := by
      intro heq
      rw [← heq] at hyr
      dsimp only [clusterOf] at hxr hyr
      split_ifs at hxr hyr with hrS
      · rcases Finset.mem_insert.mp hxr with hxr_eq | hxL
        · exact hxS (hxr_eq ▸ hrS)
        · rcases Finset.mem_insert.mp hyr with hyr_eq | hyL
          · exact hyS (hyr_eq ▸ hrS)
          · rw [starLeaves_indep hW hrS hxL hyL] at hadj
            cases hadj
      · rw [Finset.mem_singleton] at hxr hyr
        rw [hxr, hyr, G.irrefl] at hadj
        cases hadj
    have hadj' : G'.adj (rep x) (rep y) = true := by
      simp only [G', contractStarsGraph, decide_eq_true_eq]
      exact ⟨hrxV, hryV, hrep_ne, x, hxr, y, hyr, hadj⟩
    exact hχ' (rep x) hrxV (rep y) hryV hadj'
  · intro u huS
    refine ⟨χ' u, fun x hxL => ?_⟩
    have hxUW : x ∈ U \ W := (Finset.mem_filter.mp hxL).1
    have huV : u ∈ V' := Finset.mem_union_left _ huS
    have hxCl : x ∈ clusterOf G U W u := by simp [clusterOf, huS, starVerts, hxL]
    dsimp only
    rw [hrep_eq_of_mem hxUW huV hxCl]

/-! ## Section 4: Closure Descendant Representation & Linear Size Bound (Lemma 5.4) -/

/-- Inserting a fresh vertex `v ∉ B` adjacent to every vertex of `S ⊆ B` increases the induced
edge count by at least `|S|`. -/
theorem inducedEdgeCount_insert_ge {n : Nat} (G : SimpleGraphSpec n)
    (B : Finset (Fin n)) (v : Fin n) (hv : v ∉ B)
    (S : Finset (Fin n)) (hSB : S ⊆ B) (hadj : ∀ u ∈ S, G.adj v u = true) :
    inducedEdgeCount G B + S.card ≤ inducedEdgeCount G (insert v B) := by
  classical
  let orient : Fin n → Fin n × Fin n := fun u =>
    if v.val < u.val then (v, u) else (u, v)
  let newEdges : Finset (Fin n × Fin n) := S.image orient
  have hsubB : inducedEdges G B ⊆ inducedEdges G (insert v B) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, hlt, ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem h1,
      Finset.mem_insert_of_mem h2, hlt, ha⟩
  have hsubNew : newEdges ⊆ inducedEdges G (insert v B) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨u, huS, rfl⟩
    have huB : u ∈ B := hSB huS
    have hvu : G.adj v u = true := hadj u huS
    have hne : v ≠ u := fun h => hv (h ▸ huB)
    dsimp only [orient]
    split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v B,
        Finset.mem_insert_of_mem huB, hlt, hvu⟩
    · have hgt : u.val < v.val := by
        have hne' : v.val ≠ u.val := fun h => hne (Fin.ext h)
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem huB,
        Finset.mem_insert_self v B, hgt, by rw [G.symm]; exact hvu⟩
  have hdisj : Disjoint (inducedEdges G B) newEdges := by
    rw [Finset.disjoint_left]
    intro p hpB hpN
    rcases (Finset.mem_filter.mp hpB).2 with ⟨h1, h2, _, _⟩
    rcases Finset.mem_image.mp hpN with ⟨u, _, rfl⟩
    dsimp only [orient] at h1 h2
    split_ifs at h1 h2
    · exact hv h1
    · exact hv h2
  have hcardNew : newEdges.card = S.card := by
    apply Finset.card_image_of_injOn
    intro u₁ hu₁ u₂ hu₂ heq
    have hne₁ : v ≠ u₁ := fun h => hv (h ▸ hSB (Finset.mem_coe.mp hu₁))
    have hne₂ : v ≠ u₂ := fun h => hv (h ▸ hSB (Finset.mem_coe.mp hu₂))
    dsimp only [orient] at heq
    split_ifs at heq with h1 h2
    · exact (Prod.mk.inj heq).2
    · exact absurd (Prod.mk.inj heq).1 hne₂
    · exact absurd (Prod.mk.inj heq).1.symm hne₁
    · exact (Prod.mk.inj heq).1
  calc inducedEdgeCount G B + S.card
      = (inducedEdges G B).card + newEdges.card := by rw [hcardNew]; rfl
    _ = (inducedEdges G B ∪ newEdges).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (inducedEdges G (insert v B)).card :=
        Finset.card_le_card (Finset.union_subset hsubB hsubNew)
    _ = inducedEdgeCount G (insert v B) := rfl

/-- Attaching a decreasing path `P` starting inside `B` preserves the unit edge-per-vertex gain:
`|E(B ∪ P)| ≥ |E(B)| + |(B ∪ P) \ B|` and `|(B ∪ P) \ B| ≤ P.length - 1`. -/
theorem inducedEdgeCount_union_decPath_ge {n : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n) :
    ∀ {P : List (Fin n)}, IsDecPath G ord P →
      ∀ (B : Finset (Fin n)), (∀ s, P.head? = some s → s ∈ B) →
        ((B ∪ P.toFinset) \ B).card ≤ P.length - 1 ∧
        inducedEdgeCount G B + ((B ∪ P.toFinset) \ B).card ≤
          inducedEdgeCount G (B ∪ P.toFinset) := by
  intro P hP
  induction hP with
  | single v =>
      intro B hhead
      have hvB : v ∈ B := hhead v rfl
      have heq : B ∪ ([v] : List (Fin n)).toFinset = B := by
        ext x; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_union, Finset.mem_singleton]
        exact ⟨fun h => h.elim id (fun hx => hx ▸ hvB), Or.inl⟩
      rw [heq, Finset.sdiff_self]
      simp
  | @cons u v rest hadj _ hrest ih =>
      intro B hhead
      have huB : u ∈ B := hhead u rfl
      have hunion_eq : B ∪ (u :: v :: rest).toFinset = insert v B ∪ (v :: rest).toFinset := by
        ext x
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hxB | rfl | rfl | hxr)
          · exact Or.inl (Or.inr hxB)
          · exact Or.inl (Or.inr huB)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inr hxr)
        · rintro ((rfl | hxB) | (rfl | hxr))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl hxB
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr hxr))
      by_cases hvB : v ∈ B
      · have hins : insert v B = B := Finset.insert_eq_of_mem hvB
        rw [hunion_eq, hins]
        obtain ⟨hcard, hedge⟩ := ih B (fun s hs => by
          simp only [List.head?_cons, Option.some.injEq] at hs; exact hs ▸ hvB)
        refine ⟨le_trans hcard (by simp), hedge⟩
      · let B' := insert v B
        have hstep : inducedEdgeCount G B + 1 ≤ inducedEdgeCount G B' := by
          have h := inducedEdgeCount_insert_ge G B v hvB {u} (Finset.singleton_subset_iff.mpr huB)
            (fun x hx => by rw [Finset.mem_singleton.mp hx, G.symm]; exact hadj)
          simpa using h
        obtain ⟨hcard', hedge'⟩ := ih B' (fun s hs => by
          simp only [List.head?_cons, Option.some.injEq] at hs
          rw [← hs]; exact Finset.mem_insert_self v B)
        have hsdiff_eq : (B' ∪ (v :: rest).toFinset) \ B =
            insert v ((B' ∪ (v :: rest).toFinset) \ B') := by
          ext x
          simp only [B', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
            List.toFinset_cons]
          constructor
          · rintro ⟨h1, hxB⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨h1, fun h => h.elim hxv hxB⟩
          · rintro (rfl | ⟨h1, hxB'⟩)
            · exact ⟨Or.inl (Or.inl rfl), hvB⟩
            · exact ⟨h1, fun hxB => hxB' (Or.inr hxB)⟩
        have hvnot : v ∉ (B' ∪ (v :: rest).toFinset) \ B' := by
          simp [B', Finset.mem_sdiff]
        rw [hunion_eq, hsdiff_eq, Finset.card_insert_of_notMem hvnot]
        refine ⟨?_, ?_⟩
        · simp only [List.length_cons] at hcard' ⊢
          omega
        · dsimp only [B'] at hstep hedge' ⊢
          omega

/-- Helper: every vertex on a decreasing path `P` starting in `U` lies in `descSet G ord U`. -/
private theorem decPath_mem_descSet {n : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n} :
    ∀ {P : List (Fin n)}, IsDecPath G ord P →
      ∀ {U : Finset (Fin n)}, (∀ s, P.head? = some s → s ∈ U) →
        ∀ x ∈ P, x ∈ descSet G ord U := by
  intro P hP
  induction hP with
  | single v =>
      intro U hhead x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact subset_descSet G ord U (hhead x rfl)
  | @cons u v rest hadj hlt hrest ih =>
      intro U hhead x hx
      have huU : u ∈ U := hhead u rfl
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact subset_descSet G ord U huU
      · have hv_desc : v ∈ descSet G ord U :=
          descSet_step_mem G ord U (subset_descSet G ord U huU) hadj hlt
        have hstep := ih (U := descSet G ord U) (fun s hs => by
          simp only [List.head?_cons, Option.some.injEq] at hs; exact hs ▸ hv_desc) x hx'
        rwa [descSet_idem] at hstep

/-- Helper: under `T ⊆ U_i`, `Desc(T) ⊆ T`, and decreasing-path length bound `a` in `G[V \ T]`,
every vertex `w ∈ descSet G ord U_i` is reached by a decreasing path starting in `U_i` of length
at most `a` (and staying inside `descSet G ord U_i`). -/
private theorem exists_short_decPath_to_desc {n a : Nat} {G : SimpleGraphSpec n}
    {ord : VertexOrder n} {T U_i : Finset (Fin n)} (ha : 1 ≤ a) (hTU : T ⊆ U_i)
    (hTdesc : ∀ u ∈ T, ∀ v : Fin n, G.adj u v = true → ord.lt v u → v ∈ T)
    (hpathLen : ∀ P : List (Fin n), IsDecPath G ord P → (∀ v ∈ P, v ∉ T) → P.length ≤ a)
    {w : Fin n} (hw : w ∈ descSet G ord U_i) :
    ∃ P : List (Fin n), IsDecPath G ord P ∧ (∀ s, P.head? = some s → s ∈ U_i) ∧
      w ∈ P ∧ P.length ≤ a ∧ (∀ x ∈ P, x ∈ descSet G ord U_i) := by
  by_cases hwU : w ∈ U_i
  · refine ⟨[w], IsDecPath.single w, fun s hs => by
      simp only [List.head?_cons, Option.some.injEq] at hs; exact hs ▸ hwU,
      List.mem_cons_self .., ha, fun x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact subset_descSet G ord U_i hwU
  · rcases (mem_descSet_iff G ord U_i w).mp hw with ⟨s, hsU, P, hP, hhead, hlast⟩
    have hT_closed_path : ∀ Q : List (Fin n), IsDecPath G ord Q →
        ∀ u ∈ Q, u ∈ T → ∀ v, Q.getLast? = some v → v ∈ T := by
      intro Q hQ
      induction hQ with
      | single x =>
          intro u hu huT v hv
          rw [List.mem_singleton] at hu
          simp only [List.getLast?_singleton, Option.some.injEq] at hv
          subst hu; subst hv; exact huT
      | @cons x y ys hadj hlt hrest ih =>
          intro u hu huT v hv
          have hv' : (y :: ys).getLast? = some v := by simpa [List.getLast?_cons_cons] using hv
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ih y (List.mem_cons_self ..) (hTdesc u huT y hadj hlt) v hv'
          · exact ih u hu' huT v hv'
    have hnotT : ∀ x ∈ P, x ∉ T := fun x hx hxT => hwU (hTU (hT_closed_path P hP x hx hxT w hlast))
    have hlen : P.length ≤ a := hpathLen P hP hnotT
    have hwP : w ∈ P := List.mem_of_getLast? hlast
    have hhead' : ∀ s', P.head? = some s' → s' ∈ U_i := fun s' hs' => by
      rw [hhead, Option.some.injEq] at hs'
      exact hs' ▸ hsU
    exact ⟨P, hP, hhead', hwP, hlen, decPath_mem_descSet hP hhead'⟩

/-- **Claim 5.6 (Density-Gain Step for Hops and Lassos):**
If `W = descSet G ord U_i` is not closed (so it admits a 2-, 3-, 4-hop or lasso), then there exist
`Q_new ⊆ V \ W` (the `≤ 3` fresh vertices of the hop/lasso) and `U_next ⊇ U_i` such that:
1. `Q_new.Nonempty` and `Q_new.card ≤ 3`,
2. `Q_new ⊆ U_next ⊆ W ∪ Q_new`,
3. `(U_next \ U_i).card ≤ 2 * a + 1`,
4. `inducedEdgeCount G U_i + (U_next \ U_i).card + 1 ≤ inducedEdgeCount G U_next`, and
5. every vertex of `Q_new` belongs to every closed superset `C ⊇ W`. -/
theorem claim5_6_hop_lasso_density_step {n a : Nat} {G : SimpleGraphSpec n} {ord : VertexOrder n}
    {T U_i : Finset (Fin n)} (ha : 1 ≤ a) (hTU : T ⊆ U_i)
    (hTdesc : ∀ u ∈ T, ∀ v : Fin n, G.adj u v = true → ord.lt v u → v ∈ T)
    (hpathLen : ∀ P : List (Fin n), IsDecPath G ord P → (∀ v ∈ P, v ∉ T) → P.length ≤ a)
    (hnotClosed : ¬ IsClosed G ord (descSet G ord U_i)) :
    ∃ (Q_new U_next : Finset (Fin n)),
      Q_new.Nonempty ∧ Q_new.card ≤ 3 ∧
      Disjoint Q_new (descSet G ord U_i) ∧
      U_i ⊆ U_next ∧ Q_new ⊆ U_next ∧ U_next ⊆ descSet G ord U_i ∪ Q_new ∧
      (U_next \ U_i).card ≤ 2 * a + 1 ∧
      inducedEdgeCount G U_i + (U_next \ U_i).card + 1 ≤ inducedEdgeCount G U_next ∧
      (∀ C : Finset (Fin n), descSet G ord U_i ⊆ C → IsClosed G ord C → Q_new ⊆ C) := by
  classical
  let W := descSet G ord U_i
  have hdescW : ∀ u ∈ W, ∀ v : Fin n, G.adj u v = true → ord.lt v u → v ∈ W :=
    fun _ hu _ hadj hlt => descSet_step_mem G ord U_i hu hadj hlt
  -- Helper: union `U_i` with two decreasing paths to `w₁, w₂ ∈ W`.
  have hbase2 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∃ B : Finset (Fin n),
      U_i ⊆ B ∧ B ⊆ W ∧ w₁ ∈ B ∧ w₂ ∈ B ∧
      (B \ U_i).card ≤ 2 * (a - 1) ∧
      inducedEdgeCount G U_i + (B \ U_i).card ≤ inducedEdgeCount G B := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨P₁, hP₁, hhd₁, hw₁P, hlen₁, hsub₁⟩ :=
      exists_short_decPath_to_desc ha hTU hTdesc hpathLen hw₁
    obtain ⟨P₂, hP₂, hhd₂, hw₂P, hlen₂, hsub₂⟩ :=
      exists_short_decPath_to_desc ha hTU hTdesc hpathLen hw₂
    let B₁ := U_i ∪ P₁.toFinset
    obtain ⟨hc₁, he₁⟩ := inducedEdgeCount_union_decPath_ge G ord hP₁ U_i hhd₁
    let B₂ := B₁ ∪ P₂.toFinset
    obtain ⟨hc₂, he₂⟩ := inducedEdgeCount_union_decPath_ge G ord hP₂ B₁
      (fun s hs => Finset.mem_union_left _ (hhd₂ s hs))
    have hsub12 : U_i ⊆ B₁ := Finset.subset_union_left
    have hsub2 : B₁ ⊆ B₂ := Finset.subset_union_left
    have hsdiff_card : (B₂ \ U_i).card = (B₁ \ U_i).card + (B₂ \ B₁).card := by
      have h1 := Finset.card_sdiff_of_subset (hsub12.trans hsub2)
      have h2 := Finset.card_sdiff_of_subset hsub12
      have h3 := Finset.card_sdiff_of_subset hsub2
      have hc1 := Finset.card_le_card hsub12
      have hc2 := Finset.card_le_card hsub2
      omega
    refine ⟨B₂, hsub12.trans hsub2, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · rcases Finset.mem_union.mp hx₁ with hxU | hxP₁
        · exact subset_descSet G ord U_i hxU
        · exact hsub₁ x (List.mem_toFinset.mp hxP₁)
      · exact hsub₂ x (List.mem_toFinset.mp hx₂)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hw₁P))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hw₂P)
    · dsimp only [B₁, B₂] at hsdiff_card hc₁ hc₂ ⊢
      omega
    · dsimp only [B₁, B₂] at hsdiff_card he₁ he₂ ⊢
      omega
  -- Helper: inserting one fresh vertex `v ∉ B` adjacent to `S ⊆ B` increases `(B' \ U_i)` by 1.
  have hadd1 : ∀ {B : Finset (Fin n)} {v : Fin n} {S : Finset (Fin n)},
      U_i ⊆ B → v ∉ B → S ⊆ B → (∀ u ∈ S, G.adj v u = true) →
      ((insert v B) \ U_i).card = (B \ U_i).card + 1 ∧
      inducedEdgeCount G B + S.card ≤ inducedEdgeCount G (insert v B) := by
    intro B v S hUB hvB hSB hadj
    have h1 := Finset.card_sdiff_of_subset hUB
    have h2 := Finset.card_sdiff_of_subset (hUB.trans (Finset.subset_insert v B))
    have hc := Finset.card_le_card hUB
    rw [Finset.card_insert_of_notMem hvB] at h2
    exact ⟨by omega, inducedEdgeCount_insert_ge G B v hvB S hSB hadj⟩
  -- Since `W` is `descClosed`, one of `no2Hop`, `no3Hop`, `no4Hop`, or `noLasso` must fail.
  by_cases h2 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x : Fin n, x ∉ W →
      G.adj w₁ x = true → G.adj x w₂ = true → w₁ = w₂
  · by_cases h3 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x y : Fin n, x ∉ W → y ∉ W → x ≠ y →
        G.adj w₁ x = true → G.adj x y = true → G.adj y w₂ = true → False
    · by_cases h4 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ x y z : Fin n,
          x ∉ W → y ∉ W → z ∉ W → x ≠ y → y ≠ z → x ≠ z →
          G.adj w₁ x = true → G.adj x y = true → G.adj y z = true → G.adj z w₂ = true → False
      · by_cases hl : ∀ w ∈ W, ∀ x y z : Fin n,
            x ∉ W → y ∉ W → z ∉ W → x ≠ y → y ≠ z → x ≠ z →
            G.adj w x = true → G.adj x y = true → G.adj y z = true → G.adj z x = true → False
        · exact absurd ⟨hdescW, h2, h3, h4, hl⟩ hnotClosed
        · -- Case 4: Lasso `(w, x, y, z)`.
          push Not at hl
          rcases hl with ⟨w, hw, x, y, z, hxW, hyW, hzW, hxy, hyz, hxz, hwx, hxyA, hyzA, hzxA, _⟩
          obtain ⟨B, hUB, hBW, hwB, _, hBcard, hBedge⟩ := hbase2 w hw w hw
          have hxB : x ∉ B := fun h => hxW (hBW h)
          let B₁ := insert x B
          have h1 := hadd1 hUB hxB (Finset.singleton_subset_iff.mpr hwB)
            (fun u hu => by rw [Finset.mem_singleton.mp hu, G.symm]; exact hwx)
          have hyB₁ : y ∉ B₁ := fun h =>
            (Finset.mem_insert.mp h).elim (fun hyx => hxy hyx.symm) (fun hyB => hyW (hBW hyB))
          let B₂ := insert y B₁
          have h2' := hadd1 (hUB.trans (Finset.subset_insert _ _)) hyB₁
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x B))
            (fun u hu => by rw [Finset.mem_singleton.mp hu, G.symm]; exact hxyA)
          have hzB₂ : z ∉ B₂ := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h1'
            · exact hyz rfl
            · rcases Finset.mem_insert.mp h1' with rfl | hzB
              · exact hxz rfl
              · exact hzW (hBW hzB)
          let B₃ := insert z B₂
          have hS2 : ({x, y} : Finset (Fin n)) ⊆ B₂ := by
            intro u hu
            rcases Finset.mem_insert.mp hu with hux | huy
            · rw [hux]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self x B)
            · rw [Finset.mem_singleton.mp huy]; exact Finset.mem_insert_self y B₁
          have h3' := hadd1 (hUB.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
            hzB₂ hS2 (fun u hu => by
              rcases Finset.mem_insert.mp hu with hux | huy
              · rw [hux]; exact hzxA
              · rw [Finset.mem_singleton.mp huy, G.symm]; exact hyzA)
          have hcard2 : ({x, y} : Finset (Fin n)).card = 2 := by
            rw [Finset.card_pair hxy]
          let Q : Finset (Fin n) := {x, y, z}
          refine ⟨Q, B₃, ⟨x, by simp [Q]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact le_trans (Finset.card_insert_le _ _) (by
              have := Finset.card_insert_le y ({z} : Finset (Fin n)); simp at this ⊢; omega)
          · rw [Finset.disjoint_left]
            intro u huQ huW
            simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
            rcases huQ with rfl | rfl | rfl <;> contradiction
          · exact hUB.trans ((Finset.subset_insert _ _).trans
              ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
          · intro u huQ
            simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
            rcases huQ with rfl | rfl | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_self _ _
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu2
            · exact Finset.mem_union_right _ (by simp [Q])
            · rcases Finset.mem_insert.mp hu2 with rfl | hu1
              · exact Finset.mem_union_right _ (by simp [Q])
              · rcases Finset.mem_insert.mp hu1 with rfl | huB
                · exact Finset.mem_union_right _ (by simp [Q])
                · exact Finset.mem_union_left _ (hBW huB)
          · dsimp only [B₁, B₂, B₃] at h1 h2' h3' ⊢
            omega
          · simp only [Finset.card_singleton] at h1 h2'
            rw [hcard2] at h3'
            dsimp only [B₁, B₂, B₃] at h1 h2' h3' ⊢
            omega
          · intro C hWC hC u huQ
            obtain ⟨hxC, hyC, hzC⟩ :=
              (hop_lasso_mem_of_subset_closed hWC hC).2.2.2 w hw x y z hxW hyW hzW
                hxy hyz hxz hwx hxyA hyzA hzxA
            simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
            rcases huQ with rfl | rfl | rfl <;> assumption
      · -- Case 3: 4-hop `(w₁, x, y, z, w₂)`.
        push Not at h4
        rcases h4 with ⟨w₁, hw₁, w₂, hw₂, x, y, z, hxW, hyW, hzW, hxy, hyz, hxz, h1A, h2A, h3A, h4A, _⟩
        obtain ⟨B, hUB, hBW, hw₁B, hw₂B, hBcard, hBedge⟩ := hbase2 w₁ hw₁ w₂ hw₂
        have hxB : x ∉ B := fun h => hxW (hBW h)
        let B₁ := insert x B
        have h1 := hadd1 hUB hxB (Finset.singleton_subset_iff.mpr hw₁B)
          (fun u hu => by rw [Finset.mem_singleton.mp hu, G.symm]; exact h1A)
        have hyB₁ : y ∉ B₁ := fun h =>
          (Finset.mem_insert.mp h).elim (fun hyx => hxy hyx.symm) (fun hyB => hyW (hBW hyB))
        let B₂ := insert y B₁
        have h2' := hadd1 (hUB.trans (Finset.subset_insert _ _)) hyB₁
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x B))
          (fun u hu => by rw [Finset.mem_singleton.mp hu, G.symm]; exact h2A)
        have hzB₂ : z ∉ B₂ := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h1'
          · exact hyz rfl
          · rcases Finset.mem_insert.mp h1' with rfl | hzB
            · exact hxz rfl
            · exact hzW (hBW hzB)
        let B₃ := insert z B₂
        have hyw₂_ne : y ≠ w₂ := fun h => hyW (h ▸ hw₂)
        have hS2 : ({y, w₂} : Finset (Fin n)) ⊆ B₂ := by
          intro u hu
          rcases Finset.mem_insert.mp hu with huy | huw
          · rw [huy]; exact Finset.mem_insert_self y B₁
          · rw [Finset.mem_singleton.mp huw]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw₂B)
        have h3' := hadd1 (hUB.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
          hzB₂ hS2 (fun u hu => by
            rcases Finset.mem_insert.mp hu with huy | huw
            · rw [huy, G.symm]; exact h3A
            · rw [Finset.mem_singleton.mp huw]; exact h4A)
        have hcard2 : ({y, w₂} : Finset (Fin n)).card = 2 := Finset.card_pair hyw₂_ne
        let Q : Finset (Fin n) := {x, y, z}
        refine ⟨Q, B₃, ⟨x, by simp [Q]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact le_trans (Finset.card_insert_le _ _) (by
            have := Finset.card_insert_le y ({z} : Finset (Fin n)); simp at this ⊢; omega)
        · rw [Finset.disjoint_left]
          intro u huQ huW
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
          rcases huQ with rfl | rfl | rfl <;> contradiction
        · exact hUB.trans ((Finset.subset_insert _ _).trans
            ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
        · intro u huQ
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
          rcases huQ with rfl | rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_self _ _
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu2
          · exact Finset.mem_union_right _ (by simp [Q])
          · rcases Finset.mem_insert.mp hu2 with rfl | hu1
            · exact Finset.mem_union_right _ (by simp [Q])
            · rcases Finset.mem_insert.mp hu1 with rfl | huB
              · exact Finset.mem_union_right _ (by simp [Q])
              · exact Finset.mem_union_left _ (hBW huB)
        · dsimp only [B₁, B₂, B₃] at h1 h2' h3' ⊢
          omega
        · simp only [Finset.card_singleton] at h1 h2'
          rw [hcard2] at h3'
          dsimp only [B₁, B₂, B₃] at h1 h2' h3' ⊢
          omega
        · intro C hWC hC u huQ
          obtain ⟨hxC, hyC, hzC⟩ :=
            (hop_lasso_mem_of_subset_closed hWC hC).2.2.1 w₁ hw₁ w₂ hw₂ x y z hxW hyW hzW
              hxy hyz hxz h1A h2A h3A h4A
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
          rcases huQ with rfl | rfl | rfl <;> assumption
    · -- Case 2: 3-hop `(w₁, x, y, w₂)`.
      push Not at h3
      rcases h3 with ⟨w₁, hw₁, w₂, hw₂, x, y, hxW, hyW, hxy, h1A, h2A, h3A, _⟩
      obtain ⟨B, hUB, hBW, hw₁B, hw₂B, hBcard, hBedge⟩ := hbase2 w₁ hw₁ w₂ hw₂
      have hxB : x ∉ B := fun h => hxW (hBW h)
      let B₁ := insert x B
      have h1 := hadd1 hUB hxB (Finset.singleton_subset_iff.mpr hw₁B)
        (fun u hu => by rw [Finset.mem_singleton.mp hu, G.symm]; exact h1A)
      have hyB₁ : y ∉ B₁ := fun h =>
        (Finset.mem_insert.mp h).elim (fun hyx => hxy hyx.symm) (fun hyB => hyW (hBW hyB))
      let B₂ := insert y B₁
      have hxw₂_ne : x ≠ w₂ := fun h => hxW (h ▸ hw₂)
      have hS2 : ({x, w₂} : Finset (Fin n)) ⊆ B₁ := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hux | huw
        · rw [hux]; exact Finset.mem_insert_self x B
        · rw [Finset.mem_singleton.mp huw]; exact Finset.mem_insert_of_mem hw₂B
      have h2' := hadd1 (hUB.trans (Finset.subset_insert _ _)) hyB₁ hS2 (fun u hu => by
        rcases Finset.mem_insert.mp hu with hux | huw
        · rw [hux, G.symm]; exact h2A
        · rw [Finset.mem_singleton.mp huw]; exact h3A)
      have hcard2 : ({x, w₂} : Finset (Fin n)).card = 2 := Finset.card_pair hxw₂_ne
      let Q : Finset (Fin n) := {x, y}
      refine ⟨Q, B₂, ⟨x, by simp [Q]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [Q]
        have := Finset.card_insert_le x ({y} : Finset (Fin n)); simp at this ⊢; omega
      · rw [Finset.disjoint_left]
        intro u huQ huW
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
        rcases huQ with rfl | rfl <;> contradiction
      · exact hUB.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      · intro u huQ
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
        rcases huQ with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_self _ _
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact Finset.mem_union_right _ (by simp [Q])
        · rcases Finset.mem_insert.mp hu1 with rfl | huB
          · exact Finset.mem_union_right _ (by simp [Q])
          · exact Finset.mem_union_left _ (hBW huB)
      · dsimp only [B₁, B₂] at h1 h2' ⊢
        omega
      · simp only [Finset.card_singleton] at h1
        rw [hcard2] at h2'
        dsimp only [B₁, B₂] at h1 h2' ⊢
        omega
      · intro C hWC hC u huQ
        obtain ⟨hxC, hyC⟩ :=
          (hop_lasso_mem_of_subset_closed hWC hC).2.1 w₁ hw₁ w₂ hw₂ x y hxW hyW hxy h1A h2A h3A
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
        rcases huQ with rfl | rfl <;> assumption
  · -- Case 1: 2-hop `(w₁, x, w₂)` with `w₁ ≠ w₂`.
    push Not at h2
    rcases h2 with ⟨w₁, hw₁, w₂, hw₂, x, hxW, h1A, h2A, hne⟩
    obtain ⟨B, hUB, hBW, hw₁B, hw₂B, hBcard, hBedge⟩ := hbase2 w₁ hw₁ w₂ hw₂
    have hxB : x ∉ B := fun h => hxW (hBW h)
    let B₁ := insert x B
    have hS2 : ({w₁, w₂} : Finset (Fin n)) ⊆ B := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huw
      · exact hw₁B
      · rw [Finset.mem_singleton.mp huw]; exact hw₂B
    have h1 := hadd1 hUB hxB hS2 (fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huw
      · rw [G.symm]; exact h1A
      · rw [Finset.mem_singleton.mp huw]; exact h2A)
    have hcard2 : ({w₁, w₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    let Q : Finset (Fin n) := {x}
    refine ⟨Q, B₁, ⟨x, by simp [Q]⟩, by simp [Q], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_singleton_left.mpr hxW
    · exact hUB.trans (Finset.subset_insert _ _)
    · intro u huQ
      rw [Finset.mem_singleton.mp huQ]; exact Finset.mem_insert_self _ _
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huB
      · exact Finset.mem_union_right _ (by simp [Q])
      · exact Finset.mem_union_left _ (hBW huB)
    · dsimp only [B₁] at h1 ⊢
      omega
    · rw [hcard2] at h1
      dsimp only [B₁] at h1 ⊢
      omega
    · intro C hWC hC u huQ
      rw [Finset.mem_singleton.mp huQ]
      exact (hop_lasso_mem_of_subset_closed hWC hC).1 w₁ hw₁ w₂ hw₂ hne x h1A h2A

/-- **Lemma 5.4 (Closure Equals Descendants of a Small Set):**
Let `a ≥ 2` and let `G` be `(ℓ, 1 / (3 * a))`-sparse with vertex order `ord`. Let `T ⊆ U ⊆ Fin n`
satisfy `Desc(T) ⊆ T`, every decreasing path in `G[V \ T]` has at most `a` vertices, and
`25 * a * |U| ≤ ℓ`. Then there exists a vertex set `Z` with `U ⊆ Z`, `|Z| ≤ 25 * |U|`, and
`closure G ord U = descSet G ord Z`. -/
theorem lemma5_4_closure_eq_desc_small {n ℓ a : Nat} (G : SimpleGraphSpec n) (ord : VertexOrder n)
    (T U : Finset (Fin n)) (ha : 2 ≤ a) (hsparse : IsEdgeSparse G ℓ 1 (3 * a))
    (hTU : T ⊆ U) (hTdesc : ∀ u ∈ T, ∀ v : Fin n, G.adj u v = true → ord.lt v u → v ∈ T)
    (hpathLen : ∀ P : List (Fin n), IsDecPath G ord P → (∀ v ∈ P, v ∉ T) → P.length ≤ a)
    (hUcard : 25 * a * U.card ≤ ℓ) :
    ∃ Z : Finset (Fin n), U ⊆ Z ∧ Z.card ≤ 25 * U.card ∧
      closure G ord U = descSet G ord Z := by
  classical
  rcases Nat.eq_zero_or_pos U.card with hU0 | hUpos
  · have hUe : U = ∅ := Finset.card_eq_zero.mp hU0
    subst hUe
    exact ⟨∅, Finset.Subset.refl _, by simp, by rw [closure_empty, descSet_empty]⟩
  · let s := U.card
    let tmax := if a = 2 then 7 * s else 5 * s
    have hstep_contra : ∀ (t : Nat) (U_t : Finset (Fin n)),
        t = tmax + 1 → U ⊆ U_t → (U_t \ U).card ≤ t * (2 * a + 1) →
        inducedEdgeCount G U + (U_t \ U).card + t ≤ inducedEdgeCount G U_t → False := by
      intro t U_t ht hUU_t hdiff_le hedge_ge
      have hcard_eq : U_t.card = s + (U_t \ U).card := by
        have h1 := Finset.card_sdiff_of_subset hUU_t
        have h2 := Finset.card_le_card hUU_t
        omega
      have htmax_bound : s + (tmax + 1) * (2 * a + 1) ≤ 25 * a * s := by
        dsimp only [tmax]
        split_ifs with ha2
        · subst ha2; omega
        · have ha3 : 3 ≤ a := by omega
          nlinarith
      have hUt_le_ell : U_t.card ≤ ℓ := by
        rw [hcard_eq]
        exact le_trans (Nat.add_le_add_left (ht ▸ hdiff_le) s) (le_trans htmax_bound hUcard)
      have hsp : (3 * a) * inducedEdgeCount G U_t ≤ (3 * a + 1) * U_t.card :=
        hsparse U_t hUt_le_ell
      have hkey : (a - 1) * t ≤ (3 * a + 1) * s := by
        let S := (U_t \ U).card
        have h1 : (3 * a) * (S + t) ≤ (3 * a + 1) * (s + S) := by
          rw [← hcard_eq]
          exact le_trans (Nat.mul_le_mul_left _ (by omega : S + t ≤ inducedEdgeCount G U_t)) hsp
        have h2 : 3 * a * t ≤ (3 * a + 1) * s + S := by nlinarith
        have h3 : 3 * a * t ≤ (3 * a + 1) * s + t * (2 * a + 1) := le_trans h2 (Nat.add_le_add_left hdiff_le _)
        have h4 : (a - 1) * t + t * (2 * a + 1) = 3 * a * t := by
          have ha1 : (a - 1) + (2 * a + 1) = 3 * a := by omega
          calc (a - 1) * t + t * (2 * a + 1)
              = ((a - 1) + (2 * a + 1)) * t := by ring
            _ = 3 * a * t := by rw [ha1]
        omega
      rw [ht] at hkey
      dsimp only [tmax] at hkey
      split_ifs at hkey with ha2
      · subst ha2; omega
      · have ha3 : 3 ≤ a := by omega
        have hmul_sub : (a - 1) * (5 * s + 1) + (5 * s + 1) = a * (5 * s + 1) := by
          have ha1 : (a - 1) + 1 = a := by omega
          calc (a - 1) * (5 * s + 1) + (5 * s + 1)
              = ((a - 1) + 1) * (5 * s + 1) := by ring
            _ = a * (5 * s + 1) := by rw [ha1]
        nlinarith
    -- Strong induction on the remaining room `n - (descSet G ord U_t).card`.
    have hloop : ∀ m : Nat, ∀ (t : Nat) (Z_t U_t : Finset (Fin n)),
        n - (descSet G ord U_t).card ≤ m →
        t ≤ tmax →
        U ⊆ Z_t → Z_t ⊆ U_t →
        descSet G ord Z_t = descSet G ord U_t →
        descSet G ord U_t ⊆ closure G ord U →
        Z_t.card ≤ s + 3 * t →
        (U_t \ U).card ≤ t * (2 * a + 1) →
        inducedEdgeCount G U + (U_t \ U).card + t ≤ inducedEdgeCount G U_t →
        ∃ Z : Finset (Fin n), U ⊆ Z ∧ Z.card ≤ 25 * s ∧ closure G ord U = descSet G ord Z := by
      intro m
      induction m with
      | zero =>
          intro t Z_t U_t hm ht hUZ hZU hdescEq hsubCl hZcard _ _
          have hcardW : (descSet G ord U_t).card = n := by
            have hle : (descSet G ord U_t).card ≤ n := by
              simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (descSet G ord U_t)
            omega
          have hWuniv : descSet G ord U_t = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcardW)
          have hClEq : closure G ord U = descSet G ord Z_t := by
            rw [hdescEq, hWuniv]
            exact Finset.Subset.antisymm (Finset.subset_univ _) (hWuniv ▸ hsubCl)
          have hZ25 : Z_t.card ≤ 25 * s := by
            dsimp only [tmax] at ht
            split_ifs at ht <;> omega
          exact ⟨Z_t, hUZ, hZ25, hClEq⟩
      | succ m ih =>
          intro t Z_t U_t hm ht hUZ hZU hdescEq hsubCl hZcard hUdiff hUedge
          by_cases hWcl : IsClosed G ord (descSet G ord U_t)
          · have hUW : U ⊆ descSet G ord U_t :=
              (hUZ.trans hZU).trans (subset_descSet G ord U_t)
            have hClEq : closure G ord U = descSet G ord Z_t := by
              rw [hdescEq]
              exact Finset.Subset.antisymm (closure_minimal hUW hWcl) hsubCl
            have hZ25 : Z_t.card ≤ 25 * s := by
              dsimp only [tmax] at ht
              split_ifs at ht <;> omega
            exact ⟨Z_t, hUZ, hZ25, hClEq⟩
          · obtain ⟨Q_new, U_next, hQne, hQcard, hQdisj, hUt_next, hQ_next, hnext_sub,
                hstep_card, hstep_edge, hQ_cl⟩ :=
              claim5_6_hop_lasso_density_step (by omega) (hTU.trans (hUZ.trans hZU))
                hTdesc hpathLen hWcl
            let Z_next := Z_t ∪ Q_new
            have hUU_t : U ⊆ U_t := hUZ.trans hZU
            have hUU_next : U ⊆ U_next := hUU_t.trans hUt_next
            have hdiff_split : (U_next \ U).card = (U_t \ U).card + (U_next \ U_t).card := by
              have h1 := Finset.card_sdiff_of_subset hUU_next
              have h2 := Finset.card_sdiff_of_subset hUU_t
              have h3 := Finset.card_sdiff_of_subset hUt_next
              have hc1 := Finset.card_le_card hUU_t
              have hc2 := Finset.card_le_card hUt_next
              omega
            have hnext_diff : (U_next \ U).card ≤ (t + 1) * (2 * a + 1) := by
              rw [hdiff_split, Nat.add_mul, Nat.one_mul]
              exact Nat.add_le_add hUdiff hstep_card
            have hnext_edge : inducedEdgeCount G U + (U_next \ U).card + (t + 1) ≤
                inducedEdgeCount G U_next := by
              omega
            have ht_lt : t + 1 ≤ tmax := by
              by_contra hgt
              have ht_eq : t + 1 = tmax + 1 := by omega
              exact hstep_contra (t + 1) U_next ht_eq hUU_next hnext_diff hnext_edge
            have hdesc_next : descSet G ord Z_next = descSet G ord U_next := by
              apply Finset.Subset.antisymm
              · exact descSet_mono G ord (Finset.union_subset (hZU.trans hUt_next) hQ_next)
              · calc descSet G ord U_next
                    ⊆ descSet G ord (descSet G ord U_t ∪ Q_new) := descSet_mono G ord hnext_sub
                  _ = descSet G ord (descSet G ord U_t) ∪ descSet G ord Q_new := descSet_union _ _ _ _
                  _ = descSet G ord U_t ∪ descSet G ord Q_new := by rw [descSet_idem]
                  _ = descSet G ord Z_t ∪ descSet G ord Q_new := by rw [← hdescEq]
                  _ = descSet G ord Z_next := (descSet_union G ord Z_t Q_new).symm
            have hQ_sub_cl : Q_new ⊆ closure G ord U :=
              hQ_cl (closure G ord U) hsubCl (isClosed_closure G ord U)
            have hsubCl_next : descSet G ord U_next ⊆ closure G ord U := by
              rw [← hdesc_next, descSet_union, hdescEq]
              refine Finset.union_subset hsubCl ?_
              have h := descSet_mono G ord hQ_sub_cl
              rwa [(isClosed_closure G ord U).descSet_eq] at h
            have hstrict : (descSet G ord U_t).card < (descSet G ord U_next).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨descSet_mono G ord hUt_next, ?_⟩
              intro heq
              rcases hQne with ⟨q, hqQ⟩
              have hq_next : q ∈ descSet G ord U_next := subset_descSet G ord U_next (hQ_next hqQ)
              rw [← heq] at hq_next
              exact Finset.disjoint_left.mp hQdisj hqQ hq_next
            have hZnext_card : Z_next.card ≤ s + 3 * (t + 1) := by
              dsimp only [Z_next]
              have hcu := Finset.card_union_le Z_t Q_new
              omega
            exact ih (t + 1) Z_next U_next (by omega) ht_lt
              (hUZ.trans Finset.subset_union_left)
              (Finset.union_subset (hZU.trans hUt_next) hQ_next)
              hdesc_next hsubCl_next hZnext_card hnext_diff hnext_edge
    exact hloop n 0 U U (Nat.sub_le _ _) (Nat.zero_le _)
      (Finset.Subset.refl U) (Finset.Subset.refl U) rfl
      (descSet_subset_closure G ord U) (by simp [s]) (by simp) (by simp)

end PNP.CdRNPRSparseGraphClosureCore
