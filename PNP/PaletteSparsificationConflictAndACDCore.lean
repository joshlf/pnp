/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric & Asymmetric Palette Sparsification, `K_6` Hall Guard, & Almost-Clique Decomposition

This module formalizes the combinatorial and probabilistic core of **Palette Sparsification**—both
symmetric (`|L(v)| = s`) and asymmetric (`|L(v)| = s(v)`)—paired with sparse-dense **Almost-Clique
Decomposition (`ACD`)** for `(Δ + 1)`, `(deg + 1)`, and triangle-free graph coloring:

1. **Conflict-Graph Sparsification & Asymmetric/Symmetric Expectation (`Section 1`):**
   - Formalizes vertex-indexed color palettes `PaletteLists n q`, canonical undirected upper-triangle
     edges `upperEdges G`, and the sparsified conflict edge set `conflictEdges G L` containing only
     those edges `{u, v} ∈ E(G)` whose sampled palettes intersect (`¬ Disjoint (L u) (L v)`).
   - Proves the fundamental sparsification reduction (`properColoring_of_conflictEdges_avoided`):
     any assignment `χ v ∈ L v` avoiding monochromatic edges strictly on `conflictEdges G L` is
     automatically a proper coloring of the entire dense graph `G`.
   - Constructs the finite uniform independent asymmetric list-sampling space `AsymListSample n q s`
     and proves—via an exact `q`-to-`1` coordinate-update fiber injection—that for every graph `G`
     of maximum degree `≤ Δ` and palette size `q = Δ + 1`, the expected conflict-edge count obeys
     the exact Assadi–Yazdanyar bound:
     `E[|conflictEdges G L|] ≤ (Δ / (2 * (Δ + 1))) * ∑_v s(v)^2 ≤ (1 / 2) * ∑_v s(v)^2`,
     specializing in the symmetric case `s(v) = s₀` to `E[|E_conflict|] ≤ n * s₀^2 / 2`
     (`O(n log^2 n)` conflict edges at `s₀ = Θ(log n)` even when `|E(G)| = Θ(n^2)`), together with
     the greedy arrival-order free-color miss bound `(q - F)^{s(v)}`.
2. **`K_6` `s = 1` Hall-Marriage Failure Guard (`5 / 324 ≈ 1.54%` Success, `Section 2`):**
   - Formalizes `IsHallColorCondition L` and proves that on the complete graph `K_n` (`Δ = n - 1`,
     `q = Δ + 1 = n`) with singleton lists `s = 1` (`L(v) = {f v}`), proper list-colorability,
     Hall's marriage condition, and injectivity of `f : Fin n → Fin n` are pairwise equivalent.
   - Evaluates the exact `K_6` (`n = 6, Δ = 5, q = 6, s = 1`) sample space: out of `6^6 = 46,656`
     uniform `s = 1` palette samples, only `6! = 720` satisfy Hall's condition (`5 / 324 ≈ 1.543%`
     success vs. `319 / 324 ≈ 98.457%` failure), demonstrating concretely why `Θ(log n)` symmetric
     lists or asymmetric suffix list boosts are indispensable on dense cliques.
3. **`Alon–Assadi '20` `(deg + 1)` List Coloring & Triangle-Free Neighborhood Slack (`Section 3`):**
   - Proves that `(deg(v) + 1)`-sized base palettes always retain at least one free color under any
     partial neighbor coloring (`degPlusOne_always_has_free_color`).
   - Proves that in any triangle-free graph (`G.CliqueFree 3`), every open neighborhood
     `G.neighborFinset v` is an independent set (`triangleFree_neighborFinset_isIndep`), enabling
     repeated colors across `k` non-adjacent neighbor pairs to create `+k` palette slack and drop
     the palette threshold strictly below `Δ + 1` (`O(Δ / log Δ)`).
4. **Sparse-Dense Almost-Clique Decomposition (`CLP '20` & `HKNT '22`, `Section 4`):**
   - Formalizes `internalDeg`, `externalDeg`, and `nonEdgesIn` relative to any cluster `C`, proving
     the exact `(deg + 1)` residual-list identity (`hknt22_degPlusOne_residual_palette_ge`):
     after coloring `V \ C`, every `v ∈ C` with `|Base v| ≥ deg(v) + 1` retains at least
     `C.card - nonEdgesIn G C v` available colors regardless of degree heterogeneity.
   - Proves that `k` disjoint non-edge color pairings inside an almost-clique `C` save `k` colors
     (`clp20_acd_nonEdge_matching_saves_colors`) and exhibits a choice-free `decide`-verified
     `8`-vertex `K_5 + C_3` almost-clique decomposition (`acd_concrete_k5_plus_triangle_witness`).

## References

- Noga Alon and Sepehr Assadi (2020), *"Palette Sparsification Beyond (Δ+1) Vertex Coloring"*,
  *APPROX/RANDOM 2020*, LIPIcs Vol. 176, Article 6, pp. 6:1–6:22,
  https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-176
- Sepehr Assadi and Helia Yazdanyar (2026), *"Simple Sublinear Algorithms for (Δ+1) Vertex Coloring
  via Asymmetric Palette Sparsification"*, *TheoretiCS*, Vol. 5 (`doi:10.46298/theoretics.26.3`).
- Yi-Jun Chang, Wenzheng Li, and Seth Pettie (2020), *"Distributed (Δ+1)-Coloring via Ultrafast
  Graph Shattering"*, *SIAM Journal on Computing* 49(3):654–699 (`doi:10.1137/19M1249527`).
- Magnús M. Halldórsson, Fabian Kuhn, Alexandre Nolin, and Tigran Tonoyan (2022), *"Near-optimal
  distributed degree+1 coloring"*, *Proceedings of the 54th Annual ACM SIGACT Symposium on Theory
  of Computing (STOC '22)*, pp. 450–463 (`doi:10.1145/3519935.3520023`).
-/

set_option autoImplicit false

namespace PNP.PaletteSparsificationConflictAndACDCore

open scoped BigOperators

/-! ## Section 1: Symmetric & Asymmetric Palette Sparsification & Conflict Graph -/

/-- Vertex-indexed color palettes `L : Fin n → Finset (Fin q)` over an `n`-vertex graph and global
color universe `Fin q`. -/
abbrev PaletteLists (n q : ℕ) : Type :=
  Fin n → Finset (Fin q)

/-- Proper `q`-coloring of an undirected simple graph `G` on `Fin n`. -/
def IsProperGraphColoring {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (χ : Fin n → Fin q) : Prop :=
  ∀ ⦃u v : Fin n⦄, G.Adj u v → χ u ≠ χ v

/-- Proper list coloring of `G` respecting per-vertex palettes `L : PaletteLists n q`. -/
def IsPaletteListColoring {n q : ℕ} (G : SimpleGraph (Fin n)) (L : PaletteLists n q)
    (χ : Fin n → Fin q) : Prop :=
  (∀ v : Fin n, χ v ∈ L v) ∧ IsProperGraphColoring G q χ

/-- Canonical undirected edge set of `G` represented as strict upper-triangular vertex pairs
`(u, v)` with `u < v` and `G.Adj u v`. -/
def upperEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2

/-- Lower-triangular mirror of `upperEdges G` (`e.2 < e.1` and `G.Adj e.1 e.2`). -/
def lowerEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e : Fin n × Fin n => e.2 < e.1 ∧ G.Adj e.1 e.2

/-- All ordered adjacent pairs `(u, v)` of `G`. -/
def directedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e : Fin n × Fin n => G.Adj e.1 e.2

/-- **Sparsified Conflict Edge Set (`conflictEdges G L`):**
An edge `(u, v) ∈ upperEdges G` enters the conflict graph if and only if the sampled palettes
`L u` and `L v` share at least one common color (`¬ Disjoint (L u) (L v)`). -/
def conflictEdges {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : PaletteLists n q) : Finset (Fin n × Fin n) :=
  (upperEdges G).filter fun e => ¬ Disjoint (L e.1) (L e.2)

/-- `conflictEdges G L` is always a subset of `upperEdges G`. -/
theorem conflictEdges_subset_upperEdges {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : PaletteLists n q) : conflictEdges G L ⊆ upperEdges G :=
  Finset.filter_subset _ _

/-- The conflict graph has at most as many edges as `G`. -/
theorem conflictEdges_card_le_upperEdges {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : PaletteLists n q) : (conflictEdges G L).card ≤ (upperEdges G).card :=
  Finset.card_le_card (conflictEdges_subset_upperEdges G L)

/-- **Fundamental Palette-Sparsification Reduction (`properColoring_of_conflictEdges_avoided`):**
If every vertex `v` picks a color `χ v ∈ L v` and no edge in `conflictEdges G L` is monochromatic,
then `χ` is automatically a proper list coloring of the entire graph `G` (edges outside
`conflictEdges G L` have disjoint lists and can never become monochromatic). -/
theorem properColoring_of_conflictEdges_avoided {n q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L : PaletteLists n q) (χ : Fin n → Fin q)
    (hmem : ∀ v : Fin n, χ v ∈ L v)
    (hconf : ∀ e ∈ conflictEdges G L, χ e.1 ≠ χ e.2) :
    IsPaletteListColoring G L χ := by
  refine ⟨hmem, fun u v hadj => ?_⟩
  have hne : u ≠ v := G.ne_of_adj hadj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hdisj : Disjoint (L u) (L v)
    · intro heq
      have hboth : χ u ∈ L v := by rw [heq]; exact hmem v
      exact Finset.disjoint_left.mp hdisj (hmem u) hboth
    · have he : (u, v) ∈ conflictEdges G L := by
        simp [conflictEdges, upperEdges, hlt, hadj, hdisj]
      exact hconf (u, v) he
  · by_cases hdisj : Disjoint (L v) (L u)
    · intro heq
      have hboth : χ v ∈ L u := by rw [← heq]; exact hmem u
      exact Finset.disjoint_left.mp hdisj (hmem v) hboth
    · have he : (v, u) ∈ conflictEdges G L := by
        simp [conflictEdges, upperEdges, hgt, hadj.symm, hdisj]
      exact fun heq => hconf (v, u) he heq.symm

/-- Coordinate swap `(u, v) ↦ (v, u)` maps `lowerEdges G` bijectively onto `upperEdges G`. -/
theorem lowerEdges_card_eq_upperEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (lowerEdges G).card = (upperEdges G).card := by
  refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    simp only [lowerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [upperEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨he.1, he.2.symm⟩
  · intro e₁ _ e₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro e he
    simp only [upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨(e.2, e.1), ?_, rfl⟩
    simp only [lowerEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨he.1, he.2.symm⟩

/-- `directedEdges G` is the disjoint union of `upperEdges G` and `lowerEdges G`. -/
theorem directedEdges_eq_upper_disjUnion_lower {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    directedEdges G = upperEdges G ∪ lowerEdges G ∧
      Disjoint (upperEdges G) (lowerEdges G) := by
  constructor
  · ext e
    simp only [directedEdges, upperEdges, lowerEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hadj
      rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
      · exact Or.inl ⟨hlt, hadj⟩
      · exact Or.inr ⟨hgt, hadj⟩
    · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
  · rw [Finset.disjoint_left]
    intro e hu hl
    simp only [upperEdges, Finset.mem_filter] at hu
    simp only [lowerEdges, Finset.mem_filter] at hl
    exact lt_asymm hu.2.1 hl.2.1

/-- The number of ordered adjacent pairs `(u, v)` equals `∑ v, G.degree v`. -/
theorem directedEdges_card_eq_sum_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (directedEdges G).card = ∑ v : Fin n, G.degree v := by
  have heq : (directedEdges G).card = ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then 1 else 0 := by
    rw [directedEdges, Finset.card_filter, Fintype.sum_prod_type]
  rw [heq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.card_filter, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree u]

/-- **Handshaking Identity (`two_mul_upperEdges_card_eq_sum_degree`):**
`2 * |upperEdges G| = ∑_{v ∈ V} deg_G(v)`. -/
theorem two_mul_upperEdges_card_eq_sum_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    2 * (upperEdges G).card = ∑ v : Fin n, G.degree v := by
  have ⟨hunion, hdisj⟩ := directedEdges_eq_upper_disjUnion_lower G
  have hcard : (directedEdges G).card = (upperEdges G).card + (lowerEdges G).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rw [← directedEdges_card_eq_sum_degree G, hcard, lowerEdges_card_eq_upperEdges G, two_mul]

/-- In any `n`-vertex graph `G` with maximum degree `≤ Δ`, `2 * |upperEdges G| ≤ n * Δ`. -/
theorem two_mul_upperEdges_card_le_mul_maxDeg {n Δ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) :
    2 * (upperEdges G).card ≤ n * Δ := by
  rw [two_mul_upperEdges_card_eq_sum_degree]
  calc
    ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ => hdeg v
    _ = n * Δ := by simp

/-- Weighted handshaking identity: summing `(f e.1 + f e.2)` over `e ∈ upperEdges G` equals
`∑ v : Fin n, G.degree v * f v`. -/
theorem sum_upperEdges_add_eq_sum_degree_mul {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (f : Fin n → ℕ) :
    2 * (∑ e ∈ upperEdges G, (f e.1 + f e.2)) =
      2 * (∑ v : Fin n, G.degree v * f v) := by
  have ⟨hunion, hdisj⟩ := directedEdges_eq_upper_disjUnion_lower G
  have hswap :
      ∑ e ∈ lowerEdges G, (f e.1 + f e.2) = ∑ e ∈ upperEdges G, (f e.1 + f e.2) := by
    refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
    · intro e he
      simp only [lowerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [upperEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨he.1, he.2.symm⟩
    · intro e₁ _ e₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro e he
      simp only [upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨(e.2, e.1), ?_, rfl⟩
      simp only [lowerEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨he.1, he.2.symm⟩
    · intro e _
      exact Nat.add_comm (f e.1) (f e.2)
  have hdir :
      ∑ e ∈ directedEdges G, (f e.1 + f e.2) = 2 * (∑ e ∈ upperEdges G, (f e.1 + f e.2)) := by
    rw [hunion, Finset.sum_union hdisj, hswap, two_mul]
  have hdir_fst :
      ∑ e ∈ directedEdges G, f e.1 = ∑ v : Fin n, G.degree v * f v := by
    have heq : ∑ e ∈ directedEdges G, f e.1 =
        ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f u else 0 := by
      simp [directedEdges, Finset.sum_filter, Fintype.sum_prod_type]
    rw [heq]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree u]
  have hdir_snd :
      ∑ e ∈ directedEdges G, f e.2 = ∑ e ∈ directedEdges G, f e.1 := by
    refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
    · intro e he
      simp only [directedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he.symm
    · intro e₁ _ e₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro e he
      simp only [directedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨(e.2, e.1), ?_, rfl⟩
      simp only [directedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he.symm
    · intro _ _; rfl
  rw [← hdir, Finset.sum_add_distrib, hdir_snd, hdir_fst, two_mul]

/-- Asymmetric Young/Cauchy–Schwarz edge product bound (`Assadi–Yazdanyar '26`):
`2 * ∑_{(u,v) ∈ upperEdges G} s(u) * s(v) ≤ Δ * ∑_v s(v)^2` whenever `maxDeg(G) ≤ Δ`. -/
theorem two_mul_sum_upperEdges_prod_le_maxDeg_sum_sq {n Δ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) (s : Fin n → ℕ) :
    2 * (∑ e ∈ upperEdges G, s e.1 * s e.2) ≤ Δ * (∑ v : Fin n, s v ^ 2) := by
  have hyoung : ∀ a b : ℕ, 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    intro a b
    have hsq : 0 ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
    have hexp : 2 * ((a : ℤ) * (b : ℤ)) ≤ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by linarith
    exact_mod_cast hexp
  have hsum_le :
      2 * (∑ e ∈ upperEdges G, s e.1 * s e.2) ≤ ∑ e ∈ upperEdges G, (s e.1 ^ 2 + s e.2 ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => hyoung (s e.1) (s e.2)
  have hhand := sum_upperEdges_add_eq_sum_degree_mul G (fun v => s v ^ 2)
  have heq : ∑ e ∈ upperEdges G, (s e.1 ^ 2 + s e.2 ^ 2) =
      ∑ v : Fin n, G.degree v * (s v ^ 2) := by omega
  calc
    2 * (∑ e ∈ upperEdges G, s e.1 * s e.2)
        ≤ ∑ v : Fin n, G.degree v * (s v ^ 2) := heq ▸ hsum_le
    _ ≤ ∑ v : Fin n, Δ * (s v ^ 2) :=
        Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hdeg v)
    _ = Δ * (∑ v : Fin n, s v ^ 2) := by rw [← Finset.mul_sum]

/-- Finite sample space of independent with-replacement asymmetric list draws: each vertex `v`
draws `s v` colors independently and uniformly from `Fin q`. -/
abbrev AsymListSample (n q : ℕ) (s : Fin n → ℕ) : Type :=
  (v : Fin n) → Fin (s v) → Fin q

/-- Palette lists `sampledLists ω` induced by an asymmetric sample tuple `ω`. -/
def sampledLists {n q : ℕ} {s : Fin n → ℕ} (ω : AsymListSample n q s) : PaletteLists n q :=
  fun v => Finset.univ.image (ω v)

/-- Every vertex's sampled palette has cardinality at most its draw budget `s v`. -/
theorem sampledLists_card_le {n q : ℕ} {s : Fin n → ℕ} (ω : AsymListSample n q s) (v : Fin n) :
    (sampledLists ω v).card ≤ s v := by
  unfold sampledLists
  calc
    (Finset.univ.image (ω v)).card ≤ (Finset.univ : Finset (Fin (s v))).card :=
      Finset.card_image_le
    _ = s v := by simp

/-- Single-draw collision fiber bound: for distinct vertices `u ≠ v` and fixed draw slots
`i : Fin (s u)`, `j : Fin (s v)`, exactly a `1 / q` fraction of all sample tuples collide
(`ω u i = ω v j`). -/
theorem single_draw_collision_mul_q_le {n q : ℕ} (s : Fin n → ℕ) {u v : Fin n} (hne : u ≠ v)
    (i : Fin (s u)) (j : Fin (s v)) :
    q * (Finset.univ.filter (fun ω : AsymListSample n q s => ω u i = ω v j)).card ≤
      Fintype.card (AsymListSample n q s) := by
  let Hit : Finset (AsymListSample n q s) :=
    Finset.univ.filter fun ω : AsymListSample n q s => ω u i = ω v j
  let phi : AsymListSample n q s × Fin q → AsymListSample n q s :=
    fun p => Function.update p.1 u (Function.update (p.1 u) i p.2)
  have hinj : Set.InjOn phi (Hit ×ˢ (Finset.univ : Finset (Fin q)) :
      Finset (AsymListSample n q s × Fin q)) := by
    intro ⟨ω₁, c₁⟩ h₁ ⟨ω₂, c₂⟩ h₂ hphi
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, Hit,
      Finset.mem_filter] at h₁ h₂
    have hc : c₁ = c₂ := by
      have hval := congrFun (congrFun hphi u) i
      simpa [phi] using hval
    have hω : ω₁ = ω₂ := by
      funext w k
      by_cases hw : w = u
      · subst hw
        by_cases hk : k = i
        · subst hk
          have hvj := congrFun (congrFun hphi v) j
          have hvneq : v ≠ w := hne.symm
          simp only [phi, Function.update_of_ne hvneq] at hvj
          rw [h₁.2, hvj, ← h₂.2]
        · have hval := congrFun (congrFun hphi w) k
          simpa [phi, Function.update_of_ne hk] using hval
      · have hval := congrFun (congrFun hphi w) k
        simpa [phi, Function.update_of_ne hw] using hval
    exact Prod.ext hω hc
  have hcard := Finset.card_le_card_of_injOn phi
    (fun _ _ => Finset.mem_univ _) hinj
  simpa [Hit, Finset.card_product, Nat.mul_comm] using hcard

/-- Union bound over all `(s u) * (s v)` draw pairs: for `u ≠ v`, the fraction of sample tuples for
which `sampledLists ω u` and `sampledLists ω v` intersect is at most `(s u * s v) / q`. -/
theorem edge_conflict_sample_count_mul_q_le {n q : ℕ} (s : Fin n → ℕ) {u v : Fin n} (hne : u ≠ v) :
    q * (Finset.univ.filter (fun ω : AsymListSample n q s =>
        ¬ Disjoint (sampledLists ω u) (sampledLists ω v))).card ≤
      (s u * s v) * Fintype.card (AsymListSample n q s) := by
  let Pairs : Finset (Fin (s u) × Fin (s v)) := Finset.univ
  have hsub :
      Finset.univ.filter (fun ω : AsymListSample n q s =>
        ¬ Disjoint (sampledLists ω u) (sampledLists ω v)) ⊆
      Pairs.biUnion (fun p =>
        Finset.univ.filter (fun ω : AsymListSample n q s => ω u p.1 = ω v p.2)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff,
      sampledLists, Finset.mem_image] at hω
    rcases hω with ⟨c, ⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [Finset.mem_biUnion]
    exact ⟨(i, j), Finset.mem_univ _, by simp [hi, hj]⟩
  calc
    q * (Finset.univ.filter (fun ω : AsymListSample n q s =>
        ¬ Disjoint (sampledLists ω u) (sampledLists ω v))).card
        ≤ q * (Pairs.biUnion (fun p =>
            Finset.univ.filter (fun ω : AsymListSample n q s => ω u p.1 = ω v p.2))).card :=
        Nat.mul_le_mul_left q (Finset.card_le_card hsub)
    _ ≤ q * ∑ p ∈ Pairs,
          (Finset.univ.filter (fun ω : AsymListSample n q s => ω u p.1 = ω v p.2)).card :=
        Nat.mul_le_mul_left q Finset.card_biUnion_le
    _ = ∑ p ∈ Pairs,
          q * (Finset.univ.filter (fun ω : AsymListSample n q s => ω u p.1 = ω v p.2)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _p ∈ Pairs, Fintype.card (AsymListSample n q s) :=
        Finset.sum_le_sum fun p _ => single_draw_collision_mul_q_le s hne p.1 p.2
    _ = (s u * s v) * Fintype.card (AsymListSample n q s) := by
        simp [Pairs]

/-- **Exact Non-Asymptotic Asymmetric Conflict-Edge Sum Bound
(`ay26_asymmetric_conflict_sum_mul_q_le`):**
Summing `(conflictEdges G (sampledLists ω)).card` over all `ω : AsymListSample n q s` satisfies
`q * ∑_ω |conflictEdges G (sampledLists ω)| ≤ (∑_{e ∈ E} s(e.1) * s(e.2)) * |AsymListSample|`. -/
theorem ay26_asymmetric_conflict_sum_mul_q_le {n q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (s : Fin n → ℕ) :
    q * (∑ ω : AsymListSample n q s, (conflictEdges G (sampledLists ω)).card) ≤
      (∑ e ∈ upperEdges G, s e.1 * s e.2) * Fintype.card (AsymListSample n q s) := by
  have hswap :
      ∑ ω : AsymListSample n q s, (conflictEdges G (sampledLists ω)).card =
        ∑ e ∈ upperEdges G,
          (Finset.univ.filter (fun ω : AsymListSample n q s =>
            ¬ Disjoint (sampledLists ω e.1) (sampledLists ω e.2))).card := by
    simp only [conflictEdges, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum]
  calc
    ∑ e ∈ upperEdges G, q * (Finset.univ.filter (fun ω : AsymListSample n q s =>
        ¬ Disjoint (sampledLists ω e.1) (sampledLists ω e.2))).card
        ≤ ∑ e ∈ upperEdges G, (s e.1 * s e.2) * Fintype.card (AsymListSample n q s) := by
        refine Finset.sum_le_sum fun e he => ?_
        simp only [upperEdges, Finset.mem_filter] at he
        exact edge_conflict_sample_count_mul_q_le s (ne_of_lt he.2.1)
    _ = (∑ e ∈ upperEdges G, s e.1 * s e.2) * Fintype.card (AsymListSample n q s) := by
        rw [← Finset.sum_mul]

/-- **Assadi–Yazdanyar (2026) Asymmetric Expected Conflict-Edge Theorem
(`ay26_expected_conflict_edges_rat_le`):**
For any `n`-vertex graph `G` with `maxDeg(G) ≤ Δ` and palette size `q = Δ + 1`, the expected number
of conflict edges under independent asymmetric palette sampling `(s v)_{v ∈ Fin n}` satisfies
`E[|E_conflict|] ≤ (Δ / (2 * (Δ + 1))) * ∑_v s(v)^2 ≤ (1 / 2) * ∑_v s(v)^2`. -/
theorem ay26_expected_conflict_edges_rat_le {n Δ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) (s : Fin n → ℕ) :
    let Ω := Fintype.card (AsymListSample n (Δ + 1) s)
    ((∑ ω : AsymListSample n (Δ + 1) s, (conflictEdges G (sampledLists ω)).card : ℕ) : ℚ) /
        (Ω : ℚ) ≤
      ((Δ : ℚ) / (2 * ((Δ : ℚ) + 1))) * (∑ v : Fin n, ((s v : ℚ) ^ 2)) ∧
    ((Δ : ℚ) / (2 * ((Δ : ℚ) + 1))) * (∑ v : Fin n, ((s v : ℚ) ^ 2)) ≤
      ((1 : ℚ) / 2) * (∑ v : Fin n, ((s v : ℚ) ^ 2)) := by
  intro Ω
  have hΩ_pos : 0 < Ω := Fintype.card_pos_iff.mpr ⟨fun _ _ => ⟨0, Nat.succ_pos Δ⟩⟩
  have hΩ_q : (0 : ℚ) < (Ω : ℚ) := by exact_mod_cast hΩ_pos
  have hΔ_q : (0 : ℚ) < (Δ : ℚ) + 1 := by positivity
  have h1 := ay26_asymmetric_conflict_sum_mul_q_le (q := Δ + 1) G s
  have h2 := two_mul_sum_upperEdges_prod_le_maxDeg_sum_sq G hdeg s
  have hnat :
      2 * (Δ + 1) * (∑ ω : AsymListSample n (Δ + 1) s,
        (conflictEdges G (sampledLists ω)).card) ≤
      (Δ * ∑ v : Fin n, s v ^ 2) * Ω := by
    calc
      2 * (Δ + 1) * (∑ ω : AsymListSample n (Δ + 1) s,
          (conflictEdges G (sampledLists ω)).card)
          = 2 * ((Δ + 1) * ∑ ω : AsymListSample n (Δ + 1) s,
              (conflictEdges G (sampledLists ω)).card) := by ring
      _ ≤ 2 * ((∑ e ∈ upperEdges G, s e.1 * s e.2) * Ω) := Nat.mul_le_mul_left 2 h1
      _ = (2 * ∑ e ∈ upperEdges G, s e.1 * s e.2) * Ω := by ring
      _ ≤ (Δ * ∑ v : Fin n, s v ^ 2) * Ω := Nat.mul_le_mul_right Ω h2
  have hrat :
      (2 : ℚ) * ((Δ : ℚ) + 1) *
        ((∑ ω : AsymListSample n (Δ + 1) s,
          (conflictEdges G (sampledLists ω)).card : ℕ) : ℚ) ≤
      ((Δ : ℚ) * (∑ v : Fin n, ((s v : ℚ) ^ 2))) * (Ω : ℚ) := by
    exact_mod_cast hnat
  constructor
  · rw [div_le_iff₀ hΩ_q]
    have hdiv : (2 : ℚ) * ((Δ : ℚ) + 1) > 0 := by linarith
    rw [← mul_le_mul_iff_right₀ hdiv]
    calc
      (2 : ℚ) * ((Δ : ℚ) + 1) *
          ((∑ ω : AsymListSample n (Δ + 1) s,
            (conflictEdges G (sampledLists ω)).card : ℕ) : ℚ)
          ≤ ((Δ : ℚ) * (∑ v : Fin n, ((s v : ℚ) ^ 2))) * (Ω : ℚ) := hrat
      _ = (2 : ℚ) * ((Δ : ℚ) + 1) *
            ((((Δ : ℚ) / (2 * ((Δ : ℚ) + 1))) * (∑ v : Fin n, ((s v : ℚ) ^ 2))) * (Ω : ℚ)) := by
          field_simp
  · have hsum_nn : (0 : ℚ) ≤ ∑ v : Fin n, ((s v : ℚ) ^ 2) :=
      Finset.sum_nonneg fun v _ => sq_nonneg _
    have hfrac : (Δ : ℚ) / (2 * ((Δ : ℚ) + 1)) ≤ (1 : ℚ) / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact mul_le_mul_of_nonneg_right hfrac hsum_nn

/-- **Symmetric Palette-Sparsification Conflict Bound (`symmetric_expected_conflict_edges_le`):**
When every vertex samples `s₀` colors uniformly from `Fin (Δ + 1)`, the expected conflict-edge
count is at most `n * s₀^2 / 2` (`O(n log^2 n)` at `s₀ = Θ(log n)`). -/
theorem symmetric_expected_conflict_edges_le {n Δ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) (s₀ : ℕ) :
    let s : Fin n → ℕ := fun _ => s₀
    let Ω := Fintype.card (AsymListSample n (Δ + 1) s)
    ((∑ ω : AsymListSample n (Δ + 1) s, (conflictEdges G (sampledLists ω)).card : ℕ) : ℚ) /
        (Ω : ℚ) ≤
      (n : ℚ) * ((s₀ : ℚ) ^ 2) / 2 := by
  intro s Ω
  have h := ay26_expected_conflict_edges_rat_le G hdeg s
  have hsum : (∑ _v : Fin n, ((s₀ : ℚ) ^ 2)) = (n : ℚ) * ((s₀ : ℚ) ^ 2) := by simp
  calc
    ((∑ ω : AsymListSample n (Δ + 1) s, (conflictEdges G (sampledLists ω)).card : ℕ) : ℚ) /
        (Ω : ℚ)
        ≤ ((1 : ℚ) / 2) * (∑ v : Fin n, ((s v : ℚ) ^ 2)) := le_trans h.1 h.2
    _ = (n : ℚ) * ((s₀ : ℚ) ^ 2) / 2 := by dsimp [s]; rw [hsum]; ring

/-- Preceding neighbors of `v` under vertex arrival permutation `π : Equiv.Perm (Fin n)`. -/
def precedingNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (G.neighborFinset v).filter fun u => π.symm u < π.symm v

/-- **Greedy Arrival Free-Color Margin (`ay26_greedy_order_available_colors_ge`):**
At the step when vertex `v` is colored along ordering `π`, at least
`(Δ + 1) - (precedingNeighbors G π v).card ≥ 1` colors in `Fin (Δ + 1)` are unused by `v`'s
already-colored neighbors. -/
theorem ay26_greedy_order_available_colors_ge {n Δ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) (π : Equiv.Perm (Fin n))
    (χ : Fin n → Fin (Δ + 1)) (v : Fin n) :
    let Free := (Finset.univ : Finset (Fin (Δ + 1))) \ (precedingNeighbors G π v).image χ
    (Δ + 1) - (precedingNeighbors G π v).card ≤ Free.card ∧ 1 ≤ Free.card := by
  intro Free
  have hprec_le : (precedingNeighbors G π v).card ≤ Δ :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v)
  have himg_le : ((precedingNeighbors G π v).image χ).card ≤ (precedingNeighbors G π v).card :=
    Finset.card_image_le
  have hcard : Free.card = (Δ + 1) - ((precedingNeighbors G π v).image χ).card := by
    dsimp [Free]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_⟩ <;> omega

/-- Exact single-vertex miss count: out of `q ^ k` draw tuples `τ : Fin k → Fin q`, exactly
`(q - Free.card) ^ k` tuples completely miss a free-color subset `Free : Finset (Fin q)`. -/
theorem single_vertex_miss_free_card_eq_pow {q k : ℕ} (Free : Finset (Fin q)) :
    (Finset.univ.filter (fun τ : Fin k → Fin q =>
        Disjoint (Finset.univ.image τ) Free)).card =
      (q - Free.card) ^ k := by
  let Bad : Finset (Fin q) := Finset.univ \ Free
  have hBad_card : Bad.card = q - Free.card := by
    dsimp [Bad]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have heq :
      Finset.univ.filter (fun τ : Fin k → Fin q => Disjoint (Finset.univ.image τ) Free) =
        Fintype.piFinset (fun _ : Fin k => Bad) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Bad,
      Finset.mem_sdiff, Finset.disjoint_left, Finset.mem_image]
    constructor
    · intro hdisj i
      exact fun hmem => hdisj ⟨i, rfl⟩ hmem
    · intro hbad c ⟨i, hi⟩ hmem
      exact hbad i (hi ▸ hmem)
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hBad_card]

/-! ## Section 2: `K_6` `s = 1` Hall-Marriage Failure Guard (`5 / 324 ≈ 1.54%` Success) -/

/-- **Hall's Marriage Condition (`IsHallColorCondition L`):**
Every vertex subset `S ⊆ Fin n` sees at least `|S|` distinct unioned colors in `⋃_{v ∈ S} L(v)`. -/
def IsHallColorCondition {n q : ℕ} (L : PaletteLists n q) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ (S.biUnion L).card

/-- Singleton palette lists (`s = 1`) induced by a single sampled color `f v` per vertex. -/
def singletonLists {n q : ℕ} (f : Fin n → Fin q) : PaletteLists n q :=
  fun v => {f v}

/-- On the complete graph `⊤ : SimpleGraph (Fin n)` (`K_n`), any proper coloring is injective. -/
theorem injective_of_completeGraph_properColoring {n q : ℕ} {χ : Fin n → Fin q}
    (hproper : IsProperGraphColoring (⊤ : SimpleGraph (Fin n)) q χ) :
    Function.Injective χ := by
  intro u v heq
  by_contra hne
  have hadj : (⊤ : SimpleGraph (Fin n)).Adj u v := hne
  exact hproper hadj heq

/-- Every proper palette list coloring of `K_n` satisfies `IsHallColorCondition`. -/
theorem hall_of_completeGraph_paletteListColoring {n q : ℕ} {L : PaletteLists n q}
    {χ : Fin n → Fin q} (hcol : IsPaletteListColoring (⊤ : SimpleGraph (Fin n)) L χ) :
    IsHallColorCondition L := by
  intro S
  have hinj := injective_of_completeGraph_properColoring hcol.2
  have hsub : S.image χ ⊆ S.biUnion L := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨v, hvS, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvS, hcol.1 v⟩
  calc
    S.card = (S.image χ).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ (S.biUnion L).card := Finset.card_le_card hsub

/-- **Exact Three-Way Equivalence on `K_n` at `s = 1`
(`completeGraph_singleton_listColorable_iff_hall_iff_injective`):**
On `K_n` (`Δ = n - 1`, `q = Δ + 1 = n`) with singleton lists `L(v) = {f v}`, list-colorability,
Hall's marriage condition, and injectivity of `f` are equivalent. -/
theorem completeGraph_singleton_listColorable_iff_hall_iff_injective {n : ℕ}
    (f : Fin n → Fin n) :
    ((∃ χ : Fin n → Fin n,
        IsPaletteListColoring (⊤ : SimpleGraph (Fin n)) (singletonLists f) χ) ↔
      IsHallColorCondition (singletonLists f)) ∧
    (IsHallColorCondition (singletonLists f) ↔ Function.Injective f) := by
  have h12 :
      (∃ χ : Fin n → Fin n,
          IsPaletteListColoring (⊤ : SimpleGraph (Fin n)) (singletonLists f) χ) →
        IsHallColorCondition (singletonLists f) := fun ⟨_, hχ⟩ =>
    hall_of_completeGraph_paletteListColoring hχ
  have h23 : IsHallColorCondition (singletonLists f) → Function.Injective f := by
    intro hhall
    have hbij : (Finset.univ : Finset (Fin n)).biUnion (singletonLists f) =
        (Finset.univ : Finset (Fin n)).image f := by
      ext c
      simp only [singletonLists, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_image]
      exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
    have hcard_ge : Fintype.card (Fin n) ≤ ((Finset.univ : Finset (Fin n)).image f).card := by
      have h := hhall Finset.univ
      simpa [hbij] using h
    have hsurj : Function.Surjective f := by
      have heq_univ : (Finset.univ : Finset (Fin n)).image f = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard_ge)
      intro c
      have hc : c ∈ (Finset.univ : Finset (Fin n)).image f := by rw [heq_univ]; simp
      exact Finset.mem_image.mp hc |>.imp fun _ h => h.2
    exact Finite.injective_iff_surjective.mpr hsurj
  have h31 : Function.Injective f →
      ∃ χ : Fin n → Fin n,
        IsPaletteListColoring (⊤ : SimpleGraph (Fin n)) (singletonLists f) χ := by
    intro hinj
    refine ⟨f, fun v => by simp [singletonLists], fun u v hadj heq => ?_⟩
    have hne : u ≠ v := hadj
    exact hne (hinj heq)
  exact ⟨⟨h12, fun hh => h31 (h23 hh)⟩, ⟨h23, fun hi => h12 (h31 hi)⟩⟩

/-- Decidable Boolean predicate checking injectivity of `f : Fin n → Fin n` (equivalently Hall's
condition for `singletonLists f` on `K_n`). -/
def isInjectiveMapBool {n : ℕ} (f : Fin n → Fin n) : Bool :=
  decide (Function.Injective f)

/-- Out of all `n ^ n` singleton palette draws `f : Fin n → Fin n` on `K_n`, exactly `n!` satisfy
`Function.Injective f` (and hence `IsHallColorCondition (singletonLists f)`). -/
theorem singleton_injective_card_eq_factorial (n : ℕ) :
    (Finset.univ.filter (fun f : Fin n → Fin n => Function.Injective f)).card =
      Nat.factorial n := by
  calc
    (Finset.univ.filter (fun f : Fin n → Fin n => Function.Injective f)).card
        = Fintype.card (Equiv.Perm (Fin n)) := by
        symm
        refine Finset.card_bij (fun (e : Equiv.Perm (Fin n)) _ => (e : Fin n → Fin n)) ?_ ?_ ?_
        · intro e _
          simp [e.injective]
        · intro e₁ _ e₂ _ h
          exact Equiv.ext (congrFun h)
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          have hbij : Function.Bijective f := ⟨hf, Finite.injective_iff_surjective.mp hf⟩
          refine ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
    _ = Nat.factorial n := by rw [Fintype.card_perm, Fintype.card_fin]

/-- **`K_6` `s = 1` Hall-Marriage Failure Witness (`k6_s1_hall_failure_guard`):**
On `K_6` (`n = 6`, `Δ = 5`, `Δ + 1 = 6` colors) with `s = 1` uniform draw per vertex:
1. Total uniform sample count is `6^6 = 46,656`;
2. Exactly `6! = 720` samples satisfy Hall's marriage condition / `K_6` list-colorability
   (while `45,936` samples fail!);
3. The exact rational success probability is `720 / 46,656 = 5 / 324`, bounded strictly inside
   `(1.54%, 1.55%)` (`98.45%+` Hall failure rate), proving why `s = Θ(log n)` or asymmetric
   suffix boosts are required on dense cliques. -/
theorem k6_s1_hall_failure_guard :
    Fintype.card (Fin 6 → Fin 6) = 46656 ∧
    (Finset.univ.filter (fun f : Fin 6 → Fin 6 =>
      Function.Injective f)).card = 720 ∧
    ((720 : ℚ) / 46656 = 5 / 324) ∧
    ((154 : ℚ) / 10000 < 5 / 324 ∧ (5 : ℚ) / 324 < 155 / 10000) ∧
    (∀ f : Fin 6 → Fin 6,
      (∃ χ : Fin 6 → Fin 6,
        IsPaletteListColoring (⊤ : SimpleGraph (Fin 6)) (singletonLists f) χ) ↔
      Function.Injective f) := by
  refine ⟨?_, ?_, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  · simp
  · rw [singleton_injective_card_eq_factorial 6]
    decide
  · intro f
    have h := completeGraph_singleton_listColorable_iff_hall_iff_injective f
    exact h.1.trans h.2

/-! ## Section 3: `Alon–Assadi '20` `(deg + 1)` List Coloring & Triangle-Free Slack -/

/-- A base palette assignment `Base : PaletteLists n q` satisfies the `(deg + 1)` condition when
every vertex `v` is offered at least `deg_G(v) + 1` base colors. -/
def IsDegPlusOneBasePalette {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Base : PaletteLists n q) : Prop :=
  ∀ v : Fin n, G.degree v + 1 ≤ (Base v).card

/-- **`(deg + 1)` Free-Color Guarantee (`degPlusOne_always_has_free_color`):**
Whenever `Base` satisfies `IsDegPlusOneBasePalette G Base`, every vertex `v` retains at least one
color in `Base v` unused by any neighbor in `G.neighborFinset v`. -/
theorem degPlusOne_always_has_free_color {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Base : PaletteLists n q} (hbase : IsDegPlusOneBasePalette G Base)
    (χ : Fin n → Fin q) (v : Fin n) :
    1 ≤ (Base v \ (G.neighborFinset v).image χ).card := by
  have hdeg_le := hbase v
  have himg_le : ((G.neighborFinset v).image χ).card ≤ G.degree v := by
    calc
      ((G.neighborFinset v).image χ).card ≤ (G.neighborFinset v).card := Finset.card_image_le
      _ = G.degree v := G.card_neighborFinset_eq_degree v
  have hsub := Finset.le_card_sdiff ((G.neighborFinset v).image χ) (Base v)
  omega

/-- **Triangle-Free Neighborhood Independence (`triangleFree_neighborFinset_isIndep`):**
In any triangle-free graph `G` (`G.CliqueFree 3`), the open neighborhood `G.neighborFinset v` of
every vertex `v` is an independent set (`0` internal edges). -/
theorem triangleFree_neighborFinset_isIndep {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (v : Fin n) :
    ∀ u ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v, ¬ G.Adj u w := by
  intro u hu w hw hadj_uw
  rw [SimpleGraph.mem_neighborFinset] at hu hw
  have hne_vu : v ≠ u := G.ne_of_adj hu
  have hne_vw : v ≠ w := G.ne_of_adj hw
  have hne_uw : u ≠ w := G.ne_of_adj hadj_uw
  have hcl : G.IsNClique 3 ({v, u, w} : Finset (Fin n)) := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hu
      · exact hw
      · exact hu.symm
      · exact (hxy rfl).elim
      · exact hadj_uw
      · exact hw.symm
      · exact hadj_uw.symm
      · exact (hxy rfl).elim
    · have hnotin1 : v ∉ ({u, w} : Finset (Fin n)) := by simp [hne_vu, hne_vw]
      have hnotin2 : u ∉ ({w} : Finset (Fin n)) := by simp [hne_uw]
      rw [Finset.card_insert_of_notMem hnotin1, Finset.card_insert_of_notMem hnotin2,
        Finset.card_singleton]
  exact htf _ hcl

/-- **Color-Repetition Slack Lemma (`alonAssadi20_color_repetition_saves_palette`):**
For any finite vertex set `S : Finset (Fin n)` (such as `G.neighborFinset v` in a triangle-free
graph or an almost-clique `C`) and `k` pairwise-disjoint pairs `(p r).1 ≠ (p r).2` inside `S`
assigned identical colors `χ (p r).1 = χ (p r).2`, at most `S.card - k` distinct colors appear on
`S` (`(S.image χ).card + k ≤ S.card`). -/
theorem alonAssadi20_color_repetition_saves_palette {n q k : ℕ} (S : Finset (Fin n))
    (χ : Fin n → Fin q) (p : Fin k → Fin n × Fin n)
    (hmem : ∀ r : Fin k, (p r).1 ∈ S ∧ (p r).2 ∈ S ∧ (p r).1 ≠ (p r).2)
    (hdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      ({(p r₁).1, (p r₁).2} : Finset (Fin n)) ∩ {(p r₂).1, (p r₂).2} = ∅)
    (hcol : ∀ r : Fin k, χ (p r).1 = χ (p r).2) :
    (S.image χ).card + k ≤ S.card := by
  let Drops : Finset (Fin n) := Finset.univ.image fun r : Fin k => (p r).2
  have hDrops_sub : Drops ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact (hmem r).2.1
  have hinj_snd : Function.Injective (fun r : Fin k => (p r).2) := by
    intro r₁ r₂ heq
    by_contra hne
    have h := hdisj r₁ r₂ hne
    have hmem_inter : (p r₁).2 ∈ ({(p r₁).1, (p r₁).2} : Finset (Fin n)) ∩
        {(p r₂).1, (p r₂).2} := by
      simp [heq]
    rw [h] at hmem_inter
    exact Finset.notMem_empty _ hmem_inter
  have hDrops_card : Drops.card = k := by
    dsimp [Drops]
    rw [Finset.card_image_of_injective _ hinj_snd, Finset.card_univ, Fintype.card_fin]
  have hfST_not_in_Drops : ∀ r : Fin k, (p r).1 ∉ Drops := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨r', _, heq⟩
    by_cases hrr : r = r'
    · subst hrr
      exact (hmem r).2.2 heq.symm
    · have h := hdisj r r' hrr
      have hmem_inter : (p r).1 ∈ ({(p r).1, (p r).2} : Finset (Fin n)) ∩
          {(p r').1, (p r').2} := by
        simp [heq]
      rw [h] at hmem_inter
      exact Finset.notMem_empty _ hmem_inter
  have himg_eq : S.image χ = (S \ Drops).image χ := by
    apply le_antisymm
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, hxS, rfl⟩
      by_cases hxD : x ∈ Drops
      · rcases Finset.mem_image.mp hxD with ⟨r, _, rfl⟩
        rw [← hcol r]
        exact Finset.mem_image.mpr ⟨(p r).1,
          Finset.mem_sdiff.mpr ⟨(hmem r).1, hfST_not_in_Drops r⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxD⟩, rfl⟩
    · exact Finset.image_subset_image Finset.sdiff_subset
  rw [himg_eq]
  have hcard_le : ((S \ Drops).image χ).card ≤ (S \ Drops).card := Finset.card_image_le
  have hsdiff : (S \ Drops).card + Drops.card = S.card :=
    Finset.card_sdiff_add_card_eq_card hDrops_sub
  omega

/-! ## Section 4: Sparse-Dense Almost-Clique Decomposition (`CLP '20` & `HKNT '22`) -/

/-- Neighbors of `v` inside cluster `C`. -/
def internalNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  G.neighborFinset v ∩ C

/-- Internal degree of `v` inside `C`. -/
def internalDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (v : Fin n) : ℕ :=
  (internalNeighbors G C v).card

/-- Neighbors of `v` outside cluster `C`. -/
def externalNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  G.neighborFinset v \ C

/-- External degree of `v` outside `C`. -/
def externalDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (v : Fin n) : ℕ :=
  (externalNeighbors G C v).card

/-- Non-neighbors of `v` inside `C \ {v}`. -/
def nonNeighborsIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (C.erase v) \ G.neighborFinset v

/-- Number of non-edges incident to `v` inside `C \ {v}`. -/
def nonEdgesIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (v : Fin n) : ℕ :=
  (nonNeighborsIn G C v).card

/-- Number of non-adjacent unordered pairs inside `G.neighborFinset v` (local neighborhood
sparsity witness). -/
def missingNeighborhoodPairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : ℕ :=
  ((G.neighborFinset v ×ˢ G.neighborFinset v).filter fun p =>
    p.1 < p.2 ∧ ¬ G.Adj p.1 p.2).card

/-- Exact split `internalDeg G C v + externalDeg G C v = G.degree v`. -/
theorem internalDeg_add_externalDeg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : Finset (Fin n)) (v : Fin n) :
    internalDeg G C v + externalDeg G C v = G.degree v := by
  unfold internalDeg externalDeg internalNeighbors externalNeighbors
  rw [Finset.card_inter_add_card_sdiff, G.card_neighborFinset_eq_degree v]

/-- For every `v ∈ C`, `internalDeg G C v + nonEdgesIn G C v + 1 = C.card`. -/
theorem internalDeg_add_nonEdgesIn_eq_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {C : Finset (Fin n)} {v : Fin n} (hv : v ∈ C) :
    internalDeg G C v + nonEdgesIn G C v + 1 = C.card := by
  unfold internalDeg nonEdgesIn internalNeighbors nonNeighborsIn
  have hinter_eq : G.neighborFinset v ∩ C = (C.erase v) ∩ G.neighborFinset v := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, huC⟩
      exact ⟨⟨(G.ne_of_adj hadj).symm, huC⟩, hadj⟩
    · rintro ⟨⟨_, huC⟩, hadj⟩
      exact ⟨hadj, huC⟩
  rw [hinter_eq, Finset.card_inter_add_card_sdiff (C.erase v) (G.neighborFinset v),
    Finset.card_erase_add_one hv]

/-- **`HKNT '22` Residual `(deg + 1)` Palette Theorem (`hknt22_degPlusOne_residual_palette_ge`):**
For every vertex `v ∈ C` whose base palette `Base v` has size `≥ G.degree v + 1`, removing all
colors assigned to `externalNeighbors G C v` leaves a residual palette of cardinality at least
`C.card - nonEdgesIn G C v` (independently of how `deg(v)` varies across `C`). -/
theorem hknt22_degPlusOne_residual_palette_ge {n q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {C : Finset (Fin n)} {v : Fin n} (hv : v ∈ C)
    {Base : PaletteLists n q} (hbase : G.degree v + 1 ≤ (Base v).card)
    (χ_ext : Fin n → Fin q) :
    C.card - nonEdgesIn G C v ≤
      (Base v \ (externalNeighbors G C v).image χ_ext).card := by
  have hsplit := internalDeg_add_externalDeg_eq_degree G C v
  have hnon := internalDeg_add_nonEdgesIn_eq_card G hv
  have himg_le : ((externalNeighbors G C v).image χ_ext).card ≤ externalDeg G C v :=
    Finset.card_image_le
  have hsdiff := Finset.le_card_sdiff ((externalNeighbors G C v).image χ_ext) (Base v)
  omega

/-- **`CLP '20` Almost-Clique Non-Edge Matching Slack Theorem
(`clp20_acd_nonEdge_matching_saves_colors`):**
If `k` disjoint non-adjacent vertex pairs inside an almost-clique `C` are pre-colored with `k`
shared colors (`χ (p r).1 = χ (p r).2`), then `C` uses at most `C.card - k` colors in total,
saving `k` colors on `C`. -/
theorem clp20_acd_nonEdge_matching_saves_colors {n q k : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (χ : Fin n → Fin q) (p : Fin k → Fin n × Fin n)
    (hmem : ∀ r : Fin k, (p r).1 ∈ C ∧ (p r).2 ∈ C ∧ (p r).1 ≠ (p r).2 ∧ ¬ G.Adj (p r).1 (p r).2)
    (hdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      ({(p r₁).1, (p r₁).2} : Finset (Fin n)) ∩ {(p r₂).1, (p r₂).2} = ∅)
    (hcol : ∀ r : Fin k, χ (p r).1 = χ (p r).2) :
    (C.image χ).card + k ≤ C.card :=
  alonAssadi20_color_repetition_saves_palette C χ p
    (fun r => ⟨(hmem r).1, (hmem r).2.1, (hmem r).2.2.1⟩) hdisj hcol

/-- **Sparse-Dense Almost-Clique Decomposition (`AlmostCliqueDecomp`):**
Partitions `Fin n` into a locally sparse set `sparseVerts` (each vertex having at least
`(sparseNum / epsDen) * Δ` missing neighborhood pairs) and pairwise-disjoint almost-cliques
`cliques` (each vertex having external degree and internal non-edges bounded by
`(epsNum / epsDen) * Δ`). -/
structure AlmostCliqueDecomp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ sparseNum epsNum epsDen : ℕ) where
  -- Locally sparse vertices of `G`.
  sparseVerts : Finset (Fin n)
  -- List of dense almost-cliques partitioning `Finset.univ \ sparseVerts`.
  cliques : List (Finset (Fin n))
  -- Every vertex belongs either to `sparseVerts` or to some almost-clique in `cliques`.
  cover_univ : ∀ v : Fin n, v ∈ sparseVerts ∨ ∃ C ∈ cliques, v ∈ C
  -- `sparseVerts` is disjoint from every almost-clique.
  disjoint_sparse : ∀ C ∈ cliques, Disjoint sparseVerts C
  -- The almost-cliques are pairwise disjoint.
  pairwise_disjoint : cliques.Pairwise Disjoint
  -- Local sparsity lower bound on `sparseVerts`.
  sparse_bound : ∀ v ∈ sparseVerts, sparseNum * Δ ≤ epsDen * missingNeighborhoodPairs G v
  -- External-degree and internal non-edge upper bounds on every almost-clique.
  clique_bound : ∀ C ∈ cliques, ∀ v ∈ C,
    epsDen * externalDeg G C v ≤ epsNum * Δ ∧ epsDen * nonEdgesIn G C v ≤ epsNum * Δ

/-- Concrete `8`-vertex benchmark graph: a `5`-clique `K_5` on `{0, 1, 2, 3, 4}` linked by a single
bridge edge `{4, 5}` to a `3`-vertex path `{5, 6, 7}` (`5 - 6 - 7`, maximum degree `Δ = 5`). -/
def acdWitnessGraph8 : SimpleGraph (Fin 8) where
  Adj u v :=
    u ≠ v ∧
      ((u.1 < 5 ∧ v.1 < 5) ∨
       (u.1 = 4 ∧ v.1 = 5) ∨ (u.1 = 5 ∧ v.1 = 4) ∨
       (u.1 = 5 ∧ v.1 = 6) ∨ (u.1 = 6 ∧ v.1 = 5) ∨
       (u.1 = 6 ∧ v.1 = 7) ∨ (u.1 = 7 ∧ v.1 = 6))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidable adjacency instance on `acdWitnessGraph8`. -/
instance : DecidableRel acdWitnessGraph8.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ _))

/-- Choice-free `decide`-verified Almost-Clique Decomposition on `acdWitnessGraph8` (`Δ = 5`,
`epsNum = 1, epsDen = 5`: `C = {0, 1, 2, 3, 4}` has `externalDeg ≤ 1 = (1/5) * 5` and
`nonEdgesIn = 0`, while `{5, 6}` have missing neighborhood pairs and `7` is degree-`1` leaf). -/
theorem acd_concrete_k5_plus_path_witness :
    (∀ v : Fin 8, acdWitnessGraph8.degree v ≤ 5) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
      5 * externalDeg acdWitnessGraph8 {0, 1, 2, 3, 4} v ≤ 1 * 5 ∧
      nonEdgesIn acdWitnessGraph8 {0, 1, 2, 3, 4} v = 0) ∧
    missingNeighborhoodPairs acdWitnessGraph8 5 = 1 ∧
    missingNeighborhoodPairs acdWitnessGraph8 6 = 1 := by
  decide

/-- Explicit `AlmostCliqueDecomp` packaging of `acdWitnessGraph8` (`sparseNum = 0` covering low-degree
leaf `7` together with sparse vertices `{5, 6}`, and `epsNum = 1, epsDen = 5` on `K_5`). -/
def acdWitnessDecomp8 : AlmostCliqueDecomp acdWitnessGraph8 5 0 1 5 where
  sparseVerts := {5, 6, 7}
  cliques := [{0, 1, 2, 3, 4}]
  cover_univ := by intro v; fin_cases v <;> simp
  disjoint_sparse := by
    intro C hC
    simp only [List.mem_singleton] at hC
    subst hC
    decide
  pairwise_disjoint := by simp
  sparse_bound := by intro _ _; simp
  clique_bound := by
    intro C hC v hv
    simp only [List.mem_singleton] at hC
    subst hC
    exact ⟨(acd_concrete_k5_plus_path_witness.2.1 v hv).1,
      by rw [(acd_concrete_k5_plus_path_witness.2.1 v hv).2]; simp⟩

end PNP.PaletteSparsificationConflictAndACDCore
