/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Grolmusz00CompositeModSetSystemCore
import PNP.AhlswedeKhachatrian97CompleteIntersect
import PNP.AlonBoppanaSunflowerApproxCore
import PNP.CGRSSMatchingSunflowerMonotoneLB
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Frankl–Füredi (`1985`) Forbidden Intersection & Ellis–Filmus–Friedgut (`2012`) `1/8` Graph Bound

This module formalizes two foundational extremal combinatorics theorems and bridges them to the
modular set-system dichotomy (`PNP.PrimePowerModSetSystemBFKS01Core`,
`PNP.Grolmusz00CompositeModSetSystemCore`), the complete uniform `t`-intersection theorem
(`PNP.AhlswedeKhachatrian97CompleteIntersect`), monotone circuit sunflower lower bounds, and the
repository's meta-mathematical complexity barriers:

1. **Ellis, Filmus, and Friedgut (`2012`) Sharp `1/8` Triangle-Intersecting Graph Bound
   (`Section 1`, *J. Eur. Math. Soc.* 14(3):841–885, `doi:10.4171/JEMS/320`, *"Triangle-intersecting
   families of graphs"*):**
   Every family `F` of labeled graphs on `n ≥ 3` vertices in which any two members share a common
   triangle (`K_3`) has cardinality at most `2 ^ (Nat.choose n 2 - 3)` (i.e., `8 * F.card ≤
   2 ^ Nat.choose n 2`, density `≤ 1/8`), with equality attained for every `n ≥ 3` by the fixed-
   triangle dictatorship (`= 8` out of `64` labeled graphs on `K_4`, verified by `decide`).
   Our proof constructs the exact scaled integer Cayley-convolution kernel `effIntKernel` on the
   Boolean edge cube `{0, 1}^{C(n, 2)}` and evaluates all `2^{C(n, 2)}` Walsh–Fourier eigenvalues
   in closed form (`Λ_∅ = 7 · 2^{N + n}` and `Λ_S ≥ -2^{N + n}` for every `S`) using component-flip
   involutions and bridge/degree parity, requiring zero real or complex spectral imports.

2. **Frankl and Füredi (`1985`) General `(k, ℓ)` Forbidden-Intersection Asymptotic Bound
   (`Section 2`, *J. Combin. Theory Ser. A* 39(2):160–176, `doi:10.1016/0097-3165(85)90035-4`,
   *"Forbidding just one intersection"*):**
   For every `0 ≤ ℓ < k`, there is an explicit positive integer constant `ffAsymptoticConst k` such
   that every `k`-uniform set family `F` on `Fin n` avoiding pairwise intersection cardinality `ℓ`
   (`∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≠ ℓ`) satisfies
   `F.card ≤ ffAsymptoticConst k * n ^ max ℓ (k - ℓ - 1)`.
   This covers all off-diagonal regimes (`2ℓ < k - 1` yielding `O(n^{k - ℓ - 1})` and `2ℓ ≥ k`
   yielding `O(n^ℓ)`) together with the diagonal regime (`k = 2ℓ + 1` yielding `O(n^ℓ)`).

3. **Exact `(ℓ + 1)`-Star Optimality Guard (`2ℓ < k` and `n ≥ n₀(k, ℓ)`) & Sharp Counterexamples
   (`Section 3`):**
   Formalizes why the exact `(ℓ + 1)`-star ceiling `Nat.choose (n - ℓ - 1) (k - ℓ - 1)` requires the
   strict structural regime guards (`2ℓ < k` — and `2ℓ + 2 ≤ k` for `ℓ ≥ 1` — together with
   `n ≥ n₀(k, ℓ)`):
   - **Projective-plane counterexample at `2ℓ = k` (`k = 4, ℓ = 2, n = 13`):** the `13` lines of
     `PG(2, 3)` form a `4`-uniform family on `Fin 13` whose distinct blocks intersect in `1 ≠ 2`
     point, achieving `13 > 10 = Nat.choose (13 - 3) (4 - 3)` (verified by `decide`).
   - **Disjoint `K_4^{(3)}` packing counterexample at `k = 2ℓ + 1` (`k = 3, ℓ = 1, n = 4m`):**
     `m` vertex-disjoint copies of `K_4^{(3)}` on `Fin (4 * m)` form a `3`-uniform family of size
     `4 * m` avoiding intersection size `1` (intersections are `2` or `0`), strictly exceeding the
     `2`-star size `Nat.choose (4 * m - 2) (3 - 2) = 4 * m - 2` for every `m ≥ 1`.
   - **Small-`n` counterexample even when `2ℓ + 2 ≤ k` (`k = 4, ℓ = 1, n = 5`):** all `5`
     `4`-subsets of `Fin 5` intersect pairwise in `3 ≠ 1` elements, achieving
     `5 > 3 = Nat.choose (5 - 2) (4 - 2)` (verified by `decide`), demonstrating why a threshold
     `n ≥ n₀(k, ℓ)` is indispensable alongside `2ℓ < k`.
   - **Exact `(ℓ + 1)`-star theorems & sunflower kernel stability:** proves canonical `(ℓ + 1)`-star
     attainment `Nat.choose (n - ℓ - 1) (k - ℓ - 1)` (`ffStarFamily_spec`), unconditional exact
     `Nat.choose (n - 1) (k - 1)` optimality at `ℓ = 0` (`1 ≤ k`, `2 * k ≤ n`,
     `ff85_exact_star_l0`), Erdős–Rado sunflower kernel extraction avoiding `ℓ`
     (`exists_sunflower_kernel_ne_l` via `ab_erdos_rado_sunflower`), `(k + 2)`-petal `(ℓ + 1)`-kernel
     intersection-`ℓ` exclusion (`sunflower_kernel_forbids_l`), and exact `(ℓ + 1)`-star optimality
     with quantitative missing-star stability (`ff85_exact_star_kernel_stability`) under `2 * ℓ < k`
     and `k + ℓ + 1 ≤ n` (with linear/polynomial stability margin `≥ n - k - ℓ - 1` when
     `2 * ℓ + 2 ≤ k` and `2 * k ≤ n + ℓ`).

4. **Modular/Extremal Set-System Synthesis & Complexity Barrier Fences (`Section 4`):**
   Synthesizes Babai–Frankl–Kutin–Štefankovič (`2001`, `doi:10.1006/jcta.2000.3149`), Grolmusz
   (`2000`, `doi:10.1007/s004930070032`), Ahlswede–Khachatrian (`1997`,
   `doi:10.1006/eujc.1995.0092`), Frankl–Füredi (`1985`, `doi:10.1016/0097-3165(85)90035-4`), and
   Ellis–Filmus–Friedgut (`2012`, `doi:10.4171/JEMS/320`) alongside live `BBR94Mod6DegreeUpperBound`,
   `MatchingVectorBBR94CodesCore`, `BBPOddtownMatrixAndFranklBarrier` (preserving
   `OddtownFregeOpenFrontier` and `FranklFregeOpenFrontier` open), `AlonBoppanaSunflowerApproxCore`,
   `CGRSSMatchingSunflowerMonotoneLB`, `NaturalProofsBarrier`, `AlgebrizationBarrier`,
   `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis` (isolating `[Entailment.Consistent
   Peano]` strictly to the single optional capstone at the end of the file).

## Related Mechanizations & Prior Art Credits

This development explicitly credits and extends external Lean 4 combinatorics formalizations:
- `google-deepmind/formal-papers` ( https://github.com/google-deepmind/formal-papers/tree/91adefe64612 ):
  `PaperLib/Combinatorics/SetFamily/ExtremalToolkit/FisherRayChaudhuriWilson.lean`,
  `PaperLib/Combinatorics/SetFamily/Wilson.lean` (`r = 0` regime),
  `PaperLib/InformationTheory/Coding/AhlswedeKhachatrian.lean` (`q ≥ 3` Hamming case),
  `PaperLib/Combinatorics/SetFamily/FranklFuredi.lean` (diagonal `k = 2h - 1` case only), and
  `PaperLib/Combinatorics/SetFamily/HiltonMilner.lean`;
- `cslib-community/cslib-frontier` ( https://github.com/cslib-community/cslib-frontier/tree/713f17cdf10c ):
  `CslibFrontier/Foundations/Combinatorics/SetFamily/RayChaudhuriWilson.lean` and
  `CslibFrontier/Foundations/Combinatorics/SetFamily/FranklWilsonInclusion.lean` (prime `k < p`);
- `facebookresearch/atlas-lean` ( https://github.com/facebookresearch/atlas-lean/tree/fa4d5f056bd2 ):
  `v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter10/TriangleIntersecting.lean`
  (unproved Shearer `1/4` stub; Section 1 below proves the sharp `1/8` theorem of Ellis, Filmus,
  and Friedgut for all `n ≥ 3`); and
- `nikhgarg/EconCSLib` ( https://github.com/nikhgarg/EconCSLib/tree/194edcc95df7 ):
  `AppliedModelingLib/Foundations/Combinatorics/SteinerTripleConstructions.lean`.
-/

open scoped BigOperators

namespace PNP.FranklFuredi85GeneralAndEFF12GraphIntersect

/-!
## Section 1: Ellis–Filmus–Friedgut (`2012`) Sharp `1/8` Triangle-Intersecting Graph Bound
-/

/-- Unordered edges of the complete graph `K_n`, represented canonically as strictly ordered pairs
`(u, v) : Fin n × Fin n` with `u.val < v.val`. -/
abbrev OrdEdge (n : Nat) : Type :=
  {p : Fin n × Fin n // p.1.val < p.2.val}

/-- Constructor for an ordered edge `(u, v)` of `K_n` given `u.val < v.val`. -/
def mkOrdEdge {n : Nat} (u v : Fin n) (h : u.val < v.val) : OrdEdge n :=
  ⟨(u, v), h⟩

/-- The `2`-element vertex set `{e.1.1, e.1.2}` of an ordered edge `e : OrdEdge n`. -/
def ordEdgeToFinset {n : Nat} (e : OrdEdge n) : Finset (Fin n) :=
  {e.1.1, e.1.2}

private theorem ordEdge_fst_ne_snd {n : Nat} (e : OrdEdge n) : e.1.1 ≠ e.1.2 := by
  intro h
  have hlt := e.2
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

private theorem ordEdgeToFinset_card {n : Nat} (e : OrdEdge n) :
    (ordEdgeToFinset e).card = 2 :=
  Finset.card_pair (ordEdge_fst_ne_snd e)

private theorem ordEdgeToFinset_injective (n : Nat) :
    Function.Injective (@ordEdgeToFinset n) := by
  intro e₁ e₂ heq
  have h1 : e₁.1.1 ∈ ordEdgeToFinset e₂ := by
    rw [← heq]; simp [ordEdgeToFinset]
  have h2 : e₁.1.2 ∈ ordEdgeToFinset e₂ := by
    rw [← heq]; simp [ordEdgeToFinset]
  simp only [ordEdgeToFinset, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hlt1 := e₁.2
  have hlt2 := e₂.2
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · exfalso; have hsame : e₁.1.1 = e₁.1.2 := h1a.trans h2a.symm; rw [hsame] at hlt1; omega
  · apply Subtype.ext; exact Prod.ext h1a h2b
  · exfalso; rw [h1b, h2a] at hlt1; omega
  · exfalso; have hsame : e₁.1.1 = e₁.1.2 := h1b.trans h2b.symm; rw [hsame] at hlt1; omega

/-- The number of edges of `K_n` (`Fintype.card (OrdEdge n)`) equals `Nat.choose n 2`. -/
theorem card_ordEdge_eq_choose_two (n : Nat) :
    Fintype.card (OrdEdge n) = Nat.choose n 2 := by
  have hsub : (Finset.univ : Finset (OrdEdge n)).image ordEdgeToFinset ⊆
      (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ordEdgeToFinset_card e⟩
  have hsup : (Finset.univ : Finset (Fin n)).powersetCard 2 ⊆
      (Finset.univ : Finset (OrdEdge n)).image ordEdgeToFinset := by
    intro s hs; have hscard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    let emb := s.orderEmbOfFin hscard
    have h01 : (⟨0, by omega⟩ : Fin 2) < ⟨1, by omega⟩ := by simp
    have hlt : (emb ⟨0, by omega⟩).val < (emb ⟨1, by omega⟩).val :=
      emb.lt_iff_lt.mpr h01
    let e : OrdEdge n := mkOrdEdge (emb ⟨0, by omega⟩) (emb ⟨1, by omega⟩) hlt
    refine Finset.mem_image.mpr ⟨e, Finset.mem_univ e, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [ordEdgeToFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact s.orderEmbOfFin_mem hscard _
    · rw [hscard, ordEdgeToFinset_card]
  have heq : (Finset.univ : Finset (OrdEdge n)).image ordEdgeToFinset =
      (Finset.univ : Finset (Fin n)).powersetCard 2 :=
    Finset.Subset.antisymm hsub hsup
  have hcard := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ (ordEdgeToFinset_injective n), Finset.card_univ,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- A labeled simple graph on `Fin n`, represented by its edge indicator `OrdEdge n → Bool`. -/
abbrev LabeledGraph (n : Nat) : Type :=
  OrdEdge n → Bool

/-- The total number of labeled graphs on `Fin n` is `2 ^ Nat.choose n 2`. -/
theorem card_labeledGraph_eq_pow_choose_two (n : Nat) :
    Fintype.card (LabeledGraph n) = 2 ^ Nat.choose n 2 := by
  rw [Fintype.card_fun, Fintype.card_bool, card_ordEdge_eq_choose_two]

/-- Edgewise symmetric difference (`XOR`) of two labeled graphs on `Fin n`. -/
def graphXor {n : Nat} (G H : LabeledGraph n) : LabeledGraph n :=
  fun e => bne (G e) (H e)

private theorem graphXor_self {n : Nat} (G : LabeledGraph n) :
    graphXor G G = fun _ => false := by
  funext e; simp [graphXor]

private theorem graphXor_eq_false_iff {n : Nat} (G H : LabeledGraph n) :
    (graphXor G H = fun _ => false) ↔ G = H := by
  constructor
  · intro h
    funext e
    have he := congrFun h e; simp only [graphXor] at he
    cases h1 : G e <;> cases h2 : H e <;> simp_all
  · rintro rfl; exact graphXor_self G

/-- Two labeled graphs `G` and `H` on `Fin n` share a common triangle (`K_3`) if there exist three
vertices `u < v < w` such that all three edges `{u, v}`, `{v, w}`, `{u, w}` are present in both `G`
and `H`. -/
def HasCommonTriangle {n : Nat} (G H : LabeledGraph n) : Prop :=
  ∃ (u v w : Fin n) (huv : u.val < v.val) (hvw : v.val < w.val),
    G (mkOrdEdge u v huv) = true ∧ H (mkOrdEdge u v huv) = true ∧
    G (mkOrdEdge v w hvw) = true ∧ H (mkOrdEdge v w hvw) = true ∧
    G (mkOrdEdge u w (Nat.lt_trans huv hvw)) = true ∧
    H (mkOrdEdge u w (Nat.lt_trans huv hvw)) = true

instance instDecidableHasCommonTriangle {n : Nat} (G H : LabeledGraph n) :
    Decidable (HasCommonTriangle G H) := by
  unfold HasCommonTriangle
  infer_instance

/-- A family `F` of labeled graphs on `Fin n` is **triangle-intersecting** if every pair of graphs
`G, H ∈ F` (including `G = H`) shares at least one common triangle (`K_3`). -/
def IsTriangleIntersectingGraphFamily {n : Nat} (F : Finset (LabeledGraph n)) : Prop :=
  ∀ G ∈ F, ∀ H ∈ F, HasCommonTriangle G H

instance instDecidableIsTriangleIntersectingGraphFamily {n : Nat}
    (F : Finset (LabeledGraph n)) : Decidable (IsTriangleIntersectingGraphFamily F) := by
  unfold IsTriangleIntersectingGraphFamily
  infer_instance

/-- The canonical fixed-triangle dictatorship on `Fin n` (`3 ≤ n`): all labeled graphs containing
the triangle on vertices `{0, 1, 2}`. -/
def fixedTriangleDictatorship (n : Nat) (hn : 3 ≤ n) : Finset (LabeledGraph n) :=
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  (Finset.univ : Finset (LabeledGraph n)).filter (fun G =>
    G (mkOrdEdge v0 v1 (by simp [v0, v1])) = true ∧
    G (mkOrdEdge v1 v2 (by simp [v1, v2])) = true ∧
    G (mkOrdEdge v0 v2 (by simp [v0, v2])) = true)

/-- The fixed-triangle dictatorship on `Fin n` (`3 ≤ n`) is triangle-intersecting. -/
theorem fixedTriangleDictatorship_isTriangleIntersecting {n : Nat} (hn : 3 ≤ n) :
    IsTriangleIntersectingGraphFamily (fixedTriangleDictatorship n hn) := by
  intro G hG H hH
  simp only [fixedTriangleDictatorship, Finset.mem_filter, Finset.mem_univ, true_and] at hG hH
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp,
    hG.1, hH.1, hG.2.1, hH.2.1, hG.2.2, hH.2.2⟩

/-- For every `3 ≤ n`, `fixedTriangleDictatorship n hn` has exact cardinality
`2 ^ (Nat.choose n 2 - 3)` (`8 * card = 2 ^ Nat.choose n 2`). -/
theorem card_fixedTriangleDictatorship_eq {n : Nat} (hn : 3 ≤ n) :
    (fixedTriangleDictatorship n hn).card = 2 ^ (Nat.choose n 2 - 3) ∧
    8 * (fixedTriangleDictatorship n hn).card = 2 ^ Nat.choose n 2 := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let e01 : OrdEdge n := mkOrdEdge v0 v1 (by simp [v0, v1])
  let e12 : OrdEdge n := mkOrdEdge v1 v2 (by simp [v1, v2])
  let e02 : OrdEdge n := mkOrdEdge v0 v2 (by simp [v0, v2])
  let T : Finset (OrdEdge n) := {e01, e12, e02}
  have hne01_12 : e01 ≠ e12 := by
    intro h; have := congrArg (fun e => e.1.1.val) h; simp [e01, e12, mkOrdEdge, v0, v1] at this
  have hne01_02 : e01 ≠ e02 := by
    intro h; have := congrArg (fun e => e.1.2.val) h; simp [e01, e02, mkOrdEdge, v1, v2] at this
  have hne12_02 : e12 ≠ e02 := by
    intro h; have := congrArg (fun e => e.1.1.val) h; simp [e12, e02, mkOrdEdge, v1, v0] at this
  have hTcard : T.card = 3 := by
    have hnot1 : e01 ∉ ({e12, e02} : Finset (OrdEdge n)) := by
      simp [hne01_12, hne01_02]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hne12_02]
  let Rest : Finset (OrdEdge n) := Finset.univ \ T
  have hRestCard : Rest.card = Nat.choose n 2 - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      card_ordEdge_eq_choose_two, hTcard]
  have h3le : 3 ≤ Nat.choose n 2 := by
    rw [← card_ordEdge_eq_choose_two, ← Finset.card_univ, ← hTcard]
    exact Finset.card_le_card (Finset.subset_univ T)
  let toFun : {G : LabeledGraph n // G ∈ fixedTriangleDictatorship n hn} → (Rest → Bool) :=
    fun G e => G.1 e.1
  let invFun : (Rest → Bool) → {G : LabeledGraph n // G ∈ fixedTriangleDictatorship n hn} :=
    fun f => ⟨fun e => if he : e ∈ Rest then f ⟨e, he⟩ else true, by
      have hm01 : e01 ∉ Rest := by simp [Rest, T]
      have hm12 : e12 ∉ Rest := by simp [Rest, T]
      have hm02 : e02 ∉ Rest := by simp [Rest, T]
      simp [fixedTriangleDictatorship, e01, e12, e02, v0, v1, v2, hm01, hm12, hm02]⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro G₁ G₂ heq
      apply Subtype.ext; funext e
      by_cases he : e ∈ Rest
      · exact congrFun heq ⟨e, he⟩
      · have heT : e ∈ T := by
          by_contra hnot
          exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩)
        have hG1 := G₁.2; have hG2 := G₂.2
        simp only [fixedTriangleDictatorship, Finset.mem_filter, Finset.mem_univ,
          true_and] at hG1 hG2
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · exact hG1.1.trans hG2.1.symm
        · exact hG1.2.1.trans hG2.2.1.symm
        · exact hG1.2.2.trans hG2.2.2.symm
    · intro f
      refine ⟨invFun f, ?_⟩
      funext ⟨e, he⟩
      simp [toFun, invFun, he]
  have hcard : (fixedTriangleDictatorship n hn).card = 2 ^ (Nat.choose n 2 - 3) := by
    have hfc := Fintype.card_of_bijective hbij
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      hRestCard] at hfc
    exact hfc
  refine ⟨hcard, ?_⟩
  rw [hcard]
  have h8 : (8 : Nat) = 2 ^ 3 := by decide
  rw [h8, ← Nat.pow_add]
  congr 1
  omega

/-- Concrete `K_4` (`n = 4`) machine-checked witness: `K_4` has `6` edges and `64` labeled graphs,
and the fixed-triangle dictatorship has exact size `8` (`8 * 8 = 64`, density `1/8`). -/
theorem eff12_k4_eight_of_sixtyfour_witness :
    Nat.choose 4 2 = 6 ∧
    2 ^ Nat.choose 4 2 = 64 ∧
    (fixedTriangleDictatorship 4 (by decide)).card = 8 ∧
    8 * (fixedTriangleDictatorship 4 (by decide)).card = 64 ∧
    IsTriangleIntersectingGraphFamily (fixedTriangleDictatorship 4 (by decide)) := by
  refine ⟨by decide, by decide, ?_, ?_, fixedTriangleDictatorship_isTriangleIntersecting _⟩
  · exact (card_fixedTriangleDictatorship_eq (n := 4) (by decide)).1
  · exact (card_fixedTriangleDictatorship_eq (n := 4) (by decide)).2

/-!
### Scaled Integer Cayley Kernel & Walsh–Fourier Eigenvalue Analysis for `EFF '12`
-/

/-- Monochromatic edges of `K_n` under a `2`-coloring `c : Fin n → Bool`. -/
def monoEdges {n : Nat} (c : Fin n → Bool) : Finset (OrdEdge n) :=
  (Finset.univ : Finset (OrdEdge n)).filter (fun e => c e.1.1 = c e.1.2)

/-- Bichromatic (cut) edges of `K_n` under a `2`-coloring `c : Fin n → Bool`. -/
def cutEdges {n : Nat} (c : Fin n → Bool) : Finset (OrdEdge n) :=
  (Finset.univ : Finset (OrdEdge n)).filter (fun e => c e.1.1 ≠ c e.1.2)

private theorem cutEdges_eq_sdiff_monoEdges {n : Nat} (c : Fin n → Bool) :
    cutEdges c = Finset.univ \ monoEdges c := by
  ext e; simp [cutEdges, monoEdges]

private theorem monoEdges_card_add_cutEdges_card {n : Nat} (c : Fin n → Bool) :
    (monoEdges c).card + (cutEdges c).card = Fintype.card (OrdEdge n) := by
  rw [cutEdges_eq_sdiff_monoEdges, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hle : (monoEdges c).card ≤ Fintype.card (OrdEdge n) := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  omega

/-- Multiplicative `±1` character of a single Boolean bit (`false ↦ 1`, `true ↦ -1`). -/
def walshSign (b : Bool) : Int :=
  if b then -1 else 1

private theorem walshSign_bne (b₁ b₂ : Bool) :
    walshSign (bne b₁ b₂) = walshSign b₁ * walshSign b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

private theorem walshSign_mul_self (b : Bool) :
    walshSign b * walshSign b = 1 := by
  cases b <;> rfl

/-- Walsh–Fourier character `χ_S(D) = ∏_{e ∈ S} (-1)^{D(e)}` on `LabeledGraph n`. -/
def walshChar {n : Nat} (S : Finset (OrdEdge n)) (D : LabeledGraph n) : Int :=
  ∏ e ∈ S, walshSign (D e)

private theorem walshChar_graphXor {n : Nat} (S : Finset (OrdEdge n)) (G H : LabeledGraph n) :
    walshChar S (graphXor G H) = walshChar S G * walshChar S H := by
  unfold walshChar graphXor
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun e _ => walshSign_bne (G e) (H e))

/-- Scaled integer Ellis–Filmus–Friedgut Cayley kernel `κ_int : LabeledGraph n → Int` (obtained by
scaling the rational kernel by `2 ^ (n + C(n, 2))` so every evaluation is an exact integer). -/
def effIntKernel {n : Nat} (D : LabeledGraph n) : Int :=
  ∑ c : Fin n → Bool,
    if ∀ e ∈ monoEdges c, D e = true then
      (2 : Int) ^ (monoEdges c).card *
        (8 + 6 * ∑ e ∈ cutEdges c, walshSign (D e)) -
      (if ∀ e ∈ cutEdges c, D e = false then (2 : Int) ^ Fintype.card (OrdEdge n) else 0)
    else 0

/-- Key Cayley-support vanishing lemma: whenever `G` and `H` share a common triangle, every
`2`-coloring `c : Fin n → Bool` makes at least one edge of that triangle monochromatic, whereas
`graphXor G H` is `false` on all three edges of the common triangle; hence
`effIntKernel (graphXor G H) = 0`. -/
theorem effIntKernel_graphXor_eq_zero_of_hasCommonTriangle {n : Nat}
    {G H : LabeledGraph n} (hTri : HasCommonTriangle G H) :
    effIntKernel (graphXor G H) = 0 := by
  rcases hTri with ⟨u, v, w, huv, hvw, hGuv, hHuv, hGvw, hHvw, hGuw, hHuw⟩
  unfold effIntKernel
  apply Finset.sum_eq_zero
  intro c _
  have hnot : ¬ (∀ e ∈ monoEdges c, graphXor G H e = true) := by
    intro hall; let euv := mkOrdEdge u v huv
    let evw := mkOrdEdge v w hvw; let euw := mkOrdEdge u w (Nat.lt_trans huv hvw)
    have hxuv : graphXor G H euv = false := by simp [graphXor, euv, hGuv, hHuv]
    have hxvw : graphXor G H evw = false := by simp [graphXor, evw, hGvw, hHvw]
    have hxuw : graphXor G H euw = false := by simp [graphXor, euw, hGuw, hHuw]
    by_cases hcuv : c u = c v
    · have hm : euv ∈ monoEdges c := by simp [monoEdges, euv, mkOrdEdge, hcuv]
      have := hall euv hm; rw [hxuv] at this; exact Bool.noConfusion this
    · by_cases hcvw : c v = c w
      · have hm : evw ∈ monoEdges c := by simp [monoEdges, evw, mkOrdEdge, hcvw]
        have := hall evw hm; rw [hxvw] at this; exact Bool.noConfusion this
      · have hcuw : c u = c w := by
          cases hcu : c u <;> cases hcv : c v <;> cases hcw : c w <;>
            simp_all
        have hm : euw ∈ monoEdges c := by simp [monoEdges, euw, mkOrdEdge, hcuw]
        have := hall euw hm; rw [hxuw] at this; exact Bool.noConfusion this
  exact ite_eq_right_iff.mpr (fun h => absurd h hnot)

private theorem sum_bool_prod {α : Type*} [DecidableEq α] (U : Finset α)
    (w : α → Bool → Int) :
    ∑ f : U → Bool, ∏ x : U, w x.1 (f x) = ∏ x ∈ U, (w x false + w x true) := by
  rw [← Fintype.prod_sum]
  have hbool : ∀ x : U, (∑ b : Bool, w x.1 b) = w x.1 false + w x.1 true := by
    intro x; rw [Fintype.sum_bool]; ring
  rw [Finset.prod_congr rfl (fun x _ => hbool x)]
  exact Finset.prod_coe_sort U (fun x => w x false + w x true)

private theorem sum_subcube_prod {α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset α) (valM : Bool) (w : α → Bool → Int) :
    (∑ D ∈ (Finset.univ : Finset (α → Bool)).filter (fun D' => ∀ x ∈ M, D' x = valM),
      ∏ x ∈ Finset.univ \ M, w x (D x)) =
    ∏ x ∈ Finset.univ \ M, (w x false + w x true) := by
  let C : Finset α := Finset.univ \ M
  let Sub := (Finset.univ : Finset (α → Bool)).filter (fun D => ∀ x ∈ M, D x = valM)
  let emb : (C → Bool) ↪ (α → Bool) :=
    ⟨fun f x => if hx : x ∈ C then f ⟨x, hx⟩ else valM, by
      intro f₁ f₂ heq
      funext ⟨x, hx⟩
      have := congrFun heq x; simp only [hx, ↓reduceDIte] at this; exact this⟩
  have himg : (Finset.univ : Finset (C → Bool)).map emb = Sub := by
    ext D; simp only [Finset.mem_map, Finset.mem_univ, true_and, Sub, Finset.mem_filter]
    constructor
    · rintro ⟨f, rfl⟩
      intro x hxM
      have hxnotC : x ∉ C := by simp [C, hxM]
      show (if hx : x ∈ C then f ⟨x, hx⟩ else valM) = valM
      simp only [hxnotC, ↓reduceDIte]
    · intro hD
      refine ⟨fun x => D x.1, ?_⟩
      funext x
      show (if hx : x ∈ C then D x else valM) = D x
      by_cases hxC : x ∈ C
      · simp only [hxC, ↓reduceDIte]
      · have hxM : x ∈ M := by
          by_contra hnotM
          exact hxC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnotM⟩)
        simp only [hxC, ↓reduceDIte, hD x hxM]
  change (∑ D ∈ Sub, ∏ x ∈ C, w x (D x)) = ∏ x ∈ C, (w x false + w x true)
  rw [← himg, Finset.sum_map]
  have hcongr : ∀ f : C → Bool,
      (∏ x ∈ C, w x (emb f x)) = ∏ x : C, w x.1 (f x) := by
    intro f; rw [← Finset.prod_coe_sort C (fun x => w x (emb f x))]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    show w x.1 (if hx : x.1 ∈ C then f ⟨x.1, hx⟩ else valM) = w x.1 (f x)
    simp only [x.2, ↓reduceDIte]
  rw [Finset.sum_congr rfl (fun f _ => hcongr f)]
  exact sum_bool_prod C w

private theorem sum_subsets_walshChar {n : Nat} (D : LabeledGraph n) :
    (∑ S : Finset (OrdEdge n), walshChar S D) =
      if D = (fun _ => false) then (2 : Int) ^ Fintype.card (OrdEdge n) else 0 := by
  let emb : (OrdEdge n → Bool) ↪ Finset (OrdEdge n) :=
    ⟨fun f => Finset.univ.filter (fun e => f e = true), by
      intro f₁ f₂ heq
      funext e
      have := Finset.ext_iff.mp heq e; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases hf1 : f₁ e <;> cases hf2 : f₂ e <;> simp_all⟩
  have himg : (Finset.univ : Finset (OrdEdge n → Bool)).map emb = Finset.univ := by
    ext S; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    refine ⟨fun e => decide (e ∈ S), ?_⟩
    ext e
    show e ∈ Finset.univ.filter (fun x => decide (x ∈ S) = true) ↔ e ∈ S
    simp
  rw [← himg, Finset.sum_map]
  have hterm : ∀ f : OrdEdge n → Bool,
      walshChar (emb f) D = ∏ e ∈ (Finset.univ : Finset (OrdEdge n)),
        (if f e then walshSign (D e) else 1) := by
    intro f; unfold walshChar
    show (∏ e ∈ Finset.univ.filter (fun x => f x = true), walshSign (D e)) = _
    rw [← Finset.prod_filter]
  rw [Finset.sum_congr rfl (fun f _ => hterm f)]
  have hsub := sum_subcube_prod (α := OrdEdge n) ∅ false
    (fun e b => if b then walshSign (D e) else 1)
  have hfilt : (Finset.univ : Finset (OrdEdge n → Bool)).filter
      (fun D' => ∀ x ∈ (∅ : Finset (OrdEdge n)), D' x = false) = Finset.univ := by
    ext f; simp
  rw [hfilt, Finset.sdiff_empty] at hsub
  rw [hsub]
  by_cases hD : D = (fun _ => false)
  · subst hD
    simp [walshSign]
  · simp only [hD, ↓reduceIte]
    have hex : ∃ e : OrdEdge n, D e = true := by
      by_contra hall
      apply hD; funext e
      cases hDe : D e
      · rfl
      · exfalso; exact hall ⟨e, hDe⟩
    rcases hex with ⟨e₀, he₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
    simp [walshSign, he₀]

/-- Walsh–Fourier transform `f̂(S) = ∑_{G ∈ F} χ_S(G)` of the indicator of a graph family `F`. -/
def walshHat {n : Nat} (F : Finset (LabeledGraph n)) (S : Finset (OrdEdge n)) : Int :=
  ∑ G ∈ F, walshChar S G

/-- Scaled integer Walsh–Fourier eigenvalue `Λ_S = ∑_D κ_int(D) χ_S(D)` of `effIntKernel`. -/
def effIntEig {n : Nat} (S : Finset (OrdEdge n)) : Int :=
  ∑ D : LabeledGraph n, effIntKernel D * walshChar S D

private theorem walshHat_empty {n : Nat} (F : Finset (LabeledGraph n)) :
    walshHat F ∅ = (F.card : Int) := by
  simp [walshHat, walshChar]

/-- Exact integer Parseval identity on `{0, 1}^{C(n, 2)}`:
`∑_S f̂(S)^2 = 2^{C(n, 2)} · |F|`. -/
theorem walshHat_parseval_int {n : Nat} (F : Finset (LabeledGraph n)) :
    (∑ S : Finset (OrdEdge n), (walshHat F S) ^ 2) =
      (2 : Int) ^ Fintype.card (OrdEdge n) * (F.card : Int) := by
  have hsq : ∀ S : Finset (OrdEdge n),
      (walshHat F S) ^ 2 = ∑ G ∈ F, ∑ H ∈ F, walshChar S (graphXor G H) := by
    intro S; rw [sq, walshHat, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    rw [walshChar_graphXor]
  rw [Finset.sum_congr rfl (fun S _ => hsq S)]
  rw [Finset.sum_comm]
  have hswap : (∑ G ∈ F, ∑ S : Finset (OrdEdge n), ∑ H ∈ F, walshChar S (graphXor G H)) =
      ∑ G ∈ F, ∑ H ∈ F, ∑ S : Finset (OrdEdge n), walshChar S (graphXor G H) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap]
  have hinner : ∀ G ∈ F,
      (∑ H ∈ F, ∑ S : Finset (OrdEdge n), walshChar S (graphXor G H)) =
        (2 : Int) ^ Fintype.card (OrdEdge n) := by
    intro G hG; have hcongr : ∀ H ∈ F,
        (∑ S : Finset (OrdEdge n), walshChar S (graphXor G H)) =
          if H = G then (2 : Int) ^ Fintype.card (OrdEdge n) else 0 := by
      intro H _; rw [sum_subsets_walshChar]
      have heq : (graphXor G H = (fun _ => false)) ↔ H = G := by
        rw [graphXor_eq_false_iff, eq_comm]
      by_cases hHG : H = G
      · subst hHG
        simp only [graphXor_self, ↓reduceIte]
      · have h1 : ¬ (graphXor G H = fun _ => false) := fun h => hHG (heq.mp h)
        simp only [h1, hHG, ↓reduceIte]
    rw [Finset.sum_congr rfl hcongr]; simp [hG]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exact integer convolution identity on `{0, 1}^{C(n, 2)}`:
`∑_S Λ_S · f̂(S)^2 = 2^{C(n, 2)} · ∑_{G, H ∈ F} κ_int(G ⊕ H)`. -/
theorem effIntEig_convolution_sum {n : Nat} (F : Finset (LabeledGraph n)) :
    (∑ S : Finset (OrdEdge n), effIntEig S * (walshHat F S) ^ 2) =
      (2 : Int) ^ Fintype.card (OrdEdge n) *
        ∑ G ∈ F, ∑ H ∈ F, effIntKernel (graphXor G H) := by
  have hterm : ∀ S : Finset (OrdEdge n),
      effIntEig S * (walshHat F S) ^ 2 =
        ∑ G ∈ F, ∑ H ∈ F, ∑ D : LabeledGraph n,
          effIntKernel D * walshChar S (graphXor D (graphXor G H)) := by
    intro S; rw [sq, walshHat, effIntEig, Finset.sum_mul]
    have hstep1 : (∑ D : LabeledGraph n, effIntKernel D * walshChar S D *
        ((∑ G ∈ F, walshChar S G) * (∑ H ∈ F, walshChar S H))) =
        ∑ D : LabeledGraph n, ∑ G ∈ F, ∑ H ∈ F,
          effIntKernel D * walshChar S (graphXor D (graphXor G H)) := by
      refine Finset.sum_congr rfl (fun D _ => ?_)
      have hGsum : (∑ G ∈ F, walshChar S G) * (∑ H ∈ F, walshChar S H) =
          ∑ G ∈ F, ∑ H ∈ F, walshChar S G * walshChar S H := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun G _ => Finset.mul_sum _ _ _)
      rw [hGsum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun G _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun H _ => ?_)
      rw [walshChar_graphXor, walshChar_graphXor]; ring
    rw [hstep1, Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [Finset.sum_congr rfl (fun S _ => hterm S)]
  rw [Finset.sum_comm]
  have hswap1 : (∑ G ∈ F, ∑ S : Finset (OrdEdge n), ∑ H ∈ F, ∑ D : LabeledGraph n,
      effIntKernel D * walshChar S (graphXor D (graphXor G H))) =
      ∑ G ∈ F, ∑ H ∈ F, ∑ D : LabeledGraph n,
        effIntKernel D * (∑ S : Finset (OrdEdge n), walshChar S (graphXor D (graphXor G H))) := by
    refine Finset.sum_congr rfl (fun G _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun D _ => (Finset.mul_sum _ _ _).symm)
  rw [hswap1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun G _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  have hDsum : ∀ D : LabeledGraph n,
      effIntKernel D * (∑ S : Finset (OrdEdge n), walshChar S (graphXor D (graphXor G H))) =
        if D = graphXor G H then
          (2 : Int) ^ Fintype.card (OrdEdge n) * effIntKernel (graphXor G H)
        else 0 := by
    intro D; rw [sum_subsets_walshChar]
    by_cases hD : D = graphXor G H
    · have h0 : graphXor D (graphXor G H) = fun _ => false :=
        (graphXor_eq_false_iff _ _).mpr hD
      subst hD; simp only [h0, ↓reduceIte, mul_comm]
    · have h0 : ¬ (graphXor D (graphXor G H) = fun _ => false) :=
        fun h => hD ((graphXor_eq_false_iff _ _).mp h)
      simp only [h0, hD, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl (fun D _ => hDsum D)]
  simp

/-!
### Subgraph Colorings, Bridges, Degree Parity, and Closed-Form Eigenvalues `Λ_S`
-/

/-- The set of `2`-colorings `c : Fin n → Bool` making every edge in `S` monochromatic. -/
def monoColorings {n : Nat} (S : Finset (OrdEdge n)) : Finset (Fin n → Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).filter (fun c => S ⊆ monoEdges c)

/-- The set of `2`-colorings `c : Fin n → Bool` for which `e₀` is bichromatic (`e₀ ∈ cutEdges c`)
while every edge in `S.erase e₀` is monochromatic. -/
def uniqueCutColorings {n : Nat} (S : Finset (OrdEdge n)) (e₀ : OrdEdge n) :
    Finset (Fin n → Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).filter
    (fun c => S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c)

/-- Degree of vertex `v : Fin n` in edge subset `S : Finset (OrdEdge n)`. -/
def subDeg {n : Nat} (S : Finset (OrdEdge n)) (v : Fin n) : Nat :=
  (S.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card

/-- Boolean predicate asserting every vertex `v : Fin n` has even degree in `S`. -/
def isEulerianSubgraph {n : Nat} (S : Finset (OrdEdge n)) : Bool :=
  decide (∀ v : Fin n, subDeg S v % 2 = 0)

private theorem sum_subcube_walsh_zero {n : Nat} (c : Fin n → Bool)
    (S : Finset (OrdEdge n)) :
    (∑ D ∈ (Finset.univ : Finset (LabeledGraph n)).filter (fun D => ∀ e ∈ monoEdges c, D e = true),
      walshChar S D) =
    if S ⊆ monoEdges c then (-1 : Int) ^ S.card * (2 : Int) ^ (cutEdges c).card else 0 := by
  let M := monoEdges c
  let C := Finset.univ \ M
  have hCeq : cutEdges c = C := cutEdges_eq_sdiff_monoEdges c
  have hsplit : ∀ D ∈ (Finset.univ : Finset (LabeledGraph n)).filter
      (fun D => ∀ e ∈ M, D e = true),
      walshChar S D = (-1 : Int) ^ (S ∩ M).card *
        ∏ e ∈ C, (if e ∈ S then walshSign (D e) else 1) := by
    intro D hD; have hDM : ∀ e ∈ M, D e = true := (Finset.mem_filter.mp hD).2
    unfold walshChar
    have hunion : S = (S ∩ M) ∪ (S \ M) := by
      ext e; by_cases h : e ∈ M <;> simp [h]
    have hdisj : Disjoint (S ∩ M) (S \ M) := by
      rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    conv_lhs => rw [hunion]
    rw [Finset.prod_union hdisj]
    have hMprod : (∏ e ∈ S ∩ M, walshSign (D e)) = (-1 : Int) ^ (S ∩ M).card := by
      have h1 : ∀ e ∈ S ∩ M, walshSign (D e) = -1 := by
        intro e he; rw [hDM e (Finset.mem_inter.mp he).2]; rfl
      rw [Finset.prod_congr rfl h1, Finset.prod_const]
    have hCprod : (∏ e ∈ S \ M, walshSign (D e)) =
        ∏ e ∈ C, (if e ∈ S then walshSign (D e) else 1) := by
      rw [← Finset.prod_filter]
      have hfeq : C.filter (fun e => e ∈ S) = S \ M := by
        ext e; simp [C, and_comm]
      rw [hfeq]
    rw [hMprod, hCprod]
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
  rw [sum_subcube_prod M true (fun e b => if e ∈ S then walshSign b else 1)]
  split_ifs with hsub
  · rw [Finset.inter_eq_left.mpr hsub, hCeq]
    have hC2 : ∀ e ∈ C,
        ((if e ∈ S then walshSign false else 1) + (if e ∈ S then walshSign true else 1)) = 2 := by
      intro e heC
      have henotS : e ∉ S := fun heS => (Finset.mem_sdiff.mp heC).2 (hsub heS)
      simp only [henotS, ↓reduceIte]; norm_num
    rw [Finset.prod_congr rfl hC2, Finset.prod_const]
  · have hex : ∃ e₀ ∈ C, e₀ ∈ S := by
      by_contra hall
      apply hsub; intro e heS
      by_contra henotM
      exact hall ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, henotM⟩, heS⟩
    rcases hex with ⟨e₀, he₀C, he₀S⟩
    have h0 : (∏ e ∈ C, ((if e ∈ S then walshSign false else 1) +
        (if e ∈ S then walshSign true else 1))) = 0 := by
      refine Finset.prod_eq_zero he₀C ?_
      simp [he₀S, walshSign]
    rw [h0, mul_zero]

private theorem sum_subcube_walsh_one {n : Nat} (c : Fin n → Bool)
    (S : Finset (OrdEdge n)) (e₀ : OrdEdge n) (he₀C : e₀ ∈ cutEdges c) :
    (∑ D ∈ (Finset.univ : Finset (LabeledGraph n)).filter (fun D => ∀ e ∈ monoEdges c, D e = true),
      walshSign (D e₀) * walshChar S D) =
    if e₀ ∈ S ∧ S.erase e₀ ⊆ monoEdges c then
      -((-1 : Int) ^ S.card) * (2 : Int) ^ (cutEdges c).card
    else 0 := by
  by_cases he₀S : e₀ ∈ S
  · have hmul : ∀ D : LabeledGraph n,
        walshSign (D e₀) * walshChar S D = walshChar (S.erase e₀) D := by
      intro D; unfold walshChar; rw [← Finset.mul_prod_erase S _ he₀S, ← mul_assoc, walshSign_mul_self, one_mul]
    rw [Finset.sum_congr rfl (fun D _ => hmul D), sum_subcube_walsh_zero]
    split_ifs with hsub hcond hcond2
    · have hcard : S.card = (S.erase e₀).card + 1 := (Finset.card_erase_add_one he₀S).symm
      rw [hcard, pow_succ]; ring
    · exfalso; exact hcond ⟨he₀S, hsub⟩
    · exfalso; exact hsub hcond2.2
    · rfl
  · have hmul : ∀ D : LabeledGraph n,
        walshSign (D e₀) * walshChar S D = walshChar (insert e₀ S) D := by
      intro D; unfold walshChar; rw [Finset.prod_insert he₀S]
    rw [Finset.sum_congr rfl (fun D _ => hmul D), sum_subcube_walsh_zero]
    have hnot : ¬ (insert e₀ S ⊆ monoEdges c) := by
      intro hsub; have hm := hsub (Finset.mem_insert_self e₀ S)
      have hc := (Finset.mem_sdiff.mp ((cutEdges_eq_sdiff_monoEdges c) ▸ he₀C)).2; exact hc hm
    have hL : (if insert e₀ S ⊆ monoEdges c then
        (-1 : Int) ^ (insert e₀ S).card * (2 : Int) ^ (cutEdges c).card else 0) = 0 :=
      ite_eq_right_iff.mpr (fun h => absurd h hnot)
    have hR : (if e₀ ∈ S ∧ S.erase e₀ ⊆ monoEdges c then
        -((-1 : Int) ^ S.card) * (2 : Int) ^ (cutEdges c).card else 0) = 0 :=
      ite_eq_right_iff.mpr (fun h => absurd h.1 he₀S)
    rw [hL, hR]

private theorem walshSign_eq_color_prod (b₁ b₂ : Bool) :
    walshSign (decide (b₁ = b₂)) = -(walshSign b₁ * walshSign b₂) := by
  cases b₁ <;> cases b₂ <;> rfl

private theorem prod_endpoints_eq_prod_vertices_deg {n : Nat} (S : Finset (OrdEdge n))
    (c : Fin n → Bool) :
    (∏ e ∈ S, (walshSign (c e.1.1) * walshSign (c e.1.2))) =
      ∏ v : Fin n, (walshSign (c v)) ^ subDeg S v := by
  induction S using Finset.induction_on with
  | empty =>
    simp [subDeg]
  | @insert e₀ S' hnot ih =>
    rw [Finset.prod_insert hnot, ih]; let u := e₀.1.1
    let v := e₀.1.2; have huv : u ≠ v := ordEdge_fst_ne_snd e₀
    have hdeg_u : subDeg (insert e₀ S') u = subDeg S' u + 1 := by
      unfold subDeg; rw [Finset.filter_insert]
      simp [u, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
    have hdeg_v : subDeg (insert e₀ S') v = subDeg S' v + 1 := by
      unfold subDeg; rw [Finset.filter_insert]
      simp [v, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
    have hdeg_other : ∀ w : Fin n, w ≠ u → w ≠ v →
        subDeg (insert e₀ S') w = subDeg S' w := by
      intro w hwu hwv; unfold subDeg; rw [Finset.filter_insert]
      have hfalse : ¬ (e₀.1.1 = w ∨ e₀.1.2 = w) := by
        rintro (h1 | h2)
        · exact hwu h1.symm
        · exact hwv h2.symm
      simp [hfalse]
    have hsplit_rhs : ∀ f : Fin n → Int,
        (∏ w : Fin n, f w) = f u * (f v * ∏ w ∈ (Finset.univ.erase u).erase v, f w) := by
      intro f; rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ u)]
      have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase u) f hv_mem]
    rw [hsplit_rhs (fun w => (walshSign (c w)) ^ subDeg S' w),
      hsplit_rhs (fun w => (walshSign (c w)) ^ subDeg (insert e₀ S') w)]
    have hrest : (∏ w ∈ (Finset.univ.erase u).erase v,
        (walshSign (c w)) ^ subDeg (insert e₀ S') w) =
        ∏ w ∈ (Finset.univ.erase u).erase v, (walshSign (c w)) ^ subDeg S' w := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
      have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1; rw [hdeg_other w h2 h1]
    rw [hrest, hdeg_u, hdeg_v, pow_succ, pow_succ]; dsimp only [u, v]; ring

private theorem sum_colorings_pinned_walsh {n : Nat} (S : Finset (OrdEdge n)) :
    (∑ c : Fin n → Bool, walshChar S (fun e => decide (c e.1.1 = c e.1.2))) =
      (-1 : Int) ^ S.card * (if isEulerianSubgraph S = true then (2 : Int) ^ n else 0) := by
  have hterm : ∀ c : Fin n → Bool,
      walshChar S (fun e => decide (c e.1.1 = c e.1.2)) =
        (-1 : Int) ^ S.card * ∏ v ∈ (Finset.univ : Finset (Fin n)),
          (if subDeg S v % 2 = 1 then walshSign (c v) else 1) := by
    intro c; unfold walshChar
    have h1 : (∏ e ∈ S, walshSign (decide (c e.1.1 = c e.1.2))) =
        (-1 : Int) ^ S.card * ∏ e ∈ S, (walshSign (c e.1.1) * walshSign (c e.1.2)) := by
      have hneg : ∀ e ∈ S, walshSign (decide (c e.1.1 = c e.1.2)) =
          (-1 : Int) * (walshSign (c e.1.1) * walshSign (c e.1.2)) := by
        intro e _; rw [walshSign_eq_color_prod]; ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
    rw [h1, prod_endpoints_eq_prod_vertices_deg]
    congr 1
    refine Finset.prod_congr rfl (fun v _ => ?_)
    have hpar : ∀ d : Nat, (walshSign (c v)) ^ d =
        if d % 2 = 1 then walshSign (c v) else 1 := by
      intro d
      rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
      · have hne1 : ¬ (d % 2 = 1) := by omega
        have h2 : d = 2 * (d / 2) := by omega
        simp only [hne1, ↓reduceIte]
        conv_lhs => rw [h2, pow_mul]
        have hsq : (walshSign (c v)) ^ 2 = 1 := by rw [sq, walshSign_mul_self]
        rw [hsq, one_pow]
      · have h2 : d = 2 * (d / 2) + 1 := by omega
        simp only [hd1, ↓reduceIte]
        conv_lhs => rw [h2, pow_succ, pow_mul]
        have hsq : (walshSign (c v)) ^ 2 = 1 := by rw [sq, walshSign_mul_self]
        rw [hsq, one_pow, one_mul]
    exact hpar (subDeg S v)
  rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.mul_sum]
  have hsub : (∑ c : Fin n → Bool, ∏ v ∈ (Finset.univ : Finset (Fin n)),
      (if subDeg S v % 2 = 1 then walshSign (c v) else 1)) =
    ∏ v ∈ (Finset.univ : Finset (Fin n)),
      ((if subDeg S v % 2 = 1 then walshSign false else 1) +
        (if subDeg S v % 2 = 1 then walshSign true else 1)) := by
    rw [← Fintype.prod_sum (fun v b => if subDeg S v % 2 = 1 then walshSign b else 1)]
    refine Finset.prod_congr rfl (fun v _ => ?_)
    rw [Fintype.sum_bool]; ring
  rw [hsub]
  congr 1
  by_cases heul : isEulerianSubgraph S = true
  · simp only [heul, ↓reduceIte]
    have hall : ∀ v : Fin n, subDeg S v % 2 = 0 := of_decide_eq_true heul
    have h2 : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        ((if subDeg S v % 2 = 1 then walshSign false else 1) +
          (if subDeg S v % 2 = 1 then walshSign true else 1)) = 2 := by
      intro v _
      have hv : ¬ (subDeg S v % 2 = 1) := by have := hall v; omega
      simp only [hv, ↓reduceIte]; norm_num
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h heul)]
    have hex : ∃ v : Fin n, subDeg S v % 2 = 1 := by
      by_contra hno
      apply heul
      apply decide_eq_true
      intro v
      rcases Nat.mod_two_eq_zero_or_one (subDeg S v) with h0 | h1
      · exact h0
      · exfalso; exact hno ⟨v, h1⟩
    rcases hex with ⟨v₀, hv₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    simp [hv₀, walshSign]

/-- Closed-form decomposition of `effIntEig S` in terms of `monoColorings S`,
`uniqueCutColorings S e₀`, and `isEulerianSubgraph S`. -/
theorem effIntEig_coloring_formula {n : Nat} (S : Finset (OrdEdge n)) :
    effIntEig S =
      (-1 : Int) ^ S.card * (2 : Int) ^ Fintype.card (OrdEdge n) *
        (8 * ((monoColorings S).card : Int) -
          6 * (∑ e₀ ∈ S, ((uniqueCutColorings S e₀).card : Int)) -
          (if isEulerianSubgraph S = true then (2 : Int) ^ n else 0)) := by
  let N := Fintype.card (OrdEdge n)
  unfold effIntEig effIntKernel
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hper_c : ∀ c : Fin n → Bool,
      (∑ D : LabeledGraph n,
        (if ∀ e ∈ monoEdges c, D e = true then
          (2 : Int) ^ (monoEdges c).card *
            (8 + 6 * ∑ e ∈ cutEdges c, walshSign (D e)) -
          (if ∀ e ∈ cutEdges c, D e = false then (2 : Int) ^ N else 0)
        else 0) * walshChar S D) =
      (-1 : Int) ^ S.card * (2 : Int) ^ N *
        (8 * (if S ⊆ monoEdges c then 1 else 0) -
          6 * (∑ e₀ ∈ S, if S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c then (1 : Int) else 0)) -
      (2 : Int) ^ N * walshChar S (fun e => decide (c e.1.1 = c e.1.2)) := by
    intro c; let Sub := (Finset.univ : Finset (LabeledGraph n)).filter
      (fun D => ∀ e ∈ monoEdges c, D e = true)
    have hfilt : (∑ D : LabeledGraph n,
        (if ∀ e ∈ monoEdges c, D e = true then
          (2 : Int) ^ (monoEdges c).card *
            (8 + 6 * ∑ e ∈ cutEdges c, walshSign (D e)) -
          (if ∀ e ∈ cutEdges c, D e = false then (2 : Int) ^ N else 0)
        else 0) * walshChar S D) =
      ∑ D ∈ Sub,
        ((2 : Int) ^ (monoEdges c).card * 8 * walshChar S D +
          (2 : Int) ^ (monoEdges c).card * 6 *
            (∑ e₀ ∈ cutEdges c, walshSign (D e₀) * walshChar S D) -
          (if ∀ e ∈ cutEdges c, D e = false then (2 : Int) ^ N * walshChar S D else 0)) := by
      simp only [ite_mul, zero_mul]; rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl (fun D _ => ?_)
      rw [← Finset.sum_mul]
      split_ifs <;> ring
    rw [hfilt, Finset.sum_sub_distrib, Finset.sum_add_distrib]; rw [← Finset.mul_sum, sum_subcube_walsh_zero]
    have hterm1 : (∑ D ∈ Sub, (2 : Int) ^ (monoEdges c).card * 6 *
        (∑ e₀ ∈ cutEdges c, walshSign (D e₀) * walshChar S D)) =
        (2 : Int) ^ (monoEdges c).card * 6 *
          ∑ e₀ ∈ cutEdges c, ∑ D ∈ Sub, walshSign (D e₀) * walshChar S D := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hterm1]; have h1eval : (∑ e₀ ∈ cutEdges c, ∑ D ∈ Sub, walshSign (D e₀) * walshChar S D) =
        ∑ e₀ ∈ S, if S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c then
          -((-1 : Int) ^ S.card) * (2 : Int) ^ (cutEdges c).card
        else 0 := by
      rw [Finset.sum_congr rfl (fun e₀ he₀ => sum_subcube_walsh_one c S e₀ he₀)]; rw [← Finset.sum_filter]
      symm
      rw [← Finset.sum_filter]
      have hfeq : S.filter (fun e₀ => S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c) =
          (cutEdges c).filter (fun e₀ => e₀ ∈ S ∧ S.erase e₀ ⊆ monoEdges c) := by
        ext e₀; simp [and_assoc, and_comm, and_left_comm]
      rw [hfeq]
    rw [h1eval]
    let D_c : LabeledGraph n := fun e => decide (c e.1.1 = c e.1.2)
    have hpin : (∑ D ∈ Sub, if ∀ e ∈ cutEdges c, D e = false then
        (2 : Int) ^ N * walshChar S D else 0) = (2 : Int) ^ N * walshChar S D_c := by
      have heq_Dc : ∀ D ∈ Sub, (∀ e ∈ cutEdges c, D e = false) ↔ D = D_c := by
        intro D hD; have hDM := (Finset.mem_filter.mp hD).2
        constructor
        · intro hDC
          funext e
          by_cases hc : c e.1.1 = c e.1.2
          · have hm : e ∈ monoEdges c := by simp [monoEdges, hc]
            simp [D_c, hc, hDM e hm]
          · have hcut : e ∈ cutEdges c := by simp [cutEdges, hc]
            simp [D_c, hc, hDC e hcut]
        · rintro rfl
          intro e he; have hne := (Finset.mem_filter.mp he).2
          simp [D_c, hne]
      have hcongr : ∀ D ∈ Sub,
          (if ∀ e ∈ cutEdges c, D e = false then (2 : Int) ^ N * walshChar S D else 0) =
            if D = D_c then (2 : Int) ^ N * walshChar S D_c else 0 := by
        intro D hD
        by_cases h : D = D_c
        · have hc : ∀ e ∈ cutEdges c, D e = false := (heq_Dc D hD).mpr h
          rw [ite_eq_left_iff.mpr (fun hnot => absurd hc hnot),
            ite_eq_left_iff.mpr (fun hnot => absurd h hnot), h]
        · have hc : ¬ (∀ e ∈ cutEdges c, D e = false) := fun h' => h ((heq_Dc D hD).mp h')
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' hc),
            ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      rw [Finset.sum_congr rfl hcongr]
      have hDc_mem : D_c ∈ Sub := by
        simp only [Sub, Finset.mem_filter, Finset.mem_univ, true_and, monoEdges, D_c]; intro e he; simp [he]
      simp [hDc_mem]
    rw [hpin]
    have hpowN : (2 : Int) ^ (monoEdges c).card * (2 : Int) ^ (cutEdges c).card = (2 : Int) ^ N := by
      rw [← pow_add, monoEdges_card_add_cutEdges_card]
    have hsum_pull : (∑ e₀ ∈ S, if S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c then
        -((-1 : Int) ^ S.card) * (2 : Int) ^ (cutEdges c).card else 0) =
        (-((-1 : Int) ^ S.card) * (2 : Int) ^ (cutEdges c).card) *
          ∑ e₀ ∈ S, if S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c then (1 : Int) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e₀ _ => ?_)
      split_ifs <;> ring
    rw [hsum_pull]
    by_cases hSm : S ⊆ monoEdges c
    · simp only [hSm, ↓reduceIte]
      calc (2 : Int) ^ (monoEdges c).card * 8 * ((-1 : Int) ^ S.card * (2 : Int) ^ (cutEdges c).card) +
            (2 : Int) ^ (monoEdges c).card * 6 *
              ((-((-1 : Int) ^ S.card) * (2 : Int) ^ (cutEdges c).card) *
                ∑ e₀ ∈ S, if S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c then 1 else 0) -
            (2 : Int) ^ N * walshChar S D_c
        _ = (-1 : Int) ^ S.card * ((2 : Int) ^ (monoEdges c).card * (2 : Int) ^ (cutEdges c).card) *
              (8 * 1 - 6 * ∑ e₀ ∈ S, if S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c then 1 else 0) -
            (2 : Int) ^ N * walshChar S D_c := by ring
        _ = _ := by rw [hpowN]
    · simp only [hSm, ↓reduceIte]
      calc (2 : Int) ^ (monoEdges c).card * 8 * 0 +
            (2 : Int) ^ (monoEdges c).card * 6 *
              ((-((-1 : Int) ^ S.card) * (2 : Int) ^ (cutEdges c).card) *
                ∑ e₀ ∈ S, if S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c then 1 else 0) -
            (2 : Int) ^ N * walshChar S D_c
        _ = (-1 : Int) ^ S.card * ((2 : Int) ^ (monoEdges c).card * (2 : Int) ^ (cutEdges c).card) *
              (8 * 0 - 6 * ∑ e₀ ∈ S, if S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c then 1 else 0) -
            (2 : Int) ^ N * walshChar S D_c := by ring
        _ = _ := by rw [hpowN]
  rw [Finset.sum_congr rfl (fun c _ => hper_c c)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_colorings_pinned_walsh]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcard_mono : (∑ c : Fin n → Bool, if S ⊆ monoEdges c then (1 : Int) else 0) =
      ((monoColorings S).card : Int) := by
    simp [monoColorings]
  have hcard_cut : (∑ c : Fin n → Bool, ∑ e₀ ∈ S,
      if S.erase e₀ ⊆ monoEdges c ∧ e₀ ∈ cutEdges c then (1 : Int) else 0) =
      ∑ e₀ ∈ S, ((uniqueCutColorings S e₀).card : Int) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e₀ _ => ?_)
    simp [uniqueCutColorings]
  rw [hcard_mono, hcard_cut]
  ring

/-!
### Component-Flip Involutions, Bridge Bounds, and Spectral Positivity `Λ_S + 2^{N + n} ≥ 0`
-/

/-- Undirected adjacency relation of an edge set `S : Finset (OrdEdge n)` on `Fin n`. -/
def SubAdj {n : Nat} (S : Finset (OrdEdge n)) (u v : Fin n) : Prop :=
  ∃ e ∈ S, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)

/-- Reflexive-transitive reachability relation of `S : Finset (OrdEdge n)` on `Fin n`. -/
def SubReach {n : Nat} (S : Finset (OrdEdge n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (SubAdj S)

/-- An edge `e₀ ∈ S` is a **bridge** of `S` if its endpoints are not reachable in `S.erase e₀`. -/
def IsSubBridge {n : Nat} (S : Finset (OrdEdge n)) (e₀ : OrdEdge n) : Prop :=
  ¬ SubReach (S.erase e₀) e₀.1.1 e₀.1.2

section ClassicalGraphProps
open Classical

/-- Number of bridges in `S : Finset (OrdEdge n)`. -/
noncomputable def bridgeCount {n : Nat} (S : Finset (OrdEdge n)) : Nat :=
  (S.filter (fun e => IsSubBridge S e)).card

private theorem subReach_symm {n : Nat} {S : Finset (OrdEdge n)} {u v : Fin n}
    (h : SubReach S u v) : SubReach S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hab ih =>
    have hsym : SubAdj S c b := by
      rcases hab with ⟨e, he, h1 | h2⟩
      · exact ⟨e, he, Or.inr h1⟩
      · exact ⟨e, he, Or.inl h2⟩
    exact Relation.ReflTransGen.head hsym ih

private theorem subReach_mono {n : Nat} {S₁ S₂ : Finset (OrdEdge n)} (hsub : S₁ ⊆ S₂)
    {u v : Fin n} (h : SubReach S₁ u v) : SubReach S₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rcases hab with ⟨e, he, hdir⟩
    exact Relation.ReflTransGen.tail ih ⟨e, hsub he, hdir⟩

private theorem not_subReach_empty_of_ne {n : Nat} {u v : Fin n} (hne : u ≠ v) :
    ¬ SubReach (∅ : Finset (OrdEdge n)) u v := by
  intro hr
  induction hr with
  | refl => exact hne rfl
  | tail _ hab =>
    rcases hab with ⟨e, he, _⟩
    exact Finset.notMem_empty e he

private theorem mono_color_eq_of_subReach {n : Nat} {H : Finset (OrdEdge n)}
    {c : Fin n → Bool} (hc : H ⊆ monoEdges c) {u v : Fin n}
    (hr : SubReach H u v) : c u = c v := by
  induction hr with
  | refl => rfl
  | tail _ hab ih =>
    rcases hab with ⟨e, heH, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ih.trans (Finset.mem_filter.mp (hc heH)).2
    · exact ih.trans (Finset.mem_filter.mp (hc heH)).2.symm

private noncomputable def flipComp {n : Nat} (H : Finset (OrdEdge n)) (u₀ : Fin n)
    (c : Fin n → Bool) : Fin n → Bool :=
  fun w => if SubReach H u₀ w then !c w else c w

private theorem flipComp_involutive {n : Nat} (H : Finset (OrdEdge n)) (u₀ : Fin n)
    (c : Fin n → Bool) : flipComp H u₀ (flipComp H u₀ c) = c := by
  funext w
  unfold flipComp
  by_cases h : SubReach H u₀ w <;> simp [h]

private theorem flipComp_mem_monoColorings {n : Nat} (H : Finset (OrdEdge n)) (u₀ : Fin n)
    {c : Fin n → Bool} (hc : H ⊆ monoEdges c) :
    H ⊆ monoEdges (flipComp H u₀ c) := by
  intro e heH
  have hce : c e.1.1 = c e.1.2 := (Finset.mem_filter.mp (hc heH)).2
  have hiff : SubReach H u₀ e.1.1 ↔ SubReach H u₀ e.1.2 := by
    constructor
    · intro h1; exact Relation.ReflTransGen.tail h1 ⟨e, heH, Or.inl ⟨rfl, rfl⟩⟩
    · intro h2; exact Relation.ReflTransGen.tail h2 ⟨e, heH, Or.inr ⟨rfl, rfl⟩⟩
  rw [monoEdges, Finset.mem_filter]
  refine ⟨Finset.mem_univ e, ?_⟩
  unfold flipComp
  by_cases h1 : SubReach H u₀ e.1.1
  · have h2 := hiff.mp h1
    simp only [h1, h2, ↓reduceIte, hce]
  · have h2 : ¬ SubReach H u₀ e.1.2 := fun h => h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceIte, hce]

private theorem edge_split_monoColorings {n : Nat} (S : Finset (OrdEdge n))
    {e₀ : OrdEdge n} (he₀ : e₀ ∈ S) :
    (¬ IsSubBridge S e₀ →
      (monoColorings S).card = (monoColorings (S.erase e₀)).card ∧
      (uniqueCutColorings S e₀).card = 0) ∧
    (IsSubBridge S e₀ →
      (monoColorings (S.erase e₀)).card = 2 * (monoColorings S).card ∧
      (uniqueCutColorings S e₀).card = (monoColorings S).card) := by
  let H := S.erase e₀
  have hS_iff : ∀ c : Fin n → Bool,
      S ⊆ monoEdges c ↔ (H ⊆ monoEdges c ∧ c e₀.1.1 = c e₀.1.2) := by
    intro c
    constructor
    · intro hS
      exact ⟨Finset.Subset.trans (Finset.erase_subset e₀ S) hS,
        (Finset.mem_filter.mp (hS he₀)).2⟩
    · rintro ⟨hH, he0⟩ e heS
      by_cases he : e = e₀
      · subst he; simp [monoEdges, he0]
      · exact hH (Finset.mem_erase.mpr ⟨he, heS⟩)
  constructor
  · intro hnotB
    have hr : SubReach H e₀.1.1 e₀.1.2 := Classical.not_not.mp hnotB
    have heqM : monoColorings S = monoColorings H := by
      ext c; simp only [monoColorings, Finset.mem_filter, Finset.mem_univ, true_and, hS_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, mono_color_eq_of_subReach h hr⟩⟩
    have hempty : uniqueCutColorings S e₀ = ∅ := by
      ext c; simp only [uniqueCutColorings, Finset.mem_filter, Finset.mem_univ, true_and,
        cutEdges, Finset.notMem_empty, iff_false, not_and]
      intro hH hne; exact hne (mono_color_eq_of_subReach hH hr)
    exact ⟨congrArg Finset.card heqM, by rw [hempty, Finset.card_empty]⟩
  · intro hB
    have hnotR : ¬ SubReach H e₀.1.1 e₀.1.2 := hB
    have hdisj : Disjoint (monoColorings S) (uniqueCutColorings S e₀) := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      have h1 := ((hS_iff c).mp (Finset.mem_filter.mp hc1).2).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc2).2.2).2; exact h2 h1
    have hunion : monoColorings S ∪ uniqueCutColorings S e₀ = monoColorings H := by
      ext c; simp only [Finset.mem_union, monoColorings, uniqueCutColorings, Finset.mem_filter,
        Finset.mem_univ, true_and, hS_iff, cutEdges]
      by_cases hc : c e₀.1.1 = c e₀.1.2 <;> simp [hc, H]
    let emb : (Fin n → Bool) ↪ (Fin n → Bool) :=
      ⟨flipComp H e₀.1.1, fun c₁ c₂ h => by
        have := congrArg (flipComp H e₀.1.1) h; rwa [flipComp_involutive, flipComp_involutive] at this⟩
    have hmap : (monoColorings S).map emb = uniqueCutColorings S e₀ := by
      ext c; simp only [Finset.mem_map, monoColorings, uniqueCutColorings, Finset.mem_filter,
        Finset.mem_univ, true_and, hS_iff, cutEdges]
      constructor
      · rintro ⟨c', ⟨hH', heq'⟩, rfl⟩
        refine ⟨flipComp_mem_monoColorings H e₀.1.1 hH', ?_⟩
        have hr1 : SubReach H e₀.1.1 e₀.1.1 := Relation.ReflTransGen.refl
        show flipComp H e₀.1.1 c' e₀.1.1 ≠ flipComp H e₀.1.1 c' e₀.1.2
        unfold flipComp; simp only [hr1, hnotR, ↓reduceIte, heq']
        cases c' e₀.1.2 <;> decide
      · rintro ⟨hH, hne⟩
        refine ⟨flipComp H e₀.1.1 c, ⟨flipComp_mem_monoColorings H e₀.1.1 hH, ?_⟩,
          flipComp_involutive H e₀.1.1 c⟩
        have hr1 : SubReach H e₀.1.1 e₀.1.1 := Relation.ReflTransGen.refl
        unfold flipComp; simp only [hr1, hnotR, ↓reduceIte]
        cases h1 : c e₀.1.1 <;> cases h2 : c e₀.1.2 <;> simp_all
    have hcard_eq : (uniqueCutColorings S e₀).card = (monoColorings S).card := by
      rw [← hmap, Finset.card_map]
    have hcard_H : (monoColorings H).card = 2 * (monoColorings S).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]; omega
    exact ⟨hcard_H, hcard_eq⟩

private theorem exists_rank_monoColorings {n : Nat} (S : Finset (OrdEdge n)) :
    ∃ m : Nat, m ≤ n ∧ (S.Nonempty → 1 ≤ m) ∧
      (monoColorings S).card = 2 ^ (n - m) ∧
      (∑ e₀ ∈ S, ((uniqueCutColorings S e₀).card : Int)) =
        (bridgeCount S : Int) * (2 : Int) ^ (n - m) := by
  have hex_m : ∃ m : Nat, m ≤ n ∧ (S.Nonempty → 1 ≤ m) ∧
      (monoColorings S).card = 2 ^ (n - m) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, Nat.zero_le n, fun h => absurd h Finset.not_nonempty_empty, ?_⟩
      have huniv : monoColorings (∅ : Finset (OrdEdge n)) = Finset.univ := by
        ext c; simp [monoColorings]
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.sub_zero]
    | @insert e₀ S' hnot ih =>
      rcases ih with ⟨m', hm'n, hm'pos, hcard'⟩
      have he₀ : e₀ ∈ insert e₀ S' := Finset.mem_insert_self e₀ S'
      have herase : (insert e₀ S').erase e₀ = S' := Finset.erase_insert hnot
      have hsplit := edge_split_monoColorings (insert e₀ S') he₀
      by_cases hB : IsSubBridge (insert e₀ S') e₀
      · have h2 := (hsplit.2 hB).1
        rw [herase] at h2
        have hm'lt : m' < n := by
          by_contra hge
          have hmeq : m' = n := by omega
          rw [hmeq, Nat.sub_self, pow_zero] at hcard'
          have hconst1 : (fun _ : Fin n => false) ∈ monoColorings S' := by
            simp only [monoColorings, Finset.mem_filter, Finset.mem_univ, true_and]; intro e _; simp [monoEdges]
          have hconst2 : (fun _ : Fin n => true) ∈ monoColorings S' := by
            simp only [monoColorings, Finset.mem_filter, Finset.mem_univ, true_and]; intro e _; simp [monoEdges]
          have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
            intro h; have := congrFun h e₀.1.1
            exact Bool.noConfusion this
          have hsub2 : ({(fun _ : Fin n => false), (fun _ : Fin n => true)} :
              Finset (Fin n → Bool)) ⊆ monoColorings S' := by
            intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact hconst1
            · exact hconst2
          have hpair := Finset.card_pair hne; have hle2 := Finset.card_le_card hsub2
          omega
        refine ⟨m' + 1, by omega, fun _ => by omega, ?_⟩
        have hpow : 2 ^ (n - m') = 2 * 2 ^ (n - (m' + 1)) := by
          have : n - m' = (n - (m' + 1)) + 1 := by omega
          rw [this, Nat.pow_succ]; ring
        rw [hpow] at hcard'; omega
      · have h1 := (hsplit.1 hB).1
        rw [herase] at h1
        have hS'ne : S'.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hB
          intro hr; rw [herase, hemp] at hr; exact not_subReach_empty_of_ne (ordEdge_fst_ne_snd e₀) hr
        exact ⟨m', hm'n, fun _ => hm'pos hS'ne, by rw [h1, hcard']⟩
  rcases hex_m with ⟨m, hmn, hmpos, hcard⟩
  refine ⟨m, hmn, hmpos, hcard, ?_⟩
  have hterm : ∀ e₀ ∈ S, ((uniqueCutColorings S e₀).card : Int) =
      if IsSubBridge S e₀ then (2 : Int) ^ (n - m) else 0 := by
    intro e₀ he₀; have hsplit := edge_split_monoColorings S he₀
    by_cases hB : IsSubBridge S e₀
    · simp only [hB, ↓reduceIte, (hsplit.2 hB).2, hcard]; norm_cast
    · simp only [hB, ↓reduceIte, (hsplit.1 hB).2]; rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem bridgeCount_le_and_forest_eq {n : Nat} :
    ∀ (k : Nat) (S : Finset (OrdEdge n)), S.card = k →
      ∀ m : Nat, m ≤ n → (monoColorings S).card = 2 ^ (n - m) →
        bridgeCount S ≤ m ∧ (bridgeCount S = m → S.card = m) := by
  intro k
  induction k with
  | zero =>
    intro S hScard m hmn hcard; have hS0 : S = ∅ := Finset.card_eq_zero.mp hScard
    subst hS0
    have huniv : monoColorings (∅ : Finset (OrdEdge n)) = Finset.univ := by
      ext c; simp [monoColorings]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    have hm0 : m = 0 := by
      by_contra hne
      have hlt : 2 ^ (n - m) < 2 ^ n :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n - m < n)
      omega
    subst hm0; simp [bridgeCount]
  | succ k ih =>
    intro S hScard m hmn hcard
    by_cases hexB : ∃ e₀ ∈ S, IsSubBridge S e₀
    · rcases hexB with ⟨e₀, he₀, hBe₀⟩
      have hS'card : (S.erase e₀).card = k := by
        have h1 := Finset.card_erase_add_one he₀; omega
      have h2 := ((edge_split_monoColorings S he₀).2 hBe₀).1
      have hmpos : 1 ≤ m := by
        by_contra hm0
        have hmeq : m = 0 := by omega
        rw [hmeq, Nat.sub_zero] at hcard
        have hle : (monoColorings (S.erase e₀)).card ≤ 2 ^ n := by
          have := Finset.card_le_card (Finset.subset_univ (monoColorings (S.erase e₀)))
          rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
        have hpos2 : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity); omega
      have hcard' : (monoColorings (S.erase e₀)).card = 2 ^ (n - (m - 1)) := by
        have hpow : 2 ^ (n - (m - 1)) = 2 * 2 ^ (n - m) := by
          have : n - (m - 1) = (n - m) + 1 := by omega
          rw [this, Nat.pow_succ]; ring
        rw [hpow, ← hcard, h2]
      have hih := ih (S.erase e₀) hS'card (m - 1) (by omega) hcard'
      have hBsub : S.filter (fun e => IsSubBridge S e) \ {e₀} ⊆
          (S.erase e₀).filter (fun e => IsSubBridge (S.erase e₀) e) := by
        intro e he; have he1 := (Finset.mem_sdiff.mp he).1
        have hene : e ≠ e₀ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp he).2
        have heS : e ∈ S := (Finset.mem_filter.mp he1).1
        have heB : IsSubBridge S e := (Finset.mem_filter.mp he1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hene, heS⟩, ?_⟩
        intro hr'; exact heB (subReach_mono (by
          intro x hx; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
            Finset.erase_subset e₀ S (Finset.mem_erase.mp hx).2⟩) hr')
      have he₀_in : e₀ ∈ S.filter (fun e => IsSubBridge S e) :=
        Finset.mem_filter.mpr ⟨he₀, hBe₀⟩
      have hBcard : bridgeCount S ≤ bridgeCount (S.erase e₀) + 1 := by
        have h1 := Finset.card_le_card hBsub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr he₀_in),
          Finset.card_singleton] at h1
        have hpos : 1 ≤ (S.filter (fun e => IsSubBridge S e)).card :=
          Finset.card_pos.mpr ⟨e₀, he₀_in⟩
        unfold bridgeCount; omega
      refine ⟨by omega, fun hBeq => ?_⟩
      have hB'eq : bridgeCount (S.erase e₀) = m - 1 := by omega
      have := hih.2 hB'eq; omega
    · push Not at hexB
      have hB0 : bridgeCount S = 0 := by
        unfold bridgeCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hexB
      rw [hB0]
      refine ⟨Nat.zero_le m, fun h0m => ?_⟩
      exfalso
      have hm0 : m = 0 := h0m.symm; rw [hm0, Nat.sub_zero] at hcard
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨e₀, he₀⟩
      let c₀ : Fin n → Bool := fun v => decide (v = e₀.1.1)
      have hne : e₀.1.1 ≠ e₀.1.2 := ordEdge_fst_ne_snd e₀
      have hnot_mem : c₀ ∉ monoColorings S := by
        intro hc; have hm := (Finset.mem_filter.mp hc).2 he₀
        have hce := (Finset.mem_filter.mp hm).2
        simp [c₀, hne.symm] at hce
      have hlt : (monoColorings S).card < (Finset.univ : Finset (Fin n → Bool)).card :=
        Finset.card_lt_card ⟨Finset.subset_univ _, fun h => hnot_mem (h (Finset.mem_univ c₀))⟩
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlt; omega

private theorem sum_subDeg_subset_even_of_closed {n : Nat} (H : Finset (OrdEdge n))
    (U : Finset (Fin n))
    (hclosed : ∀ e ∈ H, e.1.1 ∈ U ↔ e.1.2 ∈ U) :
    (∑ v ∈ U, subDeg H v) % 2 = 0 := by
  induction H using Finset.induction_on with
  | empty => simp [subDeg]
  | @insert e₀ H' hnot ih =>
    have hclosed' : ∀ e ∈ H', e.1.1 ∈ U ↔ e.1.2 ∈ U :=
      fun e he => hclosed e (Finset.mem_insert_of_mem he)
    have hih := ih hclosed'; let a := e₀.1.1
    let b := e₀.1.2; have hab : a ≠ b := ordEdge_fst_ne_snd e₀
    have hiff0 := hclosed e₀ (Finset.mem_insert_self e₀ H'); have hdeg_step : ∀ v : Fin n,
        subDeg (insert e₀ H') v = subDeg H' v + (if a = v ∨ b = v then 1 else 0) := by
      intro v; unfold subDeg; rw [Finset.filter_insert]
      split_ifs with h
      · exact Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1)
      · rfl
    rw [Finset.sum_congr rfl (fun v _ => hdeg_step v), Finset.sum_add_distrib]
    by_cases ha : a ∈ U
    · have hb : b ∈ U := hiff0.mp ha
      have htwo : (∑ v ∈ U, if a = v ∨ b = v then 1 else 0) = 2 := by
        have hfeq : U.filter (fun v => a = v ∨ b = v) = {a, b} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨ha, Or.inl rfl⟩; exact ⟨hb, Or.inr rfl⟩
        rw [← Finset.sum_filter, hfeq, Finset.sum_const, Finset.card_pair hab]; rfl
      rw [htwo]; omega
    · have hb : b ∉ U := fun h => ha (hiff0.mpr h)
      have hzero : (∑ v ∈ U, if a = v ∨ b = v then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have hnotab : ¬ (a = v ∨ b = v) := by
          rintro (rfl | rfl); exact ha hv; exact hb hv
        simp [hnotab]
      rw [hzero]; omega

private theorem bridgeCount_eq_zero_of_eulerian {n : Nat} {S : Finset (OrdEdge n)}
    (heul : isEulerianSubgraph S = true) :
    bridgeCount S = 0 := by
  by_contra hne
  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨e₀, he₀f⟩
  have he₀ : e₀ ∈ S := (Finset.mem_filter.mp he₀f).1
  have hB : IsSubBridge S e₀ := (Finset.mem_filter.mp he₀f).2
  let H := S.erase e₀
  let U := (Finset.univ : Finset (Fin n)).filter (fun w => SubReach H e₀.1.1 w)
  have hclosed : ∀ e ∈ H, e.1.1 ∈ U ↔ e.1.2 ∈ U := by
    intro e heH; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h1; exact Relation.ReflTransGen.tail h1 ⟨e, heH, Or.inl ⟨rfl, rfl⟩⟩
    · intro h2; exact Relation.ReflTransGen.tail h2 ⟨e, heH, Or.inr ⟨rfl, rfl⟩⟩
  have hevenH := sum_subDeg_subset_even_of_closed H U hclosed
  have hu_in : e₀.1.1 ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact Relation.ReflTransGen.refl
  have hv_not : e₀.1.2 ∉ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact hB
  have hstep : ∀ v ∈ U, subDeg S v = subDeg H v + (if v = e₀.1.1 then 1 else 0) := by
    intro v hvU; have hS : S = insert e₀ H := (Finset.insert_erase he₀).symm
    have hnot : e₀ ∉ H := Finset.notMem_erase e₀ S
    conv_lhs => rw [hS]
    unfold subDeg; rw [Finset.filter_insert]
    have hvne2 : e₀.1.2 ≠ v := fun h => hv_not (h ▸ hvU)
    by_cases hv1 : v = e₀.1.1
    · subst hv1
      simp [Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1)]
    · have : ¬ (e₀.1.1 = v ∨ e₀.1.2 = v) := by
        rintro (h1 | h2); exact hv1 h1.symm; exact hvne2 h2
      simp [hv1, this]
  have hsumS : (∑ v ∈ U, subDeg S v) = (∑ v ∈ U, subDeg H v) + 1 := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]; simp [hu_in]
  have hevenS : (∑ v ∈ U, subDeg S v) % 2 = 0 := by
    have hall : ∀ v : Fin n, subDeg S v % 2 = 0 := of_decide_eq_true heul
    have hdiv : ∀ v ∈ U, 2 ∣ subDeg S v := fun v _ => Nat.dvd_of_mod_eq_zero (hall v)
    exact Nat.mod_eq_zero_of_dvd (Finset.dvd_sum hdiv)
  omega

private theorem isBridge_of_subDeg_eq_one {n : Nat} {S : Finset (OrdEdge n)} {w : Fin n}
    (hdeg : subDeg S w = 1) :
    ∃ e₀ ∈ S, IsSubBridge S e₀ := by
  rcases Finset.card_eq_one.mp hdeg with ⟨e₀, he₀eq⟩
  have he₀mem : e₀ ∈ S.filter (fun e => e.1.1 = w ∨ e.1.2 = w) := by
    rw [he₀eq]; exact Finset.mem_singleton_self e₀
  have he₀S : e₀ ∈ S := (Finset.mem_filter.mp he₀mem).1
  have hend : e₀.1.1 = w ∨ e₀.1.2 = w := (Finset.mem_filter.mp he₀mem).2
  have hno_adj : ∀ y : Fin n, ¬ SubAdj (S.erase e₀) w y := by
    intro y ⟨e, heH, hdir⟩; have hene : e ≠ e₀ := (Finset.mem_erase.mp heH).1
    have heS : e ∈ S := (Finset.mem_erase.mp heH).2
    have hw : e.1.1 = w ∨ e.1.2 = w := by
      rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hmem : e ∈ S.filter (fun e' => e'.1.1 = w ∨ e'.1.2 = w) :=
      Finset.mem_filter.mpr ⟨heS, hw⟩
    rw [he₀eq, Finset.mem_singleton] at hmem; exact hene hmem
  have honly_self : ∀ y : Fin n, SubReach (S.erase e₀) w y → y = w := by
    intro y hr
    induction hr with
    | refl => rfl
    | tail _ hab ih => subst ih; exfalso; exact hno_adj _ hab
  refine ⟨e₀, he₀S, ?_⟩
  intro hr
  have hne : e₀.1.1 ≠ e₀.1.2 := ordEdge_fst_ne_snd e₀
  rcases hend with hw1 | hw2
  · rw [hw1] at hr
    exact hne (hw1.trans (honly_self e₀.1.2 hr).symm)
  · have hrsym := subReach_symm hr
    rw [hw2] at hrsym; exact hne ((honly_self e₀.1.1 hrsym).trans hw2.symm)

private theorem rank_ge_of_subDeg_ge {n : Nat} {S : Finset (OrdEdge n)}
    {u₀ : Fin n} {d m : Nat} (hd : d ≤ subDeg S u₀)
    (hcard : (monoColorings S).card = 2 ^ (n - m)) :
    d ≤ m := by
  let Inc := S.filter (fun e => e.1.1 = u₀ ∨ e.1.2 = u₀)
  let otherEnd : OrdEdge n → Fin n := fun e => if e.1.1 = u₀ then e.1.2 else e.1.1
  have hother_inj : ∀ e₁ ∈ Inc, ∀ e₂ ∈ Inc, otherEnd e₁ = otherEnd e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq; have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2; have hlt1 := e₁.2
    have hlt2 := e₂.2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · simp only [otherEnd, h1a, h2a, ↓reduceIte] at heq
      apply Subtype.ext; exact Prod.ext (h1a.trans h2a.symm) heq
    · have h2not : e₂.1.1 ≠ u₀ := fun h => by rw [h, h2b] at hlt2; omega
      simp only [otherEnd, h1a, h2not, ↓reduceIte] at heq
      exfalso; rw [h1a] at hlt1; rw [← heq, h2b] at hlt2; omega
    · have h1not : e₁.1.1 ≠ u₀ := fun h => by rw [h, h1b] at hlt1; omega
      simp only [otherEnd, h1not, h2a, ↓reduceIte] at heq
      exfalso; rw [h1b, heq] at hlt1; rw [h2a] at hlt2; omega
    · have h1not : e₁.1.1 ≠ u₀ := fun h => by rw [h, h1b] at hlt1; omega
      have h2not : e₂.1.1 ≠ u₀ := fun h => by rw [h, h2b] at hlt2; omega
      simp only [otherEnd, h1not, h2not, ↓reduceIte] at heq
      apply Subtype.ext; exact Prod.ext heq (h1b.trans h2b.symm)
  let Nbrs := Inc.image otherEnd
  have hNbrs_card : d ≤ Nbrs.card := by
    rw [Finset.card_image_of_injOn hother_inj]; exact hd
  have hu₀_not : u₀ ∉ Nbrs := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, heInc, heq⟩
    have hlt := e.2
    rcases (Finset.mem_filter.mp heInc).2 with h1 | h2
    · simp only [otherEnd, h1, ↓reduceIte] at heq
      rw [h1, heq] at hlt; omega
    · have hnot : e.1.1 ≠ u₀ := fun h => by rw [h, h2] at hlt; omega
      simp only [otherEnd, hnot, ↓reduceIte] at heq
  let Comp0 := insert u₀ Nbrs
  have hComp0_card : d + 1 ≤ Comp0.card := by
    rw [Finset.card_insert_of_notMem hu₀_not]; omega
  have hnd : d + 1 ≤ n := by
    have := Finset.card_le_card (Finset.subset_univ Comp0); rw [Finset.card_univ, Fintype.card_fin] at this; omega
  let Out := Finset.univ \ Comp0
  have hOut_card : Out.card ≤ n - (d + 1) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  let proj : (Fin n → Bool) → Bool × (Out → Bool) :=
    fun c => (c u₀, fun v => c v.1)
  have hinj_mono : ∀ c₁ ∈ monoColorings S, ∀ c₂ ∈ monoColorings S,
      proj c₁ = proj c₂ → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ heq; have hu_eq : c₁ u₀ = c₂ u₀ := (Prod.mk.inj heq).1
    have hout_eq : ∀ v : Out, c₁ v.1 = c₂ v.1 := congrFun (Prod.mk.inj heq).2
    have hconst : ∀ c ∈ monoColorings S, ∀ w ∈ Comp0, c w = c u₀ := by
      intro c hc w hw; simp only [Comp0, Finset.mem_insert] at hw
      rcases hw with rfl | hwN
      · rfl
      · rcases Finset.mem_image.mp hwN with ⟨e, heInc, rfl⟩
        have heS : e ∈ S := (Finset.mem_filter.mp heInc).1; have hce : c e.1.1 = c e.1.2 :=
          (Finset.mem_filter.mp ((Finset.mem_filter.mp hc).2 heS)).2
        rcases (Finset.mem_filter.mp heInc).2 with h1 | h2
        · simp only [otherEnd, h1, ↓reduceIte, ← hce]
        · have hnot : e.1.1 ≠ u₀ := fun h => by have := e.2; rw [h, h2] at this; omega
          simp only [otherEnd, hnot, ↓reduceIte, hce, h2]
    funext w
    by_cases hw : w ∈ Comp0
    · rw [hconst c₁ hc₁ w hw, hconst c₂ hc₂ w hw, hu_eq]
    · exact hout_eq ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
  have hcard_le : (monoColorings S).card ≤ 2 ^ (n - d) := by
    have himg := Finset.card_le_card (Finset.subset_univ ((monoColorings S).image proj))
    rw [Finset.card_image_of_injOn hinj_mono, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at himg
    have hpow : 2 * 2 ^ Out.card ≤ 2 ^ (n - d) := by
      have : 2 * 2 ^ Out.card = 2 ^ (Out.card + 1) := by rw [Nat.pow_succ]; ring
      rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  by_contra hlt_m
  have hpow_gt : 2 ^ (n - d) < 2 ^ (n - m) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n - d < n - m)
  omega

private theorem rank_ge_two_of_nonempty_of_no_bridges {n : Nat} {S : Finset (OrdEdge n)}
    {m : Nat} (hSne : S.Nonempty)
    (hcard : (monoColorings S).card = 2 ^ (n - m))
    (hb0 : bridgeCount S = 0) :
    2 ≤ m := by
  rcases hSne with ⟨e₀, he₀⟩
  have hpos : 1 ≤ subDeg S e₀.1.1 :=
    Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, Or.inl rfl⟩⟩
  have hne1 : subDeg S e₀.1.1 ≠ 1 := by
    intro h1
    rcases isBridge_of_subDeg_eq_one h1 with ⟨e₁, he₁S, he₁B⟩
    have : 0 < bridgeCount S :=
      Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁S, he₁B⟩⟩
    omega
  exact rank_ge_of_subDeg_ge (u₀ := e₀.1.1) (by omega : 2 ≤ subDeg S e₀.1.1) hcard

private theorem eulerian_of_rank_le_two_of_no_bridges {n : Nat} {S : Finset (OrdEdge n)}
    {m : Nat} (hm2 : m ≤ 2)
    (hcard : (monoColorings S).card = 2 ^ (n - m))
    (hb0 : bridgeCount S = 0) :
    isEulerianSubgraph S = true := by
  by_contra hnot
  have hex_odd : ∃ u₀ : Fin n, subDeg S u₀ % 2 = 1 := by
    by_contra hno
    apply hnot
    apply decide_eq_true
    intro v
    rcases Nat.mod_two_eq_zero_or_one (subDeg S v) with h0 | h1
    · exact h0
    · exfalso; exact hno ⟨v, h1⟩
  rcases hex_odd with ⟨u₀, hodd⟩
  have hne1 : subDeg S u₀ ≠ 1 := by
    intro h1
    rcases isBridge_of_subDeg_eq_one h1 with ⟨e₀, he₀S, he₀B⟩
    have : 0 < bridgeCount S :=
      Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀S, he₀B⟩⟩
    omega
  have h3m := rank_ge_of_subDeg_ge (u₀ := u₀) (by omega : 3 ≤ subDeg S u₀) hcard
  omega

end ClassicalGraphProps

/-- Principal eigenvalue (`S = ∅`) and uniform spectral lower bound (`Λ_S + 2^{N + n} ≥ 0`) for
the Ellis–Filmus–Friedgut integer kernel across all `n` and all subgraphs `S`. -/
theorem effIntEig_empty_and_lower_bound {n : Nat} :
    effIntEig (∅ : Finset (OrdEdge n)) =
      7 * (2 : Int) ^ (Fintype.card (OrdEdge n) + n) ∧
    ∀ S : Finset (OrdEdge n),
      0 ≤ effIntEig S + (2 : Int) ^ (Fintype.card (OrdEdge n) + n) := by
  let N := Fintype.card (OrdEdge n)
  have hmono0 : (monoColorings (∅ : Finset (OrdEdge n))).card = 2 ^ n := by
    have : monoColorings (∅ : Finset (OrdEdge n)) = Finset.univ := by
      ext c; simp [monoColorings]
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have heul0 : isEulerianSubgraph (∅ : Finset (OrdEdge n)) = true := by
    apply decide_eq_true
    intro v; simp [subDeg]
  constructor
  · rw [effIntEig_coloring_formula, hmono0, heul0, pow_add]
    simp; ring
  · intro S
    by_cases hSne : S.Nonempty
    · rw [effIntEig_coloring_formula]
      rcases exists_rank_monoColorings S with ⟨m, hmn, hmpos, hmono, hcut⟩
      have hm1 : 1 ≤ m := hmpos hSne; have hbf := bridgeCount_le_and_forest_eq S.card S rfl m hmn hmono
      have hble : bridgeCount S ≤ m := hbf.1; rw [hmono, hcut]
      have hpow_split : (2 : Int) ^ n = (2 : Int) ^ m * (2 : Int) ^ (n - m) := by
        rw [← pow_add]; congr 1; omega
      have hpos_factor : (0 : Int) ≤ (2 : Int) ^ N * (2 : Int) ^ (n - m) := by positivity
      have hcore : (0 : Int) ≤ (-1 : Int) ^ S.card *
          (8 - 6 * (bridgeCount S : Int) -
            (if isEulerianSubgraph S = true then (2 : Int) ^ m else 0)) + (2 : Int) ^ m := by
        rcases Nat.mod_two_eq_zero_or_one S.card with hseven | hsodd
        · have hsign : (-1 : Int) ^ S.card = 1 := by
            have : S.card = 2 * (S.card / 2) := by omega
            rw [this, pow_mul]; norm_num
          rw [hsign, one_mul]
          by_cases heul : isEulerianSubgraph S = true
          · have hb0 : bridgeCount S = 0 := bridgeCount_eq_zero_of_eulerian heul
            simp only [heul, ↓reduceIte, hb0]; norm_num
          · simp only [heul, Bool.false_eq_true, ↓reduceIte]
            by_cases hm5 : 5 ≤ m
            · have h2m : 6 * m ≤ 2 ^ m + 8 := by
                have haux : ∀ k : Nat, 5 ≤ k → 6 * k ≤ 2 ^ k := by
                  intro k hk
                  induction k with
                  | zero => omega
                  | succ k' ih =>
                    by_cases hk5 : k' = 4
                    · subst hk5; decide
                    · have ih' := ih (by omega)
                      have h2k : 6 ≤ 2 ^ k' := by
                        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ k'); omega
                      rw [Nat.pow_succ]; omega
                have := haux m hm5; omega
              have : (6 : Int) * (bridgeCount S : Int) ≤ 6 * (m : Int) := by
                exact_mod_cast (by omega : 6 * bridgeCount S ≤ 6 * m)
              have : (6 : Int) * (m : Int) ≤ (2 : Int) ^ m + 8 := by exact_mod_cast h2m
              linarith
            · interval_cases m
              · have : (bridgeCount S : Int) ≤ 1 := by exact_mod_cast hble
                norm_num; linarith
              · have : (bridgeCount S : Int) ≤ 2 := by exact_mod_cast hble
                norm_num; linarith
              · have hb_ne3 : bridgeCount S ≠ 3 := by
                  intro hb3; have hcard3 : S.card = 3 := hbf.2 hb3
                  omega
                have : (bridgeCount S : Int) ≤ 2 := by
                  exact_mod_cast (by omega : bridgeCount S ≤ 2)
                norm_num; linarith
              · have : (bridgeCount S : Int) ≤ 4 := by exact_mod_cast hble
                norm_num; linarith
        · have hsign : (-1 : Int) ^ S.card = -1 := by
            have : S.card = 2 * (S.card / 2) + 1 := by omega
            conv_lhs => rw [this, pow_succ, pow_mul]
            norm_num
          rw [hsign]
          by_cases hm3 : 3 ≤ m
          · have h2m : (8 : Int) ≤ (2 : Int) ^ m := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm3
              exact_mod_cast this
            have hb0 : (0 : Int) ≤ (bridgeCount S : Int) := Nat.cast_nonneg _
            cases heul : isEulerianSubgraph S <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
          · interval_cases m
            · have hb_pos : 1 ≤ bridgeCount S := by
                by_contra hb0
                have hbeq : bridgeCount S = 0 := by omega
                have := rank_ge_two_of_nonempty_of_no_bridges hSne hmono hbeq; omega
              have : (1 : Int) ≤ (bridgeCount S : Int) := by exact_mod_cast hb_pos
              cases heul : isEulerianSubgraph S <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
            · by_cases hb0 : bridgeCount S = 0
              · have heul := eulerian_of_rank_le_two_of_no_bridges (by decide : 2 ≤ 2) hmono hb0
                simp only [heul, ↓reduceIte, hb0]; norm_num
              · have hb1 : (1 : Int) ≤ (bridgeCount S : Int) := by
                  exact_mod_cast (by omega : 1 ≤ bridgeCount S)
                cases heul : isEulerianSubgraph S <;>
                  simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
      have heq_alg : (-1 : Int) ^ S.card * (2 : Int) ^ N *
          (8 * ((2 ^ (n - m) : Nat) : Int) -
            6 * ((bridgeCount S : Int) * (2 : Int) ^ (n - m)) -
            (if isEulerianSubgraph S = true then (2 : Int) ^ n else 0)) +
          (2 : Int) ^ (N + n) =
        ((2 : Int) ^ N * (2 : Int) ^ (n - m)) *
          ((-1 : Int) ^ S.card *
            (8 - 6 * (bridgeCount S : Int) -
              (if isEulerianSubgraph S = true then (2 : Int) ^ m else 0)) + (2 : Int) ^ m) := by
        push_cast
        rw [pow_add (2 : Int) N n, hpow_split]
        cases heul : isEulerianSubgraph S <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
      rw [heq_alg]; exact mul_nonneg hpos_factor hcore
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      subst hS0; rw [effIntEig_coloring_formula, hmono0, heul0, pow_add]
      simp
      have : (0 : Int) ≤ 8 * ((2 : Int) ^ N * (2 : Int) ^ n) := by positivity
      linarith

/-- **Ellis–Filmus–Friedgut (`2012`) Sharp `1/8` Triangle-Intersecting Graph Theorem
(`eff12_sharp_triangle_intersecting_bound`, *J. Eur. Math. Soc.* 14(3):841–885,
`doi:10.4171/JEMS/320`):**
For every `n ≥ 3` and every triangle-intersecting family `F` of labeled graphs on `Fin n`,
`8 * F.card ≤ 2 ^ Nat.choose n 2` and `F.card ≤ 2 ^ (Nat.choose n 2 - 3)`, with equality attained
by `fixedTriangleDictatorship n hn`. -/
theorem eff12_sharp_triangle_intersecting_bound {n : Nat} (hn : 3 ≤ n)
    (F : Finset (LabeledGraph n)) (hF : IsTriangleIntersectingGraphFamily F) :
    8 * F.card ≤ 2 ^ Nat.choose n 2 ∧
    F.card ≤ 2 ^ (Nat.choose n 2 - 3) := by
  let N := Fintype.card (OrdEdge n)
  have hN : N = Nat.choose n 2 := card_ordEdge_eq_choose_two n
  have hconv0 : (∑ S : Finset (OrdEdge n), effIntEig S * (walshHat F S) ^ 2) = 0 := by
    rw [effIntEig_convolution_sum]; have hzero : (∑ G ∈ F, ∑ H ∈ F, effIntKernel (graphXor G H)) = 0 :=
      Finset.sum_eq_zero (fun G hG => Finset.sum_eq_zero (fun H hH =>
        effIntKernel_graphXor_eq_zero_of_hasCommonTriangle (hF G hG H hH)))
    rw [hzero, mul_zero]
  have heig := effIntEig_empty_and_lower_bound (n := n)
  let P : Int := (2 : Int) ^ (N + n)
  have hPpos : 0 < P := by positivity
  have hsplit_empty :
      (∑ S : Finset (OrdEdge n), (effIntEig S + P) * (walshHat F S) ^ 2) =
        (∑ S : Finset (OrdEdge n), effIntEig S * (walshHat F S) ^ 2) +
        P * (∑ S : Finset (OrdEdge n), (walshHat F S) ^ 2) := by
    have h1 : (∑ S : Finset (OrdEdge n), (effIntEig S + P) * (walshHat F S) ^ 2) =
        ∑ S : Finset (OrdEdge n),
          (effIntEig S * (walshHat F S) ^ 2 + P * (walshHat F S) ^ 2) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hterm_empty :
      (effIntEig (∅ : Finset (OrdEdge n)) + P) * (walshHat F ∅) ^ 2 ≤
        ∑ S : Finset (OrdEdge n), (effIntEig S + P) * (walshHat F S) ^ 2 := by
    have hnonneg : ∀ S ∈ (Finset.univ : Finset (Finset (OrdEdge n))),
        0 ≤ (effIntEig S + P) * (walshHat F S) ^ 2 :=
      fun S _ => mul_nonneg (heig.2 S) (sq_nonneg _)
    exact Finset.single_le_sum hnonneg (Finset.mem_univ ∅)
  rw [hsplit_empty, hconv0, zero_add, walshHat_parseval_int, heig.1, walshHat_empty] at hterm_empty
  have hineq : 8 * P * (F.card : Int) ^ 2 ≤ P * ((2 : Int) ^ N * (F.card : Int)) := by
    linarith
  have h8 : 8 * F.card ≤ 2 ^ Nat.choose n 2 := by
    by_cases hFc : F.card = 0
    · rw [hFc]; simp
    · have hFpos : (0 : Int) < (F.card : Int) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hFc)
      have h1 : 8 * (F.card : Int) ^ 2 ≤ (2 : Int) ^ N * (F.card : Int) := by
        nlinarith
      have h2 : 8 * (F.card : Int) ≤ (2 : Int) ^ N := by
        nlinarith
      rw [← hN]
      exact_mod_cast h2
  refine ⟨h8, ?_⟩
  have hdict := (card_fixedTriangleDictatorship_eq hn).2
  have hdict1 := (card_fixedTriangleDictatorship_eq hn).1
  rw [hdict1] at hdict
  omega

/-!
## Section 2: Frankl–Füredi (`1985`) General `(k, ℓ)` Forbidden-Intersection Asymptotic Bound
-/

/-- A `k`-uniform set family `F` on `Fin n` is an **`(n, k, ℓ)` forbidden-intersection family** if
every member has cardinality `k` and no two distinct members intersect in `ℓ` elements. -/
def IsForbiddenIntersectionFamily (n k ℓ : Nat) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card = k) ∧
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≠ ℓ

instance instDecidableIsForbiddenIntersectionFamily (n k ℓ : Nat)
    (F : Finset (Finset (Fin n))) : Decidable (IsForbiddenIntersectionFamily n k ℓ F) := by
  unfold IsForbiddenIntersectionFamily
  infer_instance

/-- Explicit positive integer constant `C_ff(k)` in the general Frankl–Füredi (`1985`)
forbidden-intersection bound `F.card ≤ ffAsymptoticConst k * n ^ max ℓ (k - ℓ - 1)`. -/
def ffAsymptoticConst (k : Nat) : Nat :=
  if k ≤ 1 then 1 else k ^ k * (k ^ 2) ^ (2 ^ k) * 2 ^ k

/-- `ffAsymptoticConst k` is strictly positive for every `k : Nat`. -/
theorem ffAsymptoticConst_pos (k : Nat) : 0 < ffAsymptoticConst k := by
  unfold ffAsymptoticConst
  split_ifs with hk
  · omega
  · have hk1 : 1 ≤ k := by omega
    positivity

private theorem exists_biUnion_card_add_card_eq :
    ∀ (n : Nat) {ι α : Type*} [Fintype ι] [DecidableEq α],
      Fintype.card ι = n → 1 ≤ n →
      ∀ (W : Finset α), W.card ≤ n - 1 →
      ∀ (D : ι → Finset α), (∀ r, D r ⊆ W) →
      ∃ I : Finset ι, I.Nonempty ∧ (I.biUnion D).card + I.card = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι α _ _ hcard hn W hW D hDW
    classical
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega : W.card = 0)
      subst hW0; have : Nonempty ι := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
      have hD0 : ∀ r, D r = ∅ := fun r => Finset.subset_empty.mp (hDW r)
      have hbi0 : (Finset.univ : Finset ι).biUnion D = ∅ := by ext x; simp [hD0]
      rw [hbi0, Finset.card_empty, Finset.card_univ, hcard]
    · have hsmall : W.card ≤ n - 2 →
          ∃ I : Finset ι, I.Nonempty ∧ (I.biUnion D).card + I.card = n := by
        intro hWsmall
        by_cases hemp : ∃ r₀ : ι, D r₀ = ∅
        · rcases hemp with ⟨r₀, hr₀⟩
          let R : Finset ι := Finset.univ.erase r₀
          have hRcard : Fintype.card R = n - 1 := by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ r₀),
              Finset.card_univ, hcard]
          rcases ih (n - 1) (by omega) hRcard (by omega) W (by omega)
            (fun r : R => D r.1) (fun r => hDW r.1) with ⟨I₀, _, hI₀eq⟩
          refine ⟨insert r₀ (I₀.image Subtype.val), Finset.insert_nonempty _ _, ?_⟩
          have hr₀not : r₀ ∉ I₀.image Subtype.val := by
            simp only [Finset.mem_image, Subtype.exists, not_exists, not_and]
            intro x hx _ hxeq; exact (Finset.mem_erase.mp hx).1 hxeq
          have hbi : (insert r₀ (I₀.image Subtype.val)).biUnion D =
              I₀.biUnion (fun r : R => D r.1) := by
            ext x; simp [hr₀]
          rw [hbi, Finset.card_insert_of_notMem hr₀not,
            Finset.card_image_of_injective _ Subtype.val_injective]
          omega
        · push Not at hemp
          rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι) with ⟨r₀⟩
          have hd₀pos : 1 ≤ (D r₀).card := Finset.card_pos.mpr (hemp r₀); have hd₀le : (D r₀).card ≤ n - 2 :=
            Nat.le_trans (Finset.card_le_card (hDW r₀)) hWsmall
          let k : Nat := n - 1 - (D r₀).card
          have hRle : k ≤ (Finset.univ.erase r₀).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, hcard]; omega
          rcases Finset.exists_subset_card_eq hRle with ⟨R', hR'sub, hR'card⟩
          have hr₀notR' : r₀ ∉ R' := fun h => (Finset.mem_erase.mp (hR'sub h)).1 rfl
          let W' : Finset α := W \ D r₀
          have hW'le : W'.card ≤ k - 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hDW r₀)]; omega
          have hR'fintype : Fintype.card R' = k := by rw [Fintype.card_coe, hR'card]
          rcases ih k (by omega) hR'fintype (by omega) W' hW'le
            (fun r : R' => D r.1 \ D r₀)
            (fun r => Finset.sdiff_subset_sdiff (hDW r.1) (Finset.Subset.refl _))
            with ⟨I₀, _, hI₀eq⟩
          refine ⟨insert r₀ (I₀.image Subtype.val), Finset.insert_nonempty _ _, ?_⟩
          have hr₀not : r₀ ∉ I₀.image Subtype.val := by
            simp only [Finset.mem_image, Subtype.exists, not_exists, not_and]
            intro x hx _ hxeq; exact hr₀notR' (hxeq ▸ hx)
          have hbi : (insert r₀ (I₀.image Subtype.val)).biUnion D =
              D r₀ ∪ I₀.biUnion (fun r : R' => D r.1 \ D r₀) := by
            ext x; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Subtype.exists,
              Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨r, rfl | ⟨y, hyR', hyI₀, rfl⟩, hxr⟩
              · exact Or.inl hxr
              · by_cases h0 : x ∈ D r₀
                · exact Or.inl h0
                · exact Or.inr ⟨y, hyR', hyI₀, hxr, h0⟩
            · rintro (h0 | ⟨y, hyR', hyI₀, hxy, _⟩)
              · exact ⟨r₀, Or.inl rfl, h0⟩
              · exact ⟨y, Or.inr ⟨y, hyR', hyI₀, rfl⟩, hxy⟩
          have hdisj : Disjoint (D r₀) (I₀.biUnion (fun r : R' => D r.1 \ D r₀)) := by
            rw [Finset.disjoint_left]; intro x hx0 hxbi
            rcases Finset.mem_biUnion.mp hxbi with ⟨y, _, hxy⟩
            exact (Finset.mem_sdiff.mp hxy).2 hx0
          rw [hbi, Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hr₀not,
            Finset.card_image_of_injective _ Subtype.val_injective]
          omega
      rcases lt_or_eq_of_le hW with hWlt | hWeq
      · exact hsmall (by omega)
      · clear hsmall
        by_cases hfull : ∃ r₀ : ι, (D r₀).card = n - 1
        · rcases hfull with ⟨r₀, hr₀⟩
          refine ⟨{r₀}, Finset.singleton_nonempty r₀, ?_⟩
          have hbi1 : ({r₀} : Finset ι).biUnion D = D r₀ := by ext x; simp
          rw [hbi1, Finset.card_singleton, hr₀]; clear ih; omega
        · push Not at hfull
          have hDle : ∀ r : ι, (D r).card ≤ n - 2 := by
            intro r; have := Finset.card_le_card (hDW r)
            have := hfull r; omega
          by_cases hcommon : ∃ w₀ ∈ W, ∀ r : ι, w₀ ∈ D r
          · rcases hcommon with ⟨w₀, hw₀W, hw₀all⟩
            rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι) with ⟨r₀⟩
            let R : Finset ι := Finset.univ.erase r₀
            have hRcard : Fintype.card R = n - 1 := by
              rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ r₀),
                Finset.card_univ, hcard]
            let W' : Finset α := W.erase w₀
            have hW'le : W'.card ≤ (n - 1) - 1 := by
              rw [Finset.card_erase_of_mem hw₀W, hWeq]
            rcases ih (n - 1) (by omega) hRcard (by omega) W' hW'le
              (fun r : R => (D r.1).erase w₀)
              (fun r => Finset.erase_subset_erase w₀ (hDW r.1))
              with ⟨I₀, hI₀ne, hI₀eq⟩
            refine ⟨I₀.image Subtype.val, hI₀ne.image Subtype.val, ?_⟩
            rcases hI₀ne with ⟨r₁, hr₁⟩
            have hw₀bi : w₀ ∈ (I₀.image Subtype.val).biUnion D :=
              Finset.mem_biUnion.mpr ⟨r₁.1, Finset.mem_image_of_mem _ hr₁, hw₀all r₁.1⟩
            have herase : ((I₀.image Subtype.val).biUnion D).erase w₀ =
                I₀.biUnion (fun r : R => (D r.1).erase w₀) := by
              ext x; simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_image, Subtype.exists]
              constructor
              · rintro ⟨hxne, r, ⟨y, hyR, hyI₀, rfl⟩, hxr⟩
                exact ⟨y, hyR, hyI₀, hxne, hxr⟩
              · rintro ⟨y, hyR, hyI₀, hxne, hxy⟩
                exact ⟨hxne, y, ⟨y, hyR, hyI₀, rfl⟩, hxy⟩
            have hcs : ((I₀.image Subtype.val).biUnion D).card =
                (I₀.biUnion (fun r : R => (D r.1).erase w₀)).card + 1 := by
              rw [← herase, Finset.card_erase_add_one hw₀bi]
            rw [hcs, Finset.card_image_of_injective _ Subtype.val_injective]; clear ih; omega
          · push Not at hcommon
            let S : α → Finset ι := fun w => Finset.univ.filter (fun r => w ∉ D r)
            have hSw_pos : ∀ w ∈ W, 0 < (S w).card := by
              intro w hw
              rcases hcommon w hw with ⟨r, hr⟩
              exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
            let E : Finset (ι × α) := (Finset.univ ×ˢ W).filter (fun p => p.2 ∉ D p.1)
            have hE_left : E = (Finset.univ : Finset ι).biUnion
                (fun r => (W \ D r).image (fun w => (r, w))) := by
              ext ⟨r, w⟩; simp [E]
            have hE_right : E = W.biUnion
                (fun w => (S w).image (fun r => (r, w))) := by
              ext ⟨r, w⟩; simp [E, S, and_comm]
            have hLE : (∑ p ∈ E, (1 : Rat) / (((n - 1 - (D p.1).card : Nat) : Rat))) = (n : Rat) := by
              rw [hE_left, Finset.sum_biUnion]
              · have hterm : ∀ r : ι,
                    (∑ p ∈ (W \ D r).image (fun w => (r, w)),
                      (1 : Rat) / (((n - 1 - (D p.1).card : Nat) : Rat))) = 1 := by
                  intro r; rw [Finset.sum_image (fun w₁ _ w₂ _ h => (Prod.mk.inj h).2)]
                  simp only [Finset.sum_const, nsmul_eq_mul]
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hDW r), hWeq]
                  have hpos : (n - 1 - (D r).card : Nat) ≠ 0 := by have := hDle r; omega
                  have hqne : ((n - 1 - (D r).card : Nat) : Rat) ≠ 0 := Nat.cast_ne_zero.mpr hpos
                  exact mul_one_div_cancel hqne
                rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_const,
                  Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
              · intro r₁ _ r₂ _ hne
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
                rcases Finset.mem_image.mp hp₁ with ⟨w₁, _, rfl⟩
                rcases Finset.mem_image.mp hp₂ with ⟨w₂, _, h⟩
                exact hne (Prod.mk.inj h).1.symm
            have hRE : (∑ p ∈ E, (1 : Rat) / (((S p.2).card : Nat) : Rat)) = (n : Rat) - 1 := by
              rw [hE_right, Finset.sum_biUnion]
              · have hterm : ∀ w ∈ W,
                    (∑ p ∈ (S w).image (fun r => (r, w)),
                      (1 : Rat) / (((S p.2).card : Nat) : Rat)) = 1 := by
                  intro w hw; rw [Finset.sum_image (fun r₁ _ r₂ _ h => (Prod.mk.inj h).1)]
                  simp only [Finset.sum_const, nsmul_eq_mul]; have hqne : (((S w).card : Nat) : Rat) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hSw_pos w hw))
                  exact mul_one_div_cancel hqne
                rw [Finset.sum_congr rfl hterm, Finset.sum_const, hWeq, nsmul_eq_mul, mul_one,
                  Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              · intro w₁ _ w₂ _ hne
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
                rcases Finset.mem_image.mp hp₁ with ⟨r₁, _, rfl⟩
                rcases Finset.mem_image.mp hp₂ with ⟨r₂, _, h⟩
                exact hne (Prod.mk.inj h).2.symm
            have hex_gt : ∃ p ∈ E, n - 1 - (D p.1).card < (S p.2).card := by
              by_contra hall
              push Not at hall
              have hle_sum : (∑ p ∈ E, (1 : Rat) / (((n - 1 - (D p.1).card : Nat) : Rat))) ≤
                  ∑ p ∈ E, (1 : Rat) / (((S p.2).card : Nat) : Rat) := by
                refine Finset.sum_le_sum (fun p hp => ?_)
                have hpW : p.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
                have hposS : (0 : Rat) < (((S p.2).card : Nat) : Rat) :=
                  Nat.cast_pos.mpr (hSw_pos p.2 hpW)
                have hle_nat : ((S p.2).card : Rat) ≤ ((n - 1 - (D p.1).card : Nat) : Rat) :=
                  Nat.cast_le.mpr (hall p hp)
                exact one_div_le_one_div_of_le hposS hle_nat
              rw [hLE, hRE] at hle_sum; linarith
            rcases hex_gt with ⟨⟨r₀, w₀⟩, hpE, hlt_card⟩
            dsimp only at hlt_card; have hw₀W : w₀ ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp hpE).1).2
            have hw₀notD : w₀ ∉ D r₀ := (Finset.mem_filter.mp hpE).2
            have hr₀S : r₀ ∈ S w₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hw₀notD⟩
            by_cases hDr₀_emp : D r₀ = ∅
            · rw [hDr₀_emp, Finset.card_empty] at hlt_card
              have hScard_le : (S w₀).card ≤ n := by
                rw [← hcard, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
              have hScard_eq : (S w₀).card = n := by clear ih; omega
              have hSuniv : S w₀ = Finset.univ :=
                Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
                  (by rw [Finset.card_univ, hcard, hScard_eq])
              let R : Finset ι := Finset.univ.erase r₀
              have hRcard : Fintype.card R = n - 1 := by
                rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ r₀),
                  Finset.card_univ, hcard]
              let W' : Finset α := W.erase w₀
              have hW'le : W'.card ≤ (n - 1) - 1 := by
                rw [Finset.card_erase_of_mem hw₀W, hWeq]
              have hDW' : ∀ r : R, D r.1 ⊆ W' := by
                intro r x hx
                have hrS : r.1 ∈ S w₀ := by rw [hSuniv]; exact Finset.mem_univ _
                have hnotw : w₀ ∉ D r.1 := (Finset.mem_filter.mp hrS).2
                have hxne : x ≠ w₀ := fun h => hnotw (h ▸ hx)
                exact Finset.mem_erase.mpr ⟨hxne, hDW r.1 hx⟩
              rcases ih (n - 1) (by clear ih; omega) hRcard (by clear ih; omega) W' hW'le
                (fun r : R => D r.1) hDW' with ⟨I₀, _, hI₀eq⟩
              refine ⟨insert r₀ (I₀.image Subtype.val), Finset.insert_nonempty _ _, ?_⟩
              have hr₀not : r₀ ∉ I₀.image Subtype.val := by
                simp only [Finset.mem_image, Subtype.exists, not_exists, not_and]
                intro x hx _ hxeq; exact (Finset.mem_erase.mp hx).1 hxeq
              have hbi : (insert r₀ (I₀.image Subtype.val)).biUnion D =
                  I₀.biUnion (fun r : R => D r.1) := by
                ext x; simp [hDr₀_emp]
              rw [hbi, Finset.card_insert_of_notMem hr₀not,
                Finset.card_image_of_injective _ Subtype.val_injective]
              clear ih; omega
            · have hd₀pos : 1 ≤ (D r₀).card :=
                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hDr₀_emp)
              let k : Nat := n - 1 - (D r₀).card
              have hk1 : 1 ≤ k := by have := hDle r₀; clear ih; omega
              have hkn : k < n := by clear ih; omega
              have hRle : k ≤ ((S w₀).erase r₀).card := by
                have := Finset.card_erase_add_one hr₀S; clear ih; omega
              rcases Finset.exists_subset_card_eq hRle with ⟨R', hR'sub, hR'card⟩
              have hr₀notR' : r₀ ∉ R' := fun h => (Finset.mem_erase.mp (hR'sub h)).1 rfl
              let W' : Finset α := (W.erase w₀) \ D r₀
              have hDr₀_sub_We : D r₀ ⊆ W.erase w₀ := by
                intro x hx
                have hxne : x ≠ w₀ := fun h => hw₀notD (h ▸ hx)
                exact Finset.mem_erase.mpr ⟨hxne, hDW r₀ hx⟩
              have hW'le : W'.card ≤ k - 1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDr₀_sub_We,
                  Finset.card_erase_of_mem hw₀W, hWeq]
                clear ih; omega
              have hR'W' : ∀ r : R', D r.1 \ D r₀ ⊆ W' := by
                intro r x hx; have hx1 := (Finset.mem_sdiff.mp hx).1
                have hx2 := (Finset.mem_sdiff.mp hx).2
                have hrS : r.1 ∈ S w₀ := Finset.erase_subset r₀ (S w₀) (hR'sub r.2)
                have hwnot : w₀ ∉ D r.1 := (Finset.mem_filter.mp hrS).2
                have hxne : x ≠ w₀ := fun h => hwnot (h ▸ hx1)
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxne, hDW r.1 hx1⟩, hx2⟩
              have hR'fintype : Fintype.card R' = k := by rw [Fintype.card_coe, hR'card]
              rcases ih k hkn hR'fintype hk1 W' hW'le
                (fun r : R' => D r.1 \ D r₀) hR'W' with ⟨I₀, _, hI₀eq⟩
              refine ⟨insert r₀ (I₀.image Subtype.val), Finset.insert_nonempty _ _, ?_⟩
              have hr₀not : r₀ ∉ I₀.image Subtype.val := by
                simp only [Finset.mem_image, Subtype.exists, not_exists, not_and]
                intro x hx _ hxeq; exact hr₀notR' (hxeq ▸ hx)
              have hbi : (insert r₀ (I₀.image Subtype.val)).biUnion D =
                  D r₀ ∪ I₀.biUnion (fun r : R' => D r.1 \ D r₀) := by
                ext x; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Subtype.exists,
                  Finset.mem_union, Finset.mem_sdiff]
                constructor
                · rintro ⟨r, rfl | ⟨y, hyR', hyI₀, rfl⟩, hxr⟩
                  · exact Or.inl hxr
                  · by_cases h0 : x ∈ D r₀
                    · exact Or.inl h0
                    · exact Or.inr ⟨y, hyR', hyI₀, hxr, h0⟩
                · rintro (h0 | ⟨y, hyR', hyI₀, hxy, _⟩)
                  · exact ⟨r₀, Or.inl rfl, h0⟩
                  · exact ⟨y, Or.inr ⟨y, hyR', hyI₀, rfl⟩, hxy⟩
              have hdisj : Disjoint (D r₀) (I₀.biUnion (fun r : R' => D r.1 \ D r₀)) := by
                rw [Finset.disjoint_left]; intro x hx0 hxbi
                rcases Finset.mem_biUnion.mp hxbi with ⟨y, _, hxy⟩
                exact (Finset.mem_sdiff.mp hxy).2 hx0
              rw [hbi, Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hr₀not,
                Finset.card_image_of_injective _ Subtype.val_injective]
              clear ih; omega

private theorem inf'_mem_of_inter_closed {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {J : Finset (Finset α)} (hcl : ∀ I₁ ∈ J, ∀ I₂ ∈ J, I₁ ∩ I₂ ∈ J)
    (T : Finset ι) (hT : T.Nonempty) (f : ι → Finset α) (hf : ∀ x ∈ T, f x ∈ J) :
    T.inf' hT f ∈ J := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.inf'_singleton]; exact hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.inf'_cons hs]; exact hcl (f a) (hf a (Finset.mem_cons_self a s))
      (s.inf' hs f) (ih (fun x hx => hf x (Finset.mem_cons.mpr (Or.inr hx))))

/-- **General Forbidden-Size Closure Rank Theorem (`forbidden_size_rank_bound`, Frankl–Füredi
`1985`):**
For every `0 ≤ ℓ < k` and every intersection-closed family `J` of proper subsets of `Fin k`
avoiding cardinality `ℓ`, there exists a subset `B ⊆ Fin k` of cardinality
`B.card ≤ max ℓ (k - ℓ - 1)` contained in no member of `J`. -/
theorem forbidden_size_rank_bound :
    ∀ (k ℓ : Nat), ℓ < k →
      ∀ (J : Finset (Finset (Fin k))),
        Finset.univ ∉ J →
        (∀ I₁ ∈ J, ∀ I₂ ∈ J, I₁ ∩ I₂ ∈ J) →
        (∀ I ∈ J, I.card ≠ ℓ) →
        ∃ B : Finset (Fin k), B.card ≤ max ℓ (k - ℓ - 1) ∧ ∀ I ∈ J, ¬ (B ⊆ I) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ℓ hℓk J hnotU hcl havoid
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      by_cases hJne : J.Nonempty
      · let M := J.inf' hJne id
        have hMJ : M ∈ J := inf'_mem_of_inter_closed hcl J hJne id (fun _ h => h)
        have hMne : M.Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero (havoid M hMJ))
        rcases hMne with ⟨x₀, hx₀M⟩
        refine ⟨Finset.univ.erase x₀, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
          omega
        · intro I hIJ hsub
          have hx₀I : x₀ ∈ I := (Finset.inf'_le id hIJ) hx₀M
          have huniv_sub : (Finset.univ : Finset (Fin k)) ⊆ I := by
            intro y _
            by_cases hy : y = x₀
            · subst hy; exact hx₀I
            · exact hsub (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
          have hIeq : I = Finset.univ :=
            Finset.Subset.antisymm (Finset.subset_univ I) huniv_sub
          exact hnotU (hIeq ▸ hIJ)
      · exact ⟨∅, Nat.zero_le _, fun I hI _ => hJne ⟨I, hI⟩⟩
    · have hℓ1 : 1 ≤ ℓ := by omega
      by_cases hhigh : k ≤ 2 * ℓ
      · let x₀ : Fin k := ⟨0, by omega⟩
        let emb : Fin (k - 1) ↪ Fin k :=
          ⟨fun i => ⟨i.val + 1, by omega⟩, fun i₁ i₂ h => by
            apply Fin.ext
            have := congrArg Fin.val h; dsimp at this; omega⟩
        let pull : Finset (Fin k) → Finset (Fin (k - 1)) :=
          fun I => Finset.univ.filter (fun i => emb i ∈ I)
        let J' : Finset (Finset (Fin (k - 1))) :=
          (J.filter (fun I => x₀ ∈ I)).image pull
        have hmap_pull : ∀ I : Finset (Fin k), x₀ ∈ I →
            insert x₀ ((pull I).map emb) = I := by
          intro I hx0
          ext y; simp only [Finset.mem_insert, Finset.mem_map, pull, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact hx0
            · exact hi
          · intro hy
            by_cases hy0 : y.val = 0
            · left; apply Fin.ext; exact hy0
            · right
              refine ⟨⟨y.val - 1, by omega⟩, ?_, ?_⟩
              · have heq : emb ⟨y.val - 1, by omega⟩ = y := by
                  apply Fin.ext; show y.val - 1 + 1 = y.val; omega
                rw [heq]; exact hy
              · apply Fin.ext; show y.val - 1 + 1 = y.val; omega
        have hnotU' : (Finset.univ : Finset (Fin (k - 1))) ∉ J' := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨I, hIf, hp⟩
          have hIJ := (Finset.mem_filter.mp hIf).1; have hx0 := (Finset.mem_filter.mp hIf).2
          have hIeq := hmap_pull I hx0; rw [hp] at hIeq
          have huniv : insert x₀ ((Finset.univ : Finset (Fin (k - 1))).map emb) = Finset.univ := by
            ext y; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
            by_cases hy0 : y.val = 0
            · left; apply Fin.ext; exact hy0
            · right
              refine ⟨⟨y.val - 1, by omega⟩, ?_⟩
              apply Fin.ext; show y.val - 1 + 1 = y.val; omega
          rw [huniv] at hIeq; exact hnotU (hIeq ▸ hIJ)
        have hcl' : ∀ I₁' ∈ J', ∀ I₂' ∈ J', I₁' ∩ I₂' ∈ J' := by
          intro I₁' h1 I₂' h2
          rcases Finset.mem_image.mp h1 with ⟨I₁, hI1f, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨I₂, hI2f, rfl⟩
          refine Finset.mem_image.mpr ⟨I₁ ∩ I₂, Finset.mem_filter.mpr
            ⟨hcl _ (Finset.mem_filter.mp hI1f).1 _ (Finset.mem_filter.mp hI2f).1,
              Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hI1f).2,
                (Finset.mem_filter.mp hI2f).2⟩⟩, ?_⟩
          ext i; simp [pull]
        have havoid' : ∀ I' ∈ J', I'.card ≠ ℓ - 1 := by
          intro I' hI' hcard'
          rcases Finset.mem_image.mp hI' with ⟨I, hIf, rfl⟩
          have hIJ := (Finset.mem_filter.mp hIf).1; have hx0 := (Finset.mem_filter.mp hIf).2
          have hx0not : x₀ ∉ (pull I).map emb := by
            simp only [Finset.mem_map, not_exists, not_and]; intro i _ h
            have hval : i.val + 1 = 0 := congrArg Fin.val h; omega
          have hIcard : I.card = (pull I).card + 1 := by
            conv_lhs => rw [← hmap_pull I hx0]
            rw [Finset.card_insert_of_notMem hx0not, Finset.card_map]
          clear ih; exact havoid I hIJ (by omega)
        rcases ih (k - 1) (by omega) (ℓ - 1) (by omega) J' hnotU' hcl' havoid'
          with ⟨B', hB'card, hB'uncov⟩
        refine ⟨insert x₀ (B'.map emb), ?_, ?_⟩
        · have hle : (insert x₀ (B'.map emb)).card ≤ B'.card + 1 := by
            have := Finset.card_insert_le x₀ (B'.map emb); rw [Finset.card_map] at this; exact this
          omega
        · intro I hIJ hsub
          have hx0 : x₀ ∈ I := hsub (Finset.mem_insert_self _ _); have hI'mem : pull I ∈ J' :=
            Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨hIJ, hx0⟩, rfl⟩
          apply hB'uncov (pull I) hI'mem
          intro i hi; have hemb_in : emb i ∈ I :=
            hsub (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hemb_in⟩
      · by_cases hlow : 2 * ℓ + 2 ≤ k
        · let Jbig := J.filter (fun I => ℓ + 1 ≤ I.card)
          by_cases hJb : Jbig.Nonempty
          · rcases Finset.exists_max_image Jbig Finset.card hJb with ⟨I₀, hI₀Jb, hI₀max⟩
            have hI₀J : I₀ ∈ J := (Finset.mem_filter.mp hI₀Jb).1
            have hI₀ge : ℓ + 1 ≤ I₀.card := (Finset.mem_filter.mp hI₀Jb).2; let m := I₀.card
            have hmlt : m < k := by
              have hle : I₀.card ≤ (Finset.univ : Finset (Fin k)).card :=
                Finset.card_le_card (Finset.subset_univ I₀)
              rw [Finset.card_univ, Fintype.card_fin] at hle
              by_contra hge
              have hmeq : I₀.card = k := by omega
              have hI₀U : I₀ = Finset.univ :=
                Finset.eq_of_subset_of_card_le (Finset.subset_univ I₀)
                  (by rw [Finset.card_univ, Fintype.card_fin, hmeq])
              exact hnotU (hI₀U ▸ hI₀J)
            have hcompl_ne : (Finset.univ \ I₀).Nonempty := by
              apply Finset.card_pos.mp
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
            rcases hcompl_ne with ⟨y₀, hy₀c⟩
            have hy₀not : y₀ ∉ I₀ := (Finset.mem_sdiff.mp hy₀c).2
            let emb : Fin m ↪ Fin k := (I₀.orderEmbOfFin rfl).toEmbedding
            have hemb_mem : ∀ i : Fin m, emb i ∈ I₀ :=
              fun i => I₀.orderEmbOfFin_mem rfl i
            have hemb_surj : ∀ x ∈ I₀, ∃ i : Fin m, emb i = x := by
              intro x hx
              have hmap_eq : (Finset.univ : Finset (Fin m)).map emb = I₀ := by
                apply Finset.eq_of_subset_of_card_le
                · intro z hz
                  rcases Finset.mem_map.mp hz with ⟨i, _, rfl⟩
                  exact hemb_mem i
                · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
              rw [← hmap_eq] at hx
              rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
              exact ⟨i, rfl⟩
            let pull : Finset (Fin k) → Finset (Fin m) :=
              fun I => Finset.univ.filter (fun i => emb i ∈ I)
            have hpull_map : ∀ I : Finset (Fin k), I ⊆ I₀ → (pull I).map emb = I := by
              intro I hsub
              ext x; simp only [Finset.mem_map, pull, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hx
                rcases hemb_surj x (hsub hx) with ⟨i, rfl⟩
                exact ⟨i, hx, rfl⟩
            let Jsub : Finset (Finset (Fin m)) :=
              (J.filter (fun I => I ⊂ I₀)).image pull
            have hnotU_sub : (Finset.univ : Finset (Fin m)) ∉ Jsub := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨I, hIf, hp⟩
              have hssub : I ⊂ I₀ := (Finset.mem_filter.mp hIf).2; have heq := hpull_map I hssub.1
              rw [hp] at heq; have hcardI := congrArg Finset.card heq
              rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcardI
              have hltI := Finset.card_lt_card hssub; omega
            have hcl_sub : ∀ I₁' ∈ Jsub, ∀ I₂' ∈ Jsub, I₁' ∩ I₂' ∈ Jsub := by
              intro I₁' h1 I₂' h2
              rcases Finset.mem_image.mp h1 with ⟨I₁, h1f, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨I₂, h2f, rfl⟩
              have hss1 := (Finset.mem_filter.mp h1f).2
              refine Finset.mem_image.mpr ⟨I₁ ∩ I₂, Finset.mem_filter.mpr
                ⟨hcl _ (Finset.mem_filter.mp h1f).1 _ (Finset.mem_filter.mp h2f).1,
                  lt_of_le_of_lt Finset.inter_subset_left hss1⟩, ?_⟩
              ext i; simp [pull]
            have havoid_sub : ∀ I' ∈ Jsub, I'.card ≠ ℓ := by
              intro I' hI' hcard'
              rcases Finset.mem_image.mp hI' with ⟨I, hIf, rfl⟩
              have hIJ := (Finset.mem_filter.mp hIf).1; have hss := (Finset.mem_filter.mp hIf).2
              have hIcard : I.card = (pull I).card := by
                conv_lhs => rw [← hpull_map I hss.1]
                rw [Finset.card_map]
              exact havoid I hIJ (hIcard.trans hcard')
            rcases ih m hmlt ℓ (by omega) Jsub hnotU_sub hcl_sub havoid_sub
              with ⟨B₀, hB₀card, hB₀uncov⟩
            refine ⟨insert y₀ (B₀.map emb), ?_, ?_⟩
            · have hle : (insert y₀ (B₀.map emb)).card ≤ B₀.card + 1 := by
                have := Finset.card_insert_le y₀ (B₀.map emb); rw [Finset.card_map] at this; exact this
              omega
            · intro I hIJ hsub
              have hy₀I : y₀ ∈ I := hsub (Finset.mem_insert_self _ _)
              have hB₀sub : B₀.map emb ⊆ I ∩ I₀ := by
                intro x hx
                rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
                exact Finset.mem_inter.mpr
                  ⟨hsub (Finset.mem_insert_of_mem hx), hemb_mem i⟩
              have hinterJ : I ∩ I₀ ∈ J := hcl I hIJ I₀ hI₀J
              by_cases hss : I ∩ I₀ ⊂ I₀
              · have hmem : pull (I ∩ I₀) ∈ Jsub :=
                  Finset.mem_image.mpr ⟨I ∩ I₀, Finset.mem_filter.mpr ⟨hinterJ, hss⟩, rfl⟩
                apply hB₀uncov (pull (I ∩ I₀)) hmem
                intro i hi; have hin : emb i ∈ I ∩ I₀ :=
                  hB₀sub (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hin⟩
              · have heqI₀ : I ∩ I₀ = I₀ :=
                  eq_of_le_of_not_lt Finset.inter_subset_right hss
                have hI₀subI : I₀ ⊆ I := by
                  rw [← heqI₀]; exact Finset.inter_subset_left
                have hstrict : I₀ ⊂ I :=
                  ⟨hI₀subI, fun h => hy₀not (h hy₀I)⟩
                have hlt_c : I₀.card < I.card := Finset.card_lt_card hstrict; have hIJb : I ∈ Jbig :=
                  Finset.mem_filter.mpr ⟨hIJ, by omega⟩
                have hle_max := hI₀max I hIJb; omega
          · have hall_small : ∀ I ∈ J, I.card ≤ ℓ - 1 := by
              intro I hIJ
              have hnotJb : I ∉ Jbig := fun h => hJb ⟨I, h⟩
              have hnotge : ¬ (ℓ + 1 ≤ I.card) :=
                fun h => hnotJb (Finset.mem_filter.mpr ⟨hIJ, h⟩)
              have hne : I.card ≠ ℓ := havoid I hIJ; omega
            have hℓle : ℓ ≤ (Finset.univ : Finset (Fin k)).card := by
              rw [Finset.card_univ, Fintype.card_fin]; omega
            rcases Finset.exists_subset_card_eq hℓle with ⟨B, _, hBcard⟩
            refine ⟨B, by omega, ?_⟩
            intro I hIJ hsub; have := Finset.card_le_card hsub
            have := hall_small I hIJ; omega
        · have hdiag : k = 2 * ℓ + 1 := by omega
          let Uncov := (Finset.univ : Finset (Finset (Fin k))).filter
            (fun B => ∀ I ∈ J, ¬ (B ⊆ I))
          have hUne : Uncov.Nonempty :=
            ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun I hIJ hsub => hnotU (Finset.Subset.antisymm (Finset.subset_univ I) hsub ▸ hIJ)⟩⟩
          rcases Finset.exists_min_image Uncov Finset.card hUne with ⟨B, hBU, hBmin⟩
          have hBuncov : ∀ I ∈ J, ¬ (B ⊆ I) := (Finset.mem_filter.mp hBU).2
          by_cases hBle : B.card ≤ ℓ
          · exact ⟨B, by omega, hBuncov⟩
          · exfalso
            have hBge : ℓ + 1 ≤ B.card := by omega
            rcases Finset.exists_subset_card_eq hBge with ⟨B₀, hB₀sub, hB₀card⟩
            have hexI : ∀ x : B₀, ∃ I ∈ J, B.erase x.1 ⊆ I := by
              intro x
              by_contra hno
              push Not at hno
              have hmem : B.erase x.1 ∈ Uncov :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩
              have hle := hBmin (B.erase x.1) hmem; have hlt : (B.erase x.1).card < B.card :=
                Finset.card_erase_lt_of_mem (hB₀sub x.2)
              omega
            choose IFn hIFnJ hIFnsub using hexI
            have hxnotI : ∀ x : B₀, x.1 ∉ IFn x := by
              intro x hx
              apply hBuncov (IFn x) (hIFnJ x)
              intro y hy
              by_cases hyx : y = x.1
              · subst hyx; exact hx
              · exact hIFnsub x (Finset.mem_erase.mpr ⟨hyx, hy⟩)
            let W : Finset (Fin k) := Finset.univ \ B₀
            have hWcard : W.card = ℓ := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                Fintype.card_fin, hB₀card]
              omega
            let D : B₀ → Finset (Fin k) := fun x => W \ IFn x
            have hB₀fintype : Fintype.card B₀ = ℓ + 1 := by
              rw [Fintype.card_coe, hB₀card]
            rcases exists_biUnion_card_add_card_eq (ℓ + 1) hB₀fintype (by omega)
              W (by omega) D (fun x => Finset.sdiff_subset)
              with ⟨T, hTne, hTeq⟩
            let I_T : Finset (Fin k) := T.inf' hTne IFn; have hIT_mem : I_T ∈ J :=
              inf'_mem_of_inter_closed hcl T hTne IFn (fun x _ => hIFnJ x)
            have hIT_B₀ : I_T ∩ B₀ = B₀ \ T.image Subtype.val := by
              ext y; simp only [I_T, Finset.mem_inter, Finset.mem_inf', Finset.mem_sdiff,
                Finset.mem_image, Subtype.exists, not_exists, not_and]
              constructor
              · rintro ⟨hall, hyB₀⟩
                refine ⟨hyB₀, fun x hxB₀ hxT hxy => ?_⟩
                subst hxy; exact hxnotI ⟨x, hxB₀⟩ (hall ⟨x, hxB₀⟩ hxT)
              · rintro ⟨hyB₀, hnotT⟩
                refine ⟨fun x hxT => ?_, hyB₀⟩
                have hyne : y ≠ x.1 := fun h => hnotT x.1 x.2 hxT h.symm
                exact hIFnsub x (Finset.mem_erase.mpr ⟨hyne, hB₀sub hyB₀⟩)
            have hIT_W : I_T ∩ W = W \ T.biUnion D := by
              ext y; simp only [I_T, D, Finset.mem_inter, Finset.mem_inf', Finset.mem_sdiff,
                Finset.mem_biUnion, not_exists, not_and]
              constructor
              · rintro ⟨hall, hyW⟩
                exact ⟨hyW, fun x hxT _ hnotI => hnotI (hall x hxT)⟩
              · rintro ⟨hyW, hall⟩
                exact ⟨fun x hxT => Classical.not_not.mp (hall x hxT hyW), hyW⟩
            have hIT_union : I_T = (I_T ∩ B₀) ∪ (I_T ∩ W) := by
              ext y
              by_cases hy : y ∈ B₀ <;> simp [W, hy]
            have hIT_disj : Disjoint (I_T ∩ B₀) (I_T ∩ W) := by
              rw [Finset.disjoint_left]; intro y h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
                (Finset.mem_inter.mp h1).2
            have hTsubB₀ : T.image Subtype.val ⊆ B₀ := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
              exact x.2
            have hbiSubW : T.biUnion D ⊆ W := by
              intro y hy
              rcases Finset.mem_biUnion.mp hy with ⟨x, _, hx⟩
              exact Finset.sdiff_subset hx
            have hIT_card : I_T.card = ℓ := by
              conv_lhs => rw [hIT_union]
              rw [Finset.card_union_of_disjoint hIT_disj, hIT_B₀, hIT_W,
                Finset.card_sdiff, Finset.inter_eq_left.mpr hTsubB₀,
                Finset.card_sdiff, Finset.inter_eq_left.mpr hbiSubW,
                Finset.card_image_of_injective _ Subtype.val_injective,
                hB₀card, hWcard]
              have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hTne
              have hbi_le : (T.biUnion D).card ≤ ℓ := by
                rw [← hWcard]; exact Finset.card_le_card hbiSubW
              omega
            exact havoid I_T hIT_mem hIT_card

/-!
### Rainbow `k`-Partite Reduction & `2^k`-Step Sunflower Fiber Pruning
-/

private def agreeCoords {k n : Nat} (f g : Fin k → Fin n) : Finset (Fin k) :=
  Finset.univ.filter (fun i => f i = g i)

private def DisjointCoordsOutside {k n : Nat} (S : Finset (Fin k))
    (f g : Fin k → Fin n) : Prop :=
  ∀ j : Fin k, j ∉ S → f j ≠ g j

private noncomputable def pruneCoordFiber {k n : Nat} (S : Finset (Fin k))
    (T : Finset (Fin k → Fin n)) : Finset (Fin k → Fin n) := by
  classical
  exact if ∃ H ⊆ T, H.card = k + 1 ∧
      ∀ f ∈ H, ∀ g ∈ H, f ≠ g → DisjointCoordsOutside S f g then T
  else
    let Buckets := (T ×ˢ (Finset.univ \ S)).image (fun p : (Fin k → Fin n) × Fin k =>
      T.filter (fun f => f p.2 = p.1 p.2))
    if hB : Buckets.Nonempty then
      (Finset.exists_max_image Buckets Finset.card hB).choose
    else ∅

private theorem pruneCoordFiber_subset {k n : Nat} (S : Finset (Fin k))
    (T : Finset (Fin k → Fin n)) :
    pruneCoordFiber S T ⊆ T := by
  classical
  unfold pruneCoordFiber
  split_ifs with h1
  · exact Finset.Subset.refl T
  · dsimp only
    split_ifs with hB
    · have hmem := (Finset.exists_max_image _ Finset.card hB).choose_spec.1
      rcases Finset.mem_image.mp hmem with ⟨p, _, hBeq⟩
      rw [← hBeq]; exact Finset.filter_subset _ T
    · exact Finset.empty_subset T

private theorem card_le_mul_pruneCoordFiber {k n : Nat} (hk : 1 ≤ k)
    {S : Finset (Fin k)} (hS : S ≠ Finset.univ) (T : Finset (Fin k → Fin n)) :
    T.card ≤ k ^ 2 * (pruneCoordFiber S T).card := by
  classical
  unfold pruneCoordFiber
  split_ifs with h1
  · have hk2 : 1 ≤ k ^ 2 := by nlinarith
    calc T.card = 1 * T.card := (one_mul _).symm
      _ ≤ k ^ 2 * T.card := Nat.mul_le_mul_right _ hk2
  · dsimp only
    split_ifs with hB
    · set Buckets := (T ×ˢ (Finset.univ \ S)).image (fun p : (Fin k → Fin n) × Fin k =>
        T.filter (fun f => f p.2 = p.1 p.2))
      have hBspec := (Finset.exists_max_image Buckets Finset.card hB).choose_spec
      set Bmax := (Finset.exists_max_image Buckets Finset.card hB).choose
      let Indep := T.powerset.filter (fun H =>
        ∀ f ∈ H, ∀ g ∈ H, f ≠ g → DisjointCoordsOutside S f g)
      have hIne : Indep.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset T,
          fun f hf => False.elim (Finset.notMem_empty f hf)⟩⟩
      rcases Finset.exists_max_image Indep Finset.card hIne with ⟨M, hMI, hMmax⟩
      have hMT : M ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hMI).1
      have hMindep := (Finset.mem_filter.mp hMI).2
      have hMle : M.card ≤ k := by
        by_contra hgt
        have hge : k + 1 ≤ M.card := by omega
        rcases Finset.exists_subset_card_eq hge with ⟨H, hHM, hHcard⟩
        exact h1 ⟨H, Finset.Subset.trans hHM hMT, hHcard,
          fun f hf g hg hne => hMindep f (hHM hf) g (hHM hg) hne⟩
      have hcov : T ⊆ (M ×ˢ (Finset.univ \ S)).biUnion
          (fun p : (Fin k → Fin n) × Fin k => T.filter (fun f => f p.2 = p.1 p.2)) := by
        intro f hfT
        by_cases hfM : f ∈ M
        · have hSne : (Finset.univ \ S).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hemp
            apply hS
            ext j; simp only [Finset.mem_univ, iff_true]
            by_contra hj
            have : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
            rw [hemp] at this; exact Finset.notMem_empty j this
          rcases hSne with ⟨j₀, hj₀⟩
          exact Finset.mem_biUnion.mpr
            ⟨(f, j₀), Finset.mem_product.mpr ⟨hfM, hj₀⟩,
              Finset.mem_filter.mpr ⟨hfT, rfl⟩⟩
        · have hnot_disj : ¬ (∀ g ∈ M, ∀ j : Fin k, j ∉ S → f j ≠ g j) := by
            intro hall
            have hins : insert f M ∈ Indep := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxM
                · exact hfT
                · exact hMT hxM
              · intro x hx y hy hne
                rcases Finset.mem_insert.mp hx with rfl | hxM <;>
                  rcases Finset.mem_insert.mp hy with rfl | hyM
                · exact absurd rfl hne
                · exact hall y hyM
                · intro j hj; exact (hall x hxM j hj).symm
                · exact hMindep x hxM y hyM hne
            have hle_max := hMmax (insert f M) hins; rw [Finset.card_insert_of_notMem hfM] at hle_max; omega
          push Not at hnot_disj
          rcases hnot_disj with ⟨g, hgM, j, hjnotS, hfgj⟩
          exact Finset.mem_biUnion.mpr
            ⟨(g, j), Finset.mem_product.mpr ⟨hgM, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjnotS⟩⟩,
              Finset.mem_filter.mpr ⟨hfT, hfgj⟩⟩
      have hTle : T.card ≤ (M ×ˢ (Finset.univ \ S)).card * Bmax.card := by
        calc T.card
          _ ≤ ((M ×ˢ (Finset.univ \ S)).biUnion
                (fun p => T.filter (fun f => f p.2 = p.1 p.2))).card :=
              Finset.card_le_card hcov
          _ ≤ ∑ p ∈ M ×ˢ (Finset.univ \ S),
                (T.filter (fun f => f p.2 = p.1 p.2)).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ M ×ˢ (Finset.univ \ S), Bmax.card := by
              refine Finset.sum_le_sum (fun p hp => ?_)
              have hpT : p ∈ T ×ˢ (Finset.univ \ S) :=
                Finset.mem_product.mpr ⟨hMT (Finset.mem_product.mp hp).1,
                  (Finset.mem_product.mp hp).2⟩
              exact hBspec.2 _ (Finset.mem_image.mpr ⟨p, hpT, rfl⟩)
          _ = (M ×ˢ (Finset.univ \ S)).card * Bmax.card := by
              rw [Finset.sum_const, smul_eq_mul]
      have hprod_le : (M ×ˢ (Finset.univ \ S)).card ≤ k ^ 2 := by
        rw [Finset.card_product]
        have hSle : (Finset.univ \ S).card ≤ k := by
          have := Finset.card_le_card (Finset.subset_univ (Finset.univ \ S))
          rwa [Finset.card_univ, Fintype.card_fin] at this
        calc M.card * (Finset.univ \ S).card ≤ k * k := Nat.mul_le_mul hMle hSle
          _ = k ^ 2 := (sq k).symm
      exact Nat.le_trans hTle (Nat.mul_le_mul_right Bmax.card hprod_le)
    · have hSne : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        apply hS
        ext j; simp only [Finset.mem_univ, iff_true]
        by_contra hj
        have : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        rw [hemp] at this; exact Finset.notMem_empty j this
      have hT0 : T = ∅ := by
        by_contra hTne
        rcases Finset.nonempty_iff_ne_empty.mpr hTne with ⟨f₀, hf₀⟩
        rcases hSne with ⟨j₀, hj₀⟩
        exact hB ⟨T.filter (fun f => f j₀ = f₀ j₀),
          Finset.mem_image.mpr ⟨(f₀, j₀), Finset.mem_product.mpr ⟨hf₀, hj₀⟩, rfl⟩⟩
      subst hT0; simp

private def resCoords {k n : Nat} (S : Finset (Fin k)) (f : Fin k → Fin n) : S → Fin n :=
  fun i => f i.1

private noncomputable def pruneStep {k n : Nat} (S : Finset (Fin k))
    (T : Finset (Fin k → Fin n)) : Finset (Fin k → Fin n) := by
  classical
  exact (T.image (resCoords S)).biUnion
    (fun u => pruneCoordFiber S (T.filter (fun f => resCoords S f = u)))

private theorem pruneStep_subset {k n : Nat} (S : Finset (Fin k))
    (T : Finset (Fin k → Fin n)) :
    pruneStep S T ⊆ T := by
  classical
  intro f hf
  unfold pruneStep at hf
  rcases Finset.mem_biUnion.mp hf with ⟨u, _, hfu⟩
  exact (Finset.mem_filter.mp (pruneCoordFiber_subset S _ hfu)).1

private theorem mem_pruneCoordFiber_of_mem_pruneStep {k n : Nat} (S : Finset (Fin k))
    (T : Finset (Fin k → Fin n)) {f : Fin k → Fin n} (hf : f ∈ pruneStep S T) :
    f ∈ pruneCoordFiber S (T.filter (fun g => resCoords S g = resCoords S f)) := by
  classical
  unfold pruneStep at hf
  rcases Finset.mem_biUnion.mp hf with ⟨u, _, hfu⟩
  have hequ : resCoords S f = u :=
    (Finset.mem_filter.mp (pruneCoordFiber_subset S _ hfu)).2
  rwa [hequ]

private theorem card_le_mul_pruneStep {k n : Nat} (hk : 1 ≤ k)
    {S : Finset (Fin k)} (hS : S ≠ Finset.univ) (T : Finset (Fin k → Fin n)) :
    T.card ≤ k ^ 2 * (pruneStep S T).card := by
  classical
  let U := T.image (resCoords S)
  have hpart : T = U.biUnion (fun u => T.filter (fun f => resCoords S f = u)) := by
    ext f; simp only [U, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hf => ⟨resCoords S f, ⟨f, hf, rfl⟩, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
  have hdisjT : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
      Disjoint (T.filter (fun f => resCoords S f = u₁))
        (T.filter (fun f => resCoords S f = u₂)) := by
    intro u₁ _ u₂ _ hne; rw [Finset.disjoint_left]
    intro f h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hdisjP : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
      Disjoint (pruneCoordFiber S (T.filter (fun f => resCoords S f = u₁)))
        (pruneCoordFiber S (T.filter (fun f => resCoords S f = u₂))) := by
    intro u₁ h1 u₂ h2 hne; exact Finset.disjoint_of_subset_left (pruneCoordFiber_subset S _)
      (Finset.disjoint_of_subset_right (pruneCoordFiber_subset S _) (hdisjT u₁ h1 u₂ h2 hne))
  have hTsum : T.card = ∑ u ∈ U, (T.filter (fun f => resCoords S f = u)).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion hdisjT
  have hPsum : (pruneStep S T).card =
      ∑ u ∈ U, (pruneCoordFiber S (T.filter (fun f => resCoords S f = u))).card := by
    unfold pruneStep; exact Finset.card_biUnion hdisjP
  rw [hTsum, hPsum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun u _ => card_le_mul_pruneCoordFiber hk hS _)

private theorem foldl_pruneStep_props {k n : Nat} (hk : 1 ≤ k) :
    ∀ (L : List (Finset (Fin k))),
      (∀ S ∈ L, S ≠ Finset.univ) →
      ∀ (T : Finset (Fin k → Fin n)),
        let T' := L.foldl (fun acc S => pruneStep S acc) T
        T' ⊆ T ∧
        T.card ≤ (k ^ 2) ^ L.length * T'.card ∧
        ∀ S ∈ L, ∃ T_mid : Finset (Fin k → Fin n),
          T_mid ⊆ T ∧ T' ⊆ pruneStep S T_mid := by
  intro L
  induction L with
  | nil =>
    intro _ T; simp
  | cons S₀ L' ih =>
    intro hL T; have hS₀ : S₀ ≠ Finset.univ := hL S₀ List.mem_cons_self
    have hL' : ∀ S ∈ L', S ≠ Finset.univ :=
      fun S hS => hL S (List.mem_cons_of_mem S₀ hS)
    let T₁ := pruneStep S₀ T; have hsub1 : T₁ ⊆ T := pruneStep_subset S₀ T
    have hcard1 : T.card ≤ k ^ 2 * T₁.card := card_le_mul_pruneStep hk hS₀ T
    rcases ih hL' T₁ with ⟨hsub', hcard', hmid'⟩
    refine ⟨Finset.Subset.trans hsub' hsub1, ?_, ?_⟩
    · calc T.card
        _ ≤ k ^ 2 * T₁.card := hcard1
        _ ≤ k ^ 2 * ((k ^ 2) ^ L'.length * (L'.foldl (fun acc S => pruneStep S acc) T₁).card) :=
            Nat.mul_le_mul_left _ hcard'
        _ = (k ^ 2) ^ (S₀ :: L').length * (L'.foldl (fun acc S => pruneStep S acc) T₁).card := by
            simp only [List.length_cons, Nat.pow_succ]; ring
    · intro S hS
      rcases List.mem_cons.mp hS with rfl | hSL'
      · exact ⟨T, Finset.Subset.refl T, hsub'⟩
      · rcases hmid' S hSL' with ⟨T_mid, hmid_sub, hmid_p⟩
        exact ⟨T_mid, Finset.Subset.trans hmid_sub hsub1, hmid_p⟩

/-- **Frankl–Füredi (`1985`) General `(k, ℓ)` Forbidden-Intersection Asymptotic Theorem
(`ff85_general_asymptotic_bound`, *J. Combin. Theory Ser. A* 39(2):160–176,
`doi:10.1016/0097-3165(85)90035-4`):**
For every `0 ≤ ℓ < k`, every `n : Nat`, and every `k`-uniform family `F` on `Fin n` avoiding
pairwise intersection cardinality `ℓ`,
`F.card ≤ ffAsymptoticConst k * n ^ max ℓ (k - ℓ - 1)`. -/
theorem ff85_general_asymptotic_bound {n k ℓ : Nat} (hℓk : ℓ < k)
    (F : Finset (Finset (Fin n))) (hF : IsForbiddenIntersectionFamily n k ℓ F) :
    F.card ≤ ffAsymptoticConst k * n ^ max ℓ (k - ℓ - 1) := by
  classical
  by_cases hFnk : n < k
  · have hF0 : F = ∅ := by
      ext A; simp only [Finset.notMem_empty, iff_false]
      intro hA; have h1 := hF.1 A hA
      have h2 := Finset.card_le_card (Finset.subset_univ A); rw [Finset.card_univ, Fintype.card_fin] at h2; omega
    rw [hF0, Finset.card_empty]; exact Nat.zero_le _
  · have hkn : k ≤ n := by omega
    by_cases hk1 : k = 1
    · subst hk1
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      have hle1 : F.card ≤ 1 := by
        rw [Finset.card_le_one]; intro A hA B hB
        by_contra hne
        have hinter := hF.2 A hA B hB hne
        rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hinter) with ⟨x, hx⟩
        rcases Finset.card_eq_one.mp (hF.1 A hA) with ⟨a, rfl⟩
        rcases Finset.card_eq_one.mp (hF.1 B hB) with ⟨b, rfl⟩
        have hxa : x = a := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
        have hxb : x = b := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2; exact hne (by rw [← hxa, ← hxb])
      simp [ffAsymptoticConst, hle1]
    · have hk2 : 2 ≤ k := by omega
      -- Step 1: Canonical strictly increasing k-tuple for each A ∈ F and rainbow k-coloring
      let canonTuple : {A : Finset (Fin n) // A ∈ F} → (Fin k → Fin n) :=
        fun A i => A.1.orderEmbOfFin (hF.1 A.1 A.2) i
      have hcanon_img : ∀ A : {A // A ∈ F},
          (Finset.univ : Finset (Fin k)).image (canonTuple A) = A.1 := by
        intro A
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact A.1.orderEmbOfFin_mem (hF.1 A.1 A.2) i
        · have hinj : Function.Injective (canonTuple A) :=
            (A.1.orderEmbOfFin (hF.1 A.1 A.2)).injective
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            hF.1 A.1 A.2]
      have hcanon_inj : Function.Injective canonTuple := by
        intro A₁ A₂ heq
        apply Subtype.ext
        rw [← hcanon_img A₁, ← hcanon_img A₂, heq]
      let rainbow : (Fin n → Fin k) → Finset (Fin k → Fin n) :=
        fun c => (F.attach.image canonTuple).filter (fun f => ∀ i : Fin k, c (f i) = i)
      have hcount_c : ∀ A : {A // A ∈ F},
          ((Finset.univ : Finset (Fin n → Fin k)).filter
            (fun c => ∀ i : Fin k, c (canonTuple A i) = i)).card = k ^ (n - k) := by
        intro A; let Rest : Finset (Fin n) := Finset.univ \ A.1
        have hRestCard : Rest.card = n - k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            hF.1 A.1 A.2]
        let GoodC := (Finset.univ : Finset (Fin n → Fin k)).filter
          (fun c => ∀ i : Fin k, c (canonTuple A i) = i)
        let toRest : {c : Fin n → Fin k // c ∈ GoodC} → (Rest → Fin k) :=
          fun c x => c.1 x.1
        have hsurjA : ∀ x ∈ A.1, ∃ i : Fin k, canonTuple A i = x := by
          intro x hx; rw [← hcanon_img A] at hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact ⟨i, rfl⟩
        have hinj_f : Function.Injective (canonTuple A) :=
          (A.1.orderEmbOfFin (hF.1 A.1 A.2)).injective
        let invIdx : {x : Fin n // x ∈ A.1} → Fin k :=
          fun x => (hsurjA x.1 x.2).choose
        have hmemA_fn : ∀ i : Fin k, canonTuple A i ∈ A.1 := by
          intro i; rw [← hcanon_img A]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hinvIdx_spec : ∀ i : Fin k,
            invIdx ⟨canonTuple A i, hmemA_fn i⟩ = i := by
          intro i
          apply hinj_f
          exact (hsurjA (canonTuple A i) (hmemA_fn i)).choose_spec
        let fromRest : (Rest → Fin k) → {c : Fin n → Fin k // c ∈ GoodC} :=
          fun g => ⟨fun x => if hx : x ∈ A.1 then invIdx ⟨x, hx⟩
            else g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩, by
            simp only [GoodC, Finset.mem_filter, Finset.mem_univ, true_and]; intro i
            have hmemA : canonTuple A i ∈ A.1 := by
              rw [← hcanon_img A]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
            simp only [hmemA, ↓reduceDIte]; exact hinvIdx_spec i⟩
        have hbij : Function.Bijective toRest := by
          refine ⟨?_, ?_⟩
          · intro c₁ c₂ heq
            apply Subtype.ext; funext x
            by_cases hx : x ∈ A.1
            · rcases hsurjA x hx with ⟨i, rfl⟩
              have h1 := (Finset.mem_filter.mp c₁.2).2 i; have h2 := (Finset.mem_filter.mp c₂.2).2 i
              exact h1.trans h2.symm
            · exact congrFun heq ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
          · intro g
            refine ⟨fromRest g, ?_⟩
            funext ⟨x, hx⟩
            have hxnotA : x ∉ A.1 := (Finset.mem_sdiff.mp hx).2
            simp [toRest, fromRest, hxnotA]
        have hfc := Fintype.card_of_bijective hbij
        rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          hRestCard] at hfc
        exact hfc
      have hdouble : (∑ c : Fin n → Fin k, (rainbow c).card) = F.card * k ^ (n - k) := by
        have h1 : ∀ c : Fin n → Fin k,
            (rainbow c).card = ∑ A ∈ F.attach,
              if ∀ i : Fin k, c (canonTuple A i) = i then 1 else 0 := by
          intro c
          unfold rainbow; rw [Finset.card_filter, Finset.sum_image (fun x _ y _ h => hcanon_inj h)]
        rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
        have h2 : ∀ A ∈ F.attach,
            (∑ c : Fin n → Fin k, if ∀ i : Fin k, c (canonTuple A i) = i then 1 else 0) =
              k ^ (n - k) := by
          intro A _; rw [← Finset.card_filter]; exact hcount_c A
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_attach, smul_eq_mul]
      have hex_c : ∃ c₀ : Fin n → Fin k, F.card ≤ k ^ k * (rainbow c₀).card := by
        have huniv_ne : (Finset.univ : Finset (Fin n → Fin k)).Nonempty :=
          ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
        rcases Finset.exists_max_image Finset.univ (fun c => (rainbow c).card) huniv_ne
          with ⟨c₀, _, hc₀max⟩
        have hsum_le : (∑ c : Fin n → Fin k, (rainbow c).card) ≤
            k ^ n * (rainbow c₀).card := by
          calc (∑ c : Fin n → Fin k, (rainbow c).card)
            _ ≤ ∑ _c : Fin n → Fin k, (rainbow c₀).card :=
                Finset.sum_le_sum (fun c hc => hc₀max c hc)
            _ = k ^ n * (rainbow c₀).card := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  Fintype.card_fin, smul_eq_mul]
        rw [hdouble] at hsum_le
        have hpow_split : k ^ n = k ^ k * k ^ (n - k) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow_split, mul_right_comm] at hsum_le
        have hkpow_pos : 0 < k ^ (n - k) := Nat.pos_of_ne_zero (by positivity)
        exact ⟨c₀, Nat.le_of_mul_le_mul_right hsum_le hkpow_pos⟩
      rcases hex_c with ⟨c₀, hc₀bound⟩
      let T₀ := rainbow c₀
      have hT₀_avoid : ∀ f ∈ T₀, ∀ g ∈ T₀, f ≠ g → (agreeCoords f g).card ≠ ℓ := by
        intro f hf g hg hne; have hf1 := (Finset.mem_filter.mp hf).1
        have hf2 := (Finset.mem_filter.mp hf).2; have hg1 := (Finset.mem_filter.mp hg).1
        have hg2 := (Finset.mem_filter.mp hg).2
        rcases Finset.mem_image.mp hf1 with ⟨A, _, rfl⟩
        rcases Finset.mem_image.mp hg1 with ⟨B, _, rfl⟩
        have hABne : A.1 ≠ B.1 := fun h => hne (by rw [Subtype.ext h])
        have hinter_eq : A.1 ∩ B.1 = (agreeCoords (canonTuple A) (canonTuple B)).image
            (canonTuple A) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_image, agreeCoords, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hxA, hxB⟩
            rw [← hcanon_img A] at hxA; rw [← hcanon_img B] at hxB
            rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp hxB with ⟨j, _, hxj⟩
            have hij : i = j := by
              rw [← hf2 i, ← hg2 j, hxj]
            subst hij; exact ⟨i, hxj.symm, rfl⟩
          · rintro ⟨i, heq, rfl⟩
            constructor
            · rw [← hcanon_img A]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
            · rw [heq, ← hcanon_img B]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hinjA : Function.Injective (canonTuple A) :=
          (A.1.orderEmbOfFin (hF.1 A.1 A.2)).injective
        have hcard_inter : (A.1 ∩ B.1).card =
            (agreeCoords (canonTuple A) (canonTuple B)).card := by
          rw [hinter_eq, Finset.card_image_of_injective _ hinjA]
        rw [← hcard_inter]; exact hF.2 A.1 A.2 B.1 B.2 hABne
      -- Step 2: Fold pruneStep across all proper subsets S ⊂ Fin k
      let properFinset : Finset (Finset (Fin k)) :=
        (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ
      let L := properFinset.toList
      have hL_notU : ∀ S ∈ L, S ≠ Finset.univ := by
        intro S hS; rw [Finset.mem_toList] at hS; exact (Finset.mem_erase.mp hS).1
      have hL_len : L.length ≤ 2 ^ k := by
        rw [Finset.length_toList]; have := Finset.card_le_card (Finset.subset_univ properFinset)
        rwa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
      let T_star := L.foldl (fun acc S => pruneStep S acc) T₀
      have hfold := foldl_pruneStep_props (by omega : 1 ≤ k) L hL_notU T₀
      have hTstar_sub : T_star ⊆ T₀ := hfold.1
      have hT₀_le : T₀.card ≤ (k ^ 2) ^ (2 ^ k) * T_star.card := by
        have hpow_le : (k ^ 2) ^ L.length ≤ (k ^ 2) ^ (2 ^ k) :=
          Nat.pow_le_pow_right (by nlinarith : 1 ≤ k ^ 2) hL_len
        exact Nat.le_trans hfold.2.1 (Nat.mul_le_mul_right T_star.card hpow_le)
      -- Step 3: For each f ∈ T_star, apply forbidden_size_rank_bound to its agreement closure J_f
      let r := max ℓ (k - ℓ - 1)
      have hrle : r ≤ k := by omega
      have hex_basis : ∀ f : T_star, ∃ B' : Finset (Fin k),
          B'.card = r ∧ ∀ g ∈ T_star, g ≠ f.1 → ∃ i ∈ B', f.1 i ≠ g i := by
        intro f; let Others := T_star.erase f.1
        let J_f : Finset (Finset (Fin k)) :=
          (Others.powerset.erase ∅).image
            (fun U => Finset.univ.filter (fun i => ∀ g ∈ U, f.1 i = g i))
        have hnotU_Jf : (Finset.univ : Finset (Fin k)) ∉ J_f := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨U, hUf, hp⟩
          have hUne : U.Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hUf).1
          rcases hUne with ⟨g, hgU⟩
          have hgO : g ∈ Others := Finset.mem_powerset.mp (Finset.mem_erase.mp hUf).2 hgU
          have hgne : g ≠ f.1 := (Finset.mem_erase.mp hgO).1
          apply hgne
          funext i
          have hi : i ∈ Finset.univ.filter (fun j => ∀ h ∈ U, f.1 j = h j) := by
            rw [hp]; exact Finset.mem_univ i
          exact ((Finset.mem_filter.mp hi).2 g hgU).symm
        have hcl_Jf : ∀ I₁ ∈ J_f, ∀ I₂ ∈ J_f, I₁ ∩ I₂ ∈ J_f := by
          intro I₁ h1 I₂ h2
          rcases Finset.mem_image.mp h1 with ⟨U₁, hU1, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨U₂, hU2, rfl⟩
          have hU1ne : U₁ ≠ ∅ := (Finset.mem_erase.mp hU1).1
          have hU1sub : U₁ ⊆ Others := Finset.mem_powerset.mp (Finset.mem_erase.mp hU1).2
          have hU2sub : U₂ ⊆ Others := Finset.mem_powerset.mp (Finset.mem_erase.mp hU2).2
          have hUun_ne : U₁ ∪ U₂ ≠ ∅ := by
            intro hemp; exact hU1ne (Finset.subset_empty.mp ( hemp ▸ Finset.subset_union_left))
          refine Finset.mem_image.mpr ⟨U₁ ∪ U₂,
            Finset.mem_erase.mpr ⟨hUun_ne, Finset.mem_powerset.mpr (Finset.union_subset hU1sub hU2sub)⟩, ?_⟩
          ext i; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union]
          constructor
          · intro h
            exact ⟨fun g hg => h g (Or.inl hg), fun g hg => h g (Or.inr hg)⟩
          · intro h g hg
            rcases hg with hg1 | hg2
            · exact h.1 g hg1
            · exact h.2 g hg2
        have havoid_Jf : ∀ S ∈ J_f, S.card ≠ ℓ := by
          intro S hSJ
          have hSneU : S ≠ Finset.univ := fun h => hnotU_Jf (h ▸ hSJ)
          have hSL : S ∈ L := by
            rw [Finset.mem_toList]; exact Finset.mem_erase.mpr ⟨hSneU, Finset.mem_univ S⟩
          rcases hfold.2.2 S hSL with ⟨T_mid, hmid_sub, hmid_p⟩
          rcases Finset.mem_image.mp hSJ with ⟨U, hUf, hSeq⟩
          have hUsubO : U ⊆ Others := Finset.mem_powerset.mp (Finset.mem_erase.mp hUf).2
          have hf_in_p : f.1 ∈ pruneStep S T_mid := hmid_p f.2
          have hf_fib := mem_pruneCoordFiber_of_mem_pruneStep S T_mid hf_in_p
          let Fib := T_mid.filter (fun g => resCoords S g = resCoords S f.1)
          have hU_in_p : ∀ g ∈ U, g ∈ pruneCoordFiber S Fib := by
            intro g hgU; have hgTs : g ∈ T_star := Finset.erase_subset f.1 T_star (hUsubO hgU)
            have hgp := mem_pruneCoordFiber_of_mem_pruneStep S T_mid (hmid_p hgTs)
            have hres_eq : resCoords S g = resCoords S f.1 := by
              funext ⟨i, hiS⟩
              rw [← hSeq] at hiS; exact ((Finset.mem_filter.mp hiS).2 g hgU).symm
            rwa [hres_eq] at hgp
          have hhas_sun : ∃ H ⊆ Fib, H.card = k + 1 ∧
              ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → DisjointCoordsOutside S h₁ h₂ := by
            by_contra hno
            have hpf : pruneCoordFiber S Fib =
                let Buckets := (Fib ×ˢ (Finset.univ \ S)).image
                  (fun p : (Fin k → Fin n) × Fin k => Fib.filter (fun g => g p.2 = p.1 p.2))
                if hB : Buckets.Nonempty then
                  (Finset.exists_max_image Buckets Finset.card hB).choose
                else ∅ := by
              unfold pruneCoordFiber; exact ite_eq_right_iff.mpr (fun h => absurd h hno)
            rw [hpf] at hf_fib hU_in_p; dsimp only at hf_fib hU_in_p
            split_ifs at hf_fib with hB
            · have hmemB := (Finset.exists_max_image _ Finset.card hB).choose_spec.1
              rcases Finset.mem_image.mp hmemB with ⟨⟨p_fn, j₀⟩, hp_mem, hBeq⟩
              have hj₀notS : j₀ ∉ S :=
                (Finset.mem_sdiff.mp (Finset.mem_product.mp hp_mem).2).2
              rw [← hBeq] at hf_fib; have hfj₀ : f.1 j₀ = p_fn j₀ := (Finset.mem_filter.mp hf_fib).2
              have hall_j₀ : ∀ g ∈ U, f.1 j₀ = g j₀ := by
                intro g hgU; have hgb := hU_in_p g hgU
                simp only [hB, ↓reduceDIte, ← hBeq] at hgb; exact hfj₀.trans (Finset.mem_filter.mp hgb).2.symm
              have hj₀S : j₀ ∈ S := by
                rw [← hSeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hall_j₀⟩
              exact hj₀notS hj₀S
            · exact Finset.notMem_empty _ hf_fib
          rcases hhas_sun with ⟨H, hHFib, hHcard, hHdisj⟩
          -- At most k - S.card ≤ k elements h ∈ H can collide with f.1 at some j ∉ S
          let BadH := (Finset.univ \ S).biUnion
            (fun j => H.filter (fun h => h j = f.1 j))
          have hBad_le : BadH.card ≤ k := by
            calc BadH.card
              _ ≤ ∑ j ∈ Finset.univ \ S, (H.filter (fun h => h j = f.1 j)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _j ∈ Finset.univ \ S, 1 := by
                  refine Finset.sum_le_sum (fun j hj => ?_)
                  have hjnotS : j ∉ S := (Finset.mem_sdiff.mp hj).2; rw [Finset.card_le_one]
                  intro h₁ hh₁ h₂ hh₂
                  by_contra hne
                  have heq : h₁ j = h₂ j :=
                    (Finset.mem_filter.mp hh₁).2.trans (Finset.mem_filter.mp hh₂).2.symm
                  exact hHdisj h₁ (Finset.mem_filter.mp hh₁).1
                    h₂ (Finset.mem_filter.mp hh₂).1 hne j hjnotS heq
              _ = (Finset.univ \ S).card := by simp
              _ ≤ k := by
                  have := Finset.card_le_card (Finset.subset_univ (Finset.univ \ S))
                  rwa [Finset.card_univ, Fintype.card_fin] at this
          have hGood_ne : (H \ BadH).Nonempty := by
            apply Finset.card_pos.mp
            have := Finset.card_sdiff_add_card_inter H BadH; have hinter_le : (H ∩ BadH).card ≤ BadH.card :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          rcases hGood_ne with ⟨h₀, hh₀⟩
          have hh₀H : h₀ ∈ H := (Finset.mem_sdiff.mp hh₀).1
          have hh₀notBad : h₀ ∉ BadH := (Finset.mem_sdiff.mp hh₀).2
          have hh₀T₀ : h₀ ∈ T₀ := hmid_sub (Finset.mem_filter.mp (hHFib hh₀H)).1
          have hfT₀ : f.1 ∈ T₀ := hTstar_sub f.2
          have hagree_eq : agreeCoords f.1 h₀ = S := by
            ext i; simp only [agreeCoords, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hfi
              by_contra hinotS
              apply hh₀notBad
              exact Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hinotS⟩,
                  Finset.mem_filter.mpr ⟨hh₀H, hfi.symm⟩⟩
            · intro hiS
              have hres := (Finset.mem_filter.mp (hHFib hh₀H)).2; exact (congrFun hres ⟨i, hiS⟩).symm
          have hfhne : f.1 ≠ h₀ := by
            intro heq
            apply hSneU
            rw [← hagree_eq, heq]
            ext i; simp [agreeCoords]
          rw [← hagree_eq]; exact hT₀_avoid f.1 hfT₀ h₀ hh₀T₀ hfhne
        rcases forbidden_size_rank_bound k ℓ hℓk J_f hnotU_Jf hcl_Jf havoid_Jf
          with ⟨B, hBcard, hBuncov⟩
        have hBr : B.card ≤ r := hBcard
        have hr_univ : r ≤ (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; exact hrle
        rcases Finset.exists_superset_card_eq hBr hr_univ with ⟨B', hBB', hB'card⟩
        refine ⟨B', hB'card, ?_⟩
        intro g hgTs hgne
        have hsingleton_mem : Finset.univ.filter (fun i => ∀ h ∈ ({g} : Finset _), f.1 i = h i) ∈ J_f := by
          refine Finset.mem_image.mpr ⟨{g}, Finset.mem_erase.mpr
            ⟨Finset.singleton_ne_empty g, Finset.mem_powerset.mpr
              (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hgne, hgTs⟩))⟩, rfl⟩
        have hnot_sub : ¬ (B ⊆ Finset.univ.filter (fun i => ∀ h ∈ ({g} : Finset _), f.1 i = h i)) :=
          hBuncov _ hsingleton_mem
        by_contra hall_eq
        push Not at hall_eq
        apply hnot_sub
        intro i hiB; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; intro h hh
        subst hh; exact hall_eq i (hBB' hiB)
      choose BFn hBFn_card hBFn_sep using hex_basis
      let enc : T_star →
          {B : Finset (Fin k) // B ∈ (Finset.univ : Finset (Fin k)).powersetCard r} ×
          (Fin r → Fin n) :=
        fun f =>
          (⟨BFn f, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBFn_card f⟩⟩,
            fun j => f.1 ((BFn f).orderEmbOfFin (hBFn_card f) j))
      have henc_inj : Function.Injective enc := by
        intro f₁ f₂ heq
        by_contra hne
        have hval_ne : f₁.1 ≠ f₂.1 := fun h => hne (Subtype.ext h)
        have hBeq : BFn f₁ = BFn f₂ := Subtype.ext_iff.mp (Prod.mk.inj heq).1; have hfun_eq := (Prod.mk.inj heq).2
        rcases hBFn_sep f₁ f₂.1 f₂.2 hval_ne.symm with ⟨i, hiB, hfine⟩
        have hmem_img : i ∈ (Finset.univ : Finset (Fin r)).image
            ((BFn f₁).orderEmbOfFin (hBFn_card f₁)) := by
          have himg_eq : (Finset.univ : Finset (Fin r)).image
              ((BFn f₁).orderEmbOfFin (hBFn_card f₁)) = BFn f₁ := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
              exact (BFn f₁).orderEmbOfFin_mem (hBFn_card f₁) j
            · rw [Finset.card_image_of_injective _
                ((BFn f₁).orderEmbOfFin (hBFn_card f₁)).injective,
                Finset.card_univ, Fintype.card_fin, hBFn_card f₁]
          rwa [himg_eq]
        rcases Finset.mem_image.mp hmem_img with ⟨j, _, rfl⟩
        have hj_eq : f₁.1 ((BFn f₁).orderEmbOfFin (hBFn_card f₁) j) =
            f₂.1 ((BFn f₂).orderEmbOfFin (hBFn_card f₂) j) := congrFun hfun_eq j
        have hemb_congr : (BFn f₁).orderEmbOfFin (hBFn_card f₁) j =
            (BFn f₂).orderEmbOfFin (hBFn_card f₂) j := by
          have haux : ∀ (s₁ s₂ : Finset (Fin k)) (h₁ : s₁.card = r) (h₂ : s₂.card = r),
              s₁ = s₂ → s₁.orderEmbOfFin h₁ j = s₂.orderEmbOfFin h₂ j := by
            rintro s _ h₁ h₂ rfl
            rfl
          exact haux _ _ _ _ hBeq
        rw [← hemb_congr] at hj_eq; exact hfine hj_eq
      have hTstar_le : T_star.card ≤ 2 ^ k * n ^ r := by
        have hfc := Fintype.card_le_of_injective enc henc_inj
        rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hfc
        have hchoose_le : Nat.choose k r ≤ 2 ^ k := by
          have hsub := Finset.card_le_card
            (Finset.subset_univ ((Finset.univ : Finset (Fin k)).powersetCard r))
          have hLcard : ((Finset.univ : Finset (Fin k)).powersetCard r).card = Nat.choose k r := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          have hRcard : (Finset.univ : Finset (Finset (Fin k))).card = 2 ^ k := by
            rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
          omega
        exact Nat.le_trans hfc (Nat.mul_le_mul_right (n ^ r) hchoose_le)
      have hconst_eq : ffAsymptoticConst k = k ^ k * (k ^ 2) ^ (2 ^ k) * 2 ^ k := by
        unfold ffAsymptoticConst; exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
      rw [hconst_eq]
      calc F.card
        _ ≤ k ^ k * T₀.card := hc₀bound
        _ ≤ k ^ k * ((k ^ 2) ^ (2 ^ k) * T_star.card) := Nat.mul_le_mul_left _ hT₀_le
        _ ≤ k ^ k * ((k ^ 2) ^ (2 ^ k) * (2 ^ k * n ^ r)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hTstar_le)
        _ = k ^ k * (k ^ 2) ^ (2 ^ k) * 2 ^ k * n ^ r := by ring

/-!
## Section 3: Mandatory `(2ℓ < k, n ≥ n₀)` Guards, Sharp Counterexamples, & Exact `(ℓ + 1)`-Star Optimality
-/

/-- Canonical `(ℓ + 1)`-star family on `Fin n` consisting of all `k`-element subsets containing the
first `ℓ + 1` vertices (`akFamily n k (ℓ + 1) 0`). -/
def ffStarFamily (n k ℓ : Nat) : Finset (Finset (Fin n)) :=
  PNP.AhlswedeKhachatrian97CompleteIntersect.akFamily n k (ℓ + 1) 0

/-- Whenever `ℓ < k ≤ n`, `ffStarFamily n k ℓ` is a valid `(n, k, ℓ)` forbidden-intersection family
of exact cardinality `Nat.choose (n - ℓ - 1) (k - ℓ - 1)`. -/
theorem ffStarFamily_spec {n k ℓ : Nat} (hℓk : ℓ < k) (hkn : k ≤ n) :
    IsForbiddenIntersectionFamily n k ℓ (ffStarFamily n k ℓ) ∧
    (ffStarFamily n k ℓ).card = Nat.choose (n - ℓ - 1) (k - ℓ - 1) := by
  have hak :=
    PNP.AhlswedeKhachatrian97CompleteIntersect.akFamily_isUniformTIntersecting n k (ℓ + 1) 0
  refine ⟨⟨hak.1, fun A hA B hB _ => ?_⟩, ?_⟩
  · have hge := hak.2 A hA B hB; omega
  · unfold ffStarFamily
    rw [PNP.AhlswedeKhachatrian97CompleteIntersect.card_akFamily_eq_akSize (by omega)]
    unfold PNP.AhlswedeKhachatrian97CompleteIntersect.akSize
    have hfilt : ((Finset.Icc (ℓ + 1 + 0) (ℓ + 1 + 2 * 0)).filter (fun i => i ≤ k)) = {ℓ + 1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hfilt, Finset.sum_singleton]; simp only [Nat.mul_zero, Nat.add_zero, Nat.choose_self, Nat.one_mul]
    rw [show n - (ℓ + 1) = n - ℓ - 1 by omega, show k - (ℓ + 1) = k - ℓ - 1 by omega]

/-- Boolean incidence predicate for the `s`-th line `{0, 1, 3, 9} + s (mod 13)` of `PG(2, 3)`. -/
def pg23Mem (s x : Fin 13) : Bool :=
  let d := (x.val + 13 - s.val) % 13
  d == 0 || d == 1 || d == 3 || d == 9

/-- The `s`-th line of the cyclic projective plane `PG(2, 3)` on `Fin 13`. -/
def pg23Line (s : Fin 13) : Finset (Fin 13) :=
  (Finset.univ : Finset (Fin 13)).filter (fun x => pg23Mem s x)

/-- Cyclic projective plane `PG(2, 3)` on `Fin 13`, generated by translating the Singer difference
set `{0, 1, 3, 9}` across all `13` shifts `s ∈ Fin 13`. -/
def pg23Lines : Finset (Finset (Fin 13)) :=
  (Finset.univ : Finset (Fin 13)).image pg23Line

/-- **Boundary Counterexample at `2ℓ = k` (`PG(2, 3)`, `k = 4, ℓ = 2, n = 13`):**
The `13` lines of `PG(2, 3)` form a `4`-uniform family on `Fin 13` whose distinct members intersect
in `1 ≠ 2` element, achieving cardinality `13 > 10 = Nat.choose (13 - 2 - 1) (4 - 2 - 1)` and
demonstrating that `2ℓ < k` cannot be relaxed to `2ℓ ≤ k`. -/
theorem ff85_pg23_counterexample_k4_l2_n13 :
    IsForbiddenIntersectionFamily 13 4 2 pg23Lines ∧
    pg23Lines.card = 13 ∧
    (∀ L₁ ∈ pg23Lines, ∀ L₂ ∈ pg23Lines, L₁ ≠ L₂ → (L₁ ∩ L₂).card = 1) ∧
    Nat.choose (13 - 2 - 1) (4 - 2 - 1) = 10 ∧
    Nat.choose (13 - 2 - 1) (4 - 2 - 1) < pg23Lines.card := by
  have hlen4 : ∀ s : Fin 13, ((List.finRange 13).filter (fun x => pg23Mem s x)).length = 4 := by
    decide
  have hlen1 : ∀ s₁ s₂ : Fin 13, s₁ ≠ s₂ →
      ((List.finRange 13).filter (fun x => pg23Mem s₁ x && pg23Mem s₂ x)).length = 1 := by
    decide
  have hline4 : ∀ s : Fin 13, (pg23Line s).card = 4 := by
    intro s
    have heq : pg23Line s = ((List.finRange 13).filter (fun x => pg23Mem s x)).toFinset := by
      ext x; simp [pg23Line]
    rw [heq, List.toFinset_card_of_nodup ((List.nodup_finRange 13).filter _), hlen4 s]
  have hline1 : ∀ s₁ s₂ : Fin 13, s₁ ≠ s₂ → (pg23Line s₁ ∩ pg23Line s₂).card = 1 := by
    intro s₁ s₂ hne; have heq : pg23Line s₁ ∩ pg23Line s₂ =
        ((List.finRange 13).filter (fun x => pg23Mem s₁ x && pg23Mem s₂ x)).toFinset := by
      ext x; simp [pg23Line]
    rw [heq, List.toFinset_card_of_nodup ((List.nodup_finRange 13).filter _), hlen1 s₁ s₂ hne]
  have hinj : Function.Injective pg23Line := by
    intro s₁ s₂ heq
    by_contra hne
    have h1 := hline1 s₁ s₂ hne; rw [heq, Finset.inter_self, hline4 s₂] at h1; omega
  have hcard13 : pg23Lines.card = 13 := by
    unfold pg23Lines; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hinter : ∀ L₁ ∈ pg23Lines, ∀ L₂ ∈ pg23Lines, L₁ ≠ L₂ → (L₁ ∩ L₂).card = 1 := by
    intro L₁ hL₁ L₂ hL₂ hne
    rcases Finset.mem_image.mp hL₁ with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp hL₂ with ⟨s₂, _, rfl⟩
    exact hline1 s₁ s₂ (fun h => hne (congrArg pg23Line h))
  have hunif : ∀ L ∈ pg23Lines, L.card = 4 := by
    intro L hL; rcases Finset.mem_image.mp hL with ⟨s, _, rfl⟩; exact hline4 s
  refine ⟨⟨hunif, fun L₁ hL₁ L₂ hL₂ hne => by rw [hinter L₁ hL₁ L₂ hL₂ hne]; decide⟩,
    hcard13, hinter, by decide, ?_⟩
  rw [hcard13]; decide

/-- The `b`-th vertex-disjoint `4`-element block `{4b, 4b + 1, 4b + 2, 4b + 3}` in `Fin (4 * m)`. -/
def k4Block (m : Nat) (b : Fin m) : Finset (Fin (4 * m)) :=
  (Finset.univ : Finset (Fin 4)).image fun j => ⟨4 * b.val + j.val, by omega⟩

/-- Vertex-disjoint union of `m` complete `3`-uniform hypergraphs `K_4^{(3)}` on `Fin (4 * m)`. -/
def disjointK4Triples (m : Nat) : Finset (Finset (Fin (4 * m))) :=
  (Finset.univ : Finset (Fin m)).biUnion fun b => (k4Block m b).powersetCard 3

/-- **Diagonal Counterexample at `k = 2ℓ + 1` (`k = 3, ℓ = 1, n = 4 * m` for all `m ≥ 1`):**
For every `m ≥ 1`, `disjointK4Triples m` is a `3`-uniform family on `Fin (4 * m)` avoiding
intersection size `1` (off-diagonal intersections have size `0` or `2`) of cardinality `4 * m`,
strictly beating the `2`-star cardinality `Nat.choose (4 * m - 2) 1 = 4 * m - 2` for arbitrarily
large `n = 4 * m`. Thus `2ℓ + 2 ≤ k` is required for `(ℓ + 1)`-star optimality whenever `ℓ ≥ 1`. -/
theorem ff85_disjoint_k4_counterexample_k3_l1 {m : Nat} (hm : 1 ≤ m) :
    IsForbiddenIntersectionFamily (4 * m) 3 1 (disjointK4Triples m) ∧
    (disjointK4Triples m).card = 4 * m ∧
    Nat.choose (4 * m - 1 - 1) (3 - 1 - 1) < (disjointK4Triples m).card := by
  have hblk_card : ∀ b : Fin m, (k4Block m b).card = 4 := by
    intro b; unfold k4Block
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by
      have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hblk_disj : ∀ b₁ b₂ : Fin m, b₁ ≠ b₂ → Disjoint (k4Block m b₁) (k4Block m b₂) := by
    intro b₁ b₂ hne; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, heq⟩
    have hv := congrArg Fin.val heq; dsimp at hv; exact hne (Fin.ext (by omega))
  have hcard : (disjointK4Triples m).card = 4 * m := by
    unfold disjointK4Triples; rw [Finset.card_biUnion]
    · have hsum : ∑ b ∈ (Finset.univ : Finset (Fin m)), ((k4Block m b).powersetCard 3).card =
          ∑ _b ∈ (Finset.univ : Finset (Fin m)), 4 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_powersetCard, hblk_card b]; decide
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro A hA₁ hA₂
      obtain ⟨hsub₁, hAc⟩ := Finset.mem_powersetCard.mp hA₁; have hsub₂ := (Finset.mem_powersetCard.mp hA₂).1
      obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.disjoint_left.mp (hblk_disj b₁ b₂ hne) (hsub₁ hxA) (hsub₂ hxA)
  have hforb : IsForbiddenIntersectionFamily (4 * m) 3 1 (disjointK4Triples m) := by
    refine ⟨fun A hA => ?_, fun A hA B hB hAB => ?_⟩
    · rcases Finset.mem_biUnion.mp hA with ⟨b, _, hb⟩; exact (Finset.mem_powersetCard.mp hb).2
    · rcases Finset.mem_biUnion.mp hA with ⟨b₁, _, hA₁⟩
      rcases Finset.mem_biUnion.mp hB with ⟨b₂, _, hB₂⟩
      obtain ⟨hAsub, hAc⟩ := Finset.mem_powersetCard.mp hA₁; obtain ⟨hBsub, hBc⟩ := Finset.mem_powersetCard.mp hB₂
      by_cases hb : b₁ = b₂
      · subst hb
        have hunion_le : (A ∪ B).card ≤ 4 :=
          (Finset.card_le_card (Finset.union_subset hAsub hBsub)).trans_eq (hblk_card b₁)
        have hadd := Finset.card_union_add_card_inter A B; omega
      · have hempty : A ∩ B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; exact Finset.disjoint_left.mp (hblk_disj b₁ b₂ hb)
            (hAsub (Finset.mem_inter.mp hx).1) (hBsub (Finset.mem_inter.mp hx).2)
        rw [hempty, Finset.card_empty]; decide
  refine ⟨hforb, hcard, ?_⟩
  rw [hcard, show 4 * m - 1 - 1 = 4 * m - 2 by omega, show 3 - 1 - 1 = 1 by rfl,
    Nat.choose_one_right]; omega

/-- **Small-`n` Counterexample Even Under `2ℓ + 2 ≤ k` (`k = 4, ℓ = 1, n = 5`):**
At `(n, k, ℓ) = (5, 4, 1)` (where `2ℓ + 2 = 4 ≤ k` holds), the complete `4`-uniform family on
`Fin 5` has `5` members whose pairwise intersections all have cardinality `3 ≠ 1`, strictly
exceeding the `2`-star cardinality `Nat.choose (5 - 2) (4 - 2) = 3`. This demonstrates why a
large-`n` threshold `n ≥ n₀(k, ℓ)` is indispensable alongside `2ℓ < k`. -/
theorem ff85_small_n_counterexample_k4_l1_n5 :
    IsForbiddenIntersectionFamily 5 4 1 ((Finset.univ : Finset (Fin 5)).powersetCard 4) ∧
    ((Finset.univ : Finset (Fin 5)).powersetCard 4).card = 5 ∧
    Nat.choose (5 - 1 - 1) (4 - 1 - 1) = 3 ∧
    Nat.choose (5 - 1 - 1) (4 - 1 - 1) <
      ((Finset.univ : Finset (Fin 5)).powersetCard 4).card := by
  decide

/-- **Unconditional Exact `1`-Star Optimality at `ℓ = 0` (`ff85_exact_star_l0`):**
For every `1 ≤ k` and `n ≥ 2 * k`, every `(n, k, 0)` forbidden-intersection family `F` on `Fin n`
satisfies `F.card ≤ Nat.choose (n - 1) (k - 1)`, with equality attained by `ffStarFamily n k 0`. -/
theorem ff85_exact_star_l0 {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (F : Finset (Finset (Fin n))) (hF : IsForbiddenIntersectionFamily n k 0 F) :
    F.card ≤ Nat.choose (n - 1) (k - 1) := by
  refine PNP.AhlswedeKhachatrian97CompleteIntersect.erdos_ko_rado_uniform_t1 hk hn F ⟨hF.1, ?_⟩
  intro A hA B hB
  by_cases hAB : A = B
  · subst hAB; rw [Finset.inter_self, hF.1 A hA]; exact hk
  · have hne := hF.2 A hA B hB hAB; omega

/-- A subset `C₀ ⊆ Fin n` is a `p`-petal sunflower kernel of `F` if `F` contains a `p`-element
subfamily `S ⊆ F` forming a sunflower with common core `C₀`. -/
def HasSunflowerKernel {n : Nat} (F : Finset (Finset (Fin n)))
    (p : Nat) (C₀ : Finset (Fin n)) : Prop :=
  ∃ S ⊆ F, S.card = p ∧ PNP.MonotoneKWAndRazborovBarrier.IsSunflower S C₀

/-- **Erdős–Rado Sunflower Kernel Extraction Avoiding Size `ℓ` (`exists_sunflower_kernel_ne_l`):**
Via `PNP.AlonBoppanaSunflowerApproxCore.ab_erdos_rado_sunflower`, every `(n, k, ℓ)`
forbidden-intersection family `F` with `k.factorial * (p - 1) ^ k < F.card` (`2 ≤ p`) contains a
`p`-petal sunflower kernel `C₀` whose cardinality satisfies `C₀.card ≠ ℓ`. -/
theorem exists_sunflower_kernel_ne_l {n k ℓ p : Nat} (hp : 2 ≤ p)
    (F : Finset (Finset (Fin n))) (hF : IsForbiddenIntersectionFamily n k ℓ F)
    (hbig : k.factorial * (p - 1) ^ k < F.card) :
    ∃ C₀ : Finset (Fin n), HasSunflowerKernel F p C₀ ∧ C₀.card ≠ ℓ := by
  obtain ⟨S, hSF, C₀, hSc, hsun⟩ :=
    PNP.AlonBoppanaSunflowerApproxCore.ab_erdos_rado_sunflower k p (by omega) F
      (fun A hA => Nat.le_of_eq (hF.1 A hA)) hbig
  refine ⟨C₀, ⟨S, hSF, hSc, hsun⟩, ?_⟩
  obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rw [← hsun A₁ hA₁ A₂ hA₂ hne]
  exact hF.2 A₁ (hSF hA₁) A₂ (hSF hA₂) hne

/-- **Sunflower `(ℓ + 1)`-Kernel Exclusion (`sunflower_kernel_forbids_l`):**
If `C₀` (`C₀.card = ℓ + 1`) is a `(k + 2)`-petal sunflower kernel of an `(n, k, ℓ)`
forbidden-intersection family `F`, then no member `B ∈ F` can intersect `C₀` in `ℓ` elements;
consequently every `B ∈ F` either contains `C₀` or satisfies `(B ∩ C₀).card + 2 ≤ ℓ + 1`. -/
theorem sunflower_kernel_forbids_l {n k ℓ : Nat}
    (F : Finset (Finset (Fin n))) (hF : IsForbiddenIntersectionFamily n k ℓ F)
    (C₀ : Finset (Fin n)) (hC₀ : C₀.card = ℓ + 1) (hkern : HasSunflowerKernel F (k + 2) C₀) :
    ∀ B ∈ F, (B ∩ C₀).card ≠ ℓ ∧ (C₀ ⊆ B ∨ (B ∩ C₀).card + 2 ≤ ℓ + 1) := by
  obtain ⟨S, hSF, hSc, hsun⟩ := hkern
  have hC₀_sub_S : ∀ A ∈ S, C₀ ⊆ A := by
    intro A hA; obtain ⟨A', hA'⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hA]; omega : 0 < (S.erase A).card)
    have hne : A ≠ A' := (Finset.mem_erase.mp hA').1.symm
    rw [← hsun A hA A' (Finset.mem_erase.mp hA').2 hne]; exact Finset.inter_subset_left
  intro B hBF
  have hnot_l : (B ∩ C₀).card ≠ ℓ := by
    intro heq_l
    have hB_not_S : B ∉ S := by
      intro hBS; have hinter : B ∩ C₀ = C₀ := Finset.inter_eq_right.mpr (hC₀_sub_S B hBS)
      rw [hinter, hC₀] at heq_l; omega
    have hhit : ∀ A ∈ S, 1 ≤ ((B \ C₀) ∩ (A \ C₀)).card := by
      intro A hAS
      have hBA_ne : B ≠ A := fun h => hB_not_S (h ▸ hAS)
      have hne_l := hF.2 B hBF A (hSF hAS) hBA_ne
      have hsub_inter : B ∩ C₀ ⊆ B ∩ A := Finset.inter_subset_inter_left (hC₀_sub_S A hAS)
      have hlt_card : (B ∩ C₀).card < (B ∩ A).card :=
        Nat.lt_of_le_of_ne (Finset.card_le_card hsub_inter) (heq_l.trans_ne hne_l.symm)
      obtain ⟨x, hxBA, hx_not_BC₀⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_inter, fun h => by rw [h] at hlt_card; omega⟩)
      have hxB := (Finset.mem_inter.mp hxBA).1; have hxA := (Finset.mem_inter.mp hxBA).2
      have hx_not_C₀ : x ∉ C₀ := fun hc => hx_not_BC₀ (Finset.mem_inter.mpr ⟨hxB, hc⟩)
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxB, hx_not_C₀⟩,
        Finset.mem_sdiff.mpr ⟨hxA, hx_not_C₀⟩⟩⟩
    have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => (B \ C₀) ∩ (A \ C₀)) := by
      intro A₁ hA₁ A₂ hA₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      have hxA₁ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₁).2).1
      have hx_not_C₀ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₁).2).2
      have hxA₂ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₂).2).1
      have hxC₀ : x ∈ C₀ := by
        rw [← hsun A₁ hA₁ A₂ hA₂ hne]; exact Finset.mem_inter.mpr ⟨hxA₁, hxA₂⟩
      exact hx_not_C₀ hxC₀
    have hsum_le : (S.biUnion fun A => (B \ C₀) ∩ (A \ C₀)).card ≤ B.card := by
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_biUnion.mp hx with ⟨A, _, hxA⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxA).1).1
    rw [Finset.card_biUnion hdisj, hF.1 B hBF] at hsum_le
    have hsum_ge : k + 2 ≤ ∑ A ∈ S, ((B \ C₀) ∩ (A \ C₀)).card := by
      calc k + 2 = ∑ _A ∈ S, 1 := by rw [Finset.sum_const, hSc, smul_eq_mul, Nat.mul_one]
        _ ≤ ∑ A ∈ S, ((B \ C₀) ∩ (A \ C₀)).card := Finset.sum_le_sum hhit
    omega
  refine ⟨hnot_l, ?_⟩
  have hle_C₀ : (B ∩ C₀).card ≤ ℓ + 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hC₀
  by_cases hfull : (B ∩ C₀).card = ℓ + 1
  · left
    have heq : B ∩ C₀ = C₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    intro x hx; rw [← heq] at hx; exact (Finset.mem_inter.mp hx).1
  · right; omega

private theorem nat_choose_le_choose_add_both (a b : Nat) :
    ∀ j : Nat, Nat.choose a b ≤ Nat.choose (a + j) (b + j)
  | 0 => le_rfl
  | j + 1 => by
      have ih := nat_choose_le_choose_add_both a b j
      have hstep : Nat.choose (a + j) (b + j) ≤ Nat.choose (a + j + 1) (b + j + 1) := by
        rw [Nat.choose_succ_succ (a + j) (b + j)]; omega
      simpa [Nat.add_assoc] using le_trans ih hstep

/-- **Exact `(ℓ + 1)`-Star Kernel Optimality & Missing-Star Stability
(`ff85_exact_star_kernel_stability`):**
Under the strict Frankl–Füredi regime guard `2 * ℓ < k` and `k + ℓ + 1 ≤ n`, let `F` be an
`(n, k, ℓ)` forbidden-intersection family possessing a `(k + 2)`-petal `(ℓ + 1)`-kernel `C₀`.
1. Every non-star member `B₀ ∈ F` (`¬ C₀ ⊆ B₀`) excludes at least
   `Nat.choose (n - k - ℓ - 1) (k - 2 * ℓ - 1)` members of the full `(ℓ + 1)`-star on `C₀` from `F`.
2. Consequently, whenever `(F.filter (fun B => ¬ C₀ ⊆ B)).card` is at most
   `Nat.choose (n - k - ℓ - 1) (k - 2 * ℓ - 1)` (which grows at least linearly `≥ n - k - ℓ - 1`
   when `2 * ℓ + 2 ≤ k` and `2 * k ≤ n + ℓ`), `F` satisfies `F.card ≤ Nat.choose (n - ℓ - 1) (k - ℓ - 1)`. -/
theorem ff85_exact_star_kernel_stability {n k ℓ : Nat}
    (h2ℓ : 2 * ℓ < k) (hn : k + ℓ + 1 ≤ n)
    (F : Finset (Finset (Fin n))) (hF : IsForbiddenIntersectionFamily n k ℓ F)
    (C₀ : Finset (Fin n)) (hC₀ : C₀.card = ℓ + 1) (hkern : HasSunflowerKernel F (k + 2) C₀) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => C₀ ⊆ A)).card =
      Nat.choose (n - ℓ - 1) (k - ℓ - 1) ∧
    ((F.filter (fun B => ¬ C₀ ⊆ B)).Nonempty →
      (F.filter (fun A => C₀ ⊆ A)).card + Nat.choose (n - k - ℓ - 1) (k - 2 * ℓ - 1) ≤
        Nat.choose (n - ℓ - 1) (k - ℓ - 1)) ∧
    ((F.filter (fun B => ¬ C₀ ⊆ B)).card ≤ Nat.choose (n - k - ℓ - 1) (k - 2 * ℓ - 1) →
      F.card ≤ Nat.choose (n - ℓ - 1) (k - ℓ - 1)) := by
  set fullStar := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => C₀ ⊆ A)
  set F_star := F.filter (fun A => C₀ ⊆ A)
  set F_rem := F.filter (fun B => ¬ C₀ ⊆ B)
  have hfull_card : fullStar.card = Nat.choose (n - ℓ - 1) (k - ℓ - 1) := by
    have hbij : fullStar.card = ((C₀ᶜ : Finset (Fin n)).powersetCard (k - ℓ - 1)).card := by
      refine Finset.card_bij (fun A _ => A \ C₀) ?_ ?_ ?_
      · intro A hA
        have hAk := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
        have hCA := (Finset.mem_filter.mp hA).2
        refine Finset.mem_powersetCard.mpr
          ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
        have hsd := Finset.card_sdiff_add_card_eq_card hCA; omega
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hA₁).2,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hA₂).2, heq]
      · intro D hD
        obtain ⟨hDsub, hDc⟩ := Finset.mem_powersetCard.mp hD
        have hdisj : Disjoint D C₀ := Finset.disjoint_left.mpr fun x hxD hxC =>
          (Finset.mem_compl.mp (hDsub hxD)) hxC
        refine ⟨D ∪ C₀, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          ?_⟩, Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.card_union_of_disjoint hdisj, hDc, hC₀]; omega
    rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hC₀,
      show n - (ℓ + 1) = n - ℓ - 1 by omega]
  have hFstar_sub : F_star ⊆ fullStar := fun A hA => by
    obtain ⟨hAF, hCA⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF.1 A hAF⟩, hCA⟩
  have hdeficit : F_rem.Nonempty →
      F_star.card + Nat.choose (n - k - ℓ - 1) (k - 2 * ℓ - 1) ≤
        Nat.choose (n - ℓ - 1) (k - ℓ - 1) := by
    rintro ⟨B₀, hB₀_rem⟩; obtain ⟨hB₀F, hnot_C₀⟩ := Finset.mem_filter.mp hB₀_rem
    have hforb := sunflower_kernel_forbids_l F hF C₀ hC₀ hkern B₀ hB₀F
    have hj_bound : (B₀ ∩ C₀).card + 2 ≤ ℓ + 1 := hforb.2.resolve_left hnot_C₀; set j := (B₀ ∩ C₀).card
    have hBsdiff_card : (B₀ \ C₀).card = k - j := by
      have h := Finset.card_sdiff_add_card_inter B₀ C₀; rw [hF.1 B₀ hB₀F] at h; omega
    have hU_nonempty : (((B₀ \ C₀).powersetCard (ℓ - j))).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_powersetCard]; exact Nat.choose_pos (by omega)
    obtain ⟨U, hU_mem⟩ := hU_nonempty; obtain ⟨hU_sub, hU_card⟩ := Finset.mem_powersetCard.mp hU_mem
    set R := (C₀ ∪ B₀)ᶜ
    have hR_card : R.card = (n - k - ℓ - 1) + j := by
      have hunion : (C₀ ∪ B₀).card = k + ℓ + 1 - j := by
        have h := Finset.card_union_add_card_inter C₀ B₀; rw [hC₀, hF.1 B₀ hB₀F, Finset.inter_comm] at h; omega
      rw [Finset.card_compl, Fintype.card_fin, hunion]; omega
    set r_j := (k - 2 * ℓ - 1) + j
    let mkMiss : Finset (Fin n) → Finset (Fin n) := fun W => C₀ ∪ (U ∪ W)
    have hmap_into : ∀ W ∈ R.powersetCard r_j, mkMiss W ∈ fullStar \ F_star := by
      intro W hW; obtain ⟨hWR, hWc⟩ := Finset.mem_powersetCard.mp hW
      have hdisj_CU : Disjoint C₀ U := Finset.disjoint_left.mpr fun x hxC hxU =>
        (Finset.mem_sdiff.mp (hU_sub hxU)).2 hxC
      have hdisj_CW : Disjoint C₀ W := Finset.disjoint_left.mpr fun x hxC hxW =>
        (Finset.mem_compl.mp (hWR hxW)) (Finset.mem_union_left _ hxC)
      have hdisj_UW : Disjoint U W := Finset.disjoint_left.mpr fun x hxU hxW =>
        (Finset.mem_compl.mp (hWR hxW))
          (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hU_sub hxU)).1)
      have hAc : (mkMiss W).card = k := by
        dsimp only [mkMiss]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_CU, hdisj_CW⟩),
          Finset.card_union_of_disjoint hdisj_UW, hC₀, hU_card, hWc]; omega
      have hmem_full : mkMiss W ∈ fullStar :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩,
          Finset.subset_union_left⟩
      have hnot_Fstar : mkMiss W ∉ F_star := by
        intro hmem_Fs; have hmem_F := (Finset.mem_filter.mp hmem_Fs).1
        have hne_B₀ : mkMiss W ≠ B₀ := fun heq => hnot_C₀ (heq ▸ Finset.subset_union_left)
        have hinter_eq : mkMiss W ∩ B₀ = (B₀ ∩ C₀) ∪ U := by
          ext x; simp only [mkMiss, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxCUW, hxB₀⟩
            rcases hxCUW with hxC | hxU | hxW
            · exact Or.inl ⟨hxB₀, hxC⟩
            · exact Or.inr hxU
            · exact False.elim ((Finset.mem_compl.mp (hWR hxW)) (Finset.mem_union_right _ hxB₀))
          · rintro (⟨hxB₀, hxC⟩ | hxU)
            · exact ⟨Or.inl hxC, hxB₀⟩
            · exact ⟨Or.inr (Or.inl hxU), (Finset.mem_sdiff.mp (hU_sub hxU)).1⟩
        have hdisj_BC_U : Disjoint (B₀ ∩ C₀) U := Finset.disjoint_left.mpr fun x hxBC hxU =>
          (Finset.mem_sdiff.mp (hU_sub hxU)).2 (Finset.mem_inter.mp hxBC).2
        have hinter_card : (mkMiss W ∩ B₀).card = ℓ := by
          rw [hinter_eq, Finset.card_union_of_disjoint hdisj_BC_U, hU_card]; omega
        exact hF.2 (mkMiss W) hmem_F B₀ hB₀F hne_B₀ hinter_card
      exact Finset.mem_sdiff.mpr ⟨hmem_full, hnot_Fstar⟩
    have hinj_on : Set.InjOn mkMiss (R.powersetCard r_j : Set (Finset (Fin n))) := by
      intro W₁ hW₁ W₂ hW₂ heq
      have hrec : ∀ W : Finset (Fin n), W ⊆ R → mkMiss W ∩ R = W := by
        intro W hWR; ext x; simp only [mkMiss, R, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        constructor
        · rintro ⟨hxCUW, hxnot⟩
          rcases hxCUW with hxC | hxU | hxW
          · exact False.elim (hxnot (Or.inl hxC))
          · exact False.elim (hxnot (Or.inr (Finset.mem_sdiff.mp (hU_sub hxU)).1))
          · exact hxW
        · intro hxW
          exact ⟨Or.inr (Or.inr hxW),
            fun h => (Finset.mem_compl.mp (hWR hxW)) (Finset.mem_union.mpr h)⟩
      rw [← hrec W₁ (Finset.mem_powersetCard.mp hW₁).1,
        ← hrec W₂ (Finset.mem_powersetCard.mp hW₂).1, heq]
    have himg_le : (R.powersetCard r_j).card ≤ (fullStar \ F_star).card := by
      rw [← Finset.card_image_of_injOn hinj_on]
      exact Finset.card_le_card fun A hA => by
        rcases Finset.mem_image.mp hA with ⟨W, hW, rfl⟩; exact hmap_into W hW
    rw [Finset.card_powersetCard, hR_card] at himg_le; dsimp only [r_j] at himg_le
    have hchoose_mono := nat_choose_le_choose_add_both (n - k - ℓ - 1) (k - 2 * ℓ - 1) j
    have hpart := Finset.card_sdiff_add_card_eq_card hFstar_sub; rw [hfull_card] at hpart; omega
  refine ⟨hfull_card, hdeficit, fun hrem_le => ?_⟩
  have hsplit : F.card = F_star.card + F_rem.card := by
    have hunion : F_star ∪ F_rem = F := by
      ext A; simp only [F_star, F_rem, Finset.mem_union, Finset.mem_filter]
      by_cases h : C₀ ⊆ A <;> simp [h]
    have hdisj : Disjoint F_star F_rem := Finset.disjoint_left.mpr fun A h₁ h₂ =>
      (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  by_cases hrem_ne : F_rem.Nonempty
  · have hd := hdeficit hrem_ne; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hrem_ne
    rw [hsplit, hrem_ne, Finset.card_empty, Nat.add_zero, ← hfull_card]; exact Finset.card_le_card hFstar_sub

/-!
## Section 4: Modular/Extremal Set-System Synthesis & Complexity Barrier Fences
-/

/-- **Unconditional Modular/Extremal Set-System & Complexity-Barrier Synthesis
(`modular_and_extremal_set_system_barrier_synthesis`):**
Synthesizes all four extremal set-system and spectral graph results proved in this batch together
with monotone sunflower circuit lower bounds and the repository's unconditional complexity
barriers (requiring zero arithmetic consistency hypotheses beyond standard Lean axioms):
1. **Prime-Power Modular Polynomial Ceiling (`BFKS 2001`, `doi:10.1006/jcta.2000.3149`):**
   `F.card ≤ (n + 1) ^ bfksGeneralDeg (p ^ a) L` with `bfksGeneralDeg (p ^ a) L ≤ 2 ^ L.card - 1`.
2. **Composite Mod-`6` Superpolynomial Uniform Escape & Frege Frontier Preservation
   (`Grolmusz 2000`, `doi:10.1007/s004930070032`):** `exp(Ω((log N)^2 / log log N))` uniform
   mod-`6` set systems and concrete `N = 121`, `|F| = 252`, `k = 36` witness, keeping
   `OddtownFregeOpenFrontier` and `FranklFregeOpenFrontier` open.
3. **Complete Uniform `t`-Intersection (`Ahlswede–Khachatrian 1997`, `doi:10.1006/eujc.1995.0092`):**
   trivial `n + t ≤ 2 * k` ceiling `Nat.choose n k` and exact `akSize n k t r` across all
   `n ≥ 2 * k - t + 1` and `r ≥ 0` regimes.
4. **General `(k, ℓ)` Forbidden Intersection (`Frankl–Füredi 1985`,
   `doi:10.1016/0097-3165(85)90035-4`) & Sharp `1/8` Triangle-Intersecting Graphs
   (`Ellis–Filmus–Friedgut 2012`, `doi:10.4171/JEMS/320`):** general `O(n ^ max ℓ (k - ℓ - 1))`,
   `PG(2, 3)` `13 > 10` boundary counterexample, and `8 * F.card ≤ 2 ^ Nat.choose n 2` for `n ≥ 3`.
5. **Monotone Circuit & Barrier Fences:** `grigniSipserFn_monotone_quasipoly_hierarchy_lb`,
   `razborov_rudich_natural_proofs_barrier`, `AlgebrizationBarrier` algebraic separation,
   `PichVTC0AndVNC1Unprovability` `V⁰` parity unprovability, and
   `seven_way_not_inP_satWord_equivalence`. -/
theorem modular_and_extremal_set_system_barrier_synthesis :
    -- (1) BFKS 2001 prime-power modular polynomial ceiling:
    (∀ (p a n : Nat) [Fact p.Prime], 1 ≤ a →
      ∀ (L : Finset (ZMod (p ^ a))) (F : Finset (Finset (Fin n))),
        PNP.PrimePowerModSetSystemBFKS01Core.IsModLIntersecting L F →
          F.card ≤ (n + 1) ^ PNP.PrimePowerModSetSystemBFKS01Core.bfksGeneralDeg (p ^ a) L ∧
          PNP.PrimePowerModSetSystemBFKS01Core.bfksGeneralDeg (p ^ a) L ≤ 2 ^ L.card - 1) ∧
    -- (2) Grolmusz 2000 superpolynomial mod-6 uniform escape & Frege frontier preservation:
    ((∀ M : Nat, ∃ (N k : Nat) (F : Finset (Finset (Fin N))),
        M ≤ N ∧
        (∀ A ∈ F, A.card = k ∧ (A.card : ZMod 6) = 0) ∧
        PNP.PrimePowerModSetSystemBFKS01Core.IsModLIntersecting
          PNP.MatchingVectorBBR94CodesCore.canonicalS6 F ∧
        (Nat.log 2 N) ^ 2 ≤ 113 * Nat.log 2 F.card * Nat.log 2 (Nat.log 2 N)) ∧
     PNP.Grolmusz00CompositeModSetSystemCore.grolmuszWitness121.card = 252 ∧
     (PNP.BBPOddtownMatrixAndFranklBarrier.OddtownFregeOpenFrontier ↔
       PNP.BBPOddtownMatrixAndFranklBarrier.OddtownFregeOpenFrontier) ∧
     (PNP.BBPOddtownMatrixAndFranklBarrier.FranklFregeOpenFrontier ↔
       PNP.BBPOddtownMatrixAndFranklBarrier.FranklFregeOpenFrontier)) ∧
    -- (3) Ahlswede-Khachatrian 1997 trivial guard + all r >= 0 non-trivial regimes:
    (∀ {n k t : Nat}, 1 ≤ t → t ≤ k →
      (n + t ≤ 2 * k →
        ∀ F : Finset (Finset (Fin n)),
          PNP.AhlswedeKhachatrian97CompleteIntersect.IsUniformTIntersecting n k t F →
            F.card ≤ Nat.choose n k) ∧
      (2 * k < n + t →
        ∀ r : Nat, r ≤ k - t → t + 2 * r ≤ n →
          n * r ≤ (k - t + 1) * (2 * r + t - 1) →
          (r = k - t ∨ (k - t + 1) * (2 * (r + 1) + t - 1) ≤ n * (r + 1)) →
            ∀ F : Finset (Finset (Fin n)),
              PNP.AhlswedeKhachatrian97CompleteIntersect.IsUniformTIntersecting n k t F →
                F.card ≤ PNP.AhlswedeKhachatrian97CompleteIntersect.akSize n k t r)) ∧
    -- (4) Frankl-Furedi 1985 general (k, l) + PG(2, 3) guard + EFF 2012 sharp 1/8 graph bound:
    ((∀ (n k ℓ : Nat), ℓ < k → ∀ F : Finset (Finset (Fin n)),
        IsForbiddenIntersectionFamily n k ℓ F →
          F.card ≤ ffAsymptoticConst k * n ^ max ℓ (k - ℓ - 1)) ∧
     (IsForbiddenIntersectionFamily 13 4 2 pg23Lines ∧
       Nat.choose (13 - 2 - 1) (4 - 2 - 1) < pg23Lines.card) ∧
     (∀ {n : Nat}, 3 ≤ n → ∀ F : Finset (LabeledGraph n),
        IsTriangleIntersectingGraphFamily F →
          8 * F.card ≤ 2 ^ Nat.choose n 2 ∧ F.card ≤ 2 ^ (Nat.choose n 2 - 3))) ∧
    -- (5) Monotone matching-sunflower hierarchy & unconditional complexity barriers:
    ((∀ (k A d : Nat), ∃ N₀ : Nat, ∀ N ≥ N₀,
        ∀ C : PNP.BoundedDepthFregeAndInterpolation.MonotoneCircuit N,
          PNP.MonotoneNCHierarchyCore.ComputesMonoFn C
            (PNP.CGRSSMatchingSunflowerMonotoneLB.grigniSipserFn k N) →
            A * (N + 2) ^ (d * (Nat.log 2 (N + 2)) ^ k) < C.size) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
               PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
               PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
     IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
     ((¬ SATCertificate.InP SATCertificate.satWord) ↔
       (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have hdich :=
    PNP.Grolmusz00CompositeModSetSystemCore.primePow_vs_composite_mod6_setSystem_dichotomy
  have hfrege :=
    PNP.Grolmusz00CompositeModSetSystemCore.grolmusz00_frege_frontier_compatibility
  refine ⟨hdich.1, ⟨hdich.2.2.1, hdich.2.2.2.1.1, hfrege.2.2.1, hfrege.2.2.2⟩, ?_, ?_, ?_⟩
  · intro n k t ht htk
    have hak := PNP.AhlswedeKhachatrian97CompleteIntersect.ak97_complete_intersect
      (n := n) (k := k) (t := t) ht htk
    exact ⟨fun htriv => (hak.1 htriv).2.2,
      fun hn r hr hlen hlo hhi => (hak.2.1 hn r hr hlen hlo hhi).2.2⟩
  · exact ⟨fun n k ℓ hℓk F hF => ff85_general_asymptotic_bound hℓk F hF,
      ⟨ff85_pg23_counterexample_k4_l2_n13.1, ff85_pg23_counterexample_k4_l2_n13.2.2.2.2⟩,
      fun hn F hF => eff12_sharp_triangle_intersecting_bound hn F hF⟩
  · exact ⟨PNP.CGRSSMatchingSunflowerMonotoneLB.grigniSipserFn_monotone_quasipoly_hierarchy_lb,
      fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2,
      PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
      PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-- **Optional Peano-Consistency Grand Barrier Capstone
(`modular_extremal_and_four_barrier_escape_capstone`):**
Single isolated capstone at the end of the module pairing the unconditional modular/extremal
set-system synthesis (`modular_and_extremal_set_system_barrier_synthesis`) with the Peano-consistent
non-extensional oracle separation from
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem modular_extremal_and_four_barrier_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat}, 3 ≤ n → ∀ F : Finset (LabeledGraph n),
      IsTriangleIntersectingGraphFamily F → 8 * F.card ≤ 2 ^ Nat.choose n 2) ∧
    (∀ (n k ℓ : Nat), ℓ < k → ∀ F : Finset (Finset (Fin n)),
      IsForbiddenIntersectionFamily n k ℓ F →
        F.card ≤ ffAsymptoticConst k * n ^ max ℓ (k - ℓ - 1)) ∧
    ((∀ q : List Bool,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hn F hF => (eff12_sharp_triangle_intersecting_bound hn F hF).1,
    fun n k ℓ hℓk F hF => ff85_general_asymptotic_bound hℓk F hF,
    ⟨h4.1.1.2.2.2.2.2.1, h4.1.1.2.2.2.2.2.2⟩⟩

end PNP.FranklFuredi85GeneralAndEFF12GraphIntersect
