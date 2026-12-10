/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import PNP.AtseriasDalmauWidthDuality
import PNP.RandomKCNFExpansionConcentrationCore

/-!
# GT '24 Weak Expanders, Closure Calculus, `𝔽₂` Consistency, & Width
  (`Lemmas 2, 11–14, 17, 33, Remark 34, Fact 25`)

Formalizes the combinatorial expander, linear-algebraic, and semantic-derivation machinery of
Svyatoslav Gryaznov and Navid Talebanfard, *"Bounded-Depth Frege Lower Bounds for Random 3-CNFs
via Deterministic Restrictions"* (`arXiv:2403.02275v3`,
`https://doi.org/10.48550/arXiv.2403.02275`), Sections 2.1, 2.3, 3.2, 6, and Appendix A:

1. **Rational Weak Expanders, Closure `Cl`, & Extension `Ext` (`Section 1`):**
   - Bipartite graphs `BipGraph m n` with exact deletion `deleteRight`, fractional
     `(r, Δ, cNum / cDen)`-boundary expanders, and weak expanders (`Definition 10`).
   - Proves `Lemma 11` (including the `[GT24-E1]` fix for `Lemma 11(3)` using `Cl(J') ⊆ L`),
     `Lemma 33` (`Cl(Ext(J)) = Cl(J)`), `Remark 34` (`(G \ Ext(J)).left = L \ Cl(J)`),
     `Lemma 12` (`G \ Ext(J)` is `(r, Δ, c / 2)`-weakly expanding), `Lemma 13` (iterated closure
     composition `Cl_G(J ∪ J') = Cl_G(J) ∪ Cl_{G'}(J')`), and `Fact 25` (`|Ext_G(J)| ≤ (1 + Δ/(2c))|J|`).

2. **`𝔽₂` Linear Systems, Gaussian Pivot Elimination (`Lemma 17`), & Width Lower Bounds (`Lemma 14`) (`Section 2`):**
   - `F2LinSys m n` with restriction `L.restrict ρ` satisfying `(L.restrict ρ).graph = L.graph.deleteRight (dom ρ)`.
   - Inline Gaussian pivot elimination over `𝔽₂` (`f2_unsat_dual_xor`) proving `Lemma 17`
     (`gt24_lemma17_local_sat`: local consistency with `L_{Cl(S)}` extends to every subsystem `L_I`
     of size `≤ r / 2`) with zero external black-boxes.
   - Canonical CNF encoding `f2LinSysToCNF` and `Lemma 14` (`gt24_lemma14_weak_expander_res_width`):
     every `(r, Δ, c)`-weakly expanding linear system admits a `(w + 1)`-consistency family and
     requires narrow resolution width `> w` whenever `2 * cDen * (w + 1) ≤ cNum * r`.

3. **Bounded-Arity Semantic Derivations & Resolution Width Transfer (`Lemma 2`, `Section 3`):**
   - Defines `SemLine n` and `SemDeriv n pMax w Ax goal`, proving `Lemma 2`
     (`gt24_lemma2_sem_refutation_to_narrow_res`) directly via
     `AtseriasDalmauWidthDuality.completenessKConsistencyFamily`.

4. **Random `3`-CNF to `3`-XOR Bridge (`[P2-GT24-DEDUP-3XOR]` & `[GT24-E5]`, `Section 4`):**
   - Constructs `kcnfToF2LinSys` handling arbitrary repeated-variable clauses `|kcnfRowVars F i| ∈ {1, 2, 3}`
     and tautological clauses cleanly while matching `kcnfMatrix F` verbatim, and bridges
     `RandomKCNFExpansionConcentrationCore.goodRandomKCNF_simultaneous_whp` (`Δ ≥ 6`, `c = 3 / 4`)
     to unsatisfiable linear-radius `(expLinRadius 3 Δ n, 3, 6, 8)`-boundary expanding linear systems.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GT24WeakExpanderClosureCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.ABSRWGenerator
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore

/-! ## Section 1: Bipartite Weak Expanders, Closure `Cl`, & Extension `Ext` -/

/-- Bipartite graph `G = (L ⊔ R, E)` represented as an active left subset `L ⊆ Fin m`,
an active right subset `R ⊆ Fin n`, and an adjacency matrix `edge : Fin m → Fin n → Bool`. -/
structure BipGraph (m n : Nat) where
  edge : Fin m → Fin n → Bool
  left : Finset (Fin m)
  right : Finset (Fin n)

namespace BipGraph

/-- Right neighborhood `N_G(I)` of a left vertex set `I`. -/
def nbrs {m n : Nat} (G : BipGraph m n) (I : Finset (Fin m)) : Finset (Fin n) :=
  G.right.filter fun v => ∃ i ∈ I, G.edge i v = true

/-- Unique-neighbor boundary `∂_G(I)` of a left vertex set `I`. -/
def bdy {m n : Nat} (G : BipGraph m n) (I : Finset (Fin m)) : Finset (Fin n) :=
  G.right.filter fun v => (I.filter fun i => G.edge i v = true).card = 1

/-- Left degree bound: every `i ∈ G.left` has at most `Δ` neighbors in `G.right`. -/
def HasMaxLeftDeg {m n : Nat} (G : BipGraph m n) (Δ : Nat) : Prop :=
  ∀ i ∈ G.left, (G.right.filter fun v => G.edge i v = true).card ≤ Δ

/-- Rational `(r, Δ, cNum / cDen)`-boundary expander. -/
def IsBoundaryExpander {m n : Nat} (G : BipGraph m n) (r Δ cNum cDen : Nat) : Prop :=
  G.HasMaxLeftDeg Δ ∧
  ∀ I : Finset (Fin m), I ⊆ G.left → I.card ≤ r →
    cNum * I.card ≤ cDen * (G.bdy I).card

/-- Rational `(r, Δ, cNum / cDen)`-weak expander (`Definition 10`). -/
def IsWeakExpander {m n : Nat} (G : BipGraph m n) (r Δ cNum cDen : Nat) : Prop :=
  G.HasMaxLeftDeg Δ ∧
  (∀ I : Finset (Fin m), I ⊆ G.left → I.Nonempty → 2 * I.card ≤ r → (G.bdy I).Nonempty) ∧
  (∀ I : Finset (Fin m), I ⊆ G.left → r < 2 * I.card → I.card ≤ r →
    cNum * I.card ≤ cDen * (G.bdy I).card)

/-- Every `(r, Δ, cNum / cDen)`-boundary expander (`1 ≤ cNum`) is an `(r, Δ, cNum / cDen)`-weak
expander. -/
theorem isWeakExpander_of_boundary {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (h : G.IsBoundaryExpander r Δ cNum cDen) :
    G.IsWeakExpander r Δ cNum cDen := by
  refine ⟨h.1, ?_, fun I hI _ hle => h.2 I hI hle⟩
  intro I hI hne h2
  have hle : I.card ≤ r := by omega
  have hbd := h.2 I hI hle
  have hpos : 0 < I.card := Finset.card_pos.mpr hne
  have hmul : 0 < cNum * I.card := Nat.mul_pos hc hpos
  have hbpos : 0 < (G.bdy I).card := by
    by_contra h0
    have h0' : (G.bdy I).card = 0 := by omega
    rw [h0', Nat.mul_zero] at hbd; omega
  exact Finset.card_pos.mp hbpos

/-- Graph vertex deletion `G \ J`: removes `J` from `G.right` and drops every `i ∈ G.left`
having no surviving neighbor in `G.right \ J`. -/
def deleteRight {m n : Nat} (G : BipGraph m n) (J : Finset (Fin n)) : BipGraph m n where
  edge := G.edge
  right := G.right \ J
  left := G.left.filter fun i => ∃ v ∈ G.right \ J, G.edge i v = true

/-- Boundary is always a subset of neighborhood: `∂_G(I) ⊆ N_G(I)`. -/
theorem bdy_subset_nbrs {m n : Nat} (G : BipGraph m n) (I : Finset (Fin m)) :
    G.bdy I ⊆ G.nbrs I := by
  intro v hv
  obtain ⟨hvR, hcard⟩ := Finset.mem_filter.mp hv
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have himem : i ∈ I.filter (fun j => G.edge j v = true) := by rw [hi]; exact Finset.mem_singleton_self i
  obtain ⟨hiI, hedge⟩ := Finset.mem_filter.mp himem
  exact Finset.mem_filter.mpr ⟨hvR, i, hiI, hedge⟩

/-- Boundary is subadditive under union: `∂_G(I₁ ∪ I₂) ⊆ ∂_G(I₁) ∪ ∂_G(I₂)`. -/
theorem bdy_union_subset {m n : Nat} (G : BipGraph m n) (I₁ I₂ : Finset (Fin m)) :
    G.bdy (I₁ ∪ I₂) ⊆ G.bdy I₁ ∪ G.bdy I₂ := by
  intro v hv
  obtain ⟨hvR, hcard⟩ := Finset.mem_filter.mp hv
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have himem : i ∈ (I₁ ∪ I₂).filter (fun j => G.edge j v = true) := by
    rw [hi]; exact Finset.mem_singleton_self i
  obtain ⟨hiU, hedge⟩ := Finset.mem_filter.mp himem
  have hun : ∀ j ∈ I₁ ∪ I₂, G.edge j v = true → j = i := fun j hj he => by
    have : j ∈ (I₁ ∪ I₂).filter (fun k => G.edge k v = true) := Finset.mem_filter.mpr ⟨hj, he⟩
    rw [hi, Finset.mem_singleton] at this; exact this
  rcases Finset.mem_union.mp hiU with hi1 | hi2
  · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvR, Finset.card_eq_one.mpr ⟨i, ?_⟩⟩)
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hj, he⟩ => hun j (Finset.mem_union_left _ hj) he, fun h => h ▸ ⟨hi1, hedge⟩⟩
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, Finset.card_eq_one.mpr ⟨i, ?_⟩⟩)
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hj, he⟩ => hun j (Finset.mem_union_right _ hj) he, fun h => h ▸ ⟨hi2, hedge⟩⟩

/-- `(r, J)`-containment predicate (`Definition 5`): `I ⊆ G.left`, `|I| ≤ r`, and `∂_G(I) ⊆ J`. -/
def IsContained {m n : Nat} (G : BipGraph m n) (r : Nat) (J : Finset (Fin n))
    (I : Finset (Fin m)) : Prop :=
  I ⊆ G.left ∧ I.card ≤ r ∧ G.bdy I ⊆ J

private theorem empty_isContained {m n : Nat} (G : BipGraph m n) (r : Nat) (J : Finset (Fin n)) :
    G.IsContained r J ∅ := by
  refine ⟨Finset.empty_subset _, Nat.zero_le _, ?_⟩
  intro v hv; simp [bdy] at hv

/-- Non-empty finite set of all `(r, J)`-contained subsets of `G.left`. -/
noncomputable def containedFamily {m n : Nat} (G : BipGraph m n) (r : Nat) (J : Finset (Fin n)) :
    Finset (Finset (Fin m)) := by
  classical
  exact G.left.powerset.filter fun I => I.card ≤ r ∧ G.bdy I ⊆ J

private theorem mem_containedFamily_iff {m n : Nat} (G : BipGraph m n) (r : Nat)
    (J : Finset (Fin n)) (I : Finset (Fin m)) :
    I ∈ G.containedFamily r J ↔ G.IsContained r J I := by
  classical
  simp [containedFamily, IsContained, Finset.mem_powerset]

private theorem containedFamily_nonempty {m n : Nat} (G : BipGraph m n) (r : Nat)
    (J : Finset (Fin n)) : (G.containedFamily r J).Nonempty :=
  ⟨∅, (mem_containedFamily_iff G r J ∅).mpr (empty_isContained G r J)⟩

/-- Canonical maximum-cardinality `(r, J)`-closure `Cl_G(J)` (`Definition 5`). -/
noncomputable def cl {m n : Nat} (G : BipGraph m n) (r : Nat) (J : Finset (Fin n)) :
    Finset (Fin m) :=
  Classical.choose (Finset.exists_max_image (G.containedFamily r J) Finset.card
    (containedFamily_nonempty G r J))

/-- `G.cl r J` is `(r, J)`-contained. -/
theorem cl_isContained {m n : Nat} (G : BipGraph m n) (r : Nat) (J : Finset (Fin n)) :
    G.IsContained r J (G.cl r J) :=
  (mem_containedFamily_iff G r J _).mp
    (Classical.choose_spec (Finset.exists_max_image (G.containedFamily r J) Finset.card
      (containedFamily_nonempty G r J))).1

/-- Every `(r, J)`-contained set `I` has cardinality at most `(G.cl r J).card`. -/
theorem card_le_cl {m n : Nat} (G : BipGraph m n) (r : Nat) (J : Finset (Fin n))
    {I : Finset (Fin m)} (hI : G.IsContained r J I) : I.card ≤ (G.cl r J).card :=
  (Classical.choose_spec (Finset.exists_max_image (G.containedFamily r J) Finset.card
    (containedFamily_nonempty G r J))).2 I ((mem_containedFamily_iff G r J I).mpr hI)

/-- Extension `Ext_G(J) := J ∪ N_G(Cl_G(J))` (GT '24 Sec. 3.2). -/
noncomputable def ext {m n : Nat} (G : BipGraph m n) (r : Nat) (J : Finset (Fin n)) :
    Finset (Fin n) :=
  J ∪ G.nbrs (G.cl r J)

/-- `J ⊆ G.ext r J`. -/
theorem subset_ext {m n : Nat} (G : BipGraph m n) (r : Nat) (J : Finset (Fin n)) :
    J ⊆ G.ext r J := Finset.subset_union_left

/-- If `J ⊆ G.right`, then `G.ext r J ⊆ G.right`. -/
theorem ext_subset_right {m n : Nat} {G : BipGraph m n} {r : Nat} {J : Finset (Fin n)}
    (hJ : J ⊆ G.right) : G.ext r J ⊆ G.right :=
  Finset.union_subset hJ (Finset.filter_subset _ _)

/-- **`Lemma 11(1)` (weak-expander closure size bound):** every `(r, J)`-contained set `I`
satisfies either `2 * |I| ≤ r` or `cNum * |I| ≤ cDen * |J|`. -/
theorem gt24_lemma11_1 {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hW : G.IsWeakExpander r Δ cNum cDen) {J : Finset (Fin n)} {I : Finset (Fin m)}
    (hI : G.IsContained r J I) :
    2 * I.card ≤ r ∨ cNum * I.card ≤ cDen * J.card := by
  by_cases h2 : 2 * I.card ≤ r
  · exact Or.inl h2
  · right
    have hgt : r < 2 * I.card := by omega
    have hbd := hW.2.2 I hI.1 hgt hI.2.1
    exact le_trans hbd (Nat.mul_le_mul_left cDen (Finset.card_le_card hI.2.2))

/-- Whenever `1 ≤ cNum` and `2 * cDen * |J| ≤ cNum * r`, every `(r, J)`-contained set `I`
satisfies `2 * |I| ≤ r`. -/
theorem contained_two_mul_card_le {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hW : G.IsWeakExpander r Δ cNum cDen) {J : Finset (Fin n)}
    (hJ : 2 * cDen * J.card ≤ cNum * r) {I : Finset (Fin m)} (hI : G.IsContained r J I) :
    2 * I.card ≤ r := by
  by_contra hlt
  have hgt : r < 2 * I.card := by omega
  have hbd := hW.2.2 I hI.1 hgt hI.2.1
  have hbdJ : cNum * I.card ≤ cDen * J.card :=
    le_trans hbd (Nat.mul_le_mul_left cDen (Finset.card_le_card hI.2.2))
  have hcpos : 0 < cNum := hc
  have h1 : cNum * r < 2 * (cNum * I.card) := by
    calc cNum * r < cNum * (2 * I.card) := Nat.mul_lt_mul_of_pos_left hgt hcpos
      _ = 2 * (cNum * I.card) := by ring
  have h2 : 2 * (cNum * I.card) ≤ 2 * (cDen * J.card) := Nat.mul_le_mul_left 2 hbdJ
  have h3 : 2 * (cDen * J.card) = 2 * cDen * J.card := by ring
  omega

/-- **Universal Containment into `Cl_G(J)`:** when `1 ≤ cNum` and `2 * cDen * |J| ≤ cNum * r`,
EVERY `(r, J)`-contained set `I` is a subset of `G.cl r J`. -/
theorem gt24_lemma11_subset_cl {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hW : G.IsWeakExpander r Δ cNum cDen) {J : Finset (Fin n)}
    (hJ : 2 * cDen * J.card ≤ cNum * r) {I : Finset (Fin m)} (hI : G.IsContained r J I) :
    I ⊆ G.cl r J := by
  have hCl := G.cl_isContained r J
  have hI2 := contained_two_mul_card_le hc hW hJ hI
  have hC2 := contained_two_mul_card_le hc hW hJ hCl
  have hun_card : (I ∪ G.cl r J).card ≤ r := by
    have hle := Finset.card_union_le I (G.cl r J); omega
  have hun_cont : G.IsContained r J (I ∪ G.cl r J) :=
    ⟨Finset.union_subset hI.1 hCl.1, hun_card,
     Finset.Subset.trans (G.bdy_union_subset I (G.cl r J)) (Finset.union_subset hI.2.2 hCl.2.2)⟩
  have hle := G.card_le_cl r J hun_cont
  have heq : G.cl r J = I ∪ G.cl r J := Finset.eq_of_subset_of_card_le Finset.subset_union_right hle
  rw [heq]; exact Finset.subset_union_left

/-- **`Lemma 11(2)` (Uniqueness of Closure):** when `1 ≤ cNum` and `2 * cDen * |J| ≤ cNum * r`,
every inclusion-maximal `(r, J)`-contained set equals `G.cl r J`. -/
theorem gt24_lemma11_2 {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hW : G.IsWeakExpander r Δ cNum cDen) {J : Finset (Fin n)}
    (hJ : 2 * cDen * J.card ≤ cNum * r) {I : Finset (Fin m)}
    (hI : G.IsContained r J I) (hmax : ∀ I', G.IsContained r J I' → I ⊆ I' → I' = I) :
    I = G.cl r J :=
  (hmax (G.cl r J) (G.cl_isContained r J) (gt24_lemma11_subset_cl hc hW hJ hI)).symm

/-- **`Lemma 11(3)` (Monotonicity of Closure, repairing `[GT24-E1]` `L1281` typo):**
if `1 ≤ cNum`, `2 * cDen * |J| ≤ cNum * r`, and `J' ⊆ J`, then `Cl_G(J') ⊆ Cl_G(J)`.
(Uses `I' := Cl_G(J') ⊆ L` with `∂(I') ⊆ J' ⊆ J` rather than `∂(J')`.) -/
theorem gt24_lemma11_3 {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hW : G.IsWeakExpander r Δ cNum cDen) {J J' : Finset (Fin n)}
    (hJ : 2 * cDen * J.card ≤ cNum * r) (hsub : J' ⊆ J) :
    G.cl r J' ⊆ G.cl r J := by
  have hI' := G.cl_isContained r J'
  exact gt24_lemma11_subset_cl hc hW hJ ⟨hI'.1, hI'.2.1, Finset.Subset.trans hI'.2.2 hsub⟩

/-- **`Lemma 33` (`Cl_G(Ext_G(J)) = Cl_G(J)`):** for a weak expander `G` (`1 ≤ cNum`) and `J` with
`2 * cDen * |Ext_G(J)| ≤ cNum * r`, taking the closure of `Ext_G(J)` adds no new vertices. -/
theorem gt24_lemma33 {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hW : G.IsWeakExpander r Δ cNum cDen) {J : Finset (Fin n)}
    (hExt : 2 * cDen * (G.ext r J).card ≤ cNum * r) :
    G.cl r (G.ext r J) = G.cl r J := by
  have hJ_le : 2 * cDen * J.card ≤ cNum * r :=
    le_trans (Nat.mul_le_mul_left (2 * cDen) (Finset.card_le_card (G.subset_ext r J))) hExt
  have h1 : G.cl r J ⊆ G.cl r (G.ext r J) := gt24_lemma11_3 hc hW hExt (G.subset_ext r J)
  have hI := G.cl_isContained r (G.ext r J)
  have hbdy : G.bdy (G.cl r (G.ext r J)) ⊆ J := by
    intro v hv
    have hvExt : v ∈ G.ext r J := hI.2.2 hv
    by_cases hvJ : v ∈ J
    · exact hvJ
    · exfalso
      have hvN : v ∈ G.nbrs (G.cl r J) := by
        rcases Finset.mem_union.mp hvExt with h | h
        · exact False.elim (hvJ h)
        · exact h
      obtain ⟨hvR, i₁, hi₁, he₁⟩ := Finset.mem_filter.mp hvN
      have hcard_cl : (G.cl r J |>.filter fun i => G.edge i v = true).card ≠ 1 := by
        intro hc1
        have hvb : v ∈ G.bdy (G.cl r J) := Finset.mem_filter.mpr ⟨hvR, hc1⟩
        exact hvJ ((G.cl_isContained r J).2.2 hvb)
      have hpos_cl : 1 ≤ ((G.cl r J).filter fun i => G.edge i v = true).card :=
        Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, he₁⟩⟩
      have hge2 : 2 ≤ ((G.cl r J).filter fun i => G.edge i v = true).card := by omega
      have hsub_f : (G.cl r J).filter (fun i => G.edge i v = true) ⊆
          (G.cl r (G.ext r J)).filter (fun i => G.edge i v = true) :=
        Finset.filter_subset_filter _ h1
      have hle_I := Finset.card_le_card hsub_f
      have hcI : ((G.cl r (G.ext r J)).filter fun i => G.edge i v = true).card = 1 :=
        (Finset.mem_filter.mp hv).2
      omega
  have h2 : G.cl r (G.ext r J) ⊆ G.cl r J :=
    gt24_lemma11_subset_cl hc hW hJ_le ⟨hI.1, hI.2.1, hbdy⟩
  exact Finset.Subset.antisymm h2 h1

/-- **`Remark 34`:** when `1 ≤ cNum`, `1 ≤ r`, and `2 * cDen * |Ext_G(J)| ≤ cNum * r`, deleting
`Ext_G(J)` removes from `G.left` **precisely** `Cl_G(J)`: `(G \ Ext_G(J)).left = G.left \ Cl_G(J)`. -/
theorem gt24_remark34 {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hW : G.IsWeakExpander r Δ cNum cDen) (hr : 1 ≤ r) {J : Finset (Fin n)}
    (hExt : 2 * cDen * (G.ext r J).card ≤ cNum * r) :
    (G.deleteRight (G.ext r J)).left = G.left \ G.cl r J := by
  ext i
  simp only [deleteRight, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hiL, v, ⟨hvR, hvNotExt⟩, he⟩
    refine ⟨hiL, fun hiCl => ?_⟩
    exact hvNotExt (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, i, hiCl, he⟩))
  · rintro ⟨hiL, hiNotCl⟩
    refine ⟨hiL, ?_⟩
    by_contra hno
    push Not at hno
    have hcont : G.IsContained r (G.ext r J) {i} := by
      refine ⟨Finset.singleton_subset_iff.mpr hiL, by simpa using hr, ?_⟩
      intro v hv
      obtain ⟨hvR, hc1⟩ := Finset.mem_filter.mp hv
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
      have hjmem : j ∈ ({i} : Finset (Fin m)).filter (fun k => G.edge k v = true) := by
        rw [hj]; exact Finset.mem_singleton_self j
      obtain ⟨hji, he⟩ := Finset.mem_filter.mp hjmem
      rw [Finset.mem_singleton] at hji; subst hji
      by_contra hnotExt
      exact hno v ⟨hvR, hnotExt⟩ he
    have hsub : ({i} : Finset (Fin m)) ⊆ G.cl r (G.ext r J) :=
      gt24_lemma11_subset_cl hc hW hExt hcont
    rw [gt24_lemma33 hc hW hExt] at hsub
    exact hiNotCl (Finset.singleton_subset_iff.mp hsub)

/-- **`Lemma 12` (Weak Expansion After Deleting `Ext_G(J)`):**
if `G` is an `(r, Δ, cNum / cDen)`-boundary expander (`1 ≤ cNum, 1 ≤ r`) and
`4 * cDen * |Ext_G(J)| ≤ cNum * r` (i.e., `|Ext_G(J)| ≤ c * r / 4`), then
`G' := G \ Ext_G(J)` is an `(r, Δ, cNum / (2 * cDen))`-weak expander. -/
theorem gt24_lemma12 {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hr : 1 ≤ r) (hB : G.IsBoundaryExpander r Δ cNum cDen)
    {J : Finset (Fin n)} (hExt : 4 * cDen * (G.ext r J).card ≤ cNum * r) :
    (G.deleteRight (G.ext r J)).IsWeakExpander r Δ cNum (2 * cDen) := by
  have hW : G.IsWeakExpander r Δ cNum cDen := isWeakExpander_of_boundary hc hB
  have hExt2 : 2 * cDen * (G.ext r J).card ≤ cNum * r :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 2 * cDen ≤ 4 * cDen)) hExt
  let G' := G.deleteRight (G.ext r J)
  have hleft : G'.left = G.left \ G.cl r J := gt24_remark34 hc hW hr hExt2
  have hdeg : G'.HasMaxLeftDeg Δ := by
    intro i hi
    have hiL : i ∈ G.left := (Finset.mem_sdiff.mp (hleft ▸ hi)).1
    have hsub : G'.right.filter (fun v => G'.edge i v = true) ⊆
        G.right.filter (fun v => G.edge i v = true) := by
      intro v hv
      obtain ⟨hvR, he⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvR).1, he⟩
    exact le_trans (Finset.card_le_card hsub) (hB.1 i hiL)
  have hbdy_sdiff : ∀ I : Finset (Fin m), G.bdy I \ G.ext r J ⊆ G'.bdy I := by
    intro I v hv
    obtain ⟨hvB, hvNotExt⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvR, hc1⟩ := Finset.mem_filter.mp hvB
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvR, hvNotExt⟩, hc1⟩
  refine ⟨hdeg, ?_, ?_⟩
  · intro I hI hne h2
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsubB : G.bdy I ⊆ G.ext r J := by
      intro v hv
      by_contra hnot
      have hmem := hbdy_sdiff I (Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
      rw [hempty] at hmem; exact Finset.notMem_empty v hmem
    have hIL : I ⊆ G.left := Finset.Subset.trans hI (by rw [hleft]; exact Finset.sdiff_subset)
    have hcont : G.IsContained r (G.ext r J) I := ⟨hIL, by omega, hsubB⟩
    have hsubCl : I ⊆ G.cl r (G.ext r J) := gt24_lemma11_subset_cl hc hW hExt2 hcont
    rw [gt24_lemma33 hc hW hExt2] at hsubCl
    obtain ⟨i, hi⟩ := hne
    have hnotCl : i ∉ G.cl r J := (Finset.mem_sdiff.mp (hleft ▸ hI hi)).2
    exact hnotCl (hsubCl hi)
  · intro I hI hgt hle
    have hIL : I ⊆ G.left := Finset.Subset.trans hI (by rw [hleft]; exact Finset.sdiff_subset)
    have hcard_bdy : (G.bdy I).card ≤ (G'.bdy I).card + (G.ext r J).card := by
      have h1 : G.bdy I ⊆ (G.bdy I \ G.ext r J) ∪ G.ext r J := by
        intro v hv
        by_cases h : v ∈ G.ext r J
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
      exact le_trans (Finset.card_le_card h1)
        (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_right (Finset.card_le_card (hbdy_sdiff I)) _))
    have hGbd := hB.2 I hIL hle
    have h2e : 2 * cDen * (G.ext r J).card ≤ cNum * I.card := by
      have hmul : cNum * r < cNum * (2 * I.card) := Nat.mul_lt_mul_of_pos_left hgt hc
      have h4eq : 4 * cDen * (G.ext r J).card = 2 * (2 * cDen * (G.ext r J).card) := by ring
      have h2eq : cNum * (2 * I.card) = 2 * (cNum * I.card) := by ring
      omega
    have h2G : 2 * (cNum * I.card) ≤ 2 * (cDen * (G.bdy I).card) := Nat.mul_le_mul_left 2 hGbd
    have hstep : 2 * (cDen * (G.bdy I).card) ≤
        2 * cDen * (G'.bdy I).card + 2 * cDen * (G.ext r J).card := by
      calc 2 * (cDen * (G.bdy I).card) = 2 * cDen * (G.bdy I).card := by ring
        _ ≤ 2 * cDen * ((G'.bdy I).card + (G.ext r J).card) := Nat.mul_le_mul_left _ hcard_bdy
        _ = 2 * cDen * (G'.bdy I).card + 2 * cDen * (G.ext r J).card := by ring
    change cNum * I.card ≤ 2 * cDen * (G'.bdy I).card
    omega

/-- **`Lemma 13` (Iterative Closure Composition):**
for a boundary expander `G`, `J ⊆ G.right` with `4 * cDen * |Ext_G(J)| ≤ cNum * r`,
`G' := G \ Ext_G(J)`, and `J' ⊆ G'.right` with `4 * cDen * |Ext_G(J ∪ J')| ≤ cNum * r`:
1. `Cl_G(J ∪ J') = Cl_G(J) ∪ Cl_{G'}(J')`,
2. `Ext_{G'}(J') ⊆ Ext_G(J ∪ J')`,
3. `G' \ Ext_{G'}(J') = G \ Ext_G(J ∪ J')`. -/
theorem gt24_lemma13 {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hr : 1 ≤ r) (hB : G.IsBoundaryExpander r Δ cNum cDen)
    {J J' : Finset (Fin n)} (hExtJ : 4 * cDen * (G.ext r J).card ≤ cNum * r)
    (_hJ'sub : J' ⊆ (G.deleteRight (G.ext r J)).right)
    (hExtU : 4 * cDen * (G.ext r (J ∪ J')).card ≤ cNum * r) :
    let G' := G.deleteRight (G.ext r J)
    G.cl r (J ∪ J') = G.cl r J ∪ G'.cl r J' ∧
    G'.ext r J' ⊆ G.ext r (J ∪ J') ∧
    G'.deleteRight (G'.ext r J') = G.deleteRight (G.ext r (J ∪ J')) := by
  intro G'
  have hW : G.IsWeakExpander r Δ cNum cDen := isWeakExpander_of_boundary hc hB
  have hW' : G'.IsWeakExpander r Δ cNum (2 * cDen) := gt24_lemma12 hc hr hB hExtJ
  have hExtJ2 : 2 * cDen * (G.ext r J).card ≤ cNum * r :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 2 * cDen ≤ 4 * cDen)) hExtJ
  have hExtU2 : 2 * cDen * (G.ext r (J ∪ J')).card ≤ cNum * r :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 2 * cDen ≤ 4 * cDen)) hExtU
  have hU_le : 2 * cDen * (J ∪ J').card ≤ cNum * r :=
    le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card (G.subset_ext r (J ∪ J')))) hExtU2
  have hJ'_le : 2 * (2 * cDen) * J'.card ≤ cNum * r := by
    have hsub : J' ⊆ G.ext r (J ∪ J') :=
      Finset.Subset.trans Finset.subset_union_right (G.subset_ext r (J ∪ J'))
    calc 2 * (2 * cDen) * J'.card = 4 * cDen * J'.card := by ring
      _ ≤ 4 * cDen * (G.ext r (J ∪ J')).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ cNum * r := hExtU
  have hG'left : G'.left = G.left \ G.cl r J := gt24_remark34 hc hW hr hExtJ2
  have hClJ_le : G.cl r J ⊆ G.cl r (J ∪ J') := gt24_lemma11_3 hc hW hU_le Finset.subset_union_left
  -- Part 1a: `Cl_G(J) ∪ Cl_{G'}(J') ⊆ Cl_G(J ∪ J')`.
  have h1a : G.cl r J ∪ G'.cl r J' ⊆ G.cl r (J ∪ J') := by
    have hC1 := G.cl_isContained r J
    have hC2 := G'.cl_isContained r J'
    have hC1_2 := contained_two_mul_card_le hc hW (le_trans (Nat.mul_le_mul_left _
      (Finset.card_le_card (G.subset_ext r J))) hExtJ2) hC1
    have hC2_2 := contained_two_mul_card_le hc hW' hJ'_le hC2
    have hcard : (G.cl r J ∪ G'.cl r J').card ≤ r := by
      have := Finset.card_union_le (G.cl r J) (G'.cl r J'); omega
    have hleft : G.cl r J ∪ G'.cl r J' ⊆ G.left :=
      Finset.union_subset hC1.1 (Finset.Subset.trans hC2.1 (by rw [hG'left]; exact Finset.sdiff_subset))
    have hbdy : G.bdy (G.cl r J ∪ G'.cl r J') ⊆ G.ext r (J ∪ J') := by
      refine Finset.Subset.trans (G.bdy_union_subset _ _) (Finset.union_subset ?_ ?_)
      · exact Finset.Subset.trans hC1.2.2
          (Finset.Subset.trans Finset.subset_union_left (G.subset_ext r (J ∪ J')))
      · intro v hv
        by_cases hvE : v ∈ G.ext r J
        · rcases Finset.mem_union.mp hvE with hvJ | hvN
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvJ)
          · obtain ⟨hvR, i, hiCl, he⟩ := Finset.mem_filter.mp hvN
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, i, hClJ_le hiCl, he⟩)
        · obtain ⟨hvR, hcard1⟩ := Finset.mem_filter.mp hv
          have hvG'b : v ∈ G'.bdy (G'.cl r J') :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvR, hvE⟩, hcard1⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (hC2.2.2 hvG'b))
    have hsub := gt24_lemma11_subset_cl hc hW hExtU2 ⟨hleft, hcard, hbdy⟩
    rwa [gt24_lemma33 hc hW hExtU2] at hsub
  -- Part 1b: `Cl_G(J ∪ J') ⊆ Cl_G(J) ∪ Cl_{G'}(J')`.
  have h1b : G.cl r (J ∪ J') ⊆ G.cl r J ∪ G'.cl r J' := by
    let K := G.cl r (J ∪ J') \ G.cl r J
    have hCU := G.cl_isContained r (J ∪ J')
    have hKleft : K ⊆ G'.left := by
      rw [hG'left]; exact Finset.sdiff_subset_sdiff hCU.1 (Finset.Subset.refl _)
    have hKcard : K.card ≤ r := le_trans (Finset.card_le_card Finset.sdiff_subset) hCU.2.1
    have hKbdy : G'.bdy K ⊆ J' := by
      intro v hv
      obtain ⟨hvR', hcK⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvR, hvNotExt⟩ := Finset.mem_sdiff.mp hvR'
      have hnoClJ : ∀ i ∈ G.cl r J, G.edge i v = false := by
        intro i hi
        cases he : G.edge i v with
        | false => rfl
        | true =>
            exfalso
            exact hvNotExt (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, i, hi, he⟩))
      have hfilt_eq : (G.cl r (J ∪ J')).filter (fun i => G.edge i v = true) =
          K.filter (fun i => G.edge i v = true) := by
        ext i
        simp only [K, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hiU, he⟩
          refine ⟨⟨hiU, fun hiJ => ?_⟩, he⟩
          have hf := hnoClJ i hiJ; rw [he] at hf; cases hf
        · rintro ⟨⟨hiU, _⟩, he⟩; exact ⟨hiU, he⟩
      have hvGU : v ∈ G.bdy (G.cl r (J ∪ J')) :=
        Finset.mem_filter.mpr ⟨hvR, by rw [hfilt_eq]; exact hcK⟩
      rcases Finset.mem_union.mp (hCU.2.2 hvGU) with hvJ | hvJ'
      · exact False.elim (hvNotExt (Finset.mem_union_left _ hvJ))
      · exact hvJ'
    have hKsub : K ⊆ G'.cl r J' := gt24_lemma11_subset_cl hc hW' hJ'_le ⟨hKleft, hKcard, hKbdy⟩
    intro i hi
    by_cases hiJ : i ∈ G.cl r J
    · exact Finset.mem_union_left _ hiJ
    · exact Finset.mem_union_right _ (hKsub (Finset.mem_sdiff.mpr ⟨hi, hiJ⟩))
  have hcl_eq : G.cl r (J ∪ J') = G.cl r J ∪ G'.cl r J' := Finset.Subset.antisymm h1b h1a
  -- Part 2: `Ext_{G'}(J') ⊆ Ext_G(J ∪ J')`.
  have hext_sub : G'.ext r J' ⊆ G.ext r (J ∪ J') := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvJ' | hvN'
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvJ')
    · obtain ⟨hvR', i, hiC', he⟩ := Finset.mem_filter.mp hvN'
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hvR').1, i, by rw [hcl_eq]; exact Finset.mem_union_right _ hiC', he⟩)
  -- Part 3: `G' \ Ext_{G'}(J') = G \ Ext_G(J ∪ J')`.
  have hExt'_le : 2 * (2 * cDen) * (G'.ext r J').card ≤ cNum * r := by
    calc 2 * (2 * cDen) * (G'.ext r J').card = 4 * cDen * (G'.ext r J').card := by ring
      _ ≤ 4 * cDen * (G.ext r (J ∪ J')).card := Nat.mul_le_mul_left _ (Finset.card_le_card hext_sub)
      _ ≤ cNum * r := hExtU
  have hright_eq : (G'.deleteRight (G'.ext r J')).right =
      (G.deleteRight (G.ext r (J ∪ J'))).right := by
    ext v
    simp only [deleteRight, Finset.mem_sdiff]
    constructor
    · rintro ⟨hvR', hvNotEJ'⟩
      obtain ⟨hvR, hvNotEJ⟩ := Finset.mem_sdiff.mp hvR'
      refine ⟨hvR, fun hvEU => ?_⟩
      rcases Finset.mem_union.mp hvEU with hvJJ' | hvNU
      · rcases Finset.mem_union.mp hvJJ' with hvJ | hvJ'
        · exact hvNotEJ (Finset.mem_union_left _ hvJ)
        · exact hvNotEJ' (Finset.mem_union_left _ hvJ')
      · obtain ⟨_, i, hiCU, he⟩ := Finset.mem_filter.mp hvNU
        rw [hcl_eq] at hiCU
        rcases Finset.mem_union.mp hiCU with hiJ | hiJ'
        · exact hvNotEJ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, i, hiJ, he⟩))
        · exact hvNotEJ' (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvR, hvNotEJ⟩, i, hiJ', he⟩))
    · rintro ⟨hvR, hvNotEU⟩
      refine ⟨Finset.mem_sdiff.mpr ⟨hvR, fun hvEJ => hvNotEU ?_⟩,
        fun hvEJ' => hvNotEU (hext_sub hvEJ')⟩
      rcases Finset.mem_union.mp hvEJ with hvJ | hvNJ
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvJ)
      · obtain ⟨_, i, hiJ, he⟩ := Finset.mem_filter.mp hvNJ
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, i, hClJ_le hiJ, he⟩)
  have hleft_eq : (G'.deleteRight (G'.ext r J')).left =
      (G.deleteRight (G.ext r (J ∪ J'))).left := by
    rw [gt24_remark34 hc hW' hr hExt'_le, gt24_remark34 hc hW hr hExtU2, hG'left, hcl_eq]
    ext i; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hdel_eq : G'.deleteRight (G'.ext r J') = G.deleteRight (G.ext r (J ∪ J')) := by
    cases hG1 : G'.deleteRight (G'.ext r J') with
    | mk e1 l1 r1 =>
      cases hG2 : G.deleteRight (G.ext r (J ∪ J')) with
      | mk e2 l2 r2 =>
        have he : e1 = e2 := by
          have h1 := congrArg BipGraph.edge hG1
          have h2 := congrArg BipGraph.edge hG2
          exact h1.symm.trans h2
        have hl : l1 = l2 := by
          have h1 := congrArg BipGraph.left hG1
          have h2 := congrArg BipGraph.left hG2
          exact h1.symm.trans (hleft_eq.trans h2)
        have hr' : r1 = r2 := by
          have h1 := congrArg BipGraph.right hG1
          have h2 := congrArg BipGraph.right hG2
          exact h1.symm.trans (hright_eq.trans h2)
        subst he; subst hl; subst hr'; rfl
  exact ⟨hcl_eq, hext_sub, hdel_eq⟩

/-- **`Fact 25` (Boundary-Expander Extension Size Bound):**
in any `(r, Δ, cNum / cDen)`-boundary expander `G`, for every `J : Finset (Fin n)`:
`2 * cNum * |Ext_G(J)| ≤ (2 * cNum + Δ * cDen) * |J|`,
i.e., `|Ext_G(J)| ≤ (1 + Δ / (2 * c)) * |J|`. -/
theorem gt24_fact25 {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hB : G.IsBoundaryExpander r Δ cNum cDen) (J : Finset (Fin n)) :
    2 * cNum * (G.ext r J).card ≤ (2 * cNum + Δ * cDen) * J.card := by
  let I := G.cl r J
  have hI := G.cl_isContained r J
  -- Double-count edges between `I` and `N_G(I) \ J`: each `v ∈ N_G(I) \ J` has `≥ 2` neighbors in `I`.
  let nonBdy := G.nbrs I \ J
  have hdeg2 : ∀ v ∈ nonBdy, 2 ≤ (I.filter fun i => G.edge i v = true).card := by
    intro v hv
    obtain ⟨hvN, hvNotJ⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvR, i₀, hi₀, he₀⟩ := Finset.mem_filter.mp hvN
    have hpos : 1 ≤ (I.filter fun i => G.edge i v = true).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, he₀⟩⟩
    have hne1 : (I.filter fun i => G.edge i v = true).card ≠ 1 := fun hc1 =>
      hvNotJ (hI.2.2 (Finset.mem_filter.mpr ⟨hvR, hc1⟩))
    omega
  have hsum_ge : 2 * nonBdy.card ≤ ∑ v ∈ nonBdy, (I.filter fun i => G.edge i v = true).card := by
    calc 2 * nonBdy.card = ∑ _v ∈ nonBdy, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ nonBdy, (I.filter fun i => G.edge i v = true).card := Finset.sum_le_sum hdeg2
  have hsum_le : (∑ v ∈ nonBdy, (I.filter fun i => G.edge i v = true).card) ≤ Δ * I.card := by
    have hcomm : (∑ v ∈ nonBdy, (I.filter fun i => G.edge i v = true).card) =
        ∑ i ∈ I, (nonBdy.filter fun v => G.edge i v = true).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hcomm]
    have hle_row : ∀ i ∈ I, (nonBdy.filter fun v => G.edge i v = true).card ≤ Δ := fun i hi => by
      have hsub : nonBdy.filter (fun v => G.edge i v = true) ⊆
          G.right.filter (fun v => G.edge i v = true) := by
        intro v hv
        obtain ⟨hvNB, he⟩ := Finset.mem_filter.mp hv
        have hvR := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvNB).1).1
        exact Finset.mem_filter.mpr ⟨hvR, he⟩
      exact le_trans (Finset.card_le_card hsub) (hB.1 i (hI.1 hi))
    calc (∑ i ∈ I, (nonBdy.filter fun v => G.edge i v = true).card)
        ≤ ∑ _i ∈ I, Δ := Finset.sum_le_sum hle_row
      _ = Δ * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2nb : 2 * nonBdy.card ≤ Δ * I.card := le_trans hsum_ge hsum_le
  have hIbd : cNum * I.card ≤ cDen * J.card :=
    le_trans (hB.2 I hI.1 hI.2.1) (Nat.mul_le_mul_left cDen (Finset.card_le_card hI.2.2))
  have hext_card : (G.ext r J).card ≤ J.card + nonBdy.card := by
    have hsub : G.ext r J ⊆ J ∪ nonBdy := by
      intro v hv
      by_cases hvJ : v ∈ J
      · exact Finset.mem_union_left _ hvJ
      · rcases Finset.mem_union.mp hv with h | h
        · exact False.elim (hvJ h)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hvJ⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  calc 2 * cNum * (G.ext r J).card
      ≤ 2 * cNum * (J.card + nonBdy.card) := Nat.mul_le_mul_left _ hext_card
    _ = 2 * cNum * J.card + cNum * (2 * nonBdy.card) := by ring
    _ ≤ 2 * cNum * J.card + cNum * (Δ * I.card) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left cNum h2nb) _
    _ = 2 * cNum * J.card + Δ * (cNum * I.card) := by ring
    _ ≤ 2 * cNum * J.card + Δ * (cDen * J.card) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left Δ hIbd) _
    _ = (2 * cNum + Δ * cDen) * J.card := by ring

end BipGraph

/-! ## Section 2: `𝔽₂` Linear Systems, Gaussian Pivot Elimination (`Lemma 17`), & `Lemma 14` -/

private instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
private instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- Exact XOR fold of a Boolean function over a `Finset`. -/
def finsetXor {α : Type*} (S : Finset α) (f : α → Bool) : Bool :=
  S.fold xor false f

private theorem finsetXor_empty {α : Type*} (f : α → Bool) : finsetXor ∅ f = false := rfl

private theorem finsetXor_insert {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∉ S) (f : α → Bool) :
    finsetXor (insert a S) f = xor (f a) (finsetXor S f) :=
  Finset.fold_insert ha

private theorem finsetXor_congr {α : Type*} {S : Finset α} {f g : α → Bool}
    (h : ∀ x ∈ S, f x = g x) : finsetXor S f = finsetXor S g :=
  Finset.fold_congr h

private theorem finsetXor_union_disjoint {α : Type*} [DecidableEq α] {S T : Finset α}
    (hdisj : Disjoint S T) (f : α → Bool) :
    finsetXor (S ∪ T) f = xor (finsetXor S f) (finsetXor T f) := by
  induction S using Finset.induction_on with
  | empty => simp [finsetXor_empty]
  | @insert a S ha ih =>
      have hdisj' : Disjoint S T :=
        Finset.disjoint_left.mpr fun x hx => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hx)
      have haT : a ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a S)
      have haU : a ∉ S ∪ T := by simp [ha, haT]
      rw [Finset.insert_union, finsetXor_insert haU, finsetXor_insert ha, ih hdisj', Bool.xor_assoc]

private theorem finsetXor_symmDiff {α : Type*} [DecidableEq α] (S T : Finset α) (f : α → Bool) :
    finsetXor (symmDiff S T) f = xor (finsetXor S f) (finsetXor T f) := by
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hd2 : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hd3 : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hSD : symmDiff S T = (S \ T) ∪ (T \ S) := by
    ext x; simp [symmDiff, Finset.mem_union, Finset.mem_sdiff]
  have hfxS : finsetXor S f = xor (finsetXor (S \ T) f) (finsetXor (S ∩ T) f) := by
    conv_lhs => rw [hS]
    exact finsetXor_union_disjoint hd1 f
  have hfxT : finsetXor T f = xor (finsetXor (T \ S) f) (finsetXor (S ∩ T) f) := by
    conv_lhs => rw [hT]
    exact finsetXor_union_disjoint hd2 f
  rw [hSD, finsetXor_union_disjoint hd3, hfxS, hfxT]
  cases finsetXor (S \ T) f <;> cases finsetXor (T \ S) f <;> cases finsetXor (S ∩ T) f <;> rfl

/-- Linear system over `𝔽₂` with active rows `activeRows ⊆ Fin m` and active variables
`activeCols ⊆ Fin n`. Equation `i` asserts `⨁_{v ∈ activeCols, A i v} x_v = b i`. -/
structure F2LinSys (m n : Nat) where
  A : Fin m → Fin n → Bool
  b : Fin m → Bool
  activeRows : Finset (Fin m)
  activeCols : Finset (Fin n)

namespace F2LinSys

/-- Incidence bipartite graph of `L`. -/
def graph {m n : Nat} (L : F2LinSys m n) : BipGraph m n where
  edge := L.A
  left := L.activeRows
  right := L.activeCols

/-- Active variable support of row `i` in `L`. -/
def rowSupp {m n : Nat} (L : F2LinSys m n) (i : Fin m) : Finset (Fin n) :=
  L.activeCols.filter fun v => L.A i v = true

/-- Boolean evaluation of equation `i` under total assignment `a : Assignment n`. -/
def evalRow {m n : Nat} (L : F2LinSys m n) (i : Fin m) (a : Assignment n) : Bool :=
  decide (finsetXor (L.rowSupp i) a = L.b i)

/-- Satisfaction of subsystem `I` of `L` under `a : Assignment n`. -/
def satisfiesSub {m n : Nat} (L : F2LinSys m n) (I : Finset (Fin m)) (a : Assignment n) : Prop :=
  ∀ i ∈ I, L.evalRow i a = true

/-- Unsatisfiability of all active equations of `L`. -/
def Unsatisfiable {m n : Nat} (L : F2LinSys m n) : Prop :=
  ∀ a : Assignment n, ¬ L.satisfiesSub L.activeRows a

/-- Partial variable assignment `ρ` does not falsify any active equation of `L` whose active
variables are all fixed by `ρ`. -/
def CompatibleAssign {m n : Nat} (L : F2LinSys m n) (ρ : PartialAssign n) : Prop :=
  ∀ i ∈ L.activeRows,
    (∀ v ∈ L.rowSupp i, (ρ v).isSome = true) →
    finsetXor (L.rowSupp i) (fun v => (ρ v).getD false) = L.b i

/-- Restrict `L` by partial variable assignment `ρ`: fixes assigned variables, adjusts RHSs,
and drops rows with no remaining unassigned active variables (`0 = 0` when compatible). -/
def restrict {m n : Nat} (L : F2LinSys m n) (ρ : PartialAssign n) : F2LinSys m n where
  A := L.A
  b := fun i =>
    xor (L.b i) (finsetXor ((L.rowSupp i).filter fun v => (ρ v).isSome)
      (fun v => (ρ v).getD false))
  activeCols := L.activeCols \ (Finset.univ.filter fun v => (ρ v).isSome = true)
  activeRows := L.activeRows.filter fun i =>
    ∃ v ∈ L.activeCols \ (Finset.univ.filter fun w => (ρ w).isSome = true), L.A i v = true

/-- Exact graph identity `(L.restrict ρ).graph = L.graph.deleteRight (dom ρ)`. -/
theorem restrict_graph {m n : Nat} (L : F2LinSys m n) (ρ : PartialAssign n) :
    (L.restrict ρ).graph = L.graph.deleteRight (Finset.univ.filter fun v => (ρ v).isSome = true) :=
  rfl

/-- Overlay partial assignment `ρ` onto total assignment `a`. -/
def overrideAssign {n : Nat} (ρ : PartialAssign n) (a : Assignment n) : Assignment n :=
  fun v => match ρ v with | some b => b | none => a v

/-- Evaluation of any surviving row in `L.restrict ρ` under `a` equals evaluation of the
original row in `L` under the overlaid assignment `overrideAssign ρ a`. -/
theorem evalRow_restrict_eq {m n : Nat} (L : F2LinSys m n) (ρ : PartialAssign n)
    (i : Fin m) (a : Assignment n) :
    (L.restrict ρ).evalRow i a = L.evalRow i (overrideAssign ρ a) := by
  let D := Finset.univ.filter fun v : Fin n => (ρ v).isSome = true
  have hpart : L.rowSupp i = (L.restrict ρ).rowSupp i ∪ (L.rowSupp i).filter (fun v => (ρ v).isSome) := by
    ext v
    simp only [rowSupp, restrict, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    cases h : (ρ v).isSome <;> simp [h]
  have hdisj : Disjoint ((L.restrict ρ).rowSupp i)
      ((L.rowSupp i).filter fun v => (ρ v).isSome) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [rowSupp, restrict, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hv1 hv2
    exact hv1.1.2 hv2.2
  have hcongr1 : finsetXor ((L.restrict ρ).rowSupp i) (overrideAssign ρ a) =
      finsetXor ((L.restrict ρ).rowSupp i) a := by
    refine finsetXor_congr fun v hv => ?_
    simp only [rowSupp, restrict, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hv
    cases hrv : ρ v with
    | none => simp [overrideAssign, hrv]
    | some b => exfalso; exact hv.1.2 (by simp [hrv])
  have hcongr2 : finsetXor ((L.rowSupp i).filter fun v => (ρ v).isSome) (overrideAssign ρ a) =
      finsetXor ((L.rowSupp i).filter fun v => (ρ v).isSome) (fun v => (ρ v).getD false) := by
    refine finsetXor_congr fun v hv => ?_
    have hsome : (ρ v).isSome = true := (Finset.mem_filter.mp hv).2
    cases hrv : ρ v with
    | none => simp [hrv] at hsome
    | some b => simp [overrideAssign, hrv]
  have hxor : finsetXor (L.rowSupp i) (overrideAssign ρ a) =
      xor (finsetXor ((L.restrict ρ).rowSupp i) a)
        (finsetXor ((L.rowSupp i).filter fun v => (ρ v).isSome) (fun v => (ρ v).getD false)) := by
    conv_lhs => rw [hpart]
    rw [finsetXor_union_disjoint hdisj, hcongr1, hcongr2]
  dsimp only [evalRow]
  rw [hxor]
  have hb_eq : (L.restrict ρ).b i =
      xor (L.b i) (finsetXor ((L.rowSupp i).filter fun v => (ρ v).isSome)
        (fun v => (ρ v).getD false)) := rfl
  rw [hb_eq]
  set x := finsetXor ((L.restrict ρ).rowSupp i) a
  set y := finsetXor ((L.rowSupp i).filter fun v => (ρ v).isSome) (fun v => (ρ v).getD false)
  cases x <;> cases y <;> cases L.b i <;> rfl

/-- Compatible restriction preserves satisfaction: any assignment `a` satisfying all surviving
rows in `I ∩ (L.restrict ρ).activeRows` extends via `overrideAssign ρ a` to satisfy all of `I`. -/
theorem satisfiesSub_override_of_restrict {m n : Nat} {L : F2LinSys m n} {ρ : PartialAssign n}
    (hcomp : L.CompatibleAssign ρ) {I : Finset (Fin m)} (hI : I ⊆ L.activeRows)
    {a : Assignment n}
    (hsat : (L.restrict ρ).satisfiesSub (I ∩ (L.restrict ρ).activeRows) a) :
    L.satisfiesSub I (overrideAssign ρ a) := by
  intro i hi
  by_cases hsurv : i ∈ (L.restrict ρ).activeRows
  · rw [← evalRow_restrict_eq L ρ i a]
    exact hsat i (Finset.mem_inter.mpr ⟨hi, hsurv⟩)
  · have hall : ∀ v ∈ L.rowSupp i, (ρ v).isSome = true := by
      intro v hv
      by_contra hnot
      apply hsurv
      obtain ⟨hvC, hA⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hI hi, v,
        Finset.mem_sdiff.mpr ⟨hvC, by simp [hnot]⟩, hA⟩
    have heq := hcomp i (hI hi) hall
    have hcongr : finsetXor (L.rowSupp i) (overrideAssign ρ a) =
        finsetXor (L.rowSupp i) (fun v => (ρ v).getD false) := by
      refine finsetXor_congr fun v hv => ?_
      have hs := hall v hv
      cases hrv : ρ v with
      | none => simp [hrv] at hs
      | some b => simp [overrideAssign, hrv]
    dsimp only [evalRow]
    rw [hcongr, heq]; exact decide_eq_true rfl

end F2LinSys

/-! ### Inline `𝔽₂` Gaussian Pivot Elimination (`f2_unsat_dual_xor`) & `Lemma 17` -/

private def eqListSat {n : Nat} (eqs : List (Finset (Fin n) × Bool)) (a : Assignment n) : Prop :=
  ∀ e ∈ eqs, finsetXor e.1 a = e.2

private def selXorSupp {n : Nat} : List (Finset (Fin n) × Bool) → List Bool → Finset (Fin n)
  | [], _ => ∅
  | _, [] => ∅
  | e :: es, true :: cs => symmDiff e.1 (selXorSupp es cs)
  | _ :: es, false :: cs => selXorSupp es cs

private def selXorRhs {n : Nat} : List (Finset (Fin n) × Bool) → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | e :: es, true :: cs => xor e.2 (selXorRhs es cs)
  | _ :: es, false :: cs => selXorRhs es cs

private theorem symmDiff_three_comm {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiff A (symmDiff B C) = symmDiff B (symmDiff A C) := by
  rw [← symmDiff_assoc, symmDiff_comm A B, symmDiff_assoc]

private theorem symmDiff_cancel_mid {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiff (symmDiff A B) (symmDiff B C) = symmDiff A C := by
  rw [symmDiff_assoc, ← symmDiff_assoc B B C, symmDiff_self, bot_symmDiff]

private theorem foldl_flip_xor {n : Nat} (v : Fin n) :
    ∀ (zs : List ((Finset (Fin n) × Bool) × Bool)) (init : Bool),
      zs.foldl (fun acc (e, b) => if b && decide (v ∈ e.1) then !acc else acc) init =
      xor init (zs.foldl (fun acc (e, b) => if b && decide (v ∈ e.1) then !acc else acc) false)
  | [], init => by cases init <;> rfl
  | z :: zs, init => by
      simp only [List.foldl_cons]
      rw [foldl_flip_xor v zs, foldl_flip_xor v zs (if z.2 && decide (v ∈ z.1.1) then !false else false)]
      cases init <;> cases z.2 <;> cases decide (v ∈ z.1.1) <;>
        cases (zs.foldl (fun acc (e, b) => if b && decide (v ∈ e.1) then !acc else acc) false) <;> rfl

private theorem selXor_map_elimEq {n : Nat} (v : Fin n) (piv : Finset (Fin n) × Bool) :
    ∀ (xs : List (Finset (Fin n) × Bool)) (bs : List Bool),
      bs.length = xs.length →
      let elimEq : Finset (Fin n) × Bool → Finset (Fin n) × Bool := fun e =>
        if v ∈ e.1 then (symmDiff e.1 piv.1, xor e.2 piv.2) else e
      let fl := (List.zip xs bs).foldl (fun acc (e, c) =>
        if c && decide (v ∈ e.1) then !acc else acc) false
      selXorSupp (xs.map elimEq) bs =
        (if fl then symmDiff piv.1 (selXorSupp xs bs) else selXorSupp xs bs) ∧
      selXorRhs (xs.map elimEq) bs =
        (if fl then xor piv.2 (selXorRhs xs bs) else selXorRhs xs bs)
  | [], [], _ => by simp [selXorSupp, selXorRhs]
  | [], _ :: _, hbs => by simp at hbs
  | _ :: _, [], hbs => by simp at hbs
  | e :: es, c :: bs', hbs => by
      have ih' := selXor_map_elimEq v piv es bs' (by simp at hbs; exact hbs)
      dsimp only [List.zip_cons_cons, List.foldl_cons]
      rw [foldl_flip_xor v]
      cases c with
      | false => simpa [selXorSupp, selXorRhs] using ih'
      | true =>
          rw [List.map_cons]
          dsimp only [selXorSupp, selXorRhs]
          rw [ih'.1, ih'.2]
          by_cases hve : v ∈ e.1
          · simp only [hve, ↓reduceIte, decide_true, Bool.and_true, Bool.not_false, Bool.true_xor]
            cases (List.zip es bs').foldl (fun acc (e, b) =>
              if b && decide (v ∈ e.1) then !acc else acc) false
            · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
              refine ⟨?_, ?_⟩
              · rw [symmDiff_comm e.1 piv.1, symmDiff_assoc]
              · cases e.2 <;> cases piv.2 <;> cases selXorRhs es bs' <;> rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine ⟨symmDiff_cancel_mid e.1 piv.1 (selXorSupp es bs'), ?_⟩
              cases e.2 <;> cases piv.2 <;> cases selXorRhs es bs' <;> rfl
          · simp only [hve, ↓reduceIte, decide_false, Bool.and_false, Bool.false_xor]
            cases (List.zip es bs').foldl (fun acc (e, b) =>
              if b && decide (v ∈ e.1) then !acc else acc) false
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
            · simp only [↓reduceIte]
              refine ⟨symmDiff_three_comm e.1 piv.1 (selXorSupp es bs'), ?_⟩
              cases e.2 <;> cases piv.2 <;> cases selXorRhs es bs' <;> rfl

private theorem selXor_toggle_at {n : Nat} :
    ∀ (xs : List (Finset (Fin n) × Bool)) (bs : List Bool) (j : Nat)
      (hj : j < xs.length), bs.length = xs.length → ∀ (fl : Bool),
      let bs2 := (List.range xs.length).map fun i =>
        let ci := bs[i]?.getD false
        if i = j then xor ci fl else ci
      selXorSupp xs bs2 =
        (if fl then symmDiff (xs[j]'hj).1 (selXorSupp xs bs) else selXorSupp xs bs) ∧
      selXorRhs xs bs2 =
        (if fl then xor (xs[j]'hj).2 (selXorRhs xs bs) else selXorRhs xs bs)
  | [], _, _, hj, _, _ => by cases hj
  | _ :: _, [], _, _, hbs, _ => by simp at hbs
  | e :: es, c :: bs', j, hj, hbs, fl => by
      have hbs' : bs'.length = es.length := by simp at hbs; exact hbs
      have hrange : ((List.range (es.length + 1)).map fun i =>
          let bs0 := c :: bs'
          let ci := bs0[i]?.getD false
          if i = j then xor ci fl else ci) =
          (if 0 = j then xor c fl else c) ::
            ((List.range es.length).map fun i =>
              let ci := bs'[i]?.getD false
              if i + 1 = j then xor ci fl else ci) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      dsimp only [List.length_cons]
      rw [hrange]
      cases j with
      | zero =>
          have htail : ((List.range es.length).map fun i =>
              let ci := bs'[i]?.getD false
              if i + 1 = 0 then xor ci fl else ci) = bs' := by
            apply List.ext_getElem (by simp [hbs'])
            intro m hm1 hm2
            simp only [List.getElem_map, List.getElem_range, Nat.succ_ne_zero,
              ↓reduceIte, List.getElem?_eq_getElem hm2, Option.getD_some]
          rw [htail]
          simp only [↓reduceIte, List.getElem_cons_zero]
          cases fl <;> cases c <;> simp [selXorSupp, selXorRhs]
      | succ j' =>
          have hj' : j' < es.length := Nat.lt_of_succ_lt_succ hj
          have hih := selXor_toggle_at es bs' j' hj' hbs' fl
          have hneq : 0 ≠ j' + 1 := Nat.zero_ne_add_one j'
          have heq_map : ((List.range es.length).map fun i =>
              let ci := bs'[i]?.getD false
              if i + 1 = j' + 1 then xor ci fl else ci) =
              ((List.range es.length).map fun i =>
                let ci := bs'[i]?.getD false
                if i = j' then xor ci fl else ci) := by
            apply List.map_congr_left
            intro i _; simp only [Nat.succ.injEq]
          rw [heq_map]
          simp only [hneq, ↓reduceIte, List.getElem_cons_succ]
          cases c with
          | false => simpa [selXorSupp, selXorRhs] using hih
          | true =>
              simp only [selXorSupp, selXorRhs, hih.1, hih.2]
              cases fl
              · simp
              · simp only [↓reduceIte]
                refine ⟨symmDiff_three_comm e.1 (es[j']'hj').1 (selXorSupp es bs'), ?_⟩
                cases e.2 <;> cases (es[j']'hj').2 <;> cases selXorRhs es bs' <;> rfl

private theorem f2_unsat_dual_xor_aux {n : Nat} :
    ∀ (k : Nat) (V : Finset (Fin n)), V.card = k →
      ∀ (eqs : List (Finset (Fin n) × Bool)),
        (∀ e ∈ eqs, e.1 ⊆ V) →
        (∀ a : Assignment n, ¬ eqListSat eqs a) →
        ∃ cs : List Bool, cs.length = eqs.length ∧
          selXorSupp eqs cs = ∅ ∧ selXorRhs eqs cs = true
  | 0, V, hVcard, eqs, hsub, hunsat => by
      have hV0 : V = ∅ := Finset.card_eq_zero.mp hVcard
      subst hV0
      have hex : ∃ e ∈ eqs, e.2 = true := by
        by_contra hno
        push Not at hno
        apply hunsat (fun _ => false)
        intro e he
        have he1 : e.1 = ∅ := Finset.subset_empty.mp (hsub e he)
        have he2 : e.2 = false := Bool.eq_false_iff.mpr (hno e he)
        rw [he1, he2]; exact finsetXor_empty _
      clear hunsat
      induction eqs with
      | nil => obtain ⟨_, h, _⟩ := hex; cases h
      | cons e es ih =>
          by_cases he2 : e.2 = true
          · refine ⟨true :: List.replicate es.length false, by simp, ?_, ?_⟩
            · have he1 : e.1 = ∅ := Finset.subset_empty.mp (hsub e List.mem_cons_self)
              have hzero : ∀ (xs : List (Finset (Fin n) × Bool)),
                  selXorSupp xs (List.replicate xs.length false) = ∅ := by
                intro xs; induction xs with | nil => rfl | cons _ _ i => exact i
              simp [selXorSupp, he1, hzero]
            · have hzero : ∀ (xs : List (Finset (Fin n) × Bool)),
                  selXorRhs xs (List.replicate xs.length false) = false := by
                intro xs; induction xs with | nil => rfl | cons _ _ i => exact i
              simp [selXorRhs, he2, hzero]
          · have hex' : ∃ e' ∈ es, e'.2 = true := by
              obtain ⟨e', he', ht⟩ := hex
              rcases List.mem_cons.mp he' with rfl | hrest
              · exact False.elim (he2 ht)
              · exact ⟨e', hrest, ht⟩
            obtain ⟨cs, hlen, hsup, hrhs⟩ :=
              ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hex'
            exact ⟨false :: cs, by simp [hlen], hsup, hrhs⟩
  | k + 1, V, hVcard, eqs, hsub, hunsat => by
      have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvV⟩ := hVne
      let V' := V.erase v
      have hV'card : V'.card = k := by rw [Finset.card_erase_of_mem hvV, hVcard]; omega
      by_cases hhas : ∃ e ∈ eqs, v ∈ e.1
      · -- Pivot on the first equation containing `v`.
        have hfind : ∃ (idx : Nat) (hidx : idx < eqs.length), v ∈ (eqs[idx]'hidx).1 := by
          obtain ⟨e, he, hve⟩ := hhas
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
          exact ⟨idx, hidx, hve⟩
        obtain ⟨pIdx, hpIdx, hvp⟩ := hfind
        let piv := eqs[pIdx]'hpIdx
        let elimEq : Finset (Fin n) × Bool → Finset (Fin n) × Bool := fun e =>
          if v ∈ e.1 then (symmDiff e.1 piv.1, xor e.2 piv.2) else e
        let eqs' := eqs.map elimEq
        have hsub' : ∀ e' ∈ eqs', e'.1 ⊆ V' := by
          intro e' he'
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
          dsimp only [elimEq]
          split_ifs with hve
          · intro u hu
            have hne : u ≠ v := by
              intro h; subst h
              rw [Finset.mem_symmDiff] at hu
              exact hu.elim (fun h => h.2 hvp) (fun h => h.2 hve)
            refine Finset.mem_erase.mpr ⟨hne, ?_⟩
            rw [Finset.mem_symmDiff] at hu
            rcases hu with ⟨hu1, _⟩ | ⟨hu2, _⟩
            · exact hsub e he hu1
            · exact hsub piv (List.getElem_mem hpIdx) hu2
          · intro u hu
            exact Finset.mem_erase.mpr ⟨fun h => hve (h ▸ hu), hsub e he hu⟩
        have hunsat' : ∀ a : Assignment n, ¬ eqListSat eqs' a := by
          intro a hsat'
          let valV : Bool := xor piv.2 (finsetXor (piv.1.erase v) a)
          let a' : Assignment n := fun u => if u = v then valV else a u
          have hpiv_sat : finsetXor piv.1 a' = piv.2 := by
            have hins : piv.1 = insert v (piv.1.erase v) := (Finset.insert_erase hvp).symm
            rw [hins, finsetXor_insert (Finset.notMem_erase v piv.1)]
            have hcongr : finsetXor (piv.1.erase v) a' = finsetXor (piv.1.erase v) a :=
              finsetXor_congr fun u hu => by
                have hne : u ≠ v := (Finset.mem_erase.mp hu).1
                simp [a', hne]
            rw [hcongr]
            simp only [a', ↓reduceIte, valV]
            cases piv.2 <;> cases finsetXor (piv.1.erase v) a <;> rfl
          apply hunsat a'
          intro e he
          have he' : finsetXor (elimEq e).1 a = (elimEq e).2 :=
            hsat' (elimEq e) (List.mem_map.mpr ⟨e, he, rfl⟩)
          have hcongr_e' : finsetXor (elimEq e).1 a' = finsetXor (elimEq e).1 a := by
            refine finsetXor_congr fun u hu => ?_
            have huV' := hsub' (elimEq e) (List.mem_map.mpr ⟨e, he, rfl⟩) hu
            have hne : u ≠ v := (Finset.mem_erase.mp huV').1
            simp [a', hne]
          rw [← hcongr_e'] at he'
          dsimp only [elimEq] at he'
          split_ifs at he' with hve
          · rw [finsetXor_symmDiff, hpiv_sat] at he'
            cases h1 : finsetXor e.1 a' <;> cases h2 : e.2 <;> cases h3 : piv.2 <;> simp_all
          · exact he'
        obtain ⟨cs', hlen', hsup', hrhs'⟩ :=
          f2_unsat_dual_xor_aux k V' hV'card eqs' hsub' hunsat'
        have hlen_eq : cs'.length = eqs.length := by simpa [eqs'] using hlen'
        -- Count how many selected equations had `v ∈ e.1` (to toggle `pIdx` by parity).
        let pivFlip : Bool :=
          (List.zip eqs cs').foldl (fun acc (e, c) =>
            if c && decide (v ∈ e.1) then !acc else acc) false
        let cs : List Bool :=
          (List.range eqs.length).map fun i =>
            let ci := cs'[i]?.getD false
            if i = pIdx then xor ci pivFlip else ci
        -- Verify `(selXorSupp eqs cs, selXorRhs eqs cs) = (selXorSupp eqs' cs', selXorRhs eqs' cs')`.
        have hstep := selXor_map_elimEq v piv eqs cs' hlen_eq
        have htog := selXor_toggle_at eqs cs' pIdx hpIdx hlen_eq pivFlip
        refine ⟨cs, by simp [cs], ?_, ?_⟩
        · rw [htog.1, ← hstep.1]; exact hsup'
        · rw [htog.2, ← hstep.2]; exact hrhs'
      · push Not at hhas
        have hsub' : ∀ e ∈ eqs, e.1 ⊆ V' := fun e he u hu =>
          Finset.mem_erase.mpr ⟨fun h => hhas e he (h ▸ hu), hsub e he hu⟩
        exact f2_unsat_dual_xor_aux k V' hV'card eqs hsub' hunsat

private theorem mem_selXorSupp_of_unique {n : Nat} :
    ∀ (xs : List (Finset (Fin n) × Bool)) (bs : List Bool) (v : Fin n)
      (hbs : bs.length = xs.length),
      (∃ i : Fin xs.length, bs[i.val]'(hbs.symm ▸ i.isLt) = true ∧ v ∈ xs[i.val].1 ∧
        ∀ j : Fin xs.length, j ≠ i → bs[j.val]'(hbs.symm ▸ j.isLt) = true → v ∉ xs[j.val].1) →
      v ∈ selXorSupp xs bs
  | [], _, _, _, ⟨i, _, _, _⟩ => Fin.elim0 i
  | e :: es, [], _, hbs, _ => by simp at hbs
  | e :: es, c :: bs, v, hbs, ⟨i, hci, hvi, huniq⟩ => by
      have hbs' : bs.length = es.length := by simp at hbs; exact hbs
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, List.getElem_cons_zero] at hci hvi
          subst hci
          have hnin : v ∉ selXorSupp es bs := by
            have hgo : ∀ (ys : List (Finset (Fin n) × Bool)) (ds : List Bool)
                (hds : ds.length = ys.length),
                (∀ k : Fin ys.length, ds[k.val]'(hds.symm ▸ k.isLt) = true → v ∉ ys[k.val].1) →
                v ∉ selXorSupp ys ds := by
              intro ys
              induction ys with
              | nil => intro ds _ _; cases ds <;> simp [selXorSupp]
              | cons y ys ihy =>
                  intro ds hds hall
                  cases ds with
                  | nil => simp at hds
                  | cons d ds' =>
                      have hrest := ihy ds' (by simp at hds; exact hds)
                        (fun k hk => hall k.succ hk)
                      cases d with
                      | false => exact hrest
                      | true =>
                          simp only [selXorSupp, Finset.mem_symmDiff]
                          have hny := hall ⟨0, Nat.succ_pos _⟩ rfl
                          tauto
            exact hgo es bs hbs' (fun k hk => huniq k.succ (Fin.succ_ne_zero k) hk)
          simp only [selXorSupp, Finset.mem_symmDiff]
          exact Or.inl ⟨hvi, hnin⟩
      | succ i' =>
          have hih := mem_selXorSupp_of_unique es bs v hbs'
            ⟨i', hci, hvi, fun j' hne => huniq j'.succ (fun h => hne (Fin.succ_injective _ h))⟩
          cases c with
          | false => exact hih
          | true =>
              have hne0 : v ∉ e.1 := huniq ⟨0, Nat.succ_pos _⟩ (Fin.succ_ne_zero i').symm rfl
              simp only [selXorSupp, Finset.mem_symmDiff]
              exact Or.inr ⟨hih, hne0⟩

private theorem selXor_eval_sat {n : Nat} :
    ∀ (xs : List (Finset (Fin n) × Bool)) (bs : List Bool) (a : Assignment n)
      (hbs : bs.length = xs.length),
      (∀ k : Fin xs.length, bs[k.val]'(hbs.symm ▸ k.isLt) = true →
        finsetXor xs[k.val].1 a = xs[k.val].2) →
      finsetXor (selXorSupp xs bs) a = selXorRhs xs bs
  | [], [], _, _, _ => finsetXor_empty _
  | [], _ :: _, _, hbs, _ => by simp at hbs
  | _ :: _, [], _, hbs, _ => by simp at hbs
  | e :: es, c :: bs, a, hbs, hsat => by
      have hbs' : bs.length = es.length := by simp at hbs; exact hbs
      have hih := selXor_eval_sat es bs a hbs' (fun k hk => hsat k.succ hk)
      cases c with
      | false => exact hih
      | true =>
          have h0 : finsetXor e.1 a = e.2 := hsat ⟨0, Nat.succ_pos _⟩ rfl
          simp only [selXorSupp, selXorRhs, finsetXor_symmDiff, h0, hih]

/-- **`Lemma 17` (`gt24_lemma17_local_sat`, GT '24 Sec. 6):**
For any `(r, Δ, cNum / cDen)`-weakly expanding linear system `L` (`1 ≤ cNum`), any variable subset
`S ⊆ L.activeCols` with `2 * cDen * |S| ≤ cNum * r`, and any truth assignment `τ` on `S`:
if `τ` extends to a solution of `L_{Cl(S)}`, then `τ` extends to a solution of `L_I` for EVERY
subsystem `I ⊆ L.activeRows` of size `2 * |I| ≤ r`! -/
theorem gt24_lemma17_local_sat {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    {S : Finset (Fin n)} (hS : S ⊆ L.activeCols) (hScard : 2 * cDen * S.card ≤ cNum * r)
    (τ : Assignment n)
    (hCl_sat : ∃ a : Assignment n, (∀ v ∈ S, a v = τ v) ∧ L.satisfiesSub (L.graph.cl r S) a)
    {I : Finset (Fin m)} (hI : I ⊆ L.activeRows) (hIcard : 2 * I.card ≤ r) :
    ∃ a' : Assignment n, (∀ v ∈ S, a' v = τ v) ∧ L.satisfiesSub I a' := by
  by_contra hunsat
  let Slist := S.toList
  let Ilist := I.toList
  let eqsS : List (Finset (Fin n) × Bool) := Slist.map fun v => ({v}, τ v)
  let eqsI : List (Finset (Fin n) × Bool) := Ilist.map fun i => (L.rowSupp i, L.b i)
  let eqs := eqsS ++ eqsI
  have hsubV : ∀ e ∈ eqs, e.1 ⊆ L.activeCols := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
      exact Finset.singleton_subset_iff.mpr (hS (Finset.mem_toList.mp hv))
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
      exact Finset.filter_subset _ _
  have hno_sol : ∀ a : Assignment n, ¬ eqListSat eqs a := by
    intro a hsat
    apply hunsat
    refine ⟨a, fun v hv => ?_, fun i hi => ?_⟩
    · have h := hsat ({v}, τ v) (List.mem_append_left _
        (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩))
      simpa [finsetXor] using h
    · have h := hsat (L.rowSupp i, L.b i) (List.mem_append_right _
        (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩))
      exact decide_eq_true h
  obtain ⟨cs, hlen, hsup, hrhs⟩ :=
    f2_unsat_dual_xor_aux L.activeCols.card L.activeCols rfl eqs hsubV hno_sol
  -- Extract selected subset `I' ⊆ I` from the `eqsI` slice of `cs`.
  let csS := cs.take eqsS.length
  let csI := cs.drop eqsS.length
  have hcs_split : cs = csS ++ csI := (List.take_append_drop eqsS.length cs).symm
  have hlenS : csS.length = eqsS.length := by
    simp only [csS, List.length_take]; simp only [eqs, List.length_append] at hlen; omega
  have hlenI : csI.length = eqsI.length := by
    simp only [csI, List.length_drop]; simp only [eqs, List.length_append] at hlen; omega
  let I' : Finset (Fin m) :=
    ((List.finRange Ilist.length).filter fun k => csI[k.val]?.getD false).toFinset.image
      fun k => Ilist[k.val]
  have hI'_sub_I : I' ⊆ I := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_toList.mp (List.getElem_mem k.isLt)
  -- Helper: `selXorSupp (xs ++ ys) (bs₁ ++ bs₂) = symmDiff (selXorSupp xs bs₁) (selXorSupp ys bs₂)`.
  have hsupp_app : ∀ (xs ys : List (Finset (Fin n) × Bool)) (bs₁ bs₂ : List Bool),
      bs₁.length = xs.length →
      selXorSupp (xs ++ ys) (bs₁ ++ bs₂) = symmDiff (selXorSupp xs bs₁) (selXorSupp ys bs₂) := by
    intro xs
    induction xs with
    | nil =>
        intro ys bs₁ bs₂ h1
        cases bs₁ with
        | nil => ext u; simp [selXorSupp, Finset.mem_symmDiff]
        | cons _ _ => simp at h1
    | cons x xs ih =>
        intro ys bs₁ bs₂ h1
        cases bs₁ with
        | nil => simp at h1
        | cons b bs₁' =>
            have ih' := ih ys bs₁' bs₂ (by simp at h1; exact h1)
            cases b with
            | false => simpa [selXorSupp] using ih'
            | true =>
                simp only [List.cons_append, selXorSupp, ih']
                ext u; simp only [Finset.mem_symmDiff]; tauto
  rw [hcs_split, hsupp_app eqsS eqsI csS csI hlenS] at hsup
  have hsupp_eq : selXorSupp eqsI csI = selXorSupp eqsS csS := by
    ext u
    have hu : u ∉ symmDiff (selXorSupp eqsS csS) (selXorSupp eqsI csI) := by rw [hsup]; simp
    simp only [Finset.mem_symmDiff, not_or, not_and, not_not] at hu
    exact ⟨fun h => hu.2 h, fun h => hu.1 h⟩
  have hsuppS_sub : selXorSupp eqsS csS ⊆ S := by
    have hgo : ∀ (xs : List (Finset (Fin n) × Bool)) (bs : List Bool),
        (∀ e ∈ xs, e.1 ⊆ S) → selXorSupp xs bs ⊆ S := by
      intro xs
      induction xs with
      | nil => intro bs _; cases bs <;> simp [selXorSupp]
      | cons x xs ih =>
          intro bs hxs
          cases bs with
          | nil => simp [selXorSupp]
          | cons b bs' =>
              have hrest := ih bs' (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
              cases b with
              | false => exact hrest
              | true =>
                  intro u hu
                  rcases Finset.mem_symmDiff.mp hu with ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact hxs x List.mem_cons_self h1
                  · exact hrest h2
    refine hgo eqsS csS fun e he => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact Finset.singleton_subset_iff.mpr (Finset.mem_toList.mp hv)
  -- Every unique neighbor `v ∈ ∂_L(I')` lies in `selXorSupp eqsI csI = selXorSupp eqsS csS ⊆ S`!
  have hbdy_sub_S : L.graph.bdy I' ⊆ S := by
    intro v hv
    obtain ⟨hvR, hc1⟩ := Finset.mem_filter.mp hv
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hc1
    have hi₀_mem : i₀ ∈ I'.filter (fun j => L.graph.edge j v = true) := by
      rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
    obtain ⟨hi₀I', hA0⟩ := Finset.mem_filter.mp hi₀_mem
    obtain ⟨k₀, hk₀_f, hk₀_eq⟩ := Finset.mem_image.mp hi₀I'
    have hk₀_cs : csI[k₀.val]'(by rw [hlenI]; simp [eqsI]) = true := by
      have hm := (List.mem_filter.mp (List.mem_toFinset.mp hk₀_f)).2
      rw [List.getElem?_eq_getElem (by rw [hlenI]; simp [eqsI])] at hm
      exact hm
    have hv_in_I : v ∈ selXorSupp eqsI csI := by
      refine mem_selXorSupp_of_unique eqsI csI v hlenI ?_
      refine ⟨⟨k₀.val, by simp [eqsI]⟩, hk₀_cs, ?_, ?_⟩
      · simp only [eqsI, List.getElem_map, hk₀_eq, F2LinSys.rowSupp, Finset.mem_filter]
        exact ⟨hvR, hA0⟩
      · intro k₁ hne hk₁_cs hv1
        simp only [eqsI, List.getElem_map, F2LinSys.rowSupp, Finset.mem_filter] at hv1
        have hk₁lt : k₁.val < Ilist.length := by simpa [eqsI] using k₁.isLt
        have hi₁_I' : Ilist[k₁.val]'hk₁lt ∈ I' := by
          refine Finset.mem_image.mpr ⟨⟨k₁.val, hk₁lt⟩, ?_, rfl⟩
          refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩)
          rw [List.getElem?_eq_getElem (by rw [hlenI]; exact k₁.isLt)]; exact hk₁_cs
        have hi₁_f : Ilist[k₁.val]'hk₁lt ∈ I'.filter (fun j => L.graph.edge j v = true) :=
          Finset.mem_filter.mpr ⟨hi₁_I', hv1.2⟩
        rw [hi₀_eq, Finset.mem_singleton] at hi₁_f
        have hnd : Ilist.Nodup := Finset.nodup_toList I
        have hidx_eq : k₁.val = k₀.val :=
          (List.Nodup.getElem_inj_iff hnd).mp (hi₁_f.trans hk₀_eq.symm)
        exact hne (Fin.ext hidx_eq)
    rw [hsupp_eq] at hv_in_I
    exact hsuppS_sub hv_in_I
  -- Hence `I'` is `(r, S)`-contained, so `I' ⊆ Cl_L(S)`!
  have hI'_sub_Cl : I' ⊆ L.graph.cl r S :=
    BipGraph.gt24_lemma11_subset_cl hc hW hScard
      ⟨Finset.Subset.trans hI'_sub_I hI,
       le_trans (Finset.card_le_card hI'_sub_I) (by omega), hbdy_sub_S⟩
  -- Contradict satisfiability of `τ ∧ L_{Cl(S)}`!
  obtain ⟨a, haS, haCl⟩ := hCl_sat
  have hsel_sat : ∀ k : Fin eqs.length, cs[k.val]'(hlen.symm ▸ k.isLt) = true →
      finsetXor eqs[k.val].1 a = eqs[k.val].2 := by
    intro k hck
    by_cases hkS : k.val < eqsS.length
    · have hget : eqs[k.val] = eqsS[k.val]'hkS := List.getElem_append_left hkS
      rw [hget]
      have hkS' : k.val < Slist.length := by simpa [eqsS] using hkS
      simp only [eqsS, List.getElem_map]
      have hvS : Slist[k.val]'hkS' ∈ S := Finset.mem_toList.mp (List.getElem_mem hkS')
      simpa [finsetXor] using haS _ hvS
    · have hge : eqsS.length ≤ k.val := by omega
      have hki : k.val - eqsS.length < eqsI.length := by
        have hklt := k.isLt; simp only [eqs, List.length_append] at hklt; omega
      have hget : eqs[k.val] = eqsI[k.val - eqsS.length]'hki := List.getElem_append_right hge
      rw [hget]
      have hki' : k.val - eqsS.length < Ilist.length := by simpa [eqsI] using hki
      have hcsI_true : csI[k.val - eqsS.length]'(by rw [hlenI]; exact hki) = true := by
        have h1 : cs[k.val]'(hlen.symm ▸ k.isLt) =
            csI[k.val - eqsS.length]'(by rw [hlenI]; exact hki) := by
          simp only [csI, List.getElem_drop]
          congr 1; omega
        rw [← h1]; exact hck
      have hi_mem_I' : Ilist[k.val - eqsS.length]'hki' ∈ I' := by
        refine Finset.mem_image.mpr ⟨⟨k.val - eqsS.length, hki'⟩, ?_, rfl⟩
        refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩)
        rw [List.getElem?_eq_getElem (by rw [hlenI]; exact hki)]; exact hcsI_true
      have heval := haCl _ (hI'_sub_Cl hi_mem_I')
      simp only [eqsI, List.getElem_map]
      exact of_decide_eq_true heval
  have hev := selXor_eval_sat eqs cs a hlen hsel_sat
  rw [hrhs] at hev
  rw [hcs_split, hsupp_app eqsS eqsI csS csI hlenS, hsup, finsetXor_empty] at hev
  cases hev

/-! ### Canonical CNF Encoding `f2LinSysToCNF` & `Lemma 14` (Resolution Width Lower Bound) -/

/-- Enumerate all Boolean assignments on a list of variables `vs` as `List (Lit n)` clauses
forbidding every assignment whose XOR parity disagrees with `rhs`. -/
def parityClauses {n : Nat} : List (Fin n) → Bool → List (Clause n)
  | [], rhs => if rhs then [[]] else []
  | v :: vs, rhs =>
      (parityClauses vs rhs).map (fun cl => ⟨v, true⟩ :: cl) ++
      (parityClauses vs (!rhs)).map (fun cl => ⟨v, false⟩ :: cl)

private theorem parityClauses_vars_subset {n : Nat} :
    ∀ (vs : List (Fin n)) (rhs : Bool) (cl : Clause n),
      cl ∈ parityClauses vs rhs → ∀ lt ∈ cl, lt.var ∈ vs
  | [], rhs, cl, hcl, lt, hlt => by
      dsimp only [parityClauses] at hcl
      split_ifs at hcl
      · simp only [List.mem_singleton] at hcl; subst hcl; cases hlt
      · cases hcl
  | v :: vs, rhs, cl, hcl, lt, hlt => by
      dsimp only [parityClauses] at hcl
      rcases List.mem_append.mp hcl with h1 | h2
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h1
        rcases List.mem_cons.mp hlt with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (parityClauses_vars_subset vs rhs c' hc' lt hr)
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h2
        rcases List.mem_cons.mp hlt with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (parityClauses_vars_subset vs (!rhs) c' hc' lt hr)

private theorem parityClauses_length_eq {n : Nat} :
    ∀ (vs : List (Fin n)) (rhs : Bool) (cl : Clause n),
      cl ∈ parityClauses vs rhs → cl.length = vs.length
  | [], rhs, cl, hcl => by
      dsimp only [parityClauses] at hcl; split_ifs at hcl
      · simp only [List.mem_singleton] at hcl; subst hcl; rfl
      · cases hcl
  | v :: vs, rhs, cl, hcl => by
      dsimp only [parityClauses] at hcl
      rcases List.mem_append.mp hcl with h1 | h2
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h1
        simp [parityClauses_length_eq vs rhs c' hc']
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h2
        simp [parityClauses_length_eq vs (!rhs) c' hc']

private theorem parityClauses_vars_eq {n : Nat} :
    ∀ (vs : List (Fin n)) (rhs : Bool) (cl : Clause n),
      cl ∈ parityClauses vs rhs → ∀ v ∈ vs, ∃ lt ∈ cl, lt.var = v
  | [], _, _, _, _, hv => by cases hv
  | v :: vs, rhs, cl, hcl, u, hu => by
      dsimp only [parityClauses] at hcl
      rcases List.mem_append.mp hcl with h1 | h2
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h1
        rcases List.mem_cons.mp hu with rfl | hr
        · exact ⟨⟨u, true⟩, List.mem_cons_self, rfl⟩
        · obtain ⟨lt, hlt, hvar⟩ := parityClauses_vars_eq vs rhs c' hc' u hr
          exact ⟨lt, List.mem_cons_of_mem _ hlt, hvar⟩
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h2
        rcases List.mem_cons.mp hu with rfl | hr
        · exact ⟨⟨u, false⟩, List.mem_cons_self, rfl⟩
        · obtain ⟨lt, hlt, hvar⟩ := parityClauses_vars_eq vs (!rhs) c' hc' u hr
          exact ⟨lt, List.mem_cons_of_mem _ hlt, hvar⟩

private theorem parityClauses_eval_iff {n : Nat} :
    ∀ (vs : List (Fin n)), vs.Nodup → ∀ (rhs : Bool) (a : Assignment n),
      (parityClauses vs rhs).all (fun cl => cl.eval a) = true ↔
        finsetXor vs.toFinset a = rhs
  | [], _, rhs, a => by
      cases rhs <;> simp [parityClauses, finsetXor_empty]
  | v :: vs, hnd, rhs, a => by
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      have hv_fin : v ∉ vs.toFinset := by simpa using hv_nin
      rw [List.toFinset_cons, finsetXor_insert hv_fin]
      simp only [parityClauses, List.all_append, List.all_map, Function.comp_def, Bool.and_eq_true]
      have hih0 := parityClauses_eval_iff vs hvs_nd rhs a
      have hih1 := parityClauses_eval_iff vs hvs_nd (!rhs) a
      cases hav : a v with
      | false =>
          have h1 : (parityClauses vs rhs).all (fun cl => Clause.eval (⟨v, true⟩ :: cl) a) =
              (parityClauses vs rhs).all (fun cl => cl.eval a) := by
            induction (parityClauses vs rhs) with
            | nil => rfl
            | cons c cs ih => simp [Clause.eval, Lit.eval, hav, ih]
          have h2 : (parityClauses vs (!rhs)).all
              (fun cl => Clause.eval (⟨v, false⟩ :: cl) a) = true := by
            rw [List.all_eq_true]; intro cl _
            simp [Clause.eval, Lit.eval, hav]
          rw [h1, h2]; simp [hih0]
      | true =>
          have h1 : (parityClauses vs rhs).all
              (fun cl => Clause.eval (⟨v, true⟩ :: cl) a) = true := by
            rw [List.all_eq_true]; intro cl _
            simp [Clause.eval, Lit.eval, hav]
          have h2 : (parityClauses vs (!rhs)).all
              (fun cl => Clause.eval (⟨v, false⟩ :: cl) a) =
              (parityClauses vs (!rhs)).all (fun cl => cl.eval a) := by
            induction (parityClauses vs (!rhs)) with
            | nil => rfl
            | cons c cs ih => simp [Clause.eval, Lit.eval, hav, ih]
          rw [h1, h2]
          simp only [true_and, hih1]
          cases finsetXor vs.toFinset a <;> cases rhs <;> simp

/-- Canonical CNF encoding of an `𝔽₂` linear system `L` over its active rows. -/
def f2LinSysToCNF {m n : Nat} (L : F2LinSys m n) : CNF n :=
  ((List.finRange m).filter fun i => decide (i ∈ L.activeRows)).flatMap fun i =>
    parityClauses ((List.finRange n).filter fun v => decide (v ∈ L.rowSupp i)) (L.b i)

/-- Every clause in `f2LinSysToCNF L` has width bounded by `Δ` when `L.graph.HasMaxLeftDeg Δ`. -/
theorem f2LinSysToCNF_clause_len_le {m n Δ : Nat} {L : F2LinSys m n}
    (hdeg : L.graph.HasMaxLeftDeg Δ) {cl : Clause n} (hcl : cl ∈ f2LinSysToCNF L) :
    cl.length ≤ Δ := by
  obtain ⟨i, hi, hcl_p⟩ := List.mem_flatMap.mp hcl
  have hiR : i ∈ L.activeRows := of_decide_eq_true (List.mem_filter.mp hi).2
  have hlen := parityClauses_length_eq _ (L.b i) cl hcl_p
  rw [hlen]
  have hnd : ((List.finRange n).filter fun v => decide (v ∈ L.rowSupp i)).Nodup :=
    (List.nodup_finRange n).filter _
  have hfin : ((List.finRange n).filter fun v => decide (v ∈ L.rowSupp i)).toFinset = L.rowSupp i := by
    ext v; simp
  have hcard : ((List.finRange n).filter fun v => decide (v ∈ L.rowSupp i)).length =
      (L.rowSupp i).card := by
    rw [← List.toFinset_card_of_nodup hnd, hfin]
  rw [hcard]; exact hdeg i hiR

/-- Exact semantic equivalence between `f2LinSysToCNF L` and `L.satisfiesSub L.activeRows`. -/
theorem f2LinSysToCNF_eval_iff {m n : Nat} (L : F2LinSys m n) (a : Assignment n) :
    (f2LinSysToCNF L).eval a = true ↔ L.satisfiesSub L.activeRows a := by
  dsimp only [f2LinSysToCNF, CNF.eval, F2LinSys.satisfiesSub, F2LinSys.evalRow]
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hrow : (parityClauses ((List.finRange n).filter fun v => decide (v ∈ L.rowSupp i))
        (L.b i)).all (fun cl => cl.eval a) = true := by
      rw [List.all_eq_true]
      intro cl hcl
      exact h cl (List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr
        ⟨List.mem_finRange i, decide_eq_true hi⟩, hcl⟩)
    have hnd := (List.nodup_finRange n).filter (fun v => decide (v ∈ L.rowSupp i))
    have hiff := (parityClauses_eval_iff _ hnd (L.b i) a).mp hrow
    have hfin : ((List.finRange n).filter fun v => decide (v ∈ L.rowSupp i)).toFinset =
        L.rowSupp i := by ext v; simp
    rw [hfin] at hiff
    exact decide_eq_true hiff
  · intro h cl hcl
    obtain ⟨i, hi, hcl_p⟩ := List.mem_flatMap.mp hcl
    have hiR : i ∈ L.activeRows := of_decide_eq_true (List.mem_filter.mp hi).2
    have hsat := of_decide_eq_true (h i hiR)
    have hnd := (List.nodup_finRange n).filter (fun v => decide (v ∈ L.rowSupp i))
    have hfin : ((List.finRange n).filter fun v => decide (v ∈ L.rowSupp i)).toFinset =
        L.rowSupp i := by ext v; simp
    have hall := (parityClauses_eval_iff _ hnd (L.b i) a).mpr (by rw [hfin]; exact hsat)
    exact List.all_eq_true.mp hall cl hcl_p

/-- **`Lemma 14` (`gt24_lemma14_weak_expander_res_width`, GT '24 Sec. 3.2):**
Any `(r, Δ, cNum / cDen)`-weakly expanding linear system `L` (`1 ≤ cNum, 1 ≤ cDen`) admits a
`KConsistencyFamily (f2LinSysToCNF L) (w + 1)` and therefore admits NO narrow width-`≤ w`
Resolution refutation whenever `2 * cDen * (w + 1) ≤ cNum * r`. -/
theorem gt24_lemma14_weak_expander_res_width {m n r Δ cNum cDen w : Nat}
    {L : F2LinSys m n} (hc : 1 ≤ cNum) (hd : 1 ≤ cDen)
    (hW : L.graph.IsWeakExpander r Δ cNum cDen)
    (hw : 2 * cDen * (w + 1) ≤ cNum * r) :
    Nonempty (KConsistencyFamily (f2LinSysToCNF L) (w + 1)) ∧
    ¬ HasNarrowWidthRefutation (f2LinSysToCNF L) w := by
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.mul_zero] at hw
    have : 2 * cDen * (w + 1) ≥ 2 := by nlinarith
    omega
  let domAct : PartialAssign n → Finset (Fin n) := fun ρ =>
    L.activeCols.filter fun v => (ρ v).isSome = true
  have hdom_card : ∀ ρ : PartialAssign n, (domAct ρ).card ≤ assignCard ρ := fun ρ => by
    have hsub : domAct ρ ⊆ (assignDom ρ).toFinset := by
      intro v hv
      exact List.mem_toFinset.mpr ((mem_assignDom_iff ρ v).mpr (Finset.mem_filter.mp hv).2)
    have h1 := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (assignDom_nodup ρ)] at h1
  let H : KConsistencyFamily (f2LinSysToCNF L) (w + 1) :=
    { mem := fun ρ => assignCard ρ ≤ w + 1 ∧
        ∃ a : Assignment n,
          (∀ v b, ρ v = some b → a v = b) ∧
          L.satisfiesSub (L.graph.cl r (domAct ρ)) a
      witness := emptyAssign n
      witness_mem := by
        refine ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le _,
          ⟨fun _ => false, fun _ _ h => by simp [emptyAssign] at h, fun i hi => ?_⟩⟩
        exfalso
        have hdom0 : domAct (emptyAssign n) = ∅ := by
          ext v; simp [domAct, emptyAssign]
        rw [hdom0] at hi
        have hC := L.graph.cl_isContained r ∅
        have hC2 := BipGraph.contained_two_mul_card_le hc hW (by simp) hC
        have hne : (L.graph.cl r ∅).Nonempty := ⟨i, hi⟩
        obtain ⟨v, hv⟩ := hW.2.1 _ hC.1 hne hC2
        exact Finset.notMem_empty v (hC.2.2 hv)
      card_le := fun h => h.1
      locally_consistent := by
        rintro ρ ⟨hcard, a, haρ, haCl⟩
        rw [locallyConsistent_iff]
        intro cl hcl
        cases hf : cl.falsifiedBy ρ with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨i, hi, hcl_p⟩ := List.mem_flatMap.mp hcl
            have hiR : i ∈ L.activeRows := of_decide_eq_true (List.mem_filter.mp hi).2
            have hall_f := (Clause.falsifiedBy_iff ρ cl).mp hf
            have hsupp_sub : L.rowSupp i ⊆ domAct ρ := by
              intro v hv
              have hv_list : v ∈ (List.finRange n).filter (fun u => decide (u ∈ L.rowSupp i)) :=
                List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
              obtain ⟨lt, hlt, hvar⟩ := parityClauses_vars_eq _ (L.b i) cl hcl_p v hv_list
              have hltf := hall_f lt hlt
              rw [hvar] at hltf
              exact Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hv).1, by rw [hltf]; rfl⟩
            have hcont : L.graph.IsContained r (domAct ρ) {i} := by
              refine ⟨Finset.singleton_subset_iff.mpr hiR, by simpa using hr1, ?_⟩
              intro v hv
              obtain ⟨hvR, hc1⟩ := Finset.mem_filter.mp hv
              obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
              have hjmem : j ∈ ({i} : Finset (Fin m)).filter (fun k => L.graph.edge k v = true) := by
                rw [hj]; exact Finset.mem_singleton_self j
              obtain ⟨hji, hA⟩ := Finset.mem_filter.mp hjmem
              rw [Finset.mem_singleton] at hji; subst hji
              exact hsupp_sub (Finset.mem_filter.mpr ⟨hvR, hA⟩)
            have hdom_le : 2 * cDen * (domAct ρ).card ≤ cNum * r :=
              le_trans (Nat.mul_le_mul_left _ (le_trans (hdom_card ρ) hcard)) hw
            have hiCl : i ∈ L.graph.cl r (domAct ρ) :=
              Finset.singleton_subset_iff.mp (BipGraph.gt24_lemma11_subset_cl hc hW hdom_le hcont)
            have hsat_i := of_decide_eq_true (haCl i hiCl)
            have hnd := (List.nodup_finRange n).filter (fun v => decide (v ∈ L.rowSupp i))
            have hfin : ((List.finRange n).filter fun v => decide (v ∈ L.rowSupp i)).toFinset =
                L.rowSupp i := by ext v; simp
            have hall_cl := (parityClauses_eval_iff _ hnd (L.b i) a).mpr (by rw [hfin]; exact hsat_i)
            have hcl_true : cl.eval a = true := List.all_eq_true.mp hall_cl cl hcl_p
            obtain ⟨lt, hlt, hlte⟩ := (Clause.eval_eq_true_iff cl a).mp hcl_true
            have hltf := hall_f lt hlt
            have ha_eq := haρ lt.var (!lt.sign) hltf
            dsimp only [Lit.eval] at hlte
            rw [ha_eq] at hlte
            cases lt.sign <;> simp at hlte
      downward_closed := by
        rintro ρ' ρ ⟨hcard, a, haρ, haCl⟩ hsub
        have hdom_sub : domAct ρ' ⊆ domAct ρ := by
          intro v hv
          obtain ⟨hvC, hs⟩ := Finset.mem_filter.mp hv
          cases hrv : ρ' v with
          | none => simp [hrv] at hs
          | some b => exact Finset.mem_filter.mpr ⟨hvC, by rw [hsub v b hrv]; rfl⟩
        have hdom_le : 2 * cDen * (domAct ρ).card ≤ cNum * r :=
          le_trans (Nat.mul_le_mul_left _ (le_trans (hdom_card ρ) hcard)) hw
        have hCl_sub := BipGraph.gt24_lemma11_3 hc hW hdom_le hdom_sub
        exact ⟨le_trans (assignCard_mono_of_subAssign hsub) hcard, a,
          fun v b hv => haρ v b (hsub v b hv), fun i hi => haCl i (hCl_sub hi)⟩
      forth := by
        rintro ρ x ⟨hcard, a, haρ, haCl⟩ hlt
        cases hrx : ρ x with
        | some b =>
            refine ⟨b, ?_⟩
            rw [assignSet_eq_self_of_some hrx]
            exact ⟨hcard, a, haρ, haCl⟩
        | none =>
            let S := domAct ρ
            let S' := if x ∈ L.activeCols then insert x S else S
            have hS'_card : S'.card ≤ w + 1 := by
              have hS_le : S.card ≤ assignCard ρ := hdom_card ρ
              dsimp only [S']; split_ifs
              · have := Finset.card_insert_le x S; omega
              · omega
            have hS'_le : 2 * cDen * S'.card ≤ cNum * r :=
              le_trans (Nat.mul_le_mul_left _ hS'_card) hw
            have hS_le : 2 * cDen * S.card ≤ cNum * r :=
              le_trans (Nat.mul_le_mul_left _ (le_trans (hdom_card ρ) hcard)) hw
            have hCl'_C := L.graph.cl_isContained r S'
            have hCl'_2 := BipGraph.contained_two_mul_card_le hc hW hS'_le hCl'_C
            obtain ⟨a', ha'S, ha'Cl'⟩ := gt24_lemma17_local_sat hc hW
              (Finset.filter_subset _ _) hS_le a ⟨a, fun _ _ => rfl, haCl⟩ hCl'_C.1 hCl'_2
            let ρ' := assignSet ρ x (a' x)
            have hdom_eq : domAct ρ' = S' := by
              ext v
              simp only [domAct, S', S, ρ', Finset.mem_filter]
              by_cases hvx : v = x
              · subst hvx
                by_cases hvC : v ∈ L.activeCols
                · simp [hvC, assignSet_self]
                · simp [hvC]
              · by_cases hxC : x ∈ L.activeCols <;>
                  simp [hxC, hvx, assignSet_ne ρ hvx]
            refine ⟨a' x, le_trans (assignCard_assignSet_le ρ x (a' x)) hlt, ?_⟩
            refine ⟨fun v => if (ρ v).isSome then a v else a' v, ?_, ?_⟩
            · intro v b hv
              by_cases hvx : v = x
              · subst hvx
                rw [assignSet_self] at hv; cases hv
                simp [hrx]
              · rw [assignSet_ne ρ hvx] at hv
                simp [hv, haρ v b hv]
            · rw [hdom_eq]
              intro i hi
              have hcongr : finsetXor (L.rowSupp i) (fun v => if (ρ v).isSome then a v else a' v) =
                  finsetXor (L.rowSupp i) a' := by
                refine finsetXor_congr fun v hv => ?_
                have hvC : v ∈ L.activeCols := (Finset.mem_filter.mp hv).1
                by_cases hvs : (ρ v).isSome = true
                · simp only [hvs, ↓reduceIte]
                  exact (ha'S v (Finset.mem_filter.mpr ⟨hvC, hvs⟩)).symm
                · simp [hvs]
              have hsat' := ha'Cl' i hi
              dsimp only [F2LinSys.evalRow] at hsat' ⊢
              rw [hcongr]; exact hsat' }
  exact ⟨⟨H⟩, fun hnarrow => kConsistencyFamily_blocks_narrow_refutation H hnarrow⟩

/-! ## Section 3: Semantic Derivations & `Lemma 2` (Atserias–Dalmau Width Transfer) -/

/-- A semantic proof line: a Boolean function `eval : Assignment n → Bool` together with an
explicit finite support `vars : Finset (Fin n)` it depends on (`w(S) ≤ vars.card`). -/
structure SemLine (n : Nat) where
  eval : Assignment n → Bool
  vars : Finset (Fin n)
  dep : ∀ a b : Assignment n, (∀ v ∈ vars, a v = b v) → eval a = eval b

/-- Constant-true semantic line (support `∅`). -/
def semTrue (n : Nat) : SemLine n where
  eval := fun _ => true
  vars := ∅
  dep := fun _ _ _ => rfl

/-- Constant-false semantic line (support `∅`). -/
def semFalse (n : Nat) : SemLine n where
  eval := fun _ => false
  vars := ∅
  dep := fun _ _ _ => rfl

/-- Semantic line associated with a CNF clause `cl : Clause n`. -/
def clauseSemLine {n : Nat} (cl : Clause n) : SemLine n where
  eval := fun a => cl.eval a
  vars := (clauseVars cl).toFinset
  dep := fun a b hab => by
    suffices h : ∀ (c : Clause n), (∀ lt ∈ c, a lt.var = b lt.var) → c.eval a = c.eval b by
      refine h cl fun lt hlt => hab lt.var (List.mem_toFinset.mpr (var_mem_clauseVars_of_mem hlt))
    intro c
    induction c with
    | nil => intro _; rfl
    | cons l ls ih =>
        intro h
        simp only [Clause.eval_cons, Lit.eval, h l List.mem_cons_self,
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- A single step in a `pMax`-premise, width-`≤ w` semantic derivation from axiom set `Ax`. -/
structure SemStep (n pMax w : Nat) (Ax : SemLine n → Prop) (prev : List (SemLine n)) where
  line : SemLine n
  width_le : line.vars.card ≤ w
  just : Ax line ∨
    ∃ (idxs : List Nat), idxs.length ≤ pMax ∧
      (∀ idx ∈ idxs, idx < prev.length) ∧
      ∀ a : Assignment n,
        (∀ idx ∈ idxs, (prev[idx]?.getD (semTrue n)).eval a = true) →
        line.eval a = true

/-- A `pMax`-premise, width-`≤ w` semantic derivation of `goal` from axioms `Ax`. -/
structure SemDeriv (n pMax w : Nat) (Ax : SemLine n → Prop) (goal : SemLine n) where
  lines : List (SemLine n)
  width_le : ∀ l ∈ lines, l.vars.card ≤ w
  valid : ∀ (k : Nat) (hk : k < lines.length),
    Ax (lines[k]'hk) ∨
    ∃ (idxs : List Nat), idxs.length ≤ pMax ∧
      (∀ idx ∈ idxs, idx < k) ∧
      ∀ a : Assignment n,
        (∀ idx ∈ idxs, (lines[idx]?.getD (semTrue n)).eval a = true) →
        (lines[k]'hk).eval a = true
  nonempty : lines ≠ []
  last_eq : lines.getLast nonempty = goal

private theorem extend_kConsistency_to_set {n m : Nat} {F : CNF n}
    (H : KConsistencyFamily F m) :
    ∀ (vs : List (Fin n)) (ρ : PartialAssign n),
      H.mem ρ → assignCard ρ + vs.length ≤ m →
      ∃ ρ' : PartialAssign n, H.mem ρ' ∧ SubAssign ρ ρ' ∧
        (∀ v ∈ vs, (ρ' v).isSome = true) ∧
        assignCard ρ' ≤ assignCard ρ + vs.length
  | [], ρ, hρ, _ =>
      ⟨ρ, hρ, SubAssign.refl ρ, fun _ h => False.elim (List.not_mem_nil h), Nat.le_refl _⟩
  | v :: vs, ρ, hρ, hle => by
      by_cases hv : (ρ v).isSome = true
      · obtain ⟨ρ', hρ', hsub, hall, hcard⟩ :=
          extend_kConsistency_to_set H vs ρ hρ (by simp at hle; omega)
        refine ⟨ρ', hρ', hsub, fun u hu => ?_, by simp; omega⟩
        rcases List.mem_cons.mp hu with rfl | hrest
        · cases hrv : ρ u with
          | none => simp [hrv] at hv
          | some b => rw [hsub u b hrv]; rfl
        · exact hall u hrest
      · have hlt : assignCard ρ + 1 ≤ m := by simp at hle; omega
        obtain ⟨b, hb⟩ := H.forth v hρ hlt
        have hsub1 : SubAssign ρ (assignSet ρ v b) := by
          cases hrv : ρ v with
          | none => exact subAssign_assignSet_of_none hrv b
          | some b' => simp [hrv] at hv
        have hcard1 : assignCard (assignSet ρ v b) ≤ assignCard ρ + 1 :=
          assignCard_assignSet_le ρ v b
        obtain ⟨ρ', hρ', hsub2, hall, hcard2⟩ :=
          extend_kConsistency_to_set H vs (assignSet ρ v b) hb (by simp at hle; omega)
        refine ⟨ρ', hρ', SubAssign.trans hsub1 hsub2, fun u hu => ?_, by simp; omega⟩
        rcases List.mem_cons.mp hu with rfl | hrest
        · rw [hsub2 u b (assignSet_self ρ u b)]; rfl
        · exact hall u hrest

/-- **`Lemma 2` (`gt24_lemma2_sem_refutation_to_narrow_res`, GT '24 Sec. 2.1):**
If a CNF `F` admits a `pMax`-premise semantic refutation of width `≤ w` (so each rule involves at
most `c = pMax + 1` subsets), then `F` admits a narrow Resolution refutation of width at most
`(pMax + 1) * w`. -/
theorem gt24_lemma2_sem_refutation_to_narrow_res {n pMax w : Nat} {F : CNF n}
    (π : SemDeriv n pMax w (fun L => ∃ cl ∈ F, L = clauseSemLine cl) (semFalse n)) :
    HasNarrowWidthRefutation F ((pMax + 1) * w) := by
  by_contra hno
  let H : KConsistencyFamily F ((pMax + 1) * w + 1) := completenessKConsistencyFamily F hno
  have hinv : ∀ (k : Nat) (hk : k < π.lines.length) (ρ : PartialAssign n),
      H.mem ρ → (∀ v ∈ (π.lines[k]'hk).vars, (ρ v).isSome = true) →
      (π.lines[k]'hk).eval (fun v => (ρ v).getD false) = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk ρ hρ hdom
        let L := π.lines[k]'hk
        rcases π.valid k hk with ⟨cl, hclF, hLeq⟩ | ⟨idxs, hilen, hilt, himp⟩
        · have hlc := (locallyConsistent_iff F ρ).mp (H.locally_consistent hρ) cl hclF
          cases hev : cl.eval (fun v => (ρ v).getD false) with
          | true =>
              change (π.lines[k]'hk).eval (fun v => (ρ v).getD false) = true
              rw [hLeq]; exact hev
          | false =>
              exfalso
              have hf : cl.falsifiedBy ρ = true := by
                rw [Clause.falsifiedBy_iff]
                intro lt hlt
                have hvar : lt.var ∈ L.vars := by
                  dsimp only [L]
                  rw [hLeq]; exact List.mem_toFinset.mpr (var_mem_clauseVars_of_mem hlt)
                have hsome := hdom lt.var hvar
                cases hrv : ρ lt.var with
                | none => simp [hrv] at hsome
                | some b =>
                    have hlte : lt.eval (fun v => (ρ v).getD false) = false := by
                      cases h : lt.eval (fun v => (ρ v).getD false) with
                      | false => rfl
                      | true =>
                          have ht := (Clause.eval_eq_true_iff cl _).mpr ⟨lt, hlt, h⟩
                          rw [hev] at ht; cases ht
                    dsimp only [Lit.eval] at hlte
                    rw [hrv] at hlte
                    cases b <;> cases hls : lt.sign <;> simp_all
              rw [hlc] at hf; cases hf
        · -- Restrict `ρ` to `L.vars` (size `≤ w`), then extend to `⋃_{j ∈ idxs} L_j.vars` (total `≤ (pMax + 1) * w`).
          let ρ₀ := assignRestrict ρ L.vars.toList
          have hsub0 : SubAssign ρ₀ ρ := assignRestrict_subAssign ρ L.vars.toList
          have hρ₀ : H.mem ρ₀ := H.downward_closed hρ hsub0
          have hcard0 : assignCard ρ₀ ≤ w := by
            have h1 := assignCard_assignRestrict_le ρ L.vars.toList
            have h2 : L.vars.toList.length = L.vars.card := Finset.length_toList L.vars
            have h3 : L.vars.card ≤ w := π.width_le L (List.getElem_mem hk)
            dsimp only [ρ₀]; omega
          let U : Finset (Fin n) :=
            idxs.foldl (fun acc idx => acc ∪ (π.lines[idx]?.getD (semTrue n)).vars) ∅
          have hU_card : U.card ≤ pMax * w := by
            have hgo : ∀ (js : List Nat) (acc : Finset (Fin n)),
                (∀ j ∈ js, j < k) →
                (js.foldl (fun a idx => a ∪ (π.lines[idx]?.getD (semTrue n)).vars) acc).card ≤
                  acc.card + js.length * w := by
              intro js
              induction js with
              | nil => intro acc _; simp
              | cons j js' ihj =>
                  intro acc hjs
                  have hjlt : j < π.lines.length := Nat.lt_trans (hjs j List.mem_cons_self) hk
                  have h1 := ihj (acc ∪ (π.lines[j]?.getD (semTrue n)).vars)
                    (fun x hx => hjs x (List.mem_cons_of_mem _ hx))
                  have h2 := Finset.card_union_le acc (π.lines[j]?.getD (semTrue n)).vars
                  have h3 : (π.lines[j]?.getD (semTrue n)).vars.card ≤ w := by
                    rw [List.getElem?_eq_getElem hjlt]
                    exact π.width_le _ (List.getElem_mem hjlt)
                  simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
            have := hgo idxs ∅ hilt
            simp only [Finset.card_empty, Nat.zero_add] at this
            exact le_trans this (Nat.mul_le_mul_right w hilen)
          have hU_mem : ∀ idx ∈ idxs, (π.lines[idx]?.getD (semTrue n)).vars ⊆ U := by
            have hgo : ∀ (js : List Nat) (acc : Finset (Fin n)),
                (∀ x ∈ acc, x ∈ js.foldl (fun a i => a ∪ (π.lines[i]?.getD (semTrue n)).vars) acc) ∧
                (∀ idx ∈ js, (π.lines[idx]?.getD (semTrue n)).vars ⊆
                  js.foldl (fun a i => a ∪ (π.lines[i]?.getD (semTrue n)).vars) acc) := by
              intro js
              induction js with
              | nil => intro acc; exact ⟨fun _ h => h, fun _ h => by cases h⟩
              | cons j js' ihj =>
                  intro acc
                  simp only [List.foldl_cons]
                  refine ⟨fun x hx => (ihj _).1 x (Finset.mem_union_left _ hx), fun idx hidx => ?_⟩
                  rcases List.mem_cons.mp hidx with rfl | hr
                  · intro x hx; exact (ihj _).1 x (Finset.mem_union_right _ hx)
                  · exact (ihj _).2 idx hr
            exact (hgo idxs ∅).2
          have htot : assignCard ρ₀ + U.toList.length ≤ (pMax + 1) * w + 1 := by
            rw [Finset.length_toList, Nat.add_mul, Nat.one_mul]; omega
          obtain ⟨ρ₁, hρ₁, hsub01, hdomU, _⟩ := extend_kConsistency_to_set H U.toList ρ₀ hρ₀ htot
          have hprems : ∀ idx ∈ idxs,
              (π.lines[idx]?.getD (semTrue n)).eval (fun v => (ρ₁ v).getD false) = true := by
            intro idx hidx
            have hidxk : idx < k := hilt idx hidx
            have hidxlt : idx < π.lines.length := Nat.lt_trans hidxk hk
            rw [List.getElem?_eq_getElem hidxlt]
            refine ih idx hidxk hidxlt ρ₁ hρ₁ fun v hv => ?_
            have hvU : v ∈ U := hU_mem idx hidx (by rwa [List.getElem?_eq_getElem hidxlt])
            exact hdomU v (Finset.mem_toList.mpr hvU)
          have hL1 : L.eval (fun v => (ρ₁ v).getD false) = true := himp _ hprems
          have hagree : ∀ v ∈ L.vars, (ρ₁ v).getD false = (ρ v).getD false := by
            intro v hv
            have hsome := hdom v hv
            cases hrv : ρ v with
            | none => simp [hrv] at hsome
            | some b =>
                have hρ₀v : ρ₀ v = some b := by
                  dsimp only [ρ₀]
                  rw [assignRestrict_of_mem ρ (Finset.mem_toList.mpr hv), hrv]
                rw [hsub01 v b hρ₀v]
          rw [L.dep (fun v => (ρ v).getD false) (fun v => (ρ₁ v).getD false)
            (fun v hv => (hagree v hv).symm)]
          exact hL1
  have hlen_pos : 0 < π.lines.length := List.length_pos_of_ne_nil π.nonempty
  let lastIdx := π.lines.length - 1
  have hlast_lt : lastIdx < π.lines.length := by omega
  have hlast_eq : π.lines[lastIdx]'hlast_lt = semFalse n := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_eq
  have hzero : H.mem (emptyAssign n) :=
    H.downward_closed H.witness_mem (emptyAssign_subAssign H.witness)
  have hcontra := hinv lastIdx hlast_lt (emptyAssign n) hzero (by rw [hlast_eq]; simp [semFalse])
  rw [hlast_eq] at hcontra
  cases hcontra

/-! ## Section 4: Random `3`-CNF to `3`-XOR Bridge (`[P2-GT24-DEDUP-3XOR]` & `[GT24-E5]`) -/

/-- Check whether a `3`-clause `c : KClause n 3` is tautological (contains both `v` and `¬v`). -/
def isTautKClause {n : Nat} (c : KClause n 3) : Bool :=
  (List.finRange 3).any fun r₁ =>
    (List.finRange 3).any fun r₂ =>
      decide ((c r₁).var = (c r₂).var) && decide ((c r₁).sign ≠ (c r₂).sign)

/-- Canonical polarity of variable `v` in a `3`-clause `c`: returns the sign of the first literal
in `c` with variable `v` (unique whenever `isTautKClause c = false`). -/
def kClauseVarSign {n : Nat} (c : KClause n 3) (v : Fin n) : Bool :=
  if (c 0).var = v then (c 0).sign
  else if (c 1).var = v then (c 1).sign
  else (c 2).sign

/-- Canonical `𝔽₂` linear system associated with a `3`-CNF `F : KCNF n 3 m`
(`[P2-GT24-DEDUP-3XOR]` & `[GT24-E5]`):
- Matrix `A` is verbatim `kcnfMatrix F` (support of row `i` is `kcnfRowVars F i` of size `1, 2, 3`).
- For non-tautological clause `F i`, sets `b i := !(⨁_{v ∈ kcnfRowVars F i} !(kClauseVarSign (F i) v))`,
  so the unique falsifying assignment on `kcnfRowVars F i` fails the parity equation.
- For tautological clauses (satisfied by every assignment), sets `b i := false`. -/
def kcnfToF2LinSys {n m : Nat} (F : KCNF n 3 m) : F2LinSys m n where
  A := kcnfMatrix F
  b := fun i =>
    if isTautKClause (F i) then false
    else !(finsetXor (kcnfRowVars F i) fun v => !(kClauseVarSign (F i) v))
  activeRows := Finset.univ
  activeCols := Finset.univ

/-- Active row support of `kcnfToF2LinSys F` equals `kcnfRowVars F i`. -/
theorem kcnfToF2LinSys_rowSupp {n m : Nat} (F : KCNF n 3 m) (i : Fin m) :
    (kcnfToF2LinSys F).rowSupp i = kcnfRowVars F i := by
  ext v
  simp only [F2LinSys.rowSupp, kcnfToF2LinSys, kcnfMatrix, kcnfRowVars, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image]

/-- **`[P2-GT24-DEDUP-3XOR]` Soundness:** every solution of `kcnfToF2LinSys F` satisfies `F.toCNF`,
uniformly across all clause support sizes `|kcnfRowVars F i| ∈ {1, 2, 3}` and tautologies! -/
theorem kcnfToF2LinSys_entails_kcnf {n m : Nat} (F : KCNF n 3 m) (a : Assignment n)
    (hsat : (kcnfToF2LinSys F).satisfiesSub Finset.univ a) : F.toCNF.eval a = true := by
  dsimp only [KCNF.toCNF, CNF.eval]
  rw [List.all_eq_true]
  intro cl hcl
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcl
  by_cases htaut : isTautKClause (F i) = true
  · dsimp only [isTautKClause] at htaut
    obtain ⟨r₁, _, hr1⟩ := List.any_eq_true.mp htaut
    obtain ⟨r₂, _, hr2⟩ := List.any_eq_true.mp hr1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr2
    rw [kClause_eval_iff]
    by_cases h1 : (F i r₁).eval a = true
    · exact ⟨r₁, h1⟩
    · refine ⟨r₂, ?_⟩
      dsimp only [Lit.eval] at h1 ⊢
      rw [← hr2.1]
      cases hsign1 : (F i r₁).sign <;> cases hsign2 : (F i r₂).sign <;>
        cases ha : a (F i r₁).var <;> simp_all
  · have hnt : isTautKClause (F i) = false := Bool.eq_false_iff.mpr htaut
    have huniq : ∀ r : Fin 3, (F i r).sign = kClauseVarSign (F i) (F i r).var := by
      intro r
      have hne_pair : ∀ r₁ r₂ : Fin 3, (F i r₁).var = (F i r₂).var →
          (F i r₁).sign = (F i r₂).sign := by
        intro r₁ r₂ hvar
        by_contra hns
        have htrue : isTautKClause (F i) = true := by
          dsimp only [isTautKClause]
          rw [List.any_eq_true]
          refine ⟨r₁, List.mem_finRange r₁, List.any_eq_true.mpr ⟨r₂, List.mem_finRange r₂, ?_⟩⟩
          simp [hvar, hns]
        rw [hnt] at htrue; cases htrue
      dsimp only [kClauseVarSign]
      split_ifs with h0 h1
      · exact hne_pair r 0 h0.symm
      · exact hne_pair r 1 h1.symm
      · have hr2 : r = 2 := by
          fin_cases r
          · exact False.elim (h0 rfl)
          · exact False.elim (h1 rfl)
          · rfl
        rw [hr2]
    by_contra hfalse
    have hcf : (F i).toClause.eval a = false := Bool.eq_false_iff.mpr hfalse
    have hall_f : ∀ r : Fin 3, a (F i r).var = !(kClauseVarSign (F i) (F i r).var) := by
      intro r
      have hrf : (F i r).eval a = false := by
        cases h : (F i r).eval a with
        | false => rfl
        | true =>
            have ht := (kClause_eval_iff (F i) a).mpr ⟨r, h⟩
            rw [hcf] at ht; cases ht
      rw [← huniq r]
      dsimp only [Lit.eval] at hrf
      cases h1 : a (F i r).var <;> cases h2 : (F i r).sign <;> simp_all
    have hrow := of_decide_eq_true (hsat i (Finset.mem_univ i))
    rw [kcnfToF2LinSys_rowSupp] at hrow
    have hcongr : finsetXor (kcnfRowVars F i) a =
        finsetXor (kcnfRowVars F i) (fun v => !(kClauseVarSign (F i) v)) := by
      refine finsetXor_congr fun v hv => ?_
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
      exact hall_f r
    dsimp only [kcnfToF2LinSys] at hrow
    simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hrow
    rw [hcongr] at hrow
    have hcontra : ∀ b : Bool, b = !b → False := by decide
    exact hcontra _ hrow

/-- If `F.toCNF` is unsatisfiable, then `kcnfToF2LinSys F` is unsatisfiable. -/
theorem kcnfToF2LinSys_unsat {n m : Nat} {F : KCNF n 3 m} (hu : F.toCNF.Unsatisfiable) :
    (kcnfToF2LinSys F).Unsatisfiable := fun a hsat => by
  have ht := kcnfToF2LinSys_entails_kcnf F a hsat
  have hf := hu a
  rw [ht] at hf; cases hf

/-- Bridge from `RandomKCNFExpansionConcentrationCore.IsFracBoundaryExpander (kcnfMatrix F)`
to `(kcnfToF2LinSys F).graph.IsBoundaryExpander r 3 cNum cDen`. -/
theorem kcnfToF2LinSys_boundaryExpander {n m r cNum cDen : Nat} {F : KCNF n 3 m}
    (hexp : IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen) :
    (kcnfToF2LinSys F).graph.IsBoundaryExpander r 3 cNum cDen := by
  refine ⟨fun i _ => ?_, fun I _ hIcard => ?_⟩
  · have hsub : ((kcnfToF2LinSys F).graph.right.filter fun v => kcnfMatrix F i v = true) =
        kcnfRowVars F i := kcnfToF2LinSys_rowSupp F i
    change ((kcnfToF2LinSys F).graph.right.filter fun v => kcnfMatrix F i v = true).card ≤ 3
    rw [hsub]
    calc (kcnfRowVars F i).card
        ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  · let Ilist := I.toList
    have hnd : Ilist.Nodup := Finset.nodup_toList I
    have hlen : Ilist.length = I.card := Finset.length_toList I
    have hbd := hexp Ilist hnd (by omega)
    have hbdy_eq : (uniqueNeighbors (kcnfMatrix F) Ilist).length =
        ((kcnfToF2LinSys F).graph.bdy I).card := by
      have hnd_u := uniqueNeighbors_nodup (kcnfMatrix F) Ilist
      rw [← List.toFinset_card_of_nodup hnd_u]
      congr 1
      ext v
      simp only [List.mem_toFinset, uniqueNeighbors, colDegIn, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq, BipGraph.bdy, F2LinSys.graph, kcnfToF2LinSys, Finset.mem_filter,
        Finset.mem_univ]
      have hfilt_nd : (Ilist.filter fun i => kcnfMatrix F i v).Nodup := hnd.filter _
      have hcard_eq : (Ilist.filter fun i => kcnfMatrix F i v).length =
          (I.filter fun i => kcnfMatrix F i v = true).card := by
        rw [← List.toFinset_card_of_nodup hfilt_nd]
        congr 1; ext i; simp [Ilist]
      simp only [decide_eq_true_eq, hcard_eq]
      exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩,
        fun h => (Finset.mem_filter.mp h).2⟩
    rw [hlen, hbdy_eq] at hbd
    exact hbd

/-- **Random `3`-CNF High-Probability Bridge (`goodRandom3CNF_to_boundaryExpander_unsat_f2LinSys`):**
For every `Δ ≥ 6` and `n ≥ 1`, at least a `1 - goodRandomKCNFBadConst 3 Δ / n` fraction of all
`KCNF n 3 (Δ * n)` formulas lie in `goodRandomKCNFs n 3 Δ`, and for every `F ∈ goodRandomKCNFs n 3 Δ`,
`kcnfToF2LinSys F` is simultaneously unsatisfiable and an `(expLinRadius 3 Δ n, 3, 6, 8)`-boundary
expander (`c = 3 / 4`). -/
theorem goodRandom3CNF_to_boundaryExpander_unsat_f2LinSys {n Δ : Nat} (hn : 1 ≤ n)
    (hΔ : (2 : ℝ) ^ 3 * Real.log 2 ≤ (Δ : ℝ)) :
    (∀ F ∈ goodRandomKCNFs n 3 Δ,
      (kcnfToF2LinSys F).Unsatisfiable ∧
      (kcnfToF2LinSys F).graph.IsBoundaryExpander (expLinRadius 3 Δ n) 3 6 8) ∧
    (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
      goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) := by
  have hwhp := goodRandomKCNF_simultaneous_whp (n := n) (k := 3) (Δ := Δ) hn (by omega) hΔ
  refine ⟨fun F hF => ?_, hwhp.2.2⟩
  have ⟨hu, hexp⟩ := hwhp.1 F hF
  exact ⟨kcnfToF2LinSys_unsat hu, kcnfToF2LinSys_boundaryExpander hexp⟩

/-- Verified concrete witnesses for `[GT24-E5]` `L646` (all `64` `(assignment, 3-clause)` pairs
under `x^1 = x, x^0 = ¬x`) and `[P2-GT24-DEDUP-3XOR]` (repeated-variable clauses with support
size `1, 2, 3` and tautological clauses). -/
theorem gt24_dedup_3xor_and_l646_witnesses :
    (∀ (d1 d2 d3 x1 x2 x3 : Bool),
      (xor (xor x1 x2) x3 = xor (xor d1 d2) d3) →
      ((x1 == d1) || (x2 == d2) || (x3 == d3)) = true) ∧
    (∀ (F : KCNF 3 3 1) (a : Assignment 3),
      (kcnfToF2LinSys F).evalRow 0 a = true → F.toCNF.eval a = true) := by
  refine ⟨by decide, fun F a h => ?_⟩
  exact kcnfToF2LinSys_entails_kcnf F a (fun i _ => by fin_cases i; exact h)

end PNP.GT24WeakExpanderClosureCore
