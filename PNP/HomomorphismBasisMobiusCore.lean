/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Val79CountingReductionCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partition-Lattice Möbius Inversion, Lovász Invertibility, and CDM '17 Homomorphism Basis

This module formalizes the algebraic homomorphism-basis foundation for subgraph counting due to
László Lovász (*Acta Math. Acad. Sci. Hungar.* 18:321–328, 1967, `doi:10.1007/BF02280291`),
Radu Curticapean, Holger Dell, and Dániel Marx (*49th ACM STOC '17*, pp. 210–223,
`doi:10.1145/3055399.3055502`, `arXiv:1705.01595`), and Holger Dell, Marc Roth, and Philip
Wellnitz (*46th ICALP '19*, LIPIcs 132:Art. 113, `doi:10.4230/LIPIcs.ICALP.2019.113`,
`arXiv:1902.04960`), anchored directly to `PNP.Val79CountingReductionCore`:

1. **Graph Homomorphisms, Automorphisms, Subgraph Copies, & Graph Products (`Section 1`):**
   - Defines `GraphObj`, `IsHom`, `IsInjHom`, `IsAut`, `IsGraphIso`, `homCount`, `injCount`,
     `autCount`, and canonical subgraph-copy count `subCount`.
   - Proves the exact orbit-stabilizer identity `injCount_eq_autCount_mul_subCount`:
     `inj(H, G) = |Aut(H)| · sub(H, G)`.
   - Defines the direct (tensor) graph product `tensorGraph` and positive tensor powers `tensorPow`,
     proving exact multiplicativity `homCount_tensorGraph` and `homCount_tensorPow`.

2. **Canonical Partition Lattice `Π(Fin k)` & Exact Möbius Inversion over `ℤ` (`Section 2`):**
   - Represents `SetPartition k` canonically via minimum-element block representatives with a
     Bell-number-sized computable enumeration `allPartitionsList k` (`B_4 = 15`, `B_6 = 203`).
   - Defines the closed-form Möbius function `mobiusPart θ = ∏_B (-1)^{|B|-1} (|B|-1)!`, proves the
     exact falling-factorial peeling recursion `sum_mobiusPart_le`
     (`∑_{θ ≤ σ} μ(⊥, θ) = δ_{σ, ⊥}`) by induction on `k`, defines quotient graphs `quotientGraph`
     and `quotHomCount` (mapping non-independent/self-loop quotients to `0`), and proves exact
     integer Möbius inversion:
     `|Aut(H)| · sub(H, G) = ∑_{θ ∈ Π(V(H))} μ(⊥, θ) · hom(H/θ, G)`.

3. **Lovász '67 Linear Independence, `det(L) = 384 ≠ 0` Witness, & CDM '17 Complexity Monotonicity
   (`Section 3`):**
   - Proves vertex-surjective homomorphism inclusion-exclusion (`vsurjCount_eq_sum_induced`) and
     the general Lovász '67 linear independence theorem (`lovasz_hom_linear_independence`) for any
     finite pairwise non-isomorphic graph family `H_0, ..., H_{m-1}`.
   - Proves existence of a finite invertible Lovász witness matrix `L_{j,i} = hom(H_i, W_j)` with
     `det(L) ≠ 0` (`lovasz_exists_nonsingular_witness_family`), Vandermonde tensor-power
     interpolation (`cdm17_vandermonde_tensor_power_interpolation`), and the full **CDM '17
     Complexity Monotonicity Theorem** as an explicit `Val79CountingReductionCore.CountTuringRed`
     (`cdm17_complexity_monotonicity_countTuringRed`) reducing `#Hom(H_i, ·)` to any motif sum
     `∑_j α_j hom(H_j, ·)` with `α_i ≠ 0` via `m` tensor-product queries `G × W_j`.
   - Provides the choice-free `decide` witness **`det(L) = 384 ≠ 0`** on the 5-graph basis
     `{K_2, P_3, K_3, P_4, C_4}` (`lovasz5Matrix_det_eq_384`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HomomorphismBasisMobiusCore

open scoped BigOperators
open Finset
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.Val79CountingReductionCore
  (CountProblem CountTuringRed vandermonde_matrix_coeff_unique)

/-! ## Section 1: Graph Homomorphisms, Automorphisms, Subgraph Copies, & Products -/

/-- Bundled finite simple graph object `(n, G)`. -/
abbrev GraphObj : Type := Σ k : ℕ, SimpleGraphSpec k

/-- Vertex-count size measure on `GraphObj`. -/
def graphObjSize (G : GraphObj) : ℕ := G.1

/-- `f : Fin a → Fin b` is a graph homomorphism `H → G` when it preserves adjacency. -/
def IsHom {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) (f : Fin a → Fin b) : Prop :=
  ∀ u v : Fin a, H.adj u v = true → G.adj (f u) (f v) = true

/-- Decidability of `IsHom`. -/
instance instDecidableIsHom {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b)
    (f : Fin a → Fin b) : Decidable (IsHom H G f) := by
  unfold IsHom; infer_instance

/-- `f : Fin a → Fin b` is an injective graph homomorphism `H ↪ G`. -/
def IsInjHom {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) (f : Fin a → Fin b) : Prop :=
  IsHom H G f ∧ Function.Injective f

/-- Decidability of `IsInjHom`. -/
instance instDecidableIsInjHom {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b)
    (f : Fin a → Fin b) : Decidable (IsInjHom H G f) := by
  unfold IsInjHom Function.Injective; infer_instance

/-- `e : Fin a ≃ Fin b` is a graph isomorphism `H₁ ≅ H₂`. -/
def IsGraphIso {a b : ℕ} (H₁ : SimpleGraphSpec a) (H₂ : SimpleGraphSpec b)
    (e : Fin a ≃ Fin b) : Prop :=
  ∀ u v : Fin a, H₁.adj u v = H₂.adj (e u) (e v)

/-- Existence of a graph isomorphism between `H₁` and `H₂`. -/
def GraphIso {a b : ℕ} (H₁ : SimpleGraphSpec a) (H₂ : SimpleGraphSpec b) : Prop :=
  ∃ e : Fin a ≃ Fin b, IsGraphIso H₁ H₂ e

/-- Reflexivity of `GraphIso`. -/
theorem GraphIso.refl {a : ℕ} (H : SimpleGraphSpec a) : GraphIso H H :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

/-- Symmetry of `GraphIso`. -/
theorem GraphIso.symm {a b : ℕ} {H₁ : SimpleGraphSpec a} {H₂ : SimpleGraphSpec b}
    (h : GraphIso H₁ H₂) : GraphIso H₂ H₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun u v => ?_⟩
  have := he (e.symm u) (e.symm v)
  simpa using this.symm

/-- Transitivity of `GraphIso`. -/
theorem GraphIso.trans {a b c : ℕ} {H₁ : SimpleGraphSpec a} {H₂ : SimpleGraphSpec b}
    {H₃ : SimpleGraphSpec c} (h1 : GraphIso H₁ H₂) (h2 : GraphIso H₂ H₃) : GraphIso H₁ H₃ := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  exact ⟨e1.trans e2, fun u v => (he1 u v).trans (he2 (e1 u) (e1 v))⟩

/-- `σ : Equiv.Perm (Fin a)` is an automorphism of `H`. -/
def IsAut {a : ℕ} (H : SimpleGraphSpec a) (σ : Equiv.Perm (Fin a)) : Prop :=
  ∀ u v : Fin a, H.adj (σ u) (σ v) = H.adj u v

/-- Decidability of `IsAut`. -/
instance instDecidableIsAut {a : ℕ} (H : SimpleGraphSpec a) (σ : Equiv.Perm (Fin a)) :
    Decidable (IsAut H σ) := by
  unfold IsAut; infer_instance

/-- Number of graph homomorphisms `hom(H, G)`. -/
def homCount {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) : ℕ :=
  (Finset.univ.filter fun f : Fin a → Fin b => IsHom H G f).card

/-- Number of injective graph homomorphisms `inj(H, G)`. -/
def injCount {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) : ℕ :=
  (Finset.univ.filter fun f : Fin a → Fin b => IsInjHom H G f).card

/-- Number of automorphisms `|Aut(H)|`. -/
def autCount {a : ℕ} (H : SimpleGraphSpec a) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin a) => IsAut H σ).card

/-- Every graph has at least one automorphism (the identity). -/
theorem autCount_pos {a : ℕ} (H : SimpleGraphSpec a) : 0 < autCount H := by
  unfold autCount
  exact Finset.card_pos.mpr ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩

/-- Isomorphic pattern graphs have identical homomorphism counts into any host `G`. -/
theorem homCount_congr_left {a b c : ℕ} {H₁ : SimpleGraphSpec a} {H₂ : SimpleGraphSpec b}
    (h : GraphIso H₁ H₂) (G : SimpleGraphSpec c) : homCount H₁ G = homCount H₂ G := by
  obtain ⟨e, he⟩ := h
  unfold homCount
  refine Finset.card_bij (fun f _ => f ∘ e.symm) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, fun u v huv => ?_⟩
    apply hf.2 (e.symm u) (e.symm v)
    rw [he (e.symm u) (e.symm v)]
    simpa using huv
  · intro f₁ _ f₂ _ hEq
    funext u
    have := congrFun hEq (e u)
    simpa using this
  · intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨g ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩, ?_⟩
    · apply hg.2 (e u) (e v)
      rwa [← he u v]
    · funext u; simp

/-- Isomorphic host graphs receive identical homomorphism counts from any pattern `H`. -/
theorem homCount_congr_right {a b c : ℕ} (H : SimpleGraphSpec a)
    {G₁ : SimpleGraphSpec b} {G₂ : SimpleGraphSpec c} (h : GraphIso G₁ G₂) :
    homCount H G₁ = homCount H G₂ := by
  obtain ⟨e, he⟩ := h
  unfold homCount
  refine Finset.card_bij (fun f _ => e ∘ f) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, fun u v huv => ?_⟩
    simp only [Function.comp_apply]
    rw [← he (f u) (f v)]
    exact hf.2 u v huv
  · intro f₁ _ f₂ _ hEq
    funext u
    exact e.injective (congrFun hEq u)
  · intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨e.symm ∘ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩, ?_⟩
    · simp only [Function.comp_apply]
      have := hg.2 u v huv
      rw [he (e.symm (g u)) (e.symm (g v))]
      simpa using this
    · funext u; simp

/-- Canonical subgraph copy `(V', E')` of `H` in `G` traced out by a map `f : Fin a → Fin b`. -/
def subCopyOf {a b : ℕ} (H : SimpleGraphSpec a) (f : Fin a → Fin b) :
    Finset (Fin b) × Finset (Fin b × Fin b) :=
  (Finset.univ.image f,
   (Finset.univ.filter fun p : Fin a × Fin a => H.adj p.1 p.2 = true).image fun p =>
     (f p.1, f p.2))

/-- Set of distinct copies of `H` as a subgraph of `G`. -/
def subCopies {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
    Finset (Finset (Fin b) × Finset (Fin b × Fin b)) :=
  (Finset.univ.filter fun f : Fin a → Fin b => IsInjHom H G f).image (subCopyOf H)

/-- Number of subgraphs of `G` isomorphic to `H`, denoted `sub(H, G)`. -/
def subCount {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) : ℕ :=
  (subCopies H G).card

private theorem subCopyOf_eq_iff_exists_aut {a b : ℕ} (H : SimpleGraphSpec a)
    {f₁ f₂ : Fin a → Fin b} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    subCopyOf H f₁ = subCopyOf H f₂ ↔
      ∃ σ : Equiv.Perm (Fin a), IsAut H σ ∧ f₂ = f₁ ∘ σ := by
  constructor
  · intro hEq
    have hV : Finset.univ.image f₁ = Finset.univ.image f₂ := congrArg Prod.fst hEq
    have hE := congrArg Prod.snd hEq
    have hrange : ∀ u : Fin a, ∃ v : Fin a, f₁ v = f₂ u := by
      intro u
      have hu : f₂ u ∈ Finset.univ.image f₁ := by
        rw [hV]; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hu
      exact ⟨v, hv⟩
    let σFun : Fin a → Fin a := fun u => Classical.choose (hrange u)
    have hσ_eq : ∀ u : Fin a, f₁ (σFun u) = f₂ u := fun u => Classical.choose_spec (hrange u)
    have hσ_inj : Function.Injective σFun := fun u₁ u₂ h =>
      hf₂ (by rw [← hσ_eq u₁, ← hσ_eq u₂, h])
    let σ : Equiv.Perm (Fin a) := Equiv.ofBijective σFun
      ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, rfl⟩)
    have hcomp : f₂ = f₁ ∘ σ := funext fun u => (hσ_eq u).symm
    refine ⟨σ, fun u v => ?_, hcomp⟩
    apply Bool.eq_iff_iff.mpr
    have hmem1 : (f₁ (σ u), f₁ (σ v)) ∈
        (Finset.univ.filter fun p : Fin a × Fin a => H.adj p.1 p.2 = true).image
          (fun p => (f₁ p.1, f₁ p.2)) ↔ H.adj (σ u) (σ v) = true := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, y⟩, hxy, hx, hy⟩
        rw [← hf₁ hx, ← hf₁ hy]; exact hxy
      · intro h; exact ⟨(σ u, σ v), h, rfl, rfl⟩
    have hmem2 : (f₂ u, f₂ v) ∈
        (Finset.univ.filter fun p : Fin a × Fin a => H.adj p.1 p.2 = true).image
          (fun p => (f₂ p.1, f₂ p.2)) ↔ H.adj u v = true := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, y⟩, hxy, hx, hy⟩
        rw [← hf₂ hx, ← hf₂ hy]; exact hxy
      · intro h; exact ⟨(u, v), h, rfl, rfl⟩
    dsimp only [subCopyOf] at hE
    rw [← hmem1, hE]
    have hpair : (f₁ (σ u), f₁ (σ v)) = (f₂ u, f₂ v) := by
      have h1 : f₁ (σ u) = f₂ u := hσ_eq u
      have h2 : f₁ (σ v) = f₂ v := hσ_eq v
      rw [h1, h2]
    rw [hpair, hmem2]
  · rintro ⟨σ, hσ, rfl⟩
    apply Prod.ext
    · ext y
      simp only [subCopyOf, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨u, hu⟩ => ⟨σ.symm u, by simpa using hu⟩, fun ⟨u, hu⟩ => ⟨σ u, hu⟩⟩
    · ext p
      simp only [subCopyOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply]
      constructor
      · rintro ⟨⟨u, v⟩, huv, hp⟩
        refine ⟨(σ.symm u, σ.symm v), ?_, by simpa using hp⟩
        have h1 := hσ (σ.symm u) (σ.symm v)
        simp only [Equiv.apply_symm_apply] at h1
        rw [← h1]; exact huv
      · rintro ⟨⟨u, v⟩, huv, hp⟩
        exact ⟨(σ u, σ v), by rw [hσ u v]; exact huv, hp⟩

/-- **Exact Orbit-Stabilizer Identity:** `inj(H, G) = |Aut(H)| · sub(H, G)` for all simple graphs
`H` and `G`. -/
theorem injCount_eq_autCount_mul_subCount {a b : ℕ}
    (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
    injCount H G = autCount H * subCount H G := by
  unfold injCount subCount subCopies
  set S := Finset.univ.filter fun f : Fin a → Fin b => IsInjHom H G f
  rw [Finset.card_eq_sum_card_fiberwise (f := subCopyOf H) (t := S.image (subCopyOf H))
    (fun f hf => Finset.mem_image_of_mem _ hf)]
  have hfib : ∀ c ∈ S.image (subCopyOf H),
      (S.filter fun f => subCopyOf H f = c).card = autCount H := by
    intro c hc
    obtain ⟨f₀, hf₀S, rfl⟩ := Finset.mem_image.mp hc
    have hf₀ := (Finset.mem_filter.mp hf₀S).2
    unfold autCount
    symm
    refine Finset.card_bij (fun σ _ => f₀ ∘ σ) ?_ ?_ ?_
    · intro σ hσ
      have hσA := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro u v huv
        apply hf₀.1 (σ u) (σ v)
        rw [hσA u v]; exact huv
      · exact hf₀.2.comp σ.injective
      · exact ((subCopyOf_eq_iff_exists_aut H hf₀.2 (hf₀.2.comp σ.injective)).mpr
          ⟨σ, hσA, rfl⟩).symm
    · intro σ₁ _ σ₂ _ hEq
      exact Equiv.ext fun u => hf₀.2 (congrFun hEq u)
    · intro f hf
      have hfS := (Finset.mem_filter.mp hf).1
      have hfc := (Finset.mem_filter.mp hf).2
      have hfI := (Finset.mem_filter.mp hfS).2
      obtain ⟨σ, hσA, rfl⟩ :=
        (subCopyOf_eq_iff_exists_aut H hf₀.2 hfI.2).mp hfc.symm
      exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσA⟩, rfl⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Direct (categorical / tensor) product `G₁ × G₂` on `n₁ * n₂` vertices:
`(u₁, u₂) ~ (v₁, v₂)` iff `u₁ ~_{G₁} v₁` and `u₂ ~_{G₂} v₂`. -/
def tensorGraph {n₁ n₂ : ℕ} (G₁ : SimpleGraphSpec n₁) (G₂ : SimpleGraphSpec n₂) :
    SimpleGraphSpec (n₁ * n₂) where
  adj u v :=
    if h : 0 < n₂ then
      G₁.adj ⟨u.val / n₂, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (Nat.mul_comm n₁ n₂))⟩
             ⟨v.val / n₂, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm n₁ n₂))⟩ &&
      G₂.adj ⟨u.val % n₂, Nat.mod_lt _ h⟩ ⟨v.val % n₂, Nat.mod_lt _ h⟩
    else false
  symm u v := by
    by_cases h : 0 < n₂
    · simp only [h, ↓reduceDIte]
      rw [G₁.symm, G₂.symm]
    · simp [h]
  irrefl u := by
    by_cases h : 0 < n₂
    · simp [h, G₁.irrefl]
    · simp [h]

/-- **Tensor-Product Multiplicativity (`Lovász '67`):**
`hom(H, G₁ × G₂) = hom(H, G₁) · hom(H, G₂)` for all finite simple graphs `H, G₁, G₂`. -/
theorem homCount_tensorGraph {a n₁ n₂ : ℕ} (H : SimpleGraphSpec a)
    (G₁ : SimpleGraphSpec n₁) (G₂ : SimpleGraphSpec n₂) :
    homCount H (tensorGraph G₁ G₂) = homCount H G₁ * homCount H G₂ := by
  by_cases hn₂ : n₂ = 0
  · subst hn₂
    by_cases ha : a = 0
    · subst ha
      have h1 : ∀ {m : ℕ} (G : SimpleGraphSpec m), homCount H G = 1 := by
        intro m G
        unfold homCount
        have hall : (Finset.univ.filter fun f : Fin 0 → Fin m => IsHom H G f) = Finset.univ := by
          ext f; simp [IsHom]
        rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
      rw [h1, h1, h1, mul_one]
    · have ha_pos : 0 < a := by omega
      have h0 : ∀ (G : SimpleGraphSpec 0), homCount H G = 0 := by
        intro G
        unfold homCount
        have hemp : (Finset.univ.filter fun f : Fin a → Fin 0 => IsHom H G f) = ∅ := by
          ext f; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          exact (f ⟨0, ha_pos⟩).elim0
        rw [hemp, Finset.card_empty]
      have h0' : homCount H (tensorGraph G₁ G₂) = 0 := by
        unfold homCount
        have hemp : (Finset.univ.filter fun f : Fin a → Fin (n₁ * 0) =>
            IsHom H (tensorGraph G₁ G₂) f) = ∅ := by
          ext f; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          have := (f ⟨0, ha_pos⟩).isLt; simp at this
        rw [hemp, Finset.card_empty]
      rw [h0', h0 G₂, mul_zero]
  · have hpos : 0 < n₂ := by omega
    unfold homCount
    rw [← Finset.card_product]
    let pack : (Fin a → Fin n₁) × (Fin a → Fin n₂) → (Fin a → Fin (n₁ * n₂)) :=
      fun p u => ⟨(p.1 u).val * n₂ + (p.2 u).val, by
        have h1 : (p.1 u).val + 1 ≤ n₁ := (p.1 u).isLt
        calc (p.1 u).val * n₂ + (p.2 u).val
            < (p.1 u).val * n₂ + n₂ := Nat.add_lt_add_left (p.2 u).isLt _
          _ = ((p.1 u).val + 1) * n₂ := by rw [Nat.succ_mul]
          _ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ h1⟩
    have hdiv : ∀ (p : (Fin a → Fin n₁) × (Fin a → Fin n₂)) (u : Fin a),
        (pack p u).val / n₂ = (p.1 u).val := fun p u => by
      dsimp only [pack]
      rw [Nat.mul_comm (p.1 u).val n₂, Nat.mul_add_div hpos, Nat.div_eq_of_lt (p.2 u).isLt,
        Nat.add_zero]
    have hmod : ∀ (p : (Fin a → Fin n₁) × (Fin a → Fin n₂)) (u : Fin a),
        (pack p u).val % n₂ = (p.2 u).val := fun p u => by
      dsimp only [pack]
      rw [Nat.mul_comm (p.1 u).val n₂, Nat.mul_add_mod, Nat.mod_eq_of_lt (p.2 u).isLt]
    symm
    refine Finset.card_bij (fun p _ => pack p) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩
      simp only [tensorGraph, hpos, ↓reduceDIte, Bool.and_eq_true]
      have h1 : (⟨(pack p u).val / n₂,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (pack p u).isLt (Nat.mul_comm n₁ n₂))⟩ :
          Fin n₁) = p.1 u :=
        Fin.ext (hdiv p u)
      have h2 : (⟨(pack p v).val / n₂,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (pack p v).isLt (Nat.mul_comm n₁ n₂))⟩ :
          Fin n₁) = p.1 v :=
        Fin.ext (hdiv p v)
      have h3 : (⟨(pack p u).val % n₂, Nat.mod_lt _ hpos⟩ : Fin n₂) = p.2 u := Fin.ext (hmod p u)
      have h4 : (⟨(pack p v).val % n₂, Nat.mod_lt _ hpos⟩ : Fin n₂) = p.2 v := Fin.ext (hmod p v)
      rw [h1, h2, h3, h4]
      exact ⟨hp.1.2 u v huv, hp.2.2 u v huv⟩
    · intro p₁ _ p₂ _ hEq
      ext u
      · exact (hdiv p₁ u).symm.trans ((congrArg (fun f => (f u).val / n₂) hEq).trans (hdiv p₂ u))
      · exact (hmod p₁ u).symm.trans ((congrArg (fun f => (f u).val % n₂) hEq).trans (hmod p₂ u))
    · intro f hf
      rw [Finset.mem_filter] at hf
      let f₁ : Fin a → Fin n₁ := fun u =>
        ⟨(f u).val / n₂,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (f u).isLt (Nat.mul_comm n₁ n₂))⟩
      let f₂ : Fin a → Fin n₂ := fun u => ⟨(f u).val % n₂, Nat.mod_lt _ hpos⟩
      refine ⟨(f₁, f₂), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩
        have := hf.2 u v huv
        simp only [tensorGraph, hpos, ↓reduceDIte, Bool.and_eq_true] at this
        exact this.1
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩
        have := hf.2 u v huv
        simp only [tensorGraph, hpos, ↓reduceDIte, Bool.and_eq_true] at this
        exact this.2
      · funext u
        apply Fin.ext
        dsimp only [pack, f₁, f₂]
        rw [Nat.mul_comm ((f u).val / n₂) n₂]
        exact Nat.div_add_mod (f u).val n₂

/-- Positive `(t + 1)`-th tensor power `G^{×(t + 1)}` as a `GraphObj`. -/
def tensorPowPos (G : GraphObj) : ℕ → GraphObj
  | 0 => G
  | t + 1 => ⟨G.1 * (tensorPowPos G t).1, tensorGraph G.2 (tensorPowPos G t).2⟩

/-- Vertex count of `tensorPowPos G t` is `G.1 ^ (t + 1)`. -/
theorem tensorPowPos_size (G : GraphObj) : ∀ t : ℕ, (tensorPowPos G t).1 = G.1 ^ (t + 1)
  | 0 => by simp [tensorPowPos]
  | t + 1 => by
      dsimp only [tensorPowPos]
      rw [tensorPowPos_size G t]; ring

/-- **Tensor-Power Identity:** `hom(H, G^{×(t + 1)}) = hom(H, G) ^ (t + 1)`. -/
theorem homCount_tensorPowPos {a : ℕ} (H : SimpleGraphSpec a) (G : GraphObj) :
    ∀ t : ℕ, homCount H (tensorPowPos G t).2 = (homCount H G.2) ^ (t + 1)
  | 0 => by simp [tensorPowPos]
  | t + 1 => by
      dsimp only [tensorPowPos]
      rw [homCount_tensorGraph, homCount_tensorPowPos H G t]; ring

/-- Induced subgraph `G[S]` on vertex subset `S : Finset (Fin b)`, indexed canonically by
`Fin S.card` via `S.orderEmbOfFin rfl`. -/
def inducedSubgraph {b : ℕ} (G : SimpleGraphSpec b) (S : Finset (Fin b)) :
    SimpleGraphSpec S.card where
  adj u v := G.adj (S.orderEmbOfFin rfl u) (S.orderEmbOfFin rfl v)
  symm _ _ := G.symm _ _
  irrefl _ := G.irrefl _

/-- Homomorphisms into `inducedSubgraph G S` biject with homomorphisms `H → G` whose image is
contained in `S`. -/
theorem homCount_inducedSubgraph {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b)
    (S : Finset (Fin b)) :
    homCount H (inducedSubgraph G S) =
      (Finset.univ.filter fun f : Fin a → Fin b => IsHom H G f ∧ ∀ u : Fin a, f u ∈ S).card := by
  unfold homCount
  let emb := S.orderEmbOfFin rfl
  refine Finset.card_bij (fun g _ => fun u => emb (g u)) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    exact ⟨Finset.mem_univ _, ⟨fun u v huv => hg.2 u v huv, fun u => S.orderEmbOfFin_mem rfl (g u)⟩⟩
  · intro g₁ _ g₂ _ hEq
    funext u
    exact emb.injective (congrFun hEq u)
  · intro f hf
    rw [Finset.mem_filter] at hf
    have hmem : ∀ u : Fin a, ∃ i : Fin S.card, emb i = f u := fun u => by
      have hfu := hf.2.2 u
      have hrange : Set.range emb = (S : Set (Fin b)) := S.range_orderEmbOfFin rfl
      have hmemS : f u ∈ Set.range emb := hrange.symm ▸ hfu
      exact hmemS
    let g : Fin a → Fin S.card := fun u => Classical.choose (hmem u)
    have hg : ∀ u, emb (g u) = f u := fun u => Classical.choose_spec (hmem u)
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩, funext hg⟩
    dsimp only [inducedSubgraph]
    rw [hg u, hg v]
    exact hf.2.1 u v huv

/-- Number of vertex-surjective homomorphisms `H → G`. -/
def vsurjCount {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) : ℕ :=
  (Finset.univ.filter fun f : Fin a → Fin b => IsHom H G f ∧ Function.Surjective f).card

/-! ## Section 2: Canonical Partition Lattice `Π(Fin k)` & Exact Möbius Inversion over `ℤ` -/

/-- Canonical partition predicate on `Fin k`: `p x` is the minimum element of `x`'s block. -/
def IsCanonPart {k : ℕ} (p : Fin k → Fin k) : Prop :=
  ∀ x : Fin k, p x ≤ x ∧ p (p x) = p x

/-- Decidability of `IsCanonPart`. -/
instance instDecidableIsCanonPart {k : ℕ} (p : Fin k → Fin k) : Decidable (IsCanonPart p) := by
  unfold IsCanonPart; infer_instance

/-- Canonical set partitions `Π(Fin k)` represented by their minimum-element map. -/
@[ext] structure SetPartition (k : ℕ) : Type where
  -- Minimum-element block representative function.
  val : Fin k → Fin k
  -- Canonical partition invariant (`val x ≤ x` and `val (val x) = val x`).
  property : IsCanonPart val

/-- Decidable equality on `SetPartition k`. -/
instance instDecidableEqSetPartition (k : ℕ) : DecidableEq (SetPartition k) := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨fun h => SetPartition.ext h, fun h => congrArg SetPartition.val h⟩

/-- Bottom (discrete) partition `⊥` on `Fin k`: every element is its own singleton block. -/
def botPart (k : ℕ) : SetPartition k :=
  ⟨id, fun x => ⟨le_refl x, rfl⟩⟩

/-- Refinement partial order on `SetPartition k`: `θ₁ ≤ θ₂` iff every block of `θ₁` is contained
in a block of `θ₂` (equivalently `∀ x, θ₂ (θ₁ x) = θ₂ x`). -/
instance instPartialOrderSetPartition (k : ℕ) : PartialOrder (SetPartition k) where
  le θ₁ θ₂ := ∀ x : Fin k, θ₂.1 (θ₁.1 x) = θ₂.1 x
  le_refl θ x := (θ.2 x).2
  le_trans θ₁ θ₂ θ₃ h12 h23 x := by
    rw [← h23 (θ₁.1 x), h12 x, h23 x]
  le_antisymm θ₁ θ₂ h12 h21 := by
    apply SetPartition.ext
    funext x
    have h1 : θ₁.1 x ≤ θ₂.1 x := by
      have := (θ₁.2 (θ₂.1 x)).1
      rwa [h21 x] at this
    have h2 : θ₂.1 x ≤ θ₁.1 x := by
      have := (θ₂.2 (θ₁.1 x)).1
      rwa [h12 x] at this
    exact le_antisymm h1 h2

/-- Decidability of `θ₁ ≤ θ₂` on `SetPartition k`. -/
instance instDecidableLeSetPartition {k : ℕ} (θ₁ θ₂ : SetPartition k) : Decidable (θ₁ ≤ θ₂) :=
  show Decidable (∀ x : Fin k, θ₂.1 (θ₁.1 x) = θ₂.1 x) from inferInstance

/-- Alternative equivalence-relation characterization of `θ₁ ≤ θ₂`. -/
theorem setPartition_le_iff {k : ℕ} (θ₁ θ₂ : SetPartition k) :
    θ₁ ≤ θ₂ ↔ ∀ x y : Fin k, θ₁.1 x = θ₁.1 y → θ₂.1 x = θ₂.1 y := by
  constructor
  · intro h x y hxy
    rw [← h x, ← h y, hxy]
  · intro h x
    exact h (θ₁.1 x) x (θ₁.2 x).2

/-- `botPart k` is the minimum partition. -/
theorem botPart_le {k : ℕ} (θ : SetPartition k) : botPart k ≤ θ :=
  fun _ => rfl

/-- Canonical list of block roots `{r : Fin k | θ.1 r = r}` in ascending order. -/
def rootsList {k : ℕ} (θ : SetPartition k) : List (Fin k) :=
  (List.finRange k).filter fun r => decide (θ.1 r = r)

/-- Membership in `rootsList θ`. -/
@[simp] theorem mem_rootsList {k : ℕ} (θ : SetPartition k) (r : Fin k) :
    r ∈ rootsList θ ↔ θ.1 r = r := by
  simp [rootsList]

/-- `rootsList θ` is duplicate-free. -/
theorem nodup_rootsList {k : ℕ} (θ : SetPartition k) : (rootsList θ).Nodup :=
  (List.nodup_finRange k).filter _

/-- Finset of block roots of `θ`. -/
def rootsFinset {k : ℕ} (θ : SetPartition k) : Finset (Fin k) :=
  Finset.univ.filter fun r : Fin k => θ.1 r = r

/-- Cardinality of the block of `θ` with root `r`. -/
def blockCard {k : ℕ} (θ : SetPartition k) (r : Fin k) : ℕ :=
  (Finset.univ.filter fun x : Fin k => θ.1 x = r).card

/-- Every root `r ∈ rootsFinset θ` has block cardinality at least `1`. -/
theorem blockCard_pos_of_mem_roots {k : ℕ} (θ : SetPartition k) {r : Fin k}
    (hr : r ∈ rootsFinset θ) : 1 ≤ blockCard θ r := by
  have hrr : θ.1 r = r := (Finset.mem_filter.mp hr).2
  exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrr⟩⟩

/-- Sum of block cardinalities across all roots of `θ` equals `k`. -/
theorem sum_blockCard_roots {k : ℕ} (θ : SetPartition k) :
    ∑ r ∈ rootsFinset θ, blockCard θ r = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := rootsFinset θ) (f := θ.1)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (θ.2 x).2⟩)
  simpa [blockCard, Fintype.card_fin] using h.symm

/-- Extend a partition `θ' : SetPartition k` to `SetPartition (k + 1)` placing `Fin.last k` in a
new singleton block. -/
def extendNew {k : ℕ} (θ' : SetPartition k) : SetPartition (k + 1) :=
  ⟨fun x => if h : x.val < k then (θ'.1 ⟨x.val, h⟩).castSucc else Fin.last k, fun x => by
    by_cases h : x.val < k
    · have hlt : (θ'.1 ⟨x.val, h⟩).val < k := (θ'.1 ⟨x.val, h⟩).isLt
      simp only [h, ↓reduceDIte, Fin.val_castSucc, hlt]
      exact ⟨(θ'.2 ⟨x.val, h⟩).1, congrArg Fin.castSucc (θ'.2 ⟨x.val, h⟩).2⟩
    · have hlast : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
      subst hlast
      simp⟩

/-- Extend a partition `θ' : SetPartition k` to `SetPartition (k + 1)` joining `Fin.last k` into
the existing block with root `r` (`θ'.1 r = r`). -/
def extendJoin {k : ℕ} (θ' : SetPartition k) (r : Fin k) (hr : θ'.1 r = r) :
    SetPartition (k + 1) :=
  ⟨fun x => if h : x.val < k then (θ'.1 ⟨x.val, h⟩).castSucc else r.castSucc, fun x => by
    by_cases h : x.val < k
    · have hlt : (θ'.1 ⟨x.val, h⟩).val < k := (θ'.1 ⟨x.val, h⟩).isLt
      simp only [h, ↓reduceDIte, Fin.val_castSucc, hlt]
      exact ⟨(θ'.2 ⟨x.val, h⟩).1, congrArg Fin.castSucc (θ'.2 ⟨x.val, h⟩).2⟩
    · have hlast : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
      subst hlast
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_castSucc, r.isLt]
      exact ⟨le_of_lt r.isLt, congrArg Fin.castSucc hr⟩⟩

/-- Restrict a partition `θ : SetPartition (k + 1)` to `Fin k`. -/
def restrictPart {k : ℕ} (θ : SetPartition (k + 1)) : SetPartition k :=
  ⟨fun x => ⟨(θ.1 x.castSucc).val, lt_of_le_of_lt (θ.2 x.castSucc).1 x.isLt⟩, fun x => by
    constructor
    · exact (θ.2 x.castSucc).1
    · apply Fin.ext
      have hcast : (⟨(θ.1 x.castSucc).val, lt_of_le_of_lt (θ.2 x.castSucc).1 x.isLt⟩ :
          Fin k).castSucc = θ.1 x.castSucc := Fin.ext rfl
      dsimp only
      rw [hcast]
      exact congrArg Fin.val (θ.2 x.castSucc).2⟩

/-- Bell-number-sized computable enumeration `allPartitionsList k` of `SetPartition k`. -/
def allPartitionsList : (k : ℕ) → List (SetPartition k)
  | 0 => [botPart 0]
  | k + 1 =>
      (allPartitionsList k).flatMap fun θ' =>
        extendNew θ' ::
          (rootsList θ').attach.map fun r =>
            extendJoin θ' r.1 ((mem_rootsList θ' r.1).mp r.2)

/-- Every `SetPartition k` appears in `allPartitionsList k`. -/
theorem mem_allPartitionsList : ∀ {k : ℕ} (θ : SetPartition k), θ ∈ allPartitionsList k
  | 0, θ => by
      simp only [allPartitionsList, List.mem_singleton]
      apply SetPartition.ext; funext x; exact x.elim0
  | k + 1, θ => by
      simp only [allPartitionsList, List.mem_flatMap, List.mem_cons, List.mem_map,
        List.mem_attach, true_and, Subtype.exists]
      refine ⟨restrictPart θ, mem_allPartitionsList (restrictPart θ), ?_⟩
      by_cases hlast : θ.1 (Fin.last k) = Fin.last k
      · left
        apply SetPartition.ext; funext x
        by_cases hx : x.val < k
        · simp only [extendNew, hx, ↓reduceDIte, restrictPart]
          exact Fin.ext rfl
        · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
          subst hxl
          simp [extendNew, hlast]
      · right
        have hlt : (θ.1 (Fin.last k)).val < k := by
          have h1 := (θ.1 (Fin.last k)).isLt
          have h2 : (θ.1 (Fin.last k)).val ≠ k := fun h => hlast (Fin.ext h)
          omega
        let r : Fin k := ⟨(θ.1 (Fin.last k)).val, hlt⟩
        have hr_cast : r.castSucc = θ.1 (Fin.last k) := Fin.ext rfl
        have hr_root : (restrictPart θ).1 r = r := by
          apply Fin.ext
          dsimp only [restrictPart]
          rw [hr_cast]
          exact congrArg Fin.val (θ.2 (Fin.last k)).2
        refine ⟨r, (mem_rootsList _ r).mpr hr_root, ?_⟩
        apply SetPartition.ext; funext x
        by_cases hx : x.val < k
        · simp only [extendJoin, hx, ↓reduceDIte, restrictPart]
          exact Fin.ext rfl
        · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
          subst hxl
          simp only [extendJoin, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          exact hr_cast

/-- `allPartitionsList k` has no duplicate entries. -/
theorem nodup_allPartitionsList : ∀ k : ℕ, (allPartitionsList k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
      dsimp only [allPartitionsList]
      rw [List.nodup_flatMap]
      have hres_new : ∀ θ' : SetPartition k, restrictPart (extendNew θ') = θ' := fun θ' => by
        apply SetPartition.ext; funext x; apply Fin.ext
        simp [restrictPart, extendNew, x.isLt]
      have hres_join : ∀ (θ' : SetPartition k) (r : Fin k) (hr : θ'.1 r = r),
          restrictPart (extendJoin θ' r hr) = θ' := fun θ' r hr => by
        apply SetPartition.ext; funext x; apply Fin.ext
        simp [restrictPart, extendJoin, x.isLt]
      refine ⟨fun θ' _ => ?_, ?_⟩
      · rw [List.nodup_cons]
        constructor
        · intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨r, _, hEq⟩ := hmem
          have hlast := congrArg (fun p : SetPartition (k + 1) => (p.1 (Fin.last k)).val) hEq
          simp [extendJoin, extendNew] at hlast
          exact absurd hlast (ne_of_lt r.1.isLt)
        · refine (List.nodup_attach.mpr (nodup_rootsList θ')).map ?_
          intro r₁ r₂ hEq
          apply Subtype.ext
          have hlast := congrArg (fun p : SetPartition (k + 1) => (p.1 (Fin.last k)).val) hEq
          simp [extendJoin] at hlast
          exact Fin.ext hlast
      · refine (nodup_allPartitionsList k).pairwise_of_forall_ne fun θ₁ _ θ₂ _ hne => ?_
        intro p hp1 hp2
        have hp1_res : restrictPart p = θ₁ := by
          rcases List.mem_cons.mp hp1 with rfl | hm
          · exact hres_new θ₁
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm; exact hres_join θ₁ r.1 _
        have hp2_res : restrictPart p = θ₂ := by
          rcases List.mem_cons.mp hp2 with rfl | hm
          · exact hres_new θ₂
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm; exact hres_join θ₂ r.1 _
        exact hne (hp1_res.symm.trans hp2_res)

/-- Fast Bell-number `Fintype` instance on `SetPartition k` backed by `allPartitionsList k`. -/
@[instance_reducible]
def fintypeSetPartition (k : ℕ) : Fintype (SetPartition k) where
  elems := ⟨allPartitionsList k, nodup_allPartitionsList k⟩
  complete := mem_allPartitionsList

/-- Kernel partition `kernelPart f ∈ Π(Fin k)` of any function `f : Fin k → β`: maps `x` to the
least `y ≤ x` with `f y = f x`. -/
def kernelPart {k : ℕ} {β : Type} [DecidableEq β] (f : Fin k → β) : SetPartition k :=
  ⟨fun x =>
    match (List.finRange k).find? fun y => decide (f y = f x) with
    | some y => y
    | none => x,
   fun x => by
    dsimp only
    have hsome : ∃ y, (List.finRange k).find? (fun y => decide (f y = f x)) = some y := by
      cases h : (List.finRange k).find? (fun y => decide (f y = f x)) with
      | some y => exact ⟨y, rfl⟩
      | none =>
          exfalso
          have := List.find?_eq_none.mp h x (List.mem_finRange x)
          simp at this
    obtain ⟨y, hy⟩ := hsome
    simp only [hy]
    have hpred := List.find?_some (p := fun y => decide (f y = f x)) hy
    have hfy : f y = f x := of_decide_eq_true hpred
    have hyle : y ≤ x := by
      obtain ⟨_, i, hi, hir, hmin⟩ := List.find?_eq_some_iff_getElem.mp hy
      rw [List.length_finRange] at hi
      have hival : y.val = i := by
        have := congrArg Fin.val hir
        simpa [List.getElem_finRange] using this.symm
      by_contra hgt
      have hxlt : x.val < i := by omega
      have hf := hmin x.val hxlt
      simp [List.getElem_finRange] at hf
    have hidem : (List.finRange k).find? (fun z => decide (f z = f y)) = some y := by
      have hfn : (fun z => decide (f z = f y)) = (fun z => decide (f z = f x)) := by
        funext z; rw [hfy]
      rw [hfn, hy]
    exact ⟨hyle, by rw [hidem]⟩⟩

/-- Key characterization of `kernelPart f`: `f ((kernelPart f).1 x) = f x`. -/
theorem kernelPart_apply_eq {k : ℕ} {β : Type} [DecidableEq β] (f : Fin k → β) (x : Fin k) :
    f ((kernelPart f).1 x) = f x := by
  dsimp only [kernelPart]
  cases h : (List.finRange k).find? (fun y => decide (f y = f x)) with
  | none => rfl
  | some y =>
      have hy := List.find?_some h
      exact of_decide_eq_true hy

/-- `kernelPart f` equates `x` and `y` iff `f x = f y`. -/
theorem kernelPart_eq_iff {k : ℕ} {β : Type} [DecidableEq β] (f : Fin k → β) (x y : Fin k) :
    (kernelPart f).1 x = (kernelPart f).1 y ↔ f x = f y := by
  constructor
  · intro h
    rw [← kernelPart_apply_eq f x, ← kernelPart_apply_eq f y, h]
  · intro h
    dsimp only [kernelPart]
    have hsome : ∃ z, (List.finRange k).find? (fun z => decide (f z = f y)) = some z := by
      cases hf : (List.finRange k).find? (fun z => decide (f z = f y)) with
      | some z => exact ⟨z, rfl⟩
      | none =>
          exfalso
          have := List.find?_eq_none.mp hf y (List.mem_finRange y)
          simp at this
    obtain ⟨z, hz⟩ := hsome
    simp only [h, hz]

/-- `θ ≤ kernelPart f` iff `f` is constant on every block of `θ`. -/
theorem le_kernelPart_iff {k : ℕ} {β : Type} [DecidableEq β] (θ : SetPartition k)
    (f : Fin k → β) : θ ≤ kernelPart f ↔ ∀ x y : Fin k, θ.1 x = θ.1 y → f x = f y := by
  rw [setPartition_le_iff]
  constructor
  · intro h x y hxy; exact (kernelPart_eq_iff f x y).mp (h x y hxy)
  · intro h x y hxy; exact (kernelPart_eq_iff f x y).mpr (h x y hxy)

/-- `kernelPart f = botPart k` iff `f` is injective. -/
theorem kernelPart_eq_bot_iff {k : ℕ} {β : Type} [DecidableEq β] (f : Fin k → β) :
    kernelPart f = botPart k ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    have := (kernelPart_eq_iff f x y).mpr hxy
    rw [h] at this
    exact this
  · intro hinj
    apply SetPartition.ext; funext x
    exact hinj (kernelPart_apply_eq f x)

/-- Closed-form partition-lattice Möbius function `μ(⊥, θ) = ∏_{B ∈ θ} (-1)^{|B|-1} (|B|-1)!`. -/
def mobiusPart {k : ℕ} (θ : SetPartition k) : ℤ :=
  ∏ r ∈ rootsFinset θ,
    (-1 : ℤ) ^ (blockCard θ r - 1) * ((Nat.factorial (blockCard θ r - 1) : ℕ) : ℤ)

/-- `mobiusPart (botPart k) = 1`. -/
theorem mobiusPart_bot (k : ℕ) : mobiusPart (botPart k) = 1 := by
  unfold mobiusPart
  apply Finset.prod_eq_one
  intro r _
  have h1 : blockCard (botPart k) r = 1 := by
    have hsing : Finset.univ.filter (fun x : Fin k => (botPart k).1 x = r) = {r} := by
      ext x; rw [Finset.mem_filter]; simp [botPart]
    unfold blockCard
    rw [hsing, Finset.card_singleton]
  simp [h1]

private theorem mobiusPart_extendNew {k : ℕ} (θ' : SetPartition k) :
    mobiusPart (extendNew θ') = mobiusPart θ' := by
  unfold mobiusPart
  have hroots : rootsFinset (extendNew θ') =
      insert (Fin.last k) ((rootsFinset θ').image Fin.castSucc) := by
    ext x
    simp only [rootsFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    by_cases hx : x.val < k
    · have hne : x ≠ Fin.last k := fun h => by subst h; simp at hx
      simp only [extendNew, hx, ↓reduceDIte, hne, false_or]
      constructor
      · intro h
        refine ⟨⟨x.val, hx⟩, ?_, Fin.ext rfl⟩
        exact Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
      · rintro ⟨r, hr, rfl⟩
        exact congrArg Fin.castSucc hr
    · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
      subst hxl
      simp [extendNew]
  have hlast_nmem : Fin.last k ∉ (rootsFinset θ').image Fin.castSucc := by
    intro hm
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
    have := congrArg Fin.val hr
    simp at this
    exact absurd this (ne_of_lt r.isLt)
  have hcard_last : blockCard (extendNew θ') (Fin.last k) = 1 := by
    unfold blockCard
    have hsing : (Finset.univ.filter fun x : Fin (k + 1) =>
        (extendNew θ').1 x = Fin.last k) = {Fin.last k} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hx : x.val < k
      · simp only [extendNew, hx, ↓reduceDIte]
        constructor
        · intro h
          have := congrArg Fin.val h; simp at this
          exact absurd this (ne_of_lt (θ'.1 ⟨x.val, hx⟩).isLt)
        · intro h; subst h; simp at hx
      · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
        subst hxl; simp [extendNew]
    rw [hsing, Finset.card_singleton]
  have hcard_cast : ∀ r : Fin k, blockCard (extendNew θ') r.castSucc = blockCard θ' r := by
    intro r
    unfold blockCard
    symm
    refine Finset.card_bij (fun x _ => x.castSucc) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp [extendNew, x.isLt, hx.2]
    · intro x₁ _ x₂ _ h; exact Fin.castSucc_inj.mp h
    · intro x hx
      rw [Finset.mem_filter] at hx
      by_cases hlt : x.val < k
      · refine ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        simp only [extendNew, hlt, ↓reduceDIte] at hx
        exact Fin.castSucc_inj.mp hx.2
      · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
        subst hxl
        simp only [extendNew, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hx
        have := congrArg Fin.val hx.2; simp at this
        exact absurd this.symm (ne_of_lt r.isLt)
  rw [hroots, Finset.prod_insert hlast_nmem, hcard_last]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]
  rw [Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
  exact Finset.prod_congr rfl fun r _ => by rw [hcard_cast r]

private theorem mobiusPart_extendJoin {k : ℕ} (θ' : SetPartition k) (r₀ : Fin k)
    (hr₀ : θ'.1 r₀ = r₀) :
    mobiusPart (extendJoin θ' r₀ hr₀) = -(blockCard θ' r₀ : ℤ) * mobiusPart θ' := by
  unfold mobiusPart
  have hroots : rootsFinset (extendJoin θ' r₀ hr₀) = (rootsFinset θ').image Fin.castSucc := by
    ext x
    simp only [rootsFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    by_cases hx : x.val < k
    · simp only [extendJoin, hx, ↓reduceDIte]
      constructor
      · intro h
        exact ⟨⟨x.val, hx⟩, Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h),
          Fin.ext rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact congrArg Fin.castSucc hr
    · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
      subst hxl
      simp only [extendJoin, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      constructor
      · intro h
        have := congrArg Fin.val h; simp at this
        exact absurd this (ne_of_lt r₀.isLt)
      · rintro ⟨r, _, h⟩
        have := congrArg Fin.val h; simp at this
        exact absurd this (ne_of_lt r.isLt)
  have hcard_eq : ∀ r : Fin k,
      blockCard (extendJoin θ' r₀ hr₀) r.castSucc =
        if r = r₀ then blockCard θ' r + 1 else blockCard θ' r := by
    intro r
    unfold blockCard
    by_cases hrr : r = r₀
    · subst hrr
      simp only [↓reduceIte]
      have hset : (Finset.univ.filter fun x : Fin (k + 1) =>
          (extendJoin θ' r hr₀).1 x = r.castSucc) =
          insert (Fin.last k)
            ((Finset.univ.filter fun x : Fin k => θ'.1 x = r).image Fin.castSucc) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        by_cases hx : x.val < k
        · have hne : x ≠ Fin.last k := fun h => by subst h; simp at hx
          simp only [extendJoin, hx, ↓reduceDIte, hne, false_or]
          constructor
          · intro h; exact ⟨⟨x.val, hx⟩, Fin.castSucc_inj.mp h, Fin.ext rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact congrArg Fin.castSucc hy
        · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
          subst hxl; simp [extendJoin]
      rw [hset, Finset.card_insert_of_notMem,
        Finset.card_image_of_injective _ (Fin.castSucc_injective k)]
      intro hm
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
      have := congrArg Fin.val hy; simp at this; exact absurd this (ne_of_lt y.isLt)
    · simp only [hrr, ↓reduceIte]
      symm
      refine Finset.card_bij (fun x _ => x.castSucc) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by simp [extendJoin, x.isLt, hx.2]⟩
      · intro x₁ _ x₂ _ h; exact Fin.castSucc_inj.mp h
      · intro x hx
        rw [Finset.mem_filter] at hx
        by_cases hlt : x.val < k
        · simp only [extendJoin, hlt, ↓reduceDIte] at hx
          exact ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_inj.mp hx.2⟩,
            Fin.ext rfl⟩
        · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
          subst hxl
          simp only [extendJoin, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hx
          exact absurd (Fin.castSucc_inj.mp hx.2).symm hrr
  rw [hroots, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
  have hr₀_mem : r₀ ∈ rootsFinset θ' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩
  rw [← Finset.mul_prod_erase _ _ hr₀_mem, ← Finset.mul_prod_erase _ _ hr₀_mem]
  have hrest : ∏ r ∈ (rootsFinset θ').erase r₀,
        (-1 : ℤ) ^ (blockCard (extendJoin θ' r₀ hr₀) r.castSucc - 1) *
          ((Nat.factorial (blockCard (extendJoin θ' r₀ hr₀) r.castSucc - 1) : ℕ) : ℤ) =
      ∏ r ∈ (rootsFinset θ').erase r₀,
        (-1 : ℤ) ^ (blockCard θ' r - 1) * ((Nat.factorial (blockCard θ' r - 1) : ℕ) : ℤ) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    simp only [hcard_eq r, hne, ↓reduceIte]
  simp only [hrest, hcard_eq r₀, ↓reduceIte]
  have hpos : 1 ≤ blockCard θ' r₀ := blockCard_pos_of_mem_roots θ' hr₀_mem
  have hsub : blockCard θ' r₀ + 1 - 1 = (blockCard θ' r₀ - 1) + 1 := by omega
  rw [hsub, pow_succ, Nat.factorial_succ]
  have hsucc_eq : (blockCard θ' r₀ - 1) + 1 = blockCard θ' r₀ := by omega
  rw [hsucc_eq]
  push_cast
  ring

/-- **Fundamental Partition-Lattice Möbius Identity (`∑_{θ ≤ σ} μ(⊥, θ) = δ_{σ, ⊥}`):**
Proved directly for all `k` and all `σ : SetPartition k` by peeling off `Fin.last k`. -/
theorem sum_mobiusPart_le :
    ∀ {k : ℕ} (σ : SetPartition k),
      (letI := fintypeSetPartition k
       ∑ θ ∈ Finset.univ.filter (fun θ : SetPartition k => θ ≤ σ), mobiusPart θ) =
        if σ = botPart k then 1 else 0
  | 0, σ => by
      let _ : Fintype (SetPartition 0) := fintypeSetPartition 0
      have hσ : σ = botPart 0 := by apply SetPartition.ext; funext x; exact x.elim0
      subst hσ
      have hfilt : (Finset.univ.filter fun θ : SetPartition 0 => θ ≤ botPart 0) = {botPart 0} := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => by apply SetPartition.ext; funext x; exact x.elim0, fun h => h ▸ le_refl _⟩
      rw [hfilt, Finset.sum_singleton, mobiusPart_bot]; simp
  | k + 1, σ => by
      let _ : Fintype (SetPartition (k + 1)) := fintypeSetPartition (k + 1)
      let σ' := restrictPart σ
      -- Partition `S = {θ ≤ σ}` by `θ' = restrictPart θ` (which satisfies `θ' ≤ σ'`).
      set S := Finset.univ.filter fun θ : SetPartition (k + 1) => θ ≤ σ
      let _ : Fintype (SetPartition k) := fintypeSetPartition k
      set S' := Finset.univ.filter fun θ' : SetPartition k => θ' ≤ σ'
      have hmap_mem : ∀ θ ∈ S, restrictPart θ ∈ S' := by
        intro θ hθ
        have hle := (Finset.mem_filter.mp hθ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
        apply Fin.ext
        dsimp only [restrictPart, σ']
        have hcast : (⟨(θ.1 x.castSucc).val, lt_of_le_of_lt (θ.2 x.castSucc).1 x.isLt⟩ :
            Fin k).castSucc = θ.1 x.castSucc := Fin.ext rfl
        rw [hcast]
        exact congrArg Fin.val (hle x.castSucc)
      rw [← Finset.sum_fiberwise_of_maps_to hmap_mem]
      by_cases hlast : σ.1 (Fin.last k) = Fin.last k
      · -- Case 1: `Fin.last k` is a singleton block in `σ`.
        -- Then every `θ ≤ σ` MUST have `θ = extendNew (restrictPart θ)`.
        have hfib : ∀ θ' ∈ S',
            ∑ θ ∈ S.filter (fun θ => restrictPart θ = θ'), mobiusPart θ = mobiusPart θ' := by
          intro θ' hθ'
          have hθ'_le := (Finset.mem_filter.mp hθ').2
          have hsing : S.filter (fun θ => restrictPart θ = θ') = {extendNew θ'} := by
            ext θ
            simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨hle, rfl⟩
              have hθlast : θ.1 (Fin.last k) = Fin.last k := by
                have h1 := hle (Fin.last k)
                rw [hlast] at h1
                by_contra hne
                have hlt : (θ.1 (Fin.last k)).val < k := by
                  have := (θ.1 (Fin.last k)).isLt
                  have : (θ.1 (Fin.last k)).val ≠ k := fun h => hne (Fin.ext h)
                  omega
                have hσ_le := (σ.2 (θ.1 (Fin.last k))).1
                rw [h1] at hσ_le
                simp only [Fin.le_iff_val_le_val, Fin.val_last] at hσ_le
                omega
              apply SetPartition.ext; funext x
              by_cases hx : x.val < k
              · simp only [extendNew, hx, ↓reduceDIte, restrictPart]
                exact Fin.ext rfl
              · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
                subst hxl; simp [extendNew, hθlast]
            · rintro rfl
              refine ⟨fun x => ?_, ?_⟩
              · by_cases hx : x.val < k
                · have hx' : x = (⟨x.val, hx⟩ : Fin k).castSucc := Fin.ext rfl
                  simp only [extendNew, hx, ↓reduceDIte]
                  have h1 := congrArg Fin.val (hθ'_le ⟨x.val, hx⟩)
                  dsimp only [σ', restrictPart] at h1
                  rw [← hx'] at h1
                  exact Fin.ext h1
                · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
                  subst hxl; simp [extendNew, hlast]
              · apply SetPartition.ext; funext x; apply Fin.ext
                simp [restrictPart, extendNew, x.isLt]
          rw [hsing, Finset.sum_singleton, mobiusPart_extendNew]
        rw [Finset.sum_congr rfl hfib, sum_mobiusPart_le σ']
        have hbot_iff : σ' = botPart k ↔ σ = botPart (k + 1) := by
          constructor
          · intro h
            apply SetPartition.ext; funext x
            by_cases hx : x.val < k
            · have h1 := congrArg (fun p : SetPartition k => (p.1 ⟨x.val, hx⟩).val) h
              dsimp only [σ', restrictPart, botPart, id_eq] at h1
              have hx' : (⟨x.val, hx⟩ : Fin k).castSucc = x := Fin.ext rfl
              rw [hx'] at h1
              exact Fin.ext h1
            · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
              subst hxl; exact hlast
          · intro h
            apply SetPartition.ext; funext x; apply Fin.ext
            dsimp only [σ', restrictPart, botPart, id_eq]
            rw [h]; rfl
        by_cases h : σ' = botPart k
        · simp only [h, hbot_iff.mp h, ↓reduceIte]
        · simp only [h, show σ ≠ botPart (k + 1) from fun h2 => h (hbot_iff.mpr h2), ↓reduceIte]
      · -- Case 2: `σ.1 (Fin.last k) = r.castSucc` for some `r : Fin k`.
        have hne_bot : σ ≠ botPart (k + 1) := fun h => hlast (by rw [h]; rfl)
        simp only [hne_bot, ↓reduceIte]
        have hr_lt : (σ.1 (Fin.last k)).val < k := by
          have h1 := (σ.1 (Fin.last k)).isLt
          have h2 : (σ.1 (Fin.last k)).val ≠ k := fun h => hlast (Fin.ext h)
          omega
        let r : Fin k := ⟨(σ.1 (Fin.last k)).val, hr_lt⟩
        have hr_cast : r.castSucc = σ.1 (Fin.last k) := Fin.ext rfl
        have hr_root : σ'.1 r = r := by
          apply Fin.ext; dsimp only [σ', restrictPart]; rw [hr_cast]
          exact congrArg Fin.val (σ.2 (Fin.last k)).2
        have hfib : ∀ θ' ∈ S',
            ∑ θ ∈ S.filter (fun θ => restrictPart θ = θ'), mobiusPart θ =
              (1 - (blockCard σ' r : ℤ)) * mobiusPart θ' := by
          intro θ' hθ'
          have hθ'_le := (Finset.mem_filter.mp hθ').2
          -- Fiber consists of `extendNew θ'` plus `extendJoin θ' u _` for roots `u` of `θ'` with
          -- `σ'.1 u = r`.
          let U := (rootsFinset θ').filter fun u : Fin k => σ'.1 u = r
          have hu_root_of_U : ∀ u ∈ U, θ'.1 u = u := fun u hu =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hfib_eq : S.filter (fun θ => restrictPart θ = θ') =
              insert (extendNew θ')
                (U.attach.image fun u => extendJoin θ' u.1 (hu_root_of_U u.1 u.2)) := by
            ext θ
            simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_image, Finset.mem_attach, Subtype.exists]
            constructor
            · rintro ⟨hle, rfl⟩
              by_cases hθl : θ.1 (Fin.last k) = Fin.last k
              · left
                apply SetPartition.ext; funext x
                by_cases hx : x.val < k
                · simp only [extendNew, hx, ↓reduceDIte, restrictPart]
                  exact Fin.ext rfl
                · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
                  subst hxl; simp [extendNew, hθl]
              · right
                have hu_lt : (θ.1 (Fin.last k)).val < k := by
                  have h1 := (θ.1 (Fin.last k)).isLt
                  have h2 : (θ.1 (Fin.last k)).val ≠ k := fun h => hθl (Fin.ext h)
                  omega
                let u : Fin k := ⟨(θ.1 (Fin.last k)).val, hu_lt⟩
                have hu_cast : u.castSucc = θ.1 (Fin.last k) := Fin.ext rfl
                have hu_root : (restrictPart θ).1 u = u := by
                  apply Fin.ext; dsimp only [restrictPart]; rw [hu_cast]
                  exact congrArg Fin.val (θ.2 (Fin.last k)).2
                have hu_σ : σ'.1 u = r := by
                  apply Fin.ext; dsimp only [σ', restrictPart]; rw [hu_cast, hle (Fin.last k)]
                have huU : u ∈ U := Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_root⟩, hu_σ⟩
                refine ⟨u, huU, ?_⟩
                apply SetPartition.ext; funext x
                by_cases hx : x.val < k
                · simp only [extendJoin, hx, ↓reduceDIte, restrictPart]
                  exact Fin.ext rfl
                · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
                  subst hxl
                  simp only [extendJoin, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
                  exact hu_cast
            · rintro (rfl | ⟨u, huU, rfl⟩)
              · refine ⟨fun x => ?_, ?_⟩
                · by_cases hx : x.val < k
                  · have hx' : x = (⟨x.val, hx⟩ : Fin k).castSucc := Fin.ext rfl
                    simp only [extendNew, hx, ↓reduceDIte]
                    have h1 := congrArg Fin.val (hθ'_le ⟨x.val, hx⟩)
                    dsimp only [σ', restrictPart] at h1
                    rw [← hx'] at h1
                    exact Fin.ext h1
                  · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
                    subst hxl; simp [extendNew]
                · apply SetPartition.ext; funext x; apply Fin.ext
                  simp [restrictPart, extendNew, x.isLt]
              · have huσ : σ'.1 u = r := (Finset.mem_filter.mp huU).2
                refine ⟨fun x => ?_, ?_⟩
                · by_cases hx : x.val < k
                  · have hx' : x = (⟨x.val, hx⟩ : Fin k).castSucc := Fin.ext rfl
                    simp only [extendJoin, hx, ↓reduceDIte]
                    have h1 := congrArg Fin.val (hθ'_le ⟨x.val, hx⟩)
                    dsimp only [σ', restrictPart] at h1
                    rw [← hx'] at h1
                    exact Fin.ext h1
                  · have hxl : x = Fin.last k := Fin.ext (by simp; have := x.isLt; omega)
                    subst hxl
                    simp only [extendJoin, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
                    have h1 := congrArg Fin.val huσ
                    dsimp only [σ', restrictPart, r] at h1
                    exact Fin.ext h1
                · apply SetPartition.ext; funext x; apply Fin.ext
                  simp [restrictPart, extendJoin, x.isLt]
          have hnew_nmem : extendNew θ' ∉
              (U.attach.image fun u => extendJoin θ' u.1 (hu_root_of_U u.1 u.2)) := by
            intro hm
            obtain ⟨u, _, hEq⟩ := Finset.mem_image.mp hm
            have h1 := congrArg (fun p : SetPartition (k + 1) => (p.1 (Fin.last k)).val) hEq
            simp [extendJoin, extendNew] at h1
            exact absurd h1 (ne_of_lt u.1.isLt)
          have hinj_u : Set.InjOn (fun u : { u // u ∈ U } =>
              extendJoin θ' u.1 (hu_root_of_U u.1 u.2))
              (U.attach : Set _) := by
            intro u₁ _ u₂ _ hEq
            apply Subtype.ext
            have h1 := congrArg (fun p : SetPartition (k + 1) => (p.1 (Fin.last k)).val) hEq
            simp [extendJoin] at h1
            exact Fin.ext h1
          rw [hfib_eq, Finset.sum_insert hnew_nmem, mobiusPart_extendNew,
            Finset.sum_image hinj_u]
          have hsum_u :
              ∑ u ∈ U.attach, mobiusPart (extendJoin θ' u.1 (hu_root_of_U u.1 u.2)) =
              -(∑ u ∈ U, (blockCard θ' u : ℤ)) * mobiusPart θ' := by
            have h1 : ∑ u ∈ U.attach, mobiusPart (extendJoin θ' u.1 (hu_root_of_U u.1 u.2)) =
                ∑ u ∈ U.attach, (-(blockCard θ' u.1 : ℤ) * mobiusPart θ') :=
              Finset.sum_congr rfl fun u _ => mobiusPart_extendJoin θ' u.1 _
            rw [h1, Finset.sum_attach U (fun u => -(blockCard θ' u : ℤ) * mobiusPart θ'),
              ← Finset.sum_mul, Finset.sum_neg_distrib]
          have hU_sum : ∑ u ∈ U, blockCard θ' u = blockCard σ' r := by
            unfold blockCard
            have hfib_b := Finset.card_eq_sum_card_fiberwise
              (s := Finset.univ.filter fun x : Fin k => σ'.1 x = r)
              (t := U) (f := θ'.1) (fun x hx => by
                have hxσ := (Finset.mem_filter.mp hx).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (θ'.2 x).2⟩, ?_⟩
                rw [hθ'_le x, hxσ])
            rw [hfib_b]
            refine Finset.sum_congr rfl fun u hu => ?_
            have huσ := (Finset.mem_filter.mp hu).2
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨by rw [← hθ'_le x, h, huσ], h⟩, fun h => h.2⟩
          rw [hsum_u]
          have hcast : ∑ u ∈ U, (blockCard θ' u : ℤ) = (blockCard σ' r : ℤ) := by
            rw [← Nat.cast_sum, hU_sum]
          rw [hcast]; ring
        rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, sum_mobiusPart_le σ']
        by_cases hσ'bot : σ' = botPart k
        · simp only [hσ'bot, ↓reduceIte]
          have hcard1 : blockCard (botPart k) r = 1 := by
            have hsing : Finset.univ.filter (fun x : Fin k => (botPart k).1 x = r) = {r} := by
              ext x; rw [Finset.mem_filter]; simp [botPart]
            unfold blockCard
            rw [hsing, Finset.card_singleton]
          simp [hcard1]
        · simp only [hσ'bot, ↓reduceIte, mul_zero]

/-- **Quotient Graph Independence Predicate:** `θ` is independent in `H` iff no edge of `H` lies
inside a single block of `θ` (so the quotient `H / θ` is loopless). -/
def IsIndepPart {a : ℕ} (H : SimpleGraphSpec a) (θ : SetPartition a) : Prop :=
  ∀ u v : Fin a, H.adj u v = true → θ.1 u ≠ θ.1 v

/-- Decidability of `IsIndepPart`. -/
instance instDecidableIsIndepPart {a : ℕ} (H : SimpleGraphSpec a) (θ : SetPartition a) :
    Decidable (IsIndepPart H θ) := by
  unfold IsIndepPart; infer_instance

/-- Quotient simple graph `H / θ` on the `(rootsList θ).length` block roots of `θ`: two distinct
roots `r₁ ≠ r₂` are adjacent iff some `u` in block `r₁` is adjacent in `H` to some `v` in block
`r₂`. -/
def quotientGraph {a : ℕ} (H : SimpleGraphSpec a) (θ : SetPartition a) :
    SimpleGraphSpec (rootsList θ).length where
  adj i j :=
    let rs := rootsList θ
    let ri := rs[i.val]'i.isLt
    let rj := rs[j.val]'j.isLt
    decide (i ≠ j) &&
      (List.finRange a).any fun u =>
        decide (θ.1 u = ri) &&
        (List.finRange a).any fun v =>
          decide (θ.1 v = rj) && H.adj u v
  symm i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hne, u, hu, v, hv, huv⟩
      exact ⟨hne.symm, v, hv, u, hu, by rw [H.symm]; exact huv⟩
    · rintro ⟨hne, v, hv, u, hu, hvu⟩
      exact ⟨hne.symm, u, hu, v, hv, by rw [H.symm]; exact hvu⟩
  irrefl i := by simp

/-- Quotient homomorphism count `hom(H / θ, G)`, equal to `0` when `H / θ` has a self-loop
(`¬ IsIndepPart H θ`). -/
def quotHomCount {a b : ℕ} (H : SimpleGraphSpec a) (θ : SetPartition a)
    (G : SimpleGraphSpec b) : ℕ :=
  if IsIndepPart H θ then homCount (quotientGraph H θ) G else 0

/-- **Exact Quotient-Kernel Bijection:** `quotHomCount H θ G` equals the number of homomorphisms
`f : H → G` whose kernel coarsens `θ` (`θ ≤ kernelPart f`). -/
theorem quotHomCount_eq_card_hom_le_ker {a b : ℕ} (H : SimpleGraphSpec a) (θ : SetPartition a)
    (G : SimpleGraphSpec b) :
    quotHomCount H θ G =
      (Finset.univ.filter fun f : Fin a → Fin b => IsHom H G f ∧ θ ≤ kernelPart f).card := by
  by_cases hind : IsIndepPart H θ
  · rw [quotHomCount, ite_eq_left hind]
    unfold homCount
    let rs := rootsList θ
    have hroot_mem : ∀ u : Fin a, θ.1 u ∈ rs := fun u =>
      (mem_rootsList θ _).mpr (θ.2 u).2
    let idxOf : Fin a → Fin rs.length := fun u =>
      let i := rs.idxOf (θ.1 u)
      ⟨i, List.idxOf_lt_length_of_mem (hroot_mem u)⟩
    have hget_idx : ∀ u : Fin a, rs[(idxOf u).val]'(idxOf u).isLt = θ.1 u :=
      fun u => List.getElem_idxOf (List.idxOf_lt_length_of_mem (hroot_mem u))
    have hidx_get : ∀ i : Fin rs.length, idxOf (rs[i.val]'i.isLt) = i := fun i => by
      apply Fin.ext
      dsimp only [idxOf]
      have hr : θ.1 (rs[i.val]'i.isLt) = rs[i.val]'i.isLt :=
        (mem_rootsList θ _).mp (List.getElem_mem i.isLt)
      rw [hr]
      exact (nodup_rootsList θ).idxOf_getElem i.val i.isLt
    refine Finset.card_bij (fun g _ => fun u => g (idxOf u)) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, fun u v huv => ?_, (le_kernelPart_iff θ _).mpr fun u v hEq => ?_⟩
      · apply hg.2 (idxOf u) (idxOf v)
        simp only [quotientGraph, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
          decide_eq_true_eq]
        refine ⟨fun heq => hind u v huv (by rw [← hget_idx u, ← hget_idx v, heq]),
          u, (hget_idx u).symm, v, (hget_idx v).symm, huv⟩
      · have : idxOf u = idxOf v := by apply Fin.ext; dsimp only [idxOf]; rw [hEq]
        rw [this]
    · intro g₁ _ g₂ _ hEq
      funext i
      have := congrFun hEq (rs[i.val]'i.isLt)
      simpa [hidx_get i] using this
    · intro f hf
      rw [Finset.mem_filter] at hf
      have hconst := (le_kernelPart_iff θ f).mp hf.2.2
      let g : Fin rs.length → Fin b := fun i => f (rs[i.val]'i.isLt)
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩, ?_⟩
      · simp only [quotientGraph, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
          decide_eq_true_eq] at hij
        obtain ⟨_, u, hu, v, hv, huv⟩ := hij
        have hfu : f (rs[i.val]'i.isLt) = f u := by
          apply hconst
          rw [hu, (mem_rootsList θ _).mp (List.getElem_mem i.isLt)]
        have hfv : f (rs[j.val]'j.isLt) = f v := by
          apply hconst
          rw [hv, (mem_rootsList θ _).mp (List.getElem_mem j.isLt)]
        dsimp only [g]
        rw [hfu, hfv]
        exact hf.2.1 u v huv
      · funext u
        dsimp only [g]
        rw [hget_idx u]
        exact hconst (θ.1 u) u (θ.2 u).2
  · rw [quotHomCount, ite_eq_right hind]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro f _ ⟨hhom, hle⟩
    unfold IsIndepPart at hind
    push Not at hind
    obtain ⟨u, v, huv, hθuv⟩ := hind
    have hfuv : f u = f v := (le_kernelPart_iff θ f).mp hle u v hθuv
    have hadj := hhom u v huv
    rw [hfuv, G.irrefl] at hadj
    cases hadj

/-- **Exact Partition-Lattice Möbius Inversion for `inj(H, G)`:**
`inj(H, G) = ∑_{θ ∈ Π(V(H))} μ(⊥, θ) · hom(H / θ, G)` over `ℤ`. -/
theorem injCount_eq_sum_mobius_quotHom {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
    (injCount H G : ℤ) =
      letI := fintypeSetPartition a
      ∑ θ : SetPartition a, mobiusPart θ * (quotHomCount H θ G : ℤ) := by
  let _ : Fintype (SetPartition a) := fintypeSetPartition a
  have h1 : ∑ θ : SetPartition a, mobiusPart θ * (quotHomCount H θ G : ℤ) =
      ∑ θ : SetPartition a, mobiusPart θ *
        ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin b => IsHom H G f ∧ θ ≤ kernelPart f),
          (1 : ℤ) := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [quotHomCount_eq_card_hom_le_ker H θ G, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  have h2 : ∑ θ : SetPartition a, mobiusPart θ *
        ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin b => IsHom H G f ∧ θ ≤ kernelPart f),
          (1 : ℤ) =
      ∑ θ : SetPartition a,
        ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin b => IsHom H G f),
          if θ ≤ kernelPart f then mobiusPart θ else 0 := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext f; simp [and_comm]) fun f _ => by ring
  rw [h2, Finset.sum_comm]
  have h3 : ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin b => IsHom H G f),
        ∑ θ : SetPartition a, (if θ ≤ kernelPart f then mobiusPart θ else 0) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin b => IsHom H G f),
        if kernelPart f = botPart a then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_filter]
    exact sum_mobiusPart_le (kernelPart f)
  rw [h3, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  unfold injCount
  congr 1
  ext f
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp [IsInjHom, kernelPart_eq_bot_iff]

/-- **Exact Partition-Lattice Möbius Inversion for `sub(H, G)` (`Lovász '67`, `CDM '17`):**
`|Aut(H)| · sub(H, G) = ∑_{θ ∈ Π(V(H))} μ(⊥, θ) · hom(H / θ, G)` over `ℤ`. -/
theorem autCount_mul_subCount_eq_sum_mobius_quotHom {a b : ℕ}
    (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
    (autCount H : ℤ) * (subCount H G : ℤ) =
      letI := fintypeSetPartition a
      ∑ θ : SetPartition a, mobiusPart θ * (quotHomCount H θ G : ℤ) := by
  have h := injCount_eq_autCount_mul_subCount H G
  have hZ : (injCount H G : ℤ) = (autCount H : ℤ) * (subCount H G : ℤ) := by
    exact_mod_cast h
  rw [← hZ]
  exact injCount_eq_sum_mobius_quotHom H G

/-! ## Section 3: Lovász '67 Invertibility, `det(L) = 384 ≠ 0`, & CDM '17 Complexity Monotonicity -/

private theorem subset_inc_exc_sum {b : ℕ} (I : Finset (Fin b)) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin b) => I ⊆ S),
      (-1 : ℤ) ^ (b - S.card) = if I = Finset.univ then 1 else 0 := by
  let comp := Finset.univ \ I
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin b) => I ⊆ S),
        (-1 : ℤ) ^ (b - S.card) =
      ∑ T ∈ comp.powerset, (-1 : ℤ) ^ (comp.card - T.card) := by
    refine Finset.sum_bij (fun S _ => S \ I) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ x, hx.2⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      refine ⟨I ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxI | hxT, hnxI⟩
        · exact absurd hxI hnxI
        · exact hxT
      · intro hxT
        have := hT hxT
        rw [Finset.mem_sdiff] at this
        exact ⟨Or.inr hxT, this.2⟩
    · intro S hS
      have h1 := (Finset.mem_filter.mp hS).2
      have hsub_u : I ⊆ (Finset.univ : Finset (Fin b)) := Finset.subset_univ I
      have hc1 : comp.card = b - I.card := by
        dsimp only [comp]
        rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_univ, Fintype.card_fin]
      have hc2 : (S \ I).card = S.card - I.card := Finset.card_sdiff_of_subset h1
      have hle1 : I.card ≤ S.card := Finset.card_le_card h1
      have hle2 : S.card ≤ b := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      congr 1; omega
  rw [hbij]
  -- Re-index `T ↦ comp \ T` so exponent becomes `T.card`: `∑_{T ⊆ comp} (-1)^{|T|} = [comp = ∅]`.
  have hrev : ∑ T ∈ comp.powerset, (-1 : ℤ) ^ (comp.card - T.card) =
      ∑ T ∈ comp.powerset, (-1 : ℤ) ^ T.card := by
    refine Finset.sum_bij (fun T _ => comp \ T) ?_ ?_ ?_ ?_
    · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro T₁ hT₁ T₂ hT₂ hEq
      have h1 := Finset.mem_powerset.mp hT₁
      have h2 := Finset.mem_powerset.mp hT₂
      rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, hEq]
    · intro T hT
      have h1 := Finset.mem_powerset.mp hT
      exact ⟨comp \ T, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self h1⟩
    · intro T hT
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
  rw [hrev]
  have hpow : ∑ T ∈ comp.powerset, (-1 : ℤ) ^ T.card = if comp = ∅ then 1 else 0 := by
    induction comp using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
        rw [Finset.powerset_insert, Finset.sum_union]
        · have himg : ∑ T ∈ s.powerset.image (insert x), (-1 : ℤ) ^ T.card =
              -(∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card) := by
            rw [Finset.sum_image]
            · rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun T hT => ?_
              have hxn : x ∉ T := fun hx => hxs (Finset.mem_powerset.mp hT hx)
              rw [Finset.card_insert_of_notMem hxn, pow_succ]; ring
            · intro T₁ hT₁ T₂ hT₂ hEq
              have hx1 : x ∉ T₁ := fun hx => hxs (Finset.mem_powerset.mp hT₁ hx)
              have hx2 : x ∉ T₂ := fun hx => hxs (Finset.mem_powerset.mp hT₂ hx)
              have := congrArg (fun u => u.erase x) hEq
              simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
          rw [himg, add_neg_cancel]
          simp [Finset.insert_ne_empty x s]
        · rw [Finset.disjoint_left]
          intro T hTs hTi
          obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hTi
          exact hxs (Finset.mem_powerset.mp hTs (Finset.mem_insert_self x T'))
  rw [hpow]
  have hemp_iff : comp = ∅ ↔ I = Finset.univ := by
    dsimp only [comp]
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm (Finset.subset_univ I) h, fun h => h ▸ Finset.Subset.rfl⟩
  by_cases h : comp = ∅
  · simp only [h, hemp_iff.mp h, ↓reduceIte]
  · simp only [h, show I ≠ Finset.univ from fun h2 => h (hemp_iff.mpr h2), ↓reduceIte]

/-- **Vertex-Surjective Homomorphism Inclusion-Exclusion (`Lovász '67`):**
`vsurj(H, G) = ∑_{S ⊆ V(G)} (-1)^{|V(G)| - |S|} · hom(H, G[S])` over `ℤ`. -/
theorem vsurjCount_eq_sum_induced {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
    (vsurjCount H G : ℤ) =
      ∑ S : Finset (Fin b), (-1 : ℤ) ^ (b - S.card) * (homCount H (inducedSubgraph G S) : ℤ) := by
  have h1 : ∑ S : Finset (Fin b), (-1 : ℤ) ^ (b - S.card) *
        (homCount H (inducedSubgraph G S) : ℤ) =
      ∑ S : Finset (Fin b),
        ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin b => IsHom H G f),
          if Finset.univ.image f ⊆ S then (-1 : ℤ) ^ (b - S.card) else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [homCount_inducedSubgraph H G S]
    have hcard : ((Finset.univ.filter fun f : Fin a → Fin b =>
          IsHom H G f ∧ ∀ u : Fin a, f u ∈ S).card : ℤ) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin b => IsHom H G f),
          if Finset.univ.image f ⊆ S then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext f
      simp [Finset.image_subset_iff]
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  have h2 : ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin b => IsHom H G f),
        ∑ S : Finset (Fin b), (if Finset.univ.image f ⊆ S then (-1 : ℤ) ^ (b - S.card) else 0) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin b => IsHom H G f),
        if Finset.univ.image f = Finset.univ then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_filter]
    exact subset_inc_exc_sum (Finset.univ.image f)
  rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  unfold vsurjCount
  congr 1; ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hsurj
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hsurj y
  · intro h y
    have hy : y ∈ Finset.univ.image f := h.symm ▸ Finset.mem_univ y
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hy
    exact ⟨u, hu⟩

/-- Number of ordered adjacent pairs `2 * |E(G)|` in a simple graph `G`. -/
def dirEdgeCount {a : ℕ} (G : SimpleGraphSpec a) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin a => G.adj p.1 p.2 = true).card

/-- A vertex-surjective homomorphism `H → G` requires `|V(H)| ≥ |V(G)|`, and when `|V(H)| = |V(G)|`
it requires `dirEdgeCount H ≤ dirEdgeCount G`, with equality forcing `GraphIso H G`! -/
theorem vsurj_structural_lemma {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b)
    (f : Fin a → Fin b) (hf : IsHom H G f) (hsurj : Function.Surjective f) :
    b ≤ a ∧
    (a = b → dirEdgeCount H ≤ dirEdgeCount G ∧
      (dirEdgeCount H = dirEdgeCount G → GraphIso H G)) := by
  have hba : b ≤ a := by
    have := Fintype.card_le_of_surjective f hsurj
    simpa [Fintype.card_fin] using this
  refine ⟨hba, fun hab => ?_⟩
  subst hab
  have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩
  let e : Fin a ≃ Fin a := Equiv.ofBijective f hbij
  let EH := Finset.univ.filter fun p : Fin a × Fin a => H.adj p.1 p.2 = true
  let EG := Finset.univ.filter fun p : Fin a × Fin a => G.adj p.1 p.2 = true
  let mapP : Fin a × Fin a → Fin a × Fin a := fun p => (f p.1, f p.2)
  have hmap_inj : Function.Injective mapP := fun p₁ p₂ h =>
    Prod.ext (hbij.1 (congrArg Prod.fst h)) (hbij.1 (congrArg Prod.snd h))
  have hsub : EH.image mapP ⊆ EG := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf p.1 p.2 (Finset.mem_filter.mp hp).2⟩
  have hle : dirEdgeCount H ≤ dirEdgeCount G := by
    dsimp only [dirEdgeCount]
    calc EH.card = (EH.image mapP).card := (Finset.card_image_of_injective EH hmap_inj).symm
      _ ≤ EG.card := Finset.card_le_card hsub
  refine ⟨hle, fun heq => ⟨e, fun u v => ?_⟩⟩
  have himg_eq : EH.image mapP = EG := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective EH hmap_inj]; exact le_of_eq heq.symm)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro huv; exact hf u v huv
  · intro hguv
    have hmem : (f u, f v) ∈ EH.image mapP :=
      himg_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hguv⟩
    obtain ⟨p, hp, hpEq⟩ := Finset.mem_image.mp hmem
    have hu : p.1 = u := hbij.1 (congrArg Prod.fst hpEq)
    have hv : p.2 = v := hbij.1 (congrArg Prod.snd hpEq)
    have := (Finset.mem_filter.mp hp).2
    rwa [hu, hv] at this

/-- Every graph `H` has `vsurjCount H H = autCount H > 0`. -/
theorem vsurjCount_self_pos {a : ℕ} (H : SimpleGraphSpec a) : 0 < vsurjCount H H := by
  unfold vsurjCount
  exact Finset.card_pos.mpr ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun _ _ h => h, Function.surjective_id⟩⟩

/-- **Lovász (1967) Linear Independence of Homomorphism Counts:**
For ANY finite family `H : Fin m → GraphObj` of pairwise non-isomorphic simple graphs and any
rational coefficients `α : Fin m → ℚ`, if `∑_i α i * hom(H_i, G) = 0` for every finite simple graph
`G`, then `α = 0` identically. -/
theorem lovasz_hom_linear_independence {m : ℕ} (H : Fin m → GraphObj)
    (hnoniso : ∀ i j : Fin m, i ≠ j → ¬ GraphIso (H i).2 (H j).2)
    (α : Fin m → ℚ)
    (hzero : ∀ G : GraphObj, ∑ i : Fin m, α i * (homCount (H i).2 G.2 : ℚ) = 0) :
    ∀ i : Fin m, α i = 0 := by
  -- Step 1: Inclusion-exclusion lifts vanishing of `hom` to vanishing of `vsurj` on all `G`.
  have hvsurj_zero : ∀ G : GraphObj, ∑ i : Fin m, α i * (vsurjCount (H i).2 G.2 : ℚ) = 0 := by
    intro G
    have h1 : ∑ i : Fin m, α i * (vsurjCount (H i).2 G.2 : ℚ) =
        ∑ i : Fin m, α i *
          ∑ S : Finset (Fin G.1), ((-1 : ℤ) ^ (G.1 - S.card) : ℚ) *
            (homCount (H i).2 (inducedSubgraph G.2 S) : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hz := vsurjCount_eq_sum_induced (H i).2 G.2
      have hq : ((vsurjCount (H i).2 G.2 : ℤ) : ℚ) =
          ∑ S : Finset (Fin G.1), ((-1 : ℤ) ^ (G.1 - S.card) : ℚ) *
            (homCount (H i).2 (inducedSubgraph G.2 S) : ℚ) := by
        exact_mod_cast hz
      simpa using hq
    rw [h1]
    have h2 : ∑ i : Fin m, α i *
          ∑ S : Finset (Fin G.1), ((-1 : ℤ) ^ (G.1 - S.card) : ℚ) *
            (homCount (H i).2 (inducedSubgraph G.2 S) : ℚ) =
        ∑ S : Finset (Fin G.1), ((-1 : ℤ) ^ (G.1 - S.card) : ℚ) *
          ∑ i : Fin m, α i * (homCount (H i).2 (inducedSubgraph G.2 S) : ℚ) := by
      trans ∑ i : Fin m, ∑ S : Finset (Fin G.1),
          ((-1 : ℤ) ^ (G.1 - S.card) : ℚ) * (α i * (homCount (H i).2 (inducedSubgraph G.2 S) : ℚ))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    rw [h2]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [hzero ⟨S.card, inducedSubgraph G.2 S⟩, mul_zero]
  -- Step 2: Suppose the support `supp = {i | α i ≠ 0}` is nonempty. Pick `j ∈ supp` maximizing
  -- `(H j).1` and, among those, minimizing `dirEdgeCount (H j).2`.
  by_contra hne
  push Not at hne
  let supp : Finset (Fin m) := Finset.univ.filter fun i => α i ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hne
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨j₁, hj₁, hmaxV⟩ := Finset.exists_max_image supp (fun i => (H i).1) hsupp_ne
  let topV : Finset (Fin m) := supp.filter fun i => (H i).1 = (H j₁).1
  have htopV_ne : topV.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, rfl⟩⟩
  obtain ⟨j, hj_top, hminE⟩ :=
    Finset.exists_min_image topV (fun i => dirEdgeCount (H i).2) htopV_ne
  have hj_supp : j ∈ supp := (Finset.mem_filter.mp hj_top).1
  have hj_V : (H j).1 = (H j₁).1 := (Finset.mem_filter.mp hj_top).2
  have hj_nz : α j ≠ 0 := (Finset.mem_filter.mp hj_supp).2
  -- Evaluate `hvsurj_zero` at `G = H j`: ONLY term `i = j` survives!
  have honly : ∀ i : Fin m, i ≠ j → α i * (vsurjCount (H i).2 (H j).2 : ℚ) = 0 := by
    intro i hij
    by_cases hai : α i = 0
    · simp [hai]
    · have hi_supp : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩
      have hV_le : (H i).1 ≤ (H j).1 := by rw [hj_V]; exact hmaxV i hi_supp
      have hv0 : vsurjCount (H i).2 (H j).2 = 0 := by
        unfold vsurjCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro f _ ⟨hhom, hsurj⟩
        obtain ⟨hV_ge, hE_imp⟩ := vsurj_structural_lemma (H i).2 (H j).2 f hhom hsurj
        have hV_eq : (H i).1 = (H j).1 := le_antisymm hV_le hV_ge
        have hi_top : i ∈ topV := Finset.mem_filter.mpr ⟨hi_supp, hV_eq.trans hj_V⟩
        have hE_ge : dirEdgeCount (H j).2 ≤ dirEdgeCount (H i).2 := hminE i hi_top
        obtain ⟨hE_le, hiso⟩ := hE_imp hV_eq
        exact hnoniso i j hij (hiso (le_antisymm hE_le hE_ge))
      simp [hv0]
  have hsum_j := hvsurj_zero (H j)
  rw [Finset.sum_eq_single j (fun i _ hij => honly i hij)
    (fun h => absurd (Finset.mem_univ j) h)] at hsum_j
  have hpos : (vsurjCount (H j).2 (H j).2 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (vsurjCount_self_pos (H j).2))
  exact mul_ne_zero hj_nz hpos hsum_j

/-- **Existence of an Invertible Lovász Witness Matrix (`Lovász '67`, `CDM '17`):**
For any finite pairwise non-isomorphic family `H : Fin m → GraphObj`, there exist `m` witness
graphs `W : Fin m → GraphObj` such that the `m × m` matrix `L_{j, i} = hom(H_i, W_j)` is
nonsingular (`L.det ≠ 0`). -/
theorem lovasz_exists_nonsingular_witness_family {m : ℕ} (H : Fin m → GraphObj)
    (hnoniso : ∀ i j : Fin m, i ≠ j → ¬ GraphIso (H i).2 (H j).2) :
    ∃ W : Fin m → GraphObj,
      (Matrix.of fun j i : Fin m => (homCount (H i).2 (W j).2 : ℚ)).det ≠ 0 := by
  let vec : GraphObj → (Fin m → ℚ) := fun G i => (homCount (H i).2 G.2 : ℚ)
  -- Build by induction on `k ≤ m` a tuple of `k` witness graphs whose `vec`s are `ℚ`-linearly
  -- independent.
  have hstep : ∀ k ≤ m, ∃ ws : Fin k → GraphObj, LinearIndependent ℚ (fun j : Fin k => vec (ws j)) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨fun j => j.elim0, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g _ j; exact j.elim0
    | succ k ih =>
        obtain ⟨ws, hli⟩ := ih (by omega)
        -- Span of `{vec (ws j)}` has dimension `k < m`, so some `vec G` lies outside it!
        let S : Submodule ℚ (Fin m → ℚ) := Submodule.span ℚ (Set.range fun j : Fin k => vec (ws j))
        have hS_ne_top : S ≠ ⊤ := by
          intro htop
          have hfin : Module.finrank ℚ S = Module.finrank ℚ (Fin m → ℚ) := by
            rw [htop, finrank_top]
          have hle : Module.finrank ℚ S ≤ k := by
            have h1 := finrank_span_le_card (R := ℚ) (Set.range fun j : Fin k => vec (ws j))
            have h2 : (Set.range fun j : Fin k => vec (ws j)).toFinset.card ≤ k := by
              calc (Set.range fun j : Fin k => vec (ws j)).toFinset.card
                  = (Finset.univ.image fun j : Fin k => vec (ws j)).card := by
                      congr 1; ext v; simp
                _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
                _ = k := Fintype.card_fin k
            exact h1.trans h2
          simp [Module.finrank_pi_fintype] at hfin
          omega
        -- By `Submodule.exists_le_ker_of_lt_top` (or finite dual), there is a nonzero functional
        -- `φ : (Fin m → ℚ) →ₗ[ℚ] ℚ` vanishing on `S`.
        have hex_out : ∃ G : GraphObj, vec G ∉ S := by
          by_contra hall
          push Not at hall
          obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hS_ne_top)
          let α : Fin m → ℚ := fun i => φ (Pi.single i 1)
          have hφ_eval : ∀ v : Fin m → ℚ, φ v = ∑ i : Fin m, α i * v i := by
            intro v
            conv_lhs => rw [← Finset.univ_sum_single v]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hs : Pi.single i (v i) = v i • Pi.single i (1 : ℚ) := by
              ext j; by_cases h : j = i <;> simp [h]
            rw [hs, map_smul, smul_eq_mul, mul_comm]
          have hα_zero : ∀ i : Fin m, α i = 0 :=
            lovasz_hom_linear_independence H hnoniso α fun G => by
              rw [← hφ_eval (vec G)]
              exact hφ_ker (hall G)
          apply hφ_ne
          exact LinearMap.ext fun v => by rw [hφ_eval v]; simp [hα_zero]
        obtain ⟨Gnew, hGnew⟩ := hex_out
        let ws' : Fin (k + 1) → GraphObj := Fin.snoc ws Gnew
        refine ⟨ws', ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsplit : ∑ j : Fin (k + 1), g j • vec (ws' j) =
            (∑ j : Fin k, g j.castSucc • vec (ws j)) + g (Fin.last k) • vec Gnew := by
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by simp [ws']
          · simp [ws']
        rw [hsplit] at hg
        have hglast : g (Fin.last k) = 0 := by
          by_contra hgnz
          have hmem : vec Gnew ∈ S := by
            have h1 : vec Gnew = (-(g (Fin.last k))⁻¹) • ∑ j : Fin k, g j.castSucc • vec (ws j) := by
              have h2 : g (Fin.last k) • vec Gnew = -∑ j : Fin k, g j.castSucc • vec (ws j) :=
                eq_neg_of_add_eq_zero_right hg
              rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ hgnz, one_smul]
            rw [h1]
            refine S.smul_mem _ (S.sum_mem fun j _ => S.smul_mem _ ?_)
            exact Submodule.subset_span ⟨j, rfl⟩
          exact hGnew hmem
        rw [hglast, zero_smul, add_zero] at hg
        have hrest := (Fintype.linearIndependent_iff.mp hli) (fun j => g j.castSucc) hg
        intro j
        refine Fin.lastCases hglast hrest j
  obtain ⟨W, hli⟩ := hstep m (le_refl m)
  refine ⟨W, ?_⟩
  let M : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.of fun j i : Fin m => (homCount (H i).2 (W j).2 : ℚ)
  let f : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) := Matrix.toLin' M.transpose
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    funext j
    refine (Fintype.linearIndependent_iff.mp hli) g ?_ j
    funext i
    have hi := congrFun hg i
    simpa [f, Matrix.toLin'_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, M, vec, mul_comm] using hi
  have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfinj
  let e : (Fin m → ℚ) ≃ₗ[ℚ] (Fin m → ℚ) := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  let N : Matrix (Fin m) (Fin m) ℚ := LinearMap.toMatrix' (e.symm : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ))
  have hNM : N * M.transpose = 1 := by
    have hcomp : (e.symm : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ)).comp f = LinearMap.id :=
      LinearMap.ext fun v => e.symm_apply_apply v
    have htm := congrArg LinearMap.toMatrix' hcomp
    simpa [N, f, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
      using htm
  have hdet1 : (N * M.transpose).det = 1 := by rw [hNM, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet1
  intro hdet0
  rw [hdet0, mul_zero] at hdet1
  exact zero_ne_one hdet1

/-- **CDM '17 Complexity Monotonicity (`CountTuringRed`):**
Given any pairwise non-isomorphic basis `H : Fin m → GraphObj`, rational coefficients `α : Fin m → ℚ`,
and a `ℕ`-valued counting problem `f : CountProblem GraphObj` equal to
`∑_j α_j · hom(H_j, G)` on all graphs `G`, for EVERY constituent `i` with `α i ≠ 0` there exists
an explicit `Val79CountingReductionCore.CountTuringRed` reducing `#Hom(H_i, ·)` to `f` using
EXACTLY `m` tensor-product queries `G × W_0, ..., G × W_{m-1}` of linear vertex-count size
`≤ (max_j |V(W_j)|) · |V(G)|`. -/
noncomputable def cdm17_complexity_monotonicity_countTuringRed {m : ℕ}
    (H : Fin m → GraphObj)
    (hnoniso : ∀ i j : Fin m, i ≠ j → ¬ GraphIso (H i).2 (H j).2)
    (α : Fin m → ℚ) (f : CountProblem GraphObj)
    (hf : ∀ G : GraphObj, (f G : ℚ) = ∑ j : Fin m, α j * (homCount (H j).2 G.2 : ℚ))
    (i₀ : Fin m) (hα : α i₀ ≠ 0) :
    CountTuringRed graphObjSize graphObjSize (fun G => homCount (H i₀).2 G.2) f := by
  classical
  let W : Fin m → GraphObj := Classical.choose (lovasz_exists_nonsingular_witness_family H hnoniso)
  have hdet : (Matrix.of fun j i : Fin m => (homCount (H i).2 (W j).2 : ℚ)).det ≠ 0 :=
    Classical.choose_spec (lovasz_exists_nonsingular_witness_family H hnoniso)
  let L : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun j i => (homCount (H i).2 (W j).2 : ℚ)
  let Linv : Matrix (Fin m) (Fin m) ℚ := L⁻¹
  have hLinv_mul : Linv * L = 1 := Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hdet)
  let maxW : ℕ := (List.finRange m).foldl (fun acc j => max acc (W j).1) 0
  have hW_le : ∀ j : Fin m, (W j).1 ≤ maxW := by
    intro j
    have hfold : ∀ (xs : List (Fin m)) (init : ℕ),
        (∀ x ∈ xs, (W x).1 ≤ xs.foldl (fun acc y => max acc (W y).1) init) := by
      intro xs
      induction xs with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
          intro init z hz
          have hmono : ∀ (ys : List (Fin m)) (a : ℕ),
              a ≤ ys.foldl (fun acc y => max acc (W y).1) a := by
            intro ys; induction ys with
            | nil => intro a; exact le_refl a
            | cons y ys ihy => intro a; exact (Nat.le_max_left a _).trans (ihy _)
          dsimp only [List.foldl_cons]
          rcases List.mem_cons.mp hz with rfl | hxs
          · exact (Nat.le_max_right init _).trans (hmono xs _)
          · exact ih _ z hxs
    exact hfold (List.finRange m) 0 j (List.mem_finRange j)
  exact {
    queries := fun G => (List.finRange m).map fun j =>
      ⟨G.1 * (W j).1, tensorGraph G.2 (W j).2⟩
    eval := fun G oracle =>
      let y : Fin m → ℚ := fun j => (oracle ⟨G.1 * (W j).1, tensorGraph G.2 (W j).2⟩ : ℚ)
      let x_i0 : ℚ := (α i₀)⁻¹ * (∑ j : Fin m, Linv i₀ j * y j)
      x_i0.num.toNat
    local_eval := fun G o₁ o₂ ho => by
      dsimp only
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hq : (⟨G.1 * (W j).1, tensorGraph G.2 (W j).2⟩ : GraphObj) ∈
          (List.finRange m).map (fun j => (⟨G.1 * (W j).1, tensorGraph G.2 (W j).2⟩ : GraphObj)) :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      rw [ho _ hq]
    correct := fun G => by
      dsimp only
      let x : Fin m → ℚ := fun i => α i * (homCount (H i).2 G.2 : ℚ)
      have hy : ∀ j : Fin m, (f ⟨G.1 * (W j).1, tensorGraph G.2 (W j).2⟩ : ℚ) =
          (L.mulVec x) j := fun j => by
        rw [hf ⟨G.1 * (W j).1, tensorGraph G.2 (W j).2⟩]
        simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, x]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [homCount_tensorGraph (H i).2 G.2 (W j).2]
        push_cast; ring
      have hrec : ∑ j : Fin m, Linv i₀ j * (f ⟨G.1 * (W j).1, tensorGraph G.2 (W j).2⟩ : ℚ) =
          x i₀ := by
        have h1 : ∑ j : Fin m, Linv i₀ j * (f ⟨G.1 * (W j).1, tensorGraph G.2 (W j).2⟩ : ℚ) =
            (Linv.mulVec (L.mulVec x)) i₀ := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hy j]; rfl
        rw [h1, Matrix.mulVec_mulVec, hLinv_mul, Matrix.one_mulVec]
      rw [hrec]
      dsimp only [x]
      rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
      simp
    qC := m
    qK := 0
    queries_len_le := fun G => by simp
    sC := maxW
    sK := 1
    query_size_le := fun G q hq => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      simp only [graphObjSize, pow_one]
      calc G.1 * (W j).1 ≤ G.1 * maxW := Nat.mul_le_mul_left G.1 (hW_le j)
        _ = maxW * G.1 := Nat.mul_comm _ _
        _ ≤ maxW * (G.1 + 2) := Nat.mul_le_mul_left maxW (by omega)
  }

/-- **CDM '17 Tensor-Power Vandermonde Uniqueness:**
If a single witness graph `F` distinguishes the basis graphs via pairwise distinct homomorphism
counts `v i = hom(H_i, F)`, then the `m` tensor-power evaluations `G × F^1, ..., G × F^m`
uniquely recover every scaled constituent `α i · hom(H_i, G)` via
`Val79CountingReductionCore.vandermonde_matrix_coeff_unique`. -/
theorem cdm17_vandermonde_tensor_power_interpolation {m : ℕ}
    (H : Fin m → GraphObj) (F : GraphObj)
    (hdist : Function.Injective fun i : Fin m => (homCount (H i).2 F.2 : ℚ))
    (hpos : ∀ i : Fin m, 0 < homCount (H i).2 F.2)
    (c₁ c₂ : Fin m → ℚ)
    (heq : ∀ t : Fin m,
      ∑ i : Fin m, c₁ i * ((homCount (H i).2 F.2 : ℚ) ^ (t.val + 1)) =
      ∑ i : Fin m, c₂ i * ((homCount (H i).2 F.2 : ℚ) ^ (t.val + 1))) :
    c₁ = c₂ := by
  let pts : Fin m → ℚ := fun i => (homCount (H i).2 F.2 : ℚ)
  let c₁' : Fin m → ℚ := fun i => c₁ i * pts i
  let c₂' : Fin m → ℚ := fun i => c₂ i * pts i
  have htrans : ∀ t : Fin m,
      ∑ i : Fin m, c₁' i * pts i ^ t.val = ∑ i : Fin m, c₂' i * pts i ^ t.val := by
    intro t
    have ht := heq t
    simpa [c₁', c₂', pts, pow_succ', mul_assoc] using ht
  -- Apply `Matrix.det_vandermonde_ne_zero_iff` / `vandermonde_matrix_coeff_unique` (for `m = d+1`).
  cases m with
  | zero => funext i; exact i.elim0
  | succ d =>
      have huniq : c₁' = c₂' := by
        let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (Matrix.vandermonde pts).transpose
        have hmul : V.mulVec c₁' = V.mulVec c₂' := by
          ext t
          simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
          simpa [mul_comm] using htrans t
        have hdet : V.det ≠ 0 := by
          dsimp only [V]
          rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
          exact hdist
        have hinv := congrArg (fun v => V⁻¹.mulVec v) hmul
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec, Matrix.one_mulVec] at hinv
        exact hinv
      funext i
      have hi := congrFun huniq i
      dsimp only [c₁', c₂'] at hi
      have hpt_nz : pts i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos i))
      exact mul_right_cancel₀ hpt_nz hi

/-! ### Choice-Free `decide` Witness: `det(L) = 384 ≠ 0` on `{K_2, P_3, K_3, P_4, C_4}` -/

/-- Complete graph `K_k` on `k` vertices. -/
def completeGraph (k : ℕ) : SimpleGraphSpec k where
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  irrefl u := by simp

/-- Path graph `P_k` on `k` vertices (`0 - 1 - ... - (k - 1)`). -/
def pathGraph (k : ℕ) : SimpleGraphSpec k where
  adj u v := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm u v := by simp [or_comm]
  irrefl u := by simp

/-- Cycle graph `C_k` (`k ≥ 3`) on `k` vertices. -/
def cycleGraph (k : ℕ) : SimpleGraphSpec k where
  adj u v :=
    decide (u ≠ v ∧ ((u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val))
  symm u v := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
  irrefl u := by simp

/-- Concrete `K_2` simple graph. -/
abbrev graphK2 : SimpleGraphSpec 2 := completeGraph 2

/-- Concrete `P_3` simple graph (`0 - 1 - 2`). -/
abbrev graphP3 : SimpleGraphSpec 3 := pathGraph 3

/-- Concrete `K_3` triangle simple graph. -/
abbrev graphK3 : SimpleGraphSpec 3 := completeGraph 3

/-- Concrete `P_4` simple graph (`0 - 1 - 2 - 3`). -/
abbrev graphP4 : SimpleGraphSpec 4 := pathGraph 4

/-- Concrete `C_4` 4-cycle simple graph (`0 - 1 - 2 - 3 - 0`). -/
abbrev graphC4 : SimpleGraphSpec 4 := cycleGraph 4

/-- Fast executable homomorphism counter `homCountExec H G` by recursive list enumeration over
vertex assignments, proved equal to `homCount H G`. -/
def homCountExec {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) : ℕ :=
  let rec go : (k : ℕ) → (k ≤ a) → List (Fin b) → ℕ
    | 0, _, chosen =>
        -- Check all edges among `chosen` (indexed from `0` to `a - 1`).
        let ok := (List.finRange a).all fun u =>
          (List.finRange a).all fun v =>
            !H.adj u v ||
            match chosen[u.val]?, chosen[v.val]? with
            | some cu, some cv => G.adj cu cv
            | _, _ => false
        if ok then 1 else 0
    | k + 1, hk, chosen =>
        ((List.finRange b).map fun c => go k (by omega) (c :: chosen)).sum
  go a (le_refl a) []

private theorem homCountExec_go_eq {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
    ∀ (k : ℕ) (hk : k ≤ a) (chosen : List (Fin b)), chosen.length = a - k →
      homCountExec.go H G k hk chosen =
        (Finset.univ.filter fun f : Fin a → Fin b =>
          IsHom H G f ∧ ∀ i : Fin a, k ≤ i.val →
            chosen[i.val - k]? = some (f i)).card
  | 0, hk, chosen, hlen => by
      dsimp only [homCountExec.go]
      have hlen_a : chosen.length = a := by omega
      let f₀ : Fin a → Fin b := fun i => chosen[i.val]'(by omega)
      have hmatch : ∀ f : Fin a → Fin b,
          (∀ i : Fin a, 0 ≤ i.val → chosen[i.val - 0]? = some (f i)) ↔ f = f₀ := by
        intro f
        constructor
        · intro h; funext i
          have hi := h i (Nat.zero_le _)
          simp only [Nat.sub_zero, List.getElem?_eq_getElem (by omega : i.val < chosen.length),
            Option.some.injEq] at hi
          exact hi.symm
        · rintro rfl i _
          simp [f₀, List.getElem?_eq_getElem (by omega : i.val < chosen.length)]
      have hok_iff :
          ((List.finRange a).all fun u => (List.finRange a).all fun v =>
            !H.adj u v || match chosen[u.val]?, chosen[v.val]? with
              | some cu, some cv => G.adj cu cv | _, _ => false) = true ↔ IsHom H G f₀ := by
        simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
          Bool.not_eq_true']
        constructor
        · intro h u v huv
          have h1 := h u v
          rw [huv] at h1
          simp only [Bool.true_eq_false, false_or,
            List.getElem?_eq_getElem (by omega : u.val < chosen.length),
            List.getElem?_eq_getElem (by omega : v.val < chosen.length)] at h1
          exact h1
        · intro h u v
          cases huv : H.adj u v with
          | false => left; rfl
          | true =>
              right
              simp only [List.getElem?_eq_getElem (by omega : u.val < chosen.length),
                List.getElem?_eq_getElem (by omega : v.val < chosen.length)]
              exact h u v huv
      by_cases hhom : IsHom H G f₀
      · simp only [hok_iff.mpr hhom, ↓reduceIte]
        have hsing : (Finset.univ.filter fun f : Fin a → Fin b =>
            IsHom H G f ∧ ∀ i : Fin a, 0 ≤ i.val → chosen[i.val - 0]? = some (f i)) = {f₀} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmatch]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hhom, h⟩⟩
        rw [hsing, Finset.card_singleton]
      · have hokf : ((List.finRange a).all fun u => (List.finRange a).all fun v =>
            !H.adj u v || match chosen[u.val]?, chosen[v.val]? with
              | some cu, some cv => G.adj cu cv | _, _ => false) = false :=
          Bool.eq_false_iff.mpr fun ht => hhom (hok_iff.mp ht)
        simp only [hokf, Bool.false_eq_true, ↓reduceIte]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro f _ ⟨hf, heq⟩
        rw [hmatch] at heq
        exact hhom (heq ▸ hf)
  | k + 1, hk, chosen, hlen => by
      dsimp only [homCountExec.go]
      have hrec : ∀ c : Fin b, homCountExec.go H G k (by omega) (c :: chosen) =
          (Finset.univ.filter fun f : Fin a → Fin b =>
            IsHom H G f ∧ f ⟨k, by omega⟩ = c ∧
            ∀ i : Fin a, k + 1 ≤ i.val → chosen[i.val - (k + 1)]? = some (f i)).card := by
        intro c
        rw [homCountExec_go_eq H G k (by omega) (c :: chosen) (by simp [hlen]; omega)]
        congr 1; ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => ?_
        constructor
        · intro h
          refine ⟨?_, fun i hi => ?_⟩
          · have hk0 := h ⟨k, by omega⟩ (le_refl k)
            simp at hk0; exact hk0.symm
          · have hi' := h i (by omega)
            have hsub : i.val - k = (i.val - (k + 1)) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ] at hi'
            exact hi'
        · rintro ⟨hfk, hrest⟩ i hi
          by_cases hik : i.val = k
          · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik
            rw [hi_eq]; simp [hfk]
          · have hsub : i.val - k = (i.val - (k + 1)) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ]
            exact hrest i (by omega)
      have hsum_list : ((List.finRange b).map fun c => homCountExec.go H G k (by omega) (c :: chosen)).sum =
          ∑ c : Fin b, (Finset.univ.filter fun f : Fin a → Fin b =>
            IsHom H G f ∧ f ⟨k, by omega⟩ = c ∧
            ∀ i : Fin a, k + 1 ≤ i.val → chosen[i.val - (k + 1)]? = some (f i)).card := by
        rw [Fin.sum_univ_def]
        exact congrArg List.sum (List.map_congr_left fun c _ => hrec c)
      rw [hsum_list]
      symm
      rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin a → Fin b => f ⟨k, by omega⟩)
        (t := (Finset.univ : Finset (Fin b))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto

/-- **Exact Agreement:** `homCountExec H G = homCount H G` for all simple graphs `H, G`. -/
theorem homCountExec_eq_homCount {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
    homCountExec H G = homCount H G := by
  unfold homCountExec homCount
  rw [homCountExec_go_eq H G a (le_refl a) [] (by simp)]
  congr 1; congr 1; ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _ i hi; omega

/-- The canonical 5-graph Lovász basis `{K_2, P_3, K_3, P_4, C_4}`. -/
def lovasz5Basis : Fin 5 → GraphObj
  | ⟨0, _⟩ => ⟨2, graphK2⟩
  | ⟨1, _⟩ => ⟨3, graphP3⟩
  | ⟨2, _⟩ => ⟨3, graphK3⟩
  | ⟨3, _⟩ => ⟨4, graphP4⟩
  | ⟨4, _⟩ => ⟨4, graphC4⟩

/-- The `5 × 5` Lovász homomorphism matrix `L_{i, j} = hom(H_i, H_j)` on `{K_2, P_3, K_3, P_4, C_4}`,
computed directly via `homCountExec`. -/
def lovasz5Matrix : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => (homCountExec (lovasz5Basis i).2 (lovasz5Basis j).2 : ℤ)

/-- Every entry of `lovasz5Matrix` equals the mathematical homomorphism count `homCount`. -/
theorem lovasz5Matrix_entry_eq_homCount (i j : Fin 5) :
    lovasz5Matrix i j = (homCount (lovasz5Basis i).2 (lovasz5Basis j).2 : ℤ) := by
  simp [lovasz5Matrix, homCountExec_eq_homCount]

/-- Explicit exact values of the `5 × 5` Lovász matrix on `{K_2, P_3, K_3, P_4, C_4}` verified
choice-free by `decide`. -/
theorem lovasz5Matrix_explicit :
    lovasz5Matrix =
      !![2, 4,  6,  6,  8;
         2, 6, 12, 10, 16;
         0, 0,  6,  0,  0;
         2, 8, 24, 16, 32;
         2, 8, 18, 14, 32] := by
  decide

/-- **Choice-Free Witness (`Lovász '67`, `CDM '17`):**
The `5 × 5` homomorphism matrix on `{K_2, P_3, K_3, P_4, C_4}` has exact determinant
**`det(L) = 384 ≠ 0`**. -/
theorem lovasz5Matrix_det_eq_384 : lovasz5Matrix.det = 384 := by
  rw [lovasz5Matrix_explicit]
  rw [Matrix.det_succ_row _ 2]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.head_fin_const, Matrix.det_succ_row_zero,
    Matrix.det_fin_three, Fin.sum_univ_four, Matrix.submatrix_apply]
  decide

/-- Nonsingularity of the `5 × 5` Lovász homomorphism matrix (`det(L) = 384 ≠ 0`). -/
theorem lovasz5Matrix_det_ne_zero : lovasz5Matrix.det ≠ 0 := by
  rw [lovasz5Matrix_det_eq_384]
  decide

end PNP.HomomorphismBasisMobiusCore
