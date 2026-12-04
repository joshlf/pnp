/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Luks82PermutationGroupTowerCore

/-!
# Luks (1982) Group-Theoretic Color-Isomorphism & String-Isomorphism Engine (`ColorIso`)

This module formalizes Eugene M. Luks's group-theoretic divide-and-conquer color-isomorphism
algorithm (*Journal of Computer and System Sciences* 25(1):42–65, 1982,
`doi:10.1016/0022-0000(82)90009-5`; *FOCS 1980*, pp. 42–49, `doi:10.1109/sfcs.1980.24`):

1. **Color-Isomorphism Cosets (`colorIsoOn`, `colorIsoCoset`) & Automorphism Subgroups (`colorAut`):**
   - For a permutation group `G ≤ Equiv.Perm (Fin n)`, a `G`-invariant domain `B : Finset (Fin n)`,
     and colorings `x, y : Fin n → C`, defines `Iso_G(x, y) = {g ∈ G | ∀ i ∈ B, x (g i) = y i}`
     (alongside the inverse-convention bridge `colorIsoInv` with `x (g⁻¹ i) = y i`).
   - Proves the **Coset-Structure Theorem (`colorIso_is_coset`, `colorIsoCoset_is_left_coset`):**
     `Iso_G(x, y)` is either empty or a coset of the color-automorphism subgroup `Aut_G`.
2. **Luks's Two Divide-and-Conquer Recurrences:**
   - **Intransitive / Orbit-Splitting Recurrence (`luks82_orbit_chain_recurrence`):**
     Splitting a `G`-invariant domain `B = B₁ ∪ B₂` solves `B₁` first and then `B₂` over the
     stabilizing subgroup `Aut_G(y)|_{B₁}` with zero branching.
   - **Transitive Imprimitive Block Recurrence (`luks82_block_imprimitivity_recurrence`):**
     Given a `G`-invariant block system `𝓑` on `B` with induced block-action homomorphism
     `φ : G →* Perm 𝓑` and block kernel `K = ker φ`, splits `Iso_{τ · G}(x, y)` into
     `|φ(G)| = [G : K]` coset calls on `K`, where `K` stabilizes every block `b ∈ 𝓑`, and merges
     nonempty cosets back into a single coset (`luks82_coset_union_merge`).
3. **Unconditional `2`-Group Index-`2` Block Splitting (`two_group_has_index_two_block_system`):**
   - Proves that every proper subgroup `S < G` of a finite `p`-group lies in a normal subgroup of
     index `p` (`isPGroup_exists_normal_index_prime_ge`).
   - Deduces unconditionally that every transitive finite `2`-group action on `B` (`|B| ≥ 2`)
     admits an index-`2` normal subgroup `K ◁ G` splitting `B = B₁ ⊔ B₂` into two equal-size
     `K`-invariant blocks of size `|B| / 2`, and that every primitive `2`-group has degree `2` and
     order `2` (`primitive_two_group_card_eq_two`).
4. **Luks's Class `Γ_d` (`InGammaD`) & Complete Closure Theory:**
   - Defines `InGammaD d G` as finite groups whose simple subquotients all embed into
     `Equiv.Perm (Fin d)`.
   - Proves unconditionally that every simple subquotient of `Equiv.Perm (Fin d)` embeds into
     `Equiv.Perm (Fin d)` (`simple_subquotient_perm_embeds`), yielding full closure of `Γ_d` under
     subgroups, homomorphic images, group extensions, finite products, and monotonicity in `d`,
     plus exact equivalence `InGammaD 2 G ↔ IsPGroup 2 G` (`inGammaD_two_iff_isTwoGroup`).
   - Proves every transitive finite group action on `|B| ≥ 2` admits a block system with a
     preprimitive quotient action (`transitive_has_primitive_block_system`).
5. **Verified Recursion Trees & Polynomial Call Bounds (`luks82_two_group_colorIso_poly` &
   `luks82_gammaD_colorIso_poly`):**
   - Defines kernel-checked Luks recursion trees `LuksColorIsoTree`, proves exact soundness and
     completeness (`LuksColorIsoTree.sound_and_complete`), proves **unconditionally** that every
     `2`-group `ColorIso` instance is solved in `≤ |B|²` leaves and `≤ 3 |B|²` nodes
     (`luks82_two_group_colorIso_poly`), and proves that under Babai–Cameron–Pálfy's primitive
     order bound `|P| ≤ m^c` (`PrimitiveGammaDOrderBound d c`, discharged unconditionally for
     `d = 2, c = 1`), every `Γ_d` instance is solved in `≤ |B|^{c+1}` leaves and `≤ 3 |B|^{c+1}`
     nodes (`luks82_gammaD_colorIso_poly`).
-/

set_option autoImplicit false

namespace PNP.Luks82BoundedDegreeColorIsoCore

open scoped Classical
open PNP.Luks82PermutationGroupTowerCore

/-! ## Section 1: `G`-Invariant Domains, Color Automorphisms, and Coset Structure -/

/-- A subset `B : Finset (Fin n)` is invariant under `G ≤ Equiv.Perm (Fin n)` if every `g ∈ G`
maps `B` into `B`. -/
def IsDomainInvariant {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Fin n)) : Prop :=
  ∀ g ∈ G, ∀ i ∈ B, g i ∈ B

/-- Invariance of `B` under `G` implies `g⁻¹ i ∈ B` for every `g ∈ G` and `i ∈ B`. -/
theorem IsDomainInvariant.inv_mem {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    {i : Fin n} (hi : i ∈ B) :
    g⁻¹ i ∈ B :=
  hB g⁻¹ (G.inv_mem hg) i hi

/-- Membership in a `G`-invariant domain is preserved by every `g ∈ G`. -/
theorem IsDomainInvariant.apply_mem_iff {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    (i : Fin n) :
    g i ∈ B ↔ i ∈ B := by
  constructor
  · intro hgi
    have := hB.inv_mem hg hgi
    simpa [Equiv.Perm.inv_def] using this
  · exact hB g hg i

/-- `Finset.univ` is invariant under every permutation group. -/
theorem isDomainInvariant_univ {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    IsDomainInvariant G Finset.univ :=
  fun _ _ _ _ => Finset.mem_univ _

/-- `G`-invariance passes to any subgroup `H ≤ G`. -/
theorem IsDomainInvariant.subgroup {n : ℕ} {G H : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (hHG : H ≤ G) :
    IsDomainInvariant H B :=
  fun g hg => hB g (hHG hg)

/-- The union of two `G`-invariant domains is `G`-invariant. -/
theorem IsDomainInvariant.union {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B₁ B₂ : Finset (Fin n)} (h₁ : IsDomainInvariant G B₁) (h₂ : IsDomainInvariant G B₂) :
    IsDomainInvariant G (B₁ ∪ B₂) := by
  intro g hg i hi
  rcases Finset.mem_union.mp hi with hi₁ | hi₂
  · exact Finset.mem_union_left B₂ (h₁ g hg i hi₁)
  · exact Finset.mem_union_right B₁ (h₂ g hg i hi₂)

/-- The set difference of two `G`-invariant domains is `G`-invariant. -/
theorem IsDomainInvariant.sdiff {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B B₁ : Finset (Fin n)} (hB : IsDomainInvariant G B) (hB₁ : IsDomainInvariant G B₁) :
    IsDomainInvariant G (B \ B₁) := by
  intro g hg i hi
  obtain ⟨hiB, hiB₁⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_sdiff.mpr ⟨hB g hg i hiB, mt (hB₁.apply_mem_iff hg i).mp hiB₁⟩

/-- The set of color-isomorphism permutations `Iso_G(x, y)|_B = {g ∈ G | ∀ i ∈ B, x (g i) = y i}`
restricted to a domain `B`. -/
def colorIsoOn {n : ℕ} {C : Type*} (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Fin n))
    (x y : Fin n → C) : Set (Equiv.Perm (Fin n)) :=
  {g | g ∈ G ∧ ∀ i ∈ B, x (g i) = y i}

/-- Full-domain color-isomorphism set `Iso_G(x, y) = {g ∈ G | ∀ i, x (g i) = y i}`. -/
def colorIso {n : ℕ} {C : Type*} (G : Subgroup (Equiv.Perm (Fin n))) (x y : Fin n → C) :
    Set (Equiv.Perm (Fin n)) :=
  colorIsoOn G Finset.univ x y

/-- Inverse-action convention `Iso_G^inv(x, y)|_B = {g ∈ G | ∀ i ∈ B, x (g⁻¹ i) = y i}`. -/
def colorIsoInv {n : ℕ} {C : Type*} (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Fin n))
    (x y : Fin n → C) : Set (Equiv.Perm (Fin n)) :=
  {g | g ∈ G ∧ ∀ i ∈ B, x (g⁻¹ i) = y i}

/-- Exact equivalence between the inverse-action convention `x (g⁻¹ i) = y i` and the forward
convention `x (g i) = y i` on any `G`-invariant domain `B`. -/
theorem mem_colorIsoInv_iff {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (x y : Fin n → C) (g : Equiv.Perm (Fin n)) :
    g ∈ colorIsoInv G B x y ↔ g⁻¹ ∈ colorIsoOn G B x y := by
  simp only [colorIsoInv, colorIsoOn, Set.mem_ofPred_eq, Subgroup.inv_mem_iff]

/-- Swapping `x` and `y` translates `colorIsoInv` directly into `colorIsoOn` on any `G`-invariant
domain `B`. -/
theorem mem_colorIsoInv_iff_swap {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (x y : Fin n → C) (g : Equiv.Perm (Fin n)) :
    g ∈ colorIsoInv G B x y ↔ g ∈ colorIsoOn G B y x := by
  simp only [colorIsoInv, colorIsoOn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hg, hxy⟩
    refine ⟨hg, fun i hi => ?_⟩
    have hgi : g i ∈ B := hB g hg i hi
    have h := hxy (g i) hgi
    simpa [Equiv.Perm.inv_def] using h.symm
  · rintro ⟨hg, hyx⟩
    refine ⟨hg, fun i hi => ?_⟩
    have hgi : g⁻¹ i ∈ B := hB.inv_mem hg hi
    have h := hyx (g⁻¹ i) hgi
    simpa [Equiv.Perm.inv_def] using h.symm

/-- The color-automorphism subgroup `Aut_G(x)|_B = {g ∈ G | ∀ i ∈ B, x (g i) = x i}` for a
`G`-invariant domain `B`. -/
def colorAut {n : ℕ} {C : Type*} (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Fin n))
    (hB : IsDomainInvariant G B) (x : Fin n → C) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | g ∈ G ∧ ∀ i ∈ B, x (g i) = x i}
  mul_mem' := by
    intro a b ha hb
    refine ⟨G.mul_mem ha.1 hb.1, fun i hi => ?_⟩
    rw [Equiv.Perm.mul_apply, ha.2 (b i) (hB b hb.1 i hi), hb.2 i hi]
  one_mem' := ⟨G.one_mem, fun _ _ => rfl⟩
  inv_mem' := by
    intro a ha
    refine ⟨G.inv_mem ha.1, fun i hi => ?_⟩
    have hinv : a⁻¹ i ∈ B := hB.inv_mem ha.1 hi
    have h := ha.2 (a⁻¹ i) hinv
    simpa [Equiv.Perm.inv_def] using h.symm

/-- Membership characterization for `colorAut G B hB x`. -/
@[simp]
theorem mem_colorAut_iff {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (x : Fin n → C) (g : Equiv.Perm (Fin n)) :
    g ∈ colorAut G B hB x ↔ g ∈ G ∧ ∀ i ∈ B, x (g i) = x i :=
  Iff.rfl

/-- `colorAut G B hB x` is a subgroup of `G`. -/
theorem colorAut_le {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (x : Fin n → C) :
    colorAut G B hB x ≤ G :=
  fun _ hg => hg.1

/-- `B` remains invariant under `colorAut G B hB x`. -/
theorem colorAut_domainInvariant {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (x : Fin n → C) :
    IsDomainInvariant (colorAut G B hB x) B :=
  hB.subgroup (colorAut_le hB x)

/-- The underlying set of `colorAut G B hB x` coincides with `colorIsoOn G B x x`. -/
theorem colorAut_coe_eq_colorIsoOn {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (x : Fin n → C) :
    (colorAut G B hB x : Set (Equiv.Perm (Fin n))) = colorIsoOn G B x x :=
  rfl

/-- Color-isomorphism coset restricted to a left coset `τ · G`:
`Iso_{τ · G}(x, y)|_B = {τ * g | g ∈ G ∧ ∀ i ∈ B, x ((τ * g) i) = y i}`. -/
def colorIsoCoset {n : ℕ} {C : Type*} (G : Subgroup (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) (x y : Fin n → C) :
    Set (Equiv.Perm (Fin n)) :=
  {π | ∃ g ∈ G, π = τ * g ∧ ∀ i ∈ B, x (π i) = y i}

/-- For `τ = 1`, `colorIsoCoset G 1 B x y` is `colorIsoOn G B x y`. -/
@[simp]
theorem colorIsoCoset_one {n : ℕ} {C : Type*} (G : Subgroup (Equiv.Perm (Fin n)))
    (B : Finset (Fin n)) (x y : Fin n → C) :
    colorIsoCoset G 1 B x y = colorIsoOn G B x y := by
  ext π
  simp [colorIsoCoset, colorIsoOn]

/-- Shifting `x` by `τ` translates `colorIsoCoset` to `colorIsoOn`. -/
theorem colorIsoCoset_eq_image {n : ℕ} {C : Type*} (G : Subgroup (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) (x y : Fin n → C) :
    colorIsoCoset G τ B x y = (fun g => τ * g) '' colorIsoOn G B (x ∘ τ) y := by
  ext π
  simp only [colorIsoCoset, Set.mem_ofPred_eq, Set.mem_image, colorIsoOn, Function.comp_apply]
  constructor
  · rintro ⟨g, hg, rfl, hxy⟩
    exact ⟨g, ⟨hg, fun i hi => by simpa [Equiv.Perm.mul_apply] using hxy i hi⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hxy⟩, rfl⟩
    exact ⟨g, hg, rfl, fun i hi => by simpa [Equiv.Perm.mul_apply] using hxy i hi⟩

/-- **Coset-Structure Lemma (Right-Coset Form):** On any `G`-invariant domain `B`, `Iso_G(x, y)`
is either empty or a right coset `Aut_G(x) · σ` of the color-automorphism subgroup `Aut_G(x)`. -/
theorem colorIso_is_coset {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (x y : Fin n → C) :
    colorIsoOn G B x y = ∅ ∨
      ∃ σ ∈ colorIsoOn G B x y,
        colorIsoOn G B x y = {g | ∃ h ∈ colorAut G B hB x, g = h * σ} := by
  by_cases hne : (colorIsoOn G B x y).Nonempty
  · right
    obtain ⟨σ, hσ⟩ := hne
    refine ⟨σ, hσ, ?_⟩
    ext g
    simp only [colorIsoOn, Set.mem_ofPred_eq, mem_colorAut_iff]
    constructor
    · rintro ⟨hg, hgxy⟩
      refine ⟨g * σ⁻¹, ⟨G.mul_mem hg (G.inv_mem hσ.1), fun j hj => ?_⟩, by group⟩
      have hσj : σ⁻¹ j ∈ B := hB.inv_mem hσ.1 hj
      rw [Equiv.Perm.mul_apply, hgxy (σ⁻¹ j) hσj, ← hσ.2 (σ⁻¹ j) hσj]
      simp [Equiv.Perm.inv_def]
    · rintro ⟨h, ⟨hh, hhx⟩, rfl⟩
      refine ⟨G.mul_mem hh hσ.1, fun i hi => ?_⟩
      rw [Equiv.Perm.mul_apply, hhx (σ i) (hB σ hσ.1 i hi), hσ.2 i hi]
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- **Coset-Structure Lemma (Left-Coset Form for `colorIsoCoset`):** For any `G`-invariant `B`,
`τ`, and witness `σ ∈ colorIsoCoset G τ B x y`, the solution set is the exact left coset
`σ · Aut_G(y)|_B`. -/
theorem colorIsoCoset_eq_left_coset {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (τ : Equiv.Perm (Fin n)) (x y : Fin n → C)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ colorIsoCoset G τ B x y) :
    colorIsoCoset G τ B x y = {π | ∃ h ∈ colorAut G B hB y, π = σ * h} := by
  obtain ⟨g₀, hg₀, rfl, hσxy⟩ := hσ
  ext π
  simp only [colorIsoCoset, Set.mem_ofPred_eq, mem_colorAut_iff]
  constructor
  · rintro ⟨g, hg, rfl, hxy⟩
    refine ⟨g₀⁻¹ * g, ⟨G.mul_mem (G.inv_mem hg₀) hg, fun i hi => ?_⟩, by group⟩
    have hgi : (g₀⁻¹ * g) i ∈ B := hB (g₀⁻¹ * g) (G.mul_mem (G.inv_mem hg₀) hg) i hi
    calc
      y ((g₀⁻¹ * g) i) = x ((τ * g₀) ((g₀⁻¹ * g) i)) := (hσxy _ hgi).symm
      _ = x ((τ * g) i) := by
          have hmul : (τ * g₀) * (g₀⁻¹ * g) = τ * g := by group
          rw [← Equiv.Perm.mul_apply, hmul]
      _ = y i := hxy i hi
  · rintro ⟨h, ⟨hh, hhy⟩, rfl⟩
    refine ⟨g₀ * h, G.mul_mem hg₀ hh, by group, fun i hi => ?_⟩
    rw [Equiv.Perm.mul_apply, hσxy (h i) (hB h hh i hi), hhy i hi]

/-- Dichotomy for `colorIsoCoset`: either empty or a left coset `σ · Aut_G(y)|_B`. -/
theorem colorIsoCoset_is_left_coset {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (τ : Equiv.Perm (Fin n)) (x y : Fin n → C) :
    colorIsoCoset G τ B x y = ∅ ∨
      ∃ σ ∈ colorIsoCoset G τ B x y,
        colorIsoCoset G τ B x y = {π | ∃ h ∈ colorAut G B hB y, π = σ * h} := by
  by_cases hne : (colorIsoCoset G τ B x y).Nonempty
  · obtain ⟨σ, hσ⟩ := hne
    exact Or.inr ⟨σ, hσ, colorIsoCoset_eq_left_coset hB τ x y hσ⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-! ## Section 2: Luks's Two Divide-and-Conquer Recurrences -/

/-- **Luks (1982) Intransitive / Orbit-Chain Recurrence (Empty Branch):** If `B₁` already has no
color isomorphism in `τ · G`, then `B₁ ∪ B₂` has none either. -/
theorem luks82_orbit_chain_empty {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B₁ B₂ : Finset (Fin n)} (τ : Equiv.Perm (Fin n)) (x y : Fin n → C)
    (h1 : colorIsoCoset G τ B₁ x y = ∅) :
    colorIsoCoset G τ (B₁ ∪ B₂) x y = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem] at h1 ⊢
  intro π hπ
  obtain ⟨g, hg, rfl, hxy⟩ := hπ
  exact h1 (τ * g) ⟨g, hg, rfl, fun i hi => hxy i (Finset.mem_union_left B₂ hi)⟩

/-- **Luks (1982) Intransitive / Orbit-Chain Recurrence (Sequential Composition):**
If `B₁` and `B₂` are `G`-invariant and `σ₁ ∈ Iso_{τ · G}(x, y)|_{B₁}`, then
`Iso_{τ · G}(x, y)|_{B₁ ∪ B₂} = Iso_{σ₁ · Aut_G(y)|_{B₁}}(x, y)|_{B₂}` — solving `B₁` then `B₂`
sequentially with zero branching. -/
theorem luks82_orbit_chain_recurrence {n : ℕ} {C : Type*} {G : Subgroup (Equiv.Perm (Fin n))}
    {B₁ B₂ : Finset (Fin n)} (hB₁ : IsDomainInvariant G B₁) (τ : Equiv.Perm (Fin n))
    (x y : Fin n → C) {σ₁ : Equiv.Perm (Fin n)}
    (hσ₁ : σ₁ ∈ colorIsoCoset G τ B₁ x y) :
    colorIsoCoset G τ (B₁ ∪ B₂) x y =
      colorIsoCoset (colorAut G B₁ hB₁ y) σ₁ B₂ x y := by
  have hcoset := colorIsoCoset_eq_left_coset hB₁ τ x y hσ₁
  ext π
  constructor
  · intro hπ
    have hπ₁ : π ∈ colorIsoCoset G τ B₁ x y := by
      obtain ⟨g, hg, rfl, hxy⟩ := hπ
      exact ⟨g, hg, rfl, fun i hi => hxy i (Finset.mem_union_left B₂ hi)⟩
    rw [hcoset] at hπ₁
    obtain ⟨h, hh, rfl⟩ := hπ₁
    obtain ⟨_, _, _, hxy⟩ := hπ
    exact ⟨h, hh, rfl, fun i hi => hxy i (Finset.mem_union_right B₁ hi)⟩
  · rintro ⟨h, hh, rfl, hxy₂⟩
    have hπ₁ : σ₁ * h ∈ colorIsoCoset G τ B₁ x y := by
      rw [hcoset]
      exact ⟨h, hh, rfl⟩
    obtain ⟨g, hg, heq, hxy₁⟩ := hπ₁
    refine ⟨g, hg, heq, fun i hi => ?_⟩
    rcases Finset.mem_union.mp hi with hi₁ | hi₂
    · exact hxy₁ i hi₁
    · exact hxy₂ i hi₂

/-- Right-coset form of the orbit-chain recurrence at `τ = 1`:
`Iso_G(x, y)|_{B₁ ∪ B₂} = (· * σ₁) '' Iso_{Aut_G(x)|_{B₁}}(x, y ∘ σ₁⁻¹)|_{B₂}`. -/
theorem luks82_orbit_chain_recurrence_right {n : ℕ} {C : Type*}
    {G : Subgroup (Equiv.Perm (Fin n))} {B₁ B₂ : Finset (Fin n)}
    (hB₁ : IsDomainInvariant G B₁) (hB₂ : IsDomainInvariant G B₂) (x y : Fin n → C)
    {σ₁ : Equiv.Perm (Fin n)} (hσ₁ : σ₁ ∈ colorIsoOn G B₁ x y) :
    colorIsoOn G (B₁ ∪ B₂) x y =
      (fun h => h * σ₁) '' colorIsoOn (colorAut G B₁ hB₁ x) B₂ x (fun i => y (σ₁⁻¹ i)) := by
  ext g
  simp only [colorIsoOn, Set.mem_ofPred_eq, Set.mem_image, mem_colorAut_iff]
  constructor
  · rintro ⟨hg, hxy⟩
    refine ⟨g * σ₁⁻¹, ⟨⟨G.mul_mem hg (G.inv_mem hσ₁.1), fun j hj => ?_⟩, fun j hj => ?_⟩, by group⟩
    · have hσj : σ₁⁻¹ j ∈ B₁ := hB₁.inv_mem hσ₁.1 hj
      rw [Equiv.Perm.mul_apply, hxy (σ₁⁻¹ j) (Finset.mem_union_left B₂ hσj), ← hσ₁.2 (σ₁⁻¹ j) hσj]
      simp [Equiv.Perm.inv_def]
    · have hσj : σ₁⁻¹ j ∈ B₂ := hB₂.inv_mem hσ₁.1 hj
      rw [Equiv.Perm.mul_apply, hxy (σ₁⁻¹ j) (Finset.mem_union_right B₁ hσj)]
  · rintro ⟨h, ⟨⟨hh, hhx⟩, hh₂⟩, rfl⟩
    refine ⟨G.mul_mem hh hσ₁.1, fun i hi => ?_⟩
    rcases Finset.mem_union.mp hi with hi₁ | hi₂
    · rw [Equiv.Perm.mul_apply, hhx (σ₁ i) (hB₁ σ₁ hσ₁.1 i hi₁), hσ₁.2 i hi₁]
    · have hσi : σ₁ i ∈ B₂ := hB₂ σ₁ hσ₁.1 i hi₂
      have h := hh₂ (σ₁ i) hσi
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using h

/-- A `G`-invariant block system (imprimitivity partition) of a `G`-invariant domain `B`:
nonempty pairwise-disjoint blocks partitioning `B` that `G` permutes setwise. -/
structure BlockSystem {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Fin n)) where
  -- The finite family of blocks partitioning `B`.
  blocks : Finset (Finset (Fin n))
  -- Every block in the partition is nonempty.
  nonempty_block : ∀ b ∈ blocks, b.Nonempty
  -- Distinct blocks in the partition are disjoint.
  pairwise_disjoint : (blocks : Set (Finset (Fin n))).PairwiseDisjoint id
  -- The disjoint union of all blocks equals `B`.
  biUnion_eq : blocks.biUnion id = B
  -- Every `g ∈ G` sends each block `b ∈ blocks` to another block `b.image g ∈ blocks`.
  invariant : ∀ g ∈ G, ∀ b ∈ blocks, b.image g ∈ blocks

/-- The induced homomorphism `φ : G →* Equiv.Perm 𝓑.blocks` capturing the action of `G` on the
blocks of a `BlockSystem G B`. -/
noncomputable def blockActionHom {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (𝓑 : BlockSystem G B) :
    G →* Equiv.Perm {b : Finset (Fin n) // b ∈ 𝓑.blocks} where
  toFun := fun g =>
    { toFun := fun b => ⟨b.1.image g.1, 𝓑.invariant g.1 g.2 b.1 b.2⟩
      invFun := fun b => ⟨b.1.image (g.1⁻¹ : Equiv.Perm (Fin n)),
        𝓑.invariant g.1⁻¹ (G.inv_mem g.2) b.1 b.2⟩
      left_inv := fun b => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa [Equiv.Perm.inv_def] using hz
        · intro hx
          exact ⟨g.1 x, ⟨x, hx, rfl⟩, by simp [Equiv.Perm.inv_def]⟩
      right_inv := fun b => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa [Equiv.Perm.inv_def] using hz
        · intro hx
          exact ⟨g.1⁻¹ x, ⟨x, hx, rfl⟩, by simp [Equiv.Perm.inv_def]⟩ }
  map_one' := by
    apply Equiv.ext
    intro b
    apply Subtype.ext
    simp
  map_mul' := fun g₁ g₂ => by
    apply Equiv.ext
    rintro ⟨b, hb⟩
    apply Subtype.ext
    change (b.image (g₁.1 * g₂.1)) = (b.image g₂.1).image g₁.1
    ext x
    simp only [Finset.mem_image, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g₂.1 y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩

/-- The block kernel `K = ker (blockActionHom 𝓑) ≤ G` consisting of all elements of `G` fixing
every block `b ∈ 𝓑.blocks` setwise. -/
noncomputable def blockKernel {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {B : Finset (Fin n)}
    (𝓑 : BlockSystem G B) : Subgroup (Equiv.Perm (Fin n)) :=
  (blockActionHom 𝓑).ker.map G.subtype

/-- The block kernel is a subgroup of `G`. -/
theorem blockKernel_le {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {B : Finset (Fin n)}
    (𝓑 : BlockSystem G B) :
    blockKernel 𝓑 ≤ G := by
  rintro x ⟨g, _, rfl⟩
  exact g.2

/-- Membership characterization for `blockKernel 𝓑`: `g ∈ G` and `b.image g = b` for all `b`. -/
theorem mem_blockKernel_iff {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {B : Finset (Fin n)}
    (𝓑 : BlockSystem G B) (g : Equiv.Perm (Fin n)) :
    g ∈ blockKernel 𝓑 ↔ g ∈ G ∧ ∀ b ∈ 𝓑.blocks, b.image g = b := by
  simp only [blockKernel, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
  constructor
  · rintro ⟨⟨g', hg'⟩, hker, rfl⟩
    refine ⟨hg', fun b hb => ?_⟩
    have h := congrArg (fun p : Equiv.Perm {b : Finset (Fin n) // b ∈ 𝓑.blocks} =>
      (p ⟨b, hb⟩).1) hker
    simpa [blockActionHom] using h
  · rintro ⟨hg, hstab⟩
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    apply Equiv.ext
    rintro ⟨b, hb⟩
    apply Subtype.ext
    change (b.image g) = b
    exact hstab b hb

/-- The block kernel leaves every block `b ∈ 𝓑.blocks` invariant. -/
theorem blockKernel_stabilizes_block {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (𝓑 : BlockSystem G B) {b : Finset (Fin n)} (hb : b ∈ 𝓑.blocks) :
    IsDomainInvariant (blockKernel 𝓑) b := by
  intro g hg i hi
  have hstab := ((mem_blockKernel_iff 𝓑 g).mp hg).2 b hb
  rw [← hstab]
  exact Finset.mem_image_of_mem g hi

/-- `(blockKernel 𝓑).subgroupOf G` equals `(blockActionHom 𝓑).ker`. -/
theorem blockKernel_subgroupOf_eq_ker {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (𝓑 : BlockSystem G B) :
    (blockKernel 𝓑).subgroupOf G = (blockActionHom 𝓑).ker := by
  ext g
  simp only [Subgroup.mem_subgroupOf, blockKernel, Subgroup.mem_map, Subgroup.coe_subtype]
  constructor
  · rintro ⟨g', hg', heq⟩
    have : g' = g := Subtype.ext heq
    rwa [← this]
  · intro hg
    exact ⟨g, hg, rfl⟩

/-- The index `[G : blockKernel 𝓑]` equals the order `|φ(G)|` of the induced block-action image. -/
theorem blockKernel_index_eq_card_range {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (𝓑 : BlockSystem G B) :
    ((blockKernel 𝓑).subgroupOf G).index = Nat.card (blockActionHom 𝓑).range := by
  rw [blockKernel_subgroupOf_eq_ker, Subgroup.index_ker]

/-- **Luks (1982) Block-Imprimitivity Coset-Splitting Recurrence:**
For any left-coset transversal `T` of `blockKernel 𝓑` in `G`,
`Iso_{τ · G}(x, y)|_B = ⋃_{t ∈ T} Iso_{(τ * t) · K}(x, y)|_B`, where `K = blockKernel 𝓑`
stabilizes every block `b ∈ 𝓑.blocks`. -/
theorem luks82_block_imprimitivity_recurrence {n : ℕ} {C : Type*}
    {G : Subgroup (Equiv.Perm (Fin n))} {B : Finset (Fin n)} (𝓑 : BlockSystem G B)
    (τ : Equiv.Perm (Fin n)) (x y : Fin n → C) {T : Finset (Equiv.Perm (Fin n))}
    (hTsub : ∀ t ∈ T, t ∈ G)
    (hTcov : ∀ g ∈ G, ∃ t ∈ T, ∃ k ∈ blockKernel 𝓑, g = t * k) :
    colorIsoCoset G τ B x y =
      ⋃ t ∈ T, colorIsoCoset (blockKernel 𝓑) (τ * t) B x y := by
  ext π
  simp only [Set.mem_iUnion, colorIsoCoset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, rfl, hxy⟩
    obtain ⟨t, ht, k, hk, rfl⟩ := hTcov g hg
    exact ⟨t, ht, k, hk, by group, hxy⟩
  · rintro ⟨t, ht, k, hk, rfl, hxy⟩
    exact ⟨t * k, G.mul_mem (hTsub t ht) (blockKernel_le 𝓑 hk), by group, hxy⟩

/-- **Coset-Union Generator Merge Lemma:** When `Iso_{τ · G}(x, y)|_B` splits as a union of left
cosets `Iso_{(τ * t) · K}(x, y)|_B` over `t ∈ T`, picking any nonempty piece `t₀ ∈ T₀` with
witnesses `σ t ∈ Iso_{(τ * t) · K}(x, y)|_B` yields `Aut_G(y)|_B` as the join of `Aut_K(y)|_B`
and the subgroup generated by `{(σ t₀)⁻¹ * σ t | t ∈ T₀}`. -/
theorem luks82_coset_union_merge {n : ℕ} {C : Type*}
    {G K : Subgroup (Equiv.Perm (Fin n))} (hKG : K ≤ G)
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B)
    (τ : Equiv.Perm (Fin n)) (x y : Fin n → C)
    {T : Finset (Equiv.Perm (Fin n))}
    (hTsub : ∀ t ∈ T, t ∈ G)
    (hTcov : ∀ g ∈ G, ∃ t ∈ T, ∃ k ∈ K, g = t * k)
    (T₀ : Finset (Equiv.Perm (Fin n))) (hT₀sub : T₀ ⊆ T)
    (hT₀iff : ∀ t ∈ T, t ∈ T₀ ↔ (colorIsoCoset K (τ * t) B x y).Nonempty)
    (σ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (hσ : ∀ t ∈ T₀, σ t ∈ colorIsoCoset K (τ * t) B x y)
    {t₀ : Equiv.Perm (Fin n)} (ht₀ : t₀ ∈ T₀) :
    σ t₀ ∈ colorIsoCoset G τ B x y ∧
    colorAut G B hB y =
      colorAut K B (hB.subgroup hKG) y ⊔
        Subgroup.closure ((T₀.image (fun t => (σ t₀)⁻¹ * σ t)) : Set (Equiv.Perm (Fin n))) := by
  have hσ_in_G : ∀ t ∈ T₀, σ t ∈ colorIsoCoset G τ B x y := by
    intro t ht
    obtain ⟨k, hk, heq, hxy⟩ := hσ t ht
    exact ⟨t * k, G.mul_mem (hTsub t (hT₀sub ht)) (hKG hk), by rw [heq]; group, hxy⟩
  have hσ₀ : σ t₀ ∈ colorIsoCoset G τ B x y := hσ_in_G t₀ ht₀
  refine ⟨hσ₀, le_antisymm ?_ ?_⟩
  · intro h hh
    have hcosG := colorIsoCoset_eq_left_coset hB τ x y hσ₀
    have hmemG : σ t₀ * h ∈ colorIsoCoset G τ B x y := by
      rw [hcosG]
      exact ⟨h, hh, rfl⟩
    obtain ⟨g, hg, heq, hxy⟩ := hmemG
    obtain ⟨t, htT, k, hk, rfl⟩ := hTcov g hg
    have hmemK : σ t₀ * h ∈ colorIsoCoset K (τ * t) B x y :=
      ⟨k, hk, by rw [heq]; group, hxy⟩
    have ht₀' : t ∈ T₀ := (hT₀iff t htT).mpr ⟨σ t₀ * h, hmemK⟩
    have hcosK := colorIsoCoset_eq_left_coset (hB.subgroup hKG) (τ * t) x y (hσ t ht₀')
    rw [hcosK] at hmemK
    obtain ⟨hK, hhK, hKeq⟩ := hmemK
    have hfactor : h = ((σ t₀)⁻¹ * σ t) * hK := by
      have h1 := congrArg (fun p => (σ t₀)⁻¹ * p) hKeq
      simpa [mul_assoc] using h1
    rw [hfactor]
    have hgen : (σ t₀)⁻¹ * σ t ∈
        Subgroup.closure ((T₀.image (fun s => (σ t₀)⁻¹ * σ s)) : Set (Equiv.Perm (Fin n))) := by
      apply Subgroup.subset_closure
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, ht₀', rfl⟩)
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hgen) (Subgroup.mem_sup_left hhK)
  · refine sup_le (fun h hh => ⟨hKG hh.1, hh.2⟩) ?_
    rw [Subgroup.closure_le]
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    have hmem : σ t ∈ colorIsoCoset G τ B x y := hσ_in_G t ht
    rw [colorIsoCoset_eq_left_coset hB τ x y hσ₀] at hmem
    obtain ⟨h, hh, heq⟩ := hmem
    have : (σ t₀)⁻¹ * σ t = h := by
      rw [heq]
      group
    rwa [this]

/-! ## Section 3: Finite `2`-Groups and Unconditional Index-`2` Block Splitting -/

/-- Every nontrivial finite `p`-group contains a central element of exact order `p`. -/
private theorem isPGroup_exists_central_order_prime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    ∃ z : G, z ∈ Subgroup.center G ∧ orderOf z = p := by
  have hZnt : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  obtain ⟨z, hzne⟩ := exists_ne (1 : Subgroup.center G)
  have hzG : (z : G) ≠ 1 := fun h => hzne (Subtype.ext h)
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf (p := p)).mp hG (z : G)
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst this
    simp only [pow_zero, orderOf_eq_one_iff] at hk
    exact hzG hk
  let w : G := (z : G) ^ (p ^ (k - 1))
  have hwZ : w ∈ Subgroup.center G := Subgroup.pow_mem _ z.2 _
  have hord : orderOf w = p := by
    rw [orderOf_pow, hk]
    have hdiv : p ^ (k - 1) ∣ p ^ k := Nat.pow_dvd_pow p (Nat.sub_le k 1)
    rw [Nat.gcd_eq_right hdiv]
    have hp_pos : 0 < p ^ (k - 1) := pow_pos (Fact.out : p.Prime).pos _
    have hmul : p ^ k = p ^ (k - 1) * p := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hmul, Nat.mul_div_cancel_left _ hp_pos]
  exact ⟨w, hwZ, hord⟩

/-- **Maximal-Subgroup / Index-`p` Normal Supergroup Theorem for Finite `p`-Groups:**
Every proper subgroup `S < G` of a finite `p`-group `G` is contained in a normal subgroup `K ◁ G`
of index `p`. -/
theorem isPGroup_exists_normal_index_prime_ge {p : ℕ} [Fact p.Prime] :
    ∀ m : ℕ, ∀ {G : Type*} [Group G] [Finite G], Nat.card G ≤ m →
      IsPGroup p G → ∀ S : Subgroup G, S < ⊤ →
      ∃ K : Subgroup G, K.Normal ∧ S ≤ K ∧ K.index = p
  | 0, G, _, _, hm, _, _, _ => by
      have := Nat.card_pos (α := G)
      omega
  | m + 1, G, _, _, hm, hG, S, hS => by
      have : Nontrivial G := by
        by_contra hnot
        rw [not_nontrivial_iff_subsingleton] at hnot
        have htop : S = ⊤ := eq_top_iff.mpr fun g _ => by
          rw [Subsingleton.elim g 1]
          exact S.one_mem
        exact (ne_of_lt hS) htop
      obtain ⟨z, hzZ, hzord⟩ := isPGroup_exists_central_order_prime hG
      let N : Subgroup G := Subgroup.zpowers z
      have hN_le_Z : N ≤ Subgroup.center G := by
        rw [Subgroup.zpowers_le]
        exact hzZ
      have hN_norm : N.Normal := Subgroup.normal_of_le_center hN_le_Z
      have hN_card : Nat.card N = p := by
        rw [Nat.card_zpowers, hzord]
      have hQ_card_lt : Nat.card (G ⧸ N) ≤ m := by
        have hmul := Subgroup.card_mul_index N
        rw [hN_card, Subgroup.index_eq_card] at hmul
        have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
        have hq_pos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        nlinarith
      have hQ_p : IsPGroup p (G ⧸ N) := hG.to_quotient N
      by_cases hSN_top : S ⊔ N = ⊤
      · have hSN_inf : S ⊓ N = ⊥ := by
          have hcard_dvd : Nat.card (S ⊓ N : Subgroup G) ∣ Nat.card N := by
            have hle : (S ⊓ N : Subgroup G) ≤ N := inf_le_right
            exact Subgroup.card_dvd_of_le hle
          rw [hN_card] at hcard_dvd
          rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hcard_dvd with h1 | hp
          · rw [Subgroup.card_eq_one] at h1
            exact h1
          · exfalso
            have hle_SN : N ≤ S := by
              have hle : (S ⊓ N : Subgroup G) ≤ N := inf_le_right
              have heq : (S ⊓ N : Subgroup G) = N :=
                Subgroup.eq_of_le_of_card_ge hle (by rw [hp, hN_card])
              rw [← heq]
              exact inf_le_left
            have hST : S = ⊤ := by
              rw [← hSN_top, sup_eq_left.mpr hle_SN]
            exact (ne_of_lt hS) hST
        have hS_norm : S.Normal := by
          constructor
          intro s hs g
          have hg : g ∈ S ⊔ N := by rw [hSN_top]; trivial
          have hmul : (S ⊔ N : Subgroup G) = Subgroup.closure ((S : Set G) ∪ (N : Set G)) := by
            rw [Subgroup.sup_eq_closure]
          have hdecomp : ∀ x ∈ S ⊔ N, x * s * x⁻¹ ∈ S := by
            intro x hx
            rw [hmul] at hx
            refine Subgroup.closure_induction
              (p := fun x _ => ∀ s' ∈ S, x * s' * x⁻¹ ∈ S) ?_ ?_ ?_ ?_ hx s hs
            · intro a ha s' hs'
              rcases ha with haS | haN
              · exact S.mul_mem (S.mul_mem haS hs') (S.inv_mem haS)
              · have hcomm : a * s' = s' * a := (hN_le_Z haN).comm s'
                rw [hcomm, mul_inv_cancel_right]
                exact hs'
            · intro s' hs'; simpa using hs'
            · intro a b _ _ iha ihb s' hs'
              have h1 := iha (b * s' * b⁻¹) (ihb s' hs')
              simpa [mul_assoc, mul_inv_rev] using h1
            · intro a _ iha s' hs'
              have hfin : ∃ k : ℕ, 0 < k ∧ a ^ k = 1 := by
                have hord_pos : 0 < orderOf a := orderOf_pos_iff.mpr (isOfFinOrder_of_finite a)
                exact ⟨orderOf a, hord_pos, pow_orderOf_eq_one a⟩
              obtain ⟨k, hkpos, hpow⟩ := hfin
              have hinv : a⁻¹ = a ^ (k - 1) := by
                apply mul_left_cancel (a := a)
                rw [mul_inv_cancel, ← pow_succ', show k - 1 + 1 = k by omega, hpow]
              have hiter : ∀ j : ℕ, ∀ t ∈ S, a ^ j * t * (a ^ j)⁻¹ ∈ S := by
                intro j
                induction j with
                | zero => intro t ht; simpa using ht
                | succ j ihj =>
                    intro t ht
                    have h1 := iha (a ^ j * t * (a ^ j)⁻¹) (ihj t ht)
                    simpa [pow_succ', mul_assoc, mul_inv_rev] using h1
              rw [hinv]
              exact hiter (k - 1) s' hs'
          exact hdecomp g hg
        have hS_idx : S.index = p := by
          have hcard_mul := Subgroup.card_mul_index S
          have hN_quot : Nat.card (G ⧸ S) = Nat.card N := by
            let f : N →* G ⧸ S := (QuotientGroup.mk' S).comp N.subtype
            have hker : f.ker = ⊥ := by
              rw [eq_bot_iff]
              intro x hx
              rw [MonoidHom.mem_ker] at hx
              have hxS : (x : G) ∈ S := by
                simpa [f, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] using hx
              have hx_inf : (x : G) ∈ (S ⊓ N : Subgroup G) := ⟨hxS, x.2⟩
              rw [hSN_inf, Subgroup.mem_bot] at hx_inf
              exact Subtype.ext hx_inf
            have hsurj : Function.Surjective f := by
              intro q
              obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective S q
              have hg : g ∈ S ⊔ N := by rw [hSN_top]; trivial
              have hdecomp : ∃ s ∈ S, ∃ n ∈ N, g = s * n := by
                rw [Subgroup.sup_eq_closure] at hg
                refine Subgroup.closure_induction
                  (p := fun x _ => ∃ s ∈ S, ∃ n ∈ N, x = s * n) ?_ ?_ ?_ ?_ hg
                · intro a ha
                  rcases ha with haS | haN
                  · exact ⟨a, haS, 1, N.one_mem, by simp⟩
                  · exact ⟨1, S.one_mem, a, haN, by simp⟩
                · exact ⟨1, S.one_mem, 1, N.one_mem, by simp⟩
                · rintro a b _ _ ⟨s₁, hs₁, n₁, hn₁, rfl⟩ ⟨s₂, hs₂, n₂, hn₂, rfl⟩
                  have hcomm : n₁ * s₂ = s₂ * n₁ := (hN_le_Z hn₁).comm s₂
                  refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, n₁ * n₂, N.mul_mem hn₁ hn₂, ?_⟩
                  calc
                    s₁ * n₁ * (s₂ * n₂) = s₁ * (n₁ * s₂) * n₂ := by group
                    _ = s₁ * (s₂ * n₁) * n₂ := by rw [hcomm]
                    _ = s₁ * s₂ * (n₁ * n₂) := by group
                · rintro a _ ⟨s, hs, n, hn, rfl⟩
                  have hcomm : n⁻¹ * s⁻¹ = s⁻¹ * n⁻¹ :=
                    (hN_le_Z (N.inv_mem hn)).comm s⁻¹
                  refine ⟨s⁻¹, S.inv_mem hs, n⁻¹, N.inv_mem hn, ?_⟩
                  rw [mul_inv_rev, hcomm]
              obtain ⟨s, hs, n, hn, rfl⟩ := hdecomp
              refine ⟨⟨n, hn⟩, ?_⟩
              change QuotientGroup.mk' S n = QuotientGroup.mk' S (s * n)
              have hs1 : QuotientGroup.mk' S s = 1 := (QuotientGroup.eq_one_iff s).mpr hs
              rw [map_mul, hs1, one_mul]
            have hinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hker
            exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
          rw [Subgroup.index_eq_card, hN_quot, hN_card]
        exact ⟨S, hS_norm, le_rfl, hS_idx⟩
      · let π : G →* G ⧸ N := QuotientGroup.mk' N
        let S' : Subgroup (G ⧸ N) := (S ⊔ N).map π
        have hS'_lt : S' < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          apply hSN_top
          rw [eq_top_iff]
          intro g _
          have hmem : π g ∈ S' := by rw [htop]; trivial
          obtain ⟨x, hx, hpx⟩ := Subgroup.mem_map.mp hmem
          have hdiff : x⁻¹ * g ∈ N := by
            have : π (x⁻¹ * g) = 1 := by rw [map_mul, map_inv, hpx, inv_mul_cancel]
            exact (QuotientGroup.eq_one_iff (x⁻¹ * g)).mp this
          have hprod : x * (x⁻¹ * g) ∈ S ⊔ N :=
            (S ⊔ N).mul_mem hx (Subgroup.mem_sup_right hdiff)
          simpa [mul_assoc] using hprod
        obtain ⟨K', hK'_norm, hS'_le, hK'_idx⟩ :=
          isPGroup_exists_normal_index_prime_ge m hQ_card_lt hQ_p S' hS'_lt
        let K : Subgroup G := K'.comap π
        have hK_norm : K.Normal := Subgroup.Normal.comap hK'_norm π
        have hS_le_K : S ≤ K := by
          intro s hs
          exact hS'_le (Subgroup.mem_map_of_mem π (Subgroup.mem_sup_left hs))
        have hK_idx : K.index = p := by
          rw [Subgroup.index_comap_of_surjective (H := K') (QuotientGroup.mk'_surjective N), hK'_idx]
        exact ⟨K, hK_norm, hS_le_K, hK_idx⟩

/-- A permutation group `G` acts transitively on a domain `B` if every `a, b ∈ B` lie in the same
`G`-orbit. -/
def IsDomainTransitive {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Fin n)) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∃ g ∈ G, g a = b

/-- The orbit of `a : Fin n` under `G ≤ Equiv.Perm (Fin n)`. -/
noncomputable def domainOrbit {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (a : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun b => ∃ g ∈ G, g a = b)

/-- Membership characterization for `domainOrbit G a`. -/
@[simp]
theorem mem_domainOrbit_iff {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (a b : Fin n) :
    b ∈ domainOrbit G a ↔ ∃ g ∈ G, g a = b := by
  simp [domainOrbit]

/-- Every orbit `domainOrbit G a` is `G`-invariant. -/
theorem domainOrbit_invariant {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (a : Fin n) :
    IsDomainInvariant G (domainOrbit G a) := by
  intro g hg b hb
  obtain ⟨h, hh, rfl⟩ := (mem_domainOrbit_iff G a b).mp hb
  exact (mem_domainOrbit_iff G a (g (h a))).mpr ⟨g * h, G.mul_mem hg hh, rfl⟩

/-- If `G` acts intransitively on a nonempty `G`-invariant domain `B`, then `B` splits into two
nonempty disjoint `G`-invariant subdomains `B₁ ∪ B₂ = B`. -/
theorem intransitive_domain_split {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (hnt : ¬ IsDomainTransitive G B) :
    ∃ B₁ B₂ : Finset (Fin n),
      B₁.Nonempty ∧ B₂.Nonempty ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = B ∧
      IsDomainInvariant G B₁ ∧ IsDomainInvariant G B₂ := by
  simp only [IsDomainTransitive, not_forall] at hnt
  obtain ⟨a, haB, b, hbB, hab⟩ := hnt
  let B₁ : Finset (Fin n) := domainOrbit G a
  let B₂ : Finset (Fin n) := B \ B₁
  have hB₁sub : B₁ ⊆ B := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := (mem_domainOrbit_iff G a x).mp hx
    exact hB g hg a haB
  have ha₁ : a ∈ B₁ := (mem_domainOrbit_iff G a a).mpr ⟨1, G.one_mem, rfl⟩
  have hb₂ : b ∈ B₂ := Finset.mem_sdiff.mpr ⟨hbB, fun hb1 => hab ((mem_domainOrbit_iff G a b).mp hb1)⟩
  refine ⟨B₁, B₂, ⟨a, ha₁⟩, ⟨b, hb₂⟩, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁sub,
    domainOrbit_invariant G a, hB.sdiff (domainOrbit_invariant G a)⟩

/-- **Unconditional `2`-Group Index-`2` Block-Splitting Theorem:**
Every finite `2`-group `G ≤ Equiv.Perm (Fin n)` acting transitively on a `G`-invariant domain `B`
with `2 ≤ |B|` admits an index-`2` normal subgroup `K ◁ G` and coset representative `g₀ ∈ G \ K`
splitting `B = B₁ ⊔ B₂` into two equal-size `K`-invariant blocks of cardinality `|B| / 2`. -/
theorem two_group_has_index_two_block_system {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (h2 : IsPGroup 2 G) {B : Finset (Fin n)} (hB : IsDomainInvariant G B)
    (htrans : IsDomainTransitive G B) (hcard : 2 ≤ B.card) :
    ∃ (K : Subgroup (Equiv.Perm (Fin n))) (g₀ : Equiv.Perm (Fin n)) (B₁ B₂ : Finset (Fin n)),
      K ≤ G ∧
      (K.subgroupOf G).Normal ∧
      (K.subgroupOf G).index = 2 ∧
      IsPGroup 2 K ∧
      g₀ ∈ G ∧
      (∀ g ∈ G, g ∈ K ∨ g₀⁻¹ * g ∈ K) ∧
      B₁.Nonempty ∧ B₂.Nonempty ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = B ∧ B₂ = B₁.image g₀ ∧
      IsDomainInvariant K B₁ ∧ IsDomainInvariant K B₂ ∧
      B₁.card = B₂.card ∧ 2 * B₁.card = B.card := by
  obtain ⟨a, haB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨b, hbB, hba⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) a
  let S : Subgroup G := {
    carrier := {g : G | g.1 a = a}
    mul_mem' := fun {x y} hx hy => by
      change (x.1 * y.1) a = a
      rw [Equiv.Perm.mul_apply, hy, hx]
    one_mem' := rfl
    inv_mem' := fun {x} hx => by
      change x.1⁻¹ a = a
      calc
        x.1⁻¹ a = x.1⁻¹ (x.1 a) := by rw [hx]
        _ = a := x.1.symm_apply_apply a
  }
  have hS_lt : S < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    obtain ⟨g, hg, hga⟩ := htrans a haB b hbB
    have hgS : (⟨g, hg⟩ : G) ∈ S := by rw [htop]; trivial
    exact hba (hga.symm.trans hgS)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Ksub, hKsub_norm, hS_le_Ksub, hKsub_idx⟩ :=
    isPGroup_exists_normal_index_prime_ge (Nat.card G) le_rfl h2 S hS_lt
  obtain ⟨g₀, hg₀_not, hg₀_cov⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp hKsub_idx
  let K : Subgroup (Equiv.Perm (Fin n)) := Ksub.map G.subtype
  have hK_le : K ≤ G := by
    rintro x ⟨g, _, rfl⟩
    exact g.2
  have hK_sub_eq : K.subgroupOf G = Ksub := by
    ext g
    simp only [Subgroup.mem_subgroupOf, K, Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨g', hg', heq⟩
      have : g' = g := Subtype.ext heq
      rwa [← this]
    · intro hg
      exact ⟨g, hg, rfl⟩
  have hK_p2 : IsPGroup 2 K := by
    let e : K →* G := Subgroup.inclusion hK_le
    exact h2.of_injective e (Subgroup.inclusion_injective hK_le)
  let B₁ : Finset (Fin n) := domainOrbit K a
  let B₂ : Finset (Fin n) := B₁.image g₀.1
  have hB₁_sub : B₁ ⊆ B := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := (mem_domainOrbit_iff K a x).mp hx
    exact hB k (hK_le hk) a haB
  have hB₂_sub : B₂ ⊆ B := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hB g₀.1 g₀.2 y (hB₁_sub hy)
  have hcov : ∀ g ∈ G, g ∈ K ∨ g₀.1⁻¹ * g ∈ K := by
    intro g hg
    by_cases hgk : (⟨g, hg⟩ : G) ∈ Ksub
    · left
      exact ⟨⟨g, hg⟩, hgk, rfl⟩
    · right
      have hmul : g₀⁻¹ * ⟨g, hg⟩ ∈ Ksub := by
        have h1 := hg₀_cov (⟨g, hg⟩ : G)
        have h2' : g₀ * ⟨g, hg⟩ ∈ Ksub := by tauto
        have hinv : g₀ * g₀ ∈ Ksub := by
          have h3 := hg₀_cov g₀
          tauto
        have h4 : (g₀ * g₀)⁻¹ * (g₀ * ⟨g, hg⟩) ∈ Ksub :=
          Ksub.mul_mem (Ksub.inv_mem hinv) h2'
        simpa [mul_assoc, mul_inv_rev] using h4
      exact ⟨g₀⁻¹ * ⟨g, hg⟩, hmul, rfl⟩
  have hunion : B₁ ∪ B₂ = B := by
    apply Finset.Subset.antisymm (Finset.union_subset hB₁_sub hB₂_sub)
    intro x hx
    obtain ⟨g, hg, rfl⟩ := htrans a haB x hx
    rcases hcov g hg with hgK | hginvK
    · exact Finset.mem_union_left B₂ ((mem_domainOrbit_iff K a (g a)).mpr ⟨g, hgK, rfl⟩)
    · apply Finset.mem_union_right B₁
      refine Finset.mem_image.mpr ⟨(g₀.1⁻¹ * g) a,
        (mem_domainOrbit_iff K a _).mpr ⟨g₀.1⁻¹ * g, hginvK, rfl⟩, ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨k₁, hk₁, rfl⟩ := (mem_domainOrbit_iff K a x).mp hx₁
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx₂
    obtain ⟨k₂, hk₂, rfl⟩ := (mem_domainOrbit_iff K a y).mp hy
    have hstab : (⟨k₁⁻¹, G.inv_mem (hK_le hk₁)⟩ * g₀ * ⟨k₂, hK_le hk₂⟩ : G) ∈ S := by
      change (k₁⁻¹ * g₀.1 * k₂) a = a
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hyx, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply]
    have hmemK : (⟨k₁⁻¹, G.inv_mem (hK_le hk₁)⟩ * g₀ * ⟨k₂, hK_le hk₂⟩ : G) ∈ Ksub :=
      hS_le_Ksub hstab
    have hk₁_sub : (⟨k₁, hK_le hk₁⟩ : G) ∈ Ksub := by
      rw [← hK_sub_eq]; exact hk₁
    have hk₂_sub : (⟨k₂, hK_le hk₂⟩ : G) ∈ Ksub := by
      rw [← hK_sub_eq]; exact hk₂
    have hg₀_mem : g₀ ∈ Ksub := by
      have h1 := Ksub.mul_mem hk₁_sub (Ksub.mul_mem hmemK (Ksub.inv_mem hk₂_sub))
      have hcalc : (⟨k₁, hK_le hk₁⟩ : G) *
          ((⟨k₁⁻¹, G.inv_mem (hK_le hk₁)⟩ * g₀ * ⟨k₂, hK_le hk₂⟩) * (⟨k₂, hK_le hk₂⟩)⁻¹) = g₀ := by
        apply Subtype.ext
        change k₁ * (k₁⁻¹ * g₀.1 * k₂ * k₂⁻¹) = g₀.1
        group
      rwa [hcalc] at h1
    exact hg₀_not hg₀_mem
  have hB₂_inv : IsDomainInvariant K B₂ := by
    intro k hk x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k₁, hk₁, rfl⟩ := (mem_domainOrbit_iff K a y).mp hy
    have hconj_sub : g₀⁻¹ * ⟨k, hK_le hk⟩ * g₀ ∈ Ksub := by
      have hk_sub : (⟨k, hK_le hk⟩ : G) ∈ Ksub := by rw [← hK_sub_eq]; exact hk
      have h := hKsub_norm.conj_mem (⟨k, hK_le hk⟩ : G) hk_sub g₀⁻¹
      simpa [inv_inv] using h
    have hconj : g₀.1⁻¹ * k * g₀.1 ∈ K := ⟨g₀⁻¹ * ⟨k, hK_le hk⟩ * g₀, hconj_sub, rfl⟩
    refine Finset.mem_image.mpr ⟨((g₀.1⁻¹ * k * g₀.1) * k₁) a,
      (mem_domainOrbit_iff K a _).mpr ⟨(g₀.1⁻¹ * k * g₀.1) * k₁, K.mul_mem hconj hk₁, rfl⟩, ?_⟩
    have hcalc : g₀.1 * (g₀.1⁻¹ * k * g₀.1 * k₁) = k * (g₀.1 * k₁) := by group
    exact congrArg (fun p : Equiv.Perm (Fin n) => p a) hcalc
  have hcard_eq : B₁.card = B₂.card := by
    dsimp only [B₂]
    rw [Finset.card_image_of_injective B₁ g₀.1.injective]
  have hcard_sum : 2 * B₁.card = B.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]
    omega
  have hB₁_ne : B₁.Nonempty := ⟨a, (mem_domainOrbit_iff K a a).mpr ⟨1, K.one_mem, rfl⟩⟩
  have hB₂_ne : B₂.Nonempty :=
    ⟨g₀.1 a, Finset.mem_image_of_mem g₀.1 ((mem_domainOrbit_iff K a a).mpr ⟨1, K.one_mem, rfl⟩)⟩
  refine ⟨K, g₀.1, B₁, B₂, hK_le, ?_, ?_, hK_p2, g₀.2, hcov, hB₁_ne, hB₂_ne, hdisj, hunion, rfl,
    domainOrbit_invariant K a, hB₂_inv, hcard_eq, hcard_sum⟩
  · rw [hK_sub_eq]; exact hKsub_norm
  · rw [hK_sub_eq]; exact hKsub_idx

/-- **Primitive `2`-Group Classification:** Every preprimitive `2`-group `P ≤ Equiv.Perm (Fin m)`
on `m ≥ 2` points has degree `m = 2` and order `|P| = 2`. -/
theorem primitive_two_group_card_eq_two {m : ℕ} (hm : 2 ≤ m)
    (P : Subgroup (Equiv.Perm (Fin m))) (hprim : MulAction.IsPreprimitive P (Fin m))
    (h2 : IsPGroup 2 P) :
    m = 2 ∧ Nat.card P = 2 := by
  have htrans : IsDomainTransitive P Finset.univ := by
    intro a _ b _
    obtain ⟨g, hg⟩ := hprim.exists_smul_eq a b
    exact ⟨g.1, g.2, hg⟩
  obtain ⟨K, g₀, B₁, B₂, _, _, hK_idx, _, _, hcov, hB₁_ne, hB₂_ne, hdisj,
    _, hB₂_eq, hB₁_inv, _, _, hcard_sum⟩ :=
    two_group_has_index_two_block_system h2 (isDomainInvariant_univ P) htrans
      (by simpa using hm)
  have hblock : MulAction.IsBlock P (B₁ : Set (Fin m)) := by
    rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
    intro g
    rcases hcov g.1 g.2 with hgK | hginvK
    · left
      ext x
      simp only [Set.mem_smul_set, Finset.mem_coe]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hB₁_inv g.1 hgK y hy
      · intro hx
        exact ⟨g.1⁻¹ x, hB₁_inv.inv_mem hgK hx, by
          change g.1 (g.1⁻¹ x) = x
          simp [Equiv.Perm.inv_def]⟩
    · right
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_smul_set, Finset.mem_coe] at hx1 hx2
      obtain ⟨y, hy, rfl⟩ := hx1
      have hky : (g₀⁻¹ * g.1) y ∈ B₁ := hB₁_inv (g₀⁻¹ * g.1) hginvK y hy
      have hgy_B₂ : g.1 y ∈ B₂ := by
        rw [hB₂_eq]
        refine Finset.mem_image.mpr ⟨(g₀⁻¹ * g.1) y, hky, ?_⟩
        rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact Finset.disjoint_left.mp hdisj hx2 hgy_B₂
  rcases MulAction.IsBlock.subsingleton_or_eq_univ hblock with hsub | huniv
  · have hB₁_le_one : B₁.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      exact hsub hx hy
    have hB₁_eq_one : B₁.card = 1 := le_antisymm hB₁_le_one (Finset.card_pos.mpr hB₁_ne)
    have hm_eq : m = 2 := by
      have : (Finset.univ : Finset (Fin m)).card = 2 := by
        rw [← hcard_sum, hB₁_eq_one]
      simpa using this
    subst hm_eq
    have hP_le : Nat.card P ≤ 2 := by
      have hsub_le : Nat.card P ≤ Nat.card (Equiv.Perm (Fin 2)) :=
        Subgroup.card_le_card_group P
      simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using hsub_le
    have hP_ge : 2 ≤ Nat.card P := by
      have hmul := Subgroup.card_mul_index (K.subgroupOf P)
      rw [hK_idx] at hmul
      have hpos : 0 < Nat.card (K.subgroupOf P) := Nat.card_pos
      nlinarith
    exact ⟨rfl, le_antisymm hP_le hP_ge⟩
  · exfalso
    obtain ⟨w, hw₂⟩ := hB₂_ne
    have hw₁ : w ∈ B₁ := by
      have : w ∈ (B₁ : Set (Fin m)) := by rw [huniv]; trivial
      exact Finset.mem_coe.mp this
    exact Finset.disjoint_left.mp hdisj hw₁ hw₂

/-! ## Section 4: Luks's Class `Γ_d` (`InGammaD`) and Complete Closure Theory -/

/-- Luks's group class `Γ_d`: finite groups all of whose simple subquotients embed injectively
into the symmetric group `Equiv.Perm (Fin d)`. -/
def InGammaD (d : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧
  ∀ (H : Subgroup G) (N : Subgroup H) [N.Normal],
    IsSimpleGroup (H ⧸ N) →
    ∃ f : H ⧸ N →* Equiv.Perm (Fin d), Function.Injective f

-- Auxiliary embedding `Equiv.Perm α →* Equiv.Perm (Fin d)` from `Fintype.card α ≤ d`.
private noncomputable def permEmbedOfCardLe {α : Type*} [Fintype α] {d : ℕ}
    (hcard : Fintype.card α ≤ d) :
    Equiv.Perm α →* Equiv.Perm (Fin d) :=
  let e1 : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let lift : Equiv.Perm α → Fin d → Fin d := fun p i =>
    if hi : i.val < Fintype.card α then
      let j : Fin (Fintype.card α) := e1 (p (e1.symm ⟨i.val, hi⟩))
      ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩
    else i
  have hlift_id : ∀ i : Fin d, lift 1 i = i := fun i => by
    dsimp only [lift]
    split_ifs with hi
    · apply Fin.ext
      simp
    · rfl
  have hlift_mul : ∀ (p q : Equiv.Perm α) (i : Fin d), lift (p * q) i = lift p (lift q i) :=
    fun p q i => by
      dsimp only [lift]
      by_cases hi : i.val < Fintype.card α
      · have hq : (e1 (q (e1.symm ⟨i.val, hi⟩))).val < Fintype.card α :=
          (e1 (q (e1.symm ⟨i.val, hi⟩))).isLt
        simp only [hi, dite_true, hq]
        apply Fin.ext
        simp only [Equiv.Perm.mul_apply, Fin.eta, Equiv.symm_apply_apply]
      · simp only [hi, dite_false]
  { toFun := fun p =>
      { toFun := lift p
        invFun := lift p⁻¹
        left_inv := fun i => by rw [← hlift_mul, inv_mul_cancel, hlift_id]
        right_inv := fun i => by rw [← hlift_mul, mul_inv_cancel, hlift_id] }
    map_one' := Equiv.ext hlift_id
    map_mul' := fun p q => Equiv.ext (hlift_mul p q) }

/-- `permEmbedOfCardLe` is injective. -/
private theorem permEmbedOfCardLe_injective {α : Type*} [Fintype α] {d : ℕ}
    (hcard : Fintype.card α ≤ d) :
    Function.Injective (permEmbedOfCardLe hcard) := by
  intro p q hpq
  let e1 : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  apply Equiv.ext
  intro a
  let i : Fin d := ⟨(e1 a).val, lt_of_lt_of_le (e1 a).isLt hcard⟩
  have h1 := congrArg (fun r : Equiv.Perm (Fin d) => (r i).val) hpq
  have hi : i.val < Fintype.card α := (e1 a).isLt
  have heq : (e1 (p a)).val = (e1 (q a)).val := by
    simpa [permEmbedOfCardLe, e1, i, hi] using h1
  exact e1.injective (Fin.ext heq)

/-- **Every Simple Subquotient of `S_d` Embeds in `S_d`:**
For every `d : ℕ`, subgroup `A ≤ Equiv.Perm (Fin d)`, simple group `Q`, and surjective
homomorphism `φ : A →* Q`, there exists an injective homomorphism `Q →* Equiv.Perm (Fin d)`. -/
theorem simple_subquotient_perm_embeds :
    ∀ d : ℕ, ∀ (A : Subgroup (Equiv.Perm (Fin d))) {Q : Type*} [Group Q] [IsSimpleGroup Q]
      (φ : A →* Q), Function.Surjective φ →
      ∃ f : Q →* Equiv.Perm (Fin d), Function.Injective f := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro A Q _ hQ φ hφ
      cases d with
      | zero =>
          exfalso
          have hsub : Subsingleton A := inferInstance
          have hQsub : Subsingleton Q := by
            constructor
            intro q₁ q₂
            obtain ⟨a₁, rfl⟩ := hφ q₁
            obtain ⟨a₂, rfl⟩ := hφ q₂
            rw [Subsingleton.elim a₁ a₂]
          obtain ⟨q₁, q₂, hne⟩ := (inferInstance : Nontrivial Q)
          exact hne (Subsingleton.elim q₁ q₂)
      | succ d' =>
          let n := d' + 1
          by_cases htrans : IsDomainTransitive A Finset.univ
          · let x₀ : Fin n := ⟨0, Nat.succ_pos d'⟩
            let B : Subgroup (Equiv.Perm (Fin n)) := φ.ker.map A.subtype
            by_cases hBtrans : IsDomainTransitive B Finset.univ
            · -- Frattini case: `B` is transitive, so `φ` restricted to `Stab_A(x₀)` is surjective
              -- and acts faithfully on `{x : Fin n // x ≠ x₀}` of cardinality `d' < n`.
              let St : Subgroup A := {
                carrier := {a : A | a.1 x₀ = x₀}
                mul_mem' := fun {a b} ha hb => by
                  change (a.1 * b.1) x₀ = x₀
                  rw [Equiv.Perm.mul_apply, hb, ha]
                one_mem' := rfl
                inv_mem' := fun {a} ha => by
                  change a.1⁻¹ x₀ = x₀
                  calc
                    a.1⁻¹ x₀ = a.1⁻¹ (a.1 x₀) := by rw [ha]
                    _ = x₀ := a.1.symm_apply_apply x₀
              }
              have hφSt_surj : Function.Surjective (φ.comp St.subtype) := by
                intro q
                obtain ⟨a, rfl⟩ := hφ q
                obtain ⟨b, hbB, hba⟩ := hBtrans x₀ (Finset.mem_univ x₀) (a.1 x₀) (Finset.mem_univ _)
                obtain ⟨bA, hbker, rfl⟩ := hbB
                have hst : bA⁻¹ * a ∈ St := by
                  change (bA.1⁻¹ * a.1) x₀ = x₀
                  rw [Equiv.Perm.mul_apply, ← hba]
                  exact bA.1.symm_apply_apply x₀
                refine ⟨⟨bA⁻¹ * a, hst⟩, ?_⟩
                change φ (bA⁻¹ * a) = φ a
                rw [map_mul, map_inv, MonoidHom.mem_ker.mp hbker, inv_one, one_mul]
              let eRest : {x : Fin n // x ≠ x₀} ≃ Fin d' :=
                Fintype.equivFinOfCardEq (by
                  have h1 : Fintype.card {x : Fin n // x ≠ x₀} =
                      Fintype.card (Fin n) - Fintype.card {x : Fin n // x = x₀} := by
                    simp only [ne_eq, Fintype.card_subtype_compl]
                  have h2 : Fintype.card {x : Fin n // x = x₀} = 1 := Fintype.card_unique
                  rw [h1, h2, Fintype.card_fin]
                  omega)
              let resHom : St →* Equiv.Perm (Fin d') := {
                toFun := fun a =>
                  Equiv.permCongr eRest
                    { toFun := fun x => ⟨a.1.1 x.1, fun h => x.2 (a.1.1.injective (h.trans a.2.symm))⟩
                      invFun := fun x =>
                        ⟨a.1.1⁻¹ x.1, fun h => by
                          have h1 : x.1 = a.1.1 x₀ := by
                            calc
                              x.1 = a.1.1 (a.1.1⁻¹ x.1) := (a.1.1.apply_symm_apply x.1).symm
                              _ = a.1.1 x₀ := by rw [h]
                          exact x.2 (h1.trans a.2)⟩
                      left_inv := fun x => Subtype.ext (a.1.1.symm_apply_apply x.1)
                      right_inv := fun x => Subtype.ext (a.1.1.apply_symm_apply x.1) }
                map_one' := by
                  ext i
                  simp [Equiv.permCongr_apply]
                map_mul' := fun a b => by
                  ext i
                  simp [Equiv.permCongr_apply]
              }
              have hres_inj : Function.Injective resHom := by
                intro a b hab
                apply Subtype.ext
                apply Subtype.ext
                apply Equiv.ext
                intro x
                by_cases hx : x = x₀
                · subst hx
                  exact a.2.trans b.2.symm
                · have ha_ne : a.1.1 x ≠ x₀ := fun h => hx (a.1.1.injective (h.trans a.2.symm))
                  have hb_ne : b.1.1 x ≠ x₀ := fun h => hx (b.1.1.injective (h.trans b.2.symm))
                  have h1 := congrArg (fun p : Equiv.Perm (Fin d') => p (eRest ⟨x, hx⟩)) hab
                  have h2 : eRest ⟨a.1.1 x, ha_ne⟩ = eRest ⟨b.1.1 x, hb_ne⟩ := by
                    simpa [resHom, Equiv.permCongr_apply] using h1
                  exact congrArg Subtype.val (eRest.injective h2)
              let eSt : St ≃* resHom.range := MulEquiv.ofBijective resHom.rangeRestrict
                ⟨fun a b h => hres_inj (congrArg Subtype.val h), resHom.rangeRestrict_surjective⟩
              let ψ : resHom.range →* Q := (φ.comp St.subtype).comp eSt.symm.toMonoidHom
              have hψ_surj : Function.Surjective ψ :=
                hφSt_surj.comp eSt.symm.surjective
              obtain ⟨f', hf'⟩ := ih d' (Nat.lt_succ_self d') resHom.range ψ hψ_surj
              have hcard_le : Fintype.card (Fin d') ≤ n := by simp [n]
              exact ⟨(permEmbedOfCardLe hcard_le).comp f',
                (permEmbedOfCardLe_injective hcard_le).comp hf'⟩
            · -- `B` is intransitive on `Fin n`, so `A` acts on the `B`-orbits `Ω` (`2 ≤ |Ω| ≤ n`),
              -- factoring through a nontrivial homomorphism `Q →* Perm Ω`, injective by simplicity!
              let orbSet : Finset (Finset (Fin n)) :=
                Finset.univ.image (fun x : Fin n => domainOrbit B x)
              have horb_card_le : orbSet.card ≤ n := by
                calc
                  orbSet.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
                  _ = n := by simp
              have hB_norm : ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ B := by
                intro a ha b hb
                obtain ⟨bA, hbker, rfl⟩ := hb
                refine ⟨⟨a, ha⟩ * bA * ⟨a, ha⟩⁻¹, ?_, rfl⟩
                change φ (⟨a, ha⟩ * bA * ⟨a, ha⟩⁻¹) = 1
                rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hbker, mul_one, mul_inv_cancel]
              have horb_inv : ∀ a : A, ∀ o ∈ orbSet, o.image a.1 ∈ orbSet := by
                intro a o ho
                obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ho
                refine Finset.mem_image.mpr ⟨a.1 x, Finset.mem_univ _, ?_⟩
                ext y
                simp only [Finset.mem_image, mem_domainOrbit_iff]
                constructor
                · rintro ⟨b, hb, rfl⟩
                  refine ⟨(a.1⁻¹ * b * a.1) x, ⟨a.1⁻¹ * b * a.1, ?_, rfl⟩, ?_⟩
                  · have h := hB_norm a.1⁻¹ (A.inv_mem a.2) b hb
                    simpa [inv_inv] using h
                  · simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
                · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
                  refine ⟨a.1 * b * a.1⁻¹, hB_norm a.1 a.2 b hb, ?_⟩
                  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
              let actHom : A →* Equiv.Perm {o : Finset (Fin n) // o ∈ orbSet} := {
                toFun := fun a =>
                  { toFun := fun o => ⟨o.1.image a.1, horb_inv a o.1 o.2⟩
                    invFun := fun o => ⟨o.1.image (a.1⁻¹ : Equiv.Perm (Fin n)), horb_inv a⁻¹ o.1 o.2⟩
                    left_inv := fun o => by
                      apply Subtype.ext; ext x; simp only [Finset.mem_image]
                      constructor
                      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [Equiv.Perm.inv_def] using hz
                      · intro hx; exact ⟨a.1 x, ⟨x, hx, rfl⟩, by simp [Equiv.Perm.inv_def]⟩
                    right_inv := fun o => by
                      apply Subtype.ext; ext x; simp only [Finset.mem_image]
                      constructor
                      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [Equiv.Perm.inv_def] using hz
                      · intro hx; exact ⟨a.1⁻¹ x, ⟨x, hx, rfl⟩, by simp [Equiv.Perm.inv_def]⟩ }
                map_one' := Equiv.ext fun o => Subtype.ext (by simp)
                map_mul' := fun a₁ a₂ => Equiv.ext fun ⟨o, ho⟩ => Subtype.ext (by
                  change o.image (a₁.1 * a₂.1) = (o.image a₂.1).image a₁.1
                  ext x
                  simp only [Finset.mem_image, Equiv.Perm.mul_apply]
                  constructor
                  · rintro ⟨y, hy, rfl⟩; exact ⟨a₂.1 y, ⟨y, hy, rfl⟩, rfl⟩
                  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩)
              }
              have hker_le : φ.ker ≤ actHom.ker := by
                intro a ha
                rw [MonoidHom.mem_ker]
                apply Equiv.ext
                rintro ⟨o, ho⟩
                apply Subtype.ext
                obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ho
                change (domainOrbit B x).image a.1 = domainOrbit B x
                ext y
                simp only [Finset.mem_image, mem_domainOrbit_iff]
                have haB : a.1 ∈ B := ⟨a, ha, rfl⟩
                constructor
                · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
                  exact ⟨a.1 * b, B.mul_mem haB hb, rfl⟩
                · rintro ⟨b, hb, rfl⟩
                  exact ⟨(a.1⁻¹ * b) x, ⟨a.1⁻¹ * b, B.mul_mem (B.inv_mem haB) hb, rfl⟩,
                    by simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]⟩
              let descQ : A ⧸ φ.ker →* Equiv.Perm {o : Finset (Fin n) // o ∈ orbSet} :=
                QuotientGroup.lift φ.ker actHom hker_le
              let isoQ : A ⧸ φ.ker ≃* Q := QuotientGroup.quotientKerEquivOfSurjective φ hφ
              let ψ : Q →* Equiv.Perm {o : Finset (Fin n) // o ∈ orbSet} :=
                descQ.comp isoQ.symm.toMonoidHom
              have hψ_ne_top : ψ.ker ≠ ⊤ := by
                simp only [IsDomainTransitive, not_forall] at hBtrans
                obtain ⟨u, _, v, _, huv⟩ := hBtrans
                obtain ⟨a, haA, hauv⟩ := htrans u (Finset.mem_univ u) v (Finset.mem_univ v)
                intro htop
                have ha_ker : φ ⟨a, haA⟩ ∈ ψ.ker := by rw [htop]; trivial
                have hact1 : actHom ⟨a, haA⟩ = 1 := by
                  have h1 : ψ (φ ⟨a, haA⟩) = 1 := MonoidHom.mem_ker.mp ha_ker
                  have h2 : isoQ.symm (φ ⟨a, haA⟩) = QuotientGroup.mk ⟨a, haA⟩ :=
                    isoQ.symm_apply_eq.mpr rfl
                  simpa [ψ, descQ, h2] using h1
                have ho_u : domainOrbit B u ∈ orbSet :=
                  Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
                have hfix := congrArg (fun p : Equiv.Perm {o : Finset (Fin n) // o ∈ orbSet} =>
                  (p ⟨domainOrbit B u, ho_u⟩).1) hact1
                have hv_in : v ∈ (domainOrbit B u).image a :=
                  Finset.mem_image.mpr ⟨u, (mem_domainOrbit_iff B u u).mpr ⟨1, B.one_mem, rfl⟩, hauv⟩
                have hfix' : (domainOrbit B u).image a = domainOrbit B u := by
                  simpa [actHom] using hfix
                rw [hfix'] at hv_in
                exact huv ((mem_domainOrbit_iff B u v).mp hv_in)
              have hψ_ker_bot : ψ.ker = ⊥ :=
                (Subgroup.Normal.eq_bot_or_eq_top (inferInstance : ψ.ker.Normal)).resolve_right
                  hψ_ne_top
              have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hψ_ker_bot
              have hcard_le : Fintype.card {o : Finset (Fin n) // o ∈ orbSet} ≤ n := by
                rw [Fintype.card_coe]
                exact horb_card_le
              exact ⟨(permEmbedOfCardLe hcard_le).comp ψ,
                (permEmbedOfCardLe_injective hcard_le).comp hψ_inj⟩
          · -- Intransitive case: split `Fin n = B₁ ⊔ B₂` into two nonempty `A`-invariant pieces
            -- of size `< n`. The kernel `K₁` of restricting `A` to `B₁` is normal in `A`, so
            -- `φ(K₁) ◁ Q` is either `⊥` (then `φ` factors through `Perm B₁`) or `⊤` (then `φ|_{K₁}`
            -- is surjective onto `Q` and `K₁` acts faithfully on `B₂`).
            obtain ⟨B₁, B₂, hB₁_ne, hB₂_ne, hdisj, hunion, hB₁_inv, hB₂_inv⟩ :=
              intransitive_domain_split (isDomainInvariant_univ A) htrans
            have hB₁_lt : B₁.card < n := by
              have hsum : B₁.card + B₂.card = n := by
                rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
              have hpos := Finset.card_pos.mpr hB₂_ne
              omega
            have hB₂_lt : B₂.card < n := by
              have hsum : B₁.card + B₂.card = n := by
                rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
              have hpos := Finset.card_pos.mpr hB₁_ne
              omega
            let e₁ : {x : Fin n // x ∈ B₁} ≃ Fin B₁.card :=
              Fintype.equivFinOfCardEq (Fintype.card_coe B₁)
            let res₁ : A →* Equiv.Perm (Fin B₁.card) := {
              toFun := fun a =>
                Equiv.permCongr e₁
                  { toFun := fun x => ⟨a.1 x.1, hB₁_inv a.1 a.2 x.1 x.2⟩
                    invFun := fun x => ⟨a.1⁻¹ x.1, hB₁_inv.inv_mem a.2 x.2⟩
                    left_inv := fun x => Subtype.ext (a.1.symm_apply_apply x.1)
                    right_inv := fun x => Subtype.ext (a.1.apply_symm_apply x.1) }
              map_one' := by ext i; simp [Equiv.permCongr_apply]
              map_mul' := fun a b => by ext i; simp [Equiv.permCongr_apply]
            }
            let K₁ : Subgroup A := res₁.ker
            have hK₁_norm : K₁.Normal := inferInstance
            have hIm_norm : (K₁.map φ).Normal := Subgroup.Normal.map hK₁_norm φ hφ
            rcases Subgroup.Normal.eq_bot_or_eq_top hIm_norm with hbot | htop
            · -- `φ` kills `K₁`, so `φ` descends to `res₁.range ≤ Perm (Fin B₁.card)`!
              have hK₁_le_ker : res₁.ker ≤ φ.ker := by
                intro a ha
                have hmem : φ a ∈ K₁.map φ := Subgroup.mem_map_of_mem φ ha
                rw [hbot, Subgroup.mem_bot] at hmem
                exact MonoidHom.mem_ker.mpr hmem
              let desc : A ⧸ res₁.ker →* Q := QuotientGroup.lift res₁.ker φ hK₁_le_ker
              let iso₁ : A ⧸ res₁.ker ≃* res₁.range := QuotientGroup.quotientKerEquivRange res₁
              let ψ : res₁.range →* Q := desc.comp iso₁.symm.toMonoidHom
              have hψ_surj : Function.Surjective ψ := by
                intro q
                obtain ⟨a, rfl⟩ := hφ q
                refine ⟨res₁.rangeRestrict a, ?_⟩
                have h1 : iso₁.symm (res₁.rangeRestrict a) = QuotientGroup.mk a :=
                  iso₁.symm_apply_eq.mpr rfl
                simp [ψ, desc, h1]
              obtain ⟨f', hf'⟩ := ih B₁.card hB₁_lt res₁.range ψ hψ_surj
              have hcard_le : Fintype.card (Fin B₁.card) ≤ n := by
                simpa using Nat.le_of_lt hB₁_lt
              exact ⟨(permEmbedOfCardLe hcard_le).comp f',
                (permEmbedOfCardLe_injective hcard_le).comp hf'⟩
            · -- `φ(K₁) = ⊤`, and `K₁` acts faithfully on `B₂` (size `< n`)!
              have hφK₁_surj : Function.Surjective (φ.comp K₁.subtype) := by
                intro q
                have hq : q ∈ K₁.map φ := by rw [htop]; trivial
                obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hq
                exact ⟨⟨a, ha⟩, rfl⟩
              let e₂ : {x : Fin n // x ∈ B₂} ≃ Fin B₂.card :=
                Fintype.equivFinOfCardEq (Fintype.card_coe B₂)
              let res₂ : K₁ →* Equiv.Perm (Fin B₂.card) := {
                toFun := fun a =>
                  Equiv.permCongr e₂
                    { toFun := fun x => ⟨a.1.1 x.1, hB₂_inv a.1.1 a.1.2 x.1 x.2⟩
                      invFun := fun x => ⟨a.1.1⁻¹ x.1, hB₂_inv.inv_mem a.1.2 x.2⟩
                      left_inv := fun x => Subtype.ext (a.1.1.symm_apply_apply x.1)
                      right_inv := fun x => Subtype.ext (a.1.1.apply_symm_apply x.1) }
                map_one' := by ext i; simp [Equiv.permCongr_apply]
                map_mul' := fun a b => by ext i; simp [Equiv.permCongr_apply]
              }
              have hres₂_inj : Function.Injective res₂ := by
                intro a b hab
                apply Subtype.ext
                apply Subtype.ext
                apply Equiv.ext
                intro x
                have hx_u : x ∈ B₁ ∪ B₂ := by rw [hunion]; exact Finset.mem_univ x
                rcases Finset.mem_union.mp hx_u with hx₁ | hx₂
                · have ha1 : res₁ a.1 = 1 := MonoidHom.mem_ker.mp a.2
                  have hb1 : res₁ b.1 = 1 := MonoidHom.mem_ker.mp b.2
                  have hax : a.1.1 x = x := by
                    have h := congrArg (fun p : Equiv.Perm (Fin B₁.card) => p (e₁ ⟨x, hx₁⟩)) ha1
                    have h' : e₁ ⟨a.1.1 x, hB₁_inv a.1.1 a.1.2 x hx₁⟩ = e₁ ⟨x, hx₁⟩ := by
                      simpa [res₁, Equiv.permCongr_apply] using h
                    exact congrArg Subtype.val (e₁.injective h')
                  have hbx : b.1.1 x = x := by
                    have h := congrArg (fun p : Equiv.Perm (Fin B₁.card) => p (e₁ ⟨x, hx₁⟩)) hb1
                    have h' : e₁ ⟨b.1.1 x, hB₁_inv b.1.1 b.1.2 x hx₁⟩ = e₁ ⟨x, hx₁⟩ := by
                      simpa [res₁, Equiv.permCongr_apply] using h
                    exact congrArg Subtype.val (e₁.injective h')
                  exact hax.trans hbx.symm
                · have h := congrArg (fun p : Equiv.Perm (Fin B₂.card) => p (e₂ ⟨x, hx₂⟩)) hab
                  have h' : e₂ ⟨a.1.1 x, hB₂_inv a.1.1 a.1.2 x hx₂⟩ =
                      e₂ ⟨b.1.1 x, hB₂_inv b.1.1 b.1.2 x hx₂⟩ := by
                    simpa [res₂, Equiv.permCongr_apply] using h
                  exact congrArg Subtype.val (e₂.injective h')
              let eK₁ : K₁ ≃* res₂.range := MulEquiv.ofBijective res₂.rangeRestrict
                ⟨fun a b h => hres₂_inj (congrArg Subtype.val h), res₂.rangeRestrict_surjective⟩
              let ψ : res₂.range →* Q := (φ.comp K₁.subtype).comp eK₁.symm.toMonoidHom
              have hψ_surj : Function.Surjective ψ := hφK₁_surj.comp eK₁.symm.surjective
              obtain ⟨f', hf'⟩ := ih B₂.card hB₂_lt res₂.range ψ hψ_surj
              have hcard_le : Fintype.card (Fin B₂.card) ≤ n := by
                simpa using Nat.le_of_lt hB₂_lt
              exact ⟨(permEmbedOfCardLe hcard_le).comp f',
                (permEmbedOfCardLe_injective hcard_le).comp hf'⟩

/-- The full symmetric group `Equiv.Perm (Fin d)` lies in `Γ_d`. -/
theorem inGammaD_perm (d : ℕ) : InGammaD d (Equiv.Perm (Fin d)) := by
  refine ⟨inferInstance, fun H N _ hsimp => ?_⟩
  exact simple_subquotient_perm_embeds d H (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- `Γ_d` is closed under injective group homomorphisms (hence subgroups and isomorphisms). -/
theorem InGammaD.of_injective {d : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : InGammaD d G) (f : H →* G) (hf : Function.Injective f) :
    InGammaD d H := by
  have : Finite G := hG.1
  have : Finite H := Finite.of_injective f hf
  refine ⟨inferInstance, fun K N _ hsimp => ?_⟩
  let K' : Subgroup G := K.map f
  let fK : K →* K' := {
    toFun := fun x => ⟨f x.1, Subgroup.mem_map_of_mem f x.2⟩
    map_one' := Subtype.ext (map_one f)
    map_mul' := fun a b => Subtype.ext (map_mul f a.1 b.1)
  }
  let eK : K ≃* K' := MulEquiv.ofBijective fK
    ⟨fun a b h => Subtype.ext (hf (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let N' : Subgroup K' := N.map eK.toMonoidHom
  have hN'_norm : N'.Normal := Subgroup.Normal.map inferInstance eK.toMonoidHom eK.surjective
  let eQ : K ⧸ N ≃* K' ⧸ N' := QuotientGroup.congr N N' eK rfl
  have : IsSimpleGroup (K' ⧸ N') := eQ.symm.isSimpleGroup
  obtain ⟨g, hg⟩ := hG.2 K' N' inferInstance
  exact ⟨g.comp eQ.toMonoidHom, hg.comp eQ.injective⟩

/-- `Γ_d` is closed under passing to subgroups. -/
theorem InGammaD.subgroup {d : ℕ} {G : Type*} [Group G] (hG : InGammaD d G) (H : Subgroup G) :
    InGammaD d H :=
  hG.of_injective H.subtype Subtype.val_injective

/-- `Γ_d` is closed under group isomorphisms. -/
theorem InGammaD.of_equiv {d : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : InGammaD d G) (e : H ≃* G) :
    InGammaD d H :=
  hG.of_injective e.toMonoidHom e.injective

/-- `Γ_d` is closed under surjective homomorphisms (quotients). -/
theorem InGammaD.of_surjective {d : ℕ} {G Q : Type*} [Group G] [Group Q]
    (hG : InGammaD d G) (φ : G →* Q) (hφ : Function.Surjective φ) :
    InGammaD d Q := by
  have : Finite G := hG.1
  have : Finite Q := Finite.of_surjective φ hφ
  refine ⟨inferInstance, fun H N _ hsimp => ?_⟩
  let H' : Subgroup G := H.comap φ
  let φH : H' →* H := {
    toFun := fun x => ⟨φ x.1, x.2⟩
    map_one' := Subtype.ext (map_one φ)
    map_mul' := fun a b => Subtype.ext (map_mul φ a.1 b.1)
  }
  have hφH_surj : Function.Surjective φH := by
    intro y
    obtain ⟨g, hg⟩ := hφ y.1
    refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
    show φ g ∈ H
    rw [hg]
    exact y.2
  let ψ : H' →* H ⧸ N := (QuotientGroup.mk' N).comp φH
  have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective N).comp hφH_surj
  let eQ : H' ⧸ ψ.ker ≃* H ⧸ N := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
  have : IsSimpleGroup (H' ⧸ ψ.ker) := eQ.isSimpleGroup
  obtain ⟨g, hg⟩ := hG.2 H' ψ.ker inferInstance
  exact ⟨g.comp eQ.symm.toMonoidHom, hg.comp eQ.symm.injective⟩

/-- `Γ_d` is closed under group extensions: if `K ◁ G`, `K ∈ Γ_d`, and `G ⧸ K ∈ Γ_d`, then
`G ∈ Γ_d`. -/
theorem InGammaD.of_extension {d : ℕ} {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (hK : InGammaD d K) (hQ : InGammaD d (G ⧸ K)) :
    InGammaD d G := by
  have : Finite K := hK.1
  have : Finite (G ⧸ K) := hQ.1
  have : Finite G := by
    have hK_ne : Nat.card K ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
    have hQ_ne : K.index ≠ 0 := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
    exact Nat.finite_of_card_ne_zero (by
      rw [← Subgroup.card_mul_index K]
      exact mul_ne_zero hK_ne hQ_ne)
  refine ⟨inferInstance, fun H N _ hsimp => ?_⟩
  let π : H →* H ⧸ N := QuotientGroup.mk' N
  let M : Subgroup H := K.subgroupOf H
  have hM_norm : M.Normal := Subgroup.Normal.subgroupOf inferInstance H
  have hIm_norm : (M.map π).Normal := Subgroup.Normal.map hM_norm π (QuotientGroup.mk'_surjective N)
  rcases Subgroup.Normal.eq_bot_or_eq_top hIm_norm with hbot | htop
  · -- `M ≤ N`, so `π` factors through `H ⧸ M ↪ G ⧸ K`.
    have hM_le_N : M ≤ N := by
      intro x hx
      have hmem : π x ∈ M.map π := Subgroup.mem_map_of_mem π hx
      rw [hbot, Subgroup.mem_bot] at hmem
      exact (QuotientGroup.eq_one_iff x).mp hmem
    let incQ : H →* G ⧸ K := (QuotientGroup.mk' K).comp H.subtype
    have hker_incQ : incQ.ker = M := by
      ext x
      change QuotientGroup.mk' K x.1 = 1 ↔ x.1 ∈ K
      exact QuotientGroup.eq_one_iff x.1
    let desc : H ⧸ M →* H ⧸ N := QuotientGroup.lift M π (fun x hx =>
      (QuotientGroup.eq_one_iff x).mpr (hM_le_N hx))
    have hdesc_surj : Function.Surjective desc := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
      exact ⟨QuotientGroup.mk x, rfl⟩
    let isoImg : H ⧸ incQ.ker ≃* incQ.range := QuotientGroup.quotientKerEquivRange incQ
    let isoM : H ⧸ M ≃* H ⧸ incQ.ker := QuotientGroup.congr M incQ.ker (MulEquiv.refl H) (by
      simp [hker_incQ])
    have hImg_gamma : InGammaD d incQ.range := hQ.subgroup incQ.range
    have hHM_gamma : InGammaD d (H ⧸ M) := hImg_gamma.of_equiv (isoM.trans isoImg)
    have hHN_gamma : InGammaD d (H ⧸ N) := hHM_gamma.of_surjective desc hdesc_surj
    let eId : (⊤ : Subgroup (H ⧸ N)) ⧸ (⊥ : Subgroup (⊤ : Subgroup (H ⧸ N))) ≃* H ⧸ N :=
      (QuotientGroup.quotientBot (G := (⊤ : Subgroup (H ⧸ N)))).trans Subgroup.topEquiv
    have : IsSimpleGroup ((⊤ : Subgroup (H ⧸ N)) ⧸ (⊥ : Subgroup (⊤ : Subgroup (H ⧸ N)))) :=
      eId.isSimpleGroup
    obtain ⟨f, hf⟩ := hHN_gamma.2 ⊤ ⊥ inferInstance
    exact ⟨f.comp eId.symm.toMonoidHom, hf.comp eId.symm.injective⟩
  · -- `π(M) = ⊤`, so `H ⧸ N` is a quotient of `M ≤ K`.
    let φM : M →* H ⧸ N := π.comp M.subtype
    have hφM_surj : Function.Surjective φM := by
      intro q
      have hq : q ∈ M.map π := by rw [htop]; trivial
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hq
      exact ⟨⟨x, hx⟩, rfl⟩
    let incK : M →* K := {
      toFun := fun x => ⟨x.1.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
    }
    have hincK_inj : Function.Injective incK := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : K => (x : G)) h))
    have hM_gamma : InGammaD d M := hK.of_injective incK hincK_inj
    have hHN_gamma : InGammaD d (H ⧸ N) := hM_gamma.of_surjective φM hφM_surj
    let eId : (⊤ : Subgroup (H ⧸ N)) ⧸ (⊥ : Subgroup (⊤ : Subgroup (H ⧸ N))) ≃* H ⧸ N :=
      (QuotientGroup.quotientBot (G := (⊤ : Subgroup (H ⧸ N)))).trans Subgroup.topEquiv
    have : IsSimpleGroup ((⊤ : Subgroup (H ⧸ N)) ⧸ (⊥ : Subgroup (⊤ : Subgroup (H ⧸ N)))) :=
      eId.isSimpleGroup
    obtain ⟨f, hf⟩ := hHN_gamma.2 ⊤ ⊥ inferInstance
    exact ⟨f.comp eId.symm.toMonoidHom, hf.comp eId.symm.injective⟩

/-- `Γ_d` is closed under binary products. -/
theorem InGammaD.prod {d : ℕ} {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : InGammaD d G₁) (h₂ : InGammaD d G₂) :
    InGammaD d (G₁ × G₂) := by
  let proj₂ : G₁ × G₂ →* G₂ := MonoidHom.snd G₁ G₂
  let K : Subgroup (G₁ × G₂) := proj₂.ker
  have : K.Normal := inferInstance
  have hK : InGammaD d K := by
    let e₁ : K ≃* G₁ := {
      toFun := fun x => x.1.1
      invFun := fun g => ⟨(g, 1), rfl⟩
      left_inv := fun ⟨⟨a, b⟩, hb⟩ => by
        have hb1 : b = 1 := hb
        subst hb1
        rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
    }
    exact h₁.of_equiv e₁
  have hQ : InGammaD d ((G₁ × G₂) ⧸ K) := by
    let e₂ : (G₁ × G₂) ⧸ K ≃* G₂ :=
      QuotientGroup.quotientKerEquivOfSurjective proj₂ Prod.snd_surjective
    exact h₂.of_equiv e₂
  exact InGammaD.of_extension K hK hQ

/-- Trivial (subsingleton) groups lie in `Γ_d` for every `d`. -/
theorem inGammaD_of_subsingleton (d : ℕ) {G : Type*} [Group G] [Subsingleton G] :
    InGammaD d G := by
  refine ⟨inferInstance, fun H N _ hsimp => ?_⟩
  exfalso
  obtain ⟨q₁, q₂, hne⟩ := (inferInstance : Nontrivial (H ⧸ N))
  obtain ⟨a₁, rfl⟩ := QuotientGroup.mk'_surjective N q₁
  obtain ⟨a₂, rfl⟩ := QuotientGroup.mk'_surjective N q₂
  exact hne (congrArg (QuotientGroup.mk' N) (Subtype.ext (Subsingleton.elim a₁.1 a₂.1)))

/-- `Γ_d` is closed under finite `Fin k`-indexed products. -/
theorem InGammaD.pi_fin {d : ℕ} :
    ∀ {k : ℕ} {Gs : Fin k → Type*} [∀ i, Group (Gs i)],
      (∀ i, InGammaD d (Gs i)) → InGammaD d (∀ i : Fin k, Gs i)
  | 0, Gs, _, _ => inGammaD_of_subsingleton d
  | k + 1, Gs, _, hGs => by
      let e : (∀ i : Fin (k + 1), Gs i) ≃* Gs 0 × (∀ j : Fin k, Gs j.succ) := {
        toFun := fun f => (f 0, fun j => f j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by funext j; rfl)
        map_mul' := fun _ _ => rfl
      }
      have htail : InGammaD d (∀ j : Fin k, Gs j.succ) :=
        InGammaD.pi_fin (fun j => hGs j.succ)
      exact (InGammaD.prod (hGs 0) htail).of_equiv e

/-- `Γ_d` is closed under arbitrary finite-index products (`[Fintype ι]`). -/
theorem InGammaD.pi {d : ℕ} {ι : Type*} [Fintype ι] {Gs : ι → Type*} [∀ i, Group (Gs i)]
    (hGs : ∀ i, InGammaD d (Gs i)) :
    InGammaD d (∀ i : ι, Gs i) := by
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcast : ∀ (a b : ι) (hab : a = b) (f : ∀ i, Gs i), (hab ▸ f a) = f b := by
    rintro a _ rfl _
    rfl
  have hcast_symm : ∀ (j₁ j₂ : Fin (Fintype.card ι)) (hj : j₁ = j₂)
      (g : ∀ j : Fin (Fintype.card ι), Gs (eqv.symm j)),
      (congrArg eqv.symm hj ▸ g j₁) = g j₂ := by
    rintro j₁ _ rfl _
    rfl
  let e : (∀ i : ι, Gs i) ≃* (∀ j : Fin (Fintype.card ι), Gs (eqv.symm j)) := {
    toFun := fun f j => f (eqv.symm j)
    invFun := fun g i => eqv.symm_apply_apply i ▸ g (eqv i)
    left_inv := fun f => by
      funext i
      exact hcast (eqv.symm (eqv i)) i (eqv.symm_apply_apply i) f
    right_inv := fun g => by
      funext j
      exact hcast_symm (eqv (eqv.symm j)) j (eqv.apply_symm_apply j) g
    map_mul' := fun _ _ => rfl
  }
  exact (InGammaD.pi_fin (fun j => hGs (eqv.symm j))).of_equiv e

/-- Monotonicity of `Γ_d`: if `d₁ ≤ d₂`, then `Γ_{d₁} ⊆ Γ_{d₂}`. -/
theorem InGammaD.mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {G : Type*} [Group G] (hG : InGammaD d₁ G) :
    InGammaD d₂ G := by
  refine ⟨hG.1, fun H N _ hsimp => ?_⟩
  obtain ⟨f, hf⟩ := hG.2 H N hsimp
  have hcard : Fintype.card (Fin d₁) ≤ d₂ := by simpa using hle
  exact ⟨(permEmbedOfCardLe hcard).comp f, (permEmbedOfCardLe_injective hcard).comp hf⟩

/-- Induction helper showing every finite group in `Γ_2` of order `≤ m` is a `2`-group. -/
private theorem isTwoGroup_of_inGammaD_two :
    ∀ m : ℕ, ∀ {K : Type*} [Group K] [Finite K],
      Nat.card K ≤ m → InGammaD 2 K → IsPGroup 2 K
  | 0, K, _, _, hm, _ => by
      have := Nat.card_pos (α := K)
      omega
  | m + 1, K, _, _, hm, hK => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      by_cases hcard1 : Nat.card K = 1
      · exact IsPGroup.of_card (n := 0) (by simpa using hcard1)
      · have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by
          have := Nat.card_pos (α := K); omega)
        -- Choose a proper normal subgroup `N ◁ K` of maximum cardinality.
        let propNormCards : Finset ℕ :=
          (Finset.range (Nat.card K)).filter
            (fun c => ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊤ ∧ Nat.card N = c)
        have hne_c : propNormCards.Nonempty := by
          refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
            ⟨⊥, inferInstance, bot_ne_top, by simp⟩⟩⟩
          have := Nat.card_pos (α := K); omega
        let cMax := propNormCards.max' hne_c
        have hcMax_mem : cMax ∈ propNormCards := Finset.max'_mem propNormCards hne_c
        obtain ⟨N, hN_norm, hN_ne_top, hN_card⟩ := (Finset.mem_filter.mp hcMax_mem).2
        have : N.Normal := hN_norm
        have hQ_nt : Nontrivial (K ⧸ N) := by
          obtain ⟨g, hg⟩ : ∃ g : K, g ∉ N := by
            by_contra hall
            push Not at hall
            exact hN_ne_top (eq_top_iff.mpr fun g _ => hall g)
          exact ⟨⟨QuotientGroup.mk' N g, 1, fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
        have hQ_simp : IsSimpleGroup (K ⧸ N) := by
          refine ⟨fun M hM => ?_⟩
          let M' : Subgroup K := M.comap (QuotientGroup.mk' N)
          have hM'_norm : M'.Normal := Subgroup.Normal.comap hM (QuotientGroup.mk' N)
          have hN_le_M' : N ≤ M' := by
            intro x hx
            show QuotientGroup.mk' N x ∈ M
            have hx1 : QuotientGroup.mk' N x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
            rw [hx1]
            exact M.one_mem
          by_cases hM'_top : M' = ⊤
          · right
            rw [eq_top_iff]
            intro q _
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
            have : x ∈ M' := by rw [hM'_top]; trivial
            exact this
          · left
            have hM'_card_lt : Nat.card M' < Nat.card K := by
              have hmul := Subgroup.card_mul_index M'
              have hidx_gt : 1 < M'.index := by
                have hne1 : M'.index ≠ 1 := mt Subgroup.index_eq_one.mp hM'_top
                have hpos : 0 < M'.index := Subgroup.index_ne_zero_of_finite.bot_lt
                omega
              have hpos : 0 < Nat.card M' := Nat.card_pos
              nlinarith
            have hM'_le_cMax : Nat.card M' ≤ cMax :=
              Finset.le_max' propNormCards (Nat.card M')
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM'_card_lt,
                  ⟨M', hM'_norm, hM'_top, rfl⟩⟩)
            have hM'_eq_N : M' = N :=
              (Subgroup.eq_of_le_of_card_ge hN_le_M' (by rw [hN_card]; exact hM'_le_cMax)).symm
            rw [eq_bot_iff]
            intro q hq
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
            have hx : x ∈ N := by rw [← hM'_eq_N]; exact hq
            exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
        let eTop : (⊤ : Subgroup K) ⧸ N.subgroupOf ⊤ ≃* K ⧸ N :=
          QuotientGroup.congr (N.subgroupOf ⊤) N Subgroup.topEquiv (by
            ext x; simp [Subgroup.mem_map, Subgroup.mem_subgroupOf])
        have : IsSimpleGroup ((⊤ : Subgroup K) ⧸ N.subgroupOf ⊤) := eTop.isSimpleGroup
        obtain ⟨f, hf⟩ := hK.2 ⊤ (N.subgroupOf ⊤) inferInstance
        have hQ_card_le : Nat.card (K ⧸ N) ≤ 2 := by
          have h1 : Nat.card ((⊤ : Subgroup K) ⧸ N.subgroupOf ⊤) ≤ Nat.card (Equiv.Perm (Fin 2)) :=
            Nat.card_le_card_of_injective f hf
          rw [Nat.card_congr eTop.toEquiv] at h1
          simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using h1
        have hQ_card_ge : 2 ≤ Nat.card (K ⧸ N) := Finite.one_lt_card_iff_nontrivial.mpr hQ_nt
        have hQ_card : Nat.card (K ⧸ N) = 2 := le_antisymm hQ_card_le hQ_card_ge
        have hN_card_lt : Nat.card N ≤ m := by
          have hmul := Subgroup.card_mul_index N
          rw [Subgroup.index_eq_card, hQ_card] at hmul
          have hpos : 0 < Nat.card N := Nat.card_pos
          omega
        have hN_p2 : IsPGroup 2 N := isTwoGroup_of_inGammaD_two m hN_card_lt (hK.subgroup N)
        obtain ⟨r, hr⟩ := (IsPGroup.iff_card (p := 2)).mp hN_p2
        have hK_card : Nat.card K = 2 ^ (r + 1) := by
          have hmul := Subgroup.card_mul_index N
          rw [hr, Subgroup.index_eq_card, hQ_card] at hmul
          rw [pow_succ, hmul]
        exact IsPGroup.of_card hK_card

/-- **Exact Characterization of `Γ_2` (`inGammaD_two_iff_isTwoGroup`):**
A finite group lies in `Γ_2` if and only if it is a `2`-group. -/
theorem inGammaD_two_iff_isTwoGroup {G : Type*} [Group G] [Finite G] :
    InGammaD 2 G ↔ IsPGroup 2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hG
    exact isTwoGroup_of_inGammaD_two (Nat.card G) le_rfl hG
  · intro h2
    refine ⟨inferInstance, fun H N _ hsimp => ?_⟩
    have hQ2 : IsPGroup 2 (H ⧸ N) := (h2.to_subgroup H).to_quotient N
    have hZnt : Nontrivial (Subgroup.center (H ⧸ N)) := hQ2.center_nontrivial
    have hZ_top : Subgroup.center (H ⧸ N) = ⊤ :=
      (Subgroup.Normal.eq_bot_or_eq_top
        (inferInstance : (Subgroup.center (H ⧸ N)).Normal)).resolve_left
        (fun hbot => by
          obtain ⟨a, b, hab⟩ := hZnt
          have ha : a.1 = 1 := by simpa [hbot] using a.2
          have hb : b.1 = 1 := by simpa [hbot] using b.2
          exact hab (Subtype.ext (ha.trans hb.symm)))
    obtain ⟨z, _, hzord⟩ := isPGroup_exists_central_order_prime hQ2
    let C : Subgroup (H ⧸ N) := Subgroup.zpowers z
    have hC_norm : C.Normal := Subgroup.normal_of_le_center (by rw [hZ_top]; exact le_top)
    have hC_ne_bot : C ≠ ⊥ := by
      intro hbot
      have hz1 : z = 1 := by
        have : z ∈ C := Subgroup.mem_zpowers z
        simpa [hbot] using this
      rw [hz1, orderOf_one] at hzord
      omega
    have hC_top : C = ⊤ := (Subgroup.Normal.eq_bot_or_eq_top hC_norm).resolve_left hC_ne_bot
    have hQ_card : Nat.card (H ⧸ N) = 2 := by
      calc
        Nat.card (H ⧸ N) = Nat.card (⊤ : Subgroup (H ⧸ N)) := (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
        _ = Nat.card C := by rw [hC_top]
        _ = orderOf z := Nat.card_zpowers z
        _ = 2 := hzord
    -- Every group of order `2` embeds into `Equiv.Perm (Fin 2)` via its left-regular action!
    let _ : Fintype (H ⧸ N) := Fintype.ofFinite (H ⧸ N)
    let eQ : H ⧸ N ≃ Fin 2 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hQ_card])
    let reg : H ⧸ N →* Equiv.Perm (Fin 2) := {
      toFun := fun q => Equiv.permCongr eQ (Equiv.mulLeft q)
      map_one' := by ext i; simp [Equiv.permCongr_apply]
      map_mul' := fun a b => by ext i; simp [Equiv.permCongr_apply]
    }
    refine ⟨reg, fun a b hab => ?_⟩
    have h1 := congrArg (fun p : Equiv.Perm (Fin 2) => eQ.symm (p (eQ 1))) hab
    simpa [reg, Equiv.permCongr_apply] using h1

/-- **Existence of a Primitive-Quotient Block System for Any Transitive Finite Group Action:**
Every finite group `G ≤ Equiv.Perm (Fin n)` acting transitively on a `G`-invariant domain `B`
with `2 ≤ |B|` admits a `BlockSystem G B` with `m = 𝓑.blocks.card ≥ 2` equal-size blocks
(`b.card * m = B.card`) whose induced block-action image `P = (blockActionHom 𝓑).range` acts
preprimitively on the `m` blocks. -/
theorem transitive_has_primitive_block_system {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {B : Finset (Fin n)} (hB : IsDomainInvariant G B) (htrans : IsDomainTransitive G B)
    (hcard : 2 ≤ B.card) :
    ∃ 𝓑 : BlockSystem G B,
      2 ≤ 𝓑.blocks.card ∧
      (∀ b ∈ 𝓑.blocks, b.card * 𝓑.blocks.card = B.card) ∧
      MulAction.IsPreprimitive (blockActionHom 𝓑).range {b : Finset (Fin n) // b ∈ 𝓑.blocks} := by
  obtain ⟨a, haB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨b₀, hb₀B, hb₀a⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) a
  let S : Subgroup G := {
    carrier := {g : G | g.1 a = a}
    mul_mem' := fun {x y} hx hy => by
      change (x.1 * y.1) a = a
      rw [Equiv.Perm.mul_apply, hy, hx]
    one_mem' := rfl
    inv_mem' := fun {x} hx => by
      change x.1⁻¹ a = a
      calc
        x.1⁻¹ a = x.1⁻¹ (x.1 a) := by rw [hx]
        _ = a := x.1.symm_apply_apply a
  }
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg, hga⟩ := htrans a haB b₀ hb₀B
    have hgS : (⟨g, hg⟩ : G) ∈ S := by rw [htop]; trivial
    exact hb₀a (hga.symm.trans hgS)
  -- Pick a maximal proper subgroup `M` of `G` containing `S` (maximum cardinality `< |G|`).
  let candCards : Finset ℕ :=
    (Finset.range (Nat.card G)).filter
      (fun c => ∃ M : Subgroup G, S ≤ M ∧ M ≠ ⊤ ∧ Nat.card M = c)
  have hS_card_lt : Nat.card S < Nat.card G := by
    have hmul := Subgroup.card_mul_index S
    have hidx_gt : 1 < S.index := by
      have hne1 : S.index ≠ 1 := mt Subgroup.index_eq_one.mp hS_ne_top
      have hpos : 0 < S.index := Subgroup.index_ne_zero_of_finite.bot_lt
      omega
    have hpos : 0 < Nat.card S := Nat.card_pos
    nlinarith
  have hne_c : candCards.Nonempty :=
    ⟨Nat.card S, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hS_card_lt, ⟨S, le_rfl, hS_ne_top, rfl⟩⟩⟩
  let cMax := candCards.max' hne_c
  obtain ⟨M, hSM, hM_ne_top, hM_card⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem candCards hne_c)).2
  have hM_coatom : IsCoatom M := by
    refine ⟨hM_ne_top, fun L hML => ?_⟩
    by_contra hL_ne_top
    have hL_card_lt : Nat.card L < Nat.card G := by
      have hmul := Subgroup.card_mul_index L
      have hidx_gt : 1 < L.index := by
        have hne1 : L.index ≠ 1 := mt Subgroup.index_eq_one.mp hL_ne_top
        have hpos : 0 < L.index := Subgroup.index_ne_zero_of_finite.bot_lt
        omega
      have hpos : 0 < Nat.card L := Nat.card_pos
      nlinarith
    have hL_le : Nat.card L ≤ cMax :=
      Finset.le_max' candCards (Nat.card L)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL_card_lt,
          ⟨L, le_trans hSM (le_of_lt hML), hL_ne_top, rfl⟩⟩)
    have hEq : M = L := Subgroup.eq_of_le_of_card_ge (le_of_lt hML) (by rw [hM_card]; exact hL_le)
    exact (ne_of_lt hML) hEq
  let Mperm : Subgroup (Equiv.Perm (Fin n)) := M.map G.subtype
  let B₀ : Finset (Fin n) := domainOrbit Mperm a
  have hB₀_sub : B₀ ⊆ B := by
    intro x hx
    obtain ⟨m, ⟨mG, _, rfl⟩, rfl⟩ := (mem_domainOrbit_iff Mperm a x).mp hx
    exact hB mG.1 mG.2 a haB
  have hB₀_stab : ∀ g : G, g.1 a ∈ B₀ ↔ g ∈ M := by
    intro g
    constructor
    · intro hga
      obtain ⟨m, ⟨mG, hmM, rfl⟩, hmg⟩ := (mem_domainOrbit_iff Mperm a (g.1 a)).mp hga
      have hdiff : mG⁻¹ * g ∈ S := by
        change (mG.1⁻¹ * g.1) a = a
        rw [Equiv.Perm.mul_apply, ← hmg]
        exact mG.1.symm_apply_apply a
      have hprod := M.mul_mem hmM (hSM hdiff)
      simpa [mul_assoc] using hprod
    · intro hgM
      exact (mem_domainOrbit_iff Mperm a (g.1 a)).mpr ⟨g.1, ⟨g, hgM, rfl⟩, rfl⟩
  have hB₀_img : ∀ g : G, B₀.image g.1 = B₀ ↔ g ∈ M := by
    intro g
    constructor
    · intro heq
      have hga : g.1 a ∈ B₀ := by
        rw [← heq]
        exact Finset.mem_image_of_mem g.1 ((mem_domainOrbit_iff Mperm a a).mpr ⟨1, Mperm.one_mem, rfl⟩)
      exact (hB₀_stab g).mp hga
    · intro hgM
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨m, ⟨mG, hmM, rfl⟩, rfl⟩ := (mem_domainOrbit_iff Mperm a y).mp hy
        exact (mem_domainOrbit_iff Mperm a _).mpr ⟨g.1 * mG.1, ⟨g * mG, M.mul_mem hgM hmM, rfl⟩, rfl⟩
      · intro hx
        obtain ⟨m, ⟨mG, hmM, rfl⟩, rfl⟩ := (mem_domainOrbit_iff Mperm a x).mp hx
        refine ⟨(g⁻¹ * mG).1 a,
          (mem_domainOrbit_iff Mperm a _).mpr ⟨(g⁻¹ * mG).1, ⟨g⁻¹ * mG, M.mul_mem (M.inv_mem hgM) hmM, rfl⟩, rfl⟩, ?_⟩
        change g.1 ((g.1⁻¹ * mG.1) a) = mG.1 a
        rw [Equiv.Perm.mul_apply]
        exact g.1.apply_symm_apply (mG.1 a)
  let blocks : Finset (Finset (Fin n)) := Finset.univ.image (fun g : G => B₀.image g.1)
  have hblock_ne : ∀ b ∈ blocks, b.Nonempty := by
    intro b hb
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨g.1 a, Finset.mem_image_of_mem g.1
      ((mem_domainOrbit_iff Mperm a a).mpr ⟨1, Mperm.one_mem, rfl⟩)⟩
  have hblock_disj : (blocks : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, id, id, Finset.disjoint_left]
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₁)
    obtain ⟨g₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₂)
    intro x hx₁ hx₂
    obtain ⟨y₁, hy₁, hy₁x⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y₂, hy₂, hy₂x⟩ := Finset.mem_image.mp hx₂
    obtain ⟨m₁, ⟨m₁G, hm₁M, rfl⟩, rfl⟩ := (mem_domainOrbit_iff Mperm a y₁).mp hy₁
    obtain ⟨m₂, ⟨m₂G, hm₂M, rfl⟩, rfl⟩ := (mem_domainOrbit_iff Mperm a y₂).mp hy₂
    have hdiff : (g₁ * m₁G)⁻¹ * (g₂ * m₂G) ∈ S := by
      change ((g₁.1 * m₁G.1)⁻¹ * (g₂.1 * m₂G.1)) a = a
      rw [Equiv.Perm.mul_apply]
      have h12 : (g₂.1 * m₂G.1) a = (g₁.1 * m₁G.1) a := by
        change g₂.1 (m₂G.1 a) = g₁.1 (m₁G.1 a)
        exact hy₂x.trans hy₁x.symm
      rw [h12]
      exact (g₁.1 * m₁G.1).symm_apply_apply a
    have hg12 : g₁⁻¹ * g₂ ∈ M := by
      have h1 : m₁G⁻¹ * (g₁⁻¹ * g₂) * m₂G ∈ M := by
        have := hSM hdiff
        simpa [mul_assoc, mul_inv_rev] using this
      have h2 := M.mul_mem hm₁M (M.mul_mem h1 (M.inv_mem hm₂M))
      simpa [mul_assoc] using h2
    apply hne
    have himg := (hB₀_img (g₁⁻¹ * g₂)).mpr hg12
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← himg] at hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨u, hu, by simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(g₁⁻¹ * g₂).1 u, ?_, by simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]⟩
      rw [← himg]
      exact Finset.mem_image_of_mem _ hu
  have hbiUnion : blocks.biUnion id = B := by
    ext x
    simp only [Finset.mem_biUnion, id, blocks, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, hx⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact hB g.1 g.2 y (hB₀_sub hy)
    · intro hx
      obtain ⟨g, hg, rfl⟩ := htrans a haB x hx
      refine ⟨B₀.image g, ⟨⟨g, hg⟩, rfl⟩,
        Finset.mem_image_of_mem g ((mem_domainOrbit_iff Mperm a a).mpr ⟨1, Mperm.one_mem, rfl⟩)⟩
  have hinv : ∀ g ∈ G, ∀ b ∈ blocks, b.image g ∈ blocks := by
    intro g hg b hb
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨⟨g, hg⟩ * g₁, Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨g₁.1 y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  let 𝓑 : BlockSystem G B := {
    blocks := blocks
    nonempty_block := hblock_ne
    pairwise_disjoint := hblock_disj
    biUnion_eq := hbiUnion
    invariant := hinv
  }
  have hB₀_mem : B₀ ∈ 𝓑.blocks := by
    refine Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
  have hcard_each : ∀ b ∈ 𝓑.blocks, b.card = B₀.card := by
    intro b hb
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.card_image_of_injective B₀ g.1.injective
  have hcard_mul : ∀ b ∈ 𝓑.blocks, b.card * 𝓑.blocks.card = B.card := by
    intro b hb
    have hsum : B.card = ∑ c ∈ 𝓑.blocks, c.card := by
      calc
        B.card = (𝓑.blocks.biUnion id).card := by rw [𝓑.biUnion_eq]
        _ = ∑ c ∈ 𝓑.blocks, c.card := Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne =>
            𝓑.pairwise_disjoint hc₁ hc₂ hne)
    rw [hsum, Finset.sum_congr rfl (fun c hc => hcard_each c hc), Finset.sum_const, smul_eq_mul,
      hcard_each b hb, mul_comm]
  have hm_ge_two : 2 ≤ 𝓑.blocks.card := by
    obtain ⟨g, hgM⟩ : ∃ g : G, g ∉ M := by
      by_contra hall
      push Not at hall
      exact hM_ne_top (eq_top_iff.mpr fun g _ => hall g)
    have hmem2 : B₀.image g.1 ∈ 𝓑.blocks := Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
    have hne : B₀.image g.1 ≠ B₀ := mt (hB₀_img g).mp hgM
    exact Finset.one_lt_card.mpr ⟨B₀.image g.1, hmem2, B₀, hB₀_mem, hne⟩
  -- Prove preprimitivity via `isCoatom_stabilizer_iff_preprimitive` on the `G`-action, then transfer
  -- to `(blockActionHom 𝓑).range`!
  let _ : MulAction G {b : Finset (Fin n) // b ∈ 𝓑.blocks} :=
    MulAction.compHom {b : Finset (Fin n) // b ∈ 𝓑.blocks} (blockActionHom 𝓑)
  have hG_trans : MulAction.IsPretransitive G {b : Finset (Fin n) // b ∈ 𝓑.blocks} := by
    constructor
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨g₂, _, rfl⟩ := Finset.mem_image.mp hb₂
    refine ⟨g₂ * g₁⁻¹, Subtype.ext ?_⟩
    change (B₀.image g₁.1).image (g₂.1 * g₁.1⁻¹) = B₀.image g₂.1
    ext x
    simp only [Finset.mem_image, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by simp [Equiv.Perm.inv_def]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g₁.1 y, ⟨y, hy, rfl⟩, by simp [Equiv.Perm.inv_def]⟩
  have hnt : Nontrivial {b : Finset (Fin n) // b ∈ 𝓑.blocks} := by
    have : 1 < Fintype.card {b : Finset (Fin n) // b ∈ 𝓑.blocks} := by
      rw [Fintype.card_coe]; omega
    exact Fintype.one_lt_card_iff_nontrivial.mp this
  have hstab_eq : MulAction.stabilizer G (⟨B₀, hB₀_mem⟩ : {b : Finset (Fin n) // b ∈ 𝓑.blocks}) = M := by
    ext g
    simp only [MulAction.mem_stabilizer_iff]
    change (⟨B₀.image g.1, _⟩ : {b : Finset (Fin n) // b ∈ 𝓑.blocks}) = ⟨B₀, hB₀_mem⟩ ↔ g ∈ M
    rw [Subtype.ext_iff]
    exact hB₀_img g
  have hG_prim : MulAction.IsPreprimitive G {b : Finset (Fin n) // b ∈ 𝓑.blocks} := by
    rw [← MulAction.isCoatom_stabilizer_iff_preprimitive (G := G) ⟨B₀, hB₀_mem⟩, hstab_eq]
    exact hM_coatom
  have hP_prim :
      MulAction.IsPreprimitive (blockActionHom 𝓑).range {b : Finset (Fin n) // b ∈ 𝓑.blocks} := by
    let fId : {b : Finset (Fin n) // b ∈ 𝓑.blocks} →ₑ[(blockActionHom 𝓑).rangeRestrict]
        {b : Finset (Fin n) // b ∈ 𝓑.blocks} :=
      { toFun := id, map_smul' := fun _ _ => rfl }
    exact (MulAction.isPreprimitive_congr (f := fId)
      (blockActionHom 𝓑).rangeRestrict_surjective Function.bijective_id).mp hG_prim
  exact ⟨𝓑, hm_ge_two, hcard_mul, hP_prim⟩

/-! ## Section 5: Verified Luks Recursion Trees and Polynomial Call Bounds -/

/-- The coset represented by an optional `(σ, H)` output of Luks's `ColorIso` recursion:
`none` represents `∅`, and `some (σ, H)` represents the left coset `{σ * h | h ∈ H}`. -/
def cosetOfOption {n : ℕ} :
    Option (Equiv.Perm (Fin n) × Subgroup (Equiv.Perm (Fin n))) → Set (Equiv.Perm (Fin n))
  | none => ∅
  | some (σ, H) => {π | ∃ h ∈ H, π = σ * h}

/-- Explicit recursion-tree witness for Luks's divide-and-conquer `ColorIso` algorithm on
`colorIsoCoset G τ B x y`. Every node records the exact decomposition used (base leaf, intransitive
orbit split, or imprimitive block split into `|T|` cosets, each chained across the `m` blocks). -/
inductive LuksColorIsoTree {n : ℕ} {C : Type*} (x y : Fin n → C) :
    Subgroup (Equiv.Perm (Fin n)) → Equiv.Perm (Fin n) → Finset (Fin n) → Type _ where
  -- Base case `|B| ≤ 1`: test `∀ i ∈ B, x (τ i) = y i` directly in `1` leaf call.
  | leaf (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)) (B : Finset (Fin n))
      (hB : IsDomainInvariant G B) (hcard : B.card ≤ 1) :
      LuksColorIsoTree x y G τ B
  -- Intransitive / orbit-chain split `B = B₁ ∪ B₂`: solve `B₁` first; if nonempty with witness
  -- `σ₁`, solve `B₂` over `(colorAut G B₁ y, σ₁)` with zero branching.
  | orbitSplit (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
      (B₁ B₂ : Finset (Fin n)) (hB₁ : IsDomainInvariant G B₁) (hB₂ : IsDomainInvariant G B₂)
      (hdisj : Disjoint B₁ B₂)
      (t₁ : LuksColorIsoTree x y G τ B₁)
      (t₂ : ∀ σ₁ ∈ colorIsoCoset G τ B₁ x y,
        LuksColorIsoTree x y (colorAut G B₁ hB₁ y) σ₁ B₂) :
      LuksColorIsoTree x y G τ (B₁ ∪ B₂)
  -- Transitive imprimitive block split over a `BlockSystem G B` with transversal `T` of
  -- `K = blockKernel 𝓑` in `G`, launching one sub-tree per coset `t ∈ T`.
  | blockSplit (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
      (B : Finset (Fin n)) (hB : IsDomainInvariant G B) (𝓑 : BlockSystem G B)
      (T : Finset (Equiv.Perm (Fin n)))
      (hTsub : ∀ t ∈ T, t ∈ G)
      (hTcov : ∀ g ∈ G, ∃ t ∈ T, ∃ k ∈ blockKernel 𝓑, g = t * k)
      (sub : ∀ t ∈ T, LuksColorIsoTree x y (blockKernel 𝓑) (τ * t) B) :
      LuksColorIsoTree x y G τ B

/-- Exact leaf count (`1` per base-case check) of a `LuksColorIsoTree`. -/
noncomputable def LuksColorIsoTree.leafCount {n : ℕ} {C : Type*} {x y : Fin n → C}
    {G : Subgroup (Equiv.Perm (Fin n))} {τ : Equiv.Perm (Fin n)} {B : Finset (Fin n)} :
    LuksColorIsoTree x y G τ B → ℕ
  | .leaf _ _ _ _ _ => 1
  | .orbitSplit _ _ _ _ _ _ _ t₁ t₂ =>
      t₁.leafCount +
        if h : (colorIsoCoset _ _ _ x y).Nonempty then (t₂ h.choose h.choose_spec).leafCount
        else 0
  | .blockSplit _ _ _ _ _ T _ _ sub =>
      ∑ t ∈ T.attach, (sub t.1 t.2).leafCount

/-- Exact total node count (internal splits + leaves) of a `LuksColorIsoTree`. -/
noncomputable def LuksColorIsoTree.nodeCount {n : ℕ} {C : Type*} {x y : Fin n → C}
    {G : Subgroup (Equiv.Perm (Fin n))} {τ : Equiv.Perm (Fin n)} {B : Finset (Fin n)} :
    LuksColorIsoTree x y G τ B → ℕ
  | .leaf _ _ _ _ _ => 1
  | .orbitSplit _ _ _ _ _ _ _ t₁ t₂ =>
      1 + t₁.nodeCount +
        if h : (colorIsoCoset _ _ _ x y).Nonempty then (t₂ h.choose h.choose_spec).nodeCount
        else 0
  | .blockSplit _ _ _ _ _ T _ _ sub =>
      1 + ∑ t ∈ T.attach, (sub t.1 t.2).nodeCount

/-- Evaluated coset output `(Option (σ, H))` of a `LuksColorIsoTree`. -/
noncomputable def LuksColorIsoTree.eval {n : ℕ} {C : Type*} {x y : Fin n → C}
    {G : Subgroup (Equiv.Perm (Fin n))} {τ : Equiv.Perm (Fin n)} {B : Finset (Fin n)} :
    LuksColorIsoTree x y G τ B →
      Option (Equiv.Perm (Fin n) × Subgroup (Equiv.Perm (Fin n)))
  | .leaf G τ B _ _ =>
      if ∀ i ∈ B, x (τ i) = y i then some (τ, G) else none
  | .orbitSplit G τ B₁ _ _ _ _ t₁ t₂ =>
      if h : (colorIsoCoset G τ B₁ x y).Nonempty then
        (t₂ h.choose h.choose_spec).eval
      else none
  | .blockSplit G τ B hB 𝓑 T _ _ sub =>
      let T₀ := T.filter (fun t =>
        if ht : t ∈ T then (sub t ht).eval.isSome else false)
      if h : T₀.Nonempty then
        let t₀ := h.choose
        let σ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun t =>
          if ht : t ∈ T then
            match (sub t ht).eval with
            | some (s, _) => s
            | none => 1
          else 1
        some (σ t₀,
          colorAut (blockKernel 𝓑) B (hB.subgroup (blockKernel_le 𝓑)) y ⊔
            Subgroup.closure ((T₀.image (fun t => (σ t₀)⁻¹ * σ t)) : Set (Equiv.Perm (Fin n))))
      else none

/-- **Soundness & Completeness of Luks's Color-Isomorphism Recursion Tree:**
Every `LuksColorIsoTree x y G τ B` evaluates to the exact coset `colorIsoCoset G τ B x y`. -/
theorem LuksColorIsoTree.sound_and_complete {n : ℕ} {C : Type*} {x y : Fin n → C}
    {G : Subgroup (Equiv.Perm (Fin n))} {τ : Equiv.Perm (Fin n)} {B : Finset (Fin n)}
    (t : LuksColorIsoTree x y G τ B) :
    cosetOfOption t.eval = colorIsoCoset G τ B x y := by
  induction t with
  | leaf G τ B hB hcard =>
      dsimp only [eval]
      split_ifs with hmatch
      · dsimp only [cosetOfOption]
        ext π
        simp only [Set.mem_ofPred_eq, colorIsoCoset]
        constructor
        · rintro ⟨h, hh, rfl⟩
          refine ⟨h, hh, rfl, fun i hi => ?_⟩
          have hhi : h i = i := by
            have hmem : h i ∈ B := hB h hh i hi
            exact Finset.card_le_one.mp hcard (h i) hmem i hi
          rw [Equiv.Perm.mul_apply, hhi, hmatch i hi]
        · rintro ⟨g, hg, rfl, _⟩
          exact ⟨g, hg, rfl⟩
      · dsimp only [cosetOfOption]
        symm
        rw [Set.eq_empty_iff_forall_notMem]
        rintro π ⟨g, hg, rfl, hxy⟩
        apply hmatch
        intro i hi
        have hgi : g i = i := Finset.card_le_one.mp hcard (g i) (hB g hg i hi) i hi
        simpa [Equiv.Perm.mul_apply, hgi] using hxy i hi
  | orbitSplit G τ B₁ B₂ hB₁ hB₂ hdisj t₁ t₂ ih₁ ih₂ =>
      simp only [eval]
      by_cases hne : (colorIsoCoset G τ B₁ x y).Nonempty
      · simp only [hne, dite_true]
        rw [ih₂ hne.choose hne.choose_spec]
        exact (luks82_orbit_chain_recurrence hB₁ τ x y hne.choose_spec).symm
      · simp only [hne, dite_false, cosetOfOption]
        exact (luks82_orbit_chain_empty τ x y (Set.not_nonempty_iff_eq_empty.mp hne)).symm
  | blockSplit G τ B hB 𝓑 T hTsub hTcov sub ih =>
      simp only [eval]
      set T₀ := T.filter (fun t => if ht : t ∈ T then (sub t ht).eval.isSome else false)
      have hT₀sub : T₀ ⊆ T := Finset.filter_subset _ T
      have hT₀iff : ∀ t ∈ T, t ∈ T₀ ↔ (colorIsoCoset (blockKernel 𝓑) (τ * t) B x y).Nonempty := by
        intro t ht
        simp only [T₀, Finset.mem_filter, ht, true_and, dite_true]
        rw [← ih t ht]
        cases (sub t ht).eval with
        | none => simp [cosetOfOption]
        | some p =>
            simp only [Option.isSome_some, true_iff, cosetOfOption]
            exact ⟨p.1 * 1, ⟨1, p.2.one_mem, rfl⟩⟩
      by_cases hne : T₀.Nonempty
      · simp only [hne, dite_true, cosetOfOption]
        set t₀ := hne.choose
        have ht₀ : t₀ ∈ T₀ := hne.choose_spec
        set σ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun t =>
          if ht : t ∈ T then
            match (sub t ht).eval with
            | some (s, _) => s
            | none => 1
          else 1
        have hσ : ∀ t ∈ T₀, σ t ∈ colorIsoCoset (blockKernel 𝓑) (τ * t) B x y := by
          intro t ht
          have htT : t ∈ T := hT₀sub ht
          have hsome : ((sub t htT).eval).isSome := by
            have := (Finset.mem_filter.mp ht).2
            simpa [htT] using this
          rw [← ih t htT]
          dsimp only [σ]
          simp only [htT, dite_true]
          cases hev : (sub t htT).eval with
          | none => simp [hev] at hsome
          | some p =>
              simp only [cosetOfOption, Set.mem_ofPred_eq]
              exact ⟨1, p.2.one_mem, by simp⟩
        obtain ⟨hσ₀, hAut⟩ := luks82_coset_union_merge (blockKernel_le 𝓑) hB τ x y hTsub hTcov
          T₀ hT₀sub hT₀iff σ hσ ht₀
        rw [← hAut]
        exact (colorIsoCoset_eq_left_coset hB τ x y hσ₀).symm
      · simp only [hne, dite_false, cosetOfOption]
        rw [luks82_block_imprimitivity_recurrence 𝓑 τ x y hTsub hTcov]
        symm
        rw [Set.iUnion_eq_empty]
        intro t
        rw [Set.iUnion_eq_empty]
        intro ht
        rw [Set.eq_empty_iff_forall_notMem]
        intro π hπ
        have ht₀ : t ∈ T₀ := (hT₀iff t ht).mpr ⟨π, hπ⟩
        exact hne ⟨t, ht₀⟩

/-- Helper chaining `LuksColorIsoTree` sequentially across a list of pairwise-disjoint
`G`-invariant blocks, with exact additive leaf and node bounds. -/
private theorem exists_chain_tree {n : ℕ} {C : Type*} (x y : Fin n → C)
    (K : Subgroup (Equiv.Perm (Fin n))) (Lbound Nbound : ℕ) :
    ∀ (Bs : List (Finset (Fin n))),
      Bs ≠ [] →
      Bs.Pairwise Disjoint →
      (∀ b ∈ Bs, IsDomainInvariant K b) →
      (∀ b ∈ Bs, ∀ (H : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)),
        H ≤ K →
        ∃ t : LuksColorIsoTree x y H σ b,
          t.leafCount ≤ Lbound ∧ t.nodeCount ≤ Nbound) →
      ∀ (H : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)),
        H ≤ K →
        ∃ t : LuksColorIsoTree x y H σ (Bs.foldr (· ∪ ·) ∅),
          t.leafCount ≤ Bs.length * Lbound ∧
          t.nodeCount ≤ Bs.length * Nbound + (Bs.length - 1) := by
  intro Bs
  induction Bs with
  | nil => intro h; exact absurd rfl h
  | cons b bs ih =>
      intro _ hpw hinv hsub H σ hHK
      cases bs with
      | nil =>
          have hfold1 : [b].foldr (· ∪ ·) ∅ = b := Finset.union_empty b
          rw [hfold1]
          simp only [List.length_singleton, one_mul, Nat.sub_self, add_zero]
          exact hsub b (by simp) H σ hHK
      | cons b₂ bs' =>
          have hdisj : Disjoint b ((b₂ :: bs').foldr (· ∪ ·) ∅) := by
            have h1 : ∀ c ∈ b₂ :: bs', Disjoint b c := (List.pairwise_cons.mp hpw).1
            have haux : ∀ L : List (Finset (Fin n)), (∀ c ∈ L, Disjoint b c) →
                Disjoint b (L.foldr (· ∪ ·) ∅) := by
              intro L
              induction L with
              | nil => intro _; simp
              | cons c cs ihc =>
                  intro hL
                  simp only [List.foldr_cons, Finset.disjoint_union_right]
                  exact ⟨hL c (by simp), ihc (fun d hd => hL d (by simp [hd]))⟩
            exact haux (b₂ :: bs') h1
          have hb_inv : IsDomainInvariant H b := (hinv b (by simp)).subgroup hHK
          have hrest_inv : IsDomainInvariant H ((b₂ :: bs').foldr (· ∪ ·) ∅) := by
            have hall : ∀ c ∈ b₂ :: bs', IsDomainInvariant H c :=
              fun c hc => (hinv c (by simp [hc])).subgroup hHK
            have haux : ∀ L : List (Finset (Fin n)), (∀ c ∈ L, IsDomainInvariant H c) →
                IsDomainInvariant H (L.foldr (· ∪ ·) ∅) := by
              intro L
              induction L with
              | nil => intro _ _ _ _ h; simp at h
              | cons c cs ihc =>
                  intro hL
                  simp only [List.foldr_cons]
                  exact (hL c (by simp)).union (ihc (fun d hd => hL d (by simp [hd])))
            exact haux (b₂ :: bs') hall
          obtain ⟨t₁, ht₁L, ht₁N⟩ := hsub b (by simp) H σ hHK
          have htail_sub :
              ∀ σ₁ ∈ colorIsoCoset H σ b x y,
                ∃ t₂ : LuksColorIsoTree x y (colorAut H b hb_inv y) σ₁
                    ((b₂ :: bs').foldr (· ∪ ·) ∅),
                  t₂.leafCount ≤ (b₂ :: bs').length * Lbound ∧
                  t₂.nodeCount ≤ (b₂ :: bs').length * Nbound + ((b₂ :: bs').length - 1) := by
            intro σ₁ _
            exact ih (List.cons_ne_nil _ _) (List.pairwise_cons.mp hpw).2
              (fun c hc => hinv c (by simp [hc]))
              (fun c hc => hsub c (by simp [hc]))
              (colorAut H b hb_inv y) σ₁ (le_trans (colorAut_le hb_inv y) hHK)
          let t₂ : ∀ σ₁ ∈ colorIsoCoset H σ b x y,
              LuksColorIsoTree x y (colorAut H b hb_inv y) σ₁
                ((b₂ :: bs').foldr (· ∪ ·) ∅) :=
            fun σ₁ hσ₁ => Classical.choose (htail_sub σ₁ hσ₁)
          refine ⟨.orbitSplit H σ b ((b₂ :: bs').foldr (· ∪ ·) ∅) hb_inv hrest_inv hdisj t₁ t₂,
            ?_, ?_⟩
          · simp only [LuksColorIsoTree.leafCount, List.length_cons]
            split_ifs with hne
            · have h2 := (Classical.choose_spec (htail_sub hne.choose hne.choose_spec)).1
              have hcalc : (bs'.length + 1 + 1) * Lbound = Lbound + (bs'.length + 1) * Lbound := by
                ring
              rw [hcalc]
              exact Nat.add_le_add ht₁L h2
            · have : Lbound ≤ (bs'.length + 1 + 1) * Lbound :=
                Nat.le_mul_of_pos_left Lbound (by omega)
              omega
          · simp only [LuksColorIsoTree.nodeCount, List.length_cons]
            split_ifs with hne
            · dsimp only [t₂]
              have h2 := (Classical.choose_spec (htail_sub hne.choose hne.choose_spec)).2
              simp only [List.length_cons, Nat.add_sub_cancel] at h2 ⊢
              have hcalc : (bs'.length + 1 + 1) * Nbound + (bs'.length + 1) =
                  1 + Nbound + ((bs'.length + 1) * Nbound + bs'.length) := by ring
              omega
            · simp only [Nat.add_sub_cancel]
              have h1 : Nbound ≤ (bs'.length + 1) * Nbound :=
                Nat.le_mul_of_pos_left Nbound (by omega)
              have hcalc : (bs'.length + 1 + 1) * Nbound = (bs'.length + 1) * Nbound + Nbound := by
                ring
              omega

/-- Arithmetic inequality for `s = s₁ + s₂` (`s₁, s₂ ≥ 1`) and exponent `e ≥ 2`. -/
private theorem pow_add_le_add_pow {s₁ s₂ e : ℕ} (h₁ : 1 ≤ s₁) (h₂ : 1 ≤ s₂) (he : 2 ≤ e) :
    s₁ ^ e + s₂ ^ e + 2 ≤ (s₁ + s₂) ^ e := by
  induction e with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 1 < k + 1)) with rfl | hge
      · simp only [pow_succ]
        nlinarith
      · have hk2 : 2 ≤ k := hge
        have ihk := ih hk2
        rw [pow_succ, pow_succ, pow_succ]
        have h1pow : 1 ≤ s₁ ^ k := Nat.one_le_pow k s₁ h₁
        have h2pow : 1 ≤ s₂ ^ k := Nat.one_le_pow k s₂ h₂
        nlinarith

/-- Arithmetic inequality for node bounds at a transitive primitive split `s = m * h`. -/
private theorem block_split_node_bound {m h c : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h) (hc : 1 ≤ c) :
    1 + m ^ c * (m * (3 * h ^ (c + 1) - 2 * h) + (m - 1)) ≤ 3 * (m * h) ^ (c + 1) - 2 * (m * h) := by
  have hmc_ge_m : m ≤ m ^ c := by
    calc
      m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ c := Nat.pow_le_pow_right (by omega) hc
  have hmc1 : m ^ c * m = m ^ (c + 1) := by rw [pow_succ]
  have hh_pow : h ≤ h ^ (c + 1) := by
    calc
      h = h ^ 1 := (pow_one h).symm
      _ ≤ h ^ (c + 1) := Nat.pow_le_pow_right hh (by omega)
  have h3h : 2 * h ≤ 3 * h ^ (c + 1) := by omega
  have hmul_pow : (m * h) ^ (c + 1) = m ^ (c + 1) * h ^ (c + 1) := mul_pow m h (c + 1)
  have hsub_eq : m ^ c * (m * (3 * h ^ (c + 1) - 2 * h) + (m - 1)) +
      (2 * m ^ (c + 1) * h + m ^ c) = 3 * m ^ (c + 1) * h ^ (c + 1) + m ^ (c + 1) := by
    have h1 : m * (3 * h ^ (c + 1) - 2 * h) + 2 * m * h = 3 * m * h ^ (c + 1) := by
      have hdist := Nat.mul_sub_left_distrib m (3 * h ^ (c + 1)) (2 * h)
      have hle : m * (2 * h) ≤ m * (3 * h ^ (c + 1)) := Nat.mul_le_mul_left m h3h
      have h2m : m * (2 * h) = 2 * m * h := by ring
      have h3m : m * (3 * h ^ (c + 1)) = 3 * m * h ^ (c + 1) := by ring
      rw [h2m, h3m] at hdist hle
      omega
    have h2 : m ^ c * (m - 1) + m ^ c = m ^ (c + 1) := by
      have := Nat.mul_sub_left_distrib (m ^ c) m 1
      have hle : m ^ c * 1 ≤ m ^ c * m := Nat.mul_le_mul_left (m ^ c) (by omega)
      rw [hmc1, mul_one] at this hle
      omega
    calc
      m ^ c * (m * (3 * h ^ (c + 1) - 2 * h) + (m - 1)) + (2 * m ^ (c + 1) * h + m ^ c)
          = m ^ c * (m * (3 * h ^ (c + 1) - 2 * h)) + m ^ c * (2 * m * h) +
            (m ^ c * (m - 1) + m ^ c) := by
            rw [Nat.mul_add, ← hmc1]; ring
      _ = m ^ c * (m * (3 * h ^ (c + 1) - 2 * h) + 2 * m * h) + m ^ (c + 1) := by
            rw [← Nat.mul_add, h2]
      _ = m ^ c * (3 * m * h ^ (c + 1)) + m ^ (c + 1) := by rw [h1]
      _ = 3 * m ^ (c + 1) * h ^ (c + 1) + m ^ (c + 1) := by
            rw [← hmc1]; ring
  have hmargin : 1 + m ^ (c + 1) + 2 * (m * h) ≤ 2 * m ^ (c + 1) * h + m ^ c := by
    have hm2 : 2 * m ≤ m ^ (c + 1) := by
      rw [← hmc1]
      exact Nat.mul_le_mul_right m (le_trans hm hmc_ge_m)
    have hmc_pos : 2 ≤ m ^ c := le_trans hm hmc_ge_m
    have hmc_h : m ^ (c + 1) ≤ m ^ (c + 1) * h := Nat.le_mul_of_pos_right _ hh
    have h2mh : 2 * (m * h) ≤ m ^ (c + 1) * h := by
      calc
        2 * (m * h) = (2 * m) * h := by ring
        _ ≤ m ^ (c + 1) * h := Nat.mul_le_mul_right h hm2
    nlinarith
  have h3mh : 2 * (m * h) ≤ 3 * (m * h) ^ (c + 1) := by
    rw [hmul_pow]
    have h1 : m * h ≤ m ^ (c + 1) * h ^ (c + 1) := by
      have hm1 : m ≤ m ^ (c + 1) := by
        calc
          m = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_le_mul hm1 hh_pow
    omega
  rw [mul_assoc 3] at hsub_eq
  rw [hmul_pow] at h3mh ⊢
  omega

/-- **Babai–Cameron–Pálfy Primitive Order Bound Interface (`PrimitiveGammaDOrderBound d c`):**
Every preprimitive permutation group `P ≤ Equiv.Perm (Fin m)` (`m ≥ 2`) in `Γ_d` has order at most
`m ^ c`. Discharged unconditionally for `d = 2, c = 1` below (`primitiveGammaDOrderBound_two`). -/
def PrimitiveGammaDOrderBound (d c : ℕ) : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (P : Subgroup (Equiv.Perm (Fin m))),
    MulAction.IsPreprimitive P (Fin m) → InGammaD d P → Nat.card P ≤ m ^ c

/-- **Unconditional Discharge for `d = 2, c = 1` (`2`-Groups):** Every preprimitive group in `Γ_2`
of degree `m ≥ 2` has order `2 = m ^ 1`. -/
theorem primitiveGammaDOrderBound_two : PrimitiveGammaDOrderBound 2 1 := by
  intro m hm P hprim hG2
  have h2 : IsPGroup 2 P := (inGammaD_two_iff_isTwoGroup (G := P)).mp hG2
  obtain ⟨rfl, hcard⟩ := primitive_two_group_card_eq_two hm P hprim h2
  omega

/-- **Luks (1982) General `Γ_d` Color-Isomorphism Polynomial Call-Count Theorem
(`luks82_gammaD_colorIso_poly`):**
Under `PrimitiveGammaDOrderBound d c` (`c ≥ 1`), for every `G ≤ Equiv.Perm (Fin n)` with
`InGammaD d G`, every `τ`, every nonempty `G`-invariant domain `B`, and every pair of colorings
`x, y : Fin n → C`, there exists a verified `LuksColorIsoTree x y G τ B` computing
`colorIsoCoset G τ B x y` exactly in at most `|B| ^ (c + 1)` leaves and at most
`3 * |B| ^ (c + 1) - 2 * |B|` total nodes. -/
theorem luks82_gammaD_colorIso_poly {d c : ℕ} (hc : 1 ≤ c)
    (hBCP : PrimitiveGammaDOrderBound d c) :
    ∀ {n : ℕ} {C : Type*} (x y : Fin n → C)
      (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)) (B : Finset (Fin n)),
      IsDomainInvariant G B →
      B.Nonempty → InGammaD d G →
      ∃ t : LuksColorIsoTree x y G τ B,
        cosetOfOption t.eval = colorIsoCoset G τ B x y ∧
        t.leafCount ≤ B.card ^ (c + 1) ∧
        t.nodeCount ≤ 3 * B.card ^ (c + 1) - 2 * B.card := by
  intro n C x y
  suffices hmain : ∀ s : ℕ, 1 ≤ s →
      ∀ (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)) (B : Finset (Fin n))
        (hB : IsDomainInvariant G B),
        B.card = s → InGammaD d G →
        ∃ t : LuksColorIsoTree x y G τ B,
          t.leafCount ≤ s ^ (c + 1) ∧
          t.nodeCount ≤ 3 * s ^ (c + 1) - 2 * s by
    intro G τ B hB hBne hG
    obtain ⟨t, hL, hN⟩ := hmain B.card (Finset.card_pos.mpr hBne) G τ B hB rfl hG
    exact ⟨t, t.sound_and_complete, hL, hN⟩
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro hs G τ B hB hBcard hG
      by_cases hs1 : s = 1
      · subst hs1
        refine ⟨.leaf G τ B hB (le_of_eq hBcard), ?_, ?_⟩
        · simp [LuksColorIsoTree.leafCount]
        · simp [LuksColorIsoTree.nodeCount]
      · have hs2 : 2 ≤ s := by omega
        by_cases htrans : IsDomainTransitive G B
        · -- Transitive case: obtain primitive-quotient block system `𝓑` of `m ≥ 2` blocks of size `h`.
          obtain ⟨𝓑, hm2, hcard_mul, hprim⟩ :=
            transitive_has_primitive_block_system hB htrans (by omega)
          let m := 𝓑.blocks.card
          let K := blockKernel 𝓑
          have hK_le : K ≤ G := blockKernel_le 𝓑
          have hK_gamma : InGammaD d K := hG.of_injective (Subgroup.inclusion hK_le)
            (Subgroup.inclusion_injective hK_le)
          have hP_gamma : InGammaD d (blockActionHom 𝓑).range :=
            hG.of_surjective (blockActionHom 𝓑).rangeRestrict
              (blockActionHom 𝓑).rangeRestrict_surjective
          -- Transfer preprimitivity and `Γ_d` to `Fin m` via `eBlk : 𝓑.blocks ≃ Fin m`.
          let eBlk : {b : Finset (Fin n) // b ∈ 𝓑.blocks} ≃ Fin m :=
            Fintype.equivFinOfCardEq (Fintype.card_coe 𝓑.blocks)
          let conjIso : Equiv.Perm {b : Finset (Fin n) // b ∈ 𝓑.blocks} ≃* Equiv.Perm (Fin m) :=
            Equiv.permCongrHom eBlk
          let P_fin : Subgroup (Equiv.Perm (Fin m)) :=
            (blockActionHom 𝓑).range.map conjIso.toMonoidHom
          let fP : (blockActionHom 𝓑).range →* P_fin := {
            toFun := fun g => ⟨conjIso g.1, Subgroup.mem_map_of_mem conjIso.toMonoidHom g.2⟩
            map_one' := Subtype.ext (map_one conjIso)
            map_mul' := fun a b => Subtype.ext (map_mul conjIso a.1 b.1)
          }
          let eP : (blockActionHom 𝓑).range ≃* P_fin := MulEquiv.ofBijective fP
            ⟨fun a b h => Subtype.ext (conjIso.injective (congrArg Subtype.val h)), fun y => by
              obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
              exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
          have hP_fin_gamma : InGammaD d P_fin := hP_gamma.of_equiv eP.symm
          have hP_fin_prim : MulAction.IsPreprimitive P_fin (Fin m) := by
            let fBlk : {b : Finset (Fin n) // b ∈ 𝓑.blocks} →ₑ[eP.toMonoidHom] Fin m :=
              { toFun := eBlk
                map_smul' := fun g x => by
                  change eBlk (g.1 x) = (conjIso g.1) (eBlk x)
                  simp [conjIso, Equiv.permCongrHom, Equiv.permCongr_apply] }
            exact (MulAction.isPreprimitive_congr (f := fBlk) eP.surjective eBlk.bijective).mp hprim
          have hP_card_le : Nat.card (blockActionHom 𝓑).range ≤ m ^ c := by
            have h1 := hBCP m hm2 P_fin hP_fin_prim hP_fin_gamma
            rwa [Nat.card_congr eP.toEquiv]
          -- Build a left-coset transversal `T` of `K` in `G` of cardinality `|P| ≤ m^c`.
          obtain ⟨Tr⟩ := exists_rightCosetTransversal (K.subgroupOf G)
          let T : Finset (Equiv.Perm (Fin n)) := Tr.reps.image (fun g : G => g.1⁻¹)
          have hTsub : ∀ t ∈ T, t ∈ G := by
            intro t ht
            obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp ht
            exact G.inv_mem g.2
          have hTcov : ∀ g ∈ G, ∃ t ∈ T, ∃ k ∈ K, g = t * k := by
            intro g hg
            let gG : G := ⟨g, hg⟩
            let r := Tr.rep gG⁻¹
            have hr_mem : r ∈ Tr.reps := Tr.rep_mem gG⁻¹
            have hmul : gG⁻¹ * r⁻¹ ∈ K.subgroupOf G := Tr.mul_rep_inv_mem gG⁻¹
            have hinv : r * gG ∈ K.subgroupOf G := by
              have := (K.subgroupOf G).inv_mem hmul
              simpa [mul_inv_rev] using this
            refine ⟨r.1⁻¹, Finset.mem_image.mpr ⟨r, hr_mem, rfl⟩, r.1 * g, hinv, by group⟩
          have hTcard : T.card ≤ m ^ c := by
            calc
              T.card ≤ Tr.reps.card := Finset.card_image_le
              _ = (K.subgroupOf G).index := Tr.card_eq_index
              _ = Nat.card (blockActionHom 𝓑).range := blockKernel_index_eq_card_range 𝓑
              _ ≤ m ^ c := hP_card_le
          -- Every block `b ∈ 𝓑.blocks` has size `h = s / m < s` with `m * h = s`.
          obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < 𝓑.blocks.card)
          let h := b₀.card
          have hmh : m * h = s := by
            have := hcard_mul b₀ hb₀
            rw [hBcard] at this
            linarith
          have hh_pos : 1 ≤ h := Finset.card_pos.mpr (𝓑.nonempty_block b₀ hb₀)
          have hh_lt : h < s := by nlinarith
          have hblk_card : ∀ b ∈ 𝓑.blocks, b.card = h := by
            intro b hb
            have h1 := hcard_mul b hb
            have h2 := hcard_mul b₀ hb₀
            have hm_pos : 0 < m := by omega
            exact Nat.eq_of_mul_eq_mul_right hm_pos (h1.trans h2.symm)
          -- Chain the `m` blocks sequentially for every coset `τ * t` (`t ∈ T`).
          let Bs : List (Finset (Fin n)) := 𝓑.blocks.toList
          have hBs_len : Bs.length = m := Finset.length_toList 𝓑.blocks
          have hBs_ne : Bs ≠ [] := by
            intro hnil
            have : Bs.length = 0 := by rw [hnil]; rfl
            omega
          have hBs_pw : Bs.Pairwise Disjoint := by
            have hnd : Bs.Nodup := Finset.nodup_toList 𝓑.blocks
            refine (List.pairwise_iff_getElem.mpr ?_)
            intro i j hi hj hij
            have hne : Bs[i] ≠ Bs[j] := fun heq =>
              Nat.ne_of_lt hij
                (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
                  (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
            have hi_mem : Bs[i] ∈ 𝓑.blocks := Finset.mem_toList.mp (List.getElem_mem hi)
            have hj_mem : Bs[j] ∈ 𝓑.blocks := Finset.mem_toList.mp (List.getElem_mem hj)
            exact 𝓑.pairwise_disjoint hi_mem hj_mem hne
          have hBs_fold : Bs.foldr (· ∪ ·) ∅ = B := by
            rw [← 𝓑.biUnion_eq]
            ext x
            simp only [Finset.mem_biUnion, id]
            have hfold : ∀ L : List (Finset (Fin n)), x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ b ∈ L, x ∈ b := by
              intro L
              induction L with
              | nil => simp
              | cons a as iha => simp [iha]
            rw [hfold]
            constructor
            · rintro ⟨b, hb, hx⟩
              exact ⟨b, Finset.mem_toList.mp hb, hx⟩
            · rintro ⟨b, hb, hx⟩
              exact ⟨b, Finset.mem_toList.mpr hb, hx⟩
          have hblk_tree :
              ∀ b ∈ Bs, ∀ (H : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)),
                H ≤ K →
                ∃ t : LuksColorIsoTree x y H σ b,
                  t.leafCount ≤ h ^ (c + 1) ∧ t.nodeCount ≤ 3 * h ^ (c + 1) - 2 * h := by
            intro b hb H σ hHK
            have hb_mem : b ∈ 𝓑.blocks := Finset.mem_toList.mp hb
            have hH_gamma : InGammaD d H := hK_gamma.of_injective (Subgroup.inclusion hHK)
              (Subgroup.inclusion_injective hHK)
            exact ih h hh_lt hh_pos H σ b ((blockKernel_stabilizes_block 𝓑 hb_mem).subgroup hHK)
              (hblk_card b hb_mem) hH_gamma
          have hcoset_tree : ∀ t ∈ T,
              ∃ tr : LuksColorIsoTree x y K (τ * t) B,
                tr.leafCount ≤ m * h ^ (c + 1) ∧
                tr.nodeCount ≤ m * (3 * h ^ (c + 1) - 2 * h) + (m - 1) := by
            intro t _
            rw [← hBs_fold]
            obtain ⟨tr, hL, hN⟩ := exists_chain_tree x y K (h ^ (c + 1)) (3 * h ^ (c + 1) - 2 * h)
              Bs hBs_ne hBs_pw
              (fun b hb => blockKernel_stabilizes_block 𝓑 (Finset.mem_toList.mp hb))
              hblk_tree K (τ * t) le_rfl
            rw [hBs_len] at hL hN
            exact ⟨tr, hL, hN⟩
          let sub : ∀ t ∈ T, LuksColorIsoTree x y K (τ * t) B :=
            fun t ht => Classical.choose (hcoset_tree t ht)
          refine ⟨.blockSplit G τ B hB 𝓑 T hTsub hTcov sub, ?_, ?_⟩
          · simp only [LuksColorIsoTree.leafCount]
            calc
              ∑ t ∈ T.attach, (sub t.1 t.2).leafCount
                  ≤ ∑ _ ∈ T.attach, (m * h ^ (c + 1)) :=
                Finset.sum_le_sum (fun t _ => (Classical.choose_spec (hcoset_tree t.1 t.2)).1)
              _ = T.card * (m * h ^ (c + 1)) := by simp
              _ ≤ m ^ c * (m * h ^ (c + 1)) := Nat.mul_le_mul_right _ hTcard
              _ = (m * h) ^ (c + 1) := by
                rw [mul_pow, pow_succ]
                ring
              _ = s ^ (c + 1) := by rw [hmh]
          · simp only [LuksColorIsoTree.nodeCount]
            calc
              1 + ∑ t ∈ T.attach, (sub t.1 t.2).nodeCount
                  ≤ 1 + ∑ _ ∈ T.attach, (m * (3 * h ^ (c + 1) - 2 * h) + (m - 1)) :=
                Nat.add_le_add_left
                  (Finset.sum_le_sum (fun t _ => (Classical.choose_spec (hcoset_tree t.1 t.2)).2)) 1
              _ = 1 + T.card * (m * (3 * h ^ (c + 1) - 2 * h) + (m - 1)) := by simp
              _ ≤ 1 + m ^ c * (m * (3 * h ^ (c + 1) - 2 * h) + (m - 1)) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hTcard) 1
              _ ≤ 3 * (m * h) ^ (c + 1) - 2 * (m * h) := block_split_node_bound hm2 hh_pos hc
              _ = 3 * s ^ (c + 1) - 2 * s := by rw [hmh]
        · -- Intransitive case: split `B = B₁ ⊔ B₂` into two nonempty `G`-invariant pieces!
          obtain ⟨B₁, B₂, hB₁_ne, hB₂_ne, hdisj, hunion, hB₁_inv, hB₂_inv⟩ :=
            intransitive_domain_split hB htrans
          have hsum : B₁.card + B₂.card = s := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion, hBcard]
          have hs₁ : 1 ≤ B₁.card := Finset.card_pos.mpr hB₁_ne
          have hs₂ : 1 ≤ B₂.card := Finset.card_pos.mpr hB₂_ne
          have hlt₁ : B₁.card < s := by omega
          have hlt₂ : B₂.card < s := by omega
          obtain ⟨t₁, ht₁L, ht₁N⟩ := ih B₁.card hlt₁ hs₁ G τ B₁ hB₁_inv rfl hG
          have hsub₂ : ∀ σ₁ ∈ colorIsoCoset G τ B₁ x y,
              ∃ t₂ : LuksColorIsoTree x y (colorAut G B₁ hB₁_inv y) σ₁ B₂,
                t₂.leafCount ≤ B₂.card ^ (c + 1) ∧
                t₂.nodeCount ≤ 3 * B₂.card ^ (c + 1) - 2 * B₂.card := by
            intro σ₁ _
            have hAut_gamma : InGammaD d (colorAut G B₁ hB₁_inv y) :=
              hG.of_injective (Subgroup.inclusion (colorAut_le hB₁_inv y))
                (Subgroup.inclusion_injective _)
            exact ih B₂.card hlt₂ hs₂ (colorAut G B₁ hB₁_inv y) σ₁ B₂
              (hB₂_inv.subgroup (colorAut_le hB₁_inv y)) rfl hAut_gamma
          let t₂ : ∀ σ₁ ∈ colorIsoCoset G τ B₁ x y,
              LuksColorIsoTree x y (colorAut G B₁ hB₁_inv y) σ₁ B₂ :=
            fun σ₁ hσ₁ => Classical.choose (hsub₂ σ₁ hσ₁)
          have hpow := pow_add_le_add_pow hs₁ hs₂ (by omega : 2 ≤ c + 1)
          rw [hsum] at hpow
          let htree : LuksColorIsoTree x y G τ (B₁ ∪ B₂) :=
            .orbitSplit G τ B₁ B₂ hB₁_inv hB₂_inv hdisj t₁ t₂
          have hL : htree.leafCount ≤ s ^ (c + 1) := by
            dsimp only [htree, t₂, LuksColorIsoTree.leafCount]
            split_ifs with hne
            · have ht₂L := (Classical.choose_spec (hsub₂ hne.choose hne.choose_spec)).1
              omega
            · omega
          have hN : htree.nodeCount ≤ 3 * s ^ (c + 1) - 2 * s := by
            have h1p : B₁.card ≤ B₁.card ^ (c + 1) := by
              calc
                B₁.card = B₁.card ^ 1 := (pow_one _).symm
                _ ≤ B₁.card ^ (c + 1) := Nat.pow_le_pow_right hs₁ (by omega)
            have h2p : B₂.card ≤ B₂.card ^ (c + 1) := by
              calc
                B₂.card = B₂.card ^ 1 := (pow_one _).symm
                _ ≤ B₂.card ^ (c + 1) := Nat.pow_le_pow_right hs₂ (by omega)
            dsimp only [htree, t₂, LuksColorIsoTree.nodeCount]
            split_ifs with hne
            · have ht₂N := (Classical.choose_spec (hsub₂ hne.choose hne.choose_spec)).2
              omega
            · omega
          rw [← hunion]
          exact ⟨htree, hL, hN⟩

/-- **Luks (1982) Unconditional `2`-Group Color-Isomorphism Polynomial-Time Theorem
(`luks82_two_group_colorIso_poly`):**
For EVERY finite `2`-group `G ≤ Equiv.Perm (Fin n)`, EVERY coset shift `τ`, EVERY nonempty
`G`-invariant domain `B`, and EVERY pair of colorings `x, y : Fin n → C`, Luks's recursion solves
`colorIsoCoset G τ B x y` **unconditionally** in at most `|B|²` leaves and at most `3 |B|² - 2 |B|`
total recursive calls. -/
theorem luks82_two_group_colorIso_poly {n : ℕ} {C : Type*} (x y : Fin n → C)
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)) (B : Finset (Fin n))
    (hB : IsDomainInvariant G B) (hBne : B.Nonempty) (h2 : IsPGroup 2 G) :
    ∃ t : LuksColorIsoTree x y G τ B,
      cosetOfOption t.eval = colorIsoCoset G τ B x y ∧
      t.leafCount ≤ B.card ^ 2 ∧
      t.nodeCount ≤ 3 * B.card ^ 2 - 2 * B.card := by
  have hG2 : InGammaD 2 G := (inGammaD_two_iff_isTwoGroup (G := G)).mpr h2
  exact luks82_gammaD_colorIso_poly (d := 2) (c := 1) le_rfl primitiveGammaDOrderBound_two
    x y G τ B hB hBne hG2

end PNP.Luks82BoundedDegreeColorIsoCore
