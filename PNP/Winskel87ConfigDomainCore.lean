/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Winskel87EventStructureCore
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Hom.Basic

/-!
# Configuration Domains, Coherence, Compactness, and Complete Primes (Winskel 1987)

This module formalizes the domain-theoretic structure of the configuration domain
`𝒟(𝔼) := (Config 𝔼, ⊆)` of a prime event structure `𝔼 = (E, ≤, #)`, following Glynn Winskel's
*Event structures* (LNCS 255, pp. 325–392, 1987, `doi:10.1007/3-540-17906-2_31`, §1.1),
Nielsen–Plotkin–Winskel (1981), and Winskel & Nielsen (1995):

1. **General Order-Theoretic Domain Predicates (for any `[PartialOrder D]`):**
   - Pairwise compatibility (`Compatible x y`, `PairwiseCompatible X`), directed sets
     (`IsDirectedSet X`), compact/finite elements (`IsCompact x`), and complete primes
     (`IsCompletePrime p`: for every pairwise-compatible `X` with least upper bound `u`,
     `p ≤ u → ∃ x ∈ X, p ≤ x`).
   - General properties: every directed set is pairwise compatible, every complete prime is
     compact and strictly above any bottom element (`isCompletePrime_isCompact`,
     `isCompletePrime_ne_bot`), and `OrderIso` preserves and reflects `Compatible`,
     `PairwiseCompatible`, `IsLUB`, `IsCompact`, and `IsCompletePrime`.
2. **Coherence & Distributivity of `Config 𝔼`:**
   - `config_compatible_iff`: two configurations are compatible iff their union is
     conflict-free.
   - `configSup` & `isLUB_configSup`: every pairwise-compatible family `X ⊆ Config 𝔼` has a
     least upper bound given by set union `⋃ x ∈ X, x.carrier`.
   - `isGLB_configInf` & `config_distributive_inter_sup`: every nonempty family has a greatest
     lower bound (intersection), and binary meets distribute over arbitrary compatible joins.
   - `PESHom.mapConfig_configSup`: event-structure morphisms preserve pairwise-compatible
     suprema of configurations.
3. **Compact Elements = Finite Configurations (`config_isCompact_iff_finite`):**
   - A configuration `x : Config 𝔼` is compact in `𝒟(𝔼)` if and only if `x.carrier.Finite`.
4. **Complete Primes = Principal Configurations (`config_isCompletePrime_iff`):**
   - A configuration `p : Config 𝔼` is a complete prime if and only if `p = ⌈e⌉` for a
     unique event `e : E` (`config_isCompletePrime_iff_existsUnique`).
   - Compatibility of principal configurations characterizes absence of conflict:
     `principal_compatible_iff : Compatible (principal 𝔼 a) (principal 𝔼 b) ↔ ¬ 𝔼.conflict a b`.
5. **Prime Algebraicity & Finitariness (`config_prime_algebraic`, `config_prime_finitary`):**
   - Every configuration `x : Config 𝔼` is the least upper bound of the complete primes below
     it (`x = ⋃ { ⌈e⌉ | e ∈ x }`), and every complete prime dominates only finitely many
     configurations (and finitely many complete primes).

## Prior Art Credit

These characterizations are due to Nielsen, Plotkin, and Winskel (1981) and Winskel (1987,
LNCS 255, Theorem 1.1.14 / Proposition 1.1.13). The order-theoretic API builds on Mathlib's
`PartialOrder`, `IsLUB`, `IsGLB`, and `OrderIso`.
-/

namespace PNP.Winskel87ConfigDomainCore

open PNP.Winskel87EventStructureCore

universe u v

/-! ## Section 1: General Domain-Theoretic Predicates on Partial Orders -/

section DomainPredicates

variable {D : Type u} [PartialOrder D]

/-- Two elements `x, y : D` are **compatible** (`Compatible x y`, written `x ↑ y` in Winskel
1987) iff they admit a common upper bound in `D`. -/
def Compatible (x y : D) : Prop :=
  ∃ z : D, x ≤ z ∧ y ≤ z

/-- A subset `X ⊆ D` is **pairwise compatible** (`PairwiseCompatible X`) iff every pair of
elements in `X` has a common upper bound in `D`. -/
def PairwiseCompatible (X : Set D) : Prop :=
  ∀ ⦃x : D⦄, x ∈ X → ∀ ⦃y : D⦄, y ∈ X → Compatible x y

/-- A subset `X ⊆ D` is **directed** (`IsDirectedSet X`) iff it is nonempty and every pair of
elements in `X` has an upper bound inside `X`. -/
def IsDirectedSet (X : Set D) : Prop :=
  X.Nonempty ∧ ∀ ⦃x : D⦄, x ∈ X → ∀ ⦃y : D⦄, y ∈ X → ∃ z ∈ X, x ≤ z ∧ y ≤ z

/-- An element `x : D` is **compact** (or **finite**, `IsCompact x`) iff whenever `x` lies
below the least upper bound `u` of a directed set `X`, `x` already lies below some `y ∈ X`. -/
def IsCompact (x : D) : Prop :=
  ∀ (X : Set D) (u : D), IsDirectedSet X → IsLUB X u → x ≤ u → ∃ y ∈ X, x ≤ y

/-- An element `p : D` is a **complete prime** (`IsCompletePrime p`, Winskel 1987,
Definition 1.1.11) iff whenever `p` lies below the least upper bound `u` of any
pairwise-compatible subset `X ⊆ D` (including `X = ∅`), `p` already lies below some `x ∈ X`. -/
def IsCompletePrime (p : D) : Prop :=
  ∀ (X : Set D) (u : D), PairwiseCompatible X → IsLUB X u → p ≤ u → ∃ x ∈ X, p ≤ x

/-- Compatibility is reflexive. -/
theorem compatible_refl (x : D) : Compatible x x :=
  ⟨x, le_rfl, le_rfl⟩

/-- Compatibility is symmetric. -/
theorem compatible_symm {x y : D} (h : Compatible x y) : Compatible y x := by
  rcases h with ⟨z, hx, hy⟩
  exact ⟨z, hy, hx⟩

/-- Compatibility is downward-closed in both arguments. -/
theorem compatible_of_le {x x' y y' : D} (hx : x ≤ x') (hy : y ≤ y') (h : Compatible x' y') :
    Compatible x y := by
  rcases h with ⟨z, hx', hy'⟩
  exact ⟨z, le_trans hx hx', le_trans hy hy'⟩

/-- The empty subset is vacuously pairwise compatible. -/
theorem pairwiseCompatible_empty : PairwiseCompatible (∅ : Set D) :=
  fun _ hx => False.elim hx

/-- Any subset with an upper bound is pairwise compatible. -/
theorem pairwiseCompatible_of_bddAbove {X : Set D} {u : D} (hu : ∀ x ∈ X, x ≤ u) :
    PairwiseCompatible X :=
  fun _ hx _ hy => ⟨u, hu _ hx, hu _ hy⟩

/-- Every directed set is pairwise compatible. -/
theorem IsDirectedSet.pairwiseCompatible {X : Set D} (hX : IsDirectedSet X) :
    PairwiseCompatible X := by
  intro x hx y hy
  rcases hX.2 hx hy with ⟨z, _, hxz, hyz⟩
  exact ⟨z, hxz, hyz⟩

/-- Every subset of a pairwise-compatible set is pairwise compatible. -/
theorem PairwiseCompatible.mono {X Y : Set D} (hsub : X ⊆ Y) (hY : PairwiseCompatible Y) :
    PairwiseCompatible X :=
  fun _ hx _ hy => hY (hsub hx) (hsub hy)

/-- Every complete prime is compact (since directed sets are pairwise compatible). -/
theorem isCompletePrime_isCompact {p : D} (hp : IsCompletePrime p) : IsCompact p :=
  fun X u hdir hlub hle => hp X u hdir.pairwiseCompatible hlub hle

/-- In any partial order with a least element `⊥`, no bottom element is a complete prime
(applying `IsCompletePrime` to the empty compatible family `X = ∅` with LUB `⊥`). -/
theorem isCompletePrime_ne_bot {D : Type u} [PartialOrder D] [OrderBot D] {p : D}
    (hp : IsCompletePrime p) : p ≠ ⊥ := by
  intro hbot
  subst hbot
  have hlub : IsLUB (∅ : Set D) (⊥ : D) := by
    refine ⟨fun _ h => False.elim h, fun d _ => bot_le⟩
  rcases hp ∅ ⊥ pairwiseCompatible_empty hlub le_rfl with ⟨x, hx, _⟩
  exact hx

end DomainPredicates

/-! ## Section 2: Order-Isomorphism Invariance of Domain Predicates -/

section OrderIsoInvariance

variable {D₁ : Type u} {D₂ : Type v} [PartialOrder D₁] [PartialOrder D₂]

/-- An `OrderIso` preserves and reflects pairwise compatibility. -/
theorem orderIso_compatible_iff (e : D₁ ≃o D₂) {x y : D₁} :
    Compatible (e x) (e y) ↔ Compatible x y := by
  constructor
  · rintro ⟨z, hx, hy⟩
    refine ⟨e.symm z, ?_, ?_⟩
    · exact (e.map_rel_iff).mp (by simpa using hx)
    · exact (e.map_rel_iff).mp (by simpa using hy)
  · rintro ⟨z, hx, hy⟩
    exact ⟨e z, e.monotone hx, e.monotone hy⟩

/-- An `OrderIso` preserves and reflects `PairwiseCompatible` on images. -/
theorem orderIso_pairwiseCompatible_image_iff (e : D₁ ≃o D₂) {X : Set D₁} :
    PairwiseCompatible (e '' X) ↔ PairwiseCompatible X := by
  constructor
  · intro h x hx y hy
    exact (orderIso_compatible_iff e).mp (h (Set.mem_image_of_mem e hx) (Set.mem_image_of_mem e hy))
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (orderIso_compatible_iff e).mpr (h hx hy)

/-- An `OrderIso` preserves and reflects `IsDirectedSet` on images. -/
theorem orderIso_isDirectedSet_image_iff (e : D₁ ≃o D₂) {X : Set D₁} :
    IsDirectedSet (e '' X) ↔ IsDirectedSet X := by
  constructor
  · rintro ⟨⟨_, ⟨x₀, hx₀, rfl⟩⟩, hdir⟩
    refine ⟨⟨x₀, hx₀⟩, ?_⟩
    intro x hx y hy
    rcases hdir (Set.mem_image_of_mem e hx) (Set.mem_image_of_mem e hy) with
      ⟨_, ⟨z, hz, rfl⟩, hxz, hyz⟩
    exact ⟨z, hz, (e.map_rel_iff).mp hxz, (e.map_rel_iff).mp hyz⟩
  · rintro ⟨⟨x₀, hx₀⟩, hdir⟩
    refine ⟨⟨e x₀, Set.mem_image_of_mem e hx₀⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases hdir hx hy with ⟨z, hz, hxz, hyz⟩
    exact ⟨e z, Set.mem_image_of_mem e hz, e.monotone hxz, e.monotone hyz⟩

/-- An `OrderIso` preserves and reflects `IsLUB` on images. -/
theorem orderIso_isLUB_image_iff (e : D₁ ≃o D₂) {X : Set D₁} {u : D₁} :
    IsLUB (e '' X) (e u) ↔ IsLUB X u := by
  constructor
  · rintro ⟨hub, hleast⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (e.map_rel_iff).mp (hub (Set.mem_image_of_mem e hx))
    · intro b hb
      have hb' : e b ∈ upperBounds (e '' X) := by
        rintro _ ⟨x, hx, rfl⟩
        exact e.monotone (hb hx)
      exact (e.map_rel_iff).mp (hleast hb')
  · rintro ⟨hub, hleast⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact e.monotone (hub hx)
    · intro b hb
      have hb' : e.symm b ∈ upperBounds X := by
        intro x hx
        exact (e.map_rel_iff).mp (by simpa using hb (Set.mem_image_of_mem e hx))
      have hle : u ≤ e.symm b := hleast hb'
      have hle' : e u ≤ e (e.symm b) := e.monotone hle
      simpa using hle'

/-- An `OrderIso` preserves and reflects `IsCompletePrime`. -/
theorem orderIso_isCompletePrime_iff (e : D₁ ≃o D₂) {p : D₁} :
    IsCompletePrime (e p) ↔ IsCompletePrime p := by
  constructor
  · intro hp X u hpc hlub hle
    have hpc' : PairwiseCompatible (e '' X) :=
      (orderIso_pairwiseCompatible_image_iff e).mpr hpc
    have hlub' : IsLUB (e '' X) (e u) := (orderIso_isLUB_image_iff e).mpr hlub
    rcases hp (e '' X) (e u) hpc' hlub' (e.monotone hle) with ⟨_, ⟨x, hx, rfl⟩, hpx⟩
    exact ⟨x, hx, (e.map_rel_iff).mp hpx⟩
  · intro hp Y v hpc hlub hle
    let X : Set D₁ := e.symm '' Y
    have himg : e '' X = Y := by
      ext y
      constructor
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        simpa using hy'
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, by simp⟩
    have hpcX : PairwiseCompatible X :=
      (orderIso_pairwiseCompatible_image_iff e).mp (by simpa [himg] using hpc)
    have hlubX : IsLUB X (e.symm v) :=
      (orderIso_isLUB_image_iff e).mp (by simpa [himg] using hlub)
    have hleX : p ≤ e.symm v := (e.map_rel_iff).mp (by simpa using hle)
    rcases hp X (e.symm v) hpcX hlubX hleX with ⟨_, ⟨y, hy, rfl⟩, hpy⟩
    exact ⟨y, hy, by simpa using e.monotone hpy⟩

/-- An `OrderIso` preserves and reflects `IsCompact`. -/
theorem orderIso_isCompact_iff (e : D₁ ≃o D₂) {x : D₁} :
    IsCompact (e x) ↔ IsCompact x := by
  constructor
  · intro hx X u hdir hlub hle
    have hdir' : IsDirectedSet (e '' X) := (orderIso_isDirectedSet_image_iff e).mpr hdir
    have hlub' : IsLUB (e '' X) (e u) := (orderIso_isLUB_image_iff e).mpr hlub
    rcases hx (e '' X) (e u) hdir' hlub' (e.monotone hle) with ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    exact ⟨y, hy, (e.map_rel_iff).mp hxy⟩
  · intro hx Y v hdir hlub hle
    let X : Set D₁ := e.symm '' Y
    have himg : e '' X = Y := by
      ext y
      constructor
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        simpa using hy'
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, by simp⟩
    have hdirX : IsDirectedSet X :=
      (orderIso_isDirectedSet_image_iff e).mp (by simpa [himg] using hdir)
    have hlubX : IsLUB X (e.symm v) :=
      (orderIso_isLUB_image_iff e).mp (by simpa [himg] using hlub)
    have hleX : x ≤ e.symm v := (e.map_rel_iff).mp (by simpa using hle)
    rcases hx X (e.symm v) hdirX hlubX hleX with ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    exact ⟨y, hy, by simpa using e.monotone hxy⟩

end OrderIsoInvariance

/-! ## Section 3: Coherence, Suprema, Infima, and Distributivity of `Config 𝔼` -/

section ConfigDomain

variable {E : Type u} {𝔼 : PES E}

/-- Two configurations `x, y : Config 𝔼` are compatible in `(Config 𝔼, ⊆)` iff no event in
`x` conflicts with any event in `y`. -/
theorem config_compatible_iff {x y : Config 𝔼} :
    Compatible x y ↔ ∀ ⦃e₁ e₂ : E⦄, e₁ ∈ x → e₂ ∈ y → ¬ 𝔼.conflict e₁ e₂ := by
  constructor
  · rintro ⟨z, hxz, hyz⟩ e₁ e₂ he₁ he₂
    exact z.conflictFree (hxz he₁) (hyz he₂)
  · intro hcf
    refine ⟨Config.unionOfConflictFree x y hcf, ?_, ?_⟩
    · intro e he
      exact Or.inl he
    · intro e he
      exact Or.inr he

/-- **Conflict-Compatibility Correspondence for Principal Configurations:**
Two principal configurations `⌈a⌉` and `⌈b⌉` are compatible iff `a` and `b` are NOT in
conflict (`¬ (a # b)`). -/
theorem principal_compatible_iff (𝔼 : PES E) {a b : E} :
    Compatible (Config.principal 𝔼 a) (Config.principal 𝔼 b) ↔ ¬ 𝔼.conflict a b := by
  rw [config_compatible_iff]
  constructor
  · intro hcf
    exact hcf (Config.mem_principal_self 𝔼 a) (Config.mem_principal_self 𝔼 b)
  · intro hnc e₁ e₂ he₁ he₂ hconf
    exact hnc (𝔼.conflict_hereditary_both hconf he₁ he₂)

/-- A family `X : Set (Config 𝔼)` is pairwise compatible iff its union `⋃ x ∈ X, x.carrier`
is conflict-free. -/
theorem config_pairwiseCompatible_iff_union_conflictFree {X : Set (Config 𝔼)} :
    PairwiseCompatible X ↔ IsConflictFree 𝔼 (⋃ x ∈ X, x.carrier) := by
  constructor
  · intro hpc e₁ e₂ h₁ h₂
    rw [Set.mem_iUnion₂] at h₁ h₂
    rcases h₁ with ⟨x, hx, he₁⟩
    rcases h₂ with ⟨y, hy, he₂⟩
    exact (config_compatible_iff.mp (hpc hx hy)) he₁ he₂
  · intro hcf x hx y hy
    rw [config_compatible_iff]
    intro e₁ e₂ he₁ he₂
    exact hcf (Set.mem_biUnion hx he₁) (Set.mem_biUnion hy he₂)

/-- The **union configuration** `configSup X hX` of any pairwise-compatible family
`X : Set (Config 𝔼)`. -/
def configSup (X : Set (Config 𝔼)) (hX : PairwiseCompatible X) : Config 𝔼 where
  carrier := ⋃ x ∈ X, x.carrier
  downClosed := by
    intro e e' he hle
    rw [Set.mem_iUnion₂] at he ⊢
    rcases he with ⟨x, hx, hex⟩
    exact ⟨x, hx, x.downClosed hex hle⟩
  conflictFree := config_pairwiseCompatible_iff_union_conflictFree.mp hX

/-- Membership in `configSup X hX`: `e ∈ ⋃ X ↔ ∃ x ∈ X, e ∈ x`. -/
@[simp]
theorem mem_configSup_iff {X : Set (Config 𝔼)} {hX : PairwiseCompatible X} {e : E} :
    e ∈ configSup X hX ↔ ∃ x ∈ X, e ∈ x := by
  change e ∈ ⋃ x ∈ X, x.carrier ↔ _
  simp

/-- `configSup X hX` is the exact least upper bound of `X` in `(Config 𝔼, ⊆)`. -/
theorem isLUB_configSup (X : Set (Config 𝔼)) (hX : PairwiseCompatible X) :
    IsLUB X (configSup X hX) := by
  refine ⟨?_, ?_⟩
  · intro x hx e he
    exact (mem_configSup_iff).mpr ⟨x, hx, he⟩
  · intro u hu e he
    rcases (mem_configSup_iff).mp he with ⟨x, hx, hex⟩
    exact hu hx hex

/-- **Coherence of `𝒟(𝔼)` (Winskel 1987):** Every pairwise-compatible family of
configurations has a least upper bound in `Config 𝔼`. -/
theorem config_coherent (X : Set (Config 𝔼)) (hX : PairwiseCompatible X) :
    ∃ u : Config 𝔼, IsLUB X u :=
  ⟨configSup X hX, isLUB_configSup X hX⟩

/-- Any LUB `u` of a pairwise-compatible family `X` in `Config 𝔼` equals `configSup X hX`. -/
theorem eq_configSup_of_isLUB {X : Set (Config 𝔼)} {hX : PairwiseCompatible X} {u : Config 𝔼}
    (hu : IsLUB X u) : u = configSup X hX :=
  hu.unique (isLUB_configSup X hX)

/-- Binary join of two compatible configurations. -/
def configJoin (x y : Config 𝔼) (h : Compatible x y) : Config 𝔼 :=
  Config.unionOfConflictFree x y (config_compatible_iff.mp h)

/-- `configJoin x y h` is the least upper bound of `{x, y}`. -/
theorem isLUB_configJoin {x y : Config 𝔼} (h : Compatible x y) :
    IsLUB ({x, y} : Set (Config 𝔼)) (configJoin x y h) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases hz with rfl | rfl
    · intro e he; exact Or.inl he
    · intro e he; exact Or.inr he
  · intro u hu e he
    rcases he with hx | hy
    · exact hu (Set.mem_insert x {y}) hx
    · exact hu (Set.mem_insert_of_mem x (Set.mem_singleton y)) hy

/-- `Config.sInter X hX` is the exact greatest lower bound of any nonempty family `X`. -/
theorem isGLB_configInf (X : Set (Config 𝔼)) (hX : X.Nonempty) :
    IsGLB X (Config.sInter X hX) := by
  refine ⟨?_, ?_⟩
  · intro x hx e he
    exact (Set.mem_iInter₂.mp he) x hx
  · intro l hl e he
    change e ∈ ⋂ x ∈ X, x.carrier
    rw [Set.mem_iInter₂]
    intro x hx
    exact hl hx he

/-- Binary intersection `x.inter y` is the exact greatest lower bound of `{x, y}`. -/
theorem isGLB_configInter (x y : Config 𝔼) :
    IsGLB ({x, y} : Set (Config 𝔼)) (x.inter y) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases hz with rfl | rfl
    · intro e he; exact he.1
    · intro e he; exact he.2
  · intro l hl e he
    exact ⟨hl (Set.mem_insert x {y}) he,
           hl (Set.mem_insert_of_mem x (Set.mem_singleton y)) he⟩

/-- **Complete Distributivity in `𝒟(𝔼)`:** Binary intersection distributes over arbitrary
pairwise-compatible joins: `x ∩ (⋃ Y) = ⋃ { x ∩ y | y ∈ Y }`. -/
theorem config_distributive_inter_sup (x : Config 𝔼) (Y : Set (Config 𝔼))
    (hY : PairwiseCompatible Y) :
    ∃ hXY : PairwiseCompatible (x.inter '' Y),
      x.inter (configSup Y hY) = configSup (x.inter '' Y) hXY := by
  have hXY : PairwiseCompatible (x.inter '' Y) := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    exact ⟨x, fun _ h => h.1, fun _ h => h.1⟩
  refine ⟨hXY, ?_⟩
  ext e
  simp only [Config.mem_inter_iff, mem_configSup_iff, Set.mem_image]
  constructor
  · rintro ⟨hex, ⟨y, hy, hey⟩⟩
    exact ⟨x.inter y, ⟨y, hy, rfl⟩, ⟨hex, hey⟩⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, ⟨hex, hey⟩⟩
    exact ⟨hex, ⟨y, hy, hey⟩⟩

/-- Event-structure morphisms preserve pairwise compatibility of configuration families and
commute with arbitrary pairwise-compatible suprema (`f(⋃ X) = ⋃ { f(x) | x ∈ X }`). -/
theorem pesHom_mapConfig_configSup {E₁ : Type u} {E₂ : Type v}
    {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂)
    (X : Set (Config 𝔼₁)) (hX : PairwiseCompatible X) :
    ∃ hfX : PairwiseCompatible (f.mapConfig '' X),
      f.mapConfig (configSup X hX) = configSup (f.mapConfig '' X) hfX := by
  have hfX : PairwiseCompatible (f.mapConfig '' X) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases hX hx hy with ⟨z, hxz, hyz⟩
    exact ⟨f.mapConfig z, f.mapConfig_mono hxz, f.mapConfig_mono hyz⟩
  refine ⟨hfX, ?_⟩
  ext e₂
  simp only [PESHom.mem_mapConfig_iff, mem_configSup_iff, Set.mem_image]
  constructor
  · rintro ⟨e₁, ⟨x, hx, he₁⟩, hfe⟩
    exact ⟨f.mapConfig x, ⟨x, hx, rfl⟩, ⟨e₁, he₁, hfe⟩⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, ⟨e₁, he₁, hfe⟩⟩
    exact ⟨e₁, ⟨x, hx, he₁⟩, hfe⟩

/-! ## Section 4: Compact Elements = Finite Configurations -/

/-- Auxiliary finite-induction step: in a directed set `X` of configurations whose union covers
a finite set `S : Finset E`, a single configuration `y ∈ X` covers all of `S`. -/
private theorem exists_mem_directed_covering_finset {X : Set (Config 𝔼)}
    (hdir : IsDirectedSet X) (S : Finset E)
    (hcov : ∀ e ∈ S, ∃ y ∈ X, e ∈ y) :
    ∃ y ∈ X, ∀ e ∈ S, e ∈ y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rcases hdir.1 with ⟨y₀, hy₀⟩
    exact ⟨y₀, hy₀, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s ha ih =>
    rcases hcov a (Finset.mem_insert_self a s) with ⟨ya, hya, haya⟩
    rcases ih (fun e he => hcov e (Finset.mem_insert_of_mem he)) with ⟨ys, hys, hsys⟩
    rcases hdir.2 hya hys with ⟨z, hz, hyaz, hysz⟩
    refine ⟨z, hz, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | hes
    · exact hyaz haya
    · exact hysz (hsys e hes)

/-- **Compactness Characterization (`config_isCompact_iff_finite`, Winskel 1987):**
A configuration `x : Config 𝔼` is a compact (finite) element of the configuration domain
`(Config 𝔼, ⊆)` if and only if its event set `x.carrier` is finite. -/
theorem config_isCompact_iff_finite (x : Config 𝔼) :
    IsCompact x ↔ x.carrier.Finite := by
  constructor
  · intro hcomp
    let X : Set (Config 𝔼) := { y : Config 𝔼 | y ≤ x ∧ y.carrier.Finite }
    have hdir : IsDirectedSet X := by
      refine ⟨⟨⊥, bot_le, Set.finite_empty⟩, ?_⟩
      rintro y₁ ⟨hy₁x, hy₁f⟩ y₂ ⟨hy₂x, hy₂f⟩
      have hcompat : Compatible y₁ y₂ := ⟨x, hy₁x, hy₂x⟩
      let z := configJoin y₁ y₂ hcompat
      have hzx : z ≤ x := by
        intro e he
        rcases he with h₁ | h₂
        · exact hy₁x h₁
        · exact hy₂x h₂
      have hzf : z.carrier.Finite := Set.Finite.union hy₁f hy₂f
      refine ⟨z, ⟨hzx, hzf⟩, ?_, ?_⟩
      · intro e he; exact Or.inl he
      · intro e he; exact Or.inr he
    have hlub : IsLUB X x := by
      refine ⟨fun _ hy => hy.1, ?_⟩
      intro u hu e he
      have hp_mem : Config.principal 𝔼 e ∈ X :=
        ⟨Config.principal_le_iff.mpr he, 𝔼.finite_causes e⟩
      exact Config.principal_le_iff.mp (hu hp_mem)
    rcases hcomp X x hdir hlub le_rfl with ⟨y, ⟨hyx, hyf⟩, hxy⟩
    have heq : x = y := le_antisymm hxy hyx
    exact heq ▸ hyf
  · intro hfin X u hdir hlub hxu
    have hpc : PairwiseCompatible X := hdir.pairwiseCompatible
    have hu_eq : u = configSup X hpc := eq_configSup_of_isLUB hlub
    have hcov : ∀ e ∈ hfin.toFinset, ∃ y ∈ X, e ∈ y := by
      intro e he
      have hex : e ∈ x := hfin.mem_toFinset.mp he
      have heu : e ∈ configSup X hpc := hu_eq ▸ hxu hex
      exact mem_configSup_iff.mp heu
    rcases exists_mem_directed_covering_finset hdir hfin.toFinset hcov with ⟨y, hyX, hycov⟩
    refine ⟨y, hyX, ?_⟩
    intro e he
    exact hycov e (hfin.mem_toFinset.mpr he)

/-- Every principal configuration `⌈e⌉` is compact in `𝒟(𝔼)`. -/
theorem principal_isCompact (𝔼 : PES E) (e : E) :
    IsCompact (Config.principal 𝔼 e) :=
  (config_isCompact_iff_finite (Config.principal 𝔼 e)).mpr (𝔼.finite_causes e)

/-! ## Section 5: Complete Primes = Principal Configurations & Prime Algebraicity -/

/-- Every principal configuration `⌈e⌉` is a complete prime of `(Config 𝔼, ⊆)`. -/
theorem principal_isCompletePrime (𝔼 : PES E) (e : E) :
    IsCompletePrime (Config.principal 𝔼 e) := by
  intro X u hpc hlub hle
  have hu_eq : u = configSup X hpc := eq_configSup_of_isLUB hlub
  have heu : e ∈ configSup X hpc := hu_eq ▸ Config.principal_le_iff.mp hle
  rcases mem_configSup_iff.mp heu with ⟨x, hxX, hex⟩
  exact ⟨x, hxX, Config.principal_le_iff.mpr hex⟩

/-- The set of principal configurations below `x` has `x` as its exact least upper bound. -/
theorem isLUB_principals_below (x : Config 𝔼) :
    IsLUB { p : Config 𝔼 | ∃ e ∈ x, p = Config.principal 𝔼 e } x := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact Config.principal_le_iff.mpr he
  · intro u hu e he
    have hp : Config.principal 𝔼 e ≤ u := hu ⟨e, he, rfl⟩
    exact Config.principal_le_iff.mp hp

/-- **Complete Prime Characterization (`config_isCompletePrime_iff`, Winskel 1987):**
A configuration `p : Config 𝔼` is a complete prime of `(Config 𝔼, ⊆)` if and only if `p = ⌈e⌉`
for some event `e : E`. -/
theorem config_isCompletePrime_iff (p : Config 𝔼) :
    IsCompletePrime p ↔ ∃ e : E, p = Config.principal 𝔼 e := by
  constructor
  · intro hp
    let X : Set (Config 𝔼) := { q : Config 𝔼 | ∃ e ∈ p, q = Config.principal 𝔼 e }
    have hpc : PairwiseCompatible X := by
      refine pairwiseCompatible_of_bddAbove (u := p) ?_
      rintro _ ⟨e, he, rfl⟩
      exact Config.principal_le_iff.mpr he
    have hlub : IsLUB X p := isLUB_principals_below p
    rcases hp X p hpc hlub le_rfl with ⟨_, ⟨e, he, rfl⟩, hle⟩
    exact ⟨e, le_antisymm hle (Config.principal_le_iff.mpr he)⟩
  · rintro ⟨e, rfl⟩
    exact principal_isCompletePrime 𝔼 e

/-- **Unique Complete Prime Representation (`config_isCompletePrime_iff_existsUnique`):**
`p : Config 𝔼` is a complete prime iff `p = ⌈e⌉` for a *unique* event `e : E`. -/
theorem config_isCompletePrime_iff_existsUnique (p : Config 𝔼) :
    IsCompletePrime p ↔ ∃! e : E, p = Config.principal 𝔼 e := by
  rw [config_isCompletePrime_iff]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, rfl, fun e' h => (Config.principal_injective 𝔼 h).symm⟩
  · rintro ⟨e, he, _⟩
    exact ⟨e, he⟩

/-- **Prime Algebraicity of `𝒟(𝔼)` (`config_prime_algebraic`, Winskel 1987):**
Every configuration `x : Config 𝔼` is the exact least upper bound of the set of complete
primes below it. -/
theorem config_prime_algebraic (x : Config 𝔼) :
    IsLUB { p : Config 𝔼 | IsCompletePrime p ∧ p ≤ x } x := by
  have hset : { p : Config 𝔼 | IsCompletePrime p ∧ p ≤ x } =
      { p : Config 𝔼 | ∃ e ∈ x, p = Config.principal 𝔼 e } := by
    ext p
    constructor
    · rintro ⟨hp, hpx⟩
      rcases (config_isCompletePrime_iff p).mp hp with ⟨e, rfl⟩
      exact ⟨e, Config.principal_le_iff.mp hpx, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨principal_isCompletePrime 𝔼 e, Config.principal_le_iff.mpr he⟩
  rw [hset]
  exact isLUB_principals_below x

/-- Explicit set-union form of prime algebraicity: `x.carrier = ⋃ e ∈ x, (⌈e⌉).carrier`. -/
theorem config_eq_biUnion_principals (x : Config 𝔼) :
    x.carrier = ⋃ e ∈ x.carrier, (Config.principal 𝔼 e).carrier := by
  ext e
  simp only [Set.mem_iUnion, Config.mem_carrier_iff, Config.mem_principal_iff]
  constructor
  · intro he
    exact ⟨e, he, 𝔼.le_refl e⟩
  · rintro ⟨e', he', hle⟩
    exact x.downClosed he' hle

/-- **Finitariness of Complete Primes (`config_completePrime_finite_primes_below`):**
Below every complete prime `p : Config 𝔼`, there are only finitely many complete primes. -/
theorem config_completePrime_finite_primes_below (p : Config 𝔼) (hp : IsCompletePrime p) :
    { q : Config 𝔼 | IsCompletePrime q ∧ q ≤ p }.Finite := by
  rcases (config_isCompletePrime_iff p).mp hp with ⟨e, rfl⟩
  have hsub : { q : Config 𝔼 | IsCompletePrime q ∧ q ≤ Config.principal 𝔼 e } ⊆
      Config.principal 𝔼 '' 𝔼.causes e := by
    rintro q ⟨hq, hqp⟩
    rcases (config_isCompletePrime_iff q).mp hq with ⟨e', rfl⟩
    exact ⟨e', (Config.principal_le_principal_iff 𝔼).mp hqp, rfl⟩
  exact Set.Finite.subset ((𝔼.finite_causes e).image _) hsub

/-- **Strong Finitariness (`config_completePrime_finite_below`):**
Below every complete prime `p : Config 𝔼`, there are only finitely many configurations
(all subsets of the finite set `↓e`). -/
theorem config_completePrime_finite_below (p : Config 𝔼) (hp : IsCompletePrime p) :
    { y : Config 𝔼 | y ≤ p }.Finite := by
  rcases (config_isCompletePrime_iff p).mp hp with ⟨e, rfl⟩
  have hpow : (Set.powerset (𝔼.causes e)).Finite := (𝔼.finite_causes e).powerset
  have hinj : Set.InjOn Config.carrier { y : Config 𝔼 | y ≤ Config.principal 𝔼 e } :=
    fun _ _ _ _ h => Config.carrier_inj h
  have himg : Config.carrier '' { y : Config 𝔼 | y ≤ Config.principal 𝔼 e } ⊆
      Set.powerset (𝔼.causes e) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  exact Set.Finite.of_finite_image (hpow.subset himg) hinj

end ConfigDomain

end PNP.Winskel87ConfigDomainCore
