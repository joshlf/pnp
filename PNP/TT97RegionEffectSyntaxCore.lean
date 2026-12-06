/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union

set_option autoImplicit false

/-!
# Tofte–Talpin (1997) Region Type-and-Effect Calculus: Syntax and Static Semantics

This module establishes the syntactic and static-semantics foundations of Mads Tofte and
Jean-Pierre Talpin's region-based memory management calculus, *"Region-Based Memory Management"*,
*Information and Computation* **132**(2):109–176 (February 1997),
`doi:10.1006/inco.1996.2613` (preliminary version in POPL 1994).

## Contents

1. **Regions, Effects, and Locally Nameless Region References (`Region`, `Eff`, `RegRef`,
   `SynEff`):**
   - Concrete runtime/free region identifiers `Region := Nat` and finite region-access effect
     sets `Eff := Finset Region`, with semantic access constructors `effPut ρ := {ρ}` and
     `effGet ρ := {ρ}` tracking both heap allocation into `ρ` (`put`) and dereference /
     projection / closure application from `ρ` (`get`).
   - Locally nameless region references `RegRef` (`fvar ρ` for free/runtime regions, `bvar k`
     for bound region variables under `letregion`, `rabs`, and `forallR`), paired with syntactic
     effect sets `SynEff := Finset RegRef` and exact round-trip conversions `effToSyn` /
     `freeRegsSynEff`.
2. **Region-Annotated Types, Contexts, and Expressions (`RTy`, `RCtx`, `RExpr`):**
   - Region-annotated types (`int`, `pair τ₁ τ₂ r`, `arrow τ₁ ε τ₂ r`, `forallR ε τ`) with
     decidable equality, local closure predicates (`TyLcAt`, `EnvLc`), and free-region
     collectors (`freeRegsTy`, `freeRegsEnv`).
   - Call-by-value region-annotated expressions (`intLit`, `var`, `lamAt`, `app`, `pairAt`,
     `fst`, `snd`, `letregion`, `rabs`, `rapp`) plus runtime heap pointers (`loc ρ a`) and
     active region-stack frames (`inRegion ρ e`), with value classification (`IsVal`),
     source-purity predicates (`NoInRegion`, `NoSuspendedInRegion`), active region-frame lists
     (`activeRegions`), and named surface smart constructors (`letregionNamed`, `rabsNamed`,
     `forallRNamed`).
3. **Capture-Free Region & Term Substitution Algebras:**
   - Complete locally nameless opening (`openReg*`), closing (`closeReg*`), and region
     substitution (`substReg*`) algebras with unconditional `subst`/`open` commutation.
   - Orthogonal de Bruijn term-variable renaming (`renTerm`) and substitution (`substTerm`,
     `substTerm0`) commuting cleanly with all region operations.
4. **Monotonic Store Typings and the Tofte–Talpin Type-and-Effect System (`HasEffectType`):**
   - Heap object typings (`HeapObjTy`), monotonic store typings (`StoreTy`, `StoreTyExt`),
     freshness/boundedness predicates (`StFreeOf`, `StBoundedBy`), and the full typing judgment
     `HasEffectType Γ st e τ ε` featuring the **`letregion` non-escape side condition**
     (`ρ ∉ freeRegsTy τ ∧ ρ ∉ freeRegsEnv Γ`, discharging `ρ` from the active effect) and
     effect subsumption (`ε₁ ⊆ ε₂`).
   - Metatheoretic foundations: regularity (`hasEffectType_lc`), store-typing weakening
     (`hasEffectType_store_ext`), term renaming/weakening/substitution
     (`hasEffectType_substTerm0`), fresh-region substitution (`hasEffectType_substReg`),
     any-fresh-region `letregion`/`rabs` opening (`hasEffectType_letregion_open_fresh`,
     `hasEffectType_rabs_open_fresh`), named surface derived rules
     (`hasEffectType_letregionNamed`, `hasEffectType_rabsNamed`), value purity, canonical
     forms, and inversion lemmas through subsumption.

## Prior Art Credit & Honest Scope Notes

- **Historical Lineage:** Region-based memory management with static type-and-effect inference
  was introduced by Tofte & Talpin (POPL 1994; *Inf. Comput.* 1997,
  `doi:10.1006/inco.1996.2613`), building on Lucassen–Gifford and Talpin–Jouvelot effect
  systems. Simplified syntactic and stratified soundness proofs were developed by Helsen &
  Thiemann (2000), Calcagno (POPL 2001), Henglein–Makholm–Niss (2001), and Fluet & Morrisett
  (2004/2006), and adapted to safe systems programming in Cyclone (Grossman et al., PLDI 2002).
- **Prior Mechanizations:** Region calculi and region type-and-effect soundness proofs have
  been mechanized previously in Coq/Rocq, Isabelle/HOL, and Lean (including work by
  Calcagno–Helsen–Thiemann and Fluet–Morrisett-style developments).
- **Honest Scope:** This development formalizes the core call-by-value region-annotated
  lambda calculus with pairs, closures, region polymorphism (`forallR`/`rabs`/`rapp`),
  `letregion`, and effect subsumption using locally nameless region binders and de Bruijn term
  variables. ML-style type/region *inference* (effect variables, constraint solving,
  polymorphic recursion `letrec`, and MLKit multiplicity analysis) is outside the scope of
  these core modules.
-/

namespace PNP.TT97RegionEffectSyntaxCore

/-! ## Section 1: Regions, Effects, and Locally Nameless Region References -/

/-- Concrete region identifier (used for free static region names and runtime region IDs). -/
abbrev Region := Nat

/-- Concrete region-access effect set tracking which regions may be allocated (`put`) or
dereferenced (`get`) during evaluation. -/
abbrev Eff := Finset Region

/-- Effect of allocating a closure or pair in region `ρ` (`put ρ`). -/
def effPut (ρ : Region) : Eff := {ρ}

/-- Effect of reading, projecting, or invoking a heap object in region `ρ` (`get ρ`). -/
def effGet (ρ : Region) : Eff := {ρ}

/-- Locally nameless region reference appearing in types, syntactic effects, and expressions:
`fvar ρ` denotes a free or live runtime region `ρ`, while `bvar k` denotes the `k`-th
enclosing region binder (`letregion`, `rabs`, or `forallR`). -/
inductive RegRef where
  | fvar (ρ : Region)
  | bvar (k : Nat)
  deriving DecidableEq, Repr

/-- Syntactic effect set stored inside region types (`arrow` and `forallR`), permitting both
free regions `fvar ρ` and bound region variables `bvar k`. -/
abbrev SynEff := Finset RegRef

/-- Embed a concrete effect `ε : Eff` into a locally closed syntactic effect `SynEff`. -/
def effToSyn (ε : Eff) : SynEff := ε.image RegRef.fvar

/-- Extract all free region identifiers occurring in a single `RegRef`. -/
def RegRef.freeRegs : RegRef → Eff
  | .fvar ρ => {ρ}
  | .bvar _ => ∅

/-- Extract all free region identifiers occurring in a syntactic effect `ε : SynEff`. -/
def freeRegsSynEff (ε : SynEff) : Eff :=
  ε.biUnion RegRef.freeRegs

/-- Substitute region `x ↦ u` on a concrete region identifier. -/
def substRegion (x u ρ : Region) : Region :=
  if ρ = x then u else ρ

/-- Substitute concrete region `x ↦ u` across an effect set `ε : Eff`. -/
def substEff (x u : Region) (ε : Eff) : Eff :=
  ε.image (substRegion x u)

/-- Open bound region index `k` with concrete region `u` in a `RegRef`. -/
def RegRef.open (k : Nat) (u : Region) : RegRef → RegRef
  | .fvar ρ => .fvar ρ
  | .bvar j => if j = k then .fvar u else .bvar j

/-- Close free region `x` into bound region index `k` in a `RegRef`. -/
def RegRef.close (k : Nat) (x : Region) : RegRef → RegRef
  | .fvar ρ => if ρ = x then .bvar k else .fvar ρ
  | .bvar j => .bvar j

/-- Substitute free region `x ↦ u` in a `RegRef`, leaving bound indices untouched. -/
def RegRef.subst (x u : Region) : RegRef → RegRef
  | .fvar ρ => .fvar (substRegion x u ρ)
  | .bvar j => .bvar j

/-- Local-closure predicate for `RegRef`: every bound index is strictly below `k`. -/
def RegRef.lcAt (k : Nat) : RegRef → Prop
  | .fvar _ => True
  | .bvar j => j < k

/-- Open bound region index `k` with concrete region `u` across a `SynEff`. -/
def openSynEff (k : Nat) (u : Region) (ε : SynEff) : SynEff :=
  ε.image (RegRef.open k u)

/-- Close free region `x` into bound region index `k` across a `SynEff`. -/
def closeSynEff (k : Nat) (x : Region) (ε : SynEff) : SynEff :=
  ε.image (RegRef.close k x)

/-- Substitute free region `x ↦ u` across a `SynEff`. -/
def substSynEff (x u : Region) (ε : SynEff) : SynEff :=
  ε.image (RegRef.subst x u)

/-- Local-closure predicate for `SynEff`: every element is `RegRef.lcAt k`. -/
def SynEffLcAt (k : Nat) (ε : SynEff) : Prop :=
  ∀ r ∈ ε, r.lcAt k

/-- Constructive fresh region strictly outside a finite exclusion set `L`. -/
def freshOutside (L : Finset Region) : Region :=
  L.sup id + 1

/-- `freshOutside L` is strictly larger than every member of `L`. -/
theorem freshOutside_gt {L : Finset Region} {x : Region} (hx : x ∈ L) :
    x < freshOutside L := by
  have hle : x ≤ L.sup id := Finset.le_sup (f := id) hx
  change x < L.sup id + 1
  exact Nat.lt_succ_of_le hle

/-- `freshOutside L` is strictly larger than every member of `L`, hence never in `L`. -/
theorem freshOutside_not_mem (L : Finset Region) : freshOutside L ∉ L := by
  intro hmem
  have hle : L.sup id + 1 ≤ L.sup id := Finset.le_sup (f := id) hmem
  exact Nat.not_succ_le_self (L.sup id) hle

/-- Membership characterization for `freeRegsSynEff`. -/
theorem mem_freeRegsSynEff {ρ : Region} {ε : SynEff} :
    ρ ∈ freeRegsSynEff ε ↔ RegRef.fvar ρ ∈ ε := by
  unfold freeRegsSynEff
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨r, hr, hmem⟩
    cases r with
    | fvar ρ' =>
      simp only [RegRef.freeRegs, Finset.mem_singleton] at hmem
      subst hmem
      exact hr
    | bvar j =>
      simp [RegRef.freeRegs] at hmem
  · intro hmem
    exact ⟨.fvar ρ, hmem, by simp [RegRef.freeRegs]⟩

/-- Converting `Eff → SynEff → Eff` recovers the exact original effect. -/
@[simp] theorem freeRegsSynEff_effToSyn (ε : Eff) : freeRegsSynEff (effToSyn ε) = ε := by
  ext ρ
  simp [mem_freeRegsSynEff, effToSyn]

/-- `effToSyn` is injective on `Eff`. -/
theorem effToSyn_injective {ε₁ ε₂ : Eff} (h : effToSyn ε₁ = effToSyn ε₂) : ε₁ = ε₂ := by
  have := congrArg freeRegsSynEff h
  simpa using this

/-- Every embedded concrete effect `effToSyn ε` is locally closed at any depth `k`. -/
theorem synEffLcAt_effToSyn (k : Nat) (ε : Eff) : SynEffLcAt k (effToSyn ε) := by
  intro r hr
  simp only [effToSyn, Finset.mem_image] at hr
  rcases hr with ⟨ρ, _, rfl⟩
  trivial

/-- A `SynEff` locally closed at depth `0` contains only `fvar`s and equals `effToSyn` of its
free regions. -/
theorem effToSyn_freeRegsSynEff {ε : SynEff} (hlc : SynEffLcAt 0 ε) :
    effToSyn (freeRegsSynEff ε) = ε := by
  ext r
  cases r with
  | fvar ρ =>
    simp [effToSyn, mem_freeRegsSynEff]
  | bvar j =>
    constructor
    · intro h
      simp [effToSyn] at h
    · intro h
      have := hlc (.bvar j) h
      simp [RegRef.lcAt] at this

/-- `RegRef.lcAt` is monotone in the binder depth `k`. -/
theorem RegRef.lcAt_mono {k₁ k₂ : Nat} {r : RegRef} (hk : k₁ ≤ k₂) (h : r.lcAt k₁) :
    r.lcAt k₂ := by
  cases r with
  | fvar _ => trivial
  | bvar j => exact Nat.lt_of_lt_of_le h hk

/-- `SynEffLcAt` is monotone in the binder depth `k`. -/
theorem synEffLcAt_mono {k₁ k₂ : Nat} {ε : SynEff} (hk : k₁ ≤ k₂) (h : SynEffLcAt k₁ ε) :
    SynEffLcAt k₂ ε :=
  fun r hr => RegRef.lcAt_mono hk (h r hr)

/-- Opening a locally closed `RegRef` at index `k` is a no-op. -/
theorem RegRef.open_lcAt {k : Nat} {u : Region} {r : RegRef} (h : r.lcAt k) :
    r.open k u = r := by
  cases r with
  | fvar _ => rfl
  | bvar j =>
    simp only [RegRef.lcAt] at h
    have hne : j ≠ k := Nat.ne_of_lt h
    simp [RegRef.open, hne]

/-- Opening a locally closed `SynEff` at index `k` is a no-op. -/
theorem openSynEff_lcAt {k : Nat} {u : Region} {ε : SynEff} (h : SynEffLcAt k ε) :
    openSynEff k u ε = ε := by
  ext r
  simp only [openSynEff, Finset.mem_image]
  constructor
  · rintro ⟨r', hr', rfl⟩
    rw [RegRef.open_lcAt (h r' hr')]
    exact hr'
  · intro hr
    exact ⟨r, hr, RegRef.open_lcAt (h r hr)⟩

/-- Opening a `RegRef` locally closed at `k + 1` makes it locally closed at `k`. -/
theorem RegRef.lcAt_open {k : Nat} {u : Region} {r : RegRef} (h : r.lcAt (k + 1)) :
    (r.open k u).lcAt k := by
  cases r with
  | fvar _ => trivial
  | bvar j =>
    simp only [RegRef.lcAt] at h
    by_cases hjk : j = k
    · simp [RegRef.open, hjk, RegRef.lcAt]
    · simp only [RegRef.open, hjk, ↓reduceIte, RegRef.lcAt]
      omega

/-- Opening a `SynEff` locally closed at `k + 1` makes it locally closed at `k`. -/
theorem synEffLcAt_open {k : Nat} {u : Region} {ε : SynEff} (h : SynEffLcAt (k + 1) ε) :
    SynEffLcAt k (openSynEff k u ε) := by
  intro r hr
  simp only [openSynEff, Finset.mem_image] at hr
  rcases hr with ⟨r', hr', rfl⟩
  exact RegRef.lcAt_open (h r' hr')

/-- Closing a `RegRef` locally closed at `k` makes it locally closed at `k + 1`. -/
theorem RegRef.lcAt_close {k : Nat} {x : Region} {r : RegRef} (h : r.lcAt k) :
    (r.close k x).lcAt (k + 1) := by
  cases r with
  | fvar ρ =>
    by_cases hρ : ρ = x <;> simp [RegRef.close, hρ, RegRef.lcAt]
  | bvar j =>
    simp only [RegRef.close, RegRef.lcAt] at h ⊢
    omega

/-- Closing a `SynEff` locally closed at `k` makes it locally closed at `k + 1`. -/
theorem synEffLcAt_close {k : Nat} {x : Region} {ε : SynEff} (h : SynEffLcAt k ε) :
    SynEffLcAt (k + 1) (closeSynEff k x ε) := by
  intro r hr
  simp only [closeSynEff, Finset.mem_image] at hr
  rcases hr with ⟨r', hr', rfl⟩
  exact RegRef.lcAt_close (h r' hr')

/-- Substituting a free region preserves `RegRef.lcAt`. -/
theorem RegRef.lcAt_subst {k : Nat} {x u : Region} {r : RegRef} (h : r.lcAt k) :
    (r.subst x u).lcAt k := by
  cases r with
  | fvar _ => trivial
  | bvar j => exact h

/-- Substituting a free region preserves `SynEffLcAt`. -/
theorem synEffLcAt_subst {k : Nat} {x u : Region} {ε : SynEff} (h : SynEffLcAt k ε) :
    SynEffLcAt k (substSynEff x u ε) := by
  intro r hr
  simp only [substSynEff, Finset.mem_image] at hr
  rcases hr with ⟨r', hr', rfl⟩
  exact RegRef.lcAt_subst (h r' hr')

/-- Unconditional commutation of `RegRef.subst` and `RegRef.open`. -/
theorem RegRef.subst_open (x u : Region) (k : Nat) (y : Region) (r : RegRef) :
    (r.open k y).subst x u = (r.subst x u).open k (substRegion x u y) := by
  cases r with
  | fvar ρ => rfl
  | bvar j =>
    by_cases hjk : j = k <;> simp [RegRef.open, RegRef.subst, hjk]

/-- Unconditional commutation of `substSynEff` and `openSynEff`. -/
theorem substSynEff_openSynEff (x u : Region) (k : Nat) (y : Region) (ε : SynEff) :
    substSynEff x u (openSynEff k y ε) = openSynEff k (substRegion x u y) (substSynEff x u ε) := by
  unfold substSynEff openSynEff
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext r
  exact RegRef.subst_open x u k y r

/-- Substituting a region not present in a `RegRef` is a no-op. -/
theorem RegRef.subst_fresh {x u : Region} {r : RegRef} (hx : x ∉ r.freeRegs) :
    r.subst x u = r := by
  cases r with
  | fvar ρ =>
    simp only [RegRef.freeRegs, Finset.mem_singleton] at hx
    have hne : ρ ≠ x := fun h => hx h.symm
    simp [RegRef.subst, substRegion, hne]
  | bvar _ => rfl

/-- Substituting a region not in `freeRegsSynEff ε` leaves `ε` unchanged. -/
theorem substSynEff_fresh {x u : Region} {ε : SynEff} (hx : x ∉ freeRegsSynEff ε) :
    substSynEff x u ε = ε := by
  ext r
  simp only [substSynEff, Finset.mem_image]
  constructor
  · rintro ⟨r', hr', rfl⟩
    have hne : x ∉ r'.freeRegs := by
      intro hmem
      apply hx
      exact Finset.mem_biUnion.mpr ⟨r', hr', hmem⟩
    rw [RegRef.subst_fresh hne]
    exact hr'
  · intro hr
    have hne : x ∉ r.freeRegs := by
      intro hmem
      apply hx
      exact Finset.mem_biUnion.mpr ⟨r, hr, hmem⟩
    exact ⟨r, hr, RegRef.subst_fresh hne⟩

/-- Substituting a region not in `ε : Eff` leaves `ε` unchanged. -/
theorem substEff_fresh {x u : Region} {ε : Eff} (hx : x ∉ ε) : substEff x u ε = ε := by
  ext ρ
  simp only [substEff, Finset.mem_image]
  constructor
  · rintro ⟨ρ', hρ', rfl⟩
    have hne : ρ' ≠ x := fun h => hx (h ▸ hρ')
    simpa [substRegion, hne] using hρ'
  · intro hρ
    have hne : ρ ≠ x := fun h => hx (h ▸ hρ)
    exact ⟨ρ, hρ, by simp [substRegion, hne]⟩

/-- Opening after closing recovers a locally closed `RegRef`. -/
theorem RegRef.open_close {k : Nat} {x : Region} {r : RegRef} (h : r.lcAt k) :
    (r.close k x).open k x = r := by
  cases r with
  | fvar ρ =>
    by_cases hρ : ρ = x <;> simp [RegRef.close, RegRef.open, hρ]
  | bvar j =>
    simp only [RegRef.lcAt] at h
    have hne : j ≠ k := Nat.ne_of_lt h
    simp [RegRef.close, RegRef.open, hne]

/-- Opening after closing recovers a locally closed `SynEff`. -/
theorem openSynEff_closeSynEff {k : Nat} {x : Region} {ε : SynEff} (h : SynEffLcAt k ε) :
    openSynEff k x (closeSynEff k x ε) = ε := by
  unfold openSynEff closeSynEff
  rw [Finset.image_image]
  ext r
  simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨r', hr', rfl⟩
    rw [RegRef.open_close (h r' hr')]
    exact hr'
  · intro hr
    exact ⟨r, hr, RegRef.open_close (h r hr)⟩

/-- `substEff` on the empty effect is empty. -/
@[simp] theorem substEff_empty (x u : Region) : substEff x u ∅ = ∅ := by
  simp [substEff]

/-- `substEff` on a singleton is the substituted singleton. -/
@[simp] theorem substEff_singleton (x u ρ : Region) :
    substEff x u {ρ} = {substRegion x u ρ} := by
  simp [substEff]

/-- `substEff` distributes over `insert`. -/
@[simp] theorem substEff_insert (x u ρ : Region) (ε : Eff) :
    substEff x u (insert ρ ε) = insert (substRegion x u ρ) (substEff x u ε) := by
  simp [substEff, Finset.image_insert]

/-- `substEff` distributes over `∪`. -/
@[simp] theorem substEff_union (x u : Region) (ε₁ ε₂ : Eff) :
    substEff x u (ε₁ ∪ ε₂) = substEff x u ε₁ ∪ substEff x u ε₂ := by
  simp [substEff, Finset.image_union]

/-- `substEff` is monotone with respect to `⊆`. -/
theorem substEff_mono {x u : Region} {ε₁ ε₂ : Eff} (h : ε₁ ⊆ ε₂) :
    substEff x u ε₁ ⊆ substEff x u ε₂ :=
  Finset.image_subset_image h

/-- `substSynEff` commutes with `effToSyn`. -/
@[simp] theorem substSynEff_effToSyn (x u : Region) (ε : Eff) :
    substSynEff x u (effToSyn ε) = effToSyn (substEff x u ε) := by
  unfold substSynEff effToSyn substEff
  rw [Finset.image_image, Finset.image_image]
  rfl

/-- `substEff` commutes with `freeRegsSynEff`. -/
theorem substEff_freeRegsSynEff (x u : Region) (ε : SynEff) :
    substEff x u (freeRegsSynEff ε) = freeRegsSynEff (substSynEff x u ε) := by
  ext ρ
  simp only [substEff, mem_freeRegsSynEff, substSynEff, Finset.mem_image]
  constructor
  · rintro ⟨ρ', hρ', rfl⟩
    exact ⟨.fvar ρ', hρ', rfl⟩
  · rintro ⟨r, hr, hreq⟩
    cases r with
    | fvar ρ' =>
      simp only [RegRef.subst, RegRef.fvar.injEq] at hreq
      exact ⟨ρ', hr, hreq⟩
    | bvar _ =>
      simp [RegRef.subst] at hreq

/-- `substEff` commutes with `freeRegsSynEff ∘ openSynEff 0 y` on any `SynEff`. -/
theorem substEff_freeRegsSynEff_open (x u y : Region) (ε : SynEff) :
    substEff x u (freeRegsSynEff (openSynEff 0 y ε)) =
      freeRegsSynEff (openSynEff 0 (substRegion x u y) (substSynEff x u ε)) := by
  rw [substEff_freeRegsSynEff, substSynEff_openSynEff]

/-- Opening `openSynEff 0 u ε` via a fresh variable `x ∉ freeRegsSynEff ε`. -/
theorem substEff_freeRegsSynEff_open_intro {x u : Region} {ε : SynEff}
    (hx : x ∉ freeRegsSynEff ε) :
    freeRegsSynEff (openSynEff 0 u ε) =
      substEff x u (freeRegsSynEff (openSynEff 0 x ε)) := by
  rw [substEff_freeRegsSynEff_open, substSynEff_fresh hx]
  simp [substRegion]

/-- Free regions of `substEff x u ε` are bounded by `insert u (ε.erase x)` (or `substEff`). -/
theorem not_mem_substEff {x u ρ : Region} {ε : Eff} (hρu : ρ ≠ u) (hρε : ρ ∉ ε) :
    ρ ∉ substEff x u ε := by
  intro hmem
  simp only [substEff, Finset.mem_image] at hmem
  rcases hmem with ⟨ρ', hρ', hsubst⟩
  by_cases hρ'x : ρ' = x
  · simp [substRegion, hρ'x] at hsubst
    exact hρu hsubst.symm
  · simp [substRegion, hρ'x] at hsubst
    exact hρε (hsubst ▸ hρ')

/-- Free regions of `openSynEff k u ε` are contained in `insert u (freeRegsSynEff ε)`. -/
theorem freeRegsSynEff_open_subset (k : Nat) (u : Region) (ε : SynEff) :
    freeRegsSynEff (openSynEff k u ε) ⊆ insert u (freeRegsSynEff ε) := by
  intro ρ hρ
  rw [mem_freeRegsSynEff] at hρ
  simp only [openSynEff, Finset.mem_image] at hρ
  rcases hρ with ⟨r, hr, hopen⟩
  cases r with
  | fvar ρ' =>
    simp only [RegRef.open, RegRef.fvar.injEq] at hopen
    subst hopen
    exact Finset.mem_insert_of_mem (mem_freeRegsSynEff.mpr hr)
  | bvar j =>
    by_cases hjk : j = k
    · simp only [RegRef.open, hjk, ↓reduceIte, RegRef.fvar.injEq] at hopen
      subst hopen
      exact Finset.mem_insert_self u _
    · simp [RegRef.open, hjk] at hopen

/-- Closing `x` removes `x` from `freeRegsSynEff`. -/
theorem not_mem_freeRegsSynEff_close (k : Nat) (x : Region) (ε : SynEff) :
    x ∉ freeRegsSynEff (closeSynEff k x ε) := by
  rw [mem_freeRegsSynEff]
  simp only [closeSynEff, Finset.mem_image, not_exists, not_and]
  intro r _
  cases r with
  | fvar ρ =>
    by_cases hρ : ρ = x <;> simp [RegRef.close, hρ]
  | bvar j =>
    simp [RegRef.close]

/-- `freeRegsSynEff` of `closeSynEff` is a subset of the original `freeRegsSynEff`. -/
theorem freeRegsSynEff_close_subset (k : Nat) (x : Region) (ε : SynEff) :
    freeRegsSynEff (closeSynEff k x ε) ⊆ freeRegsSynEff ε := by
  intro ρ hρ
  rw [mem_freeRegsSynEff] at hρ ⊢
  simp only [closeSynEff, Finset.mem_image] at hρ
  rcases hρ with ⟨r, hr, hcl⟩
  cases r with
  | fvar ρ' =>
    by_cases hρ' : ρ' = x
    · simp [RegRef.close, hρ'] at hcl
    · simp only [RegRef.close, hρ', ↓reduceIte, RegRef.fvar.injEq] at hcl
      subst hcl
      exact hr
  | bvar _ =>
    simp [RegRef.close] at hcl

/-! ## Section 2: Region-Annotated Types (`RTy`), Contexts (`RCtx`), and Algebra -/

/-- Region-annotated types of the Tofte–Talpin calculus:
- `int`: unboxed integer type;
- `pair τ₁ τ₂ r`: heap-allocated pair stored in region `r`;
- `arrow τ₁ ε τ₂ r`: heap-allocated closure stored in region `r` with latent effect `ε`;
- `forallR ε τ`: region-polymorphic abstraction with latent effect `ε` and body type `τ`
  (binding region de Bruijn index `0`). -/
inductive RTy where
  | int : RTy
  | pair : RTy → RTy → RegRef → RTy
  | arrow : RTy → SynEff → RTy → RegRef → RTy
  | forallR : SynEff → RTy → RTy

/-- Structural decidable equality for `RTy`. -/
def decEqRTy : (τ₁ τ₂ : RTy) → Decidable (τ₁ = τ₂)
  | .int, .int => isTrue rfl
  | .pair a₁ b₁ r₁, .pair a₂ b₂ r₂ =>
    match decEqRTy a₁ a₂, decEqRTy b₁ b₂, decEq r₁ r₂ with
    | isTrue ha, isTrue hb, isTrue hr => isTrue (by subst ha; subst hb; subst hr; rfl)
    | isFalse ha, _, _ => isFalse (fun h => by cases h; exact ha rfl)
    | _, isFalse hb, _ => isFalse (fun h => by cases h; exact hb rfl)
    | _, _, isFalse hr => isFalse (fun h => by cases h; exact hr rfl)
  | .arrow a₁ e₁ b₁ r₁, .arrow a₂ e₂ b₂ r₂ =>
    match decEqRTy a₁ a₂, decEq e₁ e₂, decEqRTy b₁ b₂, decEq r₁ r₂ with
    | isTrue ha, isTrue he, isTrue hb, isTrue hr =>
      isTrue (by subst ha; subst he; subst hb; subst hr; rfl)
    | isFalse ha, _, _, _ => isFalse (fun h => by cases h; exact ha rfl)
    | _, isFalse he, _, _ => isFalse (fun h => by cases h; exact he rfl)
    | _, _, isFalse hb, _ => isFalse (fun h => by cases h; exact hb rfl)
    | _, _, _, isFalse hr => isFalse (fun h => by cases h; exact hr rfl)
  | .forallR e₁ t₁, .forallR e₂ t₂ =>
    match decEq e₁ e₂, decEqRTy t₁ t₂ with
    | isTrue he, isTrue ht => isTrue (by subst he; subst ht; rfl)
    | isFalse he, _ => isFalse (fun h => by cases h; exact he rfl)
    | _, isFalse ht => isFalse (fun h => by cases h; exact ht rfl)
  | .int, .pair _ _ _ => isFalse (fun h => by cases h)
  | .int, .arrow _ _ _ _ => isFalse (fun h => by cases h)
  | .int, .forallR _ _ => isFalse (fun h => by cases h)
  | .pair _ _ _, .int => isFalse (fun h => by cases h)
  | .pair _ _ _, .arrow _ _ _ _ => isFalse (fun h => by cases h)
  | .pair _ _ _, .forallR _ _ => isFalse (fun h => by cases h)
  | .arrow _ _ _ _, .int => isFalse (fun h => by cases h)
  | .arrow _ _ _ _, .pair _ _ _ => isFalse (fun h => by cases h)
  | .arrow _ _ _ _, .forallR _ _ => isFalse (fun h => by cases h)
  | .forallR _ _, .int => isFalse (fun h => by cases h)
  | .forallR _ _, .pair _ _ _ => isFalse (fun h => by cases h)
  | .forallR _ _, .arrow _ _ _ _ => isFalse (fun h => by cases h)

instance : DecidableEq RTy := decEqRTy

/-- Term typing context mapping de Bruijn term variables to region-annotated types. -/
abbrev RCtx := List RTy

/-- Free regions occurring anywhere in a type `τ : RTy`. -/
def freeRegsTy : RTy → Eff
  | .int => ∅
  | .pair τ₁ τ₂ r => freeRegsTy τ₁ ∪ freeRegsTy τ₂ ∪ r.freeRegs
  | .arrow τ₁ ε τ₂ r => freeRegsTy τ₁ ∪ freeRegsSynEff ε ∪ freeRegsTy τ₂ ∪ r.freeRegs
  | .forallR ε τ => freeRegsSynEff ε ∪ freeRegsTy τ

/-- Free regions occurring anywhere in a term context `Γ : RCtx`. -/
def freeRegsEnv : RCtx → Eff
  | [] => ∅
  | τ :: Γ => freeRegsTy τ ∪ freeRegsEnv Γ

/-- Local-closure predicate for `RTy`: all bound region variables are strictly below `k`. -/
def TyLcAt (k : Nat) : RTy → Prop
  | .int => True
  | .pair τ₁ τ₂ r => TyLcAt k τ₁ ∧ TyLcAt k τ₂ ∧ r.lcAt k
  | .arrow τ₁ ε τ₂ r => TyLcAt k τ₁ ∧ SynEffLcAt k ε ∧ TyLcAt k τ₂ ∧ r.lcAt k
  | .forallR ε τ => SynEffLcAt (k + 1) ε ∧ TyLcAt (k + 1) τ

/-- Local-closure predicate for contexts: every entry is locally closed at depth `0`. -/
def EnvLc (Γ : RCtx) : Prop :=
  ∀ τ ∈ Γ, TyLcAt 0 τ

/-- Open bound region index `k` with concrete region `u` in a type `RTy`. -/
def openTy (k : Nat) (u : Region) : RTy → RTy
  | .int => .int
  | .pair τ₁ τ₂ r => .pair (openTy k u τ₁) (openTy k u τ₂) (r.open k u)
  | .arrow τ₁ ε τ₂ r => .arrow (openTy k u τ₁) (openSynEff k u ε) (openTy k u τ₂) (r.open k u)
  | .forallR ε τ => .forallR (openSynEff (k + 1) u ε) (openTy (k + 1) u τ)

/-- Close free region `x` into bound region index `k` in a type `RTy`. -/
def closeTy (k : Nat) (x : Region) : RTy → RTy
  | .int => .int
  | .pair τ₁ τ₂ r => .pair (closeTy k x τ₁) (closeTy k x τ₂) (r.close k x)
  | .arrow τ₁ ε τ₂ r => .arrow (closeTy k x τ₁) (closeSynEff k x ε) (closeTy k x τ₂) (r.close k x)
  | .forallR ε τ => .forallR (closeSynEff (k + 1) x ε) (closeTy (k + 1) x τ)

/-- Substitute free region `x ↦ u` across a type `RTy`. -/
def substTy (x u : Region) : RTy → RTy
  | .int => .int
  | .pair τ₁ τ₂ r => .pair (substTy x u τ₁) (substTy x u τ₂) (r.subst x u)
  | .arrow τ₁ ε τ₂ r => .arrow (substTy x u τ₁) (substSynEff x u ε) (substTy x u τ₂) (r.subst x u)
  | .forallR ε τ => .forallR (substSynEff x u ε) (substTy x u τ)

/-- Substitute free region `x ↦ u` across every type in a context `Γ`. -/
def substEnv (x u : Region) (Γ : RCtx) : RCtx :=
  Γ.map (substTy x u)

/-- Named surface smart constructor for region-polymorphic types `∀ρ. !ε → τ`. -/
def forallRNamed (ρ : Region) (ε : Eff) (τ : RTy) : RTy :=
  .forallR (closeSynEff 0 ρ (effToSyn ε)) (closeTy 0 ρ τ)

/-- `TyLcAt` is monotone in binder depth `k`. -/
theorem tyLcAt_mono {k₁ k₂ : Nat} {τ : RTy} (hk : k₁ ≤ k₂) (h : TyLcAt k₁ τ) :
    TyLcAt k₂ τ := by
  induction τ generalizing k₁ k₂ with
  | int => trivial
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    exact ⟨ih₁ hk h.1, ih₂ hk h.2.1, RegRef.lcAt_mono hk h.2.2⟩
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    exact ⟨ih₁ hk h.1, synEffLcAt_mono hk h.2.1, ih₂ hk h.2.2.1, RegRef.lcAt_mono hk h.2.2.2⟩
  | forallR ε τ ih =>
    exact ⟨synEffLcAt_mono (Nat.succ_le_succ hk) h.1, ih (Nat.succ_le_succ hk) h.2⟩

/-- Opening a locally closed type at index `k` is a no-op. -/
theorem openTy_lcAt {k : Nat} {u : Region} {τ : RTy} (h : TyLcAt k τ) :
    openTy k u τ = τ := by
  induction τ generalizing k with
  | int => rfl
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    simp [openTy, ih₁ h.1, ih₂ h.2.1, RegRef.open_lcAt h.2.2]
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    simp [openTy, ih₁ h.1, openSynEff_lcAt h.2.1, ih₂ h.2.2.1, RegRef.open_lcAt h.2.2.2]
  | forallR ε τ ih =>
    simp [openTy, openSynEff_lcAt h.1, ih h.2]

/-- Opening a type locally closed at `k + 1` makes it locally closed at `k`. -/
theorem tyLcAt_open {k : Nat} {u : Region} {τ : RTy} (h : TyLcAt (k + 1) τ) :
    TyLcAt k (openTy k u τ) := by
  induction τ generalizing k with
  | int => trivial
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2.1, RegRef.lcAt_open h.2.2⟩
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    exact ⟨ih₁ h.1, synEffLcAt_open h.2.1, ih₂ h.2.2.1, RegRef.lcAt_open h.2.2.2⟩
  | forallR ε τ ih =>
    exact ⟨synEffLcAt_open h.1, ih h.2⟩

/-- Closing a type locally closed at `k` makes it locally closed at `k + 1`. -/
theorem tyLcAt_close {k : Nat} {x : Region} {τ : RTy} (h : TyLcAt k τ) :
    TyLcAt (k + 1) (closeTy k x τ) := by
  induction τ generalizing k with
  | int => trivial
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2.1, RegRef.lcAt_close h.2.2⟩
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    exact ⟨ih₁ h.1, synEffLcAt_close h.2.1, ih₂ h.2.2.1, RegRef.lcAt_close h.2.2.2⟩
  | forallR ε τ ih =>
    exact ⟨synEffLcAt_close h.1, ih h.2⟩

/-- Substituting a free region preserves `TyLcAt`. -/
theorem tyLcAt_subst {k : Nat} {x u : Region} {τ : RTy} (h : TyLcAt k τ) :
    TyLcAt k (substTy x u τ) := by
  induction τ generalizing k with
  | int => trivial
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2.1, RegRef.lcAt_subst h.2.2⟩
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    exact ⟨ih₁ h.1, synEffLcAt_subst h.2.1, ih₂ h.2.2.1, RegRef.lcAt_subst h.2.2.2⟩
  | forallR ε τ ih =>
    exact ⟨synEffLcAt_subst h.1, ih h.2⟩

/-- Unconditional commutation of `substTy` and `openTy`. -/
theorem substTy_openTy (x u : Region) (k : Nat) (y : Region) (τ : RTy) :
    substTy x u (openTy k y τ) = openTy k (substRegion x u y) (substTy x u τ) := by
  induction τ generalizing k with
  | int => rfl
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    simp [substTy, openTy, ih₁, ih₂, RegRef.subst_open]
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    simp [substTy, openTy, ih₁, ih₂, substSynEff_openSynEff, RegRef.subst_open]
  | forallR ε τ ih =>
    simp [substTy, openTy, substSynEff_openSynEff, ih]

/-- Substituting a region absent from `freeRegsTy τ` leaves `τ` unchanged. -/
theorem substTy_fresh {x u : Region} {τ : RTy} (hx : x ∉ freeRegsTy τ) :
    substTy x u τ = τ := by
  induction τ with
  | int => rfl
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    simp only [freeRegsTy, Finset.mem_union, not_or] at hx
    simp [substTy, ih₁ hx.1.1, ih₂ hx.1.2, RegRef.subst_fresh hx.2]
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    simp only [freeRegsTy, Finset.mem_union, not_or] at hx
    simp [substTy, ih₁ hx.1.1.1, substSynEff_fresh hx.1.1.2, ih₂ hx.1.2, RegRef.subst_fresh hx.2]
  | forallR ε τ ih =>
    simp only [freeRegsTy, Finset.mem_union, not_or] at hx
    simp [substTy, substSynEff_fresh hx.1, ih hx.2]

/-- Substituting a region absent from `freeRegsEnv Γ` leaves `Γ` unchanged. -/
theorem substEnv_fresh {x u : Region} {Γ : RCtx} (hx : x ∉ freeRegsEnv Γ) :
    substEnv x u Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons τ Γ ih =>
    simp only [freeRegsEnv, Finset.mem_union, not_or] at hx
    change substTy x u τ :: substEnv x u Γ = τ :: Γ
    rw [substTy_fresh hx.1, ih hx.2]

/-- Opening `openTy k u τ` by substituting a fresh region `x ∉ freeRegsTy τ`. -/
theorem substTy_openTy_intro {x u : Region} {k : Nat} {τ : RTy} (hx : x ∉ freeRegsTy τ) :
    openTy k u τ = substTy x u (openTy k x τ) := by
  rw [substTy_openTy, substTy_fresh hx]
  simp [substRegion]

/-- Opening after closing recovers a locally closed `RTy`. -/
theorem openTy_closeTy {k : Nat} {x : Region} {τ : RTy} (h : TyLcAt k τ) :
    openTy k x (closeTy k x τ) = τ := by
  induction τ generalizing k with
  | int => rfl
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    simp [openTy, closeTy, ih₁ h.1, ih₂ h.2.1, RegRef.open_close h.2.2]
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    simp [openTy, closeTy, ih₁ h.1, openSynEff_closeSynEff h.2.1,
      ih₂ h.2.2.1, RegRef.open_close h.2.2.2]
  | forallR ε τ ih =>
    simp [openTy, closeTy, openSynEff_closeSynEff h.1, ih h.2]

/-- Free regions of `substTy x u τ` equal `substEff x u (freeRegsTy τ)`. -/
theorem freeRegsTy_substTy (x u : Region) (τ : RTy) :
    freeRegsTy (substTy x u τ) = substEff x u (freeRegsTy τ) := by
  induction τ with
  | int => simp [freeRegsTy, substTy]
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    cases r with
    | fvar ρ =>
      simp [freeRegsTy, substTy, RegRef.subst, RegRef.freeRegs, ih₁, ih₂]
    | bvar j =>
      simp [freeRegsTy, substTy, RegRef.subst, RegRef.freeRegs, ih₁, ih₂]
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    cases r with
    | fvar ρ =>
      simp [freeRegsTy, substTy, RegRef.subst, RegRef.freeRegs, ih₁, ih₂,
        substEff_freeRegsSynEff]
    | bvar j =>
      simp [freeRegsTy, substTy, RegRef.subst, RegRef.freeRegs, ih₁, ih₂,
        substEff_freeRegsSynEff]
  | forallR ε τ ih =>
    simp [freeRegsTy, substTy, ih, substEff_freeRegsSynEff]

/-- Free regions of `substEnv x u Γ` equal `substEff x u (freeRegsEnv Γ)`. -/
theorem freeRegsEnv_substEnv (x u : Region) (Γ : RCtx) :
    freeRegsEnv (substEnv x u Γ) = substEff x u (freeRegsEnv Γ) := by
  induction Γ with
  | nil => simp [freeRegsEnv, substEnv]
  | cons τ Γ ih =>
    change freeRegsTy (substTy x u τ) ∪ freeRegsEnv (substEnv x u Γ) =
      substEff x u (freeRegsTy τ ∪ freeRegsEnv Γ)
    rw [freeRegsTy_substTy, ih, substEff_union]

/-- Free regions of `openTy k u τ` are contained in `insert u (freeRegsTy τ)`. -/
theorem freeRegsTy_openTy_subset (k : Nat) (u : Region) (τ : RTy) :
    freeRegsTy (openTy k u τ) ⊆ insert u (freeRegsTy τ) := by
  induction τ generalizing k with
  | int => simp [freeRegsTy, openTy]
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    intro ρ hρ
    simp only [openTy, freeRegsTy, Finset.mem_union] at hρ
    rcases hρ with ((h | h) | h)
    · have := ih₁ k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsTy, h'])
    · have := ih₂ k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsTy, h'])
    · cases r with
      | fvar ρ' =>
        simp only [RegRef.open, RegRef.freeRegs, Finset.mem_singleton] at h
        subst h
        exact Finset.mem_insert_of_mem (by simp [freeRegsTy, RegRef.freeRegs])
      | bvar j =>
        by_cases hjk : j = k
        · simp only [RegRef.open, hjk, ↓reduceIte, RegRef.freeRegs, Finset.mem_singleton] at h
          subst h
          exact Finset.mem_insert_self _ _
        · simp [RegRef.open, hjk, RegRef.freeRegs] at h
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    intro ρ hρ
    simp only [openTy, freeRegsTy, Finset.mem_union] at hρ
    rcases hρ with (((h | h) | h) | h)
    · have := ih₁ k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsTy, h'])
    · have := freeRegsSynEff_open_subset k u ε h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsTy, h'])
    · have := ih₂ k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsTy, h'])
    · cases r with
      | fvar ρ' =>
        simp only [RegRef.open, RegRef.freeRegs, Finset.mem_singleton] at h
        subst h
        exact Finset.mem_insert_of_mem (by simp [freeRegsTy, RegRef.freeRegs])
      | bvar j =>
        by_cases hjk : j = k
        · simp only [RegRef.open, hjk, ↓reduceIte, RegRef.freeRegs, Finset.mem_singleton] at h
          subst h
          exact Finset.mem_insert_self _ _
        · simp [RegRef.open, hjk, RegRef.freeRegs] at h
  | forallR ε τ ih =>
    intro ρ hρ
    simp only [openTy, freeRegsTy, Finset.mem_union] at hρ
    rcases hρ with h | h
    · have := freeRegsSynEff_open_subset (k + 1) u ε h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsTy, h'])
    · have := ih (k + 1) h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsTy, h'])

/-- Closing `x` removes `x` from `freeRegsTy`. -/
theorem not_mem_freeRegsTy_closeTy (k : Nat) (x : Region) (τ : RTy) :
    x ∉ freeRegsTy (closeTy k x τ) := by
  induction τ generalizing k with
  | int => simp [closeTy, freeRegsTy]
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    simp only [closeTy, freeRegsTy, Finset.mem_union, not_or]
    refine ⟨⟨ih₁ k, ih₂ k⟩, ?_⟩
    cases r with
    | fvar ρ =>
      by_cases hρ : ρ = x
      · simp [RegRef.close, hρ, RegRef.freeRegs]
      · simp [RegRef.close, hρ, RegRef.freeRegs, Ne.symm hρ]
    | bvar j => simp [RegRef.close, RegRef.freeRegs]
  | arrow τ₁ ε τ₂ r ih₁ ih₂ =>
    simp only [closeTy, freeRegsTy, Finset.mem_union, not_or]
    refine ⟨⟨⟨ih₁ k, not_mem_freeRegsSynEff_close k x ε⟩, ih₂ k⟩, ?_⟩
    cases r with
    | fvar ρ =>
      by_cases hρ : ρ = x
      · simp [RegRef.close, hρ, RegRef.freeRegs]
      · simp [RegRef.close, hρ, RegRef.freeRegs, Ne.symm hρ]
    | bvar j => simp [RegRef.close, RegRef.freeRegs]
  | forallR ε τ ih =>
    simp only [closeTy, freeRegsTy, Finset.mem_union, not_or]
    exact ⟨not_mem_freeRegsSynEff_close (k + 1) x ε, ih (k + 1)⟩

/-- Lookup into a context `Γ` guarantees `freeRegsTy τ ⊆ freeRegsEnv Γ`. -/
theorem freeRegsTy_subset_freeRegsEnv {Γ : RCtx} {x : Nat} {τ : RTy}
    (hx : Γ[x]? = some τ) : freeRegsTy τ ⊆ freeRegsEnv Γ := by
  induction Γ generalizing x with
  | nil => simp at hx
  | cons σ Γ ih =>
    cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact Finset.subset_union_left
    | succ m =>
      simp only [List.getElem?_cons_succ] at hx
      exact Finset.Subset.trans (ih hx) Finset.subset_union_right

/-! ## Section 3: Region-Annotated Expressions (`RExpr`) and Substitution Algebras -/

/-- Expressions of the Tofte–Talpin call-by-value region calculus:
- Source constructs: `intLit`, `var` (de Bruijn term index), `lamAt r body` (closure allocated
  at region `r`), `app`, `pairAt r e₁ e₂` (pair allocated at region `r`), `fst`, `snd`,
  `letregion body` (binds region de Bruijn index `0`), `rabs body` (region abstraction binding
  region de Bruijn index `0`), `rapp e r` (region application).
- Runtime constructs (absent from source programs): `loc ρ a` (heap pointer to slot `a` in
  region `ρ`) and `inRegion ρ e` (active `letregion` stack frame owning live region `ρ`). -/
inductive RExpr where
  | intLit : Int → RExpr
  | var : Nat → RExpr
  | lamAt : RegRef → RExpr → RExpr
  | app : RExpr → RExpr → RExpr
  | pairAt : RegRef → RExpr → RExpr → RExpr
  | fst : RExpr → RExpr
  | snd : RExpr → RExpr
  | letregion : RExpr → RExpr
  | rabs : RExpr → RExpr
  | rapp : RExpr → RegRef → RExpr
  | loc : Region → Nat → RExpr
  | inRegion : Region → RExpr → RExpr
  deriving DecidableEq

/-- Call-by-value runtime values: integers, heap pointers `loc ρ a`, and region abstractions
`rabs body`. Note that `lamAt` and `pairAt` are NOT values: they allocate into their target
region on evaluation. -/
def isValBool : RExpr → Bool
  | .intLit _ => true
  | .loc _ _ => true
  | .rabs _ => true
  | _ => false

/-- Prop-level value predicate matching `isValBool`. -/
def IsVal (e : RExpr) : Prop := isValBool e = true

/-- Decidability of `IsVal`. -/
instance (e : RExpr) : Decidable (IsVal e) :=
  inferInstanceAs (Decidable (isValBool e = true))

/-- Absence of any runtime `inRegion` frames anywhere inside `e` (holds for all source programs
and all values stored in the heap). -/
def NoInRegion : RExpr → Prop
  | .intLit _ => True
  | .var _ => True
  | .lamAt _ e => NoInRegion e
  | .app e₁ e₂ => NoInRegion e₁ ∧ NoInRegion e₂
  | .pairAt _ e₁ e₂ => NoInRegion e₁ ∧ NoInRegion e₂
  | .fst e => NoInRegion e
  | .snd e => NoInRegion e
  | .letregion e => NoInRegion e
  | .rabs e => NoInRegion e
  | .rapp e _ => NoInRegion e
  | .loc _ _ => True
  | .inRegion _ _ => False

/-- Absence of suspended `inRegion` frames inside un-evaluated binders (`lamAt`, `letregion`,
`rabs`), permitting active `inRegion` frames only along the live evaluation spine. -/
def NoSuspendedInRegion : RExpr → Prop
  | .intLit _ => True
  | .var _ => True
  | .lamAt _ e => NoInRegion e
  | .app e₁ e₂ => NoSuspendedInRegion e₁ ∧ NoSuspendedInRegion e₂
  | .pairAt _ e₁ e₂ => NoSuspendedInRegion e₁ ∧ NoSuspendedInRegion e₂
  | .fst e => NoSuspendedInRegion e
  | .snd e => NoSuspendedInRegion e
  | .letregion e => NoInRegion e
  | .rabs e => NoInRegion e
  | .rapp e _ => NoSuspendedInRegion e
  | .loc _ _ => True
  | .inRegion _ e => NoSuspendedInRegion e

/-- Every `NoInRegion` expression automatically satisfies `NoSuspendedInRegion`. -/
theorem noInRegion_implies_noSuspended {e : RExpr} (h : NoInRegion e) :
    NoSuspendedInRegion e := by
  induction e with
  | intLit _ | var _ | loc _ _ => trivial
  | lamAt _ _ _ => exact h
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | pairAt _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | fst _ ih | snd _ ih | rapp _ _ ih => exact ih h
  | letregion _ _ | rabs _ _ => exact h
  | inRegion _ _ _ => exact False.elim h

/-- Every value satisfying `NoSuspendedInRegion` satisfies `NoInRegion`. -/
theorem isVal_noSuspended_implies_noInRegion {v : RExpr} (hv : IsVal v)
    (hs : NoSuspendedInRegion v) : NoInRegion v := by
  cases v with
  | intLit _ | loc _ _ => trivial
  | rabs _ => exact hs
  | _ => simp [IsVal, isValBool] at hv

/-- Ordered list of active `inRegion` frame region IDs along the evaluation spine of `e`. -/
def activeRegions : RExpr → List Region
  | .app e₁ e₂ => activeRegions e₁ ++ activeRegions e₂
  | .pairAt _ e₁ e₂ => activeRegions e₁ ++ activeRegions e₂
  | .fst e => activeRegions e
  | .snd e => activeRegions e
  | .rapp e _ => activeRegions e
  | .inRegion ρ e => ρ :: activeRegions e
  | _ => []

/-- Every `NoInRegion` expression has empty `activeRegions`. -/
theorem activeRegions_of_noInRegion {e : RExpr} (h : NoInRegion e) : activeRegions e = [] := by
  induction e with
  | intLit _ | var _ | lamAt _ _ | letregion _ | rabs _ | loc _ _ => rfl
  | app _ _ ih₁ ih₂ => simp [activeRegions, ih₁ h.1, ih₂ h.2]
  | pairAt _ _ _ ih₁ ih₂ => simp [activeRegions, ih₁ h.1, ih₂ h.2]
  | fst _ ih | snd _ ih | rapp _ _ ih => exact ih h
  | inRegion _ _ _ => exact False.elim h

/-- Every runtime value has empty `activeRegions`. -/
theorem activeRegions_of_isVal {v : RExpr} (hv : IsVal v) : activeRegions v = [] := by
  cases v with
  | intLit _ | loc _ _ | rabs _ => rfl
  | _ => simp [IsVal, isValBool] at hv

/-- Free region identifiers occurring anywhere in an expression `e : RExpr`. -/
def freeRegsExpr : RExpr → Eff
  | .intLit _ => ∅
  | .var _ => ∅
  | .lamAt r e => r.freeRegs ∪ freeRegsExpr e
  | .app e₁ e₂ => freeRegsExpr e₁ ∪ freeRegsExpr e₂
  | .pairAt r e₁ e₂ => r.freeRegs ∪ freeRegsExpr e₁ ∪ freeRegsExpr e₂
  | .fst e => freeRegsExpr e
  | .snd e => freeRegsExpr e
  | .letregion e => freeRegsExpr e
  | .rabs e => freeRegsExpr e
  | .rapp e r => freeRegsExpr e ∪ r.freeRegs
  | .loc ρ _ => {ρ}
  | .inRegion ρ e => insert ρ (freeRegsExpr e)

/-- Local-closure predicate for `RExpr`: all bound region indices are strictly below `k`. -/
def ExprLcAt (k : Nat) : RExpr → Prop
  | .intLit _ => True
  | .var _ => True
  | .lamAt r e => r.lcAt k ∧ ExprLcAt k e
  | .app e₁ e₂ => ExprLcAt k e₁ ∧ ExprLcAt k e₂
  | .pairAt r e₁ e₂ => r.lcAt k ∧ ExprLcAt k e₁ ∧ ExprLcAt k e₂
  | .fst e => ExprLcAt k e
  | .snd e => ExprLcAt k e
  | .letregion e => ExprLcAt (k + 1) e
  | .rabs e => ExprLcAt (k + 1) e
  | .rapp e r => ExprLcAt k e ∧ r.lcAt k
  | .loc _ _ => True
  | .inRegion _ e => ExprLcAt k e

/-- Open bound region index `k` with concrete region `u` in an expression `RExpr`. -/
def openRegExpr (k : Nat) (u : Region) : RExpr → RExpr
  | .intLit n => .intLit n
  | .var x => .var x
  | .lamAt r e => .lamAt (r.open k u) (openRegExpr k u e)
  | .app e₁ e₂ => .app (openRegExpr k u e₁) (openRegExpr k u e₂)
  | .pairAt r e₁ e₂ => .pairAt (r.open k u) (openRegExpr k u e₁) (openRegExpr k u e₂)
  | .fst e => .fst (openRegExpr k u e)
  | .snd e => .snd (openRegExpr k u e)
  | .letregion e => .letregion (openRegExpr (k + 1) u e)
  | .rabs e => .rabs (openRegExpr (k + 1) u e)
  | .rapp e r => .rapp (openRegExpr k u e) (r.open k u)
  | .loc ρ a => .loc ρ a
  | .inRegion ρ e => .inRegion ρ (openRegExpr k u e)

/-- Close free region `x` into bound region index `k` in an expression `RExpr`. -/
def closeRegExpr (k : Nat) (x : Region) : RExpr → RExpr
  | .intLit n => .intLit n
  | .var i => .var i
  | .lamAt r e => .lamAt (r.close k x) (closeRegExpr k x e)
  | .app e₁ e₂ => .app (closeRegExpr k x e₁) (closeRegExpr k x e₂)
  | .pairAt r e₁ e₂ => .pairAt (r.close k x) (closeRegExpr k x e₁) (closeRegExpr k x e₂)
  | .fst e => .fst (closeRegExpr k x e)
  | .snd e => .snd (closeRegExpr k x e)
  | .letregion e => .letregion (closeRegExpr (k + 1) x e)
  | .rabs e => .rabs (closeRegExpr (k + 1) x e)
  | .rapp e r => .rapp (closeRegExpr k x e) (r.close k x)
  | .loc ρ a => .loc ρ a
  | .inRegion ρ e => .inRegion ρ (closeRegExpr k x e)

/-- Substitute free region `x ↦ u` throughout an expression `RExpr`. -/
def substRegExpr (x u : Region) : RExpr → RExpr
  | .intLit n => .intLit n
  | .var i => .var i
  | .lamAt r e => .lamAt (r.subst x u) (substRegExpr x u e)
  | .app e₁ e₂ => .app (substRegExpr x u e₁) (substRegExpr x u e₂)
  | .pairAt r e₁ e₂ => .pairAt (r.subst x u) (substRegExpr x u e₁) (substRegExpr x u e₂)
  | .fst e => .fst (substRegExpr x u e)
  | .snd e => .snd (substRegExpr x u e)
  | .letregion e => .letregion (substRegExpr x u e)
  | .rabs e => .rabs (substRegExpr x u e)
  | .rapp e r => .rapp (substRegExpr x u e) (r.subst x u)
  | .loc ρ a => .loc (substRegion x u ρ) a
  | .inRegion ρ e => .inRegion (substRegion x u ρ) (substRegExpr x u e)

/-- Named surface constructor `letregion ρ in e` closing `ρ` into region de Bruijn index `0`. -/
def letregionNamed (ρ : Region) (e : RExpr) : RExpr :=
  .letregion (closeRegExpr 0 ρ e)

/-- Named surface constructor `rabs ρ. e` closing `ρ` into region de Bruijn index `0`. -/
def rabsNamed (ρ : Region) (e : RExpr) : RExpr :=
  .rabs (closeRegExpr 0 ρ e)

/-- `NoInRegion` is preserved by `openRegExpr`. -/
theorem noInRegion_openRegExpr {k : Nat} {u : Region} {e : RExpr} (h : NoInRegion e) :
    NoInRegion (openRegExpr k u e) := by
  induction e generalizing k with
  | intLit _ | var _ | loc _ _ => trivial
  | lamAt _ _ ih | fst _ ih | snd _ ih | rapp _ _ ih => exact ih h
  | app _ _ ih₁ ih₂ | pairAt _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | letregion _ ih | rabs _ ih => exact ih h
  | inRegion _ _ _ => exact False.elim h

/-- `NoInRegion` is preserved by `closeRegExpr`. -/
theorem noInRegion_closeRegExpr {k : Nat} {x : Region} {e : RExpr} (h : NoInRegion e) :
    NoInRegion (closeRegExpr k x e) := by
  induction e generalizing k with
  | intLit _ | var _ | loc _ _ => trivial
  | lamAt _ _ ih | fst _ ih | snd _ ih | rapp _ _ ih => exact ih h
  | app _ _ ih₁ ih₂ | pairAt _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | letregion _ ih | rabs _ ih => exact ih h
  | inRegion _ _ _ => exact False.elim h

/-- `NoInRegion` is preserved by `substRegExpr`. -/
theorem noInRegion_substRegExpr {x u : Region} {e : RExpr} (h : NoInRegion e) :
    NoInRegion (substRegExpr x u e) := by
  induction e with
  | intLit _ | var _ | loc _ _ => trivial
  | lamAt _ _ ih | fst _ ih | snd _ ih | rapp _ _ ih | letregion _ ih | rabs _ ih => exact ih h
  | app _ _ ih₁ ih₂ | pairAt _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | inRegion _ _ _ => exact False.elim h

/-- `ExprLcAt` is monotone in binder depth `k`. -/
theorem exprLcAt_mono {k₁ k₂ : Nat} {e : RExpr} (hk : k₁ ≤ k₂) (h : ExprLcAt k₁ e) :
    ExprLcAt k₂ e := by
  induction e generalizing k₁ k₂ with
  | intLit _ | var _ | loc _ _ => trivial
  | lamAt _ _ ih => exact ⟨RegRef.lcAt_mono hk h.1, ih hk h.2⟩
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ hk h.1, ih₂ hk h.2⟩
  | pairAt _ _ _ ih₁ ih₂ => exact ⟨RegRef.lcAt_mono hk h.1, ih₁ hk h.2.1, ih₂ hk h.2.2⟩
  | fst _ ih | snd _ ih | inRegion _ _ ih => exact ih hk h
  | letregion _ ih | rabs _ ih => exact ih (Nat.succ_le_succ hk) h
  | rapp _ _ ih => exact ⟨ih hk h.1, RegRef.lcAt_mono hk h.2⟩

/-- Opening an expression locally closed at `k` is a no-op. -/
theorem openRegExpr_lcAt {k : Nat} {u : Region} {e : RExpr} (h : ExprLcAt k e) :
    openRegExpr k u e = e := by
  induction e generalizing k with
  | intLit _ | var _ | loc _ _ => rfl
  | lamAt _ _ ih => simp [openRegExpr, RegRef.open_lcAt h.1, ih h.2]
  | app _ _ ih₁ ih₂ => simp [openRegExpr, ih₁ h.1, ih₂ h.2]
  | pairAt _ _ _ ih₁ ih₂ => simp [openRegExpr, RegRef.open_lcAt h.1, ih₁ h.2.1, ih₂ h.2.2]
  | fst _ ih | snd _ ih | inRegion _ _ ih => simp [openRegExpr, ih h]
  | letregion _ ih | rabs _ ih => simp [openRegExpr, ih h]
  | rapp _ _ ih => simp [openRegExpr, ih h.1, RegRef.open_lcAt h.2]

/-- Unconditional commutation of `substRegExpr` and `openRegExpr`. -/
theorem substRegExpr_openRegExpr (x u : Region) (k : Nat) (y : Region) (e : RExpr) :
    substRegExpr x u (openRegExpr k y e) =
      openRegExpr k (substRegion x u y) (substRegExpr x u e) := by
  induction e generalizing k with
  | intLit _ | var _ | loc _ _ => rfl
  | lamAt _ _ ih => simp [substRegExpr, openRegExpr, RegRef.subst_open, ih]
  | app _ _ ih₁ ih₂ => simp [substRegExpr, openRegExpr, ih₁, ih₂]
  | pairAt _ _ _ ih₁ ih₂ => simp [substRegExpr, openRegExpr, RegRef.subst_open, ih₁, ih₂]
  | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih | inRegion _ _ ih =>
    simp [substRegExpr, openRegExpr, ih]
  | rapp _ _ ih => simp [substRegExpr, openRegExpr, RegRef.subst_open, ih]

/-- Substituting a region absent from `freeRegsExpr e` leaves `e` unchanged. -/
theorem substRegExpr_fresh {x u : Region} {e : RExpr} (hx : x ∉ freeRegsExpr e) :
    substRegExpr x u e = e := by
  induction e with
  | intLit _ | var _ => rfl
  | lamAt r _ ih =>
    simp only [freeRegsExpr, Finset.mem_union, not_or] at hx
    simp [substRegExpr, RegRef.subst_fresh hx.1, ih hx.2]
  | app _ _ ih₁ ih₂ =>
    simp only [freeRegsExpr, Finset.mem_union, not_or] at hx
    simp [substRegExpr, ih₁ hx.1, ih₂ hx.2]
  | pairAt r _ _ ih₁ ih₂ =>
    simp only [freeRegsExpr, Finset.mem_union, not_or] at hx
    simp [substRegExpr, RegRef.subst_fresh hx.1.1, ih₁ hx.1.2, ih₂ hx.2]
  | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih =>
    simp [substRegExpr, ih hx]
  | rapp _ r ih =>
    simp only [freeRegsExpr, Finset.mem_union, not_or] at hx
    simp [substRegExpr, ih hx.1, RegRef.subst_fresh hx.2]
  | loc ρ a =>
    simp only [freeRegsExpr, Finset.mem_singleton] at hx
    have hne : ρ ≠ x := fun h => hx h.symm
    simp [substRegExpr, substRegion, hne]
  | inRegion ρ _ ih =>
    simp only [freeRegsExpr, Finset.mem_insert, not_or] at hx
    have hne : ρ ≠ x := fun h => hx.1 h.symm
    simp [substRegExpr, substRegion, hne, ih hx.2]

/-- Opening `openRegExpr k u e` by substituting a fresh region `x ∉ freeRegsExpr e`. -/
theorem substRegExpr_openRegExpr_intro {x u : Region} {k : Nat} {e : RExpr}
    (hx : x ∉ freeRegsExpr e) :
    openRegExpr k u e = substRegExpr x u (openRegExpr k x e) := by
  rw [substRegExpr_openRegExpr, substRegExpr_fresh hx]
  simp [substRegion]

/-- Opening after closing recovers a locally closed `NoInRegion` expression. -/
theorem openRegExpr_closeRegExpr {k : Nat} {x : Region} {e : RExpr}
    (hlc : ExprLcAt k e) :
    openRegExpr k x (closeRegExpr k x e) = e := by
  induction e generalizing k with
  | intLit _ | var _ | loc _ _ => rfl
  | lamAt _ _ ih => simp [openRegExpr, closeRegExpr, RegRef.open_close hlc.1, ih hlc.2]
  | app _ _ ih₁ ih₂ => simp [openRegExpr, closeRegExpr, ih₁ hlc.1, ih₂ hlc.2]
  | pairAt _ _ _ ih₁ ih₂ =>
    simp [openRegExpr, closeRegExpr, RegRef.open_close hlc.1, ih₁ hlc.2.1, ih₂ hlc.2.2]
  | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih | inRegion _ _ ih =>
    simp [openRegExpr, closeRegExpr, ih hlc]
  | rapp _ _ ih => simp [openRegExpr, closeRegExpr, ih hlc.1, RegRef.open_close hlc.2]

/-- Free regions of `openRegExpr k u e` are contained in `insert u (freeRegsExpr e)`. -/
theorem freeRegsExpr_openRegExpr_subset (k : Nat) (u : Region) (e : RExpr) :
    freeRegsExpr (openRegExpr k u e) ⊆ insert u (freeRegsExpr e) := by
  induction e generalizing k with
  | intLit _ | var _ => simp [openRegExpr, freeRegsExpr]
  | loc ρ _ =>
    intro r hr
    exact Finset.mem_insert_of_mem hr
  | lamAt r _ ih =>
    intro ρ hρ
    simp only [openRegExpr, freeRegsExpr, Finset.mem_union] at hρ
    rcases hρ with h | h
    · cases r with
      | fvar ρ' =>
        simp only [RegRef.open, RegRef.freeRegs, Finset.mem_singleton] at h
        subst h
        exact Finset.mem_insert_of_mem (by simp [freeRegsExpr, RegRef.freeRegs])
      | bvar j =>
        by_cases hjk : j = k
        · simp only [RegRef.open, hjk, ↓reduceIte, RegRef.freeRegs, Finset.mem_singleton] at h
          subst h
          exact Finset.mem_insert_self _ _
        · simp [RegRef.open, hjk, RegRef.freeRegs] at h
    · have := ih k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsExpr, h'])
  | app _ _ ih₁ ih₂ =>
    intro ρ hρ
    simp only [openRegExpr, freeRegsExpr, Finset.mem_union] at hρ
    rcases hρ with h | h
    · have := ih₁ k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsExpr, h'])
    · have := ih₂ k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsExpr, h'])
  | pairAt r _ _ ih₁ ih₂ =>
    intro ρ hρ
    simp only [openRegExpr, freeRegsExpr, Finset.mem_union] at hρ
    rcases hρ with ((h | h) | h)
    · cases r with
      | fvar ρ' =>
        simp only [RegRef.open, RegRef.freeRegs, Finset.mem_singleton] at h
        subst h
        exact Finset.mem_insert_of_mem (by simp [freeRegsExpr, RegRef.freeRegs])
      | bvar j =>
        by_cases hjk : j = k
        · simp only [RegRef.open, hjk, ↓reduceIte, RegRef.freeRegs, Finset.mem_singleton] at h
          subst h
          exact Finset.mem_insert_self _ _
        · simp [RegRef.open, hjk, RegRef.freeRegs] at h
    · have := ih₁ k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsExpr, h'])
    · have := ih₂ k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsExpr, h'])
  | fst _ ih | snd _ ih => exact ih k
  | letregion _ ih | rabs _ ih => exact ih (k + 1)
  | rapp _ r ih =>
    intro ρ hρ
    simp only [openRegExpr, freeRegsExpr, Finset.mem_union] at hρ
    rcases hρ with h | h
    · have := ih k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsExpr, h'])
    · cases r with
      | fvar ρ' =>
        simp only [RegRef.open, RegRef.freeRegs, Finset.mem_singleton] at h
        subst h
        exact Finset.mem_insert_of_mem (by simp [freeRegsExpr, RegRef.freeRegs])
      | bvar j =>
        by_cases hjk : j = k
        · simp only [RegRef.open, hjk, ↓reduceIte, RegRef.freeRegs, Finset.mem_singleton] at h
          subst h
          exact Finset.mem_insert_self _ _
        · simp [RegRef.open, hjk, RegRef.freeRegs] at h
  | inRegion ρ' _ ih =>
    intro ρ hρ
    simp only [openRegExpr, freeRegsExpr, Finset.mem_insert] at hρ
    rcases hρ with rfl | h
    · exact Finset.mem_insert_of_mem (by simp [freeRegsExpr])
    · have := ih k h
      simp only [Finset.mem_insert] at this ⊢
      exact this.imp id (fun h' => by simp [freeRegsExpr, h'])

/-- Predicate asserting that no runtime pointer `.loc x _` or active frame `.inRegion x _`
occurs inside `e`. -/
def NoLocOf (x : Region) : RExpr → Prop
  | .intLit _ => True
  | .var _ => True
  | .lamAt _ e => NoLocOf x e
  | .app e₁ e₂ => NoLocOf x e₁ ∧ NoLocOf x e₂
  | .pairAt _ e₁ e₂ => NoLocOf x e₁ ∧ NoLocOf x e₂
  | .fst e => NoLocOf x e
  | .snd e => NoLocOf x e
  | .letregion e => NoLocOf x e
  | .rabs e => NoLocOf x e
  | .rapp e _ => NoLocOf x e
  | .loc ρ _ => ρ ≠ x
  | .inRegion ρ e => ρ ≠ x ∧ NoLocOf x e

/-- Closing `x` in an expression with `NoLocOf x e` removes `x` from `freeRegsExpr`. -/
theorem not_mem_freeRegsExpr_close {k : Nat} {x : Region} {e : RExpr} (hnl : NoLocOf x e) :
    x ∉ freeRegsExpr (closeRegExpr k x e) := by
  induction e generalizing k with
  | intLit _ | var _ => simp [closeRegExpr, freeRegsExpr]
  | lamAt r _ ih =>
    simp only [closeRegExpr, freeRegsExpr, Finset.mem_union, not_or]
    refine ⟨?_, ih hnl⟩
    cases r with
    | fvar ρ =>
      by_cases hρ : ρ = x
      · simp [RegRef.close, hρ, RegRef.freeRegs]
      · simp [RegRef.close, hρ, RegRef.freeRegs, Ne.symm hρ]
    | bvar _ => simp [RegRef.close, RegRef.freeRegs]
  | app _ _ ih₁ ih₂ =>
    simp only [closeRegExpr, freeRegsExpr, Finset.mem_union, not_or]
    exact ⟨ih₁ hnl.1, ih₂ hnl.2⟩
  | pairAt r _ _ ih₁ ih₂ =>
    simp only [closeRegExpr, freeRegsExpr, Finset.mem_union, not_or]
    refine ⟨⟨?_, ih₁ hnl.1⟩, ih₂ hnl.2⟩
    cases r with
    | fvar ρ =>
      by_cases hρ : ρ = x
      · simp [RegRef.close, hρ, RegRef.freeRegs]
      · simp [RegRef.close, hρ, RegRef.freeRegs, Ne.symm hρ]
    | bvar _ => simp [RegRef.close, RegRef.freeRegs]
  | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih => exact ih hnl
  | rapp _ r ih =>
    simp only [closeRegExpr, freeRegsExpr, Finset.mem_union, not_or]
    refine ⟨ih hnl, ?_⟩
    cases r with
    | fvar ρ =>
      by_cases hρ : ρ = x
      · simp [RegRef.close, hρ, RegRef.freeRegs]
      · simp [RegRef.close, hρ, RegRef.freeRegs, Ne.symm hρ]
    | bvar _ => simp [RegRef.close, RegRef.freeRegs]
  | loc ρ _ =>
    simp only [closeRegExpr, freeRegsExpr, Finset.mem_singleton]
    exact Ne.symm hnl
  | inRegion ρ _ ih =>
    simp only [closeRegExpr, freeRegsExpr, Finset.mem_insert, not_or]
    exact ⟨Ne.symm hnl.1, ih hnl.2⟩

/-! ## Section 4: De Bruijn Term-Variable Renaming and Substitution -/

/-- Lift a de Bruijn term-variable renaming under a `lamAt` binder. -/
def liftTermRen (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

/-- Apply a term-variable renaming `ξ` to an expression `RExpr`. -/
def renTerm (ξ : Nat → Nat) : RExpr → RExpr
  | .intLit n => .intLit n
  | .var x => .var (ξ x)
  | .lamAt r e => .lamAt r (renTerm (liftTermRen ξ) e)
  | .app e₁ e₂ => .app (renTerm ξ e₁) (renTerm ξ e₂)
  | .pairAt r e₁ e₂ => .pairAt r (renTerm ξ e₁) (renTerm ξ e₂)
  | .fst e => .fst (renTerm ξ e)
  | .snd e => .snd (renTerm ξ e)
  | .letregion e => .letregion (renTerm ξ e)
  | .rabs e => .rabs (renTerm ξ e)
  | .rapp e r => .rapp (renTerm ξ e) r
  | .loc ρ a => .loc ρ a
  | .inRegion ρ e => .inRegion ρ (renTerm ξ e)

/-- Lift a parallel term-variable substitution under a `lamAt` binder. -/
def liftTermSub (σ : Nat → RExpr) : Nat → RExpr
  | 0 => .var 0
  | n + 1 => renTerm Nat.succ (σ n)

/-- Apply a parallel term-variable substitution `σ` to an expression `RExpr`. -/
def substTerm (σ : Nat → RExpr) : RExpr → RExpr
  | .intLit n => .intLit n
  | .var x => σ x
  | .lamAt r e => .lamAt r (substTerm (liftTermSub σ) e)
  | .app e₁ e₂ => .app (substTerm σ e₁) (substTerm σ e₂)
  | .pairAt r e₁ e₂ => .pairAt r (substTerm σ e₁) (substTerm σ e₂)
  | .fst e => .fst (substTerm σ e)
  | .snd e => .snd (substTerm σ e)
  | .letregion e => .letregion (substTerm σ e)
  | .rabs e => .rabs (substTerm σ e)
  | .rapp e r => .rapp (substTerm σ e) r
  | .loc ρ a => .loc ρ a
  | .inRegion ρ e => .inRegion ρ (substTerm σ e)

/-- Single-variable term substitution replacing de Bruijn index `0` with `v` and decrementing
higher indices. -/
def substTerm0 (v e : RExpr) : RExpr :=
  substTerm (fun x => match x with | 0 => v | n + 1 => .var n) e

/-- Term renaming commutes with `openRegExpr`. -/
theorem renTerm_openRegExpr (ξ : Nat → Nat) (k : Nat) (u : Region) (e : RExpr) :
    renTerm ξ (openRegExpr k u e) = openRegExpr k u (renTerm ξ e) := by
  induction e generalizing ξ k with
  | intLit _ | var _ | loc _ _ => rfl
  | lamAt _ _ ih => simp [renTerm, openRegExpr, ih]
  | app _ _ ih₁ ih₂ => simp [renTerm, openRegExpr, ih₁, ih₂]
  | pairAt _ _ _ ih₁ ih₂ => simp [renTerm, openRegExpr, ih₁, ih₂]
  | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih | rapp _ _ ih | inRegion _ _ ih =>
    simp [renTerm, openRegExpr, ih]

/-- Term renaming preserves `ExprLcAt`. -/
theorem exprLcAt_renTerm {k : Nat} {ξ : Nat → Nat} {e : RExpr} (h : ExprLcAt k e) :
    ExprLcAt k (renTerm ξ e) := by
  induction e generalizing ξ k with
  | intLit _ | var _ | loc _ _ => trivial
  | lamAt _ _ ih => exact ⟨h.1, ih h.2⟩
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | pairAt _ _ _ ih₁ ih₂ => exact ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih | inRegion _ _ ih => exact ih h
  | rapp _ _ ih => exact ⟨ih h.1, h.2⟩

/-- Term renaming preserves `NoInRegion`. -/
theorem noInRegion_renTerm {ξ : Nat → Nat} {e : RExpr} (h : NoInRegion e) :
    NoInRegion (renTerm ξ e) := by
  induction e generalizing ξ with
  | intLit _ | var _ | loc _ _ => trivial
  | lamAt _ _ ih | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih | rapp _ _ ih => exact ih h
  | app _ _ ih₁ ih₂ | pairAt _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | inRegion _ _ _ => exact False.elim h

/-- Term renaming preserves `freeRegsExpr` identically. -/
theorem freeRegsExpr_renTerm (ξ : Nat → Nat) (e : RExpr) :
    freeRegsExpr (renTerm ξ e) = freeRegsExpr e := by
  induction e generalizing ξ with
  | intLit _ | var _ | loc _ _ => rfl
  | lamAt _ _ ih | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih | rapp _ _ ih
    | inRegion _ _ ih => simp [renTerm, freeRegsExpr, ih]
  | app _ _ ih₁ ih₂ | pairAt _ _ _ ih₁ ih₂ => simp [renTerm, freeRegsExpr, ih₁, ih₂]

/-- Term substitution commutes with `openRegExpr` whenever every substituted expression is
region-locally-closed at depth `0`. -/
theorem substTerm_openRegExpr {σ : Nat → RExpr} {k : Nat} {u : Region}
    (hσ : ∀ x, ExprLcAt 0 (σ x)) (e : RExpr) :
    substTerm σ (openRegExpr k u e) = openRegExpr k u (substTerm σ e) := by
  induction e generalizing σ k with
  | intLit _ | loc _ _ => rfl
  | var x =>
    exact (openRegExpr_lcAt (exprLcAt_mono (Nat.zero_le k) (hσ x))).symm
  | lamAt _ _ ih =>
    simp only [substTerm, openRegExpr, RExpr.lamAt.injEq, true_and]
    apply ih
    intro x
    cases x with
    | zero => trivial
    | succ n => exact exprLcAt_renTerm (hσ n)
  | app _ _ ih₁ ih₂ => simp [substTerm, openRegExpr, ih₁ hσ, ih₂ hσ]
  | pairAt _ _ _ ih₁ ih₂ => simp [substTerm, openRegExpr, ih₁ hσ, ih₂ hσ]
  | fst _ ih | snd _ ih | rapp _ _ ih | inRegion _ _ ih =>
    simp [substTerm, openRegExpr, ih hσ]
  | letregion _ ih | rabs _ ih =>
    simp [substTerm, openRegExpr, ih hσ]

/-- Term substitution preserves `NoInRegion` when every substituted expression has `NoInRegion`. -/
theorem noInRegion_substTerm {σ : Nat → RExpr} {e : RExpr}
    (hσ : ∀ x, NoInRegion (σ x)) (he : NoInRegion e) :
    NoInRegion (substTerm σ e) := by
  induction e generalizing σ with
  | intLit _ | loc _ _ => trivial
  | var x => exact hσ x
  | lamAt _ _ ih =>
    apply ih _ he
    intro x
    cases x with
    | zero => trivial
    | succ n => exact noInRegion_renTerm (hσ n)
  | app _ _ ih₁ ih₂ | pairAt _ _ _ ih₁ ih₂ => exact ⟨ih₁ hσ he.1, ih₂ hσ he.2⟩
  | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih | rapp _ _ ih => exact ih hσ he
  | inRegion _ _ _ => exact False.elim he

/-- Single-variable term substitution preserves `NoInRegion`. -/
theorem noInRegion_substTerm0 {v e : RExpr} (hv : NoInRegion v) (he : NoInRegion e) :
    NoInRegion (substTerm0 v e) := by
  apply noInRegion_substTerm _ he
  intro x
  cases x with
  | zero => exact hv
  | succ _ => trivial

/-- Free regions of `substTerm0 v e` are contained in `freeRegsExpr v ∪ freeRegsExpr e`. -/
theorem freeRegsExpr_substTerm_subset {σ : Nat → RExpr} {B : Eff}
    (hσ : ∀ x, freeRegsExpr (σ x) ⊆ B) (e : RExpr) :
    freeRegsExpr (substTerm σ e) ⊆ B ∪ freeRegsExpr e := by
  induction e generalizing σ with
  | intLit _ => simp [substTerm, freeRegsExpr]
  | var x =>
    exact Finset.Subset.trans (hσ x) Finset.subset_union_left
  | loc _ _ => exact Finset.subset_union_right
  | lamAt r _ ih =>
    intro ρ hρ
    simp only [substTerm, freeRegsExpr, Finset.mem_union] at hρ ⊢
    rcases hρ with h | h
    · exact Or.inr (Or.inl h)
    · have hσ' : ∀ x, freeRegsExpr (liftTermSub σ x) ⊆ B := by
        intro x
        cases x with
        | zero => simp [liftTermSub, freeRegsExpr]
        | succ n =>
          simp only [liftTermSub, freeRegsExpr_renTerm]
          exact hσ n
      have := ih hσ' h
      simp only [Finset.mem_union] at this
      exact this.imp id Or.inr
  | app _ _ ih₁ ih₂ =>
    intro ρ hρ
    simp only [substTerm, freeRegsExpr, Finset.mem_union] at hρ ⊢
    rcases hρ with h | h
    · have := ih₁ hσ h
      simp only [Finset.mem_union] at this
      exact this.imp id Or.inl
    · have := ih₂ hσ h
      simp only [Finset.mem_union] at this
      exact this.imp id Or.inr
  | pairAt r _ _ ih₁ ih₂ =>
    intro ρ hρ
    simp only [substTerm, freeRegsExpr, Finset.mem_union] at hρ ⊢
    rcases hρ with ((h | h) | h)
    · exact Or.inr (Or.inl (Or.inl h))
    · have := ih₁ hσ h
      simp only [Finset.mem_union] at this
      exact this.imp id (fun h' => Or.inl (Or.inr h'))
    · have := ih₂ hσ h
      simp only [Finset.mem_union] at this
      exact this.imp id Or.inr
  | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih => exact ih hσ
  | rapp _ r ih =>
    intro ρ hρ
    simp only [substTerm, freeRegsExpr, Finset.mem_union] at hρ ⊢
    rcases hρ with h | h
    · have := ih hσ h
      simp only [Finset.mem_union] at this
      exact this.imp id Or.inl
    · exact Or.inr (Or.inr h)
  | inRegion ρ₀ _ ih =>
    intro ρ hρ
    simp only [substTerm, freeRegsExpr, Finset.mem_insert, Finset.mem_union] at hρ ⊢
    rcases hρ with rfl | h
    · exact Or.inr (Or.inl rfl)
    · have := ih hσ h
      simp only [Finset.mem_union] at this
      exact this.imp id Or.inr

/-- Free regions of `substTerm0 v e` are bounded by `freeRegsExpr v ∪ freeRegsExpr e`. -/
theorem freeRegsExpr_substTerm0_subset (v e : RExpr) :
    freeRegsExpr (substTerm0 v e) ⊆ freeRegsExpr v ∪ freeRegsExpr e := by
  apply freeRegsExpr_substTerm_subset
  intro x
  cases x with
  | zero => exact Finset.Subset.refl _
  | succ _ => simp [freeRegsExpr]

/-! ## Section 5: Monotonic Store Typings (`HeapObjTy`, `StoreTy`, `StoreTyExt`) -/

/-- Static typing entry for an allocated heap object stored at `(ρ, a)`:
- `pairTy τ₁ τ₂`: a pair of values of types `τ₁` and `τ₂`;
- `closTy τ₁ ε τ₂`: a closure taking `τ₁` and returning `τ₂` with latent effect `ε`. -/
inductive HeapObjTy where
  | pairTy (τ₁ τ₂ : RTy)
  | closTy (τ₁ : RTy) (ε : Eff) (τ₂ : RTy)

/-- Free regions occurring inside a `HeapObjTy`. -/
def freeRegsHeapObjTy : HeapObjTy → Eff
  | .pairTy τ₁ τ₂ => freeRegsTy τ₁ ∪ freeRegsTy τ₂
  | .closTy τ₁ ε τ₂ => freeRegsTy τ₁ ∪ ε ∪ freeRegsTy τ₂

/-- Local closure of a `HeapObjTy`: all component types are locally closed at depth `0`. -/
def HeapObjTyLc : HeapObjTy → Prop
  | .pairTy τ₁ τ₂ => TyLcAt 0 τ₁ ∧ TyLcAt 0 τ₂
  | .closTy τ₁ _ τ₂ => TyLcAt 0 τ₁ ∧ TyLcAt 0 τ₂

/-- Monotonic store typing mapping `(ρ, a)` to the static type of the heap object allocated at
offset `a` in region `ρ`. Entries are retained after region deallocation so dormant closures in
outer regions remain well-typed while active effects prevent dereferencing deallocated regions. -/
abbrev StoreTy := Region → Nat → Option HeapObjTy

/-- Empty store typing with no allocated locations. -/
def emptyStoreTy : StoreTy := fun _ _ => none

/-- Monotonic extension order on store typings: every previously allocated typing persists. -/
def StoreTyExt (st₁ st₂ : StoreTy) : Prop :=
  ∀ ρ a hty, st₁ ρ a = some hty → st₂ ρ a = some hty

/-- Update a store typing at a single location `(ρ, a)`. -/
def extendStoreTy (st : StoreTy) (ρ : Region) (a : Nat) (hty : HeapObjTy) : StoreTy :=
  fun ρ' a' => if ρ' = ρ ∧ a' = a then some hty else st ρ' a'

/-- Region `x` does not occur anywhere in `st` (neither as an allocated region key nor inside
any stored `HeapObjTy`). -/
def StFreeOf (st : StoreTy) (x : Region) : Prop :=
  ∀ ρ a hty, st ρ a = some hty → ρ ≠ x ∧ x ∉ freeRegsHeapObjTy hty

/-- Every allocated region key and every free region in `st` is strictly below `n`. -/
def StBoundedBy (n : Region) (st : StoreTy) : Prop :=
  ∀ ρ a hty, st ρ a = some hty → ρ < n ∧ ∀ r ∈ freeRegsHeapObjTy hty, r < n

/-- Reflexivity of `StoreTyExt`. -/
theorem storeTyExt_refl (st : StoreTy) : StoreTyExt st st :=
  fun _ _ _ h => h

/-- Transitivity of `StoreTyExt`. -/
theorem storeTyExt_trans {st₁ st₂ st₃ : StoreTy}
    (h₁ : StoreTyExt st₁ st₂) (h₂ : StoreTyExt st₂ st₃) : StoreTyExt st₁ st₃ :=
  fun ρ a hty h => h₂ ρ a hty (h₁ ρ a hty h)

/-- Extending `st` at an unallocated slot `(ρ, a)` yields a monotonic extension. -/
theorem storeTyExt_extend {st : StoreTy} {ρ : Region} {a : Nat} {hty : HeapObjTy}
    (hnone : st ρ a = none) : StoreTyExt st (extendStoreTy st ρ a hty) := by
  intro ρ' a' hty' h
  unfold extendStoreTy
  by_cases heq : ρ' = ρ ∧ a' = a
  · rcases heq with ⟨rfl, rfl⟩
    rw [hnone] at h
    cases h
  · simp [heq, h]

/-- `emptyStoreTy` is free of every region `x`. -/
theorem stFreeOf_empty (x : Region) : StFreeOf emptyStoreTy x := by
  intro _ _ _ h
  cases h

/-- `emptyStoreTy` is bounded by any `n : Region`. -/
theorem stBoundedBy_empty (n : Region) : StBoundedBy n emptyStoreTy := by
  intro _ _ _ h
  cases h

/-- Any region `x ≥ n` is automatically `StFreeOf st x` whenever `StBoundedBy n st`. -/
theorem stFreeOf_of_stBoundedBy {n x : Region} {st : StoreTy}
    (hb : StBoundedBy n st) (hle : n ≤ x) : StFreeOf st x := by
  intro ρ a hty h
  obtain ⟨hρ, hregs⟩ := hb ρ a hty h
  refine ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le hρ hle), fun hx => ?_⟩
  exact Nat.not_lt_of_ge hle (hregs x hx)

/-! ## Section 6: Tofte–Talpin Type-and-Effect System (`HasEffectType`) -/

/-- The **Tofte–Talpin (1997) Type-and-Effect Judgment** `HasEffectType Γ st e τ ε`, read
`Γ; st ⊢ e : τ ! ε`: under term environment `Γ` and store typing `st`, expression `e` has
region-annotated type `τ` and at most active region-access effect `ε : Eff`.

Key rules:
- `lamAt` / `pairAt`: allocate at region `ρ` with effect `effPut ρ = {ρ}`.
- `app` / `fst` / `snd`: read from region `ρ` with effect `effGet ρ = {ρ}` (plus latent
  effect `ε_f` on closure application).
- `letregion`: discharges local region `ρ` from `insert ρ ε` ONLY under the **non-escape side
  condition** `ρ ∉ freeRegsTy τ ∧ ρ ∉ freeRegsEnv Γ` (quantified cofinitely over fresh `ρ`).
- `rabs` / `rapp`: region polymorphism with latent syntactic effect `ε₀`.
- `inRegion`: runtime stack-frame typing matching `letregion` after fresh allocation.
- `sub`: effect subsumption (`ε₁ ⊆ ε₂`). -/
inductive HasEffectType : RCtx → StoreTy → RExpr → RTy → Eff → Prop where
  | intLit {Γ st n} :
      HasEffectType Γ st (.intLit n) .int ∅
  | var {Γ st x τ} :
      Γ[x]? = some τ →
      TyLcAt 0 τ →
      HasEffectType Γ st (.var x) τ ∅
  | lamAt {Γ st ρ e τ₁ τ₂ ε} :
      TyLcAt 0 τ₁ →
      HasEffectType (τ₁ :: Γ) st e τ₂ ε →
      HasEffectType Γ st (.lamAt (.fvar ρ) e) (.arrow τ₁ (effToSyn ε) τ₂ (.fvar ρ)) (effPut ρ)
  | app {Γ st e₁ e₂ τ₁ τ₂ ρ ε₁ ε₂ ε_f} :
      HasEffectType Γ st e₁ (.arrow τ₁ (effToSyn ε_f) τ₂ (.fvar ρ)) ε₁ →
      HasEffectType Γ st e₂ τ₁ ε₂ →
      HasEffectType Γ st (.app e₁ e₂) τ₂ (ε₁ ∪ ε₂ ∪ effGet ρ ∪ ε_f)
  | pairAt {Γ st ρ e₁ e₂ τ₁ τ₂ ε₁ ε₂} :
      HasEffectType Γ st e₁ τ₁ ε₁ →
      HasEffectType Γ st e₂ τ₂ ε₂ →
      HasEffectType Γ st (.pairAt (.fvar ρ) e₁ e₂) (.pair τ₁ τ₂ (.fvar ρ))
        (ε₁ ∪ ε₂ ∪ effPut ρ)
  | fst {Γ st e τ₁ τ₂ ρ ε} :
      HasEffectType Γ st e (.pair τ₁ τ₂ (.fvar ρ)) ε →
      HasEffectType Γ st (.fst e) τ₁ (ε ∪ effGet ρ)
  | snd {Γ st e τ₁ τ₂ ρ ε} :
      HasEffectType Γ st e (.pair τ₁ τ₂ (.fvar ρ)) ε →
      HasEffectType Γ st (.snd e) τ₂ (ε ∪ effGet ρ)
  | letregion {Γ st e τ ε} (L : Finset Region) :
      TyLcAt 0 τ →
      (∀ ρ, ρ ∉ L → ρ ∉ freeRegsTy τ) →
      (∀ ρ, ρ ∉ L → ρ ∉ freeRegsEnv Γ) →
      (∀ ρ, ρ ∉ L → HasEffectType Γ st (openRegExpr 0 ρ e) τ (insert ρ ε)) →
      HasEffectType Γ st (.letregion e) τ ε
  | rabs {Γ st e τ ε₀} (L : Finset Region) :
      SynEffLcAt 1 ε₀ →
      TyLcAt 1 τ →
      (∀ ρ, ρ ∉ L → ρ ∉ freeRegsEnv Γ) →
      (∀ ρ, ρ ∉ L →
        HasEffectType Γ st (openRegExpr 0 ρ e) (openTy 0 ρ τ)
          (freeRegsSynEff (openSynEff 0 ρ ε₀))) →
      HasEffectType Γ st (.rabs e) (.forallR ε₀ τ) ∅
  | rapp {Γ st e ε₀ τ ε ρ} :
      HasEffectType Γ st e (.forallR ε₀ τ) ε →
      HasEffectType Γ st (.rapp e (.fvar ρ)) (openTy 0 ρ τ)
        (ε ∪ freeRegsSynEff (openSynEff 0 ρ ε₀))
  | locPair {Γ st ρ a τ₁ τ₂} :
      st ρ a = some (.pairTy τ₁ τ₂) →
      TyLcAt 0 τ₁ →
      TyLcAt 0 τ₂ →
      HasEffectType Γ st (.loc ρ a) (.pair τ₁ τ₂ (.fvar ρ)) ∅
  | locClos {Γ st ρ a τ₁ ε₀ τ₂} :
      st ρ a = some (.closTy τ₁ ε₀ τ₂) →
      TyLcAt 0 τ₁ →
      TyLcAt 0 τ₂ →
      HasEffectType Γ st (.loc ρ a) (.arrow τ₁ (effToSyn ε₀) τ₂ (.fvar ρ)) ∅
  | inRegion {Γ st ρ₀ e τ ε} :
      HasEffectType Γ st e τ (insert ρ₀ ε) →
      HasEffectType Γ st (.inRegion ρ₀ e) τ ε
  | sub {Γ st e τ ε₁ ε₂} :
      HasEffectType Γ st e τ ε₁ →
      ε₁ ⊆ ε₂ →
      HasEffectType Γ st e τ ε₂

/-! ## Section 7: Regularity, Weakening, and Substitution Metatheory -/

/-- Helper: if `openRegExpr k u e` is locally closed at `k`, then `e` is locally closed at
`k + 1`. -/
theorem exprLcAt_of_openRegExpr {k : Nat} {u : Region} {e : RExpr}
    (h : ExprLcAt k (openRegExpr k u e)) : ExprLcAt (k + 1) e := by
  induction e generalizing k with
  | intLit _ | var _ | loc _ _ => trivial
  | lamAt r _ ih =>
    refine ⟨?_, ih h.2⟩
    cases r with
    | fvar _ => trivial
    | bvar j =>
      by_cases hjk : j = k
      · subst hjk; exact Nat.lt_succ_self j
      · have h1 := h.1
        simp only [RegRef.open, hjk, ↓reduceIte, RegRef.lcAt] at h1
        exact Nat.lt_succ_of_lt h1
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | pairAt r _ _ ih₁ ih₂ =>
    refine ⟨?_, ih₁ h.2.1, ih₂ h.2.2⟩
    cases r with
    | fvar _ => trivial
    | bvar j =>
      by_cases hjk : j = k
      · subst hjk; exact Nat.lt_succ_self j
      · have h1 := h.1
        simp only [RegRef.open, hjk, ↓reduceIte, RegRef.lcAt] at h1
        exact Nat.lt_succ_of_lt h1
  | fst _ ih | snd _ ih | letregion _ ih | rabs _ ih | inRegion _ _ ih => exact ih h
  | rapp _ r ih =>
    refine ⟨ih h.1, ?_⟩
    cases r with
    | fvar _ => trivial
    | bvar j =>
      by_cases hjk : j = k
      · subst hjk; exact Nat.lt_succ_self j
      · have h2 := h.2
        simp only [RegRef.open, hjk, ↓reduceIte, RegRef.lcAt] at h2
        exact Nat.lt_succ_of_lt h2

/-- **Regularity:** every well-typed judgment produces a locally closed type and expression. -/
theorem hasEffectType_lc {Γ : RCtx} {st : StoreTy} {e : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st e τ ε) :
    TyLcAt 0 τ ∧ ExprLcAt 0 e := by
  induction ht with
  | intLit => exact ⟨trivial, trivial⟩
  | var _ hlc => exact ⟨hlc, trivial⟩
  | lamAt hlc _ ih =>
    exact ⟨⟨hlc, synEffLcAt_effToSyn 0 _, ih.1, trivial⟩, ⟨trivial, ih.2⟩⟩
  | app _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.2.2.1, ⟨ih₁.2, ih₂.2⟩⟩
  | pairAt _ _ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, ih₂.1, trivial⟩, ⟨trivial, ih₁.2, ih₂.2⟩⟩
  | fst _ ih => exact ⟨ih.1.1, ih.2⟩
  | snd _ ih => exact ⟨ih.1.2.1, ih.2⟩
  | letregion L hlc _ _ _ ih =>
    let ρ := freshOutside L
    have hρ : ρ ∉ L := freshOutside_not_mem L
    exact ⟨hlc, exprLcAt_of_openRegExpr (ih ρ hρ).2⟩
  | rabs L hlcε hlcτ _ _ ih =>
    let ρ := freshOutside L
    have hρ : ρ ∉ L := freshOutside_not_mem L
    exact ⟨⟨hlcε, hlcτ⟩, exprLcAt_of_openRegExpr (ih ρ hρ).2⟩
  | rapp _ ih =>
    exact ⟨tyLcAt_open ih.1.2, ⟨ih.2, trivial⟩⟩
  | locPair _ hlc₁ hlc₂ => exact ⟨⟨hlc₁, hlc₂, trivial⟩, trivial⟩
  | locClos _ hlc₁ hlc₂ =>
    exact ⟨⟨hlc₁, synEffLcAt_effToSyn 0 _, hlc₂, trivial⟩, trivial⟩
  | inRegion _ ih => exact ⟨ih.1, ih.2⟩
  | sub _ _ ih => exact ih

/-- **Store-Typing Weakening:** `HasEffectType` is preserved under any monotonic store-typing
extension `StoreTyExt st st'`. -/
theorem hasEffectType_store_ext {Γ : RCtx} {st st' : StoreTy} {e : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st e τ ε) (hext : StoreTyExt st st') :
    HasEffectType Γ st' e τ ε := by
  induction ht with
  | intLit => exact .intLit
  | var hx hlc => exact .var hx hlc
  | lamAt hlc _ ih => exact .lamAt hlc (ih hext)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hext) (ih₂ hext)
  | pairAt _ _ ih₁ ih₂ => exact .pairAt (ih₁ hext) (ih₂ hext)
  | fst _ ih => exact .fst (ih hext)
  | snd _ ih => exact .snd (ih hext)
  | letregion L hlc hτ hΓ _ ih =>
    exact .letregion L hlc hτ hΓ (fun ρ hρ => ih ρ hρ hext)
  | rabs L hlcε hlcτ hΓ _ ih =>
    exact .rabs L hlcε hlcτ hΓ (fun ρ hρ => ih ρ hρ hext)
  | rapp _ ih => exact .rapp (ih hext)
  | locPair h hlc₁ hlc₂ => exact .locPair (hext _ _ _ h) hlc₁ hlc₂
  | locClos h hlc₁ hlc₂ => exact .locClos (hext _ _ _ h) hlc₁ hlc₂
  | inRegion _ ih => exact .inRegion (ih hext)
  | sub _ hsub ih => exact .sub (ih hext) hsub

/-- **Term-Context Renaming / Weakening (on `NoInRegion` expressions):** renaming de Bruijn
term variables along a context-compatible map preserves `HasEffectType` for all `NoInRegion`
expressions (including all source terms and all heap/runtime values). -/
theorem hasEffectType_renTerm {Γ₁ Γ₂ : RCtx} {st : StoreTy} {e : RExpr} {τ : RTy} {ε : Eff}
    {ξ : Nat → Nat}
    (ht : HasEffectType Γ₁ st e τ ε)
    (hno : NoInRegion e)
    (hξ : ∀ x σ, Γ₁[x]? = some σ → Γ₂[ξ x]? = some σ) :
    HasEffectType Γ₂ st (renTerm ξ e) τ ε := by
  induction ht generalizing Γ₂ ξ with
  | intLit => exact .intLit
  | var hx hlc => exact .var (hξ _ _ hx) hlc
  | lamAt hlc _ ih =>
    apply HasEffectType.lamAt hlc
    apply ih hno
    intro x σ hx
    cases x with
    | zero => exact hx
    | succ n => exact hξ n σ hx
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hno.1 hξ) (ih₂ hno.2 hξ)
  | pairAt _ _ ih₁ ih₂ => exact .pairAt (ih₁ hno.1 hξ) (ih₂ hno.2 hξ)
  | fst _ ih => exact .fst (ih hno hξ)
  | snd _ ih => exact .snd (ih hno hξ)
  | letregion L hlc hτ _ _ ih =>
    apply HasEffectType.letregion (L ∪ freeRegsEnv Γ₂) hlc
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      exact hτ ρ hρ.1
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      exact hρ.2
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      rw [← renTerm_openRegExpr]
      exact ih ρ hρ.1 (noInRegion_openRegExpr hno) hξ
  | rabs L hlcε hlcτ _ _ ih =>
    apply HasEffectType.rabs (L ∪ freeRegsEnv Γ₂) hlcε hlcτ
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      exact hρ.2
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      rw [← renTerm_openRegExpr]
      exact ih ρ hρ.1 (noInRegion_openRegExpr hno) hξ
  | rapp _ ih => exact .rapp (ih hno hξ)
  | locPair h hlc₁ hlc₂ => exact .locPair h hlc₁ hlc₂
  | locClos h hlc₁ hlc₂ => exact .locClos h hlc₁ hlc₂
  | inRegion _ _ => exact False.elim hno
  | sub _ hsub ih => exact .sub (ih hno hξ) hsub

/-- **Parallel Term-Variable Substitution (on `NoInRegion` expressions):** substituting pure
(`ε = ∅`), locally closed, `NoInRegion` expressions matching `Γ₁` preserves `HasEffectType`. -/
theorem hasEffectType_substTerm {Γ₁ Γ₂ : RCtx} {st : StoreTy} {e : RExpr} {τ : RTy} {ε : Eff}
    {σ : Nat → RExpr}
    (ht : HasEffectType Γ₁ st e τ ε)
    (hno : NoInRegion e)
    (hσ_lc : ∀ x, ExprLcAt 0 (σ x))
    (hσ : ∀ x τx, Γ₁[x]? = some τx →
      NoInRegion (σ x) ∧ HasEffectType Γ₂ st (σ x) τx ∅) :
    HasEffectType Γ₂ st (substTerm σ e) τ ε := by
  induction ht generalizing Γ₂ σ with
  | intLit => exact .intLit
  | var hx _ => exact (hσ _ _ hx).2
  | lamAt hlc _ ih =>
    apply HasEffectType.lamAt hlc
    apply ih hno
    · intro x
      cases x with
      | zero => trivial
      | succ n => exact exprLcAt_renTerm (hσ_lc n)
    · intro x τx hx
      cases x with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        exact ⟨trivial, .var rfl hlc⟩
      | succ n =>
        simp only [List.getElem?_cons_succ] at hx
        obtain ⟨hno_n, ht_n⟩ := hσ n τx hx
        refine ⟨noInRegion_renTerm hno_n, ?_⟩
        exact hasEffectType_renTerm ht_n hno_n (fun _ _ h => h)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hno.1 hσ_lc hσ) (ih₂ hno.2 hσ_lc hσ)
  | pairAt _ _ ih₁ ih₂ => exact .pairAt (ih₁ hno.1 hσ_lc hσ) (ih₂ hno.2 hσ_lc hσ)
  | fst _ ih => exact .fst (ih hno hσ_lc hσ)
  | snd _ ih => exact .snd (ih hno hσ_lc hσ)
  | letregion L hlc hτ _ _ ih =>
    apply HasEffectType.letregion (L ∪ freeRegsEnv Γ₂) hlc
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      exact hτ ρ hρ.1
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      exact hρ.2
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      rw [← substTerm_openRegExpr hσ_lc]
      exact ih ρ hρ.1 (noInRegion_openRegExpr hno) hσ_lc hσ
  | rabs L hlcε hlcτ _ _ ih =>
    apply HasEffectType.rabs (L ∪ freeRegsEnv Γ₂) hlcε hlcτ
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      exact hρ.2
    · intro ρ hρ
      simp only [Finset.mem_union, not_or] at hρ
      rw [← substTerm_openRegExpr hσ_lc]
      exact ih ρ hρ.1 (noInRegion_openRegExpr hno) hσ_lc hσ
  | rapp _ ih => exact .rapp (ih hno hσ_lc hσ)
  | locPair h hlc₁ hlc₂ => exact .locPair h hlc₁ hlc₂
  | locClos h hlc₁ hlc₂ => exact .locClos h hlc₁ hlc₂
  | inRegion _ _ => exact False.elim hno
  | sub _ hsub ih => exact .sub (ih hno hσ_lc hσ) hsub

/-- **Single-Variable Term Substitution (`β`-Reduction Typing Lemma):** substituting a closed
pure (`ε = ∅`, `NoInRegion`) argument value `v : τ₁` into a closure body `τ₁ :: [] ⊢ e : τ₂ ! ε`
preserves typing cleanly. -/
theorem hasEffectType_substTerm0 {st : StoreTy} {e v : RExpr} {τ₁ τ₂ : RTy} {ε : Eff}
    (he : HasEffectType [τ₁] st e τ₂ ε)
    (hno_e : NoInRegion e)
    (hv : HasEffectType [] st v τ₁ ∅)
    (hno_v : NoInRegion v) :
    HasEffectType [] st (substTerm0 v e) τ₂ ε := by
  apply hasEffectType_substTerm he hno_e
  · intro x
    cases x with
    | zero => exact (hasEffectType_lc hv).2
    | succ _ => trivial
  · intro x τx hx
    cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨hno_v, hv⟩
    | succ n =>
      simp at hx

/-- **Fresh-Region Substitution Lemma (`substRegExpr` on `NoInRegion` terms):** replacing a
region `x` that does NOT appear in store typing `st` (`StFreeOf st x`) with any target region
`u` preserves `HasEffectType` for every `NoInRegion` expression, substituting `x ↦ u` uniformly
across `Γ`, `e`, `τ`, and `ε`.

Crucially, `u` may already occur in `Γ`, `st`, or `ε` (enabling `rapp` instantiation to any
existing live region as well as `letregion` allocation to any fresh region). -/
theorem hasEffectType_substReg {Γ : RCtx} {st : StoreTy} {e : RExpr} {τ : RTy} {ε : Eff}
    {x u : Region}
    (ht : HasEffectType Γ st e τ ε)
    (hno : NoInRegion e)
    (hst : StFreeOf st x) :
    HasEffectType (substEnv x u Γ) st (substRegExpr x u e) (substTy x u τ) (substEff x u ε) := by
  induction ht with
  | intLit =>
    simpa [substRegExpr, substTy, substEff] using HasEffectType.intLit
  | @var Γ st i τ hx hlc =>
    have hx' : (substEnv x u Γ)[i]? = some (substTy x u τ) := by
      simp [substEnv, hx]
    simpa [substRegExpr, substEff] using HasEffectType.var hx' (tyLcAt_subst hlc)
  | @lamAt Γ st ρ e τ₁ τ₂ ε hlc _ ih =>
    have hbody : HasEffectType (substTy x u τ₁ :: substEnv x u Γ) st
        (substRegExpr x u e) (substTy x u τ₂) (substEff x u ε) := ih hno hst
    have hlam := HasEffectType.lamAt (ρ := substRegion x u ρ) (tyLcAt_subst hlc) hbody
    simpa [substRegExpr, substTy, RegRef.subst, substSynEff_effToSyn, effPut, substEff] using hlam
  | @app Γ st e₁ e₂ τ₁ τ₂ ρ ε₁ ε₂ ε_f _ _ ih₁ ih₂ =>
    have ih₁' : HasEffectType (substEnv x u Γ) st (substRegExpr x u e₁)
        (.arrow (substTy x u τ₁) (effToSyn (substEff x u ε_f)) (substTy x u τ₂)
          (.fvar (substRegion x u ρ))) (substEff x u ε₁) := by
      simpa [substTy, RegRef.subst, substSynEff_effToSyn] using ih₁ hno.1 hst
    have happ := HasEffectType.app ih₁' (ih₂ hno.2 hst)
    simpa [substRegExpr, effGet, substEff_union, substEff_singleton] using happ
  | @pairAt Γ st ρ e₁ e₂ τ₁ τ₂ ε₁ ε₂ _ _ ih₁ ih₂ =>
    have hpair := HasEffectType.pairAt (ρ := substRegion x u ρ) (ih₁ hno.1 hst) (ih₂ hno.2 hst)
    simpa [substRegExpr, substTy, RegRef.subst, effPut, substEff_union, substEff_singleton] using
      hpair
  | @fst Γ st e τ₁ τ₂ ρ ε _ ih =>
    have ih' : HasEffectType (substEnv x u Γ) st (substRegExpr x u e)
        (.pair (substTy x u τ₁) (substTy x u τ₂) (.fvar (substRegion x u ρ)))
        (substEff x u ε) := by
      simpa [substTy, RegRef.subst] using ih hno hst
    have hfst := HasEffectType.fst ih'
    simpa [substRegExpr, effGet, substEff_union, substEff_singleton] using hfst
  | @snd Γ st e τ₁ τ₂ ρ ε _ ih =>
    have ih' : HasEffectType (substEnv x u Γ) st (substRegExpr x u e)
        (.pair (substTy x u τ₁) (substTy x u τ₂) (.fvar (substRegion x u ρ)))
        (substEff x u ε) := by
      simpa [substTy, RegRef.subst] using ih hno hst
    have hsnd := HasEffectType.snd ih'
    simpa [substRegExpr, effGet, substEff_union, substEff_singleton] using hsnd
  | @letregion Γ st e τ ε L hlc _ _ _ ih =>
    apply HasEffectType.letregion (L ∪ {x, u} ∪ freeRegsTy (substTy x u τ) ∪
        freeRegsEnv (substEnv x u Γ)) (tyLcAt_subst hlc)
    · intro ρ hρ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hρ
      exact hρ.1.2
    · intro ρ hρ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hρ
      exact hρ.2
    · intro ρ hρ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hρ
      have hsub := ih ρ hρ.1.1.1 (noInRegion_openRegExpr hno) hst
      rw [substRegExpr_openRegExpr, substEff_insert] at hsub
      simpa [substRegion, hρ.1.1.2.1] using hsub
  | @rabs Γ st e τ ε₀ L hlcε hlcτ _ _ ih =>
    apply HasEffectType.rabs (L ∪ {x, u} ∪ freeRegsEnv (substEnv x u Γ))
      (synEffLcAt_subst hlcε) (tyLcAt_subst hlcτ)
    · intro ρ hρ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hρ
      exact hρ.2
    · intro ρ hρ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hρ
      have hsub := ih ρ hρ.1.1 (noInRegion_openRegExpr hno) hst
      rw [substRegExpr_openRegExpr, substTy_openTy, substEff_freeRegsSynEff_open] at hsub
      simpa [substRegion, hρ.1.2.1] using hsub
  | @rapp Γ st e ε₀ τ ε ρ _ ih =>
    have ih' : HasEffectType (substEnv x u Γ) st (substRegExpr x u e)
        (.forallR (substSynEff x u ε₀) (substTy x u τ)) (substEff x u ε) := by
      simpa [substTy] using ih hno hst
    have hrapp := HasEffectType.rapp (ρ := substRegion x u ρ) ih'
    rw [substTy_openTy, substEff_union, substEff_freeRegsSynEff_open]
    simpa [substRegExpr, RegRef.subst] using hrapp
  | @locPair Γ st ρ a τ₁ τ₂ h hlc₁ hlc₂ =>
    obtain ⟨hρx, hfree⟩ := hst ρ a (.pairTy τ₁ τ₂) h
    simp only [freeRegsHeapObjTy, Finset.mem_union, not_or] at hfree
    have h1 := HasEffectType.locPair (Γ := substEnv x u Γ) h hlc₁ hlc₂
    simpa [substRegExpr, substTy, RegRef.subst, substRegion, hρx,
      substTy_fresh hfree.1, substTy_fresh hfree.2, substEff] using h1
  | @locClos Γ st ρ a τ₁ ε₀ τ₂ h hlc₁ hlc₂ =>
    obtain ⟨hρx, hfree⟩ := hst ρ a (.closTy τ₁ ε₀ τ₂) h
    simp only [freeRegsHeapObjTy, Finset.mem_union, not_or] at hfree
    have h1 := HasEffectType.locClos (Γ := substEnv x u Γ) h hlc₁ hlc₂
    rw [substRegExpr, substTy, RegRef.subst, substSynEff_effToSyn,
      substTy_fresh hfree.1.1, substEff_fresh hfree.1.2, substTy_fresh hfree.2, substEff_empty]
    simpa [substRegion, hρx] using h1
  | inRegion _ _ => exact False.elim hno
  | sub _ hsub ih =>
    exact .sub (ih hno hst) (substEff_mono hsub)

/-! ## Section 8: Inversion, Fresh Opening, Named Derived Rules, & Canonical Forms -/

/-- **Effect Subsumption Transitivity / Value Purity:** every closed runtime value is typable
with the empty effect `∅` at its exact same type. -/
theorem hasEffectType_val_pure {Γ : RCtx} {st : StoreTy} {v : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st v τ ε) (hv : IsVal v) :
    HasEffectType Γ st v τ ∅ := by
  induction ht with
  | intLit => exact .intLit
  | rabs L hlcε hlcτ hΓ hbody => exact .rabs L hlcε hlcτ hΓ hbody
  | locPair h hlc₁ hlc₂ => exact .locPair h hlc₁ hlc₂
  | locClos h hlc₁ hlc₂ => exact .locClos h hlc₁ hlc₂
  | sub _ _ ih => exact ih hv
  | var _ _ | lamAt _ _ | app _ _ | pairAt _ _ | fst _ | snd _
    | letregion _ _ _ _ _ | rapp _ | inRegion _ =>
    simp [IsVal, isValBool] at hv

/-- **Inversion for `lamAt`:** extracts the exact region, domain/codomain types, body typing,
and effect containment `{ρ} ⊆ ε`. -/
theorem inv_lamAt {Γ : RCtx} {st : StoreTy} {r : RegRef} {e : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.lamAt r e) τ ε) :
    ∃ ρ τ₁ τ₂ ε_b,
      r = .fvar ρ ∧
      τ = .arrow τ₁ (effToSyn ε_b) τ₂ (.fvar ρ) ∧
      TyLcAt 0 τ₁ ∧
      HasEffectType (τ₁ :: Γ) st e τ₂ ε_b ∧
      ρ ∈ ε := by
  generalize heq : RExpr.lamAt r e = e₀ at ht
  induction ht with
  | @lamAt Γ st ρ' e' τ₁ τ₂ ε_b hlc hbody =>
    cases heq
    exact ⟨ρ', τ₁, τ₂, ε_b, rfl, rfl, hlc, hbody, Finset.mem_singleton_self ρ'⟩
  | sub _ hsub ih =>
    obtain ⟨ρ, τ₁, τ₂, ε_b, hr, hτ, hlc, hbody, hρ⟩ := ih heq
    exact ⟨ρ, τ₁, τ₂, ε_b, hr, hτ, hlc, hbody, hsub hρ⟩
  | _ => cases heq

/-- **Inversion for `app`:** extracts function and argument typings and effect inclusions. -/
theorem inv_app {Γ : RCtx} {st : StoreTy} {e₁ e₂ : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.app e₁ e₂) τ ε) :
    ∃ τ₁ ρ ε₁ ε₂ ε_f,
      HasEffectType Γ st e₁ (.arrow τ₁ (effToSyn ε_f) τ (.fvar ρ)) ε₁ ∧
      HasEffectType Γ st e₂ τ₁ ε₂ ∧
      ε₁ ⊆ ε ∧ ε₂ ⊆ ε ∧ ρ ∈ ε ∧ ε_f ⊆ ε := by
  generalize heq : RExpr.app e₁ e₂ = e₀ at ht
  induction ht with
  | @app Γ st e₁' e₂' τ₁ τ₂ ρ ε₁ ε₂ ε_f ht₁ ht₂ =>
    cases heq
    refine ⟨τ₁, ρ, ε₁, ε₂, ε_f, ht₁, ht₂, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [hx]
    · intro x hx; simp [hx]
    · simp [effGet]
    · intro x hx; simp [hx]
  | sub _ hsub ih =>
    obtain ⟨τ₁, ρ, ε₁, ε₂, ε_f, ht₁, ht₂, h₁, h₂, hρ, hf⟩ := ih heq
    exact ⟨τ₁, ρ, ε₁, ε₂, ε_f, ht₁, ht₂,
      Finset.Subset.trans h₁ hsub, Finset.Subset.trans h₂ hsub, hsub hρ,
      Finset.Subset.trans hf hsub⟩
  | _ => cases heq

/-- **Inversion for `pairAt`:** extracts region, component typings, and `{ρ} ⊆ ε`. -/
theorem inv_pairAt {Γ : RCtx} {st : StoreTy} {r : RegRef} {e₁ e₂ : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.pairAt r e₁ e₂) τ ε) :
    ∃ ρ τ₁ τ₂ ε₁ ε₂,
      r = .fvar ρ ∧
      τ = .pair τ₁ τ₂ (.fvar ρ) ∧
      HasEffectType Γ st e₁ τ₁ ε₁ ∧
      HasEffectType Γ st e₂ τ₂ ε₂ ∧
      ε₁ ⊆ ε ∧ ε₂ ⊆ ε ∧ ρ ∈ ε := by
  generalize heq : RExpr.pairAt r e₁ e₂ = e₀ at ht
  induction ht with
  | @pairAt Γ st ρ' e₁' e₂' τ₁ τ₂ ε₁ ε₂ ht₁ ht₂ =>
    cases heq
    refine ⟨ρ', τ₁, τ₂, ε₁, ε₂, rfl, rfl, ht₁, ht₂, ?_, ?_, ?_⟩
    · intro x hx; simp [hx]
    · intro x hx; simp [hx]
    · simp [effPut]
  | sub _ hsub ih =>
    obtain ⟨ρ, τ₁, τ₂, ε₁, ε₂, hr, hτ, ht₁, ht₂, h₁, h₂, hρ⟩ := ih heq
    exact ⟨ρ, τ₁, τ₂, ε₁, ε₂, hr, hτ, ht₁, ht₂,
      Finset.Subset.trans h₁ hsub, Finset.Subset.trans h₂ hsub, hsub hρ⟩
  | _ => cases heq

/-- **Inversion for `fst`:** extracts pair typing and region read effect `ρ ∈ ε`. -/
theorem inv_fst {Γ : RCtx} {st : StoreTy} {e : RExpr} {τ₁ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.fst e) τ₁ ε) :
    ∃ τ₂ ρ ε₁,
      HasEffectType Γ st e (.pair τ₁ τ₂ (.fvar ρ)) ε₁ ∧
      ε₁ ⊆ ε ∧ ρ ∈ ε := by
  generalize heq : RExpr.fst e = e₀ at ht
  induction ht with
  | @fst Γ st e' τ₁' τ₂ ρ ε₁ hte =>
    cases heq
    exact ⟨τ₂, ρ, ε₁, hte, Finset.subset_union_left, by simp [effGet]⟩
  | sub _ hsub ih =>
    obtain ⟨τ₂, ρ, ε₁, hte, h₁, hρ⟩ := ih heq
    exact ⟨τ₂, ρ, ε₁, hte, Finset.Subset.trans h₁ hsub, hsub hρ⟩
  | _ => cases heq

/-- **Inversion for `snd`:** extracts pair typing and region read effect `ρ ∈ ε`. -/
theorem inv_snd {Γ : RCtx} {st : StoreTy} {e : RExpr} {τ₂ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.snd e) τ₂ ε) :
    ∃ τ₁ ρ ε₁,
      HasEffectType Γ st e (.pair τ₁ τ₂ (.fvar ρ)) ε₁ ∧
      ε₁ ⊆ ε ∧ ρ ∈ ε := by
  generalize heq : RExpr.snd e = e₀ at ht
  induction ht with
  | @snd Γ st e' τ₁ τ₂' ρ ε₁ hte =>
    cases heq
    exact ⟨τ₁, ρ, ε₁, hte, Finset.subset_union_left, by simp [effGet]⟩
  | sub _ hsub ih =>
    obtain ⟨τ₁, ρ, ε₁, hte, h₁, hρ⟩ := ih heq
    exact ⟨τ₁, ρ, ε₁, hte, Finset.Subset.trans h₁ hsub, hsub hρ⟩
  | _ => cases heq

/-- **Inversion for `letregion`:** extracts the cofinite non-escape premise and body typing. -/
theorem inv_letregion {Γ : RCtx} {st : StoreTy} {e : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.letregion e) τ ε) :
    ∃ L : Finset Region,
      TyLcAt 0 τ ∧
      (∀ ρ, ρ ∉ L → ρ ∉ freeRegsTy τ) ∧
      (∀ ρ, ρ ∉ L → ρ ∉ freeRegsEnv Γ) ∧
      (∀ ρ, ρ ∉ L → HasEffectType Γ st (openRegExpr 0 ρ e) τ (insert ρ ε)) := by
  generalize heq : RExpr.letregion e = e₀ at ht
  induction ht with
  | @letregion Γ st e' τ' ε' L hlc hτ hΓ hbody =>
    cases heq
    exact ⟨L, hlc, hτ, hΓ, hbody⟩
  | sub _ hsub ih =>
    obtain ⟨L, hlc, hτ, hΓ, hbody⟩ := ih heq
    refine ⟨L, hlc, hτ, hΓ, fun ρ hρ => .sub (hbody ρ hρ) ?_⟩
    exact Finset.insert_subset_insert ρ hsub
  | _ => cases heq

/-- **Inversion for `rabs`:** extracts the `forallR` type and cofinite body typing. -/
theorem inv_rabs {Γ : RCtx} {st : StoreTy} {e : RExpr} {τ_all : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.rabs e) τ_all ε) :
    ∃ (ε₀ : SynEff) (τ : RTy) (L : Finset Region),
      τ_all = .forallR ε₀ τ ∧
      SynEffLcAt 1 ε₀ ∧
      TyLcAt 1 τ ∧
      (∀ ρ, ρ ∉ L → ρ ∉ freeRegsEnv Γ) ∧
      (∀ ρ, ρ ∉ L →
        HasEffectType Γ st (openRegExpr 0 ρ e) (openTy 0 ρ τ)
          (freeRegsSynEff (openSynEff 0 ρ ε₀))) := by
  generalize heq : RExpr.rabs e = e₀ at ht
  induction ht with
  | @rabs Γ st e' τ' ε₀ L hlcε hlcτ hΓ hbody =>
    cases heq
    exact ⟨ε₀, τ', L, rfl, hlcε, hlcτ, hΓ, hbody⟩
  | sub _ _ ih => exact ih heq
  | _ => cases heq

/-- **Inversion for `rapp`:** extracts `forallR` typing, target region, and instantiated effect. -/
theorem inv_rapp {Γ : RCtx} {st : StoreTy} {e : RExpr} {r : RegRef} {τ' : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.rapp e r) τ' ε) :
    ∃ ε₀ τ ε₁ ρ,
      r = .fvar ρ ∧
      τ' = openTy 0 ρ τ ∧
      HasEffectType Γ st e (.forallR ε₀ τ) ε₁ ∧
      ε₁ ⊆ ε ∧
      freeRegsSynEff (openSynEff 0 ρ ε₀) ⊆ ε := by
  generalize heq : RExpr.rapp e r = e₀ at ht
  induction ht with
  | @rapp Γ st e' ε₀ τ ε₁ ρ hte =>
    cases heq
    exact ⟨ε₀, τ, ε₁, ρ, rfl, rfl, hte, Finset.subset_union_left, Finset.subset_union_right⟩
  | sub _ hsub ih =>
    obtain ⟨ε₀, τ, ε₁, ρ, hr, hτ, hte, h₁, h₂⟩ := ih heq
    exact ⟨ε₀, τ, ε₁, ρ, hr, hτ, hte,
      Finset.Subset.trans h₁ hsub, Finset.Subset.trans h₂ hsub⟩
  | _ => cases heq

/-- **Inversion for `inRegion`:** extracts the body typing under `insert ρ₀ ε`. -/
theorem inv_inRegion {Γ : RCtx} {st : StoreTy} {ρ₀ : Region} {e : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.inRegion ρ₀ e) τ ε) :
    HasEffectType Γ st e τ (insert ρ₀ ε) := by
  generalize heq : RExpr.inRegion ρ₀ e = e₀ at ht
  induction ht with
  | @inRegion Γ st ρ₀' e' τ' ε' hte =>
    cases heq
    exact hte
  | sub _ hsub ih =>
    exact .sub (ih heq) (Finset.insert_subset_insert ρ₀ hsub)
  | _ => cases heq

/-- **Inversion for `loc` at `pair` type:** a location of type `pair τ₁ τ₂ (fvar ρ')` must sit
in region `ρ' = ρ` and have matching `pairTy τ₁ τ₂` in `st`. -/
theorem inv_loc_pair {Γ : RCtx} {st : StoreTy} {ρ : Region} {a : Nat} {τ₁ τ₂ : RTy}
    {r : RegRef} {ε : Eff}
    (ht : HasEffectType Γ st (.loc ρ a) (.pair τ₁ τ₂ r) ε) :
    r = .fvar ρ ∧ st ρ a = some (.pairTy τ₁ τ₂) ∧ TyLcAt 0 τ₁ ∧ TyLcAt 0 τ₂ := by
  generalize heq : RExpr.loc ρ a = e₀ at ht
  generalize hτeq : RTy.pair τ₁ τ₂ r = τ₀ at ht
  induction ht with
  | locPair h hlc₁ hlc₂ =>
    cases heq
    cases hτeq
    exact ⟨rfl, h, hlc₁, hlc₂⟩
  | sub _ _ ih => exact ih heq hτeq
  | locClos _ _ _ => cases hτeq
  | _ => cases heq

/-- **Inversion for `loc` at `arrow` type:** a location of type `arrow τ₁ ε_f τ₂ r` must sit
in region `ρ`, carry a `closTy` in `st` whose latent effect embeds to `ε_f`. -/
theorem inv_loc_arrow {Γ : RCtx} {st : StoreTy} {ρ : Region} {a : Nat}
    {τ₁ τ₂ : RTy} {ε_f : SynEff} {r : RegRef} {ε : Eff}
    (ht : HasEffectType Γ st (.loc ρ a) (.arrow τ₁ ε_f τ₂ r) ε) :
    ∃ ε₀ : Eff,
      r = .fvar ρ ∧
      ε_f = effToSyn ε₀ ∧
      st ρ a = some (.closTy τ₁ ε₀ τ₂) ∧
      TyLcAt 0 τ₁ ∧ TyLcAt 0 τ₂ := by
  generalize heq : RExpr.loc ρ a = e₀ at ht
  generalize hτeq : RTy.arrow τ₁ ε_f τ₂ r = τ₀ at ht
  induction ht with
  | @locClos _ _ _ _ _ ε₀ _ h hlc₁ hlc₂ =>
    cases heq
    cases hτeq
    exact ⟨ε₀, rfl, rfl, h, hlc₁, hlc₂⟩
  | sub _ _ ih => exact ih heq hτeq
  | locPair _ _ _ => cases hτeq
  | _ => cases heq

/-- **Inversion for `intLit`:** any typing of an integer literal has type `int`. -/
theorem inv_intLit {Γ : RCtx} {st : StoreTy} {n : Int} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.intLit n) τ ε) : τ = .int := by
  generalize heq : RExpr.intLit n = e₀ at ht
  induction ht with
  | intLit => rfl
  | sub _ _ ih => exact ih heq
  | _ => cases heq

/-- **Inversion for `loc`:** any typing of a location yields either a `pair` or `arrow` type. -/
theorem inv_loc_not_forallR {Γ : RCtx} {st : StoreTy} {ρ : Region} {a : Nat}
    {ε₀ : SynEff} {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st (.loc ρ a) (.forallR ε₀ τ) ε) : False := by
  generalize heq : RExpr.loc ρ a = e₀ at ht
  generalize hτ : RTy.forallR ε₀ τ = τ₀ at ht
  induction ht with
  | sub _ _ ih => exact ih heq hτ
  | locPair _ _ _ => cases hτ
  | locClos _ _ _ => cases hτ
  | _ => cases heq

/-- **Canonical Forms for Closed Values (Pairs):** a closed value of `pair τ₁ τ₂ (fvar ρ)` type
is a heap pointer `.loc ρ a` with `st ρ a = some (.pairTy τ₁ τ₂)`. -/
theorem canonical_pair {st : StoreTy} {v : RExpr} {τ₁ τ₂ : RTy} {ρ : Region} {ε : Eff}
    (ht : HasEffectType [] st v (.pair τ₁ τ₂ (.fvar ρ)) ε) (hv : IsVal v) :
    ∃ a : Nat, v = .loc ρ a ∧ st ρ a = some (.pairTy τ₁ τ₂) ∧ TyLcAt 0 τ₁ ∧ TyLcAt 0 τ₂ := by
  cases v with
  | loc ρ' a =>
    obtain ⟨hr, hst, h₁, h₂⟩ := inv_loc_pair ht
    cases hr
    exact ⟨a, rfl, hst, h₁, h₂⟩
  | intLit _ =>
    cases inv_intLit ht
  | rabs _ =>
    obtain ⟨_, _, _, hτ, _⟩ := inv_rabs ht
    cases hτ
  | _ => simp [IsVal, isValBool] at hv

/-- Canonical forms for closed arrow values. -/
theorem canonical_arrow {st : StoreTy} {v : RExpr} {τ₁ τ₂ : RTy} {ε_f : Eff} {ρ : Region}
    {ε : Eff}
    (ht : HasEffectType [] st v (.arrow τ₁ (effToSyn ε_f) τ₂ (.fvar ρ)) ε) (hv : IsVal v) :
    ∃ a : Nat, v = .loc ρ a ∧ st ρ a = some (.closTy τ₁ ε_f τ₂) ∧ TyLcAt 0 τ₁ ∧ TyLcAt 0 τ₂ := by
  cases v with
  | loc ρ' a =>
    obtain ⟨ε₀, hr, hε, hst, h₁, h₂⟩ := inv_loc_arrow ht
    cases hr
    have heqε : ε_f = ε₀ := effToSyn_injective hε
    subst heqε
    exact ⟨a, rfl, hst, h₁, h₂⟩
  | intLit _ =>
    cases inv_intLit ht
  | rabs _ =>
    obtain ⟨_, _, _, hτ, _⟩ := inv_rabs ht
    cases hτ
  | _ => simp [IsVal, isValBool] at hv

/-- Canonical forms for closed region-polymorphic values (`forallR`). -/
theorem canonical_forallR {st : StoreTy} {v : RExpr} {ε₀ : SynEff} {τ : RTy} {ε : Eff}
    (ht : HasEffectType [] st v (.forallR ε₀ τ) ε) (hv : IsVal v) :
    ∃ (body : RExpr) (L : Finset Region),
      v = .rabs body ∧
      SynEffLcAt 1 ε₀ ∧
      TyLcAt 1 τ ∧
      (∀ ρ, ρ ∉ L →
        HasEffectType [] st (openRegExpr 0 ρ body) (openTy 0 ρ τ)
          (freeRegsSynEff (openSynEff 0 ρ ε₀))) := by
  cases v with
  | rabs body =>
    obtain ⟨ε₀', τ', L, hτ, hlcε, hlcτ, _, hbody⟩ := inv_rabs ht
    cases hτ
    exact ⟨body, L, rfl, hlcε, hlcτ, hbody⟩
  | intLit _ =>
    cases inv_intLit ht
  | loc _ _ =>
    exact False.elim (inv_loc_not_forallR ht)
  | _ => simp [IsVal, isValBool] at hv

/-- **Any-Fresh-Region Opening for `letregion`:** given a well-typed closed `letregion e`
(with `NoInRegion e`) and ANY region `ρ_new` absent from `freeRegsTy τ`, we can open `e` at
`ρ_new` (assuming `StBoundedBy bound st` so we can pick an auxiliary fresh region `x` free of
`st`, `e`, `τ`, and `ε` and substitute `x ↦ ρ_new` via `hasEffectType_substReg`). -/
theorem hasEffectType_letregion_open_fresh {st : StoreTy} {e : RExpr} {τ : RTy} {ε : Eff}
    {bound ρ_new : Region}
    (ht : HasEffectType [] st (.letregion e) τ ε)
    (hno : NoInRegion e)
    (hb : StBoundedBy bound st) :
    HasEffectType [] st (openRegExpr 0 ρ_new e) τ (insert ρ_new ε) := by
  obtain ⟨L, _, _, _, hbody⟩ := inv_letregion ht
  let avoid : Finset Region :=
    L ∪ Finset.range bound ∪ freeRegsExpr e ∪ freeRegsTy τ ∪ ε ∪ {ρ_new}
  let x : Region := freshOutside avoid
  have hx : x ∉ avoid := freshOutside_not_mem avoid
  simp only [avoid, Finset.mem_union, Finset.mem_range, Finset.mem_singleton, not_or] at hx
  obtain ⟨⟨⟨⟨⟨hxL, hxbound⟩, hxe⟩, hxτ⟩, hxε⟩, _⟩ := hx
  have hbound_le : bound ≤ x := Nat.le_of_not_lt hxbound
  have hstx : StFreeOf st x := stFreeOf_of_stBoundedBy hb hbound_le
  have hopen := hbody x hxL
  have hsub := hasEffectType_substReg (u := ρ_new) hopen (noInRegion_openRegExpr hno) hstx
  rw [← substRegExpr_openRegExpr_intro hxe] at hsub
  rw [substTy_fresh hxτ] at hsub
  rw [substEff_insert, substEff_fresh hxε] at hsub
  simpa [substEnv, substRegion] using hsub

/-- **Any-Region Instantiation for `rabs` (`rapp` `β`-Reduction Typing Lemma):** given a closed
well-typed region abstraction `.rabs body : forallR ε₀ τ` (with `NoInRegion body`) and ANY
target region `ρ_arg : Region` (even one already live in `st`!), opening `body` at `ρ_arg`
has type `openTy 0 ρ_arg τ` and effect `freeRegsSynEff (openSynEff 0 ρ_arg ε₀)`. -/
theorem hasEffectType_rabs_open_any {st : StoreTy} {body : RExpr} {ε₀ : SynEff} {τ : RTy}
    {ε : Eff} {bound ρ_arg : Region}
    (ht : HasEffectType [] st (.rabs body) (.forallR ε₀ τ) ε)
    (hno : NoInRegion body)
    (hb : StBoundedBy bound st) :
    HasEffectType [] st (openRegExpr 0 ρ_arg body) (openTy 0 ρ_arg τ)
      (freeRegsSynEff (openSynEff 0 ρ_arg ε₀)) := by
  obtain ⟨ε₀', τ', L, hτeq, _, _, _, hbody⟩ := inv_rabs ht
  cases hτeq
  let avoid : Finset Region :=
    L ∪ Finset.range bound ∪ freeRegsExpr body ∪ freeRegsTy τ ∪ freeRegsSynEff ε₀
  let x : Region := freshOutside avoid
  have hx : x ∉ avoid := freshOutside_not_mem avoid
  simp only [avoid, Finset.mem_union, Finset.mem_range, not_or] at hx
  obtain ⟨⟨⟨⟨hxL, hxbound⟩, hxe⟩, hxτ⟩, hxε⟩ := hx
  have hbound_le : bound ≤ x := Nat.le_of_not_lt hxbound
  have hstx : StFreeOf st x := stFreeOf_of_stBoundedBy hb hbound_le
  have hopen := hbody x hxL
  have hsub := hasEffectType_substReg (u := ρ_arg) hopen (noInRegion_openRegExpr hno) hstx
  rw [← substRegExpr_openRegExpr_intro hxe] at hsub
  rw [← substTy_openTy_intro hxτ] at hsub
  rw [← substEff_freeRegsSynEff_open_intro hxε] at hsub
  simpa [substEnv] using hsub

/-- **Derived Named Rule for `letregionNamed` (The Tofte–Talpin Side Condition in Named Form):**
if `Γ; st ⊢ e : τ ! (insert ρ ε)` with `NoInRegion e`, `NoLocOf ρ e`, `StFreeOf st ρ`, and the
explicit **non-escape side condition** `ρ ∉ freeRegsTy τ ∧ ρ ∉ freeRegsEnv Γ`, then
`Γ; st ⊢ letregionNamed ρ e : τ ! ε`! -/
theorem hasEffectType_letregionNamed {Γ : RCtx} {st : StoreTy} {ρ : Region} {e : RExpr}
    {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st e τ (insert ρ ε))
    (hno : NoInRegion e)
    (hnl : NoLocOf ρ e)
    (hst : StFreeOf st ρ)
    (hρτ : ρ ∉ freeRegsTy τ)
    (hρΓ : ρ ∉ freeRegsEnv Γ)
    (hρε : ρ ∉ ε) :
    HasEffectType Γ st (letregionNamed ρ e) τ ε := by
  have hlc := hasEffectType_lc ht
  apply HasEffectType.letregion (freeRegsTy τ ∪ freeRegsEnv Γ) hlc.1
  · intro ρ' hρ'
    simp only [Finset.mem_union, not_or] at hρ'
    exact hρ'.1
  · intro ρ' hρ'
    simp only [Finset.mem_union, not_or] at hρ'
    exact hρ'.2
  · intro ρ' _
    have hsub := hasEffectType_substReg (x := ρ) (u := ρ') ht hno hst
    rw [substEnv_fresh hρΓ, substTy_fresh hρτ, substEff_insert, substEff_fresh hρε] at hsub
    have hopen : openRegExpr 0 ρ' (closeRegExpr 0 ρ e) = substRegExpr ρ ρ' e := by
      have hfresh : ρ ∉ freeRegsExpr (closeRegExpr 0 ρ e) := not_mem_freeRegsExpr_close hnl
      rw [substRegExpr_openRegExpr_intro (x := ρ) hfresh, openRegExpr_closeRegExpr hlc.2]
    rw [hopen]
    simpa [substRegion] using hsub

/-- **Derived Named Rule for `rabsNamed` / `forallRNamed`:** constructs a region-polymorphic
abstraction from a single named body typing at a fresh region `ρ`. -/
theorem hasEffectType_rabsNamed {Γ : RCtx} {st : StoreTy} {ρ : Region} {e : RExpr}
    {τ : RTy} {ε : Eff}
    (ht : HasEffectType Γ st e τ ε)
    (hno : NoInRegion e)
    (hnl : NoLocOf ρ e)
    (hst : StFreeOf st ρ)
    (hρΓ : ρ ∉ freeRegsEnv Γ) :
    HasEffectType Γ st (rabsNamed ρ e) (forallRNamed ρ ε τ) ∅ := by
  have hlc := hasEffectType_lc ht
  apply HasEffectType.rabs (freeRegsEnv Γ)
    (synEffLcAt_close (synEffLcAt_effToSyn 0 ε))
    (tyLcAt_close hlc.1)
  · intro ρ' hρ'
    exact hρ'
  · intro ρ' _
    have hsub := hasEffectType_substReg (x := ρ) (u := ρ') ht hno hst
    rw [substEnv_fresh hρΓ] at hsub
    have hopenE : openRegExpr 0 ρ' (closeRegExpr 0 ρ e) = substRegExpr ρ ρ' e := by
      have hfresh : ρ ∉ freeRegsExpr (closeRegExpr 0 ρ e) := not_mem_freeRegsExpr_close hnl
      rw [substRegExpr_openRegExpr_intro (x := ρ) hfresh, openRegExpr_closeRegExpr hlc.2]
    have hopenT : openTy 0 ρ' (closeTy 0 ρ τ) = substTy ρ ρ' τ := by
      have hfresh : ρ ∉ freeRegsTy (closeTy 0 ρ τ) := not_mem_freeRegsTy_closeTy 0 ρ τ
      rw [substTy_openTy_intro (x := ρ) hfresh, openTy_closeTy hlc.1]
    have hopenEff :
        freeRegsSynEff (openSynEff 0 ρ' (closeSynEff 0 ρ (effToSyn ε))) = substEff ρ ρ' ε := by
      have hfresh : ρ ∉ freeRegsSynEff (closeSynEff 0 ρ (effToSyn ε)) :=
        not_mem_freeRegsSynEff_close 0 ρ (effToSyn ε)
      rw [substEff_freeRegsSynEff_open_intro (x := ρ) hfresh,
        openSynEff_closeSynEff (synEffLcAt_effToSyn 0 ε), freeRegsSynEff_effToSyn]
    rw [hopenE, hopenT, hopenEff]
    exact hsub

/-- **No-Escape Containment for Values:** if a closed value `v` has type `τ`, then every
region appearing directly as a top-level pointer `.loc ρ a` satisfies `ρ ∈ freeRegsTy τ`. -/
theorem loc_mem_freeRegsTy_of_typed {Γ : RCtx} {st : StoreTy} {ρ : Region} {a : Nat}
    {τ : RTy} {ε : Eff} (ht : HasEffectType Γ st (.loc ρ a) τ ε) :
    ρ ∈ freeRegsTy τ := by
  generalize heq : RExpr.loc ρ a = e₀ at ht
  induction ht with
  | locPair _ _ _ =>
    cases heq
    simp [freeRegsTy, RegRef.freeRegs]
  | locClos _ _ _ =>
    cases heq
    simp [freeRegsTy, RegRef.freeRegs]
  | sub _ _ ih => exact ih heq
  | _ => cases heq

/-- **No-Escape Theorem for `letregion` Return Values:** if a closed value `v` has type `τ`
with `ρ ∉ freeRegsTy τ`, then `v` CANNOT be a pointer `.loc ρ a` into the deallocated region
`ρ`! -/
theorem val_not_loc_of_not_mem_freeRegsTy {Γ : RCtx} {st : StoreTy} {v : RExpr} {τ : RTy}
    {ε : Eff} {ρ : Region}
    (ht : HasEffectType Γ st v τ ε) (hρτ : ρ ∉ freeRegsTy τ) (a : Nat) :
    v ≠ .loc ρ a := by
  intro hv
  subst hv
  exact hρτ (loc_mem_freeRegsTy_of_typed ht)

/-- Canonical forms for closed integer values (`int`). -/
theorem canonical_int {st : StoreTy} {v : RExpr} {ε : Eff}
    (ht : HasEffectType [] st v .int ε) (hv : IsVal v) :
    ∃ n : Int, v = .intLit n := by
  cases v with
  | intLit n => exact ⟨n, rfl⟩
  | loc ρ a =>
    have hmem := loc_mem_freeRegsTy_of_typed ht
    simp [freeRegsTy] at hmem
  | rabs _ =>
    obtain ⟨_, _, _, hτ, _⟩ := inv_rabs ht
    cases hτ
  | _ => simp [IsVal, isValBool] at hv

end PNP.TT97RegionEffectSyntaxCore

