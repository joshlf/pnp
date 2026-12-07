/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.TT97RegionEffectSyntaxCore

set_option autoImplicit false

/-!
# Tofte–Talpin (1997) Region-Stack Store Semantics, Faults, and Effect Disjointness

This module formalizes the dynamic semantics of Mads Tofte and Jean-Pierre Talpin's
region-based memory management calculus, *"Region-Based Memory Management"*,
*Information and Computation* **132**(2):109–176 (February 1997),
`doi:10.1006/inco.1996.2613` (preliminary version in POPL 1994), including explicit region-stack
allocation, deterministic deallocation on `letregion` exit, loud dangling-pointer faults,
and the single-step Progress, Preservation, Effect-Disjointness, and Non-Escape invariants.

## Contents

1. **Concrete Region-Stack Store (`HeapObj`, `RStore`, `allocRegion`, `deallocRegion`,
   `allocObj`, `lookupObj`):**
   - `HeapObj` stores either a pair of runtime values (`pairVal v₁ v₂`) or a closure body
     (`closVal body`).
   - `RStore` carries a monotonic fresh-region counter `nextReg : Region` and a finite
     association list `heaps : List (Region × List HeapObj)` mapping each currently live region
     to its allocated heap objects.
   - `allocRegion σ` allocates fresh region `σ.nextReg` with an empty heap and increments
     `nextReg`; `deallocRegion ρ σ` deterministically removes `ρ` and all of its heap objects
     from `σ.heaps` while keeping `nextReg` monotonic so region IDs are never reused.
   - `allocObj ρ obj σ` appends `obj` into region `ρ` if `ρ` is live (failing with `none` on
     dead/unallocated regions); `lookupObj ρ a σ` fetches slot `a` from live region `ρ`
     (failing with `none` on dead regions or out-of-bounds offsets).
2. **Explicit Faulting Small-Step Semantics (`FaultKind`, `Config`, `RStep`, `RStepStar`):**
   - `Config` is either a running state `ok e σ` or a loud runtime error `fault k`, where
     `FaultKind` distinguishes `danglingAlloc ρ`, `danglingDeref ρ a`, `danglingApp ρ a`, and
     `typeError`.
   - Every allocation (`lamAt`, `pairAt`), projection (`fst`, `snd`), and closure application
     (`app`) checks live region membership and transitions loudly to `Config.fault` on any
     access to a deallocated or unallocated region!
   - `letregion e` allocates fresh region `ρ = σ.nextReg` via `allocRegion` and wraps the
     opened body in `.inRegion ρ (openRegExpr 0 ρ e)`. When the body reduces to a value `v`,
     `.inRegion ρ v` deterministically calls `deallocRegion ρ σ` and returns `v`!
   - Executable fuel-bounded interpreter (`stepDet`, `evalFuel`) proved sound against
     `RStep` and `RStepStar` so concrete traces and counterexamples verify by `rfl` / `decide`.
3. **Store Well-Typedness (`StoreWellTyped`), Effect Disjointness & Non-Escape Preservation:**
   - `StoreWellTyped st σ` couples the live region store `σ` to a monotonic store typing `st`:
     all live regions and all `st` entries sit strictly below `σ.nextReg`, live regions are
     unique, every live heap object satisfies its `st` typing with `NoInRegion` components, and
     every `st` entry for a live region points to an in-bounds live heap slot.
   - **Non-Escape Frame Well-Formedness (`FrameOk`):** tracks that active `inRegion ρ` frames
     form a duplicate-free stack of live regions disjoint from the outer ambient effect `ε`.
   - **Effect-Disjointness Lemma (`rstep_touches_only_effect`):** a single reduction step of
     `∅; st ⊢ e : τ ! ε` leaves every live region outside `ε` untouched (no object is written
     into any live region outside `ε`, and any region already live outside `ε` remains live
     unless it was freshly allocated inside the step).
   - **Flagship Building Blocks:** **Single-Step Progress (`tt97_progress`)** — no well-typed
     running configuration with `ε ⊆ liveRegions σ` ever faults or gets stuck — and
     **Single-Step Preservation (`tt97_preservation`)** — preserving `HasEffectType`,
     `StoreWellTyped`, `NoSuspendedInRegion`, `FrameOk`, and `liveRegions` invariants across
     every step, including `allocRegion` and deterministic `deallocRegion`!

## Prior Art Credit & Honest Scope Notes

- **Historical Lineage:** Region-annotated store semantics with `letregion` allocation and
  deallocation follow Tofte & Talpin (1994/1997, `doi:10.1006/inco.1996.2613`), adapted to a
  small-step stack-frame style (`inRegion ρ e`) following Helsen & Thiemann (2000),
  Calcagno (2001), Henglein–Makholm–Niss (2001), Grossman et al. (2002 Cyclone), and
  Fluet–Morrisett (2006).
- **Honest Scope:** Our monotonic `nextReg` discipline guarantees fresh region identifiers on
  every `letregion` entry (modeling an unbounded supply of logical region names while
  deterministically reclaiming the actual heap memory of `ρ` in `σ.heaps`). Live regions are
  represented as a concrete association list for decidable executable traces.
-/

namespace PNP.TT97RegionStoreSemanticsCore

open PNP.TT97RegionEffectSyntaxCore

/-! ## Section 1: Concrete Region-Stack Store (`HeapObj`, `RStore`) -/

/-- Heap-allocated runtime object residing inside a live region:
- `pairVal v₁ v₂`: a pair of runtime values;
- `closVal body`: a closed one-argument closure body (with de Bruijn variable `0` bound). -/
inductive HeapObj where
  | pairVal (v₁ v₂ : RExpr)
  | closVal (body : RExpr)
  deriving DecidableEq

/-- Concrete region-based runtime store:
- `nextReg`: strictly monotonic fresh-region watermark;
- `heaps`: association list mapping each currently live region `ρ` to its list of allocated
  `HeapObj`s. -/
structure RStore where
  nextReg : Region
  heaps : List (Region × List HeapObj)
  deriving DecidableEq

/-- Empty initial store with no live regions and watermark `0`. -/
def emptyStore : RStore := ⟨0, []⟩

/-- Finite set of currently live region IDs in store `σ`. -/
def liveRegions (σ : RStore) : Finset Region :=
  (σ.heaps.map Prod.fst).toFinset

/-- Lookup the heap object list of region `ρ` in `σ` (`none` iff `ρ` is dead/unallocated). -/
def lookupRegionHeap (ρ : Region) (σ : RStore) : Option (List HeapObj) :=
  (σ.heaps.find? (fun p => p.1 == ρ)).map Prod.snd

/-- Lookup heap object at `(ρ, a)` in `σ` (`none` iff `ρ` is dead/unallocated or `a` is out of
bounds). -/
def lookupObj (ρ : Region) (a : Nat) (σ : RStore) : Option HeapObj :=
  match lookupRegionHeap ρ σ with
  | none => none
  | some objs => objs[a]?

/-- Predicate checking whether region `ρ` is currently live in `σ`. -/
def isLive (ρ : Region) (σ : RStore) : Bool :=
  (lookupRegionHeap ρ σ).isSome

/-- Allocate a fresh region `σ.nextReg` with an empty heap and advance `nextReg`. -/
def allocRegion (σ : RStore) : Region × RStore :=
  (σ.nextReg, ⟨σ.nextReg + 1, (σ.nextReg, []) :: σ.heaps⟩)

/-- Deterministically deallocate region `ρ` and all of its heap objects on `letregion` exit,
preserving `nextReg` so deallocated region IDs are never reused. -/
def deallocRegion (ρ : Region) (σ : RStore) : RStore :=
  ⟨σ.nextReg, σ.heaps.filter (fun p => p.1 != ρ)⟩

/-- Helper updating the heap list of region `ρ` inside an association list by appending `obj`. -/
def insertObjInHeaps (ρ : Region) (obj : HeapObj) :
    List (Region × List HeapObj) → Option (Nat × List (Region × List HeapObj))
  | [] => none
  | (ρ', objs) :: rest =>
    if ρ' = ρ then
      some (objs.length, (ρ', objs ++ [obj]) :: rest)
    else
      match insertObjInHeaps ρ obj rest with
      | none => none
      | some (a, rest') => some (a, (ρ', objs) :: rest')

/-- Allocate `obj` into live region `ρ`, returning its slot offset `a` and updated store `σ'`,
or `none` if `ρ` is dead/unallocated. -/
def allocObj (ρ : Region) (obj : HeapObj) (σ : RStore) : Option (Nat × RStore) :=
  match insertObjInHeaps ρ obj σ.heaps with
  | none => none
  | some (a, heaps') => some (a, ⟨σ.nextReg, heaps'⟩)

/-- Total number of heap objects currently residing across all live regions in `σ`. -/
def totalHeapObjects (σ : RStore) : Nat :=
  σ.heaps.foldl (fun acc p => acc + p.2.length) 0

/-- Membership in `liveRegions σ` iff `ρ` appears as a key in `σ.heaps`. -/
theorem mem_liveRegions_iff {ρ : Region} {σ : RStore} :
    ρ ∈ liveRegions σ ↔ ∃ objs, (ρ, objs) ∈ σ.heaps := by
  unfold liveRegions
  simp only [List.mem_toFinset, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨ρ', objs, hmem, rfl⟩
    exact ⟨objs, hmem⟩
  · rintro ⟨objs, hmem⟩
    exact ⟨ρ, objs, hmem, rfl⟩

/-- Helper characterizing `List.find?` on an association list with `Nodup` keys. -/
theorem find?_eq_some_iff_mem {α β : Type} [DecidableEq α]
    {xs : List (α × β)} (hnodup : (xs.map Prod.fst).Nodup) {k : α} {v : β} :
    xs.find? (fun p => p.1 == k) = some (k, v) ↔ (k, v) ∈ xs := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_tl⟩ := hnodup
    simp only [List.find?_cons, List.mem_cons]
    by_cases hk : k' = k
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro hv
        subst hv
        exact Or.inl rfl
      · rintro (heq | hmem)
        · cases heq
          rfl
        · exfalso
          apply hnotmem
          exact List.mem_map.mpr ⟨(k', v), hmem, rfl⟩
    · have hbeq : (k' == k) = false := beq_false_of_ne hk
      rw [hbeq]
      simp only [ih hnodup_tl]
      constructor
      · exact Or.inr
      · rintro (heq | hmem)
        · cases heq
          exact absurd rfl hk
        · exact hmem

/-- For a store with unique region keys, `lookupRegionHeap ρ σ = some objs` iff `(ρ, objs) ∈ σ.heaps`. -/
theorem lookupRegionHeap_eq_some_iff {σ : RStore}
    (hnodup : (σ.heaps.map Prod.fst).Nodup) {ρ : Region} {objs : List HeapObj} :
    lookupRegionHeap ρ σ = some objs ↔ (ρ, objs) ∈ σ.heaps := by
  unfold lookupRegionHeap
  constructor
  · intro h
    cases hfind : σ.heaps.find? (fun p => p.1 == ρ) with
    | none => rw [hfind] at h; cases h
    | some p =>
      rw [hfind] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hkey := List.find?_some hfind
      simp only [beq_iff_eq] at hkey
      rcases p with ⟨ρ', objs'⟩
      simp only at hkey h
      subst hkey; subst h
      exact (find?_eq_some_iff_mem hnodup).mp hfind
  · intro hmem
    have hfind := (find?_eq_some_iff_mem hnodup).mpr hmem
    simp [hfind]

/-- If `ρ ∈ liveRegions σ` and keys are unique, `lookupRegionHeap ρ σ` returns `some objs`. -/
theorem lookupRegionHeap_of_mem_liveRegions {σ : RStore}
    (hnodup : (σ.heaps.map Prod.fst).Nodup) {ρ : Region} (hlive : ρ ∈ liveRegions σ) :
    ∃ objs, lookupRegionHeap ρ σ = some objs := by
  obtain ⟨objs, hmem⟩ := mem_liveRegions_iff.mp hlive
  exact ⟨objs, (lookupRegionHeap_eq_some_iff hnodup).mpr hmem⟩

/-- If `ρ ∉ liveRegions σ`, `lookupRegionHeap ρ σ = none`. -/
theorem lookupRegionHeap_of_not_mem_liveRegions {σ : RStore} {ρ : Region}
    (hdead : ρ ∉ liveRegions σ) : lookupRegionHeap ρ σ = none := by
  unfold lookupRegionHeap
  cases hfind : σ.heaps.find? (fun p => p.1 == ρ) with
  | none => rfl
  | some p =>
    exfalso
    have hmem := List.mem_of_find?_eq_some hfind
    have hkey := List.find?_some hfind
    simp only [beq_iff_eq] at hkey
    apply hdead
    rw [mem_liveRegions_iff]
    exact ⟨p.2, hkey ▸ hmem⟩

/-- `allocRegion` inserts `σ.nextReg` into `liveRegions`. -/
theorem liveRegions_allocRegion (σ : RStore) :
    liveRegions (allocRegion σ).2 = insert σ.nextReg (liveRegions σ) := by
  unfold allocRegion liveRegions
  simp [List.map_cons, List.toFinset_cons]

/-- `deallocRegion ρ` erases `ρ` from `liveRegions`. -/
theorem liveRegions_deallocRegion (ρ : Region) (σ : RStore) :
    liveRegions (deallocRegion ρ σ) = (liveRegions σ).erase ρ := by
  ext r
  simp only [deallocRegion, mem_liveRegions_iff, Finset.mem_erase, List.mem_filter,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨objs, hmem, hne⟩
    exact ⟨hne, objs, hmem⟩
  · rintro ⟨hne, objs, hmem⟩
    exact ⟨objs, hmem, hne⟩

/-- `deallocRegion` preserves `Nodup` of region keys. -/
theorem nodup_deallocRegion {σ : RStore} (ρ : Region)
    (hnodup : (σ.heaps.map Prod.fst).Nodup) :
    ((deallocRegion ρ σ).heaps.map Prod.fst).Nodup := by
  unfold deallocRegion
  have hsub : (σ.heaps.filter (fun p => p.1 != ρ)).Sublist σ.heaps := List.filter_sublist
  exact hnodup.sublist (hsub.map Prod.fst)

/-- Looking up `ρ` after `deallocRegion ρ` always returns `none`. -/
theorem lookupRegionHeap_deallocRegion_self (ρ : Region) (σ : RStore) :
    lookupRegionHeap ρ (deallocRegion ρ σ) = none := by
  apply lookupRegionHeap_of_not_mem_liveRegions
  rw [liveRegions_deallocRegion]
  exact Finset.notMem_erase ρ _

/-- Looking up `ρ' ≠ ρ` after `deallocRegion ρ` is unchanged (under `Nodup` keys). -/
theorem lookupRegionHeap_deallocRegion_ne {σ : RStore} (hnodup : (σ.heaps.map Prod.fst).Nodup)
    {ρ ρ' : Region} (hne : ρ' ≠ ρ) :
    lookupRegionHeap ρ' (deallocRegion ρ σ) = lookupRegionHeap ρ' σ := by
  have hnodup' := nodup_deallocRegion ρ hnodup
  cases h : lookupRegionHeap ρ' σ with
  | none =>
    have hnotlive : ρ' ∉ liveRegions σ := by
      intro hl
      obtain ⟨objs, ho⟩ := lookupRegionHeap_of_mem_liveRegions hnodup hl
      rw [h] at ho; cases ho
    apply lookupRegionHeap_of_not_mem_liveRegions
    rw [liveRegions_deallocRegion]
    exact fun hm => hnotlive (Finset.mem_of_mem_erase hm)
  | some objs =>
    have hmem := (lookupRegionHeap_eq_some_iff hnodup).mp h
    apply (lookupRegionHeap_eq_some_iff hnodup').mpr
    simp only [deallocRegion, List.mem_filter, bne_iff_ne, ne_eq]
    exact ⟨hmem, hne⟩

/-- `insertObjInHeaps` preserves the exact list of region keys. -/
theorem insertObjInHeaps_map_fst {ρ : Region} {obj : HeapObj}
    {heaps heaps' : List (Region × List HeapObj)} {a : Nat}
    (h : insertObjInHeaps ρ obj heaps = some (a, heaps')) :
    heaps'.map Prod.fst = heaps.map Prod.fst := by
  induction heaps generalizing heaps' a with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨ρ', objs⟩
    unfold insertObjInHeaps at h
    by_cases heq : ρ' = ρ
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp [heq]
    · simp only [heq, ↓reduceIte] at h
      cases htl : insertObjInHeaps ρ obj tl with
      | none => rw [htl] at h; cases h
      | some res =>
        rcases res with ⟨a', tl'⟩
        rw [htl] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        simp [ih htl]

/-- `insertObjInHeaps` succeeds iff `ρ` is present as a key in `heaps`, and returns its
exact pre-existing heap length and updated heap list. -/
theorem insertObjInHeaps_of_mem {ρ : Region} {obj : HeapObj}
    {heaps : List (Region × List HeapObj)} {objs : List HeapObj}
    (hnodup : (heaps.map Prod.fst).Nodup)
    (hmem : (ρ, objs) ∈ heaps) :
    ∃ heaps', insertObjInHeaps ρ obj heaps = some (objs.length, heaps') ∧
      (ρ, objs ++ [obj]) ∈ heaps' ∧
      ∀ ρ' objs', ρ' ≠ ρ → ((ρ', objs') ∈ heaps' ↔ (ρ', objs') ∈ heaps) := by
  induction heaps with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨ρ', objs'⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_tl⟩ := hnodup
    simp only [List.mem_cons] at hmem
    by_cases heq : ρ' = ρ
    · subst heq
      have hobjs : objs = objs' := by
        rcases hmem with heq' | htl
        · cases heq'; rfl
        · exfalso
          exact hnotmem (List.mem_map.mpr ⟨(ρ', objs), htl, rfl⟩)
      subst hobjs
      refine ⟨(ρ', objs ++ [obj]) :: tl, ?_, List.mem_cons_self, ?_⟩
      · simp [insertObjInHeaps]
      · intro r os hne
        simp only [List.mem_cons, Prod.mk.injEq, hne, false_and, false_or]
    · have htl : (ρ, objs) ∈ tl := by
        rcases hmem with heq' | htl
        · cases heq'; exact absurd rfl heq
        · exact htl
      obtain ⟨tl', hstep, hmem', hother⟩ := ih hnodup_tl htl
      refine ⟨(ρ', objs') :: tl', ?_, List.mem_cons_of_mem _ hmem', ?_⟩
      · simp [insertObjInHeaps, heq, hstep]
      · intro r os hne
        simp only [List.mem_cons]
        exact or_congr_right (hother r os hne)

/-- If `insertObjInHeaps` succeeds under `Nodup` keys, then the exact heap at `ρ` was extended
by `[obj]` and all other regions are untouched. -/
theorem insertObjInHeaps_spec {ρ : Region} {obj : HeapObj}
    {heaps heaps' : List (Region × List HeapObj)} {a : Nat}
    (hnodup : (heaps.map Prod.fst).Nodup)
    (h : insertObjInHeaps ρ obj heaps = some (a, heaps')) :
    ∃ objs, (ρ, objs) ∈ heaps ∧ a = objs.length ∧ (ρ, objs ++ [obj]) ∈ heaps' ∧
      ∀ ρ' objs', ρ' ≠ ρ → ((ρ', objs') ∈ heaps' ↔ (ρ', objs') ∈ heaps) := by
  induction heaps generalizing heaps' a with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨ρ', objs'⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨_, hnodup_tl⟩ := hnodup
    unfold insertObjInHeaps at h
    by_cases heq : ρ' = ρ
    · subst heq
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨objs', List.mem_cons_self, rfl, List.mem_cons_self, ?_⟩
      intro r os hne
      simp only [List.mem_cons, Prod.mk.injEq, hne, false_and, false_or]
    · simp only [heq, ↓reduceIte] at h
      cases htl : insertObjInHeaps ρ obj tl with
      | none => rw [htl] at h; cases h
      | some res =>
        rcases res with ⟨a', tl'⟩
        rw [htl] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨objs, hmem, ha, hmem', hother⟩ := ih hnodup_tl htl
        refine ⟨objs, List.mem_cons_of_mem _ hmem, ha, List.mem_cons_of_mem _ hmem', ?_⟩
        intro r os hne
        simp only [List.mem_cons]
        exact or_congr_right (hother r os hne)

/-- `allocObj` succeeds on any live region `ρ ∈ liveRegions σ` (with `Nodup` keys). -/
theorem allocObj_of_live {σ : RStore} {ρ : Region} {obj : HeapObj}
    (hnodup : (σ.heaps.map Prod.fst).Nodup)
    (hlive : ρ ∈ liveRegions σ) :
    ∃ a σ', allocObj ρ obj σ = some (a, σ') := by
  obtain ⟨objs, hmem⟩ := mem_liveRegions_iff.mp hlive
  obtain ⟨heaps', hstep, _, _⟩ := insertObjInHeaps_of_mem (obj := obj) hnodup hmem
  exact ⟨objs.length, ⟨σ.nextReg, heaps'⟩, by simp [allocObj, hstep]⟩

/-- `allocObj` fails (`none`) whenever `ρ ∉ liveRegions σ`. -/
theorem allocObj_of_dead {σ : RStore} {ρ : Region} {obj : HeapObj}
    (hdead : ρ ∉ liveRegions σ) :
    allocObj ρ obj σ = none := by
  unfold allocObj
  cases h : insertObjInHeaps ρ obj σ.heaps with
  | none => rfl
  | some res =>
    exfalso
    rcases res with ⟨a, heaps'⟩
    have hkeys : heaps'.map Prod.fst = σ.heaps.map Prod.fst := insertObjInHeaps_map_fst h
    have hmem_key : ∀ heaps₁ heaps₂ a₁,
        insertObjInHeaps ρ obj heaps₁ = some (a₁, heaps₂) → ρ ∈ heaps₁.map Prod.fst := by
      intro heaps₁
      induction heaps₁ with
      | nil => intro _ _ h'; cases h'
      | cons hd tl ih =>
        intro _ _ h'
        rcases hd with ⟨ρ', objs'⟩
        unfold insertObjInHeaps at h'
        by_cases heq : ρ' = ρ
        · subst heq; exact List.mem_cons_self
        · simp only [heq, ↓reduceIte] at h'
          cases htl : insertObjInHeaps ρ obj tl with
          | none => rw [htl] at h'; cases h'
          | some res' =>
            exact List.mem_cons_of_mem _ (ih _ _ htl)
    apply hdead
    unfold liveRegions
    exact List.mem_toFinset.mpr (hmem_key _ _ _ h)

/-- `allocObj` preserves `liveRegions`, `nextReg`, and key uniqueness. -/
theorem allocObj_preserves_live {σ σ' : RStore} {ρ : Region} {obj : HeapObj} {a : Nat}
    (h : allocObj ρ obj σ = some (a, σ')) :
    σ'.nextReg = σ.nextReg ∧ liveRegions σ' = liveRegions σ ∧
      σ'.heaps.map Prod.fst = σ.heaps.map Prod.fst := by
  unfold allocObj at h
  cases hins : insertObjInHeaps ρ obj σ.heaps with
  | none => rw [hins] at h; cases h
  | some res =>
    rcases res with ⟨a', heaps'⟩
    rw [hins] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    have hkeys := insertObjInHeaps_map_fst hins
    refine ⟨rfl, ?_, hkeys⟩
    unfold liveRegions
    rw [hkeys]

/-- `allocObj` writes `obj` at slot `a` in `ρ` and leaves every other slot and region untouched. -/
theorem lookupObj_allocObj_spec {σ σ' : RStore} {ρ : Region} {obj : HeapObj} {a : Nat}
    (hnodup : (σ.heaps.map Prod.fst).Nodup)
    (h : allocObj ρ obj σ = some (a, σ')) :
    lookupObj ρ a σ = none ∧
    lookupObj ρ a σ' = some obj ∧
    (∀ ρ' a', ¬ (ρ' = ρ ∧ a' = a) → lookupObj ρ' a' σ' = lookupObj ρ' a' σ) := by
  have ⟨_, _, hkeys⟩ := allocObj_preserves_live h
  have hnodup' : (σ'.heaps.map Prod.fst).Nodup := hkeys ▸ hnodup
  unfold allocObj at h
  cases hins : insertObjInHeaps ρ obj σ.heaps with
  | none => rw [hins] at h; cases h
  | some res =>
    rcases res with ⟨a₀, heaps'⟩
    rw [hins] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨objs, hmem, rfl, hmem', hother⟩ := insertObjInHeaps_spec hnodup hins
    have hlkp : lookupRegionHeap ρ σ = some objs :=
      (lookupRegionHeap_eq_some_iff hnodup).mpr hmem
    have hlkp' : lookupRegionHeap ρ ⟨σ.nextReg, heaps'⟩ = some (objs ++ [obj]) :=
      (lookupRegionHeap_eq_some_iff hnodup').mpr hmem'
    refine ⟨?_, ?_, ?_⟩
    · simp [lookupObj, hlkp]
    · simp [lookupObj, hlkp']
    · intro ρ' a' hne
      by_cases hρ : ρ' = ρ
      · subst hρ
        have ha : a' ≠ objs.length := fun h' => hne ⟨rfl, h'⟩
        simp only [lookupObj, hlkp, hlkp']
        by_cases hlt : a' < objs.length
        · rw [List.getElem?_append_left hlt]
        · have hge : objs.length < a' := by omega
          have h1 : (objs ++ [obj])[a']? = none :=
            List.getElem?_eq_none (by simp; omega)
          have h2 : objs[a']? = none :=
            List.getElem?_eq_none (by omega)
          rw [h1, h2]
      · have hreg : lookupRegionHeap ρ' ⟨σ.nextReg, heaps'⟩ = lookupRegionHeap ρ' σ := by
          cases ho : lookupRegionHeap ρ' σ with
          | none =>
            have hdead : ρ' ∉ liveRegions σ := by
              intro hl
              obtain ⟨os, hos⟩ := lookupRegionHeap_of_mem_liveRegions hnodup hl
              rw [ho] at hos; cases hos
            apply lookupRegionHeap_of_not_mem_liveRegions
            intro hl'
            apply hdead
            unfold liveRegions at hl' ⊢
            simpa [hkeys] using hl'
          | some os =>
            have hm := (lookupRegionHeap_eq_some_iff hnodup).mp ho
            exact (lookupRegionHeap_eq_some_iff hnodup').mpr ((hother ρ' os hρ).mpr hm)
        simp [lookupObj, hreg]

/-! ## Section 2: Explicit Faulting Small-Step Semantics (`FaultKind`, `Config`, `RStep`) -/

/-- Loud runtime fault tags distinguishing region dangling-pointer errors from type errors. -/
inductive FaultKind where
  | danglingAlloc (ρ : Region)
  | danglingDeref (ρ : Region) (a : Nat)
  | danglingApp (ρ : Region) (a : Nat)
  | typeError
  deriving DecidableEq, Repr

/-- Predicate identifying the three dangling-pointer / dead-region fault kinds. -/
def FaultKind.isDangling : FaultKind → Prop
  | .danglingAlloc _ => True
  | .danglingDeref _ _ => True
  | .danglingApp _ _ => True
  | .typeError => False

/-- Runtime machine configuration: either a running pair `ok e σ` or an explicit fault
`fault k`. -/
inductive Config where
  | ok (e : RExpr) (σ : RStore)
  | fault (k : FaultKind)
  deriving DecidableEq

/-- Small-step call-by-value operational semantics `RStep c c'` with explicit region
allocation, deterministic region deallocation on `inRegion` exit, and loud transitions to
`Config.fault` on any access to a deallocated or unallocated region (or runtime type tag
mismatch). -/
inductive RStep : Config → Config → Prop where
  -- Closure allocation (`lamAt`) into a live region, or loud `danglingAlloc` fault:
  | lamAlloc {ρ a body σ σ'} :
      allocObj ρ (.closVal body) σ = some (a, σ') →
      RStep (.ok (.lamAt (.fvar ρ) body) σ) (.ok (.loc ρ a) σ')
  | lamAllocFault {ρ body σ} :
      allocObj ρ (.closVal body) σ = none →
      RStep (.ok (.lamAt (.fvar ρ) body) σ) (.fault (.danglingAlloc ρ))
  -- Pair evaluation & allocation (`pairAt`):
  | pairCongL {r e₁ e₁' e₂ σ σ'} :
      RStep (.ok e₁ σ) (.ok e₁' σ') →
      RStep (.ok (.pairAt r e₁ e₂) σ) (.ok (.pairAt r e₁' e₂) σ')
  | pairCongLFault {r e₁ e₂ σ k} :
      RStep (.ok e₁ σ) (.fault k) →
      RStep (.ok (.pairAt r e₁ e₂) σ) (.fault k)
  | pairCongR {r v₁ e₂ e₂' σ σ'} :
      IsVal v₁ →
      RStep (.ok e₂ σ) (.ok e₂' σ') →
      RStep (.ok (.pairAt r v₁ e₂) σ) (.ok (.pairAt r v₁ e₂') σ')
  | pairCongRFault {r v₁ e₂ σ k} :
      IsVal v₁ →
      RStep (.ok e₂ σ) (.fault k) →
      RStep (.ok (.pairAt r v₁ e₂) σ) (.fault k)
  | pairAlloc {ρ a v₁ v₂ σ σ'} :
      IsVal v₁ →
      IsVal v₂ →
      allocObj ρ (.pairVal v₁ v₂) σ = some (a, σ') →
      RStep (.ok (.pairAt (.fvar ρ) v₁ v₂) σ) (.ok (.loc ρ a) σ')
  | pairAllocFault {ρ v₁ v₂ σ} :
      IsVal v₁ →
      IsVal v₂ →
      allocObj ρ (.pairVal v₁ v₂) σ = none →
      RStep (.ok (.pairAt (.fvar ρ) v₁ v₂) σ) (.fault (.danglingAlloc ρ))
  -- First projection (`fst`):
  | fstCong {e e' σ σ'} :
      RStep (.ok e σ) (.ok e' σ') →
      RStep (.ok (.fst e) σ) (.ok (.fst e') σ')
  | fstCongFault {e σ k} :
      RStep (.ok e σ) (.fault k) →
      RStep (.ok (.fst e) σ) (.fault k)
  | fstProj {ρ a v₁ v₂ σ} :
      lookupObj ρ a σ = some (.pairVal v₁ v₂) →
      RStep (.ok (.fst (.loc ρ a)) σ) (.ok v₁ σ)
  | fstDanglingFault {ρ a σ} :
      lookupObj ρ a σ = none →
      RStep (.ok (.fst (.loc ρ a)) σ) (.fault (.danglingDeref ρ a))
  | fstWrongObjFault {ρ a body σ} :
      lookupObj ρ a σ = some (.closVal body) →
      RStep (.ok (.fst (.loc ρ a)) σ) (.fault .typeError)
  | fstNotLocFault {v σ} :
      IsVal v →
      (∀ ρ a, v ≠ .loc ρ a) →
      RStep (.ok (.fst v) σ) (.fault .typeError)
  -- Second projection (`snd`):
  | sndCong {e e' σ σ'} :
      RStep (.ok e σ) (.ok e' σ') →
      RStep (.ok (.snd e) σ) (.ok (.snd e') σ')
  | sndCongFault {e σ k} :
      RStep (.ok e σ) (.fault k) →
      RStep (.ok (.snd e) σ) (.fault k)
  | sndProj {ρ a v₁ v₂ σ} :
      lookupObj ρ a σ = some (.pairVal v₁ v₂) →
      RStep (.ok (.snd (.loc ρ a)) σ) (.ok v₂ σ)
  | sndDanglingFault {ρ a σ} :
      lookupObj ρ a σ = none →
      RStep (.ok (.snd (.loc ρ a)) σ) (.fault (.danglingDeref ρ a))
  | sndWrongObjFault {ρ a body σ} :
      lookupObj ρ a σ = some (.closVal body) →
      RStep (.ok (.snd (.loc ρ a)) σ) (.fault .typeError)
  | sndNotLocFault {v σ} :
      IsVal v →
      (∀ ρ a, v ≠ .loc ρ a) →
      RStep (.ok (.snd v) σ) (.fault .typeError)
  -- Closure application (`app`):
  | appCongL {e₁ e₁' e₂ σ σ'} :
      RStep (.ok e₁ σ) (.ok e₁' σ') →
      RStep (.ok (.app e₁ e₂) σ) (.ok (.app e₁' e₂) σ')
  | appCongLFault {e₁ e₂ σ k} :
      RStep (.ok e₁ σ) (.fault k) →
      RStep (.ok (.app e₁ e₂) σ) (.fault k)
  | appCongR {v₁ e₂ e₂' σ σ'} :
      IsVal v₁ →
      RStep (.ok e₂ σ) (.ok e₂' σ') →
      RStep (.ok (.app v₁ e₂) σ) (.ok (.app v₁ e₂') σ')
  | appCongRFault {v₁ e₂ σ k} :
      IsVal v₁ →
      RStep (.ok e₂ σ) (.fault k) →
      RStep (.ok (.app v₁ e₂) σ) (.fault k)
  | appBeta {ρ a body v₂ σ} :
      IsVal v₂ →
      lookupObj ρ a σ = some (.closVal body) →
      RStep (.ok (.app (.loc ρ a) v₂) σ) (.ok (substTerm0 v₂ body) σ)
  | appDanglingFault {ρ a v₂ σ} :
      IsVal v₂ →
      lookupObj ρ a σ = none →
      RStep (.ok (.app (.loc ρ a) v₂) σ) (.fault (.danglingApp ρ a))
  | appWrongObjFault {ρ a v₁ v₂ varg σ} :
      IsVal varg →
      lookupObj ρ a σ = some (.pairVal v₁ v₂) →
      RStep (.ok (.app (.loc ρ a) varg) σ) (.fault .typeError)
  | appNotLocFault {v₁ v₂ σ} :
      IsVal v₁ →
      IsVal v₂ →
      (∀ ρ a, v₁ ≠ .loc ρ a) →
      RStep (.ok (.app v₁ v₂) σ) (.fault .typeError)
  -- Region allocation (`letregion`) and deterministic stack-frame exit (`inRegion`):
  | letregionEnter {e σ} :
      RStep (.ok (.letregion e) σ)
        (.ok (.inRegion σ.nextReg (openRegExpr 0 σ.nextReg e)) (allocRegion σ).2)
  | inRegionCong {ρ e e' σ σ'} :
      RStep (.ok e σ) (.ok e' σ') →
      RStep (.ok (.inRegion ρ e) σ) (.ok (.inRegion ρ e') σ')
  | inRegionCongFault {ρ e σ k} :
      RStep (.ok e σ) (.fault k) →
      RStep (.ok (.inRegion ρ e) σ) (.fault k)
  | inRegionExit {ρ v σ} :
      IsVal v →
      RStep (.ok (.inRegion ρ v) σ) (.ok v (deallocRegion ρ σ))
  -- Region polymorphism application (`rapp`):
  | rappCong {e e' r σ σ'} :
      RStep (.ok e σ) (.ok e' σ') →
      RStep (.ok (.rapp e r) σ) (.ok (.rapp e' r) σ')
  | rappCongFault {e r σ k} :
      RStep (.ok e σ) (.fault k) →
      RStep (.ok (.rapp e r) σ) (.fault k)
  | rappBeta {body ρ σ} :
      RStep (.ok (.rapp (.rabs body) (.fvar ρ)) σ) (.ok (openRegExpr 0 ρ body) σ)
  | rappNotRabsFault {v r σ} :
      IsVal v →
      (∀ body, v ≠ .rabs body) →
      RStep (.ok (.rapp v r) σ) (.fault .typeError)

/-- Reflexive-transitive closure of `RStep`. -/
inductive RStepStar : Config → Config → Prop where
  | refl (c : Config) : RStepStar c c
  | step {c₁ c₂ c₃ : Config} : RStep c₁ c₂ → RStepStar c₂ c₃ → RStepStar c₁ c₃

/-- Transitivity of `RStepStar`. -/
theorem rstepStar_trans {c₁ c₂ c₃ : Config}
    (h₁ : RStepStar c₁ c₂) (h₂ : RStepStar c₂ c₃) : RStepStar c₁ c₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Helper: `.loc ρ a` is always a value. -/
theorem isVal_loc (ρ : Region) (a : Nat) : IsVal (.loc ρ a) := rfl

/-- Helper: `.rabs body` is always a value. -/
theorem isVal_rabs (body : RExpr) : IsVal (.rabs body) := rfl

/-- Values never take an `RStep`. -/
theorem not_rstep_of_isVal {v : RExpr} {σ : RStore} {c : Config}
    (hv : IsVal v) (hs : RStep (.ok v σ) c) : False := by
  cases hs <;> simp [IsVal, isValBool] at hv

/-- Fault configurations never take an `RStep`. -/
theorem not_rstep_of_fault {k : FaultKind} {c : Config} (hs : RStep (.fault k) c) : False := by
  cases hs

/-- `RStep` is deterministic: every configuration has at most one successor. -/
theorem rstep_deterministic {c c₁ c₂ : Config} (h₁ : RStep c c₁) (h₂ : RStep c c₂) :
    c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | lamAlloc ha =>
    cases h₂ with
    | lamAlloc ha' => rw [ha] at ha'; cases ha'; rfl
    | lamAllocFault ha' => rw [ha] at ha'; cases ha'
  | lamAllocFault ha =>
    cases h₂ with
    | lamAlloc ha' => rw [ha] at ha'; cases ha'
    | lamAllocFault _ => rfl
  | pairCongL hs₁ ih =>
    cases h₂ with
    | pairCongL hs₂ => cases ih hs₂; rfl
    | pairCongLFault hs₂ => cases ih hs₂
    | pairCongR hv _ | pairCongRFault hv _ | pairAlloc hv _ _ | pairAllocFault hv _ _ =>
      exact False.elim (not_rstep_of_isVal hv hs₁)
  | pairCongLFault hs₁ ih =>
    cases h₂ with
    | pairCongL hs₂ => cases ih hs₂
    | pairCongLFault hs₂ => exact ih hs₂
    | pairCongR hv _ | pairCongRFault hv _ | pairAlloc hv _ _ | pairAllocFault hv _ _ =>
      exact False.elim (not_rstep_of_isVal hv hs₁)
  | pairCongR hv₁ hs₁ ih =>
    cases h₂ with
    | pairCongL hs₂ | pairCongLFault hs₂ => exact False.elim (not_rstep_of_isVal hv₁ hs₂)
    | pairCongR _ hs₂ => cases ih hs₂; rfl
    | pairCongRFault _ hs₂ => cases ih hs₂
    | pairAlloc _ hv₂ _ | pairAllocFault _ hv₂ _ => exact False.elim (not_rstep_of_isVal hv₂ hs₁)
  | pairCongRFault hv₁ hs₁ ih =>
    cases h₂ with
    | pairCongL hs₂ | pairCongLFault hs₂ => exact False.elim (not_rstep_of_isVal hv₁ hs₂)
    | pairCongR _ hs₂ => cases ih hs₂
    | pairCongRFault _ hs₂ => exact ih hs₂
    | pairAlloc _ hv₂ _ | pairAllocFault _ hv₂ _ => exact False.elim (not_rstep_of_isVal hv₂ hs₁)
  | pairAlloc hv₁ hv₂ ha =>
    cases h₂ with
    | pairCongL hs₂ | pairCongLFault hs₂ => exact False.elim (not_rstep_of_isVal hv₁ hs₂)
    | pairCongR _ hs₂ | pairCongRFault _ hs₂ => exact False.elim (not_rstep_of_isVal hv₂ hs₂)
    | pairAlloc _ _ ha' => rw [ha] at ha'; cases ha'; rfl
    | pairAllocFault _ _ ha' => rw [ha] at ha'; cases ha'
  | pairAllocFault hv₁ hv₂ ha =>
    cases h₂ with
    | pairCongL hs₂ | pairCongLFault hs₂ => exact False.elim (not_rstep_of_isVal hv₁ hs₂)
    | pairCongR _ hs₂ | pairCongRFault _ hs₂ => exact False.elim (not_rstep_of_isVal hv₂ hs₂)
    | pairAlloc _ _ ha' => rw [ha] at ha'; cases ha'
    | pairAllocFault _ _ _ => rfl
  | fstCong hs₁ ih =>
    cases h₂ with
    | fstCong hs₂ => cases ih hs₂; rfl
    | fstCongFault hs₂ => cases ih hs₂
    | fstProj _ | fstDanglingFault _ | fstWrongObjFault _ =>
      exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₁)
    | fstNotLocFault hv _ => exact False.elim (not_rstep_of_isVal hv hs₁)
  | fstCongFault hs₁ ih =>
    cases h₂ with
    | fstCong hs₂ => cases ih hs₂
    | fstCongFault hs₂ => exact ih hs₂
    | fstProj _ | fstDanglingFault _ | fstWrongObjFault _ =>
      exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₁)
    | fstNotLocFault hv _ => exact False.elim (not_rstep_of_isVal hv hs₁)
  | fstProj hl =>
    cases h₂ with
    | fstCong hs₂ | fstCongFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₂)
    | fstProj hl' => rw [hl] at hl'; cases hl'; rfl
    | fstDanglingFault hl' | fstWrongObjFault hl' => rw [hl] at hl'; cases hl'
    | fstNotLocFault _ hne => exact False.elim (hne _ _ rfl)
  | fstDanglingFault hl =>
    cases h₂ with
    | fstCong hs₂ | fstCongFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₂)
    | fstProj hl' | fstWrongObjFault hl' => rw [hl] at hl'; cases hl'
    | fstDanglingFault _ => rfl
    | fstNotLocFault _ hne => exact False.elim (hne _ _ rfl)
  | fstWrongObjFault hl =>
    cases h₂ with
    | fstCong hs₂ | fstCongFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₂)
    | fstProj hl' | fstDanglingFault hl' => rw [hl] at hl'; cases hl'
    | fstWrongObjFault _ => rfl
    | fstNotLocFault _ hne => exact False.elim (hne _ _ rfl)
  | fstNotLocFault hv hne =>
    cases h₂ with
    | fstCong hs₂ | fstCongFault hs₂ => exact False.elim (not_rstep_of_isVal hv hs₂)
    | fstProj _ | fstDanglingFault _ | fstWrongObjFault _ => exact False.elim (hne _ _ rfl)
    | fstNotLocFault _ _ => rfl
  | sndCong hs₁ ih =>
    cases h₂ with
    | sndCong hs₂ => cases ih hs₂; rfl
    | sndCongFault hs₂ => cases ih hs₂
    | sndProj _ | sndDanglingFault _ | sndWrongObjFault _ =>
      exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₁)
    | sndNotLocFault hv _ => exact False.elim (not_rstep_of_isVal hv hs₁)
  | sndCongFault hs₁ ih =>
    cases h₂ with
    | sndCong hs₂ => cases ih hs₂
    | sndCongFault hs₂ => exact ih hs₂
    | sndProj _ | sndDanglingFault _ | sndWrongObjFault _ =>
      exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₁)
    | sndNotLocFault hv _ => exact False.elim (not_rstep_of_isVal hv hs₁)
  | sndProj hl =>
    cases h₂ with
    | sndCong hs₂ | sndCongFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₂)
    | sndProj hl' => rw [hl] at hl'; cases hl'; rfl
    | sndDanglingFault hl' | sndWrongObjFault hl' => rw [hl] at hl'; cases hl'
    | sndNotLocFault _ hne => exact False.elim (hne _ _ rfl)
  | sndDanglingFault hl =>
    cases h₂ with
    | sndCong hs₂ | sndCongFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₂)
    | sndProj hl' | sndWrongObjFault hl' => rw [hl] at hl'; cases hl'
    | sndDanglingFault _ => rfl
    | sndNotLocFault _ hne => exact False.elim (hne _ _ rfl)
  | sndWrongObjFault hl =>
    cases h₂ with
    | sndCong hs₂ | sndCongFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₂)
    | sndProj hl' | sndDanglingFault hl' => rw [hl] at hl'; cases hl'
    | sndWrongObjFault _ => rfl
    | sndNotLocFault _ hne => exact False.elim (hne _ _ rfl)
  | sndNotLocFault hv hne =>
    cases h₂ with
    | sndCong hs₂ | sndCongFault hs₂ => exact False.elim (not_rstep_of_isVal hv hs₂)
    | sndProj _ | sndDanglingFault _ | sndWrongObjFault _ => exact False.elim (hne _ _ rfl)
    | sndNotLocFault _ _ => rfl
  | appCongL hs₁ ih =>
    cases h₂ with
    | appCongL hs₂ => cases ih hs₂; rfl
    | appCongLFault hs₂ => cases ih hs₂
    | appCongR hv _ | appCongRFault hv _ | appNotLocFault hv _ _ =>
      exact False.elim (not_rstep_of_isVal hv hs₁)
    | appBeta _ _ | appDanglingFault _ _ | appWrongObjFault _ _ =>
      exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₁)
  | appCongLFault hs₁ ih =>
    cases h₂ with
    | appCongL hs₂ => cases ih hs₂
    | appCongLFault hs₂ => exact ih hs₂
    | appCongR hv _ | appCongRFault hv _ | appNotLocFault hv _ _ =>
      exact False.elim (not_rstep_of_isVal hv hs₁)
    | appBeta _ _ | appDanglingFault _ _ | appWrongObjFault _ _ =>
      exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₁)
  | appCongR hv₁ hs₁ ih =>
    cases h₂ with
    | appCongL hs₂ | appCongLFault hs₂ => exact False.elim (not_rstep_of_isVal hv₁ hs₂)
    | appCongR _ hs₂ => cases ih hs₂; rfl
    | appCongRFault _ hs₂ => cases ih hs₂
    | appBeta hv₂ _ | appDanglingFault hv₂ _ | appWrongObjFault hv₂ _ | appNotLocFault _ hv₂ _ =>
      exact False.elim (not_rstep_of_isVal hv₂ hs₁)
  | appCongRFault hv₁ hs₁ ih =>
    cases h₂ with
    | appCongL hs₂ | appCongLFault hs₂ => exact False.elim (not_rstep_of_isVal hv₁ hs₂)
    | appCongR _ hs₂ => cases ih hs₂
    | appCongRFault _ hs₂ => exact ih hs₂
    | appBeta hv₂ _ | appDanglingFault hv₂ _ | appWrongObjFault hv₂ _ | appNotLocFault _ hv₂ _ =>
      exact False.elim (not_rstep_of_isVal hv₂ hs₁)
  | appBeta hv₂ hl =>
    cases h₂ with
    | appCongL hs₂ | appCongLFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₂)
    | appCongR _ hs₂ | appCongRFault _ hs₂ => exact False.elim (not_rstep_of_isVal hv₂ hs₂)
    | appBeta _ hl' => rw [hl] at hl'; cases hl'; rfl
    | appDanglingFault _ hl' | appWrongObjFault _ hl' => rw [hl] at hl'; cases hl'
    | appNotLocFault _ _ hne => exact False.elim (hne _ _ rfl)
  | appDanglingFault hv₂ hl =>
    cases h₂ with
    | appCongL hs₂ | appCongLFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₂)
    | appCongR _ hs₂ | appCongRFault _ hs₂ => exact False.elim (not_rstep_of_isVal hv₂ hs₂)
    | appBeta _ hl' | appWrongObjFault _ hl' => rw [hl] at hl'; cases hl'
    | appDanglingFault _ _ => rfl
    | appNotLocFault _ _ hne => exact False.elim (hne _ _ rfl)
  | appWrongObjFault hv₂ hl =>
    cases h₂ with
    | appCongL hs₂ | appCongLFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_loc _ _) hs₂)
    | appCongR _ hs₂ | appCongRFault _ hs₂ => exact False.elim (not_rstep_of_isVal hv₂ hs₂)
    | appBeta _ hl' | appDanglingFault _ hl' => rw [hl] at hl'; cases hl'
    | appWrongObjFault _ _ => rfl
    | appNotLocFault _ _ hne => exact False.elim (hne _ _ rfl)
  | appNotLocFault hv₁ hv₂ hne =>
    cases h₂ with
    | appCongL hs₂ | appCongLFault hs₂ => exact False.elim (not_rstep_of_isVal hv₁ hs₂)
    | appCongR _ hs₂ | appCongRFault _ hs₂ => exact False.elim (not_rstep_of_isVal hv₂ hs₂)
    | appBeta _ _ | appDanglingFault _ _ | appWrongObjFault _ _ => exact False.elim (hne _ _ rfl)
    | appNotLocFault _ _ _ => rfl
  | letregionEnter =>
    cases h₂; rfl
  | inRegionCong hs₁ ih =>
    cases h₂ with
    | inRegionCong hs₂ => cases ih hs₂; rfl
    | inRegionCongFault hs₂ => cases ih hs₂
    | inRegionExit hv => exact False.elim (not_rstep_of_isVal hv hs₁)
  | inRegionCongFault hs₁ ih =>
    cases h₂ with
    | inRegionCong hs₂ => cases ih hs₂
    | inRegionCongFault hs₂ => exact ih hs₂
    | inRegionExit hv => exact False.elim (not_rstep_of_isVal hv hs₁)
  | inRegionExit hv =>
    cases h₂ with
    | inRegionCong hs₂ | inRegionCongFault hs₂ => exact False.elim (not_rstep_of_isVal hv hs₂)
    | inRegionExit _ => rfl
  | rappCong hs₁ ih =>
    cases h₂ with
    | rappCong hs₂ => cases ih hs₂; rfl
    | rappCongFault hs₂ => cases ih hs₂
    | rappBeta => exact False.elim (not_rstep_of_isVal (isVal_rabs _) hs₁)
    | rappNotRabsFault hv _ => exact False.elim (not_rstep_of_isVal hv hs₁)
  | rappCongFault hs₁ ih =>
    cases h₂ with
    | rappCong hs₂ => cases ih hs₂
    | rappCongFault hs₂ => exact ih hs₂
    | rappBeta => exact False.elim (not_rstep_of_isVal (isVal_rabs _) hs₁)
    | rappNotRabsFault hv _ => exact False.elim (not_rstep_of_isVal hv hs₁)
  | rappBeta =>
    cases h₂ with
    | rappCong hs₂ | rappCongFault hs₂ => exact False.elim (not_rstep_of_isVal (isVal_rabs _) hs₂)
    | rappBeta => rfl
    | rappNotRabsFault _ hne => exact False.elim (hne _ rfl)
  | rappNotRabsFault hv hne =>
    cases h₂ with
    | rappCong hs₂ | rappCongFault hs₂ => exact False.elim (not_rstep_of_isVal hv hs₂)
    | rappBeta => exact False.elim (hne _ rfl)
    | rappNotRabsFault _ _ => rfl

/-! ## Section 3: Computable Single-Step Evaluator (`stepDet`, `evalFuel`) & Soundness -/

/-- Structurally recursive computable single-step evaluator matching `RStep` (`none` iff `e` is
a value or malformed/stuck without a matching rule). -/
def stepDetExpr : RExpr → RStore → Option Config
  | .intLit _, _ => none
  | .var _, _ => none
  | .loc _ _, _ => none
  | .rabs _, _ => none
  | .lamAt (.fvar ρ) body, σ =>
    match allocObj ρ (.closVal body) σ with
    | some (a, σ') => some (.ok (.loc ρ a) σ')
    | none => some (.fault (.danglingAlloc ρ))
  | .lamAt (.bvar _) _, _ => none
  | .pairAt r e₁ e₂, σ =>
    if isValBool e₁ then
      if isValBool e₂ then
        match r with
        | .fvar ρ =>
          match allocObj ρ (.pairVal e₁ e₂) σ with
          | some (a, σ') => some (.ok (.loc ρ a) σ')
          | none => some (.fault (.danglingAlloc ρ))
        | .bvar _ => none
      else
        match stepDetExpr e₂ σ with
        | some (.ok e₂' σ') => some (.ok (.pairAt r e₁ e₂') σ')
        | some (.fault k) => some (.fault k)
        | none => none
    else
      match stepDetExpr e₁ σ with
      | some (.ok e₁' σ') => some (.ok (.pairAt r e₁' e₂) σ')
      | some (.fault k) => some (.fault k)
      | none => none
  | .fst e, σ =>
    if isValBool e then
      match e with
      | .loc ρ a =>
        match lookupObj ρ a σ with
        | some (.pairVal v₁ _) => some (.ok v₁ σ)
        | some (.closVal _) => some (.fault .typeError)
        | none => some (.fault (.danglingDeref ρ a))
      | _ => some (.fault .typeError)
    else
      match stepDetExpr e σ with
      | some (.ok e' σ') => some (.ok (.fst e') σ')
      | some (.fault k) => some (.fault k)
      | none => none
  | .snd e, σ =>
    if isValBool e then
      match e with
      | .loc ρ a =>
        match lookupObj ρ a σ with
        | some (.pairVal _ v₂) => some (.ok v₂ σ)
        | some (.closVal _) => some (.fault .typeError)
        | none => some (.fault (.danglingDeref ρ a))
      | _ => some (.fault .typeError)
    else
      match stepDetExpr e σ with
      | some (.ok e' σ') => some (.ok (.snd e') σ')
      | some (.fault k) => some (.fault k)
      | none => none
  | .app e₁ e₂, σ =>
    if isValBool e₁ then
      if isValBool e₂ then
        match e₁ with
        | .loc ρ a =>
          match lookupObj ρ a σ with
          | some (.closVal body) => some (.ok (substTerm0 e₂ body) σ)
          | some (.pairVal _ _) => some (.fault .typeError)
          | none => some (.fault (.danglingApp ρ a))
        | _ => some (.fault .typeError)
      else
        match stepDetExpr e₂ σ with
        | some (.ok e₂' σ') => some (.ok (.app e₁ e₂') σ')
        | some (.fault k) => some (.fault k)
        | none => none
    else
      match stepDetExpr e₁ σ with
      | some (.ok e₁' σ') => some (.ok (.app e₁' e₂) σ')
      | some (.fault k) => some (.fault k)
      | none => none
  | .letregion e, σ =>
    some (.ok (.inRegion σ.nextReg (openRegExpr 0 σ.nextReg e)) (allocRegion σ).2)
  | .inRegion ρ e, σ =>
    if isValBool e then
      some (.ok e (deallocRegion ρ σ))
    else
      match stepDetExpr e σ with
      | some (.ok e' σ') => some (.ok (.inRegion ρ e') σ')
      | some (.fault k) => some (.fault k)
      | none => none
  | .rapp e r, σ =>
    if isValBool e then
      match e, r with
      | .rabs body, .fvar ρ => some (.ok (openRegExpr 0 ρ body) σ)
      | .rabs _, .bvar _ => none
      | _, _ => some (.fault .typeError)
    else
      match stepDetExpr e σ with
      | some (.ok e' σ') => some (.ok (.rapp e' r) σ')
      | some (.fault k) => some (.fault k)
      | none => none

/-- Single-step evaluator on `Config`. -/
def stepDet : Config → Option Config
  | .ok e σ => stepDetExpr e σ
  | .fault _ => none

/-- Fuel-bounded multi-step evaluator stopping as soon as `stepDet` returns `none`. -/
def evalFuel : Nat → Config → Config
  | 0, c => c
  | n + 1, c =>
    match stepDet c with
    | none => c
    | some c' => evalFuel n c'

/-- **Soundness of `stepDetExpr`:** every `some c'` produced by `stepDetExpr e σ` is a genuine
`RStep (.ok e σ) c'`. -/
theorem stepDetExpr_sound {e : RExpr} {σ : RStore} {c' : Config}
    (h : stepDetExpr e σ = some c') : RStep (.ok e σ) c' := by
  induction e generalizing σ c' with
  | intLit _ | var _ | loc _ _ | rabs _ => cases h
  | lamAt r body _ =>
    cases r with
    | bvar _ => cases h
    | fvar ρ =>
      simp only [stepDetExpr] at h
      cases ha : allocObj ρ (.closVal body) σ with
      | none =>
        simp only [ha, Option.some.injEq] at h
        subst h; exact .lamAllocFault ha
      | some res =>
        rcases res with ⟨a, σ'⟩
        simp only [ha, Option.some.injEq] at h
        subst h; exact .lamAlloc ha
  | pairAt r e₁ e₂ ih₁ ih₂ =>
    simp only [stepDetExpr] at h
    by_cases hv₁ : isValBool e₁ = true
    · simp only [hv₁, ↓reduceIte] at h
      by_cases hv₂ : isValBool e₂ = true
      · simp only [hv₂, ↓reduceIte] at h
        cases r with
        | bvar _ => simp at h
        | fvar ρ =>
          simp only at h
          cases ha : allocObj ρ (.pairVal e₁ e₂) σ with
          | none =>
            simp only [ha, Option.some.injEq] at h
            subst h; exact .pairAllocFault hv₁ hv₂ ha
          | some res =>
            rcases res with ⟨a, σ'⟩
            simp only [ha, Option.some.injEq] at h
            subst h; exact .pairAlloc hv₁ hv₂ ha
      · simp only [hv₂, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepDetExpr e₂ σ with
        | none => simp [hs] at h
        | some res =>
          cases res with
          | ok e₂' σ' =>
            simp only [hs, Option.some.injEq] at h
            subst h; exact .pairCongR hv₁ (ih₂ hs)
          | fault k =>
            simp only [hs, Option.some.injEq] at h
            subst h; exact .pairCongRFault hv₁ (ih₂ hs)
    · simp only [hv₁, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : stepDetExpr e₁ σ with
      | none => simp [hs] at h
      | some res =>
        cases res with
        | ok e₁' σ' =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .pairCongL (ih₁ hs)
        | fault k =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .pairCongLFault (ih₁ hs)
  | fst e ih =>
    simp only [stepDetExpr] at h
    by_cases hv : isValBool e = true
    · simp only [hv, ↓reduceIte] at h
      cases e with
      | loc ρ a =>
        simp only at h
        cases hl : lookupObj ρ a σ with
        | none =>
          simp only [hl, Option.some.injEq] at h
          subst h; exact .fstDanglingFault hl
        | some obj =>
          cases obj with
          | pairVal v₁ v₂ =>
            simp only [hl, Option.some.injEq] at h
            subst h; exact .fstProj hl
          | closVal body =>
            simp only [hl, Option.some.injEq] at h
            subst h; exact .fstWrongObjFault hl
      | intLit _ =>
        simp only [Option.some.injEq] at h
        subst h; exact .fstNotLocFault hv (fun _ _ h' => by cases h')
      | rabs _ =>
        simp only [Option.some.injEq] at h
        subst h; exact .fstNotLocFault hv (fun _ _ h' => by cases h')
      | _ => simp [isValBool] at hv
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : stepDetExpr e σ with
      | none => simp [hs] at h
      | some res =>
        cases res with
        | ok e' σ' =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .fstCong (ih hs)
        | fault k =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .fstCongFault (ih hs)
  | snd e ih =>
    simp only [stepDetExpr] at h
    by_cases hv : isValBool e = true
    · simp only [hv, ↓reduceIte] at h
      cases e with
      | loc ρ a =>
        simp only at h
        cases hl : lookupObj ρ a σ with
        | none =>
          simp only [hl, Option.some.injEq] at h
          subst h; exact .sndDanglingFault hl
        | some obj =>
          cases obj with
          | pairVal v₁ v₂ =>
            simp only [hl, Option.some.injEq] at h
            subst h; exact .sndProj hl
          | closVal body =>
            simp only [hl, Option.some.injEq] at h
            subst h; exact .sndWrongObjFault hl
      | intLit _ =>
        simp only [Option.some.injEq] at h
        subst h; exact .sndNotLocFault hv (fun _ _ h' => by cases h')
      | rabs _ =>
        simp only [Option.some.injEq] at h
        subst h; exact .sndNotLocFault hv (fun _ _ h' => by cases h')
      | _ => simp [isValBool] at hv
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : stepDetExpr e σ with
      | none => simp [hs] at h
      | some res =>
        cases res with
        | ok e' σ' =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .sndCong (ih hs)
        | fault k =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .sndCongFault (ih hs)
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [stepDetExpr] at h
    by_cases hv₁ : isValBool e₁ = true
    · simp only [hv₁, ↓reduceIte] at h
      by_cases hv₂ : isValBool e₂ = true
      · simp only [hv₂, ↓reduceIte] at h
        cases e₁ with
        | loc ρ a =>
          simp only at h
          cases hl : lookupObj ρ a σ with
          | none =>
            simp only [hl, Option.some.injEq] at h
            subst h; exact .appDanglingFault hv₂ hl
          | some obj =>
            cases obj with
            | closVal body =>
              simp only [hl, Option.some.injEq] at h
              subst h; exact .appBeta hv₂ hl
            | pairVal v₁ v₂ =>
              simp only [hl, Option.some.injEq] at h
              subst h; exact .appWrongObjFault hv₂ hl
        | intLit _ =>
          simp only [Option.some.injEq] at h
          subst h; exact .appNotLocFault hv₁ hv₂ (fun _ _ h' => by cases h')
        | rabs _ =>
          simp only [Option.some.injEq] at h
          subst h; exact .appNotLocFault hv₁ hv₂ (fun _ _ h' => by cases h')
        | _ => simp [isValBool] at hv₁
      · simp only [hv₂, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : stepDetExpr e₂ σ with
        | none => simp [hs] at h
        | some res =>
          cases res with
          | ok e₂' σ' =>
            simp only [hs, Option.some.injEq] at h
            subst h; exact .appCongR hv₁ (ih₂ hs)
          | fault k =>
            simp only [hs, Option.some.injEq] at h
            subst h; exact .appCongRFault hv₁ (ih₂ hs)
    · simp only [hv₁, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : stepDetExpr e₁ σ with
      | none => simp [hs] at h
      | some res =>
        cases res with
        | ok e₁' σ' =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .appCongL (ih₁ hs)
        | fault k =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .appCongLFault (ih₁ hs)
  | letregion e _ =>
    cases h
    exact .letregionEnter
  | inRegion ρ e ih =>
    simp only [stepDetExpr] at h
    by_cases hv : isValBool e = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact .inRegionExit hv
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : stepDetExpr e σ with
      | none => simp [hs] at h
      | some res =>
        cases res with
        | ok e' σ' =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .inRegionCong (ih hs)
        | fault k =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .inRegionCongFault (ih hs)
  | rapp e r ih =>
    simp only [stepDetExpr] at h
    by_cases hv : isValBool e = true
    · simp only [hv, ↓reduceIte] at h
      cases e with
      | rabs body =>
        cases r with
        | fvar ρ =>
          simp only [Option.some.injEq] at h
          subst h; exact .rappBeta
        | bvar _ => simp at h
      | intLit _ =>
        simp only [Option.some.injEq] at h
        subst h; exact .rappNotRabsFault hv (fun _ h' => by cases h')
      | loc _ _ =>
        simp only [Option.some.injEq] at h
        subst h; exact .rappNotRabsFault hv (fun _ h' => by cases h')
      | _ => simp [isValBool] at hv
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : stepDetExpr e σ with
      | none => simp [hs] at h
      | some res =>
        cases res with
        | ok e' σ' =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .rappCong (ih hs)
        | fault k =>
          simp only [hs, Option.some.injEq] at h
          subst h; exact .rappCongFault (ih hs)

/-- **Multi-Step Soundness of `evalFuel`:** `RStepStar c (evalFuel n c)` holds for every fuel
budget `n` and configuration `c`. -/
theorem evalFuel_sound (n : Nat) (c : Config) : RStepStar c (evalFuel n c) := by
  induction n generalizing c with
  | zero => exact .refl c
  | succ k ih =>
    unfold evalFuel
    cases hs : stepDet c with
    | none => exact .refl c
    | some c' =>
      cases c with
      | fault _ => cases hs
      | ok e σ =>
        exact .step (stepDetExpr_sound hs) (ih c')

/-! ## Section 4: Store Well-Typedness (`StoreWellTyped`) and Frame Invariants (`FrameOk`) -/

/-- Well-typedness of a single heap object `obj` against its static typing entry `hty` under
monotonic store typing `st`. Every stored value or closure body has `NoInRegion`. -/
def HeapObjWellTyped (st : StoreTy) : HeapObj → HeapObjTy → Prop
  | .pairVal v₁ v₂, .pairTy τ₁ τ₂ =>
    IsVal v₁ ∧ IsVal v₂ ∧ NoInRegion v₁ ∧ NoInRegion v₂ ∧
    HasEffectType [] st v₁ τ₁ ∅ ∧ HasEffectType [] st v₂ τ₂ ∅
  | .closVal body, .closTy τ₁ ε_f τ₂ =>
    NoInRegion body ∧ HasEffectType [τ₁] st body τ₂ ε_f
  | _, _ => False

/-- `HeapObjWellTyped` is monotone under `StoreTyExt`. -/
theorem heapObjWellTyped_store_ext {st st' : StoreTy} {obj : HeapObj} {hty : HeapObjTy}
    (hwt : HeapObjWellTyped st obj hty) (hext : StoreTyExt st st') :
    HeapObjWellTyped st' obj hty := by
  cases obj <;> cases hty
  · exact ⟨hwt.1, hwt.2.1, hwt.2.2.1, hwt.2.2.2.1,
      hasEffectType_store_ext hwt.2.2.2.2.1 hext,
      hasEffectType_store_ext hwt.2.2.2.2.2 hext⟩
  · exact False.elim hwt
  · exact False.elim hwt
  · exact ⟨hwt.1, hasEffectType_store_ext hwt.2 hext⟩

/-- **Store Well-Typedness (`StoreWellTyped st σ`):** ties the runtime region store `σ` to the
monotonic store typing `st`:
1. `nodup`: every region key in `σ.heaps` is unique;
2. `liveBound`: every live region `ρ ∈ liveRegions σ` satisfies `ρ < σ.nextReg`;
3. `stKeyBound`: every allocated region key in `st` satisfies `ρ < σ.nextReg`;
4. `stFiniteBound`: `st` admits a finite region upper bound `∃ bound, StBoundedBy bound st`;
5. `stLc`: every entry in `st` is locally closed (`HeapObjTyLc`);
6. `liveMatch`: for every live region `ρ` with heap `objs`, slot `a` is in bounds iff
   `st ρ a` is `some hty`, and when in bounds the stored `HeapObj` satisfies `HeapObjWellTyped`. -/
structure StoreWellTyped (st : StoreTy) (σ : RStore) : Prop where
  nodup : (σ.heaps.map Prod.fst).Nodup
  liveBound : ∀ ρ ∈ liveRegions σ, ρ < σ.nextReg
  stKeyBound : ∀ ρ a hty, st ρ a = some hty → ρ < σ.nextReg
  stFiniteBound : ∃ bound : Region, StBoundedBy bound st
  stLc : ∀ ρ a hty, st ρ a = some hty → HeapObjTyLc hty
  liveMatch : ∀ ρ objs, (ρ, objs) ∈ σ.heaps →
    (∀ a, a < objs.length ↔ (st ρ a).isSome) ∧
    (∀ a obj hty, objs[a]? = some obj → st ρ a = some hty → HeapObjWellTyped st obj hty)

/-- The empty store `emptyStore` is well-typed under `emptyStoreTy`. -/
theorem storeWellTyped_empty : StoreWellTyped emptyStoreTy emptyStore where
  nodup := List.nodup_nil
  liveBound := fun _ h => by simp [emptyStore, liveRegions] at h
  stKeyBound := fun _ _ _ h => by cases h
  stFiniteBound := ⟨0, stBoundedBy_empty 0⟩
  stLc := fun _ _ _ h => by cases h
  liveMatch := fun _ _ h => by cases h

/-- If `StoreWellTyped st σ`, `ρ ∈ liveRegions σ`, and `st ρ a = some hty`, then `lookupObj ρ a σ`
is guaranteed to return `some obj` with `HeapObjWellTyped st obj hty`! -/
theorem storeWellTyped_lookup {st : StoreTy} {σ : RStore} {ρ : Region} {a : Nat}
    {hty : HeapObjTy}
    (hwt : StoreWellTyped st σ)
    (hlive : ρ ∈ liveRegions σ)
    (hst : st ρ a = some hty) :
    ∃ obj, lookupObj ρ a σ = some obj ∧ HeapObjWellTyped st obj hty := by
  obtain ⟨objs, hmem⟩ := mem_liveRegions_iff.mp hlive
  obtain ⟨hdom, hobj⟩ := hwt.liveMatch ρ objs hmem
  have hlt : a < objs.length := (hdom a).mpr (by simp [hst])
  have hget : objs[a]? = some objs[a] := List.getElem?_eq_getElem hlt
  have hlkp : lookupRegionHeap ρ σ = some objs :=
    (lookupRegionHeap_eq_some_iff hwt.nodup).mpr hmem
  exact ⟨objs[a], by simp [lookupObj, hlkp, hget], hobj a _ hty hget hst⟩

/-- `allocRegion` preserves `StoreWellTyped` with the exact same store typing `st`. -/
theorem storeWellTyped_allocRegion {st : StoreTy} {σ : RStore}
    (hwt : StoreWellTyped st σ) :
    StoreWellTyped st (allocRegion σ).2 where
  nodup := by
    simp only [allocRegion, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hwt.nodup⟩
    have hlt := hwt.liveBound σ.nextReg (by simp [liveRegions, hmem])
    exact Nat.lt_irrefl _ hlt
  liveBound := by
    intro ρ hρ
    rw [liveRegions_allocRegion, Finset.mem_insert] at hρ
    rcases hρ with rfl | hmem
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hwt.liveBound ρ hmem)
  stKeyBound := by
    intro ρ a hty h
    exact Nat.lt_succ_of_lt (hwt.stKeyBound ρ a hty h)
  stFiniteBound := hwt.stFiniteBound
  stLc := hwt.stLc
  liveMatch := by
    intro ρ objs hmem
    simp only [allocRegion, List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · cases heq
      refine ⟨fun a => ?_, fun a _ _ hget _ => by simp at hget⟩
      simp only [List.length_nil, Nat.not_lt_zero, false_iff, Bool.not_eq_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      cases hst : st σ.nextReg a with
      | none => rfl
      | some hty =>
        have hlt := hwt.stKeyBound σ.nextReg a hty hst
        exact absurd hlt (Nat.lt_irrefl _)
    · exact hwt.liveMatch ρ objs hmem

/-- **Deterministic Deallocation Preserves `StoreWellTyped`:** removing region `ρ` from `σ.heaps`
preserves `StoreWellTyped st (deallocRegion ρ σ)` with the **exact same monotonic store typing
`st`**! Entries for `ρ` stay dormant in `st` so outer closures referencing `ρ` remain typable,
while the effect system forbids dereferencing `ρ` once `ρ` is removed from `liveRegions`. -/
theorem storeWellTyped_deallocRegion {st : StoreTy} {σ : RStore} (ρ : Region)
    (hwt : StoreWellTyped st σ) :
    StoreWellTyped st (deallocRegion ρ σ) where
  nodup := nodup_deallocRegion ρ hwt.nodup
  liveBound := by
    intro r hr
    rw [liveRegions_deallocRegion] at hr
    exact hwt.liveBound r (Finset.mem_of_mem_erase hr)
  stKeyBound := hwt.stKeyBound
  stFiniteBound := hwt.stFiniteBound
  stLc := hwt.stLc
  liveMatch := by
    intro r objs hmem
    simp only [deallocRegion, List.mem_filter] at hmem
    exact hwt.liveMatch r objs hmem.1

/-- **Allocation Preserves `StoreWellTyped`:** allocating a well-typed `HeapObj` of type `hty`
into live region `ρ` extends `st` monotonically to `extendStoreTy st ρ a hty` and preserves
`StoreWellTyped`. -/
theorem storeWellTyped_allocObj {st : StoreTy} {σ σ' : RStore} {ρ : Region} {a : Nat}
    {obj : HeapObj} {hty : HeapObjTy}
    (hwt : StoreWellTyped st σ)
    (halloc : allocObj ρ obj σ = some (a, σ'))
    (hlc : HeapObjTyLc hty)
    (hobj : HeapObjWellTyped st obj hty) :
    StoreTyExt st (extendStoreTy st ρ a hty) ∧
    StoreWellTyped (extendStoreTy st ρ a hty) σ' := by
  have ⟨hnext, hlive_eq, hkeys⟩ := allocObj_preserves_live halloc
  unfold allocObj at halloc
  cases hins : insertObjInHeaps ρ obj σ.heaps with
  | none => rw [hins] at halloc; cases halloc
  | some res =>
    rcases res with ⟨a₀, heaps'⟩
    rw [hins] at halloc
    simp only [Option.some.injEq, Prod.mk.injEq] at halloc
    rcases halloc with ⟨rfl, rfl⟩
    obtain ⟨objs, hmem_orig, rfl, hmem_new, hother⟩ := insertObjInHeaps_spec hwt.nodup hins
    obtain ⟨hdom_orig, hobj_orig⟩ := hwt.liveMatch ρ objs hmem_orig
    have hnone : st ρ objs.length = none := by
      cases h : st ρ objs.length with
      | none => rfl
      | some hty' =>
        have hlt := (hdom_orig objs.length).mpr (by simp [h])
        exact absurd hlt (Nat.lt_irrefl _)
    have hext : StoreTyExt st (extendStoreTy st ρ objs.length hty) := storeTyExt_extend hnone
    have hρ_live : ρ ∈ liveRegions σ := mem_liveRegions_iff.mpr ⟨objs, hmem_orig⟩
    have hρ_lt : ρ < σ.nextReg := hwt.liveBound ρ hρ_live
    refine ⟨hext, ?_⟩
    refine
      { nodup := hkeys ▸ hwt.nodup
        liveBound := fun r hr => by
          have hr' : r ∈ liveRegions σ := by simpa [hlive_eq] using hr
          exact hwt.liveBound r hr'
        stKeyBound := fun r a' hty' h => ?_
        stFiniteBound := ?_
        stLc := fun r a' hty' h => ?_
        liveMatch := fun r os hmem => ?_ }
    · unfold extendStoreTy at h
      by_cases heq : r = ρ ∧ a' = objs.length
      · rcases heq with ⟨hr_eq, _⟩
        rw [hr_eq]
        exact hρ_lt
      · simp only [heq, ↓reduceIte] at h
        exact hwt.stKeyBound r a' hty' h
    · obtain ⟨bound, hb⟩ := hwt.stFiniteBound
      let bound' : Region := max bound (max (ρ + 1) (freshOutside (freeRegsHeapObjTy hty)))
      refine ⟨bound', fun r a' hty' h => ?_⟩
      unfold extendStoreTy at h
      by_cases heq : r = ρ ∧ a' = objs.length
      · rcases heq with ⟨hr_eq, ha_eq⟩
        simp only [hr_eq, ha_eq, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [hr_eq]
        refine ⟨?_, fun reg hreg => ?_⟩
        · have h1 : ρ < ρ + 1 := Nat.lt_succ_self ρ
          exact Nat.lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_right _ _))
        · have h1 : reg < freshOutside (freeRegsHeapObjTy hty) := freshOutside_gt hreg
          exact Nat.lt_of_lt_of_le h1 (le_trans (le_max_right _ _) (le_max_right _ _))
      · simp only [heq, ↓reduceIte] at h
        obtain ⟨hr, hregs⟩ := hb r a' hty' h
        exact ⟨Nat.lt_of_lt_of_le hr (le_max_left _ _),
          fun reg hreg => Nat.lt_of_lt_of_le (hregs reg hreg) (le_max_left _ _)⟩
    · unfold extendStoreTy at h
      by_cases heq : r = ρ ∧ a' = objs.length
      · rcases heq with ⟨hr_eq, ha_eq⟩
        simp only [hr_eq, ha_eq, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact hlc
      · simp only [heq, ↓reduceIte] at h
        exact hwt.stLc r a' hty' h
    · by_cases hr : r = ρ
      · subst hr
        have hos : os = objs ++ [obj] := by
          have hnodup' : (heaps'.map Prod.fst).Nodup := hkeys ▸ hwt.nodup
          have h1 := (lookupRegionHeap_eq_some_iff (σ := ⟨σ.nextReg, heaps'⟩) hnodup').mpr hmem
          have h2 := (lookupRegionHeap_eq_some_iff (σ := ⟨σ.nextReg, heaps'⟩) hnodup').mpr hmem_new
          rw [h1] at h2
          cases h2
          rfl
        subst hos
        refine ⟨fun a' => ?_, fun a' obj' hty' hget hst' => ?_⟩
        · simp only [List.length_append, List.length_singleton]
          unfold extendStoreTy
          by_cases ha' : a' = objs.length
          · subst ha'; simp
          · simp only [ha', and_false, ↓reduceIte]
            rw [← hdom_orig a']
            omega
        · unfold extendStoreTy at hst'
          by_cases ha' : a' = objs.length
          · subst ha'
            simp only [and_self, ↓reduceIte, Option.some.injEq] at hst'
            subst hst'
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            exact heapObjWellTyped_store_ext hobj hext
          · simp only [ha', and_false, ↓reduceIte] at hst'
            have hlt : a' < objs.length := (hdom_orig a').mpr (by simp [hst'])
            rw [List.getElem?_append_left hlt] at hget
            exact heapObjWellTyped_store_ext (hobj_orig a' obj' hty' hget hst') hext
      · have hmem_old : (r, os) ∈ σ.heaps := (hother r os hr).mp hmem
        obtain ⟨hdom_r, hobj_r⟩ := hwt.liveMatch r os hmem_old
        refine ⟨fun a' => ?_, fun a' obj' hty' hget hst' => ?_⟩
        · unfold extendStoreTy
          have hneq : ¬ (r = ρ ∧ a' = objs.length) := fun h => hr h.1
          simp only [hneq, ↓reduceIte]
          exact hdom_r a'
        · unfold extendStoreTy at hst'
          have hneq : ¬ (r = ρ ∧ a' = objs.length) := fun h => hr h.1
          simp only [hneq, ↓reduceIte] at hst'
          exact heapObjWellTyped_store_ext (hobj_r a' obj' hty' hget hst') hext

/-! ## Section 5: Stack-Discipline Frame Conservation & Effect Disjointness -/

/-- Monotonicity of `σ.nextReg` across any single operational step `RStep`. -/
theorem rstep_nextReg_mono {e e' : RExpr} {σ σ' : RStore}
    (hs : RStep (.ok e σ) (.ok e' σ')) : σ.nextReg ≤ σ'.nextReg := by
  generalize hc₁ : Config.ok e σ = c₁ at hs
  generalize hc₂ : Config.ok e' σ' = c₂ at hs
  induction hs generalizing e e' σ σ' with
  | lamAlloc ha =>
    cases hc₁; cases hc₂
    exact Nat.le_of_eq (allocObj_preserves_live ha).1.symm
  | pairAlloc _ _ ha =>
    cases hc₁; cases hc₂
    exact Nat.le_of_eq (allocObj_preserves_live ha).1.symm
  | fstProj _ | sndProj _ | appBeta _ _ | rappBeta | inRegionExit _ =>
    cases hc₁; cases hc₂; exact Nat.le_refl _
  | letregionEnter =>
    cases hc₁; cases hc₂; exact Nat.le_succ _
  | pairCongL _ ih | pairCongR _ _ ih | fstCong _ ih | sndCong _ ih
    | appCongL _ ih | appCongR _ _ ih | inRegionCong _ ih | rappCong _ ih =>
    cases hc₁; cases hc₂; exact ih rfl rfl
  | _ => cases hc₂

/-- Single-step preservation of `NoSuspendedInRegion` when all heap objects satisfy
`NoInRegion` (as guaranteed by `StoreWellTyped`). -/
theorem rstep_preserves_noSuspended {st : StoreTy} {e e' : RExpr} {σ σ' : RStore}
    (hwt : StoreWellTyped st σ)
    (hsusp : NoSuspendedInRegion e)
    (hs : RStep (.ok e σ) (.ok e' σ')) :
    NoSuspendedInRegion e' := by
  generalize hc₁ : Config.ok e σ = c₁ at hs
  generalize hc₂ : Config.ok e' σ' = c₂ at hs
  induction hs generalizing e e' σ σ' with
  | lamAlloc _ | pairAlloc _ _ _ => cases hc₁; cases hc₂; trivial
  | pairCongL _ ih => cases hc₁; cases hc₂; exact ⟨ih hwt hsusp.1 rfl rfl, hsusp.2⟩
  | pairCongR _ _ ih => cases hc₁; cases hc₂; exact ⟨hsusp.1, ih hwt hsusp.2 rfl rfl⟩
  | @fstCong e₁ e₁' _ _ _ ih =>
    cases hc₁; cases hc₂
    exact ih (e := e₁) (e' := e₁') hwt hsusp rfl rfl
  | @sndCong e₁ e₁' _ _ _ ih =>
    cases hc₁; cases hc₂
    exact ih (e := e₁) (e' := e₁') hwt hsusp rfl rfl
  | @rappCong e₁ e₁' _ _ _ _ ih =>
    cases hc₁; cases hc₂
    exact ih (e := e₁) (e' := e₁') hwt hsusp rfl rfl
  | appCongL _ ih => cases hc₁; cases hc₂; exact ⟨ih hwt hsusp.1 rfl rfl, hsusp.2⟩
  | appCongR _ _ ih => cases hc₁; cases hc₂; exact ⟨hsusp.1, ih hwt hsusp.2 rfl rfl⟩
  | @inRegionCong _ e₁ e₁' _ _ _ ih =>
    cases hc₁; cases hc₂
    exact ih (e := e₁) (e' := e₁') hwt hsusp rfl rfl
  | inRegionExit _ => cases hc₁; cases hc₂; exact hsusp
  | @letregionEnter body σ₁ =>
    cases hc₁; cases hc₂
    change NoSuspendedInRegion (openRegExpr 0 σ₁.nextReg body)
    exact noInRegion_implies_noSuspended (noInRegion_openRegExpr hsusp)
  | rappBeta =>
    cases hc₁; cases hc₂
    exact noInRegion_implies_noSuspended (noInRegion_openRegExpr hsusp)
  | @fstProj ρ a v₁ v₂ σ hl =>
    cases hc₁; cases hc₂
    unfold lookupObj at hl
    cases hr : lookupRegionHeap ρ σ with
    | none => rw [hr] at hl; cases hl
    | some objs =>
      simp only [hr] at hl
      have hmem := (lookupRegionHeap_eq_some_iff hwt.nodup).mp hr
      obtain ⟨hdom, hobj⟩ := hwt.liveMatch ρ objs hmem
      have hlt : a < objs.length := by
        cases hlen : decide (a < objs.length) with
        | true => exact of_decide_eq_true hlen
        | false =>
          have hge : objs.length ≤ a := Nat.le_of_not_lt (of_decide_eq_false hlen)
          rw [List.getElem?_eq_none hge] at hl; cases hl
      have hsome := (hdom a).mp hlt
      cases hst : st ρ a with
      | none => rw [hst] at hsome; cases hsome
      | some hty =>
        have hwt_obj := hobj a _ hty hl hst
        cases hty with
        | pairTy _ _ => exact noInRegion_implies_noSuspended hwt_obj.2.2.1
        | closTy _ _ _ => exact False.elim hwt_obj
  | @sndProj ρ a v₁ v₂ σ hl =>
    cases hc₁; cases hc₂
    unfold lookupObj at hl
    cases hr : lookupRegionHeap ρ σ with
    | none => rw [hr] at hl; cases hl
    | some objs =>
      simp only [hr] at hl
      have hmem := (lookupRegionHeap_eq_some_iff hwt.nodup).mp hr
      obtain ⟨hdom, hobj⟩ := hwt.liveMatch ρ objs hmem
      have hlt : a < objs.length := by
        cases hlen : decide (a < objs.length) with
        | true => exact of_decide_eq_true hlen
        | false =>
          have hge : objs.length ≤ a := Nat.le_of_not_lt (of_decide_eq_false hlen)
          rw [List.getElem?_eq_none hge] at hl; cases hl
      have hsome := (hdom a).mp hlt
      cases hst : st ρ a with
      | none => rw [hst] at hsome; cases hsome
      | some hty =>
        have hwt_obj := hobj a _ hty hl hst
        cases hty with
        | pairTy _ _ => exact noInRegion_implies_noSuspended hwt_obj.2.2.2.1
        | closTy _ _ _ => exact False.elim hwt_obj
  | @appBeta ρ a body v₂ σ hv₂ hl =>
    cases hc₁; cases hc₂
    unfold lookupObj at hl
    cases hr : lookupRegionHeap ρ σ with
    | none => rw [hr] at hl; cases hl
    | some objs =>
      simp only [hr] at hl
      have hmem := (lookupRegionHeap_eq_some_iff hwt.nodup).mp hr
      obtain ⟨hdom, hobj⟩ := hwt.liveMatch ρ objs hmem
      have hlt : a < objs.length := by
        cases hlen : decide (a < objs.length) with
        | true => exact of_decide_eq_true hlen
        | false =>
          have hge : objs.length ≤ a := Nat.le_of_not_lt (of_decide_eq_false hlen)
          rw [List.getElem?_eq_none hge] at hl; cases hl
      have hsome := (hdom a).mp hlt
      cases hst : st ρ a with
      | none => rw [hst] at hsome; cases hsome
      | some hty =>
        have hwt_obj := hobj a _ hty hl hst
        cases hty with
        | pairTy _ _ => exact False.elim hwt_obj
        | closTy _ _ _ =>
          have hno_v₂ : NoInRegion v₂ := isVal_noSuspended_implies_noInRegion hv₂ hsusp.2
          exact noInRegion_implies_noSuspended (noInRegion_substTerm0 hno_v₂ hwt_obj.1)
  | _ => cases hc₂

/-- **Stack-Discipline Active-Region Lockstep Lemma:** across any single non-faulting step
`RStep (.ok e σ) (.ok e' σ')` under `StoreWellTyped st σ`, `NoSuspendedInRegion e`,
`(activeRegions e).Nodup`, and `∀ ρ ∈ activeRegions e, ρ ∈ liveRegions σ`, the live-region set
and active `inRegion` frame stack evolve in exact LIFO lockstep:
1. `(activeRegions e').Nodup`;
2. `∀ ρ ∈ activeRegions e', ρ ∈ liveRegions σ'`;
3. `∀ ρ ∈ activeRegions e', ρ ∈ activeRegions e ∨ (σ.nextReg ≤ ρ ∧ ρ ∉ liveRegions σ)`;
4. `∀ ρ ∈ liveRegions σ, ρ ∉ activeRegions e → ρ ∈ liveRegions σ'`;
5. `liveRegions σ' \ (activeRegions e').toFinset = liveRegions σ \ (activeRegions e).toFinset`! -/
theorem rstep_stack_lockstep {st : StoreTy} {e e' : RExpr} {σ σ' : RStore}
    (hwt : StoreWellTyped st σ)
    (hsusp : NoSuspendedInRegion e)
    (hnodup : (activeRegions e).Nodup)
    (hsub : ∀ ρ ∈ activeRegions e, ρ ∈ liveRegions σ)
    (hs : RStep (.ok e σ) (.ok e' σ')) :
    (activeRegions e').Nodup ∧
    (∀ ρ ∈ activeRegions e', ρ ∈ liveRegions σ') ∧
    (∀ ρ ∈ activeRegions e', ρ ∈ activeRegions e ∨ (σ.nextReg ≤ ρ ∧ ρ ∉ liveRegions σ)) ∧
    (∀ ρ ∈ liveRegions σ, ρ ∉ activeRegions e → ρ ∈ liveRegions σ') ∧
    (liveRegions σ' \ (activeRegions e').toFinset =
      liveRegions σ \ (activeRegions e).toFinset) := by
  have hsusp' := rstep_preserves_noSuspended hwt hsusp hs
  generalize hc₁ : Config.ok e σ = c₁ at hs
  generalize hc₂ : Config.ok e' σ' = c₂ at hs
  induction hs generalizing e e' σ σ' with
  | lamAlloc ha =>
    cases hc₁; cases hc₂
    have ⟨_, hlive, _⟩ := allocObj_preserves_live ha
    refine ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun ρ hρ _ => hlive.symm ▸ hρ), (by simp [activeRegions, hlive])⟩
  | pairAlloc hv₁ hv₂ ha =>
    cases hc₁; cases hc₂
    have ⟨_, hlive, _⟩ := allocObj_preserves_live ha
    have ha₁ := activeRegions_of_isVal hv₁
    have ha₂ := activeRegions_of_isVal hv₂
    refine ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun ρ hρ _ => hlive.symm ▸ hρ), (by simp [activeRegions, hlive, ha₁, ha₂])⟩
  | @fstProj ρ a v₁ v₂ σ hl =>
    cases hc₁; cases hc₂
    have hno : activeRegions v₁ = [] := by
      unfold lookupObj at hl
      cases hr : lookupRegionHeap ρ σ with
      | none => rw [hr] at hl; cases hl
      | some objs =>
        simp only [hr] at hl
        have hmem := (lookupRegionHeap_eq_some_iff hwt.nodup).mp hr
        obtain ⟨hdom, hobj⟩ := hwt.liveMatch ρ objs hmem
        have hlt : a < objs.length := by
          cases hlen : decide (a < objs.length) with
          | true => exact of_decide_eq_true hlen
          | false =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlen))] at hl; cases hl
        cases hst : st ρ a with
        | none => have := (hdom a).mp hlt; rw [hst] at this; cases this
        | some hty =>
          have hw := hobj a _ hty hl hst
          cases hty with
          | pairTy _ _ => exact activeRegions_of_noInRegion hw.2.2.1
          | closTy _ _ _ => exact False.elim hw
    refine ⟨(by rw [hno]; exact List.nodup_nil), (fun _ h => by rw [hno] at h; cases h),
      (fun _ h => by rw [hno] at h; cases h), (fun ρ hρ _ => hρ),
      (by simp [activeRegions, hno])⟩
  | @sndProj ρ a v₁ v₂ σ hl =>
    cases hc₁; cases hc₂
    have hno : activeRegions v₂ = [] := by
      unfold lookupObj at hl
      cases hr : lookupRegionHeap ρ σ with
      | none => rw [hr] at hl; cases hl
      | some objs =>
        simp only [hr] at hl
        have hmem := (lookupRegionHeap_eq_some_iff hwt.nodup).mp hr
        obtain ⟨hdom, hobj⟩ := hwt.liveMatch ρ objs hmem
        have hlt : a < objs.length := by
          cases hlen : decide (a < objs.length) with
          | true => exact of_decide_eq_true hlen
          | false =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlen))] at hl; cases hl
        cases hst : st ρ a with
        | none => have := (hdom a).mp hlt; rw [hst] at this; cases this
        | some hty =>
          have hw := hobj a _ hty hl hst
          cases hty with
          | pairTy _ _ => exact activeRegions_of_noInRegion hw.2.2.2.1
          | closTy _ _ _ => exact False.elim hw
    refine ⟨(by rw [hno]; exact List.nodup_nil), (fun _ h => by rw [hno] at h; cases h),
      (fun _ h => by rw [hno] at h; cases h), (fun ρ hρ _ => hρ),
      (by simp [activeRegions, hno])⟩
  | @appBeta ρ a body v₂ σ hv₂ hl =>
    cases hc₁; cases hc₂
    have hno : activeRegions (substTerm0 v₂ body) = [] := by
      unfold lookupObj at hl
      cases hr : lookupRegionHeap ρ σ with
      | none => rw [hr] at hl; cases hl
      | some objs =>
        simp only [hr] at hl
        have hmem := (lookupRegionHeap_eq_some_iff hwt.nodup).mp hr
        obtain ⟨hdom, hobj⟩ := hwt.liveMatch ρ objs hmem
        have hlt : a < objs.length := by
          cases hlen : decide (a < objs.length) with
          | true => exact of_decide_eq_true hlen
          | false =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlen))] at hl; cases hl
        cases hst : st ρ a with
        | none => have := (hdom a).mp hlt; rw [hst] at this; cases this
        | some hty =>
          have hw := hobj a _ hty hl hst
          cases hty with
          | pairTy _ _ => exact False.elim hw
          | closTy _ _ _ =>
            have hno_v₂ := isVal_noSuspended_implies_noInRegion hv₂ hsusp.2
            exact activeRegions_of_noInRegion (noInRegion_substTerm0 hno_v₂ hw.1)
    have hv₂_act : activeRegions v₂ = [] := activeRegions_of_isVal hv₂
    refine ⟨(by rw [hno]; exact List.nodup_nil), (fun _ h => by rw [hno] at h; cases h),
      (fun _ h => by rw [hno] at h; cases h), (fun ρ hρ _ => hρ),
      (by simp [activeRegions, hno, hv₂_act])⟩
  | @letregionEnter body σ =>
    cases hc₁; cases hc₂
    have hact : activeRegions (.inRegion σ.nextReg (openRegExpr 0 σ.nextReg body)) =
        [σ.nextReg] := by
      simp [activeRegions, activeRegions_of_noInRegion (noInRegion_openRegExpr hsusp)]
    have hnotlive : σ.nextReg ∉ liveRegions σ := fun hm =>
      Nat.lt_irrefl _ (hwt.liveBound σ.nextReg hm)
    refine ⟨(by rw [hact]; exact List.nodup_singleton _), ?_, ?_, ?_, ?_⟩
    · intro ρ hρ
      rw [hact, List.mem_singleton] at hρ; subst hρ
      rw [liveRegions_allocRegion]; exact Finset.mem_insert_self _ _
    · intro ρ hρ
      rw [hact, List.mem_singleton] at hρ; subst hρ
      exact Or.inr ⟨Nat.le_refl _, hnotlive⟩
    · intro ρ hρ _
      rw [liveRegions_allocRegion]; exact Finset.mem_insert_of_mem hρ
    · rw [hact, liveRegions_allocRegion]
      ext r
      simp only [activeRegions, List.toFinset_nil, Finset.sdiff_empty, List.toFinset_cons,
        Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨rfl | hr, hne⟩
        · exact absurd rfl hne
        · exact hr
      · intro hr
        exact ⟨Or.inr hr, fun heq => hnotlive (heq ▸ hr)⟩
  | @inRegionExit ρ₀ v σ hv =>
    cases hc₁; cases hc₂
    have hv_act : activeRegions v = [] := activeRegions_of_isVal hv
    have hact_in : activeRegions (.inRegion ρ₀ v) = [ρ₀] := by simp [activeRegions, hv_act]
    refine ⟨(by rw [hv_act]; exact List.nodup_nil), (fun _ h => by rw [hv_act] at h; cases h),
      (fun _ h => by rw [hv_act] at h; cases h), ?_, ?_⟩
    · intro r hr hnot
      rw [hact_in, List.mem_singleton] at hnot
      rw [liveRegions_deallocRegion]
      exact Finset.mem_erase.mpr ⟨hnot, hr⟩
    · rw [hv_act, hact_in, liveRegions_deallocRegion]
      ext r
      simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
  | @rappBeta body ρ σ =>
    cases hc₁; cases hc₂
    have hact : activeRegions (openRegExpr 0 ρ body) = [] :=
      activeRegions_of_noInRegion (noInRegion_openRegExpr hsusp)
    refine ⟨(by rw [hact]; exact List.nodup_nil), (fun _ h => by rw [hact] at h; cases h),
      (fun _ h => by rw [hact] at h; cases h), (fun ρ hρ _ => hρ),
      (by simp [activeRegions, hact])⟩
  | @pairCongL r e₁ e₁' e₂ σ σ' hs₁ ih =>
    cases hc₁; cases hc₂
    simp only [activeRegions, List.nodup_append] at hnodup
    obtain ⟨hn₁, hn₂, hdisj⟩ := hnodup
    obtain ⟨hn₁', hsub₁', hnew₁, hkeep₁, hbase₁⟩ :=
      ih (e := e₁) (e' := e₁') hwt hsusp.1 hn₁ (fun r hr => hsub r (List.mem_append_left _ hr))
        hsusp'.1 rfl rfl
    have hdisj' : ∀ a ∈ activeRegions e₁', ∀ b ∈ activeRegions e₂, a ≠ b := by
      intro a ha b hb heq
      subst heq
      rcases hnew₁ a ha with ha_old | ⟨_, hnotlive⟩
      · exact hdisj a ha_old a hb rfl
      · exact hnotlive (hsub a (List.mem_append_right _ hb))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [activeRegions, List.nodup_append]
      exact ⟨hn₁', hn₂, hdisj'⟩
    · intro r hr
      simp only [activeRegions, List.mem_append] at hr
      rcases hr with hr | hr
      · exact hsub₁' r hr
      · exact hkeep₁ r (hsub r (List.mem_append_right _ hr)) (fun h1 => hdisj r h1 r hr rfl)
    · intro r hr
      simp only [activeRegions, List.mem_append] at hr ⊢
      rcases hr with hr | hr
      · exact (hnew₁ r hr).imp Or.inl id
      · exact Or.inl (Or.inr hr)
    · intro r hr hnot
      simp only [activeRegions, List.mem_append, not_or] at hnot
      exact hkeep₁ r hr hnot.1
    · simp only [activeRegions, List.toFinset_append]
      ext r
      have h1 : r ∈ liveRegions σ' \ ((activeRegions e₁').toFinset ∪ (activeRegions e₂).toFinset) ↔
          r ∈ (liveRegions σ' \ (activeRegions e₁').toFinset) ∧ r ∉ (activeRegions e₂).toFinset := by
        simp [Finset.mem_sdiff, Finset.mem_union, and_assoc]
      have h2 : r ∈ liveRegions σ \ ((activeRegions e₁).toFinset ∪ (activeRegions e₂).toFinset) ↔
          r ∈ (liveRegions σ \ (activeRegions e₁).toFinset) ∧ r ∉ (activeRegions e₂).toFinset := by
        simp [Finset.mem_sdiff, Finset.mem_union, and_assoc]
      rw [h1, h2, hbase₁]
  | @pairCongR r v₁ e₂ e₂' σ σ' hv₁ hs₂ ih =>
    cases hc₁; cases hc₂
    have hv₁_act : activeRegions v₁ = [] := activeRegions_of_isVal hv₁
    simp only [activeRegions, hv₁_act, List.nil_append] at hnodup hsub ⊢
    exact ih (e := e₂) (e' := e₂') hwt hsusp.2 hnodup hsub hsusp'.2 rfl rfl
  | @appCongL e₁ e₁' e₂ σ σ' hs₁ ih =>
    cases hc₁; cases hc₂
    simp only [activeRegions, List.nodup_append] at hnodup
    obtain ⟨hn₁, hn₂, hdisj⟩ := hnodup
    obtain ⟨hn₁', hsub₁', hnew₁, hkeep₁, hbase₁⟩ :=
      ih (e := e₁) (e' := e₁') hwt hsusp.1 hn₁ (fun r hr => hsub r (List.mem_append_left _ hr))
        hsusp'.1 rfl rfl
    have hdisj' : ∀ a ∈ activeRegions e₁', ∀ b ∈ activeRegions e₂, a ≠ b := by
      intro a ha b hb heq
      subst heq
      rcases hnew₁ a ha with ha_old | ⟨_, hnotlive⟩
      · exact hdisj a ha_old a hb rfl
      · exact hnotlive (hsub a (List.mem_append_right _ hb))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [activeRegions, List.nodup_append]
      exact ⟨hn₁', hn₂, hdisj'⟩
    · intro r hr
      simp only [activeRegions, List.mem_append] at hr
      rcases hr with hr | hr
      · exact hsub₁' r hr
      · exact hkeep₁ r (hsub r (List.mem_append_right _ hr)) (fun h1 => hdisj r h1 r hr rfl)
    · intro r hr
      simp only [activeRegions, List.mem_append] at hr ⊢
      rcases hr with hr | hr
      · exact (hnew₁ r hr).imp Or.inl id
      · exact Or.inl (Or.inr hr)
    · intro r hr hnot
      simp only [activeRegions, List.mem_append, not_or] at hnot
      exact hkeep₁ r hr hnot.1
    · simp only [activeRegions, List.toFinset_append]
      ext r
      have h1 : r ∈ liveRegions σ' \ ((activeRegions e₁').toFinset ∪ (activeRegions e₂).toFinset) ↔
          r ∈ (liveRegions σ' \ (activeRegions e₁').toFinset) ∧ r ∉ (activeRegions e₂).toFinset := by
        simp [Finset.mem_sdiff, Finset.mem_union, and_assoc]
      have h2 : r ∈ liveRegions σ \ ((activeRegions e₁).toFinset ∪ (activeRegions e₂).toFinset) ↔
          r ∈ (liveRegions σ \ (activeRegions e₁).toFinset) ∧ r ∉ (activeRegions e₂).toFinset := by
        simp [Finset.mem_sdiff, Finset.mem_union, and_assoc]
      rw [h1, h2, hbase₁]
  | @appCongR v₁ e₂ e₂' σ σ' hv₁ hs₂ ih =>
    cases hc₁; cases hc₂
    have hv₁_act : activeRegions v₁ = [] := activeRegions_of_isVal hv₁
    simp only [activeRegions, hv₁_act, List.nil_append] at hnodup hsub ⊢
    exact ih (e := e₂) (e' := e₂') hwt hsusp.2 hnodup hsub hsusp'.2 rfl rfl
  | @fstCong e₁ e₁' _ _ _ ih =>
    cases hc₁; cases hc₂
    exact ih (e := e₁) (e' := e₁') hwt hsusp hnodup hsub hsusp' rfl rfl
  | @sndCong e₁ e₁' _ _ _ ih =>
    cases hc₁; cases hc₂
    exact ih (e := e₁) (e' := e₁') hwt hsusp hnodup hsub hsusp' rfl rfl
  | @rappCong e₁ e₁' _ _ _ _ ih =>
    cases hc₁; cases hc₂
    exact ih (e := e₁) (e' := e₁') hwt hsusp hnodup hsub hsusp' rfl rfl
  | @inRegionCong ρ₀ e₁ e₁' σ σ' hs₁ ih =>
    cases hc₁; cases hc₂
    simp only [activeRegions, List.nodup_cons] at hnodup
    obtain ⟨hρ₀_not, hn₁⟩ := hnodup
    have hρ₀_live : ρ₀ ∈ liveRegions σ := hsub ρ₀ List.mem_cons_self
    obtain ⟨hn₁', hsub₁', hnew₁, hkeep₁, hbase₁⟩ :=
      ih (e := e₁) (e' := e₁') hwt hsusp hn₁ (fun r hr => hsub r (List.mem_cons_of_mem _ hr))
        hsusp' rfl rfl
    have hρ₀_not' : ρ₀ ∉ activeRegions e₁' := by
      intro hmem
      rcases hnew₁ ρ₀ hmem with h1 | ⟨_, hnotlive⟩
      · exact hρ₀_not h1
      · exact hnotlive hρ₀_live
    have hρ₀_live' : ρ₀ ∈ liveRegions σ' := hkeep₁ ρ₀ hρ₀_live hρ₀_not
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [activeRegions, List.nodup_cons]
      exact ⟨hρ₀_not', hn₁'⟩
    · intro r hr
      simp only [activeRegions, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hρ₀_live'
      · exact hsub₁' r hr
    · intro r hr
      simp only [activeRegions, List.mem_cons] at hr ⊢
      rcases hr with rfl | hr
      · exact Or.inl (Or.inl rfl)
      · exact (hnew₁ r hr).imp Or.inr id
    · intro r hr hnot
      simp only [activeRegions, List.mem_cons, not_or] at hnot
      exact hkeep₁ r hr hnot.2
    · simp only [activeRegions, List.toFinset_cons]
      ext r
      have h1 : r ∈ liveRegions σ' \ insert ρ₀ (activeRegions e₁').toFinset ↔
          r ∈ (liveRegions σ' \ (activeRegions e₁').toFinset) ∧ r ≠ ρ₀ := by
        simp [Finset.mem_sdiff, Finset.mem_insert, and_assoc, and_comm]
      have h2 : r ∈ liveRegions σ \ insert ρ₀ (activeRegions e₁).toFinset ↔
          r ∈ (liveRegions σ \ (activeRegions e₁).toFinset) ∧ r ≠ ρ₀ := by
        simp [Finset.mem_sdiff, Finset.mem_insert, and_assoc, and_comm]
      rw [h1, h2, hbase₁]
  | _ => cases hc₂

/-- **Effect Disjointness / Heap Locality Lemma (`rstep_touches_only_effect`):**
if `∅; st ⊢ e : τ ! ε`, `StoreWellTyped st σ`, and `(e, σ) ⟶ (e', σ')`, then every pre-existing
region `ρ₀ ∈ liveRegions σ` that lies outside BOTH the active effect `ε` and `activeRegions e`
has its entire heap **100% unmodified**: `lookupRegionHeap ρ₀ σ' = lookupRegionHeap ρ₀ σ`! -/
theorem rstep_touches_only_effect {st : StoreTy} {e e' : RExpr} {σ σ' : RStore}
    {τ : RTy} {ε : Eff}
    (ht : HasEffectType [] st e τ ε)
    (hwt : StoreWellTyped st σ)
    (hs : RStep (.ok e σ) (.ok e' σ'))
    {ρ₀ : Region} (hρ₀_live : ρ₀ ∈ liveRegions σ)
    (hρ₀_eff : ρ₀ ∉ ε) (hρ₀_act : ρ₀ ∉ activeRegions e) :
    lookupRegionHeap ρ₀ σ' = lookupRegionHeap ρ₀ σ := by
  generalize hc₁ : Config.ok e σ = c₁ at hs
  generalize hc₂ : Config.ok e' σ' = c₂ at hs
  induction hs generalizing e e' σ σ' τ ε with
  | @lamAlloc ρ a body σ σ' ha =>
    cases hc₁; cases hc₂
    obtain ⟨ρ', _, _, _, hr, _, _, _, hρε⟩ := inv_lamAt ht
    cases hr
    have hne : ρ₀ ≠ ρ := fun h => hρ₀_eff (h ▸ hρε)
    have ⟨_, hlive_eq, hkeys⟩ := allocObj_preserves_live ha
    have hnodup' : (σ'.heaps.map Prod.fst).Nodup := hkeys ▸ hwt.nodup
    unfold allocObj at ha
    cases hins : insertObjInHeaps ρ (.closVal body) σ.heaps with
    | none => rw [hins] at ha; cases ha
    | some res =>
      rcases res with ⟨a₀, heaps'⟩
      rw [hins] at ha; simp only [Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨_, rfl⟩
      obtain ⟨_, _, _, _, hother⟩ := insertObjInHeaps_spec hwt.nodup hins
      obtain ⟨objs, hmem⟩ := mem_liveRegions_iff.mp hρ₀_live
      have h1 := (lookupRegionHeap_eq_some_iff hwt.nodup).mpr hmem
      have h2 := (lookupRegionHeap_eq_some_iff hnodup').mpr ((hother ρ₀ objs hne).mpr hmem)
      rw [h1, h2]
  | @pairAlloc ρ a v₁ v₂ σ σ' _ _ ha =>
    cases hc₁; cases hc₂
    obtain ⟨ρ', _, _, _, _, hr, _, _, _, _, _, hρε⟩ := inv_pairAt ht
    cases hr
    have hne : ρ₀ ≠ ρ := fun h => hρ₀_eff (h ▸ hρε)
    have ⟨_, _, hkeys⟩ := allocObj_preserves_live ha
    have hnodup' : (σ'.heaps.map Prod.fst).Nodup := hkeys ▸ hwt.nodup
    unfold allocObj at ha
    cases hins : insertObjInHeaps ρ (.pairVal v₁ v₂) σ.heaps with
    | none => rw [hins] at ha; cases ha
    | some res =>
      rcases res with ⟨a₀, heaps'⟩
      rw [hins] at ha; simp only [Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨_, rfl⟩
      obtain ⟨_, _, _, _, hother⟩ := insertObjInHeaps_spec hwt.nodup hins
      obtain ⟨objs, hmem⟩ := mem_liveRegions_iff.mp hρ₀_live
      have h1 := (lookupRegionHeap_eq_some_iff hwt.nodup).mpr hmem
      have h2 := (lookupRegionHeap_eq_some_iff hnodup').mpr ((hother ρ₀ objs hne).mpr hmem)
      rw [h1, h2]
  | fstProj _ | sndProj _ | appBeta _ _ | rappBeta =>
    cases hc₁; cases hc₂; rfl
  | @letregionEnter body σ =>
    cases hc₁; cases hc₂
    have hne : ρ₀ ≠ σ.nextReg := Nat.ne_of_lt (hwt.liveBound ρ₀ hρ₀_live)
    have hwt' := storeWellTyped_allocRegion hwt
    obtain ⟨objs, hmem⟩ := mem_liveRegions_iff.mp hρ₀_live
    have h1 := (lookupRegionHeap_eq_some_iff hwt.nodup).mpr hmem
    have h2 := (lookupRegionHeap_eq_some_iff hwt'.nodup).mpr (List.mem_cons_of_mem _ hmem)
    rw [h1, h2]
  | @inRegionExit ρ v σ hv =>
    cases hc₁; cases hc₂
    have hne : ρ₀ ≠ ρ := fun h => hρ₀_act (by simp [activeRegions, h])
    exact lookupRegionHeap_deallocRegion_ne hwt.nodup hne
  | pairCongL _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨_, _, _, _, _, _, _, ht₁, _, hε₁, _, _⟩ := inv_pairAt ht
    simp only [activeRegions, List.mem_append, not_or] at hρ₀_act
    exact ih ht₁ hwt hρ₀_live (fun h => hρ₀_eff (hε₁ h)) hρ₀_act.1 rfl rfl
  | pairCongR _ _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨_, _, _, _, _, _, _, _, ht₂, _, hε₂, _⟩ := inv_pairAt ht
    simp only [activeRegions, List.mem_append, not_or] at hρ₀_act
    exact ih ht₂ hwt hρ₀_live (fun h => hρ₀_eff (hε₂ h)) hρ₀_act.2 rfl rfl
  | @fstCong e₁ e₁' _ _ _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨_, _, _, hte, hε₁, _⟩ := inv_fst ht
    exact ih (e := e₁) (e' := e₁') hte hwt hρ₀_live (fun h => hρ₀_eff (hε₁ h)) hρ₀_act rfl rfl
  | @sndCong e₁ e₁' _ _ _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨_, _, _, hte, hε₁, _⟩ := inv_snd ht
    exact ih (e := e₁) (e' := e₁') hte hwt hρ₀_live (fun h => hρ₀_eff (hε₁ h)) hρ₀_act rfl rfl
  | appCongL _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨_, _, _, _, _, ht₁, _, hε₁, _, _, _⟩ := inv_app ht
    simp only [activeRegions, List.mem_append, not_or] at hρ₀_act
    exact ih ht₁ hwt hρ₀_live (fun h => hρ₀_eff (hε₁ h)) hρ₀_act.1 rfl rfl
  | appCongR _ _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨_, _, _, _, _, _, ht₂, _, hε₂, _, _⟩ := inv_app ht
    simp only [activeRegions, List.mem_append, not_or] at hρ₀_act
    exact ih ht₂ hwt hρ₀_live (fun h => hρ₀_eff (hε₂ h)) hρ₀_act.2 rfl rfl
  | @inRegionCong ρ e₁ e₁' σ σ' _ ih =>
    cases hc₁; cases hc₂
    have hte := inv_inRegion ht
    simp only [activeRegions, List.mem_cons, not_or] at hρ₀_act
    have hne : ρ₀ ∉ insert ρ ε := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hρ₀_act.1, hρ₀_eff⟩
    exact ih (e := e₁) (e' := e₁') hte hwt hρ₀_live hne hρ₀_act.2 rfl rfl
  | @rappCong e₁ e₁' _ _ _ _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨_, _, _, _, _, _, hte, hε₁, _⟩ := inv_rapp ht
    exact ih (e := e₁) (e' := e₁') hte hwt hρ₀_live (fun h => hρ₀_eff (hε₁ h)) hρ₀_act rfl rfl
  | _ => cases hc₂

/-! ## Section 6: Configuration Invariant (`ConfigOk`), Progress, & Preservation -/

/-- Complete runtime configuration invariant preserved across every step of the region machine:
1. `typed`: closed expression `e` has type `τ` and active effect `ε` under store typing `st`;
2. `storeWt`: store `σ` is well-typed against `st`;
3. `effLive`: every region in the active effect `ε` is currently live in `σ`;
4. `noSusp`: no suspended `inRegion` frames appear inside un-evaluated binders;
5. `actNodup`: all active `inRegion` stack frames own pairwise distinct regions;
6. `actLiveDisjoint`: every active `inRegion` frame owns a currently live region disjoint from
   the outer ambient effect `ε`. -/
structure ConfigOk (st : StoreTy) (σ : RStore) (e : RExpr) (τ : RTy) (ε : Eff) : Prop where
  typed : HasEffectType [] st e τ ε
  storeWt : StoreWellTyped st σ
  effLive : ε ⊆ liveRegions σ
  noSusp : NoSuspendedInRegion e
  actNodup : (activeRegions e).Nodup
  actLiveDisjoint : ∀ ρ ∈ activeRegions e, ρ ∈ liveRegions σ ∧ ρ ∉ ε

/-- Any closed well-typed source program (`NoInRegion e`) with `ε ⊆ liveRegions σ` and
`StoreWellTyped st σ` immediately satisfies `ConfigOk`. -/
theorem configOk_of_source {st : StoreTy} {σ : RStore} {e : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType [] st e τ ε)
    (hwt : StoreWellTyped st σ)
    (hlive : ε ⊆ liveRegions σ)
    (hno : NoInRegion e) :
    ConfigOk st σ e τ ε where
  typed := ht
  storeWt := hwt
  effLive := hlive
  noSusp := noInRegion_implies_noSuspended hno
  actNodup := by rw [activeRegions_of_noInRegion hno]; exact List.nodup_nil
  actLiveDisjoint := fun _ h => by rw [activeRegions_of_noInRegion hno] at h; cases h

/-- **Single-Step Progress and Zero-Fault Theorem (`tt97_progress`):**
every configuration satisfying `ConfigOk st σ e τ ε` is either a value `IsVal e` OR takes a
non-faulting step `RStep (.ok e σ) (.ok e' σ')` — and NEVER takes any fault step (neither a
dangling-pointer fault nor a type error)! -/
theorem tt97_progress {st : StoreTy} {σ : RStore} {e : RExpr} {τ : RTy} {ε : Eff}
    (hok : ConfigOk st σ e τ ε) :
    (IsVal e ∨ ∃ e' σ', RStep (.ok e σ) (.ok e' σ')) ∧
    (∀ k, ¬ RStep (.ok e σ) (.fault k)) := by
  have hstep : IsVal e ∨ ∃ e' σ', RStep (.ok e σ) (.ok e' σ') := by
    induction e generalizing τ ε with
    | intLit _ | loc _ _ | rabs _ => exact Or.inl rfl
    | var x =>
      -- A free variable cannot be typed in the empty context `[]`.
      exfalso
      have hvar : ∀ {Γ st x τ ε}, HasEffectType Γ st (.var x) τ ε → (Γ[x]?).isSome := by
        intro Γ st x τ ε ht
        generalize heq : RExpr.var x = e₀ at ht
        induction ht with
        | var hx _ => cases heq; simp [hx]
        | sub _ _ ih => exact ih heq
        | _ => cases heq
      have := hvar hok.typed
      simp at this
    | lamAt r body _ =>
      right
      obtain ⟨ρ, _, _, _, hr, _, _, _, hρε⟩ := inv_lamAt hok.typed
      subst hr
      have hρ_live : ρ ∈ liveRegions σ := hok.effLive hρε
      obtain ⟨a, σ', ha⟩ := allocObj_of_live (obj := .closVal body) hok.storeWt.nodup hρ_live
      exact ⟨.loc ρ a, σ', .lamAlloc ha⟩
    | pairAt r e₁ e₂ ih₁ ih₂ =>
      right
      obtain ⟨ρ, τ₁, τ₂, ε₁, ε₂, hr, _, ht₁, ht₂, hε₁, hε₂, hρε⟩ := inv_pairAt hok.typed
      subst hr
      have hact := hok.actNodup
      simp only [activeRegions, List.nodup_append] at hact
      have hok₁ : ConfigOk st σ e₁ τ₁ ε :=
        { typed := .sub ht₁ hε₁
          storeWt := hok.storeWt
          effLive := hok.effLive
          noSusp := hok.noSusp.1
          actNodup := hact.1
          actLiveDisjoint := fun r hr => hok.actLiveDisjoint r (List.mem_append_left _ hr) }
      rcases ih₁ hok₁ with hv₁ | ⟨e₁', σ', hs₁⟩
      · have hok₂ : ConfigOk st σ e₂ τ₂ ε :=
          { typed := .sub ht₂ hε₂
            storeWt := hok.storeWt
            effLive := hok.effLive
            noSusp := hok.noSusp.2
            actNodup := hact.2.1
            actLiveDisjoint := fun r hr => hok.actLiveDisjoint r (List.mem_append_right _ hr) }
        rcases ih₂ hok₂ with hv₂ | ⟨e₂', σ', hs₂⟩
        · have hρ_live : ρ ∈ liveRegions σ := hok.effLive hρε
          obtain ⟨a, σ', ha⟩ :=
            allocObj_of_live (obj := .pairVal e₁ e₂) hok.storeWt.nodup hρ_live
          exact ⟨.loc ρ a, σ', .pairAlloc hv₁ hv₂ ha⟩
        · exact ⟨.pairAt (.fvar ρ) e₁ e₂', σ', .pairCongR hv₁ hs₂⟩
      · exact ⟨.pairAt (.fvar ρ) e₁' e₂, σ', .pairCongL hs₁⟩
    | fst e ih =>
      right
      obtain ⟨τ₂, ρ, ε₁, hte, hε₁, hρε⟩ := inv_fst hok.typed
      have hok₁ : ConfigOk st σ e (.pair τ τ₂ (.fvar ρ)) ε :=
        { typed := .sub hte hε₁
          storeWt := hok.storeWt
          effLive := hok.effLive
          noSusp := hok.noSusp
          actNodup := hok.actNodup
          actLiveDisjoint := hok.actLiveDisjoint }
      rcases ih hok₁ with hv | ⟨e', σ', hs⟩
      · obtain ⟨a, rfl, hst, _, _⟩ := canonical_pair hte hv
        have hρ_live : ρ ∈ liveRegions σ := hok.effLive hρε
        obtain ⟨obj, hlkp, hwt_obj⟩ := storeWellTyped_lookup hok.storeWt hρ_live hst
        cases obj with
        | pairVal v₁ v₂ => exact ⟨v₁, σ, .fstProj hlkp⟩
        | closVal _ => exact False.elim hwt_obj
      · exact ⟨.fst e', σ', .fstCong hs⟩
    | snd e ih =>
      right
      obtain ⟨τ₁, ρ, ε₁, hte, hε₁, hρε⟩ := inv_snd hok.typed
      have hok₁ : ConfigOk st σ e (.pair τ₁ τ (.fvar ρ)) ε :=
        { typed := .sub hte hε₁
          storeWt := hok.storeWt
          effLive := hok.effLive
          noSusp := hok.noSusp
          actNodup := hok.actNodup
          actLiveDisjoint := hok.actLiveDisjoint }
      rcases ih hok₁ with hv | ⟨e', σ', hs⟩
      · obtain ⟨a, rfl, hst, _, _⟩ := canonical_pair hte hv
        have hρ_live : ρ ∈ liveRegions σ := hok.effLive hρε
        obtain ⟨obj, hlkp, hwt_obj⟩ := storeWellTyped_lookup hok.storeWt hρ_live hst
        cases obj with
        | pairVal v₁ v₂ => exact ⟨v₂, σ, .sndProj hlkp⟩
        | closVal _ => exact False.elim hwt_obj
      · exact ⟨.snd e', σ', .sndCong hs⟩
    | app e₁ e₂ ih₁ ih₂ =>
      right
      obtain ⟨τ₁, ρ, ε₁, ε₂, ε_f, ht₁, ht₂, hε₁, hε₂, hρε, _⟩ := inv_app hok.typed
      have hact := hok.actNodup
      simp only [activeRegions, List.nodup_append] at hact
      have hok₁ : ConfigOk st σ e₁ (.arrow τ₁ (effToSyn ε_f) τ (.fvar ρ)) ε :=
        { typed := .sub ht₁ hε₁
          storeWt := hok.storeWt
          effLive := hok.effLive
          noSusp := hok.noSusp.1
          actNodup := hact.1
          actLiveDisjoint := fun r hr => hok.actLiveDisjoint r (List.mem_append_left _ hr) }
      rcases ih₁ hok₁ with hv₁ | ⟨e₁', σ', hs₁⟩
      · have hok₂ : ConfigOk st σ e₂ τ₁ ε :=
          { typed := .sub ht₂ hε₂
            storeWt := hok.storeWt
            effLive := hok.effLive
            noSusp := hok.noSusp.2
            actNodup := hact.2.1
            actLiveDisjoint := fun r hr => hok.actLiveDisjoint r (List.mem_append_right _ hr) }
        rcases ih₂ hok₂ with hv₂ | ⟨e₂', σ', hs₂⟩
        · obtain ⟨a, rfl, hst, _, _⟩ := canonical_arrow ht₁ hv₁
          have hρ_live : ρ ∈ liveRegions σ := hok.effLive hρε
          obtain ⟨obj, hlkp, hwt_obj⟩ := storeWellTyped_lookup hok.storeWt hρ_live hst
          cases obj with
          | closVal body => exact ⟨substTerm0 e₂ body, σ, .appBeta hv₂ hlkp⟩
          | pairVal _ _ => exact False.elim hwt_obj
        · exact ⟨.app e₁ e₂', σ', .appCongR hv₁ hs₂⟩
      · exact ⟨.app e₁' e₂, σ', .appCongL hs₁⟩
    | letregion body _ =>
      right
      exact ⟨.inRegion σ.nextReg (openRegExpr 0 σ.nextReg body), (allocRegion σ).2, .letregionEnter⟩
    | inRegion ρ₀ e ih =>
      right
      have hte := inv_inRegion hok.typed
      have hact := hok.actNodup
      simp only [activeRegions, List.nodup_cons] at hact
      have hρ₀_live : ρ₀ ∈ liveRegions σ := (hok.actLiveDisjoint ρ₀ List.mem_cons_self).1
      have hok₁ : ConfigOk st σ e τ (insert ρ₀ ε) :=
        { typed := hte
          storeWt := hok.storeWt
          effLive := Finset.insert_subset hρ₀_live hok.effLive
          noSusp := hok.noSusp
          actNodup := hact.2
          actLiveDisjoint := fun r hr =>
            let ⟨hl, hne⟩ := hok.actLiveDisjoint r (List.mem_cons_of_mem _ hr)
            ⟨hl, by
              simp only [Finset.mem_insert, not_or]
              exact ⟨fun heq => hact.1 (heq ▸ hr), hne⟩⟩ }
      rcases ih hok₁ with hv | ⟨e', σ', hs⟩
      · exact ⟨e, deallocRegion ρ₀ σ, .inRegionExit hv⟩
      · exact ⟨.inRegion ρ₀ e', σ', .inRegionCong hs⟩
    | rapp e r ih =>
      right
      obtain ⟨ε₀, τ₀, ε₁, ρ, hr, _, hte, hε₁, _⟩ := inv_rapp hok.typed
      subst hr
      have hok₁ : ConfigOk st σ e (.forallR ε₀ τ₀) ε :=
        { typed := .sub hte hε₁
          storeWt := hok.storeWt
          effLive := hok.effLive
          noSusp := hok.noSusp
          actNodup := hok.actNodup
          actLiveDisjoint := hok.actLiveDisjoint }
      rcases ih hok₁ with hv | ⟨e', σ', hs⟩
      · obtain ⟨body, _, rfl, _, _, _⟩ := canonical_forallR hte hv
        exact ⟨openRegExpr 0 ρ body, σ, .rappBeta⟩
      · exact ⟨.rapp e' (.fvar ρ), σ', .rappCong hs⟩
  refine ⟨hstep, fun k hfault => ?_⟩
  rcases hstep with hv | ⟨e', σ', hok_step⟩
  · exact not_rstep_of_isVal hv hfault
  · have heq := rstep_deterministic hok_step hfault
    cases heq

/-- **Single-Step Subject Reduction / Preservation Theorem (`tt97_preservation`):**
every non-faulting step `RStep (.ok e σ) (.ok e' σ')` from a well-formed configuration
`ConfigOk st σ e τ ε` preserves `ConfigOk st' σ' e' τ ε` for a monotonic store-typing
extension `StoreTyExt st st'` — even across region allocation (`allocRegion`) and deterministic
deallocation (`deallocRegion`)! -/
theorem tt97_preservation {st : StoreTy} {σ σ' : RStore} {e e' : RExpr} {τ : RTy} {ε : Eff}
    (hok : ConfigOk st σ e τ ε)
    (hs : RStep (.ok e σ) (.ok e' σ')) :
    ∃ st', StoreTyExt st st' ∧ ConfigOk st' σ' e' τ ε := by
  have hlock := rstep_stack_lockstep hok.storeWt hok.noSusp hok.actNodup
    (fun r hr => (hok.actLiveDisjoint r hr).1) hs
  have hsusp' := rstep_preserves_noSuspended hok.storeWt hok.noSusp hs
  have heffLive' : ε ⊆ liveRegions σ' := by
    intro r hr
    have hrlive : r ∈ liveRegions σ := hok.effLive hr
    have hrnot : r ∉ activeRegions e := fun hact => (hok.actLiveDisjoint r hact).2 hr
    exact hlock.2.2.2.1 r hrlive hrnot
  have hactDisj' : ∀ ρ ∈ activeRegions e', ρ ∈ liveRegions σ' ∧ ρ ∉ ε := by
    intro ρ hρ
    refine ⟨hlock.2.1 ρ hρ, fun hρε => ?_⟩
    rcases hlock.2.2.1 ρ hρ with h1 | ⟨_, hnotlive⟩
    · exact (hok.actLiveDisjoint ρ h1).2 hρε
    · exact hnotlive (hok.effLive hρε)
  -- It remains solely to establish `∃ st', StoreTyExt st st' ∧ HasEffectType [] st' e' τ ε ∧
  -- StoreWellTyped st' σ'`, which follows by induction on `hs`!
  suffices hcore :
      ∃ st', StoreTyExt st st' ∧ HasEffectType [] st' e' τ ε ∧ StoreWellTyped st' σ' by
    obtain ⟨st', hext, ht', hwt'⟩ := hcore
    exact ⟨st', hext,
      { typed := ht'
        storeWt := hwt'
        effLive := heffLive'
        noSusp := hsusp'
        actNodup := hlock.1
        actLiveDisjoint := hactDisj' }⟩
  clear hlock hsusp' heffLive' hactDisj'
  generalize hc₁ : Config.ok e σ = c₁ at hs
  generalize hc₂ : Config.ok e' σ' = c₂ at hs
  induction hs generalizing st e e' σ σ' τ ε with
  | @lamAlloc ρ a body σ σ' ha =>
    cases hc₁; cases hc₂
    obtain ⟨ρ', τ₁, τ₂, ε_b, hr, rfl, hlc₁, hbody, _⟩ := inv_lamAt hok.typed
    cases hr
    have hlc₂ : TyLcAt 0 τ₂ := (hasEffectType_lc hbody).1
    have hobj : HeapObjWellTyped st (.closVal body) (.closTy τ₁ ε_b τ₂) :=
      ⟨hok.noSusp, hbody⟩
    obtain ⟨hext, hwt'⟩ :=
      storeWellTyped_allocObj (hty := .closTy τ₁ ε_b τ₂) hok.storeWt ha ⟨hlc₁, hlc₂⟩ hobj
    refine ⟨extendStoreTy st ρ a (.closTy τ₁ ε_b τ₂), hext, ?_, hwt'⟩
    have hst' : extendStoreTy st ρ a (.closTy τ₁ ε_b τ₂) ρ a = some (.closTy τ₁ ε_b τ₂) := by
      simp [extendStoreTy]
    exact .sub (.locClos hst' hlc₁ hlc₂) (Finset.empty_subset ε)
  | @pairAlloc ρ a v₁ v₂ σ σ' hv₁ hv₂ ha =>
    cases hc₁; cases hc₂
    obtain ⟨ρ', τ₁, τ₂, _, _, hr, rfl, ht₁, ht₂, _, _, _⟩ := inv_pairAt hok.typed
    cases hr
    have hlc₁ : TyLcAt 0 τ₁ := (hasEffectType_lc ht₁).1
    have hlc₂ : TyLcAt 0 τ₂ := (hasEffectType_lc ht₂).1
    have hno₁ : NoInRegion v₁ := isVal_noSuspended_implies_noInRegion hv₁ hok.noSusp.1
    have hno₂ : NoInRegion v₂ := isVal_noSuspended_implies_noInRegion hv₂ hok.noSusp.2
    have hobj : HeapObjWellTyped st (.pairVal v₁ v₂) (.pairTy τ₁ τ₂) :=
      ⟨hv₁, hv₂, hno₁, hno₂, hasEffectType_val_pure ht₁ hv₁, hasEffectType_val_pure ht₂ hv₂⟩
    obtain ⟨hext, hwt'⟩ :=
      storeWellTyped_allocObj (hty := .pairTy τ₁ τ₂) hok.storeWt ha ⟨hlc₁, hlc₂⟩ hobj
    refine ⟨extendStoreTy st ρ a (.pairTy τ₁ τ₂), hext, ?_, hwt'⟩
    have hst' : extendStoreTy st ρ a (.pairTy τ₁ τ₂) ρ a = some (.pairTy τ₁ τ₂) := by
      simp [extendStoreTy]
    exact .sub (.locPair hst' hlc₁ hlc₂) (Finset.empty_subset ε)
  | @fstProj ρ a v₁ v₂ σ hl =>
    cases hc₁; cases hc₂
    obtain ⟨τ₂, ρ', _, hte, _, hρε⟩ := inv_fst hok.typed
    obtain ⟨a', hloc, hst, _, _⟩ := canonical_pair hte rfl
    cases hloc
    obtain ⟨obj, hlkp, hwt_obj⟩ := storeWellTyped_lookup hok.storeWt (hok.effLive hρε) hst
    rw [hl] at hlkp; cases hlkp
    exact ⟨st, storeTyExt_refl st, .sub hwt_obj.2.2.2.2.1 (Finset.empty_subset ε), hok.storeWt⟩
  | @sndProj ρ a v₁ v₂ σ hl =>
    cases hc₁; cases hc₂
    obtain ⟨τ₁, ρ', _, hte, _, hρε⟩ := inv_snd hok.typed
    obtain ⟨a', hloc, hst, _, _⟩ := canonical_pair hte rfl
    cases hloc
    obtain ⟨obj, hlkp, hwt_obj⟩ := storeWellTyped_lookup hok.storeWt (hok.effLive hρε) hst
    rw [hl] at hlkp; cases hlkp
    exact ⟨st, storeTyExt_refl st, .sub hwt_obj.2.2.2.2.2 (Finset.empty_subset ε), hok.storeWt⟩
  | @appBeta ρ a body v₂ σ hv₂ hl =>
    cases hc₁; cases hc₂
    obtain ⟨τ₁, ρ', _, _, ε_f, ht₁, ht₂, _, _, hρε, hεf⟩ := inv_app hok.typed
    obtain ⟨a', hloc, hst, _, _⟩ := canonical_arrow ht₁ rfl
    cases hloc
    obtain ⟨obj, hlkp, hwt_obj⟩ := storeWellTyped_lookup hok.storeWt (hok.effLive hρε) hst
    rw [hl] at hlkp; cases hlkp
    have hno_v₂ : NoInRegion v₂ := isVal_noSuspended_implies_noInRegion hv₂ hok.noSusp.2
    have hsub := hasEffectType_substTerm0 hwt_obj.2 hwt_obj.1 (hasEffectType_val_pure ht₂ hv₂) hno_v₂
    exact ⟨st, storeTyExt_refl st, .sub hsub hεf, hok.storeWt⟩
  | @letregionEnter body σ =>
    cases hc₁; cases hc₂
    obtain ⟨bound, hb⟩ := hok.storeWt.stFiniteBound
    have hopen := hasEffectType_letregion_open_fresh (ρ_new := σ.nextReg) hok.typed hok.noSusp hb
    exact ⟨st, storeTyExt_refl st, .inRegion hopen, storeWellTyped_allocRegion hok.storeWt⟩
  | @inRegionExit ρ₀ v σ hv =>
    cases hc₁; cases hc₂
    have hte := inv_inRegion hok.typed
    exact ⟨st, storeTyExt_refl st, .sub (hasEffectType_val_pure hte hv) (Finset.empty_subset ε),
      storeWellTyped_deallocRegion ρ₀ hok.storeWt⟩
  | @rappBeta body ρ σ =>
    cases hc₁; cases hc₂
    obtain ⟨ε₀, τ₀, _, ρ', hr, rfl, hte, _, hε₀⟩ := inv_rapp hok.typed
    cases hr
    obtain ⟨bound, hb⟩ := hok.storeWt.stFiniteBound
    have hopen := hasEffectType_rabs_open_any (ρ_arg := ρ) hte hok.noSusp hb
    exact ⟨st, storeTyExt_refl st, .sub hopen hε₀, hok.storeWt⟩
  | @pairCongL r e₁ e₁' e₂ σ σ' _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨ρ, τ₁, τ₂, ε₁, ε₂, hr, rfl, ht₁, ht₂, hε₁, hε₂, hρε⟩ := inv_pairAt hok.typed
    subst hr
    have hact := hok.actNodup
    simp only [activeRegions, List.nodup_append] at hact
    have hok₁ : ConfigOk st σ e₁ τ₁ ε :=
      { typed := .sub ht₁ hε₁
        storeWt := hok.storeWt
        effLive := hok.effLive
        noSusp := hok.noSusp.1
        actNodup := hact.1
        actLiveDisjoint := fun r hr => hok.actLiveDisjoint r (List.mem_append_left _ hr) }
    obtain ⟨st', hext, ht₁', hwt'⟩ := ih (e := e₁) (e' := e₁') hok₁ rfl rfl
    have ht₂' := hasEffectType_store_ext ht₂ hext
    have hpair := HasEffectType.pairAt (ρ := ρ) ht₁' ht₂'
    have hsub : ε ∪ ε₂ ∪ effPut ρ ⊆ ε := by
      intro r hr
      simp only [Finset.mem_union, effPut, Finset.mem_singleton] at hr
      rcases hr with ((h | h) | rfl)
      · exact h
      · exact hε₂ h
      · exact hρε
    exact ⟨st', hext, .sub hpair hsub, hwt'⟩
  | @pairCongR r v₁ e₂ e₂' σ σ' _ _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨ρ, τ₁, τ₂, ε₁, ε₂, hr, rfl, ht₁, ht₂, hε₁, hε₂, hρε⟩ := inv_pairAt hok.typed
    subst hr
    have hact := hok.actNodup
    simp only [activeRegions, List.nodup_append] at hact
    have hok₂ : ConfigOk st σ e₂ τ₂ ε :=
      { typed := .sub ht₂ hε₂
        storeWt := hok.storeWt
        effLive := hok.effLive
        noSusp := hok.noSusp.2
        actNodup := hact.2.1
        actLiveDisjoint := fun r hr => hok.actLiveDisjoint r (List.mem_append_right _ hr) }
    obtain ⟨st', hext, ht₂', hwt'⟩ := ih (e := e₂) (e' := e₂') hok₂ rfl rfl
    have ht₁' := hasEffectType_store_ext ht₁ hext
    have hpair := HasEffectType.pairAt (ρ := ρ) ht₁' ht₂'
    have hsub : ε₁ ∪ ε ∪ effPut ρ ⊆ ε := by
      intro r hr
      simp only [Finset.mem_union, effPut, Finset.mem_singleton] at hr
      rcases hr with ((h | h) | rfl)
      · exact hε₁ h
      · exact h
      · exact hρε
    exact ⟨st', hext, .sub hpair hsub, hwt'⟩
  | @fstCong e₁ e₁' σ σ' _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨τ₂, ρ, ε₁, hte, hε₁, hρε⟩ := inv_fst hok.typed
    have hok₁ : ConfigOk st σ e₁ (.pair τ τ₂ (.fvar ρ)) ε :=
      { typed := .sub hte hε₁
        storeWt := hok.storeWt
        effLive := hok.effLive
        noSusp := hok.noSusp
        actNodup := hok.actNodup
        actLiveDisjoint := hok.actLiveDisjoint }
    obtain ⟨st', hext, hte', hwt'⟩ := ih (e := e₁) (e' := e₁') hok₁ rfl rfl
    have hsub : ε ∪ effGet ρ ⊆ ε := by
      intro r hr
      simp only [Finset.mem_union, effGet, Finset.mem_singleton] at hr
      rcases hr with h | rfl
      · exact h
      · exact hρε
    exact ⟨st', hext, .sub (.fst hte') hsub, hwt'⟩
  | @sndCong e₁ e₁' σ σ' _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨τ₁, ρ, ε₁, hte, hε₁, hρε⟩ := inv_snd hok.typed
    have hok₁ : ConfigOk st σ e₁ (.pair τ₁ τ (.fvar ρ)) ε :=
      { typed := .sub hte hε₁
        storeWt := hok.storeWt
        effLive := hok.effLive
        noSusp := hok.noSusp
        actNodup := hok.actNodup
        actLiveDisjoint := hok.actLiveDisjoint }
    obtain ⟨st', hext, hte', hwt'⟩ := ih (e := e₁) (e' := e₁') hok₁ rfl rfl
    have hsub : ε ∪ effGet ρ ⊆ ε := by
      intro r hr
      simp only [Finset.mem_union, effGet, Finset.mem_singleton] at hr
      rcases hr with h | rfl
      · exact h
      · exact hρε
    exact ⟨st', hext, .sub (.snd hte') hsub, hwt'⟩
  | @appCongL e₁ e₁' e₂ σ σ' _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨τ₁, ρ, ε₁, ε₂, ε_f, ht₁, ht₂, hε₁, hε₂, hρε, hεf⟩ := inv_app hok.typed
    have hact := hok.actNodup
    simp only [activeRegions, List.nodup_append] at hact
    have hok₁ : ConfigOk st σ e₁ (.arrow τ₁ (effToSyn ε_f) τ (.fvar ρ)) ε :=
      { typed := .sub ht₁ hε₁
        storeWt := hok.storeWt
        effLive := hok.effLive
        noSusp := hok.noSusp.1
        actNodup := hact.1
        actLiveDisjoint := fun r hr => hok.actLiveDisjoint r (List.mem_append_left _ hr) }
    obtain ⟨st', hext, ht₁', hwt'⟩ := ih (e := e₁) (e' := e₁') hok₁ rfl rfl
    have ht₂' := hasEffectType_store_ext ht₂ hext
    have hsub : ε ∪ ε₂ ∪ effGet ρ ∪ ε_f ⊆ ε := by
      intro r hr
      simp only [Finset.mem_union, effGet, Finset.mem_singleton] at hr
      rcases hr with (((h | h) | rfl) | h)
      · exact h
      · exact hε₂ h
      · exact hρε
      · exact hεf h
    exact ⟨st', hext, .sub (.app ht₁' ht₂') hsub, hwt'⟩
  | @appCongR v₁ e₂ e₂' σ σ' _ _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨τ₁, ρ, ε₁, ε₂, ε_f, ht₁, ht₂, hε₁, hε₂, hρε, hεf⟩ := inv_app hok.typed
    have hact := hok.actNodup
    simp only [activeRegions, List.nodup_append] at hact
    have hok₂ : ConfigOk st σ e₂ τ₁ ε :=
      { typed := .sub ht₂ hε₂
        storeWt := hok.storeWt
        effLive := hok.effLive
        noSusp := hok.noSusp.2
        actNodup := hact.2.1
        actLiveDisjoint := fun r hr => hok.actLiveDisjoint r (List.mem_append_right _ hr) }
    obtain ⟨st', hext, ht₂', hwt'⟩ := ih (e := e₂) (e' := e₂') hok₂ rfl rfl
    have ht₁' := hasEffectType_store_ext ht₁ hext
    have hsub : ε₁ ∪ ε ∪ effGet ρ ∪ ε_f ⊆ ε := by
      intro r hr
      simp only [Finset.mem_union, effGet, Finset.mem_singleton] at hr
      rcases hr with (((h | h) | rfl) | h)
      · exact hε₁ h
      · exact h
      · exact hρε
      · exact hεf h
    exact ⟨st', hext, .sub (.app ht₁' ht₂') hsub, hwt'⟩
  | @inRegionCong ρ₀ e₁ e₁' σ σ' _ ih =>
    cases hc₁; cases hc₂
    have hte := inv_inRegion hok.typed
    have hact := hok.actNodup
    simp only [activeRegions, List.nodup_cons] at hact
    have hρ₀_live : ρ₀ ∈ liveRegions σ := (hok.actLiveDisjoint ρ₀ List.mem_cons_self).1
    have hok₁ : ConfigOk st σ e₁ τ (insert ρ₀ ε) :=
      { typed := hte
        storeWt := hok.storeWt
        effLive := Finset.insert_subset hρ₀_live hok.effLive
        noSusp := hok.noSusp
        actNodup := hact.2
        actLiveDisjoint := fun r hr =>
          let ⟨hl, hne⟩ := hok.actLiveDisjoint r (List.mem_cons_of_mem _ hr)
          ⟨hl, by
            simp only [Finset.mem_insert, not_or]
            exact ⟨fun heq => hact.1 (heq ▸ hr), hne⟩⟩ }
    obtain ⟨st', hext, hte', hwt'⟩ := ih (e := e₁) (e' := e₁') hok₁ rfl rfl
    exact ⟨st', hext, .inRegion hte', hwt'⟩
  | @rappCong e₁ e₁' r σ σ' _ ih =>
    cases hc₁; cases hc₂
    obtain ⟨ε₀, τ₀, ε₁, ρ, hr, rfl, hte, hε₁, hε₀⟩ := inv_rapp hok.typed
    subst hr
    have hok₁ : ConfigOk st σ e₁ (.forallR ε₀ τ₀) ε :=
      { typed := .sub hte hε₁
        storeWt := hok.storeWt
        effLive := hok.effLive
        noSusp := hok.noSusp
        actNodup := hok.actNodup
        actLiveDisjoint := hok.actLiveDisjoint }
    obtain ⟨st', hext, hte', hwt'⟩ := ih (e := e₁) (e' := e₁') hok₁ rfl rfl
    have hsub : ε ∪ freeRegsSynEff (openSynEff 0 ρ ε₀) ⊆ ε := by
      intro r hr
      simp only [Finset.mem_union] at hr
      rcases hr with h | h
      · exact h
      · exact hε₀ h
    exact ⟨st', hext, .sub (.rapp hte') hsub, hwt'⟩
  | _ => cases hc₂

/-- **Deep Non-Escape Preservation for Pair/Integer Data Types:**
inductive predicate identifying pure data types built from `int` and `pair` (no closures). -/
def IsDataTy : RTy → Prop
  | .int => True
  | .pair τ₁ τ₂ _ => IsDataTy τ₁ ∧ IsDataTy τ₂
  | .arrow _ _ _ _ => False
  | .forallR _ _ => False

/-- Inductive reachability predicate asserting that every heap pointer transitively reachable
from data value `v` in store `σ` lies inside the region set `R`. -/
inductive DataReachableIn (σ : RStore) (R : Finset Region) : RExpr → Prop where
  | intLit (n : Int) : DataReachableIn σ R (.intLit n)
  | pairLoc {ρ a v₁ v₂} :
      ρ ∈ R →
      lookupObj ρ a σ = some (.pairVal v₁ v₂) →
      DataReachableIn σ R v₁ →
      DataReachableIn σ R v₂ →
      DataReachableIn σ R (.loc ρ a)

/-- **Deep Non-Escape Preservation Lemma (`non_escape_data_reachable`):**
if a closed value `v` has data type `τ` (`IsDataTy τ`) with `freeRegsTy τ ⊆ liveRegions σ`
under `StoreWellTyped st σ`, then EVERY heap pointer transitively reachable from `v` in `σ`
belongs to `freeRegsTy τ`! Consequently, any deallocated region `ρ ∉ freeRegsTy τ` is
**completely unreachable** from `v`! -/
theorem non_escape_data_reachable {st : StoreTy} {σ : RStore} {v : RExpr} {τ : RTy} {ε : Eff}
    (ht : HasEffectType [] st v τ ε)
    (hv : IsVal v)
    (hdata : IsDataTy τ)
    (hwt : StoreWellTyped st σ)
    (hlive : freeRegsTy τ ⊆ liveRegions σ) :
    DataReachableIn σ (freeRegsTy τ) v := by
  induction τ generalizing v ε with
  | int =>
    obtain ⟨n, rfl⟩ := canonical_int ht hv
    exact .intLit n
  | pair τ₁ τ₂ r ih₁ ih₂ =>
    have hlc := (hasEffectType_lc ht).1
    cases r with
    | bvar j => simp [TyLcAt, RegRef.lcAt] at hlc
    | fvar ρ =>
      obtain ⟨a, rfl, hst, _, _⟩ := canonical_pair ht hv
      have hρ_mem : ρ ∈ freeRegsTy (.pair τ₁ τ₂ (.fvar ρ)) := by
        simp [freeRegsTy, RegRef.freeRegs]
      have hρ_live : ρ ∈ liveRegions σ := hlive hρ_mem
      obtain ⟨obj, hlkp, hwt_obj⟩ := storeWellTyped_lookup hwt hρ_live hst
      cases obj with
      | closVal _ => exact False.elim hwt_obj
      | pairVal v₁ v₂ =>
        have hsub₁ : freeRegsTy τ₁ ⊆ freeRegsTy (.pair τ₁ τ₂ (.fvar ρ)) := by
          intro x hx; simp [freeRegsTy, hx]
        have hsub₂ : freeRegsTy τ₂ ⊆ freeRegsTy (.pair τ₁ τ₂ (.fvar ρ)) := by
          intro x hx; simp [freeRegsTy, hx]
        have hr₁ := ih₁ hwt_obj.2.2.2.2.1 hwt_obj.1 hdata.1 (Finset.Subset.trans hsub₁ hlive)
        have hr₂ := ih₂ hwt_obj.2.2.2.2.2 hwt_obj.2.1 hdata.2 (Finset.Subset.trans hsub₂ hlive)
        have mono : ∀ {R₁ R₂ : Finset Region} {e : RExpr},
            R₁ ⊆ R₂ → DataReachableIn σ R₁ e → DataReachableIn σ R₂ e := by
          intro R₁ R₂ e hsub hd
          induction hd with
          | intLit n => exact .intLit n
          | pairLoc hm hl _ _ iha ihb => exact .pairLoc (hsub hm) hl iha ihb
        exact .pairLoc hρ_mem hlkp (mono hsub₁ hr₁) (mono hsub₂ hr₂)
  | arrow _ _ _ _ => exact False.elim hdata
  | forallR _ _ => exact False.elim hdata

end PNP.TT97RegionStoreSemanticsCore
