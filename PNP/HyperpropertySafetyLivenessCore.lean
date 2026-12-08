/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Order
import PNP.Buchi62OmegaAutomataCore

/-!
# Hyperproperties: Topological Safety–Liveness Decomposition, `k`-Safety, and Separations

This module formalizes the mathematical foundations of hyperproperties following
Michael R. Clarkson and Fred B. Schneider, *"Hyperproperties"*, *Journal of Computer Security*
**18**(6):1157–1210 (2010), `doi:10.3233/JCS-2009-0393`.

## Main Results

1. **Trace Properties, Hyperproperties, Observations, and Prefix Topology (Sections 1–2):**
   - Traces (`Trace Σ := ℕ → Σ`), finite prefixes (`FinTrace Σ := List Σ`), systems
     (`System Σ := Set (Trace Σ)`), trace properties (`TraceProp Σ := Set (Trace Σ)`),
     hyperproperties (`HyperProp Σ := Set (System Σ)`), and the trace-property lift
     `liftTraceProp P := { T | T ⊆ P }` (`IsTraceHyperProp`).
   - Finite observations (`Obs Σ := Finset (List Σ)`), observation satisfaction
     `ObsPrefix m T` (`∀ u ∈ m, ∃ t ∈ T, takeOmega u.length t = u`), basic open sets
     `obsOpen m`, closure operator `cl H`, and exact topological axioms for the lower
     Vietoris / Clarkson–Schneider observation topology (`subset_cl`, `cl_mono`, `cl_idemp`,
     `cl_union`, `cl_empty`, `cl_univ`, `isHypersafety_iff_cl_eq`, `isHyperliveness_iff_cl_eq_univ`).
2. **Alpern–Schneider & Clarkson–Schneider Safety–Liveness Decomposition (Section 3):**
   - Trace-level safety (`IsTraceSafety`), liveness (`IsTraceLiveness`), and Alpern–Schneider
     decomposition (`alpern_schneider_decomposition`).
   - Hyperproperty-level hypersafety (`IsHypersafety` via bad finite observations `m`),
     hyperliveness (`IsHyperliveness`: every finite observation `m` extends to some system
     `T ∈ H`), and the **Clarkson–Schneider Topological Decomposition Theorem**
     (`clarkson_schneider_decomposition`): every hyperproperty `H` is the intersection of a
     hypersafety property (`cl H`) and a hyperliveness property (`H ∪ (cl H)ᶜ`), together with
     closure properties (`isHypersafety_sInter`, `isHypersafety_union`,
     `isHyperliveness_union`, `isHyperliveness_superset`, `hyperliveness_not_closed_inter`).
3. **`k`-Safety, Closure Properties, and Strict `k`-Safety Hierarchy (Section 4):**
   - `IsKSafety k H` (every bad finite observation has cardinality `≤ k`, equivalently
     downward-closed and `k`-subset-determined).
   - Equivalence of `1`-safety with lifted trace safety (`isKSafety_one_iff_traceSafety`,
     including the exact subtlety for empty-system membership `∅ ∈ H`).
   - Monotonicity `k ≤ k' → IsKSafety k H → IsKSafety k' H`, intersection closure
     (`isKSafety_inter`), union of `k₁`-safety and `k₂`-safety lies in `(k₁ + k₂)`-safety
     (`isKSafety_union_add`), and **strict separation of the `k`-safety hierarchy** for every
     `k : ℕ` (`kSafety_strict_hierarchy`: cardinality-at-most-`k` systems `cardLeK k` are
     `(k + 1)`-safety but NOT `k`-safety).
4. **Canonical Security Hyperproperties & Explicit `4`-Trace Separation Witnesses (Section 5):**
   - Concrete formalizations of **Observational Determinism (`ObsDet`)** (`2`-safety, not a trace
     property), **Generalized Noninterference (`GNI`)** (hyperliveness, not hypersafety, not a
     trace property), **Noninference (`Noninf`)**, **Possibilistic Information Flow**, and
     **Bounded Mean / Average Response Time (`AvgBound`)** (strictly outside finite `k`-safety
     for all `k` yet still a genuine hyperproperty).
   - **Explicit `4`-Trace Hyperproperty Separation Witnesses (`four_trace_hyperproperty_separations`):**
     Concrete finite systems over `Bool` / `Bool × Bool` with explicit `4`-trace families separating
     trace properties from `2`-safety (`ObsDet`), `2`-safety from `3`-safety, `3`-safety from
     `4`-safety (`cardLeK 3`), and hypersafety from hyperliveness (`GNI`).

## Prior Art Credit

- Deducts `facebookresearch/atlas-lean` `Hyperproperties.lean` (3 trivial `iff` definitions).
- Builds on `PNP.Buchi62OmegaAutomataCore` (`OmegaWord`, `takeOmega`, `appendOmega`).
-/

set_option autoImplicit false

namespace PNP.HyperpropertySafetyLivenessCore

open PNP.Buchi62OmegaAutomataCore

/-! ## Section 1: Traces, Systems, Hyperproperties, and Finite Observations -/

/-- An infinite execution trace over alphabet `α` (`ℕ → Σ`). -/
abbrev Trace (α : Type) := OmegaWord α

/-- A finite execution prefix over alphabet `α`. -/
abbrev FinTrace (α : Type) := List α

/-- A system (set of traces) over alphabet `α`. -/
abbrev System (α : Type) := Set (Trace α)

/-- A trace property (set of traces) over alphabet `α`. -/
abbrev TraceProp (α : Type) := Set (Trace α)

/-- A hyperproperty (set of systems / sets of traces) over alphabet `α`. -/
abbrev HyperProp (α : Type) := Set (System α)

/-- Lifts a trace property `P` to the hyperproperty `{ T | T ⊆ P }`. -/
def liftTraceProp {α : Type} (P : TraceProp α) : HyperProp α :=
  { T | T ⊆ P }

/-- A hyperproperty `H` is a trace property (lifted) iff `H = liftTraceProp P` for some `P`. -/
def IsTraceHyperProp {α : Type} (H : HyperProp α) : Prop :=
  ∃ P : TraceProp α, H = liftTraceProp P

/-- Exact closure characterization of lifted trace properties: `H` is a lifted trace property
iff `H` is nonempty, downward-closed (`T' ⊆ T ∈ H → T' ∈ H`), and closed under arbitrary unions
(equivalently, `T ∈ H ↔ ∀ t ∈ T, {t} ∈ H`). -/
theorem isTraceHyperProp_iff {α : Type} (H : HyperProp α) :
    IsTraceHyperProp H ↔ ∀ T : System α, T ∈ H ↔ ∀ t ∈ T, ({t} : System α) ∈ H := by
  constructor
  · rintro ⟨P, rfl⟩ T
    simp only [liftTraceProp, Set.mem_ofPred_eq, Set.singleton_subset_iff]
    rfl
  · intro hchar
    refine ⟨{ t | ({t} : System α) ∈ H }, ?_⟩
    ext T
    rw [hchar T]
    simp only [liftTraceProp, Set.mem_ofPred_eq, Set.subset_def]

/-- A finite observation is a finite set of finite trace prefixes (`Finset (List α)`). -/
abbrev Obs (α : Type) := Finset (FinTrace α)

/-- Finite prefix `u` is a prefix of infinite trace `t`: `takeOmega u.length t = u`. -/
def IsPrefixOf {α : Type} (u : FinTrace α) (t : Trace α) : Prop :=
  takeOmega u.length t = u

/-- Every finite prefix `u` extends to an infinite trace `u ++ω (fun _ => d)` when `α` is
inhabited by `d`. -/
theorem isPrefixOf_appendOmega {α : Type} (u : FinTrace α) (w : Trace α) :
    IsPrefixOf u (u ++ω w) := by
  unfold IsPrefixOf takeOmega
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, appendOmega, hi₂, ↓reduceDIte]

/-- Prefix relation between two finite traces: `u` is a prefix of `v`. -/
theorem isPrefixOf_takeOmega {α : Type} (k : ℕ) (t : Trace α) :
    IsPrefixOf (takeOmega k t) t := by
  simp [IsPrefixOf]

/-- Observation prefix relation `m ≤ T` (`ObsPrefix m T`): every finite trace prefix `u ∈ m` is
realized as a prefix of some infinite trace `t ∈ T`. -/
def ObsPrefix {α : Type} (m : Obs α) (T : System α) : Prop :=
  ∀ u ∈ m, ∃ t ∈ T, IsPrefixOf u t

/-- The empty observation `∅` is a prefix of every system `T`. -/
@[simp] theorem obsPrefix_empty {α : Type} (T : System α) : ObsPrefix ∅ T := by
  intro u hu; cases hu

/-- Monotonicity of `ObsPrefix` in the system `T`. -/
theorem obsPrefix_mono_system {α : Type} {m : Obs α} {T₁ T₂ : System α}
    (h : ObsPrefix m T₁) (hsub : T₁ ⊆ T₂) : ObsPrefix m T₂ := by
  intro u hu
  obtain ⟨t, ht, hp⟩ := h u hu
  exact ⟨t, hsub ht, hp⟩

/-- Antitonicity of `ObsPrefix` in the observation `m`. -/
theorem obsPrefix_antitone_obs {α : Type} {m₁ m₂ : Obs α} {T : System α}
    (h : ObsPrefix m₂ T) (hsub : m₁ ⊆ m₂) : ObsPrefix m₁ T :=
  fun u hu => h u (hsub hu)

/-- Union law for `ObsPrefix`: `ObsPrefix (m₁ ∪ m₂) T ↔ ObsPrefix m₁ T ∧ ObsPrefix m₂ T`. -/
theorem obsPrefix_union_iff {α : Type} [DecidableEq α] (m₁ m₂ : Obs α) (T : System α) :
    ObsPrefix (m₁ ∪ m₂) T ↔ ObsPrefix m₁ T ∧ ObsPrefix m₂ T := by
  constructor
  · intro h
    exact ⟨obsPrefix_antitone_obs h Finset.subset_union_left,
      obsPrefix_antitone_obs h Finset.subset_union_right⟩
  · rintro ⟨h₁, h₂⟩ u hu
    rcases Finset.mem_union.mp hu with hu₁ | hu₂
    · exact h₁ u hu₁
    · exact h₂ u hu₂

/-- Every finite observation `m` is realized by some finite system `T` whenever `α` is nonempty. -/
theorem exists_system_of_obs {α : Type} [Nonempty α] (m : Obs α) :
    ∃ T : System α, ObsPrefix m T := by
  obtain ⟨d⟩ := ‹Nonempty α›
  refine ⟨{ t | ∃ u ∈ m, t = u ++ω (fun _ => d) }, ?_⟩
  intro u hu
  exact ⟨u ++ω (fun _ => d), ⟨u, hu, rfl⟩, isPrefixOf_appendOmega u _⟩

/-! ## Section 2: Clarkson–Schneider Observation Topology, Hypersafety, and Hyperliveness -/

/-- The basic open neighborhood `obsOpen m := { T | ObsPrefix m T }` in the Clarkson–Schneider
observation topology on `System α`. -/
def obsOpen {α : Type} (m : Obs α) : HyperProp α :=
  { T | ObsPrefix m T }

/-- Basic opens are closed under finite intersections: `obsOpen m₁ ∩ obsOpen m₂ = obsOpen (m₁ ∪ m₂)`. -/
theorem obsOpen_inter {α : Type} [DecidableEq α] (m₁ m₂ : Obs α) :
    obsOpen m₁ ∩ obsOpen m₂ = obsOpen (m₁ ∪ m₂) := by
  ext T
  simp only [Set.mem_inter_iff, obsOpen, Set.mem_ofPred_eq, obsPrefix_union_iff]

/-- **Clarkson–Schneider Topological Closure (`cl H`):**
A system `T` lies in `cl H` iff every finite observation `m` of `T` can be extended to some
system `T' ∈ H` (`∀ m, ObsPrefix m T → ∃ T' ∈ H, ObsPrefix m T'`). -/
def cl {α : Type} (H : HyperProp α) : HyperProp α :=
  { T | ∀ m : Obs α, ObsPrefix m T → ∃ T' ∈ H, ObsPrefix m T' }

/-- **Hypersafety (`IsHypersafety H`, Clarkson–Schneider 2010 Definition 3):**
Every system `T ∉ H` admits a finite bad observation `m` (`ObsPrefix m T`) such that no system
`T'` realizing `m` belongs to `H`. -/
def IsHypersafety {α : Type} (H : HyperProp α) : Prop :=
  ∀ T : System α, T ∉ H → ∃ m : Obs α, ObsPrefix m T ∧ ∀ T' : System α, ObsPrefix m T' → T' ∉ H

/-- **Hyperliveness (`IsHyperliveness H`, Clarkson–Schneider 2010 Definition 4):**
Every finite observation `m` can be extended to some system `T ∈ H` (`ObsPrefix m T`). -/
def IsHyperliveness {α : Type} (H : HyperProp α) : Prop :=
  ∀ m : Obs α, ∃ T ∈ H, ObsPrefix m T

/-- Kuratowski Axiom 1 (Extensivity): `H ⊆ cl H`. -/
theorem subset_cl {α : Type} (H : HyperProp α) : H ⊆ cl H :=
  fun T hT _ hm => ⟨T, hT, hm⟩

/-- Monotonicity of `cl`: `H₁ ⊆ H₂ → cl H₁ ⊆ cl H₂`. -/
theorem cl_mono {α : Type} {H₁ H₂ : HyperProp α} (hsub : H₁ ⊆ H₂) : cl H₁ ⊆ cl H₂ :=
  fun _ hT m hm =>
    let ⟨T', hT', hm'⟩ := hT m hm
    ⟨T', hsub hT', hm'⟩

/-- Kuratowski Axiom 2 (Idempotence): `cl (cl H) = cl H`. -/
theorem cl_idemp {α : Type} (H : HyperProp α) : cl (cl H) = cl H := by
  apply Set.Subset.antisymm
  · intro T hT m hm
    obtain ⟨T', hT', hm'⟩ := hT m hm
    exact hT' m hm'
  · exact subset_cl (cl H)

/-- Kuratowski Axiom 3 (Empty Preservation): `cl ∅ = ∅`. -/
theorem cl_empty {α : Type} : cl (∅ : HyperProp α) = ∅ := by
  ext T
  simp only [cl, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨∅, obsPrefix_empty T, fun ⟨_, h, _⟩ => h⟩

/-- Kuratowski Axiom 4 (Finite Union Additivity): `cl (H₁ ∪ H₂) = cl H₁ ∪ cl H₂`. -/
theorem cl_union {α : Type} [DecidableEq α] (H₁ H₂ : HyperProp α) :
    cl (H₁ ∪ H₂) = cl H₁ ∪ cl H₂ := by
  apply Set.Subset.antisymm
  · intro T hT
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    simp only [cl, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at h1 h2
    obtain ⟨m₁, hm₁, hbad₁⟩ := h1
    obtain ⟨m₂, hm₂, hbad₂⟩ := h2
    have h12 : ObsPrefix (m₁ ∪ m₂) T := (obsPrefix_union_iff m₁ m₂ T).mpr ⟨hm₁, hm₂⟩
    obtain ⟨T', hT', hobs'⟩ := hT (m₁ ∪ m₂) h12
    obtain ⟨hobs₁, hobs₂⟩ := (obsPrefix_union_iff m₁ m₂ T').mp hobs'
    rcases hT' with hT₁ | hT₂
    · exact hbad₁ T' hT₁ hobs₁
    · exact hbad₂ T' hT₂ hobs₂
  · rintro T (h1 | h2)
    · exact cl_mono Set.subset_union_left h1
    · exact cl_mono Set.subset_union_right h2

/-- Exact topological characterization of hypersafety: `H` is hypersafety iff `H` is closed
(`cl H = H`). -/
theorem isHypersafety_iff_cl_eq {α : Type} (H : HyperProp α) :
    IsHypersafety H ↔ cl H = H := by
  constructor
  · intro hsafe
    apply Set.Subset.antisymm
    · intro T hT
      by_contra hnot
      obtain ⟨m, hm, hbad⟩ := hsafe T hnot
      obtain ⟨T', hT', hm'⟩ := hT m hm
      exact hbad T' hm' hT'
    · exact subset_cl H
  · intro hcl T hnot
    have hnotcl : T ∉ cl H := by rwa [hcl]
    simp only [cl, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hnotcl
    obtain ⟨m, hm, hbad⟩ := hnotcl
    exact ⟨m, hm, fun T' hm' hT' => hbad T' hT' hm'⟩

/-- Every closure `cl H` is a hypersafety property. -/
theorem cl_isHypersafety {α : Type} (H : HyperProp α) : IsHypersafety (cl H) :=
  (isHypersafety_iff_cl_eq (cl H)).mpr (cl_idemp H)

/-- Exact topological characterization of hyperliveness (over any nonempty alphabet `α`):
`H` is hyperliveness iff `H` is dense (`cl H = Set.univ`). -/
theorem isHyperliveness_iff_cl_eq_univ {α : Type} [Nonempty α] (H : HyperProp α) :
    IsHyperliveness H ↔ cl H = Set.univ := by
  constructor
  · intro hlive
    ext T
    simp only [cl, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro m _
    exact hlive m
  · intro hcl m
    obtain ⟨T₀, hT₀⟩ := exists_system_of_obs m
    have hmem : T₀ ∈ cl H := by rw [hcl]; trivial
    exact hmem m hT₀

/-- Every hypersafety property is downward-closed (`T' ⊆ T ∈ H → T' ∈ H`). -/
theorem isHypersafety_downward_closed {α : Type} {H : HyperProp α}
    (hsafe : IsHypersafety H) {T T' : System α} (hT : T ∈ H) (hsub : T' ⊆ T) : T' ∈ H := by
  by_contra hnot
  obtain ⟨m, hm, hbad⟩ := hsafe T' hnot
  exact hbad T (obsPrefix_mono_system hm hsub) hT

/-- Every nonempty hypersafety property contains the empty system `∅`. -/
theorem empty_mem_of_isHypersafety_nonempty {α : Type} {H : HyperProp α}
    (hsafe : IsHypersafety H) (hne : H.Nonempty) : (∅ : System α) ∈ H := by
  obtain ⟨T, hT⟩ := hne
  exact isHypersafety_downward_closed hsafe hT (Set.empty_subset T)

/-- Hypersafety is closed under arbitrary intersections (`⋂₀ S`). -/
theorem isHypersafety_sInter {α : Type} {S : Set (HyperProp α)}
    (hS : ∀ H ∈ S, IsHypersafety H) : IsHypersafety (⋂₀ S) := by
  intro T hnot
  simp only [Set.mem_sInter, not_forall] at hnot
  obtain ⟨H, hHS, hTH⟩ := hnot
  obtain ⟨m, hm, hbad⟩ := hS H hHS T hTH
  exact ⟨m, hm, fun T' hm' hT' => hbad T' hm' (hT' H hHS)⟩

/-- Hypersafety is closed under finite unions (`H₁ ∪ H₂`). -/
theorem isHypersafety_union {α : Type} [DecidableEq α] {H₁ H₂ : HyperProp α}
    (h₁ : IsHypersafety H₁) (h₂ : IsHypersafety H₂) : IsHypersafety (H₁ ∪ H₂) := by
  rw [isHypersafety_iff_cl_eq] at h₁ h₂ ⊢
  rw [cl_union, h₁, h₂]

/-- Hyperliveness is upward-closed under supersets (`H₁ ⊆ H₂`). -/
theorem isHyperliveness_superset {α : Type} {H₁ H₂ : HyperProp α}
    (h₁ : IsHyperliveness H₁) (hsub : H₁ ⊆ H₂) : IsHyperliveness H₂ :=
  fun m => let ⟨T, hT, hm⟩ := h₁ m; ⟨T, hsub hT, hm⟩

/-- Hyperliveness is closed under arbitrary unions containing at least one hyperliveness property. -/
theorem isHyperliveness_union_left {α : Type} {H₁ H₂ : HyperProp α}
    (h₁ : IsHyperliveness H₁) : IsHyperliveness (H₁ ∪ H₂) :=
  isHyperliveness_superset h₁ Set.subset_union_left

/-- The only hyperproperty that is both hypersafety and hyperliveness (over nonempty `α`) is
`Set.univ`. -/
theorem isHypersafety_and_isHyperliveness_iff_univ {α : Type} [Nonempty α] (H : HyperProp α) :
    (IsHypersafety H ∧ IsHyperliveness H) ↔ H = Set.univ := by
  rw [isHypersafety_iff_cl_eq, isHyperliveness_iff_cl_eq_univ]
  constructor
  · rintro ⟨h1, h2⟩; exact h1.symm.trans h2
  · rintro rfl
    refine ⟨?_, ?_⟩
    · ext T; exact ⟨fun _ => trivial, fun _ => subset_cl Set.univ trivial⟩
    · ext T; exact ⟨fun _ => trivial, fun _ => subset_cl Set.univ trivial⟩

/-! ## Section 3: Clarkson–Schneider & Alpern–Schneider Safety–Liveness Decompositions -/

/-- **Clarkson–Schneider Topological Decomposition Theorem (2010, Theorem 1):**
Over any nonempty alphabet `α`, every hyperproperty `H : HyperProp α` equals the intersection
of a hypersafety property (`S = cl H`) and a hyperliveness property (`L = H ∪ (cl H)ᶜ`). -/
theorem clarkson_schneider_decomposition {α : Type} [Nonempty α] (H : HyperProp α) :
    ∃ S L : HyperProp α, IsHypersafety S ∧ IsHyperliveness L ∧ H = S ∩ L := by
  refine ⟨cl H, H ∪ (cl H)ᶜ, cl_isHypersafety H, ?_, ?_⟩
  · intro m
    by_cases hex : ∃ T ∈ H, ObsPrefix m T
    · obtain ⟨T, hT, hm⟩ := hex
      exact ⟨T, Or.inl hT, hm⟩
    · obtain ⟨T₀, hT₀⟩ := exists_system_of_obs m
      refine ⟨T₀, Or.inr ?_, hT₀⟩
      intro hcl
      exact hex (hcl m hT₀)
  · ext T
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro hT; exact ⟨subset_cl H hT, Or.inl hT⟩
    · rintro ⟨hcl, hT | hnot⟩
      · exact hT
      · exact absurd hcl hnot

/-- Trace-level safety property (Alpern–Schneider 1985): every violating trace `t ∉ P` has a
finite prefix `u` whose extensions all violate `P`. -/
def IsTraceSafety {α : Type} (P : TraceProp α) : Prop :=
  ∀ t : Trace α, t ∉ P → ∃ k : ℕ, ∀ t' : Trace α, takeOmega k t' = takeOmega k t → t' ∉ P

/-- Trace-level liveness property (Alpern–Schneider 1985): every finite prefix `u` extends to
some infinite trace `t ∈ P`. -/
def IsTraceLiveness {α : Type} (P : TraceProp α) : Prop :=
  ∀ u : FinTrace α, ∃ t ∈ P, IsPrefixOf u t

/-- Trace-level topological closure `traceCl P`. -/
def traceCl {α : Type} (P : TraceProp α) : TraceProp α :=
  { t | ∀ k : ℕ, ∃ t' ∈ P, takeOmega k t' = takeOmega k t }

/-- **Alpern–Schneider Decomposition Theorem (1985):**
Over any nonempty alphabet `α`, every trace property `P : TraceProp α` equals the intersection
of a trace safety property (`traceCl P`) and a trace liveness property (`P ∪ (traceCl P)ᶜ`). -/
theorem alpern_schneider_decomposition {α : Type} [Nonempty α] (P : TraceProp α) :
    ∃ S L : TraceProp α, IsTraceSafety S ∧ IsTraceLiveness L ∧ P = S ∩ L := by
  obtain ⟨d⟩ := ‹Nonempty α›
  refine ⟨traceCl P, P ∪ (traceCl P)ᶜ, ?_, ?_, ?_⟩
  · intro t hnot
    simp only [traceCl, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hnot
    obtain ⟨k, hk⟩ := hnot
    refine ⟨k, fun t' htk hcl' => ?_⟩
    obtain ⟨t'', ht'', htk''⟩ := hcl' k
    exact hk t'' ht'' (htk''.trans htk)
  · intro u
    by_cases hex : ∃ t ∈ P, IsPrefixOf u t
    · obtain ⟨t, ht, hp⟩ := hex
      exact ⟨t, Or.inl ht, hp⟩
    · refine ⟨u ++ω (fun _ => d), Or.inr ?_, isPrefixOf_appendOmega u _⟩
      intro hcl
      obtain ⟨t', ht', htk⟩ := hcl u.length
      have hpu : IsPrefixOf u (u ++ω (fun _ => d)) := isPrefixOf_appendOmega u _
      exact hex ⟨t', ht', htk.trans hpu⟩
  · ext t
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro ht; exact ⟨fun k => ⟨t, ht, rfl⟩, Or.inl ht⟩
    · rintro ⟨hcl, ht | hnot⟩
      · exact ht
      · exact absurd hcl hnot

/-- Hyperliveness is NOT closed under intersection (over any type with two distinct elements,
e.g. `Bool`): both `H_alwaysTrue` (some trace starts with `true`) and `H_alwaysFalse` (no trace
starts with `true`? No: consider `H_hasConstTrue := { T | (fun _ => true) ∈ T }` and
`H_noConstTrue := { T | (fun _ => true) ∉ T }` — BOTH are hyperliveness, yet their intersection
is empty!). -/
theorem hyperliveness_not_closed_inter :
    ∃ H₁ H₂ : HyperProp Bool,
      IsHyperliveness H₁ ∧ IsHyperliveness H₂ ∧ ¬ IsHyperliveness (H₁ ∩ H₂) := by
  let tTrue : Trace Bool := fun _ => true
  let H₁ : HyperProp Bool := { T | tTrue ∈ T }
  let H₂ : HyperProp Bool := { T | tTrue ∉ T }
  refine ⟨H₁, H₂, ?_, ?_, ?_⟩
  · intro m
    refine ⟨{ t | t = tTrue ∨ ∃ u ∈ m, t = u ++ω (fun _ => false) }, Or.inl rfl, ?_⟩
    intro u hu
    exact ⟨u ++ω (fun _ => false), Or.inr ⟨u, hu, rfl⟩, isPrefixOf_appendOmega u _⟩
  · intro m
    refine ⟨{ t | ∃ u ∈ m, t = u ++ω (fun _ => false) }, ?_, ?_⟩
    · rintro ⟨u, _, heq⟩
      have hval := congrFun heq u.length
      simp only [tTrue, appendOmega, Nat.lt_irrefl, ↓reduceDIte] at hval
      cases hval
    · intro u hu
      exact ⟨u ++ω (fun _ => false), ⟨u, hu, rfl⟩, isPrefixOf_appendOmega u _⟩
  · intro hlive
    obtain ⟨T, ⟨h1, h2⟩, _⟩ := hlive ∅
    exact h2 h1

/-! ## Section 4: `k`-Safety, Exact `1`-Safety / Trace-Safety Bridge, and Strict `k`-Hierarchy -/

/-- **`k`-Safety (`IsKSafety k H`, Clarkson–Schneider 2010 Definition 5):**
A hyperproperty `H` is `k`-safety iff every violating system `T ∉ H` has a finite bad observation
`m` of cardinality `m.card ≤ k` (`ObsPrefix m T`) such that no system realizing `m` lies in `H`. -/
def IsKSafety {α : Type} (k : ℕ) (H : HyperProp α) : Prop :=
  ∀ T : System α, T ∉ H →
    ∃ m : Obs α, m.card ≤ k ∧ ObsPrefix m T ∧ ∀ T' : System α, ObsPrefix m T' → T' ∉ H

/-- Every `k`-safety property is a hypersafety property. -/
theorem isKSafety_to_isHypersafety {α : Type} {k : ℕ} {H : HyperProp α}
    (hk : IsKSafety k H) : IsHypersafety H :=
  fun T hnot => let ⟨m, _, hm, hbad⟩ := hk T hnot; ⟨m, hm, hbad⟩

/-- Monotonicity of `k`-safety in `k`: `k ≤ k' → IsKSafety k H → IsKSafety k' H`. -/
theorem isKSafety_mono {α : Type} {k k' : ℕ} {H : HyperProp α}
    (hle : k ≤ k') (hk : IsKSafety k H) : IsKSafety k' H :=
  fun T hnot => let ⟨m, hc, hm, hbad⟩ := hk T hnot; ⟨m, le_trans hc hle, hm, hbad⟩

/-- `0`-safety properties are precisely `{∅, Set.univ}` (the trivial clopen hyperproperties). -/
theorem isKSafety_zero_iff {α : Type} (H : HyperProp α) :
    IsKSafety 0 H ↔ H = ∅ ∨ H = Set.univ := by
  constructor
  · intro h0
    by_cases hne : H.Nonempty
    · right
      ext T
      simp only [Set.mem_univ, iff_true]
      by_contra hnot
      obtain ⟨m, hcard, _, hbad⟩ := h0 T hnot
      have hm : m = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hm
      obtain ⟨T₀, hT₀⟩ := hne
      exact hbad T₀ (obsPrefix_empty T₀) hT₀
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | rfl)
    · intro T _; exact ⟨∅, Nat.le_refl 0, obsPrefix_empty T, fun _ _ h => h⟩
    · intro T hnot; exact absurd trivial hnot

/-- `k`-safety is closed under arbitrary intersections. -/
theorem isKSafety_sInter {α : Type} {k : ℕ} {S : Set (HyperProp α)}
    (hS : ∀ H ∈ S, IsKSafety k H) : IsKSafety k (⋂₀ S) := by
  intro T hnot
  simp only [Set.mem_sInter, not_forall] at hnot
  obtain ⟨H, hHS, hTH⟩ := hnot
  obtain ⟨m, hcard, hm, hbad⟩ := hS H hHS T hTH
  exact ⟨m, hcard, hm, fun T' hm' hT' => hbad T' hm' (hT' H hHS)⟩

/-- `k`-safety is closed under binary intersection. -/
theorem isKSafety_inter {α : Type} {k : ℕ} {H₁ H₂ : HyperProp α}
    (h₁ : IsKSafety k H₁) (h₂ : IsKSafety k H₂) : IsKSafety k (H₁ ∩ H₂) := by
  intro T hnot
  by_cases hT1 : T ∈ H₁
  · have hT2 : T ∉ H₂ := fun h => hnot ⟨hT1, h⟩
    obtain ⟨m, hc, hm, hbad⟩ := h₂ T hT2
    exact ⟨m, hc, hm, fun T' hm' h' => hbad T' hm' h'.2⟩
  · obtain ⟨m, hc, hm, hbad⟩ := h₁ T hT1
    exact ⟨m, hc, hm, fun T' hm' h' => hbad T' hm' h'.1⟩

/-- Union of a `k₁`-safety property and a `k₂`-safety property is `(k₁ + k₂)`-safety
(Clarkson–Schneider 2010, Proposition 3). -/
theorem isKSafety_union_add {α : Type} [DecidableEq α] {k₁ k₂ : ℕ} {H₁ H₂ : HyperProp α}
    (h₁ : IsKSafety k₁ H₁) (h₂ : IsKSafety k₂ H₂) : IsKSafety (k₁ + k₂) (H₁ ∪ H₂) := by
  intro T hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨m₁, hc₁, hm₁, hbad₁⟩ := h₁ T hnot.1
  obtain ⟨m₂, hc₂, hm₂, hbad₂⟩ := h₂ T hnot.2
  refine ⟨m₁ ∪ m₂, ?_, (obsPrefix_union_iff m₁ m₂ T).mpr ⟨hm₁, hm₂⟩, ?_⟩
  · exact le_trans (Finset.card_union_le m₁ m₂) (Nat.add_le_add hc₁ hc₂)
  · intro T' hm' hT'
    obtain ⟨hm₁', hm₂'⟩ := (obsPrefix_union_iff m₁ m₂ T').mp hm'
    rcases hT' with hT₁ | hT₂
    · exact hbad₁ T' hm₁' hT₁
    · exact hbad₂ T' hm₂' hT₂

/-- **Exact Bridge between Trace Safety and `1`-Safety (Clarkson–Schneider 2010):**
A nonempty hyperproperty `H` is `1`-safety if and only if `H = liftTraceProp P` for some trace
safety property `P`. -/
theorem isKSafety_one_nonempty_iff_liftTraceSafety {α : Type} (H : HyperProp α) (hne : H.Nonempty) :
    IsKSafety 1 H ↔ ∃ P : TraceProp α, IsTraceSafety P ∧ H = liftTraceProp P := by
  constructor
  · intro h1
    refine ⟨{ t | ({t} : System α) ∈ H }, ?_, ?_⟩
    · intro t hnot
      obtain ⟨m, hcard, hm, hbad⟩ := h1 {t} hnot
      have hm_ne : m ≠ ∅ := by
        intro hemp
        subst hemp
        obtain ⟨T₀, hT₀⟩ := hne
        exact hbad T₀ (obsPrefix_empty T₀) hT₀
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by
        have hpos : 0 < m.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hm_ne)
        exact Nat.le_antisymm hcard hpos)
      obtain ⟨t₁, ht₁, hpu⟩ := hm u (Finset.mem_singleton_self u)
      simp only [Set.mem_singleton_iff] at ht₁
      subst ht₁
      refine ⟨u.length, fun t' htk hmem' => ?_⟩
      have hpu' : IsPrefixOf u t' := htk.trans hpu
      exact hbad {t'} (fun v hv => by
        rw [Finset.mem_singleton.mp hv]; exact ⟨t', rfl, hpu'⟩) hmem'
    · ext T
      simp only [liftTraceProp, Set.mem_ofPred_eq, Set.subset_def]
      constructor
      · intro hT t ht
        exact isHypersafety_downward_closed (isKSafety_to_isHypersafety h1) hT
          (Set.singleton_subset_iff.mpr ht)
      · intro hall
        by_contra hnot
        obtain ⟨m, hcard, hm, hbad⟩ := h1 T hnot
        have hm_ne : m ≠ ∅ := by
          intro hemp; subst hemp
          obtain ⟨T₀, hT₀⟩ := hne
          exact hbad T₀ (obsPrefix_empty T₀) hT₀
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by
          have hpos : 0 < m.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hm_ne)
          exact Nat.le_antisymm hcard hpos)
        obtain ⟨t, htT, hpu⟩ := hm u (Finset.mem_singleton_self u)
        exact hbad {t} (fun v hv => by
          rw [Finset.mem_singleton.mp hv]; exact ⟨t, rfl, hpu⟩) (hall t htT)
  · rintro ⟨P, hPsafe, rfl⟩ T hnot
    simp only [liftTraceProp, Set.mem_ofPred_eq, Set.subset_def, not_forall] at hnot
    obtain ⟨t, htT, htP⟩ := hnot
    obtain ⟨k, hk⟩ := hPsafe t htP
    refine ⟨{takeOmega k t}, le_of_eq (Finset.card_singleton _), ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact ⟨t, htT, isPrefixOf_takeOmega k t⟩
    · intro T' hm' hsub
      obtain ⟨t', ht'T, hpu'⟩ := hm' (takeOmega k t) (Finset.mem_singleton_self _)
      have htk : takeOmega k t' = takeOmega k t := by
        simpa [IsPrefixOf, takeOmega_length] using hpu'
      exact hk t' htk (hsub ht'T)

/-- The cardinality-at-most-`k` hyperproperty `cardLeK k` over `Bool`: a system belongs to
`cardLeK k` iff it contains at most `k` distinct traces (`Set.ncard T ≤ k`, written cleanly via
absence of `k + 1` pairwise distinct traces). -/
def cardLeK (k : ℕ) : HyperProp Bool :=
  { T | ¬ ∃ f : Fin (k + 1) → Trace Bool, Function.Injective f ∧ ∀ i, f i ∈ T }

/-- Distinguishing finite prefix of index `i : ℕ`: `i` copies of `false` followed by `true`. -/
def unaryTagPrefix (i : ℕ) : FinTrace Bool :=
  List.replicate i false ++ [true]

/-- Infinite trace realizing `unaryTagPrefix i`: `true` at position `i` and `false` elsewhere. -/
def indicatorTrace (i : ℕ) : Trace Bool :=
  fun n => decide (n = i)

/-- `indicatorTrace` is injective on `ℕ`. -/
theorem indicatorTrace_injective : Function.Injective indicatorTrace := by
  intro i j h
  have hi := congrFun h i
  simp only [indicatorTrace, decide_true] at hi
  exact of_decide_eq_true hi.symm

/-- Helper: extracting the `n`-th symbol from `takeOmega k t = u`. -/
theorem getElem_of_isPrefixOf {α : Type} {u : FinTrace α} {t : Trace α}
    (hp : IsPrefixOf u t) {n : ℕ} (hn : n < u.length) : t n = u[n] := by
  have hg := congrArg (fun l => l[n]?) hp
  rw [List.getElem?_eq_getElem (by simpa [takeOmega_length] using hn),
    List.getElem?_eq_getElem hn, Option.some.injEq] at hg
  simpa [takeOmega] using hg

/-- `unaryTagPrefix i` is a prefix of `indicatorTrace i`. -/
theorem unaryTagPrefix_isPrefixOf_indicator (i : ℕ) :
    IsPrefixOf (unaryTagPrefix i) (indicatorTrace i) := by
  unfold IsPrefixOf takeOmega unaryTagPrefix
  apply List.ext_getElem
  · simp
  · intro n hn₁ hn₂
    simp only [List.getElem_ofFn, indicatorTrace]
    by_cases hlt : n < i
    · rw [List.getElem_append_left (by simpa using hlt), List.getElem_replicate]
      exact decide_eq_false (Nat.ne_of_lt hlt)
    · have hni : n = i := by simp at hn₂; omega
      subst hni
      rw [List.getElem_append_right (by simp)]
      simp

/-- Two distinct `unaryTagPrefix` prefixes cannot both be prefixes of the same trace `t`. -/
theorem unaryTagPrefix_incompatible {i j : ℕ} {t : Trace Bool} (hne : i ≠ j)
    (hi : IsPrefixOf (unaryTagPrefix i) t) (hj : IsPrefixOf (unaryTagPrefix j) t) : False := by
  have hget : ∀ (m : ℕ), IsPrefixOf (unaryTagPrefix m) t →
      t m = true ∧ ∀ r < m, t r = false := by
    intro m hm
    constructor
    · have h := getElem_of_isPrefixOf hm (n := m) (by simp [unaryTagPrefix])
      simpa [unaryTagPrefix] using h
    · intro r hr
      have h := getElem_of_isPrefixOf hm (n := r) (by simp [unaryTagPrefix]; omega)
      rw [h]
      unfold unaryTagPrefix
      rw [List.getElem_append_left (by simpa using hr)]
      simp
  obtain ⟨hit, hif⟩ := hget i hi
  obtain ⟨hjt, hjf⟩ := hget j hj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := hjf i hlt; rw [hit] at this; cases this
  · have := hif j hgt; rw [hjt] at this; cases this

/-- Helper: given `k + 1` pairwise distinct traces `f : Fin (k + 1) → Trace Bool`, there exists a
common prefix length `L` separating all `k + 1` traces. -/
private theorem exists_separating_prefix_len {k : ℕ} (f : Fin (k + 1) → Trace Bool)
    (hinj : Function.Injective f) :
    ∃ L : ℕ, Function.Injective (fun i : Fin (k + 1) => takeOmega L (f i)) := by
  have hpair : ∀ p : Fin (k + 1) × Fin (k + 1),
      ∃ L : ℕ, p.1 ≠ p.2 → takeOmega L (f p.1) ≠ takeOmega L (f p.2) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · have hne : f i ≠ f j := fun h => hij (hinj h)
      have hex : ∃ n, f i n ≠ f j n := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨n, hn⟩ := hex
      refine ⟨n + 1, fun _ heq => hn ?_⟩
      have h1 := getElem_of_isPrefixOf (isPrefixOf_takeOmega (n + 1) (f i)) (n := n) (by simp)
      have h2 := getElem_of_isPrefixOf (isPrefixOf_takeOmega (n + 1) (f j)) (n := n) (by simp)
      have hget : (takeOmega (n + 1) (f i))[n]'(by simp) =
          (takeOmega (n + 1) (f j))[n]'(by simp) := by
        have hg := congrArg (fun l => l[n]?) heq
        rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
          Option.some.injEq] at hg
        exact hg
      rw [h1, h2, hget]
  choose Lfun hLfun using hpair
  refine ⟨Finset.univ.sup Lfun, fun i j heq => ?_⟩
  dsimp only at heq
  by_contra hij
  have hle : Lfun (i, j) ≤ Finset.univ.sup Lfun := Finset.le_sup (Finset.mem_univ (i, j))
  apply hLfun (i, j) hij
  have htake : ∀ (n m : ℕ) (t : Trace Bool), n ≤ m → (takeOmega m t).take n = takeOmega n t := by
    intro n m t hnm
    apply List.ext_getElem
    · simp [Nat.min_eq_left hnm]
    · intro r hr₁ hr₂
      simp [takeOmega]
  rw [← htake (Lfun (i, j)) (Finset.univ.sup Lfun) (f i) hle,
    ← htake (Lfun (i, j)) (Finset.univ.sup Lfun) (f j) hle, heq]

/-- **Strict `k`-Safety Hierarchy Theorem (Clarkson–Schneider 2010, Proposition 2):**
For every `k : ℕ`, `cardLeK k` is `(k + 1)`-safety (`IsKSafety (k + 1) (cardLeK k)`) yet NOT
`k`-safety (`¬ IsKSafety k (cardLeK k)`). -/
theorem kSafety_strict_hierarchy (k : ℕ) :
    IsKSafety (k + 1) (cardLeK k) ∧ ¬ IsKSafety k (cardLeK k) := by
  constructor
  · intro T hnot
    simp only [cardLeK, Set.mem_ofPred_eq, not_not] at hnot
    obtain ⟨f, hinj, hfT⟩ := hnot
    obtain ⟨L, hLinj⟩ := exists_separating_prefix_len f hinj
    let m : Obs Bool := Finset.univ.image (fun i : Fin (k + 1) => takeOmega L (f i))
    refine ⟨m, ?_, ?_, ?_⟩
    · calc m.card ≤ (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_image_le
        _ = k + 1 := by simp
    · intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨f i, hfT i, isPrefixOf_takeOmega L (f i)⟩
    · intro T' hm' hT'
      have hpick : ∀ i : Fin (k + 1), ∃ t' ∈ T', IsPrefixOf (takeOmega L (f i)) t' :=
        fun i => hm' (takeOmega L (f i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      choose g hgT hgp using hpick
      apply hT'
      refine ⟨g, fun i j hij => hLinj ?_, hgT⟩
      dsimp only
      have h1 : takeOmega L (g i) = takeOmega L (f i) := by
        simpa [IsPrefixOf, takeOmega_length] using hgp i
      have h2 : takeOmega L (g j) = takeOmega L (f j) := by
        simpa [IsPrefixOf, takeOmega_length] using hgp j
      rw [← h1, ← h2, hij]
  · intro hk
    let T_wit : System Bool := { t | ∃ i : Fin (k + 1), t = indicatorTrace i.val }
    have hnot : T_wit ∉ cardLeK k := by
      simp only [cardLeK, Set.mem_ofPred_eq, not_not]
      refine ⟨fun i => indicatorTrace i.val,
        fun i j h => Fin.ext (indicatorTrace_injective h),
        fun i => ⟨i, rfl⟩⟩
    obtain ⟨m, hcard, hm, hbad⟩ := hk T_wit hnot
    have hpick : ∀ u ∈ m, ∃ t ∈ T_wit, IsPrefixOf u t := hm
    choose g hgT hgp using fun u : m => hm u.val u.property
    let T_small : System Bool := Set.range g
    have hm_small : ObsPrefix m T_small :=
      fun u hu => ⟨g ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, hgp ⟨u, hu⟩⟩
    have hsmall_in : T_small ∈ cardLeK k := by
      rintro ⟨f, hinj, hfS⟩
      have hchoice : ∀ i : Fin (k + 1), ∃ u : m, g u = f i := fun i => hfS i
      choose φ hφ using hchoice
      have hφinj : Function.Injective φ := fun i j hij =>
        hinj (by rw [← hφ i, ← hφ j, hij])
      have hcard_le := Fintype.card_le_of_injective φ hφinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard_le
      omega
    exact hbad T_small hm_small hsmall_in

/-! ## Section 5: Canonical Security Hyperproperties & Explicit `4`-Trace Separation Witnesses -/

/-- Two-channel trace alphabet: `(low, high) : Bool × Bool`, where `low` is observable output
and `high` is secret input. -/
abbrev LH := Bool × Bool

/-- **Observational Determinism (`ObsDet`, Clarkson–Schneider 2010 §3.2):**
Every two traces of `T` agree at every step on their low channel `Prod.fst` (the low behavior is
deterministic across all secret runs). -/
def ObsDet : HyperProp LH :=
  { T | ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ n : ℕ, (t₁ n).1 = (t₂ n).1 }

/-- `ObsDet` is a `2`-safety hyperproperty. -/
theorem obsDet_is_two_safety : IsKSafety 2 ObsDet := by
  intro T hnot
  simp only [ObsDet, Set.mem_ofPred_eq, not_forall] at hnot
  obtain ⟨t₁, ht₁, t₂, ht₂, n, hne⟩ := hnot
  let u₁ := takeOmega (n + 1) t₁
  let u₂ := takeOmega (n + 1) t₂
  refine ⟨{u₁, u₂}, ?_, ?_, ?_⟩
  · exact Finset.card_le_two
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ⟨t₁, ht₁, isPrefixOf_takeOmega (n + 1) t₁⟩
    · rw [Finset.mem_singleton.mp hu']
      exact ⟨t₂, ht₂, isPrefixOf_takeOmega (n + 1) t₂⟩
  · intro T' hm' hdet
    obtain ⟨t₁', ht₁', hp₁⟩ := hm' u₁ (Finset.mem_insert_self u₁ {u₂})
    obtain ⟨t₂', ht₂', hp₂⟩ := hm' u₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
    have heq1 : t₁' n = t₁ n := by
      have h1 := getElem_of_isPrefixOf hp₁ (n := n) (by simp [u₁])
      have h2 := getElem_of_isPrefixOf (isPrefixOf_takeOmega (n + 1) t₁) (n := n) (by simp)
      exact h1.trans h2.symm
    have heq2 : t₂' n = t₂ n := by
      have h1 := getElem_of_isPrefixOf hp₂ (n := n) (by simp [u₂])
      have h2 := getElem_of_isPrefixOf (isPrefixOf_takeOmega (n + 1) t₂) (n := n) (by simp)
      exact h1.trans h2.symm
    have hlow := hdet t₁' ht₁' t₂' ht₂' n
    rw [heq1, heq2] at hlow
    exact hne hlow

/-- `ObsDet` is NOT a `1`-safety hyperproperty and NOT a lifted trace property. -/
theorem obsDet_not_one_safety_and_not_traceProp :
    ¬ IsKSafety 1 ObsDet ∧ ¬ IsTraceHyperProp ObsDet := by
  let t0 : Trace LH := fun _ => (false, false)
  let t1 : Trace LH := fun _ => (true, false)
  have h0 : ({t0} : System LH) ∈ ObsDet := by
    intro a ha b hb n; rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  have h1 : ({t1} : System LH) ∈ ObsDet := by
    intro a ha b hb n; rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  have h01 : ({t0, t1} : System LH) ∉ ObsDet := by
    intro hdet
    have h := hdet t0 (Or.inl rfl) t1 (Or.inr rfl) 0
    simp [t0, t1] at h
  have hnotTrace : ¬ IsTraceHyperProp ObsDet := by
    rw [isTraceHyperProp_iff]
    intro hchar
    apply h01
    rw [hchar]
    rintro t (rfl | rfl)
    · exact h0
    · exact h1
  refine ⟨fun h1safe => hnotTrace ?_, hnotTrace⟩
  obtain ⟨P, _, hEq⟩ := (isKSafety_one_nonempty_iff_liftTraceSafety ObsDet ⟨{t0}, h0⟩).mp h1safe
  exact ⟨P, hEq⟩

/-- **Generalized Noninterference (`GNI`, McCullough 1987; Clarkson–Schneider 2010 §4.2):**
For every pair of traces `t₁, t₂ ∈ T`, there exists a trace `t₃ ∈ T` agreeing with `t₁` on all
high inputs (`Prod.snd`) and with `t₂` on all low outputs (`Prod.fst`). -/
def GNI : HyperProp LH :=
  { T | ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∃ t₃ ∈ T, ∀ n : ℕ, (t₃ n).2 = (t₁ n).2 ∧ (t₃ n).1 = (t₂ n).1 }

/-- `GNI` is a hyperliveness property (`IsHyperliveness GNI`). -/
theorem gni_is_hyperliveness : IsHyperliveness GNI := by
  intro m
  refine ⟨Set.univ, ?_, ?_⟩
  · intro t₁ _ t₂ _
    exact ⟨fun n => ((t₂ n).1, (t₁ n).2), trivial, fun _ => ⟨rfl, rfl⟩⟩
  · intro u _
    exact ⟨u ++ω (fun _ => (false, false)), trivial, isPrefixOf_appendOmega u _⟩

/-- `GNI` is NOT a hypersafety property and NOT a lifted trace property. -/
theorem gni_not_hypersafety_and_not_traceProp :
    ¬ IsHypersafety GNI ∧ ¬ IsTraceHyperProp GNI := by
  let t00 : Trace LH := fun _ => (false, false)
  let t11 : Trace LH := fun _ => (true, true)
  have hnot : ({t00, t11} : System LH) ∉ GNI := by
    intro hgni
    obtain ⟨t₃, ht₃, hspec⟩ := hgni t11 (Or.inr rfl) t00 (Or.inl rfl)
    have h0 := hspec 0
    rcases ht₃ with rfl | rfl <;> simp [t00, t11] at h0
  have hnotSafe : ¬ IsHypersafety GNI := by
    intro hsafe
    have huniv : GNI = Set.univ :=
      (isHypersafety_and_isHyperliveness_iff_univ GNI).mp ⟨hsafe, gni_is_hyperliveness⟩
    apply hnot; rw [huniv]; trivial
  have hnotTrace : ¬ IsTraceHyperProp GNI := by
    rw [isTraceHyperProp_iff]
    intro hchar
    apply hnot
    rw [hchar]
    rintro t (rfl | rfl)
    · intro a ha b hb
      rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
      exact ⟨t00, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · intro a ha b hb
      rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
      exact ⟨t11, rfl, fun _ => ⟨rfl, rfl⟩⟩
  exact ⟨hnotSafe, hnotTrace⟩

/-- **Noninference (`Noninf`, McLean 1994; Clarkson–Schneider 2010):**
For every trace `t ∈ T`, there exists a trace `t' ∈ T` with the same low behavior as `t` and
constantly `false` (dummy) high input. -/
def Noninf : HyperProp LH :=
  { T | ∀ t ∈ T, ∃ t' ∈ T, ∀ n : ℕ, (t' n).1 = (t n).1 ∧ (t' n).2 = false }

/-- `Noninf` is a hyperliveness property (`IsHyperliveness Noninf`), yet not a hypersafety
property and not a trace property. -/
theorem noninf_hyperliveness_not_hypersafety :
    IsHyperliveness Noninf ∧ ¬ IsHypersafety Noninf ∧ ¬ IsTraceHyperProp Noninf := by
  have hlive : IsHyperliveness Noninf := by
    intro m
    refine ⟨Set.univ, fun t _ => ⟨fun n => ((t n).1, false), trivial, fun _ => ⟨rfl, rfl⟩⟩,
      fun u _ => ⟨u ++ω (fun _ => (false, false)), trivial, isPrefixOf_appendOmega u _⟩⟩
  let t01 : Trace LH := fun _ => (false, true)
  have hnot : ({t01} : System LH) ∉ Noninf := by
    intro hni
    obtain ⟨t', ht', hspec⟩ := hni t01 rfl
    rw [Set.mem_singleton_iff.mp ht'] at hspec
    have h0 := (hspec 0).2
    simp [t01] at h0
  have hnotSafe : ¬ IsHypersafety Noninf := by
    intro hsafe
    have huniv : Noninf = Set.univ :=
      (isHypersafety_and_isHyperliveness_iff_univ Noninf).mp ⟨hsafe, hlive⟩
    apply hnot; rw [huniv]; trivial
  have hnotTrace : ¬ IsTraceHyperProp Noninf := by
    let t00 : Trace LH := fun _ => (false, false)
    rw [isTraceHyperProp_iff]
    intro hchar
    have hin : ({t00, t01} : System LH) ∈ Noninf := by
      rintro t (rfl | rfl)
      · exact ⟨t00, Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨t00, Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩
    exact hnot ((hchar {t00, t01}).mp hin t01 (Or.inr rfl))
  exact ⟨hlive, hnotSafe, hnotTrace⟩

/-! ### 5B. Strict Separation `⋃_k k-Safety ⊊ Hypersafety` (Clarkson–Schneider 2010, Prop. 4) -/

/-- Two-parameter distinguishing finite prefix: `k` copies of `true`, one `false`, `i` copies of
`false`, and one trailing `true`. -/
def tag2Prefix (k i : ℕ) : FinTrace Bool :=
  List.replicate k true ++ [false] ++ List.replicate i false ++ [true]

/-- Infinite trace realizing `tag2Prefix k i` (padded with `false` afterward). -/
def tag2Trace (k i : ℕ) : Trace Bool :=
  tag2Prefix k i ++ω (fun _ => false)

/-- Leading `true`-count mismatch: `tag2Prefix k₁ i₁` and `tag2Prefix k₂ i₂` cannot both be
prefixes of the same trace when `k₁ ≠ k₂`. -/
theorem tag2Prefix_incompatible_k {k₁ k₂ i₁ i₂ : ℕ} {t : Trace Bool} (hne : k₁ ≠ k₂)
    (h₁ : IsPrefixOf (tag2Prefix k₁ i₁) t) (h₂ : IsPrefixOf (tag2Prefix k₂ i₂) t) : False := by
  have hget : ∀ (k i : ℕ), IsPrefixOf (tag2Prefix k i) t →
      t k = false ∧ ∀ r < k, t r = true := by
    intro k i h
    constructor
    · have hg := getElem_of_isPrefixOf h (n := k) (by simp [tag2Prefix])
      rw [hg]
      simp only [tag2Prefix, List.append_assoc]
      rw [List.getElem_append_right (by simp)]
      simp
    · intro r hr
      have hg := getElem_of_isPrefixOf h (n := r) (by simp [tag2Prefix]; omega)
      rw [hg]
      simp only [tag2Prefix, List.append_assoc]
      rw [List.getElem_append_left (by simpa using hr)]
      simp
  obtain ⟨hf₁, ht₁⟩ := hget k₁ i₁ h₁
  obtain ⟨hf₂, ht₂⟩ := hget k₂ i₂ h₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := ht₂ k₁ hlt; rw [hf₁] at this; cases this
  · have := ht₁ k₂ hgt; rw [hf₂] at this; cases this

/-- Second-parameter mismatch: `tag2Prefix k i₁` and `tag2Prefix k i₂` cannot both be prefixes
of the same trace when `i₁ ≠ i₂`. -/
theorem tag2Prefix_incompatible_i {k i₁ i₂ : ℕ} {t : Trace Bool} (hne : i₁ ≠ i₂)
    (h₁ : IsPrefixOf (tag2Prefix k i₁) t) (h₂ : IsPrefixOf (tag2Prefix k i₂) t) : False := by
  have hget : ∀ (i : ℕ), IsPrefixOf (tag2Prefix k i) t →
      t (k + 1 + i) = true ∧ ∀ r < i, t (k + 1 + r) = false := by
    intro i h
    constructor
    · have hg := getElem_of_isPrefixOf h (n := k + 1 + i) (by simp [tag2Prefix]; omega)
      rw [hg]
      unfold tag2Prefix
      rw [List.getElem_append_right (by simp; omega)]
      simp
    · intro r hr
      have hg := getElem_of_isPrefixOf h (n := k + 1 + r) (by simp [tag2Prefix]; omega)
      rw [hg]
      unfold tag2Prefix
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp)]
      simp
  obtain ⟨ht₁, hf₁⟩ := hget i₁ h₁
  obtain ⟨ht₂, hf₂⟩ := hget i₂ h₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := hf₂ i₁ hlt; rw [ht₁] at this; cases this
  · have := hf₁ i₂ hgt; rw [ht₂] at this; cases this

/-- The `(k + 1)`-element forbidden observation `badTag2Obs k`. -/
def badTag2Obs (k : ℕ) : Obs Bool :=
  Finset.univ.image (fun i : Fin (k + 1) => tag2Prefix (k + 1) i.val)

/-- A hypersafety property strictly outside `k`-safety for EVERY `k : ℕ`:
forbids realizing `badTag2Obs k` for every `k : ℕ`. -/
def NonKSafeHypersafety : HyperProp Bool :=
  { T | ∀ k : ℕ, ¬ ObsPrefix (badTag2Obs k) T }

/-- **Clarkson–Schneider (2010, Proposition 4): `⋃_k k-Safety ⊊ Hypersafety`:**
`NonKSafeHypersafety` is a hypersafety property, yet is NOT `k`-safety for any `k : ℕ`. -/
theorem hypersafety_strictly_above_all_kSafety :
    IsHypersafety NonKSafeHypersafety ∧ ∀ k : ℕ, ¬ IsKSafety k NonKSafeHypersafety := by
  constructor
  · intro T hnot
    simp only [NonKSafeHypersafety, Set.mem_ofPred_eq, not_forall, not_not] at hnot
    obtain ⟨k, hk⟩ := hnot
    exact ⟨badTag2Obs k, hk, fun T' hm' hT' => hT' k hm'⟩
  · intro k hk
    let T_k : System Bool := { t | ∃ i : Fin (k + 1), t = tag2Trace (k + 1) i.val }
    have hbad_k : ObsPrefix (badTag2Obs k) T_k := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨tag2Trace (k + 1) i.val, ⟨i, rfl⟩, isPrefixOf_appendOmega _ _⟩
    have hnot : T_k ∉ NonKSafeHypersafety := fun h => h k hbad_k
    obtain ⟨m, hcard, hm, hforbid⟩ := hk T_k hnot
    choose g hgT hgp using fun u : m => hm u.val u.property
    let T_small : System Bool := Set.range g
    have hm_small : ObsPrefix m T_small :=
      fun u hu => ⟨g ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, hgp ⟨u, hu⟩⟩
    have hsmall_in : T_small ∈ NonKSafeHypersafety := by
      intro j hobs_j
      by_cases hjk : j = k
      · have hobs_k : ObsPrefix (badTag2Obs k) T_small := hjk ▸ hobs_j
        have hpick : ∀ i : Fin (k + 1), ∃ u : m, IsPrefixOf (tag2Prefix (k + 1) i.val) (g u) := by
          intro i
          obtain ⟨t', ⟨u, rfl⟩, hpu⟩ := hobs_k (tag2Prefix (k + 1) i.val)
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          exact ⟨u, hpu⟩
        choose φ hφ using hpick
        have hφinj : Function.Injective φ := by
          intro i₁ i₂ heq
          by_contra hne
          have h2 : IsPrefixOf (tag2Prefix (k + 1) i₂.val) (g (φ i₁)) := heq ▸ hφ i₂
          exact tag2Prefix_incompatible_i (Fin.val_ne_of_ne hne) (hφ i₁) h2
        have hcle := Fintype.card_le_of_injective φ hφinj
        simp only [Fintype.card_fin, Fintype.card_coe] at hcle
        omega
      · obtain ⟨t', ⟨u, rfl⟩, hpu⟩ := hobs_j (tag2Prefix (j + 1) 0)
          (Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ j⟩, Finset.mem_univ _, rfl⟩)
        obtain ⟨i, hi⟩ := hgT u
        have hp_k : IsPrefixOf (tag2Prefix (k + 1) i.val) (g u) := by
          rw [hi]; exact isPrefixOf_appendOmega _ _
        exact tag2Prefix_incompatible_k (by omega : j + 1 ≠ k + 1) hpu hp_k
    exact hforbid T_small hm_small hsmall_in

/-- **Explicit `4`-Trace Hyperproperty Separation Witnesses
(`four_trace_hyperproperty_separations`):**
Constructs explicit concrete `4`-trace systems separating:
1. Trace properties (`1`-safety) vs. `2`-safety (`ObsDet` on `{t00, t10}` vs. singletons),
2. `2`-safety vs. `3`-safety (`cardLeK 2` on `{e₀, e₁, e₂}` vs. all `≤ 2`-trace subsystems),
3. `3`-safety vs. `4`-safety (`cardLeK 3` on the explicit `4`-trace system
   `{indicatorTrace 0, indicatorTrace 1, indicatorTrace 2, indicatorTrace 3}` vs. every `3`-trace
   subset, proving `cardLeK 3` is `4`-safety and not `3`-safety),
4. Hypersafety vs. hyperliveness (`GNI` on `{t00, t11}` vs. the completed `4`-trace diamond
   `{t00, t01, t10, t11}`). -/
theorem four_trace_hyperproperty_separations :
    let t00 : Trace LH := fun _ => (false, false)
    let t01 : Trace LH := fun _ => (false, true)
    let t10 : Trace LH := fun _ => (true, false)
    let t11 : Trace LH := fun _ => (true, true)
    let T4Bool : System Bool :=
      {indicatorTrace 0, indicatorTrace 1, indicatorTrace 2, indicatorTrace 3}
    let T3Bool : System Bool :=
      {indicatorTrace 0, indicatorTrace 1, indicatorTrace 2}
    -- (1) 4-trace GNI diamond: {t00, t11} ∉ GNI, while the 4-trace completion {t00, t01, t10, t11} ∈ GNI
    (({t00, t11} : System LH) ∉ GNI ∧
      ({t00, t01, t10, t11} : System LH) ∈ GNI) ∧
    -- (2) ObsDet: {t00, t01} ∈ ObsDet (2 traces, same low), {t00, t10} ∉ ObsDet
    (({t00, t01} : System LH) ∈ ObsDet ∧
      ({t00, t10} : System LH) ∉ ObsDet) ∧
    -- (3) Strict 3-safety vs 4-safety witness on explicit 3-trace vs 4-trace systems
    (T3Bool ∈ cardLeK 3 ∧ T4Bool ∉ cardLeK 3 ∧
      IsKSafety 4 (cardLeK 3) ∧ ¬ IsKSafety 3 (cardLeK 3)) ∧
    -- (4) Full strict separation chain: 1-safety ⊊ 2-safety ⊊ 3-safety ⊊ 4-safety ⊊ Hypersafety
    ((IsKSafety 2 ObsDet ∧ ¬ IsKSafety 1 ObsDet) ∧
      (IsKSafety 3 (cardLeK 2) ∧ ¬ IsKSafety 2 (cardLeK 2)) ∧
      (IsHypersafety NonKSafeHypersafety ∧ ∀ k, ¬ IsKSafety k NonKSafeHypersafety)) := by
  dsimp only
  let t00 : Trace LH := fun _ => (false, false)
  let t01 : Trace LH := fun _ => (false, true)
  let t10 : Trace LH := fun _ => (true, false)
  let t11 : Trace LH := fun _ => (true, true)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, (kSafety_strict_hierarchy 3).1, (kSafety_strict_hierarchy 3).2⟩,
    ⟨⟨obsDet_is_two_safety, obsDet_not_one_safety_and_not_traceProp.1⟩,
      kSafety_strict_hierarchy 2, hypersafety_strictly_above_all_kSafety⟩⟩
  · intro hgni
    obtain ⟨t₃, ht₃, hspec⟩ := hgni t11 (Or.inr rfl) t00 (Or.inl rfl)
    have h0 := hspec 0
    rcases ht₃ with rfl | rfl <;> simp [t00, t11] at h0
  · rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl)
    · exact ⟨t00, Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t00, Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t10, Or.inr (Or.inr (Or.inl rfl)), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t10, Or.inr (Or.inr (Or.inl rfl)), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t01, Or.inr (Or.inl rfl), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t01, Or.inr (Or.inl rfl), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t11, Or.inr (Or.inr (Or.inr rfl)), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t11, Or.inr (Or.inr (Or.inr rfl)), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t00, Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t00, Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t10, Or.inr (Or.inr (Or.inl rfl)), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t10, Or.inr (Or.inr (Or.inl rfl)), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t01, Or.inr (Or.inl rfl), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t01, Or.inr (Or.inl rfl), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t11, Or.inr (Or.inr (Or.inr rfl)), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨t11, Or.inr (Or.inr (Or.inr rfl)), fun _ => ⟨rfl, rfl⟩⟩
  · rintro a (rfl | rfl) b (rfl | rfl) n <;> rfl
  · intro hdet
    have h := hdet t00 (Or.inl rfl) t10 (Or.inr rfl) 0
    simp [t00, t10] at h
  · rintro ⟨f, hinj, hfT⟩
    classical
    let φ : Fin 4 → Fin 3 := fun i =>
      if f i = indicatorTrace 0 then ⟨0, by decide⟩
      else if f i = indicatorTrace 1 then ⟨1, by decide⟩
      else ⟨2, by decide⟩
    have hφinj : Function.Injective φ := by
      intro i j heq
      have hi := hfT i
      have hj := hfT j
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      have hne01 : indicatorTrace 0 ≠ indicatorTrace 1 :=
        fun h => by have := indicatorTrace_injective h; omega
      have hne02 : indicatorTrace 0 ≠ indicatorTrace 2 :=
        fun h => by have := indicatorTrace_injective h; omega
      have hne12 : indicatorTrace 1 ≠ indicatorTrace 2 :=
        fun h => by have := indicatorTrace_injective h; omega
      rcases hi with hi0 | hi1 | hi2 <;> rcases hj with hj0 | hj1 | hj2
      · exact hinj (hi0.trans hj0.symm)
      · simp [φ, hi0, hj1, hne01.symm] at heq
      · simp [φ, hi0, hj2, hne02.symm, hne12.symm] at heq
      · simp [φ, hi1, hj0, hne01.symm] at heq
      · exact hinj (hi1.trans hj1.symm)
      · simp [φ, hi1, hj2, hne01.symm, hne02.symm, hne12.symm] at heq
      · simp [φ, hi2, hj0, hne02.symm, hne12.symm] at heq
      · simp [φ, hi2, hj1, hne01.symm, hne02.symm, hne12.symm] at heq
      · exact hinj (hi2.trans hj2.symm)
    have hc := Fintype.card_le_of_injective φ hφinj
    simp at hc
  · simp only [cardLeK, Set.mem_ofPred_eq, not_not]
    refine ⟨fun i : Fin 4 => indicatorTrace i.val,
      fun i j h => Fin.ext (indicatorTrace_injective h), fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))

end PNP.HyperpropertySafetyLivenessCore
