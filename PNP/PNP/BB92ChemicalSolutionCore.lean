/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Logic.Relation

/-!
# Chemical Solutions, Structural Laws, and Disjoint-Reaction Confluence (Berry & Boudol 1992)

This module formalizes the foundational abstract chemical machine layer of Gérard Berry and Guy
Boudol, *"The chemical abstract machine"*, *Theoretical Computer Science* **96**(1):217–248
(April 1992), `doi:10.1016/0304-3975(92)90185-i` (preliminary version: POPL 1990).

## Core Formalization Components

1. **Solutions & Nested Membranes (`Solution M`, `MembraneMol A`):**
   - A chemical solution `Solution M := Multiset M` is a finite multiset of molecules `M`.
   - `MembraneMol A` supports arbitrarily nested chemical membranes `{| S |}` (represented as
     `MembraneMol.mem S` over `List (MembraneMol A)` quotiented at the solution level, plus
     membrane-wrapped solutions and explicit airlock molecules `m ◁ S`).
2. **Abstract Chemical Machine (`CHAM M`) with Heating, Cooling, and Reactions:**
   - Reversible heating rules (`heatRule`), generating single-step heating (`HeatStep`, `⇀`),
     single-step cooling (`CoolStep`, `↽`), symmetric heating/cooling (`HeatCoolStep`), and the
     equivalence relation **Structural Equivalence** (`StructEquiv`, `⇌`).
   - Irreversible reaction rules (`reactRule`), closed under the **Chemical Law** (multiset
     context closure `S₁ ⟶ S₂ → S₁ + R ⟶ S₂ + R`) to form `ReactStep` (`⟶_react`), and composed
     modulo structural equivalence to form full chemical transitions (`ChamStep`, `ChamSteps`).
3. **Berry & Boudol's Four Universal CHAM Structural Laws:**
   - **Law 1 (Chemical Law):** `cham_chemical_law` — every heating, cooling, structural
     equivalence, reaction, and multi-step chemical transition applies inside any ambient
     multiset context `S + R`.
   - **Law 2 (Membrane Law):** `MembraneCHAM` & `membrane_law_react` / `membrane_law_struct` —
     reactions and structural rewrites inside a solution `S₁` lift through any enclosing
     membrane `{| S₁ |} ⟶ {| S₂ |}` and nested membrane contexts.
   - **Law 3 (Airlock / Cleanup Laws):** `AirlockStep` & `airlock_reversible_law` — reversible
     membrane extraction `m ◁ S ⇌ {| m |} + S` (and cleanup `{| ∅ |} ⇌ ∅`), letting a molecule
     temporarily enter a membrane airlock to interact with the outer solution.
   - **Law 4 (Inert Solution & Heating-Cooling Reversibility):** `heat_cool_symm`,
     `structEquiv_equivalence`, and `IsInert` — every heating step is exactly inverted by a
     cooling step, structural equivalence is a true equivalence relation on solutions, and inert
     solutions permit no further heating steps.
4. **Parallel Confluence of Disjoint Chemical Reactions (True Concurrency / Diamond Property):**
   - `chemical_diamond_raw` and `chemical_diamond_cham`: any two reactions acting on disjoint
     sub-multisets `R₁` and `R₂` inside `R₁ + R₂ + C` commute in a single step to the common
     reduct `R₁' + R₂' + C`, capturing Berry & Boudol's true-concurrency principle that
     spatially independent chemical reactions occur simultaneously without interference.
   - `disjoint_family_execute`: iterated induction lifting the one-step diamond to arbitrary
     finite lists of disjoint simultaneous reactions.

## Prior Art Credit

The chemical metaphor for concurrent computation originates with J.-P. Banâtre and D. Le Métayer's
*Gamma* formalism (1986/1990) and was developed into the Chemical Abstract Machine (CHAM) with
membranes, airlocks, and reversible heating/cooling by G. Berry and G. Boudol (POPL 1990; TCS 96,
1992, `doi:10.1016/0304-3975(92)90185-i`), influencing R. Milner's structural congruence for the
π-calculus (1992). Multiset rewriting and chemical machines have been formalized in prior work in
Coq, Isabelle/HOL, and Maude; this Lean 4 development builds on Mathlib's `Multiset` and
`Relation` libraries.
-/

namespace PNP.BB92ChemicalSolutionCore

/-! ## Section 1: Chemical Solutions and Abstract CHAM -/

/-- A chemical solution over molecule type `M` is a finite multiset of molecules, matching
Berry & Boudol's commutative-associative soup `{| m₁, m₂, … |}`. -/
abbrev Solution (M : Type*) := Multiset M

/-- The empty chemical solution `∅`. -/
def emptySol {M : Type*} : Solution M := 0

/-- The singleton chemical solution `{| m |}` containing a single molecule `m`. -/
def singleSol {M : Type*} (m : M) : Solution M := {m}

/-- An abstract Chemical Abstract Machine (CHAM) over a molecule type `M`, specified by its
primitive heating rules (`heatRule`) and primitive irreversible reaction rules (`reactRule`).
Cooling is automatically defined as the exact transpose of heating. -/
structure CHAM (M : Type*) where
  -- Primitive heating transitions `S₁ ⇀₀ S₂` (breaking composite molecules apart).
  heatRule : Solution M → Solution M → Prop
  -- Primitive irreversible reaction transitions `S₁ ⟶₀ S₂` (chemical interactions).
  reactRule : Solution M → Solution M → Prop

/-- **Single-step Heating (`⇀`) closed under the Chemical Law:** a primitive heating rule
applied inside an arbitrary ambient multiset context `C`. -/
inductive HeatStep {M : Type*} (𝒞 : CHAM M) : Solution M → Solution M → Prop
  | ctx {S₁ S₂ : Solution M} (C : Solution M) :
      𝒞.heatRule S₁ S₂ → HeatStep 𝒞 (S₁ + C) (S₂ + C)

/-- **Single-step Cooling (`↽`) closed under the Chemical Law:** the exact inverse of heating,
re-assembling molecules inside an arbitrary ambient multiset context `C`. -/
inductive CoolStep {M : Type*} (𝒞 : CHAM M) : Solution M → Solution M → Prop
  | ctx {S₁ S₂ : Solution M} (C : Solution M) :
      𝒞.heatRule S₂ S₁ → CoolStep 𝒞 (S₁ + C) (S₂ + C)

/-- One-step reversible structural transition: either a heating step (`⇀`) or a cooling step
(`↽`). -/
inductive HeatCoolStep {M : Type*} (𝒞 : CHAM M) : Solution M → Solution M → Prop
  | heat {S₁ S₂ : Solution M} : HeatStep 𝒞 S₁ S₂ → HeatCoolStep 𝒞 S₁ S₂
  | cool {S₁ S₂ : Solution M} : CoolStep 𝒞 S₁ S₂ → HeatCoolStep 𝒞 S₁ S₂

/-- **Structural Equivalence (`S₁ ⇌ S₂`):** the reflexive-transitive closure of heating and
cooling steps (equivalently, the equivalence closure of `HeatStep 𝒞`). -/
def StructEquiv {M : Type*} (𝒞 : CHAM M) : Solution M → Solution M → Prop :=
  Relation.ReflTransGen (HeatCoolStep 𝒞)

/-- **Single-step Irreversible Reaction (`⟶_react`) closed under the Chemical Law:** a
primitive reaction rule applied inside an arbitrary ambient multiset context `C`. -/
inductive ReactStep {M : Type*} (𝒞 : CHAM M) : Solution M → Solution M → Prop
  | ctx {S₁ S₂ : Solution M} (C : Solution M) :
      𝒞.reactRule S₁ S₂ → ReactStep 𝒞 (S₁ + C) (S₂ + C)

/-- **Full Single-Step CHAM Transition (`S₁ ⟶_CHAM S₂`):** structural heating/cooling to a
reacting configuration, followed by one irreversible reaction step, followed by optional
heating/cooling. -/
def ChamStep {M : Type*} (𝒞 : CHAM M) (S₁ S₂ : Solution M) : Prop :=
  ∃ T₁ T₂ : Solution M, StructEquiv 𝒞 S₁ T₁ ∧ ReactStep 𝒞 T₁ T₂ ∧ StructEquiv 𝒞 T₂ S₂

/-- Multi-step heating (`⇀*`): reflexive-transitive closure of `HeatStep 𝒞`. -/
def HeatSteps {M : Type*} (𝒞 : CHAM M) : Solution M → Solution M → Prop :=
  Relation.ReflTransGen (HeatStep 𝒞)

/-- Multi-step cooling (`↽*`): reflexive-transitive closure of `CoolStep 𝒞`. -/
def CoolSteps {M : Type*} (𝒞 : CHAM M) : Solution M → Solution M → Prop :=
  Relation.ReflTransGen (CoolStep 𝒞)

/-- Multi-step raw reaction (`⟶_react*`): reflexive-transitive closure of `ReactStep 𝒞`. -/
def ReactSteps {M : Type*} (𝒞 : CHAM M) : Solution M → Solution M → Prop :=
  Relation.ReflTransGen (ReactStep 𝒞)

/-- Multi-step full CHAM execution (`⟶_CHAM*`): reflexive-transitive closure of `ChamStep 𝒞`. -/
def ChamSteps {M : Type*} (𝒞 : CHAM M) : Solution M → Solution M → Prop :=
  Relation.ReflTransGen (ChamStep 𝒞)

/-- A solution `S` is **heat-inert** (`IsHeatInert 𝒞 S`) when no heating step applies to `S`. -/
def IsHeatInert {M : Type*} (𝒞 : CHAM M) (S : Solution M) : Prop :=
  ∀ S' : Solution M, ¬ HeatStep 𝒞 S S'

/-- A solution `S` is **reaction-inert** (`IsReactInert 𝒞 S`) when no reaction step applies to
`S` (even after arbitrary heating/cooling). -/
def IsReactInert {M : Type*} (𝒞 : CHAM M) (S : Solution M) : Prop :=
  ∀ S' : Solution M, ¬ ChamStep 𝒞 S S'

/-- A solution `S` is **completely inert** (`IsInert 𝒞 S`) in Berry & Boudol's sense when no
heating step and no reaction step applies to `S`. -/
def IsInert {M : Type*} (𝒞 : CHAM M) (S : Solution M) : Prop :=
  IsHeatInert 𝒞 S ∧ IsReactInert 𝒞 S

/-! ## Section 2: Universal Law 1 (Chemical Law) & Universal Law 4 (Heating-Cooling Reversibility) -/

/-- **Law 4a (Exact Heating-Cooling Reversibility):** `S₁ ⇀ S₂` if and only if `S₂ ↽ S₁`. -/
theorem heat_cool_symm {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M} :
    HeatStep 𝒞 S₁ S₂ ↔ CoolStep 𝒞 S₂ S₁ := by
  constructor
  · rintro ⟨C, h⟩
    exact CoolStep.ctx C h
  · rintro ⟨C, h⟩
    exact HeatStep.ctx C h

/-- Symmetry of one-step heating/cooling transitions (`HeatCoolStep`). -/
theorem heatCoolStep_symm {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : HeatCoolStep 𝒞 S₁ S₂) : HeatCoolStep 𝒞 S₂ S₁ := by
  cases h with
  | heat h' => exact HeatCoolStep.cool ((heat_cool_symm 𝒞).mp h')
  | cool h' => exact HeatCoolStep.heat ((heat_cool_symm 𝒞).mpr h')

/-- Reflexivity of structural equivalence `StructEquiv`. -/
theorem structEquiv_refl {M : Type*} (𝒞 : CHAM M) (S : Solution M) :
    StructEquiv 𝒞 S S :=
  Relation.ReflTransGen.refl

/-- Symmetry of structural equivalence `StructEquiv`. -/
theorem structEquiv_symm {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : StructEquiv 𝒞 S₁ S₂) : StructEquiv 𝒞 S₂ S₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (heatCoolStep_symm 𝒞 hstep) ih

/-- Transitivity of structural equivalence `StructEquiv`. -/
theorem structEquiv_trans {M : Type*} (𝒞 : CHAM M) {S₁ S₂ S₃ : Solution M}
    (h₁ : StructEquiv 𝒞 S₁ S₂) (h₂ : StructEquiv 𝒞 S₂ S₃) :
    StructEquiv 𝒞 S₁ S₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- **Law 4b (Equivalence Relation):** `StructEquiv 𝒞` is an equivalence relation on solutions. -/
theorem structEquiv_equivalence {M : Type*} (𝒞 : CHAM M) :
    Equivalence (StructEquiv 𝒞) where
  refl := structEquiv_refl 𝒞
  symm := structEquiv_symm 𝒞
  trans := structEquiv_trans 𝒞

/-- Lifting a primitive heating rule directly to `HeatStep` with empty context. -/
theorem heatStep_of_rule {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : 𝒞.heatRule S₁ S₂) : HeatStep 𝒞 S₁ S₂ := by
  simpa using HeatStep.ctx (0 : Solution M) h

/-- Lifting a primitive heating rule directly to `CoolStep` in reverse. -/
theorem coolStep_of_rule {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : 𝒞.heatRule S₁ S₂) : CoolStep 𝒞 S₂ S₁ :=
  (heat_cool_symm 𝒞).mp (heatStep_of_rule 𝒞 h)

/-- Lifting a primitive reaction rule directly to `ReactStep` with empty context. -/
theorem reactStep_of_rule {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : 𝒞.reactRule S₁ S₂) : ReactStep 𝒞 S₁ S₂ := by
  simpa using ReactStep.ctx (0 : Solution M) h

/-- Every multi-step heating sequence embeds into `StructEquiv`. -/
theorem heatSteps_to_structEquiv {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : HeatSteps 𝒞 S₁ S₂) : StructEquiv 𝒞 S₁ S₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (HeatCoolStep.heat hstep)

/-- Every multi-step cooling sequence embeds into `StructEquiv`. -/
theorem coolSteps_to_structEquiv {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : CoolSteps 𝒞 S₁ S₂) : StructEquiv 𝒞 S₁ S₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (HeatCoolStep.cool hstep)

/-- Multi-step heating reverses exactly into multi-step cooling (`S₁ ⇀* S₂ ↔ S₂ ↽* S₁`). -/
theorem heatSteps_iff_coolSteps {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M} :
    HeatSteps 𝒞 S₁ S₂ ↔ CoolSteps 𝒞 S₂ S₁ := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head ((heat_cool_symm 𝒞).mp hstep) ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head ((heat_cool_symm 𝒞).mpr hstep) ih

/-- **Law 1a (Chemical Law for Heating):** `S₁ ⇀ S₂ → S₁ + R ⇀ S₂ + R`. -/
theorem heatStep_add_right {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : HeatStep 𝒞 S₁ S₂) (R : Solution M) : HeatStep 𝒞 (S₁ + R) (S₂ + R) := by
  rcases h with ⟨C, hrule⟩
  simpa [add_assoc] using HeatStep.ctx (C + R) hrule

/-- **Law 1b (Chemical Law for Cooling):** `S₁ ↽ S₂ → S₁ + R ↽ S₂ + R`. -/
theorem coolStep_add_right {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : CoolStep 𝒞 S₁ S₂) (R : Solution M) : CoolStep 𝒞 (S₁ + R) (S₂ + R) :=
  (heat_cool_symm 𝒞).mp (heatStep_add_right 𝒞 ((heat_cool_symm 𝒞).mpr h) R)

/-- **Law 1c (Chemical Law for Structural Equivalence):** `S₁ ⇌ S₂ → S₁ + R ⇌ S₂ + R`. -/
theorem structEquiv_add_right {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : StructEquiv 𝒞 S₁ S₂) (R : Solution M) : StructEquiv 𝒞 (S₁ + R) (S₂ + R) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    cases hstep with
    | heat h' => exact Relation.ReflTransGen.tail ih (HeatCoolStep.heat (heatStep_add_right 𝒞 h' R))
    | cool h' => exact Relation.ReflTransGen.tail ih (HeatCoolStep.cool (coolStep_add_right 𝒞 h' R))

/-- Congruence of `StructEquiv` under multiset addition on both sides. -/
theorem structEquiv_add {M : Type*} (𝒞 : CHAM M) {S₁ S₂ T₁ T₂ : Solution M}
    (hS : StructEquiv 𝒞 S₁ S₂) (hT : StructEquiv 𝒞 T₁ T₂) :
    StructEquiv 𝒞 (S₁ + T₁) (S₂ + T₂) := by
  have h1 : StructEquiv 𝒞 (S₁ + T₁) (S₂ + T₁) := structEquiv_add_right 𝒞 hS T₁
  have h2 : StructEquiv 𝒞 (T₁ + S₂) (T₂ + S₂) := structEquiv_add_right 𝒞 hT S₂
  rw [add_comm T₁ S₂, add_comm T₂ S₂] at h2
  exact structEquiv_trans 𝒞 h1 h2

/-- **Law 1d (Chemical Law for Reactions):** `S₁ ⟶_react S₂ → S₁ + R ⟶_react S₂ + R`. -/
theorem reactStep_add_right {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : ReactStep 𝒞 S₁ S₂) (R : Solution M) : ReactStep 𝒞 (S₁ + R) (S₂ + R) := by
  rcases h with ⟨C, hrule⟩
  simpa [add_assoc] using ReactStep.ctx (C + R) hrule

/-- Chemical Law for left multiset context on `ReactStep`. -/
theorem reactStep_add_left {M : Type*} (𝒞 : CHAM M) (L : Solution M) {S₁ S₂ : Solution M}
    (h : ReactStep 𝒞 S₁ S₂) : ReactStep 𝒞 (L + S₁) (L + S₂) := by
  rw [add_comm L S₁, add_comm L S₂]
  exact reactStep_add_right 𝒞 h L

/-- **Law 1e (Chemical Law for Full CHAM Steps):** `S₁ ⟶_CHAM S₂ → S₁ + R ⟶_CHAM S₂ + R`. -/
theorem chamStep_add_right {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : ChamStep 𝒞 S₁ S₂) (R : Solution M) : ChamStep 𝒞 (S₁ + R) (S₂ + R) := by
  rcases h with ⟨T₁, T₂, h1, hreact, h2⟩
  exact ⟨T₁ + R, T₂ + R, structEquiv_add_right 𝒞 h1 R,
    reactStep_add_right 𝒞 hreact R, structEquiv_add_right 𝒞 h2 R⟩

/-- Chemical Law for multi-step full CHAM execution `ChamSteps`. -/
theorem chamSteps_add_right {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : ChamSteps 𝒞 S₁ S₂) (R : Solution M) : ChamSteps 𝒞 (S₁ + R) (S₂ + R) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (chamStep_add_right 𝒞 hstep R)

/-- Structural equivalence absorbs into `ChamStep` on both the left and right. -/
theorem chamStep_of_structEquiv {M : Type*} (𝒞 : CHAM M) {S₁ S₁' S₂' S₂ : Solution M}
    (hl : StructEquiv 𝒞 S₁ S₁') (hm : ChamStep 𝒞 S₁' S₂') (hr : StructEquiv 𝒞 S₂' S₂) :
    ChamStep 𝒞 S₁ S₂ := by
  rcases hm with ⟨T₁, T₂, h1, hreact, h2⟩
  exact ⟨T₁, T₂, structEquiv_trans 𝒞 hl h1, hreact, structEquiv_trans 𝒞 h2 hr⟩

/-- Any raw reaction step lifts directly to a full `ChamStep`. -/
theorem chamStep_of_reactStep {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : ReactStep 𝒞 S₁ S₂) : ChamStep 𝒞 S₁ S₂ :=
  ⟨S₁, S₂, structEquiv_refl 𝒞 S₁, h, structEquiv_refl 𝒞 S₂⟩

/-- Multi-step raw reactions lift to multi-step full CHAM execution. -/
theorem chamSteps_of_reactSteps {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (h : ReactSteps 𝒞 S₁ S₂) : ChamSteps 𝒞 S₁ S₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (chamStep_of_reactStep 𝒞 hstep)

/-- Bundled statement of **Universal Law 1 (Chemical Law)** across heating, cooling,
structural equivalence, reactions, and multi-step CHAM execution. -/
theorem cham_chemical_law {M : Type*} (𝒞 : CHAM M) (R : Solution M) :
    (∀ {S₁ S₂}, HeatStep 𝒞 S₁ S₂ → HeatStep 𝒞 (S₁ + R) (S₂ + R)) ∧
    (∀ {S₁ S₂}, CoolStep 𝒞 S₁ S₂ → CoolStep 𝒞 (S₁ + R) (S₂ + R)) ∧
    (∀ {S₁ S₂}, StructEquiv 𝒞 S₁ S₂ → StructEquiv 𝒞 (S₁ + R) (S₂ + R)) ∧
    (∀ {S₁ S₂}, ReactStep 𝒞 S₁ S₂ → ReactStep 𝒞 (S₁ + R) (S₂ + R)) ∧
    (∀ {S₁ S₂}, ChamStep 𝒞 S₁ S₂ → ChamStep 𝒞 (S₁ + R) (S₂ + R)) ∧
    (∀ {S₁ S₂}, ChamSteps 𝒞 S₁ S₂ → ChamSteps 𝒞 (S₁ + R) (S₂ + R)) :=
  ⟨fun h => heatStep_add_right 𝒞 h R,
   fun h => coolStep_add_right 𝒞 h R,
   fun h => structEquiv_add_right 𝒞 h R,
   fun h => reactStep_add_right 𝒞 h R,
   fun h => chamStep_add_right 𝒞 h R,
   fun h => chamSteps_add_right 𝒞 h R⟩

/-- Reaction-inertness is preserved across structural equivalence `S₁ ⇌ S₂`. -/
theorem isReactInert_of_structEquiv {M : Type*} (𝒞 : CHAM M) {S₁ S₂ : Solution M}
    (heq : StructEquiv 𝒞 S₁ S₂) (hin : IsReactInert 𝒞 S₁) : IsReactInert 𝒞 S₂ := by
  intro S' hstep
  exact hin S' (chamStep_of_structEquiv 𝒞 heq hstep (structEquiv_refl 𝒞 S'))

/-- Heat-inertness is closed downward under sub-multisets: if `S + R` cannot heat, neither
can `S`. -/
theorem isHeatInert_of_add_right {M : Type*} (𝒞 : CHAM M) {S R : Solution M}
    (hin : IsHeatInert 𝒞 (S + R)) : IsHeatInert 𝒞 S := by
  intro S' hstep
  exact hin (S' + R) (heatStep_add_right 𝒞 hstep R)

/-! ## Section 3: Nested Membranes, Membrane Law (Law 2), and Airlock / Cleanup Laws (Law 3) -/

/-- A molecule with arbitrarily nested chemical membranes and airlocks over atomic molecules `A`.
- `atom a`: an atomic (non-membrane) molecule `a : A`.
- `mem S`: a membrane `{| S |}` encapsulating a sub-solution `S : Solution (MembraneMol A)`.
- `airlock m S`: Berry & Boudol's airlock molecule `m ◁ S`, exposing molecule `m` at the
  boundary of sub-solution `S` so it can interact with the surrounding solution. -/
inductive MembraneMol (A : Type*) : Type _
  | atom : A → MembraneMol A
  | mem : List (MembraneMol A) → MembraneMol A
  | airlock : MembraneMol A → List (MembraneMol A) → MembraneMol A

/-- A solution of nested-membrane molecules. -/
abbrev MembraneSol (A : Type*) := Solution (MembraneMol A)

/-- Convenience constructor wrapping a finite list of molecules inside a membrane `{| xs |}`
as a singleton solution. -/
def memSol {A : Type*} (xs : List (MembraneMol A)) : MembraneSol A :=
  {MembraneMol.mem xs}

/-- Convenience constructor for an airlock molecule `m ◁ xs` as a singleton solution. -/
def airlockSol {A : Type*} (m : MembraneMol A) (xs : List (MembraneMol A)) : MembraneSol A :=
  {MembraneMol.airlock m xs}

/-- **Universal Law 2 & Law 3 Closure for Membrane Solutions:**
Given primitive base heating rules (`baseHeat`) and base reaction rules (`baseReact`) on
`MembraneSol A`, we close both relations under:
1. Multiset equivalence of membrane contents (`mem xs` when `(xs : Multiset _) = (ys : Multiset _)`),
2. **Law 3a (Airlock Law):** `{| m :: xs |} ⇌ { m ◁ xs }` (reversibly extracting any molecule `m`
   from a membrane into an airlock `m ◁ xs`, and conversely re-absorbing `m ◁ xs` into `{| m :: xs |}`),
3. **Law 3b (Cleanup Law):** `{| [] |} ⇌ ∅` (reversibly dissolving an empty membrane),
4. **Law 2 (Membrane Law):** whenever an inner solution `xs` heats or reacts to `ys`, the
   enclosing membrane `{| xs |}` heats or reacts to `{| ys |}` (and likewise inside an airlock's
   inner compartment `m ◁ xs`), closed under the Chemical Law. -/
structure MembraneSpec (A : Type*) where
  -- Base primitive heating rules on membrane solutions.
  baseHeat : MembraneSol A → MembraneSol A → Prop
  -- Base primitive reaction rules on membrane solutions.
  baseReact : MembraneSol A → MembraneSol A → Prop

/-- Primitive membrane heating rules incorporating permutation of membrane contents, the
Airlock Law (`{| m :: xs |} ⇀ {m ◁ xs}`), the Cleanup Law (`{| [] |} ⇀ ∅`), and recursive
Membrane Law closure. -/
inductive MembraneHeatRule {A : Type*} (𝒮 : MembraneSpec A) :
    MembraneSol A → MembraneSol A → Prop
  | base {S₁ S₂ : MembraneSol A} :
      𝒮.baseHeat S₁ S₂ → MembraneHeatRule 𝒮 S₁ S₂
  | perm {xs ys : List (MembraneMol A)} :
      (xs : Multiset (MembraneMol A)) = (ys : Multiset (MembraneMol A)) →
      MembraneHeatRule 𝒮 (memSol xs) (memSol ys)
  | airlock_extract (m : MembraneMol A) (xs : List (MembraneMol A)) :
      MembraneHeatRule 𝒮 (memSol (m :: xs)) (airlockSol m xs)
  | cleanup_empty :
      MembraneHeatRule 𝒮 (memSol []) 0
  | in_membrane {xs ys : List (MembraneMol A)} :
      MembraneHeatRule 𝒮 (xs : MembraneSol A) (ys : MembraneSol A) →
      MembraneHeatRule 𝒮 (memSol xs) (memSol ys)
  | in_membrane_ctx {xs ys : List (MembraneMol A)} (C : MembraneSol A) :
      MembraneHeatRule 𝒮 (xs : MembraneSol A) (ys : MembraneSol A) →
      (∀ (xs' ys' : List (MembraneMol A)),
        (xs' : MembraneSol A) = (xs : MembraneSol A) + C →
        (ys' : MembraneSol A) = (ys : MembraneSol A) + C →
        MembraneHeatRule 𝒮 (memSol xs') (memSol ys'))
  | in_airlock_inner (m : MembraneMol A) {xs ys : List (MembraneMol A)} :
      MembraneHeatRule 𝒮 (xs : MembraneSol A) (ys : MembraneSol A) →
      MembraneHeatRule 𝒮 (airlockSol m xs) (airlockSol m ys)

/-- Primitive membrane reaction rules incorporating base reactions and **Universal Law 2
(Membrane Law)**: reactions inside any membrane `{| S₁ |}` lift to `{| S₂ |}`, even inside
arbitrary inner contexts `C` and arbitrary outer membrane nesting. -/
inductive MembraneReactRule {A : Type*} (𝒮 : MembraneSpec A) :
    MembraneSol A → MembraneSol A → Prop
  | base {S₁ S₂ : MembraneSol A} :
      𝒮.baseReact S₁ S₂ → MembraneReactRule 𝒮 S₁ S₂
  | in_membrane {xs ys : List (MembraneMol A)} (C : MembraneSol A) :
      MembraneReactRule 𝒮 (xs : MembraneSol A) (ys : MembraneSol A) →
      ∀ (xs' ys' : List (MembraneMol A)),
        (xs' : MembraneSol A) = (xs : MembraneSol A) + C →
        (ys' : MembraneSol A) = (ys : MembraneSol A) + C →
        MembraneReactRule 𝒮 (memSol xs') (memSol ys')
  | in_airlock_inner (m : MembraneMol A) {xs ys : List (MembraneMol A)} (C : MembraneSol A) :
      MembraneReactRule 𝒮 (xs : MembraneSol A) (ys : MembraneSol A) →
      ∀ (xs' ys' : List (MembraneMol A)),
        (xs' : MembraneSol A) = (xs : MembraneSol A) + C →
        (ys' : MembraneSol A) = (ys : MembraneSol A) + C →
        MembraneReactRule 𝒮 (airlockSol m xs') (airlockSol m ys')

/-- The induced `CHAM (MembraneMol A)` for any `MembraneSpec A`. -/
def membraneCHAM {A : Type*} (𝒮 : MembraneSpec A) : CHAM (MembraneMol A) where
  heatRule := MembraneHeatRule 𝒮
  reactRule := MembraneReactRule 𝒮

/-- Every `Multiset α` has a concrete `List α` representative (via `Quotient.exists_rep`). -/
theorem multiset_exists_list_rep {α : Type*} (S : Multiset α) :
    ∃ xs : List α, (xs : Multiset α) = S :=
  Quotient.exists_rep S

/-- **Universal Law 2a (Membrane Law for Raw Reactions):**
Whenever `ReactStep (membraneCHAM 𝒮) (xs : MembraneSol A) (ys : MembraneSol A)`, the enclosing
membranes react in one step: `ReactStep (membraneCHAM 𝒮) (memSol xs) (memSol ys)`. -/
theorem membrane_law_react {A : Type*} (𝒮 : MembraneSpec A)
    {xs ys : List (MembraneMol A)}
    (h : ReactStep (membraneCHAM 𝒮) (xs : MembraneSol A) (ys : MembraneSol A)) :
    ReactStep (membraneCHAM 𝒮) (memSol xs) (memSol ys) := by
  generalize hX : (xs : MembraneSol A) = X at h
  generalize hY : (ys : MembraneSol A) = Y at h
  cases h with
  | @ctx S₁ S₂ C hrule =>
    obtain ⟨r₁, hr₁⟩ := multiset_exists_list_rep S₁
    obtain ⟨r₂, hr₂⟩ := multiset_exists_list_rep S₂
    have hrule' : MembraneReactRule 𝒮 (r₁ : MembraneSol A) (r₂ : MembraneSol A) := by
      rwa [hr₁, hr₂]
    have hxs : (xs : MembraneSol A) = (r₁ : MembraneSol A) + C := by
      rw [hr₁, hX]
    have hys : (ys : MembraneSol A) = (r₂ : MembraneSol A) + C := by
      rw [hr₂, hY]
    exact reactStep_of_rule (membraneCHAM 𝒮)
      (MembraneReactRule.in_membrane C hrule' xs ys hxs hys)

/-- **Universal Law 2b (Membrane Law for Heating):**
Whenever `HeatStep (membraneCHAM 𝒮) (xs : MembraneSol A) (ys : MembraneSol A)`, the enclosing
membranes heat in one step: `HeatStep (membraneCHAM 𝒮) (memSol xs) (memSol ys)`. -/
theorem membrane_law_heat {A : Type*} (𝒮 : MembraneSpec A)
    {xs ys : List (MembraneMol A)}
    (h : HeatStep (membraneCHAM 𝒮) (xs : MembraneSol A) (ys : MembraneSol A)) :
    HeatStep (membraneCHAM 𝒮) (memSol xs) (memSol ys) := by
  generalize hX : (xs : MembraneSol A) = X at h
  generalize hY : (ys : MembraneSol A) = Y at h
  cases h with
  | @ctx S₁ S₂ C hrule =>
    obtain ⟨r₁, hr₁⟩ := multiset_exists_list_rep S₁
    obtain ⟨r₂, hr₂⟩ := multiset_exists_list_rep S₂
    have hrule' : MembraneHeatRule 𝒮 (r₁ : MembraneSol A) (r₂ : MembraneSol A) := by
      rwa [hr₁, hr₂]
    have hxs : (xs : MembraneSol A) = (r₁ : MembraneSol A) + C := by
      rw [hr₁, hX]
    have hys : (ys : MembraneSol A) = (r₂ : MembraneSol A) + C := by
      rw [hr₂, hY]
    exact heatStep_of_rule (membraneCHAM 𝒮)
      (MembraneHeatRule.in_membrane_ctx C hrule' xs ys hxs hys)

/-- **Universal Law 2c (Membrane Law for Cooling):**
Cooling inside a membrane lifts to cooling of the enclosing membrane. -/
theorem membrane_law_cool {A : Type*} (𝒮 : MembraneSpec A)
    {xs ys : List (MembraneMol A)}
    (h : CoolStep (membraneCHAM 𝒮) (xs : MembraneSol A) (ys : MembraneSol A)) :
    CoolStep (membraneCHAM 𝒮) (memSol xs) (memSol ys) :=
  (heat_cool_symm (membraneCHAM 𝒮)).mp
    (membrane_law_heat 𝒮 ((heat_cool_symm (membraneCHAM 𝒮)).mpr h))

/-- **Universal Law 2d (Membrane Law for Structural Equivalence):**
If `(xs : MembraneSol A) ⇌ (ys : MembraneSol A)`, then `{| xs |} ⇌ {| ys |}`. -/
theorem membrane_law_struct {A : Type*} (𝒮 : MembraneSpec A)
    {xs ys : List (MembraneMol A)}
    (h : StructEquiv (membraneCHAM 𝒮) (xs : MembraneSol A) (ys : MembraneSol A)) :
    StructEquiv (membraneCHAM 𝒮) (memSol xs) (memSol ys) := by
  have haux : ∀ {S₁ S₂ : MembraneSol A},
      StructEquiv (membraneCHAM 𝒮) S₁ S₂ →
      ∀ (l₁ l₂ : List (MembraneMol A)),
        (l₁ : MembraneSol A) = S₁ → (l₂ : MembraneSol A) = S₂ →
        StructEquiv (membraneCHAM 𝒮) (memSol l₁) (memSol l₂) := by
    intro S₁ S₂ hst
    induction hst with
    | refl =>
      intro l₁ l₂ h₁ h₂
      have hperm : (l₁ : MembraneSol A) = (l₂ : MembraneSol A) := h₁.trans h₂.symm
      exact Relation.ReflTransGen.single
        (HeatCoolStep.heat (heatStep_of_rule (membraneCHAM 𝒮) (MembraneHeatRule.perm hperm)))
    | @tail S₂ S₃ _ hstep ih =>
      intro l₁ l₃ h₁ h₃
      obtain ⟨l₂, hl₂⟩ := multiset_exists_list_rep S₂
      have hpre := ih l₁ l₂ h₁ hl₂
      have hstep' : HeatCoolStep (membraneCHAM 𝒮) (l₂ : MembraneSol A) (l₃ : MembraneSol A) := by
        rwa [hl₂, h₃]
      cases hstep' with
      | heat hh =>
        exact Relation.ReflTransGen.tail hpre (HeatCoolStep.heat (membrane_law_heat 𝒮 hh))
      | cool hc =>
        exact Relation.ReflTransGen.tail hpre (HeatCoolStep.cool (membrane_law_cool 𝒮 hc))
  exact haux h xs ys rfl rfl

/-- **Universal Law 2e (Membrane Law for Full CHAM Steps):**
Full transitions inside a membrane lift to full transitions of the enclosing membrane. -/
theorem membrane_law_cham {A : Type*} (𝒮 : MembraneSpec A)
    {xs ys : List (MembraneMol A)}
    (h : ChamStep (membraneCHAM 𝒮) (xs : MembraneSol A) (ys : MembraneSol A)) :
    ChamStep (membraneCHAM 𝒮) (memSol xs) (memSol ys) := by
  rcases h with ⟨T₁, T₂, h1, hreact, h2⟩
  obtain ⟨l₁, hl₁⟩ := multiset_exists_list_rep T₁
  obtain ⟨l₂, hl₂⟩ := multiset_exists_list_rep T₂
  rw [← hl₁] at h1 hreact
  rw [← hl₂] at hreact h2
  exact ⟨memSol l₁, memSol l₂, membrane_law_struct 𝒮 h1,
    membrane_law_react 𝒮 hreact, membrane_law_struct 𝒮 h2⟩

/-- **Universal Law 3a (Reversible Airlock Extraction Law):**
Any molecule `m` in a membrane `{| m :: xs |}` can reversibly enter the airlock `m ◁ xs`
(heating) and reversibly return to `{| m :: xs |}` (cooling), even inside any ambient context `C`. -/
theorem airlock_reversible_law {A : Type*} (𝒮 : MembraneSpec A)
    (m : MembraneMol A) (xs : List (MembraneMol A)) (C : MembraneSol A) :
    HeatStep (membraneCHAM 𝒮) (memSol (m :: xs) + C) (airlockSol m xs + C) ∧
    CoolStep (membraneCHAM 𝒮) (airlockSol m xs + C) (memSol (m :: xs) + C) ∧
    StructEquiv (membraneCHAM 𝒮) (memSol (m :: xs) + C) (airlockSol m xs + C) ∧
    StructEquiv (membraneCHAM 𝒮) (airlockSol m xs + C) (memSol (m :: xs) + C) := by
  have hh : HeatStep (membraneCHAM 𝒮) (memSol (m :: xs) + C) (airlockSol m xs + C) :=
    HeatStep.ctx C (MembraneHeatRule.airlock_extract m xs)
  have hc : CoolStep (membraneCHAM 𝒮) (airlockSol m xs + C) (memSol (m :: xs) + C) :=
    (heat_cool_symm (membraneCHAM 𝒮)).mp hh
  exact ⟨hh, hc, Relation.ReflTransGen.single (HeatCoolStep.heat hh),
    Relation.ReflTransGen.single (HeatCoolStep.cool hc)⟩

/-- **Universal Law 3b (Reversible Cleanup Law):**
An empty membrane `{| [] |}` reversibly dissolves to `∅` (heating) and reforms (cooling) in
any ambient context `C`. -/
theorem cleanup_reversible_law {A : Type*} (𝒮 : MembraneSpec A) (C : MembraneSol A) :
    HeatStep (membraneCHAM 𝒮) (memSol [] + C) C ∧
    CoolStep (membraneCHAM 𝒮) C (memSol [] + C) ∧
    StructEquiv (membraneCHAM 𝒮) (memSol [] + C) C := by
  have hh0 : HeatStep (membraneCHAM 𝒮) (memSol [] + C) (0 + C) :=
    HeatStep.ctx C MembraneHeatRule.cleanup_empty
  have hh : HeatStep (membraneCHAM 𝒮) (memSol [] + C) C := by
    simpa using hh0
  have hc : CoolStep (membraneCHAM 𝒮) C (memSol [] + C) :=
    (heat_cool_symm (membraneCHAM 𝒮)).mp hh
  exact ⟨hh, hc, Relation.ReflTransGen.single (HeatCoolStep.heat hh)⟩

/-- **Universal Law 3c (Airlock Permutation / Any-Member Extraction):**
Any molecule `m` occurring anywhere in a membrane `{| xs |}` (not only at list head) can be
extracted into an airlock `m ◁ ys` via structural equivalence, where `(m :: ys : Multiset _) = xs`. -/
theorem airlock_extract_any_member {A : Type*} (𝒮 : MembraneSpec A)
    {m : MembraneMol A} {xs : List (MembraneMol A)}
    (hm : m ∈ (xs : MembraneSol A)) :
    ∃ ys : List (MembraneMol A),
      (m :: ys : MembraneSol A) = (xs : MembraneSol A) ∧
      StructEquiv (membraneCHAM 𝒮) (memSol xs) (airlockSol m ys) := by
  have hm' : m ∈ xs := Multiset.mem_coe.mp hm
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm'
  refine ⟨l₁ ++ l₂, ?_, ?_⟩
  · have hperm : (m :: (l₁ ++ l₂)).Perm (l₁ ++ m :: l₂) := List.perm_middle.symm
    exact Multiset.coe_eq_coe.mpr hperm
  · have hperm : ((l₁ ++ m :: l₂ : List (MembraneMol A)) : MembraneSol A) =
        ((m :: (l₁ ++ l₂) : List (MembraneMol A)) : MembraneSol A) :=
      Multiset.coe_eq_coe.mpr List.perm_middle
    have h1 : StructEquiv (membraneCHAM 𝒮) (memSol (l₁ ++ m :: l₂)) (memSol (m :: (l₁ ++ l₂))) :=
      Relation.ReflTransGen.single
        (HeatCoolStep.heat (heatStep_of_rule (membraneCHAM 𝒮) (MembraneHeatRule.perm hperm)))
    have h2 : StructEquiv (membraneCHAM 𝒮) (memSol (m :: (l₁ ++ l₂))) (airlockSol m (l₁ ++ l₂)) := by
      simpa using (airlock_reversible_law 𝒮 m (l₁ ++ l₂) 0).2.2.1
    exact structEquiv_trans (membraneCHAM 𝒮) h1 h2

/-! ## Section 4: Parallel Confluence of Disjoint Chemical Reactions (True Concurrency Diamond) -/

/-- **Parallel Confluence / Diamond Property for Disjoint Raw Reactions (`ChemicalDiamond`):**
If primitive reaction `R₁ ⟶₀ R₁'` and primitive reaction `R₂ ⟶₀ R₂'` act on disjoint
sub-multisets of the ambient solution `R₁ + R₂ + C`, then executing either reaction first
can be completed in a single step by the other to reach the exact same solution
`R₁' + R₂' + C`. -/
theorem chemical_diamond_raw {M : Type*} (𝒞 : CHAM M)
    {R₁ R₁' R₂ R₂' C : Solution M}
    (h₁ : 𝒞.reactRule R₁ R₁') (h₂ : 𝒞.reactRule R₂ R₂') :
    ReactStep 𝒞 (R₁ + R₂ + C) (R₁' + R₂ + C) ∧
    ReactStep 𝒞 (R₁ + R₂ + C) (R₁ + R₂' + C) ∧
    ReactStep 𝒞 (R₁' + R₂ + C) (R₁' + R₂' + C) ∧
    ReactStep 𝒞 (R₁ + R₂' + C) (R₁' + R₂' + C) := by
  have step1a : ReactStep 𝒞 (R₁ + R₂ + C) (R₁' + R₂ + C) := by
    simpa [add_assoc] using ReactStep.ctx (R₂ + C) h₁
  have step1b : ReactStep 𝒞 (R₁ + R₂ + C) (R₁ + R₂' + C) := by
    have h := ReactStep.ctx (R₁ + C) h₂
    have heq1 : R₂ + (R₁ + C) = R₁ + R₂ + C := by
      rw [← add_assoc, add_comm R₂ R₁]
    have heq2 : R₂' + (R₁ + C) = R₁ + R₂' + C := by
      rw [← add_assoc, add_comm R₂' R₁]
    rwa [heq1, heq2] at h
  have step2a : ReactStep 𝒞 (R₁' + R₂ + C) (R₁' + R₂' + C) := by
    have h := ReactStep.ctx (R₁' + C) h₂
    have heq1 : R₂ + (R₁' + C) = R₁' + R₂ + C := by
      rw [← add_assoc, add_comm R₂ R₁']
    have heq2 : R₂' + (R₁' + C) = R₁' + R₂' + C := by
      rw [← add_assoc, add_comm R₂' R₁']
    rwa [heq1, heq2] at h
  have step2b : ReactStep 𝒞 (R₁ + R₂' + C) (R₁' + R₂' + C) := by
    simpa [add_assoc] using ReactStep.ctx (R₂' + C) h₁
  exact ⟨step1a, step1b, step2a, step2b⟩

/-- **Generalized Disjoint-Subsolution Diamond for Full CHAM Steps (`ChamStep`):**
If `S₁ ⟶_CHAM S₁'` and `S₂ ⟶_CHAM S₂'` are arbitrary full CHAM transitions (including
independent internal heating/cooling phases), then in any combined solution `S₁ + S₂ + C`
they commute in one step to `S₁' + S₂' + C`. -/
theorem chemical_diamond_cham {M : Type*} (𝒞 : CHAM M)
    {S₁ S₁' S₂ S₂' C : Solution M}
    (h₁ : ChamStep 𝒞 S₁ S₁') (h₂ : ChamStep 𝒞 S₂ S₂') :
    ChamStep 𝒞 (S₁ + S₂ + C) (S₁' + S₂ + C) ∧
    ChamStep 𝒞 (S₁ + S₂ + C) (S₁ + S₂' + C) ∧
    ChamStep 𝒞 (S₁' + S₂ + C) (S₁' + S₂' + C) ∧
    ChamStep 𝒞 (S₁ + S₂' + C) (S₁' + S₂' + C) := by
  have step1a : ChamStep 𝒞 (S₁ + S₂ + C) (S₁' + S₂ + C) := by
    simpa [add_assoc] using chamStep_add_right 𝒞 h₁ (S₂ + C)
  have step1b : ChamStep 𝒞 (S₁ + S₂ + C) (S₁ + S₂' + C) := by
    have h := chamStep_add_right 𝒞 h₂ (S₁ + C)
    have heq1 : S₂ + (S₁ + C) = S₁ + S₂ + C := by
      rw [← add_assoc, add_comm S₂ S₁]
    have heq2 : S₂' + (S₁ + C) = S₁ + S₂' + C := by
      rw [← add_assoc, add_comm S₂' S₁]
    rwa [heq1, heq2] at h
  have step2a : ChamStep 𝒞 (S₁' + S₂ + C) (S₁' + S₂' + C) := by
    have h := chamStep_add_right 𝒞 h₂ (S₁' + C)
    have heq1 : S₂ + (S₁' + C) = S₁' + S₂ + C := by
      rw [← add_assoc, add_comm S₂ S₁']
    have heq2 : S₂' + (S₁' + C) = S₁' + S₂' + C := by
      rw [← add_assoc, add_comm S₂' S₁']
    rwa [heq1, heq2] at h
  have step2b : ChamStep 𝒞 (S₁ + S₂' + C) (S₁' + S₂' + C) := by
    simpa [add_assoc] using chamStep_add_right 𝒞 h₁ (S₂' + C)
  exact ⟨step1a, step1b, step2a, step2b⟩

/-- **Multi-Step Disjoint-Subsolution Confluence:**
If `S₁ ⟶_CHAM* S₁'` and `S₂ ⟶_CHAM* S₂'`, then in `S₁ + S₂ + C` both independent execution
sequences commute to `S₁' + S₂' + C`. -/
theorem chemical_diamond_chamSteps {M : Type*} (𝒞 : CHAM M)
    {S₁ S₁' S₂ S₂' C : Solution M}
    (h₁ : ChamSteps 𝒞 S₁ S₁') (h₂ : ChamSteps 𝒞 S₂ S₂') :
    ChamSteps 𝒞 (S₁ + S₂ + C) (S₁' + S₂ + C) ∧
    ChamSteps 𝒞 (S₁ + S₂ + C) (S₁ + S₂' + C) ∧
    ChamSteps 𝒞 (S₁' + S₂ + C) (S₁' + S₂' + C) ∧
    ChamSteps 𝒞 (S₁ + S₂' + C) (S₁' + S₂' + C) ∧
    ChamSteps 𝒞 (S₁ + S₂ + C) (S₁' + S₂' + C) := by
  have step1a : ChamSteps 𝒞 (S₁ + S₂ + C) (S₁' + S₂ + C) := by
    simpa [add_assoc] using chamSteps_add_right 𝒞 h₁ (S₂ + C)
  have step1b : ChamSteps 𝒞 (S₁ + S₂ + C) (S₁ + S₂' + C) := by
    have h := chamSteps_add_right 𝒞 h₂ (S₁ + C)
    have heq1 : S₂ + (S₁ + C) = S₁ + S₂ + C := by
      rw [← add_assoc, add_comm S₂ S₁]
    have heq2 : S₂' + (S₁ + C) = S₁ + S₂' + C := by
      rw [← add_assoc, add_comm S₂' S₁]
    rwa [heq1, heq2] at h
  have step2a : ChamSteps 𝒞 (S₁' + S₂ + C) (S₁' + S₂' + C) := by
    have h := chamSteps_add_right 𝒞 h₂ (S₁' + C)
    have heq1 : S₂ + (S₁' + C) = S₁' + S₂ + C := by
      rw [← add_assoc, add_comm S₂ S₁']
    have heq2 : S₂' + (S₁' + C) = S₁' + S₂' + C := by
      rw [← add_assoc, add_comm S₂' S₁']
    rwa [heq1, heq2] at h
  have step2b : ChamSteps 𝒞 (S₁ + S₂' + C) (S₁' + S₂' + C) := by
    simpa [add_assoc] using chamSteps_add_right 𝒞 h₁ (S₂' + C)
  exact ⟨step1a, step1b, step2a, step2b, Relation.ReflTransGen.trans step1a step2a⟩

/-- Multiset sum of a list of solutions. -/
def sumSolutions {M : Type*} : List (Solution M) → Solution M
  | [] => 0
  | S :: Ss => S + sumSolutions Ss

/-- **Simultaneous Disjoint-Family Execution (`disjoint_family_execute`):**
Any finite family of pairwise-independent reactions `(Sᵢ, Sᵢ')` executes inside an ambient
context `C` to replace `∑ Sᵢ + C` with `∑ Sᵢ' + C` in `List.length` steps. -/
theorem disjoint_family_execute {M : Type*} (𝒞 : CHAM M)
    (pairs : List (Solution M × Solution M)) (C : Solution M)
    (hsteps : ∀ p ∈ pairs, ChamStep 𝒞 p.1 p.2) :
    ChamSteps 𝒞 (sumSolutions (pairs.map Prod.fst) + C)
                (sumSolutions (pairs.map Prod.snd) + C) := by
  induction pairs with
  | nil => exact Relation.ReflTransGen.refl
  | cons p ps ih =>
    simp only [List.map_cons, sumSolutions]
    have hp : ChamStep 𝒞 p.1 p.2 := hsteps p (by simp)
    have hps : ChamSteps 𝒞 (sumSolutions (ps.map Prod.fst) + C)
                           (sumSolutions (ps.map Prod.snd) + C) :=
      ih (fun q hq => hsteps q (by simp [hq]))
    have hfirst : ChamStep 𝒞 (p.1 + sumSolutions (ps.map Prod.fst) + C)
                             (p.2 + sumSolutions (ps.map Prod.fst) + C) := by
      simpa [add_assoc] using chamStep_add_right 𝒞 hp (sumSolutions (ps.map Prod.fst) + C)
    have hrest : ChamSteps 𝒞 (p.2 + (sumSolutions (ps.map Prod.fst) + C))
                             (p.2 + (sumSolutions (ps.map Prod.snd) + C)) := by
      rw [add_comm p.2, add_comm p.2]
      exact chamSteps_add_right 𝒞 hps p.2
    rw [add_assoc p.1, add_assoc p.2]
    exact Relation.ReflTransGen.head (by simpa [add_assoc] using hfirst) hrest

/-- Bundled statement of **Berry & Boudol's Four Universal CHAM Structural Laws** plus the
**Disjoint-Reaction Parallel Confluence Diamond** for `membraneCHAM 𝒮`. -/
theorem bb92_four_universal_laws_and_diamond {A : Type*} (𝒮 : MembraneSpec A) :
    -- Law 1 (Chemical Law)
    (∀ (R : MembraneSol A) {S₁ S₂ : MembraneSol A},
      ChamStep (membraneCHAM 𝒮) S₁ S₂ → ChamStep (membraneCHAM 𝒮) (S₁ + R) (S₂ + R)) ∧
    -- Law 2 (Membrane Law)
    (∀ {xs ys : List (MembraneMol A)},
      ChamStep (membraneCHAM 𝒮) (xs : MembraneSol A) (ys : MembraneSol A) →
      ChamStep (membraneCHAM 𝒮) (memSol xs) (memSol ys)) ∧
    -- Law 3 (Airlock & Cleanup Laws)
    (∀ (m : MembraneMol A) (xs : List (MembraneMol A)) (C : MembraneSol A),
      StructEquiv (membraneCHAM 𝒮) (memSol (m :: xs) + C) (airlockSol m xs + C) ∧
      StructEquiv (membraneCHAM 𝒮) (memSol [] + C) C) ∧
    -- Law 4 (Heating-Cooling Reversibility & Structural Equivalence)
    ((∀ {S₁ S₂ : MembraneSol A},
        HeatStep (membraneCHAM 𝒮) S₁ S₂ ↔ CoolStep (membraneCHAM 𝒮) S₂ S₁) ∧
      Equivalence (StructEquiv (membraneCHAM 𝒮))) ∧
    -- True Concurrency: Parallel Confluence Diamond for Disjoint Reactions
    (∀ {S₁ S₁' S₂ S₂' C : MembraneSol A},
      ChamStep (membraneCHAM 𝒮) S₁ S₁' → ChamStep (membraneCHAM 𝒮) S₂ S₂' →
      ChamStep (membraneCHAM 𝒮) (S₁ + S₂ + C) (S₁' + S₂ + C) ∧
      ChamStep (membraneCHAM 𝒮) (S₁ + S₂ + C) (S₁ + S₂' + C) ∧
      ChamStep (membraneCHAM 𝒮) (S₁' + S₂ + C) (S₁' + S₂' + C) ∧
      ChamStep (membraneCHAM 𝒮) (S₁ + S₂' + C) (S₁' + S₂' + C)) :=
  ⟨fun R {_ _} h => chamStep_add_right (membraneCHAM 𝒮) h R,
   fun h => membrane_law_cham 𝒮 h,
   fun m xs C => ⟨(airlock_reversible_law 𝒮 m xs C).2.2.1, (cleanup_reversible_law 𝒮 C).2.2⟩,
   ⟨fun {_ _} => heat_cool_symm (membraneCHAM 𝒮), structEquiv_equivalence (membraneCHAM 𝒮)⟩,
   fun h₁ h₂ => chemical_diamond_cham (membraneCHAM 𝒮) h₁ h₂⟩

end PNP.BB92ChemicalSolutionCore
