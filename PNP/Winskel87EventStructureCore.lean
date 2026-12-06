/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Hom.Basic

/-!
# Prime Event Structures, Concurrency, Configurations, and Morphisms (Winskel 1987)

This module formalizes the foundational definitions and structural lemmas of Glynn Winskel's
*Event structures* (*Advances in Petri Nets 1986, Part II: Petri Nets: Applications and
Relationships to Other Models of Concurrency*, LNCS 255, pp. 325–392, 1987,
`doi:10.1007/3-540-17906-2_31`), building on Nielsen–Plotkin–Winskel (1981) and Winskel &
Nielsen (1995, *Models for Concurrency*):

1. **Prime Event Structures (`PES E`):**
   - A triple `(E, ≤, #)` comprising a causal partial order `≤` satisfying **Finite Causes**
     (`↓e := { e' | e' ≤ e }` is finite for every `e : E`), a symmetric irreflexive conflict
     relation `#`, and **Conflict Heredity** (`e # e' ∧ e' ≤ e'' → e # e''`).
   - Core consequences: two-sided conflict heredity (`conflict_hereditary_left`,
     `conflict_hereditary_both`), incompatibility of causality with conflict
     (`not_conflict_of_le`, `not_conflict_of_ge`), and conflict-freeness of every principal
     causal history `↓e` (`causes_conflictFree`).
2. **Concurrency (`co`) and the Event-Relation Partition:**
   - Events `a` and `b` are concurrent (`co 𝔼 a b`) iff `¬(a ≤ b) ∧ ¬(b ≤ a) ∧ ¬(a # b)`.
   - `event_relation_partition` proves that every pair `(a, b)` satisfies exactly one of
     equality, strict causality `a < b`, strict reverse causality `b < a`, conflict `a # b`,
     or concurrency `a co b`.
3. **Configurations (`Config 𝔼`) and Finite Configurations (`FinConfig 𝔼`):**
   - Configurations are downward-closed, conflict-free subsets of `E`, ordered by inclusion
     with least element `∅` (`emptyConfig`).
   - Principal configurations `⌈e⌉ := ↓e` (`principal 𝔼 e`) are finite configurations
     (`principalFin 𝔼 e`) satisfying `⌈a⌉ ≤ ⌈b⌉ ↔ a ≤ b` and `⌈e⌉ ≤ x ↔ e ∈ x`.
   - Event enablement (`Enabled`), single-event execution steps (`Step`), and the
     **True-Concurrency Diamond Theorem (`co_diamond`)**: concurrently enabled events commute
     to the exact same configuration `x ∪ {e₁, e₂}`.
4. **Event-Structure Morphisms (`PESHom`) and Isomorphisms (`PESIso`):**
   - Winskel's partial-function morphisms `f : E₁ → Option E₂` preserving local causal histories
     and reflecting conflict/identification, with identity (`PESHom.id`), Kleisli composition
     (`PESHom.comp`), category laws, and functorial action on configurations (`PESHom.mapConfig`)
     preserving inclusion, bottom, finiteness, and arbitrary compatible unions.
   - Order-and-conflict isomorphisms (`PESIso 𝔼₁ 𝔼₂`) induce order-isomorphisms between
     configuration domains (`PESIso.toConfigOrderIso`).

## Prior Art Credit

Event structures were introduced by Mogens Nielsen, Gordon Plotkin, and Glynn Winskel
(*Petri nets, event structures and domains, Part I*, TCS 13(1):85–108, 1981) and developed
comprehensively by Glynn Winskel (LNCS 255, 1987) and Winskel & Nielsen (*Handbook of Logic
in Computer Science*, Vol. 4, 1995). Prior mechanizations of event structures and related
true-concurrency models include Coq developments (e.g., Castellan–Clairambault–Winskel
concurrent games and event-structure libraries), Isabelle/HOL formalizations of Petri nets and
event structures, and Agda/Lean domain-theory developments. This module provides a clean,
self-contained Lean 4 formalization aligned with Winskel (1987).
-/

namespace PNP.Winskel87EventStructureCore

universe u v w

/-! ## Section 1: Prime Event Structures (`PES`) -/

/-- A **Prime Event Structure (PES)** `𝔼 = (E, ≤, #)` in the sense of Winskel (1987,
LNCS 255, §1.1):
- `le` (`≤`) is a partial order of causal dependency on events `E` satisfying the
  **Principle of Finite Causes** (`finite_causes`: every principal downset `↓e` is finite);
- `conflict` (`#`) is an irreflexive, symmetric binary relation satisfying
  **Conflict Heredity** (`conflict_hereditary`: `a # b ∧ b ≤ c → a # c`). -/
structure PES (E : Type u) where
  -- Causal dependency partial order `a ≤ b` ("`a` is a prerequisite of `b`").
  le : E → E → Prop
  -- Binary conflict relation `a # b` ("`a` and `b` cannot both occur in any run").
  conflict : E → E → Prop
  -- Reflexivity of causal dependency.
  le_refl : ∀ e : E, le e e
  -- Transitivity of causal dependency.
  le_trans : ∀ {a b c : E}, le a b → le b c → le a c
  -- Antisymmetry of causal dependency.
  le_antisymm : ∀ {a b : E}, le a b → le b a → a = b
  -- Principle of finite causes: every event has only finitely many causal prerequisites.
  finite_causes : ∀ e : E, { e' : E | le e' e }.Finite
  -- Irreflexivity of conflict: no event conflicts with itself.
  conflict_irrefl : ∀ e : E, ¬ conflict e e
  -- Symmetry of conflict.
  conflict_symm : ∀ {a b : E}, conflict a b → conflict b a
  -- Principle of conflict heredity: conflict propagates upward along causality.
  conflict_hereditary : ∀ {a b c : E}, conflict a b → le b c → conflict a c

namespace PES

variable {E : Type u} (𝔼 : PES E)

/-- The causal prerequisite set (principal downset) `↓e := { e' | e' ≤ e }` of an event `e`. -/
def causes (e : E) : Set E :=
  { e' : E | 𝔼.le e' e }

/-- Strict causal dependency `a < b`, i.e., `a ≤ b` with `a ≠ b`. -/
def strictCause (a b : E) : Prop :=
  𝔼.le a b ∧ a ≠ b

/-- Pairwise consistency of events: `a` and `b` are not in conflict. -/
def consistent (a b : E) : Prop :=
  ¬ 𝔼.conflict a b

/-- **Concurrency (`a co b`):** `a` and `b` are causally incomparable and conflict-free. -/
def co (a b : E) : Prop :=
  ¬ 𝔼.le a b ∧ ¬ 𝔼.le b a ∧ ¬ 𝔼.conflict a b

/-- Left-hand conflict heredity: if `a # b` and `a ≤ c`, then `c # b`. -/
theorem conflict_hereditary_left {a b c : E} (h : 𝔼.conflict a b) (hle : 𝔼.le a c) :
    𝔼.conflict c b :=
  𝔼.conflict_symm (𝔼.conflict_hereditary (𝔼.conflict_symm h) hle)

/-- Two-sided conflict heredity: if `a # b`, `a ≤ a'`, and `b ≤ b'`, then `a' # b'`. -/
theorem conflict_hereditary_both {a b a' b' : E}
    (h : 𝔼.conflict a b) (ha : 𝔼.le a a') (hb : 𝔼.le b b') :
    𝔼.conflict a' b' :=
  𝔼.conflict_hereditary (𝔼.conflict_hereditary_left h ha) hb

/-- Causally related events cannot conflict: `a ≤ b → ¬(a # b)`. -/
theorem not_conflict_of_le {a b : E} (hle : 𝔼.le a b) : ¬ 𝔼.conflict a b := by
  intro hconf
  exact 𝔼.conflict_irrefl b (𝔼.conflict_hereditary_left hconf hle)

/-- Symmetric form: `b ≤ a → ¬(a # b)`. -/
theorem not_conflict_of_ge {a b : E} (hle : 𝔼.le b a) : ¬ 𝔼.conflict a b :=
  fun h => 𝔼.not_conflict_of_le hle (𝔼.conflict_symm h)

/-- Membership in `causes 𝔼 e` is equivalent to `e' ≤ e`. -/
@[simp]
theorem mem_causes_iff {e e' : E} : e' ∈ 𝔼.causes e ↔ 𝔼.le e' e :=
  Iff.rfl

/-- Every event belongs to its own causal history: `e ∈ ↓e`. -/
theorem mem_causes_self (e : E) : e ∈ 𝔼.causes e :=
  𝔼.le_refl e

/-- Every principal causal history `↓e` is finite. -/
theorem causes_finite (e : E) : (𝔼.causes e).Finite :=
  𝔼.finite_causes e

/-- Principal causal histories are downward-closed. -/
theorem causes_downClosed (e : E) {a b : E} (hb : b ∈ 𝔼.causes e) (hab : 𝔼.le a b) :
    a ∈ 𝔼.causes e :=
  𝔼.le_trans hab hb

/-- Principal causal histories are conflict-free (direct consequence of conflict heredity). -/
theorem causes_conflictFree (e : E) {a b : E} (ha : a ∈ 𝔼.causes e) (hb : b ∈ 𝔼.causes e) :
    ¬ 𝔼.conflict a b := by
  intro hconf
  exact 𝔼.conflict_irrefl e (𝔼.conflict_hereditary_both hconf ha hb)

/-- Inclusion of principal downsets characterizes the causal partial order:
`↓a ⊆ ↓b ↔ a ≤ b`. -/
theorem causes_subset_iff {a b : E} : 𝔼.causes a ⊆ 𝔼.causes b ↔ 𝔼.le a b := by
  constructor
  · intro hsub
    exact hsub (𝔼.mem_causes_self a)
  · intro hab e' he'
    exact 𝔼.le_trans he' hab

/-- The principal downset map `e ↦ ↓e` is injective. -/
theorem causes_injective : Function.Injective 𝔼.causes := by
  intro a b heq
  apply 𝔼.le_antisymm
  · exact (𝔼.causes_subset_iff).mp (by rw [heq])
  · exact (𝔼.causes_subset_iff).mp (by rw [heq])

/-- Concurrency is irreflexive. -/
theorem co_irrefl (e : E) : ¬ 𝔼.co e e :=
  fun h => h.1 (𝔼.le_refl e)

/-- Concurrency is symmetric. -/
theorem co_symm {a b : E} (h : 𝔼.co a b) : 𝔼.co b a :=
  ⟨h.2.1, h.1, fun hc => h.2.2 (𝔼.conflict_symm hc)⟩

/-- Concurrent events are distinct. -/
theorem co_ne {a b : E} (h : 𝔼.co a b) : a ≠ b := by
  intro heq
  subst heq
  exact 𝔼.co_irrefl a h

/-- Strict causality is irreflexive. -/
theorem strictCause_irrefl (e : E) : ¬ 𝔼.strictCause e e :=
  fun h => h.2 rfl

/-- Strict causality is transitive. -/
theorem strictCause_trans {a b c : E} (hab : 𝔼.strictCause a b) (hbc : 𝔼.strictCause b c) :
    𝔼.strictCause a c := by
  refine ⟨𝔼.le_trans hab.1 hbc.1, ?_⟩
  intro heq
  subst heq
  exact hab.2 (𝔼.le_antisymm hab.1 hbc.1)

/-- **Fundamental Event-Relation Partition:** For any two events `a, b : E` in a prime event
structure, the five relations `a = b`, `a < b`, `b < a`, `a # b`, and `a co b` are exhaustive
and pairwise mutually exclusive. -/
theorem event_relation_partition (a b : E) :
    (a = b ∨ 𝔼.strictCause a b ∨ 𝔼.strictCause b a ∨ 𝔼.conflict a b ∨ 𝔼.co a b) ∧
    (a = b → ¬ 𝔼.strictCause a b ∧ ¬ 𝔼.strictCause b a ∧ ¬ 𝔼.conflict a b ∧ ¬ 𝔼.co a b) ∧
    (𝔼.strictCause a b → ¬ 𝔼.strictCause b a ∧ ¬ 𝔼.conflict a b ∧ ¬ 𝔼.co a b) ∧
    (𝔼.strictCause b a → ¬ 𝔼.conflict a b ∧ ¬ 𝔼.co a b) ∧
    (𝔼.conflict a b → ¬ 𝔼.co a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases heq : a = b
    · exact Or.inl heq
    · by_cases hab : 𝔼.le a b
      · exact Or.inr (Or.inl ⟨hab, heq⟩)
      · by_cases hba : 𝔼.le b a
        · exact Or.inr (Or.inr (Or.inl ⟨hba, Ne.symm heq⟩))
        · by_cases hconf : 𝔼.conflict a b
          · exact Or.inr (Or.inr (Or.inr (Or.inl hconf)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hab, hba, hconf⟩)))
  · intro heq
    subst heq
    exact ⟨𝔼.strictCause_irrefl a, 𝔼.strictCause_irrefl a, 𝔼.conflict_irrefl a, 𝔼.co_irrefl a⟩
  · intro hab
    refine ⟨fun hba => hab.2 (𝔼.le_antisymm hab.1 hba.1),
            𝔼.not_conflict_of_le hab.1,
            fun hco => hco.1 hab.1⟩
  · intro hba
    exact ⟨𝔼.not_conflict_of_ge hba.1, fun hco => hco.2.1 hba.1⟩
  · intro hconf hco
    exact hco.2.2 hconf

end PES

/-! ## Section 2: Configurations (`Config 𝔼`) and Finite Configurations (`FinConfig 𝔼`) -/

section Configurations

variable {E : Type u}

/-- A subset `x ⊆ E` is **downward-closed** (left-closed) in `𝔼` if whenever an event `e`
occurs in `x`, all of its causal prerequisites `e' ≤ e` also occur in `x`. -/
def IsDownClosed (𝔼 : PES E) (x : Set E) : Prop :=
  ∀ ⦃e e' : E⦄, e ∈ x → 𝔼.le e' e → e' ∈ x

/-- A subset `x ⊆ E` is **conflict-free** (consistent) in `𝔼` if no two events in `x` are
in conflict. -/
def IsConflictFree (𝔼 : PES E) (x : Set E) : Prop :=
  ∀ ⦃e₁ e₂ : E⦄, e₁ ∈ x → e₂ ∈ x → ¬ 𝔼.conflict e₁ e₂

/-- A **Configuration** of a prime event structure `𝔼` (Winskel 1987, Definition 1.1.2):
a downward-closed, conflict-free set of events representing a possible state of a run. -/
structure Config (𝔼 : PES E) where
  -- The underlying set of occurred events.
  carrier : Set E
  -- Causal downward-closure of the configuration.
  downClosed : IsDownClosed 𝔼 carrier
  -- Pairwise conflict-freeness of events in the configuration.
  conflictFree : IsConflictFree 𝔼 carrier

namespace Config

variable {𝔼 : PES E}

instance : Membership E (Config 𝔼) where
  mem x e := e ∈ x.carrier

/-- Membership in a configuration `x` unfolds to membership in `x.carrier`. -/
@[simp]
theorem mem_mk {s : Set E} {hd : IsDownClosed 𝔼 s} {hc : IsConflictFree 𝔼 s} {e : E} :
    e ∈ (⟨s, hd, hc⟩ : Config 𝔼) ↔ e ∈ s :=
  Iff.rfl

/-- Membership in `x` is definitionally membership in `x.carrier`. -/
@[simp]
theorem mem_carrier_iff {x : Config 𝔼} {e : E} : e ∈ x.carrier ↔ e ∈ x :=
  Iff.rfl

/-- Extensionality for configurations: two configurations with the same event set are equal. -/
@[ext]
theorem ext {x y : Config 𝔼} (h : ∀ e, e ∈ x ↔ e ∈ y) : x = y := by
  cases x; cases y
  congr 1
  exact Set.ext h

/-- Equality of configurations reduces to equality of carrier sets. -/
theorem carrier_inj {x y : Config 𝔼} (h : x.carrier = y.carrier) : x = y :=
  ext fun e => by rw [← mem_carrier_iff, ← mem_carrier_iff, h]

instance : PartialOrder (Config 𝔼) where
  le x y := x.carrier ⊆ y.carrier
  le_refl x := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := Set.Subset.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := carrier_inj (Set.Subset.antisymm h₁ h₂)

/-- Ordering on `Config 𝔼` is event-set inclusion. -/
@[simp]
theorem le_iff {x y : Config 𝔼} : x ≤ y ↔ x.carrier ⊆ y.carrier :=
  Iff.rfl

/-- Pointwise characterization of configuration inclusion. -/
theorem le_iff_forall {x y : Config 𝔼} : x ≤ y ↔ ∀ e, e ∈ x → e ∈ y :=
  Iff.rfl

/-- The empty configuration `∅`, representing the initial state before any event has occurred. -/
def empty (𝔼 : PES E) : Config 𝔼 where
  carrier := ∅
  downClosed := fun _ _ h _ => False.elim h
  conflictFree := fun _ _ h _ => False.elim h

instance : OrderBot (Config 𝔼) where
  bot := empty 𝔼
  bot_le x := Set.empty_subset x.carrier

/-- The bottom configuration has empty carrier. -/
@[simp]
theorem bot_carrier : (⊥ : Config 𝔼).carrier = ∅ :=
  rfl

/-- No event belongs to the bottom configuration `⊥`. -/
@[simp]
theorem not_mem_bot (e : E) : e ∉ (⊥ : Config 𝔼) :=
  Set.notMem_empty e

/-- The **principal configuration** `⌈e⌉ := ↓e` generated by an event `e`
(Winskel 1987, Proposition 1.1.3). Its validity relies directly on conflict heredity. -/
def principal (𝔼 : PES E) (e : E) : Config 𝔼 where
  carrier := 𝔼.causes e
  downClosed := fun _ _ hb hab => 𝔼.causes_downClosed e hb hab
  conflictFree := fun _ _ ha hb => 𝔼.causes_conflictFree e ha hb

/-- Membership in `⌈e⌉` is equivalent to `e' ≤ e`. -/
@[simp]
theorem mem_principal_iff (𝔼 : PES E) {e e' : E} : e' ∈ principal 𝔼 e ↔ 𝔼.le e' e :=
  Iff.rfl

/-- Every event belongs to its own principal configuration: `e ∈ ⌈e⌉`. -/
theorem mem_principal_self (𝔼 : PES E) (e : E) : e ∈ principal 𝔼 e :=
  𝔼.le_refl e

/-- Every principal configuration is finite (by the Principle of Finite Causes). -/
theorem principal_finite (𝔼 : PES E) (e : E) : (principal 𝔼 e).carrier.Finite :=
  𝔼.finite_causes e

/-- `⌈e⌉` is the least configuration containing `e`: `⌈e⌉ ≤ x ↔ e ∈ x`. -/
theorem principal_le_iff {𝔼 : PES E} {e : E} {x : Config 𝔼} :
    principal 𝔼 e ≤ x ↔ e ∈ x := by
  constructor
  · intro hle
    exact hle (mem_principal_self 𝔼 e)
  · intro he e' he'
    exact x.downClosed he he'

/-- Order-embedding of events into configurations: `⌈a⌉ ≤ ⌈b⌉ ↔ a ≤ b`. -/
theorem principal_le_principal_iff (𝔼 : PES E) {a b : E} :
    principal 𝔼 a ≤ principal 𝔼 b ↔ 𝔼.le a b := by
  rw [principal_le_iff, mem_principal_iff]

/-- Injectivity of `e ↦ ⌈e⌉`. -/
theorem principal_injective (𝔼 : PES E) : Function.Injective (principal 𝔼) := by
  intro a b heq
  apply 𝔼.le_antisymm
  · exact (principal_le_principal_iff 𝔼).mp (le_of_eq heq)
  · exact (principal_le_principal_iff 𝔼).mp (le_of_eq heq.symm)

/-- Binary intersection of configurations is always a configuration. -/
def inter (x y : Config 𝔼) : Config 𝔼 where
  carrier := x.carrier ∩ y.carrier
  downClosed := fun _ _ ⟨hx, hy⟩ hle => ⟨x.downClosed hx hle, y.downClosed hy hle⟩
  conflictFree := fun _ _ ⟨hx₁, _⟩ ⟨hx₂, _⟩ => x.conflictFree hx₁ hx₂

/-- Membership in the binary intersection configuration `x.inter y`. -/
@[simp]
theorem mem_inter_iff {x y : Config 𝔼} {e : E} : e ∈ x.inter y ↔ e ∈ x ∧ e ∈ y :=
  Iff.rfl

/-- Intersection of any nonempty family of configurations is a configuration. -/
def sInter (X : Set (Config 𝔼)) (hX : X.Nonempty) : Config 𝔼 where
  carrier := ⋂ x ∈ X, x.carrier
  downClosed := by
    intro e e' he hle
    rw [Set.mem_iInter₂] at he ⊢
    intro x hx
    exact x.downClosed (he x hx) hle
  conflictFree := by
    intro e₁ e₂ h₁ h₂
    rcases hX with ⟨x, hx⟩
    rw [Set.mem_iInter₂] at h₁ h₂
    exact x.conflictFree (h₁ x hx) (h₂ x hx)

/-- Union of two configurations whose union is conflict-free is a configuration. -/
def unionOfConflictFree (x y : Config 𝔼)
    (hcf : ∀ ⦃e₁ e₂ : E⦄, e₁ ∈ x → e₂ ∈ y → ¬ 𝔼.conflict e₁ e₂) : Config 𝔼 where
  carrier := x.carrier ∪ y.carrier
  downClosed := by
    intro e e' he hle
    rcases he with hx | hy
    · exact Or.inl (x.downClosed hx hle)
    · exact Or.inr (y.downClosed hy hle)
  conflictFree := by
    intro e₁ e₂ h₁ h₂
    rcases h₁ with hx₁ | hy₁ <;> rcases h₂ with hx₂ | hy₂
    · exact x.conflictFree hx₁ hx₂
    · exact hcf hx₁ hy₂
    · exact fun hc => hcf hx₂ hy₁ (𝔼.conflict_symm hc)
    · exact y.conflictFree hy₁ hy₂

/-- Membership in `unionOfConflictFree`. -/
@[simp]
theorem mem_unionOfConflictFree_iff {x y : Config 𝔼}
    {hcf : ∀ ⦃e₁ e₂ : E⦄, e₁ ∈ x → e₂ ∈ y → ¬ 𝔼.conflict e₁ e₂} {e : E} :
    e ∈ unionOfConflictFree x y hcf ↔ e ∈ x ∨ e ∈ y :=
  Iff.rfl

end Config

/-- A **Finite Configuration** of a prime event structure `𝔼`: a configuration whose
underlying event set is finite. -/
structure FinConfig (𝔼 : PES E) extends Config 𝔼 where
  -- Finiteness of the set of occurred events.
  finite : carrier.Finite

namespace FinConfig

variable {𝔼 : PES E}

/-- Extensionality for finite configurations via their underlying configurations. -/
@[ext]
theorem ext {x y : FinConfig 𝔼} (h : x.toConfig = y.toConfig) : x = y := by
  cases x; cases y
  congr

instance : PartialOrder (FinConfig 𝔼) where
  le x y := x.toConfig ≤ y.toConfig
  le_refl x := le_refl x.toConfig
  le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)

/-- The empty finite configuration. -/
def empty (𝔼 : PES E) : FinConfig 𝔼 where
  toConfig := Config.empty 𝔼
  finite := Set.finite_empty

instance : OrderBot (FinConfig 𝔼) where
  bot := empty 𝔼
  bot_le x := Set.empty_subset x.carrier

/-- Every principal configuration `⌈e⌉` is a finite configuration. -/
def principal (𝔼 : PES E) (e : E) : FinConfig 𝔼 where
  toConfig := Config.principal 𝔼 e
  finite := 𝔼.finite_causes e

/-- The underlying `Config` of `FinConfig.principal 𝔼 e` is `Config.principal 𝔼 e`. -/
@[simp]
theorem principal_toConfig (𝔼 : PES E) (e : E) :
    (principal 𝔼 e).toConfig = Config.principal 𝔼 e :=
  rfl

/-- `FinConfig.principal` order-embeds `(E, ≤)` into `FinConfig 𝔼`. -/
theorem principal_le_principal_iff (𝔼 : PES E) {a b : E} :
    principal 𝔼 a ≤ principal 𝔼 b ↔ 𝔼.le a b :=
  Config.principal_le_principal_iff 𝔼

/-- Every finite configuration is a finite union of principal configurations `⌈e⌉`. -/
theorem carrier_eq_biUnion_principal (x : FinConfig 𝔼) :
    x.carrier = ⋃ e ∈ x.carrier, (Config.principal 𝔼 e).carrier := by
  ext e
  simp only [Set.mem_iUnion, Config.mem_carrier_iff, Config.mem_principal_iff]
  constructor
  · intro he
    exact ⟨e, he, 𝔼.le_refl e⟩
  · rintro ⟨e', he', hle⟩
    exact x.downClosed he' hle

end FinConfig

/-! ## Section 3: Event Enablement, Transitions, and the Concurrency Diamond -/

/-- Event `e` is **enabled** at configuration `x` (`Enabled 𝔼 x e`) iff:
1. `e` has not yet occurred in `x`,
2. all strict causal prerequisites of `e` have already occurred in `x`, and
3. `e` does not conflict with any event in `x`. -/
def Enabled (𝔼 : PES E) (x : Config 𝔼) (e : E) : Prop :=
  e ∉ x ∧
  (∀ e' : E, 𝔼.strictCause e' e → e' ∈ x) ∧
  (∀ e' : E, e' ∈ x → ¬ 𝔼.conflict e e')

/-- Single-event execution transition `x —e→ y` (`Step 𝔼 x e y`): `e ∉ x` and
`y = x ∪ {e}`. -/
def Step (𝔼 : PES E) (x : Config 𝔼) (e : E) (y : Config 𝔼) : Prop :=
  e ∉ x ∧ y.carrier = insert e x.carrier

/-- Inserting an enabled event `e` into a configuration `x` produces a valid configuration
`x ∪ {e}`. -/
def Config.insertEnabled {𝔼 : PES E} (x : Config 𝔼) (e : E) (hen : Enabled 𝔼 x e) :
    Config 𝔼 where
  carrier := insert e x.carrier
  downClosed := by
    intro a b ha hba
    rcases ha with rfl | hax
    · by_cases hbe : b = a
      · exact Or.inl hbe
      · exact Or.inr (hen.2.1 b ⟨hba, hbe⟩)
    · exact Or.inr (x.downClosed hax hba)
  conflictFree := by
    intro a b ha hb
    rcases ha with rfl | hax <;> rcases hb with rfl | hbx
    · exact 𝔼.conflict_irrefl _
    · exact hen.2.2 b hbx
    · exact fun hc => hen.2.2 a hax (𝔼.conflict_symm hc)
    · exact x.conflictFree hax hbx

/-- Any single-event transition `x —e→ y` implies that `e` was enabled at `x`. -/
theorem step_implies_enabled {𝔼 : PES E} {x y : Config 𝔼} {e : E} (h : Step 𝔼 x e y) :
    Enabled 𝔼 x e := by
  refine ⟨h.1, ?_, ?_⟩
  · intro e' hlt
    have he_in_y : e ∈ y := by
      rw [← Config.mem_carrier_iff, h.2]
      exact Set.mem_insert e x.carrier
    have he'_in_y : e' ∈ y := y.downClosed he_in_y hlt.1
    rw [← Config.mem_carrier_iff, h.2] at he'_in_y
    rcases he'_in_y with rfl | hx
    · exact False.elim (hlt.2 rfl)
    · exact hx
  · intro e' he'
    have he_in_y : e ∈ y := by
      rw [← Config.mem_carrier_iff, h.2]
      exact Set.mem_insert e x.carrier
    have he'_in_y : e' ∈ y := by
      rw [← Config.mem_carrier_iff, h.2]
      exact Set.mem_insert_of_mem e he'
    exact y.conflictFree he_in_y he'_in_y

/-- An event `e` is enabled at `x` iff there exists a (unique) successor configuration `y`
with `Step 𝔼 x e y`. -/
theorem enabled_iff_exists_unique_step {𝔼 : PES E} {x : Config 𝔼} {e : E} :
    Enabled 𝔼 x e ↔ ∃! y : Config 𝔼, Step 𝔼 x e y := by
  constructor
  · intro hen
    refine ⟨Config.insertEnabled x e hen, ⟨hen.1, rfl⟩, ?_⟩
    intro y hy
    exact Config.carrier_inj hy.2
  · rintro ⟨y, hy, _⟩
    exact step_implies_enabled hy

/-- **True-Concurrency Diamond Theorem (`co_diamond`):** If two concurrent events `e₁ co e₂`
are both enabled at a configuration `x`, then executing `e₁` leaves `e₂` enabled, executing
`e₂` leaves `e₁` enabled, and both two-step executions reach the exact same configuration
`z = x ∪ {e₁, e₂}`. -/
theorem co_diamond {𝔼 : PES E} {x : Config 𝔼} {e₁ e₂ : E}
    (hco : 𝔼.co e₁ e₂) (h₁ : Enabled 𝔼 x e₁) (h₂ : Enabled 𝔼 x e₂) :
    ∃ (y₁ y₂ z : Config 𝔼),
      Step 𝔼 x e₁ y₁ ∧ Step 𝔼 y₁ e₂ z ∧
      Step 𝔼 x e₂ y₂ ∧ Step 𝔼 y₂ e₁ z ∧
      z.carrier = insert e₁ (insert e₂ x.carrier) := by
  have hne : e₁ ≠ e₂ := 𝔼.co_ne hco
  let y₁ := Config.insertEnabled x e₁ h₁
  let y₂ := Config.insertEnabled x e₂ h₂
  have hen₂_at_y₁ : Enabled 𝔼 y₁ e₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      rcases hmem with heq | hx
      · exact hne heq.symm
      · exact h₂.1 hx
    · intro e' hlt
      exact Or.inr (h₂.2.1 e' hlt)
    · intro e' he'
      rcases he' with rfl | hx
      · exact fun hc => hco.2.2 (𝔼.conflict_symm hc)
      · exact h₂.2.2 e' hx
  have hen₁_at_y₂ : Enabled 𝔼 y₂ e₁ := by
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      rcases hmem with heq | hx
      · exact hne heq
      · exact h₁.1 hx
    · intro e' hlt
      exact Or.inr (h₁.2.1 e' hlt)
    · intro e' he'
      rcases he' with rfl | hx
      · exact hco.2.2
      · exact h₁.2.2 e' hx
  let z := Config.insertEnabled y₂ e₁ hen₁_at_y₂
  have hz_eq : z.carrier = insert e₂ y₁.carrier := by
    change insert e₁ (insert e₂ x.carrier) = insert e₂ (insert e₁ x.carrier)
    exact Set.insert_comm e₁ e₂ x.carrier
  exact ⟨y₁, y₂, z,
    ⟨h₁.1, rfl⟩,
    ⟨hen₂_at_y₁.1, hz_eq⟩,
    ⟨h₂.1, rfl⟩,
    ⟨hen₁_at_y₂.1, rfl⟩,
    rfl⟩

end Configurations

/-! ## Section 4: Event-Structure Morphisms (`PESHom`) and Isomorphisms (`PESIso`) -/

section Morphisms

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}

/-- A **Prime Event-Structure Morphism** `f : 𝔼₁ → 𝔼₂` (Winskel 1987, Definition 1.1.7):
a partial function `toFun : E₁ → Option E₂` satisfying:
1. `causes_cover`: whenever `f(e₁) = some e₂`, every causal prerequisite `e₂' ≤₂ e₂` is the
   image of some causal prerequisite `e₁' ≤₁ e₁` (`⌈f(e₁)⌉ ⊆ f(⌈e₁⌉)`), and
2. `reflect_conflict_or_eq`: distinct consistent events cannot be mapped to conflicting events
   or to the same event (`f(a) #₂ f(b) ∨ (f(a) = f(b) ∧ a ≠ b) → a #₁ b`). -/
structure PESHom (𝔼₁ : PES E₁) (𝔼₂ : PES E₂) where
  -- Underlying partial function from `E₁` to `E₂`.
  toFun : E₁ → Option E₂
  -- Local causal coverage: every cause of `f(e₁)` comes from a cause of `e₁`.
  causes_cover : ∀ {e₁ : E₁} {e₂ e₂' : E₂},
    toFun e₁ = some e₂ → 𝔼₂.le e₂' e₂ → ∃ e₁' : E₁, 𝔼₁.le e₁' e₁ ∧ toFun e₁' = some e₂'
  -- Reflection of conflict and identification on defined events.
  reflect_conflict_or_eq : ∀ {a b : E₁} {a' b' : E₂},
    toFun a = some a' → toFun b = some b' →
    (𝔼₂.conflict a' b' ∨ (a' = b' ∧ a ≠ b)) → 𝔼₁.conflict a b

namespace PESHom

/-- Extensionality for event-structure morphisms. -/
@[ext]
theorem ext {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} {f g : PESHom 𝔼₁ 𝔼₂}
    (h : ∀ e, f.toFun e = g.toFun e) : f = g := by
  cases f; cases g
  congr 1
  exact funext h

/-- The identity morphism on a prime event structure `𝔼`. -/
def id (𝔼 : PES E₁) : PESHom 𝔼 𝔼 where
  toFun := some
  causes_cover := by
    intro e₁ e₂ e₂' h hle
    cases h
    exact ⟨e₂', hle, rfl⟩
  reflect_conflict_or_eq := by
    intro a b a' b' ha hb h
    cases ha; cases hb
    rcases h with hconf | ⟨rfl, hne⟩
    · exact hconf
    · exact False.elim (hne rfl)

/-- Kleisli composition `g ∘ f` of event-structure morphisms. -/
def comp {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} {𝔼₃ : PES E₃}
    (g : PESHom 𝔼₂ 𝔼₃) (f : PESHom 𝔼₁ 𝔼₂) : PESHom 𝔼₁ 𝔼₃ where
  toFun e₁ := (f.toFun e₁).bind g.toFun
  causes_cover := by
    intro e₁ e₃ e₃' h hle
    cases hf : f.toFun e₁ with
    | none => simp [hf] at h
    | some e₂ =>
      simp only [hf, Option.bind_some] at h
      rcases g.causes_cover h hle with ⟨e₂', hle₂, hg₂⟩
      rcases f.causes_cover hf hle₂ with ⟨e₁', hle₁, hf₁⟩
      exact ⟨e₁', hle₁, by simp [hf₁, hg₂]⟩
  reflect_conflict_or_eq := by
    intro a b c c' ha hb h
    cases hfa : f.toFun a with
    | none => simp [hfa] at ha
    | some a₂ =>
      cases hfb : f.toFun b with
      | none => simp [hfb] at hb
      | some b₂ =>
        simp only [hfa, Option.bind_some] at ha
        simp only [hfb, Option.bind_some] at hb
        rcases h with hconf₃ | ⟨heq₃, hne₁⟩
        · exact f.reflect_conflict_or_eq hfa hfb
            (Or.inl (g.reflect_conflict_or_eq ha hb (Or.inl hconf₃)))
        · by_cases hab₂ : a₂ = b₂
          · exact f.reflect_conflict_or_eq hfa hfb (Or.inr ⟨hab₂, hne₁⟩)
          · exact f.reflect_conflict_or_eq hfa hfb
              (Or.inl (g.reflect_conflict_or_eq ha hb (Or.inr ⟨heq₃, hab₂⟩)))

/-- Right identity law: `f ∘ id = f`. -/
@[simp]
theorem comp_id {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂) :
    f.comp (PESHom.id 𝔼₁) = f := by
  ext e
  rfl

/-- Left identity law: `id ∘ f = f`. -/
@[simp]
theorem id_comp {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂) :
    (PESHom.id 𝔼₂).comp f = f := by
  ext e
  cases h : f.toFun e <;> simp [comp, id, h]

/-- Associativity of event-structure morphism composition. -/
theorem comp_assoc {E₄ : Type*} {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} {𝔼₃ : PES E₃} {𝔼₄ : PES E₄}
    (h : PESHom 𝔼₃ 𝔼₄) (g : PESHom 𝔼₂ 𝔼₃) (f : PESHom 𝔼₁ 𝔼₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext e
  cases hf : f.toFun e <;> simp [comp, hf]

/-- Forward image of a configuration `x ∈ Config 𝔼₁` under a morphism `f : PESHom 𝔼₁ 𝔼₂`:
`f(x) = { e₂ | ∃ e₁ ∈ x, f(e₁) = some e₂ }`. -/
def mapConfig {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂) (x : Config 𝔼₁) :
    Config 𝔼₂ where
  carrier := { e₂ : E₂ | ∃ e₁ : E₁, e₁ ∈ x ∧ f.toFun e₁ = some e₂ }
  downClosed := by
    rintro e₂ e₂' ⟨e₁, he₁, hf⟩ hle
    rcases f.causes_cover hf hle with ⟨e₁', hle₁, hf'⟩
    exact ⟨e₁', x.downClosed he₁ hle₁, hf'⟩
  conflictFree := by
    rintro a₂ b₂ ⟨a₁, ha₁, hfa⟩ ⟨b₁, hb₁, hfb⟩ hconf
    exact x.conflictFree ha₁ hb₁ (f.reflect_conflict_or_eq hfa hfb (Or.inl hconf))

/-- Membership in `f.mapConfig x`. -/
@[simp]
theorem mem_mapConfig_iff {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂)
    {x : Config 𝔼₁} {e₂ : E₂} :
    e₂ ∈ f.mapConfig x ↔ ∃ e₁ : E₁, e₁ ∈ x ∧ f.toFun e₁ = some e₂ :=
  Iff.rfl

/-- Local injectivity: a morphism is injective on the defined events of any configuration `x`. -/
theorem inj_on_config {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂)
    {x : Config 𝔼₁} {a b : E₁} {c : E₂}
    (ha : a ∈ x) (hb : b ∈ x) (hfa : f.toFun a = some c) (hfb : f.toFun b = some c) :
    a = b := by
  by_contra hne
  exact x.conflictFree ha hb (f.reflect_conflict_or_eq hfa hfb (Or.inr ⟨rfl, hne⟩))

/-- `mapConfig` is monotone with respect to configuration inclusion. -/
theorem mapConfig_mono {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂) :
    Monotone f.mapConfig := by
  intro x y hxy e₂ ⟨e₁, he₁, hf⟩
  exact ⟨e₁, hxy he₁, hf⟩

/-- `mapConfig` preserves the empty configuration `⊥`. -/
@[simp]
theorem mapConfig_bot {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂) :
    f.mapConfig ⊥ = ⊥ := by
  ext e₂
  simp

/-- Functoriality (identity): `(PESHom.id 𝔼).mapConfig x = x`. -/
@[simp]
theorem mapConfig_id {𝔼 : PES E₁} (x : Config 𝔼) :
    (PESHom.id 𝔼).mapConfig x = x := by
  ext e
  simp [id]

/-- Functoriality (composition): `(g.comp f).mapConfig x = g.mapConfig (f.mapConfig x)`. -/
theorem mapConfig_comp {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} {𝔼₃ : PES E₃}
    (g : PESHom 𝔼₂ 𝔼₃) (f : PESHom 𝔼₁ 𝔼₂) (x : Config 𝔼₁) :
    (g.comp f).mapConfig x = g.mapConfig (f.mapConfig x) := by
  ext e₃
  simp only [mem_mapConfig_iff, comp]
  constructor
  · rintro ⟨e₁, he₁, h⟩
    cases hf : f.toFun e₁ with
    | none => simp [hf] at h
    | some e₂ =>
      simp only [hf, Option.bind_some] at h
      exact ⟨e₂, ⟨e₁, he₁, hf⟩, h⟩
  · rintro ⟨e₂, ⟨e₁, he₁, hf⟩, hg⟩
    exact ⟨e₁, he₁, by simp [hf, hg]⟩

/-- `mapConfig` preserves finiteness of configurations. -/
theorem mapConfig_finite {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂)
    {x : Config 𝔼₁} (hfin : x.carrier.Finite) :
    (f.mapConfig x).carrier.Finite := by
  have heq : (f.mapConfig x).carrier = Option.some ⁻¹' (f.toFun '' x.carrier) := by
    ext e₂
    rfl
  rw [heq]
  exact (hfin.image f.toFun).preimage (Option.some_injective E₂).injOn

end PESHom

/-- An **Isomorphism of Prime Event Structures** (`PESIso 𝔼₁ 𝔼₂`): a bijection `toEquiv : E₁ ≃ E₂`
preserving and reflecting both causal dependency `≤` and conflict `#`. -/
structure PESIso (𝔼₁ : PES E₁) (𝔼₂ : PES E₂) where
  -- Underlying bijection between event sets.
  toEquiv : E₁ ≃ E₂
  -- Order-isomorphism condition for causality.
  map_le_iff : ∀ a b : E₁, 𝔼₂.le (toEquiv a) (toEquiv b) ↔ 𝔼₁.le a b
  -- Conflict-isomorphism condition.
  map_conflict_iff : ∀ a b : E₁, 𝔼₂.conflict (toEquiv a) (toEquiv b) ↔ 𝔼₁.conflict a b

namespace PESIso

/-- Reflexivity of event-structure isomorphism. -/
def refl (𝔼 : PES E₁) : PESIso 𝔼 𝔼 where
  toEquiv := Equiv.refl E₁
  map_le_iff _ _ := Iff.rfl
  map_conflict_iff _ _ := Iff.rfl

/-- Symmetry (inverse) of an event-structure isomorphism. -/
def symm {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (e : PESIso 𝔼₁ 𝔼₂) : PESIso 𝔼₂ 𝔼₁ where
  toEquiv := e.toEquiv.symm
  map_le_iff a b := by
    have h := e.map_le_iff (e.toEquiv.symm a) (e.toEquiv.symm b)
    simpa using h.symm
  map_conflict_iff a b := by
    have h := e.map_conflict_iff (e.toEquiv.symm a) (e.toEquiv.symm b)
    simpa using h.symm

/-- Transitivity (composition) of event-structure isomorphisms. -/
def trans {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} {𝔼₃ : PES E₃}
    (e₁ : PESIso 𝔼₁ 𝔼₂) (e₂ : PESIso 𝔼₂ 𝔼₃) : PESIso 𝔼₁ 𝔼₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_le_iff a b := (e₂.map_le_iff _ _).trans (e₁.map_le_iff a b)
  map_conflict_iff a b := (e₂.map_conflict_iff _ _).trans (e₁.map_conflict_iff a b)

/-- Every event-structure isomorphism preserves and reflects concurrency `co`. -/
theorem map_co_iff {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (e : PESIso 𝔼₁ 𝔼₂) (a b : E₁) :
    𝔼₂.co (e.toEquiv a) (e.toEquiv b) ↔ 𝔼₁.co a b := by
  simp only [PES.co, e.map_le_iff, e.map_conflict_iff]

/-- Every `PESIso` induces a total `PESHom`. -/
def toPESHom {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (e : PESIso 𝔼₁ 𝔼₂) : PESHom 𝔼₁ 𝔼₂ where
  toFun a := some (e.toEquiv a)
  causes_cover := by
    intro e₁ e₂ e₂' h hle
    cases h
    refine ⟨e.toEquiv.symm e₂', ?_, by simp⟩
    exact (e.map_le_iff _ _).mp (by simpa using hle)
  reflect_conflict_or_eq := by
    intro a b a' b' ha hb h
    cases ha; cases hb
    rcases h with hconf | ⟨heq, hne⟩
    · exact (e.map_conflict_iff a b).mp hconf
    · exact False.elim (hne (e.toEquiv.injective heq))

/-- Every `PESIso 𝔼₁ 𝔼₂` induces an order-isomorphism `Config 𝔼₁ ≃o Config 𝔼₂`. -/
def toConfigOrderIso {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (e : PESIso 𝔼₁ 𝔼₂) :
    Config 𝔼₁ ≃o Config 𝔼₂ where
  toFun := e.toPESHom.mapConfig
  invFun := e.symm.toPESHom.mapConfig
  left_inv x := by
    ext a
    simp only [PESHom.mem_mapConfig_iff, toPESHom, symm, Option.some.injEq]
    constructor
    · rintro ⟨b, ⟨a', ha', rfl⟩, h⟩
      have h' : a' = a := by simpa using h
      exact h' ▸ ha'
    · intro ha
      exact ⟨e.toEquiv a, ⟨a, ha, rfl⟩, by simp⟩
  right_inv y := by
    ext b
    simp only [PESHom.mem_mapConfig_iff, toPESHom, symm, Option.some.injEq]
    constructor
    · rintro ⟨a, ⟨b', hb', rfl⟩, h⟩
      have h' : b' = b := by simpa using h
      exact h' ▸ hb'
    · intro hb
      exact ⟨e.toEquiv.symm b, ⟨b, hb, rfl⟩, by simp⟩
  map_rel_iff' := by
    intro x y
    constructor
    · intro hle a ha
      have hmem : e.toEquiv a ∈ e.toPESHom.mapConfig y :=
        hle ⟨a, ha, rfl⟩
      rcases hmem with ⟨a', ha', heq⟩
      have haa' : a' = a := e.toEquiv.injective (Option.some.inj heq)
      exact haa' ▸ ha'
    · intro hle
      exact e.toPESHom.mapConfig_mono hle

end PESIso

end Morphisms

end PNP.Winskel87EventStructureCore
