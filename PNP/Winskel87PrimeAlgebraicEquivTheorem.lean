/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Winskel87ConfigDomainCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Hom.Basic

/-!
# Winskel's Representation Theorem, True-Concurrency Separation, and Sharpness (Winskel 1987)

This module proves the three flagship theorems of Glynn Winskel's *Event structures*
(LNCS 255, pp. 325–392, 1987, `doi:10.1007/3-540-17906-2_31`, building on
Nielsen–Plotkin–Winskel 1981 and Winskel & Nielsen 1995):

1. **Flagship Theorem 1 — Winskel's Representation Theorem (`PES ↔ PACDomain`):**
   - For any **Prime Algebraic Coherent Domain (`PACDomain D`)**, the canonical prime event
     structure **`Pr D := (PrimeElem D, ≤, ¬Compatible)`** satisfies all prime event structure
     axioms (including finite causes and conflict heredity).
   - **Domain Isomorphism (`winskel87_domain_iso`):** `Config (Pr D) ≃o D` via
     `x ↦ ⨆ x` and `d ↦ { p ∈ Pr D | p ≤ d }`.
   - **Event-Structure Isomorphism (`winskel87_pes_iso`):** `PESIso 𝔼 (Pr (Config 𝔼))` via
     `e ↦ ⌈e⌉`.
   - **Finitariness Equivalence (`pacDomain_finitary_below`):** Every complete prime in a
     `PACDomain` dominates only finitely many elements.
2. **Flagship Theorem 2 — True-Concurrency vs. Interleaving Separation (`a ‖ b` vs. `a.b + b.a`):**
   - Constructs the 2-event concurrent PES `pesParallel` (`a co b`, `4` configurations) and the
     4-event interleaved-choice PES `pesChoice` (`a₁ ≤ b₁`, `b₂ ≤ a₂`, cross-branch conflict,
     `5` configurations, zero concurrent pairs).
   - Proves (`winskel87_true_concurrency_vs_interleaving`) that both generate the **exact same
     interleaving trace language** `{[], [a], [b], [a, b], [b, a]}`, yet their configuration
     domains are strictly non-isomorphic (`IsEmpty (Config pesParallel ≃o Config pesChoice)` via
     both cardinality `4 ≠ 5` and top-element / concurrency-diamond structure) and their event
     structures are non-isomorphic (`IsEmpty (PESIso pesParallel pesChoice)`).
3. **Flagship Theorem 3 — Conflict-Heredity & `M₃` Distributivity Sharpness + `decide` Witnesses:**
   - **Conflict-Heredity Sharpness (`winskel87_heredity_sharpness`):** Dropping conflict
     heredity (`PrePES`) yields a 3-event structure `noHeredityPrePES` (`0 ≤ 2`, `1 ≤ 2`,
     `0 # 1`) whose principal downset `↓2` is NOT conflict-free and in which event `2` belongs
     to NO valid configuration.
   - **`M₃` Non-Representability (`winskel87_M3_sharpness`):** The 5-element non-distributive
     diamond lattice `M3` is a finite complete lattice (hence coherent), yet fails
     distributivity, possesses zero complete primes (`∀ p : M3, ¬ IsCompletePrime p`), is not
     prime algebraic, and cannot be order-isomorphic to `Config 𝔼` for ANY prime event
     structure `𝔼`.
   - **Computable `rfl`/`decide` Enumeration Witnesses:** Generic computable finite-PES
     configuration and prime enumerators (`allConfigsFinset`, `allPrimesFinset`) proved exact
     against `Config 𝔼` and `IsCompletePrime`, verified by `decide` on `pesParallel` (`4`
     configs, `2` primes), `pesChoice` (`5` configs, `4` primes), and the 3-event
     causal-conflict-concurrency structure `pesDiamond3` (`5` configs, `3` primes).

## Prior Art Credit

The equivalence between prime event structures and prime algebraic coherent domains is due to
Nielsen, Plotkin, and Winskel (1981) and Winskel (1987, LNCS 255, Theorem 1.1.14). The
`a ‖ b` vs. `a.b + b.a` true-concurrency separation and `M₃` non-distributivity obstruction are
classic benchmark results in concurrency theory (Winskel 1987; Winskel & Nielsen 1995; van
Glabbeek & Goltz 2001). Prior mechanizations exist in Coq, Isabelle/HOL, and Agda; this Lean 4
module provides an end-to-end kernel-checked formalization with executable `decide` witnesses.
-/

namespace PNP.Winskel87PrimeAlgebraicEquivTheorem

open PNP.Winskel87EventStructureCore
open PNP.Winskel87ConfigDomainCore

universe u v

/-! ## Section 1: Prime Algebraic Coherent Domains (`PACDomain`) & Flagship Theorem 1 -/

/-- A **Prime Algebraic Coherent Domain (`PACDomain D`)** in the sense of Winskel (1987,
LNCS 255, Definition 1.1.10 / Theorem 1.1.14): a partial order `(D, ≤)` that is:
1. **Coherent (`coherent`):** every pairwise-compatible subset `X ⊆ D` has a least upper bound;
2. **Prime algebraic (`prime_algebraic`):** every element `d : D` is the least upper bound of
   the complete primes below it;
3. **Finitary on complete primes (`finitary_primes`):** every complete prime dominates only
   finitely many complete primes (equivalent to dominating finitely many elements, proved in
   `pacDomain_finitary_below`). -/
class PACDomain (D : Type u) extends PartialOrder D where
  -- Coherence: every pairwise-compatible family has a least upper bound.
  coherent : ∀ X : Set D, PairwiseCompatible X → ∃ u : D, IsLUB X u
  -- Prime algebraicity: every element is the LUB of the complete primes below it.
  prime_algebraic : ∀ d : D, IsLUB { p : D | IsCompletePrime p ∧ p ≤ d } d
  -- Finitariness: every complete prime lies above only finitely many complete primes.
  finitary_primes : ∀ p : D, IsCompletePrime p → { q : D | IsCompletePrime q ∧ q ≤ p }.Finite

/-- Every prime event structure's configuration domain `Config 𝔼` is a `PACDomain`. -/
@[instance_reducible]
def configPACDomain {E : Type u} (𝔼 : PES E) : PACDomain (Config 𝔼) where
  toPartialOrder := inferInstance
  coherent := config_coherent
  prime_algebraic := config_prime_algebraic
  finitary_primes := config_completePrime_finite_primes_below

instance {E : Type u} {𝔼 : PES E} : PACDomain (Config 𝔼) :=
  configPACDomain 𝔼

section RepresentationTheorem

variable {D : Type u} [PACDomain D]

/-- Every `PACDomain D` possesses a least element `⊥` (the LUB of the empty compatible set). -/
theorem pacDomain_exists_bot (D : Type u) [PACDomain D] : ∃ b : D, ∀ d : D, b ≤ d := by
  rcases PACDomain.coherent (∅ : Set D) pairwiseCompatible_empty with ⟨b, _, hleast⟩
  exact ⟨b, fun d => hleast (fun _ h => False.elim h)⟩

/-- In a `PACDomain D`, every complete prime dominates only finitely many elements of `D`
(showing `finitary_primes` implies Winskel's strong finitariness `{ y | y ≤ p }.Finite`). -/
theorem pacDomain_finitary_below {p : D} (hp : IsCompletePrime p) :
    { y : D | y ≤ p }.Finite := by
  let P : Set D := { q : D | IsCompletePrime q ∧ q ≤ p }
  have hPfin : P.Finite := PACDomain.finitary_primes p hp
  let primesBelow : D → Set D := fun y => { q : D | IsCompletePrime q ∧ q ≤ y }
  have hinj : Set.InjOn primesBelow { y : D | y ≤ p } := by
    intro y₁ _ y₂ _ heq
    have h₁ : IsLUB (primesBelow y₁) y₁ := PACDomain.prime_algebraic y₁
    have h₂ : IsLUB (primesBelow y₂) y₂ := PACDomain.prime_algebraic y₂
    rw [heq] at h₁
    exact h₁.unique h₂
  have himg : primesBelow '' { y : D | y ≤ p } ⊆ Set.powerset P := by
    rintro _ ⟨y, hy, rfl⟩ q ⟨hq, hqy⟩
    exact ⟨hq, le_trans hqy hy⟩
  exact Set.Finite.of_finite_image (hPfin.powerset.subset himg) hinj

/-- The subtype of complete primes of a `PACDomain D`. -/
abbrev PrimeElem (D : Type u) [PartialOrder D] :=
  { p : D // IsCompletePrime p }

/-- **Winskel's Canonical Prime Event Structure `Pr D`** associated with any `PACDomain D`
(Winskel 1987, Theorem 1.1.14):
- events are the complete primes `PrimeElem D`,
- causality is the restricted domain order `p.1 ≤ q.1`,
- conflict is domain incompatibility `¬ Compatible p.1 q.1`. -/
def Pr (D : Type u) [PACDomain D] : PES (PrimeElem D) where
  le p q := p.1 ≤ q.1
  conflict p q := ¬ Compatible p.1 q.1
  le_refl p := le_rfl
  le_trans h₁ h₂ := le_trans h₁ h₂
  le_antisymm h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  finite_causes p := by
    have hfin : { q : D | IsCompletePrime q ∧ q ≤ p.1 }.Finite :=
      PACDomain.finitary_primes p.1 p.2
    have hsub : Subtype.val '' { q : PrimeElem D | q.1 ≤ p.1 } ⊆
        { q : D | IsCompletePrime q ∧ q ≤ p.1 } := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
    exact Set.Finite.of_finite_image (hfin.subset hsub) Subtype.val_injective.injOn
  conflict_irrefl p h := h (compatible_refl p.1)
  conflict_symm h hc := h (compatible_symm hc)
  conflict_hereditary := by
    intro a b c hab hbc hac
    exact hab (compatible_of_le le_rfl hbc hac)

/-- Backward map `D → Config (Pr D)` sending `d : D` to the configuration of complete primes
below `d`: `d ↦ { p ∈ Pr D | p ≤ d }`. -/
def domainToConfig (d : D) : Config (Pr D) where
  carrier := { p : PrimeElem D | p.1 ≤ d }
  downClosed := fun _ _ hpd hqp => le_trans hqp hpd
  conflictFree := fun _ _ hp hq hnc => hnc ⟨d, hp, hq⟩

/-- Membership in `domainToConfig d`. -/
@[simp]
theorem mem_domainToConfig_iff {d : D} {p : PrimeElem D} :
    p ∈ domainToConfig d ↔ p.1 ≤ d :=
  Iff.rfl

/-- Every configuration `x : Config (Pr D)` has pairwise-compatible image in `D`. -/
theorem configPr_image_pairwiseCompatible (x : Config (Pr D)) :
    PairwiseCompatible (Subtype.val '' x.carrier) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  have hnc : ¬ (Pr D).conflict p q := x.conflictFree hp hq
  exact Classical.not_not.mp hnc

/-- Forward map `Config (Pr D) → D` sending a configuration `x` of complete primes to its
least upper bound `⨆ x` in `D` (guaranteed to exist by coherence of `D`). -/
noncomputable def configToDomain (x : Config (Pr D)) : D :=
  Classical.choose (PACDomain.coherent (Subtype.val '' x.carrier)
    (configPr_image_pairwiseCompatible x))

/-- `configToDomain x` is the exact least upper bound of `Subtype.val '' x.carrier` in `D`. -/
theorem isLUB_configToDomain (x : Config (Pr D)) :
    IsLUB (Subtype.val '' x.carrier) (configToDomain x) :=
  Classical.choose_spec (PACDomain.coherent (Subtype.val '' x.carrier)
    (configPr_image_pairwiseCompatible x))

/-- Left/right inverse (domain side): `configToDomain (domainToConfig d) = d`. -/
theorem configToDomain_domainToConfig (d : D) :
    configToDomain (domainToConfig d) = d := by
  have himg : Subtype.val '' (domainToConfig d).carrier =
      { p : D | IsCompletePrime p ∧ p ≤ d } := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp⟩
    · rintro ⟨hq, hqd⟩
      exact ⟨⟨q, hq⟩, hqd, rfl⟩
  have h₁ : IsLUB { p : D | IsCompletePrime p ∧ p ≤ d } (configToDomain (domainToConfig d)) := by
    rw [← himg]
    exact isLUB_configToDomain (domainToConfig d)
  exact h₁.unique (PACDomain.prime_algebraic d)

/-- Left/right inverse (configuration side): `domainToConfig (configToDomain x) = x`. -/
theorem domainToConfig_configToDomain (x : Config (Pr D)) :
    domainToConfig (configToDomain x) = x := by
  ext p
  simp only [mem_domainToConfig_iff]
  have hlub : IsLUB (Subtype.val '' x.carrier) (configToDomain x) := isLUB_configToDomain x
  constructor
  · intro hle
    have hpc : PairwiseCompatible (Subtype.val '' x.carrier) :=
      configPr_image_pairwiseCompatible x
    rcases p.2 (Subtype.val '' x.carrier) (configToDomain x) hpc hlub hle with
      ⟨_, ⟨q, hqx, rfl⟩, hpq⟩
    exact x.downClosed hqx hpq
  · intro hpx
    exact hlub.1 (Set.mem_image_of_mem Subtype.val hpx)

/-- Monotonicity of `domainToConfig`. -/
theorem domainToConfig_mono : Monotone (domainToConfig (D := D)) :=
  fun _ _ hxy _ hp => le_trans hp hxy

/-- Monotonicity of `configToDomain`. -/
theorem configToDomain_mono : Monotone (configToDomain (D := D)) := by
  intro x y hxy
  have hlubx := isLUB_configToDomain x
  have hluby := isLUB_configToDomain y
  refine hlubx.2 ?_
  rintro _ ⟨p, hpx, rfl⟩
  exact hluby.1 (Set.mem_image_of_mem Subtype.val (hxy hpx))

/-- **Winskel's Domain Isomorphism (`winskel87_domain_iso`):**
For every prime algebraic coherent domain `D`, the configuration domain `Config (Pr D)` is
order-isomorphic to `D` (`𝒟(Pr(D)) ≅ D`). -/
noncomputable def winskel87_domain_iso (D : Type u) [PACDomain D] :
    Config (Pr D) ≃o D where
  toFun := configToDomain
  invFun := domainToConfig
  left_inv := domainToConfig_configToDomain
  right_inv := configToDomain_domainToConfig
  map_rel_iff' := by
    intro x y
    constructor
    · intro hle
      have h := domainToConfig_mono hle
      simpa [domainToConfig_configToDomain] using h
    · exact fun h => configToDomain_mono h

/-- **Winskel's Event-Structure Isomorphism (`winskel87_pes_iso`):**
For every prime event structure `𝔼`, the canonical event structure `Pr (Config 𝔼)` of complete
primes of `𝒟(𝔼)` is isomorphic to `𝔼` (`𝔼 ≅ Pr(𝒟(𝔼))`) via `e ↦ ⌈e⌉`. -/
noncomputable def winskel87_pes_iso {E : Type u} (𝔼 : PES E) :
    PESIso 𝔼 (Pr (Config 𝔼)) where
  toEquiv :=
    Equiv.ofBijective
      (fun e : E => (⟨Config.principal 𝔼 e, principal_isCompletePrime 𝔼 e⟩ : PrimeElem (Config 𝔼)))
      ⟨fun a b h => Config.principal_injective 𝔼 (congrArg Subtype.val h),
       fun ⟨p, hp⟩ => by
         rcases (config_isCompletePrime_iff p).mp hp with ⟨e, rfl⟩
         exact ⟨e, rfl⟩⟩
  map_le_iff a b := Config.principal_le_principal_iff 𝔼
  map_conflict_iff a b := by
    change ¬ Compatible (Config.principal 𝔼 a) (Config.principal 𝔼 b) ↔ 𝔼.conflict a b
    rw [principal_compatible_iff]
    exact Classical.not_not

/-- **Flagship Theorem 1 — Winskel's Representation Theorem (1987, LNCS 255, Theorem 1.1.14):**
1. Every prime event structure `𝔼` induces a prime algebraic coherent domain `Config 𝔼` whose
   canonical prime event structure `Pr (Config 𝔼)` is isomorphic to `𝔼` (`PESIso 𝔼 (Pr (Config 𝔼))`).
2. Every prime algebraic coherent domain `D` induces a prime event structure `Pr D` whose
   configuration domain `Config (Pr D)` is order-isomorphic to `D` (`Config (Pr D) ≃o D`). -/
theorem winskel87_representation_theorem :
    (∀ (E : Type u) (𝔼 : PES E), Nonempty (PESIso 𝔼 (Pr (Config 𝔼)))) ∧
    (∀ (D : Type u) [PACDomain D], Nonempty (Config (Pr D) ≃o D)) :=
  ⟨fun _ 𝔼 => ⟨winskel87_pes_iso 𝔼⟩, fun D _ => ⟨winskel87_domain_iso D⟩⟩

end RepresentationTheorem

/-! ## Section 2: Computable Finite-PES Checkers & Exact Correspondence -/

section ComputableFinitePES

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Computable Boolean check for whether a finite subset `s : Finset E` is a valid
configuration (downward-closed and conflict-free) of a decidable finite `PES`. -/
def isConfigFinset (𝔼 : PES E) [DecidableRel 𝔼.le] [DecidableRel 𝔼.conflict]
    (s : Finset E) : Bool :=
  decide ((∀ e ∈ s, ∀ e' : E, 𝔼.le e' e → e' ∈ s) ∧
    (∀ e₁ ∈ s, ∀ e₂ ∈ s, ¬ 𝔼.conflict e₁ e₂))

/-- Exact specification of `isConfigFinset`: `isConfigFinset 𝔼 s = true` iff `(s : Set E)` is
downward-closed and conflict-free. -/
theorem isConfigFinset_eq_true_iff (𝔼 : PES E) [DecidableRel 𝔼.le] [DecidableRel 𝔼.conflict]
    (s : Finset E) :
    isConfigFinset 𝔼 s = true ↔ IsDownClosed 𝔼 (s : Set E) ∧ IsConflictFree 𝔼 (s : Set E) := by
  simp only [isConfigFinset, decide_eq_true_eq]
  constructor
  · rintro ⟨hd, hc⟩
    exact ⟨fun _ _ he hle => hd _ he _ hle, fun _ _ h₁ h₂ => hc _ h₁ _ h₂⟩
  · rintro ⟨hd, hc⟩
    exact ⟨fun _ he _ hle => hd he hle, fun _ h₁ _ h₂ => hc h₁ h₂⟩

/-- Computable enumeration of all configurations of a finite decidable `PES` as `Finset E`. -/
def allConfigsFinset (𝔼 : PES E) [DecidableRel 𝔼.le] [DecidableRel 𝔼.conflict] :
    Finset (Finset E) :=
  Finset.univ.powerset.filter (fun s => isConfigFinset 𝔼 s)

/-- Computable principal configuration `⌈e⌉` as a `Finset E`. -/
def principalFinset (𝔼 : PES E) [DecidableRel 𝔼.le] (e : E) : Finset E :=
  Finset.univ.filter fun e' => 𝔼.le e' e

/-- Computable enumeration of all complete primes (principal configurations) of a finite `PES`. -/
def allPrimesFinset (𝔼 : PES E) [DecidableRel 𝔼.le] : Finset (Finset E) :=
  Finset.univ.image (principalFinset 𝔼)

/-- Bijection between `Config 𝔼` and the computable finset `{ s // s ∈ allConfigsFinset 𝔼 }`
for any finite decidable `PES`. -/
noncomputable def configEquivAllConfigsFinset (𝔼 : PES E)
    [DecidableRel 𝔼.le] [DecidableRel 𝔼.conflict] :
    Config 𝔼 ≃ { s : Finset E // s ∈ allConfigsFinset 𝔼 } where
  toFun x :=
    ⟨(Set.toFinite x.carrier).toFinset, by
      simp only [allConfigsFinset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and, isConfigFinset_eq_true_iff]
      have hcoe : (((Set.toFinite x.carrier).toFinset : Finset E) : Set E) = x.carrier :=
        Set.Finite.coe_toFinset _
      rw [hcoe]
      exact ⟨x.downClosed, x.conflictFree⟩⟩
  invFun s :=
    ⟨(s.1 : Set E),
     ((isConfigFinset_eq_true_iff 𝔼 s.1).mp (Finset.mem_filter.mp s.2).2).1,
     ((isConfigFinset_eq_true_iff 𝔼 s.1).mp (Finset.mem_filter.mp s.2).2).2⟩
  left_inv x := by
    ext e
    simp
  right_inv s := by
    apply Subtype.ext
    ext e
    simp

/-- Cardinality of `Config 𝔼` (via `Nonempty (Config 𝔼 ≃ Fin n)`) equals
`(allConfigsFinset 𝔼).card`. -/
theorem config_equiv_fin_card (𝔼 : PES E) [DecidableRel 𝔼.le] [DecidableRel 𝔼.conflict] :
    Nonempty (Config 𝔼 ≃ Fin (allConfigsFinset 𝔼).card) := by
  refine ⟨(configEquivAllConfigsFinset 𝔼).trans (Fintype.equivFinOfCardEq ?_)⟩
  exact Fintype.card_coe (allConfigsFinset 𝔼)

/-- Exact correspondence between `allPrimesFinset 𝔼` and complete primes of `Config 𝔼`. -/
theorem mem_allPrimesFinset_iff (𝔼 : PES E) [DecidableRel 𝔼.le] (s : Finset E) :
    s ∈ allPrimesFinset 𝔼 ↔
      ∃ p : Config 𝔼, IsCompletePrime p ∧ p.carrier = (s : Set E) := by
  simp only [allPrimesFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨Config.principal 𝔼 e, principal_isCompletePrime 𝔼 e, ?_⟩
    ext e'
    simp [principalFinset]
  · rintro ⟨p, hp, hcar⟩
    rcases (config_isCompletePrime_iff p).mp hp with ⟨e, rfl⟩
    refine ⟨e, ?_⟩
    ext e'
    have hmem : e' ∈ (Config.principal 𝔼 e).carrier ↔ e' ∈ (s : Set E) := by rw [hcar]
    simpa [principalFinset] using hmem

end ComputableFinitePES

/-! ## Section 3: Flagship Theorem 2 — True-Concurrency vs. Interleaving Separation -/

section TrueConcurrencyVsInterleaving

/-- Two-action alphabet `{a, b}` for the classic `a ‖ b` vs. `a.b + b.a` separation. -/
inductive Act : Type
  | a
  | b
  deriving DecidableEq, Repr

instance : Fintype Act where
  elems := {Act.a, Act.b}
  complete := fun x => by cases x <;> simp

/-- Valid sequential execution run (`IsEventRun 𝔼 es`) of a prime event structure `𝔼`:
the events `es` are pairwise distinct, every prefix is downward-closed (all prerequisites of
each event appear earlier in `es`), and no two events in `es` conflict. -/
def IsEventRun {E : Type u} (𝔼 : PES E) (es : List E) : Prop :=
  es.Nodup ∧
  (∀ e ∈ es, ∀ e' : E, 𝔼.le e' e → e' ∈ es) ∧
  (∀ e₁ ∈ es, ∀ e₂ ∈ es, ¬ 𝔼.conflict e₁ e₂) ∧
  (∀ (i j : Nat) (hi : i < es.length) (hj : j < es.length),
    𝔼.strictCause (es[i]'hi) (es[j]'hj) → i < j)

/-- The **interleaving trace language** `TraceLang 𝔼 label` of a labelled prime event structure
`(𝔼, label)`: all action lists `es.map label` generated by valid sequential runs `es`. -/
def TraceLang {E : Type u} {L : Type v} (𝔼 : PES E) (label : E → L) : Set (List L) :=
  { w : List L | ∃ es : List E, IsEventRun 𝔼 es ∧ es.map label = w }

/-- Every valid `IsEventRun 𝔼 es` induces a valid configuration `{ e | e ∈ es }`. -/
def runToConfig {E : Type u} {𝔼 : PES E} {es : List E} (hrun : IsEventRun 𝔼 es) :
    Config 𝔼 where
  carrier := { e | e ∈ es }
  downClosed := fun _ _ he hle => hrun.2.1 _ he _ hle
  conflictFree := fun _ _ h₁ h₂ => hrun.2.2.1 _ h₁ _ h₂

/-- The **concurrent prime event structure** `pesParallel` (`a ‖ b`): two causally unrelated,
conflict-free events `Act.a` and `Act.b`. -/
def pesParallel : PES Act where
  le x y := x = y
  conflict _ _ := False
  le_refl _ := rfl
  le_trans h₁ h₂ := h₁.trans h₂
  le_antisymm h _ := h
  finite_causes _ := Set.toFinite _
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary h _ := h

instance : DecidableRel pesParallel.le :=
  fun x y => inferInstanceAs (Decidable (x = y))

instance : DecidableRel pesParallel.conflict :=
  fun _ _ => inferInstanceAs (Decidable False)

/-- In `pesParallel`, actions `a` and `b` are genuinely concurrent (`a co b`). -/
theorem pesParallel_co_a_b : pesParallel.co Act.a Act.b :=
  ⟨by decide, by decide, id⟩

/-- Exact cardinality of `allConfigsFinset pesParallel` is `4` (`∅, {a}, {b}, {a, b}`),
verified by `decide`. -/
theorem pesParallel_configs_card : (allConfigsFinset pesParallel).card = 4 := by
  decide

/-- Exact number of complete primes of `pesParallel` is `2` (`{a}` and `{b}`),
verified by `decide`. -/
theorem pesParallel_primes_card : (allPrimesFinset pesParallel).card = 2 := by
  decide

/-- `pesParallel` has a greatest (top) configuration `{a, b}` dominating every configuration. -/
theorem pesParallel_exists_top : ∃ t : Config pesParallel, ∀ x : Config pesParallel, x ≤ t := by
  refine ⟨⟨Set.univ, fun _ _ _ _ => trivial, fun _ _ _ _ h => h⟩, ?_⟩
  intro x _ _
  trivial

/-- The 4-event carrier for the **interleaved choice** PES `a.b + b.a`:
branch 1 executes `a1 ≤ b1`, branch 2 executes `b2 ≤ a2`, and the two branches conflict. -/
inductive ChoiceEv : Type
  | a1
  | b1
  | b2
  | a2
  deriving DecidableEq, Repr

instance : Fintype ChoiceEv where
  elems := {ChoiceEv.a1, ChoiceEv.b1, ChoiceEv.b2, ChoiceEv.a2}
  complete := fun x => by cases x <;> simp

/-- Action labelling for `pesChoice`: `a1, a2 ↦ a` and `b1, b2 ↦ b`. -/
def choiceLabel : ChoiceEv → Act
  | .a1 => .a
  | .b1 => .b
  | .b2 => .b
  | .a2 => .a

/-- Branch indicator (`true` for `a1 ≤ b1`, `false` for `b2 ≤ a2`). -/
def choiceBranch : ChoiceEv → Bool
  | .a1 => true
  | .b1 => true
  | .b2 => false
  | .a2 => false

/-- Causal partial order on `ChoiceEv`: `a1 ≤ b1`, `b2 ≤ a2`, plus reflexivity. -/
def choiceLe : ChoiceEv → ChoiceEv → Bool
  | .a1, .a1 => true
  | .a1, .b1 => true
  | .b1, .b1 => true
  | .b2, .b2 => true
  | .b2, .a2 => true
  | .a2, .a2 => true
  | _, _ => false

/-- Conflict on `ChoiceEv`: two events conflict iff they belong to opposite branches. -/
def choiceConflict (x y : ChoiceEv) : Bool :=
  choiceBranch x != choiceBranch y

/-- The **interleaved choice prime event structure** `pesChoice` (`a.b + b.a`). -/
def pesChoice : PES ChoiceEv where
  le x y := choiceLe x y = true
  conflict x y := choiceConflict x y = true
  le_refl x := by cases x <;> rfl
  le_trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp_all [choiceLe]
  le_antisymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp_all [choiceLe]
  finite_causes _ := Set.toFinite _
  conflict_irrefl x := by cases x <;> decide
  conflict_symm := by
    intro a b hab
    cases a <;> cases b <;> simp_all [choiceConflict, choiceBranch]
  conflict_hereditary := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp_all [choiceConflict, choiceBranch, choiceLe]

instance : DecidableRel pesChoice.le :=
  fun x y => inferInstanceAs (Decidable (choiceLe x y = true))

instance : DecidableRel pesChoice.conflict :=
  fun x y => inferInstanceAs (Decidable (choiceConflict x y = true))

/-- `pesChoice` has **zero concurrent pairs**: every pair of events is either causally
comparable or in conflict. -/
theorem pesChoice_no_co (x y : ChoiceEv) : ¬ pesChoice.co x y := by
  intro hco
  cases x <;> cases y <;>
    simp [PES.co, pesChoice, choiceLe, choiceConflict, choiceBranch] at hco

/-- Exact cardinality of `allConfigsFinset pesChoice` is `5`
(`∅, {a1}, {a1, b1}, {b2}, {b2, a2}`), verified by `decide`. -/
theorem pesChoice_configs_card : (allConfigsFinset pesChoice).card = 5 := by
  decide

/-- Exact number of complete primes of `pesChoice` is `4`, verified by `decide`. -/
theorem pesChoice_primes_card : (allPrimesFinset pesChoice).card = 4 := by
  decide

/-- `pesChoice` has **NO greatest (top) configuration**: the two maximal configurations
`⌈b1⌉ = {a1, b1}` and `⌈a2⌉ = {b2, a2}` are incompatible. -/
theorem pesChoice_no_top : ¬ ∃ t : Config pesChoice, ∀ x : Config pesChoice, x ≤ t := by
  rintro ⟨t, ht⟩
  have hb1 : ChoiceEv.b1 ∈ t := ht (Config.principal pesChoice .b1) (Config.mem_principal_self _ _)
  have ha2 : ChoiceEv.a2 ∈ t := ht (Config.principal pesChoice .a2) (Config.mem_principal_self _ _)
  exact t.conflictFree hb1 ha2 (by decide)

/-- The canonical 5-element shared trace list `{[], [a], [b], [a, b], [b, a]}`. -/
def sharedTraceList : List (List Act) :=
  [[], [.a], [.b], [.a, .b], [.b, .a]]

/-- Exact interleaving trace language of `pesParallel` (`a ‖ b`):
`TraceLang pesParallel id = {[], [a], [b], [a, b], [b, a]}`. -/
theorem traceLang_pesParallel :
    TraceLang pesParallel id = { w : List Act | w ∈ sharedTraceList } := by
  ext w
  constructor
  · rintro ⟨es, hrun, rfl⟩
    have hnodup : es.Nodup := hrun.1
    cases es with
    | nil => simp [sharedTraceList]
    | cons x xs =>
      cases xs with
      | nil => cases x <;> simp [sharedTraceList]
      | cons y ys =>
        cases ys with
        | nil =>
          have hxy : x ≠ y := (List.nodup_cons.mp hnodup).1 ∘ List.mem_singleton.mpr
          cases x <;> cases y <;> simp_all [sharedTraceList]
        | cons z zs =>
          have hlen : (x :: y :: z :: zs).length ≤ Fintype.card Act := hnodup.length_le_card
          simp only [List.length_cons] at hlen
          have hcard : Fintype.card Act = 2 := by decide
          omega
  · intro hw
    simp only [Set.mem_ofPred_eq, sharedTraceList, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · refine ⟨[], ⟨List.nodup_nil, ?_, ?_, ?_⟩, rfl⟩
      · intro _ h; exact False.elim (List.not_mem_nil h)
      · intro _ h; exact False.elim (List.not_mem_nil h)
      · intro _ _ hi; simp at hi
    · refine ⟨[.a], ⟨by decide, ?_, ?_, ?_⟩, rfl⟩
      · intro e he e' hle; cases hle; exact he
      · intro _ _ _ _ hc; exact hc
      · intro i j hi hj hlt
        simp only [List.length_singleton] at hi hj
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0; exact False.elim (hlt.2 rfl)
    · refine ⟨[.b], ⟨by decide, ?_, ?_, ?_⟩, rfl⟩
      · intro e he e' hle; cases hle; exact he
      · intro _ _ _ _ hc; exact hc
      · intro i j hi hj hlt
        simp only [List.length_singleton] at hi hj
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0; exact False.elim (hlt.2 rfl)
    · refine ⟨[.a, .b], ⟨by decide, ?_, ?_, ?_⟩, rfl⟩
      · intro e he e' hle; cases hle; exact he
      · intro _ _ _ _ hc; exact hc
      · intro _ _ _ _ hlt; exact False.elim (hlt.2 hlt.1)
    · refine ⟨[.b, .a], ⟨by decide, ?_, ?_, ?_⟩, rfl⟩
      · intro e he e' hle; cases hle; exact he
      · intro _ _ _ _ hc; exact hc
      · intro _ _ _ _ hlt; exact False.elim (hlt.2 hlt.1)

/-- Exact interleaving trace language of `pesChoice` (`a.b + b.a`):
`TraceLang pesChoice choiceLabel = {[], [a], [b], [a, b], [b, a]}`. -/
theorem traceLang_pesChoice :
    TraceLang pesChoice choiceLabel = { w : List Act | w ∈ sharedTraceList } := by
  ext w
  constructor
  · rintro ⟨es, hrun, rfl⟩
    rcases hrun with ⟨hnodup, hdown, hcf, hord⟩
    cases es with
    | nil => simp [sharedTraceList]
    | cons x xs =>
      cases xs with
      | nil =>
        cases x with
        | a1 => simp [choiceLabel, sharedTraceList]
        | b1 =>
          have ha1 : ChoiceEv.a1 ∈ [ChoiceEv.b1] := hdown .b1 (by simp) .a1 (by decide)
          simp at ha1
        | b2 => simp [choiceLabel, sharedTraceList]
        | a2 =>
          have hb2 : ChoiceEv.b2 ∈ [ChoiceEv.a2] := hdown .a2 (by simp) .b2 (by decide)
          simp at hb2
      | cons y ys =>
        cases ys with
        | nil =>
          have hxy : x ≠ y := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
          have hnc : ¬ pesChoice.conflict x y := hcf x (by simp) y (by simp)
          cases x <;> cases y <;> simp [pesChoice, choiceConflict, choiceBranch] at hnc hxy
          · simp [choiceLabel, sharedTraceList]
          · have hlt := hord 1 0 (by simp) (by simp) ⟨by decide, by decide⟩
            omega
          · simp [choiceLabel, sharedTraceList]
          · have hlt := hord 1 0 (by simp) (by simp) ⟨by decide, by decide⟩
            omega
        | cons z zs =>
          -- Any 3 distinct elements of ChoiceEv must hit both branches, violating conflict-freeness
          have hxy : x ≠ y := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
          have hxz : x ≠ z := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
          have hyz : y ≠ z := fun h =>
            (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (by simp [h])
          have hcxy : ¬ pesChoice.conflict x y := hcf x (by simp) y (by simp)
          have hcxz : ¬ pesChoice.conflict x z := hcf x (by simp) z (by simp)
          have hcyz : ¬ pesChoice.conflict y z := hcf y (by simp) z (by simp)
          cases x <;> cases y <;> cases z <;>
            simp [pesChoice, choiceConflict, choiceBranch] at hxy hxz hyz hcxy hcxz hcyz
  · intro hw
    simp only [Set.mem_ofPred_eq, sharedTraceList, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · refine ⟨[], ⟨List.nodup_nil, ?_, ?_, ?_⟩, rfl⟩
      · intro _ h; exact False.elim (List.not_mem_nil h)
      · intro _ h; exact False.elim (List.not_mem_nil h)
      · intro _ _ hi; simp at hi
    · refine ⟨[.a1], ⟨by decide, ?_, ?_, ?_⟩, rfl⟩
      · intro e he e' hle
        simp only [List.mem_singleton] at he
        subst he
        cases e' <;> simp_all [pesChoice, choiceLe]
      · intro e₁ h₁ e₂ h₂
        simp only [List.mem_singleton] at h₁ h₂
        subst h₁; subst h₂; decide
      · intro i j hi hj hlt
        simp only [List.length_singleton] at hi hj
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0; exact False.elim (hlt.2 rfl)
    · refine ⟨[.b2], ⟨by decide, ?_, ?_, ?_⟩, rfl⟩
      · intro e he e' hle
        simp only [List.mem_singleton] at he
        subst he
        cases e' <;> simp_all [pesChoice, choiceLe]
      · intro e₁ h₁ e₂ h₂
        simp only [List.mem_singleton] at h₁ h₂
        subst h₁; subst h₂; decide
      · intro i j hi hj hlt
        simp only [List.length_singleton] at hi hj
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0; exact False.elim (hlt.2 rfl)
    · refine ⟨[.a1, .b1], ⟨by decide, ?_, ?_, ?_⟩, rfl⟩
      · intro e he e' hle
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with rfl | rfl <;> cases e' <;> simp_all [pesChoice, choiceLe]
      · intro e₁ h₁ e₂ h₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide
      · intro i j hi hj hlt
        simp only [List.length_cons, List.length_nil] at hi hj
        match i, j with
        | 0, 0 => exact False.elim (hlt.2 rfl)
        | 0, 1 => omega
        | 1, 0 => exact False.elim (by cases hlt.1)
        | 1, 1 => exact False.elim (hlt.2 rfl)
    · refine ⟨[.b2, .a2], ⟨by decide, ?_, ?_, ?_⟩, rfl⟩
      · intro e he e' hle
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with rfl | rfl <;> cases e' <;> simp_all [pesChoice, choiceLe]
      · intro e₁ h₁ e₂ h₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide
      · intro i j hi hj hlt
        simp only [List.length_cons, List.length_nil] at hi hj
        match i, j with
        | 0, 0 => exact False.elim (hlt.2 rfl)
        | 0, 1 => omega
        | 1, 0 => exact False.elim (by cases hlt.1)
        | 1, 1 => exact False.elim (hlt.2 rfl)

/-- **Configuration domains of `a ‖ b` and `a.b + b.a` are strictly non-isomorphic**, proved
both via cardinality (`4 ≠ 5`) and structurally via existence of a greatest element. -/
theorem pesParallel_not_orderIso_pesChoice :
    IsEmpty (Config pesParallel ≃o Config pesChoice) := by
  refine ⟨fun iso => ?_⟩
  rcases pesParallel_exists_top with ⟨t, ht⟩
  apply pesChoice_no_top
  refine ⟨iso t, fun x => ?_⟩
  have hle : iso.symm x ≤ t := ht (iso.symm x)
  simpa using iso.monotone hle

/-- **Cardinality proof of non-isomorphism:** there is not even a bijection between
`Config pesParallel` (`4` configurations) and `Config pesChoice` (`5` configurations). -/
theorem pesParallel_not_equiv_pesChoice :
    IsEmpty (Config pesParallel ≃ Config pesChoice) := by
  refine ⟨fun e => ?_⟩
  rcases config_equiv_fin_card pesParallel with ⟨e₁⟩
  rcases config_equiv_fin_card pesChoice with ⟨e₂⟩
  have h4 : (allConfigsFinset pesParallel).card = 4 := pesParallel_configs_card
  have h5 : (allConfigsFinset pesChoice).card = 5 := pesChoice_configs_card
  have hfin : Fin 4 ≃ Fin 5 :=
    (Equiv.cast (by rw [h4])).symm.trans
      (e₁.symm.trans (e.trans (e₂.trans (Equiv.cast (by rw [h5])))))
  have hcard : Fintype.card (Fin 4) = Fintype.card (Fin 5) := Fintype.card_congr hfin
  simp at hcard

/-- **Flagship Theorem 2 — True-Concurrency vs. Interleaving Separation (`a ‖ b` vs. `a.b + b.a`):**
1. Exact interleaving trace equality:
   `TraceLang pesParallel id = TraceLang pesChoice choiceLabel = {[], [a], [b], [a, b], [b, a]}`;
2. Concurrency separation: `pesParallel.co .a .b`, whereas `pesChoice` has zero concurrent pairs;
3. Configuration-domain cardinality separation: `4` vs. `5` configurations, with
   `IsEmpty (Config pesParallel ≃ Config pesChoice)`, `IsEmpty (Config pesParallel ≃o Config pesChoice)`,
   and `IsEmpty (PESIso pesParallel pesChoice)`. -/
theorem winskel87_true_concurrency_vs_interleaving :
    (TraceLang pesParallel id = TraceLang pesChoice choiceLabel) ∧
    (TraceLang pesParallel id = { w : List Act | w ∈ sharedTraceList }) ∧
    pesParallel.co Act.a Act.b ∧
    (∀ x y : ChoiceEv, ¬ pesChoice.co x y) ∧
    ((allConfigsFinset pesParallel).card = 4 ∧ (allConfigsFinset pesChoice).card = 5) ∧
    IsEmpty (Config pesParallel ≃ Config pesChoice) ∧
    IsEmpty (Config pesParallel ≃o Config pesChoice) ∧
    IsEmpty (PESIso pesParallel pesChoice) := by
  refine ⟨by rw [traceLang_pesParallel, traceLang_pesChoice],
          traceLang_pesParallel,
          pesParallel_co_a_b,
          pesChoice_no_co,
          ⟨pesParallel_configs_card, pesChoice_configs_card⟩,
          pesParallel_not_equiv_pesChoice,
          pesParallel_not_orderIso_pesChoice,
          ⟨fun iso => pesParallel_not_orderIso_pesChoice.false iso.toConfigOrderIso⟩⟩

end TrueConcurrencyVsInterleaving

/-! ## Section 4: Flagship Theorem 3 — Conflict-Heredity & `M₃` Sharpness + `decide` Witnesses -/

section SharpnessAndWitnesses

/-! ### 4.1 Conflict-Heredity Sharpness Counterexample -/

/-- A **Pre-Event Structure (`PrePES`)**: identical to `PES` *except* the conflict-heredity
axiom is omitted. Used to prove sharpness of conflict heredity. -/
structure PrePES (E : Type u) where
  -- Causal partial order.
  le : E → E → Prop
  -- Symmetric irreflexive conflict relation (without heredity).
  conflict : E → E → Prop
  -- Reflexivity of `le`.
  le_refl : ∀ e, le e e
  -- Transitivity of `le`.
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  -- Antisymmetry of `le`.
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  -- Finite causes.
  finite_causes : ∀ e, { e' : E | le e' e }.Finite
  -- Irreflexivity of conflict.
  conflict_irrefl : ∀ e, ¬ conflict e e
  -- Symmetry of conflict.
  conflict_symm : ∀ {a b}, conflict a b → conflict b a

/-- The 3-event counterexample `noHeredityPrePES` on `Fin 3`:
`0 ≤ 2`, `1 ≤ 2`, `0 # 1` (and `1 # 0`), with NO conflict involving `2`. -/
def noHeredityPrePES : PrePES (Fin 3) where
  le a b := a = b ∨ b = 2
  conflict a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  le_refl a := Or.inl rfl
  le_trans := by
    intro a b c hab hbc
    rcases hab with rfl | rfl
    · exact hbc
    · rcases hbc with rfl | rfl <;> exact Or.inr rfl
  le_antisymm := by
    intro a b hab hba
    rcases hab with rfl | hb
    · rfl
    · rcases hba with rfl | ha
      · rfl
      · exact ha.trans hb.symm
  finite_causes _ := Set.toFinite _
  conflict_irrefl a h := by
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega
  conflict_symm := by
    intro a b h
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact Or.inr ⟨h1, h0⟩
    · exact Or.inl ⟨h0, h1⟩

/-- **Conflict-Heredity Sharpness Theorem (`winskel87_heredity_sharpness`):**
In `noHeredityPrePES`:
1. Conflict heredity fails (`0 # 1` and `1 ≤ 2`, yet `¬ (0 # 2)`).
2. The principal downset `↓2` fails conflict-freeness (`0, 1 ∈ ↓2` yet `0 # 1`).
3. Event `2` belongs to NO downward-closed, conflict-free subset at all! -/
theorem winskel87_heredity_sharpness :
    (noHeredityPrePES.conflict 0 1 ∧ noHeredityPrePES.le 1 2 ∧
      ¬ noHeredityPrePES.conflict 0 2) ∧
    (¬ ∀ a b, noHeredityPrePES.le a 2 → noHeredityPrePES.le b 2 →
      ¬ noHeredityPrePES.conflict a b) ∧
    (∀ x : Set (Fin 3),
      (∀ e e', e ∈ x → noHeredityPrePES.le e' e → e' ∈ x) →
      (∀ e₁ e₂, e₁ ∈ x → e₂ ∈ x → ¬ noHeredityPrePES.conflict e₁ e₂) →
      (2 : Fin 3) ∉ x) := by
  refine ⟨⟨Or.inl ⟨rfl, rfl⟩, Or.inr rfl, by simp [noHeredityPrePES]⟩, ?_, ?_⟩
  · intro hcf
    exact hcf 0 1 (Or.inr rfl) (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩)
  · intro x hd hcf h2
    have h0 : (0 : Fin 3) ∈ x := hd 2 0 h2 (Or.inr rfl)
    have h1 : (1 : Fin 3) ∈ x := hd 2 1 h2 (Or.inr rfl)
    exact hcf 0 1 h0 h1 (Or.inl ⟨rfl, rfl⟩)

/-! ### 4.2 `M₃` Diamond Lattice Non-Representability Counterexample -/

/-- The 5-element non-distributive diamond lattice `M₃ = {⊥, x, y, z, ⊤}` with three
mutually incomparable atoms `x, y, z` between `⊥` and `⊤`. -/
inductive M3 : Type
  | bot
  | x
  | y
  | z
  | top
  deriving DecidableEq, Repr

instance : Fintype M3 where
  elems := {M3.bot, M3.x, M3.y, M3.z, M3.top}
  complete := fun a => by cases a <;> simp

/-- Computable partial-order relation on `M3`. -/
def m3Le : M3 → M3 → Bool
  | .bot, _ => true
  | _, .top => true
  | .x, .x => true
  | .y, .y => true
  | .z, .z => true
  | _, _ => false

/-- Computable binary join `⊔` on `M3`. -/
def m3Sup : M3 → M3 → M3
  | .bot, a => a
  | a, .bot => a
  | .top, _ => .top
  | _, .top => .top
  | .x, .x => .x
  | .y, .y => .y
  | .z, .z => .z
  | _, _ => .top

/-- Computable binary meet `⊓` on `M3`. -/
def m3Inf : M3 → M3 → M3
  | .top, a => a
  | a, .top => a
  | .bot, _ => .bot
  | _, .bot => .bot
  | .x, .x => .x
  | .y, .y => .y
  | .z, .z => .z
  | _, _ => .bot

instance : PartialOrder M3 where
  le a b := m3Le a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [m3Le]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [m3Le]

instance : DecidableRel (· ≤ · : M3 → M3 → Prop) :=
  fun a b => inferInstanceAs (Decidable (m3Le a b = true))

/-- Every subset `X : Set M3` has a least upper bound (namely, `M3` is a complete lattice,
hence coherent). -/
theorem m3_complete_sup (X : Set M3) : ∃ u : M3, IsLUB X u := by
  classical
  let s : Finset M3 := (Set.toFinite X).toFinset
  have hs : ∀ a, a ∈ s ↔ a ∈ X := fun a => Set.Finite.mem_toFinset _
  have : Std.Commutative m3Sup := ⟨fun u v => by cases u <;> cases v <;> rfl⟩
  have : Std.Associative m3Sup := ⟨fun u v w => by cases u <;> cases v <;> cases w <;> rfl⟩
  refine ⟨s.fold m3Sup M3.bot id, ?_⟩
  have hsup_le : ∀ a b c : M3, m3Sup a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  have hfold_le : ∀ (t : Finset M3) (c : M3), t.fold m3Sup M3.bot id ≤ c ↔ ∀ a ∈ t, a ≤ c := by
    intro t c
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.fold_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        iff_true]
      cases c <;> rfl
    | @insert a t hat ih =>
      rw [Finset.fold_insert hat, id_eq, hsup_le, ih]
      simp only [Finset.mem_insert, forall_eq_or_imp]
  refine ⟨?_, ?_⟩
  · intro a ha
    have hmem : a ∈ s := (hs a).mpr ha
    exact (hfold_le s _).mp le_rfl a hmem
  · intro c hc
    exact (hfold_le s c).mpr fun a ha => hc ((hs a).mp ha)

/-- `M3` is **coherent**: every pairwise-compatible subset has a least upper bound. -/
theorem m3_coherent : ∀ X : Set M3, PairwiseCompatible X → ∃ u : M3, IsLUB X u :=
  fun X _ => m3_complete_sup X

/-- `M3` fails distributivity: `x ⊓ (y ⊔ z) = x ≠ ⊥ = (x ⊓ y) ⊔ (x ⊓ z)` (verified by `rfl`). -/
theorem m3_not_distributive :
    m3Inf .x (m3Sup .y .z) ≠ m3Sup (m3Inf .x .y) (m3Inf .x .z) := by
  decide

/-- Helper: in `M3`, any two distinct atoms `{a, b}` are pairwise compatible with LUB `top`. -/
private theorem m3_isLUB_pair_top {a b : M3}
    (ha : a = .x ∨ a = .y ∨ a = .z) (hb : b = .x ∨ b = .y ∨ b = .z) (hne : a ≠ b) :
    PairwiseCompatible ({a, b} : Set M3) ∧ IsLUB ({a, b} : Set M3) M3.top := by
  refine ⟨pairwiseCompatible_of_bddAbove (u := M3.top) (fun c _ => by cases c <;> rfl), ?_⟩
  refine ⟨fun c _ => by cases c <;> rfl, ?_⟩
  intro u hu
  have hua : a ≤ u := hu (Set.mem_insert a {b})
  have hub : b ≤ u := hu (Set.mem_insert_of_mem a (Set.mem_singleton b))
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    cases u <;> simp_all [LE.le, m3Le]

/-- **`M₃` has ZERO complete primes (`m3_no_completePrimes`):**
- `bot` fails on `X = ∅` (LUB `bot`);
- `x` fails on `{y, z}` (LUB `top ≥ x`, yet `x ≰ y` and `x ≰ z`);
- `y` fails on `{x, z}`; `z` fails on `{x, y}`; `top` fails on `{x, y}`! -/
theorem m3_no_completePrimes (p : M3) : ¬ IsCompletePrime p := by
  intro hp
  cases p with
  | bot =>
    have hlub : IsLUB (∅ : Set M3) M3.bot :=
      ⟨fun _ h => False.elim h, fun d _ => by cases d <;> rfl⟩
    rcases hp ∅ M3.bot pairwiseCompatible_empty hlub le_rfl with ⟨_, h, _⟩
    exact h
  | x =>
    rcases m3_isLUB_pair_top (a := .y) (b := .z) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      (by decide) with ⟨hpc, hlub⟩
    rcases hp {M3.y, M3.z} M3.top hpc hlub (by rfl) with ⟨w, hw, hle⟩
    rcases hw with rfl | rfl <;> exact absurd hle (by decide)
  | y =>
    rcases m3_isLUB_pair_top (a := .x) (b := .z) (Or.inl rfl) (Or.inr (Or.inr rfl))
      (by decide) with ⟨hpc, hlub⟩
    rcases hp {M3.x, M3.z} M3.top hpc hlub (by rfl) with ⟨w, hw, hle⟩
    rcases hw with rfl | rfl <;> exact absurd hle (by decide)
  | z =>
    rcases m3_isLUB_pair_top (a := .x) (b := .y) (Or.inl rfl) (Or.inr (Or.inl rfl))
      (by decide) with ⟨hpc, hlub⟩
    rcases hp {M3.x, M3.y} M3.top hpc hlub (by rfl) with ⟨w, hw, hle⟩
    rcases hw with rfl | rfl <;> exact absurd hle (by decide)
  | top =>
    rcases m3_isLUB_pair_top (a := .x) (b := .y) (Or.inl rfl) (Or.inr (Or.inl rfl))
      (by decide) with ⟨hpc, hlub⟩
    rcases hp {M3.x, M3.y} M3.top hpc hlub le_rfl with ⟨w, hw, hle⟩
    rcases hw with rfl | rfl <;> exact absurd hle (by decide)

/-- `M3` is **NOT prime algebraic**: the set of complete primes below `M3.x` is empty,
whose least upper bound is `M3.bot ≠ M3.x`. -/
theorem m3_not_prime_algebraic :
    ¬ (∀ d : M3, IsLUB { p : M3 | IsCompletePrime p ∧ p ≤ d } d) := by
  intro hpa
  have hx := hpa M3.x
  have hempty : { p : M3 | IsCompletePrime p ∧ p ≤ M3.x } = ∅ := by
    ext p
    simp [m3_no_completePrimes p]
  rw [hempty] at hx
  have hbot : M3.x ≤ M3.bot := hx.2 (fun _ h => False.elim h)
  exact absurd hbot (by decide)

/-- **No Prime Event Structure Represents `M₃` (`winskel87_M3_no_pes_representation`):**
For ANY type `E` and ANY prime event structure `𝔼 : PES E`, there is NO order-isomorphism
`Config 𝔼 ≃o M3`. -/
theorem winskel87_M3_no_pes_representation {E : Type u} (𝔼 : PES E) :
    IsEmpty (Config 𝔼 ≃o M3) := by
  refine ⟨fun iso => ?_⟩
  let c : Config 𝔼 := iso.symm M3.x
  have hne : c ≠ ⊥ := by
    intro hbot
    have hle_bot : M3.x ≤ iso ⊥ := by
      have h := iso.monotone (le_of_eq hbot)
      simpa [c] using h
    have hbot_le : iso ⊥ ≤ M3.bot := by
      have h := iso.monotone (bot_le : (⊥ : Config 𝔼) ≤ iso.symm M3.bot)
      simpa using h
    exact absurd (le_trans hle_bot hbot_le) (by decide)
  have hnonempty : ∃ e : E, e ∈ c := by
    by_contra hno
    apply hne
    ext e
    simp only [Config.not_mem_bot, iff_false]
    exact fun he => hno ⟨e, he⟩
  rcases hnonempty with ⟨e, _⟩
  have hp : IsCompletePrime (Config.principal 𝔼 e) := principal_isCompletePrime 𝔼 e
  have hp_m3 : IsCompletePrime (iso (Config.principal 𝔼 e)) :=
    (orderIso_isCompletePrime_iff iso).mpr hp
  exact m3_no_completePrimes (iso (Config.principal 𝔼 e)) hp_m3

/-! ### 4.3 Concrete 3-Event Causal + Conflict + Concurrency `decide` Witness -/

/-- Events of a 3-event prime event structure exhibiting all three relations simultaneously:
`a ≤ c` (causality), `a co b` (concurrency), and `b # c` (conflict). -/
inductive Diamond3Ev : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

instance : Fintype Diamond3Ev where
  elems := {Diamond3Ev.a, Diamond3Ev.b, Diamond3Ev.c}
  complete := fun x => by cases x <;> simp

/-- Causal order on `Diamond3Ev`: `a ≤ c` plus reflexivity. -/
def diamond3Le : Diamond3Ev → Diamond3Ev → Bool
  | .a, .a => true
  | .a, .c => true
  | .b, .b => true
  | .c, .c => true
  | _, _ => false

/-- Conflict on `Diamond3Ev`: `b # c` (and `c # b`). -/
def diamond3Conflict : Diamond3Ev → Diamond3Ev → Bool
  | .b, .c => true
  | .c, .b => true
  | _, _ => false

/-- Concrete 3-event prime event structure `pesDiamond3` (`a ≤ c`, `a co b`, `b # c`),
illustrating asymmetric conflict where `{a, b}` and `{a, c}` are both valid configurations
while `{a, b, c}` is forbidden by conflict. -/
def pesDiamond3 : PES Diamond3Ev where
  le x y := diamond3Le x y = true
  conflict x y := diamond3Conflict x y = true
  le_refl x := by cases x <;> rfl
  le_trans := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp_all [diamond3Le]
  le_antisymm := by
    intro x y hxy hyx
    cases x <;> cases y <;> simp_all [diamond3Le]
  finite_causes _ := Set.toFinite _
  conflict_irrefl x := by cases x <;> decide
  conflict_symm := by
    intro x y h
    cases x <;> cases y <;> simp_all [diamond3Conflict]
  conflict_hereditary := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp_all [diamond3Conflict, diamond3Le]

instance : DecidableRel pesDiamond3.le :=
  fun x y => inferInstanceAs (Decidable (diamond3Le x y = true))

instance : DecidableRel pesDiamond3.conflict :=
  fun x y => inferInstanceAs (Decidable (diamond3Conflict x y = true))

/-- Kernel-checked `decide` enumeration witness for `pesDiamond3`, `pesParallel`, and
`pesChoice`:
- `pesDiamond3` has `5` configurations (`∅, {a}, {b}, {a, b}, {a, c}`) and `3` complete primes
  (`{a}`, `{b}`, `{a, c}`), while `{c}` fails down-closure and `{a, b, c}` fails conflict-freeness;
- `pesParallel` has `4` configurations and `2` complete primes;
- `pesChoice` has `5` configurations and `4` complete primes. -/
theorem winskel87_finite_pes_decide_witnesses :
    (allConfigsFinset pesDiamond3).card = 5 ∧
    (allPrimesFinset pesDiamond3).card = 3 ∧
    isConfigFinset pesDiamond3 {Diamond3Ev.a, Diamond3Ev.b} = true ∧
    isConfigFinset pesDiamond3 {Diamond3Ev.a, Diamond3Ev.c} = true ∧
    isConfigFinset pesDiamond3 {Diamond3Ev.c} = false ∧
    isConfigFinset pesDiamond3 {Diamond3Ev.a, Diamond3Ev.b, Diamond3Ev.c} = false ∧
    principalFinset pesDiamond3 .c = {Diamond3Ev.a, Diamond3Ev.c} ∧
    (allConfigsFinset pesParallel).card = 4 ∧
    (allPrimesFinset pesParallel).card = 2 ∧
    (allConfigsFinset pesChoice).card = 5 ∧
    (allPrimesFinset pesChoice).card = 4 := by
  decide

/-- **Flagship Theorem 3 — Conflict-Heredity & `M₃` Distributivity Sharpness Summary:**
Unites:
1. Conflict-heredity necessity (`noHeredityPrePES`: dropping heredity breaks `↓2 ∈ Config`);
2. `M₃` coherence, non-distributivity, complete-prime emptiness, failure of prime algebraicity,
   and impossibility of representing `M₃` by ANY prime event structure;
3. Concrete `decide`-checked finite PES configuration and prime enumeration witnesses. -/
theorem winskel87_sharpness_and_witnesses :
    (¬ ∀ a b, noHeredityPrePES.le a 2 → noHeredityPrePES.le b 2 →
      ¬ noHeredityPrePES.conflict a b) ∧
    (∀ X : Set M3, PairwiseCompatible X → ∃ u : M3, IsLUB X u) ∧
    (m3Inf .x (m3Sup .y .z) ≠ m3Sup (m3Inf .x .y) (m3Inf .x .z)) ∧
    (∀ p : M3, ¬ IsCompletePrime p) ∧
    (¬ ∀ d : M3, IsLUB { p : M3 | IsCompletePrime p ∧ p ≤ d } d) ∧
    (∀ (E : Type u) (𝔼 : PES E), IsEmpty (Config 𝔼 ≃o M3)) ∧
    ((allConfigsFinset pesDiamond3).card = 5 ∧ (allPrimesFinset pesDiamond3).card = 3) :=
  ⟨winskel87_heredity_sharpness.2.1,
   m3_coherent,
   m3_not_distributive,
   m3_no_completePrimes,
   m3_not_prime_algebraic,
   fun _ 𝔼 => winskel87_M3_no_pes_representation 𝔼,
   ⟨winskel87_finite_pes_decide_witnesses.1, winskel87_finite_pes_decide_witnesses.2.1⟩⟩

end SharpnessAndWitnesses

end PNP.Winskel87PrimeAlgebraicEquivTheorem
