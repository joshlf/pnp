/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Hom.Basic
import Mathlib.Order.UpperLower.Basic

/-!
# Smyth (1978) Powerdomain Preorders, Antisymmetrization Quotients, and Canonical Closures

This module formalizes the order-theoretic foundation of M. B. Smyth's *Power domains*
(*Journal of Computer and System Sciences* **16**(1):23–36, February 1978,
`doi:10.1016/0022-0000(78)90048-x`) together with Gordon Plotkin's Egli–Milner powerdomain
(*A Powerdomain Construction*, *SIAM J. Comput.* **5**(3):452–487, 1976):

1. **Nonempty Finite Subsets (`FinNonempty D`):** Nonempty finite subsets of a base preorder
   `(D, ≤)`, equipped with singleton (`η`), binary union (`∪`), image (`map`), and Kleisli
   biUnion (`bind`), preserving nonemptiness by construction.
2. **Finite-Chain DCPOs / ω-CPOs:** Concrete ω-chains (`IsOmegaChain`), least upper bounds
   (`IsChainLub`), compact elements (`IsCompact`), Scott-continuity (`IsScottContinuous`),
   and finite-chain posets (`HasFiniteChains`), proving that every finite partial order
   satisfies `HasFiniteChains` and that on any finite-chain poset every element is compact
   and every monotone map is Scott-continuous.
3. **The Three Classical Powerdomain Preorders on `FinNonempty D`:**
   - **Hoare (Lower / Angelic) Preorder (`HoareLE`, `≤_H`):**
     `A ≤_H B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b`,
   - **Smyth (Upper / Demonic) Preorder (`SmythLE`, `≤_S`):**
     `A ≤_S B ↔ ∀ b ∈ B, ∃ a ∈ A, a ≤ b`,
   - **Egli–Milner (Convex / Plotkin) Preorder (`EgliMilnerLE`, `≤_EM`):**
     `A ≤_EM B ↔ A ≤_H B ∧ A ≤_S B`.
4. **Antisymmetrization Quotients (`HoarePD`, `SmythPD`, `PlotkinPD`):**
   Partial orders, decidable ordering and equality (when `≤` on `D` is decidable), bottom
   elements (`{⊥}` when `[OrderBot D]`), monotone quotient projections `plotkinToHoare` and
   `plotkinToSmyth`, and exact product-order reflection (`plotkinPD_le_iff_hoare_smyth`).
5. **Canonical Closures & Exact Equivalence Theorems:**
   - Downward closure `↓A` (`downClosure`): `A ≤_H B ↔ ↓A ⊆ ↓B` and `A ≈_H B ↔ ↓A = ↓B`,
     yielding an order-embedding `HoarePD D ↪o Set D`.
   - Upward closure `↑A` (`upClosure`): `A ≤_S B ↔ ↑B ⊆ ↑A` and `A ≈_S B ↔ ↑A = ↑B`,
     yielding an order-embedding `SmythPD D ↪o (Set D)ᵒᵈ`.
   - Convex hull `↓A ∩ ↑A` (`convexHull`): `A ≤_EM B ↔ ↓A ⊆ ↓B ∧ ↑B ⊆ ↑A` and
     `A ≈_EM B ↔ ↓A ∩ ↑A = ↓B ∩ ↑B`, yielding an injective map `PlotkinPD D → Set D`.
6. **Order Duality:** Reversing `D` to `Dᵒᵈ` exchanges `HoareLE` and `SmythLE` (with arguments
   swapped) and reverses `EgliMilnerLE`.

## Prior Art

Domain-theoretic powerdomains originate in Plotkin (1976), Smyth (1978), Hennessy & Plotkin
(1979), and the comprehensive survey by Abramsky & Jung (*Domain Theory*, Handbook of Logic
in Computer Science, Vol. 3, 1994). Mechanized domain theory and powerdomain formalizations
exist across several proof assistants, including Isabelle/HOLCF (Müller, Nipkow, von Oheimb,
Slotosch; Huffman's HOLCF powerdomains), Coq (`CoqDomain` / Benton–Kennedy–Varming), and Agda
(`TypeTopology` / Escardó–de Jong domain theory). This module provides a self-contained Lean 4
development using explicit `FinNonempty` quotients and Mathlib's `Preorder`/`PartialOrder`
hierarchy.
-/

namespace PNP.Smyth78PowerdomainOrderCore

/-! ## Section 1: Nonempty Finite Subsets (`FinNonempty`) -/

/-- A nonempty finite subset of `D`, representing a finite nondeterministic outcome set in a
powerdomain construction. Excluding the empty set ensures `{⊥}` is least in all three orders
and preserves the classical Plotkin/Smyth semilattice laws. -/
@[ext]
structure FinNonempty (D : Type*) where
  -- The underlying finite set of elements.
  val : Finset D
  -- Witness that the finite set is nonempty.
  nonempty : val.Nonempty

namespace FinNonempty

variable {D E : Type*}

/-- Membership in a `FinNonempty D` is membership in its underlying `Finset D`. -/
instance : Membership D (FinNonempty D) where
  mem A x := x ∈ A.val

/-- Decidable membership in `FinNonempty D` when `D` has decidable equality. -/
instance [DecidableEq D] (x : D) (A : FinNonempty D) : Decidable (x ∈ A) :=
  inferInstanceAs (Decidable (x ∈ A.val))

/-- Decidable equality on `FinNonempty D` inherited from `Finset D`. -/
instance [DecidableEq D] : DecidableEq (FinNonempty D) := fun A B =>
  decidable_of_iff (A.val = B.val) ⟨fun h => FinNonempty.ext h, fun h => congrArg val h⟩

/-- Definitional characterization of membership in `FinNonempty D`. -/
theorem mem_iff {x : D} {A : FinNonempty D} : x ∈ A ↔ x ∈ A.val := Iff.rfl

/-- Extensionality by element membership for `FinNonempty D`. -/
theorem ext_mem {A B : FinNonempty D} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  FinNonempty.ext (Finset.ext h)

/-- Every `FinNonempty D` contains at least one element. -/
theorem exists_mem (A : FinNonempty D) : ∃ x : D, x ∈ A := A.nonempty

/-- Singleton nonempty finite subset `{x}`. -/
def singleton (x : D) : FinNonempty D :=
  ⟨{x}, Finset.singleton_nonempty x⟩

/-- Membership in a singleton `FinNonempty D`. -/
@[simp] theorem mem_singleton {x y : D} : y ∈ singleton x ↔ y = x :=
  Finset.mem_singleton

/-- The underlying `Finset` of a singleton. -/
@[simp] theorem val_singleton (x : D) : (singleton x).val = {x} := rfl

/-- Binary union of two nonempty finite subsets. -/
def union [DecidableEq D] (A B : FinNonempty D) : FinNonempty D :=
  ⟨A.val ∪ B.val, A.nonempty.mono Finset.subset_union_left⟩

/-- Membership in a binary union of `FinNonempty D`. -/
@[simp] theorem mem_union [DecidableEq D] {x : D} {A B : FinNonempty D} :
    x ∈ union A B ↔ x ∈ A ∨ x ∈ B :=
  Finset.mem_union

/-- The underlying `Finset` of a binary union. -/
@[simp] theorem val_union [DecidableEq D] (A B : FinNonempty D) :
    (union A B).val = A.val ∪ B.val := rfl

/-- Binary union is commutative on `FinNonempty D`. -/
theorem union_comm [DecidableEq D] (A B : FinNonempty D) : union A B = union B A :=
  FinNonempty.ext (Finset.union_comm A.val B.val)

/-- Binary union is associative on `FinNonempty D`. -/
theorem union_assoc [DecidableEq D] (A B C : FinNonempty D) :
    union (union A B) C = union A (union B C) :=
  FinNonempty.ext (Finset.union_assoc A.val B.val C.val)

/-- Binary union is idempotent on `FinNonempty D`. -/
theorem union_idem [DecidableEq D] (A : FinNonempty D) : union A A = A :=
  FinNonempty.ext (Finset.union_idempotent A.val)

/-- Image of a nonempty finite subset under a function `f : D → E`. -/
def map [DecidableEq E] (f : D → E) (A : FinNonempty D) : FinNonempty E :=
  ⟨A.val.image f, A.nonempty.image f⟩

/-- Membership in an image `FinNonempty.map`. -/
@[simp] theorem mem_map [DecidableEq E] {f : D → E} {A : FinNonempty D} {y : E} :
    y ∈ map f A ↔ ∃ x ∈ A, f x = y :=
  Finset.mem_image

/-- Kleisli `biUnion` extension on nonempty finite subsets. -/
def bind [DecidableEq E] (A : FinNonempty D) (f : D → FinNonempty E) : FinNonempty E :=
  ⟨A.val.biUnion (fun x => (f x).val), by
    rcases A.nonempty with ⟨x, hx⟩
    rcases (f x).nonempty with ⟨y, hy⟩
    exact ⟨y, Finset.mem_biUnion.mpr ⟨x, hx, hy⟩⟩⟩

/-- Membership in `FinNonempty.bind`. -/
@[simp] theorem mem_bind [DecidableEq E] {A : FinNonempty D} {f : D → FinNonempty E} {y : E} :
    y ∈ bind A f ↔ ∃ x ∈ A, y ∈ f x :=
  Finset.mem_biUnion

/-- Construct a `FinNonempty D` from a head element and a tail list. -/
def ofList [DecidableEq D] (x : D) (xs : List D) : FinNonempty D :=
  ⟨(x :: xs).toFinset, ⟨x, by simp⟩⟩

/-- Membership in `FinNonempty.ofList`. -/
@[simp] theorem mem_ofList [DecidableEq D] {x y : D} {xs : List D} :
    y ∈ ofList x xs ↔ y = x ∨ y ∈ xs := by
  simp [ofList, mem_iff]

/-- Construct a `FinNonempty D` from a two-element pair `{x, y}`. -/
def pair [DecidableEq D] (x y : D) : FinNonempty D :=
  union (singleton x) (singleton y)

/-- Membership in `FinNonempty.pair`. -/
@[simp] theorem mem_pair [DecidableEq D] {x y z : D} :
    z ∈ pair x y ↔ z = x ∨ z = y := by
  simp [pair]

/-- Cardinality of the underlying finite set. -/
def card (A : FinNonempty D) : ℕ := A.val.card

/-- Every `FinNonempty D` has positive cardinality. -/
theorem card_pos (A : FinNonempty D) : 0 < A.card :=
  Finset.Nonempty.card_pos A.nonempty

/-- `FinNonempty D` is finite whenever `D` is finite. -/
instance [Fintype D] : Fintype (FinNonempty D) :=
  Fintype.ofEquiv {s : Finset D // s.Nonempty}
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun A => ⟨A.val, A.nonempty⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end FinNonempty

/-! ## Section 2: ω-Chains, Compactness, Scott-Continuity, and Finite-Chain Posets -/

section OmegaCPO

variable {D E : Type*}

/-- An ascending ω-chain `c 0 ≤ c 1 ≤ c 2 ≤ ...` in a preorder `D`. -/
def IsOmegaChain [Preorder D] (c : ℕ → D) : Prop :=
  ∀ n : ℕ, c n ≤ c (n + 1)

/-- Monotonicity of an ω-chain across arbitrary indices `m ≤ n`. -/
theorem IsOmegaChain.mono [Preorder D] {c : ℕ → D} (hc : IsOmegaChain c) : Monotone c :=
  monotone_nat_of_le_succ hc

/-- `x` is the least upper bound of a set `S ⊆ D`. -/
def IsSetLub [Preorder D] (S : Set D) (x : D) : Prop :=
  (∀ s ∈ S, s ≤ x) ∧ ∀ y, (∀ s ∈ S, s ≤ y) → x ≤ y

/-- `x` is the least upper bound of an ω-chain `c : ℕ → D`. -/
def IsChainLub [Preorder D] (c : ℕ → D) (x : D) : Prop :=
  (∀ n : ℕ, c n ≤ x) ∧ ∀ y, (∀ n : ℕ, c n ≤ y) → x ≤ y

/-- `IsChainLub` is equivalent to `IsSetLub (Set.range c)`. -/
theorem isChainLub_iff_isSetLub [Preorder D] {c : ℕ → D} {x : D} :
    IsChainLub c x ↔ IsSetLub (Set.range c) x := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact h1 n
    · intro y hy; exact h2 y (fun n => hy (c n) ⟨n, rfl⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun n => h1 (c n) ⟨n, rfl⟩, fun y hy => h2 y ?_⟩
    rintro _ ⟨n, rfl⟩; exact hy n

/-- In a partial order, least upper bounds of ω-chains are unique. -/
theorem IsChainLub.unique [PartialOrder D] {c : ℕ → D} {x y : D}
    (hx : IsChainLub c x) (hy : IsChainLub c y) : x = y :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- A sequence `c : ℕ → D` is eventually constant if it stabilizes from some index `N` onward. -/
def IsEventuallyConstant (c : ℕ → D) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, c n = c N

/-- A partial order has finite ascending chains (ACC) if every ω-chain is eventually constant. -/
def HasFiniteChains (D : Type*) [PartialOrder D] : Prop :=
  ∀ c : ℕ → D, IsOmegaChain c → IsEventuallyConstant c

/-- Compactness (finiteness) of an element `k : D` with respect to ω-chains: whenever `k` lies
below the lub of an ω-chain, `k` already lies below some finite stage `c n`. -/
def IsCompact [Preorder D] (k : D) : Prop :=
  ∀ (c : ℕ → D), IsOmegaChain c → ∀ x, IsChainLub c x → k ≤ x → ∃ n, k ≤ c n

/-- Scott-continuity of a function `f : D → E` on ω-chains: `f` is monotone and preserves all
existing ω-chain least upper bounds. -/
def IsScottContinuous [Preorder D] [Preorder E] (f : D → E) : Prop :=
  Monotone f ∧
    ∀ (c : ℕ → D), IsOmegaChain c → ∀ x, IsChainLub c x → IsChainLub (fun n => f (c n)) (f x)

/-- An eventually constant ω-chain has its stabilization value `c N` as least upper bound. -/
theorem isChainLub_of_eventuallyConstant [PartialOrder D] {c : ℕ → D} (hc : IsOmegaChain c)
    {N : ℕ} (hN : ∀ n ≥ N, c n = c N) : IsChainLub c (c N) := by
  refine ⟨fun n => ?_, fun y hy => hy N⟩
  by_cases h : n ≤ N
  · exact hc.mono h
  · rw [hN n (Nat.le_of_not_ge h)]

/-- In a finite-chain poset, every ω-chain admits a least upper bound. -/
theorem exists_chainLub_of_hasFiniteChains [PartialOrder D] (hfin : HasFiniteChains D)
    {c : ℕ → D} (hc : IsOmegaChain c) : ∃ x, IsChainLub c x := by
  rcases hfin c hc with ⟨N, hN⟩
  exact ⟨c N, isChainLub_of_eventuallyConstant hc hN⟩

/-- In a finite-chain poset, every element is compact. -/
theorem isCompact_of_hasFiniteChains [PartialOrder D] (hfin : HasFiniteChains D) (k : D) :
    IsCompact k := by
  intro c hc x hx hkx
  rcases hfin c hc with ⟨N, hN⟩
  have hEq : x = c N := hx.unique (isChainLub_of_eventuallyConstant hc hN)
  exact ⟨N, hEq ▸ hkx⟩

/-- On a finite-chain poset, every monotone map is automatically Scott-continuous. -/
theorem isScottContinuous_of_hasFiniteChains [PartialOrder D] [PartialOrder E]
    (hfin : HasFiniteChains D) {f : D → E} (hf : Monotone f) : IsScottContinuous f := by
  refine ⟨hf, fun c hc x hx => ?_⟩
  rcases hfin c hc with ⟨N, hN⟩
  have hEq : x = c N := hx.unique (isChainLub_of_eventuallyConstant hc hN)
  rw [hEq]
  refine ⟨fun n => hf ((isChainLub_of_eventuallyConstant hc hN).1 n), fun y hy => hy N⟩

/-- Helper lemma: an ω-chain in a partial order that never stabilizes has infinitely many
strict jumps, hence produces an injective subsequence of arbitrary length. -/
private theorem strictly_increasing_of_not_eventuallyConstant [PartialOrder D] {c : ℕ → D}
    (hc : IsOmegaChain c) (hne : ¬ IsEventuallyConstant c) :
    ∃ φ : ℕ → ℕ, ∀ k, c (φ k) < c (φ (k + 1)) := by
  have hstep : ∀ m : ℕ, ∃ n, m ≤ n ∧ c m < c n := by
    intro m
    by_contra h
    push Not at h
    apply hne
    refine ⟨m, fun n hmn => ?_⟩
    have hle : c m ≤ c n := hc.mono hmn
    by_contra hneq
    exact h n hmn (lt_of_le_of_ne hle (Ne.symm hneq))
  choose next _ hnext_lt using hstep
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ ih => next ih)
  exact ⟨φ, fun k => hnext_lt (φ k)⟩

/-- Every finite partial order satisfies `HasFiniteChains` (all ascending ω-chains stabilize). -/
theorem hasFiniteChains_of_fintype (D : Type*) [PartialOrder D] [Fintype D] :
    HasFiniteChains D := by
  intro c hc
  by_contra hne
  rcases strictly_increasing_of_not_eventuallyConstant hc hne with ⟨φ, hφ⟩
  have hstrict : StrictMono (fun k => c (φ k)) := strictMono_nat_of_lt_succ hφ
  have hinj : Function.Injective (fun k : Fin (Fintype.card D + 1) => c (φ k.val)) := by
    intro a b hab
    exact Fin.ext (hstrict.injective hab)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

end OmegaCPO

/-! ## Section 3: The Three Classical Powerdomain Preorders -/

section Preorders

variable {D : Type*} [Preorder D]

/-- **Hoare (Lower / Angelic) Preorder** on nonempty finite subsets:
`A ≤_H B` iff every element of `A` is approximated above by some element of `B`. -/
def HoareLE (A B : FinNonempty D) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, a ≤ b

/-- **Smyth (Upper / Demonic) Preorder** on nonempty finite subsets:
`A ≤_S B` iff every element of `B` is approximated below by some element of `A`. -/
def SmythLE (A B : FinNonempty D) : Prop :=
  ∀ b ∈ B, ∃ a ∈ A, a ≤ b

/-- **Egli–Milner (Convex / Plotkin) Preorder** on nonempty finite subsets:
`A ≤_EM B` iff both `A ≤_H B` and `A ≤_S B` hold simultaneously. -/
def EgliMilnerLE (A B : FinNonempty D) : Prop :=
  HoareLE A B ∧ SmythLE A B

-- Scoped notation `≤_H` for the Hoare (lower/angelic) preorder.
scoped infix:50 " ≤_H " => HoareLE
-- Scoped notation `≤_S` for the Smyth (upper/demonic) preorder.
scoped infix:50 " ≤_S " => SmythLE
-- Scoped notation `≤_EM` for the Egli–Milner (convex/Plotkin) preorder.
scoped infix:50 " ≤_EM " => EgliMilnerLE

/-- `HoareLE` is decidable whenever `≤` on `D` is decidable. -/
instance instDecidableHoareLE [DecidableRel (· ≤ · : D → D → Prop)]
    (A B : FinNonempty D) : Decidable (HoareLE A B) :=
  inferInstanceAs (Decidable (∀ a ∈ A.val, ∃ b ∈ B.val, a ≤ b))

/-- `SmythLE` is decidable whenever `≤` on `D` is decidable. -/
instance instDecidableSmythLE [DecidableRel (· ≤ · : D → D → Prop)]
    (A B : FinNonempty D) : Decidable (SmythLE A B) :=
  inferInstanceAs (Decidable (∀ b ∈ B.val, ∃ a ∈ A.val, a ≤ b))

/-- `EgliMilnerLE` is decidable whenever `≤` on `D` is decidable. -/
instance instDecidableEgliMilnerLE [DecidableRel (· ≤ · : D → D → Prop)]
    (A B : FinNonempty D) : Decidable (EgliMilnerLE A B) :=
  inferInstanceAs (Decidable (HoareLE A B ∧ SmythLE A B))

/-- Reflexivity of the Hoare preorder. -/
theorem hoareLE_refl (A : FinNonempty D) : HoareLE A A :=
  fun a ha => ⟨a, ha, le_rfl⟩

/-- Transitivity of the Hoare preorder. -/
theorem hoareLE_trans {A B C : FinNonempty D} (hAB : HoareLE A B) (hBC : HoareLE B C) :
    HoareLE A C := by
  intro a ha
  rcases hAB a ha with ⟨b, hb, hab⟩
  rcases hBC b hb with ⟨c, hc, hbc⟩
  exact ⟨c, hc, le_trans hab hbc⟩

/-- Reflexivity of the Smyth preorder. -/
theorem smythLE_refl (A : FinNonempty D) : SmythLE A A :=
  fun a ha => ⟨a, ha, le_rfl⟩

/-- Transitivity of the Smyth preorder. -/
theorem smythLE_trans {A B C : FinNonempty D} (hAB : SmythLE A B) (hBC : SmythLE B C) :
    SmythLE A C := by
  intro c hc
  rcases hBC c hc with ⟨b, hb, hbc⟩
  rcases hAB b hb with ⟨a, ha, hab⟩
  exact ⟨a, ha, le_trans hab hbc⟩

/-- Reflexivity of the Egli–Milner preorder. -/
theorem egliMilnerLE_refl (A : FinNonempty D) : EgliMilnerLE A A :=
  ⟨hoareLE_refl A, smythLE_refl A⟩

/-- Transitivity of the Egli–Milner preorder. -/
theorem egliMilnerLE_trans {A B C : FinNonempty D}
    (hAB : EgliMilnerLE A B) (hBC : EgliMilnerLE B C) : EgliMilnerLE A C :=
  ⟨hoareLE_trans hAB.1 hBC.1, smythLE_trans hAB.2 hBC.2⟩

/-- Subset inclusion implies `HoareLE`. -/
theorem hoareLE_of_subset {A B : FinNonempty D} (h : A.val ⊆ B.val) : HoareLE A B :=
  fun a ha => ⟨a, h ha, le_rfl⟩

/-- Reverse subset inclusion implies `SmythLE`. -/
theorem smythLE_of_superset {A B : FinNonempty D} (h : B.val ⊆ A.val) : SmythLE A B :=
  fun b hb => ⟨b, h hb, le_rfl⟩

/-- `HoareLE` on singletons reduces to `≤` on `D`. -/
@[simp] theorem hoareLE_singleton_iff {x y : D} :
    HoareLE (FinNonempty.singleton x) (FinNonempty.singleton y) ↔ x ≤ y := by
  constructor
  · intro h
    rcases h x (by simp) with ⟨b, hb, hxb⟩
    simp only [FinNonempty.mem_singleton] at hb
    exact hb ▸ hxb
  · intro h a ha
    simp only [FinNonempty.mem_singleton] at ha
    exact ⟨y, by simp, ha ▸ h⟩

/-- `SmythLE` on singletons reduces to `≤` on `D`. -/
@[simp] theorem smythLE_singleton_iff {x y : D} :
    SmythLE (FinNonempty.singleton x) (FinNonempty.singleton y) ↔ x ≤ y := by
  constructor
  · intro h
    rcases h y (by simp) with ⟨a, ha, hay⟩
    simp only [FinNonempty.mem_singleton] at ha
    exact ha ▸ hay
  · intro h b hb
    simp only [FinNonempty.mem_singleton] at hb
    exact ⟨x, by simp, hb ▸ h⟩

/-- `EgliMilnerLE` on singletons reduces to `≤` on `D`. -/
@[simp] theorem egliMilnerLE_singleton_iff {x y : D} :
    EgliMilnerLE (FinNonempty.singleton x) (FinNonempty.singleton y) ↔ x ≤ y := by
  simp [EgliMilnerLE]

/-- `{⊥}` is least for `HoareLE` whenever `D` has a bottom element. -/
theorem hoareLE_bot [OrderBot D] (A : FinNonempty D) :
    HoareLE (FinNonempty.singleton ⊥) A := by
  intro a ha
  simp only [FinNonempty.mem_singleton] at ha
  rcases A.nonempty with ⟨b, hb⟩
  exact ⟨b, hb, ha ▸ bot_le⟩

/-- `{⊥}` is least for `SmythLE` whenever `D` has a bottom element. -/
theorem smythLE_bot [OrderBot D] (A : FinNonempty D) :
    SmythLE (FinNonempty.singleton ⊥) A :=
  fun _ _ => ⟨⊥, by simp, bot_le⟩

/-- `{⊥}` is least for `EgliMilnerLE` whenever `D` has a bottom element. -/
theorem egliMilnerLE_bot [OrderBot D] (A : FinNonempty D) :
    EgliMilnerLE (FinNonempty.singleton ⊥) A :=
  ⟨hoareLE_bot A, smythLE_bot A⟩

/-- Hoare equivalence: mutual Hoare approximation `A ≤_H B ∧ B ≤_H A`. -/
def HoareEquiv (A B : FinNonempty D) : Prop :=
  HoareLE A B ∧ HoareLE B A

/-- Smyth equivalence: mutual Smyth approximation `A ≤_S B ∧ B ≤_S A`. -/
def SmythEquiv (A B : FinNonempty D) : Prop :=
  SmythLE A B ∧ SmythLE B A

/-- Egli–Milner equivalence: mutual Egli–Milner approximation `A ≤_EM B ∧ B ≤_EM A`. -/
def EgliMilnerEquiv (A B : FinNonempty D) : Prop :=
  EgliMilnerLE A B ∧ EgliMilnerLE B A

-- Scoped notation `≈_H` for Hoare equivalence.
scoped infix:50 " ≈_H " => HoareEquiv
-- Scoped notation `≈_S` for Smyth equivalence.
scoped infix:50 " ≈_S " => SmythEquiv
-- Scoped notation `≈_EM` for Egli–Milner equivalence.
scoped infix:50 " ≈_EM " => EgliMilnerEquiv

/-- The Hoare equivalence relation as a `Setoid` on `FinNonempty D`. -/
def hoareSetoid (D : Type*) [Preorder D] : Setoid (FinNonempty D) where
  r := HoareEquiv
  iseqv :=
    ⟨fun A => ⟨hoareLE_refl A, hoareLE_refl A⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h₁ h₂ => ⟨hoareLE_trans h₁.1 h₂.1, hoareLE_trans h₂.2 h₁.2⟩⟩

/-- The Smyth equivalence relation as a `Setoid` on `FinNonempty D`. -/
def smythSetoid (D : Type*) [Preorder D] : Setoid (FinNonempty D) where
  r := SmythEquiv
  iseqv :=
    ⟨fun A => ⟨smythLE_refl A, smythLE_refl A⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h₁ h₂ => ⟨smythLE_trans h₁.1 h₂.1, smythLE_trans h₂.2 h₁.2⟩⟩

/-- The Egli–Milner equivalence relation as a `Setoid` on `FinNonempty D`. -/
def egliMilnerSetoid (D : Type*) [Preorder D] : Setoid (FinNonempty D) where
  r := EgliMilnerEquiv
  iseqv :=
    ⟨fun A => ⟨egliMilnerLE_refl A, egliMilnerLE_refl A⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h₁ h₂ => ⟨egliMilnerLE_trans h₁.1 h₂.1, egliMilnerLE_trans h₂.2 h₁.2⟩⟩

end Preorders

/-! ## Section 4: Antisymmetrization Quotients (`HoarePD`, `SmythPD`, `PlotkinPD`) -/

/-- The **Hoare (lower / angelic) finite powerdomain** over a preorder `D`, defined as the
antisymmetrization quotient of `FinNonempty D` modulo `HoareEquiv`. -/
def HoarePD (D : Type*) [Preorder D] : Type _ :=
  Quotient (hoareSetoid D)

/-- The **Smyth (upper / demonic) finite powerdomain** over a preorder `D`, defined as the
antisymmetrization quotient of `FinNonempty D` modulo `SmythEquiv`. -/
def SmythPD (D : Type*) [Preorder D] : Type _ :=
  Quotient (smythSetoid D)

/-- The **Plotkin (Egli–Milner / convex / erratic) finite powerdomain** over a preorder `D`,
defined as the antisymmetrization quotient of `FinNonempty D` modulo `EgliMilnerEquiv`. -/
def PlotkinPD (D : Type*) [Preorder D] : Type _ :=
  Quotient (egliMilnerSetoid D)

namespace HoarePD

variable {D : Type*} [Preorder D]

/-- Canonical quotient map from nonempty finite subsets into `HoarePD D`. -/
def mk (A : FinNonempty D) : HoarePD D :=
  Quotient.mk (hoareSetoid D) A

/-- Quotients in `HoarePD D` are equal iff their representatives are Hoare-equivalent. -/
theorem mk_eq_iff {A B : FinNonempty D} : mk A = mk B ↔ HoareEquiv A B :=
  Quotient.eq (r := hoareSetoid D)

/-- Induction principle for `HoarePD D`. -/
theorem ind {P : HoarePD D → Prop} (h : ∀ A, P (mk A)) (x : HoarePD D) : P x :=
  Quotient.ind h x

/-- Partial order on `HoarePD D` induced by `HoareLE`. -/
instance : PartialOrder (HoarePD D) where
  le := Quotient.lift₂ HoareLE (fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun h => hoareLE_trans h₁.2 (hoareLE_trans h h₂.1),
             fun h => hoareLE_trans h₁.1 (hoareLE_trans h h₂.2)⟩)
  le_refl := Quotient.ind hoareLE_refl
  le_trans := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ => hoareLE_trans)))
  le_antisymm := Quotient.ind (fun _ => Quotient.ind (fun _ h₁ h₂ =>
    Quotient.sound ⟨h₁, h₂⟩))

/-- Characterization of `≤` on `HoarePD.mk`. -/
@[simp] theorem mk_le_mk_iff {A B : FinNonempty D} : mk A ≤ mk B ↔ HoareLE A B := Iff.rfl

/-- Decidable ordering on `HoarePD D` when `≤` on `D` is decidable. -/
instance instDecidableLE [DecidableRel (· ≤ · : D → D → Prop)] :
    DecidableRel (· ≤ · : HoarePD D → HoarePD D → Prop) := fun x y =>
  Quotient.recOnSubsingleton₂ x y (fun A B => instDecidableHoareLE A B)

/-- Decidable equality on `HoarePD D` via antisymmetry when `≤` on `D` is decidable. -/
instance instDecidableEq [DecidableRel (· ≤ · : D → D → Prop)] : DecidableEq (HoarePD D) :=
  fun x y => decidable_of_iff (x ≤ y ∧ y ≤ x)
    ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Bottom element `⊥ = mk {⊥}` in `HoarePD D` when `D` has a bottom element. -/
instance [OrderBot D] : OrderBot (HoarePD D) where
  bot := mk (FinNonempty.singleton ⊥)
  bot_le := Quotient.ind hoareLE_bot

/-- Definitional formula for `⊥` in `HoarePD D`. -/
theorem bot_eq [OrderBot D] : (⊥ : HoarePD D) = mk (FinNonempty.singleton ⊥) := rfl

/-- `HoarePD D` is finite whenever `D` is finite. -/
instance [Fintype D] [DecidableRel (· ≤ · : D → D → Prop)] : Fintype (HoarePD D) :=
  Fintype.ofSurjective mk (fun x => Quotient.inductionOn x (fun A => ⟨A, rfl⟩))

end HoarePD

namespace SmythPD

variable {D : Type*} [Preorder D]

/-- Canonical quotient map from nonempty finite subsets into `SmythPD D`. -/
def mk (A : FinNonempty D) : SmythPD D :=
  Quotient.mk (smythSetoid D) A

/-- Quotients in `SmythPD D` are equal iff their representatives are Smyth-equivalent. -/
theorem mk_eq_iff {A B : FinNonempty D} : mk A = mk B ↔ SmythEquiv A B :=
  Quotient.eq (r := smythSetoid D)

/-- Induction principle for `SmythPD D`. -/
theorem ind {P : SmythPD D → Prop} (h : ∀ A, P (mk A)) (x : SmythPD D) : P x :=
  Quotient.ind h x

/-- Partial order on `SmythPD D` induced by `SmythLE`. -/
instance : PartialOrder (SmythPD D) where
  le := Quotient.lift₂ SmythLE (fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun h => smythLE_trans h₁.2 (smythLE_trans h h₂.1),
             fun h => smythLE_trans h₁.1 (smythLE_trans h h₂.2)⟩)
  le_refl := Quotient.ind smythLE_refl
  le_trans := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ => smythLE_trans)))
  le_antisymm := Quotient.ind (fun _ => Quotient.ind (fun _ h₁ h₂ =>
    Quotient.sound ⟨h₁, h₂⟩))

/-- Characterization of `≤` on `SmythPD.mk`. -/
@[simp] theorem mk_le_mk_iff {A B : FinNonempty D} : mk A ≤ mk B ↔ SmythLE A B := Iff.rfl

/-- Decidable ordering on `SmythPD D` when `≤` on `D` is decidable. -/
instance instDecidableLE [DecidableRel (· ≤ · : D → D → Prop)] :
    DecidableRel (· ≤ · : SmythPD D → SmythPD D → Prop) := fun x y =>
  Quotient.recOnSubsingleton₂ x y (fun A B => instDecidableSmythLE A B)

/-- Decidable equality on `SmythPD D` via antisymmetry when `≤` on `D` is decidable. -/
instance instDecidableEq [DecidableRel (· ≤ · : D → D → Prop)] : DecidableEq (SmythPD D) :=
  fun x y => decidable_of_iff (x ≤ y ∧ y ≤ x)
    ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Bottom element `⊥ = mk {⊥}` in `SmythPD D` when `D` has a bottom element. -/
instance [OrderBot D] : OrderBot (SmythPD D) where
  bot := mk (FinNonempty.singleton ⊥)
  bot_le := Quotient.ind smythLE_bot

/-- Definitional formula for `⊥` in `SmythPD D`. -/
theorem bot_eq [OrderBot D] : (⊥ : SmythPD D) = mk (FinNonempty.singleton ⊥) := rfl

/-- `SmythPD D` is finite whenever `D` is finite. -/
instance [Fintype D] [DecidableRel (· ≤ · : D → D → Prop)] : Fintype (SmythPD D) :=
  Fintype.ofSurjective mk (fun x => Quotient.inductionOn x (fun A => ⟨A, rfl⟩))

end SmythPD

namespace PlotkinPD

variable {D : Type*} [Preorder D]

/-- Canonical quotient map from nonempty finite subsets into `PlotkinPD D`. -/
def mk (A : FinNonempty D) : PlotkinPD D :=
  Quotient.mk (egliMilnerSetoid D) A

/-- Quotients in `PlotkinPD D` are equal iff their representatives are Egli–Milner equivalent. -/
theorem mk_eq_iff {A B : FinNonempty D} : mk A = mk B ↔ EgliMilnerEquiv A B :=
  Quotient.eq (r := egliMilnerSetoid D)

/-- Induction principle for `PlotkinPD D`. -/
theorem ind {P : PlotkinPD D → Prop} (h : ∀ A, P (mk A)) (x : PlotkinPD D) : P x :=
  Quotient.ind h x

/-- Partial order on `PlotkinPD D` induced by `EgliMilnerLE`. -/
instance : PartialOrder (PlotkinPD D) where
  le := Quotient.lift₂ EgliMilnerLE (fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun h => egliMilnerLE_trans h₁.2 (egliMilnerLE_trans h h₂.1),
             fun h => egliMilnerLE_trans h₁.1 (egliMilnerLE_trans h h₂.2)⟩)
  le_refl := Quotient.ind egliMilnerLE_refl
  le_trans := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ =>
    egliMilnerLE_trans)))
  le_antisymm := Quotient.ind (fun _ => Quotient.ind (fun _ h₁ h₂ =>
    Quotient.sound ⟨h₁, h₂⟩))

/-- Characterization of `≤` on `PlotkinPD.mk`. -/
@[simp] theorem mk_le_mk_iff {A B : FinNonempty D} : mk A ≤ mk B ↔ EgliMilnerLE A B := Iff.rfl

/-- Decidable ordering on `PlotkinPD D` when `≤` on `D` is decidable. -/
instance instDecidableLE [DecidableRel (· ≤ · : D → D → Prop)] :
    DecidableRel (· ≤ · : PlotkinPD D → PlotkinPD D → Prop) := fun x y =>
  Quotient.recOnSubsingleton₂ x y (fun A B => instDecidableEgliMilnerLE A B)

/-- Decidable equality on `PlotkinPD D` via antisymmetry when `≤` on `D` is decidable. -/
instance instDecidableEq [DecidableRel (· ≤ · : D → D → Prop)] : DecidableEq (PlotkinPD D) :=
  fun x y => decidable_of_iff (x ≤ y ∧ y ≤ x)
    ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Bottom element `⊥ = mk {⊥}` in `PlotkinPD D` when `D` has a bottom element. -/
instance [OrderBot D] : OrderBot (PlotkinPD D) where
  bot := mk (FinNonempty.singleton ⊥)
  bot_le := Quotient.ind egliMilnerLE_bot

/-- Definitional formula for `⊥` in `PlotkinPD D`. -/
theorem bot_eq [OrderBot D] : (⊥ : PlotkinPD D) = mk (FinNonempty.singleton ⊥) := rfl

/-- `PlotkinPD D` is finite whenever `D` is finite. -/
instance [Fintype D] [DecidableRel (· ≤ · : D → D → Prop)] : Fintype (PlotkinPD D) :=
  Fintype.ofSurjective mk (fun x => Quotient.inductionOn x (fun A => ⟨A, rfl⟩))

end PlotkinPD

/-! ### Canonical Projections from `PlotkinPD` to `HoarePD` and `SmythPD` -/

section Projections

variable {D : Type*} [Preorder D]

/-- Canonical order-preserving surjection `PlotkinPD D →o HoarePD D`. -/
def plotkinToHoare : PlotkinPD D →o HoarePD D where
  toFun := Quotient.lift HoarePD.mk (fun _ _ h => Quotient.sound ⟨h.1.1, h.2.1⟩)
  monotone' := Quotient.ind (fun _ => Quotient.ind (fun _ h => h.1))

/-- Action of `plotkinToHoare` on quotient representatives. -/
@[simp] theorem plotkinToHoare_mk (A : FinNonempty D) :
    plotkinToHoare (PlotkinPD.mk A) = HoarePD.mk A := rfl

/-- `plotkinToHoare` is surjective. -/
theorem plotkinToHoare_surjective : Function.Surjective (plotkinToHoare (D := D)) :=
  Quotient.ind (fun A => ⟨PlotkinPD.mk A, rfl⟩)

/-- Canonical order-preserving surjection `PlotkinPD D →o SmythPD D`. -/
def plotkinToSmyth : PlotkinPD D →o SmythPD D where
  toFun := Quotient.lift SmythPD.mk (fun _ _ h => Quotient.sound ⟨h.1.2, h.2.2⟩)
  monotone' := Quotient.ind (fun _ => Quotient.ind (fun _ h => h.2))

/-- Action of `plotkinToSmyth` on quotient representatives. -/
@[simp] theorem plotkinToSmyth_mk (A : FinNonempty D) :
    plotkinToSmyth (PlotkinPD.mk A) = SmythPD.mk A := rfl

/-- `plotkinToSmyth` is surjective. -/
theorem plotkinToSmyth_surjective : Function.Surjective (plotkinToSmyth (D := D)) :=
  Quotient.ind (fun A => ⟨PlotkinPD.mk A, rfl⟩)

/-- **Product-Order Reflection:** `PlotkinPD D` order-embeds into `HoarePD D × SmythPD D` via
`(plotkinToHoare, plotkinToSmyth)`. -/
theorem plotkinPD_le_iff_hoare_smyth {x y : PlotkinPD D} :
    x ≤ y ↔ plotkinToHoare x ≤ plotkinToHoare y ∧ plotkinToSmyth x ≤ plotkinToSmyth y := by
  induction x using PlotkinPD.ind with
  | h A =>
    induction y using PlotkinPD.ind with
    | h B => rfl

/-- Equality in `PlotkinPD D` is jointly determined by its Hoare and Smyth projections. -/
theorem plotkinPD_eq_iff_hoare_smyth {x y : PlotkinPD D} :
    x = y ↔ plotkinToHoare x = plotkinToHoare y ∧ plotkinToSmyth x = plotkinToSmyth y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hH, hS⟩
    exact le_antisymm
      (plotkinPD_le_iff_hoare_smyth.mpr ⟨le_of_eq hH, le_of_eq hS⟩)
      (plotkinPD_le_iff_hoare_smyth.mpr ⟨le_of_eq hH.symm, le_of_eq hS.symm⟩)

/-- Singleton order-embedding `D ↪o HoarePD D` on any partial order `D`. -/
def hoareSingletonEmb {D : Type*} [PartialOrder D] : D ↪o HoarePD D where
  toFun x := HoarePD.mk (FinNonempty.singleton x)
  inj' x y h := by
    have hle : x ≤ y := hoareLE_singleton_iff.mp (HoarePD.mk_le_mk_iff.mp (le_of_eq h))
    have hge : y ≤ x := hoareLE_singleton_iff.mp (HoarePD.mk_le_mk_iff.mp (le_of_eq h.symm))
    exact le_antisymm hle hge
  map_rel_iff' := by
    intro x y
    exact hoareLE_singleton_iff

/-- Singleton order-embedding `D ↪o SmythPD D` on any partial order `D`. -/
def smythSingletonEmb {D : Type*} [PartialOrder D] : D ↪o SmythPD D where
  toFun x := SmythPD.mk (FinNonempty.singleton x)
  inj' x y h := by
    have hle : x ≤ y := smythLE_singleton_iff.mp (SmythPD.mk_le_mk_iff.mp (le_of_eq h))
    have hge : y ≤ x := smythLE_singleton_iff.mp (SmythPD.mk_le_mk_iff.mp (le_of_eq h.symm))
    exact le_antisymm hle hge
  map_rel_iff' := by
    intro x y
    exact smythLE_singleton_iff

/-- Singleton order-embedding `D ↪o PlotkinPD D` on any partial order `D`. -/
def plotkinSingletonEmb {D : Type*} [PartialOrder D] : D ↪o PlotkinPD D where
  toFun x := PlotkinPD.mk (FinNonempty.singleton x)
  inj' x y h := by
    have hle : x ≤ y := egliMilnerLE_singleton_iff.mp (PlotkinPD.mk_le_mk_iff.mp (le_of_eq h))
    have hge : y ≤ x := egliMilnerLE_singleton_iff.mp (PlotkinPD.mk_le_mk_iff.mp (le_of_eq h.symm))
    exact le_antisymm hle hge
  map_rel_iff' := by
    intro x y
    exact egliMilnerLE_singleton_iff

end Projections

/-! ## Section 5: Canonical Closures (`↓A`, `↑A`, `↓A ∩ ↑A`) and Exact Equivalences -/

section Closures

variable {D : Type*} [Preorder D]

/-- Downward closure `↓A = {x | ∃ a ∈ A, x ≤ a}` of a nonempty finite subset `A`. -/
def downClosure (A : FinNonempty D) : Set D :=
  {x : D | ∃ a ∈ A, x ≤ a}

/-- Upward closure `↑A = {x | ∃ a ∈ A, a ≤ x}` of a nonempty finite subset `A`. -/
def upClosure (A : FinNonempty D) : Set D :=
  {x : D | ∃ a ∈ A, a ≤ x}

/-- Order-convex hull `↓A ∩ ↑A` of a nonempty finite subset `A`. -/
def convexHull (A : FinNonempty D) : Set D :=
  downClosure A ∩ upClosure A

/-- Characterization of membership in `downClosure A`. -/
@[simp] theorem mem_downClosure {A : FinNonempty D} {x : D} :
    x ∈ downClosure A ↔ ∃ a ∈ A, x ≤ a := Iff.rfl

/-- Characterization of membership in `upClosure A`. -/
@[simp] theorem mem_upClosure {A : FinNonempty D} {x : D} :
    x ∈ upClosure A ↔ ∃ a ∈ A, a ≤ x := Iff.rfl

/-- Characterization of membership in `convexHull A`. -/
@[simp] theorem mem_convexHull {A : FinNonempty D} {x : D} :
    x ∈ convexHull A ↔ (∃ a ∈ A, x ≤ a) ∧ (∃ b ∈ A, b ≤ x) := Iff.rfl

/-- Every element of `A` belongs to `downClosure A`. -/
theorem mem_downClosure_of_mem {A : FinNonempty D} {a : D} (ha : a ∈ A) :
    a ∈ downClosure A :=
  ⟨a, ha, le_rfl⟩

/-- Every element of `A` belongs to `upClosure A`. -/
theorem mem_upClosure_of_mem {A : FinNonempty D} {a : D} (ha : a ∈ A) :
    a ∈ upClosure A :=
  ⟨a, ha, le_rfl⟩

/-- Every element of `A` belongs to `convexHull A`. -/
theorem mem_convexHull_of_mem {A : FinNonempty D} {a : D} (ha : a ∈ A) :
    a ∈ convexHull A :=
  ⟨mem_downClosure_of_mem ha, mem_upClosure_of_mem ha⟩

/-- `downClosure A` is a downward-closed (lower) set in `D`. -/
theorem isLowerSet_downClosure (A : FinNonempty D) : IsLowerSet (downClosure A) := by
  rintro x y hyx ⟨a, ha, hxa⟩
  exact ⟨a, ha, le_trans hyx hxa⟩

/-- `upClosure A` is an upward-closed (upper) set in `D`. -/
theorem isUpperSet_upClosure (A : FinNonempty D) : IsUpperSet (upClosure A) := by
  rintro x y hxy ⟨a, ha, hax⟩
  exact ⟨a, ha, le_trans hax hxy⟩

/-- `convexHull A` is order-convex: if `x, z ∈ convexHull A` and `x ≤ y ≤ z`, then
`y ∈ convexHull A`. -/
theorem convexHull_order_convex {A : FinNonempty D} {x y z : D}
    (hx : x ∈ convexHull A) (hz : z ∈ convexHull A) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ convexHull A :=
  ⟨isLowerSet_downClosure A hyz hz.1, isUpperSet_upClosure A hxy hx.2⟩

/-- **Hoare–Closure Equivalence:** `A ≤_H B` iff `↓A ⊆ ↓B`. -/
theorem hoareLE_iff_downClosure_subset {A B : FinNonempty D} :
    HoareLE A B ↔ downClosure A ⊆ downClosure B := by
  constructor
  · rintro hAB x ⟨a, ha, hxa⟩
    rcases hAB a ha with ⟨b, hb, hab⟩
    exact ⟨b, hb, le_trans hxa hab⟩
  · intro hSub a ha
    exact hSub (mem_downClosure_of_mem ha)

/-- Hoare equivalence coincides with equality of downward closures: `A ≈_H B ↔ ↓A = ↓B`. -/
theorem hoareEquiv_iff_downClosure_eq {A B : FinNonempty D} :
    HoareEquiv A B ↔ downClosure A = downClosure B := by
  rw [HoareEquiv, hoareLE_iff_downClosure_subset, hoareLE_iff_downClosure_subset,
    Set.Subset.antisymm_iff]

/-- **Smyth–Closure Equivalence:** `A ≤_S B` iff `↑B ⊆ ↑A` (reverse inclusion of upper sets). -/
theorem smythLE_iff_upClosure_superset {A B : FinNonempty D} :
    SmythLE A B ↔ upClosure B ⊆ upClosure A := by
  constructor
  · rintro hAB x ⟨b, hb, hbx⟩
    rcases hAB b hb with ⟨a, ha, hab⟩
    exact ⟨a, ha, le_trans hab hbx⟩
  · intro hSub b hb
    exact hSub (mem_upClosure_of_mem hb)

/-- Smyth equivalence coincides with equality of upward closures: `A ≈_S B ↔ ↑A = ↑B`. -/
theorem smythEquiv_iff_upClosure_eq {A B : FinNonempty D} :
    SmythEquiv A B ↔ upClosure A = upClosure B := by
  rw [SmythEquiv, smythLE_iff_upClosure_superset, smythLE_iff_upClosure_superset,
    Set.Subset.antisymm_iff, and_comm]

/-- **Egli–Milner–Closure Equivalence:** `A ≤_EM B` iff `↓A ⊆ ↓B ∧ ↑B ⊆ ↑A`. -/
theorem egliMilnerLE_iff_closures {A B : FinNonempty D} :
    EgliMilnerLE A B ↔ downClosure A ⊆ downClosure B ∧ upClosure B ⊆ upClosure A := by
  rw [EgliMilnerLE, hoareLE_iff_downClosure_subset, smythLE_iff_upClosure_superset]

/-- **Convex Hull Canonical Normal Form:** Egli–Milner equivalence coincides with equality of
order-convex hulls: `A ≈_EM B ↔ ↓A ∩ ↑A = ↓B ∩ ↑B`. -/
theorem egliMilnerEquiv_iff_convexHull_eq {A B : FinNonempty D} :
    EgliMilnerEquiv A B ↔ convexHull A = convexHull B := by
  constructor
  · rintro ⟨hAB, hBA⟩
    have hDown : downClosure A = downClosure B :=
      hoareEquiv_iff_downClosure_eq.mp ⟨hAB.1, hBA.1⟩
    have hUp : upClosure A = upClosure B :=
      smythEquiv_iff_upClosure_eq.mp ⟨hAB.2, hBA.2⟩
    simp [convexHull, hDown, hUp]
  · intro hEq
    have hAHB : HoareLE A B := fun a ha => by
      have hmem : a ∈ convexHull B := hEq ▸ mem_convexHull_of_mem ha
      exact hmem.1
    have hBSA : SmythLE B A := fun a ha => by
      have hmem : a ∈ convexHull B := hEq ▸ mem_convexHull_of_mem ha
      exact hmem.2
    have hBHA : HoareLE B A := fun b hb => by
      have hmem : b ∈ convexHull A := hEq.symm ▸ mem_convexHull_of_mem hb
      exact hmem.1
    have hASB : SmythLE A B := fun b hb => by
      have hmem : b ∈ convexHull A := hEq.symm ▸ mem_convexHull_of_mem hb
      exact hmem.2
    exact ⟨⟨hAHB, hASB⟩, ⟨hBHA, hBSA⟩⟩

/-- Canonical order-embedding of `HoarePD D` into `(Set D, ⊆)` sending `mk A` to `↓A`. -/
def HoarePD.toDownSet : HoarePD D ↪o Set D where
  toFun := Quotient.lift downClosure (fun _ _ h => hoareEquiv_iff_downClosure_eq.mp h)
  inj' := Quotient.ind (fun _ => Quotient.ind (fun _ h =>
    Quotient.sound (hoareEquiv_iff_downClosure_eq.mpr h)))
  map_rel_iff' := by
    intro x y
    induction x using HoarePD.ind with
    | h A =>
      induction y using HoarePD.ind with
      | h B => exact hoareLE_iff_downClosure_subset.symm

/-- Action of `HoarePD.toDownSet` on quotient representatives. -/
@[simp] theorem HoarePD.toDownSet_mk (A : FinNonempty D) :
    HoarePD.toDownSet (HoarePD.mk A) = downClosure A := rfl

/-- Canonical order-embedding of `SmythPD D` into `(Set D)ᵒᵈ` (reverse inclusion `⊇`) sending
`mk A` to `↑A`. -/
def SmythPD.toUpSet : SmythPD D ↪o (Set D)ᵒᵈ where
  toFun := Quotient.lift (fun A => OrderDual.toDual (upClosure A)) (fun _ _ h =>
    congrArg OrderDual.toDual (smythEquiv_iff_upClosure_eq.mp h))
  inj' := Quotient.ind (fun _ => Quotient.ind (fun _ h =>
    Quotient.sound (smythEquiv_iff_upClosure_eq.mpr (OrderDual.toDual.injective h))))
  map_rel_iff' := by
    intro x y
    induction x using SmythPD.ind with
    | h A =>
      induction y using SmythPD.ind with
      | h B => exact smythLE_iff_upClosure_superset.symm

/-- Action of `SmythPD.toUpSet` on quotient representatives. -/
@[simp] theorem SmythPD.toUpSet_mk (A : FinNonempty D) :
    OrderDual.ofDual (SmythPD.toUpSet (SmythPD.mk A)) = upClosure A := rfl

/-- Canonical normal-form map `PlotkinPD D → Set D` sending `mk A` to its convex hull `↓A ∩ ↑A`. -/
def PlotkinPD.toConvexSet : PlotkinPD D → Set D :=
  Quotient.lift convexHull (fun _ _ h => egliMilnerEquiv_iff_convexHull_eq.mp h)

/-- Action of `PlotkinPD.toConvexSet` on quotient representatives. -/
@[simp] theorem PlotkinPD.toConvexSet_mk (A : FinNonempty D) :
    PlotkinPD.toConvexSet (PlotkinPD.mk A) = convexHull A := rfl

/-- `PlotkinPD.toConvexSet` is injective: every `PlotkinPD` element is uniquely determined by
its order-convex hull `↓A ∩ ↑A`. -/
theorem PlotkinPD.toConvexSet_injective : Function.Injective (PlotkinPD.toConvexSet (D := D)) :=
  Quotient.ind (fun _ => Quotient.ind (fun _ h =>
    Quotient.sound (egliMilnerEquiv_iff_convexHull_eq.mpr h)))

/-- Union commutes with downward closure: `↓(A ∪ B) = ↓A ∪ ↓B`. -/
theorem downClosure_union [DecidableEq D] (A B : FinNonempty D) :
    downClosure (FinNonempty.union A B) = downClosure A ∪ downClosure B := by
  ext x
  simp only [mem_downClosure, FinNonempty.mem_union, Set.mem_union]
  constructor
  · rintro ⟨a, ha | hb, hxa⟩
    · exact Or.inl ⟨a, ha, hxa⟩
    · exact Or.inr ⟨a, hb, hxa⟩
  · rintro (⟨a, ha, hxa⟩ | ⟨b, hb, hxb⟩)
    · exact ⟨a, Or.inl ha, hxa⟩
    · exact ⟨b, Or.inr hb, hxb⟩

/-- Union commutes with upward closure: `↑(A ∪ B) = ↑A ∪ ↑B`. -/
theorem upClosure_union [DecidableEq D] (A B : FinNonempty D) :
    upClosure (FinNonempty.union A B) = upClosure A ∪ upClosure B := by
  ext x
  simp only [mem_upClosure, FinNonempty.mem_union, Set.mem_union]
  constructor
  · rintro ⟨a, ha | hb, hax⟩
    · exact Or.inl ⟨a, ha, hax⟩
    · exact Or.inr ⟨a, hb, hax⟩
  · rintro (⟨a, ha, hax⟩ | ⟨b, hb, hbx⟩)
    · exact ⟨a, Or.inl ha, hax⟩
    · exact ⟨b, Or.inr hb, hbx⟩

end Closures

/-! ## Section 6: Hoare–Smyth Order Duality (`Dᵒᵈ`) -/

section Duality

variable {D : Type*}

/-- Re-tag a nonempty finite subset of `D` as a nonempty finite subset of `Dᵒᵈ`. -/
def FinNonempty.toDual (A : FinNonempty D) : FinNonempty Dᵒᵈ :=
  ⟨A.val.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩, A.nonempty.map⟩

/-- Membership in `FinNonempty.toDual`. -/
@[simp] theorem FinNonempty.mem_toDual {A : FinNonempty D} {x : Dᵒᵈ} :
    x ∈ A.toDual ↔ OrderDual.ofDual x ∈ A := by
  change x ∈ A.val.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩ ↔ OrderDual.ofDual x ∈ A.val
  simp

variable [Preorder D]

/-- **Hoare–Smyth Duality:** The Hoare preorder on `Dᵒᵈ` is the Smyth preorder on `D` with
arguments reversed: `Aᵒᵈ ≤_H Bᵒᵈ ↔ B ≤_S A`. -/
theorem hoareLE_toDual_iff {A B : FinNonempty D} :
    HoareLE A.toDual B.toDual ↔ SmythLE B A := by
  constructor
  · intro h a ha
    rcases h (OrderDual.toDual a) (FinNonempty.mem_toDual.mpr ha) with ⟨b, hb, hab⟩
    exact ⟨OrderDual.ofDual b, FinNonempty.mem_toDual.mp hb, hab⟩
  · intro h a ha
    rcases h (OrderDual.ofDual a) (FinNonempty.mem_toDual.mp ha) with ⟨b, hb, hba⟩
    exact ⟨OrderDual.toDual b, FinNonempty.mem_toDual.mpr hb, hba⟩

/-- **Smyth–Hoare Duality:** The Smyth preorder on `Dᵒᵈ` is the Hoare preorder on `D` with
arguments reversed: `Aᵒᵈ ≤_S Bᵒᵈ ↔ B ≤_H A`. -/
theorem smythLE_toDual_iff {A B : FinNonempty D} :
    SmythLE A.toDual B.toDual ↔ HoareLE B A := by
  constructor
  · intro h b hb
    rcases h (OrderDual.toDual b) (FinNonempty.mem_toDual.mpr hb) with ⟨a, ha, hab⟩
    exact ⟨OrderDual.ofDual a, FinNonempty.mem_toDual.mp ha, hab⟩
  · intro h b hb
    rcases h (OrderDual.ofDual b) (FinNonempty.mem_toDual.mp hb) with ⟨a, ha, hba⟩
    exact ⟨OrderDual.toDual a, FinNonempty.mem_toDual.mpr ha, hba⟩

/-- **Egli–Milner Self-Duality:** Reversing `D` to `Dᵒᵈ` reverses the Egli–Milner preorder:
`Aᵒᵈ ≤_EM Bᵒᵈ ↔ B ≤_EM A`. -/
theorem egliMilnerLE_toDual_iff {A B : FinNonempty D} :
    EgliMilnerLE A.toDual B.toDual ↔ EgliMilnerLE B A := by
  rw [EgliMilnerLE, EgliMilnerLE, hoareLE_toDual_iff, smythLE_toDual_iff, and_comm]

end Duality

end PNP.Smyth78PowerdomainOrderCore
