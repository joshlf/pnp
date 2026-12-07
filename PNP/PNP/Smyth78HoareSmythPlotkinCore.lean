/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Lattice
import PNP.Smyth78PowerdomainOrderCore

/-!
# Flat-Domain Characterizations, Semilattice Laws, and Monadic Structure (Smyth 1978)

Building on `PNP.Smyth78PowerdomainOrderCore`, this module formalizes the operational and
algebraic core of M. B. Smyth's *Power domains* (*Journal of Computer and System Sciences*
**16**(1):23–36, February 1978, `doi:10.1016/0022-0000(78)90048-x`) and Gordon Plotkin's
*A Powerdomain Construction* (*SIAM J. Comput.* **5**(3):452–487, 1976):

1. **Flat Domains (`Flat X := Option X`):**
   - Pointed flat partial order (`none = ⊥`, `some x` pairwise incomparable above `⊥`),
     decidable equality/ordering, finiteness when `X` is finite, and universal finite-chain
     property (`Flat.hasFiniteChains`, holding even when `X` is infinite).
2. **Smyth's Flat-Domain Characterization of Angelic, Demonic, and Erratic Nondeterminism:**
   - **Smyth (Demonic):** `⊥ ∈ A → A ≈_S {⊥}` (`smyth_flat_bot_mem_equiv_bot`) and
     `{⊥} ∪ S ≈_S {⊥}` (`smyth_flat_union_bot_eq_bot`) — possible non-termination collapses the
     entire outcome set to `⊥`; among terminating sets (`⊥ ∉ A, B`), `A ≤_S B ↔ B ⊆ A`.
   - **Hoare (Angelic):** `{⊥} ∪ A ≈_H A` (`hoare_flat_bot_absorbed`) and `{⊥, x} ≈_H {x}`
     (`hoare_flat_pair_bot_val`) — non-terminating branches are absorbed; `A ≤_H B` iff every
     terminating value of `A` belongs to `B`.
   - **Plotkin / Egli–Milner (Erratic):** Exact characterization (`egliMilner_flat_le_iff`)
     showing `⊥ < ⟦{⊥, x}⟧ < ⟦{x}⟧` strictly (`plotkin_flat_pair_strictly_between`).
3. **Nondeterministic Union (`hoareUnion`, `smythUnion`, `plotkinUnion`) & Semilattice Laws:**
   - Well-defined, monotone, idempotent, commutative, and associative binary union on
     `HoarePD D`, `SmythPD D`, and `PlotkinPD D`.
   - Exact algebraic inequalities separating the three powerdomains:
     - **Hoare:** inflationary (`x ≤ hoareUnion x y`) and exact binary join (`SemilatticeSup`),
     - **Smyth:** deflationary (`smythUnion x y ≤ x`) and exact binary meet (`SemilatticeInf`),
     - **Plotkin:** satisfies the convex sandwich `x ≤ y → x ≤ plotkinUnion x y ∧ plotkinUnion x y ≤ y`,
       yet is neither inflationary nor deflationary in general (`plotkin_not_inflationary_flat`,
       `plotkin_not_deflationary_flat`).
4. **Computable Ordered-Semilattice Fold & Monadic Structure (`unit`, `ext`, `map`):**
   - A general computable nonempty finite fold (`finNonemptyFold`) over any commutative,
     associative, idempotent binary operation without requiring a bottom element or
     decidable equality on the target.
   - Computable monadic unit (`hoareUnit`, `smythUnit`, `plotkinUnit`) and Kleisli extension
     (`hoareExt`, `smythExt`, `plotkinExt`) on `HoarePD`, `SmythPD`, and `PlotkinPD`,
     satisfying all three monad laws (left identity, right identity, associativity),
     monotonicity in both arguments, semilattice-homomorphism preservation of union,
     functoriality of `map`, and monad-morphism naturality of `plotkinToHoare` and
     `plotkinToSmyth`.

## Prior Art

The flat-domain characterizations of the Hoare, Smyth, and Plotkin powerdomains and their
monadic semilattice structure are classical results of Plotkin (1976), Smyth (1978), Hennessy
& Plotkin (1979), and Abramsky & Jung (1994 *Domain Theory*). Related mechanizations exist in
Isabelle/HOLCF (Huffman) and Coq/Agda domain-theory libraries; the computable `Option`-padded
`Finset.fold` construction here avoids `Quotient.out` so Kleisli extensions remain directly
kernel-reducible on concrete domains.
-/

namespace PNP.Smyth78HoareSmythPlotkinCore

open PNP.Smyth78PowerdomainOrderCore
open scoped PNP.Smyth78PowerdomainOrderCore

/-! ## Section 1: Flat Domain `Flat X := Option X` -/

/-- The flat domain over a value set `X`, defined as `Option X` where `none` represents
divergence (`⊥`) and `some x` represents a terminating value `x : X`. Defining `Flat` as a
`def` keeps its flat partial order decoupled from any order on `Option X`. -/
def Flat (X : Type*) : Type _ := Option X

namespace Flat

variable {X : Type*}

/-- Bottom (divergent / non-terminating) element of `Flat X`. -/
def bot : Flat X := none

/-- Lift a terminating value `x : X` into the flat domain `Flat X`. -/
def val (x : X) : Flat X := some x

/-- Canonical equivalence identifying `Flat X` with `Option X`. -/
def toOption : Flat X ≃ Option X := Equiv.refl (Option X)

/-- Decidable equality on `Flat X` inherited from `Option X`. -/
instance [DecidableEq X] : DecidableEq (Flat X) :=
  inferInstanceAs (DecidableEq (Option X))

/-- Finiteness of `Flat X` whenever `X` is finite. -/
instance [Fintype X] : Fintype (Flat X) :=
  inferInstanceAs (Fintype (Option X))

/-- Flat information ordering on `Flat X`: `x ≤ y` iff `x = ⊥` or `x = y`. -/
instance : PartialOrder (Flat X) where
  le x y := x = bot ∨ x = y
  le_refl x := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact hyz
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl
    · rcases hyx with rfl | h
      · rfl
      · exact h.symm
    · rfl

/-- Pointed bottom element `⊥ = Flat.bot` on `Flat X`. -/
instance : OrderBot (Flat X) where
  bot := bot
  bot_le _ := Or.inl rfl

/-- Decidable ordering on `Flat X` when `X` has decidable equality. -/
instance [DecidableEq X] : DecidableRel (· ≤ · : Flat X → Flat X → Prop) := fun x y =>
  inferInstanceAs (Decidable (x = bot ∨ x = y))

/-- Definitional identification of `⊥ : Flat X` with `Flat.bot`. -/
theorem bot_eq : (⊥ : Flat X) = bot := rfl

/-- A lifted value `Flat.val x` is never equal to `⊥`. -/
@[simp] theorem val_ne_bot (x : X) : val x ≠ (⊥ : Flat X) :=
  Option.some_ne_none x

/-- `⊥` is never equal to a lifted value `Flat.val x`. -/
@[simp] theorem bot_ne_val (x : X) : (⊥ : Flat X) ≠ val x :=
  (val_ne_bot x).symm

/-- Injectivity of `Flat.val`. -/
@[simp] theorem val_inj {x y : X} : val x = val y ↔ x = y :=
  Option.some_inj

/-- Characterization of `≤` in `Flat X`. -/
theorem le_iff {x y : Flat X} : x ≤ y ↔ x = ⊥ ∨ x = y := Iff.rfl

/-- Nothing lies strictly below `⊥` in `Flat X`: `x ≤ ⊥ ↔ x = ⊥`. -/
@[simp] theorem le_bot_iff {x : Flat X} : x ≤ (⊥ : Flat X) ↔ x = ⊥ :=
  ⟨fun h => h.elim id id, fun h => h ▸ le_rfl⟩

/-- Lifted values are maximal in `Flat X`: `val x ≤ y ↔ y = val x`. -/
@[simp] theorem val_le_iff {x : X} {y : Flat X} : val x ≤ y ↔ y = val x := by
  constructor
  · rintro (h | h)
    · exact absurd h (val_ne_bot x)
    · exact h.symm
  · rintro rfl; exact le_rfl

/-- Every element of `Flat X` is either `⊥` or `Flat.val x`. -/
theorem eq_bot_or_exists_val (u : Flat X) : u = ⊥ ∨ ∃ x : X, u = val x := by
  cases u with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x, rfl⟩

/-- Case split principle for `Flat X`. -/
theorem cases_on {P : Flat X → Prop} (hbot : P ⊥) (hval : ∀ x : X, P (val x)) (u : Flat X) :
    P u := by
  cases u with
  | none => exact hbot
  | some x => exact hval x

/-- Every ascending ω-chain in `Flat X` stabilizes in at most one non-bottom jump, even when
`X` is infinite. -/
theorem hasFiniteChains (X : Type*) : HasFiniteChains (Flat X) := by
  intro c hc
  by_cases hall : ∀ n, c n = ⊥
  · exact ⟨0, fun n _ => by rw [hall n, hall 0]⟩
  · push Not at hall
    rcases hall with ⟨N, hN⟩
    rcases eq_bot_or_exists_val (c N) with hbot | ⟨x, hx⟩
    · exact absurd hbot hN
    · refine ⟨N, fun n hNn => ?_⟩
      have hle : c N ≤ c n := hc.mono hNn
      rw [hx] at hle ⊢
      exact val_le_iff.mp hle

end Flat

/-! ## Section 2: Smyth's Flat-Domain Characterizations (Demonic, Angelic, Erratic) -/

section FlatCharacterizations

variable {X : Type*}

/-- **Smyth (Demonic) Bottom-Collapse:** In `Flat X`, any nonempty finite set containing `⊥`
is Smyth-equivalent to `{⊥}` — possible divergence is catastrophic. -/
theorem smyth_flat_bot_mem_equiv_bot {A : FinNonempty (Flat X)} (hbot : (⊥ : Flat X) ∈ A) :
    A ≈_S FinNonempty.singleton ⊥ := by
  refine ⟨?_, smythLE_bot A⟩
  intro b hb
  simp only [FinNonempty.mem_singleton] at hb
  exact ⟨⊥, hbot, hb ▸ le_rfl⟩

/-- **Smyth (Demonic) Catastrophic Union:** Adding a divergent branch `{⊥}` to any computation
`S` collapses the Smyth denotation to `⊥`. -/
theorem smyth_flat_union_bot_eq_bot [DecidableEq X] (S : FinNonempty (Flat X)) :
    SmythPD.mk (FinNonempty.union (FinNonempty.singleton ⊥) S) = (⊥ : SmythPD (Flat X)) := by
  rw [SmythPD.bot_eq, SmythPD.mk_eq_iff]
  exact smyth_flat_bot_mem_equiv_bot (FinNonempty.mem_union.mpr (Or.inl (by simp)))

/-- In `SmythPD (Flat X)`, `{⊥, val x}` collapses to `⊥`. -/
theorem smyth_flat_pair_bot_val [DecidableEq X] (x : X) :
    SmythPD.mk (FinNonempty.pair (⊥ : Flat X) (Flat.val x)) = (⊥ : SmythPD (Flat X)) :=
  smyth_flat_union_bot_eq_bot (FinNonempty.singleton (Flat.val x))

/-- Exact Smyth characterization on `Flat X`: `A ≤_S B` iff either `⊥ ∈ A` or (`⊥ ∉ B` and
`B ⊆ A`). -/
theorem smyth_flat_le_iff {A B : FinNonempty (Flat X)} :
    A ≤_S B ↔ (⊥ : Flat X) ∈ A ∨ ((⊥ : Flat X) ∉ B ∧ B.val ⊆ A.val) := by
  constructor
  · intro h
    by_cases hbotA : (⊥ : Flat X) ∈ A
    · exact Or.inl hbotA
    · right
      refine ⟨?_, ?_⟩
      · intro hbotB
        rcases h ⊥ hbotB with ⟨a, ha, habot⟩
        rw [Flat.le_bot_iff] at habot
        exact hbotA (habot ▸ ha)
      · intro b hb
        rcases h b hb with ⟨a, ha, hab⟩
        rcases Flat.le_iff.mp hab with rfl | rfl
        · exact absurd ha hbotA
        · exact ha
  · rintro (hbotA | ⟨_, hsub⟩)
    · exact fun _ _ => ⟨⊥, hbotA, bot_le⟩
    · exact smythLE_of_superset hsub

/-- On totally terminating subsets (`⊥ ∉ A` and `⊥ ∉ B`), Smyth order is exact reverse
inclusion `B ⊆ A`. -/
theorem smyth_flat_no_bot_le_iff {A B : FinNonempty (Flat X)}
    (hA : (⊥ : Flat X) ∉ A) (hB : (⊥ : Flat X) ∉ B) :
    A ≤_S B ↔ B.val ⊆ A.val := by
  rw [smyth_flat_le_iff]
  exact ⟨fun h => h.elim (fun hbot => absurd hbot hA) (fun h' => h'.2),
         fun h => Or.inr ⟨hB, h⟩⟩

/-- In `SmythPD (Flat X)`, `mk A = ⊥` iff `⊥ ∈ A`. -/
theorem smyth_flat_eq_bot_iff {A : FinNonempty (Flat X)} :
    SmythPD.mk A = (⊥ : SmythPD (Flat X)) ↔ (⊥ : Flat X) ∈ A := by
  rw [SmythPD.bot_eq, SmythPD.mk_eq_iff]
  constructor
  · intro h
    rcases h.1 ⊥ (by simp) with ⟨a, ha, habot⟩
    rw [Flat.le_bot_iff] at habot
    exact habot ▸ ha
  · exact smyth_flat_bot_mem_equiv_bot

/-- Exact Hoare characterization on `Flat X`: `A ≤_H B` iff every terminating value in `A`
also belongs to `B`. -/
theorem hoare_flat_le_iff {A B : FinNonempty (Flat X)} :
    A ≤_H B ↔ ∀ x : X, Flat.val x ∈ A → Flat.val x ∈ B := by
  constructor
  · intro h x hx
    rcases h (Flat.val x) hx with ⟨b, hb, hxb⟩
    rw [Flat.val_le_iff] at hxb
    exact hxb ▸ hb
  · intro h a ha
    rcases Flat.eq_bot_or_exists_val a with rfl | ⟨x, rfl⟩
    · rcases B.nonempty with ⟨b, hb⟩
      exact ⟨b, hb, bot_le⟩
    · exact ⟨Flat.val x, h x ha, le_rfl⟩

/-- **Hoare (Angelic) Bottom-Absorption:** For every nonempty finite subset `A` of `Flat X`,
adding a divergent branch `{⊥}` leaves its Hoare class unchanged. -/
theorem hoare_flat_bot_absorbed [DecidableEq X] (A : FinNonempty (Flat X)) :
    FinNonempty.union (FinNonempty.singleton ⊥) A ≈_H A := by
  refine ⟨?_, hoareLE_of_subset Finset.subset_union_right⟩
  rw [hoare_flat_le_iff]
  intro y hy
  rcases FinNonempty.mem_union.mp hy with hbot | hA
  · simp only [FinNonempty.mem_singleton] at hbot
    exact absurd hbot (Flat.val_ne_bot y)
  · exact hA

/-- In `HoarePD (Flat X)`, `{⊥, val x}` equals `{val x}` — angelic nondeterminism ignores the
divergent branch. -/
theorem hoare_flat_pair_bot_val [DecidableEq X] (x : X) :
    HoarePD.mk (FinNonempty.pair (⊥ : Flat X) (Flat.val x)) =
      HoarePD.mk (FinNonempty.singleton (Flat.val x)) := by
  rw [HoarePD.mk_eq_iff]
  exact hoare_flat_bot_absorbed (FinNonempty.singleton (Flat.val x))

/-- In `HoarePD (Flat X)`, `mk A = ⊥` iff `A` contains no terminating value. -/
theorem hoare_flat_eq_bot_iff {A : FinNonempty (Flat X)} :
    HoarePD.mk A = (⊥ : HoarePD (Flat X)) ↔ ∀ x : X, Flat.val x ∉ A := by
  rw [HoarePD.bot_eq, HoarePD.mk_eq_iff]
  constructor
  · intro h x hx
    have hmem := (hoare_flat_le_iff.mp h.1) x hx
    simp only [FinNonempty.mem_singleton] at hmem
    exact Flat.val_ne_bot x hmem
  · intro h
    refine ⟨hoare_flat_le_iff.mpr (fun x hx => absurd hx (h x)), hoareLE_bot A⟩

/-- **Plotkin / Egli–Milner Flat-Domain Characterization:**
`A ≤_EM B` holds iff either `⊥ ∈ A` and every terminating value of `A` lies in `B`, or neither
contains `⊥` and `A = B`. -/
theorem egliMilner_flat_le_iff {A B : FinNonempty (Flat X)} :
    A ≤_EM B ↔
      ((⊥ : Flat X) ∈ A ∧ ∀ x : X, Flat.val x ∈ A → Flat.val x ∈ B) ∨
      ((⊥ : Flat X) ∉ A ∧ (⊥ : Flat X) ∉ B ∧ A.val = B.val) := by
  rw [EgliMilnerLE, hoare_flat_le_iff, smyth_flat_le_iff]
  constructor
  · rintro ⟨hH, hbotA | ⟨hbotB, hBA⟩⟩
    · exact Or.inl ⟨hbotA, hH⟩
    · by_cases hbotA : (⊥ : Flat X) ∈ A
      · exact Or.inl ⟨hbotA, hH⟩
      · right
        refine ⟨hbotA, hbotB, Finset.Subset.antisymm ?_ hBA⟩
        intro u hu
        rcases Flat.eq_bot_or_exists_val u with rfl | ⟨x, rfl⟩
        · exact absurd hu hbotA
        · exact hH x hu
  · rintro (⟨hbotA, hH⟩ | ⟨_, hbotB, hEq⟩)
    · exact ⟨hH, Or.inl hbotA⟩
    · refine ⟨fun x hx => ?_, Or.inr ⟨hbotB, hEq ▸ Finset.Subset.refl _⟩⟩
      change Flat.val x ∈ B.val
      exact hEq ▸ hx

/-- **Erratic Strict Separation:** In `PlotkinPD (Flat X)`, `{⊥, val x}` lies strictly between
`{⊥}` and `{val x}`, so erratic nondeterminism distinguishes it from both. -/
theorem plotkin_flat_pair_strictly_between [DecidableEq X] (x : X) :
    (⊥ : PlotkinPD (Flat X)) < PlotkinPD.mk (FinNonempty.pair ⊥ (Flat.val x)) ∧
    PlotkinPD.mk (FinNonempty.pair ⊥ (Flat.val x)) <
      PlotkinPD.mk (FinNonempty.singleton (Flat.val x)) := by
  constructor
  · rw [lt_iff_le_not_ge, PlotkinPD.bot_eq, PlotkinPD.mk_le_mk_iff, PlotkinPD.mk_le_mk_iff]
    refine ⟨egliMilnerLE_bot _, ?_⟩
    intro h
    have hH := hoare_flat_le_iff.mp h.1 x (by simp)
    simp only [FinNonempty.mem_singleton] at hH
    exact Flat.val_ne_bot x hH
  · rw [lt_iff_le_not_ge, PlotkinPD.mk_le_mk_iff, PlotkinPD.mk_le_mk_iff]
    refine ⟨?_, ?_⟩
    · rw [egliMilner_flat_le_iff]
      left
      refine ⟨by simp, fun y hy => ?_⟩
      rcases FinNonempty.mem_pair.mp hy with hbot | hyx
      · exact absurd hbot (Flat.val_ne_bot y)
      · simp [hyx]
    · intro h
      have hS := smyth_flat_le_iff.mp h.2
      rcases hS with hbot | ⟨hnotbot, _⟩
      · simp only [FinNonempty.mem_singleton] at hbot
        exact Flat.bot_ne_val x hbot
      · exact hnotbot (by simp)

/-- In `PlotkinPD (Flat X)`, `{⊥, val x}` is distinct from both `⊥` and `{val x}`. -/
theorem plotkin_flat_pair_ne_bot_and_ne_val [DecidableEq X] (x : X) :
    PlotkinPD.mk (FinNonempty.pair ⊥ (Flat.val x)) ≠ (⊥ : PlotkinPD (Flat X)) ∧
    PlotkinPD.mk (FinNonempty.pair ⊥ (Flat.val x)) ≠
      PlotkinPD.mk (FinNonempty.singleton (Flat.val x)) :=
  ⟨ne_of_gt (plotkin_flat_pair_strictly_between x).1,
   ne_of_lt (plotkin_flat_pair_strictly_between x).2⟩

end FlatCharacterizations

/-! ## Section 3: Nondeterministic Union (`⊎`) and Semilattice Laws -/

section UnionAndSemilattice

variable {D : Type*} [Preorder D] [DecidableEq D]

/-- `FinNonempty.union` is monotone in both arguments under `HoareLE`. -/
theorem hoareLE_union_mono {A₁ A₂ B₁ B₂ : FinNonempty D}
    (hA : A₁ ≤_H A₂) (hB : B₁ ≤_H B₂) :
    FinNonempty.union A₁ B₁ ≤_H FinNonempty.union A₂ B₂ := by
  intro x hx
  rcases FinNonempty.mem_union.mp hx with hxA | hxB
  · rcases hA x hxA with ⟨a, ha, hxa⟩
    exact ⟨a, FinNonempty.mem_union.mpr (Or.inl ha), hxa⟩
  · rcases hB x hxB with ⟨b, hb, hxb⟩
    exact ⟨b, FinNonempty.mem_union.mpr (Or.inr hb), hxb⟩

/-- `FinNonempty.union` is monotone in both arguments under `SmythLE`. -/
theorem smythLE_union_mono {A₁ A₂ B₁ B₂ : FinNonempty D}
    (hA : A₁ ≤_S A₂) (hB : B₁ ≤_S B₂) :
    FinNonempty.union A₁ B₁ ≤_S FinNonempty.union A₂ B₂ := by
  intro y hy
  rcases FinNonempty.mem_union.mp hy with hyA | hyB
  · rcases hA y hyA with ⟨a, ha, hay⟩
    exact ⟨a, FinNonempty.mem_union.mpr (Or.inl ha), hay⟩
  · rcases hB y hyB with ⟨b, hb, hby⟩
    exact ⟨b, FinNonempty.mem_union.mpr (Or.inr hb), hby⟩

/-- `FinNonempty.union` is monotone in both arguments under `EgliMilnerLE`. -/
theorem egliMilnerLE_union_mono {A₁ A₂ B₁ B₂ : FinNonempty D}
    (hA : A₁ ≤_EM A₂) (hB : B₁ ≤_EM B₂) :
    FinNonempty.union A₁ B₁ ≤_EM FinNonempty.union A₂ B₂ :=
  ⟨hoareLE_union_mono hA.1 hB.1, smythLE_union_mono hA.2 hB.2⟩

/-- Binary nondeterministic choice `x ⊎ y` in `HoarePD D`. -/
def hoareUnion : HoarePD D → HoarePD D → HoarePD D :=
  Quotient.lift₂ (fun A B => HoarePD.mk (FinNonempty.union A B)) (fun _ _ _ _ h₁ h₂ =>
    Quotient.sound ⟨hoareLE_union_mono h₁.1 h₂.1, hoareLE_union_mono h₁.2 h₂.2⟩)

/-- Binary nondeterministic choice `x ⊎ y` in `SmythPD D`. -/
def smythUnion : SmythPD D → SmythPD D → SmythPD D :=
  Quotient.lift₂ (fun A B => SmythPD.mk (FinNonempty.union A B)) (fun _ _ _ _ h₁ h₂ =>
    Quotient.sound ⟨smythLE_union_mono h₁.1 h₂.1, smythLE_union_mono h₁.2 h₂.2⟩)

/-- Binary nondeterministic choice `x ⊎ y` in `PlotkinPD D`. -/
def plotkinUnion : PlotkinPD D → PlotkinPD D → PlotkinPD D :=
  Quotient.lift₂ (fun A B => PlotkinPD.mk (FinNonempty.union A B)) (fun _ _ _ _ h₁ h₂ =>
    Quotient.sound ⟨egliMilnerLE_union_mono h₁.1 h₂.1, egliMilnerLE_union_mono h₁.2 h₂.2⟩)

/-- Action of `hoareUnion` on quotient representatives. -/
@[simp] theorem hoareUnion_mk (A B : FinNonempty D) :
    hoareUnion (HoarePD.mk A) (HoarePD.mk B) = HoarePD.mk (FinNonempty.union A B) := rfl

/-- Action of `smythUnion` on quotient representatives. -/
@[simp] theorem smythUnion_mk (A B : FinNonempty D) :
    smythUnion (SmythPD.mk A) (SmythPD.mk B) = SmythPD.mk (FinNonempty.union A B) := rfl

/-- Action of `plotkinUnion` on quotient representatives. -/
@[simp] theorem plotkinUnion_mk (A B : FinNonempty D) :
    plotkinUnion (PlotkinPD.mk A) (PlotkinPD.mk B) =
      PlotkinPD.mk (FinNonempty.union A B) := rfl

/-- Monotonicity of `hoareUnion`. -/
theorem hoareUnion_mono {x₁ x₂ y₁ y₂ : HoarePD D} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    hoareUnion x₁ y₁ ≤ hoareUnion x₂ y₂ := by
  induction x₁ using HoarePD.ind with | h A₁ =>
  induction x₂ using HoarePD.ind with | h A₂ =>
  induction y₁ using HoarePD.ind with | h B₁ =>
  induction y₂ using HoarePD.ind with | h B₂ =>
    exact hoareLE_union_mono hx hy

/-- Commutativity of `hoareUnion`. -/
theorem hoareUnion_comm (x y : HoarePD D) : hoareUnion x y = hoareUnion y x := by
  induction x using HoarePD.ind with | h A =>
  induction y using HoarePD.ind with | h B =>
    exact congrArg HoarePD.mk (FinNonempty.union_comm A B)

/-- Associativity of `hoareUnion`. -/
theorem hoareUnion_assoc (x y z : HoarePD D) :
    hoareUnion (hoareUnion x y) z = hoareUnion x (hoareUnion y z) := by
  induction x using HoarePD.ind with | h A =>
  induction y using HoarePD.ind with | h B =>
  induction z using HoarePD.ind with | h C =>
    exact congrArg HoarePD.mk (FinNonempty.union_assoc A B C)

/-- Idempotence of `hoareUnion`. -/
theorem hoareUnion_idem (x : HoarePD D) : hoareUnion x x = x := by
  induction x using HoarePD.ind with | h A =>
    exact congrArg HoarePD.mk (FinNonempty.union_idem A)

/-- **Hoare Inflationary Law (Left):** `x ≤ hoareUnion x y`. -/
theorem le_hoareUnion_left (x y : HoarePD D) : x ≤ hoareUnion x y := by
  induction x using HoarePD.ind with | h A =>
  induction y using HoarePD.ind with | h B =>
    exact hoareLE_of_subset Finset.subset_union_left

/-- **Hoare Inflationary Law (Right):** `y ≤ hoareUnion x y`. -/
theorem le_hoareUnion_right (x y : HoarePD D) : y ≤ hoareUnion x y := by
  induction x using HoarePD.ind with | h A =>
  induction y using HoarePD.ind with | h B =>
    exact hoareLE_of_subset Finset.subset_union_right

/-- **Hoare Join Characterization:** `hoareUnion x y` is the exact least upper bound of `x`
and `y`. -/
theorem hoareUnion_le_iff {x y z : HoarePD D} : hoareUnion x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  induction x using HoarePD.ind with | h A =>
  induction y using HoarePD.ind with | h B =>
  induction z using HoarePD.ind with | h C =>
    constructor
    · intro h
      exact ⟨hoareLE_trans (hoareLE_of_subset Finset.subset_union_left) h,
             hoareLE_trans (hoareLE_of_subset Finset.subset_union_right) h⟩
    · rintro ⟨hA, hB⟩ u hu
      rcases FinNonempty.mem_union.mp hu with huA | huB
      · exact hA u huA
      · exact hB u huB

/-- `HoarePD D` is a join-semilattice with `x ⊔ y = hoareUnion x y`. -/
instance : SemilatticeSup (HoarePD D) where
  sup := hoareUnion
  le_sup_left := le_hoareUnion_left
  le_sup_right := le_hoareUnion_right
  sup_le _ _ _ h1 h2 := hoareUnion_le_iff.mpr ⟨h1, h2⟩

/-- Monotonicity of `smythUnion`. -/
theorem smythUnion_mono {x₁ x₂ y₁ y₂ : SmythPD D} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    smythUnion x₁ y₁ ≤ smythUnion x₂ y₂ := by
  induction x₁ using SmythPD.ind with | h A₁ =>
  induction x₂ using SmythPD.ind with | h A₂ =>
  induction y₁ using SmythPD.ind with | h B₁ =>
  induction y₂ using SmythPD.ind with | h B₂ =>
    exact smythLE_union_mono hx hy

/-- Commutativity of `smythUnion`. -/
theorem smythUnion_comm (x y : SmythPD D) : smythUnion x y = smythUnion y x := by
  induction x using SmythPD.ind with | h A =>
  induction y using SmythPD.ind with | h B =>
    exact congrArg SmythPD.mk (FinNonempty.union_comm A B)

/-- Associativity of `smythUnion`. -/
theorem smythUnion_assoc (x y z : SmythPD D) :
    smythUnion (smythUnion x y) z = smythUnion x (smythUnion y z) := by
  induction x using SmythPD.ind with | h A =>
  induction y using SmythPD.ind with | h B =>
  induction z using SmythPD.ind with | h C =>
    exact congrArg SmythPD.mk (FinNonempty.union_assoc A B C)

/-- Idempotence of `smythUnion`. -/
theorem smythUnion_idem (x : SmythPD D) : smythUnion x x = x := by
  induction x using SmythPD.ind with | h A =>
    exact congrArg SmythPD.mk (FinNonempty.union_idem A)

/-- **Smyth Deflationary Law (Left):** `smythUnion x y ≤ x`. -/
theorem smythUnion_le_left (x y : SmythPD D) : smythUnion x y ≤ x := by
  induction x using SmythPD.ind with | h A =>
  induction y using SmythPD.ind with | h B =>
    exact smythLE_of_superset Finset.subset_union_left

/-- **Smyth Deflationary Law (Right):** `smythUnion x y ≤ y`. -/
theorem smythUnion_le_right (x y : SmythPD D) : smythUnion x y ≤ y := by
  induction x using SmythPD.ind with | h A =>
  induction y using SmythPD.ind with | h B =>
    exact smythLE_of_superset Finset.subset_union_right

/-- **Smyth Meet Characterization:** `smythUnion x y` is the exact greatest lower bound of `x`
and `y`. -/
theorem le_smythUnion_iff {x y z : SmythPD D} : z ≤ smythUnion x y ↔ z ≤ x ∧ z ≤ y := by
  induction x using SmythPD.ind with | h A =>
  induction y using SmythPD.ind with | h B =>
  induction z using SmythPD.ind with | h C =>
    constructor
    · intro h
      exact ⟨smythLE_trans h (smythLE_of_superset Finset.subset_union_left),
             smythLE_trans h (smythLE_of_superset Finset.subset_union_right)⟩
    · rintro ⟨hA, hB⟩ u hu
      rcases FinNonempty.mem_union.mp hu with huA | huB
      · exact hA u huA
      · exact hB u huB

/-- `SmythPD D` is a meet-semilattice with `x ⊓ y = smythUnion x y`. -/
instance : SemilatticeInf (SmythPD D) where
  inf := smythUnion
  inf_le_left := smythUnion_le_left
  inf_le_right := smythUnion_le_right
  le_inf _ _ _ h1 h2 := le_smythUnion_iff.mpr ⟨h1, h2⟩

/-- Monotonicity of `plotkinUnion`. -/
theorem plotkinUnion_mono {x₁ x₂ y₁ y₂ : PlotkinPD D} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    plotkinUnion x₁ y₁ ≤ plotkinUnion x₂ y₂ := by
  induction x₁ using PlotkinPD.ind with | h A₁ =>
  induction x₂ using PlotkinPD.ind with | h A₂ =>
  induction y₁ using PlotkinPD.ind with | h B₁ =>
  induction y₂ using PlotkinPD.ind with | h B₂ =>
    exact egliMilnerLE_union_mono hx hy

/-- Commutativity of `plotkinUnion`. -/
theorem plotkinUnion_comm (x y : PlotkinPD D) : plotkinUnion x y = plotkinUnion y x := by
  induction x using PlotkinPD.ind with | h A =>
  induction y using PlotkinPD.ind with | h B =>
    exact congrArg PlotkinPD.mk (FinNonempty.union_comm A B)

/-- Associativity of `plotkinUnion`. -/
theorem plotkinUnion_assoc (x y z : PlotkinPD D) :
    plotkinUnion (plotkinUnion x y) z = plotkinUnion x (plotkinUnion y z) := by
  induction x using PlotkinPD.ind with | h A =>
  induction y using PlotkinPD.ind with | h B =>
  induction z using PlotkinPD.ind with | h C =>
    exact congrArg PlotkinPD.mk (FinNonempty.union_assoc A B C)

/-- Idempotence of `plotkinUnion`. -/
theorem plotkinUnion_idem (x : PlotkinPD D) : plotkinUnion x x = x := by
  induction x using PlotkinPD.ind with | h A =>
    exact congrArg PlotkinPD.mk (FinNonempty.union_idem A)

/-- **Plotkin Convex Sandwich Law:** Whenever `x ≤ y`, `plotkinUnion x y` lies between `x`
and `y`. -/
theorem plotkinUnion_between_of_le {x y : PlotkinPD D} (h : x ≤ y) :
    x ≤ plotkinUnion x y ∧ plotkinUnion x y ≤ y := by
  constructor
  · calc x = plotkinUnion x x := (plotkinUnion_idem x).symm
      _ ≤ plotkinUnion x y := plotkinUnion_mono le_rfl h
  · calc plotkinUnion x y ≤ plotkinUnion y y := plotkinUnion_mono h le_rfl
      _ = y := plotkinUnion_idem y

/-- `plotkinToHoare` preserves nondeterministic union. -/
@[simp] theorem plotkinToHoare_union (x y : PlotkinPD D) :
    plotkinToHoare (plotkinUnion x y) = hoareUnion (plotkinToHoare x) (plotkinToHoare y) := by
  induction x using PlotkinPD.ind with | h A =>
  induction y using PlotkinPD.ind with | h B => rfl

/-- `plotkinToSmyth` preserves nondeterministic union. -/
@[simp] theorem plotkinToSmyth_union (x y : PlotkinPD D) :
    plotkinToSmyth (plotkinUnion x y) = smythUnion (plotkinToSmyth x) (plotkinToSmyth y) := by
  induction x using PlotkinPD.ind with | h A =>
  induction y using PlotkinPD.ind with | h B => rfl

/-- **Plotkin Non-Inflationary Counterexample:** On any inhabited `Flat X`, `plotkinUnion`
fails the Hoare inflationary law `x ≤ plotkinUnion x y`. -/
theorem plotkin_not_inflationary_flat {X : Type*} [DecidableEq X] (x : X) :
    ¬ (PlotkinPD.mk (FinNonempty.singleton (Flat.val x)) ≤
      plotkinUnion (PlotkinPD.mk (FinNonempty.singleton (Flat.val x)))
        (⊥ : PlotkinPD (Flat X))) := by
  rw [PlotkinPD.bot_eq, plotkinUnion_mk, PlotkinPD.mk_le_mk_iff]
  intro h
  rcases smyth_flat_le_iff.mp h.2 with hbot | ⟨hnotbot, _⟩
  · simp only [FinNonempty.mem_singleton] at hbot
    exact Flat.bot_ne_val x hbot
  · exact hnotbot (FinNonempty.mem_union.mpr (Or.inr (by simp)))

/-- **Plotkin Non-Deflationary Counterexample:** On any inhabited `Flat X`, `plotkinUnion`
fails the Smyth deflationary law `plotkinUnion x y ≤ x`. -/
theorem plotkin_not_deflationary_flat {X : Type*} [DecidableEq X] (x : X) :
    ¬ (plotkinUnion (⊥ : PlotkinPD (Flat X))
        (PlotkinPD.mk (FinNonempty.singleton (Flat.val x))) ≤
      (⊥ : PlotkinPD (Flat X))) := by
  rw [PlotkinPD.bot_eq, plotkinUnion_mk, PlotkinPD.mk_le_mk_iff]
  intro h
  have hH := hoare_flat_le_iff.mp h.1 x (FinNonempty.mem_union.mpr (Or.inr (by simp)))
  simp only [FinNonempty.mem_singleton] at hH
  exact Flat.val_ne_bot x hH

/-- On two distinct terminating values `x ≠ y : X`, `{val x}` and `{val x, val y}` are
order-incomparable in `PlotkinPD (Flat X)`. -/
theorem plotkin_incomparable_distinct_vals {X : Type*} [DecidableEq X] {x y : X} (hxy : x ≠ y) :
    ¬ (PlotkinPD.mk (FinNonempty.singleton (Flat.val x)) ≤
        PlotkinPD.mk (FinNonempty.pair (Flat.val x) (Flat.val y))) ∧
    ¬ (PlotkinPD.mk (FinNonempty.pair (Flat.val x) (Flat.val y)) ≤
        PlotkinPD.mk (FinNonempty.singleton (Flat.val x))) := by
  constructor
  · intro h
    rcases egliMilner_flat_le_iff.mp h with ⟨hbot, _⟩ | ⟨_, _, hEq⟩
    · simp only [FinNonempty.mem_singleton] at hbot
      exact Flat.bot_ne_val x hbot
    · have hy : Flat.val y ∈ (FinNonempty.singleton (Flat.val x)).val :=
        hEq ▸ FinNonempty.mem_pair.mpr (Or.inr rfl)
      simp only [FinNonempty.val_singleton, Finset.mem_singleton, Flat.val_inj] at hy
      exact hxy hy.symm
  · intro h
    rcases egliMilner_flat_le_iff.mp h with ⟨hbot, _⟩ | ⟨_, _, hEq⟩
    · rcases FinNonempty.mem_pair.mp hbot with hx | hy
      · exact Flat.bot_ne_val x hx
      · exact Flat.bot_ne_val y hy
    · have hy : Flat.val y ∈ (FinNonempty.singleton (Flat.val x)).val :=
        hEq ▸ FinNonempty.mem_pair.mpr (Or.inr rfl)
      simp only [FinNonempty.val_singleton, Finset.mem_singleton, Flat.val_inj] at hy
      exact hxy hy.symm

end UnionAndSemilattice

/-! ## Section 4: Computable Semilattice Fold over `FinNonempty` -/

section ComputableFold

/-- Lift a binary operation `op : S → S → S` to `Option S` with `none` as a two-sided identity,
enabling `Finset.fold` over arbitrary semilattices without requiring a bottom element. -/
def optOp {S : Type*} (op : S → S → S) : Option S → Option S → Option S
  | none, y => y
  | some x, none => some x
  | some x, some y => some (op x y)

/-- `optOp op` is commutative whenever `op` is commutative. -/
theorem optOp_comm {S : Type*} (op : S → S → S) (hcomm : ∀ a b, op a b = op b a) :
    ∀ a b : Option S, optOp op a b = optOp op b a := by
  rintro (_ | a) (_ | b) <;> simp [optOp, hcomm]

/-- `optOp op` is associative whenever `op` is associative. -/
theorem optOp_assoc {S : Type*} (op : S → S → S)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) :
    ∀ a b c : Option S, optOp op (optOp op a b) c = optOp op a (optOp op b c) := by
  rintro (_ | a) (_ | b) (_ | c) <;> simp [optOp, hassoc]

/-- `optOp op` is idempotent whenever `op` is idempotent. -/
theorem optOp_idem {S : Type*} (op : S → S → S) (hidem : ∀ a, op a a = a) :
    ∀ a : Option S, optOp op a a = a := by
  rintro (_ | a) <;> simp [optOp, hidem]

/-- `Std.Commutative` instance helper for `optOp op`. -/
theorem instCommOptOp {S : Type*} (op : S → S → S) (hcomm : ∀ a b, op a b = op b a) :
    Std.Commutative (optOp op) :=
  ⟨optOp_comm op hcomm⟩

/-- `Std.Associative` instance helper for `optOp op`. -/
theorem instAssocOptOp {S : Type*} (op : S → S → S)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) :
    Std.Associative (optOp op) :=
  ⟨optOp_assoc op hassoc⟩

/-- Helper: folding `some ∘ f` with `optOp op` over any nonempty `Finset` yields `isSome = true`. -/
theorem finset_fold_optOp_isSome {D S : Type*} (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (f : D → S) {s : Finset D} (hs : s.Nonempty) :
    (@Finset.fold _ _ (optOp op) (instCommOptOp op hcomm) (instAssocOptOp op hassoc)
      none (fun x => some (f x)) s).isSome = true := by
  classical
  have : Std.Commutative (optOp op) := instCommOptOp op hcomm
  have : Std.Associative (optOp op) := instAssocOptOp op hassoc
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha _ =>
    rw [Finset.fold_insert ha]
    cases h : Finset.fold (optOp op) none (fun x => some (f x)) t <;> simp [optOp]

/-- Computable fold of `f : D → S` over a nonempty finite set `A : FinNonempty D` using any
commutative, associative, idempotent binary operation `op : S → S → S`. Requires neither
`OrderBot S` nor `DecidableEq S`. -/
def finNonemptyFold {D S : Type*} (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (f : D → S) (A : FinNonempty D) : S :=
  (@Finset.fold _ _ (optOp op) (instCommOptOp op hcomm) (instAssocOptOp op hassoc)
    none (fun x => some (f x)) A.val).get (finset_fold_optOp_isSome op hcomm hassoc f A.nonempty)

/-- Characterizing `some (finNonemptyFold ... A)` as the underlying `Finset.fold`. -/
theorem some_finNonemptyFold {D S : Type*} (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (f : D → S) (A : FinNonempty D) :
    some (finNonemptyFold op hcomm hassoc f A) =
      @Finset.fold _ _ (optOp op) (instCommOptOp op hcomm) (instAssocOptOp op hassoc)
        none (fun x => some (f x)) A.val :=
  Option.some_get _

/-- Folding over a singleton `{x}` returns `f x`. -/
@[simp] theorem finNonemptyFold_singleton {D S : Type*} (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (f : D → S) (x : D) :
    finNonemptyFold op hcomm hassoc f (FinNonempty.singleton x) = f x := by
  apply Option.some.inj
  rw [some_finNonemptyFold]
  have : Std.Commutative (optOp op) := instCommOptOp op hcomm
  have : Std.Associative (optOp op) := instAssocOptOp op hassoc
  change Finset.fold (optOp op) none (fun y => some (f y)) {x} = some (f x)
  rw [Finset.fold_singleton]
  rfl

/-- Helper: inserting an element into a nonempty `Finset` combines via `op`. -/
theorem finNonemptyFold_insert {D S : Type*} [DecidableEq D] (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a) (f : D → S) (a : D) (A : FinNonempty D) :
    finNonemptyFold op hcomm hassoc f
        ⟨insert a A.val, Finset.insert_nonempty a A.val⟩ =
      op (f a) (finNonemptyFold op hcomm hassoc f A) := by
  apply Option.some.inj
  have : Std.Commutative (optOp op) := instCommOptOp op hcomm
  have : Std.Associative (optOp op) := instAssocOptOp op hassoc
  have : Std.IdempotentOp (optOp op) := ⟨optOp_idem op hidem⟩
  rw [some_finNonemptyFold]
  change Finset.fold (optOp op) none (fun x => some (f x)) (insert a A.val) =
    some (op (f a) (finNonemptyFold op hcomm hassoc f A))
  rw [Finset.fold_insert_idem, ← some_finNonemptyFold]
  rfl

/-- Induction principle for `FinNonempty D` reducing to singletons and `insert`. -/
theorem finNonempty_induction {D : Type*} [DecidableEq D] {P : FinNonempty D → Prop}
    (hsingle : ∀ a, P (FinNonempty.singleton a))
    (hinsert : ∀ a (A : FinNonempty D), P A →
      P ⟨insert a A.val, Finset.insert_nonempty a A.val⟩)
    (A : FinNonempty D) : P A := by
  rcases A with ⟨s, hs⟩
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact hsingle a
  | cons a t ha ht ih =>
    have hEq : (⟨Finset.cons a t ha, ⟨a, Finset.mem_cons_self a t⟩⟩ : FinNonempty D) =
        ⟨insert a t, Finset.insert_nonempty a t⟩ := by
      ext x; simp
    rw [hEq]
    exact hinsert a ⟨t, ht⟩ ih

/-- Folding over a binary union `A ∪ B` splits via `op`. -/
theorem finNonemptyFold_union {D S : Type*} [DecidableEq D] (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a) (f : D → S) (A B : FinNonempty D) :
    finNonemptyFold op hcomm hassoc f (FinNonempty.union A B) =
      op (finNonemptyFold op hcomm hassoc f A) (finNonemptyFold op hcomm hassoc f B) := by
  induction A using finNonempty_induction with
  | hsingle a =>
    have hU : FinNonempty.union (FinNonempty.singleton a) B =
        ⟨insert a B.val, Finset.insert_nonempty a B.val⟩ := by
      ext x; simp [FinNonempty.union]
    rw [hU, finNonemptyFold_insert op hcomm hassoc hidem f a B, finNonemptyFold_singleton]
  | hinsert a A ih =>
    have hU : FinNonempty.union ⟨insert a A.val, Finset.insert_nonempty a A.val⟩ B =
        ⟨insert a (FinNonempty.union A B).val, Finset.insert_nonempty a _⟩ := by
      ext x; simp [FinNonempty.union]
    rw [hU, finNonemptyFold_insert op hcomm hassoc hidem f a (FinNonempty.union A B), ih,
      finNonemptyFold_insert op hcomm hassoc hidem f a A, hassoc]

/-- Folding a constant function `fun _ => c` over any nonempty finite set yields `c`. -/
theorem finNonemptyFold_const {D S : Type*} (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a) (c : S) (A : FinNonempty D) :
    finNonemptyFold op hcomm hassoc (fun _ => c) A = c := by
  classical
  induction A using finNonempty_induction with
  | hsingle a => exact finNonemptyFold_singleton op hcomm hassoc (fun _ => c) a
  | hinsert a A ih =>
    rw [finNonemptyFold_insert op hcomm hassoc hidem (fun _ => c) a A, ih, hidem]

/-- Folding `f` over an image `A.map g` equals folding `f ∘ g` over `A`. -/
theorem finNonemptyFold_map {D E S : Type*} [DecidableEq E] (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a) (g : D → E) (f : E → S) (A : FinNonempty D) :
    finNonemptyFold op hcomm hassoc f (FinNonempty.map g A) =
      finNonemptyFold op hcomm hassoc (fun x => f (g x)) A := by
  classical
  induction A using finNonempty_induction with
  | hsingle a =>
    have hEq : FinNonempty.map g (FinNonempty.singleton a) = FinNonempty.singleton (g a) := by
      apply FinNonempty.ext_mem; intro y; simp [eq_comm]
    rw [hEq, finNonemptyFold_singleton, finNonemptyFold_singleton]
  | hinsert a A ih =>
    have h1 : FinNonempty.map g ⟨insert a A.val, Finset.insert_nonempty a A.val⟩ =
        ⟨insert (g a) (FinNonempty.map g A).val, Finset.insert_nonempty (g a) _⟩ := by
      ext y; simp [FinNonempty.map]
    rw [h1, finNonemptyFold_insert op hcomm hassoc hidem f (g a) (FinNonempty.map g A),
      ih, finNonemptyFold_insert op hcomm hassoc hidem (fun x => f (g x)) a A]

/-- Any `op`-preserving map commutes with `finNonemptyFold`. -/
theorem map_finNonemptyFold {D S T : Type*} (opS : S → S → S) (opT : T → T → T)
    (hcommS : ∀ a b, opS a b = opS b a) (hassocS : ∀ a b c, opS (opS a b) c = opS a (opS b c))
    (hidemS : ∀ a, opS a a = a)
    (hcommT : ∀ a b, opT a b = opT b a) (hassocT : ∀ a b c, opT (opT a b) c = opT a (opT b c))
    (hidemT : ∀ a, opT a a = a)
    (h : S → T) (hh : ∀ x y, h (opS x y) = opT (h x) (h y)) (f : D → S) (A : FinNonempty D) :
    h (finNonemptyFold opS hcommS hassocS f A) =
      finNonemptyFold opT hcommT hassocT (fun x => h (f x)) A := by
  classical
  induction A using finNonempty_induction with
  | hsingle a => rw [finNonemptyFold_singleton, finNonemptyFold_singleton]
  | hinsert a A ih =>
    rw [finNonemptyFold_insert opS hcommS hassocS hidemS f a A, hh, ih,
      finNonemptyFold_insert opT hcommT hassocT hidemT (fun x => h (f x)) a A]

/-- Pointwise monotonicity of `finNonemptyFold` when `op` is monotone in both arguments. -/
theorem finNonemptyFold_mono_fun {D S : Type*} [Preorder S] (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a)
    (hmono : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂)
    {f g : D → S} {A : FinNonempty D} (hfg : ∀ x ∈ A, f x ≤ g x) :
    finNonemptyFold op hcomm hassoc f A ≤ finNonemptyFold op hcomm hassoc g A := by
  classical
  induction A using finNonempty_induction with
  | hsingle a =>
    rw [finNonemptyFold_singleton, finNonemptyFold_singleton]
    exact hfg a (by simp)
  | hinsert a A ih =>
    rw [finNonemptyFold_insert op hcomm hassoc hidem f a A,
      finNonemptyFold_insert op hcomm hassoc hidem g a A]
    apply hmono
    · exact hfg a (FinNonempty.mem_iff.mpr (Finset.mem_insert_self a A.val))
    · exact ih (fun x hx => hfg x (FinNonempty.mem_iff.mpr (Finset.mem_insert_of_mem hx)))

/-- Absorbing a single element already in `A`: `op (f a) (fold f A) = fold f A`. -/
theorem op_finNonemptyFold_of_mem {D S : Type*} (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a) (f : D → S) {A : FinNonempty D} {a : D} (ha : a ∈ A) :
    op (f a) (finNonemptyFold op hcomm hassoc f A) = finNonemptyFold op hcomm hassoc f A := by
  classical
  have hIns : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) = A := by
    ext x
    simp [Finset.insert_eq_of_mem ha]
  rw [← finNonemptyFold_insert op hcomm hassoc hidem f a A, hIns]

/-- Absorbing any subset `B ⊆ A` into `fold f A`:
`op (fold f A) (fold f B) = fold f A`. -/
theorem op_finNonemptyFold_subset {D S : Type*} (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a) (f : D → S) {A B : FinNonempty D} (hsub : ∀ b ∈ B, b ∈ A) :
    op (finNonemptyFold op hcomm hassoc f A) (finNonemptyFold op hcomm hassoc f B) =
      finNonemptyFold op hcomm hassoc f A := by
  classical
  have hUnion : FinNonempty.union A B = A := by
    ext x
    simp only [FinNonempty.val_union, Finset.mem_union]
    exact ⟨fun h => h.elim id (fun hb => hsub x hb), Or.inl⟩
  rw [← finNonemptyFold_union op hcomm hassoc hidem f A B, hUnion]

/-- For an inflationary semilattice (`a ≤ op a b`), `finNonemptyFold` is monotone under
`HoareLE` whenever `f` is monotone. -/
theorem finNonemptyFold_hoare_mono {D S : Type*} [Preorder D] [Preorder S] (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a)
    (hmono : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂)
    (hinf : ∀ a b, a ≤ op a b)
    {f : D → S} (hf : Monotone f) {A B : FinNonempty D} (hAB : A ≤_H B) :
    finNonemptyFold op hcomm hassoc f A ≤ finNonemptyFold op hcomm hassoc f B := by
  classical
  have hmem_le : ∀ b ∈ B, f b ≤ finNonemptyFold op hcomm hassoc f B := by
    intro b hb
    rw [← op_finNonemptyFold_of_mem op hcomm hassoc hidem f hb]
    exact hinf _ _
  have hstep : ∀ (C : FinNonempty D), (∀ a ∈ C, f a ≤ finNonemptyFold op hcomm hassoc f B) →
      finNonemptyFold op hcomm hassoc f C ≤ finNonemptyFold op hcomm hassoc f B := by
    intro C hC
    induction C using finNonempty_induction with
    | hsingle a =>
      rw [finNonemptyFold_singleton]
      exact hC a (by simp)
    | hinsert a C ih =>
      rw [finNonemptyFold_insert op hcomm hassoc hidem f a C]
      calc op (f a) (finNonemptyFold op hcomm hassoc f C)
          ≤ op (finNonemptyFold op hcomm hassoc f B) (finNonemptyFold op hcomm hassoc f B) :=
            hmono (hC a (FinNonempty.mem_iff.mpr (Finset.mem_insert_self a C.val)))
              (ih (fun x hx => hC x (FinNonempty.mem_iff.mpr (Finset.mem_insert_of_mem hx))))
        _ = finNonemptyFold op hcomm hassoc f B := hidem _
  apply hstep A
  intro a ha
  rcases hAB a ha with ⟨b, hb, hab⟩
  exact le_trans (hf hab) (hmem_le b hb)

/-- For a deflationary semilattice (`op a b ≤ a`), `finNonemptyFold` is monotone under
`SmythLE` whenever `f` is monotone. -/
theorem finNonemptyFold_smyth_mono {D S : Type*} [Preorder D] [Preorder S] (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a)
    (hmono : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂)
    (hdef : ∀ a b, op a b ≤ a)
    {f : D → S} (hf : Monotone f) {A B : FinNonempty D} (hAB : A ≤_S B) :
    finNonemptyFold op hcomm hassoc f A ≤ finNonemptyFold op hcomm hassoc f B := by
  classical
  have hle_mem : ∀ a ∈ A, finNonemptyFold op hcomm hassoc f A ≤ f a := by
    intro a ha
    rw [← op_finNonemptyFold_of_mem op hcomm hassoc hidem f ha]
    exact hdef _ _
  have hstep : ∀ (C : FinNonempty D), (∀ b ∈ C, finNonemptyFold op hcomm hassoc f A ≤ f b) →
      finNonemptyFold op hcomm hassoc f A ≤ finNonemptyFold op hcomm hassoc f C := by
    intro C hC
    induction C using finNonempty_induction with
    | hsingle b =>
      rw [finNonemptyFold_singleton]
      exact hC b (by simp)
    | hinsert b C ih =>
      rw [finNonemptyFold_insert op hcomm hassoc hidem f b C]
      calc finNonemptyFold op hcomm hassoc f A
          = op (finNonemptyFold op hcomm hassoc f A) (finNonemptyFold op hcomm hassoc f A) :=
            (hidem _).symm
        _ ≤ op (f b) (finNonemptyFold op hcomm hassoc f C) :=
            hmono (hC b (FinNonempty.mem_iff.mpr (Finset.mem_insert_self b C.val)))
              (ih (fun x hx => hC x (FinNonempty.mem_iff.mpr (Finset.mem_insert_of_mem hx))))
  apply hstep B
  intro b hb
  rcases hAB b hb with ⟨a, ha, hab⟩
  exact le_trans (hle_mem a ha) (hf hab)

/-- **Hennessy–Plotkin Egli–Milner Fold Monotonicity:** For *any* ordered semilattice (without
inflationary or deflationary axioms), `finNonemptyFold` is monotone under `EgliMilnerLE`
whenever `f` is monotone. -/
theorem finNonemptyFold_egliMilner_mono {D S : Type*} [Preorder D] [Preorder S] (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidem : ∀ a, op a a = a)
    (hmono : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂)
    {f : D → S} (hf : Monotone f) {A B : FinNonempty D} (hAB : A ≤_EM B) :
    finNonemptyFold op hcomm hassoc f A ≤ finNonemptyFold op hcomm hassoc f B := by
  classical
  have hg_ex : ∀ a : D, ∃ b : D, a ∈ A → b ∈ B ∧ a ≤ b := fun a =>
    if ha : a ∈ A then
      let ⟨b, hb, hab⟩ := hAB.1 a ha
      ⟨b, fun _ => ⟨hb, hab⟩⟩
    else ⟨a, fun ha' => absurd ha' ha⟩
  choose g hg using hg_ex
  have hh_ex : ∀ b : D, ∃ a : D, b ∈ B → a ∈ A ∧ a ≤ b := fun b =>
    if hb : b ∈ B then
      let ⟨a, ha, hab⟩ := hAB.2 b hb
      ⟨a, fun _ => ⟨ha, hab⟩⟩
    else ⟨b, fun hb' => absurd hb' hb⟩
  choose h hh using hh_ex
  have hA_eq : finNonemptyFold op hcomm hassoc f A =
      op (finNonemptyFold op hcomm hassoc f A)
        (finNonemptyFold op hcomm hassoc (fun b => f (h b)) B) := by
    rw [← finNonemptyFold_map op hcomm hassoc hidem h f B]
    refine (op_finNonemptyFold_subset op hcomm hassoc hidem f ?_).symm
    intro x hx
    rcases FinNonempty.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact (hh b hb).1
  have hB_eq : finNonemptyFold op hcomm hassoc f B =
      op (finNonemptyFold op hcomm hassoc (fun a => f (g a)) A)
        (finNonemptyFold op hcomm hassoc f B) := by
    rw [hcomm, ← finNonemptyFold_map op hcomm hassoc hidem g f A]
    refine (op_finNonemptyFold_subset op hcomm hassoc hidem f ?_).symm
    intro y hy
    rcases FinNonempty.mem_map.mp hy with ⟨a, ha, rfl⟩
    exact (hg a ha).1
  rw [hA_eq, hB_eq]
  apply hmono
  · exact finNonemptyFold_mono_fun op hcomm hassoc hidem hmono (fun a ha => hf (hg a ha).2)
  · exact finNonemptyFold_mono_fun op hcomm hassoc hidem hmono (fun b hb => hf (hh b hb).2)

end ComputableFold

/-! ## Section 5: Monadic Structure (`unit`, `ext`, `map`) and Monad Laws -/

section MonadicStructure

variable {D E F : Type*} [Preorder D] [Preorder E] [Preorder F]

/-- Monadic unit `η : D →o HoarePD D` sending `x` to `⟦{x}⟧_H`. -/
def hoareUnit : D →o HoarePD D where
  toFun x := HoarePD.mk (FinNonempty.singleton x)
  monotone' _ _ h := hoareLE_singleton_iff.mpr h

/-- Monadic unit `η : D →o SmythPD D` sending `x` to `⟦{x}⟧_S`. -/
def smythUnit : D →o SmythPD D where
  toFun x := SmythPD.mk (FinNonempty.singleton x)
  monotone' _ _ h := smythLE_singleton_iff.mpr h

/-- Monadic unit `η : D →o PlotkinPD D` sending `x` to `⟦{x}⟧_EM`. -/
def plotkinUnit : D →o PlotkinPD D where
  toFun x := PlotkinPD.mk (FinNonempty.singleton x)
  monotone' _ _ h := egliMilnerLE_singleton_iff.mpr h

/-- Computable Kleisli extension `hoareExt : (D →o HoarePD E) → (HoarePD D →o HoarePD E)`. -/
def hoareExt [DecidableEq E] (f : D →o HoarePD E) : HoarePD D →o HoarePD E where
  toFun := Quotient.lift
    (finNonemptyFold hoareUnion hoareUnion_comm hoareUnion_assoc f)
    (fun _ _ h => le_antisymm
      (finNonemptyFold_hoare_mono hoareUnion hoareUnion_comm hoareUnion_assoc
        hoareUnion_idem hoareUnion_mono le_hoareUnion_left f.monotone h.1)
      (finNonemptyFold_hoare_mono hoareUnion hoareUnion_comm hoareUnion_assoc
        hoareUnion_idem hoareUnion_mono le_hoareUnion_left f.monotone h.2))
  monotone' := Quotient.ind (fun _ => Quotient.ind (fun _ h =>
    finNonemptyFold_hoare_mono hoareUnion hoareUnion_comm hoareUnion_assoc
      hoareUnion_idem hoareUnion_mono le_hoareUnion_left f.monotone h))

/-- Computable Kleisli extension `smythExt : (D →o SmythPD E) → (SmythPD D →o SmythPD E)`. -/
def smythExt [DecidableEq E] (f : D →o SmythPD E) : SmythPD D →o SmythPD E where
  toFun := Quotient.lift
    (finNonemptyFold smythUnion smythUnion_comm smythUnion_assoc f)
    (fun _ _ h => le_antisymm
      (finNonemptyFold_smyth_mono smythUnion smythUnion_comm smythUnion_assoc
        smythUnion_idem smythUnion_mono smythUnion_le_left f.monotone h.1)
      (finNonemptyFold_smyth_mono smythUnion smythUnion_comm smythUnion_assoc
        smythUnion_idem smythUnion_mono smythUnion_le_left f.monotone h.2))
  monotone' := Quotient.ind (fun _ => Quotient.ind (fun _ h =>
    finNonemptyFold_smyth_mono smythUnion smythUnion_comm smythUnion_assoc
      smythUnion_idem smythUnion_mono smythUnion_le_left f.monotone h))

/-- Computable Kleisli extension `plotkinExt : (D →o PlotkinPD E) → (PlotkinPD D →o PlotkinPD E)`. -/
def plotkinExt [DecidableEq E] (f : D →o PlotkinPD E) : PlotkinPD D →o PlotkinPD E where
  toFun := Quotient.lift
    (finNonemptyFold plotkinUnion plotkinUnion_comm plotkinUnion_assoc f)
    (fun _ _ h => le_antisymm
      (finNonemptyFold_egliMilner_mono plotkinUnion plotkinUnion_comm plotkinUnion_assoc
        plotkinUnion_idem plotkinUnion_mono f.monotone h.1)
      (finNonemptyFold_egliMilner_mono plotkinUnion plotkinUnion_comm plotkinUnion_assoc
        plotkinUnion_idem plotkinUnion_mono f.monotone h.2))
  monotone' := Quotient.ind (fun _ => Quotient.ind (fun _ h =>
    finNonemptyFold_egliMilner_mono plotkinUnion plotkinUnion_comm plotkinUnion_assoc
      plotkinUnion_idem plotkinUnion_mono f.monotone h))

/-! ### Hoare Monad & Homomorphism Laws -/

/-- Left unit law for `HoarePD`: `hoareExt f (hoareUnit x) = f x`. -/
@[simp] theorem hoareExt_unit [DecidableEq E] (f : D →o HoarePD E) (x : D) :
    hoareExt f (hoareUnit x) = f x :=
  finNonemptyFold_singleton hoareUnion hoareUnion_comm hoareUnion_assoc f x

/-- `hoareExt f` preserves binary union. -/
@[simp] theorem hoareExt_union [DecidableEq D] [DecidableEq E] (f : D →o HoarePD E)
    (p q : HoarePD D) :
    hoareExt f (hoareUnion p q) = hoareUnion (hoareExt f p) (hoareExt f q) := by
  induction p using HoarePD.ind with | h A =>
  induction q using HoarePD.ind with | h B =>
    exact finNonemptyFold_union hoareUnion hoareUnion_comm hoareUnion_assoc
      hoareUnion_idem f A B

/-- Right unit law for `HoarePD`: `hoareExt hoareUnit p = p`. -/
@[simp] theorem hoareExt_id [DecidableEq D] (p : HoarePD D) :
    hoareExt hoareUnit p = p := by
  induction p using HoarePD.ind with | h A =>
    induction A using finNonempty_induction with
    | hsingle a => exact hoareExt_unit hoareUnit a
    | hinsert a A ih =>
      have hEq : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) =
          FinNonempty.union (FinNonempty.singleton a) A := by
        ext x; simp
      rw [hEq, ← hoareUnion_mk, hoareExt_union, ih]
      exact congrArg (fun z => hoareUnion z _) (hoareExt_unit hoareUnit a)

/-- Associativity law for `HoarePD`: `hoareExt g (hoareExt f p) = hoareExt (ext g ∘ f) p`. -/
theorem hoareExt_comp [DecidableEq E] [DecidableEq F]
    (f : D →o HoarePD E) (g : E →o HoarePD F) (p : HoarePD D) :
    hoareExt g (hoareExt f p) = hoareExt ((hoareExt g).comp f) p := by
  induction p using HoarePD.ind with | h A =>
    exact map_finNonemptyFold hoareUnion hoareUnion
      hoareUnion_comm hoareUnion_assoc hoareUnion_idem
      hoareUnion_comm hoareUnion_assoc hoareUnion_idem
      (hoareExt g) (hoareExt_union g) f A

/-- Monotonicity of `hoareExt` in the function argument `f`. -/
theorem hoareExt_mono_fun [DecidableEq E] {f g : D →o HoarePD E} (hfg : f ≤ g)
    (p : HoarePD D) : hoareExt f p ≤ hoareExt g p := by
  induction p using HoarePD.ind with | h A =>
    exact finNonemptyFold_mono_fun hoareUnion hoareUnion_comm hoareUnion_assoc
      hoareUnion_idem hoareUnion_mono (fun x _ => hfg x)

/-- Action of `hoareExt` on concrete `FinNonempty.bind` when `f = mk ∘ k`. -/
theorem hoareExt_mk_bind [DecidableEq E] (k : D → FinNonempty E)
    (hk : Monotone (fun x => HoarePD.mk (k x))) (A : FinNonempty D) :
    hoareExt ⟨fun x => HoarePD.mk (k x), hk⟩ (HoarePD.mk A) =
      HoarePD.mk (FinNonempty.bind A k) := by
  classical
  induction A using finNonempty_induction with
  | hsingle a =>
    have hEq : FinNonempty.bind (FinNonempty.singleton a) k = k a := by
      apply FinNonempty.ext_mem; intro y; simp
    change hoareExt ⟨fun x => HoarePD.mk (k x), hk⟩ (hoareUnit a) =
      HoarePD.mk (FinNonempty.bind (FinNonempty.singleton a) k)
    rw [hoareExt_unit, hEq]; rfl
  | hinsert a A ih =>
    have hA : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) =
        FinNonempty.union (FinNonempty.singleton a) A := by
      ext x; simp
    have hBind : FinNonempty.bind (FinNonempty.union (FinNonempty.singleton a) A) k =
        FinNonempty.union (k a) (FinNonempty.bind A k) := by
      apply FinNonempty.ext_mem; intro y; simp
    rw [hA, ← hoareUnion_mk, hoareExt_union, ih, hBind, ← hoareUnion_mk]
    exact congrArg (fun z => hoareUnion z _) (hoareExt_unit _ a)

/-! ### Smyth Monad & Homomorphism Laws -/

/-- Left unit law for `SmythPD`: `smythExt f (smythUnit x) = f x`. -/
@[simp] theorem smythExt_unit [DecidableEq E] (f : D →o SmythPD E) (x : D) :
    smythExt f (smythUnit x) = f x :=
  finNonemptyFold_singleton smythUnion smythUnion_comm smythUnion_assoc f x

/-- `smythExt f` preserves binary union. -/
@[simp] theorem smythExt_union [DecidableEq D] [DecidableEq E] (f : D →o SmythPD E)
    (p q : SmythPD D) :
    smythExt f (smythUnion p q) = smythUnion (smythExt f p) (smythExt f q) := by
  induction p using SmythPD.ind with | h A =>
  induction q using SmythPD.ind with | h B =>
    exact finNonemptyFold_union smythUnion smythUnion_comm smythUnion_assoc
      smythUnion_idem f A B

/-- Right unit law for `SmythPD`: `smythExt smythUnit p = p`. -/
@[simp] theorem smythExt_id [DecidableEq D] (p : SmythPD D) :
    smythExt smythUnit p = p := by
  induction p using SmythPD.ind with | h A =>
    induction A using finNonempty_induction with
    | hsingle a => exact smythExt_unit smythUnit a
    | hinsert a A ih =>
      have hEq : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) =
          FinNonempty.union (FinNonempty.singleton a) A := by
        ext x; simp
      rw [hEq, ← smythUnion_mk, smythExt_union, ih]
      exact congrArg (fun z => smythUnion z _) (smythExt_unit smythUnit a)

/-- Associativity law for `SmythPD`: `smythExt g (smythExt f p) = smythExt (ext g ∘ f) p`. -/
theorem smythExt_comp [DecidableEq E] [DecidableEq F]
    (f : D →o SmythPD E) (g : E →o SmythPD F) (p : SmythPD D) :
    smythExt g (smythExt f p) = smythExt ((smythExt g).comp f) p := by
  induction p using SmythPD.ind with | h A =>
    exact map_finNonemptyFold smythUnion smythUnion
      smythUnion_comm smythUnion_assoc smythUnion_idem
      smythUnion_comm smythUnion_assoc smythUnion_idem
      (smythExt g) (smythExt_union g) f A

/-- Monotonicity of `smythExt` in the function argument `f`. -/
theorem smythExt_mono_fun [DecidableEq E] {f g : D →o SmythPD E} (hfg : f ≤ g)
    (p : SmythPD D) : smythExt f p ≤ smythExt g p := by
  induction p using SmythPD.ind with | h A =>
    exact finNonemptyFold_mono_fun smythUnion smythUnion_comm smythUnion_assoc
      smythUnion_idem smythUnion_mono (fun x _ => hfg x)

/-- Action of `smythExt` on concrete `FinNonempty.bind` when `f = mk ∘ k`. -/
theorem smythExt_mk_bind [DecidableEq E] (k : D → FinNonempty E)
    (hk : Monotone (fun x => SmythPD.mk (k x))) (A : FinNonempty D) :
    smythExt ⟨fun x => SmythPD.mk (k x), hk⟩ (SmythPD.mk A) =
      SmythPD.mk (FinNonempty.bind A k) := by
  classical
  induction A using finNonempty_induction with
  | hsingle a =>
    have hEq : FinNonempty.bind (FinNonempty.singleton a) k = k a := by
      apply FinNonempty.ext_mem; intro y; simp
    change smythExt ⟨fun x => SmythPD.mk (k x), hk⟩ (smythUnit a) =
      SmythPD.mk (FinNonempty.bind (FinNonempty.singleton a) k)
    rw [smythExt_unit, hEq]; rfl
  | hinsert a A ih =>
    have hA : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) =
        FinNonempty.union (FinNonempty.singleton a) A := by
      ext x; simp
    have hBind : FinNonempty.bind (FinNonempty.union (FinNonempty.singleton a) A) k =
        FinNonempty.union (k a) (FinNonempty.bind A k) := by
      apply FinNonempty.ext_mem; intro y; simp
    rw [hA, ← smythUnion_mk, smythExt_union, ih, hBind, ← smythUnion_mk]
    exact congrArg (fun z => smythUnion z _) (smythExt_unit _ a)

/-! ### Plotkin Monad & Homomorphism Laws -/

/-- Left unit law for `PlotkinPD`: `plotkinExt f (plotkinUnit x) = f x`. -/
@[simp] theorem plotkinExt_unit [DecidableEq E] (f : D →o PlotkinPD E) (x : D) :
    plotkinExt f (plotkinUnit x) = f x :=
  finNonemptyFold_singleton plotkinUnion plotkinUnion_comm plotkinUnion_assoc f x

/-- `plotkinExt f` preserves binary union. -/
@[simp] theorem plotkinExt_union [DecidableEq D] [DecidableEq E] (f : D →o PlotkinPD E)
    (p q : PlotkinPD D) :
    plotkinExt f (plotkinUnion p q) = plotkinUnion (plotkinExt f p) (plotkinExt f q) := by
  induction p using PlotkinPD.ind with | h A =>
  induction q using PlotkinPD.ind with | h B =>
    exact finNonemptyFold_union plotkinUnion plotkinUnion_comm plotkinUnion_assoc
      plotkinUnion_idem f A B

/-- Right unit law for `PlotkinPD`: `plotkinExt plotkinUnit p = p`. -/
@[simp] theorem plotkinExt_id [DecidableEq D] (p : PlotkinPD D) :
    plotkinExt plotkinUnit p = p := by
  induction p using PlotkinPD.ind with | h A =>
    induction A using finNonempty_induction with
    | hsingle a => exact plotkinExt_unit plotkinUnit a
    | hinsert a A ih =>
      have hEq : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) =
          FinNonempty.union (FinNonempty.singleton a) A := by
        ext x; simp
      rw [hEq, ← plotkinUnion_mk, plotkinExt_union, ih]
      exact congrArg (fun z => plotkinUnion z _) (plotkinExt_unit plotkinUnit a)

/-- Associativity law for `PlotkinPD`: `plotkinExt g (plotkinExt f p) = plotkinExt (ext g ∘ f) p`. -/
theorem plotkinExt_comp [DecidableEq E] [DecidableEq F]
    (f : D →o PlotkinPD E) (g : E →o PlotkinPD F) (p : PlotkinPD D) :
    plotkinExt g (plotkinExt f p) = plotkinExt ((plotkinExt g).comp f) p := by
  induction p using PlotkinPD.ind with | h A =>
    exact map_finNonemptyFold plotkinUnion plotkinUnion
      plotkinUnion_comm plotkinUnion_assoc plotkinUnion_idem
      plotkinUnion_comm plotkinUnion_assoc plotkinUnion_idem
      (plotkinExt g) (plotkinExt_union g) f A

/-- Monotonicity of `plotkinExt` in the function argument `f`. -/
theorem plotkinExt_mono_fun [DecidableEq E] {f g : D →o PlotkinPD E} (hfg : f ≤ g)
    (p : PlotkinPD D) : plotkinExt f p ≤ plotkinExt g p := by
  induction p using PlotkinPD.ind with | h A =>
    exact finNonemptyFold_mono_fun plotkinUnion plotkinUnion_comm plotkinUnion_assoc
      plotkinUnion_idem plotkinUnion_mono (fun x _ => hfg x)

/-- Action of `plotkinExt` on concrete `FinNonempty.bind` when `f = mk ∘ k`. -/
theorem plotkinExt_mk_bind [DecidableEq E] (k : D → FinNonempty E)
    (hk : Monotone (fun x => PlotkinPD.mk (k x))) (A : FinNonempty D) :
    plotkinExt ⟨fun x => PlotkinPD.mk (k x), hk⟩ (PlotkinPD.mk A) =
      PlotkinPD.mk (FinNonempty.bind A k) := by
  classical
  induction A using finNonempty_induction with
  | hsingle a =>
    have hEq : FinNonempty.bind (FinNonempty.singleton a) k = k a := by
      apply FinNonempty.ext_mem; intro y; simp
    change plotkinExt ⟨fun x => PlotkinPD.mk (k x), hk⟩ (plotkinUnit a) =
      PlotkinPD.mk (FinNonempty.bind (FinNonempty.singleton a) k)
    rw [plotkinExt_unit, hEq]; rfl
  | hinsert a A ih =>
    have hA : (⟨insert a A.val, Finset.insert_nonempty a A.val⟩ : FinNonempty D) =
        FinNonempty.union (FinNonempty.singleton a) A := by
      ext x; simp
    have hBind : FinNonempty.bind (FinNonempty.union (FinNonempty.singleton a) A) k =
        FinNonempty.union (k a) (FinNonempty.bind A k) := by
      apply FinNonempty.ext_mem; intro y; simp
    rw [hA, ← plotkinUnion_mk, plotkinExt_union, ih, hBind, ← plotkinUnion_mk]
    exact congrArg (fun z => plotkinUnion z _) (plotkinExt_unit _ a)

/-! ### Functorial Map & Monad Morphisms -/

/-- Functorial action `hoareMap f := hoareExt (hoareUnit ∘ f)` on monotone maps `f : D →o E`. -/
def hoareMap [DecidableEq E] (f : D →o E) : HoarePD D →o HoarePD E :=
  hoareExt (hoareUnit.comp f)

/-- Functorial action `smythMap f := smythExt (smythUnit ∘ f)` on monotone maps `f : D →o E`. -/
def smythMap [DecidableEq E] (f : D →o E) : SmythPD D →o SmythPD E :=
  smythExt (smythUnit.comp f)

/-- Functorial action `plotkinMap f := plotkinExt (plotkinUnit ∘ f)` on monotone maps `f : D →o E`. -/
def plotkinMap [DecidableEq E] (f : D →o E) : PlotkinPD D →o PlotkinPD E :=
  plotkinExt (plotkinUnit.comp f)

/-- `plotkinToHoare` is a monad morphism: it commutes with unit and Kleisli extension. -/
theorem plotkinToHoare_ext [DecidableEq E] (f : D →o PlotkinPD E) (p : PlotkinPD D) :
    plotkinToHoare (plotkinExt f p) =
      hoareExt (plotkinToHoare.comp f) (plotkinToHoare p) := by
  induction p using PlotkinPD.ind with | h A =>
    exact map_finNonemptyFold plotkinUnion hoareUnion
      plotkinUnion_comm plotkinUnion_assoc plotkinUnion_idem
      hoareUnion_comm hoareUnion_assoc hoareUnion_idem
      plotkinToHoare plotkinToHoare_union f A

/-- `plotkinToSmyth` is a monad morphism: it commutes with unit and Kleisli extension. -/
theorem plotkinToSmyth_ext [DecidableEq E] (f : D →o PlotkinPD E) (p : PlotkinPD D) :
    plotkinToSmyth (plotkinExt f p) =
      smythExt (plotkinToSmyth.comp f) (plotkinToSmyth p) := by
  induction p using PlotkinPD.ind with | h A =>
    exact map_finNonemptyFold plotkinUnion smythUnion
      plotkinUnion_comm plotkinUnion_assoc plotkinUnion_idem
      smythUnion_comm smythUnion_assoc smythUnion_idem
      plotkinToSmyth plotkinToSmyth_union f A

end MonadicStructure

end PNP.Smyth78HoareSmythPlotkinCore
