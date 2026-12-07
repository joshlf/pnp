/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Galois-Connection Abstract Interpretation & Fixpoint Transfer (Cousot & Cousot 1977)

This module formalizes the order-theoretic foundation of Patrick Cousot and Radhia Cousot's
landmark POPL '77 paper (*Abstract interpretation: a unified lattice model for static analysis
of programs by construction or approximation of fixpoints*, `doi:10.1145/512950.512973`):

1. **Soundness & Best Correct Abstract Transformer:**
   - Given a Galois connection `gc : GaloisConnection α γ` between concrete and abstract
     ordered domains (`α x ≤ a ↔ x ≤ γ a`), we characterize sound abstract transformers
     `SoundAbstraction γ F Fa` (`∀ a, F (γ a) ≤ γ (Fa a)`) and prove the three-way
     Cousot–Cousot equivalence with `α (F (γ a)) ≤ Fa a` and `∀ x, α (F x) ≤ Fa (α x)`.
   - We construct the **Best Correct Abstract Transformer** `bestAbstractTransformer gc F`
     (`a ↦ α (F (γ a))`) and prove `cousot77_best_transformer_optimal`: it is the unique
     least (most precise) sound abstract transformer for `F`.
   - We provide Galois-connection composition, sequential/join soundness preservation, and
     the non-relational collecting-semantics environment lifting `envGaloisConnection` from
     `Set V` / `A` to `Set (Var → V)` / `Var → A`.
2. **Flagship Theorem 1 (Cousot–Cousot Sound Fixpoint Transfer & Completeness):**
   - `cousot77_lfp_soundness`: for any Galois connection `(α, γ)` between complete lattices,
     any monotone concrete transformer `F : C →o C`, and any sound abstract transformer
     `Fa : A →o A`, we have `α F.lfp ≤ Fa.lfp` and `F.lfp ≤ γ Fa.lfp`.
   - `cousot77_postfixpoint_soundness`: every abstract post-fixpoint `Fa a ≤ a` yields a
     sound concrete over-approximation `F.lfp ≤ γ a`.
   - `cousot77_lfp_completeness`: under exact forward completeness `∀ x, α (F x) = Fa (α x)`,
     abstract fixpoint computation is exact: `α F.lfp = Fa.lfp`.
   - Dual greatest-fixpoint soundness (`cousot77_gfp_soundness`) and Kleene-iterate transfer
     (`kleeneIter_sound`).
3. **Finite-Chain / ACC Computable Fixpoints:**
   - `HasFiniteHeight A H` captures complete lattices with no strictly ascending chain of
     length `H + 1`, with rank-based constructors (`hasFiniteHeight_of_rank`) and pointwise
     product lifting (`hasFiniteHeight_pi`).
   - `acc_lfp_computable`: whenever `HasFiniteHeight A H`, `Fa.lfp = Fa^[H] ⊥` is
     computable in at most `H` Kleene iterations (and early-stopping `computeLfpFuel`
     terminates at the exact `lfp`).

## References

- P. Cousot and R. Cousot, *Abstract interpretation: a unified lattice model for static
  analysis of programs by construction or approximation of fixpoints*, POPL '77, pp. 238–252,
  1977, `doi:10.1145/512950.512973`.
- P. Cousot and R. Cousot, *Systematic design of program analysis frameworks*, POPL '79,
  pp. 269–282, 1979.
-/

namespace PNP.Cousot77GaloisLatticeCore

open scoped BigOperators

section SoundnessAndBestTransformer

variable {C A : Type*}

/-- An abstract monotone transformer `Fa : A →o A` is a **sound abstraction** of a concrete
monotone transformer `F : C →o C` with respect to concretization `γ : A → C` when every
abstract element's concrete image is over-approximated by applying `Fa` and concretizing:
`∀ a, F (γ a) ≤ γ (Fa a)`. -/
def SoundAbstraction [Preorder C] [Preorder A] (γ : A → C) (F : C →o C) (Fa : A →o A) : Prop :=
  ∀ a : A, F (γ a) ≤ γ (Fa a)

/-- Abstract-side formulation of soundness: `∀ a, α (F (γ a)) ≤ Fa a`. -/
def SoundAbstractionAlpha [Preorder C] [Preorder A]
    (α : C → A) (γ : A → C) (F : C →o C) (Fa : A →o A) : Prop :=
  ∀ a : A, α (F (γ a)) ≤ Fa a

/-- Concrete-side (forward semi-commutation) formulation of soundness:
`∀ x, α (F x) ≤ Fa (α x)`. -/
def SoundAbstractionConcrete [Preorder C] [Preorder A]
    (α : C → A) (F : C →o C) (Fa : A →o A) : Prop :=
  ∀ x : C, α (F x) ≤ Fa (α x)

/-- Exact forward completeness (commutation) between concrete `F` and abstract `Fa`:
`∀ x, α (F x) = Fa (α x)`. -/
def ExactForwardComplete [Preorder C] [Preorder A] (α : C → A) (F : C →o C) (Fa : A →o A) : Prop :=
  ∀ x : C, α (F x) = Fa (α x)

/-- First equivalence of the Cousot–Cousot soundness triangle: under a Galois connection
`α ⊣ γ`, concretization soundness `F (γ a) ≤ γ (Fa a)` is equivalent to `α (F (γ a)) ≤ Fa a`. -/
theorem soundAbstraction_iff_alpha [Preorder C] [Preorder A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C) (Fa : A →o A) :
    SoundAbstraction γ F Fa ↔ SoundAbstractionAlpha α γ F Fa := by
  constructor
  · intro h a
    exact (gc (F (γ a)) (Fa a)).mpr (h a)
  · intro h a
    exact (gc (F (γ a)) (Fa a)).mp (h a)

/-- Second equivalence of the Cousot–Cousot soundness triangle: under a Galois connection
`α ⊣ γ`, concretization soundness `∀ a, F (γ a) ≤ γ (Fa a)` is equivalent to concrete
forward semi-commutation `∀ x, α (F x) ≤ Fa (α x)`. -/
theorem soundAbstraction_iff_concrete [Preorder C] [Preorder A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C) (Fa : A →o A) :
    SoundAbstraction γ F Fa ↔ SoundAbstractionConcrete α F Fa := by
  constructor
  · intro h x
    have hx : x ≤ γ (α x) := gc.le_u_l x
    have hF : F x ≤ F (γ (α x)) := F.mono hx
    exact (gc (F x) (Fa (α x))).mpr (hF.trans (h (α x)))
  · intro h a
    have h1 : α (F (γ a)) ≤ Fa (α (γ a)) := h (γ a)
    have h2 : Fa (α (γ a)) ≤ Fa a := Fa.mono (gc.l_u_le a)
    exact (gc (F (γ a)) (Fa a)).mp (h1.trans h2)

/-- Exact forward completeness implies soundness of `Fa` for `F`. -/
theorem exactForwardComplete_sound [Preorder C] [Preorder A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hexact : ExactForwardComplete α F Fa) : SoundAbstraction γ F Fa := by
  rw [soundAbstraction_iff_concrete gc]
  intro x
  exact (hexact x).le

/-- The **Best Correct Abstract Transformer** (`F_best := α ∘ F ∘ γ`) induced by a Galois
connection `gc : GaloisConnection α γ` and a monotone concrete transformer `F : C →o C`. -/
def bestAbstractTransformer [Preorder C] [Preorder A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C) : A →o A where
  toFun a := α (F (γ a))
  monotone' _ _ h := gc.monotone_l (F.mono (gc.monotone_u h))

/-- Evaluation equation for the best correct abstract transformer. -/
@[simp]
theorem bestAbstractTransformer_apply [Preorder C] [Preorder A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C) (a : A) :
    bestAbstractTransformer gc F a = α (F (γ a)) := rfl

/-- The best correct abstract transformer `α ∘ F ∘ γ` is always a sound abstraction of `F`. -/
theorem cousot77_best_transformer_sound [Preorder C] [Preorder A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C) :
    SoundAbstraction γ F (bestAbstractTransformer gc F) := by
  rw [soundAbstraction_iff_alpha gc]
  intro a
  exact le_rfl

/-- **Best Correct Abstract Transformer Optimality (Cousot & Cousot 1977):**
An abstract monotone transformer `Fa` is sound for `F` if and only if it lies pointwise above
`bestAbstractTransformer gc F`. Consequently, `bestAbstractTransformer gc F` is the unique
least (most precise) sound abstract transformer for `F`. -/
theorem cousot77_best_transformer_optimal [PartialOrder C] [PartialOrder A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C) :
    (∀ Fa : A →o A, SoundAbstraction γ F Fa ↔ bestAbstractTransformer gc F ≤ Fa) ∧
      IsLeast { Fa : A →o A | SoundAbstraction γ F Fa } (bestAbstractTransformer gc F) := by
  have hiff : ∀ Fa : A →o A, SoundAbstraction γ F Fa ↔ bestAbstractTransformer gc F ≤ Fa := by
    intro Fa
    rw [soundAbstraction_iff_alpha gc]
    rfl
  refine ⟨hiff, cousot77_best_transformer_sound gc F, ?_⟩
  intro Fa hFa
  exact (hiff Fa).mp hFa

/-- Soundness is upward-closed: any abstract transformer dominating a sound abstraction is
itself sound. -/
theorem soundAbstraction_mono [Preorder C] [Preorder A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) {F : C →o C} {Fa Ga : A →o A}
    (hF : SoundAbstraction γ F Fa) (hle : Fa ≤ Ga) : SoundAbstraction γ F Ga :=
  fun a => (hF a).trans (gc.monotone_u (hle a))

/-- Sequential composition of sound abstract transformers is sound for the composition of
concrete transformers. -/
theorem soundAbstraction_comp [Preorder C] [Preorder A]
    {γ : A → C} {F₁ F₂ : C →o C} {F₁a F₂a : A →o A}
    (h₁ : SoundAbstraction γ F₁ F₁a) (h₂ : SoundAbstraction γ F₂ F₂a) :
    SoundAbstraction γ (F₂.comp F₁) (F₂a.comp F₁a) := by
  intro a
  calc
    F₂ (F₁ (γ a)) ≤ F₂ (γ (F₁a a)) := F₂.mono (h₁ a)
    _ ≤ γ (F₂a (F₁a a)) := h₂ (F₁a a)

/-- The identity abstract transformer is sound for the identity concrete transformer. -/
theorem soundAbstraction_id [Preorder C] [Preorder A] (γ : A → C) :
    SoundAbstraction γ OrderHom.id OrderHom.id :=
  fun _ => le_rfl

/-- Pointwise join of two sound abstract transformers is sound for the pointwise join of the
corresponding concrete transformers on complete lattices. -/
theorem soundAbstraction_sup [CompleteLattice C] [CompleteLattice A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ)
    {F₁ F₂ : C →o C} {F₁a F₂a : A →o A}
    (h₁ : SoundAbstraction γ F₁ F₁a) (h₂ : SoundAbstraction γ F₂ F₂a) :
    SoundAbstraction γ (F₁ ⊔ F₂) (F₁a ⊔ F₂a) := by
  intro a
  exact sup_le ((h₁ a).trans (gc.monotone_u le_sup_left))
    ((h₂ a).trans (gc.monotone_u le_sup_right))

/-- Soundness transfers transitively across composed Galois connections. -/
theorem soundAbstraction_compose_layer {B : Type*} [Preorder C] [Preorder A] [Preorder B]
    {α₁ : C → A} {γ₁ : A → C} {α₂ : A → B} {γ₂ : B → A}
    (gc₁ : GaloisConnection α₁ γ₁) (_gc₂ : GaloisConnection α₂ γ₂)
    {F : C →o C} {Fa : A →o A} {Fb : B →o B}
    (h₁ : SoundAbstraction γ₁ F Fa) (h₂ : SoundAbstraction γ₂ Fa Fb) :
    SoundAbstraction (γ₁ ∘ γ₂) F Fb := by
  intro b
  exact (h₁ (γ₂ b)).trans (gc₁.monotone_u (h₂ b))

/-- Exact forward completeness of `bestAbstractTransformer` holds whenever `α ∘ F = α ∘ F ∘ γ ∘ α`. -/
theorem bestAbstractTransformer_exact_iff [Preorder C] [Preorder A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C) :
    ExactForwardComplete α F (bestAbstractTransformer gc F) ↔
      ∀ x : C, α (F x) = α (F (γ (α x))) :=
  Iff.rfl

/-- If `(α, γ)` is a Galois insertion (`α ∘ γ = id`), then `γ` is injective and `α` is
surjective on abstract values; in particular, `bestAbstractTransformer` agrees with `α ∘ F ∘ γ`. -/
theorem galoisInsertion_gamma_injective [PartialOrder C] [PartialOrder A]
    {α : C → A} {γ : A → C} (gi : GaloisInsertion α γ) : Function.Injective γ :=
  gi.u_injective

end SoundnessAndBestTransformer

section EnvironmentLifting

variable {Var V A : Type*}

/-- Non-relational (attribute-independent) environment abstraction lifting a single-value
abstraction `αV : Set V → A` to concrete state sets `Set (Var → V)`: each variable `v` is
abstracted by the image of `S` under evaluation at `v`. -/
def αEnv (αV : Set V → A) (S : Set (Var → V)) : Var → A :=
  fun v => αV ((fun σ : Var → V => σ v) '' S)

/-- Non-relational environment concretization lifting `γV : A → Set V` to abstract
environments `Var → A`: a concrete state `σ` satisfies `ρ` when `σ v ∈ γV (ρ v)` for all `v`. -/
def γEnv (γV : A → Set V) (ρ : Var → A) : Set (Var → V) :=
  { σ : Var → V | ∀ v : Var, σ v ∈ γV (ρ v) }

/-- **Non-Relational Environment Galois Connection (Cousot & Cousot 1977, §10):**
Any Galois connection `αV ⊣ γV` between `Set V` and an abstract value domain `A` lifts
canonically to a Galois connection `αEnv αV ⊣ γEnv γV` between `Set (Var → V)` and `Var → A`. -/
theorem envGaloisConnection [Preorder A] {αV : Set V → A} {γV : A → Set V}
    (gc : GaloisConnection αV γV) :
    GaloisConnection (αEnv (Var := Var) αV) (γEnv (Var := Var) γV) := by
  intro S ρ
  constructor
  · intro h σ hσ v
    have hv : ((fun τ : Var → V => τ v) '' S) ⊆ γV (ρ v) := (gc _ _).mp (h v)
    exact hv ⟨σ, hσ, rfl⟩
  · intro h v
    apply (gc _ _).mpr
    rintro z ⟨σ, hσ, rfl⟩
    exact h hσ v

end EnvironmentLifting

section FixpointTransfer

variable {C A : Type*} [CompleteLattice C] [CompleteLattice A]

/-- **Post-Fixpoint Soundness Transfer:**
Under a Galois connection `α ⊣ γ` and a sound abstract transformer `Fa` for `F`, every
abstract post-fixpoint `Fa a ≤ a` soundly over-approximates the concrete least fixpoint `F.lfp`. -/
theorem cousot77_postfixpoint_soundness {α : C → A} {γ : A → C}
    (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hsound : SoundAbstraction γ F Fa) {a : A} (hpost : Fa a ≤ a) :
    α F.lfp ≤ a ∧ F.lfp ≤ γ a := by
  have hconc : F.lfp ≤ γ a := by
    apply F.lfp_le
    exact (hsound a).trans (gc.monotone_u hpost)
  exact ⟨gc.l_le hconc, hconc⟩

/-- **Flagship Theorem 1a — Cousot–Cousot Sound Fixpoint Transfer Theorem (1977):**
For any Galois connection `α ⊣ γ` between complete lattices `C` and `A`, any monotone
concrete transformer `F : C →o C`, and any sound abstract transformer `Fa : A →o A`,
the abstract least fixpoint soundly over-approximates the concrete least fixpoint:
`α F.lfp ≤ Fa.lfp` and `F.lfp ≤ γ Fa.lfp`. -/
theorem cousot77_lfp_soundness {α : C → A} {γ : A → C}
    (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hsound : SoundAbstraction γ F Fa) :
    α F.lfp ≤ Fa.lfp ∧ F.lfp ≤ γ Fa.lfp :=
  cousot77_postfixpoint_soundness gc hsound Fa.map_lfp.le

/-- The best correct abstract transformer yields the least (most precise) abstract least
fixpoint among all sound abstractions of `F`. -/
theorem cousot77_best_transformer_lfp_le {α : C → A} {γ : A → C}
    (gc : GaloisConnection α γ) (F : C →o C) {Fa : A →o A}
    (hsound : SoundAbstraction γ F Fa) :
    (bestAbstractTransformer gc F).lfp ≤ Fa.lfp := by
  have hle : bestAbstractTransformer gc F ≤ Fa :=
    ((cousot77_best_transformer_optimal gc F).1 Fa).mp hsound
  exact OrderHom.lfp.mono hle

/-- **Flagship Theorem 1b — Cousot–Cousot Exactness / Completeness Theorem (1977):**
If `α ∘ F = Fa ∘ α` (exact forward completeness), then abstract fixpoint computation loses
no precision at all: `α F.lfp = Fa.lfp`. -/
theorem cousot77_lfp_completeness {α : C → A} {γ : A → C}
    (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hexact : ExactForwardComplete α F Fa) :
    α F.lfp = Fa.lfp := by
  apply le_antisymm
  · exact (cousot77_lfp_soundness gc (exactForwardComplete_sound gc hexact)).1
  · apply Fa.lfp_le
    rw [← hexact F.lfp, F.map_lfp]

/-- Dual greatest-fixpoint soundness transfer: if `γ ∘ Fa ≤ F ∘ γ` (under-approximating
abstract transformer), then `γ Fa.gfp ≤ F.gfp` and `Fa.gfp ≤ α F.gfp` (when `α ∘ γ = id`,
or directly `γ Fa.gfp ≤ F.gfp`). -/
theorem cousot77_gfp_soundness {γ : A → C} {F : C →o C} {Fa : A →o A}
    (hunder : ∀ a : A, γ (Fa a) ≤ F (γ a)) :
    γ Fa.gfp ≤ F.gfp := by
  apply F.le_gfp
  calc
    γ Fa.gfp = γ (Fa Fa.gfp) := congrArg γ Fa.map_gfp.symm
    _ ≤ F (γ Fa.gfp) := hunder Fa.gfp

end FixpointTransfer

section KleeneIteration

variable {A : Type*} [Preorder A] [OrderBot A]

/-- The `n`-th ascending Kleene iterate `F^[n] ⊥` of a monotone transformer on a bottomed
preorder. -/
def kleeneIter (F : A →o A) (n : ℕ) : A :=
  F^[n] ⊥

/-- Base case of Kleene iteration: iterate `0` is `⊥`. -/
@[simp]
theorem kleeneIter_zero (F : A →o A) : kleeneIter F 0 = ⊥ := rfl

/-- Step equation of Kleene iteration: `kleeneIter F (n + 1) = F (kleeneIter F n)`. -/
@[simp]
theorem kleeneIter_succ (F : A →o A) (n : ℕ) :
    kleeneIter F (n + 1) = F (kleeneIter F n) :=
  Function.iterate_succ_apply' F n ⊥

/-- Each Kleene iterate is bounded above by the next iterate. -/
theorem kleeneIter_le_succ (F : A →o A) : ∀ n : ℕ, kleeneIter F n ≤ kleeneIter F (n + 1)
  | 0 => bot_le
  | n + 1 => by
      rw [kleeneIter_succ, kleeneIter_succ]
      exact F.mono (kleeneIter_le_succ F n)

/-- Kleene iterates form a monotone ascending chain in `A`. -/
theorem kleeneIter_mono (F : A →o A) : Monotone (kleeneIter F) :=
  monotone_nat_of_le_succ (kleeneIter_le_succ F)

end KleeneIteration

section KleeneFixpointTransfer

variable {C A : Type*} [CompleteLattice C] [CompleteLattice A]

/-- Every finite Kleene iterate lies below the least fixpoint `F.lfp`. -/
theorem kleeneIter_le_lfp (F : A →o A) : ∀ n : ℕ, kleeneIter F n ≤ F.lfp
  | 0 => bot_le
  | n + 1 => by
      simp only [kleeneIter_succ]
      exact F.map_le_lfp (kleeneIter_le_lfp F n)

/-- Once a Kleene iterate reaches a post-fixpoint (`F (kleeneIter F n) ≤ kleeneIter F n`),
it equals `F.lfp` and all subsequent iterates remain permanently equal to `F.lfp`. -/
theorem kleeneIter_stabilizes_eq_lfp (F : A →o A) {n : ℕ}
    (hpost : F (kleeneIter F n) ≤ kleeneIter F n) :
    kleeneIter F n = F.lfp ∧ ∀ m ≥ n, kleeneIter F m = F.lfp := by
  have hEq : kleeneIter F n = F.lfp :=
    le_antisymm (kleeneIter_le_lfp F n) (F.lfp_le hpost)
  refine ⟨hEq, ?_⟩
  intro m hm
  exact le_antisymm (kleeneIter_le_lfp F m) (hEq ▸ kleeneIter_mono F hm)

/-- Stepwise soundness of Kleene iterates: under a Galois connection `α ⊣ γ` and a sound
abstract transformer `Fa` for `F`, every finite concrete Kleene iterate is soundly
over-approximated by the corresponding abstract Kleene iterate. -/
theorem kleeneIter_sound {α : C → A} {γ : A → C}
    (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hsound : SoundAbstraction γ F Fa) :
    ∀ n : ℕ, α (kleeneIter F n) ≤ kleeneIter Fa n ∧ kleeneIter F n ≤ γ (kleeneIter Fa n)
  | 0 => by
      have hbot : (⊥ : C) ≤ γ ⊥ := bot_le
      exact ⟨gc.l_le hbot, hbot⟩
  | n + 1 => by
      have ih := (kleeneIter_sound gc hsound n).2
      have hconc : kleeneIter F (n + 1) ≤ γ (kleeneIter Fa (n + 1)) := by
        simp only [kleeneIter_succ]
        exact (F.mono ih).trans (hsound (kleeneIter Fa n))
      exact ⟨gc.l_le hconc, hconc⟩

end KleeneFixpointTransfer

section FiniteChainACC

/-- A partial order `A` has **finite ascending chain height at most `H`** if it admits no
strictly increasing chain of `H + 2` elements (`H + 1` strict steps). -/
def HasFiniteHeight (A : Type*) [PartialOrder A] (H : ℕ) : Prop :=
  ∀ c : Fin (H + 2) → A, ¬ (∀ i : Fin (H + 1), c i.castSucc < c i.succ)

/-- Rank-function criterion for finite ascending chain height: if `rank : A → ℕ` is bounded
above by `H` and strictly order-preserving (`a < b → rank a < rank b`), then
`HasFiniteHeight A H`. -/
theorem hasFiniteHeight_of_rank {A : Type*} [PartialOrder A] {H : ℕ}
    (rank : A → ℕ) (hbound : ∀ a : A, rank a ≤ H)
    (hstrict : ∀ {a b : A}, a < b → rank a < rank b) :
    HasFiniteHeight A H := by
  intro c hc
  have hstep : ∀ k : ℕ, (hk : k < H + 2) → k ≤ rank (c ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk0 : k < H + 1 := Nat.lt_of_succ_lt_succ hk
      have hlt : c ⟨k, Nat.lt_succ_of_lt hk0⟩ < c ⟨k + 1, hk⟩ := hc ⟨k, hk0⟩
      have hr : rank (c ⟨k, Nat.lt_succ_of_lt hk0⟩) < rank (c ⟨k + 1, hk⟩) := hstrict hlt
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_succ_of_lt hk0)) hr)
  have h1 : H + 1 ≤ rank (c ⟨H + 1, Nat.lt_succ_self (H + 1)⟩) := hstep (H + 1) (Nat.lt_succ_self _)
  have h2 : rank (c ⟨H + 1, Nat.lt_succ_self (H + 1)⟩) ≤ H := hbound _
  omega

/-- Pointwise lifting of rank-bounded finite chain height to finite function spaces `V → A`:
if `A` has a strict rank function bounded by `H`, then `V → A` has finite ascending chain
height at most `Fintype.card V * H`. -/
theorem hasFiniteHeight_pi {V A : Type*} [Fintype V] [PartialOrder A] {H : ℕ}
    (rank : A → ℕ) (hbound : ∀ a : A, rank a ≤ H)
    (hstrict : ∀ {a b : A}, a < b → rank a < rank b) :
    HasFiniteHeight (V → A) (Fintype.card V * H) := by
  refine hasFiniteHeight_of_rank (fun f => ∑ v : V, rank (f v)) ?_ ?_
  · intro f
    calc
      ∑ v : V, rank (f v) ≤ ∑ _v : V, H := Finset.sum_le_sum (fun v _ => hbound (f v))
      _ = Fintype.card V * H := by simp
  · intro f g hlt
    rw [lt_iff_le_and_ne] at hlt
    rcases hlt with ⟨hle, hne⟩
    have hex : ∃ v : V, f v ≠ g v := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hex with ⟨v₀, hv₀⟩
    apply Finset.sum_lt_sum
    · intro v _
      by_cases heq : f v = g v
      · rw [heq]
      · exact Nat.le_of_lt (hstrict (lt_of_le_of_ne (hle v) heq))
    · exact ⟨v₀, Finset.mem_univ v₀, hstrict (lt_of_le_of_ne (hle v₀) hv₀)⟩

private theorem monotone_has_repeat_of_finiteHeight {A : Type*} [PartialOrder A] {H : ℕ}
    (hH : HasFiniteHeight A H) {c : ℕ → A} (hc : Monotone c) :
    ∃ k ≤ H, c (k + 1) = c k := by
  by_contra h
  push Not at h
  apply hH (fun i => c i.val)
  intro i
  have hle : c i.val ≤ c (i.val + 1) := hc (Nat.le_succ _)
  have hne : c i.val ≠ c (i.val + 1) := fun heq => h i.val (Nat.le_of_lt_succ i.isLt) heq.symm
  exact lt_of_le_of_ne hle hne

/-- Any monotone sequence in a partial order of finite ascending chain height `H` is
eventually stationary (stabilizes permanently at some index `N`). -/
theorem monotone_eventually_stationary_of_finiteHeight {A : Type*} [PartialOrder A] {H : ℕ}
    (hH : HasFiniteHeight A H) {c : ℕ → A} (hc : Monotone c) :
    ∃ N : ℕ, ∀ n ≥ N, c n = c N := by
  by_contra hno
  push Not at hno
  -- Build a strictly increasing subsequence of length `H + 2` by choosing the next strict jump.
  have hnext : ∀ m : ℕ, ∃ n > m, c m < c n := by
    intro m
    rcases hno m with ⟨n, hnm, hne⟩
    refine ⟨n, ?_, lt_of_le_of_ne (hc hnm) (Ne.symm hne)⟩
    rcases lt_or_eq_of_le hnm with hlt | rfl
    · exact hlt
    · exact (hne rfl).elim
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev => Classical.choose (hnext prev))
  have hidx_strict : ∀ k : ℕ, c (idx k) < c (idx (k + 1)) := by
    intro k
    exact (Classical.choose_spec (hnext (idx k))).2
  exact hH (fun i => c (idx i.val)) (fun i => hidx_strict i.val)

/-- **Flagship Theorem 1c — Finite-Chain / ACC Computable Fixpoint Theorem:**
If a complete lattice `A` has finite ascending chain height at most `H`, then for every
monotone abstract transformer `Fa : A →o A`, the least fixpoint `Fa.lfp` is reached in at
most `H` Kleene iterations: `Fa.lfp = Fa^[H] ⊥`. -/
theorem acc_lfp_computable {A : Type*} [CompleteLattice A] {H : ℕ}
    (hH : HasFiniteHeight A H) (Fa : A →o A) :
    Fa.lfp = Fa^[H] ⊥ := by
  rcases monotone_has_repeat_of_finiteHeight hH (kleeneIter_mono Fa) with ⟨k, hkH, hrep⟩
  have hpost : Fa (kleeneIter Fa k) ≤ kleeneIter Fa k := by
    rw [← kleeneIter_succ, hrep]
  have hstab := (kleeneIter_stabilizes_eq_lfp Fa hpost).2 H hkH
  exact hstab.symm

/-- Early-stopping computable Kleene iterator: computes `Fa x` repeatedly for up to `fuel`
steps, halting immediately once `Fa x = x`. -/
def computeLfpFuel {A : Type*} [DecidableEq A] (Fa : A → A) : ℕ → A → A
  | 0, x => x
  | fuel + 1, x =>
      let y := Fa x
      if y = x then x else computeLfpFuel Fa fuel y

/-- Early-stopping `computeLfpFuel` preserves being a fixpoint once reached. -/
theorem computeLfpFuel_eq_of_fixed {A : Type*} [DecidableEq A] (Fa : A → A)
    {x : A} (hfix : Fa x = x) : ∀ fuel : ℕ, computeLfpFuel Fa fuel x = x
  | 0 => rfl
  | fuel + 1 => by
      simp [computeLfpFuel, hfix]

/-- `computeLfpFuel Fa fuel x` always equals `Fa^[k] x` for some `k ≤ fuel`, and either
reaches a fixpoint or exhausts `fuel` iterations. -/
theorem computeLfpFuel_eq_iterate_or_fixed {A : Type*} [DecidableEq A]
    (Fa : A → A) : ∀ (fuel : ℕ) (x : A),
    (∃ k ≤ fuel, computeLfpFuel Fa fuel x = Fa^[k] x ∧ Fa (Fa^[k] x) = Fa^[k] x) ∨
      computeLfpFuel Fa fuel x = Fa^[fuel] x
  | 0, x => Or.inr rfl
  | fuel + 1, x => by
      by_cases h : Fa x = x
      · left
        refine ⟨0, Nat.zero_le _, ?_, h⟩
        simp [computeLfpFuel, h]
      · simp only [computeLfpFuel, h, ↓reduceIte]
        rcases computeLfpFuel_eq_iterate_or_fixed Fa fuel (Fa x) with ⟨k, hk, heq, hfix⟩ | heq
        · left
          refine ⟨k + 1, Nat.succ_le_succ hk, ?_, ?_⟩
          · rw [heq, Function.iterate_succ_apply]
          · rw [Function.iterate_succ_apply]; exact hfix
        · right
          rw [heq, Function.iterate_succ_apply]

/-- On any complete lattice with finite ascending chain height `H`, the computable
early-stopping iterator `computeLfpFuel Fa H ⊥` returns the exact least fixpoint `Fa.lfp`. -/
theorem computeLfpFuel_eq_lfp {A : Type*} [CompleteLattice A] [DecidableEq A] {H : ℕ}
    (hH : HasFiniteHeight A H) (Fa : A →o A) :
    computeLfpFuel Fa H ⊥ = Fa.lfp := by
  rcases computeLfpFuel_eq_iterate_or_fixed Fa H ⊥ with ⟨k, _, heq, hfix⟩ | heq
  · rw [heq]
    have hpost : Fa (kleeneIter Fa k) ≤ kleeneIter Fa k := hfix.le
    exact (kleeneIter_stabilizes_eq_lfp Fa hpost).1
  · rw [heq]
    exact (acc_lfp_computable hH Fa).symm

/-- **Flagship Theorem 1 Summary (Cousot–Cousot Galois Fixpoint Transfer):**
Unifies best-transformer optimality, sound fixpoint transfer, exact forward completeness,
and finite-height computable fixpoints in a single reference statement. -/
theorem cousot77_galois_fixpoint_transfer_summary {C A : Type*}
    [CompleteLattice C] [CompleteLattice A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) (F : C →o C) :
    (IsLeast { Fa : A →o A | SoundAbstraction γ F Fa } (bestAbstractTransformer gc F)) ∧
    (∀ Fa : A →o A, SoundAbstraction γ F Fa → α F.lfp ≤ Fa.lfp ∧ F.lfp ≤ γ Fa.lfp) ∧
    (∀ Fa : A →o A, ExactForwardComplete α F Fa → α F.lfp = Fa.lfp) ∧
    (∀ (H : ℕ), HasFiniteHeight A H → ∀ Fa : A →o A, Fa.lfp = Fa^[H] ⊥) :=
  ⟨(cousot77_best_transformer_optimal gc F).2,
   fun _ h => cousot77_lfp_soundness gc h,
   fun _ h => cousot77_lfp_completeness gc h,
   fun _ hH Fa => acc_lfp_computable hH Fa⟩

end FiniteChainACC

end PNP.Cousot77GaloisLatticeCore
