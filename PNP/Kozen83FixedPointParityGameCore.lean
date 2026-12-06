/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kozen83MuCalcSyntaxKripkeCore
import Mathlib.Data.Finset.Disjoint

/-!
# Modal μ-Calculus: Alternation Depth, Bisimulation Invariance, and Parity-Game Characterization

This module develops the structural metatheory of the propositional modal `μ`-calculus (`L_μ`)
introduced by Dexter Kozen (*"Results on the propositional μ-calculus"*, *Theoretical Computer
Science* 27(3):333–354, December 1983, `doi:10.1016/0304-3975(82)90125-6`), together with the
model-checking parity-game equivalence established by Emerson and Jutla (1991) and surveyed by
Bradfield and Stirling (2007, *Modal Mu-Calculi*). Prior formalizations of bisimulation invariance
and parity games for `L_μ` exist in Coq, Isabelle/HOL, and Lean; this module provides a
self-contained Lean 4 proof directly over `PNP.Kozen83MuCalcSyntaxKripkeCore`.

## Main Definitions and Results

1. **Alternation Depth and Well-Named Formulas (`altDepth`, `IsHML`, `UniqueBinders`)**:
   syntactic `μ`/`ν` alternation depth (`altDepth_dual : altDepth φ.dual = altDepth φ`),
   the Hennessy–Milner fixpoint-free fragment (`IsHML`), and unique-binder well-namedness
   (`UniqueBinders`, preserved by `dual`).
2. **Bisimulation Invariance for ALL of `L_μ` (`IsBisimulation`, `Bisimilar`,
   `kozen83_bisimulation_invariant`)**: proved for arbitrary (including infinite) transition systems
   and arbitrary alternating fixpoint nesting via Knaster–Tarski `OrderHom.lfp_induction` and
   `OrderHom.gfp_induction` on the product lattice `Set S₁ × Set S₂`.
3. **Bipartite Parity Games & Kozen–Emerson–Jutla Model-Checking Game (`ParityGame`, `EvenWins`,
   `OddWins`, `Occ`, `mcParityGame`)**: constructs the concrete model-checking parity game over
   positions `(s, o)` (`o : Occ φ₀` an AST occurrence in `φ₀`) with Even (`∨`/`⟨a⟩`/`μ`) vs. Odd
   (`∧`/`[a]`/`ν`) ownership and depth-ordered even/odd priorities for `ν`/`μ` binders.
4. **Flagship Theorem 1 (`kozen83_mc_parity_game_iff`)**: on every finite `MuLTS` (`Fintype S`)
   and every closed well-named formula `φ₀` of arbitrary alternation depth `k`,
   `s ∈ muDenote M (fun _ => ∅) φ₀ ↔ EvenWins (mcParityGame M φ₀) (.pos s .here)`.
   The forward direction constructs an explicit Kleene-approximant ranking strategy for Even; the
   converse follows by exact game duality (`mcParityGame M φ₀.dual`) and `kozen83_dual_complement`.
-/

namespace PNP.Kozen83FixedPointParityGameCore

open PNP.Kozen83MuCalcSyntaxKripkeCore

/-! ## Section 1: Alternation Depth, HML Fragment, and Unique-Binder Well-Namedness -/

/-- Auxiliary alternation-depth counter parameterized by the enclosing fixpoint polarity:
`none` at top level, `some false` inside a `μ`-block, and `some true` inside a `ν`-block. -/
def altDepthFrom {AP Act : Type} : Option Bool → MuForm AP Act → Nat
  | _, .tt => 0
  | _, .ff => 0
  | _, .atom _ => 0
  | _, .negAtom _ => 0
  | _, .fvar _ => 0
  | pol, .and φ ψ => max (altDepthFrom pol φ) (altDepthFrom pol ψ)
  | pol, .or φ ψ => max (altDepthFrom pol φ) (altDepthFrom pol ψ)
  | pol, .dia _ φ => altDepthFrom pol φ
  | pol, .box _ φ => altDepthFrom pol φ
  | pol, .mu _ φ =>
      match pol with
      | some false => altDepthFrom (some false) φ
      | _ => 1 + altDepthFrom (some false) φ
  | pol, .nu _ φ =>
      match pol with
      | some true => altDepthFrom (some true) φ
      | _ => 1 + altDepthFrom (some true) φ

/-- Syntactic fixpoint alternation depth of a modal `μ`-calculus formula (`0` for fixpoint-free
Hennessy–Milner logic, `1` for alternation-free fixpoints, `2` for Büchi/co-Büchi `νμ`/`μν`). -/
def altDepth {AP Act : Type} (φ : MuForm AP Act) : Nat :=
  altDepthFrom none φ

private theorem altDepthFrom_dual {AP Act : Type} (φ : MuForm AP Act) :
    ∀ pol : Option Bool, altDepthFrom (pol.map (!·)) φ.dual = altDepthFrom pol φ := by
  induction φ with
  | tt | ff | atom _ | negAtom _ | fvar _ => intro _; rfl
  | and φ ψ ih₁ ih₂ =>
      intro pol
      simp only [MuForm.dual, altDepthFrom, ih₁ pol, ih₂ pol]
  | or φ ψ ih₁ ih₂ =>
      intro pol
      simp only [MuForm.dual, altDepthFrom, ih₁ pol, ih₂ pol]
  | dia _ φ ih => intro pol; exact ih pol
  | box _ φ ih => intro pol; exact ih pol
  | mu _ φ ih =>
      intro pol
      cases pol with
      | none =>
          simp only [Option.map_none, MuForm.dual, altDepthFrom]
          have h : altDepthFrom (some true) φ.dual = altDepthFrom (some false) φ :=
            ih (some false)
          rw [h]
      | some b =>
          cases b <;> simp only [Option.map_some, Bool.not_false, Bool.not_true,
            MuForm.dual, altDepthFrom]
          · exact ih (some false)
          · have h : altDepthFrom (some true) φ.dual = altDepthFrom (some false) φ :=
              ih (some false)
            rw [h]
  | nu _ φ ih =>
      intro pol
      cases pol with
      | none =>
          simp only [Option.map_none, MuForm.dual, altDepthFrom]
          have h : altDepthFrom (some false) φ.dual = altDepthFrom (some true) φ :=
            ih (some true)
          rw [h]
      | some b =>
          cases b <;> simp only [Option.map_some, Bool.not_false, Bool.not_true,
            MuForm.dual, altDepthFrom]
          · have h : altDepthFrom (some false) φ.dual = altDepthFrom (some true) φ :=
              ih (some true)
            rw [h]
          · exact ih (some true)

/-- De Morgan dualization preserves syntactic alternation depth: `altDepth φ.dual = altDepth φ`. -/
@[simp] theorem altDepth_dual {AP Act : Type} (φ : MuForm AP Act) :
    altDepth φ.dual = altDepth φ := by
  simpa [altDepth] using altDepthFrom_dual φ none

/-- Predicate characterizing the fixpoint-free Hennessy–Milner Logic (`HML`) fragment of `L_μ`. -/
def IsHML {AP Act : Type} : MuForm AP Act → Prop
  | .tt => True
  | .ff => True
  | .atom _ => True
  | .negAtom _ => True
  | .fvar _ => False
  | .and φ ψ => IsHML φ ∧ IsHML ψ
  | .or φ ψ => IsHML φ ∧ IsHML ψ
  | .dia _ φ => IsHML φ
  | .box _ φ => IsHML φ
  | .mu _ _ => False
  | .nu _ _ => False

/-- Every `HML` formula has alternation depth `0`. -/
theorem altDepth_eq_zero_of_isHML {AP Act : Type} (φ : MuForm AP Act) (h : IsHML φ) :
    altDepth φ = 0 := by
  induction φ with
  | tt | ff | atom _ | negAtom _ => rfl
  | fvar _ => exact False.elim h
  | and _ _ ih₁ ih₂ =>
      change max (altDepth _) (altDepth _) = 0
      rw [ih₁ h.1, ih₂ h.2]; rfl
  | or _ _ ih₁ ih₂ =>
      change max (altDepth _) (altDepth _) = 0
      rw [ih₁ h.1, ih₂ h.2]; rfl
  | dia _ _ ih => exact ih h
  | box _ _ ih => exact ih h
  | mu _ _ => exact False.elim h
  | nu _ _ => exact False.elim h

/-- Every `HML` formula is closed (contains no free fixpoint variables). -/
theorem isClosed_of_isHML {AP Act : Type} (φ : MuForm AP Act) (h : IsHML φ) :
    φ.IsClosed := by
  induction φ with
  | tt | ff | atom _ | negAtom _ => rfl
  | fvar _ => exact False.elim h
  | and _ _ ih₁ ih₂ =>
      simp only [MuForm.IsClosed, MuForm.freeVars]
      rw [ih₁ h.1, ih₂ h.2]; simp
  | or _ _ ih₁ ih₂ =>
      simp only [MuForm.IsClosed, MuForm.freeVars]
      rw [ih₁ h.1, ih₂ h.2]; simp
  | dia _ _ ih => exact ih h
  | box _ _ ih => exact ih h
  | mu _ _ => exact False.elim h
  | nu _ _ => exact False.elim h

/-- `IsHML` is preserved under De Morgan dualization. -/
theorem isHML_dual {AP Act : Type} (φ : MuForm AP Act) : IsHML φ.dual ↔ IsHML φ := by
  induction φ with
  | tt | ff | atom _ | negAtom _ | fvar _ | mu _ _ | nu _ _ => simp [MuForm.dual, IsHML]
  | and _ _ ih₁ ih₂ => simp [MuForm.dual, IsHML, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [MuForm.dual, IsHML, ih₁, ih₂]
  | dia _ _ ih => exact ih
  | box _ _ ih => exact ih

/-- Finite set of all fixpoint variables bound by `μ` or `ν` anywhere in `φ`. -/
def boundVars {AP Act : Type} : MuForm AP Act → Finset Nat
  | .tt => ∅
  | .ff => ∅
  | .atom _ => ∅
  | .negAtom _ => ∅
  | .fvar _ => ∅
  | .and φ ψ => boundVars φ ∪ boundVars ψ
  | .or φ ψ => boundVars φ ∪ boundVars ψ
  | .dia _ φ => boundVars φ
  | .box _ φ => boundVars φ
  | .mu X φ => insert X (boundVars φ)
  | .nu X φ => insert X (boundVars φ)

/-- Dualization preserves `boundVars`. -/
@[simp] theorem boundVars_dual {AP Act : Type} (φ : MuForm AP Act) :
    boundVars φ.dual = boundVars φ := by
  induction φ with
  | tt | ff | atom _ | negAtom _ | fvar _ => rfl
  | and _ _ ih₁ ih₂ => simp [MuForm.dual, boundVars, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [MuForm.dual, boundVars, ih₁, ih₂]
  | dia _ _ ih | box _ _ ih => exact ih
  | mu _ _ ih | nu _ _ ih => simp [MuForm.dual, boundVars, ih]

/-- Well-namedness (Barendregt unique-binder convention): every `μX`/`νX` binder in `φ` uses a
globally distinct variable name, avoiding shadowing across subformulas. -/
def UniqueBinders {AP Act : Type} : MuForm AP Act → Prop
  | .tt => True
  | .ff => True
  | .atom _ => True
  | .negAtom _ => True
  | .fvar _ => True
  | .and φ ψ => UniqueBinders φ ∧ UniqueBinders ψ ∧ Disjoint (boundVars φ) (boundVars ψ)
  | .or φ ψ => UniqueBinders φ ∧ UniqueBinders ψ ∧ Disjoint (boundVars φ) (boundVars ψ)
  | .dia _ φ => UniqueBinders φ
  | .box _ φ => UniqueBinders φ
  | .mu X φ => UniqueBinders φ ∧ X ∉ boundVars φ
  | .nu X φ => UniqueBinders φ ∧ X ∉ boundVars φ

/-- Dualization preserves `UniqueBinders`. -/
theorem uniqueBinders_dual {AP Act : Type} (φ : MuForm AP Act) :
    UniqueBinders φ.dual ↔ UniqueBinders φ := by
  induction φ with
  | tt | ff | atom _ | negAtom _ | fvar _ => exact Iff.rfl
  | and _ _ ih₁ ih₂ => simp [MuForm.dual, UniqueBinders, boundVars_dual, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [MuForm.dual, UniqueBinders, boundVars_dual, ih₁, ih₂]
  | dia _ _ ih | box _ _ ih => exact ih
  | mu _ _ ih | nu _ _ ih => simp [MuForm.dual, UniqueBinders, boundVars_dual, ih]

/-! ## Section 2: Bisimulation Invariance of ALL of `L_μ` -/

/-- A binary relation `R : S₁ → S₂ → Prop` is a strong bisimulation between `M₁` and `M₂` iff
related states satisfy the same atomic propositions and satisfy the forth and back transition
conditions for every action `a : Act`. -/
structure IsBisimulation {S₁ S₂ AP Act : Type}
    (M₁ : MuLTS S₁ AP Act) (M₂ : MuLTS S₂ AP Act) (R : S₁ → S₂ → Prop) : Prop where
  -- Bisimilar states agree on all atomic propositions.
  atom_iff : ∀ s₁ s₂, R s₁ s₂ → ∀ p, s₁ ∈ M₁.val p ↔ s₂ ∈ M₂.val p
  -- Forth condition: every `a`-step in `M₁` is matched by an `a`-step in `M₂`.
  forth : ∀ s₁ s₂ a t₁, R s₁ s₂ → t₁ ∈ M₁.step a s₁ → ∃ t₂ ∈ M₂.step a s₂, R t₁ t₂
  -- Back condition: every `a`-step in `M₂` is matched by an `a`-step in `M₁`.
  back : ∀ s₁ s₂ a t₂, R s₁ s₂ → t₂ ∈ M₂.step a s₂ → ∃ t₁ ∈ M₁.step a s₁, R t₁ t₂

/-- Two states `s₁` in `M₁` and `s₂` in `M₂` are bisimilar if some strong bisimulation relates
them. -/
def Bisimilar {S₁ S₂ AP Act : Type} (M₁ : MuLTS S₁ AP Act) (M₂ : MuLTS S₂ AP Act)
    (s₁ : S₁) (s₂ : S₂) : Prop :=
  ∃ R, IsBisimulation M₁ M₂ R ∧ R s₁ s₂

/-- Two state sets `A₁ ⊆ S₁` and `A₂ ⊆ S₂` respect a relation `R` if `R`-related states have
identical membership in `A₁` and `A₂`. -/
def RRespects {S₁ S₂ : Type} (R : S₁ → S₂ → Prop) (A₁ : Set S₁) (A₂ : Set S₂) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → (s₁ ∈ A₁ ↔ s₂ ∈ A₂)

/-- Two fixpoint environments `ρ₁, ρ₂` respect `R` pointwise on every variable. -/
def EnvRespects {S₁ S₂ : Type} (R : S₁ → S₂ → Prop) (ρ₁ : Nat → Set S₁) (ρ₂ : Nat → Set S₂) :
    Prop :=
  ∀ X, RRespects R (ρ₁ X) (ρ₂ X)

private theorem envRespects_update {S₁ S₂ : Type} {R : S₁ → S₂ → Prop}
    {ρ₁ : Nat → Set S₁} {ρ₂ : Nat → Set S₂} {A₁ : Set S₁} {A₂ : Set S₂}
    (hρ : EnvRespects R ρ₁ ρ₂) (hA : RRespects R A₁ A₂) (X : Nat) :
    EnvRespects R (updateEnv ρ₁ X A₁) (updateEnv ρ₂ X A₂) := by
  intro Y s₁ s₂ hR
  unfold updateEnv
  split_ifs
  · exact hA s₁ s₂ hR
  · exact hρ Y s₁ s₂ hR

private def prodHom {S₁ S₂ : Type} (f₁ : Set S₁ →o Set S₁) (f₂ : Set S₂ →o Set S₂) :
    (Set S₁ × Set S₂) →o (Set S₁ × Set S₂) where
  toFun p := (f₁ p.1, f₂ p.2)
  monotone' _ _ h := Prod.le_def.mpr ⟨f₁.monotone (Prod.le_def.mp h).1,
    f₂.monotone (Prod.le_def.mp h).2⟩

private theorem lfp_prodHom {S₁ S₂ : Type} (f₁ : Set S₁ →o Set S₁) (f₂ : Set S₂ →o Set S₂) :
    (prodHom f₁ f₂).lfp = (f₁.lfp, f₂.lfp) := by
  apply le_antisymm
  · exact (prodHom f₁ f₂).lfp_le (Prod.le_def.mpr ⟨f₁.map_lfp.le, f₂.map_lfp.le⟩)
  · have hfix := (prodHom f₁ f₂).map_lfp
    exact Prod.le_def.mpr
      ⟨f₁.lfp_le (congrArg Prod.fst hfix).le, f₂.lfp_le (congrArg Prod.snd hfix).le⟩

private theorem gfp_prodHom {S₁ S₂ : Type} (f₁ : Set S₁ →o Set S₁) (f₂ : Set S₂ →o Set S₂) :
    (prodHom f₁ f₂).gfp = (f₁.gfp, f₂.gfp) := by
  apply le_antisymm
  · have hfix := (prodHom f₁ f₂).map_gfp
    exact Prod.le_def.mpr
      ⟨f₁.le_gfp (congrArg Prod.fst hfix).ge, f₂.le_gfp (congrArg Prod.snd hfix).ge⟩
  · exact (prodHom f₁ f₂).le_gfp (Prod.le_def.mpr ⟨f₁.map_gfp.ge, f₂.map_gfp.ge⟩)

/-- **Bisimulation Invariance for Open `L_μ` Formulas:**
if `R` is a bisimulation between `M₁` and `M₂` (of arbitrary, possibly infinite cardinality) and
environments `ρ₁, ρ₂` respect `R`, then `⟦φ⟧^{M₁}_{ρ₁}` and `⟦φ⟧^{M₂}_{ρ₂}` respect `R` for EVERY
modal `μ`-calculus formula `φ` (including arbitrary alternating `μ`/`ν` nesting). -/
theorem kozen83_bisimulation_invariant_env {S₁ S₂ AP Act : Type}
    (M₁ : MuLTS S₁ AP Act) (M₂ : MuLTS S₂ AP Act) (R : S₁ → S₂ → Prop)
    (hB : IsBisimulation M₁ M₂ R) (φ : MuForm AP Act) :
    ∀ {ρ₁ : Nat → Set S₁} {ρ₂ : Nat → Set S₂},
      EnvRespects R ρ₁ ρ₂ → RRespects R (muDenote M₁ ρ₁ φ) (muDenote M₂ ρ₂ φ) := by
  induction φ with
  | tt => intro _ _ _ _ _ _; simp
  | ff => intro _ _ _ _ _ _; simp
  | atom p => intro _ _ _ s₁ s₂ hR; exact hB.atom_iff s₁ s₂ hR p
  | negAtom p => intro _ _ _ s₁ s₂ hR; exact not_congr (hB.atom_iff s₁ s₂ hR p)
  | fvar X => intro _ _ hρ; exact hρ X
  | and _ _ ih₁ ih₂ =>
      intro _ _ hρ s₁ s₂ hR
      exact and_congr (ih₁ hρ s₁ s₂ hR) (ih₂ hρ s₁ s₂ hR)
  | or _ _ ih₁ ih₂ =>
      intro _ _ hρ s₁ s₂ hR
      exact or_congr (ih₁ hρ s₁ s₂ hR) (ih₂ hρ s₁ s₂ hR)
  | dia a _ ih =>
      intro _ _ hρ s₁ s₂ hR
      constructor
      · rintro ⟨t₁, ht₁, hmem⟩
        obtain ⟨t₂, ht₂, hRt⟩ := hB.forth s₁ s₂ a t₁ hR ht₁
        exact ⟨t₂, ht₂, (ih hρ t₁ t₂ hRt).mp hmem⟩
      · rintro ⟨t₂, ht₂, hmem⟩
        obtain ⟨t₁, ht₁, hRt⟩ := hB.back s₁ s₂ a t₂ hR ht₂
        exact ⟨t₁, ht₁, (ih hρ t₁ t₂ hRt).mpr hmem⟩
  | box a _ ih =>
      intro _ _ hρ s₁ s₂ hR
      constructor
      · intro hall t₂ ht₂
        obtain ⟨t₁, ht₁, hRt⟩ := hB.back s₁ s₂ a t₂ hR ht₂
        exact (ih hρ t₁ t₂ hRt).mp (hall t₁ ht₁)
      · intro hall t₁ ht₁
        obtain ⟨t₂, ht₂, hRt⟩ := hB.forth s₁ s₂ a t₁ hR ht₁
        exact (ih hρ t₁ t₂ hRt).mpr (hall t₂ ht₂)
  | mu X φ ih =>
      intro ρ₁ ρ₂ hρ
      let f₁ := muStepHom M₁ ρ₁ X φ
      let f₂ := muStepHom M₂ ρ₂ X φ
      let fp := prodHom f₁ f₂
      have hresp : RRespects R fp.lfp.1 fp.lfp.2 := by
        refine fp.lfp_induction (p := fun p => RRespects R p.1 p.2) ?_ ?_
        · intro p hp _
          exact ih (envRespects_update hρ hp X)
        · intro T hT s₁ s₂ hR
          rw [Prod.fst_sSup, Prod.snd_sSup, Set.sSup_eq_sUnion, Set.sSup_eq_sUnion]
          simp only [Set.mem_sUnion, Set.mem_image]
          constructor
          · rintro ⟨_, ⟨p, hpT, rfl⟩, hs₁⟩
            exact ⟨p.2, ⟨p, hpT, rfl⟩, (hT p hpT s₁ s₂ hR).mp hs₁⟩
          · rintro ⟨_, ⟨p, hpT, rfl⟩, hs₂⟩
            exact ⟨p.1, ⟨p, hpT, rfl⟩, (hT p hpT s₁ s₂ hR).mpr hs₂⟩
      change RRespects R f₁.lfp f₂.lfp
      have hprod := lfp_prodHom f₁ f₂
      rw [hprod] at hresp
      exact hresp
  | nu X φ ih =>
      intro ρ₁ ρ₂ hρ
      let f₁ := muStepHom M₁ ρ₁ X φ
      let f₂ := muStepHom M₂ ρ₂ X φ
      let fp := prodHom f₁ f₂
      have hresp : RRespects R fp.gfp.1 fp.gfp.2 := by
        refine fp.gfp_induction (p := fun p => RRespects R p.1 p.2) ?_ ?_
        · intro p hp _
          exact ih (envRespects_update hρ hp X)
        · intro T hT s₁ s₂ hR
          rw [Prod.fst_sInf, Prod.snd_sInf, Set.sInf_eq_sInter, Set.sInf_eq_sInter]
          simp only [Set.mem_sInter, Set.mem_image]
          constructor
          · rintro hall _ ⟨p, hpT, rfl⟩
            exact (hT p hpT s₁ s₂ hR).mp (hall p.1 ⟨p, hpT, rfl⟩)
          · rintro hall _ ⟨p, hpT, rfl⟩
            exact (hT p hpT s₁ s₂ hR).mpr (hall p.2 ⟨p, hpT, rfl⟩)
      change RRespects R f₁.gfp f₂.gfp
      have hprod := gfp_prodHom f₁ f₂
      rw [hprod] at hresp
      exact hresp

/-- **Bisimulation Invariance of Closed `L_μ` Formulas (`kozen83_bisimulation_invariant`):**
bisimilar states satisfy the exact same closed modal `μ`-calculus formulas (of arbitrary
alternation depth, on arbitrary transition systems). -/
theorem kozen83_bisimulation_invariant {S₁ S₂ AP Act : Type}
    (M₁ : MuLTS S₁ AP Act) (M₂ : MuLTS S₂ AP Act) {s₁ : S₁} {s₂ : S₂}
    (hbis : Bisimilar M₁ M₂ s₁ s₂) (φ : MuForm AP Act) (hclosed : φ.IsClosed)
    (ρ₁ : Nat → Set S₁) (ρ₂ : Nat → Set S₂) :
    s₁ ∈ muDenote M₁ ρ₁ φ ↔ s₂ ∈ muDenote M₂ ρ₂ φ := by
  obtain ⟨R, hB, hR⟩ := hbis
  rw [muDenote_closed M₁ hclosed ρ₁ (fun _ => ∅),
      muDenote_closed M₂ hclosed ρ₂ (fun _ => ∅)]
  have hempty : EnvRespects R (fun _ => ∅) (fun _ => ∅) := fun _ _ _ _ => Iff.rfl
  exact kozen83_bisimulation_invariant_env M₁ M₂ R hB φ hempty s₁ s₂ hR

/-! ## Section 3: Parity Games and Reversed-History Strategies -/

/-- The two players of a parity game: `even` (Verifier / Eloise) and `odd` (Refuter / Abelard). -/
inductive Player : Type where
  -- Player Even (seeks an even maximum priority occurring infinitely often).
  | even : Player
  -- Player Odd (seeks an odd maximum priority occurring infinitely often).
  | odd : Player
  deriving DecidableEq, Repr

namespace Player

/-- Swap Even and Odd players. -/
def dual : Player → Player
  | .even => .odd
  | .odd => .even

/-- Player dualization is an involution. -/
@[simp] theorem dual_dual (p : Player) : p.dual.dual = p := by
  cases p <;> rfl

end Player

/-- A bipartite parity game over vertex type `V` with player ownership, directed transition
relation `edge`, and non-negative integer priorities `prio`. -/
structure ParityGame (V : Type) where
  -- Owner of each vertex (`even` or `odd`).
  owner : V → Player
  -- Directed edge relation between game positions.
  edge : V → V → Prop
  -- Parity priority assigned to each position.
  prio : V → Nat

/-- Predicate asserting that `P : Nat → Prop` holds for infinitely many indices. -/
def InfOften (P : Nat → Prop) : Prop := ∀ N : Nat, ∃ i ≥ N, P i

/-- Predicate asserting that `P : Nat → Prop` holds for all sufficiently large indices. -/
def Eventually (P : Nat → Prop) : Prop := ∃ N : Nat, ∀ i ≥ N, P i

/-- An infinite sequence `π : Nat → V` is a valid play from `v₀` in `G` iff it starts at `v₀`
and follows edges of `G` at every step. -/
def IsPlay {V : Type} (G : ParityGame V) (v₀ : V) (π : Nat → V) : Prop :=
  π 0 = v₀ ∧ ∀ i : Nat, G.edge (π i) (π (i + 1))

/-- Even wins an infinite play `π` in `G` iff the maximum priority occurring infinitely often
exists and is even. -/
def EvenWinsPlay {V : Type} (G : ParityGame V) (π : Nat → V) : Prop :=
  ∃ c : Nat, c % 2 = 0 ∧ InfOften (fun i => G.prio (π i) = c) ∧
    Eventually (fun i => G.prio (π i) ≤ c)

/-- Odd wins an infinite play `π` in `G` iff the maximum priority occurring infinitely often
exists and is odd. -/
def OddWinsPlay {V : Type} (G : ParityGame V) (π : Nat → V) : Prop :=
  ∃ c : Nat, c % 2 = 1 ∧ InfOften (fun i => G.prio (π i) = c) ∧
    Eventually (fun i => G.prio (π i) ≤ c)

/-- No infinite play can be won simultaneously by Even and Odd. -/
theorem not_evenWinsPlay_and_oddWinsPlay {V : Type} (G : ParityGame V) (π : Nat → V) :
    ¬ (EvenWinsPlay G π ∧ OddWinsPlay G π) := by
  rintro ⟨⟨c₁, he₁, hinf₁, ⟨N₁, hle₁⟩⟩, ⟨c₂, ho₂, hinf₂, ⟨N₂, hle₂⟩⟩⟩
  obtain ⟨i₁, hi₁, hpi₁⟩ := hinf₁ N₂
  obtain ⟨i₂, hi₂, hpi₂⟩ := hinf₂ N₁
  have h12 : c₁ ≤ c₂ := hpi₁ ▸ hle₂ i₁ hi₁
  have h21 : c₂ ≤ c₁ := hpi₂ ▸ hle₁ i₂ hi₂
  omega

/-- Reversed finite play prefix `[π k, π (k - 1), ..., π 0]`. -/
def revPrefix {V : Type} (π : Nat → V) : Nat → List V
  | 0 => [π 0]
  | k + 1 => π (k + 1) :: revPrefix π k

/-- Inductive characterization of valid reversed play prefixes starting at `v₀`. -/
inductive ValidPrefix {V : Type} (G : ParityGame V) (v₀ : V) : List V → Prop where
  -- Single-vertex starting prefix `[v₀]`.
  | base : ValidPrefix G v₀ [v₀]
  -- Extending a valid prefix ending at `v` along an edge `v → u`.
  | step {u v : V} {rest : List V} :
      ValidPrefix G v₀ (v :: rest) → G.edge v u → ValidPrefix G v₀ (u :: v :: rest)

private theorem validPrefix_edge {V : Type} {G : ParityGame V} {v₀ u v : V} {rest : List V}
    (h : ValidPrefix G v₀ (u :: v :: rest)) : G.edge v u := by
  cases h with
  | step _ hedge => exact hedge

/-- Inductive characterization of reversed prefixes conforming to strategy `σ` for player `p`. -/
inductive ConformsPrefix {V : Type} (G : ParityGame V) (p : Player) (σ : List V → V) :
    List V → Prop where
  -- Single-vertex prefix trivially conforms to any strategy.
  | base (v : V) : ConformsPrefix G p σ [v]
  -- Extending a conforming prefix ending at `v` respects `σ` whenever `G.owner v = p`.
  | step {u v : V} {rest : List V} :
      ConformsPrefix G p σ (v :: rest) →
      (G.owner v = p → u = σ (v :: rest)) →
      ConformsPrefix G p σ (u :: v :: rest)

/-- A strategy `σ : List V → V` is valid for player `p` from `v₀` iff at every reachable
conforming prefix ending at a `p`-owned vertex `v`, `σ` chooses a legal edge out of `v`. -/
def IsValidStrategy {V : Type} (G : ParityGame V) (p : Player) (v₀ : V) (σ : List V → V) : Prop :=
  ∀ v rest, ValidPrefix G v₀ (v :: rest) → ConformsPrefix G p σ (v :: rest) →
    G.owner v = p → G.edge v (σ (v :: rest))

/-- An infinite play `π` conforms to strategy `σ` for player `p` iff at every step `i` owned by
`p`, `π (i + 1) = σ (revPrefix π i)`. -/
def ConformsTo {V : Type} (G : ParityGame V) (p : Player) (σ : List V → V) (π : Nat → V) : Prop :=
  ∀ i : Nat, G.owner (π i) = p → π (i + 1) = σ (revPrefix π i)

/-- Player Even has a winning strategy in `G` from starting vertex `v₀`. -/
def EvenWins {V : Type} (G : ParityGame V) (v₀ : V) : Prop :=
  ∃ σ : List V → V, IsValidStrategy G .even v₀ σ ∧
    ∀ π, IsPlay G v₀ π → ConformsTo G .even σ π → EvenWinsPlay G π

/-- Player Odd has a winning strategy in `G` from starting vertex `v₀`. -/
def OddWins {V : Type} (G : ParityGame V) (v₀ : V) : Prop :=
  ∃ σ : List V → V, IsValidStrategy G .odd v₀ σ ∧
    ∀ π, IsPlay G v₀ π → ConformsTo G .odd σ π → OddWinsPlay G π

private def jointPref {V : Type} (G : ParityGame V) (v₀ : V)
    (σE σO : List V → V) : Nat → {l : List V // l ≠ []}
  | 0 => ⟨[v₀], List.cons_ne_nil _ _⟩
  | k + 1 =>
      let prev := jointPref G v₀ σE σO k
      let v := prev.1.head prev.2
      let u := match G.owner v with
        | .even => σE prev.1
        | .odd => σO prev.1
      ⟨u :: prev.1, List.cons_ne_nil _ _⟩

/-- In any parity game, Even and Odd cannot both have winning strategies from the same vertex. -/
theorem not_evenWins_and_oddWins {V : Type} (G : ParityGame V) (v₀ : V) :
    ¬ (EvenWins G v₀ ∧ OddWins G v₀) := by
  rintro ⟨⟨σE, hvE, hwE⟩, ⟨σO, hvO, hwO⟩⟩
  let pref := jointPref G v₀ σE σO
  let π : Nat → V := fun k => (pref k).1.head (pref k).2
  have hrev : ∀ k, revPrefix π k = (pref k).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [revPrefix, ih]; rfl
  have hprops : ∀ k, ValidPrefix G v₀ (pref k).1 ∧
      ConformsPrefix G .even σE (pref k).1 ∧ ConformsPrefix G .odd σO (pref k).1 := by
    intro k
    induction k with
    | zero => exact ⟨.base, .base v₀, .base v₀⟩
    | succ k ih =>
        obtain ⟨hvp, hcE, hcO⟩ := ih
        cases hl : (pref k).1 with
        | nil => exact absurd hl (pref k).2
        | cons v rest =>
            rw [hl] at hvp hcE hcO
            have hhead : (pref k).1.head (pref k).2 = v := by simp [hl]
            have hnext : (pref (k + 1)).1 =
                (match G.owner v with | .even => σE (v :: rest) | .odd => σO (v :: rest)) ::
                  v :: rest := by
              change (match G.owner ((pref k).1.head (pref k).2) with
                | .even => σE (pref k).1 | .odd => σO (pref k).1) :: (pref k).1 = _
              rw [hhead, hl]
            rw [hnext]
            cases ho : G.owner v with
            | even =>
                refine ⟨.step hvp (hvE v rest hvp hcE ho),
                  .step hcE (fun _ => rfl),
                  .step hcO (fun h => by rw [ho] at h; cases h)⟩
            | odd =>
                refine ⟨.step hvp (hvO v rest hvp hcO ho),
                  .step hcE (fun h => by rw [ho] at h; cases h),
                  .step hcO (fun _ => rfl)⟩
  have hplay : IsPlay G v₀ π := by
    refine ⟨rfl, fun i => ?_⟩
    obtain ⟨hvp, _, _⟩ := hprops (i + 1)
    rw [← hrev (i + 1)] at hvp
    change ValidPrefix G v₀ (π (i + 1) :: revPrefix π i) at hvp
    cases hrev_i : revPrefix π i with
    | nil => cases i <;> simp [revPrefix] at hrev_i
    | cons v rest =>
        have hv : v = π i := by
          cases i <;> simp [revPrefix] at hrev_i <;> exact hrev_i.1.symm
        rw [hrev_i, hv] at hvp
        exact validPrefix_edge hvp
  have hconfE : ConformsTo G .even σE π := by
    intro i ho
    rw [hrev i]
    have hpi : π i = (pref i).1.head (pref i).2 := rfl
    change (match G.owner ((pref i).1.head (pref i).2) with
      | .even => σE (pref i).1 | .odd => σO (pref i).1) = σE (pref i).1
    rw [← hpi, ho]
  have hconfO : ConformsTo G .odd σO π := by
    intro i ho
    rw [hrev i]
    have hpi : π i = (pref i).1.head (pref i).2 := rfl
    change (match G.owner ((pref i).1.head (pref i).2) with
      | .even => σE (pref i).1 | .odd => σO (pref i).1) = σO (pref i).1
    rw [← hpi, ho]
  exact not_evenWinsPlay_and_oddWinsPlay G π ⟨hwE π hplay hconfE, hwO π hplay hconfO⟩

/-- Helper lemma: every bounded sequence `d : Nat → Nat` (`∀ i, d i < B`) has a minimum value
occurring infinitely often. -/
theorem exists_min_infOften {B : Nat} {d : Nat → Nat} (hb : ∀ i, d i < B) :
    ∃ m < B, InfOften (fun i => d i = m) ∧ Eventually (fun i => m ≤ d i) := by
  classical
  have hex : ∃ m, InfOften (fun i => d i = m) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ m < B, ∃ N, ∀ i ≥ N, d i ≠ m := by
      intro m _
      have hm := hnone m
      unfold InfOften at hm
      push Not at hm
      exact hm
    have hbound : ∀ k ≤ B, ∃ N, ∀ i ≥ N, ∀ m < k, d i ≠ m := by
      intro k hk
      induction k with
      | zero => exact ⟨0, fun _ _ _ hm => absurd hm (Nat.not_lt_zero _)⟩
      | succ k ih =>
          obtain ⟨N₁, hN₁⟩ := ih (Nat.le_of_succ_le hk)
          obtain ⟨N₂, hN₂⟩ := hall k hk
          refine ⟨max N₁ N₂, fun i hi m hm => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact hN₁ i (le_trans (Nat.le_max_left _ _) hi) m hlt
          · exact hN₂ i (le_trans (Nat.le_max_right _ _) hi)
    obtain ⟨N, hN⟩ := hbound B le_rfl
    exact hN N le_rfl (d N) (hb N) rfl
  let m := Nat.find hex
  have hm_inf : InfOften (fun i => d i = m) := Nat.find_spec hex
  have hm_lt : m < B := by
    obtain ⟨i, _, hi⟩ := hm_inf 0
    exact hi ▸ hb i
  have hm_ev : Eventually (fun i => m ≤ d i) := by
    have hlt_fin : ∀ k ≤ m, ∃ N, ∀ i ≥ N, k ≤ d i := by
      intro k hk
      induction k with
      | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
      | succ k ih =>
          obtain ⟨N₁, hN₁⟩ := ih (Nat.le_of_succ_le hk)
          have hnot : ¬ InfOften (fun i => d i = k) := Nat.find_min hex (Nat.lt_of_succ_le hk)
          unfold InfOften at hnot
          push Not at hnot
          obtain ⟨N₂, hN₂⟩ := hnot
          refine ⟨max N₁ N₂, fun i hi => ?_⟩
          have hge := hN₁ i (le_trans (Nat.le_max_left _ _) hi)
          have hne := hN₂ i (le_trans (Nat.le_max_right _ _) hi)
          omega
    exact hlt_fin m le_rfl
  exact ⟨m, hm_lt, hm_inf, hm_ev⟩

/-! ## Section 4: AST Subformula Occurrences (`Occ`) and Tree Structure -/

/-- A concrete path locating a subformula occurrence inside a root formula `φ : MuForm AP Act`. -/
inductive Occ {AP Act : Type} : MuForm AP Act → Type where
  -- The root occurrence itself.
  | here {φ} : Occ φ
  -- Left child of `and φ ψ`.
  | andL {φ ψ} : Occ φ → Occ (.and φ ψ)
  -- Right child of `and φ ψ`.
  | andR {φ ψ} : Occ ψ → Occ (.and φ ψ)
  -- Left child of `or φ ψ`.
  | orL {φ ψ} : Occ φ → Occ (.or φ ψ)
  -- Right child of `or φ ψ`.
  | orR {φ ψ} : Occ ψ → Occ (.or φ ψ)
  -- Body of `dia a φ`.
  | diaB {a φ} : Occ φ → Occ (.dia a φ)
  -- Body of `box a φ`.
  | boxB {a φ} : Occ φ → Occ (.box a φ)
  -- Body of `mu X φ`.
  | muB {X φ} : Occ φ → Occ (.mu X φ)
  -- Body of `nu X φ`.
  | nuB {X φ} : Occ φ → Occ (.nu X φ)
  deriving DecidableEq

namespace Occ

variable {AP Act : Type}

/-- The subformula located at occurrence `o : Occ φ`. -/
def subAt : {φ : MuForm AP Act} → Occ φ → MuForm AP Act
  | φ, .here => φ
  | _, .andL o => subAt o
  | _, .andR o => subAt o
  | _, .orL o => subAt o
  | _, .orR o => subAt o
  | _, .diaB o => subAt o
  | _, .boxB o => subAt o
  | _, .muB o => subAt o
  | _, .nuB o => subAt o

/-- Tree depth of occurrence `o : Occ φ` from the root (`depth .here = 0`). -/
def depth : {φ : MuForm AP Act} → Occ φ → Nat
  | _, .here => 0
  | _, .andL o => depth o + 1
  | _, .andR o => depth o + 1
  | _, .orL o => depth o + 1
  | _, .orR o => depth o + 1
  | _, .diaB o => depth o + 1
  | _, .boxB o => depth o + 1
  | _, .muB o => depth o + 1
  | _, .nuB o => depth o + 1

/-- Every occurrence has `depth o < φ.size`. -/
theorem depth_lt_size : {φ : MuForm AP Act} → (o : Occ φ) → o.depth < φ.size
  | φ, .here => φ.size_pos
  | .and _ _, .andL o => by have h := depth_lt_size o; simp only [depth, MuForm.size]; omega
  | .and _ _, .andR o => by have h := depth_lt_size o; simp only [depth, MuForm.size]; omega
  | .or _ _, .orL o => by have h := depth_lt_size o; simp only [depth, MuForm.size]; omega
  | .or _ _, .orR o => by have h := depth_lt_size o; simp only [depth, MuForm.size]; omega
  | .dia _ _, .diaB o => by have h := depth_lt_size o; simp only [depth, MuForm.size]; omega
  | .box _ _, .boxB o => by have h := depth_lt_size o; simp only [depth, MuForm.size]; omega
  | .mu _ _, .muB o => by have h := depth_lt_size o; simp only [depth, MuForm.size]; omega
  | .nu _ _, .nuB o => by have h := depth_lt_size o; simp only [depth, MuForm.size]; omega

/-- Compose an occurrence `o : Occ φ` with an occurrence `p : Occ (subAt o)` inside its subtree. -/
def plug : {φ : MuForm AP Act} → (o : Occ φ) → Occ (subAt o) → Occ φ
  | _, .here, p => p
  | _, .andL o, p => .andL (plug o p)
  | _, .andR o, p => .andR (plug o p)
  | _, .orL o, p => .orL (plug o p)
  | _, .orR o, p => .orR (plug o p)
  | _, .diaB o, p => .diaB (plug o p)
  | _, .boxB o, p => .boxB (plug o p)
  | _, .muB o, p => .muB (plug o p)
  | _, .nuB o, p => .nuB (plug o p)

/-- Plugging `.here` is the identity. -/
@[simp] theorem plug_here : {φ : MuForm AP Act} → (o : Occ φ) → plug o .here = o
  | _, .here => rfl
  | _, .andL o => congrArg Occ.andL (plug_here o)
  | _, .andR o => congrArg Occ.andR (plug_here o)
  | _, .orL o => congrArg Occ.orL (plug_here o)
  | _, .orR o => congrArg Occ.orR (plug_here o)
  | _, .diaB o => congrArg Occ.diaB (plug_here o)
  | _, .boxB o => congrArg Occ.boxB (plug_here o)
  | _, .muB o => congrArg Occ.muB (plug_here o)
  | _, .nuB o => congrArg Occ.nuB (plug_here o)

/-- `subAt` of a plugged occurrence equals `subAt` of the suffix. -/
@[simp] theorem subAt_plug : {φ : MuForm AP Act} → (o : Occ φ) → (p : Occ (subAt o)) →
    subAt (plug o p) = subAt p
  | _, .here, _ => rfl
  | _, .andL o, p => subAt_plug o p
  | _, .andR o, p => subAt_plug o p
  | _, .orL o, p => subAt_plug o p
  | _, .orR o, p => subAt_plug o p
  | _, .diaB o, p => subAt_plug o p
  | _, .boxB o, p => subAt_plug o p
  | _, .muB o, p => subAt_plug o p
  | _, .nuB o, p => subAt_plug o p

/-- Depth adds under `plug`. -/
@[simp] theorem depth_plug : {φ : MuForm AP Act} → (o : Occ φ) → (p : Occ (subAt o)) →
    depth (plug o p) = depth o + depth p
  | _, .here, p => (Nat.zero_add p.depth).symm
  | _, .andL o, p => (congrArg (· + 1) (depth_plug o p)).trans (Nat.add_right_comm _ _ _)
  | _, .andR o, p => (congrArg (· + 1) (depth_plug o p)).trans (Nat.add_right_comm _ _ _)
  | _, .orL o, p => (congrArg (· + 1) (depth_plug o p)).trans (Nat.add_right_comm _ _ _)
  | _, .orR o, p => (congrArg (· + 1) (depth_plug o p)).trans (Nat.add_right_comm _ _ _)
  | _, .diaB o, p => (congrArg (· + 1) (depth_plug o p)).trans (Nat.add_right_comm _ _ _)
  | _, .boxB o, p => (congrArg (· + 1) (depth_plug o p)).trans (Nat.add_right_comm _ _ _)
  | _, .muB o, p => (congrArg (· + 1) (depth_plug o p)).trans (Nat.add_right_comm _ _ _)
  | _, .nuB o, p => (congrArg (· + 1) (depth_plug o p)).trans (Nat.add_right_comm _ _ _)

/-- `plug` is associative. -/
theorem plug_plug : {φ : MuForm AP Act} → (o : Occ φ) → (p : Occ (subAt o)) →
    (q : Occ (subAt (plug o p))) →
    plug (plug o p) q = plug o (plug p ((subAt_plug o p) ▸ q))
  | _, .here, _, _ => rfl
  | _, .andL o, p, q => congrArg Occ.andL (plug_plug o p q)
  | _, .andR o, p, q => congrArg Occ.andR (plug_plug o p q)
  | _, .orL o, p, q => congrArg Occ.orL (plug_plug o p q)
  | _, .orR o, p, q => congrArg Occ.orR (plug_plug o p q)
  | _, .diaB o, p, q => congrArg Occ.diaB (plug_plug o p q)
  | _, .boxB o, p, q => congrArg Occ.boxB (plug_plug o p q)
  | _, .muB o, p, q => congrArg Occ.muB (plug_plug o p q)
  | _, .nuB o, p, q => congrArg Occ.nuB (plug_plug o p q)

/-- `IsAncestor o₁ o₂` holds iff `o₂` lies in the subtree rooted at `o₁`. -/
def IsAncestor {φ : MuForm AP Act} (o₁ o₂ : Occ φ) : Prop :=
  ∃ p : Occ (subAt o₁), plug o₁ p = o₂

/-- `StrictAncestor o₁ o₂` holds iff `o₁` is an ancestor of `o₂` and `o₁ ≠ o₂`. -/
def StrictAncestor {φ : MuForm AP Act} (o₁ o₂ : Occ φ) : Prop :=
  IsAncestor o₁ o₂ ∧ o₁ ≠ o₂

/-- Reflexivity of `IsAncestor`. -/
theorem isAncestor_refl {φ : MuForm AP Act} (o : Occ φ) : IsAncestor o o :=
  ⟨.here, plug_here o⟩

/-- Transitivity of `IsAncestor`. -/
theorem isAncestor_trans {φ : MuForm AP Act} {o₁ o₂ o₃ : Occ φ}
    (h₁₂ : IsAncestor o₁ o₂) (h₂₃ : IsAncestor o₂ o₃) : IsAncestor o₁ o₃ := by
  obtain ⟨p, rfl⟩ := h₁₂
  obtain ⟨q, rfl⟩ := h₂₃
  exact ⟨plug p ((subAt_plug o₁ p) ▸ q), (plug_plug o₁ p q).symm⟩

/-- An ancestor has depth `≤` its descendant. -/
theorem depth_le_of_isAncestor {φ : MuForm AP Act} {o₁ o₂ : Occ φ}
    (h : IsAncestor o₁ o₂) : o₁.depth ≤ o₂.depth := by
  obtain ⟨p, rfl⟩ := h
  rw [depth_plug]
  exact Nat.le_add_right _ _

/-- An occurrence of depth `0` must be `.here`. -/
theorem eq_here_of_depth_zero : {φ : MuForm AP Act} → {o : Occ φ} → o.depth = 0 → o = .here
  | _, .here, _ => rfl
  | _, .andL _, h | _, .andR _, h | _, .orL _, h | _, .orR _, h
  | _, .diaB _, h | _, .boxB _, h | _, .muB _, h | _, .nuB _, h => by simp [depth] at h

/-- If `IsAncestor o₁ o₂` and `o₁.depth = o₂.depth`, then `o₁ = o₂`. -/
theorem eq_of_isAncestor_of_depth_eq {φ : MuForm AP Act} {o₁ o₂ : Occ φ}
    (h : IsAncestor o₁ o₂) (hd : o₁.depth = o₂.depth) : o₁ = o₂ := by
  obtain ⟨p, rfl⟩ := h
  rw [depth_plug] at hd
  have hp0 : p.depth = 0 := by omega
  rw [eq_here_of_depth_zero hp0, plug_here]

/-- Strict ancestors have strictly smaller depth. -/
theorem depth_lt_of_strictAncestor {φ : MuForm AP Act} {o₁ o₂ : Occ φ}
    (h : StrictAncestor o₁ o₂) : o₁.depth < o₂.depth := by
  have hle := depth_le_of_isAncestor h.1
  have hne : o₁.depth ≠ o₂.depth := fun heq => h.2 (eq_of_isAncestor_of_depth_eq h.1 heq)
  omega

/-- Ancestor comparability in a tree: any two ancestors of the same node `o` are comparable. -/
theorem isAncestor_total_of_common_desc : {φ : MuForm AP Act} → {o₁ o₂ o : Occ φ} →
    IsAncestor o₁ o → IsAncestor o₂ o → IsAncestor o₁ o₂ ∨ IsAncestor o₂ o₁
  | _, .here, o₂, _, _, _ => Or.inl ⟨o₂, rfl⟩
  | _, o₁, .here, _, _, _ => Or.inr ⟨o₁, rfl⟩
  | _, .andL a, .andL b, .andL c, ⟨p, hp⟩, ⟨q, hq⟩ => by
      simp only [plug, Occ.andL.injEq] at hp hq
      rcases isAncestor_total_of_common_desc (o := c) ⟨p, hp⟩ ⟨q, hq⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg Occ.andL hr⟩
      · exact Or.inr ⟨r, congrArg Occ.andL hr⟩
  | _, .andR a, .andR b, .andR c, ⟨p, hp⟩, ⟨q, hq⟩ => by
      simp only [plug, Occ.andR.injEq] at hp hq
      rcases isAncestor_total_of_common_desc (o := c) ⟨p, hp⟩ ⟨q, hq⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg Occ.andR hr⟩
      · exact Or.inr ⟨r, congrArg Occ.andR hr⟩
  | _, .orL a, .orL b, .orL c, ⟨p, hp⟩, ⟨q, hq⟩ => by
      simp only [plug, Occ.orL.injEq] at hp hq
      rcases isAncestor_total_of_common_desc (o := c) ⟨p, hp⟩ ⟨q, hq⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg Occ.orL hr⟩
      · exact Or.inr ⟨r, congrArg Occ.orL hr⟩
  | _, .orR a, .orR b, .orR c, ⟨p, hp⟩, ⟨q, hq⟩ => by
      simp only [plug, Occ.orR.injEq] at hp hq
      rcases isAncestor_total_of_common_desc (o := c) ⟨p, hp⟩ ⟨q, hq⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg Occ.orR hr⟩
      · exact Or.inr ⟨r, congrArg Occ.orR hr⟩
  | _, .diaB a, .diaB b, .diaB c, ⟨p, hp⟩, ⟨q, hq⟩ => by
      simp only [plug, Occ.diaB.injEq] at hp hq
      rcases isAncestor_total_of_common_desc (o := c) ⟨p, hp⟩ ⟨q, hq⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg Occ.diaB hr⟩
      · exact Or.inr ⟨r, congrArg Occ.diaB hr⟩
  | _, .boxB a, .boxB b, .boxB c, ⟨p, hp⟩, ⟨q, hq⟩ => by
      simp only [plug, Occ.boxB.injEq] at hp hq
      rcases isAncestor_total_of_common_desc (o := c) ⟨p, hp⟩ ⟨q, hq⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg Occ.boxB hr⟩
      · exact Or.inr ⟨r, congrArg Occ.boxB hr⟩
  | _, .muB a, .muB b, .muB c, ⟨p, hp⟩, ⟨q, hq⟩ => by
      simp only [plug, Occ.muB.injEq] at hp hq
      rcases isAncestor_total_of_common_desc (o := c) ⟨p, hp⟩ ⟨q, hq⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg Occ.muB hr⟩
      · exact Or.inr ⟨r, congrArg Occ.muB hr⟩
  | _, .nuB a, .nuB b, .nuB c, ⟨p, hp⟩, ⟨q, hq⟩ => by
      simp only [plug, Occ.nuB.injEq] at hp hq
      rcases isAncestor_total_of_common_desc (o := c) ⟨p, hp⟩ ⟨q, hq⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg Occ.nuB hr⟩
      · exact Or.inr ⟨r, congrArg Occ.nuB hr⟩
  | _, .andL _, _, .andR _, ⟨_, hp⟩, _ => by cases hp
  | _, .andR _, _, .andL _, ⟨_, hp⟩, _ => by cases hp
  | _, _, .andL _, .andR _, _, ⟨_, hq⟩ => by cases hq
  | _, _, .andR _, .andL _, _, ⟨_, hq⟩ => by cases hq
  | _, .orL _, _, .orR _, ⟨_, hp⟩, _ => by cases hp
  | _, .orR _, _, .orL _, ⟨_, hp⟩, _ => by cases hp
  | _, _, .orL _, .orR _, _, ⟨_, hq⟩ => by cases hq
  | _, _, .orR _, .orL _, _, ⟨_, hq⟩ => by cases hq
  | _, .andL _, _, .here, ⟨_, hp⟩, _ => by cases hp
  | _, .andR _, _, .here, ⟨_, hp⟩, _ => by cases hp
  | _, .orL _, _, .here, ⟨_, hp⟩, _ => by cases hp
  | _, .orR _, _, .here, ⟨_, hp⟩, _ => by cases hp
  | _, .diaB _, _, .here, ⟨_, hp⟩, _ => by cases hp
  | _, .boxB _, _, .here, ⟨_, hp⟩, _ => by cases hp
  | _, .muB _, _, .here, ⟨_, hp⟩, _ => by cases hp
  | _, .nuB _, _, .here, ⟨_, hp⟩, _ => by cases hp

/-- Strict ancestors of a direct child `c` (`IsAncestor o c ∧ c.depth = o.depth + 1`) are
precisely `o` itself and the strict ancestors of `o`. -/
theorem strictAncestor_of_child {φ : MuForm AP Act} {o c : Occ φ}
    (hanc : IsAncestor o c) (hd : c.depth = o.depth + 1) (o_anc : Occ φ) :
    StrictAncestor o_anc c ↔ o_anc = o ∨ StrictAncestor o_anc o := by
  constructor
  · intro hsc
    have hlt : o_anc.depth < c.depth := depth_lt_of_strictAncestor hsc
    rcases isAncestor_total_of_common_desc hsc.1 hanc with h1 | h2
    · by_cases heq : o_anc = o
      · exact Or.inl heq
      · exact Or.inr ⟨h1, heq⟩
    · have hle : o.depth ≤ o_anc.depth := depth_le_of_isAncestor h2
      exact Or.inl (eq_of_isAncestor_of_depth_eq h2 (by omega)).symm
  · rintro (rfl | hso)
    · exact ⟨hanc, fun heq => by rw [heq] at hd; omega⟩
    · exact ⟨isAncestor_trans hso.1 hanc, fun heq => by
        subst heq; have := depth_lt_of_strictAncestor hso; omega⟩

/-- Canonical bijection between occurrences in `φ` and occurrences in `φ.dual`. -/
def dual : {φ : MuForm AP Act} → Occ φ → Occ φ.dual
  | _, .here => .here
  | _, .andL o => .orL o.dual
  | _, .andR o => .orR o.dual
  | _, .orL o => .andL o.dual
  | _, .orR o => .andR o.dual
  | _, .diaB o => .boxB o.dual
  | _, .boxB o => .diaB o.dual
  | _, .muB o => .nuB o.dual
  | _, .nuB o => .muB o.dual

/-- `subAt o.dual = (subAt o).dual`. -/
@[simp] theorem subAt_dual : {φ : MuForm AP Act} → (o : Occ φ) →
    subAt o.dual = (subAt o).dual
  | _, .here => rfl
  | _, .andL o => subAt_dual o
  | _, .andR o => subAt_dual o
  | _, .orL o => subAt_dual o
  | _, .orR o => subAt_dual o
  | _, .diaB o => subAt_dual o
  | _, .boxB o => subAt_dual o
  | _, .muB o => subAt_dual o
  | _, .nuB o => subAt_dual o

/-- `depth o.dual = depth o`. -/
@[simp] theorem depth_dual : {φ : MuForm AP Act} → (o : Occ φ) → o.dual.depth = o.depth
  | _, .here => rfl
  | _, .andL o | _, .andR o | _, .orL o | _, .orR o
  | _, .diaB o | _, .boxB o | _, .muB o | _, .nuB o => congrArg (· + 1) (depth_dual o)

/-- Locate the nearest strict ancestor of `o : Occ φ` that binds variable `X`. -/
def findBinder : {φ : MuForm AP Act} → Occ φ → Nat → Option (Occ φ)
  | _, .here, _ => none
  | _, .andL o, X => (findBinder o X).map .andL
  | _, .andR o, X => (findBinder o X).map .andR
  | _, .orL o, X => (findBinder o X).map .orL
  | _, .orR o, X => (findBinder o X).map .orR
  | _, .diaB o, X => (findBinder o X).map .diaB
  | _, .boxB o, X => (findBinder o X).map .boxB
  | .mu Y _, .muB o, X =>
      match findBinder o X with
      | some b => some (.muB b)
      | none => if Y = X then some .here else none
  | .nu Y _, .nuB o, X =>
      match findBinder o X with
      | some b => some (.nuB b)
      | none => if Y = X then some .here else none

/-- Dualizing commutes with `findBinder`. -/
theorem findBinder_dual : {φ : MuForm AP Act} → (o : Occ φ) → (X : Nat) →
    findBinder o.dual X = (findBinder o X).map Occ.dual
  | _, .here, _ => rfl
  | _, .andL o, X => by simp only [dual, findBinder, findBinder_dual o X, Option.map_map]; rfl
  | _, .andR o, X => by simp only [dual, findBinder, findBinder_dual o X, Option.map_map]; rfl
  | _, .orL o, X => by simp only [dual, findBinder, findBinder_dual o X, Option.map_map]; rfl
  | _, .orR o, X => by simp only [dual, findBinder, findBinder_dual o X, Option.map_map]; rfl
  | _, .diaB o, X => by simp only [dual, findBinder, findBinder_dual o X, Option.map_map]; rfl
  | _, .boxB o, X => by simp only [dual, findBinder, findBinder_dual o X, Option.map_map]; rfl
  | .mu Y _, .muB o, X => by
      simp only [dual, findBinder, findBinder_dual o X]
      cases findBinder o X with
      | some _ => rfl
      | none => split_ifs <;> rfl
  | .nu Y _, .nuB o, X => by
      simp only [dual, findBinder, findBinder_dual o X]
      cases findBinder o X with
      | some _ => rfl
      | none => split_ifs <;> rfl

/-- Any binder returned by `findBinder o X` is a strict ancestor of `o` whose subformula is
either `.mu X _` or `.nu X _`. -/
theorem findBinder_spec : {φ : MuForm AP Act} → (o : Occ φ) → (X : Nat) → {b : Occ φ} →
    findBinder o X = some b →
    StrictAncestor b o ∧ (∃ χ, subAt b = .mu X χ ∨ subAt b = .nu X χ)
  | _, .here, _, _, h => by cases h
  | _, .andL o, X, _, h => by
      simp only [findBinder, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      obtain ⟨⟨⟨p, hp⟩, hne⟩, hsub⟩ := findBinder_spec o X hb'
      exact ⟨⟨⟨p, congrArg Occ.andL hp⟩, fun heq => hne (by cases heq; rfl)⟩, hsub⟩
  | _, .andR o, X, _, h => by
      simp only [findBinder, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      obtain ⟨⟨⟨p, hp⟩, hne⟩, hsub⟩ := findBinder_spec o X hb'
      exact ⟨⟨⟨p, congrArg Occ.andR hp⟩, fun heq => hne (by cases heq; rfl)⟩, hsub⟩
  | _, .orL o, X, _, h => by
      simp only [findBinder, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      obtain ⟨⟨⟨p, hp⟩, hne⟩, hsub⟩ := findBinder_spec o X hb'
      exact ⟨⟨⟨p, congrArg Occ.orL hp⟩, fun heq => hne (by cases heq; rfl)⟩, hsub⟩
  | _, .orR o, X, _, h => by
      simp only [findBinder, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      obtain ⟨⟨⟨p, hp⟩, hne⟩, hsub⟩ := findBinder_spec o X hb'
      exact ⟨⟨⟨p, congrArg Occ.orR hp⟩, fun heq => hne (by cases heq; rfl)⟩, hsub⟩
  | _, .diaB o, X, _, h => by
      simp only [findBinder, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      obtain ⟨⟨⟨p, hp⟩, hne⟩, hsub⟩ := findBinder_spec o X hb'
      exact ⟨⟨⟨p, congrArg Occ.diaB hp⟩, fun heq => hne (by cases heq; rfl)⟩, hsub⟩
  | _, .boxB o, X, _, h => by
      simp only [findBinder, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      obtain ⟨⟨⟨p, hp⟩, hne⟩, hsub⟩ := findBinder_spec o X hb'
      exact ⟨⟨⟨p, congrArg Occ.boxB hp⟩, fun heq => hne (by cases heq; rfl)⟩, hsub⟩
  | .mu Y χ, .muB o, X, _, h => by
      simp only [findBinder] at h
      cases hfb : findBinder o X with
      | some b' =>
          rw [hfb] at h; cases h
          obtain ⟨⟨⟨p, hp⟩, hne⟩, hsub⟩ := findBinder_spec o X hfb
          exact ⟨⟨⟨p, congrArg Occ.muB hp⟩, fun heq => hne (by cases heq; rfl)⟩, hsub⟩
      | none =>
          rw [hfb] at h
          by_cases hYX : Y = X
          · subst hYX; simp only [↓reduceIte, Option.some.injEq] at h; subst h
            exact ⟨⟨⟨.muB o, rfl⟩, fun heq => by cases heq⟩, ⟨χ, Or.inl rfl⟩⟩
          · simp [hYX] at h
  | .nu Y χ, .nuB o, X, _, h => by
      simp only [findBinder] at h
      cases hfb : findBinder o X with
      | some b' =>
          rw [hfb] at h; cases h
          obtain ⟨⟨⟨p, hp⟩, hne⟩, hsub⟩ := findBinder_spec o X hfb
          exact ⟨⟨⟨p, congrArg Occ.nuB hp⟩, fun heq => hne (by cases heq; rfl)⟩, hsub⟩
      | none =>
          rw [hfb] at h
          by_cases hYX : Y = X
          · subst hYX; simp only [↓reduceIte, Option.some.injEq] at h; subst h
            exact ⟨⟨⟨.nuB o, rfl⟩, fun heq => by cases heq⟩, ⟨χ, Or.inr rfl⟩⟩
          · simp [hYX] at h

/-- Every free variable of `subAt o` is either free in the root formula `φ` or bound by some
enclosing binder returned by `findBinder o X`. -/
theorem mem_freeVars_or_findBinder : {φ : MuForm AP Act} → (o : Occ φ) → {X : Nat} →
    X ∈ (subAt o).freeVars → X ∈ φ.freeVars ∨ (findBinder o X).isSome
  | _, .here, _, h => Or.inl h
  | .and _ _, .andL o, _, h => by
      rcases mem_freeVars_or_findBinder o h with h' | h'
      · exact Or.inl (Finset.mem_union_left _ h')
      · exact Or.inr (by simp [findBinder, h'])
  | .and _ _, .andR o, _, h => by
      rcases mem_freeVars_or_findBinder o h with h' | h'
      · exact Or.inl (Finset.mem_union_right _ h')
      · exact Or.inr (by simp [findBinder, h'])
  | .or _ _, .orL o, _, h => by
      rcases mem_freeVars_or_findBinder o h with h' | h'
      · exact Or.inl (Finset.mem_union_left _ h')
      · exact Or.inr (by simp [findBinder, h'])
  | .or _ _, .orR o, _, h => by
      rcases mem_freeVars_or_findBinder o h with h' | h'
      · exact Or.inl (Finset.mem_union_right _ h')
      · exact Or.inr (by simp [findBinder, h'])
  | .dia _ _, .diaB o, _, h => by
      rcases mem_freeVars_or_findBinder o h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp [findBinder, h'])
  | .box _ _, .boxB o, _, h => by
      rcases mem_freeVars_or_findBinder o h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp [findBinder, h'])
  | .mu Y _, .muB o, X, h => by
      rcases mem_freeVars_or_findBinder o h with h' | h'
      · by_cases hXY : X = Y
        · subst hXY
          right; simp only [findBinder]
          cases findBinder o X <;> simp
        · exact Or.inl (Finset.mem_erase.mpr ⟨hXY, h'⟩)
      · right; simp only [findBinder]
        cases hfb : findBinder o X with
        | none => rw [hfb] at h'; simp at h'
        | some _ => rfl
  | .nu Y _, .nuB o, X, h => by
      rcases mem_freeVars_or_findBinder o h with h' | h'
      · by_cases hXY : X = Y
        · subst hXY
          right; simp only [findBinder]
          cases findBinder o X <;> simp
        · exact Or.inl (Finset.mem_erase.mpr ⟨hXY, h'⟩)
      · right; simp only [findBinder]
        cases hfb : findBinder o X with
        | none => rw [hfb] at h'; simp at h'
        | some _ => rfl

/-- In a closed formula `φ`, every `fvar X` occurrence has an enclosing binder `findBinder o X`. -/
theorem exists_findBinder_of_closed {φ : MuForm AP Act} (hclosed : φ.IsClosed)
    (o : Occ φ) {X : Nat} (hsub : subAt o = .fvar X) :
    ∃ b : Occ φ, findBinder o X = some b := by
  have hmem : X ∈ (subAt o).freeVars := by rw [hsub]; simp [MuForm.freeVars]
  rcases mem_freeVars_or_findBinder o hmem with hroot | hsome
  · rw [hclosed] at hroot; simp at hroot
  · exact Option.isSome_iff_exists.mp hsome

/-- Any bound variable occurring inside `subAt o` belongs to `boundVars φ`. -/
theorem boundVars_subAt_subset : {φ : MuForm AP Act} → (o : Occ φ) →
    boundVars (subAt o) ⊆ boundVars φ
  | _, .here => Finset.Subset.refl _
  | .and _ _, .andL o => (boundVars_subAt_subset o).trans Finset.subset_union_left
  | .and _ _, .andR o => (boundVars_subAt_subset o).trans Finset.subset_union_right
  | .or _ _, .orL o => (boundVars_subAt_subset o).trans Finset.subset_union_left
  | .or _ _, .orR o => (boundVars_subAt_subset o).trans Finset.subset_union_right
  | .dia _ _, .diaB o => boundVars_subAt_subset o
  | .box _ _, .boxB o => boundVars_subAt_subset o
  | .mu _ _, .muB o => (boundVars_subAt_subset o).trans (Finset.subset_insert _ _)
  | .nu _ _, .nuB o => (boundVars_subAt_subset o).trans (Finset.subset_insert _ _)

/-- In a `UniqueBinders` formula, no two distinct binder occurrences bind the same variable `X`. -/
theorem binder_unique_of_uniqueBinders : {φ : MuForm AP Act} → UniqueBinders φ →
    ∀ {o₁ o₂ : Occ φ} {X : Nat} {χ₁ χ₂ : MuForm AP Act},
      (subAt o₁ = .mu X χ₁ ∨ subAt o₁ = .nu X χ₁) →
      (subAt o₂ = .mu X χ₂ ∨ subAt o₂ = .nu X χ₂) →
      o₁ = o₂
  | .mu Y _, ⟨_, hnot⟩, .here, .muB o₂, X, _, _, h₁, h₂ => by
      have hYX : Y = X := by
        rcases h₁ with h | h
        · cases h; rfl
        · cases h
      subst hYX
      have hmem : Y ∈ boundVars (subAt o₂) := by
        rcases h₂ with h | h
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
      exact absurd (boundVars_subAt_subset o₂ hmem) hnot
  | .mu Y _, ⟨_, hnot⟩, .muB o₁, .here, X, _, _, h₁, h₂ => by
      have hYX : Y = X := by
        rcases h₂ with h | h
        · cases h; rfl
        · cases h
      subst hYX
      have hmem : Y ∈ boundVars (subAt o₁) := by
        rcases h₁ with h | h
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
      exact absurd (boundVars_subAt_subset o₁ hmem) hnot
  | .nu Y _, ⟨_, hnot⟩, .here, .nuB o₂, X, _, _, h₁, h₂ => by
      have hYX : Y = X := by
        rcases h₁ with h | h
        · cases h
        · cases h; rfl
      subst hYX
      have hmem : Y ∈ boundVars (subAt o₂) := by
        rcases h₂ with h | h
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
      exact absurd (boundVars_subAt_subset o₂ hmem) hnot
  | .nu Y _, ⟨_, hnot⟩, .nuB o₁, .here, X, _, _, h₁, h₂ => by
      have hYX : Y = X := by
        rcases h₂ with h | h
        · cases h
        · cases h; rfl
      subst hYX
      have hmem : Y ∈ boundVars (subAt o₁) := by
        rcases h₁ with h | h
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
      exact absurd (boundVars_subAt_subset o₁ hmem) hnot
  | _, _, .here, .here, _, _, _, _, _ => rfl
  | .and _ _, ⟨hu₁, _, _⟩, .andL o₁, .andL o₂, _, _, _, h₁, h₂ =>
      congrArg Occ.andL (binder_unique_of_uniqueBinders hu₁ h₁ h₂)
  | .and _ _, ⟨_, hu₂, _⟩, .andR o₁, .andR o₂, _, _, _, h₁, h₂ =>
      congrArg Occ.andR (binder_unique_of_uniqueBinders hu₂ h₁ h₂)
  | .and _ _, ⟨_, _, hdisj⟩, .andL o₁, .andR o₂, X, _, _, h₁, h₂ => by
      have hm₁ : X ∈ boundVars (subAt o₁) := by
        rcases h₁ with h | h
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
      have hm₂ : X ∈ boundVars (subAt o₂) := by
        rcases h₂ with h | h
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
      exact absurd (boundVars_subAt_subset o₂ hm₂)
        (Finset.disjoint_left.mp hdisj (boundVars_subAt_subset o₁ hm₁))
  | .and _ _, ⟨_, _, hdisj⟩, .andR o₁, .andL o₂, X, _, _, h₁, h₂ => by
      have hm₁ : X ∈ boundVars (subAt o₁) := by
        rcases h₁ with h | h
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
      have hm₂ : X ∈ boundVars (subAt o₂) := by
        rcases h₂ with h | h
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
      exact absurd (boundVars_subAt_subset o₁ hm₁)
        (Finset.disjoint_left.mp hdisj (boundVars_subAt_subset o₂ hm₂))
  | .or _ _, ⟨hu₁, _, _⟩, .orL o₁, .orL o₂, _, _, _, h₁, h₂ =>
      congrArg Occ.orL (binder_unique_of_uniqueBinders hu₁ h₁ h₂)
  | .or _ _, ⟨_, hu₂, _⟩, .orR o₁, .orR o₂, _, _, _, h₁, h₂ =>
      congrArg Occ.orR (binder_unique_of_uniqueBinders hu₂ h₁ h₂)
  | .or _ _, ⟨_, _, hdisj⟩, .orL o₁, .orR o₂, X, _, _, h₁, h₂ => by
      have hm₁ : X ∈ boundVars (subAt o₁) := by
        rcases h₁ with h | h
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
      have hm₂ : X ∈ boundVars (subAt o₂) := by
        rcases h₂ with h | h
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
      exact absurd (boundVars_subAt_subset o₂ hm₂)
        (Finset.disjoint_left.mp hdisj (boundVars_subAt_subset o₁ hm₁))
  | .or _ _, ⟨_, _, hdisj⟩, .orR o₁, .orL o₂, X, _, _, h₁, h₂ => by
      have hm₁ : X ∈ boundVars (subAt o₁) := by
        rcases h₁ with h | h
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₁.subAt = _ at h; rw [h]; simp [boundVars]
      have hm₂ : X ∈ boundVars (subAt o₂) := by
        rcases h₂ with h | h
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
        · change o₂.subAt = _ at h; rw [h]; simp [boundVars]
      exact absurd (boundVars_subAt_subset o₁ hm₁)
        (Finset.disjoint_left.mp hdisj (boundVars_subAt_subset o₂ hm₂))
  | .dia _ φ₁, hu, .diaB o₁, .diaB o₂, _, _, _, h₁, h₂ =>
      congrArg Occ.diaB (binder_unique_of_uniqueBinders (φ := φ₁) hu h₁ h₂)
  | .box _ φ₁, hu, .boxB o₁, .boxB o₂, _, _, _, h₁, h₂ =>
      congrArg Occ.boxB (binder_unique_of_uniqueBinders (φ := φ₁) hu h₁ h₂)
  | .mu _ _, ⟨hu, _⟩, .muB o₁, .muB o₂, _, _, _, h₁, h₂ =>
      congrArg Occ.muB (binder_unique_of_uniqueBinders hu h₁ h₂)
  | .nu _ _, ⟨hu, _⟩, .nuB o₁, .nuB o₂, _, _, _, h₁, h₂ =>
      congrArg Occ.nuB (binder_unique_of_uniqueBinders hu h₁ h₂)
  | .and _ _, _, .here, .andL _, _, _, _, h₁, _ => by rcases h₁ with h | h <;> cases h
  | .and _ _, _, .here, .andR _, _, _, _, h₁, _ => by rcases h₁ with h | h <;> cases h
  | .and _ _, _, .andL _, .here, _, _, _, _, h₂ => by rcases h₂ with h | h <;> cases h
  | .and _ _, _, .andR _, .here, _, _, _, _, h₂ => by rcases h₂ with h | h <;> cases h
  | .or _ _, _, .here, .orL _, _, _, _, h₁, _ => by rcases h₁ with h | h <;> cases h
  | .or _ _, _, .here, .orR _, _, _, _, h₁, _ => by rcases h₁ with h | h <;> cases h
  | .or _ _, _, .orL _, .here, _, _, _, _, h₂ => by rcases h₂ with h | h <;> cases h
  | .or _ _, _, .orR _, .here, _, _, _, _, h₂ => by rcases h₂ with h | h <;> cases h
  | .dia _ _, _, .here, .diaB _, _, _, _, h₁, _ => by rcases h₁ with h | h <;> cases h
  | .dia _ _, _, .diaB _, .here, _, _, _, _, h₂ => by rcases h₂ with h | h <;> cases h
  | .box _ _, _, .here, .boxB _, _, _, _, h₁, _ => by rcases h₁ with h | h <;> cases h
  | .box _ _, _, .boxB _, .here, _, _, _, _, h₂ => by rcases h₂ with h | h <;> cases h

/-- In a closed `UniqueBinders` formula `φ`, a variable `X` bound at `o` cannot appear free in
any strict ancestor `o_anc` of `o`. -/
theorem not_mem_freeVars_strictAncestor {φ : MuForm AP Act} (hclosed : φ.IsClosed)
    (hu : UniqueBinders φ) {o_anc o : Occ φ} (hanc : StrictAncestor o_anc o)
    {X : Nat} {χ : MuForm AP Act} (hbind : subAt o = .mu X χ ∨ subAt o = .nu X χ) :
    X ∉ (subAt o_anc).freeVars := by
  intro hmem
  rcases mem_freeVars_or_findBinder o_anc hmem with hroot | hsome
  · rw [hclosed] at hroot; simp at hroot
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hb_anc, ⟨_, hb_sub⟩⟩ := findBinder_spec o_anc X hb
    have heq : b = o := binder_unique_of_uniqueBinders hu hb_sub hbind
    subst heq
    have hlt1 := depth_lt_of_strictAncestor hb_anc
    have hlt2 := depth_lt_of_strictAncestor hanc
    omega

/-- Left/body direct child step from an occurrence `o : Occ φ` for binary or unary constructors. -/
def stepChildL : {φ : MuForm AP Act} → Occ φ → Option (Occ φ)
  | .and _ _, .here => some (.andL .here)
  | .or _ _, .here => some (.orL .here)
  | .dia _ _, .here => some (.diaB .here)
  | .box _ _, .here => some (.boxB .here)
  | .mu _ _, .here => some (.muB .here)
  | .nu _ _, .here => some (.nuB .here)
  | _, .here => none
  | _, .andL o => (stepChildL o).map .andL
  | _, .andR o => (stepChildL o).map .andR
  | _, .orL o => (stepChildL o).map .orL
  | _, .orR o => (stepChildL o).map .orR
  | _, .diaB o => (stepChildL o).map .diaB
  | _, .boxB o => (stepChildL o).map .boxB
  | _, .muB o => (stepChildL o).map .muB
  | _, .nuB o => (stepChildL o).map .nuB

/-- Right direct child step from an occurrence `o : Occ φ` for binary constructors (`and`/`or`). -/
def stepChildR : {φ : MuForm AP Act} → Occ φ → Option (Occ φ)
  | .and _ _, .here => some (.andR .here)
  | .or _ _, .here => some (.orR .here)
  | _, .here => none
  | _, .andL o => (stepChildR o).map .andL
  | _, .andR o => (stepChildR o).map .andR
  | _, .orL o => (stepChildR o).map .orL
  | _, .orR o => (stepChildR o).map .orR
  | _, .diaB o => (stepChildR o).map .diaB
  | _, .boxB o => (stepChildR o).map .boxB
  | _, .muB o => (stepChildR o).map .muB
  | _, .nuB o => (stepChildR o).map .nuB

/-- `stepChildL` commutes with `Occ.dual`. -/
theorem stepChildL_dual : {φ : MuForm AP Act} → (o : Occ φ) →
    stepChildL o.dual = (stepChildL o).map Occ.dual
  | .and _ _, .here | .or _ _, .here | .dia _ _, .here | .box _ _, .here
  | .mu _ _, .here | .nu _ _, .here | .tt, .here | .ff, .here
  | .atom _, .here | .negAtom _, .here | .fvar _, .here => rfl
  | _, .andL o => by
      change (stepChildL o.dual).map .orL = ((stepChildL o).map .andL).map Occ.dual
      rw [stepChildL_dual o]; cases o.stepChildL <;> rfl
  | _, .andR o => by
      change (stepChildL o.dual).map .orR = ((stepChildL o).map .andR).map Occ.dual
      rw [stepChildL_dual o]; cases o.stepChildL <;> rfl
  | _, .orL o => by
      change (stepChildL o.dual).map .andL = ((stepChildL o).map .orL).map Occ.dual
      rw [stepChildL_dual o]; cases o.stepChildL <;> rfl
  | _, .orR o => by
      change (stepChildL o.dual).map .andR = ((stepChildL o).map .orR).map Occ.dual
      rw [stepChildL_dual o]; cases o.stepChildL <;> rfl
  | _, .diaB o => by
      change (stepChildL o.dual).map .boxB = ((stepChildL o).map .diaB).map Occ.dual
      rw [stepChildL_dual o]; cases o.stepChildL <;> rfl
  | _, .boxB o => by
      change (stepChildL o.dual).map .diaB = ((stepChildL o).map .boxB).map Occ.dual
      rw [stepChildL_dual o]; cases o.stepChildL <;> rfl
  | _, .muB o => by
      change (stepChildL o.dual).map .nuB = ((stepChildL o).map .muB).map Occ.dual
      rw [stepChildL_dual o]; cases o.stepChildL <;> rfl
  | _, .nuB o => by
      change (stepChildL o.dual).map .muB = ((stepChildL o).map .nuB).map Occ.dual
      rw [stepChildL_dual o]; cases o.stepChildL <;> rfl

/-- `stepChildR` commutes with `Occ.dual`. -/
theorem stepChildR_dual : {φ : MuForm AP Act} → (o : Occ φ) →
    stepChildR o.dual = (stepChildR o).map Occ.dual
  | .and _ _, .here | .or _ _, .here | .dia _ _, .here | .box _ _, .here
  | .mu _ _, .here | .nu _ _, .here | .tt, .here | .ff, .here
  | .atom _, .here | .negAtom _, .here | .fvar _, .here => rfl
  | _, .andL o => by
      change (stepChildR o.dual).map .orL = ((stepChildR o).map .andL).map Occ.dual
      rw [stepChildR_dual o]; cases o.stepChildR <;> rfl
  | _, .andR o => by
      change (stepChildR o.dual).map .orR = ((stepChildR o).map .andR).map Occ.dual
      rw [stepChildR_dual o]; cases o.stepChildR <;> rfl
  | _, .orL o => by
      change (stepChildR o.dual).map .andL = ((stepChildR o).map .orL).map Occ.dual
      rw [stepChildR_dual o]; cases o.stepChildR <;> rfl
  | _, .orR o => by
      change (stepChildR o.dual).map .andR = ((stepChildR o).map .orR).map Occ.dual
      rw [stepChildR_dual o]; cases o.stepChildR <;> rfl
  | _, .diaB o => by
      change (stepChildR o.dual).map .boxB = ((stepChildR o).map .diaB).map Occ.dual
      rw [stepChildR_dual o]; cases o.stepChildR <;> rfl
  | _, .boxB o => by
      change (stepChildR o.dual).map .diaB = ((stepChildR o).map .boxB).map Occ.dual
      rw [stepChildR_dual o]; cases o.stepChildR <;> rfl
  | _, .muB o => by
      change (stepChildR o.dual).map .nuB = ((stepChildR o).map .muB).map Occ.dual
      rw [stepChildR_dual o]; cases o.stepChildR <;> rfl
  | _, .nuB o => by
      change (stepChildR o.dual).map .muB = ((stepChildR o).map .nuB).map Occ.dual
      rw [stepChildR_dual o]; cases o.stepChildR <;> rfl

/-- Any child returned by `stepChildL` has `IsAncestor o c` and `c.depth = o.depth + 1`. -/
theorem stepChildL_anc : {φ : MuForm AP Act} → (o : Occ φ) → {c : Occ φ} →
    stepChildL o = some c → IsAncestor o c ∧ c.depth = o.depth + 1
  | .and _ _, .here, _, h => by cases h; exact ⟨⟨.andL .here, rfl⟩, rfl⟩
  | .or _ _, .here, _, h => by cases h; exact ⟨⟨.orL .here, rfl⟩, rfl⟩
  | .dia _ _, .here, _, h => by cases h; exact ⟨⟨.diaB .here, rfl⟩, rfl⟩
  | .box _ _, .here, _, h => by cases h; exact ⟨⟨.boxB .here, rfl⟩, rfl⟩
  | .mu _ _, .here, _, h => by cases h; exact ⟨⟨.muB .here, rfl⟩, rfl⟩
  | .nu _ _, .here, _, h => by cases h; exact ⟨⟨.nuB .here, rfl⟩, rfl⟩
  | .tt, .here, _, h | .ff, .here, _, h | .atom _, .here, _, h
  | .negAtom _, .here, _, h | .fvar _, .here, _, h => by cases h
  | _, .andL o, _, h => by
      simp only [stepChildL, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildL_anc o hc'
      exact ⟨⟨p, congrArg Occ.andL hp⟩, by simp [depth, hd]⟩
  | _, .andR o, _, h => by
      simp only [stepChildL, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildL_anc o hc'
      exact ⟨⟨p, congrArg Occ.andR hp⟩, by simp [depth, hd]⟩
  | _, .orL o, _, h => by
      simp only [stepChildL, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildL_anc o hc'
      exact ⟨⟨p, congrArg Occ.orL hp⟩, by simp [depth, hd]⟩
  | _, .orR o, _, h => by
      simp only [stepChildL, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildL_anc o hc'
      exact ⟨⟨p, congrArg Occ.orR hp⟩, by simp [depth, hd]⟩
  | _, .diaB o, _, h => by
      simp only [stepChildL, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildL_anc o hc'
      exact ⟨⟨p, congrArg Occ.diaB hp⟩, by simp [depth, hd]⟩
  | _, .boxB o, _, h => by
      simp only [stepChildL, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildL_anc o hc'
      exact ⟨⟨p, congrArg Occ.boxB hp⟩, by simp [depth, hd]⟩
  | _, .muB o, _, h => by
      simp only [stepChildL, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildL_anc o hc'
      exact ⟨⟨p, congrArg Occ.muB hp⟩, by simp [depth, hd]⟩
  | _, .nuB o, _, h => by
      simp only [stepChildL, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildL_anc o hc'
      exact ⟨⟨p, congrArg Occ.nuB hp⟩, by simp [depth, hd]⟩

/-- Any child returned by `stepChildR` has `IsAncestor o c` and `c.depth = o.depth + 1`. -/
theorem stepChildR_anc : {φ : MuForm AP Act} → (o : Occ φ) → {c : Occ φ} →
    stepChildR o = some c → IsAncestor o c ∧ c.depth = o.depth + 1
  | .and _ _, .here, _, h => by cases h; exact ⟨⟨.andR .here, rfl⟩, rfl⟩
  | .or _ _, .here, _, h => by cases h; exact ⟨⟨.orR .here, rfl⟩, rfl⟩
  | .dia _ _, .here, _, h | .box _ _, .here, _, h | .mu _ _, .here, _, h | .nu _ _, .here, _, h
  | .tt, .here, _, h | .ff, .here, _, h | .atom _, .here, _, h
  | .negAtom _, .here, _, h | .fvar _, .here, _, h => by cases h
  | _, .andL o, _, h => by
      simp only [stepChildR, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildR_anc o hc'
      exact ⟨⟨p, congrArg Occ.andL hp⟩, by simp [depth, hd]⟩
  | _, .andR o, _, h => by
      simp only [stepChildR, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildR_anc o hc'
      exact ⟨⟨p, congrArg Occ.andR hp⟩, by simp [depth, hd]⟩
  | _, .orL o, _, h => by
      simp only [stepChildR, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildR_anc o hc'
      exact ⟨⟨p, congrArg Occ.orL hp⟩, by simp [depth, hd]⟩
  | _, .orR o, _, h => by
      simp only [stepChildR, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildR_anc o hc'
      exact ⟨⟨p, congrArg Occ.orR hp⟩, by simp [depth, hd]⟩
  | _, .diaB o, _, h => by
      simp only [stepChildR, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildR_anc o hc'
      exact ⟨⟨p, congrArg Occ.diaB hp⟩, by simp [depth, hd]⟩
  | _, .boxB o, _, h => by
      simp only [stepChildR, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildR_anc o hc'
      exact ⟨⟨p, congrArg Occ.boxB hp⟩, by simp [depth, hd]⟩
  | _, .muB o, _, h => by
      simp only [stepChildR, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildR_anc o hc'
      exact ⟨⟨p, congrArg Occ.muB hp⟩, by simp [depth, hd]⟩
  | _, .nuB o, _, h => by
      simp only [stepChildR, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h; obtain ⟨⟨p, hp⟩, hd⟩ := stepChildR_anc o hc'
      exact ⟨⟨p, congrArg Occ.nuB hp⟩, by simp [depth, hd]⟩

/-- Subformula at `stepChildL` for `and`. -/
theorem stepChildL_and : {φ : MuForm AP Act} → (o : Occ φ) → {ψ₁ ψ₂ : MuForm AP Act} →
    subAt o = .and ψ₁ ψ₂ → ∃ c, stepChildL o = some c ∧ subAt c = ψ₁
  | .and _ _, .here, _, _, h => by cases h; exact ⟨.andL .here, rfl, rfl⟩
  | _, .andL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_and o h; exact ⟨.andL c, by simp [stepChildL, hc], hs⟩
  | _, .andR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_and o h; exact ⟨.andR c, by simp [stepChildL, hc], hs⟩
  | _, .orL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_and o h; exact ⟨.orL c, by simp [stepChildL, hc], hs⟩
  | _, .orR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_and o h; exact ⟨.orR c, by simp [stepChildL, hc], hs⟩
  | _, .diaB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_and o h; exact ⟨.diaB c, by simp [stepChildL, hc], hs⟩
  | _, .boxB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_and o h; exact ⟨.boxB c, by simp [stepChildL, hc], hs⟩
  | _, .muB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_and o h; exact ⟨.muB c, by simp [stepChildL, hc], hs⟩
  | _, .nuB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_and o h; exact ⟨.nuB c, by simp [stepChildL, hc], hs⟩
  | .tt, .here, _, _, h | .ff, .here, _, _, h | .atom _, .here, _, _, h
  | .negAtom _, .here, _, _, h | .fvar _, .here, _, _, h | .or _ _, .here, _, _, h
  | .dia _ _, .here, _, _, h | .box _ _, .here, _, _, h
  | .mu _ _, .here, _, _, h | .nu _ _, .here, _, _, h => by cases h

/-- Subformula at `stepChildR` for `and`. -/
theorem stepChildR_and : {φ : MuForm AP Act} → (o : Occ φ) → {ψ₁ ψ₂ : MuForm AP Act} →
    subAt o = .and ψ₁ ψ₂ → ∃ c, stepChildR o = some c ∧ subAt c = ψ₂
  | .and _ _, .here, _, _, h => by cases h; exact ⟨.andR .here, rfl, rfl⟩
  | _, .andL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_and o h; exact ⟨.andL c, by simp [stepChildR, hc], hs⟩
  | _, .andR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_and o h; exact ⟨.andR c, by simp [stepChildR, hc], hs⟩
  | _, .orL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_and o h; exact ⟨.orL c, by simp [stepChildR, hc], hs⟩
  | _, .orR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_and o h; exact ⟨.orR c, by simp [stepChildR, hc], hs⟩
  | _, .diaB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_and o h; exact ⟨.diaB c, by simp [stepChildR, hc], hs⟩
  | _, .boxB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_and o h; exact ⟨.boxB c, by simp [stepChildR, hc], hs⟩
  | _, .muB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_and o h; exact ⟨.muB c, by simp [stepChildR, hc], hs⟩
  | _, .nuB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_and o h; exact ⟨.nuB c, by simp [stepChildR, hc], hs⟩
  | .tt, .here, _, _, h | .ff, .here, _, _, h | .atom _, .here, _, _, h
  | .negAtom _, .here, _, _, h | .fvar _, .here, _, _, h | .or _ _, .here, _, _, h
  | .dia _ _, .here, _, _, h | .box _ _, .here, _, _, h
  | .mu _ _, .here, _, _, h | .nu _ _, .here, _, _, h => by cases h

/-- Subformula at `stepChildL` for `or`. -/
theorem stepChildL_or : {φ : MuForm AP Act} → (o : Occ φ) → {ψ₁ ψ₂ : MuForm AP Act} →
    subAt o = .or ψ₁ ψ₂ → ∃ c, stepChildL o = some c ∧ subAt c = ψ₁
  | .or _ _, .here, _, _, h => by cases h; exact ⟨.orL .here, rfl, rfl⟩
  | _, .andL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_or o h; exact ⟨.andL c, by simp [stepChildL, hc], hs⟩
  | _, .andR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_or o h; exact ⟨.andR c, by simp [stepChildL, hc], hs⟩
  | _, .orL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_or o h; exact ⟨.orL c, by simp [stepChildL, hc], hs⟩
  | _, .orR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_or o h; exact ⟨.orR c, by simp [stepChildL, hc], hs⟩
  | _, .diaB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_or o h; exact ⟨.diaB c, by simp [stepChildL, hc], hs⟩
  | _, .boxB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_or o h; exact ⟨.boxB c, by simp [stepChildL, hc], hs⟩
  | _, .muB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_or o h; exact ⟨.muB c, by simp [stepChildL, hc], hs⟩
  | _, .nuB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_or o h; exact ⟨.nuB c, by simp [stepChildL, hc], hs⟩
  | .tt, .here, _, _, h | .ff, .here, _, _, h | .atom _, .here, _, _, h
  | .negAtom _, .here, _, _, h | .fvar _, .here, _, _, h | .and _ _, .here, _, _, h
  | .dia _ _, .here, _, _, h | .box _ _, .here, _, _, h
  | .mu _ _, .here, _, _, h | .nu _ _, .here, _, _, h => by cases h

/-- Subformula at `stepChildR` for `or`. -/
theorem stepChildR_or : {φ : MuForm AP Act} → (o : Occ φ) → {ψ₁ ψ₂ : MuForm AP Act} →
    subAt o = .or ψ₁ ψ₂ → ∃ c, stepChildR o = some c ∧ subAt c = ψ₂
  | .or _ _, .here, _, _, h => by cases h; exact ⟨.orR .here, rfl, rfl⟩
  | _, .andL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_or o h; exact ⟨.andL c, by simp [stepChildR, hc], hs⟩
  | _, .andR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_or o h; exact ⟨.andR c, by simp [stepChildR, hc], hs⟩
  | _, .orL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_or o h; exact ⟨.orL c, by simp [stepChildR, hc], hs⟩
  | _, .orR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_or o h; exact ⟨.orR c, by simp [stepChildR, hc], hs⟩
  | _, .diaB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_or o h; exact ⟨.diaB c, by simp [stepChildR, hc], hs⟩
  | _, .boxB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_or o h; exact ⟨.boxB c, by simp [stepChildR, hc], hs⟩
  | _, .muB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_or o h; exact ⟨.muB c, by simp [stepChildR, hc], hs⟩
  | _, .nuB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildR_or o h; exact ⟨.nuB c, by simp [stepChildR, hc], hs⟩
  | .tt, .here, _, _, h | .ff, .here, _, _, h | .atom _, .here, _, _, h
  | .negAtom _, .here, _, _, h | .fvar _, .here, _, _, h | .and _ _, .here, _, _, h
  | .dia _ _, .here, _, _, h | .box _ _, .here, _, _, h
  | .mu _ _, .here, _, _, h | .nu _ _, .here, _, _, h => by cases h

/-- Subformula at `stepChildL` for `dia`. -/
theorem stepChildL_dia : {φ : MuForm AP Act} → (o : Occ φ) → {a : Act} → {ψ : MuForm AP Act} →
    subAt o = .dia a ψ → ∃ c, stepChildL o = some c ∧ subAt c = ψ
  | .dia _ _, .here, _, _, h => by cases h; exact ⟨.diaB .here, rfl, rfl⟩
  | _, .andL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_dia o h; exact ⟨.andL c, by simp [stepChildL, hc], hs⟩
  | _, .andR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_dia o h; exact ⟨.andR c, by simp [stepChildL, hc], hs⟩
  | _, .orL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_dia o h; exact ⟨.orL c, by simp [stepChildL, hc], hs⟩
  | _, .orR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_dia o h; exact ⟨.orR c, by simp [stepChildL, hc], hs⟩
  | _, .diaB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_dia o h; exact ⟨.diaB c, by simp [stepChildL, hc], hs⟩
  | _, .boxB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_dia o h; exact ⟨.boxB c, by simp [stepChildL, hc], hs⟩
  | _, .muB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_dia o h; exact ⟨.muB c, by simp [stepChildL, hc], hs⟩
  | _, .nuB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_dia o h; exact ⟨.nuB c, by simp [stepChildL, hc], hs⟩
  | .tt, .here, _, _, h | .ff, .here, _, _, h | .atom _, .here, _, _, h
  | .negAtom _, .here, _, _, h | .fvar _, .here, _, _, h | .and _ _, .here, _, _, h
  | .or _ _, .here, _, _, h | .box _ _, .here, _, _, h
  | .mu _ _, .here, _, _, h | .nu _ _, .here, _, _, h => by cases h

/-- Subformula at `stepChildL` for `box`. -/
theorem stepChildL_box : {φ : MuForm AP Act} → (o : Occ φ) → {a : Act} → {ψ : MuForm AP Act} →
    subAt o = .box a ψ → ∃ c, stepChildL o = some c ∧ subAt c = ψ
  | .box _ _, .here, _, _, h => by cases h; exact ⟨.boxB .here, rfl, rfl⟩
  | _, .andL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_box o h; exact ⟨.andL c, by simp [stepChildL, hc], hs⟩
  | _, .andR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_box o h; exact ⟨.andR c, by simp [stepChildL, hc], hs⟩
  | _, .orL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_box o h; exact ⟨.orL c, by simp [stepChildL, hc], hs⟩
  | _, .orR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_box o h; exact ⟨.orR c, by simp [stepChildL, hc], hs⟩
  | _, .diaB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_box o h; exact ⟨.diaB c, by simp [stepChildL, hc], hs⟩
  | _, .boxB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_box o h; exact ⟨.boxB c, by simp [stepChildL, hc], hs⟩
  | _, .muB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_box o h; exact ⟨.muB c, by simp [stepChildL, hc], hs⟩
  | _, .nuB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_box o h; exact ⟨.nuB c, by simp [stepChildL, hc], hs⟩
  | .tt, .here, _, _, h | .ff, .here, _, _, h | .atom _, .here, _, _, h
  | .negAtom _, .here, _, _, h | .fvar _, .here, _, _, h | .and _ _, .here, _, _, h
  | .or _ _, .here, _, _, h | .dia _ _, .here, _, _, h
  | .mu _ _, .here, _, _, h | .nu _ _, .here, _, _, h => by cases h

/-- Subformula at `stepChildL` for `mu`. -/
theorem stepChildL_mu : {φ : MuForm AP Act} → (o : Occ φ) → {X : Nat} → {ψ : MuForm AP Act} →
    subAt o = .mu X ψ → ∃ c, stepChildL o = some c ∧ subAt c = ψ
  | .mu _ _, .here, _, _, h => by cases h; exact ⟨.muB .here, rfl, rfl⟩
  | _, .andL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_mu o h; exact ⟨.andL c, by simp [stepChildL, hc], hs⟩
  | _, .andR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_mu o h; exact ⟨.andR c, by simp [stepChildL, hc], hs⟩
  | _, .orL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_mu o h; exact ⟨.orL c, by simp [stepChildL, hc], hs⟩
  | _, .orR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_mu o h; exact ⟨.orR c, by simp [stepChildL, hc], hs⟩
  | _, .diaB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_mu o h; exact ⟨.diaB c, by simp [stepChildL, hc], hs⟩
  | _, .boxB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_mu o h; exact ⟨.boxB c, by simp [stepChildL, hc], hs⟩
  | _, .muB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_mu o h; exact ⟨.muB c, by simp [stepChildL, hc], hs⟩
  | _, .nuB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_mu o h; exact ⟨.nuB c, by simp [stepChildL, hc], hs⟩
  | .tt, .here, _, _, h | .ff, .here, _, _, h | .atom _, .here, _, _, h
  | .negAtom _, .here, _, _, h | .fvar _, .here, _, _, h | .and _ _, .here, _, _, h
  | .or _ _, .here, _, _, h | .dia _ _, .here, _, _, h
  | .box _ _, .here, _, _, h | .nu _ _, .here, _, _, h => by cases h

/-- Subformula at `stepChildL` for `nu`. -/
theorem stepChildL_nu : {φ : MuForm AP Act} → (o : Occ φ) → {X : Nat} → {ψ : MuForm AP Act} →
    subAt o = .nu X ψ → ∃ c, stepChildL o = some c ∧ subAt c = ψ
  | .nu _ _, .here, _, _, h => by cases h; exact ⟨.nuB .here, rfl, rfl⟩
  | _, .andL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_nu o h; exact ⟨.andL c, by simp [stepChildL, hc], hs⟩
  | _, .andR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_nu o h; exact ⟨.andR c, by simp [stepChildL, hc], hs⟩
  | _, .orL o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_nu o h; exact ⟨.orL c, by simp [stepChildL, hc], hs⟩
  | _, .orR o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_nu o h; exact ⟨.orR c, by simp [stepChildL, hc], hs⟩
  | _, .diaB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_nu o h; exact ⟨.diaB c, by simp [stepChildL, hc], hs⟩
  | _, .boxB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_nu o h; exact ⟨.boxB c, by simp [stepChildL, hc], hs⟩
  | _, .muB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_nu o h; exact ⟨.muB c, by simp [stepChildL, hc], hs⟩
  | _, .nuB o, _, _, h => by
      obtain ⟨c, hc, hs⟩ := stepChildL_nu o h; exact ⟨.nuB c, by simp [stepChildL, hc], hs⟩
  | .tt, .here, _, _, h | .ff, .here, _, _, h | .atom _, .here, _, _, h
  | .negAtom _, .here, _, _, h | .fvar _, .here, _, _, h | .and _ _, .here, _, _, h
  | .or _ _, .here, _, _, h | .dia _ _, .here, _, _, h
  | .box _ _, .here, _, _, h | .mu _ _, .here, _, _, h => by cases h

/-- Inverse of `Occ.dual`: maps occurrences in `φ.dual` back to occurrences in `φ` without casts. -/
def undual : {φ : MuForm AP Act} → Occ φ.dual → Occ φ
  | .tt, .here => .here
  | .ff, .here => .here
  | .atom _, .here => .here
  | .negAtom _, .here => .here
  | .fvar _, .here => .here
  | .and _ _, .here => .here
  | .and _ _, .orL o => .andL (undual o)
  | .and _ _, .orR o => .andR (undual o)
  | .or _ _, .here => .here
  | .or _ _, .andL o => .orL (undual o)
  | .or _ _, .andR o => .orR (undual o)
  | .dia _ _, .here => .here
  | .dia _ _, .boxB o => .diaB (undual o)
  | .box _ _, .here => .here
  | .box _ _, .diaB o => .boxB (undual o)
  | .mu _ _, .here => .here
  | .mu _ _, .nuB o => .muB (undual o)
  | .nu _ _, .here => .here
  | .nu _ _, .muB o => .nuB (undual o)

/-- `undual (dual o) = o`. -/
@[simp] theorem undual_dual : {φ : MuForm AP Act} → (o : Occ φ) → undual o.dual = o
  | .tt, .here => rfl
  | .ff, .here => rfl
  | .atom _, .here => rfl
  | .negAtom _, .here => rfl
  | .fvar _, .here => rfl
  | .and _ _, .here => rfl
  | .and _ _, .andL o => congrArg Occ.andL (undual_dual o)
  | .and _ _, .andR o => congrArg Occ.andR (undual_dual o)
  | .or _ _, .here => rfl
  | .or _ _, .orL o => congrArg Occ.orL (undual_dual o)
  | .or _ _, .orR o => congrArg Occ.orR (undual_dual o)
  | .dia _ _, .here => rfl
  | .dia _ _, .diaB o => congrArg Occ.diaB (undual_dual o)
  | .box _ _, .here => rfl
  | .box _ _, .boxB o => congrArg Occ.boxB (undual_dual o)
  | .mu _ _, .here => rfl
  | .mu _ _, .muB o => congrArg Occ.muB (undual_dual o)
  | .nu _ _, .here => rfl
  | .nu _ _, .nuB o => congrArg Occ.nuB (undual_dual o)

/-- `dual (undual o) = o`. -/
@[simp] theorem dual_undual : {φ : MuForm AP Act} → (o : Occ φ.dual) → (undual o).dual = o
  | .tt, .here => rfl
  | .ff, .here => rfl
  | .atom _, .here => rfl
  | .negAtom _, .here => rfl
  | .fvar _, .here => rfl
  | .and _ _, .here => rfl
  | .and _ _, .orL o => congrArg Occ.orL (dual_undual o)
  | .and _ _, .orR o => congrArg Occ.orR (dual_undual o)
  | .or _ _, .here => rfl
  | .or _ _, .andL o => congrArg Occ.andL (dual_undual o)
  | .or _ _, .andR o => congrArg Occ.andR (dual_undual o)
  | .dia _ _, .here => rfl
  | .dia _ _, .boxB o => congrArg Occ.boxB (dual_undual o)
  | .box _ _, .here => rfl
  | .box _ _, .diaB o => congrArg Occ.diaB (dual_undual o)
  | .mu _ _, .here => rfl
  | .mu _ _, .nuB o => congrArg Occ.nuB (dual_undual o)
  | .nu _ _, .here => rfl
  | .nu _ _, .muB o => congrArg Occ.muB (dual_undual o)

end Occ

/-! ## Section 5: The Kozen–Emerson–Jutla Model-Checking Parity Game -/

/-- Positions of the model-checking parity game `mcParityGame M φ₀`: either a state-occurrence
pair `(s, o)` or one of the two absorbing terminal win sinks (`winEven` / `winOdd`). -/
inductive MCPos (S : Type) {AP Act : Type} (φ₀ : MuForm AP Act) : Type where
  -- Active game position pairing state `s` with subformula occurrence `o : Occ φ₀`.
  | pos (s : S) (o : Occ φ₀) : MCPos S φ₀
  -- Absorbing sink won by Even (priority `0`, self-loop).
  | winEven : MCPos S φ₀
  -- Absorbing sink won by Odd (priority `1`, self-loop).
  | winOdd : MCPos S φ₀

/-- Canonical dual position mapping `MCPos S φ₀ → MCPos S φ₀.dual`. -/
def MCPos.dual {S AP Act : Type} {φ₀ : MuForm AP Act} : MCPos S φ₀ → MCPos S φ₀.dual
  | .pos s o => .pos s o.dual
  | .winEven => .winOdd
  | .winOdd => .winEven

/-- Inverse of `MCPos.dual`, mapping positions of `mcParityGame M φ₀.dual` back to `mcParityGame M φ₀`. -/
def MCPos.undual {S AP Act : Type} {φ₀ : MuForm AP Act} : MCPos S φ₀.dual → MCPos S φ₀
  | .pos s o => .pos s o.undual
  | .winEven => .winOdd
  | .winOdd => .winEven

@[simp] private theorem mcPos_undual_dual {S AP Act : Type} {φ₀ : MuForm AP Act}
    (v : MCPos S φ₀) : v.dual.undual = v := by
  cases v <;> simp [MCPos.dual, MCPos.undual]

@[simp] private theorem mcPos_dual_undual {S AP Act : Type} {φ₀ : MuForm AP Act}
    (v : MCPos S φ₀.dual) : v.undual.dual = v := by
  cases v <;> simp [MCPos.dual, MCPos.undual]

/-- Priority function for `mcParityGame M φ₀`:
- `winEven` has priority `0` (even), `winOdd` has priority `1` (odd);
- non-binder subformulas have priority `0`;
- `μ`-binders at depth `d` have odd priority `2 * (φ₀.size - d) + 3`;
- `ν`-binders at depth `d` have even priority `2 * (φ₀.size - d) + 4`.
Every strict ancestor binder strictly dominates every descendant binder in priority. -/
def mcPrio {S AP Act : Type} {φ₀ : MuForm AP Act} : MCPos S φ₀ → Nat
  | .winEven => 0
  | .winOdd => 1
  | .pos _ o =>
      match o.subAt with
      | .mu _ _ => 2 * (φ₀.size - o.depth) + 3
      | .nu _ _ => 2 * (φ₀.size - o.depth) + 4
      | _ => 0

/-- Player ownership in `mcParityGame M φ₀`: Even owns `∨`, `⟨a⟩`, `⊥`, `μ`, and `μ`-variables;
Odd owns `∧`, `[a]`, `⊤`, `ν`, and `ν`-variables; atomic literals are owned by the winning side. -/
noncomputable def mcOwner {S AP Act : Type} (M : MuLTS S AP Act) {φ₀ : MuForm AP Act} :
    MCPos S φ₀ → Player
  | .winEven => .odd
  | .winOdd => .even
  | .pos s o =>
      match o.subAt with
      | .tt => .odd
      | .ff => .even
      | .atom p => @ite _ (s ∈ M.val p) (Classical.propDecidable _) .odd .even
      | .negAtom p => @ite _ (s ∉ M.val p) (Classical.propDecidable _) .odd .even
      | .fvar X =>
          match o.findBinder X with
          | some b => match b.subAt with | .mu _ _ => .even | _ => .odd
          | none => .even
      | .and _ _ => .odd
      | .or _ _ => .even
      | .dia _ _ => .even
      | .box _ _ => .odd
      | .mu _ _ => .even
      | .nu _ _ => .odd

/-- Edge relation of the Kozen–Emerson–Jutla model-checking parity game `mcParityGame M φ₀`. -/
def mcEdge {S AP Act : Type} (M : MuLTS S AP Act) {φ₀ : MuForm AP Act} :
    MCPos S φ₀ → MCPos S φ₀ → Prop
  | .winEven, v => v = .winEven
  | .winOdd, v => v = .winOdd
  | .pos s o, v =>
      match o.subAt with
      | .tt => v = .winEven
      | .ff => v = .winOdd
      | .atom p => (s ∈ M.val p ∧ v = .winEven) ∨ (s ∉ M.val p ∧ v = .winOdd)
      | .negAtom p => (s ∉ M.val p ∧ v = .winEven) ∨ (s ∈ M.val p ∧ v = .winOdd)
      | .fvar X =>
          match o.findBinder X with
          | some b => v = .pos s b
          | none => v = .winOdd
      | .and _ _ =>
          (∃ c, o.stepChildL = some c ∧ v = .pos s c) ∨
          (∃ c, o.stepChildR = some c ∧ v = .pos s c)
      | .or _ _ =>
          (∃ c, o.stepChildL = some c ∧ v = .pos s c) ∨
          (∃ c, o.stepChildR = some c ∧ v = .pos s c)
      | .dia a _ =>
          (∃ t ∈ M.step a s, ∃ c, o.stepChildL = some c ∧ v = .pos t c) ∨
          ((∀ t, t ∉ M.step a s) ∧ v = .winOdd)
      | .box a _ =>
          (∃ t ∈ M.step a s, ∃ c, o.stepChildL = some c ∧ v = .pos t c) ∨
          ((∀ t, t ∉ M.step a s) ∧ v = .winEven)
      | .mu _ _ => ∃ c, o.stepChildL = some c ∧ v = .pos s c
      | .nu _ _ => ∃ c, o.stepChildL = some c ∧ v = .pos s c

/-- The Kozen–Emerson–Jutla model-checking parity game `mcParityGame M φ₀` for a transition
system `M` and formula `φ₀`. -/
noncomputable def mcParityGame {S AP Act : Type} (M : MuLTS S AP Act) (φ₀ : MuForm AP Act) :
    ParityGame (MCPos S φ₀) where
  owner := mcOwner M
  edge := mcEdge M
  prio := mcPrio

/-! ## Section 6: Flagship Theorem 1 — Full Model-Checking Parity-Game Equivalence -/

private def updateNat (r : Nat → Nat) (X : Nat) (k : Nat) : Nat → Nat :=
  fun Y => if Y = X then k else r Y

private noncomputable def mcStepState {S AP Act : Type} (M : MuLTS S AP Act)
    {φ₀ : MuForm AP Act} (st : (Nat → Set S) × (Nat → Nat)) :
    MCPos S φ₀ → (Nat → Set S) × (Nat → Nat)
  | .winEven => st
  | .winOdd => st
  | .pos s o =>
      match o.subAt with
      | .nu Y χ => (updateEnv st.1 Y (muDenote M st.1 (.nu Y χ)), st.2)
      | .mu X χ =>
          @dite _ (∃ k, s ∈ (muStepHom M st.1 X χ)^[k + 1] ∅) (Classical.propDecidable _)
            (fun hex =>
              let k := @Nat.find (fun k => s ∈ (muStepHom M st.1 X χ)^[k + 1] ∅)
                (fun _ => Classical.propDecidable _) hex
              (updateEnv st.1 X ((muStepHom M st.1 X χ)^[k] ∅), updateNat st.2 X k))
            (fun _ => st)
      | _ => st

private noncomputable def mcStateOf {S AP Act : Type} (M : MuLTS S AP Act)
    {φ₀ : MuForm AP Act} : List (MCPos S φ₀) → (Nat → Set S) × (Nat → Nat)
  | [] => (fun _ => ∅, fun _ => 0)
  | [_] => (fun _ => ∅, fun _ => 0)
  | _ :: v :: rest => mcStepState M (mcStateOf M (v :: rest)) v

private noncomputable def evenSigStrategy {S AP Act : Type} (M : MuLTS S AP Act)
    {φ₀ : MuForm AP Act} (w : List (MCPos S φ₀)) : MCPos S φ₀ :=
  match w with
  | [] => .winEven
  | v :: _ =>
      let st := mcStateOf M w
      match v with
      | .winEven => .winEven
      | .winOdd => .winOdd
      | .pos s o =>
          match o.subAt with
          | .tt => .winEven
          | .ff => .winOdd
          | .atom p => @ite _ (s ∈ M.val p) (Classical.propDecidable _) .winEven .winOdd
          | .negAtom p => @ite _ (s ∉ M.val p) (Classical.propDecidable _) .winEven .winOdd
          | .fvar X =>
              match o.findBinder X with
              | some b => .pos s b
              | none => .winOdd
          | .and _ _ =>
              match o.stepChildL with
              | some c => .pos s c
              | none => .winOdd
          | .or ψ₁ _ =>
              @ite _ (s ∈ muDenote M st.1 ψ₁) (Classical.propDecidable _)
                (match o.stepChildL with | some c => .pos s c | none => .winOdd)
                (match o.stepChildR with | some c => .pos s c | none => .winOdd)
          | .dia a ψ =>
              @dite _ (∃ t ∈ M.step a s, t ∈ muDenote M st.1 ψ) (Classical.propDecidable _)
                (fun hex =>
                  match o.stepChildL with
                  | some c => .pos (Classical.choose hex) c
                  | none => .winOdd)
                (fun _ => .winOdd)
          | .box a _ =>
              @dite _ (∃ t, t ∈ M.step a s) (Classical.propDecidable _)
                (fun hex =>
                  match o.stepChildL with
                  | some c => .pos (Classical.choose hex) c
                  | none => .winEven)
                (fun _ => .winEven)
          | .mu _ _ =>
              match o.stepChildL with
              | some c => .pos s c
              | none => .winOdd
          | .nu _ _ =>
              match o.stepChildL with
              | some c => .pos s c
              | none => .winOdd

private def GoodState {S AP Act : Type} (M : MuLTS S AP Act) {φ₀ : MuForm AP Act}
    (v : MCPos S φ₀) (st : (Nat → Set S) × (Nat → Nat)) : Prop :=
  match v with
  | .winEven => True
  | .winOdd => False
  | .pos s o =>
      s ∈ muDenote M st.1 o.subAt ∧
      ∀ o_anc : Occ φ₀, Occ.StrictAncestor o_anc o →
        (∀ Y χ, o_anc.subAt = .nu Y χ → st.1 Y = muDenote M st.1 (.nu Y χ)) ∧
        (∀ X χ, o_anc.subAt = .mu X χ → st.1 X = (muStepHom M st.1 X χ)^[st.2 X] ∅)

private theorem goodState_step_valid {S AP Act : Type}
    (M : MuLTS S AP Act) {φ₀ : MuForm AP Act} (hclosed : φ₀.IsClosed)
    {v : MCPos S φ₀} {rest : List (MCPos S φ₀)}
    (hg : GoodState M v (mcStateOf M (v :: rest)))
    (ho : mcOwner M v = .even) :
    mcEdge M v (evenSigStrategy M (v :: rest)) := by
  cases v with
  | winEven => simp [mcOwner] at ho
  | winOdd => exact False.elim hg
  | pos s o =>
      obtain ⟨hsat, _⟩ := hg
      cases hsub : o.subAt with
      | tt => simp [mcOwner, hsub] at ho
      | ff => rw [hsub] at hsat; exact False.elim hsat
      | atom p =>
          rw [hsub] at hsat
          simp only [muDenote_atom] at hsat
          simp [mcOwner, hsub, hsat] at ho
      | negAtom p =>
          rw [hsub] at hsat
          simp only [muDenote_negAtom, Set.mem_compl_iff] at hsat
          simp [mcOwner, hsub, hsat] at ho
      | fvar X =>
          obtain ⟨b, hb⟩ := Occ.exists_findBinder_of_closed hclosed o hsub
          simp [evenSigStrategy, mcEdge, hsub, hb]
      | and _ _ => simp [mcOwner, hsub] at ho
      | or ψ₁ _ =>
          by_cases h1 : s ∈ muDenote M (mcStateOf M (.pos s o :: rest)).1 ψ₁
          · obtain ⟨c, hc, _⟩ := Occ.stepChildL_or o hsub
            simp only [evenSigStrategy, mcEdge, hsub, h1, ↓reduceIte, hc]
            exact Or.inl ⟨c, rfl, rfl⟩
          · obtain ⟨c, hc, _⟩ := Occ.stepChildR_or o hsub
            simp only [evenSigStrategy, mcEdge, hsub, h1, ↓reduceIte, hc]
            exact Or.inr ⟨c, rfl, rfl⟩
      | dia a ψ =>
          rw [hsub] at hsat
          have hex : ∃ t ∈ M.step a s, t ∈ muDenote M (mcStateOf M (.pos s o :: rest)).1 ψ := hsat
          obtain ⟨c, hc, _⟩ := Occ.stepChildL_dia o hsub
          simp only [evenSigStrategy, mcEdge, hsub, hex, ↓reduceDIte, hc]
          have hch := Classical.choose_spec hex
          exact Or.inl ⟨Classical.choose hex, hch.1, c, rfl, rfl⟩
      | box _ _ => simp [mcOwner, hsub] at ho
      | mu _ _ =>
          obtain ⟨c, hc, _⟩ := Occ.stepChildL_mu o hsub
          simp only [evenSigStrategy, mcEdge, hsub, hc]
          exact ⟨c, rfl, rfl⟩
      | nu _ _ => simp [mcOwner, hsub] at ho

private theorem goodState_preserved {S AP Act : Type} [Fintype S]
    (M : MuLTS S AP Act) {φ₀ : MuForm AP Act} (hclosed : φ₀.IsClosed) (hu : UniqueBinders φ₀)
    {u v : MCPos S φ₀} {rest : List (MCPos S φ₀)}
    (hg : GoodState M v (mcStateOf M (v :: rest)))
    (hedge : mcEdge M v u)
    (hconf : mcOwner M v = .even → u = evenSigStrategy M (v :: rest)) :
    GoodState M u (mcStateOf M (u :: v :: rest)) := by
  change GoodState M u (mcStepState M (mcStateOf M (v :: rest)) v)
  set st := mcStateOf M (v :: rest)
  cases v with
  | winEven => cases hedge; trivial
  | winOdd => exact False.elim hg
  | pos s o =>
      obtain ⟨hsat, hanc⟩ := hg
      cases hsub : o.subAt with
      | tt =>
          simp only [mcEdge, hsub] at hedge
          rw [hedge]; trivial
      | ff =>
          rw [hsub] at hsat; exact False.elim hsat
      | atom p =>
          simp only [mcEdge, hsub] at hedge
          rw [hsub] at hsat
          rcases hedge with ⟨_, rfl⟩ | ⟨hnot, _⟩
          · trivial
          · exact absurd hsat hnot
      | negAtom p =>
          simp only [mcEdge, hsub] at hedge
          rw [hsub] at hsat
          rcases hedge with ⟨_, rfl⟩ | ⟨hmem, _⟩
          · trivial
          · exact absurd hmem hsat
      | fvar X =>
          simp only [mcStepState, hsub]
          simp only [mcEdge, hsub] at hedge
          rw [hsub] at hsat
          obtain ⟨b, hb⟩ := Occ.exists_findBinder_of_closed hclosed o hsub
          simp only [hb] at hedge
          subst hedge
          obtain ⟨hb_anc, ⟨χ, hb_sub⟩⟩ := Occ.findBinder_spec o X hb
          have hanc_b := hanc b hb_anc
          refine ⟨?_, fun o' ho' => hanc o' ⟨Occ.isAncestor_trans ho'.1 hb_anc.1,
            fun heq => by
              subst heq
              have h1 := Occ.depth_lt_of_strictAncestor ho'
              have h2 := Occ.depth_lt_of_strictAncestor hb_anc
              omega⟩⟩
          rcases hb_sub with hmu | hnu
          · rw [hmu]
            have hX := hanc_b.2 X χ hmu
            simp only [muDenote_fvar] at hsat
            rw [hX] at hsat
            exact iterate_empty_le_lfp (muStepHom M st.1 X χ) (st.2 X) hsat
          · rw [hnu]
            have hX := hanc_b.1 X χ hnu
            simp only [muDenote_fvar] at hsat
            rw [hX] at hsat
            exact hsat
      | and ψ₁ ψ₂ =>
          simp only [mcStepState, hsub]
          simp only [mcEdge, hsub] at hedge
          rw [hsub] at hsat
          rcases hedge with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
          · obtain ⟨c', hc', hsubc'⟩ := Occ.stepChildL_and o hsub
            rw [hc] at hc'; cases hc'
            obtain ⟨ha, hd⟩ := Occ.stepChildL_anc o hc
            refine ⟨by rw [hsubc']; exact hsat.1, fun o' ho' => ?_⟩
            rcases (Occ.strictAncestor_of_child ha hd o').mp ho' with rfl | ho_old
            · exact ⟨fun _ _ h => (by rw [hsub] at h; cases h),
                fun _ _ h => (by rw [hsub] at h; cases h)⟩
            · exact hanc o' ho_old
          · obtain ⟨c', hc', hsubc'⟩ := Occ.stepChildR_and o hsub
            rw [hc] at hc'; cases hc'
            obtain ⟨ha, hd⟩ := Occ.stepChildR_anc o hc
            refine ⟨by rw [hsubc']; exact hsat.2, fun o' ho' => ?_⟩
            rcases (Occ.strictAncestor_of_child ha hd o').mp ho' with rfl | ho_old
            · exact ⟨fun _ _ h => (by rw [hsub] at h; cases h),
                fun _ _ h => (by rw [hsub] at h; cases h)⟩
            · exact hanc o' ho_old
      | or ψ₁ ψ₂ =>
          simp only [mcStepState, hsub]
          rw [hsub] at hsat
          have hu_eq : u = evenSigStrategy M (.pos s o :: rest) :=
            hconf (by simp [mcOwner, hsub])
          subst hu_eq
          have hst_eq : mcStateOf M (.pos s o :: rest) = st := rfl
          by_cases h1 : s ∈ muDenote M st.1 ψ₁
          · obtain ⟨c, hc, hsubc⟩ := Occ.stepChildL_or o hsub
            simp only [evenSigStrategy, hsub, hst_eq, h1, ↓reduceIte, hc]
            obtain ⟨ha, hd⟩ := Occ.stepChildL_anc o hc
            refine ⟨by rw [hsubc]; exact h1, fun o' ho' => ?_⟩
            rcases (Occ.strictAncestor_of_child ha hd o').mp ho' with rfl | ho_old
            · exact ⟨fun _ _ h => (by rw [hsub] at h; cases h),
                fun _ _ h => (by rw [hsub] at h; cases h)⟩
            · exact hanc o' ho_old
          · have h2 : s ∈ muDenote M st.1 ψ₂ := by
              rcases hsat with h | h
              · exact absurd h h1
              · exact h
            obtain ⟨c, hc, hsubc⟩ := Occ.stepChildR_or o hsub
            simp only [evenSigStrategy, hsub, hst_eq, h1, ↓reduceIte, hc]
            obtain ⟨ha, hd⟩ := Occ.stepChildR_anc o hc
            refine ⟨by rw [hsubc]; exact h2, fun o' ho' => ?_⟩
            rcases (Occ.strictAncestor_of_child ha hd o').mp ho' with rfl | ho_old
            · exact ⟨fun _ _ h => (by rw [hsub] at h; cases h),
                fun _ _ h => (by rw [hsub] at h; cases h)⟩
            · exact hanc o' ho_old
      | dia a ψ =>
          simp only [mcStepState, hsub]
          rw [hsub] at hsat
          have hu_eq : u = evenSigStrategy M (.pos s o :: rest) :=
            hconf (by simp [mcOwner, hsub])
          subst hu_eq
          have hst_eq : mcStateOf M (.pos s o :: rest) = st := rfl
          have hex : ∃ t ∈ M.step a s, t ∈ muDenote M st.1 ψ := hsat
          obtain ⟨c, hc, hsubc⟩ := Occ.stepChildL_dia o hsub
          simp only [evenSigStrategy, hsub, hst_eq, hex, ↓reduceDIte, hc]
          obtain ⟨ha, hd⟩ := Occ.stepChildL_anc o hc
          refine ⟨by rw [hsubc]; exact (Classical.choose_spec hex).2, fun o' ho' => ?_⟩
          rcases (Occ.strictAncestor_of_child ha hd o').mp ho' with rfl | ho_old
          · exact ⟨fun _ _ h => (by rw [hsub] at h; cases h),
              fun _ _ h => (by rw [hsub] at h; cases h)⟩
          · exact hanc o' ho_old
      | box a ψ =>
          simp only [mcStepState, hsub]
          simp only [mcEdge, hsub] at hedge
          rw [hsub] at hsat
          rcases hedge with ⟨t, ht, c, hc, rfl⟩ | ⟨_, rfl⟩
          · obtain ⟨c', hc', hsubc'⟩ := Occ.stepChildL_box o hsub
            rw [hc] at hc'; cases hc'
            obtain ⟨ha, hd⟩ := Occ.stepChildL_anc o hc
            refine ⟨by rw [hsubc']; exact hsat t ht, fun o' ho' => ?_⟩
            rcases (Occ.strictAncestor_of_child ha hd o').mp ho' with rfl | ho_old
            · exact ⟨fun _ _ h => (by rw [hsub] at h; cases h),
                fun _ _ h => (by rw [hsub] at h; cases h)⟩
            · exact hanc o' ho_old
          · trivial
      | mu X χ =>
          simp only [mcStepState, hsub]
          simp only [mcEdge, hsub] at hedge
          rw [hsub] at hsat
          obtain ⟨c, hc, rfl⟩ := hedge
          obtain ⟨c', hc', hsubc'⟩ := Occ.stepChildL_mu o hsub
          rw [hc] at hc'; cases hc'
          obtain ⟨ha, hd⟩ := Occ.stepChildL_anc o hc
          have hcard_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s⟩
          have hex : ∃ k, s ∈ (muStepHom M st.1 X χ)^[k + 1] ∅ := by
            refine ⟨Fintype.card S - 1, ?_⟩
            have h1 : Fintype.card S - 1 + 1 = Fintype.card S := by omega
            rw [h1, lfp_eq_iterate_empty_fintype]
            exact hsat
          simp only [hex, ↓reduceDIte]
          set k := @Nat.find (fun k => s ∈ (muStepHom M st.1 X χ)^[k + 1] ∅)
            (fun _ => Classical.propDecidable _) hex
          have hk_spec : s ∈ (muStepHom M st.1 X χ)^[k + 1] ∅ :=
            @Nat.find_spec (fun k => s ∈ (muStepHom M st.1 X χ)^[k + 1] ∅)
              (fun _ => Classical.propDecidable _) hex
          refine ⟨?_, fun o' ho' => ?_⟩
          · rw [hsubc']
            rw [Function.iterate_succ_apply' (⇑(muStepHom M st.1 X χ)) k ∅] at hk_spec
            exact hk_spec
          · rcases (Occ.strictAncestor_of_child ha hd o').mp ho' with rfl | ho_old
            · refine ⟨fun _ _ h => (by rw [hsub] at h; cases h), fun X' χ' h => ?_⟩
              rw [hsub] at h; cases h
              have hstep : muStepHom M (updateEnv st.1 X ((muStepHom M st.1 X χ)^[k] ∅)) X χ =
                  muStepHom M st.1 X χ := by
                ext A t
                show t ∈ muDenote M (updateEnv (updateEnv st.1 X _) X A) χ ↔
                  t ∈ muDenote M (updateEnv st.1 X A) χ
                rw [updateEnv_same]
              simp [updateEnv, updateNat, hstep]
            · have hXnotfree : X ∉ o'.subAt.freeVars :=
                Occ.not_mem_freeVars_strictAncestor hclosed hu ho_old (Or.inl hsub)
              have hXne_nu : ∀ Y' χ', o'.subAt = .nu Y' χ' → Y' ≠ X := by
                intro Y' χ' h' hEq; subst hEq
                exact ho_old.2 (Occ.binder_unique_of_uniqueBinders hu (Or.inr h') (Or.inl hsub))
              have hXne_mu : ∀ X' χ', o'.subAt = .mu X' χ' → X' ≠ X := by
                intro X' χ' h' hEq; subst hEq
                exact ho_old.2 (Occ.binder_unique_of_uniqueBinders hu (Or.inl h') (Or.inl hsub))
              refine ⟨fun Y' χ' h' => ?_, fun X' χ' h' => ?_⟩
              · have hne := hXne_nu Y' χ' h'
                simp only [updateEnv, hne, ↓reduceIte]
                rw [(hanc o' ho_old).1 Y' χ' h', ← h',
                    muDenote_updateEnv_of_not_mem M st.1 hXnotfree]
              · have hne := hXne_mu X' χ' h'
                simp only [updateEnv, updateNat, hne, ↓reduceIte]
                have hXnotfree_χ' : X ∉ χ'.freeVars := by
                  intro hm; apply hXnotfree
                  rw [h']; exact Finset.mem_erase.mpr ⟨Ne.symm hne, hm⟩
                have hstep : muStepHom M (updateEnv st.1 X ((muStepHom M st.1 X χ)^[k] ∅)) X' χ' =
                    muStepHom M st.1 X' χ' := by
                  ext A t
                  show t ∈ muDenote M (updateEnv (updateEnv st.1 X _) X' A) χ' ↔
                    t ∈ muDenote M (updateEnv st.1 X' A) χ'
                  rw [updateEnv_comm st.1 (Ne.symm hne),
                      muDenote_updateEnv_of_not_mem M (updateEnv st.1 X' A) hXnotfree_χ']
                rw [hstep]
                exact (hanc o' ho_old).2 X' χ' h'
      | nu Y χ =>
          simp only [mcStepState, hsub]
          simp only [mcEdge, hsub] at hedge
          rw [hsub] at hsat
          obtain ⟨c, hc, rfl⟩ := hedge
          obtain ⟨c', hc', hsubc'⟩ := Occ.stepChildL_nu o hsub
          rw [hc] at hc'; cases hc'
          obtain ⟨ha, hd⟩ := Occ.stepChildL_anc o hc
          refine ⟨?_, fun o' ho' => ?_⟩
          · rw [hsubc', ← kozen83_nu_unfold]
            exact hsat
          · rcases (Occ.strictAncestor_of_child ha hd o').mp ho' with rfl | ho_old
            · refine ⟨fun Y' χ' h => ?_, fun _ _ h => (by rw [hsub] at h; cases h)⟩
              rw [hsub] at h; cases h
              have hYnot : Y ∉ (MuForm.nu Y χ).freeVars := by simp [MuForm.freeVars]
              simp only [updateEnv, ↓reduceIte]
              rw [muDenote_updateEnv_of_not_mem M st.1 hYnot]
            · have hYnotfree : Y ∉ o'.subAt.freeVars :=
                Occ.not_mem_freeVars_strictAncestor hclosed hu ho_old (Or.inr hsub)
              have hYne_nu : ∀ Y' χ', o'.subAt = .nu Y' χ' → Y' ≠ Y := by
                intro Y' χ' h' hEq; subst hEq
                exact ho_old.2 (Occ.binder_unique_of_uniqueBinders hu (Or.inr h') (Or.inr hsub))
              have hYne_mu : ∀ X' χ', o'.subAt = .mu X' χ' → X' ≠ Y := by
                intro X' χ' h' hEq; subst hEq
                exact ho_old.2 (Occ.binder_unique_of_uniqueBinders hu (Or.inl h') (Or.inr hsub))
              refine ⟨fun Y' χ' h' => ?_, fun X' χ' h' => ?_⟩
              · have hne := hYne_nu Y' χ' h'
                simp only [updateEnv, hne, ↓reduceIte]
                rw [(hanc o' ho_old).1 Y' χ' h', ← h',
                    muDenote_updateEnv_of_not_mem M st.1 hYnotfree]
              · have hne := hYne_mu X' χ' h'
                have hYnotfree_χ' : Y ∉ χ'.freeVars := by
                  intro hm; apply hYnotfree
                  rw [h']; exact Finset.mem_erase.mpr ⟨Ne.symm hne, hm⟩
                simp only [updateEnv, hne, ↓reduceIte]
                have hstep : muStepHom M (updateEnv st.1 Y (muDenote M st.1 (.nu Y χ))) X' χ' =
                    muStepHom M st.1 X' χ' := by
                  ext A t
                  show t ∈ muDenote M (updateEnv (updateEnv st.1 Y _) X' A) χ' ↔
                    t ∈ muDenote M (updateEnv st.1 X' A) χ'
                  rw [updateEnv_comm st.1 (Ne.symm hne),
                      muDenote_updateEnv_of_not_mem M (updateEnv st.1 X' A) hYnotfree_χ']
                rw [hstep]
                exact (hanc o' ho_old).2 X' χ' h'

private theorem mcEdge_occ_step {S AP Act : Type} (M : MuLTS S AP Act) {φ₀ : MuForm AP Act}
    {s₁ s₂ : S} {o₁ o₂ : Occ φ₀} (h : mcEdge M (.pos s₁ o₁) (.pos s₂ o₂)) :
    (Occ.IsAncestor o₁ o₂ ∧ o₂.depth = o₁.depth + 1) ∨
    (∃ X, o₁.subAt = .fvar X ∧ o₁.findBinder X = some o₂ ∧ s₁ = s₂) := by
  cases hsub : o₁.subAt with
  | tt | ff => simp only [mcEdge, hsub] at h; cases h
  | atom _ | negAtom _ =>
      simp only [mcEdge, hsub] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | fvar X =>
      simp only [mcEdge, hsub] at h
      cases hfb : o₁.findBinder X with
      | none => rw [hfb] at h; cases h
      | some b =>
          rw [hfb] at h; cases h
          exact Or.inr ⟨X, rfl, hfb, rfl⟩
  | and _ _ | or _ _ =>
      simp only [mcEdge, hsub] at h
      rcases h with ⟨c, hc, hEq⟩ | ⟨c, hc, hEq⟩
      · cases hEq; exact Or.inl (Occ.stepChildL_anc o₁ hc)
      · cases hEq; exact Or.inl (Occ.stepChildR_anc o₁ hc)
  | dia _ _ | box _ _ =>
      simp only [mcEdge, hsub] at h
      rcases h with ⟨_, _, c, hc, hEq⟩ | ⟨_, hEq⟩
      · cases hEq; exact Or.inl (Occ.stepChildL_anc o₁ hc)
      · cases hEq
  | mu _ _ | nu _ _ =>
      simp only [mcEdge, hsub] at h
      obtain ⟨c, hc, hEq⟩ := h
      cases hEq; exact Or.inl (Occ.stepChildL_anc o₁ hc)

private theorem evenWins_of_sat {S AP Act : Type} [Fintype S]
    (M : MuLTS S AP Act) (φ₀ : MuForm AP Act) (hclosed : φ₀.IsClosed) (hu : UniqueBinders φ₀)
    (s₀ : S) (hsat : s₀ ∈ muDenote M (fun _ => ∅) φ₀) :
    EvenWins (mcParityGame M φ₀) (.pos s₀ .here) := by
  refine ⟨evenSigStrategy M, ?_, ?_⟩
  · have hgood : ∀ w, ValidPrefix (mcParityGame M φ₀) (.pos s₀ .here) w →
        ConformsPrefix (mcParityGame M φ₀) .even (evenSigStrategy M) w →
        match w with
        | [] => True
        | v :: rest => GoodState M v (mcStateOf M (v :: rest)) := by
      intro w hv hc
      induction hv with
      | base =>
          refine ⟨hsat, fun o_anc hanc => ?_⟩
          exact absurd (Occ.eq_here_of_depth_zero (by
            have := Occ.depth_le_of_isAncestor hanc.1
            simp [Occ.depth] at this; exact this)) hanc.2
      | @step u v rest hv_prev hedge ih =>
          cases hc with
          | step hc_prev hconf =>
              exact goodState_preserved M hclosed hu (ih hc_prev) hedge hconf
    intro v rest hv hc ho
    exact goodState_step_valid M hclosed (hgood (v :: rest) hv hc) ho
  · intro π ⟨hstart, hsteps⟩ hconf
    have hgood_play : ∀ i, GoodState M (π i) (mcStateOf M (revPrefix π i)) := by
      intro i
      induction i with
      | zero =>
          rw [revPrefix, hstart]
          refine ⟨hsat, fun o_anc hanc => ?_⟩
          exact absurd (Occ.eq_here_of_depth_zero (by
            have := Occ.depth_le_of_isAncestor hanc.1
            simp [Occ.depth] at this; exact this)) hanc.2
      | succ i ih =>
          rw [revPrefix]
          cases hri : revPrefix π i with
          | nil => cases i <;> simp [revPrefix] at hri
          | cons v rest =>
              have hv : v = π i := by
                cases i <;> simp [revPrefix] at hri <;> exact hri.1.symm
              subst hv
              rw [hri] at ih
              have hconf_i : mcOwner M (π i) = .even →
                  π (i + 1) = evenSigStrategy M (π i :: rest) := by
                intro ho; rw [← hri]; exact hconf i ho
              exact goodState_preserved M hclosed hu ih (hsteps i) hconf_i
    by_cases hwin : ∃ N, π N = .winEven
    · obtain ⟨N, hN⟩ := hwin
      have hall : ∀ i ≥ N, π i = .winEven := by
        intro i hi
        induction hi with
        | refl => exact hN
        | @step k _ ih => have hs := hsteps k; rw [ih] at hs; exact hs
      refine ⟨0, rfl, fun M₀ => ⟨max N M₀, Nat.le_max_right _ _, by
          show mcPrio (π (max N M₀)) = 0
          rw [hall (max N M₀) (Nat.le_max_left _ _)]; rfl⟩,
        ⟨N, fun i hi => by
          show mcPrio (π i) ≤ 0
          rw [hall i hi]; exact le_rfl⟩⟩
    · push Not at hwin
      have hpos : ∀ i, ∃ s o, π i = .pos s o := by
        intro i
        cases hpi : π i with
        | pos s o => exact ⟨s, o, rfl⟩
        | winEven => exact absurd hpi (hwin i)
        | winOdd =>
            have hg := hgood_play i
            rw [hpi] at hg
            exact False.elim hg
      let stateSeq : Nat → S := fun i => Classical.choose (hpos i)
      let occSeq : Nat → Occ φ₀ := fun i => Classical.choose (Classical.choose_spec (hpos i))
      have hπ_eq : ∀ i, π i = .pos (stateSeq i) (occSeq i) :=
        fun i => Classical.choose_spec (Classical.choose_spec (hpos i))
      have hdb : ∀ i, (occSeq i).depth < φ₀.size := fun i => Occ.depth_lt_size (occSeq i)
      obtain ⟨d_min, _, hmin_inf, ⟨N₀, hmin_ev⟩⟩ := exists_min_infOften hdb
      obtain ⟨i₁, hi₁, hd₁⟩ := hmin_inf N₀
      set oStar := occSeq i₁
      have hdesc : ∀ k : Nat, Occ.IsAncestor oStar (occSeq (i₁ + k)) := by
        intro k
        induction k with
        | zero => exact Occ.isAncestor_refl oStar
        | succ k ih =>
            have hedge := hsteps (i₁ + k)
            rw [hπ_eq (i₁ + k), hπ_eq (i₁ + k + 1)] at hedge
            rcases mcEdge_occ_step M hedge with ⟨hanc_step, _⟩ | ⟨X, _, hfb, _⟩
            · exact Occ.isAncestor_trans ih hanc_step
            · obtain ⟨hfb_anc, _⟩ := Occ.findBinder_spec (occSeq (i₁ + k)) X hfb
              rcases Occ.isAncestor_total_of_common_desc ih hfb_anc.1 with h1 | h2
              · exact h1
              · have hge := hmin_ev (i₁ + k + 1) (by omega)
                have hle := Occ.depth_le_of_isAncestor h2
                have heq := Occ.eq_of_isAncestor_of_depth_eq h2 (by omega)
                rw [heq]; exact Occ.isAncestor_refl _
      have hvisit_eq : ∀ j ≥ i₁, (occSeq j).depth = d_min → occSeq j = oStar := by
        intro j hj hd
        have hk : j = i₁ + (j - i₁) := by omega
        have hanc := hdesc (j - i₁)
        rw [← hk] at hanc
        exact (Occ.eq_of_isAncestor_of_depth_eq hanc (by omega)).symm
      have hoStar_inf : InfOften (fun j => occSeq j = oStar) := by
        intro N
        obtain ⟨j, hj, hdj⟩ := hmin_inf (max N i₁)
        exact ⟨j, le_trans (Nat.le_max_left _ _) hj,
          hvisit_eq j (le_trans (Nat.le_max_right _ _) hj) hdj⟩
      have hoStar_prev : ∀ j > i₁, occSeq j = oStar →
          ∃ X, (occSeq (j - 1)).subAt = .fvar X ∧ (occSeq (j - 1)).findBinder X = some oStar ∧
            stateSeq (j - 1) = stateSeq j := by
        intro j hj hjo
        have hedge := hsteps (j - 1)
        have hj1 : j - 1 + 1 = j := by omega
        rw [hj1, hπ_eq (j - 1), hπ_eq j, hjo] at hedge
        rcases mcEdge_occ_step M hedge with ⟨_, hdp⟩ | ⟨X, hsub, hfb, hsEq⟩
        · have hge := hmin_ev (j - 1) (by omega); omega
        · exact ⟨X, hsub, hfb, hsEq⟩
      obtain ⟨j₀, hj₀, hjo₀⟩ := hoStar_inf (i₁ + 1)
      obtain ⟨Xstar, _, hfb₀, _⟩ := hoStar_prev j₀ (by omega) hjo₀
      obtain ⟨_, ⟨χstar, hstar_sub⟩⟩ := Occ.findBinder_spec (occSeq (j₀ - 1)) Xstar hfb₀
      rcases hstar_sub with hstar_mu | hstar_nu
      · exfalso
        let stOf : Nat → (Nat → Set S) × (Nat → Nat) := fun i => mcStateOf M (revPrefix π i)
        have hst_succ : ∀ i, stOf (i + 1) = mcStepState M (stOf i) (π i) := by
          intro i
          show mcStateOf M (π (i + 1) :: revPrefix π i) = _
          cases hri : revPrefix π i with
          | nil => cases i <;> simp [revPrefix] at hri
          | cons v rest =>
              have hv : v = π i := by
                cases i <;> simp [revPrefix] at hri <;> exact hri.1.symm
              subst hv
              show mcStepState M (mcStateOf M (π i :: rest)) (π i) = _
              rw [← hri]
        have hrank_const_step : ∀ t ≥ i₁, occSeq t ≠ oStar →
            (stOf (t + 1)).2 Xstar = (stOf t).2 Xstar := by
          intro t _ hne
          rw [hst_succ t, hπ_eq t]
          cases hsubt : (occSeq t).subAt with
          | nu _ _ => simp [mcStepState, hsubt]
          | mu X' _ =>
              have hXne : X' ≠ Xstar := by
                intro hEq; subst hEq
                exact hne (Occ.binder_unique_of_uniqueBinders hu (Or.inl hsubt) (Or.inl hstar_mu))
              simp only [mcStepState, hsubt]
              split_ifs
              · simp [updateNat, Ne.symm hXne]
              · rfl
          | _ => simp [mcStepState, hsubt]
        have hdrop : ∀ j > i₁, occSeq j = oStar → (stOf (j + 1)).2 Xstar < (stOf j).2 Xstar := by
          intro j hj hjo
          obtain ⟨X', hsub_prev, hfb_prev, hsEq⟩ := hoStar_prev j hj hjo
          have hX'eq : X' = Xstar := by
            obtain ⟨_, ⟨_, hsub'⟩⟩ := Occ.findBinder_spec (occSeq (j - 1)) X' hfb_prev
            rcases hsub' with h1 | h2
            · rw [hstar_mu] at h1; cases h1; rfl
            · rw [hstar_mu] at h2; cases h2
          subst X'
          have hg_prev := hgood_play (j - 1)
          rw [hπ_eq (j - 1)] at hg_prev
          obtain ⟨hsat_prev, hanc_prev⟩ := hg_prev
          rw [hsub_prev, muDenote_fvar] at hsat_prev
          obtain ⟨hfb_anc, _⟩ := Occ.findBinder_spec (occSeq (j - 1)) Xstar hfb_prev
          have henv_prev := (hanc_prev oStar hfb_anc).2 Xstar χstar hstar_mu
          rw [henv_prev] at hsat_prev
          have hst_eq : stOf j = stOf (j - 1) := by
            have hj1 : j - 1 + 1 = j := by omega
            conv_lhs => rw [← hj1]
            rw [hst_succ (j - 1), hπ_eq (j - 1)]
            simp [mcStepState, hsub_prev]
          change stateSeq (j - 1) ∈
            (muStepHom M (stOf (j - 1)).1 Xstar χstar)^[(stOf (j - 1)).2 Xstar] ∅ at hsat_prev
          rw [← hst_eq, hsEq] at hsat_prev
          have hr_pos : 0 < (stOf j).2 Xstar := by
            by_contra h0
            have hz : (stOf j).2 Xstar = 0 := by omega
            rw [hz] at hsat_prev
            exact hsat_prev
          have hex : ∃ k, stateSeq j ∈ (muStepHom M (stOf j).1 Xstar χstar)^[k + 1] ∅ := by
            refine ⟨(stOf j).2 Xstar - 1, ?_⟩
            have h1 : (stOf j).2 Xstar - 1 + 1 = (stOf j).2 Xstar := by omega
            rw [h1]; exact hsat_prev
          rw [hst_succ j, hπ_eq j, hjo]
          simp only [mcStepState, hstar_mu, hex, ↓reduceDIte, updateNat, ↓reduceIte]
          have hle := @Nat.find_min'
            (fun k => stateSeq j ∈ (muStepHom M (stOf j).1 Xstar χstar)^[k + 1] ∅)
            (fun _ => Classical.propDecidable _) hex ((stOf j).2 Xstar - 1)
            (by have h1 : (stOf j).2 Xstar - 1 + 1 = (stOf j).2 Xstar := by omega
                rw [h1]; exact hsat_prev)
          omega
        have hnoninc : ∀ t ≥ i₁ + 1, (stOf (t + 1)).2 Xstar ≤ (stOf t).2 Xstar := by
          intro t ht
          by_cases ho : occSeq t = oStar
          · exact Nat.le_of_lt (hdrop t (by omega) ho)
          · exact le_of_eq (hrank_const_step t (by omega) ho)
        have hmono : ∀ a b, i₁ + 1 ≤ a → a ≤ b → (stOf b).2 Xstar ≤ (stOf a).2 Xstar := by
          intro a b ha hab
          induction hab with
          | refl => exact le_rfl
          | step hle ih => exact le_trans (hnoninc _ (le_trans ha hle)) ih
        have hdesc_rank : ∀ n : Nat,
            ∃ t ≥ i₁ + 1, (stOf t).2 Xstar + n ≤ (stOf (i₁ + 1)).2 Xstar := by
          intro n
          induction n with
          | zero => exact ⟨i₁ + 1, le_rfl, le_rfl⟩
          | succ n ih =>
              obtain ⟨t, ht, hle⟩ := ih
              obtain ⟨j, hj, hjo⟩ := hoStar_inf t
              have hdrop_j := hdrop j (by omega) hjo
              have hmt := hmono t j ht hj
              refine ⟨j + 1, by omega, by omega⟩
        obtain ⟨t, _, hle⟩ := hdesc_rank ((stOf (i₁ + 1)).2 Xstar + 1)
        omega
      · refine ⟨2 * (φ₀.size - d_min) + 4, by omega, ?_, ?_⟩
        · intro N
          obtain ⟨j, hj, hjo⟩ := hoStar_inf N
          refine ⟨j, hj, ?_⟩
          show mcPrio (π j) = _
          rw [hπ_eq j, hjo]
          simp [mcPrio, hstar_nu, oStar, hd₁]
        · refine ⟨i₁, fun j hj => ?_⟩
          show mcPrio (π j) ≤ _
          rw [hπ_eq j]
          have hdj : d_min ≤ (occSeq j).depth := hmin_ev j (le_trans hi₁ hj)
          have hltj : (occSeq j).depth < φ₀.size := Occ.depth_lt_size (occSeq j)
          cases hsubj : (occSeq j).subAt <;> simp only [mcPrio, hsubj] <;> omega

private theorem mcOwner_dual {S AP Act : Type} (M : MuLTS S AP Act) {φ₀ : MuForm AP Act}
    (hclosed : φ₀.IsClosed) (v : MCPos S φ₀) :
    mcOwner M v.dual = (mcOwner M v).dual := by
  cases v with
  | winEven => rfl
  | winOdd => rfl
  | pos s o =>
      cases hsub : o.subAt with
      | tt => simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, Player.dual]
      | ff => simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, Player.dual]
      | atom p =>
          by_cases h : s ∈ M.val p <;>
            simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, h, Player.dual]
      | negAtom p =>
          by_cases h : s ∈ M.val p <;>
            simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, h, Player.dual]
      | fvar X =>
          obtain ⟨b, hb⟩ := Occ.exists_findBinder_of_closed hclosed o hsub
          obtain ⟨_, ⟨_, hb_sub⟩⟩ := Occ.findBinder_spec o X hb
          simp only [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, Occ.findBinder_dual,
            hb, Option.map_some]
          rcases hb_sub with hmu | hnu
          · simp [hmu, MuForm.dual, Player.dual]
          · simp [hnu, MuForm.dual, Player.dual]
      | and _ _ => simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, Player.dual]
      | or _ _ => simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, Player.dual]
      | dia _ _ => simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, Player.dual]
      | box _ _ => simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, Player.dual]
      | mu _ _ => simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, Player.dual]
      | nu _ _ => simp [MCPos.dual, mcOwner, Occ.subAt_dual, hsub, MuForm.dual, Player.dual]

private theorem mcEdge_dual_iff {S AP Act : Type} (M : MuLTS S AP Act) {φ₀ : MuForm AP Act}
    (hclosed : φ₀.IsClosed) (u v : MCPos S φ₀) :
    mcEdge M u.dual v.dual ↔ mcEdge M u v := by
  have hinj : ∀ a b : MCPos S φ₀, a.dual = b.dual → a = b := fun a b h => by
    have := congrArg MCPos.undual h; simpa using this
  cases u with
  | winEven => cases v <;> simp [MCPos.dual, mcEdge]
  | winOdd => cases v <;> simp [MCPos.dual, mcEdge]
  | pos s o =>
      cases hsub : o.subAt with
      | tt => cases v <;> simp [MCPos.dual, mcEdge, Occ.subAt_dual, hsub, MuForm.dual]
      | ff => cases v <;> simp [MCPos.dual, mcEdge, Occ.subAt_dual, hsub, MuForm.dual]
      | atom p => cases v <;> simp [MCPos.dual, mcEdge, Occ.subAt_dual, hsub, MuForm.dual]
      | negAtom p => cases v <;> simp [MCPos.dual, mcEdge, Occ.subAt_dual, hsub, MuForm.dual]
      | fvar X =>
          obtain ⟨b, hb⟩ := Occ.exists_findBinder_of_closed hclosed o hsub
          simp only [MCPos.dual, mcEdge, Occ.subAt_dual, hsub, MuForm.dual, Occ.findBinder_dual,
            hb, Option.map_some]
          exact ⟨fun h => hinj v (.pos s b) h, fun h => by rw [h]⟩
      | and _ _ | or _ _ =>
          simp only [MCPos.dual, mcEdge, Occ.subAt_dual, hsub, MuForm.dual,
            Occ.stepChildL_dual, Occ.stepChildR_dual]
          constructor
          · rintro (⟨c', hc', hEq⟩ | ⟨c', hc', hEq⟩)
            · simp only [Option.map_eq_some_iff] at hc'
              obtain ⟨c, hc, rfl⟩ := hc'
              exact Or.inl ⟨c, hc, hinj v (.pos s c) hEq⟩
            · simp only [Option.map_eq_some_iff] at hc'
              obtain ⟨c, hc, rfl⟩ := hc'
              exact Or.inr ⟨c, hc, hinj v (.pos s c) hEq⟩
          · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
            · exact Or.inl ⟨c.dual, by simp [hc], rfl⟩
            · exact Or.inr ⟨c.dual, by simp [hc], rfl⟩
      | dia _ _ | box _ _ =>
          simp only [MCPos.dual, mcEdge, Occ.subAt_dual, hsub, MuForm.dual, Occ.stepChildL_dual]
          constructor
          · rintro (⟨t, ht, c', hc', hEq⟩ | ⟨hno, hEq⟩)
            · simp only [Option.map_eq_some_iff] at hc'
              obtain ⟨c, hc, rfl⟩ := hc'
              exact Or.inl ⟨t, ht, c, hc, hinj v (.pos t c) hEq⟩
            · exact Or.inr ⟨hno, by cases v <;> simp at hEq ⊢⟩
          · rintro (⟨t, ht, c, hc, rfl⟩ | ⟨hno, rfl⟩)
            · exact Or.inl ⟨t, ht, c.dual, by simp [hc], rfl⟩
            · exact Or.inr ⟨hno, rfl⟩
      | mu _ _ | nu _ _ =>
          simp only [MCPos.dual, mcEdge, Occ.subAt_dual, hsub, MuForm.dual, Occ.stepChildL_dual]
          constructor
          · rintro ⟨c', hc', hEq⟩
            simp only [Option.map_eq_some_iff] at hc'
            obtain ⟨c, hc, rfl⟩ := hc'
            exact ⟨c, hc, hinj v (.pos s c) hEq⟩
          · rintro ⟨c, hc, rfl⟩
            exact ⟨c.dual, by simp [hc], rfl⟩

private theorem oddWinsPlay_of_evenWinsPlay_dual {S AP Act : Type} (M : MuLTS S AP Act)
    {φ₀ : MuForm AP Act} (π : Nat → MCPos S φ₀)
    (hsteps : ∀ i, mcEdge M (π i) (π (i + 1)))
    (hwin_dual : EvenWinsPlay (mcParityGame M φ₀.dual) (fun i => (π i).dual)) :
    OddWinsPlay (mcParityGame M φ₀) π := by
  by_cases hwe : ∃ N, π N = .winEven
  · exfalso
    obtain ⟨N, hN⟩ := hwe
    have hall : ∀ i ≥ N, π i = .winEven := by
      intro i hi
      induction hi with
      | refl => exact hN
      | @step k _ ih => have hs := hsteps k; rw [ih] at hs; exact hs
    have hodd_dual : OddWinsPlay (mcParityGame M φ₀.dual) (fun i => (π i).dual) :=
      ⟨1, rfl, fun M₀ => ⟨max N M₀, Nat.le_max_right _ _, by
          show mcPrio (π (max N M₀)).dual = 1
          rw [hall (max N M₀) (Nat.le_max_left _ _)]; rfl⟩,
        ⟨N, fun i hi => by
          show mcPrio (π i).dual ≤ 1
          rw [hall i hi]; exact le_rfl⟩⟩
    exact not_evenWinsPlay_and_oddWinsPlay (mcParityGame M φ₀.dual) _ ⟨hwin_dual, hodd_dual⟩
  · by_cases hwo : ∃ N, π N = .winOdd
    · obtain ⟨N, hN⟩ := hwo
      have hall : ∀ i ≥ N, π i = .winOdd := by
        intro i hi
        induction hi with
        | refl => exact hN
        | @step k _ ih => have hs := hsteps k; rw [ih] at hs; exact hs
      exact ⟨1, rfl, fun M₀ => ⟨max N M₀, Nat.le_max_right _ _, by
          show mcPrio (π (max N M₀)) = 1
          rw [hall (max N M₀) (Nat.le_max_left _ _)]; rfl⟩,
        ⟨N, fun i hi => by
          show mcPrio (π i) ≤ 1
          rw [hall i hi]; exact le_rfl⟩⟩
    · push Not at hwe hwo
      have hpos : ∀ i, ∃ s o, π i = .pos s o := by
        intro i
        cases hpi : π i with
        | pos s o => exact ⟨s, o, rfl⟩
        | winEven => exact absurd hpi (hwe i)
        | winOdd => exact absurd hpi (hwo i)
      let stateSeq : Nat → S := fun i => Classical.choose (hpos i)
      let occSeq : Nat → Occ φ₀ := fun i => Classical.choose (Classical.choose_spec (hpos i))
      have hπ_eq : ∀ i, π i = .pos (stateSeq i) (occSeq i) :=
        fun i => Classical.choose_spec (Classical.choose_spec (hpos i))
      have hdb : ∀ i, (occSeq i).depth < φ₀.size := fun i => Occ.depth_lt_size (occSeq i)
      obtain ⟨d_min, _, hmin_inf, ⟨N₀, hmin_ev⟩⟩ := exists_min_infOften hdb
      obtain ⟨i₁, hi₁, hd₁⟩ := hmin_inf N₀
      set oStar := occSeq i₁
      have hdesc : ∀ k : Nat, Occ.IsAncestor oStar (occSeq (i₁ + k)) := by
        intro k
        induction k with
        | zero => exact Occ.isAncestor_refl oStar
        | succ k ih =>
            have hedge := hsteps (i₁ + k)
            rw [hπ_eq (i₁ + k), hπ_eq (i₁ + k + 1)] at hedge
            rcases mcEdge_occ_step M hedge with ⟨hanc_step, _⟩ | ⟨X, _, hfb, _⟩
            · exact Occ.isAncestor_trans ih hanc_step
            · obtain ⟨hfb_anc, _⟩ := Occ.findBinder_spec (occSeq (i₁ + k)) X hfb
              rcases Occ.isAncestor_total_of_common_desc ih hfb_anc.1 with h1 | h2
              · exact h1
              · have hge := hmin_ev (i₁ + k + 1) (by omega)
                have hle := Occ.depth_le_of_isAncestor h2
                have heq := Occ.eq_of_isAncestor_of_depth_eq h2 (by omega)
                rw [heq]; exact Occ.isAncestor_refl _
      have hvisit_eq : ∀ j ≥ i₁, (occSeq j).depth = d_min → occSeq j = oStar := by
        intro j hj hd
        have hk : j = i₁ + (j - i₁) := by omega
        have hanc := hdesc (j - i₁)
        rw [← hk] at hanc
        exact (Occ.eq_of_isAncestor_of_depth_eq hanc (by omega)).symm
      have hoStar_inf : InfOften (fun j => occSeq j = oStar) := by
        intro N
        obtain ⟨j, hj, hdj⟩ := hmin_inf (max N i₁)
        exact ⟨j, le_trans (Nat.le_max_left _ _) hj,
          hvisit_eq j (le_trans (Nat.le_max_right _ _) hj) hdj⟩
      obtain ⟨j₀, hj₀, hjo₀⟩ := hoStar_inf (i₁ + 1)
      have hedge₀ := hsteps (j₀ - 1)
      have hj01 : j₀ - 1 + 1 = j₀ := by omega
      rw [hj01, hπ_eq (j₀ - 1), hπ_eq j₀, hjo₀] at hedge₀
      have hfb_ex : ∃ X, (occSeq (j₀ - 1)).findBinder X = some oStar := by
        rcases mcEdge_occ_step M hedge₀ with ⟨_, hdp⟩ | ⟨X, _, hfb, _⟩
        · have hge := hmin_ev (j₀ - 1) (by omega); omega
        · exact ⟨X, hfb⟩
      obtain ⟨Xstar, hfb₀⟩ := hfb_ex
      obtain ⟨_, ⟨_, hstar_sub⟩⟩ := Occ.findBinder_spec (occSeq (j₀ - 1)) Xstar hfb₀
      rcases hstar_sub with hstar_mu | hstar_nu
      · refine ⟨2 * (φ₀.size - d_min) + 3, by omega, ?_, ?_⟩
        · intro N
          obtain ⟨j, hj, hjo⟩ := hoStar_inf N
          refine ⟨j, hj, ?_⟩
          show mcPrio (π j) = _
          rw [hπ_eq j, hjo]
          simp [mcPrio, hstar_mu, oStar, hd₁]
        · refine ⟨i₁, fun j hj => ?_⟩
          show mcPrio (π j) ≤ _
          rw [hπ_eq j]
          have hdj : d_min ≤ (occSeq j).depth := hmin_ev j (le_trans hi₁ hj)
          have hltj : (occSeq j).depth < φ₀.size := Occ.depth_lt_size (occSeq j)
          by_cases heq : (occSeq j).depth = d_min
          · have hjo := hvisit_eq j hj heq
            rw [hjo]; simp [mcPrio, hstar_mu, oStar, hd₁]
          · cases hsubj : (occSeq j).subAt <;> simp only [mcPrio, hsubj] <;> omega
      · exfalso
        have hodd_dual : OddWinsPlay (mcParityGame M φ₀.dual) (fun i => (π i).dual) := by
          refine ⟨2 * (φ₀.dual.size - d_min) + 3, by omega, ?_, ?_⟩
          · intro N
            obtain ⟨j, hj, hjo⟩ := hoStar_inf N
            refine ⟨j, hj, ?_⟩
            show mcPrio (π j).dual = _
            rw [hπ_eq j, hjo]
            simp [MCPos.dual, mcPrio, Occ.subAt_dual, hstar_nu, MuForm.dual, Occ.depth_dual,
              oStar, hd₁]
          · refine ⟨i₁, fun j hj => ?_⟩
            show mcPrio (π j).dual ≤ _
            rw [hπ_eq j]
            have hdj : d_min ≤ (occSeq j).depth := hmin_ev j (le_trans hi₁ hj)
            have hltj : (occSeq j).depth < φ₀.size := Occ.depth_lt_size (occSeq j)
            by_cases heq : (occSeq j).depth = d_min
            · have hjo := hvisit_eq j hj heq
              rw [hjo]
              simp [MCPos.dual, mcPrio, Occ.subAt_dual, hstar_nu, MuForm.dual, Occ.depth_dual,
                oStar, hd₁]
            · cases hsubj : (occSeq j).dual.subAt <;>
                simp only [MCPos.dual, mcPrio, hsubj, Occ.depth_dual, MuForm.size_dual] <;> omega
        exact not_evenWinsPlay_and_oddWinsPlay (mcParityGame M φ₀.dual) _ ⟨hwin_dual, hodd_dual⟩

private theorem oddWins_of_evenWins_dual {S AP Act : Type} (M : MuLTS S AP Act)
    {φ₀ : MuForm AP Act} (hclosed : φ₀.IsClosed) (s₀ : S)
    (hwin : EvenWins (mcParityGame M φ₀.dual) (.pos s₀ .here)) :
    OddWins (mcParityGame M φ₀) (.pos s₀ .here) := by
  obtain ⟨σD, hvD, hwD⟩ := hwin
  let σO : List (MCPos S φ₀) → MCPos S φ₀ := fun w => (σD (w.map MCPos.dual)).undual
  refine ⟨σO, ?_, ?_⟩
  · have hmap : ∀ w, ValidPrefix (mcParityGame M φ₀) (.pos s₀ .here) w →
        ConformsPrefix (mcParityGame M φ₀) .odd σO w →
        ValidPrefix (mcParityGame M φ₀.dual) (.pos s₀ .here) (w.map MCPos.dual) ∧
        ConformsPrefix (mcParityGame M φ₀.dual) .even σD (w.map MCPos.dual) := by
      intro w hv hc
      induction hv with
      | base => exact ⟨.base, .base (MCPos.pos s₀ .here)⟩
      | @step u v rest hv_prev hedge ih =>
          cases hc with
          | step hc_prev hconf =>
              obtain ⟨hv', hc'⟩ := ih hc_prev
              refine ⟨.step hv' ((mcEdge_dual_iff M hclosed v u).mpr hedge),
                .step hc' fun ho_dual => ?_⟩
              have ho : mcOwner M v = .odd := by
                have h1 := mcOwner_dual M hclosed v
                change mcOwner M v.dual = .even at ho_dual
                rw [ho_dual] at h1
                cases h2 : mcOwner M v with
                | even => rw [h2] at h1; simp [Player.dual] at h1
                | odd => rfl
              have hu := hconf ho
              rw [hu]; simp [σO]
    intro v rest hv hc ho
    obtain ⟨hv', hc'⟩ := hmap (v :: rest) hv hc
    have ho_dual : (mcParityGame M φ₀.dual).owner v.dual = .even := by
      change mcOwner M v.dual = .even
      change mcOwner M v = .odd at ho
      rw [mcOwner_dual M hclosed v, ho]; rfl
    have hedge_dual := hvD v.dual (rest.map MCPos.dual) hv' hc' ho_dual
    change mcEdge M v (σO (v :: rest))
    rw [← mcEdge_dual_iff M hclosed]
    simpa [σO, mcParityGame] using hedge_dual
  · intro π ⟨hstart, hsteps⟩ hconf
    let πD : Nat → MCPos S φ₀.dual := fun i => (π i).dual
    have hrev_map : ∀ i, revPrefix πD i = (revPrefix π i).map MCPos.dual := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => simp [revPrefix, πD, ih]
    have hplayD : IsPlay (mcParityGame M φ₀.dual) (.pos s₀ .here) πD := by
      refine ⟨by simp [πD, hstart, MCPos.dual, Occ.dual], fun i => ?_⟩
      exact (mcEdge_dual_iff M hclosed (π i) (π (i + 1))).mpr (hsteps i)
    have hconfD : ConformsTo (mcParityGame M φ₀.dual) .even σD πD := by
      intro i ho_dual
      have ho : mcOwner M (π i) = .odd := by
        have h1 := mcOwner_dual M hclosed (π i)
        change mcOwner M (π i).dual = .even at ho_dual
        rw [ho_dual] at h1
        cases h2 : mcOwner M (π i) with
        | even => rw [h2] at h1; simp [Player.dual] at h1
        | odd => rfl
      have hstep := hconf i ho
      show (π (i + 1)).dual = σD (revPrefix πD i)
      rw [hstep, hrev_map i]
      simp [σO]
    exact oddWinsPlay_of_evenWinsPlay_dual M π hsteps (hwD πD hplayD hconfD)

/-- **Flagship Theorem 1 (Kozen–Emerson–Jutla Finite-State Model-Checking Parity Game
Characterization — Full General `L_μ`):**
for every finite `MuLTS` (`[Fintype S]`) and every closed well-named formula `φ₀` of arbitrary
alternation depth `k`, a state `s` satisfies `φ₀` under the Knaster–Tarski semantics if and only
if Player Even has a winning strategy from `(s, .here)` in `mcParityGame M φ₀`. -/
theorem kozen83_mc_parity_game_iff {S AP Act : Type} [Fintype S]
    (M : MuLTS S AP Act) (φ₀ : MuForm AP Act) (hclosed : φ₀.IsClosed) (hu : UniqueBinders φ₀)
    (s : S) :
    s ∈ muDenote M (fun _ => ∅) φ₀ ↔ EvenWins (mcParityGame M φ₀) (.pos s .here) := by
  constructor
  · exact evenWins_of_sat M φ₀ hclosed hu s
  · intro heven
    by_contra hnot
    have hsat_dual : s ∈ muDenote M (fun _ => ∅) φ₀.dual := by
      rw [kozen83_dual_complement_closed M hclosed (fun _ => ∅)]
      exact hnot
    have heven_dual : EvenWins (mcParityGame M φ₀.dual) (.pos s .here) :=
      evenWins_of_sat M φ₀.dual (MuForm.isClosed_dual.mpr hclosed)
        ((uniqueBinders_dual φ₀).mpr hu) s hsat_dual
    have hodd : OddWins (mcParityGame M φ₀) (.pos s .here) :=
      oddWins_of_evenWins_dual M hclosed s heven_dual
    exact not_evenWins_and_oddWins (mcParityGame M φ₀) (.pos s .here) ⟨heven, hodd⟩

/-- **Model-Checking Parity-Game Determinacy:**
every starting position `(s, .here)` of `mcParityGame M φ₀` (on finite `S`, closed well-named `φ₀`)
is won by either Even or Odd (and never both). -/
theorem kozen83_mc_parity_game_determined {S AP Act : Type} [Fintype S]
    (M : MuLTS S AP Act) (φ₀ : MuForm AP Act) (hclosed : φ₀.IsClosed) (hu : UniqueBinders φ₀)
    (s : S) :
    EvenWins (mcParityGame M φ₀) (.pos s .here) ∨ OddWins (mcParityGame M φ₀) (.pos s .here) := by
  by_cases h : s ∈ muDenote M (fun _ => ∅) φ₀
  · exact Or.inl (evenWins_of_sat M φ₀ hclosed hu s h)
  · have hsat_dual : s ∈ muDenote M (fun _ => ∅) φ₀.dual := by
      rw [kozen83_dual_complement_closed M hclosed (fun _ => ∅)]
      exact h
    exact Or.inr (oddWins_of_evenWins_dual M hclosed s
      (evenWins_of_sat M φ₀.dual (MuForm.isClosed_dual.mpr hclosed)
        ((uniqueBinders_dual φ₀).mpr hu) s hsat_dual))

end PNP.Kozen83FixedPointParityGameCore
