/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussS12Witnessing

/-!
# Full Intuitionistic Bounded Arithmetic `IS¹₂`: Calculi, Soundness, Embeddings, and Normal Forms

This module sets up the proof-theoretic backbone for Samuel R. Buss's intuitionistic bounded
arithmetic `IS¹₂` (Buss, *Ann. Pure Appl. Logic* 30(1):73–101, 1986,
`doi:10.1016/0168-0072(86)90049-1`; see also Cook and Urquhart, *Ann. Pure Appl. Logic*
63(2):103–200, 1993, `doi:10.1016/0168-0072(93)90044-E`) over the Buss formula language
`PNP.BussS12Witnessing.BussForm` (pure Cobham `PV₁` terms, bounded and sharply bounded
quantifiers).

The companion module `PNP.BussS12WitnessingCore` already provides the *free-cut-free normal
form* calculi `IS12Proof` / `S12Proof`, in which every formula occurring in a derivation lies
in `Σ₁ᵇ`. This module adds the **full** calculi, in which arbitrary bounded formulas may occur
and cuts are unrestricted, and relates them to the normal forms.

## Contents

1. **Section 1 — Formula classes and the Gödel–Gentzen translation.** Content-free formulas
   (`IsCF`: formulas whose realizers carry no information), quantifier-free formulas (`IsOpen`),
   and the Gödel–Gentzen negative translation `gg` (atoms are decidable and are left
   unchanged), together with its commutation with renaming and substitution and the facts that
   every translated formula is content-free and classically equivalent to the original.
2. **Section 2 — The calculus family `IS12Gen`.** A single-succedent intuitionistic sequent
   calculus over *all* bounded formulas, indexed by three switches:
   - `feas`: when `true`, implication introduction requires a sharply bounded antecedent and
     bounded-universal elimination requires a content-free or sharply bounded body (the
     *feasibly realizable* fragment handled by `PNP.IS12PolyTimeWitnessing`);
   - `cutSig`: when `true`, cut formulas must be `Σ₁ᵇ` (Buss's free-cut-free discipline);
   - `pm : PindMode`: which polynomial-induction schemes are available (`none`, `Σ₁ᵇ`-`PIND`, or
     `Σ₁ᵇ`-`PIND` plus `PIND` for Gödel–Gentzen images of `Σ₁ᵇ` formulas).
   The abbreviations `IS12Full`, `IS12Feas`, `IS12FreeCutFree`, and `IS12NN` name the
   instances used across this development.
3. **Section 3 — The classical calculus `S12Full`.** Multi-succedent `LK` over all bounded
   formulas with unrestricted cut and optional `Σ₁ᵇ`-`PIND`.
4. **Section 4 — Standard-model soundness** (`is12_sound`, `s12_full_sound`).
5. **Section 5 — Embeddings and normal forms.** Monotonicity in the switches,
   `IS12Proof ⊆ IS12Gen true true .sigma` (`is12_normal_form_embeds`),
   `S12Proof ⊆ S12Full true` (`s12_normal_form_embeds`), the intuitionistic-to-classical
   embedding `is12_embeds_in_s12`, and the **free-cut-free normal-form theorem**
   `is12_free_cut_free_normal_form`: every free-cut-free derivation of a `Σ₁ᵇ` sequent is
   already a Buss normal-form `IS12Proof` (the subformula property keeps every intermediate
   sequent inside `Σ₁ᵇ`).
6. **Section 6 — Concrete derivations**, including classical `LEM` for every bounded formula in
   `S12Full` and intuitionistic decidability of atoms in `IS12Feas`.

## Scope Notes

- The syntactic free-cut *elimination* procedure (rewriting an arbitrary-cut `IS12Full`
  derivation of a `Σ₁ᵇ` sequent into a free-cut-free one) is not mechanized here. The witnessing
  results of `PNP.IS12PolyTimeWitnessing` do not depend on it: they are proved by a realizability
  argument that handles unrestricted cuts directly for the feasible fragment `IS12Feas`.
-/

namespace PNP.IntuitionisticS12Core

open PNP.PV1BoundedArithmetic PNP.BussS12Witnessing

/-! ## Section 1: Formula Classes and the Gödel–Gentzen Translation -/

/-- Content-free formulas: those whose Buss-style realizers carry no computational information.
Atoms, `⊥`, `⊤`, negations, and bounded universal formulas are content-free; the class is closed
under conjunction, implication with content-free consequent, and sharply bounded universal
quantification. Disjunctions and existentials are never content-free. -/
def IsCF : ∀ {ctx : Nat}, BussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .neg _ | _, .allB _ _ => true
  | _, .conj φ ψ => IsCF φ && IsCF ψ
  | _, .impl _ ψ => IsCF ψ
  | _, .allSharp _ φ => IsCF φ
  | _, .disj _ _ | _, .exB _ _ | _, .exSharp _ _ => false

/-- Quantifier-free (open) formulas: atoms closed under the propositional connectives. -/
def IsOpen : ∀ {ctx : Nat}, BussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsOpen φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => IsOpen φ && IsOpen ψ
  | _, .exB _ _ | _, .allB _ _ | _, .exSharp _ _ | _, .allSharp _ _ => false

/-- The Gödel–Gentzen negative translation `φ ↦ φᴺ`. Atoms (`=`, `≤`) are decidable in `IS¹₂`
and are left unchanged; `∨`, `∃y ≤ t`, and `∃y ≤ |t|` are replaced by their De Morgan duals
under a negation, and every other connective is translated homomorphically. -/
def gg : ∀ {ctx : Nat}, BussForm ctx → BussForm ctx
  | _, .bot => .bot
  | _, .top => .top
  | _, .eq t₁ t₂ => .eq t₁ t₂
  | _, .le t₁ t₂ => .le t₁ t₂
  | _, .neg φ => .neg (gg φ)
  | _, .conj φ ψ => .conj (gg φ) (gg ψ)
  | _, .disj φ ψ => .neg (.conj (.neg (gg φ)) (.neg (gg ψ)))
  | _, .impl φ ψ => .impl (gg φ) (gg ψ)
  | _, .exB t φ => .neg (.allB t (.neg (gg φ)))
  | _, .allB t φ => .allB t (gg φ)
  | _, .exSharp t φ => .neg (.allSharp t (.neg (gg φ)))
  | _, .allSharp t φ => .allSharp t (gg φ)

/-- `IsCF` is invariant under variable renaming. -/
@[simp] theorem isCF_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    IsCF (φ.rename r) = IsCF φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ | _, _, _, .neg _
  | _, _, _, .allB _ _ | _, _, _, .disj _ _ | _, _, _, .exB _ _ | _, _, _, .exSharp _ _ => rfl
  | _, _, r, .conj φ ψ => congrArg₂ Bool.and (isCF_rename r φ) (isCF_rename r ψ)
  | _, _, r, .impl _ ψ => isCF_rename r ψ
  | _, _, r, .allSharp _ φ => isCF_rename (liftRen r) φ

/-- `IsCF` is invariant under term substitution. -/
@[simp] theorem isCF_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : BussForm ctx₁), IsCF (φ.subst σ) = IsCF φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ | _, _, _, .neg _
  | _, _, _, .allB _ _ | _, _, _, .disj _ _ | _, _, _, .exB _ _ | _, _, _, .exSharp _ _ => rfl
  | _, _, σ, .conj φ ψ => congrArg₂ Bool.and (isCF_subst σ φ) (isCF_subst σ ψ)
  | _, _, σ, .impl _ ψ => isCF_subst σ ψ
  | _, _, σ, .allSharp _ φ => isCF_subst (liftSubst σ) φ

/-- `IsOpen` is invariant under variable renaming. -/
@[simp] theorem isOpen_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    IsOpen (φ.rename r) = IsOpen φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ | _, _, _, .allB _ _ | _, _, _, .exSharp _ _ | _, _, _, .allSharp _ _ => rfl
  | _, _, r, .neg φ => isOpen_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isOpen_rename r φ) (isOpen_rename r ψ)

/-- `IsOpen` is invariant under term substitution. -/
@[simp] theorem isOpen_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : BussForm ctx₁), IsOpen (φ.subst σ) = IsOpen φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ | _, _, _, .allB _ _ | _, _, _, .exSharp _ _ | _, _, _, .allSharp _ _ => rfl
  | _, _, σ, .neg φ => isOpen_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isOpen_subst σ φ) (isOpen_subst σ ψ)

/-- Every quantifier-free formula is sharply bounded. -/
theorem isSigma0b_of_isOpen : ∀ {ctx : Nat} {φ : BussForm ctx},
    IsOpen φ = true → IsSigma0b φ = true
  | _, .bot, _ | _, .top, _ | _, .eq _ _, _ | _, .le _ _, _ => rfl
  | _, .neg φ, h => isSigma0b_of_isOpen (φ := φ) h
  | _, .conj φ ψ, h | _, .disj φ ψ, h | _, .impl φ ψ, h =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      Bool.and_eq_true_iff.mpr ⟨isSigma0b_of_isOpen (φ := φ) h1, isSigma0b_of_isOpen (φ := ψ) h2⟩
  | _, .exB _ _, h | _, .allB _ _, h | _, .exSharp _ _, h | _, .allSharp _ _, h => Bool.noConfusion h

/-- The Gödel–Gentzen translation commutes with variable renaming. -/
theorem gg_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    (gg (φ.rename r)) = (gg φ).rename r
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, r, .neg φ => by simp only [BussForm.rename, gg, gg_rename r φ]
  | _, _, r, .conj φ ψ => by simp only [BussForm.rename, gg, gg_rename r φ, gg_rename r ψ]
  | _, _, r, .disj φ ψ => by simp only [BussForm.rename, gg, gg_rename r φ, gg_rename r ψ]
  | _, _, r, .impl φ ψ => by simp only [BussForm.rename, gg, gg_rename r φ, gg_rename r ψ]
  | _, _, r, .exB t φ => by simp only [BussForm.rename, gg, gg_rename (liftRen r) φ]
  | _, _, r, .allB t φ => by simp only [BussForm.rename, gg, gg_rename (liftRen r) φ]
  | _, _, r, .exSharp t φ => by simp only [BussForm.rename, gg, gg_rename (liftRen r) φ]
  | _, _, r, .allSharp t φ => by simp only [BussForm.rename, gg, gg_rename (liftRen r) φ]

/-- The Gödel–Gentzen translation commutes with term substitution. -/
theorem gg_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (φ : BussForm ctx₁),
    (gg (φ.subst σ)) = (gg φ).subst σ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, σ, .neg φ => by simp only [BussForm.subst, gg, gg_subst σ φ]
  | _, _, σ, .conj φ ψ => by simp only [BussForm.subst, gg, gg_subst σ φ, gg_subst σ ψ]
  | _, _, σ, .disj φ ψ => by simp only [BussForm.subst, gg, gg_subst σ φ, gg_subst σ ψ]
  | _, _, σ, .impl φ ψ => by simp only [BussForm.subst, gg, gg_subst σ φ, gg_subst σ ψ]
  | _, _, σ, .exB t φ => by simp only [BussForm.subst, gg, gg_subst (liftSubst σ) φ]
  | _, _, σ, .allB t φ => by simp only [BussForm.subst, gg, gg_subst (liftSubst σ) φ]
  | _, _, σ, .exSharp t φ => by simp only [BussForm.subst, gg, gg_subst (liftSubst σ) φ]
  | _, _, σ, .allSharp t φ => by simp only [BussForm.subst, gg, gg_subst (liftSubst σ) φ]

/-- Every Gödel–Gentzen image is content-free: the negative translation removes all
computational content (disjunctions and existentials). -/
theorem isCF_gg : ∀ {ctx : Nat} (φ : BussForm ctx), IsCF (gg φ) = true
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .neg _ | _, .disj _ _ | _, .exB _ _
  | _, .allB _ _ | _, .exSharp _ _ => rfl
  | _, .conj φ ψ => Bool.and_eq_true_iff.mpr ⟨isCF_gg φ, isCF_gg ψ⟩
  | _, .impl _ ψ => isCF_gg ψ
  | _, .allSharp _ φ => isCF_gg φ

/-- Classical standard-model equivalence of the Gödel–Gentzen translation:
`Sat ρ φᴺ ↔ Sat ρ φ`. -/
theorem sat_gg_iff : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
    Sat ρ (gg φ) ↔ Sat ρ φ
  | _, _, .bot | _, _, .top | _, _, .eq _ _ | _, _, .le _ _ => Iff.rfl
  | _, ρ, .neg φ => not_congr (sat_gg_iff ρ φ)
  | _, ρ, .conj φ ψ => and_congr (sat_gg_iff ρ φ) (sat_gg_iff ρ ψ)
  | _, ρ, .impl φ ψ => imp_congr (sat_gg_iff ρ φ) (sat_gg_iff ρ ψ)
  | _, ρ, .disj φ ψ => by
      change ¬ (¬ Sat ρ (gg φ) ∧ ¬ Sat ρ (gg ψ)) ↔ Sat ρ φ ∨ Sat ρ ψ
      rw [sat_gg_iff ρ φ, sat_gg_iff ρ ψ]
      exact ⟨fun h => Classical.byContradiction fun hn => h ⟨fun h1 => hn (Or.inl h1),
        fun h2 => hn (Or.inr h2)⟩, fun h ⟨h1, h2⟩ => h.elim h1 h2⟩
  | _, ρ, .exB t φ => by
      change ¬ (∀ y, y ≤ evalTermPure ρ t → ¬ Sat (consEnv y ρ) (gg φ)) ↔
        ∃ y, y ≤ evalTermPure ρ t ∧ Sat (consEnv y ρ) φ
      simp only [sat_gg_iff]
      exact ⟨fun h => Classical.byContradiction fun hn => h fun y hy hs => hn ⟨y, hy, hs⟩,
        fun ⟨y, hy, hs⟩ h => h y hy hs⟩
  | _, ρ, .allB t φ => by
      change (∀ y, y ≤ evalTermPure ρ t → Sat (consEnv y ρ) (gg φ)) ↔
        ∀ y, y ≤ evalTermPure ρ t → Sat (consEnv y ρ) φ
      simp only [sat_gg_iff]
  | _, ρ, .exSharp t φ => by
      change ¬ (∀ y, y ≤ bitLen (evalTermPure ρ t) → ¬ Sat (consEnv y ρ) (gg φ)) ↔
        ∃ y, y ≤ bitLen (evalTermPure ρ t) ∧ Sat (consEnv y ρ) φ
      simp only [sat_gg_iff]
      exact ⟨fun h => Classical.byContradiction fun hn => h fun y hy hs => hn ⟨y, hy, hs⟩,
        fun ⟨y, hy, hs⟩ h => h y hy hs⟩
  | _, ρ, .allSharp t φ => by
      change (∀ y, y ≤ bitLen (evalTermPure ρ t) → Sat (consEnv y ρ) (gg φ)) ↔
        ∀ y, y ≤ bitLen (evalTermPure ρ t) → Sat (consEnv y ρ) φ
      simp only [sat_gg_iff]

/-! ### Environment Lemmas for Substitution and Weakening -/

/-- Evaluating a single-variable substitution instance amounts to extending the environment. -/
theorem consEnv_substOne_eq {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    (fun i : Fin (ctx + 1) => evalTermPure ρ (substOne t i)) = consEnv (evalTermPure ρ t) ρ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- Evaluating an in-place substitution for variable `0` amounts to replacing the head value. -/
theorem consEnv_substZeroInPlace_eq {ctx : Nat} (ρ : Fin ctx → Nat) (a : Nat)
    (u : PV1Term false (ctx + 1)) :
    (fun i : Fin (ctx + 1) => evalTermPure (consEnv a ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv a ρ) u) ρ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- Satisfaction of a single-variable substitution instance `φ(t)`. -/
theorem sat_substOne_iff {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) :
    Sat ρ (φ.subst (substOne t)) ↔ Sat (consEnv (evalTermPure ρ t) ρ) φ := by
  rw [sat_subst, consEnv_substOne_eq]

/-- Satisfaction of the halving instance `φ(⌊a/2⌋)` used by `PIND`. -/
theorem sat_substHalf_iff {ctx : Nat} (ρ : Fin ctx → Nat) (a : Nat) (φ : BussForm (ctx + 1)) :
    Sat (consEnv a ρ) (φ.subst (substZeroInPlace (halfTerm (.var 0)))) ↔
      Sat (consEnv (a / 2) ρ) φ := by
  rw [sat_subst, consEnv_substZeroInPlace_eq]
  rfl

/-- Satisfaction is invariant under weakening by one fresh variable. -/
theorem sat_rename_succ {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) (φ : BussForm ctx) :
    Sat (consEnv y ρ) (φ.rename Fin.succ) ↔ Sat ρ φ := by
  rw [sat_rename]
  rfl

/-- The base instance `φ(0)` of `PIND`. -/
theorem sat_substZero_iff {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm (ctx + 1)) :
    Sat ρ (φ.subst (substOne zeroTerm)) ↔ Sat (consEnv 0 ρ) φ :=
  sat_substOne_iff ρ zeroTerm φ

/-- Satisfaction of the bounding atom `y ≤ t` after weakening, in the extended environment. -/
theorem sat_le_var_rename {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    Sat (consEnv y ρ) (.le (.var 0) (t.rename Fin.succ)) ↔ y ≤ evalTermPure ρ t := by
  change y ≤ evalTerm defaultOracleFamily (consEnv y ρ) (t.rename Fin.succ) ↔ _
  rw [evalTerm_rename]
  rfl

/-- Satisfaction of the sharp bounding atom `y ≤ |t|` after weakening. -/
theorem sat_le_bitLen_var_rename {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    Sat (consEnv y ρ) (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) ↔
      y ≤ bitLen (evalTermPure ρ t) := by
  change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ)) ↔ _
  rw [evalTermPure_bitLenTerm]
  change y ≤ bitLen (evalTerm defaultOracleFamily (consEnv y ρ) (t.rename Fin.succ)) ↔ _
  rw [evalTerm_rename]
  rfl

/-- Every member of a weakened context `Γ.map (·.rename Fin.succ)` is satisfied in an extended
environment whenever `Γ` is satisfied. -/
theorem sat_map_rename_succ {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) {Γ : List (BussForm ctx)}
    (hΓ : ∀ γ ∈ Γ, Sat ρ γ) : ∀ γ ∈ Γ.map (·.rename Fin.succ), Sat (consEnv y ρ) γ := by
  intro γ hγ
  obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hγ
  exact (sat_rename_succ y ρ γ₀).mpr (hΓ γ₀ hγ₀)

/-- Polynomial induction in the standard model: from `P 0` and `P ⌊x/2⌋ → P x` for `x > 0`,
conclude `P x` for every `x`. -/
theorem nat_pind {P : Nat → Prop} (h0 : P 0) (hs : ∀ x, P ((x + 1) / 2) → P (x + 1)) :
    ∀ x, P x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => exact h0
      | succ m => exact hs m (ih _ (by omega))

/-! ## Section 2: The Intuitionistic Calculus Family `IS12Gen` -/

/-- Polynomial-induction schemes available in an `IS12Gen` instance: `none` (no induction, the
pure logic of `BASIC`), `sigma` (Buss's `Σ₁ᵇ`-`PIND`), or `sigmaGG` (`Σ₁ᵇ`-`PIND` together with
`PIND` for Gödel–Gentzen images `φᴺ` of `Σ₁ᵇ` formulas). -/
inductive PindMode
  | none
  | sigma
  | sigmaGG
  deriving DecidableEq

/-- Whether a `PindMode` provides `Σ₁ᵇ`-`PIND`. -/
def PindMode.allowsSigma : PindMode → Bool
  | .none => false
  | .sigma | .sigmaGG => true

/-- Whether a `PindMode` provides `PIND` for Gödel–Gentzen images of `Σ₁ᵇ` formulas. -/
def PindMode.allowsGG : PindMode → Bool
  | .sigmaGG => true
  | .none | .sigma => false

/-- Single-succedent intuitionistic sequent calculus for bounded arithmetic over all
`BussForm` formulas with `BASIC` axioms, equality, all connectives, bounded and sharply bounded
quantifiers, cut, and polynomial induction.

- `feas = true` restricts `→`-introduction to sharply bounded antecedents and `∀y ≤ t`
  elimination to content-free or sharply bounded bodies (the feasibly realizable fragment);
- `cutSig = true` restricts cut formulas to `Σ₁ᵇ` (free-cut-free derivations);
- `pm` selects the available polynomial-induction schemes. -/
inductive IS12Gen (feas cutSig : Bool) (pm : PindMode) :
    ∀ {ctx : Nat}, List (BussForm ctx) → BussForm ctx → Prop
  | ax {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → IS12Gen feas cutSig pm Γ φ
  | basicAx {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → IS12Gen feas cutSig pm Γ φ
  | botL {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} :
      .bot ∈ Γ → IS12Gen feas cutSig pm Γ C
  | topR {ctx : Nat} {Γ : List (BussForm ctx)} :
      IS12Gen feas cutSig pm Γ .top
  | weaken {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)} {C : BussForm ctx} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → IS12Gen feas cutSig pm Γ₁ C → IS12Gen feas cutSig pm Γ₂ C
  | eqRefl {ctx : Nat} {Γ : List (BussForm ctx)} (t : PV1Term false ctx) :
      IS12Gen feas cutSig pm Γ (.eq t t)
  | eqSubst {ctx : Nat} {Γ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IS12Gen feas cutSig pm (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂))
  | negL {ctx : Nat} {Γ : List (BussForm ctx)} {φ C : BussForm ctx} :
      IS12Gen feas cutSig pm Γ φ → IS12Gen feas cutSig pm (.neg φ :: Γ) C
  | negR {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      IS12Gen feas cutSig pm (φ :: Γ) .bot → IS12Gen feas cutSig pm Γ (.neg φ)
  | conjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      IS12Gen feas cutSig pm (φ :: ψ :: Γ) C → IS12Gen feas cutSig pm (.conj φ ψ :: Γ) C
  | conjR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IS12Gen feas cutSig pm Γ φ → IS12Gen feas cutSig pm Γ ψ →
      IS12Gen feas cutSig pm Γ (.conj φ ψ)
  | disjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      IS12Gen feas cutSig pm (φ :: Γ) C → IS12Gen feas cutSig pm (ψ :: Γ) C →
      IS12Gen feas cutSig pm (.disj φ ψ :: Γ) C
  | disjR1 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IS12Gen feas cutSig pm Γ φ → IS12Gen feas cutSig pm Γ (.disj φ ψ)
  | disjR2 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IS12Gen feas cutSig pm Γ ψ → IS12Gen feas cutSig pm Γ (.disj φ ψ)
  | implL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      IS12Gen feas cutSig pm Γ φ → IS12Gen feas cutSig pm (ψ :: Γ) C →
      IS12Gen feas cutSig pm (.impl φ ψ :: Γ) C
  | implR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      (feas = true → IsSigma0b φ = true) →
      IS12Gen feas cutSig pm (φ :: Γ) ψ → IS12Gen feas cutSig pm Γ (.impl φ ψ)
  | cut {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} (A : BussForm ctx) :
      (cutSig = true → IsSigma1b A = true) →
      IS12Gen feas cutSig pm Γ A → IS12Gen feas cutSig pm (A :: Γ) C → IS12Gen feas cutSig pm Γ C
  | exBL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      IS12Gen feas cutSig pm (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) →
      IS12Gen feas cutSig pm (.exB t φ :: Γ) C
  | exBR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      IS12Gen feas cutSig pm Γ (.le u t) → IS12Gen feas cutSig pm Γ (φ.subst (substOne u)) →
      IS12Gen feas cutSig pm Γ (.exB t φ)
  | allBL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx) :
      (feas = true → (IsCF φ || IsSigma0b φ) = true) →
      IS12Gen feas cutSig pm Γ (.le u t) →
      IS12Gen feas cutSig pm (φ.subst (substOne u) :: Γ) C →
      IS12Gen feas cutSig pm (.allB t φ :: Γ) C
  | allBR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IS12Gen feas cutSig pm (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ)) φ →
      IS12Gen feas cutSig pm Γ (.allB t φ)
  | exSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      IS12Gen feas cutSig pm
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) →
      IS12Gen feas cutSig pm (.exSharp t φ :: Γ) C
  | exSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      IS12Gen feas cutSig pm Γ (.le u (bitLenTerm t)) →
      IS12Gen feas cutSig pm Γ (φ.subst (substOne u)) →
      IS12Gen feas cutSig pm Γ (.exSharp t φ)
  | allSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx) :
      IS12Gen feas cutSig pm Γ (.le u (bitLenTerm t)) →
      IS12Gen feas cutSig pm (φ.subst (substOne u) :: Γ) C →
      IS12Gen feas cutSig pm (.allSharp t φ :: Γ) C
  | allSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IS12Gen feas cutSig pm
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) φ →
      IS12Gen feas cutSig pm Γ (.allSharp t φ)
  | pind {ctx : Nat} {Γ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      pm.allowsSigma = true → IsSigma1b φ = true →
      IS12Gen feas cutSig pm Γ (φ.subst (substOne zeroTerm)) →
      IS12Gen feas cutSig pm
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) φ →
      IS12Gen feas cutSig pm Γ (φ.subst (substOne t))
  | pindGG {ctx : Nat} {Γ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      pm.allowsGG = true → IsSigma1b φ = true →
      IS12Gen feas cutSig pm Γ ((gg φ).subst (substOne zeroTerm)) →
      IS12Gen feas cutSig pm
        ((gg φ).subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) (gg φ) →
      IS12Gen feas cutSig pm Γ ((gg φ).subst (substOne t))

/-- Full intuitionistic `IS¹₂`: arbitrary bounded formulas, unrestricted cut, `Σ₁ᵇ`-`PIND`. -/
abbrev IS12Full : ∀ {ctx : Nat}, List (BussForm ctx) → BussForm ctx → Prop :=
  IS12Gen false false .sigma

/-- The feasibly realizable fragment of `IS¹₂`: unrestricted cut and `Σ₁ᵇ`-`PIND`, with
`→`-introduction restricted to sharply bounded antecedents and `∀y ≤ t`-elimination restricted
to content-free or sharply bounded bodies. -/
abbrev IS12Feas : ∀ {ctx : Nat}, List (BussForm ctx) → BussForm ctx → Prop :=
  IS12Gen true false .sigma

/-- Free-cut-free `IS¹₂`: all cut formulas are `Σ₁ᵇ`. -/
abbrev IS12FreeCutFree : ∀ {ctx : Nat}, List (BussForm ctx) → BussForm ctx → Prop :=
  IS12Gen false true .sigma

/-- `IS¹₂` extended by `PIND` for Gödel–Gentzen images of `Σ₁ᵇ` formulas: the target theory of
the negative translation of classical `S¹₂`. -/
abbrev IS12NN : ∀ {ctx : Nat}, List (BussForm ctx) → BussForm ctx → Prop :=
  IS12Gen false false .sigmaGG

/-! ## Section 3: The Classical Calculus `S12Full` -/

/-- Multi-succedent classical sequent calculus `LK` for bounded arithmetic over all `BussForm`
formulas, with `BASIC` axioms, equality, unrestricted cut, and (when `ind = true`)
`Σ₁ᵇ`-`PIND` with arbitrary side formulas. -/
inductive S12Full (ind : Bool) : ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | ax {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → S12Full ind Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → φ ∈ Δ → S12Full ind Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .bot ∈ Γ → S12Full ind Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .top ∈ Δ → S12Full ind Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) → S12Full ind Γ₁ Δ₁ → S12Full ind Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (BussForm ctx)} (t : PV1Term false ctx) :
      .eq t t ∈ Δ → S12Full ind Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      S12Full ind (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      S12Full ind Γ (φ :: Δ) → S12Full ind (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      S12Full ind (φ :: Γ) Δ → S12Full ind Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Full ind (φ :: ψ :: Γ) Δ → S12Full ind (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Full ind Γ (φ :: Δ) → S12Full ind Γ (ψ :: Δ) → S12Full ind Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Full ind (φ :: Γ) Δ → S12Full ind (ψ :: Γ) Δ → S12Full ind (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Full ind Γ (φ :: ψ :: Δ) → S12Full ind Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Full ind Γ (φ :: Δ) → S12Full ind (ψ :: Γ) Δ → S12Full ind (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Full ind (φ :: Γ) (ψ :: Δ) → S12Full ind Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      S12Full ind Γ (A :: Δ) → S12Full ind (A :: Γ) Δ → S12Full ind Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S12Full ind (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S12Full ind (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      S12Full ind Γ (.le u t :: Δ) → S12Full ind Γ (φ.subst (substOne u) :: Δ) →
      S12Full ind Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      S12Full ind Γ (.le u t :: Δ) → S12Full ind (φ.subst (substOne u) :: Γ) Δ →
      S12Full ind (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S12Full ind (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12Full ind Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S12Full ind (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S12Full ind (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      S12Full ind Γ (.le u (bitLenTerm t) :: Δ) → S12Full ind Γ (φ.subst (substOne u) :: Δ) →
      S12Full ind Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      S12Full ind Γ (.le u (bitLenTerm t) :: Δ) → S12Full ind (φ.subst (substOne u) :: Γ) Δ →
      S12Full ind (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S12Full ind (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12Full ind Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      ind = true → IsSigma1b φ = true →
      S12Full ind Γ (φ.subst (substOne zeroTerm) :: Δ) →
      S12Full ind (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12Full ind Γ (φ.subst (substOne t) :: Δ)

/-! ## Section 4: Standard-Model Soundness -/

/-- Every `BASIC` axiom is true in the standard model. -/
theorem sat_bussBasicAx {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h : BussBasicAx ctx φ) : Sat ρ φ :=
  (evalSigma0b_iff_sat ρ (bussBasicAx_isSigma0b h)).mp (bussBasicAx_sound ρ h)

/-- **Standard-model soundness of every `IS12Gen` instance (`is12_sound`).** If
`IS12Gen feas cutSig pm Γ C`, then `C` holds under every assignment satisfying `Γ`. -/
theorem is12_sound {feas cutSig : Bool} {pm : PindMode} {ctx : Nat}
    {Γ : List (BussForm ctx)} {C : BussForm ctx} (π : IS12Gen feas cutSig pm Γ C) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → Sat ρ C := by
  induction π with
  | ax h => intro ρ hΓ; exact hΓ _ h
  | basicAx h => intro ρ _; exact sat_bussBasicAx ρ h
  | botL h => intro ρ hΓ; exact (hΓ _ h).elim
  | topR => intro _ _; trivial
  | weaken hsub _ ih => intro ρ hΓ; exact ih ρ fun γ hγ => hΓ γ (hsub γ hγ)
  | eqRefl t => intro _ _; rfl
  | eqSubst t₁ t₂ φ =>
      intro ρ hΓ
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := hΓ _ List.mem_cons_self
      have h1 := (sat_substOne_iff ρ t₁ φ).mp (hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [heq] at h1
      exact (sat_substOne_iff ρ t₂ φ).mpr h1
  | negL _ ih =>
      intro ρ hΓ
      exact ((hΓ _ List.mem_cons_self) (ih ρ fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))).elim
  | negR _ ih =>
      intro ρ hΓ hφ
      exact ih ρ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact hφ
        · exact hΓ γ h
  | conjL _ ih =>
      intro ρ hΓ
      have hc := hΓ _ List.mem_cons_self
      exact ih ρ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact hc.1
        rcases List.mem_cons.mp h with rfl | h'
        · exact hc.2
        · exact hΓ γ (List.mem_cons_of_mem _ h')
  | conjR _ _ ih1 ih2 => intro ρ hΓ; exact ⟨ih1 ρ hΓ, ih2 ρ hΓ⟩
  | disjL _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases hΓ _ List.mem_cons_self with h | h
      · exact ih1 ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact h
          · exact hΓ γ (List.mem_cons_of_mem _ h')
      · exact ih2 ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact h
          · exact hΓ γ (List.mem_cons_of_mem _ h')
  | disjR1 _ ih => intro ρ hΓ; exact Or.inl (ih ρ hΓ)
  | disjR2 _ ih => intro ρ hΓ; exact Or.inr (ih ρ hΓ)
  | implL _ _ ih1 ih2 =>
      intro ρ hΓ
      have hΓ' : ∀ γ ∈ _, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hψ := (hΓ _ List.mem_cons_self) (ih1 ρ hΓ')
      exact ih2 ρ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact hψ
        · exact hΓ' γ h
  | implR _ _ ih =>
      intro ρ hΓ hφ
      exact ih ρ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact hφ
        · exact hΓ γ h
  | cut A _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hA := ih1 ρ hΓ
      exact ih2 ρ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact hA
        · exact hΓ γ h
  | @exBL ctx Γ t φ C _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hφ⟩ := hΓ _ List.mem_cons_self
      have hΓ' : ∀ γ ∈ Γ, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have := ih (consEnv y ρ) fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact (sat_le_var_rename y ρ t).mpr hy
        rcases List.mem_cons.mp h with rfl | h'
        · exact hφ
        · exact sat_map_rename_succ y ρ hΓ' γ h'
      exact (sat_rename_succ y ρ C).mp this
  | @exBR ctx Γ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ
      exact ⟨evalTermPure ρ u, ih1 ρ hΓ, (sat_substOne_iff ρ u φ).mp (ih2 ρ hΓ)⟩
  | @allBL ctx Γ t φ C u _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hΓ' : ∀ γ ∈ Γ, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hφu : Sat ρ (φ.subst (substOne u)) :=
        (sat_substOne_iff ρ u φ).mpr (hΓ _ List.mem_cons_self _ (ih1 ρ hΓ'))
      exact ih2 ρ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact hφu
        · exact hΓ' γ h
  | @allBR ctx Γ t φ _ ih =>
      intro ρ hΓ y hy
      exact ih (consEnv y ρ) fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact (sat_le_var_rename y ρ t).mpr hy
        · exact sat_map_rename_succ y ρ hΓ γ h
  | @exSharpL ctx Γ t φ C _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hφ⟩ := hΓ _ List.mem_cons_self
      have hΓ' : ∀ γ ∈ Γ, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have := ih (consEnv y ρ) fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact (sat_le_bitLen_var_rename y ρ t).mpr hy
        rcases List.mem_cons.mp h with rfl | h'
        · exact hφ
        · exact sat_map_rename_succ y ρ hΓ' γ h'
      exact (sat_rename_succ y ρ C).mp this
  | @exSharpR ctx Γ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ
      refine ⟨evalTermPure ρ u, ?_, (sat_substOne_iff ρ u φ).mp (ih2 ρ hΓ)⟩
      have h := ih1 ρ hΓ
      change evalTermPure ρ u ≤ evalTermPure ρ (bitLenTerm t) at h
      rwa [evalTermPure_bitLenTerm] at h
  | @allSharpL ctx Γ t φ C u _ _ ih1 ih2 =>
      intro ρ hΓ
      have hΓ' : ∀ γ ∈ Γ, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hle := ih1 ρ hΓ'
      change evalTermPure ρ u ≤ evalTermPure ρ (bitLenTerm t) at hle
      rw [evalTermPure_bitLenTerm] at hle
      have hφu : Sat ρ (φ.subst (substOne u)) :=
        (sat_substOne_iff ρ u φ).mpr (hΓ _ List.mem_cons_self _ hle)
      exact ih2 ρ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact hφu
        · exact hΓ' γ h
  | @allSharpR ctx Γ t φ _ ih =>
      intro ρ hΓ y hy
      exact ih (consEnv y ρ) fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact (sat_le_bitLen_var_rename y ρ t).mpr hy
        · exact sat_map_rename_succ y ρ hΓ γ h
  | @pind ctx Γ φ t _ _ _ _ ih0 ih1 =>
      intro ρ hΓ
      rw [sat_substOne_iff]
      refine nat_pind (P := fun x => Sat (consEnv x ρ) φ)
        ((sat_substZero_iff ρ φ).mp (ih0 ρ hΓ)) (fun m hm => ?_) _
      exact ih1 (consEnv (m + 1) ρ) fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact (sat_substHalf_iff ρ (m + 1) φ).mpr hm
        · exact sat_map_rename_succ (m + 1) ρ hΓ γ h
  | @pindGG ctx Γ φ t _ _ _ _ ih0 ih1 =>
      intro ρ hΓ
      rw [sat_substOne_iff]
      refine nat_pind (P := fun x => Sat (consEnv x ρ) (gg φ))
        ((sat_substZero_iff ρ (gg φ)).mp (ih0 ρ hΓ)) (fun m hm => ?_) _
      exact ih1 (consEnv (m + 1) ρ) fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact (sat_substHalf_iff ρ (m + 1) (gg φ)).mpr hm
        · exact sat_map_rename_succ (m + 1) ρ hΓ γ h

/-- Consistency of every `IS12Gen` instance: `⊥` is not derivable from the empty context. -/
theorem is12_consistent {feas cutSig : Bool} {pm : PindMode} :
    ¬ IS12Gen feas cutSig pm ([] : List (BussForm 0)) .bot :=
  fun π => is12_sound π (fun i => i.elim0) (fun _ h => nomatch h)

/-- Shift a classical witness out of a weakened succedent `Δ.map (·.rename Fin.succ)`. -/
private theorem exists_of_map_rename_succ {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    {Δ : List (BussForm ctx)} (h : ∃ δ ∈ Δ.map (·.rename Fin.succ), Sat (consEnv y ρ) δ) :
    ∃ δ ∈ Δ, Sat ρ δ := by
  obtain ⟨δ, hδ, hs⟩ := h
  obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
  exact ⟨δ₀, hδ₀, (sat_rename_succ y ρ δ₀).mp hs⟩

/-- **Standard-model soundness of classical `S12Full` (`s12_full_sound`).** If
`S12Full ind Γ Δ`, then every assignment satisfying all of `Γ` satisfies some member of `Δ`. -/
theorem s12_full_sound {ind : Bool} {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : S12Full ind Γ Δ) : ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ := by
  induction π with
  | ax h1 h2 => intro ρ hΓ; exact ⟨_, h2, hΓ _ h1⟩
  | basicAx h hm => intro ρ _; exact ⟨_, hm, sat_bussBasicAx ρ h⟩
  | botL h => intro ρ hΓ; exact (hΓ _ h).elim
  | topR h => intro _ _; exact ⟨_, h, trivial⟩
  | weaken hΓs hΔs _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hs⟩ := ih ρ fun γ hγ => hΓ γ (hΓs γ hγ)
      exact ⟨δ, hΔs δ hδ, hs⟩
  | eqRefl t h => intro _ _; exact ⟨_, h, rfl⟩
  | eqSubst t₁ t₂ φ =>
      intro ρ hΓ
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := hΓ _ List.mem_cons_self
      have h1 := (sat_substOne_iff ρ t₁ φ).mp (hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [heq] at h1
      exact ⟨_, List.mem_cons_self, (sat_substOne_iff ρ t₂ φ).mpr h1⟩
  | negL _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hs⟩ := ih ρ fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      rcases List.mem_cons.mp hδ with rfl | h
      · exact ((hΓ _ List.mem_cons_self) hs).elim
      · exact ⟨δ, h, hs⟩
  | @negR ctx Γ Δ φ _ ih =>
      intro ρ hΓ
      by_cases hφ : Sat ρ φ
      · obtain ⟨δ, hδ, hs⟩ := ih ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h
          · exact hφ
          · exact hΓ γ h
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
      · exact ⟨_, List.mem_cons_self, hφ⟩
  | conjL _ ih =>
      intro ρ hΓ
      have hc := hΓ _ List.mem_cons_self
      exact ih ρ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact hc.1
        rcases List.mem_cons.mp h with rfl | h'
        · exact hc.2
        · exact hΓ γ (List.mem_cons_of_mem _ h')
  | conjR _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | h1
      · rcases List.mem_cons.mp hδ₂ with rfl | h2
        · exact ⟨_, List.mem_cons_self, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ h2, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ h1, hs₁⟩
  | disjL _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases hΓ _ List.mem_cons_self with h | h
      · exact ih1 ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact h
          · exact hΓ γ (List.mem_cons_of_mem _ h')
      · exact ih2 ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact h
          · exact hΓ γ (List.mem_cons_of_mem _ h')
  | disjR _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hs⟩ := ih ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | h
      · exact ⟨_, List.mem_cons_self, Or.inl hs⟩
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨_, List.mem_cons_self, Or.inr hs⟩
      · exact ⟨δ, List.mem_cons_of_mem _ h', hs⟩
  | implL _ _ ih1 ih2 =>
      intro ρ hΓ
      have hΓ' : ∀ γ ∈ _, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨δ, hδ, hs⟩ := ih1 ρ hΓ'
      rcases List.mem_cons.mp hδ with rfl | h
      · have hψ := (hΓ _ List.mem_cons_self) hs
        exact ih2 ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact hψ
          · exact hΓ' γ h'
      · exact ⟨δ, h, hs⟩
  | @implR ctx Γ Δ φ ψ _ ih =>
      intro ρ hΓ
      by_cases hφ : Sat ρ φ
      · obtain ⟨δ, hδ, hs⟩ := ih ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h
          · exact hφ
          · exact hΓ γ h
        rcases List.mem_cons.mp hδ with rfl | h
        · exact ⟨_, List.mem_cons_self, fun _ => hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ h, hs⟩
      · exact ⟨_, List.mem_cons_self, fun h => (hφ h).elim⟩
  | cut A _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hs⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | h
      · exact ih2 ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact hs
          · exact hΓ γ h'
      · exact ⟨δ, h, hs⟩
  | @exBL ctx Γ Δ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hφ⟩ := hΓ _ List.mem_cons_self
      have hΓ' : ∀ γ ∈ Γ, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact exists_of_map_rename_succ y ρ (ih (consEnv y ρ) fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact (sat_le_var_rename y ρ t).mpr hy
        rcases List.mem_cons.mp h with rfl | h'
        · exact hφ
        · exact sat_map_rename_succ y ρ hΓ' γ h')
  | @exBR ctx Γ Δ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | h1
      · rcases List.mem_cons.mp hδ₂ with rfl | h2
        · exact ⟨_, List.mem_cons_self, _, hs₁, (sat_substOne_iff ρ u φ).mp hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ h2, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ h1, hs₁⟩
  | @allBL ctx Γ Δ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ
      have hΓ' : ∀ γ ∈ Γ, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨δ, hδ, hs⟩ := ih1 ρ hΓ'
      rcases List.mem_cons.mp hδ with rfl | h
      · have hφu : Sat ρ (φ.subst (substOne u)) :=
          (sat_substOne_iff ρ u φ).mpr (hΓ _ List.mem_cons_self _ hs)
        exact ih2 ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact hφu
          · exact hΓ' γ h'
      · exact ⟨δ, h, hs⟩
  | @allBR ctx Γ Δ t φ _ ih =>
      intro ρ hΓ
      by_cases hΔ : ∃ δ ∈ Δ, Sat ρ δ
      · obtain ⟨δ, hδ, hs⟩ := hΔ
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
      · refine ⟨_, List.mem_cons_self, fun y hy => ?_⟩
        obtain ⟨δ, hδ, hs⟩ := ih (consEnv y ρ) fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h
          · exact (sat_le_var_rename y ρ t).mpr hy
          · exact sat_map_rename_succ y ρ hΓ γ h
        rcases List.mem_cons.mp hδ with rfl | h
        · exact hs
        · exact (hΔ (exists_of_map_rename_succ y ρ ⟨δ, h, hs⟩)).elim
  | @exSharpL ctx Γ Δ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hφ⟩ := hΓ _ List.mem_cons_self
      have hΓ' : ∀ γ ∈ Γ, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact exists_of_map_rename_succ y ρ (ih (consEnv y ρ) fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact (sat_le_bitLen_var_rename y ρ t).mpr hy
        rcases List.mem_cons.mp h with rfl | h'
        · exact hφ
        · exact sat_map_rename_succ y ρ hΓ' γ h')
  | @exSharpR ctx Γ Δ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | h1
      · rcases List.mem_cons.mp hδ₂ with rfl | h2
        · change evalTermPure ρ u ≤ evalTermPure ρ (bitLenTerm t) at hs₁
          rw [evalTermPure_bitLenTerm] at hs₁
          exact ⟨_, List.mem_cons_self, _, hs₁, (sat_substOne_iff ρ u φ).mp hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ h2, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ h1, hs₁⟩
  | @allSharpL ctx Γ Δ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ
      have hΓ' : ∀ γ ∈ Γ, Sat ρ γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨δ, hδ, hs⟩ := ih1 ρ hΓ'
      rcases List.mem_cons.mp hδ with rfl | h
      · change evalTermPure ρ u ≤ evalTermPure ρ (bitLenTerm t) at hs
        rw [evalTermPure_bitLenTerm] at hs
        have hφu : Sat ρ (φ.subst (substOne u)) :=
          (sat_substOne_iff ρ u φ).mpr (hΓ _ List.mem_cons_self _ hs)
        exact ih2 ρ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h'
          · exact hφu
          · exact hΓ' γ h'
      · exact ⟨δ, h, hs⟩
  | @allSharpR ctx Γ Δ t φ _ ih =>
      intro ρ hΓ
      by_cases hΔ : ∃ δ ∈ Δ, Sat ρ δ
      · obtain ⟨δ, hδ, hs⟩ := hΔ
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
      · refine ⟨_, List.mem_cons_self, fun y hy => ?_⟩
        obtain ⟨δ, hδ, hs⟩ := ih (consEnv y ρ) fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h
          · exact (sat_le_bitLen_var_rename y ρ t).mpr hy
          · exact sat_map_rename_succ y ρ hΓ γ h
        rcases List.mem_cons.mp hδ with rfl | h
        · exact hs
        · exact (hΔ (exists_of_map_rename_succ y ρ ⟨δ, h, hs⟩)).elim
  | @pind ctx Γ Δ φ t _ _ _ _ ih0 ih1 =>
      intro ρ hΓ
      by_cases hΔ : ∃ δ ∈ Δ, Sat ρ δ
      · obtain ⟨δ, hδ, hs⟩ := hΔ
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
      · refine ⟨_, List.mem_cons_self, ?_⟩
        rw [sat_substOne_iff]
        refine nat_pind (P := fun x => Sat (consEnv x ρ) φ) ?_ (fun m hm => ?_) _
        · obtain ⟨δ, hδ, hs⟩ := ih0 ρ hΓ
          rcases List.mem_cons.mp hδ with rfl | h
          · exact (sat_substZero_iff ρ φ).mp hs
          · exact (hΔ ⟨δ, h, hs⟩).elim
        · obtain ⟨δ, hδ, hs⟩ := ih1 (consEnv (m + 1) ρ) fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h
            · exact (sat_substHalf_iff ρ (m + 1) φ).mpr hm
            · exact sat_map_rename_succ (m + 1) ρ hΓ γ h
          rcases List.mem_cons.mp hδ with rfl | h
          · exact hs
          · exact (hΔ (exists_of_map_rename_succ (m + 1) ρ ⟨δ, h, hs⟩)).elim

/-! ## Section 5: Monotonicity, Embeddings, and Normal Forms -/

/-- **Monotonicity of `IS12Gen` in its switches.** Dropping the feasibility or free-cut
restriction, or adding induction schemes, preserves derivability. -/
theorem IS12Gen.mono {f c f' c' : Bool} {pm pm' : PindMode}
    (hf : f' = true → f = true) (hc : c' = true → c = true)
    (hs : pm.allowsSigma = true → pm'.allowsSigma = true)
    (hg : pm.allowsGG = true → pm'.allowsGG = true) {ctx : Nat}
    {Γ : List (BussForm ctx)} {C : BussForm ctx} (π : IS12Gen f c pm Γ C) :
    IS12Gen f' c' pm' Γ C := by
  induction π with
  | ax h => exact .ax h
  | basicAx h => exact .basicAx h
  | botL h => exact .botL h
  | topR => exact .topR
  | weaken h _ ih => exact .weaken h ih
  | eqRefl t => exact .eqRefl t
  | eqSubst t₁ t₂ φ => exact .eqSubst t₁ t₂ φ
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR1 _ ih => exact .disjR1 ih
  | disjR2 _ ih => exact .disjR2 ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR h _ ih => exact .implR (fun h' => h (hf h')) ih
  | cut A h _ _ ih1 ih2 => exact .cut A (fun h' => h (hc h')) ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | allBL u h _ _ ih1 ih2 => exact .allBL u (fun h' => h (hf h')) ih1 ih2
  | allBR _ ih => exact .allBR ih
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ ih => exact .allSharpR ih
  | pind φ t h1 h2 _ _ ih1 ih2 => exact .pind φ t (hs h1) h2 ih1 ih2
  | pindGG φ t h1 h2 _ _ ih1 ih2 => exact .pindGG φ t (hg h1) h2 ih1 ih2

/-- The feasible fragment is contained in full `IS¹₂`. -/
theorem is12_feas_to_full {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12Feas Γ C) : IS12Full Γ C :=
  IS12Gen.mono (fun h => Bool.noConfusion h) (fun h => h) id id π

/-- Free-cut-free derivations are full `IS¹₂` derivations. -/
theorem is12_freeCutFree_to_full {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12FreeCutFree Γ C) : IS12Full Γ C :=
  IS12Gen.mono (fun h => h) (fun h => Bool.noConfusion h) id id π

/-- Full `IS¹₂` is contained in `IS12NN` (which only adds induction for negative formulas). -/
theorem is12_full_to_nn {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12Full Γ C) : IS12NN Γ C :=
  IS12Gen.mono (fun h => h) (fun h => h) (fun _ => rfl) (fun h => Bool.noConfusion h) π

/-- **Buss normal forms are feasible free-cut-free derivations (`is12_normal_form_embeds`).**
Every `IS12Proof Γ C` from `PNP.BussS12WitnessingCore` is an `IS12Gen true true .sigma`
derivation. -/
theorem is12_normal_form_embeds {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12Proof Γ C) : IS12Gen true true .sigma Γ C := by
  induction π with
  | ax h1 _ => exact .ax h1
  | basicAx h => exact .basicAx h
  | botL h => exact .botL h
  | topR => exact .topR
  | weaken hΓ _ _ ih => exact .weaken hΓ ih
  | eqRefl t => exact .eqRefl t
  | eqSubst t₁ t₂ φ _ => exact .eqSubst t₁ t₂ φ
  | negL _ _ _ ih => exact .negL ih
  | negR _ _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR1 _ _ ih => exact .disjR1 ih
  | disjR2 _ _ ih => exact .disjR2 ih
  | implL _ _ _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR h0 _ ih => exact .implR (fun _ => h0) ih
  | cut A hA _ _ _ ih1 ih2 => exact .cut A (fun _ => hA) ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ _ ih => exact .allSharpR ih
  | pind φ t hφ _ _ ih1 ih2 => exact .pind φ t rfl hφ ih1 ih2

/-- **Classical normal forms embed into `S12Full` (`s12_normal_form_embeds`).** Every
`S12Proof Γ Δ` from `PNP.BussS12WitnessingCore` is an `S12Full true` derivation. -/
theorem s12_normal_form_embeds {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : S12Proof Γ Δ) : S12Full true Γ Δ := by
  induction π with
  | ax h1 h2 _ => exact .ax h1 h2
  | basicAx h hm => exact .basicAx h hm
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken hΓ hΔ _ _ ih => exact .weaken hΓ hΔ ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ _ => exact .eqSubst t₁ t₂ φ
  | negL _ _ ih => exact .negL ih
  | negR _ _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ _ ih => exact .implR ih
  | cut A _ _ _ ih1 ih2 => exact .cut A ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ _ _ ih => exact .allSharpR ih
  | pind φ t hφ _ _ _ ih1 ih2 => exact .pind φ t rfl hφ ih1 ih2

/-- Weaken a single-succedent classical sequent `Γ ⇒ φ` to `Γ ⇒ φ, Δ`. -/
theorem S12Full.extend {ind : Bool} {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx}
    (π : S12Full ind Γ [φ]) : S12Full ind Γ (φ :: Δ) :=
  .weaken (fun _ h => h) (fun δ hδ => by
    obtain rfl := List.mem_singleton.mp hδ
    exact List.mem_cons_self) π

/-- **Intuitionistic-to-classical embedding (`is12_embeds_in_s12`).** Every `IS12Gen` derivation
without Gödel–Gentzen induction is a classical `S12Full` derivation with the same induction. -/
theorem is12_embeds_in_s12 {f c : Bool} {pm : PindMode} {ctx : Nat}
    {Γ : List (BussForm ctx)} {C : BussForm ctx} (π : IS12Gen f c pm Γ C) :
    pm.allowsGG = false → S12Full pm.allowsSigma Γ [C] := by
  induction π with
  | ax h => intro _; exact .ax h List.mem_cons_self
  | basicAx h => intro _; exact .basicAx h List.mem_cons_self
  | botL h => intro _; exact .botL h
  | topR => intro _; exact .topR List.mem_cons_self
  | weaken hs _ ih => intro hg; exact .weaken hs (fun _ h => h) (ih hg)
  | eqRefl t => intro _; exact .eqRefl t List.mem_cons_self
  | eqSubst t₁ t₂ φ => intro _; exact .eqSubst t₁ t₂ φ
  | negL _ ih => intro hg; exact .negL (ih hg).extend
  | negR _ ih => intro hg; exact .negR (.cut .bot (ih hg) (.botL List.mem_cons_self))
  | conjL _ ih => intro hg; exact .conjL (ih hg)
  | conjR _ _ ih1 ih2 => intro hg; exact .conjR (ih1 hg) (ih2 hg)
  | disjL _ _ ih1 ih2 => intro hg; exact .disjL (ih1 hg) (ih2 hg)
  | disjR1 _ ih => intro hg; exact .disjR (ih hg).extend
  | disjR2 _ ih =>
      intro hg
      exact .disjR (.weaken (fun _ h => h) (fun δ hδ => by
        obtain rfl := List.mem_singleton.mp hδ
        exact List.mem_cons_of_mem _ List.mem_cons_self) (ih hg))
  | implL _ _ ih1 ih2 => intro hg; exact .implL (ih1 hg).extend (ih2 hg)
  | implR _ _ ih => intro hg; exact .implR (ih hg)
  | cut A _ _ _ ih1 ih2 => intro hg; exact .cut A (ih1 hg).extend (ih2 hg)
  | exBL _ ih => intro hg; exact .exBL (by simpa only [List.map_cons, List.map_nil] using ih hg)
  | exBR u _ _ ih1 ih2 => intro hg; exact .exBR u (ih1 hg) (ih2 hg)
  | allBL u _ _ _ ih1 ih2 => intro hg; exact .allBL u (ih1 hg).extend (ih2 hg)
  | allBR _ ih => intro hg; exact .allBR (by simpa only [List.map_nil] using ih hg)
  | exSharpL _ ih =>
      intro hg; exact .exSharpL (by simpa only [List.map_cons, List.map_nil] using ih hg)
  | exSharpR u _ _ ih1 ih2 => intro hg; exact .exSharpR u (ih1 hg) (ih2 hg)
  | allSharpL u _ _ ih1 ih2 => intro hg; exact .allSharpL u (ih1 hg).extend (ih2 hg)
  | allSharpR _ ih => intro hg; exact .allSharpR (by simpa only [List.map_nil] using ih hg)
  | pind φ t hs hφ _ _ ih0 ih1 =>
      intro hg; exact .pind φ t hs hφ (ih0 hg) (by simpa only [List.map_nil] using ih1 hg)
  | pindGG φ t hgg _ _ _ _ _ => intro hg; rw [hg] at hgg; exact Bool.noConfusion hgg

/-- A `Σ₁ᵇ` context extended by a `Σ₁ᵇ` formula is `Σ₁ᵇ`. -/
theorem allSigma1b_cons {ctx : Nat} {φ : BussForm ctx} {Γ : List (BussForm ctx)}
    (h : IsSigma1b φ = true) (hΓ : AllSigma1b Γ) : AllSigma1b (φ :: Γ) := fun γ hγ => by
  rcases List.mem_cons.mp hγ with rfl | h'
  · exact h
  · exact hΓ γ h'

/-- The tail of a `Σ₁ᵇ` context is `Σ₁ᵇ`. -/
theorem allSigma1b_tail {ctx : Nat} {φ : BussForm ctx} {Γ : List (BussForm ctx)}
    (hΓ : AllSigma1b (φ :: Γ)) : AllSigma1b Γ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)

/-- Weakening a `Σ₁ᵇ` context by a fresh variable keeps it `Σ₁ᵇ`. -/
theorem allSigma1b_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    {Γ : List (BussForm ctx₁)} (hΓ : AllSigma1b Γ) : AllSigma1b (Γ.map (·.rename r)) :=
  fun γ hγ => by
    obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hγ
    rw [isSigma1b_rename]
    exact hΓ γ₀ hγ₀

/-- **Free-cut-free normal-form theorem (`is12_free_cut_free_normal_form`).** Every free-cut-free
derivation (all cut formulas `Σ₁ᵇ`, no Gödel–Gentzen induction) of a sequent whose antecedent and
succedent are `Σ₁ᵇ` is already a Buss normal-form derivation `IS12Proof`. The proof is the
subformula property: every premise of every rule stays inside `Σ₁ᵇ`, while the bounded-universal
rules can never occur because `∀y ≤ t` formulas are not `Σ₁ᵇ`. -/
theorem is12_free_cut_free_normal_form {f : Bool} {pm : PindMode} {ctx : Nat}
    {Γ : List (BussForm ctx)} {C : BussForm ctx} (π : IS12Gen f true pm Γ C) :
    pm.allowsGG = false → AllSigma1b Γ → IsSigma1b C = true → IS12Proof Γ C := by
  induction π with
  | ax h => intro _ _ hC; exact .ax h hC
  | basicAx h => intro _ _ _; exact .basicAx h
  | botL h => intro _ _ _; exact .botL h
  | topR => intro _ _ _; exact .topR
  | weaken hs _ ih =>
      intro hg hΓ hC; exact .weaken hs hC (ih hg (fun γ hγ => hΓ γ (hs γ hγ)) hC)
  | eqRefl t => intro _ _ _; exact .eqRefl t
  | eqSubst t₁ t₂ φ =>
      intro _ hΓ _
      have h := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [isSigma1b_subst] at h
      exact .eqSubst t₁ t₂ φ h
  | @negL ctx Γ φ C _ ih =>
      intro hg hΓ hC
      have h0 : IsSigma0b φ = true := hΓ _ List.mem_cons_self
      exact .negL h0 hC (ih hg (allSigma1b_tail hΓ) (isSigma1b_of_isSigma0b h0))
  | @negR ctx Γ φ _ ih =>
      intro hg hΓ hC
      have h0 : IsSigma0b φ = true := hC
      exact .negR h0 (ih hg (allSigma1b_cons (isSigma1b_of_isSigma0b h0) hΓ) rfl)
  | @conjL ctx Γ φ ψ C _ ih =>
      intro hg hΓ hC
      have h := Bool.and_eq_true_iff.mp (hΓ _ List.mem_cons_self)
      exact .conjL (ih hg (allSigma1b_cons h.1 (allSigma1b_cons h.2 (allSigma1b_tail hΓ))) hC)
  | conjR _ _ ih1 ih2 =>
      intro hg hΓ hC
      have h := Bool.and_eq_true_iff.mp hC
      exact .conjR (ih1 hg hΓ h.1) (ih2 hg hΓ h.2)
  | @disjL ctx Γ φ ψ C _ _ ih1 ih2 =>
      intro hg hΓ hC
      have h := Bool.and_eq_true_iff.mp (hΓ _ List.mem_cons_self)
      exact .disjL h.1 h.2 (ih1 hg (allSigma1b_cons h.1 (allSigma1b_tail hΓ)) hC)
        (ih2 hg (allSigma1b_cons h.2 (allSigma1b_tail hΓ)) hC)
  | disjR1 _ ih =>
      intro hg hΓ hC
      have h := Bool.and_eq_true_iff.mp hC
      exact .disjR1 h.1 (ih hg hΓ h.1)
  | disjR2 _ ih =>
      intro hg hΓ hC
      have h := Bool.and_eq_true_iff.mp hC
      exact .disjR2 h.2 (ih hg hΓ h.2)
  | @implL ctx Γ φ ψ C _ _ ih1 ih2 =>
      intro hg hΓ hC
      have h := Bool.and_eq_true_iff.mp (hΓ _ List.mem_cons_self)
      exact .implL h.1 hC (ih1 hg (allSigma1b_tail hΓ) (isSigma1b_of_isSigma0b h.1))
        (ih2 hg (allSigma1b_cons h.2 (allSigma1b_tail hΓ)) hC)
  | @implR ctx Γ φ ψ _ _ ih =>
      intro hg hΓ hC
      have h := Bool.and_eq_true_iff.mp hC
      exact .implR h.1 (ih hg (allSigma1b_cons (isSigma1b_of_isSigma0b h.1) hΓ) h.2)
  | cut A hA _ _ ih1 ih2 =>
      intro hg hΓ hC
      have hA' := hA rfl
      exact .cut A hA' hC (ih1 hg hΓ hA') (ih2 hg (allSigma1b_cons hA' hΓ) hC)
  | @exBL ctx Γ t φ C _ ih =>
      intro hg hΓ hC
      have hφ : IsSigma1b φ = true := hΓ _ List.mem_cons_self
      refine .exBL (ih hg (allSigma1b_cons rfl (allSigma1b_cons hφ
        (allSigma1b_map_rename _ (allSigma1b_tail hΓ)))) ?_)
      rw [isSigma1b_rename]; exact hC
  | @exBR ctx Γ t φ u _ _ ih1 ih2 =>
      intro hg hΓ hC
      have hφ : IsSigma1b φ = true := hC
      exact .exBR u (ih1 hg hΓ rfl) (ih2 hg hΓ (by rw [isSigma1b_subst]; exact hφ))
  | allBL u _ _ _ _ _ =>
      intro _ hΓ _; exact Bool.noConfusion (hΓ _ List.mem_cons_self)
  | allBR _ _ => intro _ _ hC; exact Bool.noConfusion hC
  | @exSharpL ctx Γ t φ C _ ih =>
      intro hg hΓ hC
      have hφ : IsSigma1b φ = true := hΓ _ List.mem_cons_self
      refine .exSharpL (ih hg (allSigma1b_cons rfl (allSigma1b_cons hφ
        (allSigma1b_map_rename _ (allSigma1b_tail hΓ)))) ?_)
      rw [isSigma1b_rename]; exact hC
  | @exSharpR ctx Γ t φ u _ _ ih1 ih2 =>
      intro hg hΓ hC
      have hφ : IsSigma1b φ = true := hC
      exact .exSharpR u (ih1 hg hΓ rfl) (ih2 hg hΓ (by rw [isSigma1b_subst]; exact hφ))
  | @allSharpL ctx Γ t φ C u _ _ ih1 ih2 =>
      intro hg hΓ hC
      have hφ : IsSigma1b φ = true := hΓ _ List.mem_cons_self
      exact .allSharpL u hC (ih1 hg (allSigma1b_tail hΓ) rfl)
        (ih2 hg (allSigma1b_cons (by rw [isSigma1b_subst]; exact hφ) (allSigma1b_tail hΓ)) hC)
  | @allSharpR ctx Γ t φ _ ih =>
      intro hg hΓ hC
      have hφ : IsSigma1b φ = true := hC
      exact .allSharpR hφ (ih hg (allSigma1b_cons rfl (allSigma1b_map_rename _ hΓ)) hφ)
  | pind φ t _ hφ _ _ ih0 ih1 =>
      intro hg hΓ _
      exact .pind φ t hφ (ih0 hg hΓ (by rw [isSigma1b_subst]; exact hφ))
        (ih1 hg (allSigma1b_cons (by rw [isSigma1b_subst]; exact hφ)
          (allSigma1b_map_rename _ hΓ)) hφ)
  | pindGG φ t hgg _ _ _ _ _ => intro hg; rw [hg] at hgg; exact Bool.noConfusion hgg

/-- **Free-cut-free `IS¹₂` and Buss normal forms prove the same `Σ₁ᵇ` sequents.** -/
theorem is12_free_cut_free_iff_normal_form {ctx : Nat} {Γ : List (BussForm ctx)}
    {C : BussForm ctx} (hΓ : AllSigma1b Γ) (hC : IsSigma1b C = true) :
    IS12FreeCutFree Γ C ↔ IS12Proof Γ C :=
  ⟨fun π => is12_free_cut_free_normal_form π rfl hΓ hC,
   fun π => IS12Gen.mono (fun _ => rfl) (fun h => h) id id (is12_normal_form_embeds π)⟩

/-! ## Section 6: Concrete Derivations -/

/-- Classical `S12Full` proves the law of excluded middle `φ ∨ ¬φ` for **every** bounded formula
`φ`, without any induction. -/
theorem s12_full_proves_lem {ctx : Nat} (φ : BussForm ctx) :
    S12Full false ([] : List (BussForm ctx)) [.disj φ (.neg φ)] :=
  .disjR (.weaken (fun _ h => h) (fun δ hδ => by
      rcases List.mem_cons.mp hδ with rfl | h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_singleton.mp h with rfl
        exact List.mem_cons_self)
    (.negR (.ax List.mem_cons_self List.mem_cons_self) :
      S12Full false ([] : List (BussForm ctx)) [.neg φ, φ]))

/-- Atomic equalities are intuitionistically decidable in the feasible free-cut-free fragment
without induction (a `BASIC` axiom). -/
theorem is12_proves_atom_lem {ctx : Nat} (t₁ t₂ : PV1Term false ctx) :
    IS12Gen true true .none ([] : List (BussForm ctx)) (.disj (.eq t₁ t₂) (.neg (.eq t₁ t₂))) :=
  .basicAx (.eqDec t₁ t₂)

/-- Double-negation introduction `φ ⊢ ¬¬φ` holds for every bounded formula in the feasible
fragment without induction. -/
theorem is12_double_negation_intro {ctx : Nat} (φ : BussForm ctx) :
    IS12Gen true true .none [φ] (.neg (.neg φ)) :=
  .negR (.negL (.ax List.mem_cons_self))

/-- The double negation of excluded middle, `¬¬(φ ∨ ¬φ)`, is intuitionistically provable for
**every** bounded formula `φ` in the feasible fragment without induction. In contrast,
`PNP.IS12PolyTimeWitnessing` shows that `φ ∨ ¬φ` itself is feasibly provable for a `Σ₁ᵇ` formula
only if `φ` is polynomial-time decidable. -/
theorem is12_proves_double_negated_lem {ctx : Nat} (φ : BussForm ctx) :
    IS12Gen true false .none ([] : List (BussForm ctx)) (.neg (.neg (.disj φ (.neg φ)))) := by
  let X : BussForm ctx := .disj φ (.neg φ)
  let N : BussForm ctx := .neg X
  have h1 : IS12Gen true false .none [φ] X := .disjR1 (.ax List.mem_cons_self)
  have h2 : IS12Gen true false .none [N, φ] .bot := .negL h1
  have h3 : IS12Gen true false .none [φ, N] .bot := .weaken (fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_singleton.mp h with rfl
      exact List.mem_cons_self) h2
  have h4 : IS12Gen true false .none [N] (.neg φ) := .negR h3
  have h5 : IS12Gen true false .none [N] X := .disjR2 h4
  have h6 : IS12Gen true false .none [N, N] .bot := .negL h5
  have h7 : IS12Gen true false .none [N] .bot := .weaken (fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h
    · exact List.mem_cons_self
    · exact h) h6
  exact .negR h7

end PNP.IntuitionisticS12Core
