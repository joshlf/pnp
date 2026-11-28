/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.S12FreeCutEliminationCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Jeřábek's `APC₁` (`S¹₂ + dWPHP(PV₁)`): Sequent Calculus, `dWPHP` Amplification, and Approximate Counting

This module formalizes the syntactic theory `APC₁` of Jeřábek (*Dual weak pigeonhole principle,
Boolean complexity, and derandomization*, APAL 129, 2004; *Approximate counting in bounded
arithmetic*, JSL 72, 2007) on top of the `PV₁` / `S¹₂` infrastructure of
`PNP.PV1BoundedArithmetic`, `PNP.BussS12WitnessingCore`, and `PNP.S12FreeCutEliminationCore`,
together with the combinatorial core of its two main tools: amplification of the dual weak
pigeonhole principle and the surjection-witnessed approximate counting relations.

## Architecture

1. **Section 1 — Decidable bounded truth and general soundness.**
   `decSat` decides standard-model truth of every bounded formula without `Classical.choice`, and
   `fullS12Ax_sound_of_sat` proves soundness of the unrestricted bounded calculus
   `FullS12ProofAx Ax` for *any* axiom family that is true in `ℕ`, with no restriction on the
   quantifier complexity of the axioms (needed because `dWPHP` is `Σ₂ᵇ`, not sharply bounded).
2. **Section 2 — `dWPHP(PV₁)` and the calculus `APC1Proof`.**
   `dwphpForm a f` is the bounded formula `a ≠ 0 → ∃ y < 2a, ∀ x < a, f(x) ≠ y` for `PV₁` terms
   `a`, `f`. `APC1Proof` is derivability in the classical bounded sequent calculus with
   `Σ₁ᵇ`-`PIND` from Buss's `BASIC` axioms plus `dwphpForm a f` for all `PV₁` terms (a
   substitution-closed scheme, `apc1Ax_subst`). The module proves `pv1_to_apc1`, `s12_to_apc1`,
   `apc1_sound`, `apc1_consistent`, and the following genuinely syntactic derivations:
   - the `Σ₁ᵇ` retraction form `apc1_proves_retraction_wphp`;
   - codomain monotonicity up to stretch `2ʲ⁺¹` (`apc1_dwphp_codomain`,
     `apc1_dwphp_pow2_stretch`);
   - refutation of every `PV₁`-term surjection certificate (`apc1_refutes_surjection`), the
     classical duality between surjectivity and `dWPHP` (`fullS12Ax_surj_or_dwphp`), and the
     resulting reduction rule `apc1_dwphp_of_surjectivity_reduction`: `dWPHP(f)` follows from any
     `APC₁`-derivation that surjectivity of `f` makes a stretch-`2` term `F` surjective;
   - consistency of surjection-certified counting for arbitrary bounded-definable sets
     (`apc1_counting_sandwich`): a `PV₁`-term cover certificate `|X| ≤ a` (`coverForm`) and a
     `PV₁`-term onto certificate `b ≤ |X|` (`ontoForm`) with `2a ≤ b` are jointly refutable.
3. **Section 3 — Explicit amplification maps (Jeřábek 2004).**
   `iterStretch` and `prodStretch` are the iteration and `k`-fold product constructions on maps
   `ℕ → ℕ`. `mapsOnto_iterStretch`, `mapsOnto_iterStretch_square`, and
   `mapsOnto_prodStretch_double` show that a surjection with stretch `2`, respectively
   `1 + 1/k`, yields surjections with stretch `2ᵐ`, `a`, respectively `2`; the contrapositive
   witness transfers `dwphp_of_iterStretch_witness` and `dwphp_of_prodStretch_witness` derive the
   strong principle from the weak one. The retraction forms `retraction_iterStretch` and
   `retraction_prodStretch` give the explicit inverse maps `iterRetract` and `prodRetract`, and
   `retraction_failure_of_iterated_failure` is the corresponding search-problem reduction.
4. **Section 4 — Approximate counting via surjection certificates (Jeřábek 2007).**
   `CountLeBy X Y v e g` is a certificate that `g` maps `v × Y ⊎ [0, e)` onto `v × X`.
   `ApproxLeAdd`, `ApproxLe`, `ApproxCard`, and `ApproxCardAdd` are Jeřábek's `X ≼_ε Y` and
   `|X| ≈_ε s` (with universe-relative and relative error pools). The module proves soundness and
   completeness against exact `Finset.card` (`countLe_iff`, `approxCard_iff`,
   `approxCard_implies_finset_card_bounds`), explicit composition of certificates
   (`countTransMap`, `CountLeBy.trans`), reflexivity, transitivity, disjoint union, product, and
   complement laws, existence of approximate cardinalities, refutation of inconsistent
   certificates by `dWPHP` (`not_countLe_range_of_lt`,
   `overcount_certificate_yields_double_surjection`), and the bridge from true syntactic
   `PV₁`-term certificates to counting certificates and exact cardinality bounds
   (`countLe_of_sat_coverForm`, `countLe_of_sat_ontoForm`, `card_bounds_of_sat_certificates`).
5. **Section 5 — Bundled main theorems** (`apc1_dwphp_amplification`,
   `approx_counting_existence_and_consistency`, `apc1_core_synthesis`).

## Scope Notes

- **Syntactic versus standard-model statements.** Every theorem whose conclusion is an
  `APC1Proof` sequent is a genuine derivation in the calculus. Inside the calculus this module
  derives only exact certificates (multiplicity `1`, empty error pool) and stretch at least `2`.
  The amplification maps of Section 3 and the counting relations with multiplicities and error
  pools of Section 4 are statements about functions and finite sets in the standard model; their
  internalization inside `APC1Proof` (which requires `PV₁`-provable arithmetic of mixed-radix
  coding, and for Jeřábek's main counting theorem a hard Boolean function and Nisan–Wigderson
  generators coded by circuits) is not carried out here.
- **Witness maps are unrestricted functions.** A certificate `CountLeBy` records an arbitrary map
  `g`; consequently `CountLe` is equivalent to an exact cardinality inequality (`countLe_iff`) and
  the existence theorem `approx_counting_existence` is witnessed by exact enumeration. The
  feasibility content of approximate counting (certificates computed by small circuits) is
  addressed, under an explicit hardness hypothesis, in `PNP.APC1RandomizedComplexity`.
- **Axioms.** Sections 1–3 are constructive over `[propext, Quot.sound]`. Section 4 uses
  `Finset.card` from Mathlib and therefore inherits `Classical.choice`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.APC1ApproxCounting

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1: Choice-Free Decidability of Bounded Truth and General Soundness of `FullS12ProofAx` -/

/-- Choice-free decision procedure for standard-model truth `Sat ρ φ` of a bounded formula: every
quantifier of a `BussForm` is bounded by a `PV₁` term (or by its bit-length), so truth is decided by
finite search. -/
def decSat : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx), Decidable (Sat ρ φ)
  | _, _, .bot => isFalse (fun h => h)
  | _, _, .top => isTrue trivial
  | _, ρ, .eq t₁ t₂ => inferInstanceAs (Decidable (evalTermPure ρ t₁ = evalTermPure ρ t₂))
  | _, ρ, .le t₁ t₂ => inferInstanceAs (Decidable (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂))
  | _, ρ, .neg φ => @instDecidableNot _ (decSat ρ φ)
  | _, ρ, .conj φ ψ => @instDecidableAnd _ _ (decSat ρ φ) (decSat ρ ψ)
  | _, ρ, .disj φ ψ => @instDecidableOr _ _ (decSat ρ φ) (decSat ρ ψ)
  | _, ρ, .impl φ ψ =>
      haveI := decSat ρ φ
      haveI := decSat ρ ψ
      inferInstanceAs (Decidable (Sat ρ φ → Sat ρ ψ))
  | _, ρ, .exB t φ =>
      haveI : DecidablePred (fun y => Sat (consEnv y ρ) φ) := fun y => decSat (consEnv y ρ) φ
      inferInstanceAs (Decidable (∃ y, y ≤ evalTermPure ρ t ∧ Sat (consEnv y ρ) φ))
  | _, ρ, .allB t φ =>
      @Nat.decidableBallLE (evalTermPure ρ t) (fun y _ => Sat (consEnv y ρ) φ)
        (fun y _ => decSat (consEnv y ρ) φ)
  | _, ρ, .exSharp t φ =>
      haveI : DecidablePred (fun y => Sat (consEnv y ρ) φ) := fun y => decSat (consEnv y ρ) φ
      inferInstanceAs (Decidable (∃ y, y ≤ bitLen (evalTermPure ρ t) ∧ Sat (consEnv y ρ) φ))
  | _, ρ, .allSharp t φ =>
      @Nat.decidableBallLE (bitLen (evalTermPure ρ t)) (fun y _ => Sat (consEnv y ρ) φ)
        (fun y _ => decSat (consEnv y ρ) φ)

/-- Constructive bounded De Morgan law: a decidable predicate that fails to hold on all of `[0, B]`
has an explicit counterexample in `[0, B]`. -/
theorem exists_le_not_of_not_forall_le {P : Nat → Prop} (hdec : ∀ y, Decidable (P y)) (B : Nat)
    (h : ¬ ∀ y, y ≤ B → P y) : ∃ y, y ≤ B ∧ ¬ P y := by
  have : DecidablePred P := hdec
  exact Decidable.byContradiction fun hne =>
    h fun y hy => Decidable.byContradiction fun hns => hne ⟨y, hy, hns⟩

private theorem evalTermPure_substOne_env {ctx : Nat} (ρ : Fin ctx → Nat) (u : PV1Term false ctx) :
    (fun i : Fin (ctx + 1) => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
  funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

private theorem evalTermPure_substZeroInPlace_env {ctx : Nat} (ρ : Fin ctx → Nat) (n : Nat)
    (u : PV1Term false (ctx + 1)) :
    (fun i : Fin (ctx + 1) => evalTermPure (consEnv n ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv n ρ) u) ρ := by
  funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

/-- Evaluating a `Fin.succ`-shifted term in an extended environment ignores the new variable. -/
theorem evalTermPure_rename_succ {ctx : Nat} (ρ : Fin ctx → Nat) (n : Nat)
    (t : PV1Term false ctx) :
    evalTermPure (consEnv n ρ) (t.rename Fin.succ) = evalTermPure ρ t := by
  simp only [evalTermPure, evalTerm_rename]; rfl

/-- **General standard-model soundness of the unrestricted bounded calculus (`[propext, Quot.sound]`).**
For *any* non-logical axiom family `Ax` whose members are true in `ℕ` (with no restriction on their
quantifier complexity), every `FullS12ProofAx Ax Γ Δ` derivation is sound: each assignment satisfying
all of `Γ` satisfies some member of `Δ`. Classical rules are justified constructively through the
bounded decision procedure `decSat`. -/
theorem fullS12Ax_sound_of_sat {Ax : ∀ ctx, BussForm ctx → Prop}
    (hAx : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}, Ax ctx φ → Sat ρ φ)
    {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : FullS12ProofAx Ax Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ := by
  induction π with
  | ax h1 h2 => intro ρ hΓ; exact ⟨_, h2, hΓ _ h1⟩
  | basicAx hax hm => intro ρ _; exact ⟨_, hm, hAx ρ hax⟩
  | botL h => intro ρ hΓ; exact False.elim (hΓ _ h)
  | topR h => intro _ _; exact ⟨.top, h, trivial⟩
  | weaken hΓsub hΔsub _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => hΓ γ (hΓsub γ hγ))
      exact ⟨δ, hΔsub δ hδ, hsat⟩
  | eqRefl t h => intro _ _; exact ⟨.eq t t, h, rfl⟩
  | eqSubst t₁ t₂ φ _ =>
      intro ρ hΓ
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := hΓ _ List.mem_cons_self
      have hsat : Sat ρ (φ.subst (substOne t₁)) :=
        hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨φ.subst (substOne t₂), List.mem_cons_self, ?_⟩
      rw [sat_subst, evalTermPure_substOne_env, ← heq, ← evalTermPure_substOne_env, ← sat_subst]
      exact hsat
  | negL _ ih =>
      intro ρ hΓ
      have hneg : ¬ Sat ρ _ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact False.elim (hneg hsat)
      · exact ⟨δ, hm, hsat⟩
  | @negR _ _ _ φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decSat ρ φ) with hp | hnp
      · obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ hp) (hΓ _))
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
      · exact ⟨_, List.mem_cons_self, hnp⟩
  | conjL _ ih =>
      intro ρ hΓ
      obtain ⟨h1, h2⟩ := hΓ _ List.mem_cons_self
      exact ih ρ (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · exact h1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact h2
          · exact hΓ _ (List.mem_cons_of_mem _ m2))
  | conjR _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · exact ⟨_, List.mem_cons_self, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁, hs₁⟩
  | disjL _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases hΓ _ List.mem_cons_self with h1 | h2
      · exact ih1 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h1)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h2)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
  | disjR _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | m1
      · exact ⟨_, List.mem_cons_self, Or.inl hsat⟩
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact ⟨_, List.mem_cons_self, Or.inr hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ m2, hsat⟩
  | implL _ _ ih1 ih2 =>
      intro ρ hΓ
      have himp := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ himp hsat)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ, hm, hsat⟩
  | @implR _ _ _ φ _ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decSat ρ φ) with hp | hnp
      · obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ hp) (hΓ _))
        rcases List.mem_cons.mp hδ with rfl | hm
        · exact ⟨_, List.mem_cons_self, fun _ => hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hm, hsat⟩
      · exact ⟨_, List.mem_cons_self, fun hp => False.elim (hnp hp)⟩
  | cut A _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hsat) (hΓ _))
      · exact ⟨δ, hm, hsat⟩
  | @exBL _ _ _ t _ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hyLe, hySat⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · change y ≤ evalTermPure (consEnv y ρ) (t.rename Fin.succ)
          rwa [evalTermPure_rename_succ]
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hySat
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m2
            rw [sat_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hγ₀))
      obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
      rw [sat_rename] at hsat
      exact ⟨δ₀, hδ₀, hsat⟩
  | exBR u _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · rw [sat_subst, evalTermPure_substOne_env] at hs₂
          exact ⟨_, List.mem_cons_self, evalTermPure ρ u, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁, hs₁⟩
  | allBL u _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by
            rw [sat_subst, evalTermPure_substOne_env]
            exact hall (evalTermPure ρ u) hs₁)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ₁, hm₁, hs₁⟩
  | @allBR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decSat ρ (.allB t φ)) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨y, hyLe, hyNot⟩ :=
          exists_le_not_of_not_forall_le (fun y => decSat (consEnv y ρ) φ) _ hnot
        obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalTermPure (consEnv y ρ) (t.rename Fin.succ)
            rwa [evalTermPure_rename_succ]
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
            rw [sat_rename]; exact hΓ γ₀ hγ₀)
        rcases List.mem_cons.mp hδ with rfl | m1
        · exact False.elim (hyNot hsat)
        · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
          rw [sat_rename] at hsat
          exact ⟨δ₀, List.mem_cons_of_mem _ hδ₀, hsat⟩
  | @exSharpL _ _ _ t _ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hyLe, hySat⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
          rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ]
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hySat
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m2
            rw [sat_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hγ₀))
      obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
      rw [sat_rename] at hsat
      exact ⟨δ₀, hδ₀, hsat⟩
  | @exSharpR _ _ _ t _ u _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · rw [sat_subst, evalTermPure_substOne_env] at hs₂
          have hs₁' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
            simpa only [Sat, evalTermPure_bitLenTerm] using hs₁
          exact ⟨_, List.mem_cons_self, evalTermPure ρ u, hs₁', hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁, hs₁⟩
  | @allSharpL _ _ _ t _ u _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by
            rw [sat_subst, evalTermPure_substOne_env]
            have hs₁' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
              simpa only [Sat, evalTermPure_bitLenTerm] using hs₁
            exact hall (evalTermPure ρ u) hs₁')
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ₁, hm₁, hs₁⟩
  | @allSharpR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decSat ρ (.allSharp t φ)) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨y, hyLe, hyNot⟩ :=
          exists_le_not_of_not_forall_le (fun y => decSat (consEnv y ρ) φ) _ hnot
        obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
            rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ]
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
            rw [sat_rename]; exact hΓ γ₀ hγ₀)
        rcases List.mem_cons.mp hδ with rfl | m1
        · exact False.elim (hyNot hsat)
        · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
          rw [sat_rename] at hsat
          exact ⟨δ₀, List.mem_cons_of_mem _ hδ₀, hsat⟩
  | @pind _ _ Δ' φ t _ _ _ ihBase ihStep =>
      intro ρ hΓ
      have hInd : ∀ n : Nat, Sat (consEnv n ρ) φ ∨ ∃ δ ∈ Δ', Sat ρ δ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero =>
                obtain ⟨δ, hδ, hsat⟩ := ihBase ρ hΓ
                rcases List.mem_cons.mp hδ with rfl | hm
                · rw [sat_subst, evalTermPure_substOne_env] at hsat
                  exact Or.inl hsat
                · exact Or.inr ⟨δ, hm, hsat⟩
            | succ m =>
                have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (Nat.le_refl 2)
                rcases ih ((m + 1) / 2) hlt with hhalf | hside
                · obtain ⟨δ, hδ, hsat⟩ := ihStep (consEnv (m + 1) ρ) (fun γ hγ => by
                    rcases List.mem_cons.mp hγ with rfl | m1
                    · rw [sat_subst, evalTermPure_substZeroInPlace_env]
                      exact hhalf
                    · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
                      rw [sat_rename]; exact hΓ γ₀ hγ₀)
                  rcases List.mem_cons.mp hδ with rfl | m1
                  · exact Or.inl hsat
                  · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
                    rw [sat_rename] at hsat
                    exact Or.inr ⟨δ₀, hδ₀, hsat⟩
                · exact Or.inr hside
      rcases hInd (evalTermPure ρ t) with hsat | ⟨δ, hδ, hsat⟩
      · refine ⟨φ.subst (substOne t), List.mem_cons_self, ?_⟩
        rw [sat_subst, evalTermPure_substOne_env]; exact hsat
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩

/-- Monotonicity of the unrestricted bounded calculus in its non-logical axiom family. -/
theorem fullS12Ax_mono {Ax Ax' : ∀ ctx, BussForm ctx → Prop}
    (hsub : ∀ {ctx : Nat} {φ : BussForm ctx}, Ax ctx φ → Ax' ctx φ)
    {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : FullS12ProofAx Ax Γ Δ) :
    FullS12ProofAx Ax' Γ Δ := by
  induction π with
  | ax h1 h2 => exact .ax h1 h2
  | basicAx hax hm => exact .basicAx (hsub hax) hm
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken hΓ hΔ _ ih => exact .weaken hΓ hΔ ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hφ => exact .eqSubst t₁ t₂ φ hφ
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A _ _ ih1 ih2 => exact .cut A ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | allBL u _ _ ih1 ih2 => exact .allBL u ih1 ih2
  | allBR _ ih => exact .allBR ih
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ ih => exact .allSharpR ih
  | pind φ t hφ _ _ ih1 ih2 => exact .pind φ t hφ ih1 ih2

/-! ## Section 2: The Dual Weak Pigeonhole Principle `dWPHP(PV₁)` and the `APC₁` Sequent Calculus -/

/-- `y` is a *dual weak pigeonhole witness* for `f : [0, a) → [0, b)`: a point `y < b` outside the
image of `[0, a)` under `f`. -/
def DWPHPWitness (f : Nat → Nat) (a b y : Nat) : Prop :=
  y < b ∧ ∀ x, x < a → f x ≠ y

/-- `f` maps the interval `[0, a)` onto the interval `[0, b)` (every `y < b` has a preimage `x < a`). -/
def MapsOnto (f : Nat → Nat) (a b : Nat) : Prop :=
  ∀ y, y < b → ∃ x, x < a ∧ f x = y

/-- **Dual weak pigeonhole principle in the standard model (`[propext, Quot.sound]`).**
No function maps `[0, a)` onto a strictly larger interval `[0, b)`; a missed point is found by a
constructive induction on `a` that redirects the top value `b - 1` to `f a`. -/
theorem dwphp_witness_exists : ∀ (a : Nat) (f : Nat → Nat) (b : Nat), a < b →
    ∃ y, DWPHPWitness f a b y
  | 0, _, _, hb => ⟨0, hb, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | a + 1, f, b, hb => by
      obtain ⟨y, hy, hav⟩ :=
        dwphp_witness_exists a (fun x => if f x = b - 1 then f a else f x) (b - 1) (by omega)
      by_cases hyv : y = f a
      · refine ⟨b - 1, by omega, fun x hx hfx => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
        · exact hav x hlt (by simp only [hfx, ↓reduceIte]; exact hyv.symm)
        · omega
      · refine ⟨y, by omega, fun x hx hfx => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
        · have hne : f x ≠ b - 1 := by omega
          exact hav x hlt (by simp only [hne, ↓reduceIte]; exact hfx)
        · exact hyv hfx.symm

/-- A map onto `[0, b)` remains onto every shorter interval `[0, b')`. -/
theorem MapsOnto.mono_right {f : Nat → Nat} {a b b' : Nat} (h : MapsOnto f a b) (hb : b' ≤ b) :
    MapsOnto f a b' :=
  fun y hy => h y (Nat.lt_of_lt_of_le hy hb)

/-- A dual weak pigeonhole witness refutes surjectivity. -/
theorem not_mapsOnto_of_witness {f : Nat → Nat} {a b y : Nat} (hy : DWPHPWitness f a b y) :
    ¬ MapsOnto f a b := fun h => by
  obtain ⟨x, hx, hfx⟩ := h y hy.1
  exact hy.2 x hx hfx

/-- Constructive converse: a map that is not onto has an explicit dual weak pigeonhole witness
(bounded search over `[0, b)` and `[0, a)`). -/
theorem witness_of_not_mapsOnto {f : Nat → Nat} {a b : Nat} (h : ¬ MapsOnto f a b) :
    ∃ y, DWPHPWitness f a b y := by
  show ∃ y, y < b ∧ ∀ x, x < a → f x ≠ y
  exact Decidable.byContradiction fun hne => h fun y hy =>
    Decidable.byContradiction fun hnx => hne ⟨y, hy, fun x hx hfx => hnx ⟨x, hx, hfx⟩⟩

/-- Dual weak pigeonhole witnesses exist exactly when the map is not onto. -/
theorem exists_witness_iff_not_mapsOnto {f : Nat → Nat} {a b : Nat} :
    (∃ y, DWPHPWitness f a b y) ↔ ¬ MapsOnto f a b :=
  ⟨fun ⟨_, hy⟩ => not_mapsOnto_of_witness hy, witness_of_not_mapsOnto⟩

/-- No map sends `[0, a)` onto a strictly larger interval `[0, b)`. -/
theorem not_mapsOnto_of_lt (f : Nat → Nat) {a b : Nat} (h : a < b) : ¬ MapsOnto f a b := by
  obtain ⟨y, hy⟩ := dwphp_witness_exists a f b h
  exact not_mapsOnto_of_witness hy

/-- Strict order `t₁ < t₂` on `PV₁` terms, written as the bounded formula `¬ (t₂ ≤ t₁)`. -/
abbrev ltForm {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : BussForm ctx :=
  .neg (.le t₂ t₁)

/-- Innermost matrix of `dWPHP` in context `[x, y, params]`: `x < a → f(x) ≠ y`, where the `PV₁`
term `f` has free variable `0 = x` and the remaining variables as parameters. -/
def dwphpInner {ctx : Nat} (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)) :
    BussForm (ctx + 2) :=
  .impl (ltForm (.var 0) ((a.rename Fin.succ).rename Fin.succ))
    (.neg (.eq (f.rename (liftRen Fin.succ)) (.var (Fin.succ 0))))

/-- Matrix of `dWPHP` in context `[y, params]`: `y < b ∧ ∀ x ≤ a, (x < a → f(x) ≠ y)`. -/
def dwphpMatrix {ctx : Nat} (a b : PV1Term false ctx) (f : PV1Term false (ctx + 1)) :
    BussForm (ctx + 1) :=
  .conj (ltForm (.var 0) (b.rename Fin.succ)) (.allB (a.rename Fin.succ) (dwphpInner a f))

/-- The dual weak pigeonhole statement for the `PV₁` term `f` from `[0, a)` to `[0, b)`:
`∃ y ≤ b, (y < b ∧ ∀ x ≤ a, (x < a → f(x) ≠ y))`. This is a genuinely `Σ₂ᵇ` bounded formula. -/
def dwphpBody {ctx : Nat} (a b : PV1Term false ctx) (f : PV1Term false (ctx + 1)) : BussForm ctx :=
  .exB b (dwphpMatrix a b f)

/-- Jeřábek's axiom `dWPHP(f)` with stretch `a ↦ 2a`: `a ≠ 0 → ∃ y < 2a, ∀ x < a, f(x) ≠ y`. -/
def dwphpForm {ctx : Nat} (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)) : BussForm ctx :=
  .impl (.neg (.eq a zeroTerm)) (dwphpBody a (s0Term a) f)

private theorem evalTermPure_rename_liftRen_succ {ctx : Nat} (ρ : Fin ctx → Nat) (x y : Nat)
    (f : PV1Term false (ctx + 1)) :
    evalTermPure (consEnv x (consEnv y ρ)) (f.rename (liftRen Fin.succ)) =
      evalTermPure (consEnv x ρ) f := by
  have henv : (fun i => consEnv x (consEnv y ρ) (liftRen Fin.succ i)) = consEnv x ρ := by
    funext i; cases i using Fin.cases <;> rfl
  simp only [evalTermPure, evalTerm_rename, henv]

/-- **Standard-model reading of the syntactic `dWPHP` formula.** `dwphpBody a b f` holds under `ρ`
exactly when the function `x ↦ f(x, ρ)` has a dual weak pigeonhole witness from `[0, a)` to `[0, b)`. -/
theorem sat_dwphpBody_iff {ctx : Nat} (ρ : Fin ctx → Nat) (a b : PV1Term false ctx)
    (f : PV1Term false (ctx + 1)) :
    Sat ρ (dwphpBody a b f) ↔
      ∃ y, DWPHPWitness (fun x => evalTermPure (consEnv x ρ) f) (evalTermPure ρ a)
        (evalTermPure ρ b) y := by
  constructor
  · rintro ⟨y, _, hylt, hall⟩
    have hylt' : ¬ evalTermPure (consEnv y ρ) (b.rename Fin.succ) ≤ y := hylt
    rw [evalTermPure_rename_succ] at hylt'
    refine ⟨y, by omega, fun x hx hfx => ?_⟩
    have hxle : x ≤ evalTermPure (consEnv y ρ) (a.rename Fin.succ) := by
      rw [evalTermPure_rename_succ]; omega
    have h' : ¬ (evalTermPure (consEnv x (consEnv y ρ)) ((a.rename Fin.succ).rename Fin.succ) ≤ x) →
        ¬ (evalTermPure (consEnv x (consEnv y ρ)) (f.rename (liftRen Fin.succ)) = y) :=
      hall x hxle
    rw [evalTermPure_rename_succ, evalTermPure_rename_succ, evalTermPure_rename_liftRen_succ] at h'
    exact h' (by omega) hfx
  · rintro ⟨y, hy, hall⟩
    refine ⟨y, Nat.le_of_lt hy, ?_, fun x _ => ?_⟩
    · show ¬ evalTermPure (consEnv y ρ) (b.rename Fin.succ) ≤ y
      rw [evalTermPure_rename_succ]; omega
    · show ¬ (evalTermPure (consEnv x (consEnv y ρ)) ((a.rename Fin.succ).rename Fin.succ) ≤ x) →
        ¬ (evalTermPure (consEnv x (consEnv y ρ)) (f.rename (liftRen Fin.succ)) = y)
      rw [evalTermPure_rename_succ, evalTermPure_rename_succ, evalTermPure_rename_liftRen_succ]
      intro hlt
      exact hall x (by omega)

/-- Non-logical axioms of `APC₁ = S¹₂ + dWPHP(PV₁)`: Buss's `BASIC` axioms (including all Cobham
defining equations of `PV₁`) together with the dual weak pigeonhole axiom `dwphpForm a f` for
*every* `PV₁` term `f` and bound term `a`. -/
inductive APC1Ax : ∀ ctx : Nat, BussForm ctx → Prop
  | basic {ctx : Nat} {φ : BussForm ctx} : BussBasicAx ctx φ → APC1Ax ctx φ
  | dwphp {ctx : Nat} (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)) :
      APC1Ax ctx (dwphpForm a f)

/-- Every `APC₁` axiom is true in the standard model (the `dWPHP` case is the pigeonhole principle
`dwphp_witness_exists`). -/
theorem apc1Ax_sound {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx} (h : APC1Ax ctx φ) :
    Sat ρ φ := by
  cases h with
  | basic hb => exact (evalSigma0b_iff_sat ρ (bussBasicAx_isSigma0b hb)).mp (bussBasicAx_sound ρ hb)
  | dwphp a f =>
      intro hne
      have ha : evalTermPure ρ a ≠ 0 := hne
      rw [sat_dwphpBody_iff]
      have h2 : evalTermPure ρ (s0Term a) = 2 * evalTermPure ρ a := rfl
      rw [h2]
      exact dwphp_witness_exists _ _ _ (by omega)

/-- Shifting twice commutes with lifting a renaming: `(t↑).rename (liftRen succ) = (t↑)↑`. -/
theorem pv1Term_rename_succ_liftRen {b : Bool} {c : Nat} (t : PV1Term b c) :
    (t.rename Fin.succ).rename (liftRen Fin.succ) = (t.rename Fin.succ).rename Fin.succ := by
  rw [pv1Term_rename_comp, pv1Term_rename_comp]
  rfl

/-- **The `dWPHP` axiom scheme is closed under term substitution:** substituting `σ` into
`dwphpForm a f` yields the axiom `dwphpForm (a.subst σ) (f.subst (liftSubst σ))`. -/
theorem dwphpForm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) (a : PV1Term false c₁)
    (f : PV1Term false (c₁ + 1)) :
    (dwphpForm a f).subst σ = dwphpForm (a.subst σ) (f.subst (liftSubst σ)) := by
  have h1 : ((s0Term a).rename Fin.succ).subst (liftSubst σ) =
      (s0Term (a.subst σ)).rename Fin.succ := pv1Term_subst_liftSubst_rename_succ σ (s0Term a)
  have h2 : (a.rename Fin.succ).subst (liftSubst σ) = (a.subst σ).rename Fin.succ :=
    pv1Term_subst_liftSubst_rename_succ σ a
  have h3 : ((a.rename Fin.succ).rename Fin.succ).subst (liftSubst (liftSubst σ)) =
      ((a.subst σ).rename Fin.succ).rename Fin.succ := by
    rw [pv1Term_subst_liftSubst_rename_succ, h2]
  have h4 : (f.rename (liftRen Fin.succ)).subst (liftSubst (liftSubst σ)) =
      (f.subst (liftSubst σ)).rename (liftRen Fin.succ) := by
    rw [pv1Term_subst_rename, pv1Term_rename_subst]
    congr 1; funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact (pv1Term_rename_succ_liftRen (σ j)).symm
  show BussForm.impl (.neg (.eq (a.subst σ) (zeroTerm.subst σ)))
      (.exB (s0Term (a.subst σ))
        (.conj (.neg (.le (((s0Term a).rename Fin.succ).subst (liftSubst σ)) (.var 0)))
          (.allB ((a.rename Fin.succ).subst (liftSubst σ))
            (.impl
              (.neg (.le (((a.rename Fin.succ).rename Fin.succ).subst (liftSubst (liftSubst σ)))
                (.var 0)))
              (.neg (.eq ((f.rename (liftRen Fin.succ)).subst (liftSubst (liftSubst σ)))
                (.var (Fin.succ 0)))))))) = _
  rw [zeroTerm_subst, h1, h2, h3, h4]
  rfl

/-- The non-logical axioms of `APC₁` form a substitution-closed scheme. -/
theorem apc1Ax_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) {φ : BussForm c₁}
    (h : APC1Ax c₁ φ) : APC1Ax c₂ (φ.subst σ) := by
  cases h with
  | basic hb => exact .basic (bussBasicAx_subst σ hb)
  | dwphp a f => rw [dwphpForm_subst]; exact .dwphp _ _

/-- **The syntactic theory `APC₁` (`S¹₂ + dWPHP(PV₁)`).** Derivability in the unrestricted classical
bounded sequent calculus (`LKB` with `Σ₁ᵇ`-`PIND`, bounded quantifier rules, and cuts on arbitrary
bounded formulas) from Buss's `BASIC` axioms and the dual weak pigeonhole axioms for all `PV₁` terms. -/
abbrev APC1Proof {ctx : Nat} (Γ Δ : List (BussForm ctx)) : Prop :=
  FullS12ProofAx APC1Ax Γ Δ

/-- Every unrestricted `S¹₂` derivation is an `APC₁` derivation. -/
theorem fullS12_to_apc1 {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : FullS12Proof Γ Δ) :
    APC1Proof Γ Δ :=
  fullS12Ax_mono (fun h => APC1Ax.basic h) π

/-- Every free-cut-free `S¹₂` derivation is an `APC₁` derivation. -/
theorem s12_to_apc1 {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : S12Proof Γ Δ) : APC1Proof Γ Δ :=
  fullS12_to_apc1 (s12_to_fullS12 π)

/-- **`PV₁ ⊆ APC₁` (`pv1_to_apc1`).** Every quantifier-free `PV₁` + `PIND` derivation of
`PNP.PV1BoundedArithmetic` translates into an `APC₁` derivation of the embedded sequent. -/
theorem pv1_to_apc1 {ctx : Nat} {Γ Δ : List (PV1QFFormula false ctx)}
    (π : PV1SeqProof false Γ Δ .bot) : APC1Proof (Γ.map ofPV1QF) (Δ.map ofPV1QF) :=
  s12_to_apc1 (pv1_qf_embeds_into_s12 π)

/-- **Standard-model soundness of `APC₁` (`apc1_sound`, `[propext, Quot.sound]`).** -/
theorem apc1_sound {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : APC1Proof Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ :=
  fullS12Ax_sound_of_sat apc1Ax_sound π

/-- `APC₁` is consistent: the empty sequent is not derivable. -/
theorem apc1_consistent : ¬ APC1Proof ([] : List (BussForm 0)) [] := fun π => by
  obtain ⟨δ, hδ, _⟩ := apc1_sound π (fun i => i.elim0) (fun _ h => nomatch h)
  exact nomatch hδ

/-! ### Derived Rules: Principal Formulas Anywhere in the Sequent -/

section DerivedRules

variable {Ax : ∀ ctx : Nat, BussForm ctx → Prop} {ctx : Nat} {Γ Δ : List (BussForm ctx)}

/-- Absorb a duplicated antecedent formula that already occurs in `Γ`. -/
theorem fullS12Ax_absorbL {A : BussForm ctx} (hA : A ∈ Γ) (π : FullS12ProofAx Ax (A :: Γ) Δ) :
    FullS12ProofAx Ax Γ Δ :=
  .weaken (fun _ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hA) id) (fun _ h => h) π

/-- Absorb a duplicated succedent formula that already occurs in `Δ`. -/
theorem fullS12Ax_absorbR {A : BussForm ctx} (hA : A ∈ Δ) (π : FullS12ProofAx Ax Γ (A :: Δ)) :
    FullS12ProofAx Ax Γ Δ :=
  .weaken (fun _ h => h) (fun _ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hA) id) π

/-- Left conjunction rule applied to a conjunction occurring anywhere in `Γ`. -/
theorem fullS12Ax_conjL_mem {φ ψ : BussForm ctx} (h : .conj φ ψ ∈ Γ)
    (π : FullS12ProofAx Ax (φ :: ψ :: Γ) Δ) : FullS12ProofAx Ax Γ Δ :=
  fullS12Ax_absorbL h (.conjL π)

/-- Left negation rule applied to a negation occurring anywhere in `Γ`. -/
theorem fullS12Ax_negL_mem {φ : BussForm ctx} (h : .neg φ ∈ Γ)
    (π : FullS12ProofAx Ax Γ (φ :: Δ)) : FullS12ProofAx Ax Γ Δ :=
  fullS12Ax_absorbL h (.negL π)

/-- Left implication rule applied to an implication occurring anywhere in `Γ`. -/
theorem fullS12Ax_implL_mem {φ ψ : BussForm ctx} (h : .impl φ ψ ∈ Γ)
    (π : FullS12ProofAx Ax Γ (φ :: Δ)) (π' : FullS12ProofAx Ax (ψ :: Γ) Δ) :
    FullS12ProofAx Ax Γ Δ :=
  fullS12Ax_absorbL h (.implL π π')

/-- Left bounded-universal rule applied to a formula `∀ x ≤ t, φ` occurring anywhere in `Γ`. -/
theorem fullS12Ax_allBL_mem {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (u : PV1Term false ctx) (h : .allB t φ ∈ Γ)
    (π : FullS12ProofAx Ax Γ (.le u t :: Δ))
    (π' : FullS12ProofAx Ax (φ.subst (substOne u) :: Γ) Δ) : FullS12ProofAx Ax Γ Δ :=
  fullS12Ax_absorbL h (.allBL u π π')

/-- Right bounded-existential rule applied to a formula `∃ y ≤ t, φ` occurring anywhere in `Δ`. -/
theorem fullS12Ax_exBR_mem {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (u : PV1Term false ctx) (h : .exB t φ ∈ Δ)
    (π : FullS12ProofAx Ax Γ (.le u t :: Δ))
    (π' : FullS12ProofAx Ax Γ (φ.subst (substOne u) :: Δ)) : FullS12ProofAx Ax Γ Δ :=
  fullS12Ax_absorbR h (.exBR u π π')

end DerivedRules

/-- Instantiating a bound variable by itself after shifting the parameters is the identity:
`(φ.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = φ`. -/
theorem bussForm_rename_liftRen_substOne_var {ctx : Nat} (φ : BussForm (ctx + 1)) :
    (φ.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = φ := by
  rw [bussForm_subst_rename]
  have h : (fun i : Fin (ctx + 1) =>
      substOne (PV1Term.var (b := false) (0 : Fin (ctx + 1))) (liftRen Fin.succ i)) =
        PV1Term.var := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h]
  exact bussForm_subst_var φ

/-- Instantiating the universally quantified `x` of the `dWPHP` matrix by a term `u` yields
`u < a → f(u) ≠ y`. -/
theorem dwphpInner_subst {ctx : Nat} (a : PV1Term false ctx) (f u : PV1Term false (ctx + 1)) :
    (dwphpInner a f).subst (substOne u) =
      .impl (ltForm u (a.rename Fin.succ))
        (.neg (.eq (f.subst (substZeroInPlace u)) (.var 0))) := by
  have h1 : ((a.rename Fin.succ).rename Fin.succ).subst (substOne u) = a.rename Fin.succ :=
    pv1Term_substOne_rename_succ u _
  have h2 : (f.rename (liftRen Fin.succ)).subst (substOne u) = f.subst (substZeroInPlace u) := by
    rw [pv1Term_subst_rename]
    congr 1; funext i; cases i using Fin.cases <;> rfl
  show BussForm.impl
      (.neg (.le (((a.rename Fin.succ).rename Fin.succ).subst (substOne u)) u))
      (.neg (.eq ((f.rename (liftRen Fin.succ)).subst (substOne u)) (.var 0))) = _
  rw [h1, h2]

/-! ### Syntactic Consequences of `dWPHP` Inside `APC₁` -/

section APC1Derivations

variable {ctx : Nat} {Γ Δ : List (BussForm ctx)}

/-- Any `BASIC` axiom occurring in the succedent closes an `APC₁` sequent. -/
theorem apc1_basic {φ : BussForm ctx} (hax : BussBasicAx ctx φ) (hm : φ ∈ Δ) : APC1Proof Γ Δ :=
  .basicAx (.basic hax) hm

/-- `APC₁` derives transitivity of `≤` on sequents: from `t₁ ≤ t₂` and `t₂ ≤ t₃` in `Γ`, conclude
`t₁ ≤ t₃` in `Δ`. -/
theorem apc1_leTrans {t₁ t₂ t₃ : PV1Term false ctx} (h1 : .le t₁ t₂ ∈ Γ) (h2 : .le t₂ t₃ ∈ Γ)
    (h3 : .le t₁ t₃ ∈ Δ) : APC1Proof Γ Δ :=
  .cut (.impl (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃))
    (apc1_basic (.leTrans t₁ t₂ t₃) List.mem_cons_self)
    (.implL (.conjR (.ax h1 List.mem_cons_self) (.ax h2 List.mem_cons_self))
      (.ax List.mem_cons_self h3))

/-- `APC₁` derives `t₁ ≤ t₂` from the strict inequality `t₁ < t₂` (totality of `≤`). -/
theorem apc1_le_of_lt {t₁ t₂ : PV1Term false ctx} (h : ltForm t₁ t₂ ∈ Γ) (hg : .le t₁ t₂ ∈ Δ) :
    APC1Proof Γ Δ :=
  .cut (.disj (.le t₁ t₂) (.le t₂ t₁))
    (apc1_basic (.leTotal t₁ t₂) List.mem_cons_self)
    (.disjL (.ax List.mem_cons_self hg)
      (fullS12Ax_negL_mem (φ := .le t₂ t₁) (List.mem_cons_of_mem _ h)
        (.ax List.mem_cons_self List.mem_cons_self)))

/-- Cut in the dual weak pigeonhole axiom for `(a, f)`: under the hypothesis `a ≠ 0`, the body
`∃ y < 2a, ∀ x < a, f(x) ≠ y` may be assumed. -/
theorem apc1_dwphp_elim (a : PV1Term false ctx) (f : PV1Term false (ctx + 1))
    (hne : .neg (.eq a zeroTerm) ∈ Γ)
    (π : APC1Proof (dwphpBody a (s0Term a) f :: Γ) Δ) : APC1Proof Γ Δ :=
  .cut (dwphpForm a f) (.basicAx (.dwphp a f) List.mem_cons_self)
    (.implL (.ax hne List.mem_cons_self) π)

/-- Matrix of the retraction weak pigeonhole principle in context `[y, params]`:
`y < 2a ∧ (u(y) < a → f(u(y)) ≠ y)`. -/
def rwphpMatrix (a : PV1Term false ctx) (f u : PV1Term false (ctx + 1)) : BussForm (ctx + 1) :=
  .conj (ltForm (.var 0) ((s0Term a).rename Fin.succ))
    (.impl (ltForm u (a.rename Fin.succ)) (.neg (.eq (f.subst (substZeroInPlace u)) (.var 0))))

/-- The retraction weak pigeonhole principle `rWPHP(f, u)` for `PV₁` terms `f(x)` and `u(y)`:
`∃ y ≤ 2a, (y < 2a ∧ (u(y) < a → f(u(y)) ≠ y))`. Unlike `dwphpBody`, this is a `Σ₁ᵇ` formula: its
witness `y` is checked by a single evaluation of the candidate retraction `u`. -/
def rwphpForm (a : PV1Term false ctx) (f u : PV1Term false (ctx + 1)) : BussForm ctx :=
  .exB (s0Term a) (rwphpMatrix a f u)

/-- The retraction weak pigeonhole formula is `Σ₁ᵇ`: its truth is witnessed by a single number `y`
checked by evaluating `PV₁` terms. -/
theorem rwphpForm_isSigma1b (a : PV1Term false ctx) (f u : PV1Term false (ctx + 1)) :
    IsSigma1b (rwphpForm a f u) = true := rfl

/-- The dual weak pigeonhole axiom is *not* `Σ₁ᵇ` (it contains a bounded universal quantifier
below a bounded existential one), which is why `APC₁` needs the general soundness theorem
`fullS12Ax_sound_of_sat` rather than the sharply bounded axiom interface of `S¹₂`. -/
theorem dwphpForm_not_isSigma1b (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)) :
    IsSigma1b (dwphpForm a f) = false := rfl

/-- **`APC₁ ⊢ rWPHP(PV₁)` (syntactic derivation).** For all `PV₁` terms `a`, `f(x)`, `u(y)`, the
theory `APC₁` derives `a ≠ 0 → ∃ y < 2a, (u(y) < a → f(u(y)) ≠ y)`: no `PV₁` map `u` is a
retraction for a `PV₁` map `f : [0, a) → [0, 2a)`. The derivation opens the `dWPHP` axiom for `f`,
reuses its witness `y`, and instantiates the bounded universal quantifier at `x := u(y)`. -/
theorem apc1_proves_retraction_wphp (a : PV1Term false ctx) (f u : PV1Term false (ctx + 1))
    (hne : .neg (.eq a zeroTerm) ∈ Γ) (hgoal : rwphpForm a f u ∈ Δ) : APC1Proof Γ Δ := by
  refine apc1_dwphp_elim a f hne (.exBL ?_)
  have hR : (rwphpForm a f u).rename Fin.succ ∈ Δ.map (fun x => x.rename Fin.succ) :=
    List.mem_map_of_mem hgoal
  refine fullS12Ax_exBR_mem (t := (s0Term a).rename Fin.succ)
    (φ := (rwphpMatrix a f u).rename (liftRen Fin.succ)) (.var 0) hR
    (.ax List.mem_cons_self List.mem_cons_self) ?_
  rw [bussForm_rename_liftRen_substOne_var]
  refine fullS12Ax_conjL_mem (φ := ltForm (.var 0) ((s0Term a).rename Fin.succ))
    (ψ := .allB (a.rename Fin.succ) (dwphpInner a f))
    (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine .conjR (.ax List.mem_cons_self List.mem_cons_self) (.implR ?_)
  refine fullS12Ax_allBL_mem (t := a.rename Fin.succ) (φ := dwphpInner a f) u
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ ?_
  · exact apc1_le_of_lt (t₁ := u) (t₂ := a.rename Fin.succ) List.mem_cons_self List.mem_cons_self
  · rw [dwphpInner_subst]
    exact fullS12Ax_implL_mem List.mem_cons_self
      (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      (.ax List.mem_cons_self List.mem_cons_self)

/-- **Codomain monotonicity of `dWPHP` inside `APC₁` (syntactic derivation).** If `a ≠ 0` and
`2a ≤ b` are available, `APC₁` derives `dWPHP(f)` from `[0, a)` to `[0, b)` for every `PV₁` term
`f`: the witness `y < 2a` of the axiom is also a witness below `b`. -/
theorem apc1_dwphp_codomain (a b : PV1Term false ctx) (f : PV1Term false (ctx + 1))
    (hne : .neg (.eq a zeroTerm) ∈ Γ) (hle : .le (s0Term a) b ∈ Γ)
    (hgoal : dwphpBody a b f ∈ Δ) : APC1Proof Γ Δ := by
  refine apc1_dwphp_elim a f hne (.exBL ?_)
  have hR : (dwphpBody a b f).rename Fin.succ ∈ Δ.map (fun x => x.rename Fin.succ) :=
    List.mem_map_of_mem hgoal
  have hle' : BussForm.le ((s0Term a).rename Fin.succ) (b.rename Fin.succ) ∈
      Γ.map (fun x => x.rename Fin.succ) :=
    List.mem_map_of_mem (f := fun x : BussForm ctx => x.rename Fin.succ) hle
  refine fullS12Ax_exBR_mem (t := b.rename Fin.succ)
    (φ := (dwphpMatrix a b f).rename (liftRen Fin.succ)) (.var 0) hR ?_ ?_
  · exact apc1_leTrans (t₂ := (s0Term a).rename Fin.succ) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hle')) List.mem_cons_self
  · rw [bussForm_rename_liftRen_substOne_var]
    refine fullS12Ax_conjL_mem (φ := ltForm (.var 0) ((s0Term a).rename Fin.succ))
      (ψ := .allB (a.rename Fin.succ) (dwphpInner a f))
      (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    refine .conjR (.negR ?_) (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    refine fullS12Ax_negL_mem (φ := .le ((s0Term a).rename Fin.succ) (.var 0))
      (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    exact apc1_leTrans (t₂ := b.rename Fin.succ)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hle')))))
      List.mem_cons_self List.mem_cons_self

/-- The `PV₁` term `2 ^ j · t`, built by `j` applications of the binary successor `s0`. -/
def iterS0Term : Nat → PV1Term false ctx → PV1Term false ctx
  | 0, t => t
  | j + 1, t => s0Term (iterS0Term j t)

/-- `iterS0Term j t` evaluates to `2 ^ j * t`. -/
theorem evalTermPure_iterS0Term (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    ∀ j : Nat, evalTermPure ρ (iterS0Term j t) = 2 ^ j * evalTermPure ρ t
  | 0 => by simp only [iterS0Term, Nat.pow_zero, Nat.one_mul]
  | j + 1 => by
      have h : evalTermPure ρ (iterS0Term (j + 1) t) = 2 * evalTermPure ρ (iterS0Term j t) := rfl
      rw [h, evalTermPure_iterS0Term ρ t j, Nat.pow_succ]
      ring

/-- `APC₁` derives `2a ≤ 2 ^ (j + 1) · a` for every standard `j` (iterating the `BASIC` axiom
`t ≤ s0(t)`). -/
theorem apc1_le_iterS0 (a : PV1Term false ctx) :
    ∀ (j : Nat) {Γ Δ : List (BussForm ctx)},
      APC1Proof Γ (.le (s0Term a) (iterS0Term (j + 1) a) :: Δ)
  | 0, _, _ => apc1_basic (.leRefl (s0Term a)) List.mem_cons_self
  | j + 1, _, _ =>
      .cut (.le (s0Term a) (iterS0Term (j + 1) a)) (apc1_le_iterS0 a j)
        (.cut (.le (iterS0Term (j + 1) a) (s0Term (iterS0Term (j + 1) a)))
          (apc1_basic (.leS0 _) List.mem_cons_self)
          (apc1_leTrans (t₂ := iterS0Term (j + 1) a)
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self List.mem_cons_self))

/-- **`APC₁ ⊢ dWPHP` with exponential-in-`j` stretch `a ↦ 2 ^ (j + 1) · a` (syntactic derivation).**
For every standard `j` and all `PV₁` terms `a`, `f`, `APC₁` derives
`a ≠ 0 → ∃ y < 2 ^ (j + 1) · a, ∀ x < a, f(x) ≠ y`. -/
theorem apc1_dwphp_pow2_stretch (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)) (j : Nat)
    (hne : .neg (.eq a zeroTerm) ∈ Γ) (hgoal : dwphpBody a (iterS0Term (j + 1) a) f ∈ Δ) :
    APC1Proof Γ Δ :=
  .cut (.le (s0Term a) (iterS0Term (j + 1) a)) (apc1_le_iterS0 a j)
    (apc1_dwphp_codomain a _ f (List.mem_cons_of_mem _ hne) List.mem_cons_self hgoal)

/-- Bounded formula stating that the `PV₁` term `g` maps `[0, a)` onto `[0, b)`:
`∀ y ≤ b, (y < b → ∃ x ≤ a, (x < a ∧ g(x) = y))`. This is the syntactic form of an exact
counting certificate "`[0, b)` is covered by an enumeration of length `a`". -/
def surjForm (a b : PV1Term false ctx) (g : PV1Term false (ctx + 1)) : BussForm ctx :=
  .allB b (.impl (ltForm (.var 0) (b.rename Fin.succ))
    (.exB (a.rename Fin.succ)
      (.conj (ltForm (.var 0) ((a.rename Fin.succ).rename Fin.succ))
        (.eq (g.rename (liftRen Fin.succ)) (.var (Fin.succ 0))))))

/-- **`APC₁` refutes every `PV₁`-term surjection certificate with stretch at least `2`
(syntactic derivation).** From `a ≠ 0`, `2a ≤ b`, and the claim that the `PV₁` term `g` maps
`[0, a)` onto `[0, b)`, `APC₁` derives every sequent. The derivation feeds the `dWPHP` witness `y`
of `g` to the surjectivity claim, obtains a preimage `x < a`, and contradicts the universal half of
the `dWPHP` axiom at `x`. -/
theorem apc1_refutes_surjection (a b : PV1Term false ctx) (g : PV1Term false (ctx + 1))
    (hne : .neg (.eq a zeroTerm) ∈ Γ) (hle : .le (s0Term a) b ∈ Γ)
    (hs : surjForm a b g ∈ Γ) : APC1Proof Γ Δ := by
  refine apc1_dwphp_elim a g hne (.exBL ?_)
  have hle' : BussForm.le ((s0Term a).rename Fin.succ) (b.rename Fin.succ) ∈
      Γ.map (fun x => x.rename Fin.succ) :=
    List.mem_map_of_mem (f := fun x : BussForm ctx => x.rename Fin.succ) hle
  have hs' : (surjForm a b g).rename Fin.succ ∈ Γ.map (fun x => x.rename Fin.succ) :=
    List.mem_map_of_mem (f := fun x : BussForm ctx => x.rename Fin.succ) hs
  -- Open the `dWPHP` matrix: `y < 2a` and `∀ x ≤ a, (x < a → g(x) ≠ y)`.
  refine fullS12Ax_conjL_mem (φ := ltForm (.var 0) ((s0Term a).rename Fin.succ))
    (ψ := .allB (a.rename Fin.succ) (dwphpInner a g))
    (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  -- Instantiate the surjectivity claim at the `dWPHP` witness `y`.
  refine fullS12Ax_allBL_mem (t := b.rename Fin.succ)
    (φ := (BussForm.impl (ltForm (.var 0) (b.rename Fin.succ))
      (.exB (a.rename Fin.succ)
        (.conj (ltForm (.var 0) ((a.rename Fin.succ).rename Fin.succ))
          (.eq (g.rename (liftRen Fin.succ)) (.var (Fin.succ 0)))))).rename (liftRen Fin.succ))
    (.var 0)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hs')))) ?_ ?_
  · exact apc1_leTrans (t₂ := (s0Term a).rename Fin.succ)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hle')))) List.mem_cons_self
  · rw [bussForm_rename_liftRen_substOne_var]
    refine .implL (.negR ?_) (.exBL ?_)
    · -- `y < b` follows from `y < 2a ≤ b`.
      refine fullS12Ax_negL_mem (φ := .le ((s0Term a).rename Fin.succ) (.var 0))
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      exact apc1_leTrans (t₂ := b.rename Fin.succ)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hle')))))
        List.mem_cons_self List.mem_cons_self
    · -- A preimage `x < a` with `g(x) = y` contradicts the universal half of `dWPHP`.
      refine fullS12Ax_conjL_mem
        (φ := ltForm (.var 0) (((a.rename Fin.succ).rename Fin.succ)))
        (ψ := .eq (g.rename (liftRen Fin.succ)) (.var (Fin.succ 0)))
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      refine fullS12Ax_allBL_mem (t := (a.rename Fin.succ).rename Fin.succ)
        (φ := (dwphpInner a g).rename (liftRen Fin.succ)) (.var 0)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_map_of_mem
            (f := fun x : BussForm (ctx + 1) => x.rename Fin.succ)
            (List.mem_cons_of_mem _ List.mem_cons_self))))))
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self) ?_
      rw [bussForm_rename_liftRen_substOne_var]
      exact fullS12Ax_implL_mem
        (φ := ltForm (.var 0) ((a.rename Fin.succ).rename Fin.succ))
        (ψ := .neg (.eq (g.rename (liftRen Fin.succ)) (.var (Fin.succ 0))))
        List.mem_cons_self
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        (fullS12Ax_negL_mem (φ := .eq (g.rename (liftRen Fin.succ)) (.var (Fin.succ 0)))
          List.mem_cons_self
          (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self))) List.mem_cons_self))

/-- **Classical duality between surjectivity and `dWPHP` (pure logic).** In the bounded sequent
calculus, for every `PV₁` term `f` either `f` maps `[0, a)` onto `[0, b)` or `f` has a dual weak
pigeonhole witness below `b`: the sequent `⊢ surjForm a b f, dwphpBody a b f` is derivable without
any non-logical axiom. -/
theorem fullS12Ax_surj_or_dwphp {Ax : ∀ ctx : Nat, BussForm ctx → Prop}
    (a b : PV1Term false ctx) (f : PV1Term false (ctx + 1))
    (hs : surjForm a b f ∈ Δ) (hd : dwphpBody a b f ∈ Δ) : FullS12ProofAx Ax Γ Δ := by
  refine fullS12Ax_absorbR hs (.allBR (.implR ?_))
  have hd' : (dwphpBody a b f).rename Fin.succ ∈
      (BussForm.exB (a.rename Fin.succ)
        (.conj (ltForm (.var 0) ((a.rename Fin.succ).rename Fin.succ))
          (.eq (f.rename (liftRen Fin.succ)) (.var (Fin.succ 0))))) ::
        Δ.map (fun x => x.rename Fin.succ) :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x : BussForm ctx => x.rename Fin.succ) hd)
  refine fullS12Ax_exBR_mem (t := b.rename Fin.succ)
    (φ := (dwphpMatrix a b f).rename (liftRen Fin.succ)) (.var 0) hd'
    (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) ?_
  rw [bussForm_rename_liftRen_substOne_var]
  refine .conjR (.ax List.mem_cons_self List.mem_cons_self) (.allBR (.implR (.negR ?_)))
  refine fullS12Ax_exBR_mem (t := (a.rename Fin.succ).rename Fin.succ)
    (φ := (BussForm.conj (ltForm (.var 0) ((a.rename Fin.succ).rename Fin.succ))
      (.eq (f.rename (liftRen Fin.succ)) (.var (Fin.succ 0)))).rename (liftRen Fin.succ))
    (.var 0)
    (List.mem_map_of_mem (f := fun x : BussForm (ctx + 1) => x.rename Fin.succ)
      List.mem_cons_self)
    (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self) ?_
  rw [bussForm_rename_liftRen_substOne_var]
  exact .conjR (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    (.ax List.mem_cons_self List.mem_cons_self)

/-- **Syntactic reduction rule for `dWPHP` (the amplification schema inside `APC₁`).** To derive
`dWPHP` for a `PV₁` term `f : [0, a) → [0, b)` it suffices to derive, in `APC₁`, that surjectivity
of `f` would make some `PV₁` term `F : [0, A) → [0, 2A)` surjective: from a derivation of
`surjForm a b f ⊢ surjForm A 2A F` and `A ≠ 0`, `APC₁` derives `dwphpBody a b f`. Jeřábek's
amplification lemmas are instances of this rule in which `F` is the iterated or product map built
from `f` (constructed over `ℕ` as `iterStretch` and `prodStretch` in Section 3). -/
theorem apc1_dwphp_of_surjectivity_reduction (a b : PV1Term false ctx)
    (f : PV1Term false (ctx + 1)) (A : PV1Term false ctx) (F : PV1Term false (ctx + 1))
    (hne : .neg (.eq A zeroTerm) ∈ Γ)
    (π : APC1Proof (surjForm a b f :: Γ) (surjForm A (s0Term A) F :: Δ))
    (hgoal : dwphpBody a b f ∈ Δ) : APC1Proof Γ Δ :=
  .cut (surjForm a b f)
    (fullS12Ax_surj_or_dwphp a b f List.mem_cons_self (List.mem_cons_of_mem _ hgoal))
    (.cut (surjForm A (s0Term A) F) π
      (.cut (.le (s0Term A) (s0Term A)) (apc1_basic (.leRefl (s0Term A)) List.mem_cons_self)
        (apc1_refutes_surjection A (s0Term A) F
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hne)))
          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- `((t↑)↑).rename (liftRen (liftRen succ)) = ((t↑)↑)↑`. -/
theorem pv1Term_rename_succ_succ_liftRen_liftRen {b : Bool} {c : Nat} (t : PV1Term b c) :
    ((t.rename Fin.succ).rename Fin.succ).rename (liftRen (liftRen Fin.succ)) =
      ((t.rename Fin.succ).rename Fin.succ).rename Fin.succ := by
  rw [pv1Term_rename_comp, pv1Term_rename_comp, pv1Term_rename_comp, pv1Term_rename_comp]
  rfl

/-- Inner matrix of a cover certificate in context `[x, z, params]`: `x < a ∧ g₁(x) = z`. -/
def coverInner (a : PV1Term false ctx) (g₁ : PV1Term false (ctx + 1)) : BussForm (ctx + 2) :=
  .conj (ltForm (.var 0) ((a.rename Fin.succ).rename Fin.succ))
    (.eq (g₁.rename (liftRen Fin.succ)) (.var (Fin.succ 0)))

/-- Matrix of a cover certificate in context `[z, params]`: `φ(z) → ∃ x ≤ a, (x < a ∧ g₁(x) = z)`. -/
def coverMatrix (a : PV1Term false ctx) (φ : BussForm (ctx + 1)) (g₁ : PV1Term false (ctx + 1)) :
    BussForm (ctx + 1) :=
  .impl φ (.exB (a.rename Fin.succ) (coverInner a g₁))

/-- **Cover certificate (upper-bound certificate).** The `PV₁` term `g₁` enumerates the bounded set
`X = {z ≤ B : φ(z)}` from the interval `[0, a)`: `∀ z ≤ B, (φ(z) → ∃ x ≤ a, (x < a ∧ g₁(x) = z))`.
It certifies `|X| ≤ a`. -/
def coverForm (a B : PV1Term false ctx) (φ : BussForm (ctx + 1)) (g₁ : PV1Term false (ctx + 1)) :
    BussForm ctx :=
  .allB B (coverMatrix a φ g₁)

/-- Inner matrix of an onto certificate in context `[z, y, params]`: `φ(z) ∧ g₂(z) = y`. -/
def ontoInner (φ : BussForm (ctx + 1)) (g₂ : PV1Term false (ctx + 1)) : BussForm (ctx + 2) :=
  .conj (φ.rename (liftRen Fin.succ)) (.eq (g₂.rename (liftRen Fin.succ)) (.var (Fin.succ 0)))

/-- Matrix of an onto certificate in context `[y, params]`:
`y < b → ∃ z ≤ B, (φ(z) ∧ g₂(z) = y)`. -/
def ontoMatrix (b B : PV1Term false ctx) (φ : BussForm (ctx + 1)) (g₂ : PV1Term false (ctx + 1)) :
    BussForm (ctx + 1) :=
  .impl (ltForm (.var 0) (b.rename Fin.succ)) (.exB (B.rename Fin.succ) (ontoInner φ g₂))

/-- **Onto certificate (lower-bound certificate).** The `PV₁` term `g₂` maps the bounded set
`X = {z ≤ B : φ(z)}` onto the interval `[0, b)`: `∀ y ≤ b, (y < b → ∃ z ≤ B, (φ(z) ∧ g₂(z) = y))`.
It certifies `b ≤ |X|`. -/
def ontoForm (b B : PV1Term false ctx) (φ : BussForm (ctx + 1)) (g₂ : PV1Term false (ctx + 1)) :
    BussForm ctx :=
  .allB b (ontoMatrix b B φ g₂)

/-- Substituting `z` into the hole of the shifted counter recovers the shifted counter term. -/
theorem sandwich_subst_var (g₂ : PV1Term false (ctx + 1)) :
    (g₂.rename (liftRen (fun i : Fin ctx => i.succ.succ.succ))).subst
        (substOne (PV1Term.var (Fin.succ 0))) =
      (g₂.rename (liftRen Fin.succ)).rename Fin.succ := by
  rw [pv1Term_subst_rename, pv1Term_rename_comp, ← pv1Term_subst_of_rename]
  congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Substituting the shifted enumerator into the hole of the shifted counter yields the shifted
composite term `g₂(g₁(x))`. -/
theorem sandwich_subst_comp (g₁ g₂ : PV1Term false (ctx + 1)) :
    (g₂.rename (liftRen (fun i : Fin ctx => i.succ.succ.succ))).subst
        (substOne ((g₁.rename (liftRen Fin.succ)).rename (liftRen (liftRen Fin.succ)))) =
      ((g₂.subst (substZeroInPlace g₁)).rename (liftRen Fin.succ)).rename (liftRen Fin.succ) := by
  refine (pv1Term_subst_rename _ _ g₂).trans (Eq.trans ?_
    ((pv1Term_rename_comp _ _ _).trans (pv1Term_rename_subst _ _ g₂)).symm)
  congr 1; funext i
  cases i using Fin.cases with
  | zero =>
      show (g₁.rename (liftRen Fin.succ)).rename (liftRen (liftRen Fin.succ)) = g₁.rename _
      refine (pv1Term_rename_comp _ _ g₁).trans ?_
      congr 1; funext j; cases j using Fin.cases <;> rfl
  | succ j => rfl

/-- **`APC₁` proves consistency of surjection-certified counting (syntactic derivation).**
Let `X = {z ≤ B : φ(z)}` be any set defined by a bounded formula `φ`. If a `PV₁` term `g₁`
enumerates `X` from `[0, a)` (certifying `|X| ≤ a`) and a `PV₁` term `g₂` maps `X` onto `[0, b)`
(certifying `b ≤ |X|`), then `APC₁` refutes `2a ≤ b`: from `a ≠ 0`, `2a ≤ b`, and both
certificates, every sequent is derivable. The derivation applies the `dWPHP` axiom to the composite
term `g₂(g₁(x))`, pulls its witness `y < 2a ≤ b` back through the onto certificate to some
`z ∈ X` and through the cover certificate to some `x < a`, and concludes `g₂(g₁(x)) = y` by
equality substitution, contradicting the universal half of `dWPHP`. This is the exact-certificate
case of Jeřábek's consistency lemma for approximate counting, carried out inside the calculus. -/
theorem apc1_counting_sandwich (a b B : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (g₁ g₂ : PV1Term false (ctx + 1))
    (hne : .neg (.eq a zeroTerm) ∈ Γ) (hle : .le (s0Term a) b ∈ Γ)
    (hcov : coverForm a B φ g₁ ∈ Γ) (hon : ontoForm b B φ g₂ ∈ Γ) : APC1Proof Γ Δ := by
  refine apc1_dwphp_elim a (g₂.subst (substZeroInPlace g₁)) hne (.exBL ?_)
  have hle' : BussForm.le ((s0Term a).rename Fin.succ) (b.rename Fin.succ) ∈
      Γ.map (fun x => x.rename Fin.succ) :=
    List.mem_map_of_mem (f := fun x : BussForm ctx => x.rename Fin.succ) hle
  have hcov' : (coverForm a B φ g₁).rename Fin.succ ∈ Γ.map (fun x => x.rename Fin.succ) :=
    List.mem_map_of_mem (f := fun x : BussForm ctx => x.rename Fin.succ) hcov
  have hon' : (ontoForm b B φ g₂).rename Fin.succ ∈ Γ.map (fun x => x.rename Fin.succ) :=
    List.mem_map_of_mem (f := fun x : BussForm ctx => x.rename Fin.succ) hon
  -- Step 1: open the dWPHP matrix.
  refine fullS12Ax_conjL_mem (φ := ltForm (.var 0) ((s0Term a).rename Fin.succ))
    (ψ := .allB (a.rename Fin.succ) (dwphpInner a (g₂.subst (substZeroInPlace g₁))))
    (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  -- Step 2: instantiate the onto certificate at `y`.
  refine fullS12Ax_allBL_mem (t := b.rename Fin.succ)
    (φ := (ontoMatrix b B φ g₂).rename (liftRen Fin.succ)) (.var 0)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hon')))) ?_ ?_
  · exact apc1_leTrans (t₂ := (s0Term a).rename Fin.succ)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hle')))) List.mem_cons_self
  · rw [bussForm_rename_liftRen_substOne_var]
    refine .implL (.negR ?_) (.exBL ?_)
    · refine fullS12Ax_negL_mem (φ := .le ((s0Term a).rename Fin.succ) (.var 0))
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      exact apc1_leTrans (t₂ := b.rename Fin.succ)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hle')))))
        List.mem_cons_self List.mem_cons_self
    · -- ctx + 2 : [z, y, params]
      refine fullS12Ax_conjL_mem (φ := φ.rename (liftRen Fin.succ))
        (ψ := .eq (g₂.rename (liftRen Fin.succ)) (.var (Fin.succ 0)))
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      refine fullS12Ax_allBL_mem (t := (B.rename Fin.succ).rename Fin.succ)
        (φ := ((coverMatrix a φ g₁).rename (liftRen Fin.succ)).rename (liftRen Fin.succ))
        (.var 0)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_map_of_mem
            (f := fun x : BussForm (ctx + 1) => x.rename Fin.succ)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ hcov')))))))))
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self) ?_
      rw [bussForm_rename_liftRen_substOne_var]
      refine .implL (.ax List.mem_cons_self List.mem_cons_self) (.exBL ?_)
      -- ctx + 3 : [x, z, y, params]
      refine fullS12Ax_conjL_mem
        (φ := ltForm (.var 0)
          (((a.rename Fin.succ).rename Fin.succ).rename (liftRen (liftRen Fin.succ))))
        (ψ := .eq ((g₁.rename (liftRen Fin.succ)).rename (liftRen (liftRen Fin.succ)))
          (.var (Fin.succ 0)))
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      have hB : ((a.rename Fin.succ).rename (liftRen Fin.succ)).rename Fin.succ =
          ((a.rename Fin.succ).rename Fin.succ).rename Fin.succ :=
        congrArg (PV1Term.rename Fin.succ) (pv1Term_rename_succ_liftRen a)
      have hA : ((a.rename Fin.succ).rename Fin.succ).rename (liftRen (liftRen Fin.succ)) =
          ((a.rename Fin.succ).rename Fin.succ).rename (liftRen Fin.succ) :=
        (pv1Term_rename_succ_succ_liftRen_liftRen a).trans
          (pv1Term_rename_succ_liftRen (a.rename Fin.succ)).symm
      -- Instantiate the universal half of `dWPHP` at the enumerator preimage `x`.
      refine fullS12Ax_allBL_mem
        (t := ((a.rename Fin.succ).rename Fin.succ).rename Fin.succ)
        (φ := ((dwphpInner a (g₂.subst (substZeroInPlace g₁))).rename (liftRen Fin.succ)).rename
          (liftRen Fin.succ))
        (.var 0)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_map_of_mem
            (f := fun x : BussForm (ctx + 2) => x.rename Fin.succ)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_map_of_mem
                (f := fun x : BussForm (ctx + 1) => x.rename Fin.succ)
                (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (by rw [hB]; exact List.mem_cons_self)) ?_
      rw [bussForm_rename_liftRen_substOne_var]
      refine fullS12Ax_implL_mem
        (φ := ltForm (.var 0) (((a.rename Fin.succ).rename Fin.succ).rename (liftRen Fin.succ)))
        (ψ := .neg (.eq (((g₂.subst (substZeroInPlace g₁)).rename (liftRen Fin.succ)).rename
          (liftRen Fin.succ)) (.var (Fin.succ (Fin.succ 0)))))
        List.mem_cons_self
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [hA]; exact List.mem_cons_self))
        ?_
      refine fullS12Ax_negL_mem
        (φ := .eq (((g₂.subst (substZeroInPlace g₁)).rename (liftRen Fin.succ)).rename
          (liftRen Fin.succ)) (.var (Fin.succ (Fin.succ 0))))
        List.mem_cons_self ?_
      -- Equality substitution: `g₁(x) = z` and `g₂(z) = y` give `g₂(g₁(x)) = y`.
      have key := (fullS12_eqSubst_any (Ax := APC1Ax)
        (BussForm.eq (g₂.rename (liftRen (fun i : Fin ctx => i.succ.succ.succ)))
          (.var (Fin.succ (Fin.succ (Fin.succ 0)))))
        ((g₁.rename (liftRen Fin.succ)).rename (liftRen (liftRen Fin.succ)))
        (.var (Fin.succ 0))).2
      have key' : FullS12ProofAx APC1Ax
          [.eq ((g₁.rename (liftRen Fin.succ)).rename (liftRen (liftRen Fin.succ)))
              (.var (Fin.succ 0)),
            .eq ((g₂.rename (liftRen Fin.succ)).rename Fin.succ) (.var (Fin.succ (Fin.succ 0)))]
          [.eq (((g₂.subst (substZeroInPlace g₁)).rename (liftRen Fin.succ)).rename
            (liftRen Fin.succ)) (.var (Fin.succ (Fin.succ 0)))] := by
        rw [← sandwich_subst_var g₂, ← sandwich_subst_comp g₁ g₂]
        exact key
      refine .weaken (fun γ hγ => ?_) (fun δ hδ => ?_) key'
      · rcases List.mem_cons.mp hγ with rfl | hγ'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self))
        · obtain rfl := List.mem_singleton.mp hγ'
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map_of_mem (f := fun x : BussForm (ctx + 2) => x.rename Fin.succ)
                (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      · obtain rfl := List.mem_singleton.mp hδ
        exact List.mem_cons_self

/-- Evaluating a formula renamed under one binder ignores the skipped variable. -/
theorem sat_rename_liftRen_succ (ρ : Fin ctx → Nat) (z y : Nat) (φ : BussForm (ctx + 1)) :
    Sat (consEnv z (consEnv y ρ)) (φ.rename (liftRen Fin.succ)) ↔ Sat (consEnv z ρ) φ := by
  have henv : (fun i => consEnv z (consEnv y ρ) (liftRen Fin.succ i)) = consEnv z ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [sat_rename, henv]

/-- **Standard-model reading of `surjForm`:** the term `g` maps `[0, a)` onto `[0, b)`. -/
theorem sat_surjForm_iff (ρ : Fin ctx → Nat) (a b : PV1Term false ctx)
    (g : PV1Term false (ctx + 1)) :
    Sat ρ (surjForm a b g) ↔
      MapsOnto (fun x => evalTermPure (consEnv x ρ) g) (evalTermPure ρ a) (evalTermPure ρ b) := by
  show (∀ y, y ≤ evalTermPure ρ b → ¬ evalTermPure (consEnv y ρ) (b.rename Fin.succ) ≤ y →
      ∃ x, x ≤ evalTermPure (consEnv y ρ) (a.rename Fin.succ) ∧
        (¬ evalTermPure (consEnv x (consEnv y ρ)) ((a.rename Fin.succ).rename Fin.succ) ≤ x ∧
          evalTermPure (consEnv x (consEnv y ρ)) (g.rename (liftRen Fin.succ)) = y)) ↔ _
  simp only [evalTermPure_rename_succ, evalTermPure_rename_liftRen_succ]
  constructor
  · intro h y hy
    obtain ⟨x, _, hx, hgx⟩ := h y (Nat.le_of_lt hy) (by omega)
    exact ⟨x, by omega, hgx⟩
  · intro h y _ hy
    obtain ⟨x, hx, hgx⟩ := h y (by omega)
    exact ⟨x, by omega, by omega, hgx⟩

/-- **Standard-model reading of `coverForm`:** every `z ≤ B` satisfying `φ` is `g₁(x)` for some
`x < a`. -/
theorem sat_coverForm_iff (ρ : Fin ctx → Nat) (a B : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (g₁ : PV1Term false (ctx + 1)) :
    Sat ρ (coverForm a B φ g₁) ↔
      ∀ z, z ≤ evalTermPure ρ B → Sat (consEnv z ρ) φ →
        ∃ x, x < evalTermPure ρ a ∧ evalTermPure (consEnv x ρ) g₁ = z := by
  show (∀ z, z ≤ evalTermPure ρ B → Sat (consEnv z ρ) φ →
      ∃ x, x ≤ evalTermPure (consEnv z ρ) (a.rename Fin.succ) ∧
        (¬ evalTermPure (consEnv x (consEnv z ρ)) ((a.rename Fin.succ).rename Fin.succ) ≤ x ∧
          evalTermPure (consEnv x (consEnv z ρ)) (g₁.rename (liftRen Fin.succ)) = z)) ↔ _
  simp only [evalTermPure_rename_succ, evalTermPure_rename_liftRen_succ]
  constructor
  · intro h z hz hφ
    obtain ⟨x, _, hx, hgx⟩ := h z hz hφ
    exact ⟨x, by omega, hgx⟩
  · intro h z hz hφ
    obtain ⟨x, hx, hgx⟩ := h z hz hφ
    exact ⟨x, by omega, by omega, hgx⟩

/-- **Standard-model reading of `ontoForm`:** every `y < b` is `g₂(z)` for some `z ≤ B`
satisfying `φ`. -/
theorem sat_ontoForm_iff (ρ : Fin ctx → Nat) (b B : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (g₂ : PV1Term false (ctx + 1)) :
    Sat ρ (ontoForm b B φ g₂) ↔
      ∀ y, y < evalTermPure ρ b →
        ∃ z, z ≤ evalTermPure ρ B ∧ Sat (consEnv z ρ) φ ∧ evalTermPure (consEnv z ρ) g₂ = y := by
  show (∀ y, y ≤ evalTermPure ρ b → ¬ evalTermPure (consEnv y ρ) (b.rename Fin.succ) ≤ y →
      ∃ z, z ≤ evalTermPure (consEnv y ρ) (B.rename Fin.succ) ∧
        (Sat (consEnv z (consEnv y ρ)) (φ.rename (liftRen Fin.succ)) ∧
          evalTermPure (consEnv z (consEnv y ρ)) (g₂.rename (liftRen Fin.succ)) = y)) ↔ _
  simp only [evalTermPure_rename_succ, evalTermPure_rename_liftRen_succ, sat_rename_liftRen_succ]
  constructor
  · intro h y hy
    exact h y (Nat.le_of_lt hy) (by omega)
  · intro h y _ hy
    exact h y (by omega)

end APC1Derivations

/-! ## Section 3: Jeřábek's `dWPHP` Amplification — Explicit Iteration and Product Maps -/

/-- Choice-free quotient bound: `y < n * k` implies `y / n < k`. -/
theorem div_lt_of_lt_mul_cf {y n k : Nat} (h : y < n * k) : y / n < k :=
  Nat.lt_of_not_le fun hk =>
    absurd (Nat.le_trans (Nat.mul_le_mul_left n hk) (Nat.mul_div_le y n)) (Nat.not_le_of_lt h)

/-- Choice-free digit decomposition: for `r < v`, `(q * v + r) / v = q` and `(q * v + r) % v = r`. -/
theorem mul_add_div_mod_cf {q v r : Nat} (hr : r < v) :
    (q * v + r) / v = q ∧ (q * v + r) % v = r := by
  have hv : 0 < v := by omega
  constructor
  · rw [Nat.mul_comm q v, Nat.mul_add_div hv, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_comm q v, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- **Iterated stretch.** From `g : [0, a) → [0, 2a)`, the map `iterStretch g a m : [0, a) → [0, 2ᵐ·a)`
applies `g` to the low block of its running value `m` times: writing the current value as
`z = q · a + r` with `r < a`, one step produces `q · 2a + g(r)`. For `m` bounded by a length
(`m ≤ |a|`) this is a polynomial-time iteration of `g`. -/
def iterStretch (g : Nat → Nat) (a : Nat) : Nat → Nat → Nat
  | 0, x => x
  | m + 1, x => iterStretch g a m x / a * (2 * a) + g (iterStretch g a m x % a)

/-- **Jeřábek's iteration lemma (explicit form).** If `g` maps `[0, a)` onto `[0, 2a)`, then
`iterStretch g a m` maps `[0, a)` onto `[0, 2ᵐ · a)`. -/
theorem mapsOnto_iterStretch {g : Nat → Nat} {a : Nat} (hg : MapsOnto g a (2 * a)) :
    ∀ m : Nat, MapsOnto (iterStretch g a m) a (2 ^ m * a)
  | 0 => fun y hy => ⟨y, by rwa [Nat.pow_zero, Nat.one_mul] at hy, rfl⟩
  | m + 1 => fun y hy => by
      have ha : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h0 | h
        · subst h0; rw [Nat.mul_zero] at hy; exact absurd hy (Nat.not_lt_zero _)
        · exact h
      obtain ⟨x', hx', hgx'⟩ := hg (y % (2 * a)) (Nat.mod_lt _ (by omega))
      have hq : y / (2 * a) < 2 ^ m := by
        apply div_lt_of_lt_mul_cf
        calc y < 2 ^ (m + 1) * a := hy
          _ = 2 * a * 2 ^ m := by ring
      have hz : y / (2 * a) * a + x' < 2 ^ m * a := by
        calc y / (2 * a) * a + x' < y / (2 * a) * a + a := by omega
          _ = (y / (2 * a) + 1) * a := by ring
          _ ≤ 2 ^ m * a := Nat.mul_le_mul_right a hq
      obtain ⟨x, hx, hix⟩ := mapsOnto_iterStretch hg m _ hz
      refine ⟨x, hx, ?_⟩
      show iterStretch g a m x / a * (2 * a) + g (iterStretch g a m x % a) = y
      have h1 : (y / (2 * a) * a + x') / a = y / (2 * a) := by
        rw [Nat.mul_comm (y / (2 * a)) a, Nat.mul_add_div ha, Nat.div_eq_of_lt hx', Nat.add_zero]
      have h2 : (y / (2 * a) * a + x') % a = x' := by
        rw [Nat.mul_comm (y / (2 * a)) a, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
      rw [hix, h1, h2, hgx', Nat.mul_comm (y / (2 * a)) (2 * a)]
      exact Nat.div_add_mod y (2 * a)

/-- **`dWPHP(a → 2a)` versus `dWPHP(a → a²)`.** If `g` maps `[0, a)` onto `[0, 2a)`, then `|a|`
iterations of `g` map `[0, a)` onto `[0, a²)`. -/
theorem mapsOnto_iterStretch_square {g : Nat → Nat} {a : Nat} (hg : MapsOnto g a (2 * a)) :
    MapsOnto (iterStretch g a (bitLen a)) a (a * a) :=
  (mapsOnto_iterStretch hg (bitLen a)).mono_right
    (Nat.mul_le_mul_right a (Nat.le_of_lt (lt_two_pow_bitLen a)))

/-- **Product stretch.** From `f : [0, a) → [0, b)`, the map `prodStretch f a b k : [0, aᵏ) → [0, bᵏ)`
applies `f` to each of the `k` base-`a` digits of its input and reassembles the results as base-`b`
digits. -/
def prodStretch (f : Nat → Nat) (a b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => prodStretch f a b k (x / a) * b + f (x % a)

/-- If `f` maps `[0, a)` onto `[0, b)`, then its `k`-fold product maps `[0, aᵏ)` onto `[0, bᵏ)`. -/
theorem mapsOnto_prodStretch {f : Nat → Nat} {a b : Nat} (hf : MapsOnto f a b) :
    ∀ k : Nat, MapsOnto (prodStretch f a b k) (a ^ k) (b ^ k)
  | 0 => fun y hy =>
      ⟨0, by rw [Nat.pow_zero]; exact Nat.one_pos, by
        rw [Nat.pow_zero] at hy
        show 0 = y
        omega⟩
  | k + 1 => fun y hy => by
      have hb : 0 < b := by
        rcases Nat.eq_zero_or_pos b with h0 | h
        · subst h0; rw [Nat.pow_succ, Nat.mul_zero] at hy; exact absurd hy (Nat.not_lt_zero _)
        · exact h
      obtain ⟨x₂, hx₂, hfx₂⟩ := hf (y % b) (Nat.mod_lt _ hb)
      have ha : 0 < a := by omega
      have hq : y / b < b ^ k := by
        apply div_lt_of_lt_mul_cf
        calc y < b ^ (k + 1) := hy
          _ = b * b ^ k := by ring
      obtain ⟨x₁, hx₁, hpx₁⟩ := mapsOnto_prodStretch hf k _ hq
      refine ⟨x₁ * a + x₂, ?_, ?_⟩
      · calc x₁ * a + x₂ < x₁ * a + a := by omega
          _ = (x₁ + 1) * a := by ring
          _ ≤ a ^ k * a := Nat.mul_le_mul_right a hx₁
          _ = a ^ (k + 1) := by ring
      · show prodStretch f a b k ((x₁ * a + x₂) / a) * b + f ((x₁ * a + x₂) % a) = y
        have h1 : (x₁ * a + x₂) / a = x₁ := by
          rw [Nat.mul_comm x₁ a, Nat.mul_add_div ha, Nat.div_eq_of_lt hx₂, Nat.add_zero]
        have h2 : (x₁ * a + x₂) % a = x₂ := by
          rw [Nat.mul_comm x₁ a, Nat.mul_add_mod, Nat.mod_eq_of_lt hx₂]
        rw [h1, h2, hpx₁, hfx₂, Nat.mul_comm (y / b) b]
        exact Nat.div_add_mod y b

/-- **Explicit inverse of the iterated stretch.** From a candidate retraction `u : [0, 2a) → [0, a)`
for `g`, the map `iterRetract u a m : [0, 2ᵐ · a) → [0, a)` peels off one doubling layer at a time:
it replaces the low block `r = y % 2a` of `y = q · 2a + r` by `u(r)` and recurses on `q · a + u(r)`. -/
def iterRetract (u : Nat → Nat) (a : Nat) : Nat → Nat → Nat
  | 0, y => y
  | m + 1, y => iterRetract u a m (y / (2 * a) * a + u (y % (2 * a)))

/-- **Iteration lemma in retraction form (`[propext, Quot.sound]`).** If `u` is a retraction for
`g` on `[0, 2a)` (so `u(y) < a` and `g(u(y)) = y` for all `y < 2a`), then `iterRetract u a m` is a
retraction for `iterStretch g a m` on `[0, 2ᵐ · a)`. Both maps are explicit iterations of `g` and
`u`, so the amplified retraction pair is computed uniformly from the original one. -/
theorem retraction_iterStretch {g u : Nat → Nat} {a : Nat}
    (h : ∀ y, y < 2 * a → u y < a ∧ g (u y) = y) :
    ∀ (m y : Nat), y < 2 ^ m * a →
      iterRetract u a m y < a ∧ iterStretch g a m (iterRetract u a m y) = y
  | 0, y, hy => ⟨by rwa [Nat.pow_zero, Nat.one_mul] at hy, rfl⟩
  | m + 1, y, hy => by
      have ha : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h0 | hpos
        · subst h0; rw [Nat.mul_zero] at hy; exact absurd hy (Nat.not_lt_zero _)
        · exact hpos
      obtain ⟨hur, hgur⟩ := h (y % (2 * a)) (Nat.mod_lt _ (by omega))
      have hq : y / (2 * a) < 2 ^ m := by
        apply div_lt_of_lt_mul_cf
        calc y < 2 ^ (m + 1) * a := hy
          _ = 2 * a * 2 ^ m := by ring
      have hz : y / (2 * a) * a + u (y % (2 * a)) < 2 ^ m * a := by
        calc y / (2 * a) * a + u (y % (2 * a)) < y / (2 * a) * a + a := by omega
          _ = (y / (2 * a) + 1) * a := by ring
          _ ≤ 2 ^ m * a := Nat.mul_le_mul_right a hq
      obtain ⟨hlt, hinv⟩ := retraction_iterStretch h m _ hz
      refine ⟨hlt, ?_⟩
      show iterStretch g a m (iterRetract u a m (y / (2 * a) * a + u (y % (2 * a)))) / a * (2 * a) +
        g (iterStretch g a m (iterRetract u a m (y / (2 * a) * a + u (y % (2 * a)))) % a) = y
      obtain ⟨hd, hm⟩ := mul_add_div_mod_cf (q := y / (2 * a)) hur
      rw [hinv, hd, hm, hgur, Nat.mul_comm (y / (2 * a)) (2 * a)]
      exact Nat.div_add_mod y (2 * a)

/-- **Failure localization for the iterated retraction pair.** If the amplified pair
`(iterStretch g a m, iterRetract u a m)` fails at some `y < 2ᵐ · a`, then the original pair
`(g, u)` fails at some `r < 2a`. This is the search-problem reduction behind the iteration lemma:
a solution of the amplified retraction weak pigeonhole instance yields a solution of the original
one. -/
theorem retraction_failure_of_iterated_failure {g u : Nat → Nat} {a m y : Nat}
    (hy : y < 2 ^ m * a)
    (hfail : ¬ (iterRetract u a m y < a ∧ iterStretch g a m (iterRetract u a m y) = y)) :
    ∃ r, r < 2 * a ∧ ¬ (u r < a ∧ g (u r) = r) :=
  Decidable.byContradiction fun hne =>
    hfail (retraction_iterStretch (fun r hr =>
      Decidable.byContradiction fun hnr => hne ⟨r, hr, hnr⟩) m y hy)

/-- **Explicit inverse of the product stretch.** From a candidate retraction `u : [0, b) → [0, a)`
for `f`, the map `prodRetract u a b k : [0, bᵏ) → [0, aᵏ)` applies `u` to each base-`b` digit and
reassembles the results as base-`a` digits. -/
def prodRetract (u : Nat → Nat) (a b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, y => prodRetract u a b k (y / b) * a + u (y % b)

/-- **Product amplification in retraction form (`[propext, Quot.sound]`).** If `u` is a retraction
for `f` on `[0, b)`, then `prodRetract u a b k` is a retraction for `prodStretch f a b k` on
`[0, bᵏ)`. -/
theorem retraction_prodStretch {f u : Nat → Nat} {a b : Nat}
    (h : ∀ y, y < b → u y < a ∧ f (u y) = y) :
    ∀ (k y : Nat), y < b ^ k →
      prodRetract u a b k y < a ^ k ∧ prodStretch f a b k (prodRetract u a b k y) = y
  | 0, y, hy => by
      rw [Nat.pow_zero] at hy
      refine ⟨by rw [Nat.pow_zero]; exact Nat.one_pos, ?_⟩
      show 0 = y
      omega
  | k + 1, y, hy => by
      have hb : 0 < b := by
        rcases Nat.eq_zero_or_pos b with h0 | hpos
        · subst h0; rw [Nat.pow_succ, Nat.mul_zero] at hy; exact absurd hy (Nat.not_lt_zero _)
        · exact hpos
      obtain ⟨hur, hfur⟩ := h (y % b) (Nat.mod_lt _ hb)
      have hq : y / b < b ^ k := by
        apply div_lt_of_lt_mul_cf
        calc y < b ^ (k + 1) := hy
          _ = b * b ^ k := by ring
      obtain ⟨hlt, hinv⟩ := retraction_prodStretch h k _ hq
      constructor
      · calc prodRetract u a b k (y / b) * a + u (y % b)
            < prodRetract u a b k (y / b) * a + a := by omega
          _ = (prodRetract u a b k (y / b) + 1) * a := by ring
          _ ≤ a ^ k * a := Nat.mul_le_mul_right a hlt
          _ = a ^ (k + 1) := by ring
      · show prodStretch f a b k ((prodRetract u a b k (y / b) * a + u (y % b)) / a) * b +
          f ((prodRetract u a b k (y / b) * a + u (y % b)) % a) = y
        obtain ⟨hd, hm⟩ := mul_add_div_mod_cf (q := prodRetract u a b k (y / b)) hur
        rw [hd, hm, hinv, hfur, Nat.mul_comm (y / b) b]
        exact Nat.div_add_mod y b

/-- Bernoulli's inequality over `ℕ`: `n ^ (j + 1) + (j + 1) · n ^ j ≤ (n + 1) ^ (j + 1)`. -/
theorem pow_succ_add_le (n : Nat) : ∀ j : Nat, n ^ (j + 1) + (j + 1) * n ^ j ≤ (n + 1) ^ (j + 1)
  | 0 => by simp
  | j + 1 => by
      have ih := pow_succ_add_le n j
      have hexp : (n ^ (j + 1) + (j + 1) * n ^ j) * (n + 1) =
          n ^ (j + 2) + (j + 2) * n ^ (j + 1) + (j + 1) * n ^ j := by ring
      calc n ^ (j + 2) + (j + 2) * n ^ (j + 1)
          ≤ (n ^ (j + 1) + (j + 1) * n ^ j) * (n + 1) := by omega
        _ ≤ (n + 1) ^ (j + 1) * (n + 1) := Nat.mul_le_mul_right _ ih
        _ = (n + 1) ^ (j + 2) := by ring

/-- `(1 + 1/k) ^ k ≥ 2` in cross-multiplied form: `2 · kᵏ ≤ (k + 1)ᵏ` for `k ≥ 1`. -/
theorem two_mul_pow_self_le (k : Nat) (hk : 1 ≤ k) : 2 * k ^ k ≤ (k + 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := pow_succ_add_le (j + 1) j
  have e : (j + 1) * (j + 1) ^ j = (j + 1) ^ (j + 1) := by ring
  omega

/-- **Stretch amplification arithmetic.** If `b ≥ a · (1 + 1/k)` (that is, `(k + 1) · a ≤ k · b`)
with `k ≥ 1`, then `bᵏ ≥ 2 · aᵏ`. -/
theorem two_mul_pow_le_pow_of_stretch {a b k : Nat} (hk : 1 ≤ k) (h : (k + 1) * a ≤ k * b) :
    2 * a ^ k ≤ b ^ k := by
  have h1 : ((k + 1) * a) ^ k ≤ (k * b) ^ k := Nat.pow_le_pow_left h k
  rw [Nat.mul_pow, Nat.mul_pow] at h1
  have h2 : 2 * k ^ k * a ^ k ≤ (k + 1) ^ k * a ^ k :=
    Nat.mul_le_mul_right _ (two_mul_pow_self_le k hk)
  have h3 : k ^ k * (2 * a ^ k) ≤ k ^ k * b ^ k := by
    calc k ^ k * (2 * a ^ k) = 2 * k ^ k * a ^ k := by ring
      _ ≤ (k + 1) ^ k * a ^ k := h2
      _ ≤ k ^ k * b ^ k := h1
  exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by omega))

/-- **Inverse-polynomial stretch amplification (explicit form).** If `f` maps `[0, a)` onto `[0, b)`
with `b ≥ a · (1 + 1/k)`, then the `k`-fold product of `f` maps `[0, aᵏ)` onto `[0, 2 · aᵏ)`. -/
theorem mapsOnto_prodStretch_double {f : Nat → Nat} {a b k : Nat} (hk : 1 ≤ k)
    (h : (k + 1) * a ≤ k * b) (hf : MapsOnto f a b) :
    MapsOnto (prodStretch f a b k) (a ^ k) (2 * a ^ k) :=
  (mapsOnto_prodStretch hf k).mono_right (two_mul_pow_le_pow_of_stretch hk h)

/-- **Weak-to-strong `dWPHP` transfer along iteration.** A dual weak pigeonhole witness for the
iterated map with exponential stretch `a ↦ 2ᵐ · a` yields a witness for the original map with
stretch `a ↦ 2a`. -/
theorem dwphp_of_iterStretch_witness {g : Nat → Nat} {a m : Nat}
    (h : ∃ y, DWPHPWitness (iterStretch g a m) a (2 ^ m * a) y) :
    ∃ y, DWPHPWitness g a (2 * a) y :=
  witness_of_not_mapsOnto fun hg =>
    exists_witness_iff_not_mapsOnto.mp h (mapsOnto_iterStretch hg m)

/-- **Weak-to-strong `dWPHP` transfer along products.** A dual weak pigeonhole witness for the
`k`-fold product map with stretch `A ↦ 2A` (`A = aᵏ`) yields a witness for the original map with
inverse-polynomial stretch `a ↦ a · (1 + 1/k)`. -/
theorem dwphp_of_prodStretch_witness {f : Nat → Nat} {a b k : Nat} (hk : 1 ≤ k)
    (hst : (k + 1) * a ≤ k * b)
    (h : ∃ y, DWPHPWitness (prodStretch f a b k) (a ^ k) (2 * a ^ k) y) :
    ∃ y, DWPHPWitness f a b y :=
  witness_of_not_mapsOnto fun hf =>
    exists_witness_iff_not_mapsOnto.mp h (mapsOnto_prodStretch_double hk hst hf)

/-! ## Section 4: Jeřábek's Approximate Counting via Surjection Witnesses -/

section Counting

variable {α β γ : Type}

/-- `g` maps the finite set `S` onto the finite set `T`. -/
def OntoFin {σ τ : Type} (g : σ → τ) (S : Finset σ) (T : Finset τ) : Prop :=
  ∀ t ∈ T, ∃ s ∈ S, g s = t

/-- A surjection between finite sets bounds the cardinality of its target. -/
theorem OntoFin.card_le {σ τ : Type} [DecidableEq τ] {g : σ → τ} {S : Finset σ} {T : Finset τ}
    (h : OntoFin g S T) : T.card ≤ S.card :=
  le_trans (Finset.card_le_card (fun t ht => by
    obtain ⟨s, hs, rfl⟩ := h t ht
    exact Finset.mem_image_of_mem g hs)) Finset.card_image_le

/-- Conversely, any cardinality inequality `|T| ≤ |S|` is witnessed by some surjection of `S` onto
`T` (obtained from an injection of `T` into `S`). -/
theorem exists_ontoFin_of_card_le {σ τ : Type} [Inhabited τ] {S : Finset σ} {T : Finset τ}
    (h : T.card ≤ S.card) : ∃ g : σ → τ, OntoFin g S T := by
  classical
  have hcard : Fintype.card T ≤ Fintype.card S := by
    rw [Fintype.card_coe, Fintype.card_coe]; exact h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun s => if hs : ∃ t : T, (f t : σ) = s then (hs.choose : τ) else default,
    fun t ht => ?_⟩
  have hex : ∃ t' : T, (f t' : σ) = (f ⟨t, ht⟩ : σ) := ⟨⟨t, ht⟩, rfl⟩
  refine ⟨(f ⟨t, ht⟩ : σ), (f ⟨t, ht⟩).property, ?_⟩
  show (if hs : ∃ t' : T, (f t' : σ) = (f ⟨t, ht⟩ : σ) then (hs.choose : τ) else default) = t
  split
  · next hs => exact congrArg Subtype.val (f.injective (Subtype.ext hs.choose_spec))
  · next hn => exact absurd hex hn

/-- **Jeřábek counting certificate (explicit witness).** `CountLeBy X Y v e g` states that the map
`g` sends `v` copies of `Y` together with an error pool `[0, e)` onto `v` copies of `X`:
every pair `(x, i)` with `x ∈ X`, `i < v` is hit either from some `(y, j)` with `y ∈ Y`, `j < v`
or from some pool element `p < e`. Such a `g` certifies `|X| · v ≤ |Y| · v + e`. -/
def CountLeBy (X : Finset α) (Y : Finset β) (v e : Nat) (g : (β × Nat) ⊕ Nat → α × Nat) : Prop :=
  ∀ x ∈ X, ∀ i, i < v →
    (∃ y ∈ Y, ∃ j, j < v ∧ g (.inl (y, j)) = (x, i)) ∨ (∃ p, p < e ∧ g (.inr p) = (x, i))

/-- `X` is counted below `Y` with multiplicity `v` and error pool `e` by *some* surjection witness. -/
def CountLe (X : Finset α) (Y : Finset β) (v e : Nat) : Prop :=
  ∃ g : (β × Nat) ⊕ Nat → α × Nat, CountLeBy X Y v e g

/-- A counting certificate is a surjection between the corresponding finite sets. -/
theorem CountLeBy.ontoFin {X : Finset α} {Y : Finset β} {v e : Nat}
    {g : (β × Nat) ⊕ Nat → α × Nat} (h : CountLeBy X Y v e g) :
    OntoFin g ((Y ×ˢ Finset.range v).disjSum (Finset.range e)) (X ×ˢ Finset.range v) := by
  rintro ⟨x, i⟩ hxi
  obtain ⟨hx, hi⟩ := Finset.mem_product.mp hxi
  rcases h x hx i (Finset.mem_range.mp hi) with ⟨y, hy, j, hj, hg⟩ | ⟨p, hp, hg⟩
  · exact ⟨.inl (y, j), Finset.inl_mem_disjSum.mpr
      (Finset.mem_product.mpr ⟨hy, Finset.mem_range.mpr hj⟩), hg⟩
  · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_range.mpr hp), hg⟩

/-- **Exact-counting soundness of certificates.** Any certificate `CountLeBy X Y v e g` implies the
cardinality inequality `|X| · v ≤ |Y| · v + e`. -/
theorem CountLeBy.card_le [DecidableEq α] {X : Finset α} {Y : Finset β} {v e : Nat}
    {g : (β × Nat) ⊕ Nat → α × Nat} (h : CountLeBy X Y v e g) :
    X.card * v ≤ Y.card * v + e := by
  have hc := h.ontoFin.card_le
  rwa [Finset.card_product, Finset.card_range, Finset.card_disjSum, Finset.card_product,
    Finset.card_range, Finset.card_range] at hc

/-- Soundness of `CountLe` against exact `Finset.card`. -/
theorem CountLe.card_le [DecidableEq α] {X : Finset α} {Y : Finset β} {v e : Nat}
    (h : CountLe X Y v e) : X.card * v ≤ Y.card * v + e :=
  let ⟨_, hg⟩ := h; hg.card_le

/-- Completeness of `CountLe` in the standard model: every true inequality `|X| · v ≤ |Y| · v + e`
has a surjection witness. -/
theorem countLe_of_card_le [Inhabited α] {X : Finset α} {Y : Finset β} {v e : Nat}
    (h : X.card * v ≤ Y.card * v + e) : CountLe X Y v e := by
  have hc : (X ×ˢ Finset.range v).card ≤
      ((Y ×ˢ Finset.range v).disjSum (Finset.range e)).card := by
    rwa [Finset.card_product, Finset.card_range, Finset.card_disjSum, Finset.card_product,
      Finset.card_range, Finset.card_range]
  obtain ⟨g, hg⟩ := exists_ontoFin_of_card_le hc
  refine ⟨g, fun x hx i hi => ?_⟩
  obtain ⟨s, hs, hgs⟩ := hg (x, i) (Finset.mem_product.mpr ⟨hx, Finset.mem_range.mpr hi⟩)
  rcases s with ⟨y, j⟩ | p
  · obtain ⟨hy, hj⟩ := Finset.mem_product.mp (Finset.inl_mem_disjSum.mp hs)
    exact Or.inl ⟨y, hy, j, Finset.mem_range.mp hj, hgs⟩
  · exact Or.inr ⟨p, Finset.mem_range.mp (Finset.inr_mem_disjSum.mp hs), hgs⟩

/-- **Soundness and completeness of surjection certificates against exact counting.** -/
theorem countLe_iff [Inhabited α] [DecidableEq α] {X : Finset α} {Y : Finset β} {v e : Nat} :
    CountLe X Y v e ↔ X.card * v ≤ Y.card * v + e :=
  ⟨CountLe.card_le, countLe_of_card_le⟩

/-- Reflexivity certificate: the identity map counts `X` below itself with empty error pool. -/
theorem countLeBy_refl [Inhabited α] (X : Finset α) (v : Nat) :
    CountLeBy X X v 0 (Sum.elim id (fun p => (default, p))) :=
  fun x hx i hi => Or.inl ⟨x, hx, i, hi, rfl⟩

/-- **Explicit composition of counting certificates.** Given `g₁ : v₁ × Y ⊎ e₁ ↠ v₁ × X` and
`g₂ : v₂ × Z ⊎ e₂ ↠ v₂ × Y`, the composite sends `(v₁ · v₂) × Z ⊎ (e₂ · v₁ + e₁ · v₂)` onto
`(v₁ · v₂) × X`: multiplicity indices are split in mixed radix `(j / v₂, j % v₂)`, the pool is
split into a block `e₂ × v₁` (errors of `g₂`, replicated `v₁` times) followed by a block
`e₁ × v₂` (errors of `g₁`, replicated `v₂` times). -/
def countTransMap (g₁ : (β × Nat) ⊕ Nat → α × Nat) (g₂ : (γ × Nat) ⊕ Nat → β × Nat)
    (v₁ v₂ e₂ : Nat) : (γ × Nat) ⊕ Nat → α × Nat
  | .inl (z, j) =>
      ((g₁ (.inl ((g₂ (.inl (z, j % v₂))).1, j / v₂))).1,
        (g₁ (.inl ((g₂ (.inl (z, j % v₂))).1, j / v₂))).2 * v₂ + (g₂ (.inl (z, j % v₂))).2)
  | .inr q =>
      if q < e₂ * v₁ then
        ((g₁ (.inl ((g₂ (.inr (q / v₁))).1, q % v₁))).1,
          (g₁ (.inl ((g₂ (.inr (q / v₁))).1, q % v₁))).2 * v₂ + (g₂ (.inr (q / v₁))).2)
      else
        ((g₁ (.inr ((q - e₂ * v₁) / v₂))).1,
          (g₁ (.inr ((q - e₂ * v₁) / v₂))).2 * v₂ + (q - e₂ * v₁) % v₂)

/-- **Transitivity of counting certificates with explicit witness (`[propext, Quot.sound]`).**
Composing certificates multiplies multiplicities and accumulates error pools:
`X ≼ Y` with `(v₁, e₁)` and `Y ≼ Z` with `(v₂, e₂)` give `X ≼ Z` with
`(v₁ · v₂, e₂ · v₁ + e₁ · v₂)`, witnessed by `countTransMap`. -/
theorem CountLeBy.trans {X : Finset α} {Y : Finset β} {Z : Finset γ} {v₁ e₁ v₂ e₂ : Nat}
    {g₁ : (β × Nat) ⊕ Nat → α × Nat} {g₂ : (γ × Nat) ⊕ Nat → β × Nat}
    (h₁ : CountLeBy X Y v₁ e₁ g₁) (h₂ : CountLeBy Y Z v₂ e₂ g₂) :
    CountLeBy X Z (v₁ * v₂) (e₂ * v₁ + e₁ * v₂) (countTransMap g₁ g₂ v₁ v₂ e₂) := by
  intro x hx i hi
  have hv₂ : 0 < v₂ := by
    rcases Nat.eq_zero_or_pos v₂ with h0 | h
    · subst h0; rw [Nat.mul_zero] at hi; exact absurd hi (Nat.not_lt_zero _)
    · exact h
  have hi₁ : i / v₂ < v₁ := div_lt_of_lt_mul_cf (by rw [Nat.mul_comm]; exact hi)
  have hi₂ : i % v₂ < v₂ := Nat.mod_lt _ hv₂
  have hidec : i / v₂ * v₂ + i % v₂ = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i v₂
  rcases h₁ x hx (i / v₂) hi₁ with ⟨y, hy, j₁, hj₁, hg₁⟩ | ⟨p₁, hp₁, hg₁⟩
  · rcases h₂ y hy (i % v₂) hi₂ with ⟨z, hz, j₂, hj₂, hg₂⟩ | ⟨p₂, hp₂, hg₂⟩
    · refine Or.inl ⟨z, hz, j₁ * v₂ + j₂, ?_, ?_⟩
      · calc j₁ * v₂ + j₂ < j₁ * v₂ + v₂ := by omega
          _ = (j₁ + 1) * v₂ := by ring
          _ ≤ v₁ * v₂ := Nat.mul_le_mul_right v₂ hj₁
      · obtain ⟨hd, hm⟩ := mul_add_div_mod_cf (q := j₁) hj₂
        simp only [countTransMap, hd, hm, hg₂, hg₁, hidec]
    · have hlt : p₂ * v₁ + j₁ < e₂ * v₁ := by
        calc p₂ * v₁ + j₁ < p₂ * v₁ + v₁ := by omega
          _ = (p₂ + 1) * v₁ := by ring
          _ ≤ e₂ * v₁ := Nat.mul_le_mul_right v₁ hp₂
      refine Or.inr ⟨p₂ * v₁ + j₁, Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), ?_⟩
      obtain ⟨hd, hm⟩ := mul_add_div_mod_cf (q := p₂) hj₁
      simp only [countTransMap, hlt, ↓reduceIte, hd, hm, hg₂, hg₁, hidec]
  · have hlt : p₁ * v₂ + i % v₂ < e₁ * v₂ := by
      calc p₁ * v₂ + i % v₂ < p₁ * v₂ + v₂ := by omega
        _ = (p₁ + 1) * v₂ := by ring
        _ ≤ e₁ * v₂ := Nat.mul_le_mul_right v₂ hp₁
    refine Or.inr ⟨e₂ * v₁ + (p₁ * v₂ + i % v₂), by omega, ?_⟩
    have hnlt : ¬ (e₂ * v₁ + (p₁ * v₂ + i % v₂) < e₂ * v₁) := by omega
    have hsub : e₂ * v₁ + (p₁ * v₂ + i % v₂) - e₂ * v₁ = p₁ * v₂ + i % v₂ := by omega
    obtain ⟨hd, hm⟩ := mul_add_div_mod_cf (q := p₁) hi₂
    simp only [countTransMap, hnlt, ↓reduceIte, hsub, hd, hm, hg₁, hidec]

/-- Transitivity of `CountLe` with composed multiplicity and accumulated error pool. -/
theorem CountLe.trans {X : Finset α} {Y : Finset β} {Z : Finset γ} {v₁ e₁ v₂ e₂ : Nat}
    (h₁ : CountLe X Y v₁ e₁) (h₂ : CountLe Y Z v₂ e₂) :
    CountLe X Z (v₁ * v₂) (e₂ * v₁ + e₁ * v₂) :=
  let ⟨_, hg₁⟩ := h₁
  let ⟨_, hg₂⟩ := h₂
  ⟨_, hg₁.trans hg₂⟩

/-- **Exact certificates are interval surjections.** A certificate `[0, b) ≼ [0, a)` with
multiplicity `1` and empty error pool is exactly a map of `[0, a)` onto `[0, b)`. -/
theorem countLe_range_iff_mapsOnto {a b : Nat} :
    CountLe (Finset.range b) (Finset.range a) 1 0 ↔ ∃ g : Nat → Nat, MapsOnto g a b := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun x => (g (.inl (x, 0))).1, fun y hy => ?_⟩
    rcases hg y (Finset.mem_range.mpr hy) 0 Nat.one_pos with ⟨x, hx, j, hj, hgx⟩ | ⟨p, hp, _⟩
    · have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨x, Finset.mem_range.mp hx, by show (g (.inl (x, 0))).1 = y; rw [hgx]⟩
    · exact absurd hp (Nat.not_lt_zero p)
  · rintro ⟨g, hg⟩
    refine ⟨Sum.elim (fun p => (g p.1, p.2)) (fun p => (0, p)), fun y hy i hi => ?_⟩
    obtain ⟨x, hx, hgx⟩ := hg y (Finset.mem_range.mp hy)
    have hi0 : i = 0 := by omega
    subst hi0
    exact Or.inl ⟨x, Finset.mem_range.mpr hx, 0, Nat.one_pos, by simp only [Sum.elim_inl, hgx]⟩

/-- **`dWPHP` refutes inconsistent exact counting.** No certificate counts a longer interval
`[0, b)` below a strictly shorter one `[0, a)`; the refutation is exactly the dual weak pigeonhole
principle applied to the certificate's map (no cardinality argument is used). -/
theorem not_countLe_range_of_lt {a b : Nat} (h : a < b) :
    ¬ CountLe (Finset.range b) (Finset.range a) 1 0 := fun hc => by
  obtain ⟨g, hg⟩ := countLe_range_iff_mapsOnto.mp hc
  exact not_mapsOnto_of_lt g h hg

/-- **Amplified `dWPHP` refutation of an inverse-polynomial overcount.** A certificate claiming
`[0, b) ≼ [0, a)` with `b ≥ a · (1 + 1/k)` yields an explicit map of `[0, aᵏ)` onto `[0, 2 · aᵏ)`
(the `k`-fold product of the certificate's map), which the stretch-`2` principle `dWPHP` refutes. -/
theorem overcount_certificate_yields_double_surjection {a b k : Nat} (hk : 1 ≤ k)
    (hst : (k + 1) * a ≤ k * b) (hc : CountLe (Finset.range b) (Finset.range a) 1 0) :
    ∃ G : Nat → Nat, MapsOnto G (a ^ k) (2 * a ^ k) := by
  obtain ⟨g, hg⟩ := countLe_range_iff_mapsOnto.mp hc
  exact ⟨prodStretch g a b k, mapsOnto_prodStretch_double hk hst hg⟩

/-! ### Syntactic `PV₁`-Term Certificates Are Counting Certificates -/

/-- The finite set `{z ≤ B : φ(z)}` defined by a bounded formula `φ` under the assignment `ρ`
(membership is decided by `decSat`). -/
def definedSet {ctx : Nat} (ρ : Fin ctx → Nat) (B : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    Finset Nat :=
  @Finset.filter Nat (fun z => Sat (consEnv z ρ) φ) (fun z => decSat (consEnv z ρ) φ)
    (Finset.range (evalTermPure ρ B + 1))

/-- Membership in a formula-defined set. -/
theorem mem_definedSet {ctx : Nat} {ρ : Fin ctx → Nat} {B : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} {z : Nat} :
    z ∈ definedSet ρ B φ ↔ z ≤ evalTermPure ρ B ∧ Sat (consEnv z ρ) φ := by
  unfold definedSet
  rw [@Finset.mem_filter _ _ (fun z => decSat (consEnv z ρ) φ), Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

/-- A true syntactic cover certificate is a counting certificate `X ≼ [0, a)` with multiplicity `1`
and empty error pool, witnessed by the evaluation of the `PV₁` term `g₁`. -/
theorem countLe_of_sat_coverForm {ctx : Nat} (ρ : Fin ctx → Nat) (a B : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (g₁ : PV1Term false (ctx + 1)) (h : Sat ρ (coverForm a B φ g₁)) :
    CountLe (definedSet ρ B φ) (Finset.range (evalTermPure ρ a)) 1 0 := by
  refine ⟨Sum.elim (fun p => (evalTermPure (consEnv p.1 ρ) g₁, p.2)) (fun p => (0, p)),
    fun z hz i hi => ?_⟩
  obtain ⟨hzB, hφ⟩ := mem_definedSet.mp hz
  obtain ⟨x, hx, hgx⟩ := (sat_coverForm_iff ρ a B φ g₁).mp h z hzB hφ
  exact Or.inl ⟨x, Finset.mem_range.mpr hx, i, hi, by simp only [Sum.elim_inl, hgx]⟩

/-- A true syntactic onto certificate is a counting certificate `[0, b) ≼ X` with multiplicity `1`
and empty error pool, witnessed by the evaluation of the `PV₁` term `g₂`. -/
theorem countLe_of_sat_ontoForm {ctx : Nat} (ρ : Fin ctx → Nat) (b B : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (g₂ : PV1Term false (ctx + 1)) (h : Sat ρ (ontoForm b B φ g₂)) :
    CountLe (Finset.range (evalTermPure ρ b)) (definedSet ρ B φ) 1 0 := by
  refine ⟨Sum.elim (fun p => (evalTermPure (consEnv p.1 ρ) g₂, p.2)) (fun p => (0, p)),
    fun y hy i hi => ?_⟩
  obtain ⟨z, hzB, hφ, hgz⟩ := (sat_ontoForm_iff ρ b B φ g₂).mp h y (Finset.mem_range.mp hy)
  exact Or.inl ⟨z, mem_definedSet.mpr ⟨hzB, hφ⟩, i, hi, by simp only [Sum.elim_inl, hgz]⟩

/-- **Exact-counting soundness of syntactic certificates.** In the standard model, a cover
certificate and an onto certificate for the set `X = {z ≤ B : φ(z)}` sandwich its exact
cardinality: `b ≤ |X| ≤ a`. (Inside the theory, `APC₁` proves the weaker consistency statement
`b < 2a`, see `apc1_counting_sandwich`.) -/
theorem card_bounds_of_sat_certificates {ctx : Nat} (ρ : Fin ctx → Nat) (a b B : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (g₁ g₂ : PV1Term false (ctx + 1))
    (hcov : Sat ρ (coverForm a B φ g₁)) (hon : Sat ρ (ontoForm b B φ g₂)) :
    evalTermPure ρ b ≤ (definedSet ρ B φ).card ∧
      (definedSet ρ B φ).card ≤ evalTermPure ρ a := by
  have h1 := (countLe_of_sat_coverForm ρ a B φ g₁ hcov).card_le
  have h2 := (countLe_of_sat_ontoForm ρ b B φ g₂ hon).card_le
  rw [Finset.card_range] at h1 h2
  omega

/-! ### Approximate Comparison `X ≼_ε Y` and Approximate Cardinality `|X| ≈_ε s` -/

/-- **Jeřábek's approximate comparison relative to a universe of size `N`.** `ApproxLeAdd N X Y m`
(`X ≼_ε Y` with `ε = 1/m`) holds when some surjection certificate counts `X` below `Y` with a
multiplicity `v > 0` and an error pool of size at most `ε · v · N`. In the standard model this
means `|X| ≤ |Y| + N / m`. -/
def ApproxLeAdd (N : Nat) (X : Finset α) (Y : Finset β) (m : Nat) : Prop :=
  ∃ v e : Nat, 0 < v ∧ e * m ≤ v * N ∧ CountLe X Y v e

/-- **Relative approximate comparison.** `ApproxLe X Y m` is `X ≼_ε Y` with `ε = 1/m` and error pool
measured against `|Y|` itself, so that it expresses `|X| ≤ (1 + 1/m) · |Y|`. -/
def ApproxLe (X : Finset α) (Y : Finset β) (m : Nat) : Prop :=
  ApproxLeAdd Y.card X Y m

/-- **Approximate cardinality with relative error.** `ApproxCard X s m` (`|X| ≈_ε s`, `ε = 1/m`)
holds when `X ≼_ε [0, s)` and `[0, s) ≼_ε X`. -/
def ApproxCard (X : Finset α) (s m : Nat) : Prop :=
  ApproxLe X (Finset.range s) m ∧ ApproxLe (Finset.range s) X m

/-- **Jeřábek's approximate cardinality relative to a universe of size `N`** (additive error
`N / m`): `X ≼_ε [0, s)` and `[0, s) ≼_ε X` with error pools of size `ε · v · N`. -/
def ApproxCardAdd (N : Nat) (X : Finset α) (s m : Nat) : Prop :=
  ApproxLeAdd N X (Finset.range s) m ∧ ApproxLeAdd N (Finset.range s) X m

/-- Standard-model characterization of the universe-relative comparison: `|X| · m ≤ |Y| · m + N`. -/
theorem approxLeAdd_iff [Inhabited α] [DecidableEq α] {N : Nat} {X : Finset α} {Y : Finset β}
    {m : Nat} (hm : 0 < m) : ApproxLeAdd N X Y m ↔ X.card * m ≤ Y.card * m + N := by
  constructor
  · rintro ⟨v, e, hv, he, hc⟩
    have h := hc.card_le
    have h1 : v * (X.card * m) ≤ v * (Y.card * m + N) := by
      calc v * (X.card * m) = X.card * v * m := by ring
        _ ≤ (Y.card * v + e) * m := Nat.mul_le_mul_right m h
        _ = v * (Y.card * m) + e * m := by ring
        _ ≤ v * (Y.card * m) + v * N := Nat.add_le_add_left he _
        _ = v * (Y.card * m + N) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hv
  · intro h
    exact ⟨m, N, hm, Nat.le_of_eq (Nat.mul_comm N m), countLe_of_card_le h⟩

/-- Standard-model characterization of the relative comparison: `|X| · m ≤ |Y| · (m + 1)`. -/
theorem approxLe_iff [Inhabited α] [DecidableEq α] {X : Finset α} {Y : Finset β} {m : Nat}
    (hm : 0 < m) : ApproxLe X Y m ↔ X.card * m ≤ Y.card * (m + 1) := by
  unfold ApproxLe
  rw [approxLeAdd_iff hm, Nat.mul_succ]

/-- Standard-model characterization of relative approximate cardinality. -/
theorem approxCard_iff [Inhabited α] [DecidableEq α] {X : Finset α} {s m : Nat} (hm : 0 < m) :
    ApproxCard X s m ↔ X.card * m ≤ s * (m + 1) ∧ s * m ≤ X.card * (m + 1) := by
  unfold ApproxCard
  rw [approxLe_iff hm, approxLe_iff hm, Finset.card_range]

/-- Standard-model characterization of universe-relative approximate cardinality:
`| |X| - s | ≤ N / m`. -/
theorem approxCardAdd_iff [Inhabited α] [DecidableEq α] {N : Nat} {X : Finset α} {s m : Nat}
    (hm : 0 < m) :
    ApproxCardAdd N X s m ↔ X.card * m ≤ s * m + N ∧ s * m ≤ X.card * m + N := by
  unfold ApproxCardAdd
  rw [approxLeAdd_iff hm, approxLeAdd_iff hm, Finset.card_range]

/-- **Exact counting soundness (`approxCard_implies_finset_card_bounds`).** If `|X| ≈_ε s` with
`ε = 1/m`, then `(1 - 1/m) · s ≤ |X| ≤ (1 + 1/m) · s`, stated over `ℕ` without division:
`s · (m - 1) ≤ |X| · m` and `|X| · m ≤ s · (m + 1)`. -/
theorem approxCard_implies_finset_card_bounds [Inhabited α] [DecidableEq α] {X : Finset α}
    {s m : Nat} (hm : 0 < m) (h : ApproxCard X s m) :
    s * (m - 1) ≤ X.card * m ∧ X.card * m ≤ s * (m + 1) := by
  obtain ⟨hup, hlo⟩ := (approxCard_iff hm).mp h
  refine ⟨?_, hup⟩
  have e1 : s * (m - 1) = s * m - s := Nat.mul_sub_one s m
  have e2 : X.card * (m + 1) = X.card * m + X.card := Nat.mul_succ _ _
  rcases Nat.le_total X.card s with hle | hge
  · omega
  · have := Nat.mul_le_mul_right m hge
    omega

/-- The exact cardinality is an approximate cardinality for every error parameter. -/
theorem approxCard_card [Inhabited α] [DecidableEq α] (X : Finset α) {m : Nat} (hm : 0 < m) :
    ApproxCard X X.card m :=
  (approxCard_iff hm).mpr ⟨Nat.mul_le_mul_left _ (Nat.le_succ m), Nat.mul_le_mul_left _ (Nat.le_succ m)⟩

/-- **Existence of approximate cardinalities (standard model).** Every finite set `X` has, for every
error parameter `ε = 1/m`, a number `s` with `|X| ≈_ε s`, witnessed by explicit surjection
certificates in both directions. -/
theorem approx_counting_existence [Inhabited α] [DecidableEq α] (X : Finset α) {m : Nat}
    (hm : 0 < m) : ∃ s, ApproxCard X s m :=
  ⟨X.card, approxCard_card X hm⟩

/-- Reflexivity of relative approximate comparison. -/
theorem approxLe_refl [Inhabited α] [DecidableEq α] (X : Finset α) {m : Nat} (hm : 0 < m) :
    ApproxLe X X m :=
  (approxLe_iff hm).mpr (Nat.mul_le_mul_left _ (Nat.le_succ m))

/-- Core ratio arithmetic for composing relative errors: if `A · P ≤ C · (P + S)` and `m · S ≤ P`
with `P > 0`, then `A · m ≤ C · (m + 1)`. -/
theorem ratio_compose_arith {A C P S m : Nat} (hP : 0 < P) (h : A * P ≤ C * (P + S))
    (hm : m * S ≤ P) : A * m ≤ C * (m + 1) := by
  have h1 : P * (A * m) ≤ P * (C * (m + 1)) := by
    calc P * (A * m) = m * (A * P) := by ring
      _ ≤ m * (C * (P + S)) := Nat.mul_le_mul_left m h
      _ = C * (m * P + m * S) := by ring
      _ ≤ C * (m * P + P) := Nat.mul_le_mul_left C (Nat.add_le_add_left hm _)
      _ = P * (C * (m + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h1 hP

/-- Chaining two ratio bounds `a · m₁ ≤ b · (m₁ + 1)` and `b · m₂ ≤ c · (m₂ + 1)` under the error
budget `m · (m₁ + m₂ + 1) ≤ m₁ · m₂` gives `a · m ≤ c · (m + 1)`. -/
theorem ratio_trans_arith {a b c m₁ m₂ m : Nat} (hm : 0 < m)
    (hbud : m * (m₁ + m₂ + 1) ≤ m₁ * m₂) (h₁ : a * m₁ ≤ b * (m₁ + 1))
    (h₂ : b * m₂ ≤ c * (m₂ + 1)) : a * m ≤ c * (m + 1) := by
  have hP : 0 < m₁ * m₂ := by
    have h0 : 0 < m * (m₁ + m₂ + 1) := Nat.mul_pos hm (Nat.succ_pos _)
    omega
  refine ratio_compose_arith (S := m₁ + m₂ + 1) hP ?_ hbud
  calc a * (m₁ * m₂) = a * m₁ * m₂ := by ring
    _ ≤ b * (m₁ + 1) * m₂ := Nat.mul_le_mul_right m₂ h₁
    _ = b * m₂ * (m₁ + 1) := by ring
    _ ≤ c * (m₂ + 1) * (m₁ + 1) := Nat.mul_le_mul_right (m₁ + 1) h₂
    _ = c * (m₁ * m₂ + (m₁ + m₂ + 1)) := by ring

/-- **Transitivity of approximate comparison with explicit error budget.** Relative errors
`1/m₁` and `1/m₂` compose to `1/m` whenever `(1 + 1/m₁)(1 + 1/m₂) ≤ 1 + 1/m`, that is
`m · (m₁ + m₂ + 1) ≤ m₁ · m₂` (for instance `m₁ = m₂ = 2m + 1`). -/
theorem approxLe_trans [Inhabited α] [DecidableEq α] [Inhabited β] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {Z : Finset γ} {m₁ m₂ m : Nat} (hm : 0 < m)
    (hbud : m * (m₁ + m₂ + 1) ≤ m₁ * m₂)
    (h₁ : ApproxLe X Y m₁) (h₂ : ApproxLe Y Z m₂) : ApproxLe X Z m := by
  have hP : 0 < m₁ * m₂ := by
    have h0 : 0 < m * (m₁ + m₂ + 1) := Nat.mul_pos hm (Nat.succ_pos _)
    omega
  have hm₁ : 0 < m₁ := Nat.pos_of_mul_pos_right hP
  have hm₂ : 0 < m₂ := Nat.pos_of_mul_pos_left hP
  exact (approxLe_iff hm).mpr
    (ratio_trans_arith hm hbud ((approxLe_iff hm₁).mp h₁) ((approxLe_iff hm₂).mp h₂))

/-- **Disjoint union law for approximate comparison.** -/
theorem approxLe_union [Inhabited α] [DecidableEq α] [DecidableEq β] {X₁ X₂ : Finset α}
    {Y₁ Y₂ : Finset β} {m : Nat} (hm : 0 < m) (hY : Disjoint Y₁ Y₂)
    (h₁ : ApproxLe X₁ Y₁ m) (h₂ : ApproxLe X₂ Y₂ m) : ApproxLe (X₁ ∪ X₂) (Y₁ ∪ Y₂) m := by
  rw [approxLe_iff hm] at h₁ h₂ ⊢
  rw [Finset.card_union_of_disjoint hY]
  have hX : (X₁ ∪ X₂).card ≤ X₁.card + X₂.card := Finset.card_union_le X₁ X₂
  have hX' := Nat.mul_le_mul_right m hX
  rw [Nat.add_mul] at hX' ⊢
  omega

/-- **Disjoint union law (`approxCard_union`).** If `|X₁| ≈_ε s₁` and `|X₂| ≈_ε s₂` for disjoint
`X₁`, `X₂`, then `|X₁ ∪ X₂| ≈_ε s₁ + s₂` with the same relative error. -/
theorem approxCard_union [Inhabited α] [DecidableEq α] {X₁ X₂ : Finset α} {s₁ s₂ m : Nat}
    (hm : 0 < m) (hX : Disjoint X₁ X₂) (h₁ : ApproxCard X₁ s₁ m) (h₂ : ApproxCard X₂ s₂ m) :
    ApproxCard (X₁ ∪ X₂) (s₁ + s₂) m := by
  rw [approxCard_iff hm] at h₁ h₂ ⊢
  rw [Finset.card_union_of_disjoint hX]
  obtain ⟨u₁, l₁⟩ := h₁
  obtain ⟨u₂, l₂⟩ := h₂
  simp only [Nat.add_mul]
  omega

/-- **Product law (`approxCard_prod`).** If `|X₁| ≈ s₁` with error `1/m₁` and `|X₂| ≈ s₂` with
error `1/m₂`, then `|X₁ × X₂| ≈ s₁ · s₂` with error `1/m` whenever
`m · (m₁ + m₂ + 1) ≤ m₁ · m₂`. -/
theorem approxCard_prod [Inhabited α] [DecidableEq α] [Inhabited β] [DecidableEq β]
    {X₁ : Finset α} {X₂ : Finset β} {s₁ s₂ m₁ m₂ m : Nat} (hm : 0 < m)
    (hbud : m * (m₁ + m₂ + 1) ≤ m₁ * m₂)
    (h₁ : ApproxCard X₁ s₁ m₁) (h₂ : ApproxCard X₂ s₂ m₂) :
    ApproxCard (X₁ ×ˢ X₂) (s₁ * s₂) m := by
  have hP : 0 < m₁ * m₂ := by
    have h0 : 0 < m * (m₁ + m₂ + 1) := Nat.mul_pos hm (Nat.succ_pos _)
    omega
  have hm₁ : 0 < m₁ := Nat.pos_of_mul_pos_right hP
  have hm₂ : 0 < m₂ := Nat.pos_of_mul_pos_left hP
  obtain ⟨u₁, l₁⟩ := (approxCard_iff hm₁).mp h₁
  obtain ⟨u₂, l₂⟩ := (approxCard_iff hm₂).mp h₂
  rw [approxCard_iff hm, Finset.card_product]
  constructor
  · refine ratio_compose_arith (S := m₁ + m₂ + 1) hP ?_ hbud
    calc X₁.card * X₂.card * (m₁ * m₂) = (X₁.card * m₁) * (X₂.card * m₂) := by ring
      _ ≤ (s₁ * (m₁ + 1)) * (s₂ * (m₂ + 1)) := Nat.mul_le_mul u₁ u₂
      _ = s₁ * s₂ * (m₁ * m₂ + (m₁ + m₂ + 1)) := by ring
  · refine ratio_compose_arith (S := m₁ + m₂ + 1) hP ?_ hbud
    calc s₁ * s₂ * (m₁ * m₂) = (s₁ * m₁) * (s₂ * m₂) := by ring
      _ ≤ (X₁.card * (m₁ + 1)) * (X₂.card * (m₂ + 1)) := Nat.mul_le_mul l₁ l₂
      _ = X₁.card * X₂.card * (m₁ * m₂ + (m₁ + m₂ + 1)) := by ring

/-- **Complement law, universe-relative form (`approxCardAdd_compl`).** If `X ⊆ U` and
`|X| ≈_ε s` with additive error `N / m`, then `|U \ X| ≈_ε |U| - s` with the same additive error. -/
theorem approxCardAdd_compl [Inhabited α] [DecidableEq α] {N : Nat} {U X : Finset α}
    {s m : Nat} (hm : 0 < m) (hX : X ⊆ U) (hs : s ≤ U.card) (h : ApproxCardAdd N X s m) :
    ApproxCardAdd N (U \ X) (U.card - s) m := by
  rw [approxCardAdd_iff hm] at h ⊢
  rw [Finset.card_sdiff_of_subset hX]
  obtain ⟨hup, hlo⟩ := h
  have hc : X.card ≤ U.card := Finset.card_le_card hX
  have e1 : (U.card - X.card) * m = U.card * m - X.card * m := Nat.sub_mul _ _ _
  have e2 : (U.card - s) * m = U.card * m - s * m := Nat.sub_mul _ _ _
  have hcm : X.card * m ≤ U.card * m := Nat.mul_le_mul_right m hc
  have hsm : s * m ≤ U.card * m := Nat.mul_le_mul_right m hs
  omega

/-- **Complement law, relative form (`approxCard_compl`).** If `X ⊆ U`, `|X| ≈ s` with relative
error `1/m`, and the complement estimate `|U| - s` is large enough that
`(k + 1) · s ≤ (|U| - s) · m`, then `|U \ X| ≈ |U| - s` with relative error `1/k`. -/
theorem approxCard_compl [Inhabited α] [DecidableEq α] {U X : Finset α} {s m k : Nat}
    (hm : 0 < m) (hk : 0 < k) (hX : X ⊆ U) (hs : s ≤ U.card)
    (hbud : (k + 1) * s ≤ (U.card - s) * m) (h : ApproxCard X s m) :
    ApproxCard (U \ X) (U.card - s) k := by
  obtain ⟨hup, hlo⟩ := (approxCard_iff hm).mp h
  rw [approxCard_iff hk, Finset.card_sdiff_of_subset hX]
  have hc : X.card ≤ U.card := Finset.card_le_card hX
  obtain ⟨d, hd⟩ : ∃ d, U.card = s + d := ⟨U.card - s, by omega⟩
  obtain ⟨c', hc'⟩ : ∃ c', U.card = X.card + c' := ⟨U.card - X.card, by omega⟩
  have hd' : U.card - s = d := by omega
  have hc'' : U.card - X.card = c' := by omega
  rw [hd'] at hbud ⊢
  rw [hc'']
  have hsum : X.card + c' = s + d := by omega
  constructor
  · -- `c' · k ≤ d · (k + 1)`
    have h1 : c' * (m + 1) ≤ d * (m + 1) + s := by
      have : (X.card + c') * (m + 1) = (s + d) * (m + 1) := by rw [hsum]
      have e1 : (X.card + c') * (m + 1) = X.card * (m + 1) + c' * (m + 1) := Nat.add_mul _ _ _
      have e2 : (s + d) * (m + 1) = s * m + s + d * (m + 1) := by ring
      omega
    have h2 : (m + 1) * (c' * k) ≤ (m + 1) * (d * (k + 1)) := by
      calc (m + 1) * (c' * k) = k * (c' * (m + 1)) := by ring
        _ ≤ k * (d * (m + 1) + s) := Nat.mul_le_mul_left k h1
        _ = (m + 1) * (d * k) + k * s := by ring
        _ ≤ (m + 1) * (d * k) + d * (m + 1) := by
            have h3 : k * s ≤ (k + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ k)
            have h4 : d * m ≤ d * (m + 1) := Nat.mul_le_mul_left d (Nat.le_succ m)
            omega
        _ = (m + 1) * (d * (k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos m)
  · -- `d · k ≤ c' · (k + 1)`
    have h1 : d * m ≤ c' * m + s := by
      have : (X.card + c') * m = (s + d) * m := by rw [hsum]
      have e1 : (X.card + c') * m = X.card * m + c' * m := Nat.add_mul _ _ _
      have e2 : (s + d) * m = s * m + d * m := Nat.add_mul _ _ _
      have e3 : s * (m + 1) = s * m + s := Nat.mul_succ _ _
      omega
    have h2 : m * (d * k) ≤ m * (c' * (k + 1)) := by
      calc m * (d * k) = k * (d * m) := by ring
        _ ≤ k * (d * m) + (d * m - (k + 1) * s) := Nat.le_add_right _ _
        _ = (k + 1) * (d * m) - (k + 1) * s := by
            have e : (k + 1) * (d * m) = k * (d * m) + d * m := by ring
            omega
        _ ≤ (k + 1) * (c' * m + s) - (k + 1) * s :=
            Nat.sub_le_sub_right (Nat.mul_le_mul_left (k + 1) h1) _
        _ = m * (c' * (k + 1)) := by
            have e : (k + 1) * (c' * m + s) = m * (c' * (k + 1)) + (k + 1) * s := by ring
            omega
    exact Nat.le_of_mul_le_mul_left h2 hm

/-- Relative approximate comparison is monotone in the error: a bound with error `1/m` implies the
bound with every larger error `1/m'` (`m' ≤ m`). -/
theorem approxLe_mono [Inhabited α] [DecidableEq α] {X : Finset α} {Y : Finset β} {m m' : Nat}
    (hm' : 0 < m') (hle : m' ≤ m) (h : ApproxLe X Y m) : ApproxLe X Y m' := by
  have hm : 0 < m := Nat.lt_of_lt_of_le hm' hle
  have h1 := (approxLe_iff hm).mp h
  rw [approxLe_iff hm']
  have h2 : m * (X.card * m') ≤ m * (Y.card * (m' + 1)) := by
    calc m * (X.card * m') = m' * (X.card * m) := by ring
      _ ≤ m' * (Y.card * (m + 1)) := Nat.mul_le_mul_left m' h1
      _ = Y.card * (m' * m + m') := by ring
      _ ≤ Y.card * (m' * m + m) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hle _)
      _ = m * (Y.card * (m' + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hm

/-- **Transitivity of Jeřábek's universe-relative comparison:** additive errors add, so two
comparisons with error `1/(2m)` compose to one with error `1/m`. -/
theorem approxLeAdd_trans [Inhabited α] [DecidableEq α] [Inhabited β] [DecidableEq β] {N : Nat}
    {X : Finset α} {Y : Finset β} {Z : Finset γ} {m : Nat} (hm : 0 < m)
    (h₁ : ApproxLeAdd N X Y (2 * m)) (h₂ : ApproxLeAdd N Y Z (2 * m)) : ApproxLeAdd N X Z m := by
  have h2m : 0 < 2 * m := by omega
  have a₁ := (approxLeAdd_iff h2m).mp h₁
  have a₂ := (approxLeAdd_iff h2m).mp h₂
  rw [approxLeAdd_iff hm]
  have e1 : X.card * (2 * m) = 2 * (X.card * m) := by ring
  have e2 : Y.card * (2 * m) = 2 * (Y.card * m) := by ring
  have e3 : Z.card * (2 * m) = 2 * (Z.card * m) := by ring
  omega

/-- **Disjoint union law for Jeřábek's universe-relative cardinality:** additive errors add. -/
theorem approxCardAdd_union [Inhabited α] [DecidableEq α] {N : Nat} {X₁ X₂ : Finset α}
    {s₁ s₂ m : Nat} (hm : 0 < m) (hX : Disjoint X₁ X₂)
    (h₁ : ApproxCardAdd N X₁ s₁ (2 * m)) (h₂ : ApproxCardAdd N X₂ s₂ (2 * m)) :
    ApproxCardAdd N (X₁ ∪ X₂) (s₁ + s₂) m := by
  have h2m : 0 < 2 * m := by omega
  obtain ⟨u₁, l₁⟩ := (approxCardAdd_iff h2m).mp h₁
  obtain ⟨u₂, l₂⟩ := (approxCardAdd_iff h2m).mp h₂
  rw [approxCardAdd_iff hm, Finset.card_union_of_disjoint hX]
  have e1 : X₁.card * (2 * m) = 2 * (X₁.card * m) := by ring
  have e2 : X₂.card * (2 * m) = 2 * (X₂.card * m) := by ring
  have e3 : s₁ * (2 * m) = 2 * (s₁ * m) := by ring
  have e4 : s₂ * (2 * m) = 2 * (s₂ * m) := by ring
  simp only [Nat.add_mul]
  omega

/-- Two approximate cardinalities of the same set agree up to the squared error factor. -/
theorem approxCard_unique [Inhabited α] [DecidableEq α] {X : Finset α} {s t m : Nat}
    (hm : 0 < m) (hs : ApproxCard X s m) (ht : ApproxCard X t m) :
    s * (m * m) ≤ t * ((m + 1) * (m + 1)) := by
  obtain ⟨_, ls⟩ := (approxCard_iff hm).mp hs
  obtain ⟨ut, _⟩ := (approxCard_iff hm).mp ht
  calc s * (m * m) = s * m * m := by ring
    _ ≤ X.card * (m + 1) * m := Nat.mul_le_mul_right m ls
    _ = X.card * m * (m + 1) := by ring
    _ ≤ t * (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) ut
    _ = t * ((m + 1) * (m + 1)) := by ring

end Counting

/-! ## Section 5: Bundled Main Theorems -/

/-- **Theorem 1 (`apc1_dwphp_amplification`): `dWPHP` inside `APC₁` and its amplification.**

*Syntactic part (derivations in `APC1Proof`).* For all `PV₁` terms:
1. `APC₁ ⊢ a ≠ 0 → ∃ y < 2ʲ⁺¹ · a, ∀ x < a, f(x) ≠ y` for every standard `j` (codomain
   monotonicity: the axiom with stretch `2` yields every larger stretch `2ʲ⁺¹`);
2. `APC₁ ⊢ a ≠ 0 → ∃ y < 2a, (u(y) < a → f(u(y)) ≠ y)` (the `Σ₁ᵇ` retraction form `rWPHP`);
3. `APC₁` refutes every `PV₁`-term surjection of `[0, a)` onto `[0, b)` with `2a ≤ b`.

*Combinatorial part (explicit amplification maps over `ℕ`, Jeřábek 2004).* The converse direction,
from a weak principle with large stretch to the principle with stretch `2`, is established for
explicit maps in the standard model (the syntactic counterpart is the reduction rule
`apc1_dwphp_of_surjectivity_reduction`, whose premise is not derived here for these maps):
4. iteration: a surjection `[0, a) ↠ [0, 2a)` yields a surjection `[0, a) ↠ [0, 2ᵐ · a)`;
5. square: `|a|` iterations yield a surjection `[0, a) ↠ [0, a²)`;
6. product: a surjection `[0, a) ↠ [0, b)` with `b ≥ a · (1 + 1/k)` yields a surjection
   `[0, aᵏ) ↠ [0, 2 · aᵏ)`;
7. consequently every `dWPHP` witness for an amplified map (weak principle) yields a `dWPHP`
   witness for the original map (strong principle), for both constructions;
8. retraction form: an explicit retraction for `g` on `[0, 2a)` yields the explicit retraction
   `iterRetract` for the iterated map on `[0, 2ᵐ · a)`. -/
theorem apc1_dwphp_amplification :
    (∀ {ctx : Nat} (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)) (j : Nat),
      APC1Proof [.neg (.eq a zeroTerm)] [dwphpBody a (iterS0Term (j + 1) a) f]) ∧
    (∀ {ctx : Nat} (a : PV1Term false ctx) (f u : PV1Term false (ctx + 1)),
      APC1Proof [.neg (.eq a zeroTerm)] [rwphpForm a f u]) ∧
    (∀ {ctx : Nat} (a b : PV1Term false ctx) (g : PV1Term false (ctx + 1)),
      APC1Proof [.neg (.eq a zeroTerm), .le (s0Term a) b, surjForm a b g] []) ∧
    (∀ (g : Nat → Nat) (a m : Nat), MapsOnto g a (2 * a) →
      MapsOnto (iterStretch g a m) a (2 ^ m * a)) ∧
    (∀ (g : Nat → Nat) (a : Nat), MapsOnto g a (2 * a) →
      MapsOnto (iterStretch g a (bitLen a)) a (a * a)) ∧
    (∀ (f : Nat → Nat) (a b k : Nat), 1 ≤ k → (k + 1) * a ≤ k * b → MapsOnto f a b →
      MapsOnto (prodStretch f a b k) (a ^ k) (2 * a ^ k)) ∧
    (∀ (g : Nat → Nat) (a m : Nat),
      (∃ y, DWPHPWitness (iterStretch g a m) a (2 ^ m * a) y) →
        ∃ y, DWPHPWitness g a (2 * a) y) ∧
    (∀ (f : Nat → Nat) (a b k : Nat), 1 ≤ k → (k + 1) * a ≤ k * b →
      (∃ y, DWPHPWitness (prodStretch f a b k) (a ^ k) (2 * a ^ k) y) →
        ∃ y, DWPHPWitness f a b y) ∧
    (∀ (g u : Nat → Nat) (a : Nat), (∀ y, y < 2 * a → u y < a ∧ g (u y) = y) →
      ∀ (m y : Nat), y < 2 ^ m * a →
        iterRetract u a m y < a ∧ iterStretch g a m (iterRetract u a m y) = y) :=
  ⟨fun a f j => apc1_dwphp_pow2_stretch a f j List.mem_cons_self List.mem_cons_self,
   fun a f u => apc1_proves_retraction_wphp a f u List.mem_cons_self List.mem_cons_self,
   fun a b g => apc1_refutes_surjection a b g List.mem_cons_self
     (List.mem_cons_of_mem _ List.mem_cons_self)
     (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
   fun _ _ m hg => mapsOnto_iterStretch hg m,
   fun _ _ hg => mapsOnto_iterStretch_square hg,
   fun _ _ _ _ hk hst hf => mapsOnto_prodStretch_double hk hst hf,
   fun _ _ _ h => dwphp_of_iterStretch_witness h,
   fun _ _ _ _ hk hst h => dwphp_of_prodStretch_witness hk hst h,
   fun _ _ _ h => retraction_iterStretch h⟩

/-- **Theorem 2 (approximate counting calculus: existence, soundness, and `dWPHP` consistency).**
For finite sets of natural numbers:
1. every `X` has an approximate cardinality `s` for every error `ε = 1/m`, witnessed by surjection
   certificates in both directions (`approx_counting_existence`);
2. every approximate cardinality is sound against exact `Finset.card`
   (`approxCard_implies_finset_card_bounds`);
3. the certificate relation is exactly characterized by cardinalities (`countLe_iff`);
4. certificates compose with the explicit witness `countTransMap`;
5. inconsistent exact certificates are refuted by `dWPHP` itself, after product amplification when
   the overcount is only inverse-polynomial;
6. inside the syntactic theory, `APC₁` proves consistency of surjection-certified counting for
   every set `X = {z ≤ B : φ(z)}` defined by a bounded formula: a `PV₁`-term cover certificate
   `|X| ≤ a` and a `PV₁`-term onto certificate `b ≤ |X|` with `2a ≤ b` are jointly refutable
   (`apc1_counting_sandwich`).

The existence statement (1) is a standard-model fact with exact witnesses; the feasibility content
of Jeřábek's theorem (certificates computed by small circuits from a hard Boolean function) is not
internalized in `APC1Proof` here and is treated semantically, under an explicit hardness
hypothesis, in `PNP.APC1RandomizedComplexity`. -/
theorem approx_counting_existence_and_consistency :
    (∀ (X : Finset Nat) (m : Nat), 0 < m → ∃ s, ApproxCard X s m) ∧
    (∀ (X : Finset Nat) (s m : Nat), 0 < m → ApproxCard X s m →
      s * (m - 1) ≤ X.card * m ∧ X.card * m ≤ s * (m + 1)) ∧
    (∀ (X Y : Finset Nat) (v e : Nat), CountLe X Y v e ↔ X.card * v ≤ Y.card * v + e) ∧
    (∀ (X Y Z : Finset Nat) (v₁ e₁ v₂ e₂ : Nat) (g₁ g₂ : (Nat × Nat) ⊕ Nat → Nat × Nat),
      CountLeBy X Y v₁ e₁ g₁ → CountLeBy Y Z v₂ e₂ g₂ →
        CountLeBy X Z (v₁ * v₂) (e₂ * v₁ + e₁ * v₂) (countTransMap g₁ g₂ v₁ v₂ e₂)) ∧
    (∀ a b : Nat, a < b → ¬ CountLe (Finset.range b) (Finset.range a) 1 0) ∧
    (∀ a b k : Nat, 1 ≤ k → (k + 1) * a ≤ k * b →
      CountLe (Finset.range b) (Finset.range a) 1 0 →
        ∃ G : Nat → Nat, MapsOnto G (a ^ k) (2 * a ^ k)) ∧
    (∀ {ctx : Nat} (a b B : PV1Term false ctx) (φ : BussForm (ctx + 1))
      (g₁ g₂ : PV1Term false (ctx + 1)),
      APC1Proof [.neg (.eq a zeroTerm), .le (s0Term a) b, coverForm a B φ g₁,
        ontoForm b B φ g₂] []) :=
  ⟨fun X _ hm => approx_counting_existence X hm,
   fun _ _ _ hm h => approxCard_implies_finset_card_bounds hm h,
   fun _ _ _ _ => countLe_iff,
   fun _ _ _ _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂,
   fun _ _ h => not_countLe_range_of_lt h,
   fun _ _ _ hk hst hc => overcount_certificate_yields_double_surjection hk hst hc,
   fun a b B φ g₁ g₂ => apc1_counting_sandwich a b B φ g₁ g₂ List.mem_cons_self
     (List.mem_cons_of_mem _ List.mem_cons_self)
     (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
     (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
       List.mem_cons_self)))⟩

/-- **Core synthesis for `APC₁`.** Bundles the syntactic backbone of this module: `PV₁ ⊆ APC₁`,
`S¹₂ ⊆ APC₁`, standard-model soundness and consistency of `APC₁`, derivability of every `dWPHP`
axiom instance, and the standard-model reading of the `dWPHP` formula. -/
theorem apc1_core_synthesis :
    (∀ {ctx : Nat} {Γ Δ : List (PV1QFFormula false ctx)},
      PV1SeqProof false Γ Δ .bot → APC1Proof (Γ.map ofPV1QF) (Δ.map ofPV1QF)) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, FullS12Proof Γ Δ → APC1Proof Γ Δ) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, APC1Proof Γ Δ →
      ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ) ∧
    ¬ APC1Proof ([] : List (BussForm 0)) [] ∧
    (∀ {ctx : Nat} (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)),
      APC1Proof [] [dwphpForm a f]) ∧
    (∀ {ctx : Nat} (ρ : Fin ctx → Nat) (a b : PV1Term false ctx) (f : PV1Term false (ctx + 1)),
      Sat ρ (dwphpBody a b f) ↔
        ∃ y, DWPHPWitness (fun x => evalTermPure (consEnv x ρ) f) (evalTermPure ρ a)
          (evalTermPure ρ b) y) :=
  ⟨pv1_to_apc1, fullS12_to_apc1, apc1_sound, apc1_consistent,
   fun a f => .basicAx (.dwphp a f) List.mem_cons_self, sat_dwphpBody_iff⟩

end PNP.APC1ApproxCounting
