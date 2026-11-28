import PNP.BussS12WitnessingCore
import PNP.BussS12Witnessing
import PNP.S12FreeCutEliminationCore

/-!
# Gentzen–Buss Free-Cut Elimination for Unrestricted `S¹₂` / `IS¹₂`, Parikh's Bounding Theorem, and Witnessing

This module completes the Gentzen–Buss free-cut elimination package built on
`PNP.S12FreeCutEliminationCore`. Whereas `PNP.S12FreeCutEliminationCore` formalizes unrestricted
classical bounded (`FullS12Proof`) and first-order unbounded (`FOS12Proof`) sequent calculi and
proves classical free-cut elimination (`fullS12_free_cut_elimination`,
`foS12_free_cut_elimination_to_s12`), this companion module proves intuitionistic free-cut
elimination for `FullIS12Proof`, proves Parikh's (1971) Bounding Theorem for bounded arithmetic,
and lifts every witnessing, `BinaryMachine` `FP`, conservativity, and circuit-refuter extraction
theorem of `PNP.BussS12Witnessing` to unrestricted derivations with arbitrary-rank cuts.

## Architecture

1. **Section 1 — Unrestricted Intuitionistic `FullIS12Proof` and Gentzen–Buss Free-Cut
   Elimination:**
   - Defines the unrestricted single-succedent intuitionistic calculus `FullIS12Proof` (`LJB` over
     `BussBasicAx` with `Σ₁ᵇ`-`PIND`, `allB`, and arbitrary-rank `cut`), proves `is12_to_fullIS12`
     and `fullIS12_to_fullS12`, and introduces the rank- and height-bounded calculus
     `BoundedIS12Proof`.
   - Proves height- and rank-preserving substitution (`BoundedIS12Proof.subst`), the intuitionistic
     single-succedent mix lemma (`boundedIS12_mix`), cut-rank reduction
     (`boundedIS12_reduce_rank`), and full intuitionistic free-cut elimination
     (`fullIS12_free_cut_elimination : AllSigma1b Γ → IsSigma1b C = true → FullIS12Proof Γ C →
     IS12Proof Γ C`) constructively over `[propext, Quot.sound]`.
2. **Section 2 — Parikh's (1971) Bounding Theorem:**
   - Defines `ParikhBasicAx`, extending `BussBasicAx` with three substitution-closed,
     standard-model-sound `Σ₀ᵇ` polynomial term-bounding schemas (`termLePoly`, `polyBoundMono`,
     `polyBoundElim`), proves `parikhBasicAxSpec` and `parikhBasicAx_sound`, and proves
     standard-model soundness (`fullS12_sound`).
   - Proves syntactic Parikh bounding (`parikh_bounding_lemma`, `parikh_bounding_syntactic`,
     `parikh_bounding_syntactic_basic`) constructively over `[propext, Quot.sound]` by structural
     induction on free-cut-free first-order derivations, together with the full syntactic-plus-
     semantic corollaries (`parikh_bounding_theorem`, `parikh_bounding_theorem_basic`).
3. **Section 3 — Unrestricted Buss (1986) Witnessing Corollaries, High-Rank-Cut Examples, and
   Unified Synthesis:**
   - Lifts `s12_sigma1b_witnessing_pv1`, `is12_sigma1b_witnessing_pv1`,
     `s12_witnessing_extracts_pv1`, `is12_witnessing_extracts_pv1`, `s12_witnessing_extracts_bm_fp`,
     `is12_witnessing_extracts_bm_fp`, `s12_forall_sigma1b_conservative_over_pv1`,
     `s12_circuit_lower_bound_extracts_bm_refuter`,
     `is12_circuit_lower_bound_extracts_bm_refuter`, and
     `is12_sat_circuit_bound_collapses_to_uniform_sat_refuter` to full unrestricted `FullS12Proof`,
     `FullIS12Proof`, and `FOS12Proof BussBasicAx` derivations.
   - Provides concrete non-vacuous derivations that genuinely cut on non-`Σ₁ᵇ` bounded universal
     (`∀y ≤ x, ...`) and unbounded first-order (`∀y, ∃z, ...`) formulas, followed by the unified
     synthesis theorem `s12_free_cut_elimination_synthesis`.

## Scope Notes

- `fullS12_free_cut_elimination`, `foS12_free_cut_elimination_to_s12`, and
  `fullIS12_free_cut_elimination` operate over the exact `BussBasicAx` family from
  `PNP.BussS12WitnessingCore` with no extra axioms.
- For syntactic Parikh bounding (`FullS12ProofAx ParikhBasicAx [] [.exB t φ]`), the target
  bounded derivation uses `ParikhBasicAx` (three standard-model-sound `Σ₀ᵇ` polynomial bounding
  schemas over `BussBasicAx`, since `BussBasicAx` omits monotonicity axioms for `smash` and `lrn`).
  The input derivation in `parikh_bounding_theorem_basic` uses only `BussBasicAx`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12FreeCutElimination

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton hiding Word
open PNP.AvoidAndIntuitionisticBounds hiding Word
open PNP.WindowCollapseAndMetaComplexity hiding Word

private theorem lt_add_succ_r' (a b : Nat) : a + b < a + (b + 1) :=
  Nat.add_lt_add_left (Nat.lt_succ_self b) a

private theorem lt_add_succ_l' (a b : Nat) : a + b < (a + 1) + b :=
  Nat.add_lt_add_right (Nat.lt_succ_self a) b

/-! ## Section 1: Unrestricted Intuitionistic `IS¹₂` (`FullIS12Proof`) & Free-Cut Elimination -/

/-- Unrestricted intuitionistic Buss `IS¹₂` (`LJB` single-succedent) over `BussBasicAx`, with
`Σ₁ᵇ`-`PIND`, bounded universal quantification `allB`, unrestricted logical rules, and completely
unrestricted `cut` on arbitrary `BussForm`s of any quantifier rank. -/
inductive FullIS12Proof : ∀ {ctx : Nat}, List (BussForm ctx) → BussForm ctx → Prop
  | ax {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → FullIS12Proof Γ φ
  | basicAx {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → FullIS12Proof Γ φ
  | botL {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} :
      .bot ∈ Γ → FullIS12Proof Γ C
  | topR {ctx : Nat} {Γ : List (BussForm ctx)} :
      FullIS12Proof Γ .top
  | weaken {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)} {C : BussForm ctx} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → FullIS12Proof Γ₁ C → FullIS12Proof Γ₂ C
  | eqRefl {ctx : Nat} {Γ : List (BussForm ctx)} (t : PV1Term false ctx) :
      FullIS12Proof Γ (.eq t t)
  | eqSubst {ctx : Nat} {Γ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IsSigma1b φ = true →
      FullIS12Proof (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂))
  | negL {ctx : Nat} {Γ : List (BussForm ctx)} {φ C : BussForm ctx} :
      FullIS12Proof Γ φ → FullIS12Proof (.neg φ :: Γ) C
  | negR {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      FullIS12Proof (φ :: Γ) .bot → FullIS12Proof Γ (.neg φ)
  | conjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      FullIS12Proof (φ :: ψ :: Γ) C → FullIS12Proof (.conj φ ψ :: Γ) C
  | conjR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullIS12Proof Γ φ → FullIS12Proof Γ ψ → FullIS12Proof Γ (.conj φ ψ)
  | disjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      FullIS12Proof (φ :: Γ) C → FullIS12Proof (ψ :: Γ) C →
      FullIS12Proof (.disj φ ψ :: Γ) C
  | disjR1 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullIS12Proof Γ φ → FullIS12Proof Γ (.disj φ ψ)
  | disjR2 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullIS12Proof Γ ψ → FullIS12Proof Γ (.disj φ ψ)
  | implL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      FullIS12Proof Γ φ → FullIS12Proof (ψ :: Γ) C → FullIS12Proof (.impl φ ψ :: Γ) C
  | implR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullIS12Proof (φ :: Γ) ψ → FullIS12Proof Γ (.impl φ ψ)
  | cut {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} (A : BussForm ctx) :
      FullIS12Proof Γ A → FullIS12Proof (A :: Γ) C → FullIS12Proof Γ C
  | exBL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      FullIS12Proof (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) →
      FullIS12Proof (.exB t φ :: Γ) C
  | exBR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      FullIS12Proof Γ (.le u t) → FullIS12Proof Γ (φ.subst (substOne u)) →
      FullIS12Proof Γ (.exB t φ)
  | allBL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx) :
      FullIS12Proof Γ (.le u t) → FullIS12Proof (φ.subst (substOne u) :: Γ) C →
      FullIS12Proof (.allB t φ :: Γ) C
  | allBR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      FullIS12Proof (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ)) φ →
      FullIS12Proof Γ (.allB t φ)
  | exSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      FullIS12Proof
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) →
      FullIS12Proof (.exSharp t φ :: Γ) C
  | exSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      FullIS12Proof Γ (.le u (bitLenTerm t)) → FullIS12Proof Γ (φ.subst (substOne u)) →
      FullIS12Proof Γ (.exSharp t φ)
  | allSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx) :
      FullIS12Proof Γ (.le u (bitLenTerm t)) → FullIS12Proof (φ.subst (substOne u) :: Γ) C →
      FullIS12Proof (.allSharp t φ :: Γ) C
  | allSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      FullIS12Proof
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) φ →
      FullIS12Proof Γ (.allSharp t φ)
  | pind {ctx : Nat} {Γ : List (BussForm ctx)}
      (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma1b φ = true →
      FullIS12Proof Γ (φ.subst (substOne zeroTerm)) →
      FullIS12Proof
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) φ →
      FullIS12Proof Γ (φ.subst (substOne t))

/-- Every free-cut-free `IS12Proof` embeds directly into `FullIS12Proof`. -/
theorem is12_to_fullIS12 {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12Proof Γ C) : FullIS12Proof Γ C := by
  induction π with
  | ax h _ => exact .ax h
  | basicAx hax => exact .basicAx hax
  | botL h => exact .botL h
  | topR => exact .topR
  | weaken hΓ _ _ ih => exact .weaken hΓ ih
  | eqRefl t => exact .eqRefl t
  | eqSubst t₁ t₂ φ hφ => exact .eqSubst t₁ t₂ φ hφ
  | negL _ _ _ ih => exact .negL ih
  | negR _ _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR1 _ _ ih => exact .disjR1 ih
  | disjR2 _ _ ih => exact .disjR2 ih
  | implL _ _ _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ _ ih => exact .implR ih
  | cut A _ _ _ _ ih1 ih2 => exact .cut A ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ _ ih => exact .allSharpR ih
  | pind φ t hφ _ _ ih1 ih2 => exact .pind φ t hφ ih1 ih2

/-- Every unrestricted intuitionistic `FullIS12Proof` embeds directly into classical
`FullS12Proof`. -/
theorem fullIS12_to_fullS12 {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : FullIS12Proof Γ C) : FullS12Proof Γ [C] := by
  induction π with
  | ax h => exact .ax h List.mem_cons_self
  | basicAx hax => exact .basicAx hax List.mem_cons_self
  | botL h => exact .botL h
  | topR => exact .topR List.mem_cons_self
  | weaken hΓ _ ih => exact .weaken hΓ (fun _ h => h) ih
  | eqRefl t => exact .eqRefl t List.mem_cons_self
  | eqSubst t₁ t₂ φ hφ => exact .eqSubst t₁ t₂ φ hφ
  | negL _ ih =>
      exact .negL (.weaken (fun _ h => h)
        (fun δ hδ => by obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self) ih)
  | negR _ ih => exact .negR (.cut .bot ih (.botL List.mem_cons_self))
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR1 _ ih =>
      exact .disjR (.weaken (fun _ h => h)
        (fun δ hδ => by obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self) ih)
  | disjR2 _ ih =>
      exact .disjR (.weaken (fun _ h => h)
        (fun δ hδ => by
          obtain rfl := List.mem_singleton.mp hδ
          exact List.mem_cons_of_mem _ List.mem_cons_self) ih)
  | implL _ _ ih1 ih2 =>
      exact .implL (.weaken (fun _ h => h)
        (fun δ hδ => by obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self) ih1) ih2
  | implR _ ih => exact .implR ih
  | cut A _ _ ih1 ih2 =>
      exact .cut A (.weaken (fun _ h => h)
        (fun δ hδ => by obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self) ih1) ih2
  | exBL _ ih => exact .exBL (by simpa only [List.map_cons, List.map_nil] using ih)
  | exBR u _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | allBL u _ _ ih1 ih2 =>
      exact .allBL u (.weaken (fun _ h => h)
        (fun δ hδ => by obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self) ih1) ih2
  | allBR _ ih => exact .allBR (by simpa only [List.map_nil] using ih)
  | exSharpL _ ih => exact .exSharpL (by simpa only [List.map_cons, List.map_nil] using ih)
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ ih1 ih2 =>
      exact .allSharpL u (.weaken (fun _ h => h)
        (fun δ hδ => by obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self) ih1) ih2
  | allSharpR _ ih => exact .allSharpR (by simpa only [List.map_nil] using ih)
  | pind φ t hφ _ _ ih1 ih2 =>
      exact .pind φ t hφ ih1 (by simpa only [List.map_nil] using ih2)

/-- Rank- and height-bounded intuitionistic `IS¹₂` derivations: every cut formula `A` is either
anchored (`IsSigma1b A = true`) or has `bussFormRank A < r`; `h` bounds the derivation height. -/
inductive BoundedIS12Proof :
    Nat → Nat → ∀ {ctx : Nat}, List (BussForm ctx) → BussForm ctx → Prop
  | ax {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → BoundedIS12Proof r h Γ φ
  | basicAx {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → BoundedIS12Proof r h Γ φ
  | botL {r h ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} :
      .bot ∈ Γ → BoundedIS12Proof r h Γ C
  | topR {r h ctx : Nat} {Γ : List (BussForm ctx)} :
      BoundedIS12Proof r h Γ .top
  | weaken {r h ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)} {C : BussForm ctx} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → BoundedIS12Proof r h Γ₁ C → BoundedIS12Proof r (h + 1) Γ₂ C
  | eqRefl {r h ctx : Nat} {Γ : List (BussForm ctx)} (t : PV1Term false ctx) :
      BoundedIS12Proof r h Γ (.eq t t)
  | eqSubst {r h ctx : Nat} {Γ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IsSigma1b φ = true →
      BoundedIS12Proof r h (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂))
  | negL {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ C : BussForm ctx} :
      BoundedIS12Proof r h Γ φ → BoundedIS12Proof r (h + 1) (.neg φ :: Γ) C
  | negR {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      BoundedIS12Proof r h (φ :: Γ) .bot → BoundedIS12Proof r (h + 1) Γ (.neg φ)
  | conjL {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      BoundedIS12Proof r h (φ :: ψ :: Γ) C → BoundedIS12Proof r (h + 1) (.conj φ ψ :: Γ) C
  | conjR {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      BoundedIS12Proof r h Γ φ → BoundedIS12Proof r h Γ ψ →
      BoundedIS12Proof r (h + 1) Γ (.conj φ ψ)
  | disjL {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      BoundedIS12Proof r h (φ :: Γ) C → BoundedIS12Proof r h (ψ :: Γ) C →
      BoundedIS12Proof r (h + 1) (.disj φ ψ :: Γ) C
  | disjR1 {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      BoundedIS12Proof r h Γ φ → BoundedIS12Proof r (h + 1) Γ (.disj φ ψ)
  | disjR2 {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      BoundedIS12Proof r h Γ ψ → BoundedIS12Proof r (h + 1) Γ (.disj φ ψ)
  | implL {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      BoundedIS12Proof r h Γ φ → BoundedIS12Proof r h (ψ :: Γ) C →
      BoundedIS12Proof r (h + 1) (.impl φ ψ :: Γ) C
  | implR {r h ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      BoundedIS12Proof r h (φ :: Γ) ψ → BoundedIS12Proof r (h + 1) Γ (.impl φ ψ)
  | cut {r h ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} (A : BussForm ctx) :
      (IsSigma1b A = true ∨ bussFormRank A < r) →
      BoundedIS12Proof r h Γ A → BoundedIS12Proof r h (A :: Γ) C →
      BoundedIS12Proof r (h + 1) Γ C
  | exBL {r h ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      BoundedIS12Proof r h (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) →
      BoundedIS12Proof r (h + 1) (.exB t φ :: Γ) C
  | exBR {r h ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      BoundedIS12Proof r h Γ (.le u t) → BoundedIS12Proof r h Γ (φ.subst (substOne u)) →
      BoundedIS12Proof r (h + 1) Γ (.exB t φ)
  | allBL {r h ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx) :
      BoundedIS12Proof r h Γ (.le u t) → BoundedIS12Proof r h (φ.subst (substOne u) :: Γ) C →
      BoundedIS12Proof r (h + 1) (.allB t φ :: Γ) C
  | allBR {r h ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      BoundedIS12Proof r h (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ)) φ →
      BoundedIS12Proof r (h + 1) Γ (.allB t φ)
  | exSharpL {r h ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      BoundedIS12Proof r h
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) →
      BoundedIS12Proof r (h + 1) (.exSharp t φ :: Γ) C
  | exSharpR {r h ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      BoundedIS12Proof r h Γ (.le u (bitLenTerm t)) →
      BoundedIS12Proof r h Γ (φ.subst (substOne u)) →
      BoundedIS12Proof r (h + 1) Γ (.exSharp t φ)
  | allSharpL {r h ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx) :
      BoundedIS12Proof r h Γ (.le u (bitLenTerm t)) →
      BoundedIS12Proof r h (φ.subst (substOne u) :: Γ) C →
      BoundedIS12Proof r (h + 1) (.allSharp t φ :: Γ) C
  | allSharpR {r h ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      BoundedIS12Proof r h
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) φ →
      BoundedIS12Proof r (h + 1) Γ (.allSharp t φ)
  | pind {r h ctx : Nat} {Γ : List (BussForm ctx)}
      (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma1b φ = true →
      BoundedIS12Proof r h Γ (φ.subst (substOne zeroTerm)) →
      BoundedIS12Proof r h
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) φ →
      BoundedIS12Proof r (h + 1) Γ (φ.subst (substOne t))

/-- Height monotonicity for `BoundedIS12Proof`. -/
theorem BoundedIS12Proof.mono_height {r h h' ctx : Nat} {Γ : List (BussForm ctx)}
    {C : BussForm ctx} (hle : h ≤ h') (π : BoundedIS12Proof r h Γ C) :
    BoundedIS12Proof r h' Γ C := by
  induction hle with
  | refl => exact π
  | step _ ih => exact .weaken (fun _ h => h) ih

/-- Free-cut rank monotonicity for `BoundedIS12Proof`. -/
theorem BoundedIS12Proof.mono_rank {r r' h ctx : Nat} {Γ : List (BussForm ctx)}
    {C : BussForm ctx} (hle : r ≤ r') (π : BoundedIS12Proof r h Γ C) :
    BoundedIS12Proof r' h Γ C := by
  induction π with
  | ax h => exact .ax h
  | basicAx hax => exact .basicAx hax
  | botL h => exact .botL h
  | topR => exact .topR
  | weaken hΓ _ ih => exact .weaken hΓ ih
  | eqRefl t => exact .eqRefl t
  | eqSubst t₁ t₂ φ hφ => exact .eqSubst t₁ t₂ φ hφ
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR1 _ ih => exact .disjR1 ih
  | disjR2 _ ih => exact .disjR2 ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A hA _ _ ih1 ih2 =>
      exact .cut A (hA.elim Or.inl (fun hlt => Or.inr (Nat.lt_of_lt_of_le hlt hle))) ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | allBL u _ _ ih1 ih2 => exact .allBL u ih1 ih2
  | allBR _ ih => exact .allBR ih
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ ih => exact .allSharpR ih
  | pind φ t hφ _ _ ih1 ih2 => exact .pind φ t hφ ih1 ih2

/-- Every unrestricted `FullIS12Proof Γ C` admits finite free-cut rank and height bounds. -/
theorem fullIS12_to_bounded {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : FullIS12Proof Γ C) : ∃ r h, BoundedIS12Proof r h Γ C := by
  induction π with
  | ax h => exact ⟨0, 0, .ax h⟩
  | basicAx hax => exact ⟨0, 0, .basicAx hax⟩
  | botL h => exact ⟨0, 0, .botL h⟩
  | topR => exact ⟨0, 0, .topR⟩
  | eqRefl t => exact ⟨0, 0, .eqRefl t⟩
  | eqSubst t₁ t₂ φ hφ => exact ⟨0, 0, .eqSubst t₁ t₂ φ hφ⟩
  | weaken hΓ _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .weaken hΓ d⟩
  | negL _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .negL d⟩
  | negR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .negR d⟩
  | conjL _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .conjL d⟩
  | conjR _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .conjR
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | disjL _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .disjL
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | disjR1 _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .disjR1 d⟩
  | disjR2 _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .disjR2 d⟩
  | implL _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .implL
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | implR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .implR d⟩
  | cut A _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      let r := max (max r₁ r₂) (bussFormRank A + 1)
      exact ⟨r, max h₁ h₂ + 1,
        .cut A (Or.inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
          ((d₁.mono_rank (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))).mono_height
            (Nat.le_max_left _ _))
          ((d₂.mono_rank (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))).mono_height
            (Nat.le_max_right _ _))⟩
  | exBL _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .exBL d⟩
  | exBR u _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .exBR u
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | allBL u _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .allBL u
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | allBR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .allBR d⟩
  | exSharpL _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .exSharpL d⟩
  | exSharpR u _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .exSharpR u
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | allSharpL u _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .allSharpL u
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | allSharpR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .allSharpR d⟩
  | pind φ t hφ _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .pind φ t hφ
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩

private theorem map_bussForm_subst_lift_rename {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term false c₂) (l : List (BussForm c₁)) :
    (l.map (·.rename Fin.succ)).map (·.subst (liftSubst σ)) =
      (l.map (·.subst σ)).map (·.rename Fin.succ) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro φ _
  exact bussForm_subst_liftSubst_rename_succ σ φ

private theorem map_bussForm_substOne_rename_succ {ctx : Nat} (u : PV1Term false ctx)
    (l : List (BussForm ctx)) :
    (l.map (·.rename Fin.succ)).map (·.subst (substOne u)) = l := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp only [List.map_cons, bussForm_substOne_rename_succ, ih]

/-- Height- and rank-preserving simultaneous term substitution on `BoundedIS12Proof`. -/
theorem BoundedIS12Proof.subst {r h c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    {Γ : List (BussForm c₁)} {C : BussForm c₁} (π : BoundedIS12Proof r h Γ C) :
    BoundedIS12Proof r h (Γ.map (·.subst σ)) (C.subst σ) := by
  induction π generalizing c₂ with
  | ax hm => exact .ax (List.mem_map_of_mem hm)
  | basicAx hax => exact .basicAx (bussBasicAx_subst σ hax)
  | botL hm =>
      exact .botL (by simpa [BussForm.subst] using List.mem_map_of_mem (f := (·.subst σ)) hm)
  | topR => exact .topR
  | weaken hΓ _ ih =>
      exact .weaken
        (fun γ hγ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hγ; heq ▸ List.mem_map_of_mem (hΓ φ hφ))
        (ih σ)
  | eqRefl t => exact .eqRefl (t.subst σ)
  | eqSubst t₁ t₂ φ hφ =>
      simp only [List.map_cons, BussForm.subst, bussForm_subst_substOne]
      exact .eqSubst (t₁.subst σ) (t₂.subst σ) (φ.subst (liftSubst σ)) (by rwa [isSigma1b_subst])
  | negL _ ih => exact .negL (ih σ)
  | negR _ ih => exact .negR (ih σ)
  | conjL _ ih => exact .conjL (ih σ)
  | conjR _ _ ih1 ih2 => exact .conjR (ih1 σ) (ih2 σ)
  | disjL _ _ ih1 ih2 => exact .disjL (ih1 σ) (ih2 σ)
  | disjR1 _ ih => exact .disjR1 (ih σ)
  | disjR2 _ ih => exact .disjR2 (ih σ)
  | implL _ _ ih1 ih2 => exact .implL (ih1 σ) (ih2 σ)
  | implR _ ih => exact .implR (ih σ)
  | cut A hA _ _ ih1 ih2 =>
      exact .cut (A.subst σ) (by simpa only [isSigma1b_subst, bussFormRank_subst] using hA)
        (ih1 σ) (ih2 σ)
  | exBL _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, PV1Term.subst, liftSubst,
        pv1Term_subst_liftSubst_rename_succ, bussForm_subst_liftSubst_rename_succ,
        map_bussForm_subst_lift_rename] at hsub ⊢
      exact .exBL hsub
  | exBR u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [BussForm.subst, bussForm_subst_substOne] at h1 h2 ⊢
      exact .exBR (u.subst σ) h1 h2
  | allBL u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, BussForm.subst, bussForm_subst_substOne] at h1 h2 ⊢
      exact .allBL (u.subst σ) h1 h2
  | allBR _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, PV1Term.subst, liftSubst,
        pv1Term_subst_liftSubst_rename_succ, map_bussForm_subst_lift_rename] at hsub ⊢
      exact .allBR hsub
  | exSharpL _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, PV1Term.subst, liftSubst, bitLenTerm_subst,
        pv1Term_subst_liftSubst_rename_succ, bussForm_subst_liftSubst_rename_succ,
        map_bussForm_subst_lift_rename] at hsub ⊢
      exact .exSharpL hsub
  | exSharpR u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [BussForm.subst, bitLenTerm_subst, bussForm_subst_substOne] at h1 h2 ⊢
      exact .exSharpR (u.subst σ) h1 h2
  | allSharpL u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, BussForm.subst, bitLenTerm_subst, bussForm_subst_substOne] at h1 h2 ⊢
      exact .allSharpL (u.subst σ) h1 h2
  | allSharpR _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, PV1Term.subst, liftSubst, bitLenTerm_subst,
        pv1Term_subst_liftSubst_rename_succ, map_bussForm_subst_lift_rename] at hsub ⊢
      exact .allSharpR hsub
  | pind φ t hφ _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 (liftSubst σ)
      simp only [bussForm_subst_substOne, zeroTerm_subst] at h1 ⊢
      simp only [List.map_cons, bussForm_subst_substZeroInPlace, halfTerm_subst,
        PV1Term.subst, liftSubst, map_bussForm_subst_lift_rename] at h2
      exact .pind (φ.subst (liftSubst σ)) (t.subst σ) (by rwa [isSigma1b_subst]) h1 h2

/-- Height- and rank-preserving variable renaming on `BoundedIS12Proof`. -/
theorem BoundedIS12Proof.rename {r h c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂)
    {Γ : List (BussForm c₁)} {C : BussForm c₁} (π : BoundedIS12Proof r h Γ C) :
    BoundedIS12Proof r h (Γ.map (·.rename ren)) (C.rename ren) := by
  have h1 := π.subst (fun i => .var (ren i))
  simpa only [bussForm_subst_of_rename] using h1

/-- Existential height wrapper for `BoundedIS12Proof r`: `Γ ⇒ C` is derivable intuitionistically
with all free cuts of rank `< r`. -/
def HasIS12Bound (r : Nat) {ctx : Nat} (Γ : List (BussForm ctx)) (C : BussForm ctx) : Prop :=
  ∃ h, BoundedIS12Proof r h Γ C

private theorem HasIS12Bound.weaken {r ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)} {C : BussForm ctx}
    (hΓ : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (d : HasIS12Bound r Γ₁ C) : HasIS12Bound r Γ₂ C := by
  obtain ⟨h, p⟩ := d; exact ⟨h + 1, .weaken hΓ p⟩

private theorem HasIS12Bound.cut {r ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (A : BussForm ctx) (hA : IsSigma1b A = true ∨ bussFormRank A < r)
    (d₁ : HasIS12Bound r Γ A) (d₂ : HasIS12Bound r (A :: Γ) C) : HasIS12Bound r Γ C := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .cut A hA (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasIS12Bound.conjR {r ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (d₁ : HasIS12Bound r Γ φ) (d₂ : HasIS12Bound r Γ ψ) : HasIS12Bound r Γ (.conj φ ψ) := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .conjR (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasIS12Bound.disjL {r ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx}
    (d₁ : HasIS12Bound r (φ :: Γ) C) (d₂ : HasIS12Bound r (ψ :: Γ) C) :
    HasIS12Bound r (.disj φ ψ :: Γ) C := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .disjL (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasIS12Bound.implL {r ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx}
    (d₁ : HasIS12Bound r Γ φ) (d₂ : HasIS12Bound r (ψ :: Γ) C) :
    HasIS12Bound r (.impl φ ψ :: Γ) C := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .implL (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasIS12Bound.exBR {r ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (u : PV1Term false ctx)
    (d₁ : HasIS12Bound r Γ (.le u t)) (d₂ : HasIS12Bound r Γ (φ.subst (substOne u))) :
    HasIS12Bound r Γ (.exB t φ) := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .exBR u (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasIS12Bound.allBL {r ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx)
    (d₁ : HasIS12Bound r Γ (.le u t)) (d₂ : HasIS12Bound r (φ.subst (substOne u) :: Γ) C) :
    HasIS12Bound r (.allB t φ :: Γ) C := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .allBL u (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasIS12Bound.exSharpR {r ctx : Nat} {Γ : List (BussForm ctx)}
    {t : PV1Term false ctx} {φ : BussForm (ctx + 1)} (u : PV1Term false ctx)
    (d₁ : HasIS12Bound r Γ (.le u (bitLenTerm t))) (d₂ : HasIS12Bound r Γ (φ.subst (substOne u))) :
    HasIS12Bound r Γ (.exSharp t φ) := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .exSharpR u (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasIS12Bound.allSharpL {r ctx : Nat} {Γ : List (BussForm ctx)}
    {t : PV1Term false ctx} {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx)
    (d₁ : HasIS12Bound r Γ (.le u (bitLenTerm t)))
    (d₂ : HasIS12Bound r (φ.subst (substOne u) :: Γ) C) :
    HasIS12Bound r (.allSharp t φ :: Γ) C := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .allSharpL u (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasIS12Bound.pind {r ctx : Nat} {Γ : List (BussForm ctx)}
    (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) (hφ : IsSigma1b φ = true)
    (d₁ : HasIS12Bound r Γ (φ.subst (substOne zeroTerm)))
    (d₂ : HasIS12Bound r
      (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) φ) :
    HasIS12Bound r Γ (φ.subst (substOne t)) := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .pind φ t hφ (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem mem_buss_rename_of_mem {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂)
    {l₁ l₂ : List (BussForm c₁)} (h : ∀ x ∈ l₁, x ∈ l₂) :
    ∀ y ∈ l₁.map (·.rename ren), y ∈ l₂.map (·.rename ren) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact List.mem_map_of_mem (h x hx)

private theorem mem_buss_rename_or_eq {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂) {A : BussForm c₁}
    {l₁ l₂ : List (BussForm c₁)} (h : ∀ x ∈ l₁, x = A ∨ x ∈ l₂) :
    ∀ y ∈ l₁.map (·.rename ren), y = A.rename ren ∨ y ∈ l₂.map (·.rename ren) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rcases h x hx with rfl | hm
  · exact Or.inl rfl
  · exact Or.inr (List.mem_map_of_mem hm)

private def RightIntroIS (r : Nat) {ctx : Nat} (Γ' : List (BussForm ctx)) : BussForm ctx → Prop
  | .bot | .top | .eq _ _ | .le _ _ => False
  | .neg φ => HasIS12Bound r (φ :: Γ') .bot
  | .conj φ ψ => HasIS12Bound r Γ' φ ∧ HasIS12Bound r Γ' ψ
  | .disj φ ψ => HasIS12Bound r Γ' φ ∨ HasIS12Bound r Γ' ψ
  | .impl φ ψ => HasIS12Bound r (φ :: Γ') ψ
  | .exB t φ => ∃ u : PV1Term false ctx,
      HasIS12Bound r Γ' (.le u t) ∧ HasIS12Bound r Γ' (φ.subst (substOne u))
  | .allB t φ => ∀ u : PV1Term false ctx, HasIS12Bound r (.le u t :: Γ') (φ.subst (substOne u))
  | .exSharp t φ => ∃ u : PV1Term false ctx,
      HasIS12Bound r Γ' (.le u (bitLenTerm t)) ∧ HasIS12Bound r Γ' (φ.subst (substOne u))
  | .allSharp t φ => ∀ u : PV1Term false ctx,
      HasIS12Bound r (.le u (bitLenTerm t) :: Γ') (φ.subst (substOne u))

private abbrev MixISIH (r s : Nat) : Prop :=
  ∀ {c h₁' h₂' : Nat} {B C' : BussForm c},
    h₁' + h₂' < s → IsSigma1b B = false → bussFormRank B = r →
    ∀ {G₁ G₂ G' : List (BussForm c)},
      BoundedIS12Proof r h₁' G₁ B → BoundedIS12Proof r h₂' G₂ C' →
      (∀ γ ∈ G₁, γ ∈ G') → (∀ γ ∈ G₂, γ = B ∨ γ ∈ G') →
      HasIS12Bound r G' C'

/-- Right-side permutation and principal-principal reduction for intuitionistic Gentzen–Buss mix. -/
private theorem boundedIS12_mix_right {r h₁ h₂ ctx : Nat} {A C : BussForm ctx}
    (hA : IsSigma1b A = false) (hRank : bussFormRank A = r)
    {Γ₁ Γ₂ Γ' : List (BussForm ctx)}
    (p₁ : BoundedIS12Proof r h₁ Γ₁ A) (p₂ : BoundedIS12Proof r h₂ Γ₂ C)
    (hΓ₁ : ∀ γ ∈ Γ₁, γ ∈ Γ') (hΓ₂ : ∀ γ ∈ Γ₂, γ = A ∨ γ ∈ Γ')
    (hIH : MixISIH r (h₁ + h₂)) (hRight : RightIntroIS r Γ' A) :
    HasIS12Bound r Γ' C := by
  cases p₂ with
  | ax hmem =>
      rcases hΓ₂ _ hmem with rfl | hm
      · exact ⟨h₁ + 1, .weaken hΓ₁ p₁⟩
      · exact ⟨0, .ax hm⟩
  | basicAx hax => exact ⟨0, .basicAx hax⟩
  | botL hbot =>
      rcases hΓ₂ _ hbot with hEq | hm
      · rw [← hEq] at hA; cases hA
      · exact ⟨0, .botL hm⟩
  | topR => exact ⟨0, .topR⟩
  | eqRefl t => exact ⟨0, .eqRefl t⟩
  | eqSubst t₁ t₂ φ hφ =>
      have h1 : .eq t₁ t₂ ∈ Γ' := by
        rcases hΓ₂ _ List.mem_cons_self with hEq | hm
        · rw [← hEq] at hA; cases hA
        · exact hm
      have h2 : φ.subst (substOne t₁) ∈ Γ' := by
        rcases hΓ₂ _ (List.mem_cons_of_mem _ List.mem_cons_self) with hEq | hm
        · rw [← hEq, isSigma1b_subst, hφ] at hA; cases hA
        · exact hm
      exact ⟨1, .weaken (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl <;> assumption) (.eqSubst (Γ := []) t₁ t₂ φ hφ)⟩
  | weaken hSub d₂ =>
      exact hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂ hΓ₁ (fun γ hγ => hΓ₂ γ (hSub γ hγ))
  | cut B hB d₂a d₂b =>
      have ha := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂a hΓ₁ hΓ₂
      have hb := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      exact ha.cut B hB hb
  | negR d₂ =>
      have hm := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      obtain ⟨h, p⟩ := hm; exact ⟨h + 1, .negR p⟩
  | conjR d₂a d₂b =>
      exact (hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂a hΓ₁ hΓ₂).conjR
        (hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂b hΓ₁ hΓ₂)
  | disjR1 d₂ =>
      obtain ⟨h, p⟩ := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂ hΓ₁ hΓ₂; exact ⟨h + 1, .disjR1 p⟩
  | disjR2 d₂ =>
      obtain ⟨h, p⟩ := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂ hΓ₁ hΓ₂; exact ⟨h + 1, .disjR2 p⟩
  | implR d₂ =>
      have hm := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      obtain ⟨h, p⟩ := hm; exact ⟨h + 1, .implR p⟩
  | exBR u d₂a d₂b =>
      exact (hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂a hΓ₁ hΓ₂).exBR u
        (hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂b hΓ₁ hΓ₂)
  | allBR d₂ =>
      have hA' : IsSigma1b (A.rename Fin.succ) = false := by rwa [isSigma1b_rename]
      have hR' : bussFormRank (A.rename Fin.succ) = r := by rwa [bussFormRank_rename]
      have hm := hIH (lt_add_succ_r' _ _) hA' hR' (p₁.rename Fin.succ) d₂
        (fun γ hγ => List.mem_cons_of_mem _ (mem_buss_rename_of_mem Fin.succ hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (mem_buss_rename_or_eq Fin.succ hΓ₂ _ m).elim Or.inl
            (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      obtain ⟨h, p⟩ := hm; exact ⟨h + 1, .allBR p⟩
  | exSharpR u d₂a d₂b =>
      exact (hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂a hΓ₁ hΓ₂).exSharpR u
        (hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂b hΓ₁ hΓ₂)
  | allSharpR d₂ =>
      have hA' : IsSigma1b (A.rename Fin.succ) = false := by rwa [isSigma1b_rename]
      have hR' : bussFormRank (A.rename Fin.succ) = r := by rwa [bussFormRank_rename]
      have hm := hIH (lt_add_succ_r' _ _) hA' hR' (p₁.rename Fin.succ) d₂
        (fun γ hγ => List.mem_cons_of_mem _ (mem_buss_rename_of_mem Fin.succ hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (mem_buss_rename_or_eq Fin.succ hΓ₂ _ m).elim Or.inl
            (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      obtain ⟨h, p⟩ := hm; exact ⟨h + 1, .allSharpR p⟩
  | pind φ t hφ d₂Base d₂Step =>
      have hA' : IsSigma1b (A.rename Fin.succ) = false := by rwa [isSigma1b_rename]
      have hR' : bussFormRank (A.rename Fin.succ) = r := by rwa [bussFormRank_rename]
      have hBase := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂Base hΓ₁ hΓ₂
      have hStep := hIH (lt_add_succ_r' _ _) hA' hR' (p₁.rename Fin.succ) d₂Step
        (fun γ hγ => List.mem_cons_of_mem _ (mem_buss_rename_of_mem Fin.succ hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (mem_buss_rename_or_eq Fin.succ hΓ₂ _ m).elim Or.inl
            (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      exact hBase.pind φ t hφ hStep
  | @negL _ _ Γ₂' φ _ d₂ =>
      have hm := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂ hΓ₁
        (fun γ hγ => hΓ₂ γ (List.mem_cons_of_mem _ hγ))
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt : bussFormRank φ < r := by rw [← hRank]; exact Nat.lt_succ_self _
        exact (hm.cut φ (Or.inr hlt) hRight).cut .bot (Or.inl rfl) ⟨0, .botL List.mem_cons_self⟩
      · obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (.negL p)⟩
  | @conjL _ _ Γ₂' φ ψ _ d₂ =>
      have hm := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂
        (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ γ hγ)))
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · exact Or.inr List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact (hΓ₂ _ (List.mem_cons_of_mem _ m2)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt1 : bussFormRank φ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_succ_self _)
        have hlt2 : bussFormRank ψ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _)
        obtain ⟨dφ, dψ⟩ := hRight
        have dψW : HasIS12Bound r (φ :: Γ') ψ := dψ.weaken (fun γ hγ => List.mem_cons_of_mem φ hγ)
        have hmSwap : HasIS12Bound r (ψ :: φ :: Γ') C := hm.weaken (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))
        exact dφ.cut φ (Or.inr hlt1) (dψW.cut ψ (Or.inr hlt2) hmSwap)
      · obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (.conjL p)⟩
  | @disjL _ _ Γ₂' φ ψ _ d₂a d₂b =>
      have ha := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂a
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl
            (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      have hb := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl
            (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt1 : bussFormRank φ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_succ_self _)
        have hlt2 : bussFormRank ψ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _)
        rcases hRight with dφ | dψ
        · exact dφ.cut φ (Or.inr hlt1) ha
        · exact dψ.cut ψ (Or.inr hlt2) hb
      · exact (ha.disjL hb).weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
  | @implL _ _ Γ₂' φ ψ _ d₂a d₂b =>
      have ha := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂a hΓ₁
        (fun γ hγ => hΓ₂ γ (List.mem_cons_of_mem _ hγ))
      have hb := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl
            (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt1 : bussFormRank φ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_succ_self _)
        have hlt2 : bussFormRank ψ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _)
        exact (ha.cut φ (Or.inr hlt1) hRight).cut ψ (Or.inr hlt2) hb
      · exact (ha.implL hb).weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
  | @exBL _ _ Γ₂' t φ _ d₂ =>
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        obtain ⟨u, dLe, dPhi⟩ := hRight
        have d₂Sub := d₂.subst (substOne u)
        simp only [List.map_cons, BussForm.subst, PV1Term.subst, substOne,
          pv1Term_substOne_rename_succ, bussForm_substOne_rename_succ,
          map_bussForm_substOne_rename_succ] at d₂Sub
        have hBody := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂Sub
          (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ γ hγ)))
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact (hΓ₂ _ (List.mem_cons_of_mem _ m2)).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
        have hlt : bussFormRank (φ.subst (substOne u)) < r := by
          rw [bussFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have dLeW : HasIS12Bound r (φ.subst (substOne u) :: Γ') (.le u t) :=
          dLe.weaken (fun γ hγ => List.mem_cons_of_mem _ hγ)
        exact dPhi.cut _ (Or.inr hlt) (dLeW.cut (.le u t) (Or.inl rfl) hBody)
      · have hA' : IsSigma1b (A.rename Fin.succ) = false := by rwa [isSigma1b_rename]
        have hR' : bussFormRank (A.rename Fin.succ) = r := by rwa [bussFormRank_rename]
        have hm := hIH (lt_add_succ_r' _ _) hA' hR' (p₁.rename Fin.succ) d₂
          (fun γ hγ => List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (mem_buss_rename_of_mem Fin.succ hΓ₁ γ hγ)))
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact (mem_buss_rename_or_eq Fin.succ
                  (fun x hx => hΓ₂ x (List.mem_cons_of_mem _ hx)) _ m2).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
        obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (.exBL p)⟩
  | @allBL _ _ Γ₂' t φ _ u d₂a d₂b =>
      have ha := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂a hΓ₁
        (fun γ hγ => hΓ₂ γ (List.mem_cons_of_mem _ hγ))
      have hb := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl
            (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt : bussFormRank (φ.subst (substOne u)) < r := by
          rw [bussFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        exact (ha.cut (.le u t) (Or.inl rfl) (hRight u)).cut _ (Or.inr hlt) hb
      · exact (ha.allBL u hb).weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
  | @exSharpL _ _ Γ₂' t φ _ d₂ =>
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        obtain ⟨u, dLe, dPhi⟩ := hRight
        have d₂Sub := d₂.subst (substOne u)
        simp only [List.map_cons, BussForm.subst, PV1Term.subst, substOne, bitLenTerm_subst,
          pv1Term_substOne_rename_succ, bussForm_substOne_rename_succ,
          map_bussForm_substOne_rename_succ] at d₂Sub
        have hBody := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂Sub
          (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ γ hγ)))
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact (hΓ₂ _ (List.mem_cons_of_mem _ m2)).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
        have hlt : bussFormRank (φ.subst (substOne u)) < r := by
          rw [bussFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have dLeW : HasIS12Bound r (φ.subst (substOne u) :: Γ') (.le u (bitLenTerm t)) :=
          dLe.weaken (fun γ hγ => List.mem_cons_of_mem _ hγ)
        exact dPhi.cut _ (Or.inr hlt) (dLeW.cut (.le u (bitLenTerm t)) (Or.inl rfl) hBody)
      · have hA' : IsSigma1b (A.rename Fin.succ) = false := by rwa [isSigma1b_rename]
        have hR' : bussFormRank (A.rename Fin.succ) = r := by rwa [bussFormRank_rename]
        have hm := hIH (lt_add_succ_r' _ _) hA' hR' (p₁.rename Fin.succ) d₂
          (fun γ hγ => List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (mem_buss_rename_of_mem Fin.succ hΓ₁ γ hγ)))
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact (mem_buss_rename_or_eq Fin.succ
                  (fun x hx => hΓ₂ x (List.mem_cons_of_mem _ hx)) _ m2).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
        obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (.exSharpL p)⟩
  | @allSharpL _ _ Γ₂' t φ _ u d₂a d₂b =>
      have ha := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂a hΓ₁
        (fun γ hγ => hΓ₂ γ (List.mem_cons_of_mem _ hγ))
      have hb := hIH (lt_add_succ_r' _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl
            (fun x => Or.inr (List.mem_cons_of_mem _ x))))
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt : bussFormRank (φ.subst (substOne u)) < r := by
          rw [bussFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        exact (ha.cut (.le u (bitLenTerm t)) (Or.inl rfl) (hRight u)).cut _ (Or.inr hlt) hb
      · exact (ha.allSharpL u hb).weaken
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)

/-- **Intuitionistic Gentzen–Buss Mix (Multicut) Reduction Lemma:**
Given `BoundedIS12Proof r h₁ Γ₁ A` and `BoundedIS12Proof r h₂ Γ₂ C` with a free cut formula `A`
(`IsSigma1b A = false`, `bussFormRank A = r`), eliminates all occurrences of `A` from `Γ₂` using
only anchored (`Σ₁ᵇ`) cuts or free cuts of strictly smaller rank `< r`. -/
theorem boundedIS12_mix {r : Nat} :
    ∀ (s : Nat) {ctx h₁ h₂ : Nat} {A C : BussForm ctx},
      h₁ + h₂ = s → IsSigma1b A = false → bussFormRank A = r →
      ∀ {Γ₁ Γ₂ Γ' : List (BussForm ctx)},
        BoundedIS12Proof r h₁ Γ₁ A → BoundedIS12Proof r h₂ Γ₂ C →
        (∀ γ ∈ Γ₁, γ ∈ Γ') → (∀ γ ∈ Γ₂, γ = A ∨ γ ∈ Γ') →
        HasIS12Bound r Γ' C := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro ctx h₁ h₂ A C hs hA hRank Γ₁ Γ₂ Γ' p₁ p₂ hΓ₁ hΓ₂
      have hIH : MixISIH r (h₁ + h₂) :=
        fun {_ h₁' h₂' _ _} hlt hB hRB {_ _ _} d₁ d₂ g1 g2 =>
          ih (h₁' + h₂') (hs ▸ hlt) rfl hB hRB d₁ d₂ g1 g2
      cases p₁ with
      | ax hmem =>
          exact ⟨h₂ + 1, .weaken (fun γ hγ => (hΓ₂ γ hγ).elim (fun h => h ▸ hΓ₁ _ hmem) id) p₂⟩
      | basicAx hax =>
          rw [isSigma1b_of_isSigma0b (bussBasicAx_isSigma0b hax)] at hA; cases hA
      | botL hbot => exact ⟨0, .botL (hΓ₁ _ hbot)⟩
      | topR => cases hA
      | eqRefl _ => cases hA
      | eqSubst _ _ _ hφ => rw [isSigma1b_subst, hφ] at hA; cases hA
      | pind _ _ hφ _ _ => rw [isSigma1b_subst, hφ] at hA; cases hA
      | weaken hSub d₁ =>
          exact hIH (lt_add_succ_l' _ _) hA hRank d₁ p₂ (fun γ hγ => hΓ₁ γ (hSub γ hγ)) hΓ₂
      | cut B hB d₁a d₁b =>
          have ha : HasIS12Bound r Γ' B := ⟨_, .weaken hΓ₁ d₁a⟩
          have hb := hIH (lt_add_succ_l' _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m)))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
          exact ha.cut B hB hb
      | negL d₁ =>
          exact ⟨_, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (.negL (.weaken (fun γ hγ => hΓ₁ γ (List.mem_cons_of_mem _ hγ)) d₁))⟩
      | conjL d₁ =>
          have hm := hIH (lt_add_succ_l' _ _) hA hRank d₁ p₂
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | m1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m2))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl
              (fun m => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))))
          obtain ⟨h, p⟩ := hm
          exact ⟨h + 2, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (.conjL p)⟩
      | disjL d₁a d₁b =>
          have ha := hIH (lt_add_succ_l' _ _) hA hRank d₁a p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
          have hb := hIH (lt_add_succ_l' _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
          exact (ha.disjL hb).weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
      | implL d₁a d₁b =>
          have ha : HasIS12Bound r Γ' _ :=
            ⟨_, .weaken (fun γ hγ => hΓ₁ γ (List.mem_cons_of_mem _ hγ)) d₁a⟩
          have hb := hIH (lt_add_succ_l' _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
          exact (ha.implL hb).weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
      | exBL d₁ =>
          have hA' : IsSigma1b (A.rename Fin.succ) = false := by rwa [isSigma1b_rename]
          have hR' : bussFormRank (A.rename Fin.succ) = r := by rwa [bussFormRank_rename]
          have hm := hIH (lt_add_succ_l' _ _) hA' hR' d₁ (p₂.rename Fin.succ)
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | m1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (mem_buss_rename_of_mem Fin.succ
                      (fun x hx => hΓ₁ x (List.mem_cons_of_mem _ hx)) _ m2)))
            (fun γ hγ => (mem_buss_rename_or_eq Fin.succ hΓ₂ γ hγ).elim Or.inl
              (fun m => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))))
          obtain ⟨h, p⟩ := hm
          exact ⟨h + 2, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (.exBL p)⟩
      | allBL u d₁a d₁b =>
          have ha : HasIS12Bound r Γ' _ :=
            ⟨_, .weaken (fun γ hγ => hΓ₁ γ (List.mem_cons_of_mem _ hγ)) d₁a⟩
          have hb := hIH (lt_add_succ_l' _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
          exact (ha.allBL u hb).weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
      | exSharpL d₁ =>
          have hA' : IsSigma1b (A.rename Fin.succ) = false := by rwa [isSigma1b_rename]
          have hR' : bussFormRank (A.rename Fin.succ) = r := by rwa [bussFormRank_rename]
          have hm := hIH (lt_add_succ_l' _ _) hA' hR' d₁ (p₂.rename Fin.succ)
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | m1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (mem_buss_rename_of_mem Fin.succ
                      (fun x hx => hΓ₁ x (List.mem_cons_of_mem _ hx)) _ m2)))
            (fun γ hγ => (mem_buss_rename_or_eq Fin.succ hΓ₂ γ hγ).elim Or.inl
              (fun m => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))))
          obtain ⟨h, p⟩ := hm
          exact ⟨h + 2, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (.exSharpL p)⟩
      | allSharpL u d₁a d₁b =>
          have ha : HasIS12Bound r Γ' _ :=
            ⟨_, .weaken (fun γ hγ => hΓ₁ γ (List.mem_cons_of_mem _ hγ)) d₁a⟩
          have hb := hIH (lt_add_succ_l' _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
          exact (ha.allSharpL u hb).weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
      | negR d₁ =>
          exact boundedIS12_mix_right hA hRank (.negR d₁) p₂ hΓ₁ hΓ₂ hIH
            ⟨_, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim
              (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m))) d₁⟩
      | conjR d₁a d₁b =>
          exact boundedIS12_mix_right hA hRank (.conjR d₁a d₁b) p₂ hΓ₁ hΓ₂ hIH
            ⟨⟨_, .weaken hΓ₁ d₁a⟩, ⟨_, .weaken hΓ₁ d₁b⟩⟩
      | disjR1 d₁ =>
          exact boundedIS12_mix_right hA hRank (.disjR1 d₁) p₂ hΓ₁ hΓ₂ hIH
            (Or.inl ⟨_, .weaken hΓ₁ d₁⟩)
      | disjR2 d₁ =>
          exact boundedIS12_mix_right hA hRank (.disjR2 d₁) p₂ hΓ₁ hΓ₂ hIH
            (Or.inr ⟨_, .weaken hΓ₁ d₁⟩)
      | implR d₁ =>
          exact boundedIS12_mix_right hA hRank (.implR d₁) p₂ hΓ₁ hΓ₂ hIH
            ⟨_, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim
              (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m))) d₁⟩
      | exBR u d₁a d₁b =>
          exact boundedIS12_mix_right hA hRank (.exBR u d₁a d₁b) p₂ hΓ₁ hΓ₂ hIH
            ⟨u, ⟨_, .weaken hΓ₁ d₁a⟩, ⟨_, .weaken hΓ₁ d₁b⟩⟩
      | allBR d₁ =>
          refine boundedIS12_mix_right hA hRank (.allBR d₁) p₂ hΓ₁ hΓ₂ hIH (fun u => ?_)
          have d₁Sub := d₁.subst (substOne u)
          simp only [List.map_cons, BussForm.subst, PV1Term.subst, substOne,
            pv1Term_substOne_rename_succ, map_bussForm_substOne_rename_succ] at d₁Sub
          exact ⟨_, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim
            (fun e => List.mem_cons.mpr (Or.inl e))
            (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m))) d₁Sub⟩
      | exSharpR u d₁a d₁b =>
          exact boundedIS12_mix_right hA hRank (.exSharpR u d₁a d₁b) p₂ hΓ₁ hΓ₂ hIH
            ⟨u, ⟨_, .weaken hΓ₁ d₁a⟩, ⟨_, .weaken hΓ₁ d₁b⟩⟩
      | allSharpR d₁ =>
          refine boundedIS12_mix_right hA hRank (.allSharpR d₁) p₂ hΓ₁ hΓ₂ hIH (fun u => ?_)
          have d₁Sub := d₁.subst (substOne u)
          simp only [List.map_cons, BussForm.subst, PV1Term.subst, substOne, bitLenTerm_subst,
            pv1Term_substOne_rename_succ, map_bussForm_substOne_rename_succ] at d₁Sub
          exact ⟨_, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim
            (fun e => List.mem_cons.mpr (Or.inl e))
            (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m))) d₁Sub⟩

/-- Free-cut rank reduction step for intuitionistic `BoundedIS12Proof`. -/
theorem boundedIS12_reduce_rank {r h ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : BoundedIS12Proof (r + 1) h Γ C) : HasIS12Bound r Γ C := by
  induction π with
  | ax hm => exact ⟨0, .ax hm⟩
  | basicAx hax => exact ⟨0, .basicAx hax⟩
  | botL hm => exact ⟨0, .botL hm⟩
  | topR => exact ⟨0, .topR⟩
  | weaken hΓ _ ih => exact ih.weaken hΓ
  | eqRefl t => exact ⟨0, .eqRefl t⟩
  | eqSubst t₁ t₂ φ hφ => exact ⟨0, .eqSubst t₁ t₂ φ hφ⟩
  | negL _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .negL p⟩
  | negR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .negR p⟩
  | conjL _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .conjL p⟩
  | conjR _ _ ih1 ih2 => exact ih1.conjR ih2
  | disjL _ _ ih1 ih2 => exact ih1.disjL ih2
  | disjR1 _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .disjR1 p⟩
  | disjR2 _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .disjR2 p⟩
  | implL _ _ ih1 ih2 => exact ih1.implL ih2
  | implR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .implR p⟩
  | cut A hA _ _ ih1 ih2 =>
      cases hS1 : IsSigma1b A with
      | true => exact ih1.cut A (Or.inl hS1) ih2
      | false =>
          rcases hA with hBad | hLt
          · rw [hS1] at hBad; cases hBad
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hLt) with hSmaller | hEq
            · exact ih1.cut A (Or.inr hSmaller) ih2
            · obtain ⟨h₁, d₁⟩ := ih1; obtain ⟨h₂, d₂⟩ := ih2
              exact boundedIS12_mix (h₁ + h₂) rfl hS1 hEq d₁ d₂ (fun _ h => h)
                (fun γ hγ => (List.mem_cons.mp hγ).elim Or.inl Or.inr)
  | exBL _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .exBL p⟩
  | exBR u _ _ ih1 ih2 => exact ih1.exBR u ih2
  | allBL u _ _ ih1 ih2 => exact ih1.allBL u ih2
  | allBR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .allBR p⟩
  | exSharpL _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .exSharpL p⟩
  | exSharpR u _ _ ih1 ih2 => exact ih1.exSharpR u ih2
  | allSharpL u _ _ ih1 ih2 => exact ih1.allSharpL u ih2
  | allSharpR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .allSharpR p⟩
  | pind φ t hφ _ _ ih1 ih2 => exact ih1.pind φ t hφ ih2

private theorem allSigma1b_map_rename {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂)
    {l : List (BussForm c₁)} (h : AllSigma1b l) : AllSigma1b (l.map (·.rename ren)) := by
  intro φ hφ
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
  rw [isSigma1b_rename]; exact h ψ hψ

/-- Any free-cut-free `BoundedIS12Proof 0 h Γ C` of a `Σ₁ᵇ` sequent compiles directly into
`IS12Proof Γ C`. -/
theorem boundedIS12_freeCutFree_to_is12 {h ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (hΓ : AllSigma1b Γ) (hC : IsSigma1b C = true) (π : BoundedIS12Proof 0 h Γ C) :
    IS12Proof Γ C := by
  induction π with
  | ax hm => exact .ax hm (hΓ _ hm)
  | basicAx hax => exact .basicAx hax
  | botL hm => exact .botL hm
  | topR => exact .topR
  | weaken hSub _ ih => exact .weaken hSub hC (ih (fun γ hγ => hΓ γ (hSub γ hγ)) hC)
  | eqRefl t => exact .eqRefl t
  | eqSubst t₁ t₂ φ hφ => exact .eqSubst t₁ t₂ φ hφ
  | negL _ ih =>
      have h0 : IsSigma0b _ = true := hΓ _ List.mem_cons_self
      exact .negL h0 hC
        (ih (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)) (isSigma1b_of_isSigma0b h0))
  | negR _ ih =>
      have h0 : IsSigma0b _ = true := hC
      exact .negR h0
        (ih (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ isSigma1b_of_isSigma0b h0) (hΓ _))
          rfl)
  | conjL _ ih =>
      have hc := hΓ _ List.mem_cons_self
      simp only [IsSigma1b, Bool.and_eq_true] at hc
      exact .conjL (ih (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · exact hc.1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hc.2
          · exact hΓ _ (List.mem_cons_of_mem _ m2)) hC)
  | conjR _ _ ih1 ih2 =>
      simp only [IsSigma1b, Bool.and_eq_true] at hC
      exact .conjR (ih1 hΓ hC.1) (ih2 hΓ hC.2)
  | disjL _ _ ih1 ih2 =>
      have hd := hΓ _ List.mem_cons_self
      simp only [IsSigma1b, Bool.and_eq_true] at hd
      have hΓ' : AllSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact .disjL hd.1 hd.2
        (ih1 (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hd.1) (hΓ' _)) hC)
        (ih2 (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hd.2) (hΓ' _)) hC)
  | disjR1 _ ih =>
      simp only [IsSigma1b, Bool.and_eq_true] at hC
      exact .disjR1 hC.1 (ih hΓ hC.1)
  | disjR2 _ ih =>
      simp only [IsSigma1b, Bool.and_eq_true] at hC
      exact .disjR2 hC.2 (ih hΓ hC.2)
  | implL _ _ ih1 ih2 =>
      have hi := hΓ _ List.mem_cons_self
      simp only [IsSigma1b, Bool.and_eq_true] at hi
      have hΓ' : AllSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact .implL hi.1 hC (ih1 hΓ' (isSigma1b_of_isSigma0b hi.1))
        (ih2 (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hi.2) (hΓ' _)) hC)
  | implR _ ih =>
      simp only [IsSigma1b, Bool.and_eq_true] at hC
      exact .implR hC.1
        (ih (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ isSigma1b_of_isSigma0b hC.1) (hΓ _)) hC.2)
  | cut A hA _ _ ih1 ih2 =>
      have hS1 : IsSigma1b A = true := hA.elim id (fun hlt => absurd hlt (Nat.not_lt_zero _))
      exact .cut A hS1 hC (ih1 hΓ hS1)
        (ih2 (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hS1) (hΓ _)) hC)
  | exBL _ ih =>
      have hφ : IsSigma1b _ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact .exBL (ih (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hφ
          · exact allSigma1b_map_rename Fin.succ hΓ' _ m2) (by rw [isSigma1b_rename]; exact hC))
  | exBR u _ _ ih1 ih2 =>
      exact .exBR u (ih1 hΓ rfl) (ih2 hΓ (by rw [isSigma1b_subst]; exact hC))
  | allBL _ _ _ _ _ => cases hΓ _ List.mem_cons_self
  | allBR _ _ => cases hC
  | exSharpL _ ih =>
      have hφ : IsSigma1b _ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact .exSharpL (ih (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hφ
          · exact allSigma1b_map_rename Fin.succ hΓ' _ m2) (by rw [isSigma1b_rename]; exact hC))
  | exSharpR u _ _ ih1 ih2 =>
      exact .exSharpR u (ih1 hΓ rfl) (ih2 hΓ (by rw [isSigma1b_subst]; exact hC))
  | allSharpL u _ _ ih1 ih2 =>
      have hφ : IsSigma1b _ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact .allSharpL u hC (ih1 hΓ' rfl)
        (ih2 (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by rw [isSigma1b_subst]; exact hφ) (hΓ' _)) hC)
  | allSharpR _ ih =>
      exact .allSharpR hC (ih (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ rfl)
        (allSigma1b_map_rename Fin.succ hΓ _)) hC)
  | pind φ t hφ _ _ ih1 ih2 =>
      exact .pind φ t hφ (ih1 hΓ (by rw [isSigma1b_subst]; exact hφ))
        (ih2 (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by rw [isSigma1b_subst]; exact hφ)
          (allSigma1b_map_rename Fin.succ hΓ _)) hφ)

/-- **Gentzen–Buss Free-Cut Elimination for Intuitionistic `IS¹₂` (`FullIS12Proof → IS12Proof`):**
Every unrestricted intuitionistic `FullIS12Proof Γ C` of a `Σ₁ᵇ` sequent (allowing arbitrary cuts
on non-`Σ₁ᵇ` formulas of any quantifier rank) reduces constructively to `IS12Proof Γ C`. -/
theorem fullIS12_free_cut_elimination {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (hΓ : AllSigma1b Γ) (hC : IsSigma1b C = true) (π : FullIS12Proof Γ C) :
    IS12Proof Γ C := by
  obtain ⟨r, h, d⟩ := fullIS12_to_bounded π
  have hFree : ∃ h₀, BoundedIS12Proof 0 h₀ Γ C := by
    induction r generalizing h with
    | zero => exact ⟨h, d⟩
    | succ r ih =>
        obtain ⟨h', d'⟩ := boundedIS12_reduce_rank d
        exact ih h' d'
  obtain ⟨_, d0⟩ := hFree
  exact boundedIS12_freeCutFree_to_is12 hΓ hC d0

/-! ## Section 2: Parikh's (1971) Bounding Theorem -/

/-- Apply the monotone `PV₁` polynomial bounding function `polyBoundFunc k p` to an argument vector
`args : Fin k → PV1Term false ctx`. -/
def polyBoundApp {k ctx : Nat} (p : PolyBound) (args : Fin k → PV1Term false ctx) :
    PV1Term false ctx :=
  .app (polyBoundFunc (b := false) k p) args

/-- Canonical polynomial bounding `PV₁` term `polyBoundTerm ctx p` over variables `0..ctx-1`. -/
def polyBoundTerm (ctx : Nat) (p : PolyBound) : PV1Term false ctx :=
  polyBoundApp p PV1Term.var

/-- Elimination polynomial bounding `polyBoundFunc (k + 1) p (y, xs)` whenever `y ≤ b(xs)`. -/
def parikhElimPoly {k : Nat} (p : PolyBound) (b : PV1Term false k) : PolyBound :=
  (lenPoly (polyBoundFunc (b := false) (k + 1) p)).comp ((lenPoly b.toFunc).max PolyBound.id)

/-- Extension of `BussBasicAx` by three substitution-closed, standard-model-sound `Σ₀ᵇ` polynomial
term-bounding schemas sufficient for syntactic Parikh bounding over Cobham `PV₁` terms. -/
inductive ParikhBasicAx (ctx : Nat) : BussForm ctx → Prop
  | basic {φ : BussForm ctx} (h : BussBasicAx ctx φ) : ParikhBasicAx ctx φ
  | termLePoly {k : Nat} (u : PV1Term false k) (args : Fin k → PV1Term false ctx) :
      ParikhBasicAx ctx (.le (u.subst args) (polyBoundApp (lenPoly u.toFunc) args))
  | polyBoundMono {k : Nat} (p q : PolyBound) (hpq : p.coeff ≤ q.coeff ∧ p.deg ≤ q.deg)
      (args : Fin k → PV1Term false ctx) :
      ParikhBasicAx ctx (.le (polyBoundApp p args) (polyBoundApp q args))
  | polyBoundElim {k : Nat} (p : PolyBound) (b : PV1Term false k)
      (y : PV1Term false ctx) (args : Fin k → PV1Term false ctx) :
      ParikhBasicAx ctx
        (.impl (.le y (b.subst args))
          (.le (polyBoundApp p (Fin.cases y args))
            (polyBoundApp (parikhElimPoly p b) args)))

private theorem polyBoundApp_subst {k c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (p : PolyBound) (args : Fin k → PV1Term false c₁) :
    (polyBoundApp p args).subst σ = polyBoundApp p (fun j => (args j).subst σ) := rfl

private theorem finCases_subst' {k c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (y : PV1Term false c₁) (args : Fin k → PV1Term false c₁) :
    (fun j : Fin (k + 1) => ((Fin.cases y args : Fin (k + 1) → PV1Term false c₁) j).subst σ) =
      Fin.cases (y.subst σ) (fun j => (args j).subst σ) := by
  funext j; cases j using Fin.cases with | zero => rfl | succ i => rfl

/-- `ParikhBasicAx` satisfies `BasicAxSpec` (every axiom is sharply bounded and closed under
simultaneous term substitution). -/
theorem parikhBasicAxSpec : BasicAxSpec ParikhBasicAx where
  isSigma0b := fun h => by
    cases h with
    | basic hb => exact bussBasicAx_isSigma0b hb
    | termLePoly _ _ | polyBoundMono _ _ _ _ | polyBoundElim _ _ _ _ => rfl
  subst := fun {_ _} σ {_} h => by
    cases h with
    | basic hb => exact .basic (bussBasicAx_subst σ hb)
    | termLePoly u args =>
        simpa only [BussForm.subst, pv1Term_subst_comp, polyBoundApp_subst] using
          ParikhBasicAx.termLePoly u (fun j => (args j).subst σ)
    | polyBoundMono p q hpq args =>
        simpa only [BussForm.subst, polyBoundApp_subst] using
          ParikhBasicAx.polyBoundMono p q hpq (fun j => (args j).subst σ)
    | polyBoundElim p b y args =>
        simpa only [BussForm.subst, pv1Term_subst_comp, polyBoundApp_subst, finCases_subst'] using
          ParikhBasicAx.polyBoundElim p b (y.subst σ) (fun j => (args j).subst σ)

private theorem iterS1_mono_steps {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    ∀ {n₁ n₂ : Nat}, n₁ ≤ n₂ → evalPV1Pure (iterS1 n₁ f) xs ≤ evalPV1Pure (iterS1 n₂ f) xs := by
  intro n₁ n₂ hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      change evalPV1Pure (iterS1 n₁ f) xs ≤ 2 * evalPV1Pure (iterS1 m f) xs + 1
      have h2 : evalPV1Pure (iterS1 m f) xs + evalPV1Pure (iterS1 m f) xs =
          2 * evalPV1Pure (iterS1 m f) xs := by rw [Nat.two_mul]
      rw [← h2]
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))

private theorem powSmashFunc_mono_deg {k : Nat} (m : PV1Func false k) (xs : Fin k → Nat) :
    ∀ {d₁ d₂ : Nat}, d₁ ≤ d₂ →
      evalPV1Pure (powSmashFunc d₁ m) xs ≤ evalPV1Pure (powSmashFunc d₂ m) xs := by
  intro d₁ d₂ hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step d _ ih =>
      have hstep : evalPV1Pure (powSmashFunc d m) xs ≤
          evalPV1Pure (powSmashFunc (d + 1) m) xs := by
        change evalPV1Pure (powSmashFunc d m) xs ≤
          smash (evalPV1Pure (powSmashFunc d m) xs) (2 * evalPV1Pure m xs + 1)
        unfold smash
        rw [bitLen_s1]
        have hlt : evalPV1Pure (powSmashFunc d m) xs <
            2 ^ bitLen (evalPV1Pure (powSmashFunc d m) xs) := lt_two_pow_bitLen _
        have hmul : bitLen (evalPV1Pure (powSmashFunc d m) xs) ≤
            bitLen (evalPV1Pure (powSmashFunc d m) xs) * (bitLen (evalPV1Pure m xs) + 1) := by
          rw [Nat.mul_succ]; exact Nat.le_add_left _ _
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (Nat.le_succ 1) hmul))
      exact Nat.le_trans ih hstep

private theorem evalPV1Pure_polyBoundFunc_le_of_le {k : Nat} {p q : PolyBound}
    (hpq : p.coeff ≤ q.coeff ∧ p.deg ≤ q.deg) (xs : Fin k → Nat) :
    evalPV1Pure (polyBoundFunc (b := false) k p) xs ≤
      evalPV1Pure (polyBoundFunc (b := false) k q) xs := by
  change smash (evalPV1Pure (iterS1 p.coeff (.zero k)) xs)
      (evalPV1Pure (powSmashFunc p.deg (maxAllFunc k)) xs) ≤
    smash (evalPV1Pure (iterS1 q.coeff (.zero k)) xs)
      (evalPV1Pure (powSmashFunc q.deg (maxAllFunc k)) xs)
  exact smash_mono (iterS1_mono_steps (.zero k) xs hpq.1)
    (powSmashFunc_mono_deg (maxAllFunc k) xs hpq.2)

/-- Every `ParikhBasicAx` axiom is sound in the standard model (`evalSigma0b = true`). -/
theorem parikhBasicAx_sound {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h : ParikhBasicAx ctx φ) : evalSigma0b ρ φ = true := by
  cases h with
  | basic hb => exact bussBasicAx_sound ρ hb
  | termLePoly u args =>
      simp only [evalSigma0b, decide_eq_true_eq, evalTermPure, evalTerm_subst, polyBoundApp,
        evalTerm]
      have heq : evalTerm defaultOracleFamily (fun i => evalTerm defaultOracleFamily ρ (args i)) u =
          evalPV1 defaultOracleFamily u.toFunc (fun i => evalTerm defaultOracleFamily ρ (args i)) :=
        (evalPV1_termToFunc defaultOracleFamily _ u).symm
      rw [heq]
      exact le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily (lenPoly u.toFunc)
        (pv1_poly_bitLen u.toFunc _)
  | polyBoundMono p q hpq args =>
      simp only [evalSigma0b, decide_eq_true_eq, evalTermPure, polyBoundApp, evalTerm]
      exact evalPV1Pure_polyBoundFunc_le_of_le hpq _
  | polyBoundElim p b y args =>
      simp only [evalSigma0b, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      rcases Decidable.em (evalTermPure ρ y ≤ evalTermPure ρ (b.subst args)) with hle | hgt
      · right
        set xs : Fin _ → Nat := fun j => evalTermPure ρ (args j)
        have hargEq : (fun j => evalTerm defaultOracleFamily ρ (Fin.cases y args j)) =
            consEnv (evalTermPure ρ y) xs := by
          funext j; cases j using Fin.cases with | zero => rfl | succ i => rfl
        have hbVal : evalTermPure ρ (b.subst args) = evalPV1Pure b.toFunc xs := by
          simp only [evalTermPure, evalTerm_subst, evalPV1Pure, evalPV1_termToFunc]; rfl
        rw [hbVal] at hle
        have hmb : maxBitLen (consEnv (evalTermPure ρ y) xs) ≤
            ((lenPoly b.toFunc).max PolyBound.id).eval (maxBitLen xs) := by
          rw [maxBitLen_consEnv]
          exact Nat.max_le.mpr
            ⟨Nat.le_trans (Nat.le_trans (bitLen_mono hle) (pv1_poly_bitLen b.toFunc xs))
              (PolyBound.le_eval_max_left _ _ _),
             Nat.le_trans (Nat.le_succ _)
              (by simpa only [PolyBound.eval_id] using
                PolyBound.le_eval_max_right (lenPoly b.toFunc) PolyBound.id (maxBitLen xs))⟩
        have hbl : bitLen (evalPV1Pure (polyBoundFunc (b := false) _ p)
            (consEnv (evalTermPure ρ y) xs)) ≤ (parikhElimPoly p b).eval (maxBitLen xs) :=
          Nat.le_trans (pv1_poly_bitLen (polyBoundFunc (b := false) _ p) _)
            (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
        change evalPV1Pure (polyBoundFunc (b := false) _ p)
            (fun j => evalTerm defaultOracleFamily ρ (Fin.cases y args j)) ≤
          evalPV1Pure (polyBoundFunc (b := false) _ (parikhElimPoly p b)) xs
        rw [hargEq]
        exact le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily (parikhElimPoly p b) hbl
      · exact Or.inl hgt

/-- Lifting a `FOS12Proof BussBasicAx` derivation into `FOS12Proof ParikhBasicAx`. -/
theorem foS12_basic_to_parikh {ctx : Nat} {Γ Δ : List (FOForm ctx)}
    (π : FOS12Proof BussBasicAx Γ Δ) : FOS12Proof ParikhBasicAx Γ Δ := by
  induction π with
  | ax h1 h2 => exact .ax h1 h2
  | basicAx hax hm => exact .basicAx (.basic hax) hm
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
  | exUL _ ih => exact .exUL ih
  | exUR u _ ih => exact .exUR u ih
  | allUL u _ ih => exact .allUL u ih
  | allUR _ ih => exact .allUR ih
  | pind φ t hφ _ _ ih1 ih2 => exact .pind φ t hφ ih1 ih2

/-- Replace any top-level unbounded existential `.exU ψ` with the bounded existential `.exB t ψ`
while projecting bounded formulas via `toBussForm`. -/
def boundExU {ctx : Nat} (t : PV1Term false ctx) : FOForm ctx → BussForm ctx
  | .exU ψ => .exB t (toBussForm ψ)
  | φ => toBussForm φ

private theorem boundExU_of_bounded {ctx : Nat} (t : PV1Term false ctx) {φ : FOForm ctx}
    (hb : IsBounded φ = true) : boundExU t φ = toBussForm φ := by
  cases φ with
  | exU _ => cases hb
  | _ => rfl

private theorem boundExU_rename {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂) (t : PV1Term false c₁)
    {φ : FOForm c₁} (hp : IsParikhRight φ = true) :
    boundExU (t.rename ren) (φ.rename ren) = (boundExU t φ).rename ren := by
  cases φ with
  | exU ψ =>
      simp only [FOForm.rename, boundExU, BussForm.rename]
      exact congrArg (BussForm.exB (t.rename ren)) (toBussForm_rename (liftRen ren) hp)
  | allU _ => cases hp
  | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _
  | exB _ _ | allB _ _ | exSharp _ _ | allSharp _ _ =>
      exact toBussForm_rename ren hp

private theorem map_boundExU_rename {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂) (t : PV1Term false c₁)
    {Δ : List (FOForm c₁)} (hΔ : AllParikhRight Δ) :
    (Δ.map (·.rename ren)).map (boundExU (t.rename ren)) =
      (Δ.map (boundExU t)).map (·.rename ren) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro δ hδ
  exact boundExU_rename ren t (hΔ δ hδ)

private theorem fullS12_leTrans_der {ctx : Nat} {Γ : List (BussForm ctx)}
    {t₁ t₂ t₃ : PV1Term false ctx}
    (h12 : FullS12ProofAx ParikhBasicAx Γ [.le t₁ t₂])
    (h23 : FullS12ProofAx ParikhBasicAx Γ [.le t₂ t₃]) :
    FullS12ProofAx ParikhBasicAx Γ [.le t₁ t₃] :=
  .cut (.impl (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃))
    (.basicAx (.basic (.leTrans t₁ t₂ t₃)) List.mem_cons_self)
    (.implL (.conjR
      (.weaken (fun _ h => h) (fun _ h => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))) h12)
      (.weaken (fun _ h => h) (fun _ h => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))) h23))
      (.ax List.mem_cons_self List.mem_cons_self))

private theorem fullS12_boundExU_upgrade_aux {ctx : Nat} {Γ : List (BussForm ctx)}
    {t₁ t₂ : PV1Term false ctx}
    (hleLift : FullS12ProofAx ParikhBasicAx (Γ.map (·.rename Fin.succ))
      [.le (t₁.rename Fin.succ) (t₂.rename Fin.succ)]) :
    ∀ (Δ : List (FOForm ctx)) (Δside : List (BussForm ctx)),
      FullS12ProofAx ParikhBasicAx Γ (Δ.map (boundExU t₁) ++ Δside) →
      FullS12ProofAx ParikhBasicAx Γ (Δ.map (boundExU t₂) ++ Δside) := by
  intro Δ
  induction Δ with
  | nil => intro Δside d; exact d
  | cons δ Δ ih =>
      intro Δside d
      simp only [List.map_cons, List.cons_append] at d ⊢
      have hHead : FullS12ProofAx ParikhBasicAx (boundExU t₁ δ :: Γ) [boundExU t₂ δ] := by
        cases δ with
        | exU ψ =>
            refine .exBL ?_
            simp only [List.map_cons, List.map_nil, BussForm.rename]
            refine .exBR (.var 0) ?_ ?_
            · exact fullS12_leTrans_der
                (.ax List.mem_cons_self List.mem_cons_self)
                (.weaken (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ))
                  (fun _ h => h) hleLift)
            · rw [bussForm_subst_rename]
              have hid : (fun i : Fin (ctx + 1) =>
                  substOne (b := false) (.var 0) (liftRen Fin.succ i)) = PV1Term.var := by
                funext i; cases i using Fin.cases <;> rfl
              rw [hid, bussForm_subst_var]
              exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        | _ => exact .ax List.mem_cons_self List.mem_cons_self
      have hCut : FullS12ProofAx ParikhBasicAx Γ
          (Δ.map (boundExU t₁) ++ (boundExU t₂ δ :: Δside)) :=
        .cut (boundExU t₁ δ)
          (.weaken (fun _ h => h)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append.mpr
                  ((List.mem_append.mp hm).elim Or.inl
                    (fun h => Or.inr (List.mem_cons_of_mem _ h))))) d)
          (.weaken (fun _ h => h)
            (fun x hx => List.mem_append.mpr
              (Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx))))) hHead)
      have hMid := ih (boundExU t₂ δ :: Δside) hCut
      exact .weaken (fun _ h => h) (fun x hx => by
        rcases List.mem_append.mp hx with hm | hm
        · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hm))
        · rcases List.mem_cons.mp hm with rfl | hs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hs))) hMid

/-- Upgrade every bounded existential `boundExU t₁` across a succedent list to `boundExU t₂` given
a lifted proof of `t₁↑ ≤ t₂↑`. -/
private theorem fullS12_boundExU_upgrade {ctx : Nat} {Γ : List (BussForm ctx)}
    {t₁ t₂ : PV1Term false ctx}
    (hleLift : FullS12ProofAx ParikhBasicAx (Γ.map (·.rename Fin.succ))
      [.le (t₁.rename Fin.succ) (t₂.rename Fin.succ)])
    {Δ : List (FOForm ctx)}
    (d : FullS12ProofAx ParikhBasicAx Γ (Δ.map (boundExU t₁))) :
    FullS12ProofAx ParikhBasicAx Γ (Δ.map (boundExU t₂)) := by
  have h := fullS12_boundExU_upgrade_aux hleLift Δ [] (by simpa only [List.append_nil] using d)
  simpa only [List.append_nil] using h

private theorem fullS12_boundExU_upgrade_cons {ctx : Nat} {Γ : List (BussForm ctx)}
    {t₁ t₂ : PV1Term false ctx}
    (hleLift : FullS12ProofAx ParikhBasicAx (Γ.map (·.rename Fin.succ))
      [.le (t₁.rename Fin.succ) (t₂.rename Fin.succ)])
    {A : BussForm ctx} {Δ : List (FOForm ctx)}
    (d : FullS12ProofAx ParikhBasicAx Γ (A :: Δ.map (boundExU t₁))) :
    FullS12ProofAx ParikhBasicAx Γ (A :: Δ.map (boundExU t₂)) := by
  have hSwap : FullS12ProofAx ParikhBasicAx Γ (Δ.map (boundExU t₁) ++ [A]) :=
    .weaken (fun _ h => h) (fun x hx =>
      (List.mem_cons.mp hx).elim
        (fun e => List.mem_append.mpr (Or.inr (List.mem_singleton.mpr e)))
        (fun m => List.mem_append.mpr (Or.inl m))) d
  have hUp := fullS12_boundExU_upgrade_aux hleLift Δ [A] hSwap
  exact .weaken (fun _ h => h) (fun x hx =>
    (List.mem_append.mp hx).elim
      (fun m => List.mem_cons_of_mem _ m)
      (fun e => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp e)))) hUp

private theorem polyBoundTerm_rename {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂) (p : PolyBound) :
    (polyBoundTerm c₁ p).rename ren = polyBoundApp p (fun i => .var (ren i)) := rfl

private theorem fullS12_boundExU_mono_poly {ctx : Nat} {Γ : List (BussForm ctx)}
    {p q : PolyBound} (hpq : p.coeff ≤ q.coeff ∧ p.deg ≤ q.deg) {Δ : List (FOForm ctx)}
    (d : FullS12ProofAx ParikhBasicAx Γ (Δ.map (boundExU (polyBoundTerm ctx p)))) :
    FullS12ProofAx ParikhBasicAx Γ (Δ.map (boundExU (polyBoundTerm ctx q))) :=
  fullS12_boundExU_upgrade
    (.basicAx (.polyBoundMono p q hpq (fun i => .var i.succ)) List.mem_cons_self) d

private theorem fullS12_boundExU_mono_poly_cons {ctx : Nat} {Γ : List (BussForm ctx)}
    {p q : PolyBound} (hpq : p.coeff ≤ q.coeff ∧ p.deg ≤ q.deg) {A : BussForm ctx}
    {Δ : List (FOForm ctx)}
    (d : FullS12ProofAx ParikhBasicAx Γ (A :: Δ.map (boundExU (polyBoundTerm ctx p)))) :
    FullS12ProofAx ParikhBasicAx Γ (A :: Δ.map (boundExU (polyBoundTerm ctx q))) :=
  fullS12_boundExU_upgrade_cons
    (.basicAx (.polyBoundMono p q hpq (fun i => .var i.succ)) List.mem_cons_self) d

private theorem allBounded_map_rename {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂)
    {Γ : List (FOForm c₁)} (hΓ : AllBounded Γ) : AllBounded (Γ.map (·.rename ren)) := by
  intro φ hφ
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
  rw [isBounded_rename]; exact hΓ ψ hψ

private theorem allParikhRight_map_rename {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂)
    {Δ : List (FOForm c₁)} (hΔ : AllParikhRight Δ) : AllParikhRight (Δ.map (·.rename ren)) := by
  intro φ hφ
  obtain ⟨ψ, hδ, rfl⟩ := List.mem_map.mp hφ
  rw [isParikhRight_rename]; exact hΔ ψ hδ

private theorem pv1Term_rename_succ_succ {ctx : Nat} (t : PV1Term false ctx) :
    (t.rename Fin.succ).rename Fin.succ = t.subst (fun i => .var i.succ.succ) := by
  rw [pv1Term_rename_comp, ← pv1Term_subst_of_rename]

private theorem polyBoundTerm_succ_rename_succ {ctx : Nat} (p : PolyBound) :
    (polyBoundTerm (ctx + 1) p).rename Fin.succ =
      polyBoundApp p (Fin.cases (.var (Fin.succ 0)) (fun i : Fin ctx => .var i.succ.succ)) := by
  unfold polyBoundTerm polyBoundApp
  simp only [PV1Term.rename]
  congr 1; funext j; cases j using Fin.cases <;> rfl

private theorem polyBoundTerm_rename_succ_succ {ctx : Nat} (q : PolyBound) :
    ((polyBoundTerm ctx q).rename Fin.succ).rename Fin.succ =
      polyBoundApp q (fun i : Fin ctx => .var i.succ.succ) := rfl

private theorem pv1Term_substZeroInPlace_rename_succ {ctx : Nat}
    (u : PV1Term false (ctx + 1)) (t : PV1Term false ctx) :
    (t.rename Fin.succ).subst (substZeroInPlace u) = t.rename Fin.succ := by
  rw [pv1Term_subst_rename, ← pv1Term_subst_of_rename]; rfl

/-- Given `.le (.var 0) (b.rename Fin.succ)` in `Γ₁`, prove the lifted inequality
`polyBoundTerm (ctx + 1) p ↑ ≤ ((polyBoundTerm ctx (parikhElimPoly p b))↑)↑`. -/
private theorem fullS12_parikh_elim_lift {ctx : Nat} {Γ₁ : List (BussForm (ctx + 1))}
    (p : PolyBound) (b : PV1Term false ctx)
    (hMem : BussForm.le (.var 0) (b.rename Fin.succ) ∈ Γ₁) :
    FullS12ProofAx ParikhBasicAx (Γ₁.map (·.rename Fin.succ))
      [.le ((polyBoundTerm (ctx + 1) p).rename Fin.succ)
        (((polyBoundTerm ctx (parikhElimPoly p b)).rename Fin.succ).rename Fin.succ)] := by
  rw [polyBoundTerm_succ_rename_succ, polyBoundTerm_rename_succ_succ]
  have hHead : BussForm.le (.var (Fin.succ 0)) (b.subst (fun i => .var i.succ.succ)) ∈
      Γ₁.map (·.rename Fin.succ) := by
    have hm := List.mem_map_of_mem (f := fun φ : BussForm (ctx + 1) => φ.rename Fin.succ) hMem
    simpa only [BussForm.rename, PV1Term.rename, pv1Term_rename_succ_succ] using hm
  exact .cut
    (.impl (.le (.var (Fin.succ 0)) (b.subst (fun i => .var i.succ.succ)))
      (.le (polyBoundApp p (Fin.cases (.var (Fin.succ 0)) (fun i => .var i.succ.succ)))
        (polyBoundApp (parikhElimPoly p b) (fun i => .var i.succ.succ))))
    (.basicAx (.polyBoundElim p b (.var (Fin.succ 0)) (fun i => .var i.succ.succ)) List.mem_cons_self)
    (.implL (.ax hHead List.mem_cons_self) (.ax List.mem_cons_self List.mem_cons_self))

/-- **Parikh's (1971) Bounding Induction Lemma (Free-Cut-Free Form):**
From any free-cut-free derivation `BoundedFOS12Proof ParikhBasicAx 0 h Γ Δ` whose antecedent `Γ`
contains only bounded formulas and whose succedent `Δ` contains only bounded formulas or top-level
unbounded existentials (`IsParikhRight`), extracts an explicit polynomial bound `p : PolyBound`
bounding every top-level unbounded existential in `Δ` syntactically in `FullS12ProofAx ParikhBasicAx`. -/
theorem parikh_bounding_lemma {h ctx : Nat} {Γ Δ : List (FOForm ctx)}
    (hΓ : AllBounded Γ) (hΔ : AllParikhRight Δ)
    (π : BoundedFOS12Proof ParikhBasicAx 0 h Γ Δ) :
    ∃ p : PolyBound,
      FullS12ProofAx ParikhBasicAx (Γ.map toBussForm)
        (Δ.map (boundExU (polyBoundTerm ctx p))) := by
  induction π with
  | ax h1 h2 =>
      refine ⟨PolyBound.id, .ax (List.mem_map_of_mem h1) ?_⟩
      have hb := hΓ _ h1
      rw [← boundExU_of_bounded (polyBoundTerm _ PolyBound.id) hb]
      exact List.mem_map_of_mem h2
  | @basicAx _ c _ _ φ hax hm =>
      refine ⟨PolyBound.id, .basicAx hax ?_⟩
      have hEq : boundExU (polyBoundTerm c PolyBound.id) (ofBussForm φ) = φ := by
        rw [boundExU_of_bounded _ (isBounded_ofBussForm φ), toBussForm_ofBussForm]
      rw [← hEq]
      exact List.mem_map_of_mem hm
  | botL h =>
      exact ⟨PolyBound.id, .botL (List.mem_map_of_mem h)⟩
  | topR h =>
      exact ⟨PolyBound.id, .topR (List.mem_map_of_mem h)⟩
  | weaken hΓsub hΔsub _ ih =>
      obtain ⟨p, d⟩ := ih (fun γ hγ => hΓ γ (hΓsub γ hγ)) (fun δ hδ => hΔ δ (hΔsub δ hδ))
      exact ⟨p, .weaken
        (fun x hx => by
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
          exact List.mem_map_of_mem (hΓsub γ hγ))
        (fun x hx => by
          obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hx
          exact List.mem_map_of_mem (hΔsub δ hδ)) d⟩
  | eqRefl t h =>
      exact ⟨PolyBound.id, .eqRefl t (List.mem_map_of_mem h)⟩
  | eqSubst t₁ t₂ φ hφ =>
      have hb : IsBounded φ = true := isBounded_of_isFOSigma1b hφ
      have h1 : toBussForm (φ.subst (substOne t₁)) = (toBussForm φ).subst (substOne t₁) :=
        toBussForm_subst (substOne t₁) hb
      have h2 : boundExU (polyBoundTerm _ PolyBound.id) (φ.subst (substOne t₂)) =
          (toBussForm φ).subst (substOne t₂) := by
        rw [boundExU_of_bounded _ (by rw [isBounded_subst (substOne t₂)]; exact hb),
          toBussForm_subst (substOne t₂) hb]
      refine ⟨PolyBound.id, ?_⟩
      simp only [List.map_cons, toBussForm, h1, h2]
      exact .eqSubst t₁ t₂ (toBussForm φ) (isSigma1b_toBussForm hφ)
  | @negL _ _ _ _ φ _ ih =>
      have hφ : IsBounded φ = true := hΓ (.neg φ) List.mem_cons_self
      have hΓ' : AllBounded _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨p, d⟩ := ih hΓ' (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ isParikhRight_of_isBounded hφ) (hΔ _))
      simp only [List.map_cons, boundExU_of_bounded (polyBoundTerm _ p) hφ] at d
      exact ⟨p, .negL d⟩
  | negR _ ih =>
      have hφ : IsBounded _ = true := hΔ _ List.mem_cons_self
      have hΔ' : AllParikhRight _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      obtain ⟨p, d⟩ := ih (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hφ) (hΓ _)) hΔ'
      simp only [List.map_cons] at d ⊢
      exact ⟨p, .negR d⟩
  | conjL _ ih =>
      have hc := hΓ _ List.mem_cons_self
      simp only [IsBounded, Bool.and_eq_true] at hc
      have hΓ' : AllBounded _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨p, d⟩ := ih (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · exact hc.1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hc.2
          · exact hΓ' _ m2) hΔ
      exact ⟨p, .conjL d⟩
  | conjR _ _ ih1 ih2 =>
      have hc := hΔ _ List.mem_cons_self
      simp only [IsParikhRight, IsBounded, Bool.and_eq_true] at hc
      have hΔ' : AllParikhRight _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      obtain ⟨p₁, d₁⟩ := ih1 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ isParikhRight_of_isBounded hc.1) (hΔ' _))
      obtain ⟨p₂, d₂⟩ := ih2 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ isParikhRight_of_isBounded hc.2) (hΔ' _))
      simp only [List.map_cons, boundExU_of_bounded _ hc.1] at d₁
      simp only [List.map_cons, boundExU_of_bounded _ hc.2] at d₂
      let q := p₁.max p₂
      have d₁' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ d₁
      have d₂' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩ d₂
      exact ⟨q, .conjR d₁' d₂'⟩
  | disjL _ _ ih1 ih2 =>
      have hd := hΓ _ List.mem_cons_self
      simp only [IsBounded, Bool.and_eq_true] at hd
      have hΓ' : AllBounded _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨p₁, d₁⟩ := ih1
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hd.1) (hΓ' _)) hΔ
      obtain ⟨p₂, d₂⟩ := ih2
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hd.2) (hΓ' _)) hΔ
      let q := p₁.max p₂
      have d₁' := fullS12_boundExU_mono_poly (q := q) ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ d₁
      have d₂' := fullS12_boundExU_mono_poly (q := q) ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩ d₂
      exact ⟨q, .disjL d₁' d₂'⟩
  | disjR _ ih =>
      have hd := hΔ _ List.mem_cons_self
      simp only [IsParikhRight, IsBounded, Bool.and_eq_true] at hd
      have hΔ' : AllParikhRight _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      obtain ⟨p, d⟩ := ih hΓ (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | m1
        · exact isParikhRight_of_isBounded hd.1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact isParikhRight_of_isBounded hd.2
          · exact hΔ' _ m2)
      simp only [List.map_cons, boundExU_of_bounded _ hd.1, boundExU_of_bounded _ hd.2] at d
      exact ⟨p, .disjR d⟩
  | implL _ _ ih1 ih2 =>
      have hi := hΓ _ List.mem_cons_self
      simp only [IsBounded, Bool.and_eq_true] at hi
      have hΓ' : AllBounded _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨p₁, d₁⟩ := ih1 hΓ' (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ isParikhRight_of_isBounded hi.1) (hΔ _))
      obtain ⟨p₂, d₂⟩ := ih2
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hi.2) (hΓ' _)) hΔ
      simp only [List.map_cons, boundExU_of_bounded _ hi.1] at d₁
      let q := p₁.max p₂
      have d₁' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ d₁
      have d₂' := fullS12_boundExU_mono_poly (q := q) ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩ d₂
      exact ⟨q, .implL d₁' d₂'⟩
  | implR _ ih =>
      have hi := hΔ _ List.mem_cons_self
      simp only [IsParikhRight, IsBounded, Bool.and_eq_true] at hi
      have hΔ' : AllParikhRight _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      obtain ⟨p, d⟩ := ih
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hi.1) (hΓ _))
        (fun δ hδ => (List.mem_cons.mp hδ).elim
          (fun e => e ▸ isParikhRight_of_isBounded hi.2) (hΔ' _))
      simp only [List.map_cons, boundExU_of_bounded _ hi.2] at d
      exact ⟨p, .implR d⟩
  | cut A hA _ _ ih1 ih2 =>
      have hS1 : IsFOSigma1b A = true := hA.elim id (fun hlt => absurd hlt (Nat.not_lt_zero _))
      have hbA : IsBounded A = true := isBounded_of_isFOSigma1b hS1
      obtain ⟨p₁, d₁⟩ := ih1 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ isParikhRight_of_isBounded hbA) (hΔ _))
      obtain ⟨p₂, d₂⟩ := ih2
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hbA) (hΓ _)) hΔ
      simp only [List.map_cons, boundExU_of_bounded _ hbA] at d₁
      let q := p₁.max p₂
      have d₁' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ d₁
      have d₂' := fullS12_boundExU_mono_poly (q := q) ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩ d₂
      exact ⟨q, .cut (toBussForm A) d₁' d₂'⟩
  | @exBL _ _ Γ' Δ' t φ _ ih =>
      have hφ : IsBounded φ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllBounded Γ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨p, d⟩ := ih (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hφ
          · exact allBounded_map_rename Fin.succ hΓ' _ m2) (allParikhRight_map_rename Fin.succ hΔ)
      simp only [List.map_cons, toBussForm, map_toBussForm_rename Fin.succ hΓ'] at d
      let q := parikhElimPoly p t
      have hUp := fullS12_boundExU_upgrade (fullS12_parikh_elim_lift p t List.mem_cons_self) d
      rw [map_boundExU_rename Fin.succ (polyBoundTerm _ q) hΔ] at hUp
      exact ⟨q, .exBL hUp⟩
  | @exBR _ _ Γ' Δ' t φ u _ _ ih1 ih2 =>
      have hφ : IsBounded φ = true := hΔ _ List.mem_cons_self
      have hΔ' : AllParikhRight Δ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have hbSub : IsBounded (φ.subst (substOne u)) = true := by
        rw [isBounded_subst (substOne u)]; exact hφ
      obtain ⟨p₁, d₁⟩ := ih1 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ rfl) (hΔ' _))
      obtain ⟨p₂, d₂⟩ := ih2 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ isParikhRight_of_isBounded hbSub) (hΔ' _))
      simp only [List.map_cons, boundExU, toBussForm] at d₁
      simp only [List.map_cons, boundExU_of_bounded _ hbSub, toBussForm_subst (substOne u) hφ] at d₂
      let q := p₁.max p₂
      have d₁' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ d₁
      have d₂' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩ d₂
      exact ⟨q, .exBR u d₁' d₂'⟩
  | @allBL _ _ Γ' Δ' t φ u _ _ ih1 ih2 =>
      have hφ : IsBounded φ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllBounded Γ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hbSub : IsBounded (φ.subst (substOne u)) = true := by
        rw [isBounded_subst (substOne u)]; exact hφ
      obtain ⟨p₁, d₁⟩ := ih1 hΓ' (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ rfl) (hΔ _))
      obtain ⟨p₂, d₂⟩ := ih2
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hbSub) (hΓ' _)) hΔ
      simp only [List.map_cons, boundExU, toBussForm] at d₁
      simp only [List.map_cons, toBussForm_subst (substOne u) hφ] at d₂
      let q := p₁.max p₂
      have d₁' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ d₁
      have d₂' := fullS12_boundExU_mono_poly (q := q) ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩ d₂
      exact ⟨q, .allBL u d₁' d₂'⟩
  | @allBR _ _ Γ' Δ' t φ _ ih =>
      have hφ : IsBounded φ = true := hΔ _ List.mem_cons_self
      have hΔ' : AllParikhRight Δ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      obtain ⟨p, d⟩ := ih
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ rfl)
          (allBounded_map_rename Fin.succ hΓ _))
        (fun δ hδ => (List.mem_cons.mp hδ).elim
          (fun e => e ▸ isParikhRight_of_isBounded hφ)
          (allParikhRight_map_rename Fin.succ hΔ' _))
      simp only [List.map_cons, toBussForm, boundExU_of_bounded _ hφ,
        map_toBussForm_rename Fin.succ hΓ] at d
      let q := parikhElimPoly p t
      have hUp := fullS12_boundExU_upgrade_cons (fullS12_parikh_elim_lift p t List.mem_cons_self) d
      rw [map_boundExU_rename Fin.succ (polyBoundTerm _ q) hΔ'] at hUp
      exact ⟨q, .allBR hUp⟩
  | @exSharpL _ _ Γ' Δ' t φ _ ih =>
      have hφ : IsBounded φ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllBounded Γ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨p, d⟩ := ih (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hφ
          · exact allBounded_map_rename Fin.succ hΓ' _ m2) (allParikhRight_map_rename Fin.succ hΔ)
      simp only [List.map_cons, toBussForm, map_toBussForm_rename Fin.succ hΓ'] at d
      let q := parikhElimPoly p (bitLenTerm t)
      have hMem : BussForm.le (.var 0) ((bitLenTerm t).rename Fin.succ) ∈
          .le (.var 0) (bitLenTerm (t.rename Fin.succ)) ::
            toBussForm φ :: (Γ'.map toBussForm).map (·.rename Fin.succ) := by
        rw [bitLenTerm_rename]; exact List.mem_cons_self
      have hUp := fullS12_boundExU_upgrade (fullS12_parikh_elim_lift p (bitLenTerm t) hMem) d
      rw [map_boundExU_rename Fin.succ (polyBoundTerm _ q) hΔ] at hUp
      exact ⟨q, .exSharpL hUp⟩
  | @exSharpR _ _ Γ' Δ' t φ u _ _ ih1 ih2 =>
      have hφ : IsBounded φ = true := hΔ _ List.mem_cons_self
      have hΔ' : AllParikhRight Δ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have hbSub : IsBounded (φ.subst (substOne u)) = true := by
        rw [isBounded_subst (substOne u)]; exact hφ
      obtain ⟨p₁, d₁⟩ := ih1 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ rfl) (hΔ' _))
      obtain ⟨p₂, d₂⟩ := ih2 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ isParikhRight_of_isBounded hbSub) (hΔ' _))
      simp only [List.map_cons, boundExU, toBussForm] at d₁
      simp only [List.map_cons, boundExU_of_bounded _ hbSub, toBussForm_subst (substOne u) hφ] at d₂
      let q := p₁.max p₂
      have d₁' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ d₁
      have d₂' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩ d₂
      exact ⟨q, .exSharpR u d₁' d₂'⟩
  | @allSharpL _ _ Γ' Δ' t φ u _ _ ih1 ih2 =>
      have hφ : IsBounded φ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllBounded Γ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hbSub : IsBounded (φ.subst (substOne u)) = true := by
        rw [isBounded_subst (substOne u)]; exact hφ
      obtain ⟨p₁, d₁⟩ := ih1 hΓ' (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ rfl) (hΔ _))
      obtain ⟨p₂, d₂⟩ := ih2
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hbSub) (hΓ' _)) hΔ
      simp only [List.map_cons, boundExU, toBussForm] at d₁
      simp only [List.map_cons, toBussForm_subst (substOne u) hφ] at d₂
      let q := p₁.max p₂
      have d₁' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ d₁
      have d₂' := fullS12_boundExU_mono_poly (q := q) ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩ d₂
      exact ⟨q, .allSharpL u d₁' d₂'⟩
  | @allSharpR _ _ Γ' Δ' t φ _ ih =>
      have hφ : IsBounded φ = true := hΔ _ List.mem_cons_self
      have hΔ' : AllParikhRight Δ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      obtain ⟨p, d⟩ := ih
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ rfl)
          (allBounded_map_rename Fin.succ hΓ _))
        (fun δ hδ => (List.mem_cons.mp hδ).elim
          (fun e => e ▸ isParikhRight_of_isBounded hφ)
          (allParikhRight_map_rename Fin.succ hΔ' _))
      simp only [List.map_cons, toBussForm, boundExU_of_bounded _ hφ,
        map_toBussForm_rename Fin.succ hΓ] at d
      let q := parikhElimPoly p (bitLenTerm t)
      have hMem : BussForm.le (.var 0) ((bitLenTerm t).rename Fin.succ) ∈
          .le (.var 0) (bitLenTerm (t.rename Fin.succ)) ::
            (Γ'.map toBussForm).map (·.rename Fin.succ) := by
        rw [bitLenTerm_rename]; exact List.mem_cons_self
      have hUp := fullS12_boundExU_upgrade_cons
        (fullS12_parikh_elim_lift p (bitLenTerm t) hMem) d
      rw [map_boundExU_rename Fin.succ (polyBoundTerm _ q) hΔ'] at hUp
      exact ⟨q, .allSharpR hUp⟩
  | exUL _ _ => cases hΓ _ List.mem_cons_self
  | @exUR _ _ Γ' Δ' φ u _ ih =>
      have hφ : IsBounded φ = true := hΔ _ List.mem_cons_self
      have hΔ' : AllParikhRight Δ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have hbSub : IsBounded (φ.subst (substOne u)) = true := by
        rw [isBounded_subst (substOne u)]; exact hφ
      obtain ⟨p₁, d₁⟩ := ih hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ isParikhRight_of_isBounded hbSub) (hΔ' _))
      simp only [List.map_cons, boundExU_of_bounded _ hbSub, toBussForm_subst (substOne u) hφ] at d₁
      let pU := lenPoly u.toFunc
      let q := p₁.max pU
      have d₁' := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ d₁
      have hLeU : FullS12ProofAx ParikhBasicAx (Γ'.map toBussForm)
          [.le u (polyBoundTerm _ pU)] := by
        have hax := FullS12ProofAx.basicAx (Ax := ParikhBasicAx)
          (Γ := Γ'.map toBussForm) (Δ := [.le (u.subst PV1Term.var) (polyBoundTerm _ pU)])
          (.termLePoly u PV1Term.var) List.mem_cons_self
        rwa [pv1Term_subst_var] at hax
      have hLeQ : FullS12ProofAx ParikhBasicAx (Γ'.map toBussForm)
          (.le u (polyBoundTerm _ q) :: Δ'.map (boundExU (polyBoundTerm _ q))) :=
        .weaken (fun _ h => h)
          (fun x hx => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx)))
          (fullS12_leTrans_der hLeU
            (.basicAx (.polyBoundMono pU q ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
              PV1Term.var) List.mem_cons_self))
      exact ⟨q, .exBR u hLeQ d₁'⟩
  | allUL _ _ _ => cases hΓ _ List.mem_cons_self
  | allUR _ _ => cases hΔ _ List.mem_cons_self
  | @pind _ c Γ' Δ' φ t hφ _ _ ihBase ihStep =>
      have hbφ : IsBounded φ = true := isBounded_of_isFOSigma1b hφ
      have hΔ' : AllParikhRight Δ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have hb0 : IsBounded (φ.subst (substOne zeroTerm)) = true := by
        rw [isBounded_subst (substOne zeroTerm)]; exact hbφ
      have hbH : IsBounded (φ.subst (substZeroInPlace (halfTerm (.var 0)))) = true := by
        rw [isBounded_subst (substZeroInPlace (halfTerm (.var 0)))]; exact hbφ
      obtain ⟨pBase, dBase⟩ := ihBase hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ isParikhRight_of_isBounded hb0) (hΔ' _))
      obtain ⟨pStep, dStep⟩ := ihStep
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hbH)
          (allBounded_map_rename Fin.succ hΓ _))
        (fun δ hδ => (List.mem_cons.mp hδ).elim
          (fun e => e ▸ isParikhRight_of_isBounded hbφ)
          (allParikhRight_map_rename Fin.succ hΔ' _))
      simp only [List.map_cons, boundExU_of_bounded _ hb0,
        toBussForm_subst (substOne zeroTerm) hbφ] at dBase
      simp only [List.map_cons, boundExU_of_bounded _ hbφ,
        toBussForm_subst (substZeroInPlace (halfTerm (.var 0))) hbφ,
        map_toBussForm_rename Fin.succ hΓ] at dStep
      let pElim := parikhElimPoly pStep t
      let q := pBase.max pElim
      let B := polyBoundTerm c q
      let ψ : BussForm (c + 1) := .impl (.le (.var 0) (t.rename Fin.succ)) (toBussForm φ)
      have hψ : IsSigma1b ψ = true := by
        simp only [ψ, IsSigma1b, IsSigma0b, Bool.true_and, isSigma1b_toBussForm hφ]
      have hBaseSub : ψ.subst (substOne zeroTerm) =
          .impl (.le zeroTerm t) ((toBussForm φ).subst (substOne zeroTerm)) := by
        simp only [ψ, BussForm.subst, PV1Term.subst, substOne, pv1Term_substOne_rename_succ]; rfl
      have hStepSub : ψ.subst (substZeroInPlace (halfTerm (.var 0))) =
          .impl (.le (halfTerm (.var 0)) (t.rename Fin.succ))
            ((toBussForm φ).subst (substZeroInPlace (halfTerm (.var 0)))) := by
        simp only [ψ, BussForm.subst, PV1Term.subst, substZeroInPlace,
          pv1Term_substZeroInPlace_rename_succ]; rfl
      have hGoalSub : ψ.subst (substOne t) =
          .impl (.le t t) ((toBussForm φ).subst (substOne t)) := by
        simp only [ψ, BussForm.subst, PV1Term.subst, substOne, pv1Term_substOne_rename_succ]; rfl
      have dBaseQ := fullS12_boundExU_mono_poly_cons (q := q)
        ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ dBase
      have dBaseΨ : FullS12ProofAx ParikhBasicAx (Γ'.map toBussForm)
          (ψ.subst (substOne zeroTerm) :: Δ'.map (boundExU B)) := by
        rw [hBaseSub]
        exact .implR (.weaken (fun γ hγ => List.mem_cons_of_mem _ hγ) (fun _ h => h) dBaseQ)
      have dStepΨ : FullS12ProofAx ParikhBasicAx
          (ψ.subst (substZeroInPlace (halfTerm (.var 0))) ::
            (Γ'.map toBussForm).map (·.rename Fin.succ))
          (ψ :: (Δ'.map (boundExU B)).map (·.rename Fin.succ)) := by
        rw [hStepSub]
        refine .implR ?_
        have hImplAtHead :
            FullS12ProofAx ParikhBasicAx
              (.impl (.le (halfTerm (.var 0)) (t.rename Fin.succ))
                ((toBussForm φ).subst (substZeroInPlace (halfTerm (.var 0)))) ::
                .le (.var 0) (t.rename Fin.succ) :: (Γ'.map toBussForm).map (·.rename Fin.succ))
              (toBussForm φ :: (Δ'.map (boundExU B)).map (·.rename Fin.succ)) := by
          refine .implL ?_ ?_
          · exact .weaken (fun _ h => h)
              (fun x hx => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx)))
              (fullS12_leTrans_der
                (.basicAx (.basic (.halfLe (.var 0))) List.mem_cons_self)
                (.ax List.mem_cons_self List.mem_cons_self))
          · let ΓStep : List (BussForm (c + 1)) :=
              (toBussForm φ).subst (substZeroInPlace (halfTerm (.var 0))) ::
                .le (.var 0) (t.rename Fin.succ) :: (Γ'.map toBussForm).map (·.rename Fin.succ)
            have dStepW : FullS12ProofAx ParikhBasicAx ΓStep
                (toBussForm φ ::
                  (Δ'.map (·.rename Fin.succ)).map (boundExU (polyBoundTerm _ pStep))) :=
              .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim
                (fun e => List.mem_cons.mpr (Or.inl e))
                (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
                (fun _ h => h) dStep
            have hLift1 := fullS12_parikh_elim_lift (Γ₁ := ΓStep) pStep t
              (List.mem_cons_of_mem _ List.mem_cons_self)
            have hLift2 : FullS12ProofAx ParikhBasicAx (ΓStep.map (·.rename Fin.succ))
                [.le (((polyBoundTerm c pElim).rename Fin.succ).rename Fin.succ)
                  ((B.rename Fin.succ).rename Fin.succ)] := by
              rw [polyBoundTerm_rename_succ_succ, polyBoundTerm_rename_succ_succ]
              exact .basicAx
                (.polyBoundMono pElim q ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
                  (fun i => .var i.succ.succ)) List.mem_cons_self
            have hUp := fullS12_boundExU_upgrade_cons (fullS12_leTrans_der hLift1 hLift2) dStepW
            rwa [map_boundExU_rename Fin.succ B hΔ'] at hUp
        exact .weaken (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))
          (fun _ h => h) hImplAtHead
      have dPind : FullS12ProofAx ParikhBasicAx (Γ'.map toBussForm)
          (ψ.subst (substOne t) :: Δ'.map (boundExU B)) :=
        .pind ψ t hψ dBaseΨ dStepΨ
      rw [hGoalSub] at dPind
      have hbT : IsBounded (φ.subst (substOne t)) = true := by
        rw [isBounded_subst (substOne t)]; exact hbφ
      refine ⟨q, ?_⟩
      simp only [List.map_cons, boundExU_of_bounded _ hbT, toBussForm_subst (substOne t) hbφ]
      exact .cut (.impl (.le t t) ((toBussForm φ).subst (substOne t)))
        (.weaken (fun _ h => h)
          (fun x hx => (List.mem_cons.mp hx).elim
            (fun e => List.mem_cons.mpr (Or.inl e))
            (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) dPind)
        (.implL (.basicAx (.basic (.leRefl t)) List.mem_cons_self)
          (.ax List.mem_cons_self List.mem_cons_self))

/-- **Parikh's (1971) Bounding Theorem (Syntactic Form, Choice-Free):**
From any unrestricted first-order `FOS12Proof ParikhBasicAx [] [.exU φ]` of an unbounded
existential `∃ y, φ(y, x)` (`φ` bounded, possibly using arbitrary unbounded high-rank cuts),
extracts an explicit syntactic `PV₁` bounding term `t : PV1Term false ctx` and a bounded
derivation `FullS12ProofAx ParikhBasicAx [] [.exB t (toBussForm φ)]`. -/
theorem parikh_bounding_syntactic {ctx : Nat} {φ : FOForm (ctx + 1)} (hφ : IsBounded φ = true)
    (π : FOS12Proof ParikhBasicAx [] [.exU φ]) :
    ∃ t : PV1Term false ctx,
      FullS12ProofAx ParikhBasicAx [] [.exB t (toBussForm φ)] := by
  obtain ⟨h, d0⟩ := foS12_free_cut_elimination parikhBasicAxSpec π
  obtain ⟨p, dp⟩ := parikh_bounding_lemma (fun _ h => False.elim (List.not_mem_nil h))
    (fun δ hδ => (List.mem_singleton.mp hδ) ▸ hφ) d0
  exact ⟨polyBoundTerm ctx p, dp⟩

/-- **Parikh's (1971) Bounding Theorem over `BussBasicAx` (Syntactic Form, Choice-Free):**
Specializes `parikh_bounding_syntactic` to unrestricted `FOS12Proof BussBasicAx` derivations. -/
theorem parikh_bounding_syntactic_basic {ctx : Nat} {φ : BussForm (ctx + 1)}
    (π : FOS12Proof BussBasicAx [] [.exU (ofBussForm φ)]) :
    ∃ t : PV1Term false ctx, FullS12ProofAx ParikhBasicAx [] [.exB t φ] := by
  obtain ⟨t, dt⟩ := parikh_bounding_syntactic (isBounded_ofBussForm φ) (foS12_basic_to_parikh π)
  rw [toBussForm_ofBussForm] at dt
  exact ⟨t, dt⟩

private theorem evalTermPure_substOne_consEnv {ctx : Nat} (ρ : Fin ctx → Nat)
    (u : PV1Term false ctx) :
    (fun i : Fin (ctx + 1) => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
  funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

private theorem evalTermPure_substZeroInPlace_consEnv {ctx : Nat} (ρ : Fin ctx → Nat) (n : Nat)
    (u : PV1Term false (ctx + 1)) :
    (fun i : Fin (ctx + 1) => evalTermPure (consEnv n ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv n ρ) u) ρ := by
  funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

private theorem evalTermPure_rename_succ_consEnv {ctx : Nat} (ρ : Fin ctx → Nat) (n : Nat)
    (t : PV1Term false ctx) :
    evalTermPure (consEnv n ρ) (t.rename Fin.succ) = evalTermPure ρ t := by
  simp only [evalTermPure, evalTerm_rename]; rfl

/-- Standard-model soundness of `FullS12ProofAx Ax` for any sound `BasicAxSpec Ax` (including
`BussBasicAx` and `ParikhBasicAx`). -/
theorem fullS12_sound {Ax : ∀ ctx, BussForm ctx → Prop} (hAxSpec : BasicAxSpec Ax)
    (hAxSound : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx},
      Ax ctx φ → evalSigma0b ρ φ = true)
    {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : FullS12ProofAx Ax Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ := by
  induction π with
  | ax h1 h2 => intro ρ hΓ; exact ⟨_, h2, hΓ _ h1⟩
  | basicAx hax hm =>
      intro ρ _
      exact ⟨_, hm, (evalSigma0b_iff_sat ρ (hAxSpec.isSigma0b hax)).mp (hAxSound ρ hax)⟩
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
      rw [sat_subst, evalTermPure_substOne_consEnv, ← heq, ← evalTermPure_substOne_consEnv,
        ← sat_subst]
      exact hsat
  | negL _ ih =>
      intro ρ hΓ
      have hneg : ¬ Sat ρ _ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact False.elim (hneg hsat)
      · exact ⟨δ, hm, hsat⟩
  | negR _ ih =>
      intro ρ hΓ
      rcases Classical.em (Sat ρ _) with hp | hnp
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
  | implR _ ih =>
      intro ρ hΓ
      rcases Classical.em (Sat ρ _) with hp | hnp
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
          rwa [evalTermPure_rename_succ_consEnv]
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
        · rw [sat_subst, evalTermPure_substOne_consEnv] at hs₂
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
            rw [sat_subst, evalTermPure_substOne_consEnv]
            exact hall (evalTermPure ρ u) hs₁)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ₁, hm₁, hs₁⟩
  | @allBR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases Classical.em (∀ y, y ≤ evalTermPure ρ t → Sat (consEnv y ρ) φ) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · have hex : ∃ y, y ≤ evalTermPure ρ t ∧ ¬ Sat (consEnv y ρ) φ :=
          Classical.byContradiction fun hne =>
            hnot (fun y hy => Classical.byContradiction fun hns => hne ⟨y, hy, hns⟩)
        obtain ⟨y, hyLe, hyNot⟩ := hex
        obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalTermPure (consEnv y ρ) (t.rename Fin.succ)
            rwa [evalTermPure_rename_succ_consEnv]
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
          rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ_consEnv]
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
        · rw [sat_subst, evalTermPure_substOne_consEnv] at hs₂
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
            rw [sat_subst, evalTermPure_substOne_consEnv]
            have hs₁' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
              simpa only [Sat, evalTermPure_bitLenTerm] using hs₁
            exact hall (evalTermPure ρ u) hs₁')
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ₁, hm₁, hs₁⟩
  | @allSharpR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases Classical.em (∀ y, y ≤ bitLen (evalTermPure ρ t) → Sat (consEnv y ρ) φ) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · have hex : ∃ y, y ≤ bitLen (evalTermPure ρ t) ∧ ¬ Sat (consEnv y ρ) φ :=
          Classical.byContradiction fun hne =>
            hnot (fun y hy => Classical.byContradiction fun hns => hne ⟨y, hy, hns⟩)
        obtain ⟨y, hyLe, hyNot⟩ := hex
        obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
            rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ_consEnv]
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
                · rw [sat_subst, evalTermPure_substOne_consEnv] at hsat
                  exact Or.inl hsat
                · exact Or.inr ⟨δ, hm, hsat⟩
            | succ m =>
                have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (Nat.le_refl 2)
                rcases ih ((m + 1) / 2) hlt with hhalf | hside
                · obtain ⟨δ, hδ, hsat⟩ := ihStep (consEnv (m + 1) ρ) (fun γ hγ => by
                    rcases List.mem_cons.mp hγ with rfl | m1
                    · rw [sat_subst, evalTermPure_substZeroInPlace_consEnv]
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
        rw [sat_subst, evalTermPure_substOne_consEnv]; exact hsat
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩

/-- **Parikh's (1971) Bounding Theorem (Syntactic + Standard-Model Form):**
For any bounded formula `φ : BussForm (ctx + 1)` and any unrestricted first-order derivation
`FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)]` (allowing arbitrary unbounded/high-rank cuts),
there exists an explicit `PV₁` term `t : PV1Term false ctx` such that:
1. `FullS12ProofAx ParikhBasicAx [] [.exB t φ]` (syntactic bounded proof), and
2. `∀ ρ : Fin ctx → Nat, ∃ y ≤ evalTermPure ρ t, Sat (consEnv y ρ) φ` (standard-model bound). -/
theorem parikh_bounding_theorem {ctx : Nat} {φ : BussForm (ctx + 1)}
    (π : FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)]) :
    ∃ t : PV1Term false ctx,
      FullS12ProofAx ParikhBasicAx [] [.exB t φ] ∧
      ∀ ρ : Fin ctx → Nat, ∃ y : Nat, y ≤ evalTermPure ρ t ∧ Sat (consEnv y ρ) φ := by
  obtain ⟨t, dt⟩ := parikh_bounding_syntactic (isBounded_ofBussForm φ) π
  rw [toBussForm_ofBussForm] at dt
  refine ⟨t, dt, fun ρ => ?_⟩
  obtain ⟨δ, hδ, hsat⟩ := fullS12_sound parikhBasicAxSpec parikhBasicAx_sound dt ρ (fun _ h => nomatch h)
  rw [List.mem_singleton.mp hδ] at hsat
  exact hsat

/-- **Parikh's (1971) Bounding Theorem over `BussBasicAx`:**
Every unrestricted first-order `FOS12Proof BussBasicAx [] [.exU (ofBussForm φ)]` of an unbounded
existential over a bounded matrix `φ` yields an explicit `PV₁` bounding term `t` satisfying both
syntactic `ParikhBasicAx`-provability and standard-model bounded satisfaction. -/
theorem parikh_bounding_theorem_basic {ctx : Nat} {φ : BussForm (ctx + 1)}
    (π : FOS12Proof BussBasicAx [] [.exU (ofBussForm φ)]) :
    ∃ t : PV1Term false ctx,
      FullS12ProofAx ParikhBasicAx [] [.exB t φ] ∧
      ∀ ρ : Fin ctx → Nat, ∃ y : Nat, y ≤ evalTermPure ρ t ∧ Sat (consEnv y ρ) φ :=
  parikh_bounding_theorem (foS12_basic_to_parikh π)

/-! ## Section 3: Unrestricted Buss Witnessing Corollaries, Examples, and Synthesis -/

/-- **Unrestricted Buss (1986) `Σ₁ᵇ` Witnessing Theorem for Full Classical `S¹₂`:**
Every unrestricted `FullS12Proof Γ Δ` (with arbitrary high-rank non-`Σ₁ᵇ` cuts) of a `Σ₁ᵇ`
sequent yields an explicit pure Cobham `PV₁` witnessing function `f : PV1Func false (ctx + 1)`. -/
theorem full_s12_sigma1b_witnessing_pv1 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ) (π : FullS12Proof Γ Δ) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ = true → witnessAny ρ (evalPV1Pure f (consEnv w ρ)) Δ = true :=
  s12_sigma1b_witnessing_pv1 (fullS12_free_cut_elimination hΓ hΔ π)

/-- **Unrestricted Buss (1986) `Σ₁ᵇ` Witnessing Theorem for Full Intuitionistic `IS¹₂`:**
Every unrestricted `FullIS12Proof Γ C` (with arbitrary high-rank non-`Σ₁ᵇ` cuts) of a `Σ₁ᵇ`
sequent yields an explicit pure Cobham `PV₁` witnessing function `f : PV1Func false (ctx + 1)`. -/
theorem full_is12_sigma1b_witnessing_pv1 {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (hΓ : AllSigma1b Γ) (hC : IsSigma1b C = true) (π : FullIS12Proof Γ C) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ = true → witnessBool ρ (evalPV1Pure f (consEnv w ρ)) C = true :=
  is12_sigma1b_witnessing_pv1 (fullIS12_free_cut_elimination hΓ hC π)

/-- **Unrestricted `PV₁` Term Witness Extraction for Full Classical `S¹₂` (`∀Σ₁ᵇ`):**
Every unrestricted `FullS12Proof [] [.exB t φ]` (`φ ∈ Σ₁ᵇ`) yields an explicit syntactic `PV₁`
witness term `f : PV1Term false ctx`. -/
theorem full_s12_witnessing_extracts_pv1 {ctx : Nat} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (hφ : IsSigma1b φ = true) (π : FullS12Proof [] [.exB t φ]) :
    ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
      evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ :=
  s12_witnessing_extracts_pv1 hφ
    (fullS12_free_cut_elimination (fun _ h => nomatch h)
      (fun _ hδ => (List.mem_singleton.mp hδ) ▸ hφ) π)

/-- **Unrestricted `PV₁` Term Witness Extraction for Full Intuitionistic `IS¹₂` (`∀Σ₁ᵇ`):**
Every unrestricted `FullIS12Proof [] (.exB t φ)` (`φ ∈ Σ₁ᵇ`) yields an explicit syntactic `PV₁`
witness term `f : PV1Term false ctx`. -/
theorem full_is12_witnessing_extracts_pv1 {ctx : Nat} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (hφ : IsSigma1b φ = true) (π : FullIS12Proof [] (.exB t φ)) :
    ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
      evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ :=
  is12_witnessing_extracts_pv1 hφ
    (fullIS12_free_cut_elimination (fun _ h => nomatch h) hφ π)

/-- **Unrestricted First-Order `FOS12Proof` Witness Extraction (`PV₁` Term):**
Even when an `S¹₂` proof of `∃y ≤ t(x), φ(y, x)` (`φ ∈ Σ₁ᵇ`) uses arbitrary unbounded first-order
cuts (`∃`, `∀`, arbitrary `Σ^b_k`/`Π^b_k` formulas), free-cut elimination and Buss witnessing
extract an explicit syntactic `PV₁` witness term `f : PV1Term false ctx`. -/
theorem fo_s12_witnessing_extracts_pv1 {ctx : Nat} {t : PV1Term false ctx}
    {φ : BussForm (ctx + 1)} (hφ : IsSigma1b φ = true)
    (π : FOS12Proof BussBasicAx [] [ofBussForm (.exB t φ)]) :
    ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
      evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ :=
  s12_witnessing_extracts_pv1 hφ
    (foS12_free_cut_elimination_to_s12 (Γ := []) (Δ := [.exB t φ])
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ hδ => (List.mem_singleton.mp hδ) ▸ hφ) π)

/-- **Unrestricted `FullS12Proof` Witnessing → Physical Clocked `BinaryMachine` `FP`:**
Every unrestricted `FullS12Proof [] [.exB t φ]` (`φ ∈ Σ₁ᵇ`) yields a genuine polynomial-time
clocked `BinaryMachine` transducer `g : Word → Word` (`BMPolyTimeFn g`). -/
theorem full_s12_witnessing_extracts_bm_fp {t : PV1Term false 1} {φ : BussForm 2}
    (hφ : IsSigma1b φ = true) (π : FullS12Proof [] [.exB t φ]) :
    ∃ g : Word → Word, BMPolyTimeFn g ∧
      ∀ x : Nat,
        let y := bitsToNat (g (natToBits x))
        y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ :=
  s12_witnessing_extracts_bm_fp hφ
    (fullS12_free_cut_elimination (fun _ h => nomatch h)
      (fun _ hδ => (List.mem_singleton.mp hδ) ▸ hφ) π)

/-- **Unrestricted `FullIS12Proof` Witnessing → Physical Clocked `BinaryMachine` `FP`:**
Every unrestricted `FullIS12Proof [] (.exB t φ)` (`φ ∈ Σ₁ᵇ`) yields a genuine polynomial-time
clocked `BinaryMachine` transducer `g : Word → Word` (`BMPolyTimeFn g`). -/
theorem full_is12_witnessing_extracts_bm_fp {t : PV1Term false 1} {φ : BussForm 2}
    (hφ : IsSigma1b φ = true) (π : FullIS12Proof [] (.exB t φ)) :
    ∃ g : Word → Word, BMPolyTimeFn g ∧
      ∀ x : Nat,
        let y := bitsToNat (g (natToBits x))
        y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ :=
  is12_witnessing_extracts_bm_fp hφ
    (fullIS12_free_cut_elimination (fun _ h => nomatch h) (show IsSigma1b (.exB t φ) = true from hφ)
      π)

/-- **`∀Σ₁ᵇ` Conservativity of Unrestricted `FullS12Proof` and `FullIS12Proof` over `PV₁`:**
1. Every unrestricted `FullS12Proof [] [.exB t φ]` (`φ ∈ Σ₁ᵇ`) is witnessed by a `PV₁` term;
2. Every unrestricted `FullIS12Proof` reduces to `IS12Proof` on `Σ₁ᵇ` sequents and embeds into
   `FullS12Proof`;
3. Every `S12Proof` embeds into `FullS12Proof` and every `PV1SeqProof` embeds into `FullS12Proof`. -/
theorem full_s12_forall_sigma1b_conservative_over_pv1 :
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      IsSigma1b φ = true → FullS12Proof [] [.exB t φ] →
        ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
          evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ) ∧
    (∀ {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx},
      AllSigma1b Γ → IsSigma1b C = true → FullIS12Proof Γ C → IS12Proof Γ C) ∧
    (∀ {ctx : Nat} {Γ Δ : List (PV1QFFormula false ctx)},
      PV1SeqProof false Γ Δ .bot → FullS12Proof (Γ.map ofPV1QF) (Δ.map ofPV1QF)) :=
  ⟨fun hφ π => full_s12_witnessing_extracts_pv1 hφ π,
   fun hΓ hC π => fullIS12_free_cut_elimination hΓ hC π,
   fun π => s12_to_fullS12 (pv1_qf_embeds_into_s12 π)⟩

/-- **Unrestricted `FullS12Proof` Circuit Lower Bound → Physical `BinaryMachine` Refuter:**
Discharges `AvoidAndIntuitionisticBounds.IS12CircuitBoundWitness` directly from an unrestricted
classical `FullS12Proof [] [.exB bound φ]` with arbitrary high-rank cuts. -/
theorem full_s12_circuit_bound_extracts_bm_refuter
    (L : Word → Bool) (S : Nat → Nat)
    {bound : PV1Term false 1} {φ : BussForm 2} (hφ : IsSigma1b φ = true)
    (hSound : ∀ (u : Word) (y : Nat),
      Sat (consEnv y (fun _ => encodeWordNZ u)) φ →
      (circuitRefuteSearch L S).rel u (decodeWordNZ y))
    (π : FullS12Proof [] [.exB bound φ]) :
    ∃ refuter : Word → Word,
      BMPolyTimeFn refuter ∧
      PolyTimeFn refuter ∧
      InBMFP (circuitRefuteSearch L S) ∧
      InFP (circuitRefuteSearch L S) ∧
      Nonempty (IS12CircuitBoundWitness L S) ∧
      (∀ {n : Nat} {C : OracleCircuit.Circuit},
        C.WellFormed → C.varCount = n → (OracleCircuit.encode C).length ≤ S n →
        let x := refuter (pairWord (List.replicate n true) (OracleCircuit.encode C))
        x.length = n ∧ evalPure C x ≠ L x) :=
  s12_circuit_lower_bound_extracts_bm_refuter L S hφ hSound
    (fullS12_free_cut_elimination (fun _ h => nomatch h)
      (fun _ hδ => (List.mem_singleton.mp hδ) ▸ (show IsSigma1b (.exB bound φ) = true from hφ)) π)

/-- **Unrestricted `FullIS12Proof` Circuit Lower Bound → Physical `BinaryMachine` Refuter:**
Discharges `AvoidAndIntuitionisticBounds.IS12CircuitBoundWitness` directly from an unrestricted
intuitionistic `FullIS12Proof [] (.exB bound φ)` with arbitrary high-rank cuts. -/
theorem full_is12_circuit_bound_extracts_bm_refuter
    (L : Word → Bool) (S : Nat → Nat)
    {bound : PV1Term false 1} {φ : BussForm 2} (hφ : IsSigma1b φ = true)
    (hSound : ∀ (u : Word) (y : Nat),
      Sat (consEnv y (fun _ => encodeWordNZ u)) φ →
      (circuitRefuteSearch L S).rel u (decodeWordNZ y))
    (π : FullIS12Proof [] (.exB bound φ)) :
    ∃ refuter : Word → Word,
      BMPolyTimeFn refuter ∧
      PolyTimeFn refuter ∧
      InBMFP (circuitRefuteSearch L S) ∧
      InFP (circuitRefuteSearch L S) ∧
      Nonempty (IS12CircuitBoundWitness L S) ∧
      (∀ {n : Nat} {C : OracleCircuit.Circuit},
        C.WellFormed → C.varCount = n → (OracleCircuit.encode C).length ≤ S n →
        let x := refuter (pairWord (List.replicate n true) (OracleCircuit.encode C))
        x.length = n ∧ evalPure C x ≠ L x) :=
  is12_circuit_lower_bound_extracts_bm_refuter L S hφ hSound
    (fullIS12_free_cut_elimination (fun _ h => nomatch h)
      (show IsSigma1b (.exB bound φ) = true from hφ) π)

/-- **Unrestricted `FullIS12Proof` Superpolynomial `SAT` Lower Bound → White-Box Uniform `SAT`
Refuter & `SAT ∉ P`:**
Lifts `is12_sat_circuit_bound_collapses_to_uniform_sat_refuter` to full unrestricted intuitionistic
`FullIS12Proof` derivations with arbitrary high-rank cuts. -/
theorem full_is12_sat_circuit_bound_collapses_to_uniform_sat_refuter
    {S : Nat → Nat} {bound : PV1Term false 1} {φ : BussForm 2}
    (hφ : IsSigma1b φ = true)
    (hSound : ∀ (u : Word) (y : Nat),
      Sat (consEnv y (fun _ => encodeWordNZ u)) φ →
      (satCircuitRefuteSearch S).rel u (decodeWordNZ y))
    (hS_superpoly : ∀ c₀ k₀ : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → c₀ * (n + 1) ^ k₀ ≤ S n)
    (π : FullIS12Proof [] (.exB bound φ)) :
    InBMFP (satCircuitRefuteSearch S) ∧
    ¬ SATCertificate.InP SATCertificate.satWord ∧
    (∀ M : Word → Bool, SATCertificate.InP M →
      ∃ (c₀ k₀ n₀ : Nat) (f : Word → Word), PolyTimeFn f ∧
        ∀ n : Nat, n₀ ≤ n → ∃ C : OracleCircuit.Circuit,
          C.WellFormed ∧ C.varCount = n ∧ (OracleCircuit.encode C).length ≤ c₀ * (n + 1) ^ k₀ ∧
          (∀ z : Word, z.length = n → evalPure C z = M z) ∧
          let x := f (pairWord (List.replicate n true) (OracleCircuit.encode C))
          x.length = n ∧ M x ≠ SATCertificate.satWord x) :=
  is12_sat_circuit_bound_collapses_to_uniform_sat_refuter hφ hSound hS_superpoly
    (fullIS12_free_cut_elimination (fun _ h => nomatch h)
      (show IsSigma1b (.exB bound φ) = true from hφ) π)

/-- Concrete non-vacuous `FullIS12Proof` derivation that genuinely cuts on a non-`Σ₁ᵇ` (`Π₂ᵇ`)
formula `A = ∀y ≤ x, ∃z ≤ y, z = y` (`IsSigma1b A = false`), and eliminates that free cut via
`fullIS12_free_cut_elimination` into `IS12Proof`. -/
theorem concrete_full_is12_high_rank_cut_example :
    ∃ A : BussForm 1,
      IsSigma1b A = false ∧
      FullIS12Proof ([] : List (BussForm 1)) (.exB (.var 0) (.eq (.var 0) (.var 1))) ∧
      IS12Proof ([] : List (BussForm 1)) (.exB (.var 0) (.eq (.var 0) (.var 1))) := by
  let A : BussForm 1 := .allB (.var 0) (.exB (.var 0) (.eq (.var 0) (.var 1)))
  have hA : IsSigma1b A = false := rfl
  have hLeft : FullIS12Proof ([] : List (BussForm 1)) A := by
    refine .allBR ?_
    have hEq : (BussForm.eq (.var 0) (.var 1) : BussForm 3).subst
        (substOne (PV1Term.var (b := false) (ctx := 2) 0)) = .eq (.var 0) (.var 0) := rfl
    exact .exBR (.var 0) (.basicAx (.leRefl (.var 0))) (hEq ▸ .eqRefl (.var 0))
  have hRight : FullIS12Proof [A] (.exB (.var 0) (.eq (.var 0) (.var 1))) := by
    have hSub : (BussForm.exB (.var 0) (.eq (.var 0) (.var 1)) : BussForm 2).subst
        (substOne (PV1Term.var (b := false) (ctx := 1) 0)) =
        .exB (.var 0) (.eq (.var 0) (.var 1)) := rfl
    exact .allBL (.var 0) (.basicAx (.leRefl (.var 0))) (hSub ▸ .ax List.mem_cons_self)
  have hFull : FullIS12Proof ([] : List (BussForm 1)) (.exB (.var 0) (.eq (.var 0) (.var 1))) :=
    .cut A hLeft hRight
  exact ⟨A, hA, hFull, fullIS12_free_cut_elimination (fun _ h => nomatch h) rfl hFull⟩

/-- Concrete non-vacuous `FOS12Proof BussBasicAx` derivation that genuinely cuts on an unbounded
first-order `∀y ∃z, z = y` formula (`IsBounded = false`), and extracts an explicit `PV₁` bounding
term via `parikh_bounding_theorem_basic`. -/
theorem concrete_fo_s12_unbounded_cut_example :
    ∃ (A : FOForm 1) (t : PV1Term false 1),
      IsBounded A = false ∧
      FOS12Proof BussBasicAx ([] : List (FOForm 1)) [.exU (ofBussForm (.eq (.var 0) (.var 1)))] ∧
      FullS12ProofAx ParikhBasicAx [] [.exB t (.eq (.var 0) (.var 1))] ∧
      ∀ ρ : Fin 1 → Nat, ∃ y : Nat, y ≤ evalTermPure ρ t ∧ Sat (consEnv y ρ) (.eq (.var 0) (.var 1)) := by
  let A : FOForm 1 := .allU (.exU (ofBussForm (.eq (.var 0) (.var 1))))
  have hLeft : FOS12Proof BussBasicAx ([] : List (FOForm 1))
      [A, .exU (ofBussForm (.eq (.var 0) (.var 1)))] := by
    refine .weaken (fun _ h => h) (fun x hx => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx)))
      (.allUR ?_)
    have hEq : (ofBussForm (BussForm.eq (.var 0) (.var 1) : BussForm 3)).subst
        (substOne (PV1Term.var (b := false) (ctx := 2) 0)) = .eq (.var 0) (.var 0) := rfl
    exact .exUR (.var 0) (hEq ▸ .eqRefl (.var 0) List.mem_cons_self)
  have hRight : FOS12Proof BussBasicAx [A] [.exU (ofBussForm (.eq (.var 0) (.var 1)))] := by
    have hSub : (FOForm.exU (ofBussForm (.eq (.var 0) (.var 1))) : FOForm 2).subst
        (substOne (PV1Term.var (b := false) (ctx := 1) 0)) =
        .exU (ofBussForm (.eq (.var 0) (.var 1))) := rfl
    exact .allUL (.var 0) (hSub ▸ .ax List.mem_cons_self List.mem_cons_self)
  have hFO : FOS12Proof BussBasicAx ([] : List (FOForm 1))
      [.exU (ofBussForm (.eq (.var 0) (.var 1)))] :=
    .cut A hLeft hRight
  obtain ⟨t, hSyn, hSem⟩ := parikh_bounding_theorem_basic hFO
  exact ⟨A, t, rfl, hFO, hSyn, hSem⟩

/-- **Unified Synthesis Theorem for Gentzen–Buss Free-Cut Elimination and Parikh Bounding:**
Packages:
1. Full classical `FullS12Proof → S12Proof` free-cut elimination;
2. Full intuitionistic `FullIS12Proof → IS12Proof` free-cut elimination;
3. Unrestricted first-order `FOS12Proof → S12Proof` free-cut elimination on `Σ₁ᵇ` sequents;
4. Parikh's (1971) Bounding Theorem extracting explicit `PV₁` bounds from unbounded existential
   proofs;
5. Unrestricted `FullS12Proof` / `FullIS12Proof` `BinaryMachine` `FP` witness extraction and
   `∀Σ₁ᵇ`-conservativity over `PV₁`. -/
theorem s12_free_cut_elimination_synthesis :
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
      AllSigma1b Γ → AllSigma1b Δ → FullS12Proof Γ Δ → S12Proof Γ Δ) ∧
    (∀ {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx},
      AllSigma1b Γ → IsSigma1b C = true → FullIS12Proof Γ C → IS12Proof Γ C) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
      AllSigma1b Γ → AllSigma1b Δ →
        FOS12Proof BussBasicAx (Γ.map ofBussForm) (Δ.map ofBussForm) → S12Proof Γ Δ) ∧
    (∀ {ctx : Nat} {φ : BussForm (ctx + 1)},
      FOS12Proof BussBasicAx [] [.exU (ofBussForm φ)] →
        ∃ t : PV1Term false ctx,
          FullS12ProofAx ParikhBasicAx [] [.exB t φ] ∧
          ∀ ρ : Fin ctx → Nat, ∃ y : Nat, y ≤ evalTermPure ρ t ∧ Sat (consEnv y ρ) φ) ∧
    (∀ {t : PV1Term false 1} {φ : BussForm 2},
      IsSigma1b φ = true → FullS12Proof [] [.exB t φ] →
        ∃ g : Word → Word, BMPolyTimeFn g ∧
          ∀ x : Nat,
            let y := bitsToNat (g (natToBits x))
            y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ) :=
  ⟨fun hΓ hΔ π => fullS12_free_cut_elimination hΓ hΔ π,
   fun hΓ hC π => fullIS12_free_cut_elimination hΓ hC π,
   fun hΓ hΔ π => foS12_free_cut_elimination_to_s12 hΓ hΔ π,
   fun π => parikh_bounding_theorem_basic π,
   fun hφ π => full_s12_witnessing_extracts_bm_fp hφ π⟩

end PNP.S12FreeCutElimination
