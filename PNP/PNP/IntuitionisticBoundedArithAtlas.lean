/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IS12PolyTimeWitnessing
import PNP.FriedmanS12ConservationOverIS12
import PNP.CookUrquhartIPVOmegaRealizability
import PNP.IntuitionisticVsClassicalFregeSeparation

/-!
# Atlas: Classical versus Intuitionistic Bounded Arithmetic (`S¹₂` versus `IS¹₂`)

This module assembles the results of `PNP.IntuitionisticS12Core`,
`PNP.IS12PolyTimeWitnessing`, and `PNP.FriedmanS12ConservationOverIS12` into a single
classical-versus-intuitionistic picture of Buss's bounded arithmetic (Buss,
*Ann. Pure Appl. Logic* 30(1):73–101, 1986, `doi:10.1016/0168-0072(86)90049-1`; Cook and
Urquhart, *Ann. Pure Appl. Logic* 63(2):103–200, 1993, `doi:10.1016/0168-0072(93)90044-E`;
Friedman, *J. Symbolic Logic* 43(3):480–482, 1978), and relates it to the published
`PNP.CookUrquhartIPVOmegaRealizability`, `PNP.BussS12Witnessing`, `PNP.PV1BoundedArithmetic`,
and `PNP.IntuitionisticVsClassicalFregeSeparation` developments.

## Contents

1. **Section 1 — The `∀Σ₁ᵇ` side (`s12_is12_forall_sigma1b_spectrum`).** Intuitionistic
   proofs are classical proofs; positive existential theorems of induction-free classical
   `S12Full` are induction-free intuitionistic theorems (Friedman); with `Σ₁ᵇ`-`PIND`, positive
   existential classical theorems are intuitionistically provable under a double negation and
   are theorems of `IS12NA` (Friedman with the translated induction scheme); and both Buss's
   classical normal-form `S¹₂` and the feasible fragment of `IS¹₂` have `Σ₁ᵇ` witnessing in
   polynomial time.
2. **Section 2 — The excluded-middle side (`is12_vs_s12_lem_dichotomy`).** Classical `S12Full`
   proves `φ ∨ ¬φ` for every bounded formula; the feasible fragment proves `¬¬(φ ∨ ¬φ)` for every
   formula; but a feasible proof of `∀x (φ(x) ∨ ¬φ(x))` makes `φ` decidable by a `PV₁` function.
   Consequently (`is12_feas_strictly_weaker_on_lem`), the feasible fragment fails to prove the
   excluded middle for every predicate that is not `PV₁`-decidable, while `S12Full` proves it.
3. **Section 3 — `SAT` (`is12_proves_sat_lem_implies_sat_in_p`).** If the feasible fragment
   proves the excluded middle for any bounded formula defining the Boolean satisfiability
   language `PNP.SATCertificate.satWord` (on the injective word coding `encodeWordNZ`), then
   `SAT` is decided by an explicit `PV₁` function, compiled to a polynomial-time
   `BinaryMachine` transducer; by the Cook–Levin theorem this would give `P = NP`.
4. **Section 4 — The grand atlas (`intuitionistic_bounded_arithmetic_grand_atlas`)**, which also
   records the parallel feasible disjunction property of Cook–Urquhart's higher-type `IPV^ω`,
   the embedding of quantifier-free `PV₁` into `S12Full`, and the line-preserving embedding of
   intuitionistic into classical propositional Frege systems.

## Scope Notes

- The `∀Σ₁ᵇ`-conservativity of `S¹₂` over `IS¹₂` *with* `Σ₁ᵇ`-`PIND` (Buss 1986) is obtained in
  the literature by formalizing the witnessing argument inside `IS¹₂`; that reflection argument
  is not mechanized here. Section 1 records exactly what is mechanized, with the induction
  class of each target: induction-free Friedman conservativity (target: no induction),
  double-negation conservativity with induction (target `IS12NN`), Friedman conservativity with
  induction (target `IS12NA`), and polynomial-time witnessing for both theories.
- The Cook–Levin step from `SAT ∈ P` to `P = NP` is not re-mechanized in this module.
-/

namespace PNP.IntuitionisticBoundedArithAtlas

open PNP.PV1BoundedArithmetic PNP.BussS12Witnessing PNP.IntuitionisticS12Core
open PNP.IS12PolyTimeWitnessing PNP.FriedmanS12ConservationOverIS12
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)
open PNP.HeytingRefutationLattice (bitsToNat encodeWordNZ decodeWordNZ)
open PNP.WindowCollapseAndMetaComplexity (natToBits)

/-! ## Section 1: The `∀Σ₁ᵇ` Side -/

/-- **The `∀Σ₁ᵇ` spectrum of classical `S¹₂` versus intuitionistic `IS¹₂`
(`s12_is12_forall_sigma1b_spectrum`).**
1. Every full intuitionistic proof is a classical proof (`IS¹₂ ⊆ S¹₂`).
2. (Friedman) Every positive existential theorem of induction-free classical `S12Full` is a
   theorem of induction-free intuitionistic `IS¹₂`.
3. Every positive existential theorem of classical `S12Full` with `Σ₁ᵇ`-`PIND` is provable in
   `IS12NN` under a double negation.
4. Buss normal-form classical `S¹₂` proofs of `∀x ∃y ≤ t, φ` (`φ ∈ Σ₁ᵇ`) have polynomial-time
   `BinaryMachine` witnesses.
5. Feasible intuitionistic `IS¹₂` proofs (unrestricted cuts) of `∀x ∃y ≤ t, φ` (`φ ∈ Σ₁ᵇ`) have
   polynomial-time `BinaryMachine` witnesses.
6. (Friedman with induction) Every positive existential theorem of classical `S12Full` with
   `Σ₁ᵇ`-`PIND` is a theorem of `IS12NA` (intuitionistic `IS¹₂` logic with `PIND` for the
   `A`-translations of `Σ₁ᵇ` formulas and of their Gödel–Gentzen images). -/
theorem s12_is12_forall_sigma1b_spectrum :
    (∀ {ctx : Nat} {B : BussForm ctx}, IS12Full [] B → S12Full true [] [B]) ∧
    (∀ {ctx : Nat} {B : BussForm ctx}, IsPosEx B = true →
      S12Full false [] [B] → IS12Gen false false .none [] B) ∧
    (∀ {ctx : Nat} {B : BussForm ctx}, IsPosEx B = true →
      S12Full true [] [B] → IS12NN [] (.neg (.neg B))) ∧
    (∀ {t : PV1Term false 1} {φ : BussForm 2}, IsSigma1b φ = true → S12Proof [] [.exB t φ] →
      ∃ g : Word → Word, BMPolyTimeFn g ∧ ∀ x : Nat,
        let y := bitsToNat (g (natToBits x))
        y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ) ∧
    (∀ {t : PV1Term false 1} {φ : BussForm 2}, IsSigma1b φ = true → IS12Feas [] (.exB t φ) →
      ∃ g : Word → Word, BMPolyTimeFn g ∧ ∀ x : Nat,
        let y := bitsToNat (g (natToBits x))
        y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ) ∧
    (∀ {ctx : Nat} {B : BussForm ctx}, IsPosEx B = true → S12Full true [] [B] → IS12NA [] B) :=
  ⟨fun π => is12_embeds_in_s12 π rfl,
   fun hB π => friedman_basic_conservativity hB π,
   fun hB π => s12_to_is12_double_negation_conservative hB π,
   fun hφ π => s12_witnessing_extracts_bm_fp hφ π,
   fun hφ π => is12_sigma1b_witnessing_in_fp hφ π,
   fun hB π => friedman_pind_conservativity hB π⟩

/-! ## Section 2: The Excluded-Middle Side -/

/-- **Classical versus intuitionistic excluded middle (`is12_vs_s12_lem_dichotomy`).**
1. Classical `S12Full` proves `φ ∨ ¬φ` for every bounded formula, without induction.
2. The feasible fragment of `IS¹₂` proves `¬¬(φ ∨ ¬φ)` for every bounded formula, without
   induction.
3. If the feasible fragment proves `∀x (φ(x) ∨ ¬φ(x))`, then `φ` is decided by a `PV₁`
   function compiled to a polynomial-time `BinaryMachine`. -/
theorem is12_vs_s12_lem_dichotomy :
    (∀ {ctx : Nat} (φ : BussForm ctx), S12Full false [] [.disj φ (.neg φ)]) ∧
    (∀ {ctx : Nat} (φ : BussForm ctx),
      IS12Gen true false .none [] (.neg (.neg (.disj φ (.neg φ))))) ∧
    (∀ φ : BussForm 1, IS12Feas [] (.disj φ (.neg φ)) →
      ∃ d : PV1Func false 1,
        (∀ x : Nat, evalPV1Pure d (fun _ => x) = 0 ↔ Sat (fun _ => x) φ) ∧
        BMPolyTimeFn (fun w : Word => natToBits (evalPV1Pure d (fun _ => bitsToNat w)))) :=
  ⟨s12_full_proves_lem, is12_proves_double_negated_lem,
   fun _ π => is12_lem_on_np_implies_in_p π⟩

/-- A unary bounded predicate is `PV₁`-decidable when some Cobham `PV₁` function vanishes exactly
on the inputs satisfying it. -/
def PV1Decidable (φ : BussForm 1) : Prop :=
  ∃ d : PV1Func false 1, ∀ x : Nat, evalPV1Pure d (fun _ => x) = 0 ↔ Sat (fun _ => x) φ

/-- **The feasible fragment is strictly weaker than `S¹₂` on excluded middle unless the predicate
is feasibly decidable (`is12_feas_strictly_weaker_on_lem`).** For every unary bounded predicate
`φ` that is not `PV₁`-decidable (for instance any `Σ₁ᵇ` predicate outside `P`), classical `S12Full`
proves `φ ∨ ¬φ` while the feasible fragment of `IS¹₂` (with any induction mode and unrestricted
cuts) does not. -/
theorem is12_feas_strictly_weaker_on_lem {cutSig : Bool} {pm : PindMode} (φ : BussForm 1)
    (hφ : ¬ PV1Decidable φ) :
    S12Full false [] [.disj φ (.neg φ)] ∧ ¬ IS12Gen true cutSig pm [] (.disj φ (.neg φ)) :=
  ⟨s12_full_proves_lem φ, fun π => by
    obtain ⟨d, hd, _⟩ := is12_lem_on_np_implies_in_p π
    exact hφ ⟨d, hd⟩⟩

/-- Every `PV₁`-decidable predicate is `PV₁`-decidable on `BinaryMachine` inputs in polynomial
time: the decider compiles to a `BMPolyTimeFn` transducer. -/
theorem pv1Decidable_bm {φ : BussForm 1} (h : PV1Decidable φ) :
    ∃ d : PV1Func false 1, (∀ x : Nat, evalPV1Pure d (fun _ => x) = 0 ↔ Sat (fun _ => x) φ) ∧
      BMPolyTimeFn (fun w : Word => natToBits (evalPV1Pure d (fun _ => bitsToNat w))) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hd, pv1_unary_to_bmPolyTimeFn d⟩

/-! ## Section 3: Excluded Middle for `SAT` -/

/-- **Intuitionistic excluded middle for `SAT` places `SAT` in polynomial time
(`is12_proves_sat_lem_implies_sat_in_p`).** Let `φ` be any unary bounded formula defining the
satisfiability language `PNP.SATCertificate.satWord` on the injective word coding
`encodeWordNZ`. If the feasible fragment of `IS¹₂` (unrestricted cuts, any induction mode)
proves `∀x (φ(x) ∨ ¬φ(x))`, then an explicit `PV₁` function decides `SAT` on encoded words, and
it compiles to a polynomial-time clocked `BinaryMachine` transducer. Combined with the
Cook–Levin theorem this would give `P = NP`; classical `S12Full` proves `φ ∨ ¬φ` outright. -/
theorem is12_proves_sat_lem_implies_sat_in_p {cutSig : Bool} {pm : PindMode} {φ : BussForm 1}
    (hdef : ∀ u : Word, Sat (fun _ => encodeWordNZ u) φ ↔ PNP.SATCertificate.satWord u = true)
    (π : IS12Gen true cutSig pm [] (.disj φ (.neg φ))) :
    ∃ d : PV1Func false 1,
      (∀ u : Word, PNP.SATCertificate.satWord u = true ↔
        evalPV1Pure d (fun _ => encodeWordNZ u) = 0) ∧
      BMPolyTimeFn (fun w : Word => decodeWordNZ (evalPV1Pure d (fun _ => encodeWordNZ w))) := by
  obtain ⟨d, hd, _⟩ := is12_lem_on_np_implies_in_p π
  exact ⟨d, fun u => (hdef u).symm.trans (hd _).symm, pv1_wordNZ_to_bmPolyTimeFn d⟩

/-! ## Section 4: Grand Atlas -/

/-- **Grand atlas of intuitionistic versus classical bounded arithmetic
(`intuitionistic_bounded_arithmetic_grand_atlas`).**
1. Containments `IS12Proof ⊆ IS12Feas ⊆ IS12Full ⊆ S12Full true` and `S12Proof ⊆ S12Full true`.
2. Free-cut-free `IS¹₂` and Buss normal forms prove the same `Σ₁ᵇ` sequents.
3. Standard-model soundness of every intuitionistic instance.
4. The `∀Σ₁ᵇ` spectrum (`s12_is12_forall_sigma1b_spectrum`).
5. The excluded-middle dichotomy (`is12_vs_s12_lem_dichotomy`).
6. Feasible disjunction property for `IS¹₂` (first-order realizers) alongside Cook–Urquhart's
   feasible disjunction property for higher-type `IPV^ω` (decider part; its `BinaryMachine`
   compilation is recorded in `PNP.CookUrquhartIPVOmegaRealizability`).
7. Quantifier-free `PV₁` derivations embed into `S12Full`.
8. Intuitionistic propositional Frege proofs embed line-for-line into classical Frege proofs. -/
theorem intuitionistic_bounded_arithmetic_grand_atlas :
    -- (1) Containments
    ((∀ {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}, IS12Proof Γ C → IS12Feas Γ C) ∧
     (∀ {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}, IS12Feas Γ C → IS12Full Γ C) ∧
     (∀ {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx},
        IS12Full Γ C → S12Full true Γ [C]) ∧
     (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, S12Proof Γ Δ → S12Full true Γ Δ)) ∧
    -- (2) Free-cut-free normal forms
    (∀ {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}, AllSigma1b Γ →
      IsSigma1b C = true → (IS12FreeCutFree Γ C ↔ IS12Proof Γ C)) ∧
    -- (3) Soundness
    (∀ {feas cutSig : Bool} {pm : PindMode} {ctx : Nat} {Γ : List (BussForm ctx)}
      {C : BussForm ctx}, IS12Gen feas cutSig pm Γ C →
        ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → Sat ρ C) ∧
    -- (4) `∀Σ₁ᵇ` spectrum
    ((∀ {ctx : Nat} {B : BussForm ctx}, IS12Full [] B → S12Full true [] [B]) ∧
     (∀ {ctx : Nat} {B : BussForm ctx}, IsPosEx B = true →
       S12Full false [] [B] → IS12Gen false false .none [] B) ∧
     (∀ {ctx : Nat} {B : BussForm ctx}, IsPosEx B = true →
       S12Full true [] [B] → IS12NN [] (.neg (.neg B))) ∧
     (∀ {ctx : Nat} {B : BussForm ctx}, IsPosEx B = true → S12Full true [] [B] → IS12NA [] B)) ∧
    -- (5) Excluded-middle dichotomy
    ((∀ {ctx : Nat} (φ : BussForm ctx), S12Full false [] [.disj φ (.neg φ)]) ∧
     (∀ φ : BussForm 1, ¬ PV1Decidable φ → ¬ IS12Feas [] (.disj φ (.neg φ)))) ∧
    -- (6) Feasible disjunction properties: `IS¹₂` and `IPV^ω`
    ((∀ {ctx : Nat} {φ ψ : BussForm ctx}, IS12Feas [] (.disj φ ψ) →
       ∃ d : PV1Func false ctx, ∀ ρ : Fin ctx → Nat,
         (evalPV1Pure d ρ = 0 → Sat ρ φ) ∧ (evalPV1Pure d ρ ≠ 0 → Sat ρ ψ)) ∧
     (∀ (A B : PNP.CookUrquhartPVOmega.IPVForm [.nat]),
       PNP.CookUrquhartPVOmega.IPVProof false [] [] (.all .nat (.or A B)) →
       ∃ d : PV1Func false 1, ∀ x : Nat,
         (evalPV1Pure d (fun _ => x) = 0 → PNP.CookUrquhartPVOmega.Sat (.cons x .nil) A) ∧
         (evalPV1Pure d (fun _ => x) ≠ 0 → PNP.CookUrquhartPVOmega.Sat (.cons x .nil) B))) ∧
    -- (7) Quantifier-free `PV₁` inside `S12Full`
    (∀ {ctx : Nat} {Γ Δ : List (PV1QFFormula false ctx)},
      PV1SeqProof false Γ Δ .bot → S12Full true (Γ.map ofPV1QF) (Δ.map ofPV1QF)) ∧
    -- (8) Intuitionistic versus classical Frege
    (∀ {Γ : List PNP.IntuitionisticFrege.IPCForm}
      {goal : PNP.IntuitionisticFrege.IPCForm}
      (π : PNP.IntuitionisticFrege.IPCFrege Γ goal),
      ∃ π' : PNP.IntuitionisticFrege.ClassicalFrege Γ goal,
        π'.lines = π.lines ∧ π'.symbolSize = π.symbolSize) :=
  ⟨⟨fun π => IS12Gen.mono (fun _ => rfl) (fun _ => rfl) id id (is12_normal_form_embeds π),
    is12_feas_to_full, fun π => is12_embeds_in_s12 π rfl, s12_normal_form_embeds⟩,
   fun hΓ hC => is12_free_cut_free_iff_normal_form hΓ hC,
   fun π => is12_sound π,
   ⟨s12_is12_forall_sigma1b_spectrum.1, s12_is12_forall_sigma1b_spectrum.2.1,
    s12_is12_forall_sigma1b_spectrum.2.2.1, s12_is12_forall_sigma1b_spectrum.2.2.2.2.2⟩,
   ⟨s12_full_proves_lem, fun φ hφ => (is12_feas_strictly_weaker_on_lem φ hφ).2⟩,
   ⟨fun π => is12_feasible_disjunction_property π,
    fun A B h =>
      let ⟨d, _, hd⟩ := PNP.CookUrquhartIPVOmegaRealizability.ipvOmega_feasible_disjunction_property A B h
      ⟨d, hd⟩⟩,
   fun π => s12_normal_form_embeds (pv1_qf_embeds_into_s12 π),
   PNP.IntuitionisticFrege.ipcFrege_strictly_p_dominated_by_classicalFrege.2.1⟩

end PNP.IntuitionisticBoundedArithAtlas
