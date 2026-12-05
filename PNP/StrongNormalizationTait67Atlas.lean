/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tait67SystemTAndReductionCore
import PNP.Tait67ComputabilityMethodCore
import PNP.Tait67StrongNormalizationTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Strong Normalization of Gödel's System `T` (Tait 1967 Atlas)

This capstone atlas synthesizes the complete four-module formalization of W. W. Tait's
1967 computability / reducibility proof of strong normalization for Gödel's System `T`
(*Intensional interpretations of functionals of finite type I*, *Journal of Symbolic Logic*
**32**(2):198–212, June 1967, `doi:10.2307/2271658`) together with Church–Rosser
confluence, canonical numeral normal forms, the strict expressive-power separation
`PR ⊊ System T` via Gödel's higher-order Ackermann functional, untyped `Ω` divergence
sharpness, and five live cross-module bridges across the repository:

1. **System `T` Syntax, Substitution, Small-Step Reduction & Confluence
   (`PNP.Tait67SystemTAndReductionCore`):**
   - Intrinsically-typed Gödel's System `T` (`Ty`, `Ctx`, `Var Γ τ`, `Term Γ τ`) extending
     Simply Typed `λ`-Calculus (`STLC`) with `nat`, `zero`, `succ`, and higher-order
     primitive recursion `natRec : τ → (nat → τ → τ) → nat → τ` at every finite type `τ`.
   - Capture-avoiding renaming (`ren`, `wk`) and simultaneous substitution (`subst`,
     `substCons`, `subst0`) with full composition and commutation laws (`ren_id`, `ren_comp`,
     `subst_id`, `ren_subst`, `subst_ren`, `subst_comp`, `subst0_ren`, `subst0_subst`,
     `subst0_wk`, `subst_substCons`).
   - Full non-deterministic small-step `β`+`ι` reduction (`Step`, `MultiStep`) permitting
     contraction under `λ`, inside `app`, inside `succ`, and inside every argument of
     `natRec`, plus sound and complete executable stepper (`stepDet`, `evalSteps`).
   - Parallel reduction (`ParStep`), Takahashi's complete development (`completeDev`,
     `parStep_completeDev`, `parStep_diamond`), Church–Rosser confluence
     (`tait67_systemT_confluent`), and uniqueness of normal forms
     (`tait67_unique_normal_form`, `multiStep_numeral_unique`).
2. **Tait's Computability Method & CR1–CR3 (`PNP.Tait67ComputabilityMethodCore`):**
   - Concrete inductive strong normalization predicate `SN t := Acc (fun t' t => Step t t') t`
     with structural closure and inversion lemmas (`sn_of_step`, `sn_rename`, `sn_of_rename`,
     `sn_of_subst`, `sn_app_left`, `sn_app_right`, `sn_lam_inv`, `sn_lam`, `sn_succ_inv`,
     `sn_natRec_z`, `sn_natRec_s`, `sn_natRec_n`).
   - Neutral terms (`IsNeutral`) and Tait's logical relation `Red τ t` by structural
     recursion on finite types `τ : Ty` (`Red .nat t := SN t`,
     `Red (.arr σ τ) t := ∀ u, Red σ u → Red τ (.app t u)`).
   - Tait's three computability properties **CR1** (`red_implies_sn`), **CR2**
     (`red_step_closed`, `red_multiStep_closed`), and **CR3** (`red_of_neutral_steps`,
     yielding `red_var : Red τ (.var x)` and `red_inhabited`).
   - Abstraction reducibility (`red_lam`, nested induction on `SN t` and `SN u`) and
     higher-order recursor reducibility (`red_rec`, triple nested well-founded induction on
     `Acc NatOrder n`, `SN z`, and `SN s`).
3. **Strong Normalization, Canonical Forms, `PR ⊊ System T`, & `Ω` Sharpness
   (`PNP.Tait67StrongNormalizationTheorem`):**
   - **Fundamental Lemma (`tait67_fundamental_lemma`):** `RedSubst θ → Red τ (subst θ t)`
     for every well-typed System `T` term `t : Term Γ τ`.
   - **Flagship Theorem 1 (`tait67_systemT_strong_normalization`,
     `tait67_stlc_strong_normalization`, `tait67_exists_unique_normal_form`,
     `tait67_canonical_numeral_nf`):** Every well-typed System `T` (and pure `STLC`) term is
     strongly normalizing and reduces to a unique normal form; every closed `Term [] .nat`
     reduces uniquely to a canonical numeral `numeral k = succ^k zero`.
   - **Flagship Theorem 2 (`tait67_primrec_strict_subset_systemT`, `ackTerm_eval_eq_ack`,
     `omega_self_step`, `omega_not_sn`, `omega_untypable`):**
     - Full embedding of first-order primitive recursion (`primrec_implies_systemTDefinable`:
       every `Nat.Primrec` / `Primrec` function `f : Nat → Nat` is System `T`-definable),
     - Explicit higher-order System `T` Ackermann term `ackTerm` (and diagonal `ackDiagTerm`)
       using `natRec` at arrow type `nat → nat`, computing exact `ack` (`ackTerm_eval_eq_ack`)
       and strongly normalizing (`SN ackTerm`) while escaping `PR` (`¬ Primrec₂ ack`,
       `¬ Primrec (fun n => ack n n)`),
     - Untyped `Ω = (λ x. x x) (λ x. x x)` exhibiting a self-loop `Ω →β Ω`, failing strong
       normalization (`¬ USN omegaTerm`), and proved untypable in System `T`
       (`delta_untypable`, `omega_untypable`),
     - Kernel-verified concrete `decide` reduction traces `addTerm 2 3 →* 5`
       (`addTerm_2_3_trace`) and `ackTerm 2 2 →* 7` (`ackTerm_2_2_trace`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Embeds the repository's primitive-recursive
     Peano Arithmetic proof checker (`evalAST checkProofPeanoAST`), formula-code builder
     (`conditionalCodeNat`), and numeral substitution (`evalAST substNumeralAST`) directly
     into strongly normalizing System `T` terms via `mathlib_primrec_implies_systemTDefinable`,
     and contrasts this `PR` proof-checking layer against System `T`'s Ackermann-rate
     higher-order functionals (`ackTerm`, `not_primrec₂_ack`, `exists_lt_ack_of_nat_primrec`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Places compiled finite-list DFAs (`compile`,
     `decideWord`, `list_language_regular`) and finite diagonal languages (`diagonalDFA`,
     `diagonal_language_regular`) below the `PR ⊊ System T` hierarchy while highlighting how
     both regular acceptors and System `T` terms guarantee universal termination.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts strategy-independent strong
     normalization and confluence for unbounded-time higher-order System `T` functionals
     (`ackTerm`, `PR ⊊ System T`) against Chandra–Kozen–Stockmeyer polynomial resource bounds
     (`aptime_pspace_simulations`, `qbfATM_eval`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Embeds the `Primrec` oracle-collapsing
     bit-accumulator `bstarQBFBits` directly into a strongly normalizing System `T` term via
     `mathlib_primrec_implies_systemTDefinable`, while pairing `TQBF` local-test
     self-reducibility (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`) with System
     `T` normal-form uniqueness and `PR ⊊ System T`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis uniting confluence,
     CR1–CR3, strong normalization, canonical numeral normal forms, `PR ⊊ System T`, `Ω`
     sharpness, and the constructive lower-bound core
     (`unconditional_constructive_separations_choice_free`, plus consistency-conditional
     `four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Mathematical Lineage & Prior Mechanizations:**
  - Higher-order primitive recursion over finite types (System `T`) was introduced by
    K. Gödel (*Über eine bisher noch nicht benützte Erweiterung des finiten Standpunktes*,
    *Dialectica* **12**:280–287, 1958) to give a constructive consistency interpretation of
    Peano Arithmetic.
  - W. W. Tait (*Intensional interpretations of functionals of finite type I*, *J. Symbolic
    Logic* **32**(2):198–212, 1967, `doi:10.2307/2271658`) introduced the computability
    (logical-relation / reducibility) method to prove strong normalization for System `T`
    and Simply Typed `λ`-Calculus, later generalized by J.-Y. Girard (1972) via reducibility
    candidates (*candidats de réductibilité*) to impredicative polymorphic System `F`.
  - Parallel reduction and complete developments follow M. Takahashi (1995), and textbook
    presentations appear in Girard–Lafont–Taylor (*Proofs and Types*, 1989) and B. C. Pierce
    et al. (*Software Foundations*).
  - Strong normalization of `STLC` and Gödel's System `T` has been widely mechanized across
    Coq/Rocq, Isabelle/HOL, Agda, and Lean (e.g., Autosubst, PLFA, Software Foundations, and
    Lean 4 metatheory developments). The present four-module development provides a
    self-contained, intrinsically-typed Lean 4 formalization of System `T` confluence,
    Tait's CR1–CR3 method, full `PR ⊊ System T` embedding and Ackermann separation (using
    Mathlib's `Mathlib.Computability.Ackermann`), untyped `Ω` sharpness, and direct bridges
    to the repository's Peano proof-checking and complexity modules.
- **Scope Notes:**
  - Reduction is full non-deterministic small-step `β`+`ι` reduction (without `η`-reduction),
    matching the core intensional reduction calculus of Tait (1967) and ensuring canonical
    numeral normal forms for every closed `nat` term.
  - All strong-normalization, confluence, canonical-form, `PR ⊆ System T`, Ackermann
    evaluation, and untyped `Ω` sharpness proofs are completely constructive (avoiding
    `Classical.choice` in Modules 1–3, aside from any Mathlib lemmas imported for
    `not_primrec₂_ack`); Bridges 1 and 5 use standard classical logic inherited from
    `ComputablePeanoProof` and `GrandBarrierSynthesis`.
  - No claim is made about Gödel's *Dialectica* translation of Peano Arithmetic proofs into
    System `T` terms (which is a distinct theorem from Tait 1967); Bridge 1 instead embeds the
    repository's concrete primitive-recursive `Peano` proof checker and formula-coding ASTs
    into System `T` and contrasts `PR` against System `T`'s Ackermann growth.

## References

- W. W. Tait, *Intensional interpretations of functionals of finite type I*, *Journal of
  Symbolic Logic* **32**(2):198–212, June 1967, `doi:10.2307/2271658`.
- K. Gödel, *Über eine bisher noch nicht benützte Erweiterung des finiten Standpunktes*,
  *Dialectica* **12**(3–4):280–287, 1958.
- J.-Y. Girard, *Interprétation fonctionnelle et élimination des coupures de l'arithmétique
  d'ordre supérieur*, PhD thesis, Université Paris VII, 1972.
- J.-Y. Girard, Y. Lafont, and P. Taylor, *Proofs and Types*, Cambridge University Press,
  1989.
- M. Takahashi, *Parallel reductions in `λ`-calculus*, *Information and Computation*
  **118**(1):120–127, 1995.
- B. C. Pierce et al., *Software Foundations*, Electronic textbook, 2010–present.
-/

namespace PNP.StrongNormalizationTait67Atlas

open PNP.Tait67SystemTAndReductionCore
open PNP.Tait67ComputabilityMethodCore
open PNP.Tait67StrongNormalizationTheorem
open PNP.ComputablePeanoProof (checkProofPeanoAST checkProofPeanoNat
  checkProofPeanoNat_primrec checkProofPeanoNat_iff checkProofPeanoCode
  checkProofPeanoCode_eval checkProofBlueprint checkProofBlueprint_eval_nat
  conditionalCodeNat conditionalCodeNat_primrec substNumeralAST substNumeralNat
  substNumeralNat_primrec primrecRel_proof_peano evalAST_checkProofPeanoAST)
open PNP.ReifiedPartrec (evalAST evalAST_primrec)
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff
  list_language_regular diagonalDFA diagonalDFA_accepts diagonal_language_regular)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE
  aptime_pspace_simulations qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF qbfWord qbfWord_primrec
  bstarQBFBits bstarQBFBits_primrec bstarQBF bstarQBF_primrec)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` (`Peano` Proof Checker Inside System `T`) -/

/-- **Peano Proof Checker Definable in Gödel's System `T`
(`peanoProofChecker_systemTDefinable`):**
Because `checkProofPeanoAST` is primitive recursive, `mathlib_primrec_implies_systemTDefinable`
compiles the repository's `Peano` arithmetic proof recognizer directly into a closed,
strongly normalizing System `T` term `t : Term [] (.arr .nat .nat)` evaluating every
`(d, φ)` pair to `numeral 1` iff `Proof Peano d φ` and `numeral 0` otherwise. -/
theorem peanoProofChecker_systemTDefinable :
    ∃ t : Term [] (.arr .nat .nat),
      SN t ∧
      ∀ d φ : Nat,
        MultiStep (.app t (numeral (Nat.pair d φ)))
          (numeral (if checkProofPeanoNat d φ then 1 else 0)) := by
  obtain ⟨t, ht⟩ :=
    mathlib_primrec_implies_systemTDefinable (evalAST_primrec checkProofPeanoAST)
  refine ⟨t, tait67_systemT_strong_normalization t, fun d φ => ?_⟩
  have hred := ht (Nat.pair d φ)
  have heq : evalAST checkProofPeanoAST (Nat.pair d φ) =
      (if checkProofPeanoNat d φ then 1 else 0) := by
    classical
    rw [evalAST_checkProofPeanoAST, checkProofPeanoNat, evalAST_checkProofPeanoAST]
    by_cases hp : Proof (V := Nat) Peano d φ <;> simp [hp]
  rwa [heq] at hred

/-- **Bridge 1 (`bridge_computable_peano_proof_tait67`):**
Connects Gödel's System `T` and Tait's 1967 strong-normalization theorem directly to
`PNP.ComputablePeanoProof`:
1. The `Peano` proof checker (`evalAST checkProofPeanoAST`), conditional formula-code
   builder (`conditionalCodeNat`), and numeral substitution evaluator (`evalAST substNumeralAST`)
   are all definable by closed, strongly normalizing System `T` terms.
2. `checkProofPeanoNat` decides `Proof Peano d φ` primitive-recursively.
3. Conversely, Gödel's higher-order System `T` term `ackTerm` (and diagonal `ackDiagTerm`)
   strongly normalizes while escaping `PR` (`¬ Primrec₂ ack`) and strictly dominating every
   `Nat.Primrec` function (including `conditionalCodeNat` and `evalAST checkProofPeanoAST`). -/
theorem bridge_computable_peano_proof_tait67 :
    (∃ t : Term [] (.arr .nat .nat),
      SN t ∧
      ∀ d φ : Nat,
        MultiStep (.app t (numeral (Nat.pair d φ)))
          (numeral (if checkProofPeanoNat d φ then 1 else 0))) ∧
    SystemTDefinable1 conditionalCodeNat ∧
    SystemTDefinable1 (evalAST substNumeralAST) ∧
    (Primrec₂ checkProofPeanoNat ∧
      ∀ d φ : Nat, checkProofPeanoNat d φ = true ↔ Proof (V := Nat) Peano d φ) ∧
    (Represents2 ackTerm ack ∧ SN ackTerm ∧ ¬ Primrec₂ ack ∧
      ∃ m : Nat, ∀ n : Nat, conditionalCodeNat n < ack m n) :=
  ⟨peanoProofChecker_systemTDefinable,
   mathlib_primrec_implies_systemTDefinable conditionalCodeNat_primrec,
   mathlib_primrec_implies_systemTDefinable (evalAST_primrec substNumeralAST),
   ⟨checkProofPeanoNat_primrec, fun d φ => checkProofPeanoNat_iff d φ⟩,
   ⟨ackTerm_eval_eq_ack,
    tait67_systemT_strong_normalization ackTerm,
    not_primrec₂_ack,
    exists_lt_ack_of_nat_primrec (Primrec.nat_iff.mp conditionalCodeNat_primrec)⟩⟩

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (Regular Acceptors vs. System `T` Termination) -/

/-- **Bridge 2 (`bridge_finite_automata_tait67`):**
Contrasts finite-state deterministic acceptors (`PNP.FiniteAutomata`: compiled word-list
DFAs and finite diagonal DFAs, terminating in linear scan time) against Gödel's System `T`
(which transcends both regular languages and `PR` via `ackTerm`, yet guarantees universal
strong normalization and unique canonical numeral normal forms across all finite types). -/
theorem bridge_finite_automata_tait67 (ws : List (List Bool))
    (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    (∀ input : List Bool, decideWord ws input = true ↔ input ∈ ws) ∧
    Language.IsRegular {input : List Bool | input ∈ ws} ∧
    Language.IsRegular {input : List Bool | PNP.FiniteDiagonal.language run p input = true} ∧
    (∀ {Γ : Ctx} {τ : Ty} (t : Term Γ τ), SN t) ∧
    (∀ (t : Term [] .nat),
      ∃ k : Nat, MultiStep t (numeral k) ∧ ∀ m : Nat, MultiStep t (numeral m) → m = k) ∧
    (Represents2 ackTerm ack ∧ ¬ Primrec₂ ack) :=
  ⟨fun input => decideWord_iff ws input,
   list_language_regular ws,
   diagonal_language_regular run p,
   fun t => tait67_systemT_strong_normalization t,
   tait67_canonical_numeral_nf,
   ⟨ackTerm_eval_eq_ack, not_primrec₂_ack⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (System `T` vs. CKS Alternation) -/

/-- **Bridge 3 (`bridge_cks_alternation_tait67`):**
Pairs Gödel's System `T` confluence, strong normalization, and super-primitive-recursive
Ackermann growth (`ackTerm_eval_eq_ack`, `not_primrec₂_ack`) with the Chandra–Kozen–Stockmeyer
`APTIME = PSPACE` simulation framework (`aptime_pspace_simulations`, `qbfATM_eval`),
contrasting unbounded-time terminating higher-order functionals against polynomial-space /
alternating-time resource bounds. -/
theorem bridge_cks_alternation_tait67 :
    (∀ {Γ : Ctx} {τ : Ty} {t t₁ t₂ : Term Γ τ},
      MultiStep t t₁ → MultiStep t t₂ → ∃ u : Term Γ τ, MultiStep t₁ u ∧ MultiStep t₂ u) ∧
    (∀ {Γ : Ctx} {τ : Ty} (t : Term Γ τ), SN t) ∧
    (Represents2 ackTerm ack ∧ ¬ Primrec₂ ack) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun h₁ h₂ => tait67_systemT_confluent h₁ h₂,
   fun t => tait67_systemT_strong_normalization t,
   ⟨ackTerm_eval_eq_ack, not_primrec₂_ack⟩,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (`bstarQBFBits` Inside System `T` & `TQBF`) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_tait67`):**
Directly embeds the primitive-recursive oracle-collapsing bit-accumulator `bstarQBFBits`
of `PNP.SelfReduciblePSPACE` into a closed, strongly normalizing System `T` term via
`mathlib_primrec_implies_systemTDefinable`, while pairing `TQBF` local-test
self-reducibility (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`,
`qbfWord_primrec`) with System `T`'s unique normal forms and `PR ⊊ System T` separation. -/
theorem bridge_self_reducible_pspace_tait67 :
    (∃ t : Term [] (.arr .nat .nat), SN t ∧ Represents1 t bstarQBFBits) ∧
    (Primrec qbfWord ∧ Primrec bstarQBF) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) ∧
    (∀ {Γ : Ctx} {τ : Ty} (t : Term Γ τ),
      MultiStep t (normalize t) ∧ IsNormal (normalize t) ∧
      ∀ u : Term Γ τ, MultiStep t u → IsNormal u → u = normalize t) ∧
    (SystemTDefinable1 (fun n => ack n n) ∧ ¬ Primrec (fun n => ack n n)) := by
  obtain ⟨t, ht⟩ := mathlib_primrec_implies_systemTDefinable bstarQBFBits_primrec
  exact ⟨⟨t, tait67_systemT_strong_normalization t, ht⟩,
    ⟨qbfWord_primrec, bstarQBF_primrec⟩,
    passesQBFLocalTests_iff_correct,
    decodeQBF_encodeQBF,
    fun t => tait67_exists_unique_normal_form t,
    ⟨⟨ackDiagTerm, ackDiagTerm_eval_eq_ack_self⟩, not_primrec_ack_self⟩⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`tait_1967_strong_normalization_grand_atlas_synthesis`):**
Unites all flagship theorems of the four-module Tait (1967) formalization with the
repository's unconditional constructive complexity lower-bound core
(`unconditional_constructive_separations_choice_free`):
1. **System `T` Confluence & Unique Normal Forms:** Full Church–Rosser confluence
   (`tait67_systemT_confluent`) and uniqueness of normal forms (`tait67_unique_normal_form`).
2. **Tait's Computability Method (CR1–CR3 & Fundamental Lemma):** `red_implies_sn`,
   `red_step_closed`, `red_of_neutral_steps`, and `tait67_fundamental_lemma`.
3. **Flagship Theorem 1 (Strong Normalization & Canonical Numeral Normal Forms):**
   `tait67_systemT_strong_normalization`, `tait67_stlc_strong_normalization`, and
   `tait67_canonical_numeral_nf`.
4. **Flagship Theorem 2 (`PR ⊊ System T`, Untyped `Ω` Sharpness, & Concrete Traces):**
   `primrec_implies_systemTDefinable`, `ackTerm_eval_eq_ack`, `not_primrec₂_ack`,
   `omega_self_step`, `omega_not_sn`, `omega_untypable`, `addTerm_2_3_trace`, and
   `ackTerm_2_2_trace`.
5. **Bridge to `PNP.GrandBarrierSynthesis`:** Constructive non-uniform circuit lower bound
   `diagonalHardLang ∉ P/poly`. -/
theorem tait_1967_strong_normalization_grand_atlas_synthesis :
    -- (1) Church–Rosser confluence & unique normal forms for Gödel's System `T`:
    ((∀ {Γ : Ctx} {τ : Ty} {t t₁ t₂ : Term Γ τ},
        MultiStep t t₁ → MultiStep t t₂ → ∃ u : Term Γ τ, MultiStep t₁ u ∧ MultiStep t₂ u) ∧
      (∀ {Γ : Ctx} {τ : Ty} {t u₁ u₂ : Term Γ τ},
        MultiStep t u₁ → MultiStep t u₂ → IsNormal u₁ → IsNormal u₂ → u₁ = u₂)) ∧
    -- (2) Tait's CR1–CR3 & Fundamental Lemma:
    ((∀ {Γ : Ctx} {τ : Ty} {t : Term Γ τ}, Red τ t → SN t) ∧
      (∀ {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}, Red τ t → Step t t' → Red τ t') ∧
      (∀ {Γ : Ctx} {τ : Ty} {t : Term Γ τ},
        IsNeutral t → (∀ t', Step t t' → Red τ t') → Red τ t) ∧
      (∀ {Γ Δ : Ctx} {τ : Ty} (t : Term Γ τ) {θ : Subst Γ Δ},
        RedSubst θ → Red τ (subst θ t))) ∧
    -- (3) Flagship Theorem 1: Strong Normalization (`System T` & `STLC`) + Canonical Numerals:
    ((∀ {Γ : Ctx} {τ : Ty} (t : Term Γ τ), SN t) ∧
      (∀ {Γ : Ctx} {τ : Ty} {t : Term Γ τ}, IsSTLC t →
        SN t ∧ ∀ t' : Term Γ τ, MultiStep t t' → IsSTLC t') ∧
      (∀ (t : Term [] .nat),
        ∃ k : Nat, MultiStep t (numeral k) ∧ ∀ m : Nat, MultiStep t (numeral m) → m = k)) ∧
    -- (4) Flagship Theorem 2: `PR ⊊ System T`, untyped `Ω` sharpness, and concrete traces:
    ((∀ f : Nat → Nat, Primrec f → SystemTDefinable1 f) ∧
      (Represents2 ackTerm ack ∧ ¬ Primrec₂ ack) ∧
      (UStep omegaTerm omegaTerm ∧ ¬ USN omegaTerm ∧
        ∀ {Γ : Ctx} {τ : Ty} (t : Term Γ τ), erase t ≠ omegaTerm) ∧
      (evalSteps 20 (.app (.app addTerm (numeral 2)) (numeral 3)) = numeral 5 ∧
        evalSteps 200 (.app (.app ackTerm (numeral 2)) (numeral 2)) = numeral 7)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun h₁ h₂ => tait67_systemT_confluent h₁ h₂,
    fun h₁ h₂ hn₁ hn₂ => tait67_unique_normal_form h₁ h₂ hn₁ hn₂⟩,
   ⟨fun h => red_implies_sn h,
    fun h hst => red_step_closed h hst,
    fun hn hstep => red_of_neutral_steps hn hstep,
    fun {_ _ _} t {_} hθ => tait67_fundamental_lemma t hθ⟩,
   ⟨fun t => tait67_systemT_strong_normalization t,
    fun ht => tait67_stlc_strong_normalization ht,
    tait67_canonical_numeral_nf⟩,
   ⟨fun _ hf => mathlib_primrec_implies_systemTDefinable hf,
    ⟨ackTerm_eval_eq_ack, not_primrec₂_ack⟩,
    ⟨omega_self_step, omega_not_sn, fun t => omega_untypable t⟩,
    ⟨addTerm_2_3_trace, ackTerm_2_2_trace⟩⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`tait_1967_four_barrier_bridge`):**
Pairs Gödel's System `T` strong normalization, the `PR ⊊ System T` Ackermann separation,
and the System `T` embedding of `checkProofPeanoAST` with the four-barrier complexity
synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem tait_1967_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {Γ : Ctx} {τ : Ty} (t : Term Γ τ), SN t) ∧
    (Represents2 ackTerm ack ∧ ¬ Primrec₂ ack) ∧
    SystemTDefinable1 (evalAST checkProofPeanoAST) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun t => tait67_systemT_strong_normalization t,
   ⟨ackTerm_eval_eq_ack, not_primrec₂_ack⟩,
   mathlib_primrec_implies_systemTDefinable (evalAST_primrec checkProofPeanoAST),
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.StrongNormalizationTait67Atlas
