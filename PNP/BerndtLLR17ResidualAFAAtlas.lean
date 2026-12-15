/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ang87DFAMyhillNerodeCore
import PNP.Ang87ObservationTableCore
import PNP.BerndtLLR17ResidualAFACore
import PNP.BerndtLLR17ALStarStarLearningTheorem
import PNP.BerndtLLR17ResidualSuccinctnessTheorem

/-!
# Atlas: Learning Residual Alternating Automata (Berndt et al., 2017)

This module unifies the formalization of *Learning Residual Alternating Automata* by Sebastian
Berndt, Maciej Liśkiewicz, Matthias Lutter, and Rüdiger Reischuk (ECCC TR17-046 / AAAI 2017,
`doi:10.1609/aaai.v31i1.10891`), verified in Lean 4 against only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero direct `Mathlib` imports in this atlas.

## Architecture

1. `PNP.BerndtLLR17ResidualAFACore`: positive Boolean formulas (`PBool`), alternating finite
   automata (`AFA`), residual UFAs/AFAs, observation tables, meet-closed/prime extraction
   (`tableToUFA`, `canonicalRUFA`), basis extraction (`tableToAFA`), and `Theorem 1`
   (`theorem1_tableToUFA_is_canonical_rufa`, with repaired `CompatibleUFA` hypothesis
   `[BerndtLLR17-E1]`).
2. `PNP.BerndtLLR17ALStarStarLearningTheorem`: `Lemma 6` counterexample showing `AL*` does not
   in general output a residual AFA (`lemma6_alstar_counterexample`, `[BerndtLLR17-E2]`), the
   full `AL**` MAT learning algorithm and soundness/complexity theorem
   (`theorem2_alstarstar_learning`, proving `EQ ≤ 2 * kappa_hat_L` `[BerndtLLR17-E3]`),
   optimal-basis minimal RAFA correspondence (`theorem2_optimal_basis_minimal_rafa`), and the
   explicit `3`-state separation counterexample refuting `EQ ≤ kappa_L`
   (`theorem2_eq_gt_kappa_counterexample`, achieving `eqCount = 6 > 3`).
3. `PNP.BerndtLLR17ResidualSuccinctnessTheorem`: exponential and double-exponential
   succinctness separations:
   - `Theorem 4` (`theorem4_rafa_vs_nfa_and_ufa`) and `[BerndtLLR17-E4]` `n = 0` boundary
     refutation (`theorem4_n0_edge_refutation`).
   - `Lemma 13` (`lemma13_residual_stepWord_language`), `Theorem 5`
     (`theorem5_rafa_vs_ufa_and_nfa`, using repaired first-bit flip `[BerndtLLR17-E5]`), and
     the `B₂` literal trichotomy refutation (`theorem5_trichotomy_refutation_n2`).
   - `Theorem 6` (`theorem6_rafa_vs_dfa`, fixing the second disjunct prefix alphabet to
     `{a, b, ♯}*` and constructor disjointness `[BerndtLLR17-E6]`).
4. `PNP.BerndtLLR17ResidualAFAAtlas` (this module): packages the full verified theorem and
   counterexample suite into `BerndtLLR17ResidualAFAPackage` and `berndtllr17_residual_afa_atlas`.

## Scope Note

The co-NP completeness reduction (`Section 4.3`, `Theorem 3`, `Lemmas 10–11`) is explicitly out
of scope and excluded from this four-module formalization.
-/

set_option autoImplicit false

namespace PNP.BerndtLLR17ResidualAFAAtlas

open PNP.Ang87DFAMyhillNerodeCore
open PNP.Ang87ObservationTableCore
open PNP.BerndtLLR17ResidualAFACore
open PNP.BerndtLLR17ALStarStarLearningTheorem
open PNP.BerndtLLR17ResidualSuccinctnessTheorem

/-- Unified package collecting all verified theorems (`Thms 1, 2, 4, 5, 6`), structural lemmas
(`Lems 6, 13`), and explicit falsification/repair witnesses (`[BerndtLLR17-E1..E6]`) from Berndt,
Liśkiewicz, Lutter, and Reischuk (2017). -/
structure BerndtLLR17ResidualAFAPackage : Prop where
  -- Theorem 1 (`[BerndtLLR17-E1]`): consistent, meet-closed, UFA-compatible table yields
  -- canonical RUFA.
  theorem1_rufa :
    ∀ {α : Type} (alpha : List α), (∀ a : α, a ∈ alpha) →
      (tbl : ObsTable α) → ValidTable tbl → IsConsistent alpha tbl →
      IsMeetClosed alpha tbl → CompatibleUFA alpha tbl (tableToUFA tbl) →
      let A := tableToUFA tbl
      let L : List α → Bool := @fun w => @decide (A.Accepts w) (Classical.propDecidable _)
      A.IsResidual ∧
      (∀ q : { r : List Bool // r ∈ primesMeet tbl },
        ∃ u : List α, (∀ w, A.AcceptsFrom q w ↔ L (u ++ w) = true) ∧
          IsInterPrime L (residualLang L u)) ∧
      A.Isomorphic (canonicalRUFA L)
  -- Lemma 6 (`[BerndtLLR17-E2]`): `AL*` on minimal basis can fail residuality on state 5.
  lemma6_counterexample :
    ValidTable fig6Table ∧ IsConsistent fig6Alpha fig6Table ∧
    IsMinimalBasis fig6Alpha fig6Table fig6Basis ∧
    (tableToAFA fig6Table fig6Basis).lang = langL2 ∧
    CompatibleAFA fig6Alpha fig6Table (tableToAFA fig6Table fig6Basis) ∧
    (∀ u : List Fig6Sym, ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).lang ≠
      residualLang langL2 u) ∧
    (∀ u : List Fig6Sym, (∃ v, residualLang langL2 u v = true) →
      ∃ v, residualLang langL2 u v = true ∧
        ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval v = false) ∧
    (∀ v : List Fig6Sym, residualLang langL2 [.w] v = true →
      ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval v = true)
  -- Theorem 2 (`[BerndtLLR17-E3]`): `AL**` learns canonical minimal RAFA with
  -- `EQ ≤ 2 * kappa_hat_L`.
  theorem2_learning :
    ∀ {α : Type} [DecidableEq α] (alpha : List α), (∀ a : α, a ∈ alpha) →
      (L : List α → Bool) → AngDFA.IsRegularLang L → (m : Nat) → (mat : AFAMAT α) →
      CorrectAFAMAT L m mat →
      ∃ res, alStarStarLearn (nerodeIndex (reverseLang L)) (nerodeIndex L) alpha mat = some res ∧
        res.hyp.lang = L ∧ IsResidual res.hyp ∧
        res.stateCount ≤ nerodeIndex L ∧
        res.finalState.ceCount ≤ nerodeIndex (reverseLang L) - 1 ∧
        res.finalState.eqCount ≤ 2 * nerodeIndex (reverseLang L) ∧
        res.finalState.U.length ≤ nerodeIndex L ∧
        res.finalState.V.length ≤ 1 + (nerodeIndex (reverseLang L) - 1) * m ∧
        res.finalState.cache.length ≤
          (1 + alpha.length) * nerodeIndex L * (1 + (nerodeIndex (reverseLang L) - 1) * m)
  -- Theorem 2 optimality: every residual AFA recognizing `L` has an optimal basis matching it.
  theorem2_minimal_rafa :
    ∀ {α : Type} [DecidableEq α] (alpha : List α), (∀ a : α, a ∈ alpha) →
      (L : List α → Bool) → AngDFA.IsRegularLang L → ∀ {Q : Type} [Fintype Q]
      (A : AFA α Q), A.lang = L → IsResidual A →
      ∃ (tbl : ObsTable α) (P : List (List Bool)),
        ValidTable tbl ∧ IsConsistent alpha tbl ∧ IsBasis alpha tbl P ∧ P.Nodup ∧
        (∀ p ∈ P, p ∈ distinctRowList tbl) ∧ P.length ≤ Fintype.card Q ∧
        (tableToAFA tbl P).lang = L ∧ IsResidual (tableToAFA tbl P)
  -- `[BerndtLLR17-E3]` counterexample: explicit `3`-state language where `AL**` uses `6` EQs.
  theorem2_eq_gt_kappa_ce :
    SoundAFAMAT langCE matCE ∧
    nerodeIndex langCE = 3 ∧
    nerodeIndex (reverseLang langCE) = 8 ∧
    ∃ res : ALStarResult Bool,
      alStarStarLearn (nerodeIndex (reverseLang langCE)) (nerodeIndex langCE)
        [false, true] matCE = some res ∧
      res.hyp.lang = langCE ∧
      res.finalState.eqCount = 6 ∧
      nerodeIndex langCE < res.finalState.eqCount ∧
      res.finalState.eqCount ≤ 2 * nerodeIndex (reverseLang langCE)
  -- `[BerndtLLR17-E4]` `n = 0` edge refutation for Theorem 4 (`rafaA 0` accepts `[]`).
  theorem4_n0_refutation :
    (rafaA 0).lang ≠ langA 0 ∧ langA 0 [] = false ∧ (rafaA 0).eval [] = true
  -- Theorem 4 (`[BerndtLLR17-E4]` repaired `even n ≥ 2`): `(2n + 1)` RAFA vs NFA/UFA bound.
  theorem4_separation :
    ∀ (n : Nat), n % 2 = 0 → 2 ≤ n →
      (Fintype.card (State4 n) = 2 * n + 1 ∧ (rafaA n).lang = langA n ∧
        IsResidual (rafaA n)) ∧
      (∀ {Q : Type} [Fintype Q] (N : AFA (Sym4 n) Q),
        N.IsNFA → N.lang = langA n → Nat.choose n (n / 2) ≤ Fintype.card Q) ∧
      (∀ {Q : Type} [Fintype Q] (U : AFA (Sym4 n) Q),
        U.IsUFA → U.lang = langA n → Nat.choose n (n / 2) ≤ Fintype.card Q)
  -- Lemma 13: residual language of stepped configuration `(A.fromConfig (A.stepWord A.Q0 w))`.
  lemma13_stepWord :
    ∀ {α Q : Type} (A : AFA α Q) {L : List α → Bool}, A.lang = L → ∀ (w : List α),
      (A.fromConfig (A.stepWord A.Q0 w)).lang = residualLang L w
  -- Theorem 5 (`[BerndtLLR17-E5]` first-bit flip): `(2n + 2)` UFA / dual NFA vs `2 ^ n` RAFA.
  theorem5_separation :
    ∀ (n : Nat) (hn : 1 ≤ n),
      (Fintype.card (State5 n) = 2 * n + 2 ∧
        (ufaB n hn).IsUFA ∧ (ufaB n hn).lang = langB n ∧
        (ufaB n hn).dual.IsNFA ∧ (ufaB n hn).dual.lang = fun w => !(langB n w)) ∧
      (∀ {Q : Type} [Fintype Q] (A : AFA Bool Q),
        A.lang = langB n → IsResidual A → 2 ^ n ≤ Fintype.card Q) ∧
      (∀ {Q : Type} [Fintype Q] (A : AFA Bool Q),
        A.lang = (fun w => !(langB n w)) → IsResidual A → 2 ^ n ≤ Fintype.card Q)
  -- `[BerndtLLR17-E5]` trichotomy refutation on `B₂`: overlapping incomparable residuals.
  theorem5_trichotomy_refutation :
    ∃ u u' : List Bool,
      residualLang (langB 2) u [] = true ∧
      residualLang (langB 2) u' [] = true ∧
      (∃ w : List Bool,
        residualLang (langB 2) u w = true ∧ residualLang (langB 2) u' w = false) ∧
      (∃ w : List Bool,
        residualLang (langB 2) u' w = true ∧ residualLang (langB 2) u w = false)
  -- Theorem 6 (`[BerndtLLR17-E6]` `{a, b, ♯}*` prefix & disjointness): `(2n² + 5n)` vs `2^(2^n)`.
  theorem6_separation :
    ∀ (n : Nat) (hn : 2 ≤ n),
      (Fintype.card (State6 n) = 2 * n * n + 5 * n ∧ (rafaC n hn).lang = langC n ∧
        IsResidual (rafaC n hn)) ∧
      (∀ {Q : Type} [Fintype Q] (M : AngDFA (Sym6 n) Q),
        M.lang = langC n → 2 ^ (2 ^ n) ≤ nerodeIndex (langC n) ∧ 2 ^ (2 ^ n) ≤ Fintype.card Q) ∧
      (∀ i : Fin (n - 1), ¬ isABSep (Sym6.sIdx i : Sym6 n)) ∧
      ¬ isABSep (Sym6.dollar : Sym6 n)

/-- Master theorem inhabiting `BerndtLLR17ResidualAFAPackage` across all four modules. -/
theorem berndtllr17_residual_afa_atlas : BerndtLLR17ResidualAFAPackage where
  theorem1_rufa := theorem1_tableToUFA_is_canonical_rufa
  lemma6_counterexample := lemma6_alstar_counterexample
  theorem2_learning := theorem2_alstarstar_learning
  theorem2_minimal_rafa := theorem2_optimal_basis_minimal_rafa
  theorem2_eq_gt_kappa_ce := theorem2_eq_gt_kappa_counterexample
  theorem4_n0_refutation := theorem4_n0_edge_refutation
  theorem4_separation := theorem4_rafa_vs_nfa_and_ufa
  lemma13_stepWord := lemma13_residual_stepWord_language
  theorem5_separation := theorem5_rafa_vs_ufa_and_nfa
  theorem5_trichotomy_refutation := theorem5_trichotomy_refutation_n2
  theorem6_separation := theorem6_rafa_vs_dfa

end PNP.BerndtLLR17ResidualAFAAtlas
