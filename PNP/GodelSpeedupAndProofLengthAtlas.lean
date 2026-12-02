/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GodelProofLengthAndSkeletonCore
import PNP.BussLineCountAndSpeedupTheorem
import PNP.BussArithmeticalSpeedupSeparations
import PNP.ProofComplexityDiagonalizationAtlas
import PNP.StatmanOrevkovNonelementarySpeedup

/-!
# Atlas: Gödel Speed-Up, Number of Lines, and Proof-Length Separations

This capstone collects the results of `PNP.GodelProofLengthAndSkeletonCore`,
`PNP.BussLineCountAndSpeedupTheorem`, and `PNP.BussArithmeticalSpeedupSeparations`, following
Gödel (*Über die Länge von Beweisen*, 1936), Parikh (*Some results on the length of proofs*,
1973), Krajíček and Pudlák (1989), and Buss (*On Gödel's theorems on lengths of proofs I*,
J. Symbolic Logic 59(3):737–756, 1994), and places them next to the published
`PNP.ProofComplexityDiagonalizationAtlas` (reflection, consistency, and optimality) and
`PNP.StatmanOrevkovNonelementarySpeedup` (nonelementary cut speed-up).

## Packages

1. **`skeleton_unification_package`:** Robinson unification is sound, complete, and most
   general; a ground formula has a proof with a given skeleton iff the skeleton constraints
   unify; `k`-line provability is decided by `decideKLine`.
2. **`line_symbol_gap_package`:** lines never exceed symbols; Frege proves `dbl n` in `5 + 2n`
   lines but needs `3 * 2 ^ n` symbols; Substitution Frege proves `sq m` in `7 + m` lines but needs
   `2 ^ (2 ^ (m + 1))` symbols; symbols are superpolynomial in lines.
3. **`godel_buss_speedup_package`:** the concrete Gödel speed-up for every computable `f` (with
   infinitely many sped-up theorems), the unconditional strict reflection extension of the halting
   system, and decidability of bounded-line provability, the ingredient of the number-of-lines
   speed-up.
4. **`separation_barrier_package`:** published unconditional CNF separations, speed-up immunity as
   optimality, and the `coSatWord ∈ NP` route to a speed-up-immune verifier.
5. **`published_landscape_package`:** the published diagonalization atlas and the
   Statman–Orevkov nonelementary separation of cut and cut-free first-order proofs.

## Scope

Every package is proved without additional hypotheses beyond those stated in its formula. The
concrete Gödel speed-up is for a computation-based pair of proof systems, not for Peano
arithmetic; see the module documentation of `PNP.BussLineCountAndSpeedupTheorem`.
-/

namespace PNP.GodelSpeedupAndProofLengthAtlas

open PNP.GodelProofLengthAndSkeletonCore
open PNP.BussLineCountAndSpeedupTheorem
open PNP.BussArithmeticalSpeedupSeparations
open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel

/-- **Skeletons and unification:** Robinson unification is sound and complete with the
most-general property `σ ∘ μ = σ`; skeleton provability of ground formulas is equivalent to
success of unification on the skeleton constraints; `decideKLine` decides `k`-line provability. -/
theorem skeleton_unification_package :
    (∀ (P : List Eqn) (μ : Subst), unify P = some μ → Unifies μ P) ∧
    (∀ (P : List Eqn) (σ : Subst), Unifies σ P →
      ∃ μ : Subst, unify P = some μ ∧ σ.comp μ = σ) ∧
    (∀ P : List Eqn, unify P = none ↔ ¬ ∃ σ : Subst, Unifies σ P) ∧
    (∀ (H : HilbertSystem) (S : List Just) (φ : Tm), φ.Ground →
      (ProvableWith H S φ ↔ S ≠ [] ∧ SkelWF H S ∧ (unify (skelEqns H S φ)).isSome = true)) ∧
    (∀ (H : HilbertSystem) (k : Nat) (φ : Tm), φ.Ground →
      (KLineProvable H k φ ↔ decideKLine H k φ = true)) :=
  ⟨unify_sound, unify_complete, unify_none_iff,
    fun H S _ hφ => provableWith_iff_unify H S hφ,
    fun H k _ hφ => kLineProvable_iff_decide H k hφ⟩

/-- **Lines versus symbols:** the line count never exceeds the symbol count, and there are
exponential (Frege) and doubly exponential (Substitution Frege) gaps in the other direction. -/
theorem line_symbol_gap_package :
    (∀ (S : List Just) (fs : Nat → Tm), lines S ≤ symLen S fs) ∧
    (∀ n : Nat, KLineProvable luk (5 + 2 * n) (dbl n) ∧ Taut (dbl n) ∧
      ∀ (S : List Just) (fs : Nat → Tm) (τs : Nat → Subst), Proves luk S fs τs (dbl n) →
        3 * 2 ^ n ≤ symLen S fs) ∧
    (∀ m : Nat, (∃ (S : List SFJust) (fs : Nat → Tm) (τs : Nat → Subst),
      S.length = 7 + m ∧ SFProves luk S fs τs (sq m)) ∧ Taut (sq m) ∧
      ∀ (S : List SFJust) (fs : Nat → Tm) (τs : Nat → Subst), SFProves luk S fs τs (sq m) →
        2 ^ (2 ^ (m + 1)) ≤ symLen S fs) ∧
    (∀ c k : Nat, ∃ n : Nat, lukLines.Proves (dbl n) (5 + 2 * n) ∧
      ¬ lukSymbols.Proves (dbl n) (c * (5 + 2 * n + 1) ^ k)) :=
  ⟨fun S fs => lines_le_symLen S fs, luk_exp_gap, sf_double_exp_gap,
    lukSymbols_superpoly_in_lines⟩

/-- **Gödel–Buss speed-up:** for every computable `f`, the reflection extension `reflSys` speeds up
the sound halting system `haltSys` by more than `f` on infinitely many theorems; the extension is
strictly stronger in the simulation preorder; bounded-line provability of ground formulas in
schematic Hilbert systems is decidable. -/
theorem godel_buss_speedup_package :
    (∀ f : Nat → Nat, Computable f → ∀ N : Nat,
      ∃ (c : Nat.Partrec.Code) (q : reflSys.Proof), SpeedupAt haltSys reflSys f c q ∧ Halts c ∧
        ¬ HasProofLe haltSys c N) ∧
    (∀ f : Nat → Nat, Computable f →
      Set.Infinite {c : Nat.Partrec.Code | ∃ q : reflSys.Proof, SpeedupAt haltSys reflSys f c q}) ∧
    (Simulates reflRel haltRel ∧ ¬ Simulates haltRel reflRel) ∧
    (∀ (H : HilbertSystem) (φ : Tm), φ.Ground → ∀ n : Nat,
      (HasProofLe (hilbertLines H) φ n ↔ decideLinesLe H n φ = true)) :=
  ⟨concrete_godel_speedup, concrete_godel_speedup_infinite, halt_strict_reflection,
    fun H _ hφ n => hasProofLe_lines_decide H hφ n⟩

/-- **Separations and the optimality barrier:** the published unconditional CNF separations,
speed-up immunity as optimality, and a speed-up-immune verifier from `coSatWord ∈ NP`. -/
theorem separation_barrier_package :
    (¬ PNP.BussFregePHP.PSimulates PNP.BussFregePHP.treeResSystem
        PNP.BussFregePHP.pkFregeSystem) ∧
    (∀ (L : PropLanguage) (Adm : ProofRel L → Prop) (P : ProofRel L),
      OptimalIn Adm P ↔ ∀ Q : ProofRel L, Adm Q → ¬ SuperpolySpeedup P Q) ∧
    (∀ (L : PropLanguage) (P Q : ProofRel L), PolyBounded P → Q.IsSound → Simulates P Q) ∧
    (PNP.SATCertificate.InNP PNP.OptimalProofSystems.coSatWord →
      ∃ U : PNP.OptimalProofSystems.CookReckhowVerifier,
        PNP.OptimalProofSystems.IsOptimalProofSystem U ∧
          ∀ Q : ProofRel wordLang, VerifierAdm Q → ¬ SuperpolySpeedup (ofVerifier U) Q) :=
  ⟨published_cnf_separations.1, fun _ Adm P => optimalIn_iff_no_superpolySpeedup Adm P,
    fun _ _ _ hP hQ => polyBounded_simulates_sound hP hQ,
    coNP_in_NP_gives_speedup_immune_verifier⟩

/-- **Published landscape:** the proof-complexity diagonalization atlas (optimality and
verifiers, finitistic consistency bounds, strict reflection towers, the `Res(k)` hierarchy, and
Extended Frege optimality via reflection) and the Statman–Orevkov nonelementary separation: for
every tower height `d`, cut-free first-order proofs of `towerGoal n` eventually need more than
`iterTower d` of the lines of the proof with cut. -/
theorem published_landscape_package :
    (∀ U : PNP.OptimalProofSystems.CookReckhowVerifier,
      PNP.OptimalProofSystems.IsOptimalProofSystem U ↔ OptimalIn VerifierAdm (ofVerifier U)) ∧
    (∀ d : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      ∀ dCF : PNP.HerbrandAndCutFreeLKCore.FOLKProof false
          PNP.StatmanOrevkovNonelementarySpeedup.orevkovAxioms
          [PNP.StatmanOrevkovNonelementarySpeedup.towerGoal n],
        PNP.StatmanOrevkovNonelementarySpeedup.iterTower d
            (PNP.StatmanOrevkovNonelementarySpeedup.orevkovCutProof n).proofLines <
          dCF.proofLines) := by
  refine ⟨PNP.ProofComplexityDiagonalizationAtlas.proof_complexity_diagonalization_atlas.1,
    fun d => ?_⟩
  obtain ⟨N₀, h⟩ := PNP.StatmanOrevkovNonelementarySpeedup.statman_orevkov_nonelementary_speedup.2.2.2 d
  exact ⟨N₀, fun n hn dCF => (h n hn dCF).1⟩

/-- **Gödel speed-up and proof-length atlas:** the conjunction of the five packages. -/
theorem godel_speedup_and_proof_length_atlas :
    ((∀ (P : List Eqn) (μ : Subst), unify P = some μ → Unifies μ P) ∧
      (∀ (H : HilbertSystem) (k : Nat) (φ : Tm), φ.Ground →
        (KLineProvable H k φ ↔ decideKLine H k φ = true))) ∧
    (∀ c k : Nat, ∃ n : Nat, lukLines.Proves (dbl n) (5 + 2 * n) ∧
      ¬ lukSymbols.Proves (dbl n) (c * (5 + 2 * n + 1) ^ k)) ∧
    (∀ f : Nat → Nat, Computable f →
      Set.Infinite {c : Nat.Partrec.Code | ∃ q : reflSys.Proof, SpeedupAt haltSys reflSys f c q}) ∧
    (Simulates reflRel haltRel ∧ ¬ Simulates haltRel reflRel) ∧
    (∀ (L : PropLanguage) (Adm : ProofRel L → Prop) (P : ProofRel L),
      OptimalIn Adm P ↔ ∀ Q : ProofRel L, Adm Q → ¬ SuperpolySpeedup P Q) :=
  ⟨⟨skeleton_unification_package.1, skeleton_unification_package.2.2.2.2⟩,
    line_symbol_gap_package.2.2.2, godel_buss_speedup_package.2.1,
    godel_buss_speedup_package.2.2.1, separation_barrier_package.2.1⟩

end PNP.GodelSpeedupAndProofLengthAtlas
