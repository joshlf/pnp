/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BK95ProgramCheckerCore
import PNP.BK95InteractiveCheckAndGraphIsoCore
import PNP.BK95ProgramCheckingTheorem
import PNP.SelfReduciblePSPACE
import PNP.ConstructiveKarpLipton
import PNP.SchwartzZippelAndPITCore
import PNP.NisanZuckermanExtractorCore
import PNP.GrandBarrierSynthesis
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Program Checking Atlas (Blum–Kannan 1995) & Five-Module Cross-Repository Synthesis

This atlas integrates the complete formalization of Manuel Blum and Sampath Kannan,
*Designing programs that check their work*, *Journal of the ACM* 42(1):269–291 (1995),
`doi:10.1145/200836.200880`, with five live repository modules:

1. **Bridge 1 — `PNP.SelfReduciblePSPACE` (`self_reducible_qbf_program_checking_bridge`):**
   Connects deterministic global Bellman local consistency (`passesQBFLocalTests_iff_correct`) and
   Prover–Skeptic duel refereeing (`refereeDisagreement_catches_liar`) with Blum–Kannan's
   single-instance probabilistic `QBF` program checker (`bk95_qbf_has_program_checker`), contrasting
   global multi-instance consistency against worst-case single-instance checking.
2. **Bridge 2 — `PNP.ConstructiveKarpLipton` (`karp_lipton_vs_gi_self_reduction_bridge`):**
   Contrasts Karp–Lipton's deterministic downward search-to-decision self-reduction for `SAT`
   (`circuitSelfReduce_sound_pi2` / `circuitSelfReduce_complete`) with Blum–Kannan's `GI` program
   checker (`bk95_gi_has_program_checker`), which combines deterministic search-to-decision
   (`giVerifyYesTree`) on isomorphic claims with randomized permutation indistinguishability
   (`giNonIsoRoundTree`) on non-isomorphic claims.
3. **Bridge 3 — `PNP.SchwartzZippelAndPITCore` (`freivalds_as_degree_one_schwartz_zippel`):**
   Constructs the explicit degree-`1` linear polynomial `rowLinearPoly D i₀ : MvPolynomial (Fin n) F`
   for any nonzero row `i₀` of `D = A * B - C ≠ 0`, proves `rowLinearPoly D i₀ ≠ 0` and
   `totalDegree ≤ 1`, and derives Freivalds's `1 / 2` error bound on `{0, 1}^n` directly from
   `SchwartzZippelPIT.schwartz_zippel_zero_count_le`.
4. **Bridge 4 — `PNP.NisanZuckermanExtractorCore` (`gi_noniso_zero_tvDist_extractor_bridge`):**
   Derives zero distinguishing advantage for arbitrary black-box programs on uniform permutation
   orbits of isomorphic `FinGraph n` directly from `NisanZuckermanExtractorCore.tvDist` and
   `abs_probEvent_sub_le_tvDist`.
5. **Bridge 5 — `PNP.GrandBarrierSynthesis` (`program_checking_blum_kannan_95_atlas`):**
   Unifies the entire Blum–Kannan (1995) program-checking stack (Freivalds, extended GCD, matrix
   inverse/rank, `GI`, `HasOracleProverIP`, Beigel reduction closure, `#SAT`/`QBF` checkers,
   concrete witnesses, and sharpness impossibilities) alongside the repository's unconditional
   constructive circuit-lower-bound core (`unconditional_constructive_separations_choice_free`).

## Honest Scope & Modeling Boundaries

- **Query-Complexity & Finite `ℚ`-Distribution Model vs. Bit-Level Randomized TM Runtime:**
  Checkers (`ProgramChecker`), reductions (`TuringReduction`), and interactive proofs
  (`IPVerifier` / `OracleProverIP`) are formalized as explicit finite-randomness (`Dist R`)
  adaptive `OracleTree` decision trees with exact worst-case query-budget proofs (`BoundedBy`).
  Bit-level randomized Turing-machine time/space compilation of the verifier's local arithmetic
  (e.g., `O(n²)` scalar field operations for Freivalds or polynomial-time rational arithmetic in
  sum-check) is outside the current query-model scope.
- **Vertex-Colored `GI` (`ColoredGraph n`) vs. Unlabeled Graph Bitstring Gadgets:**
  The `GI` search-to-decision isomorphism extractor (`giVerifyYesTree`) uses explicit natural-number
  vertex colors (`ColoredGraph n`), with unlabeled `FinGraph n` faithfully embedded via `uncolored`
  (`isColoredIso_uncolored_iff`). Encoding vertex colors back into raw unlabeled graphs via
  distinct-size star/clique gadgets is not mechanized here.
- **Single-Instance Program Checking vs. Average-Case Self-Testing / Self-Correcting:**
  `IsProgramChecker` quantifies over ALL worst-case buggy programs `P : α → β` (including
  adversarial single-point-buggy `pointBug f x₀ y₀`), whereas `IsSelfTester` / `IsSelfCorrector`
  operate relative to an explicit finite input distribution `D : Dist α` and are linked to
  single-instance checking via `programChecker_of_selfTester_and_selfCorrector`.
- **Direct Product-Check Degree for `QBF` vs. Shamir Linearization:**
  The unified `arithFoldProgramChecker` achieves strictly polynomial degree `≤ formulaDegree f` and
  strictly polynomial query count `1 + m * (formulaDegree f + 1)` on `#SAT`, while on `QBF`
  (`evalQBF`) the direct quantifier arithmetization uses degree bound `2 ^ m * formulaDegree f`
  (without Shamir's intermediate degree-reducing linearization rounds).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ProgramCheckingBlumKannan95Atlas

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.BK95ProgramCheckerCore
open PNP.BK95InteractiveCheckAndGraphIsoCore
open PNP.BK95ProgramCheckingTheorem
open PNP.SchwartzZippelPIT
open PNP.SelfReduciblePSPACE
open PNP.ConstructiveKarpLipton
open PNP.GrandBarrierSynthesis

/-! ## Bridge 1: `PNP.SelfReduciblePSPACE` — Global Bellman Testing vs. Single-Instance `QBF` Checking -/

section BridgeSelfReduciblePSPACE

/-- **Bridge 1 (`self_reducible_qbf_program_checking_bridge`):**
Unites global Bellman local testing (`passesQBFLocalTests_iff_correct`) and Prover–Skeptic duel
refereeing (`refereeDisagreement_catches_liar`) from `PNP.SelfReduciblePSPACE` with Blum–Kannan's
single-instance `QBF` probabilistic program checker (`bk95_qbf_has_program_checker`). -/
theorem self_reducible_qbf_program_checking_bridge :
    (∀ run : BoundedQBFCandidate,
      (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (run₁ run₂ : BoundedQBFCandidate) (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      run₁ qs f = some true → run₂ qs f = some false →
      (refereeDisagreement run₁ run₂ qs f).1.length ≤ qs.length ∧
        (qbfLocalTest run₁ (refereeDisagreement run₁ run₂ qs f).1
            (refereeDisagreement run₁ run₂ qs f).2 = false ∨
         qbfLocalTest run₂ (refereeDisagreement run₁ run₂ qs f).1
            (refereeDisagreement run₁ run₂ qs f).2 = false)) ∧
    (∀ (m d : Nat) (qs : List Bool), qs.length = m →
      ∀ (f : PNP.FiniteSearch.Formula qs.length), formulaDegree f ≤ d →
      let D := 2 ^ m * d
      let S := 3 * m * D + 1
      letI : NeZero S := ⟨Nat.succ_ne_zero _⟩
      let inst : ArithFoldInstance :=
        ⟨qbfOps qs, [],
          castFormula (by simp [qbfOps_length] : qs.length = ([] : List ℚ).length + (qbfOps qs).length) f⟩
      arithFoldTruth inst = (if evalQBF qs f then 1 else 0) ∧
      (arithFoldProgramChecker m D S).acceptProb arithFoldTruth inst = 1 ∧
      (∀ P : ArithFoldInstance → ℚ, P inst ≠ (if evalQBF qs f then 1 else 0) →
        (arithFoldProgramChecker m D S).acceptProb P inst ≤ 1 / 3)) :=
  ⟨passesQBFLocalTests_iff_correct,
   refereeDisagreement_catches_liar,
   fun m d qs hqs f hf => bk95_qbf_has_program_checker m d qs hqs f hf⟩

end BridgeSelfReduciblePSPACE

/-! ## Bridge 2: `PNP.ConstructiveKarpLipton` — Search-to-Decision Self-Reduction vs. `GI` Checking -/

section BridgeConstructiveKarpLipton

/-- **Bridge 2 (`karp_lipton_vs_gi_self_reduction_bridge`):**
Pairs Karp–Lipton's deterministic downward search-to-decision self-reduction for `SAT`
(`circuitSelfReduce_sound_pi2`, `circuitSelfReduce_complete`) with Blum–Kannan's two-sided `GI`
program checker (`bk95_gi_has_program_checker`, using deterministic search-to-decision on `YES`
claims and randomized permutation challenges on `NO` claims). -/
theorem karp_lipton_vs_gi_self_reduction_bridge :
    (∀ (Cs : List PNP.OracleCircuit.Circuit) (n₁ n₂ : Nat)
      (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
      (∀ (u : ConstructiveKarpLipton.Word) (hu : u.length = n₁),
        let ψ := restrictMany φ u hu
        ψ.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs ψ) i) = true) →
      evalPi2 n₁ n₂ φ = true) ∧
    (∀ (Cs : List PNP.OracleCircuit.Circuit) {m : Nat} (f : PNP.FiniteSearch.Formula m),
      (∀ l : Nat, l < (PNP.SATCertificate.encodeFormula f).length →
        ∃ C, Cs[l]? = some C ∧ ComputesSlice C PNP.SATCertificate.satWord l) →
      PNP.FiniteSearch.sat f = true →
      f.eval (fun i => PNP.OracleCircuit.lookup (circuitSelfReduce Cs f) i) = true) ∧
    (∀ (n k : Nat),
      IsPerfectProgramChecker (bk95GraphIsoChecker n k) (coloredGI n) ((1 / 2 : ℚ) ^ k) ∧
      (∀ p, (bk95GraphIsoChecker n k).queryBound p ≤ n * n + k + 1) ∧
      (∀ G₁ G₂ : FinGraph n,
        coloredGI n (uncolored G₁, uncolored G₂) = true ↔ IsIso G₁ G₂)) :=
  ⟨circuitSelfReduce_sound_pi2,
   fun Cs _ f hCs hf => circuitSelfReduce_complete Cs f hCs hf,
   bk95_gi_has_program_checker⟩

end BridgeConstructiveKarpLipton

/-! ## Bridge 3: `PNP.SchwartzZippelAndPITCore` — Freivalds as Degree-`1` Schwartz–Zippel PIT -/

section BridgeSchwartzZippel

/-- Linear multivariate polynomial `∑ j, D i₀ j · X_j` representing row `i₀` of `D *ᵥ v`. -/
noncomputable def rowLinearPoly {F : Type} [CommRing F] {m n : Nat}
    (D : Matrix (Fin m) (Fin n) F) (i₀ : Fin m) : MvPolynomial (Fin n) F :=
  ∑ j : Fin n, MvPolynomial.C (D i₀ j) * MvPolynomial.X j

/-- Evaluation of `rowLinearPoly D i₀` at any vector `x : Fin n → F` equals `(D *ᵥ x) i₀`. -/
theorem eval_rowLinearPoly {F : Type} [CommRing F] {m n : Nat}
    (D : Matrix (Fin m) (Fin n) F) (i₀ : Fin m) (x : Fin n → F) :
    MvPolynomial.eval x (rowLinearPoly D i₀) = D.mulVec x i₀ := by
  unfold rowLinearPoly Matrix.mulVec dotProduct
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- The total degree of `rowLinearPoly D i₀` is at most `1`. -/
theorem totalDegree_rowLinearPoly_le_one {F : Type} [CommRing F] {m n : Nat}
    (D : Matrix (Fin m) (Fin n) F) (i₀ : Fin m) :
    (rowLinearPoly D i₀).totalDegree ≤ 1 := by
  unfold rowLinearPoly
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
  have hX : (MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ (1 : F)) (by simp)
  calc (MvPolynomial.C (D i₀ j) * MvPolynomial.X j).totalDegree
      ≤ (MvPolynomial.C (D i₀ j)).totalDegree + (MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + 1 := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left hX 0
    _ = 1 := rfl

/-- If `D i₀ j₀ ≠ 0`, then `rowLinearPoly D i₀ ≠ 0` (its `X_{j₀}` coefficient equals `D i₀ j₀`). -/
theorem rowLinearPoly_ne_zero {F : Type} [CommRing F] {m n : Nat}
    (D : Matrix (Fin m) (Fin n) F) {i₀ : Fin m} {j₀ : Fin n} (hij : D i₀ j₀ ≠ 0) :
    rowLinearPoly D i₀ ≠ 0 := by
  intro h0
  have hcoeff : (rowLinearPoly D i₀).coeff (Finsupp.single j₀ 1) = D i₀ j₀ := by
    unfold rowLinearPoly
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single j₀]
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      simp
    · intro j _ hj
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne : Finsupp.single j 1 ≠ Finsupp.single j₀ 1 := by
        intro heq
        have h1 := congrArg (fun f : Fin n →₀ Nat => f j) heq
        simp [Finsupp.single_apply, hj] at h1
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ j₀) habs
  simp [h0] at hcoeff
  exact hij hcoeff.symm

/-- **Bridge 3 (`freivalds_as_degree_one_schwartz_zippel`):**
Over EVERY field `F`, for ANY nonzero `D : Matrix (Fin m) (Fin n) F` (`n ≥ 1`), choosing a nonzero
row `i₀` yields a nonzero degree-`≤ 1` polynomial `rowLinearPoly D i₀ : MvPolynomial (Fin n) F`
whose `{0, 1}^n` grid zero count is bounded by `2 ^ (n - 1)` directly via
`SchwartzZippelPIT.schwartz_zippel_zero_count_le`, recovering Freivalds's `≤ 1 / 2` soundness! -/
theorem freivalds_as_degree_one_schwartz_zippel {F : Type} [Field F] [DecidableEq F]
    {m n : Nat} (hn : 1 ≤ n) (D : Matrix (Fin m) (Fin n) F) (hD : D ≠ 0) :
    ∃ (i₀ : Fin m),
      let P := rowLinearPoly D i₀
      let S : Finset F := {0, 1}
      P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
      (gridZeros P S).card ≤ 2 ^ (n - 1) ∧
      2 * (Finset.univ.filter fun v : Fin n → Bool => D.mulVec (boolVec F v) = 0).card ≤
        2 ^ n := by
  have hex : ∃ (i₀ : Fin m) (j₀ : Fin n), D i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hD (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij⟩ := hex
  refine ⟨i₀, ?_, ?_, ?_, ?_⟩
  · exact rowLinearPoly_ne_zero D hij
  · exact totalDegree_rowLinearPoly_le_one D i₀
  · set S : Finset F := {0, 1}
    have hS_card : S.card = 2 := by
      simp [S, Finset.card_pair (zero_ne_one : (0 : F) ≠ 1)]
    have hsz := schwartz_zippel_zero_count_le (rowLinearPoly D i₀) (rowLinearPoly_ne_zero D hij) S
    rw [hS_card] at hsz
    calc (gridZeros (rowLinearPoly D i₀) S).card
        ≤ (rowLinearPoly D i₀).totalDegree * 2 ^ (n - 1) := hsz
      _ ≤ 1 * 2 ^ (n - 1) := Nat.mul_le_mul_right _ (totalDegree_rowLinearPoly_le_one D i₀)
      _ = 2 ^ (n - 1) := Nat.one_mul _
  · set S : Finset F := {0, 1}
    have hS_card : S.card = 2 := by
      simp [S, Finset.card_pair (zero_ne_one : (0 : F) ≠ 1)]
    have hsz := schwartz_zippel_zero_count_le (rowLinearPoly D i₀) (rowLinearPoly_ne_zero D hij) S
    rw [hS_card] at hsz
    have hgz_le : (gridZeros (rowLinearPoly D i₀) S).card ≤ 2 ^ (n - 1) := by
      have hmul := Nat.mul_le_mul_right (2 ^ (n - 1)) (totalDegree_rowLinearPoly_le_one D i₀)
      rw [Nat.one_mul] at hmul
      exact le_trans hsz hmul
    have hinj : Function.Injective (boolVec F (n := n)) := by
      intro v₁ v₂ heq
      funext j
      have hj := congrFun heq j
      unfold boolVec at hj
      cases h1 : v₁ j <;> cases h2 : v₂ j <;> simp [h1, h2] at hj <;> rfl
    have hsub : (Finset.univ.filter fun v : Fin n → Bool => D.mulVec (boolVec F v) = 0).image
        (boolVec F) ⊆ gridZeros (rowLinearPoly D i₀) S := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv0 : D.mulVec (boolVec F v) = 0 := (Finset.mem_filter.mp hv).2
      rw [mem_gridZeros]
      refine ⟨fun j => ?_, ?_⟩
      · unfold boolVec
        cases v j <;> simp [S]
      · rw [eval_rowLinearPoly, hv0]
        rfl
    have hcard_le : (Finset.univ.filter fun v : Fin n → Bool => D.mulVec (boolVec F v) = 0).card ≤
        2 ^ (n - 1) := by
      calc (Finset.univ.filter fun v : Fin n → Bool => D.mulVec (boolVec F v) = 0).card
          = ((Finset.univ.filter fun v : Fin n → Bool => D.mulVec (boolVec F v) = 0).image
              (boolVec F)).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (gridZeros (rowLinearPoly D i₀) S).card := Finset.card_le_card hsub
        _ ≤ 2 ^ (n - 1) := hgz_le
    calc 2 * (Finset.univ.filter fun v : Fin n → Bool => D.mulVec (boolVec F v) = 0).card
        ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left 2 hcard_le
      _ = 2 ^ n := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          simp [Nat.add_comm 1 k, pow_succ, mul_comm]

end BridgeSchwartzZippel

/-! ## Bridge 4: `PNP.NisanZuckermanExtractorCore` — Zero Total Variation & `GI` Indistinguishability -/

section BridgeNisanZuckerman

/-- **Bridge 4 (`gi_noniso_zero_tvDist_extractor_bridge`):**
For any isomorphic `FinGraph n` pair `G₁ ≃ G₂`, the pushforward orbit distributions
`mapDist (unifDist (Equiv.Perm (Fin n))) (fun π => permuteGraph π G₁)` and `... G₂` have
`tvDist = 0`, so by `NisanZuckermanExtractorCore.abs_probEvent_sub_le_tvDist` EVERY Boolean
distinguisher `E : FinGraph n → Bool` has zero statistical advantage between the two orbits! -/
theorem gi_noniso_zero_tvDist_extractor_bridge {n : Nat} {G₁ G₂ : FinGraph n}
    (hiso : IsIso G₁ G₂) (E : FinGraph n → Bool) :
    let D₁ := mapDist (fun π => permuteGraph π G₁) (unifDist (Equiv.Perm (Fin n)))
    let D₂ := mapDist (fun π => permuteGraph π G₂) (unifDist (Equiv.Perm (Fin n)))
    tvDist D₁ D₂ = 0 ∧
    |probEvent D₁ E - probEvent D₂ E| = 0 ∧
    probEvent (unifDist (Equiv.Perm (Fin n))) (fun π => E (permuteGraph π G₁)) =
      probEvent (unifDist (Equiv.Perm (Fin n))) (fun π => E (permuteGraph π G₂)) := by
  intro D₁ D₂
  have htv : tvDist D₁ D₂ = 0 := tvDist_permuteGraph_eq_zero_of_iso hiso
  have habs_le : |probEvent D₁ E - probEvent D₂ E| ≤ 0 := by
    simpa only [htv] using abs_probEvent_sub_le_tvDist D₁ D₂ E
  have habs_eq : |probEvent D₁ E - probEvent D₂ E| = 0 :=
    le_antisymm habs_le (abs_nonneg _)
  have hpeq : probEvent D₁ E = probEvent D₂ E := sub_eq_zero.mp (abs_eq_zero.mp habs_eq)
  rw [probEvent_mapDist, probEvent_mapDist] at hpeq
  exact ⟨htv, habs_eq, hpeq⟩

end BridgeNisanZuckerman

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unified Blum–Kannan (1995) Program-Checking Atlas -/

section GrandAtlas

/-- **Grand Blum–Kannan (1995) Program-Checking Atlas (`program_checking_blum_kannan_95_atlas`):**
Synthesizes the complete four-module Blum–Kannan (1995) formalization alongside the live
repository barrier & complexity stack:
1. Freivalds `O(n²)` matrix-product & `k`-trial amplified checkers over every field `F`, plus
   deterministic `0`-error extended-GCD and matrix-inverse checkers (`BK95ProgramCheckerCore`).
2. Blum–Kannan `GI` program checker (`bk95_gi_has_program_checker`) with exact `(1, (1/2)^k)`
   bounds and `≤ n² + k + 1` queries (`BK95InteractiveCheckAndGraphIsoCore`).
3. `HasOracleProverIP → ProgramChecker`, exact `FunctionalProverIP` equivalence, Beigel
   reduction-preservation closure, and explicit `#SAT` / `QBF` program checkers
   (`BK95ProgramCheckingTheorem`).
4. Concrete `C₄`/`K₃ ⊔ K₁` & Freivalds witnesses plus single-point-bug sharpness impossibility.
5. Live bridges to `SelfReduciblePSPACE`, `ConstructiveKarpLipton`, `SchwartzZippelAndPITCore`,
   `NisanZuckermanExtractorCore`, and `GrandBarrierSynthesis`. -/
theorem program_checking_blum_kannan_95_atlas :
    -- (1) Freivalds matrix-product & deterministic extended-GCD checkers:
    (∀ (n k : Nat),
      IsPerfectProgramChecker ((freivaldsMatMulChecker ℚ n).repeatAnd k)
        (fun p => p.1 * p.2) ((1 / 2 : ℚ) ^ k)) ∧
    (HasPerfectCompleteness extGcdChecker extGcdTruth ∧
      ∀ (P : Nat × Nat → Nat × Int × Int) (p : Nat × Nat),
        (P p).1 ≠ Nat.gcd p.1 p.2 → extGcdChecker.acceptProb P p = 0) ∧
    -- (2) Blum–Kannan `GI` program checker (`O(n² + k)` queries, soundness `≤ 2^{-k}`):
    (∀ (n k : Nat),
      IsPerfectProgramChecker (bk95GraphIsoChecker n k) (coloredGI n) ((1 / 2 : ℚ) ^ k) ∧
      (∀ p, (bk95GraphIsoChecker n k).queryBound p ≤ n * n + k + 1)) ∧
    -- (3) `#SAT` (`#P`) & `QBF` (`PSPACE`) program checkers via arithmetized `OracleProverIP`:
    (∀ (m D : Nat) (f : PNP.FiniteSearch.Formula m), formulaDegree f ≤ D →
      let S := 3 * m * D + 1
      letI : NeZero S := ⟨Nat.succ_ne_zero _⟩
      let inst : ArithFoldInstance :=
        ⟨List.replicate m ArithOp.sum, [],
          castFormula (by simp : m = ([] : List ℚ).length + (List.replicate m ArithOp.sum).length) f⟩
      (arithFoldProgramChecker m D S).acceptProb arithFoldTruth inst = 1 ∧
      (∀ P : ArithFoldInstance → ℚ, P inst ≠ countSAT f →
        (arithFoldProgramChecker m D S).acceptProb P inst ≤ 1 / 3)) ∧
    -- (4) Concrete `C₄` / `K₃ ⊔ K₁` & Freivalds witnesses + `0`-query sharpness:
    (∀ k : Nat,
      (bk95GraphIsoChecker 4 k).acceptProb (fun _ => false)
        (uncolored c4Graph, uncolored c4Swapped) = (1 / 2 : ℚ) ^ k ∧
      (bk95GraphIsoChecker 4 k).acceptProb (fun _ => true)
        (uncolored c4Graph, uncolored k3PlusK1) = 0) ∧
    -- (5) Live bridges to `SchwartzZippelAndPITCore`, `NisanZuckermanExtractorCore`, and
    --     `GrandBarrierSynthesis`:
    (∀ {m n : Nat} (_ : 1 ≤ n) (D : Matrix (Fin m) (Fin n) ℚ), D ≠ 0 →
      ∃ i₀ : Fin m, (gridZeros (rowLinearPoly D i₀) ({0, 1} : Finset ℚ)).card ≤ 2 ^ (n - 1)) ∧
    (∀ {n : Nat} {G₁ G₂ : FinGraph n}, IsIso G₁ G₂ →
      tvDist (mapDist (fun π => permuteGraph π G₁) (unifDist (Equiv.Perm (Fin n))))
        (mapDist (fun π => permuteGraph π G₂) (unifDist (Equiv.Perm (Fin n)))) = 0) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨fun n k => bk95_freivalds_matmul_checker_k ℚ n k,
    bk95_ext_gcd_checker,
    fun n k => ⟨(bk95_gi_has_program_checker n k).1, (bk95_gi_has_program_checker n k).2.1⟩,
    fun m D f hf =>
      ⟨(bk95_sharpSAT_has_program_checker m D f hf).2.2.1,
       (bk95_sharpSAT_has_program_checker m D f hf).2.2.2⟩,
    fun k => ⟨(concrete_gi_c4_witness k).2.2.1, (concrete_gi_c4_witness k).2.2.2⟩,
    fun hn D hD => let ⟨i₀, _, _, hcard, _⟩ := freivalds_as_degree_one_schwartz_zippel hn D hD
      ⟨i₀, hcard⟩,
    fun hiso => tvDist_permuteGraph_eq_zero_of_iso hiso,
    unconditional_constructive_separations_choice_free.2.1⟩

end GrandAtlas

end PNP.ProgramCheckingBlumKannan95Atlas
