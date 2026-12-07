/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SU05ReedMullerCurvePRGCore
import PNP.SU05ReconstructionAndExtractorCore
import PNP.SU05ExtractorPRGMainAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Shaltiel–Umans (`2005`) Algebraic PRG & Seeded Extractors Capstone Atlas

This capstone atlas synthesizes the complete four-module formalization of Ronen Shaltiel and
Christopher Umans, *Simple extractors for all min-entropies and a new pseudorandom generator*,
*Journal of the ACM* 52(2):172–216 (March 2005, `doi:10.1145/1059513.1059516`; preliminary
version in *42nd IEEE Symposium on Foundations of Computer Science (FOCS '01)*, pp. 648–657,
`doi:10.1109/sfcs.2001.959941`), together with five live cross-module bridges across the
repository's automata, computability, alternation, self-reducibility, and barrier modules:

1. **Reed–Muller Curve PRG Core (`PNP.SU05ReedMullerCurvePRGCore`):**
   - Low-degree multivariate polynomials `MvPolyDeg p d r` over `𝔽_p = ZMod p` (`Fact p.Prime`),
     exact Schwartz–Zippel / DeMillo–Lipton zero-counting (`card_roots_le`: at most
     `r * p ^ (d - 1)` roots), Reed–Muller distance (`card_agree_le`), and unique determination
     under `r < p` (`eq_of_evalPoly_eq`).
   - Full-period `p^d - 1` cyclic linear generators `CyclicLinearGen p d` constructed for every
     prime `p` and dimension `d ≥ 1` via primitive elements of `GaloisField p d`
     (`exists_cyclicLinearGen`).
   - Shaltiel–Umans algebraic PRG `suPRG f A m x := j ↦ f(A^j x)` with exact shift invariance
     (`suPRG_shift_invariance`, `suPRG_shift_add`) and degree-`≤ r * t` curve restrictions
     (`restrictCurve_natDegree_le`, `restrictCurve_orbit_shift`).
2. **Next-Element Reconstruction & Min-Entropy Extractors
   (`PNP.SU05ReconstructionAndExtractorCore`):**
   - **Flagship Theorem 1 (`su05_yao_hybrid_next_element`, `su05_yao_hybrid_next_element_abs`):**
     Exact rational (`ℚ`) Yao hybrid telescoping extracting a single-oracle next-element
     predictor achieving success probability `≥ 1 / p + ε / (p * m)`, plus orbit-shift
     uniformity (`predictor_shift_invariant_success`).
   - **Flagship Theorem 2 (`iterOrbitReconstruct_correct`, `iterOrbitReconstruct_all_nonzero`,
     `reedSolomon_unique_decoding`, `su05_predictor_to_small_advice_reconstruction`,
     `su05_hardness_implies_prg`):**
     Noiseless iterative orbit reconstruction from `i` anchor symbols, exact Berlekamp–Welch
     radius Reed–Solomon unique curve decoding under `2 * (r * t) + 2 * e < p`, and the
     contrapositive hardness-to-PRG theorem.
   - **Flagship Theorem 3 (`su05_reconstruction_implies_extractor`,
     `su05_min_entropy_extractor_bridge`):**
     Finite min-entropy distributions `MinEntropySource X k`, variational statistical distance
     (`abs_distAcceptProb_sub_le_statDist`, `exists_test_eq_statDist`), and the exact counting
     theorem proving every `b`-bit reconstructible `su05Extractor` is a `(k, ε)`-seeded
     extractor whenever `(2 ^ b : ℚ) / (2 ^ k : ℚ) ≤ ε / 2`.
3. **Unified Theorem, Sharpness Bounds, & `𝔽_5` Witnesses
   (`PNP.SU05ExtractorPRGMainAndSharpnessTheorem`):**
   - **Flagship Theorem 4 (`su05_prg_and_extractor_unified_theorem`):** Unified hardness-to-PRG
     and min-entropy extractor theorem over arbitrary prime fields `𝔽_p`.
   - **Flagship Theorem 5 (`no_seedless_extractor_min_entropy_n_sub_one`,
     `deg_lt_p_sharpness_fermat`, `su05_sharpness_and_f5_witness_package`):** Seed necessity at
     min-entropy `N - 1`, Fermat `deg < p` threshold sharpness (`X^p` vs. `X`), and explicit
     kernel-checked `𝔽_5` witnesses (`cyclicGenF5` of exact order `24`, `suPRG_f5_witness`,
     `su05_f5_one_error_curve_recovery_witness`, `iterOrbitReconstruct_f5_witness`, and
     `su05_min_entropy_counting_witness`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Pairs finite-list DFA compilation and diagonal DFA
     regularity (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with
     concrete finite-field cyclic orbit generation (`cyclicGenF5`, `suPRG_f5_witness`) and
     exact finite-domain Yao hybrid decomposition.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with algebraic hardness-to-PRG and
     Reed–Muller unique curve reconstruction (`su05_hardness_implies_prg`,
     `su05_predictor_to_small_advice_reconstruction`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs alternating-time / bounded-space
     simulation (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with the
     reconstruction-to-extractor paradigm (`su05_reconstruction_implies_extractor`,
     `no_seedless_extractor_min_entropy_n_sub_one`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing certification
     for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with local curve
     error-correction and iterative orbit self-reconstruction
     (`iterOrbitReconstruct_all_nonzero`, `su05_f5_one_error_curve_recovery_witness`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the full Shaltiel–Umans (2005)
     algebraic PRG and extractor suite with the repository's non-wrapper constructive lower
     bounds (`satActiveVars_eq_sat`, `diagonalHardLang_not_inPPoly`) and consistency-conditional
     four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Honest Scope & Modeling Boundaries

- **Algebraic reconstruction & advice-description extractor model:** This formalization
  proves the exact finite-field algebraic curve-restriction bounds, full-period cyclic matrix
  generators via `GaloisField p d`, exact rational Yao hybrid next-element predictor
  extraction, noiseless iterative orbit reconstruction, unique Reed–Solomon error-correcting
  curve decoding within the Berlekamp–Welch radius `2 * (r * t) + 2 * e < p`, and the exact
  short-advice counting theorem from reconstruction to `(k, ε)`-seeded extractors.
- **Full multi-level list-decoding parameter optimization:** The full Shaltiel–Umans (2005)
  paper additionally chains `q`-ary Sudan / Guruswami–Sudan list-decoding over `𝔽_q` with
  recursive `d`-dimensional low-degree curve samplers, condenser composition, and Nisan–Wigderson
  bootstrap steps to achieve near-optimal seed length `O(log n)` for all min-entropies
  `k = Ω(log n)` simultaneously. Those asymptotic multi-level list-decoding and condenser
  composition optimizations are distinct follow-up layers outside the concrete unique-decoding
  and abstract `b`-bit advice reconstruction core formalized here.

## References

- R. Shaltiel and C. Umans, *Simple extractors for all min-entropies and a new pseudorandom
  generator*, *Journal of the ACM* 52(2):172–216, March 2005, `doi:10.1145/1059513.1059516`.
- R. Shaltiel and C. Umans, *Simple extractors for all min-entropies and a new pseudorandom
  generator*, *Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science
  (FOCS '01)*, pp. 648–657, 2001, `doi:10.1109/sfcs.2001.959941`.
- L. Trevisan, *Extractors and pseudorandom generators*, *Journal of the ACM* 48(4):860–879,
  2001, `doi:10.1145/502090.502099`.
-/

set_option autoImplicit false

namespace PNP.AlgebraicExtractorsShaltielUmans05Atlas

open scoped Polynomial
open PNP.SU05ReedMullerCurvePRGCore
open PNP.SU05ReconstructionAndExtractorCore
open PNP.SU05ExtractorPRGMainAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Connects concrete finite-list DFA compilation and diagonal DFA decidability
(`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with the explicit
order-`24` cyclic generator `cyclicGenF5` over `𝔽_5^2`, its kernel-checked PRG trajectory
`suPRG_f5_witness`, and the exact finite-sum Yao hybrid telescoping identity
(`prg_sub_unif_eq_sum_hybrids`). -/
theorem su05_bridge_finite_automata_cyclic_orbits :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    ((matA5 ^ 12 ≠ 1 ∧ matA5 ^ 8 ≠ 1 ∧ matA5 ^ 24 = 1) ∧
     suPRG f5Eval cyclicGenF5 6 seedE0 = ![2, 1, 4, 1, 2, 4]) ∧
    (∀ {p d m : ℕ} [Fact p.Prime] (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
      (D : (Fin m → ZMod p) → Bool),
      prgAcceptProb f A D - unifAcceptProb D =
        ∑ i : Fin m, (hybridAcceptProb f A D (i.val + 1) - hybridAcceptProb f A D i.val)) := by
  refine ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                         PNP.FiniteAutomata.decideWord_iff words⟩,
           PNP.FiniteAutomata.diagonal_language_regular⟩,
          ⟨matA5_order_exact, suPRG_f5_witness⟩,
          fun f A D => prg_sub_unif_eq_sum_hybrids f A D⟩

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive Peano proof checking (`primrecRel_proof_peano`,
`primrecPred_badCode`) with algebraic hardness-to-PRG security (`su05_hardness_implies_prg`)
and error-correcting Reed–Solomon curve reconstruction
(`su05_predictor_to_small_advice_reconstruction`). -/
theorem su05_bridge_peano_hardness_and_curve_decoding :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {p d m : ℕ} [Fact p.Prime] (_hm : 0 < m) (f : (Fin d → ZMod p) → ZMod p)
      (A : CyclicLinearGen p d) (D : (Fin m → ZMod p) → Bool) {ε : ℚ},
      (∀ (flip : Bool) (i : Fin m) (u : Fin m → ZMod p) (y z : ZMod p),
        unifExpect (fun x : Fin d → ZMod p =>
          boolToRat (decide (yaoNextPredictor (fun v => xor flip (D v)) i u y z
            (prgPrefix f A i x) = f (orbitPoint A x i.val)))) <
          (1 : ℚ) / p + ε / ((p : ℚ) * (m : ℚ))) →
      |prgAcceptProb f A D - unifAcceptProb D| < ε) ∧
    (∀ {p d r t e : ℕ} [Fact p.Prime], 2 * (r * t) + 2 * e < p →
      ∀ (P : MvPolyDeg p d r) (C : PolyCurve p d t) (y : ZMod p → ZMod p),
        hammingDistField (fun a => evalPoly P (evalCurve C a)) y ≤ e →
        ∃! g : Polynomial (ZMod p),
          g.natDegree ≤ r * t ∧
          hammingDistField (fun a => g.eval a) y ≤ e ∧
          ∀ a : ZMod p, g.eval a = evalPoly P (evalCurve C a)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun hm f A D _ε hhard => su05_hardness_implies_prg hm f A D hhard,
   fun hdist P C y herr => su05_predictor_to_small_advice_reconstruction hdist P C y herr⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer bounded-space / alternating-time simulation
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with the Shaltiel–Umans
reconstruction-to-extractor theorem (`su05_reconstruction_implies_extractor`) and the
impossibility of seedless extraction at min-entropy `N - 1`
(`no_seedless_extractor_min_entropy_n_sub_one`). -/
theorem su05_bridge_cks_pspace_extractors :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ {Src Seed Out : Type} [Fintype Src] [Fintype Seed] [Fintype Out]
      [Nonempty Seed] [Nonempty Out] [DecidableEq Src] [DecidableEq Out]
      (Ext : Src → Seed → Out) {b k : ℕ} {ε : ℚ},
      HasShortAdviceReconstruction Ext b (ε / 2) →
      (2 ^ b : ℚ) / (2 ^ k : ℚ) ≤ ε / 2 →
      IsSeededExtractor Ext k ε) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ E : (Fin N → Bool) → Bool,
      ∃ X : FinDist (Fin N → Bool),
        MinEntropySource X (N - 1) ∧
        statDist (pushforwardDist X E) (unifDist Bool) = 1 / 2) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   fun Ext _b _k _ε hrecon hent => su05_reconstruction_implies_extractor Ext hrecon hent,
   fun hN E => no_seedless_extractor_min_entropy_n_sub_one hN E⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs `PSPACE`-complete `TQBF` local downward self-testing (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with Shaltiel–Umans local orbit self-reconstruction
(`iterOrbitReconstruct_all_nonzero`) and kernel-checked 1-error Reed–Solomon curve recovery
over `𝔽_5` (`su05_f5_one_error_curve_recovery_witness`). -/
theorem su05_bridge_self_reducible_qbf_and_orbit_reconstruction :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {p d i : ℕ} (f : (Fin d → ZMod p) → ZMod p) (A : CyclicLinearGen p d)
      (P : (Fin i → ZMod p) → ZMod p) (x₀ : Fin d → ZMod p), x₀ ≠ 0 →
      (∀ x : Fin d → ZMod p, x ≠ 0 →
        P (fun j : Fin i => f (orbitPoint A x j.val)) = f (orbitPoint A x i)) →
      ∀ y : Fin d → ZMod p, y ≠ 0 →
        ∃ k : ℕ, k < p ^ d - 1 ∧
          orbitPoint A x₀ k = y ∧
          iterOrbitReconstruct P (fun j : Fin i => f (orbitPoint A x₀ j.val)) k = f y) ∧
    (∃! g : Polynomial (ZMod 5),
      g.natDegree ≤ 1 ∧
      hammingDistField (fun a => g.eval a) corruptedLineWordF5 ≤ 1 ∧
      (∀ a : ZMod 5, g.eval a = evalPoly l5Poly (evalCurve (affineLineCurve seedE0 (fun _ => 1)) a)) ∧
      g.eval 2 = 4) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun f A P x₀ hx₀ hP => iterOrbitReconstruct_all_nonzero f A P x₀ hx₀ hP,
   su05_f5_one_error_curve_recovery_witness⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites the entire Shaltiel–Umans (2005) algebraic PRG & extractor formalization (Flagship
Theorems 1–5, Schwartz–Zippel zero-counting, cyclic linear generators via `GaloisField p d`,
Yao next-element prediction, Reed–Solomon curve decoding, min-entropy seeded extraction,
seedless & Fermat sharpness lower bounds, and `𝔽_5` witnesses) with the non-wrapper
constructive lower-bound core of `PNP.GrandBarrierSynthesis` (`satActiveVars_eq_sat` and
Shannon's `diagonalHardLang ∉ P/poly`). -/
theorem algebraicExtractors_shaltielUmans05_grand_atlas :
    -- 1. Existence of full-period cyclic generators, Schwartz-Zippel, & curve degree bounds
    (∀ (p d : ℕ) [Fact p.Prime], 1 ≤ d →
      Nonempty (CyclicLinearGen p d) ∧
      (∀ (r : ℕ) (P : MvPolyDeg p d r), P.poly ≠ 0 →
        (rootFinset P).card ≤ r * p ^ (d - 1)) ∧
      (∀ (r t : ℕ) (P : MvPolyDeg p d r) (C : PolyCurve p d t),
        (restrictCurve P C).natDegree ≤ r * t ∧
        ∀ a : ZMod p, (restrictCurve P C).eval a = evalPoly P (evalCurve C a))) ∧
    -- 2. Yao hybrid next-element predictor & contrapositive hardness-to-PRG theorem
    (∀ {p d m : ℕ} [Fact p.Prime] (_hm : 0 < m) (f : (Fin d → ZMod p) → ZMod p)
      (A : CyclicLinearGen p d) (D : (Fin m → ZMod p) → Bool) {ε : ℚ},
      ε ≤ prgAcceptProb f A D - unifAcceptProb D →
      ∃ (i : Fin m) (u : Fin m → ZMod p) (y z : ZMod p),
        ε / (m : ℚ) ≤ suffixHybridGap f A D i u ∧
        (1 : ℚ) / p + ε / ((p : ℚ) * (m : ℚ)) ≤ yaoPredictorSuccessProb f A D i u ∧
        (1 : ℚ) / p + ε / ((p : ℚ) * (m : ℚ)) ≤
          unifExpect (fun x : Fin d → ZMod p =>
            boolToRat (decide (yaoNextPredictor D i u y z (prgPrefix f A i x) =
              f (orbitPoint A x i.val))))) ∧
    -- 3. Reconstruction-to-seeded-extractor theorem
    (∀ {Src : Type} [Fintype Src] [DecidableEq Src] {p d r m b k : ℕ} [Fact p.Prime] {ε : ℚ},
      0 < ε → b ≤ k → (2 : ℚ) / ε ≤ (2 ^ (k - b) : ℚ) →
      ∀ (encode : Src → MvPolyDeg p d r) (A : CyclicLinearGen p d),
        HasShortAdviceReconstruction (su05Extractor (m := m) encode A) b (ε / 2) →
        IsSeededExtractor (su05Extractor (m := m) encode A) k ε) ∧
    -- 4. Sharpness bounds (seedless impossibility & Fermat deg < p) + F5 kernel witnesses
    ((∀ {N : ℕ}, 1 ≤ N → ∀ E : (Fin N → Bool) → Bool,
        ∃ X : FinDist (Fin N → Bool),
          MinEntropySource X (N - 1) ∧
          statDist (pushforwardDist X E) (unifDist Bool) = 1 / 2) ∧
     (∀ (p : ℕ) [Fact p.Prime],
        (Polynomial.X ^ p : Polynomial (ZMod p)) ≠ Polynomial.X ∧
        ∀ a : ZMod p, (Polynomial.X ^ p : Polynomial (ZMod p)).eval a =
          (Polynomial.X : Polynomial (ZMod p)).eval a) ∧
     (matA5 ^ 12 ≠ 1 ∧ matA5 ^ 8 ≠ 1 ∧ matA5 ^ 24 = 1) ∧
     suPRG f5Eval cyclicGenF5 6 seedE0 = ![2, 1, 4, 1, 2, 4] ∧
     (fun k : Fin 6 => iterOrbitReconstruct toyLinearPredictorF5 ![1, 2] k.val) =
       ![1, 2, 3, 3, 0, 1]) ∧
    -- 5. Non-wrapper constructive lower-bound projections from GrandBarrierSynthesis
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨fun p d _ hd =>
            let hu := su05_prg_and_extractor_unified_theorem p d hd
            ⟨hu.1, hu.2.1, hu.2.2.1⟩,
          fun hm f A D _ε hadv => su05_yao_hybrid_next_element hm f A D hadv,
          fun hε hbk hgap encode A hrecon =>
            su05_min_entropy_extractor_bridge encode A hrecon
              (min_entropy_threshold_sufficient hε hbk hgap),
          ⟨fun hN E => no_seedless_extractor_min_entropy_n_sub_one hN E,
           fun p _ => ⟨(deg_lt_p_sharpness_fermat p).1, (deg_lt_p_sharpness_fermat p).2.2.2⟩,
           matA5_order_exact,
           suPRG_f5_witness,
           iterOrbitReconstruct_f5_witness⟩,
          ⟨hcore.1, hcore.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs the Shaltiel–Umans (2005) algebraic PRG & extractor suite with the consistency-conditional
relativization and Razborov–Rudich natural-proofs barrier conjuncts of
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under
`[Entailment.Consistent Peano]`. -/
theorem algebraicExtractors_shaltielUmans05_with_barriers [Entailment.Consistent Peano] :
    (∀ {Src Seed Out : Type} [Fintype Src] [Fintype Seed] [Fintype Out]
      [Nonempty Seed] [Nonempty Out] [DecidableEq Src] [DecidableEq Out]
      (Ext : Src → Seed → Out) {b k : ℕ} {ε : ℚ},
      HasShortAdviceReconstruction Ext b (ε / 2) →
      (2 ^ b : ℚ) / (2 ^ k : ℚ) ≤ ε / 2 →
      IsSeededExtractor Ext k ε) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun Ext _b _k _ε hrecon hent => su05_reconstruction_implies_extractor Ext hrecon hent,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
         hbar.2.1.1⟩

end PNP.AlgebraicExtractorsShaltielUmans05Atlas
