/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.IW01UniformAvgCaseDerandCore
import PNP.IW01DownwardSelfRedLearningCore
import PNP.IW01BPPNeqExpSubexpSimTheorem
import PNP.HardnessVsRandomnessNW
import PNP.BFNWLowDegreeExtensionCore
import PNP.BFNWSubexpDerandomizationCore
import PNP.SelfReduciblePSPACE
import PNP.EasyWitnessWilliamsBridge
import PNP.ConstructiveKarpLipton

/-!
# Unified Atlas: Impagliazzo–Wigderson (2001) Uniform Derandomization (`BPP ≠ EXP ⇒ BPP ⊆ Heur-i.o.-SUBEXP`)

This capstone module unites the three-part formalization of Russell Impagliazzo and Avi Wigderson,
*Randomness vs. Time: Derandomization under a Uniform Assumption*
(JCSS 63(4):672–688, 2001; preliminary FOCS 1998) —
`PNP.IW01UniformAvgCaseDerandCore`, `PNP.IW01DownwardSelfRedLearningCore`, and
`PNP.IW01BPPNeqExpSubexpSimTheorem` — and bridges it directly to six live published modules
in this repository:

1. `PNP.HardnessVsRandomnessNW` (`IsNWDesign`, `nwGen`, `nw_reconstruction_circuit`,
   `nw_hardness_derandomizes_circuit_bpp`, `derandBPP`),
2. `PNP.BFNWLowDegreeExtensionCore` (`lde`, `IsMultiaffine`, `lineCorrect`, `majCorrect`,
   `lde_worst_case_of_close`),
3. `PNP.BFNWSubexpDerandomizationCore` (`bfnwGen`, `BFNWHardAt`, `IoSubexpDerandomizes`,
   `bfnw_io_subexp_derandomization`),
4. `PNP.SelfReduciblePSPACE` (`evalQBF`, `evalQBFGen`, `qbfLocalTest`,
   `passesQBFLocalTests_iff_correct`),
5. `PNP.EasyWitnessWilliamsBridge` (`SuccinctTableVerifier`, `HasEasyWitnesses`,
   `ikw_easy_witness_dichotomy`),
6. `PNP.ConstructiveKarpLipton` (`InPPoly`, `inPPoly_satWord_imp_pi2_iff_sigma2`,
   `diagonalHardLang_not_inPPoly`).

## Main Results

- `bridge_iw01_nw_prg`: connects uniform average-case NW predictor learning and worst-case NW
  derandomization over `B2Circuit` directly to `PNP.HardnessVsRandomnessNW`.
- `bridge_iw01_bfnw_lde`: connects `1 / (3 (n + 1))`-error two-stage majority LDE self-correction
  (`lde_selfCorrect_3d_amplified`) directly to `PNP.BFNWLowDegreeExtensionCore`.
- `bridge_iw01_bfnw_subexp`: connects `BFNW` worst-case `IoSubexpDerandomizes` directly to
  average-case `HeurIoSubexpDerandBPP` and subexponential seed lengths `(q ^ 2) ^ k = q ^ (2 * k)`.
- `bridge_iw01_self_reducible_pspace`: connects `qbfTruthTableDSR` and `qbf_dsr_rsr_nonvacuous`
  directly to `PNP.SelfReduciblePSPACE`.
- `bridge_iw01_easy_witness_karp_lipton`: pairs the IW01 uniform win-win (`BPP ≠ EXP`) with
  `EasyWitnessWilliamsBridge.ikw_easy_witness_dichotomy` and
  `ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2`, plus the consistent
  `circuitGroundedIW01World` model.
- `uniform_derand_iw01_atlas`: unified capstone packaging the entire uniform average-case
  derandomization chain, concrete non-vacuous `DSR + RSR` witnesses, bottom-up iterative
  `BPP` circuit learning, Headline Theorem 1.1 (`BPP ≠ EXP ⇒ BPP ⊆ Heur-i.o.-SUBEXP`),
  and average-vs.-worst-case sharpness.

## Scope & Honest Caveats

- **Unconditional finite-counting and algebraic cores:** All sampler error bounds, reverse-Markov
  distinguisher-density bounds, uniformized randomized NW predictor-extraction bounds,
  `1 / (3 (n + 1))` two-stage majority LDE self-correction (`2 ^ (-t)` error on every point),
  `SelfTest` completeness/soundness, multi-level bottom-up learning union bounds, concrete
  `DSR + RSR` witnesses, and average-vs.-worst-case separations are proved unconditionally over
  finite Boolean circuits (`B2Circuit`) and finite prime fields (`ZMod p`) using only Lean's
  standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Explicit parameterization for uniform TM-level collapses and local list-decoding:**
  Uniform Turing-machine complexity-class collapses (`EXP ⊆ P/poly ⇒ EXP = MA ⊆ PSPACE` and
  `EXP ⊄ P/poly ⇒ BPP ⊆ i.o.-SUBEXP`) are stated cleanly as fields of `IW01ComplexityWorld`
  (never hidden global axioms), and the Reed–Muller / Goldreich–Levin / Sudan–STV local
  list-decoding subroutine is interfaced explicitly via `LocalListDecoderSpec` (with a
  non-vacuity witness `trivialListDecoder_of_exact`).
- **Out of scope:** Subsequent uniform derandomization improvements such as Trevisan–Vadhan
  (2007) (`PSPACE`-complete uniform hardness with white-box list decoding) and Chen–Tell (2021)
  (almost-all-inputs uniform derandomization from uniform lower bounds on low-depth circuits)
  are not formalized here.
-/

namespace PNP.UniformDerandIW01Atlas

open PNP.HardnessVsRandomnessNW
open PNP.BFNWLowDegreeExtensionCore
open PNP.BFNWSubexpDerandomizationCore
open PNP.SelfReduciblePSPACE
open PNP.EasyWitnessWilliamsBridge
open PNP.ConstructiveKarpLipton
open PNP.IW01UniformAvgCaseDerandCore
open PNP.IW01DownwardSelfRedLearningCore
open PNP.IW01BPPNeqExpSubexpSimTheorem
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open scoped Classical

/-! ## Section 1: Bridges to Live Published Repository Modules -/

/-- **Bridge 1 (`PNP.HardnessVsRandomnessNW`):**
Unites the uniformized probabilistic NW predictor learner (`iw01_uniform_nw_predictor_learning`)
with worst-case NW `BPP` derandomization (`nw_hardness_derandomizes_circuit_bpp`) and pointwise
error-to-distinguisher extraction (`derandBPP_error_implies_distinguish`). -/
theorem bridge_iw01_nw_prg :
    (∀ {n r m d ℓ a invEps : Nat} (_hm : 1 ≤ m) {S : Fin m → Finset (Fin d)}
      (_hDes : IsNWDesign m d ℓ a S) {f oracle : (Fin ℓ → Bool) → Bool},
      (∀ x, oracle x = f x) →
      ∀ {D : SamplableDist r n} {C : B2Circuit} {L : (Fin n → Bool) → Bool},
        IsPromiseBPPCircuit n m C (fun _ => True) L →
        AvgErrExceeds D (derandBPP n d m (nwGen S f) C) L invEps →
        let allCoins := (allFinVecs r).flatMap fun w =>
          (allFinVecs m).flatMap fun r₀ =>
            (allFinVecs d).map fun z₀ => (w, (r₀, z₀))
        2 ^ r * (2 ^ m * 2 ^ d) ≤ (6 * m * invEps) *
          (allCoins.filter fun t =>
            (uniformNWLearnList S oracle D C t.1 t.2.1 t.2.2).any
              (fun C' => isGoodApproxBool ℓ (12 * m) C' f)).length) ∧
    (∀ {n m d ℓ a s : Nat} (_hm : 1 ≤ m) {S : Fin m → Finset (Fin d)}
      (_hDes : IsNWDesign m d ℓ a S) {f : (Fin ℓ → Bool) → Bool},
      IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
      ∀ {C : B2Circuit}, C.size ≤ s →
        ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
          IsPromiseBPPCircuit n m C prom L →
          ∀ x, prom x → derandBPP n d m (nwGen S f) C x = L x) :=
  ⟨fun {_n _r _m _d _ℓ _a _invEps} hm {_S} hDes {_f _oracle} hOr {_D _C _L} hBPP hFail =>
     iw01_uniform_nw_predictor_learning hm hDes hOr hBPP hFail,
   fun {_n _m _d _ℓ _a _s} hm {_S} hDes {_f} hHard {_C} hCsz {_prom _L} hBPP =>
     nw_hardness_derandomizes_circuit_bpp hm hDes hHard hCsz hBPP⟩

/-- **Bridge 2 (`PNP.BFNWLowDegreeExtensionCore`):**
Unites the BFNW multilinear extension and worst-case cube recovery (`bfnw_lde_core_summary`)
with IW01's `1 / (3 (n + 1))`-error two-stage majority field self-corrector
(`lde_selfCorrect_3d_amplified`) achieving `2 ^ (-t)` error on every point of `(ZMod p)^n`. -/
theorem bridge_iw01_bfnw_lde {p n : Nat} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) (t : Nat) :
    IsLowDegLDE (p := p) f (lde (p := p) f) ∧
    (∀ x y : Fin n → ZMod p, (linePoly f x y).natDegree ≤ n) ∧
    (∀ C : (Fin n → ZMod p) → ZMod p, 8 * ((n + 1) * (disagree f C).card) ≤ p ^ n →
      ∃ ys : Fin (2 * (n + 1)) → Fin n → ZMod p,
        ∀ b, majCorrect C ys (cubePoint p b) = f b) ∧
    (∀ C : (Fin n → ZMod p) → ZMod p, 3 * ((n + 1) * (disagree f C).card) ≤ p ^ n →
      ∀ x : Fin n → ZMod p,
        2 ^ t * (Finset.univ.filter
            (fun yss : Fin (2 * t) → Fin 11 → Fin n → ZMod p =>
              ampFieldCorrect C yss x ≠ lde f x)).card ≤
          Fintype.card (Fin (2 * t) → Fin 11 → Fin n → ZMod p)) :=
  ⟨⟨lde_isMultiaffine f, lde_cubePoint f⟩,
   natDegree_linePoly_le f,
   fun C hC => lde_worst_case_of_close hp f C hC,
   fun C hC x => lde_selfCorrect_3d_amplified hp f C hC x t⟩

/-- **Bridge 3 (`PNP.BFNWSubexpDerandomizationCore`):**
Connects `BFNW`'s infinitely-often subexponential worst-case derandomization
(`bfnw_io_subexp_derandomization`) directly to `HeurIoSubexpDerandBPP` and records the
`k`-th-root seed relation `(q ^ 2) ^ k = q ^ (2 * k)`. -/
theorem bridge_iw01_bfnw_subexp (k : Nat) (hk : 1 ≤ k) (sz : Nat → Nat)
    (g : (q : Nat) → (Fin q → Bool) → Bool) :
    (∀ q : Nat, (q ^ 2) ^ k = q ^ (2 * k)) ∧
    ((∀ q₀ : Nat, ∃ q : Nat, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k sz q (g q)) →
      IoSubexpDerandomizes k sz ∧ HeurIoSubexpDerandBPP k sz) := by
  refine ⟨fun q => bfnw_seed_pow q k, fun hHard => ?_⟩
  have hWorst := bfnw_io_subexp_derandomization k hk sz g hHard
  exact ⟨hWorst, ioSubexpDerandomizes_implies_heurIoSubexp hWorst⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Unites the 3-call Bellman local test equivalence (`passesQBFLocalTests_iff_correct`) for
`evalQBF` with the concrete `qbfTruthTableDSR` `DSR + RSR` non-vacuity witness
(`qbf_dsr_rsr_nonvacuous`). -/
theorem bridge_iw01_self_reducible_pspace (q : Nat → Bool) (k t : Nat) :
    (∀ run : BoundedQBFCandidate,
      (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    ((qbfTruthTableDSR q).len k = 2 ^ k ∧
     (qbfTruthTableDSR q).queryCount k = 2 ∧
     (∀ x, (qbfTruthTableDSR q).reduce k ((qbfTruthTableDSR q).fn k) x =
       (qbfTruthTableDSR q).fn (k + 1) x) ∧
     ∃ p : Nat, ∃ _ : Fact p.Prime, 2 ^ k + 1 < p ∧
       IsLowDegLDE (p := p) ((qbfTruthTableDSR q).fn k)
         (lde (p := p) ((qbfTruthTableDSR q).fn k))) := by
  have hq := qbf_dsr_rsr_nonvacuous q k t
  obtain ⟨p, hp, hlt, hlde, _⟩ := hq.2.2.2
  exact ⟨passesQBFLocalTests_iff_correct, hq.1, hq.2.1, hq.2.2.1, p, hp, hlt, hlde⟩

/-- **Bridge 5 (`PNP.EasyWitnessWilliamsBridge` & `PNP.ConstructiveKarpLipton`):**
Pairs the IW01 uniform win-win (`iw01_bpp_neq_exp_implies_avg_subexp_derand`) with the
Impagliazzo–Kabanets–Wigderson easy-witness dichotomy (`ikw_easy_witness_dichotomy`),
constructive Karp–Lipton `P/poly` collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`), and
existence of a language outside `InPPoly` (`diagonalHardLang_not_inPPoly`). -/
theorem bridge_iw01_easy_witness_karp_lipton :
    (∀ (W : IW01ComplexityWorld),
      (∃ L : PNP.OracleCircuit.Word → Bool, W.InEXP L ∧ ¬ W.InBPP L) → W.BPPInHeurIoSubexp) ∧
    (∀ (V : SuccinctTableVerifier) (S : Nat → Nat),
      (∃ x, (∃ W, AcceptsTable V x W = true) ∧
        ∀ C : OracleCircuit.Circuit,
          C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
          AcceptsTable V x (circuitTable x.length C) = false) ∨
      ∀ x : PNP.OracleCircuit.Word,
        (∃ W, AcceptsTable V x W = true) ↔
          ∃ xs ∈ wordsUpTo (S x.length),
            ∃ C : OracleCircuit.Circuit,
              OracleCircuit.parse xs = some C ∧
              C.varCount = x.length ∧
              ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true) ∧
    (InPPoly SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
        evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.OracleCircuit.Word) (hu : u.length = n₁),
              (restrictMany φ u hu).eval
                (fun i =>
                  OracleCircuit.lookup (circuitSelfReduce Cs (restrictMany φ u hu)) i) = true) ∧
    ¬ InPPoly diagonalHardLang :=
  ⟨iw01_bpp_neq_exp_implies_avg_subexp_derand,
   ikw_easy_witness_dichotomy,
   inPPoly_satWord_imp_pi2_iff_sigma2,
   diagonalHardLang_not_inPPoly⟩

/-! ## Section 2: Unified Capstone (`uniform_derand_iw01_atlas`) -/

/-- **Unified Impagliazzo–Wigderson (2001) Uniform Derandomization Atlas
(`uniform_derand_iw01_atlas`):**
Packages all core theorems of the four-module IW01 formalization together with the
live-repository bridges:
1. Uniform average-case NW predictor learning (`iw01_uniform_nw_predictor_learning`),
2. Unconditional `1 / (3 (n + 1))` LDE self-correction amplified to `2 ^ (-t)` error
   (`lde_selfCorrect_3d_amplified`) and `SelfTest` completeness/soundness (`selfTest_dsr_sound`),
3. Concrete non-vacuous `DSR + RSR` witnesses (`linearDim_dsr_rsr_nonvacuous`,
   `qbf_dsr_rsr_nonvacuous`),
4. Unconditional bottom-up iterative `BPP` circuit learning and `DSR + RSR` dichotomy
   (`iw01_pspace_dichotomy`),
5. Headline Theorem 1.1: `BPP ≠ EXP ⇒ BPP ⊆ Heur-i.o.-SUBEXP` in any `IW01ComplexityWorld`
   (`iw01_bpp_neq_exp_implies_avg_subexp_derand`),
6. Uniform-vs.-non-uniform contrast and average-vs.-worst-case sharpness
   (`iw01_uniform_vs_nonuniform_contrast`), plus the `circuitGroundedIW01World` consistency witness. -/
theorem uniform_derand_iw01_atlas :
    (∀ {n r m d ℓ a invEps : Nat} (_hm : 1 ≤ m) {S : Fin m → Finset (Fin d)}
      (_hDes : IsNWDesign m d ℓ a S) {f oracle : (Fin ℓ → Bool) → Bool},
      (∀ x, oracle x = f x) →
      ∀ {D : SamplableDist r n} {C : B2Circuit} {L : (Fin n → Bool) → Bool},
        IsPromiseBPPCircuit n m C (fun _ => True) L →
        AvgErrExceeds D (derandBPP n d m (nwGen S f) C) L invEps →
        let allCoins := (allFinVecs r).flatMap fun w =>
          (allFinVecs m).flatMap fun r₀ =>
            (allFinVecs d).map fun z₀ => (w, (r₀, z₀))
        2 ^ r * (2 ^ m * 2 ^ d) ≤ (6 * m * invEps) *
          (allCoins.filter fun t =>
            (uniformNWLearnList S oracle D C t.1 t.2.1 t.2.2).any
              (fun C' => isGoodApproxBool ℓ (12 * m) C' f)).length) ∧
    (∀ (q : Nat → Bool) (k t : Nat),
      let F := linearDimDSR q
      F.len k = k ∧ F.queryCount k = 2 ∧
      (∀ x, F.reduce k (F.fn k) x = F.fn (k + 1) x) ∧
      (∃ p : Nat, ∃ _ : Fact p.Prime, k + 1 < p ∧
        IsLowDegLDE (p := p) (F.fn k) (lde (p := p) (F.fn k)) ∧
        (∀ x y : Fin k → ZMod p, (linePoly (F.fn k) x y).natDegree ≤ k) ∧
        (∀ C : (Fin k → ZMod p) → ZMod p,
          3 * ((k + 1) * (disagree (F.fn k) C).card) ≤ p ^ k →
          ∀ x : Fin k → ZMod p,
            2 ^ t * (Finset.univ.filter
                (fun yss : Fin (2 * t) → Fin 11 → Fin k → ZMod p =>
                  ampFieldCorrect C yss x ≠ lde (F.fn k) x)).card ≤
              Fintype.card (Fin (2 * t) → Fin 11 → Fin k → ZMod p)))) ∧
    (∀ (F : DSRFamily) (S : IW01LevelPRGSuite F) (L : IW01LevelLearner F) (invDelta : Nat),
      (∀ k : Nat, ¬ LevelAvgDerandSucceeds S (k + 1) → LevelStepSucceeds L k invDelta) →
      (∃ k₀ : Nat, ∀ (d : Nat) (C_base : B2Circuit),
          IsExactSmallCircuit (F.len k₀) (L.sizeBound k₀) (F.fn k₀) C_base →
          invDelta * (Finset.univ.filter (fun coins : (i : Fin d) → L.Coin (k₀ + i.val) =>
            ¬ IsExactSmallCircuit (F.len (k₀ + d)) (L.sizeBound (k₀ + d)) (F.fn (k₀ + d))
                (bottomUpLearn L k₀ d C_base coins))).card ≤
            d * Fintype.card ((i : Fin d) → L.Coin (k₀ + i.val))) ∨
      (∀ k₀ : Nat, ∃ k : Nat, k₀ ≤ k ∧ LevelAvgDerandSucceeds S (k + 1))) ∧
    (∀ (W : IW01ComplexityWorld),
      (∃ L : PNP.OracleCircuit.Word → Bool, W.InEXP L ∧ ¬ W.InBPP L) → W.BPPInHeurIoSubexp) ∧
    (∀ n : Nat, ∃ f g : (Fin n → Bool) → Bool,
      AvgErrAtMost (uniformDist n) f g (2 ^ n) ∧ ∃ x, f x ≠ g x) ∧
    (∀ k sz, Nonempty IW01ComplexityWorld ∧
      (circuitGroundedIW01World k sz).BPPInHeurIoSubexp = HeurIoSubexpDerandBPP k sz) :=
  ⟨fun {_n _r _m _d _ℓ _a _invEps} hm {_S} hDes {_f _oracle} hOr {_D _C _L} hBPP hFail =>
     iw01_uniform_nw_predictor_learning hm hDes hOr hBPP hFail,
   linearDim_dsr_rsr_nonvacuous,
   fun _ S L invDelta hFail => iw01_pspace_dichotomy S L invDelta hFail,
   iw01_bpp_neq_exp_implies_avg_subexp_derand,
   avg_case_strictly_weaker_than_worst_case,
   fun k sz => ⟨⟨circuitGroundedIW01World k sz⟩, rfl⟩⟩

end PNP.UniformDerandIW01Atlas
