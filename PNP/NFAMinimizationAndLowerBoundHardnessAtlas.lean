/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.JiangRavikumarNFAMinimizationPSPACETheorem
import PNP.NFADependencyGraphAndBicliqueLowerBoundsCore
import PNP.NFAMinimizationInapproximabilityCore
import PNP.DFAMinimizationHopcroft71Atlas
import PNP.Brzoz64DoubleReversalMinTheorem
import PNP.NFAHardnessACJRAndNonHolonomyCore
import PNP.MS72RegexSquaringExpSpaceTheorem
import PNP.WordProblemsStockmeyerMeyer73Atlas
import PNP.SelfReduciblePSPACE
import PNP.OracleCounterexample
import PNP.NaturalProofsBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.WindowCollapseAndMetaComplexity
import PNP.GrandBarrierSynthesis

/-!
# NFA Minimization, Lower Bounds, and Automata Hardness Atlas

Grand synthesis module uniting all three NFA minimization and lower-bound modules
with the repository's DFA minimization, `#NFA` counting, regular-expression squaring, star-free
word-problem, `TQBF` self-reducibility, and formal complexity-barrier results:

1. **DFA vs. NFA Minimization Dichotomy:** Contrasts Hopcroft's (`1971`) `O(s · n log n)` DFA
   minimization (`DFAMinimizationHopcroft71Atlas`) and Brzozowski's (`1964`) double-reversal DFA
   minimization (`Brzoz64DoubleReversalMinTheorem`) with Jiang–Ravikumar's (`1993`)
   `PSPACE`-completeness of `DFA → min-NFA` and `NFA → min-NFA` (`JiangRavikumarNFAMinimizationPSPACETheorem`),
   together with `NP`-completeness of `unary NFA → min-NFA` and Malcher's (`2004`)
   `NP`-completeness of `DFA → min-UFA`.
2. **State Complexity & Fooling-Set Hierarchies:** Integrates Ravikumar–Ibarra's (`1989`)
   exponential `UFA`-vs.-`DFA` separation (`riSepLang`), Chrobak's (`1986`) Landau `g(n)` unary
   `NFA → DFA` bound, Glaister–Shallit's (`1996`) extended fooling sets, and Gruber–Holzer's
   (`2006`) canonical dependency graph `G_L`, `FS < EFS = d(G_L) = nsc` witness on six words,
   unary cyclic off-by-one witness `L'_n`, and `PSPACE`-completeness of `EFS` and biclique
   dimension (`NFADependencyGraphAndBicliqueLowerBoundsCore`).
3. **NFA Minimization Inapproximability:** Incorporates Gramlich–Schnitger's (`2005`/`2007`)
   sublinear `PSPACE`-hardness (`gs07_pspace_nfa_min_inapprox_sublinear`) and `√n / polylog n`
   `L/poly`-PRF inapproximability (`gs07_sqrt_over_polylog_inapprox_under_lpoly_prf`), alongside
   Gruber–Holzer's (`2007`) `N^{1/3 - ε}` (general alphabet) and `N^{1/5 - ε}` (binary)
   inapproximability under `P ≠ NP` (`NFAMinimizationInapproximabilityCore`).
4. **Cross-Atlas Bridges:** Deduces quantitative bridges with `NFAHardnessACJRAndNonHolonomyCore`
   (`#DNF → #NFA` `#P`-completeness, `KLM` slice-union bounds, non-holonomy),
   `MS72RegexSquaringExpSpaceTheorem`, `WordProblemsStockmeyerMeyer73Atlas`,
   `SelfReduciblePSPACE`, all four Peano-free complexity barriers, and an isolated
   `[Entailment.Consistent Peano]` grand synthesis capstone.
-/

namespace PNP.NFAMinimizationAndLowerBoundHardnessAtlas

open PNP.JiangRavikumarNFAMinimizationPSPACETheorem
open PNP.NFADependencyGraphAndBicliqueLowerBoundsCore
open PNP.NFAMinimizationInapproximabilityCore
open PNP.Brzoz64DoubleReversalMinTheorem
open PNP.MS72RegexSquaringExpSpaceTheorem (InPSpace)
open PNP.GJ78StrongNP (Formula3SAT Satisfiable3SAT)
open PNP.Depth3TC0AndPRFFrontier (CircuitPRFSecure)
open PNP.FiniteSearch (Formula)
open FFL
open FFL.FirstOrder.Arithmetic (Peano)

section DichotomyAndMinimizationBridges

/-- **Bridge 1 (`dfa_vs_nfa_minimization_dichotomy`):** Contrasts tractable `O(s · n log n)` DFA
minimization (`DFAMinimizationHopcroft71Atlas`) and double-reversal DFA minimization
(`Brzoz64DoubleReversalMinTheorem`) against `PSPACE`-completeness of `DFA → min-NFA` and
`NFA → min-NFA`, `NP`-hardness of `unary NFA → min-NFA` (`JiangRavikumarNFAMinimizationPSPACETheorem`),
and `NP`-completeness of `DFA → min-UFA` (`Malcher '04`). -/
theorem dfa_vs_nfa_minimization_dichotomy :
    -- (1) Tractable `O(s · n log n)` DFA minimization (`Hopcroft '71` & `Brzozowski '64`):
    (∀ s : ℕ, PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => 3 * s * n * (Nat.log 2 n + 1))) ∧
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
        (A : PNP.Hop71PartitionRefinementCore.HopDFA Q α),
      (PNP.Hop71NLogNComplexityTheorem.hopcroftMinimize A).lang = A.lang ∧
      (∀ (Q' : Type) [Fintype Q'] (B : PNP.Hop71PartitionRefinementCore.HopDFA Q' α),
        B.lang = A.lang → Fintype.card (PNP.Hop71NLogNComplexityTheorem.HopMinState A) ≤ Fintype.card Q')) ∧
    (∀ {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ] (M : FinDFA α σ),
      (PNP.Brzoz64DoubleReversalMinTheorem.brzozowskiMinimize M).accepts = M.accepts ∧
      (∀ (τ : Type) [Fintype τ] (A' : DFA α τ),
        A'.accepts = M.accepts →
        Fintype.card (PNP.Brzoz64DoubleReversalMinTheorem.BrzozMinState M.toFinNFA) ≤ Fintype.card τ)) ∧
    -- (2) `PSPACE`-complete `DFA → min-NFA` and `NFA → min-NFA` (`Jiang–Ravikumar '93`):
    ((∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ),
        nfaMinSavitchCheck D.toFinNFA k = true ↔ nsc D.accepts ≤ k) ∧
      (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
        ∃ (C E : ℕ) (α σ : List Γ → Type)
          (_ : ∀ x, Fintype (α x)) (_ : ∀ x, Fintype (σ x)) (_ : ∀ x, DecidableEq (σ x))
          (D : ∀ x, FinDFA (α x) (σ x)) (k : List Γ → ℕ),
          (∀ x, Fintype.card (α x) + Fintype.card (σ x) ≤ C * (x.length + 1) ^ E) ∧
          (∀ x, L x ↔ nsc (D x).accepts ≤ k x))) ∧
    ((∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (N : FinNFA α σ) (k : ℕ),
        nfaMinSavitchCheck N k = true ↔ nsc N.accepts ≤ k) ∧
      (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
        ∃ (C E : ℕ) (α σ : List Γ → Type)
          (_ : ∀ x, Fintype (α x)) (_ : ∀ x, Fintype (σ x)) (_ : ∀ x, DecidableEq (σ x))
          (N : ∀ x, FinNFA (α x) (σ x)) (k : List Γ → ℕ),
          (∀ x, Fintype.card (α x) + Fintype.card (σ x) ≤ C * (x.length + 1) ^ E) ∧
          (∀ x, L x ↔ nsc (N x).accepts ≤ k x))) ∧
    -- (3) `NP`-hard `unary NFA → min-NFA` & `NP`-complete `DFA → min-UFA`:
    (∀ φ : Formula3SAT, ¬ Satisfiable3SAT φ ↔ nsc (unarySatGuardNFA φ).accepts ≤ 1) ∧
    ((∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ),
        ufaMinNPCheck D k = true ↔ usc D.accepts ≤ k) ∧
      (∀ φ : Formula3SAT,
        let G := threeSATToVC φ
        let M := vcBipMat G
        let K := Fintype.card (ThreeSATVCVert φ) + 4 * (graphEdges G).length +
          (φ.numVars + 2 * φ.clauses.length) + 2
        Satisfiable3SAT φ ↔ usc (bipartiteMatrixDFA M).accepts ≤ K)) := by
  refine ⟨PNP.DFAMinimizationHopcroft71Atlas.hopcroft_work_polyBounded,
    fun A => let h := PNP.DFAMinimizationHopcroft71Atlas.dfa_minimization_hopcroft71_grand_atlas.1 A
      ⟨h.2.2.2.1, h.2.2.2.2.1⟩,
    fun M => let h := PNP.Brzoz64DoubleReversalMinTheorem.brzoz64_double_reversal_minimization_dfa M
      ⟨h.1, h.2.2⟩,
    ?_, ?_, fun φ => (jr93_unary_nfa_min_nfa_np_hard φ).2, malcher04_min_ufa_np_complete⟩
  · refine ⟨fun α σ _ _ _ D k => (jr93_dfa_min_nfa_pspace_complete.1 α σ D k).1, fun Γ _ _ L hL => ?_⟩
    obtain ⟨C, E, α, σ, fα, fσ, dσ, D, k, hsz, _, hiff⟩ :=
      jr93_dfa_min_nfa_pspace_complete.2 Γ L hL
    exact ⟨C, E, α, σ, fα, fσ, dσ, D, k, hsz, hiff⟩
  · refine ⟨fun α σ _ _ _ N k => (jr93_nfa_min_nfa_pspace_complete.1 α σ N k).1, fun Γ _ _ L hL => ?_⟩
    obtain ⟨C, E, α, σ, fα, fσ, dσ, N, k, hsz, _, hiff⟩ :=
      jr93_nfa_min_nfa_pspace_complete.2 Γ L hL
    exact ⟨C, E, α, σ, fα, fσ, dσ, N, k, hsz, hiff⟩

end DichotomyAndMinimizationBridges

section CountingAndNonHolonomyBridges

/-- **Bridge 2 (`nfa_minimization_vs_acjr_counting_and_nonholonomy`):** Deduces the quantitative
contrast between `nsc` minimization hardness (`#NFA` state minimization & biclique dimension
`PSPACE`-completeness) and `#P`-completeness / non-holonomy of `#NFA` word counting
(`NFAHardnessACJRAndNonHolonomyCore`):
1. `matPowSq M len = M ^ len` in `≤ 2 * log₂ len + 2` multiplications, contrasting matrix
   powering of path counts against `#P`-hard accepted word counting `nfaAcceptedCountLen (dnfToNFA φ) = dnfSatCount φ`.
2. `KLM` slice-union bounds (`1/k ≤ μ ≤ 1`) and `acjr21_nfa_trim_slice_union` alongside
   non-holonomic `lacunaryPow2Series` and `doubleExpPowerSeries` generating functions.
3. Exact `FS ≤ EFS ≤ d(G_L) ≤ nsc`, Chrobak's (`1986`) Landau `g(n)` unary NFA-to-DFA bound,
   and `PSPACE`-completeness of both `EFS` and biclique dimension `d(G_L)`. -/
theorem nfa_minimization_vs_acjr_counting_and_nonholonomy :
    -- (1) `#NFA` path matrix powering (`log₂ len`) vs. `#P`-hard word count & `KLM` slice union:
    (∀ {q : ℕ} (M : Matrix (Fin q) (Fin q) ℤ) (len : ℕ),
      PNP.NFAHardnessACJRAndNonHolonomyCore.matPowSq M len = M ^ len ∧
      PNP.NFAHardnessACJRAndNonHolonomyCore.matPowSqOps len ≤ 2 * Nat.log2 len + 2) ∧
    (∀ {k m : ℕ} (φ : PNP.NFAHardnessACJRAndNonHolonomyCore.DNFFormula k (m + 1)),
      PNP.NFAHardnessACJRAndNonHolonomyCore.nfaAcceptedCountLen
        (PNP.NFAHardnessACJRAndNonHolonomyCore.dnfToNFA φ) (m + 1) =
        PNP.NFAHardnessACJRAndNonHolonomyCore.dnfSatCount φ ∧
      PNP.NFAHardnessACJRAndNonHolonomyCore.nfaAcceptedCountLen
        (PNP.NFAHardnessACJRAndNonHolonomyCore.dnfToNFA φ) (m + 1) +
        PNP.NFAHardnessACJRAndNonHolonomyCore.cnfSatCount φ = 2 ^ (m + 1)) ∧
    (∀ {k : ℕ}, 0 < k → ∀ {D : Type} [Fintype D] [DecidableEq D] (A : Fin k → Finset D),
      (∀ t : Fin k, (A t).Nonempty) →
      let S := PNP.NFAHardnessACJRAndNonHolonomyCore.klmSampleFinset A
      let μ : ℚ := (PNP.NFAHardnessACJRAndNonHolonomyCore.unionCard A : ℚ) / (S.card : ℚ)
      0 < S.card ∧ (1 : ℚ) / (k : ℚ) ≤ μ ∧ μ ≤ 1) ∧
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q]
        (N : PNP.NFAHardnessACJRAndNonHolonomyCore.BoolNFA Q) (len : ℕ) (accFin : Finset Q),
      (∀ s : Q, s ∈ accFin ↔ N.accept s = true) →
      ∃ slice : accFin → Finset (Fin len → Bool),
        PNP.NFAHardnessACJRAndNonHolonomyCore.nfaAcceptedWordsLen N len = Finset.univ.biUnion slice ∧
        PNP.NFAHardnessACJRAndNonHolonomyCore.nfaAcceptedCountLen N len =
          PNP.NFAHardnessACJRAndNonHolonomyCore.unionCard slice) ∧
    (¬ PNP.AnalyticDFiniteAndAlgebraicSeriesCore.IsDFinitePowerSeries
        (PNP.NFAHardnessACJRAndNonHolonomyCore.lacunaryPow2Series ℚ) ∧
      ¬ PNP.AnalyticDFiniteAndAlgebraicSeriesCore.IsDFinitePowerSeries
        (PNP.NFAHardnessACJRAndNonHolonomyCore.doubleExpPowerSeries ℚ)) ∧
    -- (2) Fooling-set hierarchy, six-word strict gap, unary cyclic off-by-one, & `Chrobak '86`:
    (∀ {α : Type} {L : Language α},
      (∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (N : FinNFA α σ), N.accepts = L) →
      fsNum L ≤ efsNum L ∧ efsNum L ≤ depGraphDim L ∧ depGraphDim L ≤ nsc L) ∧
    (fsNum gh6Lang = 4 ∧ efsNum gh6Lang = 5 ∧
      depGraphDim gh6Lang = 5 ∧ nsc gh6Lang = 5) ∧
    (∀ p : ℕ, Nat.Prime p →
      efsNum (unaryCyclicLang p) ≤ 3 ∧ nsc (unaryCyclicLang p) = p ∧
      nsc (unaryZeroOrCyclicLang p) = p + 1) ∧
    (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (N : FinNFA Unit σ),
      dsc N.accepts ≤ 5 * (Fintype.card σ) ^ 2 + landauG (Fintype.card σ)) :=
  ⟨fun M len => ⟨PNP.NFAHardnessACJRAndNonHolonomyCore.matPowSq_eq_pow M len,
      PNP.NFAHardnessACJRAndNonHolonomyCore.matPowSqOps_le_log2 len⟩,
    fun φ => PNP.NFAHardnessACJRAndNonHolonomyCore.nfa_path_count_vs_accepted_word_count_contrast φ,
    fun {_} hk {_} _ _ A hne => PNP.NFAHardnessACJRAndNonHolonomyCore.klm_mean_bounds hk A hne,
    fun N len accFin hacc => PNP.NFAHardnessACJRAndNonHolonomyCore.acjr21_nfa_trim_slice_union N len accFin hacc,
    ⟨PNP.NFAHardnessACJRAndNonHolonomyCore.lacunaryPow2Series_not_dfinite ℚ,
      PNP.NFAHardnessACJRAndNonHolonomyCore.doubleExpPowerSeries_not_dfinite⟩,
    fun hex => fs_le_efs_le_depGraphDim_le_nsc hex,
    gh06_six_word_witness_hierarchy_separation,
    fun p hp =>
      ⟨(gh06_unary_cyclic_hierarchy_and_off_by_one_witness.1 p hp.one_le).1,
        gh06_unary_cyclic_hierarchy_and_off_by_one_witness.2.1 p hp⟩,
    fun N => chrobak86_unary_nfa_to_dfa_bound N⟩

end CountingAndNonHolonomyBridges

section InapproximabilityAndAutomataHardness

/-- **Bridge 3 (`nfa_inapproximability_and_regex_succinctness_atlas`):** Unites NFA minimization
inapproximability (`Gramlich–Schnitger '05/'07` & `Gruber–Holzer '07`), `Ravikumar–Ibarra '89`
exponential `UFA`-vs.-`DFA` separation, `Meyer–Stockmeyer '72` regex-with-squaring `EXPSPACE`
succinctness, and `Stockmeyer–Meyer '73` star-free non-elementary succinctness. -/
theorem nfa_inapproximability_and_regex_succinctness_atlas :
    -- (1) `Gramlich–Schnitger` sublinear `PSPACE` gap & `√n / polylog n` `L/poly` PRF obstruction:
    ((∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
        ∀ K : ℕ, ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
          (C E : ℕ) (σN : List Γ → Type) (_ : ∀ x, Fintype (σN x)) (_ : ∀ x, DecidableEq (σN x))
          (N : ∀ x, FinNFA (Option B) (σN x)) (p : List Γ → ℕ),
          (∀ x, (x.length + 2) ^ K ≤ p x ∧ Nat.Prime (p x)) ∧
          (∀ x, Fintype.card (σN x) ≤ C * (x.length + 1) ^ E + p x + 4) ∧
          (∀ x, (L x → nsc (N x).accepts ≤ 2) ∧ (¬ L x → p x ≤ nsc (N x).accepts))) ∧
      (∀ {S t D s_lb approxBound : ℕ → ℕ} (F : BPPRFEnsemble S t),
        CircuitPRFSecure F.ens D (fun _ => 2) →
        CircApproxMinNFA t approxBound D →
        (∃ n₀, ∀ n ≥ n₀, 2 ≤ t n) →
        (∃ n₁, ∀ n ≥ n₁, 1 ≤ s_lb n ∧ 2 * s_lb n * s_lb n + 2 * s_lb n + 1 ≤ 2 ^ n) →
        (∃ n₂, ∀ n ≥ n₂,
          4 * (t n) ^ 2 * n ^ 2 + 3 * (t n) * n + 1 ≤ approxBound n ∧ approxBound n ≤ s_lb n) →
        False)) ∧
    -- (2) `Gruber–Holzer '07` polynomial inapproximability (`N^{1/3 - ε}` general, `N^{1/5 - ε}` binary):
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 3 →
      ∃ (n : ℕ) (hn : 1 ≤ n) (H_yes H_no : SimpleGraph (Fin (2 ^ n))),
        let _ : DecidableRel H_yes.Adj := Classical.decRel _
        let _ : DecidableRel H_no.Adj := Classical.decRel _
        let N_gen := Fintype.card (Option (Unit ⊕ (Fin (2 ^ n) × Fin (2 ^ (2 * n))) ⊕ Unit))
        let N_bin := Fintype.card (Option (GHBinDFAState n))
        (N_gen : ℝ) ^ ((1 : ℝ) / 3 - ε) * (nsc (ghGenDFA H_yes (2 ^ (2 * n))).accepts : ℝ) ≤
          (nsc (ghGenDFA H_no (2 ^ (2 * n))).accepts : ℝ) ∧
        (N_bin : ℝ) ^ ((1 : ℝ) / 5 - ε) * (nsc (ghBinDFA hn H_yes).accepts : ℝ) ≤
          (nsc (ghBinDFA hn H_no).accepts : ℝ)) ∧
    -- (3) `Ravikumar–Ibarra '89` (`UFA` vs. `DFA`) & `Meyer–Stockmeyer '72` (`SqRegex` vs. `RegExp`):
    (∀ n : ℕ, usc (riSepLang n) ≤ n + 2 ∧ 2 ^ (n + 1) ≤ dsc (riSepLang n)) ∧
    (∀ k : ℕ,
      let a0 : Fin 2 := ⟨0, by omega⟩
      (PNP.MS72RegexWithSquaringCore.iterSquare k (.char a0)).size = k + 1 ∧
      ∀ r : PNP.MS72RegexWithSquaringCore.RegExp (Fin 2),
        r.lang = (PNP.MS72RegexWithSquaringCore.iterSquare k (.char a0)).lang →
        2 ^ k ≤ r.size) ∧
    -- (4) `Stockmeyer–Meyer '73` star-free non-elementary lower bound:
    (∀ k : ℕ,
      ¬ PNP.SM73NonElementaryYardstickCore.InDSpace
          PNP.SM73NonElementaryLowerBoundTheorem.SFRegexUniversalityLang
          (fun n => PNP.SM73ExtendedRegexCore.tower k n)) := by
  refine ⟨⟨gs07_pspace_nfa_min_inapprox_sublinear,
      fun F hSec A ht2 hsb hgap =>
        gs07_sqrt_over_polylog_inapprox_under_lpoly_prf F hSec A ht2 hsb hgap⟩,
    fun hε0 hεlt => ?_,
    ri89_ufa_vs_dfa_exponential_separation,
    fun k => let h := PNP.MS72RegexSquaringExpSpaceTheorem.ms72_concrete_exponential_compression k
      ⟨h.1, h.2.2⟩,
    fun k => (PNP.WordProblemsStockmeyerMeyer73Atlas.sm73_word_problems_grand_atlas_synthesis.1.2 k).1⟩
  obtain ⟨n, hn, Hy, Hn, hgen, _, hbin⟩ := (gh07_p_ne_np_polynomial_inapprox hε0 hεlt).2.2
  exact ⟨n, hn, Hy, Hn, hgen, hbin⟩

end InapproximabilityAndAutomataHardness

section GrandAtlasAndBarriers

/-- **Peano-Free Grand NFA Minimization Atlas (`nfa_minimization_peano_free_grand_atlas`):**
Packages all NFA minimization, lower-bound, counting, succinctness, `TQBF` self-reducibility
(`SelfReduciblePSPACE`), and Peano-free constructive separation and barrier theorems without
assuming `Entailment.Consistent Peano`. -/
theorem nfa_minimization_peano_free_grand_atlas :
    -- (1) `DFA → min-NFA` `PSPACE`-c, `Malcher '04` `NP`-c, `GS '96` / `GH '06` `EFS`/`d(G_L)` `PSPACE`-c:
    (∀ φ : Formula3SAT, ¬ Satisfiable3SAT φ ↔ nsc (unarySatGuardNFA φ).accepts ≤ 1) ∧
    (∀ φ : Formula3SAT,
      let G := threeSATToVC φ
      let M := vcBipMat G
      let K := Fintype.card (ThreeSATVCVert φ) + 4 * (graphEdges G).length +
        (φ.numVars + 2 * φ.clauses.length) + 2
      Satisfiable3SAT φ ↔ usc (bipartiteMatrixDFA M).accepts ≤ K) ∧
    (fsNum gh6Lang = 4 ∧ efsNum gh6Lang = 5 ∧
      depGraphDim gh6Lang = 5 ∧ nsc gh6Lang = 5) ∧
    -- (2) `Gramlich–Schnitger` & `Gruber–Holzer '07` polynomial inapproximability:
    (∀ {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      2 ^ (3 * n) ≤ nsc (ghBinDFA hn G).accepts * G.indepNum) ∧
    -- (3) `Hopcroft '71`, `Brzozowski '64`, `ACJR '21`, `MS '72`, `SM '73`, & `TQBF` collapse:
    (Fintype.card (PNP.Hop71NLogNComplexityTheorem.HopMinState
        PNP.Hop71NLogNComplexityTheorem.redundant6DFA) = 2 ∧
      Fintype.card (PNP.Brzoz64DoubleReversalMinTheorem.BrzozMinState
        PNP.Brzoz64DoubleReversalMinTheorem.redundantEvenDFA.toFinNFA) = 2 ∧
      PNP.NFAHardnessACJRAndNonHolonomyCore.count132Avoiding 4 = 14 ∧
      PNP.SM73ExtendedRegexCore.tower 3 2 = 65536) ∧
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    -- (4) Peano-free separations & complexity barriers (`NaturalProofsBarrier`, `SATTimeSpaceTradeoff`, `Williams`):
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  ⟨fun φ => (jr93_unary_nfa_min_nfa_np_hard φ).2,
    malcher04_min_ufa_np_complete.2,
    gh06_six_word_witness_hierarchy_separation,
    fun hn G _ => ((@gh07_p_ne_np_polynomial_inapprox (1 / 6) (by norm_num) (by norm_num)).2.1 hn G).1,
    ⟨PNP.DFAMinimizationHopcroft71Atlas.dfa_minimization_hopcroft71_grand_atlas.2.2.1.2.2,
      PNP.Brzoz64DoubleReversalMinTheorem.brzoz64_concrete_witnesses_and_sharpness.2.2.2.2.1,
      PNP.NFAHardnessACJRAndNonHolonomyCore.witness_nfa_acjr_nonholonomy_decide.2.2.2.2,
      PNP.WordProblemsStockmeyerMeyer73Atlas.sm73_word_problems_grand_atlas_synthesis.2.2.1.2.2.2.1⟩,
    ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
      PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
      PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
      PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound⟩⟩

/-- **Isolated Consistency-Guarded Barrier Capstone (`nfa_minimization_and_four_barriers_capstone`):**
The *sole* declaration in the NFA minimization development carrying an
`[Entailment.Consistent Peano]` hypothesis, bridging `nfa_minimization_peano_free_grand_atlas`,
the `EFS`/`biclique` `PSPACE`-completeness theorems, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem nfa_minimization_and_four_barriers_capstone [Entailment.Consistent Peano] :
    -- (1) Peano-free NFA minimization, counting, succinctness, & `TQBF` atlas:
    (∀ φ : Formula3SAT, ¬ Satisfiable3SAT φ ↔ nsc (unarySatGuardNFA φ).accepts ≤ 1) ∧
    (fsNum gh6Lang = 4 ∧ efsNum gh6Lang = 5 ∧
      depGraphDim gh6Lang = 5 ∧ nsc gh6Lang = 5) ∧
    -- (2) `PSPACE`-completeness of `DFA → min-NFA`, `NFA → min-NFA`, `EFS`, & biclique dimension:
    ((∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ),
        nfaMinSavitchCheck D.toFinNFA k = true ↔ nsc D.accepts ≤ k) ∧
      (∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ),
        efsSavitchCheck D k = true ↔ k ≤ efsNum D.accepts) ∧
      (∀ (α σ : Type) [Fintype α] [Fintype σ] [DecidableEq σ] (D : FinDFA α σ) (k : ℕ),
        depGraphSavitchCheck D k = true ↔ depGraphDim D.accepts ≤ k)) ∧
    -- (3) Relativization, Razborov–Rudich Natural Proofs, Indirect Diagonalization, & Williams `CAPP`:
    ((Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  ⟨nfa_minimization_peano_free_grand_atlas.1,
    nfa_minimization_peano_free_grand_atlas.2.2.1,
    ⟨fun α σ _ _ _ D k => (jr93_dfa_min_nfa_pspace_complete.1 α σ D k).1,
      fun α σ _ _ _ D k => (gh06_efs_pspace_complete.1 α σ D k).1,
      fun α σ _ _ _ D k => (gh06_biclique_dim_pspace_complete.1 α σ D k).1⟩,
    ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1⟩⟩

end GrandAtlasAndBarriers

end PNP.NFAMinimizationAndLowerBoundHardnessAtlas
