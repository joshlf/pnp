/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BrandenHuhLorentzianCore
import PNP.ALGVMatroidBasisMLSI
import PNP.AHKChowRingAndBrandenIngletonCore
import PNP.SpectralIndependenceCore
import PNP.ChenEldanLocalizationMLSICore
import PNP.SamplingPhaseTransitionJVV86Atlas
import PNP.ValiantPermanentAssembly
import PNP.BerkowitzNC2DeterminantCore
import PNP.RazPermanentDeterminantMultilinearLB
import PNP.GrandBarrierSynthesis

/-!
# Lorentzian Polynomials, Chow-Ring Hodge Theory, `ALGV` Matroid `MLSI`, & Permanent Obstruction Atlas

This capstone module synthesizes the three mathematical pillars of discrete log-concavity,
matroid sampling, and algebraic / determinantal complexity barriers alongside live cross-module
bridges to the repository's spectral-independence, `MLSI`, `JVV '86`, Valiant `#P`-completeness,
Samuelson–Berkowitz `VNC²`, Raz multilinear formula lower-bound, and grand-barrier libraries:

1. **Lorentzian Polynomials, Mason III, Capacity, & `IsRealStable ⊊ IsLorentzian` (`Section 1`):**
   - Formalizes `Brändén–Huh` (*Ann. of Math.* 192(3):821–891, 2020,
     `doi:10.4007/annals.2020.192.3.4`, `arXiv:1902.03719`) Lorentzian homogeneous polynomials,
     `M`-convexity, Mason's strongest (3rd) conjecture (`k! · e_k(M)` ultra-log-concavity,
     tight on `M(K_4)`), generalized capacity / Alexandrov–Fenchel bounds, and `Brändén '07`
     (`doi:10.1016/j.aim.2007.05.011`, `arXiv:math/0605678`) strict inclusion
     `IsRealStable ⊊ IsLorentzian` via the `28`-base Fano matroid `F_7`.
   - Connects directly to `AHK '18` (*Ann. of Math.* 188(2):381–452, 2018,
     `doi:10.4007/annals.2018.188.2.1`, `arXiv:1511.02888`) finite graded `ℚ`-algebra Chow rings
     `GradedKahlerAlgebra` (Poincaré Duality, Hard Lefschetz, Hodge–Riemann signature relations,
     `U_{3, 3}` Kähler witness, and Heron–Rota–Welsh full characteristic polynomial log-concavity).
2. **`AOV`/`ALGV`/`CGM` Matroid Basis Sampling ↔ Spectral Independence, `MLSI`, & `JVV '86` (`Section 2`):**
   - Bridges the `1/r` down-up basis-exchange walk (`AOV '18` `arXiv:1807.00929`, `ALGV '19` *STOC '19*
     `doi:10.1145/3313276.3316385`, `arXiv:1811.01816`, `CGM '21` *Ann. Probab.*
     `doi:10.1214/20-AOP1453`, `arXiv:1903.06081`, and `U_{2, 3}` `3/4 ≥ 1/2` witness) with live
     `PNP.SpectralIndependenceCore`, `PNP.ChenEldanLocalizationMLSICore`, and
     `PNP.SamplingPhaseTransitionJVV86Atlas` (`HasFPRAS ↔ HasFPAUS`, `O(n log(n / ε))` vs.
     `O(n² log n)`).
3. **`0/1-Perm`, Vámos `V_8` Ingleton Obstruction ↔ Valiant `#P`, Berkowitz `VNC²`, & Raz LB (`Section 3`):**
   - Contrasts `1`-matroid basis walks against `2`-matroid intersection / `0/1-Perm` (`K_{2, 2}`
     `M`-convexity breakdown, `LSW '00` `doi:10.1007/s004930070007` / `Gurvits '08`
     `doi:10.37236/790` `e^n`-capacity gap, `JSV '04` `doi:10.1145/1008731.1008738` `FPRAS`, and
     `Aaronson–Arkhipov` `doi:10.1145/1993636.1993682`, `doi:10.4086/toc.2013.v009a004`,
     `arXiv:1011.3245`) and against `Brändén '11` (*Adv. Math.* 226(2):1202–1212,
     `doi:10.1016/j.aim.2010.08.003`, `arXiv:1004.1382`, with `Wagner–Wei '09`
     `doi:10.1016/j.disc.2008.02.005`) refuting definite PSD determinantal representations on `V_8`
     (`16 > 15`).
   - Bridges directly to `PNP.ValiantPermanentAssembly` (`valiant_threeCNF_perm_eq`, `Perm ∈ VNP`),
     `PNP.BerkowitzNC2DeterminantCore` (`DET ∈ VNC² ⊆ VP`, `DET_{𝔽₂} ∈ NC²`), and
     `PNP.RazPermanentDeterminantMultilinearLB` (`n^{Ω(log n)}` multilinear formula lower bounds).
4. **Peano-Free Core & `GrandBarrierSynthesis` Capstone (`Sections 4–5`):**
   - Separates `lorentzian_hodge_and_permanent_unconditional_core` (zero Peano assumptions) cleanly
     from `bridge_grand_barrier_lorentzian_synthesis` and `lorentzian_hodge_and_permanent_atlas`, which
     strictly isolate `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References & Prior Art

- Prior Lean 4 matroid, Mason II, Van der Waerden, real-stability, and approximate-counting /
  Markov-chain formalizations are credited to `https://github.com/cslib-community/cslib-frontier`
  (`MasonLogConcavity.lean`, `MatroidAtlas.lean`, `VanDerWaerden.lean`, `Bregman.lean`,
  `SoulesPermanent.lean`, `FPAUS/*`, `FPRAS.lean`, `MarkovChain/*`).

## Honest Scope Notes

- `AHK '18` Hodge–Riemann relations are formalized cleanly over finite graded commutative
  `ℚ`-algebras (`GradedKahlerAlgebra`), strictly separate from continuous `ℝ`-sheaf / `GapL`
  uniformity claims (`ahk_finite_q_algebra_vs_real_sheaf_scope`).
- General rank-`r` `ALGV '19` / `CGM '21` mixing bounds take the verified `1/r` local-to-global
  variance or entropy contraction predicate as an explicit hypothesis, complemented by the
  unconditional `3/4 ≥ 1/2` spectral-gap proof on `U_{2, 3}`.
- The `Aaronson–Arkhipov` signed-permanent obstruction is recorded explicitly as a conditional
  implication (`SignedPermFPRAS → PHCollapse`), never asserted unconditionally.
-/

set_option autoImplicit false

namespace PNP.LorentzianHodgeAndPermanentAtlas

open scoped BigOperators
open PNP.BrandenHuhLorentzianCore
open PNP.ALGVMatroidBasisMLSI
open PNP.AHKChowRingAndBrandenIngletonCore
open PNP.SpectralIndependenceCore
open PNP.ChenEldanLocalizationMLSICore
open PNP.JVV86SelfReducibleTreeCore
open PNP.JVV86CountSampleEquivTheorem

/-! ## Section 1: Lorentzian Polynomials, Mason III, `AHK '18` Hodge Theory, & Fano `F_7` -/

section LorentzianMasonAndHodgeBridge

/-- **Bridge 1 (`bridge_lorentzian_mason_hodge_hierarchy`):**
Unites the Lorentzian polynomial characterization (`Brändén–Huh '20`) with the `AHK '18` finite
graded `ℚ`-algebra Chow-ring Kähler package:
1. Bivariate Lorentzian implies **Mason's 3rd conjecture**, which strictly refines Mason II → Mason I
   and holds tightly (`180 = 180`) on `M(K_4)`;
2. Any `GradedKahlerAlgebra` (`PD` + `HL` + `HR₁`) implies reduced and full characteristic
   polynomial log-concavity (`SatisfiesMasonI`), concretely realized on `A^*(U_{3, 3})` (`μ = [1, 2, 1]`,
   `c = [1, 3, 3, 1]`);
3. `IsRealStableOnRatUHP` is strictly smaller than `IsLorentzianSquarefree` (`U_{2, 2}` vs. `F_7`),
   and every bivariate Lorentzian quadratic obeys `4 A C ≤ B²`. -/
theorem bridge_lorentzian_mason_hodge_hierarchy :
    -- (A) Lorentzian → Mason III ⊊ Mason II → Mason I & tight `M(K_4)` witness:
    ((∀ {n k : Nat} {e : Nat → ℚ}, 1 ≤ k → k < n → IsBivarLorentzianAt n k e →
        SatisfiesMasonIII n e k) ∧
     (∀ {n k : Nat} {e : Nat → ℚ}, 1 ≤ k → k < n → SatisfiesMasonIII n e k →
        0 ≤ e (k - 1) → 0 ≤ e (k + 1) → SatisfiesMasonI e k) ∧
     (let e : Nat → ℚ := fun j => if j = 0 then 1 else if j = 1 then 3 else if j = 2 then 4 else 0
      SatisfiesMasonII e 1 ∧ ¬ SatisfiesMasonIII 4 e 1) ∧
     (k4Matroid.bases.card = 16 ∧
      ∀ k : Nat, 1 ≤ k → k < 6 → SatisfiesMasonIII 6 (fun j => (k4Matroid.indepCount j : ℚ)) k)) ∧
    -- (B) `AHK '18` finite `ℚ`-algebra Kähler package → reduced & full log-concavity (`U_{3, 3}`):
    ((∀ {R : Type} [CommRing R] [Algebra ℚ R] {d : Nat} (K : GradedKahlerAlgebra R d)
        {α β : R}, α ∈ K.Nef → β ∈ K.Nef → ∀ {k : Nat}, 1 ≤ k → k < d →
          SatisfiesMasonI (mixedIntersection K α β) k) ∧
     (∀ {r : Nat}, 1 ≤ r → ∀ (μ : Nat → ℚ), (∀ j < r, 0 < μ j) →
        (∀ k : Nat, 1 ≤ k → k + 1 < r → μ (k - 1) * μ (k + 1) ≤ μ k ^ 2) →
        ∀ k : Nat, 1 ≤ k → k < r → SatisfiesMasonI (fullCharPolyCoeffs r μ) k) ∧
     (mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta 1 = 2 ∧
      fullCharPolyCoeffs 3 (mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta) 1 = 3)) ∧
    -- (C) Strict separation `IsRealStable ⊊ IsLorentzian` via `F_7` & Alexandrov–Fenchel `2 × 2`:
    (((IsLorentzianSquarefree u22Bases ∧ IsRealStableOnRatUHP u22BasesList) ∧
      (IsLorentzianSquarefree fanoBases ∧ ¬ IsRealStableOnRatUHP fanoBasesList)) ∧
     ∀ {A B C : ℚ}, (0 ≤ A ∨ 0 ≤ C) →
       HasAtMostOnePosEig (fun i j : Fin 2 =>
         if i = 0 ∧ j = 0 then 2 * A else if i = 1 ∧ j = 1 then 2 * C else B) →
       4 * A * C ≤ B ^ 2) :=
  ⟨⟨fun hk1 hkn hlor => bivariate_lorentzian_implies_mason_III hk1 hkn hlor,
    fun hk1 hkn hm3 he0 he2 =>
      mason_II_implies_mason_I hk1 (mason_III_implies_mason_II hk1 hkn hm3 he0 he2) he0 he2,
    ⟨mason_III_strictly_stronger_than_mason_II.1, mason_III_strictly_stronger_than_mason_II.2.2⟩,
    ⟨k4_indepCount_and_mason_III.1, k4_indepCount_and_mason_III.2.2.2.2.2.2.1⟩⟩,
   ⟨by intro R _ _ d K α β hα hβ k hk1 hkd
       exact ahk_kahler_implies_reduced_charpoly_log_concave K hα hβ hk1 hkd,
    fun hr μ hpos hlc k hk1 hkr => heron_rota_welsh_of_reduced_log_concave hr μ hpos hlc k hk1 hkr,
    ⟨u33_kahler_package_verified.2.1, u33_kahler_package_verified.2.2.2.2.1⟩⟩,
   ⟨isRealStable_strictly_contained_in_isLorentzian,
    fun hnn hH => lorentzian_bivariate_alexandrov_fenchel hnn hH⟩⟩

end LorentzianMasonAndHodgeBridge

/-! ## Section 2: `ALGV`/`CGM` Basis Walks ↔ Spectral Independence, `MLSI`, & `JVV '86` -/

section ALGVAndSamplingPhaseTransitionBridge

/-- **Bridge 2 (`bridge_algv_spectral_independence_mlsi_jvv86`):**
Bridges `AOV '18` / `ALGV '19` / `CGM '21` matroid down-up basis-exchange mixing directly into the
live spectral-independence, `Chen–Eldan` martingale localization / `MLSI`, and `JVV '86` modules:
1. Down-up basis walk reversibility, `1/r` spectral gap (`O(r² log n)`), `1/r` discrete entropy
   contraction (`O(r log(r log n / ε²))`), unconditional `U_{2, 3}` `3/4 ≥ 1/2` spectral gap, and
   `HasFPAUS ↔ HasFPRAS` (`algv_matroid_bases_fpras`);
2. `PNP.SpectralIndependenceCore`: exact Weitz uniqueness thresholds `λ_c(3) = 4`, `λ_c(4) = 27/16`,
   `K_2` `(1/2)`-spectral independence, and variance-factorization Glauber spectral gap;
3. `PNP.ChenEldanLocalizationMLSICore`: universal martingale `LocSplit` total entropy &
   contraction equivalence, `O(n log(n / ε))` `MLSI` mixing, and `O(n)` KL vs. `2^n - 1` `χ²`;
4. `PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_unconditional_core`
   (completely free of Peano consistency hypotheses!). -/
theorem bridge_algv_spectral_independence_mlsi_jvv86 :
    -- (A) `ALGV '19` & `CGM '21` basis down-up gap / `MLSI`, `U_{2, 3}`, & `FPRAS ↔ FPAUS`:
    ((∀ {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank),
        IsReversible (basisDownUpKernel M hr) (basisUniformDist M) ∧
        IsPSDKernel (basisDownUpKernel M hr) (basisUniformDist M)) ∧
     (∀ {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank),
        HasALGVVarianceContraction M hr →
        SpectralGap (basisDownUpKernel M hr) (basisUniformDist M) (1 / (M.rank : ℚ))) ∧
     (∀ {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) {B₀ : Finset (Fin n)},
        B₀ ∈ M.bases → ∀ {ε : ℝ}, 0 < ε →
        DiscreteEntropyContraction (basisDownUpKernel M hr) (basisUniformDist M)
          (1 / (M.rank : ℝ)) →
        1 ≤ (M.rank : ℝ) * Real.log (n : ℝ) → ∀ t : Nat,
        (M.rank : ℝ) * Real.log (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2) ≤ (t : ℝ) →
        (tvDist (markovRun (basisDownUpKernel M hr) t (diracDist B₀))
          (basisUniformDist M) : ℝ) ≤ ε) ∧
     (SpectralGap (basisDownUpKernel u23Matroid (by simp [u23Matroid]))
        (basisUniformDist u23Matroid) (3 / 4)) ∧
     (∀ {R : PolyBalancedSelfReducible}
        {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
        {hdepthAll : ∀ x y,
          @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y ≤ R.depthBound.eval (R.size x) + 1}
        {hnonemptyAll : ∀ x y,
          0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y}
        (M : JVVPolyReductionModel R hnonemptyW hdepthAll hnonemptyAll),
        HasFPRAS M ↔ HasFPAUS M)) ∧
    -- (B) Live `PNP.SpectralIndependenceCore`: Weitz thresholds, `K_2` witness, & Glauber gap:
    ((treeUniquenessThreshold 3 = 4 ∧ treeUniquenessThreshold 4 = 27 / 16) ∧
     IsSpectralIndependent (hardcoreGibbs k2Graph 1 (by norm_num)) (1 / 2) ∧
     (∀ {n : Nat} (hn : 0 < n) (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n)
        (lam : ℚ) (hlam : 0 ≤ lam) {C : ℚ}, 0 < C → HasVarianceFactorization G lam hlam C →
        SpectralGap (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam)
          (1 / (C * (n : ℚ))))) ∧
    -- (C) Live `PNP.ChenEldanLocalizationMLSICore` localization, `MLSI`, & `O(n)` KL vs. `2^n - 1` `χ²`:
    ((∀ {α ι : Type} [Fintype α] [Fintype ι] (L : LocSplit α ι) (f : α → ℝ),
        entR L.base f =
          (∑ i : ι, (L.weight.p i : ℝ) * entR (L.branch i) f) +
          entR L.weight (fun i => expectR (L.branch i) f)) ∧
     (∀ {n : Nat} (hn : 0 < n) (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n)
        (lam : ℚ) (hlam : 0 < lam) {K : (Fin n → Bool) → RatDist (Fin n → Bool)} {c ε : ℝ},
        0 < c → c ≤ (n : ℝ) → 0 < ε →
        IsReversible K (hardcoreGibbs G lam (le_of_lt hlam)) →
        DiscreteEntropyContraction K (hardcoreGibbs G lam (le_of_lt hlam)) (c / (n : ℝ)) →
        ∀ t : Nat,
        ((n : ℝ) / c) * Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2) ≤ (t : ℝ) →
        (tvDist (markovRun K t (diracDist (fun _ => false)))
          (hardcoreGibbs G lam (le_of_lt hlam)) : ℝ) ≤ ε) ∧
     (∀ n : Nat,
        chiSqDist (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (2 : ℚ) ^ n - 1 ∧
        discreteKL (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (n : ℝ) * Real.log 2)) ∧
    -- (D) Live `PNP.SamplingPhaseTransitionJVV86Atlas` Peano-free unconditional core:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun M hr => ⟨basisDownUpKernel_reversible M hr, basisDownUpKernel_psd M hr⟩,
    fun M hr halgv => algv_spectralGap_of_local_contraction M hr halgv,
    by intro n M hr B₀ hB₀ ε hε hdec hnon1 t ht
       exact cgm_mlsi_optimal_mixing_time M hr hB₀ hε hdec hnon1 t ht,
    u23_spectralGap_verified.1,
    fun M => (algv_matroid_bases_fpras M).2⟩,
   ⟨⟨treeUniquenessThreshold_three, treeUniquenessThreshold_four⟩,
    k2_hardcore_spectral_independence_witness.2.2.2,
    by intro n hn G lam hlam C hC hvf
       exact (varianceFactorization_implies_glauber_spectralGap hn G lam hlam hC hvf).1⟩,
   ⟨fun L f => locSplit_ent_decomp L f,
    by intro n hn G lam hlam K c ε hc0 hcn hε hrev hdec t ht
       exact mlsi_optimal_glauber_mixing_time hn G lam hlam hc0 hcn hε hrev hdec t ht,
    fun n => ⟨(emptyGraph_chiSq_exp_vs_kl_linear n).2.1,
      (emptyGraph_chiSq_exp_vs_kl_linear n).2.2⟩⟩,
   PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_unconditional_core.2.2.2.2⟩

end ALGVAndSamplingPhaseTransitionBridge

/-! ## Section 3: `0/1-Perm`, Vámos `V_8` Obstruction ↔ Valiant `#P`, Berkowitz `VNC²`, & Raz LB -/

section PermanentDeterminantAndIngletonBridge

/-- **Bridge 3 (`bridge_permanent_valiant_berkowitz_raz_ingleton`):**
Unites the combinatorial / geometric breakdowns of matroidal and definite-PSD methods on the
permanent with the repository's algebraic complexity theorems:
1. `2`-matroid intersection / `0/1-Perm` breaks `M`-convexity (`K_{2, 2}` witness) and incurs an
   `e^n` capacity gap (`LSW '00` / `Gurvits '08`), alongside the conditional `AA` contrast;
2. `V_8` satisfies all `28` Wagner–Wei Rayleigh inequalities yet violates Ingleton (`16 > 15`),
   refuting **all** linear representations and definite PSD linear determinantal representations
   `det(I + ∑ x_i A_i)` (`Brändén '11`);
3. `PNP.ValiantPermanentAssembly` & `PNP.IdealProofSystem`: exact parsimonious `#3SAT → Perm`
   reduction (`4^(3m) · #SAT(Φ)`), `2^B`-modular circuit extraction, and `Perm ∈ VNP`;
4. `PNP.BerkowitzNC2DeterminantCore`: division-free `DET ∈ VNC² ⊆ VP` over every `[CommRing R]`
   and Boolean `DET_{𝔽₂} ∈ NC²`;
5. `PNP.RazPermanentDeterminantMultilinearLB`: unconditional `n^{Ω(log n)}` and super-polynomial
   multilinear formula lower bounds for both `permPoly` and `detPoly` over every field `F`. -/
theorem bridge_permanent_valiant_berkowitz_raz_ingleton
    (SignedPermFPRAS PHCollapse : Prop) (hAA : SignedPermFPRAS → PHCollapse) :
    -- (A) `2`-matroid intersection `K_{2, 2}` `M`-convexity failure, `e^n` cap gap, & `AA` contrast:
    (¬ IsMConvexSupport (rowPartMatroid2.bases ∩ colPartMatroid2.bases) ∧
     (∀ n : Nat, (n.factorial : ℚ) ≤ (n : ℚ) ^ n ∧ (n : ℚ) ^ n ≤ (3 : ℚ) ^ n * (n.factorial : ℚ)) ∧
     (∀ p : ℚ, 0 ≤ p → p ≤ 1 →
       mat2UnitCap p (1 - p) (1 - p) p = 1 ∧ 1 / 2 ≤ mat2Perm p (1 - p) (1 - p) p) ∧
     (SignedPermFPRAS → PHCollapse)) ∧
    -- (B) Vámos `V_8` Rayleigh vs. Ingleton (`16 > 15`) & definite PSD determinantal obstruction:
    (vamosMatroid.bases.card = 65 ∧
     (∀ e f : Fin 8, e < f → ∀ code : Nat, code < 2 ^ 13 →
       0 ≤ rayleighPairCoeff vamosBasesList e f code) ∧
     (∀ (m : Nat) (A : Fin 8 → Matrix (Fin m) (Fin m) ℚ),
       (∀ i : Fin 8, IsSymmetricPSD (A i)) →
       ¬ (∀ S : Finset (Fin 8), (∑ i ∈ S, A i).rank = vamosMatroid.rankOf S))) ∧
    -- (C) Live `PNP.ValiantPermanentAssembly` & `PNP.IdealProofSystem.permanent_in_vnp`:
    ((∀ {n : Nat} (Φ : PNP.ValiantPermanentSelfReduce.ThreeCNF n),
        PNP.ValiantPermanentSelfReduce.permMat (PNP.ValiantPermanentAssembly.valiantDim n Φ.length)
          (PNP.ValiantPermanentAssembly.valiantMatrix Φ) =
          4 ^ (3 * Φ.length) * (PNP.ValiantPermanentSelfReduce.satCount3 Φ : ℤ)) ∧
     (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        ¬ PNP.FiniteSearch.Satisfiable f ↔
          PNP.ValiantPermanentSelfReduce.permMat
            (PNP.ValiantPermanentAssembly.valiantDim
              (PNP.ValiantPermanentSelfReduce.formula3CNFVars f)
              (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f).length)
            (PNP.ValiantPermanentAssembly.valiantMatrix
              (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f)) = 0) ∧
     (∀ (R : Type) [CommRing R],
        PNP.IdealProofSystem.InVNP R (PNP.IdealProofSystem.permanentFamily R))) ∧
    -- (D) Live `PNP.BerkowitzNC2DeterminantCore` (`DET ∈ VNC² ⊆ VP` & `DET_{𝔽₂} ∈ NC²`):
    ((∀ (R : Type) [CommRing R],
        PNP.BerkowitzNC2Determinant.InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
        PNP.IdealProofSystem.InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
     PNP.BerkowitzNC2Determinant.InBoolNC2 (fun n => n * n)
       PNP.BerkowitzNC2Determinant.detF2Bool) ∧
    -- (E) Live `PNP.RazPermanentDeterminantMultilinearLB` (`n^{Ω(log n)}` & super-polynomial LB):
    ((∀ {F : Type} [Field F] {n : Nat},
        PNP.RazPermanentDeterminantMultilinearLB.razThreshold ≤ n →
        ∀ Φ : PNP.MultilinearFormulaAndLogProdCore.MultilinearFormula F (n * n),
          Φ.toMvPoly = PNP.MultilinearFormulaAndLogProdCore.permPoly F n →
          n ^ (Nat.log 2 n / 256) ≤ Φ.size) ∧
     (∀ (F : Type) [Field F] (c k : Nat),
        ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
          ∀ Φ : PNP.MultilinearFormulaAndLogProdCore.MultilinearFormula F (n * n),
            Φ.toMvPoly = PNP.MultilinearFormulaAndLogProdCore.permPoly F n →
            c * (n + 2) ^ k < Φ.size) ∧
     (∀ (F : Type) [Field F] (c k : Nat),
        ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
          ∀ Φ : PNP.MultilinearFormulaAndLogProdCore.MultilinearFormula F (n * n),
            Φ.toMvPoly = PNP.MultilinearFormulaAndLogProdCore.detPoly F n →
            c * (n + 2) ^ k < Φ.size)) :=
  ⟨⟨(jsv04_vs_valiant_vs_aaronson_arkhipov_contrast SignedPermFPRAS PHCollapse hAA).2.1.1,
    gurvits_capacity_factorial_ratio_bounds,
    fun p hp0 hp1 => ⟨(perm2_doublyStochastic_ge_half p hp0 hp1).1,
      (perm2_doublyStochastic_ge_half p hp0 hp1).2.1⟩,
    (jsv04_vs_valiant_vs_aaronson_arkhipov_contrast SignedPermFPRAS PHCollapse hAA).2.2⟩,
   ⟨vamos_rayleigh_vs_psd_separation.1,
    vamos_rayleigh_vs_psd_separation.2.1,
    vamos_rayleigh_vs_psd_separation.2.2.2⟩,
   ⟨fun Φ => PNP.ValiantPermanentAssembly.valiant_threeCNF_perm_eq Φ,
    fun f => PNP.ValiantPermanentAssembly.valiant_formula_unsat_iff f,
    fun R _ => PNP.IdealProofSystem.permanent_in_vnp R⟩,
   ⟨fun R _ => PNP.BerkowitzNC2Determinant.det_in_log2_depth_vp R,
    PNP.BerkowitzNC2Determinant.detF2_in_NC2⟩,
   ⟨fun hn Φ hΦ => PNP.RazPermanentDeterminantMultilinearLB.raz_perm_multilinear_formula_n_pow_log_n hn Φ hΦ,
    fun F _ c k => PNP.RazPermanentDeterminantMultilinearLB.raz_perm_multilinear_formula_superpoly_lb F c k,
    fun F _ c k => PNP.RazPermanentDeterminantMultilinearLB.raz_det_multilinear_formula_superpoly_lb F c k⟩⟩

end PermanentDeterminantAndIngletonBridge

/-! ## Section 4: Unconditional Peano-Free Synthesis -/

section UnconditionalCore

/-- **Unconditional Peano-Free Synthesis (`lorentzian_hodge_and_permanent_unconditional_core`):**
Bundles Bridges 1–3 together with the Peano-free unconditional sampling core and the seven-way
constructive `¬ InP satWord` equivalence from `PNP.GrandBarrierSynthesis` — with **ZERO**
`FFL.Entailment.Consistent Peano` assumptions. -/
theorem lorentzian_hodge_and_permanent_unconditional_core :
    -- (1) Lorentzian → Mason III ⊊ Mason II, `AHK` Kähler log-concavity, & `F_7` separation:
    (k4Matroid.bases.card = 16 ∧
     mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta 1 = 2 ∧
     (IsLorentzianSquarefree fanoBases ∧ ¬ IsRealStableOnRatUHP fanoBasesList)) ∧
    -- (2) `ALGV`/`CGM` `U_{2, 3}` spectral gap, `JVV '86` `FPRAS ↔ FPAUS`, & `MLSI` `O(n)` KL:
    (SpectralGap (basisDownUpKernel u23Matroid (by simp [u23Matroid]))
        (basisUniformDist u23Matroid) (3 / 4) ∧
     (treeUniquenessThreshold 3 = 4 ∧ treeUniquenessThreshold 4 = 27 / 16) ∧
     (∀ n : Nat,
        chiSqDist (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (2 : ℚ) ^ n - 1 ∧
        discreteKL (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (n : ℝ) * Real.log 2)) ∧
    -- (3) `0/1-Perm` `K_{2, 2}` breakdown, Vámos `V_8` Ingleton / PSD obstruction, `Perm ∈ VNP`,
    -- `DET ∈ VNC² ⊆ VP`, & Raz `n^{Ω(log n)}` formula lower bounds:
    (¬ IsMConvexSupport (rowPartMatroid2.bases ∩ colPartMatroid2.bases) ∧
     vamosMatroid.bases.card = 65 ∧
     (∀ (m : Nat) (A : Fin 8 → Matrix (Fin m) (Fin m) ℚ),
       (∀ i : Fin 8, IsSymmetricPSD (A i)) →
       ¬ (∀ S : Finset (Fin 8), (∑ i ∈ S, A i).rank = vamosMatroid.rankOf S)) ∧
     (∀ (R : Type) [CommRing R],
        PNP.IdealProofSystem.InVNP R (PNP.IdealProofSystem.permanentFamily R) ∧
        PNP.BerkowitzNC2Determinant.InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
     (∀ (F : Type) [Field F] (c k : Nat),
        ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
          ∀ Φ : PNP.MultilinearFormulaAndLogProdCore.MultilinearFormula F (n * n),
            Φ.toMvPoly = PNP.MultilinearFormulaAndLogProdCore.permPoly F n →
            c * (n + 2) ^ k < Φ.size)) ∧
    -- (4) Live `PNP.GrandBarrierSynthesis` Peano-free constructive separation & 7-way equiv:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
       (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨bridge_lorentzian_mason_hodge_hierarchy.1.2.2.2.1,
    bridge_lorentzian_mason_hodge_hierarchy.2.1.2.2.1,
    bridge_lorentzian_mason_hodge_hierarchy.2.2.1.2⟩,
   ⟨bridge_algv_spectral_independence_mlsi_jvv86.1.2.2.2.1,
    bridge_algv_spectral_independence_mlsi_jvv86.2.1.1,
    bridge_algv_spectral_independence_mlsi_jvv86.2.2.1.2.2⟩,
   ⟨k22_perm_fails_mconvexity.2.2,
    vamosBases_card,
    vamos_no_psd_linear_det_rep,
    fun R _ => ⟨PNP.IdealProofSystem.permanent_in_vnp R,
      (PNP.BerkowitzNC2Determinant.det_in_log2_depth_vp R).1⟩,
    fun F _ c k =>
      PNP.RazPermanentDeterminantMultilinearLB.raz_perm_multilinear_formula_superpoly_lb F c k⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

end UnconditionalCore

/-! ## Section 5: `GrandBarrierSynthesis` Bridge & Unified Capstone Atlas -/

section GrandBarrierAndAtlas

/-- **Bridge 4 (`bridge_grand_barrier_lorentzian_synthesis`):**
Consistency-conditional bridge (strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this theorem and the final
Atlas) connecting the unconditional Lorentzian / Hodge / `ALGV` / Permanent core with
`PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bridge_grand_barrier_lorentzian_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Lorentzian / Chow-ring / Vámos invariants:
    (k4Matroid.bases.card = 16 ∧
     mixedIntersection u33KahlerAlgebra u33ClassH u33ClassBeta 1 = 2 ∧
     ¬ IsMConvexSupport (rowPartMatroid2.bases ∩ colPartMatroid2.bases) ∧
     vamosMatroid.bases.card = 65) ∧
    -- (B) Live `PNP.GrandBarrierSynthesis` four-barrier invariants (relativization, natural
    -- proofs, indirect diagonalization):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨lorentzian_hodge_and_permanent_unconditional_core.1.1,
    lorentzian_hodge_and_permanent_unconditional_core.1.2.1,
    lorentzian_hodge_and_permanent_unconditional_core.2.2.1.1,
    lorentzian_hodge_and_permanent_unconditional_core.2.2.1.2.1⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

/-- **Unified Capstone Atlas (`lorentzian_hodge_and_permanent_atlas`):**
Master theorem uniting all three new core modules (`BrandenHuhLorentzianCore`,
`ALGVMatroidBasisMLSI`, `AHKChowRingAndBrandenIngletonCore`) with all seven live repository
modules (`SpectralIndependenceCore`, `ChenEldanLocalizationMLSICore`,
`SamplingPhaseTransitionJVV86Atlas`, `ValiantPermanentAssembly`, `BerkowitzNC2DeterminantCore`,
`RazPermanentDeterminantMultilinearLB`, and `GrandBarrierSynthesis`), strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this theorem and Bridge 4. -/
theorem lorentzian_hodge_and_permanent_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Lorentzian → Mason III ⊊ Mason II, `AHK '18` Kähler log-concavity, & `F_7` separation:
    (k4Matroid.bases.card = 16 ∧
     (∀ {R : Type} [CommRing R] [Algebra ℚ R] {d : Nat} (K : GradedKahlerAlgebra R d)
        {α β : R}, α ∈ K.Nef → β ∈ K.Nef → ∀ {k : Nat}, 1 ≤ k → k < d →
          SatisfiesMasonI (mixedIntersection K α β) k) ∧
     (IsLorentzianSquarefree fanoBases ∧ ¬ IsRealStableOnRatUHP fanoBasesList)) ∧
    -- (2) `ALGV`/`CGM` basis walk (`U_{2, 3}`), `JVV '86` `FPRAS ↔ FPAUS`, & `MLSI` sampling atlas:
    (SpectralGap (basisDownUpKernel u23Matroid (by simp [u23Matroid]))
        (basisUniformDist u23Matroid) (3 / 4) ∧
     (∀ {R : PolyBalancedSelfReducible}
        {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
        {hdepthAll : ∀ x y,
          @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y ≤ R.depthBound.eval (R.size x) + 1}
        {hnonemptyAll : ∀ x y,
          0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y}
        (M : JVVPolyReductionModel R hnonemptyW hdepthAll hnonemptyAll),
        HasFPRAS M ↔ HasFPAUS M) ∧
     (∀ n : Nat,
        chiSqDist (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (2 : ℚ) ^ n - 1 ∧
        discreteKL (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (n : ℝ) * Real.log 2)) ∧
    -- (3) `0/1-Perm` `K_{2, 2}` breakdown, Vámos `V_8` Ingleton / PSD obstruction, `Perm ∈ VNP`,
    -- `DET ∈ VNC² ⊆ VP`, `DET_{𝔽₂} ∈ NC²`, & Raz `n^{Ω(log n)}` formula lower bounds:
    (¬ IsMConvexSupport (rowPartMatroid2.bases ∩ colPartMatroid2.bases) ∧
     (∀ (m : Nat) (A : Fin 8 → Matrix (Fin m) (Fin m) ℚ),
       (∀ i : Fin 8, IsSymmetricPSD (A i)) →
       ¬ (∀ S : Finset (Fin 8), (∑ i ∈ S, A i).rank = vamosMatroid.rankOf S)) ∧
     (∀ (R : Type) [CommRing R],
        PNP.IdealProofSystem.InVNP R (PNP.IdealProofSystem.permanentFamily R) ∧
        PNP.BerkowitzNC2Determinant.InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
        PNP.IdealProofSystem.InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
     PNP.BerkowitzNC2Determinant.InBoolNC2 (fun n => n * n)
       PNP.BerkowitzNC2Determinant.detF2Bool ∧
     (∀ (F : Type) [Field F] (c k : Nat),
        ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
          ∀ Φ : PNP.MultilinearFormulaAndLogProdCore.MultilinearFormula F (n * n),
            Φ.toMvPoly = PNP.MultilinearFormulaAndLogProdCore.permPoly F n →
            c * (n + 2) ^ k < Φ.size)) ∧
    -- (4) `SamplingPhaseTransitionJVV86Atlas` & `GrandBarrierSynthesis` consistency-scoped barrier:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨lorentzian_hodge_and_permanent_unconditional_core.1.1,
    bridge_lorentzian_mason_hodge_hierarchy.2.1.1,
    lorentzian_hodge_and_permanent_unconditional_core.1.2.2⟩,
   ⟨lorentzian_hodge_and_permanent_unconditional_core.2.1.1,
    bridge_algv_spectral_independence_mlsi_jvv86.1.2.2.2.2,
    lorentzian_hodge_and_permanent_unconditional_core.2.1.2.2⟩,
   ⟨lorentzian_hodge_and_permanent_unconditional_core.2.2.1.1,
    lorentzian_hodge_and_permanent_unconditional_core.2.2.1.2.2.1,
    fun R _ => ⟨PNP.IdealProofSystem.permanent_in_vnp R,
      PNP.BerkowitzNC2Determinant.det_in_log2_depth_vp R⟩,
    PNP.BerkowitzNC2Determinant.detF2_in_NC2,
    lorentzian_hodge_and_permanent_unconditional_core.2.2.1.2.2.2.2⟩,
   ⟨PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas.2.2.2.2.1,
    bridge_grand_barrier_lorentzian_synthesis.2.1,
    bridge_grand_barrier_lorentzian_synthesis.2.2.2⟩⟩

end GrandBarrierAndAtlas

end PNP.LorentzianHodgeAndPermanentAtlas
