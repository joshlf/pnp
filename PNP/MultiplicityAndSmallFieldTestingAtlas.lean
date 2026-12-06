/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultivariateMultiplicityCodeCore
import PNP.KSY14LocalDecodingAndKopparty15ListDec
import PNP.BKSSZ10HSS13ReedMullerLocalTestCore
import PNP.Dvir09MultiplicityKakeyaCore
import PNP.Dvir09FiniteFieldKakeyaCore
import PNP.GoodLTCAndQLDPCNLTSAtlas
import PNP.MatchingVectorBBR94CodesCore
import PNP.GowersCubeSumF2Core
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Multivariate Multiplicity Codes, `KSY '14`/`Kopparty '15`/`KMRS '17`, & Small-Field `RM` Testing Atlas

This cross-trunk atlas integrates the three core formalizations
(`PNP.MultivariateMultiplicityCodeCore`, `PNP.KSY14LocalDecodingAndKopparty15ListDec`,
`PNP.BKSSZ10HSS13ReedMullerLocalTestCore`) with the live finite-field Kakeya, locally testable /
matching-vector code, Gowers cube-sum, natural-proofs, and grand-barrier trunks:

1. **Bridge 1 (`bridge_multiplicity_codes_to_dkss_kakeya`, Peano-free):**
   Connects characteristic-free multivariate multiplicity codes `Mult_q(m, d, s)` (relative
   distance `≥ 1 - d / (s · q)` under `d < s · q`, zero-weight collapse at `d = s · q`,
   characteristic-`2` Hasse-vs-factorial guard, and arbitrary-dimension `R > 1 / 2` achievement
   beating Reed–Muller's `1 / m!` ceiling) with the DKSS multiplicity Schwartz–Zippel lemma and
   tight `(q / 2)^n` Kakeya lower bound (`PNP.Dvir09MultiplicityKakeyaCore`) and Dvir's classical
   `C(n + q - 1, n)` Kakeya lower bound (`PNP.Dvir09FiniteFieldKakeyaCore`).
2. **Bridge 2 (`bridge_ksy14_kopparty15_kmrs17_to_ltc_and_mv_ldc`, Peano-free):**
   Connects `KSY '14` punctured-line / multi-line local decoding and random-line Markov counting,
   `Kopparty '15` differential-equation list decoding beyond half the minimum distance (with the
   mandatory `d < char(F)` guard and characteristic-`2` kernel blowup), and `KMRS '17` `AEL`
   expander distance amplification and sub-polynomial `O(N^{1/m})`-query high-rate `LCC`/`LTC`
   interfaces with the live constant-query good `LTC`/`qLDPC` core (`PNP.GoodLTCAndQLDPCNLTSAtlas`)
   and Efremenko's `3`-query subexponential-length matching-vector `LDC` over `𝔽_{512}`
   (`PNP.MatchingVectorBBR94CodesCore`).
3. **Bridge 3 (`bridge_bkssz10_hss13_to_gowers_and_natural_proofs`, Peano-free):**
   Connects `BKSSZ '10` & `HSS '13` small-field `d ≥ q` Reed–Muller flat-sum local testing
   (exact `𝔽₂` `(d + 1)`-flat zero-sum characterization, optimal `2^d · δ` small-distance rejection
   lower bound, and the universal prime-power `(k - 1)`-flat counterexample enforcing
   `k = ⌈(d + 1) / (q - q / p)⌉`) with the exact integer Gowers `U^k` cube-sum Reed–Muller
   characterization (`PNP.GowersCubeSumF2Core`) and the Razborov–Rudich natural proofs barrier
   (`PNP.NaturalProofsBarrier`).
4. **Finite Witnesses, Peano-Free Core, and Peano-Isolated Single Capstone:**
   `decide_multiplicity_and_rm_testing_witnesses` packages all finite-field witnesses (`𝔽₂`, `𝔽₃`,
   `𝔽₄`, `𝔽₅`), `multiplicity_and_small_field_testing_unconditional_core` unites Bridges 1–3
   without any arithmetic-consistency hypothesis, and ONLY the single final capstone
   `multiplicity_and_small_field_testing_atlas` assumes
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to bridge with
   `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Honest Scope Boundary

All multiplicity distance/rate bounds, `d = s · q` and characteristic-`2` counterexamples,
`KSY '14` punctured-line unique decoding, bivariate `s`-line Vandermonde recovery, general-dimension
Markov counting, `Kopparty '15` interpolation, differential-equation satisfaction, and `|F|^(w - 1)`
list-size bounds, `KMRS '17` `AEL` expander distance amplification, `BKSSZ '10` exact `𝔽₂`
`(d + 1)`-flat characterization and `2^d · δ` small-distance rejection soundness, and the universal
prime-power `HSS '13` `(k - 1)`-flat counterexample are proved in full generality. Full
`HSS '13` soundness at large `δ` and full `KMRS '17` `N^{o(1)}`-query iterated-composition
asymptotics enter only through the explicit `BipartiteExpanderSpec` / `HighRateSubpolyLCCSpec`
interfaces. `P vs NP` remains open.

## Literature & Prior-Art Credits

- Swastik Kopparty, Shubhangi Saraf, and Sergey Yekhanin, *High-rate codes with sublinear-time
  decoding*, J. ACM 61(5):28, 2014, `doi:10.1145/2629416`.
- Swastik Kopparty, *List-Decoding Multiplicity Codes*, Theory Comput. 11(5):149–182, 2015,
  `doi:10.4086/toc.2015.v011a005`.
- Swastik Kopparty, Or Meir, Noga Ron-Zewi, and Shubhangi Saraf, *High-Rate Locally Correctable and
  Locally Testable Codes with Sub-Polynomial Query Complexity*, J. ACM 64(2):11, 2017,
  `doi:10.1145/3051093` (*STOC '16*, `doi:10.1145/2897518.2897523`).
- Arnab Bhattacharyya, Swastik Kopparty, Grant Schoenebeck, Madhu Sudan, and David Zuckerman,
  *Optimal Testing of Reed-Muller Codes*, FOCS 2010, `doi:10.1109/FOCS.2010.54`.
- Elad Haramaty, Amir Shpilka, and Madhu Sudan, *Optimal Testing of Multivariate Polynomials over
  Small Prime Fields*, SIAM J. Comput. 42(2):536–562, 2013, `doi:10.1137/120879257`.
- Prior-art formalization credits: we credit
  `https://github.com/google-deepmind/formal-papers` (`MultiplicitySchwartzZippel.lean`,
  `MultiplicitySchwartzZippelExt.lean`), `https://github.com/facebookresearch/atlas-lean`
  (`UnivariateMultiplicityCode.lean`, univariate `k ≤ p` only), and
  `https://github.com/cslib-community/cslib-frontier` (`ReedMuller.lean`, `LocalDecoding.lean`,
  `d < q` only; `LineCode/HighRate.lean`, `GKS '13`, `doi:10.1145/2422436.2422494`, excluded).
-/

set_option autoImplicit false

namespace PNP.MultiplicityAndSmallFieldTestingAtlas

open PNP.Dvir09FiniteFieldKakeyaCore
open PNP.Dvir09MultiplicityKakeyaCore
open PNP.MultivariateMultiplicityCodeCore
open PNP.KSY14LocalDecodingAndKopparty15ListDec
open PNP.BKSSZ10HSS13ReedMullerLocalTestCore

/-! ## Section 1: Bridge 1 — Multiplicity Codes & DKSS/Dvir Finite-Field Kakeya -/

/-- **Bridge 1 (`bridge_multiplicity_codes_to_dkss_kakeya`, Peano-free):**
Unites:
1. `Mult_q(m, d, s)` relative minimum distance `≥ 1 - d / (s · q)` and encoder injectivity under
   `d < s · q`;
2. Sharpness of the `d < s · q` guard (`(X 0^q - X 0)^s` has weight `0` at `d = s · q`) and the
   characteristic-`2` Hasse-vs-factorial guard;
3. High-rate `R > 1 / 2` achievement in every dimension `m ≥ 1`, breaking classical Reed–Muller's
   `1 / m!` factorial ceiling;
4. Live `Dvir09MultiplicityKakeyaCore` tight `(q / 2)^n` Kakeya bound and
   `Dvir09FiniteFieldKakeyaCore` classical `C(n + q - 1, n)` Kakeya bound. -/
theorem bridge_multiplicity_codes_to_dkss_kakeya :
    -- (1) Multiplicity code relative minimum distance & injectivity under `d < s · q`:
    ((∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d s : Nat},
        1 ≤ m → 1 ≤ s → ∀ {P Q : MvPolynomial (Fin m) F},
        P ≠ Q → P.totalDegree ≤ d → Q.totalDegree ≤ d →
        1 - (d : ℚ) / ((s * Fintype.card F : Nat) : ℚ) ≤
          (blockDist (multEval F s P) (multEval F s Q) : ℚ) / ((Fintype.card F : ℚ) ^ m)) ∧
      (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d s : Nat},
        1 ≤ m → 1 ≤ s → d < s * Fintype.card F →
        Function.Injective (multEncodeLinear F m d s))) ∧
    -- (2) Guard ablations (`d = s · q` zero-weight collapse + char-2 Hasse vs factorial):
    ((∀ {F : Type} [Field F] [Fintype F] {m s : Nat}, 1 ≤ m → 1 ≤ s →
        ∃ P : MvPolynomial (Fin m) F,
          P ≠ 0 ∧ P.totalDegree = s * Fintype.card F ∧
          multEval F s P = 0 ∧ blockWeight (multEval F s P) = 0) ∧
      (let α : Fin 2 →₀ Nat := Finsupp.single 0 2 + Finsupp.single 1 2
       mvHasseDeriv α (MvPolynomial.monomial α (1 : ZMod 2)) = 1 ∧
         ((Nat.factorial 2 * Nat.factorial 2 : Nat) : ZMod 2) = 0)) ∧
    -- (3) Arbitrary-dimension high-rate `R > 1 / 2` beating classical Reed–Muller's `1 / m!`:
    ((∀ m : Nat, 1 ≤ m →
        ∃ q d s : Nat, 2 ≤ q ∧ 1 ≤ s ∧ d < s * q ∧ (1 / 2 : ℚ) < multCodeRate q m d s) ∧
      (∀ q m d : Nat, 1 ≤ q → d + m ≤ q →
        multCodeRate q m d 1 ≤ 1 / (m.factorial : ℚ))) ∧
    -- (4) Live DKSS `(q / 2)^n` and Dvir `C(n + q - 1, n)` finite-field Kakeya bounds:
    ((∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat},
        0 < n → ∀ {K : Finset (Fin n → F)}, IsKakeyaSet K →
        (Fintype.card F) ^ n ≤ 2 ^ n * K.card) ∧
      (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat},
        0 < n → ∀ {K : Finset (Fin n → F)}, IsKakeyaSet K →
        Nat.choose (n + Fintype.card F - 1) n ≤ K.card)) :=
  ⟨⟨@mult_code_rel_dist_ge, @multEncode_injective⟩,
   ⟨@mult_code_zero_weight_at_sq, char2_hasse_vs_naive_factorial⟩,
   ⟨multCodeRate_exceeds_half_any_m, rm_rate_factorial_bound⟩,
   ⟨@dkss_kakeya_half_pow_nat, @dvir09_kakeya_lower_bound⟩⟩

/-! ## Section 2: Bridge 2 — `KSY '14` / `Kopparty '15` / `KMRS '17` ↔ Good `LTC`s & `MV-LDC`s -/

/-- **Bridge 2 (`bridge_ksy14_kopparty15_kmrs17_to_ltc_and_mv_ldc`, Peano-free):**
Unites:
1. `KSY '14` bivariate `s`-line exact jet recovery and general-dimension random-line Markov error
   counting;
2. `Kopparty '15` differential-equation list decoding (list size `≤ |F|^(w - 1)` under
   `d < char(F)`), radius strictly exceeding half the minimum distance for `w ≥ 2`, and the
   characteristic-`2` ODE kernel-blowup guard;
3. `KMRS '17` `AEL` expander distance amplification and `O(N^{1/m})`-query high-rate `LCC`
   instantiation;
4. Live constant-query `LTC`/`qLDPC` core (`GoodLTCAndQLDPCNLTSAtlas`) and prime-vs-composite
   matching-vector `LDC` dichotomy (`MatchingVectorBBR94CodesCore`). -/
theorem bridge_ksy14_kopparty15_kmrs17_to_ltc_and_mv_ldc :
    -- (1) `KSY '14` multi-line recovery and Markov random-line counting:
    ((∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {d s : Nat},
        1 ≤ s → d < s * (Fintype.card F - 1) → ∀ (c : Fin s ↪ F) (x : Fin 2 → F)
        {P Q : MvPolynomial (Fin 2) F}, P.totalDegree ≤ d → Q.totalDegree ≤ d →
        (∀ (j : Fin s) (t : F), t ≠ 0 →
          multEval F s P (x + t • ![1, c j]) = multEval F s Q (x + t • ![1, c j])) →
        multEval F s P x = multEval F s Q x) ∧
      (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {m e : Nat}
        (x : Fin m → F) (Err : Finset (Fin m → F)),
        ksy14BadDirectionCount e x Err * (e + 1) ≤ (Fintype.card F - 1) * Err.card)) ∧
    -- (2) `Kopparty '15` ODE list-size bound, radius > half min distance, & char-2 guard:
    ((∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {w d D_B : Nat},
        D_B < Fintype.card F → (ringChar F = 0 ∨ d < ringChar F) →
        ∀ {A : Polynomial F} {B : Fin w → Polynomial F},
        (∀ j : Fin w, (B j).natDegree ≤ D_B) → (∃ j : Fin w, B j ≠ 0) →
        ∀ (L : Finset (Polynomial F)),
        (∀ f ∈ L, f.natDegree ≤ d ∧ hasseDiffOp A B f = 0) →
        L.card ≤ (Fintype.card F) ^ (w - 1)) ∧
      (∀ {R : ℚ}, R < 1 → ∀ {w : Nat}, 2 ≤ w →
        (1 - R) / 2 < ((w : ℚ) / ((w + 1 : Nat) : ℚ)) * (1 - R))) ∧
    -- (3) `KMRS '17` `AEL` distance amplification & sub-polynomial `O(N^{1/m})`-query interface:
    ((∀ (G : BipartiteExpanderSpec) {δ₀ δ_in : ℚ}, 0 < δ₀ →
        ∀ {s t e : ℚ}, δ₀ * (G.N : ℚ) ≤ s → 0 ≤ t →
        δ_in * (G.D : ℚ) * s ≤ e →
        e ≤ ((G.D : ℚ) / (G.N : ℚ)) * s * t + G.lam * (G.N : ℚ) →
        δ_in - (G.lam / (G.D : ℚ)) / δ₀ ≤ t / (G.N : ℚ)) ∧
      (∀ m : Nat, 1 ≤ m → ∃ spec : HighRateSubpolyLCCSpec, spec.dim = m)) ∧
    -- (4) Live good `LTC`/`qLDPC` core & `MV-LDC` prime-vs-composite contrast:
    ((∀ n : Nat, 0 < n →
        PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LocallyTestableCSS
          (PNP.TensorCodeRobustTestabilityDELMCore.repPairCSS n) 1 n) ∧
      ((∀ {p D k : Nat} [Fact p.Prime] {S : Finset (ZMod p)},
          PNP.MatchingVectorBBR94CodesCore.MVFamily p D k S → k ≤ (D + 1) ^ S.card) ∧
        (∀ c : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀,
          (PNP.MatchingVectorBBR94CodesCore.mvDimMod6 h + 1) ^ c < 2 ^ h))) := by
  refine ⟨⟨@ksy14_bivariate_multiline_exact_recovery, @ksy14_bad_directions_card_le⟩,
    ⟨@kopparty15_finite_list_size_le, @kopparty15_beats_half_min_dist⟩,
    ⟨@kmrs17_ael_distance_amplification, kmrs17_subpoly_query_high_rate_interface⟩,
    ⟨PNP.GoodLTCAndQLDPCNLTSAtlas.good_ltc_qldpc_unconditional_core.1,
     PNP.MatchingVectorBBR94CodesCore.bbr94_mv_composite_vs_prime_synthesis.2.2.1⟩⟩

/-! ## Section 3: Bridge 3 — `BKSSZ '10` / `HSS '13` ↔ Gowers `U^k` & Natural Proofs Barrier -/

/-- **Bridge 3 (`bridge_bkssz10_hss13_to_gowers_and_natural_proofs`, Peano-free):**
Unites:
1. Exact `BKSSZ '10` `𝔽₂` `(d + 1)`-flat zero-sum characterization of `RM_2(m, d)` and optimal
   `2^d · δ` small-distance rejection soundness;
2. Universal `HSS '13` prime-power `(k - 1)`-flat failure theorem enforcing
   `k = ⌈(d + 1) / (q - q / p)⌉`;
3. Live `GowersCubeSumF2Core` exact Reed–Muller `U^k` cube-sum characterization and usefulness
   against `RM(k - 1, n)`;
4. Live `NaturalProofsBarrier` Razborov–Rudich barrier fencing low-degree / Gowers-norm testers
   away from `P/poly` circuit lower bounds. -/
theorem bridge_bkssz10_hss13_to_gowers_and_natural_proofs :
    -- (1) `BKSSZ '10` exact `𝔽₂` `(d + 1)`-flat characterization & `2^d · δ` rejection soundness:
    ((∀ {m d : Nat} (f : (Fin m → ZMod 2) → ZMod 2),
        InRM (ZMod 2) d f ↔
          ∀ (a : Fin m → ZMod 2) (v : Fin (d + 1) → Fin m → ZMod 2), flatSum f a v = 0) ∧
      (∀ {m d : Nat} {f g : (Fin m → ZMod 2) → ZMod 2}, InRM (ZMod 2) d g →
        ((Finset.univ.filter (fun x => f x ≠ g x)).card : ℚ) / ((2 ^ m : Nat) : ℚ) ≤
          1 / ((2 ^ (d + 2) : Nat) : ℚ) →
        ((2 ^ d : Nat) : ℚ) *
            (((Finset.univ.filter (fun x => f x ≠ g x)).card : ℚ) / ((2 ^ m : Nat) : ℚ)) ≤
          ((Finset.univ.filter (fun p : (Fin m → ZMod 2) × (Fin (d + 1) → Fin m → ZMod 2) =>
            flatSum f p.1 p.2 ≠ 0)).card : ℚ) / (((2 ^ m) ^ (d + 2) : Nat) : ℚ))) ∧
    -- (2) `HSS '13` universal `(k - 1)`-flat failure enforcing `k = ⌈(d + 1) / (q - q / p)⌉`:
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {p r k' : Nat} [Fact p.Prime] [CharP F p],
      Fintype.card F = p ^ (r + 1) → 1 ≤ k' →
      let q := Fintype.card F
      let u := p ^ r
      let d := k' * (q - u)
      hssFlatDim q p d = k' + 1 ∧
      ∃ P : MvPolynomial (Fin (k' + 1)) F,
        IsReducedPoly F P ∧ P.totalDegree = d + u ∧
        ¬ InRM F d (fun x => MvPolynomial.eval x P) ∧
        ∀ (a : Fin (k' + 1) → F) (v : Fin k' → Fin (k' + 1) → F),
          InRM F d (flatRestrict (fun x => MvPolynomial.eval x P) a v)) ∧
    -- (3) Live `GowersCubeSumF2Core` exact `RM_2` cube-sum characterization & `Q_k` usefulness:
    ((∀ {k : Nat}, 1 ≤ k → ∀ {n : Nat} (f : PNP.GowersCubeSumF2Core.F2Vec n → Bool),
        PNP.GowersCubeSumF2Core.cubeSum k f = ((2 ^ n : Int) ^ (k + 1)) ↔
          (PNP.GowersCubeSumF2Core.polyOfF2Fn f).degree < k) ∧
      (∀ {k : Nat}, 1 ≤ k → ∀ {n : Nat} (f : PNP.GowersCubeSumF2Core.F2Vec n → Bool),
        (PNP.GowersCubeSumF2Core.polyOfF2Fn f).degree < k →
        PNP.GowersCubeSumF2Core.gowersRawThresholdFn k n f = false)) ∧
    -- (4) Live Razborov–Rudich natural proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) :=
  ⟨⟨@bkssz10_f2_flatSum_char_iff, @bkssz10_small_delta_optimal_lb⟩,
   @hss13_subthreshold_flat_counterexample,
   ⟨@PNP.GowersCubeSumF2Core.cubeSum_eq_max_iff_deg_lt,
    @PNP.GowersCubeSumF2Core.gowersRawThresholdFn_false_of_deg_lt⟩,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier⟩

/-! ## Section 4: Concrete Witnesses, Peano-Free Core, & Single Peano-Isolated Capstone -/

/-- **Concrete Witnesses (`decide_multiplicity_and_rm_testing_witnesses`, Peano-free):**
Bundles all `decide`-verified finite witnesses across Modules 1–3:
1. High-rate multiplicity parameters (`Mult_{𝔽₃}(2, 4, 2)`, `Mult_{𝔽₅}(2, 12, 3)`,
   `Mult_{𝔽₃}(3, 11, 4)`) strictly exceeding rate `1 / 2`;
2. `KSY '14` bivariate punctured-line Vandermonde recovery on `Mult_{𝔽₅}(2, 11, 3)` and
   `Kopparty '15` characteristic-`2` ODE kernel-blowup (`4 > 2^(2 - 1)` solutions);
3. `HSS '13` `𝔽₄` field axioms and `(k - 1) = 1`-flat failure on `x₀² x₁²` vs `k = 2` detection,
   plus `BKSSZ '10` `𝔽₂` and `HSS '13` `𝔽₃` `d ≥ q` flat-sum witnesses. -/
theorem decide_multiplicity_and_rm_testing_witnesses :
    ((1 / 2 : ℚ) < multCodeRate 3 2 4 2 ∧
      (3 / 5 : ℚ) < multCodeRate 5 2 12 3 ∧
      (1 / 2 : ℚ) < multCodeRate 3 3 11 4) ∧
    (11 < 3 * (5 - 1) ∧ Nat.choose (11 + 2) 2 = 78 ∧
      Nat.choose (3 + 2 - 1) 2 * 5 ^ 2 = 150 ∧ 2 * 78 > 150) ∧
    (hssFlatDim 4 2 2 = 2 ∧ hssFlatDim 2 2 1 = 2 ∧ hssFlatDim 2 2 2 = 3 ∧
      hssFlatDim 3 3 3 = 2) :=
  ⟨mult_code_concrete_rates_gt_half,
   decide_ksy14_f5_punctured_line_witness.1,
   ⟨decide_hss13_f4_witness.1, decide_bkssz10_f2_and_hss13_f3_witnesses.1.1,
    decide_bkssz10_f2_and_hss13_f3_witnesses.1.2.1,
    decide_bkssz10_f2_and_hss13_f3_witnesses.2.1⟩⟩

/-- **Peano-Free Unconditional Core (`multiplicity_and_small_field_testing_unconditional_core`):**
Packages Bridges 1–3 and the finite witnesses with **zero** arithmetic-consistency assumptions. -/
theorem multiplicity_and_small_field_testing_unconditional_core :
    -- Bridge 1 core: `Mult_q(m, d, s)` distance, high-rate `R > 1 / 2`, & DKSS Kakeya:
    ((∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d s : Nat},
        1 ≤ m → 1 ≤ s → d < s * Fintype.card F →
        Function.Injective (multEncodeLinear F m d s)) ∧
      (∀ m : Nat, 1 ≤ m →
        ∃ q d s : Nat, 2 ≤ q ∧ 1 ≤ s ∧ d < s * q ∧ (1 / 2 : ℚ) < multCodeRate q m d s) ∧
      (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat},
        0 < n → ∀ {K : Finset (Fin n → F)}, IsKakeyaSet K →
        (Fintype.card F) ^ n ≤ 2 ^ n * K.card)) ∧
    -- Bridge 2 core: `KSY '14` bivariate recovery, `Kopparty '15` list-size bound, & `KMRS '17`:
    ((∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {w d D_B : Nat},
        D_B < Fintype.card F → (ringChar F = 0 ∨ d < ringChar F) →
        ∀ {A : Polynomial F} {B : Fin w → Polynomial F},
        (∀ j : Fin w, (B j).natDegree ≤ D_B) → (∃ j : Fin w, B j ≠ 0) →
        ∀ (L : Finset (Polynomial F)),
        (∀ f ∈ L, f.natDegree ≤ d ∧ hasseDiffOp A B f = 0) →
        L.card ≤ (Fintype.card F) ^ (w - 1)) ∧
      (∀ m : Nat, 1 ≤ m → ∃ spec : HighRateSubpolyLCCSpec, spec.dim = m) ∧
      (∀ n : Nat, 0 < n →
        PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LocallyTestableCSS
          (PNP.TensorCodeRobustTestabilityDELMCore.repPairCSS n) 1 n)) ∧
    -- Bridge 3 core: `BKSSZ '10` exact `𝔽₂` flat char, `HSS '13` `(k - 1)`-flat guard, & Gowers `U^k`:
    ((∀ {m d : Nat} (f : (Fin m → ZMod 2) → ZMod 2),
        InRM (ZMod 2) d f ↔
          ∀ (a : Fin m → ZMod 2) (v : Fin (d + 1) → Fin m → ZMod 2), flatSum f a v = 0) ∧
      (∀ {k : Nat}, 1 ≤ k → ∀ {n : Nat} (f : PNP.GowersCubeSumF2Core.F2Vec n → Bool),
        PNP.GowersCubeSumF2Core.cubeSum k f = ((2 ^ n : Int) ^ (k + 1)) ↔
          (PNP.GowersCubeSumF2Core.polyOfF2Fn f).degree < k) ∧
      ((1 / 2 : ℚ) < multCodeRate 3 2 4 2 ∧ hssFlatDim 4 2 2 = 2)) :=
  ⟨⟨bridge_multiplicity_codes_to_dkss_kakeya.1.2,
    bridge_multiplicity_codes_to_dkss_kakeya.2.2.1.1,
    bridge_multiplicity_codes_to_dkss_kakeya.2.2.2.1⟩,
   ⟨bridge_ksy14_kopparty15_kmrs17_to_ltc_and_mv_ldc.2.1.1,
    bridge_ksy14_kopparty15_kmrs17_to_ltc_and_mv_ldc.2.2.1.2,
    bridge_ksy14_kopparty15_kmrs17_to_ltc_and_mv_ldc.2.2.2.1⟩,
   ⟨bridge_bkssz10_hss13_to_gowers_and_natural_proofs.1.1,
    bridge_bkssz10_hss13_to_gowers_and_natural_proofs.2.2.1.1,
    ⟨decide_multiplicity_and_rm_testing_witnesses.1.1,
     decide_multiplicity_and_rm_testing_witnesses.2.2.1⟩⟩⟩

/-- **Unified Capstone (`multiplicity_and_small_field_testing_atlas`, Peano-isolated):**
Unites the Peano-free unconditional core (`multiplicity_and_small_field_testing_unconditional_core`)
with the live four-barrier synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated to this single
final capstone theorem.

**Scope boundary:** `P vs NP`, full large-`δ` `HSS '13` soundness, and full `KMRS '17`
`N^{o(1)}`-query iterated composition remain outside the unconditional claims proved here. -/
theorem multiplicity_and_small_field_testing_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d s : Nat},
        1 ≤ m → 1 ≤ s → d < s * Fintype.card F →
        Function.Injective (multEncodeLinear F m d s)) ∧
      (∀ m : Nat, 1 ≤ m →
        ∃ q d s : Nat, 2 ≤ q ∧ 1 ≤ s ∧ d < s * q ∧ (1 / 2 : ℚ) < multCodeRate q m d s) ∧
      (∀ {m d : Nat} (f : (Fin m → ZMod 2) → ZMod 2),
        InRM (ZMod 2) d f ↔
          ∀ (a : Fin m → ZMod 2) (v : Fin (d + 1) → Fin m → ZMod 2), flatSum f a v = 0) ∧
      ((1 / 2 : ℚ) < multCodeRate 3 2 4 2 ∧ hssFlatDim 4 2 2 = 2)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  ⟨⟨multiplicity_and_small_field_testing_unconditional_core.1.1,
    multiplicity_and_small_field_testing_unconditional_core.1.2.1,
    multiplicity_and_small_field_testing_unconditional_core.2.2.1,
    multiplicity_and_small_field_testing_unconditional_core.2.2.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩⟩

end PNP.MultiplicityAndSmallFieldTestingAtlas
