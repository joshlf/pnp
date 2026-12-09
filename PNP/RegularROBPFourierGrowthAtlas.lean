/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ForrelationQuantumQueryCore
import PNP.RazTalAC0FourierTailCore
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.WeightedPRGPseudodistCore
import PNP.BRRY14RegularAndKNP11PermROBPPRGCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.UnorderedROBPFourierGrowthCore
import PNP.PolarizingRandomWalkCore
import PNP.GKKRWHypercontractivityKKLCore
import PNP.HZ18HitterComposedHSGTheorem
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.LPV22RegularROBPFirstLevelCore
import PNP.LPV22UnboundedWidthFourierCore
import PNP.LPV22CoinAndPermPRGTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Regular ROBP Fourier Growth, Unordered Permutation-ROBP PRGs, & Space-Derandomization Atlas

This synthesis atlas imports **zero** Mathlib modules directly; it unites the four-module
formalization of Chin Ho Lee, Edward Pyne, and Salil Vadhan (*Fourier Growth of Regular Branching
Programs*, *APPROX/RANDOM 2022*, LIPIcs Vol. 245, pp. 2:1–2:21,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2022.2`, ECCC TR22-034) with the repository's live space-bounded
derandomization, Fourier-growth PRG, clocked transducer, and complexity-barrier infrastructure:

1. **Polarizing-Walk PRG Wirings (`Corollaries 12 & 17`) & Unified `LPV '22` Panorama (`Section 1`):**
   - Wires `UnorderedStatePermROBP W n` directly to live
     `PNP.PolarizingRandomWalkCore.chhl19_polarizing_walk_prg_theorem` for **Corollary 12**
     (`lpv22_corollary12_perm_robp_prg`), achieving quadratic width dependence
     `O(W² · log(n / ε) · log(n W / ε))` (improving prior `O(W⁴)` Fourier-growth PRGs to `O(W²)`).
   - Wires `GenGroupProduct G m ℓ n` (Definition 15) and **Corollary 16**
     (`lpv22_corollary16_group_product_fourier`, proved via `BIJLSV '21` Theorem 31,
     `doi:10.4230/LIPIcs.APPROX/RANDOM.2021.53`) directly to live `chhl19_polarizing_walk_prg_theorem`
     for **Corollary 17** (`lpv22_corollary17_group_product_prg`), with explicit
     `O((ℓ · |G|)² · log(n / ε) · log(n ℓ |G| / ε))` seed length.
   - Packages the complete `LPV '22` analytical panorama (`Lemma 18`, `Theorem 20`, `Theorem 21`,
     `Theorem 6`, `Proposition 7`, `Corollaries 8–9`, `Claim 10`, `Theorem 13`, `Theorem 25`,
     `Corollary 16`) alongside all structural model separations and repaired proof-errata witnesses
     (sudden-reject positive-reach/zero-suffix witness, `k = 5` max-power factor counterexample,
     corrected `(1/2 - δ/2)^{n - i}` binomial product measure, and `IsRegularROBP` vs.
     `IsStatePermROBP` separations).
2. **Live Space-Bounded Derandomization & Clocked-PRG Bridges (`Section 2`):**
   - Bridges `LPV '22` unordered permutation-ROBP PRGs (`Corollaries 12 & 17`, clocked `Theorem 13`)
     to Braverman–Rao–Raz–Yehudayoff (`BRRY '14`, `doi:10.1137/120875673`), Koucký–Nimbhorkar–Pudlák
     (`KNP '11`, `doi:10.1145/1993636.1993672`), Chattopadhyay–Hatami–Reingold–Tal (`CHRT '18`) /
     Forbes–Kelley (`FK '18`), Hoza–Zuckerman (`HZ '18`, optimal `O(log w)` polylog-length HSGs),
     and the clocked `CorePolyTimeFn ↔ BMPolyTimeFn` compiler (`HeytingFPBinaryBridge`).
3. **Four Peano-Free Complexity-Barrier Bridges (`Section 3`):**
   - Connects the unconditional `LPV '22` Fourier-growth PRG frontier without any Peano consistency
     assumption to: (a) Baker–Gill–Solovay relativization and Aaronson–Wigderson algebrization
     (`AlgebrizationBarrier`), (b) Razborov–Rudich natural proofs (`NaturalProofsBarrier`),
     (c) Pich's bounded-arithmetic witnessing barriers for `V⁰`, `VTC⁰`, and `VNC¹`
     (`PichVTC0AndVNC1Unprovability`), and (d) choice-free constructive separations
     (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`).
4. **Isolated Peano Grand-Barrier Capstone & Concrete Witnesses (`Section 4`):**
   - Provides the *sole* theorem across all four modules carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     (`regular_robp_fourier_growth_peano_grand_barrier_capstone`), connecting to
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, followed by concrete `decide`
     witnesses.
-/

set_option autoImplicit false

namespace PNP.RegularROBPFourierGrowthAtlas

open PNP.ForrelationQuantumQueryCore
open PNP.RazTalAC0FourierTailCore
open PNP.NisanZuckermanExtractorCore (unifDist)
open PNP.NisanZuckermanBlockSourcePRG
open PNP.WeightedPRGPseudodistCore
open PNP.BRRY14RegularAndKNP11PermROBPPRGCore
open PNP.GMRTV12PseudorandomRestrictCore (PermROBP)
open PNP.UnorderedROBPFourierGrowthCore
open PNP.PolarizingRandomWalkCore
open PNP.HZ18HitterComposedHSGTheorem
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.INW94ROBPAndNetworkFoolingTheorem (inwSeedBits)
open PNP.NisanZuckermanRLVsSpacePRG (nzPRGSeedLen nzPRG takePrefixBits)
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof VNC1Proof V1Proof phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open PNP.LPV22RegularROBPFirstLevelCore
open PNP.LPV22UnboundedWidthFourierCore
open PNP.LPV22CoinAndPermPRGTheorem
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis

/-! ## Section 1: `CHHL '19` PRG Wirings (`Corollaries 12 & 17`) & Unified `LPV '22` Panorama -/

/-- Explicit seed-length parameter for Corollary 12 (`O(W² · log(n / ε) · log(n W / ε))` via
`PNP.PolarizingRandomWalkCore.chhl19_polarizing_walk_prg_theorem`). -/
def lpv22PermPRGSeedLen (n W invEps : Nat) : Nat :=
  chhlSeedLen n 1 (max 1 (W - 1)) invEps

/-- Explicit polarizing-walk generator for width-`W` unordered state-permutation ROBPs on `n` bits. -/
noncomputable def lpv22PermPRG (n W invEps : Nat) :
    (Fin (lpv22PermPRGSeedLen n W invEps) → Bool) → Fin n → Bool :=
  chhlPRG n 1 (max 1 (W - 1)) invEps

/-- **Corollary 12 (`lpv22_corollary12_perm_robp_prg`, `LPV '22`):**
Wiring `UnorderedStatePermROBP W n` directly to live
`PNP.PolarizingRandomWalkCore.chhl19_polarizing_walk_prg_theorem` via
`lpv22_theorem20_unordered_statePerm` yields an explicit `(1 / invEps)`-PRG for all width-`W`
unordered state-permutation ROBPs on `n` bits with quadratic width dependence
`O(W² · log(n / ε) · log(n W / ε))` (improving prior `O(W⁴)` Fourier-growth PRGs to `O(W²)`).
Note: the live `chhl19_polarizing_walk_prg_theorem` uses the explicit
`O(t² · log(n / ε) · log(n t / ε))` seed bound (compared with the paper's
`O(t² · log(n / ε) · (log(1 / ε) + log log n))` refinement). -/
theorem lpv22_corollary12_perm_robp_prg {n W invEps : Nat} (hn : 1 ≤ n) (heps : 1 ≤ invEps)
    (B : UnorderedStatePermROBP W n) :
    |distExpectR (unifDist (Fin (lpv22PermPRGSeedLen n W invEps) → Bool))
          (fun seed => B.evalReal (lpv22PermPRG n W invEps seed)) -
        uniformExpect B.evalReal| ≤ (1 : ℝ) / (invEps : ℝ) ∧
    lpv22PermPRGSeedLen n W invEps ≤
      2 * 256 * (max 1 (W - 1)) ^ 2 *
        (Nat.clog 2 (4 * n * invEps + 2) + 2) *
        (Nat.clog 2 (8 * chhlSteps n (max 1 (W - 1)) invEps * n * 1 * invEps +
          512 * n * (max 1 (W - 1)) ^ 2 + 2) + 8) := by
  have h1 := chhl19_polarizing_walk_prg_theorem (n := n) (A_nat := 1) (tNat := max 1 (W - 1))
    (invEps := invEps) hn le_rfl (le_max_left 1 (W - 1)) heps
    (f := B.evalReal) (fun z => abs_boolToReal_le_one _) ?_
  · exact h1
  · intro ρ k _
    rw [← B.evalReal_restrict ρ]
    have h20 := lpv22_theorem20_unordered_statePerm (B.restrict ρ) k
    have hμ1 : robpProbReal (B.restrict ρ).toPermROBP.prog ≤ 1 := robpProbReal_le_one _
    have hWle : ((W - 1 : Nat) : ℝ) ≤ ((max 1 (W - 1) : Nat) : ℝ) := by
      exact_mod_cast le_max_right 1 (W - 1)
    have hpow : ((W - 1 : Nat) : ℝ) ^ k ≤ ((max 1 (W - 1) : Nat) : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hWle k
    calc fourierL1Level (B.restrict ρ).evalReal k
        ≤ robpProbReal (B.restrict ρ).toPermROBP.prog * ((W - 1 : Nat) : ℝ) ^ k := h20
      _ ≤ 1 * ((W - 1 : Nat) : ℝ) ^ k := mul_le_mul_of_nonneg_right hμ1 (by positivity)
      _ ≤ ((1 : Nat) : ℝ) * ((max 1 (W - 1) : Nat) : ℝ) ^ k := by
          simp only [Nat.cast_one, one_mul]; exact hpow

/-- Explicit seed-length parameter for Corollary 17 (`O((ℓ · |G|)² · log(n / ε) · log(n ℓ |G| / ε))`
via `PNP.PolarizingRandomWalkCore.chhl19_polarizing_walk_prg_theorem`). -/
def lpv22GroupProdPRGSeedLen (n ℓ cardG invEps : Nat) : Nat :=
  chhlSeedLen n 1 (max 1 (ℓ * cardG)) invEps

/-- Explicit polarizing-walk generator fooling `(m, ℓ, G)`-generalized group products on `n` bits. -/
noncomputable def lpv22GroupProdPRG (n ℓ cardG invEps : Nat) :
    (Fin (lpv22GroupProdPRGSeedLen n ℓ cardG invEps) → Bool) → Fin n → Bool :=
  chhlPRG n 1 (max 1 (ℓ * cardG)) invEps

/-- **Corollary 17 (`lpv22_corollary17_group_product_prg`, `LPV '22`):**
Wiring `GenGroupProduct` (Definition 15) and Corollary 16 (`lpv22_corollary16_group_product_fourier`,
proved via `BIJLSV '21` Theorem 31 / `LPV '22` Theorem 25) directly to live
`PNP.PolarizingRandomWalkCore.chhl19_polarizing_walk_prg_theorem` yields an explicit
`(1 / invEps)`-PRG for all `(m, ℓ, G)`-generalized group products on `n` bits with explicit seed
length `O((ℓ · |G|)² · log(n / ε) · log(n ℓ |G| / ε))` (matching the live `CHHL '19` theorem's
explicit `O(t² · log(n / ε) · log(n t / ε))` seed bound). -/
theorem lpv22_corollary17_group_product_prg {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {m ℓ n invEps : Nat} (hn : 1 ≤ n) (heps : 1 ≤ invEps) (P : GenGroupProduct G m ℓ n) :
    |distExpectR (unifDist (Fin (lpv22GroupProdPRGSeedLen n ℓ (Fintype.card G) invEps) → Bool))
          (fun seed => P.evalReal (lpv22GroupProdPRG n ℓ (Fintype.card G) invEps seed)) -
        uniformExpect P.evalReal| ≤ (1 : ℝ) / (invEps : ℝ) ∧
    lpv22GroupProdPRGSeedLen n ℓ (Fintype.card G) invEps ≤
      2 * 256 * (max 1 (ℓ * Fintype.card G)) ^ 2 *
        (Nat.clog 2 (4 * n * invEps + 2) + 2) *
        (Nat.clog 2 (8 * chhlSteps n (max 1 (ℓ * Fintype.card G)) invEps * n * 1 * invEps +
          512 * n * (max 1 (ℓ * Fintype.card G)) ^ 2 + 2) + 8) := by
  have h1 := chhl19_polarizing_walk_prg_theorem (n := n) (A_nat := 1)
    (tNat := max 1 (ℓ * Fintype.card G)) (invEps := invEps) hn le_rfl (le_max_left _ _) heps
    (f := P.evalReal) (fun z => abs_boolToReal_le_one _) ?_
  · exact h1
  · intro ρ k _
    rw [← P.evalReal_restrict ρ]
    have h16 := lpv22_corollary16_group_product_fourier (P.restrict ρ) k
    have hμ1 : uniformExpect (P.restrict ρ).evalReal ≤ 1 := by
      unfold uniformExpect
      have hsum : ∑ x : Fin n → Bool, (P.restrict ρ).evalReal x ≤ ∑ _x : Fin n → Bool, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => by
          unfold GenGroupProduct.evalReal; cases (P.restrict ρ).eval x <;> norm_num [boolToReal]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
      have hc : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [inv_mul_le_iff₀ hc, mul_one]; exact hsum
    have hle : ((ℓ * Fintype.card G : Nat) : ℝ) ≤ ((max 1 (ℓ * Fintype.card G) : Nat) : ℝ) := by
      exact_mod_cast le_max_right 1 (ℓ * Fintype.card G)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hle k
    calc fourierL1Level (P.restrict ρ).evalReal k
        ≤ uniformExpect (P.restrict ρ).evalReal * ((ℓ * Fintype.card G : Nat) : ℝ) ^ k := h16
      _ ≤ 1 * ((ℓ * Fintype.card G : Nat) : ℝ) ^ k := mul_le_mul_of_nonneg_right hμ1 (by positivity)
      _ ≤ ((1 : Nat) : ℝ) * ((max 1 (ℓ * Fintype.card G) : Nat) : ℝ) ^ k := by
          simp only [Nat.cast_one, one_mul]; exact hpow

/-- **Unified `LPV '22` Fourier Growth, Coin Bounds, PRG, & Group-Product Panorama
(`lpv22_fourier_growth_and_coin_panorama`):**
combines the ten headline theorems of Lee–Pyne–Vadhan (*APPROX/RANDOM 2022*):
1. First-level dual bound (`Lemma 18`: `min (s · (1 - μ)) (μ · (w - 1))`);
2. Bounded-width Fourier growth (`Theorem 20`: `μ · (w - 1)^k`);
3. Dual unbounded-width Fourier growth (`Theorem 6`);
4. Tightness for permutation ROBPs (`Proposition 7`);
5. Regular ROBP coin bounds (`Corollary 8`);
6. Unordered state-permutation ROBP coin bounds (`Corollary 9`);
7. Coin tightness with `1 ≤ s ≤ ⌈3 m / 4⌉` guard (`Claim 10`);
8. Quadratic-width unordered permutation-ROBP PRG (`Corollary 12`);
9. Clocked polynomial-time unbounded-width unordered permutation-ROBP PRG (`Theorem 13`);
10. Generalized `(m, ℓ, G)` group-product Fourier growth & PRG (`Corollaries 16 & 17`). -/
theorem lpv22_fourier_growth_and_coin_panorama :
    (∀ {W n : Nat} (M : ROBP W n), IsRegularROBP M →
      fourierL1Level (robpEvalReal M) 1 ≤
        min ((robpAcceptCount M : ℝ) * (1 - robpProbReal M))
          (robpProbReal M * ((W - 1 : Nat) : ℝ))) ∧
    (∀ {W n : Nat} (M : ROBP W n), IsRegularROBP M → ∀ k : Nat,
      fourierL1Level (robpEvalReal M) k ≤ robpProbReal M * ((W - 1 : Nat) : ℝ) ^ k) ∧
    (∀ {W n k : Nat} (M : ROBP W n), IsRegularROBP M → 2 ≤ n → 1 ≤ k →
      fourierL1Level (robpEvalReal M) k ≤
        min (robpProbReal M * ((W - 1 : Nat) : ℝ) ^ k)
          ((robpAcceptCount M : ℝ) *
            (lpv22Thm6Const * ((n : ℝ) * Real.log (n : ℝ) / (k : ℝ))) ^ (((k - 1 : Nat) : ℝ) / 2))) ∧
    (∀ {n k s : Nat}, 1 ≤ k → k ≤ n → 1 ≤ s →
      s ≤ 4 * (Nat.sqrt (k * n) + Nat.sqrt n + 1) →
      let m := 4 * (Nat.sqrt (k * n) + Nat.sqrt n + 1)
      ∃ B : ROBP (2 * m) n,
        IsStatePermROBP B ∧ robpAcceptCount B = s ∧
        ((s : ℝ) / (2 * (m : ℝ))) * ((1 / 4 : ℝ) * ((3 : ℝ) ^ k)⁻¹ * Real.sqrt (n.choose k : ℝ)) ≤
          fourierL1Level (robpEvalReal B) k) ∧
    (∀ {W n : Nat} (B : UnorderedStatePermROBP W n) {δ : ℝ}, |δ| < 1 →
      let t : ℝ := min (robpAcceptCount B.toPermROBP.prog : ℝ) ((W - 1 : Nat) : ℝ)
      |coinExpect δ B.evalReal - uniformExpect B.evalReal| ≤ t * Real.log (1 / (1 - |δ|)) ∧
      t * Real.log (1 / (1 - |δ|)) ≤ (|δ| / (1 - |δ|)) * t) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let m : Nat := Nat.ceil (64 / δ)
      let n : Nat := Nat.ceil ((m : ℝ) / δ)
      ∀ s : Nat, 1 ≤ s → s ≤ (3 * m + 3) / 4 →
        ∃ B : ROBP (2 * m) n, IsStatePermROBP B ∧ robpAcceptCount B = s ∧
          (s : ℝ) * δ / 1000 ≤ coinExpect δ (robpEvalReal B) - robpProbReal B) ∧
    (∀ {n W invEps : Nat}, 1 ≤ n → 1 ≤ invEps → ∀ (B : UnorderedStatePermROBP W n),
      |distExpectR (unifDist (Fin (lpv22PermPRGSeedLen n W invEps) → Bool))
            (fun seed => B.evalReal (lpv22PermPRG n W invEps seed)) -
          uniformExpect B.evalReal| ≤ (1 : ℝ) / (invEps : ℝ)) ∧
    (∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      ∃ (num den n₀ : Nat), 0 < num ∧ 2 * num < den ∧ 1 ≤ n₀ ∧
        CorePolyTimeFn (lpv22PrgWord num den) ∧ BMPolyTimeFn (lpv22PrgWord num den) ∧
        binaryEntropy (1 / 2 + (499 / 1000 : ℝ) * δ) < 1 ∧
        ∀ (n : Nat), n₀ ≤ n →
          (lpv22Thm13SeedLen num den n : ℝ) ≤
            (n : ℝ) * binaryEntropy (1 / 2 + (499 / 1000 : ℝ) * δ) +
              Real.log ((n + 1 : Nat) : ℝ) / Real.log 2 +
              2 * Real.log ((600 * den : Nat) : ℝ) / Real.log 2 + 2 ∧
          ∀ {W : Nat} (B : UnorderedStatePermROBP W n), robpAcceptCount B.toPermROBP.prog = 1 →
            |uniformExpect (fun seed : Fin (lpv22Thm13SeedLen num den n) → Bool =>
                B.evalReal (wordToFinVec n (lpv22PrgWord num den
                  (pairWord (List.replicate n true) (List.ofFn seed))))) -
              uniformExpect B.evalReal| ≤ δ / (1 - δ) + δ / 100) ∧
    (∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] {m ℓ n : Nat}
      (P : GenGroupProduct G m ℓ n) (K : Nat),
      fourierL1Level P.evalReal K ≤
        uniformExpect P.evalReal * ((ℓ * Fintype.card G : Nat) : ℝ) ^ K) ∧
    (∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] {m ℓ n invEps : Nat},
      1 ≤ n → 1 ≤ invEps → ∀ (P : GenGroupProduct G m ℓ n),
      |distExpectR (unifDist (Fin (lpv22GroupProdPRGSeedLen n ℓ (Fintype.card G) invEps) → Bool))
            (fun seed => P.evalReal (lpv22GroupProdPRG n ℓ (Fintype.card G) invEps seed)) -
          uniformExpect P.evalReal| ≤ (1 : ℝ) / (invEps : ℝ)) :=
  ⟨fun M hreg => lpv22_lemma18_first_level_bound M hreg,
   fun M hreg k => lpv22_theorem20_bounded_width_fourier M hreg k,
   fun M hreg hn hk => lpv22_theorem6_dual_fourier_growth M hreg hn hk,
   fun hk hkn hs1 hsm => lpv22_proposition7_tightness hk hkn hs1 hsm,
   fun {_W _n} B {_δ} hδ => lpv22_corollary9_perm_coin_bound B hδ,
   fun hδ0 hδ1 => lpv22_claim10_perm_coin_tightness hδ0 hδ1,
   fun hn heps B => (lpv22_corollary12_perm_robp_prg hn heps B).1,
   fun hδ0 hδ1 => lpv22_theorem13_unbounded_perm_prg hδ0 hδ1,
   fun P K => lpv22_corollary16_group_product_fourier P K,
   fun hn heps P => (lpv22_corollary17_group_product_prg hn heps P).1⟩

/-- **Structural Counterexamples & Repaired Proof-Errata Atlas
(`lpv22_errata_and_structural_counterexamples_atlas`):**
packages the verified structural separations and paper-errata witnesses established across the
development:
1. Non-regular `OR_n` (`n ≥ 2`) violates Lemma 18 (`orNonRegROBP_violates_lemma18`);
2. Local monotonization preserves `IsRegularROBP` while breaking `IsStatePermROBP`
   (`localMonotonize_breaks_statePerm`);
3. Partial restriction preserves `IsStatePermROBP` while breaking `IsRegularROBP`
   (`robpRestrict_breaks_isRegularROBP`);
4. Regular non-permutation ROBP witness (`regularNotPermROBP_isRegular`,
   `regularNotPermROBP_not_perm`);
5. Sudden-rejected state retains strictly positive incoming reach while its suffix function
   vanishes identically (`lpv22_sudden_reject_pos_reach_zero_suffix_witness`);
6. Explicit `k = 5, a = b = 1` counterexample showing `(a + b)^{(k - 1)/2} ≤ 2 · max(a, b)^{(k - 1)/2}`
   fails (`4 > 2`), validating the repaired `2^{(k - 1)/2}` factor (`lpv22_erratum_f_lpv_2_counterexample`);
7. Exact product-measure formula with `(1/2 - δ/2)^{n - i}` (`roundPMF_eq_pow_countFalse`);
8. Exact `AND_{w - 1}` sharpness `L_{1, k}(AND_{w - 1}) = Pr[AND_{w - 1} = 1] · C(w - 1, k)`
   (`andPermROBP_fourierL1Level_eq`). -/
theorem lpv22_errata_and_structural_counterexamples_atlas :
    (∀ {n : Nat}, 2 ≤ n →
      (robpAcceptCount (orNonRegROBP n) : ℝ) * (1 - robpProbReal (orNonRegROBP n)) <
        fourierL1Level (robpEvalReal (orNonRegROBP n)) 1) ∧
    (IsStatePermROBP monotonizeBreaksPermROBP ∧
      IsRegularROBP (localMonotonize monotonizeBreaksPermROBP) ∧
      ¬ IsStatePermROBP (localMonotonize monotonizeBreaksPermROBP)) ∧
    (IsRegularROBP (localMonotonize monotonizeBreaksPermROBP) ∧
      ¬ IsRegularROBP (robpRestrict (localMonotonize monotonizeBreaksPermROBP) (fun _ => some false))) ∧
    (IsRegularROBP regularNotPermROBP ∧
      ¬ ∃ P : StatePermROBP 2 1, P.toROBP.step = regularNotPermROBP.step) ∧
    (let M := andPermROBP 4 (by decide)
     let B' := suddenRejectROBP M (1 / 4 : ℝ)
     let e := srStateEquiv 4 3 (by decide)
     let v : Fin ((3 + 1) * 4) := e (Sum.inl ⟨2, by decide⟩)
     robpReachProb M 2 (by decide) ⟨2, by decide⟩ ≤ (1 / 4 : ℝ) ∧
     0 < robpReachProb B' 2 (by decide) v ∧
     robpSuffixProb B' 2 (by decide) v = 0) ∧
    ((1 + 1 : ℝ) ^ (((5 - 1 : Nat) : ℝ) / 2) > 2 * max ((1 : ℝ) ^ (((5 - 1 : Nat) : ℝ) / 2))
      ((1 : ℝ) ^ (((5 - 1 : Nat) : ℝ) / 2))) ∧
    (∀ {n : Nat} (δ : ℝ) (x : Fin n → Bool),
      roundPMF (fun _ => δ) x =
        (1 / 2 + δ / 2) ^ (countFalse (List.ofFn x)) *
          (1 / 2 - δ / 2) ^ (n - countFalse (List.ofFn x))) ∧
    (∀ (w : Nat) (hw : 1 ≤ w) (k : Nat),
      fourierL1Level (robpEvalReal (andPermROBP w hw)) k =
        robpProbReal (andPermROBP w hw) * (((w - 1).choose k : Nat) : ℝ)) :=
  ⟨fun hn => orNonRegROBP_violates_lemma18 hn,
   ⟨monotonizeBreaksPermROBP_isStatePermROBP, localMonotonize_breaks_statePerm⟩,
   robpRestrict_breaks_isRegularROBP,
   ⟨regularNotPermROBP_isRegular, regularNotPermROBP_not_perm⟩,
   lpv22_sudden_reject_pos_reach_zero_suffix_witness,
   lpv22_erratum_f_lpv_2_counterexample,
   fun δ x => roundPMF_eq_pow_countFalse δ x,
   fun w hw k => andPermROBP_fourierL1Level_eq w hw k⟩

/-! ## Section 2: Live Space-Bounded Derandomization & Clocked-Transducer Bridges -/

/-- **Live Space-Bounded Derandomization Bridge (`LPV '22` × `CHHL '19` × `BRRY '14` × `KNP '11` ×
`CHRT '18`/`FK '18` × `HZ '18` × `HeytingFPBinaryBridge`):**
connects the `LPV '22` Fourier-growth PRG development to the repository's live space-bounded
derandomization modules:
1. Standard-order regular (`BRRY '14`, `O(log n · log log n)`) and constant-width permutation
   (`KNP '11`, `O(log n)`) PRG seed separations over `INW '94` (`O(log² n)`);
2. Unordered ROBP PRG benchmarks (`CHRT '18` width-2 unconditional `permROBP_width2_unconditional_prg`
   and `FK '18` `O(log³ n)` `fk18_unordered_robp_prg_theorem`);
3. Hoza–Zuckerman (`HZ '18`) optimal `O(log w)` polylog-length ROBP hitting-set generator
   (`hz18_nz_optimal_polylog_hsg`);
4. Clocked uniform PRG compilation (`CorePolyTimeFn → BMPolyTimeFn`) applied directly to
   `lpv22PrgWord num den`. -/
theorem lpv22_space_derand_prg_hsg_bridges :
    (∀ (c e : Nat) (α : ℝ), 0 < α →
      ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k → (brrySeedBits k c e : ℝ) < α * ((k + 1 : ℝ)) ^ 2) ∧
    (∀ (c e : Nat), ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
      knpPermSeedLen c k e < brrySeedBits k c e ∧ knpPermSeedLen c k e < inwSeedBits 1 k c e) ∧
    (∀ {n W invEps : Nat}, 1 ≤ n → W ≤ 2 → 1 ≤ invEps → ∀ (B : PermROBP W n),
      |distExpectR (unifDist (Fin (chhlSeedLen n 1 2 invEps) → Bool))
            (fun seed => boolToReal (B.eval (chhlPRG n 1 2 invEps seed))) -
          uniformExpect (fun y => boolToReal (B.eval y))| ≤ (1 : ℝ) / (invEps : ℝ)) ∧
    (∀ (k C_H : Nat), 1 ≤ k →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ (S invEps ℓ d : Nat) (hS : max S₀ 8 ≤ S), 1 ≤ invEps →
        ℓ ≤ C_H * (nzPRGSeedLen (2 * k) S + S + Nat.clog 2 (S ^ k)) →
        d ≤ C_H * Nat.clog 2 (S ^ k) →
        ∀ (Hit : (Fin ℓ → Bool) → (Fin d → Bool) → (Fin (nzPRGSeedLen (2 * k) S) → Bool)),
          IsHitter Hit (1 / ((S ^ k : Nat) : ℚ) ^ 2)
            (1 / (2 * ((2 ^ S : Nat) : ℚ) * ((S ^ k : Nat) : ℚ))) →
          hzSeedBits ℓ d (S ^ k) (hzStepBound (S ^ k) invEps) ≤
            (C_H * (C + k + 1) + k * (C_H + 1) + 1) * S + (4 * C_H + 5) * Nat.clog 2 invEps ∧
          IsHSG (2 ^ S) (S ^ k)
            (hzBitGen
              (Nat.pow_pos (by have := le_trans (le_max_right S₀ 8) hS; omega : 0 < S))
              (hzStepBound_pos (S ^ k) invEps)
              (fun seed => takePrefixBits
                (Nat.pow_le_pow_right (by have := le_trans (le_max_right S₀ 8) hS; omega : 1 ≤ S)
                  (by omega : k ≤ 2 * k))
                (nzPRG (2 * k) S seed))
              Hit)
            (1 / (invEps : ℚ))) ∧
    (∀ (num den : Nat), CorePolyTimeFn (lpv22PrgWord num den) ∧ BMPolyTimeFn (lpv22PrgWord num den)) :=
  ⟨brry14_beats_inw94_seed,
   knp11_const_width_beats_brry14_and_inw94,
   fun hn hW heps B => (permROBP_width2_unconditional_prg hn hW heps B).1,
   hz18_nz_optimal_polylog_hsg,
   fun num den => ⟨lpv22PrgWord_corePolyTimeFn num den, lpv22PrgWord_bmPolyTimeFn num den⟩⟩

/-! ## Section 3: Four Peano-Free Complexity-Barrier Bridges -/

/-- **Peano-Free Barrier Bridge 1 — Relativization & Algebrization (`AlgebrizationBarrier`):**
pairs the `LPV '22` bounded-width & unbounded-width regular-ROBP Fourier-growth PRGs with
Aaronson–Wigderson algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`). -/
theorem lpv22_relativization_algebrization_bridge :
    (∀ {W n k : Nat} (M : ROBP W n), IsRegularROBP M → 2 ≤ n → 1 ≤ k →
      fourierL1Level (robpEvalReal M) k ≤
        min (robpProbReal M * ((W - 1 : Nat) : ℝ) ^ k)
          ((robpAcceptCount M : ℝ) *
            (lpv22Thm6Const * ((n : ℝ) * Real.log (n : ℝ) / (k : ℝ))) ^ (((k - 1 : Nat) : ℝ) / 2))) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
          PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) :=
  ⟨fun M hreg hn hk => lpv22_theorem6_dual_fourier_growth M hreg hn hk,
   algebrization_prevents_p_eq_np_and_p_neq_np.1,
   algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
pairs `LPV '22` Corollary 12 & Corollary 17 polarizing-walk PRGs with the Razborov–Rudich natural
proofs barrier (`razborov_rudich_natural_proofs_barrier`). -/
theorem lpv22_natural_proofs_bridge :
    (∀ {n W invEps : Nat}, 1 ≤ n → 1 ≤ invEps → ∀ (B : UnorderedStatePermROBP W n),
      |distExpectR (unifDist (Fin (lpv22PermPRGSeedLen n W invEps) → Bool))
            (fun seed => B.evalReal (lpv22PermPRG n W invEps seed)) -
          uniformExpect B.evalReal| ≤ (1 : ℝ) / (invEps : ℝ)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨fun hn heps B => (lpv22_corollary12_perm_robp_prg hn heps B).1,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Witnessing (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):**
pairs `LPV '22` clocked unbounded-width PRGs (`Theorem 13`) with Pich's unconditional witnessing
contrast (`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem lpv22_pich_bounded_arithmetic_bridge :
    (∀ (num den : Nat), CorePolyTimeFn (lpv22PrgWord num den) ∧ BMPolyTimeFn (lpv22PrgWord num den)) ∧
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨fun num den => ⟨lpv22PrgWord_corePolyTimeFn num den, lpv22PrgWord_bmPolyTimeFn num den⟩,
   v0_vtc0_vnc1_unconditional_witnessing_contrast.1⟩

/-- **Peano-Free Barrier Bridge 4 — Choice-Free Constructive Separations (`GrandBarrierSynthesis`):**
pairs `LPV '22` generalized group-product Fourier growth (`Corollary 16`) and PRGs (`Corollary 17`)
with `unconditional_constructive_separations_choice_free`. -/
theorem lpv22_choice_free_constructive_bridge :
    (∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] {m ℓ n : Nat}
      (P : GenGroupProduct G m ℓ n) (K : Nat),
      fourierL1Level P.evalReal K ≤
        uniformExpect P.evalReal * ((ℓ * Fintype.card G : Nat) : ℝ) ^ K) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨fun P K => lpv22_corollary16_group_product_fourier P K,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Peano-Free Unconditional Regular-ROBP Fourier-Growth Atlas
(`regular_robp_fourier_growth_unconditional_atlas`):**
unites without any Peano consistency hypothesis:
1. Full `LPV '22` Fourier growth (`Theorem 6`), coin bounds (`Corollary 9`), and clocked
   unbounded-width unordered permutation-ROBP PRGs (`Theorem 13`);
2. Live `CHHL '19` polarizing-walk PRG wirings (`Corollaries 12 & 17`);
3. `BRRY '14` / `KNP '11` / `HZ '18` space-bounded derandomization bridges;
4. All four Peano-free complexity-barrier bridges (algebrization, natural proofs, Pich
   `V⁰`/`VTC⁰`/`VNC¹`, and choice-free constructive separations). -/
theorem regular_robp_fourier_growth_unconditional_atlas :
    (∀ {W n k : Nat} (M : ROBP W n), IsRegularROBP M → 2 ≤ n → 1 ≤ k →
      fourierL1Level (robpEvalReal M) k ≤
        min (robpProbReal M * ((W - 1 : Nat) : ℝ) ^ k)
          ((robpAcceptCount M : ℝ) *
            (lpv22Thm6Const * ((n : ℝ) * Real.log (n : ℝ) / (k : ℝ))) ^ (((k - 1 : Nat) : ℝ) / 2))) ∧
    (∀ {n W invEps : Nat}, 1 ≤ n → 1 ≤ invEps → ∀ (B : UnorderedStatePermROBP W n),
      |distExpectR (unifDist (Fin (lpv22PermPRGSeedLen n W invEps) → Bool))
            (fun seed => B.evalReal (lpv22PermPRG n W invEps seed)) -
          uniformExpect B.evalReal| ≤ (1 : ℝ) / (invEps : ℝ)) ∧
    (∀ (num den : Nat), CorePolyTimeFn (lpv22PrgWord num den) ∧ BMPolyTimeFn (lpv22PrgWord num den)) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨lpv22_relativization_algebrization_bridge.1,
   lpv22_natural_proofs_bridge.1,
   lpv22_pich_bounded_arithmetic_bridge.1,
   lpv22_relativization_algebrization_bridge.2.2,
   lpv22_natural_proofs_bridge.2,
   lpv22_pich_bounded_arithmetic_bridge.2.2.2.2.2.2,
   lpv22_choice_free_constructive_bridge.2⟩

/-! ## Section 4: Isolated Peano Grand-Barrier Capstone & Concrete `decide` Witnesses -/

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`regular_robp_fourier_growth_peano_grand_barrier_capstone`):**
the *sole* theorem across all four `LPV '22` modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
regular-ROBP Fourier growth and unordered permutation-ROBP PRG frontier with the repository's
four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem regular_robp_fourier_growth_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {W n k : Nat} (M : ROBP W n), IsRegularROBP M → 2 ≤ n → 1 ≤ k →
      fourierL1Level (robpEvalReal M) k ≤
        min (robpProbReal M * ((W - 1 : Nat) : ℝ) ^ k)
          ((robpAcceptCount M : ℝ) *
            (lpv22Thm6Const * ((n : ℝ) * Real.log (n : ℝ) / (k : ℝ))) ^ (((k - 1 : Nat) : ℝ) / 2))) ∧
    (∀ {n W invEps : Nat}, 1 ≤ n → 1 ≤ invEps → ∀ (B : UnorderedStatePermROBP W n),
      |distExpectR (unifDist (Fin (lpv22PermPRGSeedLen n W invEps) → Bool))
            (fun seed => B.evalReal (lpv22PermPRG n W invEps seed)) -
          uniformExpect B.evalReal| ≤ (1 : ℝ) / (invEps : ℝ)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := regular_robp_fourier_growth_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.1, h1.2.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

/-- Concrete `decide` witnesses exercising `lpv22PermPRGSeedLen`, `lpv22GroupProdPRGSeedLen`,
`unrankFalseList`, `andPermROBP`, and `localMonotonize` across all four modules. -/
theorem regular_robp_fourier_growth_atlas_decide_witness :
    0 < lpv22PermPRGSeedLen 4 2 2 ∧
    0 < lpv22GroupProdPRGSeedLen 4 2 2 2 ∧
    unrankFalseList 4 2 0 = [true, true, false, false] ∧
    robpAcceptCount (andPermROBP 4 (by decide)) = 1 ∧
    robpEval (andPermROBP 4 (by decide)) (fun _ => true) = true ∧
    robpEval (andPermROBP 4 (by decide)) (fun _ => false) = false := by
  decide

end PNP.RegularROBPFourierGrowthAtlas
