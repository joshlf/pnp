/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BB19DirectSumQueryAndCommCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Randomized Query Complexity Separation, Strong Direct Sum, & Barrier Atlas

This module is the master synthesis and Peano-free atlas uniting Eric Blais and Joshua Brody,
*Optimal Separation and Strong Direct Sum for Randomized Query Complexity* (*34th CCC*,
LIPIcs Vol. 137, pp. 29:1–29:17, 2019, `https://doi.org/10.4230/LIPIcs.CCC.2019.29`) with the
Göös–Pitassi–Watson randomized lifting theorem and the repository's complexity-theoretic barrier
hierarchy:

1. **Bounded-Error Query Separation (`PNP.BB19ResilientPtrSeparationCore`):**
   - `GapID` lower bound (`lemma7_gapID_lb`) across all even and odd `m ≥ 3` on `0 < ε ≤ 1 / 4`,
     plus the `ε → 1 / 2` `0 / 1`-query counterexample (`gapID_eps_near_half_counterexample`);
   - `BlueRed` and `PtrFcn` reductions (`lemma8_blueRed_ge_gapID`, `lemma9_ptrFcn_ge_blueRed`)
     and `Algorithm 1` (`lemma10_ptrFcn_ub`) with explicit `rows ℓ = none` guard and `j* ∈ S`;
   - Inline `𝔽₂` Gilbert–Varshamov `(5 d)`-resilient map (`theorem12_gv_resilient_code` via
     `2 * 3^{15} < 2^{25}`), resilient composition (`lemma13_resilient_comp_lb_avg`), and
     **Theorem 1** (`R_ε(EncFcn) ≥ R̄_ε(EncFcn) = Ω(R_{1/3}(EncFcn) · log(1/ε))`).
2. **Err+Abort Minimax & Expected-Query Strong Direct Sum (`PNP.BB19AbortMinimaxDirectSumCore`):**
   - **Proposition 14** (`proposition14_avg_to_abort`, `proposition14_abort_to_avg`), **Lemma 15**
     (`lemma15_abort_yao_minimax` including `δ = 0` and `ε = 0` boundary perturbation), **Lemma 16**
     (`lemma16_distributional_direct_sum`), **Theorem 2** (`theorem2_strong_direct_sum`:
     `R̄_{ε/k}(f) ≤ 81504000 · R̄_ε(f^k) / k`), and the Shaltiel distributional counterexample
     (`shaltiel_dist_direct_sum_counterexample`).
3. **Polymorphic GPW Lifting & `Corollaries 3–4` (`PNP.BB19DirectSumQueryAndCommCore`):**
   - Generic `[DecidableEq α] [Inhabited α]` plurality lifting (`gpw_bpp_lifting_poly_tight`),
     Drucker's bounded-error query direct sum (**Corollary 3**), and the uniform-gadget
     FKNN '95 communication direct sum (**Corollary 4**, single `M = 2^{24} · 144 · N^4`
     independent of `k` across `20 * k < 2 ^ ((log₂ N) ^ (1 / 3))`).
4. **Peano-Free Barriers & Isolated Peano Grand Capstone:**
   - Synthesizes relativization, Razborov–Rudich natural proofs, Aaronson–Wigderson
     algebrization, and Krajíček–Pich `V⁰`/`VTC⁰`/`VNC¹` unprovability Peano-free in
     `bb19_randomized_query_sep_and_direct_sum_peano_free_atlas`, and isolates
     `[FFL.Entailment.Consistent Peano]` strictly to the final theorem
     `bb19_and_four_barriers_grand_capstone`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomizedQuerySepAndDirectSumAtlas

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (liftedFn)
open PNP.RandomizedQueryAndCommCore (InputDist HasRandDTDepth HasDistDTDepth HasRandCCCost)
open PNP.GKPV12DenselyRegularAndHash (IsResilient)
open PNP.BB19ResilientPtrSeparationCore
  (HasGenRandDepth HasGenAvgRandQueries HasAvgRandDT gapID lemma7_gapID_lb
    gapID_eps_near_half_counterexample blueRed lemma8_blueRed_ge_gapID PtrCell ptrFcn
    lemma9_ptrFcn_ge_blueRed lemma10_ptrFcn_ub theorem12_gv_resilient_code
    lemma13_resilient_comp_lb_avg bb19SideLen bb19CodeBits bb19InputLen encFcn
    theorem1_bounded_error_separation)
open PNP.BB19AbortMinimaxDirectSumCore
  (HasAbortRandDepth HasAbortDistDepth proposition14_avg_to_abort proposition14_abort_to_avg
    lemma15_abort_yao_minimax vecFn flatVecDist lemma16_distributional_direct_sum
    theorem2_strong_direct_sum shaltiel_dist_direct_sum_counterexample)
open PNP.BB19DirectSumQueryAndCommCore
  (gpw_bpp_lifting_poly_tight corollary3_bb19_tight_query_direct_sum commVecFn
    two_pow_floor_cbrt_log_le_self bb19_uniform_M_fits_k corollary4_bb19_comm_direct_sum)

/-! ## Section 1: Peano-Free Blais–Brody Separation, Direct Sum, & Four-Barrier Atlas -/

section PeanoFreeAtlas

open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.CircuitClosureOracle (bstar)
open PNP.SelfReduciblePSPACE (bstarQBF evalQBF)
open PNP.OracleTapeMachine (evalCode)
open PNP.NaturalProofsBarrier
  (TruthTableProperty UsefulAgainstBitSize uniformHits LargeDensity
    ConstructiveProperty PRFEnsemble PRFSecure isFirstHardProp
    razborov_rudich_natural_proofs_barrier)
open PNP.AlgebrizationBarrier
  (IsPrimeModulus AlgQueryTree mleExt pairOracle disjPred PolyTower boolVec
    boolToZMod andBool orBool algExtOracle algFixOracle sepOracle sumcheckVerify
    honestSumcheckProver boolSupportCount allFieldPoints arithQBFRound arithFormula
    three_barriers_p_vs_np_synthesis algebrization_prevents_p_eq_np_and_p_neq_np)
open PNP.PichVTC0AndVNC1Unprovability
  (witnessedCircuitLBMatrix v0_vtc0_vnc1_unconditional_witnessing_contrast)
open PNP.SecondOrderBoundedArith
  (V0CalcProof VTC0Proof VNC1Proof V1Proof circuitEncLen phpSigmaB0Form BoolCircuitDAG InNC1)
open PNP.ThresholdAndNaturalProofsFrontier (InTC0)
open PNP.ParisWilkieAC0FregeIndependence
  (singleLen isParityPrefixForm)

/-- **Master Peano-Free Blais–Brody Query/Communication Separation, Direct Sum, & Barrier Atlas
(`bb19_randomized_query_sep_and_direct_sum_peano_free_atlas`):**
Unifies without any arithmetic consistency hypothesis:
1. **Bounded-Error Query Separation (`Theorem 1`, `Lemmas 7–13`, Inline GV):**
   `encFcn` lower/upper bounds across `2^{-(log₂ N)^{1/3}} < ε ≤ 1 / 3` alongside the `GapID`
   `ε → 1 / 2` counterexample;
2. **Err+Abort Minimax & Expected-Query Strong Direct Sum (`Prop 14`, `Lemmas 15–16`, `Thm 2`,
   Shaltiel Witness):** `R̄_{ε/k}(f) ≤ 81504000 · R̄_ε(f^k) / k` for `0 ≤ ε ≤ 1 / 20`, `k ≥ 2`,
   contrasted against Shaltiel's `1 / 8` vs. `15 / 64` distributional counterexample;
3. **Polymorphic GPW Lifting & `Corollaries 3–4`:** two-sided `α`-valued GPW `BPP` lifting,
   Drucker's `R_{1/3}(encFcn^k) = Θ(k log k · R_{1/3}(encFcn))` query direct sum, and FKNN '95's
   uniform-gadget `R_{1/3}^{cc}(F^k) = Θ(k log k · R_{1/3}^{cc}(F))` communication direct sum;
4. **Peano-Free Complexity Barriers:** Baker–Gill–Solovay relativization, Razborov–Rudich natural
   proofs, Aaronson–Wigderson algebrization, and Krajíček–Pich `V⁰`/`VTC⁰`/`VNC¹`
   unprovability and witnessing collapses. -/
theorem bb19_randomized_query_sep_and_direct_sum_peano_free_atlas :
    -- (1) Bounded-Error Query Separation (`Theorem 1`, `Lemmas 7–13`, & `ε → 1/2` NegCtrl):
    ((∀ (ℓ : Nat) (hℓ : 2 ≤ ℓ),
        HasRandDTDepth (encFcn ℓ hℓ) (1 / 3) (12 * bb19CodeBits ℓ * bb19SideLen ℓ) ∧
        (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 3 →
          HasRandDTDepth (encFcn ℓ hℓ) ε
            (bb19CodeBits ℓ *
              (3 * bb19SideLen ℓ * Nat.ceil (Real.logb (3 / 2) (1 / ε)) + 3 * bb19SideLen ℓ)) ∧
          HasAvgRandDT (encFcn ℓ hℓ) ε
            (12 * ((bb19CodeBits ℓ * bb19SideLen ℓ : Nat) : ℝ) * Real.logb 2 (1 / ε))) ∧
        (∀ {ε q : ℝ},
          (2 : ℝ) ^ (-(Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ)) < ε → ε ≤ 1 / 3 →
          HasAvgRandDT (encFcn ℓ hℓ) ε q →
          ((bb19CodeBits ℓ * bb19SideLen ℓ : Nat) : ℝ) * Real.logb 2 (1 / ε) ≤ 5328 * q)) ∧
      (∀ {m k : Nat}, 3 ≤ m → 1 ≤ k → k ≤ (m + 1) / 2 → ∀ {ε q : ℝ},
        0 < ε → ε ≤ 1 / 4 → HasGenAvgRandQueries (gapID m k) ε q →
        (1 / 8 : ℝ) * min (Real.logb 2 (1 / ε)) (m : ℝ) ≤ q) ∧
      (∀ m : Nat, 2 ≤ m → HasGenAvgRandQueries (gapID m (m / 2)) (495 / 1000) (1 / 10)) ∧
      (∀ {n m k : Nat}, 1 ≤ n → 1 ≤ k → ∀ {ε q : ℝ},
        HasGenAvgRandQueries (blueRed n m k) ε q →
        HasGenAvgRandQueries (gapID m k) ε ((4 / (n : ℝ)) * q)) ∧
      (∀ {n m : Nat}, 1 ≤ n → 3 ≤ m → ∀ {ε q : ℝ}, 0 ≤ ε →
        HasGenAvgRandQueries (fun z => some (ptrFcn n m z)) ε q →
        HasGenAvgRandQueries (blueRed n m ((m + 1) / 2)) (2 * ε) q) ∧
      (∀ {n m : Nat}, 1 ≤ n → 3 ≤ m → m % 2 = 1 → ∀ {ε : ℝ}, 0 < ε →
        HasGenRandDepth (fun x : Fin n × Fin m → PtrCell n m => some (ptrFcn n m x)) ε
          (3 * n * Nat.ceil (Real.logb (3 / 2) (1 / ε)) + n + 2 * m)) ∧
      (∀ d : Nat, 1 ≤ d → ∃ φ : (Fin (15 * d) → Bool) → (Fin d → Bool), IsResilient φ (5 * d)) ∧
      (∀ {N C d k : Nat} {α : Type} [Inhabited α] (φ : (Fin C → Bool) → (Fin d → Bool)),
        IsResilient φ k → d + k ≤ C →
        ∀ (f : (Fin N → Fin d → Bool) → Option α) {ε q : ℝ},
          HasGenAvgRandQueries (fun x : Fin N × Fin C → Bool => f fun p => φ fun j => x (p, j))
            ε q →
          HasGenAvgRandQueries f ε (q / ((k + 1 : Nat) : ℝ)))) ∧
    -- (2) Err+Abort Minimax & Expected-Query Strong Direct Sum (`Prop 14`–`Thm 2` & Shaltiel):
    ((∀ {n : Nat} {α : Type} {f : Assignment n → α} {ε q δ : ℝ}, 0 < δ →
        HasAvgRandDT f ε q → HasAbortRandDepth f δ ε (Nat.floor (q / δ))) ∧
      (∀ {n : Nat} {α : Type} {f : Assignment n → α} {δ ε : ℝ} {d : Nat},
        0 ≤ δ → δ < 1 → 0 ≤ ε → HasAbortRandDepth f δ ((1 - δ) * ε) d →
        HasAvgRandDT f ε (2 * (d : ℝ) / (1 - δ)) ∧
        ∀ {γ : ℝ}, 0 < γ → HasAvgRandDT f ε ((d : ℝ) / (1 - δ) + γ)) ∧
      (∀ {n : Nat} {α : Type} {f : Assignment n → α} {δ ε α_w β_w : ℝ} {d : Nat},
        0 < α_w → 0 < β_w → α_w + β_w ≤ 1 → 0 ≤ δ → 0 ≤ ε →
        (HasAbortRandDepth f δ ε d →
          ∀ μ : InputDist (Assignment n), HasAbortDistDepth f μ (δ / α_w) (ε / β_w) d) ∧
        ((∀ μ : InputDist (Assignment n), HasAbortDistDepth f μ (α_w * δ) (β_w * ε) d) →
          HasAbortRandDepth f δ ε d)) ∧
      (∀ {n k : Nat} {α : Type}, 2 ≤ k →
        ∀ (f : Assignment n → α) (μ : InputDist (Assignment n)) {δ' ε' : ℝ} {q : Nat},
        0 ≤ δ' → 0 ≤ ε' → HasAbortDistDepth (vecFn f k) (flatVecDist μ k) δ' ε' q →
        HasAbortDistDepth f μ (1 / 20 + 6 * δ' + 2 * ε') (72 * ε' / (k : ℝ))
          (Nat.floor ((360 * (q : ℝ)) / (k : ℝ)))) ∧
      (∀ {n k : Nat}, 2 ≤ k → ∀ (f : Assignment n → Bool) {ε q : ℝ},
        0 ≤ ε → ε ≤ 1 / 20 → HasAvgRandDT (vecFn f k) ε q →
        HasAvgRandDT f (ε / (k : ℝ)) (81504000 * q / (k : ℝ))) ∧
      (∃ (f : Assignment 1 → Bool) (μ : InputDist (Assignment 1)),
        HasDistDTDepth f μ (1 / 8) 0 ∧
        ¬ HasDistDTDepth (vecFn f 2) (flatVecDist μ 2) (1 / 8) 0 ∧
        HasDistDTDepth (vecFn f 2) (flatVecDist μ 2) (1 / 8) 1 ∧
        ¬ HasDistDTDepth f μ (1 / 16) 0)) ∧
    -- (3) Polymorphic GPW Lifting & `Corollaries 3–4` (Uniform-Gadget Direct Sum):
    ((∀ {n M : Nat} {α : Type} [DecidableEq α] [Inhabited α],
        1 ≤ n → 2 ^ 24 * 144 * n ^ 2 ≤ M → ∀ f : Assignment n → α,
        (∀ d : Nat, HasRandDTDepth f (1 / 3) d →
          HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
          d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
        (∀ c : Nat, HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) c →
          ∃ d : Nat, HasRandDTDepth f (1 / 3) d ∧
            (c = 0 → d = 0) ∧
            d * Nat.log 2 M ≤ 1458 * c ∧
            d * Nat.log 2 (M ^ 5) ≤ 8748 * c)) ∧
      (∀ (ℓ : Nat) (hℓ : 2 ≤ ℓ) {k : Nat}, 2 ≤ k →
        20 * (k : ℝ) < (2 : ℝ) ^ ((Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ)) →
        let f := encFcn ℓ hℓ
        let m := bb19SideLen ℓ
        let C := bb19CodeBits ℓ
        HasRandDTDepth f (1 / 3) (12 * C * m) ∧
        (let d_ub := k * (C * (3 * m * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) + 3 * m))
         HasRandDTDepth (vecFn f k) (1 / 3) d_ub ∧
         (d_ub : ℝ) ≤ 24 * ((k * C * m : Nat) : ℝ) * Real.logb 2 (k : ℝ)) ∧
        (∀ q : ℝ, HasAvgRandDT (vecFn f k) (1 / 3) q →
          ((C * m * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤ 23015425536000 * q ∧
          ((12 * C * m * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤ 276185106432000 * q) ∧
        (∀ d : Nat, HasRandDTDepth (vecFn f k) (1 / 3) d →
          ((C * m * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤ 23015425536000 * (d : ℝ) ∧
          ((12 * C * m * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) ≤ 276185106432000 * (d : ℝ))) ∧
      (∀ (ℓ : Nat) (hℓ : 2 ≤ ℓ),
        let f := encFcn ℓ hℓ
        let m_grid := bb19SideLen ℓ
        let C := bb19CodeBits ℓ
        let N := bb19InputLen ℓ
        let M := 2 ^ 24 * 144 * N ^ 4
        let m := M ^ 5
        let F := liftedFn f m
        (20 * Nat.log 2 N ≤ Nat.log 2 m ∧ Nat.log 2 m ≤ 38 * Nat.log 2 N) ∧
        (HasRandCCCost F (1 / 3) (12 * C * m_grid * (Nat.log 2 m + 2)) ∧
          (∀ d₀ : Nat, HasRandDTDepth f (1 / 3) d₀ →
            HasRandCCCost F (1 / 3) (d₀ * (Nat.log 2 m + 2)) ∧
            d₀ * (Nat.log 2 m + 2) ≤ 2 * (d₀ * Nat.log 2 m)) ∧
          (∀ c₀ : Nat, HasRandCCCost F (1 / 3) c₀ →
            ∃ d₀ : Nat, HasRandDTDepth f (1 / 3) d₀ ∧
              (c₀ = 0 → d₀ = 0) ∧ d₀ * Nat.log 2 m ≤ 8748 * c₀)) ∧
        (∀ {k : Nat}, 2 ≤ k →
          20 * (k : ℝ) < (2 : ℝ) ^ ((Real.logb 2 (N : ℝ)) ^ (1 / 3 : ℝ)) →
          (let d_ub :=
             k * (C * (3 * m_grid * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) + 3 * m_grid))
           HasRandCCCost (commVecFn F k) (1 / 3) (d_ub * (Nat.log 2 m + 2)) ∧
           ((d_ub * (Nat.log 2 m + 2) : Nat) : ℝ) ≤
             24 * ((k * C * m_grid : Nat) : ℝ) * Real.logb 2 (k : ℝ) *
               ((Nat.log 2 m + 2 : Nat) : ℝ)) ∧
          (∀ c : Nat, HasRandCCCost (commVecFn F k) (1 / 3) c →
            ((C * m_grid * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) * (Nat.log 2 m : ℝ) ≤
              201338942588928000 * (c : ℝ)))) ∧
      (∀ {N : Nat}, 2 ≤ N → 2 ^ Nat.floor ((Nat.log 2 N : ℝ) ^ (1 / 3 : ℝ)) ≤ N) ∧
      (∀ {k N : Nat}, k ≤ N → 2 ^ 24 * 144 * (k * N) ^ 2 ≤ 2 ^ 24 * 144 * N ^ 4)) ∧
    -- (4) Peano-Free Relativization, Natural Proofs, Algebrization, & `V⁰`/`VTC⁰`/`VNC¹` Barriers:
    (((∀ L : List Bool → Bool, InNPA bstar L → InPA bstar L) ∧
        (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
          ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
        (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
          (∀ L : List Bool → Bool, InNPA A L → InPA A L) →
          ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
            evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
            (b = true ↔ PNP.OracleCircuit.Sat A x))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
          PRFSecure F invDenom → ∀ P : TruthTableProperty,
            ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
        (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          UsefulAgainstBitSize (isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {p : Nat}, IsPrimeModulus p → ∀ {n : Nat} (A : (Fin n → Bool) → Bool),
          (∀ r, sumcheckVerify p 1 (mleExt p A) ((boolSupportCount n A : Nat) : ZMod p)
            (honestSumcheckProver p (mleExt p A)) r = true) ∧
          (∀ claim P, claim ≠ ((boolSupportCount n A : Nat) : ZMod p) →
            ((allFieldPoints p n).filter fun r =>
              sumcheckVerify p 1 (mleExt p A) claim P r).length ≤ n * p ^ (n - 1))) ∧
        (∀ (p : Nat) (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
          arithQBFRound p qs (arithFormula p f).eval =
            boolToZMod p (evalQBF qs f)) ∧
        (∀ L : List Bool → Bool,
          InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
        (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
          ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
        (InNPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
          ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle))) ∧
        (∀ {p n d : Nat}, 1 ≤ p → ∀ (T : AlgQueryTree (n + 1) p), T.depth ≤ d →
          (∀ X Y, T.eval (mleExt p (pairOracle X Y)) = disjPred X Y) →
          2 ^ (2 ^ n) ≤ p ^ (2 * d)) ∧
        (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PolyTower p n),
          ((∀ b, P.eval (boolVec p b) = boolToZMod p (andBool b)) ∨
           (∀ b, P.eval (boolVec p b) = boolToZMod p (orBool b))) → n ≤ P.totalDeg)) ∧
      ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
        Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
        Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
        IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])) ∧
      (∀ lenTerm fBit,
        VTC0Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
        ∀ (L : PNP.BinaryMachine.Word → Bool) (P_A P_k : Nat), 1 ≤ P_A →
          ∀ (B : Nat → BoolCircuitDAG),
            (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
            (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
            (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
            (∀ n, n + (B n).gates.length ≤
              lenTerm.evalLen (fun _ => 0)
                (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
            InTC0 L) ∧
      (∀ lenTerm fBit,
        VNC1Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
        ∀ (L : PNP.BinaryMachine.Word → Bool) (P_A P_k : Nat), 1 ≤ P_A →
          ∀ (B : Nat → BoolCircuitDAG),
            (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
            (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
            (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
            (∀ n, n + (B n).gates.length ≤
              lenTerm.evalLen (fun _ => 0)
                (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
            InNC1 L)) := by
  have h3Bar := three_barriers_p_vs_np_synthesis
  have hAlg := algebrization_prevents_p_eq_np_and_p_neq_np
  have hRR : ∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S) :=
    fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P
  have hPich := v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨theorem1_bounded_error_separation,
      fun {_ _} hm hk1 hkm {_ _} hεpos hεle havg => lemma7_gapID_lb hm hk1 hkm hεpos hεle havg,
      gapID_eps_near_half_counterexample,
      fun {_ _ _} hn hk {_ _} havg => lemma8_blueRed_ge_gapID hn hk havg,
      fun {_ _} hn hm {_ _} hε havg => lemma9_ptrFcn_ge_blueRed hn hm hε havg,
      fun {_ _} hn hm hodd {_} hεpos => lemma10_ptrFcn_ub hn hm hodd hεpos,
      theorem12_gv_resilient_code,
      fun {_ _ _ _ _} _ φ hres hCd f {_ _} h => lemma13_resilient_comp_lb_avg φ hres hCd f h⟩,
    ⟨fun {_ _ _ _ _ _} hδ h => proposition14_avg_to_abort hδ h,
      fun {_ _ _ _ _ _} hδ0 hδ1 hε0 h => proposition14_abort_to_avg hδ0 hδ1 hε0 h,
      fun {_ _ _ _ _ _ _ _} hα hβ hsum hδ hε => lemma15_abort_yao_minimax hα hβ hsum hδ hε,
      fun {_ _ _} hk f μ {_ _ _} hδ' hε' h => lemma16_distributional_direct_sum hk f μ hδ' hε' h,
      fun {_ _} hk f {_ _} hε0 hεle havg => theorem2_strong_direct_sum hk f hε0 hεle havg,
      shaltiel_dist_direct_sum_counterexample⟩,
    ⟨fun {_ _ _} _ _ hn hM f => gpw_bpp_lifting_poly_tight hn hM f,
      fun ℓ hℓ {_} hk hk_ub => corollary3_bb19_tight_query_direct_sum ℓ hℓ hk hk_ub,
      corollary4_bb19_comm_direct_sum,
      fun {_} hN => two_pow_floor_cbrt_log_le_self hN,
      fun {_ _} hk => bb19_uniform_M_fits_k hk⟩,
    ⟨h3Bar.1,
      ⟨hRR, h3Bar.2.1.2⟩,
      ⟨h3Bar.2.2.1, h3Bar.2.2.2.1,
        h3Bar.2.2.2.2.1, h3Bar.2.2.2.2.2,
        hAlg.2.1.2, hAlg.2.2.1, hAlg.2.2.2⟩,
      hPich.1, hPich.2.1, hPich.2.2.1, hPich.2.2.2⟩⟩

end PeanoFreeAtlas

/-! ## Section 2: Strictly Isolated Peano Grand Capstone -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Master Grand Capstone (`bb19_and_four_barriers_grand_capstone`, Peano-Isolated):**
Conjoins the complete Peano-free Blais–Brody (2019) bounded-error query/communication separation
and strong direct-sum atlas (`bb19_randomized_query_sep_and_direct_sum_peano_free_atlas`) with the
repository's unified four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`), strictly isolating
`[Entailment.Consistent Peano]` to this single final grand-capstone theorem. -/
theorem bb19_and_four_barriers_grand_capstone [Entailment.Consistent Peano] :
    ((∀ (ℓ : Nat) (hℓ : 2 ≤ ℓ),
        HasRandDTDepth (encFcn ℓ hℓ) (1 / 3) (12 * bb19CodeBits ℓ * bb19SideLen ℓ) ∧
        (∀ {ε q : ℝ},
          (2 : ℝ) ^ (-(Real.logb 2 (bb19InputLen ℓ : ℝ)) ^ (1 / 3 : ℝ)) < ε → ε ≤ 1 / 3 →
          HasAvgRandDT (encFcn ℓ hℓ) ε q →
          ((bb19CodeBits ℓ * bb19SideLen ℓ : Nat) : ℝ) * Real.logb 2 (1 / ε) ≤ 5328 * q)) ∧
      (∀ {n k : Nat}, 2 ≤ k → ∀ (f : Assignment n → Bool) {ε q : ℝ},
        0 ≤ ε → ε ≤ 1 / 20 → HasAvgRandDT (vecFn f k) ε q →
        HasAvgRandDT f (ε / (k : ℝ)) (81504000 * q / (k : ℝ))) ∧
      (∀ (ℓ : Nat) (hℓ : 2 ≤ ℓ),
        let f := encFcn ℓ hℓ
        let m_grid := bb19SideLen ℓ
        let C := bb19CodeBits ℓ
        let N := bb19InputLen ℓ
        let M := 2 ^ 24 * 144 * N ^ 4
        let m := M ^ 5
        let F := liftedFn f m
        ∀ {k : Nat}, 2 ≤ k →
          20 * (k : ℝ) < (2 : ℝ) ^ ((Real.logb 2 (N : ℝ)) ^ (1 / 3 : ℝ)) →
          (let d_ub :=
             k * (C * (3 * m_grid * Nat.ceil (Real.logb (3 / 2) (3 * (k : ℝ))) + 3 * m_grid))
           HasRandCCCost (commVecFn F k) (1 / 3) (d_ub * (Nat.log 2 m + 2))) ∧
          (∀ c : Nat, HasRandCCCost (commVecFn F k) (1 / 3) c →
            ((C * m_grid * k : Nat) : ℝ) * Real.logb 2 (k : ℝ) * (Nat.log 2 m : ℝ) ≤
              201338942588928000 * (c : ℝ)))) ∧
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : List Bool,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : List Bool) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) :=
  let hAtlas := bb19_randomized_query_sep_and_direct_sum_peano_free_atlas
  let hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨fun ℓ hℓ => ⟨(hAtlas.1.1 ℓ hℓ).1, (hAtlas.1.1 ℓ hℓ).2.2⟩,
    hAtlas.2.1.2.2.2.2.1,
    fun ℓ hℓ {_} hk hk_ub =>
      ⟨((hAtlas.2.2.1.2.2.1 ℓ hℓ).2.2 hk hk_ub).1.1,
       ((hAtlas.2.2.1.2.2.1 ℓ hℓ).2.2 hk hk_ub).2⟩⟩,
   hFour⟩

end PeanoCapstone

end PNP.RandomizedQuerySepAndDirectSumAtlas
