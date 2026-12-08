/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKSVPowerSumZeroDimCore
import PNP.CKSVLayeredABPDepthReduction
import PNP.CKSVUnlayeredValiantCutLB
import PNP.NisanWigdersonESymDepth3LB
import PNP.AlgebraicGradientAndSuperlinearAtlas
import PNP.NonCommABPNisan91Atlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# `ESYM(n, 0.1n)` Quadratic Formula Lower Bound & Algebraic Complexity Synthesis Atlas

This atlas module (`0` direct `import Mathlib.*` imports) integrates our formalization of
Chatterjee–Kumar–She–Volk (*Comput. Complex.* **31**(2):8, 2022,
`doi:10.1007/s00037-022-00223-8`; prelim. *CCC* 2020, `doi:10.4230/LIPIcs.CCC.2020.2`,
*"Quadratic Lower Bounds for Algebraic Branching Programs and Formulas"*) and Mrinal Kumar
(*Comput. Complex.* **28**(3):409–435, 2019, `doi:10.1007/s00037-019-00186-3`,
*"A quadratic lower bound for homogeneous algebraic branching programs"*) with live algebraic
circuit, branching-program, Valiant `VP` vs. `VNP`, and complexity-barrier infrastructure:

1. **Section 1 — `ESYM(n, 0.1n)` Quadratic Formula Lower Bound & `O(n²)` vs. `2^{Ω(n)}` Landscape:**
   - Specializes `cksv_esymm_arithCirc_formula_lb` to degree `d = n / 10` (`n ≥ 30`): over
     **every** field `[Field F]`, every arithmetic formula `C : ArithCirc F n` computing
     `MvPolynomial.esymm (Fin n) F (n / 10)` satisfies
     `(n / 10) * (n + 1 - n / 10) ≤ 4 * circVarCount C ≤ 4 * C.size` and unconditionally
     **`n ^ 2 ≤ 56 * C.size`** (with exact `9 * (10 * m) ^ 2 ≤ 400 * C.size` whenever
     `n = 10 * m`, `3 ≤ m`), breaking the classical Kalorkoti `n² / log n` algebraic formula ceiling.
   - Contrasts CKSV's `Ω(n²)` general formula lower bound side by side with:
     - Ben-Or's matching `O(n²)` non-homogeneous depth-3 `ΣΠΣ` circuit upper bound
       (`benOr_esym_nonhomog_depth3_ub_charZero`);
     - Nisan–Wigderson's exponential `2^{Ω(n)}` homogeneous depth-3 `ΣΠΣ` lower bound
       (`nisan_wigderson_esym_homog_depth3_lb`, `homog_vs_nonhomog_depth3_exp_sep`);
     - Strassen's unconditional `Ω(n log n)` general `AlgCircuit` lower bound
       (`strassen_esymm_algCircuit_n_log_n_lb`);
     - Characteristic-divisibility sharpness for power sums (`ZMod 2`, `ZMod 3` vs. `ZMod 5`) and
       the `ESYM(6, 3)` singular-locus contrast (`ℤ` / `ZMod 7` vs. `ZMod 3`).

2. **Section 2 — Unified Quadratic Lower-Bound Suite & Non-Crossing `VP` vs. `VNP` Bridges:**
   - Unites power-sum & `ESYM` zero-dimensional decomposition (`CKSVPowerSumZeroDimCore`), general
     layered `Δ`-degree `Ω(n² / Δ)` and standard/homogeneous `Ω(n²)` ABP bounds
     (`CKSVLayeredABPDepthReduction`), and Valiant-cut unlayered
     `Ω(n log n / (log log n + log Δ))` ABP bounds (`CKSVUnlayeredValiantCutLB`).
   - Preserves the honest asymptotic scope boundary (`InVF ⊆ InVBP ⊆ InVP ⊆ InVNP`, bridging live
     `WeaklySkewAndABPEquivCore`, `AlgebraicGradientAndSuperlinearAtlas`,
     `AlgebraicChasmAndVPBarrierAtlas`, and `NonCommABPNisan91Atlas`): quadratic bounds break the
     `Ω(n log n)` and `n² / log n` barriers while remaining strictly quadratic rather than claiming
     superpolynomial separation `VP ≠ VNP`.

3. **Section 3 — Four Live Complexity Barriers & Peano-Free Grand Synthesis:**
   - Bridges all four live complexity barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, and `V⁰`/`VTC⁰`/`VNC¹` witnessing contrast) and yields
     `cksv_quadratic_lb_peano_free_synthesis` with zero Peano consistency assumptions.

4. **Section 4 — Isolated `[FFL.Entailment.Consistent Peano]` Grand Capstone:**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to the single
     capstone theorem `cksv_quadratic_lb_peano_capstone` bridging `GrandBarrierSynthesis`.

**Explicit Prior-Work Attribution:**
Extends beyond `complexitylib` (`KalorkotiFormulaLowerBound.lean` for determinant/permanent
`n² / log n` bounds; `BranchingProgram/Algebraic.lean` for syntactic ROABPs;
`ShiftJacobian.lean`) and `formal-papers` (`AlgebraicBranchingProgram.lean`), while bridging live
`pnp` `StrassenDegreeGeometrySuperlinearLB`, `BaurStrassenReverseGradientCore`,
`WeaklySkewAndABPEquivCore`, `NisanWigdersonESymDepth3LB`, `NonCommABPNisan91Atlas`, and
`AlgebraicChasmAndVPBarrierAtlas` modules.
-/

namespace PNP.CKSVEsymFormulaQuadraticAtlas

open scoped BigOperators
open PNP.CKSVPowerSumZeroDimCore
open PNP.CKSVLayeredABPDepthReduction
open PNP.CKSVUnlayeredValiantCutLB
open PNP.AlgebraicNaturalProofsCore
open PNP.WeaklySkewAndABPEquivCore
open PNP.IdealProofSystem
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.NisanWigdersonESymDepth3LB
open PNP.AlgebraicGradientAndSuperlinearAtlas
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.NonCommABPNisan91Atlas

/-! ## Section 1: `ESYM(n, 0.1n)` Quadratic Formula LB & `O(n²)` vs. `2^{Ω(n)}` Landscape -/

section EsymFormulaQuadratic

/-- Formal `PolyFamily F` realizing the linear-fraction elementary symmetric polynomial family
`ESYM(n, ⌊n / 10⌋)` over arbitrary commutative rings `F`. -/
noncomputable def esym01nFamily (F : Type) [CommRing F] : PolyFamily F where
  numVars := id
  evalHom := fun {S : Type} [CommRing S] (_ : F →+* S) (n : Nat) (x : Fin n → S) =>
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n / 10), ∏ i ∈ s, x i
  map_evalHom := by
    intro S T _ _ ι φ n x
    simp only [map_sum, map_prod]

/-- `(esym01nFamily F).evalHom MvPolynomial.C n MvPolynomial.X` equals Mathlib's
`MvPolynomial.esymm (Fin n) F (n / 10)`. -/
theorem esym01nFamily_evalHom (F : Type) [CommRing F] (n : Nat) :
    (esym01nFamily F).evalHom MvPolynomial.C n MvPolynomial.X =
      MvPolynomial.esymm (Fin n) F (n / 10) := by
  dsimp only [esym01nFamily]
  rw [← esymmOn_univ (F := F) (n / 10)]
  rfl

/-- Formal `PolyFamily F` realizing the `n`-variable degree-`n` power sum family
`P_{n, n}(x) = ∑_{i=0}^{n-1} x_i ^ n`. -/
noncomputable def powerSumNNFamily (F : Type) [CommRing F] : PolyFamily F where
  numVars := id
  evalHom := fun {S : Type} [CommRing S] (_ : F →+* S) (n : Nat) (x : Fin n → S) =>
    ∑ i : Fin n, x i ^ n
  map_evalHom := by
    intro S T _ _ ι φ n x
    simp only [map_sum, map_pow]

/-- `(powerSumNNFamily F).evalHom MvPolynomial.C n MvPolynomial.X` equals `powerSumPoly F n n`. -/
theorem powerSumNNFamily_evalHom (F : Type) [CommRing F] (n : Nat) :
    (powerSumNNFamily F).evalHom MvPolynomial.C n MvPolynomial.X = powerSumPoly F n n :=
  rfl

/-- **CKSV '22 Quadratic Formula Lower Bound for `ESYM(n, 0.1n)` (`cksv_esym_01n_formula_quadratic_lb`):**
Over **every** field `F` (including positive characteristic and characteristic `0`) and every
`n ≥ 30`, every arithmetic formula `C : ArithCirc F n` computing `MvPolynomial.esymm (Fin n) F (n / 10)`
satisfies:
1. `(n / 10) * (n + 1 - n / 10) ≤ 4 * circVarCount C ∧ 4 * circVarCount C ≤ 4 * C.size`;
2. Universal quadratic formula lower bound **`n ^ 2 ≤ 56 * C.size`** (`≥ 0.0178 n²`);
3. For exact multiples `n = 10 * m` (`3 ≤ m`), **`9 * (10 * m) ^ 2 ≤ 400 * C.size`** (`= (9 / 400) n²`). -/
theorem cksv_esym_01n_formula_quadratic_lb {F : Type} [Field F] {n : Nat}
    (hn : 30 ≤ n) (C : ArithCirc F n)
    (hComp : C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 10)) :
    (n / 10) * (n + 1 - n / 10) ≤ 4 * circVarCount C ∧
    4 * circVarCount C ≤ 4 * C.size ∧
    n ^ 2 ≤ 56 * C.size ∧
    (∀ m : Nat, n = 10 * m → 9 * n ^ 2 ≤ 400 * C.size) := by
  have hd : 3 ≤ n / 10 := by omega
  obtain ⟨hquad, hvar⟩ := cksv_esymm_arithCirc_formula_lb hd C hComp
  refine ⟨hquad, hvar, ?_, ?_⟩
  · set q : Nat := n / 10
    set r : Nat := n % 10
    have hq_ge : 3 ≤ q := by omega
    have hr_le : r ≤ 9 := by omega
    have hsplit : n = 10 * q + r := by omega
    have hrem : n + 1 - q = 9 * q + r + 1 := by omega
    have hprod : n ^ 2 ≤ 14 * (q * (n + 1 - q)) := by
      rw [hrem, hsplit]
      nlinarith
    have hmul14 : 14 * (q * (n + 1 - q)) ≤ 14 * (4 * C.size) :=
      Nat.mul_le_mul_left 14 (hquad.trans hvar)
    omega
  · intro m hm
    subst hm
    have hm_ge : 3 ≤ m := by omega
    have hdiv : (10 * m) / 10 = m := by omega
    have hrem : 10 * m + 1 - m = 9 * m + 1 := by omega
    rw [hdiv, hrem] at hquad
    have h100 : 9 * (10 * m) ^ 2 ≤ 100 * (m * (9 * m + 1)) := by nlinarith
    have hmul100 : 100 * (m * (9 * m + 1)) ≤ 100 * (4 * C.size) :=
      Nat.mul_le_mul_left 100 (hquad.trans hvar)
    omega

/-- **Complete `ESYM` Complexity Comparison (`cksv_esym_01n_vs_benOr_nw_strassen_landscape`):**
Unites four regimes for elementary symmetric polynomials over every `[Field F] [CharZero F] [DecidableEq F]`:
1. **General Formula Quadratic LB (`CKSV '22`):** `n ^ 2 ≤ 56 * C.size` for `ESYM(n, n / 10)` (`n ≥ 30`),
   and `9 * (10 * m)^2 ≤ 400 * C.size` for `n = 10 * m`;
2. **Matching Non-Homogeneous Depth-3 `O(n²)` Upper Bound (`Ben-Or`):** `benOrESymCircuit`
   computes `ESYM(n, d)` with top fan-in `n + 1`, gate count `(n + 1)^2 + 1`, and sparse wire size
   `≤ (n + 1) * (3 * n + 1)`;
3. **Homogeneous Depth-3 Exponential Separation (`Nisan–Wigderson '95`):** `ESYM(2 * d, d)` requires
   `2 ^ (d / 2 - 1) ≤ H.size` for homogeneous `ΣΠΣ` circuits (`d ≥ 2`);
4. **General Arithmetic Circuit `Ω(n log n)` LB (`Strassen '73`):** `AlgCircuit F (2 * m)` computing
   `ESYM(2 * m, m + 1)` obeys `((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * C.size`. -/
theorem cksv_esym_01n_vs_benOr_nw_strassen_landscape
    (F : Type) [Field F] [CharZero F] [DecidableEq F] :
    (∀ {n : Nat}, 30 ≤ n → ∀ C : ArithCirc F n,
      C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 10) →
      n ^ 2 ≤ 56 * C.size ∧ (∀ m : Nat, n = 10 * m → 9 * n ^ 2 ≤ 400 * C.size)) ∧
    (∀ n d : Nat, ∃ C3 : SigmaPiSigma F n,
      C3.toMvPoly = MvPolynomial.esymm (Fin n) F d ∧
      C3.size = n + 1 ∧
      sigmaPiSigmaGateCount C3 = (n + 1) ^ 2 + 1 ∧
      sigmaPiSigmaSparseWireSize C3 ≤ (n + 1) * (3 * n + 1)) ∧
    (∀ {d : Nat}, 2 ≤ d → ∀ H : HomogSigmaPiSigma F (2 * d) d,
      H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
      2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size) ∧
    (∀ {m : Nat}, 2 ≤ m → ∀ C : AlgCircuit F (2 * m),
      C.WellFormed = true →
      C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) →
      ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn C hComp
    have h := cksv_esym_01n_formula_quadratic_lb hn C hComp
    exact ⟨h.2.2.1, h.2.2.2⟩
  · intro n d
    obtain ⟨C3, h1, h2, _, h4, h5⟩ := benOr_esym_nonhomog_depth3_ub_charZero F n d
    exact ⟨C3, h1, h2, h4, h5⟩
  · intro d hd H hH
    exact ((homog_vs_nonhomog_depth3_exp_sep F).1 d hd).2 H hH
  · intro m hm C hWF hEsymm
    have h := strassen_esymm_algCircuit_n_log_n_lb hm C hWF hEsymm
    exact h.2.2.1.trans h.2.2.2

end EsymFormulaQuadratic

/-! ## Section 2: Unified Algebraic Quadratic Landscape & Non-Crossing `VP` vs. `VNP` Bridges -/

section AlgebraicQuadraticLandscape

/-- **Unified `CKSV '22` / `Kumar '19` Quadratic Lower-Bound Suite
(`cksv_kumar_abp_formula_unified_suite`):**
Collects all six core algebraic lower bounds and exact characteristic witnesses across Modules 1–3:
1. Zero-dimensional power-sum decomposition `n ≤ 2 * S.card` when `char(F) ∤ d` & `n = 6`
   characteristic sharpness (`ZMod 2`, `ZMod 3` vs. `ZMod 5`);
2. Characteristic-free `ESYM(n, d)` singular-locus decomposition `n + 1 - d ≤ 2 * S.card` & `ESYM(6, 3)`
   singular-locus (`13` solutions over `ℤ` / `ZMod 7` vs. `(1, 1, 1, 1, 0, 0)` over `ZMod 3`);
3. Layered degree-`Δ` ABP `Ω(n² / Δ)` (`n * ((d - 1) / Δ) ≤ 2 * A.internalVerts`), standard `Δ = 1`
   layered `ABP` `n * (n - 1) ≤ 2 * A.numVerts`, and `Kumar '19` homogeneous `ABP` `Ω(n²)`;
4. General arithmetic formula quadratic lower bound `d * (n + 1 - d) ≤ 4 * circVarCount C ≤ 4 * C.size`
   for `ESYM(n, d)` (`3 ≤ d`) and `n ^ 2 ≤ 56 * C.size` for `ESYM(n, n / 10)` (`30 ≤ n`);
5. Valiant-cut unlayered topological `UnlayeredPolyABP F n Δ` and standard `ABP F n`
   `Ω(n log n / (log log n + log Δ))` lower bounds. -/
theorem cksv_kumar_abp_formula_unified_suite :
    -- (1) Zero-dim power-sum decomposition & n=6 characteristic sharpness
    ((∀ {F : Type} [Field F] {n d : Nat}, 1 ≤ d → (d : F) ≠ 0 →
        ∀ {ι : Type} (S : Finset ι) (R : MvPolynomial (Fin n) F)
          (A B : ι → MvPolynomial (Fin n) F),
        R.totalDegree < d →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (A j) = 0) →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (B j) = 0) →
        powerSumPoly F n d = R + ∑ j ∈ S, A j * B j →
        n ≤ 2 * S.card) ∧
      (∀ (S : Finset Nat) (R : MvPolynomial (Fin 6) (ZMod 5))
        (A B : Nat → MvPolynomial (Fin 6) (ZMod 5)),
        R.totalDegree < 6 →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin 6 → ZMod 5) (A j) = 0) →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin 6 → ZMod 5) (B j) = 0) →
        powerSumPoly (ZMod 5) 6 6 = R + ∑ j ∈ S, A j * B j →
        3 ≤ S.card)) ∧
    -- (2) Characteristic-free ESYM singular-locus decomposition & finite-witness contrast
    ((∀ {F : Type} [Field F] {n d : Nat}, 1 ≤ d →
        ∀ {ι : Type} (S : Finset ι) (R : MvPolynomial (Fin n) F)
          (A B : ι → MvPolynomial (Fin n) F),
        R.totalDegree < d →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (A j) = 0) →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (B j) = 0) →
        MvPolynomial.esymm (Fin n) F d = R + ∑ j ∈ S, A j * B j →
        n + 1 - d ≤ 2 * S.card) ∧
      (let e2Except : List Int → Nat → Int := fun xs i =>
        let ys := xs.eraseIdx i
        (List.range ys.length).foldl (fun acc a =>
          acc + (List.range ys.length).foldl (fun acc2 b =>
            if a < b then acc2 + ys[a]! * ys[b]! else acc2) 0) 0
       (List.range 6).all (fun i => e2Except [1, 1, 1, 1, 0, 0] i % 3 == 0) ∧
       (Nat.choose 4 3) % 3 = 1)) ∧
    -- (3) Layered Δ-degree ABP Ω(n²/Δ), standard Δ=1 ABP Ω(n²), & Kumar '19 homogeneous ABP
    ((∀ {F : Type} [Field F] {n d Δ : Nat}, 1 ≤ d → (d : F) ≠ 0 → 1 ≤ Δ →
        ∀ (A : LayeredPolyABP F n Δ), A.WellFormed →
        A.toMvPoly = powerSumPoly F n d →
        n * ((d - 1) / Δ) ≤ 2 * A.internalVerts) ∧
      (∀ {F : Type} [Field F] {n D : Nat}, 1 ≤ n → (n : F) ≠ 0 →
        ∀ (A : ABP F n) (layerOf posOf width : Nat → Nat),
        IsLayeredABP A D layerOf posOf width →
        A.toMvPoly = powerSumPoly F n n →
        n * (n - 1) ≤ 2 * A.numVerts) ∧
      (∀ {F : Type} [Field F] {n : Nat}, 1 ≤ n → (n : F) ≠ 0 →
        ∀ (A : LayeredPolyABP F n 1), A.WellFormed →
        (∀ ℓ < A.depth, ∀ e ∈ A.edges ℓ, e.weight.IsHomogeneous 1) →
        A.toMvPoly = powerSumPoly F n n →
        n * (n - 1) ≤ 2 * A.internalVerts)) ∧
    -- (4) General arithmetic formula Ω(n²) lower bounds for ESYM(n, d) and ESYM(n, 0.1n)
    ((∀ {F : Type} [Field F] {n d : Nat}, 3 ≤ d →
        ∀ (C : ArithCirc F n), C.toMvPoly = MvPolynomial.esymm (Fin n) F d →
        d * (n + 1 - d) ≤ 4 * circVarCount C ∧ 4 * circVarCount C ≤ 4 * C.size) ∧
      (∀ {F : Type} [Field F] {n : Nat}, 30 ≤ n →
        ∀ (C : ArithCirc F n), C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 10) →
        n ^ 2 ≤ 56 * C.size)) ∧
    -- (5) Valiant-cut unlayered ABP Ω(n log n / (log log n + log Δ)) lower bounds
    ((∀ {F : Type} [Field F] {n Δ : Nat}, 4 ≤ n → (n : F) ≠ 0 → 1 ≤ Δ → Δ < n →
        ∀ (A : UnlayeredPolyABP F n Δ), A.WellFormed →
        A.toMvPoly = powerSumPoly F n n →
        n ≤ 2 * A.edges.length ∧
        n * Nat.log 2 n ≤ 2 * (Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 3) * A.edges.length) ∧
      (∀ {F : Type} [Field F] {n : Nat}, 4 ≤ n → (n : F) ≠ 0 →
        ∀ (A : ABP F n), A.WellFormed = true →
        A.toMvPoly = powerSumPoly F n n →
        n ≤ 2 * A.edges.length ∧
        n * Nat.log 2 n ≤ 2 * (Nat.log 2 (Nat.log 2 n) + 3) * A.edges.length)) := by
  refine ⟨⟨?_, powerSum_char_divides_sharpness_n6.2.2⟩,
    ⟨?_, esym63_singular_locus_witness.1⟩,
    ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · intro F _ n d hd hdF ι S R A B hR hA hB hEq
    exact zero_dim_powerSum_decomp_lb hd hdF S R A B hR hA hB hEq
  · intro F _ n d hd ι S R A B hR hA hB hEq
    exact esym_decomp_gen_lb hd S R A B hR hA hB hEq
  · intro F _ n d Δ hd hdF hΔ A hWF hComp
    exact LayeredPolyABP.cksv_layered_polyABP_quadratic_lb hd hdF hΔ A hWF hComp
  · intro F _ n D hn hnF A l p w hLay hComp
    exact cksv_layered_standard_abp_quadratic_lb hn hnF A l p w hLay hComp
  · intro F _ n hn hnF A hWF hHom hComp
    exact kumar19_homogeneous_abp_quadratic_lb hn hnF A hWF hHom hComp
  · intro F _ n d hd C hComp
    exact cksv_esymm_arithCirc_formula_lb hd C hComp
  · intro F _ n hn C hComp
    exact (cksv_esym_01n_formula_quadratic_lb hn C hComp).2.2.1
  · intro F _ n Δ hn hnF hΔ hΔn A hWF hComp
    exact cksv_unlayered_valiant_cut_abp_lb hn hnF hΔ hΔn A hWF hComp
  · intro F _ n hn hnF A hWF hComp
    exact cksv_unlayered_standard_abp_lb hn hnF A hWF hComp

/-- **Cross-Domain Bridge to Valiant's Hierarchy, Chasm Atlases, & Non-Commutative ABPs
(`cksv_valiant_chasm_scope_and_comm_noncomm_bridge`):**
Connects the quadratic lower-bound suite to live algebraic complexity infrastructure while preserving
the exact non-crossing `VP ≠ VNP` chasm boundary:
1. **Valiant Algebraic Inclusion Chain:** `InVF ⊆ InVBP = InVPws ⊆ InVP ⊆ InVNP` and
   `InVP ⊆ InAlgPolySize`, together with `esym01nFamily` and `powerSumNNFamily`;
2. **Baur–Strassen / Strassen / Morgenstern (`AlgebraicGradientAndSuperlinearAtlas`):**
   CKSV's quadratic `Ω(n²)` formula and layered ABP bounds unconditionally surpass Strassen's
   `Ω(n log n)` general arithmetic circuit barrier while respecting Baur–Strassen's `5×` gradient
   frontier;
3. **Depth-4 / Depth-3 Chasms & Algebraic Natural Proofs (`AlgebraicChasmAndVPBarrierAtlas`):**
   Monotone separations `mVP ⊊ VP`, VSBR log-depth, Tavenas `ΣΠΣΠ^{[√d]}` and GKKS `ΣΠΣ` chasms,
   and Forbes–Shpilka–Volk algebraic natural proofs barrier;
4. **Non-Commutative vs. Commutative Separation (`NonCommABPNisan91Atlas`):**
   Contrasts Nisan '91's exponential `2^n` non-commutative ABP/formula lower bounds for `ncDet`/`ncPerm`
   and `n^m` for `ncPal` against commutative `O(m · n)` formulas and commutative CKSV `Ω(n²)` bounds. -/
theorem cksv_valiant_chasm_scope_and_comm_noncomm_bridge :
    -- (1) Valiant algebraic hierarchy chain & canonical formal families
    ((∀ {R : Type} [CommRing R] (P : PolyFamily R),
        (InVF R P → InVBP R P) ∧
        (InVPws R P ↔ InVBP R P) ∧
        (InVBP R P → InVP R P) ∧
        (InVP R P → InVNP R P) ∧
        (InVP R P → InAlgPolySize R P)) ∧
      (∀ (F : Type) [CommRing F] (n : Nat),
        (esym01nFamily F).evalHom MvPolynomial.C n MvPolynomial.X =
          MvPolynomial.esymm (Fin n) F (n / 10) ∧
        (powerSumNNFamily F).evalHom MvPolynomial.C n MvPolynomial.X = powerSumPoly F n n)) ∧
    -- (2) Strassen Ω(n log n) & Baur–Strassen 5× gradient frontier + Det ∈ VP \ MultilinearFormula
    ((∀ {F : Type} [Field F] [CharZero F] {m : Nat}, 2 ≤ m →
        ∀ (C : AlgCircuit F (2 * m)), C.WellFormed = true →
        C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) →
        ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ)) ∧
      (∀ (F : Type) [Field F],
        InVP F (detFamily F) ∧ ¬ InMultilinearFormulaPoly F (detFamily F) ∧
        InVNP F (permanentFamily F) ∧ ¬ InMultilinearFormulaPoly F (permanentFamily F))) ∧
    -- (3) Conditional VP ≠ VNP chasm trigger (superpolynomial depth-4 ΣΠΣΠ LB implies VP ≠ VNP)
    (∀ {F : Type} [CommRing F] (P : PolyFamily F),
      InVNP F P →
      ∀ (d : Nat → Nat),
      (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)) →
      (∀ c : Nat, ∃ N : Nat, ∀ D4 : PNP.AgrawalVinayDepth4Chasm.Depth4SPSP F (P.numVars N),
        D4.IsHomogeneous (d N) →
        D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
        D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
        (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size) →
      ¬ InVP F P ∧ VPNeVNP F) ∧
    -- (4) Non-commutative Nisan '91 exact 2^n & palindrome separation + Ben-Or–Cleve width-3 ABP
    ((∀ (F : Type) [Field F] (n : Nat),
        (∀ B : PNP.Nisan91NonCommABPCore.NCABP F (n * n) n,
          B.evalPoly = PNP.Nisan91ExpDetPermLowerBoundTheorem.ncDet F n → 2 ^ n ≤ B.totalSize) ∧
        (∀ B : PNP.Nisan91NonCommABPCore.NCABP F (n * n) n,
          B.evalPoly = PNP.Nisan91ExpDetPermLowerBoundTheorem.ncPerm F n → 2 ^ n ≤ B.totalSize)) ∧
      (∀ (R : Type) [Ring R] (ι : Type) (f : ℕ → (ι → R) → R),
        (PNP.BenOrCleveWidth3ABPEquivalence.HasPolySizeLogDepthFormulas f ↔
          PNP.BenOrCleveWidth3ABPEquivalence.HasPolyLengthThreeRegSLP f) ∧
        (PNP.BenOrCleveWidth3ABPEquivalence.HasPolyLengthThreeRegSLP f ↔
          PNP.BenOrCleveWidth3ABPEquivalence.HasPolyLengthWidth3ABP f)) ∧
      (∀ F : ExplicitUnsatCNFFamily,
        RequiresSuperpolyIPS ℚ F → VNPNotInAlgPolySize ℚ ∧ VPNeVNP ℚ)) := by
  have hadv := algebraic_gradient_superlinear_landscape_atlas
  have hnc := noncomm_abp_nisan91_atlas
  have hchasm := algebraic_chasm_and_vp_vnp_horizon_atlas
  refine ⟨⟨?_, ?_⟩, ⟨?_, hadv.2.2.2.1⟩, hadv.2.2.2.2.1, ⟨?_, hnc.2.2.2.2.2.1, ?_⟩⟩
  · intro R _ P
    exact ⟨inVF_subset_inVBP, inVPws_iff_inVBP R P, inVBP_subset_inVP,
      inVP_subset_inVNP, inVP_subset_inAlgPolySize⟩
  · intro F _ n
    exact ⟨esym01nFamily_evalHom F n, powerSumNNFamily_evalHom F n⟩
  · intro F _ _ m hm C hWF hEsymm
    exact (hadv.2.1.2.2 hm C hWF hEsymm).2
  · intro F _ n
    have hp := hnc.2.2.1 F n
    exact ⟨hp.2.1, hp.2.2.1⟩
  · exact hchasm.2.2.2.2.2.2.1

end AlgebraicQuadraticLandscape

/-! ## Section 3: Four Live Complexity Barriers & Peano-Free Synthesis -/

section PeanoFreeSynthesis

/-- **Cross-Domain Bridge to Four Live Complexity Barriers (`cksv_four_barriers_bridge`, Peano-Free):**
Directly connects our quadratic algebraic lower-bound suite to all four live complexity barriers
without any Peano consistency assumption:
1. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem cksv_four_barriers_bridge :
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {cVar xVar wVar : Nat} (_hcx : cVar ≠ xVar) (_hcw : cVar ≠ wVar) (_hxw : xVar ≠ wVar)
      {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm}
      (_hc_n : nTerm.hasStrVar cVar = false) (_hc_s : sTerm.hasStrVar cVar = false)
      (_hx_n : nTerm.hasStrVar xVar = false) (_hx_s : sTerm.hasStrVar xVar = false)
      (_hw_n : nTerm.hasStrVar wVar = false) (_hw_s : sTerm.hasStrVar wVar = false)
      (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
      (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
      (_hfc : fBit.hasStrVar cVar = false) (_hfw : fBit.hasStrVar wVar = false)
      (ρ : Nat → Nat → Nat) (s : Nat → Nat)
      (_hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
      (_hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
      (_hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
      (_hs_pos : ∀ n, 1 ≤ s n)
      (_hf_eval : ∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
        PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
          (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x)
      (_hRes : PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s),
      IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
        [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
        [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf
     hRes =>
     PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
       hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf hRes,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-- **Unconditional Peano-Free Grand Synthesis (`cksv_quadratic_lb_peano_free_synthesis`):**
Synthesizes Modules 1–3 (`CKSV '22`, `Kumar '19`, zero-dimensional power-sum ideal rewriting,
singular-locus dimension for `ESYM`, layered `Δ`-degree `Ω(n² / Δ)` ABPs, unlayered Valiant-cut
`Ω(n log n / (log log n + log Δ))` ABPs, and `ESYM(n, 0.1n)` `Ω(n²)` arithmetic formulas), Ben-Or
`O(n²)` vs. Nisan–Wigderson `2^{Ω(n)}` vs. Strassen `Ω(n log n)` algebraic comparisons, Valiant
`InVF ⊆ InVBP ⊆ InVP ⊆ InVNP` and chasm bridges, and all four live complexity barriers without
any Peano consistency assumption. -/
theorem cksv_quadratic_lb_peano_free_synthesis :
    -- (1) Power-sum & ESYM zero-dimensional decomposition core
    ((∀ {F : Type} [Field F] {n d : Nat}, 1 ≤ d → (d : F) ≠ 0 →
        ∀ {ι : Type} (S : Finset ι) (R : MvPolynomial (Fin n) F)
          (A B : ι → MvPolynomial (Fin n) F),
        R.totalDegree < d →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (A j) = 0) →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (B j) = 0) →
        powerSumPoly F n d = R + ∑ j ∈ S, A j * B j →
        n ≤ 2 * S.card) ∧
      (∀ {F : Type} [Field F] {n d : Nat}, 1 ≤ d →
        ∀ {ι : Type} (S : Finset ι) (R : MvPolynomial (Fin n) F)
          (A B : ι → MvPolynomial (Fin n) F),
        R.totalDegree < d →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (A j) = 0) →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (B j) = 0) →
        MvPolynomial.esymm (Fin n) F d = R + ∑ j ∈ S, A j * B j →
        n + 1 - d ≤ 2 * S.card)) ∧
    -- (2) General layered ABP Ω(n²/Δ), general ESYM(n, 0.1n) formula Ω(n²), & Valiant-cut unlayered ABP
    ((∀ {F : Type} [Field F] {n d Δ : Nat}, 1 ≤ d → (d : F) ≠ 0 → 1 ≤ Δ →
        ∀ (A : LayeredPolyABP F n Δ), A.WellFormed →
        A.toMvPoly = powerSumPoly F n d →
        n * ((d - 1) / Δ) ≤ 2 * A.internalVerts) ∧
      (∀ {F : Type} [Field F] {n : Nat}, 30 ≤ n →
        ∀ (C : ArithCirc F n), C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 10) →
        n ^ 2 ≤ 56 * C.size ∧ (∀ m : Nat, n = 10 * m → 9 * n ^ 2 ≤ 400 * C.size)) ∧
      (∀ {F : Type} [Field F] {n Δ : Nat}, 4 ≤ n → (n : F) ≠ 0 → 1 ≤ Δ → Δ < n →
        ∀ (A : UnlayeredPolyABP F n Δ), A.WellFormed →
        A.toMvPoly = powerSumPoly F n n →
        n ≤ 2 * A.edges.length ∧
        n * Nat.log 2 n ≤ 2 * (Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 3) * A.edges.length)) ∧
    -- (3) Valiant hierarchy, Nisan–Wigderson vs Ben-Or, Strassen, NonCommABP, & four barriers
    ((∀ {R : Type} [CommRing R] (P : PolyFamily R),
        InVF R P → InVP R P ∧ InVNP R P) ∧
      (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
        (∀ d : Nat, 2 ≤ d →
          (∃ C3 : SigmaPiSigma F (2 * d),
            C3.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧ C3.size = 2 * d + 1) ∧
          (∀ H : HomogSigmaPiSigma F (2 * d) d,
            H.eval = MvPolynomial.esymm (Fin (2 * d)) F d → 2 ^ (d / 2 - 1) ≤ H.size))) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  have hs := cksv_kumar_abp_formula_unified_suite
  have hb := cksv_four_barriers_bridge
  refine ⟨⟨hs.1.1, hs.2.1.1⟩, ⟨hs.2.2.1.1, ?_, hs.2.2.2.2.1⟩, ⟨?_, ?_, hb.1, hb.2.2.2⟩⟩
  · intro F _ n hn C hComp
    have h := cksv_esym_01n_formula_quadratic_lb hn C hComp
    exact ⟨h.2.2.1, h.2.2.2⟩
  · intro R _ P hVF
    have hvp := inVBP_subset_inVP (inVF_subset_inVBP hVF)
    exact ⟨hvp, inVP_subset_inVNP hvp⟩
  · intro F _ _ _ d hd
    have hsep := ((homog_vs_nonhomog_depth3_exp_sep F).1 d hd)
    exact ⟨⟨hsep.1.choose, hsep.1.choose_spec.1, hsep.1.choose_spec.2.1⟩,
      fun H hH => (hsep.2 H hH).2⟩

end PeanoFreeSynthesis

/-! ## Section 4: Isolated Peano Grand Capstone (`[FFL.Entailment.Consistent Peano]`) -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated Peano-Conditional Grand Capstone (`cksv_quadratic_lb_peano_capstone`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
capstone theorem, uniting `cksv_quadratic_lb_peano_free_synthesis` (`CKSV '22`, `Kumar '19`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem cksv_quadratic_lb_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Power-sum & ESYM zero-dimensional decomposition core
    ((∀ {F : Type} [Field F] {n d : Nat}, 1 ≤ d → (d : F) ≠ 0 →
        ∀ {ι : Type} (S : Finset ι) (R : MvPolynomial (Fin n) F)
          (A B : ι → MvPolynomial (Fin n) F),
        R.totalDegree < d →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (A j) = 0) →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (B j) = 0) →
        powerSumPoly F n d = R + ∑ j ∈ S, A j * B j →
        n ≤ 2 * S.card) ∧
      (∀ {F : Type} [Field F] {n d : Nat}, 1 ≤ d →
        ∀ {ι : Type} (S : Finset ι) (R : MvPolynomial (Fin n) F)
          (A B : ι → MvPolynomial (Fin n) F),
        R.totalDegree < d →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (A j) = 0) →
        (∀ j ∈ S, MvPolynomial.eval (0 : Fin n → F) (B j) = 0) →
        MvPolynomial.esymm (Fin n) F d = R + ∑ j ∈ S, A j * B j →
        n + 1 - d ≤ 2 * S.card)) ∧
    -- (2) Layered Ω(n²/Δ) ABP, general ESYM(n, 0.1n) Ω(n²) formula, & Valiant-cut unlayered ABP
    ((∀ {F : Type} [Field F] {n d Δ : Nat}, 1 ≤ d → (d : F) ≠ 0 → 1 ≤ Δ →
        ∀ (A : LayeredPolyABP F n Δ), A.WellFormed →
        A.toMvPoly = powerSumPoly F n d →
        n * ((d - 1) / Δ) ≤ 2 * A.internalVerts) ∧
      (∀ {F : Type} [Field F] {n : Nat}, 30 ≤ n →
        ∀ (C : ArithCirc F n), C.toMvPoly = MvPolynomial.esymm (Fin n) F (n / 10) →
        n ^ 2 ≤ 56 * C.size) ∧
      (∀ {F : Type} [Field F] {n Δ : Nat}, 4 ≤ n → (n : F) ≠ 0 → 1 ≤ Δ → Δ < n →
        ∀ (A : UnlayeredPolyABP F n Δ), A.WellFormed →
        A.toMvPoly = powerSumPoly F n n →
        n ≤ 2 * A.edges.length ∧
        n * Nat.log 2 n ≤ 2 * (Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 3) * A.edges.length)) ∧
    -- (3) Peano-conditional `GrandBarrierSynthesis` bridge
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have hSynth := cksv_quadratic_lb_peano_free_synthesis
  refine ⟨hSynth.1, ⟨hSynth.2.1.1, ?_, hSynth.2.1.2.2⟩, ?_⟩
  · intro F _ n hn C hComp
    exact (hSynth.2.1.2.1 hn C hComp).1
  · exact PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2

end PeanoCapstone

end PNP.CKSVEsymFormulaQuadraticAtlas
