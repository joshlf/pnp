/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CILM18NonCommPinningAndDivCore
import PNP.CILM18AlignedAndMatrixCircuitCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge

/-!
# CILM '18 Iterated Lifting, Threshold Hardness Amplification (`Lemma 5`, `Theorems 1 & 2`,
  `Lemma 16`), and `BMPolyTimeFn` Explicitness

This module completes the core amplification theorems and explicitness bridge for Marco L.
Carmosino, Russell Impagliazzo, Shachar Lovett, and Ivan Mihajlin, *Hardness Amplification for
Non-Commutative Arithmetic Circuits*, *33rd Computational Complexity Conference (CCC 2018)*,
LIPIcs Vol. 102, pp. 12:1–12:16 (`doi:10.4230/LIPIcs.CCC.2018.12`; ECCC `TR18-095`,
`https://eccc.weizmann.ac.il/report/2018/095/`).

All algebraic amplification theorems hold over arbitrary commutative semirings, commutative rings,
and fields of every characteristic (`char(F) = 0, 2, 3, 5, p`).

## Main Components

1. **Exact Integer Lifting Recurrence, `[CILM18-E3]`, & `iterLiftPoly3` (`Section 1`):**
   - Defines `liftVarCount n k = 3 ^ ((3 + 3 ^ k) / 2) * n ^ (3 ^ k)` (`N_0 = 9 n`, always an
     exact integer because `3 + 3 ^ k` is even for all `k`), `liftBase n k`, and exact product
     identities `9 * n * (∏ i < k, liftBase n i)^2 = 3^k * liftVarCount n k`.
   - Refutes the published sign and exponent errors in `Lemma 5` / `Appendix A`
     (`cilm18_E3_lemma5_formula_counterexample`).
   - Defines exact size-preserving constant-or-variable circuit substitution (`VarSubst`,
     `ncSubstCV`, `NCCircuit.substCV`), variable casting/padding (`ncPolyCast`, `embedVars`,
     `restrictVars`), and the `k`-fold iterated lifting algebra homomorphism `iterLiftPoly3`.
2. **Repaired Iterated Circuit Decoding (`Lemma 5`, `Section 2`):**
   - Proves exact iterated decoding (`cilm18_lemma5_iterated_decoding_general`) with exact closed
     overhead `(K * 3 ^ (β / 2)) ^ k / (9 * n) ^ (β / 2) * N_k ^ (β / 2)`, plus clean absorption
     and unconditional instantiations for both Strassen (`[CommRing F]`, `β = log_2 7`) and any
     order-preserving `BilinMatMulScheme F b R` (`[CommSemiring F]`, `β = log_b R`).
3. **Arbitrary Polynomial Hardness Amplification (`Theorem 1`, `Section 3`):**
   - Amplifies any `Ω(N^{β/2 + ε})` lower bound for `poly(N)`-degree families to `Ω(m^c)` for
     every `c ≥ 1` while preserving polynomial degree (`cilm18_theorem1_poly_amplification_strassen`
     and `cilm18_theorem1_poly_amplification_bilinear`).
4. **Constant-Degree Exponential Amplification (`Theorem 2`, `Section 4`):**
   - Using `k(n) = ⌊γ log_2 n⌋` for explicit `γ > 0`, amplifies any `Ω(N^{β/2 + ε})` lower bound
     for constant-degree families to `exp(m^δ)` (`δ > 0`) with linear degree `≤ d₀ * m`
     (`cilm18_theorem2_const_deg_exp_amplification_strassen` and `_bilinear`).
5. **Repaired `Appendix A Lemma 16`, `[CILM18-E6]`, & Infinitely-Often `Theorem 1` (`Section 5`):**
   - Repairs `P_i → P_k` in the selector polynomial `selectorSumPoly`, carries the exact `2^{-c}`
     factor omitted in `Lemma 16`, exhibits the numeric counterexample
     `cilm18_E6_appendixA_missing_two_pow_counterexample`, proves sparse-grid log-density for
     `liftVarCount`, and deduces infinitely-often `Theorem 1` (`cilm18_theorem1_io_amplification_strassen`).
6. **Clocked `Type 0` `BMPolyTimeFn` Explicitness Bridge (`Section 6`):**
   - Formalizes bit-stream layered monomial encoding, proves bit-for-bit correspondence with
     `xTripleEquiv (2 ^ b)`, constructs a length-non-increasing 5-state streaming unlifter
     `unliftStepWord` and unary-clocked `k`-fold unlifter `unliftIterWord`, and proves via
     `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` that `unliftIterWord` and any
     composed `iterLiftCoeffOracle coeffOracle` lie unconditionally in `BMPolyTimeFn`.
-/

set_option autoImplicit false

namespace PNP.CILM18IteratedLiftingAmplificationTheorem

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.CILM18NonCommPinningAndDivCore
open PNP.CILM18AlignedAndMatrixCircuitCore

/-! ## Section 1: Exact Integer Lifting Recurrence, `[CILM18-E3]`, `VarSubst`, and `iterLiftPoly3` -/

/-- Exact variable count `N_k = 3 ^ ((3 + 3 ^ k) / 2) * n ^ (3 ^ k)` for `k`-fold base-3
variable lifting (`N_0 = 9 * n`), always an exact integer because `3 + 3 ^ k` is even. -/
def liftVarCount (n k : Nat) : Nat :=
  3 ^ ((3 + 3 ^ k) / 2) * n ^ (3 ^ k)

/-- Exact lifting base `m_k = 3 ^ ((1 + 3 ^ k) / 2) * n ^ (3 ^ k)` satisfying
`3 * m_k = N_k` and `m_k ^ 3 = N_{k + 1}`. -/
def liftBase (n k : Nat) : Nat :=
  3 ^ ((1 + 3 ^ k) / 2) * n ^ (3 ^ k)

/-- Every power of `3` is odd. -/
theorem three_pow_mod_two (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Base case `k = 0`: `liftVarCount n 0 = 9 * n`. -/
theorem liftVarCount_zero (n : Nat) : liftVarCount n 0 = 9 * n := by
  simp [liftVarCount]

/-- `liftVarCount n k` is strictly positive whenever `0 < n`. -/
theorem liftVarCount_pos {n : Nat} (hn : 0 < n) (k : Nat) : 0 < liftVarCount n k := by
  unfold liftVarCount
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hn)

/-- `liftBase n k` is strictly positive whenever `0 < n`. -/
theorem liftBase_pos {n : Nat} (hn : 0 < n) (k : Nat) : 0 < liftBase n k := by
  unfold liftBase
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hn)

/-- Exact layer-factor identity `3 * liftBase n k = liftVarCount n k`. -/
theorem three_mul_liftBase (n k : Nat) : 3 * liftBase n k = liftVarCount n k := by
  unfold liftBase liftVarCount
  have hodd := three_pow_mod_two k
  have hexp : (3 + 3 ^ k) / 2 = (1 + 3 ^ k) / 2 + 1 := by omega
  rw [hexp, Nat.pow_succ]; ring

/-- Exact cube-recurrence identity `(liftBase n k) ^ 3 = liftVarCount n (k + 1)`. -/
theorem liftBase_cube (n k : Nat) : (liftBase n k) ^ 3 = liftVarCount n (k + 1) := by
  unfold liftBase liftVarCount
  have hodd := three_pow_mod_two k
  have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hexp : (1 + 3 ^ k) / 2 * 3 = (3 + 3 ^ (k + 1)) / 2 := by omega
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, hexp, hpow3, Nat.mul_comm (3 ^ k) 3]

/-- Exact product identity: `9 * n * (∏ i ∈ Finset.range k, liftBase n i)^2 = 3^k * liftVarCount n k`. -/
theorem prod_liftBase_sq (n k : Nat) :
    9 * n * (∏ i ∈ Finset.range k, liftBase n i) ^ 2 = 3 ^ k * liftVarCount n k := by
  induction k with
  | zero =>
      simp [liftVarCount_zero]
  | succ k ih =>
      rw [Finset.prod_range_succ, Nat.mul_pow]
      calc 9 * n * ((∏ i ∈ Finset.range k, liftBase n i) ^ 2 * liftBase n k ^ 2)
          = (9 * n * (∏ i ∈ Finset.range k, liftBase n i) ^ 2) * liftBase n k ^ 2 := by ring
        _ = (3 ^ k * liftVarCount n k) * liftBase n k ^ 2 := by rw [ih]
        _ = (3 ^ k * (3 * liftBase n k)) * liftBase n k ^ 2 := by rw [three_mul_liftBase]
        _ = (3 ^ k * 3) * (liftBase n k) ^ 3 := by ring
        _ = 3 ^ (k + 1) * liftVarCount n (k + 1) := by rw [← Nat.pow_succ, liftBase_cube]

/-- Helper: product of real `rpow` over `Finset.range k`. -/
private theorem finset_prod_range_rpow (f : Nat → ℝ) (hf : ∀ i, 0 ≤ f i) (β : ℝ) (k : Nat) :
    (∏ i ∈ Finset.range k, (f i) ^ β) = (∏ i ∈ Finset.range k, f i) ^ β := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]
      have hnn : 0 ≤ ∏ i ∈ Finset.range k, f i := Finset.prod_nonneg fun i _ => hf i
      rw [Real.mul_rpow hnn (hf k)]

/-- Exact real-exponent product identity for iterated decoding overhead:
`(∏ i < k, (liftBase n i : ℝ) ^ β) * (9 * n : ℝ) ^ (β / 2) =`
`((3 : ℝ) ^ (β / 2)) ^ k * (liftVarCount n k : ℝ) ^ (β / 2)`. -/
theorem prod_liftBase_rpow {n : Nat} (hn : 0 < n) (k : Nat) {β : ℝ} (_hβ : 0 ≤ β) :
    (∏ i ∈ Finset.range k, (liftBase n i : ℝ) ^ β) * (9 * n : ℝ) ^ (β / 2) =
      ((3 : ℝ) ^ (β / 2)) ^ k * (liftVarCount n k : ℝ) ^ (β / 2) := by
  set P : ℝ := ∏ i ∈ Finset.range k, (liftBase n i : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => by exact_mod_cast liftBase_pos hn i
  have hP_nn : 0 ≤ P := le_of_lt hP_pos
  have h9n_nn : (0 : ℝ) ≤ 9 * (n : ℝ) := by positivity
  have hNk_nn : (0 : ℝ) ≤ (liftVarCount n k : ℝ) := by positivity
  have hsq : (9 * (n : ℝ)) * P ^ 2 = (3 : ℝ) ^ k * (liftVarCount n k : ℝ) := by
    have hnat := prod_liftBase_sq n k
    have hcast : ((9 * n * (∏ i ∈ Finset.range k, liftBase n i) ^ 2 : Nat) : ℝ) =
        ((3 ^ k * liftVarCount n k : Nat) : ℝ) := by exact_mod_cast hnat
    simpa [P] using hcast
  have hrpow := congrArg (fun x : ℝ => x ^ (β / 2)) hsq
  rw [Real.mul_rpow h9n_nn (sq_nonneg P), Real.mul_rpow (by positivity) hNk_nn] at hrpow
  have hP_pow : (P ^ 2) ^ (β / 2) = P ^ β := by
    rw [← Real.rpow_natCast P 2, ← Real.rpow_mul hP_nn]
    congr 1; push_cast; ring
  have h3_pow : ((3 : ℝ) ^ k) ^ (β / 2) = ((3 : ℝ) ^ (β / 2)) ^ k := by
    rw [← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by positivity),
      mul_comm (k : ℝ) (β / 2), Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [hP_pow, h3_pow] at hrpow
  have hprod_eq : (∏ i ∈ Finset.range k, (liftBase n i : ℝ) ^ β) = P ^ β :=
    finset_prod_range_rpow (fun i => (liftBase n i : ℝ)) (fun i => by positivity) β k
  rw [hprod_eq, mul_comm]
  exact hrpow

/-- **Counterexample `[CILM18-E3]` (`cilm18_E3_lemma5_formula_counterexample`):**
Refutes BOTH sign and exponent errors in the published `Lemma 5` / `Appendix A` formulas:
1. Appendix A's `3 ^ (-3/2) * (3 ^ (1/2) * n) ^ (3 ^ k)` evaluates at `n = 1, k = 0` to `1 / 3`
   (not even an integer, and strictly `< 9 = liftVarCount 1 0`) and at `n = 1, k = 1` to
   `1 ≠ 27 = liftVarCount 1 1`.
2. `Lemma 5`'s flipped exponent `3 ^ (k - 1) / 2` evaluates at `k = 2` to `3 / 2 ≠ 1 / 6 = 3 ^ (1 - 2) / 2`. -/
theorem cilm18_E3_lemma5_formula_counterexample :
    ((3 : ℝ) ^ (-(3 / 2 : ℝ)) * ((3 : ℝ) ^ (1 / 2 : ℝ) * 1) ^ (3 ^ 0) = 1 / 3 ∧
      (1 / 3 : ℝ) < (liftVarCount 1 0 : ℝ)) ∧
    ((3 : ℝ) ^ (-(3 / 2 : ℝ)) * ((3 : ℝ) ^ (1 / 2 : ℝ) * 1) ^ (3 ^ 1) = 1 ∧
      (1 : ℝ) ≠ (liftVarCount 1 1 : ℝ)) ∧
    ((3 : ℝ) ^ ((2 : Int) - 1 : ℝ) / 2 ≠ (3 : ℝ) ^ ((1 : Int) - 2 : ℝ) / 2) := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [pow_zero, pow_one, mul_one]
    rw [← Real.rpow_add h3pos]
    have hexp : -(3 / 2 : ℝ) + 1 / 2 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]; norm_num
  · simp [liftVarCount]; norm_num
  · simp only [pow_one, mul_one]
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul (le_of_lt h3pos),
      ← Real.rpow_add h3pos]
    have hexp : -(3 / 2 : ℝ) + 1 / 2 * (3 : Nat) = 0 := by norm_num
    rw [hexp, Real.rpow_zero]
  · simp [liftVarCount]
  · have h1 : (3 : ℝ) ^ ((2 : Int) - 1 : ℝ) / 2 = 3 / 2 := by
      have : ((2 : Int) - 1 : ℝ) = 1 := by norm_num
      rw [this, Real.rpow_one]
    have h2 : (3 : ℝ) ^ ((1 : Int) - 2 : ℝ) / 2 = 1 / 6 := by
      have : ((1 : Int) - 2 : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]; norm_num
    rw [h1, h2]; norm_num

/-- Variable substitution mapping each variable `Fin n` either to a scalar constant `c : F` or
to a variable `j : Fin m`. Preserves exact `NCCircuit` gate count. -/
inductive VarSubst (F : Type*) (m : Nat) : Type _
  | const (c : F)
  | var (j : Fin m)

/-- Algebra homomorphism `NCPoly F n →ₐ[F] NCPoly F m` induced by `φ : Fin n → VarSubst F m`. -/
noncomputable def ncSubstCV {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → VarSubst F m) : NCPoly F n →ₐ[F] NCPoly F m :=
  MonoidAlgebra.lift F (NCPoly F m) (FreeMonoid (Fin n))
    (FreeMonoid.lift fun i =>
      match φ i with
      | .const c => ncConst c
      | .var j => ncVar F j)

/-- `ncSubstCV` preserves scalar constants `ncConst c`. -/
@[simp] theorem ncSubstCV_ncConst {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → VarSubst F m) (c : F) :
    ncSubstCV φ (ncConst c) = ncConst c := by
  unfold ncSubstCV ncConst ncMonomial
  rw [MonoidAlgebra.lift_single]
  have h1 : FreeMonoid.ofList ([] : List (Fin n)) = 1 := rfl
  rw [h1, map_one]
  change c • (1 : NCPoly F m) = MonoidAlgebra.single (1 : FreeMonoid (Fin m)) c
  rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- `ncSubstCV` maps `ncVar F i` to `ncConst c` or `ncVar F j` according to `φ i`. -/
@[simp] theorem ncSubstCV_ncVar {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → VarSubst F m) (i : Fin n) :
    ncSubstCV φ (ncVar F i) =
      match φ i with
      | .const c => ncConst c
      | .var j => ncVar F j := by
  unfold ncSubstCV ncVar ncMonomial
  rw [MonoidAlgebra.lift_single, one_smul]
  change FreeMonoid.lift
    (fun a => match φ a with | .const c => ncConst c | .var j => ncVar F j)
    (FreeMonoid.of i) = _
  rw [FreeMonoid.lift_eval_of]
  cases φ i <;> rfl

/-- `ncSubstCV` on a monomial `ncMonomial w c`. -/
theorem ncSubstCV_ncMonomial {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → VarSubst F m) (w : List (Fin n)) (c : F) :
    ncSubstCV φ (ncMonomial w c) =
      c • (w.map fun i => match φ i with | .const a => ncConst a | .var j => ncVar F j).prod := by
  induction w generalizing c with
  | nil =>
      change ncSubstCV φ (ncConst c) = c • (1 : NCPoly F m)
      rw [ncSubstCV_ncConst]
      change MonoidAlgebra.single (1 : FreeMonoid (Fin m)) c =
        c • MonoidAlgebra.single (1 : FreeMonoid (Fin m)) (1 : F)
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  | cons a t ih =>
      have hmul : ncMonomial (a :: t) c = ncVar F a * ncMonomial t c := by
        rw [ncVar, ncMonomial_mul_ncMonomial, one_mul]; rfl
      rw [hmul, map_mul, ncSubstCV_ncVar, ih, List.map_cons, List.prod_cons, mul_smul_comm]

/-- Applying `φ : Fin n → VarSubst F m` to every gate of `C : NCCircuit F n` preserves the exact
circuit size `C.size`. -/
def ncCircuitSubstCV {F : Type*} [Semiring F] {n m : Nat}
    (φ : Fin n → VarSubst F m) (C : NCCircuit F n) : NCCircuit F m where
  size := C.size
  gate v :=
    match C.gate v with
    | .const c => .const c
    | .var i =>
        match φ i with
        | .const c => .const c
        | .var j => .var j
    | .add a b => .add a b
    | .mul a b => .mul a b
  out := C.out

/-- Gatewise evaluation correctness of `ncCircuitSubstCV`. -/
theorem ncCircuitSubstCV_evalGate {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → VarSubst F m) (C : NCCircuit F n) (v : Fin C.size) :
    (ncCircuitSubstCV φ C).evalGate v = ncSubstCV φ (C.evalGate v) := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      unfold NCCircuit.evalGate
      rw [NCCircuit.evalGateAux, NCCircuit.evalGateAux]
      cases hgate : C.gate ⟨k, hk⟩ with
      | const c => simp only [ncCircuitSubstCV, hgate, ncSubstCV_ncConst]
      | var i =>
          simp only [ncCircuitSubstCV, hgate, ncSubstCV_ncVar]
          cases hφ : φ i with
          | const c => rfl
          | var j => rfl
      | add a b =>
          simp only [ncCircuitSubstCV, hgate, map_add]
          exact congrArg₂ (· + ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
          simp only [ncCircuitSubstCV, hgate, map_mul]
          exact congrArg₂ (· * ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))

/-- Output evaluation correctness of `ncCircuitSubstCV`. -/
theorem ncCircuitSubstCV_evalOut {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → VarSubst F m) (C : NCCircuit F n) :
    (ncCircuitSubstCV φ C).evalOut = ncSubstCV φ C.evalOut :=
  ncCircuitSubstCV_evalGate φ C C.out

/-- Renaming algebra homomorphism induced by a pure variable map `g : Fin n → Fin m`. -/
noncomputable def ncRename {F : Type*} [CommSemiring F] {n m : Nat}
    (g : Fin n → Fin m) : NCPoly F n →ₐ[F] NCPoly F m :=
  ncSubstCV (fun i => .var (g i))

/-- `ncRename g` maps `ncMonomial w c` to `ncMonomial (w.map g) c`. -/
theorem ncRename_ncMonomial {F : Type*} [CommSemiring F] {n m : Nat}
    (g : Fin n → Fin m) (w : List (Fin n)) (c : F) :
    ncRename g (ncMonomial w c) = ncMonomial (w.map g) c := by
  induction w generalizing c with
  | nil =>
      change ncSubstCV (fun i => VarSubst.var (g i)) (ncConst c) = ncConst c
      exact ncSubstCV_ncConst (fun i => VarSubst.var (g i)) c
  | cons a t ih =>
      have hmul : ncMonomial (a :: t) c = ncVar F a * ncMonomial t c := by
        rw [ncVar, ncMonomial_mul_ncMonomial, one_mul]; rfl
      have hmul' : ncMonomial (g a :: t.map g) c = ncVar F (g a) * ncMonomial (t.map g) c := by
        rw [ncVar, ncMonomial_mul_ncMonomial, one_mul]; rfl
      rw [hmul, map_mul, ih]
      have hv : ncRename g (ncVar F a) = ncVar F (g a) := by simp [ncRename]
      rw [hv, List.map_cons, hmul']

/-- Composing `ncSubstCV φ` after `ncRename g` equals `ncSubstCV (fun i => φ (g i))`. -/
theorem ncSubstCV_ncRename {F : Type*} [CommSemiring F] {n m k : Nat}
    (φ : Fin m → VarSubst F k) (g : Fin n → Fin m) (f : NCPoly F n) :
    ncSubstCV φ (ncRename g f) = ncSubstCV (fun i => φ (g i)) f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih1 ih2 => simp [map_add, ih1, ih2]
  | single w c =>
      change ncSubstCV φ (ncRename g (ncMonomial (FreeMonoid.toList w) c)) =
        ncSubstCV (fun i => φ (g i)) (ncMonomial (FreeMonoid.toList w) c)
      rw [ncRename_ncMonomial, ncSubstCV_ncMonomial, ncSubstCV_ncMonomial, List.map_map]
      rfl

/-- `ncRename id f = f`. -/
theorem ncRename_id {F : Type*} [CommSemiring F] {n : Nat} (f : NCPoly F n) :
    ncRename (id : Fin n → Fin n) f = f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih1 ih2 => simp [map_add, ih1, ih2]
  | single w c =>
      change ncRename id (ncMonomial (FreeMonoid.toList w) c) = ncMonomial (FreeMonoid.toList w) c
      rw [ncRename_ncMonomial, List.map_id]

/-- `ncRename g` preserves homogeneity of every degree `d`. -/
theorem ncRename_isHomog {F : Type*} [CommSemiring F] {n m d : Nat}
    (g : Fin n → Fin m) {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    IsHomogNCPoly d (ncRename g f) := by
  have hf_sum : f = ∑ w ∈ f.coeff.support, ncMonomial (FreeMonoid.toList w) (f.coeff w) := by
    apply ncCoeff_ext; intro u
    rw [ncCoeff_sum]
    by_cases hu : FreeMonoid.ofList u ∈ f.coeff.support
    · rw [Finset.sum_eq_single (FreeMonoid.ofList u)]
      · simp only [ncCoeff_ncMonomial, FreeMonoid.toList_ofList, ↓reduceIte]; rfl
      · intro b _ hne
        have hne' : FreeMonoid.toList b ≠ u := fun h => hne (by rw [← h]; rfl)
        simp [hne']
      · intro h; exact absurd hu h
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hu
      · intro b hb
        have hne : FreeMonoid.toList b ≠ u := fun h => hu (by rw [← h]; exact hb)
        simp [hne]
  rw [hf_sum, map_sum]
  apply isHomogNCPoly_sum
  intro b hb
  rw [ncRename_ncMonomial]
  have hlen : (FreeMonoid.toList b).length = d :=
    hf (FreeMonoid.toList b) (Finsupp.mem_support_iff.mp hb)
  have hlen' : ((FreeMonoid.toList b).map g).length = d := by rw [List.length_map, hlen]
  rw [← hlen']
  exact isHomogNCPoly_ncMonomial ((FreeMonoid.toList b).map g) (f.coeff b)

/-- Exact algebra-homomorphism cast `NCPoly F n →ₐ[F] NCPoly F m` along `h : n = m`. -/
noncomputable def ncPolyCast {F : Type*} [CommSemiring F] {n m : Nat} (h : n = m) :
    NCPoly F n →ₐ[F] NCPoly F m :=
  ncRename (fun i => ⟨i.val, h ▸ i.isLt⟩)

/-- Exact size-preserving circuit cast along `h : n = m`. -/
def ncCircuitCast {F : Type*} [Semiring F] {n m : Nat} (h : n = m)
    (C : NCCircuit F n) : NCCircuit F m :=
  ncCircuitSubstCV (fun i => .var ⟨i.val, h ▸ i.isLt⟩) C

/-- `ncCircuitCast` preserves size and evaluates to `ncPolyCast h C.evalOut`. -/
theorem ncCircuitCast_evalOut {F : Type*} [CommSemiring F] {n m : Nat} (h : n = m)
    (C : NCCircuit F n) :
    (ncCircuitCast h C).size = C.size ∧ (ncCircuitCast h C).evalOut = ncPolyCast h C.evalOut :=
  ⟨rfl, ncCircuitSubstCV_evalOut _ C⟩

/-- `ncPolyCast h.symm (ncPolyCast h f) = f`. -/
theorem ncPolyCast_symm_apply {F : Type*} [CommSemiring F] {n m : Nat} (h : n = m)
    (f : NCPoly F n) :
    ncPolyCast h.symm (ncPolyCast h f) = f := by
  subst h
  unfold ncPolyCast
  have hid : (fun i : Fin n => (⟨i.val, i.isLt⟩ : Fin n)) = id := funext fun _ => Fin.ext rfl
  rw [hid, ncRename_id, ncRename_id]

/-- Embedding `NCPoly F n →ₐ[F] NCPoly F m` for `n ≤ m` (adding dummy variables). -/
noncomputable def embedVars {F : Type*} [CommSemiring F] {n m : Nat} (hle : n ≤ m) :
    NCPoly F n →ₐ[F] NCPoly F m :=
  ncRename (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)

/-- Restriction `NCPoly F m →ₐ[F] NCPoly F n` for `n ≤ m` setting variables `≥ n` to `0`. -/
noncomputable def restrictVars {F : Type*} [CommSemiring F] {n m : Nat} (_hle : n ≤ m) :
    NCPoly F m →ₐ[F] NCPoly F n :=
  ncSubstCV (fun i => if hi : i.val < n then .var ⟨i.val, hi⟩ else .const 0)

/-- `restrictVars hle (embedVars hle f) = f`. -/
theorem restrictVars_embedVars {F : Type*} [CommSemiring F] {n m : Nat} (hle : n ≤ m)
    (f : NCPoly F n) :
    restrictVars hle (embedVars hle f) = f := by
  rw [restrictVars, embedVars, ncSubstCV_ncRename]
  have hfn : (fun i : Fin n =>
      if hi : i.val < n then VarSubst.var ⟨i.val, hi⟩ else VarSubst.const (0 : F)) =
      fun i => VarSubst.var i := by
    funext i; simp [i.isLt]
  rw [hfn]
  exact ncRename_id f

/-- `embedVars hle` preserves homogeneity of every degree `d`. -/
theorem embedVars_isHomog {F : Type*} [CommSemiring F] {n m d : Nat} (hle : n ≤ m)
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    IsHomogNCPoly d (embedVars hle f) :=
  ncRename_isHomog _ hf

/-- Exact `k`-fold iterated base-3 lifting algebra homomorphism
`iterLiftPoly3 n k : NCPoly F (liftVarCount n k) →ₐ[F] NCPoly F (9 * n)`. -/
noncomputable def iterLiftPoly3 {F : Type*} [CommSemiring F] (n : Nat) :
    ∀ k : Nat, NCPoly F (liftVarCount n k) →ₐ[F] NCPoly F (9 * n)
  | 0 => ncPolyCast (liftVarCount_zero n)
  | k + 1 =>
      (iterLiftPoly3 n k).comp
        ((ncPolyCast (three_mul_liftBase n k)).comp
          ((liftPoly3 (liftBase n k)).comp (ncPolyCast (liftBase_cube n k).symm)))

/-- `iterLiftPoly3 n k` multiplies homogeneous degree by `3 ^ k`. -/
theorem iterLiftPoly3_isHomog_deg {F : Type*} [CommSemiring F] (n : Nat) :
    ∀ (k d : Nat) {f : NCPoly F (liftVarCount n k)},
      IsHomogNCPoly d f → IsHomogNCPoly (3 ^ k * d) (iterLiftPoly3 n k f)
  | 0, d, f, hf => by
      simpa [iterLiftPoly3, ncPolyCast] using ncRename_isHomog _ hf
  | k + 1, d, f, hf => by
      have h1 : IsHomogNCPoly d (ncPolyCast (liftBase_cube n k).symm f) :=
        ncRename_isHomog _ hf
      have h2 : IsHomogNCPoly (3 * d)
          (liftPoly3 (liftBase n k) (ncPolyCast (liftBase_cube n k).symm f)) :=
        liftPoly3_isHomog_deg h1
      have h3 : IsHomogNCPoly (3 * d)
          (ncPolyCast (three_mul_liftBase n k)
            (liftPoly3 (liftBase n k) (ncPolyCast (liftBase_cube n k).symm f))) :=
        ncRename_isHomog _ h2
      have h4 := iterLiftPoly3_isHomog_deg n k (3 * d) h3
      have hexp : 3 ^ k * (3 * d) = 3 ^ (k + 1) * d := by rw [Nat.pow_succ]; ring
      rwa [hexp] at h4

/-! ## Section 2: Repaired Iterated Circuit Decoding (`Lemma 5`) -/

/-- Exact product form of iterated decoding (`Lemma 5`): given any single-step decoder with
overhead `K * m ^ β`, decoding `iterLiftPoly3 n k f` from a circuit `C` on `9 * n` variables
yields a circuit `D` for `f` on `liftVarCount n k` variables with
`(D.size : ℝ) ≤ K ^ k * (∏ i < k, (liftBase n i : ℝ) ^ β) * (C.size : ℝ)`. -/
theorem cilm18_lemma5_iterated_decoding_prod {F : Type*} [CommSemiring F]
    {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hdecode : ∀ (m : Nat), 0 < m → ∀ (g : NCPoly F (m ^ 3)) (C : NCCircuit F (3 * m)),
      C.evalOut = liftPoly3 m g →
      ∃ D : NCCircuit F (m ^ 3),
        (D.size : ℝ) ≤ K * (C.size : ℝ) * (m : ℝ) ^ β ∧ D.evalOut = g)
    {n : Nat} (hn : 0 < n) :
    ∀ (k : Nat) (f : NCPoly F (liftVarCount n k)) (C : NCCircuit F (9 * n)),
      C.evalOut = iterLiftPoly3 n k f →
      ∃ D : NCCircuit F (liftVarCount n k),
        (D.size : ℝ) ≤ K ^ k * (∏ i ∈ Finset.range k, (liftBase n i : ℝ) ^ β) * (C.size : ℝ) ∧
        D.evalOut = f
  | 0, f, C, hC => by
      refine ⟨ncCircuitCast (liftVarCount_zero n).symm C, ?_, ?_⟩
      · simp [ncCircuitCast, ncCircuitSubstCV]
      · rw [(ncCircuitCast_evalOut _ C).2, hC]
        exact ncPolyCast_symm_apply (liftVarCount_zero n) f
  | k + 1, f, C, hC => by
      let f_mid : NCPoly F (liftVarCount n k) :=
        ncPolyCast (three_mul_liftBase n k)
          (liftPoly3 (liftBase n k) (ncPolyCast (liftBase_cube n k).symm f))
      have hC_mid : C.evalOut = iterLiftPoly3 n k f_mid := hC
      obtain ⟨D_mid, hD_mid_sz, hD_mid_ev⟩ :=
        cilm18_lemma5_iterated_decoding_prod hK hβ hdecode hn k f_mid C hC_mid
      let C_step : NCCircuit F (3 * liftBase n k) :=
        ncCircuitCast (three_mul_liftBase n k).symm D_mid
      have hC_step_ev : C_step.evalOut =
          liftPoly3 (liftBase n k) (ncPolyCast (liftBase_cube n k).symm f) := by
        rw [(ncCircuitCast_evalOut _ D_mid).2, hD_mid_ev]
        exact ncPolyCast_symm_apply (three_mul_liftBase n k) _
      obtain ⟨D_cube, hD_cube_sz, hD_cube_ev⟩ :=
        hdecode (liftBase n k) (liftBase_pos hn k) (ncPolyCast (liftBase_cube n k).symm f)
          C_step hC_step_ev
      let D_out : NCCircuit F (liftVarCount n (k + 1)) :=
        ncCircuitCast (liftBase_cube n k) D_cube
      refine ⟨D_out, ?_, ?_⟩
      · have hD_out_sz : (D_out.size : ℝ) = (D_cube.size : ℝ) := by
          simp [D_out, ncCircuitCast, ncCircuitSubstCV]
        have hC_step_sz : (C_step.size : ℝ) = (D_mid.size : ℝ) := by
          simp [C_step, ncCircuitCast, ncCircuitSubstCV]
        rw [hD_out_sz, Finset.prod_range_succ, pow_succ K k]
        have hmk_nn : (0 : ℝ) ≤ (liftBase n k : ℝ) ^ β := by positivity
        calc (D_cube.size : ℝ)
            ≤ K * (C_step.size : ℝ) * (liftBase n k : ℝ) ^ β := hD_cube_sz
          _ = K * (D_mid.size : ℝ) * (liftBase n k : ℝ) ^ β := by rw [hC_step_sz]
          _ ≤ K * (K ^ k * (∏ i ∈ Finset.range k, (liftBase n i : ℝ) ^ β) * (C.size : ℝ)) *
                (liftBase n k : ℝ) ^ β := by
                have h1 := mul_le_mul_of_nonneg_left hD_mid_sz hK
                exact mul_le_mul_of_nonneg_right h1 hmk_nn
          _ = K ^ k * K * ((∏ i ∈ Finset.range k, (liftBase n i : ℝ) ^ β) *
                (liftBase n k : ℝ) ^ β) * (C.size : ℝ) := by ring
      · rw [(ncCircuitCast_evalOut _ D_cube).2, hD_cube_ev]
        exact ncPolyCast_symm_apply (liftBase_cube n k).symm f

/-- **Repaired `Lemma 5` (General Closed-Form Bound, `cilm18_lemma5_iterated_decoding_general`):**
For EVERY `n ≥ 1`, `k : Nat`, `K ≥ 0`, `β ≥ 0`, and any circuit `C` on `9 * n` variables computing
`iterLiftPoly3 n k f`, there exists a circuit `D` computing `f` on `liftVarCount n k` variables with
`(D.size : ℝ) * (9 * n : ℝ) ^ (β / 2) ≤ (K * 3 ^ (β / 2)) ^ k * (liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ)`. -/
theorem cilm18_lemma5_iterated_decoding_general {F : Type*} [CommSemiring F]
    {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hdecode : ∀ (m : Nat), 0 < m → ∀ (g : NCPoly F (m ^ 3)) (C : NCCircuit F (3 * m)),
      C.evalOut = liftPoly3 m g →
      ∃ D : NCCircuit F (m ^ 3),
        (D.size : ℝ) ≤ K * (C.size : ℝ) * (m : ℝ) ^ β ∧ D.evalOut = g)
    {n : Nat} (hn : 0 < n) (k : Nat) (f : NCPoly F (liftVarCount n k))
    (C : NCCircuit F (9 * n)) (hC : C.evalOut = iterLiftPoly3 n k f) :
    ∃ D : NCCircuit F (liftVarCount n k),
      (D.size : ℝ) * (9 * n : ℝ) ^ (β / 2) ≤
        (K * (3 : ℝ) ^ (β / 2)) ^ k * (liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ) ∧
      D.evalOut = f := by
  obtain ⟨D, hD_sz, hD_ev⟩ := cilm18_lemma5_iterated_decoding_prod hK hβ hdecode hn k f C hC
  refine ⟨D, ?_, hD_ev⟩
  have h9n_nn : (0 : ℝ) ≤ (9 * n : ℝ) ^ (β / 2) := by positivity
  calc (D.size : ℝ) * (9 * n : ℝ) ^ (β / 2)
      ≤ (K ^ k * (∏ i ∈ Finset.range k, (liftBase n i : ℝ) ^ β) * (C.size : ℝ)) *
          (9 * n : ℝ) ^ (β / 2) := mul_le_mul_of_nonneg_right hD_sz h9n_nn
    _ = K ^ k * ((∏ i ∈ Finset.range k, (liftBase n i : ℝ) ^ β) * (9 * n : ℝ) ^ (β / 2)) *
          (C.size : ℝ) := by ring
    _ = K ^ k * (((3 : ℝ) ^ (β / 2)) ^ k * (liftVarCount n k : ℝ) ^ (β / 2)) * (C.size : ℝ) := by
          rw [prod_liftBase_rpow hn k hβ]
    _ = (K * (3 : ℝ) ^ (β / 2)) ^ k * (liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ) := by
          rw [mul_pow]; ring

/-- Clean absorption form of `Lemma 5`: whenever `(K * 3 ^ (β / 2)) ^ k ≤ (9 * n) ^ (β / 2)`,
the decoded circuit satisfies `(D.size : ℝ) ≤ (liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ)`. -/
theorem cilm18_lemma5_clean_absorption {F : Type*} [CommSemiring F]
    {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hdecode : ∀ (m : Nat), 0 < m → ∀ (g : NCPoly F (m ^ 3)) (C : NCCircuit F (3 * m)),
      C.evalOut = liftPoly3 m g →
      ∃ D : NCCircuit F (m ^ 3),
        (D.size : ℝ) ≤ K * (C.size : ℝ) * (m : ℝ) ^ β ∧ D.evalOut = g)
    {n : Nat} (hn : 0 < n) (k : Nat)
    (habsorb : (K * (3 : ℝ) ^ (β / 2)) ^ k ≤ (9 * n : ℝ) ^ (β / 2))
    (f : NCPoly F (liftVarCount n k)) (C : NCCircuit F (9 * n))
    (hC : C.evalOut = iterLiftPoly3 n k f) :
    ∃ D : NCCircuit F (liftVarCount n k),
      (D.size : ℝ) ≤ (liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ) ∧
      D.evalOut = f := by
  obtain ⟨D, hD_sz, hD_ev⟩ := cilm18_lemma5_iterated_decoding_general hK hβ hdecode hn k f C hC
  refine ⟨D, ?_, hD_ev⟩
  have h9n_pos : (0 : ℝ) < (9 * n : ℝ) ^ (β / 2) := by positivity
  have hbound : (D.size : ℝ) * (9 * n : ℝ) ^ (β / 2) ≤
      ((liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ)) * (9 * n : ℝ) ^ (β / 2) := by
    have hnn : (0 : ℝ) ≤ (liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ) := by positivity
    calc (D.size : ℝ) * (9 * n : ℝ) ^ (β / 2)
        ≤ (K * (3 : ℝ) ^ (β / 2)) ^ k * ((liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ)) := by
            linarith
      _ ≤ (9 * n : ℝ) ^ (β / 2) * ((liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ)) :=
            mul_le_mul_of_nonneg_right habsorb hnn
      _ = ((liftVarCount n k : ℝ) ^ (β / 2) * (C.size : ℝ)) * (9 * n : ℝ) ^ (β / 2) := by ring
  exact le_of_mul_le_mul_right hbound h9n_pos

/-- **Unconditional Strassen `Lemma 5` (`cilm18_lemma5_iterated_lifting_strassen`):**
Over EVERY `[CommRing F]` (hence EVERY field of characteristic `0, 2, 3, 5, p`), `k`-fold lifting
amplifies circuit complexity with exponent `β = Real.logb 2 7` and explicit overhead constant
`5355`. -/
theorem cilm18_lemma5_iterated_lifting_strassen {F : Type*} [CommRing F]
    {n : Nat} (hn : 0 < n) (k : Nat) (f : NCPoly F (liftVarCount n k))
    (C : NCCircuit F (9 * n)) (hC : C.evalOut = iterLiftPoly3 n k f) :
    ∃ D : NCCircuit F (liftVarCount n k),
      (D.size : ℝ) * (9 * n : ℝ) ^ (Real.logb 2 7 / 2) ≤
        (5355 * (3 : ℝ) ^ (Real.logb 2 7 / 2)) ^ k *
          (liftVarCount n k : ℝ) ^ (Real.logb 2 7 / 2) * (C.size : ℝ) ∧
      D.evalOut = f := by
  have hβ : 0 ≤ Real.logb 2 7 := Real.logb_nonneg (by norm_num) (by norm_num)
  exact cilm18_lemma5_iterated_decoding_general (K := 5355) (β := Real.logb 2 7)
    (by norm_num) hβ
    (fun m hm g C' hC' =>
      let ⟨D, _, hsz, hev⟩ := cilm18_lemma4_circuit_decoding_strassen hm g C' hC'
      ⟨D, hsz, hev⟩)
    hn k f C hC

/-- **General Bilinear `Lemma 5` (`cilm18_lemma5_iterated_lifting_bilinear`):**
For ANY order-preserving `S : BilinMatMulScheme F b R` (`2 ≤ b`, `b ^ 2 < R`) over ANY
`[CommSemiring F]`, `k`-fold lifting decodes with exponent `β = Real.logb b R` and explicit
overhead constant `bilinDecodingConst b R`. -/
theorem cilm18_lemma5_iterated_lifting_bilinear {F : Type*} [CommSemiring F] {b R : Nat}
    (S : BilinMatMulScheme F b R) (hb : 2 ≤ b) (hR : b ^ 2 < R)
    {n : Nat} (hn : 0 < n) (k : Nat) (f : NCPoly F (liftVarCount n k))
    (C : NCCircuit F (9 * n)) (hC : C.evalOut = iterLiftPoly3 n k f) :
    ∃ D : NCCircuit F (liftVarCount n k),
      (D.size : ℝ) * (9 * n : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ) / 2) ≤
        ((bilinDecodingConst b R : ℝ) * (3 : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ) / 2)) ^ k *
          (liftVarCount n k : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ) / 2) * (C.size : ℝ) ∧
      D.evalOut = f := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by nlinarith)
  have hβ : 0 ≤ Real.logb (b : ℝ) (R : ℝ) := Real.logb_nonneg hb1 hR1
  exact cilm18_lemma5_iterated_decoding_general
    (K := (bilinDecodingConst b R : ℝ)) (β := Real.logb (b : ℝ) (R : ℝ))
    (by positivity) hβ
    (fun m hm g C' hC' =>
      let ⟨D, _, hsz, hev⟩ := cilm18_lemma4_circuit_decoding_bilinear hm S hb hR g C' hC'
      ⟨D, hsz, hev⟩)
    hn k f C hC

/-! ## Section 3: Arbitrary Polynomial Hardness Amplification (`Theorem 1`) -/

/-- Helper: for every `B : ℝ` and `δ > 0`, there exists `M : Nat` such that `B ≤ m ^ δ` for all
`m ≥ M`. -/
private theorem exists_nat_rpow_ge (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : Nat, ∀ m : Nat, M ≤ m → B ≤ (m : ℝ) ^ δ := by
  let B' : ℝ := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  refine ⟨Nat.ceil (B' ^ (1 / δ)) + 1, fun m hm => ?_⟩
  have h1 : B' ^ (1 / δ) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (B' ^ (1 / δ)) ≤ m by omega))
  have h2 : (B' ^ (1 / δ)) ^ δ ≤ (m : ℝ) ^ δ :=
    Real.rpow_le_rpow (by positivity) h1 (le_of_lt hδ)
  rw [← Real.rpow_mul (le_of_lt hB'), one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one] at h2
  exact le_trans (le_max_left B 1) h2

/-- Helper: `m / 9 ≥ 1` and `(m : ℝ) / 18 ≤ ((m / 9 : Nat) : ℝ)` whenever `18 ≤ m`. -/
private theorem div_nine_ge_div_eighteen {m : Nat} (hm : 18 ≤ m) :
    (m : ℝ) / 18 ≤ ((m / 9 : Nat) : ℝ) := by
  have hnat : m ≤ 18 * (m / 9) := by omega
  have hreal : (m : ℝ) ≤ 18 * ((m / 9 : Nat) : ℝ) := by exact_mod_cast hnat
  linarith

/-- Padded `k`-fold lifted polynomial on `m` variables: embeds `iterLiftPoly3 (m / 9) k (P (N_k))`
from `9 * (m / 9)` variables into `m` variables (`0` for `m < 9`). -/
noncomputable def paddedIterLift {F : Type*} [CommSemiring F]
    (P : ∀ N : Nat, NCPoly F N) (k m : Nat) : NCPoly F m :=
  if 9 ≤ m then
    embedVars (Nat.mul_div_le m 9) (iterLiftPoly3 (m / 9) k (P (liftVarCount (m / 9) k)))
  else 0

/-- Restricting a circuit computing `paddedIterLift P k m` (`9 ≤ m`) yields an equal-size circuit
on `9 * (m / 9)` variables computing `iterLiftPoly3 (m / 9) k (P (liftVarCount (m / 9) k))`. -/
theorem paddedIterLift_restrict_circuit {F : Type*} [CommSemiring F]
    (P : ∀ N : Nat, NCPoly F N) {k m : Nat} (hm : 9 ≤ m)
    (C : NCCircuit F m) (hC : C.evalOut = paddedIterLift P k m) :
    ∃ C' : NCCircuit F (9 * (m / 9)),
      C'.size = C.size ∧
      C'.evalOut = iterLiftPoly3 (m / 9) k (P (liftVarCount (m / 9) k)) := by
  refine ⟨ncCircuitSubstCV
      (fun i => if hi : i.val < 9 * (m / 9) then .var ⟨i.val, hi⟩ else .const 0) C,
    rfl, ?_⟩
  rw [ncCircuitSubstCV_evalOut, hC]
  simp only [paddedIterLift, hm, ↓reduceIte]
  exact restrictVars_embedVars (Nat.mul_div_le m 9) _

/-- `paddedIterLift P k m` is homogeneous of degree `3 ^ k * degP (liftVarCount (m / 9) k)`
whenever `P` is homogeneous of degree `degP`. -/
theorem paddedIterLift_isHomog {F : Type*} [CommSemiring F]
    (P : ∀ N : Nat, NCPoly F N) (degP : Nat → Nat)
    (hP : ∀ N, IsHomogNCPoly (degP N) (P N)) (k m : Nat) :
    IsHomogNCPoly (if 9 ≤ m then 3 ^ k * degP (liftVarCount (m / 9) k) else 0)
      (paddedIterLift P k m) := by
  by_cases hm : 9 ≤ m
  · simp only [paddedIterLift, hm, ↓reduceIte]
    exact embedVars_isHomog _ (iterLiftPoly3_isHomog_deg (m / 9) k _ (hP _))
  · simp only [paddedIterLift, hm, ↓reduceIte]
    exact isHomogNCPoly_zero 0

/-- Helper: `n ^ (3 ^ k) ≤ liftVarCount n k` for all `n, k`. -/
theorem pow_three_pow_le_liftVarCount (n k : Nat) : n ^ (3 ^ k) ≤ liftVarCount n k := by
  unfold liftVarCount
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

/-- Helper: `liftVarCount n k ≤ 3 ^ ((3 + 3 ^ k) / 2) * m ^ (3 ^ k)` whenever `n ≤ m`. -/
theorem liftVarCount_le_of_le {n m : Nat} (hnm : n ≤ m) (k : Nat) :
    liftVarCount n k ≤ 3 ^ ((3 + 3 ^ k) / 2) * m ^ (3 ^ k) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm _)

/-- **General `Theorem 1` (`cilm18_theorem1_poly_amplification_general`):**
If a `poly(N)`-degree homogeneous polynomial family `P` requires non-commutative circuits of size
`α * N ^ (β / 2 + ε)` (`α, β, ε > 0`) for all `N ≥ N₀`, and single-step decoding has overhead
`K * m ^ β`, then for EVERY target exponent `c ≥ 1`, there exists a constant `k : Nat` such that
the lifted family `Q = paddedIterLift P k` has `poly(m)` homogeneous degree and requires
non-commutative circuit size at least `m ^ c` for all sufficiently large `m`. -/
theorem cilm18_theorem1_poly_amplification_general {F : Type*} [CommSemiring F]
    {K β α ε : ℝ} (hK : 1 ≤ K) (hβ : 0 < β) (hα : 0 < α) (hε : 0 < ε)
    (hdecode : ∀ (m : Nat), 0 < m → ∀ (g : NCPoly F (m ^ 3)) (C : NCCircuit F (3 * m)),
      C.evalOut = liftPoly3 m g →
      ∃ D : NCCircuit F (m ^ 3),
        (D.size : ℝ) ≤ K * (C.size : ℝ) * (m : ℝ) ^ β ∧ D.evalOut = g)
    (P : ∀ N : Nat, NCPoly F N) (degP : Nat → Nat)
    (hP_homog : ∀ N, IsHomogNCPoly (degP N) (P N))
    {C_d a : ℝ} (hCd : 0 ≤ C_d) (ha : 0 ≤ a)
    (hdegP : ∀ N : Nat, 1 ≤ N → (degP N : ℝ) ≤ C_d * (N : ℝ) ^ a)
    (N₀ : Nat)
    (hlb : ∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
      α * (N : ℝ) ^ (β / 2 + ε) ≤ (C.size : ℝ))
    {c : ℝ} (_hc : 1 ≤ c) :
    ∃ (k : Nat) (degQ : Nat → Nat) (D_Q a_Q : ℝ) (M₀ : Nat),
      0 ≤ D_Q ∧ 0 ≤ a_Q ∧
      (∀ m, IsHomogNCPoly (degQ m) (paddedIterLift P k m)) ∧
      (∀ m, 9 ≤ m → (degQ m : ℝ) ≤ D_Q * (m : ℝ) ^ a_Q) ∧
      (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedIterLift P k m →
        (m : ℝ) ^ c ≤ (C.size : ℝ)) := by
  -- Choose constant `k` so that `3 ^ k * ε ≥ c + 1`:
  let k : Nat := Nat.ceil ((c + 1) / ε)
  have hk_ge : c + 1 ≤ (3 ^ k : Nat) * ε := by
    have hpow_ge : k ≤ 3 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))
    have h1 : (c + 1) / ε ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) ≤ ((3 ^ k : Nat) : ℝ) := by exact_mod_cast hpow_ge
    have h3 : (c + 1) / ε ≤ ((3 ^ k : Nat) : ℝ) := le_trans h1 h2
    exact (div_le_iff₀ hε).mp h3
  let degQ : Nat → Nat := fun m => if 9 ≤ m then 3 ^ k * degP (liftVarCount (m / 9) k) else 0
  let D_Q : ℝ := ((3 ^ k : Nat) : ℝ) * C_d * ((3 ^ ((3 + 3 ^ k) / 2) : Nat) : ℝ) ^ a
  let a_Q : ℝ := a * ((3 ^ k : Nat) : ℝ)
  -- Threshold `n₁` so `(K * 3 ^ (β / 2)) ^ k ≤ (9 * n) ^ (β / 2)` for all `n ≥ n₁`:
  obtain ⟨n₁, hn₁⟩ := exists_nat_rpow_ge ((K * (3 : ℝ) ^ (β / 2)) ^ k) (by positivity : 0 < β / 2)
  -- Threshold `M₁` so `(18 : ℝ) ^ (c + 1) / α ≤ m` for all `m ≥ M₁`:
  let M₁ : Nat := Nat.ceil ((18 : ℝ) ^ (c + 1) / α) + 1
  let M₀ : Nat := max (max 18 (9 * max n₁ (max N₀ 1))) M₁
  refine ⟨k, degQ, D_Q, a_Q, M₀, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro m; exact paddedIterLift_isHomog P degP hP_homog k m
  · intro m hm
    have hn_pos : 1 ≤ m / 9 := by omega
    have hNk_pos : 1 ≤ liftVarCount (m / 9) k := liftVarCount_pos hn_pos k
    have hNk_le : (liftVarCount (m / 9) k : ℝ) ≤
        ((3 ^ ((3 + 3 ^ k) / 2) : Nat) : ℝ) * (m : ℝ) ^ (3 ^ k) := by
      exact_mod_cast liftVarCount_le_of_le (Nat.div_le_self m 9) k
    simp only [degQ, hm, ↓reduceIte, Nat.cast_mul]
    have h1 : (degP (liftVarCount (m / 9) k) : ℝ) ≤ C_d * (liftVarCount (m / 9) k : ℝ) ^ a :=
      hdegP _ hNk_pos
    have h2 : (liftVarCount (m / 9) k : ℝ) ^ a ≤
        (((3 ^ ((3 + 3 ^ k) / 2) : Nat) : ℝ) * (m : ℝ) ^ (3 ^ k)) ^ a :=
      Real.rpow_le_rpow (by positivity) hNk_le ha
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (m : ℝ),
      ← Real.rpow_mul (by positivity)] at h2
    have h3 : C_d * (liftVarCount (m / 9) k : ℝ) ^ a ≤
        C_d * (((3 ^ ((3 + 3 ^ k) / 2) : Nat) : ℝ) ^ a * (m : ℝ) ^ (a * ((3 ^ k : Nat) : ℝ))) := by
      have hcomm : ((3 ^ k : Nat) : ℝ) * a = a * ((3 ^ k : Nat) : ℝ) := mul_comm _ _
      rw [hcomm] at h2
      exact mul_le_mul_of_nonneg_left h2 hCd
    calc ((3 ^ k : Nat) : ℝ) * (degP (liftVarCount (m / 9) k) : ℝ)
        ≤ ((3 ^ k : Nat) : ℝ) * (C_d * (liftVarCount (m / 9) k : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((3 ^ k : Nat) : ℝ) * (C_d * (((3 ^ ((3 + 3 ^ k) / 2) : Nat) : ℝ) ^ a *
            (m : ℝ) ^ (a * ((3 ^ k : Nat) : ℝ)))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = D_Q * (m : ℝ) ^ a_Q := by dsimp only [D_Q, a_Q]; ring
  · intro m hm C hC
    have hm18 : 18 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hm9 : 9 ≤ m := by omega
    let n := m / 9
    have hn_ge : max n₁ (max N₀ 1) ≤ n := by
      have h9m : 9 * max n₁ (max N₀ 1) ≤ m :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
      omega
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < max N₀ 1)
      (le_trans (le_max_right _ _) hn_ge)
    have hn_ge_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn_ge
    have hn_ge_N0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge)
    have hNk_ge_N0 : N₀ ≤ liftVarCount n k := by
      have h1 : n ≤ n ^ (3 ^ k) := Nat.le_self_pow (by exact Nat.ne_of_gt (Nat.pow_pos (by decide))) n
      exact le_trans hn_ge_N0 (le_trans h1 (pow_three_pow_le_liftVarCount n k))
    -- Absorb `(K * 3^(β/2))^k ≤ (9 * n)^(β/2)`:
    have habsorb : (K * (3 : ℝ) ^ (β / 2)) ^ k ≤ (9 * n : ℝ) ^ (β / 2) := by
      have h9n : n₁ ≤ 9 * n := by omega
      have h := hn₁ (9 * n) h9n
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h
    obtain ⟨C', hC'_sz, hC'_ev⟩ := paddedIterLift_restrict_circuit P hm9 C hC
    obtain ⟨D, hD_sz, hD_ev⟩ :=
      cilm18_lemma5_clean_absorption (le_trans zero_le_one hK) (le_of_lt hβ) hdecode hn_pos k
        habsorb (P (liftVarCount n k)) C' hC'_ev
    have hD_lb := hlb (liftVarCount n k) hNk_ge_N0 D hD_ev
    have hNk_pos : (0 : ℝ) < (liftVarCount n k : ℝ) := by exact_mod_cast liftVarCount_pos hn_pos k
    have hNk_half_pos : (0 : ℝ) < (liftVarCount n k : ℝ) ^ (β / 2) := by positivity
    rw [Real.rpow_add hNk_pos] at hD_lb
    have hC'_ge : α * (liftVarCount n k : ℝ) ^ ε ≤ (C'.size : ℝ) := by
      have hprod : (α * (liftVarCount n k : ℝ) ^ ε) * (liftVarCount n k : ℝ) ^ (β / 2) ≤
          (C'.size : ℝ) * (liftVarCount n k : ℝ) ^ (β / 2) := by
        calc (α * (liftVarCount n k : ℝ) ^ ε) * (liftVarCount n k : ℝ) ^ (β / 2)
            = α * ((liftVarCount n k : ℝ) ^ (β / 2) * (liftVarCount n k : ℝ) ^ ε) := by ring
          _ ≤ (D.size : ℝ) := hD_lb
          _ ≤ (liftVarCount n k : ℝ) ^ (β / 2) * (C'.size : ℝ) := hD_sz
          _ = (C'.size : ℝ) * (liftVarCount n k : ℝ) ^ (β / 2) := by ring
      exact le_of_mul_le_mul_right hprod hNk_half_pos
    -- Lower bound `(liftVarCount n k : ℝ) ^ ε ≥ (m / 18) ^ (c + 1)`:
    have hm18_ge1 : (1 : ℝ) ≤ (m : ℝ) / 18 := by
      have : (18 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm18
      linarith
    have hn_ge_m18 : (m : ℝ) / 18 ≤ (n : ℝ) := div_nine_ge_div_eighteen hm18
    have hNk_ge_pow : ((m : ℝ) / 18) ^ (3 ^ k) ≤ (liftVarCount n k : ℝ) := by
      have h1 : ((m : ℝ) / 18) ^ (3 ^ k) ≤ (n : ℝ) ^ (3 ^ k) :=
        pow_le_pow_left₀ (by positivity) hn_ge_m18 _
      have h2 : (n : ℝ) ^ (3 ^ k) ≤ (liftVarCount n k : ℝ) := by
        exact_mod_cast pow_three_pow_le_liftVarCount n k
      exact le_trans h1 h2
    have hNk_eps : ((m : ℝ) / 18) ^ (c + 1) ≤ (liftVarCount n k : ℝ) ^ ε := by
      have h1 : (((m : ℝ) / 18) ^ (3 ^ k)) ^ ε ≤ (liftVarCount n k : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) hNk_ge_pow (le_of_lt hε)
      rw [← Real.rpow_natCast ((m : ℝ) / 18), ← Real.rpow_mul (by positivity)] at h1
      have h2 : ((m : ℝ) / 18) ^ (c + 1) ≤ ((m : ℝ) / 18) ^ (((3 ^ k : Nat) : ℝ) * ε) :=
        Real.rpow_le_rpow_of_exponent_le hm18_ge1 hk_ge
      exact le_trans h2 h1
    have hm_ge_M1 : (18 : ℝ) ^ (c + 1) / α ≤ (m : ℝ) := by
      have hM1 : M₁ ≤ m := le_trans (le_max_right _ _) hm
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil ((18 : ℝ) ^ (c + 1) / α) ≤ m by omega))
    have hcoeff_ge1 : (1 : ℝ) ≤ α * (m : ℝ) / (18 : ℝ) ^ (c + 1) := by
      have h18pos : (0 : ℝ) < (18 : ℝ) ^ (c + 1) := by positivity
      rw [one_le_div h18pos]
      have hmul := (div_le_iff₀ hα).mp hm_ge_M1
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hfinal : (m : ℝ) ^ c ≤ α * ((m : ℝ) / 18) ^ (c + 1) := by
      rw [Real.div_rpow (le_of_lt hm_pos) (by positivity), Real.rpow_add hm_pos, Real.rpow_one]
      have : α * ((m : ℝ) ^ c * (m : ℝ) / (18 : ℝ) ^ (c + 1)) =
          (α * (m : ℝ) / (18 : ℝ) ^ (c + 1)) * (m : ℝ) ^ c := by ring
      rw [this]
      exact le_mul_of_one_le_left (by positivity) hcoeff_ge1
    have hC_eq : (C'.size : ℝ) = (C.size : ℝ) := by exact_mod_cast hC'_sz
    calc (m : ℝ) ^ c
        ≤ α * ((m : ℝ) / 18) ^ (c + 1) := hfinal
      _ ≤ α * (liftVarCount n k : ℝ) ^ ε := mul_le_mul_of_nonneg_left hNk_eps (le_of_lt hα)
      _ ≤ (C'.size : ℝ) := hC'_ge
      _ = (C.size : ℝ) := hC_eq

/-- **Unconditional Strassen `Theorem 1` (`cilm18_theorem1_poly_amplification_strassen`):**
Over EVERY `[CommRing F]` (every field of characteristic `0, 2, 3, 5, p`), any `poly(N)`-degree
homogeneous family with an `Ω(N ^ ((log_2 7) / 2 + ε))` non-commutative circuit lower bound
amplifies via constant-depth iterated lifting to an `Ω(m ^ c)` lower bound for every `c ≥ 1`
while keeping `poly(m)` degree. -/
theorem cilm18_theorem1_poly_amplification_strassen {F : Type*} [CommRing F]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (P : ∀ N : Nat, NCPoly F N) (degP : Nat → Nat)
    (hP_homog : ∀ N, IsHomogNCPoly (degP N) (P N))
    {C_d a : ℝ} (hCd : 0 ≤ C_d) (ha : 0 ≤ a)
    (hdegP : ∀ N : Nat, 1 ≤ N → (degP N : ℝ) ≤ C_d * (N : ℝ) ^ a)
    (N₀ : Nat)
    (hlb : ∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
      α * (N : ℝ) ^ (Real.logb 2 7 / 2 + ε) ≤ (C.size : ℝ))
    {c : ℝ} (hc : 1 ≤ c) :
    ∃ (k : Nat) (degQ : Nat → Nat) (D_Q a_Q : ℝ) (M₀ : Nat),
      0 ≤ D_Q ∧ 0 ≤ a_Q ∧
      (∀ m, IsHomogNCPoly (degQ m) (paddedIterLift P k m)) ∧
      (∀ m, 9 ≤ m → (degQ m : ℝ) ≤ D_Q * (m : ℝ) ^ a_Q) ∧
      (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedIterLift P k m →
        (m : ℝ) ^ c ≤ (C.size : ℝ)) := by
  have hβ : 0 < Real.logb 2 7 := Real.logb_pos (by norm_num) (by norm_num)
  exact cilm18_theorem1_poly_amplification_general (K := 5355) (β := Real.logb 2 7)
    (by norm_num) hβ hα hε
    (fun m hm g C' hC' =>
      let ⟨D, _, hsz, hev⟩ := cilm18_lemma4_circuit_decoding_strassen hm g C' hC'
      ⟨D, hsz, hev⟩)
    P degP hP_homog hCd ha hdegP N₀ hlb hc

/-- **General Bilinear `Theorem 1` (`cilm18_theorem1_poly_amplification_bilinear`):**
For ANY order-preserving `S : BilinMatMulScheme F b R` (`2 ≤ b`, `b ^ 2 < R`) over ANY
`[CommSemiring F]`, any `Ω(N ^ ((log_b R) / 2 + ε))` lower bound for `poly(N)`-degree families
amplifies to `Ω(m ^ c)` for every `c ≥ 1` while preserving `poly(m)` degree. -/
theorem cilm18_theorem1_poly_amplification_bilinear {F : Type*} [CommSemiring F] {b R : Nat}
    (S : BilinMatMulScheme F b R) (hb : 2 ≤ b) (hR : b ^ 2 < R)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (P : ∀ N : Nat, NCPoly F N) (degP : Nat → Nat)
    (hP_homog : ∀ N, IsHomogNCPoly (degP N) (P N))
    {C_d a : ℝ} (hCd : 0 ≤ C_d) (ha : 0 ≤ a)
    (hdegP : ∀ N : Nat, 1 ≤ N → (degP N : ℝ) ≤ C_d * (N : ℝ) ^ a)
    (N₀ : Nat)
    (hlb : ∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
      α * (N : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ) / 2 + ε) ≤ (C.size : ℝ))
    {c : ℝ} (hc : 1 ≤ c) :
    ∃ (k : Nat) (degQ : Nat → Nat) (D_Q a_Q : ℝ) (M₀ : Nat),
      0 ≤ D_Q ∧ 0 ≤ a_Q ∧
      (∀ m, IsHomogNCPoly (degQ m) (paddedIterLift P k m)) ∧
      (∀ m, 9 ≤ m → (degQ m : ℝ) ≤ D_Q * (m : ℝ) ^ a_Q) ∧
      (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedIterLift P k m →
        (m : ℝ) ^ c ≤ (C.size : ℝ)) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by nlinarith)
  have hβ : 0 < Real.logb (b : ℝ) (R : ℝ) := Real.logb_pos hb1 hR1
  have hK1 : (1 : ℝ) ≤ (bilinDecodingConst b R : ℝ) := by
    have : 1 ≤ bilinDecodingConst b R := by
      unfold bilinDecodingConst
      have hR_pos : 0 < R := by nlinarith
      exact Nat.mul_pos (Nat.mul_pos (by decide) hR_pos) (by omega)
    exact_mod_cast this
  exact cilm18_theorem1_poly_amplification_general
    (K := (bilinDecodingConst b R : ℝ)) (β := Real.logb (b : ℝ) (R : ℝ))
    hK1 hβ hα hε
    (fun m hm g C' hC' =>
      let ⟨D, _, hsz, hev⟩ := cilm18_lemma4_circuit_decoding_bilinear hm S hb hR g C' hC'
      ⟨D, hsz, hev⟩)
    P degP hP_homog hCd ha hdegP N₀ hlb hc

/-! ## Section 4: Constant-Degree Exponential Amplification (`Theorem 2`) -/

/-- Depth schedule `k(n) = ⌊γ * log_2 n⌋` for `Theorem 2`. -/
noncomputable def expAmpDepth (γ : ℝ) (n : Nat) : Nat :=
  Nat.floor (γ * Real.logb 2 (n : ℝ))

/-- Variable-depth padded lifted family for `Theorem 2`. -/
noncomputable def paddedVarDepthLift {F : Type*} [CommSemiring F]
    (P : ∀ N : Nat, NCPoly F N) (γ : ℝ) (m : Nat) : NCPoly F m :=
  paddedIterLift P (expAmpDepth γ (m / 9)) m

/-- Helper: `a ^ (Nat.floor (γ * log_2 n)) ≤ n ^ (γ * log_2 a)` for `1 < a`, `0 ≤ γ`, `1 ≤ n`. -/
private theorem rpow_floor_logb_le {a γ : ℝ} (ha : 1 < a) (hγ : 0 ≤ γ)
    {n : Nat} (hn : 1 ≤ n) :
    a ^ (expAmpDepth γ n) ≤ (n : ℝ) ^ (γ * Real.logb 2 a) := by
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  have hlog_n : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
  have hlog_a : 0 ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) (le_of_lt ha)
  have hfl : (expAmpDepth γ n : ℝ) ≤ γ * Real.logb 2 (n : ℝ) :=
    Nat.floor_le (mul_nonneg hγ hlog_n)
  have hbase_a : (2 : ℝ) ^ (Real.logb 2 a) = a :=
    Real.rpow_logb (by norm_num) (by norm_num) ha_pos
  have hbase_n : (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) = (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  calc a ^ (expAmpDepth γ n)
      = a ^ (expAmpDepth γ n : ℝ) := (Real.rpow_natCast a _).symm
    _ ≤ a ^ (γ * Real.logb 2 (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (le_of_lt ha) hfl
    _ = ((2 : ℝ) ^ (Real.logb 2 a)) ^ (γ * Real.logb 2 (n : ℝ)) := by rw [hbase_a]
    _ = (2 : ℝ) ^ (Real.logb 2 a * (γ * Real.logb 2 (n : ℝ))) :=
          (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * (γ * Real.logb 2 a)) := by ring_nf
    _ = ((2 : ℝ) ^ (Real.logb 2 (n : ℝ))) ^ (γ * Real.logb 2 a) :=
          Real.rpow_mul (by norm_num) _ _
    _ = (n : ℝ) ^ (γ * Real.logb 2 a) := by rw [hbase_n]

/-- Helper: `(1 / 3) * n ^ (γ * log_2 3) ≤ 3 ^ (expAmpDepth γ n)` for `0 ≤ γ`, `1 ≤ n`. -/
private theorem three_pow_expAmpDepth_ge {γ : ℝ} (_hγ : 0 ≤ γ) {n : Nat} (hn : 1 ≤ n) :
    (1 / 3 : ℝ) * (n : ℝ) ^ (γ * Real.logb 2 3) ≤ (3 : ℝ) ^ (expAmpDepth γ n) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  have hfl : γ * Real.logb 2 (n : ℝ) - 1 ≤ (expAmpDepth γ n : ℝ) :=
    le_of_lt (Nat.sub_one_lt_floor _)
  have hbase_3 : (2 : ℝ) ^ (Real.logb 2 3) = 3 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hbase_n : (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) = (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  have hident : (3 : ℝ) ^ (γ * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ (γ * Real.logb 2 3) := by
    calc (3 : ℝ) ^ (γ * Real.logb 2 (n : ℝ))
        = ((2 : ℝ) ^ (Real.logb 2 3)) ^ (γ * Real.logb 2 (n : ℝ)) := by rw [hbase_3]
      _ = (2 : ℝ) ^ (Real.logb 2 3 * (γ * Real.logb 2 (n : ℝ))) :=
            (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * (γ * Real.logb 2 3)) := by ring_nf
      _ = ((2 : ℝ) ^ (Real.logb 2 (n : ℝ))) ^ (γ * Real.logb 2 3) :=
            Real.rpow_mul (by norm_num) _ _
      _ = (n : ℝ) ^ (γ * Real.logb 2 3) := by rw [hbase_n]
  calc (1 / 3 : ℝ) * (n : ℝ) ^ (γ * Real.logb 2 3)
      = (3 : ℝ) ^ (-1 : ℝ) * (3 : ℝ) ^ (γ * Real.logb 2 (n : ℝ)) := by
          rw [Real.rpow_neg_one, hident]; norm_num
    _ = (3 : ℝ) ^ (γ * Real.logb 2 (n : ℝ) - 1) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (3 : ℝ) ^ (expAmpDepth γ n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
    _ = (3 : ℝ) ^ (expAmpDepth γ n) := Real.rpow_natCast 3 _

/-- **General `Theorem 2` (`cilm18_theorem2_const_deg_exp_amplification_general`):**
If a **constant-degree** (`d₀`) homogeneous family `P` requires non-commutative circuit size
`α * N ^ (β / 2 + ε)` (`α, β, ε > 0`) for all `N ≥ N₀`, and single-step decoding has overhead
`K * m ^ β` (`1 ≤ K`), then using depth `k(n) = ⌊γ * log_2 n⌋` yields an explicit family
`Q = paddedVarDepthLift P γ` whose homogeneous degree is **linear** (`≤ d₀ * m`) and whose
non-commutative circuit complexity is **exponential** `≥ exp(m ^ δ)` (`δ > 0`) for all
sufficiently large `m`. -/
theorem cilm18_theorem2_const_deg_exp_amplification_general {F : Type*} [CommSemiring F]
    {K β α ε : ℝ} (hK : 1 ≤ K) (hβ : 0 < β) (hα : 0 < α) (hε : 0 < ε)
    (hdecode : ∀ (m : Nat), 0 < m → ∀ (g : NCPoly F (m ^ 3)) (C : NCCircuit F (3 * m)),
      C.evalOut = liftPoly3 m g →
      ∃ D : NCCircuit F (m ^ 3),
        (D.size : ℝ) ≤ K * (C.size : ℝ) * (m : ℝ) ^ β ∧ D.evalOut = g)
    (P : ∀ N : Nat, NCPoly F N) (d₀ : Nat)
    (hP_homog : ∀ N, IsHomogNCPoly d₀ (P N))
    (N₀ : Nat)
    (hlb : ∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
      α * (N : ℝ) ^ (β / 2 + ε) ≤ (C.size : ℝ)) :
    ∃ (γ δ : ℝ) (degQ : Nat → Nat) (M₀ : Nat),
      0 < γ ∧ 0 < δ ∧
      (∀ m, IsHomogNCPoly (degQ m) (paddedVarDepthLift P γ m)) ∧
      (∀ m, degQ m ≤ d₀ * m) ∧
      (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedVarDepthLift P γ m →
        Real.exp ((m : ℝ) ^ δ) ≤ (C.size : ℝ)) := by
  let L : ℝ := K * (3 : ℝ) ^ (β / 2)
  have h3pow_gt1 : (1 : ℝ) < (3 : ℝ) ^ (β / 2) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hL_gt1 : 1 < L := by dsimp only [L]; nlinarith
  have hlogL : 0 < Real.logb 2 L := Real.logb_pos (by norm_num) hL_gt1
  have hlog3 : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  let γ : ℝ := min (β / (4 * Real.logb 2 L)) (1 / (2 * Real.logb 2 3))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hγL : γ * Real.logb 2 L ≤ β / 2 := by
    have h1 : γ ≤ β / (4 * Real.logb 2 L) := min_le_left _ _
    have h2 : γ * Real.logb 2 L ≤ β / 4 := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogL)
      have hsimp : β / (4 * Real.logb 2 L) * Real.logb 2 L = β / 4 := by
        field_simp [ne_of_gt hlogL]
      linarith
    linarith
  have hγ3 : γ * Real.logb 2 3 ≤ 1 / 2 := by
    have h1 : γ ≤ 1 / (2 * Real.logb 2 3) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog3)
    have hsimp : 1 / (2 * Real.logb 2 3) * Real.logb 2 3 = 1 / 2 := by
      field_simp [ne_of_gt hlog3]
    linarith
  let δ : ℝ := (γ * Real.logb 2 3) / 2
  have hδ_pos : 0 < δ := by positivity
  let degQ : Nat → Nat := fun m => if 9 ≤ m then 3 ^ (expAmpDepth γ (m / 9)) * d₀ else 0
  -- Choose `M₀` large enough so that `n = m / 9 ≥ max N₀ (⌈exp 1⌉ + 1)` and
  -- `(ε / 3) * (18 : ℝ) ^ (-(2 * δ)) * m ^ δ ≥ 2` and `m ^ δ ≥ 1 / α`:
  let N_e : Nat := Nat.ceil (Real.exp 1) + 1
  let B_exp : ℝ := max (2 / ((ε / 3) * (18 : ℝ) ^ (-(2 * δ)))) (1 / α)
  obtain ⟨M₁, hM₁⟩ := exists_nat_rpow_ge B_exp hδ_pos
  let M₀ : Nat := max (max 18 (9 * max N₀ N_e)) M₁
  refine ⟨γ, δ, degQ, M₀, hγ_pos, hδ_pos, ?_, ?_, ?_⟩
  · intro m
    exact paddedIterLift_isHomog P (fun _ => d₀) hP_homog (expAmpDepth γ (m / 9)) m
  · intro m
    by_cases hm : 9 ≤ m
    · simp only [degQ, hm, ↓reduceIte]
      have hn_pos : 1 ≤ m / 9 := by omega
      have h3k_real : ((3 ^ (expAmpDepth γ (m / 9)) : Nat) : ℝ) ≤ (m : ℝ) := by
        have h1 := rpow_floor_logb_le (a := 3) (by norm_num) (le_of_lt hγ_pos) hn_pos
        have h2 : ((m / 9 : Nat) : ℝ) ^ (γ * Real.logb 2 3) ≤ ((m / 9 : Nat) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) (by linarith)
        have h3 : ((m / 9 : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m 9
        rw [Real.rpow_one] at h2
        simpa [Nat.cast_pow, Nat.cast_ofNat] using le_trans h1 (le_trans h2 h3)
      have h3k_nat : 3 ^ (expAmpDepth γ (m / 9)) ≤ m := by exact_mod_cast h3k_real
      calc 3 ^ (expAmpDepth γ (m / 9)) * d₀ ≤ m * d₀ := Nat.mul_le_mul_right d₀ h3k_nat
        _ = d₀ * m := Nat.mul_comm _ _
    · simp only [degQ, hm, ↓reduceIte]; exact Nat.zero_le _
  · intro m hm C hC
    have hm18 : 18 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hm9 : 9 ≤ m := by omega
    let n := m / 9
    let k := expAmpDepth γ n
    have hn_ge : max N₀ N_e ≤ n := by
      have h9m : 9 * max N₀ N_e ≤ m :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
      omega
    have hn_ge_Ne : N_e ≤ n := le_trans (le_max_right _ _) hn_ge
    have hn_ge_N0 : N₀ ≤ n := le_trans (le_max_left _ _) hn_ge
    have hNe_pos : 1 ≤ N_e := Nat.succ_le_succ (Nat.zero_le _)
    have hn_pos : 1 ≤ n := le_trans hNe_pos hn_ge_Ne
    have hNk_ge_N0 : N₀ ≤ liftVarCount n k := by
      have h1 : n ≤ n ^ (3 ^ k) :=
        Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos (by decide))) n
      exact le_trans hn_ge_N0 (le_trans h1 (pow_three_pow_le_liftVarCount n k))
    -- Automatic overhead absorption: `(K * 3^(β/2)) ^ k ≤ (9 * n)^(β/2)`:
    have habsorb : (K * (3 : ℝ) ^ (β / 2)) ^ k ≤ (9 * n : ℝ) ^ (β / 2) := by
      have h1 := rpow_floor_logb_le (a := L) hL_gt1 (le_of_lt hγ_pos) hn_pos
      have h2 : (n : ℝ) ^ (γ * Real.logb 2 L) ≤ (n : ℝ) ^ (β / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) hγL
      have h3 : (n : ℝ) ^ (β / 2) ≤ (9 * (n : ℝ)) ^ (β / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      exact le_trans h1 (le_trans h2 h3)
    obtain ⟨C', hC'_sz, hC'_ev⟩ := paddedIterLift_restrict_circuit P hm9 C hC
    obtain ⟨D, hD_sz, hD_ev⟩ :=
      cilm18_lemma5_clean_absorption (le_trans zero_le_one hK) (le_of_lt hβ) hdecode hn_pos k
        habsorb (P (liftVarCount n k)) C' hC'_ev
    have hD_lb := hlb (liftVarCount n k) hNk_ge_N0 D hD_ev
    have hNk_pos : (0 : ℝ) < (liftVarCount n k : ℝ) := by exact_mod_cast liftVarCount_pos hn_pos k
    have hNk_half_pos : (0 : ℝ) < (liftVarCount n k : ℝ) ^ (β / 2) := by positivity
    rw [Real.rpow_add hNk_pos] at hD_lb
    have hC'_ge : α * (liftVarCount n k : ℝ) ^ ε ≤ (C'.size : ℝ) := by
      have hprod : (α * (liftVarCount n k : ℝ) ^ ε) * (liftVarCount n k : ℝ) ^ (β / 2) ≤
          (C'.size : ℝ) * (liftVarCount n k : ℝ) ^ (β / 2) := by
        calc (α * (liftVarCount n k : ℝ) ^ ε) * (liftVarCount n k : ℝ) ^ (β / 2)
            = α * ((liftVarCount n k : ℝ) ^ (β / 2) * (liftVarCount n k : ℝ) ^ ε) := by ring
          _ ≤ (D.size : ℝ) := hD_lb
          _ ≤ (liftVarCount n k : ℝ) ^ (β / 2) * (C'.size : ℝ) := hD_sz
          _ = (C'.size : ℝ) * (liftVarCount n k : ℝ) ^ (β / 2) := by ring
      exact le_of_mul_le_mul_right hprod hNk_half_pos
    -- Since `n ≥ N_e ≥ exp 1`, `log n ≥ 1`, so `N_k ^ ε ≥ exp (ε * 3 ^ k)`:
    have hlog_n_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have he_le : Real.exp 1 ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil (Real.exp 1))
          (by exact_mod_cast (show Nat.ceil (Real.exp 1) ≤ n by omega))
      have hlog := Real.log_le_log (Real.exp_pos 1) he_le
      rwa [Real.log_exp] at hlog
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hNk_ge_exp : Real.exp (ε * (3 : ℝ) ^ k) ≤ (liftVarCount n k : ℝ) ^ ε := by
      have hpow_le : (n : ℝ) ^ (3 ^ k) ≤ (liftVarCount n k : ℝ) := by
        exact_mod_cast pow_three_pow_le_liftVarCount n k
      have hr1 : ((n : ℝ) ^ (3 ^ k)) ^ ε ≤ (liftVarCount n k : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) hpow_le (le_of_lt hε)
      have hr2 : ((n : ℝ) ^ (3 ^ k)) ^ ε = Real.exp (Real.log (n : ℝ) * (((3 ^ k : Nat) : ℝ) * ε)) := by
        rw [← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul (le_of_lt hn_pos_real),
          Real.rpow_def_of_pos hn_pos_real]
      rw [hr2] at hr1
      have hexp_le : ε * (3 : ℝ) ^ k ≤ Real.log (n : ℝ) * (((3 ^ k : Nat) : ℝ) * ε) := by
        have h3k_nn : (0 : ℝ) ≤ ((3 ^ k : Nat) : ℝ) * ε := by positivity
        have hmul := le_mul_of_one_le_left h3k_nn hlog_n_ge1
        simpa [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hmul
      exact le_trans (Real.exp_le_exp.mpr hexp_le) hr1
    -- Lower bound `ε * 3 ^ k ≥ 2 * m ^ δ`:
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmd_ge : B_exp ≤ (m : ℝ) ^ δ := hM₁ m (le_trans (le_max_right _ _) hm)
    have hmd_ge_2 : 2 / ((ε / 3) * (18 : ℝ) ^ (-(2 * δ))) ≤ (m : ℝ) ^ δ :=
      le_trans (le_max_left _ _) hmd_ge
    have hmd_ge_invα : 1 / α ≤ (m : ℝ) ^ δ := le_trans (le_max_right _ _) hmd_ge
    have hcoeff_pos : 0 < (ε / 3) * (18 : ℝ) ^ (-(2 * δ)) := by positivity
    have h2_le : 2 ≤ (ε / 3) * (18 : ℝ) ^ (-(2 * δ)) * (m : ℝ) ^ δ := by
      have := (div_le_iff₀ hcoeff_pos).mp hmd_ge_2
      linarith
    have h2md_le : 2 * (m : ℝ) ^ δ ≤ ε * (3 : ℝ) ^ k := by
      have h3k_lb := three_pow_expAmpDepth_ge (le_of_lt hγ_pos) hn_pos
      have h2δ : γ * Real.logb 2 3 = 2 * δ := by dsimp only [δ]; ring
      rw [h2δ] at h3k_lb
      have hn_m18 : ((m : ℝ) / 18) ^ (2 * δ) ≤ (n : ℝ) ^ (2 * δ) :=
        Real.rpow_le_rpow (by positivity) (div_nine_ge_div_eighteen hm18) (by positivity)
      have hdiv_eq : ((m : ℝ) / 18) ^ (2 * δ) =
          (18 : ℝ) ^ (-(2 * δ)) * ((m : ℝ) ^ δ * (m : ℝ) ^ δ) := by
        rw [Real.div_rpow (le_of_lt hm_pos_real) (by positivity), Real.rpow_neg (by norm_num),
          div_eq_inv_mul, ← Real.rpow_add hm_pos_real]
        congr 2; ring
      calc 2 * (m : ℝ) ^ δ
          ≤ ((ε / 3) * (18 : ℝ) ^ (-(2 * δ)) * (m : ℝ) ^ δ) * (m : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ = ε * ((1 / 3 : ℝ) * ((18 : ℝ) ^ (-(2 * δ)) * ((m : ℝ) ^ δ * (m : ℝ) ^ δ))) := by ring
        _ = ε * ((1 / 3 : ℝ) * ((m : ℝ) / 18) ^ (2 * δ)) := by rw [← hdiv_eq]
        _ ≤ ε * ((1 / 3 : ℝ) * (n : ℝ) ^ (2 * δ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_m18 (by positivity)) (le_of_lt hε)
        _ ≤ ε * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_left h3k_lb (le_of_lt hε)
    -- Absorb `α` into one copy of `exp(m^δ)` via `exp(x) ≥ x + 1 ≥ 1 / α`:
    have hα_exp : 1 ≤ α * Real.exp ((m : ℝ) ^ δ) := by
      have hexp_ge : 1 / α ≤ Real.exp ((m : ℝ) ^ δ) :=
        le_trans hmd_ge_invα (le_trans (by linarith : (m : ℝ) ^ δ ≤ (m : ℝ) ^ δ + 1)
          (Real.add_one_le_exp _))
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hα)
      rwa [mul_one_div_cancel (ne_of_gt hα)] at hmul
    have hC_eq : (C'.size : ℝ) = (C.size : ℝ) := by exact_mod_cast hC'_sz
    calc Real.exp ((m : ℝ) ^ δ)
        = 1 * Real.exp ((m : ℝ) ^ δ) := (one_mul _).symm
      _ ≤ (α * Real.exp ((m : ℝ) ^ δ)) * Real.exp ((m : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_right hα_exp (le_of_lt (Real.exp_pos _))
      _ = α * Real.exp (2 * (m : ℝ) ^ δ) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ α * Real.exp (ε * (3 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2md_le) (le_of_lt hα)
      _ ≤ α * (liftVarCount n k : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hNk_ge_exp (le_of_lt hα)
      _ ≤ (C'.size : ℝ) := hC'_ge
      _ = (C.size : ℝ) := hC_eq

/-- **Unconditional Strassen `Theorem 2` (`cilm18_theorem2_const_deg_exp_amplification_strassen`):**
Over EVERY `[CommRing F]` (every field of characteristic `0, 2, 3, 5, p`), any constant-degree
(`d₀`) homogeneous family with an `Ω(N ^ ((log_2 7) / 2 + ε))` non-commutative circuit lower bound
amplifies to a **linear-degree** (`≤ d₀ * m`) homogeneous family requiring **exponential**
non-commutative circuit size `≥ exp(m ^ δ)` (`δ > 0`). -/
theorem cilm18_theorem2_const_deg_exp_amplification_strassen {F : Type*} [CommRing F]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (P : ∀ N : Nat, NCPoly F N) (d₀ : Nat)
    (hP_homog : ∀ N, IsHomogNCPoly d₀ (P N))
    (N₀ : Nat)
    (hlb : ∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
      α * (N : ℝ) ^ (Real.logb 2 7 / 2 + ε) ≤ (C.size : ℝ)) :
    ∃ (γ δ : ℝ) (degQ : Nat → Nat) (M₀ : Nat),
      0 < γ ∧ 0 < δ ∧
      (∀ m, IsHomogNCPoly (degQ m) (paddedVarDepthLift P γ m)) ∧
      (∀ m, degQ m ≤ d₀ * m) ∧
      (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedVarDepthLift P γ m →
        Real.exp ((m : ℝ) ^ δ) ≤ (C.size : ℝ)) := by
  have hβ : 0 < Real.logb 2 7 := Real.logb_pos (by norm_num) (by norm_num)
  exact cilm18_theorem2_const_deg_exp_amplification_general (K := 5355) (β := Real.logb 2 7)
    (by norm_num) hβ hα hε
    (fun m hm g C' hC' =>
      let ⟨D, _, hsz, hev⟩ := cilm18_lemma4_circuit_decoding_strassen hm g C' hC'
      ⟨D, hsz, hev⟩)
    P d₀ hP_homog N₀ hlb

/-- **General Bilinear `Theorem 2` (`cilm18_theorem2_const_deg_exp_amplification_bilinear`):**
For ANY order-preserving `S : BilinMatMulScheme F b R` (`2 ≤ b`, `b ^ 2 < R`) over ANY
`[CommSemiring F]`, any constant-degree `Ω(N ^ ((log_b R) / 2 + ε))` lower bound amplifies to a
linear-degree family with exponential `exp(m ^ δ)` (`δ > 0`) circuit lower bound. -/
theorem cilm18_theorem2_const_deg_exp_amplification_bilinear {F : Type*} [CommSemiring F]
    {b R : Nat} (S : BilinMatMulScheme F b R) (hb : 2 ≤ b) (hR : b ^ 2 < R)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (P : ∀ N : Nat, NCPoly F N) (d₀ : Nat)
    (hP_homog : ∀ N, IsHomogNCPoly d₀ (P N))
    (N₀ : Nat)
    (hlb : ∀ N : Nat, N₀ ≤ N → ∀ C : NCCircuit F N, C.evalOut = P N →
      α * (N : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ) / 2 + ε) ≤ (C.size : ℝ)) :
    ∃ (γ δ : ℝ) (degQ : Nat → Nat) (M₀ : Nat),
      0 < γ ∧ 0 < δ ∧
      (∀ m, IsHomogNCPoly (degQ m) (paddedVarDepthLift P γ m)) ∧
      (∀ m, degQ m ≤ d₀ * m) ∧
      (∀ m, M₀ ≤ m → ∀ C : NCCircuit F m, C.evalOut = paddedVarDepthLift P γ m →
        Real.exp ((m : ℝ) ^ δ) ≤ (C.size : ℝ)) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by nlinarith)
  have hβ : 0 < Real.logb (b : ℝ) (R : ℝ) := Real.logb_pos hb1 hR1
  have hK1 : (1 : ℝ) ≤ (bilinDecodingConst b R : ℝ) := by
    have : 1 ≤ bilinDecodingConst b R := by
      unfold bilinDecodingConst
      have hR_pos : 0 < R := by nlinarith
      exact Nat.mul_pos (Nat.mul_pos (by decide) hR_pos) (by omega)
    exact_mod_cast this
  exact cilm18_theorem2_const_deg_exp_amplification_general
    (K := (bilinDecodingConst b R : ℝ)) (β := Real.logb (b : ℝ) (R : ℝ))
    hK1 hβ hα hε
    (fun m hm g C' hC' =>
      let ⟨D, _, hsz, hev⟩ := cilm18_lemma4_circuit_decoding_bilinear hm S hb hR g C' hC'
      ⟨D, hsz, hev⟩)
    P d₀ hP_homog N₀ hlb

/-! ## Section 5: Repaired `Appendix A Lemma 16`, `[CILM18-E6]`, and Infinitely-Often `Theorem 1` -/

/-- Repaired Appendix A selector polynomial (`P_i → P_k`):
`selectorSumPoly P m = ∑ k : Fin (m / 2), x_{m / 2 + k} * P_{k + 1}(x_0, ..., x_k)` embedded in
`m` variables. -/
noncomputable def selectorSumPoly {F : Type*} [CommSemiring F]
    (P : ∀ N : Nat, NCPoly F N) (m : Nat) : NCPoly F m :=
  ∑ j : Fin (m / 2),
    ncVar F ⟨m / 2 + j.val, by omega⟩ *
      embedVars (show j.val + 1 ≤ m by omega) (P (j.val + 1))

/-- Setting selector variable `x_{m / 2 + (k - 1)} = 1`, all other selector variables to `0`, and
keeping `x_0, ..., x_{k - 1}` recovers `P k` from `selectorSumPoly P m` with **zero** circuit-size
increase for every `1 ≤ k ≤ m / 2`. -/
theorem selectorSumPoly_circuit_lb {F : Type*} [CommSemiring F]
    (P : ∀ N : Nat, NCPoly F N) {m k : Nat} (hk1 : 1 ≤ k) (hkm : k ≤ m / 2)
    (C : NCCircuit F m) (hC : C.evalOut = selectorSumPoly P m) :
    ∃ C' : NCCircuit F k, C'.size = C.size ∧ C'.evalOut = P k := by
  let φ : Fin m → VarSubst F k := fun i =>
    if hi : i.val < k then .var ⟨i.val, hi⟩
    else if i.val = m / 2 + (k - 1) then .const 1
    else .const 0
  refine ⟨ncCircuitSubstCV φ C, rfl, ?_⟩
  rw [ncCircuitSubstCV_evalOut, hC]
  unfold selectorSumPoly
  rw [map_sum]
  let j0 : Fin (m / 2) := ⟨k - 1, by omega⟩
  rw [Finset.sum_eq_single j0]
  · rw [map_mul]
    have hsel : ncSubstCV φ (ncVar F ⟨m / 2 + j0.val, by omega⟩) = ncConst (1 : F) := by
      simp only [ncSubstCV_ncVar, φ, j0]
      have hnotlt : ¬ (m / 2 + (k - 1) < k) := by omega
      simp only [hnotlt, ↓reduceDIte, ↓reduceIte]
    have h1 : ncConst (1 : F) = (1 : NCPoly F k) := rfl
    rw [hsel, h1, one_mul]
    have hcomp : ∀ g : NCPoly F (j0.val + 1),
        ncSubstCV φ (embedVars (show j0.val + 1 ≤ m by omega) g) =
          ncPolyCast (show j0.val + 1 = k by dsimp only [j0]; omega) g := by
      intro g
      rw [embedVars, ncSubstCV_ncRename, ncPolyCast, ncRename]
      have hfn : (fun a : Fin (j0.val + 1) => φ ⟨a.val, Nat.lt_of_lt_of_le a.isLt (by omega)⟩) =
          fun a => VarSubst.var ⟨a.val, (show j0.val + 1 = k by dsimp only [j0]; omega) ▸ a.isLt⟩ := by
        funext a
        have ha_lt : a.val < k := by have := a.isLt; dsimp only [j0] at this; omega
        simp only [φ, ha_lt, ↓reduceDIte]
      rw [hfn]
    have hcast := hcomp (P (j0.val + 1))
    have hkj : j0.val + 1 = k := by dsimp only [j0]; omega
    rw [hcast]
    have hcast_eq : ∀ r (hr : r = k), ncPolyCast hr (P r) = P k := by
      rintro r rfl
      unfold ncPolyCast
      exact ncRename_id (P r)
    exact hcast_eq (j0.val + 1) hkj
  · intro j _ hne
    rw [map_mul]
    have hsel0 : ncSubstCV φ (ncVar F ⟨m / 2 + j.val, by omega⟩) = 0 := by
      simp only [ncSubstCV_ncVar, φ]
      have hnotlt : ¬ (m / 2 + j.val < k) := by omega
      have hne_idx : m / 2 + j.val ≠ m / 2 + (k - 1) := fun h =>
        hne (Fin.ext (by dsimp only [j0]; omega))
      simp only [hnotlt, hne_idx, ↓reduceDIte, ↓reduceIte]
      apply ncCoeff_ext; intro w; simp
    rw [hsel0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Counterexample `[CILM18-E6]` (`cilm18_E6_appendixA_missing_two_pow_counterexample`):**
Refutes the dropped `2 ^ (-c)` factor in Appendix A `Lemma 16` (`A_{i-1} ≤ 2 * n ⇒ n ^ c ≥ A_{i-1} ^ c`):
at `n = 2`, `c = 4`, `A_{i-1} = 4 ≤ 2 * 2`, we have `n ^ c = 16 < 256 = A_{i-1} ^ c`, whereas
carrying the exact factor `2 ^ (-c)` gives `n ^ c = 2 ^ (-4) * 4 ^ 4 = 16`. -/
theorem cilm18_E6_appendixA_missing_two_pow_counterexample :
    (4 : Nat) ≤ 2 * 2 ∧
    ((2 : ℝ) ^ (4 : Nat) < (4 : ℝ) ^ (4 : Nat)) ∧
    ((2 : ℝ) ^ (-(4 : ℝ)) * (4 : ℝ) ^ (4 : Nat) = (2 : ℝ) ^ (4 : Nat)) := by
  refine ⟨by decide, by norm_num, ?_⟩
  rw [Real.rpow_neg (by norm_num)]
  norm_num

/-- Helper: for a strictly increasing sequence `A : Nat → Nat` with `2 ≤ A 0`, every `t : Nat`
admits a smallest index `i` with `t ≤ A i`. -/
private theorem exists_least_ge_of_strictMono {A : Nat → Nat}
    (hmono : ∀ i, A i < A (i + 1)) (t : Nat) :
    ∃ i : Nat, t ≤ A i ∧ ∀ j, j < i → A j < t := by
  have hge : ∀ k, k ≤ A k := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hmono k; omega
  have hex : ∃ i, t ≤ A i := ⟨t, hge t⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  have hnot := Nat.find_min hex hj
  omega

/-- **Repaired `Appendix A Lemma 16` (`cilm18_appendixA_lemma16_io_subset_hardness`):**
Let `A : Nat → Nat` be strictly increasing (`2 ≤ A 0`) satisfying the sparse-grid log-density
condition `∀ δ > 0, ∃ I₀, ∀ i ≥ I₀, (A (i + 1) : ℝ) ^ (1 - δ) ≤ (A i : ℝ)`.
If `P` is infinitely often `α * n ^ c`-hard (`α > 0`, `c > 0`), then for every `ε > 0`, the
repaired selector family `selectorSumPoly P` is infinitely often `α * (A i) ^ (c - ε)`-hard on
the subset `A` (explicitly carrying the `2 ^ (-c)` factor and absorbing it into `(A i) ^ (ε / 2)`). -/
theorem cilm18_appendixA_lemma16_io_subset_hardness {F : Type*} [CommSemiring F]
    {A : Nat → Nat} (hA_mono : ∀ i, A i < A (i + 1)) (hA0 : 2 ≤ A 0)
    (hA_dense : ∀ δ : ℝ, 0 < δ → ∃ I₀ : Nat, ∀ i : Nat, I₀ ≤ i →
      (A (i + 1) : ℝ) ^ (1 - δ) ≤ (A i : ℝ))
    (P : ∀ N : Nat, NCPoly F N) {α c ε : ℝ} (hα : 0 < α) (hc : 0 < c) (hε : 0 < ε)
    (hio : ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
      ∀ C : NCCircuit F n, C.evalOut = P n → α * (n : ℝ) ^ c ≤ (C.size : ℝ)) :
    ∀ I₀ : Nat, ∃ i : Nat, I₀ ≤ i ∧
      ∀ C : NCCircuit F (A i), C.evalOut = selectorSumPoly P (A i) →
        α * (A i : ℝ) ^ (c - ε) ≤ (C.size : ℝ) := by
  intro I₀
  let δ : ℝ := min (1 / 2) (ε / (2 * c))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have h1mδ_pos : 0 < 1 - δ := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hcδ : c * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * c) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
    have hsimp : c * (ε / (2 * c)) = ε / 2 := by field_simp [ne_of_gt hc]
    linarith
  obtain ⟨I_dense, hIdense⟩ := hA_dense δ hδ_pos
  obtain ⟨M_two, hMtwo⟩ := exists_nat_rpow_ge ((2 : ℝ) ^ c) (by positivity : 0 < ε / 2)
  have hA_ge_id : ∀ j, j ≤ A j := by
    intro j; induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := hA_mono j; omega
  let I_cut : Nat := max (max I₀ (I_dense + 1)) M_two
  obtain ⟨n, hn_ge, hPn_hard⟩ := hio (A I_cut + 1)
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨i, hi_ge, hi_min⟩ := exists_least_ge_of_strictMono hA_mono (2 * n)
  have hi_gt_Icut : I_cut < i := by
    by_contra hle
    have hAi_le : A i ≤ A I_cut := by
      have hmono_le : ∀ a b, a ≤ b → A a ≤ A b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact le_trans ih (Nat.le_of_lt (hA_mono _))
      exact hmono_le i I_cut (by omega)
    omega
  have hi_ge_I0 : I₀ ≤ i := by omega
  have hi_pos : 1 ≤ i := by omega
  have hi_pred_dense : I_dense ≤ i - 1 := by omega
  have hAi_ge_Mtwo : M_two ≤ A i := le_trans (by omega : M_two ≤ i) (hA_ge_id i)
  refine ⟨i, hi_ge_I0, fun C hC => ?_⟩
  have hn_le_half : n ≤ A i / 2 := by omega
  obtain ⟨C', hC'_sz, hC'_ev⟩ := selectorSumPoly_circuit_lb P hn_pos hn_le_half C hC
  have hC'_lb := hPn_hard C' hC'_ev
  -- Exact repaired chain: `A (i - 1) < 2 * n`, so `n ≥ A (i - 1) / 2 ≥ (A i)^(1 - δ) / 2`:
  have hApred_lt : A (i - 1) < 2 * n := hi_min (i - 1) (by omega)
  have hAi_eq : A ((i - 1) + 1) = A i := by congr 1; omega
  have hdense_i : (A i : ℝ) ^ (1 - δ) ≤ (A (i - 1) : ℝ) := by
    rw [← hAi_eq]; exact hIdense (i - 1) hi_pred_dense
  have hn_ge_half : (A i : ℝ) ^ (1 - δ) / 2 ≤ (n : ℝ) := by
    have hlt : (A (i - 1) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.le_of_lt hApred_lt
    linarith
  have hAi_pos : (0 : ℝ) < (A i : ℝ) := by
    have : 2 ≤ A i := le_trans hA0 (by
      have hmono_le : ∀ b, A 0 ≤ A b := by
        intro b; induction b with
        | zero => exact le_rfl
        | succ _ ih => exact le_trans ih (Nat.le_of_lt (hA_mono _))
      exact hmono_le i)
    exact_mod_cast (show 0 < A i by omega)
  have hnc_ge : (2 : ℝ) ^ (-c) * (A i : ℝ) ^ (c * (1 - δ)) ≤ (n : ℝ) ^ c := by
    have h1 : ((A i : ℝ) ^ (1 - δ) / 2) ^ c ≤ (n : ℝ) ^ c :=
      Real.rpow_le_rpow (by positivity) hn_ge_half (le_of_lt hc)
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hAi_pos)] at h1
    have hrew : (A i : ℝ) ^ ((1 - δ) * c) / (2 : ℝ) ^ c =
        (2 : ℝ) ^ (-c) * (A i : ℝ) ^ (c * (1 - δ)) := by
      rw [Real.rpow_neg (by norm_num), div_eq_inv_mul, mul_comm (1 - δ) c]
    rwa [hrew] at h1
  have htwo_abs : (2 : ℝ) ^ c ≤ (A i : ℝ) ^ (ε / 2) := hMtwo (A i) hAi_ge_Mtwo
  have hAi_exp : (A i : ℝ) ^ (c - ε) ≤ (2 : ℝ) ^ (-c) * (A i : ℝ) ^ (c * (1 - δ)) := by
    have hge1 : (1 : ℝ) ≤ (A i : ℝ) := by
      have : 1 ≤ A i := by have := hA_ge_id i; omega
      exact_mod_cast this
    have hexp : c - ε + ε / 2 ≤ c * (1 - δ) := by linarith
    have h1 : (A i : ℝ) ^ (c - ε + ε / 2) ≤ (A i : ℝ) ^ (c * (1 - δ)) :=
      Real.rpow_le_rpow_of_exponent_le hge1 hexp
    rw [Real.rpow_add hAi_pos] at h1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
    rw [Real.rpow_neg (by norm_num), ← div_eq_inv_mul, le_div_iff₀ h2pos]
    calc (A i : ℝ) ^ (c - ε) * (2 : ℝ) ^ c
        ≤ (A i : ℝ) ^ (c - ε) * (A i : ℝ) ^ (ε / 2) :=
            mul_le_mul_of_nonneg_left htwo_abs (by positivity)
      _ ≤ (A i : ℝ) ^ (c * (1 - δ)) := h1
  have hC_eq : (C'.size : ℝ) = (C.size : ℝ) := by exact_mod_cast hC'_sz
  calc α * (A i : ℝ) ^ (c - ε)
      ≤ α * ((2 : ℝ) ^ (-c) * (A i : ℝ) ^ (c * (1 - δ))) :=
          mul_le_mul_of_nonneg_left hAi_exp (le_of_lt hα)
    _ ≤ α * (n : ℝ) ^ c := mul_le_mul_of_nonneg_left hnc_ge (le_of_lt hα)
    _ ≤ (C'.size : ℝ) := hC'_lb
    _ = (C.size : ℝ) := hC_eq

/-- Exact sparse-grid log-density of `A i = liftVarCount (i + 1) k` for every fixed `k : Nat`:
`A` is strictly increasing, `2 ≤ A 0`, and `∀ δ > 0, ∃ I₀, ∀ i ≥ I₀, (A (i + 1))^(1 - δ) ≤ A i`. -/
theorem liftVarCount_sparse_grid_density (k : Nat) :
    (∀ i : Nat, liftVarCount (i + 1) k < liftVarCount (i + 2) k) ∧
    (2 ≤ liftVarCount 1 k) ∧
    (∀ δ : ℝ, 0 < δ → ∃ I₀ : Nat, ∀ i : Nat, I₀ ≤ i →
      (liftVarCount (i + 2) k : ℝ) ^ (1 - δ) ≤ (liftVarCount (i + 1) k : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold liftVarCount
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (Nat.ne_of_gt (Nat.pow_pos (by decide))))
      (Nat.pow_pos (by decide))
  · unfold liftVarCount
    have hexp : 1 ≤ (3 + 3 ^ k) / 2 := by
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      omega
    have h3 : 3 ≤ 3 ^ ((3 + 3 ^ k) / 2) := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ ((3 + 3 ^ k) / 2) := Nat.pow_le_pow_right (by decide) hexp
    simp only [one_pow, mul_one]; omega
  · intro δ hδ
    by_cases hδ1 : 1 ≤ δ
    · refine ⟨0, fun i _ => ?_⟩
      have hge1 : (1 : ℝ) ≤ (liftVarCount (i + 1) k : ℝ) := by
        exact_mod_cast liftVarCount_pos (by omega : 0 < i + 1) k
      have hge1' : (1 : ℝ) ≤ (liftVarCount (i + 2) k : ℝ) := by
        exact_mod_cast liftVarCount_pos (by omega : 0 < i + 2) k
      have hle1 : (liftVarCount (i + 2) k : ℝ) ^ (1 - δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hge1' (by linarith)
      exact le_trans hle1 hge1
    · push Not at hδ1
      -- For `i + 1 ≥ 2 ^ (1 / δ)`, `(i + 2) / (i + 1) ≤ 2 ≤ (i + 1) ^ δ`, so
      -- `((i + 2) / (i + 1)) ^ (3^k) ≤ (i + 1) ^ (δ * 3^k) ≤ (liftVarCount (i + 1) k) ^ δ`!
      obtain ⟨I₀, hI₀⟩ := exists_nat_rpow_ge (2 : ℝ) hδ
      refine ⟨I₀, fun i hi => ?_⟩
      have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
      have hratio : ((i + 2 : Nat) : ℝ) / ((i + 1 : Nat) : ℝ) ≤ (2 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (i + 2 : Nat) ≤ 2 * (i + 1) := by omega
        exact_mod_cast this
      have h2_le : (2 : ℝ) ≤ ((i + 1 : Nat) : ℝ) ^ δ := hI₀ (i + 1) (by omega)
      have hstep : ((i + 2 : Nat) : ℝ) ≤ ((i + 1 : Nat) : ℝ) ^ (1 + δ) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
        have h1 : ((i + 2 : Nat) : ℝ) ≤ 2 * ((i + 1 : Nat) : ℝ) := by
          have : (i + 2 : Nat) ≤ 2 * (i + 1) := by omega
          exact_mod_cast this
        calc ((i + 2 : Nat) : ℝ) ≤ 2 * ((i + 1 : Nat) : ℝ) := h1
          _ ≤ ((i + 1 : Nat) : ℝ) ^ δ * ((i + 1 : Nat) : ℝ) :=
                mul_le_mul_of_nonneg_right h2_le (by positivity)
          _ = ((i + 1 : Nat) : ℝ) * ((i + 1 : Nat) : ℝ) ^ δ := by ring
      -- Raise to `3 ^ k` and multiply by `3 ^ ((3 + 3 ^ k) / 2)`:
      have hC_ge1 : (1 : ℝ) ≤ ((3 ^ ((3 + 3 ^ k) / 2) : Nat) : ℝ) := by
        exact_mod_cast Nat.one_le_pow _ 3 (by decide)
      have hN_le : (liftVarCount (i + 2) k : ℝ) ≤ (liftVarCount (i + 1) k : ℝ) ^ (1 + δ) := by
        unfold liftVarCount
        push_cast
        have hpow : ((i + 2 : ℝ) ^ (3 ^ k)) ≤ ((i + 1 : ℝ) ^ (3 ^ k)) ^ (1 + δ) := by
          have h1 := pow_le_pow_left₀ (by positivity) hstep (3 ^ k)
          rw [← Real.rpow_natCast (((i + 1 : Nat) : ℝ) ^ (1 + δ)),
            ← Real.rpow_mul (by positivity), mul_comm (1 + δ),
            Real.rpow_mul (by positivity), Real.rpow_natCast] at h1
          simpa [Nat.cast_add, Nat.cast_ofNat] using h1
        have hC_pow : ((3 : ℝ) ^ ((3 + 3 ^ k) / 2)) ≤
            ((3 : ℝ) ^ ((3 + 3 ^ k) / 2)) ^ (1 + δ) := by
          have h1 : (3 : ℝ) ^ ((3 + 3 ^ k) / 2) = ((3 : ℝ) ^ ((3 + 3 ^ k) / 2)) ^ (1 : ℝ) :=
            (Real.rpow_one _).symm
          conv_lhs => rw [h1]
          exact Real.rpow_le_rpow_of_exponent_le (by simpa using hC_ge1) (by linarith)
        rw [Real.mul_rpow (by positivity) (by positivity)]
        exact mul_le_mul hC_pow hpow (by positivity) (by positivity)
      -- Now raise both sides to `1 - δ > 0`, using `(1 + δ) * (1 - δ) = 1 - δ^2 ≤ 1`:
      have h1mδ : 0 < 1 - δ := by linarith
      have hfin := Real.rpow_le_rpow (by positivity) hN_le (le_of_lt h1mδ)
      rw [← Real.rpow_mul (by positivity)] at hfin
      have hge1 : (1 : ℝ) ≤ (liftVarCount (i + 1) k : ℝ) := by
        exact_mod_cast liftVarCount_pos (by omega : 0 < i + 1) k
      have hexp : (1 + δ) * (1 - δ) ≤ 1 := by nlinarith
      exact le_trans hfin
        (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hexp)

/-- **Infinitely-Often Strassen `Theorem 1` (`cilm18_theorem1_io_amplification_strassen`):**
Combining repaired `Appendix A Lemma 16`, `liftVarCount_sparse_grid_density`, and Strassen
`Lemma 5`: over EVERY `[CommRing F]` (every field of characteristic `0, 2, 3, 5, p`), if a family
`P` is **infinitely often** `α * n ^ ((log_2 7) / 2 + ε)`-hard, then for EVERY target exponent
`c ≥ 1`, there exists `k : Nat` such that the lifted selector family
`paddedIterLift (selectorSumPoly P) k` is **infinitely often** `m ^ c`-hard! -/
theorem cilm18_theorem1_io_amplification_strassen {F : Type*} [CommRing F]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (P : ∀ N : Nat, NCPoly F N)
    (hio : ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
      ∀ C : NCCircuit F n, C.evalOut = P n →
        α * (n : ℝ) ^ (Real.logb 2 7 / 2 + ε) ≤ (C.size : ℝ))
    {c : ℝ} (_hc : 1 ≤ c) :
    ∃ k : Nat, ∀ M₀ : Nat, ∃ m : Nat, M₀ ≤ m ∧
      ∀ C : NCCircuit F m, C.evalOut = paddedIterLift (selectorSumPoly P) k m →
        (m : ℝ) ^ c ≤ (C.size : ℝ) := by
  let β : ℝ := Real.logb 2 7
  have hβ_pos : 0 < β := Real.logb_pos (by norm_num) (by norm_num)
  let k : Nat := Nat.ceil ((c + 1) / (ε / 2))
  have hk_ge : c + 1 ≤ ((3 ^ k : Nat) : ℝ) * (ε / 2) := by
    have hpow_ge : k ≤ 3 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))
    have h1 : (c + 1) / (ε / 2) ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) ≤ ((3 ^ k : Nat) : ℝ) := by exact_mod_cast hpow_ge
    exact (div_le_iff₀ (by positivity : 0 < ε / 2)).mp (le_trans h1 h2)
  refine ⟨k, fun M₀ => ?_⟩
  let A : Nat → Nat := fun i => liftVarCount (i + 1) k
  obtain ⟨hA_mono, hA0, hA_dense⟩ := liftVarCount_sparse_grid_density k
  have hio_A := cilm18_appendixA_lemma16_io_subset_hardness hA_mono hA0 hA_dense P
    hα (by positivity : 0 < β / 2 + ε) (by positivity : 0 < ε / 2) hio
  obtain ⟨n₁, hn₁⟩ := exists_nat_rpow_ge ((5355 * (3 : ℝ) ^ (β / 2)) ^ k)
    (by positivity : 0 < β / 2)
  let M₁ : Nat := Nat.ceil ((18 : ℝ) ^ (c + 1) / α) + 1
  let I_req : Nat := max (max M₀ M₁) (max 18 n₁)
  obtain ⟨i, hi_ge, hQi_hard⟩ := hio_A I_req
  let n := i + 1
  let m := 9 * n
  have hm_ge_M0 : M₀ ≤ m := by omega
  have hm_ge_18 : 18 ≤ m := by omega
  have hm_ge_9 : 9 ≤ m := by omega
  have hm_div : m / 9 = n := by omega
  have hn_pos : 0 < n := by omega
  refine ⟨m, hm_ge_M0, fun C hC => ?_⟩
  obtain ⟨C0, hC0_sz, hC0_ev⟩ := paddedIterLift_restrict_circuit (selectorSumPoly P) hm_ge_9 C hC
  let C' : NCCircuit F (9 * n) := ncCircuitCast (by rw [hm_div]) C0
  have hC'_sz : C'.size = C.size := hC0_sz
  have hC'_ev : C'.evalOut = iterLiftPoly3 n k (selectorSumPoly P (liftVarCount n k)) := by
    rw [(ncCircuitCast_evalOut _ C0).2, hC0_ev]
    have hcast_iter : ∀ q (hq : q = n),
        ncPolyCast (by rw [hq] : 9 * q = 9 * n)
          (iterLiftPoly3 q k (selectorSumPoly P (liftVarCount q k))) =
          iterLiftPoly3 n k (selectorSumPoly P (liftVarCount n k)) := by
      rintro q rfl
      unfold ncPolyCast
      exact ncRename_id _
    exact hcast_iter (m / 9) hm_div
  have habsorb : (5355 * (3 : ℝ) ^ (β / 2)) ^ k ≤ (9 * n : ℝ) ^ (β / 2) := by
    have h9n : n₁ ≤ 9 * n := by omega
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hn₁ (9 * n) h9n
  obtain ⟨D, hD_sz, hD_ev⟩ :=
    cilm18_lemma5_clean_absorption (K := 5355) (β := β) (by norm_num) (le_of_lt hβ_pos)
      (fun m' hm' g C'' hC'' =>
        let ⟨D', _, hsz', hev'⟩ := cilm18_lemma4_circuit_decoding_strassen hm' g C'' hC''
        ⟨D', hsz', hev'⟩)
      hn_pos k habsorb (selectorSumPoly P (liftVarCount n k)) C' hC'_ev
  have hD_lb := hQi_hard D hD_ev
  have hexp_eq : β / 2 + ε - ε / 2 = β / 2 + ε / 2 := by ring
  rw [hexp_eq] at hD_lb
  have hNk_pos : (0 : ℝ) < (liftVarCount n k : ℝ) := by exact_mod_cast liftVarCount_pos hn_pos k
  have hNk_half_pos : (0 : ℝ) < (liftVarCount n k : ℝ) ^ (β / 2) := by positivity
  rw [Real.rpow_add hNk_pos] at hD_lb
  have hC'_ge : α * (liftVarCount n k : ℝ) ^ (ε / 2) ≤ (C'.size : ℝ) := by
    have hprod : (α * (liftVarCount n k : ℝ) ^ (ε / 2)) * (liftVarCount n k : ℝ) ^ (β / 2) ≤
        (C'.size : ℝ) * (liftVarCount n k : ℝ) ^ (β / 2) := by
      calc (α * (liftVarCount n k : ℝ) ^ (ε / 2)) * (liftVarCount n k : ℝ) ^ (β / 2)
          = α * ((liftVarCount n k : ℝ) ^ (β / 2) * (liftVarCount n k : ℝ) ^ (ε / 2)) := by ring
        _ ≤ (D.size : ℝ) := hD_lb
        _ ≤ (liftVarCount n k : ℝ) ^ (β / 2) * (C'.size : ℝ) := hD_sz
        _ = (C'.size : ℝ) * (liftVarCount n k : ℝ) ^ (β / 2) := by ring
    exact le_of_mul_le_mul_right hprod hNk_half_pos
  have hm18_ge1 : (1 : ℝ) ≤ (m : ℝ) / 18 := by
    have : (18 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_18
    linarith
  have hn_ge_m18 : (m : ℝ) / 18 ≤ (n : ℝ) := by
    have : m = 9 * n := rfl
    have : (m : ℝ) = 9 * (n : ℝ) := by exact_mod_cast this
    linarith
  have hNk_ge_pow : ((m : ℝ) / 18) ^ (3 ^ k) ≤ (liftVarCount n k : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hn_ge_m18 (3 ^ k)
    have h2 : (n : ℝ) ^ (3 ^ k) ≤ (liftVarCount n k : ℝ) := by
      exact_mod_cast pow_three_pow_le_liftVarCount n k
    exact le_trans h1 h2
  have hNk_eps : ((m : ℝ) / 18) ^ (c + 1) ≤ (liftVarCount n k : ℝ) ^ (ε / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hNk_ge_pow (by positivity : 0 ≤ ε / 2)
    rw [← Real.rpow_natCast ((m : ℝ) / 18), ← Real.rpow_mul (by positivity)] at h1
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hm18_ge1 hk_ge) h1
  have hm_ge_M1 : (18 : ℝ) ^ (c + 1) / α ≤ (m : ℝ) := by
    have hM1 : M₁ ≤ m := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil ((18 : ℝ) ^ (c + 1) / α) ≤ m by omega))
  have hcoeff_ge1 : (1 : ℝ) ≤ α * (m : ℝ) / (18 : ℝ) ^ (c + 1) := by
    have h18pos : (0 : ℝ) < (18 : ℝ) ^ (c + 1) := by positivity
    rw [one_le_div h18pos]
    have hmul := (div_le_iff₀ hα).mp hm_ge_M1
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfinal : (m : ℝ) ^ c ≤ α * ((m : ℝ) / 18) ^ (c + 1) := by
    rw [Real.div_rpow (le_of_lt hm_pos) (by positivity), Real.rpow_add hm_pos, Real.rpow_one]
    have : α * ((m : ℝ) ^ c * (m : ℝ) / (18 : ℝ) ^ (c + 1)) =
        (α * (m : ℝ) / (18 : ℝ) ^ (c + 1)) * (m : ℝ) ^ c := by ring
    rw [this]
    exact le_mul_of_one_le_left (by positivity) hcoeff_ge1
  have hC_eq : (C'.size : ℝ) = (C.size : ℝ) := by exact_mod_cast hC'_sz
  calc (m : ℝ) ^ c
      ≤ α * ((m : ℝ) / 18) ^ (c + 1) := hfinal
    _ ≤ α * (liftVarCount n k : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left hNk_eps (le_of_lt hα)
    _ ≤ (C'.size : ℝ) := hC'_ge
    _ = (C.size : ℝ) := hC_eq

/-! ## Section 6: Clocked `Type 0` `BMPolyTimeFn` Explicitness Bridge (`HeytingFPBinaryBridge`) -/

section ExplicitnessBridge

open PNP.BinaryBlock
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge

/-- MSB-first `b`-bit binary encoding of a natural number `x` into `Word` (`List Bool`). -/
def natToBitsMSB : Nat → Nat → Word
  | 0, _ => []
  | b + 1, x => natToBitsMSB b (x / 2) ++ [x % 2 == 1]

/-- Exact length of `natToBitsMSB b x` is `b`. -/
theorem natToBitsMSB_length (b x : Nat) : (natToBitsMSB b x).length = b := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih => simp [natToBitsMSB, ih]

/-- Concatenation law for `natToBitsMSB`: whenever `y < 2 ^ b`,
`natToBitsMSB (a + b) (x * 2 ^ b + y) = natToBitsMSB a x ++ natToBitsMSB b y`. -/
theorem natToBitsMSB_add_mul_pow (a b x y : Nat) (hy : y < 2 ^ b) :
    natToBitsMSB (a + b) (x * 2 ^ b + y) = natToBitsMSB a x ++ natToBitsMSB b y := by
  induction b generalizing y with
  | zero =>
      have hy0 : y = 0 := by simp at hy; omega
      subst hy0; simp [natToBitsMSB]
  | succ b ih =>
      have hdiv : (x * 2 ^ (b + 1) + y) / 2 = x * 2 ^ b + y / 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (x * 2 ^ b) 2,
          Nat.mul_add_div (by decide : 0 < 2)]
      have hmod : (x * 2 ^ (b + 1) + y) % 2 = y % 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (x * 2 ^ b) 2, Nat.mul_add_mod]
      have hy2 : y / 2 < 2 ^ b := by rw [Nat.pow_succ] at hy; omega
      rw [show a + (b + 1) = (a + b) + 1 by omega, natToBitsMSB, natToBitsMSB, hdiv, hmod,
        ih (y / 2) hy2, List.append_assoc]

/-- Exact bit-for-bit correspondence with `CILM18NonCommPinningAndDivCore.xTripleEquiv (2 ^ b)`:
concatenating the three `b`-bit coordinates `(j₀, j₁, j₂)` equals the `(3 * b)`-bit MSB binary
representation of `xTripleEquiv (2 ^ b) (j₀, j₁, j₂)`. -/
theorem natToBitsMSB_xTripleEquiv (b : Nat) (j₀ j₁ j₂ : Fin (2 ^ b)) :
    natToBitsMSB (3 * b) (xTripleEquiv (2 ^ b) (j₀, j₁, j₂)).val =
      natToBitsMSB b j₀.val ++ natToBitsMSB b j₁.val ++ natToBitsMSB b j₂.val := by
  have hval : (xTripleEquiv (2 ^ b) (j₀, j₁, j₂)).val =
      (j₀.val * 2 ^ b + j₁.val) * 2 ^ b + j₂.val := by
    simp only [xTripleEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      finCongr_apply, Fin.val_cast, Prod.map_apply, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  have hlt1 : j₁.val < 2 ^ b := j₁.isLt
  have hlt2 : j₂.val < 2 ^ b := j₂.isLt
  rw [hval, show 3 * b = (b + b) + b by omega,
    natToBitsMSB_add_mul_pow (b + b) b (j₀.val * 2 ^ b + j₁.val) j₂.val hlt2,
    natToBitsMSB_add_mul_pow b b j₀.val j₁.val hlt1]

/-- Self-delimiting 2-bit data escaping: each bit `b` maps to `[false, b]`. -/
def encData : Word → Word
  | [] => []
  | b :: bs => false :: b :: encData bs

/-- `encData` distributes over list append. -/
theorem encData_append (u v : Word) : encData (u ++ v) = encData u ++ encData v := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [encData, ih]

/-- 2-bit layer prefix tag for `a : Fin 3`. -/
def layerBits : Fin 3 → Word
  | ⟨0, _⟩ => [false, false]
  | ⟨1, _⟩ => [false, true]
  | ⟨2, _⟩ => [true, false]

/-- Self-delimiting binary encoding of a monomial `vs : List Word` (each variable `v` starts with
the delimiter `true` followed by `encData v`). -/
def encMonomial (vs : List Word) : Word :=
  (vs.map fun v => true :: encData v).flatten

/-- `encMonomial` distributes over list append. -/
theorem encMonomial_append (u v : List Word) :
    encMonomial (u ++ v) = encMonomial u ++ encMonomial v := by
  simp [encMonomial]

/-- One-step 3-layered bit-level lifting of a variable list `vs`, splitting each variable `v`
via a triple `(p₀, p₁, p₂)` with `p₀ ++ p₁ ++ p₂ = v` into three layer-tagged variables
`layerBits 0 ++ p₀`, `layerBits 1 ++ p₁`, `layerBits 2 ++ p₂`. -/
def liftMonomialStep (triples : List (Word × Word × Word)) : List Word :=
  triples.flatMap fun t =>
    [layerBits 0 ++ t.1, layerBits 1 ++ t.2.1, layerBits 2 ++ t.2.2]

/-- Target unlifted variable list for a list of triples. -/
def unliftTriples (triples : List (Word × Word × Word)) : List Word :=
  triples.map fun t => t.1 ++ t.2.1 ++ t.2.2

/-- 5-state streaming transducer step for one-step unlifting (`st` encoded as a 2-bit tag:
`[]` = start, `[false]` = layer 0, `[true]` = layer 1, `[false, false]` = layer 2 / accept,
`[true, true]` = reject). Consumes `5` bits on a variable header or `2` bits on a data pair. -/
def unliftDFAStateStep (acc : Word) : Word :=
  let st := fstWord acc
  let body := sndWord acc
  let rem := fstWord body
  let outRev := sndWord body
  if rem.isEmpty then acc
  else if rem.headD false then
    -- Variable header: must be `true :: false :: b0 :: false :: b1 :: rest`
    let r1 := rem.tail
    let r2 := r1.tail
    let r3 := r2.tail
    let r4 := r3.tail
    let rest := r4.tail
    if (!r1.isEmpty) && (!r1.headD true) && (!r2.isEmpty) &&
       (!r3.isEmpty) && (!r3.headD true) && (!r4.isEmpty) then
      let b0 := r2.headD false
      let b1 := r4.headD false
      if (!b0) && (!b1) && ((st == []) || (st == [false, false])) then
        pairWord [false] (pairWord rest (true :: outRev))
      else if (!b0) && b1 && (st == [false]) then
        pairWord [true] (pairWord rest outRev)
      else if b0 && (!b1) && (st == [true]) then
        pairWord [false, false] (pairWord rest outRev)
      else
        pairWord [true, true] (pairWord [] [])
    else
      pairWord [true, true] (pairWord [] [])
  else
    -- Data bit pair: must be `false :: d :: rest` inside states `1, 2, 3`
    let r1 := rem.tail
    let rest := r1.tail
    if (!r1.isEmpty) && ((st == [false]) || (st == [true]) || (st == [false, false])) then
      pairWord st (pairWord rest (r1.headD false :: false :: outRev))
    else
      pairWord [true, true] (pairWord [] [])

/-- One-step streaming unlifting function on binary words (`Word → Word`):
verifies 3-aligned cyclic layer order `0 → 1 → 2` across every triple, strips all layer tags and
inner delimiters to concatenate each triple's payload bits, and returns the reject sentinel
`[false]` on any non-3-aligned or malformed input. -/
def unliftStepWord (w : Word) : Word :=
  let fin := w.foldl (fun acc _ => unliftDFAStateStep acc) (pairWord [] (pairWord w []))
  let st := fstWord fin
  let body := sndWord fin
  let rem := fstWord body
  let outRev := sndWord body
  if rem.isEmpty && ((st == []) || (st == [false, false])) then outRev.reverse else [false]

/-- Helper: `unliftDFAStateStep` preserves the invariant `st.length ≤ 2 ∧ rem.length + outRev.length ≤ B`
and strictly decreases `rem.length` whenever `rem ≠ []`. -/
private theorem unliftDFAStateStep_inv (st rem outRev : Word) (B : Nat)
    (hst : st.length ≤ 2) (hlen : rem.length + outRev.length ≤ B) :
    let next := unliftDFAStateStep (pairWord st (pairWord rem outRev))
    let st' := fstWord next
    let rem' := fstWord (sndWord next)
    let out' := sndWord (sndWord next)
    st'.length ≤ 2 ∧ rem'.length + out'.length ≤ B ∧
    (rem ≠ [] → rem'.length < rem.length) := by
  suffices h : ∃ st' rem' out',
      unliftDFAStateStep (pairWord st (pairWord rem outRev)) =
        pairWord st' (pairWord rem' out') ∧
      st'.length ≤ 2 ∧ rem'.length + out'.length ≤ B ∧
      (rem ≠ [] → rem'.length < rem.length) by
    rcases h with ⟨st', rem', out', heq, h1, h2, h3⟩
    simp only [heq, fstWord_pairWord, sndWord_pairWord]
    exact ⟨h1, h2, h3⟩
  cases rem with
  | nil =>
      exact ⟨st, [], outRev, by simp [unliftDFAStateStep], hst, hlen, fun h => absurd rfl h⟩
  | cons c cs =>
      cases c with
      | true =>
          rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, cs4⟩⟩⟩⟩
          · exact ⟨[true, true], [], [], by simp [unliftDFAStateStep],
              by decide, Nat.zero_le B, fun _ => by simp⟩
          · exact ⟨[true, true], [], [], by simp [unliftDFAStateStep],
              by decide, Nat.zero_le B, fun _ => by simp⟩
          · exact ⟨[true, true], [], [], by simp [unliftDFAStateStep],
              by decide, Nat.zero_le B, fun _ => by simp⟩
          · exact ⟨[true, true], [], [], by simp [unliftDFAStateStep],
              by decide, Nat.zero_le B, fun _ => by simp⟩
          · unfold unliftDFAStateStep
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
            split_ifs
            · exact ⟨[false], cs4, true :: outRev, rfl, by decide,
                by simp only [List.length_cons] at hlen ⊢; omega,
                fun _ => by simp only [List.length_cons]; omega⟩
            · exact ⟨[true], cs4, outRev, rfl, by decide,
                by simp only [List.length_cons] at hlen ⊢; omega,
                fun _ => by simp only [List.length_cons]; omega⟩
            · exact ⟨[false, false], cs4, outRev, rfl, by decide,
                by simp only [List.length_cons] at hlen ⊢; omega,
                fun _ => by simp only [List.length_cons]; omega⟩
            · exact ⟨[true, true], [], [], rfl, by decide, Nat.zero_le B, fun _ => by simp⟩
            · exact ⟨[true, true], [], [], rfl, by decide, Nat.zero_le B, fun _ => by simp⟩
      | false =>
          cases cs with
          | nil =>
              exact ⟨[true, true], [], [], by simp [unliftDFAStateStep],
                by decide, Nat.zero_le B, fun _ => by simp⟩
          | cons d ds =>
              unfold unliftDFAStateStep
              simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
              split_ifs
              · exact ⟨st, ds, d :: false :: outRev, rfl, hst,
                  by simp only [List.length_cons] at hlen ⊢; omega,
                  fun _ => by simp only [List.length_cons]; omega⟩
              · exact ⟨[true, true], [], [], rfl, by decide, Nat.zero_le B, fun _ => by simp⟩

/-- Folding `unliftDFAStateStep` over any `xs` preserves `st.length ≤ 2` and
`rem.length + outRev.length ≤ B`, and empties `rem` whenever `rem.length ≤ xs.length`. -/
private theorem foldl_unliftDFAStateStep_inv (B : Nat) :
    ∀ (xs st rem outRev : Word), st.length ≤ 2 → rem.length + outRev.length ≤ B →
      let fin := xs.foldl (fun acc _ => unliftDFAStateStep acc) (pairWord st (pairWord rem outRev))
      (fstWord fin).length ≤ 2 ∧
      (fstWord (sndWord fin)).length + (sndWord (sndWord fin)).length ≤ B ∧
      (rem.length ≤ xs.length → fstWord (sndWord fin) = [])
  | [], st, rem, outRev, hst, hlen => by
      simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord, List.length_nil]
      exact ⟨hst, hlen, fun h => List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)⟩
  | _ :: xs, st, rem, outRev, hst, hlen => by
      simp only [List.foldl_cons]
      have h1 := unliftDFAStateStep_inv st rem outRev B hst hlen
      let next := unliftDFAStateStep (pairWord st (pairWord rem outRev))
      have hnext_eq : next = pairWord (fstWord next)
          (pairWord (fstWord (sndWord next)) (sndWord (sndWord next))) := by
        dsimp only [next, unliftDFAStateStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => simp only [List.isEmpty_nil, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
        | cons c cs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
            cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              split_ifs <;> simp only [fstWord_pairWord, sndWord_pairWord]
      have hrec := foldl_unliftDFAStateStep_inv B xs (fstWord next)
        (fstWord (sndWord next)) (sndWord (sndWord next)) h1.1 h1.2.1
      rw [← hnext_eq] at hrec
      refine ⟨hrec.1, hrec.2.1, fun hle => hrec.2.2 ?_⟩
      by_cases hrem : rem = []
      · subst hrem
        have hnil : fstWord (sndWord next) = [] := by
          simp [next, unliftDFAStateStep]
        rw [hnil]; simp
      · have hlt : (fstWord (sndWord next)).length < rem.length := h1.2.2 hrem
        simp only [List.length_cons] at hle; omega

/-- `unliftStepWord` is strictly length-non-increasing on EVERY binary word `w : Word`! -/
theorem unliftStepWord_length_le (w : Word) : (unliftStepWord w).length ≤ w.length := by
  cases w with
  | nil => simp [unliftStepWord]
  | cons c cs =>
      unfold unliftStepWord
      dsimp only
      have hinv := foldl_unliftDFAStateStep_inv (c :: cs).length (c :: cs) [] (c :: cs) []
        (by decide) (by simp)
      split_ifs
      · rw [List.length_reverse]; omega
      · simp

/-- The reject sentinel `[false]` is an absorbing fixed point of `unliftStepWord`. -/
theorem unliftStepWord_reject : unliftStepWord [false] = [false] := by
  decide

/-- Helper: feeding `encData p` in an active state (`st ∈ {[false], [true], [false, false]}`)
appends `encData p` (reversed) onto `outRev` in `p.length` steps. -/
private theorem foldl_unliftDFA_encData (st : Word)
    (hst : st = [false] ∨ st = [true] ∨ st = [false, false]) (p rest outRev : Word) :
    ∀ xs : Word, xs.length = p.length →
      xs.foldl (fun acc _ => unliftDFAStateStep acc)
        (pairWord st (pairWord (encData p ++ rest) outRev)) =
        pairWord st (pairWord rest ((encData p).reverse ++ outRev)) := by
  induction p generalizing outRev with
  | nil =>
      intro xs hxs
      have hx : xs = [] := List.eq_nil_of_length_eq_zero hxs
      subst hx; simp [encData]
  | cons b bs ih =>
      intro xs hxs
      cases xs with
      | nil => simp at hxs
      | cons _ xs' =>
          simp only [List.length_cons] at hxs
          have hst_ok : ((st == [false]) || (st == [true]) || (st == [false, false])) = true := by
            rcases hst with rfl | rfl | rfl <;> decide
          have hstep : unliftDFAStateStep
              (pairWord st (pairWord (encData (b :: bs) ++ rest) outRev)) =
              pairWord st (pairWord (encData bs ++ rest) (b :: false :: outRev)) := by
            simp [unliftDFAStateStep, encData, hst_ok]
          rw [List.foldl_cons, hstep, ih (b :: false :: outRev) xs' (by omega)]
          simp [encData, List.reverse_cons, List.append_assoc]

/-- Helper: `unliftDFAStateStep` stays fixed once `rem = []`. -/
private theorem foldl_unliftDFA_nil (xs st outRev : Word) :
    xs.foldl (fun acc _ => unliftDFAStateStep acc) (pairWord st (pairWord [] outRev)) =
      pairWord st (pairWord [] outRev) := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
      rw [List.foldl_cons]
      have hstep : unliftDFAStateStep (pairWord st (pairWord [] outRev)) =
          pairWord st (pairWord [] outRev) := by simp [unliftDFAStateStep]
      rw [hstep, ih]

/-- Helper: feeding one lifted triple `(p₀, p₁, p₂)` advances from an accepting state
(`[]` or `[false, false]`) to `[false, false]` and appends `true :: encData (p₀ ++ p₁ ++ p₂)`
(reversed) onto `outRev`. -/
private theorem foldl_unliftDFA_triple (st : Word) (hst : st = [] ∨ st = [false, false])
    (t : Word × Word × Word) (rest outRev : Word) (xs : Word)
    (hxs : xs.length = 3 + t.1.length + t.2.1.length + t.2.2.length) :
    xs.foldl (fun acc _ => unliftDFAStateStep acc)
      (pairWord st (pairWord (encMonomial (liftMonomialStep [t]) ++ rest) outRev)) =
      pairWord [false, false]
        (pairWord rest ((true :: encData (t.1 ++ t.2.1 ++ t.2.2)).reverse ++ outRev)) := by
  have hw : encMonomial (liftMonomialStep [t]) ++ rest =
      true :: false :: false :: false :: false :: (encData t.1 ++
        (true :: false :: false :: false :: true :: (encData t.2.1 ++
          (true :: false :: true :: false :: false :: (encData t.2.2 ++ rest))))) := by
    simp [encMonomial, liftMonomialStep, layerBits, encData, List.append_assoc]
  rw [hw]
  cases xs with
  | nil => simp only [List.length_nil] at hxs; omega
  | cons _ xs0 =>
      rw [List.foldl_cons]
      have h0 : unliftDFAStateStep (pairWord st (pairWord
          (true :: false :: false :: false :: false :: (encData t.1 ++
            (true :: false :: false :: false :: true :: (encData t.2.1 ++
              (true :: false :: true :: false :: false :: (encData t.2.2 ++ rest)))))) outRev)) =
          pairWord [false] (pairWord (encData t.1 ++
            (true :: false :: false :: false :: true :: (encData t.2.1 ++
              (true :: false :: true :: false :: false :: (encData t.2.2 ++ rest)))))
            (true :: outRev)) := by
        rcases hst with rfl | rfl <;> simp [unliftDFAStateStep]
      rw [h0]
      have ha1_len : (xs0.take t.1.length).length = t.1.length := by
        rw [List.length_take]; simp only [List.length_cons] at hxs; omega
      have hxs1_len : (xs0.drop t.1.length).length = 2 + t.2.1.length + t.2.2.length := by
        rw [List.length_drop]; simp only [List.length_cons] at hxs; omega
      rw [← List.take_append_drop t.1.length xs0, List.foldl_append,
        foldl_unliftDFA_encData [false] (Or.inl rfl) t.1 _ (true :: outRev)
          (xs0.take t.1.length) ha1_len]
      rcases hxs1 : xs0.drop t.1.length with _ | ⟨_, xs1'⟩
      · rw [hxs1] at hxs1_len; simp only [List.length_nil] at hxs1_len; omega
      · rw [hxs1] at hxs1_len
        rw [List.foldl_cons]
        have h1 : unliftDFAStateStep (pairWord [false] (pairWord
            (true :: false :: false :: false :: true :: (encData t.2.1 ++
              (true :: false :: true :: false :: false :: (encData t.2.2 ++ rest))))
            ((encData t.1).reverse ++ true :: outRev))) =
            pairWord [true] (pairWord (encData t.2.1 ++
              (true :: false :: true :: false :: false :: (encData t.2.2 ++ rest)))
              ((encData t.1).reverse ++ true :: outRev)) := by
          simp [unliftDFAStateStep]
        rw [h1]
        have ha2_len : (xs1'.take t.2.1.length).length = t.2.1.length := by
          rw [List.length_take]; simp only [List.length_cons] at hxs1_len; omega
        have hxs2_len : (xs1'.drop t.2.1.length).length = 1 + t.2.2.length := by
          rw [List.length_drop]; simp only [List.length_cons] at hxs1_len; omega
        rw [← List.take_append_drop t.2.1.length xs1', List.foldl_append,
          foldl_unliftDFA_encData [true] (Or.inr (Or.inl rfl)) t.2.1 _ _
            (xs1'.take t.2.1.length) ha2_len]
        rcases hxs2 : xs1'.drop t.2.1.length with _ | ⟨_, xs2'⟩
        · rw [hxs2] at hxs2_len; simp only [List.length_nil] at hxs2_len; omega
        · rw [hxs2] at hxs2_len
          rw [List.foldl_cons]
          have h2 : unliftDFAStateStep (pairWord [true] (pairWord
              (true :: false :: true :: false :: false :: (encData t.2.2 ++ rest))
              ((encData t.2.1).reverse ++ ((encData t.1).reverse ++ true :: outRev)))) =
              pairWord [false, false] (pairWord (encData t.2.2 ++ rest)
                ((encData t.2.1).reverse ++ ((encData t.1).reverse ++ true :: outRev))) := by
            simp [unliftDFAStateStep]
          rw [h2]
          have hxs2'_len : xs2'.length = t.2.2.length := by
            simp only [List.length_cons] at hxs2_len; omega
          rw [foldl_unliftDFA_encData [false, false] (Or.inr (Or.inr rfl)) t.2.2 _ _ xs2' hxs2'_len]
          simp [encData_append, List.reverse_cons, List.reverse_append, List.append_assoc]

/-- Exact left-inverse correctness of `unliftStepWord` on every 3-layered lifted monomial:
`unliftStepWord (encMonomial (liftMonomialStep triples)) = encMonomial (unliftTriples triples)`. -/
theorem unliftStepWord_encMonomial_liftStep (triples : List (Word × Word × Word)) :
    unliftStepWord (encMonomial (liftMonomialStep triples)) =
      encMonomial (unliftTriples triples) := by
  have hsteps : ∀ (ts : List (Word × Word × Word)) (st outRev xs : Word),
      (st = [] ∨ st = [false, false]) →
      (ts.map fun t => 3 + t.1.length + t.2.1.length + t.2.2.length).sum ≤ xs.length →
      ∃ st', (st' = [] ∨ st' = [false, false]) ∧
        xs.foldl (fun acc _ => unliftDFAStateStep acc)
          (pairWord st (pairWord (encMonomial (liftMonomialStep ts)) outRev)) =
          pairWord st' (pairWord [] ((encMonomial (unliftTriples ts)).reverse ++ outRev)) := by
    intro ts
    induction ts with
    | nil =>
        intro st outRev xs hst _
        refine ⟨st, hst, ?_⟩
        simpa [liftMonomialStep, unliftTriples, encMonomial] using foldl_unliftDFA_nil xs st outRev
    | cons t rest ih =>
        intro st outRev xs hst hlen
        simp only [List.map_cons, List.sum_cons] at hlen
        let k0 := 3 + t.1.length + t.2.1.length + t.2.2.length
        let x0 := xs.take k0
        let x1 := xs.drop k0
        have hx_eq : xs = x0 ++ x1 := (List.take_append_drop k0 xs).symm
        have hx0_len : x0.length = k0 := by simp only [x0, List.length_take]; omega
        have hx1_len : (rest.map fun t => 3 + t.1.length + t.2.1.length + t.2.2.length).sum ≤
            x1.length := by simp only [x1, List.length_drop]; omega
        have hlift_cons : encMonomial (liftMonomialStep (t :: rest)) =
            encMonomial (liftMonomialStep [t]) ++ encMonomial (liftMonomialStep rest) := by
          simp [liftMonomialStep, encMonomial]
        rw [hx_eq, List.foldl_append, hlift_cons,
          foldl_unliftDFA_triple st hst t _ outRev x0 hx0_len]
        obtain ⟨st', hst', hrec⟩ :=
          ih [false, false] ((true :: encData (t.1 ++ t.2.1 ++ t.2.2)).reverse ++ outRev) x1
            (Or.inr rfl) hx1_len
        refine ⟨st', hst', ?_⟩
        rw [hrec]
        have hunlift_cons : encMonomial (unliftTriples (t :: rest)) =
            (true :: encData (t.1 ++ t.2.1 ++ t.2.2)) ++ encMonomial (unliftTriples rest) := by
          simp [unliftTriples, encMonomial]
        simp only [hunlift_cons, List.reverse_append, List.append_assoc]
  have hlen_enc : ∀ t : Word × Word × Word,
      3 + t.1.length + t.2.1.length + t.2.2.length ≤
        (encMonomial (liftMonomialStep [t])).length := by
    intro t
    have henc_len : ∀ w : Word, (encData w).length = 2 * w.length := by
      intro w; induction w with | nil => rfl | cons _ _ ih => simp [encData, ih]; omega
    simp only [encMonomial, liftMonomialStep, layerBits, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.length_append, List.length_cons, encData_append, henc_len, List.length_nil]
    omega
  have hsum_le : (triples.map fun t => 3 + t.1.length + t.2.1.length + t.2.2.length).sum ≤
      (encMonomial (liftMonomialStep triples)).length := by
    induction triples with
    | nil => simp [liftMonomialStep, encMonomial]
    | cons t rest ih =>
        have hlift_cons : encMonomial (liftMonomialStep (t :: rest)) =
            encMonomial (liftMonomialStep [t]) ++ encMonomial (liftMonomialStep rest) := by
          simp [liftMonomialStep, encMonomial]
        rw [List.map_cons, List.sum_cons, hlift_cons, List.length_append]
        exact Nat.add_le_add (hlen_enc t) ih
  obtain ⟨st', hst', hfin⟩ := hsteps triples [] [] _ (Or.inl rfl) hsum_le
  unfold unliftStepWord
  rw [hfin]
  rcases hst' with rfl | rfl <;> simp

/-- Local copy of word reversal in `CorePolyTimeFn` (since `HeytingFPBinaryBridgeCore.core_reverse`
is private). -/
private theorem cilm18_core_reverse : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_comp core_headBit hrem)
        (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs =>
          exact ⟨rs, b :: out, by
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Helper: Boolean NOT of a `[b]`-valued `CorePolyTimeFn` predicate. -/
private theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by cases p x <;> rfl

/-- Helper: Boolean AND of two `[b]`-valued `CorePolyTimeFn` predicates. -/
private theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by cases p x <;> rfl

/-- Helper: Boolean OR of two `[b]`-valued `CorePolyTimeFn` predicates. -/
private theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by cases p x <;> rfl

/-- Helper: `(f x).headD d` as a `[b]`-valued `CorePolyTimeFn`. -/
private theorem core_headDBool {f : Word → Word} (hf : CorePolyTimeFn f) (d : Bool) :
    CorePolyTimeFn (fun x => [(f x).headD d]) :=
  (core_ite (core_isNil_of hf) (core_const [d]) (core_comp core_headBit hf)).of_eq fun x => by
    cases f x <;> rfl

/-- `unliftDFAStateStep` lies in `CorePolyTimeFn`. -/
private theorem core_unliftDFAStateStep : CorePolyTimeFn unliftDFAStateStep := by
  have hst : CorePolyTimeFn fstWord := core_fst
  have hbody : CorePolyTimeFn sndWord := core_snd
  have hrem : CorePolyTimeFn (fun x => fstWord (sndWord x)) := core_fst_of hbody
  have hout : CorePolyTimeFn (fun x => sndWord (sndWord x)) := core_snd_of hbody
  have hr1 := core_tailW_of hrem
  have hr2 := core_tailW_of hr1
  have hr3 := core_tailW_of hr2
  have hr4 := core_tailW_of hr3
  have hrest5 := core_tailW_of hr4
  have hb0 := core_headDBool hr2 false
  have hb1 := core_headDBool hr4 false
  have hst0 : CorePolyTimeFn (fun x => [fstWord x == []]) := core_eq hst (core_const [])
  have hst1 : CorePolyTimeFn (fun x => [fstWord x == [false]]) := core_eq hst (core_const [false])
  have hst2 : CorePolyTimeFn (fun x => [fstWord x == [true]]) := core_eq hst (core_const [true])
  have hst3 : CorePolyTimeFn (fun x => [fstWord x == [false, false]]) :=
    core_eq hst (core_const [false, false])
  have hrej : CorePolyTimeFn (fun _ : Word => pairWord [true, true] (pairWord [] [])) :=
    core_const _
  have hhdr_ok :=
    core_andBool
      (core_andBool
        (core_andBool
          (core_andBool
            (core_andBool (core_notBool (core_isNil_of hr1)) (core_notBool (core_headDBool hr1 true)))
            (core_notBool (core_isNil_of hr2)))
          (core_notBool (core_isNil_of hr3)))
        (core_notBool (core_headDBool hr3 true)))
      (core_notBool (core_isNil_of hr4))
  have hc0 := core_andBool (core_andBool (core_notBool hb0) (core_notBool hb1))
    (core_orBool hst0 hst3)
  have hc1 := core_andBool (core_andBool (core_notBool hb0) hb1) hst1
  have hc2 := core_andBool (core_andBool hb0 (core_notBool hb1)) hst2
  have hhdr_branch :=
    core_iteBool hhdr_ok
      (core_iteBool hc0
        (core_pair (core_const [false]) (core_pair hrest5 (core_consBit_of hout true)))
        (core_iteBool hc1
          (core_pair (core_const [true]) (core_pair hrest5 hout))
          (core_iteBool hc2
            (core_pair (core_const [false, false]) (core_pair hrest5 hout))
            hrej)))
      hrej
  have hdata_ok := core_andBool (core_notBool (core_isNil_of hr1))
    (core_orBool (core_orBool hst1 hst2) hst3)
  have hdata_branch :=
    core_iteBool hdata_ok
      (core_pair hst (core_pair hr2
        (core_iteBool (core_headDBool hr1 false)
          (core_consBit_of (core_consBit_of hout false) true)
          (core_consBit_of (core_consBit_of hout false) false))))
      hrej
  have hall := core_iteBool (core_isNil_of hrem) core_id
    (core_iteBool (core_headDBool hrem false) hhdr_branch hdata_branch)
  exact hall.of_eq fun x => by
    unfold unliftDFAStateStep
    dsimp only
    cases (fstWord (sndWord x)).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (fstWord (sndWord x)).headD false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (fstWord (sndWord x)).tail.headD false <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
    · simp only [↓reduceIte]

/-- One-step streaming unlifting `unliftStepWord` lies in `CorePolyTimeFn`. -/
theorem corePolyTimeFn_unliftStepWord : CorePolyTimeFn unliftStepWord := by
  let step : Bool → Word → Word → Word := fun _ acc _ => unliftDFAStateStep acc
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_comp core_unliftDFAStateStep (core_fst_of core_snd)
  have hinit : CorePolyTimeFn (fun w => pairWord [] (pairWord w [])) :=
    core_pair (core_const []) (core_pair core_id (core_const []))
  have hloop := core_loopBits_bounded (stepFn := step) core_id hinit hstep
    (fun u acc => ∃ st rem outRev,
      acc = pairWord st (pairWord rem outRev) ∧
      st.length ≤ 2 ∧ rem.length + outRev.length ≤ u.length)
    7 1
    (fun u => ⟨[], u, [], rfl, by decide, by simp⟩)
    (fun u _ acc ⟨st, rem, outRev, hacc, hst, hlen⟩ => by
      subst hacc
      have hacc_len : (pairWord st (pairWord rem outRev)).length ≤ 7 * (u.length + 1) ^ 1 := by
        rw [pairWord_length, pairWord_length, Nat.pow_one]; omega
      have hinv := unliftDFAStateStep_inv st rem outRev u.length hst hlen
      let next := unliftDFAStateStep (pairWord st (pairWord rem outRev))
      have hnext_eq : next = pairWord (fstWord next)
          (pairWord (fstWord (sndWord next)) (sndWord (sndWord next))) := by
        dsimp only [next, unliftDFAStateStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => simp only [List.isEmpty_nil, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
        | cons c cs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
            cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              split_ifs <;> simp only [fstWord_pairWord, sndWord_pairWord]
      exact ⟨hacc_len, fstWord next, fstWord (sndWord next), sndWord (sndWord next),
        hnext_eq, hinv.1, hinv.2.1⟩)
  have hst := core_fst_of hloop
  have hrem := core_fst_of (core_snd_of hloop)
  have hout := core_snd_of (core_snd_of hloop)
  have hok := core_andBool (core_isNil_of hrem)
    (core_orBool (core_eq hst (core_const [])) (core_eq hst (core_const [false, false])))
  exact (core_iteBool hok (core_comp cilm18_core_reverse hout) (core_const [false])).of_eq fun w => rfl

/-- Physical clocked `BinaryMachine` polynomial-time computability of `unliftStepWord`. -/
theorem bmPolyTimeFn_unliftStepWord : BMPolyTimeFn unliftStepWord :=
  (corePolyTimeFn_iff_bmPolyTimeFn unliftStepWord).mp corePolyTimeFn_unliftStepWord

/-- Unary-clocked `k`-fold iterated unlifting on `pairWord kUnary w`: applies `unliftStepWord`
`kUnary.length` times to `w`. -/
def unliftIterWord (u : Word) : Word :=
  (fstWord u).foldl (fun acc _ => unliftStepWord acc) (sndWord u)

/-- `unliftIterWord` applied to `pairWord (List.replicate k true) w` computes `unliftStepWord^[k] w`. -/
theorem unliftIterWord_replicate (k : Nat) (w : Word) :
    unliftIterWord (pairWord (List.replicate k true) w) = unliftStepWord^[k] w := by
  unfold unliftIterWord
  rw [fstWord_pairWord, sndWord_pairWord]
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.foldl_cons, Function.iterate_succ_apply]
      exact ih (unliftStepWord w)

/-- `unliftIterWord` lies in `CorePolyTimeFn` via a single `core_loopBits_bounded` call using
the exact length-non-increasing invariant `acc.length ≤ (sndWord u).length ≤ u.length`. -/
theorem corePolyTimeFn_unliftIterWord : CorePolyTimeFn unliftIterWord := by
  have hstep : CorePolyTimeFn (fun p => unliftStepWord (fstWord (sndWord p))) :=
    core_comp corePolyTimeFn_unliftStepWord (core_fst_of core_snd)
  exact core_loopBits_bounded core_fst core_snd hstep
    (fun u acc => acc.length ≤ u.length) 1 1
    (fun u => sndWord_length_le u)
    (fun u _ acc hle =>
      ⟨by rw [Nat.one_mul, Nat.pow_one]; omega,
        le_trans (unliftStepWord_length_le acc) hle⟩)

/-- **Physical Clocked `BinaryMachine` Explicitness of `k`-Fold Iterated Unlifting
(`bmPolyTimeFn_unliftIterWord`):**
For arbitrary unary depth `k` (covering BOTH constant `k` in `Theorem 1` and `k = ⌊γ log_2 n⌋`
in `Theorem 2`), `unliftIterWord` is unconditionally computable in deterministic polynomial time
by a physical clocked `BinaryMachine` transducer. -/
theorem bmPolyTimeFn_unliftIterWord : BMPolyTimeFn unliftIterWord :=
  (corePolyTimeFn_iff_bmPolyTimeFn unliftIterWord).mp corePolyTimeFn_unliftIterWord

/-- Lifted polynomial coefficient oracle built from a base coefficient oracle `coeffOracle`:
unlifts `k` layers via `unliftIterWord`, outputs `[]` (zero coefficient) on non-3-aligned inputs
(`[false]`), and otherwise queries `coeffOracle` on the unlifted monomial word. -/
def iterLiftCoeffOracle (coeffOracle : Word → Word) (u : Word) : Word :=
  let dec := unliftIterWord u
  if dec == [false] then [] else coeffOracle dec

/-- **Physical Clocked `BinaryMachine` Explicitness Preservation
(`bmPolyTimeFn_iterLiftCoeffOracle`):**
Whenever a polynomial family's base coefficient oracle `coeffOracle : Word → Word` lies in
`BMPolyTimeFn`, the `k`-fold lifted coefficient oracle `iterLiftCoeffOracle coeffOracle` lies
unconditionally in `BMPolyTimeFn` (zero `BinaryMachine` compiler chasm). -/
theorem bmPolyTimeFn_iterLiftCoeffOracle {coeffOracle : Word → Word}
    (hcoeff : BMPolyTimeFn coeffOracle) :
    BMPolyTimeFn (iterLiftCoeffOracle coeffOracle) := by
  have hcond : BMPolyTimeFn (fun u => [unliftIterWord u == [false]]) :=
    bmPolyTimeFn_eq bmPolyTimeFn_unliftIterWord (bmPolyTimeFn_const [false])
  exact bmPolyTimeFn_iteBool hcond (bmPolyTimeFn_const [])
    (bmPolyTimeFn_comp hcoeff bmPolyTimeFn_unliftIterWord)

end ExplicitnessBridge

end PNP.CILM18IteratedLiftingAmplificationTheorem
