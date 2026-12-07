/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BCP83MarkovLogSpaceCore
import PNP.BCP83ParallelMatrixPowerNC2Core

/-!
# Borodin–Cook–Pippenger (1983): `RL ⊆ BPL ⊆ PL_polyTime ⊆ NC²` & Well-Endowed Rings

This module establishes the three flagship theorems of Allan Borodin, Stephen Cook, and
Nicholas Pippenger, *Parallel computation for well-endowed rings and space-bounded probabilistic
machines* (*Information and Control* 58(1–3):113–136, 1983, `doi:10.1016/s0019-9958(83)80060-6`):

1. **Flagship Theorem 1 (`bcp83_rl_bpl_pl_in_nc2`):** Every polynomial-time space-bounded
   probabilistic machine (`InL`, `InRL`, `InBPL`, and unbounded-error `InPL`) compiles to an
   explicit family of fan-in-2 De Morgan Boolean DAG circuits of depth `O(log² n)` and size
   `poly(n)` (`InNC2`), deciding the exact same language. We also prove the stationary /
   infinite-horizon Cramer reduction `p = (absorbingSystemMat M)⁻¹ *ᵥ absorbingRhs M` when
   `det (absorbingSystemMat M) ≠ 0`, linking absorbing Markov chains directly to parallel linear
   algebra (`DET` / `MatInv`).
2. **Flagship Theorem 2 (Well-Endowed Rings & `O(log² m)`-Depth Parallel Linear Algebra):**
   - Division-free parallel unit-lower-triangular inversion (`parUnitLowerTriInv`) over any
     commutative ring `R` via Neumann-series repeated squaring `(1 - N)⁻¹ = ∏ (1 + N^(2^r))`.
   - Exact Leverrier–Newton identities over any commutative ring `R`, proved via Cayley–Hamilton,
     monic polynomial cancellation for `adjugate (charmatrix A)`, and Jacobi's derivative formula
     `derivative (charpoly A) = trace (adjugate (charmatrix A))`.
   - Constructive `O(log² m)`-depth, `poly(m)`-size `ArithCirc` circuits for characteristic
     polynomial (`parCharPolyCirc`), determinant (`parDetCirc`), and adjugate (`parAdjugateCirc`)
     over any `WellEndowedRing R` (instantiated for `ℚ` and every characteristic-zero field `F`),
     yielding exact parallel matrix inversion, linear-system solving, and Gram-matrix rank
     reduction over ordered fields.
3. **Flagship Theorem 3 (Sharpness & Kernel-Checked `decide`/`rfl` Witnesses):**
   - Exponential-horizon bit-length blowup (`exp_horizon_bit_length_blowup`): naive integer
     entries of `(2P)^(2^n)` require `Ω(2^n)` bits, contrasting with the `O(m)`-bit Cramer
     denominator bound `|det| ≤ 4^m`.
   - Concrete 3-state fair-coin halting chain and 4-state absorbing gambler's ruin witnesses
     verifying `(2P)^4`, `(2P)^8`, `parMatPow2`, `parMatPow2Bool.evalFast`, Boolean parallel
     threshold compilation, and exact `(I - Q)⁻¹` rational hitting probabilities (`1/3`, `2/3`).
-/

set_option autoImplicit false

namespace PNP.BCP83RLBPLInNC2AndWellEndowedTheorem

open Finset BigOperators Matrix Polynomial
open PNP.BCP83MarkovLogSpaceCore
open PNP.BCP83ParallelMatrixPowerNC2Core

/-! ## Section 1: Boolean `NC²` & Flagship Theorem 1 (`InL ⊆ InRL ⊆ InBPL ⊆ InPL ⊆ InNC2`) -/

/-- The parallel complexity class `NC²`: Boolean languages decided by a family of fan-in-2
De Morgan Boolean DAG circuits of depth `O(log² n)` and polynomial size `poly(n)`. -/
def InNC2 (L : List Bool → Bool) : Prop :=
  ∃ (cd cs ds : ℕ) (C : ∀ n, BoolCirc n 1),
    (∀ n, (C n).depth ≤ cd * (Nat.log 2 (n + 2) + 1) ^ 2) ∧
    (∀ n, (C n).size ≤ cs * (n + 1) ^ ds) ∧
    ∀ x : List Bool, (C x.length).eval (wordToVec x) 0 = L x

/-- Single-bit input selector circuit: evaluates to `if x p then b1 else b0` with `depth ≤ 1`
and `size ≤ 1`. -/
def bitSelectorCirc (n : ℕ) (p : Fin n) (b0 b1 : Bool) : BoolCirc n 1 :=
  match b0, b1 with
  | false, false => BoolCirc.const1 n false
  | true, true => BoolCirc.const1 n true
  | false, true => BoolCirc.wire fun _ => p
  | true, false => (BoolCirc.wire fun _ => p).comp BoolCirc.not1

/-- Exact semantics of `bitSelectorCirc`. -/
theorem eval_bitSelectorCirc (n : ℕ) (p : Fin n) (b0 b1 : Bool) (x : Fin n → Bool) :
    (bitSelectorCirc n p b0 b1).eval x 0 = if x p then b1 else b0 := by
  cases b0 <;> cases b1 <;> cases h : x p <;> simp [bitSelectorCirc, h]

/-- Depth bound of `bitSelectorCirc`: `depth ≤ 1`. -/
theorem depth_bitSelectorCirc_le (n : ℕ) (p : Fin n) (b0 b1 : Bool) :
    (bitSelectorCirc n p b0 b1).depth ≤ 1 := by
  cases b0 <;> cases b1
  · simp [bitSelectorCirc]
  · simp [bitSelectorCirc]
  · dsimp only [bitSelectorCirc]
    exact le_trans (BoolCirc.depth_comp_le _ _) (by simp)
  · simp [bitSelectorCirc]

/-- Size bound of `bitSelectorCirc`: `size ≤ 1`. -/
theorem size_bitSelectorCirc_le (n : ℕ) (p : Fin n) (b0 b1 : Bool) :
    (bitSelectorCirc n p b0 b1).size ≤ 1 := by
  have hnot : BoolCirc.not1.size = 1 := rfl
  cases b0 <;> cases b1 <;> simp [bitSelectorCirc, hnot]

/-- Entry count `(natTransMat (M.instantiate x)) i j` assuming configuration `i` reads bit `b`. -/
def stepEntryCount {n m : ℕ} (M : InputProbLogSpaceMachine n m) (i j : Fin m) (b : Bool) : ℕ :=
  (if M.step0 i b = j then 1 else 0) + (if M.step1 i b = j then 1 else 0)

/-- Compiles a read-only-input probabilistic log-space machine `M` into a depth-`1` Boolean circuit
that maps an `n`-bit input `x` to `encodeMatBits r (natTransMat (M.instantiate x))`. -/
def encodeTransMatCirc {n m : ℕ} (M : InputProbLogSpaceMachine n m) (r : ℕ) :
    BoolCirc n (m * m * 2 ^ r) :=
  let B := 2 ^ r
  BoolCirc.parBlocks fun idx : Fin (m * m) =>
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd idx.2 (by simp)
      · exact h
    let i : Fin m := ⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩
    let j : Fin m := ⟨idx.1 % m, Nat.mod_lt _ hm⟩
    BoolCirc.parVec fun b : Fin B =>
      match M.headPos i with
      | none => BoolCirc.const1 n ((stepEntryCount M i j false).testBit b.1)
      | some p =>
          bitSelectorCirc n p
            ((stepEntryCount M i j false).testBit b.1)
            ((stepEntryCount M i j true).testBit b.1)

/-- Exact semantic correctness of `encodeTransMatCirc`. -/
theorem eval_encodeTransMatCirc {n m : ℕ} (M : InputProbLogSpaceMachine n m) (r : ℕ)
    (x : Fin n → Bool) :
    (encodeTransMatCirc M r).eval x = encodeMatBits r (natTransMat (M.instantiate x)) := by
  let B := 2 ^ r
  have hB : 0 < B := Nat.pos_of_ne_zero (by positivity)
  ext pos
  let e : Fin (m * m) := ⟨pos.1 / B, (Nat.div_lt_iff_lt_mul hB).mpr pos.2⟩
  let b : Fin B := ⟨pos.1 % B, Nat.mod_lt _ hB⟩
  have hpos : e.1 * B + b.1 = pos.1 := Nat.div_add_mod' pos.1 B
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd e.2 (by simp)
    · exact h
  have hEqPos : pos = ⟨e.1 * B + b.1, by rw [hpos]; exact pos.2⟩ := Fin.ext hpos.symm
  rw [hEqPos]
  dsimp only [encodeTransMatCirc]
  rw [BoolCirc.eval_parBlocks, BoolCirc.eval_parVec]
  simp only [encodeMatBits, natToBits]
  have hdiv : (e.1 * B + b.1) / B = e.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b.2, Nat.add_zero]
  have hmod : (e.1 * B + b.1) % 2 ^ r = b.1 := by
    dsimp only [B]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  have he_eq : (⟨(e.1 * B + b.1) / 2 ^ r,
      (Nat.div_lt_iff_lt_mul hB).mpr (by rw [hpos]; exact pos.2)⟩ : Fin (m * m)) = e :=
    Fin.ext hdiv
  rw [he_eq, hmod]
  simp only [matToVec, natTransMat, InputProbLogSpaceMachine.instantiate,
    InputProbLogSpaceMachine.readBit]
  let i : Fin m := ⟨e.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr e.2⟩
  let j : Fin m := ⟨e.1 % m, Nat.mod_lt _ hm⟩
  change (match M.headPos i with
    | none => BoolCirc.const1 n ((stepEntryCount M i j false).testBit b.1)
    | some p => bitSelectorCirc n p ((stepEntryCount M i j false).testBit b.1)
        ((stepEntryCount M i j true).testBit b.1)).eval x 0 =
    ((if M.step0 i (match M.headPos i with | none => false | some p => x p) = j then 1 else 0) +
     (if M.step1 i (match M.headPos i with | none => false | some p => x p) = j then 1 else 0)).testBit b.1
  cases M.headPos i with
  | none =>
      simp only [BoolCirc.eval_const1, stepEntryCount]
  | some p =>
      rw [eval_bitSelectorCirc]
      cases hxp : x p <;> simp [stepEntryCount, hxp]

/-- Depth bound of `encodeTransMatCirc`: `depth ≤ 1`. -/
theorem depth_encodeTransMatCirc_le {n m : ℕ} (M : InputProbLogSpaceMachine n m) (r : ℕ) :
    (encodeTransMatCirc M r).depth ≤ 1 := by
  dsimp only [encodeTransMatCirc]
  refine BoolCirc.depth_parBlocks_le _ fun idx => BoolCirc.depth_parVec_le _ fun b => ?_
  cases M.headPos _ with
  | none => simp
  | some p => exact depth_bitSelectorCirc_le n p _ _

/-- Size bound of `encodeTransMatCirc`: `size ≤ m ^ 2 * 2 ^ r`. -/
theorem size_encodeTransMatCirc_le {n m : ℕ} (M : InputProbLogSpaceMachine n m) (r : ℕ) :
    (encodeTransMatCirc M r).size ≤ m ^ 2 * 2 ^ r := by
  dsimp only [encodeTransMatCirc]
  rw [BoolCirc.size_parBlocks]
  calc _ ≤ ∑ _idx : Fin (m * m), 2 ^ r := by
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [BoolCirc.size_parVec]
        calc _ ≤ ∑ _b : Fin (2 ^ r), 1 := by
              refine Finset.sum_le_sum fun b _ => ?_
              cases M.headPos _ with
              | none => simp
              | some p => exact size_bitSelectorCirc_le n p _ _
          _ = 2 ^ r := by simp
    _ = m ^ 2 * 2 ^ r := by simp [pow_two]

/-- **BCP (1983) Probabilistic-to-Boolean-`NC²` Compiler (`compileProbMachineCirc`):**
Given an `n`-input `m`-state read-only probabilistic machine `M` and squaring exponent `k`,
compiles `x ↦ decide (2 ^ (2 ^ k - 1) < acceptCount (M.instantiate x) (2 ^ k))` into a pure
fan-in-2 Boolean DAG circuit of depth `O(k · (log m + k))` and size `O(k · m³ · (2^k)²)`. -/
def compileProbMachineCirc {n m : ℕ} (M : InputProbLogSpaceMachine n m) (k : ℕ) :
    BoolCirc n 1 :=
  let r := k + 1
  let B := 2 ^ r
  let enc := encodeTransMatCirc M r
  let pow := parMatPow2Bool m r k
  let entryIdx : ℕ := M.start.1 * m + M.accept.1
  have hentry : entryIdx < m * m := by
    dsimp only [entryIdx]; have := M.start.2; have := M.accept.2; nlinarith
  let extract : BoolCirc (m * m * B) B :=
    BoolCirc.wire fun b : Fin B => ⟨entryIdx * B + b.1, by have := b.2; nlinarith⟩
  let thresh : ℕ := 2 ^ (2 ^ k - 1)
  let threshCirc : BoolCirc (m * m * B) B :=
    BoolCirc.parVec fun b : Fin B => BoolCirc.const1 (m * m * B) (thresh.testBit b.1)
  let cmpStage : BoolCirc (m * m * B) 2 :=
    (BoolCirc.castOut (by omega : B + B = 2 * B) (extract.par threshCirc)).comp (parCmpPow2Circ r)
  let pickGt : BoolCirc 2 1 := BoolCirc.wire fun _ => (1 : Fin 2)
  ((enc.comp pow).comp cmpStage).comp pickGt

/-- Exact semantic correctness of `compileProbMachineCirc`. -/
theorem eval_compileProbMachineCirc {n m : ℕ} (M : InputProbLogSpaceMachine n m) (k : ℕ)
    (x : Fin n → Bool) :
    (compileProbMachineCirc M k).eval x 0 =
      decide (2 ^ (2 ^ k - 1) < acceptCount (M.instantiate x) (2 ^ k) (M.instantiate x).start) := by
  let r := k + 1
  let B := 2 ^ r
  have hB : 0 < B := Nat.pos_of_ne_zero (by positivity)
  let Mx := M.instantiate x
  let A := natTransMat Mx ^ (2 ^ k)
  let entryIdx : Fin (m * m) := ⟨M.start.1 * m + M.accept.1, by
    have := M.start.2; have := M.accept.2; nlinarith⟩
  have hpow : ((encodeTransMatCirc M r).comp (parMatPow2Bool m r k)).eval x =
      encodeMatBits r A := by
    rw [BoolCirc.eval_comp_fun, eval_encodeTransMatCirc, parMatPow2Bool_natTransMat]
  have hA_lt : A M.start M.accept < 2 ^ B := by
    have h1 := natTransMat_pow_le Mx (2 ^ k) M.start M.accept
    have h2 : 2 ^ k < B := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
    exact Nat.lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega) h2)
  have hthresh_lt : 2 ^ (2 ^ k - 1) < 2 ^ B := by
    have h1 : 2 ^ k - 1 < B := by
      have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
      dsimp only [B, r]; omega
    exact Nat.pow_lt_pow_right (by omega) h1
  dsimp only [compileProbMachineCirc]
  rw [BoolCirc.eval_comp, BoolCirc.eval_wire, BoolCirc.eval_comp, hpow, BoolCirc.eval_comp]
  have hcmp := (eval_parCmpPow2Circ r
    ((BoolCirc.castOut (by omega : B + B = 2 * B)
      ((BoolCirc.wire fun b : Fin B => (⟨entryIdx.1 * B + b.1, by
          have := entryIdx.2; have := b.2; nlinarith⟩ : Fin (m * m * B))).par
        (BoolCirc.parVec fun b : Fin B =>
          BoolCirc.const1 (m * m * B) ((2 ^ (2 ^ k - 1)).testBit b.1)))).eval
      (encodeMatBits r A))).2
  rw [hcmp]
  have hA_bits :
      (fun i : Fin B =>
        (BoolCirc.castOut (by omega : B + B = 2 * B)
          ((BoolCirc.wire fun b : Fin B => (⟨entryIdx.1 * B + b.1, by
              have := entryIdx.2; have := b.2; nlinarith⟩ : Fin (m * m * B))).par
            (BoolCirc.parVec fun b : Fin B =>
              BoolCirc.const1 (m * m * B) ((2 ^ (2 ^ k - 1)).testBit b.1)))).eval
          (encodeMatBits r A) ⟨i.1, by omega⟩) =
      natToBits B (A M.start M.accept) := by
    ext i
    rw [BoolCirc.eval_castOut, BoolCirc.eval_par_left _ _ _ _ i.2, BoolCirc.eval_wire]
    simp only [encodeMatBits]
    have hdiv : (entryIdx.1 * B + i.1) / B = entryIdx.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt i.2, Nat.add_zero]
    have hmod : (entryIdx.1 * B + i.1) % B = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le M.start.1) M.start.2
    have hmat : matToVec A ⟨(entryIdx.1 * B + i.1) / B, (Nat.div_lt_iff_lt_mul hB).mpr
        (by have := entryIdx.2; have := i.2; nlinarith)⟩ = A M.start M.accept := by
      simp only [hdiv, matToVec, entryIdx]
      congr 1
      · exact Fin.ext (by
          dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt M.accept.2,
            Nat.add_zero])
      · exact Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt M.accept.2])
    rw [hmat]
    exact congrArg (natToBits B (A M.start M.accept)) (Fin.ext hmod)
  have hT_bits :
      (fun i : Fin B =>
        (BoolCirc.castOut (by omega : B + B = 2 * B)
          ((BoolCirc.wire fun b : Fin B => (⟨entryIdx.1 * B + b.1, by
              have := entryIdx.2; have := b.2; nlinarith⟩ : Fin (m * m * B))).par
            (BoolCirc.parVec fun b : Fin B =>
              BoolCirc.const1 (m * m * B) ((2 ^ (2 ^ k - 1)).testBit b.1)))).eval
          (encodeMatBits r A) ⟨B + i.1, by omega⟩) =
      natToBits B (2 ^ (2 ^ k - 1)) := by
    ext i
    rw [BoolCirc.eval_castOut,
      BoolCirc.eval_par_right _ _ _ _ (show ¬(B + i.1 < B) by omega),
      BoolCirc.eval_parVec, BoolCirc.eval_const1]
    simp [natToBits]
  rw [hA_bits, hT_bits, bitsToNat_natToBits hA_lt, bitsToNat_natToBits hthresh_lt]
  have hcnt : A M.start M.accept = acceptCount Mx (2 ^ k) Mx.start :=
    (acceptCount_eq_natTransMat_pow Mx (2 ^ k) Mx.start).symm
  rw [hcnt]

/-- Depth bound of `compileProbMachineCirc`: `O(k · (log m + k))`. -/
theorem depth_compileProbMachineCirc_le {n m : ℕ} (M : InputProbLogSpaceMachine n m) (k : ℕ) :
    (compileProbMachineCirc M k).depth ≤
      k * (12 * Nat.clog 2 m + 18 * (k + 1) + 13) + 2 * (k + 1) + 4 := by
  dsimp only [compileProbMachineCirc]
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  simp only [BoolCirc.depth_wire, Nat.add_zero]
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  have h1 : ((encodeTransMatCirc M (k + 1)).comp (parMatPow2Bool m (k + 1) k)).depth ≤
      1 + k * (12 * Nat.clog 2 m + 18 * (k + 1) + 13) :=
    le_trans (BoolCirc.depth_comp_le _ _)
      (Nat.add_le_add (depth_encodeTransMatCirc_le M (k + 1)) (depth_parMatPow2Bool_le m (k + 1) k))
  have h2_stage : ∀ (C0 : BoolCirc (m * m * 2 ^ (k + 1)) (2 * 2 ^ (k + 1))),
      C0.depth ≤ 0 → (C0.comp (parCmpPow2Circ (k + 1))).depth ≤ 2 * (k + 1) + 3 := by
    intro C0 h0
    have hc := depth_parCmpPow2Circ_le (k + 1)
    have hcomp := BoolCirc.depth_comp_le C0 (parCmpPow2Circ (k + 1))
    omega
  refine le_trans (Nat.add_le_add h1 (h2_stage _ ?_)) (by omega)
  rw [BoolCirc.depth_castOut]
  have hpar : (BoolCirc.wire (n := m * m * 2 ^ (k + 1)) (m := 2 ^ (k + 1)) fun b =>
      ⟨(M.start.1 * m + M.accept.1) * 2 ^ (k + 1) + b.1, by
        have hentry : M.start.1 * m + M.accept.1 < m * m := by
          have := M.start.2; have := M.accept.2; nlinarith
        have := b.2; nlinarith⟩).depth ≤ 0 := by simp
  have hconst : (BoolCirc.parVec fun b : Fin (2 ^ (k + 1)) =>
      BoolCirc.const1 (m * m * 2 ^ (k + 1)) ((2 ^ (2 ^ k - 1)).testBit b.1)).depth ≤ 0 :=
    BoolCirc.depth_parVec_le _ fun _ => by simp
  exact le_trans (BoolCirc.depth_par_le _ _) (max_le hpar hconst)

/-- Polynomial size bound of `compileProbMachineCirc`. -/
theorem size_compileProbMachineCirc_le {n m : ℕ} (M : InputProbLogSpaceMachine n m) (k : ℕ) :
    (compileProbMachineCirc M k).size ≤
      m ^ 2 * 2 ^ (k + 1) + k * (m ^ 2 * ((172 * m + 55) * (2 ^ (k + 1)) ^ 2)) +
        10 * 2 ^ (k + 1) := by
  dsimp only [compileProbMachineCirc]
  simp only [BoolCirc.size_comp, BoolCirc.size_castOut, BoolCirc.size_par, BoolCirc.size_wire,
    BoolCirc.size_parVec, BoolCirc.size_const1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, Nat.zero_add, Nat.add_zero]
  have h1 := size_encodeTransMatCirc_le M (k + 1)
  have h2 := size_parMatPow2Bool_le m (k + 1) k
  have h3 := size_parCmpPow2Circ_le (k + 1)
  omega

/-- Exact rational-to-integer threshold equivalence for `k ≥ 1`:
`acceptProb M (2 ^ k) > 1 / 2` iff `2 ^ (2 ^ k - 1) < acceptCount M (2 ^ k) M.start`. -/
theorem acceptProb_gt_half_iff_count_gt {m : ℕ} (M : ProbLogSpaceMachine m) {k : ℕ}
    (_hk : 1 ≤ k) :
    acceptProb M (2 ^ k) > 1 / 2 ↔ 2 ^ (2 ^ k - 1) < acceptCount M (2 ^ k) M.start := by
  unfold acceptProb acceptProbFrom
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hpow2 : (2 : ℚ) ^ (2 ^ k) = 2 * (2 : ℚ) ^ (2 ^ k - 1) := by
    cases ht : 2 ^ k with
    | zero => omega
    | succ t => simp [pow_succ']
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 ^ k) := by positivity
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpos, one_mul, hpow2]
  have hcast : ((2 ^ (2 ^ k - 1) : ℕ) : ℚ) = (2 : ℚ) ^ (2 ^ k - 1) := by push_cast; rfl
  constructor
  · intro h
    have h' : (2 : ℚ) ^ (2 ^ k - 1) < (acceptCount M (2 ^ k) M.start : ℚ) := by linarith
    rw [← hcast] at h'
    exact Nat.cast_lt.mp h'
  · intro h
    have h' : ((2 ^ (2 ^ k - 1) : ℕ) : ℚ) < (acceptCount M (2 ^ k) M.start : ℚ) :=
      Nat.cast_lt.mpr h
    rw [hcast] at h'
    linarith

private theorem clog_poly_le_linear_log (c d n : ℕ) :
    Nat.clog 2 (c * (n + 1) ^ d + 2) ≤ (c + d + 2) * (Nat.log 2 (n + 2) + 1) := by
  have hlog : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 2)
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by omega
  have hpow_d : (n + 1) ^ d ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d := Nat.pow_le_pow_left hn1 d
  have hc_le : c + 2 ≤ 2 ^ (c + 2) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (by omega)
  have hbound : c * (n + 1) ^ d + 2 ≤ 2 ^ ((c + d + 2) * (Nat.log 2 (n + 2) + 1)) := by
    calc c * (n + 1) ^ d + 2
        ≤ (c + 2) * (n + 1) ^ d := by nlinarith
      _ ≤ 2 ^ (c + 2) * (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d := Nat.mul_le_mul hc_le hpow_d
      _ = 2 ^ (c + 2 + d * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ ((c + d + 2) * (Nat.log 2 (n + 2) + 1)) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have hge1 : 1 ≤ Nat.log 2 (n + 2) + 1 := by omega
          nlinarith
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hbound

/-- **Borodin–Cook–Pippenger (1983) Main Inclusion (`inPL_subset_inNC2`):**
Every language in polynomial-time unbounded-error probabilistic log-space (`InPL`) is decided
by an explicit fan-in-2 Boolean `NC²` circuit family (`depth = O(log² n)`, `size = poly(n)`). -/
theorem inPL_subset_inNC2 {L : List Bool → Bool} (hL : InPL L) : InNC2 L := by
  obtain ⟨F, hdec⟩ := hL
  obtain ⟨cs_m, ds_m, hstates⟩ := F.poly_states
  obtain ⟨ct, dt, htime⟩ := F.poly_time
  -- Freeze each machine at its step horizon `T = F.timeBound n` so that power-of-two horizon
  -- `2 ^ k ≥ T + 1` preserves the exact step-`T` acceptance probability.
  let Mf : ∀ n, InputProbLogSpaceMachine n ((F.timeBound n + 1) * F.numStates n + 2) :=
    fun n => freezeAtTime (F.machine n) (F.numStates_pos n) (F.timeBound n)
  let K : ℕ → ℕ := fun n => Nat.clog 2 (F.timeBound n + 2)
  let C : ∀ n, BoolCirc n 1 := fun n => compileProbMachineCirc (Mf n) (K n)
  -- Polynomial upper bound on `Mf`'s state count `m'(n) = (timeBound n + 1) * numStates n + 2`.
  let cm := (ct + 1) * (cs_m + 1) + 2
  let dm := dt + ds_m
  have hm_poly : ∀ n, (F.timeBound n + 1) * F.numStates n + 2 ≤ cm * (n + 1) ^ dm := by
    intro n
    have h1 := hstates n
    have h2 := htime n
    have hge_t : 1 ≤ (n + 1) ^ dt := Nat.one_le_pow dt (n + 1) (by omega)
    have hge_m : 1 ≤ (n + 1) ^ ds_m := Nat.one_le_pow ds_m (n + 1) (by omega)
    have hge_dm : 1 ≤ (n + 1) ^ dm := Nat.one_le_pow dm (n + 1) (by omega)
    have h2' : F.timeBound n + 1 ≤ (ct + 1) * (n + 1) ^ dt := by nlinarith
    have h1' : F.numStates n ≤ (cs_m + 1) * (n + 1) ^ ds_m := by nlinarith
    have hprod : (F.timeBound n + 1) * F.numStates n ≤
        ((ct + 1) * (cs_m + 1)) * (n + 1) ^ dm := by
      calc (F.timeBound n + 1) * F.numStates n
          ≤ ((ct + 1) * (n + 1) ^ dt) * ((cs_m + 1) * (n + 1) ^ ds_m) := Nat.mul_le_mul h2' h1'
        _ = ((ct + 1) * (cs_m + 1)) * (n + 1) ^ dm := by dsimp [dm]; rw [pow_add]; ring
    dsimp [cm]
    nlinarith
  -- Logarithmic upper bounds on `K n` and `Nat.clog 2 (m'(n))`.
  let aK := ct + dt + 2
  let aM := cm + dm + 2
  have hK_log : ∀ n, K n ≤ aK * (Nat.log 2 (n + 2) + 1) := by
    intro n
    have h1 : F.timeBound n + 2 ≤ ct * (n + 1) ^ dt + 2 := by have := htime n; omega
    exact le_trans (Nat.clog_mono_right 2 h1) (clog_poly_le_linear_log ct dt n)
  have hM_log : ∀ n, Nat.clog 2 ((F.timeBound n + 1) * F.numStates n + 2) ≤
      aM * (Nat.log 2 (n + 2) + 1) := by
    intro n
    have h1 : (F.timeBound n + 1) * F.numStates n + 2 ≤ cm * (n + 1) ^ dm + 2 :=
      le_trans (hm_poly n) (Nat.le_add_right _ 2)
    exact le_trans (Nat.clog_mono_right 2 h1) (clog_poly_le_linear_log cm dm n)
  -- Polynomial upper bound on `B(n) = 2 ^ (K n + 1)`.
  let cB := 4 * (ct + 2) + 6
  have hB_poly : ∀ n, 2 ^ (K n + 1) ≤ cB * (n + 1) ^ dt := by
    intro n
    have hpow := pow_clog_two_le (F.timeBound n + 2)
    have h2 := htime n
    have hge : 1 ≤ (n + 1) ^ dt := Nat.one_le_pow dt (n + 1) (by omega)
    rw [pow_succ]
    dsimp only [K, cB]
    nlinarith
  -- Assemble depth constant `cd`, size constant `cs`, and size degree `ds`.
  let cd := aK * (12 * aM + 18 * aK + 31) + 2 * aK + 6
  let cs := cm ^ 2 * cB + cB * (cm ^ 2 * ((172 * cm + 55) * cB ^ 2)) + 10 * cB
  let ds := 3 * dm + 3 * dt
  refine ⟨cd, cs, ds, C, ?_, ?_, ?_⟩
  · -- `O(log² n)` Boolean depth bound
    intro n
    let Llog := Nat.log 2 (n + 2) + 1
    have hL1 : 1 ≤ Llog := by omega
    have hLsq : Llog ≤ Llog ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hL1
    have h1 := depth_compileProbMachineCirc_le (Mf n) (K n)
    have hK := hK_log n
    have hM := hM_log n
    have hstep1 : 12 * Nat.clog 2 ((F.timeBound n + 1) * F.numStates n + 2) + 18 * (K n + 1) + 13 ≤
        (12 * aM + 18 * aK + 31) * Llog := by
      dsimp only [Llog] at hK hM ⊢; nlinarith
    have hprod : K n * (12 * Nat.clog 2 ((F.timeBound n + 1) * F.numStates n + 2) +
        18 * (K n + 1) + 13) ≤ (aK * (12 * aM + 18 * aK + 31)) * Llog ^ 2 := by
      calc K n * (12 * Nat.clog 2 ((F.timeBound n + 1) * F.numStates n + 2) + 18 * (K n + 1) + 13)
          ≤ (aK * Llog) * ((12 * aM + 18 * aK + 31) * Llog) := Nat.mul_le_mul hK hstep1
        _ = (aK * (12 * aM + 18 * aK + 31)) * Llog ^ 2 := by ring
    dsimp only [C, cd]
    nlinarith
  · -- Polynomial Boolean size bound
    intro n
    let m' := (F.timeBound n + 1) * F.numStates n + 2
    let B := 2 ^ (K n + 1)
    let P := n + 1
    have hP1 : 1 ≤ P := by omega
    have h1 := size_compileProbMachineCirc_le (Mf n) (K n)
    have hm := hm_poly n
    have hB := hB_poly n
    have hK_le_B : K n ≤ B := by
      have hlt : K n < 2 ^ (K n) := Nat.lt_two_pow_self
      have hle : 2 ^ (K n) ≤ 2 ^ (K n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      dsimp only [B]; omega
    have hm_le_P : m' ≤ cm * P ^ dm := hm
    have hB_le_P : B ≤ cB * P ^ dt := hB
    have hPdm : 1 ≤ P ^ dm := Nat.one_le_pow dm P hP1
    have hPdt : 1 ≤ P ^ dt := Nat.one_le_pow dt P hP1
    have hterm1 : m' ^ 2 * B ≤ (cm ^ 2 * cB) * P ^ ds := by
      have hsq : m' ^ 2 ≤ (cm * P ^ dm) ^ 2 := Nat.pow_le_pow_left hm_le_P 2
      have hpow : P ^ (2 * dm + dt) ≤ P ^ ds :=
        Nat.pow_le_pow_right hP1 (by dsimp [ds]; omega)
      calc m' ^ 2 * B ≤ (cm * P ^ dm) ^ 2 * (cB * P ^ dt) := Nat.mul_le_mul hsq hB_le_P
        _ = (cm ^ 2 * cB) * P ^ (2 * dm + dt) := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm dm 2, pow_add]; ring
        _ ≤ (cm ^ 2 * cB) * P ^ ds := Nat.mul_le_mul_left _ hpow
    have hterm2 : K n * (m' ^ 2 * ((172 * m' + 55) * B ^ 2)) ≤
        (cB * (cm ^ 2 * ((172 * cm + 55) * cB ^ 2))) * P ^ ds := by
      have hsqm : m' ^ 2 ≤ cm ^ 2 * P ^ (2 * dm) := by
        calc m' ^ 2 ≤ (cm * P ^ dm) ^ 2 := Nat.pow_le_pow_left hm_le_P 2
          _ = cm ^ 2 * P ^ (2 * dm) := by rw [mul_pow, ← pow_mul, Nat.mul_comm dm 2]
      have hlin : 172 * m' + 55 ≤ (172 * cm + 55) * P ^ dm := by nlinarith
      have hsqB : B ^ 2 ≤ cB ^ 2 * P ^ (2 * dt) := by
        calc B ^ 2 ≤ (cB * P ^ dt) ^ 2 := Nat.pow_le_pow_left hB_le_P 2
          _ = cB ^ 2 * P ^ (2 * dt) := by rw [mul_pow, ← pow_mul, Nat.mul_comm dt 2]
      have hKB : K n ≤ cB * P ^ dt := le_trans hK_le_B hB_le_P
      have hmid : (172 * m' + 55) * B ^ 2 ≤
          ((172 * cm + 55) * cB ^ 2) * P ^ (dm + 2 * dt) := by
        calc (172 * m' + 55) * B ^ 2
            ≤ ((172 * cm + 55) * P ^ dm) * (cB ^ 2 * P ^ (2 * dt)) := Nat.mul_le_mul hlin hsqB
          _ = ((172 * cm + 55) * cB ^ 2) * P ^ (dm + 2 * dt) := by rw [pow_add]; ring
      have hmid2 : m' ^ 2 * ((172 * m' + 55) * B ^ 2) ≤
          (cm ^ 2 * ((172 * cm + 55) * cB ^ 2)) * P ^ (3 * dm + 2 * dt) := by
        calc m' ^ 2 * ((172 * m' + 55) * B ^ 2)
            ≤ (cm ^ 2 * P ^ (2 * dm)) * (((172 * cm + 55) * cB ^ 2) * P ^ (dm + 2 * dt)) :=
              Nat.mul_le_mul hsqm hmid
          _ = (cm ^ 2 * ((172 * cm + 55) * cB ^ 2)) * P ^ (3 * dm + 2 * dt) := by
              rw [show 3 * dm + 2 * dt = 2 * dm + (dm + 2 * dt) by omega, pow_add]; ring
      calc K n * (m' ^ 2 * ((172 * m' + 55) * B ^ 2))
          ≤ (cB * P ^ dt) * ((cm ^ 2 * ((172 * cm + 55) * cB ^ 2)) * P ^ (3 * dm + 2 * dt)) :=
            Nat.mul_le_mul hKB hmid2
        _ = (cB * (cm ^ 2 * ((172 * cm + 55) * cB ^ 2))) * P ^ ds := by
            rw [show ds = dt + (3 * dm + 2 * dt) by dsimp [ds]; omega, pow_add]; ring
    have hterm3 : 10 * B ≤ (10 * cB) * P ^ ds := by
      have hpow : P ^ dt ≤ P ^ ds := Nat.pow_le_pow_right hP1 (by dsimp [ds]; omega)
      calc 10 * B ≤ 10 * (cB * P ^ dt) := Nat.mul_le_mul_left 10 hB_le_P
        _ = (10 * cB) * P ^ dt := by ring
        _ ≤ (10 * cB) * P ^ ds := Nat.mul_le_mul_left _ hpow
    dsimp only [C, cs]
    calc (compileProbMachineCirc (Mf n) (K n)).size
        ≤ m' ^ 2 * B + K n * (m' ^ 2 * ((172 * m' + 55) * B ^ 2)) + 10 * B := h1
      _ ≤ (cm ^ 2 * cB) * P ^ ds +
            (cB * (cm ^ 2 * ((172 * cm + 55) * cB ^ 2))) * P ^ ds + (10 * cB) * P ^ ds := by
          omega
      _ = (cm ^ 2 * cB + cB * (cm ^ 2 * ((172 * cm + 55) * cB ^ 2)) + 10 * cB) * P ^ ds := by ring
  · -- Exact language equivalence
    intro x
    let n := x.length
    have hK_pos : 1 ≤ K n := Nat.clog_pos (by omega) (by omega)
    have hT_le : F.timeBound n + 1 ≤ 2 ^ K n := by
      have h := Nat.le_pow_clog (by omega : 1 < 2) (F.timeBound n + 2)
      dsimp only [K]; omega
    have hfreeze := freezeAtTime_acceptProb_eq (F.machine n) (F.numStates_pos n) (F.timeBound n)
      (2 ^ K n) hT_le (wordToVec x)
    dsimp only [C]
    rw [eval_compileProbMachineCirc]
    have hiff := acceptProb_gt_half_iff_count_gt ((Mf n).instantiate (wordToVec x)) hK_pos
    have hspec := hdec x
    cases hLx : L x
    · have hlt := hspec.2 hLx
      apply decide_eq_false
      intro hgt
      have hprob : acceptProb ((Mf n).instantiate (wordToVec x)) (2 ^ K n) > 1 / 2 := hiff.mpr hgt
      rw [hfreeze] at hprob
      linarith
    · have hgt_prob := hspec.1 hLx
      apply decide_eq_true
      rw [← hiff, hfreeze]
      exact hgt_prob

/-- **Flagship Theorem 1 (`bcp83_rl_bpl_pl_in_nc2`):**
The complete Borodin–Cook–Pippenger (1983) space-bounded probabilistic inclusion chain:
`InL ⊆ InRL ⊆ InBPL ⊆ InPL ⊆ InNC2`. -/
theorem bcp83_rl_bpl_pl_in_nc2 :
    (∀ L, InL L → InRL L) ∧
    (∀ L, InRL L → InBPL L) ∧
    (∀ L, InBPL L → InPL L) ∧
    (∀ L, InPL L → InNC2 L) :=
  ⟨fun _ => inL_subset_inRL, fun _ => inRL_subset_inBPL,
   fun _ => inBPL_subset_inPL, fun _ => inPL_subset_inNC2⟩

/-- Corollary: one-sided-error probabilistic log-space sits inside `NC²` (`RL ⊆ NC²`). -/
theorem inRL_subset_inNC2 {L : List Bool → Bool} (h : InRL L) : InNC2 L :=
  inPL_subset_inNC2 (inBPL_subset_inPL (inRL_subset_inBPL h))

/-- Corollary: bounded-error probabilistic log-space sits inside `NC²` (`BPL ⊆ NC²`). -/
theorem inBPL_subset_inNC2 {L : List Bool → Bool} (h : InBPL L) : InNC2 L :=
  inPL_subset_inNC2 (inBPL_subset_inPL h)

/-- Corollary: deterministic log-space sits inside `NC²` (`L ⊆ NC²`). -/
theorem inL_subset_inNC2 {L : List Bool → Bool} (h : InL L) : InNC2 L :=
  inRL_subset_inNC2 (inL_subset_inRL h)

/-- **Stationary / Infinite-Horizon Cramer Reduction (`absorbingProb_eq_inv_mulVec`):**
Whenever `det (absorbingSystemMat M) ≠ 0`, any absorbing probability vector `p` of `M` equals
`(absorbingSystemMat M)⁻¹ *ᵥ absorbingRhs M` exactly over `ℚ`, reducing infinite-horizon
Markov-chain acceptance probabilities directly to matrix inversion (`MatInv` / `DET`). -/
theorem absorbingProb_eq_inv_mulVec {m : ℕ} (M : ProbLogSpaceMachine m) (p : Fin m → ℚ)
    (hp : IsAbsorbingProb M p) (hdet : (absorbingSystemMat M).det ≠ 0) :
    p = (absorbingSystemMat M)⁻¹ *ᵥ absorbingRhs M := by
  have hmul : absorbingSystemMat M *ᵥ p = absorbingRhs M := (isAbsorbingProb_iff_mulVec M p).mp hp
  have hunit : IsUnit (absorbingSystemMat M).det := isUnit_iff_ne_zero.mpr hdet
  calc p = (1 : Matrix (Fin m) (Fin m) ℚ) *ᵥ p := by simp
    _ = ((absorbingSystemMat M)⁻¹ * absorbingSystemMat M) *ᵥ p := by
        rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (absorbingSystemMat M)⁻¹ *ᵥ (absorbingSystemMat M *ᵥ p) := by rw [Matrix.mulVec_mulVec]
    _ = (absorbingSystemMat M)⁻¹ *ᵥ absorbingRhs M := by rw [hmul]

/-- **Cramer Determinant-Adjugate Identity (`absorbingProb_cramer_det_mul`):**
For every absorbing probability vector `p` of `M` (even without inverting `det`),
`(det (absorbingSystemMat M)) • p = (absorbingSystemMat M).adjugate *ᵥ absorbingRhs M`. -/
theorem absorbingProb_cramer_det_mul {m : ℕ} (M : ProbLogSpaceMachine m) (p : Fin m → ℚ)
    (hp : IsAbsorbingProb M p) :
    (absorbingSystemMat M).det • p = (absorbingSystemMat M).adjugate *ᵥ absorbingRhs M := by
  have hmul : absorbingSystemMat M *ᵥ p = absorbingRhs M := (isAbsorbingProb_iff_mulVec M p).mp hp
  calc (absorbingSystemMat M).det • p
      = ((absorbingSystemMat M).det • (1 : Matrix (Fin m) (Fin m) ℚ)) *ᵥ p := by
        simp [Matrix.smul_mulVec]
    _ = ((absorbingSystemMat M).adjugate * absorbingSystemMat M) *ᵥ p := by
        rw [Matrix.adjugate_mul]
    _ = (absorbingSystemMat M).adjugate *ᵥ (absorbingSystemMat M *ᵥ p) := by
        rw [Matrix.mulVec_mulVec]
    _ = (absorbingSystemMat M).adjugate *ᵥ absorbingRhs M := by rw [hmul]

/-! ## Section 2: Well-Endowed Rings & `O(log² m)`-Depth Parallel Linear Algebra -/

/-- Constant arithmetic circuit emitting a fixed `m × m` matrix `A` (`depth = 0`, `size = m²`). -/
def constMatCirc {R : Type*} [Ring R] (n m : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    ArithCirc R n (m * m) :=
  ArithCirc.parVec fun idx : Fin (m * m) => ArithCirc.const1 n (matToVec A idx)

/-- Evaluation of `constMatCirc`. -/
@[simp] theorem eval_constMatCirc {R : Type*} [Ring R] (n m : ℕ) (A : Matrix (Fin m) (Fin m) R)
    (x : Fin n → R) : (constMatCirc n m A).eval x = matToVec A := by
  ext idx; simp [constMatCirc, ArithCirc.eval_parVec]

/-- Depth of `constMatCirc` is `0`. -/
@[simp] theorem depth_constMatCirc {R : Type*} [Ring R] (n m : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    (constMatCirc n m A).depth = 0 :=
  Nat.eq_zero_of_le_zero (ArithCirc.depth_parVec_le _ fun _ => by simp)

/-- Size of `constMatCirc` is `m ^ 2`. -/
@[simp] theorem size_constMatCirc {R : Type*} [Ring R] (n m : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    (constMatCirc n m A).size = m ^ 2 := by
  simp [constMatCirc, ArithCirc.size_parVec, pow_two]

/-- Parallel matrix addition `A + B` over `R` (`depth ≤ 1`, `size = m ^ 2`). -/
def parMatAdd (R : Type*) [Ring R] (m : ℕ) : ArithCirc R (2 * (m * m)) (m * m) :=
  ArithCirc.parVec fun idx : Fin (m * m) =>
    (ArithCirc.wire fun t : Fin 2 =>
      if t.1 = 0 then ⟨idx.1, by omega⟩ else ⟨m * m + idx.1, by omega⟩).comp (ArithCirc.add2 R)

/-- Exact evaluation of `parMatAdd`. -/
theorem eval_parMatAdd {R : Type*} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    (parMatAdd R m).eval (pairMatVec A B) = matToVec (A + B) := by
  ext idx
  dsimp only [parMatAdd]
  rw [ArithCirc.eval_parVec, ArithCirc.eval_comp, ArithCirc.eval_add2]
  simp only [ArithCirc.eval_wire, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, pairMatVec,
    idx.2, ↓reduceDIte, show ¬(m * m + idx.1 < m * m) by omega, Nat.add_sub_cancel_left]
  rfl

/-- Depth bound of `parMatAdd`: `depth ≤ 1`. -/
theorem depth_parMatAdd_le (R : Type*) [Ring R] (m : ℕ) : (parMatAdd R m).depth ≤ 1 := by
  dsimp only [parMatAdd]
  refine ArithCirc.depth_parVec_le _ fun _ => le_trans (ArithCirc.depth_comp_le _ _) (by simp)

/-- Size of `parMatAdd` is `m ^ 2`. -/
theorem size_parMatAdd_eq (R : Type*) [Ring R] (m : ℕ) : (parMatAdd R m).size = m ^ 2 := by
  dsimp only [parMatAdd]
  rw [ArithCirc.size_parVec]
  have h1 : (ArithCirc.add2 R).size = 1 := rfl
  simp [h1, pow_two]

/-- Parallel `I + M` circuit over `R` (`depth ≤ 1`, `size = 2 * m ^ 2`). -/
def parOneAddMat (R : Type*) [Ring R] (m : ℕ) : ArithCirc R (m * m) (m * m) :=
  (ArithCirc.castOut (by omega : m * m + m * m = 2 * (m * m))
    ((constMatCirc (m * m) m (1 : Matrix (Fin m) (Fin m) R)).par (ArithCirc.wire id))).comp
      (parMatAdd R m)

/-- Exact evaluation of `parOneAddMat`: computes `1 + M`. -/
theorem eval_parOneAddMat {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    (parOneAddMat R m).eval (matToVec M) = matToVec (1 + M) := by
  dsimp only [parOneAddMat]
  have hpair : (ArithCirc.castOut (by omega : m * m + m * m = 2 * (m * m))
      ((constMatCirc (m * m) m (1 : Matrix (Fin m) (Fin m) R)).par (ArithCirc.wire id))).eval
        (matToVec M) = pairMatVec (1 : Matrix (Fin m) (Fin m) R) M := by
    ext j
    rw [ArithCirc.eval_castOut]
    by_cases hj : j.1 < m * m
    · rw [ArithCirc.eval_par_left _ _ _ _ hj, eval_constMatCirc]; simp [pairMatVec, hj]
    · rw [ArithCirc.eval_par_right _ _ _ _ hj, ArithCirc.eval_wire]; simp [pairMatVec, hj]
  ext idx
  rw [ArithCirc.eval_comp, hpair, eval_parMatAdd]

/-- Depth bound of `parOneAddMat`: `depth ≤ 1`. -/
theorem depth_parOneAddMat_le (R : Type*) [Ring R] (m : ℕ) : (parOneAddMat R m).depth ≤ 1 := by
  dsimp only [parOneAddMat]
  refine le_trans (ArithCirc.depth_comp_le _ _) ?_
  have h0 : (ArithCirc.castOut (by omega : m * m + m * m = 2 * (m * m))
      ((constMatCirc (m * m) m (1 : Matrix (Fin m) (Fin m) R)).par (ArithCirc.wire id))).depth ≤ 0 := by
    rw [ArithCirc.depth_castOut]
    exact le_trans (ArithCirc.depth_par_le _ _) (max_le (by simp) (by simp))
  have h1 := depth_parMatAdd_le R m
  omega

/-- Size of `parOneAddMat`: `size = 2 * m ^ 2`. -/
theorem size_parOneAddMat_eq (R : Type*) [Ring R] (m : ℕ) : (parOneAddMat R m).size = 2 * m ^ 2 := by
  dsimp only [parOneAddMat]
  simp only [ArithCirc.size_comp, ArithCirc.size_castOut, ArithCirc.size_par, size_constMatCirc,
    ArithCirc.size_wire, Nat.add_zero, size_parMatAdd_eq]
  ring

/-- Indexed parallel fan-out of `r` arithmetic circuits `Fin r → ArithCirc R n w`. -/
def ArithCirc.parBlocks {R : Type*} [Ring R] {n w : ℕ} :
    ∀ {r : ℕ}, (Fin r → ArithCirc R n w) → ArithCirc R n (r * w)
  | 0, _ => ArithCirc.castOut (by simp)
      { gates := [], out := Fin.elim0, wf := trivial, out_lt := fun i => Fin.elim0 i }
  | r + 1, Cs =>
      ArithCirc.castOut (by ring)
        ((ArithCirc.parBlocks (fun i : Fin r => Cs i.castSucc)).par (Cs (Fin.last r)))

/-- Exact evaluation of `ArithCirc.parBlocks`. -/
theorem ArithCirc.eval_parBlocks {R : Type*} [Ring R] {n w : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → ArithCirc R n w) (x : Fin n → R) (b : Fin r) (j : Fin w),
      (ArithCirc.parBlocks Cs).eval x ⟨b.1 * w + j.1, by have := b.2; have := j.2; nlinarith⟩ =
        (Cs b).eval x j
  | 0, _, _, b, _ => Fin.elim0 b
  | r + 1, Cs, x, b, j => by
      dsimp only [ArithCirc.parBlocks]
      rw [ArithCirc.eval_castOut]
      by_cases hb : b.1 < r
      · have hlt : b.1 * w + j.1 < r * w := by have := j.2; nlinarith
        rw [ArithCirc.eval_par_left _ _ x _ hlt]
        exact ArithCirc.eval_parBlocks (fun i : Fin r => Cs i.castSucc) x ⟨b.1, hb⟩ j
      · have hbEq : b = Fin.last r := Fin.ext (by have := b.2; simp [Fin.last]; omega)
        subst hbEq
        rw [ArithCirc.eval_par_right _ _ x _ (show ¬(r * w + j.1 < r * w) by omega)]
        congr 1; exact Fin.ext (by simp)

/-- Exact size of `ArithCirc.parBlocks`. -/
theorem ArithCirc.size_parBlocks {R : Type*} [Ring R] {n w : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → ArithCirc R n w),
      (ArithCirc.parBlocks Cs).size = ∑ i : Fin r, (Cs i).size
  | 0, _ => by simp only [ArithCirc.parBlocks, ArithCirc.size_castOut]; rfl
  | r + 1, Cs => by
      simp only [ArithCirc.parBlocks, ArithCirc.size_castOut, ArithCirc.size_par,
        ArithCirc.size_parBlocks, Fin.sum_univ_castSucc]

/-- Depth bound of `ArithCirc.parBlocks`. -/
theorem ArithCirc.depth_parBlocks_le {R : Type*} [Ring R] {n w D : ℕ} :
    ∀ {r : ℕ} (Cs : Fin r → ArithCirc R n w),
      (∀ i : Fin r, (Cs i).depth ≤ D) → (ArithCirc.parBlocks Cs).depth ≤ D
  | 0, _, _ => by simp [ArithCirc.parBlocks, ArithCirc.depth]
  | r + 1, Cs, hD => by
      dsimp only [ArithCirc.parBlocks]
      rw [ArithCirc.depth_castOut]
      refine le_trans (ArithCirc.depth_par_le _ _) (max_le ?_ (hD (Fin.last r)))
      exact ArithCirc.depth_parBlocks_le _ (fun i => hD i.castSucc)

/-- **Division-Free General Matrix Powering (`parMatPow`):**
Computes `A ↦ A ^ T` over any commutative ring `R` via binary expansion of `T` into
`2 ^ (Nat.clog 2 (Nat.log 2 T + 2))` parallel repeated-squaring factors multiplied by
`parMatProdTree`. -/
def parMatPow (R : Type*) [Ring R] (m T : ℕ) : ArithCirc R (m * m) (m * m) :=
  let L := Nat.log 2 T + 1
  let d := Nat.clog 2 L
  let factors : ArithCirc R (m * m) (2 ^ d * (m * m)) :=
    ArithCirc.parBlocks fun b : Fin (2 ^ d) =>
      if T.testBit b.1 then parMatPow2 R m b.1 else constMatCirc (m * m) m 1
  factors.comp (parMatProdTree R m d)

private theorem listMatProd_ofFn_bitPow {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    ∀ (K T : ℕ), T < 2 ^ K →
      listMatProd (List.ofFn fun b : Fin K => if T.testBit b.1 then A ^ (2 ^ b.1) else 1) = A ^ T
  | 0, T, hT => by
      have h0 : T = 0 := by omega
      subst h0; simp [listMatProd]
  | K + 1, T, hT => by
      have hhalf : T / 2 < 2 ^ K := by rw [pow_succ'] at hT; omega
      rw [List.ofFn_succ, listMatProd]
      have htail : (fun b : Fin K => if T.testBit b.succ.1 then A ^ (2 ^ b.succ.1) else 1) =
          fun b : Fin K => if (T / 2).testBit b.1 then (A * A) ^ (2 ^ b.1) else 1 := by
        ext b i j
        rw [Fin.val_succ, Nat.testBit_succ]
        split_ifs
        · rw [pow_succ', pow_mul, sq]
        · rfl
      rw [htail, listMatProd_ofFn_bitPow (A * A) K (T / 2) hhalf]
      have hsq : (A * A) ^ (T / 2) = A ^ (2 * (T / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hsq, Fin.val_zero, pow_zero, pow_one]
      rcases Nat.mod_two_eq_zero_or_one T with hmod | hmod
      · have hb : T.testBit 0 = false := by simp [Nat.testBit_zero, hmod]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul]
        congr 1; omega
      · have hb : T.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
        simp only [hb, ↓reduceIte, ← pow_succ']
        congr 1; omega

/-- Exact semantic correctness of `parMatPow`: evaluates `A ↦ A ^ T` over any `CommRing R`. -/
theorem eval_parMatPow {R : Type*} [CommRing R] {m : ℕ} (T : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    (parMatPow R m T).eval (matToVec A) = matToVec (A ^ T) := by
  let L := Nat.log 2 T + 1
  let d := Nat.clog 2 L
  let Ms : Fin (2 ^ d) → Matrix (Fin m) (Fin m) R :=
    fun b => if T.testBit b.1 then A ^ (2 ^ b.1) else 1
  have hpack :
      (ArithCirc.parBlocks fun b : Fin (2 ^ d) =>
        if T.testBit b.1 then parMatPow2 R m b.1 else constMatCirc (m * m) m 1).eval (matToVec A) =
      packMatVec Ms := by
    ext idx
    have hmm : 0 < m * m := by
      rcases Nat.eq_zero_or_pos (m * m) with h | h
      · rw [h, Nat.mul_zero] at idx; exact absurd idx.2 (by omega)
      · exact h
    let b : Fin (2 ^ d) := ⟨idx.1 / (m * m), (Nat.div_lt_iff_lt_mul hmm).mpr idx.2⟩
    let j : Fin (m * m) := ⟨idx.1 % (m * m), Nat.mod_lt _ hmm⟩
    have hidx : idx = ⟨b.1 * (m * m) + j.1, by have := b.2; have := j.2; nlinarith⟩ :=
      Fin.ext (Nat.div_add_mod' idx.1 (m * m)).symm
    rw [hidx, ArithCirc.eval_parBlocks]
    simp only [packMatVec]
    have hdiv : (b.1 * (m * m) + j.1) / (m * m) = b.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hmm, Nat.div_eq_of_lt j.2, Nat.add_zero]
    have hmod : (b.1 * (m * m) + j.1) % (m * m) = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    have hbeq : (⟨(b.1 * (m * m) + j.1) / (m * m), by rw [hdiv]; exact b.2⟩ : Fin (2 ^ d)) = b :=
      Fin.ext hdiv
    have hjeq : (⟨(b.1 * (m * m) + j.1) % (m * m), by rw [hmod]; exact j.2⟩ : Fin (m * m)) = j :=
      Fin.ext hmod
    rw [hbeq, hjeq]
    dsimp only [Ms]
    split_ifs
    · rw [parMatPow2_eval]
    · rw [eval_constMatCirc]
  have hT_lt : T < 2 ^ (2 ^ d) := by
    have h1 : T < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) T
    have h2 : L ≤ 2 ^ d := Nat.le_pow_clog (by omega) L
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  ext idx
  dsimp only [parMatPow]
  rw [ArithCirc.eval_comp, hpack, parMatProdTree_eval]
  rw [listMatProd_ofFn_bitPow A (2 ^ d) T hT_lt]

/-- Depth bound of `parMatPow`:
`depth ≤ (2 ^ Nat.clog 2 (Nat.log 2 T + 1) + Nat.clog 2 (Nat.log 2 T + 1)) * (Nat.clog 2 m + 1)`. -/
theorem depth_parMatPow_le (R : Type*) [Ring R] (m T : ℕ) :
    (parMatPow R m T).depth ≤
      (2 ^ Nat.clog 2 (Nat.log 2 T + 1) + Nat.clog 2 (Nat.log 2 T + 1)) * (Nat.clog 2 m + 1) := by
  dsimp only [parMatPow]
  refine le_trans (ArithCirc.depth_comp_le _ _) ?_
  have h1 : (ArithCirc.parBlocks fun b : Fin (2 ^ Nat.clog 2 (Nat.log 2 T + 1)) =>
      if T.testBit b.1 then parMatPow2 R m b.1 else constMatCirc (m * m) m 1).depth ≤
      2 ^ Nat.clog 2 (Nat.log 2 T + 1) * (Nat.clog 2 m + 1) := by
    refine ArithCirc.depth_parBlocks_le _ fun b => ?_
    split_ifs
    · exact le_trans (parMatPow2_depth_le (R := R) m b.1)
        (Nat.mul_le_mul_right _ (Nat.le_of_lt b.2))
    · simp
  have h2 := parMatProdTree_depth_le (R := R) m (Nat.clog 2 (Nat.log 2 T + 1))
  rw [Nat.add_mul]; omega

/-- Polynomial size bound of `parMatPow`. -/
theorem size_parMatPow_le (R : Type*) [Ring R] (m T : ℕ) :
    (parMatPow R m T).size ≤
      ((2 ^ Nat.clog 2 (Nat.log 2 T + 1)) ^ 2 + 2 ^ Nat.clog 2 (Nat.log 2 T + 1)) *
        (m ^ 2 * (5 * m + 2)) := by
  let d := Nat.clog 2 (Nat.log 2 T + 1)
  dsimp only [parMatPow]
  rw [ArithCirc.size_comp, ArithCirc.size_parBlocks]
  have h1 : (∑ b : Fin (2 ^ d),
      (if T.testBit b.1 then parMatPow2 R m b.1 else constMatCirc (m * m) m 1).size) ≤
      (2 ^ d) ^ 2 * (m ^ 2 * (5 * m + 2)) := by
    calc _ ≤ ∑ _b : Fin (2 ^ d), (2 ^ d * (m ^ 2 * (5 * m + 2))) := by
          refine Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · exact le_trans (parMatPow2_size_le (R := R) m b.1)
              (Nat.mul_le_mul_right _ (Nat.le_of_lt b.2))
          · rw [size_constMatCirc]
            have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
            have hmm : m ^ 2 ≤ m ^ 2 * (5 * m + 2) := by nlinarith
            exact le_trans hmm (Nat.le_mul_of_pos_left _ hpos)
      _ = (2 ^ d) ^ 2 * (m ^ 2 * (5 * m + 2)) := by simp [pow_two, Nat.mul_assoc]
  have h2 := parMatProdTree_size_le (R := R) m d
  have hsub : 2 ^ d - 1 ≤ 2 ^ d := Nat.sub_le _ _
  have h2' : (parMatProdTree R m d).size ≤ 2 ^ d * (m ^ 2 * (5 * m + 2)) :=
    le_trans h2 (Nat.mul_le_mul_right _ hsub)
  rw [Nat.add_mul]
  dsimp only [d] at h1 h2' ⊢
  omega

/-! ### Section 2.1: Division-Free Parallel Unit-Lower-Triangular Matrix Inversion -/

/-- Predicate asserting that `N : Matrix (Fin m) (Fin m) R` is strictly lower-triangular
(`N i j = 0` whenever `i ≤ j`). -/
def IsStrictlyLowerTriangular {R : Type*} [Zero R] {m : ℕ} (N : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ i j : Fin m, i.1 ≤ j.1 → N i j = 0

private theorem strictLowerTri_pow_entry_zero {R : Type*} [Semiring R] {m : ℕ}
    {N : Matrix (Fin m) (Fin m) R} (hN : IsStrictlyLowerTriangular N) :
    ∀ (k : ℕ) (i j : Fin m), i.1 < j.1 + k → (N ^ k) i j = 0
  | 0, i, j, hij => by
      simp only [pow_zero, Matrix.one_apply]
      have hne : i ≠ j := fun h => by subst h; omega
      simp [hne]
  | k + 1, i, j, hij => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlj : l.1 ≤ j.1
      · rw [hN l j hlj, mul_zero]
      · have hil : i.1 < l.1 + k := by omega
        rw [strictLowerTri_pow_entry_zero hN k i l hil, zero_mul]

/-- Every strictly lower-triangular `m × m` matrix `N` over any semiring satisfies `N ^ m = 0`. -/
theorem strictLowerTri_pow_eq_zero {R : Type*} [Semiring R] {m : ℕ}
    {N : Matrix (Fin m) (Fin m) R} (hN : IsStrictlyLowerTriangular N) :
    N ^ m = 0 := by
  ext i j
  exact strictLowerTri_pow_entry_zero hN m i j (by have := i.2; omega)

/-- Exact Neumann-series telescoping product over any commutative ring `R`:
`(1 - N) * ∏_{r=0}^{k-1} (1 + N^(2^r)) = 1 - N^(2^k)`. -/
theorem neumann_factor_prod {R : Type*} [CommRing R] {m : ℕ} (N : Matrix (Fin m) (Fin m) R) :
    ∀ k : ℕ,
      (1 - N) * listMatProd (List.ofFn fun r : Fin k => (1 : Matrix (Fin m) (Fin m) R) + N ^ (2 ^ r.1)) =
        1 - N ^ (2 ^ k)
  | 0 => by simp [listMatProd]
  | k + 1 => by
      have hsplit :
          List.ofFn (fun r : Fin (k + 1) => (1 : Matrix (Fin m) (Fin m) R) + N ^ (2 ^ r.1)) =
          List.ofFn (fun r : Fin k => (1 : Matrix (Fin m) (Fin m) R) + N ^ (2 ^ r.1)) ++
            [1 + N ^ (2 ^ k)] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
          split_ifs with hlt
          · rfl
          · have hEq : idx = k := by simp at h1; omega
            subst hEq; rfl
      rw [hsplit, listMatProd_append, ← Matrix.mul_assoc, neumann_factor_prod N k]
      simp only [listMatProd, sub_mul, mul_add, one_mul, mul_one, ← pow_add]
      have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow]
      abel

/-- Exact right-hand Neumann-series telescoping product over any commutative ring `R`:
`(∏_{r=0}^{k-1} (1 + N^(2^r))) * (1 - N) = 1 - N^(2^k)`. -/
theorem neumann_factor_prod_right {R : Type*} [CommRing R] {m : ℕ} (N : Matrix (Fin m) (Fin m) R) :
    ∀ k : ℕ,
      listMatProd (List.ofFn fun r : Fin k => (1 : Matrix (Fin m) (Fin m) R) + N ^ (2 ^ r.1)) *
        (1 - N) = 1 - N ^ (2 ^ k)
  | 0 => by simp [listMatProd]
  | k + 1 => by
      have hsplit :
          List.ofFn (fun r : Fin (k + 1) => (1 : Matrix (Fin m) (Fin m) R) + N ^ (2 ^ r.1)) =
          List.ofFn (fun r : Fin k => (1 : Matrix (Fin m) (Fin m) R) + N ^ (2 ^ r.1)) ++
            [1 + N ^ (2 ^ k)] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
          split_ifs with hlt
          · rfl
          · have hEq : idx = k := by simp at h1; omega
            subst hEq; rfl
      have hcomm : ((1 : Matrix (Fin m) (Fin m) R) + N ^ (2 ^ k)) * (1 - N) =
          (1 - N) * (1 + N ^ (2 ^ k)) := by
        simp only [add_mul, mul_add, mul_sub, sub_mul, one_mul, mul_one]
        have hNcomm : N ^ (2 ^ k) * N = N * N ^ (2 ^ k) := (Commute.pow_self N (2 ^ k)).eq
        rw [hNcomm]; abel
      rw [hsplit, listMatProd_append]
      simp only [listMatProd, mul_one]
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, neumann_factor_prod_right N k]
      simp only [sub_mul, mul_add, one_mul, mul_one, ← pow_add]
      have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow]
      abel

/-- **Division-Free Parallel Unit-Lower-Triangular Matrix Inversion (`parUnitLowerTriInv`):**
Given a strictly lower-triangular `m × m` matrix `N`, computes `(1 - N)⁻¹ = ∏_{r=0}^{d-1} (1 + N^(2^r))`
(where `d = Nat.clog 2 m`, `K = Nat.clog 2 d`) in `O(log² m)` depth and `poly(m)` size over ANY
commutative ring `R`. -/
def parUnitLowerTriInv (R : Type*) [Ring R] (m : ℕ) : ArithCirc R (m * m) (m * m) :=
  let d := Nat.clog 2 m
  let K := Nat.clog 2 d
  let factors : ArithCirc R (m * m) (2 ^ K * (m * m)) :=
    ArithCirc.parBlocks fun r : Fin (2 ^ K) =>
      if r.1 < d then (parMatPow2 R m r.1).comp (parOneAddMat R m)
      else constMatCirc (m * m) m 1
  factors.comp (parMatProdTree R m K)

private theorem listMatProd_pad_ones {R : Type*} [Ring R] {m : ℕ} (d : ℕ)
    (f : ℕ → Matrix (Fin m) (Fin m) R) :
    ∀ L, d ≤ L →
      listMatProd (List.ofFn fun r : Fin L => if r.1 < d then f r.1 else 1) =
        listMatProd (List.ofFn fun r : Fin d => f r.1) := by
  intro L hL
  induction L with
  | zero =>
      have hd : d = 0 := by omega
      subst hd; rfl
  | succ L ih =>
      have hsplit :
          List.ofFn (fun r : Fin (L + 1) => if r.1 < d then f r.1 else (1 : Matrix (Fin m) (Fin m) R)) =
          List.ofFn (fun r : Fin L => if r.1 < d then f r.1 else 1) ++
            [if L < d then f L else 1] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
          by_cases hlt : idx < L
          · simp [hlt]
          · have hEq : idx = L := by simp at h1; omega
            subst hEq; simp
      by_cases hdL : d ≤ L
      · rw [hsplit, listMatProd_append, ih hdL]
        have hnot : ¬(L < d) := by omega
        simp [hnot, listMatProd]
      · have hdEq : d = L + 1 := by omega
        subst hdEq
        congr 1; apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_ofFn]
          have hlt : idx < L + 1 := by simpa using h1
          simp [hlt]

private theorem eval_parUnitLowerTriInv_eq_prod {R : Type*} [CommRing R] {m : ℕ}
    (N : Matrix (Fin m) (Fin m) R) :
    (parUnitLowerTriInv R m).eval (matToVec N) =
      matToVec (listMatProd (List.ofFn fun r : Fin (Nat.clog 2 m) =>
        (1 : Matrix (Fin m) (Fin m) R) + N ^ (2 ^ r.1))) := by
  let d := Nat.clog 2 m
  let K := Nat.clog 2 d
  have hd_le : d ≤ 2 ^ K := Nat.le_pow_clog (by omega) d
  let Ms : Fin (2 ^ K) → Matrix (Fin m) (Fin m) R :=
    fun r => if r.1 < d then 1 + N ^ (2 ^ r.1) else 1
  have hpack :
      (ArithCirc.parBlocks fun r : Fin (2 ^ K) =>
        if r.1 < d then (parMatPow2 R m r.1).comp (parOneAddMat R m)
        else constMatCirc (m * m) m 1).eval (matToVec N) = packMatVec Ms := by
    ext idx
    have hmm : 0 < m * m := by
      rcases Nat.eq_zero_or_pos (m * m) with h | h
      · rw [h, Nat.mul_zero] at idx; exact absurd idx.2 (by omega)
      · exact h
    let r : Fin (2 ^ K) := ⟨idx.1 / (m * m), (Nat.div_lt_iff_lt_mul hmm).mpr idx.2⟩
    let j : Fin (m * m) := ⟨idx.1 % (m * m), Nat.mod_lt _ hmm⟩
    have hidx : idx = ⟨r.1 * (m * m) + j.1, by have := r.2; have := j.2; nlinarith⟩ :=
      Fin.ext (Nat.div_add_mod' idx.1 (m * m)).symm
    rw [hidx, ArithCirc.eval_parBlocks]
    simp only [packMatVec]
    have hdiv : (r.1 * (m * m) + j.1) / (m * m) = r.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hmm, Nat.div_eq_of_lt j.2, Nat.add_zero]
    have hmod : (r.1 * (m * m) + j.1) % (m * m) = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    have hreq : (⟨(r.1 * (m * m) + j.1) / (m * m), by rw [hdiv]; exact r.2⟩ : Fin (2 ^ K)) = r :=
      Fin.ext hdiv
    have hjeq : (⟨(r.1 * (m * m) + j.1) % (m * m), by rw [hmod]; exact j.2⟩ : Fin (m * m)) = j :=
      Fin.ext hmod
    rw [hreq, hjeq]
    dsimp only [Ms]
    split_ifs
    · rw [ArithCirc.eval_comp, parMatPow2_eval, eval_parOneAddMat]
    · rw [eval_constMatCirc]
  ext idx
  dsimp only [parUnitLowerTriInv]
  rw [ArithCirc.eval_comp, hpack, parMatProdTree_eval]
  rw [listMatProd_pad_ones d (fun k => (1 : Matrix (Fin m) (Fin m) R) + N ^ (2 ^ k)) (2 ^ K) hd_le]

/-- Exact semantic correctness of `parUnitLowerTriInv`: for any strictly lower-triangular `N`
over any `CommRing R`, `(1 - N) * vecToMat ((parUnitLowerTriInv R m).eval (matToVec N)) = 1`. -/
theorem eval_parUnitLowerTriInv {R : Type*} [CommRing R] {m : ℕ}
    {N : Matrix (Fin m) (Fin m) R} (hN : IsStrictlyLowerTriangular N) :
    (1 - N) * vecToMat ((parUnitLowerTriInv R m).eval (matToVec N)) = 1 := by
  let d := Nat.clog 2 m
  have hm_le : m ≤ 2 ^ d := Nat.le_pow_clog (by omega) m
  rw [eval_parUnitLowerTriInv_eq_prod, vecToMat_matToVec, neumann_factor_prod N d]
  have hzero : N ^ (2 ^ d) = 0 := by
    have hsub : 2 ^ d = m + (2 ^ d - m) := by omega
    rw [hsub, pow_add, strictLowerTri_pow_eq_zero hN, zero_mul]
  rw [hzero, sub_zero]

/-- Exact left-inverse identity of `parUnitLowerTriInv`:
`vecToMat ((parUnitLowerTriInv R m).eval (matToVec N)) * (1 - N) = 1`. -/
theorem eval_parUnitLowerTriInv_left {R : Type*} [CommRing R] {m : ℕ}
    {N : Matrix (Fin m) (Fin m) R} (hN : IsStrictlyLowerTriangular N) :
    vecToMat ((parUnitLowerTriInv R m).eval (matToVec N)) * (1 - N) = 1 := by
  let d := Nat.clog 2 m
  have hm_le : m ≤ 2 ^ d := Nat.le_pow_clog (by omega) m
  rw [eval_parUnitLowerTriInv_eq_prod, vecToMat_matToVec, neumann_factor_prod_right N d]
  have hzero : N ^ (2 ^ d) = 0 := by
    have hsub : 2 ^ d = m + (2 ^ d - m) := by omega
    rw [hsub, pow_add, strictLowerTri_pow_eq_zero hN, zero_mul]
  rw [hzero, sub_zero]

/-- `O(log² m)` depth bound of `parUnitLowerTriInv`. -/
theorem depth_parUnitLowerTriInv_le (R : Type*) [Ring R] (m : ℕ) :
    (parUnitLowerTriInv R m).depth ≤
      (Nat.clog 2 m + Nat.clog 2 (Nat.clog 2 m)) * (Nat.clog 2 m + 1) + 1 := by
  let d := Nat.clog 2 m
  let K := Nat.clog 2 d
  dsimp only [parUnitLowerTriInv]
  refine le_trans (ArithCirc.depth_comp_le _ _) ?_
  have h1 : (ArithCirc.parBlocks fun r : Fin (2 ^ K) =>
      if r.1 < d then (parMatPow2 R m r.1).comp (parOneAddMat R m)
      else constMatCirc (m * m) m 1).depth ≤ d * (d + 1) + 1 := by
    refine ArithCirc.depth_parBlocks_le _ fun r => ?_
    split_ifs with hr
    · refine le_trans (ArithCirc.depth_comp_le _ _) ?_
      have hp := parMatPow2_depth_le (R := R) m r.1
      have ha := depth_parOneAddMat_le R m
      have hle : r.1 * (d + 1) ≤ d * (d + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hr)
      dsimp only [d] at hle ⊢
      omega
    · simp
  have h2 := parMatProdTree_depth_le (R := R) m K
  rw [Nat.add_mul]
  dsimp only [d, K] at h1 h2 ⊢
  omega

/-- Polynomial size bound of `parUnitLowerTriInv`. -/
theorem size_parUnitLowerTriInv_le (R : Type*) [Ring R] (m : ℕ) :
    (parUnitLowerTriInv R m).size ≤
      (2 * Nat.clog 2 m + 1) * ((Nat.clog 2 m + 3) * (m ^ 2 * (5 * m + 2))) := by
  let d := Nat.clog 2 m
  let K := Nat.clog 2 d
  dsimp only [parUnitLowerTriInv]
  rw [ArithCirc.size_comp, ArithCirc.size_parBlocks]
  have hpow := pow_clog_two_le d
  have h1 : (∑ r : Fin (2 ^ K),
      (if r.1 < d then (parMatPow2 R m r.1).comp (parOneAddMat R m)
       else constMatCirc (m * m) m 1).size) ≤
      2 ^ K * ((d + 2) * (m ^ 2 * (5 * m + 2))) := by
    calc _ ≤ ∑ _r : Fin (2 ^ K), ((d + 2) * (m ^ 2 * (5 * m + 2))) := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs with hr
          · rw [ArithCirc.size_comp, size_parOneAddMat_eq]
            have hp := parMatPow2_size_le (R := R) m r.1
            have hle : r.1 * (m ^ 2 * (5 * m + 2)) ≤ d * (m ^ 2 * (5 * m + 2)) :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt hr)
            nlinarith
          · rw [size_constMatCirc]
            have h1 : m ^ 2 ≤ m ^ 2 * (5 * m + 2) := by nlinarith
            exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega : 0 < d + 2))
      _ = 2 ^ K * ((d + 2) * (m ^ 2 * (5 * m + 2))) := by simp
  have h2 := parMatProdTree_size_le (R := R) m K
  have h2' : (parMatProdTree R m K).size ≤ 2 ^ K * (m ^ 2 * (5 * m + 2)) :=
    le_trans h2 (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hcomb : 2 ^ K * ((d + 2) * (m ^ 2 * (5 * m + 2))) + 2 ^ K * (m ^ 2 * (5 * m + 2)) =
      2 ^ K * ((d + 3) * (m ^ 2 * (5 * m + 2))) := by ring
  have hmul : 2 ^ K * ((d + 3) * (m ^ 2 * (5 * m + 2))) ≤
      (2 * d + 1) * ((d + 3) * (m ^ 2 * (5 * m + 2))) :=
    Nat.mul_le_mul_right _ hpow
  dsimp only [d, K] at h1 h2' hcomb hmul ⊢
  omega

/-! ### Section 2.2: Well-Endowed Rings, Leverrier–Newton Identities, & Parallel `CharPoly`/`Det`/`Adjugate` -/

/-- **Well-Endowed Ring (Borodin–Cook–Pippenger 1983, Csanky Characteristic-Zero Setting):**
A commutative ring `R` equipped with exact multiplicative inverses `invNat k` for all positive
natural numbers `k > 0`, enabling division-free-in-the-matrix-entries `O(log² m)`-depth
characteristic polynomial, determinant, and adjugate circuits. -/
class WellEndowedRing (R : Type*) [CommRing R] where
  -- Multiplicative inverse of a positive natural number `k` in `R`.
  invNat : ℕ → R
  -- Exact inversion law `(k : R) * invNat k = 1` for every `k > 0`.
  nat_mul_invNat : ∀ k : ℕ, 0 < k → (k : R) * invNat k = 1

/-- Every characteristic-zero field (including `ℚ`) is canonically a `WellEndowedRing`. -/
instance WellEndowedRing.ofCharZeroField (F : Type*) [Field F] [CharZero F] :
    WellEndowedRing F where
  invNat k := (k : F)⁻¹
  nat_mul_invNat k hk := by
    have hne : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_inv_cancel₀ hne

/-- Verification that the rational numbers `ℚ` instantiate `WellEndowedRing`. -/
theorem rat_wellEndowed_invNat (k : ℕ) (hk : 0 < k) :
    (k : ℚ) * WellEndowedRing.invNat k = 1 :=
  WellEndowedRing.nat_mul_invNat k hk

private theorem charpoly_natDegree_le_dim {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : A.charpoly.natDegree ≤ m := by
  by_cases h : Nontrivial R
  · have hd := Matrix.charpoly_natDegree_eq_dim A
    simp only [Fintype.card_fin] at hd
    omega
  · rw [not_nontrivial_iff_subsingleton] at h
    have h0 : A.charpoly = 0 := Subsingleton.elim _ _
    simp [h0]

/-- Exact polynomial matrix identity for `adjugate (charmatrix A)` over any `CommRing R`:
`matPolyEquiv (adjugate (charmatrix A)) = ∑ j ∈ range m, (∑ t ∈ range (m - j), C (c_{j+1+t} • A^t)) * X^j`.
Proved cleanly via Cayley–Hamilton (`aeval_self_charpoly`) and monic left-cancellation in
`Polynomial (Matrix (Fin m) (Fin m) R)`. -/
theorem matPolyEquiv_adjugate_charmatrix {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    matPolyEquiv (adjugate (charmatrix A)) =
      ∑ j ∈ Finset.Icc 1 m,
        (Polynomial.C ((A.charpoly).coeff j • (1 : Matrix (Fin m) (Fin m) R))) *
          ∑ t ∈ Finset.range j, Polynomial.C (A ^ (j - 1 - t)) * Polynomial.X ^ t := by
  have hgeom : ∀ j : ℕ,
      (Polynomial.X - Polynomial.C A) *
        (∑ t ∈ Finset.range j, Polynomial.C (A ^ (j - 1 - t)) * Polynomial.X ^ t) =
      Polynomial.X ^ j - Polynomial.C (A ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hshift :
            (∑ t ∈ Finset.range j, Polynomial.C (A ^ (j + 1 - 1 - t)) * Polynomial.X ^ t) =
            Polynomial.C A *
              (∑ t ∈ Finset.range j, Polynomial.C (A ^ (j - 1 - t)) * Polynomial.X ^ t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht
          have hexp : j + 1 - 1 - t = (j - 1 - t) + 1 := by omega
          rw [hexp, pow_succ', map_mul, mul_assoc]
        have hcomm : (Polynomial.X - Polynomial.C A) * Polynomial.C A =
            Polynomial.C A * (Polynomial.X - Polynomial.C A) := by
          rw [sub_mul, mul_sub, Polynomial.X_mul_C]
        rw [hshift, ← mul_assoc, hcomm, mul_assoc, ih]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, map_one, one_mul, mul_sub, sub_mul,
          ← map_mul, ← pow_succ', Polynomial.C_mul_X_pow_eq_monomial]
        abel
  -- Step 2: `(X - C A) * Q = matPolyEquiv (A.charpoly • 1)`.
  let Q : Polynomial (Matrix (Fin m) (Fin m) R) :=
    ∑ j ∈ Finset.Icc 1 m,
      Polynomial.C ((A.charpoly).coeff j • (1 : Matrix (Fin m) (Fin m) R)) *
        ∑ t ∈ Finset.range j, Polynomial.C (A ^ (j - 1 - t)) * Polynomial.X ^ t
  have hQ_eq : (Polynomial.X - Polynomial.C A) * Q =
      matPolyEquiv (A.charpoly • (1 : Matrix (Fin m) (Fin m) R[X])) := by
    have hmulQ : (Polynomial.X - Polynomial.C A) * Q =
        ∑ j ∈ Finset.Icc 1 m,
          Polynomial.C ((A.charpoly).coeff j • (1 : Matrix (Fin m) (Fin m) R)) *
            (Polynomial.X ^ j - Polynomial.C (A ^ j)) := by
      dsimp only [Q]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcomm : (Polynomial.X - Polynomial.C A) *
          Polynomial.C ((A.charpoly).coeff j • (1 : Matrix (Fin m) (Fin m) R)) =
          Polynomial.C ((A.charpoly).coeff j • (1 : Matrix (Fin m) (Fin m) R)) *
            (Polynomial.X - Polynomial.C A) := by
        rw [sub_mul, mul_sub, Polynomial.X_mul_C, ← map_mul, ← map_mul, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
      rw [← mul_assoc, hcomm, mul_assoc, hgeom j]
    rw [hmulQ]
    have hdeg : A.charpoly.natDegree ≤ m := charpoly_natDegree_le_dim A
    have hCH : ∑ j ∈ Finset.range (m + 1), (A.charpoly).coeff j • A ^ j = 0 := by
      have h := Matrix.aeval_self_charpoly A
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)] at h
      simpa [Algebra.smul_def] using h
    have hsum_poly :
        matPolyEquiv (A.charpoly • (1 : Matrix (Fin m) (Fin m) R[X])) =
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((A.charpoly).coeff j • (1 : Matrix (Fin m) (Fin m) R)) *
            Polynomial.X ^ j := by
      ext k i l
      simp only [matPolyEquiv_coeff_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Matrix.sum_apply]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
      · intro j _ hjk
        simp [hjk.symm]
      · intro hk
        simp only [Finset.mem_range, not_lt] at hk
        have hc0 : A.charpoly.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
        split_ifs <;> simp [hc0]
    rw [hsum_poly]
    have hsplit_range : ∀ f : ℕ → Polynomial (Matrix (Fin m) (Fin m) R),
        ∑ j ∈ Finset.range (m + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 m, f j := by
      intro f
      rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have hCH_poly :
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((A.charpoly).coeff j • (1 : Matrix (Fin m) (Fin m) R)) *
            Polynomial.C (A ^ j) = 0 := by
      have heq : ∀ j, Polynomial.C ((A.charpoly).coeff j • (1 : Matrix (Fin m) (Fin m) R)) *
          Polynomial.C (A ^ j) = Polynomial.C ((A.charpoly).coeff j • A ^ j) := by
        intro j; rw [← map_mul, smul_mul_assoc, one_mul]
      simp_rw [heq, ← map_sum, hCH, map_zero]
    rw [hsplit_range] at hCH_poly ⊢
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h0 : Polynomial.C ((A.charpoly).coeff 0 • (1 : Matrix (Fin m) (Fin m) R)) *
        Polynomial.C (A ^ 0) =
        Polynomial.C ((A.charpoly).coeff 0 • (1 : Matrix (Fin m) (Fin m) R)) * Polynomial.X ^ 0 := by
      simp
    rw [h0] at hCH_poly
    calc ∑ x ∈ Finset.Icc 1 m,
            Polynomial.C (A.charpoly.coeff x • (1 : Matrix (Fin m) (Fin m) R)) * Polynomial.X ^ x -
          ∑ x ∈ Finset.Icc 1 m,
            Polynomial.C (A.charpoly.coeff x • (1 : Matrix (Fin m) (Fin m) R)) * Polynomial.C (A ^ x)
        = (Polynomial.C (A.charpoly.coeff 0 • (1 : Matrix (Fin m) (Fin m) R)) * Polynomial.X ^ 0 +
            ∑ x ∈ Finset.Icc 1 m,
              Polynomial.C (A.charpoly.coeff x • (1 : Matrix (Fin m) (Fin m) R)) * Polynomial.X ^ x) -
          (Polynomial.C (A.charpoly.coeff 0 • (1 : Matrix (Fin m) (Fin m) R)) * Polynomial.X ^ 0 +
            ∑ x ∈ Finset.Icc 1 m,
              Polynomial.C (A.charpoly.coeff x • (1 : Matrix (Fin m) (Fin m) R)) * Polynomial.C (A ^ x)) := by
            abel
      _ = Polynomial.C (A.charpoly.coeff 0 • (1 : Matrix (Fin m) (Fin m) R)) * Polynomial.X ^ 0 +
            ∑ x ∈ Finset.Icc 1 m,
              Polynomial.C (A.charpoly.coeff x • (1 : Matrix (Fin m) (Fin m) R)) * Polynomial.X ^ x := by
            rw [hCH_poly, sub_zero]
  -- Step 3: Compare with `(X - C A) * matPolyEquiv (adjugate (charmatrix A)) = matPolyEquiv (charpoly • 1)`
  -- and cancel the monic linear polynomial `X - C A`.
  have hAdj_eq : (Polynomial.X - Polynomial.C A) * matPolyEquiv (adjugate (charmatrix A)) =
      matPolyEquiv (A.charpoly • (1 : Matrix (Fin m) (Fin m) R[X])) := by
    rw [← matPolyEquiv_charmatrix, ← map_mul, Matrix.mul_adjugate, Matrix.charpoly]
  have hmonic : (Polynomial.X - Polynomial.C A).Monic := Polynomial.monic_X_sub_C A
  have hzero : (Polynomial.X - Polynomial.C A) * (matPolyEquiv (adjugate (charmatrix A)) - Q) = 0 := by
    rw [mul_sub, hAdj_eq, hQ_eq, sub_self]
  have hunit : IsUnit (Polynomial.X - Polynomial.C A).leadingCoeff := by
    rw [hmonic.leadingCoeff]; exact isUnit_one
  have hdiff : matPolyEquiv (adjugate (charmatrix A)) - Q = 0 :=
    (Polynomial.isUnit_leadingCoeff_mul_right_eq_zero_iff hunit).mp hzero
  exact sub_eq_zero.mp hdiff

/-- **Exact Adjugate Formula via Characteristic Polynomial (`adjugate_eq_charpoly_sum`):**
For any `m × m` matrix `A` (`m ≥ 1`) over any `CommRing R`,
`A.adjugate = (-1 : R) ^ (m - 1) • ∑ j ∈ Finset.Icc 1 m, (A.charpoly).coeff j • A ^ (j - 1)`. -/
theorem adjugate_eq_charpoly_sum {R : Type*} [CommRing R] {m : ℕ} (_hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin m) R) :
    A.adjugate =
      (-1 : R) ^ (m - 1) • ∑ j ∈ Finset.Icc 1 m, (A.charpoly).coeff j • A ^ (j - 1) := by
  have h0 := congrArg (fun p => p.coeff 0) (matPolyEquiv_adjugate_charmatrix A)
  have hlhs : (matPolyEquiv (adjugate (charmatrix A))).coeff 0 = (-A).adjugate := by
    have hmap : (adjugate (charmatrix A)).map (Polynomial.evalRingHom (0 : R)) =
        ((charmatrix A).map (Polynomial.evalRingHom (0 : R))).adjugate := by
      simpa [RingHom.mapMatrix_apply] using
        (RingHom.map_adjugate (Polynomial.evalRingHom (0 : R)) (charmatrix A))
    have hcm : (charmatrix A).map (Polynomial.evalRingHom (0 : R)) = -A := by
      ext i j; simp [charmatrix, Matrix.diagonal_apply, Matrix.sub_apply]
      split_ifs <;> simp
    rw [hcm] at hmap
    ext i j
    rw [matPolyEquiv_coeff_apply]
    have hij := congrFun (congrFun hmap i) j
    simpa [Matrix.map_apply, Polynomial.coeff_zero_eq_eval_zero] using hij
  have hrhs : (∑ j ∈ Finset.Icc 1 m,
      Polynomial.C ((A.charpoly).coeff j • (1 : Matrix (Fin m) (Fin m) R)) *
        ∑ t ∈ Finset.range j, Polynomial.C (A ^ (j - 1 - t)) * Polynomial.X ^ t).coeff 0 =
      ∑ j ∈ Finset.Icc 1 m, (A.charpoly).coeff j • A ^ (j - 1) := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t _ ht0; simp [ht0.symm]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hlhs, hrhs] at h0
  have hneg : (-A).adjugate = (-1 : R) ^ (m - 1) • A.adjugate := by
    have h := Matrix.adjugate_smul (-1 : R) A
    simpa using h
  rw [hneg] at h0
  have hmul := congrArg (fun M => (-1 : R) ^ (m - 1) • M) h0
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hmul
  exact hmul

/-- **Jacobi's Derivative Formula for `charpoly` (`derivative_charpoly_eq_trace_adjugate`):**
Over any `CommRing R`, the formal polynomial derivative of `A.charpoly` equals the trace of
`adjugate (charmatrix A)`. -/
theorem derivative_charpoly_eq_trace_adjugate {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    Polynomial.derivative A.charpoly = (adjugate (charmatrix A)).trace := by
  unfold Matrix.charpoly
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      Polynomial.derivative (Equiv.Perm.sign σ • ∏ i : Fin m, charmatrix A (σ i) i) =
        ∑ k : Fin m, Equiv.Perm.sign σ •
          (if σ k = k then ∏ i ∈ Finset.univ.erase k, charmatrix A (σ i) i else 0) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.derivative_mul, Polynomial.derivative_intCast,
      zero_mul, zero_add]
    rw [Polynomial.derivative_prod_finset]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    have hder : Polynomial.derivative (charmatrix A (σ k) k) = if σ k = k then 1 else 0 := by
      simp only [charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hder]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  rw [Finset.sum_comm]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k))]
  have hrow : (Matrix.updateRow (charmatrix A) k (Pi.single k 1)) (σ (σ.symm k)) (σ.symm k) =
      if σ k = k then 1 else 0 := by
    rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_apply]
    by_cases hsk : σ k = k
    · have hsymm : σ.symm k = k := (Equiv.symm_apply_eq σ).mpr hsk.symm
      simp [hsk, hsymm]
    · have hsymm : σ.symm k ≠ k := fun h => hsk ((Equiv.symm_apply_eq σ).mp h).symm
      simp [hsk, hsymm]
  rw [hrow]
  split_ifs with hsk
  · rw [one_mul]
    have hsymm : σ.symm k = k := (Equiv.symm_apply_eq σ).mpr hsk.symm
    rw [hsymm]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    have hsik : σ i ≠ k := fun h => hik (σ.injective (h.trans hsk.symm))
    simp [Matrix.updateRow_ne hsik]
  · simp

/-- **Leverrier–Newton Identities (`leverrier_newton_identity`):**
For any `m × m` matrix `A` over any `CommRing R` and any `1 ≤ r ≤ m`,
`-(r : R) * (A.charpoly).coeff (m - r) = ∑ k ∈ Finset.Icc 1 r, (A ^ k).trace * (A.charpoly).coeff (m - r + k)`. -/
theorem leverrier_newton_identity {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    -(r : R) * (A.charpoly).coeff (m - r) =
      ∑ k ∈ Finset.Icc 1 r, (A ^ k).trace * (A.charpoly).coeff (m - r + k) := by
  have htr_coeff : ∀ t : ℕ,
      ((adjugate (charmatrix A)).trace).coeff t =
        ∑ j ∈ Finset.Icc (t + 1) m, (A.charpoly).coeff j * (A ^ (j - 1 - t)).trace := by
    intro t
    have hmat := congrArg (fun p => p.coeff t) (matPolyEquiv_adjugate_charmatrix A)
    have hlhs : ((matPolyEquiv (adjugate (charmatrix A))).coeff t).trace =
        ((adjugate (charmatrix A)).trace).coeff t := by
      simp only [Matrix.trace, Matrix.diag, Polynomial.finsetSum_coeff, matPolyEquiv_coeff_apply]
    rw [← hlhs, hmat]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [Matrix.trace_sum]
    rw [← Finset.sum_filter_of_ne (p := fun j => t < j) (by
      intro j _ hne; by_contra hlt
      have h0 : (∑ x ∈ Finset.range j, A ^ (j - 1 - x) * (Polynomial.X ^ x).coeff t) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Finset.mem_range] at hs
        have hne' : t ≠ s := by omega
        simp [Polynomial.coeff_X_pow, hne']
      rw [h0, mul_zero, Matrix.trace_zero] at hne
      exact hne rfl)]
    have hfilt : (Finset.Icc 1 m).filter (fun j => t < j) = Finset.Icc (t + 1) m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hcoeff : (∑ x ∈ Finset.range j, A ^ (j - 1 - x) * (Polynomial.X ^ x).coeff t) =
        A ^ (j - 1 - t) := by
      rw [Finset.sum_eq_single t]
      · simp [Polynomial.coeff_X_pow]
      · intro s _ hst; simp [Polynomial.coeff_X_pow, hst.symm]
      · intro ht; exact absurd (Finset.mem_range.mpr (by omega)) ht
    rw [hcoeff, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  -- Case split `r < m` vs `r = m` (for `r = m`, use `trace (aeval A charpoly) = 0` directly!).
  by_cases hlt : r < m
  · have h1 := congrArg (fun p => p.coeff (m - r - 1)) (derivative_charpoly_eq_trace_adjugate A)
    rw [Polynomial.coeff_derivative, htr_coeff (m - r - 1)] at h1
    have hidx : m - r - 1 + 1 = m - r := by omega
    rw [hidx] at h1
    have hcast : ((m - r - 1 : ℕ) : R) + 1 = (m : R) - (r : R) := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, hidx, Nat.cast_sub hrm]
    rw [hcast] at h1
    have hsplit : ∑ j ∈ Finset.Icc (m - r) m, (A.charpoly).coeff j * (A ^ (j - (m - r))).trace =
        (A.charpoly).coeff (m - r) * (m : R) +
          ∑ k ∈ Finset.Icc 1 r, (A ^ k).trace * (A.charpoly).coeff (m - r + k) := by
      have hmem : m - r ∈ Finset.Icc (m - r) m := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      · simp [Matrix.trace_one]
      · refine Finset.sum_bij (fun j _ => j - (m - r)) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_Icc] at hj ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_erase, Finset.mem_Icc] at ha hb; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          refine ⟨m - r + k, ?_, by omega⟩
          simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_Icc] at hj
          have hadd : m - r + (j - (m - r)) = j := by omega
          rw [hadd, mul_comm]
    have h1' : ∑ j ∈ Finset.Icc (m - r) m, (A.charpoly).coeff j * (A ^ (j - 1 - (m - r - 1))).trace =
        ∑ j ∈ Finset.Icc (m - r) m, (A.charpoly).coeff j * (A ^ (j - (m - r))).trace := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      congr 3; omega
    rw [h1', hsplit] at h1
    calc -(r : R) * (A.charpoly).coeff (m - r)
        = (A.charpoly).coeff (m - r) * ((m : R) - (r : R)) - (A.charpoly).coeff (m - r) * (m : R) := by
          ring
      _ = ∑ k ∈ Finset.Icc 1 r, (A ^ k).trace * (A.charpoly).coeff (m - r + k) := by
          rw [h1]; ring
  · have hrEq : r = m := by omega
    subst r
    rw [Nat.sub_self]
    have hdeg : A.charpoly.natDegree ≤ m := charpoly_natDegree_le_dim A
    have hCH : (∑ j ∈ Finset.range (m + 1), (A.charpoly).coeff j • A ^ j).trace = 0 := by
      have h := Matrix.aeval_self_charpoly A
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)] at h
      have h' : ∑ j ∈ Finset.range (m + 1), (A.charpoly).coeff j • A ^ j = 0 := by
        simpa [Algebra.smul_def] using h
      rw [h', Matrix.trace_zero]
    rw [Matrix.trace_sum, Finset.sum_range_succ'] at hCH
    simp only [Matrix.trace_smul, smul_eq_mul, pow_zero, Matrix.trace_one, Fintype.card_fin] at hCH
    have hreindex : ∑ x ∈ Finset.range m, A.charpoly.coeff (x + 1) * (A ^ (x + 1)).trace =
        ∑ k ∈ Finset.Icc 1 m, (A ^ k).trace * A.charpoly.coeff (0 + k) := by
      refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x _; simp [mul_comm]
    rw [hreindex] at hCH
    calc -(m : R) * A.charpoly.coeff 0
        = -(A.charpoly.coeff 0 * (m : R)) + 0 := by ring
      _ = -(A.charpoly.coeff 0 * (m : R)) +
            (∑ k ∈ Finset.Icc 1 m, (A ^ k).trace * A.charpoly.coeff (0 + k) +
              A.charpoly.coeff 0 * (m : R)) := by rw [← hCH]
      _ = ∑ k ∈ Finset.Icc 1 m, (A ^ k).trace * A.charpoly.coeff (0 + k) := by ring

/-- The strictly lower-triangular `(m + 1) × (m + 1)` Leverrier–Newton system matrix `N_A` over
any `WellEndowedRing R`: for `0 ≤ j < r ≤ m`, `(N_A) r j = - invNat r * tr(A^(r - j))`, and `0`
otherwise. -/
def leverrierLowerMat {R : Type*} [CommRing R] [WellEndowedRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun r j =>
    if j.1 < r.1 then -(WellEndowedRing.invNat r.1) * (A ^ (r.1 - j.1)).trace else 0

/-- `leverrierLowerMat A` is strictly lower-triangular. -/
theorem leverrierLowerMat_isStrictlyLowerTriangular {R : Type*} [CommRing R] [WellEndowedRing R]
    {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    IsStrictlyLowerTriangular (leverrierLowerMat A) := by
  intro r j hle
  simp [leverrierLowerMat, show ¬(j.1 < r.1) by omega]

/-- Reversed characteristic polynomial coefficient vector `u_r = c_{m - r}` (`0 ≤ r ≤ m`). -/
noncomputable def charpolyRevVec {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    Fin (m + 1) → R :=
  fun r => (A.charpoly).coeff (m - r.1)

/-- **Leverrier–Csanky Unit-Lower-Triangular System Identity:**
`(1 - leverrierLowerMat A) *ᵥ charpolyRevVec A = Pi.single 0 1` over any `WellEndowedRing R`! -/
theorem leverrier_system_eq_e0 {R : Type*} [CommRing R] [WellEndowedRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    (1 - leverrierLowerMat A) *ᵥ charpolyRevVec A = Pi.single (0 : Fin (m + 1)) 1 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Pi.single_apply]
  by_cases hr0 : r.1 = 0
  · have hrEq : r = 0 := Fin.ext hr0
    subst hrEq
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, leverrierLowerMat, Fin.val_zero, lt_self_iff_false, sub_zero, one_mul,
        charpolyRevVec, Nat.sub_zero]
      have hmon : A.charpoly.Monic := Matrix.charpoly_monic A
      by_cases htriv : Nontrivial R
      · have hdeg' : A.charpoly.natDegree = m := by simp [Matrix.charpoly_natDegree_eq_dim A]
        exact (congrArg A.charpoly.coeff hdeg'.symm).trans hmon.leadingCoeff
      · rw [not_nontrivial_iff_subsingleton] at htriv; exact Subsingleton.elim _ _
    · intro j _ hj0
      simp [hj0.symm, leverrierLowerMat]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · have hrNe : r ≠ 0 := fun h => hr0 (congrArg Fin.val h)
    simp only [hrNe, ↓reduceIte]
    have hr1 : 1 ≤ r.1 := by omega
    have hrm : r.1 ≤ m := Nat.le_of_lt_succ r.2
    have hnewton := leverrier_newton_identity A hr1 hrm
    have hmul_inv := congrArg (fun x => WellEndowedRing.invNat r.1 * x) hnewton
    have hcancel : WellEndowedRing.invNat r.1 * (-(r.1 : R) * A.charpoly.coeff (m - r.1)) =
        -A.charpoly.coeff (m - r.1) := by
      calc WellEndowedRing.invNat r.1 * (-(r.1 : R) * A.charpoly.coeff (m - r.1))
          = -(((r.1 : R) * WellEndowedRing.invNat r.1) * A.charpoly.coeff (m - r.1)) := by ring
        _ = -(1 * A.charpoly.coeff (m - r.1)) := by
            rw [WellEndowedRing.nat_mul_invNat r.1 (by omega)]
        _ = -A.charpoly.coeff (m - r.1) := by ring
    rw [hcancel, Finset.mul_sum] at hmul_inv
    -- Split `j = r` out of `Finset.univ` and match the `j < r` sum with `Finset.Icc 1 r.1`
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp only [↓reduceIte, leverrierLowerMat, lt_self_iff_false, sub_zero, one_mul, charpolyRevVec]
    have herase : ∑ j ∈ Finset.univ.erase r,
        ((if r = j then (1 : R) else 0) -
          if j.1 < r.1 then -WellEndowedRing.invNat r.1 * (A ^ (r.1 - j.1)).trace else 0) *
          A.charpoly.coeff (m - j.1) =
        ∑ k ∈ Finset.Icc 1 r.1,
          WellEndowedRing.invNat r.1 * ((A ^ k).trace * A.charpoly.coeff (m - r.1 + k)) := by
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin (m + 1) => j.1 < r.1) (by
        intro j hj hne
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        by_contra hlt
        simp [hj.symm, hlt] at hne)]
      refine Finset.sum_bij (fun j _ => r.1 - j.1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Icc] at hj ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨r.1 - k, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
        have hne : r ≠ j := hj.1.symm
        have hidx : m - j.1 = m - r.1 + (r.1 - j.1) := by omega
        simp only [hne, ↓reduceIte, hj.2, zero_sub, neg_mul, neg_neg, hidx]
        ring
    rw [herase, ← hmul_inv, add_neg_cancel]

/-- **Exact Csanky–Leverrier Solution Formula (`charpolyRevVec_eq_unitLowerTriInv_col0`):**
The reversed characteristic polynomial vector `c_{m - r}` equals column `0` of
`vecToMat ((parUnitLowerTriInv R (m + 1)).eval (matToVec (leverrierLowerMat A)))`! -/
theorem charpolyRevVec_eq_unitLowerTriInv_col0 {R : Type*} [CommRing R] [WellEndowedRing R]
    {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (r : Fin (m + 1)) :
    (A.charpoly).coeff (m - r.1) =
      vecToMat ((parUnitLowerTriInv R (m + 1)).eval (matToVec (leverrierLowerMat A))) r 0 := by
  let L := 1 - leverrierLowerMat A
  let U := vecToMat ((parUnitLowerTriInv R (m + 1)).eval (matToVec (leverrierLowerMat A)))
  have hUL : U * L = 1 :=
    eval_parUnitLowerTriInv_left (leverrierLowerMat_isStrictlyLowerTriangular A)
  have hvec : charpolyRevVec A = U *ᵥ Pi.single (0 : Fin (m + 1)) 1 := by
    calc charpolyRevVec A = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ charpolyRevVec A := by simp
      _ = (U * L) *ᵥ charpolyRevVec A := by rw [hUL]
      _ = U *ᵥ (L *ᵥ charpolyRevVec A) := by rw [Matrix.mulVec_mulVec]
      _ = U *ᵥ Pi.single (0 : Fin (m + 1)) 1 := by rw [leverrier_system_eq_e0 A]
  have hr := congrFun hvec r
  simpa [charpolyRevVec, Matrix.mulVec_single] using hr

/-- Parallel trace arithmetic circuit over `R` (`depth ≤ Nat.clog 2 m`, `size ≤ 4 * m + 2`). -/
def parTraceCirc (R : Type*) [Ring R] (m : ℕ) : ArithCirc R (m * m) 1 :=
  let diag : ArithCirc R (m * m) m :=
    ArithCirc.wire fun i : Fin m => ⟨i.1 * m + i.1, by have := i.2; nlinarith⟩
  diag.comp (arithSumCirc R m)

/-- Exact evaluation of `parTraceCirc`. -/
theorem eval_parTraceCirc {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    (parTraceCirc R m).eval (matToVec A) 0 = A.trace := by
  dsimp only [parTraceCirc]
  rw [ArithCirc.eval_comp, arithSumCirc_eval]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  simp only [ArithCirc.eval_wire, matToVec]
  congr 1
  · exact Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i.2, Nat.add_zero])
  · exact Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2])

/-- Depth bound of `parTraceCirc`: `depth ≤ Nat.clog 2 m`. -/
theorem depth_parTraceCirc_le (R : Type*) [Ring R] (m : ℕ) :
    (parTraceCirc R m).depth ≤ Nat.clog 2 m := by
  dsimp only [parTraceCirc]
  exact le_trans (ArithCirc.depth_comp_le _ _) (by simp [arithSumCirc_depth_le])

/-- Size bound of `parTraceCirc`: `size ≤ 4 * m + 2`. -/
theorem size_parTraceCirc_le (R : Type*) [Ring R] (m : ℕ) :
    (parTraceCirc R m).size ≤ 4 * m + 2 := by
  dsimp only [parTraceCirc]
  simp only [ArithCirc.size_comp, ArithCirc.size_wire, Nat.zero_add]
  exact arithSumCirc_size_le m

/-- Scales a single-output arithmetic circuit by a constant `c : R` (`depth + 1`, `size + 2`). -/
def scaleCirc1 {R : Type*} [Ring R] {n : ℕ} (c : R) (C : ArithCirc R n 1) : ArithCirc R n 1 :=
  ((ArithCirc.const1 n c).par C).comp (ArithCirc.mul2 R)

/-- Exact evaluation of `scaleCirc1`. -/
@[simp] theorem eval_scaleCirc1 {R : Type*} [Ring R] {n : ℕ} (c : R) (C : ArithCirc R n 1)
    (x : Fin n → R) : (scaleCirc1 c C).eval x 0 = c * C.eval x 0 := by
  dsimp only [scaleCirc1]
  rw [ArithCirc.eval_comp, ArithCirc.eval_mul2,
    ArithCirc.eval_par_left _ _ _ 0 (by decide), ArithCirc.eval_par_right _ _ _ 1 (by decide),
    ArithCirc.eval_const1]
  rfl

/-- Depth bound of `scaleCirc1`: `depth ≤ C.depth + 1`. -/
theorem depth_scaleCirc1_le {R : Type*} [Ring R] {n : ℕ} (c : R) (C : ArithCirc R n 1) :
    (scaleCirc1 c C).depth ≤ C.depth + 1 := by
  dsimp only [scaleCirc1]
  refine le_trans (ArithCirc.depth_comp_le _ _) ?_
  rw [ArithCirc.depth_mul2]
  exact Nat.add_le_add_right (le_trans (ArithCirc.depth_par_le _ _) (max_le (by simp) (le_refl _))) 1

/-- Size of `scaleCirc1`: `size = C.size + 2`. -/
@[simp] theorem size_scaleCirc1 {R : Type*} [Ring R] {n : ℕ} (c : R) (C : ArithCirc R n 1) :
    (scaleCirc1 c C).size = C.size + 2 := by
  dsimp only [scaleCirc1]
  have hmul : (ArithCirc.mul2 R).size = 1 := rfl
  simp only [ArithCirc.size_comp, ArithCirc.size_par, ArithCirc.size_const1, hmul]
  omega

/-- **Parallel Characteristic Polynomial Circuit (`parCharPolyCirc`):**
Over any `WellEndowedRing R`, compiles `A ↦ (c_0, c_1, ..., c_m)` (all `m + 1` coefficients of
`A.charpoly`) into an `O(log² m)`-depth, `poly(m)`-size fan-in-2 arithmetic DAG circuit! -/
def parCharPolyCirc (R : Type*) [CommRing R] [WellEndowedRing R] (m : ℕ) :
    ArithCirc R (m * m) (m + 1) :=
  -- Step 1: Compute all traces `s_k = tr(A ^ k)` for `1 ≤ k ≤ m` in parallel
  let traces : ArithCirc R (m * m) m :=
    ArithCirc.parVec fun k : Fin m => (parMatPow R m (k.1 + 1)).comp (parTraceCirc R m)
  -- Step 2: Build the `(m + 1) × (m + 1)` matrix `leverrierLowerMat A` from `traces`
  let buildN : ArithCirc R m ((m + 1) * (m + 1)) :=
    ArithCirc.parVec fun idx : Fin ((m + 1) * (m + 1)) =>
      let r := idx.1 / (m + 1)
      let j := idx.1 % (m + 1)
      if h : j < r then
        scaleCirc1 (-(WellEndowedRing.invNat r))
          (ArithCirc.wire fun _ => ⟨r - j - 1, by
            have hr : r < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.2
            omega⟩)
      else
        ArithCirc.const1 m 0
  -- Step 3: Invert `1 - N` via `parUnitLowerTriInv` and read column `0` in reversed order `r = m - i`
  let invN := parUnitLowerTriInv R (m + 1)
  let readCoeffs : ArithCirc R ((m + 1) * (m + 1)) (m + 1) :=
    ArithCirc.wire fun i : Fin (m + 1) =>
      ⟨(m - i.1) * (m + 1), by
        have hle : m - i.1 < m + 1 := by omega
        nlinarith⟩
  ((traces.comp buildN).comp invN).comp readCoeffs

/-- **Flagship Theorem 2a (`eval_parCharPolyCirc`):**
Over any `WellEndowedRing R`, `parCharPolyCirc R m` computes every coefficient `(A.charpoly).coeff i`
exactly. -/
theorem eval_parCharPolyCirc {R : Type*} [CommRing R] [WellEndowedRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (i : Fin (m + 1)) :
    (parCharPolyCirc R m).eval (matToVec A) i = (A.charpoly).coeff i.1 := by
  dsimp only [parCharPolyCirc]
  rw [ArithCirc.eval_comp, ArithCirc.eval_wire, ArithCirc.eval_comp]
  have hN : ((ArithCirc.parVec fun k : Fin m =>
      (parMatPow R m (k.1 + 1)).comp (parTraceCirc R m)).comp
      (ArithCirc.parVec fun idx : Fin ((m + 1) * (m + 1)) =>
        let r := idx.1 / (m + 1)
        let j := idx.1 % (m + 1)
        if h : j < r then
          scaleCirc1 (-(WellEndowedRing.invNat r))
            (ArithCirc.wire fun _ => ⟨r - j - 1, by
              have hr : r < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.2
              omega⟩)
        else ArithCirc.const1 m 0)).eval (matToVec A) = matToVec (leverrierLowerMat A) := by
    ext idx
    rw [ArithCirc.eval_comp, ArithCirc.eval_parVec]
    simp only [matToVec, leverrierLowerMat]
    split_ifs with hlt
    · rw [eval_scaleCirc1, ArithCirc.eval_wire, ArithCirc.eval_parVec, ArithCirc.eval_comp,
        eval_parMatPow, eval_parTraceCirc]
      have hsub : idx.1 / (m + 1) - idx.1 % (m + 1) - 1 + 1 =
          idx.1 / (m + 1) - idx.1 % (m + 1) := by omega
      rw [hsub]
    · simp
  rw [hN]
  have hcol := charpolyRevVec_eq_unitLowerTriInv_col0 A ⟨m - i.1, by omega⟩
  have hsub : m - (m - i.1) = i.1 := by have := i.2; omega
  rw [hsub] at hcol
  rw [hcol]
  simp only [vecToMat, Fin.val_zero, Nat.add_zero]

/-- **Parallel Determinant Circuit (`parDetCirc`):**
Over any `WellEndowedRing R`, computes `A.det = (-1)^m * (A.charpoly).coeff 0` in `O(log² m)`
depth and `poly(m)` size. -/
def parDetCirc (R : Type*) [CommRing R] [WellEndowedRing R] (m : ℕ) : ArithCirc R (m * m) 1 :=
  scaleCirc1 ((-1 : R) ^ m) ((parCharPolyCirc R m).comp (ArithCirc.wire fun _ => (0 : Fin (m + 1))))

/-- **Flagship Theorem 2b (`eval_parDetCirc`):**
`parDetCirc R m` computes `A.det` exactly over any `WellEndowedRing R`. -/
theorem eval_parDetCirc {R : Type*} [CommRing R] [WellEndowedRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    (parDetCirc R m).eval (matToVec A) 0 = A.det := by
  dsimp only [parDetCirc]
  rw [eval_scaleCirc1, ArithCirc.eval_comp, ArithCirc.eval_wire, eval_parCharPolyCirc]
  have hdet := Matrix.det_eq_sign_charpoly_coeff A
  simpa using hdet.symm

/-- **Parallel Adjugate Circuit (`parAdjugateCirc`):**
Over any `WellEndowedRing R` (`m ≥ 1`), computes `A.adjugate` in `O(log² m)` depth and `poly(m)`
size using `adjugate_eq_charpoly_sum` + `parCharPolyCirc` + `parMatPow`. -/
def parAdjugateCirc (R : Type*) [CommRing R] [WellEndowedRing R] (m : ℕ) :
    ArithCirc R (m * m) (m * m) :=
  -- Outputs `(c_0..c_m, A^0, A^1, ..., A^(m-1))` in parallel, then forms each `(i, l)` entry via
  -- `arithSumCirc` scaled by `(-1)^(m - 1)`.
  let coeffs := parCharPolyCirc R m
  let pows : ArithCirc R (m * m) (m * (m * m)) :=
    ArithCirc.parBlocks fun k : Fin m => parMatPow R m k.1
  let both := coeffs.par pows
  let combine : ArithCirc R ((m + 1) + m * (m * m)) (m * m) :=
    ArithCirc.parVec fun idx : Fin (m * m) =>
      let terms : ArithCirc R ((m + 1) + m * (m * m)) m :=
        ArithCirc.parVec fun k : Fin m =>
          (ArithCirc.wire fun t : Fin 2 =>
            if t.1 = 0 then ⟨k.1 + 1, by have := k.2; omega⟩
            else ⟨(m + 1) + (k.1 * (m * m) + idx.1), by
              have := k.2; have := idx.2; nlinarith⟩).comp (ArithCirc.mul2 R)
      scaleCirc1 ((-1 : R) ^ (m - 1)) (terms.comp (arithSumCirc R m))
  both.comp combine

/-- **Flagship Theorem 2c (`eval_parAdjugateCirc`):**
For `m ≥ 1`, `parAdjugateCirc R m` computes `A.adjugate` exactly over any `WellEndowedRing R`. -/
theorem eval_parAdjugateCirc {R : Type*} [CommRing R] [WellEndowedRing R] {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin m) R) :
    (parAdjugateCirc R m).eval (matToVec A) = matToVec A.adjugate := by
  ext idx
  dsimp only [parAdjugateCirc]
  rw [ArithCirc.eval_comp, ArithCirc.eval_parVec, eval_scaleCirc1, ArithCirc.eval_comp,
    arithSumCirc_eval]
  have hterm : ∀ k : Fin m,
      (ArithCirc.parVec fun j : Fin m =>
        (ArithCirc.wire (R := R) (n := (m + 1) + m * (m * m)) (m := 2) fun t =>
          if t.1 = 0 then ⟨j.1 + 1, by have := j.2; omega⟩
          else ⟨(m + 1) + (j.1 * (m * m) + idx.1), by have := j.2; have := idx.2; nlinarith⟩).comp
          (ArithCirc.mul2 R)).eval
        (((parCharPolyCirc R m).par
          (ArithCirc.parBlocks fun j : Fin m => parMatPow R m j.1)).eval (matToVec A)) k =
      (A.charpoly).coeff (k.1 + 1) * matToVec (A ^ k.1) idx := by
    intro k
    rw [ArithCirc.eval_parVec, ArithCirc.eval_comp, ArithCirc.eval_mul2]
    simp only [ArithCirc.eval_wire, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    rw [ArithCirc.eval_par_left _ _ _ ⟨k.1 + 1, by have := k.2; omega⟩ (by dsimp; have := k.2; omega),
      ArithCirc.eval_par_right _ _ _
        ⟨(m + 1) + (k.1 * (m * m) + idx.1), by have := k.2; have := idx.2; nlinarith⟩
        (by dsimp; omega)]
    rw [eval_parCharPolyCirc]
    congr 1
    have hsub : (m + 1) + (k.1 * (m * m) + idx.1) - (m + 1) = k.1 * (m * m) + idx.1 := by omega
    have hpb := ArithCirc.eval_parBlocks (fun j : Fin m => parMatPow R m j.1) (matToVec A) k idx
    have hidxEq : (⟨(m + 1) + (k.1 * (m * m) + idx.1) - (m + 1), by
        have := k.2; have := idx.2; nlinarith⟩ : Fin (m * (m * m))) =
        ⟨k.1 * (m * m) + idx.1, by have := k.2; have := idx.2; nlinarith⟩ := Fin.ext hsub
    rw [hidxEq, hpb, eval_parMatPow]
  simp_rw [hterm]
  rw [adjugate_eq_charpoly_sum hm A]
  simp only [matToVec, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _; simp only [Finset.mem_Icc]; have := k.2; omega
  · intro a _ b _ h; exact Fin.ext (by omega)
  · intro j hj; simp only [Finset.mem_Icc] at hj
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only; omega
  · intro k _; simp

/-- **Exact `O(log² m)` Depth Bound for `parCharPolyCirc`, `parDetCirc`, and `parAdjugateCirc`:**
All three linear-algebra circuits run in `O((clog₂ m)²)` arithmetic depth over any
`WellEndowedRing R`. -/
theorem depth_parCharPoly_det_adjugate_le (R : Type*) [CommRing R] [WellEndowedRing R] (m : ℕ) :
    (parCharPolyCirc R m).depth ≤
      (2 ^ Nat.clog 2 (Nat.log 2 m + 1) + Nat.clog 2 (Nat.log 2 m + 1)) * (Nat.clog 2 m + 1) +
        Nat.clog 2 m + 2 +
        (Nat.clog 2 (m + 1) + Nat.clog 2 (Nat.clog 2 (m + 1))) * (Nat.clog 2 (m + 1) + 1) ∧
    (parDetCirc R m).depth ≤ (parCharPolyCirc R m).depth + 1 ∧
    (parAdjugateCirc R m).depth ≤
      max (parCharPolyCirc R m).depth
        ((2 ^ Nat.clog 2 (Nat.log 2 m + 1) + Nat.clog 2 (Nat.log 2 m + 1)) *
          (Nat.clog 2 m + 1)) + Nat.clog 2 m + 2 := by
  have hmono_log : ∀ k : Fin m,
      2 ^ Nat.clog 2 (Nat.log 2 (k.1 + 1) + 1) + Nat.clog 2 (Nat.log 2 (k.1 + 1) + 1) ≤
      2 ^ Nat.clog 2 (Nat.log 2 m + 1) + Nat.clog 2 (Nat.log 2 m + 1) := by
    intro k
    have h1 : Nat.log 2 (k.1 + 1) ≤ Nat.log 2 m := Nat.log_mono_right k.2
    have h2 : Nat.clog 2 (Nat.log 2 (k.1 + 1) + 1) ≤ Nat.clog 2 (Nat.log 2 m + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have h3 : 2 ^ Nat.clog 2 (Nat.log 2 (k.1 + 1) + 1) ≤ 2 ^ Nat.clog 2 (Nat.log 2 m + 1) :=
      Nat.pow_le_pow_right (by omega) h2
    omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [parCharPolyCirc]
    refine le_trans (ArithCirc.depth_comp_le _ _) ?_
    simp only [ArithCirc.depth_wire, Nat.add_zero]
    refine le_trans (ArithCirc.depth_comp_le _ _) ?_
    have hinv := depth_parUnitLowerTriInv_le R (m + 1)
    have hpre : ((ArithCirc.parVec fun k : Fin m =>
          (parMatPow R m (k.1 + 1)).comp (parTraceCirc R m)).comp
        (ArithCirc.parVec fun idx : Fin ((m + 1) * (m + 1)) =>
          if h : idx.1 % (m + 1) < idx.1 / (m + 1) then
            scaleCirc1 (-(WellEndowedRing.invNat (idx.1 / (m + 1))))
              (ArithCirc.wire fun _ => ⟨idx.1 / (m + 1) - idx.1 % (m + 1) - 1, by
                have hr : idx.1 / (m + 1) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.2
                omega⟩)
          else ArithCirc.const1 m 0)).depth ≤
        (2 ^ Nat.clog 2 (Nat.log 2 m + 1) + Nat.clog 2 (Nat.log 2 m + 1)) *
          (Nat.clog 2 m + 1) + Nat.clog 2 m + 1 := by
      refine le_trans (ArithCirc.depth_comp_le _ _) ?_
      have htr : (ArithCirc.parVec fun k : Fin m =>
          (parMatPow R m (k.1 + 1)).comp (parTraceCirc R m)).depth ≤
          (2 ^ Nat.clog 2 (Nat.log 2 m + 1) + Nat.clog 2 (Nat.log 2 m + 1)) *
            (Nat.clog 2 m + 1) + Nat.clog 2 m := by
        refine ArithCirc.depth_parVec_le _ fun k => le_trans (ArithCirc.depth_comp_le _ _) ?_
        have hp := depth_parMatPow_le R m (k.1 + 1)
        have ht := depth_parTraceCirc_le R m
        have hle := Nat.mul_le_mul_right (Nat.clog 2 m + 1) (hmono_log k)
        omega
      have hbd : (ArithCirc.parVec fun idx : Fin ((m + 1) * (m + 1)) =>
          if h : idx.1 % (m + 1) < idx.1 / (m + 1) then
            scaleCirc1 (-(WellEndowedRing.invNat (R := R) (idx.1 / (m + 1))))
              (ArithCirc.wire fun _ => ⟨idx.1 / (m + 1) - idx.1 % (m + 1) - 1, by
                have hr : idx.1 / (m + 1) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.2
                omega⟩)
          else ArithCirc.const1 m 0).depth ≤ 1 := by
        refine ArithCirc.depth_parVec_le _ fun idx => ?_
        split_ifs
        · exact le_trans (depth_scaleCirc1_le _ _) (by simp)
        · simp
      omega
    omega
  · dsimp only [parDetCirc]
    refine le_trans (depth_scaleCirc1_le _ _) ?_
    exact Nat.add_le_add_right (le_trans (ArithCirc.depth_comp_le _ _) (by simp)) 1
  · dsimp only [parAdjugateCirc]
    refine le_trans (ArithCirc.depth_comp_le _ _) ?_
    have hpows : (ArithCirc.parBlocks fun k : Fin m => parMatPow R m k.1).depth ≤
        (2 ^ Nat.clog 2 (Nat.log 2 m + 1) + Nat.clog 2 (Nat.log 2 m + 1)) * (Nat.clog 2 m + 1) := by
      refine ArithCirc.depth_parBlocks_le _ fun k => ?_
      have hp := depth_parMatPow_le R m k.1
      have h1 : Nat.log 2 k.1 ≤ Nat.log 2 m := Nat.log_mono_right (Nat.le_of_lt k.2)
      have h2 : Nat.clog 2 (Nat.log 2 k.1 + 1) ≤ Nat.clog 2 (Nat.log 2 m + 1) :=
        Nat.clog_mono_right 2 (by omega)
      have h3 : 2 ^ Nat.clog 2 (Nat.log 2 k.1 + 1) ≤ 2 ^ Nat.clog 2 (Nat.log 2 m + 1) :=
        Nat.pow_le_pow_right (by omega) h2
      exact le_trans hp (Nat.mul_le_mul_right _ (by omega))
    have hboth := le_trans (ArithCirc.depth_par_le (parCharPolyCirc R m)
      (ArithCirc.parBlocks fun k : Fin m => parMatPow R m k.1)) (max_le_max_left _ hpows)
    have hcomb : (ArithCirc.parVec fun idx : Fin (m * m) =>
        scaleCirc1 ((-1 : R) ^ (m - 1))
          ((ArithCirc.parVec fun k : Fin m =>
            (ArithCirc.wire (R := R) (n := (m + 1) + m * (m * m)) (m := 2) fun t =>
              if t.1 = 0 then ⟨k.1 + 1, by have := k.2; omega⟩
              else ⟨(m + 1) + (k.1 * (m * m) + idx.1), by have := k.2; have := idx.2; nlinarith⟩).comp
              (ArithCirc.mul2 R)).comp (arithSumCirc R m))).depth ≤ Nat.clog 2 m + 2 := by
      refine ArithCirc.depth_parVec_le _ fun idx => le_trans (depth_scaleCirc1_le _ _) ?_
      refine Nat.add_le_add_right (le_trans (ArithCirc.depth_comp_le _ _) ?_) 1
      have hmul : (ArithCirc.parVec fun k : Fin m =>
          (ArithCirc.wire (R := R) (n := (m + 1) + m * (m * m)) (m := 2) fun t =>
            if t.1 = 0 then ⟨k.1 + 1, by have := k.2; omega⟩
            else ⟨(m + 1) + (k.1 * (m * m) + idx.1), by have := k.2; have := idx.2; nlinarith⟩).comp
            (ArithCirc.mul2 R)).depth ≤ 1 := by
        refine ArithCirc.depth_parVec_le _ fun _ => le_trans (ArithCirc.depth_comp_le _ _) (by simp)
      have hsum := arithSumCirc_depth_le (R := R) m
      omega
    omega

/-- **Parallel Matrix Inversion & Linear System Solving Over Any Well-Endowed Field (`wellEndowed_matInv_linSolve`):**
Over any characteristic-zero field `F` (e.g. `ℚ`), whenever `A.det ≠ 0`, `A⁻¹` and the unique
solution `x = A⁻¹ *ᵥ b` of `A *ᵥ x = b` are computed directly from `parDetCirc` and
`parAdjugateCirc` (`A⁻¹ = (det A)⁻¹ • adjugate A`). -/
theorem wellEndowed_matInv_linSolve {F : Type*} [Field F] [CharZero F] {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) (hdet : A.det ≠ 0) :
    A⁻¹ = ((parDetCirc F m).eval (matToVec A) 0)⁻¹ • vecToMat ((parAdjugateCirc F m).eval (matToVec A)) ∧
    A *ᵥ ((((parDetCirc F m).eval (matToVec A) 0)⁻¹ •
      vecToMat ((parAdjugateCirc F m).eval (matToVec A))) *ᵥ b) = b := by
  rw [eval_parDetCirc, eval_parAdjugateCirc hm, vecToMat_matToVec]
  have hinv : A⁻¹ = A.det⁻¹ • A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine ⟨hinv, ?_⟩
  rw [← hinv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- **Gram-Matrix Kernel Preservation Over Ordered Fields (`gram_ker_eq_ker`):**
Over any `LinearOrderedField F` (including `ℚ`), `(Aᵀ * A) *ᵥ v = 0 ↔ A *ᵥ v = 0`. -/
theorem gram_ker_eq_ker {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (Aᵀ * A) *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  constructor
  · intro h
    have hdot : dotProduct (A *ᵥ v) (A *ᵥ v) = 0 := by
      calc dotProduct (A *ᵥ v) (A *ᵥ v)
          = dotProduct (vecMul (A *ᵥ v) A) v := Matrix.dotProduct_mulVec (A *ᵥ v) A v
        _ = dotProduct (Aᵀ *ᵥ (A *ᵥ v)) v := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct ((Aᵀ * A) *ᵥ v) v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h, zero_dotProduct]
    ext i
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ (A *ᵥ v) j * (A *ᵥ v) j :=
      fun j _ => mul_self_nonneg ((A *ᵥ v) j)
    have hsq0 : (A *ᵥ v) i * (A *ᵥ v) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hsq0
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- **Semisimplicity of `0` for `Aᵀ * A` (`gram_sq_ker_eq_ker`):**
Over any `LinearOrderedField F` (including `ℚ`), `(Aᵀ * A)^2 *ᵥ v = 0 ↔ A *ᵥ v = 0`, showing
that `Aᵀ * A` has no nontrivial Jordan blocks at eigenvalue `0` — the algebraic basis of
Borodin–Cook–Pippenger's reduction of `Rank(A)` to `CharPoly(Aᵀ * A)`. -/
theorem gram_sq_ker_eq_ker {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    ((Aᵀ * A) ^ 2) *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  rw [sq, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have hdot : dotProduct ((Aᵀ * A) *ᵥ v) ((Aᵀ * A) *ᵥ v) = 0 := by
      have hsym : (Aᵀ * A)ᵀ = Aᵀ * A := by simp [Matrix.transpose_mul]
      calc dotProduct ((Aᵀ * A) *ᵥ v) ((Aᵀ * A) *ᵥ v)
          = dotProduct (vecMul ((Aᵀ * A) *ᵥ v) (Aᵀ * A)) v :=
            Matrix.dotProduct_mulVec ((Aᵀ * A) *ᵥ v) (Aᵀ * A) v
        _ = dotProduct ((Aᵀ * A)ᵀ *ᵥ ((Aᵀ * A) *ᵥ v)) v := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct ((Aᵀ * A) *ᵥ ((Aᵀ * A) *ᵥ v)) v := by rw [hsym]
        _ = 0 := by rw [h, zero_dotProduct]
    have h1 : (Aᵀ * A) *ᵥ v = 0 := by
      ext i
      have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ ((Aᵀ * A) *ᵥ v) j * ((Aᵀ * A) *ᵥ v) j :=
        fun j _ => mul_self_nonneg _
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hsq0
    exact (gram_ker_eq_ker A v).mp h1
  · intro h
    rw [(gram_ker_eq_ker A v).mpr h, Matrix.mulVec_zero]

/-! ## Section 3: Sharpness & Kernel-Checked `decide`/`rfl` Witnesses -/

/-- Minimal 2-state always-accepting machine (`start = accept = 0`, `reject = 1`), used to
witness exponential-horizon integer bit-length blowup. -/
def alwaysAcceptMachine : ProbLogSpaceMachine 2 where
  start := 0
  accept := 0
  reject := 1
  accept_ne_reject := by decide
  next0 s := s
  next1 s := s
  accept_absorbing0 := rfl
  accept_absorbing1 := rfl
  reject_absorbing0 := rfl
  reject_absorbing1 := rfl

/-- **Flagship Theorem 3a — Exponential-Horizon Bit-Length Blowup Sharpness (`exp_horizon_bit_length_blowup`):**
At exponential horizon `T = 2 ^ n`, the exact integer entry `(natTransMat M ^ (2 ^ n)) start accept`
equals `2 ^ (2 ^ n)` and therefore has binary bit-length `Nat.log 2 (...) = 2 ^ n` (`Ω(2 ^ n)` bits),
whereas the exact stationary Cramer linear system `intAbsorbingSystemMat M` has determinant bounded
by `|det| ≤ 4 ^ 2 = 16` (`O(m)` bits), independent of `n`. -/
theorem exp_horizon_bit_length_blowup (n : ℕ) :
    (natTransMat alwaysAcceptMachine ^ (2 ^ n)) alwaysAcceptMachine.start alwaysAcceptMachine.accept =
      2 ^ (2 ^ n) ∧
    Nat.log 2 ((natTransMat alwaysAcceptMachine ^ (2 ^ n))
      alwaysAcceptMachine.start alwaysAcceptMachine.accept) = 2 ^ n ∧
    |(intAbsorbingSystemMat alwaysAcceptMachine).det| ≤ 4 ^ 2 := by
  have hcnt : ∀ t : ℕ, acceptCount alwaysAcceptMachine t alwaysAcceptMachine.start = 2 ^ t := by
    intro t
    have h0 : acceptCount alwaysAcceptMachine t alwaysAcceptMachine.start =
        reachCount alwaysAcceptMachine t alwaysAcceptMachine.start alwaysAcceptMachine.accept := rfl
    have hall : ∀ cs : List Bool,
        runCoins alwaysAcceptMachine alwaysAcceptMachine.start cs = alwaysAcceptMachine.accept := by
      intro cs; induction cs with
      | nil => rfl
      | cons b bs ih => cases b <;> exact ih
    rw [h0, reachCount_eq_card_coins]
    have hfilt : (Finset.univ.filter fun cs : Fin t → Bool =>
        runCoins alwaysAcceptMachine alwaysAcceptMachine.start (List.ofFn cs) =
          alwaysAcceptMachine.accept) = Finset.univ := by
      ext cs; simp [hall (List.ofFn cs)]
    rw [hfilt]; simp
  have hentry : (natTransMat alwaysAcceptMachine ^ (2 ^ n))
      alwaysAcceptMachine.start alwaysAcceptMachine.accept = 2 ^ (2 ^ n) := by
    rw [← acceptCount_eq_natTransMat_pow, hcnt]
  refine ⟨hentry, ?_, intAbsorbingSystemMat_det_abs_le alwaysAcceptMachine⟩
  rw [hentry, Nat.log_pow (by omega : 1 < 2)]

/-- Concrete 3-state fair-coin halting chain: state `0` (`start`) loops on coin `0` and accepts
(`1`) on coin `1`; state `2` is `reject`. After `t` steps, `acceptCount = 2^t - 1`. -/
def threeStateCoinMachine : ProbLogSpaceMachine 3 where
  start := 0
  accept := 1
  reject := 2
  accept_ne_reject := by decide
  next0 s := if s = 0 then 0 else s
  next1 s := if s = 0 then 1 else s
  accept_absorbing0 := by decide
  accept_absorbing1 := by decide
  reject_absorbing0 := by decide
  reject_absorbing1 := by decide

/-- Input-independent 1-bit wrapper around `threeStateCoinMachine` for compiling and executing
`compileProbMachineCirc` with `evalFast`. -/
def threeStateInputMachine : InputProbLogSpaceMachine 1 3 where
  start := 0
  accept := 1
  reject := 2
  accept_ne_reject := by decide
  headPos _ := none
  step0 s _ := threeStateCoinMachine.next0 s
  step1 s _ := threeStateCoinMachine.next1 s
  step0_none _ _ := rfl
  step1_none _ _ := rfl
  accept_absorbing0 _ := by decide
  accept_absorbing1 _ := by decide
  reject_absorbing0 _ := by decide
  reject_absorbing1 _ := by decide

/-- **Kernel-Checked 3-State Repeated-Squaring & Boolean Circuit Witness:**
Verifies `(2P)^4 start accept = 15`, `(2P)^8 start accept = 255`, exact agreement of
`parMatPow2Bool.evalFast` with `encodeMatBits`, and exact acceptance (`true`, since `15 > 8`) of
`compileProbMachineCirc.evalFast` at `k = 2` (`2^k = 4` steps) directly by `decide`! -/
theorem threeStateCoin_witness :
    (natTransMat threeStateCoinMachine ^ 4) 0 1 = 15 ∧
    (natTransMat threeStateCoinMachine ^ 8) 0 1 = 255 ∧
    decodeMatBits 3 ((parMatPow2Bool 3 3 2).evalFast
      (encodeMatBits 3 (natTransMat threeStateCoinMachine))) 0 1 = 15 ∧
    (compileProbMachineCirc threeStateInputMachine 2).evalFast (fun _ => false) 0 = true := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [BoolCirc.evalFast_eq_eval, parMatPow2Bool_natTransMat threeStateCoinMachine 2,
      decodeMatBits_encodeMatBits]
    · decide
    · intro i j
      have h1 := natTransMat_pow_le threeStateCoinMachine 4 i j
      have h2 : 2 ^ 4 < 2 ^ (2 ^ 3) := by decide
      exact Nat.lt_of_le_of_lt h1 h2
  · rw [BoolCirc.evalFast_eq_eval, eval_compileProbMachineCirc]
    have hinst : threeStateInputMachine.instantiate (fun _ => false) = threeStateCoinMachine := rfl
    rw [hinst, acceptCount_eq_natTransMat_pow]
    decide

/-- Concrete 4-state absorbing gambler's ruin chain:
- State `0` (`$1`, `start`): coin `0 → 3` (`$0`, `reject`), coin `1 → 1` (`$2`).
- State `1` (`$2`): coin `0 → 0` (`$1`), coin `1 → 2` (`$3`, `accept`).
- State `2` (`$3`, `accept`): absorbing.
- State `3` (`$0`, `reject`): absorbing.
Exact hitting probabilities are `p = ![1/3, 2/3, 1, 0]` (`det (I - Q) = 3/4`). -/
def gamblerRuin4Machine : ProbLogSpaceMachine 4 where
  start := 0
  accept := 2
  reject := 3
  accept_ne_reject := by decide
  next0 s := match s with
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
  next1 s := match s with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
  accept_absorbing0 := rfl
  accept_absorbing1 := rfl
  reject_absorbing0 := rfl
  reject_absorbing1 := rfl

/-- **Flagship Theorem 3b — Kernel-Checked 4-State Gambler's Ruin Witness:**
Verifies simultaneously:
1. Exact finite-horizon repeated squaring `(2P)^4 0 2 = 5` (`5/16`) and `(2P)^8 0 2 = 85` (`85/256`);
2. Exact Boolean `NC²` circuit `parMatPow2Bool 4 3 2 |>.evalFast` agrees on `(2P)^4 0 2 = 5`;
3. Exact infinite-horizon absorbing solution `p = ![1/3, 2/3, 1, 0]` satisfies `IsAbsorbingProb`;
4. Exact determinant `det (absorbingSystemMat gamblerRuin4Machine) = 3/4 ≠ 0` and exact Cramer
   inverse `(absorbingSystemMat gamblerRuin4Machine)⁻¹ *ᵥ absorbingRhs gamblerRuin4Machine = ![1/3, 2/3, 1, 0]`. -/
theorem gamblerRuin4_witness :
    (natTransMat gamblerRuin4Machine ^ 4) 0 2 = 5 ∧
    (natTransMat gamblerRuin4Machine ^ 8) 0 2 = 85 ∧
    decodeMatBits 3 ((parMatPow2Bool 4 3 2).evalFast
      (encodeMatBits 3 (natTransMat gamblerRuin4Machine))) 0 2 = 5 ∧
    IsAbsorbingProb gamblerRuin4Machine ![1 / 3, 2 / 3, 1, 0] ∧
    (absorbingSystemMat gamblerRuin4Machine).det = 3 / 4 ∧
    (absorbingSystemMat gamblerRuin4Machine)⁻¹ *ᵥ absorbingRhs gamblerRuin4Machine =
      ![1 / 3, 2 / 3, 1, 0] := by
  have habs : IsAbsorbingProb gamblerRuin4Machine ![1 / 3, 2 / 3, 1, 0] := by
    refine ⟨by norm_num [gamblerRuin4Machine], by norm_num [gamblerRuin4Machine], fun s hsA hsR => ?_⟩
    fin_cases s
    · norm_num [gamblerRuin4Machine]
    · norm_num [gamblerRuin4Machine]
    · exact absurd rfl hsA
    · exact absurd rfl hsR
  have hdet : (absorbingSystemMat gamblerRuin4Machine).det = 3 / 4 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
      absorbingSystemMat, ratTransMat, natTransMat, gamblerRuin4Machine]
    norm_num
  have hinv : (absorbingSystemMat gamblerRuin4Machine)⁻¹ *ᵥ absorbingRhs gamblerRuin4Machine =
      ![1 / 3, 2 / 3, 1, 0] :=
    (absorbingProb_eq_inv_mulVec gamblerRuin4Machine ![1 / 3, 2 / 3, 1, 0] habs
      (by rw [hdet]; norm_num)).symm
  refine ⟨by decide, by decide, ?_, habs, hdet, hinv⟩
  rw [BoolCirc.evalFast_eq_eval, parMatPow2Bool_natTransMat gamblerRuin4Machine 2,
    decodeMatBits_encodeMatBits]
  · decide
  · intro i j
    have h1 := natTransMat_pow_le gamblerRuin4Machine 4 i j
    have h2 : 2 ^ 4 < 2 ^ (2 ^ 3) := by decide
    exact Nat.lt_of_le_of_lt h1 h2

end PNP.BCP83RLBPLInNC2AndWellEndowedTheorem
