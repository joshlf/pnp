/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Forrelation, Exact 1-Query Acceptance, and the Raz–Tal Stopped-Walk Distribution

This module builds the quantum query and probabilistic core for the Raz–Tal
(*STOC 2019* / *J. ACM* 2022) oracle separation of `BQP` from `PH`:

1. **Walsh–Hadamard Transform and Phase Oracles over `ℝ`:**
   Defines the `n`-qubit Walsh–Hadamard transform `hadamard n` and diagonal phase oracles
   `phaseOracleApply` on real amplitudes `BitVecN n → ℝ` (`N = 2^n`). Proves exact orthogonality
   (`hadamard_orthog`, `hadamardApply_invol`, `hadamardApply_norm_sq`, `phaseOracle_orthog`).
2. **Forrelation Functional and Exact 1-Query / 2-Query Quantum Circuits:**
   Defines `forrelation n f g` (`Φ(f, g) = N^{-3/2} ∑_{x,y} (-1)^{f(x) + ⟨x,y⟩ + g(y)}`).
   Proves the exact 2-query amplitude identity (`quantum_forrelation_amplitude_eq`:
   `⟨0^n | H_n O_g H_n O_f H_n | 0^n⟩ = Φ(f, g)`), the exact 1-query `(n + 1)`-qubit
   controlled-Hadamard acceptance probability identity (`forrelation1QueryAcceptProb_eq`:
   `Pr[accept] = (1 + Φ(f, g)) / 2`), the deterministic bound `|Φ(f, g)| ≤ 1`, an explicit
   zero-Forrelation slice for every `n ≥ 2` (`forrelationSlice_zeroForrSlice`), and the exact
   uniform moments `𝔼_U[Φ] = 0` and `𝔼_U[Φ²] = 1 / 2^n`.
3. **Finite Orthogonal Quantum Query Circuit Model & Parallel Amplification:**
   Defines finite real-orthogonal quantum query algorithms (`QuantumQueryAlg`) with explicit
   qubit, query, and gate counts, packages the 1-query Forrelation circuit (`forrelation1QueryAlg`,
   `n + 1` qubits, `1` query, `2n + 2` gates), and proves exact binomial parallel tensor
   amplification (`chebyshev_amplification`) lifting inverse-polynomial bias to `≥ 2/3` vs `≤ 1/3`.
4. **Finite Symmetric Hoeffding & Lévy Maximal Inequalities:**
   Proves symmetric Hoeffding concentration (`symm_hoeffding_tail`, via `Real.cosh_le_exp_half_sq`)
   and Lévy's reflection maximal inequality (`levy_maximal_inequality`) purely over finite product
   types `Fin t → Ω` without continuous measure theory.
5. **Raz–Tal Stopped-Walk Distribution (`forrPMF`):**
   Constructs the finite discrete probability mass function `forrPMF n` on `ForrCoord n → Bool`
   by rounding a `t`-step stopped symmetric random walk (`t = N^4`, `ε = 1 / (512 n^2)`) with
   truncated Hadamard increments, and proves unconditionally for all `n ≥ 2`:
   - `forrPMF_nonneg` and `forrPMF_sum_eq_one`,
   - `stepZ_expect_zero`, `stepZ_linf_bound`, and `stepZ_cov_bound` (`|𝔼[Z_p Z_q]| ≤ 2 δ² / √N`),
   - `forrPMF_expect_forrelation_ge` (`𝔼_{forrPMF}[Φ] ≥ ε / 4`),
   - `quantum_forrelation_separation` (1-query quantum advantage `≥ ε / 8` over uniform).

## References

- Scott Aaronson and Andris Ambainis (2015), *Forrelation: A Problem that Optimally Separates
  Quantum from Classical Computing*, STOC 2015, pp. 307–316 (`doi:10.1145/2746539.2746547`).
- Ran Raz and Avishay Tal (2022), *Oracle Separation of `BQP` and `PH`*, J. ACM 69(4):1–21
  (`doi:10.1145/3530258`); preliminary version in STOC 2019, pp. 13–23
  (`doi:10.1145/3313276.3316315`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ForrelationQuantumQueryCore

open scoped BigOperators Classical

/-! ## Section 1: Boolean Signs, Walsh–Hadamard Transform, and Exact Orthogonality -/

/-- `n`-bit Boolean vector indexing `N = 2^n` computational basis states. -/
abbrev BitVecN (n : Nat) : Type := Fin n → Bool

/-- Combined `(f, g)` oracle coordinate space of cardinality `2 * 2^n`:
`(false, x)` indexes `f(x)` and `(true, y)` indexes `g(y)`. -/
abbrev ForrCoord (n : Nat) : Type := Bool × BitVecN n

/-- Exact cardinality of `BitVecN n`. -/
theorem card_bitVecN (n : Nat) : Fintype.card (BitVecN n) = 2 ^ n := by
  simp [BitVecN]

/-- Exact cardinality of `ForrCoord n`. -/
theorem card_forrCoord (n : Nat) : Fintype.card (ForrCoord n) = 2 * 2 ^ n := by
  simp [ForrCoord, BitVecN]

/-- Canonical equivalence `ForrCoord n ≃ Fin (2 * 2 ^ n)`. -/
noncomputable def forrCoordEquiv (n : Nat) : ForrCoord n ≃ Fin (2 * 2 ^ n) :=
  Fintype.equivFinOfCardEq (card_forrCoord n)

/-- Sign encoding `(-1)^b ∈ {-1, +1}` of a Boolean bit (`false ↦ +1`, `true ↦ -1`). -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

/-- The square of `boolSign b` is identically `1`. -/
@[simp] theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

/-- `boolSign b * boolSign b = 1`. -/
@[simp] theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

/-- Absolute value of `boolSign b` is `1`. -/
@[simp] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- Negating a Boolean bit negates its sign. -/
@[simp] theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

/-- Sum of `boolSign` over `Bool` vanishes. -/
@[simp] theorem sum_boolSign : ∑ b : Bool, boolSign b = 0 := by
  simp [boolSign]

/-- Coordinatewise XOR on `BitVecN n`. -/
def bitXor {n : Nat} (x y : BitVecN n) : BitVecN n := fun i => xor (x i) (y i)

/-- The all-false `n`-bit vector. -/
def zeroBitVec (n : Nat) : BitVecN n := fun _ => false

/-- `bitXor` is commutative. -/
theorem bitXor_comm {n : Nat} (x y : BitVecN n) : bitXor x y = bitXor y x := by
  funext i; exact Bool.xor_comm (x i) (y i)

/-- `bitXor x x = 0`. -/
@[simp] theorem bitXor_self {n : Nat} (x : BitVecN n) : bitXor x x = zeroBitVec n := by
  funext i; exact Bool.xor_self (x i)

/-- `bitXor x y = 0 ↔ x = y`. -/
theorem bitXor_eq_zero_iff {n : Nat} (x y : BitVecN n) :
    bitXor x y = zeroBitVec n ↔ x = y := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp [bitXor, zeroBitVec, hx, hy] at hi ⊢
  · rintro rfl; exact bitXor_self x

/-- Walsh–Hadamard parity character `(-1)^{⟨x, y⟩}` on `BitVecN n`. -/
def chiSign {n : Nat} (x y : BitVecN n) : ℝ :=
  ∏ i : Fin n, if x i && y i then (-1 : ℝ) else 1

/-- `chiSign` is symmetric. -/
theorem chiSign_comm {n : Nat} (x y : BitVecN n) : chiSign x y = chiSign y x := by
  unfold chiSign
  congr 1; funext i; rw [Bool.and_comm]

/-- `chiSign x y` squared equals `1`. -/
@[simp] theorem chiSign_sq {n : Nat} (x y : BitVecN n) : chiSign x y ^ 2 = 1 := by
  unfold chiSign
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> cases y i <;> norm_num

/-- `chiSign x y` has absolute value `1`. -/
@[simp] theorem abs_chiSign {n : Nat} (x y : BitVecN n) : |chiSign x y| = 1 := by
  unfold chiSign
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> cases y i <;> norm_num

/-- `chiSign 0 y = 1`. -/
@[simp] theorem chiSign_zero_left {n : Nat} (y : BitVecN n) : chiSign (zeroBitVec n) y = 1 := by
  simp [chiSign, zeroBitVec]

/-- `chiSign x 0 = 1`. -/
@[simp] theorem chiSign_zero_right {n : Nat} (x : BitVecN n) : chiSign x (zeroBitVec n) = 1 := by
  simp [chiSign, zeroBitVec]

/-- Multiplicativity of `chiSign` in its first argument under `bitXor`. -/
theorem chiSign_bitXor_left {n : Nat} (x y z : BitVecN n) :
    chiSign (bitXor x y) z = chiSign x z * chiSign y z := by
  unfold chiSign bitXor
  rw [← Finset.prod_mul_distrib]
  congr 1; funext i
  cases x i <;> cases y i <;> cases z i <;> norm_num

/-- Multiplicativity of `chiSign` in its second argument under `bitXor`. -/
theorem chiSign_bitXor_right {n : Nat} (x y z : BitVecN n) :
    chiSign x (bitXor y z) = chiSign x y * chiSign x z := by
  rw [chiSign_comm, chiSign_bitXor_left, chiSign_comm y x, chiSign_comm z x]

/-- Exact orthogonality sum of Walsh characters over `BitVecN n`. -/
theorem sum_chiSign {n : Nat} (x : BitVecN n) :
    ∑ y : BitVecN n, chiSign x y = if x = zeroBitVec n then (2 ^ n : ℝ) else 0 := by
  have hprod :
      ∑ y : BitVecN n, chiSign x y =
        ∏ i : Fin n, ∑ b : Bool, if x i && b then (-1 : ℝ) else 1 := by
    simpa [chiSign] using
      (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if x i && b then (-1 : ℝ) else 1)).symm
  rw [hprod]
  by_cases hx : x = zeroBitVec n
  · subst hx
    simp only [zeroBitVec, ↓reduceIte, Bool.false_and, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin]
    norm_cast
  · rw [ite_eq_right hx]
    have hex : ∃ i : Fin n, x i = true := by
      by_contra hall
      push Not at hall
      apply hx; funext i
      cases hxi : x i
      · rfl
      · exact absurd hxi (hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    simp [hi₀]

/-- Entry `(x, y)` of the normalized `n`-qubit Walsh–Hadamard matrix `H_n`. -/
noncomputable def hadamard (n : Nat) (x y : BitVecN n) : ℝ :=
  (Real.sqrt (2 ^ n : ℝ))⁻¹ * chiSign x y

/-- `hadamard n` is symmetric. -/
theorem hadamard_comm (n : Nat) (x y : BitVecN n) : hadamard n x y = hadamard n y x := by
  simp [hadamard, chiSign_comm]

/-- Squared entry of `hadamard n` is `1 / 2^n`. -/
theorem hadamard_sq (n : Nat) (x y : BitVecN n) : hadamard n x y ^ 2 = (2 ^ n : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) ≤ (2 ^ n : ℝ) := by positivity
  rw [hadamard, mul_pow, inv_pow, Real.sq_sqrt hpos, chiSign_sq, mul_one]

/-- Exact matrix orthogonality `H_nᵀ H_n = I` (and `H_n² = I`). -/
theorem hadamard_orthog (n : Nat) (x y : BitVecN n) :
    ∑ z : BitVecN n, hadamard n x z * hadamard n z y = if x = y then 1 else 0 := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsq : (Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹ = (2 ^ n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  calc
    ∑ z : BitVecN n, hadamard n x z * hadamard n z y
        = ∑ z : BitVecN n, ((2 ^ n : ℝ)⁻¹ * chiSign (bitXor x y) z) := by
            congr 1; funext z
            rw [hadamard, hadamard, chiSign_comm z y, chiSign_bitXor_left]
            calc
              (Real.sqrt (2 ^ n : ℝ))⁻¹ * chiSign x z * ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chiSign y z)
                  = ((Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹) *
                      (chiSign x z * chiSign y z) := by ring
              _ = (2 ^ n : ℝ)⁻¹ * (chiSign x z * chiSign y z) := by rw [hsq]
    _ = (2 ^ n : ℝ)⁻¹ * ∑ z : BitVecN n, chiSign (bitXor x y) z := by
            rw [← Finset.mul_sum]
    _ = (2 ^ n : ℝ)⁻¹ * (if bitXor x y = zeroBitVec n then (2 ^ n : ℝ) else 0) := by
            rw [sum_chiSign]
    _ = if x = y then 1 else 0 := by
            by_cases hxy : x = y
            · simp [hxy, (bitXor_eq_zero_iff x y).mpr hxy, hpos.ne']
            · simp [hxy, mt (bitXor_eq_zero_iff x y).mp hxy]

/-- Action of the Walsh–Hadamard matrix `H_n` on a real state vector `v : BitVecN n → ℝ`. -/
noncomputable def hadamardApply (n : Nat) (v : BitVecN n → ℝ) (y : BitVecN n) : ℝ :=
  ∑ x : BitVecN n, hadamard n y x * v x

/-- `H_n` is an involution: `H_n (H_n v) = v`. -/
theorem hadamardApply_invol (n : Nat) (v : BitVecN n → ℝ) :
    hadamardApply n (hadamardApply n v) = v := by
  funext z
  unfold hadamardApply
  calc
    ∑ y : BitVecN n, hadamard n z y * ∑ x : BitVecN n, hadamard n y x * v x
        = ∑ y : BitVecN n, ∑ x : BitVecN n, (hadamard n z y * hadamard n y x) * v x := by
            congr 1; funext y; rw [Finset.mul_sum]; congr 1; funext x; ring
    _ = ∑ x : BitVecN n, (∑ y : BitVecN n, hadamard n z y * hadamard n y x) * v x := by
            rw [Finset.sum_comm]; congr 1; funext x; rw [Finset.sum_mul]
    _ = ∑ x : BitVecN n, (if z = x then (1 : ℝ) else 0) * v x := by
            congr 1; funext x; rw [hadamard_orthog]
    _ = v z := by simp

/-- `H_n` preserves Euclidean inner products on `BitVecN n → ℝ`. -/
theorem hadamardApply_inner (n : Nat) (u v : BitVecN n → ℝ) :
    ∑ y : BitVecN n, hadamardApply n u y * hadamardApply n v y =
      ∑ x : BitVecN n, u x * v x := by
  unfold hadamardApply
  calc
    ∑ y : BitVecN n, (∑ x₁ : BitVecN n, hadamard n y x₁ * u x₁) *
        (∑ x₂ : BitVecN n, hadamard n y x₂ * v x₂)
        = ∑ x₁ : BitVecN n, ∑ x₂ : BitVecN n,
            (∑ y : BitVecN n, hadamard n x₁ y * hadamard n y x₂) * (u x₁ * v x₂) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1; funext x₁
            rw [Finset.sum_comm]
            congr 1; funext x₂
            congr 1; funext y
            rw [hadamard_comm n y x₁]; ring
    _ = ∑ x₁ : BitVecN n, ∑ x₂ : BitVecN n,
            (if x₁ = x₂ then (1 : ℝ) else 0) * (u x₁ * v x₂) := by
            congr 1; funext x₁; congr 1; funext x₂; rw [hadamard_orthog]
    _ = ∑ x : BitVecN n, u x * v x := by simp

/-- `H_n` preserves squared Euclidean norm. -/
theorem hadamardApply_norm_sq (n : Nat) (v : BitVecN n → ℝ) :
    ∑ y : BitVecN n, hadamardApply n v y ^ 2 = ∑ x : BitVecN n, v x ^ 2 := by
  simpa only [sq] using hadamardApply_inner n v v

/-- Diagonal phase-oracle operator `O_f |x⟩ = (-1)^{f(x)} |x⟩` on any finite basis `α`. -/
def phaseOracleApply {α : Type} (f : α → Bool) (v : α → ℝ) (x : α) : ℝ :=
  boolSign (f x) * v x

/-- Phase oracles are involutions: `O_f (O_f v) = v`. -/
theorem phaseOracleApply_invol {α : Type} (f : α → Bool) (v : α → ℝ) :
    phaseOracleApply f (phaseOracleApply f v) = v := by
  funext x
  simp [phaseOracleApply, ← mul_assoc]

/-- Phase oracles preserve Euclidean inner products. -/
theorem phaseOracle_orthog {α : Type} [Fintype α] (f : α → Bool) (u v : α → ℝ) :
    ∑ x : α, phaseOracleApply f u x * phaseOracleApply f v x = ∑ x : α, u x * v x := by
  congr 1; funext x
  unfold phaseOracleApply
  have h : boolSign (f x) * u x * (boolSign (f x) * v x) =
      (boolSign (f x) * boolSign (f x)) * (u x * v x) := by ring
  rw [h, boolSign_mul_self, one_mul]

/-- Phase oracles preserve squared Euclidean norm. -/
theorem phaseOracle_norm_sq {α : Type} [Fintype α] (f : α → Bool) (v : α → ℝ) :
    ∑ x : α, phaseOracleApply f v x ^ 2 = ∑ x : α, v x ^ 2 := by
  simpa only [sq] using phaseOracle_orthog f v v

/-! ## Section 2: Forrelation Functional, Exact 1-Query & 2-Query Circuits, Uniform Moments -/

/-- Bilinear real Forrelation functional `(1 / N) · uᵀ H_n v = (1 / N) ∑_{x,y} u_x H_{x,y} v_y`. -/
noncomputable def forrelationReal (n : Nat) (u v : BitVecN n → ℝ) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ x : BitVecN n, ∑ y : BitVecN n, u x * hadamard n x y * v y

/-- Exact Boolean Forrelation `Φ(f, g) = (1 / N^{3/2}) ∑_{x,y} (-1)^{f(x) + ⟨x,y⟩ + g(y)}`. -/
noncomputable def forrelation (n : Nat) (f g : BitVecN n → Bool) : ℝ :=
  forrelationReal n (fun x => boolSign (f x)) (fun y => boolSign (g y))

/-- Forrelation evaluated on a combined oracle slice `fg : ForrCoord n → Bool`. -/
noncomputable def forrelationSlice (n : Nat) (fg : ForrCoord n → Bool) : ℝ :=
  forrelation n (fun x => fg (false, x)) (fun y => fg (true, y))

/-- Computational basis state `|0^n⟩` on `n` qubits. -/
def zeroKet (n : Nat) : BitVecN n → ℝ :=
  fun x => if x = zeroBitVec n then 1 else 0

/-- `|0^n⟩` has unit squared norm. -/
theorem zeroKet_norm_sq (n : Nat) : ∑ x : BitVecN n, zeroKet n x ^ 2 = 1 := by
  simp [zeroKet]

/-- Action of `H_n` on `|0^n⟩`: uniform superposition `x ↦ 1 / √N`. -/
theorem hadamardApply_zeroKet (n : Nat) (y : BitVecN n) :
    hadamardApply n (zeroKet n) y = (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
  simp [hadamardApply, zeroKet, hadamard]

/-- State produced by the standard 2-query quantum Forrelation circuit
`H_n O_g H_n O_f H_n |0^n⟩`. -/
noncomputable def forrelation2QueryState (n : Nat) (f g : BitVecN n → Bool) : BitVecN n → ℝ :=
  hadamardApply n (phaseOracleApply g (hadamardApply n (phaseOracleApply f
    (hadamardApply n (zeroKet n)))))

/-- The 2-query Forrelation state has exact unit norm. -/
theorem forrelation2QueryState_norm_sq (n : Nat) (f g : BitVecN n → Bool) :
    ∑ x : BitVecN n, forrelation2QueryState n f g x ^ 2 = 1 := by
  unfold forrelation2QueryState
  rw [hadamardApply_norm_sq, phaseOracle_norm_sq, hadamardApply_norm_sq,
    phaseOracle_norm_sq, hadamardApply_norm_sq, zeroKet_norm_sq]

/-- **Exact 2-Query Quantum Forrelation Amplitude Identity:**
`⟨0^n | H_n O_g H_n O_f H_n | 0^n⟩ = Φ(f, g)`. -/
theorem quantum_forrelation_amplitude_eq (n : Nat) (f g : BitVecN n → Bool) :
    forrelation2QueryState n f g (zeroBitVec n) = forrelation n f g := by
  have hpos : (0 : ℝ) ≤ (2 ^ n : ℝ) := by positivity
  unfold forrelation2QueryState forrelation forrelationReal
  have hz : ∀ z : BitVecN n, hadamardApply n (zeroKet n) z = (Real.sqrt (2 ^ n : ℝ))⁻¹ :=
    hadamardApply_zeroKet n
  simp only [hadamardApply, phaseOracleApply]
  have hz' : ∀ z : BitVecN n,
      ∑ x : BitVecN n, hadamard n z x * zeroKet n x = (Real.sqrt (2 ^ n : ℝ))⁻¹ := hz
  simp_rw [hz']
  calc
    ∑ y : BitVecN n, hadamard n (zeroBitVec n) y *
        (boolSign (g y) * ∑ x : BitVecN n, hadamard n y x *
          (boolSign (f x) * (Real.sqrt (2 ^ n : ℝ))⁻¹))
        = ∑ y : BitVecN n, ∑ x : BitVecN n,
            ((Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹) *
              (boolSign (f x) * hadamard n x y * boolSign (g y)) := by
            congr 1; funext y
            rw [hadamard, chiSign_zero_left, mul_one, Finset.mul_sum, Finset.mul_sum]
            congr 1; funext x
            rw [hadamard_comm n y x]; ring
    _ = (2 ^ n : ℝ)⁻¹ * ∑ x : BitVecN n, ∑ y : BitVecN n,
            boolSign (f x) * hadamard n x y * boolSign (g y) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            congr 1; funext x; rw [Finset.mul_sum]
            congr 1; funext y
            rw [← mul_inv, Real.mul_self_sqrt hpos]

/-- Single-qubit Hadamard `H_1 ⊗ I_n` acting on the control qubit of `ForrCoord n → ℝ`. -/
noncomputable def applyH1Control (n : Nat) (ψ : ForrCoord n → ℝ) : ForrCoord n → ℝ
  | (false, y) => (Real.sqrt 2)⁻¹ * (ψ (false, y) + ψ (true, y))
  | (true, y) => (Real.sqrt 2)⁻¹ * (ψ (false, y) - ψ (true, y))

/-- `H_1 ⊗ I_n` preserves Euclidean inner products on `ForrCoord n → ℝ`. -/
theorem applyH1Control_inner (n : Nat) (ψ φ : ForrCoord n → ℝ) :
    ∑ p : ForrCoord n, applyH1Control n ψ p * applyH1Control n φ p =
      ∑ p : ForrCoord n, ψ p * φ p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, applyH1Control]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; funext y
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  calc
    (Real.sqrt 2)⁻¹ * (ψ (false, y) - ψ (true, y)) *
        ((Real.sqrt 2)⁻¹ * (φ (false, y) - φ (true, y))) +
        (Real.sqrt 2)⁻¹ * (ψ (false, y) + ψ (true, y)) *
        ((Real.sqrt 2)⁻¹ * (φ (false, y) + φ (true, y)))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
            ((ψ (false, y) - ψ (true, y)) * (φ (false, y) - φ (true, y)) +
             (ψ (false, y) + ψ (true, y)) * (φ (false, y) + φ (true, y))) := by ring
    _ = (2 : ℝ)⁻¹ * (2 * (ψ (true, y) * φ (true, y) + ψ (false, y) * φ (false, y))) := by
          rw [h2]; ring
    _ = ψ (true, y) * φ (true, y) + ψ (false, y) * φ (false, y) := by ring

/-- `H_1 ⊗ I_n` preserves squared Euclidean norm on `ForrCoord n → ℝ`. -/
theorem applyH1Control_norm_sq (n : Nat) (ψ : ForrCoord n → ℝ) :
    ∑ p : ForrCoord n, applyH1Control n ψ p ^ 2 = ∑ p : ForrCoord n, ψ p ^ 2 := by
  simpa only [sq] using applyH1Control_inner n ψ ψ

/-- `I_2 ⊗ H_n` acting on the `n`-qubit data register of `ForrCoord n → ℝ`. -/
noncomputable def applyHnData (n : Nat) (ψ : ForrCoord n → ℝ) : ForrCoord n → ℝ
  | (c, y) => hadamardApply n (fun x => ψ (c, x)) y

/-- `I_2 ⊗ H_n` preserves Euclidean inner products. -/
theorem applyHnData_inner (n : Nat) (ψ φ : ForrCoord n → ℝ) :
    ∑ p : ForrCoord n, applyHnData n ψ p * applyHnData n φ p =
      ∑ p : ForrCoord n, ψ p * φ p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1; funext c
  exact hadamardApply_inner n (fun x => ψ (c, x)) (fun x => φ (c, x))

/-- Controlled-`H_n` gate `|0⟩⟨0| ⊗ H_n + |1⟩⟨1| ⊗ I_n` on `ForrCoord n → ℝ`. -/
noncomputable def applyControlledHn (n : Nat) (ψ : ForrCoord n → ℝ) : ForrCoord n → ℝ
  | (false, y) => hadamardApply n (fun x => ψ (false, x)) y
  | (true, y) => ψ (true, y)

/-- Controlled-`H_n` preserves Euclidean inner products. -/
theorem applyControlledHn_inner (n : Nat) (ψ φ : ForrCoord n → ℝ) :
    ∑ p : ForrCoord n, applyControlledHn n ψ p * applyControlledHn n φ p =
      ∑ p : ForrCoord n, ψ p * φ p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, applyControlledHn]
  congr 1
  exact hadamardApply_inner n (fun x => ψ (false, x)) (fun x => φ (false, x))

/-- Initial `(n + 1)`-qubit computational basis state `|0⟩|0^n⟩`. -/
def zeroKetControl (n : Nat) : ForrCoord n → ℝ
  | (false, x) => zeroKet n x
  | (true, _) => 0

/-- `|0⟩|0^n⟩` has exact unit norm. -/
theorem zeroKetControl_norm_sq (n : Nat) :
    ∑ p : ForrCoord n, zeroKetControl n p ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, zeroKetControl, zeroKet_norm_sq]

/-- **Aaronson–Ambainis / Raz–Tal 1-Query `(n + 1)`-Qubit Quantum Forrelation State:**
Start at `|0⟩|0^n⟩`, apply `H_1 ⊗ H_n`, make **one** phase query `O_{f, g}`, apply
controlled-`H_n` (`|0⟩⟨0| ⊗ H_n + |1⟩⟨1| ⊗ I_n`), and apply final `H_1 ⊗ I_n`. -/
noncomputable def forrelation1QueryState (n : Nat) (fg : ForrCoord n → Bool) :
    ForrCoord n → ℝ :=
  applyH1Control n
    (applyControlledHn n
      (phaseOracleApply fg
        (applyHnData n (applyH1Control n (zeroKetControl n)))))

/-- Acceptance probability of the 1-query quantum Forrelation circuit (measuring `c = false`). -/
noncomputable def forrelation1QueryAcceptProb (n : Nat) (fg : ForrCoord n → Bool) : ℝ :=
  ∑ y : BitVecN n, forrelation1QueryState n fg (false, y) ^ 2

/-- Rejection probability of the 1-query quantum Forrelation circuit (measuring `c = true`). -/
noncomputable def forrelation1QueryRejectProb (n : Nat) (fg : ForrCoord n → Bool) : ℝ :=
  ∑ y : BitVecN n, forrelation1QueryState n fg (true, y) ^ 2

/-- The 1-query quantum Forrelation state has exact unit norm. -/
theorem forrelation1QueryState_norm_sq (n : Nat) (fg : ForrCoord n → Bool) :
    ∑ p : ForrCoord n, forrelation1QueryState n fg p ^ 2 = 1 := by
  unfold forrelation1QueryState
  rw [applyH1Control_norm_sq]
  have h1 : ∀ ψ, ∑ p, applyControlledHn n ψ p ^ 2 = ∑ p, ψ p ^ 2 := fun ψ => by
    simpa only [sq] using applyControlledHn_inner n ψ ψ
  have h2 : ∀ ψ, ∑ p, applyHnData n ψ p ^ 2 = ∑ p, ψ p ^ 2 := fun ψ => by
    simpa only [sq] using applyHnData_inner n ψ ψ
  rw [h1, phaseOracle_norm_sq, h2, applyH1Control_norm_sq, zeroKetControl_norm_sq]

/-- Helper giving the pre-final-`H_1` amplitudes on the two branches of the 1-query circuit. -/
private theorem forrelation1Query_branches (n : Nat) (fg : ForrCoord n → Bool) (y : BitVecN n) :
    let u := hadamardApply n (phaseOracleApply (fun x => fg (false, x))
      (hadamardApply n (zeroKet n)))
    let v := phaseOracleApply (fun x => fg (true, x)) (hadamardApply n (zeroKet n))
    forrelation1QueryState n fg (false, y) = (u y + v y) / 2 ∧
      forrelation1QueryState n fg (true, y) = (u y - v y) / 2 := by
  have hsqrt2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hstep :
      ∀ (c : Bool) (x : BitVecN n),
        applyHnData n (applyH1Control n (zeroKetControl n)) (c, x) =
          (Real.sqrt 2)⁻¹ * hadamardApply n (zeroKet n) x := by
    intro c x
    cases c
    · simp only [applyHnData, applyH1Control, zeroKetControl, add_zero, hadamardApply]
      rw [Finset.mul_sum]; congr 1; funext z; ring
    · simp only [applyHnData, applyH1Control, zeroKetControl, sub_zero, hadamardApply]
      rw [Finset.mul_sum]; congr 1; funext z; ring
  have hfalse :
      applyControlledHn n (phaseOracleApply fg
        (applyHnData n (applyH1Control n (zeroKetControl n)))) (false, y) =
        (Real.sqrt 2)⁻¹ * hadamardApply n (phaseOracleApply (fun x => fg (false, x))
          (hadamardApply n (zeroKet n))) y := by
    simp only [applyControlledHn, phaseOracleApply, hstep, hadamardApply]
    rw [Finset.mul_sum]; congr 1; funext x; ring
  have htrue :
      applyControlledHn n (phaseOracleApply fg
        (applyHnData n (applyH1Control n (zeroKetControl n)))) (true, y) =
        (Real.sqrt 2)⁻¹ * phaseOracleApply (fun x => fg (true, x))
          (hadamardApply n (zeroKet n)) y := by
    simp only [applyControlledHn, phaseOracleApply, hstep]; ring
  constructor
  · unfold forrelation1QueryState
    simp only [applyH1Control, hfalse, htrue]
    calc
      (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * hadamardApply n
            (phaseOracleApply (fun x => fg (false, x)) (hadamardApply n (zeroKet n))) y +
          (Real.sqrt 2)⁻¹ * phaseOracleApply (fun x => fg (true, x))
            (hadamardApply n (zeroKet n)) y)
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (hadamardApply n
            (phaseOracleApply (fun x => fg (false, x)) (hadamardApply n (zeroKet n))) y +
            phaseOracleApply (fun x => fg (true, x)) (hadamardApply n (zeroKet n)) y) := by ring
      _ = _ := by rw [hsqrt2]; ring
  · unfold forrelation1QueryState
    simp only [applyH1Control, hfalse, htrue]
    calc
      (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * hadamardApply n
            (phaseOracleApply (fun x => fg (false, x)) (hadamardApply n (zeroKet n))) y -
          (Real.sqrt 2)⁻¹ * phaseOracleApply (fun x => fg (true, x))
            (hadamardApply n (zeroKet n)) y)
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (hadamardApply n
            (phaseOracleApply (fun x => fg (false, x)) (hadamardApply n (zeroKet n))) y -
            phaseOracleApply (fun x => fg (true, x)) (hadamardApply n (zeroKet n)) y) := by ring
      _ = _ := by rw [hsqrt2]; ring

/-- Inner product between the two branches `u = H_n O_f H_n |0^n⟩` and `v = O_g H_n |0^n⟩`
equals `Φ(f, g)` identically. -/
private theorem branches_inner_eq_forrelation (n : Nat) (fg : ForrCoord n → Bool) :
    ∑ y : BitVecN n,
      hadamardApply n (phaseOracleApply (fun x => fg (false, x)) (hadamardApply n (zeroKet n))) y *
      phaseOracleApply (fun x => fg (true, x)) (hadamardApply n (zeroKet n)) y =
      forrelationSlice n fg := by
  have hpos : (0 : ℝ) ≤ (2 ^ n : ℝ) := by positivity
  unfold forrelationSlice forrelation forrelationReal
  have hz : ∀ z : BitVecN n,
      ∑ x : BitVecN n, hadamard n z x * zeroKet n x = (Real.sqrt (2 ^ n : ℝ))⁻¹ :=
    hadamardApply_zeroKet n
  simp only [hadamardApply, phaseOracleApply]
  simp_rw [hz]
  calc
    ∑ y : BitVecN n,
        (∑ x : BitVecN n, hadamard n y x * (boolSign (fg (false, x)) * (Real.sqrt (2 ^ n : ℝ))⁻¹)) *
        (boolSign (fg (true, y)) * (Real.sqrt (2 ^ n : ℝ))⁻¹)
        = ∑ y : BitVecN n, ∑ x : BitVecN n,
            ((Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹) *
              (boolSign (fg (false, x)) * hadamard n x y * boolSign (fg (true, y))) := by
            congr 1; funext y
            rw [Finset.sum_mul]
            congr 1; funext x
            rw [hadamard_comm n y x]; ring
    _ = (2 ^ n : ℝ)⁻¹ * ∑ x : BitVecN n, ∑ y : BitVecN n,
            boolSign (fg (false, x)) * hadamard n x y * boolSign (fg (true, y)) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            congr 1; funext x; rw [Finset.mul_sum]
            congr 1; funext y
            rw [← mul_inv, Real.mul_self_sqrt hpos]

/-- **Exact 1-Query Quantum Forrelation Acceptance Probability Identity:**
Measuring the control qubit of the 1-query `(n + 1)`-qubit Forrelation circuit accepts with
exact probability `(1 + Φ(f, g)) / 2`. -/
theorem forrelation1QueryAcceptProb_eq (n : Nat) (fg : ForrCoord n → Bool) :
    forrelation1QueryAcceptProb n fg = (1 + forrelationSlice n fg) / 2 := by
  let u := hadamardApply n (phaseOracleApply (fun x => fg (false, x))
    (hadamardApply n (zeroKet n)))
  let v := phaseOracleApply (fun x => fg (true, x)) (hadamardApply n (zeroKet n))
  have hu : ∑ y : BitVecN n, u y ^ 2 = 1 := by
    dsimp only [u]; rw [hadamardApply_norm_sq, phaseOracle_norm_sq, hadamardApply_norm_sq,
      zeroKet_norm_sq]
  have hv : ∑ y : BitVecN n, v y ^ 2 = 1 := by
    dsimp only [v]; rw [phaseOracle_norm_sq, hadamardApply_norm_sq, zeroKet_norm_sq]
  have huv : ∑ y : BitVecN n, u y * v y = forrelationSlice n fg :=
    branches_inner_eq_forrelation n fg
  unfold forrelation1QueryAcceptProb
  have hbr : ∀ y, forrelation1QueryState n fg (false, y) ^ 2 =
      (u y ^ 2 + v y ^ 2 + 2 * (u y * v y)) / 4 := by
    intro y
    rw [(forrelation1Query_branches n fg y).1]; ring
  simp_rw [hbr, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hu, hv, huv]; ring

/-- Exact 1-query rejection probability equals `(1 - Φ(f, g)) / 2`. -/
theorem forrelation1QueryRejectProb_eq (n : Nat) (fg : ForrCoord n → Bool) :
    forrelation1QueryRejectProb n fg = (1 - forrelationSlice n fg) / 2 := by
  let u := hadamardApply n (phaseOracleApply (fun x => fg (false, x))
    (hadamardApply n (zeroKet n)))
  let v := phaseOracleApply (fun x => fg (true, x)) (hadamardApply n (zeroKet n))
  have hu : ∑ y : BitVecN n, u y ^ 2 = 1 := by
    dsimp only [u]; rw [hadamardApply_norm_sq, phaseOracle_norm_sq, hadamardApply_norm_sq,
      zeroKet_norm_sq]
  have hv : ∑ y : BitVecN n, v y ^ 2 = 1 := by
    dsimp only [v]; rw [phaseOracle_norm_sq, hadamardApply_norm_sq, zeroKet_norm_sq]
  have huv : ∑ y : BitVecN n, u y * v y = forrelationSlice n fg :=
    branches_inner_eq_forrelation n fg
  unfold forrelation1QueryRejectProb
  have hbr : ∀ y, forrelation1QueryState n fg (true, y) ^ 2 =
      (u y ^ 2 + v y ^ 2 - 2 * (u y * v y)) / 4 := by
    intro y
    rw [(forrelation1Query_branches n fg y).2]; ring
  simp_rw [hbr, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hu, hv, huv]; ring

/-- Every Boolean pair `(f, g)` satisfies `|Φ(f, g)| ≤ 1`. -/
theorem abs_forrelationSlice_le_one (n : Nat) (fg : ForrCoord n → Bool) :
    |forrelationSlice n fg| ≤ 1 := by
  have h1 : 0 ≤ (1 + forrelationSlice n fg) / 2 := by
    rw [← forrelation1QueryAcceptProb_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ (1 - forrelationSlice n fg) / 2 := by
    rw [← forrelation1QueryRejectProb_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_le]; constructor <;> linarith

/-- Every pair `f, g : BitVecN n → Bool` satisfies `|Φ(f, g)| ≤ 1`. -/
theorem abs_forrelation_le_one (n : Nat) (f g : BitVecN n → Bool) :
    |forrelation n f g| ≤ 1 := by
  let fg : ForrCoord n → Bool := fun p => if p.1 then g p.2 else f p.2
  exact abs_forrelationSlice_le_one n fg

/-- Explicit concrete slice for `n ≥ 2` with exact Forrelation `0`:
`f(x) = x_0 ∧ x_1` and `g(y) = (y = 0^n)`. -/
def zeroForrSlice (n : Nat) (hn : 2 ≤ n) : ForrCoord n → Bool
  | (false, x) => x ⟨0, by omega⟩ && x ⟨1, by omega⟩
  | (true, y) => decide (y = zeroBitVec n)

/-- The concrete witness `zeroForrSlice n hn` has exact Forrelation `0` for every `n ≥ 2`. -/
theorem forrelationSlice_zeroForrSlice (n : Nat) (hn : 2 ≤ n) :
    forrelationSlice n (zeroForrSlice n hn) = 0 := by
  let e0 : BitVecN n := fun i => decide (i.1 = 0)
  let e1 : BitVecN n := fun i => decide (i.1 = 1)
  let e01 : BitVecN n := bitXor e0 e1
  have h01_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have hf_expand : ∀ x : BitVecN n,
      boolSign (zeroForrSlice n hn (false, x)) =
        (chiSign (zeroBitVec n) x + chiSign e0 x + chiSign e1 x - chiSign e01 x) / 2 := by
    intro x
    have hchi_e0 : chiSign e0 x = boolSign (x ⟨0, by omega⟩) := by
      unfold chiSign
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · cases x ⟨0, by omega⟩ <;> simp [e0, boolSign]
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        simp [e0, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hchi_e1 : chiSign e1 x = boolSign (x ⟨1, by omega⟩) := by
      unfold chiSign
      rw [Finset.prod_eq_single ⟨1, by omega⟩]
      · cases x ⟨1, by omega⟩ <;> simp [e1, boolSign]
      · intro i _ hi
        have hne : i.1 ≠ 1 := fun h1 => hi (Fin.ext h1)
        simp [e1, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hchi_e01 : chiSign e01 x = boolSign (x ⟨0, by omega⟩) * boolSign (x ⟨1, by omega⟩) := by
      rw [show e01 = bitXor e0 e1 from rfl, chiSign_bitXor_left, hchi_e0, hchi_e1]
    rw [chiSign_zero_left, hchi_e0, hchi_e1, hchi_e01]
    simp only [zeroForrSlice]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> norm_num [boolSign]
  have hsum_y : ∀ y : BitVecN n,
      ∑ x : BitVecN n, boolSign (zeroForrSlice n hn (false, x)) * chiSign x y =
        ((if y = zeroBitVec n then (2 ^ n : ℝ) else 0) +
         (if y = e0 then (2 ^ n : ℝ) else 0) +
         (if y = e1 then (2 ^ n : ℝ) else 0) -
         (if y = e01 then (2 ^ n : ℝ) else 0)) / 2 := by
    intro y
    have hterm : ∀ x : BitVecN n,
        boolSign (zeroForrSlice n hn (false, x)) * chiSign x y =
          (chiSign (bitXor (zeroBitVec n) y) x + chiSign (bitXor e0 y) x +
            chiSign (bitXor e1 y) x - chiSign (bitXor e01 y) x) / 2 := by
      intro x
      rw [hf_expand x, chiSign_bitXor_left (zeroBitVec n) y x, chiSign_bitXor_left e0 y x,
        chiSign_bitXor_left e1 y x, chiSign_bitXor_left e01 y x, chiSign_comm y x]
      ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_chiSign]
    have hiff : ∀ a : BitVecN n, (bitXor a y = zeroBitVec n) ↔ y = a := fun a => by
      rw [bitXor_eq_zero_iff, eq_comm]
    simp only [hiff]
  have he0_ne : e0 ≠ zeroBitVec n := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp [e0, zeroBitVec] at this
  have he1_ne : e1 ≠ zeroBitVec n := by
    intro h; have := congrFun h ⟨1, by omega⟩; simp [e1, zeroBitVec] at this
  have he01_ne : e01 ≠ zeroBitVec n := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp [e01, bitXor, e0, e1, zeroBitVec] at this
  unfold forrelationSlice forrelation forrelationReal
  have hrewrite :
      ∑ x : BitVecN n, ∑ y : BitVecN n,
        boolSign (zeroForrSlice n hn (false, x)) * hadamard n x y *
          boolSign (zeroForrSlice n hn (true, y)) =
        (Real.sqrt (2 ^ n : ℝ))⁻¹ *
          ∑ y : BitVecN n,
            (∑ x : BitVecN n, boolSign (zeroForrSlice n hn (false, x)) * chiSign x y) *
              boolSign (zeroForrSlice n hn (true, y)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    congr 1; funext y
    rw [Finset.sum_mul, Finset.mul_sum]
    congr 1; funext x; unfold hadamard; ring
  rw [hrewrite]
  have hinner :
      ∑ y : BitVecN n,
        (∑ x : BitVecN n, boolSign (zeroForrSlice n hn (false, x)) * chiSign x y) *
          boolSign (zeroForrSlice n hn (true, y)) = 0 := by
    simp_rw [hsum_y]
    have hsplit : ∀ y : BitVecN n,
        ((if y = zeroBitVec n then (2 ^ n : ℝ) else 0) +
         (if y = e0 then (2 ^ n : ℝ) else 0) +
         (if y = e1 then (2 ^ n : ℝ) else 0) -
         (if y = e01 then (2 ^ n : ℝ) else 0)) / 2 *
          boolSign (zeroForrSlice n hn (true, y)) =
        ((if y = zeroBitVec n then (2 ^ n : ℝ) * boolSign (zeroForrSlice n hn (true, y)) else 0) +
         (if y = e0 then (2 ^ n : ℝ) * boolSign (zeroForrSlice n hn (true, y)) else 0) +
         (if y = e1 then (2 ^ n : ℝ) * boolSign (zeroForrSlice n hn (true, y)) else 0) -
         (if y = e01 then (2 ^ n : ℝ) * boolSign (zeroForrSlice n hn (true, y)) else 0)) / 2 := by
      intro y; split_ifs <;> ring
    simp_rw [hsplit]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zeroForrSlice, decide_true,
      he0_ne, he1_ne, he01_ne, decide_false, boolSign]
    norm_num
  rw [hinner, mul_zero, mul_zero]

/-- Exact uniform expectation over a nonempty finite type `α`. -/
noncomputable def uniformExpect {α : Type} [Fintype α] (F : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a : α, F a

/-- Uniform expectation of a constant `c` on a nonempty finite type equals `c`. -/
theorem uniformExpect_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformExpect (fun _ : α => c) = c := by
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformExpect, hpos]

/-- Uniform expectation is linear: preserves addition. -/
theorem uniformExpect_add {α : Type} [Fintype α] (F G : α → ℝ) :
    uniformExpect (fun a => F a + G a) = uniformExpect F + uniformExpect G := by
  simp [uniformExpect, Finset.sum_add_distrib, mul_add]

/-- Uniform expectation is linear: preserves subtraction. -/
theorem uniformExpect_sub {α : Type} [Fintype α] (F G : α → ℝ) :
    uniformExpect (fun a => F a - G a) = uniformExpect F - uniformExpect G := by
  simp [uniformExpect, Finset.sum_sub_distrib, mul_sub]

/-- Uniform expectation is linear: pulls out scalar multiples. -/
theorem uniformExpect_mul_const {α : Type} [Fintype α] (c : ℝ) (F : α → ℝ) :
    uniformExpect (fun a => c * F a) = c * uniformExpect F := by
  simp only [uniformExpect, ← Finset.mul_sum]; ring

/-- Uniform expectation preserves pointwise inequalities. -/
theorem uniformExpect_mono {α : Type} [Fintype α] {F G : α → ℝ} (h : ∀ a, F a ≤ G a) :
    uniformExpect F ≤ uniformExpect G := by
  unfold uniformExpect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) (by positivity)

/-- Triangle inequality for `uniformExpect`. -/
theorem abs_uniformExpect_le {α : Type} [Fintype α] (F : α → ℝ) :
    |uniformExpect F| ≤ uniformExpect (fun a => |F a|) := by
  unfold uniformExpect
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Uniform expectation of a single coordinate sign `boolSign (f x)` vanishes. -/
theorem uniformExpect_coord_sign {α : Type} [Fintype α] [DecidableEq α] (x : α) :
    uniformExpect (fun f : α → Bool => boolSign (f x)) = 0 := by
  have hsum : ∑ f : α → Bool, boolSign (f x) = 0 := by
    have hprod : ∑ f : α → Bool, ∏ a : α, (if a = x then boolSign (f a) else 1) =
        ∏ a : α, ∑ b : Bool, (if a = x then boolSign b else 1) :=
      (Fintype.prod_sum (fun (a : α) (b : Bool) => if a = x then boolSign b else 1)).symm
    have hlhs : ∑ f : α → Bool, boolSign (f x) =
        ∑ f : α → Bool, ∏ a : α, (if a = x then boolSign (f a) else 1) := by
      congr 1; funext f; simp
    rw [hlhs, hprod]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simp [boolSign]
  simp [uniformExpect, hsum]

/-- Uniform expectation of a product of two coordinate signs is the Kronecker delta `δ_{x, y}`. -/
theorem uniformExpect_coord_sign_mul {α : Type} [Fintype α] [DecidableEq α] (x y : α) :
    uniformExpect (fun f : α → Bool => boolSign (f x) * boolSign (f y)) =
      if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp [uniformExpect_const]
  · rw [ite_eq_right hxy]
    have hsum : ∑ f : α → Bool, boolSign (f x) * boolSign (f y) = 0 := by
      have hprod :
          ∑ f : α → Bool, ∏ a : α, (if a = x ∨ a = y then boolSign (f a) else 1) =
            ∏ a : α, ∑ b : Bool, (if a = x ∨ a = y then boolSign b else 1) :=
        (Fintype.prod_sum
          (fun (a : α) (b : Bool) => if a = x ∨ a = y then boolSign b else 1)).symm
      have hlhs :
          ∑ f : α → Bool, boolSign (f x) * boolSign (f y) =
            ∑ f : α → Bool, ∏ a : α, (if a = x ∨ a = y then boolSign (f a) else 1) := by
        congr 1; funext f
        have hpair : (Finset.univ : Finset α).filter (fun a => a = x ∨ a = y) = {x, y} := by
          ext a; simp
        rw [← Finset.prod_filter, hpair, Finset.prod_pair hxy]
      rw [hlhs, hprod]
      apply Finset.prod_eq_zero (Finset.mem_univ x)
      simp [boolSign]
    simp [uniformExpect, hsum]

/-- Uniform expectation of a product of four coordinate signs over `ForrCoord n`:
for `x, x', y, y' : BitVecN n`, `𝔼[f(x) g(y) f(x') g(y')] = δ_{x, x'} δ_{y, y'}`. -/
theorem uniformExpect_four_signs {n : Nat} (x x' y y' : BitVecN n) :
    uniformExpect (fun fg : ForrCoord n → Bool =>
      boolSign (fg (false, x)) * boolSign (fg (true, y)) *
        boolSign (fg (false, x')) * boolSign (fg (true, y'))) =
      (if x = x' then 1 else 0) * (if y = y' then 1 else 0) := by
  by_cases hx : x = x'
  · subst hx
    by_cases hy : y = y'
    · subst hy
      have h1 : ∀ fg : ForrCoord n → Bool,
          boolSign (fg (false, x)) * boolSign (fg (true, y)) *
            boolSign (fg (false, x)) * boolSign (fg (true, y)) = 1 := by
        intro fg
        calc
          boolSign (fg (false, x)) * boolSign (fg (true, y)) *
              boolSign (fg (false, x)) * boolSign (fg (true, y))
              = (boolSign (fg (false, x)) * boolSign (fg (false, x))) *
                (boolSign (fg (true, y)) * boolSign (fg (true, y))) := by ring
          _ = 1 := by simp
      simp [h1, uniformExpect_const]
    · simp only [↓reduceIte, hy, mul_zero]
      have h1 : ∀ fg : ForrCoord n → Bool,
          boolSign (fg (false, x)) * boolSign (fg (true, y)) *
            boolSign (fg (false, x)) * boolSign (fg (true, y')) =
            boolSign (fg (true, y)) * boolSign (fg (true, y')) := by
        intro fg
        calc
          boolSign (fg (false, x)) * boolSign (fg (true, y)) *
              boolSign (fg (false, x)) * boolSign (fg (true, y'))
              = (boolSign (fg (false, x)) * boolSign (fg (false, x))) *
                (boolSign (fg (true, y)) * boolSign (fg (true, y'))) := by ring
          _ = boolSign (fg (true, y)) * boolSign (fg (true, y')) := by simp
      simp_rw [h1]
      have hne : ((true, y) : ForrCoord n) ≠ (true, y') := fun h => hy (Prod.mk.inj h).2
      rw [uniformExpect_coord_sign_mul, ite_eq_right hne]
  · simp only [hx, ↓reduceIte, zero_mul]
    by_cases hy : y = y'
    · subst hy
      have h1 : ∀ fg : ForrCoord n → Bool,
          boolSign (fg (false, x)) * boolSign (fg (true, y)) *
            boolSign (fg (false, x')) * boolSign (fg (true, y)) =
            boolSign (fg (false, x)) * boolSign (fg (false, x')) := by
        intro fg
        calc
          boolSign (fg (false, x)) * boolSign (fg (true, y)) *
              boolSign (fg (false, x')) * boolSign (fg (true, y))
              = (boolSign (fg (true, y)) * boolSign (fg (true, y))) *
                (boolSign (fg (false, x)) * boolSign (fg (false, x'))) := by ring
          _ = boolSign (fg (false, x)) * boolSign (fg (false, x')) := by simp
      simp_rw [h1]
      have hne : ((false, x) : ForrCoord n) ≠ (false, x') := fun h => hx (Prod.mk.inj h).2
      rw [uniformExpect_coord_sign_mul, ite_eq_right hne]
    · -- All four coordinates `(false, x), (false, x'), (true, y), (true, y')` are distinct.
      let S : Finset (ForrCoord n) := {(false, x), (false, x'), (true, y), (true, y')}
      have hne1 : ((false, x) : ForrCoord n) ≠ (false, x') := fun h => hx (Prod.mk.inj h).2
      have hne2 : ((true, y) : ForrCoord n) ≠ (true, y') := fun h => hy (Prod.mk.inj h).2
      have hsum :
          ∑ fg : ForrCoord n → Bool,
            boolSign (fg (false, x)) * boolSign (fg (true, y)) *
              boolSign (fg (false, x')) * boolSign (fg (true, y')) = 0 := by
        have hprod :
            ∑ fg : ForrCoord n → Bool, ∏ a : ForrCoord n,
                (if a ∈ S then boolSign (fg a) else 1) =
              ∏ a : ForrCoord n, ∑ b : Bool, (if a ∈ S then boolSign b else 1) :=
          (Fintype.prod_sum
            (fun (a : ForrCoord n) (b : Bool) => if a ∈ S then boolSign b else 1)).symm
        have hlhs :
            ∑ fg : ForrCoord n → Bool,
              boolSign (fg (false, x)) * boolSign (fg (true, y)) *
                boolSign (fg (false, x')) * boolSign (fg (true, y')) =
              ∑ fg : ForrCoord n → Bool, ∏ a : ForrCoord n,
                (if a ∈ S then boolSign (fg a) else 1) := by
          congr 1; funext fg
          rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          have h1 : ((false, x) : ForrCoord n) ∉ ({(false, x'), (true, y), (true, y')} :
              Finset (ForrCoord n)) := by simp [hne1]
          have h2 : ((false, x') : ForrCoord n) ∉ ({(true, y), (true, y')} :
              Finset (ForrCoord n)) := by simp
          have h3 : ((true, y) : ForrCoord n) ∉ ({(true, y')} :
              Finset (ForrCoord n)) := by simp [hne2]
          dsimp only [S]
          rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
            Finset.prod_singleton]
          ring
        rw [hlhs, hprod]
        apply Finset.prod_eq_zero (Finset.mem_univ ((false, x) : ForrCoord n))
        have hmem : ((false, x) : ForrCoord n) ∈ S := by simp [S]
        simp [hmem, boolSign]
      simp [uniformExpect, hsum]

/-- **Exact Uniform Mean of Forrelation:** `𝔼_U[Φ(f, g)] = 0`. -/
theorem uniform_expect_forrelation_eq_zero (n : Nat) :
    uniformExpect (forrelationSlice n) = 0 := by
  unfold forrelationSlice forrelation forrelationReal uniformExpect
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hzero : ∑ x : BitVecN n, ∑ fg : ForrCoord n → Bool, ∑ y : BitVecN n,
      boolSign (fg (false, x)) * hadamard n x y * boolSign (fg (true, y)) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro y _
    have hfactor :
        ∑ fg : ForrCoord n → Bool,
          boolSign (fg (false, x)) * hadamard n x y * boolSign (fg (true, y)) =
          hadamard n x y * ∑ fg : ForrCoord n → Bool,
            boolSign (fg (false, x)) * boolSign (fg (true, y)) := by
      rw [Finset.mul_sum]; congr 1; funext fg; ring
    rw [hfactor]
    have hne : ((false, x) : ForrCoord n) ≠ (true, y) := by simp
    have hu := uniformExpect_coord_sign_mul (α := ForrCoord n) (false, x) (true, y)
    rw [ite_eq_right hne, uniformExpect] at hu
    have hcard : ((Fintype.card (ForrCoord n → Bool) : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hs : ∑ fg : ForrCoord n → Bool,
        boolSign (fg (false, x)) * boolSign (fg (true, y)) = 0 :=
      (mul_eq_zero.mp hu).resolve_left hcard
    rw [hs, mul_zero]
  rw [hzero, mul_zero, mul_zero]

/-- **Exact Uniform Second Moment of Forrelation:** `𝔼_U[Φ(f, g)²] = 1 / 2^n`. -/
theorem uniform_expect_forrelation_sq (n : Nat) :
    uniformExpect (fun fg => forrelationSlice n fg ^ 2) = (2 ^ n : ℝ)⁻¹ := by
  have hNpos : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hexpand : ∀ fg : ForrCoord n → Bool,
      forrelationSlice n fg ^ 2 =
        ((2 ^ n : ℝ)⁻¹) ^ 2 *
          ∑ x : BitVecN n, ∑ y : BitVecN n, ∑ x' : BitVecN n, ∑ y' : BitVecN n,
            (hadamard n x y * hadamard n x' y') *
              (boolSign (fg (false, x)) * boolSign (fg (true, y)) *
                boolSign (fg (false, x')) * boolSign (fg (true, y'))) := by
    intro fg
    unfold forrelationSlice forrelation forrelationReal
    rw [mul_pow, sq (∑ x, _)]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    congr 1; funext x; congr 1; funext y; congr 1; funext x'; congr 1; funext y'
    ring
  simp_rw [hexpand]
  rw [uniformExpect_mul_const]
  have hswap :
      uniformExpect (fun fg : ForrCoord n → Bool =>
        ∑ x : BitVecN n, ∑ y : BitVecN n, ∑ x' : BitVecN n, ∑ y' : BitVecN n,
          (hadamard n x y * hadamard n x' y') *
            (boolSign (fg (false, x)) * boolSign (fg (true, y)) *
              boolSign (fg (false, x')) * boolSign (fg (true, y')))) =
        ∑ x : BitVecN n, ∑ y : BitVecN n, ∑ x' : BitVecN n, ∑ y' : BitVecN n,
          (hadamard n x y * hadamard n x' y') *
            uniformExpect (fun fg : ForrCoord n → Bool =>
              boolSign (fg (false, x)) * boolSign (fg (true, y)) *
                boolSign (fg (false, x')) * boolSign (fg (true, y'))) := by
    unfold uniformExpect
    rw [Finset.sum_comm, Finset.mul_sum]
    congr 1; funext x
    rw [Finset.sum_comm, Finset.mul_sum]
    congr 1; funext y
    rw [Finset.sum_comm, Finset.mul_sum]
    congr 1; funext x'
    rw [Finset.sum_comm, Finset.mul_sum]
    congr 1; funext y'
    rw [← Finset.mul_sum]
    ring
  rw [hswap]
  simp_rw [uniformExpect_four_signs]
  have hdiag :
      ∑ x : BitVecN n, ∑ y : BitVecN n, ∑ x' : BitVecN n, ∑ y' : BitVecN n,
        (hadamard n x y * hadamard n x' y') *
          ((if x = x' then (1 : ℝ) else 0) * (if y = y' then (1 : ℝ) else 0)) =
        (2 ^ n : ℝ) := by
    have hstep : ∀ x y : BitVecN n,
        ∑ x' : BitVecN n, ∑ y' : BitVecN n,
          (hadamard n x y * hadamard n x' y') *
            ((if x = x' then (1 : ℝ) else 0) * (if y = y' then (1 : ℝ) else 0)) =
          hadamard n x y ^ 2 := by
      intro x y
      simp [sq]
    simp_rw [hstep, hadamard_sq]
    simp [card_bitVecN, hNpos]
  rw [hdiag]
  field_simp [hNpos]

/-- On uniform `(f, g)`, the 1-query quantum Forrelation circuit accepts with probability `1 / 2`. -/
theorem uniform_forrelation1Query_expect (n : Nat) :
    uniformExpect (forrelation1QueryAcceptProb n) = 1 / 2 := by
  have hrew : (forrelation1QueryAcceptProb n) =
      fun fg => (1 / 2 : ℝ) + (1 / 2 : ℝ) * forrelationSlice n fg := by
    funext fg; rw [forrelation1QueryAcceptProb_eq]; ring
  rw [hrew, uniformExpect_add, uniformExpect_const, uniformExpect_mul_const,
    uniform_expect_forrelation_eq_zero]
  ring

/-! ## Section 3: Finite Orthogonal Quantum Query Circuits & Parallel Amplification -/

/-- A linear real-orthogonal operator `U` on a finite amplitude space `α → ℝ`. -/
structure OrthogonalOp (α : Type) [Fintype α] where
  -- Action on state vectors.
  apply : (α → ℝ) → (α → ℝ)
  -- Preservation of squared Euclidean norm.
  norm_sq_eq : ∀ ψ : α → ℝ, ∑ a : α, apply ψ a ^ 2 = ∑ a : α, ψ a ^ 2

/-- Finite real-orthogonal quantum query algorithm over a basis `α` with `numQubits` qubits,
`numQueries` oracle queries, and `gateCount` elementary gates. -/
structure QuantumQueryAlg (α : Type) [Fintype α] where
  -- Number of qubits (`|α| = 2^numQubits`).
  numQubits : Nat
  -- Basis cardinality equals `2^numQubits`.
  card_eq : Fintype.card α = 2 ^ numQubits
  -- Number of oracle phase queries.
  numQueries : Nat
  -- Elementary 1- and 2-qubit gate count.
  gateCount : Nat
  -- Initial normalized basis state.
  initState : α → ℝ
  -- Unit norm of initial state.
  init_norm_sq : ∑ a : α, initState a ^ 2 = 1
  -- Oracle-independent orthogonal layers (`numQueries + 1` layers).
  layer : Fin (numQueries + 1) → OrthogonalOp α
  -- Query word addressed by basis state `a` during query round `r`.
  queryWord : Fin numQueries → α → List Bool
  -- Acceptance predicate on computational-basis measurement outcomes.
  accept : α → Bool

/-- Run a `QuantumQueryAlg` through `k` query rounds (starting after layer `0`) relative to
oracle `A : List Bool → Bool`. -/
def runQuantumRounds {α : Type} [Fintype α] (alg : QuantumQueryAlg α) (A : List Bool → Bool) :
    (k : Nat) → k ≤ alg.numQueries → (α → ℝ)
  | 0, _ => (alg.layer ⟨0, Nat.zero_lt_succ _⟩).apply alg.initState
  | k + 1, hk =>
      let prev := runQuantumRounds alg A k (Nat.le_of_succ_le hk)
      let queried := phaseOracleApply (fun a => A (alg.queryWord ⟨k, hk⟩ a)) prev
      (alg.layer ⟨k + 1, Nat.succ_lt_succ hk⟩).apply queried

/-- Final quantum state vector of `alg` on oracle `A`. -/
def finalQuantumState {α : Type} [Fintype α] (alg : QuantumQueryAlg α) (A : List Bool → Bool) :
    α → ℝ :=
  runQuantumRounds alg A alg.numQueries (Nat.le_refl _)

/-- Final state of any `QuantumQueryAlg` has exact unit norm. -/
theorem finalQuantumState_norm_sq {α : Type} [Fintype α] (alg : QuantumQueryAlg α)
    (A : List Bool → Bool) :
    ∑ a : α, finalQuantumState alg A a ^ 2 = 1 := by
  have haux : ∀ (k : Nat) (hk : k ≤ alg.numQueries),
      ∑ a : α, runQuantumRounds alg A k hk a ^ 2 = 1 := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [runQuantumRounds]
        rw [(alg.layer _).norm_sq_eq, alg.init_norm_sq]
    | succ k ih =>
        intro hk
        simp only [runQuantumRounds]
        rw [(alg.layer _).norm_sq_eq, phaseOracle_norm_sq, ih (Nat.le_of_succ_le hk)]
  exact haux alg.numQueries (Nat.le_refl _)

/-- Acceptance probability of `alg` on oracle `A` under computational-basis measurement. -/
def algAcceptProb {α : Type} [Fintype α] (alg : QuantumQueryAlg α) (A : List Bool → Bool) : ℝ :=
  ∑ a : α, if alg.accept a then finalQuantumState alg A a ^ 2 else 0

/-- Every `QuantumQueryAlg` has acceptance probability in `[0, 1]`. -/
theorem algAcceptProb_bounds {α : Type} [Fintype α] (alg : QuantumQueryAlg α)
    (A : List Bool → Bool) :
    0 ≤ algAcceptProb alg A ∧ algAcceptProb alg A ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
  · calc
      algAcceptProb alg A ≤ ∑ a : α, finalQuantumState alg A a ^ 2 :=
        Finset.sum_le_sum fun a _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      _ = 1 := finalQuantumState_norm_sq alg A

/-- Encode a `ForrCoord n` pair `(c, x)` as a binary query word of exact length `n + 1`. -/
def forrQueryWord (n : Nat) (p : ForrCoord n) : List Bool :=
  p.1 :: List.ofFn p.2

/-- Exact length of `forrQueryWord n p`. -/
@[simp] theorem forrQueryWord_length (n : Nat) (p : ForrCoord n) :
    (forrQueryWord n p).length = n + 1 := by
  simp [forrQueryWord]

/-- Extract the `n`-th Forrelation slice `ForrCoord n → Bool` from an arbitrary oracle
`A : List Bool → Bool`. -/
def oracleSlice (A : List Bool → Bool) (n : Nat) : ForrCoord n → Bool :=
  fun p => A (forrQueryWord n p)

/-- The concrete 1-query `(n + 1)`-qubit Forrelation `QuantumQueryAlg` (`2n + 2` elementary
1- and 2-qubit gates, `1` oracle query). -/
noncomputable def forrelation1QueryAlg (n : Nat) : QuantumQueryAlg (ForrCoord n) where
  numQubits := n + 1
  card_eq := by rw [card_forrCoord, pow_succ']
  numQueries := 1
  gateCount := 2 * n + 2
  initState := zeroKetControl n
  init_norm_sq := zeroKetControl_norm_sq n
  layer := fun r =>
    if r.1 = 0 then
      ⟨fun ψ => applyHnData n (applyH1Control n ψ), fun ψ => by
        have h1 : ∀ φ, ∑ p, applyHnData n φ p ^ 2 = ∑ p, φ p ^ 2 := fun φ => by
          simpa only [sq] using applyHnData_inner n φ φ
        rw [h1, applyH1Control_norm_sq]⟩
    else
      ⟨fun ψ => applyH1Control n (applyControlledHn n ψ), fun ψ => by
        have h1 : ∀ φ, ∑ p, applyControlledHn n φ p ^ 2 = ∑ p, φ p ^ 2 := fun φ => by
          simpa only [sq] using applyControlledHn_inner n φ φ
        rw [applyH1Control_norm_sq, h1]⟩
  queryWord := fun _ p => forrQueryWord n p
  accept := fun p => !p.1

/-- `forrelation1QueryAlg n` produces the exact 1-query quantum Forrelation acceptance
probability `(1 + Φ(oracleSlice A n)) / 2`. -/
theorem forrelation1QueryAlg_acceptProb (n : Nat) (A : List Bool → Bool) :
    algAcceptProb (forrelation1QueryAlg n) A = (1 + forrelationSlice n (oracleSlice A n)) / 2 := by
  have hst : finalQuantumState (forrelation1QueryAlg n) A =
      forrelation1QueryState n (oracleSlice A n) := by
    funext p
    simp only [finalQuantumState, runQuantumRounds, forrelation1QueryAlg, forrelation1QueryState,
      oracleSlice, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
    rfl
  unfold algAcceptProb
  rw [hst, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, forrelation1QueryAlg, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add]
  exact forrelation1QueryAcceptProb_eq n (oracleSlice A n)

/-- Direct tensor-product `R`-copy state vector `v ↦ ∏ r, ψ (v r)`. -/
def tensorState {α : Type} (R : Nat) (ψ : α → ℝ) (v : Fin R → α) : ℝ :=
  ∏ r : Fin R, ψ (v r)

/-- Squared norm of a tensor-product state is the product of squared norms. -/
theorem tensorState_norm_sq {α : Type} [Fintype α] (R : Nat) (ψ : α → ℝ)
    (hψ : ∑ a : α, ψ a ^ 2 = 1) :
    ∑ v : Fin R → α, tensorState R ψ v ^ 2 = 1 := by
  have h1 : ∀ v : Fin R → α, tensorState R ψ v ^ 2 = ∏ r : Fin R, ψ (v r) ^ 2 := by
    intro v; simp [tensorState, Finset.prod_pow]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (a : α) => ψ a ^ 2)]
  simp [hψ]

/-- Linear tensor-product action of a single-register matrix `M` on `Fin R → α → ℝ` via
applying `M` to register `j` alone (each register update is an exact orthogonal operator). -/
def applyOnRegister {α : Type} [Fintype α] [DecidableEq α] (R : Nat) (j : Fin R)
    (U : OrthogonalOp α) (Ψ : (Fin R → α) → ℝ) (v : Fin R → α) : ℝ :=
  U.apply (fun a => Ψ (Function.update v j a)) (v j)

/-- Applying an orthogonal operator `U` to a single register `j` preserves total squared norm
on `Fin R → α`. -/
theorem applyOnRegister_norm_sq {α : Type} [Fintype α] [DecidableEq α] (R : Nat) (j : Fin R)
    (U : OrthogonalOp α) (Ψ : (Fin R → α) → ℝ) :
    ∑ v : Fin R → α, applyOnRegister R j U Ψ v ^ 2 = ∑ v : Fin R → α, Ψ v ^ 2 := by
  let e : (Fin R → α) ≃ (α × ({k : Fin R // k ≠ j} → α)) :=
    { toFun := fun v => (v j, fun k => v k.1)
      invFun := fun p k => if h : k = j then p.1 else p.2 ⟨k, h⟩
      left_inv := fun v => by funext k; dsimp only; split_ifs with h; exact h ▸ rfl; rfl
      right_inv := fun p => by
        ext
        · simp
        · rename_i k; simp [k.2] }
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  congr 1; funext rest
  have hupd : ∀ a : α, Function.update (e.symm (a, rest)) j = fun b => e.symm (b, rest) := by
    intro a; funext b k
    simp only [Function.update, e, Equiv.coe_fn_symm_mk]
    split_ifs with h1
    · subst h1; rfl
    · rfl
  have hval : ∀ a : α, e.symm (a, rest) j = a := fun a => by simp [e]
  have hstep : ∀ a : α,
      applyOnRegister R j U Ψ (e.symm (a, rest)) =
        U.apply (fun b => Ψ (e.symm (b, rest))) a := by
    intro a; unfold applyOnRegister; rw [hval, hupd]
  simp_rw [hstep]
  exact U.norm_sq_eq _

/-- Composition of `R` sequential register updates applies `U` to every register of a product
state. -/
def applyAllRegisters {α : Type} [Fintype α] [DecidableEq α] (R : Nat)
    (U : OrthogonalOp α) : Nat → ((Fin R → α) → ℝ) → ((Fin R → α) → ℝ)
  | 0, Ψ => Ψ
  | k + 1, Ψ =>
      if hk : k < R then
        applyOnRegister R ⟨k, hk⟩ U (applyAllRegisters R U k Ψ)
      else
        applyAllRegisters R U k Ψ

/-- `applyAllRegisters` preserves squared norm on `Fin R → α`. -/
theorem applyAllRegisters_norm_sq {α : Type} [Fintype α] [DecidableEq α] (R : Nat)
    (U : OrthogonalOp α) :
    ∀ k (Ψ : (Fin R → α) → ℝ),
      ∑ v : Fin R → α, applyAllRegisters R U k Ψ v ^ 2 = ∑ v : Fin R → α, Ψ v ^ 2
  | 0, _ => rfl
  | k + 1, Ψ => by
      simp only [applyAllRegisters]
      split_ifs with hk
      · rw [applyOnRegister_norm_sq, applyAllRegisters_norm_sq R U k Ψ]
      · exact applyAllRegisters_norm_sq R U k Ψ

/-- `applyOnRegister` acts cleanly on product states when `U` is homogeneous (`U(c · ψ) = c · U(ψ)`). -/
theorem applyOnRegister_prod {α : Type} [Fintype α] [DecidableEq α] (R : Nat) (j : Fin R)
    (U : OrthogonalOp α) (hscale : ∀ (c : ℝ) (ψ : α → ℝ) (a : α),
      U.apply (fun x => c * ψ x) a = c * U.apply ψ a)
    (f : Fin R → α → ℝ) (v : Fin R → α) :
    applyOnRegister R j U (fun w => ∏ r : Fin R, f r (w r)) v =
      ∏ r : Fin R, (if r = j then U.apply (f j) (v j) else f r (v r)) := by
  unfold applyOnRegister
  have hfn : (fun a => ∏ r : Fin R, f r (Function.update v j a r)) =
      fun a => (∏ r ∈ Finset.univ.erase j, f r (v r)) * f j a := by
    funext a
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro r hr
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    · simp
  rw [hfn, hscale, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro r hr
    rw [ite_eq_right (Finset.ne_of_mem_erase hr)]

/-- `applyAllRegisters R U R` transforms a product state `∏ r, ψ (v r)` into
`∏ r, U.apply ψ (v r)` for any scalar-homogeneous orthogonal operator `U`. -/
theorem applyAllRegisters_tensorState {α : Type} [Fintype α] [DecidableEq α] (R : Nat)
    (U : OrthogonalOp α) (hscale : ∀ (c : ℝ) (ψ : α → ℝ) (a : α),
      U.apply (fun x => c * ψ x) a = c * U.apply ψ a)
    (ψ : α → ℝ) :
    applyAllRegisters R U R (tensorState R ψ) = tensorState R (U.apply ψ) := by
  have haux : ∀ k (hk : k ≤ R) (v : Fin R → α),
      applyAllRegisters R U k (tensorState R ψ) v =
        ∏ r : Fin R, if r.1 < k then U.apply ψ (v r) else ψ (v r) := by
    intro k
    induction k with
    | zero =>
        intro _ v; simp [applyAllRegisters, tensorState]
    | succ k ih =>
        intro hk v
        have hlt : k < R := hk
        simp only [applyAllRegisters, hlt, ↓reduceDIte]
        let f : Fin R → α → ℝ := fun r => if r.1 < k then U.apply ψ else ψ
        have hfun : applyAllRegisters R U k (tensorState R ψ) =
            fun w => ∏ r : Fin R, f r (w r) := by
          funext w
          rw [ih (Nat.le_of_succ_le hk) w]
          apply Finset.prod_congr rfl; intro r _; dsimp only [f]; split_ifs <;> rfl
        rw [hfun, applyOnRegister_prod R ⟨k, hlt⟩ U hscale f v]
        apply Finset.prod_congr rfl
        intro r _
        by_cases heq : r = ⟨k, hlt⟩
        · subst heq
          simp [f, Nat.lt_irrefl]
        · have hne : r.1 ≠ k := fun h => heq (Fin.ext h)
          rw [ite_eq_right heq]
          have hiff : (r.1 < k + 1) ↔ (r.1 < k) := by omega
          simp only [f, hiff]; split_ifs <;> rfl
  funext v
  rw [haux R (Nat.le_refl R) v]
  unfold tensorState
  apply Finset.prod_congr rfl
  intro r _
  simp [r.isLt]

/-- Parallel `R`-copy amplified Forrelation `QuantumQueryAlg` on `R * (n + 1)` qubits,
making `R` phase queries (one per register) and using `R * (2n + 2)` elementary gates,
accepting iff at least `thresh` of the `R` control qubits measure `false`. -/
noncomputable def amplifiedForrelationAlg (n R thresh : Nat) :
    QuantumQueryAlg (Fin R → ForrCoord n) where
  numQubits := R * (n + 1)
  card_eq := by
    simp only [Fintype.card_fun, card_forrCoord, Fintype.card_fin]
    rw [← pow_succ', ← pow_mul, mul_comm]
  numQueries := R
  gateCount := R * (2 * n + 2)
  initState := tensorState R (zeroKetControl n)
  init_norm_sq := tensorState_norm_sq R _ (zeroKetControl_norm_sq n)
  layer := fun r =>
    if r.1 = 0 then
      ⟨applyAllRegisters R
          ⟨fun ψ => applyHnData n (applyH1Control n ψ), fun ψ => by
            have h1 : ∀ φ, ∑ p, applyHnData n φ p ^ 2 = ∑ p, φ p ^ 2 := fun φ => by
              simpa only [sq] using applyHnData_inner n φ φ
            rw [h1, applyH1Control_norm_sq]⟩ R,
        fun Ψ => applyAllRegisters_norm_sq R _ R Ψ⟩
    else if r.1 = R then
      ⟨applyAllRegisters R
          ⟨fun ψ => applyH1Control n (applyControlledHn n ψ), fun ψ => by
            have h1 : ∀ φ, ∑ p, applyControlledHn n φ p ^ 2 = ∑ p, φ p ^ 2 := fun φ => by
              simpa only [sq] using applyControlledHn_inner n φ φ
            rw [applyH1Control_norm_sq, h1]⟩ R,
        fun Ψ => applyAllRegisters_norm_sq R _ R Ψ⟩
    else
      ⟨id, fun _ => rfl⟩
  queryWord := fun r v => forrQueryWord n (v r)
  accept := fun v => decide (thresh ≤ (Finset.univ.filter fun r : Fin R => (v r).1 = false).card)

/-- Exact binomial distribution probability of `s : Fin R → Bool` under success probability `p`. -/
def binomWeight (R : Nat) (p : ℝ) (s : Fin R → Bool) : ℝ :=
  ∏ r : Fin R, if s r then p else 1 - p

/-- Number of `true` entries in `s : Fin R → Bool`. -/
def trueCount {R : Nat} (s : Fin R → Bool) : Nat :=
  (Finset.univ.filter fun r : Fin R => s r = true).card

/-- `binomWeight R p` sums to `1`. -/
theorem sum_binomWeight (R : Nat) (p : ℝ) : ∑ s : Fin R → Bool, binomWeight R p s = 1 := by
  unfold binomWeight
  rw [← Fintype.prod_sum (fun (_ : Fin R) (b : Bool) => if b then p else 1 - p)]
  simp

/-- `binomWeight R p` is nonnegative for `p ∈ [0, 1]`. -/
theorem binomWeight_nonneg (R : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Fin R → Bool) :
    0 ≤ binomWeight R p s := by
  apply Finset.prod_nonneg; intro r _
  cases s r <;> simp <;> linarith

/-- Exact mean of `trueCount` under `binomWeight R p` is `R * p`. -/
theorem binom_mean (R : Nat) (p : ℝ) :
    ∑ s : Fin R → Bool, binomWeight R p s * (trueCount s : ℝ) = (R : ℝ) * p := by
  have hcnt : ∀ s : Fin R → Bool, (trueCount s : ℝ) =
      ∑ r : Fin R, if s r then (1 : ℝ) else 0 := by
    intro s; unfold trueCount; simp
  simp_rw [hcnt, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ r : Fin R,
      ∑ s : Fin R → Bool, binomWeight R p s * (if s r then (1 : ℝ) else 0) = p := by
    intro r
    have hprod :
        ∑ s : Fin R → Bool, binomWeight R p s * (if s r then (1 : ℝ) else 0) =
          ∑ s : Fin R → Bool, ∏ j : Fin R,
            (if j = r then (if s j then p else 0) else (if s j then p else 1 - p)) := by
      congr 1; funext s
      unfold binomWeight
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      have hrest :
          ∏ j ∈ Finset.univ.erase r,
            (if j = r then (if s j then p else 0) else (if s j then p else 1 - p)) =
            ∏ j ∈ Finset.univ.erase r, (if s j then p else 1 - p) :=
        Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
      rw [hrest, ite_eq_left rfl]
      cases hsr : s r <;> simp [hsr]
    rw [hprod, ← Fintype.prod_sum
      (fun (j : Fin R) (b : Bool) =>
        if j = r then (if b then p else 0) else (if b then p else 1 - p))]
    rw [Finset.prod_eq_single r]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ r) h
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact variance of `trueCount` under `binomWeight R p` is `R * p * (1 - p)`. -/
theorem binom_variance (R : Nat) (p : ℝ) :
    ∑ s : Fin R → Bool, binomWeight R p s * ((trueCount s : ℝ) - (R : ℝ) * p) ^ 2 =
      (R : ℝ) * p * (1 - p) := by
  have hcent : ∀ s : Fin R → Bool,
      (trueCount s : ℝ) - (R : ℝ) * p = ∑ r : Fin R, ((if s r then (1 : ℝ) else 0) - p) := by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; unfold trueCount; simp
  simp_rw [hcent, sq (∑ r, _), Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter : ∀ r₁ : Fin R,
      ∑ s : Fin R → Bool, ∑ r₂ : Fin R,
        binomWeight R p s * (((if s r₁ then (1 : ℝ) else 0) - p) *
          ((if s r₂ then (1 : ℝ) else 0) - p)) = p * (1 - p) := by
    intro r₁
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r₁]
    · have hdiag :
          ∑ s : Fin R → Bool, binomWeight R p s * (((if s r₁ then (1 : ℝ) else 0) - p) *
            ((if s r₁ then (1 : ℝ) else 0) - p)) =
            ∑ s : Fin R → Bool, ∏ j : Fin R,
              (if j = r₁ then
                (if s j then p * ((1 - p) * (1 - p)) else (1 - p) * ((0 - p) * (0 - p)))
               else (if s j then p else 1 - p)) := by
        congr 1; funext s; unfold binomWeight
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁)]
        have hrest :
            ∏ j ∈ Finset.univ.erase r₁,
              (if j = r₁ then
                (if s j then p * ((1 - p) * (1 - p)) else (1 - p) * ((0 - p) * (0 - p)))
               else (if s j then p else 1 - p)) =
              ∏ j ∈ Finset.univ.erase r₁, (if s j then p else 1 - p) :=
          Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
        rw [hrest, ite_eq_left rfl]
        cases hsr : s r₁ <;> simp [hsr] <;> ring
      rw [hdiag, ← Fintype.prod_sum
        (fun (j : Fin R) (b : Bool) =>
          if j = r₁ then
            (if b then p * ((1 - p) * (1 - p)) else (1 - p) * ((0 - p) * (0 - p)))
          else (if b then p else 1 - p))]
      rw [Finset.prod_eq_single r₁]
      · simp; ring
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ r₁) h
    · intro r₂ _ hr₂
      have hoff :
          ∑ s : Fin R → Bool, binomWeight R p s * (((if s r₁ then (1 : ℝ) else 0) - p) *
            ((if s r₂ then (1 : ℝ) else 0) - p)) =
            ∑ s : Fin R → Bool, ∏ j : Fin R,
              (if j = r₁ ∨ j = r₂ then
                (if s j then p * (1 - p) else (1 - p) * (0 - p))
               else (if s j then p else 1 - p)) := by
        congr 1; funext s; unfold binomWeight
        have hmem2 : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨hr₂, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
          ← Finset.mul_prod_erase (Finset.univ.erase r₁) _ hmem2,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
          ← Finset.mul_prod_erase (Finset.univ.erase r₁) _ hmem2]
        have hrest :
            ∏ j ∈ (Finset.univ.erase r₁).erase r₂,
              (if j = r₁ ∨ j = r₂ then (if s j then p * (1 - p) else (1 - p) * (0 - p))
               else (if s j then p else 1 - p)) =
              ∏ j ∈ (Finset.univ.erase r₁).erase r₂, (if s j then p else 1 - p) :=
          Finset.prod_congr rfl fun j hj => by
            have hne2 := Finset.ne_of_mem_erase hj
            have hne1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            simp [hne1, hne2]
        rw [hrest, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
        cases hs1 : s r₁ <;> cases hs2 : s r₂ <;> simp [hs1, hs2] <;> ring
      rw [hoff, ← Fintype.prod_sum
        (fun (j : Fin R) (b : Bool) =>
          if j = r₁ ∨ j = r₂ then (if b then p * (1 - p) else (1 - p) * (0 - p))
          else (if b then p else 1 - p))]
      apply Finset.prod_eq_zero (Finset.mem_univ r₁)
      simp; ring
    · intro h; exact absurd (Finset.mem_univ r₁) h
  have hres : ∑ r₁ : Fin R, ∑ s : Fin R → Bool, ∑ r₂ : Fin R,
      binomWeight R p s * (((if s r₁ then (1 : ℝ) else 0) - p) *
        ((if s r₂ then (1 : ℝ) else 0) - p)) = (R : ℝ) * p * (1 - p) := by
    simp [houter]; ring
  simpa only [mul_assoc] using hres

/-- **Exact Parallel Amplification Identity:** the acceptance probability of
`amplifiedForrelationAlg n R thresh` on oracle `A` equals the binomial tail probability
`Pr[Binomial(R, p) ≥ thresh]` where `p = (1 + Φ(oracleSlice A n)) / 2`. -/
theorem amplifiedForrelationAlg_acceptProb (n R thresh : Nat) (hR : 1 ≤ R)
    (A : List Bool → Bool) :
    algAcceptProb (amplifiedForrelationAlg n R thresh) A =
      ∑ s : Fin R → Bool,
        if thresh ≤ trueCount s then
          binomWeight R ((1 + forrelationSlice n (oracleSlice A n)) / 2) s
        else 0 := by
  let fg := oracleSlice A n
  let L0 : OrthogonalOp (ForrCoord n) :=
    ⟨fun ψ => applyHnData n (applyH1Control n ψ), fun ψ => by
      have h1 : ∀ φ, ∑ p, applyHnData n φ p ^ 2 = ∑ p, φ p ^ 2 := fun φ => by
        simpa only [sq] using applyHnData_inner n φ φ
      rw [h1, applyH1Control_norm_sq]⟩
  let L1 : OrthogonalOp (ForrCoord n) :=
    ⟨fun ψ => applyH1Control n (applyControlledHn n ψ), fun ψ => by
      have h1 : ∀ φ, ∑ p, applyControlledHn n φ p ^ 2 = ∑ p, φ p ^ 2 := fun φ => by
        simpa only [sq] using applyControlledHn_inner n φ φ
      rw [applyH1Control_norm_sq, h1]⟩
  have hL0_scale : ∀ (c : ℝ) (ψ : ForrCoord n → ℝ) (p : ForrCoord n),
      L0.apply (fun x => c * ψ x) p = c * L0.apply ψ p := by
    intro c ψ ⟨b, y⟩
    cases b <;>
    · simp only [L0, applyHnData, applyH1Control, hadamardApply]
      rw [Finset.mul_sum]; congr 1; funext x; ring
  have hL1_scale : ∀ (c : ℝ) (ψ : ForrCoord n → ℝ) (p : ForrCoord n),
      L1.apply (fun x => c * ψ x) p = c * L1.apply ψ p := by
    intro c ψ ⟨b, y⟩
    have hsum : ∑ x : BitVecN n, hadamard n y x * (c * ψ (false, x)) =
        c * ∑ x : BitVecN n, hadamard n y x * ψ (false, x) := by
      rw [Finset.mul_sum]; congr 1; funext x; ring
    cases b <;>
    · simp only [L1, applyH1Control, applyControlledHn, hadamardApply]
      rw [hsum]; ring
  let ψ0 := L0.apply (zeroKetControl n)
  let ψq := phaseOracleApply fg ψ0
  have hrounds : ∀ k (hk : k ≤ R) (v : Fin R → ForrCoord n),
      runQuantumRounds (amplifiedForrelationAlg n R thresh) A k hk v =
        if k = R then
          tensorState R (forrelation1QueryState n fg) v
        else
          ∏ r : Fin R, if r.1 < k then ψq (v r) else ψ0 (v r) := by
    intro k
    induction k with
    | zero =>
        intro hk v
        have h0R : (0 : Nat) ≠ R := by omega
        rw [ite_eq_right h0R]
        simp only [runQuantumRounds, amplifiedForrelationAlg, ↓reduceIte]
        have h0 := applyAllRegisters_tensorState R L0 hL0_scale (zeroKetControl n)
        simpa [tensorState, ψ0, L0] using congrFun h0 v
    | succ k ih =>
        intro hk v
        have hprev : runQuantumRounds (amplifiedForrelationAlg n R thresh) A k
            (Nat.le_of_succ_le hk) =
            fun w => ∏ r : Fin R, if r.1 < k then ψq (w r) else ψ0 (w r) := by
          funext w
          have hne : k ≠ R := by omega
          rw [ih (Nat.le_of_succ_le hk) w, ite_eq_right hne]
        have hqueried :
            phaseOracleApply
              (fun w : Fin R → ForrCoord n =>
                A ((amplifiedForrelationAlg n R thresh).queryWord ⟨k, hk⟩ w))
              (runQuantumRounds (amplifiedForrelationAlg n R thresh) A k
                (Nat.le_of_succ_le hk)) =
              fun w => ∏ r : Fin R, if r.1 < k + 1 then ψq (w r) else ψ0 (w r) := by
          funext w
          rw [hprev]
          simp only [phaseOracleApply, amplifiedForrelationAlg]
          have hfg : A (forrQueryWord n (w ⟨k, hk⟩)) = fg (w ⟨k, hk⟩) := rfl
          rw [hfg, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin R)),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin R))]
          have hrest :
              ∏ r ∈ Finset.univ.erase (⟨k, hk⟩ : Fin R),
                (if r.1 < k + 1 then ψq (w r) else ψ0 (w r)) =
                ∏ r ∈ Finset.univ.erase (⟨k, hk⟩ : Fin R),
                  (if r.1 < k then ψq (w r) else ψ0 (w r)) := by
            apply Finset.prod_congr rfl
            intro r hr
            have hne : r.1 ≠ k := fun h => Finset.ne_of_mem_erase hr (Fin.ext h)
            have hiff : (r.1 < k + 1) ↔ (r.1 < k) := by omega
            simp [hiff]
          rw [hrest, ite_eq_right (Nat.lt_irrefl k), ite_eq_left (Nat.lt_succ_self k)]
          simp only [ψq, phaseOracleApply]; ring
        simp only [runQuantumRounds]
        rw [hqueried]
        by_cases hlast : k + 1 = R
        · rw [ite_eq_left hlast]
          have hfn : (fun w : Fin R → ForrCoord n =>
              ∏ r : Fin R, if r.1 < k + 1 then ψq (w r) else ψ0 (w r)) = tensorState R ψq := by
            funext w; unfold tensorState
            apply Finset.prod_congr rfl
            intro r _; rw [hlast, ite_eq_left r.isLt]
          have hR0 : R ≠ 0 := by omega
          have hlayer : ((amplifiedForrelationAlg n R thresh).layer
              ⟨k + 1, Nat.succ_lt_succ hk⟩).apply = applyAllRegisters R L1 R := by
            simp [amplifiedForrelationAlg, hlast, hR0, L1]
          rw [hlayer, hfn, applyAllRegisters_tensorState R L1 hL1_scale ψq]
          rfl
        · rw [ite_eq_right hlast]
          have hlayer : ((amplifiedForrelationAlg n R thresh).layer
              ⟨k + 1, Nat.succ_lt_succ hk⟩).apply = id := by
            simp [amplifiedForrelationAlg, hlast]
          rw [hlayer]; rfl
  have hfinal : finalQuantumState (amplifiedForrelationAlg n R thresh) A =
      tensorState R (forrelation1QueryState n fg) := by
    funext v
    simpa [finalQuantumState, amplifiedForrelationAlg] using hrounds R (Nat.le_refl R) v
  unfold algAcceptProb
  rw [hfinal]
  -- Group outcomes `v : Fin R → ForrCoord n` by control bits `s r = !(v r).1`.
  let e : (Fin R → ForrCoord n) ≃ ((Fin R → Bool) × (Fin R → BitVecN n)) :=
    { toFun := fun v => (fun r => !(v r).1, fun r => (v r).2)
      invFun := fun p r => (!(p.1 r), p.2 r)
      left_inv := fun v => by funext r; cases hvr : v r; simp [hvr]
      right_inv := fun p => by
        ext r
        · simp
        · rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  congr 1; funext s
  have hcard : ∀ ys : Fin R → BitVecN n,
      (Finset.univ.filter fun r : Fin R => (e.symm (s, ys) r).1 = false).card = trueCount s := by
    intro ys; unfold trueCount; congr 1; ext r; simp [e]
  simp only [amplifiedForrelationAlg, hcard, decide_eq_true_eq]
  split_ifs with hth
  · have hprod : ∀ ys : Fin R → BitVecN n,
        tensorState R (forrelation1QueryState n fg) (e.symm (s, ys)) ^ 2 =
          ∏ r : Fin R, forrelation1QueryState n fg (!(s r), ys r) ^ 2 := by
      intro ys; simp [tensorState, e, Finset.prod_pow]
    simp_rw [hprod]
    rw [← Fintype.prod_sum
      (fun (r : Fin R) (y : BitVecN n) => forrelation1QueryState n fg (!(s r), y) ^ 2)]
    unfold binomWeight
    apply Finset.prod_congr rfl
    intro r _
    cases hsr : s r
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have := forrelation1QueryRejectProb_eq n fg
      unfold forrelation1QueryRejectProb at this
      rw [this]; ring
    · simp only [Bool.not_true, ↓reduceIte]
      exact forrelation1QueryAcceptProb_eq n fg
  · simp

/-- **Chebyshev Amplification Theorem:** For `d > 0`, threshold `θ`, and `R` trials with
`(R : ℝ) * d ^ 2 ≥ 4` and `(R : ℝ) * d ≥ 2`, setting `thresh := Nat.ceil ((R : ℝ) * θ)`:
- If `p ≥ θ + d` (and `p ≤ 1`), then `Pr[Binomial(R, p) ≥ thresh] ≥ 2 / 3`.
- If `p ≤ θ - d` (and `0 ≤ p`), then `Pr[Binomial(R, p) ≥ thresh] ≤ 1 / 3`. -/
theorem chebyshev_amplification {R : Nat} {θ d p : ℝ} (hd : 0 < d) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hRd2 : 4 ≤ (R : ℝ) * d ^ 2) (hRd : 2 ≤ (R : ℝ) * d) :
    let thresh := Nat.ceil ((R : ℝ) * θ)
    (θ + d ≤ p →
      (2 / 3 : ℝ) ≤
        ∑ s : Fin R → Bool, (if thresh ≤ trueCount s then binomWeight R p s else 0)) ∧
    (p ≤ θ - d →
      (∑ s : Fin R → Bool, (if thresh ≤ trueCount s then binomWeight R p s else 0)) ≤ 1 / 3) := by
  intro thresh
  have hvar_le : (R : ℝ) * p * (1 - p) ≤ (R : ℝ) / 4 := by
    have hq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith
  constructor
  · intro hpyes
    by_cases hth0 : thresh = 0
    · simp only [hth0, Nat.zero_le, ↓reduceIte, sum_binomWeight]; norm_num
    · have hRθ_pos : 0 < (R : ℝ) * θ := by
        by_contra hle; push Not at hle
        exact hth0 (Nat.ceil_eq_zero.mpr hle)
      have hceil_lt : (thresh : ℝ) < (R : ℝ) * θ + 1 := Nat.ceil_lt_add_one hRθ_pos.le
      have hgap : (R : ℝ) * d / 2 > 0 := by linarith
      have hcomp :
          ∑ s : Fin R → Bool, (if thresh ≤ trueCount s then binomWeight R p s else 0) +
          ∑ s : Fin R → Bool, (if trueCount s < thresh then binomWeight R p s else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ s : Fin R → Bool,
            (if thresh ≤ trueCount s then binomWeight R p s else 0) +
            (if trueCount s < thresh then binomWeight R p s else 0) = binomWeight R p s := by
          intro s
          by_cases h : thresh ≤ trueCount s
          · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
          · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]
        simp_rw [h1]; exact sum_binomWeight R p
      have hbad :
          ∑ s : Fin R → Bool, (if trueCount s < thresh then binomWeight R p s else 0) ≤ 1 / 3 := by
        have hmarkov :
            ((R : ℝ) * d / 2) ^ 2 *
              ∑ s : Fin R → Bool, (if trueCount s < thresh then binomWeight R p s else 0) ≤
              (R : ℝ) / 4 := by
          rw [Finset.mul_sum]
          calc
            ∑ s : Fin R → Bool, ((R : ℝ) * d / 2) ^ 2 *
                (if trueCount s < thresh then binomWeight R p s else 0)
                ≤ ∑ s : Fin R → Bool,
                    binomWeight R p s * ((trueCount s : ℝ) - (R : ℝ) * p) ^ 2 := by
                  apply Finset.sum_le_sum; intro s _
                  have hw := binomWeight_nonneg R hp0 hp1 s
                  split_ifs with hlt
                  · have hlt' : (trueCount s : ℝ) < (thresh : ℝ) := Nat.cast_lt.mpr hlt
                    have hdiff : (R : ℝ) * d / 2 ≤ (R : ℝ) * p - (trueCount s : ℝ) := by nlinarith
                    have hsq : ((R : ℝ) * d / 2) ^ 2 ≤ ((trueCount s : ℝ) - (R : ℝ) * p) ^ 2 := by
                      nlinarith
                    nlinarith
                  · rw [mul_zero]; exact mul_nonneg hw (sq_nonneg _)
            _ = (R : ℝ) * p * (1 - p) := binom_variance R p
            _ ≤ (R : ℝ) / 4 := hvar_le
        have hRpos : (0 : ℝ) < (R : ℝ) := by
          by_contra hle; push Not at hle
          have hR0 : (R : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg R)
          rw [hR0, zero_mul] at hRd; linarith
        have hdenom : (R : ℝ) ≤ ((R : ℝ) * d / 2) ^ 2 := by
          have : ((R : ℝ) * d / 2) ^ 2 = (R : ℝ) * ((R : ℝ) * d ^ 2) / 4 := by ring
          rw [this]; nlinarith
        have hsum_nn : 0 ≤ ∑ s : Fin R → Bool,
            (if trueCount s < thresh then binomWeight R p s else 0) :=
          Finset.sum_nonneg fun s _ => by split_ifs; exact binomWeight_nonneg R hp0 hp1 s; exact le_rfl
        nlinarith
      linarith
  · intro hpno
    have hceil_ge : (R : ℝ) * θ ≤ (thresh : ℝ) := Nat.le_ceil _
    have hgap : (R : ℝ) * d > 0 := by linarith
    have hmarkov :
        ((R : ℝ) * d) ^ 2 *
          ∑ s : Fin R → Bool, (if thresh ≤ trueCount s then binomWeight R p s else 0) ≤
          (R : ℝ) / 4 := by
      rw [Finset.mul_sum]
      calc
        ∑ s : Fin R → Bool, ((R : ℝ) * d) ^ 2 *
            (if thresh ≤ trueCount s then binomWeight R p s else 0)
            ≤ ∑ s : Fin R → Bool,
                binomWeight R p s * ((trueCount s : ℝ) - (R : ℝ) * p) ^ 2 := by
              apply Finset.sum_le_sum; intro s _
              have hw := binomWeight_nonneg R hp0 hp1 s
              split_ifs with hge
              · have hge' : (thresh : ℝ) ≤ (trueCount s : ℝ) := Nat.cast_le.mpr hge
                have hdiff : (R : ℝ) * d ≤ (trueCount s : ℝ) - (R : ℝ) * p := by nlinarith
                have hsq : ((R : ℝ) * d) ^ 2 ≤ ((trueCount s : ℝ) - (R : ℝ) * p) ^ 2 := by
                  nlinarith
                nlinarith
              · rw [mul_zero]; exact mul_nonneg hw (sq_nonneg _)
        _ = (R : ℝ) * p * (1 - p) := binom_variance R p
        _ ≤ (R : ℝ) / 4 := hvar_le
    have hRpos : (0 : ℝ) < (R : ℝ) := by
      by_contra hle; push Not at hle
      have hR0 : (R : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg R)
      rw [hR0, zero_mul] at hRd; linarith
    have hdenom : 4 * (R : ℝ) ≤ ((R : ℝ) * d) ^ 2 := by
      have : ((R : ℝ) * d) ^ 2 = (R : ℝ) * ((R : ℝ) * d ^ 2) := by ring
      rw [this]; nlinarith
    have hsum_nn : 0 ≤ ∑ s : Fin R → Bool,
        (if thresh ≤ trueCount s then binomWeight R p s else 0) :=
      Finset.sum_nonneg fun s _ => by split_ifs; exact binomWeight_nonneg R hp0 hp1 s; exact le_rfl
    nlinarith

/-! ## Section 4: Finite-Space Symmetric Hoeffding & Lévy Maximal Inequalities -/

/-- Elementary exponential decay `exp(-k) ≤ 2^{-k}` for every `k : Nat`, proved directly from
`2 ≤ exp 1`. -/
theorem exp_neg_nat_le_inv_two_pow (k : Nat) :
    Real.exp (-(k : ℝ)) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc
      (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2 k
      _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
      _ = Real.exp (k : ℝ) := by rw [mul_one]
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hpow

/-- Symmetric MGF bound: if `neg` is an involution on `Ω`, `X (neg ω) = -X ω`, and `|X ω| ≤ B`,
then `𝔼[exp(lam * X)] ≤ exp(lam^2 * B^2 / 2)`. -/
theorem symm_mgf_le {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (neg : Ω → Ω) (hinv : Function.Involutive neg)
    (X : Ω → ℝ) (hsymm : ∀ ω, X (neg ω) = -X ω)
    {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) (lam : ℝ) :
    uniformExpect (fun ω => Real.exp (lam * X ω)) ≤ Real.exp (lam ^ 2 * B ^ 2 / 2) := by
  let e : Equiv.Perm Ω := hinv.toPerm
  have hsymm_sum :
      ∑ ω : Ω, Real.exp (lam * X ω) = ∑ ω : Ω, Real.exp (-(lam * X ω)) := by
    rw [← Equiv.sum_comp e]
    congr 1; funext ω
    simp [e, hsymm]
  have hcosh :
      uniformExpect (fun ω => Real.exp (lam * X ω)) =
        uniformExpect (fun ω => Real.cosh (lam * X ω)) := by
    unfold uniformExpect
    congr 1
    have h2 : 2 * ∑ ω : Ω, Real.exp (lam * X ω) =
        ∑ ω : Ω, (Real.exp (lam * X ω) + Real.exp (-(lam * X ω))) := by
      rw [Finset.sum_add_distrib, ← hsymm_sum]; ring
    have h3 : ∑ ω : Ω, Real.cosh (lam * X ω) =
        (∑ ω : Ω, (Real.exp (lam * X ω) + Real.exp (-(lam * X ω)))) / 2 := by
      rw [Finset.sum_div]; congr 1; funext ω; rw [Real.cosh_eq]
    linarith
  rw [hcosh]
  calc
    uniformExpect (fun ω => Real.cosh (lam * X ω))
        ≤ uniformExpect (fun ω => Real.exp ((lam * X ω) ^ 2 / 2)) :=
          uniformExpect_mono fun ω => Real.cosh_le_exp_half_sq (lam * X ω)
    _ ≤ uniformExpect (fun _ : Ω => Real.exp (lam ^ 2 * B ^ 2 / 2)) := by
          apply uniformExpect_mono; intro ω
          apply Real.exp_le_exp.mpr
          have hsq : X ω ^ 2 ≤ B ^ 2 := by
            have h1 := abs_le.mp (hB ω); nlinarith
          have : (lam * X ω) ^ 2 = lam ^ 2 * X ω ^ 2 := by ring
          rw [this]
          nlinarith [sq_nonneg lam]
    _ = Real.exp (lam ^ 2 * B ^ 2 / 2) := uniformExpect_const _

/-- **Finite-Space Symmetric Hoeffding Inequality:**
For independent symmetric random variables `X r (ωs r)` bounded in `[-B, B]` over `Fin m → Ω`
with `m ≥ 1` and `B > 0`, `Pr[|∑ r, X r (ωs r)| > a] ≤ 2 * exp(-a² / (2 m B²))`. -/
theorem symm_hoeffding_tail {Ω : Type} [Fintype Ω] [Nonempty Ω] {m : Nat} (hm : 1 ≤ m)
    (neg : Ω → Ω) (hinv : Function.Involutive neg)
    (X : Fin m → Ω → ℝ) (hsymm : ∀ r ω, X r (neg ω) = -X r ω)
    {B : ℝ} (hBpos : 0 < B) (hB : ∀ r ω, |X r ω| ≤ B) {a : ℝ} (ha : 0 < a) :
    uniformExpect (fun ωs : Fin m → Ω =>
        if a < |∑ r : Fin m, X r (ωs r)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-a ^ 2 / (2 * (m : ℝ) * B ^ 2)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let lam : ℝ := a / ((m : ℝ) * B ^ 2)
  have hlam : 0 < lam := by positivity
  -- Upper one-sided tail via Chernoff bound.
  have hupper :
      uniformExpect (fun ωs : Fin m → Ω =>
          if a < ∑ r : Fin m, X r (ωs r) then (1 : ℝ) else 0) ≤
        Real.exp (-a ^ 2 / (2 * (m : ℝ) * B ^ 2)) := by
    have hmarkov :
        Real.exp (lam * a) *
          uniformExpect (fun ωs : Fin m → Ω =>
            if a < ∑ r : Fin m, X r (ωs r) then (1 : ℝ) else 0) ≤
          uniformExpect (fun ωs : Fin m → Ω =>
            Real.exp (lam * ∑ r : Fin m, X r (ωs r))) := by
      rw [← uniformExpect_mul_const]
      apply uniformExpect_mono; intro ωs
      split_ifs with hgt
      · rw [mul_one]; exact Real.exp_le_exp.mpr (by nlinarith)
      · rw [mul_zero]; positivity
    have hmgf :
        uniformExpect (fun ωs : Fin m → Ω =>
            Real.exp (lam * ∑ r : Fin m, X r (ωs r))) ≤
          Real.exp ((m : ℝ) * (lam ^ 2 * B ^ 2 / 2)) := by
      have hfactor :
          uniformExpect (fun ωs : Fin m → Ω =>
              Real.exp (lam * ∑ r : Fin m, X r (ωs r))) =
            ∏ r : Fin m, uniformExpect (fun ω : Ω => Real.exp (lam * X r ω)) := by
        unfold uniformExpect
        have hcard : (Fintype.card (Fin m → Ω) : ℝ)⁻¹ =
            ∏ _r : Fin m, (Fintype.card Ω : ℝ)⁻¹ := by
          simp [Fintype.card_fun, inv_pow]
        have hrew : ∀ ωs : Fin m → Ω,
            Real.exp (lam * ∑ r : Fin m, X r (ωs r)) =
              ∏ r : Fin m, Real.exp (lam * X r (ωs r)) := by
          intro ωs; rw [Finset.mul_sum, Real.exp_sum]
        rw [hcard]
        simp_rw [hrew]
        rw [← Fintype.prod_sum (fun (r : Fin m) (ω : Ω) => Real.exp (lam * X r ω)),
          ← Finset.prod_mul_distrib]
      rw [hfactor]
      calc
        ∏ r : Fin m, uniformExpect (fun ω : Ω => Real.exp (lam * X r ω))
            ≤ ∏ _r : Fin m, Real.exp (lam ^ 2 * B ^ 2 / 2) := by
              apply Finset.prod_le_prod₀
              · intro r _; unfold uniformExpect
                exact mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
              · intro r _; exact symm_mgf_le neg hinv (X r) (hsymm r) (hB r) lam
        _ = (Real.exp (lam ^ 2 * B ^ 2 / 2)) ^ m := by simp
        _ = Real.exp ((m : ℝ) * (lam ^ 2 * B ^ 2 / 2)) := (Real.exp_nat_mul _ m).symm
    have hcomb := hmarkov.trans hmgf
    have halg : (m : ℝ) * (lam ^ 2 * B ^ 2 / 2) - lam * a =
        -a ^ 2 / (2 * (m : ℝ) * B ^ 2) := by
      dsimp only [lam]; field_simp [hmpos.ne', hBpos.ne']; ring
    calc
      uniformExpect (fun ωs : Fin m → Ω =>
          if a < ∑ r : Fin m, X r (ωs r) then (1 : ℝ) else 0)
          = Real.exp (-(lam * a)) * (Real.exp (lam * a) *
              uniformExpect (fun ωs : Fin m → Ω =>
                if a < ∑ r : Fin m, X r (ωs r) then (1 : ℝ) else 0)) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(lam * a)) * Real.exp ((m : ℝ) * (lam ^ 2 * B ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
      _ = Real.exp ((m : ℝ) * (lam ^ 2 * B ^ 2 / 2) - lam * a) := by
            rw [← Real.exp_add]; ring_nf
      _ = Real.exp (-a ^ 2 / (2 * (m : ℝ) * B ^ 2)) := by rw [halg]
  -- Lower tail equals upper tail by global sign flip `ωs ↦ neg ∘ ωs`.
  let flipAll : Equiv.Perm (Fin m → Ω) :=
    { toFun := fun ωs r => neg (ωs r)
      invFun := fun ωs r => neg (ωs r)
      left_inv := fun ωs => by funext r; exact hinv (ωs r)
      right_inv := fun ωs => by funext r; exact hinv (ωs r) }
  have hlower :
      uniformExpect (fun ωs : Fin m → Ω =>
          if a < -(∑ r : Fin m, X r (ωs r)) then (1 : ℝ) else 0) =
        uniformExpect (fun ωs : Fin m → Ω =>
          if a < ∑ r : Fin m, X r (ωs r) then (1 : ℝ) else 0) := by
    unfold uniformExpect
    congr 1
    rw [← Equiv.sum_comp flipAll]
    congr 1; funext ωs
    have hsum : ∑ r : Fin m, X r (flipAll ωs r) = -(∑ r : Fin m, X r (ωs r)) := by
      change ∑ r : Fin m, X r (neg (ωs r)) = -(∑ r : Fin m, X r (ωs r))
      simp [hsymm, Finset.sum_neg_distrib]
    rw [hsum, neg_neg]
  have hsplit :
      uniformExpect (fun ωs : Fin m → Ω =>
          if a < |∑ r : Fin m, X r (ωs r)| then (1 : ℝ) else 0) ≤
        uniformExpect (fun ωs : Fin m → Ω =>
          if a < ∑ r : Fin m, X r (ωs r) then (1 : ℝ) else 0) +
        uniformExpect (fun ωs : Fin m → Ω =>
          if a < -(∑ r : Fin m, X r (ωs r)) then (1 : ℝ) else 0) := by
    rw [← uniformExpect_add]
    apply uniformExpect_mono; intro ωs
    by_cases h1 : a < ∑ r : Fin m, X r (ωs r)
    · have h2 : a < |∑ r : Fin m, X r (ωs r)| := lt_of_lt_of_le h1 (le_abs_self _)
      simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith
    · by_cases h3 : a < -(∑ r : Fin m, X r (ωs r))
      · have h2 : a < |∑ r : Fin m, X r (ωs r)| := lt_of_lt_of_le h3 (neg_le_abs _)
        simp only [h1, h2, h3, ↓reduceIte]; linarith
      · have h2 : ¬ a < |∑ r : Fin m, X r (ωs r)| := by
          rw [lt_abs]; push Not; exact ⟨le_of_not_gt h1, le_of_not_gt h3⟩
        simp [h1, h2, h3]
  linarith

/-- **Lévy's Maximal Inequality for Finite Symmetric Walks:**
For independent symmetric increments `X (ωs j)`, the probability that some prefix sum exceeds `lam`
is at most twice the probability that the final sum exceeds `lam`. -/
theorem levy_maximal_inequality {Ω : Type} [Fintype Ω] {t : Nat}
    (neg : Ω → Ω) (hinv : Function.Involutive neg)
    (X : Ω → ℝ) (hsymm : ∀ ω, X (neg ω) = -X ω) (lam : ℝ) :
    uniformExpect (fun ωs : Fin t → Ω =>
        if ∃ k : Fin t, lam < |∑ j ∈ Finset.univ.filter (fun j : Fin t => j ≤ k), X (ωs j)|
        then (1 : ℝ) else 0) ≤
      2 * uniformExpect (fun ωs : Fin t → Ω =>
        if lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0) := by
  -- Partial sum up to index `k` (inclusive).
  let psum : (Fin t → Ω) → Fin t → ℝ :=
    fun ωs k => ∑ j ∈ Finset.univ.filter (fun j : Fin t => j ≤ k), X (ωs j)
  -- First-hitting event `A k`: `k` is the smallest index where `|psum ωs k| > lam`.
  let hitAt : Fin t → (Fin t → Ω) → Prop :=
    fun k ωs => (lam < |psum ωs k|) ∧ ∀ j : Fin t, j < k → ¬ (lam < |psum ωs j|)
  -- Reflection involution keeping coordinates `≤ k` and negating coordinates `> k`.
  let reflFn : Fin t → (Fin t → Ω) → (Fin t → Ω) :=
    fun k ωs j => if j ≤ k then ωs j else neg (ωs j)
  let refl : Fin t → Equiv.Perm (Fin t → Ω) := fun k =>
    { toFun := reflFn k
      invFun := reflFn k
      left_inv := fun ωs => by
        funext j; simp only [reflFn]; split_ifs with h
        · rfl
        · exact hinv (ωs j)
      right_inv := fun ωs => by
        funext j; simp only [reflFn]; split_ifs with h
        · rfl
        · exact hinv (ωs j) }
  -- Pointwise decomposition of `{∃ k, |psum k| > lam}` into disjoint `hitAt k`.
  have hdisj : ∀ ωs : Fin t → Ω,
      (if ∃ k : Fin t, lam < |psum ωs k| then (1 : ℝ) else 0) =
        ∑ k : Fin t, if hitAt k ωs then (1 : ℝ) else 0 := by
    intro ωs
    by_cases hex : ∃ k : Fin t, lam < |psum ωs k|
    · rw [ite_eq_left hex]
      let S : Finset (Fin t) := Finset.univ.filter fun k => lam < |psum ωs k|
      have hne : S.Nonempty := by
        obtain ⟨k, hk⟩ := hex
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let k₀ : Fin t := S.min' hne
      have hk₀ : hitAt k₀ ωs := by
        refine ⟨(Finset.mem_filter.mp (S.min'_mem hne)).2, fun j hj hlt => ?_⟩
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        exact absurd (S.min'_le j hmem) (not_le.mpr hj)
      symm
      rw [Finset.sum_eq_single k₀]
      · exact ite_eq_left hk₀
      · intro k _ hk_ne
        apply ite_eq_right; intro hhit
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · exact hk₀.2 k hlt hhit.1
        · exact hhit.2 k₀ hgt hk₀.1
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · rw [ite_eq_right hex]
      symm
      apply Finset.sum_eq_zero; intro k _
      apply ite_eq_right; intro hhit; exact hex ⟨k, hhit.1⟩
  -- For each `k`, `hitAt k` is invariant under `refl k`, and either `ωs` or `refl k ωs` has
  -- `|∑ X| > lam`.
  have hper_k : ∀ k : Fin t,
      ∑ ωs : Fin t → Ω, (if hitAt k ωs then (1 : ℝ) else 0) ≤
        2 * ∑ ωs : Fin t → Ω,
          if hitAt k ωs ∧ lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0 := by
    intro k
    have hrefl_hit : ∀ ωs, hitAt k (refl k ωs) ↔ hitAt k ωs := by
      have hpsum_eq : ∀ ωs (m : Fin t), m ≤ k → psum (refl k ωs) m = psum ωs m := by
        intro ωs m hm
        apply Finset.sum_congr rfl; intro j hj
        have hjk : j ≤ k := (Finset.mem_filter.mp hj).2.trans hm
        change X (reflFn k ωs j) = X (ωs j)
        simp [reflFn, hjk]
      intro ωs
      simp only [hitAt]
      rw [hpsum_eq ωs k le_rfl]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨h1, fun j hj => by rw [← hpsum_eq ωs j (le_of_lt hj)]; exact h2 j hj⟩
      · intro ⟨h1, h2⟩
        exact ⟨h1, fun j hj => by rw [hpsum_eq ωs j (le_of_lt hj)]; exact h2 j hj⟩
    have hsum_refl :
        ∑ ωs : Fin t → Ω,
          (if hitAt k ωs ∧ lam < |∑ j : Fin t, X (refl k ωs j)| then (1 : ℝ) else 0) =
        ∑ ωs : Fin t → Ω,
          (if hitAt k ωs ∧ lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0) := by
      rw [← Equiv.sum_comp (refl k)]
      congr 1; funext ωs
      have h1 : refl k (refl k ωs) = ωs := (refl k).left_inv ωs
      simp only [h1, hrefl_hit]
    have htri : ∀ ωs : Fin t → Ω,
        (if hitAt k ωs then (1 : ℝ) else 0) ≤
          (if hitAt k ωs ∧ lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0) +
          (if hitAt k ωs ∧ lam < |∑ j : Fin t, X (refl k ωs j)| then (1 : ℝ) else 0) := by
      intro ωs
      by_cases hh : hitAt k ωs
      · rw [ite_eq_left hh]
        have hadd : (∑ j : Fin t, X (ωs j)) + (∑ j : Fin t, X (refl k ωs j)) =
            2 * psum ωs k := by
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ j : Fin t,
              X (ωs j) + X (refl k ωs j) = if j ≤ k then 2 * X (ωs j) else 0 := by
            intro j
            change X (ωs j) + X (reflFn k ωs j) = if j ≤ k then 2 * X (ωs j) else 0
            simp only [reflFn]
            split_ifs with hjk
            · ring
            · rw [hsymm]; ring
          simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]; rfl
        have h2lam : 2 * lam < |∑ j : Fin t, X (ωs j)| + |∑ j : Fin t, X (refl k ωs j)| := by
          calc
            2 * lam < 2 * |psum ωs k| := by linarith [hh.1]
            _ = |2 * psum ωs k| := by
                rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
            _ = |(∑ j : Fin t, X (ωs j)) + (∑ j : Fin t, X (refl k ωs j))| := by rw [hadd]
            _ ≤ |∑ j : Fin t, X (ωs j)| + |∑ j : Fin t, X (refl k ωs j)| := abs_add_le _ _
        by_cases h1 : lam < |∑ j : Fin t, X (ωs j)|
        · rw [ite_eq_left ⟨hh, h1⟩]; split_ifs <;> linarith
        · have h2 : lam < |∑ j : Fin t, X (refl k ωs j)| := by linarith
          rw [ite_eq_right (fun hc => h1 hc.2), ite_eq_left ⟨hh, h2⟩]; linarith
      · simp [hh]
    calc
      ∑ ωs : Fin t → Ω, (if hitAt k ωs then (1 : ℝ) else 0)
          ≤ ∑ ωs : Fin t → Ω,
              ((if hitAt k ωs ∧ lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0) +
               (if hitAt k ωs ∧ lam < |∑ j : Fin t, X (refl k ωs j)| then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun ωs _ => htri ωs
      _ = 2 * ∑ ωs : Fin t → Ω,
            if hitAt k ωs ∧ lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0 := by
            rw [Finset.sum_add_distrib, hsum_refl]; ring
  unfold uniformExpect
  rw [show 2 * ((Fintype.card (Fin t → Ω) : ℝ)⁻¹ *
      ∑ a : Fin t → Ω, if lam < |∑ j : Fin t, X (a j)| then (1 : ℝ) else 0) =
    (Fintype.card (Fin t → Ω) : ℝ)⁻¹ *
      (2 * ∑ a : Fin t → Ω, if lam < |∑ j : Fin t, X (a j)| then (1 : ℝ) else 0) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hdisj' : ∀ ωs : Fin t → Ω,
      (if ∃ k : Fin t, lam < |∑ j ∈ Finset.univ.filter (fun j : Fin t => j ≤ k), X (ωs j)|
        then (1 : ℝ) else 0) =
      ∑ k : Fin t, if hitAt k ωs then (1 : ℝ) else 0 := hdisj
  simp_rw [hdisj']
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin t, ∑ ωs : Fin t → Ω, (if hitAt k ωs then (1 : ℝ) else 0)
        ≤ ∑ k : Fin t, 2 * ∑ ωs : Fin t → Ω,
            if hitAt k ωs ∧ lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun k _ => hper_k k
    _ = 2 * ∑ ωs : Fin t → Ω, ∑ k : Fin t,
            if hitAt k ωs ∧ lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ ωs : Fin t → Ω,
            if lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro ωs _
          by_cases hfin : lam < |∑ j : Fin t, X (ωs j)|
          · rw [ite_eq_left hfin]
            have hle :
                ∑ k : Fin t, (if hitAt k ωs ∧ lam < |∑ j : Fin t, X (ωs j)| then (1 : ℝ) else 0) =
                  if ∃ k : Fin t, lam < |psum ωs k| then (1 : ℝ) else 0 := by
              rw [hdisj ωs]
              congr 1; funext k; simp [hfin]
            rw [hle]; split_ifs <;> norm_num
          · simp [hfin]

/-! ## Section 5: Raz–Tal Stopped-Walk Distribution (`forrPMF`) & Exact Bounds -/

/-- Inverse-polynomial Forrelation bias scale `ε(n) = 1 / (512 n²)`. -/
noncomputable def rtEps (n : Nat) : ℝ := (512 * (n : ℝ) ^ 2)⁻¹

/-- Truncation threshold factor `M(n) = 4 √n` (`M² / 2 = 8 n`). -/
noncomputable def rtM (n : Nat) : ℝ := 4 * Real.sqrt (n : ℝ)

/-- Number of stopped-walk steps `t(n) = (2^n)^4 = N^4`. -/
def rtSteps (n : Nat) : Nat := (2 ^ n) ^ 4

/-- Per-step amplitude scale `δ(n) = √(ε(n) / t(n))` (`t(n) · δ(n)² = ε(n)`). -/
noncomputable def rtDelta (n : Nat) : ℝ := Real.sqrt (rtEps n / (rtSteps n : ℝ))

/-- Positivity of `rtEps n` for `n ≥ 1`. -/
theorem rtEps_pos {n : Nat} (hn : 1 ≤ n) : 0 < rtEps n := by
  unfold rtEps; positivity

/-- Positivity of `rtM n` for `n ≥ 1`. -/
theorem rtM_pos {n : Nat} (hn : 1 ≤ n) : 0 < rtM n := by
  unfold rtM
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- Positivity of `rtSteps n`. -/
theorem rtSteps_pos (n : Nat) : 1 ≤ rtSteps n := by
  unfold rtSteps; exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))

/-- Positivity of `rtDelta n` for `n ≥ 1`. -/
theorem rtDelta_pos {n : Nat} (hn : 1 ≤ n) : 0 < rtDelta n := by
  unfold rtDelta
  have h1 : 0 < rtEps n := rtEps_pos hn
  have h2 : (0 : ℝ) < (rtSteps n : ℝ) := Nat.cast_pos.mpr (rtSteps_pos n)
  exact Real.sqrt_pos.mpr (div_pos h1 h2)

/-- Exact identity `rtSteps n * rtDelta n ^ 2 = rtEps n`. -/
theorem rtSteps_mul_rtDelta_sq {n : Nat} (hn : 1 ≤ n) :
    (rtSteps n : ℝ) * rtDelta n ^ 2 = rtEps n := by
  unfold rtDelta
  have h1 : 0 ≤ rtEps n := (rtEps_pos hn).le
  have h2 : (0 : ℝ) < (rtSteps n : ℝ) := Nat.cast_pos.mpr (rtSteps_pos n)
  rw [Real.sq_sqrt (div_nonneg h1 h2.le)]
  field_simp [h2.ne']

/-- Exact identity `rtM n ^ 2 = 16 * n`. -/
theorem rtM_sq (n : Nat) : rtM n ^ 2 = 16 * (n : ℝ) := by
  unfold rtM
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Exact identity `rtM n * rtDelta n ≤ 1 / 2` for every `n ≥ 1`. -/
theorem rtM_mul_rtDelta_le_half {n : Nat} (hn : 1 ≤ n) :
    rtM n * rtDelta n ≤ 1 / 2 := by
  have hnonneg : 0 ≤ rtM n * rtDelta n := mul_nonneg (rtM_pos hn).le (rtDelta_pos hn).le
  have hsq : (rtM n * rtDelta n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [mul_pow, rtM_sq, rtDelta,
      Real.sq_sqrt (div_nonneg (rtEps_pos hn).le (Nat.cast_nonneg _))]
    unfold rtEps rtSteps
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hsteps_ge : (1 : ℝ) ≤ (((2 ^ n) ^ 4 : Nat) : ℝ) := by
      exact Nat.one_le_cast.mpr (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega)))
    rw [div_eq_mul_inv, ← mul_assoc, mul_inv_le_iff₀ (by positivity)]
    have hgoal : 16 * (n : ℝ) * (512 * (n : ℝ) ^ 2)⁻¹ ≤ (1 / 2 : ℝ) ^ 2 *
        (((2 ^ n) ^ 4 : Nat) : ℝ) := by
      have : 16 * (n : ℝ) * (512 * (n : ℝ) ^ 2)⁻¹ = (32 * (n : ℝ))⁻¹ := by
        field_simp; ring
      rw [this]
      have hinv : (32 * (n : ℝ))⁻¹ ≤ (1 / 4 : ℝ) := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      nlinarith
    exact hgoal
  nlinarith

/-- Symmetric clipping `trunc B u = max (-B) (min B u)` to `[-B, B]`. -/
def trunc (B u : ℝ) : ℝ := max (-B) (min B u)

/-- `trunc B` is an odd function when `0 ≤ B`: `trunc B (-u) = -trunc B u`. -/
theorem trunc_neg {B : ℝ} (hB : 0 ≤ B) (u : ℝ) : trunc B (-u) = -trunc B u := by
  unfold trunc
  by_cases h1 : u ≤ -B
  · have h2 : B ≤ -u := by linarith
    rw [min_eq_left h2, max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_left h1, neg_neg]
  · by_cases h2 : B ≤ u
    · have h3 : -u ≤ -B := by linarith
      rw [min_eq_right (by linarith), max_eq_left h3, min_eq_left h2,
        max_eq_right (by linarith)]
    · push Not at h1 h2
      rw [min_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right h2.le, max_eq_right h1.le]

/-- Clipped values lie in `[-B, B]` whenever `0 ≤ B`. -/
theorem abs_trunc_le {B : ℝ} (hB : 0 ≤ B) (u : ℝ) : |trunc B u| ≤ B := by
  unfold trunc
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- `trunc B u = u` whenever `|u| ≤ B`. -/
theorem trunc_eq_self {B u : ℝ} (h : |u| ≤ B) : trunc B u = u := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold trunc
  rw [min_eq_right h2, max_eq_right h1]

/-- Pointwise truncation error: `|u - trunc B u| ≤ if B < |u| then |u| else 0` for `0 ≤ B`. -/
theorem abs_sub_trunc_le {B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    |u - trunc B u| ≤ if B < |u| then |u| else 0 := by
  by_cases h : B < |u|
  · rw [ite_eq_left h]
    unfold trunc
    by_cases hu : 0 ≤ u
    · have hBu : B < u := by rwa [abs_of_nonneg hu] at h
      rw [min_eq_left hBu.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg hu]
      linarith
    · push Not at hu
      have hBu : u < -B := by rw [abs_of_neg hu] at h; linarith
      rw [min_eq_right (by linarith), max_eq_left hBu.le, abs_of_neg (by linarith),
        abs_of_neg hu]
      linarith
  · rw [ite_eq_right h, trunc_eq_self (le_of_not_gt h), sub_self, abs_zero]

/-- Pointwise inner-product truncation lower bound:
`u * trunc B u ≥ u² - (if B < |u| then u² else 0)` for `0 ≤ B`. -/
theorem mul_trunc_ge {B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    u ^ 2 - (if B < |u| then u ^ 2 else 0) ≤ u * trunc B u := by
  by_cases h : B < |u|
  · rw [ite_eq_left h, sub_self]
    unfold trunc
    by_cases hu : 0 ≤ u
    · have hBu : B < u := by rwa [abs_of_nonneg hu] at h
      rw [min_eq_left hBu.le, max_eq_right (by linarith)]
      nlinarith
    · push Not at hu
      have hBu : u < -B := by rw [abs_of_neg hu] at h; linarith
      rw [min_eq_right (by linarith), max_eq_left hBu.le]
      nlinarith
  · rw [ite_eq_right h, sub_zero, trunc_eq_self (le_of_not_gt h), sq]

/-- Pointwise bound `|hadamardApply n (boolSign ∘ x) j| ≤ √(2^n)`. -/
theorem abs_hadamardApply_boolSign_le (n : Nat) (x : BitVecN n → Bool) (j : BitVecN n) :
    |hadamardApply n (fun i => boolSign (x i)) j| ≤ Real.sqrt (2 ^ n : ℝ) := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  unfold hadamardApply
  calc
    |∑ i : BitVecN n, hadamard n j i * boolSign (x i)|
        ≤ ∑ i : BitVecN n, |hadamard n j i * boolSign (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : BitVecN n, (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
          congr 1; funext i
          rw [abs_mul, abs_boolSign, mul_one, hadamard, abs_mul, abs_chiSign, mul_one,
            abs_of_nonneg (by positivity)]
    _ = (2 ^ n : ℝ) * (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
          simp [card_bitVecN]
    _ = Real.sqrt (2 ^ n : ℝ) := by
          have hs : Real.sqrt (2 ^ n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
          field_simp [hs]
          exact (Real.sq_sqrt hpos.le).symm

/-- Hoeffding tail for a Hadamard coordinate of a uniform Rademacher vector:
`Pr_x[|(H_n x)_j| > M(n)] ≤ 2 * (2^n)^{-8}` for every `n ≥ 1`. -/
theorem hadamard_boolSign_tail {n : Nat} (hn : 1 ≤ n) (j : BitVecN n) :
    uniformExpect (fun x : BitVecN n → Bool =>
        if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0) ≤
      2 * ((2 ^ n : ℝ) ^ 8)⁻¹ := by
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 ^ n : ℝ) := Real.sqrt_pos.mpr hNpos
  let e : BitVecN n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (card_bitVecN n)
  let eFun : (BitVecN n → Bool) ≃ (Fin (2 ^ n) → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let X : Fin (2 ^ n) → Bool → ℝ :=
    fun r b => hadamard n j (e.symm r) * boolSign b
  have hsum_eq : ∀ x : BitVecN n → Bool,
      hadamardApply n (fun i => boolSign (x i)) j =
        ∑ r : Fin (2 ^ n), X r (eFun x r) := by
    intro x
    unfold hadamardApply X eFun
    rw [← Equiv.sum_comp e.symm]
    rfl
  have hrew :
      uniformExpect (fun x : BitVecN n → Bool =>
          if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0) =
        uniformExpect (fun y : Fin (2 ^ n) → Bool =>
          if rtM n < |∑ r : Fin (2 ^ n), X r (y r)| then (1 : ℝ) else 0) := by
    unfold uniformExpect
    have hcard : Fintype.card (BitVecN n → Bool) = Fintype.card (Fin (2 ^ n) → Bool) :=
      Fintype.card_congr eFun
    rw [hcard]
    congr 1
    rw [← Equiv.sum_comp eFun.symm]
    congr 1; funext y
    have h1 := hsum_eq (eFun.symm y)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1]
  rw [hrew]
  have hhoeff := symm_hoeffding_tail (Ω := Bool) (m := 2 ^ n)
    (Nat.one_le_pow _ _ (by omega))
    Bool.not Bool.not_not X
    (fun r b => by simp [X, boolSign_not])
    (B := (Real.sqrt (2 ^ n : ℝ))⁻¹) (inv_pos.mpr hsqrt_pos)
    (fun r b => by
      simp only [X, abs_mul, abs_boolSign, mul_one, hadamard, abs_chiSign,
        abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      exact le_rfl)
    (rtM_pos hn)
  have hexp_eq :
      -(rtM n) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹) ^ 2) =
        -((8 * n : Nat) : ℝ) := by
    rw [rtM_sq, inv_pow, Real.sq_sqrt hNpos.le]
    push_cast
    field_simp [hNpos.ne']
    ring
  rw [hexp_eq] at hhoeff
  calc
    uniformExpect (fun y : Fin (2 ^ n) → Bool =>
        if rtM n < |∑ r : Fin (2 ^ n), X r (y r)| then (1 : ℝ) else 0)
        ≤ 2 * Real.exp (-((8 * n : Nat) : ℝ)) := hhoeff
    _ ≤ 2 * ((2 : ℝ) ^ (8 * n))⁻¹ := by
          exact mul_le_mul_of_nonneg_left (exp_neg_nat_le_inv_two_pow (8 * n)) (by norm_num)
    _ = 2 * ((2 ^ n : ℝ) ^ 8)⁻¹ := by
          congr 2; rw [← pow_mul, mul_comm]

/-- Single increment `Z(x) : ForrCoord n → ℝ` of the Raz–Tal stopped walk:
- `Z(x)(false, i) = δ · (-1)^{x_i}`,
- `Z(x)(true, j) = trunc_{M δ}(δ · (H_n (-1)^x)_j)`. -/
noncomputable def stepZ (n : Nat) (x : BitVecN n → Bool) : ForrCoord n → ℝ
  | (false, i) => rtDelta n * boolSign (x i)
  | (true, j) => trunc (rtM n * rtDelta n)
      (rtDelta n * hadamardApply n (fun i => boolSign (x i)) j)

/-- Bitwise negation involution on `BitVecN n → Bool`. -/
def negVec {n : Nat} (x : BitVecN n → Bool) : BitVecN n → Bool :=
  fun i => !(x i)

/-- `negVec` is an involution. -/
theorem negVec_invol {n : Nat} : Function.Involutive (negVec (n := n)) := by
  intro x; funext i; exact Bool.not_not (x i)

/-- `stepZ n` is strictly odd under bitwise negation `negVec`. -/
theorem stepZ_symm {n : Nat} (hn : 1 ≤ n) (x : BitVecN n → Bool) (p : ForrCoord n) :
    stepZ n (negVec x) p = -stepZ n x p := by
  rcases p with ⟨b, i⟩
  cases b
  · simp [stepZ, negVec, boolSign_not]
  · simp only [stepZ]
    have hH : hadamardApply n (fun k => boolSign (negVec x k)) i =
        -hadamardApply n (fun k => boolSign (x k)) i := by
      unfold hadamardApply negVec
      simp_rw [boolSign_not, mul_neg, Finset.sum_neg_distrib]
    rw [hH, mul_neg, trunc_neg (mul_nonneg (rtM_pos hn).le (rtDelta_pos hn).le)]

/-- Deterministic `L_∞` bound on every coordinate of `stepZ n`: `|stepZ n x p| ≤ M(n) · δ(n)`. -/
theorem stepZ_linf_bound {n : Nat} (hn : 1 ≤ n) (x : BitVecN n → Bool) (p : ForrCoord n) :
    |stepZ n x p| ≤ rtM n * rtDelta n := by
  rcases p with ⟨b, i⟩
  cases b
  · simp only [stepZ, abs_mul, abs_boolSign, mul_one, abs_of_nonneg (rtDelta_pos hn).le]
    have hM1 : 1 ≤ rtM n := by
      unfold rtM
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
      linarith
    nlinarith [rtDelta_pos hn]
  · exact abs_trunc_le (mul_nonneg (rtM_pos hn).le (rtDelta_pos hn).le) _

/-- Every coordinate of `stepZ n` has exact mean `0`. -/
theorem stepZ_expect_zero {n : Nat} (hn : 1 ≤ n) (p : ForrCoord n) :
    uniformExpect (fun x : BitVecN n → Bool => stepZ n x p) = 0 := by
  let e : Equiv.Perm (BitVecN n → Bool) := negVec_invol.toPerm
  have hneg :
      ∑ x : BitVecN n → Bool, stepZ n x p = -(∑ x : BitVecN n → Bool, stepZ n x p) := by
    calc
      ∑ x : BitVecN n → Bool, stepZ n x p
          = ∑ x : BitVecN n → Bool, stepZ n (e x) p := (Equiv.sum_comp e _).symm
      _ = ∑ x : BitVecN n → Bool, -stepZ n x p := by
            congr 1; funext x; exact stepZ_symm hn x p
      _ = -(∑ x : BitVecN n → Bool, stepZ n x p) := Finset.sum_neg_distrib (f := fun x => stepZ n x p)
  have h0 : ∑ x : BitVecN n → Bool, stepZ n x p = 0 := by linarith
  simp [uniformExpect, h0]

/-- Off-diagonal covariance bound for `stepZ n`: for every `p ≠ q` and `n ≥ 2`,
`|𝔼[Z_p Z_q]| ≤ 2 δ(n)² / √(2^n)`. -/
theorem stepZ_cov_bound {n : Nat} (hn : 2 ≤ n) {p q : ForrCoord n} (hpq : p ≠ q) :
    |uniformExpect (fun x : BitVecN n → Bool => stepZ n x p * stepZ n x q)| ≤
      2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 ^ n : ℝ) := Real.sqrt_pos.mpr hNpos
  have hdpos : 0 < rtDelta n := rtDelta_pos hn1
  have hMpos : 0 < rtM n := rtM_pos hn1
  have hNge4 : (4 : ℝ) ≤ (2 ^ n : ℝ) := by
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    exact_mod_cast this
  have htail_shrink : 2 * (2 ^ n : ℝ) * ((2 ^ n : ℝ) ^ 8)⁻¹ ≤ (2 ^ n : ℝ)⁻¹ := by
    have hpow : (2 ^ n : ℝ) ^ 2 ≤ (2 ^ n : ℝ) ^ 8 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h1 : 2 * (2 ^ n : ℝ) ^ 2 ≤ (2 ^ n : ℝ) ^ 8 := by
      have h3 : (2 ^ n : ℝ) ^ 3 ≤ (2 ^ n : ℝ) ^ 8 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hmul : (2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) ^ 8 = (2 ^ n : ℝ) ^ 7 := by
      field_simp [hNpos.ne']
    rw [hmul]
    have h2 : (2 ^ n : ℝ) ^ 2 ≤ (2 ^ n : ℝ) ^ 7 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  have hsqrt_shrink : Real.sqrt (2 ^ n : ℝ) * (2 * ((2 ^ n : ℝ) ^ 8)⁻¹) ≤
      (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
    apply le_of_mul_le_mul_right _ hsqrt_pos
    rw [inv_mul_cancel₀ hsqrt_pos.ne']
    calc
      Real.sqrt (2 ^ n : ℝ) * (2 * ((2 ^ n : ℝ) ^ 8)⁻¹) * Real.sqrt (2 ^ n : ℝ)
          = (Real.sqrt (2 ^ n : ℝ) * Real.sqrt (2 ^ n : ℝ)) * (2 * ((2 ^ n : ℝ) ^ 8)⁻¹) := by
            ring
      _ = 2 * (2 ^ n : ℝ) * ((2 ^ n : ℝ) ^ 8)⁻¹ := by rw [Real.mul_self_sqrt hNpos.le]; ring
      _ ≤ (2 ^ n : ℝ)⁻¹ := htail_shrink
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  -- Helper: cross covariance between `(false, i)` and `(true, j)`.
  have hcross : ∀ (i j : BitVecN n),
      |uniformExpect (fun x : BitVecN n → Bool =>
          stepZ n x (false, i) * stepZ n x (true, j))| ≤
        2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by
    intro i j
    let raw : (BitVecN n → Bool) → ℝ :=
      fun x => rtDelta n * hadamardApply n (fun k => boolSign (x k)) j
    have hraw_cov :
        uniformExpect (fun x : BitVecN n → Bool => stepZ n x (false, i) * raw x) =
          rtDelta n ^ 2 * hadamard n j i := by
      have hterm : ∀ x : BitVecN n → Bool,
          stepZ n x (false, i) * raw x =
            rtDelta n ^ 2 * ∑ k : BitVecN n,
              hadamard n j k * (boolSign (x i) * boolSign (x k)) := by
        intro x; simp only [stepZ, raw, hadamardApply, Finset.mul_sum]
        congr 1; funext k; ring
      simp_rw [hterm]
      rw [uniformExpect_mul_const]
      congr 1
      have hswap :
          uniformExpect (fun x : BitVecN n → Bool =>
            ∑ k : BitVecN n, hadamard n j k * (boolSign (x i) * boolSign (x k))) =
          ∑ k : BitVecN n, hadamard n j k *
            uniformExpect (fun x : BitVecN n → Bool => boolSign (x i) * boolSign (x k)) := by
        unfold uniformExpect
        rw [Finset.sum_comm, Finset.mul_sum]
        congr 1; funext k; rw [← Finset.mul_sum]; ring
      rw [hswap]
      simp_rw [uniformExpect_coord_sign_mul]
      simp
    have hraw_abs_cov :
        |uniformExpect (fun x : BitVecN n → Bool => stepZ n x (false, i) * raw x)| =
          rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by
      rw [hraw_cov, abs_mul, abs_of_nonneg (sq_nonneg _), hadamard, abs_mul, abs_chiSign, mul_one,
        abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), div_eq_mul_inv]
    have hdiff_le :
        |uniformExpect (fun x : BitVecN n → Bool => stepZ n x (false, i) * stepZ n x (true, j)) -
          uniformExpect (fun x : BitVecN n → Bool => stepZ n x (false, i) * raw x)| ≤
          rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by
      rw [← uniformExpect_sub]
      calc
        |uniformExpect (fun x : BitVecN n → Bool =>
            stepZ n x (false, i) * stepZ n x (true, j) - stepZ n x (false, i) * raw x)|
            ≤ uniformExpect (fun x : BitVecN n → Bool =>
                |stepZ n x (false, i) * stepZ n x (true, j) - stepZ n x (false, i) * raw x|) :=
              abs_uniformExpect_le _
        _ ≤ uniformExpect (fun x : BitVecN n → Bool =>
              (rtDelta n ^ 2 * Real.sqrt (2 ^ n : ℝ)) *
                (if rtM n < |hadamardApply n (fun k => boolSign (x k)) j|
                 then (1 : ℝ) else 0)) := by
              apply uniformExpect_mono; intro x
              have hfac :
                  stepZ n x (false, i) * stepZ n x (true, j) - stepZ n x (false, i) * raw x =
                    -stepZ n x (false, i) * (raw x - stepZ n x (true, j)) := by ring
              rw [hfac, abs_mul, abs_neg]
              have h1 : |stepZ n x (false, i)| = rtDelta n := by
                simp [stepZ, abs_mul, abs_of_nonneg hdpos.le]
              rw [h1]
              have htr := abs_sub_trunc_le (mul_nonneg hMpos.le hdpos.le) (raw x)
              have hcond : (rtM n * rtDelta n < |raw x|) ↔
                  (rtM n < |hadamardApply n (fun k => boolSign (x k)) j|) := by
                simp only [raw, abs_mul, abs_of_nonneg hdpos.le]
                rw [mul_comm (rtM n) (rtDelta n)]
                exact mul_lt_mul_iff_right₀ hdpos
              have hraw_abs : |raw x| ≤ rtDelta n * Real.sqrt (2 ^ n : ℝ) := by
                simp only [raw, abs_mul, abs_of_nonneg hdpos.le]
                exact mul_le_mul_of_nonneg_left (abs_hadamardApply_boolSign_le n x j) hdpos.le
              have htr' : |raw x - stepZ n x (true, j)| ≤
                  if rtM n < |hadamardApply n (fun k => boolSign (x k)) j| then
                    rtDelta n * Real.sqrt (2 ^ n : ℝ) else 0 := by
                calc
                  |raw x - stepZ n x (true, j)|
                      ≤ if rtM n * rtDelta n < |raw x| then |raw x| else 0 := htr
                  _ ≤ if rtM n < |hadamardApply n (fun k => boolSign (x k)) j| then
                        rtDelta n * Real.sqrt (2 ^ n : ℝ) else 0 := by
                        simp only [hcond]; split_ifs
                        · exact hraw_abs
                        · exact le_rfl
              calc
                rtDelta n * |raw x - stepZ n x (true, j)|
                    ≤ rtDelta n * (if rtM n < |hadamardApply n (fun k => boolSign (x k)) j| then
                        rtDelta n * Real.sqrt (2 ^ n : ℝ) else 0) :=
                      mul_le_mul_of_nonneg_left htr' hdpos.le
                _ = (rtDelta n ^ 2 * Real.sqrt (2 ^ n : ℝ)) *
                      (if rtM n < |hadamardApply n (fun k => boolSign (x k)) j|
                       then (1 : ℝ) else 0) := by split_ifs <;> ring
        _ = (rtDelta n ^ 2 * Real.sqrt (2 ^ n : ℝ)) *
              uniformExpect (fun x : BitVecN n → Bool =>
                if rtM n < |hadamardApply n (fun k => boolSign (x k)) j|
                then (1 : ℝ) else 0) := uniformExpect_mul_const _ _
        _ ≤ (rtDelta n ^ 2 * Real.sqrt (2 ^ n : ℝ)) * (2 * ((2 ^ n : ℝ) ^ 8)⁻¹) :=
              mul_le_mul_of_nonneg_left (hadamard_boolSign_tail hn1 j) (by positivity)
        _ = rtDelta n ^ 2 * (Real.sqrt (2 ^ n : ℝ) * (2 * ((2 ^ n : ℝ) ^ 8)⁻¹)) := by ring
        _ ≤ rtDelta n ^ 2 * (Real.sqrt (2 ^ n : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left hsqrt_shrink (sq_nonneg _)
        _ = rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by rw [div_eq_mul_inv]
    have htri : |uniformExpect (fun x : BitVecN n → Bool =>
          stepZ n x (false, i) * stepZ n x (true, j))| ≤
        |uniformExpect (fun x : BitVecN n → Bool => stepZ n x (false, i) * stepZ n x (true, j)) -
          uniformExpect (fun x : BitVecN n → Bool => stepZ n x (false, i) * raw x)| +
        |uniformExpect (fun x : BitVecN n → Bool => stepZ n x (false, i) * raw x)| := by
      simpa using abs_add_le
        (uniformExpect (fun x => stepZ n x (false, i) * stepZ n x (true, j)) -
          uniformExpect (fun x => stepZ n x (false, i) * raw x))
        (uniformExpect (fun x => stepZ n x (false, i) * raw x))
    have h2 : rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) + rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) =
        2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by ring
    linarith
  rcases p with ⟨bp, ip⟩
  rcases q with ⟨bq, iq⟩
  cases bp <;> cases bq
  · -- `(false, ip)` vs `(false, iq)` with `ip ≠ iq`: exact `0`.
    have hne : ip ≠ iq := fun h => hpq (by rw [h])
    have h0 : uniformExpect (fun x : BitVecN n → Bool =>
        stepZ n x (false, ip) * stepZ n x (false, iq)) = 0 := by
      have hterm : ∀ x : BitVecN n → Bool,
          stepZ n x (false, ip) * stepZ n x (false, iq) =
            rtDelta n ^ 2 * (boolSign (x ip) * boolSign (x iq)) := by
        intro x; simp [stepZ]; ring
      simp_rw [hterm]
      rw [uniformExpect_mul_const, uniformExpect_coord_sign_mul, ite_eq_right hne, mul_zero]
    rw [h0, abs_zero]; positivity
  · exact hcross ip iq
  · have hcomm : (fun x : BitVecN n → Bool => stepZ n x (true, ip) * stepZ n x (false, iq)) =
        fun x => stepZ n x (false, iq) * stepZ n x (true, ip) := by
      funext x; ring
    rw [hcomm]; exact hcross iq ip
  · -- `(true, ip)` vs `(true, iq)` with `ip ≠ iq`: untruncated covariance is `0`.
    have hne : ip ≠ iq := fun h => hpq (by rw [h])
    let r1 : (BitVecN n → Bool) → ℝ :=
      fun x => rtDelta n * hadamardApply n (fun k => boolSign (x k)) ip
    let r2 : (BitVecN n → Bool) → ℝ :=
      fun x => rtDelta n * hadamardApply n (fun k => boolSign (x k)) iq
    have hraw0 : uniformExpect (fun x : BitVecN n → Bool => r1 x * r2 x) = 0 := by
      have hterm : ∀ x : BitVecN n → Bool,
          r1 x * r2 x = rtDelta n ^ 2 * ∑ k₁ : BitVecN n, ∑ k₂ : BitVecN n,
            (hadamard n ip k₁ * hadamard n iq k₂) * (boolSign (x k₁) * boolSign (x k₂)) := by
        intro x
        simp only [r1, r2, hadamardApply]
        calc
          rtDelta n * (∑ k₁ : BitVecN n, hadamard n ip k₁ * boolSign (x k₁)) *
              (rtDelta n * ∑ k₂ : BitVecN n, hadamard n iq k₂ * boolSign (x k₂))
              = ∑ k₁ : BitVecN n,
                  (rtDelta n * (hadamard n ip k₁ * boolSign (x k₁))) *
                    (rtDelta n * ∑ k₂ : BitVecN n, hadamard n iq k₂ * boolSign (x k₂)) := by
                  rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ k₁ : BitVecN n, rtDelta n ^ 2 * ∑ k₂ : BitVecN n,
                  (hadamard n ip k₁ * hadamard n iq k₂) * (boolSign (x k₁) * boolSign (x k₂)) := by
                  congr 1; funext k₁; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                  congr 1; funext k₂; ring
          _ = rtDelta n ^ 2 * ∑ k₁ : BitVecN n, ∑ k₂ : BitVecN n,
                  (hadamard n ip k₁ * hadamard n iq k₂) * (boolSign (x k₁) * boolSign (x k₂)) := by
                  rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [uniformExpect_mul_const]
      have hswap :
          uniformExpect (fun x : BitVecN n → Bool =>
            ∑ k₁ : BitVecN n, ∑ k₂ : BitVecN n,
              (hadamard n ip k₁ * hadamard n iq k₂) * (boolSign (x k₁) * boolSign (x k₂))) =
          ∑ k₁ : BitVecN n, ∑ k₂ : BitVecN n,
            (hadamard n ip k₁ * hadamard n iq k₂) *
              uniformExpect (fun x : BitVecN n → Bool => boolSign (x k₁) * boolSign (x k₂)) := by
        unfold uniformExpect
        rw [Finset.sum_comm, Finset.mul_sum]
        congr 1; funext k₁
        rw [Finset.sum_comm, Finset.mul_sum]
        congr 1; funext k₂
        rw [← Finset.mul_sum]; ring
      rw [hswap]
      simp_rw [uniformExpect_coord_sign_mul]
      have hdiag :
          ∑ k₁ : BitVecN n, ∑ k₂ : BitVecN n,
            (hadamard n ip k₁ * hadamard n iq k₂) * (if k₁ = k₂ then (1 : ℝ) else 0) =
            ∑ k : BitVecN n, hadamard n ip k * hadamard n k iq := by
        congr 1; funext k₁; simp [hadamard_comm n iq k₁]
      rw [hdiag, hadamard_orthog, ite_eq_right hne, mul_zero]
    rw [show uniformExpect (fun x => stepZ n x (true, ip) * stepZ n x (true, iq)) =
      uniformExpect (fun x => stepZ n x (true, ip) * stepZ n x (true, iq) - r1 x * r2 x) by
        rw [uniformExpect_sub, hraw0, sub_zero]]
    calc
      |uniformExpect (fun x => stepZ n x (true, ip) * stepZ n x (true, iq) - r1 x * r2 x)|
          ≤ uniformExpect (fun x =>
              |stepZ n x (true, ip) * stepZ n x (true, iq) - r1 x * r2 x|) :=
            abs_uniformExpect_le _
      _ ≤ uniformExpect (fun x : BitVecN n → Bool =>
            (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
              ((if rtM n < |hadamardApply n (fun k => boolSign (x k)) ip| then (1 : ℝ) else 0) +
               (if rtM n < |hadamardApply n (fun k => boolSign (x k)) iq| then (1 : ℝ) else 0))) := by
            apply uniformExpect_mono; intro x
            have hident :
                stepZ n x (true, ip) * stepZ n x (true, iq) - r1 x * r2 x =
                  (stepZ n x (true, ip) - r1 x) * stepZ n x (true, iq) +
                  r1 x * (stepZ n x (true, iq) - r2 x) := by ring
            have hr1_le : |r1 x| ≤ rtDelta n * Real.sqrt (2 ^ n : ℝ) := by
              simp only [r1, abs_mul, abs_of_nonneg hdpos.le]
              exact mul_le_mul_of_nonneg_left (abs_hadamardApply_boolSign_le n x ip) hdpos.le
            have hr2_le : |r2 x| ≤ rtDelta n * Real.sqrt (2 ^ n : ℝ) := by
              simp only [r2, abs_mul, abs_of_nonneg hdpos.le]
              exact mul_le_mul_of_nonneg_left (abs_hadamardApply_boolSign_le n x iq) hdpos.le
            have hz2_le : |stepZ n x (true, iq)| ≤ rtDelta n * Real.sqrt (2 ^ n : ℝ) := by
              have hle : |trunc (rtM n * rtDelta n) (r2 x)| ≤ |r2 x| := by
                by_cases hc : rtM n * rtDelta n < |r2 x|
                · exact (abs_trunc_le (mul_nonneg hMpos.le hdpos.le) (r2 x)).trans hc.le
                · rw [trunc_eq_self (le_of_not_gt hc)]
              exact hle.trans hr2_le
            have hd1 : |stepZ n x (true, ip) - r1 x| ≤
                if rtM n < |hadamardApply n (fun k => boolSign (x k)) ip|
                then rtDelta n * Real.sqrt (2 ^ n : ℝ) else 0 := by
              rw [abs_sub_comm]
              have hcond : (rtM n * rtDelta n < |r1 x|) ↔
                  (rtM n < |hadamardApply n (fun k => boolSign (x k)) ip|) := by
                simp only [r1, abs_mul, abs_of_nonneg hdpos.le]
                rw [mul_comm (rtM n) (rtDelta n)]
                exact mul_lt_mul_iff_right₀ hdpos
              calc
                |r1 x - stepZ n x (true, ip)|
                    ≤ if rtM n * rtDelta n < |r1 x| then |r1 x| else 0 :=
                      abs_sub_trunc_le (mul_nonneg hMpos.le hdpos.le) (r1 x)
                _ ≤ if rtM n < |hadamardApply n (fun k => boolSign (x k)) ip|
                    then rtDelta n * Real.sqrt (2 ^ n : ℝ) else 0 := by
                      simp only [hcond]; split_ifs
                      · exact hr1_le
                      · exact le_rfl
            have hd2 : |stepZ n x (true, iq) - r2 x| ≤
                if rtM n < |hadamardApply n (fun k => boolSign (x k)) iq|
                then rtDelta n * Real.sqrt (2 ^ n : ℝ) else 0 := by
              rw [abs_sub_comm]
              have hcond : (rtM n * rtDelta n < |r2 x|) ↔
                  (rtM n < |hadamardApply n (fun k => boolSign (x k)) iq|) := by
                simp only [r2, abs_mul, abs_of_nonneg hdpos.le]
                rw [mul_comm (rtM n) (rtDelta n)]
                exact mul_lt_mul_iff_right₀ hdpos
              calc
                |r2 x - stepZ n x (true, iq)|
                    ≤ if rtM n * rtDelta n < |r2 x| then |r2 x| else 0 :=
                      abs_sub_trunc_le (mul_nonneg hMpos.le hdpos.le) (r2 x)
                _ ≤ if rtM n < |hadamardApply n (fun k => boolSign (x k)) iq|
                    then rtDelta n * Real.sqrt (2 ^ n : ℝ) else 0 := by
                      simp only [hcond]; split_ifs
                      · exact hr2_le
                      · exact le_rfl
            have hsqN : (rtDelta n * Real.sqrt (2 ^ n : ℝ)) *
                (rtDelta n * Real.sqrt (2 ^ n : ℝ)) = rtDelta n ^ 2 * (2 ^ n : ℝ) := by
              have := Real.mul_self_sqrt hNpos.le
              nlinarith
            calc
              |stepZ n x (true, ip) * stepZ n x (true, iq) - r1 x * r2 x|
                  ≤ |(stepZ n x (true, ip) - r1 x) * stepZ n x (true, iq)| +
                    |r1 x * (stepZ n x (true, iq) - r2 x)| := by
                      rw [hident]; exact abs_add_le _ _
              _ = |stepZ n x (true, ip) - r1 x| * |stepZ n x (true, iq)| +
                  |r1 x| * |stepZ n x (true, iq) - r2 x| := by rw [abs_mul, abs_mul]
              _ ≤ (if rtM n < |hadamardApply n (fun k => boolSign (x k)) ip|
                    then rtDelta n * Real.sqrt (2 ^ n : ℝ) else 0) *
                      (rtDelta n * Real.sqrt (2 ^ n : ℝ)) +
                  (rtDelta n * Real.sqrt (2 ^ n : ℝ)) *
                    (if rtM n < |hadamardApply n (fun k => boolSign (x k)) iq|
                    then rtDelta n * Real.sqrt (2 ^ n : ℝ) else 0) :=
                  add_le_add
                    (mul_le_mul hd1 hz2_le (abs_nonneg _) (by split_ifs <;> positivity))
                    (mul_le_mul hr1_le hd2 (abs_nonneg _) (by positivity))
              _ = (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
                    ((if rtM n < |hadamardApply n (fun k => boolSign (x k)) ip|
                      then (1 : ℝ) else 0) +
                     (if rtM n < |hadamardApply n (fun k => boolSign (x k)) iq|
                      then (1 : ℝ) else 0)) := by
                  split_ifs <;> linarith
      _ = (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
            (uniformExpect (fun x : BitVecN n → Bool =>
                if rtM n < |hadamardApply n (fun k => boolSign (x k)) ip|
                then (1 : ℝ) else 0) +
             uniformExpect (fun x : BitVecN n → Bool =>
                if rtM n < |hadamardApply n (fun k => boolSign (x k)) iq|
                then (1 : ℝ) else 0)) := by
            rw [uniformExpect_mul_const, uniformExpect_add]
      _ ≤ (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
            (2 * ((2 ^ n : ℝ) ^ 8)⁻¹ + 2 * ((2 ^ n : ℝ) ^ 8)⁻¹) := by
            have h1 := hadamard_boolSign_tail hn1 ip
            have h2 := hadamard_boolSign_tail hn1 iq
            exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 2 * rtDelta n ^ 2 * (2 * (2 ^ n : ℝ) * ((2 ^ n : ℝ) ^ 8)⁻¹) := by ring
      _ ≤ 2 * rtDelta n ^ 2 * (2 ^ n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left htail_shrink (by positivity)
      _ ≤ 2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by
            rw [div_eq_mul_inv]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply inv_anti₀ hsqrt_pos
            have h1 : 1 ≤ Real.sqrt (2 ^ n : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
            nlinarith [Real.mul_self_sqrt hNpos.le]

/-- Single-step Forrelation lower bound:
`𝔼_x[forrelationReal n (Z_false x) (Z_true x)] ≥ δ(n)² / 2` for every `n ≥ 1`. -/
theorem stepZ_forrelation_ge {n : Nat} (hn : 1 ≤ n) :
    rtDelta n ^ 2 / 2 ≤
      uniformExpect (fun x : BitVecN n → Bool =>
        forrelationReal n (fun i => stepZ n x (false, i)) (fun j => stepZ n x (true, j))) := by
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hdpos : 0 < rtDelta n := rtDelta_pos hn
  have hMpos : 0 < rtM n := rtM_pos hn
  have hNge2 : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    exact_mod_cast this
  have hrew : ∀ x : BitVecN n → Bool,
      forrelationReal n (fun i => stepZ n x (false, i)) (fun j => stepZ n x (true, j)) =
        (2 ^ n : ℝ)⁻¹ * ∑ j : BitVecN n,
          (rtDelta n * hadamardApply n (fun i => boolSign (x i)) j) *
            stepZ n x (true, j) := by
    intro x
    unfold forrelationReal stepZ hadamardApply
    congr 1
    rw [Finset.sum_comm]
    congr 1; funext j
    rw [Finset.mul_sum, Finset.sum_mul]
    congr 1; funext i
    rw [hadamard_comm n j i]; ring
  simp_rw [hrew]
  have hpt : ∀ x : BitVecN n → Bool,
      rtDelta n ^ 2 - (2 ^ n : ℝ)⁻¹ * ∑ j : BitVecN n,
          (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
            (if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0) ≤
        (2 ^ n : ℝ)⁻¹ * ∑ j : BitVecN n,
          (rtDelta n * hadamardApply n (fun i => boolSign (x i)) j) *
            stepZ n x (true, j) := by
    intro x
    have hnorm : ∑ j : BitVecN n,
        (rtDelta n * hadamardApply n (fun i => boolSign (x i)) j) ^ 2 =
        rtDelta n ^ 2 * (2 ^ n : ℝ) := by
      simp_rw [mul_pow, ← Finset.mul_sum, hadamardApply_norm_sq, boolSign_sq]
      simp [card_bitVecN]
    have hsum_ge :
        ∑ j : BitVecN n, (rtDelta n * hadamardApply n (fun i => boolSign (x i)) j) ^ 2 -
        ∑ j : BitVecN n, (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
            (if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0) ≤
          ∑ j : BitVecN n,
            (rtDelta n * hadamardApply n (fun i => boolSign (x i)) j) *
              stepZ n x (true, j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro j _
      let u := rtDelta n * hadamardApply n (fun i => boolSign (x i)) j
      have htr := mul_trunc_ge (mul_nonneg hMpos.le hdpos.le) u
      have hcond : (rtM n * rtDelta n < |u|) ↔
          (rtM n < |hadamardApply n (fun i => boolSign (x i)) j|) := by
        simp only [u, abs_mul, abs_of_nonneg hdpos.le]
        rw [mul_comm (rtM n) (rtDelta n)]
        exact mul_lt_mul_iff_right₀ hdpos
      have hu2 : u ^ 2 ≤ rtDelta n ^ 2 * (2 ^ n : ℝ) := by
        have habs : |u| ≤ rtDelta n * Real.sqrt (2 ^ n : ℝ) := by
          simp only [u, abs_mul, abs_of_nonneg hdpos.le]
          exact mul_le_mul_of_nonneg_left (abs_hadamardApply_boolSign_le n x j) hdpos.le
        have h1 := abs_le.mp habs
        have hsq : u ^ 2 ≤ (rtDelta n * Real.sqrt (2 ^ n : ℝ)) ^ 2 := by nlinarith
        have hsq2 : (rtDelta n * Real.sqrt (2 ^ n : ℝ)) ^ 2 = rtDelta n ^ 2 * (2 ^ n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hNpos.le]
        linarith
      have hsub : (if rtM n * rtDelta n < |u| then u ^ 2 else 0) ≤
          (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
            (if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0) := by
        simp only [hcond]; split_ifs
        · linarith
        · linarith
      dsimp only [stepZ]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hNpos.le)
    rw [mul_sub, hnorm] at hmul
    have hsimp : (2 ^ n : ℝ)⁻¹ * (rtDelta n ^ 2 * (2 ^ n : ℝ)) = rtDelta n ^ 2 := by
      field_simp [hNpos.ne']
    rw [hsimp] at hmul
    exact hmul
  have hexp_pt := uniformExpect_mono hpt
  rw [uniformExpect_sub, uniformExpect_const] at hexp_pt
  have herr_le :
      uniformExpect (fun x : BitVecN n → Bool =>
        (2 ^ n : ℝ)⁻¹ * ∑ j : BitVecN n,
          (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
            (if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0)) ≤
        rtDelta n ^ 2 / 2 := by
    have hswap :
        uniformExpect (fun x : BitVecN n → Bool =>
          (2 ^ n : ℝ)⁻¹ * ∑ j : BitVecN n,
            (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
              (if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0)) =
          rtDelta n ^ 2 * ∑ j : BitVecN n,
            uniformExpect (fun x : BitVecN n → Bool =>
              if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0) := by
      unfold uniformExpect
      have hinner : ∀ x : BitVecN n → Bool,
          (2 ^ n : ℝ)⁻¹ * ∑ j : BitVecN n,
            (rtDelta n ^ 2 * (2 ^ n : ℝ)) *
              (if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0) =
            rtDelta n ^ 2 * ∑ j : BitVecN n,
              (if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0) := by
        intro x; rw [← Finset.mul_sum]; field_simp [hNpos.ne']
      simp_rw [hinner]
      rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]; ring
    rw [hswap]
    calc
      rtDelta n ^ 2 * ∑ j : BitVecN n,
          uniformExpect (fun x : BitVecN n → Bool =>
            if rtM n < |hadamardApply n (fun i => boolSign (x i)) j| then (1 : ℝ) else 0)
          ≤ rtDelta n ^ 2 * ∑ _j : BitVecN n, (2 * ((2 ^ n : ℝ) ^ 8)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ => hadamard_boolSign_tail hn j) (sq_nonneg _)
      _ = rtDelta n ^ 2 * (2 * (2 ^ n : ℝ) * ((2 ^ n : ℝ) ^ 8)⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, card_bitVecN, nsmul_eq_mul]
            push_cast; ring
      _ ≤ rtDelta n ^ 2 * (1 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            have hpow : (2 : ℝ) ^ 8 ≤ (2 ^ n : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hNge2 8
            have hpow2 : (2 ^ n : ℝ) ^ 2 ≤ (2 ^ n : ℝ) ^ 8 :=
              pow_le_pow_right₀ (by linarith) (by omega)
            have h4 : 4 * (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) ^ 8 := by
              have h3 : (2 ^ n : ℝ) ^ 3 ≤ (2 ^ n : ℝ) ^ 8 :=
                pow_le_pow_right₀ (by linarith) (by omega)
              nlinarith
            linarith
      _ = rtDelta n ^ 2 / 2 := by ring
  linarith

/-- Stopped walk `stoppedWalk n ωs m : ForrCoord n → ℝ`: starts at `0`, adds `stepZ n (ωs m)`
whenever `‖W_m‖_∞ ≤ 1 / 2`, and freezes permanently once any coordinate exceeds `1 / 2`. -/
noncomputable def stoppedWalk (n : Nat) (ωs : Fin (rtSteps n) → (BitVecN n → Bool)) :
    Nat → ForrCoord n → ℝ
  | 0 => fun _ => 0
  | m + 1 =>
      let prev := stoppedWalk n ωs m
      if hm : m < rtSteps n then
        if ∀ p : ForrCoord n, |prev p| ≤ 1 / 2 then
          fun p => prev p + stepZ n (ωs ⟨m, hm⟩) p
        else prev
      else prev

/-- `stoppedWalk n ωs m` depends only on coordinates `< m` of `ωs`. -/
theorem stoppedWalk_congr_lt (n : Nat) (ωs₁ ωs₂ : Fin (rtSteps n) → (BitVecN n → Bool)) :
    ∀ m : Nat, (∀ j : Fin (rtSteps n), j.1 < m → ωs₁ j = ωs₂ j) →
      stoppedWalk n ωs₁ m = stoppedWalk n ωs₂ m
  | 0, _ => rfl
  | m + 1, h => by
      have hprev := stoppedWalk_congr_lt n ωs₁ ωs₂ m (fun j hj => h j (Nat.lt_succ_of_lt hj))
      simp only [stoppedWalk]
      rw [hprev]
      split_ifs with hm
      · rw [h ⟨m, hm⟩ (Nat.lt_succ_self m)]
      · rfl
      · rfl

/-- Deterministic `[-1, 1]` invariant: `|stoppedWalk n ωs m p| ≤ 1` for every `m`, `ωs`, `p`. -/
theorem stoppedWalk_abs_le_one {n : Nat} (hn : 1 ≤ n)
    (ωs : Fin (rtSteps n) → (BitVecN n → Bool)) :
    ∀ m p, |stoppedWalk n ωs m p| ≤ 1
  | 0, _ => by simp [stoppedWalk]
  | m + 1, p => by
      simp only [stoppedWalk]
      split_ifs with hm halive
      · calc
          |stoppedWalk n ωs m p + stepZ n (ωs ⟨m, hm⟩) p|
              ≤ |stoppedWalk n ωs m p| + |stepZ n (ωs ⟨m, hm⟩) p| := abs_add_le _ _
          _ ≤ 1 / 2 + rtM n * rtDelta n :=
              add_le_add (halive p) (stepZ_linf_bound hn _ p)
          _ ≤ 1 / 2 + 1 / 2 := by linarith [rtM_mul_rtDelta_le_half hn]
          _ = 1 := by norm_num
      · exact stoppedWalk_abs_le_one hn ωs m p
      · exact stoppedWalk_abs_le_one hn ωs m p

/-- If the unstuck partial sums stay within `[-1/2, 1/2]` at every prefix `k < m`, then
`stoppedWalk` equals the unstuck partial sum and stays alive. -/
theorem stoppedWalk_eq_partialSum_of_bounded (n : Nat)
    (ωs : Fin (rtSteps n) → (BitVecN n → Bool)) :
    ∀ m : Nat, m ≤ rtSteps n →
      (∀ k : Fin (rtSteps n), k.1 < m → ∀ p : ForrCoord n,
        |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
          stepZ n (ωs j) p| ≤ 1 / 2) →
      (∀ p : ForrCoord n,
        stoppedWalk n ωs m p =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j.1 < m), stepZ n (ωs j) p) ∧
      (∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2)
  | 0, _, _ => by
      constructor
      · intro p; simp [stoppedWalk]
      · intro p; simp [stoppedWalk]
  | m + 1, hm, hbd => by
      have hm_lt : m < rtSteps n := hm
      have ih := stoppedWalk_eq_partialSum_of_bounded n ωs m (Nat.le_of_succ_le hm)
        (fun k hk p => hbd k (Nat.lt_succ_of_lt hk) p)
      have heq : ∀ p : ForrCoord n,
          stoppedWalk n ωs (m + 1) p =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j.1 < m + 1),
              stepZ n (ωs j) p := by
        intro p
        simp only [stoppedWalk, hm_lt, ↓reduceDIte]
        rw [ite_eq_left ih.2, ih.1 p]
        have hfilt :
            Finset.univ.filter (fun j : Fin (rtSteps n) => j.1 < m + 1) =
              insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun j : Fin (rtSteps n) => j.1 < m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hm_lt⟩ : Fin (rtSteps n)) ∉
            Finset.univ.filter (fun j : Fin (rtSteps n) => j.1 < m) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem, add_comm]
      refine ⟨heq, fun p => ?_⟩
      rw [heq p]
      have hfilt2 :
          Finset.univ.filter (fun j : Fin (rtSteps n) => j.1 < m + 1) =
            Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ (⟨m, hm_lt⟩ : Fin (rtSteps n))) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
      rw [hfilt2]
      exact hbd ⟨m, hm_lt⟩ (Nat.lt_succ_self m) p

/-- **Alive-Walk Probability Bound:** for every `n ≥ 2` and every `m ≤ rtSteps n`, the stopped
walk remains inside `[-1/2, 1/2]^{2N}` at step `m` with probability at least `1 / 2`. -/
theorem stoppedWalk_alive_prob_ge {n : Nat} (hn : 2 ≤ n) (m : Nat) (hm : m ≤ rtSteps n) :
    (1 / 2 : ℝ) ≤
      uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
        if ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2 then (1 : ℝ) else 0) := by
  have hn1 : 1 ≤ n := by omega
  have hdpos : 0 < rtDelta n := rtDelta_pos hn1
  have hMpos : 0 < rtM n := rtM_pos hn1
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  -- Complement bound: probability of being frozen is at most `1 / 2`.
  have hcomp :
      uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
        if ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2 then (1 : ℝ) else 0) +
      uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
        if ¬ ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2 then (1 : ℝ) else 0) = 1 := by
    rw [← uniformExpect_add]
    have h1 : ∀ ωs : Fin (rtSteps n) → (BitVecN n → Bool),
        (if ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2 then (1 : ℝ) else 0) +
        (if ¬ ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2 then (1 : ℝ) else 0) = 1 := by
      intro ωs; split_ifs <;> norm_num
    simp_rw [h1]; exact uniformExpect_const 1
  -- Union bound over `p : ForrCoord n` + Lévy maximal inequality + symmetric Hoeffding.
  have hper_p : ∀ p : ForrCoord n,
      uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
        if ∃ k : Fin (rtSteps n),
          1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
            stepZ n (ωs j) p|
        then (1 : ℝ) else 0) ≤ 4 * ((2 ^ n : ℝ) ^ 4)⁻¹ := by
    intro p
    have hlevy := levy_maximal_inequality (Ω := BitVecN n → Bool) (t := rtSteps n)
      negVec negVec_invol (fun x => stepZ n x p) (fun x => stepZ_symm hn1 x p) (1 / 2)
    have hhoeff := symm_hoeffding_tail (Ω := BitVecN n → Bool) (m := rtSteps n)
      (rtSteps_pos n) negVec negVec_invol (fun _ x => stepZ n x p)
      (fun _ x => stepZ_symm hn1 x p)
      (B := rtM n * rtDelta n) (mul_pos hMpos hdpos)
      (fun _ x => stepZ_linf_bound hn1 x p) (a := 1 / 2) (by norm_num)
    have hexp_eq :
        -(1 / 2 : ℝ) ^ 2 / (2 * (rtSteps n : ℝ) * (rtM n * rtDelta n) ^ 2) =
          -((4 * n : Nat) : ℝ) := by
      have htd := rtSteps_mul_rtDelta_sq hn1
      have hM2 := rtM_sq n
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsteps_ne : (rtSteps n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := rtSteps_pos n; omega)
      have hmul : 2 * (rtSteps n : ℝ) * (rtM n * rtDelta n) ^ 2 =
          2 * rtM n ^ 2 * ((rtSteps n : ℝ) * rtDelta n ^ 2) := by ring
      rw [hmul, htd, hM2]
      unfold rtEps
      push_cast
      field_simp [hne]
      ring
    rw [hexp_eq] at hhoeff
    calc
      uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
          if ∃ k : Fin (rtSteps n),
            1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
              stepZ n (ωs j) p|
          then (1 : ℝ) else 0)
          ≤ 2 * (2 * Real.exp (-((4 * n : Nat) : ℝ))) :=
            hlevy.trans (mul_le_mul_of_nonneg_left hhoeff (by norm_num))
      _ ≤ 4 * ((2 : ℝ) ^ (4 * n))⁻¹ := by
            have := exp_neg_nat_le_inv_two_pow (4 * n)
            linarith
      _ = 4 * ((2 ^ n : ℝ) ^ 4)⁻¹ := by
            congr 2; rw [← pow_mul, mul_comm]
  have hbad_le :
      uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
        if ¬ ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2 then (1 : ℝ) else 0) ≤
        1 / 2 := by
    have hpt : ∀ ωs : Fin (rtSteps n) → (BitVecN n → Bool),
        (if ¬ ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2 then (1 : ℝ) else 0) ≤
          ∑ p : ForrCoord n,
            if ∃ k : Fin (rtSteps n),
              1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
                stepZ n (ωs j) p|
            then (1 : ℝ) else 0 := by
      intro ωs
      by_cases halive : ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2
      · rw [ite_eq_right (not_not.mpr halive)]
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
      · rw [ite_eq_left halive]
        have hex : ∃ p : ForrCoord n, ∃ k : Fin (rtSteps n),
            1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
              stepZ n (ωs j) p| := by
          by_contra hall
          push Not at hall
          exact halive (stoppedWalk_eq_partialSum_of_bounded n ωs m hm
            (fun k _ p => hall p k)).2
        obtain ⟨p₀, hp₀⟩ := hex
        calc
          (1 : ℝ) = if ∃ k : Fin (rtSteps n),
              1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
                stepZ n (ωs j) p₀|
            then (1 : ℝ) else 0 := (ite_eq_left hp₀).symm
          _ ≤ ∑ p : ForrCoord n,
                if ∃ k : Fin (rtSteps n),
                  1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
                    stepZ n (ωs j) p|
                then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun p : ForrCoord n =>
                  if ∃ k : Fin (rtSteps n),
                    1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
                      stepZ n (ωs j) p|
                  then (1 : ℝ) else 0)
                (fun p _ => by split_ifs <;> norm_num) (Finset.mem_univ p₀)
    have hswap :
        uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
          ∑ p : ForrCoord n,
            if ∃ k : Fin (rtSteps n),
              1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
                stepZ n (ωs j) p|
            then (1 : ℝ) else 0) =
        ∑ p : ForrCoord n,
          uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
            if ∃ k : Fin (rtSteps n),
              1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
                stepZ n (ωs j) p|
            then (1 : ℝ) else 0) := by
      unfold uniformExpect; rw [Finset.sum_comm, Finset.mul_sum]
    have hNge4 : (4 : ℝ) ≤ (2 ^ n : ℝ) := by
      have : 4 ≤ 2 ^ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      exact_mod_cast this
    have hmono := uniformExpect_mono hpt
    rw [hswap] at hmono
    calc
      uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
          if ¬ ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2 then (1 : ℝ) else 0)
          ≤ ∑ p : ForrCoord n,
              uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
                if ∃ k : Fin (rtSteps n),
                  1 / 2 < |∑ j ∈ Finset.univ.filter (fun j : Fin (rtSteps n) => j ≤ k),
                    stepZ n (ωs j) p|
                then (1 : ℝ) else 0) := hmono
      _ ≤ ∑ _p : ForrCoord n, (4 * ((2 ^ n : ℝ) ^ 4)⁻¹) :=
            Finset.sum_le_sum fun p _ => hper_p p
      _ = 8 * (2 ^ n : ℝ) * ((2 ^ n : ℝ) ^ 4)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, card_forrCoord, nsmul_eq_mul]
            push_cast; ring
      _ ≤ 1 / 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            have hN3 : (64 : ℝ) ≤ (2 ^ n : ℝ) ^ 3 := by
              have : (4 : ℝ) ^ 3 ≤ (2 ^ n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hNge4 3
              linarith
            have hN4 : 16 * (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) ^ 4 := by
              have : (2 ^ n : ℝ) ^ 4 = (2 ^ n : ℝ) * (2 ^ n : ℝ) ^ 3 := by ring
              nlinarith
            linarith
  linarith

/-- Expectation factorization lemma: if `F` depends only on coordinates `< m` of `ωs : Fin t → Ω`
and `G` depends only on coordinate `m`, then `𝔼[F · G] = 𝔼[F] · 𝔼[G]`. -/
theorem uniformExpect_split_coord {Ω : Type} [Fintype Ω] [Nonempty Ω] {t : Nat}
    (j₀ : Fin t) (F : (Fin t → Ω) → ℝ)
    (hF : ∀ ωs₁ ωs₂ : Fin t → Ω, (∀ j, j ≠ j₀ → ωs₁ j = ωs₂ j) → F ωs₁ = F ωs₂)
    (G : Ω → ℝ) :
    uniformExpect (fun ωs : Fin t → Ω => F ωs * G (ωs j₀)) =
      uniformExpect F * uniformExpect G := by
  let e : (Fin t → Ω) ≃ (Ω × ({j : Fin t // j ≠ j₀} → Ω)) :=
    { toFun := fun ωs => (ωs j₀, fun j => ωs j.1)
      invFun := fun p j => if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
      left_inv := fun ωs => by funext j; dsimp only; split_ifs with h; exact h ▸ rfl; rfl
      right_inv := fun p => by
        ext
        · simp
        · rename_i j; simp [j.2] }
  have hcard : (Fintype.card (Fin t → Ω) : ℝ) =
      (Fintype.card Ω : ℝ) * (Fintype.card ({j : Fin t // j ≠ j₀} → Ω) : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hF_indep : ∀ (a b : Ω) (rest : {j : Fin t // j ≠ j₀} → Ω),
      F (e.symm (a, rest)) = F (e.symm (b, rest)) := by
    intro a b rest
    apply hF; intro j hj; simp [e, hj]
  obtain ⟨a₀⟩ := ‹Nonempty Ω›
  have hsum_FG :
      ∑ ωs : Fin t → Ω, F ωs * G (ωs j₀) =
        (∑ rest : {j : Fin t // j ≠ j₀} → Ω, F (e.symm (a₀, rest))) * (∑ a : Ω, G a) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    simp_rw [Finset.sum_mul]
    congr 1; funext rest
    rw [Finset.mul_sum]
    congr 1; funext a
    have hv : e.symm (a, rest) j₀ = a := by simp [e]
    rw [hv, hF_indep a a₀ rest]
  have hsum_F :
      ∑ ωs : Fin t → Ω, F ωs =
        (Fintype.card Ω : ℝ) * ∑ rest : {j : Fin t // j ≠ j₀} → Ω, F (e.symm (a₀, rest)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    have hinner : ∀ rest : {j : Fin t // j ≠ j₀} → Ω,
        ∑ a : Ω, F (e.symm (a, rest)) = (Fintype.card Ω : ℝ) * F (e.symm (a₀, rest)) := by
      intro rest
      have h1 : ∀ a : Ω, F (e.symm (a, rest)) = F (e.symm (a₀, rest)) :=
        fun a => hF_indep a a₀ rest
      simp [h1]
    simp_rw [hinner, ← Finset.mul_sum]
  unfold uniformExpect
  rw [hsum_FG, hsum_F, hcard]
  have hcardO : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcardO]

/-- **Stopped-Walk Forrelation Lower Bound:**
`𝔼_ω[forrelationReal n (W_t false) (W_t true)] ≥ ε(n) / 4` for every `n ≥ 2`. -/
theorem stoppedWalk_expect_forrelation_ge {n : Nat} (hn : 2 ≤ n) :
    rtEps n / 4 ≤
      uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
        forrelationReal n
          (fun i => stoppedWalk n ωs (rtSteps n) (false, i))
          (fun j => stoppedWalk n ωs (rtSteps n) (true, j))) := by
  have hn1 : 1 ≤ n := by omega
  let ΦW : Nat → (Fin (rtSteps n) → (BitVecN n → Bool)) → ℝ :=
    fun m ωs => forrelationReal n
      (fun i => stoppedWalk n ωs m (false, i))
      (fun j => stoppedWalk n ωs m (true, j))
  -- Exact single-step telescoping expectation identity:
  -- `𝔼[Φ(W_{m+1}) - Φ(W_m)] = Pr[alive_m] * 𝔼[Φ(Z_m)]`.
  have hstep : ∀ m : Nat, m < rtSteps n →
      rtDelta n ^ 2 / 4 ≤ uniformExpect (ΦW (m + 1)) - uniformExpect (ΦW m) := by
    intro m hm
    rw [← uniformExpect_sub]
    let j₀ : Fin (rtSteps n) := ⟨m, hm⟩
    let alive : (Fin (rtSteps n) → (BitVecN n → Bool)) → ℝ :=
      fun ωs => if ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2 then 1 else 0
    have hdiff : ∀ ωs : Fin (rtSteps n) → (BitVecN n → Bool),
        ΦW (m + 1) ωs - ΦW m ωs =
          (2 ^ n : ℝ)⁻¹ * ∑ x : BitVecN n, ∑ y : BitVecN n, hadamard n x y *
            (alive ωs * stoppedWalk n ωs m (false, x) * stepZ n (ωs j₀) (true, y) +
             alive ωs * stoppedWalk n ωs m (true, y) * stepZ n (ωs j₀) (false, x)) +
          alive ωs * forrelationReal n
            (fun i => stepZ n (ωs j₀) (false, i))
            (fun j => stepZ n (ωs j₀) (true, j)) := by
      intro ωs
      by_cases hal : ∀ p : ForrCoord n, |stoppedWalk n ωs m p| ≤ 1 / 2
      · have hal1 : alive ωs = 1 := ite_eq_left hal
        have hstep_val : stoppedWalk n ωs (m + 1) =
            fun p => stoppedWalk n ωs m p + stepZ n (ωs j₀) p := by
          simp only [stoppedWalk, hm, ↓reduceDIte]
          exact ite_eq_left hal
        dsimp only [ΦW]
        rw [hstep_val, hal1, one_mul]
        unfold forrelationReal
        rw [← mul_add, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine congrArg ((2 ^ n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => ?_)
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      · have hal0 : alive ωs = 0 := ite_eq_right hal
        have hstep_val : stoppedWalk n ωs (m + 1) = stoppedWalk n ωs m := by
          simp only [stoppedWalk, hm, ↓reduceDIte]
          exact ite_eq_right hal
        dsimp only [ΦW]
        rw [hstep_val, hal0]
        simp
    simp_rw [hdiff]
    rw [uniformExpect_add]
    -- The two cross terms vanish because `𝔼[stepZ n _ p] = 0` and `W_m` is independent of `ωs j₀`.
    have hcross0 :
        uniformExpect (fun ωs =>
          (2 ^ n : ℝ)⁻¹ * ∑ x : BitVecN n, ∑ y : BitVecN n, hadamard n x y *
            (alive ωs * stoppedWalk n ωs m (false, x) * stepZ n (ωs j₀) (true, y) +
             alive ωs * stoppedWalk n ωs m (true, y) * stepZ n (ωs j₀) (false, x))) = 0 := by
      rw [uniformExpect_mul_const]
      have hswap :
          uniformExpect (fun ωs =>
            ∑ x : BitVecN n, ∑ y : BitVecN n, hadamard n x y *
              (alive ωs * stoppedWalk n ωs m (false, x) * stepZ n (ωs j₀) (true, y) +
               alive ωs * stoppedWalk n ωs m (true, y) * stepZ n (ωs j₀) (false, x))) =
          ∑ x : BitVecN n, ∑ y : BitVecN n, hadamard n x y *
            (uniformExpect (fun ωs =>
                (alive ωs * stoppedWalk n ωs m (false, x)) * stepZ n (ωs j₀) (true, y)) +
             uniformExpect (fun ωs =>
                (alive ωs * stoppedWalk n ωs m (true, y)) * stepZ n (ωs j₀) (false, x))) := by
        unfold uniformExpect
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        ring
      rw [hswap]
      have hall0 : ∀ x y : BitVecN n,
          uniformExpect (fun ωs =>
              (alive ωs * stoppedWalk n ωs m (false, x)) * stepZ n (ωs j₀) (true, y)) +
          uniformExpect (fun ωs =>
              (alive ωs * stoppedWalk n ωs m (true, y)) * stepZ n (ωs j₀) (false, x)) = 0 := by
        intro x y
        have hind1 : ∀ ωs₁ ωs₂, (∀ j, j ≠ j₀ → ωs₁ j = ωs₂ j) →
            alive ωs₁ * stoppedWalk n ωs₁ m (false, x) =
              alive ωs₂ * stoppedWalk n ωs₂ m (false, x) := by
          intro ωs₁ ωs₂ h
          have heq := stoppedWalk_congr_lt n ωs₁ ωs₂ m
            (fun j hj => h j (fun hjeq => by rw [hjeq] at hj; exact Nat.lt_irrefl m hj))
          simp [alive, heq]
        have hind2 : ∀ ωs₁ ωs₂, (∀ j, j ≠ j₀ → ωs₁ j = ωs₂ j) →
            alive ωs₁ * stoppedWalk n ωs₁ m (true, y) =
              alive ωs₂ * stoppedWalk n ωs₂ m (true, y) := by
          intro ωs₁ ωs₂ h
          have heq := stoppedWalk_congr_lt n ωs₁ ωs₂ m
            (fun j hj => h j (fun hjeq => by rw [hjeq] at hj; exact Nat.lt_irrefl m hj))
          simp [alive, heq]
        rw [uniformExpect_split_coord j₀ _ hind1 (fun z => stepZ n z (true, y)),
          uniformExpect_split_coord j₀ _ hind2 (fun z => stepZ n z (false, x)),
          stepZ_expect_zero hn1, stepZ_expect_zero hn1]
        ring
      simp [hall0]
    rw [hcross0, zero_add]
    have hind_alive : ∀ ωs₁ ωs₂, (∀ j, j ≠ j₀ → ωs₁ j = ωs₂ j) → alive ωs₁ = alive ωs₂ := by
      intro ωs₁ ωs₂ h
      have heq := stoppedWalk_congr_lt n ωs₁ ωs₂ m
        (fun j hj => h j (fun hjeq => by rw [hjeq] at hj; exact Nat.lt_irrefl m hj))
      simp [alive, heq]
    rw [uniformExpect_split_coord j₀ alive hind_alive
      (fun z => forrelationReal n (fun i => stepZ n z (false, i)) (fun j => stepZ n z (true, j)))]
    have halive_ge := stoppedWalk_alive_prob_ge hn m (Nat.le_of_lt hm)
    have hstep_ge := stepZ_forrelation_ge hn1
    have hd2_nn : 0 ≤ rtDelta n ^ 2 / 2 := by positivity
    nlinarith
  -- Sum the telescoping inequality over `m = 0, ..., rtSteps n - 1`.
  have htele : ∀ k : Nat, k ≤ rtSteps n →
      (k : ℝ) * (rtDelta n ^ 2 / 4) ≤ uniformExpect (ΦW k) := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : uniformExpect (ΦW 0) = 0 := by
          have : ΦW 0 = fun _ => 0 := by
            funext ωs; simp [ΦW, forrelationReal, stoppedWalk]
          rw [this, uniformExpect_const]
        simp [h0]
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hst := hstep k hk
        push_cast; linarith
  have hfinal := htele (rtSteps n) (Nat.le_refl _)
  have htd := rtSteps_mul_rtDelta_sq hn1
  have hlhs : (rtSteps n : ℝ) * (rtDelta n ^ 2 / 4) = rtEps n / 4 := by
    rw [← mul_div_assoc, htd]
  linarith

/-- Randomized rounding probability mass function on `α → Bool` induced by `w : α → ℝ`
(`w ∈ [-1, 1]^α`): coordinates are independent with `𝔼[(-1)^{x_a}] = w a`. -/
noncomputable def roundPMF {α : Type} [Fintype α] (w : α → ℝ) (x : α → Bool) : ℝ :=
  ∏ a : α, (1 + boolSign (x a) * w a) / 2

/-- `roundPMF w x ≥ 0` whenever `∀ a, |w a| ≤ 1`. -/
theorem roundPMF_nonneg {α : Type} [Fintype α] {w : α → ℝ} (hw : ∀ a, |w a| ≤ 1)
    (x : α → Bool) : 0 ≤ roundPMF w x := by
  apply Finset.prod_nonneg; intro a _
  have h := abs_le.mp (hw a)
  cases x a <;> simp [boolSign] <;> linarith

/-- `roundPMF w` sums to `1` over all `x : α → Bool`. -/
theorem roundPMF_sum_eq_one {α : Type} [Fintype α] [DecidableEq α] (w : α → ℝ) :
    ∑ x : α → Bool, roundPMF w x = 1 := by
  unfold roundPMF
  rw [← Fintype.prod_sum (fun (a : α) (b : Bool) => (1 + boolSign b * w a) / 2)]
  apply Finset.prod_eq_one; intro a _
  simp [boolSign]; ring

/-- Exact multilinear moment identity for `roundPMF`:
`∑_x roundPMF w x * ∏_{a ∈ S} (-1)^{x_a} = ∏_{a ∈ S} w a`. -/
theorem roundPMF_expect_prod {α : Type} [Fintype α] [DecidableEq α] (w : α → ℝ) (S : Finset α) :
    ∑ x : α → Bool, roundPMF w x * (∏ a ∈ S, boolSign (x a)) = ∏ a ∈ S, w a := by
  have hcomb : ∀ x : α → Bool,
      roundPMF w x * (∏ a ∈ S, boolSign (x a)) =
        ∏ a : α, ((1 + boolSign (x a) * w a) / 2 * (if a ∈ S then boolSign (x a) else 1)) := by
    intro x
    unfold roundPMF
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hcomb]
  rw [← Fintype.prod_sum
    (fun (a : α) (b : Bool) => (1 + boolSign b * w a) / 2 * (if a ∈ S then boolSign b else 1))]
  have hinner : ∀ a : α,
      ∑ b : Bool, (1 + boolSign b * w a) / 2 * (if a ∈ S then boolSign b else 1) =
        if a ∈ S then w a else 1 := by
    intro a; split_ifs <;> (simp [boolSign]; ring)
  simp_rw [hinner, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Raz–Tal Finite Forrelation Distribution (`forrPMF n`):**
Mixture of `roundPMF (stoppedWalk n ωs (rtSteps n))` over uniform
`ωs : Fin (rtSteps n) → (BitVecN n → Bool)`. -/
noncomputable def forrPMF (n : Nat) (fg : ForrCoord n → Bool) : ℝ :=
  uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
    roundPMF (stoppedWalk n ωs (rtSteps n)) fg)

/-- `forrPMF n` is pointwise nonnegative for every `n ≥ 1`. -/
theorem forrPMF_nonneg {n : Nat} (hn : 1 ≤ n) (fg : ForrCoord n → Bool) :
    0 ≤ forrPMF n fg := by
  unfold forrPMF uniformExpect
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun ωs _ =>
      roundPMF_nonneg (fun p => stoppedWalk_abs_le_one hn ωs (rtSteps n) p) fg)

/-- `forrPMF n` sums to `1` over `ForrCoord n → Bool`. -/
theorem forrPMF_sum_eq_one (n : Nat) : ∑ fg : ForrCoord n → Bool, forrPMF n fg = 1 := by
  unfold forrPMF uniformExpect
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [roundPMF_sum_eq_one]
  have hpos : (Fintype.card (Fin (rtSteps n) → (BitVecN n → Bool)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos]

/-- Exact rounding expectation of `forrelationSlice` under any `w : ForrCoord n → ℝ`. -/
theorem roundPMF_expect_forrelation (n : Nat) (w : ForrCoord n → ℝ) :
    ∑ fg : ForrCoord n → Bool, roundPMF w fg * forrelationSlice n fg =
      forrelationReal n (fun x => w (false, x)) (fun y => w (true, y)) := by
  unfold forrelationSlice forrelation forrelationReal
  have hrew : ∀ fg : ForrCoord n → Bool,
      roundPMF w fg * ((2 ^ n : ℝ)⁻¹ * ∑ x : BitVecN n, ∑ y : BitVecN n,
        boolSign (fg (false, x)) * hadamard n x y * boolSign (fg (true, y))) =
      (2 ^ n : ℝ)⁻¹ * ∑ x : BitVecN n, ∑ y : BitVecN n,
        hadamard n x y * (roundPMF w fg *
          ∏ a ∈ ({(false, x), (true, y)} : Finset (ForrCoord n)), boolSign (fg a)) := by
    intro fg
    rw [← mul_assoc, mul_comm (roundPMF w fg), mul_assoc, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    have hne : ((false, x) : ForrCoord n) ≠ (true, y) := by simp
    rw [Finset.prod_pair hne]; ring
  simp_rw [hrew]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1; apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [← Finset.mul_sum, roundPMF_expect_prod]
  have hne : ((false, x) : ForrCoord n) ≠ (true, y) := by simp
  rw [Finset.prod_pair hne]; ring

/-- **Raz–Tal Forrelation Lower Bound under `forrPMF n`:**
`𝔼_{forrPMF n}[Φ] ≥ ε(n) / 4` for every `n ≥ 2`. -/
theorem forrPMF_expect_forrelation_ge {n : Nat} (hn : 2 ≤ n) :
    rtEps n / 4 ≤ ∑ fg : ForrCoord n → Bool, forrPMF n fg * forrelationSlice n fg := by
  have hswap :
      ∑ fg : ForrCoord n → Bool, forrPMF n fg * forrelationSlice n fg =
        uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
          forrelationReal n
            (fun x => stoppedWalk n ωs (rtSteps n) (false, x))
            (fun y => stoppedWalk n ωs (rtSteps n) (true, y))) := by
    unfold forrPMF uniformExpect
    have h1 : ∀ fg : ForrCoord n → Bool,
        ((Fintype.card (Fin (rtSteps n) → (BitVecN n → Bool)) : ℝ)⁻¹ *
          ∑ ωs : Fin (rtSteps n) → (BitVecN n → Bool),
            roundPMF (stoppedWalk n ωs (rtSteps n)) fg) * forrelationSlice n fg =
        (Fintype.card (Fin (rtSteps n) → (BitVecN n → Bool)) : ℝ)⁻¹ *
          ∑ ωs : Fin (rtSteps n) → (BitVecN n → Bool),
            roundPMF (stoppedWalk n ωs (rtSteps n)) fg * forrelationSlice n fg := by
      intro fg; rw [mul_assoc, Finset.sum_mul]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; apply Finset.sum_congr rfl; intro ωs _
    exact roundPMF_expect_forrelation n (stoppedWalk n ωs (rtSteps n))
  rw [hswap]
  exact stoppedWalk_expect_forrelation_ge hn

/-- **1-Query Quantum Advantage Separating `forrPMF n` from Uniform `U`:**
The 1-query `(n + 1)`-qubit quantum Forrelation algorithm accepts `forrPMF n` with probability
at least `1 / 2 + ε(n) / 8`, compared to `1 / 2` on the uniform distribution. -/
theorem quantum_forrelation_separation {n : Nat} (hn : 2 ≤ n) :
    rtEps n / 8 ≤
      (∑ fg : ForrCoord n → Bool, forrPMF n fg * forrelation1QueryAcceptProb n fg) -
        uniformExpect (forrelation1QueryAcceptProb n) := by
  rw [uniform_forrelation1Query_expect]
  have hrew :
      ∑ fg : ForrCoord n → Bool, forrPMF n fg * forrelation1QueryAcceptProb n fg =
        1 / 2 + (1 / 2) * ∑ fg : ForrCoord n → Bool, forrPMF n fg * forrelationSlice n fg := by
    have hpt : ∀ fg : ForrCoord n → Bool,
        forrPMF n fg * forrelation1QueryAcceptProb n fg =
          (1 / 2) * forrPMF n fg + (1 / 2) * (forrPMF n fg * forrelationSlice n fg) := by
      intro fg; rw [forrelation1QueryAcceptProb_eq]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, forrPMF_sum_eq_one]
    ring
  rw [hrew]
  linarith [forrPMF_expect_forrelation_ge hn]

end PNP.ForrelationQuantumQueryCore

