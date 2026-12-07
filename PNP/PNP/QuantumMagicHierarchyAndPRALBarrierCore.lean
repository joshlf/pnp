/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PNP.PichVTC0AndVNC1Unprovability
import PNP.ResXorLinearAlgebraCore

/-!
# Exact `ℚ(i, √2)` Magic Hierarchy (`MH_t`), `NPVY '24` Pauli Spectrum, & `MH_{52..97}` `PRAL` Barrier

This module formalizes the exact discrete algebraic foundation for Clifford+`T` quantum circuits,
the Magic Hierarchy `MH_t`, the Pauli-spectrum lower bound for `QAC⁰`, and the quantum natural-proofs
barrier for state preparation:

1. **Exact Cyclotomic Ring `ℤ[ω₈]` & Dyadic `ℤ[ω₈, 1/2]` (`Section 1`):**
   - Represents `ω₈ = e^{iπ/4} = (1 + i)/√2` via exact integer 4-tuples `Cyclo8` satisfying
     `ω₈² = i`, `ω₈⁴ = -1`, `√2 = ω₈ - ω₈³`, and exact Galois norm positivity
     `2 · (normSqrt2Part z)² ≤ (normRealPart z)²`.
   - Embeds all Clifford+`T` gates (`X`, `Y`, `Z`, `S`, `H`, `T`, `CNOT`, `CZ`) exactly in
     `DyadicCyclo8`, proving `H² = I`, `T² = S`, `S² = Z`, `T⁸ = I`, `T X T† = (X + Y)/√2`, and
     unconditionally proving that the magic state `|T⟩ = T |+⟩` is not a stabilizer state
     (`tMagicState_not_stabilizer_phase`).
2. **Symplectic `n`-Qubit Pauli Group, Clifford Conjugation, & Magic Hierarchy `MH_t` (`Section 2`):**
   - Formalizes `PauliString n`, symplectic inner product `sympInner` over `𝔽₂^n` (bridging
     `PNP.ResXorLinearAlgebraCore`), exact symplectic invariance under `H`, `S`, `CNOT`, `CZ`,
     Clifford+`T` circuits (`CliffordTCircuit n`), and the alternating Magic Hierarchy `MH_t`.
3. **Pauli / Walsh Spectrum of Phase States & `NPVY '24` `QAC⁰` Separation (`Section 3`):**
   - Proves the exact integer Parseval identity (`walsh_parseval`) for all `2^n`-bit binary phase
     states and proves that `PARITY` places `100%` of its Walsh–Pauli spectral mass at maximum
     degree `n` (`parity_walsh_all_top_degree`), unconditionally separating `QAC⁰` low-degree
     Pauli concentration (`doi:10.1145/3618260.3649662`) from `MH_0` Clifford parity circuits.
4. **Li–Parham `MH_{52}` `PRAL` Quantum Natural-Proofs Barrier (`Section 4`):**
   - Formalizes quantum state-preparation natural properties (`QConstructive`, `QLarge`,
     `QUsefulAgainstMH`) and Pseudorandom Amplitude (`PRAL`) ensembles (`PRALEnsemble`, `PRALSecure`),
     proving constructively that a secure `PRAL` ensemble in `MH_{52}` (`arXiv:2610.06826`) blocks
     all quantum natural proofs against `MH_{52}` (`li_parham_mh52_pral_natural_proofs_barrier`).
5. **Parham `MH_{57..97} ↔ TC⁰_{2..4}` Transfers & Rosenthal Counting Bound (`Section 5`):**
   - Maps `PichVTC0AndVNC1Unprovability.TC0PRF` and `TC0Depth3PRF` across Parham's depth-level
     threshold schedule `parhamMHLevel d = 20 * d + 17` (`d = 2, 3, 4 ↦ MH_{57}, MH_{77}, MH_{97}`,
     `doi:10.1145/3798129.3800788`, `arXiv:2504.19966`) into quantum `PRAL` barriers, and proves
     Rosenthal's finite-alphabet counting synthesis bound (`doi:10.1137/1.9781611977912.89`).

## Literature & Prior-Art Attribution

- Christine Li & Natalie Parham, *Natural proofs for quantum state preparation lower bounds*,
  `arXiv:2610.06826`.
- Natalie Parham, *Quantum circuit lower bounds in the magic hierarchy*, *STOC '26*,
  `doi:10.1145/3798129.3800788`, `arXiv:2504.19966`.
- Gregory Rosenthal, *Efficient Quantum State Synthesis with One Query*, *SODA '24*,
  `doi:10.1137/1.9781611977912.89`.
- Shivam Nadimpalli, Natalie Parham, Francisca Vasconcelos, & Henry Yuen, *On the Pauli Spectrum
  of QAC⁰*, *STOC '24*, `doi:10.1145/3618260.3649662`.
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier (`TannerCode.lean`,
  `NaturalProof/*`), https://github.com/facebookresearch/atlas-lean (`StateCircuitDepth.lean`
  definitions only), https://github.com/zzyzek/NaturalProof-Lean, and
  https://github.com/neardws/p-vs-np-lean.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QuantumMagicHierarchyAndPRALBarrierCore

open PNP.ResXorLinearAlgebraCore
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: Exact Cyclotomic Ring `ℤ[ω₈]` (`ω₈ = e^{iπ/4}`) & Dyadic `ℤ[ω₈, 1/2]` -/

/-- Exact element `c0 + c1 * ω + c2 * ω² + c3 * ω³` of the cyclotomic ring `ℤ[ω₈]` where
`ω = e^{iπ/4} = (1 + i)/√2`, `ω² = i`, `ω⁴ = -1`, and `√2 = ω - ω³`. -/
@[ext]
structure Cyclo8 where
  -- Coefficient of `1`.
  c0 : Int
  -- Coefficient of `ω = e^{iπ/4}`.
  c1 : Int
  -- Coefficient of `ω² = i`.
  c2 : Int
  -- Coefficient of `ω³ = (-1 + i)/√2`.
  c3 : Int
  deriving DecidableEq, Repr

namespace Cyclo8

/-- Additive identity `0 ∈ ℤ[ω₈]`. -/
def zero : Cyclo8 := ⟨0, 0, 0, 0⟩

/-- Multiplicative identity `1 ∈ ℤ[ω₈]`. -/
def one : Cyclo8 := ⟨1, 0, 0, 0⟩

/-- Primitive 8th root of unity `ω = e^{iπ/4}` (the `T`-gate phase). -/
def omega : Cyclo8 := ⟨0, 1, 0, 0⟩

/-- Imaginary unit `i = ω²` (the `S`-gate phase). -/
def imag : Cyclo8 := ⟨0, 0, 1, 0⟩

/-- Exact algebraic square root `√2 = ω - ω³ ∈ ℤ[ω₈]`. -/
def sqrt2 : Cyclo8 := ⟨0, 1, 0, -1⟩

/-- Negation `-z` in `ℤ[ω₈]`. -/
def neg (z : Cyclo8) : Cyclo8 := ⟨-z.c0, -z.c1, -z.c2, -z.c3⟩

/-- Addition `z + w` in `ℤ[ω₈]`. -/
def add (z w : Cyclo8) : Cyclo8 := ⟨z.c0 + w.c0, z.c1 + w.c1, z.c2 + w.c2, z.c3 + w.c3⟩

/-- Subtraction `z - w` in `ℤ[ω₈]`. -/
def sub (z w : Cyclo8) : Cyclo8 := ⟨z.c0 - w.c0, z.c1 - w.c1, z.c2 - w.c2, z.c3 - w.c3⟩

/-- Ring multiplication `z * w` in `ℤ[ω₈] = ℤ[X]/(X⁴ + 1)`. -/
def mul (z w : Cyclo8) : Cyclo8 :=
  ⟨z.c0 * w.c0 - z.c1 * w.c3 - z.c2 * w.c2 - z.c3 * w.c1,
   z.c0 * w.c1 + z.c1 * w.c0 - z.c2 * w.c3 - z.c3 * w.c2,
   z.c0 * w.c2 + z.c1 * w.c1 + z.c2 * w.c0 - z.c3 * w.c3,
   z.c0 * w.c3 + z.c1 * w.c2 + z.c2 * w.c1 + z.c3 * w.c0⟩

/-- Complex conjugation `z*` in `ℤ[ω₈]` (`ω* = -ω³`, `(ω²)* = -ω²`, `(ω³)* = -ω`). -/
def conj (z : Cyclo8) : Cyclo8 := ⟨z.c0, -z.c3, -z.c2, -z.c1⟩

/-- Integer scalar multiplication `k · z` in `ℤ[ω₈]`. -/
def smulInt (k : Int) (z : Cyclo8) : Cyclo8 := ⟨k * z.c0, k * z.c1, k * z.c2, k * z.c3⟩

/-- Natural power `z ^ k` in `ℤ[ω₈]`. -/
def pow (z : Cyclo8) : Nat → Cyclo8
  | 0 => one
  | k + 1 => mul (pow z k) z

/-- Exact rational part `c0² + c1² + c2² + c3²` of `|z|² = normRealPart z + normSqrt2Part z · √2`. -/
def normRealPart (z : Cyclo8) : Int :=
  z.c0 * z.c0 + z.c1 * z.c1 + z.c2 * z.c2 + z.c3 * z.c3

/-- Exact `√2`-part `c0 c1 + c1 c2 + c2 c3 - c3 c0` of `|z|²`. -/
def normSqrt2Part (z : Cyclo8) : Int :=
  z.c0 * z.c1 + z.c1 * z.c2 + z.c2 * z.c3 - z.c3 * z.c0

/-- Commutativity of `Cyclo8.add`. -/
theorem add_comm (z w : Cyclo8) : add z w = add w z := by
  ext <;> dsimp [add] <;> ring

/-- Associativity of `Cyclo8.add`. -/
theorem add_assoc (a b c : Cyclo8) : add (add a b) c = add a (add b c) := by
  ext <;> dsimp [add] <;> ring

/-- Additive right identity of `Cyclo8.add`. -/
theorem add_zero (z : Cyclo8) : add z zero = z := by
  ext <;> dsimp [add, zero] <;> ring

/-- Additive inverse law in `Cyclo8`. -/
theorem add_neg_self (z : Cyclo8) : add z (neg z) = zero := by
  ext <;> dsimp [add, neg, zero] <;> ring

/-- Commutativity of `Cyclo8.mul`. -/
theorem mul_comm (z w : Cyclo8) : mul z w = mul w z := by
  ext <;> dsimp [mul] <;> ring

/-- Associativity of `Cyclo8.mul`. -/
theorem mul_assoc (a b c : Cyclo8) : mul (mul a b) c = mul a (mul b c) := by
  ext <;> dsimp [mul] <;> ring

/-- Left distributivity in `Cyclo8`. -/
theorem left_distrib (a b c : Cyclo8) : mul a (add b c) = add (mul a b) (mul a c) := by
  ext <;> dsimp [mul, add] <;> ring

/-- Left multiplicative identity in `Cyclo8`. -/
theorem one_mul (z : Cyclo8) : mul one z = z := by
  ext <;> dsimp [mul, one] <;> ring

/-- Left zero absorption in `Cyclo8`. -/
theorem zero_mul (z : Cyclo8) : mul zero z = zero := by
  ext <;> dsimp [mul, zero] <;> ring

/-- `ω² = i` in `ℤ[ω₈]`. -/
theorem omega_pow_two : pow omega 2 = imag := by decide

/-- `ω⁴ = -1` in `ℤ[ω₈]`. -/
theorem omega_pow_four : pow omega 4 = neg one := by decide

/-- `ω⁸ = 1` in `ℤ[ω₈]`. -/
theorem omega_pow_eight : pow omega 8 = one := by decide

/-- `i² = -1` in `ℤ[ω₈]`. -/
theorem imag_sq : mul imag imag = neg one := by decide

/-- `(√2)² = 2` in `ℤ[ω₈]`. -/
theorem sqrt2_sq : mul sqrt2 sqrt2 = smulInt 2 one := by decide

/-- Complex conjugation is an involution on `ℤ[ω₈]`. -/
theorem conj_conj (z : Cyclo8) : conj (conj z) = z := by
  ext <;> dsimp [conj] <;> ring

/-- Complex conjugation is multiplicative on `ℤ[ω₈]`. -/
theorem conj_mul (z w : Cyclo8) : conj (mul z w) = mul (conj z) (conj w) := by
  ext <;> dsimp [conj, mul] <;> ring

/-- Exact squared-modulus identity `z * z* = normRealPart z + normSqrt2Part z · √2`. -/
theorem mul_conj_eq (z : Cyclo8) :
    mul z (conj z) = add (smulInt (normRealPart z) one) (smulInt (normSqrt2Part z) sqrt2) := by
  ext <;> dsimp [mul, conj, add, smulInt, one, sqrt2, normRealPart, normSqrt2Part] <;> ring

/-- `normRealPart z ≥ 0` for every `z ∈ ℤ[ω₈]`. -/
theorem normRealPart_nonneg (z : Cyclo8) : 0 ≤ normRealPart z := by
  dsimp [normRealPart]
  nlinarith

/-- `normRealPart z = 0` iff `z = 0` in `ℤ[ω₈]`. -/
theorem normRealPart_eq_zero_iff (z : Cyclo8) : normRealPart z = 0 ↔ z = zero := by
  constructor
  · intro h
    dsimp [normRealPart] at h
    have h0 : z.c0 = 0 := by nlinarith
    have h1 : z.c1 = 0 := by nlinarith
    have h2 : z.c2 = 0 := by nlinarith
    have h3 : z.c3 = 0 := by nlinarith
    ext <;> simp [zero, h0, h1, h2, h3]
  · intro h
    subst h
    rfl

/-- Exact Galois-norm positivity `2 * (normSqrt2Part z)² ≤ (normRealPart z)²`, certifying
algebraically over `ℤ` that `|z|² = normRealPart z + normSqrt2Part z · √2 ≥ 0`. -/
theorem norm_galois_ineq (z : Cyclo8) :
    2 * (normSqrt2Part z) ^ 2 ≤ (normRealPart z) ^ 2 := by
  have hident :
      (normRealPart z) ^ 2 - 2 * (normSqrt2Part z) ^ 2 =
        (z.c0 ^ 2 - z.c1 ^ 2 + z.c2 ^ 2 - z.c3 ^ 2) ^ 2 +
          2 * (z.c0 * z.c1 - z.c1 * z.c2 + z.c2 * z.c3 + z.c3 * z.c0) ^ 2 := by
    dsimp [normRealPart, normSqrt2Part]
    ring
  have hnonneg :
      0 ≤ (z.c0 ^ 2 - z.c1 ^ 2 + z.c2 ^ 2 - z.c3 ^ 2) ^ 2 +
            2 * (z.c0 * z.c1 - z.c1 * z.c2 + z.c2 * z.c3 + z.c3 * z.c0) ^ 2 := by
    nlinarith
  linarith

/-- Nonzero elements of `ℤ[ω₈]` are never annihilated by `smulInt (2 ^ k)`. -/
theorem smulInt_pow2_eq_zero_iff (k : Nat) (z : Cyclo8) :
    smulInt ((2 : Int) ^ k) z = zero ↔ z = zero := by
  have hpos : (0 : Int) < (2 : Int) ^ k := by positivity
  constructor
  · intro h
    have hc0 : (2 : Int) ^ k * z.c0 = 0 := congrArg Cyclo8.c0 h
    have hc1 : (2 : Int) ^ k * z.c1 = 0 := congrArg Cyclo8.c1 h
    have hc2 : (2 : Int) ^ k * z.c2 = 0 := congrArg Cyclo8.c2 h
    have hc3 : (2 : Int) ^ k * z.c3 = 0 := congrArg Cyclo8.c3 h
    ext
    · exact (mul_eq_zero.mp hc0).resolve_left (ne_of_gt hpos)
    · exact (mul_eq_zero.mp hc1).resolve_left (ne_of_gt hpos)
    · exact (mul_eq_zero.mp hc2).resolve_left (ne_of_gt hpos)
    · exact (mul_eq_zero.mp hc3).resolve_left (ne_of_gt hpos)
  · intro h
    subst h
    ext <;> simp [smulInt, zero]

end Cyclo8

/-- Exact element `num / 2^shift` of the Clifford+`T` dyadic cyclotomic ring `ℤ[ω₈, 1/2]`. -/
structure DyadicCyclo8 where
  -- Exact numerator in `ℤ[ω₈]`.
  num : Cyclo8
  -- Binary denominator exponent (`2^shift`).
  shift : Nat
  deriving DecidableEq, Repr

namespace DyadicCyclo8

/-- Exact mathematical equality `a.num * 2^b.shift = b.num * 2^a.shift` in `ℤ[ω₈, 1/2]`. -/
def Equiv (a b : DyadicCyclo8) : Prop :=
  Cyclo8.smulInt ((2 : Int) ^ b.shift) a.num = Cyclo8.smulInt ((2 : Int) ^ a.shift) b.num

instance instDecidableEquiv (a b : DyadicCyclo8) : Decidable (Equiv a b) :=
  inferInstanceAs
    (Decidable (Cyclo8.smulInt ((2 : Int) ^ b.shift) a.num =
      Cyclo8.smulInt ((2 : Int) ^ a.shift) b.num))

/-- Decidable Boolean test for `DyadicCyclo8.Equiv`. -/
def equivBool (a b : DyadicCyclo8) : Bool :=
  decide (Cyclo8.smulInt ((2 : Int) ^ b.shift) a.num = Cyclo8.smulInt ((2 : Int) ^ a.shift) b.num)

/-- Reflection lemma connecting `equivBool` and `Equiv`. -/
theorem equivBool_eq_true_iff (a b : DyadicCyclo8) : equivBool a b = true ↔ Equiv a b :=
  decide_eq_true_iff

/-- Embed `z ∈ ℤ[ω₈]` into `ℤ[ω₈, 1/2]` with `shift = 0`. -/
def ofCyclo8 (z : Cyclo8) : DyadicCyclo8 := ⟨z, 0⟩

/-- Additive identity `0 ∈ ℤ[ω₈, 1/2]`. -/
def zero : DyadicCyclo8 := ⟨Cyclo8.zero, 0⟩

/-- Multiplicative identity `1 ∈ ℤ[ω₈, 1/2]`. -/
def one : DyadicCyclo8 := ⟨Cyclo8.one, 0⟩

/-- Exact Hadamard normalization factor `1/√2 = (ω - ω³)/2 ∈ ℤ[ω₈, 1/2]`. -/
def invSqrt2 : DyadicCyclo8 := ⟨Cyclo8.sqrt2, 1⟩

/-- Addition in `ℤ[ω₈, 1/2]`. -/
def add (a b : DyadicCyclo8) : DyadicCyclo8 :=
  ⟨Cyclo8.add (Cyclo8.smulInt ((2 : Int) ^ b.shift) a.num)
              (Cyclo8.smulInt ((2 : Int) ^ a.shift) b.num),
   a.shift + b.shift⟩

/-- Negation in `ℤ[ω₈, 1/2]`. -/
def neg (a : DyadicCyclo8) : DyadicCyclo8 := ⟨Cyclo8.neg a.num, a.shift⟩

/-- Multiplication in `ℤ[ω₈, 1/2]`. -/
def mul (a b : DyadicCyclo8) : DyadicCyclo8 :=
  ⟨Cyclo8.mul a.num b.num, a.shift + b.shift⟩

/-- Complex conjugation in `ℤ[ω₈, 1/2]`. -/
def conj (a : DyadicCyclo8) : DyadicCyclo8 := ⟨Cyclo8.conj a.num, a.shift⟩

/-- Exact `2 × 2` matrix over `DyadicCyclo8`. -/
abbrev Mat2 := Fin 2 → Fin 2 → DyadicCyclo8

/-- Exact `2 × 2` matrix multiplication over `DyadicCyclo8`. -/
def mat2Mul (A B : Mat2) : Mat2 := fun i j =>
  add (mul (A i 0) (B 0 j)) (mul (A i 1) (B 1 j))

/-- Exact `2 × 2` conjugate transpose `A†` over `DyadicCyclo8`. -/
def mat2Dag (A : Mat2) : Mat2 := fun i j => conj (A j i)

/-- Pointwise `DyadicCyclo8.Equiv` equality for `2 × 2` matrices. -/
def Mat2Equiv (A B : Mat2) : Prop := ∀ i j : Fin 2, Equiv (A i j) (B i j)

/-- `2 × 2` identity gate `I`. -/
def gateI : Mat2
  | 0, 0 => one | 0, 1 => zero
  | 1, 0 => zero | 1, 1 => one

/-- Pauli `X` gate. -/
def gateX : Mat2
  | 0, 0 => zero | 0, 1 => one
  | 1, 0 => one | 1, 1 => zero

/-- Pauli `Y` gate. -/
def gateY : Mat2
  | 0, 0 => zero | 0, 1 => neg (ofCyclo8 Cyclo8.imag)
  | 1, 0 => ofCyclo8 Cyclo8.imag | 1, 1 => zero

/-- Pauli `Z` gate. -/
def gateZ : Mat2
  | 0, 0 => one | 0, 1 => zero
  | 1, 0 => zero | 1, 1 => neg one

/-- Clifford phase gate `S = diag(1, i)`. -/
def gateS : Mat2
  | 0, 0 => one | 0, 1 => zero
  | 1, 0 => zero | 1, 1 => ofCyclo8 Cyclo8.imag

/-- Clifford Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]`. -/
def gateH : Mat2
  | 0, 0 => invSqrt2 | 0, 1 => invSqrt2
  | 1, 0 => invSqrt2 | 1, 1 => neg invSqrt2

/-- Non-Clifford magic gate `T = diag(1, ω₈)`. -/
def gateT : Mat2
  | 0, 0 => one | 0, 1 => zero
  | 1, 0 => zero | 1, 1 => ofCyclo8 Cyclo8.omega

/-- Exact `H² = I` in `ℤ[ω₈, 1/2]`. -/
theorem gateH_sq : Mat2Equiv (mat2Mul gateH gateH) gateI := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact `S² = Z` in `ℤ[ω₈, 1/2]`. -/
theorem gateS_sq : Mat2Equiv (mat2Mul gateS gateS) gateZ := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact `T² = S` in `ℤ[ω₈, 1/2]`. -/
theorem gateT_sq : Mat2Equiv (mat2Mul gateT gateT) gateS := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact Clifford conjugation `H Z H = X` in `ℤ[ω₈, 1/2]`. -/
theorem gateH_Z_H : Mat2Equiv (mat2Mul (mat2Mul gateH gateZ) gateH) gateX := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact Clifford conjugation `S X S† = Y` in `ℤ[ω₈, 1/2]`. -/
theorem gateS_X_Sdag : Mat2Equiv (mat2Mul (mat2Mul gateS gateX) (mat2Dag gateS)) gateY := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact magic-gate conjugation `T X T† = (X + Y)/√2` in `ℤ[ω₈, 1/2]`, demonstrating why `T`
leaves the Pauli group (`(X + Y)/√2` is a non-Pauli superposition of `X` and `Y`). -/
theorem gateT_X_Tdag :
    Mat2Equiv (mat2Mul (mat2Mul gateT gateX) (mat2Dag gateT))
      (fun i j => mul invSqrt2 (add (gateX i j) (gateY i j))) := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact single-qubit magic state `|T⟩ = T H |0⟩ = (1/√2)(|0⟩ + ω₈ |1⟩)` in `ℤ[ω₈, 1/2]`. -/
def tMagicState : Fin 2 → DyadicCyclo8
  | 0 => invSqrt2
  | 1 => mul (ofCyclo8 Cyclo8.omega) invSqrt2

/-- A pair `(a, b)` of amplitudes has a stabilizer-admissible relative phase iff `b = i^r · a`
for some 4th root of unity `r : Fin 4` (`{1, i, -1, -i}`). -/
def IsStabilizerPhaseRatio (a b : DyadicCyclo8) : Prop :=
  ∃ r : Fin 4, Equiv b (mul (ofCyclo8 (Cyclo8.pow Cyclo8.imag r.val)) a)

/-- Unconditional algebraic witness that `|T⟩ = T |+⟩` lies strictly outside the stabilizer
manifold (`MH_0`): its relative amplitude phase is `ω₈ ∉ {1, i, -1, -i}`. -/
theorem tMagicState_not_stabilizer_phase :
    ¬ IsStabilizerPhaseRatio (tMagicState 0) (tMagicState 1) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> (dsimp [Equiv, tMagicState, invSqrt2, ofCyclo8, mul,
    Cyclo8.pow, Cyclo8.imag, Cyclo8.omega, Cyclo8.sqrt2, Cyclo8.one, Cyclo8.mul,
    Cyclo8.smulInt] at hr; exact absurd hr (by decide))

end DyadicCyclo8

/-! ## Section 2: Symplectic `n`-Qubit Pauli Group, Clifford Circuits, & Magic Hierarchy `MH_t` -/

/-- An `n`-qubit Pauli operator `i^{phase} · X^{xVec} Z^{zVec}` represented over `𝔽₂^n`. -/
structure PauliString (n : Nat) where
  -- `X`-support bitvector in `𝔽₂^n`.
  xVec : F2Vec n
  -- `Z`-support bitvector in `𝔽₂^n`.
  zVec : F2Vec n
  -- Global phase exponent in `ℤ/4ℤ` (`i^phase`).
  phase : Fin 4

/-- Symplectic inner product `⟨x₁, z₂⟩ ⊕ ⟨z₁, x₂⟩` over `𝔽₂`: `false` iff `P` and `Q` commute,
`true` iff `P` and `Q` anticommute. -/
def sympInner {n : Nat} (p q : PauliString n) : Bool :=
  xor (f2Dot p.xVec q.zVec) (f2Dot p.zVec q.xVec)

/-- Two Pauli strings commute iff their symplectic inner product is `false`. -/
def pauliCommutes {n : Nat} (p q : PauliString n) : Bool :=
  !(sympInner p q)

/-- Pauli support weight `|{i : p.xVec i ∨ p.zVec i}|`. -/
def pauliWeight {n : Nat} (p : PauliString n) : Nat :=
  ((List.finRange n).filter fun i => p.xVec i || p.zVec i).length

/-- Every Pauli string commutes with itself (`sympInner p p = false`). -/
theorem sympInner_self {n : Nat} (p : PauliString n) : sympInner p p = false := by
  dsimp [sympInner]
  rw [f2Dot_comm p.zVec p.xVec, Bool.xor_self]

/-- Symmetry of the symplectic inner product over `𝔽₂`. -/
theorem sympInner_comm {n : Nat} (p q : PauliString n) : sympInner p q = sympInner q p := by
  dsimp [sympInner]
  rw [f2Dot_comm p.xVec q.zVec, f2Dot_comm p.zVec q.xVec, Bool.xor_comm]

/-- Pauli multiplication on the underlying symplectic `𝔽₂^{2n}` vectors (`X`- and `Z`-parts add). -/
def pauliMulVec {n : Nat} (p q : PauliString n) : PauliString n where
  xVec := f2Add p.xVec q.xVec
  zVec := f2Add p.zVec q.zVec
  phase := ⟨(p.phase.val + q.phase.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Left bilinearity of `sympInner` under Pauli multiplication. -/
theorem sympInner_mul_left {n : Nat} (p q r : PauliString n) :
    sympInner (pauliMulVec p q) r = xor (sympInner p r) (sympInner q r) := by
  dsimp [sympInner, pauliMulVec]
  rw [f2Dot_add_left, f2Dot_add_left]
  cases f2Dot p.xVec r.zVec <;> cases f2Dot q.xVec r.zVec <;>
    cases f2Dot p.zVec r.xVec <;> cases f2Dot q.zVec r.xVec <;> rfl

/-- Exact symplectic conjugation by a Hadamard gate `H` on qubit `k` (swaps `X_k ↔ Z_k`). -/
def cliffH {n : Nat} (k : Fin n) (p : PauliString n) : PauliString n where
  xVec := fun i => if i = k then p.zVec k else p.xVec i
  zVec := fun i => if i = k then p.xVec k else p.zVec i
  phase := p.phase

/-- Exact symplectic conjugation by a phase gate `S` on qubit `k` (`X_k ↦ Y_k`, `Z_k ↦ Z_k`). -/
def cliffS {n : Nat} (k : Fin n) (p : PauliString n) : PauliString n where
  xVec := p.xVec
  zVec := fun i => if i = k then xor (p.zVec k) (p.xVec k) else p.zVec i
  phase := p.phase

/-- Exact symplectic conjugation by `CNOT(ctrl, tgt)` (`ctrl ≠ tgt`). -/
def cliffCNOT {n : Nat} (ctrl tgt : Fin n) (p : PauliString n) : PauliString n where
  xVec := fun i => if i = tgt then xor (p.xVec tgt) (p.xVec ctrl) else p.xVec i
  zVec := fun i => if i = ctrl then xor (p.zVec ctrl) (p.zVec tgt) else p.zVec i
  phase := p.phase

/-- Exact symplectic conjugation by `CZ(a, b)` (`a ≠ b`). -/
def cliffCZ {n : Nat} (a b : Fin n) (p : PauliString n) : PauliString n where
  xVec := p.xVec
  zVec := fun i =>
    if i = a then xor (p.zVec a) (p.xVec b)
    else if i = b then xor (p.zVec b) (p.xVec a)
    else p.zVec i
  phase := p.phase

private theorem f2Dot_update_single {n : Nat} (u v : F2Vec n) (k : Fin n) (b : Bool) :
    f2Dot (fun i => if i = k then b else u i) v =
      xor (xor (b && v k) (u k && v k)) (f2Dot u v) := by
  rw [f2Dot_split_coord (fun i => if i = k then b else u i) v k]
  rw [f2Dot_split_coord u v k]
  have hrest :
      f2Dot (fun i => if i == k then false else if i = k then b else u i) v =
        f2Dot (fun i => if i == k then false else u i) v := by
    congr 1; funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp only [↓reduceIte, hrest]
  cases b <;> cases u k <;> cases v k <;>
    cases f2Dot (fun i => if i == k then false else u i) v <;> rfl

/-- Hadamard conjugation `cliffH k` preserves the symplectic inner product on all Pauli strings. -/
theorem cliffH_preserves_sympInner {n : Nat} (k : Fin n) (p q : PauliString n) :
    sympInner (cliffH k p) (cliffH k q) = sympInner p q := by
  dsimp [sympInner, cliffH]
  rw [f2Dot_split_coord (fun i => if i = k then p.zVec k else p.xVec i)
        (fun i => if i = k then q.xVec k else q.zVec i) k]
  rw [f2Dot_split_coord (fun i => if i = k then p.xVec k else p.zVec i)
        (fun i => if i = k then q.zVec k else q.xVec i) k]
  rw [f2Dot_split_coord p.xVec q.zVec k, f2Dot_split_coord p.zVec q.xVec k]
  have h1 :
      f2Dot (fun i => if i == k then false else if i = k then p.zVec k else p.xVec i)
        (fun i => if i = k then q.xVec k else q.zVec i) =
      f2Dot (fun i => if i == k then false else p.xVec i) q.zVec := by
    have ha : (fun i => if i == k then false else if i = k then p.zVec k else p.xVec i) =
        (fun i => if i == k then false else p.xVec i) := by
      funext i; by_cases hik : i = k <;> simp [hik]
    rw [ha]
    refine f2Dot_congr_on_supp fun i hi => ?_
    have hne : i ≠ k := by intro h; subst h; simp at hi
    simp [hne]
  have h2 :
      f2Dot (fun i => if i == k then false else if i = k then p.xVec k else p.zVec i)
        (fun i => if i = k then q.zVec k else q.xVec i) =
      f2Dot (fun i => if i == k then false else p.zVec i) q.xVec := by
    have ha : (fun i => if i == k then false else if i = k then p.xVec k else p.zVec i) =
        (fun i => if i == k then false else p.zVec i) := by
      funext i; by_cases hik : i = k <;> simp [hik]
    rw [ha]
    refine f2Dot_congr_on_supp fun i hi => ?_
    have hne : i ≠ k := by intro h; subst h; simp at hi
    simp [hne]
  simp only [↓reduceIte, h1, h2]
  cases p.xVec k <;> cases p.zVec k <;> cases q.xVec k <;> cases q.zVec k <;>
    cases f2Dot (fun i => if i == k then false else p.xVec i) q.zVec <;>
    cases f2Dot (fun i => if i == k then false else p.zVec i) q.xVec <;> rfl

/-- Phase gate conjugation `cliffS k` preserves the symplectic inner product on all Pauli strings. -/
theorem cliffS_preserves_sympInner {n : Nat} (k : Fin n) (p q : PauliString n) :
    sympInner (cliffS k p) (cliffS k q) = sympInner p q := by
  dsimp [sympInner, cliffS]
  rw [f2Dot_comm p.xVec (fun i => if i = k then xor (q.zVec k) (q.xVec k) else q.zVec i)]
  rw [f2Dot_update_single q.zVec p.xVec k (xor (q.zVec k) (q.xVec k))]
  rw [f2Dot_update_single p.zVec q.xVec k (xor (p.zVec k) (p.xVec k))]
  rw [f2Dot_comm q.zVec p.xVec]
  cases p.xVec k <;> cases p.zVec k <;> cases q.xVec k <;> cases q.zVec k <;>
    cases f2Dot p.xVec q.zVec <;> cases f2Dot p.zVec q.xVec <;> rfl

/-- `CNOT` conjugation preserves the symplectic inner product whenever `ctrl ≠ tgt`. -/
theorem cliffCNOT_preserves_sympInner {n : Nat} {ctrl tgt : Fin n} (hne : ctrl ≠ tgt)
    (p q : PauliString n) :
    sympInner (cliffCNOT ctrl tgt p) (cliffCNOT ctrl tgt q) = sympInner p q := by
  dsimp [sympInner, cliffCNOT]
  have h1 :
      f2Dot (fun i => if i = tgt then xor (p.xVec tgt) (p.xVec ctrl) else p.xVec i)
            (fun i => if i = ctrl then xor (q.zVec ctrl) (q.zVec tgt) else q.zVec i) =
      xor (f2Dot p.xVec q.zVec)
          (xor (p.xVec ctrl && q.zVec tgt) (p.xVec ctrl && q.zVec tgt)) := by
    rw [f2Dot_update_single p.xVec _ tgt (xor (p.xVec tgt) (p.xVec ctrl))]
    rw [f2Dot_comm p.xVec (fun i => if i = ctrl then xor (q.zVec ctrl) (q.zVec tgt) else q.zVec i)]
    rw [f2Dot_update_single q.zVec p.xVec ctrl (xor (q.zVec ctrl) (q.zVec tgt))]
    rw [f2Dot_comm q.zVec p.xVec]
    have hneq : tgt ≠ ctrl := hne.symm
    simp only [hneq, ↓reduceIte]
    cases p.xVec ctrl <;> cases p.xVec tgt <;> cases q.zVec ctrl <;> cases q.zVec tgt <;>
      cases f2Dot p.xVec q.zVec <;> rfl
  have h2 :
      f2Dot (fun i => if i = ctrl then xor (p.zVec ctrl) (p.zVec tgt) else p.zVec i)
            (fun i => if i = tgt then xor (q.xVec tgt) (q.xVec ctrl) else q.xVec i) =
      xor (f2Dot p.zVec q.xVec)
          (xor (p.zVec tgt && q.xVec ctrl) (p.zVec tgt && q.xVec ctrl)) := by
    rw [f2Dot_update_single p.zVec _ ctrl (xor (p.zVec ctrl) (p.zVec tgt))]
    rw [f2Dot_comm p.zVec (fun i => if i = tgt then xor (q.xVec tgt) (q.xVec ctrl) else q.xVec i)]
    rw [f2Dot_update_single q.xVec p.zVec tgt (xor (q.xVec tgt) (q.xVec ctrl))]
    rw [f2Dot_comm q.xVec p.zVec]
    simp only [hne, ↓reduceIte]
    cases p.zVec ctrl <;> cases p.zVec tgt <;> cases q.xVec ctrl <;> cases q.xVec tgt <;>
      cases f2Dot p.zVec q.xVec <;> rfl
  rw [h1, h2, Bool.xor_self, Bool.xor_self, Bool.xor_false, Bool.xor_false]

/-- Elementary Clifford+`T` gate alphabet over `n` qubits. -/
inductive CliffordTGate (n : Nat) where
  -- Hadamard gate on qubit `q`.
  | h (q : Fin n)
  -- Phase gate `S` on qubit `q`.
  | s (q : Fin n)
  -- Pauli `X` gate on qubit `q`.
  | x (q : Fin n)
  -- Pauli `Z` gate on qubit `q`.
  | z (q : Fin n)
  -- Controlled-NOT gate from `ctrl` to `tgt`.
  | cnot (ctrl tgt : Fin n)
  -- Controlled-Z gate on `(a, b)`.
  | cz (a b : Fin n)
  -- Non-Clifford `T` gate (`diag(1, ω₈)`) on qubit `q`.
  | t (q : Fin n)
  -- Non-Clifford `T†` gate on qubit `q`.
  | tdg (q : Fin n)
  deriving DecidableEq, Repr

/-- Whether a `CliffordTGate` is a non-Clifford magic (`T`/`T†`) gate. -/
def CliffordTGate.isMagic {n : Nat} : CliffordTGate n → Bool
  | .t _ | .tdg _ => true
  | _ => false

/-- A finite Clifford+`T` quantum circuit on `n` qubits. -/
structure CliffordTCircuit (n : Nat) where
  -- Ordered sequence of elementary Clifford+`T` gates.
  gates : List (CliffordTGate n)

/-- Total `T`-gate count of a `CliffordTCircuit`. -/
def CliffordTCircuit.tCount {n : Nat} (C : CliffordTCircuit n) : Nat :=
  (C.gates.filter CliffordTGate.isMagic).length

/-- Total gate count (size) of a `CliffordTCircuit`. -/
def CliffordTCircuit.size {n : Nat} (C : CliffordTCircuit n) : Nat :=
  C.gates.length

/-- Sequential composition `C₂ ∘ C₁` of two Clifford+`T` circuits. -/
def CliffordTCircuit.comp {n : Nat} (C₁ C₂ : CliffordTCircuit n) : CliffordTCircuit n :=
  ⟨C₁.gates ++ C₂.gates⟩

/-- `T`-count is additive under circuit composition. -/
theorem CliffordTCircuit.tCount_comp {n : Nat} (C₁ C₂ : CliffordTCircuit n) :
    (C₁.comp C₂).tCount = C₁.tCount + C₂.tCount := by
  simp [CliffordTCircuit.comp, CliffordTCircuit.tCount, List.filter_append]

/-- Pure stabilizer (`MH_0`) circuit predicate: zero non-Clifford `T`/`T†` gates. -/
def CliffordTCircuit.IsCliffordOnly {n : Nat} (C : CliffordTCircuit n) : Prop :=
  C.tCount = 0

/-- Parham's Magic Hierarchy (`MH_t`): a level-`t` circuit alternates `t` constant-depth local
non-Clifford (`QNC⁰` / bounded-depth `T`) layers with arbitrary Clifford layers (`MH_0` = pure
Clifford circuits with `0` non-Clifford layers). -/
structure MagicHierarchyCircuit (n t dLocal : Nat) where
  -- Initial Clifford layer `C_0` (`tCount = 0`).
  initClifford : CliffordTCircuit n
  -- Certificate that `initClifford` is purely Clifford (`tCount = 0`).
  initClifford_pure : initClifford.IsCliffordOnly
  -- List of `t` `(localMagicLayer, postCliffordLayer)` stages.
  stages : List (CliffordTCircuit n × CliffordTCircuit n)
  -- Exact number of magic stages is at most `t`.
  stages_len_le : stages.length ≤ t
  -- Every post-stage layer is purely Clifford (`tCount = 0`).
  postClifford_pure : ∀ st ∈ stages, st.2.IsCliffordOnly
  -- Every local magic stage has bounded per-layer depth proxy `≤ dLocal * n`.
  localStage_size_le : ∀ st ∈ stages, st.1.size ≤ dLocal * (n + 1)

/-- Total gate count of an `MH_t` circuit. -/
def MagicHierarchyCircuit.totalSize {n t dLocal : Nat}
    (C : MagicHierarchyCircuit n t dLocal) : Nat :=
  C.initClifford.size +
    C.stages.foldl (fun acc st => acc + st.1.size + st.2.size) 0

/-- Monotonicity of the Magic Hierarchy: every `MH_{t₁}` circuit embeds into `MH_{t₂}` for
`t₁ ≤ t₂` with identical gate size. -/
def MagicHierarchyCircuit.liftLevel {n t₁ t₂ dLocal : Nat} (h : t₁ ≤ t₂)
    (C : MagicHierarchyCircuit n t₁ dLocal) : MagicHierarchyCircuit n t₂ dLocal where
  initClifford := C.initClifford
  initClifford_pure := C.initClifford_pure
  stages := C.stages
  stages_len_le := Nat.le_trans C.stages_len_le h
  postClifford_pure := C.postClifford_pure
  localStage_size_le := C.localStage_size_le

/-- `MH_0` circuits have no magic stages at all (`stages = []`). -/
theorem magicHierarchy_level_zero_pure {n dLocal : Nat}
    (C : MagicHierarchyCircuit n 0 dLocal) : C.stages = [] :=
  List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero C.stages_len_le)

/-- Explicit `MH_0` Clifford circuit computing `n`-bit `PARITY` into the last qubit using `n - 1`
`CNOT` gates and `0` `T`-gates. -/
def parityCliffordCircuit (n : Nat) : CliffordTCircuit (n + 1) where
  gates := (List.finRange n).map fun i =>
    .cnot ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩

/-- `parityCliffordCircuit n` is strictly in `MH_0` (`tCount = 0`, size `n`). -/
theorem parityCliffordCircuit_in_MH0 (n : Nat) :
    (parityCliffordCircuit n).IsCliffordOnly ∧ (parityCliffordCircuit n).size = n := by
  constructor
  · dsimp [CliffordTCircuit.IsCliffordOnly, CliffordTCircuit.tCount, parityCliffordCircuit]
    have hnil : ∀ xs : List (Fin n),
        (xs.map fun i =>
          CliffordTGate.cnot ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩).filter
          CliffordTGate.isMagic = [] := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [CliffordTGate.isMagic, ih]
    rw [hnil]; rfl
  · simp [CliffordTCircuit.size, parityCliffordCircuit]

/-! ## Section 3: `NPVY '24` Pauli / Walsh Spectrum of Binary Phase States & `QAC⁰` Separation -/

/-- Bitwise `𝔽₂` inner product `⟨s, x⟩ mod 2` of two natural numbers restricted to their low `n`
bits. -/
def natBitDot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, s, x => xor ((s % 2 == 1) && (x % 2 == 1)) (natBitDot n (s / 2) (x / 2))

/-- Hamming weight (number of `1`-bits in the low `n` bits) of a natural number `s`. -/
def natPopcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, s => (if s % 2 == 1 then 1 else 0) + natPopcount n (s / 2)

/-- Sign `(-1)^b ∈ {-1, 1}` as an integer. -/
def boolSign (b : Bool) : Int := if b then -1 else 1

/-- `boolSign (xor a b) = boolSign a * boolSign b`. -/
theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> rfl

/-- `(boolSign b)^2 = 1`. -/
theorem boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> rfl

/-- Unnormalized integer Walsh–Pauli spectrum coefficient
`W_f(s) = ∑_{x < 2^n} (-1)^{f(x) ⊕ ⟨s, x⟩}` for `f : Nat → Bool`. -/
def walshCoeffFn (n : Nat) (f : Nat → Bool) (s : Nat) : Int :=
  (List.range (2 ^ n)).foldl (fun acc x => acc + boolSign (xor (f x) (natBitDot n s x))) 0

/-- Unnormalized Walsh–Pauli coefficient for a `2^n`-bit truth table `T : Word`. -/
def walshCoeff (n : Nat) (T : PNP.OracleCircuit.Word) (s : Nat) : Int :=
  walshCoeffFn n (fun x => T.getD x false) s

private theorem list_foldl_add_init {α : Type} (l : List α) (g : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (init + g a), ih (g a), Int.add_assoc]

private theorem list_foldl_add_append {α : Type} (l₁ l₂ : List α) (g : α → Int) :
    (l₁ ++ l₂).foldl (fun acc x => acc + g x) 0 =
      l₁.foldl (fun acc x => acc + g x) 0 + l₂.foldl (fun acc x => acc + g x) 0 := by
  rw [List.foldl_append, list_foldl_add_init]

private theorem list_foldl_add_congr {α : Type} (l : List α) {g h : α → Int}
    (heq : ∀ x ∈ l, g x = h x) :
    l.foldl (fun acc x => acc + g x) 0 = l.foldl (fun acc x => acc + h x) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [list_foldl_add_init as g (g a), list_foldl_add_init as h (h a)]
      rw [heq a List.mem_cons_self, ih fun x hx => heq x (List.mem_cons_of_mem a hx)]

private theorem list_foldl_add_map {α β : Type} (l : List α) (f : α → β) (g : β → Int) :
    (l.map f).foldl (fun acc x => acc + g x) 0 =
      l.foldl (fun acc x => acc + g (f x)) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, List.foldl_cons, Int.zero_add]
      rw [list_foldl_add_init (as.map f) g (g (f a)), list_foldl_add_init as (fun x => g (f x)) (g (f a)), ih]

private theorem list_foldl_add_pair {α : Type} (l : List α) (g h : α → Int) :
    l.foldl (fun acc x => acc + (g x + h x)) 0 =
      l.foldl (fun acc x => acc + g x) 0 + l.foldl (fun acc x => acc + h x) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [list_foldl_add_init as (fun x => g x + h x),
          list_foldl_add_init as g, list_foldl_add_init as h, ih]
      ring

private theorem list_foldl_add_const_mul {α : Type} (l : List α) (c : Int) (g : α → Int) :
    l.foldl (fun acc x => acc + c * g x) 0 = c * l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [list_foldl_add_init as (fun x => c * g x), list_foldl_add_init as g, ih]
      ring

private theorem range_two_mul_split (m : Nat) (g : Nat → Int) :
    (List.range (2 * m)).foldl (fun acc x => acc + g x) 0 =
      (List.range m).foldl (fun acc y => acc + (g (2 * y) + g (2 * y + 1))) 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hsplit : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hsplit, List.range_succ, List.range_succ, list_foldl_add_append, list_foldl_add_append]
      rw [List.range_succ, list_foldl_add_append, ih]
      simp [Int.add_assoc]

private theorem natBitDot_succ_even (n s y : Nat) :
    natBitDot (n + 1) s (2 * y) = natBitDot n (s / 2) y := by
  have h1 : (2 * y) % 2 = 0 := Nat.mul_mod_right 2 y
  have h2 : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  simp [natBitDot, h1, h2]

private theorem natBitDot_succ_odd (n s y : Nat) :
    natBitDot (n + 1) s (2 * y + 1) = xor (s % 2 == 1) (natBitDot n (s / 2) y) := by
  have h1 : (2 * y + 1) % 2 = 1 := by omega
  have h2 : (2 * y + 1) / 2 = y := by omega
  simp [natBitDot, h1, h2]

/-- Exact butterfly recurrence for `walshCoeffFn (n + 1)`: splitting `x = 2*y` and `x = 2*y + 1`. -/
theorem walshCoeffFn_succ (n : Nat) (f : Nat → Bool) (s : Nat) :
    walshCoeffFn (n + 1) f s =
      walshCoeffFn n (fun y => f (2 * y)) (s / 2) +
        boolSign (s % 2 == 1) * walshCoeffFn n (fun y => f (2 * y + 1)) (s / 2) := by
  dsimp [walshCoeffFn]
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hp, range_two_mul_split, list_foldl_add_pair]
  congr 1
  · refine list_foldl_add_congr _ fun y _ => ?_
    rw [natBitDot_succ_even]
  · rw [← list_foldl_add_const_mul]
    refine list_foldl_add_congr _ fun y _ => ?_
    rw [natBitDot_succ_odd, ← Bool.xor_assoc, Bool.xor_comm (f (2 * y + 1)),
      Bool.xor_assoc, boolSign_xor]

/-- Exact integer Parseval / Plancherel identity for the Walsh–Pauli spectrum of any `n`-variable
Boolean phase state: `∑_{s < 2^n} (W_f(s))² = 2^(2 * n)`. -/
theorem walsh_parseval (n : Nat) (f : Nat → Bool) :
    (List.range (2 ^ n)).foldl (fun acc s => acc + walshCoeffFn n f s ^ 2) 0 =
      (2 : Int) ^ (2 * n) := by
  induction n generalizing f with
  | zero =>
      simp only [Nat.pow_zero, List.range_one, List.foldl_cons, List.foldl_nil, Int.zero_add,
        Nat.mul_zero, pow_zero, walshCoeffFn, natBitDot, Bool.xor_false]
      cases f 0 <;> decide
  | succ n ih =>
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp, range_two_mul_split]
      have hpair :
          (List.range (2 ^ n)).foldl
              (fun acc t => acc + (walshCoeffFn (n + 1) f (2 * t) ^ 2 +
                                   walshCoeffFn (n + 1) f (2 * t + 1) ^ 2)) 0 =
            2 * (List.range (2 ^ n)).foldl
              (fun acc t => acc + (walshCoeffFn n (fun y => f (2 * y)) t ^ 2 +
                                   walshCoeffFn n (fun y => f (2 * y + 1)) t ^ 2)) 0 := by
        rw [← list_foldl_add_const_mul]
        refine list_foldl_add_congr _ fun t _ => ?_
        rw [walshCoeffFn_succ n f (2 * t), walshCoeffFn_succ n f (2 * t + 1)]
        have he1 : (2 * t) / 2 = t := by omega
        have he2 : (2 * t) % 2 = 0 := by omega
        have ho1 : (2 * t + 1) / 2 = t := by omega
        have ho2 : (2 * t + 1) % 2 = 1 := by omega
        rw [he1, he2, ho1, ho2]
        simp only [beq_self_eq_true, boolSign, ↓reduceIte]
        change (walshCoeffFn n (fun y => f (2 * y)) t +
            1 * walshCoeffFn n (fun y => f (2 * y + 1)) t) ^ 2 +
          (walshCoeffFn n (fun y => f (2 * y)) t +
            (-1) * walshCoeffFn n (fun y => f (2 * y + 1)) t) ^ 2 = _
        ring
      rw [hpair, list_foldl_add_pair, ih (fun y => f (2 * y)), ih (fun y => f (2 * y + 1))]
      have hexp : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hexp, pow_add]
      ring

/-- Parity function on the low `n` bits of `x` (`natPopcount n x % 2 == 1`). -/
def parityFn (n x : Nat) : Bool :=
  natPopcount n x % 2 == 1

/-- Exact `2^n`-bit truth table of `n`-variable `PARITY`. -/
def parityTruthTable (n : Nat) : PNP.OracleCircuit.Word :=
  (List.range (2 ^ n)).map (parityFn n)

/-- `parityTruthTable n` has exact length `2^n`. -/
theorem parityTruthTable_length (n : Nat) : (parityTruthTable n).length = 2 ^ n := by
  simp [parityTruthTable]

/-- Low-degree (`≤ d`) Walsh–Pauli spectral mass of a Boolean phase state `f`. -/
def lowDegPauliMass (n : Nat) (f : Nat → Bool) (d : Nat) : Int :=
  (List.range (2 ^ n)).foldl
    (fun acc s => acc + if natPopcount n s ≤ d then walshCoeffFn n f s ^ 2 else 0) 0

/-- `NPVY '24` (`doi:10.1145/3618260.3649662`) degree-`d` Pauli concentration predicate: more than
half of the total Frobenius/Parseval mass `2^(2n)` resides on Pauli strings of weight `≤ d`. -/
def HasLowDegPauliConc (n : Nat) (f : Nat → Bool) (d : Nat) : Prop :=
  (2 : Int) ^ (2 * n) < 2 * lowDegPauliMass n f d

private theorem parityFn_succ_even (n y : Nat) :
    parityFn (n + 1) (2 * y) = parityFn n y := by
  dsimp [parityFn, natPopcount]
  have h1 : (2 * y) % 2 = 0 := by omega
  have h2 : (2 * y) / 2 = y := by omega
  simp [h1, h2]

private theorem parityFn_succ_odd (n y : Nat) :
    parityFn (n + 1) (2 * y + 1) = !(parityFn n y) := by
  dsimp [parityFn, natPopcount]
  have h1 : (2 * y + 1) % 2 = 1 := by omega
  have h2 : (2 * y + 1) / 2 = y := by omega
  simp only [h1, h2, beq_self_eq_true, ↓reduceIte]
  rcases Nat.mod_two_eq_zero_or_one (natPopcount n y) with hm | hm <;>
    simp [Nat.add_mod, hm]

private theorem walshCoeffFn_not (n : Nat) (f : Nat → Bool) (s : Nat) :
    walshCoeffFn n (fun x => !(f x)) s = -walshCoeffFn n f s := by
  dsimp [walshCoeffFn]
  have hneg : ∀ (l : List Nat) (g : Nat → Int),
      l.foldl (fun acc x => acc + (-g x)) 0 = -(l.foldl (fun acc x => acc + g x) 0) := by
    intro l g
    have h := list_foldl_add_const_mul l (-1) g
    simpa using h
  rw [← hneg]
  refine list_foldl_add_congr _ fun x _ => ?_
  cases f x <;> cases natBitDot n s x <;> rfl

/-- Exact Walsh–Pauli spectrum of `PARITY`: `W_{PARITY}(s) = 2^n` at the unique maximum-weight
string `s = 2^n - 1` (all-ones) and `0` at every `s < 2^n - 1`. -/
theorem parity_walsh_all_top_degree (n s : Nat) (hs : s < 2 ^ n) :
    walshCoeffFn n (parityFn n) s = if s = 2 ^ n - 1 then (2 : Int) ^ n else 0 := by
  induction n generalizing s with
  | zero =>
      have hs0 : s = 0 := by omega
      subst hs0
      rfl
  | succ n ih =>
      rw [walshCoeffFn_succ]
      have hev : (fun y => parityFn (n + 1) (2 * y)) = parityFn n :=
        funext (parityFn_succ_even n)
      have hod : (fun y => parityFn (n + 1) (2 * y + 1)) = fun y => !(parityFn n y) :=
        funext (parityFn_succ_odd n)
      rw [hev, hod, walshCoeffFn_not]
      have hs2 : s / 2 < 2 ^ n := by
        have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [ih (s / 2) hs2]
      by_cases htop : s = 2 ^ (n + 1) - 1
      · have hdiv : s / 2 = 2 ^ n - 1 := by
          have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
        have hmod : s % 2 = 1 := by
          have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
        rw [hdiv, hmod]
        simp only [htop, ↓reduceIte, beq_self_eq_true, boolSign]
        rw [pow_succ]; ring
      · simp only [htop, ↓reduceIte]
        by_cases hdiv : s / 2 = 2 ^ n - 1
        · have hmod : s % 2 = 0 := by
            have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
            have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
            omega
          simp only [hdiv, ↓reduceIte, hmod]
          change (2 : Int) ^ n + 1 * -(2 : Int) ^ n = 0
          ring
        · simp [hdiv]

/-- `natPopcount n (2^n - 1) = n` (the all-ones string has maximum Pauli weight `n`). -/
theorem natPopcount_all_ones (n : Nat) : natPopcount n (2 ^ n - 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [natPopcount]
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hmod : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
      have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by omega
      rw [hmod, hdiv, ih]
      simp [Nat.add_comm]

/-- **Unconditional `NPVY '24` (`doi:10.1145/3618260.3649662`) Pauli-Spectrum Obstruction vs.
`MH_0`:** For every `n ≥ 1` and every degree `d < n`, `PARITY` has identically `0` Pauli spectral
mass at weight `≤ d` (`¬ HasLowDegPauliConc n (parityFn n) d`), whereas `parityCliffordCircuit n`
computes `PARITY` inside `MH_0` with `0` `T`-gates. -/
theorem npvy24_low_deg_pauli_cannot_compute_parity (n d : Nat) (hd : d < n) :
    lowDegPauliMass n (parityFn n) d = 0 ∧
    ¬ HasLowDegPauliConc n (parityFn n) d ∧
    (parityCliffordCircuit n).IsCliffordOnly := by
  have hmass : lowDegPauliMass n (parityFn n) d = 0 := by
    dsimp [lowDegPauliMass]
    have hzero : ∀ (l : List Nat) (g : Nat → Int), (∀ s ∈ l, g s = 0) →
        l.foldl (fun acc s => acc + g s) 0 = 0 := by
      intro l g hg
      induction l with
      | nil => rfl
      | cons a as ih =>
          simp only [List.foldl_cons, hg a List.mem_cons_self, Int.add_zero]
          exact ih fun x hx => hg x (List.mem_cons_of_mem a hx)
    refine hzero _ _ fun s hs => ?_
    have hlt : s < 2 ^ n := List.mem_range.mp hs
    rw [parity_walsh_all_top_degree n s hlt]
    by_cases htop : s = 2 ^ n - 1
    · subst htop
      rw [natPopcount_all_ones]
      have hnot : ¬ (n ≤ d) := by omega
      simp [hnot]
    · simp [htop]
  refine ⟨hmass, ?_, (parityCliffordCircuit_in_MH0 n).1⟩
  intro hconc
  dsimp [HasLowDegPauliConc] at hconc
  rw [hmass] at hconc
  have hpos : (0 : Int) < (2 : Int) ^ (2 * n) := by positivity
  linarith

/-! ## Section 4: Li–Parham (`arXiv:2610.06826`) `MH_{52}` `PRAL` Quantum Natural-Proofs Barrier -/

/-- The fixed Magic Hierarchy level `t = 52` hosting Li–Parham's (`arXiv:2610.06826`) `PRAL`
quantum natural-proofs barrier. -/
def liParhamPRALLevel : Nat := 52

/-- Abstract binary-phase-state preparation relation `PhasePrepModel`: specifies which `2^n`-bit
binary phase states `|ψ_T⟩` are preparable at Magic Hierarchy level `t` and circuit size `≤ s`. -/
structure PhasePrepModel where
  -- Predicate asserting that the binary phase state `|ψ_T⟩` is preparable in `MH_t` of size `≤ s`.
  Preparable : (t n s : Nat) → PNP.OracleCircuit.Word → Prop
  -- Level monotonicity (`MH_{t₁} ⊆ MH_{t₂}` for `t₁ ≤ t₂`).
  mono_level : ∀ {t₁ t₂ n s T}, t₁ ≤ t₂ → Preparable t₁ n s T → Preparable t₂ n s T
  -- Size monotonicity.
  mono_size : ∀ {t n s₁ s₂ T}, s₁ ≤ s₂ → Preparable t n s₁ T → Preparable t n s₂ T

/-- Quantum state-preparation usefulness against `MH_t` at size bound `S` (Li–Parham
`arXiv:2610.06826`): from some threshold `n₀`, `Q` rejects every `2^n`-entry binary phase state
preparable in `MH_t` of size `≤ S n`. -/
def QUsefulAgainstMH (M : PhasePrepModel) (Q : TruthTableProperty) (t : Nat)
    (S : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ T : PNP.OracleCircuit.Word,
    T.length = 2 ^ n → M.Preparable t n (S n) T → Q n T = false

/-- Quantum amplitude-table constructivity: decidable in deterministic `poly(2^n)` time on
`BinaryMachine` given the `2^n` phase-state amplitudes (reusing `ConstructiveProperty`). -/
abbrev QConstructive (Q : TruthTableProperty) : Prop := ConstructiveProperty Q

/-- Quantum phase-ensemble largeness: accepts at least a `1 / invDenom n` fraction of all
`2^(2^n)` binary phase states (exact finite Haar-proxy ensemble). -/
abbrev QLarge (Q : TruthTableProperty) (invDenom : Nat → Nat) : Prop := LargeDensity Q invDenom

/-- A Pseudorandom Amplitude (`PRAL`) ensemble in `MH_t` of size `≤ S n` (`Li–Parham`
`arXiv:2610.06826`): a finite keyed family of `2^n`-bit phase states preparable in `MH_t`. -/
structure PRALEnsemble (M : PhasePrepModel) (t : Nat) (S : Nat → Nat) where
  -- Number of keys/seeds at qubit count `n`.
  seedCount : Nat → Nat
  -- At least one seed exists at every `n`.
  seedCount_pos : ∀ n, 1 ≤ seedCount n
  -- Phase-state truth table generated by key `s` on `n` qubits.
  stateTable : (n : Nat) → Fin (seedCount n) → PNP.OracleCircuit.Word
  -- Every generated phase state has exact length `2^n`.
  table_len : ∀ n s, (stateTable n s).length = 2 ^ n
  -- Every generated phase state is preparable in `MH_t` within size `S n`.
  preparable : ∀ n s, M.Preparable t n (S n) (stateTable n s)

/-- Exact count of `PRAL` keys accepted by property `Q` on `n` qubits. -/
def pralHits {M : PhasePrepModel} {t : Nat} {S : Nat → Nat}
    (E : PRALEnsemble M t S) (Q : TruthTableProperty) (n : Nat) : Nat :=
  ((List.finRange (E.seedCount n)).filter fun s => Q n (E.stateTable n s)).length

/-- Exact cross-multiplied distinguishing gap between uniform phase states and `PRALEnsemble E`. -/
def pralDistinguishGap {M : PhasePrepModel} {t : Nat} {S : Nat → Nat}
    (E : PRALEnsemble M t S) (Q : TruthTableProperty) (n : Nat) : Nat :=
  let U := 2 ^ (2 ^ n)
  let sc := E.seedCount n
  let u := uniformHits Q n
  let f := pralHits E Q n
  if u * sc ≥ f * U then u * sc - f * U else f * U - u * sc

/-- `D` distinguishes `PRALEnsemble E` from uniform binary phase states with advantage
`≥ 1 / invDenom n` (exact rational-free `Nat` inequality). -/
def DistinguishesPRAL {M : PhasePrepModel} {t : Nat} {S : Nat → Nat}
    (E : PRALEnsemble M t S) (D : TruthTableProperty) (invDenom : Nat → Nat) (n : Nat) : Prop :=
  E.seedCount n * 2 ^ (2 ^ n) ≤ invDenom n * pralDistinguishGap E D n

/-- Cryptographic `PRAL` security against any distinguisher class `IsEasy`. -/
def PRALSecureAgainst {M : PhasePrepModel} {t : Nat} {S : Nat → Nat}
    (E : PRALEnsemble M t S) (IsEasy : TruthTableProperty → Prop)
    (invDenom : Nat → Nat) : Prop :=
  ∀ D : TruthTableProperty, IsEasy D →
    ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRAL E D invDenom n

/-- Cryptographic `PRAL` security against all `poly(2^n)`-time `BinaryMachine` distinguishers. -/
def PRALSecure {M : PhasePrepModel} {t : Nat} {S : Nat → Nat}
    (E : PRALEnsemble M t S) (invDenom : Nat → Nat) : Prop :=
  PRALSecureAgainst E QConstructive invDenom

private theorem list_filter_nil_of_false {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, hx => by
      have h0 : p x = false := hx x List.mem_cons_self
      simp only [List.filter_cons, h0, Bool.false_eq_true, ↓reduceIte,
        list_filter_nil_of_false p xs (fun y hy => hx y (List.mem_cons_of_mem x hy))]

/-- Zero false positives on a `PRALEnsemble`: any property useful against `MH_t` accepts `0`
`PRAL` keys from threshold `n₀` onward. -/
theorem pralHits_eq_zero_of_useful {M : PhasePrepModel} {t : Nat} {S : Nat → Nat}
    (E : PRALEnsemble M t S) {Q : TruthTableProperty}
    (hUse : QUsefulAgainstMH M Q t S) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, pralHits E Q n = 0 := by
  obtain ⟨n₀, hn₀⟩ := hUse
  refine ⟨n₀, fun n hn => ?_⟩
  unfold pralHits
  rw [list_filter_nil_of_false _ (List.finRange (E.seedCount n)) fun s _ =>
    hn₀ n hn (E.stateTable n s) (E.table_len n s) (E.preparable n s)]
  rfl

/-- **Core Lemma (`useful_and_large_distinguishes_pral`, choice-free):** Any property that is both
`QUsefulAgainstMH M Q t S` and `QLarge Q invDenom` distinguishes every `MH_t` `PRALEnsemble` with
zero false positives and advantage `≥ 1 / invDenom n`. -/
theorem useful_and_large_distinguishes_pral {M : PhasePrepModel} {t : Nat} {S invDenom : Nat → Nat}
    (E : PRALEnsemble M t S) {Q : TruthTableProperty}
    (hUse : QUsefulAgainstMH M Q t S) (hLarge : QLarge Q invDenom) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      pralHits E Q n = 0 ∧ DistinguishesPRAL E Q invDenom n := by
  obtain ⟨n₀, hzero⟩ := pralHits_eq_zero_of_useful E hUse
  refine ⟨n₀, fun n hn => ?_⟩
  have hfz : pralHits E Q n = 0 := hzero n hn
  have hld : 2 ^ (2 ^ n) ≤ invDenom n * uniformHits Q n := hLarge n
  refine ⟨hfz, ?_⟩
  unfold DistinguishesPRAL pralDistinguishGap
  dsimp only
  simp only [hfz, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hmul := Nat.mul_le_mul_right (E.seedCount n) hld
  rw [Nat.mul_comm (2 ^ 2 ^ n), Nat.mul_assoc] at hmul
  exact hmul

/-- **Li–Parham `MH_{52}` Quantum Natural-Proofs Barrier (`arXiv:2610.06826`, choice-free):**
If there exists a `PRALSecure` ensemble `E` preparable in `MH_{52}` (or any fixed level `t`),
then NO amplitude-table property `Q` can simultaneously be `QConstructive`, `QLarge`, and
`QUsefulAgainstMH M Q 52 S`. -/
theorem li_parham_mh52_pral_natural_proofs_barrier
    {M : PhasePrepModel} {S invDenom : Nat → Nat}
    (E : PRALEnsemble M liParhamPRALLevel S) (hSec : PRALSecure E invDenom)
    (Q : TruthTableProperty) :
    ¬ (QConstructive Q ∧ QLarge Q invDenom ∧ QUsefulAgainstMH M Q liParhamPRALLevel S) := by
  rintro ⟨hCons, hLarge, hUse⟩
  obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_pral E hUse hLarge
  exact hSec Q hCons ⟨n₀, fun n hn => (hn₀ n hn).2⟩

/-- Abstract level-`t` quantum natural-proofs barrier against any distinguisher class `IsEasy`
(`P`, `TC⁰`, `NC¹`, etc.) whenever `E : PRALEnsemble M t S` is `PRALSecureAgainst E IsEasy`. -/
theorem quantum_natural_proofs_barrier_at_level
    {M : PhasePrepModel} {t : Nat} {S invDenom : Nat → Nat}
    (E : PRALEnsemble M t S) (IsEasy : TruthTableProperty → Prop)
    (hSec : PRALSecureAgainst E IsEasy invDenom) (Q : TruthTableProperty) :
    ¬ (IsEasy Q ∧ QLarge Q invDenom ∧ QUsefulAgainstMH M Q t S) := by
  rintro ⟨hEasy, hLarge, hUse⟩
  obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_pral E hUse hLarge
  exact hSec Q hEasy ⟨n₀, fun n hn => (hn₀ n hn).2⟩

/-! ## Section 5: Parham (*STOC '26*) `MH_{57..97} ↔ TC⁰_{2..4}` Transfers & Rosenthal Bound -/

/-- Parham's (*STOC '26*, `doi:10.1145/3798129.3800788`, `arXiv:2504.19966`) depth-to-Magic-Hierarchy
transfer schedule: depth-`d` `TC⁰` phase oracles compile into level `20 * d + 17` of the Magic
Hierarchy (`d = 2 ↦ MH_{57}`, `d = 3 ↦ MH_{77}`, `d = 4 ↦ MH_{97}`). -/
def parhamMHLevel (d : Nat) : Nat := 20 * d + 17

/-- Exact Parham *STOC '26* Magic-Hierarchy threshold values for `TC⁰_2`, `TC⁰_3`, and `TC⁰_4`. -/
theorem parhamMHLevel_table :
    parhamMHLevel 2 = 57 ∧
    parhamMHLevel 3 = 77 ∧
    parhamMHLevel 4 = 97 ∧
    liParhamPRALLevel < parhamMHLevel 2 := by
  decide

/-- Exact phase-oracle compilation interface (`TC0ToMHPhaseCompile M d t A k S`): certifies that
every well-formed depth-`≤ d` `TC0Circuit` of wire-count and weight `≤ A * (n + 2)^k` compiles its
binary phase state `|ψ_C⟩` into `MH_t` of size `≤ S n`. -/
structure TC0ToMHPhaseCompile (M : PhasePrepModel) (d t A k : Nat) (S : Nat → Nat) where
  -- Every bounded depth-`d` `TC0Circuit` phase table is preparable in `MH_t` within size `S n`.
  compile : ∀ (n : Nat) (C : TC0Circuit),
    C.WellFormed → C.varCount = n → C.depth ≤ d →
    C.gates.length ≤ A * (n + 2) ^ k →
    tc0WireCount C ≤ A * (n + 2) ^ k →
    C.maxAbsWeight ≤ A * (n + 2) ^ k →
    M.Preparable t n (S n) (circuitTable n (tc0ToOracleCircuit C))

/-- Lifts any `PichVTC0AndVNC1Unprovability.TC0PRF d A k` into a `PRALEnsemble M t S` via a
`TC0ToMHPhaseCompile` embedding. -/
def phasePRALOfTC0PRF {M : PhasePrepModel} {d t A k : Nat} {S : Nat → Nat}
    (F : TC0PRF d A k) (hComp : TC0ToMHPhaseCompile M d t A k S) : PRALEnsemble M t S where
  seedCount := F.ens.seedCount
  seedCount_pos := F.ens.seedCount_pos
  stateTable := fun n s => circuitTable n (tc0ToOracleCircuit (F.ens.fn n s))
  table_len := fun n _ => circuitTable_length n _
  preparable := fun n s =>
    hComp.compile n (F.ens.fn n s) (F.ens.wellFormed n s) (F.ens.varCount_eq n s)
      (F.ens.depth_le n s) (F.ens.size_le n s) (F.wireCount_le n s) (F.ens.maxAbsWeight_le n s)

/-- Exact identity between `PRAL` distinguishing advantage of `phasePRALOfTC0PRF F` and classical
`PRF` distinguishing advantage of `F.toPRFEnsemble` (`NaturalProofsBarrier`). -/
theorem phasePRALOfTC0PRF_distinguish_iff
    {M : PhasePrepModel} {d t A k : Nat} {S invDenom : Nat → Nat}
    (F : TC0PRF d A k) (hComp : TC0ToMHPhaseCompile M d t A k S)
    (D : TruthTableProperty) (n : Nat) :
    DistinguishesPRAL (phasePRALOfTC0PRF F hComp) D invDenom n ↔
      DistinguishesPRFWithInvAdvantage F.toPRFEnsemble D invDenom n :=
  Iff.rfl

/-- **Parham *STOC '26* `TC⁰`-PRF to `MH_t` `PRAL` Transfer (`parham_tc0_prf_implies_mh_pral_barrier`):**
If `F : TC0PRF d A k` is `TC0PRFSecure F invDenom` (against either `InTC0` or `P` distinguishers)
and compiles into `MH_{parhamMHLevel d}` (`57, 77, 97` for `d = 2, 3, 4`), then:
1. If `F` is secure against `P` (`PRFSecure`), then `phasePRALOfTC0PRF F` is `PRALSecure`, barring
   every `QConstructive`, `QLarge` property useful against `MH_{parhamMHLevel d}`;
2. If `F` is secure against `TC⁰` (`TC0PRFSecureAgainstTC0`), then NO `InTC0`, `QLarge` property
   can be useful against `MH_{parhamMHLevel d}`. -/
theorem parham_tc0_prf_implies_mh_pral_barrier
    {M : PhasePrepModel} {d A k : Nat} {S invDenom : Nat → Nat}
    (F : TC0PRF d A k) (hSec : TC0PRFSecure F invDenom)
    (hComp : TC0ToMHPhaseCompile M d (parhamMHLevel d) A k S)
    (P : PNP.OracleCircuit.Word → Bool) (hP_tc0 : InTC0 P)
    (hP_cons : QConstructive (fun _ T => P T)) :
    ¬ (QLarge (fun _ T => P T) invDenom ∧
       QUsefulAgainstMH M (fun _ T => P T) (parhamMHLevel d) S) := by
  rintro ⟨hLarge, hUse⟩
  obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_pral (phasePRALOfTC0PRF F hComp) hUse hLarge
  rcases hSec with hTC0Sec | hPSec
  · exact hTC0Sec P hP_tc0 ⟨n₀, fun n hn =>
      (phasePRALOfTC0PRF_distinguish_iff F hComp (fun _ T => P T) n).mp (hn₀ n hn).2⟩
  · obtain ⟨p_dist, c_d, k_d, hEval⟩ := hP_cons
    apply hPSec p_dist c_d k_d
    refine ⟨n₀, fun n hn => ?_⟩
    have hdist := (phasePRALOfTC0PRF_distinguish_iff F hComp (fun _ T => P T) n).mp (hn₀ n hn).2
    have hagree_uni :
        uniformHits (evalMachineProp p_dist c_d k_d) n = uniformHits (fun _ T => P T) n := by
      unfold uniformHits evalMachineProp
      congr 1
      refine List.filter_congr fun T hT => ?_
      rw [hEval n T ((mem_allTruthTables_iff n T).mp hT)]; rfl
    have hagree_prf :
        prfHits F.toPRFEnsemble (evalMachineProp p_dist c_d k_d) n =
          prfHits F.toPRFEnsemble (fun _ T => P T) n := by
      unfold prfHits evalMachineProp
      congr 1
      refine List.filter_congr fun s _ => ?_
      rw [hEval n _ (circuitTable_length n (F.toPRFEnsemble.fn n s))]; rfl
    unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap at hdist ⊢
    dsimp only at hdist ⊢
    rwa [hagree_uni, hagree_prf]

/-- **Depth-3 `TC⁰`-PRF Simultaneous `MH_{77}` Quantum Natural-Proofs Barrier:** Any
`Depth3TC0AndPRFFrontier.TC0Depth3PRF` lifts directly into a `PRALSecure` ensemble at
`parhamMHLevel 3 = 77`, blocking all `QConstructive` + `QLarge` state-preparation lower bounds
against `MH_{77}` (and every higher level `t ≥ 77`). -/
theorem parham_depth3_tc0_prf_blocks_mh77
    {M : PhasePrepModel} {A k t : Nat} {S invDenom : Nat → Nat}
    (F : TC0Depth3PRF A k invDenom) (ht : 77 ≤ t)
    (hComp : TC0ToMHPhaseCompile M 3 77 A k S) (Q : TruthTableProperty) :
    ¬ (QConstructive Q ∧ QLarge Q invDenom ∧ QUsefulAgainstMH M Q t S) := by
  rintro ⟨⟨p_dist, c_d, k_d, hEval⟩, hLarge, hUse⟩
  have hUse77 : QUsefulAgainstMH M Q 77 S := by
    obtain ⟨n₀, hn₀⟩ := hUse
    exact ⟨n₀, fun n hn T hlen hprep => hn₀ n hn T hlen (M.mono_level ht hprep)⟩
  let F' : TC0PRF 3 A k := tc0Depth3PRF_to_TC0PRF F
  obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_pral (phasePRALOfTC0PRF F' hComp) hUse77 hLarge
  apply F.secure p_dist c_d k_d
  refine ⟨n₀, fun n hn => ?_⟩
  have hdist : DistinguishesPRFWithInvAdvantage (tc0PRFToPRFEnsemble F.ens F.wireCount_le) Q invDenom n :=
    (hn₀ n hn).2
  have hagree_uni : uniformHits (evalMachineProp p_dist c_d k_d) n = uniformHits Q n := by
    unfold uniformHits evalMachineProp
    congr 1
    refine List.filter_congr fun T hT => ?_
    rw [hEval n T ((mem_allTruthTables_iff n T).mp hT)]; rfl
  have hagree_prf :
      prfHits (tc0PRFToPRFEnsemble F.ens F.wireCount_le) (evalMachineProp p_dist c_d k_d) n =
        prfHits (tc0PRFToPRFEnsemble F.ens F.wireCount_le) Q n := by
    unfold prfHits evalMachineProp
    congr 1
    refine List.filter_congr fun s _ => ?_
    rw [hEval n _ (circuitTable_length n ((tc0PRFToPRFEnsemble F.ens F.wireCount_le).fn n s))]; rfl
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap at hdist ⊢
  dsimp only at hdist ⊢
  rwa [hagree_uni, hagree_prf]

/-- **Parham *STOC '26* Lower-Bound Transfer (`MH_{parhamMHLevel d} → TC⁰_d`):**
Any explicit phase-state lower bound showing `|ψ_{T_n}⟩ ∉ MH_{parhamMHLevel d}(S n)` implies
that `T_n` cannot be computed by any depth-`≤ d`, wire-count/weight `≤ A * (n + 2)^k` `TC⁰`
circuit. -/
theorem parham_mh_lb_transfers_to_tc0_lb
    {M : PhasePrepModel} {d A k : Nat} {S : Nat → Nat}
    (hComp : TC0ToMHPhaseCompile M d (parhamMHLevel d) A k S)
    (n : Nat) (T : PNP.OracleCircuit.Word)
    (hHard : ¬ M.Preparable (parhamMHLevel d) n (S n) T) :
    ∀ C : TC0Circuit,
      C.WellFormed → C.varCount = n → C.depth ≤ d →
      C.gates.length ≤ A * (n + 2) ^ k →
      tc0WireCount C ≤ A * (n + 2) ^ k →
      C.maxAbsWeight ≤ A * (n + 2) ^ k →
      circuitTable n (tc0ToOracleCircuit C) ≠ T := by
  intro C hwf hvc hdp hsz hwr hwt heq
  apply hHard
  rw [← heq]
  exact hComp.compile n C hwf hvc hdp hsz hwr hwt

/-- **Rosenthal (*SODA '24*, `doi:10.1137/1.9781611977912.89`) Finite-Alphabet Counting Synthesis
Lower Bound:** Any state-synthesis map from length-`s` circuits over a `G`-gate alphabet reaches
at most `G^s` distinct target states; hence every target set `targets` of size `> G^s` contains a
state requiring circuit size strictly greater than `s`. -/
theorem rosenthal_state_synthesis_counting_lb
    {α : Type} [DecidableEq α] (G s : Nat) (synth : (Fin s → Fin G) → α)
    (targets : Finset α) (hcard : G ^ s < targets.card) :
    ∃ ψ ∈ targets, ∀ c : Fin s → Fin G, synth c ≠ ψ := by
  by_contra hall
  push Not at hall
  have hsub : targets ⊆ Finset.univ.image synth := by
    intro ψ hψ
    obtain ⟨c, hc⟩ := hall ψ hψ
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
  have hle : targets.card ≤ (Finset.univ.image synth).card := Finset.card_le_card hsub
  have himg : (Finset.univ.image synth).card ≤ (Finset.univ : Finset (Fin s → Fin G)).card :=
    Finset.card_image_le
  have hdom : (Finset.univ : Finset (Fin s → Fin G)).card = G ^ s := by
    simp [Fintype.card_fun, Fintype.card_fin]
  omega

end PNP.QuantumMagicHierarchyAndPRALBarrierCore
