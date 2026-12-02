/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeterministicQueryLiftingCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# XOR Communication, Discrete Fourier Analysis on `𝔽₂^n`, & Spectral Rank = Sparsity

This module establishes the foundational discrete harmonic analysis, linear-algebraic rank theory,
and parity-decision-tree simulation primitives for XOR functions `F(x, y) = f(x ⊕ y)` studied in
Hatami, Hosseini, and Lovett (*FOCS 2016*, pp. 282–288; *SIAM J. Comput.* 47(1):208–217, 2018,
`doi:10.1137/17m1136869`):

1. **Finite `𝔽₂^n` Bit Vectors, Inner Product, & Walsh–Hadamard Characters:**
   - Defines `vecZero`, `vecUnit`, `vecXor`, the mod-2 inner product `f2Dot` via `ZMod 2` dot
     products over `Assignment n = Fin n → Bool`, and the multiplicative characters
     `walshCharF F S x = (-1)^{⟨S, x⟩}` over any ring `F`.
   - Proves exact character-sum cancellation (`sum_walshCharF`) and Walsh–Hadamard orthogonality
     (`sum_walshCharF_mul`) whenever `(2 : F) ≠ 0`.
2. **Discrete Fourier Transform, Parseval / Plancherel, Convolution, & Spectral Rank = Sparsity:**
   - Defines `fourierCoeff F g S`, unnormalized integer/field transform `unnormHat F g S`,
     `fourierSupport F g`, `fourierSparsity F g`, and normalized XOR convolution `conv F g h`.
   - Proves exact Fourier inversion (`fourier_inversion`), Plancherel (`plancherel_identity`),
     Parseval (`parseval_identity`, `parseval_boolSign`), and the convolution theorem
     (`fourierCoeff_conv`).
   - Proves the exact diagonalization `xorMatrix g = H_n * diagonal (fourierCoeff F g) * H_n`
     and deduces the **Spectral Rank = Fourier Sparsity Theorem**
     (`xorMatrix_rank_eq_fourierSparsity`): for every field `F` with `(2 : F) ≠ 0` (including
     `ℚ` and `ℝ`) and every `g : Assignment n → F`, `rank(M_{g ∘ ⊕}) = |supp(ĝ)|`.
   - Specializes to both `{0, 1}` (`boolZeroOne`) and `{±1}` (`boolSign`) Boolean encodings and
     bounds `|sparsity₀₁(f) - sparsity_±(f)| ≤ 1`.
3. **Parity Decision Trees (`ParityDT`), `D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f)`, & Log-Rank Lower Bound:**
   - Defines syntactic parity decision trees `ParityDT n α` querying `⟨a, x⟩ ∈ Bool`, embeds
     standard query trees `QueryDT n α` (`PDT(f) ≤ DT(f)`), and proves the exact 2-round
     deterministic communication simulation `hasCCCost_xorLift_le_two_mul_pdt`
     (`D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f)`).
   - Proves `xorMatrix_rank_le_rectPartition` (`rank(M_{f ∘ ⊕}) ≤ χ(f ∘ ⊕)`) and deduces
     `fourierSparsity_le_two_pow_ccCost` and `log2_fourierSparsity_le_ccCost`
     (`log₂ rank(M_{f ∘ ⊕}) ≤ D^{cc}(f ∘ ⊕)`).
   - Establishes the duality between `ParityDT` leaves and disjoint monochromatic affine-subspace
     partitions (`pdt_to_affineSubspacePartition`).

## References

- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2016 / 2018), *Structure of protocols for XOR
  functions*, *FOCS 2016*, pp. 282–288, `doi:10.1109/focs.2016.38`; *SIAM J. Comput.*
  47(1):208–217 (2018), `doi:10.1137/17m1136869`.
- Anna Bernasconi and Bruno Codenotti (1999), *Spectral analysis of Boolean functions as a graph
  eigenvalue problem*, *IEEE Trans. Comput.* 48(3):345–351.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.XORCommFourierSparsityCore

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore
  (QueryDT dtDepth dtComputeFn HasDTDepth DetCommProtocol DetCommProtocol.eval
    DetCommProtocol.ccCost DetCommProtocol.ComputesFn HasCCCost MonoRect MonoRectPartition
    rectPartition_le_two_pow_ccCost log2_rectPartition_le_ccCost)

/-! ## Section 1: Finite `𝔽₂^n` Bit Vectors, Inner Product, & Walsh–Hadamard Characters -/

/-- All-false zero vector in `Assignment n = Fin n → Bool`. -/
def vecZero (n : Nat) : Assignment n := fun _ => false

/-- Standard basis vector `e_i` in `Assignment n`. -/
def vecUnit (n : Nat) (i : Fin n) : Assignment n := fun j => decide (j = i)

/-- Componentwise bitwise XOR on `Assignment n`. -/
def vecXor {n : Nat} (u v : Assignment n) : Assignment n := fun i => xor (u i) (v i)

/-- Embed a Boolean vector `u : Assignment n` into `Fin n → ZMod 2`. -/
def vecZMod {n : Nat} (u : Assignment n) : Fin n → ZMod 2 := fun i => if u i then 1 else 0

/-- Project a `ZMod 2` vector `v : Fin n → ZMod 2` back to `Assignment n`. -/
def zmodToVec {n : Nat} (v : Fin n → ZMod 2) : Assignment n := fun i => decide (v i = 1)

/-- `vecZMod` and `zmodToVec` form an equivalence `Assignment n ≃ (Fin n → ZMod 2)`. -/
def vecZModEquiv (n : Nat) : Assignment n ≃ (Fin n → ZMod 2) where
  toFun := vecZMod
  invFun := zmodToVec
  left_inv u := by
    funext i
    dsimp only [vecZMod, zmodToVec]
    by_cases h : u i = true
    · simp [h]
    · have hf : u i = false := Bool.eq_false_iff.mpr h
      simp [hf]
  right_inv v := by
    funext i
    dsimp only [vecZMod, zmodToVec]
    by_cases hv : v i = 1
    · simp [hv]
    · have hlt : (v i).val < 2 := ZMod.val_lt (v i)
      have hne1 : (v i).val ≠ 1 := by
        intro hval
        apply hv
        rw [← ZMod.natCast_zmod_val (v i), hval]
        simp
      have h0 : (v i).val = 0 := by omega
      have hv0 : v i = 0 := by rw [← ZMod.natCast_zmod_val (v i), h0]; simp
      simp [hv, hv0]

/-- `vecZMod` maps `vecZero n` to `0`. -/
@[simp] theorem vecZMod_zero (n : Nat) : vecZMod (vecZero n) = 0 := by
  funext i; simp [vecZMod, vecZero]

/-- `vecZMod` maps `vecXor u v` to `vecZMod u + vecZMod v` in `Fin n → ZMod 2`. -/
@[simp] theorem vecZMod_xor {n : Nat} (u v : Assignment n) :
    vecZMod (vecXor u v) = vecZMod u + vecZMod v := by
  funext i
  dsimp only [vecZMod, vecXor, Pi.add_apply]
  by_cases hu : u i = true <;> by_cases hv : v i = true
  · simp [hu, hv]
    exact (by decide : (0 : ZMod 2) = 1 + 1)
  · have hvf : v i = false := Bool.eq_false_iff.mpr hv
    simp [hu, hvf]
  · have huf : u i = false := Bool.eq_false_iff.mpr hu
    simp [huf, hv]
  · have huf : u i = false := Bool.eq_false_iff.mpr hu
    have hvf : v i = false := Bool.eq_false_iff.mpr hv
    simp [huf, hvf]

/-- `vecZMod` is injective on `Assignment n`. -/
theorem vecZMod_injective (n : Nat) : Function.Injective (vecZMod (n := n)) :=
  (vecZModEquiv n).injective

/-- Commutativity of `vecXor`. -/
theorem vecXor_comm {n : Nat} (u v : Assignment n) : vecXor u v = vecXor v u :=
  funext fun i => Bool.xor_comm (u i) (v i)

/-- Associativity of `vecXor`. -/
theorem vecXor_assoc {n : Nat} (u v w : Assignment n) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) :=
  funext fun i => Bool.xor_assoc (u i) (v i) (w i)

/-- Self-cancellation of `vecXor`. -/
@[simp] theorem vecXor_self {n : Nat} (u : Assignment n) : vecXor u u = vecZero n :=
  funext fun i => Bool.xor_self (u i)

/-- Left identity of `vecXor`. -/
@[simp] theorem vecXor_zero_left {n : Nat} (u : Assignment n) : vecXor (vecZero n) u = u :=
  funext fun i => Bool.false_xor (u i)

/-- Right identity of `vecXor`. -/
@[simp] theorem vecXor_zero_right {n : Nat} (u : Assignment n) : vecXor u (vecZero n) = u :=
  funext fun i => Bool.xor_false (u i)

/-- Involutive cancellation `(u ⊕ v) ⊕ v = u`. -/
@[simp] theorem vecXor_cancel_right {n : Nat} (u v : Assignment n) :
    vecXor (vecXor u v) v = u := by
  rw [vecXor_assoc, vecXor_self, vecXor_zero_right]

/-- Involutive cancellation `u ⊕ (u ⊕ v) = v`. -/
@[simp] theorem vecXor_cancel_left {n : Nat} (u v : Assignment n) :
    vecXor u (vecXor u v) = v := by
  rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]

/-- `vecXor u v = vecZero n` iff `u = v`. -/
theorem vecXor_eq_zero_iff {n : Nat} (u v : Assignment n) :
    vecXor u v = vecZero n ↔ u = v := by
  constructor
  · intro h
    calc u = vecXor (vecXor u v) v := (vecXor_cancel_right u v).symm
      _ = vecXor (vecZero n) v := by rw [h]
      _ = v := vecXor_zero_left v
  · intro h; subst h; exact vecXor_self u

/-- Equiv given by XOR-translating by a fixed vector `v : Assignment n`. -/
def xorShiftEquiv {n : Nat} (v : Assignment n) : Assignment n ≃ Assignment n where
  toFun x := vecXor x v
  invFun x := vecXor x v
  left_inv x := vecXor_cancel_right x v
  right_inv x := vecXor_cancel_right x v

/-- Sum over `Assignment n` is invariant under XOR translation by `v`. -/
theorem sum_xor_shift {n : Nat} {M : Type*} [AddCommMonoid M]
    (v : Assignment n) (g : Assignment n → M) :
    ∑ x : Assignment n, g (vecXor x v) = ∑ x : Assignment n, g x :=
  Equiv.sum_comp (xorShiftEquiv v) g

/-- Mod-2 inner product `⟨u, v⟩ = ∑_{i < n} u_i v_i (mod 2)` over `Assignment n`. -/
def f2Dot {n : Nat} (u v : Assignment n) : Bool :=
  decide (dotProduct (vecZMod u) (vecZMod v) = 1)

private theorem decide_zmod2_add_eq_xor (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Symmetry of the mod-2 inner product `f2Dot u v = f2Dot v u`. -/
theorem f2Dot_comm {n : Nat} (u v : Assignment n) : f2Dot u v = f2Dot v u := by
  dsimp only [f2Dot]
  rw [dotProduct_comm]

/-- Left zero vanishing of `f2Dot`. -/
@[simp] theorem f2Dot_zero_left {n : Nat} (v : Assignment n) : f2Dot (vecZero n) v = false := by
  dsimp only [f2Dot]
  rw [vecZMod_zero, zero_dotProduct]
  decide

/-- Right zero vanishing of `f2Dot`. -/
@[simp] theorem f2Dot_zero_right {n : Nat} (u : Assignment n) : f2Dot u (vecZero n) = false := by
  rw [f2Dot_comm, f2Dot_zero_left]

/-- Left additivity of `f2Dot` under bitwise XOR. -/
theorem f2Dot_xor_left {n : Nat} (u v w : Assignment n) :
    f2Dot (vecXor u v) w = xor (f2Dot u w) (f2Dot v w) := by
  dsimp only [f2Dot]
  rw [vecZMod_xor, add_dotProduct, decide_zmod2_add_eq_xor]

/-- Right additivity of `f2Dot` under bitwise XOR. -/
theorem f2Dot_xor_right {n : Nat} (u v w : Assignment n) :
    f2Dot u (vecXor v w) = xor (f2Dot u v) (f2Dot u w) := by
  rw [f2Dot_comm u (vecXor v w), f2Dot_xor_left, f2Dot_comm v u, f2Dot_comm w u]

/-- Inner product with standard basis vector `vecUnit n i` extracts coordinate `i`. -/
@[simp] theorem f2Dot_unit_left {n : Nat} (i : Fin n) (x : Assignment n) :
    f2Dot (vecUnit n i) x = x i := by
  have hsingle : ∀ j : Fin n,
      vecZMod (vecUnit n i) j * vecZMod x j = if j = i then vecZMod x i else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [vecZMod, vecUnit]
    · simp [vecZMod, vecUnit, hj]
  have hdot : vecZMod (vecUnit n i) ⬝ᵥ vecZMod x = vecZMod x i := by
    dsimp only [dotProduct]
    rw [Finset.sum_congr rfl fun j _ => hsingle j, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  dsimp only [f2Dot]
  rw [hdot]
  dsimp only [vecZMod]
  by_cases hx : x i = true
  · simp [hx]
  · have hxf : x i = false := Bool.eq_false_iff.mpr hx
    simp [hxf]

/-- Inner product on the right with `vecUnit n i` extracts coordinate `i`. -/
@[simp] theorem f2Dot_unit_right {n : Nat} (x : Assignment n) (i : Fin n) :
    f2Dot x (vecUnit n i) = x i := by
  rw [f2Dot_comm, f2Dot_unit_left]

/-- Every nonzero vector `u ≠ vecZero n` has a coordinate where `u i = true`, giving
`f2Dot u (vecUnit n i) = true`. -/
theorem exists_unit_dot_true {n : Nat} {u : Assignment n} (hu : u ≠ vecZero n) :
    ∃ i : Fin n, f2Dot u (vecUnit n i) = true := by
  by_contra hnone
  apply hu
  funext i
  have hfi : f2Dot u (vecUnit n i) = false := by
    cases hb : f2Dot u (vecUnit n i)
    · rfl
    · exact False.elim (hnone ⟨i, hb⟩)
  rw [f2Dot_unit_right] at hfi
  exact hfi

/-- Ring-valued `{±1}` sign `walshSignF F b = if b then -1 else 1`. -/
def walshSignF (F : Type) [Ring F] (b : Bool) : F :=
  if b then -1 else 1

/-- Multiplicative homomorphism `(-1)^{a ⊕ b} = (-1)^a · (-1)^b`. -/
theorem walshSignF_xor (F : Type) [Ring F] (a b : Bool) :
    walshSignF F (xor a b) = walshSignF F a * walshSignF F b := by
  cases a <;> cases b <;> simp [walshSignF]

/-- Squaring `walshSignF F b` always equals `1`. -/
@[simp] theorem walshSignF_mul_self (F : Type) [Ring F] (b : Bool) :
    walshSignF F b * walshSignF F b = 1 := by
  cases b <;> simp [walshSignF]

/-- `|walshSignF ℚ b| = 1` over `ℚ`. -/
@[simp] theorem abs_walshSignF_rat (b : Bool) : |walshSignF ℚ b| = 1 := by
  cases b <;> simp [walshSignF]

/-- Walsh–Hadamard character `χ_S(x) = (-1)^{⟨S, x⟩}` over any ring `F`. -/
def walshCharF (F : Type) [Ring F] {n : Nat} (S x : Assignment n) : F :=
  walshSignF F (f2Dot S x)

/-- Symmetry `χ_S(x) = χ_x(S)`. -/
theorem walshCharF_comm (F : Type) [Ring F] {n : Nat} (S x : Assignment n) :
    walshCharF F S x = walshCharF F x S := by
  dsimp only [walshCharF]; rw [f2Dot_comm]

/-- Trivial character `χ_0(x) = 1`. -/
@[simp] theorem walshCharF_zero_left (F : Type) [Ring F] {n : Nat} (x : Assignment n) :
    walshCharF F (vecZero n) x = 1 := by
  simp [walshCharF, walshSignF]

/-- Evaluation at zero `χ_S(0) = 1`. -/
@[simp] theorem walshCharF_zero_right (F : Type) [Ring F] {n : Nat} (S : Assignment n) :
    walshCharF F S (vecZero n) = 1 := by
  simp [walshCharF, walshSignF]

/-- Character multiplication in the frequency argument `χ_S(x) · χ_T(x) = χ_{S ⊕ T}(x)`. -/
theorem walshCharF_mul_left (F : Type) [Ring F] {n : Nat} (S T x : Assignment n) :
    walshCharF F S x * walshCharF F T x = walshCharF F (vecXor S T) x := by
  dsimp only [walshCharF]
  rw [f2Dot_xor_left, walshSignF_xor]

/-- Character multiplication in the input argument `χ_S(x) · χ_S(y) = χ_S(x ⊕ y)`. -/
theorem walshCharF_mul_right (F : Type) [Ring F] {n : Nat} (S x y : Assignment n) :
    walshCharF F S x * walshCharF F S y = walshCharF F S (vecXor x y) := by
  dsimp only [walshCharF]
  rw [f2Dot_xor_right, walshSignF_xor]

/-- Squaring a Walsh character always yields `1`. -/
@[simp] theorem walshCharF_mul_self (F : Type) [Ring F] {n : Nat} (S x : Assignment n) :
    walshCharF F S x * walshCharF F S x = 1 := by
  dsimp only [walshCharF]; exact walshSignF_mul_self F _

/-- Cardinality of `Assignment n` is `2 ^ n`. -/
@[simp] theorem card_assignment (n : Nat) : Fintype.card (Assignment n) = 2 ^ n := by
  simp [Assignment]

/-- **Walsh–Hadamard Character Sum (`sum_walshCharF`):**
Over any field `F` with `(2 : F) ≠ 0`, `∑_x χ_S(x)` equals `2^n` if `S = 0` and `0` otherwise. -/
theorem sum_walshCharF {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : Nat) (S : Assignment n) :
    ∑ x : Assignment n, walshCharF F S x = if S = vecZero n then (2 ^ n : F) else 0 := by
  by_cases hS : S = vecZero n
  · subst hS
    simp only [walshCharF_zero_left, Finset.sum_const, Finset.card_univ, card_assignment,
      nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := exists_unit_dot_true hS
    let s : F := ∑ x : Assignment n, walshCharF F S x
    have hneg : s = -s := by
      calc s = ∑ x : Assignment n, walshCharF F S (vecXor x (vecUnit n i)) :=
            (sum_xor_shift (vecUnit n i) (fun x => walshCharF F S x)).symm
        _ = ∑ x : Assignment n, walshCharF F S x * walshCharF F S (vecUnit n i) := by
            refine Finset.sum_congr rfl fun x _ => (walshCharF_mul_right F S x (vecUnit n i)).symm
        _ = ∑ x : Assignment n, -walshCharF F S x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [walshCharF, walshSignF, hi]
        _ = -∑ x : Assignment n, walshCharF F S x := by simp only [Finset.sum_neg_distrib]
        _ = -s := rfl
    have h2s : (2 : F) * s = 0 := by
      have : s + s = 0 := by
        calc s + s = s + (-s) := by conv_rhs => rw [← hneg]
          _ = 0 := add_neg_cancel s
      rw [← two_mul] at this
      exact this
    exact (mul_eq_zero.mp h2s).resolve_left h2

/-- **Walsh–Hadamard Orthogonality (`sum_walshCharF_mul`):**
Over any field `F` with `(2 : F) ≠ 0`, `∑_x χ_S(x) χ_T(x) = 2^n` if `S = T` and `0` otherwise. -/
theorem sum_walshCharF_mul {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : Nat)
    (S T : Assignment n) :
    ∑ x : Assignment n, walshCharF F S x * walshCharF F T x =
      if S = T then (2 ^ n : F) else 0 := by
  have h1 : ∑ x : Assignment n, walshCharF F S x * walshCharF F T x =
      ∑ x : Assignment n, walshCharF F (vecXor S T) x :=
    Finset.sum_congr rfl fun x _ => walshCharF_mul_left F S T x
  have hdec : (if vecXor S T = vecZero n then (2 ^ n : F) else 0) =
      if S = T then (2 ^ n : F) else 0 := by
    simp [vecXor_eq_zero_iff]
  rw [h1, sum_walshCharF h2 n (vecXor S T), hdec]

/-! ## Section 2: Discrete Fourier Transform, Parseval, Convolution, & Spectral Rank = Sparsity -/

/-- Exact discrete Walsh–Hadamard / Fourier coefficient `f̂(S) = 2^{-n} ∑_x g(x) χ_S(x)` over a
field `F`. -/
def fourierCoeff (F : Type) [Field F] {n : Nat} (g : Assignment n → F) (S : Assignment n) : F :=
  (2 ^ n : F)⁻¹ * ∑ x : Assignment n, g x * walshCharF F S x

/-- Unnormalized Walsh–Hadamard transform `2^n · f̂(S) = ∑_x g(x) χ_S(x)`. -/
def unnormHat (F : Type) [CommRing F] {n : Nat} (g : Assignment n → F) (S : Assignment n) : F :=
  ∑ x : Assignment n, g x * walshCharF F S x

/-- `2^n · fourierCoeff F g S = unnormHat F g S` whenever `(2 : F) ≠ 0`. -/
theorem two_pow_mul_fourierCoeff {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (g : Assignment n → F) (S : Assignment n) :
    (2 ^ n : F) * fourierCoeff F g S = unnormHat F g S := by
  dsimp only [fourierCoeff, unnormHat]
  have hpow : (2 ^ n : F) ≠ 0 := pow_ne_zero n h2
  rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]

/-- Exact linearity of `fourierCoeff` under pointwise addition. -/
theorem fourierCoeff_add {F : Type} [Field F] {n : Nat} (g h : Assignment n → F)
    (S : Assignment n) :
    fourierCoeff F (fun x => g x + h x) S = fourierCoeff F g S + fourierCoeff F h S := by
  dsimp only [fourierCoeff]
  have hsum : ∑ x : Assignment n, (g x + h x) * walshCharF F S x =
      (∑ x : Assignment n, g x * walshCharF F S x) +
      (∑ x : Assignment n, h x * walshCharF F S x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => add_mul _ _ _
  rw [hsum, mul_add]

/-- Exact linearity of `fourierCoeff` under scalar multiplication. -/
theorem fourierCoeff_smul {F : Type} [Field F] {n : Nat} (c : F) (g : Assignment n → F)
    (S : Assignment n) :
    fourierCoeff F (fun x => c * g x) S = c * fourierCoeff F g S := by
  dsimp only [fourierCoeff]
  have hsum : ∑ x : Assignment n, (c * g x) * walshCharF F S x =
      c * ∑ x : Assignment n, g x * walshCharF F S x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
  rw [hsum]
  ring

/-- Negation invariance of `fourierCoeff`. -/
theorem fourierCoeff_neg {F : Type} [Field F] {n : Nat} (g : Assignment n → F)
    (S : Assignment n) :
    fourierCoeff F (fun x => -g x) S = -fourierCoeff F g S := by
  simpa [neg_one_mul] using fourierCoeff_smul (-1 : F) g S

/-- Exact linearity of `fourierCoeff` under pointwise subtraction. -/
theorem fourierCoeff_sub {F : Type} [Field F] {n : Nat} (g h : Assignment n → F)
    (S : Assignment n) :
    fourierCoeff F (fun x => g x - h x) S = fourierCoeff F g S - fourierCoeff F h S := by
  simp_rw [sub_eq_add_neg]
  rw [fourierCoeff_add, fourierCoeff_neg]

/-- Constant function Fourier coefficients: `ĉ(0) = c` and `ĉ(S) = 0` for `S ≠ 0`. -/
theorem fourierCoeff_const {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (c : F) (S : Assignment n) :
    fourierCoeff F (fun _ => c) S = if S = vecZero n then c else 0 := by
  dsimp only [fourierCoeff]
  have hsum : ∑ x : Assignment n, c * walshCharF F S x =
      c * ∑ x : Assignment n, walshCharF F S x := (Finset.mul_sum _ _ _).symm
  rw [hsum, sum_walshCharF h2 n S]
  by_cases hS : S = vecZero n
  · subst hS
    have hpow : (2 ^ n : F) ≠ 0 := pow_ne_zero n h2
    simp only [↓reduceIte]
    rw [← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ hpow, mul_one]
  · simp [hS]

/-- Single character Fourier coefficients: `(χ_T)̂(S) = 1` if `S = T` and `0` otherwise. -/
theorem fourierCoeff_walshChar {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (T S : Assignment n) :
    fourierCoeff F (walshCharF F T) S = if S = T then 1 else 0 := by
  dsimp only [fourierCoeff]
  have hcomm : ∑ x : Assignment n, walshCharF F T x * walshCharF F S x =
      ∑ x : Assignment n, walshCharF F S x * walshCharF F T x :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hcomm, sum_walshCharF_mul h2 n S T]
  by_cases hST : S = T
  · subst hST
    have hpow : (2 ^ n : F) ≠ 0 := pow_ne_zero n h2
    simp [inv_mul_cancel₀ hpow]
  · simp [hST]

/-- **Exact Fourier Inversion (`fourier_inversion`):**
`g x = ∑_S f̂(S) χ_S(x)` over every field `F` with `(2 : F) ≠ 0`. -/
theorem fourier_inversion {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (g : Assignment n → F) (x : Assignment n) :
    g x = ∑ S : Assignment n, fourierCoeff F g S * walshCharF F S x := by
  dsimp only [fourierCoeff]
  have h1 : ∑ S : Assignment n,
      ((2 ^ n : F)⁻¹ * ∑ y : Assignment n, g y * walshCharF F S y) * walshCharF F S x =
      (2 ^ n : F)⁻¹ * ∑ S : Assignment n, ∑ y : Assignment n,
        g y * (walshCharF F S y * walshCharF F S x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, Finset.sum_comm]
  have h2sum : ∑ y : Assignment n, ∑ S : Assignment n,
      g y * (walshCharF F S y * walshCharF F S x) =
      ∑ y : Assignment n, (if y = x then (2 ^ n : F) * g y else 0) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
    have hchar : ∑ S : Assignment n, walshCharF F S y * walshCharF F S x =
        ∑ S : Assignment n, walshCharF F y S * walshCharF F x S :=
      Finset.sum_congr rfl fun S _ => by rw [walshCharF_comm F S y, walshCharF_comm F S x]
    rw [hchar, sum_walshCharF_mul h2 n y x]
    by_cases hyx : y = x
    · simp [hyx, mul_comm]
    · simp [hyx]
  rw [h2sum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hpow : (2 ^ n : F) ≠ 0 := pow_ne_zero n h2
  rw [← mul_assoc, inv_mul_cancel₀ hpow, one_mul]

/-- **Plancherel's Identity (`plancherel_identity`):**
`∑_S ĝ(S) ĥ(S) = 2^{-n} ∑_x g(x) h(x)` over every field `F` with `(2 : F) ≠ 0`. -/
theorem plancherel_identity {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (g h : Assignment n → F) :
    ∑ S : Assignment n, fourierCoeff F g S * fourierCoeff F h S =
      (2 ^ n : F)⁻¹ * ∑ x : Assignment n, g x * h x := by
  have hexp : ∑ x : Assignment n, g x * h x =
      ∑ x : Assignment n,
        (∑ S : Assignment n, fourierCoeff F g S * walshCharF F S x) * h x := by
    refine Finset.sum_congr rfl fun x _ => by rw [← fourier_inversion h2 g x]
  rw [hexp]
  have hswap : (2 ^ n : F)⁻¹ * ∑ x : Assignment n,
      (∑ S : Assignment n, fourierCoeff F g S * walshCharF F S x) * h x =
      ∑ S : Assignment n, fourierCoeff F g S *
        ((2 ^ n : F)⁻¹ * ∑ x : Assignment n, h x * walshCharF F S x) := by
    have hmul : ∑ x : Assignment n,
        (∑ S : Assignment n, fourierCoeff F g S * walshCharF F S x) * h x =
        ∑ S : Assignment n, ∑ x : Assignment n,
          fourierCoeff F g S * (h x * walshCharF F S x) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
    ring
  exact hswap.symm

/-- **Parseval's Identity (`parseval_identity`):**
`∑_S ĝ(S)^2 = 2^{-n} ∑_x g(x)^2` over every field `F` with `(2 : F) ≠ 0`. -/
theorem parseval_identity {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (g : Assignment n → F) :
    ∑ S : Assignment n, fourierCoeff F g S ^ 2 =
      (2 ^ n : F)⁻¹ * ∑ x : Assignment n, g x ^ 2 := by
  simpa [sq] using plancherel_identity h2 g g

/-- Boolean `{0, 1}` embedding `false ↦ 0, true ↦ 1` into any ring `F`. -/
def boolZeroOne (F : Type) [Ring F] {n : Nat} (f : Assignment n → Bool) (x : Assignment n) : F :=
  if f x then 1 else 0

/-- Boolean `{±1}` sign embedding `false ↦ +1, true ↦ -1` into any ring `F`. -/
def boolSign (F : Type) [Ring F] {n : Nat} (f : Assignment n → Bool) (x : Assignment n) : F :=
  walshSignF F (f x)

/-- Exact relation `boolZeroOne F f x = (1 - boolSign F f x) / 2` when `(2 : F) ≠ 0`. -/
theorem boolZeroOne_eq_sub_boolSign {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (f : Assignment n → Bool) (x : Assignment n) :
    boolZeroOne F f x = (2 : F)⁻¹ * (1 - boolSign F f x) := by
  dsimp only [boolZeroOne, boolSign, walshSignF]
  cases hfx : f x <;> simp [hfx]
  field_simp [h2]
  ring

/-- Exact identity `(boolSign F f x)^2 = 1`. -/
@[simp] theorem boolSign_sq (F : Type) [Ring F] {n : Nat}
    (f : Assignment n → Bool) (x : Assignment n) :
    boolSign F f x ^ 2 = 1 := by
  dsimp only [boolSign, walshSignF]
  cases f x <;> simp

/-- Exact identity `(boolZeroOne F f x)^2 = boolZeroOne F f x`. -/
@[simp] theorem boolZeroOne_sq (F : Type) [Ring F] {n : Nat}
    (f : Assignment n → Bool) (x : Assignment n) :
    boolZeroOne F f x ^ 2 = boolZeroOne F f x := by
  dsimp only [boolZeroOne]
  cases f x <;> simp

/-- **Boolean Parseval Identity (`parseval_boolSign`):**
`∑_S (f_±̂(S))^2 = 1` for every Boolean function `f : Assignment n → Bool`. -/
theorem parseval_boolSign {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (f : Assignment n → Bool) :
    ∑ S : Assignment n, fourierCoeff F (boolSign F f) S ^ 2 = 1 := by
  rw [parseval_identity h2]
  simp only [boolSign_sq, Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel₀ (pow_ne_zero n h2)

/-- **Boolean `{0, 1}` Parseval Identity (`parseval_boolZeroOne`):**
`∑_S (f_{01}̂(S))^2 = f_{01}̂(0)` for every Boolean function `f : Assignment n → Bool`. -/
theorem parseval_boolZeroOne {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (f : Assignment n → Bool) :
    ∑ S : Assignment n, fourierCoeff F (boolZeroOne F f) S ^ 2 =
      fourierCoeff F (boolZeroOne F f) (vecZero n) := by
  rw [parseval_identity h2]
  dsimp only [fourierCoeff]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [boolZeroOne_sq, walshCharF_zero_left, mul_one]

/-- Normalized convolution `(g * h)(z) = 2^{-n} ∑_x g(x) h(x ⊕ z)` over `𝔽₂^n`. -/
def conv (F : Type) [Field F] {n : Nat} (g h : Assignment n → F) (z : Assignment n) : F :=
  (2 ^ n : F)⁻¹ * ∑ x : Assignment n, g x * h (vecXor x z)

/-- **Convolution Theorem (`fourierCoeff_conv`):**
`(g * h)̂(S) = ĝ(S) · ĥ(S)` over any field `F`. -/
theorem fourierCoeff_conv {F : Type} [Field F] {n : Nat}
    (g h : Assignment n → F) (S : Assignment n) :
    fourierCoeff F (conv F g h) S = fourierCoeff F g S * fourierCoeff F h S := by
  dsimp only [fourierCoeff, conv]
  have h1 : ∑ z : Assignment n, ((2 ^ n : F)⁻¹ * ∑ x : Assignment n, g x * h (vecXor x z)) *
      walshCharF F S z =
      (2 ^ n : F)⁻¹ * ∑ x : Assignment n, g x * walshCharF F S x *
        ∑ z : Assignment n, h (vecXor x z) * walshCharF F S (vecXor x z) := by
    have hin : ∀ x z : Assignment n,
        (g x * h (vecXor x z)) * walshCharF F S z =
        (g x * walshCharF F S x) * (h (vecXor x z) * walshCharF F S (vecXor x z)) := by
      intro x z
      rw [← walshCharF_mul_right F S x z]
      have hsq : walshCharF F S x * walshCharF F S x = 1 := walshCharF_mul_self F S x
      calc (g x * h (vecXor x z)) * walshCharF F S z
          = g x * h (vecXor x z) * (1 * walshCharF F S z) := by rw [one_mul]
        _ = g x * h (vecXor x z) * ((walshCharF F S x * walshCharF F S x) * walshCharF F S z) := by
              rw [hsq]
        _ = (g x * walshCharF F S x) * (h (vecXor x z) * (walshCharF F S x * walshCharF F S z)) := by
              ring
    have hpull : ∑ z : Assignment n,
        ((2 ^ n : F)⁻¹ * ∑ x : Assignment n, g x * h (vecXor x z)) * walshCharF F S z =
        (2 ^ n : F)⁻¹ * ∑ z : Assignment n, ∑ x : Assignment n,
          (g x * h (vecXor x z)) * walshCharF F S z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [hpull]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => hin x z
  rw [h1]
  have hshift : ∀ x : Assignment n,
      ∑ z : Assignment n, h (vecXor x z) * walshCharF F S (vecXor x z) =
      ∑ u : Assignment n, h u * walshCharF F S u := by
    intro x
    have hc : ∑ z : Assignment n, h (vecXor x z) * walshCharF F S (vecXor x z) =
        ∑ z : Assignment n, h (vecXor z x) * walshCharF F S (vecXor z x) :=
      Finset.sum_congr rfl fun z _ => by rw [vecXor_comm x z]
    rw [hc]
    exact sum_xor_shift x (fun u => h u * walshCharF F S u)
  simp_rw [hshift, ← Finset.sum_mul]
  ring

/-- Fourier support `{ S : f̂(S) ≠ 0 }` of `g : Assignment n → F`. -/
noncomputable def fourierSupport (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (g : Assignment n → F) : Finset (Assignment n) :=
  Finset.univ.filter fun S => fourierCoeff F g S ≠ 0

/-- Exact Fourier sparsity `|{ S : f̂(S) ≠ 0 }|` of `g : Assignment n → F`. -/
noncomputable def fourierSparsity (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (g : Assignment n → F) : Nat :=
  (fourierSupport F g).card

/-- Membership characterization for `fourierSupport`. -/
theorem mem_fourierSupport {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (g : Assignment n → F) (S : Assignment n) :
    S ∈ fourierSupport F g ↔ fourierCoeff F g S ≠ 0 := by
  simp [fourierSupport]

/-- Nonzero `±1` function always has `1 ≤ fourierSparsity F (boolSign F f)`. -/
theorem one_le_fourierSparsity_boolSign {F : Type} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {n : Nat} (f : Assignment n → Bool) :
    1 ≤ fourierSparsity F (boolSign F f) := by
  by_contra h0
  have hzero : fourierSparsity F (boolSign F f) = 0 := by omega
  have hempty : fourierSupport F (boolSign F f) = ∅ := Finset.card_eq_zero.mp hzero
  have hsum : ∑ S : Assignment n, fourierCoeff F (boolSign F f) S ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    have hnotin : S ∉ fourierSupport F (boolSign F f) := by rw [hempty]; simp
    have hc : fourierCoeff F (boolSign F f) S = 0 := by
      simpa [fourierSupport] using hnotin
    simp [hc]
  have hp := parseval_boolSign h2 f
  rw [hsum] at hp
  exact zero_ne_one hp

/-- The `2^n × 2^n` Walsh–Hadamard matrix `H_n(x, S) = (-1)^{⟨x, S⟩}` over a ring `F`. -/
def walshMatrix (n : Nat) (F : Type) [Ring F] : Matrix (Assignment n) (Assignment n) F :=
  Matrix.of fun x S => walshCharF F x S

/-- The XOR-lifted two-party communication function `(xorLift g) x y = g (x ⊕ y)`. -/
def xorLift {n : Nat} {α : Type} (g : Assignment n → α) (x y : Assignment n) : α :=
  g (vecXor x y)

/-- The `2^n × 2^n` XOR-lifted communication matrix `M_{g ∘ ⊕}(x, y) = g(x ⊕ y)`. -/
def xorMatrix {n : Nat} {F : Type} (g : Assignment n → F) :
    Matrix (Assignment n) (Assignment n) F :=
  Matrix.of fun x y => g (vecXor x y)

/-- Orthogonality of `walshMatrix n F`: `H_n * H_n = 2^n • I`. -/
theorem walshMatrix_mul_self {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : Nat) :
    walshMatrix n F * walshMatrix n F = (2 ^ n : F) • (1 : Matrix (Assignment n) (Assignment n) F) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, walshMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hcomm : ∑ S : Assignment n, walshCharF F x S * walshCharF F S y =
      ∑ S : Assignment n, walshCharF F x S * walshCharF F y S :=
    Finset.sum_congr rfl fun S _ => by rw [walshCharF_comm F S y]
  rw [hcomm, sum_walshCharF_mul h2 n x y]
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy]

/-- Invertibility of `walshMatrix n F` whenever `(2 : F) ≠ 0`. -/
theorem walshMatrix_isUnit {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : Nat) :
    IsUnit (walshMatrix n F) := by
  classical
  let H := walshMatrix n F
  let invH : Matrix (Assignment n) (Assignment n) F := (2 ^ n : F)⁻¹ • H
  have hpow : (2 ^ n : F) ≠ 0 := pow_ne_zero n h2
  have hmul : H * invH = 1 := by
    dsimp only [invH]
    rw [Matrix.mul_smul, walshMatrix_mul_self h2 n, smul_smul, inv_mul_cancel₀ hpow, one_smul]
  have hmul' : invH * H = 1 := by
    dsimp only [invH]
    rw [Matrix.smul_mul, walshMatrix_mul_self h2 n, smul_smul, inv_mul_cancel₀ hpow, one_smul]
  exact ⟨⟨H, invH, hmul, hmul'⟩, rfl⟩

/-- **Diagonalization of `M_{g ∘ ⊕}` by `H_n`:**
`xorMatrix g = H_n * diagonal (fourierCoeff F g) * H_n` over any field `F` with `(2 : F) ≠ 0`. -/
theorem xorMatrix_eq_walsh_diagonal {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (g : Assignment n → F) :
    xorMatrix g = walshMatrix n F * Matrix.diagonal (fourierCoeff F g) * walshMatrix n F := by
  classical
  ext x y
  simp only [xorMatrix, Matrix.of_apply, Matrix.mul_apply, walshMatrix, Matrix.diagonal_apply]
  have hrow : ∀ S : Assignment n,
      (∑ k : Assignment n, walshCharF F x k * (if k = S then fourierCoeff F g k else 0)) *
        walshCharF F S y =
      fourierCoeff F g S * walshCharF F S (vecXor x y) := by
    intro S
    rw [Finset.sum_eq_single S
      (fun k _ hk => by simp [hk])
      (fun h => False.elim (h (Finset.mem_univ S)))]
    simp only [↓reduceIte]
    rw [walshCharF_comm F x S, ← walshCharF_mul_right F S x y]
    ring
  simp_rw [hrow]
  exact fourier_inversion h2 g (vecXor x y)

/-- **Exact Spectral Rank = Fourier Sparsity Theorem (`xorMatrix_rank_eq_fourierSparsity`):**
Over every field `F` with `(2 : F) ≠ 0` (including `ℚ` and `ℝ`), the rank of the XOR communication
matrix `M_{g ∘ ⊕}` equals the Fourier sparsity `|supp(ĝ)|`. -/
theorem xorMatrix_rank_eq_fourierSparsity {F : Type} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {n : Nat} (g : Assignment n → F) :
    (xorMatrix g).rank = fourierSparsity F g := by
  classical
  have hunit : IsUnit (walshMatrix n F) := walshMatrix_isUnit h2 n
  have hdet : IsUnit (walshMatrix n F).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [xorMatrix_eq_walsh_diagonal h2 g, Matrix.mul_assoc]
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet]
  rw [Matrix.rank_diagonal]
  dsimp only [fourierSparsity, fourierSupport]
  rw [Fintype.card_subtype]

/-- Exact relationship between Fourier coefficients of `boolZeroOne` and `boolSign`:
for `S ≠ 0`, `f_{01}̂(S) = -(2⁻¹) * f_±̂(S)`. -/
theorem fourierCoeff_boolZeroOne_ne_zero {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (f : Assignment n → Bool) {S : Assignment n} (hS : S ≠ vecZero n) :
    fourierCoeff F (boolZeroOne F f) S = -(2 : F)⁻¹ * fourierCoeff F (boolSign F f) S := by
  have hfn : (boolZeroOne F f) = fun x => (2 : F)⁻¹ * (1 - boolSign F f x) := by
    funext x; exact boolZeroOne_eq_sub_boolSign h2 f x
  rw [hfn, fourierCoeff_smul, fourierCoeff_sub, fourierCoeff_const h2 1 S]
  simp only [hS, ↓reduceIte, zero_sub]
  ring

/-- On `S = 0`, `f_{01}̂(0) = (1 - f_±̂(0)) / 2`. -/
theorem fourierCoeff_boolZeroOne_zero {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (f : Assignment n → Bool) :
    fourierCoeff F (boolZeroOne F f) (vecZero n) =
      (2 : F)⁻¹ * (1 - fourierCoeff F (boolSign F f) (vecZero n)) := by
  have hfn : (boolZeroOne F f) = fun x => (2 : F)⁻¹ * (1 - boolSign F f x) := by
    funext x; exact boolZeroOne_eq_sub_boolSign h2 f x
  rw [hfn, fourierCoeff_smul, fourierCoeff_sub, fourierCoeff_const h2 1 (vecZero n)]
  simp

/-- `{0, 1}` Fourier sparsity and `{±1}` Fourier sparsity differ by at most `1`. -/
theorem fourierSparsity_boolZeroOne_diff_le_one {F : Type} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {n : Nat} (f : Assignment n → Bool) :
    fourierSparsity F (boolZeroOne F f) ≤ fourierSparsity F (boolSign F f) + 1 ∧
    fourierSparsity F (boolSign F f) ≤ fourierSparsity F (boolZeroOne F f) + 1 := by
  classical
  let s01 := fourierSupport F (boolZeroOne F f)
  let spm := fourierSupport F (boolSign F f)
  have hsub1 : s01 ⊆ insert (vecZero n) spm := by
    intro S hS
    by_cases h0 : S = vecZero n
    · subst h0; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [mem_fourierSupport] at hS ⊢
      rw [fourierCoeff_boolZeroOne_ne_zero h2 f h0] at hS
      intro hzero
      apply hS
      rw [hzero, mul_zero]
  have hsub2 : spm ⊆ insert (vecZero n) s01 := by
    intro S hS
    by_cases h0 : S = vecZero n
    · subst h0; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [mem_fourierSupport] at hS ⊢
      rw [fourierCoeff_boolZeroOne_ne_zero h2 f h0]
      have hne : -(2 : F)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2)
      exact mul_ne_zero hne hS
  constructor
  · exact (Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _)
  · exact (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)

/-! ## Section 3: Parity Decision Trees (`PDT`), `D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f)`, & Log-Rank Bound -/

/-- Syntactic deterministic Parity Decision Tree (`PDT`) over `Assignment n` outputting `α`,
branching at each internal node on a linear parity query `f2Dot a x`. -/
inductive ParityDT (n : Nat) (α : Type) where
  | leaf (out : α)
  | branch (a : Assignment n) (k : Bool → ParityDT n α)

/-- Execute a `ParityDT n α` on input `x : Assignment n`. -/
def ParityDT.eval {n : Nat} {α : Type} : ParityDT n α → Assignment n → α
  | .leaf out, _ => out
  | .branch a k, x => (k (f2Dot a x)).eval x

/-- Exact worst-case parity-query depth of `T : ParityDT n α`. -/
def ParityDT.depth {n : Nat} {α : Type} : ParityDT n α → Nat
  | .leaf _ => 0
  | .branch _ k => max (k false).depth (k true).depth + 1

/-- Total number of leaves in `T : ParityDT n α`. -/
def ParityDT.leaves {n : Nat} {α : Type} : ParityDT n α → Nat
  | .leaf _ => 1
  | .branch _ k => (k false).leaves + (k true).leaves

/-- Every `ParityDT n α` has at least one leaf (`1 ≤ T.leaves`). -/
theorem ParityDT.leaves_pos {n : Nat} {α : Type} : ∀ T : ParityDT n α, 1 ≤ T.leaves
  | .leaf _ => Nat.le_refl 1
  | .branch _ k => by
      have h := (k false).leaves_pos
      dsimp only [ParityDT.leaves]; omega

/-- A `ParityDT n α` of depth `d` has at most `2 ^ d` leaves. -/
theorem ParityDT.leaves_le_two_pow_depth {n : Nat} {α : Type} :
    ∀ T : ParityDT n α, T.leaves ≤ 2 ^ T.depth
  | .leaf _ => Nat.le_refl 1
  | .branch _ k => by
      have hF := (k false).leaves_le_two_pow_depth
      have hT := (k true).leaves_le_two_pow_depth
      have h1 : 2 ^ (k false).depth ≤ 2 ^ max (k false).depth (k true).depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ (k true).depth ≤ 2 ^ max (k false).depth (k true).depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      dsimp only [ParityDT.leaves, ParityDT.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Predicate asserting that `T : ParityDT n α` computes `f : Assignment n → α` everywhere. -/
def ParityDT.ComputesFn {n : Nat} {α : Type} (T : ParityDT n α) (f : Assignment n → α) : Prop :=
  ∀ x : Assignment n, T.eval x = f x

/-- `HasPDTDepth f d`: `f` has deterministic parity-decision-tree complexity at most `d`. -/
def HasPDTDepth {n : Nat} {α : Type} (f : Assignment n → α) (d : Nat) : Prop :=
  ∃ T : ParityDT n α, T.depth ≤ d ∧ T.ComputesFn f

/-- Monotonicity of `HasPDTDepth` in the depth bound `d`. -/
theorem HasPDTDepth.mono {n : Nat} {α : Type} {f : Assignment n → α} {d₁ d₂ : Nat}
    (h : HasPDTDepth f d₁) (hle : d₁ ≤ d₂) : HasPDTDepth f d₂ := by
  obtain ⟨T, hd, hc⟩ := h
  exact ⟨T, Nat.le_trans hd hle, hc⟩

/-- Compile a standard coordinate `QueryDT n α` into a `ParityDT n α` using unit vectors
`vecUnit n v`. -/
def queryDTToParityDT {n : Nat} {α : Type} : QueryDT n α → ParityDT n α
  | .leaf out => .leaf out
  | .branch v k => .branch (vecUnit n v) fun b => queryDTToParityDT (k b)

/-- `queryDTToParityDT` preserves evaluation identically. -/
theorem queryDTToParityDT_eval {n : Nat} {α : Type} (t : QueryDT n α) (x : Assignment n) :
    (queryDTToParityDT t).eval x = t.eval x := by
  induction t with
  | leaf _ => rfl
  | branch v k ih =>
      dsimp only [queryDTToParityDT, ParityDT.eval, PNP.QueryTFNP.QueryDT.eval]
      rw [f2Dot_unit_left]
      exact ih (x v)

/-- `queryDTToParityDT` preserves depth identically. -/
theorem queryDTToParityDT_depth {n : Nat} {α : Type} (t : QueryDT n α) :
    (queryDTToParityDT t).depth = dtDepth t := by
  induction t with
  | leaf _ => rfl
  | branch v k ih => simp [queryDTToParityDT, ParityDT.depth, dtDepth, ih false, ih true]

/-- Standard decision trees embed into parity decision trees: `PDT(f) ≤ DT(f)`. -/
theorem hasDTDepth_implies_hasPDTDepth {n d : Nat} {α : Type} {f : Assignment n → α}
    (hdt : HasDTDepth f d) : HasPDTDepth f d := by
  obtain ⟨t, hd, hc⟩ := hdt
  refine ⟨queryDTToParityDT t, ?_, fun x => ?_⟩
  · rw [queryDTToParityDT_depth t]; exact hd
  · rw [queryDTToParityDT_eval t x, hc x]

/-- Every total function `f : Assignment n → α` satisfies `HasPDTDepth f n`. -/
theorem hasPDTDepth_n {n : Nat} {α : Type} (f : Assignment n → α) : HasPDTDepth f n :=
  hasDTDepth_implies_hasPDTDepth (PNP.DeterministicQueryLiftingCore.hasDTDepth_n f)

/-- Compile a `ParityDT n α` into a two-party deterministic communication protocol computing
`xorLift f` with 2 bits per parity query (`⟨a, x ⊕ y⟩ = ⟨a, x⟩ ⊕ ⟨a, y⟩`). -/
def ParityDT.toDetCommProtocol {n : Nat} {α : Type} :
    ParityDT n α → DetCommProtocol (Assignment n) (Assignment n) α
  | .leaf out => .leaf out
  | .branch a k =>
      .alice (fun x => f2Dot a x)
        (.bob (fun y => f2Dot a y)
          (k false).toDetCommProtocol
          (k true).toDetCommProtocol)
        (.bob (fun y => f2Dot a y)
          (k true).toDetCommProtocol
          (k false).toDetCommProtocol)

/-- Exact evaluation semantics of `ParityDT.toDetCommProtocol`:
`(T.toDetCommProtocol).eval x y = T.eval (vecXor x y)`. -/
theorem ParityDT.toDetCommProtocol_eval {n : Nat} {α : Type} :
    ∀ (T : ParityDT n α) (x y : Assignment n),
      T.toDetCommProtocol.eval x y = T.eval (vecXor x y)
  | .leaf _, _, _ => rfl
  | .branch a k, x, y => by
      dsimp only [ParityDT.toDetCommProtocol, DetCommProtocol.eval, ParityDT.eval]
      rw [f2Dot_xor_right]
      by_cases hax : f2Dot a x = true <;> by_cases hay : f2Dot a y = true
      · simp [hax, hay, ParityDT.toDetCommProtocol_eval (k false) x y]
      · have hayf : f2Dot a y = false := Bool.eq_false_iff.mpr hay
        simp [hax, hayf, ParityDT.toDetCommProtocol_eval (k true) x y]
      · have haxf : f2Dot a x = false := Bool.eq_false_iff.mpr hax
        simp [haxf, hay, ParityDT.toDetCommProtocol_eval (k true) x y]
      · have haxf : f2Dot a x = false := Bool.eq_false_iff.mpr hax
        have hayf : f2Dot a y = false := Bool.eq_false_iff.mpr hay
        simp [haxf, hayf, ParityDT.toDetCommProtocol_eval (k false) x y]

/-- Exact communication cost bound for `ParityDT.toDetCommProtocol`: `ccCost ≤ 2 * T.depth`. -/
theorem ParityDT.toDetCommProtocol_ccCost_le {n : Nat} {α : Type} :
    ∀ T : ParityDT n α, T.toDetCommProtocol.ccCost ≤ 2 * T.depth
  | .leaf _ => Nat.le_refl 0
  | .branch _ k => by
      have hF := (k false).toDetCommProtocol_ccCost_le
      have hT := (k true).toDetCommProtocol_ccCost_le
      dsimp only [ParityDT.toDetCommProtocol, DetCommProtocol.ccCost, ParityDT.depth]
      omega

/-- **Exact 2-Round Simulation (`hasCCCost_xorLift_le_two_mul_pdt`):**
Every parity decision tree of depth `d` computing `f` yields a deterministic communication
protocol of cost at most `2 * d` computing `xorLift f` (`D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f)`). -/
theorem hasCCCost_xorLift_le_two_mul_pdt {n d : Nat} {α : Type} {f : Assignment n → α}
    (hpdt : HasPDTDepth f d) : HasCCCost (xorLift f) (2 * d) := by
  obtain ⟨T, hdep, hcomp⟩ := hpdt
  refine ⟨T.toDetCommProtocol, ?_, fun x y => ?_⟩
  · exact Nat.le_trans T.toDetCommProtocol_ccCost_le (Nat.mul_le_mul_left 2 hdep)
  · rw [T.toDetCommProtocol_eval, hcomp (vecXor x y)]
    rfl

private theorem matrix_rank_add_le {α β F : Type} [Fintype β] [Field F]
    (A B : Matrix α β F) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  have hmul : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext v i; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro z ⟨v, rfl⟩
    rw [hmul, LinearMap.add_apply]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩)
      (Submodule.mem_sup_right ⟨v, rfl⟩)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

private theorem matrix_rank_list_sum_le {α β γ F : Type} [Fintype β] [Field F]
    (L : List γ) (M : γ → Matrix α β F) :
    (L.map M).sum.rank ≤ (L.map fun r => (M r).rank).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem rank_smul_vecMulVec_le {α β F : Type} [Fintype β] [Field F]
    (c : F) (w : α → F) (v : β → F) :
    (c • Matrix.vecMulVec w v).rank ≤ 1 := by
  have heq : c • Matrix.vecMulVec w v = Matrix.vecMulVec (fun x => c * w x) v := by
    ext x y; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

private theorem list_sum_eq_single_idx {β F : Type} [AddCommMonoid F]
    (val : β → F) : ∀ (L : List β) (i₀ : Nat) (hi₀ : i₀ < L.length)
    (_hother : ∀ j (hj : j < L.length), j ≠ i₀ → val L[j] = 0),
    (L.map val).sum = val L[i₀]
  | [], _, hi₀, _ => by cases hi₀
  | a :: as, 0, _, hother => by
      simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero]
      have hzero : (as.map val).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
        have hlt : j + 1 < (a :: as).length := by simp [hj]
        simpa using hother (j + 1) hlt (by omega)
      rw [hzero, add_zero]
  | a :: as, k + 1, hk, hother => by
      simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have ha0 : val a = 0 := hother 0 (by simp) (by omega)
      rw [ha0, zero_add]
      apply list_sum_eq_single_idx val as k (by simp at hk; omega)
      intro j hj _hjk
      have hlt : j + 1 < (a :: as).length := by simp [hj]
      simpa using hother (j + 1) hlt (by omega)

private theorem monoRectPartition_sum_eq {n : Nat} {α : Type} {F : Type} [Field F]
    {f : Assignment n → α} (embed : α → F) (P : MonoRectPartition (xorLift f)) :
    xorMatrix (fun z => embed (f z)) =
      (P.parts.map fun r =>
        embed r.val • Matrix.vecMulVec (fun x => if r.A x then (1 : F) else 0)
          (fun y => if r.B y then (1 : F) else 0)).sum := by
  classical
  ext x y
  simp only [xorMatrix, Matrix.of_apply]
  have hsum_apply : ∀ (L : List (MonoRect (Assignment n) (Assignment n) α)),
      (L.map fun r =>
        embed r.val • Matrix.vecMulVec (fun x => if r.A x then (1 : F) else 0)
          (fun y => if r.B y then (1 : F) else 0)).sum x y =
      (L.map fun r => if r.mem x y then embed r.val else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul]
        rw [ih]
        have hr : embed r.val * ((if r.A x = true then (1 : F) else 0) *
            if r.B y = true then (1 : F) else 0) =
            if r.mem x y = true then embed r.val else 0 := by
          dsimp only [MonoRect.mem]
          by_cases hA : r.A x = true <;> by_cases hB : r.B y = true <;> simp [hA, hB]
        rw [hr]
  rw [hsum_apply]
  obtain ⟨r₀, hr₀, hr₀mem⟩ := P.covers x y
  obtain ⟨i₀, hi₀, hi₀eq⟩ := List.mem_iff_getElem.mp hr₀
  have hr₀_val : embed (f (vecXor x y)) = embed r₀.val := by
    congr 1
    exact P.monochromatic r₀ hr₀ x y hr₀mem
  rw [hr₀_val]
  have hlsum := list_sum_eq_single_idx (fun r => if r.mem x y = true then embed r.val else 0)
    P.parts i₀ hi₀ (fun j hj hne => by
      have hdisj := P.disjoint j i₀ hj hi₀ hne x y
      have hi0m : P.parts[i₀].mem x y = true := by rw [hi₀eq]; exact hr₀mem
      have hjm : P.parts[j].mem x y = false := by
        cases hb : P.parts[j].mem x y
        · rfl
        · exact False.elim (hdisj ⟨hb, hi0m⟩)
      simp [hjm])
  rw [hlsum, hi₀eq]
  simp [hr₀mem]

/-- **Matrix Rank ≤ Rectangle Partition Number (`xorMatrix_rank_le_rectPartition`):**
Every monochromatic rectangle partition `P` of `xorLift f` bounds the matrix rank over any field `F`:
`rank(M_{(embed ∘ f) ∘ ⊕}) ≤ P.size`. -/
theorem xorMatrix_rank_le_rectPartition {n : Nat} {α F : Type} [Field F]
    {f : Assignment n → α} (embed : α → F) (P : MonoRectPartition (xorLift f)) :
    (xorMatrix (fun z => embed (f z))).rank ≤ P.size := by
  rw [monoRectPartition_sum_eq embed P]
  refine (matrix_rank_list_sum_le P.parts _).trans ?_
  have hle : ∀ r ∈ P.parts,
      (embed r.val • Matrix.vecMulVec (fun x => if r.A x then (1 : F) else 0)
        (fun y => if r.B y then (1 : F) else 0)).rank ≤ 1 :=
    fun r _ => rank_smul_vecMulVec_le _ _ _
  have hsum : (P.parts.map fun r =>
      (embed r.val • Matrix.vecMulVec (fun x => if r.A x then (1 : F) else 0)
        (fun y => if r.B y then (1 : F) else 0)).rank).sum ≤ P.parts.length := by
    generalize hL : P.parts = L at hle ⊢
    clear hL
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hle a List.mem_cons_self
        have h2 := ih fun r hr => hle r (List.mem_cons_of_mem a hr)
        omega
  exact hsum

/-- **Fourier Sparsity ≤ Communication Partition Bound (`fourierSparsity_le_two_pow_ccCost`):**
Any deterministic communication protocol of cost `c` computing `xorLift f` forces both
`{0, 1}` and `{±1}` Fourier sparsity (and matrix rank) to be at most `2 ^ c`. -/
theorem fourierSparsity_le_two_pow_ccCost {n c : Nat} {f : Assignment n → Bool}
    (hcc : HasCCCost (xorLift f) c) :
    fourierSparsity ℚ (boolSign ℚ f) ≤ 2 ^ c ∧
    fourierSparsity ℚ (boolZeroOne ℚ f) ≤ 2 ^ c := by
  obtain ⟨π, hcost, hcomp⟩ := hcc
  obtain ⟨P, hP⟩ := rectPartition_le_two_pow_ccCost π hcomp
  have hpow : P.size ≤ 2 ^ c := hP.trans (Nat.pow_le_pow_right (by decide) hcost)
  constructor
  · rw [← xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f)]
    exact (xorMatrix_rank_le_rectPartition (F := ℚ) (f := f)
      (fun b : Bool => walshSignF ℚ b) P).trans hpow
  · rw [← xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolZeroOne ℚ f)]
    have hmat : xorMatrix (boolZeroOne ℚ f) =
        xorMatrix (fun z => (fun b : Bool => if b then (1 : ℚ) else 0) (f z)) := rfl
    rw [hmat]
    exact (xorMatrix_rank_le_rectPartition (F := ℚ) (f := f)
      (fun b : Bool => if b then (1 : ℚ) else 0) P).trans hpow

/-- **Log-Rank / Log-Sparsity Lower Bound (`log2_fourierSparsity_le_ccCost`):**
`Nat.log 2 (sparsity_±(f)) ≤ D^{cc}(f ∘ ⊕)` and `Nat.log 2 (sparsity₀₁(f)) ≤ D^{cc}(f ∘ ⊕)`. -/
theorem log2_fourierSparsity_le_ccCost {n c : Nat} {f : Assignment n → Bool}
    (hcc : HasCCCost (xorLift f) c) :
    Nat.log 2 (fourierSparsity ℚ (boolSign ℚ f)) ≤ c ∧
    Nat.log 2 (fourierSparsity ℚ (boolZeroOne ℚ f)) ≤ c := by
  obtain ⟨hpm, h01⟩ := fourierSparsity_le_two_pow_ccCost hcc
  have hlog : ∀ s : Nat, s ≤ 2 ^ c → Nat.log 2 s ≤ c := by
    intro s hs
    by_cases hs0 : s = 0
    · rw [hs0, Nat.log_zero_right]; exact Nat.zero_le c
    · by_contra hgt
      have hlt : c + 1 ≤ Nat.log 2 s := by omega
      have hp := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt).trans
        (Nat.pow_log_le_self 2 hs0)
      have h2 : 2 ^ c < 2 ^ (c + 1) := by
        rw [Nat.pow_succ]; have := Nat.pow_pos (show 0 < 2 by decide) (n := c); omega
      omega
  exact ⟨hlog _ hpm, hlog _ h01⟩

/-- A combinatorial affine-equation cell (`eqs` of parity equations `⟨a, x⟩ = b`) labeled with
an output value `val : α`. -/
structure AffineCell (n : Nat) (α : Type) where
  eqs : List (Assignment n × Bool)
  val : α

/-- Membership predicate testing whether `x : Assignment n` satisfies all linear equations
in `cell.eqs`. -/
def AffineCell.mem {n : Nat} {α : Type} (cell : AffineCell n α) (x : Assignment n) : Bool :=
  cell.eqs.all fun pr => f2Dot pr.1 x == pr.2

/-- A finite **monochromatic affine-subspace partition** of `f : Assignment n → α`: every input
`x` lies in a unique `AffineCell` whose codimension (`eqs.length`) is bounded and on which `f`
is constant. -/
structure AffineSubspacePartition {n : Nat} {α : Type} (f : Assignment n → α) where
  cells : List (AffineCell n α)
  unique : ∀ x : Assignment n, (cells.filter fun c => c.mem x).length = 1
  monochromatic : ∀ c ∈ cells, ∀ x : Assignment n, c.mem x = true → f x = c.val

private def prependEq {n : Nat} {α : Type} (a : Assignment n) (b : Bool)
    (c : AffineCell n α) : AffineCell n α :=
  ⟨(a, b) :: c.eqs, c.val⟩

private def pdtCells {n : Nat} {α : Type} : ParityDT n α → List (AffineCell n α)
  | .leaf out => [⟨[], out⟩]
  | .branch a k =>
      (pdtCells (k false)).map (prependEq a false) ++
      (pdtCells (k true)).map (prependEq a true)

private theorem pdtCells_length {n : Nat} {α : Type} :
    ∀ T : ParityDT n α, (pdtCells T).length = T.leaves
  | .leaf _ => rfl
  | .branch a k => by
      dsimp only [pdtCells, ParityDT.leaves]
      rw [List.length_append, List.length_map, List.length_map,
        pdtCells_length (k false), pdtCells_length (k true)]

private theorem pdtCells_eqs_length_le {n : Nat} {α : Type} :
    ∀ (T : ParityDT n α) (c : AffineCell n α), c ∈ pdtCells T → c.eqs.length ≤ T.depth
  | .leaf _, c, hc => by
      simp only [pdtCells, List.mem_singleton] at hc
      subst hc; exact Nat.le_refl 0
  | .branch a k, c, hc => by
      dsimp only [pdtCells] at hc
      rcases List.mem_append.mp hc with hL | hR
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hL
        have ih := pdtCells_eqs_length_le (k false) c₀ hc₀
        dsimp only [prependEq, ParityDT.depth, List.length_cons]
        omega
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hR
        have ih := pdtCells_eqs_length_le (k true) c₀ hc₀
        dsimp only [prependEq, ParityDT.depth, List.length_cons]
        omega

private theorem list_filter_map_len_pdt {β γ : Type} (p : γ → Bool) (f : β → γ) :
    ∀ l : List β, ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length
  | [] => rfl
  | b :: bs => by
      simp only [List.map_cons, List.filter_cons]
      cases p (f b) <;> simp [list_filter_map_len_pdt p f bs]

private theorem list_filter_congr_len_pdt {β : Type} {p q : β → Bool} (l : List β)
    (h : ∀ b ∈ l, p b = q b) : (l.filter p).length = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.filter_cons, h b List.mem_cons_self]
      cases q b <;> simp [ih fun x hx => h x (List.mem_cons_of_mem b hx)]

private theorem list_filter_false_len_pdt {β : Type} (p : β → Bool) (l : List β)
    (hf : ∀ b ∈ l, p b = false) : (l.filter p).length = 0 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.filter_cons, hf b List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      exact ih fun x hx => hf x (List.mem_cons_of_mem b hx)

private theorem pdtCells_filter_len {n : Nat} {α : Type} :
    ∀ (T : ParityDT n α) (x : Assignment n),
      ((pdtCells T).filter fun c => c.mem x).length = 1
  | .leaf out, x => by
      dsimp only [pdtCells]
      rw [List.filter_cons]
      simp [AffineCell.mem]
  | .branch a k, x => by
      dsimp only [pdtCells]
      rw [List.filter_append, List.length_append, list_filter_map_len_pdt, list_filter_map_len_pdt]
      cases hax : f2Dot a x with
      | false =>
          have hL : ((pdtCells (k false)).filter fun c => (prependEq a false c).mem x).length =
              ((pdtCells (k false)).filter fun c => c.mem x).length :=
            list_filter_congr_len_pdt _ fun c _ => by
              simp [prependEq, AffineCell.mem, hax]
          have hR : ((pdtCells (k true)).filter fun c => (prependEq a true c).mem x).length = 0 :=
            list_filter_false_len_pdt _ _ fun c _ => by
              simp [prependEq, AffineCell.mem, hax]
          rw [hL, hR, pdtCells_filter_len (k false) x, Nat.add_zero]
      | true =>
          have hL : ((pdtCells (k false)).filter fun c => (prependEq a false c).mem x).length = 0 :=
            list_filter_false_len_pdt _ _ fun c _ => by
              simp [prependEq, AffineCell.mem, hax]
          have hR : ((pdtCells (k true)).filter fun c => (prependEq a true c).mem x).length =
              ((pdtCells (k true)).filter fun c => c.mem x).length :=
            list_filter_congr_len_pdt _ fun c _ => by
              simp [prependEq, AffineCell.mem, hax]
          rw [hL, hR, pdtCells_filter_len (k true) x, Nat.zero_add]

private theorem pdtCells_sound {n : Nat} {α : Type} :
    ∀ (T : ParityDT n α) (c : AffineCell n α),
      c ∈ pdtCells T → ∀ x : Assignment n, c.mem x = true → T.eval x = c.val
  | .leaf out, c, hc, _, _ => by
      simp only [pdtCells, List.mem_singleton] at hc
      subst hc; rfl
  | .branch a k, c, hc, x, hx => by
      dsimp only [pdtCells] at hc
      rcases List.mem_append.mp hc with hL | hR
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hL
        simp only [prependEq, AffineCell.mem, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hx
        dsimp only [ParityDT.eval]
        rw [hx.1]
        exact pdtCells_sound (k false) c₀ hc₀ x (by simpa [AffineCell.mem] using hx.2)
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hR
        simp only [prependEq, AffineCell.mem, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hx
        dsimp only [ParityDT.eval]
        rw [hx.1]
        exact pdtCells_sound (k true) c₀ hc₀ x (by simpa [AffineCell.mem] using hx.2)

/-- **Parity Decision Tree to Monochromatic Affine-Subspace Partition (`pdt_to_affineSubspacePartition`):**
Every `T : ParityDT n α` computing `f` induces a disjoint partition of `Assignment n` into
`T.leaves ≤ 2 ^ T.depth` monochromatic affine cells, each with at most `T.depth` linear parity
constraints. -/
def pdt_to_affineSubspacePartition {n : Nat} {α : Type} {f : Assignment n → α}
    (T : ParityDT n α) (hcomp : T.ComputesFn f) : AffineSubspacePartition f where
  cells := pdtCells T
  unique := pdtCells_filter_len T
  monochromatic c hc x hx := by
    rw [← hcomp x]
    exact pdtCells_sound T c hc x hx

/-- Size and codimension bounds for `pdt_to_affineSubspacePartition`. -/
theorem pdt_to_affineSubspacePartition_spec {n : Nat} {α : Type} {f : Assignment n → α}
    (T : ParityDT n α) (hcomp : T.ComputesFn f) :
    (pdt_to_affineSubspacePartition T hcomp).cells.length ≤ 2 ^ T.depth ∧
    ∀ c ∈ (pdt_to_affineSubspacePartition T hcomp).cells, c.eqs.length ≤ T.depth := by
  refine ⟨?_, fun c hc => pdtCells_eqs_length_le T c hc⟩
  dsimp only [pdt_to_affineSubspacePartition]
  rw [pdtCells_length]
  exact T.leaves_le_two_pow_depth

end PNP.XORCommFourierSparsityCore
