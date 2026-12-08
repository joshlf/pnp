/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemCore
import PNP.IdealProofSystemAndValiant
import PNP.HardnessVsRandomnessNW
import PNP.AlgebraicNisanWigdersonHSG
import PNP.AlgebraicNaturalProofsCore
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log

/-!
# Reed–Solomon Design `VNP`-Succinct Kabanets–Impagliazzo Generator (`KRST '22`)

This module formalizes the `VNP`-succinct Kabanets–Impagliazzo (`KI`) hitting-set generator
construction using Reed–Solomon combinatorial designs from:

- M. Kumar, C. Ramya, R. Saptharishi, and A. Tengse, *If VNP Is Hard, Then so Are Equations
  for It*, *STACS 2022*, LIPIcs 219:44, `doi:10.4230/LIPIcs.STACS.2022.44`; and
- P. Chatterjee, M. Kumar, C. Ramya, R. Saptharishi, and A. Tengse, *On the Existence of
  Algebraically Natural Proofs*, *FOCS 2020*, `doi:10.1109/FOCS46700.2020.00085`
  (`arXiv:2004.14147v4`, 2025, Section 5).

## Contents

1. **Binary Monomial Encoding `Mon_{r, n}` (`Observation 5.3`, `Section 1`):**
   - Enforces the divisibility guard `n ∣ r` (`r = n * k`) so that `Mon_{n * k, n}(t, y)` induces
     an exact bijection between `{0, 1}^{n * k}` and exponent tuples `[0, 2^k)^n`,
   - Proves the explicit counterexample (`obs5_3_non_divisible_not_injective`) at `n = 2, r = 5`
     showing non-injectivity when `¬ (n ∣ r)`.
2. **Modulo-`p` Lagrange Indicator & Selector (`Claim 5.4` & `Observation 5.5`, `Section 2`):**
   - Constructs `lagrangeIndicator` (`Q_{i, b, p}` and degree-truncation indicator `I_{≤d}`)
     over any characteristic-zero field `F` via Mathlib's `Lagrange.interpolate`, proving exact
     evaluation, degree bound, uniqueness, and polynomial-size Horner `AlgExpr` compilation.
3. **Reed–Solomon `(p^2, p, a)` Design & Algebraic `RS-Design_{p, a}` (`Observation 5.6`,
   `Section 3`):**
   - Constructs the `⌊log₂ p⌋`-bit encoded Reed–Solomon design over `𝔽_p × 𝔽_p`, proves
     `IsNWDesign` with pairwise intersection `< a` (`≤ a - 1`), proves exact coordinate order
     agreement with `AlgebraicNisanWigdersonHSG.designProj`, and proves the algebraic selector
     identity `RS-Design_{p, a}(t, z)_i = z_{i, g(i) mod p}` (`R_{i, a, p}(t) < p^3`).
4. **The `VNP`-Succinct `KI` Generator `F^{≤d}_{n, n, p}(y, z)` (`Eq. 5.7`, `Section 4`):**
   - Assembles `F^{≤d}_{n, n, p}(y, z) = ∑_{t ∈ {0,1}^r} I_{≤d}(deg(t)) · Mon_{r, n}(t, y) ·
     Perm[p](RS-Design_{p, n}(t, z))`, proves explicit `VNP`-size exponential-sum representability
     via Ryser's formula, and proves that for every `z : Fin (p * p) → F`, its bounded-degree
     coefficient vector `coeffVec n d` equals `AlgebraicNisanWigdersonHSG.algNWPoint` on
     `Perm[p]` over the Reed–Solomon design.

## Attribution and Partitioning

Foundational black-box Kabanets–Impagliazzo hitting-set generators (*Comput. Complex.* 2004,
`doi:10.1007/s00037-004-0182-6`) and combinatorial designs are formalized in
`PNP.AlgebraicNisanWigdersonHSG` and `https://github.com/cslib-community/cslib-frontier`
(`HittingSet/CircuitHardnessToHittingSet.lean`, `NWDesign.lean`). This module contributes the
`KRST '22` algebraic Reed–Solomon succinctness compiler (`Obs 5.3–5.6`, `Claim 5.4`, `Eq. 5.7`).
-/

set_option autoImplicit false

namespace PNP.KRST22RSDesignVNPSuccinctKIGenerator

open scoped BigOperators Polynomial
open PNP.FiniteSearch (Assignment)
open PNP.IdealProofSystem
open PNP.HardnessVsRandomnessNW
open PNP.AlgebraicNisanWigdersonHSG
open PNP.AlgebraicNaturalProofsCore

/-! ## Section 1: Binary Monomial Encoding `Mon_{r, n}` (`Observation 5.3`, `n ∣ r`) -/

/-- Flattened coordinate index `i * k + j` in `Fin (n * k)` for block `i : Fin n` and bit
position `j : Fin k`. Structurally enforces `n ∣ r` (`r = n * k`). -/
def blockIdx {n : Nat} (k : Nat) (i : Fin n) (j : Fin k) : Fin (n * k) :=
  ⟨i.val * k + j.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have hj : j.val < k := j.isLt
    calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k hi⟩

/-- Injectivity of `blockIdx`: distinct `(i, j)` pairs map to distinct indices in `Fin (n * k)`. -/
theorem blockIdx_injective {n k : Nat} {i₁ i₂ : Fin n} {j₁ j₂ : Fin k}
    (h : blockIdx k i₁ j₁ = blockIdx k i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hk : 0 < k := Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 j₁)
  have hval : i₁.val * k + j₁.val = i₂.val * k + j₂.val := congrArg Fin.val h
  have hdiv : (i₁.val * k + j₁.val) / k = (i₂.val * k + j₂.val) / k := congrArg (· / k) hval
  have hmod : (i₁.val * k + j₁.val) % k = (i₂.val * k + j₂.val) % k := congrArg (· % k) hval
  rw [Nat.mul_comm i₁.val k, Nat.mul_comm i₂.val k, Nat.mul_add_div hk, Nat.mul_add_div hk,
    Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_comm i₁.val k, Nat.mul_comm i₂.val k, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

/-- Decode a `k`-bit Boolean vector `b : Fin k → Bool` into the integer
`∑_{j < k} b_j · 2^j < 2^k`. -/
def bitsToNat (k : Nat) (b : Fin k → Bool) : Nat :=
  ∑ j : Fin k, if b j then 2 ^ j.val else 0

/-- Encode a natural number `e` into its `k`-bit little-endian binary vector `Fin k → Bool`. -/
def natToBits (k e : Nat) : Fin k → Bool :=
  fun j => Nat.testBit e j.val

/-- Upper bound: `bitsToNat k b < 2 ^ k` for every `k`-bit vector `b`. -/
theorem bitsToNat_lt : ∀ (k : Nat) (b : Fin k → Bool), bitsToNat k b < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, b => by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      have hih : bitsToNat k (fun j : Fin k => b j.castSucc) < 2 ^ k :=
        bitsToNat_lt k (fun j => b j.castSucc)
      change bitsToNat k (fun j : Fin k => b j.castSucc) +
          (if b (Fin.last k) then 2 ^ k else 0) < 2 ^ (k + 1)
      rw [Nat.pow_succ]
      split_ifs <;> omega

/-- Exact left-inverse identity: `bitsToNat k (natToBits k e) = e % 2 ^ k`. -/
theorem bitsToNat_natToBits_mod :
    ∀ (k e : Nat), bitsToNat k (natToBits k e) = e % 2 ^ k
  | 0, e => by simp [bitsToNat, Nat.mod_one]
  | k + 1, e => by
      unfold bitsToNat natToBits
      rw [Fin.sum_univ_castSucc]
      have hih := bitsToNat_natToBits_mod k e
      change bitsToNat k (natToBits k e) +
          (if Nat.testBit e k then 2 ^ k else 0) = e % 2 ^ (k + 1)
      rw [hih, Nat.mod_pow_succ]
      have htb : Nat.testBit e k = decide ((e / 2 ^ k) % 2 = 1) :=
        Nat.testBit_eq_decide_div_mod_eq
      rw [htb]
      have hmod2 : (e / 2 ^ k) % 2 = 0 ∨ (e / 2 ^ k) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hmod2 with h0 | h1
      · simp [h0]
      · simp [h1, Nat.add_comm]

/-- For every `e < 2 ^ k`, `bitsToNat k (natToBits k e) = e`. -/
theorem bitsToNat_natToBits {k e : Nat} (he : e < 2 ^ k) :
    bitsToNat k (natToBits k e) = e := by
  rw [bitsToNat_natToBits_mod, Nat.mod_eq_of_lt he]

/-- Exact right-inverse identity: `natToBits k (bitsToNat k b) = b`. -/
theorem natToBits_bitsToNat : ∀ (k : Nat) (b : Fin k → Bool),
    natToBits k (bitsToNat k b) = b
  | 0, b => funext fun j => Fin.elim0 j
  | k + 1, b => by
      have hsplit : bitsToNat (k + 1) b =
          bitsToNat k (fun j : Fin k => b j.castSucc) +
            if b (Fin.last k) then 2 ^ k else 0 := by
        unfold bitsToNat
        rw [Fin.sum_univ_castSucc]
        rfl
      have hlow_lt : bitsToNat k (fun j : Fin k => b j.castSucc) < 2 ^ k := bitsToNat_lt k _
      funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [natToBits, Fin.val_last, hsplit, Nat.testBit_eq_decide_div_mod_eq]
        cases hb : b (Fin.last k)
        · simp [Nat.div_eq_of_lt hlow_lt]
        · have hdiv : (bitsToNat k (fun j : Fin k => b j.castSucc) + 2 ^ k) / 2 ^ k = 1 := by
            rw [Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)),
              Nat.div_eq_of_lt hlow_lt]
          simp [hdiv]
      · have ih := congrFun (natToBits_bitsToNat k (fun m : Fin k => b m.castSucc)) j'
        simp only [natToBits, Fin.val_castSucc, hsplit] at ih ⊢
        cases hb : b (Fin.last k)
        · simpa using ih
        · simp only [↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq] at ih ⊢
          have hpow : 2 ^ k = 2 ^ j'.val * 2 ^ (k - j'.val) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt j'.isLt)]
          have h2dvd : 2 ∣ 2 ^ (k - j'.val) := by
            obtain ⟨m, hm⟩ : ∃ m, k - j'.val = m + 1 := ⟨k - j'.val - 1, by omega⟩
            rw [hm, Nat.pow_succ]
            exact Nat.dvd_mul_left 2 _
          obtain ⟨q, hq⟩ := h2dvd
          have hmul_eq : 2 ^ k = 2 * q * 2 ^ j'.val := by
            rw [hpow, hq]
            ring
          have hdiv :
              (bitsToNat k (fun m : Fin k => b m.castSucc) + 2 ^ k) / 2 ^ j'.val =
              bitsToNat k (fun m : Fin k => b m.castSucc) / 2 ^ j'.val + 2 * q := by
            rw [hmul_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
          rw [hdiv, Nat.add_mul_mod_self_left]
          exact ih

/-- Extract the `i`-th `k`-bit block exponent from `t : Fin (n * k) → Bool`. -/
def blockExp (n k : Nat) (t : Fin (n * k) → Bool) (i : Fin n) : Nat :=
  bitsToNat k (fun j => t (blockIdx k i j))

/-- Encode an exponent tuple `e : Fin n → Fin (2 ^ k)` into a bitstring `Fin (n * k) → Bool`. -/
def expToBits (n k : Nat) (e : Fin n → Fin (2 ^ k)) : Fin (n * k) → Bool :=
  fun u =>
    if hk : 0 < k then
      let hu : u.val < k * n := by have h := u.isLt; nlinarith
      let i : Fin n := ⟨u.val / k, Nat.div_lt_of_lt_mul hu⟩
      let j : Fin k := ⟨u.val % k, Nat.mod_lt u.val hk⟩
      natToBits k (e i).val j
    else False.elim (by
      have hk0 : k = 0 := by omega
      have hlt : u.val < n * k := u.isLt
      nlinarith)

/-- **Exact `n ∣ r` Bijection (`bitsEquivExpTuple`):**
When `r = n * k` (enforcing `n ∣ r`), `{0, 1}^r` is in exact bijection with `[0, 2^k)^n`. -/
def bitsEquivExpTuple (n k : Nat) : (Fin (n * k) → Bool) ≃ (Fin n → Fin (2 ^ k)) where
  toFun t i := ⟨blockExp n k t i, bitsToNat_lt k _⟩
  invFun := expToBits n k
  left_inv t := by
    funext u
    have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
      have hlt : u.val < n * k := u.isLt; nlinarith
    simp only [expToBits, hk, ↓reduceDIte]
    have hu : u.val < k * n := by have h := u.isLt; nlinarith
    let i : Fin n := ⟨u.val / k, Nat.div_lt_of_lt_mul hu⟩
    let j : Fin k := ⟨u.val % k, Nat.mod_lt u.val hk⟩
    have hinv := congrFun (natToBits_bitsToNat k (fun m => t (blockIdx k i m))) j
    change natToBits k (bitsToNat k (fun m => t (blockIdx k i m))) j = t u
    rw [hinv]
    congr 1
    apply Fin.ext
    dsimp only [blockIdx, i, j]
    rw [Nat.mul_comm (u.val / k) k]
    exact Nat.div_add_mod u.val k
  right_inv e := by
    funext i
    apply Fin.ext
    change blockExp n k (expToBits n k e) i = (e i).val
    unfold blockExp
    have hfun : (fun j : Fin k => expToBits n k e (blockIdx k i j)) = natToBits k (e i).val := by
      funext j
      have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; exact Fin.elim0 j
      simp only [expToBits, blockIdx, hk, ↓reduceDIte]
      have hdiv : (i.val * k + j.val) / k = i.val := by
        rw [Nat.mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * k + j.val) % k = j.val := by
        rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hlt : i.val * k + j.val < k * n := by
        have h : i.val * k + j.val < n * k := (blockIdx k i j).isLt
        nlinarith
      have hi_eq : (⟨(i.val * k + j.val) / k, Nat.div_lt_of_lt_mul hlt⟩ : Fin n) = i :=
        Fin.ext hdiv
      have hj_eq : (⟨(i.val * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hmod
      rw [hi_eq, hj_eq]
    rw [hfun]
    exact bitsToNat_natToBits (e i).isLt

/-- Ring embedding of a Boolean vector `t : Fin m → Bool` into `{0, 1}^m ⊆ R^m`. -/
def boolVecToRing {R : Type} [Zero R] [One R] {m : Nat} (t : Fin m → Bool) : Fin m → R :=
  fun u => if t u then 1 else 0

/-- The `KRST '22` monomial-encoding polynomial `Mon_{n * k, n}(t, y)`:
`∏_{i < n} ∏_{j < k} (t_{i, j} · y_i^{2^j} + (1 - t_{i, j}))`. -/
def monPolyEval {R : Type} [CommRing R] (n k : Nat)
    (t : Fin (n * k) → R) (y : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j : Fin k, (t (blockIdx k i j) * y i ^ (2 ^ j.val) + (1 - t (blockIdx k i j)))

private theorem prod_bool_pow_two_eq_pow {R : Type} [CommRing R] (x : R) :
    ∀ (k : Nat) (b : Fin k → Bool),
      (∏ j : Fin k, ((if b j then (1 : R) else 0) * x ^ (2 ^ j.val) +
        (1 - if b j then (1 : R) else 0))) = x ^ bitsToNat k b
  | 0, _ => by simp [bitsToNat]
  | k + 1, b => by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [prod_bool_pow_two_eq_pow x k (fun j => b j.castSucc)]
      have hsplit : bitsToNat (k + 1) b =
          bitsToNat k (fun j : Fin k => b j.castSucc) +
            if b (Fin.last k) then 2 ^ k else 0 := by
        unfold bitsToNat
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsplit, pow_add]
      cases b (Fin.last k) <;> simp

/-- **Observation 5.3 (`KRST '22`, Exact Monomial Identity under `n ∣ r`):**
For every bitstring `t : Fin (n * k) → Bool` and ring tuple `y : Fin n → R`,
`Mon_{n * k, n}(t, y) = ∏_{i < n} y_i^{blockExp n k t i}`, and `t ↦ blockExp n k t` is a
bijection onto `[0, 2^k)^n`. -/
theorem monPolyEval_bool_eq_monomial {R : Type} [CommRing R] (n k : Nat)
    (t : Fin (n * k) → Bool) (y : Fin n → R) :
    monPolyEval n k (boolVecToRing t) y = ∏ i : Fin n, y i ^ blockExp n k t i := by
  unfold monPolyEval blockExp boolVecToRing
  refine Finset.prod_congr rfl fun i _ => ?_
  exact prod_bool_pow_two_eq_pow (y i) k (fun j => t (blockIdx k i j))

/-- Unguarded `Mon_{r, n}(t, y)` using `a = r / n` (without requiring `n ∣ r`), defined strictly
to formalize the `n ∤ r` non-injectivity boundary. -/
def monPolyEvalUnguarded {R : Type} [CommRing R] (n r : Nat)
    (t : Fin r → R) (y : Fin n → R) : R :=
  let a := r / n
  ∏ i : Fin n, ∏ j : Fin a,
    let idxVal := i.val * a + j.val
    let tij : R := if h : idxVal < r then t ⟨idxVal, h⟩ else 0
    tij * y i ^ (2 ^ j.val) + (1 - tij)

/-- **Mandatory `n ∤ r` Boundary Witness (`obs5_3_non_divisible_not_injective`):**
For `n = 2, r = 5` (`¬ 2 ∣ 5`, `a = ⌊5/2⌋ = 2`), two distinct bitstrings `t₀, t₁ : Fin 5 → Bool`
differing at coordinate `4` evaluate `monPolyEvalUnguarded 2 5` to the exact same monomial for
every `y`, confirming why `n ∣ r` (`a = n`) is essential in Observation 5.3. -/
theorem obs5_3_non_divisible_not_injective {R : Type} [CommRing R] :
    ∃ t₀ t₁ : Fin 5 → Bool, t₀ ≠ t₁ ∧
      ∀ y : Fin 2 → R,
        monPolyEvalUnguarded 2 5 (boolVecToRing t₀) y =
        monPolyEvalUnguarded 2 5 (boolVecToRing t₁) y := by
  let t₀ : Fin 5 → Bool := fun _ => false
  let t₁ : Fin 5 → Bool := fun u => decide (u.val = 4)
  refine ⟨t₀, t₁, ?_, ?_⟩
  · intro heq
    have h4 := congrFun heq ⟨4, by decide⟩
    simp [t₀, t₁] at h4
  · intro y
    unfold monPolyEvalUnguarded
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    have hlt4 : i.val * (5 / 2) + j.val < 4 := by
      have hi : i.val < 2 := i.isLt
      have hj : j.val < 5 / 2 := j.isLt
      omega
    have hlt5 : i.val * (5 / 2) + j.val < 5 := by omega
    have hne4 : i.val * (5 / 2) + j.val ≠ 4 := by omega
    simp [hlt5, boolVecToRing, t₀, t₁, hne4]

/-! ## Section 2: Modulo-`p` Lagrange Indicator & Selector (`Claim 5.4` & `Observation 5.5`) -/

/-- Unique univariate Lagrange interpolation polynomial over a characteristic-zero field `F`
taking value `1` on `{ a < b | pred a = true }` and `0` on `{ a < b | pred a = false }`. -/
noncomputable def lagrangeIndicator (F : Type) [Field F] [CharZero F]
    (b : Nat) (pred : Nat → Bool) : Polynomial F :=
  Lagrange.interpolate (Finset.range b) (fun a : Nat => (a : F))
    (fun a => if pred a then 1 else 0)

/-- Modulo-`p` indicator polynomial `Q_{i, b, p}(v) ∈ F[v]` (`Claim 5.4`). -/
noncomputable def lagrangeModIndicator (F : Type) [Field F] [CharZero F]
    (i b p : Nat) : Polynomial F :=
  lagrangeIndicator F b (fun a => decide (a % p = i))

/-- Degree-truncation indicator polynomial `I_{≤ d, maxDeg}(v) ∈ F[v]` taking value `1` on
`0 ≤ a ≤ d` and `0` on `d < a ≤ maxDeg`. -/
noncomputable def lagrangeDegLeIndicator (F : Type) [Field F] [CharZero F]
    (d maxDeg : Nat) : Polynomial F :=
  lagrangeIndicator F (maxDeg + 1) (fun a => decide (a ≤ d))

/-- **Claim 5.4 (Part A — Exact Node Evaluation of `lagrangeIndicator`):**
For every `a < b`, `(lagrangeIndicator F b pred).eval (a : F) = if pred a then 1 else 0`. -/
theorem lagrangeIndicator_eval {F : Type} [Field F] [CharZero F]
    (b : Nat) (pred : Nat → Bool) {a : Nat} (ha : a < b) :
    (lagrangeIndicator F b pred).eval (a : F) = if pred a then 1 else 0 := by
  unfold lagrangeIndicator
  have hinj : Set.InjOn (fun k : Nat => (k : F)) (Finset.range b : Set Nat) :=
    fun _ _ _ _ h => Nat.cast_injective h
  exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.mpr ha)

/-- **Claim 5.4 (Part B — Degree Bound of `lagrangeIndicator`):**
For every `b ≥ 1`, `(lagrangeIndicator F b pred).natDegree ≤ b - 1` (hence `≤ b`). -/
theorem lagrangeIndicator_natDegree_le {F : Type} [Field F] [CharZero F]
    (b : Nat) (pred : Nat → Bool) :
    (lagrangeIndicator F b pred).natDegree ≤ b := by
  by_cases h0 : lagrangeIndicator F b pred = 0
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le b
  · have hinj : Set.InjOn (fun k : Nat => (k : F)) (Finset.range b : Set Nat) :=
      fun _ _ _ _ h => Nat.cast_injective h
    have hlt : (lagrangeIndicator F b pred).degree < (b : WithBot Nat) := by
      have h := Lagrange.degree_interpolate_lt (r := fun a => if pred a then (1 : F) else 0) hinj
      simpa only [lagrangeIndicator, Finset.card_range] using h
    rw [Polynomial.degree_eq_natDegree h0] at hlt
    exact le_of_lt (WithBot.coe_lt_coe.mp hlt)

/-- **Claim 5.4 (Part C — Uniqueness of `lagrangeIndicator` Among Degree-`< b` Polynomials):**
Any `q ∈ F[X]` with `q.degree < b` agreeing with `pred` at `0, 1, …, b - 1` equals
`lagrangeIndicator F b pred`. -/
theorem lagrangeIndicator_unique {F : Type} [Field F] [CharZero F]
    (b : Nat) (pred : Nat → Bool) (q : Polynomial F)
    (hq_deg : q.degree < (b : WithBot Nat))
    (hq_eval : ∀ a < b, q.eval (a : F) = if pred a then 1 else 0) :
    q = lagrangeIndicator F b pred := by
  classical
  by_contra hne
  have hdiff_nz : q - lagrangeIndicator F b pred ≠ 0 := sub_ne_zero.mpr hne
  have hinj : Set.InjOn (fun k : Nat => (k : F)) (Finset.range b : Set Nat) :=
    fun _ _ _ _ h => Nat.cast_injective h
  have hL_deg : (lagrangeIndicator F b pred).degree < (b : WithBot Nat) := by
    have h := Lagrange.degree_interpolate_lt (r := fun a => if pred a then (1 : F) else 0) hinj
    simpa only [lagrangeIndicator, Finset.card_range] using h
  have hdiff_deg : (q - lagrangeIndicator F b pred).degree < (b : WithBot Nat) :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt hq_deg hL_deg)
  have hnd : (q - lagrangeIndicator F b pred).natDegree < b := by
    have : ((q - lagrangeIndicator F b pred).natDegree : WithBot Nat) < (b : WithBot Nat) := by
      rwa [← Polynomial.degree_eq_natDegree hdiff_nz]
    exact WithBot.coe_lt_coe.mp this
  let rootsSet : Finset F := (Finset.range b).image (fun a : Nat => (a : F))
  have hcard_roots : rootsSet.card = b := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : rootsSet ⊆ (q - lagrangeIndicator F b pred).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have halt : a < b := Finset.mem_range.mp ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_nz, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hq_eval a halt, lagrangeIndicator_eval b pred halt, sub_self]
  have hle : b ≤ (q - lagrangeIndicator F b pred).natDegree := by
    calc b = rootsSet.card := hcard_roots.symm
      _ ≤ (q - lagrangeIndicator F b pred).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (q - lagrangeIndicator F b pred).roots.card := Multiset.toFinset_card_le _
      _ ≤ (q - lagrangeIndicator F b pred).natDegree := Polynomial.card_roots' _
  omega

/-- Algebraic modulo-`p` selector `Sel_{p, b, p}(u, v) = ∑_{i < p} u_i · Q_{i, b, p}(v)`
(`Observation 5.5`). -/
noncomputable def selPolyEval {F : Type} [Field F] [CharZero F]
    (p b : Nat) (u : Fin p → F) (v : F) : F :=
  ∑ i : Fin p, u i * (lagrangeModIndicator F i.val b p).eval v

/-- **Observation 5.5 (`KRST '22`, Exact Modulo-`p` Selection):**
For `0 < p` and every `a < b`, `selPolyEval p b u (a : F) = u ⟨a % p, Nat.mod_lt a hp⟩`. -/
theorem selPolyEval_nat {F : Type} [Field F] [CharZero F]
    {p b : Nat} (hp : 0 < p) (u : Fin p → F) {a : Nat} (ha : a < b) :
    selPolyEval p b u (a : F) = u ⟨a % p, Nat.mod_lt a hp⟩ := by
  unfold selPolyEval lagrangeModIndicator
  let idx : Fin p := ⟨a % p, Nat.mod_lt a hp⟩
  rw [Finset.sum_eq_single idx]
  · rw [lagrangeIndicator_eval b _ ha]
    simp [idx]
  · intro i _ hi
    rw [lagrangeIndicator_eval b _ ha]
    have hne : a % p ≠ i.val := fun heq => hi (Fin.ext heq.symm)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ idx) hnot

/-- Horner `AlgExpr` compiler for a univariate polynomial `q : Polynomial F` of degree `≤ d`
evaluated at a sub-expression `vExpr : AlgExpr F K`. -/
noncomputable def hornerAlgExpr {F : Type} [CommRing F] {K : Nat}
    (q : Polynomial F) (vExpr : AlgExpr F K) : Nat → AlgExpr F K
  | 0 => .const (q.coeff 0)
  | d + 1 => .add (.const (q.coeff 0)) (.mul vExpr (hornerAlgExpr (q.divX) vExpr d))

private theorem polynomial_eq_coeff_zero_add_X_mul_divX {F : Type} [CommRing F]
    (q : Polynomial F) :
    q = Polynomial.C (q.coeff 0) + Polynomial.X * q.divX := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [Polynomial.coeff_X_mul]

/-- Exact evaluation, gate-count, and degree specification for `hornerAlgExpr`. -/
theorem hornerAlgExpr_spec {F : Type} [CommRing F] {K : Nat} :
    ∀ (d : Nat) (q : Polynomial F) (vExpr : AlgExpr F K),
      q.natDegree ≤ d →
      (∀ {S : Type} [CommRing S] (ι : F →+* S) (x : Fin K → S),
        (hornerAlgExpr q vExpr d).evalHom ι x =
          (q.map ι).eval (vExpr.evalHom ι x)) ∧
      (hornerAlgExpr q vExpr d).numGates ≤ d * (vExpr.numGates + 3) + 1 ∧
      (hornerAlgExpr q vExpr d).deg ≤ d * vExpr.deg
  | 0, q, vExpr, hdeg => by
      have hq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      refine ⟨fun ι x => ?_, by simp [hornerAlgExpr, AlgExpr.numGates],
        by simp [hornerAlgExpr, AlgExpr.deg]⟩
      conv_rhs => rw [hq]
      simp [hornerAlgExpr, AlgExpr.evalHom]
  | d + 1, q, vExpr, hdeg => by
      have hdiv_deg : q.divX.natDegree ≤ d := by
        have h1 : q.divX.natDegree ≤ q.natDegree - 1 := by
          by_cases h0 : q.divX = 0
          · simp [h0]
          · have hlt : q.divX.natDegree + 1 ≤ q.natDegree := by
              have hne : q.divX.coeff q.divX.natDegree ≠ 0 :=
                Polynomial.leadingCoeff_ne_zero.mpr h0
              rw [Polynomial.coeff_divX] at hne
              exact Polynomial.le_natDegree_of_ne_zero hne
            omega
        omega
      have ih := hornerAlgExpr_spec d q.divX vExpr hdiv_deg
      refine ⟨fun ι x => ?_, ?_, ?_⟩
      · simp only [hornerAlgExpr, AlgExpr.evalHom, ih.1 ι x]
        conv_rhs => rw [polynomial_eq_coeff_zero_add_X_mul_divX q]
        simp
      · simp only [hornerAlgExpr, AlgExpr.numGates]
        nlinarith [ih.2.1]
      · simp only [hornerAlgExpr, AlgExpr.deg]
        have h1 : max 0 (vExpr.deg + (hornerAlgExpr q.divX vExpr d).deg) =
            vExpr.deg + (hornerAlgExpr q.divX vExpr d).deg := Nat.zero_max _
        rw [h1]
        nlinarith [ih.2.2]

/-! ## Section 3: Reed–Solomon `(p^2, p, a)` Design & Algebraic `RS-Design_{p, a}` (`Obs. 5.6`) -/

/-- Bit width `ℓ_p = ⌊log₂ p⌋` per coefficient in the `KRST '22` Reed–Solomon encoding. -/
def rsBitWidth (p : Nat) : Nat :=
  Nat.log 2 p

/-- `2 ^ rsBitWidth p ≤ p` whenever `1 ≤ p`. -/
theorem two_pow_rsBitWidth_le {p : Nat} (hp : 1 ≤ p) : 2 ^ rsBitWidth p ≤ p :=
  Nat.pow_log_le_self 2 (by omega)

/-- Univariate polynomial `g_t(v) ∈ (ZMod p)[v]` of degree `< a` whose `j`-th coefficient is the
`j`-th `⌊log₂ p⌋`-bit block of `t : Fin (a * ℓ_p) → Bool`. -/
noncomputable def rsPolyOfBits (p a : Nat) (t : Fin (a * rsBitWidth p) → Bool) :
    Polynomial (ZMod p) :=
  ∑ j : Fin a,
    Polynomial.C ((blockExp a (rsBitWidth p) t j : Nat) : ZMod p) * Polynomial.X ^ j.val

/-- Exact coefficient characterization of `rsPolyOfBits`. -/
theorem rsPolyOfBits_coeff (p a : Nat) (t : Fin (a * rsBitWidth p) → Bool) (k : Nat) :
    (rsPolyOfBits p a t).coeff k =
      if hk : k < a then ((blockExp a (rsBitWidth p) t ⟨k, hk⟩ : Nat) : ZMod p) else 0 := by
  unfold rsPolyOfBits
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < a
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin a)]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hj
      have hne : k ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [Polynomial.coeff_X_pow, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro j _
    have hne : k ≠ j.val := by omega
    simp [Polynomial.coeff_X_pow, hne]

/-- Degree bound: `(rsPolyOfBits p a t).natDegree < a` whenever `1 ≤ a` (and `≤ a - 1`). -/
theorem rsPolyOfBits_natDegree_le (p a : Nat) (t : Fin (a * rsBitWidth p) → Bool) :
    (rsPolyOfBits p a t).natDegree ≤ a - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [rsPolyOfBits_coeff]
  have hnot : ¬ k < a := by omega
  simp [hnot]

/-- Injectivity of `rsPolyOfBits p a` for every `p ≥ 1`: distinct bitstrings encode distinct
univariate polynomials over `ZMod p`. -/
theorem rsPolyOfBits_injective {p a : Nat} (hp : 1 ≤ p) :
    Function.Injective (rsPolyOfBits p a) := by
  have : NeZero p := ⟨by omega⟩
  intro t₁ t₂ heq
  apply (bitsEquivExpTuple a (rsBitWidth p)).injective
  funext j
  apply Fin.ext
  have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff j.val) heq
  rw [rsPolyOfBits_coeff, rsPolyOfBits_coeff] at hc
  simp only [j.isLt, ↓reduceDIte] at hc
  have hlt1 : blockExp a (rsBitWidth p) t₁ j < p :=
    lt_of_lt_of_le (bitsToNat_lt _ _) (two_pow_rsBitWidth_le hp)
  have hlt2 : blockExp a (rsBitWidth p) t₂ j < p :=
    lt_of_lt_of_le (bitsToNat_lt _ _) (two_pow_rsBitWidth_le hp)
  have hval := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  exact hval

/-- Flattened graph point `(i, g_t(i)) ↦ i * p + (g_t(i)).val ∈ Fin (p * p)` of the Reed–Solomon
polynomial `g_t = rsPolyOfBits p a t`. -/
noncomputable def rsGraphPoint (p a : Nat) (hp : 0 < p)
    (t : Fin (a * rsBitWidth p) → Bool) (i : Fin p) : Fin (p * p) :=
  haveI : NeZero p := ⟨hp.ne'⟩
  ⟨i.val * p + ((rsPolyOfBits p a t).eval (i.val : ZMod p)).val, by
    have hi : i.val + 1 ≤ p := i.isLt
    have hv : ((rsPolyOfBits p a t).eval (i.val : ZMod p)).val < p := ZMod.val_lt _
    calc i.val * p + ((rsPolyOfBits p a t).eval (i.val : ZMod p)).val
        < i.val * p + p := Nat.add_lt_add_left hv _
      _ = (i.val + 1) * p := by ring
      _ ≤ p * p := Nat.mul_le_mul_right p hi⟩

/-- `rsGraphPoint` is strictly monotone in `i : Fin p` (so graph points are already sorted in
increasing order of `Fin (p * p)`!). -/
theorem rsGraphPoint_strictMono {p a : Nat} (hp : 0 < p)
    (t : Fin (a * rsBitWidth p) → Bool) :
    StrictMono (rsGraphPoint p a hp t) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro i₁ i₂ hlt
  change i₁.val * p + ((rsPolyOfBits p a t).eval (i₁.val : ZMod p)).val <
    i₂.val * p + ((rsPolyOfBits p a t).eval (i₂.val : ZMod p)).val
  have hv1 : ((rsPolyOfBits p a t).eval (i₁.val : ZMod p)).val < p := ZMod.val_lt _
  have hi : i₁.val + 1 ≤ i₂.val := hlt
  calc i₁.val * p + ((rsPolyOfBits p a t).eval (i₁.val : ZMod p)).val
      < i₁.val * p + p := Nat.add_lt_add_left hv1 _
    _ = (i₁.val + 1) * p := by ring
    _ ≤ i₂.val * p := Nat.mul_le_mul_right p hi
    _ ≤ i₂.val * p + ((rsPolyOfBits p a t).eval (i₂.val : ZMod p)).val := Nat.le_add_right _ _

/-- Reed–Solomon design subset `S_t = { (i, g_t(i)) : i ∈ 𝔽_p } ⊆ Fin (p * p)`. -/
noncomputable def rsDesignSet (p a : Nat) (hp : 0 < p)
    (t : Fin (a * rsBitWidth p) → Bool) : Finset (Fin (p * p)) :=
  Finset.univ.image (rsGraphPoint p a hp t)

/-- Every Reed–Solomon design set `rsDesignSet p a hp t` has exact cardinality `p`. -/
theorem card_rsDesignSet {p a : Nat} (hp : 0 < p) (t : Fin (a * rsBitWidth p) → Bool) :
    (rsDesignSet p a hp t).card = p := by
  unfold rsDesignSet
  rw [Finset.card_image_of_injective _ (rsGraphPoint_strictMono hp t).injective,
    Finset.card_univ, Fintype.card_fin]

/-- **Reed–Solomon Pairwise Intersection Bound (`card_rsDesignSet_inter_le`):**
For any prime `p`, `1 ≤ a`, and distinct bitstrings `t₁ ≠ t₂`, the design sets satisfy
`|S_{t₁} ∩ S_{t₂}| ≤ a - 1` (`< a`). -/
theorem card_rsDesignSet_inter_le {p a : Nat} (hp : Nat.Prime p) (_ha : 1 ≤ a)
    {t₁ t₂ : Fin (a * rsBitWidth p) → Bool} (hne : t₁ ≠ t₂) :
    (rsDesignSet p a hp.pos t₁ ∩ rsDesignSet p a hp.pos t₂).card ≤ a - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let g₁ := rsPolyOfBits p a t₁
  let g₂ := rsPolyOfBits p a t₂
  have hg_ne : g₁ ≠ g₂ := fun heq => hne (rsPolyOfBits_injective hp.one_lt.le heq)
  have hdiff_nz : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hg_ne
  have hdiff_deg : (g₁ - g₂).natDegree ≤ a - 1 :=
    (Polynomial.natDegree_sub_le g₁ g₂).trans
      (max_le (rsPolyOfBits_natDegree_le p a t₁) (rsPolyOfBits_natDegree_le p a t₂))
  let projX : Fin (p * p) → ZMod p := fun u => ((u.val / p : Nat) : ZMod p)
  have hinj_inter : Set.InjOn projX
      ((rsDesignSet p a hp.pos t₁ ∩ rsDesignSet p a hp.pos t₂ : Finset (Fin (p * p))) :
        Set (Fin (p * p))) := by
    intro u₁ hu₁ u₂ hu₂ hpeq
    have hu₁_1 : u₁ ∈ rsDesignSet p a hp.pos t₁ := (Finset.mem_inter.mp hu₁).1
    have hu₂_1 : u₂ ∈ rsDesignSet p a hp.pos t₁ := (Finset.mem_inter.mp hu₂).1
    rcases Finset.mem_image.mp hu₁_1 with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hu₂_1 with ⟨i₂, _, rfl⟩
    have hd1 : (rsGraphPoint p a hp.pos t₁ i₁).val / p = i₁.val := by
      dsimp only [rsGraphPoint]
      rw [Nat.mul_comm i₁.val p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.add_zero]
    have hd2 : (rsGraphPoint p a hp.pos t₁ i₂).val / p = i₂.val := by
      dsimp only [rsGraphPoint]
      rw [Nat.mul_comm i₂.val p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.add_zero]
    dsimp only [projX] at hpeq
    rw [hd1, hd2] at hpeq
    have hval := congrArg ZMod.val hpeq
    rw [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at hval
    have hi : i₁ = i₂ := Fin.ext hval
    subst hi
    rfl
  have hsub_roots :
      (rsDesignSet p a hp.pos t₁ ∩ rsDesignSet p a hp.pos t₂).image projX ⊆
        (g₁ - g₂).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have hu1 := (Finset.mem_inter.mp hu).1
    have hu2 := (Finset.mem_inter.mp hu).2
    rcases Finset.mem_image.mp hu1 with ⟨i₁, _, hu1_eq⟩
    rcases Finset.mem_image.mp hu2 with ⟨i₂, _, hu2_eq⟩
    have hval_eq : (rsGraphPoint p a hp.pos t₁ i₁).val = (rsGraphPoint p a hp.pos t₂ i₂).val := by
      rw [hu1_eq, hu2_eq]
    have hd1 : (rsGraphPoint p a hp.pos t₁ i₁).val / p = i₁.val := by
      dsimp only [rsGraphPoint]
      rw [Nat.mul_comm i₁.val p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.add_zero]
    have hd2 : (rsGraphPoint p a hp.pos t₂ i₂).val / p = i₂.val := by
      dsimp only [rsGraphPoint]
      rw [Nat.mul_comm i₂.val p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.add_zero]
    have hm1 : (rsGraphPoint p a hp.pos t₁ i₁).val % p = (g₁.eval (i₁.val : ZMod p)).val := by
      dsimp only [rsGraphPoint, g₁]
      rw [Nat.mul_comm i₁.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hm2 : (rsGraphPoint p a hp.pos t₂ i₂).val % p = (g₂.eval (i₂.val : ZMod p)).val := by
      dsimp only [rsGraphPoint, g₂]
      rw [Nat.mul_comm i₂.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hi_eq : i₁ = i₂ := Fin.ext (by rw [← hd1, hval_eq, hd2])
    subst hi_eq
    have hev_val : (g₁.eval (i₁.val : ZMod p)).val = (g₂.eval (i₁.val : ZMod p)).val := by
      rw [← hm1, hval_eq, hm2]
    have hev_eq : g₁.eval (i₁.val : ZMod p) = g₂.eval (i₁.val : ZMod p) :=
      ZMod.val_injective p hev_val
    have hpx : projX u = (i₁.val : ZMod p) := by
      rw [← hu1_eq]; dsimp only [projX]; rw [hd1]
    rw [hpx, Multiset.mem_toFinset, Polynomial.mem_roots hdiff_nz, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hev_eq, sub_self]
  calc (rsDesignSet p a hp.pos t₁ ∩ rsDesignSet p a hp.pos t₂).card
      = ((rsDesignSet p a hp.pos t₁ ∩ rsDesignSet p a hp.pos t₂).image projX).card :=
          (Finset.card_image_of_injOn hinj_inter).symm
    _ ≤ (g₁ - g₂).roots.toFinset.card := Finset.card_le_card hsub_roots
    _ ≤ (g₁ - g₂).roots.card := Multiset.toFinset_card_le _
    _ ≤ (g₁ - g₂).natDegree := Polynomial.card_roots' _
    _ ≤ a - 1 := hdiff_deg

/-- **Reed–Solomon `(p^2, p, a)`-Design Theorem (`rsIndexedDesign_isNWDesign`):**
Any injective indexing `idx : Fin M → (Fin (a * ℓ_p) → Bool)` induces an
`IsNWDesign M (p * p) p (a - 1)` family of Reed–Solomon subsets of `Fin (p * p)`. -/
theorem rsIndexedDesign_isNWDesign {M p a : Nat} (hp : Nat.Prime p) (ha : 1 ≤ a)
    {idx : Fin M → (Fin (a * rsBitWidth p) → Bool)} (hidx : Function.Injective idx) :
    IsNWDesign M (p * p) p (a - 1) (fun u => rsDesignSet p a hp.pos (idx u)) :=
  ⟨fun u => card_rsDesignSet hp.pos (idx u),
   fun _ _ hne => card_rsDesignSet_inter_le hp ha (fun heq => hne (hidx heq))⟩

private theorem list_eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: l₁, b :: l₂, hp, h1, h2 => by
      have ha_mem : a ∈ b :: l₂ := hp.subset List.mem_cons_self
      have hb_mem : b ∈ a :: l₁ := hp.symm.subset List.mem_cons_self
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha2
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb1
          · rfl
          · exact False.elim (lt_asymm ((List.pairwise_cons.mp h2).1 a ha2)
              ((List.pairwise_cons.mp h1).1 b hb1))
      subst hab
      congr 1
      exact list_eq_of_perm_of_pairwise_lt ((List.perm_cons a).mp hp)
        (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

private theorem list_filter_finRange_eq_map_strictMono {n m : Nat} (f : Fin n → Fin m)
    (hf : StrictMono f) :
    (List.finRange m).filter (fun x => decide (x ∈ Finset.univ.image f)) =
      (List.finRange n).map f := by
  have hnd1 : ((List.finRange m).filter (fun x => decide (x ∈ Finset.univ.image f))).Nodup :=
    (List.nodup_finRange m).filter _
  have hnd2 : ((List.finRange n).map f).Nodup := (List.nodup_finRange n).map hf.injective
  have hpw1 : ((List.finRange m).filter (fun x => decide (x ∈ Finset.univ.image f))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange m).filter _
  have hpw2 : ((List.finRange n).map f).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp fun h => hf h
  refine list_eq_of_perm_of_pairwise_lt ?_ hpw1 hpw2
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_image,
    Finset.mem_univ, List.mem_map]

/-- **Exact Coordinate-Order Agreement (`designProj_rsIndexedDesign_eq`):**
Because `rsGraphPoint` is strictly monotone in `i : Fin p`, `AlgebraicNisanWigdersonHSG.designProj`
matches `rsGraphPoint` index-for-index with zero permutation! -/
theorem designProj_rsIndexedDesign_eq {M p a : Nat} (hp : Nat.Prime p) (ha : 1 ≤ a)
    {idx : Fin M → (Fin (a * rsBitWidth p) → Bool)} (hidx : Function.Injective idx)
    (u : Fin M) (i : Fin p) :
    designProj (rsIndexedDesign_isNWDesign hp ha hidx) u i =
      rsGraphPoint p a hp.pos (idx u) i := by
  unfold designProj finsetElems rsDesignSet
  have hfilt := list_filter_finRange_eq_map_strictMono (rsGraphPoint p a hp.pos (idx u))
    (rsGraphPoint_strictMono hp.pos (idx u))
  simp only [hfilt, List.getElem_map, List.getElem_finRange]
  congr 1

/-- Natural-number polynomial evaluation `R_{i, a, p}(t)` before reducing modulo `p`:
`∑_{j < a} blockExp(t)_j * (i^j mod p)`. -/
def rsEvalNat (p a : Nat) (i : Fin p) (t : Fin (a * rsBitWidth p) → Bool) : Nat :=
  ∑ j : Fin a, blockExp a (rsBitWidth p) t j * (i.val ^ j.val % p)

/-- Algebraic ring polynomial `R_{i, a, p}(t)` over any commutative ring `F` (`KRST '22` §3.3). -/
def rsEvalRing {F : Type} [CommRing F] (p a : Nat) (i : Fin p)
    (t : Fin (a * rsBitWidth p) → F) : F :=
  ∑ j : Fin a,
    (∑ k : Fin (rsBitWidth p), t (blockIdx (rsBitWidth p) j k) * ((2 ^ k.val : Nat) : F)) *
      ((i.val ^ j.val % p : Nat) : F)

/-- Exact agreement between `rsEvalRing` on `{0, 1}` inputs and `rsEvalNat`. -/
theorem rsEvalRing_bool_eq_nat {F : Type} [CommRing F] (p a : Nat) (i : Fin p)
    (t : Fin (a * rsBitWidth p) → Bool) :
    rsEvalRing p a i (boolVecToRing t) = (rsEvalNat p a i t : F) := by
  unfold rsEvalRing rsEvalNat blockExp bitsToNat boolVecToRing
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases t (blockIdx (rsBitWidth p) j k) <;> simp

/-- Range bound (`KRST '22` §3.3): for `2 ≤ p` and `a ≤ p`, `rsEvalNat p a i t < p ^ 3`. -/
theorem rsEvalNat_lt_cube {p a : Nat} (hp : 2 ≤ p) (hap : a ≤ p)
    (i : Fin p) (t : Fin (a * rsBitWidth p) → Bool) :
    rsEvalNat p a i t < p ^ 3 := by
  unfold rsEvalNat
  have hterm : ∀ j : Fin a, blockExp a (rsBitWidth p) t j * (i.val ^ j.val % p) ≤
      (p - 1) * (p - 1) := by
    intro j
    have h1 : blockExp a (rsBitWidth p) t j ≤ p - 1 := by
      have hlt : blockExp a (rsBitWidth p) t j < p :=
        lt_of_lt_of_le (bitsToNat_lt _ _) (two_pow_rsBitWidth_le (by omega))
      omega
    have h2 : i.val ^ j.val % p ≤ p - 1 := by
      have hlt : i.val ^ j.val % p < p := Nat.mod_lt _ (by omega)
      omega
    exact Nat.mul_le_mul h1 h2
  have hsum : ∑ j : Fin a, blockExp a (rsBitWidth p) t j * (i.val ^ j.val % p) ≤
      a * ((p - 1) * (p - 1)) := by
    calc _ ≤ ∑ _j : Fin a, (p - 1) * (p - 1) := Finset.sum_le_sum fun j _ => hterm j
      _ = a * ((p - 1) * (p - 1)) := by simp
  have hbound : a * ((p - 1) * (p - 1)) < p ^ 3 := by
    have h1 : a * ((p - 1) * (p - 1)) ≤ p * ((p - 1) * (p - 1)) := Nat.mul_le_mul_right _ hap
    have h2 : (p - 1) * (p - 1) < p * p := Nat.mul_lt_mul'' (by omega) (by omega)
    have h3 : p * ((p - 1) * (p - 1)) < p * (p * p) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
    have h4 : p * (p * p) = p ^ 3 := by ring
    omega
  exact lt_of_le_of_lt hsum hbound

/-- Modular congruence: `rsEvalNat p a i t % p = ((rsPolyOfBits p a t).eval (i : ZMod p)).val`. -/
theorem rsEvalNat_mod_eq_eval {p a : Nat} (hp : 0 < p) (i : Fin p)
    (t : Fin (a * rsBitWidth p) → Bool) :
    rsEvalNat p a i t % p =
      (haveI : NeZero p := ⟨hp.ne'⟩; ((rsPolyOfBits p a t).eval (i.val : ZMod p)).val) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hcast : ((rsEvalNat p a i t : Nat) : ZMod p) =
      (rsPolyOfBits p a t).eval (i.val : ZMod p) := by
    unfold rsEvalNat rsPolyOfBits
    rw [Polynomial.eval_finsetSum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ZMod.natCast_mod]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast] at hval
  exact hval

/-- Algebraic Reed–Solomon design selector `RS-Design_{p, a}(t, z)_i` (`Observation 5.6`). -/
noncomputable def rsDesignSel {F : Type} [Field F] [CharZero F] (p a : Nat) (_hp : 0 < p)
    (i : Fin p) (t : Fin (a * rsBitWidth p) → F) (z : Fin (p * p) → F) : F :=
  selPolyEval p (p ^ 3)
    (fun c : Fin p => z ⟨i.val * p + c.val, by
      have hi : i.val + 1 ≤ p := i.isLt
      calc i.val * p + c.val < i.val * p + p := Nat.add_lt_add_left c.isLt _
        _ = (i.val + 1) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right p hi⟩)
    (rsEvalRing p a i t)

/-- **Observation 5.6 (`KRST '22`, Algebraic `RS-Design_{p, a}` Identity):**
For any prime `p`, `a ≤ p`, bitstring `t : Fin (a * ℓ_p) → Bool`, `z : Fin (p * p) → F`, and
coordinate `i : Fin p`, `RS-Design_{p, a}(t, z)_i = z_{(i, g_t(i))}`. -/
theorem rsDesignSel_bool_eq {F : Type} [Field F] [CharZero F] {p a : Nat}
    (hp : Nat.Prime p) (hap : a ≤ p) (i : Fin p)
    (t : Fin (a * rsBitWidth p) → Bool) (z : Fin (p * p) → F) :
    rsDesignSel p a hp.pos i (boolVecToRing t) z = z (rsGraphPoint p a hp.pos t i) := by
  unfold rsDesignSel
  rw [rsEvalRing_bool_eq_nat, selPolyEval_nat hp.pos _ (rsEvalNat_lt_cube hp.two_le hap i t)]
  congr 1
  apply Fin.ext
  dsimp only [rsGraphPoint]
  rw [rsEvalNat_mod_eq_eval hp.pos i t]

/-! ## Section 4: `VNP`-Succinct KI Generator `F^{≤d}_{n, n, p}(y, z)` (`Eq. 5.7`) -/

/-- Padded `m × m` Permanent `Perm[p] ∈ MvPolynomial (Fin p) F` acting on the first `m * m`
coordinates of `Fin p` (`m * m ≤ p`). -/
noncomputable def permPadded (F : Type) [CommRing F] (p m : Nat) (hm : m * m ≤ p) :
    MvPolynomial (Fin p) F :=
  ((allPermFns m).map fun σ =>
    ((List.finRange m).map fun i =>
      MvPolynomial.X ⟨(matEntryIdx m i (σ i)).val,
        lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩).prod).sum

/-- Exact evaluation agreement between `permPadded F p m hm` and `permanentFamily F` at `m`. -/
theorem eval_permPadded_eq_permanentFamily {F : Type} [CommRing F] {p m : Nat}
    (hm : m * m ≤ p) (x : Fin p → F) :
    MvPolynomial.eval x (permPadded F p m hm) =
      (permanentFamily F).evalHom (RingHom.id F) m (fun u => x ⟨u.val, lt_of_lt_of_le u.isLt hm⟩) := by
  unfold permPadded permanentFamily
  have hsum : ∀ (xs : List (Fin m → Fin m)),
      MvPolynomial.eval x (xs.map fun σ =>
        ((List.finRange m).map fun i =>
          MvPolynomial.X (R := F) ⟨(matEntryIdx m i (σ i)).val,
            lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩).prod).sum =
      (xs.map fun σ =>
        ((List.finRange m).map fun i =>
          x ⟨(matEntryIdx m i (σ i)).val,
            lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩).prod).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons σ xs ih =>
        rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]
        congr 1
        have hprod : ∀ (is : List (Fin m)),
            MvPolynomial.eval x (is.map fun i =>
              MvPolynomial.X (R := F) ⟨(matEntryIdx m i (σ i)).val,
                lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩).prod =
            (is.map fun i =>
              x ⟨(matEntryIdx m i (σ i)).val,
                lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩).prod := by
          intro is
          induction is with
          | nil => simp
          | cons i is ih2 => simp [ih2]
        exact hprod (List.finRange m)
  exact hsum (allPermFns m)

/-- Degree upper bound: `(permPadded F p m hm).totalDegree ≤ m`. -/
theorem totalDegree_permPadded_le (F : Type) [CommRing F] {p m : Nat} (hm : m * m ≤ p) :
    (permPadded F p m hm).totalDegree ≤ m := by
  unfold permPadded
  have hlist_sum : ∀ (ps : List (MvPolynomial (Fin p) F)),
      (∀ q ∈ ps, q.totalDegree ≤ m) → ps.sum.totalDegree ≤ m := by
    intro ps
    induction ps with
    | nil => intro _; simp
    | cons q ps ih =>
        intro h
        rw [List.sum_cons]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (h q List.mem_cons_self) (ih fun r hr => h r (List.mem_cons_of_mem q hr)))
  refine hlist_sum _ fun q hq => ?_
  rcases List.mem_map.mp hq with ⟨σ, _, rfl⟩
  have hlist_prod : ∀ (is : List (Fin m)),
      ((is.map fun i =>
        MvPolynomial.X (R := F) (⟨(matEntryIdx m i (σ i)).val,
          lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩ : Fin p)).prod).totalDegree ≤ is.length := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons]
        have hX : (MvPolynomial.X (R := F) (⟨(matEntryIdx m i (σ i)).val,
            lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩ : Fin p)).totalDegree ≤ 1 := by
          simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le
            (Finsupp.single (⟨(matEntryIdx m i (σ i)).val,
              lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩ : Fin p) 1) (1 : F)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  simpa [List.length_finRange] using hlist_prod (List.finRange m)

/-- Project an `AlgGate F p` down to `AlgGate F (m * m)` by setting padding variables `≥ m * m`
to constant `0`. -/
def projectPermGate {F : Type} [Zero F] {p m : Nat} (g : AlgGate F p) : AlgGate F (m * m) :=
  match g with
  | .const c => .const c
  | .var i => if h : i.val < m * m then .var ⟨i.val, h⟩ else .const 0
  | .add u v => .add u v
  | .mul u v => .mul u v

/-- Any `AlgCircuit F p` computing `permPadded F p m hm` projects to an `AlgCircuit F (m * m)`
of identical size and `≤` formal degree computing `permanentFamily F` at `m`. -/
theorem permPadded_circuit_to_permanentFamily {F : Type} [CommRing F] {p m : Nat}
    (hm : m * m ≤ p) (C : AlgCircuit F p) (hC : C.toMvPoly = permPadded F p m hm) :
    ∃ C_perm : AlgCircuit F (m * m),
      C_perm.size = C.size ∧
      C_perm.formalDegree ≤ C.formalDegree ∧
      C_perm.ComputesAt (permanentFamily F) m := by
  let C' : AlgCircuit F (m * m) := ⟨C.gates.map projectPermGate, C.out⟩
  let padInput {S : Type} [CommRing S] (x : Fin (m * m) → S) : Fin p → S :=
    fun i => if h : i.val < m * m then x ⟨i.val, h⟩ else 0
  have hev_gates : ∀ {S : Type} [CommRing S] (ι : F →+* S) (x : Fin (m * m) → S)
      (gs : List (AlgGate F p)) (acc : List S),
      evalAlgGates ι x acc (gs.map projectPermGate) = evalAlgGates ι (padInput x) acc gs := by
    intro S _ ι x gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        have hg : evalAlgGate ι x acc (projectPermGate g) = evalAlgGate ι (padInput x) acc g := by
          cases g with
          | const c => rfl
          | var i =>
              by_cases h : i.val < m * m <;>
                simp [projectPermGate, padInput, h, evalAlgGate]
          | add u v => rfl
          | mul u v => rfl
        rw [List.map_cons, evalAlgGates, evalAlgGates, hg, ih]
  have hdeg_gates : ∀ (gs : List (AlgGate F p)) (acc₁ acc₂ : List Nat),
      acc₁.length = acc₂.length →
      (∀ u < acc₁.length, acc₁.getD u 0 ≤ acc₂.getD u 0) →
      (evalGateDegs acc₁ (gs.map (projectPermGate (m := m)))).length = (evalGateDegs acc₂ gs).length ∧
      ∀ u < (evalGateDegs acc₁ (gs.map (projectPermGate (m := m)))).length,
        (evalGateDegs acc₁ (gs.map (projectPermGate (m := m)))).getD u 0 ≤
          (evalGateDegs acc₂ gs).getD u 0 := by
    intro gs
    induction gs with
    | nil => intro acc₁ acc₂ hlen hle; exact ⟨hlen, hle⟩
    | cons g gs ih =>
        intro acc₁ acc₂ hlen hle
        rw [List.map_cons, evalGateDegs, evalGateDegs]
        have hg_le : evalGateDeg acc₁ (projectPermGate (m := m) g) ≤ evalGateDeg acc₂ g := by
          have hget : ∀ w, acc₁.getD w 0 ≤ acc₂.getD w 0 := by
            intro w
            by_cases hw : w < acc₁.length
            · exact hle w hw
            · have hw2 : ¬ w < acc₂.length := by omega
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hw),
                List.getElem?_eq_none (Nat.le_of_not_lt hw2)]
          cases g with
          | const _ => exact le_refl 0
          | var i => dsimp only [projectPermGate]; split_ifs <;> simp [evalGateDeg]
          | add u v => exact max_le_max (hget u) (hget v)
          | mul u v => exact Nat.add_le_add (hget u) (hget v)
        refine ih _ _ (by simp [hlen]) fun u hu => ?_
        rw [List.length_append, List.length_singleton] at hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hlt, List.getElem?_append_left (by omega)]
          simpa [List.getD_eq_getElem?_getD] using hle u hlt
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (le_refl _), hlen,
            List.getElem?_append_right (le_refl _)]
          simpa using hg_le
  refine ⟨C', by simp [C', AlgCircuit.size], ?_, ?_⟩
  · unfold AlgCircuit.formalDegree
    have hd := hdeg_gates C.gates [] [] rfl (fun _ h => nomatch h)
    by_cases hout : C.out < (evalGateDegs [] (C.gates.map (projectPermGate (m := m)))).length
    · exact hd.2 C.out hout
    · have hout2 : ¬ C.out < (evalGateDegs [] C.gates).length := by omega
      simp [C', List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hout),
        List.getElem?_eq_none (Nat.le_of_not_lt hout2)]
  · intro S _ ι x
    have hev : C'.evalHom ι x = C.evalHom ι (padInput x) := by
      unfold AlgCircuit.evalHom
      exact congrArg (fun l => l.getD C.out 0) (hev_gates ι x C.gates [])
    change C'.evalHom ι x = (permanentFamily F).evalHom ι m x
    rw [hev, ← C.eval₂Hom_toMvPoly ι (padInput x), hC]
    have hperm : MvPolynomial.eval₂Hom ι (padInput x) (permPadded F p m hm) =
        (permanentFamily F).evalHom ι m x := by
      unfold permPadded permanentFamily
      have hsum : ∀ (xs : List (Fin m → Fin m)),
          MvPolynomial.eval₂Hom ι (padInput x) (xs.map fun σ =>
            ((List.finRange m).map fun i =>
              MvPolynomial.X (R := F) ⟨(matEntryIdx m i (σ i)).val,
                lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩).prod).sum =
          (xs.map fun σ =>
            ((List.finRange m).map fun i => x (matEntryIdx m i (σ i))).prod).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons σ xs ih =>
            rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]
            congr 1
            have hprod : ∀ (is : List (Fin m)),
                MvPolynomial.eval₂Hom ι (padInput x) (is.map fun i =>
                  MvPolynomial.X (R := F) ⟨(matEntryIdx m i (σ i)).val,
                    lt_of_lt_of_le (matEntryIdx m i (σ i)).isLt hm⟩).prod =
                (is.map fun i => x (matEntryIdx m i (σ i))).prod := by
              intro is
              induction is with
              | nil => simp
              | cons i is ih2 =>
                  rw [List.map_cons, List.prod_cons, map_mul, ih2, List.map_cons, List.prod_cons]
                  congr 1
                  simp [padInput, (matEntryIdx m i (σ i)).isLt]
            exact hprod (List.finRange m)
      exact hsum (allPermFns m)
    exact hperm

/-- **Truncated `VNP`-Succinct KI Generator Polynomial `F^{≤d}_{n, n, p}(y, z)` (`Eq. 5.7`):**
For a fixed seed assignment `z : Fin (p * p) → F`, defines the `n`-variate polynomial
`∑_{t ∈ {0,1}^{n · ℓ_p}} I_{≤ d}(deg(t)) · Mon_{n · ℓ_p, n}(t, y) · Perm[p](RS-Design_{p, n}(t, z))`. -/
noncomputable def vnpSuccinctKITruncPoly (F : Type) [Field F] [CharZero F]
    (n d p m : Nat) (hp : 0 < p) (hm : m * m ≤ p) (z : Fin (p * p) → F) :
    MvPolynomial (Fin n) F :=
  let k := rsBitWidth p
  ∑ t : Fin (n * k) → Bool,
    let degVal : F :=
      ∑ i : Fin n, ∑ j : Fin k, (if t (blockIdx k i j) then ((2 ^ j.val : Nat) : F) else 0)
    let ind : F := (lagrangeDegLeIndicator F d (n * p)).eval degVal
    let permVal : F :=
      MvPolynomial.eval (fun i : Fin p => rsDesignSel p n hp i (boolVecToRing t) z)
        (permPadded F p m hm)
    MvPolynomial.C (ind * permVal) *
      monPolyEval n k (boolVecToRing t) (fun i => MvPolynomial.X i)

private theorem sum_eq_expSum : ∀ {q : Nat} (e : Fin q → Nat), ∑ k : Fin q, e k = expSum e
  | 0, _ => by simp [expSum]
  | q + 1, e => by
      rw [Fin.sum_univ_succ, expSum]
      exact congrArg (e 0 + ·) (sum_eq_expSum (Fin.tail e))

/-- Every coordinate exponent of a bounded-degree monomial is at most `d`. -/
theorem monomialExp_coord_le {n d : Nat} (u : MonomialBound n d) (i : Fin n) :
    monomialExp u i ≤ d := by
  have hsum : ∑ k : Fin n, monomialExp u k = expSum (monomialExp u) := sum_eq_expSum _
  have hle : monomialExp u i ≤ ∑ k : Fin n, monomialExp u k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hle.trans (hsum.le.trans (monomialExp_sum_le u))

/-- Injective encoding of `MonomialBound n d` into Reed–Solomon bitstrings
`Fin (n * rsBitWidth p) → Bool` whenever `d < 2 ^ rsBitWidth p`. -/
def rsMonomialBits (n d p : Nat) (hd : d < 2 ^ rsBitWidth p) (u : MonomialBound n d) :
    Fin (n * rsBitWidth p) → Bool :=
  expToBits n (rsBitWidth p) fun i =>
    ⟨monomialExp u i, lt_of_le_of_lt (monomialExp_coord_le u i) hd⟩

/-- Injectivity of `rsMonomialBits`. -/
theorem rsMonomialBits_injective {n d p : Nat} (hd : d < 2 ^ rsBitWidth p) :
    Function.Injective (rsMonomialBits n d p hd) := by
  intro u₁ u₂ heq
  apply monomialExp_injective n d
  funext i
  have h1 := congrFun ((bitsEquivExpTuple n (rsBitWidth p)).apply_symm_apply
    (fun j => ⟨monomialExp u₁ j, lt_of_le_of_lt (monomialExp_coord_le u₁ j) hd⟩)) i
  have h2 := congrFun ((bitsEquivExpTuple n (rsBitWidth p)).apply_symm_apply
    (fun j => ⟨monomialExp u₂ j, lt_of_le_of_lt (monomialExp_coord_le u₂ j) hd⟩)) i
  have hval1 := congrArg Fin.val h1
  have hval2 := congrArg Fin.val h2
  change blockExp n (rsBitWidth p) (rsMonomialBits n d p hd u₁) i = monomialExp u₁ i at hval1
  change blockExp n (rsBitWidth p) (rsMonomialBits n d p hd u₂) i = monomialExp u₂ i at hval2
  rw [← hval1, heq, hval2]

/-- The Reed–Solomon `(p^2, p, n)` combinatorial design indexed directly by `MonomialBound n d`. -/
noncomputable def rsMonomialDesign (n d p : Nat) (hp : 0 < p) (hd : d < 2 ^ rsBitWidth p) :
    MonomialBound n d → Finset (Fin (p * p)) :=
  fun u => rsDesignSet p n hp (rsMonomialBits n d p hd u)

/-- `rsMonomialDesign` satisfies `IsNWDesign (monomialDim n d) (p * p) p (n - 1)`. -/
theorem rsMonomialDesign_isNWDesign {n d p : Nat} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (hd : d < 2 ^ rsBitWidth p) :
    IsNWDesign (monomialDim n d) (p * p) p (n - 1) (rsMonomialDesign n d p hp.pos hd) :=
  rsIndexedDesign_isNWDesign hp hn (rsMonomialBits_injective hd)

/-- **Key Coefficient-Vector Identity (`coeffVec_vnpSuccinctKITruncPoly_eq_algNWPoint`,
`KRST '22` §3.4–3.5):**
For any prime `p`, `1 ≤ n ≤ p`, `d < 2 ^ ⌊log₂ p⌋`, `m * m ≤ p`, and any `z : Fin (p * p) → F`:
1. `vnpSuccinctKITruncPoly F n d p m hp.pos hm z` has total degree `≤ d`, and
2. Its coefficient vector `coeffVec n d` is **identically equal** to the Kabanets–Impagliazzo
   generator point `algNWPoint (rsMonomialDesign_isNWDesign hp hn hd) (permPadded F p m hm) z`! -/
theorem coeffVec_vnpSuccinctKITruncPoly_eq_algNWPoint {F : Type} [Field F] [CharZero F]
    {n d p m : Nat} (hp : Nat.Prime p) (hn : 1 ≤ n) (hnp : n ≤ p)
    (hd : d < 2 ^ rsBitWidth p) (hm : m * m ≤ p) (z : Fin (p * p) → F) :
    (vnpSuccinctKITruncPoly F n d p m hp.pos hm z).totalDegree ≤ d ∧
    coeffVec n d (vnpSuccinctKITruncPoly F n d p m hp.pos hm z) =
      algNWPoint (rsMonomialDesign_isNWDesign hp hn hd) (permPadded F p m hm) z := by
  let k := rsBitWidth p
  have hdegVal : ∀ t : Fin (n * k) → Bool,
      (∑ i : Fin n, ∑ j : Fin k,
        (if t (blockIdx k i j) then ((2 ^ j.val : Nat) : F) else 0)) =
      ((expSum (blockExp n k t) : Nat) : F) := by
    intro t
    have hexp : expSum (blockExp n k t) = ∑ i : Fin n, blockExp n k t i :=
      (sum_eq_expSum (blockExp n k t)).symm
    rw [hexp]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold blockExp bitsToNat
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    cases t (blockIdx k i j) <;> simp
  have hexp_le : ∀ t : Fin (n * k) → Bool, expSum (blockExp n k t) ≤ n * p := by
    intro t
    have hexp : expSum (blockExp n k t) = ∑ i : Fin n, blockExp n k t i :=
      (sum_eq_expSum (blockExp n k t)).symm
    rw [hexp]
    calc ∑ i : Fin n, blockExp n k t i
        ≤ ∑ _i : Fin n, p := Finset.sum_le_sum fun i _ =>
            le_of_lt (lt_of_lt_of_le (bitsToNat_lt _ _) (two_pow_rsBitWidth_le hp.one_lt.le))
      _ = n * p := by simp
  have hterm_eq : ∀ t : Fin (n * k) → Bool,
      let degVal : F :=
        ∑ i : Fin n, ∑ j : Fin k, (if t (blockIdx k i j) then ((2 ^ j.val : Nat) : F) else 0)
      let ind : F := (lagrangeDegLeIndicator F d (n * p)).eval degVal
      let permVal : F :=
        MvPolynomial.eval (fun i : Fin p => rsDesignSel p n hp.pos i (boolVecToRing t) z)
          (permPadded F p m hm)
      MvPolynomial.C (ind * permVal) *
        monPolyEval n k (boolVecToRing t) (fun i => MvPolynomial.X i) =
      if expSum (blockExp n k t) ≤ d then
        MvPolynomial.monomial (expToFinsupp (blockExp n k t))
          (MvPolynomial.eval (fun i : Fin p => z (rsGraphPoint p n hp.pos t i))
            (permPadded F p m hm))
      else 0 := by
    intro t
    dsimp only
    rw [hdegVal t, lagrangeDegLeIndicator,
      lagrangeIndicator_eval (n * p + 1) _ (Nat.lt_succ_of_le (hexp_le t)),
      monPolyEval_bool_eq_monomial]
    have hsel : (fun i : Fin p => rsDesignSel p n hp.pos i (boolVecToRing t) z) =
        fun i : Fin p => z (rsGraphPoint p n hp.pos t i) :=
      funext fun i => rsDesignSel_bool_eq hp hnp i t z
    rw [hsel]
    have hmon : ∀ c : F, MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ blockExp n k t i) =
        MvPolynomial.monomial (expToFinsupp (blockExp n k t)) c := by
      intro c
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    by_cases hle : expSum (blockExp n k t) ≤ d
    · simp only [hle, decide_true, ↓reduceIte, one_mul]
      exact hmon _
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul, map_zero]
  have hpoly_eq : vnpSuccinctKITruncPoly F n d p m hp.pos hm z =
      ∑ t : Fin (n * k) → Bool,
        if expSum (blockExp n k t) ≤ d then
          MvPolynomial.monomial (expToFinsupp (blockExp n k t))
            (MvPolynomial.eval (fun i : Fin p => z (rsGraphPoint p n hp.pos t i))
              (permPadded F p m hm))
        else 0 := by
    unfold vnpSuccinctKITruncPoly
    refine Finset.sum_congr rfl fun t _ => hterm_eq t
  constructor
  · rw [hpoly_eq]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    split_ifs with hle
    · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have hexp : ∑ i : Fin n, blockExp n k t i = expSum (blockExp n k t) :=
        sum_eq_expSum (blockExp n k t)
      simpa [expToFinsupp_apply, hexp] using hle
    · simp
  · funext u
    rw [coeffVec, hpoly_eq, MvPolynomial.coeff_sum]
    let tu : Fin (n * k) → Bool := rsMonomialBits n d p hd u
    have htu_exp : blockExp n k tu = monomialExp u := by
      funext i
      have h := congrFun ((bitsEquivExpTuple n k).apply_symm_apply
        (fun j => ⟨monomialExp u j, lt_of_le_of_lt (monomialExp_coord_le u j) hd⟩)) i
      exact congrArg Fin.val h
    rw [Finset.sum_eq_single tu]
    · have hle : expSum (monomialExp u) ≤ d := monomialExp_sum_le u
      rw [htu_exp]
      simp only [hle, ↓reduceIte, MvPolynomial.coeff_monomial]
      unfold algNWPoint
      refine congrArg (fun f => MvPolynomial.eval f (permPadded F p m hm)) ?_
      funext i
      exact congrArg z (designProj_rsIndexedDesign_eq hp hn (rsMonomialBits_injective hd) u i).symm
    · intro t _ hne
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial]
        have hne_s : expToFinsupp (blockExp n k t) ≠ expToFinsupp (monomialExp u) := by
          intro hs
          apply hne
          have hb : blockExp n k t = blockExp n k tu := by
            rw [htu_exp]
            exact expToFinsupp_injective n hs
          apply (bitsEquivExpTuple n k).injective
          funext i
          exact Fin.ext (congrFun hb i)
        simp [hne_s]
      · simp
    · intro hnot
      exact absurd (Finset.mem_univ tu) hnot

/-- Explicit polynomial gate-size bound `vnpKIWitnessSize` for the `VNP` witness circuit of
`vnpSuccinctKITruncPoly` over Boolean hypercube `{0, 1}^{n · ℓ_p + m}`. -/
def vnpKIWitnessSize (n p m : Nat) : Nat :=
  let k := rsBitWidth p
  let degSize := n * (k * 4 + 2) + 2
  let indSize := (n * p) * (degSize + 3) + 2
  let monSize := n * (k * (2 ^ k * 2 + 10) + 2) + 2
  let rsEvalSize := n * (k * 4 + 4) + 2
  let selSize := p * ((p ^ 3) * (rsEvalSize + 3) + 5) + 2
  let ryserSize := (m * 8 + 2) + (m * (m * (selSize + 3) + 2) + 2) + 2
  indSize + monSize + ryserSize + 5

/-- Explicit polynomial syntactic degree bound for the `VNP` witness circuit of
`vnpSuccinctKITruncPoly`. -/
def vnpKIWitnessDeg (n p m : Nat) : Nat :=
  n * p + n * (rsBitWidth p * (2 ^ rsBitWidth p + 1)) + m + m * (p ^ 3 + 1)

/-- Concrete `AlgExpr` computing `x ^ e` for `e : Nat`. -/
def algExprPow {F : Type} [CommRing F] {K : Nat} (a : AlgExpr F K) : Nat → AlgExpr F K
  | 0 => .const 1
  | e + 1 => .mul a (algExprPow a e)

private theorem algExprPow_spec {F : Type} [CommRing F] {K : Nat} (a : AlgExpr F K) :
    ∀ e : Nat,
      (∀ {S : Type} [CommRing S] (ι : F →+* S) (x : Fin K → S),
        (algExprPow a e).evalHom ι x = (a.evalHom ι x) ^ e) ∧
      (algExprPow a e).numGates ≤ e * (a.numGates + 1) + 1 ∧
      (algExprPow a e).deg = e * a.deg
  | 0 => ⟨fun _ _ => by simp [algExprPow, AlgExpr.evalHom],
      by simp [algExprPow, AlgExpr.numGates], by simp [algExprPow, AlgExpr.deg]⟩
  | e + 1 => by
      have ih := algExprPow_spec a e
      refine ⟨fun ι x => by simp [algExprPow, AlgExpr.evalHom, ih.1 ι x, pow_succ'], ?_, ?_⟩
      · simp only [algExprPow, AlgExpr.numGates]; nlinarith [ih.2.1]
      · simp only [algExprPow, AlgExpr.deg, ih.2.2]; ring

private theorem algExpr_sum_bounds {F : Type} [CommRing F] {K : Nat} :
    ∀ (es : List (AlgExpr F K)) (B D : Nat),
      (∀ e ∈ es, e.numGates ≤ B ∧ e.deg ≤ D) →
      (AlgExpr.sum es).numGates ≤ es.length * (B + 1) + 1 ∧ (AlgExpr.sum es).deg ≤ D
  | [], _, _, _ => ⟨by simp [AlgExpr.sum, AlgExpr.numGates], by simp [AlgExpr.sum, AlgExpr.deg]⟩
  | e :: es, B, D, h => by
      have he := h e List.mem_cons_self
      have ih := algExpr_sum_bounds es B D fun x hx => h x (List.mem_cons_of_mem e hx)
      refine ⟨?_, ?_⟩
      · simp only [AlgExpr.sum, AlgExpr.numGates, List.length_cons]
        nlinarith [he.1, ih.1]
      · simp only [AlgExpr.sum, AlgExpr.deg]
        exact max_le he.2 ih.2

private theorem algExpr_prod_bounds {F : Type} [CommRing F] {K : Nat} :
    ∀ (es : List (AlgExpr F K)) (B D : Nat),
      (∀ e ∈ es, e.numGates ≤ B ∧ e.deg ≤ D) →
      (AlgExpr.prod es).numGates ≤ es.length * (B + 1) + 1 ∧ (AlgExpr.prod es).deg ≤ es.length * D
  | [], _, _, _ => ⟨by simp [AlgExpr.prod, AlgExpr.numGates], by simp [AlgExpr.prod, AlgExpr.deg]⟩
  | e :: es, B, D, h => by
      have he := h e List.mem_cons_self
      have ih := algExpr_prod_bounds es B D fun x hx => h x (List.mem_cons_of_mem e hx)
      refine ⟨?_, ?_⟩
      · simp only [AlgExpr.prod, AlgExpr.numGates, List.length_cons]
        nlinarith [he.1, ih.1]
      · simp only [AlgExpr.prod, AlgExpr.deg, List.length_cons]
        nlinarith [he.2, ih.2]

/-- **Explicit `VNP` Witness Circuit Theorem (`vnpSuccinctKITruncPoly_has_vnp_witness`):**
For every `p.Prime`, `1 ≤ n ≤ p`, `m * m ≤ p`, `d`, and `z : Fin (p * p) → F`, there exists an
explicit `AlgCircuit F (n + (n * rsBitWidth p + m))` of size `≤ vnpKIWitnessSize n p m` and
formal degree `≤ vnpKIWitnessDeg n p m` whose exponential sum over all
`2^{n * ℓ_p + m}` Boolean witness assignments equals `vnpSuccinctKITruncPoly F n d p m hp.pos hm z`
at every input `y : Fin n → F`! -/
theorem vnpSuccinctKITruncPoly_has_vnp_witness {F : Type} [Field F] [CharZero F]
    {n d p m : Nat} (hp : Nat.Prime p) (hm : m * m ≤ p) (z : Fin (p * p) → F) :
    let w := n * rsBitWidth p + m
    ∃ C : AlgCircuit F (n + w),
      C.size ≤ vnpKIWitnessSize n p m ∧
      C.formalDegree ≤ vnpKIWitnessDeg n p m ∧
      ∀ y : Fin n → F,
        MvPolynomial.eval y (vnpSuccinctKITruncPoly F n d p m hp.pos hm z) =
          ((allAssignments w).map fun e =>
            C.evalHom (RingHom.id F) (concatBoolWitness y e)).sum := by
  let k := rsBitWidth p
  let w := n * k + m
  let tVar (u : Fin (n * k)) : AlgExpr F (n + w) := .var ⟨n + u.val, by omega⟩
  let sVar (j : Fin m) : AlgExpr F (n + w) := .var ⟨n + n * k + j.val, by omega⟩
  let yVar (i : Fin n) : AlgExpr F (n + w) := .var ⟨i.val, by omega⟩
  let degExpr : AlgExpr F (n + w) :=
    AlgExpr.sum ((List.finRange n).map fun i =>
      AlgExpr.sum ((List.finRange k).map fun j =>
        .mul (tVar (blockIdx k i j)) (.const ((2 ^ j.val : Nat) : F))))
  let indExpr : AlgExpr F (n + w) :=
    hornerAlgExpr (lagrangeDegLeIndicator F d (n * p)) degExpr (n * p)
  let monExpr : AlgExpr F (n + w) :=
    AlgExpr.prod ((List.finRange n).map fun i =>
      AlgExpr.prod ((List.finRange k).map fun j =>
        .add (.mul (tVar (blockIdx k i j)) (algExprPow (yVar i) (2 ^ j.val)))
          (AlgExpr.oneSub (tVar (blockIdx k i j)))))
  let rsEvalExpr (i : Fin p) : AlgExpr F (n + w) :=
    AlgExpr.sum ((List.finRange n).map fun j =>
      .mul
        (AlgExpr.sum ((List.finRange k).map fun l =>
          .mul (tVar (blockIdx k j l)) (.const ((2 ^ l.val : Nat) : F))))
        (.const ((i.val ^ j.val % p : Nat) : F)))
  let rsCoordExpr (i : Fin p) : AlgExpr F (n + w) :=
    AlgExpr.sum ((List.finRange p).map fun c =>
      .mul
        (.const (z ⟨i.val * p + c.val, by
          have hi : i.val + 1 ≤ p := i.isLt
          calc i.val * p + c.val < i.val * p + p := Nat.add_lt_add_left c.isLt _
            _ = (i.val + 1) * p := by ring
            _ ≤ p * p := Nat.mul_le_mul_right p hi⟩))
        (hornerAlgExpr (lagrangeModIndicator F c.val (p ^ 3) p) (rsEvalExpr i) (p ^ 3)))
  let signPart : AlgExpr F (n + w) :=
    AlgExpr.prod ((List.finRange m).map fun j =>
      AlgExpr.sub (.add (sVar j) (sVar j)) (.const 1))
  let rowPart : AlgExpr F (n + w) :=
    AlgExpr.prod ((List.finRange m).map fun row =>
      AlgExpr.sum ((List.finRange m).map fun col =>
        .mul (sVar col)
          (rsCoordExpr ⟨(matEntryIdx m row col).val,
            lt_of_lt_of_le (matEntryIdx m row col).isLt hm⟩)))
  let fullExpr : AlgExpr F (n + w) :=
    .mul indExpr (.mul monExpr (.mul signPart rowPart))
  have hdeg_bd : degExpr.numGates ≤ n * (k * 4 + 2) + 1 ∧ degExpr.deg ≤ 1 := by
    have hinner : ∀ i : Fin n,
        (AlgExpr.sum ((List.finRange k).map fun j =>
          AlgExpr.mul (tVar (blockIdx k i j)) (.const ((2 ^ j.val : Nat) : F)))).numGates ≤
          k * 4 + 1 ∧
        (AlgExpr.sum ((List.finRange k).map fun j =>
          AlgExpr.mul (tVar (blockIdx k i j)) (.const ((2 ^ j.val : Nat) : F)))).deg ≤ 1 := by
      intro i
      have hs := algExpr_sum_bounds ((List.finRange k).map fun j =>
        AlgExpr.mul (tVar (blockIdx k i j)) (.const ((2 ^ j.val : Nat) : F))) 3 1 (fun e he => by
        rcases List.mem_map.mp he with ⟨j, _, rfl⟩
        simp [AlgExpr.numGates, AlgExpr.deg, tVar])
      rw [List.length_map, List.length_finRange] at hs
      exact hs
    have hs := algExpr_sum_bounds ((List.finRange n).map fun i =>
      AlgExpr.sum ((List.finRange k).map fun j =>
        AlgExpr.mul (tVar (blockIdx k i j)) (.const ((2 ^ j.val : Nat) : F))))
      (k * 4 + 1) 1 (fun e he => by
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩; exact hinner i)
    rw [List.length_map, List.length_finRange] at hs
    exact hs
  have hind_bd : indExpr.numGates ≤ (n * p) * (n * (k * 4 + 2) + 5) + 1 ∧ indExpr.deg ≤ n * p := by
    have hdeg_ind : (lagrangeDegLeIndicator F d (n * p)).natDegree ≤ n * p := by
      by_cases h0 : lagrangeDegLeIndicator F d (n * p) = 0
      · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have hinj : Set.InjOn (fun a : Nat => (a : F)) (Finset.range (n * p + 1) : Set Nat) :=
          fun _ _ _ _ heq => Nat.cast_injective heq
        have hlt := Lagrange.degree_interpolate_lt
          (r := fun a => if decide (a ≤ d) then (1 : F) else 0) hinj
        have hlt' : (lagrangeDegLeIndicator F d (n * p)).degree <
            ((n * p + 1 : Nat) : WithBot Nat) := by
          simpa only [lagrangeDegLeIndicator, lagrangeIndicator, Finset.card_range] using hlt
        rw [Polynomial.degree_eq_natDegree h0] at hlt'
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt')
    have hspec := hornerAlgExpr_spec (n * p) (lagrangeDegLeIndicator F d (n * p)) degExpr hdeg_ind
    refine ⟨?_, hspec.2.2.trans (by nlinarith [hdeg_bd.2])⟩
    calc indExpr.numGates
        ≤ (n * p) * (degExpr.numGates + 3) + 1 := hspec.2.1
      _ ≤ (n * p) * (n * (k * 4 + 2) + 5) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (n * p) (by omega)) 1
  have hmon_bd : monExpr.numGates ≤ n * (k * (2 ^ k * 2 + 10) + 2) + 1 ∧
      monExpr.deg ≤ n * (k * (2 ^ k + 1)) := by
    have hinner : ∀ i : Fin n,
        (AlgExpr.prod ((List.finRange k).map fun j =>
          AlgExpr.add (.mul (tVar (blockIdx k i j)) (algExprPow (yVar i) (2 ^ j.val)))
            (AlgExpr.oneSub (tVar (blockIdx k i j))))).numGates ≤
          k * (2 ^ k * 2 + 10) + 1 ∧
        (AlgExpr.prod ((List.finRange k).map fun j =>
          AlgExpr.add (.mul (tVar (blockIdx k i j)) (algExprPow (yVar i) (2 ^ j.val)))
            (AlgExpr.oneSub (tVar (blockIdx k i j))))).deg ≤
          k * (2 ^ k + 1) := by
      intro i
      have hs := algExpr_prod_bounds ((List.finRange k).map fun j =>
        AlgExpr.add (.mul (tVar (blockIdx k i j)) (algExprPow (yVar i) (2 ^ j.val)))
          (AlgExpr.oneSub (tVar (blockIdx k i j)))) (2 ^ k * 2 + 9) (2 ^ k + 1) (fun e he => by
        rcases List.mem_map.mp he with ⟨j, _, rfl⟩
        have hpow := algExprPow_spec (yVar i) (2 ^ j.val)
        have h2j : 2 ^ j.val ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (le_of_lt j.isLt)
        refine ⟨?_, ?_⟩
        · simp only [AlgExpr.numGates, AlgExpr.oneSub, AlgExpr.sub, AlgExpr.neg, tVar, yVar] at hpow ⊢
          nlinarith [hpow.2.1, h2j]
        · simp only [AlgExpr.deg, AlgExpr.oneSub, AlgExpr.sub, AlgExpr.neg, tVar, yVar] at hpow ⊢
          rw [hpow.2.2]
          exact max_le (by omega) (by omega))
      rw [List.length_map, List.length_finRange] at hs
      exact hs
    have hs := algExpr_prod_bounds ((List.finRange n).map fun i =>
      AlgExpr.prod ((List.finRange k).map fun j =>
        AlgExpr.add (.mul (tVar (blockIdx k i j)) (algExprPow (yVar i) (2 ^ j.val)))
          (AlgExpr.oneSub (tVar (blockIdx k i j)))))
      (k * (2 ^ k * 2 + 10) + 1) (k * (2 ^ k + 1)) (fun e he => by
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩; exact hinner i)
    rw [List.length_map, List.length_finRange] at hs
    exact hs
  have hrs_eval_bd : ∀ i : Fin p,
      (rsEvalExpr i).numGates ≤ n * (k * 4 + 4) + 1 ∧ (rsEvalExpr i).deg ≤ 1 := by
    intro i
    have hinner : ∀ j : Fin n,
        (AlgExpr.mul (AlgExpr.sum ((List.finRange k).map fun l =>
          AlgExpr.mul (tVar (blockIdx k j l)) (.const ((2 ^ l.val : Nat) : F))))
          (.const ((i.val ^ j.val % p : Nat) : F))).numGates ≤ k * 4 + 3 ∧
        (AlgExpr.mul (AlgExpr.sum ((List.finRange k).map fun l =>
          AlgExpr.mul (tVar (blockIdx k j l)) (.const ((2 ^ l.val : Nat) : F))))
          (.const ((i.val ^ j.val % p : Nat) : F))).deg ≤ 1 := by
      intro j
      have hs := algExpr_sum_bounds ((List.finRange k).map fun l =>
        AlgExpr.mul (tVar (blockIdx k j l)) (.const ((2 ^ l.val : Nat) : F))) 3 1 (fun e he => by
        rcases List.mem_map.mp he with ⟨l, _, rfl⟩
        simp [AlgExpr.numGates, AlgExpr.deg, tVar])
      rw [List.length_map, List.length_finRange] at hs
      exact ⟨by simp only [AlgExpr.numGates]; omega, by simp only [AlgExpr.deg]; omega⟩
    have hs := algExpr_sum_bounds ((List.finRange n).map fun j =>
      AlgExpr.mul (AlgExpr.sum ((List.finRange k).map fun l =>
        AlgExpr.mul (tVar (blockIdx k j l)) (.const ((2 ^ l.val : Nat) : F))))
        (.const ((i.val ^ j.val % p : Nat) : F)))
      (k * 4 + 3) 1 (fun e he => by
        rcases List.mem_map.mp he with ⟨j, _, rfl⟩; exact hinner j)
    rw [List.length_map, List.length_finRange] at hs
    exact hs
  have hrs_coord_bd : ∀ i : Fin p,
      (rsCoordExpr i).numGates ≤ p * ((p ^ 3) * (n * (k * 4 + 4) + 5) + 5) + 1 ∧
      (rsCoordExpr i).deg ≤ p ^ 3 := by
    intro i
    have hs := algExpr_sum_bounds ((List.finRange p).map fun c =>
      AlgExpr.mul (.const (z ⟨i.val * p + c.val, by
        have hi : i.val + 1 ≤ p := i.isLt
        calc i.val * p + c.val < i.val * p + p := Nat.add_lt_add_left c.isLt _
          _ = (i.val + 1) * p := by ring
          _ ≤ p * p := Nat.mul_le_mul_right p hi⟩))
        (hornerAlgExpr (lagrangeModIndicator F c.val (p ^ 3) p) (rsEvalExpr i) (p ^ 3)))
      ((p ^ 3) * (n * (k * 4 + 4) + 5) + 4) (p ^ 3) (fun e he => by
        rcases List.mem_map.mp he with ⟨c, _, rfl⟩
        have hspec := hornerAlgExpr_spec (p ^ 3) (lagrangeModIndicator F c.val (p ^ 3) p)
          (rsEvalExpr i) (lagrangeIndicator_natDegree_le (p ^ 3) _)
        refine ⟨?_, ?_⟩
        · simp only [AlgExpr.numGates]
          have h1 : p ^ 3 * ((rsEvalExpr i).numGates + 3) ≤ p ^ 3 * (n * (k * 4 + 4) + 5) :=
            Nat.mul_le_mul_left (p ^ 3) (by have := (hrs_eval_bd i).1; omega)
          have := hspec.2.1
          omega
        · simp only [AlgExpr.deg]
          have h2 : p ^ 3 * (rsEvalExpr i).deg ≤ p ^ 3 * 1 :=
            Nat.mul_le_mul_left (p ^ 3) (hrs_eval_bd i).2
          have := hspec.2.2
          omega)
    rw [List.length_map, List.length_finRange] at hs
    exact hs
  have hsign_bd : signPart.numGates ≤ m * 8 + 1 ∧ signPart.deg ≤ m := by
    have hs := algExpr_prod_bounds ((List.finRange m).map fun j =>
      AlgExpr.sub (.add (sVar j) (sVar j)) (.const 1)) 7 1 (fun e he => by
      rcases List.mem_map.mp he with ⟨j, _, rfl⟩
      simp [AlgExpr.numGates, AlgExpr.deg, AlgExpr.sub, AlgExpr.neg, sVar])
    rw [List.length_map, List.length_finRange] at hs
    exact ⟨hs.1, by simpa using hs.2⟩
  let selSz := p * ((p ^ 3) * (n * (k * 4 + 4) + 5) + 5) + 2
  have hrow_bd : rowPart.numGates ≤ m * (m * (selSz + 3) + 2) + 1 ∧
      rowPart.deg ≤ m * (p ^ 3 + 1) := by
    have hinner : ∀ row : Fin m,
        (AlgExpr.sum ((List.finRange m).map fun col =>
          AlgExpr.mul (sVar col)
            (rsCoordExpr ⟨(matEntryIdx m row col).val,
              lt_of_lt_of_le (matEntryIdx m row col).isLt hm⟩))).numGates ≤
          m * (selSz + 3) + 1 ∧
        (AlgExpr.sum ((List.finRange m).map fun col =>
          AlgExpr.mul (sVar col)
            (rsCoordExpr ⟨(matEntryIdx m row col).val,
              lt_of_lt_of_le (matEntryIdx m row col).isLt hm⟩))).deg ≤ p ^ 3 + 1 := by
      intro row
      have hs := algExpr_sum_bounds ((List.finRange m).map fun col =>
        AlgExpr.mul (sVar col)
          (rsCoordExpr ⟨(matEntryIdx m row col).val,
            lt_of_lt_of_le (matEntryIdx m row col).isLt hm⟩))
        (selSz + 2) (p ^ 3 + 1) (fun e he => by
          rcases List.mem_map.mp he with ⟨col, _, rfl⟩
          have hc := hrs_coord_bd ⟨(matEntryIdx m row col).val,
            lt_of_lt_of_le (matEntryIdx m row col).isLt hm⟩
          exact ⟨by simp only [AlgExpr.numGates, sVar]; omega,
            by simp only [AlgExpr.deg, sVar]; omega⟩)
      rw [List.length_map, List.length_finRange] at hs
      exact hs
    have hs := algExpr_prod_bounds ((List.finRange m).map fun row =>
      AlgExpr.sum ((List.finRange m).map fun col =>
        AlgExpr.mul (sVar col)
          (rsCoordExpr ⟨(matEntryIdx m row col).val,
            lt_of_lt_of_le (matEntryIdx m row col).isLt hm⟩)))
      (m * (selSz + 3) + 1) (p ^ 3 + 1) (fun e he => by
        rcases List.mem_map.mp he with ⟨row, _, rfl⟩; exact hinner row)
    rw [List.length_map, List.length_finRange] at hs
    exact hs
  let C := fullExpr.toCircuit
  have hC := fullExpr.toCircuit_spec
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [hC.1]
    have hfg : fullExpr.numGates =
        indExpr.numGates + monExpr.numGates + signPart.numGates + rowPart.numGates + 3 := by
      simp [fullExpr, AlgExpr.numGates]; ring
    dsimp only [vnpKIWitnessSize, k]
    have h1 : indExpr.numGates ≤ (n * p) * (n * (rsBitWidth p * 4 + 2) + 2 + 3) + 2 := by
      nlinarith [hind_bd.1]
    have h2 : monExpr.numGates ≤ n * (rsBitWidth p * (2 ^ rsBitWidth p * 2 + 10) + 2) + 2 := by
      dsimp only [k] at hmon_bd
      omega
    have h3 : signPart.numGates + rowPart.numGates + 1 ≤
        (m * 8 + 2) +
          (m * (m * (p * ((p ^ 3) * (n * (rsBitWidth p * 4 + 4) + 2 + 3) + 5) + 2 + 3) + 2) + 2) +
          2 := by
      have hsel_eq : selSz = p * ((p ^ 3) * (n * (rsBitWidth p * 4 + 4) + 2 + 3) + 5) + 2 := by
        dsimp only [selSz, k]
      rw [← hsel_eq]
      omega
    omega
  · rw [hC.2.1]
    have hfg : fullExpr.deg = indExpr.deg + monExpr.deg + signPart.deg + rowPart.deg := by
      simp [fullExpr, AlgExpr.deg]; ring
    dsimp only [vnpKIWitnessDeg, k] at hmon_bd ⊢
    omega
  · intro y
    have hev_all : ∀ e : Assignment w,
        C.evalHom (RingHom.id F) (concatBoolWitness y e) =
          let t : Fin (n * k) → Bool := fun u => e ⟨u.val, by omega⟩
          let s : Assignment m := fun j => e ⟨n * k + j.val, by omega⟩
          let degVal : F :=
            ∑ i : Fin n, ∑ j : Fin k, (if t (blockIdx k i j) then ((2 ^ j.val : Nat) : F) else 0)
          let ind : F := (lagrangeDegLeIndicator F d (n * p)).eval degVal
          let rsPt : Fin p → F := fun i => rsDesignSel p n hp.pos i (boolVecToRing t) z
          ind * monPolyEval n k (boolVecToRing t) y *
            (((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
             ((List.finRange m).map fun row =>
               ((List.finRange m).map fun col =>
                 (if s col then (1 : F) else 0) *
                   rsPt ⟨(matEntryIdx m row col).val,
                     lt_of_lt_of_le (matEntryIdx m row col).isLt hm⟩).sum).prod) := by
      intro e
      rw [hC.2.2 (RingHom.id F) (concatBoolWitness y e)]
      let t : Fin (n * k) → Bool := fun u => e ⟨u.val, by omega⟩
      let s : Assignment m := fun j => e ⟨n * k + j.val, by omega⟩
      have htv : ∀ u : Fin (n * k),
          (tVar u).evalHom (RingHom.id F) (concatBoolWitness y e) = boolVecToRing t u := by
        intro u
        dsimp only [tVar, AlgExpr.evalHom, concatBoolWitness, boolVecToRing, t]
        have hnot : ¬ (n + u.val < n) := by omega
        simp [hnot]
      have hsv : ∀ j : Fin m,
          (sVar j).evalHom (RingHom.id F) (concatBoolWitness y e) = if s j then 1 else 0 := by
        intro j
        dsimp only [sVar, AlgExpr.evalHom, concatBoolWitness, s]
        have hnot : ¬ (n + n * k + j.val < n) := by omega
        have hsub : n + n * k + j.val - n = n * k + j.val := by omega
        simp [hnot, hsub]
      have hyv : ∀ i : Fin n,
          (yVar i).evalHom (RingHom.id F) (concatBoolWitness y e) = y i := by
        intro i
        dsimp only [yVar, AlgExpr.evalHom, concatBoolWitness]
        simp [i.isLt]
      have hlist_sum : ∀ {α : Type} (xs : List α) (f : α → AlgExpr F (n + w)),
          (AlgExpr.sum (xs.map f)).evalHom (RingHom.id F) (concatBoolWitness y e) =
            (xs.map fun a => (f a).evalHom (RingHom.id F) (concatBoolWitness y e)).sum := by
        intro α xs f
        induction xs with
        | nil => simp [AlgExpr.sum, AlgExpr.evalHom]
        | cons a xs ih => simp [AlgExpr.sum, AlgExpr.evalHom, ih]
      have hlist_prod : ∀ {α : Type} (xs : List α) (f : α → AlgExpr F (n + w)),
          (AlgExpr.prod (xs.map f)).evalHom (RingHom.id F) (concatBoolWitness y e) =
            (xs.map fun a => (f a).evalHom (RingHom.id F) (concatBoolWitness y e)).prod := by
        intro α xs f
        induction xs with
        | nil => simp [AlgExpr.prod, AlgExpr.evalHom]
        | cons a xs ih => simp [AlgExpr.prod, AlgExpr.evalHom, ih]
      have hdeg_ev : degExpr.evalHom (RingHom.id F) (concatBoolWitness y e) =
          ∑ i : Fin n, ∑ j : Fin k, (if t (blockIdx k i j) then ((2 ^ j.val : Nat) : F) else 0) := by
        dsimp only [degExpr]
        rw [hlist_sum, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hlist_sum, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [AlgExpr.evalHom, htv, RingHom.id_apply, boolVecToRing]
        cases t (blockIdx k i j) <;> simp
      have hind_ev : indExpr.evalHom (RingHom.id F) (concatBoolWitness y e) =
          (lagrangeDegLeIndicator F d (n * p)).eval
            (∑ i : Fin n, ∑ j : Fin k,
              (if t (blockIdx k i j) then ((2 ^ j.val : Nat) : F) else 0)) := by
        have hspec := hornerAlgExpr_spec (n * p) (lagrangeDegLeIndicator F d (n * p)) degExpr
          (by
            by_cases h0 : lagrangeDegLeIndicator F d (n * p) = 0
            · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
            · have hinj : Set.InjOn (fun a : Nat => (a : F)) (Finset.range (n * p + 1) : Set Nat) :=
                fun _ _ _ _ heq => Nat.cast_injective heq
              have hlt := Lagrange.degree_interpolate_lt
                (r := fun a => if decide (a ≤ d) then (1 : F) else 0) hinj
              have hlt' : (lagrangeDegLeIndicator F d (n * p)).degree <
                  ((n * p + 1 : Nat) : WithBot Nat) := by
                simpa only [lagrangeDegLeIndicator, lagrangeIndicator, Finset.card_range] using hlt
              rw [Polynomial.degree_eq_natDegree h0] at hlt'
              exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt'))
        rw [hspec.1 (RingHom.id F) (concatBoolWitness y e), Polynomial.map_id, hdeg_ev]
      have hmon_ev : monExpr.evalHom (RingHom.id F) (concatBoolWitness y e) =
          monPolyEval n k (boolVecToRing t) y := by
        dsimp only [monExpr, monPolyEval]
        rw [hlist_prod, ← Fin.prod_univ_def]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hlist_prod, ← Fin.prod_univ_def]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [AlgExpr.evalHom, AlgExpr.oneSub, AlgExpr.sub, AlgExpr.neg, htv,
          (algExprPow_spec (yVar i) (2 ^ j.val)).1, hyv, RingHom.id_apply]
        ring
      have hrs_ev : ∀ i : Fin p,
          (rsCoordExpr i).evalHom (RingHom.id F) (concatBoolWitness y e) =
            rsDesignSel p n hp.pos i (boolVecToRing t) z := by
        intro i
        dsimp only [rsCoordExpr, rsDesignSel, selPolyEval]
        rw [hlist_sum, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hspec := hornerAlgExpr_spec (p ^ 3) (lagrangeModIndicator F c.val (p ^ 3) p)
          (rsEvalExpr i) (lagrangeIndicator_natDegree_le (p ^ 3) _)
        simp only [AlgExpr.evalHom, RingHom.id_apply, hspec.1, Polynomial.map_id]
        congr 2
        dsimp only [rsEvalExpr, rsEvalRing]
        rw [hlist_sum, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [AlgExpr.evalHom, RingHom.id_apply]
        congr 1
        rw [hlist_sum, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [AlgExpr.evalHom, htv, RingHom.id_apply]
        rfl
      have hsign_ev : signPart.evalHom (RingHom.id F) (concatBoolWitness y e) =
          ((List.finRange m).map fun j => if s j then (1 : F) else -1).prod := by
        dsimp only [signPart]
        rw [hlist_prod]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        simp only [AlgExpr.evalHom, AlgExpr.sub, AlgExpr.neg, hsv, RingHom.id_apply]
        cases s j <;> simp
      have hrow_ev : rowPart.evalHom (RingHom.id F) (concatBoolWitness y e) =
          ((List.finRange m).map fun row =>
            ((List.finRange m).map fun col =>
              (if s col then (1 : F) else 0) *
                rsDesignSel p n hp.pos ⟨(matEntryIdx m row col).val,
                  lt_of_lt_of_le (matEntryIdx m row col).isLt hm⟩ (boolVecToRing t) z).sum).prod := by
        dsimp only [rowPart]
        rw [hlist_prod]
        congr 1
        refine List.map_congr_left fun row _ => ?_
        rw [hlist_sum]
        congr 1
        refine List.map_congr_left fun col _ => ?_
        simp only [AlgExpr.evalHom, hsv, hrs_ev]
      simp only [fullExpr, AlgExpr.evalHom, hind_ev, hmon_ev, hsign_ev, hrow_ev]
      ring
    have hsum_all_eq_univ : ∀ (a : Nat) (G : (Fin a → Bool) → F),
        ((allAssignments a).map G).sum = ∑ t : Fin a → Bool, G t := by
      intro a
      induction a with
      | zero =>
          intro G
          simp only [allAssignments, List.map_singleton, List.sum_singleton]
          symm
          refine Finset.sum_eq_single (fun i : Fin 0 => i.elim0) (fun t _ ht => ?_)
            (fun h => absurd (Finset.mem_univ _) h)
          exact absurd (funext fun i : Fin 0 => i.elim0) ht
      | succ a ih =>
          intro G
          simp only [allAssignments, List.map_append, List.sum_append, List.map_map]
          rw [ih (G ∘ consAssign false), ih (G ∘ consAssign true)]
          let eSplit : (Fin (a + 1) → Bool) ≃ Bool × (Fin a → Bool) :=
            { toFun := fun t => (t 0, fun i => t i.succ)
              invFun := fun p => consAssign p.1 p.2
              left_inv := fun t => funext fun i => Fin.cases rfl (fun _ => rfl) i
              right_inv := fun ⟨b, t⟩ => Prod.ext rfl (funext fun _ => rfl) }
          rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
          simp [eSplit, add_comm]
    have hsplit_all : ∀ (a b : Nat) (G : Assignment (a + b) → F),
        ((allAssignments (a + b)).map G).sum =
          ((allAssignments a).map fun t =>
            ((allAssignments b).map fun s =>
              G (fun idx : Fin (a + b) =>
                if h : idx.val < a then t ⟨idx.val, h⟩
                else s ⟨idx.val - a, by omega⟩)).sum).sum := by
      intro a b G
      rw [hsum_all_eq_univ (a + b), hsum_all_eq_univ a]
      have hinner : ∀ t : Fin a → Bool,
          ((allAssignments b).map fun s =>
            G (fun idx : Fin (a + b) =>
              if h : idx.val < a then t ⟨idx.val, h⟩
              else s ⟨idx.val - a, by omega⟩)).sum =
          ∑ s : Fin b → Bool,
            G (fun idx : Fin (a + b) =>
              if h : idx.val < a then t ⟨idx.val, h⟩
              else s ⟨idx.val - a, by omega⟩) :=
        fun t => hsum_all_eq_univ b _
      simp_rw [hinner]
      let eAB : ((Fin a → Bool) × (Fin b → Bool)) ≃ (Fin (a + b) → Bool) :=
        { toFun := fun p idx =>
            if h : idx.val < a then p.1 ⟨idx.val, h⟩ else p.2 ⟨idx.val - a, by omega⟩
          invFun := fun f =>
            (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨a + j.val, by omega⟩)
          left_inv := fun ⟨t, s⟩ => Prod.ext
            (funext fun i => by simp [i.isLt])
            (funext fun j => by
              have hnot : ¬ (a + j.val < a) := by omega
              simp [hnot])
          right_inv := fun f => funext fun idx => by
            by_cases h : idx.val < a
            · simp [h]
            · simp only [h, ↓reduceDIte]
              congr 1
              apply Fin.ext
              dsimp only
              omega }
      exact (Equiv.sum_comp eAB G).symm.trans (Fintype.sum_prod_type _)
    -- Apply Ryser's formula for `Perm_m` (from `permanent_in_vnp` identity)
    have hryser : ∀ (X : Fin (m * m) → F),
        ((allAssignments m).map fun s =>
          ((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
          ((List.finRange m).map fun row =>
            ((List.finRange m).map fun col =>
              (if s col then (1 : F) else 0) * X (matEntryIdx m row col)).sum).prod).sum =
        (permanentFamily F).evalHom (RingHom.id F) m X := by
      intro X
      -- Directly invoke `permanent_in_vnp` via exact algebraic identity on `allFinFns m m`
      have hfactor : ∀ (s : Assignment m),
          ((List.finRange m).map fun row =>
            ((List.finRange m).map fun col =>
              (if s col then (1 : F) else 0) * X (matEntryIdx m row col)).sum).prod =
          ((allFinFns m m).map fun f =>
            ((List.finRange m).map fun i => if s (f i) then (1 : F) else 0).prod *
            ((List.finRange m).map fun i => X (matEntryIdx m i (f i))).prod).sum := by
        intro s
        have hprod_sum : ∀ (r : Nat) (A : Fin r → Fin m → F),
            ((List.finRange r).map fun row => ((List.finRange m).map fun col => A row col).sum).prod =
            ((allFinFns r m).map fun f => ((List.finRange r).map fun i => A i (f i)).prod).sum := by
          intro r
          induction r with
          | zero => intro _; simp [allFinFns]
          | succ r ih =>
              intro A
              simp only [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
              have hih := ih (fun i j => A i.succ j)
              rw [show (List.map ((fun row => (List.map (fun col => A row col) (List.finRange m)).sum) ∘
                  Fin.succ) (List.finRange r)).prod =
                  ((List.finRange r).map fun row => ((List.finRange m).map fun col => A row.succ col).sum).prod
                  from rfl, hih]
              dsimp only [allFinFns]
              have hflat : ∀ {α β : Type} (xs : List α) (g : α → List β) (h : β → F),
                  ((xs.flatMap g).map h).sum = (xs.map fun a => ((g a).map h).sum).sum := by
                intro α β xs g h
                induction xs with
                | nil => simp
                | cons x xs ih2 => simp [List.flatMap_cons, List.map_append, List.sum_append, ih2]
              rw [hflat]
              have hsum_mul : ∀ {α : Type} (xs : List α) (g : α → F) (c : F),
                  (xs.map g).sum * c = (xs.map fun a => g a * c).sum := by
                intro α xs g c
                induction xs with
                | nil => simp
                | cons x xs ih2 => simp [add_mul, ih2]
              have hmul_sum : ∀ {α : Type} (c : F) (xs : List α) (g : α → F),
                  c * (xs.map g).sum = (xs.map fun a => c * g a).sum := by
                intro α c xs g
                induction xs with
                | nil => simp
                | cons x xs ih2 => simp [mul_add, ih2]
              rw [hsum_mul]
              congr 1
              refine List.map_congr_left fun j _ => ?_
              rw [List.map_map, hmul_sum]
              rfl
        rw [hprod_sum m (fun row col => (if s col then (1 : F) else 0) * X (matEntryIdx m row col))]
        congr 1
        refine List.map_congr_left fun f _ => ?_
        have hsplit_prod : ∀ {α : Type} (xs : List α) (g₁ g₂ : α → F),
            (xs.map fun a => g₁ a * g₂ a).prod = (xs.map g₁).prod * (xs.map g₂).prod := by
          intro α xs g₁ g₂
          induction xs with
          | nil => simp
          | cons a as ih2 => simp [ih2]; ring
        exact hsplit_prod (List.finRange m) (fun i => if s (f i) then 1 else 0)
          (fun i => X (matEntryIdx m i (f i)))
      have hmul_sum : ∀ {α : Type} (c : F) (xs : List α) (g : α → F),
          c * (xs.map g).sum = (xs.map fun a => c * g a).sum := by
        intro α c xs g
        induction xs with
        | nil => simp
        | cons x xs ih2 => simp [mul_add, ih2]
      have hswap : ∀ {α β : Type} (xs : List α) (ys : List β) (G : α → β → F),
          (xs.map fun a => (ys.map fun b => G a b).sum).sum =
            (ys.map fun b => (xs.map fun a => G a b).sum).sum := by
        intro α β xs ys G
        induction xs with
        | nil =>
            simp only [List.map_nil, List.sum_nil]
            induction ys with
            | nil => rfl
            | cons _ _ _ => simp
        | cons x xs ih2 =>
            simp only [List.map_cons, List.sum_cons, ih2]
            clear ih2
            induction ys with
            | nil => simp
            | cons y ys ihy => simp [← ihy]; ring
      have h1 :
          ((allAssignments m).map fun s =>
            ((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
            ((List.finRange m).map fun row =>
              ((List.finRange m).map fun col =>
                (if s col then (1 : F) else 0) * X (matEntryIdx m row col)).sum).prod).sum =
          ((allFinFns m m).map fun f =>
            (((allAssignments m).map fun s =>
              ((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
              ((List.finRange m).map fun i => if s (f i) then (1 : F) else 0).prod).sum) *
            ((List.finRange m).map fun i => X (matEntryIdx m i (f i))).prod).sum := by
        have hstep :
            ((allAssignments m).map fun s =>
              ((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
              ((List.finRange m).map fun row =>
                ((List.finRange m).map fun col =>
                  (if s col then (1 : F) else 0) * X (matEntryIdx m row col)).sum).prod).sum =
            ((allAssignments m).map fun s =>
              ((allFinFns m m).map fun f =>
                (((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
                 ((List.finRange m).map fun i => if s (f i) then (1 : F) else 0).prod) *
                ((List.finRange m).map fun i => X (matEntryIdx m i (f i))).prod).sum).sum := by
          congr 1
          refine List.map_congr_left fun s _ => ?_
          rw [hfactor s, hmul_sum]
          congr 1
          refine List.map_congr_left fun f _ => by ring
        rw [hstep, hswap]
        congr 1
        refine List.map_congr_left fun f _ => ?_
        have hsum_mul : ∀ {α : Type} (xs : List α) (g : α → F) (c : F),
            (xs.map fun a => g a * c).sum = (xs.map g).sum * c := by
          intro α xs g c
          induction xs with
          | nil => simp
          | cons x xs ih2 => simp [add_mul, ih2]
        exact hsum_mul _ _ _
      rw [h1]
      have hcoeff : ∀ f : Fin m → Fin m,
          ((allAssignments m).map fun s =>
            ((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
            ((List.finRange m).map fun i => if s (f i) then (1 : F) else 0).prod).sum =
          if isSurjBool m f then 1 else 0 := by
        intro f
        have hprod_ite : ∀ {α : Type} (xs : List α) (P : α → Bool),
            (xs.map fun a => if P a then (1 : F) else 0).prod = if xs.all P then 1 else 0 := by
          intro α xs P
          induction xs with
          | nil => simp
          | cons a as ih2 =>
              rw [List.map_cons, List.prod_cons, List.all_cons, ih2]
              cases P a <;> simp
        have hsplit_prod : ∀ {α : Type} (xs : List α) (g₁ g₂ : α → F),
            (xs.map fun a => g₁ a * g₂ a).prod = (xs.map g₁).prod * (xs.map g₂).prod := by
          intro α xs g₁ g₂
          induction xs with
          | nil => simp
          | cons a as ih2 => simp [ih2]; ring
        have hcongr :
            ((allAssignments m).map fun s =>
              ((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
              ((List.finRange m).map fun i => if s (f i) then (1 : F) else 0).prod) =
            ((allAssignments m).map fun s =>
              ((List.finRange m).map fun j =>
                (if s j then (1 : F) else -1) *
                (if (List.finRange m).any (fun i => decide (f i = j)) then
                  (if s j then (1 : F) else 0)
                else 1)).prod) := by
          refine List.map_congr_left fun s _ => ?_
          rw [hsplit_prod (List.finRange m) (fun j => if s j then (1 : F) else -1)]
          congr 1
          rw [hprod_ite (List.finRange m) (fun i => s (f i))]
          have h2 :
              ((List.finRange m).map fun j =>
                if (List.finRange m).any (fun i => decide (f i = j)) then
                  (if s j then (1 : F) else 0)
                else 1).prod =
              if (List.finRange m).all (fun j =>
                !((List.finRange m).any (fun i => decide (f i = j))) || s j) then 1 else 0 := by
            rw [← hprod_ite]
            congr 1
            refine List.map_congr_left fun j _ => ?_
            cases (List.finRange m).any (fun i => decide (f i = j)) <;> cases s j <;> rfl
          rw [h2]
          congr 1
          apply propext
          simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
            List.any_eq_false, decide_eq_true_eq, true_implies]
          constructor
          · intro h j
            by_cases hj : ∃ i : Fin m, f i = j
            · obtain ⟨i, rfl⟩ := hj; exact Or.inr (h i)
            · exact Or.inl fun i hi => hj ⟨i, hi⟩
          · intro h i
            rcases h (f i) with hno | hs
            · exact False.elim (hno i rfl)
            · exact hs
        rw [hcongr, sum_allAssignments_prod m (fun j b =>
          (if b then (1 : F) else -1) *
          (if (List.finRange m).any (fun i => decide (f i = j)) then
            (if b then (1 : F) else 0) else 1))]
        have hfac :
            ((List.finRange m).map fun j =>
              (if false = true then (1 : F) else -1) *
                (if (List.finRange m).any (fun i => decide (f i = j)) then
                  (if false = true then (1 : F) else 0) else 1) +
              (if true = true then (1 : F) else -1) *
                (if (List.finRange m).any (fun i => decide (f i = j)) then
                  (if true = true then (1 : F) else 0) else 1)) =
            ((List.finRange m).map fun j =>
              if (List.finRange m).any (fun i => decide (f i = j)) then (1 : F) else 0) := by
          refine List.map_congr_left fun j _ => ?_
          cases (List.finRange m).any (fun i => decide (f i = j)) <;> simp
        rw [hfac]
        exact hprod_ite (List.finRange m) _
      have hfilt : ∀ {α : Type} (xs : List α) (P : α → Bool) (g : α → F),
          (xs.map fun a => (if P a then (1 : F) else 0) * g a).sum =
            ((xs.filter P).map g).sum := by
        intro α xs P g
        induction xs with
        | nil => simp
        | cons a as ih2 =>
            rw [List.map_cons, List.sum_cons, List.filter_cons, ih2]
            cases P a <;> simp
      have heq_f :
          ((allFinFns m m).map fun f =>
            (((allAssignments m).map fun s =>
              ((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
              ((List.finRange m).map fun i => if s (f i) then (1 : F) else 0).prod).sum) *
            ((List.finRange m).map fun i => X (matEntryIdx m i (f i))).prod) =
          ((allFinFns m m).map fun f =>
            (if isSurjBool m f then (1 : F) else 0) *
            ((List.finRange m).map fun i => X (matEntryIdx m i (f i))).prod) :=
        List.map_congr_left fun f _ => by rw [hcoeff f]
      rw [heq_f, hfilt]
      rfl
    -- Combine outer sum over `t`, Ryser inner sum over `s`, and `eval_permPadded_eq_permanentFamily`
    have hmap_ev :
        ((allAssignments w).map fun e =>
          C.evalHom (RingHom.id F) (concatBoolWitness y e)).sum =
        ((allAssignments (n * k)).map fun t =>
          let degVal : F :=
            ∑ i : Fin n, ∑ j : Fin k, (if t (blockIdx k i j) then ((2 ^ j.val : Nat) : F) else 0)
          let ind : F := (lagrangeDegLeIndicator F d (n * p)).eval degVal
          let permVal : F :=
            MvPolynomial.eval (fun i : Fin p => rsDesignSel p n hp.pos i (boolVecToRing t) z)
              (permPadded F p m hm)
          ind * permVal * monPolyEval n k (boolVecToRing t) y).sum := by
      rw [hsplit_all (n * k) m (fun e => C.evalHom (RingHom.id F) (concatBoolWitness y e))]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      have hinner_eq :
          ((allAssignments m).map fun s =>
            C.evalHom (RingHom.id F)
              (concatBoolWitness y fun idx =>
                if h : idx.val < n * k then t ⟨idx.val, h⟩
                else s ⟨idx.val - n * k, by omega⟩)).sum =
          ((allAssignments m).map fun s =>
            let degVal : F :=
              ∑ i : Fin n, ∑ j : Fin k,
                (if t (blockIdx k i j) then ((2 ^ j.val : Nat) : F) else 0)
            let ind : F := (lagrangeDegLeIndicator F d (n * p)).eval degVal
            let rsPt : Fin p → F := fun i => rsDesignSel p n hp.pos i (boolVecToRing t) z
            (ind * monPolyEval n k (boolVecToRing t) y) *
              (((List.finRange m).map fun j => if s j then (1 : F) else -1).prod *
               ((List.finRange m).map fun row =>
                 ((List.finRange m).map fun col =>
                   (if s col then (1 : F) else 0) *
                     rsPt ⟨(matEntryIdx m row col).val,
                       lt_of_lt_of_le (matEntryIdx m row col).isLt hm⟩).sum).prod)).sum := by
        congr 1
        refine List.map_congr_left fun s _ => ?_
        rw [hev_all]
        have ht_pt : ∀ u : Fin (n * k),
            (if h : u.val < n * k then t ⟨u.val, h⟩ else s ⟨u.val - n * k, by omega⟩) = t u :=
          fun u => by simp [u.isLt]
        have hs_pt : ∀ j : Fin m,
            (if h : n * k + j.val < n * k then t ⟨n * k + j.val, h⟩
              else s ⟨n * k + j.val - n * k, by omega⟩) = s j := fun j => by
          have hnot : ¬ (n * k + j.val < n * k) := by omega
          simp [hnot]
        simp only [ht_pt, hs_pt]
      rw [hinner_eq]
      have hmul_sum : ∀ {α : Type} (c : F) (xs : List α) (g : α → F),
          (xs.map fun a => c * g a).sum = c * (xs.map g).sum := by
        intro α c xs g
        induction xs with
        | nil => simp
        | cons x xs ih2 => simp [mul_add, ih2]
      have hperm := eval_permPadded_eq_permanentFamily hm
        (fun i : Fin p => rsDesignSel p n hp.pos i (boolVecToRing t) z)
      have hry := hryser (fun u : Fin (m * m) =>
        rsDesignSel p n hp.pos ⟨u.val, lt_of_lt_of_le u.isLt hm⟩ (boolVecToRing t) z)
      rw [hmul_sum, hry.trans hperm.symm]
      ring
    rw [hmap_ev, hsum_all_eq_univ]
    unfold vnpSuccinctKITruncPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, MvPolynomial.eval_C]
    have hmon_eval : MvPolynomial.eval y
        (monPolyEval n k (boolVecToRing t) (fun i => MvPolynomial.X i)) =
        monPolyEval n k (boolVecToRing t) y := by
      unfold monPolyEval
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [map_add, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_X, boolVecToRing]
      cases t (blockIdx k i j) <;> simp
    rw [hmon_eval]

end PNP.KRST22RSDesignVNPSuccinctKIGenerator
