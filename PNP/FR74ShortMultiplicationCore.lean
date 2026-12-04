/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FR74PresburgerFormulaCore
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Short Bounded Multiplication, Prime-Indexed Grid Encoding, and Semilinear Sharpness

This module implements the core Fischer–Rabin (1974) succinct multiplication construction and
its number-theoretic infrastructure over `(ℕ, +)`:

1. **`O(k)`-Size Asymmetric Bounded Multiplication (`powMultForm k`):**
   Using a single textual occurrence of `powMultForm k` inside `powMultForm (k + 1)` via
   universal-quantifier sharing (`reuseTuple`) and variable shadowing over a fixed pool of
   14 variables (`0..13`), we define `b = 2^{2^k} ∧ x < 2^{2^k} ∧ z = x * y` for **arbitrary**
   `y : ℕ`, with exact semantic correctness (`evalForm_powMultForm`) and exact linear size
   `formSize (powMultForm k) = powMultStepDelta * k + powMultBaseSize`.
2. **Symmetric `multForm k` and Derived `O(k)`-Size Arithmetic Predicates:**
   - `multForm k`: `x < 2^{2^k} ∧ y < 2^{2^k} ∧ z = x * y` (linear size in `k`),
   - `pow22Form k`: `x = 2^{2^k}`,
   - `divModSmallForm k`, `modSmallForm k`, `dividesSmallForm k`: Euclidean division, remainder,
     and divisibility of arbitrary `n : ℕ` by small moduli `0 < d < 2^{2^k}`,
   - `bitAtPowForm k`: positional bit extraction `(n / p) % 2` for `0 < p < 2^{2^k}`,
   - `isPrimeForm k` and `nextPrimeForm k`: primality and consecutive-prime successor below
     `2^{2^k}`.
3. **Elementary Chebyshev Prime Supply & List Chinese Remainder Theorem:**
   Using Mathlib's `Nat.pow_factorization_choose_le` on the central binomial coefficient
   `C(2N, N)` and `Nat.chineseRemainderOfList`, we prove unconditionally that `(M₀, B)` with
   `M₀ = 2^{2^{k+m}}` and `B = 2^{2^{k+m+3}}` contains at least `(2^{2^k})²` primes, enabling
   exact Chinese-Remainder grid indexing for `2^{2^k} × 2^{2^k}` computation histories.
4. **Sharpness / Non-Definability Contrast:**
   We prove unconditionally that `{n² | n : ℕ}` is neither ultimately periodic nor semilinear,
   contrasting the undefinability of unbounded multiplication over semilinear/Presburger unary
   projections with `O(k)`-size bounded multiplication up to `2^{2^k}`.
-/

namespace PNP.FR74Presburger

/-! ## Section 1: Double-Exponential Scale `pow22` -/

/-- Double-exponential scale `pow22 k = 2 ^ (2 ^ k)`. -/
def pow22 (k : Nat) : Nat := 2 ^ (2 ^ k)

/-- Base value `pow22 0 = 2`. -/
@[simp] theorem pow22_zero : pow22 0 = 2 := by
  decide

/-- Squaring recurrence `pow22 (k + 1) = pow22 k * pow22 k`. -/
theorem pow22_succ (k : Nat) : pow22 (k + 1) = pow22 k * pow22 k := by
  simp only [pow22, pow_succ, mul_two, pow_add]

/-- Every `pow22 k` is at least `2`. -/
theorem pow22_ge_two (k : Nat) : 2 ≤ pow22 k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  simpa [pow22] using Nat.pow_le_pow_right (by decide : 0 < 2) h1

/-- Every `pow22 k` is strictly positive. -/
theorem pow22_pos (k : Nat) : 0 < pow22 k :=
  lt_of_lt_of_le (by decide) (pow22_ge_two k)

/-- `pow22` is monotone. -/
theorem pow22_mono {a b : Nat} (h : a ≤ b) : pow22 a ≤ pow22 b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

/-- Single exponential is strictly smaller than `pow22`: `2 ^ n < pow22 n`. -/
theorem two_pow_lt_pow22 (n : Nat) : 2 ^ n < pow22 n :=
  Nat.pow_lt_pow_right (by decide) Nat.lt_two_pow_self

/-- Eighth-power identity `pow22 (a + 3) = (pow22 a) ^ 8`. -/
theorem pow22_add_three (a : Nat) : pow22 (a + 3) = (pow22 a) ^ 8 := by
  simp only [pow22, ← pow_mul]
  congr 1
  rw [pow_add]
  ring_nf

/-! ## Section 2: `O(k)`-Size Asymmetric Multiplication `powMultForm k` -/

/-- Base formula `powMultBase` for `k = 0`: asserts `v₀ = 2 ∧ ((v₁ = 0 ∧ v₃ = 0) ∨ (v₁ = 1 ∧ v₃ = v₂))`. -/
def powMultBase : PreForm :=
  .and (.eq (.var 0) termTwo)
    (.or
      (.and (.eq (.var 1) .zero) (.eq (.var 3) .zero))
      (.and (.eq (.var 1) .one) (.eq (.var 3) (.var 2))))

/-- Inductive step constraints for `powMultForm (k + 1)` over local variables `4..13`.
Variables: `0=B, 1=x, 2=y, 3=z; 4=b, 5=bm1, 6=b2m, 7=q, 8=r, 9=qB, 10=py, 11=qby, 12=ry, 13=yc`. -/
def powMultStepBody : PreForm :=
  bigAnd [
    .eq (.var 13) (.var 2),
    .eq (.add (.var 5) .one) (.var 4),
    .eq (.var 0) (.add (.var 6) (.var 4)),
    .lt (.var 8) (.var 4),
    .eq (.var 1) (.add (.var 9) (.var 8)),
    .eq (.var 3) (.add (.var 11) (.var 12))
  ]

/-- Five-branch universal-quantifier guard multiplexing all 5 recursive calls to `powMultForm k`
through a single textual occurrence of `powMultForm k`. -/
def powMultStepGuards : List PreForm := [
  bigAnd [.eq (.var 0) (.var 4), .eq (.var 1) (.var 5),
    .eq (.var 2) (.var 4), .eq (.var 3) (.var 6)],
  bigAnd [.eq (.var 0) (.var 4), .eq (.var 1) (.var 7),
    .eq (.var 2) (.var 4), .eq (.var 3) (.var 9)],
  bigAnd [.eq (.var 0) (.var 4), .eq (.var 1) (.var 5),
    .eq (.var 2) (.var 13), .eq (.var 3) (.var 10)],
  bigAnd [.eq (.var 0) (.var 4), .eq (.var 1) (.var 7),
    .eq (.var 2) (.add (.var 10) (.var 13)), .eq (.var 3) (.var 11)],
  bigAnd [.eq (.var 0) (.var 4), .eq (.var 1) (.var 8),
    .eq (.var 2) (.var 13), .eq (.var 3) (.var 12)]
]

/-- Single inductive step wrapper placing `φ` at the unique rightmost leaf. -/
def powMultStepWrap (φ : PreForm) : PreForm :=
  exList [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
    (.and powMultStepBody (reuseTuple [0, 1, 2, 3] powMultStepGuards φ))

/-- Fischer–Rabin `O(k)`-size bounded multiplication predicate `powMultForm k`:
free variables `{0, 1, 2, 3}`, holding iff `ρ 0 = 2^{2^k} ∧ ρ 1 < 2^{2^k} ∧ ρ 3 = ρ 1 * ρ 2`
for arbitrary `ρ 2 : ℕ`. -/
def powMultForm : Nat → PreForm
  | 0 => powMultBase
  | k + 1 => powMultStepWrap (powMultForm k)

/-- Exact size increment per recursive step of `powMultForm`. -/
def powMultStepDelta : Nat :=
  ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13].map (fun v => 1 + natBitLen v)).sum +
  1 + formSize powMultStepBody +
  ([0, 1, 2, 3].map (fun v => 1 + natBitLen v)).sum +
  1 + formSize (bigOr powMultStepGuards)

/-- Exact size of `powMultForm 0`. -/
def powMultBaseSize : Nat := formSize powMultBase

private theorem formSize_exList (vs : List Nat) (φ : PreForm) :
    formSize (exList vs φ) = (vs.map (fun v => 1 + natBitLen v)).sum + formSize φ := by
  induction vs with
  | nil => simp [exList]
  | cons v vs ih =>
    simp only [exList, formSize, List.map_cons, List.sum_cons, ih]
    omega

/-- Exact linear AST/bit-length size of `powMultForm k` (NOT `O(2^k)`!). -/
theorem formSize_powMultForm (k : Nat) :
    formSize (powMultForm k) = powMultStepDelta * k + powMultBaseSize := by
  induction k with
  | zero => simp [powMultForm, powMultBaseSize]
  | succ k ih =>
    simp only [powMultForm, powMultStepWrap, formSize_exList, formSize, formSize_reuseTuple] at ih ⊢
    rw [ih, Nat.mul_succ]
    unfold powMultStepDelta
    omega

/-- Constant prefix emitted by `encodeForm (powMultForm (k + 1))` before `encodeForm (powMultForm k)`. -/
def powMultStepPrefix : List Bool :=
  ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
  [false, true, true] ++ encodeForm powMultStepBody ++
  ([0, 1, 2, 3].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
  [true, false, true] ++ encodeForm (bigOr powMultStepGuards)

private theorem encodeForm_exList (vs : List Nat) (φ : PreForm) :
    encodeForm (exList vs φ) =
      (vs.flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++ encodeForm φ := by
  induction vs with
  | nil => simp [exList]
  | cons v vs ih =>
    simp [exList, encodeForm, ih, List.append_assoc]

private theorem encodeForm_allList (vs : List Nat) (φ : PreForm) :
    encodeForm (allList vs φ) =
      (vs.flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++ encodeForm φ := by
  induction vs with
  | nil => simp [allList]
  | cons v vs ih =>
    simp [allList, encodeForm, ih, List.append_assoc]

/-- Exact prefix-homomorphism law for `powMultForm (k + 1)`. -/
theorem encodeForm_powMultForm_succ (k : Nat) :
    encodeForm (powMultForm (k + 1)) = powMultStepPrefix ++ encodeForm (powMultForm k) := by
  simp [powMultForm, powMultStepWrap, reuseTuple, powMultStepPrefix,
    encodeForm_exList, encodeForm_allList, encodeForm, List.append_assoc]

/-- Helper updating four environment slots `0, 1, 2, 3` sequentially. -/
private def set4 (ρ : Nat → Nat) (a0 a1 a2 a3 : Nat) : Nat → Nat :=
  envUpdate (envUpdate (envUpdate (envUpdate ρ 0 a0) 1 a1) 2 a2) 3 a3

private theorem evalForm_allList4 (φ : PreForm) (ρ : Nat → Nat) :
    evalForm (allList [0, 1, 2, 3] φ) ρ ↔
      ∀ a0 a1 a2 a3, evalForm φ (set4 ρ a0 a1 a2 a3) := by
  simp [allList, evalForm, set4]

/-- Unconditional exact semantic correctness of `powMultForm k` for ALL `k : ℕ` and ALL `ρ`. -/
theorem evalForm_powMultForm (k : Nat) (ρ : Nat → Nat) :
    evalForm (powMultForm k) ρ ↔
      ρ 0 = pow22 k ∧ ρ 1 < pow22 k ∧ ρ 3 = ρ 1 * ρ 2 := by
  induction k generalizing ρ with
  | zero =>
    simp only [powMultForm, powMultBase, evalForm, evalTerm, termTwo, pow22_zero]
    constructor
    · rintro ⟨h0, ⟨h1, h3⟩ | ⟨h1, h3⟩⟩
      · exact ⟨h0, by omega, by simp [h1, h3]⟩
      · exact ⟨h0, by omega, by simp [h1, h3]⟩
    · rintro ⟨h0, h1, h3⟩
      refine ⟨h0, ?_⟩
      have hcases : ρ 1 = 0 ∨ ρ 1 = 1 := by omega
      rcases hcases with h | h
      · exact Or.inl ⟨h, by simp [h] at h3; exact h3⟩
      · exact Or.inr ⟨h, by simp [h] at h3; exact h3⟩
  | succ k ih =>
    simp only [powMultForm, powMultStepWrap, exList, evalForm]
    constructor
    · rintro ⟨v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, hbody, hreuse⟩
      let ρ' := envUpdate (envUpdate (envUpdate (envUpdate (envUpdate
        (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate ρ 4 v4) 5 v5) 6 v6)
          7 v7) 8 v8) 9 v9) 10 v10) 11 v11) 12 v12) 13 v13
      have hbody' : evalForm powMultStepBody ρ' := hbody
      have hreuse' : evalForm (reuseTuple [0, 1, 2, 3] powMultStepGuards (powMultForm k)) ρ' := hreuse
      simp only [powMultStepBody, bigAnd, evalForm, evalTerm, ρ', envUpdate] at hbody'
      norm_num at hbody'
      rcases hbody' with ⟨hyc, hbm1, hB, hrlt, hx, hz⟩
      rw [reuseTuple, evalForm_allList4] at hreuse'
      have hcall : ∀ a0 a1 a2 a3,
          ((a0 = v4 ∧ a1 = v5 ∧ a2 = v4 ∧ a3 = v6) ∨
           (a0 = v4 ∧ a1 = v7 ∧ a2 = v4 ∧ a3 = v9) ∨
           (a0 = v4 ∧ a1 = v5 ∧ a2 = v13 ∧ a3 = v10) ∨
           (a0 = v4 ∧ a1 = v7 ∧ a2 = v10 + v13 ∧ a3 = v11) ∨
           (a0 = v4 ∧ a1 = v8 ∧ a2 = v13 ∧ a3 = v12)) →
          a0 = pow22 k ∧ a1 < pow22 k ∧ a3 = a1 * a2 := by
        intro a0 a1 a2 a3 hguard
        have hinst := hreuse' a0 a1 a2 a3
        simp only [evalForm] at hinst
        have hok : evalForm (bigOr powMultStepGuards) (set4 ρ' a0 a1 a2 a3) := by
          simp only [powMultStepGuards, bigOr, bigAnd, evalForm, evalTerm, set4, ρ', envUpdate]
          norm_num
          exact hguard
        have hpm := (ih (set4 ρ' a0 a1 a2 a3)).mp (hinst hok)
        simp only [set4, envUpdate] at hpm
        norm_num at hpm
        exact hpm
      have hc1 := hcall v4 v5 v4 v6 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      have hc2 := hcall v4 v7 v4 v9 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      have hc3 := hcall v4 v5 v13 v10 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      have hc4 := hcall v4 v7 (v10 + v13) v11 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
      have hc5 := hcall v4 v8 v13 v12 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))
      have hB_eq : ρ 0 = pow22 (k + 1) := by
        rw [pow22_succ, hB, hc1.2.2, ← hc1.1]
        have : v5 * v4 + v4 = (v5 + 1) * v4 := by ring
        rw [this, hbm1]
      have hx_lt : ρ 1 < pow22 (k + 1) := by
        rw [pow22_succ, hx, hc2.2.2, hc1.1]
        have hq : v7 + 1 ≤ pow22 k := hc2.2.1
        have hmul : v7 * pow22 k + v8 < (v7 + 1) * pow22 k := by
          have : (v7 + 1) * pow22 k = v7 * pow22 k + pow22 k := by ring
          omega
        exact lt_of_lt_of_le hmul (Nat.mul_le_mul_right (pow22 k) hq)
      have hz_eq : ρ 3 = ρ 1 * ρ 2 := by
        have hpy : v10 + v13 = v4 * ρ 2 := by
          rw [hc3.2.2, hyc]
          have : v5 * ρ 2 + ρ 2 = (v5 + 1) * ρ 2 := by ring
          rw [this, hbm1]
        rw [hz, hc4.2.2, hc5.2.2, hpy, hyc, hx, hc2.2.2]
        ring
      exact ⟨hB_eq, hx_lt, hz_eq⟩
    · rintro ⟨hB, hxlt, hz⟩
      let bk := pow22 k
      have hbk_pos : 0 < bk := pow22_pos k
      have hbk_ge : 1 ≤ bk := hbk_pos
      let v4 := bk
      let v5 := bk - 1
      let v6 := (bk - 1) * bk
      let v7 := ρ 1 / bk
      let v8 := ρ 1 % bk
      let v9 := v7 * bk
      let v10 := (bk - 1) * ρ 2
      let v11 := v7 * (v10 + ρ 2)
      let v12 := v8 * ρ 2
      let v13 := ρ 2
      refine ⟨v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, ?_, ?_⟩
      · simp only [powMultStepBody, bigAnd, evalForm, evalTerm, envUpdate]
        norm_num
        refine ⟨rfl, by omega, ?_, Nat.mod_lt _ hbk_pos, ?_, ?_⟩
        · rw [hB, pow22_succ]
          change bk * bk = (bk - 1) * bk + bk
          have : (bk - 1) * bk + bk = (bk - 1 + 1) * bk := by ring
          rw [this, Nat.sub_add_cancel hbk_ge]
        · change ρ 1 = (ρ 1 / bk) * bk + ρ 1 % bk
          have hdm := Nat.div_add_mod (ρ 1) bk
          linarith [Nat.mul_comm bk (ρ 1 / bk)]
        · rw [hz]
          have hpy : v10 + ρ 2 = bk * ρ 2 := by
            change (bk - 1) * ρ 2 + ρ 2 = bk * ρ 2
            have : (bk - 1) * ρ 2 + ρ 2 = (bk - 1 + 1) * ρ 2 := by ring
            rw [this, Nat.sub_add_cancel hbk_ge]
          have hdm : ρ 1 = v7 * bk + v8 := by
            change ρ 1 = (ρ 1 / bk) * bk + ρ 1 % bk
            have := Nat.div_add_mod (ρ 1) bk
            linarith [Nat.mul_comm bk (ρ 1 / bk)]
          calc
            ρ 1 * ρ 2 = (v7 * bk + v8) * ρ 2 := by rw [hdm]
            _ = v7 * (bk * ρ 2) + v8 * ρ 2 := by ring
            _ = v7 * (v10 + ρ 2) + v8 * ρ 2 := by rw [hpy]
      · rw [reuseTuple, evalForm_allList4]
        intro a0 a1 a2 a3
        simp only [evalForm]
        intro hguard
        simp only [powMultStepGuards, bigOr, bigAnd, evalForm, evalTerm, set4, envUpdate] at hguard
        norm_num at hguard
        rw [ih]
        simp only [set4, envUpdate]
        norm_num
        have hqlt : v7 < bk := by
          have : ρ 1 < bk * bk := by simpa [bk, pow22_succ] using hxlt
          exact Nat.div_lt_of_lt_mul this
        have hrlt : v8 < bk := Nat.mod_lt _ hbk_pos
        rcases hguard with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, by omega, rfl⟩
        · exact ⟨rfl, hqlt, rfl⟩
        · exact ⟨rfl, by omega, rfl⟩
        · exact ⟨rfl, hqlt, rfl⟩
        · exact ⟨rfl, hrlt, rfl⟩

/-! ## Section 3: Symmetric `multForm k` and Derived `O(k)`-Size Predicates -/

/-- Symmetric Fischer–Rabin `O(k)`-size bounded multiplication formula `multForm k`:
free variables `{0, 1, 2}`, holding iff `ρ 0 < 2^{2^k} ∧ ρ 1 < 2^{2^k} ∧ ρ 2 = ρ 0 * ρ 1`. -/
def multForm (k : Nat) : PreForm :=
  exList [4, 5, 6, 7]
    (.and
      (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1), .eq (.var 6) (.var 2),
        .lt (.var 4) (.var 7), .lt (.var 5) (.var 7)])
      (allList [0, 1, 2, 3]
        (.imp (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
          .eq (.var 2) (.var 5), .eq (.var 3) (.var 6)])
          (powMultForm k))))

/-- Exact semantic correctness of `multForm k` for all `k : ℕ`. -/
theorem evalForm_multForm (k : Nat) (ρ : Nat → Nat) :
    evalForm (multForm k) ρ ↔
      ρ 0 < pow22 k ∧ ρ 1 < pow22 k ∧ ρ 2 = ρ 0 * ρ 1 := by
  simp only [multForm, exList, evalForm]
  constructor
  · rintro ⟨v4, v5, v6, v7, hcond, hall⟩
    simp only [bigAnd, evalForm, evalTerm, envUpdate] at hcond
    norm_num at hcond
    rcases hcond with ⟨rfl, rfl, rfl, hlt0, hlt1⟩
    rw [evalForm_allList4] at hall
    have hinst := hall v7 (ρ 0) (ρ 1) (ρ 2)
    simp only [evalForm] at hinst
    have hpre : evalForm (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
        .eq (.var 2) (.var 5), .eq (.var 3) (.var 6)])
        (set4 (envUpdate (envUpdate (envUpdate (envUpdate ρ 4 (ρ 0)) 5 (ρ 1)) 6 (ρ 2)) 7 v7)
          v7 (ρ 0) (ρ 1) (ρ 2)) := by
      simp [bigAnd, evalForm, evalTerm, set4, envUpdate]
    have hpm := (evalForm_powMultForm k _).mp (hinst hpre)
    simp only [set4, envUpdate] at hpm
    norm_num at hpm
    rcases hpm with ⟨rfl, h0lt, hmul⟩
    exact ⟨h0lt, hlt1, hmul⟩
  · rintro ⟨h0lt, h1lt, hmul⟩
    refine ⟨ρ 0, ρ 1, ρ 2, pow22 k, ?_, ?_⟩
    · simp only [bigAnd, evalForm, evalTerm, envUpdate]
      norm_num
      exact ⟨h0lt, h1lt⟩
    · rw [evalForm_allList4]
      intro a0 a1 a2 a3
      simp only [evalForm]
      intro hpre
      simp only [bigAnd, evalForm, evalTerm, set4, envUpdate] at hpre
      norm_num at hpre
      rcases hpre with ⟨rfl, rfl, rfl, rfl⟩
      rw [evalForm_powMultForm]
      simp only [set4, envUpdate]
      norm_num
      exact ⟨h0lt, hmul⟩

/-- Unconditional linear size bound on `multForm k`: `powMultStepDelta * k + C`. -/
theorem formSize_multForm (k : Nat) :
    formSize (multForm k) =
      powMultStepDelta * k +
        (([4, 5, 6, 7].map (fun v => 1 + natBitLen v)).sum +
         1 + formSize (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1),
           .eq (.var 6) (.var 2), .lt (.var 4) (.var 7), .lt (.var 5) (.var 7)]) +
         ([0, 1, 2, 3].map (fun v => 1 + natBitLen v)).sum +
         1 + formSize (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
           .eq (.var 2) (.var 5), .eq (.var 3) (.var 6)]) +
         powMultBaseSize) := by
  have h1 : formSize (allList [0, 1, 2, 3]
      (.imp (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
        .eq (.var 2) (.var 5), .eq (.var 3) (.var 6)]) (powMultForm k))) =
      ([0, 1, 2, 3].map (fun v => 1 + natBitLen v)).sum +
      1 + formSize (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
        .eq (.var 2) (.var 5), .eq (.var 3) (.var 6)]) + formSize (powMultForm k) := by
    simp only [allList, formSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  simp only [multForm, formSize_exList, formSize, h1, formSize_powMultForm]
  omega

/-- `O(k)`-size Presburger predicate asserting `ρ 0 = 2^{2^k}`. -/
def pow22Form (k : Nat) : PreForm :=
  exList [1, 2, 3]
    (.and (bigAnd [.eq (.var 1) .zero, .eq (.var 2) .zero, .eq (.var 3) .zero])
      (powMultForm k))

/-- Exact semantics of `pow22Form k`: holds iff `ρ 0 = 2^{2^k}`. -/
theorem evalForm_pow22Form (k : Nat) (ρ : Nat → Nat) :
    evalForm (pow22Form k) ρ ↔ ρ 0 = pow22 k := by
  simp only [pow22Form, exList, evalForm]
  constructor
  · rintro ⟨v1, v2, v3, hcond, hpm⟩
    have h := (evalForm_powMultForm k _).mp hpm
    simp only [envUpdate] at h
    norm_num at h
    exact h.1
  · intro h0
    refine ⟨0, 0, 0, ?_, ?_⟩
    · simp [bigAnd, evalForm, evalTerm, envUpdate]
    · rw [evalForm_powMultForm]
      simp only [envUpdate]
      norm_num
      exact ⟨h0, pow22_pos k⟩

/-- Prefix emitted by `encodeForm (pow22Form k)` before `encodeForm (powMultForm k)`. -/
def pow22FormPrefix : List Bool :=
  ([1, 2, 3].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
  [false, true, true] ++
  encodeForm (bigAnd [.eq (.var 1) .zero, .eq (.var 2) .zero, .eq (.var 3) .zero])

/-- Prefix-homomorphism law for `pow22Form k`. -/
theorem encodeForm_pow22Form (k : Nat) :
    encodeForm (pow22Form k) = pow22FormPrefix ++ encodeForm (powMultForm k) := by
  simp [pow22Form, pow22FormPrefix, encodeForm_exList, encodeForm, List.append_assoc]

/-- `O(k)`-size Euclidean division/remainder predicate `divModSmallForm k`:
free variables `{0 (n), 1 (d), 2 (q), 3 (r)}`, holding iff
`0 < d ∧ d < 2^{2^k} ∧ r < d ∧ n = d * q + r`. -/
def divModSmallForm (k : Nat) : PreForm :=
  exList [4, 5, 6, 7, 8, 9]
    (.and
      (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1),
        .eq (.var 6) (.var 2), .eq (.var 7) (.var 3),
        .lt .zero (.var 5), .lt (.var 7) (.var 5),
        .eq (.var 4) (.add (.var 9) (.var 7))])
      (allList [0, 1, 2, 3]
        (.imp (bigAnd [.eq (.var 0) (.var 8), .eq (.var 1) (.var 5),
          .eq (.var 2) (.var 6), .eq (.var 3) (.var 9)])
          (powMultForm k))))

/-- Exact semantics of `divModSmallForm k`. -/
theorem evalForm_divModSmallForm (k : Nat) (ρ : Nat → Nat) :
    evalForm (divModSmallForm k) ρ ↔
      0 < ρ 1 ∧ ρ 1 < pow22 k ∧ ρ 3 < ρ 1 ∧ ρ 0 = ρ 1 * ρ 2 + ρ 3 := by
  simp only [divModSmallForm, exList, evalForm]
  constructor
  · rintro ⟨v4, v5, v6, v7, v8, v9, hcond, hall⟩
    simp only [bigAnd, evalForm, evalTerm, envUpdate] at hcond
    norm_num at hcond
    rcases hcond with ⟨rfl, rfl, rfl, rfl, hdpos, hrlt, hsum⟩
    rw [evalForm_allList4] at hall
    have hinst := hall v8 (ρ 1) (ρ 2) v9
    simp only [evalForm] at hinst
    have hpre : evalForm (bigAnd [.eq (.var 0) (.var 8), .eq (.var 1) (.var 5),
        .eq (.var 2) (.var 6), .eq (.var 3) (.var 9)])
        (set4 (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate ρ 4 (ρ 0))
          5 (ρ 1)) 6 (ρ 2)) 7 (ρ 3)) 8 v8) 9 v9) v8 (ρ 1) (ρ 2) v9) := by
      simp [bigAnd, evalForm, evalTerm, set4, envUpdate]
    have hpm := (evalForm_powMultForm k _).mp (hinst hpre)
    simp only [set4, envUpdate] at hpm
    norm_num at hpm
    rcases hpm with ⟨_, hdlt, hmul⟩
    exact ⟨hdpos, hdlt, hrlt, by rw [hsum, hmul]⟩
  · rintro ⟨hdpos, hdlt, hrlt, hsum⟩
    refine ⟨ρ 0, ρ 1, ρ 2, ρ 3, pow22 k, ρ 1 * ρ 2, ?_, ?_⟩
    · simp only [bigAnd, evalForm, evalTerm, envUpdate]
      norm_num
      exact ⟨hdpos, hrlt, hsum⟩
    · rw [evalForm_allList4]
      intro a0 a1 a2 a3
      simp only [evalForm]
      intro hpre
      simp only [bigAnd, evalForm, evalTerm, set4, envUpdate] at hpre
      norm_num at hpre
      rcases hpre with ⟨rfl, rfl, rfl, rfl⟩
      rw [evalForm_powMultForm]
      simp only [set4, envUpdate]
      norm_num
      exact hdlt

/-- `O(k)`-size remainder predicate `modSmallForm k`:
free variables `{0 (n), 1 (d), 2 (r)}`, holding iff `0 < d ∧ d < 2^{2^k} ∧ r = n % d`. -/
def modSmallForm (k : Nat) : PreForm :=
  exList [4, 5, 6, 7, 8, 9]
    (.and
      (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1), .eq (.var 6) (.var 2),
        .lt .zero (.var 5), .lt (.var 6) (.var 5),
        .eq (.var 4) (.add (.var 9) (.var 6))])
      (allList [0, 1, 2, 3]
        (.imp (bigAnd [.eq (.var 0) (.var 8), .eq (.var 1) (.var 5),
          .eq (.var 2) (.var 7), .eq (.var 3) (.var 9)])
          (powMultForm k))))

/-- Exact semantics of `modSmallForm k`: `0 < d ∧ d < 2^{2^k} ∧ r = n % d`. -/
theorem evalForm_modSmallForm (k : Nat) (ρ : Nat → Nat) :
    evalForm (modSmallForm k) ρ ↔
      0 < ρ 1 ∧ ρ 1 < pow22 k ∧ ρ 2 = ρ 0 % ρ 1 := by
  simp only [modSmallForm, exList, evalForm]
  constructor
  · rintro ⟨v4, v5, v6, v7, v8, v9, hcond, hall⟩
    simp only [bigAnd, evalForm, evalTerm, envUpdate] at hcond
    norm_num at hcond
    rcases hcond with ⟨rfl, rfl, rfl, hdpos, hrlt, hsum⟩
    rw [evalForm_allList4] at hall
    have hinst := hall v8 (ρ 1) v7 v9
    simp only [evalForm] at hinst
    have hpre : evalForm (bigAnd [.eq (.var 0) (.var 8), .eq (.var 1) (.var 5),
        .eq (.var 2) (.var 7), .eq (.var 3) (.var 9)])
        (set4 (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate ρ 4 (ρ 0))
          5 (ρ 1)) 6 (ρ 2)) 7 v7) 8 v8) 9 v9) v8 (ρ 1) v7 v9) := by
      simp [bigAnd, evalForm, evalTerm, set4, envUpdate]
    have hpm := (evalForm_powMultForm k _).mp (hinst hpre)
    simp only [set4, envUpdate] at hpm
    norm_num at hpm
    rcases hpm with ⟨_, hdlt, hmul⟩
    have hmod : ρ 0 % ρ 1 = ρ 2 := by
      rw [hsum, hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    exact ⟨hdpos, hdlt, hmod.symm⟩
  · rintro ⟨hdpos, hdlt, hmod⟩
    refine ⟨ρ 0, ρ 1, ρ 2, ρ 0 / ρ 1, pow22 k, ρ 1 * (ρ 0 / ρ 1), ?_, ?_⟩
    · simp only [bigAnd, evalForm, evalTerm, envUpdate]
      norm_num
      refine ⟨hdpos, ?_, ?_⟩
      · rw [hmod]; exact Nat.mod_lt _ hdpos
      · rw [hmod]; exact (Nat.div_add_mod (ρ 0) (ρ 1)).symm
    · rw [evalForm_allList4]
      intro a0 a1 a2 a3
      simp only [evalForm]
      intro hpre
      simp only [bigAnd, evalForm, evalTerm, set4, envUpdate] at hpre
      norm_num at hpre
      rcases hpre with ⟨rfl, rfl, rfl, rfl⟩
      rw [evalForm_powMultForm]
      simp only [set4, envUpdate]
      norm_num
      exact hdlt

/-- Constant prefix emitted by `encodeForm (modSmallForm k)` before `encodeForm (powMultForm k)`. -/
def modSmallFormPrefix : List Bool :=
  ([4, 5, 6, 7, 8, 9].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
  [false, true, true] ++
  encodeForm (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1), .eq (.var 6) (.var 2),
    .lt .zero (.var 5), .lt (.var 6) (.var 5),
    .eq (.var 4) (.add (.var 9) (.var 6))]) ++
  ([0, 1, 2, 3].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
  [true, false, true] ++
  encodeForm (bigAnd [.eq (.var 0) (.var 8), .eq (.var 1) (.var 5),
    .eq (.var 2) (.var 7), .eq (.var 3) (.var 9)])

/-- Exact prefix-homomorphism law for `modSmallForm k`. -/
theorem encodeForm_modSmallForm (k : Nat) :
    encodeForm (modSmallForm k) = modSmallFormPrefix ++ encodeForm (powMultForm k) := by
  simp [modSmallForm, modSmallFormPrefix, encodeForm_exList, encodeForm_allList,
    encodeForm, List.append_assoc]

/-- `O(k)`-size divisibility predicate `dividesSmallForm k`:
free variables `{0 (d), 1 (n)}`, holding iff `0 < d ∧ d < 2^{2^k} ∧ d ∣ n`. -/
def dividesSmallForm (k : Nat) : PreForm :=
  exList [4, 5, 6, 7]
    (.and
      (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1), .lt .zero (.var 4)])
      (allList [0, 1, 2, 3]
        (.imp (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
          .eq (.var 2) (.var 6), .eq (.var 3) (.var 5)])
          (powMultForm k))))

/-- Exact semantics of `dividesSmallForm k`. -/
theorem evalForm_dividesSmallForm (k : Nat) (ρ : Nat → Nat) :
    evalForm (dividesSmallForm k) ρ ↔
      0 < ρ 0 ∧ ρ 0 < pow22 k ∧ ρ 0 ∣ ρ 1 := by
  simp only [dividesSmallForm, exList, evalForm]
  constructor
  · rintro ⟨v4, v5, v6, v7, hcond, hall⟩
    simp only [bigAnd, evalForm, evalTerm, envUpdate] at hcond
    norm_num at hcond
    rcases hcond with ⟨rfl, rfl, hdpos⟩
    rw [evalForm_allList4] at hall
    have hinst := hall v7 (ρ 0) v6 (ρ 1)
    simp only [evalForm] at hinst
    have hpre : evalForm (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
        .eq (.var 2) (.var 6), .eq (.var 3) (.var 5)])
        (set4 (envUpdate (envUpdate (envUpdate (envUpdate ρ 4 (ρ 0)) 5 (ρ 1)) 6 v6) 7 v7)
          v7 (ρ 0) v6 (ρ 1)) := by
      simp [bigAnd, evalForm, evalTerm, set4, envUpdate]
    have hpm := (evalForm_powMultForm k _).mp (hinst hpre)
    simp only [set4, envUpdate] at hpm
    norm_num at hpm
    rcases hpm with ⟨_, hdlt, hmul⟩
    exact ⟨hdpos, hdlt, ⟨v6, hmul⟩⟩
  · rintro ⟨hdpos, hdlt, ⟨q, hmul⟩⟩
    refine ⟨ρ 0, ρ 1, q, pow22 k, ?_, ?_⟩
    · simp only [bigAnd, evalForm, evalTerm, envUpdate]
      norm_num
      exact hdpos
    · rw [evalForm_allList4]
      intro a0 a1 a2 a3
      simp only [evalForm]
      intro hpre
      simp only [bigAnd, evalForm, evalTerm, set4, envUpdate] at hpre
      norm_num at hpre
      rcases hpre with ⟨rfl, rfl, rfl, rfl⟩
      rw [evalForm_powMultForm]
      simp only [set4, envUpdate]
      norm_num
      exact ⟨hdlt, hmul⟩

/-- Constant prefix emitted by `encodeForm (dividesSmallForm k)` before `encodeForm (powMultForm k)`. -/
def dividesSmallFormPrefix : List Bool :=
  ([4, 5, 6, 7].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
  [false, true, true] ++
  encodeForm (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1), .lt .zero (.var 4)]) ++
  ([0, 1, 2, 3].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
  [true, false, true] ++
  encodeForm (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
    .eq (.var 2) (.var 6), .eq (.var 3) (.var 5)])

/-- Exact prefix-homomorphism law for `dividesSmallForm k`. -/
theorem encodeForm_dividesSmallForm (k : Nat) :
    encodeForm (dividesSmallForm k) = dividesSmallFormPrefix ++ encodeForm (powMultForm k) := by
  simp [dividesSmallForm, dividesSmallFormPrefix, encodeForm_exList, encodeForm_allList,
    encodeForm, List.append_assoc]

/-- `O(k)`-size positional bit-extraction predicate `bitAtPowForm k`:
free variables `{0 (n), 1 (p), 2 (bit)}`, holding iff
`0 < p ∧ p < 2^{2^k} ∧ bit = (n / p) % 2`. -/
def bitAtPowForm (k : Nat) : PreForm :=
  exList [10, 11, 12, 13, 14, 15]
    (.and
      (bigAnd [.eq (.var 10) (.var 0), .eq (.var 11) (.var 1), .eq (.var 12) (.var 2),
        .lt (.var 12) termTwo,
        .eq (.var 13) (.add (.add (.var 15) (.var 15)) (.var 12))])
      (allList [0, 1, 2, 3]
        (.imp (bigAnd [.eq (.var 0) (.var 10), .eq (.var 1) (.var 11),
          .eq (.var 2) (.var 13), .eq (.var 3) (.var 14)])
          (divModSmallForm k))))

/-- Exact semantics of `bitAtPowForm k`: extracts bit `(n / p) % 2` for `0 < p < 2^{2^k}`. -/
theorem evalForm_bitAtPowForm (k : Nat) (ρ : Nat → Nat) :
    evalForm (bitAtPowForm k) ρ ↔
      0 < ρ 1 ∧ ρ 1 < pow22 k ∧ ρ 2 = (ρ 0 / ρ 1) % 2 := by
  simp only [bitAtPowForm, exList, evalForm]
  constructor
  · rintro ⟨v10, v11, v12, v13, v14, v15, hcond, hall⟩
    simp only [bigAnd, evalForm, evalTerm, termTwo, envUpdate] at hcond
    norm_num at hcond
    rcases hcond with ⟨rfl, rfl, rfl, hbitlt, hq2⟩
    rw [evalForm_allList4] at hall
    have hinst := hall (ρ 0) (ρ 1) v13 v14
    simp only [evalForm] at hinst
    have hpre : evalForm (bigAnd [.eq (.var 0) (.var 10), .eq (.var 1) (.var 11),
        .eq (.var 2) (.var 13), .eq (.var 3) (.var 14)])
        (set4 (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate ρ 10 (ρ 0))
          11 (ρ 1)) 12 (ρ 2)) 13 v13) 14 v14) 15 v15) (ρ 0) (ρ 1) v13 v14) := by
      simp [bigAnd, evalForm, evalTerm, set4, envUpdate]
    have hdm := (evalForm_divModSmallForm k _).mp (hinst hpre)
    simp only [set4, envUpdate] at hdm
    norm_num at hdm
    rcases hdm with ⟨hppos, hplt, hrlt, hsum⟩
    have hq : ρ 0 / ρ 1 = v13 := by
      rw [hsum, Nat.mul_add_div hppos, Nat.div_eq_of_lt hrlt, add_zero]
    exact ⟨hppos, hplt, by omega⟩
  · rintro ⟨hppos, hplt, hbit⟩
    refine ⟨ρ 0, ρ 1, ρ 2, ρ 0 / ρ 1, ρ 0 % ρ 1, (ρ 0 / ρ 1) / 2, ?_, ?_⟩
    · simp only [bigAnd, evalForm, evalTerm, termTwo, envUpdate]
      norm_num
      exact ⟨by omega, by omega⟩
    · rw [evalForm_allList4]
      intro a0 a1 a2 a3
      simp only [evalForm]
      intro hpre
      simp only [bigAnd, evalForm, evalTerm, set4, envUpdate] at hpre
      norm_num at hpre
      rcases hpre with ⟨rfl, rfl, rfl, rfl⟩
      rw [evalForm_divModSmallForm]
      simp only [set4, envUpdate]
      norm_num
      exact ⟨hppos, hplt, Nat.mod_lt _ hppos, (Nat.div_add_mod (ρ 0) (ρ 1)).symm⟩

/-- `O(k)`-size primality predicate `isPrimeForm k`:
free variable `{0 (p)}`, holding iff `p < 2^{2^k} ∧ Nat.Prime p`. -/
def isPrimeForm (k : Nat) : PreForm :=
  .and
    (.and (.lt .one (.var 0))
      (exList [4, 5]
        (.and (.eq (.var 4) (.var 0))
          (allList [0, 1, 2, 3]
            (.imp (bigAnd [.eq (.var 0) (.var 5), .eq (.var 1) (.var 4),
              .eq (.var 2) .zero, .eq (.var 3) .zero])
              (powMultForm k))))))
    (.ex 4 (.and (.eq (.var 4) (.var 0))
      (.all 5 (.imp (.and (.lt .one (.var 5)) (.lt (.var 5) (.var 4)))
        (.not (allList [0, 1]
          (.imp (.and (.eq (.var 0) (.var 5)) (.eq (.var 1) (.var 4)))
            (dividesSmallForm k))))))))

/-- Exact semantics of `isPrimeForm k`: holds iff `ρ 0 < 2^{2^k} ∧ Nat.Prime (ρ 0)`. -/
theorem evalForm_isPrimeForm (k : Nat) (ρ : Nat → Nat) :
    evalForm (isPrimeForm k) ρ ↔ ρ 0 < pow22 k ∧ Nat.Prime (ρ 0) := by
  simp only [isPrimeForm, exList, evalForm, evalTerm]
  constructor
  · rintro ⟨⟨h1lt, v4, v5, hv4, hall1⟩, v4', hv4', hall2⟩
    simp only [envUpdate] at hv4 hv4'
    norm_num at hv4 hv4'
    subst hv4 hv4'
    rw [evalForm_allList4] at hall1
    have hinst := hall1 v5 (ρ 0) 0 0
    simp only [evalForm] at hinst
    have hpre : evalForm (bigAnd [.eq (.var 0) (.var 5), .eq (.var 1) (.var 4),
        .eq (.var 2) .zero, .eq (.var 3) .zero])
        (set4 (envUpdate (envUpdate ρ 4 (ρ 0)) 5 v5) v5 (ρ 0) 0 0) := by
      simp [bigAnd, evalForm, evalTerm, set4, envUpdate]
    have hpm := (evalForm_powMultForm k _).mp (hinst hpre)
    simp only [set4, envUpdate] at hpm
    norm_num at hpm
    have hplt : ρ 0 < pow22 k := hpm.2
    refine ⟨hplt, (Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩)⟩
    intro d hd2 hdlt hdvd
    have hno := hall2 d
    simp only [envUpdate] at hno
    norm_num at hno
    have hnot := hno (by omega) hdlt
    apply hnot
    intro a0 a1
    simp only [allList, evalForm, evalTerm, envUpdate]
    norm_num
    intro ha0 ha1
    subst ha0 ha1
    rw [evalForm_dividesSmallForm]
    simp only [envUpdate]
    norm_num
    exact ⟨by omega, lt_trans hdlt hplt, hdvd⟩
  · rintro ⟨hplt, hprime⟩
    refine ⟨⟨hprime.one_lt, ρ 0, pow22 k, by simp, ?_⟩, ρ 0, by simp, ?_⟩
    · rw [evalForm_allList4]
      intro a0 a1 a2 a3
      simp only [evalForm]
      intro hpre
      simp only [bigAnd, evalForm, evalTerm, set4, envUpdate] at hpre
      norm_num at hpre
      rcases hpre with ⟨rfl, rfl, rfl, rfl⟩
      rw [evalForm_powMultForm]
      simp only [set4, envUpdate]
      norm_num
      exact hplt
    · intro d
      simp only [envUpdate]
      norm_num
      intro hd1 hdlt halld
      have hinst := halld d (ρ 0)
      simp only [allList, evalForm, evalTerm, envUpdate] at hinst
      norm_num at hinst
      have hdvd := (evalForm_dividesSmallForm k _).mp hinst
      simp only [envUpdate] at hdvd
      norm_num at hdvd
      have hmin := (Nat.prime_def_lt'.mp hprime).2 d (by omega) hdlt
      exact hmin hdvd.2.2

/-- Constant prefix 1 of `encodeForm (isPrimeForm k)` before the first `powMultForm k`. -/
def isPrimeFormPre1 : List Bool :=
  [false, true, true] ++
  [false, true, true] ++
  encodeForm (.lt .one (.var 0)) ++
  ([4, 5].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
  [false, true, true] ++
  encodeForm (.eq (.var 4) (.var 0)) ++
  ([0, 1, 2, 3].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
  [true, false, true] ++
  encodeForm (bigAnd [.eq (.var 0) (.var 5), .eq (.var 1) (.var 4),
    .eq (.var 2) .zero, .eq (.var 3) .zero])

/-- Constant separator 2 of `encodeForm (isPrimeForm k)` between the two `powMultForm k` calls. -/
def isPrimeFormPre2 : List Bool :=
  [true, true, false] ++ encodeNatBin 4 ++
  [false, true, true] ++
  encodeForm (.eq (.var 4) (.var 0)) ++
  [true, true, true] ++ encodeNatBin 5 ++
  [true, false, true] ++
  encodeForm (.and (.lt .one (.var 5)) (.lt (.var 5) (.var 4))) ++
  [false, true, false] ++
  ([0, 1].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
  [true, false, true] ++
  encodeForm (.and (.eq (.var 0) (.var 5)) (.eq (.var 1) (.var 4))) ++
  dividesSmallFormPrefix

/-- Exact two-piece prefix-homomorphism law for `isPrimeForm k`. -/
theorem encodeForm_isPrimeForm (k : Nat) :
    encodeForm (isPrimeForm k) =
      isPrimeFormPre1 ++ encodeForm (powMultForm k) ++
      isPrimeFormPre2 ++ encodeForm (powMultForm k) := by
  simp [isPrimeForm, isPrimeFormPre1, isPrimeFormPre2,
    encodeForm_exList, encodeForm_allList, encodeForm_dividesSmallForm,
    encodeForm, List.append_assoc]

/-- `O(k)`-size consecutive-prime predicate `nextPrimeForm k`:
free variables `{0 (p), 1 (p')}`, holding iff `p < p' < 2^{2^k}`, both `p` and `p'` are prime,
and no prime lies strictly between `p` and `p'`. -/
def nextPrimeForm (k : Nat) : PreForm :=
  .and (.lt (.var 0) (.var 1))
    (.and
      (exList [14, 15]
        (.and (.and (.eq (.var 14) (.var 0)) (.eq (.var 15) (.var 1)))
          (reuseVar2 0 (.var 14) (.var 15) (isPrimeForm k))))
      (exList [14, 15]
        (.and (.and (.eq (.var 14) (.var 0)) (.eq (.var 15) (.var 1)))
          (.all 0 (.imp (.and (.lt (.var 14) (.var 0)) (.lt (.var 0) (.var 15)))
            (.not (isPrimeForm k)))))))

/-- Exact semantics of `nextPrimeForm k`. -/
theorem evalForm_nextPrimeForm (k : Nat) (ρ : Nat → Nat) :
    evalForm (nextPrimeForm k) ρ ↔
      ρ 0 < ρ 1 ∧ ρ 1 < pow22 k ∧ Nat.Prime (ρ 0) ∧ Nat.Prime (ρ 1) ∧
      ∀ q, ρ 0 < q → q < ρ 1 → ¬ Nat.Prime q := by
  simp only [nextPrimeForm, exList, evalForm, evalTerm]
  constructor
  · rintro ⟨hlt, ⟨v14, v15, ⟨h14, h15⟩, hreuse⟩, ⟨v14', v15', ⟨h14', h15'⟩, hgap⟩⟩
    simp only [envUpdate] at h14 h15 h14' h15'
    norm_num at h14 h15 h14' h15'
    subst h14 h15 h14' h15'
    rw [evalForm_reuseVar2 (by simp [termVars]) (by simp [termVars])] at hreuse
    rcases hreuse with ⟨hp0, hp1⟩
    rw [evalForm_isPrimeForm] at hp0 hp1
    simp only [evalTerm, envUpdate] at hp0 hp1
    norm_num at hp0 hp1
    refine ⟨hlt, hp1.1, hp0.2, hp1.2, ?_⟩
    intro q hq1 hq2 hqprime
    have hq := hgap q
    simp only [envUpdate] at hq
    norm_num at hq
    have hnot := hq hq1 hq2
    apply hnot
    rw [evalForm_isPrimeForm]
    simp only [envUpdate]
    norm_num
    exact ⟨lt_trans hq2 hp1.1, hqprime⟩
  · rintro ⟨hlt, hp1lt, hp0, hp1, hgap⟩
    refine ⟨hlt, ⟨ρ 0, ρ 1, by simp [envUpdate], ?_⟩, ⟨ρ 0, ρ 1, by simp [envUpdate], ?_⟩⟩
    · rw [evalForm_reuseVar2 (by simp [termVars]) (by simp [termVars])]
      rw [evalForm_isPrimeForm, evalForm_isPrimeForm]
      simp only [evalTerm, envUpdate]
      norm_num
      exact ⟨⟨lt_trans hlt hp1lt, hp0⟩, ⟨hp1lt, hp1⟩⟩
    · intro q
      simp only [envUpdate]
      norm_num
      intro hq1 hq2 hqp
      rw [evalForm_isPrimeForm] at hqp
      simp only [envUpdate] at hqp
      norm_num at hqp
      exact hgap q hq1 hq2 hqp.2

/-- Constant prefix 1 of `encodeForm (nextPrimeForm k)` before the first `isPrimeForm k`. -/
def nextPrimeFormPre1 : List Bool :=
  [false, true, true] ++
  encodeForm (.lt (.var 0) (.var 1)) ++
  [false, true, true] ++
  ([14, 15].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
  [false, true, true] ++
  encodeForm (.and (.eq (.var 14) (.var 0)) (.eq (.var 15) (.var 1))) ++
  [true, true, true] ++ encodeNatBin 0 ++
  [true, false, true] ++
  encodeForm (.or (.eq (.var 0) (.var 14)) (.eq (.var 0) (.var 15)))

/-- Constant separator 2 of `encodeForm (nextPrimeForm k)` between the two `isPrimeForm k` calls. -/
def nextPrimeFormPre2 : List Bool :=
  ([14, 15].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
  [false, true, true] ++
  encodeForm (.and (.eq (.var 14) (.var 0)) (.eq (.var 15) (.var 1))) ++
  [true, true, true] ++ encodeNatBin 0 ++
  [true, false, true] ++
  encodeForm (.and (.lt (.var 14) (.var 0)) (.lt (.var 0) (.var 15))) ++
  [false, true, false]

/-- Exact two-piece prefix-homomorphism law for `nextPrimeForm k`. -/
theorem encodeForm_nextPrimeForm (k : Nat) :
    encodeForm (nextPrimeForm k) =
      nextPrimeFormPre1 ++ encodeForm (isPrimeForm k) ++
      nextPrimeFormPre2 ++ encodeForm (isPrimeForm k) := by
  simp [nextPrimeForm, nextPrimeFormPre1, nextPrimeFormPre2, reuseVar2,
    encodeForm_exList, encodeForm, List.append_assoc]

/-! ## Section 4: Elementary Chebyshev Prime Supply & List Chinese Remainder Theorem -/

/-- Upper bound on the central binomial coefficient by `(2N)^{π(2N)}`. -/
theorem centralBinom_le_pow_prime_card (N : Nat) (hN : 0 < N) :
    Nat.choose (2 * N) N ≤
      (2 * N) ^ ((Finset.range (2 * N + 1)).filter Nat.Prime).card := by
  let S := (Finset.range (2 * N + 1)).filter Nat.Prime
  have hpos : 0 < Nat.choose (2 * N) N := Nat.choose_pos (by omega)
  have hne : Nat.choose (2 * N) N ≠ 0 := Nat.ne_of_gt hpos
  have hsupp : (Nat.choose (2 * N) N).factorization.support ⊆ S := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Nat.choose (2 * N) N := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ 2 * N := by
      by_contra hgt
      have hlt : 2 * N < p := by omega
      have hzero := Nat.factorization_choose_eq_zero_of_lt (k := N) hlt
      have hne0 : (Nat.choose (2 * N) N).factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp hp
      exact hne0 hzero
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  calc
    Nat.choose (2 * N) N
      = (Nat.choose (2 * N) N).factorization.prod (fun p e => p ^ e) :=
        (Nat.prod_factorization_pow_eq_self hne).symm
    _ = ∏ p ∈ (Nat.choose (2 * N) N).factorization.support,
          p ^ (Nat.choose (2 * N) N).factorization p := rfl
    _ ≤ ∏ p ∈ S, p ^ (Nat.choose (2 * N) N).factorization p := by
        refine Finset.prod_le_prod_of_subset_of_one_le hsupp (fun p hpS _ => ?_)
        exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hpS).2.pos
    _ ≤ ∏ _p ∈ S, (2 * N) := by
        refine Finset.prod_le_prod (fun p _ => ?_)
        exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * N) ^ S.card := by simp

/-- Elementary Chebyshev lower bound: for `E ≥ 3`, the number of primes `≤ 2^E` satisfies
`E * (π(2^E) + 1) ≥ 2^E` (in fact `2^E < E * (π(2^E) + 1) + 1`). -/
theorem chebyshev_primes_two_pow (E : Nat) (hE : 3 ≤ E) :
    2 ^ E ≤ E * (((Finset.range (2 ^ E + 1)).filter Nat.Prime).card + 1) := by
  let N := 2 ^ (E - 1)
  have h2N : 2 * N = 2 ^ E := by
    have hE1 : E - 1 + 1 = E := by omega
    calc
      2 * 2 ^ (E - 1) = 2 ^ (E - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = 2 ^ E := by rw [hE1]
  have hNpos : 0 < N := Nat.two_pow_pos _
  let π := ((Finset.range (2 ^ E + 1)).filter Nat.Prime).card
  have hsum : 2 ^ (2 * N) = ∑ i ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) i :=
    (Nat.sum_range_choose (2 * N)).symm
  have hmax : ∀ i ∈ Finset.range (2 * N + 1),
      Nat.choose (2 * N) i ≤ Nat.choose (2 * N) N := fun i _ => by
    simpa [Nat.mul_div_right N (by decide : 0 < 2)] using Nat.choose_le_middle i (2 * N)
  have hbinom_ge : 2 ^ (2 * N) ≤ (2 * N + 1) * Nat.choose (2 * N) N := by
    rw [hsum]
    calc
      ∑ i ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) i
        ≤ ∑ _i ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) N :=
          Finset.sum_le_sum hmax
      _ = (2 * N + 1) * Nat.choose (2 * N) N := by simp
  have hbinom_le : Nat.choose (2 * N) N ≤ (2 ^ E) ^ π := by
    simpa [h2N, π] using centralBinom_le_pow_prime_card N hNpos
  have h2N_lt : 2 * N + 1 ≤ 2 ^ (E + 1) := by
    rw [h2N, pow_succ]
    have h1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    omega
  have hpow : 2 ^ (2 ^ E) ≤ 2 ^ (E * (π + 1) + 1) := by
    calc
      2 ^ (2 ^ E) = 2 ^ (2 * N) := by rw [h2N]
      _ ≤ (2 * N + 1) * Nat.choose (2 * N) N := hbinom_ge
      _ ≤ (2 * N + 1) * (2 ^ E) ^ π := Nat.mul_le_mul_left _ hbinom_le
      _ ≤ 2 ^ (E + 1) * (2 ^ E) ^ π := Nat.mul_le_mul_right _ h2N_lt
      _ = 2 ^ (E + 1) * 2 ^ (E * π) := by rw [← pow_mul]
      _ = 2 ^ (E + 1 + E * π) := by rw [← pow_add]
      _ = 2 ^ (E * (π + 1) + 1) := by congr 1; ring
  have hexp : 2 ^ E ≤ E * (π + 1) + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  -- In fact `(2^E + 1) < 2^(E+1)` is strict since `E ≥ 3`, so `2^(2^E) < 2^(E*(π+1)+1)`.
  have h2N_strict : 2 * N + 1 < 2 ^ (E + 1) := by
    rw [h2N, pow_succ]
    have h8 : 8 ≤ 2 ^ E := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hE
    omega
  have hstrict : 2 ^ (2 ^ E) < 2 ^ (E * (π + 1) + 1) := by
    have hpos_pow : 0 < (2 ^ E) ^ π := Nat.pos_of_ne_zero (by positivity)
    calc
      2 ^ (2 ^ E) = 2 ^ (2 * N) := by rw [h2N]
      _ ≤ (2 * N + 1) * Nat.choose (2 * N) N := hbinom_ge
      _ ≤ (2 * N + 1) * (2 ^ E) ^ π := Nat.mul_le_mul_left _ hbinom_le
      _ < 2 ^ (E + 1) * (2 ^ E) ^ π := Nat.mul_lt_mul_of_pos_right h2N_strict hpos_pow
      _ = 2 ^ (E + 1) * 2 ^ (E * π) := by rw [← pow_mul]
      _ = 2 ^ (E + 1 + E * π) := by rw [← pow_add]
      _ = 2 ^ (E * (π + 1) + 1) := by congr 1; ring
  have hexp_lt : 2 ^ E < E * (π + 1) + 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hstrict
  exact Nat.le_of_lt_succ hexp_lt

/-- Unconditional prime supply theorem: for every `a : ℕ`, strictly between `pow22 a` and
`pow22 (a + 3)` there are at least `(pow22 a) ^ 2` prime numbers! -/
theorem prime_supply_between_pow22 (a : Nat) :
    (pow22 a) ^ 2 ≤
      (((Finset.range (pow22 (a + 3))).filter (fun p => pow22 a < p ∧ Nat.Prime p))).card := by
  let M := pow22 a
  let E := 2 ^ (a + 3)
  let B := pow22 (a + 3)
  have hB : B = 2 ^ E := rfl
  have hE_ge : 8 ≤ E := by
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    change 8 ≤ 2 ^ (a + 3)
    rw [pow_add]
    have : 2 ^ 3 = 8 := by decide
    omega
  have hcheb := chebyshev_primes_two_pow E (by omega)
  have hB_not_prime : ¬ Nat.Prime B := by
    intro hp
    have hdvd : 2 ∣ B := by
      rw [hB]
      exact dvd_pow_self 2 (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h
    · omega
    · have : 2 ^ 8 ≤ B := Nat.pow_le_pow_right (by decide) hE_ge
      omega
  have hrange_eq : (Finset.range (B + 1)).filter Nat.Prime =
      (Finset.range B).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp⟩
      have hne : p ≠ B := fun h => hB_not_prime (h ▸ hp)
      exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩
      exact ⟨by omega, hp⟩
  let P_all := (Finset.range B).filter Nat.Prime
  let P_hi := (Finset.range B).filter (fun p => M < p ∧ Nat.Prime p)
  let P_lo := (Finset.range (M + 1)).filter Nat.Prime
  have hsub : P_all ⊆ P_hi ∪ P_lo := by
    intro p hp
    simp only [P_all, P_hi, P_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hp ⊢
    by_cases hgt : M < p
    · exact Or.inl ⟨hp.1, hgt, hp.2⟩
    · exact Or.inr ⟨by omega, hp.2⟩
  have hcard_all : P_all.card ≤ P_hi.card + P_lo.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hlo_le : P_lo.card ≤ M := by
    have h0not : 0 ∉ P_lo := by simp [P_lo, Nat.not_prime_zero]
    have hsub0 : P_lo ⊆ (Finset.range (M + 1)).erase 0 := by
      intro p hp
      exact Finset.mem_erase.mpr ⟨fun h0 => h0not (h0 ▸ hp), (Finset.mem_filter.mp hp).1⟩
    have hcard_er : ((Finset.range (M + 1)).erase 0).card = M := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
    exact hcard_er ▸ Finset.card_le_card hsub0
  have hM_ge2 : 2 ≤ M := pow22_ge_two a
  have hE_le : E ≤ 8 * M := by
    have h2a : 2 ^ a < M := two_pow_lt_pow22 a
    change 2 ^ (a + 3) ≤ 8 * M
    rw [pow_add]
    have : 2 ^ 3 = 8 := by decide
    omega
  have hB_eq_M8 : B = M ^ 8 := pow22_add_three a
  have hneed : E * (M ^ 2 + M + 1) ≤ B := by
    rw [hB_eq_M8]
    have h1 : E * (M ^ 2 + M + 1) ≤ (8 * M) * (M ^ 2 + M + 1) :=
      Nat.mul_le_mul_right _ hE_le
    have h2 : (8 * M) * (M ^ 2 + M + 1) ≤ 32 * M ^ 3 := by
      have : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
      have : 1 ≤ M ^ 2 := by nlinarith
      nlinarith
    have h3 : 32 * M ^ 3 ≤ M ^ 8 := by
      have hM5 : 32 ≤ M ^ 5 := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ M ^ 5 := Nat.pow_le_pow_left hM_ge2 5
      calc 32 * M ^ 3 ≤ M ^ 5 * M ^ 3 := Nat.mul_le_mul_right _ hM5
        _ = M ^ 8 := by ring
    exact le_trans h1 (le_trans h2 h3)
  have hcheb' : B ≤ E * (P_all.card + 1) := by
    have : P_all = (Finset.range (2 ^ E + 1)).filter Nat.Prime := by
      simpa [P_all, B, hB] using hrange_eq.symm
    rw [this, hB]
    exact hcheb
  have hmul_le : E * (M ^ 2 + M + 1) ≤ E * (P_all.card + 1) := le_trans hneed hcheb'
  have hEpos : 0 < E := by omega
  have hPall_ge : M ^ 2 + M ≤ P_all.card := by
    have := Nat.le_of_mul_le_mul_left hmul_le hEpos
    omega
  change M ^ 2 ≤ P_hi.card
  omega

/-- Ordered list of all primes strictly between `M` and `B`. -/
def primesBetween (M B : Nat) : List Nat :=
  (List.range B).filter (fun p => decide (M < p ∧ Nat.Prime p))

/-- Every element of `primesBetween M B` is prime and satisfies `M < p < B`. -/
theorem mem_primesBetween {M B p : Nat} :
    p ∈ primesBetween M B ↔ M < p ∧ p < B ∧ Nat.Prime p := by
  simp only [primesBetween, List.mem_filter, List.mem_range, decide_eq_true_eq]
  tauto

/-- `primesBetween M B` is strictly increasing. -/
theorem primesBetween_pairwise_lt (M B : Nat) :
    (primesBetween M B).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

/-- Distinct elements of `primesBetween M B` are pairwise coprime. -/
theorem primesBetween_pairwise_coprime (M B : Nat) :
    (primesBetween M B).Pairwise Nat.Coprime := by
  have hlt := primesBetween_pairwise_lt M B
  refine hlt.imp_of_mem ?_
  intro a b ha hb hab
  have hpa := (mem_primesBetween.mp ha).2.2
  have hpb := (mem_primesBetween.mp hb).2.2
  exact (Nat.coprime_primes hpa hpb).mpr (Nat.ne_of_lt hab)

/-- Exact length of `primesBetween M B` equals the Finset cardinality of primes in `(M, B)`. -/
theorem primesBetween_length (M B : Nat) :
    (primesBetween M B).length =
      ((Finset.range B).filter (fun p => M < p ∧ Nat.Prime p)).card := by
  have hnd : (primesBetween M B).Nodup :=
    (primesBetween_pairwise_lt M B).imp (fun h => Nat.ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext p
  simp only [List.mem_toFinset, mem_primesBetween, Finset.mem_filter, Finset.mem_range]
  tauto

/-- Chinese Remainder Theorem over a list of pairwise coprime moduli:
for any `ps` with pairwise coprime entries and any remainder function `f` with `f p < p`,
there exists `H : ℕ` with `H % p = f p` for all `p ∈ ps`. -/
theorem crt_exists_of_pairwise_coprime (ps : List Nat)
    (hcop : ps.Pairwise Nat.Coprime) (f : Nat → Nat)
    (hbound : ∀ p ∈ ps, f p < p) :
    ∃ H : Nat, ∀ p ∈ ps, H % p = f p := by
  have hcop' : ps.Pairwise (Function.onFun Nat.Coprime id) := hcop
  let res := Nat.chineseRemainderOfList f id ps hcop'
  refine ⟨res.1, ?_⟩
  intro p hp
  have hmod : res.1 ≡ f p [MOD p] := res.2 p hp
  rw [Nat.ModEq, Nat.mod_eq_of_lt (hbound p hp)] at hmod
  exact hmod

/-- Consecutive elements in `primesBetween M B` satisfy the next-prime gap property. -/
theorem primesBetween_consecutive_no_prime {M B i : Nat}
    (hi : i + 1 < (primesBetween M B).length) :
    let ps := primesBetween M B
    ps[i] < ps[i + 1] ∧
    ∀ q, ps[i] < q → q < ps[i + 1] → ¬ Nat.Prime q := by
  intro ps
  have hlt_pw := primesBetween_pairwise_lt M B
  have hlt : ps[i] < ps[i + 1] := List.pairwise_iff_getElem.mp hlt_pw i (i + 1)
    (by omega) hi (by omega)
  refine ⟨hlt, ?_⟩
  intro q hq1 hq2 hqp
  have hmem_hi := mem_primesBetween.mp (List.getElem_mem hi)
  have hi_lt : i < ps.length := Nat.lt_of_succ_lt hi
  have hmem_lo := mem_primesBetween.mp (List.getElem_mem hi_lt)
  have hqmem : q ∈ ps := mem_primesBetween.mpr ⟨lt_trans hmem_lo.1 hq1, lt_trans hq2 hmem_hi.2.1, hqp⟩
  rcases List.mem_iff_getElem.mp hqmem with ⟨j, hj, hqj⟩
  have hji : i < j := by
    by_contra hle
    have : j ≤ i := by omega
    rcases eq_or_lt_of_le this with rfl | hlt'
    · omega
    · have hlt2 : ps[j] < ps[i] := List.pairwise_iff_getElem.mp hlt_pw j i hj (by omega) hlt'
      omega
  have hj1 : j < i + 1 := by
    by_contra hge
    have : i + 1 ≤ j := by omega
    rcases eq_or_lt_of_le this with rfl | hlt'
    · omega
    · have hlt2 : ps[i + 1] < ps[j] := List.pairwise_iff_getElem.mp hlt_pw (i + 1) j hi hj hlt'
      omega
  omega

/-- Soundness of prime-grid lexicographic counter stepping:
if `p₀ ≤ p_end < B` are primes and `(H_t % p, H_s % p)` starts at `(0, 0)` at `p₀`,
ends at `(T - 1, T - 1)` at `p_end`, and steps lexicographically in base `T` between every pair of
consecutive primes in `[p₀, p_end]`, then for every `(t, s) ∈ [0, T) × [0, T)` there is a UNIQUE
prime `p ∈ [p₀, p_end]` with `H_t % p = t ∧ H_s % p = s`. -/
theorem prime_grid_counter_sound {T p₀ p_end H_t H_s : Nat}
    (hT : 1 ≤ T) (hp0_le : p₀ ≤ p_end)
    (hp0_prime : Nat.Prime p₀) (hpend_prime : Nat.Prime p_end)
    (hstart : H_t % p₀ = 0 ∧ H_s % p₀ = 0)
    (hend : H_t % p_end = T - 1 ∧ H_s % p_end = T - 1)
    (hstep : ∀ p p', p₀ ≤ p → p < p' → p' ≤ p_end →
      Nat.Prime p → Nat.Prime p' → (∀ q, p < q → q < p' → ¬ Nat.Prime q) →
      H_t % p < T ∧ H_s % p < T ∧
      ((H_s % p + 1 < T → H_t % p' = H_t % p ∧ H_s % p' = H_s % p + 1) ∧
       (H_s % p + 1 = T → H_t % p' = H_t % p + 1 ∧ H_s % p' = 0))) :
    ∀ t s, t < T → s < T →
      ∃! p, p₀ ≤ p ∧ p ≤ p_end ∧ Nat.Prime p ∧ H_t % p = t ∧ H_s % p = s := by
  let ps := primesBetween (p₀ - 1) (p_end + 1)
  have hmem_ps : ∀ p, p ∈ ps ↔ p₀ ≤ p ∧ p ≤ p_end ∧ Nat.Prime p := by
    intro p
    rw [mem_primesBetween]
    have hp0_pos : 0 < p₀ := hp0_prime.pos
    constructor
    · rintro ⟨h1, h2, hp⟩; exact ⟨by omega, by omega, hp⟩
    · rintro ⟨h1, h2, hp⟩; exact ⟨by omega, by omega, hp⟩
  have hp0_mem : p₀ ∈ ps := (hmem_ps p₀).mpr ⟨le_refl _, hp0_le, hp0_prime⟩
  have hpend_mem : p_end ∈ ps := (hmem_ps p_end).mpr ⟨hp0_le, le_refl _, hpend_prime⟩
  have hps_pos : 0 < ps.length := List.length_pos_of_mem hp0_mem
  have hps_pw := primesBetween_pairwise_lt (p₀ - 1) (p_end + 1)
  have hps_zero : ps[0] = p₀ := by
    have h0 := (hmem_ps ps[0]).mp (List.getElem_mem hps_pos)
    rcases List.mem_iff_getElem.mp hp0_mem with ⟨j, hj, hj_eq⟩
    by_cases hj0 : j = 0
    · subst hj0; exact hj_eq
    · have hlt : ps[0] < ps[j] := List.pairwise_iff_getElem.mp hps_pw 0 j hps_pos hj (by omega)
      omega
  have hps_last : ps[ps.length - 1] = p_end := by
    have hlast_lt : ps.length - 1 < ps.length := by omega
    have hl := (hmem_ps ps[ps.length - 1]).mp (List.getElem_mem hlast_lt)
    rcases List.mem_iff_getElem.mp hpend_mem with ⟨j, hj, hj_eq⟩
    by_cases hjl : j = ps.length - 1
    · subst hjl; exact hj_eq
    · have hlt : ps[j] < ps[ps.length - 1] :=
        List.pairwise_iff_getElem.mp hps_pw j (ps.length - 1) hj hlast_lt (by omega)
      omega
  have hidx : ∀ j (hj : j < ps.length),
      H_t % ps[j] * T + H_s % ps[j] = j ∧ H_s % ps[j] < T := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [hps_zero]
      exact ⟨by simp [hstart.1, hstart.2], by omega⟩
    | succ j ih =>
      intro hj
      have hj' : j < ps.length := by omega
      have ⟨hval, hslt⟩ := ih hj'
      have hconsec := primesBetween_consecutive_no_prime (M := p₀ - 1) (B := p_end + 1) hj
      have hmj := (hmem_ps ps[j]).mp (List.getElem_mem hj')
      have hmj1 := (hmem_ps ps[j + 1]).mp (List.getElem_mem hj)
      have hs := hstep ps[j] ps[j + 1] hmj.1 hconsec.1 hmj1.2.1 hmj.2.2 hmj1.2.2 hconsec.2
      by_cases hwrap : H_s % ps[j] + 1 < T
      · have ⟨ht', hs'⟩ := hs.2.2.1 hwrap
        exact ⟨by rw [ht', hs']; omega, by rw [hs']; exact hwrap⟩
      · have hwrap_eq : H_s % ps[j] + 1 = T := by omega
        have ⟨ht', hs'⟩ := hs.2.2.2 hwrap_eq
        refine ⟨?_, by omega⟩
        rw [ht', hs', add_zero]
        have : (H_t % ps[j] + 1) * T = H_t % ps[j] * T + T := by ring
        omega
  have hlen : ps.length = T * T := by
    have ⟨hval_last, _⟩ := hidx (ps.length - 1) (by omega)
    rw [hps_last, hend.1, hend.2] at hval_last
    have hmul : (T - 1) * T + (T - 1) + 1 = T * T := by
      have : (T - 1) * T + T = (T - 1 + 1) * T := by ring
      rw [Nat.sub_add_cancel hT] at this
      omega
    omega
  intro t s ht hs
  have hj_lt : t * T + s < ps.length := by
    rw [hlen]
    have h1 : (t + 1) * T ≤ T * T := Nat.mul_le_mul_right T ht
    have h2 : (t + 1) * T = t * T + T := by ring
    omega
  let p := ps[t * T + s]'hj_lt
  have hmp := (hmem_ps p).mp (List.getElem_mem hj_lt)
  have ⟨hvalp, hsltp⟩ := hidx (t * T + s) hj_lt
  have hdiv_eq : H_t % p = t ∧ H_s % p = s := by
    have h1 : (H_t % p * T + H_s % p) / T = (t * T + s) / T := congrArg (· / T) hvalp
    have h2 : (H_t % p * T + H_s % p) % T = (t * T + s) % T := congrArg (· % T) hvalp
    rw [Nat.mul_comm (H_t % p) T, Nat.mul_comm t T,
      Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hsltp, Nat.div_eq_of_lt hs, add_zero, add_zero] at h1
    rw [Nat.mul_comm (H_t % p) T, Nat.mul_comm t T,
      Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hsltp, Nat.mod_eq_of_lt hs] at h2
    exact ⟨h1, h2⟩
  refine ⟨p, ⟨hmp.1, hmp.2.1, hmp.2.2, hdiv_eq.1, hdiv_eq.2⟩, ?_⟩
  rintro q ⟨hq1, hq2, hqp, hqt, hqs⟩
  have hqmem : q ∈ ps := (hmem_ps q).mpr ⟨hq1, hq2, hqp⟩
  rcases List.mem_iff_getElem.mp hqmem with ⟨j, hj, rfl⟩
  have ⟨hvalj, _⟩ := hidx j hj
  have hjeq : j = t * T + s := by
    rw [hqt, hqs] at hvalj
    exact hvalj.symm
  subst hjeq
  rfl

/-! ## Section 5: Sharpness / Non-Definability Contrast (Squares Are Not Semilinear) -/

/-- A set `S : Set Nat` is ultimately periodic iff it repeats with positive period `p` above `N`. -/
def IsUltimatelyPeriodic (S : Set Nat) : Prop :=
  ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n → (n ∈ S ↔ n + p ∈ S)

/-- A unary set `S : Set Nat` is semilinear iff it is a finite union of linear sets
`{a + k * d | k : Nat}` (each represented by a pair `(a, d)`). -/
def IsSemilinear (S : Set Nat) : Prop :=
  ∃ L : List (Nat × Nat), ∀ n : Nat,
    n ∈ S ↔ ∃ ad ∈ L, ∃ k : Nat, n = ad.1 + k * ad.2

/-- Every semilinear unary set of natural numbers is ultimately periodic. -/
theorem isSemilinear_implies_ultimatelyPeriodic {S : Set Nat} (h : IsSemilinear S) :
    IsUltimatelyPeriodic S := by
  rcases h with ⟨L, hL⟩
  let N := L.foldr (fun ad acc => max (ad.1 + 1) acc) 0
  let p := L.foldr (fun ad acc => (if ad.2 = 0 then 1 else ad.2) * acc) 1
  have hp_pos : 0 < p := by
    have : ∀ (ls : List (Nat × Nat)),
        0 < ls.foldr (fun ad acc => (if ad.2 = 0 then 1 else ad.2) * acc) 1 := by
      intro ls
      induction ls with
      | nil => simp
      | cons ad rest ih =>
        simp only [List.foldr_cons]
        split_ifs
        · simpa using ih
        · exact Nat.mul_pos (Nat.pos_of_ne_zero ‹_›) ih
    exact this L
  have hN_ge : ∀ ad ∈ L, ad.1 + 1 ≤ N := by
    have : ∀ (ls : List (Nat × Nat)) ad, ad ∈ ls →
        ad.1 + 1 ≤ ls.foldr (fun x acc => max (x.1 + 1) acc) 0 := by
      intro ls ad hmem
      induction ls with
      | nil => cases hmem
      | cons x rest ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_max_left _ _
        · exact le_trans (ih hrest) (le_max_right _ _)
    exact fun ad hmem => this L ad hmem
  have hdvd_p : ∀ ad ∈ L, ad.2 ≠ 0 → ad.2 ∣ p := by
    have : ∀ (ls : List (Nat × Nat)) ad, ad ∈ ls → ad.2 ≠ 0 →
        ad.2 ∣ ls.foldr (fun x acc => (if x.2 = 0 then 1 else x.2) * acc) 1 := by
      intro ls ad hmem hne
      induction ls with
      | nil => cases hmem
      | cons x rest ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · simp [hne]
        · exact dvd_mul_of_dvd_right (ih hrest) _
    exact fun ad hmem hne => this L ad hmem hne
  refine ⟨N, p, hp_pos, fun n hn => ?_⟩
  rw [hL n, hL (n + p)]
  constructor
  · rintro ⟨ad, hmem, k, rfl⟩
    have hle := hN_ge ad hmem
    have hne : ad.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hn
      omega
    rcases hdvd_p ad hmem hne with ⟨m, hm⟩
    refine ⟨ad, hmem, k + m, ?_⟩
    rw [hm]
    ring
  · rintro ⟨ad, hmem, k, hEq⟩
    have hle := hN_ge ad hmem
    have hne : ad.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hEq
      omega
    rcases hdvd_p ad hmem hne with ⟨m, hm⟩
    have hm_le : m ≤ k := by
      have : ad.2 * m < ad.2 * k + 1 := by
        have h1 : ad.1 < n := by omega
        have h2 : n + ad.2 * m = ad.1 + k * ad.2 := by rw [← hm]; exact hEq
        have h3 : ad.2 * m < k * ad.2 := by omega
        rw [mul_comm k ad.2] at h3
        omega
      have : ad.2 * m ≤ ad.2 * k := by omega
      exact Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero hne)
    refine ⟨ad, hmem, k - m, ?_⟩
    have hsub : (k - m) * ad.2 + ad.2 * m = k * ad.2 := by
      rw [mul_comm ad.2 m, ← Nat.add_mul, Nat.sub_add_cancel hm_le]
    omega

/-- The set of perfect squares `{n² | n : ℕ}`. -/
def squareSet : Set Nat := {m : Nat | ∃ n : Nat, m = n * n}

/-- Unconditional sharpness theorem: the set of squares `{n² | n : ℕ}` is NOT ultimately periodic. -/
theorem squares_not_ultimatelyPeriodic : ¬ IsUltimatelyPeriodic squareSet := by
  rintro ⟨N, p, hp, hper⟩
  let k := max N p + 1
  have hk_sq_ge : N ≤ k * k := by
    have hkN : N ≤ k := by omega
    calc N ≤ k := hkN
      _ = k * 1 := (mul_one k).symm
      _ ≤ k * k := Nat.mul_le_mul_left k (by omega)
  have hmem : k * k ∈ squareSet := ⟨k, rfl⟩
  have hmem' : k * k + p ∈ squareSet := (hper (k * k) hk_sq_ge).mp hmem
  rcases hmem' with ⟨m, hm⟩
  have hkm : k < m := by nlinarith
  have hm_ge : k + 1 ≤ m := hkm
  have hsq_ge : (k + 1) * (k + 1) ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
  have hp_lt : p < 2 * k + 1 := by omega
  nlinarith

/-- Corollary: the set of squares `{n² | n : ℕ}` is NOT semilinear (hence outside all
Presburger-definable unary sets). -/
theorem squares_not_semilinear : ¬ IsSemilinear squareSet :=
  fun h => squares_not_ultimatelyPeriodic (isSemilinear_implies_ultimatelyPeriodic h)

/-- Contrast theorem: no relation defining full unbounded multiplication `z = x * y` can have
ultimately periodic (or semilinear) existential projections, whereas bounded multiplication
`multForm k` up to `2^{2^k}` is Presburger-definable in `O(k)` size for every `k : ℕ`. -/
theorem unbounded_mult_vs_bounded_mult_contrast :
    (∀ R : Nat → Nat → Nat → Prop,
      (∀ x y z, R x y z ↔ z = x * y) →
      ¬ IsUltimatelyPeriodic {z : Nat | ∃ x, R x x z}) ∧
    (∀ k : Nat,
      (∀ ρ, evalForm (multForm k) ρ ↔ ρ 0 < pow22 k ∧ ρ 1 < pow22 k ∧ ρ 2 = ρ 0 * ρ 1) ∧
      formSize (multForm k) ≤ powMultStepDelta * k + 200) := by
  constructor
  · intro R hR hup
    apply squares_not_ultimatelyPeriodic
    have heq : squareSet = {z : Nat | ∃ x, R x x z} := by
      ext z
      simp only [squareSet, Set.mem_ofPred_eq, hR]
    rwa [heq]
  · intro k
    refine ⟨evalForm_multForm k, ?_⟩
    rw [formSize_multForm]
    have hbound :
        ([4, 5, 6, 7].map (fun v => 1 + natBitLen v)).sum +
        1 + formSize (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1),
          .eq (.var 6) (.var 2), .lt (.var 4) (.var 7), .lt (.var 5) (.var 7)]) +
        ([0, 1, 2, 3].map (fun v => 1 + natBitLen v)).sum +
        1 + formSize (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
          .eq (.var 2) (.var 5), .eq (.var 3) (.var 6)]) +
        powMultBaseSize ≤ 200 := by
      decide
    omega

/-! ## Section 6: Input-Matching and Transition-Checking Gadgets -/

/-- `O(|x|)`-size Presburger formula checking `ρ 1 = (inputTape x (ρ 0)).toNat`,
using only variables `0`, `1`, and `2` via shadowing. -/
def inputMatchForm : List Bool → PreForm
  | [] => .eq (.var 1) .zero
  | false :: bs =>
    .or
      (.and (.eq (.var 0) .zero) (.eq (.var 1) .one))
      (.ex 2 (.and (.eq (.var 0) (.add (.var 2) .one))
        (.all 0 (.imp (.eq (.var 0) (.var 2)) (inputMatchForm bs)))))
  | true :: bs =>
    .or
      (.and (.eq (.var 0) .zero) (.eq (.var 1) termTwo))
      (.ex 2 (.and (.eq (.var 0) (.add (.var 2) .one))
        (.all 0 (.imp (.eq (.var 0) (.var 2)) (inputMatchForm bs)))))

/-- Exact semantics of `inputMatchForm x`: holds iff `ρ 1 = (inputTape x (ρ 0)).toNat`. -/
theorem evalForm_inputMatchForm (x : List Bool) (ρ : Nat → Nat) :
    evalForm (inputMatchForm x) ρ ↔ ρ 1 = (inputTape x (ρ 0)).toNat := by
  induction x generalizing ρ with
  | nil =>
    simp [inputMatchForm, evalForm, evalTerm, inputTape, Sym.toNat]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [inputMatchForm, evalForm, evalTerm, envUpdate]
      norm_num
      constructor
      · rintro (⟨h0, h1⟩ | ⟨s', hs', hall⟩)
        · simp [inputTape, h0, h1, Sym.ofBool, Sym.toNat]
        · have hrec := (ih (envUpdate (envUpdate ρ 2 s') 0 s')).mp hall
          simp only [envUpdate] at hrec
          norm_num at hrec
          rw [hs']
          simpa [inputTape] using hrec
      · intro hv
        cases hs : ρ 0 with
        | zero =>
          left
          simp [inputTape, hs, Sym.ofBool, Sym.toNat] at hv
          exact ⟨rfl, hv⟩
        | succ s' =>
          right
          refine ⟨s', rfl, ?_⟩
          rw [ih]
          simp only [envUpdate]
          norm_num
          simpa [inputTape, hs] using hv
    | true =>
      simp only [inputMatchForm, evalForm, evalTerm, termTwo, envUpdate]
      norm_num
      constructor
      · rintro (⟨h0, h1⟩ | ⟨s', hs', hall⟩)
        · simp [inputTape, h0, h1, Sym.ofBool, Sym.toNat]
        · have hrec := (ih (envUpdate (envUpdate ρ 2 s') 0 s')).mp hall
          simp only [envUpdate] at hrec
          norm_num at hrec
          rw [hs']
          simpa [inputTape] using hrec
      · intro hv
        cases hs : ρ 0 with
        | zero =>
          left
          simp [inputTape, hs, Sym.ofBool, Sym.toNat] at hv
          exact ⟨rfl, hv⟩
        | succ s' =>
          right
          refine ⟨s', rfl, ?_⟩
          rw [ih]
          simp only [envUpdate]
          norm_num
          simpa [inputTape, hs] using hv

/-- Prefix bit-string emitted by `encodeForm (inputMatchForm (false :: bs))`. -/
def inputBit0Prefix : List Bool :=
  [true, false, false] ++
  encodeForm (.and (.eq (.var 0) .zero) (.eq (.var 1) .one)) ++
  [true, true, false] ++ encodeNatBin 2 ++
  [false, true, true] ++
  encodeForm (.eq (.var 0) (.add (.var 2) .one)) ++
  [true, true, true] ++ encodeNatBin 0 ++
  [true, false, true] ++
  encodeForm (.eq (.var 0) (.var 2))

/-- Prefix bit-string emitted by `encodeForm (inputMatchForm (true :: bs))`. -/
def inputBit1Prefix : List Bool :=
  [true, false, false] ++
  encodeForm (.and (.eq (.var 0) .zero) (.eq (.var 1) termTwo)) ++
  [true, true, false] ++ encodeNatBin 2 ++
  [false, true, true] ++
  encodeForm (.eq (.var 0) (.add (.var 2) .one)) ++
  [true, true, true] ++ encodeNatBin 0 ++
  [true, false, true] ++
  encodeForm (.eq (.var 0) (.var 2))

/-- Prefix-homomorphism law for `inputMatchForm (false :: bs)`. -/
theorem encodeForm_inputMatchForm_false (bs : List Bool) :
    encodeForm (inputMatchForm (false :: bs)) =
      inputBit0Prefix ++ encodeForm (inputMatchForm bs) := by
  simp [inputMatchForm, inputBit0Prefix, encodeForm, List.append_assoc]

/-- Prefix-homomorphism law for `inputMatchForm (true :: bs)`. -/
theorem encodeForm_inputMatchForm_true (bs : List Bool) :
    encodeForm (inputMatchForm (true :: bs)) =
      inputBit1Prefix ++ encodeForm (inputMatchForm bs) := by
  simp [inputMatchForm, inputBit1Prefix, encodeForm, List.append_assoc]

/-- Linear size bound on `inputMatchForm x`. -/
theorem formSize_inputMatchForm_le (x : List Bool) :
    formSize (inputMatchForm x) ≤ 40 * x.length + 10 := by
  have h0 : Nat.log 2 0 = 0 := by decide
  have h1 : Nat.log 2 1 = 0 := by decide
  have h2 : Nat.log 2 2 = 1 := by decide
  induction x with
  | nil => simp [inputMatchForm, formSize, termSize, natBitLen, h1]
  | cons b bs ih =>
    cases b <;>
    · simp only [inputMatchForm, formSize, termSize, termTwo, natBitLen, h0, h1, h2,
        List.length_cons] at ih ⊢
      omega

/-- Formula asserting variable `v` equals the numeric code of symbol `s`. -/
def symEqForm (v : Nat) : Sym → PreForm
  | .blank => .eq (.var v) .zero
  | .bit0 => .eq (.var v) .one
  | .bit1 => .eq (.var v) termTwo

/-- Exact semantics of `symEqForm v s`. -/
theorem evalForm_symEqForm (v : Nat) (s : Sym) (ρ : Nat → Nat) :
    evalForm (symEqForm v s) ρ ↔ ρ v = s.toNat := by
  cases s <;> simp [symEqForm, evalForm, evalTerm, termTwo, Sym.toNat]

/-- Formula asserting `ρ vh' = moveHead (ρ vh) d`. -/
def dirMoveForm (vh vh' : Nat) : Dir → PreForm
  | .left => .or (.and (.eq (.var vh) .zero) (.eq (.var vh') .zero))
      (.eq (.var vh) (.add (.var vh') .one))
  | .stay => .eq (.var vh') (.var vh)
  | .right => .eq (.var vh') (.add (.var vh) .one)

/-- Exact semantics of `dirMoveForm vh vh' d`. -/
theorem evalForm_dirMoveForm (vh vh' : Nat) (d : Dir) (ρ : Nat → Nat) :
    evalForm (dirMoveForm vh vh' d) ρ ↔ ρ vh' = moveHead (ρ vh) d := by
  cases d with
  | left => simp only [dirMoveForm, evalForm, evalTerm, moveHead]; omega
  | stay => simp [dirMoveForm, evalForm, evalTerm, moveHead]
  | right => simp [dirMoveForm, evalForm, evalTerm, moveHead]

/-- Transition-rule matching formula over variables `20..29`:
`20=q, 21=q', 22=r0, 23=r1, 24=w0, 25=h0, 26=h0', 27=w1, 28=h1, 29=h1'`. -/
def transRuleForm (tr : Trans) : PreForm :=
  .and (eqVarConst 20 tr.src)
    (.and (eqVarConst 21 tr.dst)
      (.and (symEqForm 22 tr.read0)
        (.and (symEqForm 23 tr.read1)
          (.and (symEqForm 24 tr.write0)
            (.and (dirMoveForm 25 26 tr.dir0)
              (.and (symEqForm 27 tr.write1)
                (dirMoveForm 28 29 tr.dir1)))))))

/-- Exact semantics of `transRuleForm tr`. -/
theorem evalForm_transRuleForm (tr : Trans) (ρ : Nat → Nat) :
    evalForm (transRuleForm tr) ρ ↔
      ρ 20 = tr.src ∧ ρ 21 = tr.dst ∧
      ρ 22 = tr.read0.toNat ∧ ρ 23 = tr.read1.toNat ∧
      ρ 24 = tr.write0.toNat ∧ ρ 26 = moveHead (ρ 25) tr.dir0 ∧
      ρ 27 = tr.write1.toNat ∧ ρ 29 = moveHead (ρ 28) tr.dir1 := by
  simp only [transRuleForm, evalForm, evalForm_eqVarConst, evalForm_symEqForm,
    evalForm_dirMoveForm]

/-- Disjunction of `transRuleForm` across all transitions in `trs`. -/
def transListForm : List Trans → PreForm
  | [] => formFalse
  | tr :: trs => .or (transRuleForm tr) (transListForm trs)

/-- Exact semantics of `transListForm trs`. -/
theorem evalForm_transListForm (trs : List Trans) (ρ : Nat → Nat) :
    evalForm (transListForm trs) ρ ↔
      ∃ tr ∈ trs,
        ρ 20 = tr.src ∧ ρ 21 = tr.dst ∧
        ρ 22 = tr.read0.toNat ∧ ρ 23 = tr.read1.toNat ∧
        ρ 24 = tr.write0.toNat ∧ ρ 26 = moveHead (ρ 25) tr.dir0 ∧
        ρ 27 = tr.write1.toNat ∧ ρ 29 = moveHead (ρ 28) tr.dir1 := by
  induction trs with
  | nil => simp [transListForm]
  | cons tr rest ih =>
    simp only [transListForm, evalForm, evalForm_transRuleForm, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨t, hmem, ht⟩)
      · exact ⟨tr, Or.inl rfl, h⟩
      · exact ⟨t, Or.inr hmem, ht⟩
    · rintro ⟨t, rfl | hmem, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨t, hmem, ht⟩

/-- Linear size bound on `transListForm M.transitions` in terms of `machineTokens M`. -/
theorem formSize_transListForm_le (M : FR74Machine) :
    formSize (transListForm M.transitions) ≤ 120 * machineTokens M + 10 := by
  have hrule : ∀ tr : Trans,
      formSize (transRuleForm tr) + 1 ≤
        120 * (1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6) := by
    intro tr
    have hsrc : formSize (eqVarConst 20 tr.src) ≤ 25 * (natToBits tr.src).length + 25 := by
      have h1 := formSize_eqConstBits_le (natToBits tr.src)
      have h20 : natBitLen 20 = 5 := by decide
      have h0 : natBitLen 0 = 1 := by decide
      simp only [eqVarConst, show (20 : Nat) ≠ 0 by decide, ↓reduceIte, formSize, termSize,
        eqConst, h20, h0]
      omega
    have hdst : formSize (eqVarConst 21 tr.dst) ≤ 25 * (natToBits tr.dst).length + 25 := by
      have h1 := formSize_eqConstBits_le (natToBits tr.dst)
      have h21 : natBitLen 21 = 5 := by decide
      have h0 : natBitLen 0 = 1 := by decide
      simp only [eqVarConst, show (21 : Nat) ≠ 0 by decide, ↓reduceIte, formSize, termSize,
        eqConst, h21, h0]
      omega
    have hs22 : formSize (symEqForm 22 tr.read0) ≤ 12 := by cases tr.read0 <;> decide
    have hs23 : formSize (symEqForm 23 tr.read1) ≤ 12 := by cases tr.read1 <;> decide
    have hs24 : formSize (symEqForm 24 tr.write0) ≤ 12 := by cases tr.write0 <;> decide
    have hd25 : formSize (dirMoveForm 25 26 tr.dir0) ≤ 40 := by cases tr.dir0 <;> decide
    have hs27 : formSize (symEqForm 27 tr.write1) ≤ 12 := by cases tr.write1 <;> decide
    have hd28 : formSize (dirMoveForm 28 29 tr.dir1) ≤ 40 := by cases tr.dir1 <;> decide
    simp only [transRuleForm, formSize]
    omega
  have hlist : ∀ trs : List Trans,
      formSize (transListForm trs) ≤
        120 * (trs.map (fun tr =>
          1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6)).sum + 10 := by
    intro trs
    induction trs with
    | nil => simp [transListForm, formFalse, formSize, termSize]
    | cons tr rest ih =>
      simp only [transListForm, formSize, List.map_cons, List.sum_cons]
      have hr := hrule tr
      omega
  have hl := hlist M.transitions
  simp only [machineTokens]
  omega

/-! ## Section 7: `Nat.log`-Free Formula Size Upper Bounds -/

/-- For every variable index `v < 64`, `natBitLen v ≤ 6`. -/
theorem natBitLen_le_six {v : Nat} (h : v < 64) : natBitLen v ≤ 6 := by
  by_cases hv : v = 0
  · subst hv; simp [natBitLen]
  · have : Nat.log 2 v < 6 := Nat.log_lt_of_lt_pow hv (by omega)
    simp only [natBitLen]; omega

/-- Maximum variable index occurring (free or bound) in a term. -/
def maxVarTerm : PreTerm → Nat
  | .zero => 0
  | .one => 0
  | .var v => v
  | .add s t => max (maxVarTerm s) (maxVarTerm t)

/-- Maximum variable index occurring (free or bound) in a formula. -/
def maxVarForm : PreForm → Nat
  | .eq s t => max (maxVarTerm s) (maxVarTerm t)
  | .lt s t => max (maxVarTerm s) (maxVarTerm t)
  | .not φ => maxVarForm φ
  | .and φ ψ => max (maxVarForm φ) (maxVarForm ψ)
  | .or φ ψ => max (maxVarForm φ) (maxVarForm ψ)
  | .imp φ ψ => max (maxVarForm φ) (maxVarForm ψ)
  | .ex v φ => max v (maxVarForm φ)
  | .all v φ => max v (maxVarForm φ)

/-- `Nat.log`-free upper bound on `termSize` valid whenever all variable indices are `< 64`. -/
def termSizeUB : PreTerm → Nat
  | .zero => 1
  | .one => 1
  | .var _ => 7
  | .add s t => 1 + termSizeUB s + termSizeUB t

/-- `Nat.log`-free upper bound on `formSize` valid whenever all variable indices are `< 64`. -/
def formSizeUB : PreForm → Nat
  | .eq s t => 1 + termSizeUB s + termSizeUB t
  | .lt s t => 1 + termSizeUB s + termSizeUB t
  | .not φ => 1 + formSizeUB φ
  | .and φ ψ => 1 + formSizeUB φ + formSizeUB ψ
  | .or φ ψ => 1 + formSizeUB φ + formSizeUB ψ
  | .imp φ ψ => 1 + formSizeUB φ + formSizeUB ψ
  | .ex _ φ => 7 + formSizeUB φ
  | .all _ φ => 7 + formSizeUB φ

/-- `termSize t ≤ termSizeUB t` whenever every variable in `t` is `< 64`. -/
theorem termSize_le_termSizeUB {t : PreTerm} (h : maxVarTerm t < 64) :
    termSize t ≤ termSizeUB t := by
  induction t with
  | zero => simp [termSize, termSizeUB]
  | one => simp [termSize, termSizeUB]
  | var v =>
    have := natBitLen_le_six (by simpa [maxVarTerm] using h)
    simp only [termSize, termSizeUB]; omega
  | add s t ihs iht =>
    simp only [maxVarTerm, max_lt_iff] at h
    simp only [termSize, termSizeUB]
    have := ihs h.1; have := iht h.2; omega

/-- `formSize φ ≤ formSizeUB φ` whenever every variable in `φ` is `< 64`. -/
theorem formSize_le_formSizeUB {φ : PreForm} (h : maxVarForm φ < 64) :
    formSize φ ≤ formSizeUB φ := by
  induction φ with
  | eq s t =>
    simp only [maxVarForm, max_lt_iff] at h
    simp only [formSize, formSizeUB]
    have := termSize_le_termSizeUB h.1; have := termSize_le_termSizeUB h.2; omega
  | lt s t =>
    simp only [maxVarForm, max_lt_iff] at h
    simp only [formSize, formSizeUB]
    have := termSize_le_termSizeUB h.1; have := termSize_le_termSizeUB h.2; omega
  | not φ ih =>
    simp only [maxVarForm] at h; simp only [formSize, formSizeUB]; have := ih h; omega
  | and φ ψ ih1 ih2 =>
    simp only [maxVarForm, max_lt_iff] at h; simp only [formSize, formSizeUB]
    have := ih1 h.1; have := ih2 h.2; omega
  | or φ ψ ih1 ih2 =>
    simp only [maxVarForm, max_lt_iff] at h; simp only [formSize, formSizeUB]
    have := ih1 h.1; have := ih2 h.2; omega
  | imp φ ψ ih1 ih2 =>
    simp only [maxVarForm, max_lt_iff] at h; simp only [formSize, formSizeUB]
    have := ih1 h.1; have := ih2 h.2; omega
  | ex v φ ih =>
    simp only [maxVarForm, max_lt_iff] at h; simp only [formSize, formSizeUB]
    have := natBitLen_le_six h.1; have := ih h.2; omega
  | all v φ ih =>
    simp only [maxVarForm, max_lt_iff] at h; simp only [formSize, formSizeUB]
    have := natBitLen_le_six h.1; have := ih h.2; omega

/-- Every variable occurring in `powMultForm k` is `< 64`. -/
theorem maxVarForm_powMultForm (k : Nat) : maxVarForm (powMultForm k) < 64 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hb : maxVarForm powMultStepBody < 64 := by decide
    have hg : maxVarForm (bigOr powMultStepGuards) < 64 := by decide
    simp only [powMultForm, powMultStepWrap, reuseTuple, exList, allList, maxVarForm, max_lt_iff]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, hb, by decide, by decide, by decide, by decide, hg, ih⟩

/-- Linear `formSizeUB` bound on `powMultForm k`. -/
theorem formSizeUB_powMultForm_le (k : Nat) :
    formSizeUB (powMultForm k) ≤ 1200 * k + 60 := by
  have hstep : ∀ φ, formSizeUB (powMultStepWrap φ) = 70 + 1 + formSizeUB powMultStepBody +
      28 + 1 + formSizeUB (bigOr powMultStepGuards) + formSizeUB φ := by
    intro φ; simp [powMultStepWrap, reuseTuple, exList, allList, formSizeUB]; omega
  have hcoeff : 70 + 1 + formSizeUB powMultStepBody + 28 + 1 +
      formSizeUB (bigOr powMultStepGuards) ≤ 1200 := by
    decide
  have hbase : formSizeUB powMultBase ≤ 60 := by decide
  induction k with
  | zero => simpa [powMultForm] using hbase
  | succ k ih =>
    rw [powMultForm, hstep]
    omega

/-- Every variable occurring in `pow22Form k` is `< 64`. -/
theorem maxVarForm_pow22Form (k : Nat) : maxVarForm (pow22Form k) < 64 := by
  have hc : maxVarForm (bigAnd [.eq (.var 1) .zero, .eq (.var 2) .zero, .eq (.var 3) .zero]) < 64 := by
    decide
  have hp := maxVarForm_powMultForm k
  simp only [pow22Form, exList, maxVarForm, max_lt_iff]
  exact ⟨by decide, by decide, by decide, hc, hp⟩

/-- Every variable occurring in `modSmallForm k` is `< 64`. -/
theorem maxVarForm_modSmallForm (k : Nat) : maxVarForm (modSmallForm k) < 64 := by
  have h1 : maxVarForm (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1), .eq (.var 6) (.var 2),
      .lt .zero (.var 5), .lt (.var 6) (.var 5), .eq (.var 4) (.add (.var 9) (.var 6))]) < 64 := by decide
  have h2 : maxVarForm (bigAnd [.eq (.var 0) (.var 8), .eq (.var 1) (.var 5),
      .eq (.var 2) (.var 7), .eq (.var 3) (.var 9)]) < 64 := by decide
  have hp := maxVarForm_powMultForm k
  simp only [modSmallForm, exList, allList, maxVarForm, max_lt_iff]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    h1, by decide, by decide, by decide, by decide, h2, hp⟩

/-- Every variable occurring in `dividesSmallForm k` is `< 64`. -/
theorem maxVarForm_dividesSmallForm (k : Nat) : maxVarForm (dividesSmallForm k) < 64 := by
  have h1 : maxVarForm (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1), .lt .zero (.var 4)]) < 64 := by
    decide
  have h2 : maxVarForm (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
      .eq (.var 2) (.var 6), .eq (.var 3) (.var 5)]) < 64 := by decide
  have hp := maxVarForm_powMultForm k
  simp only [dividesSmallForm, exList, allList, maxVarForm, max_lt_iff]
  exact ⟨by decide, by decide, by decide, by decide, h1, by decide, by decide, by decide, by decide, h2, hp⟩

/-- Every variable occurring in `isPrimeForm k` is `< 64`. -/
theorem maxVarForm_isPrimeForm (k : Nat) : maxVarForm (isPrimeForm k) < 64 := by
  have hp := maxVarForm_powMultForm k
  have hd := maxVarForm_dividesSmallForm k
  have hc1 : maxVarForm (bigAnd [.eq (.var 0) (.var 5), .eq (.var 1) (.var 4),
      .eq (.var 2) .zero, .eq (.var 3) .zero]) < 64 := by decide
  simp only [isPrimeForm, exList, allList, maxVarForm, maxVarTerm, max_lt_iff]
  exact ⟨⟨⟨by decide, by decide⟩, by decide, by decide, ⟨by decide, by decide⟩,
    by decide, by decide, by decide, by decide, hc1, hp⟩,
    by decide, ⟨by decide, by decide⟩, by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
    by decide, by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, hd⟩

/-- Every variable occurring in `nextPrimeForm k` is `< 64`. -/
theorem maxVarForm_nextPrimeForm (k : Nat) : maxVarForm (nextPrimeForm k) < 64 := by
  have hp := maxVarForm_isPrimeForm k
  simp only [nextPrimeForm, reuseVar2, exList, maxVarForm, maxVarTerm, max_lt_iff]
  exact ⟨⟨by decide, by decide⟩,
    ⟨by decide, by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, hp⟩,
    ⟨by decide, by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, hp⟩⟩

/-- Linear `formSizeUB` bound on `pow22Form k`. -/
theorem formSizeUB_pow22Form_le (k : Nat) :
    formSizeUB (pow22Form k) ≤ 1200 * k + 150 := by
  have hp := formSizeUB_powMultForm_le k
  have hc : formSizeUB (exList [1, 2, 3]
      (.and (bigAnd [.eq (.var 1) .zero, .eq (.var 2) .zero, .eq (.var 3) .zero]) formTrue)) ≤ 90 := by
    decide
  simp only [pow22Form, exList, formSizeUB] at hc ⊢
  omega

/-- Linear `formSizeUB` bound on `modSmallForm k`. -/
theorem formSizeUB_modSmallForm_le (k : Nat) :
    formSizeUB (modSmallForm k) ≤ 1200 * k + 300 := by
  have hp := formSizeUB_powMultForm_le k
  have hc : formSizeUB (exList [4, 5, 6, 7, 8, 9]
      (.and (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1), .eq (.var 6) (.var 2),
        .lt .zero (.var 5), .lt (.var 6) (.var 5), .eq (.var 4) (.add (.var 9) (.var 6))])
      (allList [0, 1, 2, 3]
        (.imp (bigAnd [.eq (.var 0) (.var 8), .eq (.var 1) (.var 5),
          .eq (.var 2) (.var 7), .eq (.var 3) (.var 9)]) formTrue)))) ≤ 240 := by decide
  simp only [modSmallForm, exList, allList, formSizeUB] at hc ⊢
  omega

/-- Linear `formSizeUB` bound on `dividesSmallForm k`. -/
theorem formSizeUB_dividesSmallForm_le (k : Nat) :
    formSizeUB (dividesSmallForm k) ≤ 1200 * k + 250 := by
  have hp := formSizeUB_powMultForm_le k
  have hc : formSizeUB (exList [4, 5, 6, 7]
      (.and (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1), .lt .zero (.var 4)])
      (allList [0, 1, 2, 3]
        (.imp (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
          .eq (.var 2) (.var 6), .eq (.var 3) (.var 5)]) formTrue)))) ≤ 190 := by decide
  simp only [dividesSmallForm, exList, allList, formSizeUB] at hc ⊢
  omega

/-- Linear `formSizeUB` bound on `isPrimeForm k`. -/
theorem formSizeUB_isPrimeForm_le (k : Nat) :
    formSizeUB (isPrimeForm k) ≤ 2400 * k + 600 := by
  have hp := formSizeUB_powMultForm_le k
  have hd := formSizeUB_dividesSmallForm_le k
  have hc : formSizeUB (bigAnd [.lt .one (.var 0),
      exList [4, 5] (.and (.eq (.var 4) (.var 0))
        (allList [0, 1, 2, 3] (.imp (bigAnd [.eq (.var 0) (.var 5), .eq (.var 1) (.var 4),
          .eq (.var 2) .zero, .eq (.var 3) .zero]) formTrue))),
      .ex 4 (.and (.eq (.var 4) (.var 0))
        (.all 5 (.imp (.and (.lt .one (.var 5)) (.lt (.var 5) (.var 4)))
          (.not (allList [0, 1] (.imp (.and (.eq (.var 0) (.var 5))
            (.eq (.var 1) (.var 4))) formTrue))))))]) ≤ 290 := by
    decide
  simp only [isPrimeForm, bigAnd, exList, allList, formSizeUB] at hc ⊢
  omega

/-- Linear `formSizeUB` bound on `nextPrimeForm k`. -/
theorem formSizeUB_nextPrimeForm_le (k : Nat) :
    formSizeUB (nextPrimeForm k) ≤ 4800 * k + 1400 := by
  have hp := formSizeUB_isPrimeForm_le k
  have hc : formSizeUB (.and (.lt (.var 0) (.var 1))
      (.and
        (exList [14, 15] (.and (.and (.eq (.var 14) (.var 0)) (.eq (.var 15) (.var 1)))
          (reuseVar2 0 (.var 14) (.var 15) formTrue)))
        (exList [14, 15] (.and (.and (.eq (.var 14) (.var 0)) (.eq (.var 15) (.var 1)))
          (.all 0 (.imp (.and (.lt (.var 14) (.var 0)) (.lt (.var 0) (.var 15))) (.not formTrue))))))) ≤ 200 := by
    decide
  simp only [nextPrimeForm, reuseVar2, exList, formSizeUB] at hc ⊢
  omega

/-- Uniform `formSizeUB` bound on `bigOr fs`. -/
theorem formSizeUB_bigOr_le (B : Nat) (fs : List PreForm)
    (h : ∀ φ ∈ fs, formSizeUB φ ≤ B) :
    formSizeUB (bigOr fs) ≤ (B + 1) * fs.length + 4 := by
  induction fs with
  | nil => simp [bigOr]; decide
  | cons φ rest ih =>
    have hφ := h φ (by simp)
    cases rest with
    | nil => simp [bigOr]; omega
    | cons ψ tail =>
      have hih := ih (fun χ hχ => h χ (List.mem_cons_of_mem φ hχ))
      simp only [List.length_cons] at hih
      have hmul : (B + 1) * (tail.length + 2) = (B + 1) * (tail.length + 1) + (B + 1) := by ring
      show 1 + formSizeUB φ + formSizeUB (bigOr (ψ :: tail)) ≤ (B + 1) * (tail.length + 2) + 4
      omega

/-- Every variable in `bigOr fs` is `< 64` whenever every disjunct satisfies the same bound. -/
theorem maxVarForm_bigOr_lt (fs : List PreForm) (h : ∀ φ ∈ fs, maxVarForm φ < 64) :
    maxVarForm (bigOr fs) < 64 := by
  induction fs with
  | nil => decide
  | cons φ rest ih =>
    have hφ := h φ (by simp)
    cases rest with
    | nil => simpa [bigOr] using hφ
    | cons ψ tail =>
      exact max_lt hφ (ih (fun χ hχ => h χ (List.mem_cons_of_mem φ hχ)))

end PNP.FR74Presburger
