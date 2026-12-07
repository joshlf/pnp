/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BHL95SparseTallyAndCRTHashingCore

/-!
# Buhrman–Hemaspaandra–Longpré (1995): `SPARSE ≤_c^p TALLY` & Reduction-Closure Equalities

This module formalizes the flagship positive theorems of Harry Buhrman, Edith Hemaspaandra, and
Luc Longpré (1995), *"SPARSE Reduces Conjunctively to TALLY"*, *SIAM Journal on Computing*
**24**(3):673–681 (`doi:10.1137/0224044`; preliminary version by H. Buhrman, L. Longpré, and
E. Spaan in *8th IEEE SCT '93*, pp. 208–214, `doi:10.1109/sct.1993.336525`).

## Contents

1. **Section 1 (Flagship Theorem 1 — `SPARSE ≤_c^p TALLY` and `NP` Preservation):**
   Constructs the explicit tally language `bhl95Tally S p ⊆ {1}^*` and concrete polynomial-time
   `WordProg` query generator `bhl95QueryList p` emitting `p(|x|) · |x| + 1` unary queries
   `1^{⟨|x|, i, wordToNat x mod p_i⟩}`, proving `bhl95_sparse_conj_reduces_to_tally` and
   `bhl95_tally_in_np_of_sparse_in_np` (`S ∈ NP ∩ SPARSE ⇒ T_S ∈ NP ∩ TALLY`).
2. **Section 2 (Flagship Theorem 2 — Reduction-Closure Equalities & `P/poly` Equivalence):**
   Proves `R_c(SPARSE) = R_c(TALLY)` (`bhl95_conj_closure_sparse_iff_tally`), `≤_{tt}^p ⊆ ≤_T^p`
   (`PolyTTRed.toTuring`), the five-way non-uniform equivalence
   `P/poly = R_{tt}(TALLY) = R_{tt}(SPARSE) = R_T(TALLY) = R_T(SPARSE)`
   (`bhl95_five_way_ppoly_equivalence`), `R_{tt}(SPARSE) = R_{tt}(TALLY)`
   (`bhl95_tt_closure_sparse_iff_tally`), and `R_T(SPARSE) = R_T(TALLY)`
   (`bhl95_turing_closure_sparse_iff_tally`).
3. **Section 3 (Co-Sparse Duality & Class-Hardness Collapse Bridge):**
   Proves De Morgan co-sparse duality `Sᶜ ≤_d^p T_Sᶜ` and `Sᶜ ≤_{tt}^p T_S`
   (`bhl95_co_sparse_disj_to_tally`), sparse-vs-tally hardness equivalence for any complexity class
   `𝒞` (`bhl95_hard_sparse_iff_hard_tally`), and `NP` conjunctive completeness preservation
   (`bhl95_np_conj_complete_sparse_iff_tally`).
-/

namespace PNP.BHL95

open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Flagship Theorem 1 (`SPARSE ≤_c^p TALLY` and `NP` Preservation) -/

/-- Exact tally language `T_S ⊆ {1}^*` constructed from a sparse language `S` with sparsity
polynomial `p`: `1^{⟨n, i, r⟩} ∈ T_S` iff `i < p(n) · n + 1`, `r < p_i`, and some `y ∈ S ∩ {0,1}^n`
satisfies `wordToNat y ≡ r (mod p_i)`. -/
noncomputable def bhl95Tally (S : Lang) (p : PolyBound) (x : Word) : Bool :=
  decide (isUnary x = true ∧
    ∃ n i r : Nat, x.length = pair3 n i r ∧
      i < p.eval n * n + 1 ∧
      r < Nat.nth Nat.Prime i ∧
      ∃ y : Word, y.length = n ∧ S y = true ∧ wordToNat y % Nat.nth Nat.Prime i = r)

/-- `bhl95Tally S p` is always a tally language (`⊆ {1}^*`). -/
theorem bhl95Tally_isTally (S : Lang) (p : PolyBound) : IsTally (bhl95Tally S p) := by
  intro x hx
  simp only [bhl95Tally, decide_eq_true_eq] at hx
  exact hx.1

/-- Membership characterization of `bhl95Tally S p` at a canonical triple query `1^{⟨n, i, r⟩}`. -/
theorem bhl95Tally_unary_pair3_iff (S : Lang) (p : PolyBound) {n i r : Nat}
    (hi : i < p.eval n * n + 1) (hr : r < Nat.nth Nat.Prime i) :
    bhl95Tally S p (unary (pair3 n i r)) = true ↔
      ∃ y : Word, y.length = n ∧ S y = true ∧ wordToNat y % Nat.nth Nat.Prime i = r := by
  simp only [bhl95Tally, decide_eq_true_eq, isUnary_unary, unary_length, true_and]
  constructor
  · rintro ⟨n', i', r', heq, _, _, hy⟩
    obtain ⟨rfl, rfl, rfl⟩ := pair3_injective heq
    exact hy
  · intro hy
    exact ⟨n, i, r, rfl, hi, hr, hy⟩

/-- Exact list of `p(|x|) · |x| + 1` unary queries emitted by the BHL95 conjunctive reduction. -/
noncomputable def bhl95QueryList (p : PolyBound) (x : Word) : List Word :=
  (List.range (p.eval x.length * x.length + 1)).map fun i =>
    unary (pair3 x.length i (wordToNat x % Nat.nth Nat.Prime i))

/-- Exact query-count identity `(bhl95QueryList p x).length = p(|x|) · |x| + 1`. -/
theorem bhl95QueryList_length (p : PolyBound) (x : Word) :
    (bhl95QueryList p x).length = p.eval x.length * x.length + 1 := by
  simp [bhl95QueryList]

/-- Concrete `WordProg` computing the unary prime search bound `8 * (|ei| + 3) ^ 2`. -/
def primeBoundProg (ei : WordProg) : WordProg :=
  .letIn (wpConcat ei (.const (unary 3)))
    (unaryMulProg (.const (unary 8)) (unaryMulProg (.var 0) (.var 0)))

/-- `RunsIn` specification for `primeBoundProg`. -/
theorem RunsIn.primeBound {ei : WordProg} {env : List Word} {i ci : Nat}
    (hi : RunsIn ei env (unary i) ci) :
    RunsIn (primeBoundProg ei) env (unary (8 * (i + 3) ^ 2))
      (ci + 200 * (i + 3) ^ 4 + 200) := by
  have hplus := RunsIn.binOp .concat hi (RunsIn.const (unary 3) env)
  simp only [evalBinOp] at hplus
  rw [← unary_add] at hplus
  let s := i + 3
  let env1 := unary s :: env
  have hv0 : RunsIn (.var 0) env1 (unary s) (s + 1) := by
    simpa [env1, unary_length] using RunsIn.var 0 env1
  have hsq := RunsIn.unaryMul hv0 hv0
  have h8 : RunsIn (.const (unary 8)) env1 (unary 8) 9 := by
    simpa [unary_length] using RunsIn.const (unary 8) env1
  have hmul := RunsIn.unaryMul h8 hsq
  have htot := RunsIn.letIn hplus hmul
  have heq : 8 * (s * s) = 8 * (i + 3) ^ 2 := by dsimp [s]; ring
  rw [heq] at htot
  refine htot.mono ?_
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hs3 : s * s * s ≤ s ^ 4 := by
    have h4 : s ^ 4 = s * (s * s * s) := by ring
    rw [h4]; exact Nat.le_mul_of_pos_left _ hs1
  have hs24 : s * s ≤ s ^ 4 := by
    have h4 : s ^ 4 = (s * s) * (s * s) := by ring
    rw [h4]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hs1 hs1)
  have hs14 : s ≤ s ^ 4 := by
    have h4 : s ^ 4 = s * (s * s * s) := by ring
    rw [h4]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hs1 hs1) hs1)
  have h14 : 1 ≤ s ^ 4 := Nat.one_le_pow 4 s hs1
  simp only [unary_length]
  dsimp only [s] at hs3 hs24 hs14 h14 ⊢
  nlinarith

/-- Uniform constant-factor bound for `unaryPowProg e d`. -/
theorem RunsIn.unaryPow_unif {e : WordProg} {env : List Word} {a ce : Nat}
    (he : RunsIn e env (unary a) ce) (d : Nat) :
    RunsIn (unaryPowProg e d) env (unary (a ^ d))
      ((18 * d + 2) * (ce + 1) * (a + 1) ^ (2 * d + 2)) := by
  induction d with
  | zero =>
    have hc : RunsIn (.const [true]) env (unary 1) 2 := by
      simpa [unary] using RunsIn.const [true] env
    have h1 : 1 ≤ (a + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact hc.mono (by simp only [Nat.mul_zero, Nat.zero_add]; nlinarith)
  | succ d ih =>
    have hm := RunsIn.unaryMul he ih; rw [← Nat.pow_succ'] at hm
    refine hm.mono ?_
    let P := (a + 1) ^ (2 * (d + 1) + 2)
    let C := 18 * d + 2
    have hp1 : (a + 1) ^ (2 * d + 2) ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
    have hpa : a ^ d ≤ (a + 1) ^ (2 * d) := le_trans (Nat.pow_le_pow_left (by omega) d)
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow2 : a * a * a ^ d ≤ P := by
      have h1 : a * a * a ^ d ≤ (a + 1) * (a + 1) * (a + 1) ^ (2 * d) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ a)) hpa
      have h2 : (a + 1) * (a + 1) * (a + 1) ^ (2 * d) = (a + 1) ^ (2 * d + 2) := by
        rw [Nat.pow_add, Nat.pow_two]; ring
      omega
    have hpow1 : a * a ^ d ≤ P := by
      have h1 : a * a ^ d ≤ (a + 1) * (a + 1) ^ (2 * d) := Nat.mul_le_mul (Nat.le_succ a) hpa
      have h2 : (a + 1) * (a + 1) ^ (2 * d) = (a + 1) ^ (2 * d + 1) := by rw [Nat.pow_succ']
      have h3 : (a + 1) ^ (2 * d + 1) ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlin : a ≤ P :=
      le_trans (Nat.le_succ a)
        (by simpa [P] using Nat.pow_le_pow_right (by omega : 1 ≤ a + 1) (by omega : 1 ≤ 2 * (d + 1) + 2))
    have hone : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hC1 : C * (ce + 1) * (a + 1) ^ (2 * d + 2) ≤ C * (ce + 1) * P :=
      Nat.mul_le_mul_left _ hp1
    have hceP : ce ≤ (ce + 1) * P := by nlinarith
    have h17 : ce + (2 * a * a * a ^ d + 3 * a * a ^ d + 5 * a + 6) ≤ (ce + 1) * P + 16 * P := by
      have : 2 * a * a * a ^ d = 2 * (a * a * a ^ d) := by ring
      have : 3 * a * a ^ d = 3 * (a * a ^ d) := by ring
      omega
    have h16 : (ce + 1) * P + 16 * P ≤ 18 * (ce + 1) * P := by
      have : 16 * P ≤ 16 * (ce + 1) * P := Nat.mul_le_mul_right P (by omega)
      have : 18 * (ce + 1) * P = (ce + 1) * P + 16 * (ce + 1) * P + (ce + 1) * P := by ring
      omega
    have hsplit : (18 * (d + 1) + 2) * (ce + 1) * P = C * (ce + 1) * P + 18 * (ce + 1) * P := by
      dsimp [C]; ring
    dsimp only [P, C] at hsplit hC1 h17 h16 ⊢
    omega

/-- Uniform constant-factor bound for `polyEvalProg B e`. -/
def polyEvalConst (B : PolyBound) : Nat :=
  (18 * B.deg + 2) * 6 + 2 * B.coeff * B.coeff + 9 * B.coeff + 15

/-- Uniform `RunsIn` specification for `polyEvalProg B e` with explicit constant `polyEvalConst B`. -/
theorem RunsIn.polyEval_unif (B : PolyBound) {e : WordProg} {env : List Word} {a ce : Nat}
    (he : RunsIn e env (unary a) ce) :
    RunsIn (polyEvalProg B e) env (unary (B.eval a))
      (polyEvalConst B * (ce + 1) * (a + 2) ^ (2 * B.deg + 3)) := by
  have hplus : RunsIn (wpConcat e (.const [true])) env (unary (a + 1)) (ce + a + 4) := by
    have hc := RunsIn.binOp .concat he (RunsIn.const [true] env)
    simp only [evalBinOp] at hc; rw [unary_append_true] at hc
    exact hc.mono (by simp only [unary_length, List.length_cons, List.length_nil]; omega)
  have hpow := RunsIn.unaryPow_unif hplus B.deg
  have hcoeff : RunsIn (.const (unary B.coeff)) env (unary B.coeff) (B.coeff + 1) := by
    simpa [unary_length] using RunsIn.const (unary B.coeff) env
  have hm := RunsIn.unaryMul hcoeff hpow
  refine hm.mono ?_
  let Q := (a + 2) ^ (2 * B.deg + 3)
  let C := 18 * B.deg + 2
  let M := 2 * B.coeff * B.coeff + 9 * B.coeff + 15
  have hle1 : ce + a + 4 + 1 ≤ 6 * (ce + 1) * (a + 2) := by nlinarith
  have hpow_step : (ce + a + 4 + 1) * (a + 1 + 1) ^ (2 * B.deg + 2) ≤ 6 * ((ce + 1) * Q) := by
    calc (ce + a + 4 + 1) * (a + 1 + 1) ^ (2 * B.deg + 2)
        ≤ (6 * (ce + 1) * (a + 2)) * (a + 2) ^ (2 * B.deg + 2) := Nat.mul_le_mul_right _ hle1
      _ = 6 * ((ce + 1) * Q) := by dsimp [Q]; rw [Nat.pow_succ']; ring
  have hbd : (a + 1) ^ B.deg ≤ Q :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
  have hone : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hCmul : C * (ce + a + 4 + 1) * (a + 1 + 1) ^ (2 * B.deg + 2) ≤ C * 6 * (ce + 1) * Q := by
    rw [Nat.mul_assoc C, Nat.mul_assoc (C * 6), Nat.mul_assoc C 6]
    exact Nat.mul_le_mul_left C hpow_step
  have hB2 : (2 * B.coeff * B.coeff + 3 * B.coeff) * (a + 1) ^ B.deg ≤
      (2 * B.coeff * B.coeff + 3 * B.coeff) * Q := Nat.mul_le_mul_left _ hbd
  have hrest : (B.coeff + 1) + 2 * B.coeff * B.coeff * (a + 1) ^ B.deg +
      3 * B.coeff * (a + 1) ^ B.deg + 5 * B.coeff + 6 ≤ M * Q := by
    have hassoc : 2 * B.coeff * B.coeff * (a + 1) ^ B.deg + 3 * B.coeff * (a + 1) ^ B.deg =
        (2 * B.coeff * B.coeff + 3 * B.coeff) * (a + 1) ^ B.deg := by ring
    have hlin : (6 * B.coeff + 7) ≤ (6 * B.coeff + 15) * Q := by nlinarith
    have hMsplit : M * Q = (2 * B.coeff * B.coeff + 3 * B.coeff) * Q + (6 * B.coeff + 15) * Q := by
      dsimp [M]; ring
    omega
  have hMQ : M * Q ≤ M * (ce + 1) * Q :=
    Nat.mul_le_mul_right Q (Nat.le_mul_of_pos_right M (by omega))
  have hsplit : polyEvalConst B * (ce + 1) * Q = C * 6 * (ce + 1) * Q + M * (ce + 1) * Q := by
    dsimp [polyEvalConst, C, M]; ring
  dsimp only [Q, C, M] at hsplit hCmul hrest hMQ ⊢
  omega

private theorem pair3_le_of_le {a b c U : Nat}
    (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ U) (hU : 1 ≤ U) :
    pair3 a b c ≤ 120 * U ^ 4 := by
  have hU2 : U ^ 2 = U * U := Nat.pow_two U
  have hU4 : U ^ 4 = U ^ 2 * U ^ 2 := by ring
  have h1 : 1 ≤ U ^ 2 := Nat.one_le_pow 2 U hU
  have hbc : pairNat b c ≤ 8 * U ^ 2 := by
    unfold pairNat; rw [hU2]; nlinarith
  have ha2 : a ≤ U ^ 2 := by rw [hU2]; nlinarith
  unfold pair3
  generalize pairNat b c = bc at hbc ⊢
  unfold pairNat
  rw [hU4]; nlinarith

private def polyEvalCostBound (B : PolyBound) : PolyBound :=
  ⟨polyEvalConst B * 2 ^ (2 * B.deg + 6) + 20 * (B.coeff + 1) ^ 2 + 200, 3 * B.deg + 8⟩

private theorem polyEval_mul_cost_le (B : PolyBound) {k m : Nat} (hkm : k ≤ m) :
    polyEvalConst B * (2 * k + 3) * (k + 2) ^ (2 * B.deg + 3) +
      (2 * B.eval k * B.eval k * k + 3 * B.eval k * k + 6 * B.eval k +
        2 * (B.eval k * k) + 10) ≤ (polyEvalCostBound B).eval m := by
  have hbm : B.eval k ≤ B.eval m := B.eval_mono hkm
  have h1 : 2 * k + 3 ≤ 3 * (m + 1) := by omega
  have h2 : (k + 2) ^ (2 * B.deg + 3) ≤ 2 ^ (2 * B.deg + 3) * (m + 1) ^ (2 * B.deg + 3) := by
    calc (k + 2) ^ (2 * B.deg + 3)
        ≤ (2 * (m + 1)) ^ (2 * B.deg + 3) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (2 * B.deg + 3) * (m + 1) ^ (2 * B.deg + 3) := Nat.mul_pow _ _ _
  have h3 : (2 * k + 3) * (k + 2) ^ (2 * B.deg + 3) ≤
      2 ^ (2 * B.deg + 6) * (m + 1) ^ (3 * B.deg + 8) := by
    have ha : (3 * (m + 1)) * (2 ^ (2 * B.deg + 3) * (m + 1) ^ (2 * B.deg + 3)) ≤
        (4 * (m + 1)) * (2 ^ (2 * B.deg + 3) * (m + 1) ^ (2 * B.deg + 3)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hb : (4 * (m + 1)) * (2 ^ (2 * B.deg + 3) * (m + 1) ^ (2 * B.deg + 3)) =
        2 ^ (2 * B.deg + 5) * (m + 1) ^ (2 * B.deg + 4) := by
      have h25 : 2 ^ (2 * B.deg + 5) = 4 * 2 ^ (2 * B.deg + 3) := by rw [Nat.pow_add]; ring
      have hm4 : (m + 1) ^ (2 * B.deg + 4) = (m + 1) * (m + 1) ^ (2 * B.deg + 3) := Nat.pow_succ'
      rw [h25, hm4]; ring
    have hc : 2 ^ (2 * B.deg + 5) * (m + 1) ^ (2 * B.deg + 4) ≤
        2 ^ (2 * B.deg + 6) * (m + 1) ^ (3 * B.deg + 8) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega))
    exact le_trans (Nat.mul_le_mul h1 h2) (le_trans ha (le_trans (le_of_eq hb) hc))
  have h4 : polyEvalConst B * (2 * k + 3) * (k + 2) ^ (2 * B.deg + 3) ≤
      polyEvalConst B * 2 ^ (2 * B.deg + 6) * (m + 1) ^ (3 * B.deg + 8) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h3
  have hd1 : (m + 1) ^ (2 * B.deg + 1) ≤ (m + 1) ^ (3 * B.deg + 8) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hd0 : 1 ≤ (m + 1) ^ (3 * B.deg + 8) := Nat.one_le_pow _ _ (by omega)
  have hBsq : B.eval k * B.eval k * k ≤ (B.coeff + 1) ^ 2 * (m + 1) ^ (3 * B.deg + 8) := by
    have hle : B.eval k * B.eval k * k ≤ B.eval m * B.eval m * m :=
      Nat.mul_le_mul (Nat.mul_le_mul hbm hbm) hkm
    have heq : B.eval m * B.eval m * m = B.coeff * B.coeff * ((m + 1) ^ B.deg * (m + 1) ^ B.deg * m) := by
      simp only [PolyBound.eval]; ring
    have hpw : (m + 1) ^ B.deg * (m + 1) ^ B.deg * m ≤ (m + 1) ^ (2 * B.deg + 1) := by
      have : (m + 1) ^ (2 * B.deg + 1) = (m + 1) ^ B.deg * (m + 1) ^ B.deg * (m + 1) := by
        rw [Nat.pow_succ, Nat.two_mul, Nat.pow_add]
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ m)
    exact le_trans hle (by rw [heq]; exact Nat.mul_le_mul (by nlinarith) (le_trans hpw hd1))
  have hBm1 : B.eval k * k ≤ (B.coeff + 1) ^ 2 * (m + 1) ^ (3 * B.deg + 8) := by
    have hle : B.eval k * k ≤ B.eval m * m := Nat.mul_le_mul hbm hkm
    have heq : B.eval m * m = B.coeff * ((m + 1) ^ B.deg * m) := by simp only [PolyBound.eval]; ring
    have hpw : (m + 1) ^ B.deg * m ≤ (m + 1) ^ (2 * B.deg + 1) := by
      have h1' : (m + 1) ^ B.deg * m ≤ (m + 1) ^ B.deg * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
      have h2' : (m + 1) ^ B.deg * (m + 1) = (m + 1) ^ (B.deg + 1) := (Nat.pow_succ _ _).symm
      have h3' : (m + 1) ^ (B.deg + 1) ≤ (m + 1) ^ (2 * B.deg + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact le_trans hle (by rw [heq]; exact Nat.mul_le_mul (by nlinarith) (le_trans hpw hd1))
  have hB1 : B.eval k ≤ (B.coeff + 1) ^ 2 * (m + 1) ^ (3 * B.deg + 8) :=
    le_trans hbm (Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega)))
  have hrhs : (polyEvalCostBound B).eval m =
      (polyEvalConst B * 2 ^ (2 * B.deg + 6) + 20 * (B.coeff + 1) ^ 2 + 200) *
        (m + 1) ^ (3 * B.deg + 8) := rfl
  rw [hrhs]
  have h2B : 2 * B.eval k * B.eval k * k = 2 * (B.eval k * B.eval k * k) := by ring
  have h3B : 3 * B.eval k * k = 3 * (B.eval k * k) := by ring
  nlinarith [h4, hBsq, hBm1, hB1, hd0]

/-- Concrete `WordProg` computing `encodeWordList (bhl95QueryList p x)` on input `[x]`. -/
def bhl95QueryListProg (p : PolyBound) : WordProg :=
  .letIn (wpLen (.var 0))
    (.letIn (wpConcat (unaryMulProg (polyEvalProg p (.var 0)) (.var 0)) (.const [true]))
      (.iter (.var 0) (.const [])
        (.letIn (nthPrimeProg (.var 1) (primeBoundProg (.var 1)))
          (.letIn (valModProg (.var 5) (.var 0))
            (.letIn (pair3Prog (.var 5) (.var 3) (.var 0))
              (wpConcat (.var 3) (encodePairProg (.var 0) (.const []))))))))

private def bhl95QueryStepProg : WordProg :=
  .letIn (nthPrimeProg (.var 1) (primeBoundProg (.var 1)))
    (.letIn (valModProg (.var 5) (.var 0))
      (.letIn (pair3Prog (.var 5) (.var 3) (.var 0))
        (wpConcat (.var 3) (encodePairProg (.var 0) (.const [])))))

private theorem bhl95QueryList_step_runsIn (x : Word) (qCnt U idx : Nat)
    (hidx : idx < qCnt) (hqU : qCnt + 3 ≤ U) (hnU : x.length ≤ U)
    (hbdU : 8 * (idx + 3) ^ 2 ≤ U) :
    let mkQ : Nat → Word := fun i => unary (pair3 x.length i (wordToNat x % Nat.nth Nat.Prime i))
    let inv : Nat → Word := fun k => encodeWordList ((List.range k).map mkQ)
    let env2 : List Word := [unary qCnt, unary x.length, x]
    (∀ i < qCnt, (mkQ i).length ≤ 120 * U ^ 4) →
    RunsIn bhl95QueryStepProg (inv idx :: unary idx :: env2) (inv (idx + 1)) (600000 * U ^ 6) := by
  intro mkQ inv env2 hqlen
  have hU1 : 1 ≤ U := by omega
  have hU16 : U ≤ U ^ 6 := by simpa using Nat.pow_le_pow_right hU1 (by omega : 1 ≤ 6)
  have hU26 : U ^ 2 ≤ U ^ 6 := Nat.pow_le_pow_right hU1 (by omega)
  have hU46 : U ^ 4 ≤ U ^ 6 := Nat.pow_le_pow_right hU1 (by omega)
  have hU56 : U ^ 5 ≤ U ^ 6 := Nat.pow_le_pow_right hU1 (by omega)
  have h16 : 1 ≤ U ^ 6 := Nat.one_le_pow 6 U hU1
  let senv := inv idx :: unary idx :: env2
  let bound := 8 * (idx + 3) ^ 2
  let p_i := Nat.nth Nat.Prime idx
  let rem := wordToNat x % p_i
  let q := mkQ idx
  have hinf : Set.Infinite {q : Nat | Nat.Prime q} := Nat.infinite_setOfPred_prime
  have hp_pos : 0 < p_i := (Nat.nth_mem_of_infinite hinf idx).pos
  have hpi_le_bd : p_i ≤ bound := nthPrime_le idx
  have hpi_U : p_i ≤ U := le_trans hpi_le_bd hbdU
  have hrem_U : rem ≤ U := le_trans (Nat.le_of_lt (Nat.mod_lt _ hp_pos)) hpi_U
  have hv1 : RunsIn (.var 1) senv (unary idx) (idx + 1) := by
    simpa [senv, unary_length] using RunsIn.var 1 senv
  have hpb := RunsIn.primeBound hv1
  have hnp := RunsIn.nthPrime hv1 hpb hpi_le_bd
  let senv1 := unary p_i :: senv
  have hv5_1 : RunsIn (.var 5) senv1 x (x.length + 1) := by
    simpa [senv1, senv, env2] using RunsIn.var 5 senv1
  have hv0_1' : RunsIn (.var 0) senv1 (unary p_i) (p_i + 1) := by
    simpa [senv1, unary_length] using RunsIn.var 0 senv1
  have hvm := RunsIn.valMod hv5_1 hv0_1' hp_pos
  let senv2 := unary rem :: senv1
  have hv5_2 : RunsIn (.var 5) senv2 (unary x.length) (x.length + 1) := by
    simpa [senv2, senv1, senv, env2, unary_length] using RunsIn.var 5 senv2
  have hv3_2 : RunsIn (.var 3) senv2 (unary idx) (idx + 1) := by
    simpa [senv2, senv1, senv, unary_length] using RunsIn.var 3 senv2
  have hv0_2' : RunsIn (.var 0) senv2 (unary rem) (rem + 1) := by
    simpa [senv2, unary_length] using RunsIn.var 0 senv2
  have hp3 := RunsIn.pair3 hv5_2 hv3_2 hv0_2'
  let senv3 := q :: senv2
  have hv3_3 : RunsIn (.var 3) senv3 (inv idx) ((inv idx).length + 1) := by
    simpa [senv3, senv2, senv1, senv] using RunsIn.var 3 senv3
  have hv0_3 : RunsIn (.var 0) senv3 q (q.length + 1) := by
    simpa [senv3] using RunsIn.var 0 senv3
  have henc := RunsIn.encodePair hv0_3 (RunsIn.const [] senv3)
  have hcat := RunsIn.binOp .concat hv3_3 henc
  simp only [evalBinOp] at hcat
  have hstep_val : inv idx ++ BHL95.encodePair q [] = inv (idx + 1) := by
    have h1 : BHL95.encodePair q [] = encodeWordList [q] := by
      simp [BHL95.encodePair, encodeWordList]
    rw [h1, ← encodeWordList_append]
    simp only [inv, List.range_succ, List.map_append, List.map_singleton, q]
  rw [hstep_val] at hcat
  have hstep_tot := RunsIn.letIn hnp (RunsIn.letIn hvm (RunsIn.letIn hp3 hcat))
  refine hstep_tot.mono ?_
  have hacc_le : (inv idx).length ≤ 250 * U ^ 5 := by
    have hlen_le := encodeWordList_length_le ((List.range idx).map mkQ) (120 * U ^ 4) (fun w hw => by
      rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
      exact hqlen i (lt_trans (List.mem_range.mp hi) hidx))
    simp only [List.length_map, List.length_range] at hlen_le
    have hU5 : U ^ 5 = U * U ^ 4 := Nat.pow_succ'
    have h1U4 : 1 ≤ U ^ 4 := Nat.one_le_pow 4 U hU1
    have hmul : idx * (2 * (120 * U ^ 4) + 1) ≤ U * (250 * U ^ 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hq_le : q.length ≤ 120 * U ^ 4 := hqlen idx hidx
  have hbd5 : (bound + 2) ^ 5 ≤ 32 * U ^ 5 :=
    le_trans (Nat.pow_le_pow_left (by omega : bound + 2 ≤ 2 * U) 5) (by ring_nf; exact le_refl _)
  have hi4 : (idx + 3) ^ 4 ≤ U ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hsum6 : (x.length + idx + rem + 1) ^ 6 ≤ 729 * U ^ 6 :=
    le_trans (Nat.pow_le_pow_left (by omega : x.length + idx + rem + 1 ≤ 3 * U) 6)
      (by ring_nf; exact le_refl _)
  have hnp_sq : x.length * (24 * p_i + 6 * x.length + 55) ≤ 85 * U ^ 2 := by
    have hU2 : U ^ 2 = U * U := Nat.pow_two U
    rw [hU2]; nlinarith
  have hidx_U : idx ≤ U := by omega
  simp only [encodePair_length, List.length_nil]
  dsimp only [bound, p_i, rem, q] at hbd5 hsum6 hnp_sq hpi_U hrem_U hq_le ⊢
  linarith [hacc_le, hq_le, hbd5, hi4, hsum6, hnp_sq, hU16, hU26, hU46, hU56, h16, hidx_U,
    hnU, hpi_U, hrem_U]

/-- Concrete polynomial-time computability of the BHL95 conjunctive query generator
`bhl95QueryList p`. -/
theorem bhl95QueryList_polyWordFn (p : PolyBound) :
    PolyWordFn (fun x => encodeWordList (bhl95QueryList p x)) := by
  let R_poly : PolyBound := (p.mul PolyBound.linear).add (PolyBound.const 4)
  let B_prime : PolyBound := (PolyBound.const 8).mul (R_poly.mul R_poly)
  let U_poly : PolyBound := B_prime.add PolyBound.linear
  let U2 : PolyBound := U_poly.mul U_poly
  let U6 : PolyBound := (U2.mul U2).mul U2
  let B_step : PolyBound := (PolyBound.const 700000).mul U6
  let B_lin : PolyBound := (PolyBound.const 20).mul PolyBound.linear
  let B_pre : PolyBound := (polyEvalCostBound p).add B_lin
  let B_tot : PolyBound := B_pre.add (R_poly.mul B_step)
  refine ⟨bhl95QueryListProg p, B_tot, fun x => ?_⟩
  let n := x.length
  let qCnt := p.eval n * n + 1
  let R := R_poly.eval n
  let Bp := B_prime.eval n
  let U := U_poly.eval n
  have hR_ge : qCnt + 3 ≤ R := by
    have ha := (p.mul PolyBound.linear).eval_add_ge (PolyBound.const 4) n
    simp only [PolyBound.eval_mul, PolyBound.eval_linear, PolyBound.eval_const] at ha
    dsimp [R, R_poly, qCnt] at ha ⊢; nlinarith
  have hBp_eq : Bp = 8 * R * R := by
    simp only [Bp, B_prime, R, PolyBound.eval_mul, PolyBound.eval_const]; ring
  have hU_ge : Bp + (n + 1) ≤ U := by
    have := B_prime.eval_add_ge PolyBound.linear n
    simpa [U, U_poly, Bp, PolyBound.eval_linear] using this
  have hR_le_Bp : R ≤ Bp := by
    have hR1 : 1 ≤ R := by omega
    rw [hBp_eq]; nlinarith
  have hU1 : 1 ≤ U := by omega
  let env1 := unary n :: [x]
  have hlen_x : RunsIn (wpLen (.var 0)) [x] (unary n) (n + 1 + n + 1) := by
    simpa [evalUnOp, n] using RunsIn.unOp .lenUnary (RunsIn.var 0 [x])
  have hv0_1 : RunsIn (.var 0) env1 (unary n) (n + 1) := by
    simpa [env1, unary_length] using RunsIn.var 0 env1
  have hpe := RunsIn.polyEval_unif p hv0_1
  have hmul_pn := RunsIn.unaryMul hpe hv0_1
  have hqcnt_run := RunsIn.binOp .concat hmul_pn (RunsIn.const [true] env1)
  simp only [evalBinOp] at hqcnt_run; rw [unary_append_true] at hqcnt_run
  let env2 := unary qCnt :: env1
  have hv0_2 : RunsIn (.var 0) env2 (unary qCnt) (qCnt + 1) := by
    simpa [env2, unary_length] using RunsIn.var 0 env2
  let mkQ : Nat → Word := fun i => unary (pair3 n i (wordToNat x % Nat.nth Nat.Prime i))
  let inv : Nat → Word := fun k => encodeWordList ((List.range k).map mkQ)
  have hinit : RunsIn (.const []) env2 (inv 0) 1 := by
    simpa [inv, encodeWordList] using RunsIn.const [] env2
  have hqlen : ∀ i < qCnt, (mkQ i).length ≤ 120 * U ^ 4 := by
    intro i hi
    have hpi_U : Nat.nth Nat.Prime i ≤ U := by
      have h1 := nthPrime_le i
      have h2 : i + 3 ≤ R := by omega
      have hsq : (i + 3) ^ 2 ≤ R * R := by rw [Nat.pow_two]; exact Nat.mul_le_mul h2 h2
      have : Nat.nth Nat.Prime i ≤ Bp := by rw [hBp_eq]; nlinarith
      omega
    have hinf : Set.Infinite {q : Nat | Nat.Prime q} := Nat.infinite_setOfPred_prime
    have hp_pos : 0 < Nat.nth Nat.Prime i := (Nat.nth_mem_of_infinite hinf i).pos
    have hrem_U : wordToNat x % Nat.nth Nat.Prime i ≤ U :=
      le_trans (Nat.le_of_lt (Nat.mod_lt _ hp_pos)) hpi_U
    simpa [mkQ, unary_length] using pair3_le_of_le (by omega) (by omega) hrem_U hU1
  have hiter := RunsIn.iter (step := bhl95QueryStepProg) (inv := inv) hv0_2 hinit
    (cs := 600000 * U ^ 6) (fun idx hidx => by
      simp only [unary_length] at hidx
      have hbdU : 8 * (idx + 3) ^ 2 ≤ U := by
        have h2 : idx + 3 ≤ R := by omega
        have hsq : (idx + 3) ^ 2 ≤ R * R := by rw [Nat.pow_two]; exact Nat.mul_le_mul h2 h2
        have : 8 * (idx + 3) ^ 2 ≤ Bp := by rw [hBp_eq]; nlinarith
        omega
      exact bhl95QueryList_step_runsIn x qCnt U idx hidx (by omega) (by omega) hbdU hqlen)
  have hfin := RunsIn.letIn hlen_x (RunsIn.letIn hqcnt_run hiter)
  have hval_eq : inv (unary qCnt).length = encodeWordList (bhl95QueryList p x) := by
    simp [inv, unary_length, bhl95QueryList, mkQ, qCnt, n]
  rw [hval_eq] at hfin
  refine hfin.mono ?_
  have htot_ge := B_pre.eval_add_ge (R_poly.mul B_step) n
  have hU6_eq : U6.eval n = U ^ 6 := by simp only [U6, U2, PolyBound.eval_mul, U]; ring
  have hR_step : qCnt * (600000 * U ^ 6 + 1) ≤ (R_poly.mul B_step).eval n := by
    simp only [PolyBound.eval_mul, B_step, PolyBound.eval_const, hU6_eq]
    have h16 : 1 ≤ U ^ 6 := Nat.one_le_pow 6 U hU1
    exact Nat.mul_le_mul (by omega : qCnt ≤ R) (by omega)
  have hpre_bound := polyEval_mul_cost_le p (le_refl n)
  have hpe_n : polyEvalConst p * (n + 1 + 1) * (n + 2) ^ (2 * p.deg + 3) ≤
      polyEvalConst p * (2 * n + 3) * (n + 2) ^ (2 * p.deg + 3) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hBpre_ge := (polyEvalCostBound p).eval_add_ge B_lin n
  have hBlin_eq : B_lin.eval n = 20 * (n + 1) := by
    simp only [B_lin, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear]
  simp only [unary_length, List.length_cons, List.length_nil]
  dsimp only [qCnt, B_pre, B_tot, n] at htot_ge hR_step hpre_bound hpe_n hBpre_ge hBlin_eq ⊢
  linarith [htot_ge, hR_step, hpre_bound, hpe_n, hBpre_ge, hBlin_eq]

/-- **Flagship Theorem 1 (Buhrman–Hemaspaandra–Longpré 1995 — `SPARSE ≤_c^p TALLY`):**
Every sparse language `S` conjunctively reduces in deterministic polynomial time (`≤_c^p`) to a
tally language `T ⊆ {1}^*` via `p(|x|) · |x| + 1` prime-modulus queries. -/
theorem bhl95_sparse_conj_reduces_to_tally {S : Lang} (hS : IsSparse S) :
    ∃ T : Lang, IsTally T ∧ PolyConjRed S T := by
  rcases hS with ⟨p, hp⟩
  refine ⟨bhl95Tally S p, bhl95Tally_isTally S p, bhl95QueryList p, bhl95QueryList_polyWordFn p,
    fun x => ?_⟩
  let n := x.length
  let S_n : Finset (Fin n → Bool) :=
    Finset.univ.filter fun w : Fin n → Bool => S (List.ofFn w) = true
  let xv : Fin n → Bool := fun j => x[j.1]'j.2
  have hx_eq : List.ofFn xv = x := by
    apply List.ext_getElem (by simp [n])
    intro i hi _; simp [xv]
  have hmem_S : S x = true ↔ xv ∈ S_n := by
    simp [S_n, hx_eq]
  rw [hmem_S, bhl95_crt_prime_isolator S_n (hp n) xv]
  have hinf : Set.Infinite {q : Nat | Nat.Prime q} := Nat.infinite_setOfPred_prime
  constructor
  · intro hall q hq
    rcases List.mem_map.mp hq with ⟨i, hi, rfl⟩
    have hi_lt : i < p.eval n * n + 1 := List.mem_range.mp hi
    have hp_pos : 0 < Nat.nth Nat.Prime i := (Nat.nth_mem_of_infinite hinf i).pos
    have hrem_lt : wordToNat x % Nat.nth Nat.Prime i < Nat.nth Nat.Prime i := Nat.mod_lt _ hp_pos
    rw [bhl95Tally_unary_pair3_iff S p hi_lt hrem_lt]
    rcases hall i hi_lt with ⟨y, hy, hmod⟩
    refine ⟨List.ofFn y, by simp [n], (Finset.mem_filter.mp hy).2, ?_⟩
    rw [hx_eq] at hmod; exact hmod.symm
  · intro hall i hi_lt
    have hq_mem : unary (pair3 n i (wordToNat x % Nat.nth Nat.Prime i)) ∈ bhl95QueryList p x :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, rfl⟩
    have hT := hall _ hq_mem
    have hp_pos : 0 < Nat.nth Nat.Prime i := (Nat.nth_mem_of_infinite hinf i).pos
    have hrem_lt : wordToNat x % Nat.nth Nat.Prime i < Nat.nth Nat.Prime i := Nat.mod_lt _ hp_pos
    rcases (bhl95Tally_unary_pair3_iff S p hi_lt hrem_lt).mp hT with ⟨y, hylen, hSy, hmod⟩
    let yv : Fin n → Bool := fun j => y[j.1]'(by omega)
    have hy_eq : List.ofFn yv = y := by
      apply List.ext_getElem (by simp [hylen])
      intro k hk _; simp [yv]
    refine ⟨yv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy_eq]; exact hSy⟩, ?_⟩
    rw [hx_eq, hy_eq]; exact hmod.symm

private noncomputable def bhl95TallyVerifier (V_S : Lang) (p W_S : PolyBound) : Lang := fun z =>
  let x := decodePairFst z
  let wit := decodePairSnd z
  let ui := decodePairFst wit
  let yw := decodePairSnd wit
  let y := decodePairFst yw
  let w := decodePairSnd yw
  decide (ui.length ≤ p.eval y.length * y.length) &&
  decide (w.length ≤ W_S.eval y.length) &&
  decide (x = unary (pair3 y.length ui.length (wordToNat y % Nat.nth Nat.Prime ui.length))) &&
  V_S (encodePair y w)

private def bhl95TallyVerifierProg (pV : WordProg) (p W_S : PolyBound) : WordProg :=
  .letIn (decodePairFstProg (.var 0))
    (.letIn (decodePairSndProg (.var 1))
      (.letIn (decodePairFstProg (.var 0))
        (.letIn (decodePairSndProg (.var 1))
          (.letIn (decodePairFstProg (.var 0))
            (.letIn (decodePairSndProg (.var 1))
              (.letIn (nthPrimeProg (wpLen (.var 3)) (primeBoundProg (wpLen (.var 3))))
                (wpAnd
                  (wpAnd
                    (wpAnd
                      (wpLe (.var 4) (unaryMulProg (polyEvalProg p (wpLen (.var 2))) (wpLen (.var 2))))
                      (wpLe (.var 1) (polyEvalProg W_S (wpLen (.var 2)))))
                    (wpEq (.var 6)
                      (pair3Prog (wpLen (.var 2)) (wpLen (.var 4)) (valModProg (.var 2) (.var 0)))))
                  (.call pV (encodePairProg (.var 2) (.var 1))))))))))

private theorem bhl95TallyVerifier_inP {V_S : Lang} (hV : InP V_S) (p W_S : PolyBound) :
    InP (bhl95TallyVerifier V_S p W_S) := by
  rcases hV with ⟨pV, BV, hBV⟩
  let B_pr : PolyBound := (PolyBound.const 8).mul ((PolyBound.linear.add (PolyBound.const 3)).mul
    (PolyBound.linear.add (PolyBound.const 3)))
  let B_U : PolyBound := B_pr.add PolyBound.linear
  let B_U6 : PolyBound := ((B_U.mul B_U).mul (B_U.mul B_U)).mul (B_U.mul B_U)
  let B_Vcall : PolyBound := BV.comp ((PolyBound.const 4).mul PolyBound.linear)
  let B_pEval : PolyBound := polyEvalCostBound p
  let B_WEval : PolyBound := polyEvalCostBound W_S
  let B_VT : PolyBound :=
    (((PolyBound.const 500000).mul B_U6).add (B_pEval.add B_WEval)).add B_Vcall
  refine ⟨bhl95TallyVerifierProg pV p W_S, B_VT, fun z => ?_⟩
  let m := z.length
  let x := decodePairFst z
  let wit := decodePairSnd z
  let ui := decodePairFst wit
  let yw := decodePairSnd wit
  let y := decodePairFst yw
  let w := decodePairSnd yw
  have hx_le : x.length ≤ m := by dsimp [x, m, decodePairFst]; exact le_trans (List.length_take_le' _ _) (by simp)
  have hwit_le : wit.length ≤ m := by dsimp [wit, m, decodePairSnd]; simp
  have hui_le : ui.length ≤ m :=
    le_trans (by dsimp [ui, decodePairFst]; exact le_trans (List.length_take_le' _ _) (by simp)) hwit_le
  have hyw_le : yw.length ≤ m := le_trans (by dsimp [yw, decodePairSnd]; simp) hwit_le
  have hy_le : y.length ≤ m :=
    le_trans (by dsimp [y, decodePairFst]; exact le_trans (List.length_take_le' _ _) (by simp)) hyw_le
  have hw_le : w.length ≤ m := le_trans (by dsimp [w, decodePairSnd]; simp) hyw_le
  have hx_r := RunsIn.decodePairFst (RunsIn.var 0 [z])
  simp only [List.getD_cons_zero] at hx_r
  let e1 := x :: [z]
  have hwit_r := RunsIn.decodePairSnd (RunsIn.var 1 e1)
  simp only [e1, List.getD_cons_succ, List.getD_cons_zero] at hwit_r
  let e2 := wit :: e1
  have hui_r := RunsIn.decodePairFst (RunsIn.var 0 e2)
  simp only [e2, List.getD_cons_zero] at hui_r
  let e3 := ui :: e2
  have hyw_r := RunsIn.decodePairSnd (RunsIn.var 1 e3)
  simp only [e3, e2, List.getD_cons_succ, List.getD_cons_zero] at hyw_r
  let e4 := yw :: e3
  have hy_r := RunsIn.decodePairFst (RunsIn.var 0 e4)
  simp only [e4, List.getD_cons_zero] at hy_r
  let e5 := y :: e4
  have hw_r := RunsIn.decodePairSnd (RunsIn.var 1 e5)
  simp only [e5, e4, List.getD_cons_succ, List.getD_cons_zero] at hw_r
  let e6 := w :: e5
  have hui_len_r : RunsIn (wpLen (.var 3)) e6 (unary ui.length) (ui.length + 1 + ui.length + 1) := by
    simpa [evalUnOp, e6, e5, e4, e3] using RunsIn.unOp .lenUnary (RunsIn.var 3 e6)
  have hpb_r := RunsIn.primeBound hui_len_r
  have hnp_r := RunsIn.nthPrime hui_len_r hpb_r (nthPrime_le ui.length)
  let p_i := Nat.nth Nat.Prime ui.length
  have hinf : Set.Infinite {q : Nat | Nat.Prime q} := Nat.infinite_setOfPred_prime
  have hp_pos : 0 < p_i := (Nat.nth_mem_of_infinite hinf ui.length).pos
  let e7 := unary p_i :: e6
  have hv4 : RunsIn (.var 4) e7 ui (ui.length + 1) := by
    simpa [e7, e6, e5, e4, e3] using RunsIn.var 4 e7
  have hv2 : RunsIn (.var 2) e7 y (y.length + 1) := by
    simpa [e7, e6, e5] using RunsIn.var 2 e7
  have hv1 : RunsIn (.var 1) e7 w (w.length + 1) := by
    simpa [e7, e6] using RunsIn.var 1 e7
  have hv0 : RunsIn (.var 0) e7 (unary p_i) (p_i + 1) := by
    simpa [e7, unary_length] using RunsIn.var 0 e7
  have hv6 : RunsIn (.var 6) e7 x (x.length + 1) := by
    simpa [e7, e6, e5, e4, e3, e2, e1] using RunsIn.var 6 e7
  have hylen : RunsIn (wpLen (.var 2)) e7 (unary y.length) (y.length + 1 + y.length + 1) := by
    simpa [evalUnOp] using RunsIn.unOp .lenUnary hv2
  have huilen : RunsIn (wpLen (.var 4)) e7 (unary ui.length) (ui.length + 1 + ui.length + 1) := by
    simpa [evalUnOp] using RunsIn.unOp .lenUnary hv4
  have hc1 := RunsIn.binOp .unaryLe hv4 (RunsIn.unaryMul (RunsIn.polyEval_unif p hylen) hylen)
  have hc2 := RunsIn.binOp .unaryLe hv1 (RunsIn.polyEval_unif W_S hylen)
  have hvm := RunsIn.valMod hv2 hv0 hp_pos
  have hp3 := RunsIn.pair3 hylen huilen hvm
  have hc3 := RunsIn.binOp .eqWord hv6 hp3
  have henc := RunsIn.encodePair hv2 hv1
  have hVlen : (encodePair y w).length ≤ ((PolyBound.const 4).mul PolyBound.linear).eval m := by
    simp only [encodePair_length, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear]
    omega
  have hVcall_run : RunsIn pV [encodePair y w] [V_S (encodePair y w)] (B_Vcall.eval m) :=
    (hBV (encodePair y w)).mono (le_trans (BV.eval_mono hVlen) (BV.eval_comp_ge _ m))
  have hc4 := RunsIn.call henc hVcall_run
  have hand1 := RunsIn.binOp .andBit hc1 hc2
  have hand2 := RunsIn.binOp .andBit hand1 hc3
  have hand3 := RunsIn.binOp .andBit hand2 hc4
  simp only [evalBinOp, unary_length, List.headD_cons] at hand3
  have htot := RunsIn.letIn hx_r (RunsIn.letIn hwit_r (RunsIn.letIn hui_r
    (RunsIn.letIn hyw_r (RunsIn.letIn hy_r (RunsIn.letIn hw_r (RunsIn.letIn hnp_r hand3))))))
  have hVTeq :
      [(((decide (ui.length ≤ p.eval y.length * y.length) &&
          decide (w.length ≤ W_S.eval y.length)) &&
          decide (x = unary (pair3 y.length ui.length (wordToNat y % p_i)))) &&
          V_S (encodePair y w))] = [bhl95TallyVerifier V_S p W_S z] := rfl
  rw [hVTeq] at htot
  refine htot.mono ?_
  let U := B_U.eval m
  have hBpr_ge : 8 * (m + 3) ^ 2 ≤ B_pr.eval m := by
    have ha := PolyBound.linear.eval_add_ge (PolyBound.const 3) m
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha
    simp only [B_pr, PolyBound.eval_mul, PolyBound.eval_const]
    have hsq : (m + 3) ^ 2 ≤ (PolyBound.linear.add (PolyBound.const 3)).eval m *
        (PolyBound.linear.add (PolyBound.const 3)).eval m := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hU_ge : 8 * (m + 3) ^ 2 + (m + 1) ≤ U := by
    have := B_pr.eval_add_ge PolyBound.linear m
    simp only [PolyBound.eval_linear] at this
    dsimp [U, B_U]; omega
  have hU_ge1 : 1 ≤ U := by omega
  have hm3_U : m + 3 ≤ U := by
    have h1 : m + 3 ≤ (m + 3) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (m + 3)
    omega
  have hbd_le : 8 * (ui.length + 3) ^ 2 ≤ U := by
    have h1 : (ui.length + 3) ^ 2 ≤ (m + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hpi_le : p_i ≤ U := le_trans (nthPrime_le ui.length) hbd_le
  have hrem_le : wordToNat y % p_i ≤ U := le_trans (Nat.le_of_lt (Nat.mod_lt _ hp_pos)) hpi_le
  have hU6_eq : B_U6.eval m = U ^ 6 := by simp only [B_U6, PolyBound.eval_mul, U]; ring
  have hbd5 : (8 * (ui.length + 3) ^ 2 + 2) ^ 5 ≤ 32 * U ^ 5 :=
    le_trans (Nat.pow_le_pow_left (by omega : 8 * (ui.length + 3) ^ 2 + 2 ≤ 2 * U) 5)
      (by ring_nf; exact le_refl _)
  have hsum6 : (y.length + ui.length + wordToNat y % p_i + 1) ^ 6 ≤ 729 * U ^ 6 :=
    le_trans (Nat.pow_le_pow_left (by omega : y.length + ui.length + wordToNat y % p_i + 1 ≤ 3 * U) 6)
      (by ring_nf; exact le_refl _)
  have hpair3_le : pair3 y.length ui.length (wordToNat y % p_i) ≤ 120 * U ^ 4 :=
    pair3_le_of_le (by omega) (by omega) hrem_le hU_ge1
  have hi4 : (ui.length + 3) ^ 4 ≤ U ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hU16 : U ≤ U ^ 6 := by simpa using Nat.pow_le_pow_right hU_ge1 (by omega : 1 ≤ 6)
  have hU26 : U ^ 2 ≤ U ^ 6 := Nat.pow_le_pow_right hU_ge1 (by omega)
  have hU46 : U ^ 4 ≤ U ^ 6 := Nat.pow_le_pow_right hU_ge1 (by omega)
  have hU56 : U ^ 5 ≤ U ^ 6 := Nat.pow_le_pow_right hU_ge1 (by omega)
  have h16 : 1 ≤ U ^ 6 := Nat.one_le_pow 6 U hU_ge1
  have hpE := polyEval_mul_cost_le p hy_le
  have hWE := polyEval_mul_cost_le W_S hy_le
  have hy23 : y.length + 1 + y.length + 1 + 1 = 2 * y.length + 3 := by omega
  rw [← hy23] at hpE hWE
  have hVT1 := (((PolyBound.const 500000).mul B_U6).add (B_pEval.add B_WEval)).eval_add_ge B_Vcall m
  have hVT2 := ((PolyBound.const 500000).mul B_U6).eval_add_ge (B_pEval.add B_WEval) m
  have hVT3 := B_pEval.eval_add_ge B_WEval m
  have hU6_eval : ((PolyBound.const 500000).mul B_U6).eval m = 500000 * U ^ 6 := by
    simp only [PolyBound.eval_mul, PolyBound.eval_const, hU6_eq]
  have hU2 : U ^ 2 = U * U := Nat.pow_two U
  have hvm_sq : y.length * (24 * p_i + 6 * y.length + 55) ≤ 85 * U ^ 2 := by
    have h1 : y.length ≤ U := by omega
    have h2 : 24 * p_i + 6 * y.length + 55 ≤ 85 * U := by omega
    rw [hU2]; exact le_trans (Nat.mul_le_mul h1 h2) (by ring_nf; exact le_refl _)
  have hdec_le : ∀ k ≤ m, (k + 1) * (12 * k + 70) ≤ 82 * U ^ 2 := fun k hk => by
    have h1 : k + 1 ≤ U := by omega
    have h2 : 12 * k + 70 ≤ 82 * U := by omega
    rw [hU2]; exact le_trans (Nat.mul_le_mul h1 h2) (by ring_nf; exact le_refl _)
  have hdec_sq := hdec_le m (le_refl m)
  have hdec_x := hdec_le wit.length hwit_le
  have hdec_yw := hdec_le yw.length hyw_le
  have hdec_le60 : ∀ k ≤ m, (k + 1) * (12 * k + 60) ≤ 82 * U ^ 2 := fun k hk =>
    le_trans (Nat.mul_le_mul_left _ (by omega)) (hdec_le k hk)
  have hdec_sq60 := hdec_le60 m (le_refl m)
  have hdec_x60 := hdec_le60 wit.length hwit_le
  have hdec_yw60 := hdec_le60 yw.length hyw_le
  simp only [List.length_cons, List.length_nil]
  dsimp only [B_VT, B_pEval, B_WEval, m, p_i] at hVT1 hVT2 hVT3 hU6_eval hpE hWE hbd5 hsum6 ⊢
  dsimp only [m, p_i] at hpair3_le hvm_sq hdec_sq hdec_x hdec_yw hdec_sq60 hdec_x60 hdec_yw60
  dsimp only [m, p_i] at hpi_le hrem_le hx_le hwit_le hui_le hyw_le hy_le hw_le hm3_U
  omega

/-- **Complexity Preservation Corollary (`bhl95_tally_in_np_of_sparse_in_np`):**
If `S ∈ NP` is sparse with sparsity bound `p`, then the BHL95 tally language `bhl95Tally S p`
also lies in `NP ∩ TALLY`. -/
theorem bhl95_tally_in_np_of_sparse_in_np {S : Lang} {p : PolyBound}
    (hNP : InNP S) :
    IsTally (bhl95Tally S p) ∧ InNP (bhl95Tally S p) := by
  refine ⟨bhl95Tally_isTally S p, ?_⟩
  rcases hNP with ⟨V_S, W_S, hV, hspec_S⟩
  let W_T : PolyBound := ((PolyBound.const 5).mul PolyBound.linear).add W_S
  refine ⟨bhl95TallyVerifier V_S p W_S, W_T, bhl95TallyVerifier_inP hV p W_S, ?_⟩
  intro x
  have hinf : Set.Infinite {q : Nat | Nat.Prime q} := Nat.infinite_setOfPred_prime
  constructor
  · intro hT
    simp only [bhl95Tally, decide_eq_true_eq] at hT
    rcases hT with ⟨hun, n, i, r, hlen, hi, hr, y, hylen, hSy, hmod⟩
    rcases (hspec_S y).mp hSy with ⟨w, hwlen, hVw⟩
    rw [hylen] at hwlen
    let wit := encodePair (unary i) (encodePair y w)
    have ⟨hn_le, hi_le, _⟩ := coords_le_pair3 n i r
    have hwit_len : wit.length ≤ W_T.eval x.length := by
      have hadd := ((PolyBound.const 5).mul PolyBound.linear).eval_add_ge W_S x.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at hadd
      have hWmono : W_S.eval n ≤ W_S.eval x.length := W_S.eval_mono (by omega)
      simp only [wit, encodePair_length, unary_length, hylen]
      dsimp [W_T]; omega
    refine ⟨wit, hwit_len, ?_⟩
    have hx_eq : x = unary (pair3 n i r) := by
      rw [← hlen]; exact (isUnary_eq_true x).mp hun
    simp only [bhl95TallyVerifier, wit, decodePairFst_encodePair, decodePairSnd_encodePair,
      unary_length, hylen, hmod, hVw, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, hwlen⟩, hx_eq⟩
  · rintro ⟨wit, _, hVT⟩
    simp only [bhl95TallyVerifier, decodePairFst_encodePair, decodePairSnd_encodePair,
      Bool.and_eq_true, decide_eq_true_eq] at hVT
    rcases hVT with ⟨⟨⟨hi_le, hw_le⟩, hx_eq⟩, hVw⟩
    let ui := decodePairFst wit
    let yw := decodePairSnd wit
    let y := decodePairFst yw
    let w := decodePairSnd yw
    have hSy : S y = true := (hspec_S y).mpr ⟨w, hw_le, hVw⟩
    have hp_pos : 0 < Nat.nth Nat.Prime ui.length := (Nat.nth_mem_of_infinite hinf ui.length).pos
    rw [hx_eq]
    exact (bhl95Tally_unary_pair3_iff S p (Nat.lt_succ_of_le hi_le) (Nat.mod_lt _ hp_pos)).mpr
      ⟨y, rfl, hSy, rfl⟩

/-! ## Section 2: Flagship Theorem 2 — Reduction-Closure Equalities & `P/poly` Equivalence -/

/-- **Closure Equality 1 (`bhl95_conj_closure_sparse_iff_tally`):**
`R_c(SPARSE) = R_c(TALLY)` — a language conjunctively reduces to a sparse language iff it
conjunctively reduces to a tally language. -/
theorem bhl95_conj_closure_sparse_iff_tally (L : Lang) :
    (∃ S : Lang, IsSparse S ∧ PolyConjRed L S) ↔
      (∃ T : Lang, IsTally T ∧ PolyConjRed L T) := by
  constructor
  · rintro ⟨S, hS, hred⟩
    obtain ⟨T, hT, hST⟩ := bhl95_sparse_conj_reduces_to_tally hS
    exact ⟨T, hT, hred.trans hST⟩
  · rintro ⟨T, hT, hred⟩
    exact ⟨T, hT.isSparse, hred⟩

private theorem decodePairFst_length_le (w : Word) : (decodePairFst w).length ≤ w.length := by
  dsimp [decodePairFst]
  exact le_trans (List.length_take_le' _ _) (by simp)

private theorem decodePairSnd_length_le (w : Word) : (decodePairSnd w).length ≤ w.length := by
  simp [decodePairSnd]

private theorem two_mul_fst_add_snd_le (w : Word) (hnon : (decodePairFst w).isEmpty = false) :
    2 * (decodePairFst w).length + 1 + (decodePairSnd w).length ≤ w.length := by
  let k := leadingTrues w
  have hne : (decodePairFst w).length ≠ 0 := by
    intro h0
    rw [List.length_eq_zero_iff.mp h0] at hnon
    simp at hnon
  have hfst_len : (decodePairFst w).length = min k (w.length - (k + 1)) := by
    simp [decodePairFst, k]
  have hsnd_len : (decodePairSnd w).length = w.length - (2 * k + 1) := by
    simp [decodePairSnd, k]
  omega

/-- Every polynomial-time truth-table reduction `A ≤_{tt}^p B` is an adaptive Turing reduction
`A ≤_T^p B` (unrolling the non-adaptive query list one query per round). -/
theorem PolyTTRed.toTuring {A B : Lang} (h : PolyTTRed A B) : PolyTuringRed A B := by
  rcases h with ⟨Q, ev, hQ, hev, hspec⟩
  rcases hQ.len_bound with ⟨BQ, hBQ⟩
  let stB : PolyBound := (PolyBound.const 4).mul (BQ.add PolyBound.linear)
  let M : OracleWordProg :=
    { queryCount := BQ
      stateBound := stB
      queryLenBound := stB
      initFn := fun x => encodePair (encodeWordList (Q x)) []
      initPoly := by
        rcases hQ with ⟨pQ, BpQ, hBpQ⟩
        refine ⟨encodePairProg pQ (.const []),
          (BpQ.add ((PolyBound.const 10).mul BQ)).add (PolyBound.const 20), fun x => ?_⟩
        have h1 := RunsIn.encodePair (hBpQ x) (RunsIn.const [] [x])
        simp only [List.length_nil] at h1
        refine h1.mono ?_
        have hq := hBQ x
        have ha := BpQ.eval_add_ge ((PolyBound.const 10).mul BQ) x.length
        have hb := (BpQ.add ((PolyBound.const 10).mul BQ)).eval_add_ge (PolyBound.const 20) x.length
        simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha hb
        omega
      initLen := fun x => by
        have hq := hBQ x
        have ha := BQ.eval_add_ge PolyBound.linear x.length
        simp only [encodePair_length, List.length_nil, stB, PolyBound.eval_mul,
          PolyBound.eval_const, PolyBound.eval_linear] at ha ⊢
        omega
      queryFn := fun _ st => decodePairFst (decodePairFst st)
      queryPoly := (polyWordFn_decodePairFst.comp polyWordFn_decodePairFst).comp polyWordFn_decodePairSnd
      queryLen := fun x st hst =>
        le_trans (decodePairFst_length_le _) (le_trans (decodePairFst_length_le _) hst)
      stepFn := fun _ st b =>
        let rem := decodePairFst st
        let ans := decodePairSnd st
        if rem.isEmpty then st else encodePair (decodePairSnd rem) (ans ++ [b])
      stepPoly := by
        let prog : WordProg :=
          .letIn (decodePairFstProg (decodePairSndProg (.var 0)))
            (.letIn (wpHead (decodePairSndProg (decodePairSndProg (.var 1))))
              (.letIn (decodePairFstProg (.var 1))
                (.letIn (decodePairSndProg (.var 2))
                  (.ifBit (wpLen (.var 1))
                    (encodePairProg (decodePairSndProg (.var 1)) (wpConcat (.var 0) (.var 2)))
                    (.var 3)))))
        refine ⟨prog, ⟨1000, 2⟩, fun z => ?_⟩
        let st := decodePairFst (decodePairSnd z)
        let b := (decodePairSnd (decodePairSnd z)).headD false
        let rem := decodePairFst st
        let ans := decodePairSnd st
        have hst_le : st.length ≤ z.length :=
          le_trans (decodePairFst_length_le _) (decodePairSnd_length_le _)
        have hrem_le : rem.length ≤ z.length := le_trans (decodePairFst_length_le _) hst_le
        have hans_le : ans.length ≤ z.length := le_trans (decodePairSnd_length_le _) hst_le
        have hr1 := RunsIn.decodePairFst (RunsIn.decodePairSnd (RunsIn.var 0 [z]))
        simp only [List.getD_cons_zero] at hr1
        let e1 := st :: [z]
        have hr2 := RunsIn.unOp .headBit (RunsIn.decodePairSnd (RunsIn.decodePairSnd (RunsIn.var 1 e1)))
        simp only [evalUnOp, e1, List.getD_cons_succ, List.getD_cons_zero] at hr2
        let e2 := [b] :: e1
        have hr3 := RunsIn.decodePairFst (RunsIn.var 1 e2)
        simp only [e2, e1, List.getD_cons_succ, List.getD_cons_zero] at hr3
        let e3 := rem :: e2
        have hr4 := RunsIn.decodePairSnd (RunsIn.var 2 e3)
        simp only [e3, e2, e1, List.getD_cons_succ, List.getD_cons_zero] at hr4
        let e4 := ans :: e3
        have hcond : RunsIn (wpLen (.var 1)) e4 (unary rem.length) (rem.length + 1 + rem.length + 1) := by
          simpa [evalUnOp, e4, e3] using RunsIn.unOp .lenUnary (RunsIn.var 1 e4)
        have hbranch : RunsIn (.ifBit (wpLen (.var 1))
            (encodePairProg (decodePairSndProg (.var 1)) (wpConcat (.var 0) (.var 2)))
            (.var 3)) e4
            (if rem.isEmpty then st else BHL95.encodePair (decodePairSnd rem) (ans ++ [b]))
            (150 * (z.length + 1) ^ 2) := by
          cases hrem : rem with
          | nil =>
            have helse : RunsIn (.var 3) e4 st (st.length + 1) := by
              simpa [e4, e3, e2, e1] using RunsIn.var 3 e4
            have hif := RunsIn.ifBit
              (t := encodePairProg (decodePairSndProg (.var 1)) (wpConcat (.var 0) (.var 2)))
              (by simpa [hrem] using hcond)
              (by simp only [unary, List.replicate_zero, List.headD_nil, Bool.false_eq_true, ↓reduceIte]
                  exact helse)
            simpa [hrem] using hif.mono (by nlinarith)
          | cons hd tl =>
            have hv1 : RunsIn (.var 1) e4 rem (rem.length + 1) := by
              simpa [e4, e3] using RunsIn.var 1 e4
            have hsnd_rem := RunsIn.decodePairSnd hv1
            have hv0 : RunsIn (.var 0) e4 ans (ans.length + 1) := by
              simpa [e4] using RunsIn.var 0 e4
            have hv2 : RunsIn (.var 2) e4 [b] 2 := by
              simpa [e4, e3, e2] using RunsIn.var 2 e4
            have hcat := RunsIn.binOp .concat hv0 hv2
            simp only [evalBinOp] at hcat
            have henc := RunsIn.encodePair hsnd_rem hcat
            have hif := RunsIn.ifBit (f := .var 3) (by simpa [hrem] using hcond) (by
              simp only [unary, List.replicate_succ, List.headD_cons, ↓reduceIte]
              exact henc)
            have hdr_le : (decodePairSnd rem).length ≤ z.length :=
              le_trans (decodePairSnd_length_le _) hrem_le
            have hrem_sq : (rem.length + 1) * (12 * rem.length + 70) ≤ 82 * (z.length + 1) ^ 2 := by
              nlinarith only [hrem_le]
            simpa [hrem] using hif.mono (by
              simp only [List.length_append, List.length_cons, List.length_nil] at *
              have hlen_eq : (hd :: tl).length = rem.length := by rw [hrem]
              rw [show tl.length + 1 = rem.length by rw [← hlen_eq]; simp]
              nlinarith only [hrem_sq, hrem_le, hans_le, hdr_le])
        have htot := RunsIn.letIn hr1 (RunsIn.letIn hr2 (RunsIn.letIn hr3 (RunsIn.letIn hr4 hbranch)))
        refine htot.mono ?_
        have hds_le : (decodePairSnd z).length ≤ z.length := decodePairSnd_length_le z
        have hdds_le : (decodePairSnd (decodePairSnd z)).length ≤ z.length :=
          le_trans (decodePairSnd_length_le _) hds_le
        have hsq70 : ∀ k ≤ z.length, (k + 1) * (12 * k + 70) ≤ 82 * (z.length + 1) ^ 2 := fun k hk => by
          nlinarith only [hk]
        have hsq60 : ∀ k ≤ z.length, (k + 1) * (12 * k + 60) ≤ 82 * (z.length + 1) ^ 2 := fun k hk =>
          le_trans (Nat.mul_le_mul_left _ (by omega)) (hsq70 k hk)
        have h1 := hsq70 z.length (le_refl _)
        have h2 := hsq70 (decodePairSnd z).length hds_le
        have h3 := hsq60 (decodePairSnd z).length hds_le
        have h4 := hsq60 st.length hst_le
        have h5 := hsq70 st.length hst_le
        have hsq_ge : 1 ≤ (z.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        have hlin_sq : z.length + 1 ≤ (z.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_self _
        simp only [PolyBound.eval]
        omega
      stepLen := fun x st b hst => by
        dsimp only
        cases hrem : (decodePairFst st).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte, encodePair_length, List.length_append,
            List.length_cons, List.length_nil]
          have hpair := two_mul_fst_add_snd_le st hrem
          have hne : 1 ≤ (decodePairFst st).length := by
            cases hf : decodePairFst st with
            | nil => simp [hf] at hrem
            | cons _ _ => simp
          have hdrop : (decodePairSnd (decodePairFst st)).length ≤ (decodePairFst st).length - 1 := by
            simp only [decodePairSnd, List.length_drop]; omega
          omega
        · simpa using hst
      finishFn := fun x st => ev x (decodePairSnd st)
      finishPoly := by
        have hproj : PolyWordFn (fun z => encodePair (decodePairFst z) (decodePairSnd (decodePairSnd z))) := by
          refine ⟨encodePairProg (decodePairFstProg (.var 0))
            (decodePairSndProg (decodePairSndProg (.var 0))), ⟨400, 2⟩, fun z => ?_⟩
          have h1 := RunsIn.decodePairFst (RunsIn.var 0 [z])
          have h2 := RunsIn.decodePairSnd (RunsIn.decodePairSnd (RunsIn.var 0 [z]))
          simp only [List.getD_cons_zero] at h1 h2
          have h3 := RunsIn.encodePair h1 h2
          have hf_le : (decodePairFst z).length ≤ z.length := decodePairFst_length_le z
          have hs_le : (decodePairSnd z).length ≤ z.length := decodePairSnd_length_le z
          have hss_le : (decodePairSnd (decodePairSnd z)).length ≤ z.length :=
            le_trans (decodePairSnd_length_le _) hs_le
          exact h3.mono (by simp only [PolyBound.eval]; nlinarith)
        exact (hev.comp hproj).of_eq (fun z => by
          simp [decodePairFst_encodePair, decodePairSnd_encodePair]) }
  refine ⟨M, fun x => ?_⟩
  have hrun : ∀ (k : Nat) (rem : List Word) (ans : Word),
      rem.length ≤ k →
      M.runRounds B x k (encodePair (encodeWordList rem) ans) =
        encodePair [] (ans ++ rem.map B) := by
    intro k
    induction k with
    | zero =>
      intro rem ans hlen
      cases rem with
      | nil => simp [OracleWordProg.runRounds, encodeWordList]
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro rem ans hlen
      cases rem with
      | nil =>
        simp only [OracleWordProg.runRounds, M, decodePairFst_encodePair,
          encodeWordList, List.isEmpty_nil, ↓reduceIte]
        exact ih [] ans (by simp)
      | cons q qs =>
        have hstep : M.stepFn x (encodePair (encodeWordList (q :: qs)) ans)
            (B (M.queryFn x (encodePair (encodeWordList (q :: qs)) ans))) =
            encodePair (encodeWordList qs) (ans ++ [B q]) := by
          have hne : (encodeWordList (q :: qs)).isEmpty = false := by
            simp [encodeWordList]
          simp only [M, decodePairFst_encodePair, decodePairSnd_encodePair, hne,
            Bool.false_eq_true, ↓reduceIte]
          rw [show encodeWordList (q :: qs) = encodePair q (encodeWordList qs) from rfl,
            decodePairFst_encodePair, decodePairSnd_encodePair]
        simp only [OracleWordProg.runRounds]
        rw [hstep]
        have hih := ih qs (ans ++ [B q]) (by simp at hlen; omega)
        simpa [List.append_assoc] using hih
  have hqlen_le : (Q x).length ≤ BQ.eval x.length := by
    have h1 := hBQ x
    have h2 : ∀ l : List Word, l.length ≤ (encodeWordList l).length := by
      intro l; induction l with
      | nil => simp [encodeWordList]
      | cons hd tl ih => simp [encodeWordList]; omega
    exact le_trans (h2 (Q x)) h1
  rw [hspec x]
  simp only [OracleWordProg.eval, M]
  rw [hrun (BQ.eval x.length) (Q x) [] hqlen_le]
  simp [decodePairSnd_encodePair]

/-- Tally oracle encoding both the length (`tag = 0`) and bit values (`tag = 1`) of a polynomial
advice function `adv : Nat → Word`. -/
noncomputable def adviceTally (adv : Nat → Word) : Lang := fun w =>
  isUnary w &&
    decide (∃ n i : Nat,
      (w.length = pair3 n 0 i ∧ i < (adv n).length) ∨
      (w.length = pair3 n 1 i ∧ (adv n).getD i false = true))

/-- `adviceTally adv` is always a tally language. -/
theorem adviceTally_isTally (adv : Nat → Word) : IsTally (adviceTally adv) := by
  intro w hw
  simp only [adviceTally, Bool.and_eq_true] at hw
  exact hw.1

/-- `adviceTally adv` at tag `0` tests whether `i < (adv n).length`. -/
theorem adviceTally_tag0 (adv : Nat → Word) (n i : Nat) :
    adviceTally adv (unary (pair3 n 0 i)) = decide (i < (adv n).length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [adviceTally, isUnary_unary, Bool.true_and, unary_length, decide_eq_true_eq]
  constructor
  · rintro ⟨n', i', ⟨h, hlt⟩ | ⟨h, _⟩⟩
    · obtain ⟨rfl, _, rfl⟩ := pair3_injective h; exact hlt
    · obtain ⟨_, h01, _⟩ := pair3_injective h; cases h01
  · intro hlt; exact ⟨n, i, Or.inl ⟨rfl, hlt⟩⟩

/-- `adviceTally adv` at tag `1` returns the `i`-th bit `(adv n).getD i false`. -/
theorem adviceTally_tag1 (adv : Nat → Word) (n i : Nat) :
    adviceTally adv (unary (pair3 n 1 i)) = (adv n).getD i false := by
  apply Bool.eq_iff_iff.mpr
  simp only [adviceTally, isUnary_unary, Bool.true_and, unary_length, decide_eq_true_eq]
  constructor
  · rintro ⟨n', i', ⟨h, _⟩ | ⟨h, hbit⟩⟩
    · obtain ⟨_, h10, _⟩ := pair3_injective h; cases h10
    · obtain ⟨rfl, _, rfl⟩ := pair3_injective h; exact hbit
  · intro hbit; exact ⟨n, i, Or.inr ⟨rfl, hbit⟩⟩

/-- Non-adaptive unary query list recovering an advice string of length `≤ BA.eval |x|`. -/
def adviceQueryList (BA : PolyBound) (x : Word) : List Word :=
  let n := x.length
  let m := BA.eval n
  (List.range (m + 1)).map (fun i => unary (pair3 n 0 i)) ++
  (List.range m).map (fun i => unary (pair3 n 1 i))

private def adviceLoopProg (tag : Nat) (cntProg : WordProg) : WordProg :=
  .iter cntProg (.const [])
    (wpConcat (.var 0) (encodePairProg (pair3Prog (.var 3) (.const (unary tag)) (.var 1)) (.const [])))

private theorem adviceLoop_runsIn (tag : Nat) (cntProg : WordProg) (n m k U : Nat)
    (x : Word) (ccnt : Nat) (hk : k ≤ U) (hn : n ≤ U) (htag : tag ≤ 1) (hU : 4 ≤ U)
    (hcnt : RunsIn cntProg [unary m, unary n, x] (unary k) ccnt) :
    RunsIn (adviceLoopProg tag cntProg) [unary m, unary n, x]
      (encodeWordList ((List.range k).map fun i => unary (pair3 n tag i)))
      (ccnt + 1 + k * (400000 * U ^ 6 + 1) + 1) := by
  let env2 : List Word := [unary m, unary n, x]
  let mkQ : Nat → Word := fun i => unary (pair3 n tag i)
  let inv : Nat → Word := fun j => encodeWordList ((List.range j).map mkQ)
  have hU1 : 1 ≤ U := by omega
  have hU16 : U ≤ U ^ 6 := by simpa using Nat.pow_le_pow_right hU1 (by omega : 1 ≤ 6)
  have hU46 : U ^ 4 ≤ U ^ 6 := Nat.pow_le_pow_right hU1 (by omega)
  have hU56 : U ^ 5 ≤ U ^ 6 := Nat.pow_le_pow_right hU1 (by omega)
  have h16 : 1 ≤ U ^ 6 := Nat.one_le_pow 6 U hU1
  have hqlen : ∀ i < k, (mkQ i).length ≤ 120 * U ^ 4 := fun i hi => by
    simpa [mkQ, unary_length] using pair3_le_of_le hn (by omega) (by omega) hU1
  have hinit : RunsIn (.const []) env2 (inv 0) 1 := by
    simpa [inv, encodeWordList] using RunsIn.const [] env2
  have hiter := RunsIn.iter (inv := inv) hcnt hinit (cs := 400000 * U ^ 6) (fun idx hidx => by
    simp only [unary_length] at hidx
    let senv := inv idx :: unary idx :: env2
    have hv0 : RunsIn (.var 0) senv (inv idx) ((inv idx).length + 1) := by
      simpa [senv] using RunsIn.var 0 senv
    have hv1 : RunsIn (.var 1) senv (unary idx) (idx + 1) := by
      simpa [senv, unary_length] using RunsIn.var 1 senv
    have hv3 : RunsIn (.var 3) senv (unary n) (n + 1) := by
      simpa [senv, env2, unary_length] using RunsIn.var 3 senv
    have htag_r : RunsIn (.const (unary tag)) senv (unary tag) (tag + 1) := by
      simpa [unary_length] using RunsIn.const (unary tag) senv
    have hp3 := RunsIn.pair3 hv3 htag_r hv1
    have henc := RunsIn.encodePair hp3 (RunsIn.const [] senv)
    have hcat := RunsIn.binOp .concat hv0 henc
    simp only [evalBinOp] at hcat
    have hstep_val : inv idx ++ BHL95.encodePair (mkQ idx) [] = inv (idx + 1) := by
      have h1 : BHL95.encodePair (mkQ idx) [] = encodeWordList [mkQ idx] := by
        simp [BHL95.encodePair, encodeWordList]
      rw [h1, ← encodeWordList_append]
      simp only [inv, List.range_succ, List.map_append, List.map_singleton, mkQ]
    rw [hstep_val] at hcat
    refine hcat.mono ?_
    have hacc_le : (inv idx).length ≤ 250 * U ^ 5 := by
      have hlen_le := encodeWordList_length_le ((List.range idx).map mkQ) (120 * U ^ 4) (fun w hw => by
        rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
        exact hqlen i (lt_trans (List.mem_range.mp hi) hidx))
      simp only [List.length_map, List.length_range] at hlen_le
      have hU5 : U ^ 5 = U * U ^ 4 := Nat.pow_succ'
      have h1U4 : 1 ≤ U ^ 4 := Nat.one_le_pow 4 U hU1
      have hmul : idx * (2 * (120 * U ^ 4) + 1) ≤ U * (250 * U ^ 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith only [hlen_le, hU5, hmul]
    have hq_le : (mkQ idx).length ≤ 120 * U ^ 4 := hqlen idx hidx
    have hsum6 : (n + tag + idx + 1) ^ 6 ≤ 729 * U ^ 6 :=
      le_trans (Nat.pow_le_pow_left (by omega : n + tag + idx + 1 ≤ 3 * U) 6)
        (by ring_nf; exact le_refl _)
    simp only [encodePair_length, List.length_nil]
    dsimp only [mkQ] at hq_le ⊢
    simp only [unary_length] at hq_le ⊢
    omega)
  simpa [adviceLoopProg, inv, mkQ, unary_length] using hiter

private theorem adviceQueryList_polyWordFn (BA : PolyBound) :
    PolyWordFn (fun x => encodeWordList (adviceQueryList BA x)) := by
  let prog : WordProg :=
    .letIn (wpLen (.var 0))
      (.letIn (polyEvalProg BA (.var 0))
        (wpConcat
          (adviceLoopProg 0 (wpConcat (.var 0) (.const [true])))
          (adviceLoopProg 1 (.var 0))))
  let U_poly : PolyBound := (BA.add PolyBound.linear).add (PolyBound.const 4)
  let U2 : PolyBound := U_poly.mul U_poly
  let U6 : PolyBound := (U2.mul U2).mul U2
  let B_loop : PolyBound := (PolyBound.const 900000).mul (U_poly.mul U6)
  let B_pre : PolyBound := (polyEvalCostBound BA).add ((PolyBound.const 20).mul PolyBound.linear)
  let B_tot : PolyBound := B_pre.add B_loop
  refine ⟨prog, B_tot, fun x => ?_⟩
  let n := x.length
  let m := BA.eval n
  let U := U_poly.eval n
  have hU_ge : m + (n + 1) + 4 ≤ U := by
    have h1 := BA.eval_add_ge PolyBound.linear n
    have h2 := (BA.add PolyBound.linear).eval_add_ge (PolyBound.const 4) n
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at h1 h2
    dsimp [U, U_poly, m]; omega
  have hU4 : 4 ≤ U := by omega
  have hU1 : 1 ≤ U := by omega
  let env1 := unary n :: [x]
  have hlen_x : RunsIn (wpLen (.var 0)) [x] (unary n) (n + 1 + n + 1) := by
    simpa [evalUnOp, n] using RunsIn.unOp .lenUnary (RunsIn.var 0 [x])
  have hv0_1 : RunsIn (.var 0) env1 (unary n) (n + 1) := by
    simpa [env1, unary_length] using RunsIn.var 0 env1
  have hpe := RunsIn.polyEval_unif BA hv0_1
  let env2 := unary m :: env1
  have hv0_2 : RunsIn (.var 0) env2 (unary m) (m + 1) := by
    simpa [env2, unary_length] using RunsIn.var 0 env2
  have hm1_r : RunsIn (wpConcat (.var 0) (.const [true])) env2 (unary (m + 1))
      (m + 1 + 2 + m + 1 + 1) := by
    have h := RunsIn.binOp .concat hv0_2 (RunsIn.const [true] env2)
    simp only [evalBinOp] at h; rw [unary_append_true] at h
    simpa [unary_length] using h
  have hloop0 := adviceLoop_runsIn 0 (wpConcat (.var 0) (.const [true])) n m (m + 1) U x _
    (by omega) (by omega) (by omega) hU4 hm1_r
  have hloop1 := adviceLoop_runsIn 1 (.var 0) n m m U x _
    (by omega) (by omega) (by omega) hU4 hv0_2
  have hcat := RunsIn.binOp .concat hloop0 hloop1
  simp only [evalBinOp] at hcat
  rw [← encodeWordList_append] at hcat
  have htot := RunsIn.letIn hlen_x (RunsIn.letIn hpe hcat)
  refine htot.mono ?_
  have hU5_le : U ^ 5 ≤ U ^ 6 := Nat.pow_le_pow_right hU1 (by omega)
  have hU1_le : U ≤ U ^ 6 := by simpa using Nat.pow_le_pow_right hU1 (by omega : 1 ≤ 6)
  have h16 : 1 ≤ U ^ 6 := Nat.one_le_pow 6 U hU1
  have hlen0 : (encodeWordList ((List.range (m + 1)).map fun i => unary (pair3 n 0 i))).length ≤
      250 * U ^ 5 := by
    have h1 := encodeWordList_length_le ((List.range (m + 1)).map fun i => unary (pair3 n 0 i))
      (120 * U ^ 4) (fun w hw => by
        rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
        have hi' := List.mem_range.mp hi
        simpa [unary_length] using pair3_le_of_le (by omega) (by omega) (by omega) hU1)
    simp only [List.length_map, List.length_range] at h1
    have hU5 : U ^ 5 = U * U ^ 4 := Nat.pow_succ'
    have h1U4 : 1 ≤ U ^ 4 := Nat.one_le_pow 4 U hU1
    have hmul : (m + 1) * (2 * (120 * U ^ 4) + 1) ≤ U * (250 * U ^ 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [h1, hU5, hmul]
  have hlen1 : (encodeWordList ((List.range m).map fun i => unary (pair3 n 1 i))).length ≤
      250 * U ^ 5 := by
    have h1 := encodeWordList_length_le ((List.range m).map fun i => unary (pair3 n 1 i))
      (120 * U ^ 4) (fun w hw => by
        rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
        have hi' := List.mem_range.mp hi
        simpa [unary_length] using pair3_le_of_le (by omega) (by omega) (by omega) hU1)
    simp only [List.length_map, List.length_range] at h1
    have hU5 : U ^ 5 = U * U ^ 4 := Nat.pow_succ'
    have h1U4 : 1 ≤ U ^ 4 := Nat.one_le_pow 4 U hU1
    have hmul : m * (2 * (120 * U ^ 4) + 1) ≤ U * (250 * U ^ 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [h1, hU5, hmul]
  have htot_ge := B_pre.eval_add_ge B_loop n
  have hBpre_ge := (polyEvalCostBound BA).eval_add_ge ((PolyBound.const 20).mul PolyBound.linear) n
  have hpre_b := polyEval_mul_cost_le BA (le_refl n)
  have hpe_n : polyEvalConst BA * (n + 1 + 1) * (n + 2) ^ (2 * BA.deg + 3) ≤
      polyEvalConst BA * (2 * n + 3) * (n + 2) ^ (2 * BA.deg + 3) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hU6_eq : U6.eval n = U ^ 6 := by simp only [U6, U2, PolyBound.eval_mul, U]; ring
  have hBloop_eq : B_loop.eval n = 900000 * (U * U ^ 6) := by
    simp only [B_loop, PolyBound.eval_mul, PolyBound.eval_const, U, hU6_eq]
  have hmul_sum : (m + 1) * (400000 * U ^ 6 + 1) + m * (400000 * U ^ 6 + 1) ≤
      800002 * (U * U ^ 6) := by
    have hsum_m : (m + 1) + m ≤ 2 * U := by omega
    have h2 : 400000 * U ^ 6 + 1 ≤ 400001 * U ^ 6 := by omega
    have h3 : ((m + 1) + m) * (400000 * U ^ 6 + 1) ≤ (2 * U) * (400001 * U ^ 6) :=
      Nat.mul_le_mul hsum_m h2
    have h4 : (m + 1) * (400000 * U ^ 6 + 1) + m * (400000 * U ^ 6 + 1) =
        ((m + 1) + m) * (400000 * U ^ 6 + 1) := by ring
    have h5 : (2 * U) * (400001 * U ^ 6) = 800002 * (U * U ^ 6) := by ring
    omega
  have hU6_le_UU6 : U ^ 6 ≤ U * U ^ 6 := Nat.le_mul_of_pos_left _ hU1
  simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at hBpre_ge
  dsimp only [B_tot, B_pre, m, n] at htot_ge hBpre_ge hpre_b hpe_n hBloop_eq hmul_sum hU_ge hlen0 hlen1 ⊢
  omega

private theorem leadingTrues_advice_ans (m : Nat) (a rest : Word) (ha : a.length ≤ m) :
    leadingTrues ((List.range (m + 1)).map (fun i => decide (i < a.length)) ++ rest) = a.length := by
  have hsplit : (List.range (m + 1)).map (fun i => decide (i < a.length)) =
      unary a.length ++ false :: (List.replicate (m - a.length) false) := by
    apply List.ext_getElem
    · simp [unary_length]; omega
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < a.length
      · rw [List.getElem_append_left (by simp [unary_length]; exact hlt)]
        simp [unary, hlt]
      · rw [List.getElem_append_right (by simp [unary_length]; omega)]
        simp only [unary_length]
        have hrep : (false :: List.replicate (m - a.length) false) =
            List.replicate (m - a.length + 1) false := rfl
        simp [hrep, hlt]
  rw [hsplit, List.append_assoc, List.cons_append]
  exact leadingTrues_unary_false _ _

/-- Every language in `P/poly` (`InPWithAdvice`) truth-table reduces (`≤_{tt}^p`) to a tally
language via non-adaptive unary advice queries. -/
theorem inPWithAdvice_implies_exists_tally_polyTTRed {L : Lang} (hL : InPWithAdvice L) :
    ∃ T : Lang, IsTally T ∧ PolyTTRed L T := by
  rcases hL with ⟨V, adv, BA, ⟨pV, BV, hBV⟩, hadv_len, hspec⟩
  refine ⟨adviceTally adv, adviceTally_isTally adv, adviceQueryList BA,
    fun x ans => V (encodePair x ((ans.drop (BA.eval x.length + 1)).take (leadingTrues ans))),
    adviceQueryList_polyWordFn BA, ?_, ?_⟩
  · -- Polynomial-time evaluator `WordProg`.
    let evProg : WordProg :=
      .letIn (decodePairFstProg (.var 0))
        (.letIn (decodePairSndProg (.var 1))
          (.letIn (.slice (.var 0)
              (wpConcat (polyEvalProg BA (wpLen (.var 1))) (.const [true]))
              (leadingTruesProg (.var 0)))
            (.call pV (encodePairProg (.var 2) (.var 0)))))
    let B_Vcall : PolyBound := BV.comp ((PolyBound.const 4).mul PolyBound.linear)
    let B_ev : PolyBound :=
      ((polyEvalCostBound BA).add ((PolyBound.const 500).mul (PolyBound.linear.mul PolyBound.linear))).add
        B_Vcall
    refine ⟨evProg, B_ev, fun z => ?_⟩
    let m := z.length
    let x := decodePairFst z
    let ans := decodePairSnd z
    let a := (ans.drop (BA.eval x.length + 1)).take (leadingTrues ans)
    have hx_le : x.length ≤ m := decodePairFst_length_le z
    have hans_le : ans.length ≤ m := decodePairSnd_length_le z
    have ha_le : a.length ≤ m := le_trans (le_trans (List.length_take_le' _ _) (by simp)) hans_le
    have hlt_le : leadingTrues ans ≤ ans.length := by
      have : ∀ w : Word, leadingTrues w ≤ w.length := by
        intro w; induction w with
        | nil => simp [leadingTrues]
        | cons b bs ih => cases b <;> simp [leadingTrues]; omega
      exact this ans
    have hr1 := RunsIn.decodePairFst (RunsIn.var 0 [z])
    simp only [List.getD_cons_zero] at hr1
    let e1 := x :: [z]
    have hr2 := RunsIn.decodePairSnd (RunsIn.var 1 e1)
    simp only [e1, List.getD_cons_succ, List.getD_cons_zero] at hr2
    let e2 := ans :: e1
    have hv0 : RunsIn (.var 0) e2 ans (ans.length + 1) := by simpa [e2] using RunsIn.var 0 e2
    have hv1 : RunsIn (.var 1) e2 x (x.length + 1) := by simpa [e2, e1] using RunsIn.var 1 e2
    have hxlen : RunsIn (wpLen (.var 1)) e2 (unary x.length) (x.length + 1 + x.length + 1) := by
      simpa [evalUnOp] using RunsIn.unOp .lenUnary hv1
    have hpe := RunsIn.polyEval_unif BA hxlen
    have hm1 := RunsIn.binOp .concat hpe (RunsIn.const [true] e2)
    simp only [evalBinOp] at hm1; rw [unary_append_true] at hm1
    have hlt := RunsIn.leadingTrues hv0
    have hsl := RunsIn.slice hv0 hm1 hlt
    simp only [unary_length] at hsl
    let e3 := a :: e2
    have hv2_3 : RunsIn (.var 2) e3 x (x.length + 1) := by simpa [e3, e2, e1] using RunsIn.var 2 e3
    have hv0_3 : RunsIn (.var 0) e3 a (a.length + 1) := by simpa [e3] using RunsIn.var 0 e3
    have henc := RunsIn.encodePair hv2_3 hv0_3
    have hVlen : (encodePair x a).length ≤ ((PolyBound.const 4).mul PolyBound.linear).eval m := by
      simp only [encodePair_length, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear]
      omega
    have hVrun : RunsIn pV [encodePair x a] [V (encodePair x a)] (B_Vcall.eval m) :=
      (hBV (encodePair x a)).mono (le_trans (BV.eval_mono hVlen) (BV.eval_comp_ge _ m))
    have hcall := RunsIn.call henc hVrun
    have htot := RunsIn.letIn hr1 (RunsIn.letIn hr2 (RunsIn.letIn hsl hcall))
    refine htot.mono ?_
    have h1 := ((polyEvalCostBound BA).add
      ((PolyBound.const 500).mul (PolyBound.linear.mul PolyBound.linear))).eval_add_ge B_Vcall m
    have h2 := (polyEvalCostBound BA).eval_add_ge
      ((PolyBound.const 500).mul (PolyBound.linear.mul PolyBound.linear)) m
    have hBA := polyEval_mul_cost_le BA hx_le
    have hx23 : x.length + 1 + x.length + 1 + 1 = 2 * x.length + 3 := by omega
    rw [← hx23] at hBA
    have hsq : ∀ k ≤ m, (k + 1) * (12 * k + 70) ≤ 82 * ((m + 1) * (m + 1)) := fun k hk => by
      nlinarith only [hk]
    have hsq1 := hsq m (le_refl m)
    have hsq2 : (m + 1) * (12 * m + 60) ≤ 82 * ((m + 1) * (m + 1)) :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) hsq1
    have hsq3 : (ans.length + 1) * (12 * ans.length + 40) ≤ 82 * ((m + 1) * (m + 1)) :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) (hsq ans.length hans_le)
    have hquad_eq : ((PolyBound.const 500).mul (PolyBound.linear.mul PolyBound.linear)).eval m =
        500 * ((m + 1) * (m + 1)) := by
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear]
    have hm_sq : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
    have h1_sq : 1 ≤ (m + 1) * (m + 1) := by nlinarith only []
    simp only [List.length_cons, List.length_nil]
    dsimp only [B_ev, m] at h1 h2 hBA hsq1 hsq2 hsq3 hquad_eq hm_sq h1_sq hx_le hans_le ha_le hlt_le ⊢
    omega
  · -- Semantic correctness: recovering `adv x.length` from the unary advice oracle.
    intro x
    rw [hspec x]
    let n := x.length
    let m := BA.eval n
    have ha_le : (adv n).length ≤ m := hadv_len n
    have hans : (adviceQueryList BA x).map (adviceTally adv) =
        (List.range (m + 1)).map (fun i => decide (i < (adv n).length)) ++
        (List.range m).map (fun i => (adv n).getD i false) := by
      simp only [adviceQueryList, List.map_append, List.map_map, Function.comp_def,
        adviceTally_tag0, adviceTally_tag1, n, m]
    dsimp only
    rw [hans, leadingTrues_advice_ans m (adv n) _ ha_le]
    have hdrop :
        ((List.range (m + 1)).map (fun i => decide (i < (adv n).length)) ++
         (List.range m).map (fun i => (adv n).getD i false)).drop (m + 1) =
        (List.range m).map (fun i => (adv n).getD i false) := by
      rw [List.drop_left' (by simp)]
    have hslice : (((List.range (m + 1)).map (fun i => decide (i < (adv n).length)) ++
        (List.range m).map (fun i => (adv n).getD i false)).drop (m + 1)).take (adv n).length =
        adv n := by
      rw [hdrop]
      apply List.ext_getElem
      · simp [Nat.min_eq_left ha_le]
      · intro i hi₁ hi₂
        simp only [List.getElem_take, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
    dsimp only [n, m] at hslice ⊢
    rw [hslice]

/-- Single scan step over an encoded word list with a prepended match-flag bit `[found] ++ rem`. -/
def memStep (q acc : Word) : Word :=
  if acc.tail.isEmpty then acc
  else (acc.headD false || decide (decodePairFst acc.tail = q)) :: decodePairSnd acc.tail

/-- Total membership lookup on an encoded word list `a`. -/
def memEncodedList (a q : Word) : Bool :=
  (Nat.iterate (memStep q) a.length (false :: a)).headD false

private theorem memStep_length_le (q acc : Word) : (memStep q acc).length ≤ acc.length := by
  unfold memStep
  split_ifs with h
  · exact le_refl _
  · cases acc with
    | nil => simp at h
    | cons b bs =>
      simp only [List.tail_cons, List.length_cons]
      exact Nat.succ_le_succ (decodePairSnd_length_le bs)

private theorem iterate_memStep_length_le (q acc : Word) (k : Nat) :
    (Nat.iterate (memStep q) k acc).length ≤ acc.length := by
  induction k generalizing acc with
  | zero => exact le_refl _
  | succ k ih =>
    simp only [Nat.iterate]
    exact le_trans (ih _) (memStep_length_le q acc)

private theorem iterate_memStep_encodeWordList (q : Word) :
    ∀ (k : Nat) (b : Bool) (ws : List Word), ws.length ≤ k →
      Nat.iterate (memStep q) k (b :: encodeWordList ws) = [b || decide (q ∈ ws)]
  | 0, b, ws, hk => by
    cases ws with
    | nil => simp [encodeWordList]
    | cons _ _ => simp at hk
  | k + 1, b, ws, hk => by
    simp only [Nat.iterate]
    cases ws with
    | nil =>
      have h1 : memStep q (b :: encodeWordList []) = b :: encodeWordList [] := by
        simp [memStep, encodeWordList]
      rw [h1]; exact iterate_memStep_encodeWordList q k b [] (by simp)
    | cons w ws' =>
      have hne : (encodeWordList (w :: ws')).isEmpty = false := by simp [encodeWordList]
      have h1 : memStep q (b :: encodeWordList (w :: ws')) =
          (b || decide (w = q)) :: encodeWordList ws' := by
        simp only [memStep, List.tail_cons, hne, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
        have heq : encodeWordList (w :: ws') = encodePair w (encodeWordList ws') := rfl
        simp only [heq, decodePairFst_encodePair, decodePairSnd_encodePair]
      rw [h1, iterate_memStep_encodeWordList q k (b || decide (w = q)) ws' (by simp at hk; omega)]
      congr 1; apply Bool.eq_iff_iff.mpr
      by_cases hqw : q = w
      · subst hqw; simp
      · have hne' : w ≠ q := fun h => hqw h.symm
        simp [hqw, hne']

/-- On any well-formed encoded word list `encodeWordList ws`, `memEncodedList` decides exact
list membership `q ∈ ws`. -/
theorem memEncodedList_encodeWordList (ws : List Word) (q : Word) :
    memEncodedList (encodeWordList ws) q = decide (q ∈ ws) := by
  have hlen : ws.length ≤ (encodeWordList ws).length := by
    induction ws with
    | nil => simp [encodeWordList]
    | cons _ _ ih => simp [encodeWordList]; omega
  unfold memEncodedList
  rw [iterate_memStep_encodeWordList q (encodeWordList ws).length false ws hlen]
  simp

/-- Concrete `WordProg` computing `[memEncodedList Lenc q]` on any environment. -/
def memEncodedListProg (eList eq : WordProg) : WordProg :=
  .letIn eList
    (.letIn (shiftProg 1 0 eq)
      (wpHead
        (.iter (.var 1) (wpConcat (.const [false]) (.var 1))
          (.letIn (.slice (.var 0) (.const [true]) (wpLen (.var 0)))
            (.ifBit (wpIsNil (.var 0))
              (.var 1)
              (wpConcat
                (wpNot (wpAnd (wpNot (wpHead (.var 1)))
                  (wpNot (wpEq (decodePairFstProg (.var 0)) (.var 3)))))
                (decodePairSndProg (.var 0))))))))

/-- `RunsIn` specification for `memEncodedListProg`. -/
theorem RunsIn.memEncodedList {eList eq : WordProg} {env : List Word} {a q : Word} {ca cq : Nat}
    (ha : RunsIn eList env a ca) (hq : RunsIn eq env q cq) :
    RunsIn (memEncodedListProg eList eq) env [BHL95.memEncodedList a q]
      (ca + cq + (a.length + 1) * (200 * (a.length + q.length + 2) ^ 2) + 50) := by
  let env1 := a :: env
  have hq1 : RunsIn (shiftProg 1 0 eq) env1 q cq := by
    simpa [env1] using RunsIn.weaken (mid := [a]) hq
  let env2 := q :: env1
  have hv1 : RunsIn (.var 1) env2 a (a.length + 1) := by simpa [env2, env1] using RunsIn.var 1 env2
  have hinit : RunsIn (wpConcat (.const [false]) (.var 1)) env2 (false :: a)
      (2 + (a.length + 1) + 1 + a.length + 1) := by
    have h := RunsIn.binOp .concat (RunsIn.const [false] env2) hv1
    simpa [evalBinOp] using h
  let inv : Nat → Word := fun k => Nat.iterate (memStep q) k (false :: a)
  have hstep_run := RunsIn.iter (inv := inv) hv1 hinit
    (cs := 195 * (a.length + q.length + 2) ^ 2) (fun idx _ => by
      let acc := inv idx
      have hacc_le : acc.length ≤ a.length + 1 := iterate_memStep_length_le q (false :: a) idx
      let senv := acc :: unary idx :: env2
      have hv0 : RunsIn (.var 0) senv acc (acc.length + 1) := by simpa [senv] using RunsIn.var 0 senv
      have hlen_acc : RunsIn (wpLen (.var 0)) senv (unary acc.length) (acc.length + 1 + acc.length + 1) := by
        simpa [evalUnOp] using RunsIn.unOp .lenUnary hv0
      have hsl : RunsIn (.slice (.var 0) (.const [true]) (wpLen (.var 0))) senv acc.tail
          (acc.length + 1 + 2 + (acc.length + 1 + acc.length + 1) + acc.length + 1 + acc.length + 1) := by
        have h := RunsIn.slice hv0 (RunsIn.const [true] senv) hlen_acc
        have htail : acc.tail.take acc.length = acc.tail := List.take_of_length_le (by simp)
        simpa [unary_length, htail] using h
      let senv1 := acc.tail :: senv
      have hrem_le : acc.tail.length ≤ a.length + 1 := le_trans (by simp) hacc_le
      have hcond : RunsIn (wpIsNil (.var 0)) senv1 [acc.tail.isEmpty]
          (acc.tail.length + 1 + acc.tail.length + 1) := by
        simpa [evalUnOp, senv1] using RunsIn.unOp .isNil (RunsIn.var 0 senv1)
      have hbranch : RunsIn (.ifBit (wpIsNil (.var 0)) (.var 1)
          (wpConcat (wpNot (wpAnd (wpNot (wpHead (.var 1)))
            (wpNot (wpEq (decodePairFstProg (.var 0)) (.var 3))))) (decodePairSndProg (.var 0))))
          senv1 (memStep q acc) (180 * (a.length + q.length + 2) ^ 2) := by
        unfold memStep
        cases hnil : acc.tail.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hv0' : RunsIn (.var 0) senv1 acc.tail (acc.tail.length + 1) := by
            simpa [senv1] using RunsIn.var 0 senv1
          have hv1' : RunsIn (.var 1) senv1 acc (acc.length + 1) := by
            simpa [senv1, senv] using RunsIn.var 1 senv1
          have hv3' : RunsIn (.var 3) senv1 q (q.length + 1) := by
            simpa [senv1, senv, env2] using RunsIn.var 3 senv1
          have hhd := RunsIn.unOp .headBit hv1'
          have hnhd := RunsIn.unOp .notBit hhd
          have hfst := RunsIn.decodePairFst hv0'
          have heq := RunsIn.binOp .eqWord hfst hv3'
          have hneq := RunsIn.unOp .notBit heq
          have hand := RunsIn.binOp .andBit hnhd hneq
          have hor := RunsIn.unOp .notBit hand
          have hsnd := RunsIn.decodePairSnd hv0'
          have hcat := RunsIn.binOp .concat hor hsnd
          simp only [evalUnOp, evalBinOp, List.headD_cons, Bool.not_and, Bool.not_not] at hcat
          have hif := RunsIn.ifBit (t := .var 1) (by simpa [hnil] using hcond) (by
            simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]; exact hcat)
          have hf_le : (BHL95.decodePairFst acc.tail).length ≤ a.length + 1 :=
            le_trans (decodePairFst_length_le _) hrem_le
          have hs_le : (BHL95.decodePairSnd acc.tail).length ≤ a.length + 1 :=
            le_trans (decodePairSnd_length_le _) hrem_le
          have hsq2 : (acc.tail.length + 1) * (12 * acc.tail.length + 70) ≤
              42 * (a.length + q.length + 2) ^ 2 := by
            have h1 : acc.tail.length + 1 ≤ a.length + q.length + 2 := by omega
            have h2 : 12 * acc.tail.length + 70 ≤ 42 * (a.length + q.length + 2) := by omega
            have h3 := Nat.mul_le_mul h1 h2
            rw [Nat.pow_two]; linarith
          have hsq1 : (acc.tail.length + 1) * (12 * acc.tail.length + 60) ≤
              42 * (a.length + q.length + 2) ^ 2 :=
            le_trans (Nat.mul_le_mul_left _ (by omega)) hsq2
          refine hif.mono ?_
          simp only [List.length_cons, List.length_nil]
          have hlin : a.length + q.length + 2 ≤ (a.length + q.length + 2) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.le_mul_self _
          have h4 : 4 ≤ (a.length + q.length + 2) ^ 2 :=
            Nat.pow_le_pow_left (by omega : 2 ≤ a.length + q.length + 2) 2
          omega
        · simp only [↓reduceIte]
          have hv1' : RunsIn (.var 1) senv1 acc (acc.length + 1) := by
            simpa [senv1, senv] using RunsIn.var 1 senv1
          have hif := RunsIn.ifBit
            (f := wpConcat (wpNot (wpAnd (wpNot (wpHead (.var 1)))
              (wpNot (wpEq (decodePairFstProg (.var 0)) (.var 3))))) (decodePairSndProg (.var 0)))
            (by simpa [hnil] using hcond)
            (by simp only [List.headD_cons, ↓reduceIte]; exact hv1')
          refine hif.mono ?_
          have hlin : a.length + q.length + 2 ≤ (a.length + q.length + 2) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.le_mul_self _
          omega
      have hstep_tot := RunsIn.letIn hsl hbranch
      have hinv_succ : memStep q acc = inv (idx + 1) := by
        have hgen : ∀ (k : Nat) (u : Word),
            memStep q (Nat.iterate (memStep q) k u) = Nat.iterate (memStep q) (k + 1) u := by
          intro k; induction k with
          | zero => intro u; rfl
          | succ k ih => intro u; exact ih (memStep q u)
        exact hgen idx (false :: a)
      rw [hinv_succ] at hstep_tot
      refine hstep_tot.mono ?_
      have hlin : a.length + q.length + 2 ≤ (a.length + q.length + 2) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_self _
      omega)
  have hhd_tot := RunsIn.unOp .headBit hstep_run
  simp only [evalUnOp] at hhd_tot
  have hfin := RunsIn.letIn ha (RunsIn.letIn hq1 hhd_tot)
  refine hfin.mono ?_
  have h1 : (inv a.length).length ≤ a.length + 1 := iterate_memStep_length_le q (false :: a) a.length
  have hsq : a.length + q.length + 2 ≤ (a.length + q.length + 2) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_self _
  have hmul : a.length * (195 * (a.length + q.length + 2) ^ 2 + 1) ≤
      a.length * (196 * (a.length + q.length + 2) ^ 2) :=
    Nat.mul_le_mul_left _ (by nlinarith only [hsq])
  have hmul2 : (a.length + 1) * (200 * (a.length + q.length + 2) ^ 2) =
      a.length * (196 * (a.length + q.length + 2) ^ 2) +
      4 * a.length * (a.length + q.length + 2) ^ 2 +
      200 * (a.length + q.length + 2) ^ 2 := by ring
  omega

/-- Finite list of all positive strings of `S` of length at most `K`. -/
noncomputable def sparseAdviceTable (S : Lang) (K : Nat) : List Word :=
  (List.range (K + 1)).flatMap fun len =>
    ((Finset.univ.filter fun w : Fin len → Bool => S (List.ofFn w) = true).toList).map List.ofFn

private theorem mem_sparseAdviceTable_iff {S : Lang} {K : Nat} {q : Word} (hq : q.length ≤ K) :
    q ∈ sparseAdviceTable S K ↔ S q = true := by
  simp only [sparseAdviceTable, List.mem_flatMap, List.mem_range, List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨len, _, w, hSw, rfl⟩; exact hSw
  · intro hSq
    let w : Fin q.length → Bool := fun j => q[j.1]'j.2
    have hw : List.ofFn w = q := by
      apply List.ext_getElem (by simp); intro i hi _; simp [w]
    exact ⟨q.length, by omega, w, by rw [hw]; exact hSq, hw⟩

private theorem sparseAdviceTable_encode_length_le {S : Lang} {p : PolyBound}
    (hp : ∀ n, (Finset.univ.filter fun w : Fin n → Bool => S (List.ofFn w) = true).card ≤ p.eval n)
    (K : Nat) :
    (encodeWordList (sparseAdviceTable S K)).length ≤ ((K + 1) * p.eval K) * (2 * K + 1) := by
  have hlen_each : ∀ w ∈ sparseAdviceTable S K, w.length ≤ K := by
    intro w hw
    simp only [sparseAdviceTable, List.mem_flatMap, List.mem_range, List.mem_map] at hw
    rcases hw with ⟨len, hlen, _, _, rfl⟩
    simp only [List.length_ofFn]; omega
  have hcard : (sparseAdviceTable S K).length ≤ (K + 1) * p.eval K := by
    unfold sparseAdviceTable
    rw [List.length_flatMap]
    have hsum : ∀ l : List Nat, (∀ m ∈ l, m ≤ K) →
        (l.map fun len => (Finset.univ.filter fun w : Fin len → Bool =>
          S (List.ofFn w) = true).card).sum ≤ l.length * p.eval K := by
      intro l; induction l with
      | nil => intro _; simp
      | cons m ms ih =>
        intro hm
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hmK : m ≤ K := hm m (by simp)
        have h1 : (Finset.univ.filter fun w : Fin m → Bool => S (List.ofFn w) = true).card ≤
            p.eval K := le_trans (hp m) (p.eval_mono hmK)
        have h2 := ih (fun j hj => hm j (by simp [hj]))
        rw [Nat.succ_mul]; omega
    have hmap_eq :
        ((List.range (K + 1)).map fun len => (((Finset.univ.filter fun w : Fin len → Bool =>
          S (List.ofFn w) = true).toList).map List.ofFn).length) =
        ((List.range (K + 1)).map fun len => (Finset.univ.filter fun w : Fin len → Bool =>
          S (List.ofFn w) = true).card) := by
      congr 1; funext len; simp
    rw [hmap_eq]
    simpa [List.length_range] using hsum (List.range (K + 1)) (fun m hm => by
      have := List.mem_range.mp hm; omega)
  exact le_trans (encodeWordList_length_le _ K hlen_each) (Nat.mul_le_mul_right _ hcard)

private theorem runRounds_eq_of_oracle_eq (M : OracleWordProg) (B₁ B₂ : Lang) (x : Word)
    (heq : ∀ q : Word, q.length ≤ M.queryLenBound.eval x.length → B₁ q = B₂ q) :
    ∀ (k : Nat) (st : Word), st.length ≤ M.stateBound.eval x.length →
      M.runRounds B₁ x k st = M.runRounds B₂ x k st
  | 0, _, _ => rfl
  | k + 1, st, hst => by
    simp only [OracleWordProg.runRounds]
    have hq := M.queryLen x st hst
    rw [heq _ hq]
    exact runRounds_eq_of_oracle_eq M B₁ B₂ x heq k _ (M.stepLen x st _ hst)

private def simulateOracleProg (M : OracleWordProg)
    (pInit pQuery pStep pFinish : WordProg) : WordProg :=
  .letIn (decodePairFstProg (.var 0))
    (.letIn (decodePairSndProg (.var 1))
      (.letIn
        (.iter (polyEvalProg M.queryCount (wpLen (.var 1))) (.call pInit (.var 1))
          (.letIn (.call pQuery (encodePairProg (.var 3) (.var 0)))
            (.letIn (memEncodedListProg (.var 3) (.var 0))
              (.call pStep (encodePairProg (.var 5) (encodePairProg (.var 2) (.var 0)))))))
        (.call pFinish (encodePairProg (.var 2) (.var 0)))))

private theorem simulateOracle_inP (M : OracleWordProg) :
    InP (fun z => M.eval (memEncodedList (decodePairSnd z)) (decodePairFst z)) := by
  rcases M.initPoly with ⟨pInit, BInit, hInit⟩
  rcases M.queryPoly with ⟨pQuery, BQuery, hQuery⟩
  rcases M.stepPoly with ⟨pStep, BStep, hStep⟩
  rcases M.finishPoly with ⟨pFinish, BFinish, hFinish⟩
  let B_arg : PolyBound := (PolyBound.const 10).mul (PolyBound.linear.add M.stateBound)
  let B_qrun : PolyBound := BQuery.comp B_arg
  let B_srun : PolyBound := BStep.comp B_arg
  let B_frun : PolyBound := BFinish.comp B_arg
  let B_memArg : PolyBound := (PolyBound.linear.add M.queryLenBound).add (PolyBound.const 2)
  let B_mem : PolyBound := (PolyBound.const 220).mul
    (PolyBound.linear.mul (B_memArg.mul B_memArg))
  let B_stepTot : PolyBound :=
    ((B_qrun.add B_srun).add B_mem).add ((PolyBound.const 100).mul B_arg)
  let B_pre : PolyBound :=
    (((polyEvalCostBound M.queryCount).add BInit).add B_frun).add
      ((PolyBound.const 500).mul (PolyBound.linear.mul PolyBound.linear))
  let B_tot : PolyBound := B_pre.add ((M.queryCount.add (PolyBound.const 5)).mul
    (B_stepTot.add (PolyBound.const 250)))
  refine ⟨simulateOracleProg M pInit pQuery pStep pFinish, B_tot, fun z => ?_⟩
  let m := z.length
  let x := decodePairFst z
  let a := decodePairSnd z
  have hx_le : x.length ≤ m := decodePairFst_length_le z
  have ha_le : a.length ≤ m := decodePairSnd_length_le z
  have hr1 := RunsIn.decodePairFst (RunsIn.var 0 [z])
  simp only [List.getD_cons_zero] at hr1
  let e1 := x :: [z]
  have hr2 := RunsIn.decodePairSnd (RunsIn.var 1 e1)
  simp only [e1, List.getD_cons_succ, List.getD_cons_zero] at hr2
  let e2 := a :: e1
  have hv1 : RunsIn (.var 1) e2 x (x.length + 1) := by simpa [e2, e1] using RunsIn.var 1 e2
  have hxlen : RunsIn (wpLen (.var 1)) e2 (unary x.length) (x.length + 1 + x.length + 1) := by
    simpa [evalUnOp] using RunsIn.unOp .lenUnary hv1
  have hcnt := RunsIn.polyEval_unif M.queryCount hxlen
  have hinit_r := RunsIn.call hv1 ((hInit x).mono (BInit.eval_mono hx_le))
  let inv : Nat → Word := fun k => M.runRounds (memEncodedList a) x k (M.initFn x)
  have hinv_len : ∀ k, (inv k).length ≤ M.stateBound.eval x.length := fun k =>
    M.runRounds_len_le _ x k _ (M.initLen x)
  have hinv_succ : ∀ k, M.stepFn x (inv k) (memEncodedList a (M.queryFn x (inv k))) = inv (k + 1) := by
    intro k
    have hgen : ∀ j st, M.stepFn x (M.runRounds (memEncodedList a) x j st)
        (memEncodedList a (M.queryFn x (M.runRounds (memEncodedList a) x j st))) =
        M.runRounds (memEncodedList a) x (j + 1) st := by
      intro j; induction j with
      | zero => intro st; rfl
      | succ j ih => intro st; exact ih _
    exact hgen k (M.initFn x)
  have hiter := RunsIn.iter (inv := inv) hcnt hinit_r (cs := B_stepTot.eval m + 200) (fun idx _ => by
    let st := inv idx
    have hst_le : st.length ≤ M.stateBound.eval x.length := hinv_len idx
    have hst_m : st.length ≤ M.stateBound.eval m := le_trans hst_le (M.stateBound.eval_mono hx_le)
    let q := M.queryFn x st
    have hq_le : q.length ≤ M.queryLenBound.eval m :=
      le_trans (M.queryLen x st hst_le) (M.queryLenBound.eval_mono hx_le)
    let b := memEncodedList a q
    let senv := st :: unary idx :: e2
    have hv3 : RunsIn (.var 3) senv x (x.length + 1) := by simpa [senv, e2, e1] using RunsIn.var 3 senv
    have hv0 : RunsIn (.var 0) senv st (st.length + 1) := by simpa [senv] using RunsIn.var 0 senv
    have henc_q := RunsIn.encodePair hv3 hv0
    have harg_q : (encodePair x st).length ≤ B_arg.eval m := by
      have ha1 := PolyBound.linear.eval_add_ge M.stateBound m
      simp only [B_arg, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear,
        encodePair_length] at ha1 ⊢
      omega
    have hq_call_inner : RunsIn pQuery [encodePair x st] q (B_qrun.eval m) := by
      have h1 := hQuery (encodePair x st)
      simp only [decodePairFst_encodePair, decodePairSnd_encodePair] at h1
      exact h1.mono (le_trans (BQuery.eval_mono harg_q) (BQuery.eval_comp_ge B_arg m))
    have hq_call := RunsIn.call henc_q hq_call_inner
    let senv1 := q :: senv
    have hv3_1 : RunsIn (.var 3) senv1 a (a.length + 1) := by simpa [senv1, senv, e2] using RunsIn.var 3 senv1
    have hv0_1 : RunsIn (.var 0) senv1 q (q.length + 1) := by simpa [senv1] using RunsIn.var 0 senv1
    have hmem_r := RunsIn.memEncodedList hv3_1 hv0_1
    let senv2 := [b] :: senv1
    have hv5_2 : RunsIn (.var 5) senv2 x (x.length + 1) := by
      simpa [senv2, senv1, senv, e2, e1] using RunsIn.var 5 senv2
    have hv2_2 : RunsIn (.var 2) senv2 st (st.length + 1) := by
      simpa [senv2, senv1, senv] using RunsIn.var 2 senv2
    have hv0_2 : RunsIn (.var 0) senv2 [b] 2 := by simpa [senv2] using RunsIn.var 0 senv2
    have henc_sb := RunsIn.encodePair hv2_2 hv0_2
    have henc_xsb := RunsIn.encodePair hv5_2 henc_sb
    have harg_s : (encodePair x (encodePair st [b])).length ≤ B_arg.eval m := by
      have ha1 := PolyBound.linear.eval_add_ge M.stateBound m
      simp only [B_arg, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear,
        encodePair_length, List.length_cons, List.length_nil] at ha1 ⊢
      omega
    have hs_call_inner : RunsIn pStep [encodePair x (encodePair st [b])] (M.stepFn x st b) (B_srun.eval m) := by
      have h1 := hStep (encodePair x (encodePair st [b]))
      simp only [decodePairFst_encodePair, decodePairSnd_encodePair, List.headD_cons] at h1
      exact h1.mono (le_trans (BStep.eval_mono harg_s) (BStep.eval_comp_ge B_arg m))
    have hs_call := RunsIn.call henc_xsb hs_call_inner
    have hstep_all := RunsIn.letIn hq_call (RunsIn.letIn hmem_r hs_call)
    have hval : M.stepFn x st b = inv (idx + 1) := hinv_succ idx
    rw [hval] at hstep_all
    refine hstep_all.mono ?_
    have hmem_le : (a.length + 1) * (200 * (a.length + q.length + 2) ^ 2) + 10 * q.length ≤
        B_mem.eval m := by
      have hma1 := PolyBound.linear.eval_add_ge M.queryLenBound m
      have hma2 := (PolyBound.linear.add M.queryLenBound).eval_add_ge (PolyBound.const 2) m
      simp only [PolyBound.eval_linear, PolyBound.eval_const] at hma1 hma2
      have hma : a.length + q.length + 2 ≤ B_memArg.eval m := by dsimp [B_memArg]; omega
      have hsq : (a.length + q.length + 2) ^ 2 ≤ B_memArg.eval m * B_memArg.eval m := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hma hma
      have hpart1 : (a.length + 1) * (200 * (a.length + q.length + 2) ^ 2) ≤
          200 * ((m + 1) * (B_memArg.eval m * B_memArg.eval m)) := by
        have h1 : (a.length + 1) * (200 * (a.length + q.length + 2) ^ 2) =
            200 * ((a.length + 1) * (a.length + q.length + 2) ^ 2) := by ring
        rw [h1]; exact Nat.mul_le_mul_left 200 (Nat.mul_le_mul (by omega) hsq)
      have hpart2 : 10 * q.length ≤ 20 * ((m + 1) * (B_memArg.eval m * B_memArg.eval m)) := by
        have h1 : q.length ≤ B_memArg.eval m := by omega
        have h2 : B_memArg.eval m ≤ B_memArg.eval m * B_memArg.eval m := Nat.le_mul_self _
        have h3 : B_memArg.eval m * B_memArg.eval m ≤
            (m + 1) * (B_memArg.eval m * B_memArg.eval m) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      simp only [B_mem, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear]
      omega
    have hst1 := ((B_qrun.add B_srun).add B_mem).eval_add_ge ((PolyBound.const 100).mul B_arg) m
    have hst2 := (B_qrun.add B_srun).eval_add_ge B_mem m
    have hst3 := B_qrun.eval_add_ge B_srun m
    have harg_ge : m + M.stateBound.eval m + 1 ≤ B_arg.eval m := by
      have ha1 := PolyBound.linear.eval_add_ge M.stateBound m
      simp only [B_arg, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at ha1 ⊢
      omega
    have h100_eq : ((PolyBound.const 100).mul B_arg).eval m = 100 * B_arg.eval m := by
      simp only [PolyBound.eval_mul, PolyBound.eval_const]
    simp only [List.length_cons, List.length_nil, encodePair_length]
    dsimp only [B_stepTot, m] at hst1 hst2 hst3 h100_eq harg_ge hmem_le hx_le ha_le hst_m ⊢
    omega)
  let stFin := inv (M.queryCount.eval x.length)
  have hstFin_le : stFin.length ≤ M.stateBound.eval m :=
    le_trans (hinv_len _) (M.stateBound.eval_mono hx_le)
  let e3 := stFin :: e2
  have hv2_3 : RunsIn (.var 2) e3 x (x.length + 1) := by simpa [e3, e2, e1] using RunsIn.var 2 e3
  have hv0_3 : RunsIn (.var 0) e3 stFin (stFin.length + 1) := by simpa [e3] using RunsIn.var 0 e3
  have henc_fin := RunsIn.encodePair hv2_3 hv0_3
  have harg_f : (encodePair x stFin).length ≤ B_arg.eval m := by
    have ha1 := PolyBound.linear.eval_add_ge M.stateBound m
    simp only [B_arg, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear,
      encodePair_length] at ha1 ⊢
    omega
  have hf_call_inner : RunsIn pFinish [encodePair x stFin] [M.finishFn x stFin] (B_frun.eval m) := by
    have h1 := hFinish (encodePair x stFin)
    simp only [decodePairFst_encodePair, decodePairSnd_encodePair] at h1
    exact h1.mono (le_trans (BFinish.eval_mono harg_f) (BFinish.eval_comp_ge B_arg m))
  have hf_call := RunsIn.call henc_fin hf_call_inner
  have htot := RunsIn.letIn hr1 (RunsIn.letIn hr2 (RunsIn.letIn (by simpa [unary_length] using hiter) hf_call))
  refine htot.mono ?_
  have hbtot := B_pre.eval_add_ge ((M.queryCount.add (PolyBound.const 5)).mul
    (B_stepTot.add (PolyBound.const 250))) m
  have hbpre1 := (((polyEvalCostBound M.queryCount).add BInit).add B_frun).eval_add_ge
    ((PolyBound.const 500).mul (PolyBound.linear.mul PolyBound.linear)) m
  have hbpre2 := ((polyEvalCostBound M.queryCount).add BInit).eval_add_ge B_frun m
  have hbpre3 := (polyEvalCostBound M.queryCount).eval_add_ge BInit m
  have hqc_b := polyEval_mul_cost_le M.queryCount hx_le
  have hx23 : x.length + 1 + x.length + 1 + 1 = 2 * x.length + 3 := by omega
  rw [← hx23] at hqc_b
  have hloop_b : M.queryCount.eval x.length * (B_stepTot.eval m + 200 + 1) +
      4 * B_stepTot.eval m ≤
      ((M.queryCount.add (PolyBound.const 5)).mul (B_stepTot.add (PolyBound.const 250))).eval m := by
    have hc1 := M.queryCount.eval_add_ge (PolyBound.const 5) m
    have hc2 := B_stepTot.eval_add_ge (PolyBound.const 250) m
    simp only [PolyBound.eval_const] at hc1 hc2
    have hqm : M.queryCount.eval x.length ≤ M.queryCount.eval m := M.queryCount.eval_mono hx_le
    simp only [PolyBound.eval_mul]
    have h1 : M.queryCount.eval x.length * (B_stepTot.eval m + 200 + 1) + 4 * B_stepTot.eval m ≤
        (M.queryCount.eval x.length + 5) * (B_stepTot.eval m + 250) := by ring_nf; omega
    exact le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
  have hstFin_arg : stFin.length ≤ B_stepTot.eval m := by
    have hst1 := ((B_qrun.add B_srun).add B_mem).eval_add_ge ((PolyBound.const 100).mul B_arg) m
    have harg_ge : m + M.stateBound.eval m + 1 ≤ B_arg.eval m := by
      have ha1 := PolyBound.linear.eval_add_ge M.stateBound m
      simp only [B_arg, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at ha1 ⊢
      omega
    have h100_eq : ((PolyBound.const 100).mul B_arg).eval m = 100 * B_arg.eval m := by
      simp only [PolyBound.eval_mul, PolyBound.eval_const]
    dsimp only [B_stepTot] at hst1 ⊢; omega
  have hsq1 : (m + 1) * (12 * m + 70) ≤ 82 * ((m + 1) * (m + 1)) := by nlinarith only []
  have hsq2 : (m + 1) * (12 * m + 60) ≤ 82 * ((m + 1) * (m + 1)) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hsq1
  have hquad_eq : ((PolyBound.const 500).mul (PolyBound.linear.mul PolyBound.linear)).eval m =
      500 * ((m + 1) * (m + 1)) := by
    simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear]
  have hm_sq : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
  have h1_sq : 1 ≤ (m + 1) * (m + 1) := by nlinarith only []
  dsimp only [B_tot, B_pre, m] at hbtot hbpre1 hbpre2 hbpre3 hqc_b hloop_b ⊢
  dsimp only [m] at hstFin_arg hsq1 hsq2 hquad_eq hm_sq h1_sq hx_le ha_le
  omega

/-- Every language Turing-reducible (`≤_T^p`) to a sparse language lies in `P/poly`
(`InPWithAdvice`), using the polynomial-length encoded table of all positive strings of `S` up to
the maximum query length. -/
theorem polyTuringRed_sparse_implies_inPWithAdvice {L S : Lang}
    (hred : PolyTuringRed L S) (hS : IsSparse S) : InPWithAdvice L := by
  rcases hred with ⟨M, hM⟩
  rcases hS with ⟨p, hp⟩
  let adv : Nat → Word := fun n => encodeWordList (sparseAdviceTable S (M.queryLenBound.eval n))
  let A_poly : PolyBound :=
    ((M.queryLenBound.add (PolyBound.const 1)).mul (p.comp M.queryLenBound)).mul
      (((PolyBound.const 2).mul M.queryLenBound).add (PolyBound.const 1))
  refine ⟨fun z => M.eval (memEncodedList (decodePairSnd z)) (decodePairFst z),
    adv, A_poly, simulateOracle_inP M, ?_, ?_⟩
  · intro n
    have h1 := sparseAdviceTable_encode_length_le hp (M.queryLenBound.eval n)
    have ha1 := M.queryLenBound.eval_add_ge (PolyBound.const 1) n
    have ha2 := p.eval_comp_ge M.queryLenBound n
    have ha3 := ((PolyBound.const 2).mul M.queryLenBound).eval_add_ge (PolyBound.const 1) n
    simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha1 ha3
    simp only [adv, A_poly, PolyBound.eval_mul]
    exact le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul (by omega) ha2) (by omega))
  · intro x
    rw [hM x]
    simp only [decodePairFst_encodePair, decodePairSnd_encodePair, OracleWordProg.eval]
    have hrun := runRounds_eq_of_oracle_eq M S (memEncodedList (adv x.length)) x (fun q hq => by
      dsimp only [adv]
      rw [memEncodedList_encodeWordList]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact (mem_sparseAdviceTable_iff hq).symm) (M.queryCount.eval x.length) (M.initFn x)
      (M.initLen x)
    rw [hrun]

/-- **Five-Way `P/poly` Equivalence (`bhl95_five_way_ppoly_equivalence`):**
`P/poly = R_{tt}(TALLY) = R_{tt}(SPARSE) = R_T(TALLY) = R_T(SPARSE)`. -/
theorem bhl95_five_way_ppoly_equivalence (L : Lang) :
    (InPWithAdvice L ↔ ∃ T : Lang, IsTally T ∧ PolyTTRed L T) ∧
    ((∃ T : Lang, IsTally T ∧ PolyTTRed L T) ↔ ∃ S : Lang, IsSparse S ∧ PolyTTRed L S) ∧
    ((∃ S : Lang, IsSparse S ∧ PolyTTRed L S) ↔ ∃ T : Lang, IsTally T ∧ PolyTuringRed L T) ∧
    ((∃ T : Lang, IsTally T ∧ PolyTuringRed L T) ↔ ∃ S : Lang, IsSparse S ∧ PolyTuringRed L S) := by
  have h1 : InPWithAdvice L → ∃ T, IsTally T ∧ PolyTTRed L T :=
    inPWithAdvice_implies_exists_tally_polyTTRed
  have h2 : (∃ T, IsTally T ∧ PolyTTRed L T) → ∃ S, IsSparse S ∧ PolyTTRed L S :=
    fun ⟨T, hT, hred⟩ => ⟨T, hT.isSparse, hred⟩
  have h3 : (∃ S, IsSparse S ∧ PolyTTRed L S) → ∃ S, IsSparse S ∧ PolyTuringRed L S :=
    fun ⟨S, hS, hred⟩ => ⟨S, hS, hred.toTuring⟩
  have h4 : (∃ S, IsSparse S ∧ PolyTuringRed L S) → InPWithAdvice L :=
    fun ⟨S, hS, hred⟩ => polyTuringRed_sparse_implies_inPWithAdvice hred hS
  have h5 : (∃ T, IsTally T ∧ PolyTTRed L T) → ∃ T, IsTally T ∧ PolyTuringRed L T :=
    fun ⟨T, hT, hred⟩ => ⟨T, hT, hred.toTuring⟩
  have h6 : (∃ T, IsTally T ∧ PolyTuringRed L T) → ∃ S, IsSparse S ∧ PolyTuringRed L S :=
    fun ⟨T, hT, hred⟩ => ⟨T, hT.isSparse, hred⟩
  exact ⟨⟨h1, fun h => h4 (h3 (h2 h))⟩,
         ⟨h2, fun h => h1 (h4 (h3 h))⟩,
         ⟨fun h => h5 (h1 (h4 (h3 h))), fun h => h2 (h1 (h4 (h6 h)))⟩,
         ⟨h6, fun h => h5 (h1 (h4 h))⟩⟩

/-- **Closure Equality 2 (`bhl95_tt_closure_sparse_iff_tally`):**
`R_{tt}(SPARSE) = R_{tt}(TALLY)`. -/
theorem bhl95_tt_closure_sparse_iff_tally (L : Lang) :
    (∃ S : Lang, IsSparse S ∧ PolyTTRed L S) ↔
      (∃ T : Lang, IsTally T ∧ PolyTTRed L T) :=
  (bhl95_five_way_ppoly_equivalence L).2.1.symm

/-- **Closure Equality 3 (`bhl95_turing_closure_sparse_iff_tally`):**
`R_T(SPARSE) = R_T(TALLY)`. -/
theorem bhl95_turing_closure_sparse_iff_tally (L : Lang) :
    (∃ S : Lang, IsSparse S ∧ PolyTuringRed L S) ↔
      (∃ T : Lang, IsTally T ∧ PolyTuringRed L T) :=
  (bhl95_five_way_ppoly_equivalence L).2.2.2.symm

/-! ## Section 3: Co-Sparse Duality & Class `≤_c^p`-Hardness Equivalence -/

/-- **Co-Sparse Disjunctive & Truth-Table Duality (`bhl95_co_sparse_disj_to_tally`):**
For every sparse language `S`, its complement `Sᶜ` disjunctively reduces (`≤_d^p`) to the co-tally
language `T_Sᶜ` AND truth-table reduces (`≤_{tt}^p`) to the tally language `T_S`. -/
theorem bhl95_co_sparse_disj_to_tally {S : Lang} (hS : IsSparse S) :
    ∃ T : Lang, IsTally T ∧ PolyDisjRed (complLang S) (complLang T) ∧
      PolyTTRed (complLang S) T := by
  obtain ⟨T, hT, hconj⟩ := bhl95_sparse_conj_reduces_to_tally hS
  have hdisj : PolyDisjRed (complLang S) (complLang T) :=
    (polyConjRed_iff_polyDisjRed_compl S T).mp hconj
  rcases hconj with ⟨Q, hQ, hspec⟩
  have htt : PolyTTRed (complLang S) T := by
    refine ⟨Q, fun _ ans => !isUnary ans, hQ, ?_, fun x => ?_⟩
    · refine ⟨wpNot (isUnaryProg (decodePairSndProg (.var 0))), ⟨210, 2⟩, fun z => ?_⟩
      have h1 := RunsIn.unOp .notBit (RunsIn.isUnary (RunsIn.decodePairSnd (RunsIn.var 0 [z])))
      simp only [evalUnOp, List.getD_cons_zero, List.headD_cons] at h1
      have hs : (decodePairSnd z).length ≤ z.length := decodePairSnd_length_le z
      exact h1.mono (by simp only [PolyBound.eval, List.length_cons, List.length_nil]; nlinarith only [hs])
    · apply Bool.eq_iff_iff.mpr
      simp only [complLang, Bool.not_eq_true']
      constructor
      · intro hSf
        cases hU : isUnary ((Q x).map T)
        · rfl
        · exfalso
          have hall : ∀ q ∈ Q x, T q = true := by
            intro q hq
            exact (isUnary_iff_all_true _).mp hU (T q) (List.mem_map_of_mem hq)
          have hSt := (hspec x).mpr hall
          rw [hSf] at hSt; cases hSt
      · intro hUf
        cases hSx : S x
        · rfl
        · exfalso
          have hUt : isUnary ((Q x).map T) = true := by
            rw [isUnary_iff_all_true]
            intro b hb
            rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
            exact (hspec x).mp hSx q hq
          rw [hUf] at hUt; cases hUt
  exact ⟨T, hT, hdisj, htt⟩

/-- **Class `≤_c^p`-Hardness Equivalence (`bhl95_hard_sparse_iff_hard_tally`):**
Any language class `C : Lang → Prop` has a sparse `≤_c^p`-hard language iff it has a tally
`≤_c^p`-hard language. -/
theorem bhl95_hard_sparse_iff_hard_tally (C : Lang → Prop) :
    (∃ S : Lang, IsSparse S ∧ ∀ L : Lang, C L → PolyConjRed L S) ↔
      (∃ T : Lang, IsTally T ∧ ∀ L : Lang, C L → PolyConjRed L T) := by
  constructor
  · rintro ⟨S, hS, hhard⟩
    obtain ⟨T, hT, hST⟩ := bhl95_sparse_conj_reduces_to_tally hS
    exact ⟨T, hT, fun L hL => (hhard L hL).trans hST⟩
  · rintro ⟨T, hT, hhard⟩
    exact ⟨T, hT.isSparse, hhard⟩

/-- **`NP` `≤_c^p`-Completeness Preservation (`bhl95_np_conj_complete_sparse_iff_tally`):**
`NP` has a sparse `≤_c^p`-complete language iff `NP` has a tally `≤_c^p`-complete language. -/
theorem bhl95_np_conj_complete_sparse_iff_tally :
    (∃ S : Lang, InNP S ∧ IsSparse S ∧ ∀ L : Lang, InNP L → PolyConjRed L S) ↔
      (∃ T : Lang, InNP T ∧ IsTally T ∧ ∀ L : Lang, InNP L → PolyConjRed L T) := by
  constructor
  · rintro ⟨S, hNP, ⟨p, hp⟩, hhard⟩
    have hT_np := bhl95_tally_in_np_of_sparse_in_np (p := p) hNP
    have hST : PolyConjRed S (bhl95Tally S p) := by
      refine ⟨bhl95QueryList p, bhl95QueryList_polyWordFn p, fun x => ?_⟩
      let n := x.length
      let S_n : Finset (Fin n → Bool) :=
        Finset.univ.filter fun w : Fin n → Bool => S (List.ofFn w) = true
      let xv : Fin n → Bool := fun j => x[j.1]'j.2
      have hx_eq : List.ofFn xv = x := by
        apply List.ext_getElem (by simp [n]); intro i hi _; simp [xv]
      have hmem_S : S x = true ↔ xv ∈ S_n := by simp [S_n, hx_eq]
      rw [hmem_S, bhl95_crt_prime_isolator S_n (hp n) xv]
      have hinf : Set.Infinite {q : Nat | Nat.Prime q} := Nat.infinite_setOfPred_prime
      constructor
      · intro hall q hq
        rcases List.mem_map.mp hq with ⟨i, hi, rfl⟩
        have hi_lt : i < p.eval n * n + 1 := List.mem_range.mp hi
        have hp_pos : 0 < Nat.nth Nat.Prime i := (Nat.nth_mem_of_infinite hinf i).pos
        rw [bhl95Tally_unary_pair3_iff S p hi_lt (Nat.mod_lt _ hp_pos)]
        rcases hall i hi_lt with ⟨y, hy, hmod⟩
        refine ⟨List.ofFn y, by simp [n], (Finset.mem_filter.mp hy).2, ?_⟩
        rw [hx_eq] at hmod; exact hmod.symm
      · intro hall i hi_lt
        have hq_mem : unary (pair3 n i (wordToNat x % Nat.nth Nat.Prime i)) ∈ bhl95QueryList p x :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, rfl⟩
        have hp_pos : 0 < Nat.nth Nat.Prime i := (Nat.nth_mem_of_infinite hinf i).pos
        rcases (bhl95Tally_unary_pair3_iff S p hi_lt (Nat.mod_lt _ hp_pos)).mp (hall _ hq_mem) with
          ⟨y, hylen, hSy, hmod⟩
        let yv : Fin n → Bool := fun j => y[j.1]'(by omega)
        have hy_eq : List.ofFn yv = y := by
          apply List.ext_getElem (by simp [hylen]); intro k hk _; simp [yv]
        refine ⟨yv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy_eq]; exact hSy⟩, ?_⟩
        rw [hx_eq, hy_eq]; exact hmod.symm
    exact ⟨bhl95Tally S p, hT_np.2, hT_np.1, fun L hL => (hhard L hL).trans hST⟩
  · rintro ⟨T, hNP, hT, hhard⟩
    exact ⟨T, hNP, hT.isSparse, hhard⟩

end PNP.BHL95
