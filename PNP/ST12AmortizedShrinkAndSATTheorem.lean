/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ST12B2FormulaLinearNodeCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators

/-!
# Seto–Tamaki (2012/2013) Pure-Rational Shrinkage, `EvalFormula`, & `Theorem 1.1` (`B_2`-SAT)

Formalizes Section 3 of Kazuhisa Seto and Suguru Tamaki, *"A Satisfiability Algorithm and
Average-Case Hardness for Formulas over the Full Binary Basis"* (*ECCC TR12-071*, 2012,
`https://eccc.weizmann.ac.il/report/2012/071/`; *CCC 2012*, `doi:10.1109/ccc.2012.29`;
*Computational Complexity* 22(2):245–274, 2013, `doi:10.1007/s00037-013-0067-7`), with zero
black boxes, zero external axioms, and zero `log`/`exp` in the core shrinkage analysis:

1. **Pure-`Nat` MGF Chernoff (`27^B < 32^B`), Exact Bernoulli-Telescoping `Fact 3.2`, & `Lemma 3.1`:**
   - Proves `∑_X 2^{B - |X|} = 3^B`, `32^B · bad^3 ≤ 27^B · (2^B)^3`, and `bad · 2^{B/18} ≤ 2^B`.
   - Refutes the printed missing-`β` `Fact 3.2` (`[ST12-E4]`) and loose `β B ≤ α n` block sizing
     (`29/125 > 1/5`, `[ST12-P2-E8]`), then proves pure-rational Bernoulli-telescoping `Fact 3.2`
     under tightened block sizing `β B ≤ α n / 3` (`n ≥ 3 β / α`) and repaired `Lemma 3.1`.
2. **Corrected `EvalFormula`, Computation Tree `CompTree`, & `Lemmas 3.3–3.6` (`[ST12-E5, E5b]`):**
   - Fixes `Case 3a`/`3b` off-by-one indexing (`[ST12-E5]`), proves density monotonicity
     (`L̃(u) / m_u ≤ c₀`) and XOR-prefix 50/50 balance for overlapping `3a'`/`3b'` blocks
     (`st12_xor_prefix_balance`, `[ST12-E5b]`).
   - Proves `Lemma 3.3`, exact uniform independence `Lemma 3.4`, depth-`D` shrinkage `Lemma 3.5`,
     and repaired `Lemma 3.6` with `δ = 1 / (2 c₀)` (`st12_lemma3_6_good_depth_d`).
3. **Deterministic `2^{(1 - μ_c) n}` `B_2`-Formula SAT (`Theorem 1.1`) & Deep-Leaf Tail Bound:**
   - Proves soundness, completeness, and deterministic runtime `poly(n, L(φ)) · 2^{(1 - μ_c) n}`
     of `evalFormula` (`st12_theorem1_1_sat_time_nat`, `st12_theorem1_1_sat_time_real`, and `B2Form`
     wrapper `st12_theorem1_1_b2form_sat`), plus the `d(p) > D` / `d(p) > D + β` leaf measure tail
     bound (`st12_deep_leaf_measure_bound`) used by Section 4 average-case hardness.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ST12AmortizedShrinkAndSATTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.FMP82FullBasisFormulaCore (B2Form)
open PNP.XORCommFourierSparsityCore (vecZero vecUnit vecXor f2Dot)
open PNP.ST12B2FormulaLinearNodeCore
open PNP.ST12B2FormulaLinearNodeCore.STForm

/-! ## Section 1: Pure-`Nat` `t = 1/2` MGF Chernoff (`27^B < 32^B`), `Fact 3.2`, & `Lemma 3.1` -/

/-- Hamming weight `#{i : Fin B | X i = true}` of a Boolean tuple. -/
def hammingWeight {B : Nat} (X : Fin B → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin B => X i = true).card

/-- Exact pure-`Nat` MGF identity (`t = 1/2`): `∑_X 2 ^ (B - |X|) = 3 ^ B`. -/
theorem st12_chernoff_mgf_identity (B : Nat) :
    ∑ X : Fin B → Bool, 2 ^ (B - hammingWeight X) = 3 ^ B := by
  have hterm : ∀ X : Fin B → Bool,
      2 ^ (B - hammingWeight X) = ∏ i : Fin B, (if X i = true then (1 : Nat) else 2) := by
    intro X
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B)))
      (p := fun i => X i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    dsimp only [hammingWeight]; omega
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin B) (b : Bool) => if b = true then (1 : Nat) else 2)]
  have h3 : ∀ _ : Fin B, (∑ b : Bool, if b = true then (1 : Nat) else 2) = 3 := fun _ => by decide
  simp [h3]

/-- Pure-`Nat` `27^B < 32^B` cube Chernoff bound for `3 * |X| ≤ B`. -/
theorem st12_chernoff_bad_cube_le (B : Nat) :
    let bad := Finset.univ.filter fun X : Fin B → Bool => 3 * hammingWeight X ≤ B
    32 ^ B * bad.card ^ 3 ≤ 27 ^ B * (2 ^ B) ^ 3 := by
  intro bad
  have hle_each : ∀ X ∈ bad, 2 ^ (B - B / 3) ≤ 2 ^ (B - hammingWeight X) := by
    intro X hX; have h3 := (Finset.mem_filter.mp hX).2
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmarkov : bad.card * 2 ^ (B - B / 3) ≤ 3 ^ B := by
    calc bad.card * 2 ^ (B - B / 3) = ∑ _X ∈ bad, 2 ^ (B - B / 3) := by simp
      _ ≤ ∑ X ∈ bad, 2 ^ (B - hammingWeight X) := Finset.sum_le_sum hle_each
      _ ≤ ∑ X : Fin B → Bool, 2 ^ (B - hammingWeight X) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 3 ^ B := st12_chernoff_mgf_identity B
  have hcube : (bad.card * 2 ^ (B - B / 3)) ^ 3 ≤ (3 ^ B) ^ 3 := Nat.pow_le_pow_left hmarkov 3
  have h4 : 4 ^ B ≤ (2 ^ (B - B / 3)) ^ 3 := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h27 : (3 ^ B) ^ 3 = 27 ^ B := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  have h4b : 4 ^ B * bad.card ^ 3 ≤ 27 ^ B := by
    rw [mul_pow, mul_comm, h27] at hcube
    exact (Nat.mul_le_mul_right _ h4).trans hcube
  have h32 : 32 ^ B = 4 ^ B * (2 ^ B) ^ 3 := by
    rw [← pow_mul, mul_comm B 3, pow_mul, ← mul_pow]; rfl
  calc 32 ^ B * bad.card ^ 3 = (4 ^ B * bad.card ^ 3) * (2 ^ B) ^ 3 := by rw [h32]; ring
    _ ≤ 27 ^ B * (2 ^ B) ^ 3 := Nat.mul_le_mul_right _ h4b

/-- Pure-`Nat` exponential Chernoff tail: `#{X : Fin B → Bool | 3 * |X| ≤ B} * 2 ^ (B / 18) ≤ 2 ^ B`. -/
theorem st12_chernoff_bad_exp_le (B : Nat) :
    (Finset.univ.filter fun X : Fin B → Bool => 3 * hammingWeight X ≤ B).card * 2 ^ (B / 18) ≤ 2 ^ B := by
  set bad := Finset.univ.filter fun X : Fin B → Bool => 3 * hammingWeight X ≤ B
  set q := B / 18
  have hbase : 27 ^ 18 * 8 ≤ 32 ^ 18 := by decide
  have h18q : 18 * q ≤ B := Nat.mul_div_le B 18
  have hpow_le : 27 ^ B * 8 ^ q ≤ 32 ^ B := by
    have hsplit : B = 18 * q + (B - 18 * q) := (Nat.add_sub_of_le h18q).symm
    conv_lhs => rw [hsplit, pow_add, pow_mul]
    conv_rhs => rw [hsplit, pow_add, pow_mul]
    calc (27 ^ 18) ^ q * 27 ^ (B - 18 * q) * 8 ^ q
        = (27 ^ 18 * 8) ^ q * 27 ^ (B - 18 * q) := by rw [mul_pow]; ring
      _ ≤ (32 ^ 18) ^ q * 32 ^ (B - 18 * q) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hbase q) (Nat.pow_le_pow_left (by decide) _)
  have hcube_ineq : 32 ^ B * (bad.card * 2 ^ q) ^ 3 ≤ 32 ^ B * (2 ^ B) ^ 3 := by
    have hc := st12_chernoff_bad_cube_le B
    have h8 : (2 ^ q) ^ 3 = 8 ^ q := by rw [← pow_mul, mul_comm, pow_mul]; rfl
    calc 32 ^ B * (bad.card * 2 ^ q) ^ 3 = (32 ^ B * bad.card ^ 3) * 8 ^ q := by rw [mul_pow, h8]; ring
      _ ≤ (27 ^ B * (2 ^ B) ^ 3) * 8 ^ q := Nat.mul_le_mul_right _ hc
      _ = (27 ^ B * 8 ^ q) * (2 ^ B) ^ 3 := by ring
      _ ≤ 32 ^ B * (2 ^ B) ^ 3 := Nat.mul_le_mul_right _ hpow_le
  have hcancel : (bad.card * 2 ^ q) ^ 3 ≤ (2 ^ B) ^ 3 :=
    Nat.le_of_mul_le_mul_left hcube_ineq (by positivity)
  by_contra hgt
  have hlt := Nat.pow_lt_pow_left (Nat.lt_of_not_le hgt) (by decide : 3 ≠ 0)
  omega

/-- **`[ST12-P2-E8]` Refutation (`st12_p2_e8_block_sizing_refutation`):**
Loose block sizing `β * B ≤ α * n` leaks past `2 * α`: at `α = 1/10, β = 8, n = 1000, B = 12`
(`8 * 12 = 96 ≤ 100`), `M = 112`, `J = 9`, yet `(n - (J - 1) * β * B) / n = 29 / 125 > 1 / 5 = 2 * α`. -/
theorem st12_p2_e8_block_sizing_refutation :
    8 * 12 ≤ 100 ∧ ((1000 - ((112 / 12 : Nat) - 1) * (8 * 12) : Nat) : ℚ) / 1000 = 29 / 125 ∧
    (2 : ℚ) * (1 / 10) < 29 / 125 := by norm_num

/-- **`[ST12-E4]` Refutation (`st12_e4_missing_beta_refutation`):**
Setting `ζ = α = 1/16` (missing factor `β = 8`) at `n = 1600` (`B = 100`, `34` successes in block `0`)
yields `((1 - 1 / 1336)^34)^24 > 2 * (1 / 16)`. -/
theorem st12_e4_missing_beta_refutation :
    (2 : ℚ) * (1 / 16) < ((1 - 1 / (1336 : ℚ)) ^ 34) ^ 24 := by
  have hb := rat_bernoulli_ge_neg_one (x := -(1 / (1336 : ℚ))) (by norm_num) (34 * 24)
  have heq : (1 : ℚ) + -(1 / 1336) = 1 - 1 / 1336 := by ring
  rw [heq] at hb; norm_num at hb
  have hgoal : ((1 - 1 / (1336 : ℚ)) ^ 34) ^ 24 = (1335 / 1336 : ℚ) ^ 816 := by
    rw [← pow_mul]; norm_num
  have hcmp : (2 : ℚ) * (1 / 16) < 65 / 167 := by norm_num
  rw [hgoal]; exact lt_of_lt_of_le hcmp hb

/-- Number of `β`-step chunks `M = ⌊(1 - α) n / β⌋`. -/
noncomputable def st12Steps (α : ℚ) (β n : Nat) : Nat :=
  Nat.floor ((1 - α) * (n : ℚ) / (β : ℚ))

/-- Total depth `D = β * M`. -/
noncomputable def st12Depth (α : ℚ) (β n : Nat) : Nat := β * st12Steps α β n

/-- Tightened Chernoff block length `B = ⌊α n / (3 β)⌋` (`[ST12-P2-E8]`: `β * B ≤ α * n / 3`). -/
noncomputable def st12BlockSize (α : ℚ) (β n : Nat) : Nat :=
  Nat.floor (α * (n : ℚ) / (3 * (β : ℚ)))

/-- Number of full `B`-chunk blocks `J = M / B`. -/
noncomputable def st12NumBlocks (α : ℚ) (β n : Nat) : Nat :=
  st12Steps α β n / st12BlockSize α β n

/-- Canonical `δ_c = 1 / (2 * c0)` repairing printed `Lemma 3.6` (`[ST12-E5]`). -/
def st12Delta (c0 : Nat) : ℚ := 1 / (2 * (c0 : ℚ))

/-- Canonical `α_c = δ_c ^ (3 * (8 c0) * (8 c0^2)) / 2 = (1 / (2 c0)) ^ (192 c0^3) / 2`. -/
def st12Alpha (c0 : Nat) : ℚ := (st12Delta c0) ^ (3 * (8 * c0) * (8 * c0 ^ 2)) / 2

/-- Admissibility invariants for tightened `[ST12-P2-E8]` block parameters. -/
theorem st12_block_params_valid {α : ℚ} {β n : Nat} (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hβ : 1 ≤ β) (hn : 3 * (β : ℚ) ≤ α * (n : ℚ)) :
    let M := st12Steps α β n
    let D := st12Depth α β n
    let B := st12BlockSize α β n
    let J := st12NumBlocks α β n
    1 ≤ B ∧ 3 * (β : ℚ) * (B : ℚ) ≤ α * (n : ℚ) ∧ 2 ≤ J ∧ B * J ≤ M ∧
    D < n ∧ α * (n : ℚ) ≤ ((n - D : Nat) : ℚ) ∧ ((n - D : Nat) : ℚ) < α * (n : ℚ) + (β : ℚ) ∧
    ((n - (J - 1) * (β * B) : Nat) : ℚ) < 2 * α * (n : ℚ) ∧
    (∀ i < M, 2 ≤ n - β * i) := by
  intro M D B J
  have hβpos : (0 : ℚ) < (β : ℚ) := by exact_mod_cast hβ
  have hαn_pos : 0 < α * (n : ℚ) := lt_of_lt_of_le (by positivity) hn
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    by_contra hle; push Not at hle
    have hle0 : α * (n : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0.le hle; linarith
  have hB1 : 1 ≤ B := by
    dsimp only [B, st12BlockSize]
    have hge1 : ((1 : Nat) : ℚ) ≤ α * (n : ℚ) / (3 * (β : ℚ)) := by
      rw [Nat.cast_one, one_le_div (by positivity)]; linarith
    exact Nat.le_floor hge1
  have hB_ub : 3 * (β : ℚ) * (B : ℚ) ≤ α * (n : ℚ) := by
    have hfl : (B : ℚ) ≤ α * (n : ℚ) / (3 * (β : ℚ)) := Nat.floor_le (by positivity)
    have hm := mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℚ) ≤ 3 * (β : ℚ))
    rwa [mul_div_cancel₀ _ (by positivity)] at hm
  have hM_le : (β : ℚ) * (M : ℚ) ≤ (1 - α) * (n : ℚ) := by
    have h1α : 0 ≤ 1 - α := by linarith
    have hfl : (M : ℚ) ≤ (1 - α) * (n : ℚ) / (β : ℚ) := Nat.floor_le (by positivity)
    have hm := mul_le_mul_of_nonneg_left hfl hβpos.le
    rwa [mul_div_cancel₀ _ hβpos.ne'] at hm
  have hM_gt : (1 - α) * (n : ℚ) < (β : ℚ) * ((M + 1 : Nat) : ℚ) := by
    have hlt := Nat.lt_floor_add_one ((1 - α) * (n : ℚ) / (β : ℚ))
    have hm := mul_lt_mul_of_pos_left hlt hβpos
    rwa [mul_div_cancel₀ _ hβpos.ne', ← Nat.cast_add_one] at hm
  have hDn_q : (D : ℚ) < (n : ℚ) := by
    have hD_eq : (D : ℚ) = (β : ℚ) * (M : ℚ) := by dsimp only [D, st12Depth]; push_cast; rfl
    rw [hD_eq]; nlinarith
  have hDn : D < n := by exact_mod_cast hDn_q
  have hnD_ge : α * (n : ℚ) ≤ ((n - D : Nat) : ℚ) := by
    rw [Nat.cast_sub hDn.le]
    have hD_eq : (D : ℚ) = (β : ℚ) * (M : ℚ) := by dsimp only [D, st12Depth]; push_cast; rfl
    linarith
  have hnD_lt : ((n - D : Nat) : ℚ) < α * (n : ℚ) + (β : ℚ) := by
    rw [Nat.cast_sub hDn.le]
    have hD_eq : (D : ℚ) = (β : ℚ) * (M : ℚ) := by dsimp only [D, st12Depth]; push_cast; rfl
    push_cast at hM_gt; linarith
  have h2BM : 2 * B ≤ M := by
    have hq : (2 * B : ℚ) < (M + 1 : ℚ) := by
      have h1 : (β : ℚ) * (2 * B : ℚ) ≤ (2 / 3 : ℚ) * (α * (n : ℚ)) := by linarith
      have h2 : (β : ℚ) * (2 * B : ℚ) < (β : ℚ) * ((M + 1 : Nat) : ℚ) := by nlinarith
      push_cast at h2; exact lt_of_mul_lt_mul_left h2 hβpos.le
    have hnat : 2 * B < M + 1 := by exact_mod_cast hq
    omega
  have hJ2 : 2 ≤ J := by
    dsimp only [J, st12NumBlocks]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hBJ : B * J ≤ M := Nat.mul_div_le M B
  have hrem_lt : M - B * J + 1 ≤ B := by
    have hB0 : 0 < B := by omega
    have h1 : M < B * (J + 1) := by
      dsimp only [J, st12NumBlocks]; exact Nat.lt_mul_div_succ M hB0
    rw [Nat.mul_add, mul_one] at h1; omega
  have hAJ1_lt : ((n - (J - 1) * (β * B) : Nat) : ℚ) < 2 * α * (n : ℚ) := by
    have hsplit : n - (J - 1) * (β * B) = (n - D) + β * (M - B * J) + β * B := by
      have hJM : (J - 1) * (β * B) + β * (M - B * J) + β * B = β * M := by
        have h1 : (J - 1) * B + B = B * J := by
          have hs := Nat.sub_add_cancel (show 1 ≤ J by omega); nlinarith
        calc (J - 1) * (β * B) + β * (M - B * J) + β * B
            = β * ((J - 1) * B + B) + β * (M - B * J) := by ring
          _ = β * (B * J) + β * (M - B * J) := by rw [h1]
          _ = β * (B * J + (M - B * J)) := by rw [← mul_add]
          _ = β * M := by rw [Nat.add_sub_of_le hBJ]
      have hDdef : D = β * M := rfl
      rw [hDdef]; omega
    rw [hsplit]; push_cast
    have hrem_q : ((M - B * J : Nat) : ℚ) + 1 ≤ (B : ℚ) := by exact_mod_cast hrem_lt
    have hβ_rem : (β : ℚ) * ((M - B * J : Nat) : ℚ) + (β : ℚ) ≤ (β : ℚ) * (B : ℚ) := by nlinarith
    linarith
  have hi2 : ∀ i < M, 2 ≤ n - β * i := by
    intro i hi
    have hbi : β * i ≤ D := Nat.mul_le_mul_left β hi.le
    have h3 : (3 : ℚ) ≤ ((n - D : Nat) : ℚ) := by
      have hβ1 : (1 : ℚ) ≤ (β : ℚ) := by exact_mod_cast hβ
      linarith
    have h3n : 3 ≤ n - D := by exact_mod_cast h3
    omega
  exact ⟨hB1, hB_ub, hJ2, hBJ, hDn, hnD_ge, hnD_lt, hAJ1_lt, hi2⟩

private theorem bernoulli_inv_step {A h : Nat} (hA : 2 ≤ A) (hh : 1 ≤ h) :
    ((1 : ℚ) - 1 / (A : ℚ)) ^ h < (A : ℚ) / ((A + h : Nat) : ℚ) := by
  have hApos : (0 : ℚ) < (A : ℚ) := by positivity
  have hAm1_pos : (0 : ℚ) < (A : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA
    linarith
  have h1m : (1 : ℚ) - 1 / (A : ℚ) = ((A : ℚ) - 1) / (A : ℚ) := by field_simp [hApos.ne']
  have hinv : (1 : ℚ) + 1 / ((A : ℚ) - 1) = (A : ℚ) / ((A : ℚ) - 1) := by field_simp [hAm1_pos.ne']; ring
  have hprod1 : ((1 : ℚ) - 1 / (A : ℚ)) * ((1 : ℚ) + 1 / ((A : ℚ) - 1)) = 1 := by
    rw [h1m, hinv]; field_simp [hApos.ne', hAm1_pos.ne']
  have hbern := rat_bernoulli_ge_neg_one (x := 1 / ((A : ℚ) - 1))
    (by linarith [div_nonneg zero_le_one hAm1_pos.le]) h
  have hstrict : (1 : ℚ) + (h : ℚ) / (A : ℚ) < 1 + (h : ℚ) * (1 / ((A : ℚ) - 1)) := by
    have hhpos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
    have hdiv := div_lt_div_of_pos_left hhpos hAm1_pos (by linarith : (A : ℚ) - 1 < (A : ℚ))
    rw [mul_one_div]; linarith
  have hgt : ((A + h : Nat) : ℚ) / (A : ℚ) < ((1 : ℚ) + 1 / ((A : ℚ) - 1)) ^ h := by
    have heq : ((A + h : Nat) : ℚ) / (A : ℚ) = 1 + (h : ℚ) / (A : ℚ) := by push_cast; field_simp [hApos.ne']
    rw [heq]; exact lt_of_lt_of_le hstrict hbern
  have hpos_lhs : 0 < ((1 : ℚ) - 1 / (A : ℚ)) ^ h := by rw [h1m]; positivity
  have hmul := mul_lt_mul_of_pos_left hgt hpos_lhs
  rw [← mul_pow, hprod1, one_pow, mul_div_assoc', div_lt_one hApos] at hmul
  rw [lt_div_iff₀ (by positivity : (0 : ℚ) < ((A + h : Nat) : ℚ))]
  exact hmul

/-- **Exact Pure-Rational Bernoulli-Telescoping `Fact 3.2` (`[ST12-E4, P2-E8]`):**
Zero `log`, zero `exp`: if every block `j ∈ {1, ..., J - 1}` of length `B = ⌊α n / (3 β)⌋` has
`3 * ∑_{i ∈ I_j} X_i ≥ B`, then `(∏_{i=0}^{M-1} (1 - 1 / (n - β i))^{X_i}) ^ (3 β) < 2 α`. -/
theorem st12_fact3_2_bernoulli_telescope {α : ℚ} {β n : Nat} (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hβ : 1 ≤ β) (hn : 3 * (β : ℚ) ≤ α * (n : ℚ))
    (X : Fin (st12Steps α β n) → Bool)
    (hblocks : ∀ j : Nat, 1 ≤ j → ∀ hj : j < st12NumBlocks α β n,
      st12BlockSize α β n ≤ 3 * (Finset.univ.filter fun t : Fin (st12BlockSize α β n) =>
        X ⟨j * st12BlockSize α β n + t.val, by
          have hv := (st12_block_params_valid hα0 hα4 hβ hn).2.2.2.1
          have h1 : (j + 1) * st12BlockSize α β n ≤ st12BlockSize α β n * st12NumBlocks α β n := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ hj
          nlinarith [t.isLt]⟩ = true).card) :
    (∏ i : Fin (st12Steps α β n),
      (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^ (if X i then 1 else 0)) ^ (3 * β) < 2 * α := by
  let M := st12Steps α β n; let B := st12BlockSize α β n; let J := st12NumBlocks α β n
  obtain ⟨hB1, _, hJ2, hBJ, _, _, _, hAJ1_lt, hi2⟩ := st12_block_params_valid hα0 hα4 hβ hn
  set f : Fin M → ℚ := fun i => (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^ (if X i then 1 else 0)
  have hf_bounds : ∀ i : Fin M, 0 ≤ f i ∧ f i ≤ 1 := fun i => by
    have h2 := hi2 i.val i.isLt
    have hpos : (0 : ℚ) < ((n - β * i.val : Nat) : ℚ) := by positivity
    have h1le : (1 : ℚ) ≤ ((n - β * i.val : Nat) : ℚ) := by exact_mod_cast (show 1 ≤ n - β * i.val by omega)
    have hdiv_le : (1 : ℚ) / ((n - β * i.val : Nat) : ℚ) ≤ 1 := by rw [div_le_one hpos]; exact h1le
    dsimp only [f]; cases X i with
    | false => simp
    | true =>
        simp only [↓reduceIte, pow_one]
        exact ⟨by linarith, by linarith [div_nonneg zero_le_one hpos.le]⟩
  let blockSet : Fin J → Finset (Fin M) := fun j =>
    Finset.univ.filter fun i => j.val * B ≤ i.val ∧ i.val < (j.val + 1) * B
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter fun j : Fin J => 1 ≤ j.val : Set (Fin J)) blockSet := by
    intro j1 _ j2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi1 hi2'
    have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2').2
    apply hne; apply Fin.ext; by_contra hnv
    rcases Nat.lt_or_gt_of_ne hnv with hlt | hgt
    · have hm : (j1.val + 1) * B ≤ j2.val * B := Nat.mul_le_mul_right B hlt; omega
    · have hm : (j2.val + 1) * B ≤ j1.val * B := Nat.mul_le_mul_right B hgt; omega
  have hdrop : ∏ i : Fin M, f i ≤
      ∏ j ∈ Finset.univ.filter (fun j : Fin J => 1 ≤ j.val), ∏ i ∈ blockSet j, f i := by
    rw [← Finset.prod_biUnion hdisj]
    set U := (Finset.univ.filter fun j : Fin J => 1 ≤ j.val).biUnion blockSet
    rw [← Finset.prod_sdiff (Finset.subset_univ U)]
    have hle1 : ∏ i ∈ Finset.univ \ U, f i ≤ 1 := by
      have haux : ∀ s : Finset (Fin M), ∏ i ∈ s, f i ≤ 1 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
            rw [Finset.prod_insert ha]
            calc f a * ∏ i ∈ s, f i ≤ 1 * 1 :=
                  mul_le_mul (hf_bounds a).2 ihs (Finset.prod_nonneg fun i _ => (hf_bounds i).1) zero_le_one
              _ = 1 := one_mul 1
      exact haux (Finset.univ \ U)
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => (hf_bounds i).1) hle1
  have hblock_step : ∀ j : Fin J, 1 ≤ j.val →
      (∏ i ∈ blockSet j, f i) ^ (3 * β) <
        ((n - j.val * (β * B) : Nat) : ℚ) / ((n - (j.val - 1) * (β * B) : Nat) : ℚ) := by
    intro j hj1
    have hjB_le : (j.val + 1) * B ≤ M := by
      calc (j.val + 1) * B ≤ J * B := Nat.mul_le_mul_right B j.isLt
        _ = B * J := mul_comm J B
        _ ≤ M := hBJ
    have hA_ge2 : 2 ≤ n - j.val * (β * B) := by
      have hidx : j.val * B < M := by nlinarith
      have h2 := hi2 (j.val * B) hidx; rwa [show j.val * (β * B) = β * (j.val * B) by ring]
    have hAj_eq : (n - j.val * (β * B)) + β * B = n - (j.val - 1) * (β * B) := by
      have hsub1 : (j.val - 1) * (β * B) + β * B = j.val * (β * B) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hj1]
      have hle_n : j.val * (β * B) ≤ n := by
        have h2 := hi2 (j.val * B) (by nlinarith); rw [show j.val * (β * B) = β * (j.val * B) by ring]; omega
      omega
    have hApos : (0 : ℚ) < ((n - j.val * (β * B) : Nat) : ℚ) := by positivity
    let idxFn : Fin B → Fin M := fun t => ⟨j.val * B + t.val, by nlinarith [t.isLt]⟩
    have hbij : ∏ i ∈ blockSet j, f i = ∏ t : Fin B, f (idxFn t) := by
      symm; refine Finset.prod_bij (fun t _ => idxFn t)
        (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [idxFn]; constructor <;> nlinarith [t.isLt]⟩)
        (fun t1 _ t2 _ heq => Fin.ext (by have h := congrArg Fin.val heq; dsimp only [idxFn] at h; omega))
        (fun i hi => by
          have h := (Finset.mem_filter.mp hi).2; rw [Nat.add_one_mul] at h
          exact ⟨⟨i.val - j.val * B, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only [idxFn]; omega)⟩)
        (fun _ _ => rfl)
    set c_j := (Finset.univ.filter fun t : Fin B => X (idxFn t) = true).card
    have hterm_le : ∀ t : Fin B, f (idxFn t) ≤
        (1 - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ (if X (idxFn t) then 1 else 0) := by
      intro t; dsimp only [f]; cases hXt : X (idxFn t)
      · simp
      · simp only [↓reduceIte, pow_one]
        have hle_den : n - β * (idxFn t).val ≤ n - j.val * (β * B) := by
          dsimp only [idxFn]; have hle : j.val * (β * B) ≤ β * (j.val * B + t.val) := by nlinarith
          omega
        have hpos_i : (0 : ℚ) < ((n - β * (idxFn t).val : Nat) : ℚ) := by
          have h2 := hi2 (idxFn t).val (idxFn t).isLt; positivity
        have hdiv : 1 / ((n - j.val * (β * B) : Nat) : ℚ) ≤ 1 / ((n - β * (idxFn t).val : Nat) : ℚ) :=
          one_div_le_one_div_of_le hpos_i (by exact_mod_cast hle_den)
        linarith
    have hprod_le : ∏ t : Fin B, f (idxFn t) ≤ (1 - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ c_j := by
      calc ∏ t : Fin B, f (idxFn t)
          ≤ ∏ t : Fin B, (1 - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ (if X (idxFn t) then 1 else 0) :=
            Finset.prod_le_prod₀ (fun t _ => (hf_bounds (idxFn t)).1) (fun t _ => hterm_le t)
        _ = (1 - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ (∑ t : Fin B, if X (idxFn t) then 1 else 0) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ = (1 - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ c_j := by congr 1; simp [c_j]
    have hbase_nn : 0 ≤ (1 : ℚ) - 1 / ((n - j.val * (β * B) : Nat) : ℚ) := by
      have h1 : (1 : ℚ) ≤ ((n - j.val * (β * B) : Nat) : ℚ) := by exact_mod_cast (show 1 ≤ n - j.val * (β * B) by omega)
      have hd : 1 / ((n - j.val * (β * B) : Nat) : ℚ) ≤ 1 := by rw [div_le_one hApos]; exact h1
      linarith
    have hbase_le1 : (1 : ℚ) - 1 / ((n - j.val * (β * B) : Nat) : ℚ) ≤ 1 := by
      linarith [div_nonneg zero_le_one hApos.le]
    have hpow_mono : ((1 : ℚ) - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ (c_j * (3 * β)) ≤
        ((1 : ℚ) - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ (β * B) := by
      have hcj : B ≤ 3 * c_j := by
        simpa only [B, c_j, idxFn] using hblocks j.val hj1 j.isLt
      exact pow_le_pow_of_le_one hbase_nn hbase_le1 (by nlinarith)
    have hstep := bernoulli_inv_step hA_ge2 (show 1 ≤ β * B by nlinarith)
    rw [hAj_eq] at hstep
    calc (∏ i ∈ blockSet j, f i) ^ (3 * β)
        = (∏ t : Fin B, f (idxFn t)) ^ (3 * β) := by rw [hbij]
      _ ≤ ((1 - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ c_j) ^ (3 * β) :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun t _ => (hf_bounds _).1) hprod_le _
      _ = (1 - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ (c_j * (3 * β)) := by rw [← pow_mul]
      _ ≤ (1 - 1 / ((n - j.val * (β * B) : Nat) : ℚ)) ^ (β * B) := hpow_mono
      _ < ((n - j.val * (β * B) : Nat) : ℚ) / ((n - (j.val - 1) * (β * B) : Nat) : ℚ) := hstep
  have htele : ∀ k : Nat, 1 ≤ k → k < J →
      ∏ j ∈ Finset.Ico 1 (k + 1),
        (((n - j * (β * B) : Nat) : ℚ) / ((n - (j - 1) * (β * B) : Nat) : ℚ)) =
        ((n - k * (β * B) : Nat) : ℚ) / (n : ℚ) := by
    intro k hk1; induction k with
    | zero => omega
    | succ m ih =>
        intro hmJ; by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := by omega
          rw [Finset.prod_Ico_succ_top (by omega), ih hm1 (by omega)]
          have hposm : ((n - m * (β * B) : Nat) : ℚ) ≠ 0 := by
            have hidx : m * B < M := by
              have hmB : (m + 1) * B ≤ B * J := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hmJ.le
              nlinarith
            have h2 := hi2 (m * B) hidx; rw [show m * (β * B) = β * (m * B) by ring]; positivity
          simp only [Nat.add_sub_cancel]; field_simp [hposm]
  have hprod_fin : ∏ j ∈ Finset.univ.filter (fun j : Fin J => 1 ≤ j.val),
      (((n - j.val * (β * B) : Nat) : ℚ) / ((n - (j.val - 1) * (β * B) : Nat) : ℚ)) =
      ((n - (J - 1) * (β * B) : Nat) : ℚ) / (n : ℚ) := by
    have hrew : ∏ j ∈ Finset.univ.filter (fun j : Fin J => 1 ≤ j.val),
        (((n - j.val * (β * B) : Nat) : ℚ) / ((n - (j.val - 1) * (β * B) : Nat) : ℚ)) =
        ∏ j ∈ Finset.Ico 1 J,
          (((n - j * (β * B) : Nat) : ℚ) / ((n - (j - 1) * (β * B) : Nat) : ℚ)) := by
      refine Finset.prod_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hrew, show J = (J - 1) + 1 by omega]; exact htele (J - 1) (by omega) (by omega)
  have hne : (Finset.univ.filter fun j : Fin J => 1 ≤ j.val).Nonempty :=
    ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hprod_lt : (∏ j ∈ Finset.univ.filter (fun j : Fin J => 1 ≤ j.val), ∏ i ∈ blockSet j, f i) ^ (3 * β) <
      ((n - (J - 1) * (β * B) : Nat) : ℚ) / (n : ℚ) := by
    rw [← Finset.prod_pow, ← hprod_fin]
    have hlt_prod : ∀ (s : Finset (Fin J)) (g1 g2 : Fin J → ℚ), s.Nonempty →
        (∀ j ∈ s, 0 ≤ g1 j) → (∀ j ∈ s, g1 j < g2 j) → ∏ j ∈ s, g1 j < ∏ j ∈ s, g2 j := by
      intro s g1 g2 hne' h0 hlt'
      induction s using Finset.induction_on with
      | empty => exact absurd hne' (by simp)
      | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha0 : 0 ≤ g1 a := h0 a (Finset.mem_insert_self a s)
          have halt : g1 a < g2 a := hlt' a (Finset.mem_insert_self a s)
          by_cases hs : s.Nonempty
          · have hsub := ihs hs (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
              (fun j hj => hlt' j (Finset.mem_insert_of_mem hj))
            have hsp0 : 0 ≤ ∏ j ∈ s, g1 j := Finset.prod_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj)
            have hgp : 0 < g2 a := lt_of_le_of_lt ha0 halt
            calc g1 a * ∏ j ∈ s, g1 j ≤ g2 a * ∏ j ∈ s, g1 j := mul_le_mul_of_nonneg_right halt.le hsp0
              _ < g2 a * ∏ j ∈ s, g2 j := mul_lt_mul_of_pos_left hsub hgp
          · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simpa using halt
    exact hlt_prod _ _ _ hne
      (fun j _ => pow_nonneg (Finset.prod_nonneg fun i _ => (hf_bounds i).1) _)
      (fun j hj => hblock_step j (Finset.mem_filter.mp hj).2)
  have hnpos : (0 : ℚ) < (n : ℚ) := by have h2 := hi2 0 (by nlinarith); positivity
  have hratio_lt : ((n - (J - 1) * (β * B) : Nat) : ℚ) / (n : ℚ) < 2 * α := by
    rw [div_lt_iff₀ hnpos]; exact hAJ1_lt
  have hgoal_eq : (∏ i : Fin (st12Steps α β n),
        (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^ (if X i then 1 else 0)) ^ (3 * β) =
      (∏ i : Fin M, f i) ^ (3 * β) := rfl
  rw [hgoal_eq]
  calc (∏ i : Fin M, f i) ^ (3 * β)
      ≤ (∏ j ∈ Finset.univ.filter (fun j : Fin J => 1 ≤ j.val), ∏ i ∈ blockSet j, f i) ^ (3 * β) :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => (hf_bounds i).1) hdrop _
    _ < ((n - (J - 1) * (β * B) : Nat) : ℚ) / (n : ℚ) := hprod_lt
    _ < 2 * α := hratio_lt

/-- Exact rational trivial-shrinkage telescope: `∏_{i=0}^{D-1} (1 - 1 / (n - i)) = (n - D) / n`. -/
theorem st12_trivial_telescope (n D : Nat) (hDn : D < n) :
    ∏ i : Fin D, ((1 : ℚ) - 1 / ((n - i.val : Nat) : ℚ)) = ((n - D : Nat) : ℚ) / (n : ℚ) := by
  induction D with
  | zero =>
      have hnpos : (n : ℚ) ≠ 0 := by positivity
      simp [div_self hnpos]
  | succ k ih =>
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hnk : (0 : ℚ) < ((n - k : Nat) : ℚ) := by
        have h1 : 1 ≤ n - k := by omega
        positivity
      have hn1 : ((n - (k + 1) : Nat) : ℚ) = ((n - k : Nat) : ℚ) - 1 := by
        have h : (n - (k + 1)) + 1 = n - k := by omega
        have hq : (((n - (k + 1)) + 1 : Nat) : ℚ) = ((n - k : Nat) : ℚ) := by exact_mod_cast h
        push_cast at hq; linarith
      rw [hn1]; field_simp [hnk.ne']

/-- Bad-block predicate on `X : Fin M → Bool` for `Lemma 3.1`. -/
def isBadBlockVec {α : ℚ} {β n : Nat} (X : Fin (st12Steps α β n) → Bool) : Prop :=
  ∃ (j : Fin (st12NumBlocks α β n)), 1 ≤ j.val ∧
    3 * (Finset.univ.filter fun t : Fin (st12BlockSize α β n) =>
      ∃ h : j.val * st12BlockSize α β n + t.val < st12Steps α β n,
        X ⟨j.val * st12BlockSize α β n + t.val, h⟩ = true).card ≤ st12BlockSize α β n

noncomputable instance {α : ℚ} {β n : Nat} (X : Fin (st12Steps α β n) → Bool) :
    Decidable (@isBadBlockVec α β n X) :=
  inferInstanceAs (Decidable (∃ (j : Fin (st12NumBlocks α β n)), 1 ≤ j.val ∧
    3 * (Finset.univ.filter fun t : Fin (st12BlockSize α β n) =>
      ∃ h : j.val * st12BlockSize α β n + t.val < st12Steps α β n,
        X ⟨j.val * st12BlockSize α β n + t.val, h⟩ = true).card ≤ st12BlockSize α β n))

/-- Pure-`Nat` union bound over all `J` Chernoff blocks (`Lemma 3.1` tail count). -/
theorem st12_lemma3_1_nat_tail {α : ℚ} {β n : Nat} (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hβ : 1 ≤ β) (hn : 3 * (β : ℚ) ≤ α * (n : ℚ)) :
    let M := st12Steps α β n
    let B := st12BlockSize α β n
    let J := st12NumBlocks α β n
    (Finset.univ.filter fun X : Fin M → Bool => @isBadBlockVec α β n X).card * 2 ^ (B / 18) ≤
      J * 2 ^ M := by
  classical
  intro M B J
  obtain ⟨hB1, _, _, hBJ, _, _, _, _, _⟩ := st12_block_params_valid hα0 hα4 hβ hn
  let badJ : Fin J → Finset (Fin M → Bool) := fun j =>
    Finset.univ.filter fun X : Fin M → Bool =>
      3 * (Finset.univ.filter fun t : Fin B =>
        ∃ h : j.val * B + t.val < M, X ⟨j.val * B + t.val, h⟩ = true).card ≤ B
  have hsub : (Finset.univ.filter fun X : Fin M → Bool => @isBadBlockVec α β n X) ⊆
      Finset.univ.biUnion badJ := by
    intro X hX; rcases (Finset.mem_filter.mp hX).2 with ⟨j, _, hjbad⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hjbad⟩⟩
  have hcard_j : ∀ j : Fin J, (badJ j).card * 2 ^ (B / 18) ≤ 2 ^ M := by
    intro j
    have hjB_le : (j.val + 1) * B ≤ M := by
      calc (j.val + 1) * B ≤ J * B := Nat.mul_le_mul_right B j.isLt
        _ = B * J := mul_comm J B
        _ ≤ M := hBJ
    let S : Finset (Fin M) := Finset.univ.filter fun i => j.val * B ≤ i.val ∧ i.val < (j.val + 1) * B
    let idxFn : Fin B → Fin M := fun t => ⟨j.val * B + t.val, by nlinarith [t.isLt]⟩
    let split : (Fin M → Bool) ≃ (Fin B → Bool) × ({i : Fin M // i ∉ S} → Bool) :=
      { toFun := fun X => (fun t => X (idxFn t), fun i => X i.val)
        invFun := fun p i =>
          if h : j.val * B ≤ i.val ∧ i.val < (j.val + 1) * B then
            p.1 ⟨i.val - j.val * B, by rw [Nat.add_one_mul] at h; omega⟩
          else p.2 ⟨i, by simp [S, h]⟩
        left_inv := fun X => by
          funext i; by_cases h : j.val * B ≤ i.val ∧ i.val < (j.val + 1) * B
          · simp only [h.1, h.2, and_self, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only [idxFn]; omega
          · simp [h]
        right_inv := fun p => by
          ext t
          · have h : j.val * B ≤ (idxFn t).val ∧ (idxFn t).val < (j.val + 1) * B := by
              dsimp only [idxFn]; constructor <;> nlinarith [t.isLt]
            simp only [h.1, h.2, and_self, ↓reduceDIte]
            exact congrArg p.1 (Fin.ext (by dsimp only [idxFn]; omega))
          · have hnot : ¬ (j.val * B ≤ t.val.val ∧ t.val.val < (j.val + 1) * B) := by
              have ht := t.property; simpa [S] using ht
            simp [hnot] }
    have hS_card : S.card = B := by
      have hbij : (Finset.univ : Finset (Fin B)).card = S.card :=
        Finset.card_bij (fun (t : Fin B) _ => idxFn t)
          (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [idxFn]; constructor <;> nlinarith [t.isLt]⟩)
          (fun t1 _ t2 _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only [idxFn] at hv; omega))
          (fun i hi => by
            have h := (Finset.mem_filter.mp hi).2; rw [Nat.add_one_mul] at h
            exact ⟨⟨i.val - j.val * B, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only [idxFn]; omega)⟩)
      simpa using hbij.symm
    have hcompl_card : Fintype.card {i : Fin M // i ∉ S} = M - B := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card]
    let badB := Finset.univ.filter fun Y : Fin B → Bool => 3 * hammingWeight Y ≤ B
    have hbij_bad : (badJ j).card = badB.card * 2 ^ (M - B) := by
      have h1 : (badJ j).card = (badB ×ˢ (Finset.univ : Finset ({i : Fin M // i ∉ S} → Bool))).card := by
        refine Finset.card_bij (fun X _ => split X) ?_ (fun _ _ _ _ h => split.injective h) ?_
        · intro X hX; refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          have h := (Finset.mem_filter.mp hX).2
          have heq : hammingWeight (split X).1 =
              (Finset.univ.filter fun t : Fin B =>
                ∃ h : j.val * B + t.val < M, X ⟨j.val * B + t.val, h⟩ = true).card := by
            dsimp only [hammingWeight]; congr 1; ext t
            simp [split, idxFn, show j.val * B + t.val < M by nlinarith [t.isLt]]
          rw [heq]; exact h
        · intro p hp; refine ⟨split.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, split.apply_symm_apply p⟩
          have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          have heq : (Finset.univ.filter fun t : Fin B =>
              ∃ h : j.val * B + t.val < M, (split.symm p) ⟨j.val * B + t.val, h⟩ = true).card = hammingWeight p.1 := by
            congr 1; ext t
            have hlt : j.val * B + t.val < M := by nlinarith [t.isLt]
            have hsp : (split.symm p) ⟨j.val * B + t.val, hlt⟩ = p.1 t := by
              have h := congrFun (congrArg Prod.fst (split.apply_symm_apply p)) t
              simpa [split, idxFn] using h
            simp [hlt, hsp]
          rw [heq]; exact hp1
      rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcompl_card]
    rw [hbij_bad]
    have hBM : B ≤ M := by nlinarith [hBJ]
    calc badB.card * 2 ^ (M - B) * 2 ^ (B / 18) = (badB.card * 2 ^ (B / 18)) * 2 ^ (M - B) := by ring
      _ ≤ 2 ^ B * 2 ^ (M - B) := Nat.mul_le_mul_right _ (st12_chernoff_bad_exp_le B)
      _ = 2 ^ M := by rw [← pow_add, Nat.add_sub_of_le hBM]
  calc (Finset.univ.filter fun X : Fin M → Bool => @isBadBlockVec α β n X).card * 2 ^ (B / 18)
      ≤ (Finset.univ.biUnion badJ).card * 2 ^ (B / 18) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ j : Fin J, (badJ j).card) * 2 ^ (B / 18) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ j : Fin J, (badJ j).card * 2 ^ (B / 18) := Finset.sum_mul _ _ _
    _ ≤ ∑ _j : Fin J, 2 ^ M := Finset.sum_le_sum fun j _ => hcard_j j
    _ = J * 2 ^ M := by simp

/-- **Repaired `Lemma 3.1` (`st12_lemma3_1_product_tail`):**
For `δ ∈ (0, 1/2]`, `β ≥ 1`, `K ≥ 1`, set `α := δ ^ (3 * β * K) / 2`. Whenever `3 * β ≤ α * n`,
every good `X : Fin M → Bool` (all but a `≤ J / 2 ^ (B / 18)` fraction) satisfies
`((∏_{i<D} (1 - 1/(n-i))) ^ K) * (∏_{i<M} (1 - 1/(n - β i))^{X_i}) < ((n - D) / n * δ) ^ K`. -/
theorem st12_lemma3_1_product_tail {δ : ℚ} {β K n : Nat} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hβ : 1 ≤ β) (hK : 1 ≤ K)
    (hn : 3 * (β : ℚ) ≤ (δ ^ (3 * β * K) / 2) * (n : ℚ)) :
    let α := δ ^ (3 * β * K) / 2
    let M := st12Steps α β n
    let D := st12Depth α β n
    let B := st12BlockSize α β n
    let J := st12NumBlocks α β n
    (Finset.univ.filter fun X : Fin M → Bool => @isBadBlockVec α β n X).card * 2 ^ (B / 18) ≤ J * 2 ^ M ∧
    ∀ X : Fin M → Bool, ¬ @isBadBlockVec α β n X →
      (∏ i : Fin D, ((1 : ℚ) - 1 / ((n - i.val : Nat) : ℚ))) ^ K *
        (∏ i : Fin M, (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^ (if X i then 1 else 0)) <
        (((n - D : Nat) : ℚ) / (n : ℚ) * δ) ^ K := by
  intro α M D B J
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα4 : α ≤ 1 / 4 := by
    have hpow : δ ^ (3 * β * K) ≤ (1 / 2 : ℚ) ^ 1 :=
      (pow_le_pow_left₀ hδ0.le hδ2 _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
    dsimp only [α]; linarith
  refine ⟨st12_lemma3_1_nat_tail hα0 hα4 hβ hn, fun X hgood => ?_⟩
  obtain ⟨_, _, _, hBJ, hDn, _, _, _, hi2⟩ := st12_block_params_valid hα0 hα4 hβ hn
  have hblocks : ∀ j : Nat, 1 ≤ j → ∀ hj : j < J,
      B ≤ 3 * (Finset.univ.filter fun t : Fin B =>
        X ⟨j * B + t.val, by
          have h1 : (j + 1) * B ≤ B * J := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hj
          nlinarith [t.isLt]⟩ = true).card := by
    intro j hj1 hjJ; by_contra hlt; apply hgood; refine ⟨⟨j, hjJ⟩, hj1, ?_⟩
    have heq : (Finset.univ.filter fun t : Fin B =>
        ∃ h : j * B + t.val < M, X ⟨j * B + t.val, h⟩ = true).card =
        (Finset.univ.filter fun t : Fin B =>
          X ⟨j * B + t.val, by
            have h1 : (j + 1) * B ≤ B * J := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hjJ
            nlinarith [t.isLt]⟩ = true).card := by
      congr 1; ext t; simp [show j * B + t.val < M by
        have h1 : (j + 1) * B ≤ B * J := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hjJ
        nlinarith [t.isLt]]
    rw [heq]; omega
  have h32 := st12_fact3_2_bernoulli_telescope hα0 hα4 hβ hn X hblocks
  have h2α : 2 * α = (δ ^ K) ^ (3 * β) := by dsimp only [α]; rw [← pow_mul, mul_comm K]; ring
  rw [h2α] at h32
  set P := ∏ i : Fin M, (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^ (if X i then 1 else 0)
  have hP_lt : P < δ ^ K := by
    by_contra hge; push Not at hge
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ δ ^ K) hge (3 * β); linarith
  rw [st12_trivial_telescope n D hDn, mul_pow]
  have hnD_pos : (0 : ℚ) < (((n - D : Nat) : ℚ) / (n : ℚ)) ^ K := by
    have h1 : 1 ≤ n - D := by omega
    have h2 : 1 ≤ n := by omega
    positivity
  exact mul_lt_mul_of_pos_left hP_lt hnD_pos

/-! ## Section 2: Extra-Leaf Shrinkage, XOR-Prefix Balance, `CompTree`, & `EvalFormula` -/

/-- Pure-rational `1`-leaf extra shrinkage (`[ST12-E1, E5]`):
if `L₁ ≤ s_triv - 1`, `s_triv ≤ K * (m - 1)`, `2 ≤ m`, and `1 ≤ K`, then
`L₁ ^ K ≤ s_triv ^ K * (1 - 1 / m)`. -/
theorem st12_extra_leaf_shrink_pow {L₁ s_triv : ℚ} {m K : Nat}
    (hL0 : 0 ≤ L₁) (hL_le : L₁ ≤ s_triv - 1) (hs_ub : s_triv ≤ (K : ℚ) * ((m - 1 : Nat) : ℚ))
    (hm : 2 ≤ m) (_hK : 1 ≤ K) :
    L₁ ^ K ≤ s_triv ^ K * (1 - 1 / (m : ℚ)) := by
  have hs_ge1 : 1 ≤ s_triv := by linarith
  have hs_pos : 0 < s_triv := by linarith
  have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
  have hm1_pos : (0 : ℚ) < ((m - 1 : Nat) : ℚ) := by
    have h1 : 1 ≤ m - 1 := by omega
    positivity
  set u : ℚ := 1 / s_triv
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one hs_pos]; exact hs_ge1
  have h1mu : s_triv - 1 = s_triv * (1 - u) := by dsimp only [u]; field_simp [hs_pos.ne']
  have hbern := rat_bernoulli_ge_neg_one (x := u) (by linarith) K
  have hsq : (1 - u) ^ K * (1 + u) ^ K ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h1Ku : (m : ℚ) / ((m - 1 : Nat) : ℚ) ≤ 1 + (K : ℚ) * u := by
    have hm_rw : (m : ℚ) / ((m - 1 : Nat) : ℚ) = 1 + 1 / ((m - 1 : Nat) : ℚ) := by
      have h : (m : ℚ) = ((m - 1 : Nat) : ℚ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ m by omega)).symm
      rw [h]; field_simp [hm1_pos.ne']
    have hdiv_le : 1 / ((m - 1 : Nat) : ℚ) ≤ (K : ℚ) * u := by
      dsimp only [u]; rw [mul_one_div, div_le_div_iff₀ hm1_pos hs_pos]; linarith
    linarith
  have h1m_inv : (1 - 1 / (m : ℚ)) * ((m : ℚ) / ((m - 1 : Nat) : ℚ)) = 1 := by
    have h : (m : ℚ) - 1 = ((m - 1 : Nat) : ℚ) := by
      have hq : (((m - 1) + 1 : Nat) : ℚ) = (m : ℚ) := by exact_mod_cast Nat.sub_add_cancel (show 1 ≤ m by omega)
      push_cast at hq; linarith
    field_simp [hm_pos.ne', hm1_pos.ne']; linarith
  have hkey : (1 - u) ^ K ≤ 1 - 1 / (m : ℚ) := by
    have hprod : (1 - u) ^ K * ((m : ℚ) / ((m - 1 : Nat) : ℚ)) ≤ 1 := by
      calc (1 - u) ^ K * ((m : ℚ) / ((m - 1 : Nat) : ℚ))
          ≤ (1 - u) ^ K * (1 + (K : ℚ) * u) := mul_le_mul_of_nonneg_left h1Ku (pow_nonneg (by linarith) K)
        _ ≤ (1 - u) ^ K * (1 + u) ^ K := mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) K)
        _ ≤ 1 := hsq
    have h1m_nn : 0 ≤ 1 - 1 / (m : ℚ) := by
      have hd : 1 / (m : ℚ) ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast (show 1 ≤ m by omega)
      linarith
    have hle := mul_le_mul_of_nonneg_right hprod h1m_nn
    rw [mul_assoc, mul_comm ((m : ℚ) / ((m - 1 : Nat) : ℚ)), h1m_inv, mul_one, one_mul] at hle
    exact hle
  calc L₁ ^ K ≤ (s_triv - 1) ^ K := pow_le_pow_left₀ hL0 hL_le K
    _ = s_triv ^ K * (1 - u) ^ K := by rw [h1mu, mul_pow]
    _ ≤ s_triv ^ K * (1 - 1 / (m : ℚ)) := mul_le_mul_of_nonneg_left hkey (by positivity)

/-- Build a `(variable, value)` list from a variable list and a Boolean path `Fin vs.length → Bool`. -/
def zipPath {n : Nat} : (vs : List (Fin n)) → (Fin vs.length → Bool) → List (Fin n × Bool)
  | [], _ => []
  | x :: rest, π => (x, π ⟨0, Nat.zero_lt_succ _⟩) :: zipPath rest (fun i => π i.succ)

/-- `zipPath` preserves the variable list. -/
theorem zipPath_map_fst {n : Nat} (vs : List (Fin n)) (π : Fin vs.length → Bool) :
    (zipPath vs π).map Prod.fst = vs := by
  induction vs with | nil => rfl | cons _ _ ih => simp [zipPath, ih]

/-- **XOR-Prefix 50/50 Balance (`st12_xor_prefix_balance`, `[ST12-E5b]`):**
For any irredundant linear formula `v`, any nonempty duplicate-free variable list `vs` with
`∀ i ∈ vs, v.freq i = 1`, any disjoint prefix `α`, and any target Boolean `target`,
EXACTLY `2 ^ (vs.length - 1)` extensions `π : Fin vs.length → Bool` satisfy
`v.eval (updateList (vecZero n) (zipPath vs π ++ α)) = target`. -/
theorem st12_xor_prefix_balance {n : Nat} {v : STForm n} (hlin : v.isLinear = true)
    (vs : List (Fin n)) (hvs_ne : vs ≠ []) (hf1 : ∀ i ∈ vs, v.freq i = 1)
    (α : List (Fin n × Bool)) (target : Bool) :
    (Finset.univ.filter fun π : Fin vs.length → Bool =>
      v.eval (updateList (vecZero n) (zipPath vs π ++ α)) = target).card = 2 ^ (vs.length - 1) := by
  cases vs with
  | nil => exact absurd rfl hvs_ne
  | cons x rest =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hx1 : v.freq x = 1 := hf1 x List.mem_cons_self
      have hlv_x : linVec v x = true := by simp [linVec, hx1]
      let flip0 : (Fin (rest.length + 1) → Bool) → (Fin (rest.length + 1) → Bool) :=
        fun π i => if i.val = 0 then !(π i) else π i
      have hinv : ∀ π, flip0 (flip0 π) = π := fun π => by funext i; dsimp only [flip0]; split <;> simp
      have hflipev : ∀ π : Fin (rest.length + 1) → Bool,
          v.eval (updateList (vecZero n) (zipPath (x :: rest) (flip0 π) ++ α)) =
            !(v.eval (updateList (vecZero n) (zipPath (x :: rest) π ++ α))) := by
        intro π
        have htail : zipPath rest (fun i => flip0 π i.succ) = zipPath rest (fun i => π i.succ) := rfl
        simp only [zipPath, List.cons_append, updateList, htail, eval_of_isLinear hlin]
        have hf0 : flip0 π ⟨0, Nat.zero_lt_succ _⟩ = !(π ⟨0, Nat.zero_lt_succ _⟩) := by simp [flip0]
        rw [hf0, f2Dot_updateAssign_of_true _ hlv_x, f2Dot_updateAssign_of_true _ hlv_x]
        cases linConst v <;> cases π ⟨0, Nat.zero_lt_succ _⟩ <;>
          cases f2Dot (vecXor (linVec v) (vecUnit n x))
            (updateList (vecZero n) (zipPath rest (fun i => π i.succ) ++ α)) <;> rfl
      set S_t := Finset.univ.filter fun π : Fin (rest.length + 1) → Bool =>
        v.eval (updateList (vecZero n) (zipPath (x :: rest) π ++ α)) = target
      set S_f := Finset.univ.filter fun π : Fin (rest.length + 1) → Bool =>
        v.eval (updateList (vecZero n) (zipPath (x :: rest) π ++ α)) = !target
      have hcard_eq : S_t.card = S_f.card := by
        refine Finset.card_bij (fun π _ => flip0 π) ?_
          (fun a _ b _ h => by have hc := congrArg flip0 h; simpa [hinv] using hc) ?_
        · intro π hπ; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hflipev π, (Finset.mem_filter.mp hπ).2]
        · intro π hπ; refine ⟨flip0 π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv π⟩
          rw [hflipev π, (Finset.mem_filter.mp hπ).2, Bool.not_not]
      have hdisjS : Disjoint S_t S_f := Finset.disjoint_left.mpr fun π h1 h2 => by
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2; cases target <;> cases e2
      have hunion : S_t ∪ S_f = Finset.univ := by
        ext π; simp only [S_t, S_f, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases v.eval (updateList (vecZero n) (zipPath (x :: rest) π ++ α)) <;> cases target <;> simp
      have htot : S_t.card + S_f.card = 2 ^ (rest.length + 1) := by
        rw [← Finset.card_union_of_disjoint hdisjS, hunion, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      rw [pow_succ] at htot; omega

/-- Case labels of the Seto–Tamaki computation tree `CompTree n`. -/
inductive STCaseLabel : Type
  | base | case0 | case1 | case2 | case3a | case3a' | case3b | case3b'
  deriving DecidableEq, Repr

/-- Explicit binary computation tree of `EvalFormula` (`[ST12-E5]`). -/
inductive CompTree (n : Nat) : Type
  | leaf (lbl : STCaseLabel) (φ : STForm n) (amort : ℚ) (rem : Finset (Fin n)) : CompTree n
  | branch (lbl : STCaseLabel) (φ : STForm n) (amort : ℚ) (rem : Finset (Fin n))
      (var : Fin n) (left right : CompTree n) : CompTree n

namespace CompTree

/-- Root case label of `t`. -/
def label {n : Nat} : CompTree n → STCaseLabel
  | .leaf l _ _ _ => l | .branch l _ _ _ _ _ _ => l

/-- Root formula of `t`. -/
def form {n : Nat} : CompTree n → STForm n
  | .leaf _ φ _ _ => φ | .branch _ φ _ _ _ _ _ => φ

/-- Root amortized size `L̃(t)`. -/
def amort {n : Nat} : CompTree n → ℚ
  | .leaf _ _ s _ => s | .branch _ _ s _ _ _ _ => s

/-- Remaining unfixed variable set `rem(t)`. -/
def rem {n : Nat} : CompTree n → Finset (Fin n)
  | .leaf _ _ _ A => A | .branch _ _ _ A _ _ _ => A

/-- Follow a single padded step (`false` → left, `true` → right; leaves pad with `0` amortized size). -/
def stepPadded {n : Nat} : CompTree n → Bool → CompTree n
  | .leaf _ _ _ _, _ => .leaf .base (.const false) 0 ∅
  | .branch _ _ _ _ _ l r, b => if b then r else l

/-- Follow a fixed-length Boolean path `π : Fin d → Bool` in the padded tree. -/
def followPadded {n : Nat} : ∀ {d : Nat}, CompTree n → (Fin d → Bool) → CompTree n
  | 0, t, _ => t
  | _ + 1, t, π => followPadded (stepPadded t (π ⟨0, Nat.zero_lt_succ _⟩)) (fun i => π i.succ)

/-- Follow `M` chunks of length `β` in the padded tree. -/
def followChunks {n β : Nat} : ∀ {M : Nat}, CompTree n → (Fin M → Fin β → Bool) → CompTree n
  | 0, t, _ => t
  | _ + 1, t, W => followChunks (followPadded t (W ⟨0, Nat.zero_lt_succ _⟩)) (fun i => W i.succ)

/-- `followPadded` splits across a prefix of length `r` and suffix of length `s`. -/
theorem followPadded_append {n r s : Nat} (t : CompTree n) (π : Fin (r + s) → Bool) :
    followPadded t π =
      followPadded (followPadded t (fun i : Fin r => π ⟨i.val, by omega⟩))
        (fun j : Fin s => π ⟨r + j.val, by omega⟩) := by
  have hcast : ∀ (a b : Nat) (hab : a = b) (u : CompTree n) (f : Fin a → Bool) (g : Fin b → Bool),
      (∀ i : Fin a, f i = g ⟨i.val, hab ▸ i.isLt⟩) → followPadded u f = followPadded u g := by
    intro a b hab; subst hab; intro u f g hfg; congr 1; funext i; exact hfg i
  induction r generalizing t with
  | zero =>
      dsimp only [followPadded]
      exact hcast (0 + s) s (Nat.zero_add s) t π (fun j : Fin s => π ⟨0 + j.val, by omega⟩)
        fun i => by congr 1; exact Fin.ext (by simp)
  | succ r ih =>
      have hrew : followPadded t π =
          followPadded (stepPadded t (π ⟨0, by omega⟩)) (fun i : Fin (r + s) => π ⟨i.val + 1, by omega⟩) := by
        have h1 := hcast (r + 1 + s) ((r + s) + 1) (by omega) t π
          (fun i => π ⟨i.val, by omega⟩) (fun _ => rfl)
        rw [h1]; rfl
      rw [hrew, ih (stepPadded t (π ⟨0, by omega⟩)) (fun i : Fin (r + s) => π ⟨i.val + 1, by omega⟩)]
      dsimp only [followPadded]
      exact congrArg (followPadded _) (funext fun j => congrArg π (Fin.ext (by dsimp only; omega)))

/-- Maximum leaf depth in `t`. -/
def height {n : Nat} : CompTree n → Nat
  | .leaf _ _ _ _ => 0
  | .branch _ _ _ _ _ l r => 1 + max l.height r.height

/-- Exact list of unpadded leaves `(path_assignments, label, formula, rem)` in `t`. -/
def leavesAux {n : Nat} (pref : List (Fin n × Bool)) :
    CompTree n → List (List (Fin n × Bool) × STCaseLabel × STForm n × Finset (Fin n))
  | .leaf lbl φ _ A => [(pref, lbl, φ, A)]
  | .branch _ _ _ _ v l r => leavesAux ((v, false) :: pref) l ++ leavesAux ((v, true) :: pref) r

/-- Unpadded leaf list of `t`. -/
def leaves {n : Nat} (t : CompTree n) :
    List (List (Fin n × Bool) × STCaseLabel × STForm n × Finset (Fin n)) := leavesAux [] t

/-- Exhaustive brute-force SAT over a finite variable list `vs`. -/
def bruteForceVars {n : Nat} (φ : STForm n) : List (Fin n) → Assignment n → Option (Assignment n)
  | [], x => if φ.eval x then some x else none
  | i :: rest, x =>
      match bruteForceVars φ rest (updateAssign x i false) with
      | some sol => some sol | none => bruteForceVars φ rest (updateAssign x i true)

/-- Exact step count of `bruteForceVars`. -/
def bruteForceSteps {n : Nat} (φ : STForm n) : List (Fin n) → Nat
  | [] => φ.nodeCount
  | _ :: rest => 1 + 2 * bruteForceSteps φ rest

/-- `bruteForceSteps` is bounded by `2 ^ vs.length * (φ.nodeCount + 1)`. -/
theorem bruteForceSteps_le {n : Nat} (φ : STForm n) (vs : List (Fin n)) :
    bruteForceSteps φ vs ≤ 2 ^ vs.length * (φ.nodeCount + 1) := by
  have haux : bruteForceSteps φ vs + 1 ≤ 2 ^ vs.length * (φ.nodeCount + 1) := by
    induction vs with
    | nil => simp [bruteForceSteps]
    | cons _ rest ih =>
        simp only [bruteForceSteps, List.length_cons, pow_succ]
        have hmul : 2 ^ rest.length * 2 * (φ.nodeCount + 1) =
            2 * (2 ^ rest.length * (φ.nodeCount + 1)) := by ring
        rw [hmul]; omega
  omega

/-- Soundness and completeness of `bruteForceVars`. -/
theorem bruteForceVars_spec {n : Nat} (φ : STForm n) (vs : List (Fin n)) (x0 : Assignment n) :
    (∀ x, bruteForceVars φ vs x0 = some x → φ.eval x = true) ∧
    ((∃ x, (∀ j ∉ vs, x j = x0 j) ∧ φ.eval x = true) → (bruteForceVars φ vs x0).isSome = true) := by
  induction vs generalizing x0 with
  | nil =>
      refine ⟨fun x hx => ?_, fun ⟨x, hagree, hev⟩ => ?_⟩
      · unfold bruteForceVars at hx; split at hx
        · rename_i h; injection hx with hxe; subst hxe; exact h
        · cases hx
      · have heq : x = x0 := funext fun j => hagree j (by simp)
        subst heq; unfold bruteForceVars; simp [hev]
  | cons i rest ih =>
      obtain ⟨hsF, hcF⟩ := ih (updateAssign x0 i false); obtain ⟨hsT, hcT⟩ := ih (updateAssign x0 i true)
      refine ⟨fun x hx => ?_, fun ⟨x, hagree, hev⟩ => ?_⟩
      · unfold bruteForceVars at hx
        cases hF : bruteForceVars φ rest (updateAssign x0 i false) with
        | some s => rw [hF] at hx; injection hx with hse; subst hse; exact hsF s hF
        | none => rw [hF] at hx; exact hsT x hx
      · unfold bruteForceVars
        cases hF : bruteForceVars φ rest (updateAssign x0 i false) with
        | some _ => rfl
        | none =>
            have hmem : ∀ b : Bool, x i = b → ∀ j ∉ rest, x j = updateAssign x0 i b j := fun b hxb j hj => by
              dsimp only [updateAssign]; by_cases hji : j = i
              · subst hji; simp [hxb]
              · simp [hji, hagree j (by simp [hji, hj])]
            cases hxi : x i
            · have hs := hcF ⟨x, hmem false hxi, hev⟩; rw [hF] at hs; cases hs
            · exact hcT ⟨x, hmem true hxi, hev⟩

/-- Executable SAT solver walking `CompTree n`: Case 0 uses `bruteForceVars`, Case 1 uses `solveByMlin`. -/
def evalTree {n : Nat} : CompTree n → Option (Assignment n)
  | .leaf .case1 φ _ _ => solveByMlin φ
  | .leaf _ φ _ _ => bruteForceVars φ ((List.finRange n).filter fun i => 0 < φ.freq i) (vecZero n)
  | .branch _ _ _ _ v l r =>
      match evalTree l with
      | some x => some (updateAssign x v false)
      | none => (evalTree r).map fun x => updateAssign x v true

/-- Exact operation count of `evalTree`. -/
def evalTreeSteps {n : Nat} : CompTree n → Nat
  | .leaf .case1 φ _ _ => searchMlinSteps φ [] φ.mlinCount
  | .leaf _ φ _ _ => bruteForceSteps φ ((List.finRange n).filter fun i => 0 < φ.freq i)
  | .branch _ _ _ _ _ l r => 1 + evalTreeSteps l + evalTreeSteps r

end CompTree

/-- Pick the first high-frequency Case 2 variable in `rem`. -/
def findCase2Var {n : Nat} (φ : STForm n) (rem : Finset (Fin n)) (c : ℚ) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (i ∈ rem ∧ c + 1 / (8 * c) ≤ (φ.freq i : ℚ))

/-- Pick the first variable in `u.vars \ v.vars` for Case 3a. -/
def findCase3aVar {n : Nat} (v u : STForm n) : Option (Fin n) :=
  (List.finRange n).find? fun y => decide (0 < u.freq y ∧ v.freq y = 0)

/-- Pick the first shared variable in `v.vars ∩ u.vars` for Case 3b. -/
def findCase3bVar {n : Nat} (v u : STForm n) : Option (Fin n) :=
  (List.finRange n).find? fun x => decide (0 < v.freq x ∧ 0 < u.freq x)

/-- Build a height-`vs.length` Case 3a / 3b branching block (`[ST12-E5]` exact indexing, threading `φ_cur`). -/
def buildCase3Block {n : Nat} (lblStart lblMid : STCaseLabel) (L0 m0 : Nat)
    (cont : List (Fin n × Bool) → Finset (Fin n) → CompTree n) :
    (vs : List (Fin n)) → Nat → STForm n → List (Fin n × Bool) → Finset (Fin n) → CompTree n
  | [], _, _, α, rem => cont α rem
  | x :: rest, d', φ_cur, α, rem =>
      let lbl := if d' = 0 then lblStart else lblMid
      let s : ℚ := (L0 : ℚ) * ((m0 - d' : Nat) : ℚ) / (m0 : ℚ)
      .branch lbl φ_cur s rem x
        (buildCase3Block lblStart lblMid L0 m0 cont rest (d' + 1) (substVar φ_cur x false) ((x,
          false) :: α) (rem.erase x))
        (buildCase3Block lblStart lblMid L0 m0 cont rest (d' + 1) (substVar φ_cur x true) ((x,
          true) :: α) (rem.erase x))

/-- Fuel-bounded construction of the exact Seto–Tamaki computation tree `CompTree n` (`EvalFormula`). -/
def buildCompTreeFuel {n : Nat} : Nat → STForm n → Finset (Fin n) → CompTree n
  | 0, φ, rem => .leaf .base φ 0 rem
  | fuel + 1, φ, rem =>
      let m := rem.card
      if m ≤ 1 then .leaf .base φ 0 rem
      else if 4 * φ.leafSize < 3 * m then .leaf .case0 φ 0 rem
      else if 4 * φ.mlinCount < 3 * m then .leaf .case1 φ 0 rem
      else
        let c : ℚ := (φ.leafSize : ℚ) / (m : ℚ)
        match findCase2Var φ rem c with
        | some x =>
            .branch .case2 φ (φ.leafSize : ℚ) rem x
              (buildCompTreeFuel fuel (restrictVar φ x false) (rem.erase x))
              (buildCompTreeFuel fuel (restrictVar φ x true) (rem.erase x))
        | none =>
            match findCase3Witness φ c with
            | none => .leaf .base φ 0 rem
            | some w =>
                let vs := (List.finRange n).filter fun i => 0 < w.linNode.freq i
                match findCase3aVar w.linNode w.sibling with
                | some _ =>
                    match vs with
                    | [] => .leaf .base φ 0 rem
                    | x0 :: rest0 =>
                        buildCase3Block .case3a .case3a' φ.leafSize m
                          (fun α rem' => buildCompTreeFuel (fuel - rest0.length) (restrictList φ α) rem')
                          (x0 :: rest0) 0 φ [] rem
                | none =>
                    match findCase3bVar w.linNode w.sibling with
                    | none => .leaf .base φ 0 rem
                    | some xsh =>
                        let vs' := vs.erase xsh
                        match vs' with
                        | [] => .leaf .base φ 0 rem
                        | x0 :: rest0 =>
                            buildCase3Block .case3b .case3b' φ.leafSize m
                              (fun α rem' => buildCompTreeFuel (fuel - rest0.length) (restrictList φ α) rem')
                              (x0 :: rest0) 0 φ [] rem
termination_by fuel => fuel
decreasing_by
  all_goals simp_wf

private theorem buildCompTreeFuel_root {n : Nat} (fuel : Nat) (ψ : STForm n) (A : Finset (Fin n)) :
    (buildCompTreeFuel fuel ψ A).rem = A ∧ (buildCompTreeFuel fuel ψ A).form = ψ ∧
    (buildCompTreeFuel fuel ψ A).amort ≤ (ψ.leafSize : ℚ) := by
  cases fuel with
  | zero => rw [buildCompTreeFuel]; exact ⟨rfl, rfl, Nat.cast_nonneg _⟩
  | succ f' =>
      rw [buildCompTreeFuel]
      dsimp only
      split_ifs with h1 h2 h3
      · exact ⟨rfl, rfl, Nat.cast_nonneg _⟩
      · exact ⟨rfl, rfl, Nat.cast_nonneg _⟩
      · exact ⟨rfl, rfl, Nat.cast_nonneg _⟩
      · have hA0 : (A.card : ℚ) ≠ 0 := by exact_mod_cast (show A.card ≠ 0 by omega)
        cases findCase2Var ψ A ((ψ.leafSize : ℚ) / (A.card : ℚ)) with
        | some _ =>
            dsimp only [CompTree.rem, CompTree.form, CompTree.amort]
            exact ⟨rfl, rfl, le_rfl⟩
        | none =>
            dsimp only
            cases findCase3Witness ψ ((ψ.leafSize : ℚ) / (A.card : ℚ)) with
            | none =>
                dsimp only [CompTree.rem, CompTree.form, CompTree.amort]
                exact ⟨rfl, rfl, Nat.cast_nonneg _⟩
            | some w' =>
                dsimp only
                cases findCase3aVar w'.linNode w'.sibling with
                | some _ =>
                    dsimp only
                    cases (List.finRange n).filter (fun i => 0 < w'.linNode.freq i) with
                    | nil =>
                        dsimp only [CompTree.rem, CompTree.form, CompTree.amort]
                        exact ⟨rfl, rfl, Nat.cast_nonneg _⟩
                    | cons _ _ =>
                        dsimp only [buildCase3Block, CompTree.rem, CompTree.form, CompTree.amort]
                        rw [Nat.sub_zero, mul_div_cancel_right₀ _ hA0]
                        exact ⟨rfl, rfl, le_rfl⟩
                | none =>
                    dsimp only
                    cases findCase3bVar w'.linNode w'.sibling with
                    | none =>
                        dsimp only [CompTree.rem, CompTree.form, CompTree.amort]
                        exact ⟨rfl, rfl, Nat.cast_nonneg _⟩
                    | some xsh' =>
                        dsimp only
                        cases ((List.finRange n).filter (fun i => 0 < w'.linNode.freq i)).erase xsh' with
                        | nil =>
                            dsimp only [CompTree.rem, CompTree.form, CompTree.amort]
                            exact ⟨rfl, rfl, Nat.cast_nonneg _⟩
                        | cons _ _ =>
                            dsimp only [buildCase3Block, CompTree.rem, CompTree.form, CompTree.amort]
                            rw [Nat.sub_zero, mul_div_cancel_right₀ _ hA0]
                            exact ⟨rfl, rfl, le_rfl⟩

/-- Top-level Seto–Tamaki computation tree `T_φ` on `simplify φ`. -/
def buildCompTree {n : Nat} (φ : STForm n) : CompTree n :=
  buildCompTreeFuel n (simplify φ) Finset.univ

/-- Top-level executable `EvalFormula` SAT solver (`Theorem 1.1`). -/
def evalFormula {n : Nat} (φ : STForm n) : Option (Assignment n) :=
  (buildCompTree φ).evalTree

/-- Step count of `evalFormula`. -/
def evalFormulaSteps {n : Nat} (φ : STForm n) : Nat :=
  (buildCompTree φ).evalTreeSteps

/-! ### Structural Invariants `(S), (E), (I1)–(I4)` & Proof of `ValidCompTree` -/

/-- Full inductive validity invariant on `CompTree n`: leaf semantics `(S)`, SAT soundness &
completeness `(E)`, density cap `(I1)`, single-edge shrinkage `(I2)`, bounded-horizon `50/50`
non-trivial shrinkage `(I3)`, and good-node immediate termination `(I4)`. -/
def ValidCompTree {n : Nat} (c0 : Nat) (t : CompTree n) : Prop :=
  (∀ (pref : List (Fin n × Bool)) (lbl : STCaseLabel) (ψ : STForm n) (A : Finset (Fin n)),
    (pref, lbl, ψ, A) ∈ t.leaves →
      (pref.map Prod.fst).Nodup ∧ (∀ i ∈ pref.map Prod.fst, i ∈ t.rem) ∧
      A = t.rem \ (pref.map Prod.fst).toFinset ∧
      ψ.vars ⊆ A ∧ ψ.nodeCount ≤ t.form.nodeCount ∧
      (∀ x : Assignment n, ψ.eval x = t.form.eval (updateList x pref)) ∧
      ((lbl = .base ∧ A.card ≤ 1) ∨ (lbl = .case0 ∧ 4 * ψ.leafSize < 3 * A.card) ∨
        (lbl = .case1 ∧ 4 * ψ.mlinCount < 3 * A.card))) ∧
  (∀ x, t.evalTree = some x → t.form.eval x = true) ∧
  ((∃ x, t.form.eval x = true) → t.evalTree.isSome = true) ∧
  0 ≤ t.amort ∧ t.amort ≤ (c0 : ℚ) * (t.rem.card : ℚ) ∧
  (match t with
   | .leaf _ _ s _ => s = 0
   | .branch _ _ s A v l r =>
       v ∈ A ∧ l.rem = A.erase v ∧ r.rem = A.erase v ∧ 2 ≤ A.card ∧
       l.amort ≤ s * ((A.card - 1 : Nat) : ℚ) / (A.card : ℚ) ∧
       r.amort ≤ s * ((A.card - 1 : Nat) : ℚ) / (A.card : ℚ) ∧
       ValidCompTree c0 l ∧ ValidCompTree c0 r) ∧
  (t.amort = 0 ∨
    ∃ (r : Nat) (H : Finset (Fin r → Bool)),
      1 ≤ r ∧ r ≤ 8 * c0 ∧ r < t.rem.card ∧ H.card = 2 ^ (r - 1) ∧
      (∀ π : Fin r → Bool,
        (t.followPadded π).amort ^ (8 * c0 ^ 2) ≤
          (t.amort * ((t.rem.card - r : Nat) : ℚ) / (t.rem.card : ℚ)) ^ (8 * c0 ^ 2)) ∧
      (∀ π ∈ H,
        (t.followPadded π).amort ^ (8 * c0 ^ 2) ≤
          (t.amort * ((t.rem.card - r : Nat) : ℚ) / (t.rem.card : ℚ)) ^ (8 * c0 ^ 2) *
            (1 - 1 / (t.rem.card : ℚ)))) ∧
  (4 * t.amort < 3 * (t.rem.card : ℚ) → t.height = 0)

/-- Leaf-semantics projection of `ValidCompTree`. -/
theorem ValidCompTree.leavesSpec {n c0 : Nat} {t : CompTree n} (hv : ValidCompTree c0 t) :
    ∀ (pref : List (Fin n × Bool)) (lbl : STCaseLabel) (ψ : STForm n) (A : Finset (Fin n)),
      (pref, lbl, ψ, A) ∈ t.leaves →
        (pref.map Prod.fst).Nodup ∧ (∀ i ∈ pref.map Prod.fst, i ∈ t.rem) ∧
        A = t.rem \ (pref.map Prod.fst).toFinset ∧
        ψ.vars ⊆ A ∧ ψ.nodeCount ≤ t.form.nodeCount ∧
        (∀ x : Assignment n, ψ.eval x = t.form.eval (updateList x pref)) ∧
        ((lbl = .base ∧ A.card ≤ 1) ∨ (lbl = .case0 ∧ 4 * ψ.leafSize < 3 * A.card) ∨
          (lbl = .case1 ∧ 4 * ψ.mlinCount < 3 * A.card)) := by
  unfold ValidCompTree at hv; exact hv.1

/-- SAT soundness projection of `ValidCompTree`. -/
theorem ValidCompTree.evalSound {n c0 : Nat} {t : CompTree n} (hv : ValidCompTree c0 t) :
    ∀ x, t.evalTree = some x → t.form.eval x = true := by
  unfold ValidCompTree at hv; exact hv.2.1

/-- SAT completeness projection of `ValidCompTree`. -/
theorem ValidCompTree.evalComplete {n c0 : Nat} {t : CompTree n} (hv : ValidCompTree c0 t) :
    (∃ x, t.form.eval x = true) → t.evalTree.isSome = true := by
  unfold ValidCompTree at hv; exact hv.2.2.1

/-- Non-negativity of amortized size in `ValidCompTree`. -/
theorem ValidCompTree.amortNonneg {n c0 : Nat} {t : CompTree n} (hv : ValidCompTree c0 t) :
    0 ≤ t.amort := by
  unfold ValidCompTree at hv; exact hv.2.2.2.1

/-- Density cap `t.amort ≤ c0 * t.rem.card` in `ValidCompTree`. -/
theorem ValidCompTree.amortLeCap {n c0 : Nat} {t : CompTree n} (hv : ValidCompTree c0 t) :
    t.amort ≤ (c0 : ℚ) * (t.rem.card : ℚ) := by
  unfold ValidCompTree at hv; exact hv.2.2.2.2.1

/-- Local leaf/branch structural projection of `ValidCompTree`. -/
theorem ValidCompTree.nodeSpec {n c0 : Nat} {t : CompTree n} (hv : ValidCompTree c0 t) :
    match t with
    | .leaf _ _ s _ => s = 0
    | .branch _ _ s A v l r =>
        v ∈ A ∧ l.rem = A.erase v ∧ r.rem = A.erase v ∧ 2 ≤ A.card ∧
        l.amort ≤ s * ((A.card - 1 : Nat) : ℚ) / (A.card : ℚ) ∧
        r.amort ≤ s * ((A.card - 1 : Nat) : ℚ) / (A.card : ℚ) ∧
        ValidCompTree c0 l ∧ ValidCompTree c0 r := by
  unfold ValidCompTree at hv
  cases t <;> exact hv.2.2.2.2.2.1

/-- Bounded-horizon `50/50` shrinkage projection `(I3)` of `ValidCompTree`. -/
theorem ValidCompTree.shrinkStep {n c0 : Nat} {t : CompTree n} (hv : ValidCompTree c0 t) :
    t.amort = 0 ∨
      ∃ (r : Nat) (H : Finset (Fin r → Bool)),
        1 ≤ r ∧ r ≤ 8 * c0 ∧ r < t.rem.card ∧ H.card = 2 ^ (r - 1) ∧
        (∀ π : Fin r → Bool,
          (t.followPadded π).amort ^ (8 * c0 ^ 2) ≤
            (t.amort * ((t.rem.card - r : Nat) : ℚ) / (t.rem.card : ℚ)) ^ (8 * c0 ^ 2)) ∧
        (∀ π ∈ H,
          (t.followPadded π).amort ^ (8 * c0 ^ 2) ≤
            (t.amort * ((t.rem.card - r : Nat) : ℚ) / (t.rem.card : ℚ)) ^ (8 * c0 ^ 2) *
              (1 - 1 / (t.rem.card : ℚ))) := by
  unfold ValidCompTree at hv; exact hv.2.2.2.2.2.2.1

/-- Good-node immediate termination projection `(I4)` of `ValidCompTree`. -/
theorem ValidCompTree.goodHeightZero {n c0 : Nat} {t : CompTree n} (hv : ValidCompTree c0 t) :
    4 * t.amort < 3 * (t.rem.card : ℚ) → t.height = 0 := by
  unfold ValidCompTree at hv; exact hv.2.2.2.2.2.2.2

private theorem updateList_append {n : Nat} (x : Assignment n) (α₁ α₂ : List (Fin n × Bool)) :
    updateList x (α₁ ++ α₂) = updateList (updateList x α₂) α₁ := by
  induction α₁ with | nil => rfl | cons hd _ ih => rcases hd with ⟨_, _⟩; simp [updateList, ih]

private theorem updateList_cons_comm {n : Nat} (x : Assignment n) (i : Fin n) (a : Bool)
    (α : List (Fin n × Bool)) (hnot : i ∉ α.map Prod.fst) :
    updateList (updateAssign x i a) α = updateAssign (updateList x α) i a := by
  induction α with
  | nil => rfl
  | cons hd _ ih =>
      rcases hd with ⟨j, b⟩; simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [updateList, ih hnot.2]; funext k; dsimp only [updateAssign]
      by_cases hkj : k = j <;> by_cases hki : k = i <;> simp_all

private theorem updateList_reverse_eq {n : Nat} (x : Assignment n) (α : List (Fin n × Bool))
    (hnd : (α.map Prod.fst).Nodup) : updateList x α.reverse = updateList x α := by
  induction α generalizing x with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨i, a⟩; simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.reverse_cons, updateList_append, ih (updateList x [(i, a)]) hnd.2]
      dsimp only [updateList]
      exact updateList_cons_comm x i a tl hnd.1

private theorem leavesAux_eq_map {n : Nat} (t : CompTree n) (pref : List (Fin n × Bool)) :
    t.leavesAux pref = t.leaves.map fun e => (e.1 ++ pref, e.2) := by
  induction t generalizing pref with
  | leaf _ _ _ _ => simp [CompTree.leaves, CompTree.leavesAux]
  | branch _ _ _ _ v l r ihl ihr =>
      dsimp only [CompTree.leaves, CompTree.leavesAux]
      rw [ihl ((v, false) :: pref), ihr ((v, true) :: pref), ihl [(v, false)], ihr [(v, true)]]
      simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]

private theorem valid_leaf {n c0 : Nat} (lbl : STCaseLabel) (φ : STForm n) (rem : Finset (Fin n))
    (hvars : φ.vars ⊆ rem)
    (hcase : (lbl = .base ∧ rem.card ≤ 1) ∨ (lbl = .case0 ∧ 4 * φ.leafSize < 3 * rem.card) ∨
      (lbl = .case1 ∧ 4 * φ.mlinCount < 3 * rem.card)) :
    ValidCompTree c0 (.leaf lbl φ 0 rem) := by
  have hbf_spec : (∀ x,
    CompTree.bruteForceVars φ ((List.finRange n).filter fun i => 0 < φ.freq i) (vecZero n) = some x →
      φ.eval x = true) ∧
      ((∃ x, φ.eval x = true) →
        (CompTree.bruteForceVars φ ((List.finRange n).filter fun i => 0 < φ.freq i) (vecZero n)).isSome = true) := by
    obtain ⟨hs, hc⟩ := CompTree.bruteForceVars_spec φ ((List.finRange n).filter fun i => 0 < φ.freq i) (vecZero n)
    refine ⟨hs, fun ⟨x, hx⟩ => hc ⟨fun j => if 0 < φ.freq j then x j else false, ?_, ?_⟩⟩
    · intro j hj; simp only [List.mem_filter, List.mem_finRange, true_and] at hj
      simp [hj, vecZero]
    · rw [← hx]; exact eval_eq_of_eq_on_vars φ fun i hi => by simp [mem_vars.mp hi]
  refine ⟨fun pref l ψ A hmem => ?_, ?_, ?_, le_rfl, by positivity, rfl, Or.inl rfl, fun _ => rfl⟩
  · simp only [CompTree.leaves, CompTree.leavesAux, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨List.nodup_nil, fun _ h => (by cases h),
      by dsimp only [CompTree.rem]; simp only [List.map_nil, List.toFinset_nil, Finset.sdiff_empty],
      hvars, le_rfl, fun _ => rfl, hcase⟩
  · intro x hx; cases lbl <;> dsimp only [CompTree.evalTree] at hx
    all_goals first | exact (st12_lemma2_3_mlin_sat φ).1 x hx | exact hbf_spec.1 x hx
  · intro hex; cases lbl <;> dsimp only [CompTree.evalTree]
    all_goals first | exact (st12_lemma2_3_mlin_sat φ).2.1 hex | exact hbf_spec.2 hex

private theorem valid_branch_comb {n c0 : Nat} (lbl : STCaseLabel) (φ : STForm n) (s : ℚ)
    (A : Finset (Fin n)) (v : Fin n) (l r : CompTree n)
    (hvA : v ∈ A) (hA2 : 2 ≤ A.card) (hl_rem : l.rem = A.erase v) (hr_rem : r.rem = A.erase v)
    (hl_nc : l.form.nodeCount ≤ φ.nodeCount) (hr_nc : r.form.nodeCount ≤ φ.nodeCount)
    (hl_ev : ∀ x, l.form.eval x = φ.eval (updateAssign x v false))
    (hr_ev : ∀ x, r.form.eval x = φ.eval (updateAssign x v true))
    (hs0 : 0 ≤ s) (hs_cap : s ≤ (c0 : ℚ) * (A.card : ℚ))
    (hl_am : l.amort ≤ s * ((A.card - 1 : Nat) : ℚ) / (A.card : ℚ))
    (hr_am : r.amort ≤ s * ((A.card - 1 : Nat) : ℚ) / (A.card : ℚ))
    (hvl : ValidCompTree c0 l) (hvr : ValidCompTree c0 r)
    (hI3 : s = 0 ∨
      ∃ (d : Nat) (H : Finset (Fin d → Bool)),
        1 ≤ d ∧ d ≤ 8 * c0 ∧ d < A.card ∧ H.card = 2 ^ (d - 1) ∧
        (∀ π : Fin d → Bool,
          ((CompTree.branch lbl φ s A v l r).followPadded π).amort ^ (8 * c0 ^ 2) ≤
            (s * ((A.card - d : Nat) : ℚ) / (A.card : ℚ)) ^ (8 * c0 ^ 2)) ∧
        (∀ π ∈ H,
          ((CompTree.branch lbl φ s A v l r).followPadded π).amort ^ (8 * c0 ^ 2) ≤
            (s * ((A.card - d : Nat) : ℚ) / (A.card : ℚ)) ^ (8 * c0 ^ 2) * (1 - 1 / (A.card : ℚ))))
    (hI4 : 3 * (A.card : ℚ) ≤ 4 * s) :
    ValidCompTree c0 (.branch lbl φ s A v l r) := by
  have hl_S := hvl.leavesSpec; have hl_Es := hvl.evalSound; have hl_Ec := hvl.evalComplete
  have hr_S := hvr.leavesSpec; have hr_Es := hvr.evalSound; have hr_Ec := hvr.evalComplete
  refine ⟨fun pref lb ψ B hmem => ?_, fun x hx => ?_, fun ⟨x, hx⟩ => ?_, hs0, hs_cap,
    ⟨hvA, hl_rem, hr_rem, hA2, hl_am, hr_am, hvl, hvr⟩, hI3,
    fun hlt => by dsimp only [CompTree.amort, CompTree.rem] at hlt; linarith⟩
  · dsimp only [CompTree.leaves, CompTree.leavesAux] at hmem
    rw [leavesAux_eq_map, leavesAux_eq_map] at hmem
    simp only [List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨⟨p', lb', ψ', B'⟩, hm, hEq⟩ | ⟨⟨p', lb', ψ', B'⟩, hm, hEq⟩
    · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨hnd, hsub, hB, hvs, hnc, hev, hcs⟩ := hl_S p' lb' ψ' B' hm
      have hv_not : v ∉ p'.map Prod.fst := fun hv' => (Finset.mem_erase.mp (hl_rem ▸ hsub v hv')).1 rfl
      refine ⟨by
          simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, hnd,
            List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
            true_and, List.mem_singleton]
          intro a ha b hb; subst hb; exact fun hEq => hv_not (hEq ▸ ha),
        fun i hi => by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hi
          rcases hi with h1 | rfl
          · exact Finset.mem_of_mem_erase (hl_rem ▸ hsub i h1)
          · exact hvA,
        by rw [hB, hl_rem]; ext i; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto,
        hvs, hnc.trans hl_nc,
        fun x => by
          dsimp only [CompTree.form]
          rw [hev x, hl_ev, updateList_append]
          exact congrArg φ.eval (updateList_cons_comm x v false p' hv_not).symm, hcs⟩
    · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨hnd, hsub, hB, hvs, hnc, hev, hcs⟩ := hr_S p' lb' ψ' B' hm
      have hv_not : v ∉ p'.map Prod.fst := fun hv' => (Finset.mem_erase.mp (hr_rem ▸ hsub v hv')).1 rfl
      refine ⟨by
          simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, hnd,
            List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
            true_and, List.mem_singleton]
          intro a ha b hb; subst hb; exact fun hEq => hv_not (hEq ▸ ha),
        fun i hi => by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hi
          rcases hi with h1 | rfl
          · exact Finset.mem_of_mem_erase (hr_rem ▸ hsub i h1)
          · exact hvA,
        by rw [hB, hr_rem]; ext i; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto,
        hvs, hnc.trans hr_nc,
        fun x => by
          dsimp only [CompTree.form]
          rw [hev x, hr_ev, updateList_append]
          exact congrArg φ.eval (updateList_cons_comm x v true p' hv_not).symm, hcs⟩
  · dsimp only [CompTree.evalTree, CompTree.form] at hx ⊢
    cases hL : l.evalTree with
    | some x0 =>
        rw [hL] at hx; injection hx with hx'; subst hx'; rw [← hl_ev]; exact hl_Es x0 hL
    | none =>
        rw [hL] at hx; cases hR : r.evalTree with
        | none => rw [hR] at hx; cases hx
        | some x0 => rw [hR] at hx; injection hx with hx'; subst hx'; dsimp only; rw [← hr_ev]; exact hr_Es x0 hR
  · dsimp only [CompTree.evalTree, CompTree.form] at hx ⊢
    cases hL : l.evalTree with
    | some _ => rfl
    | none =>
        have hupd : ∀ b, x v = b → updateAssign x v b = x := fun b hxb => by
          funext j; dsimp only [updateAssign]; split_ifs with hji
          · subst hji; exact hxb.symm
          · rfl
        cases hxv : x v
        · have hs := hl_Ec ⟨x, by rw [hl_ev, hupd false hxv]; exact hx⟩; rw [hL] at hs; cases hs
        · have hs := hr_Ec ⟨x, by rw [hr_ev, hupd true hxv]; exact hx⟩
          cases hR : r.evalTree with | none => rw [hR] at hs; cases hs | some _ => rfl

private theorem followPadded_buildCase3Block {n : Nat} (lblStart lblMid : STCaseLabel) (L0 m0 : Nat)
    (cont : List (Fin n × Bool) → Finset (Fin n) → CompTree n)
    (vs : List (Fin n)) (d' : Nat) (φ_cur : STForm n) (α : List (Fin n × Bool))
    (rem : Finset (Fin n)) (π : Fin vs.length → Bool) :
    (buildCase3Block lblStart lblMid L0 m0 cont vs d' φ_cur α rem).followPadded π =
      cont ((zipPath vs π).reverse ++ α) (rem \ vs.toFinset) := by
  induction vs generalizing d' φ_cur α rem with
  | nil => simp [buildCase3Block, CompTree.followPadded, zipPath]
  | cons x rest ih =>
      dsimp only [List.length_cons, buildCase3Block, CompTree.followPadded, CompTree.stepPadded, zipPath]
      have hrm : (rem.erase x) \ rest.toFinset = rem \ (x :: rest).toFinset := by
        ext i; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      cases hb : π ⟨0, Nat.zero_lt_succ _⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ih, hrm, List.reverse_cons, List.append_assoc,
          List.singleton_append]

private theorem valid_buildCase3Block {n c0 : Nat} (_hc0 : 1 ≤ c0)
    (lblStart lblMid : STCaseLabel) (φ0 : STForm n) (m0 : Nat)
    (cont : List (Fin n × Bool) → Finset (Fin n) → CompTree n)
    (vs : List (Fin n)) (d' : Nat) (φ_cur : STForm n) (α : List (Fin n × Bool)) (rem : Finset (Fin n))
    (hvs_ne : vs ≠ []) (hnd_vs : vs.Nodup) (hsub_vs : ∀ i ∈ vs, i ∈ rem)
    (hdisj_α : ∀ i ∈ vs, i ∉ α.map Prod.fst) (hnd_α : (α.map Prod.fst).Nodup)
    (hrem_card : rem.card + d' = m0) (hvs_lt : vs.length < rem.card) (hvs_β : vs.length ≤ 8 * c0)
    (hL_cap : (φ0.leafSize : ℚ) ≤ (c0 : ℚ) * (m0 : ℚ))
    (hL_lo : 3 * (m0 : ℚ) ≤ 4 * (φ0.leafSize : ℚ))
    (hcur_nc : φ_cur.nodeCount = φ0.nodeCount)
    (hcur_ev : ∀ x, φ_cur.eval x = φ0.eval (updateList x α))
    (hcont : ∀ (vs' : List (Fin n)) (α' : List (Fin n × Bool)) (rem' : Finset (Fin n)),
      vs' ≠ [] → vs'.Nodup → (∀ i ∈ vs', i ∈ rem') → (∀ i ∈ vs', i ∉ α'.map Prod.fst) →
      (α'.map Prod.fst).Nodup → vs'.length + α'.length = vs.length + α.length →
      (∀ i, i ∈ vs' ∨ i ∈ α'.map Prod.fst ↔ i ∈ vs ∨ i ∈ α.map Prod.fst) →
      rem' \ vs'.toFinset = rem \ vs.toFinset →
      ∃ H : Finset (Fin vs'.length → Bool), H.card = 2 ^ (vs'.length - 1) ∧
        (∀ π : Fin vs'.length → Bool,
          let αf := (zipPath vs' π).reverse ++ α'
          let remf := rem' \ vs'.toFinset
          let c := cont αf remf
          ValidCompTree c0 c ∧ c.rem = remf ∧ c.form.nodeCount ≤ φ0.nodeCount ∧
          (∀ x, c.form.eval x = φ0.eval (updateList x αf)) ∧
          c.amort ≤ (φ0.leafSize : ℚ) * ((m0 - (d' + vs.length) : Nat) : ℚ) / (m0 : ℚ)) ∧
        (∀ π ∈ H,
          let αf := (zipPath vs' π).reverse ++ α'
          let remf := rem' \ vs'.toFinset
          (cont αf remf).amort ^ (8 * c0 ^ 2) ≤
            ((φ0.leafSize : ℚ) * ((m0 - (d' + vs.length) : Nat) : ℚ) / (m0 : ℚ)) ^ (8 * c0 ^ 2) *
              (1 - 1 / (rem'.card : ℚ)))) :
    ValidCompTree c0 (buildCase3Block lblStart lblMid φ0.leafSize m0 cont vs d' φ_cur α rem) := by
  have hm0_pos : (0 : ℚ) < (m0 : ℚ) := by
    have h : 1 ≤ m0 := by omega
    positivity
  induction vs generalizing d' φ_cur α rem with
  | nil => exact absurd rfl hvs_ne
  | cons x rest ih =>
      simp only [List.nodup_cons] at hnd_vs
      have hx_rem : x ∈ rem := hsub_vs x List.mem_cons_self
      have hrem2 : 2 ≤ rem.card := by simp only [List.length_cons] at hvs_lt; omega
      have hrem_pos : (0 : ℚ) < (rem.card : ℚ) := by positivity
      have hm_eq : m0 - d' = rem.card := by omega
      set s : ℚ := (φ0.leafSize : ℚ) * ((m0 - d' : Nat) : ℚ) / (m0 : ℚ)
      have hs0 : 0 ≤ s := by dsimp only [s]; positivity
      have hs_cap : s ≤ (c0 : ℚ) * (rem.card : ℚ) := by
        dsimp only [s]; rw [hm_eq, div_le_iff₀ hm0_pos]
        calc (φ0.leafSize : ℚ) * (rem.card : ℚ) ≤ ((c0 : ℚ) * (m0 : ℚ)) * (rem.card : ℚ) :=
              mul_le_mul_of_nonneg_right hL_cap hrem_pos.le
          _ = (c0 : ℚ) * (rem.card : ℚ) * (m0 : ℚ) := by ring
      have hs_lo : 3 * (rem.card : ℚ) ≤ 4 * s := by
        dsimp only [s]; rw [hm_eq, mul_div_assoc', le_div_iff₀ hm0_pos]; nlinarith
      have hH_now := hcont (x :: rest) α rem (List.cons_ne_nil _ _)
        (List.nodup_cons.mpr hnd_vs) hsub_vs hdisj_α hnd_α rfl (fun _ => Iff.rfl) rfl
      obtain ⟨H, hHcard, hHall, hHwin⟩ := hH_now
      have hI3_ratio : (φ0.leafSize : ℚ) * ((m0 - (d' + (x :: rest).length) : Nat) : ℚ) / (m0 : ℚ) =
          s * ((rem.card - (x :: rest).length : Nat) : ℚ) / (rem.card : ℚ) := by
        dsimp only [s]; rw [hm_eq, show m0 - (d' + (x :: rest).length) = rem.card - (x :: rest).length by omega]
        field_simp [hm0_pos.ne', hrem_pos.ne']
      have hI3 : s = 0 ∨ ∃ (d : Nat) (H' : Finset (Fin d → Bool)),
          1 ≤ d ∧ d ≤ 8 * c0 ∧ d < rem.card ∧ H'.card = 2 ^ (d - 1) ∧
          (∀ π : Fin d → Bool,
            ((buildCase3Block lblStart lblMid φ0.leafSize m0 cont (x :: rest) d' φ_cur α rem).followPadded π).amort ^
              (8 * c0 ^ 2) ≤
              (s * ((rem.card - d : Nat) : ℚ) / (rem.card : ℚ)) ^ (8 * c0 ^ 2)) ∧
          (∀ π ∈ H',
            ((buildCase3Block lblStart lblMid φ0.leafSize m0 cont (x :: rest) d' φ_cur α rem).followPadded π).amort ^
              (8 * c0 ^ 2) ≤
              (s * ((rem.card - d : Nat) : ℚ) / (rem.card : ℚ)) ^ (8 * c0 ^ 2) * (1 - 1 / (rem.card : ℚ))) := by
        right; refine ⟨(x :: rest).length, H, by simp, hvs_β, hvs_lt, hHcard, fun π => ?_, fun π hπ => ?_⟩
        · rw [followPadded_buildCase3Block, ← hI3_ratio]
          have h1 := hHall π; exact pow_le_pow_left₀ h1.1.amortNonneg h1.2.2.2.2 _
        · rw [followPadded_buildCase3Block, ← hI3_ratio]; exact hHwin π hπ
      have hchild_s : (φ0.leafSize : ℚ) * ((m0 - (d' + 1) : Nat) : ℚ) / (m0 : ℚ) =
          s * ((rem.card - 1 : Nat) : ℚ) / (rem.card : ℚ) := by
        dsimp only [s]; rw [hm_eq, show m0 - (d' + 1) = rem.card - 1 by omega]
        field_simp [hm0_pos.ne', hrem_pos.ne']
      cases rest with
      | nil =>
          have hrem_e : rem \ [x].toFinset = rem.erase x := by ext i; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
          have hF := hHall (fun _ => false); have hT := hHall (fun _ => true)
          simp only [zipPath, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
            hrem_e, List.length_singleton] at hF hT
          dsimp only [buildCase3Block]
          exact valid_branch_comb _ φ_cur s rem x (cont ((x, false) :: α) (rem.erase x))
            (cont ((x, true) :: α) (rem.erase x)) hx_rem hrem2 hF.2.1 hT.2.1
            (by rw [hcur_nc]; exact hF.2.2.1) (by rw [hcur_nc]; exact hT.2.2.1)
            (fun y => by rw [hF.2.2.2.1, hcur_ev, updateList,
              updateList_cons_comm y x false α (hdisj_α x List.mem_cons_self)])
            (fun y => by rw [hT.2.2.2.1, hcur_ev, updateList,
              updateList_cons_comm y x true α (hdisj_α x List.mem_cons_self)])
            hs0 hs_cap (by rw [← hchild_s]; exact hF.2.2.2.2) (by rw [← hchild_s]; exact hT.2.2.2.2)
            hF.1 hT.1 hI3 hs_lo
      | cons y rest' =>
          have hrem_e_card : (rem.erase x).card + (d' + 1) = m0 := by
            rw [Finset.card_erase_of_mem hx_rem]; omega
          have hsub_r : ∀ i ∈ y :: rest', i ∈ rem.erase x := fun i hi =>
            Finset.mem_erase.mpr ⟨fun hEq => hnd_vs.1 (hEq ▸ hi), hsub_vs i (List.mem_cons_of_mem _ hi)⟩
          have hchild_valid : ∀ b : Bool, ValidCompTree c0
              (buildCase3Block lblStart lblMid φ0.leafSize m0 cont (y :: rest') (d' + 1)
                (substVar φ_cur x b) ((x, b) :: α) (rem.erase x)) := fun b => by
            refine ih (d' + 1) (substVar φ_cur x b) ((x, b) :: α) (rem.erase x) (List.cons_ne_nil _ _)
              hnd_vs.2 hsub_r (fun i hi => by
                simp only [List.map_cons, List.mem_cons, not_or]
                exact ⟨fun hEq => hnd_vs.1 (hEq ▸ hi), hdisj_α i (List.mem_cons_of_mem _ hi)⟩)
              (by simp [List.nodup_cons, hnd_α, hdisj_α x List.mem_cons_self])
              hrem_e_card (by rw [Finset.card_erase_of_mem hx_rem]; simp only [List.length_cons] at hvs_lt ⊢; omega)
              (by simp only [List.length_cons] at hvs_β ⊢; omega) (by rw [(substVar_props _ _ _).1, hcur_nc])
              (fun z => by
                rw [eval_substVar, hcur_ev, updateList, updateList_cons_comm z x b α (hdisj_α x List.mem_cons_self)])
              (fun vs' α' rem' h1 h2 h3 h4 h5 h6 h7 h8 => ?_)
            have hrm' : rem' \ vs'.toFinset = rem \ (x :: y :: rest').toFinset := by
              rw [h8]; ext i; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
            have hlen' : vs'.length + α'.length = (x :: y :: rest').length + α.length := by
              simp only [List.length_cons] at h6 ⊢; omega
            have hcov' : ∀ i, i ∈ vs' ∨ i ∈ α'.map Prod.fst ↔ i ∈ x :: y :: rest' ∨ i ∈ α.map Prod.fst := fun i => by
              rw [h7 i]; simp only [List.map_cons, List.mem_cons]; tauto
            simpa only [show d' + 1 + (y :: rest').length = d' + (x :: y :: rest').length by simp; omega] using
              hcont vs' α' rem' h1 h2 h3 h4 h5 hlen' hcov' hrm'
          dsimp only [buildCase3Block]
          exact valid_branch_comb _ φ_cur s rem x _ _ hx_rem hrem2 rfl rfl
            (by dsimp only [CompTree.form]; rw [(substVar_props _ _ _).1])
            (by dsimp only [CompTree.form]; rw [(substVar_props _ _ _).1])
            (fun z => eval_substVar φ_cur x false z) (fun z => eval_substVar φ_cur x true z)
            hs0 hs_cap
            (by dsimp only [CompTree.amort]; rw [← hchild_s])
            (by dsimp only [CompTree.amort]; rw [← hchild_s])
            (hchild_valid false) (hchild_valid true) hI3 hs_lo

/-- Master induction proving `ValidCompTree c0 (buildCompTreeFuel fuel φ rem)`. -/
theorem valid_buildCompTreeFuel {n c0 : Nat} (hc0 : 1 ≤ c0) :
    ∀ (fuel : Nat) (φ : STForm n) (rem : Finset (Fin n)),
      rem.card ≤ fuel → φ.IsIrreducible → φ.vars ⊆ rem →
      (φ.leafSize : ℚ) ≤ (c0 : ℚ) * (rem.card : ℚ) →
      ValidCompTree c0 (buildCompTreeFuel fuel φ rem) := by
  intro fuel
  induction fuel using Nat.strongRecOn with | ind fuel ih =>
  cases fuel with
  | zero =>
      intro φ rem hrf _ hvars _
      rw [buildCompTreeFuel]
      exact valid_leaf .base φ rem hvars (Or.inl ⟨rfl, by omega⟩)
  | succ fuel =>
      intro φ rem hrf hirr hvars hcap
      rw [buildCompTreeFuel]
      by_cases hm1 : rem.card ≤ 1
      · simp only [hm1, ↓reduceIte]; exact valid_leaf .base φ rem hvars (Or.inl ⟨rfl, hm1⟩)
      · simp only [hm1, ↓reduceIte]
        by_cases h0 : 4 * φ.leafSize < 3 * rem.card
        · simp only [h0, ↓reduceIte]; exact valid_leaf .case0 φ rem hvars (Or.inr (Or.inl ⟨rfl, h0⟩))
        · simp only [h0, ↓reduceIte]
          by_cases h1 : 4 * φ.mlinCount < 3 * rem.card
          · simp only [h1, ↓reduceIte]; exact valid_leaf .case1 φ rem hvars (Or.inr (Or.inr ⟨rfl, h1⟩))
          · simp only [h1, ↓reduceIte]
            set m := rem.card; set c : ℚ := (φ.leafSize : ℚ) / (m : ℚ)
            have hm2 : 2 ≤ m := by omega
            have hmpos : (0 : ℚ) < (m : ℚ) := by positivity
            have hc_le : c ≤ (c0 : ℚ) := by dsimp only [c]; rw [div_le_iff₀ hmpos]; exact hcap
            have hc_ge : (3 : ℚ) / 4 ≤ c := by
              dsimp only [c]; rw [div_le_div_iff₀ (by norm_num) hmpos]
              have h34 : 3 * m ≤ φ.leafSize * 4 := by omega
              exact_mod_cast h34
            have hL_pos : 1 ≤ φ.leafSize := by omega
            have hc_pos : 0 < c := by linarith
            have hL_lo : 3 * (m : ℚ) ≤ 4 * (φ.leafSize : ℚ) := by exact_mod_cast (show 3 * m ≤ 4 * φ.leafSize by omega)
            cases hf2 : findCase2Var φ rem c with
            | some x =>
                have hx_spec := List.find?_some hf2
                simp only [decide_eq_true_eq] at hx_spec
                obtain ⟨hx_rem, hx_freq⟩ := hx_spec
                have hK1 : 1 ≤ 8 * c0 ^ 2 := by nlinarith
                have hfreq_K : (φ.leafSize : ℚ) / (m : ℚ) + (φ.leafSize : ℚ) / (((8 * c0 ^ 2 : Nat) : ℚ) * (m : ℚ)) ≤
                    (φ.freq x : ℚ) := by
                  have h1 : (φ.leafSize : ℚ) / (((8 * c0 ^ 2 : Nat) : ℚ) * (m : ℚ)) ≤ 1 / (8 * c) := by
                    have hrew : (φ.leafSize : ℚ) / (((8 * c0 ^ 2 : Nat) : ℚ) * (m : ℚ)) = c / (8 * (c0 : ℚ) ^ 2) := by
                      dsimp only [c]; push_cast; field_simp [hmpos.ne']
                    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
                    nlinarith
                  dsimp only [c] at hx_freq; linarith
                have hchild : ∀ b : Bool,
                    ValidCompTree c0 (buildCompTreeFuel fuel (restrictVar φ x b) (rem.erase x)) ∧
                    (buildCompTreeFuel fuel (restrictVar φ x b) (rem.erase x)).rem = rem.erase x ∧
                    (buildCompTreeFuel fuel (restrictVar φ x b) (rem.erase x)).form.nodeCount ≤ φ.nodeCount ∧
                    (∀ z, (buildCompTreeFuel fuel (restrictVar φ x b) (rem.erase x)).form.eval z =
                      φ.eval (updateAssign z x b)) ∧
                    (buildCompTreeFuel fuel (restrictVar φ x b) (rem.erase x)).amort ≤
                      (φ.leafSize : ℚ) * ((m - 1 : Nat) : ℚ) / (m : ℚ) ∧
                    (buildCompTreeFuel fuel (restrictVar φ x b) (rem.erase x)).amort ^ (8 * c0 ^ 2) ≤
                      ((φ.leafSize : ℚ) * ((m - 1 : Nat) : ℚ) / (m : ℚ)) ^ (8 * c0 ^ 2) * (1 - 1 / (m : ℚ)) := by
                  intro b
                  obtain ⟨hirr', hev', hfr', hls', hnc'⟩ := simplify_spec (substVar φ x b)
                  have hobs := st12_obs2_5_single_var_shrink φ x b (m := m) (K := 8 * c0 ^ 2) (by omega) hK1
                  have hls_drop := hobs.1
                  have hpow_drop := hobs.2 hfreq_K
                  have htriv_b : ((restrictVar φ x b).leafSize : ℚ) ≤
                    (φ.leafSize : ℚ) * ((m - 1 : Nat) : ℚ) / (m : ℚ) := by
                    have hfq : ((restrictVar φ x b).leafSize : ℚ) + (φ.freq x : ℚ) ≤ (φ.leafSize : ℚ) := by
                      exact_mod_cast hls_drop
                    have hfc : (φ.leafSize : ℚ) ≤ (φ.freq x : ℚ) * (m : ℚ) := by
                      have hpos8 : (0 : ℚ) < 1 / (8 * c) := by positivity
                      have hcm : (φ.leafSize : ℚ) / (m : ℚ) ≤ (φ.freq x : ℚ) := by dsimp only [c] at hx_freq; linarith
                      rwa [div_le_iff₀ hmpos] at hcm
                    have hm1 : ((m - 1 : Nat) : ℚ) = (m : ℚ) - 1 := by
                      have hq : (((m - 1) + 1 : Nat) : ℚ) = (m : ℚ) := by
                        exact_mod_cast Nat.sub_add_cancel (show 1 ≤ m by omega)
                      push_cast at hq; linarith
                    rw [hm1, le_div_iff₀ hmpos]; nlinarith
                  have hcap' : ((restrictVar φ x b).leafSize : ℚ) ≤ (c0 : ℚ) * ((rem.erase x).card : ℚ) := by
                    rw [Finset.card_erase_of_mem hx_rem]
                    calc ((restrictVar φ x b).leafSize : ℚ) ≤ (φ.leafSize : ℚ) * ((m - 1 : Nat) : ℚ) / (m : ℚ) :=
                      htriv_b
                      _ ≤ ((c0 : ℚ) * (m : ℚ)) * ((m - 1 : Nat) : ℚ) / (m : ℚ) :=
                          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg _)) hmpos.le
                      _ = (c0 : ℚ) * ((m - 1 : Nat) : ℚ) := by field_simp [hmpos.ne']
                  have hvars' : (restrictVar φ x b).vars ⊆ rem.erase x := fun j hj => by
                    have hposj := mem_vars.mp hj; dsimp only [restrictVar] at hposj
                    have hjle := hfr' j; rw [freq_substVar] at hjle
                    by_cases hjx : j = x
                    · subst hjx; simp at hjle; omega
                    · simp [hjx] at hjle
                      exact Finset.mem_erase.mpr ⟨hjx, hvars (mem_vars.mpr (by omega))⟩
                  have hrf' : (rem.erase x).card ≤ fuel := by rw [Finset.card_erase_of_mem hx_rem]; omega
                  have hv' := ih fuel (Nat.lt_succ_self fuel) (restrictVar φ x b) (rem.erase x) hrf' hirr' hvars' hcap'
                  obtain ⟨hr_eq, hf_eq, ha_le⟩ := buildCompTreeFuel_root fuel (restrictVar φ x b) (rem.erase x)
                  have ham_le : (buildCompTreeFuel fuel (restrictVar φ x b) (rem.erase x)).amort ≤
                      (φ.leafSize : ℚ) * ((m - 1 : Nat) : ℚ) / (m : ℚ) := ha_le.trans htriv_b
                  have hpow_le : (buildCompTreeFuel fuel (restrictVar φ x b) (rem.erase x)).amort ^ (8 * c0 ^ 2) ≤
                      ((φ.leafSize : ℚ) * ((m - 1 : Nat) : ℚ) / (m : ℚ)) ^ (8 * c0 ^ 2) * (1 - 1 / (m : ℚ)) := by
                    have h1m : 1 - 1 / (m : ℚ) = ((m - 1 : Nat) : ℚ) / (m : ℚ) := by
                      have hq : (((m - 1) + 1 : Nat) : ℚ) = (m : ℚ) := by
                        exact_mod_cast Nat.sub_add_cancel (show 1 ≤ m by omega)
                      push_cast at hq; field_simp [hmpos.ne']; linarith
                    have hrw : (φ.leafSize : ℚ) ^ (8 * c0 ^ 2) * (1 - 1 / (m : ℚ)) ^ (8 * c0 ^ 2 + 1) =
                        ((φ.leafSize : ℚ) * ((m - 1 : Nat) : ℚ) / (m : ℚ)) ^ (8 * c0 ^ 2) * (1 - 1 / (m : ℚ)) := by
                      rw [pow_succ (1 - 1 / (m : ℚ)) (8 * c0 ^ 2), ← mul_assoc, ← mul_pow, h1m,
                        mul_div_assoc' (φ.leafSize : ℚ)]
                    calc _ ≤ ((restrictVar φ x b).leafSize : ℚ) ^ (8 * c0 ^ 2) :=
                          pow_le_pow_left₀ hv'.amortNonneg ha_le _
                      _ ≤ (φ.leafSize : ℚ) ^ (8 * c0 ^ 2) * (1 - 1 / (m : ℚ)) ^ (8 * c0 ^ 2 + 1) := hpow_drop
                      _ = _ := hrw
                  exact ⟨hv', hr_eq, by rw [hf_eq]; exact hnc'.trans (by rw [(substVar_props φ x b).1]),
                    fun z => by rw [hf_eq]; exact (hev' z).trans (eval_substVar φ x b z), ham_le, hpow_le⟩
                obtain ⟨hvl, hrl, hncl, hevl, haml, hpowl⟩ := hchild false
                obtain ⟨hvr, hrr, hncr, hevr, hamr, hpowr⟩ := hchild true
                refine valid_branch_comb .case2 φ (φ.leafSize : ℚ) rem x _ _ hx_rem hm2 hrl hrr hncl hncr hevl hevr
                  (Nat.cast_nonneg _) hcap haml hamr hvl hvr ?_ hL_lo
                right
                refine ⟨1, Finset.univ.filter fun π : Fin 1 → Bool => π ⟨0, by decide⟩ = false,
                  le_rfl, by omega, by omega, by decide, fun π => ?_, fun π _ => ?_⟩
                · dsimp only [CompTree.followPadded, CompTree.stepPadded]
                  cases π ⟨0, by decide⟩
                  · exact pow_le_pow_left₀ hvl.amortNonneg haml _
                  · exact pow_le_pow_left₀ hvr.amortNonneg hamr _
                · dsimp only [CompTree.followPadded, CompTree.stepPadded]
                  cases π ⟨0, by decide⟩
                  · exact hpowl
                  · exact hpowr
            | none =>
                have hno2 : ∀ x ∈ rem, (φ.freq x : ℚ) < c + 1 / (8 * c) := fun x hx => by
                  have hn := List.find?_eq_none.mp hf2 x (List.mem_finRange x)
                  simp only [decide_eq_true_eq, not_and, not_le] at hn; exact hn hx
                have h28 := st12_lemma2_8_branching_cases φ rem hvars hm2 (by omega) hirr.2.2.2
                have h3some : (findCase3Witness φ c).isSome = true := by
                  rcases h28 with hc1 | ⟨x, hx, hge⟩ | hc3
                  · exact absurd hc1 h1
                  · linarith [hno2 x hx]
                  · exact hc3
                cases hw : findCase3Witness φ c with
                | none => rw [hw] at h3some; cases h3some
                | some w =>
                    obtain ⟨hplug, hv_lin, hv_le8c, hv_freq_ge, hnc_fn, hla_fn, hirr_fn⟩ := findCase3Aux_sound φ c hw
                    have hφ_nc : φ.HasNoConst := by
                      rcases hirr.1 with hnc | ⟨b, rfl⟩
                      · exact hnc
                      · simp [leafSize] at hL_pos
                    obtain ⟨hv_nc, hu_nc⟩ := hnc_fn hφ_nc
                    have hv_irr : w.linNode.IsIrredundantLinear := hirr_fn hirr.2.2.1
                    have hgate_la := hla_fn hirr.2.1
                    set vs := (List.finRange n).filter fun i => 0 < w.linNode.freq i
                    have hvs_nd : vs.Nodup := (List.nodup_finRange n).filter _
                    have hvs_mem : ∀ i, i ∈ vs ↔ 0 < w.linNode.freq i := fun i => by simp [vs]
                    have hv_freq_le : ∀ i, w.linNode.freq i ≤ φ.freq i := fun i => by
                      have hsub : w.linNode.freq i ≤
                        (w.ctx.plug (mkOrderedGate w.isLeft (.nonLin w.isOr) w.linNode w.sibling)).freq i := by
                        have hctx_f : ∀ (C : STCtx n) (s : STForm n), s.freq i ≤ (C.plug s).freq i := by
                          intro C s
                          induction C with
                          | hole => exact le_rfl
                          | gateL _ _ _ ihc => simp [STCtx.plug, freq]; omega
                          | gateR _ _ _ ihc => simp [STCtx.plug, freq]; omega
                        have hg_f : w.linNode.freq i ≤
                          (mkOrderedGate w.isLeft (.nonLin w.isOr) w.linNode w.sibling).freq i := by
                          cases w.isLeft <;> simp [mkOrderedGate, freq]
                        exact hg_f.trans (hctx_f w.ctx _)
                      rwa [← hplug] at hsub
                    have hvs_sub : ∀ i ∈ vs, i ∈ rem := fun i hi =>
                      hvars (mem_vars.mpr (lt_of_lt_of_le ((hvs_mem i).mp hi) (hv_freq_le i)))
                    have hv_f1 : ∀ i ∈ vs, w.linNode.freq i = 1 := fun i hi => by
                      have h1 := (hvs_mem i).mp hi; have h2 := hv_irr.2 i; omega
                    have hvs_len : vs.length = w.linNode.leafSize := by
                      rw [← sum_freq_eq_leafSize]
                      have h1 : vs.length = (Finset.univ.filter fun i : Fin n => 0 < w.linNode.freq i).card := by
                        rw [← List.toFinset_card_of_nodup hvs_nd]; congr 1; ext i; simp [vs]
                      rw [h1, Finset.card_filter]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      have h2 := hv_irr.2 i; by_cases hp : 0 < w.linNode.freq i <;> simp [hp] <;> omega
                    have hvs_β : vs.length ≤ 8 * c0 := by
                      have hq : (vs.length : ℚ) ≤ (8 * c0 : ℚ) := by rw [hvs_len]; linarith
                      exact_mod_cast hq
                    have hroot_child := @buildCompTreeFuel_root n
                    have hrestrict_valid : ∀ (α : List (Fin n × Bool)) (rem' : Finset (Fin n)),
                        (α.map Prod.fst).Nodup → (∀ i ∈ α.map Prod.fst, i ∈ vs) →
                        rem' = rem \ (α.map Prod.fst).toFinset → α.length < m → 1 ≤ α.length →
                        let f' := fuel + 1 - α.length
                        let t' := buildCompTreeFuel f' (restrictList φ α) rem'
                        ValidCompTree c0 t' ∧ t'.rem = rem' ∧ t'.form.nodeCount ≤ φ.nodeCount ∧
                        (∀ x, t'.form.eval x = φ.eval (updateList x α)) ∧
                        t'.amort ≤ ((restrictList φ α).leafSize : ℚ) ∧
                        ((restrictList φ α).leafSize : ℚ) ≤
                          (φ.leafSize : ℚ) * ((m - α.length : Nat) : ℚ) / (m : ℚ) := by
                      intro α rem' hndα hsubα hrem' hltm hlen1
                      obtain ⟨hirr', hev', hfr0', hfrle', hls'⟩ := restrictList_spec φ α hndα
                      have hsum_c : (α.length : ℚ) * c ≤ ((α.map fun p => φ.freq p.1).sum : ℚ) := by
                        have haux : ∀ l : List (Fin n × Bool), (∀ i ∈ l.map Prod.fst, c ≤ (φ.freq i : ℚ)) →
                            (l.length : ℚ) * c ≤ ((l.map fun p => φ.freq p.1).sum : ℚ) := by
                          intro l; induction l with
                          | nil => intro _; simp
                          | cons hd tl iht =>
                              intro hge; simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add,
                                Nat.cast_one]
                              have h1 := hge hd.1 (by simp)
                              have h2 := iht fun i hi => hge i (by simp [hi])
                              linarith
                        exact haux α fun i hi => hv_freq_ge i ((hvs_mem i).mp (hsubα i hi))
                      have hls_triv : ((restrictList φ α).leafSize : ℚ) ≤
                          (φ.leafSize : ℚ) * ((m - α.length : Nat) : ℚ) / (m : ℚ) := by
                        have h1q : ((restrictList φ α).leafSize : ℚ) + ((α.map fun p => φ.freq p.1).sum : ℚ) ≤
                          (φ.leafSize : ℚ) := by
                          exact_mod_cast hls'
                        have hma : ((m - α.length : Nat) : ℚ) = (m : ℚ) - (α.length : ℚ) := by
                          rw [Nat.cast_sub hltm.le]
                        rw [hma, le_div_iff₀ hmpos]
                        have hcm : (α.length : ℚ) * (φ.leafSize : ℚ) ≤
                            ((α.map fun p => φ.freq p.1).sum : ℚ) * (m : ℚ) := by
                          dsimp only [c] at hsum_c
                          have h := mul_le_mul_of_nonneg_right hsum_c hmpos.le
                          rwa [mul_assoc, div_mul_cancel₀ _ hmpos.ne'] at h
                        have h1m : ((restrictList φ α).leafSize : ℚ) * (m : ℚ) +
                            ((α.map fun p => φ.freq p.1).sum : ℚ) * (m : ℚ) ≤
                            (φ.leafSize : ℚ) * (m : ℚ) := by
                          have h := mul_le_mul_of_nonneg_right h1q hmpos.le
                          linarith
                        have hexp : (φ.leafSize : ℚ) * ((m : ℚ) - (α.length : ℚ)) =
                            (φ.leafSize : ℚ) * (m : ℚ) - (α.length : ℚ) * (φ.leafSize : ℚ) := by ring
                        linarith
                      have hrem'_card : rem'.card = m - α.length := by
                        rw [hrem']; have hsub_r : (α.map Prod.fst).toFinset ⊆ rem := fun i hi =>
                          hvs_sub i (hsubα i (List.mem_toFinset.mp hi))
                        have hc := Finset.card_sdiff_add_card_eq_card hsub_r
                        rw [List.toFinset_card_of_nodup hndα, List.length_map] at hc; omega
                      have hcap' : ((restrictList φ α).leafSize : ℚ) ≤ (c0 : ℚ) * (rem'.card : ℚ) := by
                        rw [hrem'_card]
                        calc ((restrictList φ α).leafSize : ℚ) ≤
                          (φ.leafSize : ℚ) * ((m - α.length : Nat) : ℚ) / (m : ℚ) := hls_triv
                          _ ≤ ((c0 : ℚ) * (m : ℚ)) * ((m - α.length : Nat) : ℚ) / (m : ℚ) :=
                              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg _)) hmpos.le
                          _ = (c0 : ℚ) * ((m - α.length : Nat) : ℚ) := by field_simp [hmpos.ne']
                      have hvars' : (restrictList φ α).vars ⊆ rem' := fun j hj => by
                        rw [hrem']
                        refine Finset.mem_sdiff.mpr ⟨hvars (mem_vars.mpr (lt_of_lt_of_le (mem_vars.mp hj) (hfrle'
                          j))), ?_⟩
                        intro hmem; have h0 := hfr0' j (List.mem_toFinset.mp hmem); have hp := mem_vars.mp hj; omega
                      have hnc' : (restrictList φ α).nodeCount ≤ φ.nodeCount := by
                        have h1 := (simplify_spec (elimLitAbsorb (elimConsts (substList φ α)))).2.2.2.2
                        have h2 := (elimLitAbsorb_spec (elimConsts (substList φ α))).2.2.2.1
                        have h3 := (elimConsts_spec (substList φ α)).2.2.2.1
                        have h4 : ∀ (l : List (Fin n × Bool)) (ψ : STForm n),
                            (substList ψ l).nodeCount = ψ.nodeCount := by
                          intro l; induction l with
                          | nil => intro _; rfl
                          | cons hd _ ihα =>
                              intro ψ; rcases hd with ⟨i, a⟩
                              exact (ihα _).trans (substVar_props ψ i a).1
                        have h4φ := h4 α φ
                        dsimp only [restrictList]
                        omega
                      have hfl_le : fuel + 1 - α.length ≤ fuel := by omega
                      have hvalid' : ValidCompTree c0 (buildCompTreeFuel (fuel +
                        1 - α.length) (restrictList φ α) rem') :=
                        ih (fuel + 1 - α.length) (by omega) (restrictList φ α) rem' (by omega) hirr' hvars' hcap'
                      obtain ⟨hrr, hrf, hra⟩ := hroot_child (fuel + 1 - α.length) (restrictList φ α) rem'
                      exact ⟨hvalid', hrr, by rw [hrf]; exact hnc', fun x => by rw [hrf]; exact hev' x, hra, hls_triv⟩
                    -- Split into Case 3a vs Case 3b:
                    cases h3a : findCase3aVar w.linNode w.sibling with
                    | some y =>
                        have hy_spec := List.find?_some h3a; simp only [decide_eq_true_eq] at hy_spec
                        have hy_rem : y ∈ rem := by
                          have hu_le : w.sibling.freq y ≤ φ.freq y := by
                            have hctx_f : ∀ (C : STCtx n) (s : STForm n), s.freq y ≤ (C.plug s).freq y := by
                              intro C s
                              induction C with
                              | hole => exact le_rfl
                              | gateL _ _ _ ihc => simp [STCtx.plug, freq]; omega
                              | gateR _ _ _ ihc => simp [STCtx.plug, freq]; omega
                            have hg_f : w.sibling.freq y ≤
                              (mkOrderedGate w.isLeft (.nonLin w.isOr) w.linNode w.sibling).freq y := by
                              cases w.isLeft <;> simp [mkOrderedGate, freq]
                            rw [hplug]; exact hg_f.trans (hctx_f w.ctx _)
                          exact hvars (mem_vars.mpr (lt_of_lt_of_le hy_spec.1 hu_le))
                        have hy_not_vs : y ∉ vs := fun h => by have := (hvs_mem y).mp h; omega
                        have hvs_ne : vs ≠ [] := fun hnil => by
                          have h1 := (hasNoConst_leafSize_and_nodeCount hv_nc).1; rw [← hvs_len, hnil] at h1; simp at h1
                        have hvs_lt_m : vs.length < m := by
                          have hsub_e : vs.toFinset ⊆ rem.erase y := fun i hi =>
                            Finset.mem_erase.mpr ⟨fun hEq => hy_not_vs (hEq ▸ List.mem_toFinset.mp hi),
                              hvs_sub i (List.mem_toFinset.mp hi)⟩
                          have hc := Finset.card_le_card hsub_e
                          rw [List.toFinset_card_of_nodup hvs_nd, Finset.card_erase_of_mem hy_rem] at hc; omega
                        cases hvs_cons : vs with
                        | nil => exact absurd hvs_cons hvs_ne
                        | cons x0 rest0 =>
                            have hvs_raw :
                                List.filter (fun i => decide (0 < w.linNode.freq i)) (List.finRange n) =
                                  x0 :: rest0 := hvs_cons
                            have hfl_eq : fuel - rest0.length = fuel + 1 - vs.length := by
                              rw [hvs_cons]; simp
                            dsimp only; rw [h3a]; dsimp only; rw [hvs_raw]; dsimp only
                            rw [hfl_eq, ← hvs_cons]
                            refine valid_buildCase3Block hc0 .case3a .case3a' φ m
                              (fun α rem' => buildCompTreeFuel (fuel + 1 - vs.length) (restrictList φ α) rem')
                              vs 0 φ [] rem hvs_ne hvs_nd hvs_sub (fun _ _ => by simp) List.nodup_nil
                              (by omega) hvs_lt_m hvs_β hcap hL_lo rfl (fun _ => rfl) ?_
                            intro vs' α' rem' hne' hnd' hsub' hdisj' hndα' hlen' hcov' hrm'
                            have hvs'_sub : ∀ i ∈ vs', i ∈ vs := fun i hi => by
                              have h := (hcov' i).mp (Or.inl hi); simp at h; exact h
                            have hα'_sub : ∀ i ∈ α'.map Prod.fst, i ∈ vs := fun i hi => by
                              have h := (hcov' i).mp (Or.inr hi); simp at h; exact h
                            let H : Finset (Fin vs'.length → Bool) := Finset.univ.filter fun π =>
                              w.linNode.eval (updateList (vecZero n) (zipPath vs' π ++ α')) = w.isOr
                            have hHcard : H.card = 2 ^ (vs'.length - 1) :=
                              st12_xor_prefix_balance hv_lin vs' hne' (fun i hi => hv_f1 i (hvs'_sub i hi)) α' w.isOr
                            refine ⟨H, hHcard, fun π => ?_, fun π hπ => ?_⟩
                            · set αf := (zipPath vs' π).reverse ++ α'
                              have hαf_nd : (αf.map Prod.fst).Nodup := by
                                simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst, List.nodup_append,
                                  List.nodup_reverse]
                                exact ⟨hnd', hndα', fun a ha b hb hEq =>
                                  hdisj' a (List.mem_reverse.mp ha) (hEq ▸ hb)⟩
                              have hαf_sub : ∀ i ∈ αf.map Prod.fst, i ∈ vs := fun i hi => by
                                simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst, List.mem_append,
                                  List.mem_reverse] at hi
                                exact hi.elim (hvs'_sub i) (hα'_sub i)
                              have hαf_len : αf.length = vs.length := by
                                have hz : (zipPath vs' π).length = vs'.length := by
                                  rw [← List.length_map (f := Prod.fst), zipPath_map_fst]
                                simp only [αf, List.length_append, List.length_reverse, hz]
                                simpa using hlen'
                              have hrm_eq : rem' \ vs'.toFinset = rem \ (αf.map Prod.fst).toFinset := by
                                rw [hrm']; congr 1; ext i
                                simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst, List.mem_toFinset,
                                  List.mem_append, List.mem_reverse]
                                have hc := hcov' i; simp only [List.map_nil, List.not_mem_nil, or_false] at hc
                                exact hc.symm
                              have hrv := hrestrict_valid αf (rem' \ vs'.toFinset) hαf_nd hαf_sub hrm_eq (by omega)
                                (by rw [hαf_len]; exact List.length_pos_of_ne_nil hvs_ne)
                              rw [hαf_len] at hrv
                              exact ⟨hrv.1, hrv.2.1, hrv.2.2.1, hrv.2.2.2.1, by
                                rw [Nat.zero_add]; exact hrv.2.2.2.2.1.trans hrv.2.2.2.2.2⟩
                            · set αf := (zipPath vs' π).reverse ++ α'
                              have hαf_nd : (αf.map Prod.fst).Nodup := by
                                simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst, List.nodup_append,
                                  List.nodup_reverse]
                                exact ⟨hnd', hndα', fun a ha b hb hEq =>
                                  hdisj' a (List.mem_reverse.mp ha) (hEq ▸ hb)⟩
                              have hαf_sub : ∀ i ∈ αf.map Prod.fst, i ∈ vs := fun i hi => by
                                simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst, List.mem_append,
                                  List.mem_reverse] at hi
                                exact hi.elim (hvs'_sub i) (hα'_sub i)
                              have hαf_len : αf.length = vs.length := by
                                have hz : (zipPath vs' π).length = vs'.length := by
                                  rw [← List.length_map (f := Prod.fst), zipPath_map_fst]
                                simp only [αf, List.length_append, List.length_reverse, hz]
                                simpa using hlen'
                              have hαf_cov : ∀ i ∈ w.linNode.vars, i ∈ αf.map Prod.fst := fun i hi => by
                                have h1 : i ∈ vs := (hvs_mem i).mpr (mem_vars.mp hi)
                                have hc := (hcov' i).mpr (Or.inl h1)
                                simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst, List.mem_append,
                                  List.mem_reverse]
                                exact hc
                              have hkill : ∀ z : Assignment n, w.linNode.eval (updateList z αf) = w.isOr := fun z => by
                                have hagree : ∀ i ∈ w.linNode.vars,
                                  updateList z αf i = updateList (vecZero n) (zipPath vs' π ++ α') i := by
                                  intro i hi
                                  have hmem := hαf_cov i hi
                                  have heq_rev : updateList z αf = updateList z (zipPath vs' π ++ α') := by
                                    have hr1 : updateList z αf = updateList (updateList z α') (zipPath vs' π).reverse :=
                                      updateList_append z (zipPath vs' π).reverse α'
                                    have hr2 : updateList z (zipPath vs' π ++ α') =
                                      updateList (updateList z α') (zipPath vs' π) :=
                                      updateList_append z (zipPath vs' π) α'
                                    rw [hr1, hr2, updateList_reverse_eq _ _ (by rw [zipPath_map_fst]; exact hnd')]
                                  rw [heq_rev]
                                  have hmem' : i ∈ (zipPath vs' π ++ α').map Prod.fst := by
                                    simpa [αf, List.map_append, List.map_reverse] using hmem
                                  have hindep : ∀ (l : List (Fin n × Bool)) (z1 z2 : Assignment n),
                                      i ∈ l.map Prod.fst → updateList z1 l i = updateList z2 l i := by
                                    intro l; induction l with
                                    | nil => intro _ _ h; cases h
                                    | cons hd tl ihl =>
                                        rcases hd with ⟨j, b⟩; intro z1 z2 hm
                                        simp only [List.map_cons, List.mem_cons] at hm
                                        simp only [updateList, updateAssign]; by_cases hij : i = j
                                        · simp [hij]
                                        · simp only [hij, ↓reduceIte]
                                          exact ihl z1 z2 (hm.resolve_left hij)
                                  exact hindep (zipPath vs' π ++ α') z (vecZero n) hmem'
                                rw [eval_eq_of_eq_on_vars w.linNode hagree]
                                exact (Finset.mem_filter.mp hπ).2
                              have hobs6 := st12_obs2_6_kill_sibling_shrink w.ctx w.isLeft w.isOr w.linNode w.sibling
                                αf hαf_nd hαf_cov hkill ⟨y, hy_spec.1, fun hmy => hy_not_vs (hαf_sub y hmy)⟩
                              rw [← hplug] at hobs6
                              have hsum_c : (αf.length : ℚ) * c ≤ ((αf.map fun p => φ.freq p.1).sum : ℚ) := by
                                have haux : ∀ l : List (Fin n × Bool), (∀ i ∈ l.map Prod.fst, c ≤ (φ.freq i : ℚ)) →
                                    (l.length : ℚ) * c ≤ ((l.map fun p => φ.freq p.1).sum : ℚ) := by
                                  intro l; induction l with
                                  | nil => intro _; simp
                                  | cons hd tl iht =>
                                      intro hge; simp only [List.length_cons, List.map_cons, List.sum_cons,
                                        Nat.cast_add, Nat.cast_one]
                                      linarith [hge hd.1 (by simp), iht fun i hi => hge i (by simp [hi])]
                                exact haux αf fun i hi => hv_freq_ge i ((hvs_mem i).mp (hαf_sub i hi))
                              have hrm_eq : rem' \ vs'.toFinset = rem \ (αf.map Prod.fst).toFinset := by
                                rw [hrm']; congr 1; ext i
                                simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst, List.mem_toFinset,
                                  List.mem_append, List.mem_reverse]
                                have hc := hcov' i; simp only [List.map_nil, List.not_mem_nil, or_false] at hc
                                exact hc.symm
                              have hrv := hrestrict_valid αf (rem' \ vs'.toFinset) hαf_nd hαf_sub hrm_eq (by omega)
                                (by rw [hαf_len]; exact List.length_pos_of_ne_nil hvs_ne)
                              rw [hαf_len] at hrv
                              set s_triv : ℚ := (φ.leafSize : ℚ) * ((m - vs.length : Nat) : ℚ) / (m : ℚ)
                              have hL1_le : ((restrictList φ αf).leafSize : ℚ) ≤ s_triv - 1 := by
                                have h6q : ((restrictList φ αf).leafSize : ℚ) +
                                  ((αf.map fun p => φ.freq p.1).sum : ℚ) + 1 ≤ (φ.leafSize : ℚ) := by
                                  exact_mod_cast hobs6
                                have hma : ((m - vs.length : Nat) : ℚ) = (m : ℚ) - (vs.length : ℚ) :=
                                  Nat.cast_sub hvs_lt_m.le
                                rw [hαf_len] at hsum_c; dsimp only [c] at hsum_c
                                have hcm : (vs.length : ℚ) * (φ.leafSize : ℚ) ≤
                                    ((αf.map fun p => φ.freq p.1).sum : ℚ) * (m : ℚ) := by
                                  have h := mul_le_mul_of_nonneg_right hsum_c hmpos.le
                                  rwa [mul_assoc, div_mul_cancel₀ _ hmpos.ne'] at h
                                have h6m := mul_le_mul_of_nonneg_right h6q hmpos.le
                                have hs_mul : s_triv * (m : ℚ) =
                                    (φ.leafSize : ℚ) * (m : ℚ) - (vs.length : ℚ) * (φ.leafSize : ℚ) := by
                                  dsimp only [s_triv]; rw [hma, div_mul_cancel₀ _ hmpos.ne']; ring
                                have hgm : (((restrictList φ αf).leafSize : ℚ) + 1) * (m : ℚ) ≤
                                    s_triv * (m : ℚ) := by
                                  have hexp : (((restrictList φ αf).leafSize : ℚ) +
                                      ((αf.map fun p => φ.freq p.1).sum : ℚ) + 1) * (m : ℚ) =
                                      (((restrictList φ αf).leafSize : ℚ) + 1) * (m : ℚ) +
                                      ((αf.map fun p => φ.freq p.1).sum : ℚ) * (m : ℚ) := by ring
                                  linarith
                                linarith [le_of_mul_le_mul_right hgm hmpos]
                              have hrem'_card_ge : 2 ≤ rem'.card ∧ m - vs.length ≤ rem'.card - 1 := by
                                have hsub_f : vs'.toFinset ⊆ rem' := fun i hi => hsub' i (List.mem_toFinset.mp hi)
                                have hc1 := Finset.card_sdiff_add_card_eq_card hsub_f
                                rw [List.toFinset_card_of_nodup hnd'] at hc1
                                have hc2 : (rem' \ vs'.toFinset).card = m - vs.length := by
                                  rw [hrm']
                                  have hsub_v : vs.toFinset ⊆ rem :=
                                    fun i hi => hvs_sub i (List.mem_toFinset.mp hi)
                                  have hc_v := Finset.card_sdiff_add_card_eq_card hsub_v
                                  rw [List.toFinset_card_of_nodup hvs_nd] at hc_v; omega
                                have hpos_vs' : 1 ≤ vs'.length := List.length_pos_of_ne_nil hne'
                                omega
                              let K : Nat := 8 * c0 ^ 2
                              have hc0_sq : c0 ≤ c0 ^ 2 := by
                                rw [sq]; exact Nat.le_mul_of_pos_right c0 (by omega)
                              have hK1 : 1 ≤ K := by dsimp only [K]; omega
                              have hc0_K : c0 ≤ K := by dsimp only [K]; omega
                              have hs_ub : s_triv ≤ (K : ℚ) * ((rem'.card - 1 : Nat) : ℚ) := by
                                have h1 : s_triv ≤ (c0 : ℚ) * ((m - vs.length : Nat) : ℚ) := by
                                  dsimp only [s_triv]
                                  calc (φ.leafSize : ℚ) * ((m - vs.length : Nat) : ℚ) / (m : ℚ)
                                      ≤ ((c0 : ℚ) * (m : ℚ)) * ((m - vs.length : Nat) : ℚ) / (m : ℚ) :=
                                        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg
                                          _)) hmpos.le
                                    _ = (c0 : ℚ) * ((m - vs.length : Nat) : ℚ) := by field_simp [hmpos.ne']
                                exact h1.trans (mul_le_mul (Nat.cast_le.mpr hc0_K)
                                  (Nat.cast_le.mpr hrem'_card_ge.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                              have hextra := @st12_extra_leaf_shrink_pow
                                ((restrictList φ αf).leafSize : ℚ) s_triv rem'.card K
                                (Nat.cast_nonneg _) hL1_le hs_ub hrem'_card_ge.1 hK1
                              rw [Nat.zero_add]
                              exact (pow_le_pow_left₀ hrv.1.amortNonneg hrv.2.2.2.2.1 K).trans hextra
                    | none =>
                        have hno3a : ∀ y : Fin n, 0 < w.sibling.freq y → 0 < w.linNode.freq y := fun y hy => by
                          have hn := List.find?_eq_none.mp h3a y (List.mem_finRange y)
                          simp only [decide_eq_true_eq, not_and] at hn
                          have hne0 := hn hy; omega
                        have hu_pos : 1 ≤ w.sibling.leafSize := (hasNoConst_leafSize_and_nodeCount hu_nc).1
                        have hex_sh : ∃ x : Fin n, 0 < w.linNode.freq x ∧ 0 < w.sibling.freq x := by
                          by_contra hall; push Not at hall
                          have hls0 : w.sibling.leafSize = 0 := by
                            rw [← sum_freq_eq_leafSize]; refine Finset.sum_eq_zero fun y _ => ?_
                            by_contra hnz; have hp := Nat.pos_of_ne_zero hnz; have h1 := hno3a y hp
                            have h2 := hall y h1; omega
                          omega
                        cases h3b : findCase3bVar w.linNode w.sibling with
                        | none =>
                            obtain ⟨x, hx1, hx2⟩ := hex_sh
                            have hn := List.find?_eq_none.mp h3b x (List.mem_finRange x)
                            simp [hx1, hx2] at hn
                        | some xsh =>
                            have hxsh_spec := List.find?_some h3b; simp only [decide_eq_true_eq] at hxsh_spec
                            have hxsh_f1 : w.linNode.freq xsh = 1 := hv_f1 xsh ((hvs_mem xsh).mpr hxsh_spec.1)
                            have hk2 := (st12_case3b_k_ge_two hv_nc hxsh_f1 hxsh_spec.2 hgate_la).1
                            set vs' := vs.erase xsh
                            have hxsh_mem : xsh ∈ vs := (hvs_mem xsh).mpr hxsh_spec.1
                            have hvs'_nd : vs'.Nodup := hvs_nd.erase xsh
                            have hvs'_len : vs'.length + 1 = vs.length := by
                              rw [List.length_erase_of_mem hxsh_mem]; have h1 : 1 ≤ vs.length := by omega
                              omega
                            have hvs'_ne : vs' ≠ [] := fun hnil => by rw [hnil] at hvs'_len; simp at hvs'_len; omega
                            have hvs'_sub_vs : ∀ i ∈ vs', i ∈ vs := fun i hi => List.mem_of_mem_erase hi
                            have hvs'_sub : ∀ i ∈ vs', i ∈ rem := fun i hi => hvs_sub i (hvs'_sub_vs i hi)
                            have hxsh_not_vs' : xsh ∉ vs' := hvs_nd.not_mem_erase
                            have hvs'_lt_m : vs'.length < m := by
                              have hsub_e : vs'.toFinset ⊆ rem.erase xsh := fun i hi =>
                                Finset.mem_erase.mpr ⟨fun hEq => hxsh_not_vs' (hEq ▸ List.mem_toFinset.mp hi),
                                  hvs'_sub i (List.mem_toFinset.mp hi)⟩
                              have hc := Finset.card_le_card hsub_e
                              rw [List.toFinset_card_of_nodup hvs'_nd,
                                Finset.card_erase_of_mem (hvs_sub xsh hxsh_mem)] at hc; omega
                            cases hvs'_cons : vs' with
                            | nil => exact absurd hvs'_cons hvs'_ne
                            | cons x0 rest0 =>
                                have hvs'_raw :
                                    (List.filter (fun i => decide (0 < w.linNode.freq i))
                                      (List.finRange n)).erase xsh = x0 :: rest0 := hvs'_cons
                                have hfl_eq : fuel - rest0.length = fuel + 1 - vs'.length := by
                                  rw [hvs'_cons]; simp
                                dsimp only; rw [h3a]; dsimp only; rw [h3b]; dsimp only
                                rw [hvs'_raw]; dsimp only
                                rw [hfl_eq, ← hvs'_cons]
                                refine valid_buildCase3Block hc0 .case3b .case3b' φ m
                                  (fun α rem' => buildCompTreeFuel (fuel + 1 - vs'.length) (restrictList φ α) rem')
                                  vs' 0 φ [] rem hvs'_ne hvs'_nd hvs'_sub (fun _ _ => by simp) List.nodup_nil
                                  (by omega) hvs'_lt_m (by omega) hcap hL_lo rfl (fun _ => rfl) ?_
                                intro vs1 α' rem' hne1 hnd1 hsub1 hdisj1 hndα1 hlen1 hcov1 hrm1
                                have hvs1_sub : ∀ i ∈ vs1, i ∈ vs' := fun i hi => by
                                  have h := (hcov1 i).mp (Or.inl hi); simp at h; exact h
                                have hα'_sub : ∀ i ∈ α'.map Prod.fst, i ∈ vs' := fun i hi => by
                                  have h := (hcov1 i).mp (Or.inr hi); simp at h; exact h
                                have hpos1 : 0 < vs1.length := List.length_pos_of_ne_nil hne1
                                let H : Finset (Fin vs1.length → Bool) :=
                                  Finset.univ.filter fun π => π ⟨0, hpos1⟩ = false
                                have hHcard : H.card = 2 ^ (vs1.length - 1) := by
                                  have hbij : H.card = Fintype.card (Fin (vs1.length - 1) → Bool) := by
                                    refine Finset.card_bij (fun π _ (i : Fin (vs1.length - 1)) => π ⟨i.val + 1,
                                      by omega⟩)
                                      (fun _ _ => Finset.mem_univ _) ?_ ?_
                                    · intro π1 h1 π2 h2 heq; funext i; by_cases hi0 : i.val = 0
                                      · have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
                                        have hi : i = ⟨0, hpos1⟩ := Fin.ext hi0; rw [hi, e1, e2]
                                      · have h := congrFun heq ⟨i.val - 1, by omega⟩
                                        simpa only [Nat.sub_add_cancel (show 1 ≤ i.val by omega)] using h
                                    · intro g _
                                      refine ⟨fun i => if h : i.val = 0 then false else g ⟨i.val - 1, by omega⟩,
                                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by funext i; simp⟩
                                  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
                                refine ⟨H, hHcard, fun π => ?_, fun π _ => ?_⟩
                                · set αf := (zipPath vs1 π).reverse ++ α'
                                  have hαf_nd : (αf.map Prod.fst).Nodup := by
                                    simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst,
                                      List.nodup_append, List.nodup_reverse]
                                    exact ⟨hnd1, hndα1, fun a ha b hb hEq =>
                                      hdisj1 a (List.mem_reverse.mp ha) (hEq ▸ hb)⟩
                                  have hαf_sub' : ∀ i ∈ αf.map Prod.fst, i ∈ vs' := fun i hi => by
                                    simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst,
                                      List.mem_append, List.mem_reverse] at hi
                                    exact hi.elim (hvs1_sub i) (hα'_sub i)
                                  have hαf_len : αf.length = vs'.length := by
                                    have hz : (zipPath vs1 π).length = vs1.length := by
                                      rw [← List.length_map (f := Prod.fst), zipPath_map_fst]
                                    simp only [αf, List.length_append, List.length_reverse, hz]
                                    simpa using hlen1
                                  have hrm_eq : rem' \ vs1.toFinset = rem \ (αf.map Prod.fst).toFinset := by
                                    rw [hrm1]; congr 1; ext i
                                    simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst,
                                      List.mem_toFinset,
                                      List.mem_append, List.mem_reverse]
                                    have hc := hcov1 i; simp only [List.map_nil, List.not_mem_nil, or_false] at hc
                                    exact hc.symm
                                  have hrv := hrestrict_valid αf (rem' \ vs1.toFinset) hαf_nd
                                    (fun i hi => hvs'_sub_vs i (hαf_sub' i hi)) hrm_eq (by omega)
                                    (by rw [hαf_len]; exact List.length_pos_of_ne_nil hvs'_ne)
                                  rw [hαf_len] at hrv
                                  exact ⟨hrv.1, hrv.2.1, hrv.2.2.1, hrv.2.2.2.1, by
                                    rw [Nat.zero_add]; exact hrv.2.2.2.2.1.trans hrv.2.2.2.2.2⟩
                                · set αf := (zipPath vs1 π).reverse ++ α'
                                  have hαf_nd : (αf.map Prod.fst).Nodup := by
                                    simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst,
                                      List.nodup_append, List.nodup_reverse]
                                    exact ⟨hnd1, hndα1, fun a ha b hb hEq =>
                                      hdisj1 a (List.mem_reverse.mp ha) (hEq ▸ hb)⟩
                                  have hαf_sub' : ∀ i ∈ αf.map Prod.fst, i ∈ vs' := fun i hi => by
                                    simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst,
                                      List.mem_append, List.mem_reverse] at hi
                                    exact hi.elim (hvs1_sub i) (hα'_sub i)
                                  have hαf_len : αf.length = vs'.length := by
                                    have hz : (zipPath vs1 π).length = vs1.length := by
                                      rw [← List.length_map (f := Prod.fst), zipPath_map_fst]
                                    simp only [αf, List.length_append, List.length_reverse, hz]
                                    simpa using hlen1
                                  have hxsh_not_αf : xsh ∉ αf.map Prod.fst := fun hm => hxsh_not_vs' (hαf_sub' xsh hm)
                                  have hv_cov : ∀ i ∈ w.linNode.vars, i = xsh ∨ i ∈ αf.map Prod.fst := fun i hi => by
                                    by_cases hix : i = xsh
                                    · exact Or.inl hix
                                    · right
                                      have h1 : i ∈ vs' :=
                                        (List.mem_erase_of_ne hix).mpr ((hvs_mem i).mpr (mem_vars.mp hi))
                                      have hc := (hcov1 i).mpr (Or.inl h1)
                                      simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst,
                                        List.mem_append, List.mem_reverse]
                                      exact hc
                                  have hobs7 := st12_obs2_7_shared_var_shrink w.ctx w.isLeft w.isOr w.linNode w.sibling
                                    xsh hv_lin hxsh_f1 hxsh_spec.2 αf hαf_nd hxsh_not_αf hv_cov
                                  rw [← hplug] at hobs7
                                  have hsum_c : (αf.length : ℚ) * c ≤ ((αf.map fun p => φ.freq p.1).sum : ℚ) := by
                                    have haux : ∀ l : List (Fin n × Bool), (∀ i ∈ l.map Prod.fst, c ≤ (φ.freq i : ℚ)) →
                                        (l.length : ℚ) * c ≤ ((l.map fun p => φ.freq p.1).sum : ℚ) := by
                                      intro l; induction l with
                                      | nil => intro _; simp
                                      | cons hd tl iht =>
                                          intro hge; simp only [List.length_cons, List.map_cons, List.sum_cons,
                                            Nat.cast_add, Nat.cast_one]
                                          linarith [hge hd.1 (by simp), iht fun i hi => hge i (by simp [hi])]
                                    exact haux αf fun i hi => hv_freq_ge i ((hvs_mem i).mp (hvs'_sub_vs i (hαf_sub' i
                                      hi)))
                                  have hrm_eq : rem' \ vs1.toFinset = rem \ (αf.map Prod.fst).toFinset := by
                                    rw [hrm1]; congr 1; ext i
                                    simp only [αf, List.map_append, List.map_reverse, zipPath_map_fst,
                                      List.mem_toFinset,
                                      List.mem_append, List.mem_reverse]
                                    have hc := hcov1 i; simp only [List.map_nil, List.not_mem_nil, or_false] at hc
                                    exact hc.symm
                                  have hrv := hrestrict_valid αf (rem' \ vs1.toFinset) hαf_nd
                                    (fun i hi => hvs'_sub_vs i (hαf_sub' i hi)) hrm_eq (by omega)
                                    (by rw [hαf_len]; exact List.length_pos_of_ne_nil hvs'_ne)
                                  rw [hαf_len] at hrv
                                  set s_triv : ℚ := (φ.leafSize : ℚ) * ((m - vs'.length : Nat) : ℚ) / (m : ℚ)
                                  have hL1_le : ((restrictList φ αf).leafSize : ℚ) ≤ s_triv - 1 := by
                                    have h7q : ((restrictList φ αf).leafSize : ℚ) +
                                      ((αf.map fun p => φ.freq p.1).sum : ℚ) + 1 ≤ (φ.leafSize : ℚ) := by
                                      exact_mod_cast hobs7
                                    have hma : ((m - vs'.length : Nat) : ℚ) = (m : ℚ) - (vs'.length : ℚ) :=
                                      Nat.cast_sub hvs'_lt_m.le
                                    rw [hαf_len] at hsum_c; dsimp only [c] at hsum_c
                                    have hcm : (vs'.length : ℚ) * (φ.leafSize : ℚ) ≤
                                        ((αf.map fun p => φ.freq p.1).sum : ℚ) * (m : ℚ) := by
                                      have h := mul_le_mul_of_nonneg_right hsum_c hmpos.le
                                      rwa [mul_assoc, div_mul_cancel₀ _ hmpos.ne'] at h
                                    have h7m := mul_le_mul_of_nonneg_right h7q hmpos.le
                                    have hs_mul : s_triv * (m : ℚ) =
                                        (φ.leafSize : ℚ) * (m : ℚ) - (vs'.length : ℚ) * (φ.leafSize : ℚ) := by
                                      dsimp only [s_triv]; rw [hma, div_mul_cancel₀ _ hmpos.ne']; ring
                                    have hgm : (((restrictList φ αf).leafSize : ℚ) + 1) * (m : ℚ) ≤
                                        s_triv * (m : ℚ) := by
                                      have hexp : (((restrictList φ αf).leafSize : ℚ) +
                                          ((αf.map fun p => φ.freq p.1).sum : ℚ) + 1) * (m : ℚ) =
                                          (((restrictList φ αf).leafSize : ℚ) + 1) * (m : ℚ) +
                                          ((αf.map fun p => φ.freq p.1).sum : ℚ) * (m : ℚ) := by ring
                                      linarith
                                    linarith [le_of_mul_le_mul_right hgm hmpos]
                                  have hrem'_card_ge : 2 ≤ rem'.card ∧ m - vs'.length ≤ rem'.card - 1 := by
                                    have hsub_f : vs1.toFinset ⊆ rem' :=
                                      fun i hi => hsub1 i (List.mem_toFinset.mp hi)
                                    have hc1 := Finset.card_sdiff_add_card_eq_card hsub_f
                                    rw [List.toFinset_card_of_nodup hnd1] at hc1
                                    have hc2 : (rem' \ vs1.toFinset).card = m - vs'.length := by
                                      rw [hrm1]
                                      have hsub_v : vs'.toFinset ⊆ rem :=
                                        fun i hi => hvs'_sub i (List.mem_toFinset.mp hi)
                                      have hc_v := Finset.card_sdiff_add_card_eq_card hsub_v
                                      rw [List.toFinset_card_of_nodup hvs'_nd] at hc_v; omega
                                    have hpos_vs1 : 1 ≤ vs1.length := List.length_pos_of_ne_nil hne1
                                    omega
                                  let K : Nat := 8 * c0 ^ 2
                                  have hc0_sq : c0 ≤ c0 ^ 2 := by
                                    rw [sq]; exact Nat.le_mul_of_pos_right c0 (by omega)
                                  have hK1 : 1 ≤ K := by dsimp only [K]; omega
                                  have hc0_K : c0 ≤ K := by dsimp only [K]; omega
                                  have hs_ub : s_triv ≤ (K : ℚ) * ((rem'.card - 1 : Nat) : ℚ) := by
                                    have h1 : s_triv ≤ (c0 : ℚ) * ((m - vs'.length : Nat) : ℚ) := by
                                      dsimp only [s_triv]
                                      calc (φ.leafSize : ℚ) * ((m - vs'.length : Nat) : ℚ) / (m : ℚ)
                                          ≤ ((c0 : ℚ) * (m : ℚ)) * ((m - vs'.length : Nat) : ℚ) / (m : ℚ) :=
                                            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcap
                                              (Nat.cast_nonneg _)) hmpos.le
                                        _ = (c0 : ℚ) * ((m - vs'.length : Nat) : ℚ) := by field_simp [hmpos.ne']
                                    exact h1.trans (mul_le_mul (Nat.cast_le.mpr hc0_K)
                                      (Nat.cast_le.mpr hrem'_card_ge.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                                  have hextra := @st12_extra_leaf_shrink_pow
                                    ((restrictList φ αf).leafSize : ℚ) s_triv rem'.card K
                                    (Nat.cast_nonneg _) hL1_le hs_ub hrem'_card_ge.1 hK1
                                  rw [Nat.zero_add]
                                  exact (pow_le_pow_left₀ hrv.1.amortNonneg hrv.2.2.2.2.1 K).trans hextra

/-- `ValidCompTree c0 (buildCompTree φ)` for every `φ` with `L(φ) ≤ c0 * n`. -/
theorem valid_buildCompTree {n c0 : Nat} (hc0 : 1 ≤ c0) (φ : STForm n)
    (hcap : (φ.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ)) :
    ValidCompTree c0 (buildCompTree φ) ∧ (buildCompTree φ).rem = Finset.univ ∧
    (∀ x, (buildCompTree φ).form.eval x = φ.eval x) ∧
    (buildCompTree φ).form.nodeCount ≤ φ.nodeCount ∧
    (buildCompTree φ).amort ≤ (φ.leafSize : ℚ) := by
  obtain ⟨hirr, hev, _, hls, hnc⟩ := simplify_spec φ
  have hcap' : ((simplify φ).leafSize : ℚ) ≤ (c0 : ℚ) * ((Finset.univ : Finset (Fin n)).card : ℚ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_le.mpr hls).trans hcap
  have hv := valid_buildCompTreeFuel hc0 n (simplify φ) Finset.univ (by simp) hirr (Finset.subset_univ _) hcap'
  have hroot := buildCompTreeFuel_root n (simplify φ) Finset.univ
  exact ⟨hv, hroot.1,
    fun x => by
      change (buildCompTreeFuel n (simplify φ) Finset.univ).form.eval x = _
      rw [hroot.2.1]; exact hev x,
    by
      change (buildCompTreeFuel n (simplify φ) Finset.univ).form.nodeCount ≤ _
      rw [hroot.2.1]; exact hnc,
    hroot.2.2.trans (Nat.cast_le.mpr hls)⟩

/-- Soundness and completeness of `evalFormula` for arbitrary `STForm n`. -/
theorem st12_evalFormula_sound_complete {n : Nat} (φ : STForm n) :
    (∀ x, evalFormula φ = some x → φ.eval x = true) ∧
    ((∃ x, φ.eval x = true) → (evalFormula φ).isSome = true) := by
  let c0 := max 1 φ.leafSize
  have hcap : (φ.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ) := by
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : φ.leafSize = 0 := by rw [← sum_freq_eq_leafSize]; simp
      simp [h0]
    · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have h2 : φ.leafSize ≤ c0 := le_max_right 1 _
      exact_mod_cast (h2.trans (Nat.le_mul_of_pos_right c0 h1))
  obtain ⟨hv, _, hev, _, _⟩ := valid_buildCompTree (le_max_left 1 φ.leafSize) φ hcap
  exact ⟨fun x hx => by rw [← hev x]; exact hv.evalSound x hx,
    fun ⟨x, hx⟩ => hv.evalComplete ⟨x, by rw [hev x]; exact hx⟩⟩

/-! ## Section 3: `Lemmas 3.3–3.6`, Deterministic `Theorem 1.1`, & Deep-Leaf Tail Bound -/

private theorem followPadded_trivial_shrink {n c0 : Nat} :
    ∀ {d m_rem : Nat} {t : CompTree n},
      ValidCompTree c0 t → d < m_rem → (t.rem.card = m_rem ∨ t.amort = 0) →
      ∀ π : Fin d → Bool,
        ValidCompTree c0 (t.followPadded π) ∧
        ((t.followPadded π).rem.card = m_rem - d ∨ (t.followPadded π).amort = 0) ∧
        (t.followPadded π).amort ≤ t.amort * ((m_rem - d : Nat) : ℚ) / (m_rem : ℚ) := by
  intro d; induction d with
  | zero =>
      intro m_rem t hv hlt hrm π
      have hmpos : (m_rem : ℚ) ≠ 0 := by exact_mod_cast (show m_rem ≠ 0 by omega)
      exact ⟨hv, by simpa [CompTree.followPadded] using hrm,
        by simp [CompTree.followPadded, mul_div_cancel_right₀ _ hmpos]⟩
  | succ d ih =>
      intro m_rem t hv hlt hrm π
      have hstep : ValidCompTree c0 (t.stepPadded (π ⟨0, Nat.zero_lt_succ _⟩)) ∧
          ((t.stepPadded (π ⟨0, Nat.zero_lt_succ _⟩)).rem.card = m_rem - 1 ∨
            (t.stepPadded (π ⟨0, Nat.zero_lt_succ _⟩)).amort = 0) ∧
          (t.stepPadded (π ⟨0, Nat.zero_lt_succ _⟩)).amort ≤
            t.amort * ((m_rem - 1 : Nat) : ℚ) / (m_rem : ℚ) := by
        cases t with
        | leaf lbl ψ s A =>
            have hpad : ValidCompTree c0 (.leaf (n := n) .base (.const false) 0 ∅) :=
              valid_leaf (n := n) .base (.const false) ∅ (by simp [vars, freq]) (Or.inl ⟨rfl, by simp⟩)
            have hs0 : s = 0 := hv.nodeSpec
            exact ⟨hpad, Or.inr rfl, by simp [CompTree.stepPadded, CompTree.amort, hs0]⟩
        | branch lbl ψ s A v l r =>
            obtain ⟨hvA, hrl, hrr, _, haml, hamr, hvl, hvr⟩ := hv.nodeSpec
            have hcard_e : (A.erase v).card = A.card - 1 := Finset.card_erase_of_mem hvA
            rcases hrm with hcard | hs0
            · dsimp only [CompTree.rem] at hcard
              cases hb : π ⟨0, Nat.zero_lt_succ _⟩
              · dsimp only [CompTree.stepPadded]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨hvl, Or.inl (by rw [hrl, hcard_e, hcard]), by rw [hcard] at haml; exact haml⟩
              · dsimp only [CompTree.stepPadded]; simp only [↓reduceIte]
                exact ⟨hvr, Or.inl (by rw [hrr, hcard_e, hcard]), by rw [hcard] at hamr; exact hamr⟩
            · dsimp only [CompTree.amort] at hs0
              have hl0 : l.amort = 0 := le_antisymm (by simpa [hs0] using haml) hvl.amortNonneg
              have hr0 : r.amort = 0 := le_antisymm (by simpa [hs0] using hamr) hvr.amortNonneg
              cases hb : π ⟨0, Nat.zero_lt_succ _⟩
              · dsimp only [CompTree.stepPadded]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨hvl, Or.inr hl0, by rw [hl0]; dsimp only [CompTree.amort]; simp [hs0]⟩
              · dsimp only [CompTree.stepPadded]; simp only [↓reduceIte]
                exact ⟨hvr, Or.inr hr0, by rw [hr0]; dsimp only [CompTree.amort]; simp [hs0]⟩
      obtain ⟨hvs, hrms, hams⟩ := hstep
      obtain ⟨hvf, hrmf, hamf⟩ := ih hvs (by omega) hrms (fun i => π i.succ)
      have hm1pos : (0 : ℚ) < ((m_rem - 1 : Nat) : ℚ) := by
        have h1 : 1 ≤ m_rem - 1 := by omega
        positivity
      have hmpos : (0 : ℚ) < (m_rem : ℚ) := by exact_mod_cast (show 0 < m_rem by omega)
      refine ⟨hvf, ?_, ?_⟩
      · dsimp only [CompTree.followPadded]
        rw [Nat.sub_sub, add_comm 1 d] at hrmf; exact hrmf
      dsimp only [CompTree.followPadded]
      calc (t.stepPadded _ |>.followPadded _).amort
          ≤ (t.stepPadded _).amort * ((m_rem - 1 - d : Nat) : ℚ) / ((m_rem - 1 : Nat) : ℚ) := hamf
        _ ≤ (t.amort * ((m_rem - 1 : Nat) : ℚ) / (m_rem : ℚ)) *
              ((m_rem - 1 - d : Nat) : ℚ) / ((m_rem - 1 : Nat) : ℚ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hams (Nat.cast_nonneg _)) hm1pos.le
        _ = t.amort * ((m_rem - (d + 1) : Nat) : ℚ) / (m_rem : ℚ) := by
            rw [Nat.sub_sub, add_comm 1 d]; field_simp [hm1pos.ne', hmpos.ne']

/-- **Lemma 3.3 (`st12_lemma3_3_beta_step_shrink`, `[ST12-E5b]`):**
At EVERY valid node `t` (including mid-block `3a'`/`3b'` nodes) with `β = 8 * c0 < m_rem`, there
is an exact `2 ^ (β - 1)`-sized good subset `G ⊆ (Fin β → Bool)` giving `(1 - 1 / m_rem)` extra
`K`-th power shrinkage (`K = 8 * c0 ^ 2`) on `G`, and trivial `(m_rem - β) / m_rem` shrinkage on all `2 ^ β` paths. -/
theorem st12_lemma3_3_beta_step_shrink {n c0 m_rem : Nat} (hc0 : 1 ≤ c0) {t : CompTree n}
    (hv : ValidCompTree c0 t) (hm : 8 * c0 < m_rem) (hrm : t.rem.card = m_rem ∨ t.amort = 0) :
    let β := 8 * c0
    let K := 8 * c0 ^ 2
    ∃ G : Finset (Fin β → Bool), G.card = 2 ^ (β - 1) ∧
      ∀ π : Fin β → Bool,
        let q := t.followPadded π
        ValidCompTree c0 q ∧ (q.rem.card = m_rem - β ∨ q.amort = 0) ∧
        q.amort ^ K ≤ (t.amort * ((m_rem - β : Nat) : ℚ) / (m_rem : ℚ)) ^ K ∧
        (π ∈ G → q.amort ^ K ≤ (t.amort * ((m_rem - β : Nat) : ℚ) / (m_rem : ℚ)) ^ K * (1 - 1 / (m_rem : ℚ))) := by
  intro β K
  have hβpos : 0 < β := by omega
  have hKpos : 1 ≤ K := by dsimp only [K]; nlinarith
  have hhalf_card : (Finset.univ.filter fun π : Fin β → Bool => π ⟨0, hβpos⟩ = false).card = 2 ^ (β - 1) := by
    have hbij : (Finset.univ.filter fun π : Fin β → Bool => π ⟨0, hβpos⟩ = false).card =
        Fintype.card (Fin (β - 1) → Bool) := by
      refine Finset.card_bij (fun π _ (i : Fin (β - 1)) => π ⟨i.val + 1, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb heq; funext i; by_cases hi0 : i.val = 0
        · have hi : i = ⟨0, hβpos⟩ := Fin.ext hi0; rw [hi, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
        · have h := congrFun heq ⟨i.val - 1, by omega⟩
          simpa only [Nat.sub_add_cancel (show 1 ≤ i.val by omega)] using h
      · intro g _; refine ⟨fun i => if h : i.val = 0 then false else g ⟨i.val - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by funext i; simp⟩
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  by_cases ht0 : t.amort = 0
  · refine ⟨Finset.univ.filter fun π => π ⟨0, hβpos⟩ = false, hhalf_card, fun π => ?_⟩
    obtain ⟨hvf, hrmf, hamf⟩ := followPadded_trivial_shrink hv hm hrm π
    have hq0 : (t.followPadded π).amort = 0 := le_antisymm (by simpa [ht0] using hamf) hvf.amortNonneg
    refine ⟨hvf, hrmf, by simp [hq0, ht0, zero_pow (Nat.pos_iff_ne_zero.mp hKpos)],
      fun _ => by simp [hq0, ht0, zero_pow (Nat.pos_iff_ne_zero.mp hKpos)]⟩
  · have hshrink := hv.shrinkStep.resolve_left ht0
    rcases hshrink with ⟨r, H, hr1, hrβ, hr_lt, hHcard, hHall, hHwin⟩
    have hrm_eq : t.rem.card = m_rem := hrm.resolve_right ht0
    let G : Finset (Fin β → Bool) := Finset.univ.filter fun π => (fun i : Fin r => π ⟨i.val, by omega⟩) ∈ H
    have hGcard : G.card = 2 ^ (β - 1) := by
      have hbij : G.card = (H ×ˢ (Finset.univ : Finset (Fin (β - r) → Bool))).card := by
        refine Finset.card_bij
          (fun π _ => (fun i : Fin r => π ⟨i.val, by omega⟩, fun j : Fin (β - r) => π ⟨r + j.val, by omega⟩))
          (fun π hπ => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hπ).2, Finset.mem_univ _⟩) ?_ ?_
        · intro a _ b _ heq; funext i; by_cases hir : i.val < r
          · exact congrFun (congrArg Prod.fst heq) ⟨i.val, hir⟩
          · have h := congrFun (congrArg Prod.snd heq) ⟨i.val - r, by omega⟩
            simpa only [Nat.add_sub_of_le (show r ≤ i.val by omega)] using h
        · intro p hp
          refine ⟨fun i => if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - r, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have heq : (fun i : Fin r => if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - r,
                by omega⟩) = p.1 := by
                funext i; simp [i.isLt]
              rw [heq]; exact (Finset.mem_product.mp hp).1⟩, by
            ext i
            · simp [i.isLt]
            · simp [show ¬ r + i.val < r by omega]⟩
      rw [hbij, Finset.card_product, hHcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← pow_add, show r - 1 + (β - r) = β - 1 by omega]
    refine ⟨G, hGcard, fun π => ?_⟩
    obtain ⟨hvf, hrmf, hamf⟩ := followPadded_trivial_shrink hv hm hrm π
    refine ⟨hvf, hrmf, pow_le_pow_left₀ hvf.amortNonneg hamf K, fun hπG => ?_⟩
    let π1 : Fin r → Bool := fun i => π ⟨i.val, by omega⟩
    let π2 : Fin (β - r) → Bool := fun j => π ⟨r + j.val, by omega⟩
    have hsplit : t.followPadded π = (t.followPadded π1).followPadded π2 := by
      have hcast : r + (β - r) = β := Nat.add_sub_of_le hrβ
      let π' : Fin (r + (β - r)) → Bool := fun i => π ⟨i.val, by omega⟩
      have h1 : t.followPadded π = t.followPadded π' := by
        have haux : ∀ (a b : Nat) (hab : a = b) (f : Fin a → Bool) (g : Fin b → Bool),
            (∀ i : Fin a, f i = g ⟨i.val, hab ▸ i.isLt⟩) → t.followPadded f = t.followPadded g := by
          intro a b hab; subst hab; intro f g hfg; congr 1; funext i; exact hfg i
        exact haux β (r + (β - r)) hcast.symm π π' fun _ => rfl
      rw [h1, CompTree.followPadded_append]
    obtain ⟨hvw, hrmw, _⟩ := followPadded_trivial_shrink hv (by omega) hrm π1
    obtain ⟨_, _, ham2⟩ := followPadded_trivial_shrink hvw (by omega) hrmw π2
    have hwin := hHwin π1 (Finset.mem_filter.mp hπG).2
    rw [hrm_eq] at hwin
    have hmr_pos : (0 : ℚ) < ((m_rem - r : Nat) : ℚ) := by
      have h1 : 1 ≤ m_rem - r := by omega
      positivity
    have hm_pos : (0 : ℚ) < (m_rem : ℚ) := by exact_mod_cast (show 0 < m_rem by omega)
    have hratio_eq : (t.amort * ((m_rem - r : Nat) : ℚ) / (m_rem : ℚ)) *
        (((m_rem - r - (β - r) : Nat) : ℚ) / ((m_rem - r : Nat) : ℚ)) =
        t.amort * ((m_rem - β : Nat) : ℚ) / (m_rem : ℚ) := by
      rw [show m_rem - r - (β - r) = m_rem - β by omega]; field_simp [hmr_pos.ne', hm_pos.ne']
    rw [hsplit]
    calc ((t.followPadded π1).followPadded π2).amort ^ K
        ≤ ((t.followPadded π1).amort * (((m_rem - r - (β - r) : Nat) : ℚ) / ((m_rem - r : Nat) : ℚ))) ^ K := by
          rw [mul_div_assoc']; exact pow_le_pow_left₀ (hsplit ▸ hvf.amortNonneg) ham2 K
      _ = (t.followPadded π1).amort ^ K * (((m_rem - r - (β - r) : Nat) : ℚ) / ((m_rem - r : Nat) : ℚ)) ^ K :=
        mul_pow _ _ K
      _ ≤ ((t.amort * ((m_rem - r : Nat) : ℚ) / (m_rem : ℚ)) ^ K * (1 - 1 / (m_rem : ℚ))) *
            (((m_rem - r - (β - r) : Nat) : ℚ) / ((m_rem - r : Nat) : ℚ)) ^ K :=
          mul_le_mul_of_nonneg_right hwin (by positivity)
      _ = ((t.amort * ((m_rem - r : Nat) : ℚ) / (m_rem : ℚ)) *
            (((m_rem - r - (β - r) : Nat) : ℚ) / ((m_rem - r : Nat) : ℚ))) ^ K * (1 - 1 / (m_rem : ℚ)) := by
          rw [mul_pow]; ring
      _ = (t.amort * ((m_rem - β : Nat) : ℚ) / (m_rem : ℚ)) ^ K * (1 - 1 / (m_rem : ℚ)) := by rw [hratio_eq]

open Classical in
/-- Selected exact `2 ^ (8 c0 - 1)`-sized good chunk set at node `t` (`Lemma 3.3`). -/
noncomputable def goodChunkSet {n : Nat} (c0 : Nat) (hc0 : 1 ≤ c0) (m_rem : Nat)
    (t : CompTree n) : Finset (Fin (8 * c0) → Bool) :=
  if h : ValidCompTree c0 t ∧ 8 * c0 < m_rem ∧ (t.rem.card = m_rem ∨ t.amort = 0) then
    Classical.choose (st12_lemma3_3_beta_step_shrink hc0 h.1 h.2.1 h.2.2)
  else
    Finset.univ.filter fun π : Fin (8 * c0) → Bool => π ⟨0, by omega⟩ = false

private theorem goodChunkSet_card {n : Nat} (c0 : Nat) (hc0 : 1 ≤ c0) (m_rem : Nat) (t : CompTree n) :
    (goodChunkSet c0 hc0 m_rem t).card = 2 ^ (8 * c0 - 1) := by
  classical
  dsimp only [goodChunkSet]; split_ifs with h
  · exact (Classical.choose_spec (st12_lemma3_3_beta_step_shrink hc0 h.1 h.2.1 h.2.2)).1
  · have hβpos : 0 < 8 * c0 := by omega
    have hbij : (Finset.univ.filter fun π : Fin (8 * c0) → Bool => π ⟨0, hβpos⟩ = false).card =
        (Finset.univ : Finset (Fin (8 * c0 - 1) → Bool)).card := by
      refine Finset.card_bij (fun π _ (i : Fin (8 * c0 - 1)) => π ⟨i.val + 1,
        by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb heq; funext i; by_cases hi0 : i.val = 0
        · have hi : i = ⟨0, hβpos⟩ := Fin.ext hi0; rw [hi, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
        · have h' := congrFun heq ⟨i.val - 1, by omega⟩
          simpa only [Nat.sub_add_cancel (show 1 ≤ i.val by omega)] using h'
      · intro g _; refine ⟨fun i => if h : i.val = 0 then false else g ⟨i.val - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by funext i; simp⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

open Classical in
/-- Adaptive chunk-indicator vector `X(W) = (X_0(W), ..., X_{M-1}(W))` (`Lemma 3.4`). -/
noncomputable def chunkIndicator {n : Nat} (c0 : Nat) (hc0 : 1 ≤ c0) :
    ∀ {M : Nat}, Nat → CompTree n → (Fin M → Fin (8 * c0) → Bool) → (Fin M → Bool)
  | 0, _, _, _ => fun i => Fin.elim0 i
  | _ + 1, m_rem, t, W =>
      let c := W ⟨0, Nat.zero_lt_succ _⟩
      let b0 := decide (c ∈ goodChunkSet c0 hc0 m_rem t)
      let rest := chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c) (fun i => W i.succ)
      Fin.cons b0 rest

/-- **Lemma 3.4 (`st12_lemma3_4_uniform_indep`):**
Exact uniform independence of `X_0, ..., X_{M-1}`: EVERY realization `a : Fin M → Bool` is hit by
EXACTLY `(2 ^ (8 c0 - 1)) ^ M` depth-`(8 c0 * M)` paths `W`. -/
theorem st12_lemma3_4_uniform_indep {n : Nat} (c0 : Nat) (hc0 : 1 ≤ c0) :
    ∀ {M : Nat} (m_rem : Nat) (t : CompTree n) (a : Fin M → Bool),
      (Finset.univ.filter fun W : Fin M → Fin (8 * c0) → Bool =>
        chunkIndicator c0 hc0 m_rem t W = a).card = (2 ^ (8 * c0 - 1)) ^ M := by
  classical
  intro M; induction M with
  | zero =>
      intro m_rem t a
      have heq : (Finset.univ.filter fun W : Fin 0 → Fin (8 * c0) → Bool =>
          chunkIndicator c0 hc0 m_rem t W = a) = Finset.univ := by
        ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        funext i; exact Fin.elim0 i
      rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp
  | succ M ih =>
      intro m_rem t a
      let a0 := a ⟨0, Nat.zero_lt_succ _⟩
      let atail : Fin M → Bool := fun i => a i.succ
      let G := goodChunkSet c0 hc0 m_rem t
      let S0 := Finset.univ.filter fun c : Fin (8 * c0) → Bool => decide (c ∈ G) = a0
      have hS0 : S0.card = 2 ^ (8 * c0 - 1) := by
        have hG := goodChunkSet_card c0 hc0 m_rem t
        cases ha0 : a0
        · have hcompl : S0.card + G.card = 2 ^ (8 * c0) := by
            have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (8 * c0) → Bool)))
              (p := fun c => c ∈ G)
            have hGeq : (Finset.univ.filter fun c => c ∈ G) = G := by ext c; simp
            have hSeq : (Finset.univ.filter fun c => ¬ c ∈ G) = S0 := by
              ext c; simp [S0, ha0]
            rw [hGeq, hSeq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
            omega
          have hpow : 2 ^ (8 * c0) = 2 * 2 ^ (8 * c0 - 1) := by
            conv_lhs => rw [show 8 * c0 = (8 * c0 - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow, hG] at hcompl; omega
        · have hSeq : S0 = G := by ext c; simp [S0, ha0]
          rw [hSeq, hG]
      let eqv : (Fin (M + 1) → Fin (8 * c0) → Bool) ≃
          (Fin (8 * c0) → Bool) × (Fin M → Fin (8 * c0) → Bool) :=
        { toFun := fun W => (W ⟨0, Nat.zero_lt_succ _⟩, fun i => W i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun W => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => by ext <;> rfl }
      have hsigma : (Finset.univ.filter fun W : Fin (M + 1) → Fin (8 * c0) → Bool =>
            chunkIndicator c0 hc0 m_rem t W = a).card =
          ∑ c ∈ S0, (Finset.univ.filter fun W' : Fin M → Fin (8 * c0) → Bool =>
            chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c) W' = atail).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun W _ => ⟨W ⟨0, Nat.zero_lt_succ _⟩, fun i => W i.succ⟩) ?_ ?_ ?_
        · intro W hW
          have heq := (Finset.mem_filter.mp hW).2
          have h0 : decide (W ⟨0, Nat.zero_lt_succ _⟩ ∈ G) = a0 := by
            have hz := congrFun heq ⟨0, Nat.zero_lt_succ _⟩
            simpa [chunkIndicator, G, a0, Fin.cons_zero] using hz
          have ht : chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded (W ⟨0, Nat.zero_lt_succ _⟩))
              (fun i => W i.succ) = atail := by
            funext i; simpa [chunkIndicator, atail, Fin.cons_succ] using congrFun heq i.succ
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
        · intro W1 _ W2 _ h
          rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2⟩
          rw [heq_eq_eq] at h2
          exact eqv.injective (Prod.ext h1 h2)
        · intro p hp; obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
          refine ⟨Fin.cons p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          funext i; refine Fin.cases ?_ (fun j => ?_) i
          · simpa [chunkIndicator, G, a0, Fin.cons_zero] using (Finset.mem_filter.mp hp1).2
          · simpa [chunkIndicator, atail, Fin.cons_succ] using congrFun (Finset.mem_filter.mp hp2).2 j
      rw [hsigma]
      have hconst : ∀ c ∈ S0, (Finset.univ.filter fun W' : Fin M → Fin (8 * c0) → Bool =>
          chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c) W' = atail).card = (2 ^ (8 * c0 - 1)) ^ M :=
        fun c _ => ih (m_rem - 8 * c0) (t.followPadded c) atail
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hS0, pow_succ, mul_comm]

/-- **Lemma 3.5 (`st12_lemma3_5_depth_d_shrink`):**
Exact depth-`D = β * M` `K`-th-power amortized shrinkage bound along EVERY path `W`. -/
theorem st12_lemma3_5_depth_d_shrink {n : Nat} (c0 : Nat) (hc0 : 1 ≤ c0) :
    ∀ {M m_rem : Nat} {t : CompTree n},
      ValidCompTree c0 t → 8 * c0 * M < m_rem → (t.rem.card = m_rem ∨ t.amort = 0) →
      ∀ W : Fin M → Fin (8 * c0) → Bool,
        ValidCompTree c0 (t.followChunks W) ∧
        ((t.followChunks W).rem.card = m_rem - 8 * c0 * M ∨ (t.followChunks W).amort = 0) ∧
        (t.followChunks W).amort ^ (8 * c0 ^ 2) ≤
          (t.amort * ((m_rem - 8 * c0 * M : Nat) : ℚ) / (m_rem : ℚ)) ^ (8 * c0 ^ 2) *
            ∏ i : Fin M, (1 - 1 / ((m_rem - 8 * c0 * i.val : Nat) : ℚ)) ^
              (if chunkIndicator c0 hc0 m_rem t W i then 1 else 0) := by
  classical
  intro M; induction M with
  | zero =>
      intro m_rem t hv hlt hrm W
      have hmpos : (m_rem : ℚ) ≠ 0 := by exact_mod_cast (show m_rem ≠ 0 by omega)
      exact ⟨hv, by simpa [CompTree.followChunks] using hrm,
        by simp [CompTree.followChunks, mul_div_cancel_right₀ _ hmpos]⟩
  | succ M ih =>
      intro m_rem t hv hlt hrm W
      let K := 8 * c0 ^ 2
      have hmul_β : 8 * c0 * (M + 1) = 8 * c0 + 8 * c0 * M := by ring
      have hβlt : 8 * c0 < m_rem := by omega
      have hgood_spec : ∀ π : Fin (8 * c0) → Bool,
          let q := t.followPadded π
          ValidCompTree c0 q ∧ (q.rem.card = m_rem - 8 * c0 ∨ q.amort = 0) ∧
          q.amort ^ K ≤ (t.amort * ((m_rem - 8 * c0 : Nat) : ℚ) / (m_rem : ℚ)) ^ K ∧
          (π ∈ goodChunkSet c0 hc0 m_rem t →
            q.amort ^ K ≤ (t.amort * ((m_rem - 8 * c0 : Nat) : ℚ) / (m_rem : ℚ)) ^ K * (1 - 1 / (m_rem : ℚ))) := by
        intro π; have hcond : ValidCompTree c0 t ∧ 8 * c0 < m_rem ∧ (t.rem.card = m_rem ∨ t.amort = 0) :=
          ⟨hv, hβlt, hrm⟩
        dsimp only [goodChunkSet]; simp only [hcond, ↓reduceDIte]
        exact (Classical.choose_spec (st12_lemma3_3_beta_step_shrink hc0 hv hβlt hrm)).2 π
      let c0w := W ⟨0, Nat.zero_lt_succ _⟩
      let Wtail : Fin M → Fin (8 * c0) → Bool := fun i => W i.succ
      obtain ⟨hv1, hrm1, htriv1, hwin1⟩ := hgood_spec c0w
      obtain ⟨hvF, hrmF, hih⟩ := ih hv1 (by omega) hrm1 Wtail
      have hsub_eq : m_rem - 8 * c0 - 8 * c0 * M = m_rem - 8 * c0 * (M + 1) := by rw [hmul_β, Nat.sub_sub]
      refine ⟨hvF, by dsimp only [CompTree.followChunks]; simpa only [hsub_eq] using hrmF, ?_⟩
      have hstep0 : (t.followPadded c0w).amort ^ K ≤
          (t.amort * ((m_rem - 8 * c0 : Nat) : ℚ) / (m_rem : ℚ)) ^ K *
            (1 - 1 / (m_rem : ℚ)) ^ (if chunkIndicator c0 hc0 m_rem t W ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) := by
        have hb0 : chunkIndicator c0 hc0 m_rem t W ⟨0, Nat.zero_lt_succ _⟩ =
            decide (c0w ∈ goodChunkSet c0 hc0 m_rem t) := by
          simp [chunkIndicator, c0w, Fin.cons_zero]
        rw [hb0]; by_cases hmem : c0w ∈ goodChunkSet c0 hc0 m_rem t
        · simp only [hmem, decide_true, ↓reduceIte, pow_one]; exact hwin1 hmem
        · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]; exact htriv1
      have hprod_split : ∏ i : Fin (M + 1), (1 - 1 / ((m_rem - 8 * c0 * i.val : Nat) : ℚ)) ^
            (if chunkIndicator c0 hc0 m_rem t W i then 1 else 0) =
          (1 - 1 / (m_rem : ℚ)) ^ (if chunkIndicator c0 hc0 m_rem t W ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) *
          ∏ i : Fin M, (1 - 1 / ((m_rem - 8 * c0 - 8 * c0 * i.val : Nat) : ℚ)) ^
            (if chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c0w) Wtail i then 1 else 0) := by
        rw [Fin.prod_univ_succ]; congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hsubi : m_rem - 8 * c0 * (i.val + 1) = m_rem - 8 * c0 - 8 * c0 * i.val := by
          rw [mul_add, mul_one, Nat.sub_sub, add_comm]
        rw [Fin.val_succ, hsubi]; simp only [chunkIndicator, c0w, Wtail, Fin.cons_succ]
      have hprod_nn : 0 ≤ ∏ i : Fin M, (1 - 1 / ((m_rem - 8 * c0 - 8 * c0 * i.val : Nat) : ℚ)) ^
          (if chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c0w) Wtail i then 1 else 0) :=
        Finset.prod_nonneg fun i _ => by
          have hiM : 8 * c0 * i.val < 8 * c0 * M := Nat.mul_lt_mul_of_pos_left i.isLt (by omega)
          have h1 : 1 ≤ m_rem - 8 * c0 - 8 * c0 * i.val := by omega
          have hpos : (0 : ℚ) < ((m_rem - 8 * c0 - 8 * c0 * i.val : Nat) : ℚ) := by positivity
          have hd : 1 / ((m_rem - 8 * c0 - 8 * c0 * i.val : Nat) : ℚ) ≤ 1 := by
            rw [div_le_one hpos]; exact_mod_cast h1
          cases chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c0w) Wtail i with
          | false => simp
          | true => simp only [↓reduceIte, pow_one]; linarith
      have hmβ_pos : (0 : ℚ) < ((m_rem - 8 * c0 : Nat) : ℚ) := by
        have h1 : 1 ≤ m_rem - 8 * c0 := by omega
        positivity
      have hm_pos : (0 : ℚ) < (m_rem : ℚ) := by exact_mod_cast (show 0 < m_rem by omega)
      have hcancel : (t.amort * ((m_rem - 8 * c0 : Nat) : ℚ) / (m_rem : ℚ)) *
          (((m_rem - 8 * c0 - 8 * c0 * M : Nat) : ℚ) / ((m_rem - 8 * c0 : Nat) : ℚ)) =
          t.amort * ((m_rem - 8 * c0 * (M + 1) : Nat) : ℚ) / (m_rem : ℚ) := by
        rw [hsub_eq]; field_simp [hmβ_pos.ne', hm_pos.ne']
      dsimp only [CompTree.followChunks]
      rw [hprod_split]
      calc ((t.followPadded c0w).followChunks Wtail).amort ^ K
          ≤ ((t.followPadded c0w).amort * (((m_rem - 8 * c0 - 8 * c0 * M : Nat) : ℚ) / ((m_rem - 8 *
            c0 : Nat) : ℚ))) ^ K *
              ∏ i : Fin M, (1 - 1 / ((m_rem - 8 * c0 - 8 * c0 * i.val : Nat) : ℚ)) ^
                (if chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c0w) Wtail i then 1 else 0) := by
            rw [mul_div_assoc']; exact hih
        _ = (t.followPadded c0w).amort ^ K *
              (((m_rem - 8 * c0 - 8 * c0 * M : Nat) : ℚ) / ((m_rem - 8 * c0 : Nat) : ℚ)) ^ K *
              ∏ i : Fin M, (1 - 1 / ((m_rem - 8 * c0 - 8 * c0 * i.val : Nat) : ℚ)) ^
                (if chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c0w) Wtail i then 1 else 0) := by
            rw [mul_pow]
        _ ≤ ((t.amort * ((m_rem - 8 * c0 : Nat) : ℚ) / (m_rem : ℚ)) ^ K *
              (1 - 1 / (m_rem : ℚ)) ^ (if chunkIndicator c0 hc0 m_rem t W ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0)) *
              (((m_rem - 8 * c0 - 8 * c0 * M : Nat) : ℚ) / ((m_rem - 8 * c0 : Nat) : ℚ)) ^ K *
              ∏ i : Fin M, (1 - 1 / ((m_rem - 8 * c0 - 8 * c0 * i.val : Nat) : ℚ)) ^
                (if chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c0w) Wtail i then 1 else 0) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep0 (by positivity)) hprod_nn
        _ = ((t.amort * ((m_rem - 8 * c0 : Nat) : ℚ) / (m_rem : ℚ)) *
              (((m_rem - 8 * c0 - 8 * c0 * M : Nat) : ℚ) / ((m_rem - 8 * c0 : Nat) : ℚ))) ^ K *
              ((1 - 1 / (m_rem : ℚ)) ^ (if chunkIndicator c0 hc0 m_rem t W ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) *
                ∏ i : Fin M, (1 - 1 / ((m_rem - 8 * c0 - 8 * c0 * i.val : Nat) : ℚ)) ^
                  (if chunkIndicator c0 hc0 (m_rem - 8 * c0) (t.followPadded c0w) Wtail i then 1 else 0)) := by
            rw [mul_pow]; ring
        _ = _ := by rw [hcancel]

/-- **Repaired `Lemma 3.6` (`st12_lemma3_6_good_depth_d`, `[ST12-E5]`):**
With repaired `δ = 1 / (2 c0)` and `α = st12Alpha c0`, the number of depth-`D` padded paths `W`
with `¬ (4 * L̃(q_W) < 3 * (n - D))` satisfies `badD.card * 2 ^ (B / 18) ≤ J * 2 ^ D`. -/
theorem st12_lemma3_6_good_depth_d {n c0 : Nat} (hc0 : 1 ≤ c0) {t : CompTree n}
    (hv : ValidCompTree c0 t) (hrem : t.rem.card = n)
    (hn : 3 * ((8 * c0 : Nat) : ℚ) ≤ st12Alpha c0 * (n : ℚ)) :
    let β := 8 * c0
    let α := st12Alpha c0
    let M := st12Steps α β n
    let D := st12Depth α β n
    let B := st12BlockSize α β n
    let J := st12NumBlocks α β n
    (Finset.univ.filter fun W : Fin M → Fin β → Bool =>
      ¬ (4 * (t.followChunks W).amort < 3 * ((n - D : Nat) : ℚ))).card * 2 ^ (B / 18) ≤ J * 2 ^ D := by
  classical
  intro β α M D B J
  have hc0_pos : (0 : ℚ) < (c0 : ℚ) := by positivity
  have hδ0 : 0 < st12Delta c0 := by dsimp only [st12Delta]; positivity
  have hδ2 : st12Delta c0 ≤ 1 / 2 := by
    dsimp only [st12Delta]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hc1 : (1 : ℚ) ≤ (c0 : ℚ) := by exact_mod_cast hc0
    linarith
  have hβ1 : 1 ≤ β := by omega
  have hK1 : 1 ≤ 8 * c0 ^ 2 := by nlinarith
  obtain ⟨h31_tail, h31_prod⟩ := st12_lemma3_1_product_tail hδ0 hδ2 hβ1 hK1 hn
  have hα0 : 0 < α := by dsimp only [α, st12Alpha]; positivity
  have hα4 : α ≤ 1 / 4 := by
    dsimp only [α, st12Alpha]
    have hp : (st12Delta c0) ^ (3 * β * (8 * c0 ^ 2)) ≤ (1 / 2 : ℚ) ^ 1 :=
      (pow_le_pow_left₀ hδ0.le hδ2 _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
    linarith
  obtain ⟨_, _, _, _, hDn, _, _, _, _⟩ := st12_block_params_valid hα0 hα4 hβ1 hn
  have hsub : (Finset.univ.filter fun W : Fin M → Fin β → Bool =>
        ¬ (4 * (t.followChunks W).amort < 3 * ((n - D : Nat) : ℚ))) ⊆
      Finset.univ.filter fun W : Fin M → Fin β → Bool =>
        @isBadBlockVec α β n (chunkIndicator c0 hc0 n t W) := by
    intro W hW; refine Finset.mem_filter.mpr ⟨Finset.mem_univ W, ?_⟩
    by_contra hgood
    have hnot := (Finset.mem_filter.mp hW).2; apply hnot
    obtain ⟨hvF, _, h35⟩ := st12_lemma3_5_depth_d_shrink c0 hc0 hv hDn (Or.inl hrem) W
    have h31 := h31_prod (chunkIndicator c0 hc0 n t W) hgood
    have htele := st12_trivial_telescope n D hDn
    change (∏ i : Fin D, ((1 : ℚ) - 1 / ((n - i.val : Nat) : ℚ))) ^ (8 * c0 ^ 2) *
        (∏ i : Fin M, (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^
          (if chunkIndicator c0 hc0 n t W i then 1 else 0)) <
        (((n - D : Nat) : ℚ) / (n : ℚ) * st12Delta c0) ^ (8 * c0 ^ 2) at h31
    rw [htele, mul_pow] at h31
    have htriv_pos : (0 : ℚ) < (((n - D : Nat) : ℚ) / (n : ℚ)) ^ (8 * c0 ^ 2) := by
      have h1 : 1 ≤ n - D := by omega
      have h2 : 1 ≤ n := by omega
      positivity
    have hP_lt : ∏ i : Fin M, (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^
        (if chunkIndicator c0 hc0 n t W i then 1 else 0) < (st12Delta c0) ^ (8 * c0 ^ 2) :=
      lt_of_mul_lt_mul_left h31 htriv_pos.le
    have htam_le : t.amort ≤ (c0 : ℚ) * (n : ℚ) := by simpa [hrem] using hv.amortLeCap
    have hnpos : (0 : ℚ) < (n : ℚ) := by
      have h1 : 1 ≤ n := by omega
      positivity
    have hfac_le : t.amort * ((n - D : Nat) : ℚ) / (n : ℚ) ≤ (c0 : ℚ) * ((n - D : Nat) : ℚ) := by
      calc t.amort * ((n - D : Nat) : ℚ) / (n : ℚ)
          ≤ ((c0 : ℚ) * (n : ℚ)) * ((n - D : Nat) : ℚ) / (n : ℚ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htam_le (Nat.cast_nonneg _)) hnpos.le
        _ = (c0 : ℚ) * ((n - D : Nat) : ℚ) := by field_simp [hnpos.ne']
    have hK_lt : (t.followChunks W).amort ^ (8 * c0 ^ 2) < ((3 / 4 : ℚ) * ((n - D : Nat) : ℚ)) ^ (8 * c0 ^ 2) := by
      have hP_nn : 0 ≤ ∏ i : Fin M, (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^
          (if chunkIndicator c0 hc0 n t W i then 1 else 0) :=
        Finset.prod_nonneg fun i _ => by
          have h1 : 1 ≤ n - β * i.val := by have hbi : β * i.val ≤ D := Nat.mul_le_mul_left β i.isLt.le; omega
          have hp : (0 : ℚ) < ((n - β * i.val : Nat) : ℚ) := by positivity
          have hd : 1 / ((n - β * i.val : Nat) : ℚ) ≤ 1 := by rw [div_le_one hp]; exact_mod_cast h1
          cases chunkIndicator c0 hc0 n t W i with
          | false => simp
          | true => simp only [↓reduceIte, pow_one]; linarith
      have hc0δ : (c0 : ℚ) * ((n - D : Nat) : ℚ) * st12Delta c0 = (1 / 2 : ℚ) * ((n - D : Nat) : ℚ) := by
        dsimp only [st12Delta]; field_simp [hc0_pos.ne']
      have hnD_pos : (0 : ℚ) < ((n - D : Nat) : ℚ) := by
        have h1 : 1 ≤ n - D := by omega
        positivity
      calc (t.followChunks W).amort ^ (8 * c0 ^ 2)
          ≤ (t.amort * ((n - D : Nat) : ℚ) / (n : ℚ)) ^ (8 * c0 ^ 2) *
              ∏ i : Fin M, (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^
                (if chunkIndicator c0 hc0 n t W i then 1 else 0) := h35
        _ ≤ ((c0 : ℚ) * ((n - D : Nat) : ℚ)) ^ (8 * c0 ^ 2) *
              ∏ i : Fin M, (1 - 1 / ((n - β * i.val : Nat) : ℚ)) ^
                (if chunkIndicator c0 hc0 n t W i then 1 else 0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := hv.amortNonneg; positivity) hfac_le _) hP_nn
        _ < ((c0 : ℚ) * ((n - D : Nat) : ℚ)) ^ (8 * c0 ^ 2) * (st12Delta c0) ^ (8 * c0 ^ 2) :=
            mul_lt_mul_of_pos_left hP_lt (by positivity)
        _ = ((1 / 2 : ℚ) * ((n - D : Nat) : ℚ)) ^ (8 * c0 ^ 2) := by rw [← mul_pow, hc0δ]
        _ < ((3 / 4 : ℚ) * ((n - D : Nat) : ℚ)) ^ (8 * c0 ^ 2) :=
            pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
    by_contra hge; push Not at hge
    have hge' : (3 / 4 : ℚ) * ((n - D : Nat) : ℚ) ≤ (t.followChunks W).amort := by linarith
    have hp := pow_le_pow_left₀ (by positivity) hge' (8 * c0 ^ 2); linarith
  have hfiber : (Finset.univ.filter fun W : Fin M → Fin β → Bool =>
        @isBadBlockVec α β n (chunkIndicator c0 hc0 n t W)).card =
      (Finset.univ.filter fun a : Fin M → Bool => @isBadBlockVec α β n a).card * (2 ^ (β - 1)) ^ M := by
    have hsum : (Finset.univ.filter fun W : Fin M → Fin β → Bool =>
          @isBadBlockVec α β n (chunkIndicator c0 hc0 n t W)).card =
        ∑ a ∈ Finset.univ.filter (fun a : Fin M → Bool => @isBadBlockVec α β n a),
          (Finset.univ.filter fun W : Fin M → Fin β → Bool => chunkIndicator c0 hc0 n t W = a).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext W; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨chunkIndicator c0 hc0 n t W, h, rfl⟩, fun ⟨_, ha, hEq⟩ => hEq ▸ ha⟩
      · intro a1 _ a2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro W h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum]
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : Fin M → Bool => @isBadBlockVec α β n a),
        (Finset.univ.filter fun W : Fin M → Fin β → Bool => chunkIndicator c0 hc0 n t W = a).card =
          (2 ^ (β - 1)) ^ M := fun a _ => st12_lemma3_4_uniform_indep c0 hc0 n t a
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hpowD : 2 ^ M * (2 ^ (β - 1)) ^ M = 2 ^ D := by
    rw [← mul_pow, ← pow_succ', show (β - 1) + 1 = β by omega, ← pow_mul]; rfl
  calc (Finset.univ.filter fun W : Fin M → Fin β → Bool =>
          ¬ (4 * (t.followChunks W).amort < 3 * ((n - D : Nat) : ℚ))).card * 2 ^ (B / 18)
      ≤ (Finset.univ.filter fun W : Fin M → Fin β → Bool =>
          @isBadBlockVec α β n (chunkIndicator c0 hc0 n t W)).card * 2 ^ (B / 18) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = ((Finset.univ.filter fun a : Fin M → Bool => @isBadBlockVec α β n a).card * 2 ^ (B / 18)) *
          (2 ^ (β - 1)) ^ M := by rw [hfiber]; ring
    _ ≤ (J * 2 ^ M) * (2 ^ (β - 1)) ^ M := Nat.mul_le_mul_right _ h31_tail
    _ = J * 2 ^ D := by rw [mul_assoc, hpowD]

/-! ### Deterministic `Theorem 1.1` Runtime Bound & Deep-Leaf Measure Bound (`§4` Bridge) -/

private theorem leaf_steps_le_poly {n c0 : Nat} {t : CompTree n} (hv : ValidCompTree c0 t)
    {P : Nat} (hP : t.form.nodeCount + (t.form.nodeCount + 1) ^ 2 * (n + 1) + 1 ≤ P) :
    (match t with
     | .leaf _ _ _ A => t.evalTreeSteps ≤ 2 * 2 ^ (3 * A.card / 4) * P
     | .branch _ _ _ _ _ _ _ => True) := by
  cases t with
  | branch _ _ _ _ _ _ _ => trivial
  | leaf lbl ψ s A =>
      have hleaf := hv.leavesSpec [] lbl ψ A (by simp [CompTree.leaves, CompTree.leavesAux])
      obtain ⟨_, _, _, hvars, _, _, hcase⟩ := hleaf
      have hbf_len : ((List.finRange n).filter fun i => 0 < ψ.freq i).length = ψ.vars.card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
        congr 1; ext i; simp [vars]
      have hbf_le : CompTree.bruteForceSteps ψ ((List.finRange n).filter fun i => 0 < ψ.freq i) ≤
          2 ^ ψ.vars.card * P := by
        have h1 := CompTree.bruteForceSteps_le ψ ((List.finRange n).filter fun i => 0 < ψ.freq i)
        rw [hbf_len] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (by dsimp only [CompTree.form] at hP; omega))
      have hml_le : searchMlinSteps ψ [] ψ.mlinCount ≤ 2 ^ ψ.mlinCount * P := by
        have h1 := (st12_lemma2_3_mlin_sat ψ).2.2
        have h2 := (mlinCount_pos_and_le_nodeCount ψ).2
        have h3 : ψ.nodeCount + (ψ.mlinCount + 1) ^ 2 * (n + 1) + 1 ≤ P := by
          have hp := Nat.mul_le_mul_right (n + 1)
            (Nat.pow_le_pow_left (show ψ.mlinCount + 1 ≤ ψ.nodeCount + 1 by omega) 2)
          dsimp only [CompTree.form] at hP; omega
        exact h1.trans (Nat.mul_le_mul_left _ h3)
      have hvars_leA : ψ.vars.card ≤ A.card := Finset.card_le_card hvars
      have hvars_leL : ψ.vars.card ≤ ψ.leafSize := card_vars_le_leafSize ψ
      rcases hcase with ⟨rfl, hA1⟩ | ⟨rfl, hL34⟩ | ⟨rfl, hM34⟩
      · dsimp only [CompTree.evalTreeSteps]
        have hpow : 2 ^ ψ.vars.card ≤ 2 * 2 ^ (3 * A.card / 4) := by
          have h1 : 2 ^ ψ.vars.card ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 1 ≤ 2 ^ (3 * A.card / 4) := Nat.one_le_pow _ _ (by decide)
          omega
        exact hbf_le.trans (Nat.mul_le_mul_right P hpow)
      · dsimp only [CompTree.evalTreeSteps]
        have hpow : 2 ^ ψ.vars.card ≤ 2 * 2 ^ (3 * A.card / 4) := by
          have h1 : 2 ^ ψ.vars.card ≤ 2 ^ (3 * A.card / 4) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact hbf_le.trans (Nat.mul_le_mul_right P hpow)
      · dsimp only [CompTree.evalTreeSteps]
        have hpow : 2 ^ ψ.mlinCount ≤ 2 * 2 ^ (3 * A.card / 4) := by
          have h1 : 2 ^ ψ.mlinCount ≤ 2 ^ (3 * A.card / 4) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact hml_le.trans (Nat.mul_le_mul_right P hpow)

private theorem followPadded_leaf_height_zero {n : Nat} :
    ∀ {d : Nat} (lbl : STCaseLabel) (ψ : STForm n) (s : ℚ) (A : Finset (Fin n))
      (π : Fin d → Bool), ((CompTree.leaf lbl ψ s A).followPadded π).height = 0
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, π => followPadded_leaf_height_zero _ _ _ _ (fun i => π i.succ)

private theorem evalTreeSteps_le_three_pow {n c0 N0 P : Nat}
    (hP : N0 + (N0 + 1) ^ 2 * (n + 1) + 1 ≤ P) :
    ∀ (t : CompTree n), ValidCompTree c0 t → (∀ e ∈ t.leaves, e.2.2.1.nodeCount ≤ N0) →
      t.evalTreeSteps + 1 ≤ 3 * 2 ^ t.rem.card * P := by
  intro t; induction t with
  | leaf lbl ψ s A =>
      intro hv hN
      have hnc : ψ.nodeCount ≤ N0 := hN ([], lbl, ψ, A) (by simp [CompTree.leaves, CompTree.leavesAux])
      have hP' : ψ.nodeCount + (ψ.nodeCount + 1) ^ 2 * (n + 1) + 1 ≤ P := by
        have hp := Nat.mul_le_mul_right (n + 1) (Nat.pow_le_pow_left (show ψ.nodeCount + 1 ≤ N0 + 1 by omega) 2)
        omega
      have hlf := leaf_steps_le_poly hv hP'
      dsimp only at hlf
      have hpow : 2 ^ (3 * A.card / 4) ≤ 2 ^ A.card := Nat.pow_le_pow_right (by decide) (by omega)
      have h1P : 1 ≤ 2 ^ A.card * P := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega)
      have hle : (CompTree.leaf lbl ψ s A).evalTreeSteps ≤ 2 * 2 ^ A.card * P :=
        hlf.trans (Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 hpow))
      dsimp only [CompTree.rem]; nlinarith
  | branch lbl φ s A v l r ihl ihr =>
      intro hv hN
      obtain ⟨hvA, hrl, hrr, hA2, _, _, hvl, hvr⟩ := hv.nodeSpec
      have hNl : ∀ e ∈ l.leaves, e.2.2.1.nodeCount ≤ N0 := fun e he => by
        refine hN (e.1 ++ [(v, false)], e.2) ?_
        dsimp only [CompTree.leaves, CompTree.leavesAux]; rw [leavesAux_eq_map, leavesAux_eq_map]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      have hNr : ∀ e ∈ r.leaves, e.2.2.1.nodeCount ≤ N0 := fun e he => by
        refine hN (e.1 ++ [(v, true)], e.2) ?_
        dsimp only [CompTree.leaves, CompTree.leavesAux]; rw [leavesAux_eq_map, leavesAux_eq_map]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      have hl := ihl hvl hNl; have hr := ihr hvr hNr
      have hcl : l.rem.card = A.card - 1 := by rw [hrl, Finset.card_erase_of_mem hvA]
      have hcr : r.rem.card = A.card - 1 := by rw [hrr, Finset.card_erase_of_mem hvA]
      rw [hcl] at hl; rw [hcr] at hr
      have hpow : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
        conv_lhs => rw [show A.card = (A.card - 1) + 1 by omega, pow_succ, mul_comm]
      dsimp only [CompTree.evalTreeSteps, CompTree.rem]; rw [hpow]; nlinarith

private theorem sum_fin_succ_bool {d : Nat} (g : (Fin (d + 1) → Bool) → Nat) :
    ∑ π : Fin (d + 1) → Bool, g π =
      (∑ π' : Fin d → Bool, g (Fin.cons false π')) + (∑ π' : Fin d → Bool, g (Fin.cons true π')) := by
  let e : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
    { toFun := fun π => (π ⟨0, Nat.zero_lt_succ _⟩, fun i => π i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun π => by funext i; exact Fin.cases rfl (fun _ => rfl) i
      right_inv := fun p => by ext <;> rfl }
  rw [Fintype.sum_equiv e g (fun p => g (Fin.cons p.1 p.2)) (fun π => by
    congr 1; exact (e.left_inv π).symm)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private theorem evalTreeSteps_le_sum_followPadded {n c0 N0 P : Nat}
    (hP : N0 + (N0 + 1) ^ 2 * (n + 1) + 1 ≤ P) :
    ∀ (d m_rem : Nat) (t : CompTree n),
      ValidCompTree c0 t → t.rem.card = m_rem → d ≤ m_rem →
      (∀ e ∈ t.leaves, e.2.2.1.nodeCount ≤ N0) →
      t.evalTreeSteps + 1 ≤
        ∑ π : Fin d → Bool,
          if (t.followPadded π).height = 0 then 3 * 2 ^ (3 * (m_rem - d) / 4) * P
          else 3 * 2 ^ (m_rem - d) * P := by
  intro d; induction d with
  | zero =>
      intro m_rem t hv hrm _ hN
      have hcard1 : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => Fin.elim0 i} := by
        ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
      rw [hcard1, Finset.sum_singleton, Nat.sub_zero]
      dsimp only [CompTree.followPadded]
      by_cases hh : t.height = 0
      · simp only [hh, ↓reduceIte]
        cases t with
        | branch _ _ _ _ _ _ _ => simp [CompTree.height] at hh
        | leaf lbl ψ s A =>
            have hnc : ψ.nodeCount ≤ N0 := hN ([], lbl, ψ, A) (by simp [CompTree.leaves, CompTree.leavesAux])
            have hP' : ψ.nodeCount + (ψ.nodeCount + 1) ^ 2 * (n + 1) + 1 ≤ P := by
              have hp := Nat.mul_le_mul_right (n + 1) (Nat.pow_le_pow_left (show ψ.nodeCount + 1 ≤ N0 + 1 by omega) 2)
              omega
            have hlf := leaf_steps_le_poly hv hP'
            dsimp only [CompTree.rem] at hrm; dsimp only at hlf
            have h1P : 1 ≤ 2 ^ (3 * m_rem / 4) * P := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega)
            have h3 : 2 * 2 ^ (3 * m_rem / 4) * P + 2 ^ (3 * m_rem / 4) * P = 3 * 2 ^ (3 * m_rem / 4) * P := by ring
            rw [hrm] at hlf; omega
      · simp only [hh, ↓reduceIte]
        simpa [hrm] using evalTreeSteps_le_three_pow hP t hv hN
  | succ d ih =>
      intro m_rem t hv hrm hdm hN
      cases t with
      | leaf lbl ψ s A =>
          have hnc : ψ.nodeCount ≤ N0 := hN ([], lbl, ψ, A) (by simp [CompTree.leaves, CompTree.leavesAux])
          have hP' : ψ.nodeCount + (ψ.nodeCount + 1) ^ 2 * (n + 1) + 1 ≤ P := by
            have hp := Nat.mul_le_mul_right (n + 1) (Nat.pow_le_pow_left (show ψ.nodeCount + 1 ≤ N0 + 1 by omega) 2)
            omega
          have hlf := leaf_steps_le_poly hv hP'
          dsimp only [CompTree.rem] at hrm; dsimp only at hlf
          have h1P : 1 ≤ 2 ^ (3 * m_rem / 4) * P := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega)
          have hlhs : (CompTree.leaf lbl ψ s A).evalTreeSteps + 1 ≤ 3 * 2 ^ (3 * m_rem / 4) * P := by
            rw [hrm] at hlf; nlinarith
          have hsum : (∑ π : Fin (d + 1) → Bool,
              if ((CompTree.leaf lbl ψ s A).followPadded π).height = 0
              then 3 * 2 ^ (3 * (m_rem - (d + 1)) / 4) * P else 3 * 2 ^ (m_rem - (d + 1)) * P) =
              2 ^ (d + 1) * (3 * 2 ^ (3 * (m_rem - (d + 1)) / 4) * P) := by
            have hcon : ∀ π : Fin (d + 1) → Bool,
                (if ((CompTree.leaf lbl ψ s A).followPadded π).height = 0
                 then 3 * 2 ^ (3 * (m_rem - (d + 1)) / 4) * P else 3 * 2 ^ (m_rem - (d + 1)) * P) =
                3 * 2 ^ (3 * (m_rem - (d + 1)) / 4) * P := fun π => by
              simp [followPadded_leaf_height_zero]
            rw [Finset.sum_congr rfl (fun π _ => hcon π), Finset.sum_const, smul_eq_mul,
              Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          rw [hsum]
          have hexp : 3 * m_rem / 4 ≤ (d + 1) + 3 * (m_rem - (d + 1)) / 4 := by omega
          have hpow : 2 ^ (3 * m_rem / 4) ≤ 2 ^ (d + 1) * 2 ^ (3 * (m_rem - (d + 1)) / 4) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp
          calc (CompTree.leaf lbl ψ s A).evalTreeSteps + 1
              ≤ 3 * 2 ^ (3 * m_rem / 4) * P := hlhs
            _ ≤ 3 * (2 ^ (d + 1) * 2 ^ (3 * (m_rem - (d + 1)) / 4)) * P :=
                Nat.mul_le_mul_right P (Nat.mul_le_mul_left 3 hpow)
            _ = 2 ^ (d + 1) * (3 * 2 ^ (3 * (m_rem - (d + 1)) / 4) * P) := by ring
      | branch lbl φ s A v l r =>
          obtain ⟨hvA, hrl, hrr, _, _, _, hvl, hvr⟩ := hv.nodeSpec
          have hNl : ∀ e ∈ l.leaves, e.2.2.1.nodeCount ≤ N0 := fun e he => by
            refine hN (e.1 ++ [(v, false)], e.2) ?_
            dsimp only [CompTree.leaves, CompTree.leavesAux]; rw [leavesAux_eq_map, leavesAux_eq_map]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
          have hNr : ∀ e ∈ r.leaves, e.2.2.1.nodeCount ≤ N0 := fun e he => by
            refine hN (e.1 ++ [(v, true)], e.2) ?_
            dsimp only [CompTree.leaves, CompTree.leavesAux]; rw [leavesAux_eq_map, leavesAux_eq_map]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
          dsimp only [CompTree.rem] at hrm
          have hcl : l.rem.card = m_rem - 1 := by rw [hrl, Finset.card_erase_of_mem hvA, hrm]
          have hcr : r.rem.card = m_rem - 1 := by rw [hrr, Finset.card_erase_of_mem hvA, hrm]
          have hl := ih (m_rem - 1) l hvl hcl (by omega) hNl
          have hr := ih (m_rem - 1) r hvr hcr (by omega) hNr
          rw [sum_fin_succ_bool]
          have hsub : m_rem - 1 - d = m_rem - (d + 1) := by omega
          rw [hsub] at hl hr
          have hfl : ∀ π' : Fin d → Bool,
              (CompTree.branch lbl φ s A v l r).followPadded (Fin.cons false π') = l.followPadded π' := fun π' => by
            simp [CompTree.followPadded, CompTree.stepPadded, Fin.cons_zero, Fin.cons_succ]
          have hfr : ∀ π' : Fin d → Bool,
              (CompTree.branch lbl φ s A v l r).followPadded (Fin.cons true π') = r.followPadded π' := fun π' => by
            simp [CompTree.followPadded, CompTree.stepPadded, Fin.cons_zero, Fin.cons_succ]
          simp only [hfl, hfr, CompTree.evalTreeSteps]
          omega

/-- Flatten `M` chunks of length `β` into a single path of length `β * M`. -/
def chunksToPath {β : Nat} : ∀ {M : Nat}, (Fin M → Fin β → Bool) → (Fin (β * M) → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | M + 1, W => fun i =>
      if h : i.val < β then W ⟨0, Nat.zero_lt_succ _⟩ ⟨i.val, h⟩
      else chunksToPath (fun j => W j.succ)
        ⟨i.val - β, by have hmul : β * (M + 1) = β * M + β := Nat.mul_succ β M; have hi := i.isLt; omega⟩

/-- Unflatten a path of length `β * M` into `M` chunks of length `β`. -/
def pathToChunks {β : Nat} : ∀ {M : Nat}, (Fin (β * M) → Bool) → (Fin M → Fin β → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | M + 1, π =>
      Fin.cons (fun k : Fin β => π ⟨k.val, by have := k.isLt; rw [Nat.mul_succ]; omega⟩)
        (pathToChunks (fun i : Fin (β * M) => π ⟨β + i.val, by have := i.isLt; rw [Nat.mul_succ]; omega⟩))

private theorem chunksToPath_left_inv {β : Nat} :
    ∀ {M : Nat} (W : Fin M → Fin β → Bool), pathToChunks (chunksToPath W) = W := by
  intro M; induction M with
  | zero => intro W; funext i; exact Fin.elim0 i
  | succ M ih =>
      intro W; funext i; refine Fin.cases ?_ (fun j => ?_) i
      · funext k; simp [pathToChunks, chunksToPath, Fin.cons_zero, k.isLt]
      · dsimp only [pathToChunks]; rw [Fin.cons_succ]
        have htail : (fun a : Fin (β * M) => chunksToPath W ⟨β + a.val, by have := a.isLt; rw [Nat.mul_succ]; omega⟩) =
            chunksToPath (fun r => W r.succ) := by
          funext a; simp [chunksToPath, show ¬ β + a.val < β by omega]
        rw [htail, ih (fun r => W r.succ)]

private theorem chunksToPath_right_inv {β : Nat} :
    ∀ {M : Nat} (π : Fin (β * M) → Bool), chunksToPath (pathToChunks π) = π := by
  intro M; induction M with
  | zero => intro π; funext i; exact Fin.elim0 i
  | succ M ih =>
      intro π; funext i; dsimp only [chunksToPath]
      split_ifs with h
      · simp [pathToChunks, Fin.cons_zero]
      · have htail : (fun j : Fin M => pathToChunks π j.succ) =
            pathToChunks (fun a : Fin (β * M) => π ⟨β + a.val, by have := a.isLt; rw [Nat.mul_succ]; omega⟩) := by
          funext j; simp [pathToChunks, Fin.cons_succ]
        rw [htail, ih]
        congr 1; exact Fin.ext (by dsimp only; omega)

/-- Equivalence between `M` chunks of length `β` and a flat path of length `β * M`. -/
def chunksEquiv (M β : Nat) : (Fin M → Fin β → Bool) ≃ (Fin (β * M) → Bool) where
  toFun := chunksToPath
  invFun := pathToChunks
  left_inv := chunksToPath_left_inv
  right_inv := chunksToPath_right_inv

/-- `followPadded` along `chunksToPath W` equals `followChunks W`. -/
theorem followPadded_chunksToPath {n β : Nat} :
    ∀ {M : Nat} (t : CompTree n) (W : Fin M → Fin β → Bool),
      t.followPadded (chunksToPath W) = t.followChunks W := by
  intro M; induction M with
  | zero => intro t W; rfl
  | succ M ih =>
      intro t W
      have hcast : β * (M + 1) = β + β * M := by rw [Nat.mul_succ, add_comm]
      let π' : Fin (β + β * M) → Bool := fun i => chunksToPath W ⟨i.val, by rw [hcast]; exact i.isLt⟩
      have hrew : t.followPadded (chunksToPath W) = t.followPadded π' := by
        have haux : ∀ (a b : Nat) (hab : a = b) (f : Fin a → Bool) (g : Fin b → Bool),
            (∀ i : Fin a, f i = g ⟨i.val, hab ▸ i.isLt⟩) → t.followPadded f = t.followPadded g := by
          intro a b hab; subst hab; intro f g hfg; congr 1; funext i; exact hfg i
        exact haux (β * (M + 1)) (β + β * M) hcast (chunksToPath W) π' fun _ => rfl
      rw [hrew, CompTree.followPadded_append]
      have h1 : (fun i : Fin β => π' ⟨i.val, by omega⟩) = W ⟨0, Nat.zero_lt_succ _⟩ := by
        funext i; simp [π', chunksToPath, i.isLt]
      have h2 : (fun j : Fin (β * M) => π' ⟨β + j.val, by omega⟩) = chunksToPath (fun r => W r.succ) := by
        funext j; simp [π', chunksToPath, show ¬ β + j.val < β by omega]
      rw [h1, h2, ih]; rfl

private theorem good_depth_d_height_zero {n c0 : Nat} {q : CompTree n} (hv : ValidCompTree c0 q)
    {m_rem : Nat} (hrm : q.rem.card = m_rem ∨ q.amort = 0)
    (hlt : 4 * q.amort < 3 * (m_rem : ℚ)) : q.height = 0 := by
  rcases hrm with hcard | ham0
  · exact hv.goodHeightZero (by rwa [hcard])
  · cases q with
    | leaf _ _ _ _ => rfl
    | branch _ _ _ A _ _ _ =>
        have hA2 : 2 ≤ A.card := hv.nodeSpec.2.2.2.1
        have hApos : (0 : ℚ) < (A.card : ℚ) := by positivity
        have hltA : 4 * (0 : ℚ) < 3 * (A.card : ℚ) := by linarith
        exact hv.goodHeightZero (by dsimp only [CompTree.amort] at ham0 ⊢; rw [ham0]; exact hltA)

/-- **Theorem 1.1 (`st12_theorem1_1_sat_time_nat`, Pure-`Nat` Deterministic `B_2`-SAT):**
For every `c0 ≥ 1`, `n` satisfying the Cold-P2 tightened block condition
`3 * (8 * c0) ≤ st12Alpha c0 * n`, and every `φ : STForm n` with `L(φ) ≤ c0 * n`, `evalFormula φ`
is a sound and complete deterministic SAT solver whose step count satisfies
`(evalFormulaSteps φ + 1) * 2 ^ (B / 18) ≤ 3 * (J + 1) * P * 2 ^ n`,
where `P = φ.nodeCount + (φ.nodeCount + 1) ^ 2 * (n + 1) + 1`,
`B = st12BlockSize (st12Alpha c0) (8 * c0) n`, and `J = st12NumBlocks (st12Alpha c0) (8 * c0) n`. -/
theorem st12_theorem1_1_sat_time_nat {n c0 : Nat} (hc0 : 1 ≤ c0) (φ : STForm n)
    (hcap : (φ.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ))
    (hn : 3 * ((8 * c0 : Nat) : ℚ) ≤ st12Alpha c0 * (n : ℚ)) :
    let α := st12Alpha c0
    let β := 8 * c0
    let B := st12BlockSize α β n
    let J := st12NumBlocks α β n
    let P := φ.nodeCount + (φ.nodeCount + 1) ^ 2 * (n + 1) + 1
    (∀ x, evalFormula φ = some x → φ.eval x = true) ∧
    ((∃ x, φ.eval x = true) → (evalFormula φ).isSome = true) ∧
    (evalFormulaSteps φ + 1) * 2 ^ (B / 18) ≤ 3 * (J + 1) * P * 2 ^ n := by
  classical
  intro α β B J P
  obtain ⟨hsound, hcomp⟩ := st12_evalFormula_sound_complete φ
  refine ⟨hsound, hcomp, ?_⟩
  set t := buildCompTree φ
  set M := st12Steps α β n
  set D := st12Depth α β n
  obtain ⟨hv, hrem, _, hnc_root, _⟩ := valid_buildCompTree hc0 φ hcap
  have hrem_card : t.rem.card = n := by rw [hrem, Finset.card_univ, Fintype.card_fin]
  have hN : ∀ e ∈ t.leaves, e.2.2.1.nodeCount ≤ φ.nodeCount := fun e he => by
    rcases e with ⟨pref, lbl, ψ, A⟩
    exact (hv.leavesSpec pref lbl ψ A he).2.2.2.2.1.trans hnc_root
  have hα0 : 0 < α := by
    have hδ0 : 0 < st12Delta c0 := by dsimp only [st12Delta]; positivity
    dsimp only [α, st12Alpha]; positivity
  have hα4 : α ≤ 1 / 4 := by
    have hδ2 : st12Delta c0 ≤ 1 / 2 := by
      dsimp only [st12Delta]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hc1 : (1 : ℚ) ≤ (c0 : ℚ) := by exact_mod_cast hc0
      linarith
    have hδ0 : 0 ≤ st12Delta c0 := by dsimp only [st12Delta]; positivity
    have he1 : 1 ≤ 3 * (8 * c0) * (8 * c0 ^ 2) := by nlinarith
    have hpow : (st12Delta c0) ^ (3 * (8 * c0) * (8 * c0 ^ 2)) ≤ 1 / 2 := by
      calc (st12Delta c0) ^ (3 * (8 * c0) * (8 * c0 ^ 2))
          ≤ (1 / 2 : ℚ) ^ (3 * (8 * c0) * (8 * c0 ^ 2)) := pow_le_pow_left₀ hδ0 hδ2 _
        _ ≤ (1 / 2 : ℚ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) he1
        _ = 1 / 2 := pow_one _
    dsimp only [α, st12Alpha]; linarith
  have hβ1 : 1 ≤ β := by omega
  obtain ⟨_, _, _, _, hDn, hβB_le, _, _, _⟩ := st12_block_params_valid hα0 hα4 hβ1 hn
  have hstep_sum := evalTreeSteps_le_sum_followPadded (P := P) le_rfl D n t hv hrem_card hDn.le hN
  have hsum_chunks : (∑ π : Fin D → Bool,
        if (t.followPadded π).height = 0 then 3 * 2 ^ (3 * (n - D) / 4) * P else 3 * 2 ^ (n - D) * P) =
      ∑ W : Fin M → Fin β → Bool,
        if (t.followChunks W).height = 0 then 3 * 2 ^ (3 * (n - D) / 4) * P else 3 * 2 ^ (n - D) * P := by
    have hrew : (∑ π : Fin D → Bool,
          if (t.followPadded π).height = 0 then 3 * 2 ^ (3 * (n - D) / 4) * P else 3 * 2 ^ (n - D) * P) =
        ∑ π : Fin (β * M) → Bool,
          if (t.followPadded π).height = 0 then 3 * 2 ^ (3 * (n - D) / 4) * P else 3 * 2 ^ (n - D) * P := rfl
    rw [hrew, Fintype.sum_equiv (chunksEquiv M β).symm _
      (fun W => if (t.followChunks W).height = 0 then 3 * 2 ^ (3 * (n - D) / 4) * P else 3 * 2 ^ (n - D) * P)]
    intro π
    have hr := (chunksEquiv M β).apply_symm_apply π
    rw [← followPadded_chunksToPath t ((chunksEquiv M β).symm π)]
    change (if (t.followPadded π).height = 0 then _ else _) =
      if (t.followPadded ((chunksEquiv M β) ((chunksEquiv M β).symm π))).height = 0 then _ else _
    rw [hr]
  rw [hsum_chunks] at hstep_sum
  set badW := Finset.univ.filter fun W : Fin M → Fin β → Bool => (t.followChunks W).height ≠ 0
  have hsum_le : (∑ W : Fin M → Fin β → Bool,
        if (t.followChunks W).height = 0 then 3 * 2 ^ (3 * (n - D) / 4) * P else 3 * 2 ^ (n - D) * P) ≤
      2 ^ D * (3 * 2 ^ (3 * (n - D) / 4) * P) + badW.card * (3 * 2 ^ (n - D) * P) := by
    have hpt : ∀ W : Fin M → Fin β → Bool,
        (if (t.followChunks W).height = 0 then 3 * 2 ^ (3 * (n - D) / 4) * P else 3 * 2 ^ (n - D) * P) ≤
        3 * 2 ^ (3 * (n - D) / 4) * P + (if W ∈ badW then 3 * 2 ^ (n - D) * P else 0) := fun W => by
      by_cases hh : (t.followChunks W).height = 0 <;> simp [badW, hh]
    calc _ ≤ ∑ W : Fin M → Fin β → Bool,
            (3 * 2 ^ (3 * (n - D) / 4) * P + if W ∈ badW then 3 * 2 ^ (n - D) * P else 0) :=
          Finset.sum_le_sum fun W _ => hpt W
      _ = (∑ _W : Fin M → Fin β → Bool, 3 * 2 ^ (3 * (n - D) / 4) * P) +
            ∑ W : Fin M → Fin β → Bool, if W ∈ badW then 3 * 2 ^ (n - D) * P else 0 := Finset.sum_add_distrib
      _ = 2 ^ D * (3 * 2 ^ (3 * (n - D) / 4) * P) + badW.card * (3 * 2 ^ (n - D) * P) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
            Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]; rfl
  have hbad_sub : badW ⊆ Finset.univ.filter fun W : Fin M → Fin β → Bool =>
      ¬ (4 * (t.followChunks W).amort < 3 * ((n - D : Nat) : ℚ)) := by
    intro W hW
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ W, fun hgood => ?_⟩
    obtain ⟨hvF, hrmF, _⟩ := st12_lemma3_5_depth_d_shrink c0 hc0 hv hDn (Or.inl hrem_card) W
    exact (Finset.mem_filter.mp hW).2 (good_depth_d_height_zero hvF hrmF hgood)
  have hbad_tail : badW.card * 2 ^ (B / 18) ≤ J * 2 ^ D :=
    (Nat.mul_le_mul_right _ (Finset.card_le_card hbad_sub)).trans
      (st12_lemma3_6_good_depth_d hc0 hv hrem_card hn)
  have hnD_ge : 24 * B ≤ n - D := by
    have hD_le : (D : ℚ) ≤ (1 - α) * (n : ℚ) := by
      have h1α : 0 ≤ 1 - α := by linarith
      have hfl : ((M : Nat) : ℚ) ≤ (1 - α) * (n : ℚ) / (β : ℚ) := Nat.floor_le (by positivity)
      have hβpos : (0 : ℚ) < (β : ℚ) := by positivity
      dsimp only [D, st12Depth]; push_cast
      have h1 := mul_le_mul_of_nonneg_left hfl hβpos.le
      rwa [mul_div_cancel₀ _ hβpos.ne'] at h1
    have hαn_le : α * (n : ℚ) ≤ ((n - D : Nat) : ℚ) := by rw [Nat.cast_sub hDn.le]; linarith
    have h24 : (24 : ℚ) * (B : ℚ) ≤ 3 * (β : ℚ) * (B : ℚ) := by
      have hβ8 : (8 : ℚ) ≤ (β : ℚ) := by exact_mod_cast (show 8 ≤ β by omega)
      nlinarith [Nat.cast_nonneg (α := ℚ) B]
    have hle_q : ((24 * B : Nat) : ℚ) ≤ ((n - D : Nat) : ℚ) := by push_cast; linarith
    exact_mod_cast hle_q
  have hexp_good : D + 3 * (n - D) / 4 + B / 18 ≤ n := by omega
  have hterm1 : (2 ^ D * (3 * 2 ^ (3 * (n - D) / 4) * P)) * 2 ^ (B / 18) ≤ 3 * P * 2 ^ n := by
    have hpow : 2 ^ D * 2 ^ (3 * (n - D) / 4) * 2 ^ (B / 18) ≤ 2 ^ n := by
      rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp_good
    calc (2 ^ D * (3 * 2 ^ (3 * (n - D) / 4) * P)) * 2 ^ (B / 18)
        = 3 * P * (2 ^ D * 2 ^ (3 * (n - D) / 4) * 2 ^ (B / 18)) := by ring
      _ ≤ 3 * P * 2 ^ n := Nat.mul_le_mul_left _ hpow
  have hterm2 : (badW.card * (3 * 2 ^ (n - D) * P)) * 2 ^ (B / 18) ≤ 3 * J * P * 2 ^ n := by
    have hpow : 2 ^ D * 2 ^ (n - D) = 2 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (show D ≤ n from hDn.le)]
    calc (badW.card * (3 * 2 ^ (n - D) * P)) * 2 ^ (B / 18)
        = (badW.card * 2 ^ (B / 18)) * (3 * 2 ^ (n - D) * P) := by ring
      _ ≤ (J * 2 ^ D) * (3 * 2 ^ (n - D) * P) := Nat.mul_le_mul_right _ hbad_tail
      _ = 3 * J * P * (2 ^ D * 2 ^ (n - D)) := by ring
      _ = 3 * J * P * 2 ^ n := by rw [hpow]
  have htot := hstep_sum.trans hsum_le
  have hmul : (evalFormulaSteps φ + 1) * 2 ^ (B / 18) ≤
      (2 ^ D * (3 * 2 ^ (3 * (n - D) / 4) * P)) * 2 ^ (B / 18) +
        (badW.card * (3 * 2 ^ (n - D) * P)) * 2 ^ (B / 18) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (2 ^ (B / 18)) htot
  calc (evalFormulaSteps φ + 1) * 2 ^ (B / 18)
      ≤ (2 ^ D * (3 * 2 ^ (3 * (n - D) / 4) * P)) * 2 ^ (B / 18) +
          (badW.card * (3 * 2 ^ (n - D) * P)) * 2 ^ (B / 18) := hmul
    _ ≤ 3 * P * 2 ^ n + 3 * J * P * 2 ^ n := Nat.add_le_add hterm1 hterm2
    _ = 3 * (J + 1) * P * 2 ^ n := by ring

/-- Explicit positive exponential savings exponent `μ_c = st12Alpha c0 / (108 * (8 * c0)) > 0`. -/
noncomputable def st12SavingsExp (c0 : Nat) : ℝ :=
  ((st12Alpha c0 : ℚ) : ℝ) / (108 * (8 * c0 : ℝ))

/-- **Theorem 1.1 (`st12_theorem1_1_sat_time_real`, Real `2^{(1 - μ_c) n}` Deterministic `B_2`-SAT):**
For every `c0 ≥ 1`, there is an explicit constant `μ_c = st12SavingsExp c0 > 0` such that for
every `n` with `108 * (8 * c0) ≤ st12Alpha c0 * n` and every `φ : STForm n` with `L(φ) ≤ c0 * n`,
`evalFormula φ` runs in deterministic time
`(evalFormulaSteps φ : ℝ) ≤ ((3 * (n + 1) * P : Nat) : ℝ) * (2 : ℝ) ^ ((1 - μ_c) * (n : ℝ))`. -/
theorem st12_theorem1_1_sat_time_real {n c0 : Nat} (hc0 : 1 ≤ c0) (φ : STForm n)
    (hcap : (φ.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ))
    (hn : 108 * ((8 * c0 : Nat) : ℚ) ≤ st12Alpha c0 * (n : ℚ)) :
    let μ := st12SavingsExp c0
    let P := φ.nodeCount + (φ.nodeCount + 1) ^ 2 * (n + 1) + 1
    0 < μ ∧ μ < 1 ∧
    (∀ x, evalFormula φ = some x → φ.eval x = true) ∧
    ((∃ x, φ.eval x = true) → (evalFormula φ).isSome = true) ∧
    ((evalFormulaSteps φ : ℝ) ≤ ((3 * (n + 1) * P : Nat) : ℝ) * (2 : ℝ) ^ ((1 - μ) * (n : ℝ))) := by
  intro μ P
  set α := st12Alpha c0
  set β := 8 * c0
  set B := st12BlockSize α β n
  set J := st12NumBlocks α β n
  have hα0 : 0 < α := by
    have hδ0 : 0 < st12Delta c0 := by dsimp only [st12Delta]; positivity
    dsimp only [α, st12Alpha]; positivity
  have hα4 : α ≤ 1 / 4 := by
    have hδ2 : st12Delta c0 ≤ 1 / 2 := by
      dsimp only [st12Delta]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hc1 : (1 : ℚ) ≤ (c0 : ℚ) := by exact_mod_cast hc0
      linarith
    have hδ0 : 0 ≤ st12Delta c0 := by dsimp only [st12Delta]; positivity
    have he1 : 1 ≤ 3 * (8 * c0) * (8 * c0 ^ 2) := by nlinarith
    have hpow : (st12Delta c0) ^ (3 * (8 * c0) * (8 * c0 ^ 2)) ≤ 1 / 2 :=
      (pow_le_pow_left₀ hδ0 hδ2 _).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) he1).trans (by rw [pow_one]))
    dsimp only [α, st12Alpha]; linarith
  have hα0_r : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
  have hα4_r : ((α : ℚ) : ℝ) ≤ (1 : ℝ) / 4 := by
    have h1 : ((α : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hα4
    norm_num at h1; exact h1
  have hβ_r : (8 : ℝ) ≤ (8 * c0 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (c0 : ℝ) := by exact_mod_cast hc0
    linarith
  have hμ0 : 0 < μ := by dsimp only [μ, st12SavingsExp]; positivity
  have hμ1 : μ < 1 := by
    dsimp only [μ, st12SavingsExp]; rw [div_lt_one (by positivity)]; linarith
  have hn3 : 3 * (β : ℚ) ≤ α * (n : ℚ) := by
    have hβ_nn : (0 : ℚ) ≤ (β : ℚ) := Nat.cast_nonneg _
    linarith
  obtain ⟨hsound, hcomp, hnat⟩ := st12_theorem1_1_sat_time_nat hc0 φ hcap hn3
  obtain ⟨hB1, _, _, _, hDn, _, _, _, _⟩ := st12_block_params_valid hα0 hα4 (by omega) hn3
  have hJ_le : J ≤ n := by
    have hM_le : st12Steps α β n ≤ n := by
      have h1 : β * st12Steps α β n < n := hDn
      have h2 : st12Steps α β n ≤ β * st12Steps α β n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact (Nat.div_le_self _ _).trans hM_le
  have hμn_le : μ * (n : ℝ) ≤ ((B / 18 : Nat) : ℝ) := by
    have hfl_gt : α * (n : ℚ) / (3 * (β : ℚ)) - 1 < (B : ℚ) := by
      have h := Nat.lt_floor_add_one (α * (n : ℚ) / (3 * (β : ℚ)))
      dsimp only [B, st12BlockSize]; linarith
    have hdiv_ge : (B : ℚ) - 17 ≤ 18 * ((B / 18 : Nat) : ℚ) := by
      have h1 : B ≤ 18 * (B / 18) + 17 := by omega
      have h1q : (B : ℚ) ≤ ((18 * (B / 18) + 17 : Nat) : ℚ) := by exact_mod_cast h1
      push_cast at h1q; linarith
    have hβpos_q : (0 : ℚ) < (β : ℚ) := by positivity
    have hq_ge : α * (n : ℚ) / (108 * (β : ℚ)) ≤ ((B / 18 : Nat) : ℚ) := by
      have h54 : α * (n : ℚ) / (54 * (β : ℚ)) - 1 < ((B / 18 : Nat) : ℚ) := by
        have hcomb : α * (n : ℚ) / (3 * (β : ℚ)) - 18 < 18 * ((B / 18 : Nat) : ℚ) := by linarith
        have hrew : (α * (n : ℚ) / (3 * (β : ℚ)) - 18) / 18 = α * (n : ℚ) / (54 * (β : ℚ)) - 1 := by
          field_simp [hβpos_q.ne']; ring
        linarith
      have hge2 : (2 : ℚ) ≤ α * (n : ℚ) / (54 * (β : ℚ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hhalf : α * (n : ℚ) / (108 * (β : ℚ)) = (α * (n : ℚ) / (54 * (β : ℚ))) / 2 := by
        field_simp [hβpos_q.ne']; ring
      linarith
    have hr_ge : (α : ℝ) * (n : ℝ) / (108 * (β : ℝ)) ≤ ((B / 18 : Nat) : ℝ) := by
      exact_mod_cast hq_ge
    have hrew : μ * (n : ℝ) = (α : ℝ) * (n : ℝ) / (108 * (β : ℝ)) := by
      dsimp only [μ, st12SavingsExp, β]; push_cast; ring
    linarith
  have h2pow_le : (2 : ℝ) ^ (μ * (n : ℝ)) ≤ ((2 ^ (B / 18) : Nat) : ℝ) := by
    have hcast : ((2 ^ (B / 18) : Nat) : ℝ) = (2 : ℝ) ^ ((B / 18 : Nat) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; rfl
    rw [hcast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hμn_le
  have hnat_r : (evalFormulaSteps φ : ℝ) * ((2 ^ (B / 18) : Nat) : ℝ) ≤
      ((3 * (n + 1) * P : Nat) : ℝ) * ((2 ^ n : Nat) : ℝ) := by
    have h1 : evalFormulaSteps φ * 2 ^ (B / 18) ≤ 3 * (n + 1) * P * 2 ^ n := by
      calc evalFormulaSteps φ * 2 ^ (B / 18)
          ≤ (evalFormulaSteps φ + 1) * 2 ^ (B / 18) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ 3 * (J + 1) * P * 2 ^ n := hnat
        _ ≤ 3 * (n + 1) * P * 2 ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hJ_le 1)))
    exact_mod_cast h1
  have hstep_r : (evalFormulaSteps φ : ℝ) * (2 : ℝ) ^ (μ * (n : ℝ)) ≤
      ((3 * (n + 1) * P : Nat) : ℝ) * (2 : ℝ) ^ (n : ℝ) := by
    have h2n_eq : ((2 ^ n : Nat) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    calc (evalFormulaSteps φ : ℝ) * (2 : ℝ) ^ (μ * (n : ℝ))
        ≤ (evalFormulaSteps φ : ℝ) * ((2 ^ (B / 18) : Nat) : ℝ) :=
          mul_le_mul_of_nonneg_left h2pow_le (Nat.cast_nonneg _)
      _ ≤ ((3 * (n + 1) * P : Nat) : ℝ) * ((2 ^ n : Nat) : ℝ) := hnat_r
      _ = ((3 * (n + 1) * P : Nat) : ℝ) * (2 : ℝ) ^ (n : ℝ) := by rw [h2n_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (μ * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨hμ0, hμ1, hsound, hcomp, ?_⟩
  rw [show (1 - μ) * (n : ℝ) = (n : ℝ) - μ * (n : ℝ) by ring, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    mul_div_assoc', le_div_iff₀ h2pos]
  exact hstep_r

/-- **Theorem 1.1 (`st12_theorem1_1_b2form_sat`, Direct `FMP82FullBasisFormulaCore.B2Form` SAT):**
Direct wrapper applying `Fact 2.1` (`ofB2Form`) and `st12_theorem1_1_sat_time_real` to any full-basis
`B2Form n` of leaf size `≤ c0 * n`. -/
theorem st12_theorem1_1_b2form_sat {n c0 : Nat} (hc0 : 1 ≤ c0) (F : B2Form n)
    (hcap : (F.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ))
    (hn : 108 * ((8 * c0 : Nat) : ℚ) ≤ st12Alpha c0 * (n : ℚ)) :
    let φ := ofB2Form F
    let μ := st12SavingsExp c0
    let P := (F.gateCount + F.totalLeaves) + (F.gateCount + F.totalLeaves + 1) ^ 2 * (n + 1) + 1
    0 < μ ∧ μ < 1 ∧
    (∀ x, evalFormula φ = some x → F.eval x = true) ∧
    ((∃ x, F.eval x = true) → (evalFormula φ).isSome = true) ∧
    ((evalFormulaSteps φ : ℝ) ≤ ((3 * (n + 1) * P : Nat) : ℝ) * (2 : ℝ) ^ ((1 - μ) * (n : ℝ))) := by
  intro φ μ P
  obtain ⟨hev, hls, hnc⟩ := st12_fact2_1_b2_to_st F
  have hcap' : (φ.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ) := (Nat.cast_le.mpr hls).trans hcap
  obtain ⟨hμ0, hμ1, hsound, hcomp, htime⟩ := st12_theorem1_1_sat_time_real hc0 φ hcap' hn
  have hP_le : ((3 * (n + 1) * (φ.nodeCount + (φ.nodeCount + 1) ^ 2 * (n + 1) + 1) : Nat) : ℝ) ≤
      ((3 * (n + 1) * P : Nat) : ℝ) := by
    have hnat : φ.nodeCount + (φ.nodeCount + 1) ^ 2 * (n + 1) + 1 ≤ P :=
      Nat.add_le_add_right
        (Nat.add_le_add hnc (Nat.mul_le_mul_right (n + 1)
          (Nat.pow_le_pow_left (Nat.add_le_add_right hnc 1) 2))) 1
    exact_mod_cast Nat.mul_le_mul_left (3 * (n + 1)) hnat
  refine ⟨hμ0, hμ1, fun x hx => by rw [← hev x]; exact hsound x hx,
    fun ⟨x, hx⟩ => hcomp ⟨x, by rw [hev x]; exact hx⟩,
    htime.trans (mul_le_mul_of_nonneg_right hP_le (Real.rpow_nonneg (by norm_num) _))⟩

/-! ### Deep-Leaf Subcube Measure Tail Bound (`§4` Average-Case Hardness Bridge) -/

/-- Sum of subcube sizes `2 ^ |A|` over all leaves of `t` at depth strictly exceeding `D`. -/
def deepLeafSubcubeWeight {n : Nat} (d D : Nat) : CompTree n → Nat
  | .leaf _ _ _ A => if D < d then 2 ^ A.card else 0
  | .branch _ _ _ _ _ l r => deepLeafSubcubeWeight (d + 1) D l + deepLeafSubcubeWeight (d + 1) D r

private theorem deepLeafSubcubeWeight_eq_leavesAux {n : Nat} (D : Nat) (t : CompTree n) :
    ∀ pref : List (Fin n × Bool),
      deepLeafSubcubeWeight pref.length D t =
        (((t.leavesAux pref).filter fun e => D < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum := by
  induction t with
  | leaf lbl ψ s A =>
      intro pref
      by_cases h : D < pref.length <;> simp [deepLeafSubcubeWeight, CompTree.leavesAux, h]
  | branch lbl φ s A v l r ihl ihr =>
      intro pref
      simp only [deepLeafSubcubeWeight, CompTree.leavesAux, List.filter_append, List.map_append, List.sum_append]
      rw [← ihl ((v, false) :: pref), ← ihr ((v, true) :: pref)]; rfl

private theorem deepLeafSubcubeWeight_le_two_pow {n c0 : Nat} :
    ∀ (d D : Nat) (t : CompTree n), ValidCompTree c0 t →
      deepLeafSubcubeWeight d D t ≤ 2 ^ t.rem.card := by
  intro d D t; induction t generalizing d with
  | leaf _ _ _ A =>
      intro _; dsimp only [deepLeafSubcubeWeight, CompTree.rem]
      split_ifs <;> simp
  | branch _ _ _ A v l r ihl ihr =>
      intro hv
      obtain ⟨hvA, hrl, hrr, hA2, _, _, hvl, hvr⟩ := hv.nodeSpec
      have hl := ihl (d + 1) hvl; have hr := ihr (d + 1) hvr
      rw [hrl, Finset.card_erase_of_mem hvA] at hl
      rw [hrr, Finset.card_erase_of_mem hvA] at hr
      have hpow : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
        conv_lhs => rw [show A.card = (A.card - 1) + 1 by omega, pow_succ, mul_comm]
      dsimp only [deepLeafSubcubeWeight, CompTree.rem]; rw [hpow]; omega

private theorem deepLeafSubcubeWeight_le_badPadded {n c0 : Nat} :
    ∀ (k d m_rem : Nat) (t : CompTree n),
      ValidCompTree c0 t → t.rem.card = m_rem → k ≤ m_rem →
      deepLeafSubcubeWeight d (d + k) t ≤
        (Finset.univ.filter fun π : Fin k → Bool => (t.followPadded π).height ≠ 0).card *
          2 ^ (m_rem - k) := by
  classical
  intro k; induction k with
  | zero =>
      intro d m_rem t hv hrm _
      simp only [Nat.add_zero, Nat.sub_zero]
      cases t with
      | leaf _ _ _ _ => simp [deepLeafSubcubeWeight]
      | branch lbl φ s A v l r =>
          have hcard1 : (Finset.univ.filter fun π : Fin 0 → Bool =>
              ((CompTree.branch lbl φ s A v l r).followPadded π).height ≠ 0).card = 1 := by
            have hEq : (Finset.univ.filter fun π : Fin 0 → Bool =>
                ((CompTree.branch lbl φ s A v l r).followPadded π).height ≠ 0) = Finset.univ := by
              ext π; simp [CompTree.followPadded, CompTree.height]
            rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp
          rw [hcard1, one_mul, ← hrm]
          exact deepLeafSubcubeWeight_le_two_pow d d _ hv
  | succ k ih =>
      intro d m_rem t hv hrm hkm
      cases t with
      | leaf _ _ _ _ =>
          have hnot : ¬ d + (k + 1) < d := by omega
          simp [deepLeafSubcubeWeight, hnot]
      | branch lbl φ s A v l r =>
          obtain ⟨hvA, hrl, hrr, _, _, _, hvl, hvr⟩ := hv.nodeSpec
          dsimp only [CompTree.rem] at hrm
          have hcl : l.rem.card = m_rem - 1 := by rw [hrl, Finset.card_erase_of_mem hvA, hrm]
          have hcr : r.rem.card = m_rem - 1 := by rw [hrr, Finset.card_erase_of_mem hvA, hrm]
          have hl := ih (d + 1) (m_rem - 1) l hvl hcl (by omega)
          have hr := ih (d + 1) (m_rem - 1) r hvr hcr (by omega)
          have hdk : d + 1 + k = d + (k + 1) := by omega
          have hsub : m_rem - 1 - k = m_rem - (k + 1) := by omega
          rw [hdk, hsub] at hl hr
          have hcard_split :
              (Finset.univ.filter fun π : Fin (k + 1) → Bool =>
                ((CompTree.branch lbl φ s A v l r).followPadded π).height ≠ 0).card =
              (Finset.univ.filter fun π' : Fin k → Bool => (l.followPadded π').height ≠ 0).card +
              (Finset.univ.filter fun π' : Fin k → Bool => (r.followPadded π').height ≠ 0).card := by
            have hsum_card : ∀ {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p],
                (Finset.univ.filter p).card = ∑ a : α, if p a then 1 else 0 := fun p => by
              simp [Finset.sum_boole]
            rw [hsum_card, hsum_card, hsum_card, sum_fin_succ_bool]
            have hfl : ∀ π' : Fin k → Bool,
                (CompTree.branch lbl φ s A v l r).followPadded (Fin.cons false π') = l.followPadded π' := fun π' => by
              simp [CompTree.followPadded, CompTree.stepPadded, Fin.cons_zero, Fin.cons_succ]
            have hfr : ∀ π' : Fin k → Bool,
                (CompTree.branch lbl φ s A v l r).followPadded (Fin.cons true π') = r.followPadded π' := fun π' => by
              simp [CompTree.followPadded, CompTree.stepPadded, Fin.cons_zero, Fin.cons_succ]
            simp only [hfl, hfr]
          dsimp only [deepLeafSubcubeWeight]
          rw [hcard_split, Nat.add_mul]
          exact Nat.add_le_add hl hr

/-- **Deep-Leaf Subcube Measure Tail Bound (`st12_deep_leaf_measure_bound`, `[ST12-E5b]`):**
For `t = buildCompTree φ` with `L(φ) ≤ c0 * n` and `3 * (8 * c0) ≤ st12Alpha c0 * n`, the total
measure of leaves at depth `> D` (and a fortiori at depth `> D + β`) satisfies
`∑_{e ∈ t.leaves, D < d(e)} 2 ^ |e.rem| * 2 ^ (B / 18) ≤ J * 2 ^ n`. -/
theorem st12_deep_leaf_measure_bound {n c0 : Nat} (hc0 : 1 ≤ c0) (φ : STForm n)
    (hcap : (φ.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ))
    (hn : 3 * ((8 * c0 : Nat) : ℚ) ≤ st12Alpha c0 * (n : ℚ)) :
    let α := st12Alpha c0
    let β := 8 * c0
    let D := β * st12Steps α β n
    let B := st12BlockSize α β n
    let J := st12NumBlocks α β n
    let t := buildCompTree φ
    (((t.leaves.filter fun e => D < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum) * 2 ^ (B / 18) ≤
      J * 2 ^ n ∧
    (((t.leaves.filter fun e => D + β < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum) * 2 ^ (B / 18) ≤
      J * 2 ^ n := by
  classical
  intro α β D B J t
  obtain ⟨hv, hrem, _, _, _⟩ := valid_buildCompTree hc0 φ hcap
  have hrem_card : t.rem.card = n := by rw [hrem, Finset.card_univ, Fintype.card_fin]
  have hα0 : 0 < α := by
    have hδ0 : 0 < st12Delta c0 := by dsimp only [st12Delta]; positivity
    dsimp only [α, st12Alpha]; positivity
  have hα4 : α ≤ 1 / 4 := by
    have hδ2 : st12Delta c0 ≤ 1 / 2 := by
      dsimp only [st12Delta]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hc1 : (1 : ℚ) ≤ (c0 : ℚ) := by exact_mod_cast hc0
      linarith
    have hδ0 : 0 ≤ st12Delta c0 := by dsimp only [st12Delta]; positivity
    have he1 : 1 ≤ 3 * (8 * c0) * (8 * c0 ^ 2) := by nlinarith
    have hpow : (st12Delta c0) ^ (3 * (8 * c0) * (8 * c0 ^ 2)) ≤ 1 / 2 :=
      (pow_le_pow_left₀ hδ0 hδ2 _).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) he1).trans (by rw [pow_one]))
    dsimp only [α, st12Alpha]; linarith
  obtain ⟨_, _, _, _, hDn, _, _, _, _⟩ := st12_block_params_valid hα0 hα4 (by omega) hn
  have h1 : (((t.leaves.filter fun e => D < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum) * 2 ^ (B / 18) ≤
      J * 2 ^ n := by
    have hEq := deepLeafSubcubeWeight_eq_leavesAux D t []
    simp only [List.length_nil] at hEq
    dsimp only [CompTree.leaves]
    rw [← hEq]
    have hle := deepLeafSubcubeWeight_le_badPadded D 0 n t hv hrem_card hDn.le
    rw [Nat.zero_add] at hle
    have hcard_eq : (Finset.univ.filter fun π : Fin D → Bool => (t.followPadded π).height ≠ 0).card =
        (Finset.univ.filter fun W : Fin (st12Steps α β n) → Fin β → Bool => (t.followChunks W).height ≠ 0).card := by
      refine Finset.card_bij (fun π _ => (chunksEquiv (st12Steps α β n) β).symm π) ?_ ?_ ?_
      · intro π hπ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← followPadded_chunksToPath]
        have hr := (chunksEquiv (st12Steps α β n) β).apply_symm_apply π
        change (t.followPadded ((chunksEquiv (st12Steps α β n) β) ((chunksEquiv (st12Steps α β n) β).symm π))).height
          ≠ 0
        rw [hr]; exact (Finset.mem_filter.mp hπ).2
      · intro a _ b _ h; exact (chunksEquiv (st12Steps α β n) β).symm.injective h
      · intro W hW
        refine ⟨chunksEquiv (st12Steps α β n) β W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (chunksEquiv (st12Steps α β n) β).symm_apply_apply W⟩
        change (t.followPadded (chunksToPath W)).height ≠ 0
        rw [followPadded_chunksToPath]; exact (Finset.mem_filter.mp hW).2
    rw [hcard_eq] at hle
    have hbad_sub : (Finset.univ.filter fun W : Fin (st12Steps α β n) → Fin β → Bool =>
          (t.followChunks W).height ≠ 0) ⊆
        Finset.univ.filter fun W : Fin (st12Steps α β n) → Fin β → Bool =>
          ¬ (4 * (t.followChunks W).amort < 3 * ((n - D : Nat) : ℚ)) := by
      intro W hW
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ W, fun hgood => ?_⟩
      obtain ⟨hvF, hrmF, _⟩ := st12_lemma3_5_depth_d_shrink c0 hc0 hv hDn (Or.inl hrem_card) W
      exact (Finset.mem_filter.mp hW).2 (good_depth_d_height_zero hvF hrmF hgood)
    have hbad_tail := (Nat.mul_le_mul_right (2 ^ (B / 18)) (Finset.card_le_card hbad_sub)).trans
      (st12_lemma3_6_good_depth_d hc0 hv hrem_card hn)
    have hpow : 2 ^ D * 2 ^ (n - D) = 2 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (show D ≤ n from hDn.le)]
    calc deepLeafSubcubeWeight 0 D t * 2 ^ (B / 18)
        ≤ ((Finset.univ.filter fun W : Fin (st12Steps α β n) → Fin β → Bool =>
              (t.followChunks W).height ≠ 0).card * 2 ^ (n - D)) * 2 ^ (B / 18) :=
            Nat.mul_le_mul_right _ hle
      _ = ((Finset.univ.filter fun W : Fin (st12Steps α β n) → Fin β → Bool =>
              (t.followChunks W).height ≠ 0).card * 2 ^ (B / 18)) * 2 ^ (n - D) := by ring
      _ ≤ (J * 2 ^ D) * 2 ^ (n - D) := Nat.mul_le_mul_right _ hbad_tail
      _ = J * (2 ^ D * 2 ^ (n - D)) := by ring
      _ = J * 2 ^ n := by rw [hpow]
  have hmono : (((t.leaves.filter fun e => D + β < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum) ≤
      (((t.leaves.filter fun e => D < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum) := by
    have haux : ∀ (l : List (List (Fin n × Bool) × STCaseLabel × STForm n × Finset (Fin n))),
        ((l.filter fun e => D + β < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum ≤
        ((l.filter fun e => D < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl iht =>
          by_cases h1 : D + β < hd.1.length
          · have h2 : D < hd.1.length := by omega
            simp only [List.filter_cons, h1, h2, decide_true, List.map_cons, List.sum_cons]
            exact Nat.add_le_add_left iht _
          · by_cases h2 : D < hd.1.length
            · simp only [List.filter_cons, h1, h2, decide_false, decide_true, List.map_cons, List.sum_cons]
              exact iht.trans (Nat.le_add_left _ _)
            · simp only [List.filter_cons, h1, h2, decide_false]; exact iht
    exact haux t.leaves
  exact ⟨h1, (Nat.mul_le_mul_right _ hmono).trans h1⟩

end PNP.ST12AmortizedShrinkAndSATTheorem
