/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import PNP.Remscrim16HilbertRegCore

/-!
# Remscrim (2016): Majority, Lucas mod 2, RFS Promise Trees, and `GIP` Versatility

This module implements Sections 3 (`Lemma 5`), 5.1, and 5.2 (`Lemmas 10–18`) of
Zachary Remscrim, *"The Hilbert Function, Algebraic Extractors, and Recursive Fourier Sampling"*,
*FOCS* 2016 (`doi:10.1109/focs.2016.29`) / *ECCC* `TR16-020`.

## Main Results

1. **Majority versatility (`Section 3`, `Lemma 5`) and `𝔽_2` Lucas polynomial (`Section 5.2`, `Lemma 11`):**
   - `lemma5_maj_versatile`: for `1 ≤ n`, `MAJ n` is versatile (`reg(MAJ⁻¹(0)), reg(MAJ⁻¹(1)) ≤ n / 2`),
     with exact equality `(n - 1) / 2` for odd `n` (`odd_maj_reg_eq`).
   - `zmod2_choose_eq_one_iff`: self-contained `𝔽_2` Lucas theorem modulo `2`, giving
     `(Nat.choose w j : ZMod 2) = 1 ↔ j &&& w = j` (`0`-BB, no Kummer external dependency).
   - `lemma11_maj_poly_eq` & `lemma11_maj_two_pow_sub_one`: explicit multilinear representation of
     `MAJ n` and exact degree collapse to `elemSymFun n ((n + 1) / 2)` when `n = 2^k - 1` (`1 ≤ k`).
2. **Recursive Fourier Sampling (`Section 5.1`) and regularity lower bound (`Lemma 10`):**
   - Inductive dimension `rfsDim n h = n * 2^((h-1)n)`, subtree projections `childSlice`, explicit
     root secret `rootSecret`, promise `rfsUp`, preimages `rfsU0` / `rfsU1`, and total evaluator
     `rfsEval`.
   - `lemma10_rfs_reg_lower_bound`: guarded (`1 ≤ n`, `1 ≤ h`, `1 ≤ mldeg g`), proving
     `rfsRegP n (mldeg g) h ≤ reg (rfsUp g h)` and `rfsReg0 n (mldeg g) h ≤ reg (rfsUb g n h)`
     via `lemma2_a_add_reg_eq` and `rfsEvalPoly`.
3. **Majority RFS versatility (`Lemmas 12–15`):**
   - `lemma12_oneHat_mem_iff`: `1̂_h` XOR symmetry between `rfsU0 (majFun n) h` and `rfsU1 (majFun n) h`.
   - `lemma13_maj_SM_eq`: `SM (rfsU0 (majFun n) h) = SM (rfsU1 (majFun n) h)` via `lm_comp_xor`.
   - `lemma14_maj_reg_le`: inductive upper bound on `reg (rfsUp)` and `reg (rfsU0)` / `reg (rfsU1)`.
   - `lemma15_rfs_maj_versatile`: for `n = 2^k - 1` (`1 ≤ k, 1 ≤ h`), `rfsEval (majFun n) h` is
     `((n + 1) / 2)^h`-versatile on `rfsUp (majFun n) h`, which is critical.
4. **Well-mixed functions and `GIP` (`Lemmas 16–18`):**
   - `IsWellMixed` (explicitly guarded by `1 ≤ mldeg g`).
   - `lemma16_wellMixed_reg_le`: upper bounds for `rfsU0`, `rfsU1`, and `rfsUp` when `g` is well-mixed.
   - `lemma17_wellMixed_versatile_and_critical`: `d^h`-versatility and criticality (repairing the
     paper's `n d^{h-1} + (n - d) d^{h-1}` sign typo to `n d^{h-1} - (n - d) d^{h-1} = d^h`).
   - `lemma18_gip_wellMixed` & `lemma18_gip_versatile_and_critical`: `gipFun n d` is well-mixed
     whenever `1 ≤ d`, `d ∣ n`, and `n ≥ d * (2 ^ (d ^ 2) + d - 1)`, yielding `d^h`-versatility
     and criticality for `RFS_{n,h}^{GIP_{n,d}}`.
-/

set_option autoImplicit false

namespace PNP.Remscrim16RFSVersatilityCore

open PNP.Smol93HilbertDimensionCore
open PNP.Remscrim16HilbertRegCore

/-! ## Section 1: Majority (`MAJ`), `Lemma 5`, `𝔽_2` Lucas, & `Lemma 11` -/

/-- Hamming weight `wt(x) = |{i : x i = true}|` of `x : Cube n`. -/
def hammingWeight {n : ℕ} (x : Cube n) : ℕ :=
  (supportBool x).card

/-- Majority function `MAJ n : Cube n → ZMod 2`, returning `1` iff `wt(x) ≥ (n + 1) / 2`. -/
def majFun (n : ℕ) : FuncSpace (ZMod 2) n :=
  fun x => if (n + 1) / 2 ≤ hammingWeight x then 1 else 0

/-- Bitwise complement flips Hamming weight from `wt(x)` to `n - wt(x)`. -/
theorem hammingWeight_not {n : ℕ} (x : Cube n) :
    hammingWeight (fun i => !x i) = n - hammingWeight x := by
  have hcomp : supportBool (fun i => !x i) = (supportBool x)ᶜ := by
    ext i
    simp [supportBool]
  unfold hammingWeight
  rw [hcomp, Finset.card_compl, Fintype.card_fin]

-- Multilinear support representation over `ZMod 2`: `f = ∑ T ∈ mlSupport f, monomialFun T`.
private theorem sum_mlSupport_monomialFun {m : ℕ} (f : FuncSpace (ZMod 2) m) :
    f = ∑ T ∈ mlSupport f, monomialFun (ZMod 2) T := by
  funext x
  have h := congrFun (sum_mlCoeff_smul_monomialFun f) x
  have hterm : ∀ T : Finset (Fin m),
      (mlCoeff f T • monomialFun (ZMod 2) T) x =
        if T ∈ mlSupport f then monomialFun (ZMod 2) T x else 0 := by
    intro T
    by_cases hT : T ∈ mlSupport f
    · have h1 : mlCoeff f T = 1 :=
        (zmod2_eq_zero_or_one (mlCoeff f T)).resolve_left (by simpa [mlSupport] using hT)
      simp [hT, h1]
    · have h0 : mlCoeff f T = 0 := not_not.mp (by simpa [mlSupport] using hT)
      simp [hT, h0]
  rw [← h, Finset.sum_apply, Finset.sum_congr rfl fun T _ => hterm T, ← Finset.sum_filter,
    Finset.sum_apply]
  congr 1; ext T; simp

-- Every `ZMod 2` multilinear monomial is nonzero (evaluates to `1` on `indicatorVec T`).
private theorem monomialFun_zmod2_ne_zero {n : ℕ} (T : Finset (Fin n)) :
    monomialFun (ZMod 2) T ≠ 0 := by
  intro hz
  have h1 : monomialFun (ZMod 2) T (indicatorVec T) = 0 := by rw [hz]; rfl
  simp [monomialFun_indicatorVec] at h1

-- Product of single-variable monomials `monomialFun (ZMod 2) {i}` over `S` is `monomialFun (ZMod 2) S`.
private theorem prod_monomialFun_singleton {n : ℕ} (S : Finset (Fin n)) :
    (∏ i ∈ S, monomialFun (ZMod 2) {i}) = monomialFun (ZMod 2) S := by
  induction S using Finset.induction_on with
  | empty => simp [monomialFun_empty]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.insert_eq, monomialFun_mul]

-- Generalized product-of-shifted-variables leading monomial: `lm (∏ i ∈ T, (x_i + c i)) = T`.
private theorem lm_prod_var_add_const {n : ℕ} (T : Finset (Fin n)) (c : Fin n → ZMod 2) :
    let q : FuncSpace (ZMod 2) n := fun x => ∏ i ∈ T, (monomialFun (ZMod 2) {i} x + c i)
    q ≠ 0 ∧ lm q = T := by
  intro q
  have hprod : ∀ x : Cube n, q x =
      ∑ S ∈ T.powerset, ((∏ i ∈ T \ S, c i) • monomialFun (ZMod 2) S) x := by
    intro x
    simp only [q, Finset.prod_add, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hpm := congrFun (prod_monomialFun_singleton S) x
    rw [Finset.prod_apply] at hpm
    rw [hpm, mul_comm]
  have hcoeff : ∀ U : Finset (Fin n),
      mlCoeff q U = if U ⊆ T then ∏ i ∈ T \ U, c i else 0 := by
    intro U
    have hsum_all : q = ∑ S : Finset (Fin n),
        (if S ⊆ T then ∏ i ∈ T \ S, c i else 0) • monomialFun (ZMod 2) S := by
      funext x
      have hrhs : ∀ S : Finset (Fin n),
          ((if S ⊆ T then ∏ i ∈ T \ S, c i else 0) • monomialFun (ZMod 2) S) x =
            if S ⊆ T then ((∏ i ∈ T \ S, c i) • monomialFun (ZMod 2) S) x else 0 := by
        intro S; by_cases hS : S ⊆ T <;> simp [hS]
      rw [hprod x]
      conv_rhs => rw [Finset.sum_apply, Finset.sum_congr rfl fun S _ => hrhs S, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext S; simp [Finset.mem_powerset]) fun _ _ => rfl
    exact mlCoeff_eq_of_eq_sum _ hsum_all U
  have hT_mem : T ∈ mlSupport q := by simp [mlSupport, hcoeff T]
  have hne : q ≠ 0 := (mlSupport_nonempty_iff q).mp ⟨T, hT_mem⟩
  refine ⟨hne, (lm_eq_iff hne T).mpr ⟨hT_mem, fun U hU => ?_⟩⟩
  have hUT : U ⊆ T := by by_contra hnot; simp [mlSupport, hcoeff U, hnot] at hU
  exact termCode_le_of_subset hUT

/-- Leading monomial of `∏ i ∈ T, (x_i + 1)` over `ZMod 2` is `T`. -/
theorem lm_prod_var_add_one {n : ℕ} (T : Finset (Fin n)) :
    let q : FuncSpace (ZMod 2) n := fun x => ∏ i ∈ T, (monomialFun (ZMod 2) {i} x + 1)
    q ≠ 0 ∧ lm q = T :=
  lm_prod_var_add_const T (fun _ => 1)

-- XOR bijection preserves leading-monomial ideals via `lm_comp_xor`.
private theorem lm_eq_of_xor_equiv {m : ℕ} {A B : Finset (Cube m)} (c : Cube m)
    (hAB : ∀ x, x ∈ A ↔ (fun i => Bool.xor (x i) (c i)) ∈ B) :
    LM A = LM B := by
  have hone : ∀ (X Y : Finset (Cube m)),
      (∀ x, x ∈ Y ↔ (fun i => Bool.xor (x i) (c i)) ∈ X) → LM X ⊆ LM Y := by
    intro X Y hXY T hT
    simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    rcases hT with ⟨q, hqX, hq0, hqlm⟩
    refine ⟨fun x => q (fun i => Bool.xor (x i) (c i)),
      fun x hx => hqX _ ((hXY x).mp hx), fun hz => hq0 ?_, by rw [lm_comp_xor, hqlm]⟩
    funext x
    have hzx := congrFun hz (fun i => Bool.xor (x i) (c i))
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hzx
    exact hzx
  apply Finset.Subset.antisymm
  · refine hone A B fun x => ?_
    have hinv := hAB (fun i => Bool.xor (x i) (c i))
    have hxx : (fun i => Bool.xor (Bool.xor (x i) (c i)) (c i)) = x := by
      funext i; simp
    rw [hxx] at hinv
    exact hinv.symm
  · exact hone B A hAB

/-- Upper bound on the regularities of `MAJ⁻¹(0)` and `MAJ⁻¹(1)`: both are at most `n / 2`. -/
theorem lemma5_maj_preimage_le (n : ℕ) :
    reg (Finset.univ.filter (fun x : Cube n => majFun n x = 0)) ≤ n / 2 ∧
    reg (Finset.univ.filter (fun x : Cube n => majFun n x = 1)) ≤ n / 2 := by
  let U₀ := Finset.univ.filter (fun x : Cube n => majFun n x = 0)
  let U₁ := Finset.univ.filter (fun x : Cube n => majFun n x = 1)
  constructor
  · rw [lemma1_reg_eq_sup_SM]
    apply Finset.sup_le
    intro T hT
    by_contra hgt
    have hlt : n / 2 < T.card := lt_of_not_ge hgt
    have hmaj : (n + 1) / 2 ≤ T.card := by omega
    have hvan : monomialFun (ZMod 2) T ∈ vanishingIdeal U₀ := by
      intro x hx
      have hx0 : majFun n x = 0 := (Finset.mem_filter.mp hx).2
      have hwt : hammingWeight x < (n + 1) / 2 := by
        by_contra hge
        have hle : (n + 1) / 2 ≤ hammingWeight x := le_of_not_gt hge
        simp [majFun, hle] at hx0
      rw [monomialFun_eq_ite]
      split_ifs with hsub
      · have hcard : T.card ≤ hammingWeight x :=
          Finset.card_le_card (fun i hi => by simp [supportBool, hsub i hi])
        omega
      · rfl
    have hlm : T ∈ LM U₀ := by
      simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨monomialFun (ZMod 2) T, hvan, monomialFun_zmod2_ne_zero T, lm_monomialFun T⟩
    simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and] at hT
    exact hT hlm
  · rw [lemma1_reg_eq_sup_SM]
    apply Finset.sup_le
    intro T hT
    by_contra hgt
    have hlt : n / 2 < T.card := lt_of_not_ge hgt
    let q : FuncSpace (ZMod 2) n := fun x => ∏ i ∈ T, (monomialFun (ZMod 2) {i} x + 1)
    have hvan : q ∈ vanishingIdeal U₁ := by
      intro x hx
      have hx1 : majFun n x = 1 := (Finset.mem_filter.mp hx).2
      have hwt : (n + 1) / 2 ≤ hammingWeight x := by
        by_contra hlt'
        simp [majFun, hlt'] at hx1
      have hzeros : (supportBool x)ᶜ.card ≤ n / 2 := by
        rw [Finset.card_compl, Fintype.card_fin]
        change n - hammingWeight x ≤ n / 2
        omega
      have hnot_sub : ¬ T ⊆ (supportBool x)ᶜ := by
        intro hsub
        have := le_trans (Finset.card_le_card hsub) hzeros
        omega
      rcases Finset.not_subset.mp hnot_sub with ⟨i, hiT, hinot⟩
      have hxi : x i = true := by
        by_contra hne
        exact hinot (Finset.mem_compl.mpr (by simp [supportBool, hne]))
      apply Finset.prod_eq_zero hiT
      simp [monomialFun_eq_ite, hxi, zmod2_add_self]
    rcases lm_prod_var_add_one T with ⟨hq0, hqlm⟩
    have hlm : T ∈ LM U₁ := by
      simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, hvan, hq0, hqlm⟩
    simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and] at hT
    exact hT hlm

/-- **`Lemma 5` (Majority is Versatile, guarded `1 ≤ n`):**
For any positive integer `n ≥ 1`, `MAJ n` is versatile. -/
theorem lemma5_maj_versatile (n : ℕ) (_hn : 1 ≤ n) : IsVersatile (majFun n) :=
  (lemma4_versatile_iff_reg (majFun n)).mpr (lemma5_maj_preimage_le n)

/-- For odd `n`, `MAJ n (x ⊕ 1) = 1 + MAJ n x`. -/
theorem majFun_not_of_odd {n : ℕ} (hodd : Odd n) (x : Cube n) :
    majFun n (fun i => !x i) = 1 + majFun n x := by
  rcases hodd with ⟨k, rfl⟩
  have hwt := hammingWeight_not x
  unfold majFun
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv, hwt]
  by_cases hle : k + 1 ≤ hammingWeight x
  · have hle' : hammingWeight x ≤ 2 * k + 1 := by
      simpa [hammingWeight] using Finset.card_le_univ (supportBool x)
    have hneg : ¬ k + 1 ≤ 2 * k + 1 - hammingWeight x := by omega
    simp [hle, hneg, zmod2_add_self]
  · have hpos : k + 1 ≤ 2 * k + 1 - hammingWeight x := by omega
    simp [hle, hpos]

/-- Exact standard-monomial and regularity equality for odd `n`:
`reg (MAJ⁻¹(0)) = n / 2` and `reg (MAJ⁻¹(1)) = n / 2`. -/
theorem odd_maj_reg_eq {n : ℕ} (hodd : Odd n) :
    reg (Finset.univ.filter (fun x : Cube n => majFun n x = 0)) = n / 2 ∧
    reg (Finset.univ.filter (fun x : Cube n => majFun n x = 1)) = n / 2 := by
  let U₀ := Finset.univ.filter (fun x : Cube n => majFun n x = 0)
  let U₁ := Finset.univ.filter (fun x : Cube n => majFun n x = 1)
  have hupper := lemma5_maj_preimage_le n
  have hdiv_lt : n / 2 < (n + 1) / 2 := by
    rcases hodd with ⟨k, rfl⟩; omega
  have hlow0 : ∀ T : Finset (Fin n), T.card ≤ n / 2 → T ∈ SM U₀ := by
    intro T hT
    simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and, LM, Finset.mem_filter]
    rintro ⟨q, hqU₀, hq0, hqlm⟩
    have hqdeg : mldeg q ≤ n / 2 := by
      rw [← card_lm_eq_mldeg, hqlm]; exact hT
    have hne_supp : (mlSupport q).Nonempty := (mlSupport_nonempty_iff q).mpr hq0
    rcases Finset.exists_min_image (mlSupport q) Finset.card hne_supp with ⟨S, hSq, hSmin⟩
    have hScard : S.card ≤ n / 2 := le_trans (Finset.le_sup (f := Finset.card) hSq) hqdeg
    have hx_mem : indicatorVec S ∈ U₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hwtS : hammingWeight (indicatorVec S) = S.card := by
        simp [hammingWeight, supportBool_indicatorVec]
      unfold majFun
      have hnot : ¬ (n + 1) / 2 ≤ hammingWeight (indicatorVec S) := by omega
      simp [hnot]
    have hq_zero := hqU₀ (indicatorVec S) hx_mem
    have hq_one : q (indicatorVec S) = 1 := by
      have hsupp : q (indicatorVec S) =
          ∑ U ∈ mlSupport q, monomialFun (ZMod 2) U (indicatorVec S) := by
        simpa [Finset.sum_apply] using congrFun (sum_mlSupport_monomialFun q) (indicatorVec S)
      have hsingle : (∑ U ∈ mlSupport q, monomialFun (ZMod 2) U (indicatorVec S)) = 1 := by
        have hterm : ∀ U ∈ mlSupport q,
            monomialFun (ZMod 2) U (indicatorVec S) = if U = S then 1 else 0 := by
          intro U hUq
          rw [monomialFun_indicatorVec]
          by_cases hEq : U = S
          · subst hEq; simp
          · have hnot_sub : ¬ U ⊆ S := fun hsub => by
              have hle := hSmin U hUq
              exact hEq (Finset.eq_of_subset_of_card_le hsub hle)
            simp [hnot_sub, hEq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [hSq]
      rw [hsupp, hsingle]
    rw [hq_zero] at hq_one
    exact zero_ne_one hq_one
  have hle_dim : n / 2 ≤ n := Nat.div_le_self n 2
  rcases Finset.exists_subset_card_eq (by simpa using hle_dim : n / 2 ≤ (Finset.univ : Finset (Fin n)).card)
    with ⟨T₀, _, hT₀_card⟩
  have hreg0 : reg U₀ = n / 2 :=
    le_antisymm hupper.1 (by rw [← hT₀_card, lemma1_reg_eq_sup_SM]; exact Finset.le_sup (hlow0 T₀ (le_of_eq hT₀_card)))
  have hLM_eq : LM U₀ = LM U₁ := by
    refine lm_eq_of_xor_equiv (fun _ : Fin n => true) fun x => ?_
    simp only [U₀, U₁, Finset.mem_filter, Finset.mem_univ, true_and]
    have hxor : (fun i => Bool.xor (x i) true) = fun i => !x i := by funext i; simp
    rw [hxor, majFun_not_of_odd hodd]
    rcases zmod2_eq_zero_or_one (majFun n x) with h | h <;> simp [h, zmod2_add_self]
  have hSM_eq : SM U₀ = SM U₁ := by simp [SM, hLM_eq]
  have hreg1 : reg U₁ = reg U₀ := by rw [lemma1_reg_eq_sup_SM, lemma1_reg_eq_sup_SM, hSM_eq]
  exact ⟨hreg0, hreg1.trans hreg0⟩

-- Two-step Pascal identity modulo 2: `C(2a, 2b) ≡ C(a, b)` and `C(2a, 2b+1) ≡ 0 (mod 2)`.
private theorem zmod2_choose_two_mul (a b : ℕ) :
    (Nat.choose (2 * a) (2 * b) : ZMod 2) = (Nat.choose a b : ZMod 2) ∧
    (Nat.choose (2 * a) (2 * b + 1) : ZMod 2) = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      simp [Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (b + 1)),
        Nat.choose_eq_zero_of_lt (Nat.succ_pos b)]
  | @succ a ih =>
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hpasc : ∀ m k : ℕ, (Nat.choose (m + 2) (k + 2) : ZMod 2) =
        (Nat.choose m k : ZMod 2) + (Nat.choose m (k + 2) : ZMod 2) := fun m k => by
      have h1 := Nat.choose_succ_succ (m + 1) (k + 1)
      have h2' := Nat.choose_succ_succ m k
      have h3 := Nat.choose_succ_succ m (k + 1)
      have hnat : Nat.choose (m + 2) (k + 2) =
          Nat.choose m k + 2 * Nat.choose m (k + 1) + Nat.choose m (k + 2) := by
        rw [h1, h2', h3]; ring
      push_cast [hnat]; rw [h2, zero_mul, add_zero]
    constructor
    · cases b with
      | zero => simp
      | succ b =>
        rw [show 2 * (a + 1) = 2 * a + 2 from rfl, show 2 * (b + 1) = 2 * b + 2 from rfl,
          hpasc (2 * a) (2 * b), (ih b).1, show 2 * b + 2 = 2 * (b + 1) from rfl, (ih (b + 1)).1]
        push_cast [Nat.choose_succ_succ a b]; ring
    · cases b with
      | zero =>
        rw [Nat.mul_zero, zero_add, Nat.choose_one_right]; push_cast; rw [h2, zero_mul]
      | succ b =>
        rw [show 2 * (a + 1) = 2 * a + 2 from rfl, show 2 * (b + 1) + 1 = (2 * b + 1) + 2 from rfl,
          hpasc (2 * a) (2 * b + 1), (ih b).2,
          show 2 * b + 1 + 2 = 2 * (b + 1) + 1 from rfl, (ih (b + 1)).2, add_zero]

/-- **Lucas's Theorem modulo 2 (parity decomposition):**
For all `a b : ℕ` and `r s < 2`, `C(2a + r, 2b + s) ≡ C(a, b) * C(r, s) (mod 2)`. -/
theorem zmod2_choose_parity (a b r s : ℕ) (hr : r < 2) (hs : s < 2) :
    (Nat.choose (2 * a + r) (2 * b + s) : ZMod 2) =
      (Nat.choose a b : ZMod 2) * (Nat.choose r s : ZMod 2) := by
  have hr' : r = 0 ∨ r = 1 := by omega
  have hs' : s = 0 ∨ s = 1 := by omega
  rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl
  · simp [(zmod2_choose_two_mul a b).1]
  · simp [(zmod2_choose_two_mul a b).2]
  · cases b with
    | zero => simp
    | succ b =>
      rw [show 2 * (b + 1) = (2 * b + 1) + 1 from rfl, Nat.choose_succ_succ (2 * a) (2 * b + 1)]
      push_cast
      rw [(zmod2_choose_two_mul a b).2, show (2 * b + 1).succ = 2 * (b + 1) from rfl,
        (zmod2_choose_two_mul a (b + 1)).1]
      simp
  · rw [Nat.choose_succ_succ (2 * a) (2 * b)]
    push_cast
    rw [(zmod2_choose_two_mul a b).1, (zmod2_choose_two_mul a b).2]
    simp

/-- **`0`-BB `𝔽_2` Lucas Theorem:**
`C(w, j) ≡ 1 (mod 2)` iff `j` is bitwise dominated by `w` (`j &&& w = j`). -/
theorem zmod2_choose_eq_one_iff (w j : ℕ) :
    (Nat.choose w j : ZMod 2) = 1 ↔ j &&& w = j := by
  suffices h : ∀ s w j : ℕ, w + j ≤ s → ((Nat.choose w j : ZMod 2) = 1 ↔ j &&& w = j) from
    h (w + j) w j le_rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro w j hle
    by_cases hw0 : w = 0
    · subst hw0; cases j <;> simp
    · by_cases hj0 : j = 0
      · subst hj0; simp
      · have hpar := zmod2_choose_parity (w / 2) (j / 2) (w % 2) (j % 2)
          (Nat.mod_lt w (by omega)) (Nat.mod_lt j (by omega))
        rw [Nat.div_add_mod w 2, Nat.div_add_mod j 2] at hpar
        rw [hpar]
        have hmul1 : ∀ x y : ZMod 2, x * y = 1 ↔ x = 1 ∧ y = 1 := fun x y => by
          rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide
        rw [hmul1, ih (w / 2 + j / 2) (by omega) (w / 2) (j / 2) le_rfl]
        have hj1 : j % 2 = 0 ∨ j % 2 = 1 := by omega
        have hw1 : w % 2 = 0 ∨ w % 2 = 1 := by omega
        have hbit : j &&& w = j ↔ (j / 2) &&& (w / 2) = j / 2 ∧ (j % 2) &&& (w % 2) = j % 2 := by
          refine ⟨fun h => ⟨Nat.eq_of_testBit_eq fun k => ?_, ?_⟩, fun ⟨hd, hm⟩ =>
              Nat.eq_of_testBit_eq fun k => ?_⟩
          · rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]
            simpa [Nat.testBit_and] using congrArg (fun m => m.testBit (k + 1)) h
          · have h0 := congrArg (fun m => m.testBit 0) h
            rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
            rcases hj1 with hja | hja <;> rcases hw1 with hwa | hwa <;> simp_all
          · cases k with
            | zero =>
              rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]
              rcases hj1 with hja | hja <;> rcases hw1 with hwa | hwa <;> simp_all
            | succ k =>
              rw [Nat.testBit_and, Nat.testBit_add_one, Nat.testBit_add_one]
              simpa [Nat.testBit_and] using congrArg (fun m => m.testBit k) hd
        have hrem : (Nat.choose (w % 2) (j % 2) : ZMod 2) = 1 ↔ (j % 2) &&& (w % 2) = j % 2 := by
          rcases hj1 with hja | hja <;> rcases hw1 with hwa | hwa <;> simp [hja, hwa]
        rw [hbit, hrem]

-- Bitwise domination `a &&& b = a` implies `a ≤ b` in `ℕ`.
private theorem le_of_and_eq_left {a b : ℕ} (h : a &&& b = a) : a ≤ b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    by_cases ha0 : a = 0
    · subst ha0; exact Nat.zero_le b
    · have hdiv : (a / 2) &&& (b / 2) = a / 2 := Nat.eq_of_testBit_eq fun k => by
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]
        simpa [Nat.testBit_and] using congrArg (fun m => m.testBit (k + 1)) h
      have hle_div := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by omega)) hdiv
      have h0 := congrArg (fun m => m.testBit 0) h
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
      have ha1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb1 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha1 with ha1 | ha1 <;> rcases hb1 with hb1 | hb1 <;> simp_all <;> omega

-- Bitwise domination is transitive.
private theorem and_eq_left_trans {a b c : ℕ} (hab : a &&& b = a) (hbc : b &&& c = b) :
    a &&& c = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  have h1 := congrArg (fun m => m.testBit k) hab
  have h2 := congrArg (fun m => m.testBit k) hbc
  rw [Nat.testBit_and] at h1 h2
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all

/-- `i`-th elementary symmetric multilinear polynomial `e_i` over `ZMod 2`. -/
def elemSymFun (n i : ℕ) : FuncSpace (ZMod 2) n :=
  ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J => J.card = i),
    monomialFun (ZMod 2) J

/-- `elemSymFun n i x` evaluates to `(C(wt(x), i) : ZMod 2)`. -/
theorem elemSymFun_apply (n i : ℕ) (x : Cube n) :
    elemSymFun n i x = (Nat.choose (hammingWeight x) i : ZMod 2) := by
  unfold elemSymFun hammingWeight
  rw [Finset.sum_apply]
  have hterm : ∀ J : Finset (Fin n),
      monomialFun (ZMod 2) J x = if J ⊆ supportBool x then 1 else 0 := by
    intro J
    rw [monomialFun_eq_ite]
    have hiff : (∀ k ∈ J, x k = true) ↔ J ⊆ supportBool x := by
      simp [Finset.subset_iff, supportBool]
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : ((Finset.univ : Finset (Finset (Fin n))).filter (fun J => J.card = i)).filter
      (fun J => J ⊆ supportBool x) = (supportBool x).powersetCard i := by
    ext J
    simp [Finset.mem_powersetCard, and_comm]
  rw [hfilt, Finset.card_powersetCard]

/-- Degree bound for `elemSymFun n i`: `mldeg (elemSymFun n i) ≤ i`, with equality when `i ≤ n`. -/
theorem mldeg_elemSymFun {n i : ℕ} (hi : i ≤ n) :
    mldeg (elemSymFun n i) = i := by
  have hcoeff : ∀ T : Finset (Fin n), mlCoeff (elemSymFun n i) T = if T.card = i then 1 else 0 := by
    intro T
    have hsum : elemSymFun n i = ∑ J : Finset (Fin n),
        (if J.card = i then (1 : ZMod 2) else 0) • monomialFun (ZMod 2) J := by
      funext x
      have hrhs : ∀ J : Finset (Fin n),
          ((if J.card = i then (1 : ZMod 2) else 0) • monomialFun (ZMod 2) J) x =
            if J.card = i then monomialFun (ZMod 2) J x else 0 := by
        intro J; by_cases hJ : J.card = i <;> simp [hJ]
      simp only [elemSymFun, Finset.sum_apply, hrhs, ← Finset.sum_filter]
    exact mlCoeff_eq_of_eq_sum _ hsum T
  rcases Finset.exists_subset_card_eq (by simpa using hi : i ≤ (Finset.univ : Finset (Fin n)).card)
    with ⟨T₀, _, hT₀⟩
  have hmem : T₀ ∈ mlSupport (elemSymFun n i) := by
    simp [mlSupport, hcoeff T₀, hT₀]
  apply le_antisymm
  · unfold mldeg
    apply Finset.sup_le
    intro T hT
    have hcard : T.card = i := by
      by_contra hne
      simp [mlSupport, hcoeff T, hne] at hT
    exact le_of_eq hcard
  · calc i = T₀.card := hT₀.symm
      _ ≤ mldeg (elemSymFun n i) := Finset.le_sup (f := Finset.card) hmem

/-- Canonical `𝔽_2` polynomial representation of `MAJ n` from `Lemma 11`. -/
def majPolyFun (n : ℕ) : FuncSpace (ZMod 2) n :=
  ∑ l ∈ Finset.Icc ((n + 1) / 2) n,
    ∑ j ∈ (Finset.Icc l n).filter (fun j => l &&& j = l), elemSymFun n j

-- Over `ZMod 2`, summing `1` over a set with a fixed-point-free involution yields `0`.
private theorem zmod2_card_eq_zero_of_invol {α : Type*} [DecidableEq α] (s : Finset α)
    (σ : α → α) (hmem : ∀ x ∈ s, σ x ∈ s) (hinv : ∀ x ∈ s, σ (σ x) = x)
    (hfp : ∀ x ∈ s, σ x ≠ x) : (s.card : ZMod 2) = 0 := by
  let pairs : Finset (Finset α) := s.image (fun x => {x, σ x})
  have hdisj : ∀ P ∈ pairs, ∀ Q ∈ pairs, P ≠ Q → Disjoint P Q := by
    intro P hP Q hQ hPQ
    rcases Finset.mem_image.mp hP with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hQ with ⟨y, hy, rfl⟩
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with hzx | hzx
    · apply hPQ; rw [hzx]
    · apply hPQ; rw [hzx, hinv y hy, Finset.pair_comm]
    · apply hPQ; rw [← hzx, hinv x hx, Finset.pair_comm]
    · apply hPQ; rw [← hinv x hx, ← hinv y hy, hzx]
  have hunion : pairs.biUnion (fun P => P) = s := by
    ext z
    simp only [pairs, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx
      · exact (Finset.mem_singleton.mp hz') ▸ hmem x hx
    · intro hz
      exact ⟨{z, σ z}, ⟨z, hz, rfl⟩, Finset.mem_insert_self z _⟩
  have hcb := Finset.card_biUnion (fun P hP Q hQ hPQ => hdisj P hP Q hQ hPQ)
  rw [hunion] at hcb
  have hsum2 : ∑ P ∈ pairs, P.card = ∑ _P ∈ pairs, 2 :=
    Finset.sum_congr rfl fun P hP => by
      rcases Finset.mem_image.mp hP with ⟨x, hx, rfl⟩
      exact Finset.card_pair (Ne.symm (hfp x hx))
  rw [hcb, hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
  push_cast; simp [show (2 : ZMod 2) = 0 by decide]

/-- **`Lemma 11` (`MAJ` Polynomial over `𝔽_2`):**
For every `n : ℕ` (in particular `n ≥ 1`), `majPolyFun n` is identically equal to `majFun n`
everywhere on `Cube n`. -/
theorem lemma11_maj_poly_eq (n : ℕ) : majPolyFun n = majFun n := by
  funext x
  let w := hammingWeight x
  have hw_le : w ≤ n := by
    simpa [w, hammingWeight] using Finset.card_le_univ (supportBool x)
  have hinner : ∀ l ∈ Finset.Icc ((n + 1) / 2) n,
      (∑ j ∈ (Finset.Icc l n).filter (fun j => l &&& j = l), elemSymFun n j x) =
        if w = l then 1 else 0 := by
    intro l _hl
    have hterm : ∀ j ∈ (Finset.Icc l n).filter (fun j => l &&& j = l),
        elemSymFun n j x = if j &&& w = j then 1 else 0 := by
      intro j _
      rw [elemSymFun_apply]
      change (w.choose j : ZMod 2) = if j &&& w = j then 1 else 0
      rcases zmod2_eq_zero_or_one (Nat.choose w j : ZMod 2) with h0 | h1
      · have hnot : ¬ j &&& w = j := fun hbw =>
          one_ne_zero ((zmod2_choose_eq_one_iff w j).mpr hbw ▸ h0)
        rw [h0]; simp [hnot]
      · have hyes : j &&& w = j := (zmod2_choose_eq_one_iff w j).mp h1
        rw [h1]; simp [hyes]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    let S := ((Finset.Icc l n).filter (fun j => l &&& j = l)).filter (fun j => j &&& w = j)
    by_cases hwl : w = l
    · have hS : S = {w} := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨hlj, _⟩, hlj_and⟩, hjw_and⟩
          have hjw := le_of_and_eq_left hjw_and
          omega
        · rintro rfl
          refine ⟨⟨⟨le_of_eq hwl.symm, hw_le⟩, ?_⟩, ?_⟩
          · rw [hwl]; exact Nat.and_self l
          · exact Nat.and_self w
      dsimp only [S] at hS
      rw [hS]
      simp [hwl]
    · by_cases hlw : l &&& w = l
      · have hlt : l < w := lt_of_le_of_ne (le_of_and_eq_left hlw) (Ne.symm hwl)
        have hex_bit : ∃ k : ℕ, w.testBit k = true ∧ l.testBit k = false := by
          by_contra hnone
          push Not at hnone
          have heq_lw : w = l := by
            apply Nat.eq_of_testBit_eq
            intro k
            have hk := congrArg (fun m => m.testBit k) hlw
            rw [Nat.testBit_and] at hk
            cases hl_bit : l.testBit k <;> cases hw_bit : w.testBit k
            · rfl
            · exact absurd rfl (Bool.eq_true_of_not_eq_false (hnone k hw_bit) ▸ hl_bit ▸ Bool.false_ne_true)
            · simp_all
            · rfl
          exact hwl heq_lw
        rcases hex_bit with ⟨k, hwk, hlk⟩
        let σ : ℕ → ℕ := fun j => j ^^^ (2 ^ k)
        have hσ_mem : ∀ j ∈ S, σ j ∈ S := by
          intro j hj
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          rcases hj with ⟨⟨⟨hlj, hjn⟩, hlj_and⟩, hjw_and⟩
          have hσ_and_w : σ j &&& w = σ j := by
            apply Nat.eq_of_testBit_eq
            intro b
            rw [Nat.testBit_and, Nat.testBit_xor]
            by_cases hb : b = k
            · subst hb
              simp [Nat.testBit_two_pow_self, hwk]
            · have h2 : (2 ^ k).testBit b = false := by simp [show k ≠ b from Ne.symm hb]
              have hjk := congrArg (fun m => m.testBit b) hjw_and
              rw [Nat.testBit_and] at hjk
              simp [h2, hjk]
          have hσ_and_l : l &&& σ j = l := by
            apply Nat.eq_of_testBit_eq
            intro b
            rw [Nat.testBit_and, Nat.testBit_xor]
            by_cases hb : b = k
            · subst hb
              simp [hlk]
            · have h2 : (2 ^ k).testBit b = false := by simp [show k ≠ b from Ne.symm hb]
              have hjl := congrArg (fun m => m.testBit b) hlj_and
              rw [Nat.testBit_and] at hjl
              simp [h2, hjl]
          have hle1 : l ≤ σ j := le_of_and_eq_left hσ_and_l
          have hle2 : σ j ≤ n := le_trans (le_of_and_eq_left hσ_and_w) hw_le
          exact ⟨⟨⟨hle1, hle2⟩, hσ_and_l⟩, hσ_and_w⟩
        have hσ_inv : ∀ j ∈ S, σ (σ j) = j := by
          intro j _
          dsimp only [σ]
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hσ_fp : ∀ j ∈ S, σ j ≠ j := by
          intro j _ heq
          have hbit := congrArg (fun m => m.testBit k) heq
          rw [Nat.testBit_xor, Nat.testBit_two_pow_self] at hbit
          cases hj_bit : j.testBit k <;> simp_all
        have hzero := zmod2_card_eq_zero_of_invol S σ hσ_mem hσ_inv hσ_fp
        simp [S] at hzero
        simp [hzero, hwl]
      · have hS : S = ∅ := by
          ext j
          simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hlj_and⟩, hjw_and⟩
          exact hlw (and_eq_left_trans hlj_and hjw_and)
        dsimp only [S] at hS
        rw [hS]
        simp [hwl]
  unfold majPolyFun
  rw [Finset.sum_apply]
  have houter : (∑ l ∈ Finset.Icc ((n + 1) / 2) n,
      (∑ j ∈ (Finset.Icc l n).filter (fun j => l &&& j = l), elemSymFun n j) x) =
      ∑ l ∈ Finset.Icc ((n + 1) / 2) n, if w = l then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_apply]
    exact hinner l hl
  rw [houter]
  by_cases hmaj : (n + 1) / 2 ≤ w
  · have hw_mem : w ∈ Finset.Icc ((n + 1) / 2) n := Finset.mem_Icc.mpr ⟨hmaj, hw_le⟩
    have hsum_eq : (∑ l ∈ Finset.Icc ((n + 1) / 2) n, if w = l then (1 : ZMod 2) else 0) =
        ∑ l ∈ Finset.Icc ((n + 1) / 2) n, if l = w then 1 else 0 :=
      Finset.sum_congr rfl fun l _ => by
        by_cases h : l = w
        · simp [h]
        · simp [h, Ne.symm h]
    rw [hsum_eq, Finset.sum_ite_eq']
    simp [hw_mem, majFun, show (n + 1) / 2 ≤ hammingWeight x from hmaj]
  · have hzero : (∑ l ∈ Finset.Icc ((n + 1) / 2) n, if w = l then (1 : ZMod 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have hl1 := (Finset.mem_Icc.mp hl).1
      have hne : w ≠ l := by omega
      simp [hne]
    rw [hzero]
    simp [majFun, w, hmaj]

/-- **`Lemma 11` Collapse at `n = 2^k - 1`:**
When `1 ≤ k` and `n = 2 ^ k - 1`, `MAJ n = elemSymFun n ((n + 1) / 2)`, hence `mldeg (majFun n) = (n + 1) / 2`. -/
theorem lemma11_maj_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    let n := 2 ^ k - 1
    majFun n = elemSymFun n ((n + 1) / 2) ∧ mldeg (majFun n) = (n + 1) / 2 := by
  intro n
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hdiv_eq : (n + 1) / 2 = 2 ^ (k - 1) := by
    have hk_rw : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hn1 : n + 1 = 2 ^ k := Nat.sub_add_cancel h2k_pos
    rw [hn1, hk_rw, Nat.mul_div_right _ (by omega)]
  have hpow_le : 2 ^ (k - 1) ≤ n := by
    have hk_rw : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega
  have hpoly : majPolyFun n = elemSymFun n ((n + 1) / 2) := by
    unfold majPolyFun
    rw [hdiv_eq]
    let S := Finset.Icc (2 ^ (k - 1)) n
    have hrewrite : (∑ l ∈ S, ∑ j ∈ (Finset.Icc l n).filter (fun j => l &&& j = l), elemSymFun n j) =
        ∑ l ∈ S, ∑ j ∈ S, (if l &&& j = l then elemSymFun n j else 0) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc l n).filter (fun j => l &&& j = l) = S.filter (fun j => l &&& j = l) := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hlj, hjn⟩, hand⟩
          exact ⟨⟨le_trans (Finset.mem_Icc.mp hl).1 hlj, hjn⟩, hand⟩
        · rintro ⟨⟨_, hjn⟩, hand⟩
          exact ⟨⟨le_of_and_eq_left hand, hjn⟩, hand⟩
      rw [hfilt]
    rw [hrewrite, Finset.sum_comm]
    have hcoeff : ∀ j ∈ S,
        (∑ l ∈ S, if l &&& j = l then elemSymFun n j else 0) =
          if j = 2 ^ (k - 1) then elemSymFun n (2 ^ (k - 1)) else 0 := by
      intro j hj
      have hsum_c : (∑ l ∈ S, if l &&& j = l then elemSymFun n j else 0) =
          ((S.filter (fun l => l &&& j = l)).card : ZMod 2) • elemSymFun n j := by
        rw [← Finset.sum_filter, Finset.sum_const]
        funext x; simp [Pi.smul_apply, smul_eq_mul]
      rw [hsum_c]
      let Tj := S.filter (fun l => l &&& j = l)
      have hbit_lo : ∀ l ∈ S, l.testBit (k - 1) = true := by
        intro l hl
        rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
        have hlt2k : l < 2 ^ k := by omega
        have hdiv : l / 2 ^ (k - 1) = 1 := by
          have hk_rw : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
          have hkpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
          exact le_antisymm
            (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hkpos).mpr (by rw [hk_rw] at hlt2k; linarith)))
            ((Nat.le_div_iff_mul_le hkpos).mpr (by simpa using hl1))
        have htest := Nat.testBit_shiftRight (i := k - 1) (j := 0) l
        rw [Nat.add_zero] at htest
        rw [← htest, Nat.shiftRight_eq_div_pow, hdiv]
        decide
      by_cases hj0 : j = 2 ^ (k - 1)
      · have hTj : Tj = {2 ^ (k - 1)} := by
          ext l
          simp only [Tj, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hl1, _⟩, hand⟩
            have hle := le_of_and_eq_left hand
            omega
          · rintro rfl
            exact ⟨⟨le_refl _, hpow_le⟩, by rw [hj0]; exact Nat.and_self _⟩
        rw [show S.filter (fun l => l &&& j = l) = Tj from rfl, hTj]
        simp [hj0]
      · have hj_gt : 2 ^ (k - 1) < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 (Ne.symm hj0)
        have hex_b : ∃ b : ℕ, b < k - 1 ∧ j.testBit b = true := by
          by_contra hnone
          push Not at hnone
          have hj_eq : j = 2 ^ (k - 1) := by
            apply Nat.eq_of_testBit_eq
            intro b
            by_cases hb_lt : b < k - 1
            · simp [hnone b hb_lt, show k - 1 ≠ b by omega]
            · by_cases hb_eq : b = k - 1
              · subst hb_eq; rw [hbit_lo j hj, Nat.testBit_two_pow_self]
              · have hge : k ≤ b := by omega
                have hj2k : j < 2 ^ k := by have := (Finset.mem_Icc.mp hj).2; omega
                have hj2b : j < 2 ^ b := lt_of_lt_of_le hj2k (Nat.pow_le_pow_right (by omega) hge)
                rw [Nat.testBit_lt_two_pow hj2b]
                simp [show k - 1 ≠ b by omega]
          exact hj0 hj_eq
        rcases hex_b with ⟨b, hbk, hjb⟩
        let σ : ℕ → ℕ := fun l => l ^^^ (2 ^ b)
        have hσ_mem : ∀ l ∈ Tj, σ l ∈ Tj := by
          intro l hl
          simp only [Tj, S, Finset.mem_filter, Finset.mem_Icc] at hl ⊢
          rcases hl with ⟨⟨hl1, hln⟩, hand⟩
          have hσ_and : σ l &&& j = σ l := by
            apply Nat.eq_of_testBit_eq
            intro c
            rw [Nat.testBit_and, Nat.testBit_xor]
            by_cases hc : c = b
            · subst hc; simp [Nat.testBit_two_pow_self, hjb]
            · have h2 : (2 ^ b).testBit c = false := by simp [show b ≠ c from Ne.symm hc]
              have hlc := congrArg (fun m => m.testBit c) hand
              rw [Nat.testBit_and] at hlc
              simp [h2, hlc]
          have hσ_le_n : σ l ≤ n := le_trans (le_of_and_eq_left hσ_and) (Finset.mem_Icc.mp hj).2
          have hσ_ge : 2 ^ (k - 1) ≤ σ l := by
            have hl_ge_pow : l ≥ 2 ^ (k - 1) := hl1
            have hlt2k : l < 2 ^ k := by omega
            have h2b_lt : 2 ^ b < 2 ^ (k - 1) := Nat.pow_lt_pow_right (by omega) hbk
            have hl_bit_hi : (σ l).testBit (k - 1) = true := by
              rw [Nat.testBit_xor, hbit_lo l (Finset.mem_Icc.mpr ⟨hl1, hln⟩)]
              have hne : b ≠ k - 1 := ne_of_lt hbk
              simp [hne]
            have hle_div : 2 ^ (k - 1) ≤ σ l := by
              by_contra hlt_lo
              have hdiv0 : (σ l).testBit (k - 1) = false :=
                Nat.testBit_lt_two_pow (lt_of_not_ge hlt_lo)
              rw [hl_bit_hi] at hdiv0
              simp at hdiv0
            exact hle_div
          exact ⟨⟨hσ_ge, hσ_le_n⟩, hσ_and⟩
        have hσ_inv : ∀ l ∈ Tj, σ (σ l) = l := by
          intro l _; dsimp only [σ]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hσ_fp : ∀ l ∈ Tj, σ l ≠ l := by
          intro l _ heq
          have hbit := congrArg (fun m => m.testBit b) heq
          rw [Nat.testBit_xor, Nat.testBit_two_pow_self] at hbit
          cases hlb : l.testBit b <;> simp_all
        have hzero := zmod2_card_eq_zero_of_invol Tj σ hσ_mem hσ_inv hσ_fp
        change ((Tj.card : ZMod 2) • elemSymFun n j) = _
        rw [hzero, zero_smul]
        simp [hj0]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq']
    have hmemS : 2 ^ (k - 1) ∈ S := Finset.mem_Icc.mpr ⟨le_refl _, hpow_le⟩
    simp [hmemS]
  have hmaj_eq : majFun n = elemSymFun n ((n + 1) / 2) := (lemma11_maj_poly_eq n).symm.trans hpoly
  refine ⟨hmaj_eq, ?_⟩
  rw [hmaj_eq]
  have hdiv_le : (n + 1) / 2 ≤ n := by rw [hdiv_eq]; exact hpow_le
  exact mldeg_elemSymFun hdiv_le

/-! ## Section 2: Recursive Fourier Sampling (`Section 5.1`) & `Lemma 10` -/

/-- Recursive input dimension `rfsDim n h` for `RFS_{n,h}`:
`0` for `h = 0`, `n` for `h = 1`, and `2 ^ n * rfsDim n (h - 1)` for `h ≥ 2`. -/
def rfsDim (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => n
  | h + 2 => 2 ^ n * rfsDim n (h + 1)

/-- Closed form `rfsDim n h = n * 2 ^ ((h - 1) * n)` for `1 ≤ h`. -/
theorem rfsDim_eq (n h : ℕ) (hh : 1 ≤ h) :
    rfsDim n h = n * 2 ^ ((h - 1) * n) := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero => simp [rfsDim]
    | succ h =>
      have hh' : 1 ≤ h + 1 := Nat.succ_pos h
      rw [show rfsDim n (h + 2) = 2 ^ n * rfsDim n (h + 1) from rfl, ih hh']
      rw [show (h + 1 + 1 - 1) * n = n + (h + 1 - 1) * n by
        rw [show h + 1 + 1 - 1 = (h + 1 - 1) + 1 by omega, Nat.add_mul, one_mul]; ring, pow_add]
      ring

/-- Positivity of `rfsDim n h` when `1 ≤ n` and `1 ≤ h`. -/
theorem rfsDim_pos {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) : 1 ≤ rfsDim n h := by
  rw [rfsDim_eq n h hh]
  exact Nat.mul_pos hn (Nat.two_pow_pos _)

/-- Canonical bijection between `Cube n` and `Fin (2 ^ n)`. -/
noncomputable def cubeEquivFin (n : ℕ) : Cube n ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp [Cube])

-- Explicit coordinate equivalence `Fin k × Fin m ≃ Fin (k * m)` with row-major indexing.
private def finBlockEquiv (k m : ℕ) : Fin k × Fin m ≃ Fin (k * m) where
  toFun p := ⟨p.1.1 * m + p.2.1, by
    have hp1 : p.1.1 + 1 ≤ k := p.1.isLt
    have hp2 : p.2.1 < m := p.2.isLt
    have hmul : (p.1.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hp1
    nlinarith⟩
  invFun idx :=
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hlt0 : idx.1 < 0 := by simpa [hm0] using idx.isLt
      exact Nat.not_lt_zero idx.1 hlt0
    have hlt_mk : idx.1 < m * k := by
      calc idx.1 < k * m := idx.isLt
        _ = m * k := mul_comm k m
    (⟨idx.1 / m, Nat.div_lt_of_lt_mul hlt_mk⟩, ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
  left_inv p := by
    ext
    · simp only
      have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le p.2.1) p.2.isLt
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt p.2.isLt, zero_add]
    · simp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    ext
    simp only
    exact Nat.div_add_mod' idx.1 m

/-- Coordinate equivalence splitting `Fin (rfsDim n (h + 1))` into child label `σ : Cube n`
and child coordinate `Fin (rfsDim n h)` (for `1 ≤ h`). -/
noncomputable def childEquiv {n h : ℕ} (hh : 1 ≤ h) :
    Fin (rfsDim n (h + 1)) ≃ Cube n × Fin (rfsDim n h) :=
  match h, hh with
  | h' + 1, _ =>
    ((finBlockEquiv (2 ^ n) (rfsDim n (h' + 1))).symm :
        Fin (2 ^ n * rfsDim n (h' + 1)) ≃ Fin (2 ^ n) × Fin (rfsDim n (h' + 1))).trans
      ((cubeEquivFin n).symm.prodCongr (Equiv.refl _))

/-- Extract the `σ`-th child input vector of length `rfsDim n h` from an input of height `h + 1`. -/
noncomputable def childSlice {n h : ℕ} (hh : 1 ≤ h)
    (x : Cube (rfsDim n (h + 1))) (σ : Cube n) : Cube (rfsDim n h) :=
  fun i => x ((childEquiv hh).symm (σ, i))

/-- Assemble child inputs `Cube n → Cube (rfsDim n h)` into a height-`h + 1` input vector. -/
noncomputable def joinChildren {n h : ℕ} (hh : 1 ≤ h)
    (c : Cube n → Cube (rfsDim n h)) : Cube (rfsDim n (h + 1)) :=
  fun idx => let p := childEquiv hh idx; c p.1 p.2

/-- Round-trip property `childSlice hh (joinChildren hh c) σ = c σ`. -/
theorem childSlice_joinChildren {n h : ℕ} (hh : 1 ≤ h)
    (c : Cube n → Cube (rfsDim n h)) (σ : Cube n) :
    childSlice hh (joinChildren hh c) σ = c σ := by
  funext i
  simp [childSlice, joinChildren]

/-- Round-trip property `joinChildren hh (childSlice hh x) = x`. -/
theorem joinChildren_childSlice {n h : ℕ} (hh : 1 ≤ h)
    (x : Cube (rfsDim n (h + 1))) :
    joinChildren hh (childSlice hh x) = x := by
  funext idx
  simp [childSlice, joinChildren]

/-- `i`-th elementary basis vector `χ_i : Cube n` (`true` at `i`, `false` elsewhere). -/
def elemBasis {n : ℕ} (i : Fin n) : Cube n :=
  fun j => decide (i = j)

/-- `elemBasis` is injective. -/
theorem elemBasis_injective {n : ℕ} : Function.Injective (elemBasis (n := n)) := by
  intro i j h
  have := congrFun h i
  simpa [elemBasis, eq_comm] using this

/-- Binary inner product `σ · s (mod 2)` over `ZMod 2`. -/
def dotBool {n : ℕ} (σ s : Cube n) : ZMod 2 :=
  ∑ i : Fin n, boolToField (ZMod 2) (σ i) * boolToField (ZMod 2) (s i)

/-- `dotBool (elemBasis i) s = boolToField (ZMod 2) (s i)`. -/
theorem dotBool_elemBasis {n : ℕ} (i : Fin n) (s : Cube n) :
    dotBool (elemBasis i) s = boolToField (ZMod 2) (s i) := by
  unfold dotBool elemBasis
  have hterm : ∀ j : Fin n,
      boolToField (ZMod 2) (decide (i = j)) * boolToField (ZMod 2) (s j) =
        if j = i then boolToField (ZMod 2) (s i) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [boolToField]
    · simp [hj, Ne.symm hj, boolToField]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp

/-- `dotBool` is `𝔽_2`-bilinear under bitwise XOR. -/
theorem dotBool_xor_right {n : ℕ} (σ s₁ s₂ : Cube n) :
    dotBool σ (fun i => Bool.xor (s₁ i) (s₂ i)) = dotBool σ s₁ + dotBool σ s₂ := by
  unfold dotBool
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases σ i <;> cases h1 : s₁ i <;> cases h2 : s₂ i <;>
    simp [h1, h2, boolToField, zmod2_add_self]

/-- Total recursive Fourier sampling evaluator `RFS_{n,h}^g : Cube (rfsDim n h) → ZMod 2`:
agreeing with the RFS promise value whenever `rfsPromise g h x` holds. -/
noncomputable def rfsEval {n : ℕ} (g : FuncSpace (ZMod 2) n) :
    (h : ℕ) → Cube (rfsDim n h) → ZMod 2
  | 0 => fun _ => 0
  | 1 => g
  | h' + 2 => fun x =>
    g (fun i => decide (rfsEval g (h' + 1) (childSlice (Nat.succ_pos h') x (elemBasis i)) = 1))

/-- Root secret of `x : Cube (rfsDim n (h' + 2))` recovered from elementary children. -/
noncomputable def rfsRootSecret {n : ℕ} (g : FuncSpace (ZMod 2) n) (h' : ℕ)
    (x : Cube (rfsDim n (h' + 2))) : Cube n :=
  fun i => decide (rfsEval g (h' + 1) (childSlice (Nat.succ_pos h') x (elemBasis i)) = 1)

/-- Recursive Fourier sampling linearity promise `x ∈ U_{p,h}^g`. -/
noncomputable def rfsPromise {n : ℕ} (g : FuncSpace (ZMod 2) n) :
    (h : ℕ) → Cube (rfsDim n h) → Prop
  | 0 => fun _ => False
  | 1 => fun _ => True
  | h' + 2 => fun x =>
    (∀ σ : Cube n, rfsPromise g (h' + 1) (childSlice (Nat.succ_pos h') x σ)) ∧
    (∀ σ : Cube n, rfsEval g (h' + 1) (childSlice (Nat.succ_pos h') x σ) =
      dotBool σ (rfsRootSecret g h' x))

/-- Equivalence between explicit `rfsRootSecret` agreement and `∃ s : Cube n, ∀ σ, b σ = σ · s`. -/
theorem exists_secret_iff_eq_dotBool {n : ℕ} (b : Cube n → ZMod 2) :
    (∃ s : Cube n, ∀ σ : Cube n, b σ = dotBool σ s) ↔
      (∀ σ : Cube n, b σ = dotBool σ (fun i => decide (b (elemBasis i) = 1))) := by
  constructor
  · rintro ⟨s, hs⟩ σ
    have hsi : (fun i => decide (b (elemBasis i) = 1)) = s := by
      funext i
      rw [hs (elemBasis i), dotBool_elemBasis]
      cases s i <;> decide
    rw [hsi]
    exact hs σ
  · intro hb
    exact ⟨fun i => decide (b (elemBasis i) = 1), hb⟩

/-- Algebraic promise set `U_{p,h}^g ⊆ Cube (rfsDim n h)`. -/
noncomputable def rfsUp {n : ℕ} (g : FuncSpace (ZMod 2) n) (h : ℕ) : Finset (Cube (rfsDim n h)) := by
  classical
  exact Finset.univ.filter (fun x => rfsPromise g h x)

/-- Zero-output promise preimage `U_{0,h}^g = {x ∈ U_{p,h}^g | rfsEval x = 0}`. -/
noncomputable def rfsU0 {n : ℕ} (g : FuncSpace (ZMod 2) n) (h : ℕ) : Finset (Cube (rfsDim n h)) := by
  classical
  exact (rfsUp g h).filter (fun x => rfsEval g h x = 0)

/-- One-output promise preimage `U_{1,h}^g = {x ∈ U_{p,h}^g | rfsEval x = 1}`. -/
noncomputable def rfsU1 {n : ℕ} (g : FuncSpace (ZMod 2) n) (h : ℕ) : Finset (Cube (rfsDim n h)) := by
  classical
  exact (rfsUp g h).filter (fun x => rfsEval g h x = 1)

/-- Membership characterization for the RFS promise set `rfsUp g h`. -/
@[simp] theorem mem_rfsUp {n : ℕ} {g : FuncSpace (ZMod 2) n} {h : ℕ}
    {x : Cube (rfsDim n h)} : x ∈ rfsUp g h ↔ rfsPromise g h x := by
  classical simp [rfsUp]

/-- Membership characterization for the zero-output RFS preimage `rfsU0 g h`. -/
@[simp] theorem mem_rfsU0 {n : ℕ} {g : FuncSpace (ZMod 2) n} {h : ℕ}
    {x : Cube (rfsDim n h)} : x ∈ rfsU0 g h ↔ rfsPromise g h x ∧ rfsEval g h x = 0 := by
  classical simp [rfsU0, mem_rfsUp]

/-- Membership characterization for the one-output RFS preimage `rfsU1 g h`. -/
@[simp] theorem mem_rfsU1 {n : ℕ} {g : FuncSpace (ZMod 2) n} {h : ℕ}
    {x : Cube (rfsDim n h)} : x ∈ rfsU1 g h ↔ rfsPromise g h x ∧ rfsEval g h x = 1 := by
  classical simp [rfsU1, mem_rfsUp]

/-- Partition of `rfsUp g h` into `rfsU0 g h` and `rfsU1 g h`. -/
theorem mem_rfsU0_or_rfsU1 {n : ℕ} {g : FuncSpace (ZMod 2) n} {h : ℕ}
    {x : Cube (rfsDim n h)} (hx : x ∈ rfsUp g h) :
    x ∈ rfsU0 g h ∨ x ∈ rfsU1 g h := by
  rcases zmod2_eq_zero_or_one (rfsEval g h x) with h0 | h1
  · left; exact mem_rfsU0.mpr ⟨mem_rfsUp.mp hx, h0⟩
  · right; exact mem_rfsU1.mpr ⟨mem_rfsUp.mp hx, h1⟩

/-- If `1 ≤ mldeg g` (so `g` is nonconstant), then `rfsU0`, `rfsU1`, and `rfsUp` are all
nonempty for every height `h ≥ 1`. -/
theorem rfsU_nonempty {n h : ℕ} {g : FuncSpace (ZMod 2) n}
    (hg : 1 ≤ mldeg g) (hh : 1 ≤ h) :
    (rfsU0 g h).Nonempty ∧ (rfsU1 g h).Nonempty ∧ (rfsUp g h).Nonempty := by
  have hex_vals : ∃ s₀ s₁ : Cube n, g s₀ = 0 ∧ g s₁ = 1 := by
    by_contra hnone
    push Not at hnone
    have hconst : g = 0 ∨ g = 1 := by
      by_cases hex0 : ∃ s₀, g s₀ = 0
      · left
        rcases hex0 with ⟨s₀, hs₀⟩
        funext s
        rcases zmod2_eq_zero_or_one (g s) with h0 | h1
        · exact h0
        · exact absurd h1 (hnone s₀ s hs₀)
      · right
        push Not at hex0
        funext s
        rcases zmod2_eq_zero_or_one (g s) with h0 | h1
        · exact absurd h0 (hex0 s)
        · exact h1
    rcases hconst with rfl | rfl
    · simp [mldeg, mlSupport, mlCoeff] at hg
    · have hm1 : (1 : FuncSpace (ZMod 2) n) = monomialFun (ZMod 2) ∅ :=
        (monomialFun_empty (ZMod 2) n).symm
      rw [hm1, ← card_lm_eq_mldeg, lm_monomialFun, Finset.card_empty] at hg
      omega
  rcases hex_vals with ⟨s₀, s₁, hs₀, hs₁⟩
  have hbuild : ∀ k : ℕ, 1 ≤ k → (rfsU0 g k).Nonempty ∧ (rfsU1 g k).Nonempty := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        refine ⟨⟨s₀, mem_rfsU0.mpr ⟨trivial, hs₀⟩⟩, ⟨s₁, mem_rfsU1.mpr ⟨trivial, hs₁⟩⟩⟩
      | succ k =>
        rcases ih (Nat.succ_pos k) with ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
        obtain ⟨hx₀p, hx₀e⟩ := mem_rfsU0.mp hx₀
        obtain ⟨hx₁p, hx₁e⟩ := mem_rfsU1.mp hx₁
        have mk_pt : ∀ s : Cube n, ∃ x : Cube (rfsDim n (k + 2)),
            x ∈ rfsUp g (k + 2) ∧ rfsEval g (k + 2) x = g s := by
          intro s
          let c : Cube n → Cube (rfsDim n (k + 1)) :=
            fun σ => if dotBool σ s = 0 then x₀ else x₁
          let x := joinChildren (Nat.succ_pos k) c
          have hchild : ∀ σ : Cube n,
              rfsPromise g (k + 1) (childSlice (Nat.succ_pos k) x σ) ∧
              rfsEval g (k + 1) (childSlice (Nat.succ_pos k) x σ) = dotBool σ s := by
            intro σ
            rw [childSlice_joinChildren]
            dsimp only [c]
            by_cases hd : dotBool σ s = 0
            · have hc0 : (if dotBool σ s = 0 then x₀ else x₁) = x₀ := by simp [hd]
              rw [hc0]
              exact ⟨hx₀p, hx₀e.trans hd.symm⟩
            · have hd1 : dotBool σ s = 1 :=
                (zmod2_eq_zero_or_one (dotBool σ s)).resolve_left hd
              have hc1 : (if dotBool σ s = 0 then x₀ else x₁) = x₁ := by simp [hd]
              rw [hc1]
              exact ⟨hx₁p, hx₁e.trans hd1.symm⟩
          have hsec : rfsRootSecret g k x = s := by
            funext i
            have hi := (hchild (elemBasis i)).2
            rw [dotBool_elemBasis] at hi
            change decide (rfsEval g (k + 1) (childSlice (Nat.succ_pos k) x (elemBasis i)) = 1) = s i
            rw [hi]
            cases s i <;> decide
          have hprom : rfsPromise g (k + 2) x := by
            refine ⟨fun σ => (hchild σ).1, fun σ => ?_⟩
            rw [hsec]
            exact (hchild σ).2
          have heval : rfsEval g (k + 2) x = g s := by
            change g (rfsRootSecret g k x) = g s
            rw [hsec]
          exact ⟨x, mem_rfsUp.mpr hprom, heval⟩
        rcases mk_pt s₀ with ⟨y₀, hy₀p, hy₀e⟩
        rcases mk_pt s₁ with ⟨y₁, hy₁p, hy₁e⟩
        refine ⟨⟨y₀, mem_rfsU0.mpr ⟨mem_rfsUp.mp hy₀p, hy₀e.trans hs₀⟩⟩,
          ⟨y₁, mem_rfsU1.mpr ⟨mem_rfsUp.mp hy₁p, hy₁e.trans hs₁⟩⟩⟩
  rcases hbuild h hh with ⟨h0, h1⟩
  rcases h0 with ⟨x₀, hx₀⟩
  exact ⟨⟨x₀, hx₀⟩, h1, ⟨x₀, mem_rfsUp.mpr (mem_rfsU0.mp hx₀).1⟩⟩

/-- Composition of `g : Cube n → ZMod 2` with a vector of `ZMod 2` functions `args : Fin n → Cube m → ZMod 2`
using the multilinear expansion of `g`. -/
noncomputable def composeML {n m : ℕ} (g : FuncSpace (ZMod 2) n)
    (args : Fin n → FuncSpace (ZMod 2) m) : FuncSpace (ZMod 2) m :=
  ∑ T ∈ mlSupport g, ∏ i ∈ T, args i

/-- Evaluation of `composeML g args x` equals `g (fun i => decide (args i x = 1))`. -/
theorem composeML_apply {n m : ℕ} (g : FuncSpace (ZMod 2) n)
    (args : Fin n → FuncSpace (ZMod 2) m) (x : Cube m) :
    composeML g args x = g (fun i => decide (args i x = 1)) := by
  let bvec : Cube n := fun i => decide (args i x = 1)
  have harg : ∀ i : Fin n, args i x = boolToField (ZMod 2) (bvec i) := fun i => by
    rcases zmod2_eq_zero_or_one (args i x) with h0 | h1
    · simp [bvec, h0, boolToField]
    · simp [bvec, h1, boolToField]
  have hprod : ∀ T : Finset (Fin n),
      (∏ i ∈ T, args i x) = monomialFun (ZMod 2) T bvec := fun T =>
    Finset.prod_congr rfl fun i _ => harg i
  unfold composeML
  rw [Finset.sum_apply]
  simp_rw [Finset.prod_apply, hprod]
  simpa [Finset.sum_apply] using (congrFun (sum_mlSupport_monomialFun g) bvec).symm

/-- Degree bound for `composeML`: `mldeg (composeML g args) ≤ mldeg g * D` when `∀ i, mldeg (args i) ≤ D`. -/
theorem mldeg_composeML_le {n m D : ℕ} (g : FuncSpace (ZMod 2) n)
    (args : Fin n → FuncSpace (ZMod 2) m) (hargs : ∀ i : Fin n, mldeg (args i) ≤ D) :
    mldeg (composeML g args) ≤ mldeg g * D := by
  rw [← mem_polyLe_iff_mldeg_le]
  apply Submodule.sum_mem
  intro T hT
  have hT_deg : T.card ≤ mldeg g := Finset.le_sup (f := Finset.card) hT
  rw [mem_polyLe_iff_mldeg_le]
  calc mldeg (∏ i ∈ T, args i)
      ≤ ∑ i ∈ T, mldeg (args i) := mldeg_prod_le T args
    _ ≤ ∑ _i ∈ T, D := Finset.sum_le_sum fun i _ => hargs i
    _ = T.card * D := by simp
    _ ≤ mldeg g * D := Nat.mul_le_mul_right D hT_deg

/-- Explicit polynomial of degree at most `(mldeg g) ^ h` agreeing with `rfsEval g h` on `rfsUp g h`. -/
noncomputable def rfsEvalPoly {n : ℕ} (g : FuncSpace (ZMod 2) n) :
    (h : ℕ) → FuncSpace (ZMod 2) (rfsDim n h)
  | 0 => fun _ => 0
  | 1 => g
  | h' + 2 =>
    composeML g (fun i x => rfsEvalPoly g (h' + 1) (childSlice (Nat.succ_pos h') x (elemBasis i)))

-- Lifting a polynomial along a child coordinate preserves its multilinear degree bound.
private theorem mldeg_liftChild_le {n h D : ℕ} (hh : 1 ≤ h) (σ : Cube n)
    (p : FuncSpace (ZMod 2) (rfsDim n h)) (hp : mldeg p ≤ D) :
    mldeg (fun x : Cube (rfsDim n (h + 1)) => p (childSlice hh x σ)) ≤ D := by
  rw [← mem_polyLe_iff_mldeg_le]
  let f : Fin (rfsDim n h) → Fin (rfsDim n (h + 1)) := fun j => (childEquiv hh).symm (σ, j)
  have hf_inj : Function.Injective f := fun j₁ j₂ hEq => by
    have := congrArg (childEquiv hh) hEq; simp [f] at this; exact this
  have hp_poly := (mem_polyLe_iff_mldeg_le p).mpr hp
  clear hp
  induction hp_poly using Submodule.span_induction with
  | mem _ hm =>
    rcases hm with ⟨⟨T, hT⟩, rfl⟩
    have hT_eq : (fun x : Cube (rfsDim n (h + 1)) => monomialFun (ZMod 2) T (childSlice hh x σ)) =
        monomialFun (ZMod 2) (T.image f) := by
      funext x; unfold monomialFun childSlice; rw [Finset.prod_image (fun a _ b _ h => hf_inj h)]
    rw [hT_eq]
    exact monomialFun_mem_polyLe (ZMod 2) (by rw [Finset.card_image_of_injective T hf_inj]; exact hT)
  | zero => exact (PolyLe (ZMod 2) (rfsDim n (h + 1)) D).zero_mem
  | add u v _ _ ihu ihv => exact Submodule.add_mem _ ihu ihv
  | smul c u _ ihu => exact Submodule.smul_mem _ c ihu

/-- `mldeg (rfsEvalPoly g h) ≤ (mldeg g) ^ h`. -/
theorem mldeg_rfsEvalPoly_le {n : ℕ} (g : FuncSpace (ZMod 2) n) (h : ℕ) :
    mldeg (rfsEvalPoly g h) ≤ (mldeg g) ^ h := by
  induction h with
  | zero => simp [rfsEvalPoly, mldeg, mlSupport, mlCoeff]
  | succ h ih =>
    cases h with
    | zero => simp [rfsEvalPoly]; exact le_rfl
    | succ h =>
      unfold rfsEvalPoly
      have harg_deg : ∀ i : Fin n,
          mldeg (fun x => rfsEvalPoly g (h + 1) (childSlice (Nat.succ_pos h) x (elemBasis i))) ≤
            (mldeg g) ^ (h + 1) :=
        fun i => mldeg_liftChild_le (Nat.succ_pos h) (elemBasis i) _ ih
      calc mldeg (composeML g _)
          ≤ mldeg g * (mldeg g) ^ (h + 1) := mldeg_composeML_le g _ harg_deg
        _ = (mldeg g) ^ (h + 2) := by ring

/-- `rfsEvalPoly g h` agrees with `rfsEval g h` everywhere on `rfsUp g h`. -/
theorem rfsEvalPoly_eq_on_up {n h : ℕ} (g : FuncSpace (ZMod 2) n)
    {x : Cube (rfsDim n h)} (hx : x ∈ rfsUp g h) :
    rfsEvalPoly g h x = rfsEval g h x := by
  induction h with
  | zero => exact False.elim (mem_rfsUp.mp hx)
  | succ h ih =>
    cases h with
    | zero => rfl
    | succ h =>
      have hx_prom := mem_rfsUp.mp hx
      unfold rfsEvalPoly
      rw [composeML_apply]
      unfold rfsEval
      congr 1
      funext i
      have hchild_mem : childSlice (Nat.succ_pos h) x (elemBasis i) ∈ rfsUp g (h + 1) :=
        mem_rfsUp.mpr (hx_prom.1 (elemBasis i))
      rw [ih hchild_mem]

-- Non-elementary vectors in `Cube n` (`{σ | σ ∉ range elemBasis}`).
private noncomputable def nonElemCube (n : ℕ) : Finset (Cube n) :=
  letI := Classical.decEq (Cube n)
  Finset.univ.filter (fun σ : Cube n => ∀ i : Fin n, σ ≠ elemBasis i)

-- Cardinality of `nonElemCube n` is `2^n - n`.
private theorem card_nonElemCube (n : ℕ) : (nonElemCube n).card = 2 ^ n - n := by
  classical
  let img := (Finset.univ : Finset (Fin n)).image (elemBasis (n := n))
  have himg_card : img.card = n := by
    rw [Finset.card_image_of_injective _ elemBasis_injective, Finset.card_univ, Fintype.card_fin]
  have hfilt : nonElemCube n = Finset.univ \ img := by
    ext σ
    simp [nonElemCube, img, eq_comm]
  rw [hfilt, Finset.card_sdiff]
  have hsub : img ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.inter_eq_left.mpr hsub
  rw [this, himg_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Degree bound for the indicator polynomial of `rfsUp g h`:
`mldeg (indFun (rfsUp g h)) ≤ (2 ^ n - n) * ∑ j ∈ Finset.range (h - 1), 2 ^ (j * n) * (mldeg g) ^ (h - 1 - j)`. -/
theorem mldeg_indFun_rfsUp_le {n h : ℕ} (g : FuncSpace (ZMod 2) n) (hh : 1 ≤ h) :
    mldeg (indFun (rfsUp g h)) ≤
      (2 ^ n - n) * ∑ j ∈ Finset.range (h - 1), 2 ^ (j * n) * (mldeg g) ^ (h - 1 - j) := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      have huniv : rfsUp g 1 = Finset.univ := by
        ext x; simp [mem_rfsUp, rfsPromise]
      rw [huniv]
      have hind1 : indFun (Finset.univ : Finset (Cube (rfsDim n 1))) = 1 := by
        funext x; simp [indFun]
      rw [hind1, show (1 : FuncSpace (ZMod 2) (rfsDim n 1)) = monomialFun (ZMod 2) ∅ from
          (monomialFun_empty (ZMod 2) (rfsDim n 1)).symm,
        ← card_lm_eq_mldeg, lm_monomialFun, Finset.card_empty]
      simp
    | succ h =>
      let d := mldeg g
      let hh' := Nat.succ_pos h
      have indLiftDeg : ∀ (σ : Cube n),
          mldeg (fun x : Cube (rfsDim n (h + 2)) => indFun (rfsUp g (h + 1)) (childSlice hh' x σ)) ≤
            (2 ^ n - n) * ∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - j) := by
        intro σ
        have hih := ih hh'
        rw [Nat.add_sub_cancel] at hih
        exact mldeg_liftChild_le hh' σ _ hih
      have evalLiftDeg : ∀ (σ : Cube n),
          mldeg (fun x : Cube (rfsDim n (h + 2)) => rfsEvalPoly g (h + 1) (childSlice hh' x σ)) ≤
            d ^ (h + 1) :=
        fun σ => mldeg_liftChild_le hh' σ _ (mldeg_rfsEvalPoly_le g (h + 1))
      let pChildren : FuncSpace (ZMod 2) (rfsDim n (h + 2)) :=
        ∏ σ : Cube n, fun x => indFun (rfsUp g (h + 1)) (childSlice hh' x σ)
      let linTerm (σ : Cube n) : FuncSpace (ZMod 2) (rfsDim n (h + 2)) :=
        fun x => 1 + rfsEvalPoly g (h + 1) (childSlice hh' x σ) +
          ∑ i : Fin n, boolToField (ZMod 2) (σ i) *
            rfsEvalPoly g (h + 1) (childSlice hh' x (elemBasis i))
      let pLin : FuncSpace (ZMod 2) (rfsDim n (h + 2)) :=
        ∏ σ ∈ nonElemCube n, linTerm σ
      have hind_eq : indFun (rfsUp g (h + 2)) = pChildren * pLin := by
        funext x
        simp only [Pi.mul_apply, pChildren, pLin, Finset.prod_apply]
        have hdot_eval : ∀ σ : Cube n,
            (∀ i : Fin n, rfsPromise g (h + 1) (childSlice hh' x (elemBasis i))) →
            (∑ i : Fin n, boolToField (ZMod 2) (σ i) *
              rfsEvalPoly g (h + 1) (childSlice hh' x (elemBasis i))) =
              dotBool σ (rfsRootSecret g h x) := by
          intro σ hce_all
          unfold dotBool
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [rfsEvalPoly_eq_on_up g (mem_rfsUp.mpr (hce_all i))]
          dsimp only [rfsRootSecret]
          rcases zmod2_eq_zero_or_one (rfsEval g (h + 1) (childSlice hh' x (elemBasis i))) with hz | ho
          · simp [hz, boolToField]
          · simp [ho, boolToField]
        by_cases hx : x ∈ rfsUp g (h + 2)
        · have hx_prom := mem_rfsUp.mp hx
          have hp1 : (∏ σ : Cube n, indFun (rfsUp g (h + 1)) (childSlice hh' x σ)) = 1 :=
            Finset.prod_eq_one fun σ _ => by
              simp [indFun, mem_rfsUp.mpr (hx_prom.1 σ)]
          have hp2 : (∏ σ ∈ nonElemCube n, linTerm σ x) = 1 := by
            apply Finset.prod_eq_one
            intro σ _
            dsimp only [linTerm]
            rw [rfsEvalPoly_eq_on_up g (mem_rfsUp.mpr (hx_prom.1 σ)),
              hdot_eval σ (fun i => hx_prom.1 (elemBasis i)), hx_prom.2 σ, add_assoc, zmod2_add_self, add_zero]
          simp [indFun, hx, hp2]; exact hp1.symm
        · simp only [indFun, hx, ↓reduceIte]
          have hx_not : ¬ rfsPromise g (h + 2) x := fun hp => hx (mem_rfsUp.mpr hp)
          by_cases hchild_all : ∀ σ : Cube n, rfsPromise g (h + 1) (childSlice hh' x σ)
          · have hfail_lin : ∃ σ : Cube n,
                rfsEval g (h + 1) (childSlice hh' x σ) ≠ dotBool σ (rfsRootSecret g h x) := by
              by_contra hall; push Not at hall; exact hx_not ⟨hchild_all, hall⟩
            rcases hfail_lin with ⟨σ, hσ_ne⟩
            have hσ_nonElem : σ ∈ nonElemCube n := by
              simp only [nonElemCube, Finset.mem_filter, Finset.mem_univ, true_and]
              intro i hEq; subst hEq; apply hσ_ne; rw [dotBool_elemBasis]; dsimp only [rfsRootSecret]
              rcases zmod2_eq_zero_or_one (rfsEval g (h + 1) (childSlice hh' x (elemBasis i))) with hz | ho
              · simp [hz, boolToField]
              · simp [ho, boolToField]
            have hterm0 : linTerm σ x = 0 := by
              dsimp only [linTerm]
              rw [rfsEvalPoly_eq_on_up g (mem_rfsUp.mpr (hchild_all σ)),
                hdot_eval σ (fun i => hchild_all (elemBasis i))]
              rcases zmod2_eq_zero_or_one (rfsEval g (h + 1) (childSlice hh' x σ)) with h0 | h1 <;>
                rcases zmod2_eq_zero_or_one (dotBool σ (rfsRootSecret g h x)) with hd0 | hd1
              · exact absurd (h0.trans hd0.symm) hσ_ne
              · simp [h0, hd1]
              · simp [h1, hd0, zmod2_add_self]
              · exact absurd (h1.trans hd1.symm) hσ_ne
            rw [Finset.prod_eq_zero hσ_nonElem hterm0, mul_zero]
          · push Not at hchild_all
            rcases hchild_all with ⟨σ, hσ_not⟩
            have hσ_not_mem : childSlice hh' x σ ∉ rfsUp g (h + 1) := fun hm =>
              hσ_not (mem_rfsUp.mp hm)
            rw [Finset.prod_eq_zero (Finset.mem_univ σ) (by simp [hσ_not_mem]), zero_mul]
      have hdeg_pC : mldeg pChildren ≤ 2 ^ n * ((2 ^ n - n) * ∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - j)) := by
        calc mldeg pChildren
            ≤ ∑ σ : Cube n, mldeg (fun x => indFun (rfsUp g (h + 1)) (childSlice hh' x σ)) :=
              mldeg_prod_le Finset.univ _
          _ ≤ ∑ _σ : Cube n, (2 ^ n - n) * ∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - j) :=
              Finset.sum_le_sum fun σ _ => indLiftDeg σ
          _ = 2 ^ n * ((2 ^ n - n) * ∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - j)) := by
              simp [Cube]
      have hdeg_lin : ∀ σ : Cube n, mldeg (linTerm σ) ≤ d ^ (h + 1) := by
        intro σ
        rw [← mem_polyLe_iff_mldeg_le]
        have h1 : (1 : FuncSpace (ZMod 2) (rfsDim n (h + 2))) ∈ PolyLe (ZMod 2) (rfsDim n (h + 2)) (d ^ (h + 1)) :=
          one_mem_polyLe (ZMod 2) _ _
        have h2 : (fun x => rfsEvalPoly g (h + 1) (childSlice hh' x σ)) ∈
            PolyLe (ZMod 2) (rfsDim n (h + 2)) (d ^ (h + 1)) :=
          (mem_polyLe_iff_mldeg_le _).mpr (evalLiftDeg σ)
        have h3 : (fun x => ∑ i : Fin n, boolToField (ZMod 2) (σ i) *
            rfsEvalPoly g (h + 1) (childSlice hh' x (elemBasis i))) ∈
            PolyLe (ZMod 2) (rfsDim n (h + 2)) (d ^ (h + 1)) := by
          have hfn : (fun x => ∑ i : Fin n, boolToField (ZMod 2) (σ i) *
              rfsEvalPoly g (h + 1) (childSlice hh' x (elemBasis i))) =
              ∑ i : Fin n, boolToField (ZMod 2) (σ i) •
                (fun x => rfsEvalPoly g (h + 1) (childSlice hh' x (elemBasis i))) := by
            funext x; simp [Finset.sum_apply, smul_eq_mul]
          rw [hfn]
          apply Submodule.sum_mem
          intro i _
          exact Submodule.smul_mem _ _ ((mem_polyLe_iff_mldeg_le _).mpr (evalLiftDeg (elemBasis i)))
        exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
      have hdeg_pL : mldeg pLin ≤ (2 ^ n - n) * d ^ (h + 1) := by
        calc mldeg pLin
            ≤ ∑ σ ∈ nonElemCube n, mldeg (linTerm σ) := mldeg_prod_le (nonElemCube n) _
          _ ≤ ∑ _σ ∈ nonElemCube n, d ^ (h + 1) := Finset.sum_le_sum fun σ _ => hdeg_lin σ
          _ = (nonElemCube n).card * d ^ (h + 1) := by simp
          _ = (2 ^ n - n) * d ^ (h + 1) := by rw [card_nonElemCube]
      rw [hind_eq, Nat.add_sub_cancel]
      have hsum_id : 2 ^ n * ((2 ^ n - n) * ∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - j)) +
          (2 ^ n - n) * d ^ (h + 1) =
          (2 ^ n - n) * ∑ j ∈ Finset.range (h + 1), 2 ^ (j * n) * d ^ (h + 1 - j) := by
        have hsplit : (∑ j ∈ Finset.range (h + 1), 2 ^ (j * n) * d ^ (h + 1 - j)) =
            d ^ (h + 1) + ∑ j ∈ Finset.range h, 2 ^ ((j + 1) * n) * d ^ (h - j) := by
          rw [Finset.sum_range_succ', add_comm]
          simp [Nat.succ_sub_succ_eq_sub]
        rw [hsplit, mul_add]
        have hshift : (∑ j ∈ Finset.range h, 2 ^ ((j + 1) * n) * d ^ (h - j)) =
            2 ^ n * ∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.add_mul, one_mul, pow_add]
          ring
        rw [hshift]
        ring
      calc mldeg (pChildren * pLin)
          ≤ mldeg pChildren + mldeg pLin := mldeg_mul_le _ _
        _ ≤ 2 ^ n * ((2 ^ n - n) * ∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - j)) +
              (2 ^ n - n) * d ^ (h + 1) := Nat.add_le_add hdeg_pC hdeg_pL
        _ = (2 ^ n - n) * ∑ j ∈ Finset.range (h + 1), 2 ^ (j * n) * d ^ (h + 1 - j) := hsum_id

/-- Regularity lower bound formula for `rfsU0` and `rfsU1`:
`(n - d) * ∑ j ∈ range h, 2^(j * n) * d^(h - 1 - j)`. -/
def rfsReg0 (n d h : ℕ) : ℕ :=
  (n - d) * ∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - 1 - j)

/-- Regularity lower bound formula for `rfsUp`:
`n * d^(h - 1) + (n - d) * ∑ j ∈ Ico 1 h, 2^(j * n) * d^(h - 1 - j)`. -/
def rfsRegP (n d h : ℕ) : ℕ :=
  n * d ^ (h - 1) + (n - d) * ∑ j ∈ Finset.Ico 1 h, 2 ^ (j * n) * d ^ (h - 1 - j)

/-- Exact regularity gap `rfsRegP n d h - rfsReg0 n d h = d ^ h` when `d ≤ n` and `1 ≤ h`. -/
theorem rfsRegP_sub_rfsReg0 {n d h : ℕ} (hd : d ≤ n) (hh : 1 ≤ h) :
    rfsRegP n d h = rfsReg0 n d h + d ^ h := by
  unfold rfsRegP rfsReg0
  have hsplit : (∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - 1 - j)) =
      d ^ (h - 1) + ∑ j ∈ Finset.Ico 1 h, 2 ^ (j * n) * d ^ (h - 1 - j) := by
    have hr : Finset.range h = insert 0 (Finset.Ico 1 h) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hr, Finset.sum_insert (by simp)]
    simp
  rw [hsplit, mul_add]
  have hp : d ^ h = d * d ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
  rw [hp]
  zify [hd]
  ring

-- Total-space complement identity between `mldeg (indFun rfsUp)` and `rfsRegP`.
private theorem mldeg_indFun_add_rfsRegP_eq {n d h : ℕ} (hd : d ≤ n) (hh : 1 ≤ h) :
    (2 ^ n - n) * (∑ j ∈ Finset.range (h - 1), 2 ^ (j * n) * d ^ (h - 1 - j)) + rfsRegP n d h =
      rfsDim n h := by
  rw [rfsDim_eq n h hh]
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero => simp [rfsRegP]
    | succ h =>
      have hh' : 1 ≤ h + 1 := Nat.succ_pos h
      have hih := ih hh'
      unfold rfsRegP at hih ⊢
      have hn2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      have hsplit_deg : (∑ j ∈ Finset.range (h + 1), 2 ^ (j * n) * d ^ (h + 1 - j)) =
          d ^ (h + 1) + 2 ^ n * ∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - j) := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [zero_mul, pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.add_mul, one_mul, pow_add]; ring
      have hsplit_ico : (∑ j ∈ Finset.Ico 1 (h + 2), 2 ^ (j * n) * d ^ (h + 1 - j)) =
          2 ^ n * d ^ h + 2 ^ n * ∑ j ∈ Finset.Ico 1 (h + 1), 2 ^ (j * n) * d ^ (h - j) := by
        have h1 : Finset.Ico 1 (h + 2) = insert 1 (Finset.Ico 2 (h + 2)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp)]
        have hsub : h + 1 - 1 = h := by omega
        rw [one_mul, hsub]
        congr 1
        have hbij : (∑ j ∈ Finset.Ico 2 (h + 2), 2 ^ (j * n) * d ^ (h + 1 - j)) =
            ∑ j ∈ Finset.Ico 1 (h + 1), 2 ^ ((j + 1) * n) * d ^ (h - j) := by
          apply Finset.sum_bij (fun j _ => j - 1)
          · intro j hj
            simp only [Finset.mem_Ico] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ hEq
            simp only [Finset.mem_Ico] at hj₁ hj₂; omega
          · intro j hj
            refine ⟨j + 1, Finset.mem_Ico.mpr ?_, by omega⟩
            simp only [Finset.mem_Ico] at hj; omega
          · intro j hj
            have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
            rw [Nat.sub_add_cancel (by omega : 1 ≤ j), show h + 1 - j = h - (j - 1) by omega]
        rw [hbij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.add_mul, one_mul, pow_add]; ring
      have hpow_dim : n * 2 ^ ((h + 1) * n) = 2 ^ n * (n * 2 ^ (h * n)) := by
        rw [Nat.add_mul, one_mul, pow_add]; ring
      rw [Nat.add_sub_cancel, hsplit_deg, hsplit_ico, hpow_dim]
      rw [show (h + 1 - 1) = h by omega] at hih
      rw [← hih]
      have hdh1 : d ^ (h + 1) = d * d ^ h := by rw [pow_succ']
      rw [hdh1]
      zify [hd, hn2]
      ring

/-- **`Lemma 10` (`RFS_{n,h}^g` Regularity Lower Bounds, guarded `1 ≤ n, 1 ≤ h, 1 ≤ mldeg g`):**
For any nonconstant `g : Cube n → ZMod 2` (`1 ≤ mldeg g`) and `1 ≤ n, 1 ≤ h`:
`rfsRegP n d h ≤ reg (rfsUp g h)` and `rfsReg0 n d h ≤ reg (rfsU0 g h), reg (rfsU1 g h)`. -/
theorem lemma10_rfs_reg_lower_bound {n h : ℕ} {g : FuncSpace (ZMod 2) n}
    (_hn : 1 ≤ n) (hh : 1 ≤ h) (hg : 1 ≤ mldeg g) :
    let d := mldeg g
    rfsRegP n d h ≤ reg (rfsUp g h) ∧
    rfsReg0 n d h ≤ reg (rfsU0 g h) ∧
    rfsReg0 n d h ≤ reg (rfsU1 g h) := by
  intro d
  have hd_le : d ≤ n := mldeg_le_dim g
  rcases rfsU_nonempty hg hh with ⟨h0_ne, h1_ne, hp_ne⟩
  have hind_p_deg := mldeg_indFun_rfsUp_le g hh
  have ha_p : aMinDeg (rfsUp g h)ᶜ ≤
      (2 ^ n - n) * ∑ j ∈ Finset.range (h - 1), 2 ^ (j * n) * d ^ (h - 1 - j) := by
    refine le_trans (aMinDeg_le_mldeg (indFun_mem_vanishingIdeal_compl (rfsUp g h)) ?_) hind_p_deg
    rw [indFun_ne_zero_iff]; exact hp_ne
  have h2_p := lemma2_a_add_reg_eq hp_ne
  have hid := mldeg_indFun_add_rfsRegP_eq hd_le hh
  have hreg_p : rfsRegP n d h ≤ reg (rfsUp g h) := by omega
  have hind_0 : indFun (rfsU0 g h) = indFun (rfsUp g h) * (1 + rfsEvalPoly g h) := by
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, rfsU0, indFun, Finset.mem_filter]
    by_cases hxp : x ∈ rfsUp g h
    · simp only [hxp, ↓reduceIte, one_mul]
      rw [rfsEvalPoly_eq_on_up g hxp]
      rcases zmod2_eq_zero_or_one (rfsEval g h x) with hz | ho
      · simp [hz]
      · simp [ho, zmod2_add_self]
    · simp [hxp]
  have hind_1 : indFun (rfsU1 g h) = indFun (rfsUp g h) * rfsEvalPoly g h := by
    funext x
    simp only [Pi.mul_apply, rfsU1, indFun, Finset.mem_filter]
    by_cases hxp : x ∈ rfsUp g h
    · simp only [hxp, ↓reduceIte, one_mul]
      rw [rfsEvalPoly_eq_on_up g hxp]
      rcases zmod2_eq_zero_or_one (rfsEval g h x) with hz | ho
      · simp [hz]
      · simp [ho]
    · simp [hxp]
  have hdeg_eval := mldeg_rfsEvalPoly_le g h
  have hdeg_eval1 : mldeg (1 + rfsEvalPoly g h) ≤ d ^ h := by
    rw [← mem_polyLe_iff_mldeg_le]
    exact Submodule.add_mem _ (one_mem_polyLe (ZMod 2) _ _) ((mem_polyLe_iff_mldeg_le _).mpr hdeg_eval)
  have ha_0 : aMinDeg (rfsU0 g h)ᶜ ≤ mldeg (indFun (rfsUp g h)) + d ^ h := by
    have hvan : indFun (rfsU0 g h) ∈ vanishingIdeal (rfsU0 g h)ᶜ :=
      indFun_mem_vanishingIdeal_compl _
    have hne : indFun (rfsU0 g h) ≠ 0 := (indFun_ne_zero_iff _).mpr h0_ne
    have hle := aMinDeg_le_mldeg hvan hne
    rw [hind_0] at hle
    exact le_trans hle (le_trans (mldeg_mul_le _ _) (Nat.add_le_add_left hdeg_eval1 _))
  have ha_1 : aMinDeg (rfsU1 g h)ᶜ ≤ mldeg (indFun (rfsUp g h)) + d ^ h := by
    have hvan : indFun (rfsU1 g h) ∈ vanishingIdeal (rfsU1 g h)ᶜ :=
      indFun_mem_vanishingIdeal_compl _
    have hne : indFun (rfsU1 g h) ≠ 0 := (indFun_ne_zero_iff _).mpr h1_ne
    have hle := aMinDeg_le_mldeg hvan hne
    rw [hind_1] at hle
    exact le_trans hle (le_trans (mldeg_mul_le _ _) (Nat.add_le_add_left hdeg_eval _))
  have h2_0 := lemma2_a_add_reg_eq h0_ne
  have h2_1 := lemma2_a_add_reg_eq h1_ne
  have hgap := rfsRegP_sub_rfsReg0 hd_le hh
  have ha_0' : aMinDeg (rfsU0 g h)ᶜ ≤
      (2 ^ n - n) * ∑ j ∈ Finset.range (h - 1), 2 ^ (j * n) * d ^ (h - 1 - j) + d ^ h :=
    le_trans ha_0 (Nat.add_le_add_right hind_p_deg _)
  have ha_1' : aMinDeg (rfsU1 g h)ᶜ ≤
      (2 ^ n - n) * ∑ j ∈ Finset.range (h - 1), 2 ^ (j * n) * d ^ (h - 1 - j) + d ^ h :=
    le_trans ha_1 (Nat.add_le_add_right hind_p_deg _)
  refine ⟨hreg_p, by omega, by omega⟩

/-! ## Section 3: Majority RFS Symmetry & Versatility (`Lemmas 12–15`) -/

/-- Recursive `1̂_h` symmetry vector (`b = true`) and all-zero vector (`b = false`). -/
noncomputable def rfsOneHat (n : ℕ) : (h : ℕ) → Bool → Cube (rfsDim n h)
  | 0 => fun _ => fun _ => false
  | 1 => fun b => fun _ => b
  | h' + 2 => fun b =>
    joinChildren (Nat.succ_pos h') fun σ =>
      rfsOneHat n (h' + 1) (if b then decide (dotBool σ (fun _ => true) = 1) else false)

-- Bitwise XOR of two Boolean vectors.
private def xorCube {m : ℕ} (x y : Cube m) : Cube m :=
  fun i => Bool.xor (x i) (y i)

-- `rfsOneHat n h false` is identically `false`.
private theorem rfsOneHat_false (n h : ℕ) : rfsOneHat n h false = fun _ => false := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases h with
    | zero => rfl
    | succ h =>
      funext idx
      simp [rfsOneHat, joinChildren, ih]

-- `rfsPromise` and `rfsEval` invariance under `xorCube · (rfsOneHat n h b)` for odd `n`.
private theorem rfs_xor_oneHat_spec {n : ℕ} (hodd : Odd n) :
    ∀ (h : ℕ), 1 ≤ h → ∀ (b : Bool) (x : Cube (rfsDim n h)),
      (rfsPromise (majFun n) h (xorCube x (rfsOneHat n h b)) ↔ rfsPromise (majFun n) h x) ∧
      (rfsEval (majFun n) h (xorCube x (rfsOneHat n h b)) =
        rfsEval (majFun n) h x + (if b then 1 else 0)) := by
  intro h _hh b x
  induction h generalizing b with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      cases b with
      | false =>
        have hxor : xorCube x (rfsOneHat n 1 false) = x := by
          funext i; simp [xorCube, rfsOneHat]
        rw [hxor]
        simp [rfsPromise, rfsEval]
      | true =>
        have hxor : xorCube x (rfsOneHat n 1 true) = fun i => !x i := by
          funext i; simp [xorCube, rfsOneHat]
        rw [hxor]
        exact ⟨Iff.rfl, (majFun_not_of_odd hodd x).trans (add_comm _ _)⟩
    | succ h =>
      have hh' := Nat.succ_pos h
      have hslice : ∀ σ : Cube n,
          childSlice hh' (xorCube x (rfsOneHat n (h + 2) b)) σ =
            xorCube (childSlice hh' x σ)
              (rfsOneHat n (h + 1) (if b then decide (dotBool σ (fun _ => true) = 1) else false)) := by
        intro σ
        funext j
        simp [childSlice, xorCube, rfsOneHat, joinChildren]
      have hchild_ih : ∀ σ : Cube n,
          (rfsPromise (majFun n) (h + 1) (childSlice hh' (xorCube x (rfsOneHat n (h + 2) b)) σ) ↔
            rfsPromise (majFun n) (h + 1) (childSlice hh' x σ)) ∧
          rfsEval (majFun n) (h + 1) (childSlice hh' (xorCube x (rfsOneHat n (h + 2) b)) σ) =
            rfsEval (majFun n) (h + 1) (childSlice hh' x σ) +
              (if b then dotBool σ (fun _ => true) else 0) := by
        intro σ
        rw [hslice σ]
        have hi := ih hh' (if b then decide (dotBool σ (fun _ => true) = 1) else false) (childSlice hh' x σ)
        refine ⟨hi.1, ?_⟩
        rw [hi.2]
        cases b with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          congr 1
          rcases zmod2_eq_zero_or_one (dotBool σ (fun _ => true)) with hz | ho
          · simp [hz]
          · simp [ho]
      have hsec : rfsRootSecret (majFun n) h (xorCube x (rfsOneHat n (h + 2) b)) =
          fun i => if b then !(rfsRootSecret (majFun n) h x i) else rfsRootSecret (majFun n) h x i := by
        funext i
        unfold rfsRootSecret
        rw [(hchild_ih (elemBasis i)).2, dotBool_elemBasis]
        cases b with
        | false => simp
        | true =>
          have h1 : boolToField (ZMod 2) (true : Bool) = 1 := rfl
          rw [h1]
          rcases zmod2_eq_zero_or_one (rfsEval (majFun n) (h + 1) (childSlice hh' x (elemBasis i))) with hz | ho
          · simp [hz]
          · simp [ho, zmod2_add_self]
      constructor
      · unfold rfsPromise
        refine and_congr (forall_congr' fun σ => (hchild_ih σ).1) ?_
        constructor <;> intro hall σ
        · have h0 := hall σ
          rw [(hchild_ih σ).2, hsec] at h0
          cases b with
          | false => simpa using h0
          | true =>
            simp only [↓reduceIte] at h0
            have hxor_s : (fun i => !(rfsRootSecret (majFun n) h x i)) =
                (fun i => Bool.xor (rfsRootSecret (majFun n) h x i) true) := by
              funext i; simp
            rw [hxor_s, dotBool_xor_right] at h0
            have hd_eq : dotBool σ (fun _ => true) + rfsEval (majFun n) (h + 1) (childSlice hh' x σ) =
                dotBool σ (fun _ => true) + dotBool σ (rfsRootSecret (majFun n) h x) := by
              calc _ = rfsEval (majFun n) (h + 1) (childSlice hh' x σ) + dotBool σ (fun _ => true) := add_comm _ _
                _ = dotBool σ (rfsRootSecret (majFun n) h x) + dotBool σ (fun _ => true) := h0
                _ = _ := add_comm _ _
            exact add_left_cancel hd_eq
        · rw [(hchild_ih σ).2, hsec, hall σ]
          cases b with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            have hxor_s : (fun i => !(rfsRootSecret (majFun n) h x i)) =
                (fun i => Bool.xor (rfsRootSecret (majFun n) h x i) true) := by
              funext i; simp
            rw [hxor_s, dotBool_xor_right]
      · change majFun n (rfsRootSecret (majFun n) h (xorCube x (rfsOneHat n (h + 2) b))) =
          majFun n (rfsRootSecret (majFun n) h x) + (if b then 1 else 0)
        rw [hsec]
        cases b with
        | false => simp
        | true => simp [majFun_not_of_odd hodd, add_comm]

/-- **`Lemma 12` (`1̂_h` XOR Symmetry for Majority RFS):**
For odd `n` and `1 ≤ h`, `x ∈ rfsU0 (majFun n) h ↔ xor x (rfsOneHat n h true) ∈ rfsU1 (majFun n) h`. -/
theorem lemma12_oneHat_mem_iff {n h : ℕ} (hodd : Odd n) (hh : 1 ≤ h)
    (x : Cube (rfsDim n h)) :
    x ∈ rfsU0 (majFun n) h ↔
      (fun i => Bool.xor (x i) (rfsOneHat n h true i)) ∈ rfsU1 (majFun n) h := by
  have hspec := rfs_xor_oneHat_spec hodd h hh true x
  simp only [mem_rfsU0, mem_rfsU1]
  have h10 : ∀ a : ZMod 2, a = 0 ↔ a + 1 = 1 := fun a => by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  exact and_congr hspec.1.symm (by
    change rfsEval (majFun n) h x = 0 ↔ rfsEval (majFun n) h (xorCube x (rfsOneHat n h true)) = 1
    rw [hspec.2]; simp only [↓reduceIte]; exact h10 _)

/-- **`Lemma 13` (Standard Monomial & Regularity Equality for Majority RFS):**
For odd `n` and `1 ≤ h`, `SM (rfsU0 (majFun n) h) = SM (rfsU1 (majFun n) h)` and
`reg (rfsU0 (majFun n) h) = reg (rfsU1 (majFun n) h)`. -/
theorem lemma13_maj_SM_eq {n h : ℕ} (hodd : Odd n) (hh : 1 ≤ h) :
    SM (rfsU0 (majFun n) h) = SM (rfsU1 (majFun n) h) ∧
    reg (rfsU0 (majFun n) h) = reg (rfsU1 (majFun n) h) := by
  have hLM_eq : LM (rfsU0 (majFun n) h) = LM (rfsU1 (majFun n) h) :=
    lm_eq_of_xor_equiv (rfsOneHat n h true) (lemma12_oneHat_mem_iff hodd hh)
  have hSM : SM (rfsU0 (majFun n) h) = SM (rfsU1 (majFun n) h) := by simp [SM, hLM_eq]
  refine ⟨hSM, ?_⟩
  rw [lemma1_reg_eq_sup_SM, lemma1_reg_eq_sup_SM, hSM]

-- Elementary reduction modulo `vanishingIdeal V`: every polynomial equals a `SM V` combination on `V`.
private theorem exists_sm_rep_on {m : ℕ} (V : Finset (Cube m)) (p : FuncSpace (ZMod 2) m) :
    ∃ r : FuncSpace (ZMod 2) m, mlSupport r ⊆ SM V ∧ ∀ x ∈ V, r x = p x := by
  have hk : ∀ k : ℕ, ∀ q : FuncSpace (ZMod 2) m, (q = 0 ∨ termCode (lm q) ≤ k) →
      ∃ r : FuncSpace (ZMod 2) m, mlSupport r ⊆ SM V ∧ ∀ x ∈ V, r x = q x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro q hq
      by_cases hq0 : q = 0
      · subst hq0; exact ⟨0, by simp [mlSupport], fun _ _ => rfl⟩
      · have hle : termCode (lm q) ≤ k := hq.resolve_left hq0
        let T := lm q
        by_cases hT : T ∈ LM V
        · simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and] at hT
          rcases hT with ⟨v, hvV, hv0, hvl⟩
          by_cases hsum0 : q + v = 0
          · refine ⟨0, by simp [mlSupport], fun x hx => ?_⟩
            have hqv := congrFun hsum0 x
            have hvx := hvV x hx
            have h0 : q x + v x = 0 := hqv
            rw [hvx, add_zero] at h0
            exact h0.symm
          · have hlt' := termCode_lm_add_lt hq0 hv0 hvl.symm hsum0
            have hk' : termCode (lm (q + v)) < k := lt_of_lt_of_le hlt' hle
            rcases ih (termCode (lm (q + v))) hk' (q + v) (Or.inr (le_refl _)) with
              ⟨r, hr_supp, hr_eq⟩
            refine ⟨r, hr_supp, fun x hx => ?_⟩
            rw [hr_eq x hx, Pi.add_apply, hvV x hx, add_zero]
        · have hT_sm : T ∈ SM V := by simp [SM, hT]
          by_cases hsum0 : q + monomialFun (ZMod 2) T = 0
          · refine ⟨monomialFun (ZMod 2) T, ?_, fun x _ => ?_⟩
            · intro U hU
              have hU_eq : U = T := by
                by_contra hne
                have hc : mlCoeff (monomialFun (ZMod 2) T) U = 0 := by
                  rw [mlCoeff_monomialFun]; simp [Ne.symm hne]
                simp [mlSupport, hc] at hU
              rw [hU_eq]; exact hT_sm
            · have hqm := congrFun hsum0 x
              have hq' : q x = monomialFun (ZMod 2) T x := by
                rcases zmod2_eq_zero_or_one (q x) with h0 | h1 <;>
                  rcases zmod2_eq_zero_or_one (monomialFun (ZMod 2) T x) with m0 | m1 <;>
                  simp_all [zmod2_add_self]
              exact hq'.symm
          · have hlt' := termCode_lm_add_lt hq0 (monomialFun_zmod2_ne_zero T) (lm_monomialFun T).symm hsum0
            have hk' : termCode (lm (q + monomialFun (ZMod 2) T)) < k := lt_of_lt_of_le hlt' hle
            rcases ih _ hk' (q + monomialFun (ZMod 2) T) (Or.inr (le_refl _)) with
              ⟨r, hr_supp, hr_eq⟩
            refine ⟨r + monomialFun (ZMod 2) T, ?_, fun x hx => ?_⟩
            · intro U hU
              by_cases hUT : U = T
              · rw [hUT]; exact hT_sm
              · have hc0 : mlCoeff (monomialFun (ZMod 2) T) U = 0 := by
                  rw [mlCoeff_monomialFun]; simp [Ne.symm hUT]
                have hcr : mlCoeff r U ≠ 0 := by
                  by_contra h0
                  have hsum : mlCoeff (r + monomialFun (ZMod 2) T) U = 0 := by
                    rw [mlCoeff_add, h0, hc0, add_zero]
                  simp [mlSupport, hsum] at hU
                exact hr_supp (by simp [mlSupport, hcr])
            · rw [Pi.add_apply, hr_eq x hx, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
  exact hk (termCode (lm p)) p (Or.inr (le_refl _))

-- Any nonempty `V ⊆ Cube m` has an element of `SM V` whose sum over `V` is `1`.
private theorem exists_odd_sum_monomial_in_SM {m : ℕ} {V : Finset (Cube m)} (hV : V.Nonempty) :
    ∃ β ∈ SM V, ∑ x ∈ V, monomialFun (ZMod 2) β x = 1 := by
  classical
  rcases hV with ⟨x₀, hx₀⟩
  let p : FuncSpace (ZMod 2) m := fun x => if x = x₀ then 1 else 0
  rcases exists_sm_rep_on V p with ⟨r, hr_supp, hr_eq⟩
  have hsum1 : (∑ x ∈ V, r x) = 1 := by
    rw [Finset.sum_congr rfl fun x hx => hr_eq x hx]; simp only [p]; rw [Finset.sum_ite_eq']; simp [hx₀]
  have hr_exp : (∑ x ∈ V, r x) = ∑ T ∈ mlSupport r, ∑ x ∈ V, monomialFun (ZMod 2) T x := by
    have hrx : ∀ x : Cube m, r x = ∑ T ∈ mlSupport r, monomialFun (ZMod 2) T x := fun x => by
      simpa [Finset.sum_apply] using congrFun (sum_mlSupport_monomialFun r) x
    simp_rw [hrx]; rw [Finset.sum_comm]
  by_contra hnone; push Not at hnone
  have hzero : (∑ x ∈ V, r x) = 0 := by
    rw [hr_exp]; refine Finset.sum_eq_zero fun T hT => ?_
    rcases zmod2_eq_zero_or_one (∑ x ∈ V, monomialFun (ZMod 2) T x) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone T (hr_supp hT))
  rw [hzero] at hsum1; exact zero_ne_one hsum1

-- Any coordinate fixed constantly on `Z` is excluded from every standard monomial in `SM Z`.
private theorem mem_SM_disjoint_of_const {m : ℕ} {Z : Finset (Cube m)} {E : Finset (Fin m)}
    (hconst : ∀ e ∈ E, ∃ b : Bool, ∀ x ∈ Z, x e = b) :
    ∀ T ∈ SM Z, Disjoint T E := by
  intro T hT
  rw [Finset.disjoint_left]
  intro e heT heE
  rcases hconst e heE with ⟨b, hb⟩
  have he_lm : {e} ∈ LM Z := by
    simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and]
    cases b with
    | false =>
      refine ⟨monomialFun (ZMod 2) {e}, fun x hx => ?_, monomialFun_zmod2_ne_zero {e}, lm_monomialFun _⟩
      simp [monomialFun_eq_ite, hb x hx]
    | true =>
      rcases lm_prod_var_add_one ({e} : Finset (Fin m)) with ⟨hq0, hqlm⟩
      refine ⟨fun x => ∏ i ∈ ({e} : Finset (Fin m)), (monomialFun (ZMod 2) {i} x + 1),
        fun x hx => ?_, hq0, hqlm⟩
      simp [monomialFun_eq_ite, hb x hx, zmod2_add_self]
  have hT_lm : T ∈ LM Z := mem_LM_of_subset he_lm (Finset.singleton_subset_iff.mpr heT)
  simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and] at hT
  exact hT hT_lm

-- Block slice of `x : Cube (k * m)` at block `i : Fin k`.
private def finBlockSlice {k m : ℕ} (x : Cube (k * m)) (i : Fin k) : Cube m :=
  fun j => x (finBlockEquiv k m (i, j))

-- Product set inside `Cube (k * m)` defined by block sets `V : Fin k → Finset (Cube m)`.
private noncomputable def finProdSet {k m : ℕ} (V : Fin k → Finset (Cube m)) : Finset (Cube (k * m)) := by
  classical
  exact Finset.univ.filter (fun x => ∀ i : Fin k, finBlockSlice x i ∈ V i)

-- Regularity subadditivity for `finProdSet`: `reg (finProdSet V) ≤ ∑ i, reg (V i)`.
private theorem reg_finProdSet_le {k m : ℕ} (V : Fin k → Finset (Cube m)) :
    reg (finProdSet V) ≤ ∑ i : Fin k, reg (V i) := by
  induction k with
  | zero =>
    have h0 := reg_le_dim (finProdSet V)
    simpa using h0
  | succ k ih =>
    let e : Fin (k * m + m) ≃ Fin ((k + 1) * m) := finCongr (by ring)
    let P := prodSet (finProdSet (fun i : Fin k => V i.castSucc)) (V (Fin.last k))
    have himg : finProdSet V ⊆ P.image (reindexCubeEquiv e).symm := by
      intro x hx
      have hxV := (Finset.mem_filter.mp hx).2
      let y : Cube (k * m + m) := fun idx => x (e idx)
      refine Finset.mem_image.mpr ⟨y, ?_, ?_⟩
      · simp only [P, prodSet, Finset.mem_image, Finset.mem_product]
        refine ⟨((splitCube y).1, (splitCube y).2), ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩,
          joinCube_splitCube y⟩
        · have hi := hxV i.castSucc
          have heq : finBlockSlice (splitCube (n₁ := k * m) (n₂ := m) y).1 i =
              finBlockSlice x i.castSucc := by
            funext j; simp [splitCube, y, finBlockSlice, finBlockEquiv, e]
          rw [heq]; exact hi
        · have hl := hxV (Fin.last k)
          have heq : (splitCube (n₁ := k * m) (n₂ := m) y).2 = finBlockSlice x (Fin.last k) := by
            funext j; simp [splitCube, y, finBlockSlice, finBlockEquiv, e]
            congr 1
          rw [heq]; exact hl
      · funext idx; simp [reindexCubeEquiv, reindexCube, y]
    have h1 := reg_mono himg
    have h2 : reg (P.image (reindexCubeEquiv e).symm) = reg P := by
      have himg_eq : P.image (reindexCubeEquiv e).symm = P.image (reindexCube e.symm) := rfl
      have hrei := reg_reindex e (P.image (reindexCube e.symm))
      have hback : (P.image (reindexCube e.symm)).image (reindexCube e) = P := by
        ext z; simp only [Finset.mem_image]
        refine ⟨?_, fun hz => ⟨reindexCube e.symm z, ⟨z, hz, rfl⟩, funext fun i => by simp [reindexCube]⟩⟩
        rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hinv : reindexCube e (reindexCube e.symm u) = u := funext fun i => by simp [reindexCube]
        rwa [hinv]
      rw [hback] at hrei; rw [himg_eq, ← hrei]
    have h3 := reg_prodSet_le (finProdSet (fun i : Fin k => V i.castSucc)) (V (Fin.last k))
    have h4 := ih (fun i : Fin k => V i.castSucc)
    have hsum : (∑ i : Fin (k + 1), reg (V i)) = (∑ i : Fin k, reg (V i.castSucc)) + reg (V (Fin.last k)) :=
      Fin.sum_univ_castSucc (fun i => reg (V i))
    dsimp only [P] at h1 h2
    omega

/-- Recursive set of indices belonging to the `n ^ h` elementary leaves of height `h`. -/
noncomputable def elemLeafSet (n : ℕ) : (h : ℕ) → Finset (Fin (rfsDim n h))
  | 0 => ∅
  | 1 => Finset.univ
  | h' + 2 =>
    Finset.univ.filter (fun idx =>
      let p := childEquiv (Nat.succ_pos h') idx
      (∃ i : Fin n, p.1 = elemBasis i) ∧ p.2 ∈ elemLeafSet n (h' + 1))

/-- Cardinality of `elemLeafSet n h` is `n ^ h` for `1 ≤ h`. -/
theorem card_elemLeafSet (n h : ℕ) (hh : 1 ≤ h) :
    (elemLeafSet n h).card = n ^ h := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      unfold elemLeafSet
      rw [Finset.card_univ, Fintype.card_fin]
      change rfsDim n 1 = n ^ 1
      simp [rfsDim]
    | succ h =>
      have hh' := Nat.succ_pos h
      let S : Finset (Cube n × Fin (rfsDim n (h + 1))) :=
        ((Finset.univ : Finset (Fin n)).image elemBasis) ×ˢ elemLeafSet n (h + 1)
      have hbij : (elemLeafSet n (h + 2)).card = S.card := by
        apply Finset.card_bij (fun idx _ => childEquiv hh' idx)
        · intro idx hidx
          have hmem := (Finset.mem_filter.mp hidx).2
          rcases hmem.1 with ⟨i, hi⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩, hmem.2⟩
        · intro idx₁ _ idx₂ _ hEq
          exact (childEquiv hh').injective hEq
        · rintro ⟨σ, j⟩ hij
          rcases Finset.mem_product.mp hij with ⟨hσ_img, hj⟩
          rcases Finset.mem_image.mp hσ_img with ⟨i, _, hi⟩
          refine ⟨(childEquiv hh').symm (σ, j), ?_, by simp⟩
          simp only [elemLeafSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact ⟨⟨i, hi.symm⟩, hj⟩
      dsimp only [S] at hbij
      rw [hbij, Finset.card_product, Finset.card_image_of_injective _ elemBasis_injective,
        Finset.card_univ, Fintype.card_fin, ih hh', ← pow_succ']

-- Elementary leaf values along `rfsUp g h` uniquely determine `rfsEval g h`.
private theorem rfsEval_eq_of_elemLeafSet_eq {n h : ℕ} (g : FuncSpace (ZMod 2) n) (hh : 1 ≤ h)
    {x y : Cube (rfsDim n h)} (hx : x ∈ rfsUp g h) (hy : y ∈ rfsUp g h)
    (heq : supportBool x ∩ elemLeafSet n h = supportBool y ∩ elemLeafSet n h) :
    rfsEval g h x = rfsEval g h y := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      have hxy : x = y := by
        funext i
        have hi : i ∈ supportBool x ↔ i ∈ supportBool y := by
          have := congrArg (fun s => i ∈ s) heq
          simpa [elemLeafSet] using this
        simpa [supportBool] using hi
      rw [hxy]
    | succ h =>
      have hh' := Nat.succ_pos h
      have hxp := mem_rfsUp.mp hx
      have hyp := mem_rfsUp.mp hy
      unfold rfsEval
      congr 1
      funext i
      have hcx : childSlice hh' x (elemBasis i) ∈ rfsUp g (h + 1) :=
        mem_rfsUp.mpr (hxp.1 (elemBasis i))
      have hcy : childSlice hh' y (elemBasis i) ∈ rfsUp g (h + 1) :=
        mem_rfsUp.mpr (hyp.1 (elemBasis i))
      have heq_child : supportBool (childSlice hh' x (elemBasis i)) ∩ elemLeafSet n (h + 1) =
          supportBool (childSlice hh' y (elemBasis i)) ∩ elemLeafSet n (h + 1) := by
        ext j
        have hmem_idx : (childEquiv hh').symm (elemBasis i, j) ∈ elemLeafSet n (h + 2) ↔
            j ∈ elemLeafSet n (h + 1) := by
          simp [elemLeafSet]
        have hmem_s := congrArg (fun s => (childEquiv hh').symm (elemBasis i, j) ∈ s) heq
        simp only [Finset.mem_inter, supportBool, Finset.mem_filter, Finset.mem_univ, true_and, hmem_idx] at hmem_s ⊢
        by_cases hj : j ∈ elemLeafSet n (h + 1)
        · simp [childSlice, hj] at hmem_s ⊢; exact hmem_s
        · simp [hj]
      rw [ih hh' hcx hcy heq_child]

-- For odd `n` and `x ∈ rfsU0 (majFun n) h`, `|(supportBool x) ∩ elemLeafSet n h| ≤ n^h - ((n+1)/2)^h`.
private theorem card_elemLeaf_u0_le {n h : ℕ} (hodd : Odd n) (hh : 1 ≤ h)
    {x : Cube (rfsDim n h)} (hx : x ∈ rfsU0 (majFun n) h) :
    ((elemLeafSet n h \ supportBool x).card) ≥ ((n + 1) / 2) ^ h ∧
    (supportBool x ∩ elemLeafSet n h).card ≤ n ^ h - ((n + 1) / 2) ^ h := by
  have hzeros : ((n + 1) / 2) ^ h ≤ (elemLeafSet n h \ supportBool x).card := by
    induction h with
    | zero => omega
    | succ h ih =>
      cases h with
      | zero =>
        have hx0 : majFun n x = 0 := (mem_rfsU0.mp hx).2
        have hwt : hammingWeight x < (n + 1) / 2 := by
          simp [majFun] at hx0
          change hammingWeight x < (n + 1) / 2 at hx0
          exact hx0
        have he1 : elemLeafSet n 1 = Finset.univ := rfl
        rw [he1, pow_one, Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl, Fintype.card_fin]
        change (n + 1) / 2 ≤ n - hammingWeight x
        rcases hodd with ⟨k, rfl⟩
        omega
      | succ h =>
        have hh' := Nat.succ_pos h
        obtain ⟨hxp, hx0⟩ := mem_rfsU0.mp hx
        have hsec0 : (Finset.univ.filter (fun i : Fin n => rfsRootSecret (majFun n) h x i = false)).card ≥
            (n + 1) / 2 := by
          change majFun n (rfsRootSecret (majFun n) h x) = 0 at hx0
          have hwt : hammingWeight (rfsRootSecret (majFun n) h x) < (n + 1) / 2 := by
            by_contra hge
            simp [majFun, le_of_not_gt hge] at hx0
          have hfilt : Finset.univ.filter (fun i : Fin n => rfsRootSecret (majFun n) h x i = false) =
              (supportBool (rfsRootSecret (majFun n) h x))ᶜ := by
            ext i; simp [supportBool]
          rw [hfilt, Finset.card_compl, Fintype.card_fin]
          change (n + 1) / 2 ≤ n - hammingWeight (rfsRootSecret (majFun n) h x)
          rcases hodd with ⟨k, rfl⟩
          omega
        let badI := Finset.univ.filter (fun i : Fin n => rfsRootSecret (majFun n) h x i = false)
        let S := badI.biUnion (fun i =>
          (elemLeafSet n (h + 1) \ supportBool (childSlice hh' x (elemBasis i))).image
            (fun j => (childEquiv hh').symm (elemBasis i, j)))
        have hS_sub : S ⊆ elemLeafSet n (h + 2) \ supportBool x := by
          intro idx hidx
          rcases Finset.mem_biUnion.mp hidx with ⟨i, _, hj_img⟩
          rcases Finset.mem_image.mp hj_img with ⟨j, hj, rfl⟩
          have hj_sdiff := Finset.mem_sdiff.mp hj
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · simp only [elemLeafSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
            exact ⟨⟨i, rfl⟩, hj_sdiff.1⟩
          · intro hmem_sb
            apply hj_sdiff.2
            simp only [supportBool, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_sb ⊢
            exact hmem_sb
        have hdisj : ∀ i₁ ∈ badI, ∀ i₂ ∈ badI, i₁ ≠ i₂ →
            Disjoint
              ((elemLeafSet n (h + 1) \ supportBool (childSlice hh' x (elemBasis i₁))).image
                (fun j => (childEquiv hh').symm (elemBasis i₁, j)))
              ((elemLeafSet n (h + 1) \ supportBool (childSlice hh' x (elemBasis i₂))).image
                (fun j => (childEquiv hh').symm (elemBasis i₂, j))) := by
          intro i₁ _ i₂ _ hne; rw [Finset.disjoint_left]; intro idx h1 h2
          rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j₂, _, hEq⟩
          exact hne (elemBasis_injective (congrArg Prod.fst (by
            have hp := congrArg (childEquiv hh') hEq
            simp only [Equiv.apply_symm_apply] at hp; exact hp)).symm)
        have hcard_each : ∀ i ∈ badI,
            ((n + 1) / 2) ^ (h + 1) ≤
              ((elemLeafSet n (h + 1) \ supportBool (childSlice hh' x (elemBasis i))).image
                (fun j => (childEquiv hh').symm (elemBasis i, j))).card := by
          intro i hi
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ hEq => by
            have := congrArg (childEquiv hh') hEq
            simp only [Equiv.apply_symm_apply] at this
            exact congrArg Prod.snd this)]
          have hi_f : rfsRootSecret (majFun n) h x i = false := (Finset.mem_filter.mp hi).2
          have hce : rfsEval (majFun n) (h + 1) (childSlice hh' x (elemBasis i)) = 0 := by
            rcases zmod2_eq_zero_or_one (rfsEval (majFun n) (h + 1) (childSlice hh' x (elemBasis i)))
              with hz | ho
            · exact hz
            · simp [rfsRootSecret, ho] at hi_f
          have hchild_u0 : childSlice hh' x (elemBasis i) ∈ rfsU0 (majFun n) (h + 1) :=
            mem_rfsU0.mpr ⟨hxp.1 (elemBasis i), hce⟩
          exact ih hh' hchild_u0
        calc ((n + 1) / 2) ^ (h + 2)
            = ((n + 1) / 2) * ((n + 1) / 2) ^ (h + 1) := by rw [pow_succ']
          _ ≤ badI.card * ((n + 1) / 2) ^ (h + 1) := Nat.mul_le_mul_right _ hsec0
          _ = ∑ _i ∈ badI, ((n + 1) / 2) ^ (h + 1) := by simp
          _ ≤ ∑ i ∈ badI, ((elemLeafSet n (h + 1) \ supportBool (childSlice hh' x (elemBasis i))).image
                (fun j => (childEquiv hh').symm (elemBasis i, j))).card := Finset.sum_le_sum hcard_each
          _ = S.card := (Finset.card_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hdisj i₁ hi₁ i₂ hi₂ hne)).symm
          _ ≤ (elemLeafSet n (h + 2) \ supportBool x).card := Finset.card_le_card hS_sub
  refine ⟨hzeros, ?_⟩
  have hpart : (supportBool x ∩ elemLeafSet n h).card + (elemLeafSet n h \ supportBool x).card =
      (elemLeafSet n h).card := by
    rw [Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff (elemLeafSet n h) (supportBool x)
  rw [card_elemLeafSet n h hh] at hpart
  omega

-- Arithmetic recurrence `(2^n - n) * rfsReg0 n d h + n * rfsRegP n d h = rfsRegP n d (h + 1)`.
private theorem lemma14_reg_recurrence {n h : ℕ} (hodd : Odd n) (hh : 1 ≤ h) :
    let d := (n + 1) / 2
    (2 ^ n - n) * rfsReg0 n d h + n * rfsRegP n d h = rfsRegP n d (h + 1) := by
  intro d
  have hd_le : d ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
  have hn2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  unfold rfsReg0 rfsRegP
  have hsplit_ico : (∑ j ∈ Finset.Ico 1 (h + 1), 2 ^ (j * n) * d ^ (h - j)) =
      2 ^ n * d ^ (h - 1) + 2 ^ n * ∑ j ∈ Finset.Ico 1 h, 2 ^ (j * n) * d ^ (h - 1 - j) := by
    have h1 : Finset.Ico 1 (h + 1) = insert 1 (Finset.Ico 2 (h + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), one_mul]
    congr 1
    have hbij : (∑ j ∈ Finset.Ico 2 (h + 1), 2 ^ (j * n) * d ^ (h - j)) =
        ∑ j ∈ Finset.Ico 1 h, 2 ^ ((j + 1) * n) * d ^ (h - 1 - j) := by
      apply Finset.sum_bij (fun j _ => j - 1)
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ hEq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro j hj; refine ⟨j + 1, Finset.mem_Ico.mpr ?_, by omega⟩
        simp only [Finset.mem_Ico] at hj; omega
      · intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j), show h - j = h - 1 - (j - 1) by omega]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_mul, one_mul, pow_add]; ring
  have hsplit_range : (∑ j ∈ Finset.range h, 2 ^ (j * n) * d ^ (h - 1 - j)) =
      d ^ (h - 1) + ∑ j ∈ Finset.Ico 1 h, 2 ^ (j * n) * d ^ (h - 1 - j) := by
    have hr : Finset.range h = insert 0 (Finset.Ico 1 h) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp
  simp only [Nat.add_sub_cancel]
  rw [hsplit_ico, hsplit_range]
  have hpow_d : d ^ h = d * d ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
  have hodd_id : 2 * d = n + 1 := by rcases hodd with ⟨k, rfl⟩; omega
  rw [hpow_d]
  zify [hd_le, hn2]
  have hodd_z : (2 : ℤ) * d = n + 1 := by exact_mod_cast hodd_id
  have hn_z : (n : ℤ) = 2 * (d : ℤ) - 1 := by omega
  rw [hn_z]
  ring

-- Lower bound `n ^ h ≤ rfsRegP n ((n + 1) / 2) h` for odd `n` and `1 ≤ h`.
private theorem pow_le_rfsRegP {n h : ℕ} (hodd : Odd n) (hh : 1 ≤ h) :
    n ^ h ≤ rfsRegP n ((n + 1) / 2) h := by
  induction h with
  | zero => omega
  | succ h' ih' =>
    cases h' with
    | zero => simp [rfsRegP]
    | succ h' =>
      have hh'' := Nat.succ_pos h'
      have hrec := lemma14_reg_recurrence hodd hh''
      rw [pow_succ']
      calc n * n ^ (h' + 1) ≤ n * rfsRegP n ((n + 1) / 2) (h' + 1) := Nat.mul_le_mul_left n (ih' hh'')
        _ ≤ (2 ^ n - n) * rfsReg0 n ((n + 1) / 2) (h' + 1) + n * rfsRegP n ((n + 1) / 2) (h' + 1) :=
            Nat.le_add_left _ _
        _ = rfsRegP n ((n + 1) / 2) (h' + 2) := hrec

-- Combine maximal elementary-leaf intersection `MT` with complement odd-sum monomial `β` on `T`.
private theorem lemma14_odd_sum_union {n h : ℕ} (T Z : Finset (Cube (rfsDim n h)))
    (MT : Finset (Fin (rfsDim n h))) (β : Finset (Fin (rfsDim n h)))
    (hMT_sub : MT ⊆ elemLeafSet n h)
    (hMT_max : ∀ S ∈ T.image (fun x => supportBool x ∩ elemLeafSet n h), S.card ≤ MT.card)
    (hZ_def : Z = T.filter (fun x => supportBool x ∩ elemLeafSet n h = MT))
    (hβsum : ∑ x ∈ Z, monomialFun (ZMod 2) β x = 1) :
    ∑ x ∈ T, monomialFun (ZMod 2) (MT ∪ β) x = 1 := by
  have hT_filt : ∀ x ∈ T, monomialFun (ZMod 2) (MT ∪ β) x =
      if x ∈ Z then monomialFun (ZMod 2) β x else 0 := by
    intro x hx
    rw [← congrFun (monomialFun_mul (ZMod 2) MT β) x, Pi.mul_apply]
    by_cases hxZ : x ∈ Z
    · have hx_mt : supportBool x ∩ elemLeafSet n h = MT := by
        rw [hZ_def] at hxZ; exact (Finset.mem_filter.mp hxZ).2
      have hsub : MT ⊆ supportBool x := by rw [← hx_mt]; exact Finset.inter_subset_left
      have hm1 : monomialFun (ZMod 2) MT x = 1 := by
        rw [monomialFun_eq_ite]
        have hall : ∀ i ∈ MT, x i = true := fun i hi =>
          (Finset.mem_filter.mp (hsub hi)).2
        split_ifs
        rfl
      simp [hxZ, hm1]
    · have h0 : monomialFun (ZMod 2) MT x = 0 := by
        rw [monomialFun_eq_ite]
        split_ifs with hall
        · have hsub : MT ⊆ supportBool x ∩ elemLeafSet n h := fun i hi =>
            Finset.mem_inter.mpr ⟨by simp [supportBool, hall i hi], hMT_sub hi⟩
          have hle := hMT_max (supportBool x ∩ elemLeafSet n h) (Finset.mem_image_of_mem _ hx)
          have heq := Finset.eq_of_subset_of_card_le hsub hle
          exact absurd (by rw [hZ_def]; exact Finset.mem_filter.mpr ⟨hx, heq.symm⟩) hxZ
        · rfl
      simp [hxZ, h0]
  rw [Finset.sum_congr rfl hT_filt, ← Finset.sum_filter]
  have hfiltZ : T.filter (fun x => x ∈ Z) = Z := by
    ext x; simp only [hZ_def, Finset.mem_filter]; tauto
  rw [hfiltZ, hβsum]

/-- **`Lemma 14` (Majority RFS Regularity Upper Bounds):**
For odd `n` (`n ≥ 1`) and `1 ≤ h`, let `d = (n + 1) / 2`: `reg (rfsUp (majFun n) h) ≤ rfsRegP n d h`
and `reg (rfsU0 (majFun n) h), reg (rfsU1 (majFun n) h) ≤ rfsReg0 n d h`. -/
theorem lemma14_maj_reg_le {n h : ℕ} (hodd : Odd n) (hh : 1 ≤ h) :
    let d := (n + 1) / 2
    reg (rfsUp (majFun n) h) ≤ rfsRegP n d h ∧
    reg (rfsU0 (majFun n) h) ≤ rfsReg0 n d h ∧
    reg (rfsU1 (majFun n) h) ≤ rfsReg0 n d h := by
  intro d
  have hcore : ∀ k : ℕ, 1 ≤ k →
      (reg (rfsUp (majFun n) k) ≤ rfsRegP n d k ∧ reg (rfsU0 (majFun n) k) ≤ rfsReg0 n d k) ∧
      ∀ (M_T : Finset (Fin (rfsDim n k))) (Z : Finset (Cube (rfsDim n k))),
        Z ⊆ rfsUp (majFun n) k → Z.Nonempty →
        (∀ x ∈ Z, supportBool x ∩ elemLeafSet n k = M_T) →
        ∃ β : Finset (Fin (rfsDim n k)), Disjoint β (elemLeafSet n k) ∧
          β.card ≤ rfsRegP n d k - n ^ k ∧ ∑ x ∈ Z, monomialFun (ZMod 2) β x = 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        have hodd_reg := odd_maj_reg_eq hodd
        have hdiv_eq : n / 2 = (n - 1) / 2 := by rcases hodd with ⟨m, rfl⟩; omega
        have hregp_1 : reg (rfsUp (majFun n) 1) ≤ rfsRegP n d 1 := by
          have := reg_le_dim (rfsUp (majFun n) 1)
          simpa [rfsDim, rfsRegP] using this
        have hreg0_1 : reg (rfsU0 (majFun n) 1) ≤ rfsReg0 n d 1 := by
          have hd_eq : n - d = n / 2 := by rcases hodd with ⟨m, rfl⟩; omega
          change reg (rfsU0 (majFun n) 1) ≤ (n - d) * ∑ j ∈ Finset.range 1, 2 ^ (j * n) * d ^ 0
          simp only [Finset.range_one, Finset.sum_singleton, zero_mul, pow_zero, mul_one, mul_one, hd_eq]
          have hmem_any : ∀ {inst : DecidablePred (fun x : Cube n => majFun n x = 0)} (x : Cube n),
              x ∈ @Finset.filter (Cube n) _ inst Finset.univ ↔ majFun n x = 0 := by
            intro inst x; let _ := inst
            exact ⟨fun h => (Finset.mem_filter.mp h).2,
              fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          rw [← hodd_reg.1]
          apply le_of_eq; congr 1; ext x
          exact Iff.trans (mem_rfsU0.trans ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩) (hmem_any x).symm
        refine ⟨⟨hregp_1, hreg0_1⟩, fun M_T Z hZp hZne hZfix => ?_⟩
        refine ⟨∅, Finset.disjoint_empty_left _, by simp [rfsRegP], ?_⟩
        have hZ_sing : ∃ x₀, Z = {x₀} := by
          rcases hZne with ⟨x₀, hx₀⟩
          refine ⟨x₀, Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr hx₀)⟩
          have heq : supportBool x = supportBool x₀ := by
            have := (hZfix x hx).trans (hZfix x₀ hx₀).symm
            simpa [elemLeafSet] using this
          rw [Finset.mem_singleton]
          funext i
          have hi : i ∈ supportBool x ↔ i ∈ supportBool x₀ := by rw [heq]
          simpa [supportBool] using hi
        rcases hZ_sing with ⟨x₀, rfl⟩
        simp [monomialFun_empty]
      | succ k =>
        have hk' := Nat.succ_pos k
        rcases ih hk' with ⟨⟨ih_regp, ih_reg0⟩, ih_Z⟩
        have hreg1_k : reg (rfsU1 (majFun n) (k + 1)) ≤ rfsReg0 n d (k + 1) := by
          rw [← (lemma13_maj_SM_eq hodd hk').2]
          exact ih_reg0
        have hZ_bound : ∀ (M_T : Finset (Fin (rfsDim n (k + 2)))) (Z : Finset (Cube (rfsDim n (k + 2)))),
            Z ⊆ rfsUp (majFun n) (k + 2) → Z.Nonempty →
            (∀ x ∈ Z, supportBool x ∩ elemLeafSet n (k + 2) = M_T) →
            ∃ β : Finset (Fin (rfsDim n (k + 2))), Disjoint β (elemLeafSet n (k + 2)) ∧
              β.card ≤ rfsRegP n d (k + 2) - n ^ (k + 2) ∧ ∑ x ∈ Z, monomialFun (ZMod 2) β x = 1 := by
          intro M_T Z hZp hZne hZfix
          rcases hZne with ⟨x₀, hx₀⟩
          have hx₀_p := mem_rfsUp.mp (hZp hx₀)
          have hchild_elem_fix : ∀ (i : Fin n) (x : Cube (rfsDim n (k + 2))), x ∈ Z →
              supportBool (childSlice hk' x (elemBasis i)) ∩ elemLeafSet n (k + 1) =
                supportBool (childSlice hk' x₀ (elemBasis i)) ∩ elemLeafSet n (k + 1) := by
            intro i x hx
            ext j
            have hmem_idx : (childEquiv hk').symm (elemBasis i, j) ∈ elemLeafSet n (k + 2) ↔
                j ∈ elemLeafSet n (k + 1) := by
              simp only [elemLeafSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
              exact and_iff_right ⟨i, rfl⟩
            have hfix := congrArg (fun s => (childEquiv hk').symm (elemBasis i, j) ∈ s)
              ((hZfix x hx).trans (hZfix x₀ hx₀).symm)
            simp only [Finset.mem_inter, supportBool, Finset.mem_filter, Finset.mem_univ, true_and,
              hmem_idx] at hfix ⊢
            by_cases hj : j ∈ elemLeafSet n (k + 1)
            · simp [childSlice, hj] at hfix ⊢; exact hfix
            · simp [hj]
          have hchild_val : ∀ (σ : Cube n) (x : Cube (rfsDim n (k + 2))), x ∈ Z →
              rfsEval (majFun n) (k + 1) (childSlice hk' x σ) =
                rfsEval (majFun n) (k + 1) (childSlice hk' x₀ σ) := by
            intro σ x hx
            have hx_p := mem_rfsUp.mp (hZp hx)
            rw [hx_p.2 σ, hx₀_p.2 σ]; congr 1; funext i; unfold rfsRootSecret
            have hcx := mem_rfsUp.mpr (hx_p.1 (elemBasis i))
            have hcx₀ := mem_rfsUp.mpr (hx₀_p.1 (elemBasis i))
            rw [rfsEval_eq_of_elemLeafSet_eq (majFun n) hk' hcx hcx₀ (hchild_elem_fix i x hx)]
          let eTotal : Fin (2 ^ n * rfsDim n (k + 1)) ≃ Fin (rfsDim n (k + 2)) :=
            (finBlockEquiv (2 ^ n) (rfsDim n (k + 1))).symm.trans
              (((cubeEquivFin n).symm.prodCongr (Equiv.refl _)).trans (childEquiv hk').symm)
          let Zi (i : Fin n) : Finset (Cube (rfsDim n (k + 1))) :=
            (rfsUp (majFun n) (k + 1)).filter (fun y =>
              supportBool y ∩ elemLeafSet n (k + 1) =
                supportBool (childSlice hk' x₀ (elemBasis i)) ∩ elemLeafSet n (k + 1))
          have hZi_reg : ∀ i : Fin n, reg (Zi i) ≤ rfsRegP n d (k + 1) - n ^ (k + 1) := by
            intro i; apply reg_le_of_exists_odd_sum_monomial; intro T hT hTne
            rcases ih_Z _ T (Finset.Subset.trans hT (Finset.filter_subset _ _)) hTne
              (fun y hy => (Finset.mem_filter.mp (hT hy)).2) with ⟨β, _, hβdeg, hβsum⟩
            exact ⟨β, hβdeg, hβsum⟩
          let V (idx : Fin (2 ^ n)) : Finset (Cube (rfsDim n (k + 1))) :=
            let σ := (cubeEquivFin n).symm idx
            if hσ : ∃ i : Fin n, σ = elemBasis i then Zi (Classical.choose hσ)
            else if rfsEval (majFun n) (k + 1) (childSlice hk' x₀ σ) = 0 then
              rfsU0 (majFun n) (k + 1) else rfsU1 (majFun n) (k + 1)
          have hZ_img_sub : Z.image (reindexCube eTotal) ⊆ finProdSet V := by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun idx => ?_⟩
            let σ := (cubeEquivFin n).symm idx
            have hslice_eq : finBlockSlice (reindexCube eTotal x) idx = childSlice hk' x σ := by
              funext j; simp [finBlockSlice, reindexCube, childSlice, eTotal, σ]
            rw [hslice_eq]
            have hx_p := mem_rfsUp.mp (hZp hx)
            have hcx_up : childSlice hk' x σ ∈ rfsUp (majFun n) (k + 1) := mem_rfsUp.mpr (hx_p.1 σ)
            dsimp only [V]
            split_ifs with hσ' h0'
            · refine Finset.mem_filter.mpr ⟨hcx_up, ?_⟩
              exact (congrArg (fun u => supportBool (childSlice hk' x u) ∩ elemLeafSet n (k + 1))
                (Classical.choose_spec hσ')).trans (hchild_elem_fix (Classical.choose hσ') x hx)
            · exact mem_rfsU0.mpr ⟨hx_p.1 _, (hchild_val _ x hx).trans h0'⟩
            · have h1 : rfsEval (majFun n) (k + 1) (childSlice hk' x₀ ((cubeEquivFin n).symm idx)) = 1 :=
                (zmod2_eq_zero_or_one _).resolve_left h0'
              exact mem_rfsU1.mpr ⟨hx_p.1 _, (hchild_val _ x hx).trans h1⟩
          have hreg_Z : reg Z ≤ rfsRegP n d (k + 2) - n ^ (k + 2) := by
            have h1 := reg_mono hZ_img_sub
            have h2 := reg_finProdSet_le V
            have h3 := reg_reindex eTotal Z
            rw [h3] at h1
            have hsum_V : (∑ idx : Fin (2 ^ n), reg (V idx)) ≤ rfsRegP n d (k + 2) - n ^ (k + 2) := by
              have hbound_idx : ∀ idx : Fin (2 ^ n), reg (V idx) ≤
                  if (cubeEquivFin n).symm idx ∈ nonElemCube n then rfsReg0 n d (k + 1)
                  else rfsRegP n d (k + 1) - n ^ (k + 1) := by
                intro idx
                let σ := (cubeEquivFin n).symm idx
                by_cases hσ : ∃ i : Fin n, σ = elemBasis i
                · have hne : σ ∉ nonElemCube n := by
                    simp only [nonElemCube, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
                    exact hσ
                  simp only [hne, ↓reduceIte, V, σ, hσ, ↓reduceDIte]
                  exact hZi_reg (Classical.choose hσ)
                · have hin : σ ∈ nonElemCube n := by
                    simp only [nonElemCube, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact fun i h => hσ ⟨i, h⟩
                  simp only [hin, ↓reduceIte, V, σ, hσ, ↓reduceDIte]
                  split_ifs
                  · exact ih_reg0
                  · exact hreg1_k
              have hcard_elem : (Finset.univ.filter (fun idx : Fin (2 ^ n) =>
                  (cubeEquivFin n).symm idx ∉ nonElemCube n)).card = n := by
                have heq_f : Finset.univ.filter (fun idx : Fin (2 ^ n) =>
                    (cubeEquivFin n).symm idx ∉ nonElemCube n) =
                    (Finset.univ : Finset (Fin n)).image (fun i => cubeEquivFin n (elemBasis i)) := by
                  ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonElemCube,
                    not_forall, not_not, Finset.mem_image]
                  exact ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hi, Equiv.apply_symm_apply]⟩,
                    fun ⟨i, hi⟩ => ⟨i, by rw [← hi, Equiv.symm_apply_apply]⟩⟩
                rw [heq_f, Finset.card_image_of_injective _ (fun i j h =>
                  elemBasis_injective ((cubeEquivFin n).injective h))]
                simp
              have hcard_nonelem : (Finset.univ.filter (fun idx : Fin (2 ^ n) =>
                  (cubeEquivFin n).symm idx ∈ nonElemCube n)).card = 2 ^ n - n := by
                have himg : Finset.univ.filter (fun idx : Fin (2 ^ n) =>
                    (cubeEquivFin n).symm idx ∈ nonElemCube n) = (nonElemCube n).image (cubeEquivFin n) := by
                  ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                  exact ⟨fun h => ⟨_, h, Equiv.apply_symm_apply _ _⟩,
                    fun ⟨σ, hσ, heq⟩ => by rw [← heq, Equiv.symm_apply_apply]; exact hσ⟩
                rw [himg, Finset.card_image_of_injective _ (cubeEquivFin n).injective, card_nonElemCube]
              have hsplit_sum : (∑ idx : Fin (2 ^ n), if (cubeEquivFin n).symm idx ∈ nonElemCube n then
                  rfsReg0 n d (k + 1) else rfsRegP n d (k + 1) - n ^ (k + 1)) =
                  (2 ^ n - n) * rfsReg0 n d (k + 1) + n * (rfsRegP n d (k + 1) - n ^ (k + 1)) := by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
                  hcard_nonelem, hcard_elem]
              have hrec := lemma14_reg_recurrence hodd hk'
              have hpow_le := pow_le_rfsRegP hodd hk'
              have hmul_sub : n * (rfsRegP n d (k + 1) - n ^ (k + 1)) =
                  n * rfsRegP n d (k + 1) - n ^ (k + 2) := by
                rw [Nat.mul_sub, ← pow_succ']
              change (2 ^ n - n) * rfsReg0 n d (k + 1) + n * rfsRegP n d (k + 1) =
                rfsRegP n d (k + 2) at hrec
              have hpow_le_mul : n ^ (k + 2) ≤ n * rfsRegP n d (k + 1) := by
                calc n ^ (k + 2) = n * n ^ (k + 1) := by rw [pow_succ']
                  _ ≤ n * rfsRegP n d (k + 1) := Nat.mul_le_mul_left n hpow_le
              calc (∑ idx : Fin (2 ^ n), reg (V idx))
                  ≤ ∑ idx : Fin (2 ^ n), if (cubeEquivFin n).symm idx ∈ nonElemCube n then
                      rfsReg0 n d (k + 1) else rfsRegP n d (k + 1) - n ^ (k + 1) :=
                    Finset.sum_le_sum fun idx _ => hbound_idx idx
                _ = (2 ^ n - n) * rfsReg0 n d (k + 1) + n * (rfsRegP n d (k + 1) - n ^ (k + 1)) :=
                    hsplit_sum
                _ = (2 ^ n - n) * rfsReg0 n d (k + 1) + (n * rfsRegP n d (k + 1) - n ^ (k + 2)) := by
                    rw [hmul_sub]
                _ ≤ rfsRegP n d (k + 2) - n ^ (k + 2) := by omega
            exact le_trans h1 (le_trans h2 hsum_V)
          rcases exists_odd_sum_monomial_in_SM ⟨x₀, hx₀⟩ with ⟨β, hβSM, hβsum⟩
          have hβdisj : Disjoint β (elemLeafSet n (k + 2)) := by
            apply mem_SM_disjoint_of_const (Z := Z) (E := elemLeafSet n (k + 2))
            · intro e he
              refine ⟨decide (e ∈ M_T), fun x hx => ?_⟩
              have he_eq : e ∈ supportBool x ↔ e ∈ M_T := by
                rw [← hZfix x hx]; simp [he]
              by_cases heM : e ∈ M_T <;> simp_all [supportBool]
            · exact hβSM
          have hβcard : β.card ≤ rfsRegP n d (k + 2) - n ^ (k + 2) :=
            le_trans (by rw [lemma1_reg_eq_sup_SM]; exact Finset.le_sup hβSM) hreg_Z
          exact ⟨β, hβdisj, hβcard, hβsum⟩
        let hbound_set (S : Finset (Cube (rfsDim n (k + 2)))) (hSp : S ⊆ rfsUp (majFun n) (k + 2))
            (B R : ℕ) (hB : ∀ x ∈ S, (supportBool x ∩ elemLeafSet n (k + 2)).card ≤ B)
            (hR : B + (rfsRegP n d (k + 2) - n ^ (k + 2)) ≤ R) : reg S ≤ R := by
          apply reg_le_of_exists_odd_sum_monomial
          intro T hTS hTne
          have hTp := Finset.Subset.trans hTS hSp
          rcases Finset.exists_max_image (T.image (fun x => supportBool x ∩ elemLeafSet n (k + 2)))
            Finset.card (Finset.Nonempty.image hTne _) with ⟨MT, hMT_img, hMT_max⟩
          let Z := T.filter (fun x => supportBool x ∩ elemLeafSet n (k + 2) = MT)
          rcases Finset.mem_image.mp hMT_img with ⟨x_m, hx_m, hx_m_eq⟩
          have hZne : Z.Nonempty := ⟨x_m, Finset.mem_filter.mpr ⟨hx_m, hx_m_eq⟩⟩
          rcases hZ_bound MT Z (Finset.Subset.trans (Finset.filter_subset _ _) hTp) hZne
            (fun x hx => (Finset.mem_filter.mp hx).2) with ⟨β, hβdisj, hβcard, hβsum⟩
          have hMT_sub : MT ⊆ elemLeafSet n (k + 2) := by rw [← hx_m_eq]; exact Finset.inter_subset_right
          have hdisj_MB : Disjoint MT β := Finset.disjoint_of_subset_left hMT_sub hβdisj.symm
          have hMT_B : MT.card ≤ B := by rw [← hx_m_eq]; exact hB x_m (hTS hx_m)
          have hα_card : (MT ∪ β).card ≤ R := by
            rw [Finset.card_union_of_disjoint hdisj_MB]; exact le_trans (Nat.add_le_add hMT_B hβcard) hR
          exact ⟨MT ∪ β, hα_card, lemma14_odd_sum_union T Z MT β hMT_sub hMT_max rfl hβsum⟩
        have hpow_le_k2 : n ^ (k + 2) ≤ rfsRegP n d (k + 2) :=
          pow_le_rfsRegP hodd (by omega : 1 ≤ k + 2)
        have hreg_up : reg (rfsUp (majFun n) (k + 2)) ≤ rfsRegP n d (k + 2) :=
          hbound_set _ (Finset.Subset.refl _) (n ^ (k + 2)) (rfsRegP n d (k + 2))
            (fun x _ => by
              rw [← card_elemLeafSet n (k + 2) (by omega : 1 ≤ k + 2)]
              exact Finset.card_le_card Finset.inter_subset_right)
            (by omega)
        have hreg_u0 : reg (rfsU0 (majFun n) (k + 2)) ≤ rfsReg0 n d (k + 2) :=
          hbound_set _ (Finset.filter_subset _ _) (n ^ (k + 2) - d ^ (k + 2)) (rfsReg0 n d (k + 2))
            (fun x hx => (card_elemLeaf_u0_le hodd (by omega : 1 ≤ k + 2) hx).2)
            (by
              have hgap : rfsRegP n d (k + 2) = rfsReg0 n d (k + 2) + d ^ (k + 2) :=
                rfsRegP_sub_rfsReg0 (show d ≤ n by rcases hodd with ⟨m, rfl⟩; omega)
                  (by omega : 1 ≤ k + 2)
              have hd_le_n : d ^ (k + 2) ≤ n ^ (k + 2) :=
                Nat.pow_le_pow_left (by rcases hodd with ⟨m, rfl⟩; omega) _
              omega)
        exact ⟨⟨hreg_up, hreg_u0⟩, hZ_bound⟩
  rcases hcore h hh with ⟨⟨hup, hu0⟩, _⟩
  refine ⟨hup, hu0, ?_⟩
  rw [← (lemma13_maj_SM_eq hodd hh).2]
  exact hu0

/-- **`Lemma 15` (`RFS_{2^k - 1, h}^{MAJ}` is `((n + 1) / 2)^h`-Versatile & Critical):**
For `1 ≤ k`, `1 ≤ h`, and `n = 2 ^ k - 1`, `rfsEval (majFun n) h` is `((n + 1) / 2)^h`-versatile
on `rfsUp (majFun n) h`, and `rfsUp (majFun n) h` is a critical algebraic set. -/
theorem lemma15_rfs_maj_versatile {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) :
    let n := 2 ^ k - 1
    IsDeltaVersatile (rfsUp (majFun n) h) (rfsEval (majFun n) h) (((n + 1) / 2) ^ h) ∧
    IsCritical (rfsUp (majFun n) h) := by
  intro n
  have hodd : Odd n := by
    refine ⟨2 ^ (k - 1) - 1, ?_⟩
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    change 2 ^ k - 1 = 2 * (2 ^ (k - 1) - 1) + 1
    omega
  have hn1 : 1 ≤ n := by rcases hodd with ⟨m, hm⟩; rw [hm]; omega
  have h11 := lemma11_maj_two_pow_sub_one hk
  have hmldeg : mldeg (majFun n) = (n + 1) / 2 := h11.2
  have hg1 : 1 ≤ mldeg (majFun n) := by
    rw [hmldeg]; rcases hodd with ⟨m, hm⟩; rw [hm]; omega
  have hlo := lemma10_rfs_reg_lower_bound hn1 hh hg1
  rw [hmldeg] at hlo
  have hhi := lemma14_maj_reg_le hodd hh
  have hreg_p : reg (rfsUp (majFun n) h) = rfsRegP n ((n + 1) / 2) h := le_antisymm hhi.1 hlo.1
  have hreg_0 : reg (rfsU0 (majFun n) h) = rfsReg0 n ((n + 1) / 2) h := le_antisymm hhi.2.1 hlo.2.1
  have hreg_1 : reg (rfsU1 (majFun n) h) = rfsReg0 n ((n + 1) / 2) h := le_antisymm hhi.2.2 hlo.2.2
  have hd_le : (n + 1) / 2 ≤ n := mldeg_le_dim _ |> fun h => hmldeg ▸ h
  have hgap := rfsRegP_sub_rfsReg0 hd_le hh
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change reg (rfsU0 (majFun n) h) + ((n + 1) / 2) ^ h ≤ reg (rfsUp (majFun n) h)
      rw [hreg_0, hreg_p, hgap]
    · change reg (rfsU1 (majFun n) h) + ((n + 1) / 2) ^ h ≤ reg (rfsUp (majFun n) h)
      rw [hreg_1, hreg_p, hgap]
  · rw [isCritical_iff_mldeg_add_reg]
    rcases rfsU_nonempty hg1 hh with ⟨_, _, hp_ne⟩
    have ha_le : aMinDeg (rfsUp (majFun n) h)ᶜ ≤ mldeg (indFun (rfsUp (majFun n) h)) := by
      refine aMinDeg_le_mldeg (indFun_mem_vanishingIdeal_compl _) ?_
      rw [indFun_ne_zero_iff]; exact hp_ne
    have hind_le := mldeg_indFun_rfsUp_le (majFun n) hh
    rw [hmldeg] at hind_le
    have h2 := lemma2_a_add_reg_eq hp_ne
    have hid := mldeg_indFun_add_rfsRegP_eq hd_le hh
    rw [← hreg_p] at hid
    exact ⟨hp_ne, by omega⟩

/-! ## Section 4: Well-Mixed Functions, `Lemma 16`, `Lemma 17`, & `GIP` (`Lemma 18`) -/

/-- Well-mixed predicate (`Section 5.2`, guarded `1 ≤ mldeg g`):
`g : Cube n → ZMod 2` has `1 ≤ mldeg g` (excluding constants, e.g. `g = 0` / `g = 1`) and for
every `(n - mldeg g + 1) × n` matrix `A` over `ZMod 2`, `A` misses at least one vector `t₀` on
`g⁻¹(0)` and at least one vector `t₁` on `g⁻¹(1)`. -/
def IsWellMixed {n : ℕ} (g : FuncSpace (ZMod 2) n) : Prop :=
  1 ≤ mldeg g ∧
  ∀ A : Matrix (Fin (n - mldeg g + 1)) (Fin n) (ZMod 2),
    (∃ t₀ : Fin (n - mldeg g + 1) → ZMod 2,
      ∀ x : Cube n, g x = 0 → A.mulVec (fun i => boolToField (ZMod 2) (x i)) ≠ t₀) ∧
    (∃ t₁ : Fin (n - mldeg g + 1) → ZMod 2,
      ∀ x : Cube n, g x = 1 → A.mulVec (fun i => boolToField (ZMod 2) (x i)) ≠ t₁)

-- Disjoint-variable product of leading monomials: `lm (p * q) = lm p ∪ lm q`.
private theorem lm_mul_of_disjoint_support {m : ℕ} {S₁ S₂ : Finset (Fin m)} (hS : Disjoint S₁ S₂)
    {p q : FuncSpace (ZMod 2) m} (hp : p ≠ 0) (hq : q ≠ 0)
    (hp_sub : ∀ U ∈ mlSupport p, U ⊆ S₁) (hq_sub : ∀ V ∈ mlSupport q, V ⊆ S₂) :
    p * q ≠ 0 ∧ lm (p * q) = lm p ∪ lm q ∧ ∀ W ∈ mlSupport (p * q), W ⊆ S₁ ∪ S₂ := by
  have hmul_sum : p * q = ∑ U ∈ mlSupport p, ∑ V ∈ mlSupport q, monomialFun (ZMod 2) (U ∪ V) := by
    funext x
    have hpx := congrFun (sum_mlSupport_monomialFun p) x
    have hqx := congrFun (sum_mlSupport_monomialFun q) x
    rw [Pi.mul_apply, hpx, hqx, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_rhs => simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ =>
      congrFun (monomialFun_mul (ZMod 2) U V) x
  let pairs := (mlSupport p).biUnion (fun U => (mlSupport q).image (fun V => U ∪ V))
  have hinj : ∀ U₁ ∈ mlSupport p, ∀ V₁ ∈ mlSupport q, ∀ U₂ ∈ mlSupport p, ∀ V₂ ∈ mlSupport q,
      U₁ ∪ V₁ = U₂ ∪ V₂ → U₁ = U₂ ∧ V₁ = V₂ := by
    intro U₁ hU₁ V₁ hV₁ U₂ hU₂ V₂ hV₂ hEq
    have hU1 : (U₁ ∪ V₁) ∩ S₁ = U₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hp_sub U₁ hU₁),
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left (hq_sub V₁ hV₁) hS.symm),
        Finset.union_empty]
    have hU2 : (U₂ ∪ V₂) ∩ S₁ = U₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hp_sub U₂ hU₂),
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left (hq_sub V₂ hV₂) hS.symm),
        Finset.union_empty]
    have hV1 : (U₁ ∪ V₁) ∩ S₂ = V₁ := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left (hp_sub U₁ hU₁) hS),
        Finset.inter_eq_left.mpr (hq_sub V₁ hV₁), Finset.empty_union]
    have hV2 : (U₂ ∪ V₂) ∩ S₂ = V₂ := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left (hp_sub U₂ hU₂) hS),
        Finset.inter_eq_left.mpr (hq_sub V₂ hV₂), Finset.empty_union]
    exact ⟨hU1 ▸ hU2 ▸ congrArg (· ∩ S₁) hEq, hV1 ▸ hV2 ▸ congrArg (· ∩ S₂) hEq⟩
  have hpairs_eq : p * q = ∑ W ∈ pairs, (1 : ZMod 2) • monomialFun (ZMod 2) W := by
    rw [hmul_sum]; symm; simp only [one_smul]; rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.sum_image]
      intro V₁ hV₁ V₂ hV₂ hEq; exact (hinj U hU V₁ hV₁ U hU V₂ hV₂ hEq).2
    · intro U₁ _ U₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro W h1 h2
      rcases Finset.mem_image.mp h1 with ⟨V₁, hV₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨V₂, hV₂, hEq⟩
      exact hne (hinj U₁ ‹_› V₁ hV₁ U₂ ‹_› V₂ hV₂ hEq.symm).1
  have hcoeff : ∀ W : Finset (Fin m), mlCoeff (p * q) W = if W ∈ pairs then 1 else 0 := by
    intro W
    have hsum_all : p * q = ∑ U : Finset (Fin m),
        (if U ∈ pairs then (1 : ZMod 2) else 0) • monomialFun (ZMod 2) U := by
      rw [hpairs_eq]; symm; simp_rw [ite_smul, zero_smul]; rw [← Finset.sum_filter]
      congr 1; ext U; simp
    exact mlCoeff_eq_of_eq_sum _ hsum_all W
  have hlm_mem : lm p ∪ lm q ∈ mlSupport (p * q) := by
    have hin : lm p ∪ lm q ∈ pairs :=
      Finset.mem_biUnion.mpr ⟨lm p, lm_mem_mlSupport hp, Finset.mem_image_of_mem _ (lm_mem_mlSupport hq)⟩
    simp [mlSupport, hcoeff, hin]
  have hpq_ne : p * q ≠ 0 := (mlSupport_nonempty_iff _).mp ⟨_, hlm_mem⟩
  have hsupp_pq : ∀ W ∈ mlSupport (p * q), W ⊆ S₁ ∪ S₂ := by
    intro W hW
    have hW_pairs : W ∈ pairs := by by_contra hnot; simp [mlSupport, hcoeff W, hnot] at hW
    rcases Finset.mem_biUnion.mp hW_pairs with ⟨U, hU, hV_img⟩
    rcases Finset.mem_image.mp hV_img with ⟨V, hV, rfl⟩
    exact Finset.union_subset_union (hp_sub U hU) (hq_sub V hV)
  refine ⟨hpq_ne, (lm_eq_iff hpq_ne (lm p ∪ lm q)).mpr ⟨hlm_mem, fun W hW => ?_⟩, hsupp_pq⟩
  have hW_pairs : W ∈ pairs := by by_contra hnot; simp [mlSupport, hcoeff W, hnot] at hW
  rcases Finset.mem_biUnion.mp hW_pairs with ⟨U, hU, hV_img⟩
  rcases Finset.mem_image.mp hV_img with ⟨V, hV, rfl⟩
  have hdisj_UV : Disjoint U V := hS.mono (hp_sub U hU) (hq_sub V hV)
  have hdisj_lm : Disjoint (lm p) (lm q) :=
    hS.mono (hp_sub _ (lm_mem_mlSupport hp)) (hq_sub _ (lm_mem_mlSupport hq))
  have htc_add : ∀ A B : Finset (Fin m), Disjoint A B →
      termCode (A ∪ B) = termCode A + termCode B := by
    intro A B hAB; unfold termCode
    rw [Finset.card_union_of_disjoint hAB, toBinaryNat_union_of_disjoint hAB, Nat.add_mul]; ring
  rw [htc_add U V hdisj_UV, htc_add (lm p) (lm q) hdisj_lm]
  exact Nat.add_le_add (termCode_le_termCode_lm hU) (termCode_le_termCode_lm hV)

-- Lift `f : Cube (rfsDim n h) → ZMod 2` along child coordinate `σ : Cube n` at height `h + 1`.
private noncomputable def liftChildFun {n h : ℕ} (hh : 1 ≤ h) (σ : Cube n)
    (f : FuncSpace (ZMod 2) (rfsDim n h)) : FuncSpace (ZMod 2) (rfsDim n (h + 1)) :=
  fun x => f (childSlice hh x σ)

-- Set of coordinates in `Fin (rfsDim n (h + 1))` belonging to child `σ`.
private noncomputable def childCoordSet {n h : ℕ} (hh : 1 ≤ h) (σ : Cube n) :
    Finset (Fin (rfsDim n (h + 1))) :=
  Finset.univ.image (fun j => (childEquiv hh).symm (σ, j))

-- `liftChildFun` preserves nonzeroness, transports `lm`, and concentrates `mlSupport` inside `childCoordSet`.
private theorem liftChildFun_spec {n h : ℕ} (hh : 1 ≤ h) (σ : Cube n)
    {f : FuncSpace (ZMod 2) (rfsDim n h)} (hf : f ≠ 0) :
    let liftIdx (j : Fin (rfsDim n h)) : Fin (rfsDim n (h + 1)) := (childEquiv hh).symm (σ, j)
    liftChildFun hh σ f ≠ 0 ∧
    lm (liftChildFun hh σ f) = (lm f).image liftIdx ∧
    ∀ U ∈ mlSupport (liftChildFun hh σ f), U ⊆ childCoordSet hh σ := by
  intro liftIdx
  have hlinj : Function.Injective liftIdx := fun j₁ j₂ hEq => by
    have := congrArg (childEquiv hh) hEq; simp [liftIdx] at this; exact this
  have hexp : liftChildFun hh σ f = ∑ T ∈ mlSupport f, (1 : ZMod 2) • monomialFun (ZMod 2) (T.image liftIdx) := by
    funext x
    have hfx := congrFun (sum_mlSupport_monomialFun f) (childSlice hh x σ)
    change f (childSlice hh x σ) = _
    rw [hfx, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold monomialFun childSlice; rw [one_smul, Finset.prod_image (fun a _ b _ h => hlinj h)]
  let S := (mlSupport f).image (Finset.image liftIdx)
  have himg_inj : Function.Injective (Finset.image liftIdx) := Finset.image_injective hlinj
  have hsum_S : liftChildFun hh σ f = ∑ W ∈ S, (1 : ZMod 2) • monomialFun (ZMod 2) W := by
    rw [hexp]; symm; exact Finset.sum_image (fun A _ B _ h => himg_inj h)
  have hcoeff : ∀ W : Finset (Fin (rfsDim n (h + 1))),
      mlCoeff (liftChildFun hh σ f) W = if W ∈ S then 1 else 0 := by
    intro W
    have hsum_all : liftChildFun hh σ f = ∑ U : Finset (Fin (rfsDim n (h + 1))),
        (if U ∈ S then (1 : ZMod 2) else 0) • monomialFun (ZMod 2) U := by
      rw [hsum_S]; symm; simp_rw [ite_smul, zero_smul]; rw [← Finset.sum_filter]
      congr 1; ext U; simp
    exact mlCoeff_eq_of_eq_sum _ hsum_all W
  have hlm_mem : (lm f).image liftIdx ∈ mlSupport (liftChildFun hh σ f) := by
    have hin : (lm f).image liftIdx ∈ S := Finset.mem_image_of_mem _ (lm_mem_mlSupport hf)
    simp [mlSupport, hcoeff, hin]
  have hne : liftChildFun hh σ f ≠ 0 := (mlSupport_nonempty_iff _).mp ⟨_, hlm_mem⟩
  have hsupp_sub : ∀ U ∈ mlSupport (liftChildFun hh σ f), U ⊆ childCoordSet hh σ := by
    intro U hU
    have hUS : U ∈ S := by by_contra hnot; simp [mlSupport, hcoeff U, hnot] at hU
    rcases Finset.mem_image.mp hUS with ⟨T, _, rfl⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have htc_lift : ∀ A B : Finset (Fin (rfsDim n h)), termCode A ≤ termCode B →
      termCode (A.image liftIdx) ≤ termCode (B.image liftIdx) := by
    intro A B hAB
    have hcard_le : A.card ≤ B.card := card_le_of_termCode_le hAB
    by_cases hlt : A.card < B.card
    · exact le_of_lt (termCode_lt_of_card_lt (by
        rw [Finset.card_image_of_injective _ hlinj, Finset.card_image_of_injective _ hlinj]
        exact hlt))
    · have hcard_eq : A.card = B.card := le_antisymm hcard_le (not_lt.mp hlt)
      have hbin_le : toBinaryNat A ≤ toBinaryNat B := by
        unfold termCode at hAB; rw [hcard_eq] at hAB; omega
      let k₀ := (cubeEquivFin n σ).1
      let c := k₀ * rfsDim n h
      have hidx_val : ∀ j : Fin (rfsDim n h), (liftIdx j).1 = c + j.1 := fun j => by
        cases h with
        | zero => omega
        | succ h' =>
          have hce : (childEquiv hh).symm (σ, j) =
              finBlockEquiv (2 ^ n) (rfsDim n (h' + 1)) (cubeEquivFin n σ, j) := by
            change ((finBlockEquiv (2 ^ n) (rfsDim n (h' + 1))).symm.trans
              ((cubeEquivFin n).symm.prodCongr (Equiv.refl _))).symm (σ, j) = _
            rw [Equiv.symm_trans_apply]
            simp
          dsimp only [liftIdx]; rw [hce]; dsimp only [finBlockEquiv, c, k₀]; rfl
      have hbin_img : ∀ T : Finset (Fin (rfsDim n h)),
          toBinaryNat (T.image liftIdx) = 2 ^ c * toBinaryNat T := by
        intro T
        unfold toBinaryNat
        rw [Finset.sum_image (fun a _ b _ h => hlinj h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hidx_val j, pow_add]
      unfold termCode
      rw [Finset.card_image_of_injective _ hlinj, Finset.card_image_of_injective _ hlinj, hcard_eq,
        hbin_img A, hbin_img B]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ c) hbin_le) _
  refine ⟨hne, (lm_eq_iff hne ((lm f).image liftIdx)).mpr ⟨hlm_mem, fun U hU => ?_⟩, hsupp_sub⟩
  have hUS : U ∈ S := by by_contra hnot; simp [mlSupport, hcoeff U, hnot] at hU
  rcases Finset.mem_image.mp hUS with ⟨T, hT, rfl⟩
  exact htc_lift T (lm f) (termCode_le_termCode_lm hT)

-- Leading monomial of a disjoint-coordinate finite product of polynomials.
private theorem lm_finProd_disjoint {t M : ℕ} (f : Fin t → FuncSpace (ZMod 2) M)
    (S : Fin t → Finset (Fin M)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hf : ∀ i, f i ≠ 0) (hsupp : ∀ i, ∀ U ∈ mlSupport (f i), U ⊆ S i) :
    (∏ i : Fin t, f i) ≠ 0 ∧ lm (∏ i : Fin t, f i) = Finset.univ.biUnion (fun i => lm (f i)) ∧
    ∀ U ∈ mlSupport (∏ i : Fin t, f i), U ⊆ Finset.univ.biUnion S := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact one_ne_zero
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.biUnion_empty]
      rw [← monomialFun_empty (F := ZMod 2) (n := M)]
      exact lm_monomialFun ∅
    · intro U hU
      have hU0 : U = ∅ := by
        by_contra hne
        have hc : mlCoeff (1 : FuncSpace (ZMod 2) M) U = 0 := by
          rw [← monomialFun_empty (F := ZMod 2), mlCoeff_monomialFun]; simp [Ne.symm hne]
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mlSupport, Finset.mem_filter,
          Finset.mem_univ, true_and] at hU
        exact hU hc
      rw [hU0]; exact Finset.empty_subset _
  | succ t ih =>
    let f' : Fin t → FuncSpace (ZMod 2) M := fun i => f i.castSucc
    let S' : Fin t → Finset (Fin M) := fun i => S i.castSucc
    have hdisj' : Pairwise fun i j => Disjoint (S' i) (S' j) :=
      fun i j h => hdisj (fun heq => h (Fin.castSucc_injective t heq))
    rcases ih f' S' hdisj' (fun i => hf i.castSucc) (fun i => hsupp i.castSucc) with
      ⟨hp_ne, hp_lm, hp_supp⟩
    have hS_disj : Disjoint (Finset.univ.biUnion S') (S (Fin.last t)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨i, _, hi⟩
      exact Finset.disjoint_left.mp (hdisj (Fin.ne_of_lt (Fin.castSucc_lt_last i))) hi hx2
    rcases lm_mul_of_disjoint_support hS_disj hp_ne (hf (Fin.last t)) hp_supp (hsupp (Fin.last t)) with
      ⟨hmul_ne, hmul_lm, hmul_supp⟩
    rw [Fin.prod_univ_castSucc]
    refine ⟨hmul_ne, ?_, ?_⟩
    · rw [hmul_lm, hp_lm]
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, f']
      refine ⟨fun hx => hx.elim (fun ⟨i, hi⟩ => ⟨i.castSucc, hi⟩) (fun hx => ⟨Fin.last t, hx⟩), ?_⟩
      rintro ⟨i, hi⟩
      by_cases hlt : i.1 < t
      · left; refine ⟨⟨i.1, hlt⟩, by simpa using hi⟩
      · right; have heq : i = Fin.last t := Fin.ext (by simp [Fin.val_last]; omega); rwa [← heq]
    · intro U hU
      have hsub : (Finset.univ.biUnion S' ∪ S (Fin.last t)) ⊆ Finset.univ.biUnion S :=
        Finset.union_subset
          (Finset.biUnion_subset.mpr fun i _ => Finset.subset_biUnion_of_mem S (Finset.mem_univ i.castSucc))
          (Finset.subset_biUnion_of_mem S (Finset.mem_univ _))
      exact Finset.Subset.trans (hmul_supp U hU) hsub

-- Remove `lm_prod_var_add_const` duplicate placeholder (already defined in Section 1).

/-- **`Lemma 16` (Regularity Upper Bounds for Well-Mixed Functions):**
For `1 ≤ n`, `1 ≤ h`, and `IsWellMixed g` (with `d = mldeg g ≥ 1`):
`reg (rfsU0 g h) ≤ rfsReg0 n d h`, `reg (rfsU1 g h) ≤ rfsReg0 n d h`, and
`reg (rfsUp g h) ≤ rfsRegP n d h`. -/
theorem lemma16_wellMixed_reg_le {n h : ℕ} {g : FuncSpace (ZMod 2) n}
    (_hn : 1 ≤ n) (hh : 1 ≤ h) (hwm : IsWellMixed g) :
    let d := mldeg g
    reg (rfsU0 g h) ≤ rfsReg0 n d h ∧
    reg (rfsU1 g h) ≤ rfsReg0 n d h ∧
    reg (rfsUp g h) ≤ rfsRegP n d h := by
  intro d
  have hd1 : 1 ≤ d := hwm.1
  have hd_le : d ≤ n := mldeg_le_dim g
  have reg_le_of_exact_LM : ∀ {M : ℕ} (V : Finset (Cube M)) (R : ℕ),
      (∀ α : Finset (Fin M), α.card = R + 1 → α ∈ LM V) → reg V ≤ R := by
    intro M V R hLM
    rw [lemma1_reg_eq_sup_SM]
    apply Finset.sup_le
    intro β hβ
    by_contra hgt
    have hle : R + 1 ≤ β.card := lt_of_not_ge hgt
    rcases Finset.exists_subset_card_eq hle with ⟨α, hαβ, hα_card⟩
    have hα_lm : α ∈ LM V := hLM α hα_card
    have hβ_lm : β ∈ LM V := mem_LM_of_subset hα_lm hαβ
    simp only [SM, Finset.mem_sdiff, Finset.mem_univ, true_and] at hβ
    exact hβ hβ_lm
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      have hup_le : reg (rfsUp g 1) ≤ rfsRegP n d 1 := by
        simpa [rfsDim, rfsRegP] using reg_le_dim (rfsUp g 1)
      have hbase_side : ∀ (b : ZMod 2), (b = 0 ∨ b = 1) →
          reg ((rfsUp g 1).filter (fun x => rfsEval g 1 x = b)) ≤ rfsReg0 n d 1 := by
        intro b hb
        classical
        rw [show rfsReg0 n d 1 = n - d by simp [rfsReg0]]
        apply reg_le_of_exact_LM _ (n - d)
        intro (α : Finset (Fin n)) hα_card
        have eT : Fin (n - d + 1) ≃ α :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hα_card)).symm
        let A : Matrix (Fin (n - d + 1)) (Fin n) (ZMod 2) :=
          Matrix.of fun k i => if i = (eT k).1 then 1 else 0
        have hmiss : ∃ t : Fin (n - d + 1) → ZMod 2,
            ∀ x : Cube n, g x = b → A.mulVec (fun i => boolToField (ZMod 2) (x i)) ≠ t := by
          rcases hb with rfl | rfl
          · exact (hwm.2 A).1
          · exact (hwm.2 A).2
        rcases hmiss with ⟨t, ht⟩
        let c : Fin n → ZMod 2 := fun i =>
          if hi : i ∈ α then t (eT.symm ⟨i, hi⟩) + 1 else 0
        rcases lm_prod_var_add_const α c with ⟨hq0, hqlm⟩
        let q : FuncSpace (ZMod 2) n := fun x => ∏ i ∈ α, (monomialFun (ZMod 2) {i} x + c i)
        have hq_van : q ∈ vanishingIdeal ((rfsUp g 1).filter (fun x => rfsEval g 1 x = b)) := by
          intro x hx
          have hne := ht x (Finset.mem_filter.mp hx).2
          have hex : ∃ k : Fin (n - d + 1),
              A.mulVec (fun i => boolToField (ZMod 2) (x i)) k ≠ t k := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          rcases hex with ⟨k, hk⟩
          have hrow : A.mulVec (fun i => boolToField (ZMod 2) (x i)) k =
              boolToField (ZMod 2) (x (eT k).1) := by
            simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
            change (∑ i ∈ Finset.univ, (if i = (eT k).1 then 1 else 0) * boolToField (ZMod 2) (x i)) = _
            rw [Finset.sum_eq_single (eT k).1]
            · simp
            · intro i _ hne'; simp [hne']
            · intro habs; exact absurd (Finset.mem_univ _) habs
          rw [hrow] at hk
          have hmem : (eT k).1 ∈ α := (eT k).2
          apply Finset.prod_eq_zero hmem
          have hc_k : c (eT k).1 = t k + 1 := by
            dsimp only [c]
            split_ifs
            rw [show (⟨(eT k).1, hmem⟩ : α) = eT k from rfl, eT.symm_apply_apply]
          rw [show monomialFun (ZMod 2) {(eT k).1} x = boolToField (ZMod 2) (x (eT k).1) from
            Finset.prod_singleton (fun j => boolToField (ZMod 2) (x j)) (eT k).1, hc_k]
          rcases zmod2_eq_zero_or_one (boolToField (ZMod 2) (x (eT k).1)) with hz | ho <;>
            rcases zmod2_eq_zero_or_one (t k) with tz | to1
          · exact absurd (hz.trans tz.symm) hk
          · simp [hz, to1, zmod2_add_self]
          · simp [ho, tz, zmod2_add_self]
          · exact absurd (ho.trans to1.symm) hk
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, ⟨q, hq_van, hq0, hqlm⟩⟩
      have hu0_eq : rfsU0 g 1 = (rfsUp g 1).filter (fun x => rfsEval g 1 x = 0) := rfl
      have hu1_eq : rfsU1 g 1 = (rfsUp g 1).filter (fun x => rfsEval g 1 x = 1) := rfl
      refine ⟨?_, ?_, hup_le⟩
      · rw [hu0_eq]; exact hbase_side 0 (Or.inl rfl)
      · rw [hu1_eq]; exact hbase_side 1 (Or.inr rfl)
    | succ h =>
      have hh' := Nat.succ_pos h
      rcases ih hh' with ⟨ih0, ih1, ihp⟩
      have hgap := rfsRegP_sub_rfsReg0 hd_le hh'
      have hrec0 : rfsReg0 n d (h + 2) = 2 ^ n * rfsReg0 n d (h + 1) + (n - d) * d ^ (h + 1) := by
        unfold rfsReg0
        rw [Finset.sum_range_succ']
        simp only [zero_mul, pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        have hshift : (∑ j ∈ Finset.range (h + 1), 2 ^ ((j + 1) * n) * d ^ (h - j)) =
            2 ^ n * ∑ j ∈ Finset.range (h + 1), 2 ^ (j * n) * d ^ (h - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.add_mul, one_mul, pow_add]; ring
        rw [hshift]
        ring
      have hrecp : rfsRegP n d (h + 2) = 2 ^ n * rfsReg0 n d (h + 1) + n * d ^ (h + 1) := by
        rw [rfsRegP_sub_rfsReg0 hd_le (Nat.succ_pos _), hrec0]
        have hpow_d : d ^ (h + 2) = d * d ^ (h + 1) := by rw [pow_succ']
        rw [hpow_d]
        zify [hd_le]
        ring
      let sliceMon (α : Finset (Fin (rfsDim n (h + 2)))) (σ : Cube n) :
          Finset (Fin (rfsDim n (h + 1))) :=
        Finset.univ.filter (fun j => (childEquiv hh').symm (σ, j) ∈ α)
      have hsum_slice : ∀ α : Finset (Fin (rfsDim n (h + 2))),
          (∑ σ : Cube n, (sliceMon α σ).card) = α.card := by
        intro α
        let P := α.image (childEquiv hh')
        have hP_card : P.card = α.card := Finset.card_image_of_injective α (childEquiv hh').injective
        have hpart : P = Finset.univ.biUnion (fun σ : Cube n =>
            (sliceMon α σ).image (fun j => (σ, j))) := by
          ext ⟨σ, j⟩
          simp only [P, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, sliceMon,
            Finset.mem_filter]
          constructor
          · rintro ⟨idx, hidx, hEq⟩
            exact ⟨σ, j, by rw [← hEq, Equiv.symm_apply_apply]; exact hidx, rfl⟩
          · rintro ⟨σ', j', hmem, hEq⟩
            exact ⟨(childEquiv hh').symm (σ', j'), hmem, by simp [hEq]⟩
        have hdisj : ∀ σ₁ ∈ (Finset.univ : Finset (Cube n)), ∀ σ₂ ∈ (Finset.univ : Finset (Cube n)),
            σ₁ ≠ σ₂ → Disjoint ((sliceMon α σ₁).image (fun j => (σ₁, j)))
              ((sliceMon α σ₂).image (fun j => (σ₂, j))) := by
          intro σ₁ _ σ₂ _ hne; rw [Finset.disjoint_left]; intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j₂, _, hEq⟩
          exact hne (congrArg Prod.fst hEq).symm
        calc (∑ σ : Cube n, (sliceMon α σ).card)
            = ∑ σ : Cube n, ((sliceMon α σ).image (fun j => (σ, j))).card :=
              Finset.sum_congr rfl fun σ _ =>
                (Finset.card_image_of_injective _ fun j₁ j₂ h => (Prod.ext_iff.mp h).2).symm
          _ = P.card := by rw [hpart, Finset.card_biUnion hdisj]
          _ = α.card := hP_card
      have hvery_heavy : ∀ (V : Finset (Cube (rfsDim n (h + 2))))
          (hV : ∀ x ∈ V, ∀ σ : Cube n, childSlice hh' x σ ∈ rfsUp g (h + 1))
          (α : Finset (Fin (rfsDim n (h + 2)))) (σ : Cube n),
          rfsRegP n d (h + 1) + 1 ≤ (sliceMon α σ).card → α ∈ LM V := by
        intro V hV α σ hcard
        have hlm_sub : sliceMon α σ ∈ LM (rfsUp g (h + 1)) := by
          have hlt : reg (rfsUp g (h + 1)) < (sliceMon α σ).card := by omega
          by_contra hnot
          have hsm : sliceMon α σ ∈ SM (rfsUp g (h + 1)) := by simp [SM, hnot]
          have hle : (sliceMon α σ).card ≤ reg (rfsUp g (h + 1)) := by
            rw [lemma1_reg_eq_sup_SM]; exact Finset.le_sup hsm
          omega
        simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and] at hlm_sub
        rcases hlm_sub with ⟨f, hf_van, hf0, hflm⟩
        rcases liftChildFun_spec hh' σ hf0 with ⟨hlift0, hlift_lm, _⟩
        have hlift_van : liftChildFun hh' σ f ∈ vanishingIdeal V := fun x hx =>
          hf_van _ (hV x hx σ)
        have himg_sub : (sliceMon α σ).image (fun j => (childEquiv hh').symm (σ, j)) ⊆ α := by
          intro idx hidx
          rcases Finset.mem_image.mp hidx with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2
        have hlm_in : (sliceMon α σ).image (fun j => (childEquiv hh').symm (σ, j)) ∈ LM V := by
          simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨liftChildFun hh' σ f, hlift_van, hlift0, by rw [hlift_lm, hflm]⟩
        exact mem_LM_of_subset hlm_in himg_sub
      let heavy (α : Finset (Fin (rfsDim n (h + 2)))) : Finset (Cube n) :=
        Finset.univ.filter (fun σ => rfsReg0 n d (h + 1) + 1 ≤ (sliceMon α σ).card)
      have heavy_pigeonhole : ∀ (α : Finset (Fin (rfsDim n (h + 2)))) (k_req : ℕ),
          k_req ≤ n → (∀ σ : Cube n, (sliceMon α σ).card ≤ rfsRegP n d (h + 1)) →
          α.card = 2 ^ n * rfsReg0 n d (h + 1) + k_req * d ^ (h + 1) + 1 →
          k_req + 1 ≤ (heavy α).card := by
        intro α k_req hk_req hvh hα_card
        by_contra hlt
        have hle_k : (heavy α).card ≤ k_req := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
        have huniv_heav : Finset.univ.filter (fun σ => σ ∈ heavy α) = heavy α := by ext σ; simp
        have hsdiff_heav : Finset.univ.filter (fun σ => σ ∉ heavy α) = Finset.univ \ heavy α := by
          ext σ; simp
        have hpart : (∑ σ : Cube n, (sliceMon α σ).card) =
            (∑ σ ∈ heavy α, (sliceMon α σ).card) + (∑ σ ∈ Finset.univ \ heavy α, (sliceMon α σ).card) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ => σ ∈ heavy α),
            huniv_heav, hsdiff_heav]
        have h1 : (∑ σ ∈ heavy α, (sliceMon α σ).card) ≤ (heavy α).card * rfsRegP n d (h + 1) :=
          calc _ ≤ ∑ _σ ∈ heavy α, rfsRegP n d (h + 1) := Finset.sum_le_sum fun σ _ => hvh σ
            _ = (heavy α).card * rfsRegP n d (h + 1) := by simp
        have hc_diff : (Finset.univ \ heavy α : Finset (Cube n)).card = 2 ^ n - (heavy α).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have h2 : (∑ σ ∈ Finset.univ \ heavy α, (sliceMon α σ).card) ≤
            (2 ^ n - (heavy α).card) * rfsReg0 n d (h + 1) :=
          calc _ ≤ ∑ _σ ∈ Finset.univ \ heavy α, rfsReg0 n d (h + 1) := Finset.sum_le_sum fun σ hσ => by
                have hnot := (Finset.mem_sdiff.mp hσ).2
                simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
            _ = (2 ^ n - (heavy α).card) * rfsReg0 n d (h + 1) := by simp [hc_diff]
        have hsum_le : α.card ≤ (heavy α).card * rfsRegP n d (h + 1) +
            (2 ^ n - (heavy α).card) * rfsReg0 n d (h + 1) := by
          rw [← hsum_slice α, hpart]; exact Nat.add_le_add h1 h2
        have hgap' : rfsRegP n d (h + 1) = rfsReg0 n d (h + 1) + d ^ (h + 1) := hgap
        rw [hα_card, hgap'] at hsum_le
        have hrhs_eq : (heavy α).card * (rfsReg0 n d (h + 1) + d ^ (h + 1)) +
            (2 ^ n - (heavy α).card) * rfsReg0 n d (h + 1) =
            (heavy α).card * d ^ (h + 1) + 2 ^ n * rfsReg0 n d (h + 1) := by
          have hle_2n : (heavy α).card ≤ 2 ^ n := by simpa [Cube] using Finset.card_le_univ (heavy α)
          zify [hle_2n]; ring
        rw [hrhs_eq] at hsum_le
        have hmul_le := Nat.mul_le_mul_right (d ^ (h + 1)) hle_k
        omega
      have lift_heavy : ∀ (α : Finset (Fin (rfsDim n (h + 2)))) (t : ℕ) (σH : Fin t → Cube n),
          Function.Injective σH → (∀ r, rfsReg0 n d (h + 1) + 1 ≤ (sliceMon α (σH r)).card) →
          (target : Fin t → ZMod 2) → (V : Finset (Cube (rfsDim n (h + 2)))) →
          (∀ x ∈ V, ∃ r : Fin t, childSlice hh' x (σH r) ∈
            (rfsUp g (h + 1)).filter (fun y => rfsEval g (h + 1) y = target r)) →
          α ∈ LM V := by
        intro α t σH hσH_inj hheavy target V hV_hit
        have hchoose : ∀ r : Fin t, ∃ f : FuncSpace (ZMod 2) (rfsDim n (h + 1)),
            f ∈ vanishingIdeal ((rfsUp g (h + 1)).filter (fun y => rfsEval g (h + 1) y = target r)) ∧
            f ≠ 0 ∧ lm f = sliceMon α (σH r) := by
          intro r
          have hr_card := hheavy r
          have hreg_b : reg ((rfsUp g (h + 1)).filter (fun y => rfsEval g (h + 1) y = target r)) ≤
              rfsReg0 n d (h + 1) := by
            rcases zmod2_eq_zero_or_one (target r) with hz | ho
            · rw [hz]; exact ih0
            · rw [ho]; exact ih1
          have hlt_reg : reg ((rfsUp g (h + 1)).filter (fun y => rfsEval g (h + 1) y = target r)) <
              (sliceMon α (σH r)).card := by omega
          have hlm_r : sliceMon α (σH r) ∈
              LM ((rfsUp g (h + 1)).filter (fun y => rfsEval g (h + 1) y = target r)) := by
            by_contra hnot
            have hsm : sliceMon α (σH r) ∈
                SM ((rfsUp g (h + 1)).filter (fun y => rfsEval g (h + 1) y = target r)) := by simp [SM, hnot]
            have hle : (sliceMon α (σH r)).card ≤
                reg ((rfsUp g (h + 1)).filter (fun y => rfsEval g (h + 1) y = target r)) := by
              rw [lemma1_reg_eq_sup_SM]; exact Finset.le_sup hsm
            omega
          simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and] at hlm_r
          exact hlm_r
        let fVec : Fin t → FuncSpace (ZMod 2) (rfsDim n (h + 1)) := fun r => Classical.choose (hchoose r)
        let liftVec : Fin t → FuncSpace (ZMod 2) (rfsDim n (h + 2)) :=
          fun r => liftChildFun hh' (σH r) (fVec r)
        let suppVec : Fin t → Finset (Fin (rfsDim n (h + 2))) := fun r => childCoordSet hh' (σH r)
        have hdisj : Pairwise fun r₁ r₂ => Disjoint (suppVec r₁) (suppVec r₂) := by
          intro r₁ r₂ hne; rw [Finset.disjoint_left]; intro idx h1 h2
          rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j₂, _, hEq⟩
          have hp := congrArg (childEquiv hh') hEq
          simp only [Equiv.apply_symm_apply] at hp
          exact hne (hσH_inj (congrArg Prod.fst hp).symm)
        have hspecVec : ∀ r, liftVec r ≠ 0 ∧ lm (liftVec r) = (sliceMon α (σH r)).image
            (fun j => (childEquiv hh').symm (σH r, j)) ∧
            ∀ U ∈ mlSupport (liftVec r), U ⊆ suppVec r := by
          intro r
          have hsp := Classical.choose_spec (hchoose r)
          have hls := liftChildFun_spec hh' (σH r) hsp.2.1
          rw [hsp.2.2] at hls; exact hls
        rcases lm_finProd_disjoint liftVec suppVec hdisj (fun r => (hspecVec r).1)
          (fun r => (hspecVec r).2.2) with ⟨hprod0, hprod_lm, _⟩
        let q : FuncSpace (ZMod 2) (rfsDim n (h + 2)) := ∏ r : Fin t, liftVec r
        have hq_van : q ∈ vanishingIdeal V := by
          intro x hx
          rcases hV_hit x hx with ⟨r, hr⟩
          have hfz : fVec r (childSlice hh' x (σH r)) = 0 := (Classical.choose_spec (hchoose r)).1 _ hr
          simp only [q, Finset.prod_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simpa [liftVec, liftChildFun] using hfz)
        have hlm_sub : lm q ⊆ α := by
          rw [hprod_lm]; intro idx hidx
          rcases Finset.mem_biUnion.mp hidx with ⟨r, _, hr_img⟩
          rw [(hspecVec r).2.1] at hr_img
          rcases Finset.mem_image.mp hr_img with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2
        have hlm_q : lm q ∈ LM V := by
          simp only [LM, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨q, hq_van, hprod0, rfl⟩
        exact mem_LM_of_subset hlm_q hlm_sub
      have hreg_step : ∀ (k_req : ℕ) (V : Finset (Cube (rfsDim n (h + 2)))),
          k_req ≤ n →
          (∀ x ∈ V, ∀ σ : Cube n, childSlice hh' x σ ∈ rfsUp g (h + 1)) →
          (∀ α : Finset (Fin (rfsDim n (h + 2))), (∀ σ : Cube n, (sliceMon α σ).card ≤ rfsRegP n d (h + 1)) →
            α.card = 2 ^ n * rfsReg0 n d (h + 1) + k_req * d ^ (h + 1) + 1 →
            ∀ (σH : Fin (k_req + 1) → Cube n), Function.Injective σH →
            (∀ r, rfsReg0 n d (h + 1) + 1 ≤ (sliceMon α (σH r)).card) → α ∈ LM V) →
          reg V ≤ 2 ^ n * rfsReg0 n d (h + 1) + k_req * d ^ (h + 1) := by
        intro k_req V hk_req hV_up hstep
        apply reg_le_of_exact_LM V _
        intro α hα_card
        by_cases hvh : ∃ σ : Cube n, rfsRegP n d (h + 1) + 1 ≤ (sliceMon α σ).card
        · rcases hvh with ⟨σ, hσ⟩; exact hvery_heavy V hV_up α σ hσ
        · push Not at hvh
          have hvh' : ∀ σ : Cube n, (sliceMon α σ).card ≤ rfsRegP n d (h + 1) := fun σ =>
            Nat.lt_succ_iff.mp (hvh σ)
          have hheavy_card := heavy_pigeonhole α k_req hk_req hvh' hα_card
          rcases Finset.exists_subset_card_eq hheavy_card with ⟨H, hH_sub, hH_card⟩
          let eH : Fin (k_req + 1) ≃ H := (Fintype.equivFinOfCardEq (by simp [hH_card])).symm
          exact hstep α hvh' hα_card (fun r => (eH r).1)
            (fun r₁ r₂ hEq => eH.injective (Subtype.ext hEq))
            (fun r => (Finset.mem_filter.mp (hH_sub (eH r).2)).2)
      have hside : ∀ (b : ZMod 2), (b = 0 ∨ b = 1) →
          reg ((rfsUp g (h + 2)).filter (fun x => rfsEval g (h + 2) x = b)) ≤ rfsReg0 n d (h + 2) := by
        intro b hb
        rw [hrec0]
        refine hreg_step (n - d) _ (Nat.sub_le n d) (fun x hx σ' =>
            mem_rfsUp.mpr ((mem_rfsUp.mp (Finset.mem_filter.mp hx).1).1 σ'))
          fun α _ _ σH hσH_inj hheavy => ?_
        let A : Matrix (Fin (n - d + 1)) (Fin n) (ZMod 2) :=
          Matrix.of fun r i => boolToField (ZMod 2) (σH r i)
        have hmiss : ∃ target : Fin (n - d + 1) → ZMod 2,
            ∀ s : Cube n, g s = b → A.mulVec (fun i => boolToField (ZMod 2) (s i)) ≠ target := by
          rcases hb with rfl | rfl
          · exact (hwm.2 A).1
          · exact (hwm.2 A).2
        rcases hmiss with ⟨target, htarget⟩
        refine lift_heavy α (n - d + 1) σH hσH_inj hheavy (fun r => target r + 1) _ fun x hx => ?_
        have hxg : g (rfsRootSecret g h x) = b := (Finset.mem_filter.mp hx).2
        have hxp := mem_rfsUp.mp (Finset.mem_filter.mp hx).1
        have hex : ∃ r : Fin (n - d + 1),
            A.mulVec (fun i => boolToField (ZMod 2) (rfsRootSecret g h x i)) r ≠ target r := by
          by_contra hall; push Not at hall; exact htarget _ hxg (funext hall)
        rcases hex with ⟨r, hr⟩
        have hrow : A.mulVec (fun i => boolToField (ZMod 2) (rfsRootSecret g h x i)) r =
            dotBool (σH r) (rfsRootSecret g h x) := by simp [Matrix.mulVec, dotProduct, dotBool, A]
        rw [hrow, ← hxp.2 (σH r)] at hr
        refine ⟨r, Finset.mem_filter.mpr ⟨mem_rfsUp.mpr (hxp.1 (σH r)), ?_⟩⟩
        rcases zmod2_eq_zero_or_one (rfsEval g (h + 1) (childSlice hh' x (σH r))) with hz | ho <;>
          rcases zmod2_eq_zero_or_one (target r) with tz | to1
        · exact absurd (hz.trans tz.symm) hr
        · simp [hz, to1, zmod2_add_self]
        · simp [ho, tz]
        · exact absurd (ho.trans to1.symm) hr
      have hup : reg (rfsUp g (h + 2)) ≤ rfsRegP n d (h + 2) := by
        rw [hrecp]
        refine hreg_step n (rfsUp g (h + 2)) (le_refl n) (fun x hx σ' =>
            mem_rfsUp.mpr ((mem_rfsUp.mp hx).1 σ'))
          fun α _ _ σH hσH_inj hheavy => ?_
        let linFn : (Fin (n + 1) → ZMod 2) → (Fin n → ZMod 2) :=
          fun c i => ∑ r : Fin (n + 1), c r * boolToField (ZMod 2) (σH r i)
        have hnot_inj : ¬ Function.Injective linFn := fun hinj => by
          have hle := Fintype.card_le_of_injective linFn hinj
          simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
          have hlt_pow : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have hdep : ∃ c : Fin (n + 1) → ZMod 2, (∃ r₀, c r₀ = 1) ∧ linFn c = 0 := by
          rw [Function.Injective] at hnot_inj; push Not at hnot_inj
          rcases hnot_inj with ⟨c₁, c₂, hEq, hne⟩
          let c := fun r => c₁ r + c₂ r
          have hne0 : ∃ r₀, c r₀ = 1 := by
            by_contra hall0; push Not at hall0; apply hne; funext r
            rcases zmod2_eq_zero_or_one (c₁ r) with a0 | a1 <;>
              rcases zmod2_eq_zero_or_one (c₂ r) with b0 | b1
            · rw [a0, b0]
            · exact absurd (by simp [c, a0, b1]) (hall0 r)
            · exact absurd (by simp [c, a1, b0]) (hall0 r)
            · rw [a1, b1]
          refine ⟨c, hne0, funext fun i => ?_⟩
          have hi := congrFun hEq i
          dsimp only [linFn] at hi
          simp only [linFn, c, add_mul, Finset.sum_add_distrib, Pi.zero_apply]
          rw [hi, zmod2_add_self]
        rcases hdep with ⟨c, ⟨r₀, hr₀⟩, hc0⟩
        let bTarget : Fin (n + 1) → ZMod 2 :=
          if (∑ r : Fin (n + 1), c r) = 1 then (fun _ => 0) else (fun r => if r = r₀ then 1 else 0)
        refine lift_heavy α (n + 1) σH hσH_inj hheavy bTarget _ fun x hx => ?_
        have hxp := mem_rfsUp.mp hx
        by_contra hnone; push Not at hnone
        have hall_opp : ∀ r : Fin (n + 1),
            rfsEval g (h + 1) (childSlice hh' x (σH r)) = bTarget r + 1 := fun r => by
          have hmiss : rfsEval g (h + 1) (childSlice hh' x (σH r)) ≠ bTarget r := fun heq =>
            hnone r (Finset.mem_filter.mpr ⟨mem_rfsUp.mpr (hxp.1 (σH r)), heq⟩)
          rcases zmod2_eq_zero_or_one (rfsEval g (h + 1) (childSlice hh' x (σH r))) with hz | ho <;>
            rcases zmod2_eq_zero_or_one (bTarget r) with bz | bo
          · exact absurd (hz.trans bz.symm) hmiss
          · simp [hz, bo, zmod2_add_self]
          · simp [ho, bz]
          · exact absurd (ho.trans bo.symm) hmiss
        have hdot0 : (∑ r : Fin (n + 1), c r * rfsEval g (h + 1) (childSlice hh' x (σH r))) = 0 := by
          simp_rw [hxp.2]; unfold dotBool; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_eq_zero; intro i _
          have hci := congrFun hc0 i
          simp only [linFn, Pi.zero_apply] at hci
          have hfac : (∑ r : Fin (n + 1), c r * (boolToField (ZMod 2) (σH r i) *
              boolToField (ZMod 2) (rfsRootSecret g h x i))) =
              (∑ r : Fin (n + 1), c r * boolToField (ZMod 2) (σH r i)) *
                boolToField (ZMod 2) (rfsRootSecret g h x i) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hfac, hci, zero_mul]
        have hsplit : (∑ r : Fin (n + 1), c r * (bTarget r + 1)) =
            (∑ r : Fin (n + 1), c r * bTarget r) + ∑ r : Fin (n + 1), c r := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
        have hsum1 : (∑ r : Fin (n + 1), c r * (bTarget r + 1)) = 1 := by
          rw [hsplit]
          by_cases hcsum : (∑ r : Fin (n + 1), c r) = 1
          · have hbt0 : bTarget = fun _ => 0 := by funext r; simp [bTarget, hcsum]
            simp [hbt0, hcsum]
          · have hc0' := (zmod2_eq_zero_or_one (∑ r : Fin (n + 1), c r)).resolve_right hcsum
            have hbt : bTarget = fun r => if r = r₀ then 1 else 0 := by funext r; simp [bTarget, hcsum]
            have hterm : ∀ r : Fin (n + 1), c r * bTarget r = if r = r₀ then 1 else 0 := fun r => by
              rw [hbt]; by_cases hrr : r = r₀ <;> simp [hrr, hr₀]
            rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_ite_eq']; simp [hc0']
        have hadd : (∑ r : Fin (n + 1), c r * (bTarget r + 1)) =
            ∑ r : Fin (n + 1), c r * rfsEval g (h + 1) (childSlice hh' x (σH r)) :=
          Finset.sum_congr rfl fun r _ => by rw [hall_opp r]
        rw [hsum1, hdot0] at hadd; exact one_ne_zero hadd
      exact ⟨hside 0 (Or.inl rfl), hside 1 (Or.inr rfl), hup⟩

/-- **`Lemma 17` (Well-Mixed RFS Versatility & Criticality):**
For `1 ≤ n`, `1 ≤ h`, and `IsWellMixed g` (with `d = mldeg g`),
`IsDeltaVersatile (rfsUp g h) (rfsEval g h) (d ^ h)` and `IsCritical (rfsUp g h)`. -/
theorem lemma17_wellMixed_versatile_and_critical {n h : ℕ} {g : FuncSpace (ZMod 2) n}
    (hn : 1 ≤ n) (hh : 1 ≤ h) (hwm : IsWellMixed g) :
    IsDeltaVersatile (rfsUp g h) (rfsEval g h) ((mldeg g) ^ h) ∧
    IsCritical (rfsUp g h) := by
  have hg1 : 1 ≤ mldeg g := hwm.1
  have hd_le : mldeg g ≤ n := mldeg_le_dim g
  have hlo := lemma10_rfs_reg_lower_bound hn hh hg1
  have hhi := lemma16_wellMixed_reg_le hn hh hwm
  have hreg_p : reg (rfsUp g h) = rfsRegP n (mldeg g) h := le_antisymm hhi.2.2 hlo.1
  have hreg_0 : reg (rfsU0 g h) = rfsReg0 n (mldeg g) h := le_antisymm hhi.1 hlo.2.1
  have hreg_1 : reg (rfsU1 g h) = rfsReg0 n (mldeg g) h := le_antisymm hhi.2.1 hlo.2.2
  have hgap := rfsRegP_sub_rfsReg0 hd_le hh
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change reg (rfsU0 g h) + (mldeg g) ^ h ≤ reg (rfsUp g h)
    rw [hreg_0, hreg_p, hgap]
  · change reg (rfsU1 g h) + (mldeg g) ^ h ≤ reg (rfsUp g h)
    rw [hreg_1, hreg_p, hgap]
  · rw [isCritical_iff_mldeg_add_reg]
    rcases rfsU_nonempty hg1 hh with ⟨_, _, hp_ne⟩
    have ha_le : aMinDeg (rfsUp g h)ᶜ ≤ mldeg (indFun (rfsUp g h)) :=
      aMinDeg_le_mldeg (indFun_mem_vanishingIdeal_compl _) ((indFun_ne_zero_iff _).mpr hp_ne)
    have hind_le := mldeg_indFun_rfsUp_le g hh
    have h2 := lemma2_a_add_reg_eq hp_ne
    have hid := mldeg_indFun_add_rfsRegP_eq hd_le hh
    rw [← hreg_p] at hid
    exact ⟨hp_ne, by omega⟩

/-- Generalized Inner Product `GIP_{n,d}(x) = ∑_{b = 0}^{n/d - 1} ∏_{j = 0}^{d - 1} x_{b*d + j}`. -/
def gipFun (n d : ℕ) : FuncSpace (ZMod 2) n :=
  fun x => ∑ b : Fin (n / d), ∏ j : Fin d,
    boolToField (ZMod 2) (x ⟨b.1 * d + j.1, by
      have hb : b.1 + 1 ≤ n / d := b.isLt
      have hj : j.1 < d := j.isLt
      have hmul : (b.1 + 1) * d ≤ n :=
        le_trans (Nat.mul_le_mul_right d hb) (Nat.div_mul_le_self n d)
      nlinarith⟩)

/-- Degree of `gipFun n d` is `d` when `1 ≤ d`, `d ∣ n`, and `d ≤ n`. -/
theorem mldeg_gipFun {n d : ℕ} (hd : 1 ≤ d) (_hdn : d ∣ n) (hle : d ≤ n) :
    mldeg (gipFun n d) = d := by
  let block (b : Fin (n / d)) : Finset (Fin n) :=
    Finset.univ.image fun j : Fin d => ⟨b.1 * d + j.1, by
      have hb : b.1 + 1 ≤ n / d := b.isLt
      have hj : j.1 < d := j.isLt
      have hmul : (b.1 + 1) * d ≤ n :=
        le_trans (Nat.mul_le_mul_right d hb) (Nat.div_mul_le_self n d)
      nlinarith⟩
  have hcard_block : ∀ b : Fin (n / d), (block b).card = d := by
    intro b
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ hEq => by
      ext; have := congrArg Fin.val hEq; simp at this; omega)]
    simp
  have hblock_inj : Function.Injective block := by
    intro b₁ b₂ hEq
    have hm : (⟨b₁.1 * d + 0, by
        have hb := b₁.isLt; have hmul := le_trans (Nat.mul_le_mul_right d hb) (Nat.div_mul_le_self n d)
        nlinarith⟩ : Fin n) ∈ block b₂ := by
      rw [← hEq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    rcases Finset.mem_image.mp hm with ⟨j₂, _, hveq⟩
    have hval := congrArg Fin.val hveq; simp at hval; have hj2 := j₂.isLt; ext; nlinarith
  have hgip_sum : gipFun n d = ∑ b : Fin (n / d), (1 : ZMod 2) • monomialFun (ZMod 2) (block b) := by
    funext x
    simp only [gipFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold monomialFun block
    rw [Finset.prod_image (fun j₁ _ j₂ _ hEq => by
      ext; have := congrArg Fin.val hEq; simp at this; omega)]
  let Bset : Finset (Finset (Fin n)) := Finset.univ.image block
  have hB_sum : gipFun n d = ∑ T : Finset (Fin n),
      (if T ∈ Bset then (1 : ZMod 2) else 0) • monomialFun (ZMod 2) T := by
    rw [hgip_sum]
    symm
    simp_rw [ite_smul, zero_smul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T ∈ Bset) = Bset := by
      ext T; simp
    rw [hfilt, Finset.sum_image (fun b₁ _ b₂ _ h => hblock_inj h)]
  have hcoeff : ∀ T : Finset (Fin n), mlCoeff (gipFun n d) T = if T ∈ Bset then 1 else 0 :=
    fun T => mlCoeff_eq_of_eq_sum _ hB_sum T
  have hk_pos : 0 < n / d := Nat.div_pos hle hd
  let b0 : Fin (n / d) := ⟨0, hk_pos⟩
  have hmem0 : block b0 ∈ mlSupport (gipFun n d) := by
    simp [mlSupport, hcoeff, Bset]
  apply le_antisymm
  · unfold mldeg
    apply Finset.sup_le
    intro T hT
    have hTB : T ∈ Bset := by by_contra hnot; simp [mlSupport, hcoeff T, hnot] at hT
    rcases Finset.mem_image.mp hTB with ⟨b, _, rfl⟩
    exact le_of_eq (hcard_block b)
  · calc d = (block b0).card := (hcard_block b0).symm
      _ ≤ mldeg (gipFun n d) := Finset.le_sup (f := Finset.card) hmem0

-- Finite pigeonhole principle on `Finset`: if `s.card > t.card * c`, some `y ∈ t` has `c < fiber.card`.
private theorem finset_pigeonhole {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ x ∈ s, f x ∈ t) (c : ℕ)
    (hlt : t.card * c < s.card) :
    ∃ y ∈ t, c < (s.filter (fun x => f x = y)).card := by
  by_contra hnone
  push Not at hnone
  have hsum : s.card = ∑ y ∈ t, (s.filter (fun x => f x = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hf]
  have hle : (∑ y ∈ t, (s.filter (fun x => f x = y)).card) ≤ t.card * c := by
    calc _ ≤ ∑ _y ∈ t, c := Finset.sum_le_sum fun y hy => hnone y hy
      _ = t.card * c := by simp
  omega

/-- **`Lemma 18` (`GIP_{n,d}` is Well-Mixed and `RFS_{n,h}^{GIP_{n,d}}` is `d^h`-Versatile & Critical):**
For positive integers `1 ≤ d`, `1 ≤ h`, `d ∣ n`, and `n ≥ d * (2 ^ (d ^ 2) + d - 1)`:
`IsWellMixed (gipFun n d)`, `IsDeltaVersatile (rfsUp (gipFun n d) h) (rfsEval (gipFun n d) h) (d ^ h)`,
and `IsCritical (rfsUp (gipFun n d) h)`. -/
theorem lemma18_gip_wellMixed {n d : ℕ} (hd : 1 ≤ d) (hdn : d ∣ n)
    (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n) :
    IsWellMixed (gipFun n d) := by
  have hpow2 : 1 ≤ 2 ^ (d ^ 2) := Nat.one_le_two_pow
  have hge1 : 1 ≤ 2 ^ (d ^ 2) + d - 1 := by omega
  have hle_n : d ≤ n := by nlinarith
  have hmldeg : mldeg (gipFun n d) = d := mldeg_gipFun hd hdn hle_n
  refine ⟨by omega, ?_⟩
  rw [hmldeg]
  intro A
  let k := n / d
  have hkd : k * d = n := Nat.div_mul_cancel hdn
  have hk_bound : 2 ^ (d ^ 2) + d - 1 ≤ k := by nlinarith
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - d + 1) → ZMod 2) := A.mulVecLin
  by_cases hsurj : LinearMap.range φ = ⊤
  · let _ : Fintype ↥φ.ker := Fintype.ofFinite ↥φ.ker
    have hdim : Module.finrank (ZMod 2) ↥φ.range + Module.finrank (ZMod 2) ↥φ.ker =
        Module.finrank (ZMod 2) (Fin n → ZMod 2) :=
      LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, LinearEquiv.finrank_eq (Submodule.topEquiv (R := ZMod 2) (M := Fin (n - d + 1) → ZMod 2)),
      Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hdim
    have hker_dim : Module.finrank (ZMod 2) ↥φ.ker = d - 1 := by omega
    let B := Module.finBasis (ZMod 2) ↥φ.ker
    let B' := B.reindex (finCongr hker_dim)
    let eN : Fin (k * d) ≃ Fin n := finCongr hkd
    let blockExtract (b : Fin k) (v : Fin n → ZMod 2) : Fin d → ZMod 2 :=
      fun j => v (eN (finBlockEquiv k d (b, j)))
    let toVec (x : Cube n) : Fin n → ZMod 2 := fun i => boolToField (ZMod 2) (x i)
    have hblock_val : ∀ (x : Cube n),
        gipFun n d x = ∑ b : Fin k, ∏ j : Fin d, blockExtract b (toVec x) j := by
      intro x
      unfold gipFun
      refine Finset.sum_congr rfl fun b _ => Finset.prod_congr rfl fun j _ => ?_
      rfl
    have hcard_ker : Fintype.card ↥φ.ker = 2 ^ (d - 1) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), hker_dim, ZMod.card]
    have hex_avoid : ∀ b : Fin k, ∃ u : Fin d → ZMod 2,
        ∀ v : ↥φ.ker, blockExtract b v.1 ≠ u := by
      intro b
      by_contra hnone
      push Not at hnone
      let f : (Fin d → ZMod 2) → ↥φ.ker := fun u => Classical.choose (hnone u)
      have hf_inj : Function.Injective f := by
        intro u₁ u₂ hEq
        have h1 := Classical.choose_spec (hnone u₁)
        have h2 := Classical.choose_spec (hnone u₂)
        dsimp only [f] at hEq
        rw [← h1, ← h2, hEq]
      have hcard_le := Fintype.card_le_of_injective f hf_inj
      rw [hcard_ker] at hcard_le
      simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard_le
      have hpow_lt : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    let uAvoid (b : Fin k) : Fin d → ZMod 2 := Classical.choose (hex_avoid b)
    have huAvoid : ∀ b : Fin k, ∀ v : ↥φ.ker, blockExtract b v.1 ≠ uAvoid b :=
      fun b => Classical.choose_spec (hex_avoid b)
    let x1 : Fin n → ZMod 2 := fun i =>
      let p := finBlockEquiv k d |>.symm (eN.symm i)
      1 + uAvoid p.1 p.2
    have hx1_ext : ∀ b : Fin k, blockExtract b x1 = fun j => 1 + uAvoid b j := by
      intro b; funext j; simp [blockExtract, x1]
    have hblock_kill : ∀ (x_ref : Fin n → ZMod 2) (y : Fin k → Fin d → ZMod 2) (x : Cube n) (b : Fin k),
        blockExtract b x_ref = (fun j => 1 + y b j) →
        blockExtract b (toVec x - x_ref) ≠ y b →
        (∏ j : Fin d, blockExtract b (toVec x) j) = 0 := by
      intro x_ref y x b href hne
      have hnot1 : ∃ j : Fin d, blockExtract b (toVec x) j ≠ 1 := by
        by_contra hall1; push Not at hall1
        apply hne; funext j
        have hsub : blockExtract b (toVec x - x_ref) j = 1 - (1 + y b j) := by
          have href_j : x_ref (eN (finBlockEquiv k d (b, j))) = 1 + y b j := congrFun href j
          change toVec x (eN (finBlockEquiv k d (b, j))) - x_ref (eN (finBlockEquiv k d (b, j))) = _
          rw [show toVec x (eN (finBlockEquiv k d (b, j))) = 1 from hall1 j, href_j]
        rw [hsub, zmod2_sub_eq_add]
        calc 1 + (1 + y b j) = (1 + 1) + y b j := by ring
          _ = 0 + y b j := by rw [zmod2_add_self]
          _ = y b j := zero_add _
      rcases hnot1 with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        ((zmod2_eq_zero_or_one _).resolve_right hj)
    have ht0 : ∃ t₀ : Fin (n - d + 1) → ZMod 2, ∀ x : Cube n, gipFun n d x = 0 →
        A.mulVec (toVec x) ≠ t₀ := by
      let mat (b : Fin k) : Fin d → Fin (d - 1) → ZMod 2 :=
        fun j r => blockExtract b (B' r).1 j
      have hcard_mat : Fintype.card (Fin d → Fin (d - 1) → ZMod 2) = 2 ^ (d * (d - 1)) := by
        simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← pow_mul, mul_comm (d - 1) d]
      have hpig_lt : Fintype.card (Fin d → Fin (d - 1) → ZMod 2) * (2 ^ d - 1) <
          (Finset.univ : Finset (Fin k)).card := by
        rw [hcard_mat, Finset.card_univ, Fintype.card_fin]
        have hd_mul : d * (d - 1) + d = d ^ 2 := by zify [hd]; ring
        have h1 : 1 ≤ 2 ^ (d * (d - 1)) := Nat.one_le_two_pow
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hprod : 2 ^ (d * (d - 1)) * 2 ^ d = 2 ^ (d ^ 2) := by rw [← pow_add, hd_mul]
        have hsub_le : 2 ^ (d * (d - 1)) * (2 ^ d - 1) = 2 ^ (d ^ 2) - 2 ^ (d * (d - 1)) := by
          rw [Nat.mul_sub, mul_one, hprod]
        rw [hsub_le]
        calc 2 ^ (d ^ 2) - 2 ^ (d * (d - 1)) < 2 ^ (d ^ 2) := Nat.sub_lt hpow2 h1
          _ ≤ 2 ^ (d ^ 2) + d - 1 := by omega
          _ ≤ k := hk_bound
      rcases finset_pigeonhole Finset.univ Finset.univ mat (fun _ _ => Finset.mem_univ _) (2 ^ d - 1) hpig_lt
        with ⟨M₀, _, hM₀_gt⟩
      let S := (Finset.univ : Finset (Fin k)).filter (fun b => mat b = M₀)
      have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hS_gt : 2 ^ d - 1 < S.card := hM₀_gt
      have hL_le : 2 ^ d ≤ S.card := by omega
      rcases Finset.exists_subset_card_eq hL_le with ⟨L, hLS, hL_card⟩
      let eL : L ≃ (Fin d → ZMod 2) := Fintype.equivOfCardEq (by simp [hL_card, ZMod.card])
      let y0 (b : Fin k) : Fin d → ZMod 2 :=
        if hp : b ∈ L then eL ⟨b, hp⟩ else uAvoid b
      let x₀ : Fin n → ZMod 2 := fun i =>
        let p := (finBlockEquiv k d).symm (eN.symm i)
        1 + y0 p.1 p.2
      have hx₀_ext : ∀ b : Fin k, blockExtract b x₀ = fun j => 1 + y0 b j := by
        intro b; funext j; simp [blockExtract, x₀]
      refine ⟨φ x₀, fun x hxg hAx => ?_⟩
      have hker : toVec x - x₀ ∈ φ.ker := by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hAx
      let v : ↥φ.ker := ⟨toVec x - x₀, hker⟩
      let c := fun r => B'.repr v r
      have hv_eq : v.1 = ∑ r : Fin (d - 1), c r • (B' r).1 := by
        have hval := congrArg φ.ker.subtype (B'.sum_repr v)
        simp only [Submodule.coe_subtype, map_sum, map_smul] at hval
        exact hval.symm
      let w : Fin d → ZMod 2 := fun j => ∑ r : Fin (d - 1), c r * M₀ j r
      have hv_L : ∀ b ∈ L, blockExtract b v.1 = w := by
        intro b hbL
        have hmat_b : mat b = M₀ := (Finset.mem_filter.mp (hLS hbL)).2
        funext j
        simp only [blockExtract, hv_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hmr := congrFun (congrFun hmat_b j) r
        simpa [mat, blockExtract] using congrArg (fun z => c r * z) hmr
      let bStar := (eL.symm w).1
      have hbStar_L : bStar ∈ L := (eL.symm w).2
      have hprod_b : ∀ b : Fin k,
          (∏ j : Fin d, blockExtract b (toVec x) j) = if b = bStar then 1 else 0 := by
        intro b
        by_cases hbb : b = bStar
        · subst hbb; simp only [↓reduceIte]
          apply Finset.prod_eq_one; intro j _
          have hv_j : blockExtract bStar v.1 j = w j := congrFun (hv_L bStar hbStar_L) j
          have hx0_j : blockExtract bStar x₀ j = 1 + w j := by
            have hpair_eq : (⟨bStar, hbStar_L⟩ : L) = eL.symm w := rfl
            rw [congrFun (hx₀_ext bStar) j]
            simp only [y0, hbStar_L, ↓reduceDIte]
            rw [hpair_eq, eL.apply_symm_apply]
          have hsub : blockExtract bStar v.1 j =
              toVec x (eN (finBlockEquiv k d (bStar, j))) - x₀ (eN (finBlockEquiv k d (bStar, j))) := rfl
          have hadd : toVec x (eN (finBlockEquiv k d (bStar, j))) =
              blockExtract bStar v.1 j + blockExtract bStar x₀ j := by
            rw [hsub, zmod2_sub_eq_add]; change _ = (toVec x _ + x₀ _) + x₀ _
            rw [add_assoc, zmod2_add_self, add_zero]
          change toVec x (eN (finBlockEquiv k d (bStar, j))) = 1
          rw [hadd, hv_j, hx0_j]
          calc w j + (1 + w j) = (w j + w j) + 1 := by ring
            _ = 0 + 1 := by rw [zmod2_add_self]
            _ = 1 := zero_add 1
        · simp only [hbb, ↓reduceIte]
          apply hblock_kill x₀ y0 x b (hx₀_ext b)
          by_cases hbL : b ∈ L
          · rw [hv_L b hbL]; simp only [y0, hbL, ↓reduceDIte]
            intro heq; exact hbb (congrArg Subtype.val ((eL.eq_symm_apply).mpr heq.symm))
          · simp only [y0, hbL, ↓reduceDIte]; exact huAvoid b v
      have hgip1 : gipFun n d x = 1 := by
        rw [hblock_val, Finset.sum_congr rfl fun b _ => hprod_b b]; simp
      rw [hxg] at hgip1; exact zero_ne_one hgip1
    have ht1 : ∃ t₁ : Fin (n - d + 1) → ZMod 2, ∀ x : Cube n, gipFun n d x = 1 → A.mulVec (toVec x) ≠ t₁ := by
      refine ⟨φ x1, fun x hxg hAx => ?_⟩
      have hker : toVec x - x1 ∈ φ.ker := by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hAx
      have hgip0 : gipFun n d x = 0 := by
        rw [hblock_val]
        exact Finset.sum_eq_zero fun b _ =>
          hblock_kill x1 uAvoid x b (hx1_ext b) (huAvoid b ⟨toVec x - x1, hker⟩)
      rw [hxg] at hgip0; exact one_ne_zero hgip0
    exact ⟨ht0, ht1⟩
  · have hmiss : ∃ t : Fin (n - d + 1) → ZMod 2, t ∉ LinearMap.range φ := by
      by_contra hall; push Not at hall; exact hsurj (Submodule.eq_top_iff'.mpr hall)
    rcases hmiss with ⟨t, ht⟩
    exact ⟨⟨t, fun x _ hAx => ht ⟨_, hAx⟩⟩, ⟨t, fun x _ hAx => ht ⟨_, hAx⟩⟩⟩

/-- Full `Lemma 18` conclusion combining `lemma18_gip_wellMixed` with `lemma17_wellMixed_versatile_and_critical`. -/
theorem lemma18_gip_versatile_and_critical {n d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n) :
    IsDeltaVersatile (rfsUp (gipFun n d) h) (rfsEval (gipFun n d) h) (d ^ h) ∧
    IsCritical (rfsUp (gipFun n d) h) := by
  have hwm := lemma18_gip_wellMixed hd hdn hbound
  have hpow : 1 ≤ 2 ^ (d ^ 2) := Nat.one_le_two_pow
  have hge1 : 1 ≤ 2 ^ (d ^ 2) + d - 1 := by omega
  have hn : 1 ≤ n := by nlinarith
  have h17 := lemma17_wellMixed_versatile_and_critical hn hh hwm
  have hmld : mldeg (gipFun n d) = d := mldeg_gipFun hd hdn (by nlinarith)
  rwa [hmld] at h17

end PNP.Remscrim16RFSVersatilityCore
