/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGJWXAC0Mod2MomentMatchingCore
import PNP.Smol93ExactModAndMajDegreeCore

/-!
# Depth-4 `AC⁰ ∘ MOD₂` Lower Bound for Boolean Inner Product (`CGJWX` Theorem 3)

This module formalizes the depth-4 `AC⁰ ∘ MOD₂` circuit lower bound `s = Ω(n² / log⁶ n)` for the
Boolean inner product function `IP_n` from Mahdi Cheraghchi, Elena Grigorescu, Brendan Juba, Karl
Wimmer, and Ning Xie (*AC⁰ ∘ MOD₂ Lower Bounds for the Boolean Inner Product*, *ICALP 2016*,
`https://doi.org/10.4230/LIPIcs.ICALP.2016.35`, *ECCC TR15-030 Rev #1*,
`https://eccc.weizmann.ac.il/report/2015/030/`, and *JCSS 2018*,
`https://doi.org/10.1016/j.jcss.2018.04.006`):

1. **Inner Product `IP_n`, `{±1}` Characters, & Balanced Conditioning (`Section 1`):**
   - Defines `innerProdBool`, `innerProdCube`, and the `{±1}` parity characters `chi`.
   - Proves exact `{±1}` character orthogonality and shows that for all `n ≥ 1` and both polarities
     `b ∈ {false, true}`, `4 * #{z : Cube (2 * n) | IP_n z = b} ≥ 2 ^ (2 * n)` (handling the
     `ρ = 0^n` slice explicitly on `IP = 0` as well as `IP = 1`).
2. **One-Sided Discriminator Extraction (`Claim 2.1`, `Section 2`):**
   - Handles both top-`AND` circuits and top-`OR` circuits (via De Morgan complement `C.negate`
     computing `¬IP_n`), proving `2 ≤ C.size` and extracting a `ParityDNF (2 * n)` discriminator
     with error threshold `1 / C.size`.
3. **`S`-Degree Concentration & Low-Order Moment Matching (`Claim 2.6` & `Lemma 2.7`, `Section 3`):**
   - Defines `withinSDegree S k` using `Fin k → insert 0 S` (explicitly containing `0` and handling
     empty parity products cleanly) and proves `cgjwx_claim26_sdegree_concentration` for `2 ≤ s`.
   - Proves `cgjwx_lem27_moment_matching`: for every good restriction `ρ ∉ withinSDegree S k` and
     every `i` with `i * w ≤ k`, the `i`-th empirical moments of active `AND` gates `N_ρ` under
     `IP(·, ρ) = 0` and `IP(·, ρ) = 1` match identically.
4. **Depth-3 Discriminator Upper Bound & Depth-4 `Ω(n² / log⁶ n)` Theorem (`Section 4`):**
   - Combines `ParityDNF.codimTrim` (`Claim 2.3`), `Claim 2.6`, `Lemma 2.7`, and
     `cgjwx_moment_matching_sample_bound` to prove `cgjwx_lem22_depth3_discriminator_ub`
     and `cgjwx_thm3_depth4_ac0_mod2_ip_lb` (`n² ≤ 2²⁰ * C.size * (Nat.log2 n)⁶` for `n ≥ 2¹⁶`).
-/

namespace PNP.CGJWXDepth4IPLowerBoundTheorem

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.CGJWXAC0Mod2MomentMatchingCore

/-! ## Section 1: Boolean Inner Product `IP_n`, `{±1}` Characters, & Exact Counts -/

/-- Left `n`-bit projection of `z : Cube (2 * n)`. -/
def splitLeft {n : Nat} (z : Cube (2 * n)) : Cube n :=
  fun i => z ⟨i.val, by omega⟩

/-- Right `n`-bit projection of `z : Cube (2 * n)`. -/
def splitRight {n : Nat} (z : Cube (2 * n)) : Cube n :=
  fun i => z ⟨n + i.val, by omega⟩

/-- Concatenate two `n`-bit vectors `x, y : Cube n` into `Cube (2 * n)`. -/
def joinCube {n : Nat} (x y : Cube n) : Cube (2 * n) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else y ⟨i.val - n, by omega⟩

/-- Left projection of `joinCube x y` recovers `x`. -/
@[simp] theorem splitLeft_joinCube {n : Nat} (x y : Cube n) :
    splitLeft (joinCube x y) = x := by
  ext i
  simp [splitLeft, joinCube, i.isLt]

/-- Right projection of `joinCube x y` recovers `y`. -/
@[simp] theorem splitRight_joinCube {n : Nat} (x y : Cube n) :
    splitRight (joinCube x y) = y := by
  ext i
  have hnot : ¬ (n + i.val < n) := by omega
  simp [splitRight, joinCube, hnot]

/-- Splitting and re-joining recovers any `z : Cube (2 * n)`. -/
@[simp] theorem joinCube_splitLeft_splitRight {n : Nat} (z : Cube (2 * n)) :
    joinCube (splitLeft z) (splitRight z) = z := by
  ext i
  by_cases hi : i.val < n
  · simp [joinCube, splitLeft, hi]
  · have h1 : (splitRight z) ⟨i.val - n, by omega⟩ = z ⟨n + (i.val - n), by omega⟩ := rfl
    simp only [joinCube, hi, ↓reduceDIte, h1]
    exact congrArg z (Fin.ext (by dsimp; omega))

/-- Bijection `(Cube n × Cube n) ≃ Cube (2 * n)` splitting into left and right `n`-bit halves. -/
def joinCubeEquiv (n : Nat) : (Cube n × Cube n) ≃ Cube (2 * n) where
  toFun p := joinCube p.1 p.2
  invFun z := (splitLeft z, splitRight z)
  left_inv p := Prod.ext (splitLeft_joinCube p.1 p.2) (splitRight_joinCube p.1 p.2)
  right_inv := joinCube_splitLeft_splitRight

/-- Dot product `∑ i, x_i * y_i` in `ZMod 2`. -/
def innerProdZ2 (n : Nat) (x y : Cube n) : ZMod 2 :=
  ∑ i : Fin n, cubeToZ2 x i * cubeToZ2 y i

/-- Boolean inner product `IP_n(x, y) = ⊕_{i=0}^{n-1} (x_i ∧ y_i)`. -/
def innerProdBool (n : Nat) (x y : Cube n) : Bool :=
  decide (innerProdZ2 n x y = 1)

/-- Inner product `IP_n` on concatenated `2n`-bit vectors `Cube (2 * n)`. -/
def innerProdCube (n : Nat) (z : Cube (2 * n)) : Bool :=
  innerProdBool n (splitLeft z) (splitRight z)

/-- Evaluating `innerProdCube` on `joinCube x y` gives `innerProdBool n x y`. -/
@[simp] theorem innerProdCube_joinCube {n : Nat} (x y : Cube n) :
    innerProdCube n (joinCube x y) = innerProdBool n x y := by
  simp [innerProdCube]

/-- Equivalence between `innerProdBool n x y` and odd Hamming weight of the bitwise `AND`. -/
theorem innerProdBool_eq_card_mod_two (n : Nat) (x y : Cube n) :
    innerProdBool n x y =
      decide ((Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1) := by
  have hsum : innerProdZ2 n x y =
      ((Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card : ZMod 2) := by
    rw [innerProdZ2, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hx : x i <;> cases hy : y i <;> simp [cubeToZ2, hx, hy]
  rw [innerProdBool, hsum]
  set k := (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card
  have hmod : (k : ZMod 2) = ((k % 2 : Nat) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Restrict the right `n` variables of an `AffineParity (2 * n)` to `ρ : Cube n`.
Notice the resulting coefficient vector on `Fin n` is independent of `ρ`. -/
def restrictParityRight {n : Nat} (p : AffineParity (2 * n)) (ρ : Cube n) : AffineParity n where
  coeffs := fun i => p.coeffs ⟨i.val, by omega⟩
  constBit := xor p.constBit
    (decide ((∑ j : Fin n, p.coeffs ⟨n + j.val, by omega⟩ * cubeToZ2 ρ j) = 1))

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Evaluating `restrictParityRight p ρ` at `x` equals evaluating `p` at `joinCube x ρ`. -/
@[simp] theorem eval_restrictParityRight {n : Nat} (p : AffineParity (2 * n))
    (ρ x : Cube n) :
    (restrictParityRight p ρ).eval x = p.eval (joinCube x ρ) := by
  simp only [AffineParity.eval, AffineParity.evalZ2, AffineParity.evalVec, restrictParityRight]
  have hsplit : (∑ k : Fin (2 * n), p.coeffs k * cubeToZ2 (joinCube x ρ) k) =
      (∑ i : Fin n, p.coeffs ⟨i.val, by omega⟩ * cubeToZ2 x i) +
      (∑ j : Fin n, p.coeffs ⟨n + j.val, by omega⟩ * cubeToZ2 ρ j) := by
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => ⟨n + j.val, by omega⟩)
        invFun := fun k => if h : k.val < n then Sum.inl ⟨k.val, h⟩
          else Sum.inr ⟨k.val - n, by omega⟩
        left_inv := fun s => by
          rcases s with i | j
          · simp [i.isLt]
          · have hnot : ¬ (n + j.val < n) := by omega
            simp [hnot]
        right_inv := fun k => by
          by_cases hk : k.val < n
          · simp [hk]
          · simp only [hk, ↓reduceDIte, Sum.elim_inr]
            exact Fin.ext (by dsimp; omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, cubeToZ2, joinCube, i.isLt]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (n + j.val < n) := by omega
      simp [e, cubeToZ2, joinCube, hnot]
  set sL : ZMod 2 := ∑ i : Fin n, p.coeffs ⟨i.val, by omega⟩ * cubeToZ2 x i
  set sR : ZMod 2 := ∑ j : Fin n, p.coeffs ⟨n + j.val, by omega⟩ * cubeToZ2 ρ j
  have hpt : ∀ (c : Bool) (sL sR : ZMod 2),
      decide (bitToZ2 (xor c (decide (sR = 1))) + sL = 1) =
        decide (bitToZ2 c + (sL + sR) = 1) := by
    intro c sL sR
    rcases zmod2_eq_zero_or_one sR with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one sL with rfl | rfl <;>
      cases c <;> decide
  calc (restrictParityRight p ρ).eval x
      = decide (bitToZ2 (xor p.constBit (decide (sR = 1))) + sL = 1) := rfl
    _ = decide (bitToZ2 p.constBit + (sL + sR) = 1) := hpt p.constBit sL sR
    _ = p.eval (joinCube x ρ) := by
        simp only [AffineParity.eval, AffineParity.evalZ2, AffineParity.evalVec, hsplit]

/-- `{±1}` parity character `χ_α(x) = (-1)^{⟨α, x⟩}` in `ℚ`. -/
def chi {n : Nat} (α : Fin n → ZMod 2) (x : Cube n) : ℚ :=
  if (∑ i : Fin n, α i * cubeToZ2 x i) = 0 then 1 else -1

/-- The trivial character `χ_0` is constantly `1`. -/
@[simp] theorem chi_zero {n : Nat} (x : Cube n) : chi (0 : Fin n → ZMod 2) x = 1 := by
  simp [chi]

/-- Characters multiply by adding coefficient vectors in `𝔽₂^n`:
`χ_α(x) * χ_β(x) = χ_{α + β}(x)`. -/
theorem chi_mul {n : Nat} (α β : Fin n → ZMod 2) (x : Cube n) :
    chi α x * chi β x = chi (α + β) x := by
  have hsum : (∑ i : Fin n, (α + β) i * cubeToZ2 x i) =
      (∑ i : Fin n, α i * cubeToZ2 x i) + (∑ i : Fin n, β i * cubeToZ2 x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, add_mul]
  dsimp only [chi]
  rw [hsum]
  rcases zmod2_eq_zero_or_one (∑ i : Fin n, α i * cubeToZ2 x i) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (∑ i : Fin n, β i * cubeToZ2 x i) with hb | hb <;>
    simp [ha, hb, show (1 : ZMod 2) + 1 = 0 from by decide]

/-- Sign factor `(1 or -1)` for constant negation bit of an `AffineParity`. -/
def constSign (b : Bool) : ℚ :=
  if b then -1 else 1

/-- Express `boolToField ℚ (p.eval x)` as an affine combination of `{±1}` characters:
`boolToField ℚ (p.eval x) = (1 - constSign p.constBit * chi p.coeffs x) / 2`. -/
theorem boolToField_affineParity_eq {n : Nat} (p : AffineParity n) (x : Cube n) :
    boolToField ℚ (p.eval x) = (1 - constSign p.constBit * chi p.coeffs x) / 2 := by
  have hfin : ∀ (c : Bool) (s : ZMod 2),
      boolToField ℚ (decide (bitToZ2 c + s = 1)) =
        (1 - constSign c * (if s = 0 then 1 else -1)) / 2 := by
    intro c s
    have hz0 : (if (0 : ZMod 2) = 0 then (1 : ℚ) else -1) = 1 := by simp
    have hz1 : (if (1 : ZMod 2) = 0 then (1 : ℚ) else -1) = -1 := by
      simp [show (1 : ZMod 2) ≠ 0 from by decide]
    have ht : (if true = true then (1 : ℚ) else 0) = 1 := by simp
    have hf : (if false = true then (1 : ℚ) else 0) = 0 := by simp
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;> cases c
    · rw [show decide (bitToZ2 false + 0 = 1) = false from by decide,
        show constSign false = 1 from rfl, hz0]
      dsimp only [boolToField]
      rw [hf]
      norm_num
    · rw [show decide (bitToZ2 true + 0 = 1) = true from by decide,
        show constSign true = -1 from rfl, hz0]
      dsimp only [boolToField]
      rw [ht]
      norm_num
    · rw [show decide (bitToZ2 false + 1 = 1) = true from by decide,
        show constSign false = 1 from rfl, hz1]
      dsimp only [boolToField]
      rw [ht]
      norm_num
    · rw [show decide (bitToZ2 true + 1 = 1) = false from by decide,
        show constSign true = -1 from rfl, hz1]
      dsimp only [boolToField]
      rw [hf]
      norm_num
  dsimp only [AffineParity.eval, AffineParity.evalZ2, AffineParity.evalVec, chi]
  exact hfin p.constBit (∑ i : Fin n, p.coeffs i * cubeToZ2 x i)

/-- Evaluating `chi (cubeToZ2 ρ) x` coincides with `(-1)^{IP_n(x, ρ)}`. -/
theorem chi_cubeToZ2_eq_ip {n : Nat} (ρ x : Cube n) :
    chi (cubeToZ2 ρ) x = if innerProdBool n x ρ then -1 else 1 := by
  have hcomm : (∑ i : Fin n, cubeToZ2 ρ i * cubeToZ2 x i) = innerProdZ2 n x ρ := by
    dsimp [innerProdZ2]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  dsimp only [chi, innerProdBool]
  rw [hcomm]
  rcases zmod2_eq_zero_or_one (innerProdZ2 n x ρ) with h | h <;> simp [h]

private def flipAt {n : Nat} (i₀ : Fin n) (x : Cube n) : Cube n :=
  fun i => if i = i₀ then !(x i) else x i

private def flipAtEquiv {n : Nat} (i₀ : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i₀
  invFun := flipAt i₀
  left_inv x := by
    ext i
    dsimp [flipAt]
    split_ifs <;> simp
  right_inv x := by
    ext i
    dsimp [flipAt]
    split_ifs <;> simp

/-- Orthogonality of `{±1}` characters over the Boolean cube:
`∑ x : Cube n, chi α x = if α = 0 then 2^n else 0`. -/
theorem sum_chi_eq_ite {n : Nat} (α : Fin n → ZMod 2) :
    ∑ x : Cube n, chi α x = if α = 0 then (2 ^ n : ℚ) else 0 := by
  by_cases hα : α = 0
  · subst hα
    simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  · simp only [hα, ↓reduceIte]
    have hex : ∃ i₀ : Fin n, α i₀ ≠ 0 := by
      by_contra hno
      apply hα
      ext i
      by_contra hi
      exact hno ⟨i, hi⟩
    rcases hex with ⟨i₀, hi₀⟩
    have hi1 : α i₀ = 1 := by
      rcases zmod2_eq_zero_or_one (α i₀) with h0 | h1
      · exact False.elim (hi₀ h0)
      · exact h1
    have hflip (x : Cube n) : chi α (flipAt i₀ x) = - chi α x := by
      have hdot : (∑ i : Fin n, α i * cubeToZ2 (flipAt i₀ x) i) =
          1 + ∑ i : Fin n, α i * cubeToZ2 x i := by
        have hdiff : ∀ i : Fin n, α i * cubeToZ2 (flipAt i₀ x) i =
            α i * cubeToZ2 x i + (if i = i₀ then 1 else 0) := by
          intro i
          by_cases hi : i = i₀
          · subst hi
            simp only [flipAt, ↓reduceIte, cubeToZ2, bitToZ2_not, hi1, one_mul]
            ring
          · simp [flipAt, hi, cubeToZ2]
        simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      dsimp only [chi]
      rw [hdot]
      generalize (∑ i : Fin n, α i * cubeToZ2 x i) = s
      rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
        simp [show (1 : ZMod 2) + 1 = 0 from by decide]
    have hsymm : (∑ x : Cube n, chi α (flipAt i₀ x)) = ∑ x : Cube n, chi α x :=
      Equiv.sum_comp (flipAtEquiv i₀) (chi α)
    have hneg : (∑ x : Cube n, chi α (flipAt i₀ x)) = - ∑ x : Cube n, chi α x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => hflip x
    linarith

/-- Pairwise orthogonality of `{±1}` characters:
`∑ x : Cube n, chi α x * chi β x = if α = β then 2^n else 0`. -/
theorem sum_chi_mul_eq_ite {n : Nat} (α β : Fin n → ZMod 2) :
    ∑ x : Cube n, chi α x * chi β x = if α = β then (2 ^ n : ℚ) else 0 := by
  have heq : (∑ x : Cube n, chi α x * chi β x) = ∑ x : Cube n, chi (α + β) x :=
    Finset.sum_congr rfl fun x _ => chi_mul α β x
  rw [heq, sum_chi_eq_ite]
  have hiff : α + β = 0 ↔ α = β := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      rcases zmod2_eq_zero_or_one (α i) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (β i) with hb | hb <;>
        simp_all [show (1 : ZMod 2) + 1 = 0 from by decide]
    · rintro rfl
      ext i
      rcases zmod2_eq_zero_or_one (α i) with ha | ha <;>
        simp [ha, show (1 : ZMod 2) + 1 = 0 from by decide]
  rw [if_congr hiff rfl rfl]

/-- For every nonzero `ρ : Cube n`, exactly `2^(n - 1)` inputs `x` satisfy `IP_n(x, ρ) = b`. -/
theorem card_innerProdBool_slice_eq {n : Nat} (hn : 1 ≤ n) {ρ : Cube n}
    (hρ : cubeToZ2 ρ ≠ 0) (b : Bool) :
    (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = b)).card = 2 ^ (n - 1) := by
  have hsum0 : ∑ x : Cube n, chi (cubeToZ2 ρ) x = 0 := by
    simp [sum_chi_eq_ite, hρ]
  let A := Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = true)
  let B := Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = false)
  have hpart : A.card + B.card = 2 ^ n := by
    have hu : A ∪ B = Finset.univ := by
      ext x
      cases hx : innerProdBool n x ρ <;> simp [A, B, hx]
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
      rw [hxA] at hxB
      cases hxB
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hdiff : (B.card : ℚ) - (A.card : ℚ) = 0 := by
    have hsplit : (∑ x : Cube n, chi (cubeToZ2 ρ) x) =
        (∑ x ∈ B, chi (cubeToZ2 ρ) x) + (∑ x ∈ A, chi (cubeToZ2 ρ) x) := by
      have hu : B ∪ A = Finset.univ := by
        ext x
        cases hx : innerProdBool n x ρ <;> simp [A, B, hx]
      have hd : Disjoint B A := by
        rw [Finset.disjoint_left]
        intro x hxB hxA
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
        rw [hxA] at hxB
        cases hxB
      rw [← hu, Finset.sum_union hd]
    have hB : ∑ x ∈ B, chi (cubeToZ2 ρ) x = (B.card : ℚ) := by
      have hc : ∀ x ∈ B, chi (cubeToZ2 ρ) x = 1 := fun x hx => by
        rw [chi_cubeToZ2_eq_ip, (Finset.mem_filter.mp hx).2]
        rfl
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hA : ∑ x ∈ A, chi (cubeToZ2 ρ) x = -(A.card : ℚ) := by
      have hc : ∀ x ∈ A, chi (cubeToZ2 ρ) x = -1 := fun x hx => by
        rw [chi_cubeToZ2_eq_ip, (Finset.mem_filter.mp hx).2]
        rfl
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hAB : A.card = B.card := by exact_mod_cast (by linarith : (A.card : ℚ) = B.card)
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have := Nat.sub_add_cancel hn
    conv_lhs => rw [← this, pow_succ']
  dsimp only [A, B] at hpart hAB
  cases b <;> omega

/-- For `n ≥ 1` and both polarities `b ∈ {false, true}`, at least `2^(2n) / 4` inputs `z`
satisfy `IP_n(z) = b`. -/
theorem card_innerProdCube_eq_ge_quarter {n : Nat} (hn : 1 ≤ n) (b : Bool) :
    2 ^ (2 * n) ≤
      4 * (Finset.univ.filter (fun z : Cube (2 * n) => innerProdCube n z = b)).card ∧
    0 < (Finset.univ.filter (fun z : Cube (2 * n) => innerProdCube n z = b)).card := by
  have hbij : (Finset.univ.filter (fun z : Cube (2 * n) => innerProdCube n z = b)).card =
      ∑ ρ : Cube n,
        (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = b)).card := by
    have hsum : (∑ ρ : Cube n,
        (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = b)).card) =
        (Finset.univ.filter (fun p : Cube n × Cube n => innerProdBool n p.1 p.2 = b)).card := by
      rw [Finset.card_filter]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    apply Finset.card_bij (fun z _ => (splitLeft z, splitRight z))
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz
    · intro z₁ _ z₂ _ hEq
      have h1 : splitLeft z₁ = splitLeft z₂ := congrArg Prod.fst hEq
      have h2 : splitRight z₁ = splitRight z₂ := congrArg Prod.snd hEq
      rw [← joinCube_splitLeft_splitRight z₁, ← joinCube_splitLeft_splitRight z₂, h1, h2]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨joinCube p.1 p.2, ?_, Prod.ext (splitLeft_joinCube p.1 p.2)
        (splitRight_joinCube p.1 p.2)⟩
      simpa [Finset.mem_filter] using hp
  have hsum_lb : (2 ^ n - 1) * 2 ^ (n - 1) ≤
      ∑ ρ : Cube n,
        (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = b)).card := by
    let nz : Finset (Cube n) := Finset.univ.erase (fun _ => false)
    have hle : ∑ ρ ∈ nz, (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = b)).card ≤
        ∑ ρ : Cube n, (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = b)).card :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hconst : ∀ ρ ∈ nz,
        (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = b)).card = 2 ^ (n - 1) := by
      intro ρ hρ
      apply card_innerProdBool_slice_eq hn
      intro h0
      apply (Finset.mem_erase.mp hρ).1
      have := congrArg z2ToCube h0
      rw [z2ToCube_cubeToZ2] at this
      ext i
      simpa [z2ToCube] using congrFun this i
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hle
    have hnz_card : nz.card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    rwa [hnz_card] at hle
  have hquarter : 2 ^ (2 * n) ≤ 4 * ((2 ^ n - 1) * 2 ^ (n - 1)) := by
    have hp1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have := Nat.sub_add_cancel hn
      conv_lhs => rw [← this, pow_succ']
    have hle1 : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by omega
    have hmul : 2 ^ (n - 1) * 2 ^ (n - 1) ≤ (2 ^ n - 1) * 2 ^ (n - 1) :=
      Nat.mul_le_mul_right _ hle1
    have h2n : 4 * (2 ^ (n - 1) * 2 ^ (n - 1)) = 2 ^ (2 * n) := by
      rw [← pow_add, show (n - 1) + (n - 1) = 2 * n - 2 by omega]
      have h2ge : 2 ≤ 2 * n := by omega
      have hsub : 2 * n - 2 + 2 = 2 * n := Nat.sub_add_cancel h2ge
      calc 4 * 2 ^ (2 * n - 2) = 2 ^ 2 * 2 ^ (2 * n - 2) := by norm_num
        _ = 2 ^ (2 + (2 * n - 2)) := (pow_add 2 2 _).symm
        _ = 2 ^ (2 * n) := by rw [Nat.add_comm 2 _, hsub]
    omega
  have hpos_pow : 0 < 2 ^ (2 * n) := Nat.pow_pos (by decide)
  rw [hbij]
  omega

/-! ## Section 2: One-Sided Discriminator Lemma (`Claim 2.1`) -/

/-- A depth-3 `ParityDNF (2 * n)` is a one-sided `eps`-discriminator for `IP_n` at polarity `b`
if it evaluates to `true` on every input with `IP_n z = b` and rejects at least an `eps`
fraction of inputs with `IP_n z = !b`. -/
def IsOneSidedDiscriminator (n : Nat) (b : Bool) (C : ParityDNF (2 * n)) (eps : ℚ) : Prop :=
  (∀ z : Cube (2 * n), innerProdCube n z = b → C.eval z = true) ∧
  eps * ((Finset.univ.filter (fun z : Cube (2 * n) => innerProdCube n z = !b)).card : ℚ) ≤
    ((Finset.univ.filter (fun z : Cube (2 * n) =>
      innerProdCube n z = !b ∧ C.eval z = false)).card : ℚ)

private theorem exists_discriminator_of_topIsAnd {n : Nat} (hn : 1 ≤ n)
    (C : ParityANDORDepth4 (2 * n)) (htop : C.topIsAnd = true) (b : Bool)
    (heval : ∀ z : Cube (2 * n), C.eval z = (if b then innerProdCube n z else !innerProdCube n z)) :
    2 ≤ C.size ∧ ∃ D : ParityDNF (2 * n),
      D.terms.length + 1 ≤ C.size ∧
      D.parities.length + 1 ≤ C.size ∧
      IsOneSidedDiscriminator n b D (1 / (C.size : ℚ)) := by
  let B := Finset.univ.filter (fun z : Cube (2 * n) => innerProdCube n z = !b)
  have hB_pos : 0 < B.card := (card_innerProdCube_eq_ge_quarter hn (!b)).2
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hB_pos
  have hz0_ip : innerProdCube n z0 = !b := (Finset.mem_filter.mp hz0).2
  have hz0_C : C.eval z0 = false := by
    rw [heval z0, hz0_ip]
    cases b <;> rfl
  have hl3_ne : C.level3Gates ≠ [] := by
    intro hemp
    have he : C.eval z0 = true := by simp [ParityANDORDepth4.eval, htop, hemp]
    rw [hz0_C] at he
    cases he
  have hm_pos : 1 ≤ C.level3Gates.length := by
    cases h : C.level3Gates with
    | nil => exact False.elim (hl3_ne h)
    | cons _ _ => simp
  have hC_ge2 : 2 ≤ C.size := by
    simp only [ParityANDORDepth4.size]
    omega
  have hcover : ∀ z ∈ B, ∃ i : Fin C.level3Gates.length, (C.subcircuitDNF i).eval z = false := by
    intro z hz
    have hzip : innerProdCube n z = !b := (Finset.mem_filter.mp hz).2
    have hzC : C.eval z = false := by
      rw [heval z, hzip]
      cases b <;> rfl
    dsimp only [ParityANDORDepth4.eval] at hzC
    simp only [htop, ↓reduceIte] at hzC
    have hnot : ¬ C.level3Gates.all (fun l3 => l3.any fun g2 =>
        (C.level2Gates[g2.val]).all fun j => (C.parities[j.val]).eval z) = true := by
      rw [hzC]
      decide
    rw [List.all_eq_true] at hnot
    push Not at hnot
    rcases hnot with ⟨l3, hl3_mem, hl3_false⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hl3_mem
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    rw [C.eval_subcircuitDNF]
    cases h : C.level3Gates[idx].any (fun g2 =>
        (C.level2Gates[g2.val]).all fun j => (C.parities[j.val]).eval z)
    · rfl
    · exact False.elim (hl3_false h)
  have hsub : B ⊆ Finset.univ.biUnion
      (fun i : Fin C.level3Gates.length => B.filter (fun z => (C.subcircuitDNF i).eval z = false)) := by
    intro z hz
    rcases hcover z hz with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hz, hi⟩⟩
  have hsum_ge : B.card ≤ ∑ i : Fin C.level3Gates.length,
      (B.filter (fun z => (C.subcircuitDNF i).eval z = false)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hmax : ∃ i : Fin C.level3Gates.length,
      B.card ≤ C.level3Gates.length *
        (B.filter (fun z => (C.subcircuitDNF i).eval z = false)).card := by
    by_contra hno
    push Not at hno
    have hlt_sum : ∑ i : Fin C.level3Gates.length,
        C.level3Gates.length *
          (B.filter (fun z => (C.subcircuitDNF i).eval z = false)).card <
        ∑ _i : Fin C.level3Gates.length, B.card :=
      Finset.sum_lt_sum (fun i _ => (hno i).le) ⟨⟨0, hm_pos⟩, Finset.mem_univ _, hno _⟩
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
    have hmul_le : C.level3Gates.length * B.card ≤
        C.level3Gates.length * ∑ i : Fin C.level3Gates.length,
          (B.filter (fun z => (C.subcircuitDNF i).eval z = false)).card :=
      Nat.mul_le_mul_left _ hsum_ge
    omega
  rcases hmax with ⟨i, hi_card⟩
  refine ⟨hC_ge2, C.subcircuitDNF i, (C.subcircuitDNF_bounds i).2.1,
    (C.subcircuitDNF_bounds i).2.2, ?_⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    have hzC : C.eval z = true := by
      rw [heval z, hz]
      cases b <;> rfl
    dsimp only [ParityANDORDepth4.eval] at hzC
    simp only [htop, ↓reduceIte, List.all_eq_true] at hzC
    rw [C.eval_subcircuitDNF]
    exact hzC C.level3Gates[i.val] (List.getElem_mem i.isLt)
  · have hm_le_size : C.level3Gates.length ≤ C.size := by
      simp [ParityANDORDepth4.size]; omega
    have hC_pos : (0 : ℚ) < (C.size : ℚ) := by exact_mod_cast (by omega : 0 < C.size)
    have hnat : B.card ≤ C.size *
        (Finset.univ.filter (fun z : Cube (2 * n) =>
          innerProdCube n z = !b ∧ (C.subcircuitDNF i).eval z = false)).card := by
      have hfeq : B.filter (fun z => (C.subcircuitDNF i).eval z = false) =
          Finset.univ.filter (fun z : Cube (2 * n) =>
            innerProdCube n z = !b ∧ (C.subcircuitDNF i).eval z = false) := by
        ext z
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hfeq]
      exact le_trans hi_card (Nat.mul_le_mul_right _ hm_le_size)
    have hq : (B.card : ℚ) ≤ (C.size : ℚ) *
        ((Finset.univ.filter (fun z : Cube (2 * n) =>
          innerProdCube n z = !b ∧ (C.subcircuitDNF i).eval z = false)).card : ℚ) := by
      exact_mod_cast hnat
    rw [one_div, inv_mul_le_iff₀ hC_pos]
    exact hq

/-- **CGJWX Claim 2.1 (Depth-3 One-Sided Discriminator Extraction, Both Top-Gate Polarities):**
Every depth-4 `ParityANDORDepth4 (2 * n)` (`1 ≤ n`) computing `IP_n` has size `≥ 2` and admits
a `ParityDNF (2 * n)` discriminator `D` of polarity `b` (`true` for top-`AND`, `false` for
top-`OR` via `C.negate`) with error parameter `1 / C.size`, `D.terms.length + 1 ≤ C.size`, and
`D.parities.length + 1 ≤ C.size`. -/
theorem cgjwx_claim21_discriminator_of_depth4 {n : Nat} (hn : 1 ≤ n)
    (C : ParityANDORDepth4 (2 * n))
    (hcomp : ∀ z : Cube (2 * n), C.eval z = innerProdCube n z) :
    2 ≤ C.size ∧ ∃ (b : Bool) (D : ParityDNF (2 * n)),
      D.terms.length + 1 ≤ C.size ∧
      D.parities.length + 1 ≤ C.size ∧
      IsOneSidedDiscriminator n b D (1 / (C.size : ℚ)) := by
  cases htop : C.topIsAnd
  · have hcomp_neg : ∀ z : Cube (2 * n), C.negate.eval z = !innerProdCube n z := fun z => by
      rw [C.eval_negate, hcomp z]
    have htop_neg : C.negate.topIsAnd = true := by
      simp [ParityANDORDepth4.negate, htop]
    obtain ⟨hsz, D, hterms, hpar, hdisc⟩ :=
      exists_discriminator_of_topIsAnd hn C.negate htop_neg false hcomp_neg
    rw [C.size_negate] at hsz hterms hpar hdisc
    exact ⟨hsz, false, D, hterms, hpar, hdisc⟩
  · obtain ⟨hsz, D, hterms, hpar, hdisc⟩ :=
      exists_discriminator_of_topIsAnd hn C htop true fun z => by
        simp [hcomp z]
    exact ⟨hsz, true, D, hterms, hpar, hdisc⟩

/-! ## Section 3: `S`-Degree Concentration (`Claim 2.6`) & Moment Matching (`Lemma 2.7`) -/

/-- The set of all `𝔽₂`-linear combinations of at most `k` vectors from `S` (including `0`,
which corresponds to the empty sum). -/
def withinSDegree {n : Nat} (S : Finset (Fin n → ZMod 2)) (k : Nat) :
    Finset (Fin n → ZMod 2) :=
  (Fintype.piFinset (fun _ : Fin k => insert (0 : Fin n → ZMod 2) S)).image
    (fun f => ∑ j : Fin k, f j)

/-- Zero vector `0` always belongs to `withinSDegree S k` (`0`-sum case). -/
theorem zero_mem_withinSDegree {n : Nat} (S : Finset (Fin n → ZMod 2)) (k : Nat) :
    (0 : Fin n → ZMod 2) ∈ withinSDegree S k := by
  refine Finset.mem_image.mpr ⟨fun _ => 0, ?_, ?_⟩
  · exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_insert_self _ _
  · simp

private theorem fin_sum_dite_lt {α : Type*} [AddCommMonoid α] {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) (f : Fin k₁ → α) :
    (∑ j : Fin k₂, if h : j.val < k₁ then f ⟨j.val, h⟩ else 0) = ∑ j : Fin k₁, f j := by
  induction k₂, hk using Nat.le_induction with
  | base =>
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.isLt]
  | succ m hm ih =>
      rw [Fin.sum_univ_castSucc]
      have hrest : (∑ j : Fin m, if h : (Fin.castSucc j).val < k₁
          then f ⟨(Fin.castSucc j).val, h⟩ else 0) = ∑ j : Fin k₁, f j :=
        (Finset.sum_congr rfl fun j _ => rfl).trans ih
      have hlast : ¬ (Fin.last m).val < k₁ := by
        change ¬ m < k₁
        omega
      have hlast_eq : (if h : (Fin.last m).val < k₁
          then f ⟨(Fin.last m).val, h⟩ else 0) = 0 :=
        dite_eq_right_of_eq_false (eq_false hlast)
      rw [hrest, hlast_eq, add_zero]

/-- `withinSDegree S k` is monotone in the degree bound `k`. -/
theorem withinSDegree_mono {n : Nat} (S : Finset (Fin n → ZMod 2)) {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) :
    withinSDegree S k₁ ⊆ withinSDegree S k₂ := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨f, hf, rfl⟩
  have hf_mem := Fintype.mem_piFinset.mp hf
  refine Finset.mem_image.mpr
    ⟨fun j : Fin k₂ => if h : j.val < k₁ then f ⟨j.val, h⟩ else 0, ?_, ?_⟩
  · exact Fintype.mem_piFinset.mpr fun j => by
      by_cases h : j.val < k₁
      · simp [h, hf_mem]
      · simp [h]
  · exact fin_sum_dite_lt hk f

/-- Any list `ps` of elements of `S` has its sum in `withinSDegree S ps.length`. -/
theorem list_sum_mem_withinSDegree {n : Nat} (S : Finset (Fin n → ZMod 2))
    (ps : List (Fin n → ZMod 2)) (hps : ∀ v ∈ ps, v ∈ S) :
    ps.sum ∈ withinSDegree S ps.length := by
  refine Finset.mem_image.mpr ⟨fun j : Fin ps.length => ps[j.val], ?_, ?_⟩
  · exact Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_insert_of_mem (hps _ (List.getElem_mem j.isLt))
  · induction ps with
    | nil => simp
    | cons a rest ih =>
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
          Fin.val_succ, List.getElem_cons_succ, List.sum_cons]
        congr 1
        exact ih (fun v hv => hps v (List.mem_cons_of_mem a hv))

/-- Cardinality ceiling: `|withinSDegree S k| ≤ (S.card + 1) ^ k`. -/
theorem card_withinSDegree_le {n : Nat} (S : Finset (Fin n → ZMod 2)) (k : Nat) :
    (withinSDegree S k).card ≤ (S.card + 1) ^ k := by
  calc (withinSDegree S k).card
      ≤ (Fintype.piFinset (fun _ : Fin k => insert (0 : Fin n → ZMod 2) S)).card :=
        Finset.card_image_le
    _ = (insert (0 : Fin n → ZMod 2) S).card ^ k := by
        rw [Fintype.card_piFinset_const]
    _ ≤ (S.card + 1) ^ k :=
        Nat.pow_le_pow_left (Finset.card_insert_le _ _) k

/-- **CGJWX Claim 2.6 (`S`-Degree Concentration Under Random `y`-Restrictions, `2 ≤ s` Guard):**
For `2 ≤ s` and `|S| + 1 ≤ s`, at most `2 ^ (n / 2)` vectors in `𝔽₂^n` lie in
`withinSDegree S (n / (2 * Nat.clog 2 s))`. -/
theorem cgjwx_claim26_sdegree_concentration {n s : Nat} (hs : 2 ≤ s)
    (S : Finset (Fin n → ZMod 2)) (hS : S.card + 1 ≤ s) :
    (withinSDegree S (n / (2 * Nat.clog 2 s))).card ≤ 2 ^ (n / 2) := by
  let k := n / (2 * Nat.clog 2 s)
  have hclog_pos : 0 < Nat.clog 2 s := Nat.clog_pos Nat.one_lt_two (by omega)
  have hs_le : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog Nat.one_lt_two s
  have hk_mul : k * Nat.clog 2 s ≤ n / 2 := by
    have hmul : k * (2 * Nat.clog 2 s) ≤ n := Nat.div_mul_le_self n (2 * Nat.clog 2 s)
    have hmul2 : 2 * (k * Nat.clog 2 s) ≤ n := by linarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
  calc (withinSDegree S k).card
      ≤ (S.card + 1) ^ k := card_withinSDegree_le S k
    _ ≤ s ^ k := Nat.pow_le_pow_left hS k
    _ ≤ (2 ^ Nat.clog 2 s) ^ k := Nat.pow_le_pow_left hs_le k
    _ = 2 ^ (k * Nat.clog 2 s) := by rw [← pow_mul, Nat.mul_comm k _]
    _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by decide) hk_mul

private def listTermProd {n : Nat} (ps : List (AffineParity n)) (x : Cube n) : ℚ :=
  ∏ j : Fin ps.length, boolToField ℚ (ps[j.val].eval x)

private theorem listTermProd_cons {n : Nat} (p : AffineParity n)
    (ps : List (AffineParity n)) (x : Cube n) :
    listTermProd (p :: ps) x = boolToField ℚ (p.eval x) * listTermProd ps x := by
  simp [listTermProd, Fin.prod_univ_succ]

private theorem listTermProd_append {n : Nat} (ps₁ ps₂ : List (AffineParity n)) (x : Cube n) :
    listTermProd (ps₁ ++ ps₂) x = listTermProd ps₁ x * listTermProd ps₂ x := by
  induction ps₁ with
  | nil => simp [listTermProd]
  | cons p rest ih =>
      rw [List.cons_append, listTermProd_cons, listTermProd_cons, ih, mul_assoc]

private theorem listTermProd_eq_evalTerm {n : Nat} (C : ParityDNF n)
    (t : List (Fin C.parities.length)) (x : Cube n) :
    listTermProd (t.map fun j => C.parities[j.val]) x = boolToField ℚ (C.evalTerm t x) := by
  induction t with
  | nil => simp [listTermProd, ParityDNF.evalTerm]
  | cons j rest ih =>
      simp only [List.map_cons, listTermProd_cons, ParityDNF.evalTerm, List.all_cons]
      rw [show (C.parities[j.val].eval x && List.all rest fun j => C.parities[j.val].eval x) =
          (C.parities[j.val].eval x && C.evalTerm rest x) from rfl, ih]
      cases C.parities[j.val].eval x <;> cases C.evalTerm rest x <;> simp

private theorem mem_withinSDegree_add_of_sum_mem {n : Nat} {S : Finset (Fin n → ZMod 2)}
    {α v : Fin n → ZMod 2} {k : Nat} (hv : v ∈ S) (hsum : α + v ∈ withinSDegree S k) :
    α ∈ withinSDegree S (k + 1) := by
  rcases Finset.mem_image.mp hsum with ⟨f, hf, hfeq⟩
  have hf_mem := Fintype.mem_piFinset.mp hf
  refine Finset.mem_image.mpr ⟨Fin.cons v f, ?_, ?_⟩
  · exact Fintype.mem_piFinset.mpr fun j => by
      cases j using Fin.cases with
      | zero => exact Finset.mem_insert_of_mem hv
      | succ j' => exact hf_mem j'
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hfeq]
    ext i
    simp only [Pi.add_apply]
    rcases zmod2_eq_zero_or_one (α i) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (v i) with hv' | hv' <;>
      simp [ha, hv', show (1 : ZMod 2) + 1 = 0 from by decide]

private theorem sum_listTermProd_chi_eq_zero {n : Nat} (S : Finset (Fin n → ZMod 2)) :
    ∀ (ps : List (AffineParity n)) (_hps : ∀ p ∈ ps, p.coeffs ∈ S)
      (α : Fin n → ZMod 2) (_hα : α ∉ withinSDegree S ps.length),
      ∑ x : Cube n, listTermProd ps x * chi α x = 0 := by
  intro ps hps α hα
  induction ps generalizing α with
  | nil =>
      have hα0 : α ≠ 0 := fun h0 => hα (h0 ▸ zero_mem_withinSDegree S 0)
      have hsimp : (∑ x : Cube n, listTermProd ([] : List (AffineParity n)) x * chi α x) =
          ∑ x : Cube n, chi α x := by
        refine Finset.sum_congr rfl fun x _ => by simp [listTermProd]
      simp [hsimp, sum_chi_eq_ite, hα0]
  | cons p rest ih =>
      have hpS : p.coeffs ∈ S := hps p List.mem_cons_self
      have hrestS : ∀ q ∈ rest, q.coeffs ∈ S := fun q hq => hps q (List.mem_cons_of_mem p hq)
      have hα1 : α ∉ withinSDegree S rest.length := fun hm =>
        hα (withinSDegree_mono S (Nat.le_succ _) hm)
      have hα2 : α + p.coeffs ∉ withinSDegree S rest.length := fun hm =>
        hα (mem_withinSDegree_add_of_sum_mem hpS hm)
      have hdecomp : ∀ x : Cube n, listTermProd (p :: rest) x * chi α x =
          (1 / 2 : ℚ) * (listTermProd rest x * chi α x) -
            (constSign p.constBit / 2) * (listTermProd rest x * chi (α + p.coeffs) x) := by
        intro x
        rw [listTermProd_cons, boolToField_affineParity_eq]
        have hmul := chi_mul p.coeffs α x
        rw [add_comm p.coeffs α] at hmul
        calc (1 - constSign p.constBit * chi p.coeffs x) / 2 * listTermProd rest x * chi α x
            = (1 / 2 : ℚ) * (listTermProd rest x * chi α x) -
                (constSign p.constBit / 2) * (listTermProd rest x * (chi p.coeffs x * chi α x)) := by
              ring
          _ = (1 / 2 : ℚ) * (listTermProd rest x * chi α x) -
                (constSign p.constBit / 2) * (listTermProd rest x * chi (α + p.coeffs) x) := by
              rw [hmul]
      simp_rw [hdecomp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [ih hrestS α hα1, ih hrestS (α + p.coeffs) hα2]
      ring

/-- Restrict a `ParityDNF (2 * n)` by fixing the `y`-half to `ρ : Cube n`. -/
def restrictDNFRight {n : Nat} (C : ParityDNF (2 * n)) (ρ : Cube n) : ParityDNF n where
  parities := C.parities.map fun p => restrictParityRight p ρ
  terms := C.terms.map (List.map (Fin.cast (by simp)))

/-- Evaluating `restrictDNFRight C ρ` on `x` equals evaluating `C` on `joinCube x ρ`. -/
@[simp] theorem eval_restrictDNFRight {n : Nat} (C : ParityDNF (2 * n)) (ρ x : Cube n) :
    (restrictDNFRight C ρ).eval x = C.eval (joinCube x ρ) := by
  dsimp only [ParityDNF.eval, restrictDNFRight]
  rw [List.any_map]
  refine congrArg (List.any C.terms) ?_
  ext t
  simp only [Function.comp_def, ParityDNF.evalTerm, List.all_map]
  refine congrArg (List.all t) ?_
  ext j
  simp [eval_restrictParityRight]

/-- Active-term count of `restrictDNFRight C ρ` on `x` equals `C.activeCount (joinCube x ρ)`. -/
@[simp] theorem activeCount_restrictDNFRight {n : Nat} (C : ParityDNF (2 * n))
    (ρ x : Cube n) :
    (restrictDNFRight C ρ).activeCount x = C.activeCount (joinCube x ρ) := by
  dsimp only [ParityDNF.activeCount, restrictDNFRight]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  have hlen : C.parities.length = (restrictDNFRight C ρ).parities.length := by
    dsimp only [restrictDNFRight]
    exact (List.length_map _).symm
  have hev : (restrictDNFRight C ρ).evalTerm (t.map (Fin.cast hlen)) x =
      C.evalTerm t (joinCube x ρ) := by
    simp only [ParityDNF.evalTerm, restrictDNFRight, List.all_map, Function.comp_def,
      List.getElem_map, eval_restrictParityRight]
    rfl
  change (if (restrictDNFRight C ρ).evalTerm (t.map (Fin.cast hlen)) x then 1 else 0) =
    if C.evalTerm t (joinCube x ρ) then 1 else 0
  rw [hev]

/-- Left `n`-bit coefficient set `S ⊆ 𝔽₂^n` extracted from the bottom parities of `C`.
Notice `S` depends only on `C`, never on the restriction `ρ`. -/
def leftParityCoeffsFinset {n : Nat} (C : ParityDNF (2 * n)) : Finset (Fin n → ZMod 2) :=
  (C.parities.map fun p => (fun i : Fin n => p.coeffs ⟨i.val, by omega⟩)).toFinset

/-- Cardinality of `leftParityCoeffsFinset C` is at most `C.parities.length`. -/
theorem card_leftParityCoeffsFinset_le {n : Nat} (C : ParityDNF (2 * n)) :
    (leftParityCoeffsFinset C).card ≤ C.parities.length := by
  dsimp only [leftParityCoeffsFinset]
  exact (List.toFinset_card_le _).trans_eq (List.length_map _)

private theorem list_sum_map_bool_eq {α : Type*} (l : List α) (f : α → Bool) :
    ((l.map fun t => if f t then (1 : Nat) else 0).sum : ℚ) =
      ∑ idx : Fin l.length, boolToField ℚ (f l[idx.val]) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons,
        Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ]
      rw [ih]
      cases f a <;> simp

/-- **CGJWX Lemma 2.7 (Low-Order Moment Matching Under Good `y`-Restrictions):**
If every term of `C : ParityDNF (2 * n)` has fan-in `≤ w`, `ρ : Cube n` satisfies
`cubeToZ2 ρ ∉ withinSDegree (leftParityCoeffsFinset C) k`, and `i * w ≤ k`, then for `1 ≤ n`,
the conditional `i`-th moments of `activeCount` over `{x | IP_n(x, ρ) = true}` and
`{x | IP_n(x, ρ) = false}` coincide identically in `ℚ`. -/
theorem cgjwx_lem27_moment_matching {n w k : Nat} (hn : 1 ≤ n)
    (C : ParityDNF (2 * n)) (hw : ∀ t ∈ C.terms, t.length ≤ w)
    (ρ : Cube n) (hgood : cubeToZ2 ρ ∉ withinSDegree (leftParityCoeffsFinset C) k) :
    let A := Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = true)
    let B := Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = false)
    A.Nonempty ∧ B.Nonempty ∧
    A.card = 2 ^ (n - 1) ∧ B.card = 2 ^ (n - 1) ∧
    ∀ i : Nat, i * w ≤ k →
      (∑ x ∈ A, ((C.activeCount (joinCube x ρ) : ℚ) ^ i)) / (A.card : ℚ) =
      (∑ x ∈ B, ((C.activeCount (joinCube x ρ) : ℚ) ^ i)) / (B.card : ℚ) := by
  have hρ_nz : cubeToZ2 ρ ≠ 0 := fun h0 =>
    hgood (h0 ▸ zero_mem_withinSDegree (leftParityCoeffsFinset C) k)
  have hAcard : (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = true)).card =
      2 ^ (n - 1) := card_innerProdBool_slice_eq hn hρ_nz true
  have hBcard : (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = false)).card =
      2 ^ (n - 1) := card_innerProdBool_slice_eq hn hρ_nz false
  have hpow_pos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
  have hAne : (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = true)).Nonempty :=
    Finset.card_pos.mp (hAcard ▸ hpow_pos)
  have hBne : (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = false)).Nonempty :=
    Finset.card_pos.mp (hBcard ▸ hpow_pos)
  refine ⟨hAne, hBne, hAcard, hBcard, fun i hi => ?_⟩
  let D := restrictDNFRight C ρ
  have hD_terms : ∀ t ∈ D.terms, t.length ≤ w := by
    intro t ht
    dsimp only [D, restrictDNFRight] at ht
    rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
    exact (List.length_map _).trans_le (hw t0 ht0)
  have hD_par : ∀ j : Fin D.parities.length,
      D.parities[j.val].coeffs ∈ leftParityCoeffsFinset C := by
    intro j
    have hj_lt : j.val < C.parities.length := by simpa [D, restrictDNFRight] using j.isLt
    have hpar_eq : D.parities[j.val] = restrictParityRight C.parities[j.val] ρ := by
      simp [D, restrictDNFRight]
    rw [hpar_eq]
    dsimp only [restrictParityRight, leftParityCoeffsFinset]
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨C.parities[j.val], List.getElem_mem hj_lt, rfl⟩
  have hact_eq : ∀ x : Cube n,
      (C.activeCount (joinCube x ρ) : ℚ) =
        ∑ idx : Fin D.terms.length, boolToField ℚ (D.evalTerm D.terms[idx.val] x) := by
    intro x
    rw [← activeCount_restrictDNFRight C ρ x]
    exact list_sum_map_bool_eq D.terms (fun t => D.evalTerm t x)
  have hpow_eq : ∀ x : Cube n,
      (C.activeCount (joinCube x ρ) : ℚ) ^ i =
        ∑ f : Fin i → Fin D.terms.length,
          listTermProd ((List.ofFn fun r : Fin i =>
            D.terms[(f r).val].map fun j => D.parities[j.val]).flatten) x := by
    intro x
    rw [hact_eq x]
    have hpow := Finset.sum_pow' (Finset.univ : Finset (Fin D.terms.length))
      (fun idx : Fin D.terms.length => boolToField ℚ (D.evalTerm D.terms[idx.val] x)) i
    have hpi : Fintype.piFinset (fun _ : Fin i => (Finset.univ : Finset (Fin D.terms.length))) =
        Finset.univ := by
      ext f
      simp
    rw [hpow, hpi]
    refine Finset.sum_congr rfl fun f _ => ?_
    clear hact_eq
    have hprod_eq : ∀ (m : Nat) (g : Fin m → Fin D.terms.length),
        (∏ r : Fin m, boolToField ℚ (D.evalTerm D.terms[(g r).val] x)) =
          listTermProd ((List.ofFn fun r : Fin m =>
            D.terms[(g r).val].map fun j => D.parities[j.val]).flatten) x := by
      intro m g
      induction m with
      | zero => simp [listTermProd]
      | succ m ihm =>
          rw [Fin.prod_univ_succ, List.ofFn_succ, List.flatten_cons, listTermProd_append,
            listTermProd_eq_evalTerm, ihm]
    exact hprod_eq i f
  have horth : ∑ x : Cube n, (C.activeCount (joinCube x ρ) : ℚ) ^ i * chi (cubeToZ2 ρ) x = 0 := by
    simp_rw [hpow_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    let ps := (List.ofFn fun r : Fin i =>
      D.terms[(f r).val].map fun j => D.parities[j.val]).flatten
    have hps_len : ps.length ≤ k := by
      have hlen_ofFn : ∀ (m : Nat) (L : Fin m → List (AffineParity n)),
          (∀ r, (L r).length ≤ w) → (List.ofFn L).flatten.length ≤ m * w := by
        intro m L hL
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [List.ofFn_succ, List.flatten_cons, List.length_append, Nat.succ_mul]
            have h1 := hL 0
            have h2 := ihm (fun r => L r.succ) (fun r => hL r.succ)
            omega
      have hsub := hlen_ofFn i (fun r => D.terms[(f r).val].map fun j => D.parities[j.val])
        fun r => by
          rw [List.length_map]
          exact hD_terms _ (List.getElem_mem (f r).isLt)
      exact le_trans hsub hi
    have hps_mem : ∀ p ∈ ps, p.coeffs ∈ leftParityCoeffsFinset C := by
      intro p hp
      rcases List.mem_flatten.mp hp with ⟨l, hl_mem, hp_l⟩
      rcases List.mem_ofFn.mp hl_mem with ⟨r, rfl⟩
      rcases List.mem_map.mp hp_l with ⟨j, _, rfl⟩
      exact hD_par j
    have hgood_ps : cubeToZ2 ρ ∉ withinSDegree (leftParityCoeffsFinset C) ps.length :=
      fun hm => hgood (withinSDegree_mono _ hps_len hm)
    exact sum_listTermProd_chi_eq_zero (leftParityCoeffsFinset C) ps hps_mem _ hgood_ps
  let A := Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = true)
  let B := Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = false)
  have hu : B ∪ A = Finset.univ := by
    ext x
    cases hx : innerProdBool n x ρ <;> simp [A, B, hx]
  have hd : Disjoint B A := by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    rw [hxA] at hxB
    cases hxB
  rw [← hu, Finset.sum_union hd] at horth
  have hBsum : (∑ x ∈ B, (C.activeCount (joinCube x ρ) : ℚ) ^ i * chi (cubeToZ2 ρ) x) =
      ∑ x ∈ B, (C.activeCount (joinCube x ρ) : ℚ) ^ i := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [chi_cubeToZ2_eq_ip, (Finset.mem_filter.mp hx).2]
    norm_num
  have hAsum : (∑ x ∈ A, (C.activeCount (joinCube x ρ) : ℚ) ^ i * chi (cubeToZ2 ρ) x) =
      - ∑ x ∈ A, (C.activeCount (joinCube x ρ) : ℚ) ^ i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [chi_cubeToZ2_eq_ip, (Finset.mem_filter.mp hx).2]
    norm_num
  rw [hBsum, hAsum] at horth
  have hsum_eq : ∑ x ∈ A, (C.activeCount (joinCube x ρ) : ℚ) ^ i =
      ∑ x ∈ B, (C.activeCount (joinCube x ρ) : ℚ) ^ i := by linarith
  rw [hsum_eq, hAcard, hBcard]

/-! ## Section 4: Depth-3 Discriminator Upper Bound (`Lemma 2.2`) & Depth-4 `Ω(n² / log⁶ n)` Theorem -/

/-- **CGJWX Lemma 2.2 (Pure-`ℚ` Chebyshev Bound for Depth-3 One-Sided Discriminators):**
If `C : ParityDNF (2 * n)` (`1 ≤ n`, `2 ≤ s`, `C.terms.length + 1 ≤ s`, `C.parities.length + 1 ≤ s`)
is a one-sided `eps`-discriminator for `IP_n` at polarity `b` and `w := 4 * Nat.clog 2 n ≤ 2 * n`,
then letting `C' := C.codimTrim w`, `s₀ := C'.terms.length`, `k := n / (2 * Nat.clog 2 s)`, and
`d := k / w`, we have `1 ≤ s₀ ≤ s - 1` and
`eps ≤ 4 / (chebT d).eval (1 + 1 / (s₀ : ℚ)) + 4 * (C.terms.length : ℚ) / (n : ℚ) ^ 4 + 4 / (2 ^ (n / 2) : ℚ)`. -/
theorem cgjwx_lem22_depth3_discriminator_ub {n s : Nat} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (hw_le : 4 * Nat.clog 2 n ≤ 2 * n)
    (b : Bool) (C : ParityDNF (2 * n))
    (_hC_terms : C.terms.length + 1 ≤ s) (hC_par : C.parities.length + 1 ≤ s)
    {eps : ℚ} (hdisc : IsOneSidedDiscriminator n b C eps) :
    let w := 4 * Nat.clog 2 n
    let s₀ := (C.codimTrim w).terms.length
    let d := n / (2 * Nat.clog 2 s) / w
    1 ≤ s₀ ∧ s₀ ≤ C.terms.length ∧
    eps ≤ 4 / (chebT d).eval (1 + 1 / (s₀ : ℚ)) +
      4 * (C.terms.length : ℚ) / (n : ℚ) ^ 4 + 4 / (2 ^ (n / 2) : ℚ) := by
  let w := 4 * Nat.clog 2 n
  let C' := C.codimTrim w
  let s₀ := C'.terms.length
  let k := n / (2 * Nat.clog 2 s)
  let d := k / w
  have htrim := C.codimTrim_spec w
  rcases htrim with ⟨hC'_par, hC'_len, hC'_fan, hC'_mono, hC'_dis⟩
  have hC'_good : ∀ z : Cube (2 * n), innerProdCube n z = b → C'.eval z = true :=
    fun z hz => hC'_mono z (hdisc.1 z hz)
  have hs₀_pos : 1 ≤ s₀ := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (card_innerProdCube_eq_ge_quarter hn b).2
    have hzb : innerProdCube n z = b := (Finset.mem_filter.mp hz).2
    have hcz : C'.eval z = true := hC'_good z hzb
    by_contra h0
    have hlen0 : C'.terms.length = 0 := by omega
    have hnil : C'.terms = [] := List.eq_nil_of_length_eq_zero hlen0
    have hfalse : C'.eval z = false := by simp [ParityDNF.eval, hnil]
    rw [hcz] at hfalse
    cases hfalse
  refine ⟨hs₀_pos, hC'_len, ?_⟩
  let B := Finset.univ.filter (fun z : Cube (2 * n) => innerProdCube n z = !b)
  have hB_quarter := card_innerProdCube_eq_ge_quarter hn (!b)
  have hB_pos : (0 : ℚ) < (B.card : ℚ) := by exact_mod_cast hB_quarter.2
  let Dis := Finset.univ.filter (fun z : Cube (2 * n) => C.eval z ≠ C'.eval z)
  let Bzero := Finset.univ.filter (fun z : Cube (2 * n) => innerProdCube n z = !b ∧ C.eval z = false)
  let B'zero := Finset.univ.filter (fun z : Cube (2 * n) => innerProdCube n z = !b ∧ C'.eval z = false)
  have hsub_zero : Bzero ⊆ B'zero ∪ Dis := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨_, hzip, hzC⟩
    by_cases hzC' : C'.eval z = false
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzip, hzC'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, by rw [hzC]; exact fun h => hzC' h.symm⟩)
  have hcard_zero : Bzero.card ≤ B'zero.card + Dis.card :=
    (Finset.card_le_card hsub_zero).trans (Finset.card_union_le _ _)
  have hDis_n4 : Dis.card * n ^ 4 ≤ C.terms.length * 2 ^ (2 * n) := by
    have hn_pow : n ^ 4 ≤ 2 ^ w := by
      have hn_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog Nat.one_lt_two n
      calc n ^ 4 ≤ (2 ^ Nat.clog 2 n) ^ 4 := Nat.pow_le_pow_left hn_le 4
        _ = 2 ^ w := by rw [← pow_mul]; dsimp [w]; ring_nf
    calc Dis.card * n ^ 4
        ≤ (C.terms.length * 2 ^ (2 * n - w)) * 2 ^ w :=
          Nat.mul_le_mul hC'_dis hn_pow
      _ = C.terms.length * (2 ^ (2 * n - w) * 2 ^ w) := Nat.mul_assoc _ _ _
      _ = C.terms.length * 2 ^ (2 * n) := by
          rw [← pow_add, Nat.sub_add_cancel hw_le]
  have hDis_frac : (Dis.card : ℚ) / (B.card : ℚ) ≤ 4 * (C.terms.length : ℚ) / (n : ℚ) ^ 4 := by
    have hn4_pos : (0 : ℚ) < (n : ℚ) ^ 4 := by positivity
    have h2n_pos : (0 : ℚ) < (2 ^ (2 * n) : ℚ) := by positivity
    have hB4 : (2 ^ (2 * n) : ℚ) ≤ 4 * (B.card : ℚ) := by exact_mod_cast hB_quarter.1
    have hD_q : (Dis.card : ℚ) * (n : ℚ) ^ 4 ≤ (C.terms.length : ℚ) * (2 ^ (2 * n) : ℚ) := by
      exact_mod_cast hDis_n4
    calc (Dis.card : ℚ) / (B.card : ℚ)
        ≤ (Dis.card : ℚ) / ((2 ^ (2 * n) : ℚ) / 4) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          linarith
      _ = 4 * (Dis.card : ℚ) / (2 ^ (2 * n) : ℚ) := by ring
      _ ≤ 4 * (C.terms.length : ℚ) / (n : ℚ) ^ 4 := by
          rw [div_le_div_iff₀ h2n_pos hn4_pos]
          linarith
  -- Split B'zero over y-restrictions ρ : Cube n via joinCubeEquiv.
  let fiber (ρ : Cube n) : Finset (Cube n) :=
    Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = !b ∧ C'.eval (joinCube x ρ) = false)
  have hB'zero_sum : B'zero.card = ∑ ρ : Cube n, (fiber ρ).card := by
    rw [Finset.card_filter]
    have hsum_cube : (∑ z : Cube (2 * n), if innerProdCube n z = !b ∧ C'.eval z = false then 1 else 0) =
        ∑ p : Cube n × Cube n,
          if innerProdCube n (joinCube p.1 p.2) = !b ∧ C'.eval (joinCube p.1 p.2) = false then 1 else 0 :=
      (Equiv.sum_comp (joinCubeEquiv n) _).symm
    rw [hsum_cube, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => by simp
  let S := leftParityCoeffsFinset C'
  have hS_card : S.card + 1 ≤ s := by
    have h1 : S.card ≤ C'.parities.length := card_leftParityCoeffsFinset_le C'
    rw [hC'_par] at h1
    omega
  let BadSet := withinSDegree S k
  have hBadSet_card : BadSet.card ≤ 2 ^ (n / 2) :=
    cgjwx_claim26_sdegree_concentration hs S hS_card
  let Tval : ℚ := (chebT d).eval (1 + 1 / (s₀ : ℚ))
  have hTval_ge1 : 1 ≤ Tval := chebT_eval_ge_one (by
    have hs0_pos_q : (0 : ℚ) < (s₀ : ℚ) := by exact_mod_cast hs₀_pos
    have : (0 : ℚ) ≤ 1 / (s₀ : ℚ) := div_nonneg zero_le_one hs0_pos_q.le
    linarith)
  have hTval_pos : 0 < Tval := by linarith
  have hgood_bound : ∀ ρ : Cube n, cubeToZ2 ρ ∉ BadSet →
      ((fiber ρ).card : ℚ) ≤ (2 ^ (n - 1) : ℚ) * (2 / Tval) := by
    intro ρ hgood
    have hm := cgjwx_lem27_moment_matching hn C' hC'_fan ρ hgood
    rcases hm with ⟨hAne, hBne, hAc, hBc, hmom⟩
    let Xset := Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = b)
    let Yset := Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = !b)
    have hX_ne : Xset.Nonempty := by cases b <;> assumption
    have hY_ne : Yset.Nonempty := by cases b <;> assumption
    have hX_card : Xset.card = 2 ^ (n - 1) := by cases b <;> assumption
    have hY_card : Yset.card = 2 ^ (n - 1) := by cases b <;> assumption
    have hmom_XY : ∀ j ∈ Finset.Icc 1 d,
        (∑ x ∈ Xset, (C'.activeCount (joinCube x ρ) : ℚ) ^ j) / (Xset.card : ℚ) =
        (∑ y ∈ Yset, (C'.activeCount (joinCube y ρ) : ℚ) ^ j) / (Yset.card : ℚ) := by
      intro j hj
      have hj_le : j ≤ d := (Finset.mem_Icc.mp hj).2
      have hjw : j * w ≤ k :=
        le_trans (Nat.mul_le_mul_right w hj_le) (Nat.div_mul_le_self k w)
      have heq := hmom j hjw
      cases b
      · exact heq.symm
      · exact heq
    have hX0 : (Xset.filter (fun x => C'.activeCount (joinCube x ρ) = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx h0
      have hzip : innerProdCube n (joinCube x ρ) = b := by
        simpa [Xset] using (Finset.mem_filter.mp hx).2
      have hc1 : C'.eval (joinCube x ρ) = true := hC'_good (joinCube x ρ) hzip
      have hc0 : C'.eval (joinCube x ρ) = false :=
        (C'.eval_eq_false_iff_activeCount_zero _).mpr h0
      rw [hc1] at hc0
      cases hc0
    have hbound := cgjwx_moment_matching_sample_bound hs₀_pos Xset Yset hX_ne hY_ne
      (fun x => C'.activeCount (joinCube x ρ))
      (fun y => C'.activeCount (joinCube y ρ))
      (fun x _ => C'.activeCount_le_terms_length _)
      (fun y _ => C'.activeCount_le_terms_length _)
      hmom_XY
    dsimp only at hbound
    rw [hX0] at hbound
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_add] at hbound
    have hY_filter : Yset.filter (fun y => C'.activeCount (joinCube y ρ) = 0) = fiber ρ := by
      ext y
      simp only [Yset, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        C'.eval_eq_false_iff_activeCount_zero]
    rw [hY_filter, hY_card] at hbound
    have h2pos : (0 : ℚ) < ((2 ^ (n - 1) : Nat) : ℚ) := by positivity
    have hbound2 : ((fiber ρ).card : ℚ) / ((2 ^ (n - 1) : Nat) : ℚ) ≤ 2 / Tval := by
      simpa [Tval] using hbound
    rw [div_le_iff₀ h2pos, mul_comm] at hbound2
    simpa [Nat.cast_pow] using hbound2
  have hbad_bound : ∀ ρ : Cube n,
      ((fiber ρ).card : ℚ) ≤ (2 ^ (n - 1) : ℚ) +
        if cubeToZ2 ρ = 0 then (2 ^ (n - 1) : ℚ) else 0 := by
    intro ρ
    by_cases hρ : cubeToZ2 ρ = 0
    · have hle : (fiber ρ).card ≤ 2 ^ n :=
        (Finset.card_le_univ _).trans_eq (by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
      have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        have := Nat.sub_add_cancel hn
        conv_lhs => rw [← this, pow_succ']
        ring
      have hq : ((fiber ρ).card : ℚ) ≤ (2 ^ (n - 1) : ℚ) + (2 ^ (n - 1) : ℚ) := by
        exact_mod_cast (h2n ▸ hle)
      simpa [hρ] using hq
    · have hle : (fiber ρ).card ≤ 2 ^ (n - 1) := by
        calc (fiber ρ).card
            ≤ (Finset.univ.filter (fun x : Cube n => innerProdBool n x ρ = !b)).card :=
              Finset.card_le_card fun x hx =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
          _ = 2 ^ (n - 1) := card_innerProdBool_slice_eq hn hρ (!b)
      have hq : ((fiber ρ).card : ℚ) ≤ (2 ^ (n - 1) : ℚ) := by exact_mod_cast hle
      simpa [hρ] using hq
  let goodCubes := Finset.univ.filter (fun ρ : Cube n => cubeToZ2 ρ ∉ BadSet)
  let badCubes := Finset.univ.filter (fun ρ : Cube n => cubeToZ2 ρ ∈ BadSet)
  have hsplit_cubes : (B'zero.card : ℚ) =
      (∑ ρ ∈ goodCubes, ((fiber ρ).card : ℚ)) + (∑ ρ ∈ badCubes, ((fiber ρ).card : ℚ)) := by
    rw [hB'zero_sum, Nat.cast_sum]
    have hu : goodCubes ∪ badCubes = Finset.univ := by
      ext ρ
      by_cases h : cubeToZ2 ρ ∈ BadSet <;> simp [goodCubes, badCubes, h]
    have hd : Disjoint goodCubes badCubes := by
      rw [Finset.disjoint_left]
      intro ρ hg hb
      exact (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hb).2
    rw [← hu, Finset.sum_union hd]
  have hsum_good : ∑ ρ ∈ goodCubes, ((fiber ρ).card : ℚ) ≤
      (2 ^ n : ℚ) * (2 ^ (n - 1) : ℚ) * (2 / Tval) := by
    have hg1 : ∑ ρ ∈ goodCubes, ((fiber ρ).card : ℚ) ≤
        ∑ _ρ ∈ goodCubes, (2 ^ (n - 1) : ℚ) * (2 / Tval) :=
      Finset.sum_le_sum fun ρ hρ => hgood_bound ρ (Finset.mem_filter.mp hρ).2
    rw [Finset.sum_const, nsmul_eq_mul] at hg1
    have hgc : (goodCubes.card : ℚ) ≤ (2 ^ n : ℚ) := by
      exact_mod_cast ((Finset.card_le_univ goodCubes).trans_eq (by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]))
    have hnn : 0 ≤ (2 ^ (n - 1) : ℚ) * (2 / Tval) := by positivity
    calc ∑ ρ ∈ goodCubes, ((fiber ρ).card : ℚ)
        ≤ (goodCubes.card : ℚ) * ((2 ^ (n - 1) : ℚ) * (2 / Tval)) := hg1
      _ ≤ (2 ^ n : ℚ) * ((2 ^ (n - 1) : ℚ) * (2 / Tval)) :=
          mul_le_mul_of_nonneg_right hgc hnn
      _ = (2 ^ n : ℚ) * (2 ^ (n - 1) : ℚ) * (2 / Tval) := by ring
  have hbad_card_le : badCubes.card ≤ BadSet.card := by
    calc badCubes.card
        = (badCubes.image cubeToZ2).card :=
          (Finset.card_image_of_injective badCubes (cubeZ2Equiv n).injective).symm
      _ ≤ BadSet.card := Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨ρ, hρ, rfl⟩
          exact (Finset.mem_filter.mp hρ).2
  have hsum_bad : ∑ ρ ∈ badCubes, ((fiber ρ).card : ℚ) ≤
      2 * (2 ^ (n / 2) : ℚ) * (2 ^ (n - 1) : ℚ) := by
    have hb1 : ∑ ρ ∈ badCubes, ((fiber ρ).card : ℚ) ≤
        ∑ ρ ∈ badCubes, ((2 ^ (n - 1) : ℚ) +
          if cubeToZ2 ρ = 0 then (2 ^ (n - 1) : ℚ) else 0) :=
      Finset.sum_le_sum fun ρ _ => hbad_bound ρ
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hb1
    have hzero_le : (∑ ρ ∈ badCubes, if cubeToZ2 ρ = 0 then (2 ^ (n - 1) : ℚ) else 0) ≤
        (2 ^ (n - 1) : ℚ) := by
      have hz_eq : (fun ρ : Cube n => if cubeToZ2 ρ = 0 then (2 ^ (n - 1) : ℚ) else 0) =
          fun ρ : Cube n => if ρ = (fun _ => false) then (2 ^ (n - 1) : ℚ) else 0 := by
        ext ρ
        have hiff : cubeToZ2 ρ = 0 ↔ ρ = (fun _ => false) := by
          constructor
          · intro h0
            have := congrArg z2ToCube h0
            rw [z2ToCube_cubeToZ2] at this
            rw [this]
            ext i
            simp [z2ToCube]
          · intro h
            subst h
            ext i
            simp [cubeToZ2]
        have hzero : cubeToZ2 (fun _ : Fin n => false) = 0 := by
          ext i
          simp [cubeToZ2]
        by_cases hc : cubeToZ2 ρ = 0
        · have hc' : ρ = (fun _ => false) := hiff.mp hc
          simp only [hzero, hc', ↓reduceIte]
        · have hc' : ρ ≠ (fun _ => false) := fun h => hc (hiff.mpr h)
          simp only [hc, hc', ↓reduceIte]
      rw [hz_eq]
      calc (∑ ρ ∈ badCubes, if ρ = (fun _ => false) then (2 ^ (n - 1) : ℚ) else 0)
          ≤ ∑ ρ : Cube n, if ρ = (fun _ => false) then (2 ^ (n - 1) : ℚ) else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun ρ => by split_ifs <;> positivity
        _ = (2 ^ (n - 1) : ℚ) := by simp
    have hbad_pos : 1 ≤ BadSet.card :=
      Finset.card_pos.mpr ⟨0, zero_mem_withinSDegree S k⟩
    have hbad_q : (badCubes.card : ℚ) + 1 ≤ 2 * (2 ^ (n / 2) : ℚ) := by
      have hle : badCubes.card + 1 ≤ 2 * 2 ^ (n / 2) := by omega
      exact_mod_cast hle
    calc ∑ ρ ∈ badCubes, ((fiber ρ).card : ℚ)
        ≤ (badCubes.card : ℚ) * (2 ^ (n - 1) : ℚ) + (2 ^ (n - 1) : ℚ) := by linarith
      _ = ((badCubes.card : ℚ) + 1) * (2 ^ (n - 1) : ℚ) := by ring
      _ ≤ (2 * (2 ^ (n / 2) : ℚ)) * (2 ^ (n - 1) : ℚ) :=
          mul_le_mul_of_nonneg_right hbad_q (by positivity)
      _ = 2 * (2 ^ (n / 2) : ℚ) * (2 ^ (n - 1) : ℚ) := by ring
  -- Divide by B.card using 4 * B.card ≥ 2^(2 * n), so 2^(n - 1) / B.card ≤ 2 / 2^n.
  have hratio : (2 ^ (n - 1) : ℚ) / (B.card : ℚ) ≤ 2 / (2 ^ n : ℚ) := by
    have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
    have hB4 : (2 ^ (2 * n) : ℚ) ≤ 4 * (B.card : ℚ) := by exact_mod_cast hB_quarter.1
    have h2_id : (2 ^ (2 * n) : ℚ) = 2 * (2 ^ n : ℚ) * (2 ^ (n - 1) : ℚ) := by
      have hpow2 : (2 ^ n : ℚ) = 2 * (2 ^ (n - 1) : ℚ) := by
        have := Nat.sub_add_cancel hn
        have hnat : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← this, pow_succ']
        exact_mod_cast hnat
      have h2nat : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by
        rw [← pow_add, show n + n = 2 * n by omega]
      have h2q : (2 ^ (2 * n) : ℚ) = (2 ^ n : ℚ) * (2 ^ n : ℚ) := by exact_mod_cast h2nat
      rw [h2q]
      nlinarith
    rw [div_le_div_iff₀ hB_pos h2n_pos]
    linarith
  have hB'_frac : (B'zero.card : ℚ) / (B.card : ℚ) ≤ 4 / Tval + 4 / (2 ^ (n / 2) : ℚ) := by
    have hcomb : (B'zero.card : ℚ) ≤
        (2 ^ n : ℚ) * (2 ^ (n - 1) : ℚ) * (2 / Tval) +
          2 * (2 ^ (n / 2) : ℚ) * (2 ^ (n - 1) : ℚ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hB_pos.le
    have hgood_div : ((2 ^ n : ℚ) * (2 ^ (n - 1) : ℚ) * (2 / Tval)) / (B.card : ℚ) ≤
        4 / Tval := by
      have heq : ((2 ^ n : ℚ) * (2 ^ (n - 1) : ℚ) * (2 / Tval)) / (B.card : ℚ) =
          (2 ^ n : ℚ) * (2 / Tval) * ((2 ^ (n - 1) : ℚ) / (B.card : ℚ)) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (2 ^ n : ℚ) * (2 / Tval))
      calc (2 ^ n : ℚ) * (2 / Tval) * ((2 ^ (n - 1) : ℚ) / (B.card : ℚ))
          ≤ (2 ^ n : ℚ) * (2 / Tval) * (2 / (2 ^ n : ℚ)) := hmul
        _ = 4 / Tval := by
            have h2np : (2 ^ n : ℚ) ≠ 0 := by positivity
            field_simp [h2np]
            ring
    have hbad_div : (2 * (2 ^ (n / 2) : ℚ) * (2 ^ (n - 1) : ℚ)) / (B.card : ℚ) ≤
        4 / (2 ^ (n / 2) : ℚ) := by
      have heq : (2 * (2 ^ (n / 2) : ℚ) * (2 ^ (n - 1) : ℚ)) / (B.card : ℚ) =
          2 * (2 ^ (n / 2) : ℚ) * ((2 ^ (n - 1) : ℚ) / (B.card : ℚ)) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * (2 ^ (n / 2) : ℚ))
      have hsq_half : 2 ^ (n / 2) * 2 ^ (n / 2) ≤ 2 ^ n := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hsq_q : (2 ^ (n / 2) : ℚ) * (2 ^ (n / 2) : ℚ) ≤ (2 ^ n : ℚ) := by
        exact_mod_cast hsq_half
      calc 2 * (2 ^ (n / 2) : ℚ) * ((2 ^ (n - 1) : ℚ) / (B.card : ℚ))
          ≤ 2 * (2 ^ (n / 2) : ℚ) * (2 / (2 ^ n : ℚ)) := hmul
        _ = 4 * (2 ^ (n / 2) : ℚ) / (2 ^ n : ℚ) := by ring
        _ ≤ 4 / (2 ^ (n / 2) : ℚ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    linarith [hdiv, show ((2 ^ n : ℚ) * (2 ^ (n - 1) : ℚ) * (2 / Tval) +
        2 * (2 ^ (n / 2) : ℚ) * (2 ^ (n - 1) : ℚ)) / (B.card : ℚ) =
        ((2 ^ n : ℚ) * (2 ^ (n - 1) : ℚ) * (2 / Tval)) / (B.card : ℚ) +
          (2 * (2 ^ (n / 2) : ℚ) * (2 ^ (n - 1) : ℚ)) / (B.card : ℚ) from by ring]
  have heps_le : eps ≤ (Bzero.card : ℚ) / (B.card : ℚ) := by
    rw [le_div_iff₀ hB_pos]
    exact hdisc.2
  have hzero_div : (Bzero.card : ℚ) / (B.card : ℚ) ≤
      (B'zero.card : ℚ) / (B.card : ℚ) + (Dis.card : ℚ) / (B.card : ℚ) := by
    have hq : (Bzero.card : ℚ) ≤ (B'zero.card : ℚ) + (Dis.card : ℚ) := by
      exact_mod_cast hcard_zero
    calc (Bzero.card : ℚ) / (B.card : ℚ)
        ≤ ((B'zero.card : ℚ) + (Dis.card : ℚ)) / (B.card : ℚ) :=
          div_le_div_of_nonneg_right hq hB_pos.le
      _ = (B'zero.card : ℚ) / (B.card : ℚ) + (Dis.card : ℚ) / (B.card : ℚ) := by ring
  linarith

private theorem nat_descFactorial_ge_pow (d k : Nat) :
    (d - k) ^ k ≤ d.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      have h1 : d - (k + 1) ≤ d - k := by omega
      exact Nat.mul_le_mul h1 (le_trans (Nat.pow_le_pow_left h1 k) ih)

private theorem nat_factorial_le_pow (k : Nat) :
    k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      have hpow : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      exact Nat.mul_le_mul_left (k + 1) (le_trans ih hpow)

private theorem choose_ge_pow_of_sq_le {d r s₀ : Nat} (hr : 1 ≤ r) (h4r : 4 * r ≤ d)
    (hsq : 16 * r ^ 2 * s₀ ≤ d ^ 2) :
    s₀ ^ r ≤ Nat.choose d (2 * r) := by
  have hk_le : 2 * r ≤ d := by omega
  have hd_sub : d ≤ 2 * (d - 2 * r) := by omega
  have hsq2 : s₀ * (2 * r) ^ 2 ≤ (d - 2 * r) ^ 2 := by
    have h1 : d ^ 2 ≤ 4 * (d - 2 * r) ^ 2 := by nlinarith
    have h2 : 16 * r ^ 2 * s₀ = 4 * (s₀ * (2 * r) ^ 2) := by ring
    omega
  have hmul : s₀ ^ r * (2 * r) ^ (2 * r) ≤ (2 * r) ^ (2 * r) * Nat.choose d (2 * r) := by
    calc s₀ ^ r * (2 * r) ^ (2 * r)
        = s₀ ^ r * ((2 * r) ^ 2) ^ r := by rw [← pow_mul, Nat.mul_comm 2 r]
      _ = (s₀ * (2 * r) ^ 2) ^ r := (mul_pow _ _ _).symm
      _ ≤ ((d - 2 * r) ^ 2) ^ r := Nat.pow_le_pow_left hsq2 r
      _ = (d - 2 * r) ^ (2 * r) := by rw [← pow_mul, Nat.mul_comm 2 r]
      _ ≤ d.descFactorial (2 * r) := nat_descFactorial_ge_pow d (2 * r)
      _ = (2 * r).factorial * Nat.choose d (2 * r) := Nat.descFactorial_eq_factorial_mul_choose d (2 * r)
      _ ≤ (2 * r) ^ (2 * r) * Nat.choose d (2 * r) :=
          Nat.mul_le_mul_right _ (nat_factorial_le_pow (2 * r))
  have hpos : 0 < (2 * r) ^ (2 * r) := Nat.pow_pos (by omega)
  rw [Nat.mul_comm (s₀ ^ r)] at hmul
  exact Nat.le_of_mul_le_mul_left hmul hpos

private theorem thm3_five_mul_le_pow {L : Nat} (hL : 16 ≤ L) : 5 * L ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ']; omega

private theorem thm3_half_exp_bound {m : Nat} (hm : 32 ≤ m) :
    16 * (2 * m + 1) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
      rw [pow_succ' 2 j]
      have hstep : 16 * (2 * (j + 1) + 1) ^ 2 ≤ 2 * (16 * (2 * j + 1) ^ 2) := by nlinarith
      linarith

private theorem thm3_nat_core {n s s₀ L w cs d r : Nat} (hs2 : 2 ≤ s)
    (hs₀_le : s₀ ≤ s) (hL16 : 16 ≤ L)
    (hpow_le : 2 ^ L ≤ n) (hlt_n : n < 2 ^ (L + 1))
    (hw_pos : 0 < w) (hw_le : w ≤ 4 * (L + 1))
    (hcs_pos : 0 < cs) (hcs_le : cs ≤ 2 * (L + 1))
    (hd_eq : d = n / (2 * cs * w)) (hr_eq : r = 2 * L + 6)
    (hlt : 2 ^ 20 * s * L ^ 6 < n ^ 2) :
    w ≤ 2 * n ∧ 1 ≤ r ∧ 4 * r ≤ d ∧ 16 * r ^ 2 * s₀ ≤ d ^ 2 ∧
    16 * n ^ 2 ≤ 2 ^ r ∧ 16 * n ^ 2 ≤ 2 ^ (n / 2) ∧ 16 * s ≤ n ^ 2 := by
  have hw_le_5L : w ≤ 5 * L := by omega
  have hw_le_2n : w ≤ 2 * n := le_trans hw_le_5L (le_trans (thm3_five_mul_le_pow hL16) (by omega))
  have hL_pow6 : 1 ≤ L ^ 6 := Nat.pow_pos (by omega)
  have h20 : 16 ≤ 2 ^ 20 * L ^ 6 := by
    calc 16 ≤ 2 ^ 20 * 1 := by decide
      _ ≤ 2 ^ 20 * L ^ 6 := Nat.mul_le_mul_left _ hL_pow6
  have hs_16 : 16 * s ≤ n ^ 2 := by
    have h1 : 16 * s ≤ 2 ^ 20 * s * L ^ 6 := by
      calc 16 * s ≤ (2 ^ 20 * L ^ 6) * s := Nat.mul_le_mul_right s h20
        _ = 2 ^ 20 * s * L ^ 6 := by ring
    omega
  let B := 2 * cs * w
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) hcs_pos) hw_pos
  have hB_le : B ≤ 20 * L ^ 2 := by
    have h1 : B ≤ 2 * (2 * (L + 1)) * (4 * (L + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcs_le) hw_le
    have h2 : 2 * (2 * (L + 1)) * (4 * (L + 1)) = 16 * L ^ 2 + 32 * L + 16 := by ring
    have h3 : 32 * L + 16 ≤ 4 * L ^ 2 := by
      have h33 : 33 * L ≤ 4 * L * L := Nat.mul_le_mul_right L (by omega : 33 ≤ 4 * L)
      have h4 : 4 * L * L = 4 * L ^ 2 := by ring
      omega
    omega
  have hn_gt_L3 : 1024 * L ^ 3 < n := by
    have h1 : 2 ^ 21 * L ^ 6 < n ^ 2 := by
      have h2 : 2 ^ 21 * L ^ 6 = 2 ^ 20 * 2 * L ^ 6 := by ring
      have h3 : 2 ^ 20 * 2 * L ^ 6 ≤ 2 ^ 20 * s * L ^ 6 :=
        Nat.mul_le_mul_right (L ^ 6) (Nat.mul_le_mul_left (2 ^ 20) hs2)
      omega
    have hsq : (1024 * L ^ 3) ^ 2 < n ^ 2 := by
      have he : (1024 * L ^ 3) ^ 2 = 2 ^ 20 * L ^ 6 := by
        calc (1024 * L ^ 3) ^ 2 = 1024 ^ 2 * (L ^ 3) ^ 2 := by ring
          _ = 2 ^ 20 * L ^ 6 := by
              rw [show (1024 : Nat) ^ 2 = 2 ^ 20 from by decide, ← pow_mul]
      have hlt2 : 2 ^ 20 * L ^ 6 < 2 ^ 21 * L ^ 6 := by
        calc 2 ^ 20 * L ^ 6 < 2 * (2 ^ 20 * L ^ 6) := by omega
          _ = 2 ^ 21 * L ^ 6 := by ring
      omega
    by_contra hge
    push Not at hge
    have hle2 : n ^ 2 ≤ (1024 * L ^ 3) ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  have h1024 : 40 * L ^ 2 ≤ 1024 * L ^ 3 := by
    have hL3 : 1 * L ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul_right (L ^ 2) (by omega)
    have hL3' : L ^ 2 ≤ L ^ 3 := by simpa [pow_succ'] using hL3
    omega
  have hn_ge_2B : 2 * B ≤ n := by omega
  have hn_le_2Bd : n ≤ 40 * L ^ 2 * d := by
    have hndiv : n ≤ B * (d + 1) := by
      rw [hd_eq]
      exact le_of_lt (Nat.lt_mul_div_succ n hB_pos)
    have hd_pos : 1 ≤ d := by
      rw [hd_eq]
      exact (Nat.le_div_iff_mul_le hB_pos).mpr (by omega)
    have hd2 : d + 1 ≤ 2 * d := by omega
    calc n ≤ B * (d + 1) := hndiv
      _ ≤ B * (2 * d) := Nat.mul_le_mul_left B hd2
      _ = 2 * B * d := by ring
      _ ≤ 40 * L ^ 2 * d := Nat.mul_le_mul_right d (by omega)
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ 3 * L := by omega
  have hL2_pos : 0 < 40 * L ^ 2 := by
    have : 0 < L ^ 2 := Nat.pow_pos (by omega)
    omega
  have h4r_le_d : 4 * r ≤ d := by
    have h1 : 40 * L ^ 2 * (4 * r) ≤ 480 * L ^ 3 := by
      calc 40 * L ^ 2 * (4 * r) ≤ 40 * L ^ 2 * (4 * (3 * L)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hr_le)
        _ = 480 * L ^ 3 := by ring
    have h2 : 40 * L ^ 2 * (4 * r) < 40 * L ^ 2 * d := by omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2)
  have hsq_le_d2 : 16 * r ^ 2 * s₀ ≤ d ^ 2 := by
    have hr2 : r ^ 2 ≤ (3 * L) ^ 2 := Nat.pow_le_pow_left hr_le 2
    have h1 : (40 * L ^ 2) ^ 2 * (16 * r ^ 2 * s₀) ≤ 230400 * L ^ 6 * s := by
      calc (40 * L ^ 2) ^ 2 * (16 * r ^ 2 * s₀)
          ≤ (40 * L ^ 2) ^ 2 * (16 * (3 * L) ^ 2 * s) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hr2) hs₀_le)
        _ = 230400 * L ^ 6 * s := by ring
    have h2 : 230400 * L ^ 6 * s ≤ 2 ^ 20 * s * L ^ 6 := by
      have hc : 230400 ≤ 2 ^ 20 := by decide
      calc 230400 * L ^ 6 * s = 230400 * (s * L ^ 6) := by ring
        _ ≤ 2 ^ 20 * (s * L ^ 6) := Nat.mul_le_mul_right _ hc
        _ = 2 ^ 20 * s * L ^ 6 := by ring
    have h3 : n ^ 2 ≤ (40 * L ^ 2) ^ 2 * d ^ 2 := by
      calc n ^ 2 ≤ (40 * L ^ 2 * d) ^ 2 := Nat.pow_le_pow_left hn_le_2Bd 2
        _ = (40 * L ^ 2) ^ 2 * d ^ 2 := by ring
    have h4 : (40 * L ^ 2) ^ 2 * (16 * r ^ 2 * s₀) < (40 * L ^ 2) ^ 2 * d ^ 2 := by omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h4)
  have h16n2_le_2r : 16 * n ^ 2 ≤ 2 ^ r := by
    have h1 : n ^ 2 < 2 ^ (2 * L + 2) := by
      calc n ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hlt_n (by decide)
        _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; ring
    have h2 : 16 * 2 ^ (2 * L + 2) = 2 ^ r := by
      calc 16 * 2 ^ (2 * L + 2) = 2 ^ 4 * 2 ^ (2 * L + 2) := by norm_num
        _ = 2 ^ (4 + (2 * L + 2)) := (pow_add 2 4 _).symm
        _ = 2 ^ r := by congr 1; omega
    omega
  have h2half_ge : 16 * n ^ 2 ≤ 2 ^ (n / 2) := by
    have hn_ge_65536 : 65536 ≤ n := by
      have h216 : 2 ^ 16 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL16
      have h65 : 65536 = 2 ^ 16 := by decide
      omega
    have hm32 : 32 ≤ n / 2 := by omega
    have hnsq : n ≤ 2 * (n / 2) + 1 := by omega
    calc 16 * n ^ 2 ≤ 16 * (2 * (n / 2) + 1) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hnsq 2)
      _ ≤ 2 ^ (n / 2) := thm3_half_exp_bound hm32
  exact ⟨hw_le_2n, hr_pos, h4r_le_d, hsq_le_d2, h16n2_le_2r, h2half_ge, hs_16⟩

private theorem thm3_nat_arith {n s s₀ : Nat} (hn : 65536 ≤ n) (hs2 : 2 ≤ s)
    (_hs₀_pos : 1 ≤ s₀) (hs₀_le : s₀ ≤ s) (hlt : 2 ^ 20 * s * (Nat.log2 n) ^ 6 < n ^ 2) :
    let L := Nat.log2 n
    let w := 4 * Nat.clog 2 n
    let d := n / (2 * Nat.clog 2 s) / w
    let r := 2 * L + 6
    w ≤ 2 * n ∧ 1 ≤ r ∧ 4 * r ≤ d ∧ 16 * r ^ 2 * s₀ ≤ d ^ 2 ∧
    16 * n ^ 2 ≤ 2 ^ r ∧ 16 * n ^ 2 ≤ 2 ^ (n / 2) ∧ 16 * s ≤ n ^ 2 := by
  intro L w d r
  have hL_def : L = Nat.log 2 n := Nat.log2_eq_log_two
  have hL16 : 16 ≤ L := by
    have hlog16 : Nat.log 2 65536 = 16 := by decide
    have hle : Nat.log 2 65536 ≤ Nat.log 2 n := Nat.log_mono_right hn
    omega
  have hlt_n_pow : n < 2 ^ (L + 1) := by
    rw [hL_def]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hpow_ge_n : 2 ^ L ≤ n := by
    rw [hL_def]
    exact Nat.pow_log_le_self 2 (by omega)
  have hclog_n : Nat.clog 2 n ≤ L + 1 := by
    rw [hL_def]
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
      (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
  have hw_pos : 0 < w := Nat.mul_pos (by decide) (Nat.clog_pos Nat.one_lt_two (by omega))
  have hw_le : w ≤ 4 * (L + 1) := Nat.mul_le_mul_left 4 hclog_n
  have hs_lt_n2 : s < n ^ 2 := by
    have h1 : 1 ≤ 2 ^ 20 * L ^ 6 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have h2 : s ≤ 2 ^ 20 * s * L ^ 6 := by
      calc s = 1 * s := (Nat.one_mul s).symm
        _ ≤ (2 ^ 20 * L ^ 6) * s := Nat.mul_le_mul_right s h1
        _ = 2 ^ 20 * s * L ^ 6 := by ring
    have hlt' : 2 ^ 20 * s * L ^ 6 < n ^ 2 := hlt
    omega
  have hclog_s_pos : 0 < Nat.clog 2 s := Nat.clog_pos Nat.one_lt_two hs2
  have hclog_s : Nat.clog 2 s ≤ 2 * (L + 1) := by
    apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    have h1 : s ≤ (2 ^ (L + 1)) ^ 2 :=
      le_trans hs_lt_n2.le (Nat.pow_le_pow_left hlt_n_pow.le 2)
    simpa [← pow_mul, Nat.mul_comm 2 (L + 1)] using h1
  have hd_eq : d = n / (2 * Nat.clog 2 s * w) := Nat.div_div_eq_div_mul n (2 * Nat.clog 2 s) w
  exact thm3_nat_core hs2 hs₀_le hL16 hpow_ge_n hlt_n_pow hw_pos hw_le
    hclog_s_pos hclog_s hd_eq rfl hlt

/-- **CGJWX Theorem 3 / Theorem 1.3 (`Ω(n² / log⁶ n)` Depth-4 `AC⁰ ∘ MOD₂` Lower Bound):**
For every `n ≥ 65536 = 2¹⁶` and every depth-4 `AC⁰ ∘ MOD₂` circuit `C : ParityANDORDepth4 (2 * n)`
computing `IP_n` on `{0, 1}^{2n}`,
`n ^ 2 ≤ 2 ^ 20 * C.size * (Nat.log2 n) ^ 6`. -/
theorem cgjwx_thm3_depth4_ac0_mod2_ip_lb {n : Nat} (hn : 65536 ≤ n)
    (C : ParityANDORDepth4 (2 * n))
    (hcomp : ∀ z : Cube (2 * n), C.eval z = innerProdCube n z) :
    n ^ 2 ≤ 2 ^ 20 * C.size * (Nat.log2 n) ^ 6 := by
  by_contra hlt
  push Not at hlt
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hC_ge2, b, D, hD_terms, hD_par, hdisc⟩ := cgjwx_claim21_discriminator_of_depth4 hn1 C hcomp
  let s := C.size
  let L := Nat.log2 n
  let w := 4 * Nat.clog 2 n
  let s₀ := (D.codimTrim w).terms.length
  let d := n / (2 * Nat.clog 2 s) / w
  let r := 2 * L + 6
  have hlt' : 2 ^ 20 * s * L ^ 6 < n ^ 2 := by
    simpa [s, L, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hlt
  have hw_le_2n : w ≤ 2 * n := (@thm3_nat_arith n s 1 hn hC_ge2 (le_refl 1) (by omega) hlt').1
  have hlem22 := cgjwx_lem22_depth3_discriminator_ub hn1 hC_ge2
    hw_le_2n b D hD_terms hD_par hdisc
  rcases hlem22 with ⟨hs₀_pos, hs₀_le_terms, heps_ub⟩
  have hs₀_le_s : s₀ ≤ s := le_trans hs₀_le_terms (by omega)
  obtain ⟨_, hr_pos, h4r_le_d, hsq_le_d2, h16n2_le_2r, h2half_ge, hs_16⟩ :=
    thm3_nat_arith hn hC_ge2 hs₀_pos hs₀_le_s hlt'
  have hchoose := choose_ge_pow_of_sq_le hr_pos h4r_le_d hsq_le_d2
  have hT_ge_2r : (2 ^ r : ℚ) ≤ (chebT d).eval (1 + 1 / (s₀ : ℚ)) := by
    have h2r_le : 2 * r ≤ d := le_trans (Nat.mul_le_mul_right r (by decide)) h4r_le_d
    have hs0_pos_q : (0 : ℚ) < (s₀ : ℚ) := by exact_mod_cast hs₀_pos
    have hmu_nn : (0 : ℚ) ≤ 1 / (s₀ : ℚ) := div_nonneg zero_le_one hs0_pos_q.le
    have hcheb := chebT_binomial_eval_ge h2r_le hmu_nn
    have hch_q : (s₀ : ℚ) ^ r ≤ (Nat.choose d (2 * r) : ℚ) := by exact_mod_cast hchoose
    have hs0r_pos : (0 : ℚ) < (s₀ : ℚ) ^ r := pow_pos hs0_pos_q r
    have hpow2 : (2 ^ r : ℚ) ≤ (Nat.choose d (2 * r) : ℚ) * (2 * (1 / (s₀ : ℚ))) ^ r := by
      have hmul : (2 ^ r : ℚ) * (s₀ : ℚ) ^ r ≤ (2 ^ r : ℚ) * (Nat.choose d (2 * r) : ℚ) :=
        mul_le_mul_of_nonneg_left hch_q (by positivity)
      rw [← le_div_iff₀ hs0r_pos] at hmul
      calc (2 ^ r : ℚ) ≤ (2 ^ r : ℚ) * (Nat.choose d (2 * r) : ℚ) / (s₀ : ℚ) ^ r := hmul
        _ = (Nat.choose d (2 * r) : ℚ) * (2 * (1 / (s₀ : ℚ))) ^ r := by
            rw [mul_pow, one_div, inv_pow]
            ring
    exact le_trans hpow2 hcheb
  have hn2_pos_q : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  have hT_ge_16n2 : 16 * (n : ℚ) ^ 2 ≤ (chebT d).eval (1 + 1 / (s₀ : ℚ)) :=
    le_trans (by exact_mod_cast h16n2_le_2r) hT_ge_2r
  have hterm1 : 4 / (chebT d).eval (1 + 1 / (s₀ : ℚ)) ≤ 1 / (4 * (n : ℚ) ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hterm2 : 4 * (D.terms.length : ℚ) / (n : ℚ) ^ 4 ≤ 1 / (4 * (n : ℚ) ^ 2) := by
    have h1 : 16 * D.terms.length ≤ n ^ 2 := by omega
    have h1q : 16 * (D.terms.length : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hterm3 : 4 / (2 ^ (n / 2) : ℚ) ≤ 1 / (4 * (n : ℚ) ^ 2) := by
    have h2q : 16 * (n : ℚ) ^ 2 ≤ (2 ^ (n / 2) : ℚ) := by exact_mod_cast h2half_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hs_lt_n2 : s < n ^ 2 := by
    have : 0 < s := by omega
    omega
  have heps_lb : 1 / (n : ℚ) ^ 2 < 1 / (s : ℚ) := by
    have hs_q : (s : ℚ) < (n : ℚ) ^ 2 := by exact_mod_cast hs_lt_n2
    have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
    exact one_div_lt_one_div_of_lt hs_pos hs_q
  have hsum3 : 1 / (4 * (n : ℚ) ^ 2) + 1 / (4 * (n : ℚ) ^ 2) + 1 / (4 * (n : ℚ) ^ 2) <
      1 / (n : ℚ) ^ 2 := by
    have h3eq : 1 / (4 * (n : ℚ) ^ 2) + 1 / (4 * (n : ℚ) ^ 2) + 1 / (4 * (n : ℚ) ^ 2) =
        3 / (4 * (n : ℚ) ^ 2) := by ring
    rw [h3eq, div_lt_div_iff₀ (by positivity) hn2_pos_q]
    linarith
  have heps_ub' : 1 / (s : ℚ) ≤ 4 / (chebT d).eval (1 + 1 / (s₀ : ℚ)) +
      4 * (D.terms.length : ℚ) / (n : ℚ) ^ 4 + 4 / (2 ^ (n / 2) : ℚ) := heps_ub
  linarith

end PNP.CGJWXDepth4IPLowerBoundTheorem
