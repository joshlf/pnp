/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import PNP.HankelDeterministicCCCore

/-!
# Periodicity & Expansion of Hankel Communication Matrices (`AJL03` §3, `Thm 1` & `Lem 4`)

This module formalizes the first half of Section 3 of Jan Arpe, Andreas Jakoby, and Maciej
Liśkiewicz, *"One-Way Communication Complexity of Symmetric Boolean Functions"* (ECCC TR03-083,
`https://eccc.weizmann.ac.il/report/2003/083/`):

1. **Hankel Matrices (`IsHankel`), Canonical Diagonal Sequence (`hankelFn`), & 180° Rotation:**
   - Defines `IsHankel H`, canonical diagonal sequence `hankelFn H`, `diagMat m n f`, and
     180-degree plane rotation `hankelRotate H` (`Lemma 3` symmetry).
2. **Discrete Interval Periodicity (`IsPeriodicOn`) & `Fact 2`:**
   - Formalizes `λ`-periodicity on `[s₁..s₂]` (`Definition 2`), arithmetic-progression closure,
     and **Fact 2** (`fact2_periodic_union`).
3. **Row/Periodicity Characterizations (`Lemmas 1–3`, `Corollaries 1–2`):**
   - Proves `Lemma 1` (`lemma1_periodic_iff_rowEq`), `Corollary 1` (`cor1_rowEq_iff_periodic`),
     `Corollary 2` (`cor2_numRows_le_of_periodic`, `cor2_numRows_eq_iff`), `Lemma 2`
     (`lemma2_periodic_left_extend`), and `Lemma 3` (`lemma3_periodic_right_extend`).
4. **Main Periodicity Theorem (`Theorem 1`, `[AJL03-E1]`), `Corollaries 3–4`, & `Lemma 4`:**
   - Defines explicit computable parameters `hankelM0 H`, `hankelM1 H`, and `hankelLam H`.
   - Proves **Theorem 1** (`thm1_hankel_periodicity`) enforcing the repaired `[AJL03-E1]` period
     range `λ ∈ [1..m]` instead of the printed `λ ∈ [1..n]`, plus the explicit boundary
     counterexample `ajl03_e1_printed_thm1_counterexample` (`m = 1, n = 0, H = (0, 0)ᵀ`).
   - Proves **Corollary 3** (`cor3_numRows_eq`), **Corollary 4** (`cor4_numCols_le_numRows`,
     handling the `m = n + 1, m₁ - m₀ = λ` boundary branch), and **Lemma 4**
     (`lemma4_hankel_expansion`) with an inline proof of Hankel closure `IsHankel H̃`.
-/

set_option autoImplicit false

namespace PNP.HankelPeriodicExpansionCore

open PNP.HankelDeterministicCCCore (Mat commMat rowVec rowEq rowEq_refl rowEq_symm rowEq_trans
  rowEq_iff_rowVec_eq numRows numCols numRows_le numCols_le numRows_eq_card_image
  numRows_lt_iff_exists_rowEq numRows_eq_of_rowEq_equiv numCols_eq_of_colEq_equiv)

/-! ## Section 1: Hankel Matrices, Canonical Diagonal Function, & 180° Rotation -/

section HankelBasics

/-- A matrix `H : Mat m n Alph` is **Hankel** if every anti-diagonal is constant:
`i₁ + j₁ = i₂ + j₂ → H i₁ j₁ = H i₂ j₂`. -/
def IsHankel {m n : Nat} {Alph : Type} (H : Mat m n Alph) : Prop :=
  ∀ i₁ i₂ : Fin (m + 1), ∀ j₁ j₂ : Fin (n + 1),
    i₁.val + j₁.val = i₂.val + j₂.val → H i₁ j₁ = H i₂ j₂

/-- Canonical diagonal sequence `f_H : Nat → Alph` reading row `0` (`0..n`) followed by the
last column `n` (`n+1..m+n`). -/
def hankelFn {m n : Nat} {Alph : Type} (H : Mat m n Alph) (z : Nat) : Alph :=
  if hz : z ≤ n then H ⟨0, Nat.zero_lt_succ m⟩ ⟨z, Nat.lt_succ_of_le hz⟩
  else if hz2 : z ≤ m + n then H ⟨z - n, by omega⟩ ⟨n, Nat.lt_succ_self n⟩
  else H ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ n⟩

/-- Entry `(i, j)` of a Hankel matrix `H` equals `hankelFn H (i.val + j.val)`. -/
theorem hankelFn_eq_of_add {m n : Nat} {Alph : Type} {H : Mat m n Alph} (hH : IsHankel H)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : H i j = hankelFn H (i.val + j.val) := by
  unfold hankelFn
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with h1 h2
  · exact hH i ⟨0, Nat.zero_lt_succ m⟩ j ⟨i.val + j.val, Nat.lt_succ_of_le h1⟩ (by simp)
  · exact hH i ⟨i.val + j.val - n, by omega⟩ j ⟨n, Nat.lt_succ_self n⟩ (by dsimp only; omega)
  · exfalso; omega

/-- Transpose preserves the Hankel property (`IsHankel H → IsHankel Hᵀ`). -/
theorem isHankel_transpose {m n : Nat} {Alph : Type} {H : Mat m n Alph} (hH : IsHankel H) :
    IsHankel H.transpose := by
  intro i₁ i₂ j₁ j₂ hadd
  exact hH j₁ j₂ i₁ i₂ (by omega)

/-- On `[0..m + n]`, `hankelFn Hᵀ` coincides identically with `hankelFn H`. -/
theorem hankelFn_transpose {m n : Nat} {Alph : Type} {H : Mat m n Alph} (hH : IsHankel H)
    {z : Nat} (hz : z ≤ m + n) : hankelFn H.transpose z = hankelFn H z := by
  by_cases hzn : z ≤ n
  · have hi : (0 : Nat) < m + 1 := Nat.zero_lt_succ m
    have hj : z < n + 1 := Nat.lt_succ_of_le hzn
    have h1 := hankelFn_eq_of_add (isHankel_transpose hH) ⟨z, hj⟩ ⟨0, hi⟩
    have h2 := hankelFn_eq_of_add hH ⟨0, hi⟩ ⟨z, hj⟩
    simp only [Nat.add_zero, Nat.zero_add, Mat.transpose] at h1 h2
    exact h1.symm.trans h2
  · have hi : z - n < m + 1 := by omega
    have hj : n < n + 1 := Nat.lt_succ_self n
    have h1 := hankelFn_eq_of_add (isHankel_transpose hH) ⟨n, hj⟩ ⟨z - n, hi⟩
    have h2 := hankelFn_eq_of_add hH ⟨z - n, hi⟩ ⟨n, hj⟩
    have hsum1 : n + (z - n) = z := by omega
    have hsum2 : (z - n) + n = z := by omega
    rw [hsum1] at h1
    rw [hsum2] at h2
    exact h1.symm.trans h2

/-- Construct the `(m + 1) × (n + 1)` Hankel matrix `diagMat m n f` with `(i, j)`-entry
`f (i + j)`. -/
def diagMat (m n : Nat) {Alph : Type} (f : Nat → Alph) : Mat m n Alph :=
  fun i j => f (i.val + j.val)

/-- `diagMat m n f` is always a Hankel matrix. -/
theorem isHankel_diagMat (m n : Nat) {Alph : Type} (f : Nat → Alph) :
    IsHankel (diagMat m n f) := by
  intro i₁ i₂ j₁ j₂ hadd
  simp only [diagMat, hadd]

/-- On `[0..m + n]`, `hankelFn (diagMat m n f) z = f z`. -/
theorem hankelFn_diagMat {m n : Nat} {Alph : Type} (f : Nat → Alph)
    {z : Nat} (hz : z ≤ m + n) : hankelFn (diagMat m n f) z = f z := by
  unfold hankelFn diagMat
  by_cases h1 : z ≤ n
  · simp [h1]
  · by_cases h2 : z ≤ m + n
    · simp only [h1, ↓reduceDIte, h2]
      congr 1
      omega
    · exfalso; omega

/-- Rotate a matrix `H : Mat m n Alph` by 180 degrees (`H' μ ν = H (m - μ) (n - ν)`). -/
def hankelRotate {m n : Nat} {Alph : Type} (H : Mat m n Alph) : Mat m n Alph :=
  fun i j => H ⟨m - i.val, by omega⟩ ⟨n - j.val, by omega⟩

/-- The 180-degree rotation of a Hankel matrix is again Hankel. -/
theorem isHankel_hankelRotate {m n : Nat} {Alph : Type} {H : Mat m n Alph} (hH : IsHankel H) :
    IsHankel (hankelRotate H) := by
  intro i₁ i₂ j₁ j₂ hadd
  unfold hankelRotate
  apply hH
  dsimp only
  have := i₁.isLt; have := i₂.isLt; have := j₁.isLt; have := j₂.isLt
  omega

/-- Row equivalence in `hankelRotate H` reflects row equivalence in `H`. -/
theorem rowEq_hankelRotate_iff {m n : Nat} {Alph : Type} (H : Mat m n Alph)
    (i j : Fin (m + 1)) :
    rowEq (hankelRotate H) i j ↔
      rowEq H ⟨m - i.val, by omega⟩ ⟨m - j.val, by omega⟩ := by
  constructor
  · intro h y
    have hy := h ⟨n - y.val, by omega⟩
    unfold hankelRotate at hy
    dsimp only at hy
    have hyn : n - (n - y.val) = y.val := by have := y.isLt; omega
    have hfin : (⟨n - (n - y.val), by omega⟩ : Fin (n + 1)) = y := Fin.ext hyn
    simpa [hfin] using hy
  · intro h y
    exact h ⟨n - y.val, by omega⟩

/-- Diagonal reversal identity for 180-degree rotation:
`hankelFn (hankelRotate H) z = hankelFn H (m + n - z)` for `z ≤ m + n`. -/
theorem hankelFn_hankelRotate {m n : Nat} {Alph : Type} {H : Mat m n Alph} (hH : IsHankel H)
    {z : Nat} (hz : z ≤ m + n) :
    hankelFn (hankelRotate H) z = hankelFn H (m + n - z) := by
  have hrot := isHankel_hankelRotate hH
  by_cases hzn : z ≤ n
  · have h1 := hankelFn_eq_of_add hrot ⟨0, Nat.zero_lt_succ m⟩ ⟨z, Nat.lt_succ_of_le hzn⟩
    simp only [Nat.zero_add] at h1
    rw [← h1]
    dsimp only [hankelRotate]
    rw [hankelFn_eq_of_add hH]
    congr 1
    dsimp only
    omega
  · have h1 := hankelFn_eq_of_add hrot ⟨z - n, by omega⟩ ⟨n, Nat.lt_succ_self n⟩
    have hsum1 : (z - n) + n = z := by omega
    rw [hsum1] at h1
    rw [← h1]
    dsimp only [hankelRotate]
    rw [hankelFn_eq_of_add hH]
    congr 1
    dsimp only
    omega

end HankelBasics

/-! ## Section 2: Periodicity (`IsPeriodicOn`), `Fact 2`, & `Lemmas 1–3` / `Corollaries 1–2` -/

section PeriodicityAndLemmas

/-- `f : Nat → Alph` is **`λ`-periodic on `[s₁..s₂]`** (`Definition 2`): `1 ≤ λ`, `s₁ + λ ≤ s₂`,
and `f x = f (x + λ)` for all `x ∈ [s₁..s₂ - λ]`. -/
def IsPeriodicOn {Alph : Type} (f : Nat → Alph) (lam s1 s2 : Nat) : Prop :=
  1 ≤ lam ∧ s1 + lam ≤ s2 ∧ ∀ x : Nat, s1 ≤ x → x + lam ≤ s2 → f x = f (x + lam)

/-- Iterated `λ`-step equality on `[s₁..s₂]`: `f x = f (x + k * λ)`. -/
theorem isPeriodicOn_mul {Alph : Type} {f : Nat → Alph} {lam s1 s2 : Nat}
    (hper : IsPeriodicOn f lam s1 s2) :
    ∀ (x k : Nat), s1 ≤ x → x + k * lam ≤ s2 → f x = f (x + k * lam) := by
  intro x k hx hxk
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : x + k * lam ≤ s2 := by
        have hpos : k * lam ≤ (k + 1) * lam := Nat.mul_le_mul_right lam (Nat.le_succ k)
        omega
      have h2 : s1 ≤ x + k * lam := by omega
      have h3 : x + k * lam + lam ≤ s2 := by
        rw [Nat.succ_mul, ← Nat.add_assoc] at hxk
        exact hxk
      have hstep := hper.2.2 (x + k * lam) h2 h3
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (ih h1).trans hstep

/-- Divisibility form of `λ`-periodicity on `[s₁..s₂]`:
if `s₁ ≤ x ≤ y ≤ s₂` and `λ ∣ (y - x)`, then `f x = f y`. -/
theorem isPeriodicOn_of_dvd {Alph : Type} {f : Nat → Alph} {lam s1 s2 : Nat}
    (hper : IsPeriodicOn f lam s1 s2) {x y : Nat}
    (hx : s1 ≤ x) (hxy : x ≤ y) (hy : y ≤ s2) (hdvd : lam ∣ (y - x)) : f x = f y := by
  obtain ⟨k, hk⟩ := hdvd
  have hsum : x + k * lam = y := by
    rw [Nat.mul_comm, ← hk]
    exact Nat.add_sub_of_le hxy
  rw [← hsum]
  exact isPeriodicOn_mul hper x k hx (by omega)

/-- Restriction of `λ`-periodicity to any subinterval `[t₁..t₂] ⊆ [s₁..s₂]` with `t₁ + λ ≤ t₂`. -/
theorem isPeriodicOn_sub {Alph : Type} {f : Nat → Alph} {lam s1 s2 t1 t2 : Nat}
    (hper : IsPeriodicOn f lam s1 s2) (ht1 : s1 ≤ t1) (ht2 : t2 ≤ s2) (hlen : t1 + lam ≤ t2) :
    IsPeriodicOn f lam t1 t2 :=
  ⟨hper.1, hlen, fun x hx1 hx2 => hper.2.2 x (le_trans ht1 hx1) (le_trans hx2 ht2)⟩

/-- **Fact 2 (`fact2_periodic_union`):** If `f` is `λ`-periodic on `[s₁..s₂]` and on `[t₁..t₂]`
with `s₁ ≤ t₁` and `t₁ + λ ≤ s₂`, then `f` is `λ`-periodic on `[s₁..t₂]`. -/
theorem fact2_periodic_union {Alph : Type} {f : Nat → Alph} {lam s1 s2 t1 t2 : Nat}
    (h1 : IsPeriodicOn f lam s1 s2) (h2 : IsPeriodicOn f lam t1 t2)
    (hs1 : s1 ≤ t1) (hOv : t1 + lam ≤ s2) :
    IsPeriodicOn f lam s1 t2 := by
  refine ⟨h1.1, by have := h2.2.1; omega, fun x hx1 hx2 => ?_⟩
  by_cases hxt : x ≤ t1
  · exact h1.2.2 x hx1 (by omega)
  · exact h2.2.2 x (by omega) hx2

/-- **Lemma 1 (`lemma1_periodic_iff_rowEq`):** For a Hankel matrix `H : Mat m n Alph`,
`m₀ < m₁ ≤ m`, and `1 ≤ λ ≤ m₁ - m₀`, `hankelFn H` is `λ`-periodic on `[m₀..m₁ + n]` iff
`x ∼_H x + k * λ` whenever `m₀ ≤ x` and `x + k * λ ≤ m₁`. -/
theorem lemma1_periodic_iff_rowEq {m n : Nat} {Alph : Type} {H : Mat m n Alph}
    (hH : IsHankel H) {m0 m1 lam : Nat} (hm1 : m1 ≤ m) (hm01 : m0 < m1)
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ m1 - m0) :
    IsPeriodicOn (hankelFn H) lam m0 (m1 + n) ↔
      ∀ (x k : Nat), m0 ≤ x → ∀ (hxk : x + k * lam ≤ m1),
        rowEq H ⟨x, by omega⟩ ⟨x + k * lam, by omega⟩ := by
  constructor
  · intro hper x k hx hxk y
    rw [hankelFn_eq_of_add hH, hankelFn_eq_of_add hH]
    dsimp only
    have hxy := isPeriodicOn_mul hper (x + y.val) k (by omega) (by have := y.isLt; omega)
    simpa [Nat.add_assoc, Nat.add_comm (k * lam) y.val] using hxy
  · intro hrows
    refine ⟨hlam1, by omega, fun x hx1 hx2 => ?_⟩
    by_cases hxm : x ≤ m0 + n
    · have hrow := hrows m0 1 (le_refl m0) (by omega)
      have hy : x - m0 < n + 1 := by omega
      have hcol := hrow ⟨x - m0, hy⟩
      rw [hankelFn_eq_of_add hH, hankelFn_eq_of_add hH] at hcol
      dsimp only at hcol
      have he1 : m0 + (x - m0) = x := by omega
      have he2 : m0 + 1 * lam + (x - m0) = x + lam := by omega
      rw [he1, he2] at hcol
      exact hcol
    · have hxge : m0 + n < x := by omega
      have hrow := hrows (x - n) 1 (by omega) (by omega)
      have hcol := hrow ⟨n, Nat.lt_succ_self n⟩
      rw [hankelFn_eq_of_add hH, hankelFn_eq_of_add hH] at hcol
      dsimp only at hcol
      have he1 : (x - n) + n = x := by omega
      have he2 : (x - n) + 1 * lam + n = x + lam := by omega
      rw [he1, he2] at hcol
      exact hcol

/-- **Corollary 1 (`cor1_rowEq_iff_periodic`):** For a Hankel matrix `H` and row indices `i < j`,
`i ∼_H j` iff `hankelFn H` is `(j - i)`-periodic on `[i..j + n]`. -/
theorem cor1_rowEq_iff_periodic {m n : Nat} {Alph : Type} {H : Mat m n Alph}
    (hH : IsHankel H) {i j : Fin (m + 1)} (hij : i.val < j.val) :
    rowEq H i j ↔ IsPeriodicOn (hankelFn H) (j.val - i.val) i.val (j.val + n) := by
  have hm1 : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  have hiff := lemma1_periodic_iff_rowEq hH hm1 hij (by omega) (le_refl _)
  rw [hiff]
  constructor
  · intro h x k hx hxk
    cases k with
    | zero =>
        simp only [Nat.zero_mul, Nat.add_zero]
        exact rowEq_refl H _
    | succ k' =>
        have hk0 : k' = 0 := by
          by_contra hne
          have hge : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr hne
          have : x + (k' + 1) * (j.val - i.val) ≥ i.val + 2 * (j.val - i.val) := by
            have hmul : 2 * (j.val - i.val) ≤ (k' + 1) * (j.val - i.val) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        subst hk0
        have hxi : x = i.val := by omega
        subst hxi
        have hsum : i.val + 1 * (j.val - i.val) = j.val := by omega
        have hfin1 : (⟨i.val, i.isLt⟩ : Fin (m + 1)) = i := rfl
        have hfin2 : (⟨i.val + 1 * (j.val - i.val), by omega⟩ : Fin (m + 1)) = j := Fin.ext hsum
        rw [hfin1, hfin2]
        exact h
  · intro h
    have hrow := h i.val 1 (le_refl _) (by omega)
    have hsum : i.val + 1 * (j.val - i.val) = j.val := by omega
    have hfin1 : (⟨i.val, i.isLt⟩ : Fin (m + 1)) = i := rfl
    have hfin2 : (⟨i.val + 1 * (j.val - i.val), by omega⟩ : Fin (m + 1)) = j := Fin.ext hsum
    rw [hfin1, hfin2] at hrow
    exact hrow

/-- The set of non-redundant row indices `{0..m₀ + λ - 1} ∪ {m₁ + 1..m}` from `Corollary 2`. -/
def nonPeriodicRowIndices (m m0 m1 lam : Nat) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun r : Fin (m + 1) => r.val < m0 + lam ∨ m1 < r.val)

/-- Cardinality of `nonPeriodicRowIndices m m0 m1 lam` is `m0 + lam + (m - m1)` whenever
`m0 + lam ≤ m1 ≤ m`. -/
theorem card_nonPeriodicRowIndices {m m0 m1 lam : Nat} (hm1 : m1 ≤ m) (hle : m0 + lam ≤ m1) :
    (nonPeriodicRowIndices m m0 m1 lam).card = m0 + lam + (m - m1) := by
  let S1 : Finset (Fin (m + 1)) := Finset.univ.filter (fun r : Fin (m + 1) => r.val < m0 + lam)
  let S2 : Finset (Fin (m + 1)) := Finset.univ.filter (fun r : Fin (m + 1) => m1 < r.val)
  have hunion : nonPeriodicRowIndices m m0 m1 lam = S1 ∪ S2 := by
    ext r; simp [nonPeriodicRowIndices, S1, S2]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    omega
  have hc1 : S1.card = m0 + lam := by
    let f : Fin (m0 + lam) → Fin (m + 1) := fun k => ⟨k.val, by omega⟩
    have himg : S1 = Finset.univ.image f := by
      ext r
      simp only [S1, Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
      constructor
      · intro hr; exact ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩; exact k.isLt
    have hinj : Function.Injective f := fun a b h => by
      have hv := congrArg Fin.val h
      dsimp only [f] at hv
      exact Fin.ext hv
    rw [himg, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  have hc2 : S2.card = m - m1 := by
    let g : Fin (m - m1) → Fin (m + 1) := fun k => ⟨m1 + 1 + k.val, by omega⟩
    have himg : S2 = Finset.univ.image g := by
      ext r
      simp only [S2, Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
      constructor
      · intro hr; exact ⟨⟨r.val - (m1 + 1), by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩
      · rintro ⟨k, rfl⟩; dsimp only [g]; omega
    have hinj : Function.Injective g := fun a b h => by
      have hv := congrArg Fin.val h
      dsimp only [g] at hv
      exact Fin.ext (by omega)
    rw [himg, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]

/-- **Corollary 2 (`cor2_numRows_le_of_periodic` & `cor2_numRows_eq_iff`):**
If `H` is Hankel and `hankelFn H` is `λ`-periodic on `[m₀..m₁ + n]` with `m₀ < m₁ ≤ m` and
`1 ≤ λ ≤ m₁ - m₀`, then `#row(H) ≤ m₀ + λ + (m - m₁)`, with equality iff the rows in
`nonPeriodicRowIndices m m0 m1 lam` are pairwise distinct. -/
theorem cor2_numRows_le_and_eq_iff {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph}
    (hH : IsHankel H) {m0 m1 lam : Nat} (hm1 : m1 ≤ m) (hm01 : m0 < m1) (hlam1 : 1 ≤ lam)
    (hlam2 : lam ≤ m1 - m0) (hper : IsPeriodicOn (hankelFn H) lam m0 (m1 + n)) :
    numRows H ≤ m0 + lam + (m - m1) ∧
      (numRows H = m0 + lam + (m - m1) ↔
        ∀ r₁ r₂ : Fin (m + 1), r₁ ∈ nonPeriodicRowIndices m m0 m1 lam →
          r₂ ∈ nonPeriodicRowIndices m m0 m1 lam → rowEq H r₁ r₂ → r₁ = r₂) := by
  have hle : m0 + lam ≤ m1 := by omega
  have hrows := (lemma1_periodic_iff_rowEq hH hm1 hm01 hlam1 hlam2).mp hper
  have himg : Finset.univ.image (rowVec H) =
      (nonPeriodicRowIndices m m0 m1 lam).image (rowVec H) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hmem : i ∈ nonPeriodicRowIndices m m0 m1 lam
      · exact ⟨i, hmem, rfl⟩
      · simp only [nonPeriodicRowIndices, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hmem
        let r : Nat := m0 + (i.val - m0) % lam
        let k : Nat := (i.val - m0) / lam
        have hrmod : (i.val - m0) % lam < lam := Nat.mod_lt _ (by omega)
        have hdm : lam * k + (i.val - m0) % lam = i.val - m0 := Nat.div_add_mod (i.val - m0) lam
        have hr_mem : (⟨r, by omega⟩ : Fin (m + 1)) ∈ nonPeriodicRowIndices m m0 m1 lam := by
          simp only [nonPeriodicRowIndices, Finset.mem_filter, Finset.mem_univ, true_and]
          left; omega
        have hrk : r + k * lam = i.val := by rw [Nat.mul_comm]; omega
        have heq := hrows r k (Nat.le_add_right m0 _) (by omega)
        have heq' : rowEq H ⟨r, by omega⟩ i := by
          have hfin : (⟨r + k * lam, by omega⟩ : Fin (m + 1)) = i := Fin.ext hrk
          simpa [hfin] using heq
        exact ⟨⟨r, by omega⟩, hr_mem, ((rowEq_iff_rowVec_eq H _ _).mp heq')⟩
    · rintro ⟨r, _, rfl⟩
      exact ⟨r, rfl⟩
  have hcard := card_nonPeriodicRowIndices hm1 hle
  rw [numRows_eq_card_image, himg]
  refine ⟨Finset.card_image_le.trans (le_of_eq hcard), ?_⟩
  rw [← hcard, Finset.card_image_iff]
  constructor
  · intro hinj r₁ r₂ hr₁ hr₂ heq
    exact hinj hr₁ hr₂ ((rowEq_iff_rowVec_eq H r₁ r₂).mp heq)
  · intro h r₁ hr₁ r₂ hr₂ heq
    exact h r₁ r₂ hr₁ hr₂ ((rowEq_iff_rowVec_eq H r₁ r₂).mpr heq)

/-- **Lemma 2 (`lemma2_periodic_left_extend`):** If `H` is Hankel, `m₀ ≤ i < j`,
`m₀ < m₀'`, `m₀' - m₀ ≤ n + 1`, `j - m₀ ≤ n + 1`, `i ∼_H j`, and `m₀ ∼_H m₀'`,
then `hankelFn H` is `(j - i)`-periodic on `[m₀..j + n]`. -/
theorem lemma2_periodic_left_extend {m n : Nat} {Alph : Type} {H : Mat m n Alph}
    (hH : IsHankel H) {m0 m0' i j : Fin (m + 1)}
    (hm0i : m0.val ≤ i.val) (hij : i.val < j.val) (hm0lt : m0.val < m0'.val)
    (hm0n : m0'.val - m0.val ≤ n + 1) (hjn : j.val - m0.val ≤ n + 1)
    (heq_ij : rowEq H i j) (heq_m0 : rowEq H m0 m0') :
    IsPeriodicOn (hankelFn H) (j.val - i.val) m0.val (j.val + n) := by
  let lam := j.val - i.val
  let mu0 := m0'.val - m0.val
  have hmu0 : IsPeriodicOn (hankelFn H) mu0 m0.val (m0'.val + n) :=
    (cor1_rowEq_iff_periodic hH hm0lt).mp heq_m0
  have hlam : IsPeriodicOn (hankelFn H) lam i.val (j.val + n) :=
    (cor1_rowEq_iff_periodic hH hij).mp heq_ij
  refine ⟨by omega, by omega, fun x hx1 hx2 => ?_⟩
  by_cases hxi : x < i.val
  · let k := (i.val - x + mu0 - 1) / mu0
    have hr := Nat.mod_lt (i.val - x + mu0 - 1) (by omega : 0 < mu0)
    have hdm := Nat.div_add_mod (i.val - x + mu0 - 1) mu0
    have hk_eq0 : mu0 * k = (i.val - x + mu0 - 1) - (i.val - x + mu0 - 1) % mu0 := by
      dsimp only [k]; omega
    have hk_eq : k * mu0 = (i.val - x + mu0 - 1) - (i.val - x + mu0 - 1) % mu0 := by
      rw [Nat.mul_comm]; exact hk_eq0
    have hk_lo : i.val ≤ x + k * mu0 := by omega
    have hk_hi : x + k * mu0 ≤ i.val + mu0 - 1 := by omega
    have h1 : hankelFn H x = hankelFn H (x + k * mu0) :=
      isPeriodicOn_mul hmu0 x k hx1 (by omega)
    have h2 : hankelFn H (x + k * mu0) = hankelFn H (x + k * mu0 + lam) :=
      hlam.2.2 (x + k * mu0) hk_lo (by omega)
    have h3 : hankelFn H (x + lam) = hankelFn H (x + k * mu0 + lam) := by
      have heq := isPeriodicOn_mul hmu0 (x + lam) k (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm (k * mu0) lam] using heq
    exact h1.trans (h2.trans h3.symm)
  · exact hlam.2.2 x (by omega) hx2

/-- **Lemma 3 (`lemma3_periodic_right_extend`):** Symmetric to `Lemma 2` via 180-degree rotation:
if `i < j ≤ m₁`, `m₁' < m₁`, `m₁ - m₁' ≤ n + 1`, `m₁ - i ≤ n + 1`, `i ∼_H j`, and `m₁ ∼_H m₁'`,
then `hankelFn H` is `(j - i)`-periodic on `[i..m₁ + n]`. -/
theorem lemma3_periodic_right_extend {m n : Nat} {Alph : Type} {H : Mat m n Alph}
    (hH : IsHankel H) {m1 m1' i j : Fin (m + 1)}
    (hij : i.val < j.val) (hjm1 : j.val ≤ m1.val) (hm1lt : m1'.val < m1.val)
    (hm1n : m1.val - m1'.val ≤ n + 1) (hmin : m1.val - i.val ≤ n + 1)
    (heq_ij : rowEq H i j) (heq_m1 : rowEq H m1 m1') :
    IsPeriodicOn (hankelFn H) (j.val - i.val) i.val (m1.val + n) := by
  let H' := hankelRotate H
  have hH' : IsHankel H' := isHankel_hankelRotate hH
  let rm0 : Fin (m + 1) := ⟨m - m1.val, by omega⟩
  let rm0' : Fin (m + 1) := ⟨m - m1'.val, by omega⟩
  let ri : Fin (m + 1) := ⟨m - j.val, by omega⟩
  let rj : Fin (m + 1) := ⟨m - i.val, by omega⟩
  have hsub : ∀ {a : Fin (m + 1)}, m - (m - a.val) = a.val := fun {a} => by
    have := a.isLt; omega
  have heq_ij' : rowEq H' ri rj := (rowEq_hankelRotate_iff H ri rj).mpr (by
    have f1 : (⟨m - ri.val, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp [ri]; omega)
    have f2 : (⟨m - rj.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp [rj]; omega)
    rw [f1, f2]
    exact rowEq_symm H heq_ij)
  have heq_m0' : rowEq H' rm0 rm0' := (rowEq_hankelRotate_iff H rm0 rm0').mpr (by
    have f1 : (⟨m - rm0.val, by omega⟩ : Fin (m + 1)) = m1 := Fin.ext (by dsimp [rm0]; omega)
    have f2 : (⟨m - rm0'.val, by omega⟩ : Fin (m + 1)) = m1' := Fin.ext (by dsimp [rm0']; omega)
    rw [f1, f2]
    exact heq_m1)
  have hper' := lemma2_periodic_left_extend hH' (m0 := rm0) (m0' := rm0') (i := ri) (j := rj)
    (by dsimp [rm0, ri]; omega) (by dsimp [ri, rj]; omega) (by dsimp [rm0, rm0']; omega)
    (by dsimp [rm0, rm0']; omega) (by dsimp [rm0, rj]; omega) heq_ij' heq_m0'
  have hlam_eq : rj.val - ri.val = j.val - i.val := by dsimp [ri, rj]; omega
  rw [hlam_eq] at hper'
  refine ⟨by omega, by omega, fun x hx1 hx2 => ?_⟩
  have hx' : rm0.val ≤ m + n - (x + (j.val - i.val)) := by dsimp [rm0]; omega
  have hx2' : m + n - (x + (j.val - i.val)) + (j.val - i.val) ≤ rj.val + n := by
    dsimp [rj]; omega
  have hrot := hper'.2.2 (m + n - (x + (j.val - i.val))) hx' hx2'
  have hadd : m + n - (x + (j.val - i.val)) + (j.val - i.val) = m + n - x := by omega
  rw [hadd] at hrot
  have hf1 : hankelFn H' (m + n - (x + (j.val - i.val))) = hankelFn H (x + (j.val - i.val)) := by
    rw [hankelFn_hankelRotate hH (by omega)]
    congr 1; omega
  have hf2 : hankelFn H' (m + n - x) = hankelFn H x := by
    rw [hankelFn_hankelRotate hH (by omega)]
    congr 1; omega
  rw [hf1, hf2] at hrot
  exact hrot.symm

end PeriodicityAndLemmas

/-! ## Section 3: `Theorem 1` (`[AJL03-E1]`), `Corollaries 3–4`, & `Lemma 4` Hankel Expansion -/

section Theorem1AndLemma4

private def hasCoincAbove {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (H : Mat m n Alph) (k : Fin (m + 1)) : Bool :=
  (List.finRange (m + 1)).any (fun k' => decide (k.val < k'.val) && decide (rowVec H k = rowVec H k'))

private def hasCoincBelow {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (H : Mat m n Alph) (k : Fin (m + 1)) : Bool :=
  (List.finRange (m + 1)).any (fun k' => decide (k'.val < k.val) && decide (rowVec H k' = rowVec H k))

private def hasGapCoinc {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (H : Mat m n Alph) (d : Nat) : Bool :=
  (List.finRange (m + 1)).any fun i =>
    if hi : i.val + d < m + 1 then decide (rowVec H i = rowVec H ⟨i.val + d, hi⟩) else false

/-- Canonical `m₀`: smallest row index `k ∈ [m]` equal to some strictly larger row `k' > k`. -/
def hankelM0 {m n : Nat} {Alph : Type} [DecidableEq Alph] (H : Mat m n Alph) : Nat :=
  match (List.finRange (m + 1)).find? (hasCoincAbove H) with
  | some k => k.val
  | none => 0

/-- Canonical `m₁`: largest row index `k ∈ [m]` equal to some strictly smaller row `k' < k`. -/
def hankelM1 {m n : Nat} {Alph : Type} [DecidableEq Alph] (H : Mat m n Alph) : Nat :=
  match (List.finRange (m + 1)).reverse.find? (hasCoincBelow H) with
  | some k => k.val
  | none => 0

/-- Canonical minimal period `λ`: smallest difference `j - i` over equal pairs `i < j`. -/
def hankelLam {m n : Nat} {Alph : Type} [DecidableEq Alph] (H : Mat m n Alph) : Nat :=
  match ((List.range m).map (· + 1)).find? (hasGapCoinc H) with
  | some d => d
  | none => 1

private theorem find?_eq_some_witness {α : Type} (p : α → Bool) (l : List α) {a : α}
    (h : l.find? p = some a) :
    p a = true ∧ ∃ (j : Nat) (hj : j < l.length), l[j]'hj = a ∧
      ∀ (i : Nat) (hi : i < j), p (l[i]'(Nat.lt_trans hi hj)) = false := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
      simp only [List.find?_cons] at h
      cases hpy : p y with
      | true =>
          rw [hpy] at h
          cases h
          exact ⟨hpy, 0, Nat.zero_lt_succ _, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | false =>
          rw [hpy] at h
          obtain ⟨hpa, j, hj, hget, hprev⟩ := ih h
          refine ⟨hpa, j + 1, Nat.succ_lt_succ hj, hget, fun i hi => ?_⟩
          cases i with
          | zero => exact hpy
          | succ i' => exact hprev i' (Nat.lt_of_succ_lt_succ hi)

private theorem find?_isSome_of_exists {α : Type} (p : α → Bool) (l : List α)
    {a : α} (ha : a ∈ l) (hpa : p a = true) : (l.find? p).isSome := by
  cases hf : l.find? p with
  | some _ => rfl
  | none =>
      exfalso
      have hfalse := (List.find?_eq_none.mp hf) a ha
      rw [hpa] at hfalse
      exact hfalse rfl

private theorem hasCoincAbove_iff {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (H : Mat m n Alph) (k : Fin (m + 1)) :
    hasCoincAbove H k = true ↔ ∃ k' : Fin (m + 1), k.val < k'.val ∧ rowEq H k k' := by
  simp only [hasCoincAbove, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, rowEq_iff_rowVec_eq]

private theorem hasCoincBelow_iff {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (H : Mat m n Alph) (k : Fin (m + 1)) :
    hasCoincBelow H k = true ↔ ∃ k' : Fin (m + 1), k'.val < k.val ∧ rowEq H k' k := by
  simp only [hasCoincBelow, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, rowEq_iff_rowVec_eq]

private theorem hasGapCoinc_iff {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (H : Mat m n Alph) {d : Nat} (hd : 1 ≤ d) :
    hasGapCoinc H d = true ↔
      ∃ i j : Fin (m + 1), i.val < j.val ∧ j.val - i.val = d ∧ rowEq H i j := by
  simp only [hasGapCoinc, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hid
    rw [decide_eq_true_eq, ← rowEq_iff_rowVec_eq] at hi
    exact ⟨i, ⟨i.val + d, hid⟩, by simp; omega, by simp, hi⟩
  · rintro ⟨i, j, hij, rfl, hrow⟩
    refine ⟨i, ?_⟩
    have hid : i.val + (j.val - i.val) < m + 1 := by have := j.isLt; omega
    simp only [hid, ↓reduceDIte, decide_eq_true_eq, ← rowEq_iff_rowVec_eq]
    have hfin : (⟨i.val + (j.val - i.val), hid⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
    simpa [hfin] using hrow

/-- Specification of `hankelM0 H` when `#row(H) < m + 1`:
`hankelM0 H ≤ m`, there exists `k' > hankelM0 H` with `hankelM0 H ∼_H k'`, and
`hankelM0 H` is minimal among all left endpoints of equal row pairs. -/
theorem hankelM0_spec {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph}
    (hrow : numRows H < m + 1) :
    ∃ (hm0 : hankelM0 H ≤ m) (k' : Fin (m + 1)),
      hankelM0 H < k'.val ∧ rowEq H ⟨hankelM0 H, Nat.lt_succ_of_le hm0⟩ k' ∧
      ∀ i j : Fin (m + 1), i.val < j.val → rowEq H i j → hankelM0 H ≤ i.val := by
  obtain ⟨i₀, j₀, hij₀, hrow₀⟩ := (numRows_lt_iff_exists_rowEq H).mp hrow
  have hsome := find?_isSome_of_exists (hasCoincAbove H) (List.finRange (m + 1))
    (List.mem_finRange i₀) ((hasCoincAbove_iff H i₀).mpr ⟨j₀, hij₀, hrow₀⟩)
  cases hf : (List.finRange (m + 1)).find? (hasCoincAbove H) with
  | none => simp [hf] at hsome
  | some k =>
      obtain ⟨hpk, p, hp, hget, hprev⟩ := find?_eq_some_witness (hasCoincAbove H) _ hf
      have hm0_eq : hankelM0 H = k.val := by simp [hankelM0, hf]
      have hk_le : hankelM0 H ≤ m := by rw [hm0_eq]; exact Nat.le_of_lt_succ k.isLt
      obtain ⟨k', hk'lt, hk'eq⟩ := (hasCoincAbove_iff H k).mp hpk
      have hk_fin : (⟨hankelM0 H, Nat.lt_succ_of_le hk_le⟩ : Fin (m + 1)) = k := Fin.ext hm0_eq
      refine ⟨hk_le, k', by rw [hm0_eq]; exact hk'lt, by rw [hk_fin]; exact hk'eq, ?_⟩
      intro i j hij hrij
      rw [hm0_eq]
      by_contra hlt
      have hp_eq : p = k.val := by
        let fr := List.finRange (m + 1)
        have hfr : fr[p]'hp = ⟨p, by simpa [fr] using hp⟩ := List.getElem_finRange hp
        have hget' : fr[p]'hp = k := hget
        rw [hfr] at hget'
        simpa using congrArg Fin.val hget'
      have hi_lt : i.val < p := by omega
      have hfalse := hprev i.val hi_lt
      let fr := List.finRange (m + 1)
      have hfr_i : fr[i.val]'(Nat.lt_trans hi_lt hp) = i := by
        rw [List.getElem_finRange]
        exact Fin.ext (by simp)
      change hasCoincAbove H (fr[i.val]'(Nat.lt_trans hi_lt hp)) = false at hfalse
      rw [hfr_i] at hfalse
      have htrue := (hasCoincAbove_iff H i).mpr ⟨j, hij, hrij⟩
      rw [htrue] at hfalse
      cases hfalse

/-- Specification of `hankelM1 H` when `#row(H) < m + 1`:
`hankelM1 H ≤ m`, there exists `k' < hankelM1 H` with `hankelM1 H ∼_H k'`, and
`hankelM1 H` is maximal among all right endpoints of equal row pairs. -/
theorem hankelM1_spec {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph}
    (hrow : numRows H < m + 1) :
    ∃ (hm1 : hankelM1 H ≤ m) (k' : Fin (m + 1)),
      k'.val < hankelM1 H ∧ rowEq H ⟨hankelM1 H, Nat.lt_succ_of_le hm1⟩ k' ∧
      ∀ i j : Fin (m + 1), i.val < j.val → rowEq H i j → j.val ≤ hankelM1 H := by
  obtain ⟨i₀, j₀, hij₀, hrow₀⟩ := (numRows_lt_iff_exists_rowEq H).mp hrow
  have hsome := find?_isSome_of_exists (hasCoincBelow H) (List.finRange (m + 1)).reverse
    (List.mem_reverse.mpr (List.mem_finRange j₀))
    ((hasCoincBelow_iff H j₀).mpr ⟨i₀, hij₀, hrow₀⟩)
  cases hf : (List.finRange (m + 1)).reverse.find? (hasCoincBelow H) with
  | none => simp [hf] at hsome
  | some k =>
      obtain ⟨hpk, p, hp, hget, hprev⟩ := find?_eq_some_witness (hasCoincBelow H) _ hf
      have hm1_eq : hankelM1 H = k.val := by simp [hankelM1, hf]
      have hk_le : hankelM1 H ≤ m := by rw [hm1_eq]; exact Nat.le_of_lt_succ k.isLt
      obtain ⟨k', hk'lt, hk'eq⟩ := (hasCoincBelow_iff H k).mp hpk
      have hk_fin : (⟨hankelM1 H, Nat.lt_succ_of_le hk_le⟩ : Fin (m + 1)) = k := Fin.ext hm1_eq
      refine ⟨hk_le, k', by rw [hm1_eq]; exact hk'lt, by rw [hk_fin]; exact rowEq_symm H hk'eq, ?_⟩
      intro i j hij hrij
      rw [hm1_eq]
      by_contra hgt
      have hp_lt_m : p < m + 1 := by simpa using hp
      let rfr := (List.finRange (m + 1)).reverse
      have hrev_p : rfr[p]'hp = ⟨m - p, by omega⟩ := by
        dsimp only [rfr]
        rw [List.getElem_reverse, List.getElem_finRange]
        simp
      have hget' : rfr[p]'hp = k := hget
      rw [hrev_p] at hget'
      have hp_eq : m - p = k.val := congrArg Fin.val hget'
      have hi_lt : m - j.val < p := by
        have := j.isLt
        omega
      have hfalse := hprev (m - j.val) hi_lt
      have hrev_j : rfr[m - j.val]'(Nat.lt_trans hi_lt hp) = j := by
        dsimp only [rfr]
        rw [List.getElem_reverse, List.getElem_finRange]
        apply Fin.ext
        have := j.isLt
        simp only [List.length_finRange, Fin.val_cast]
        omega
      change hasCoincBelow H (rfr[m - j.val]'(Nat.lt_trans hi_lt hp)) = false at hfalse
      rw [hrev_j] at hfalse
      have htrue := (hasCoincBelow_iff H j).mpr ⟨i, hij, hrij⟩
      rw [htrue] at hfalse
      cases hfalse

/-- Specification of `hankelLam H` when `#row(H) < m + 1` (enforcing `[AJL03-E1]`):
`1 ≤ hankelLam H ≤ m`, there exist `i₀ < j₀` with `j₀ - i₀ = hankelLam H` and `i₀ ∼_H j₀`,
and `hankelLam H ≤ j - i` for every equal row pair `i < j`. -/
theorem hankelLam_spec {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph}
    (hrow : numRows H < m + 1) :
    1 ≤ hankelLam H ∧ hankelLam H ≤ m ∧
      (∃ i0 j0 : Fin (m + 1), i0.val < j0.val ∧ j0.val - i0.val = hankelLam H ∧ rowEq H i0 j0) ∧
      ∀ i j : Fin (m + 1), i.val < j.val → rowEq H i j → hankelLam H ≤ j.val - i.val := by
  obtain ⟨i₀, j₀, hij₀, hrow₀⟩ := (numRows_lt_iff_exists_rowEq H).mp hrow
  let ds := (List.range m).map (· + 1)
  have hd₀_mem : j₀.val - i₀.val ∈ ds := by
    simp only [ds, List.mem_map, List.mem_range]
    have := j₀.isLt
    exact ⟨j₀.val - i₀.val - 1, by omega, by omega⟩
  have hsome := find?_isSome_of_exists (hasGapCoinc H) ds hd₀_mem
    ((hasGapCoinc_iff H (by omega)).mpr ⟨i₀, j₀, hij₀, rfl, hrow₀⟩)
  cases hf : ds.find? (hasGapCoinc H) with
  | none => simp [hf] at hsome
  | some d =>
      obtain ⟨hpd, p, hp, hget, hprev⟩ := find?_eq_some_witness (hasGapCoinc H) ds hf
      have hlam_eq : hankelLam H = d := by simp [hankelLam, hf, ds]
      have hd_mem : d ∈ ds := by
        have hlen := hp
        rw [← hget]
        exact List.getElem_mem hp
      have hd_range : 1 ≤ d ∧ d ≤ m := by
        simp only [ds, List.mem_map, List.mem_range] at hd_mem
        obtain ⟨k, hk, rfl⟩ := hd_mem
        omega
      have hp_eq : p + 1 = d := by
        have hp_lt : p < m := by simpa [ds] using hp
        have hg : ds[p]'hp = p + 1 := by simp [ds, List.getElem_map, List.getElem_range]
        rw [hg] at hget
        exact hget
      obtain ⟨i₁, j₁, hij₁, hdiff₁, hrow₁⟩ := (hasGapCoinc_iff H hd_range.1).mp hpd
      refine ⟨by omega, by omega, ⟨i₁, j₁, hij₁, by omega, hrow₁⟩, ?_⟩
      intro i j hij hrij
      rw [hlam_eq]
      by_contra hlt
      have hidx_lt : (j.val - i.val) - 1 < p := by omega
      have hfalse := hprev ((j.val - i.val) - 1) hidx_lt
      have hds_el : ds[(j.val - i.val) - 1]'(Nat.lt_trans hidx_lt hp) = j.val - i.val := by
        simp only [ds, List.getElem_map, List.getElem_range]
        omega
      rw [hds_el] at hfalse
      have htrue := (hasGapCoinc_iff H (by omega)).mpr ⟨i, j, hij, rfl, hrij⟩
      rw [htrue] at hfalse
      cases hfalse

/-- **Theorem 1 (`thm1_hankel_periodicity`, enforcing `[AJL03-E1]`):**
Let `m ≤ n + 1` and let `H : Mat m n Alph` be Hankel with `#row(H) < m + 1`. Then
`λ := hankelLam H ∈ [1..m]` (not `[1..n]`), `m₀ := hankelM0 H`, `m₁ := hankelM1 H` satisfy
`m₀ < m₁ ≤ m`, `λ ≤ m₁ - m₀`,
(a) `hankelFn H` is `λ`-periodic on `[m₀..m₁ + n]`, and
(b) for every equal pair `i < j`, `i, j ∈ [m₀..m₁]` and `λ ∣ (j - i)`. -/
theorem thm1_hankel_periodicity {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph}
    (hm : m ≤ n + 1) (hH : IsHankel H) (hrow : numRows H < m + 1) :
    let m0 := hankelM0 H
    let m1 := hankelM1 H
    let lam := hankelLam H
    1 ≤ lam ∧ lam ≤ m ∧ m0 ≤ m ∧ m1 ≤ m ∧ m0 < m1 ∧ lam ≤ m1 - m0 ∧
      IsPeriodicOn (hankelFn H) lam m0 (m1 + n) ∧
      ∀ i j : Fin (m + 1), i.val < j.val → rowEq H i j →
        m0 ≤ i.val ∧ j.val ≤ m1 ∧ lam ∣ (j.val - i.val) := by
  obtain ⟨hm0_le, m0', hm0'lt, hm0'eq, hm0_min⟩ := hankelM0_spec hrow
  obtain ⟨hm1_le, m1', hm1'lt, hm1'eq, hm1_max⟩ := hankelM1_spec hrow
  obtain ⟨hlam_pos, hlam_le, ⟨i0, j0, hij0, hdiff0, hrow0⟩, hlam_min⟩ := hankelLam_spec hrow
  have hm0_le_i0 : hankelM0 H ≤ i0.val := hm0_min i0 j0 hij0 hrow0
  have hj0_le_m1 : j0.val ≤ hankelM1 H := hm1_max i0 j0 hij0 hrow0
  have hm0_lt_m1 : hankelM0 H < hankelM1 H := by omega
  have hlam_sub : hankelLam H ≤ hankelM1 H - hankelM0 H := by omega
  have hleft : IsPeriodicOn (hankelFn H) (hankelLam H) (hankelM0 H) (j0.val + n) := by
    rw [← hdiff0]
    exact lemma2_periodic_left_extend hH (m0 := ⟨hankelM0 H, Nat.lt_succ_of_le hm0_le⟩)
      (m0' := m0') (i := i0) (j := j0) hm0_le_i0 hij0 hm0'lt
      (by have := m0'.isLt; omega) (by have := j0.isLt; omega) hrow0 hm0'eq
  have hright : IsPeriodicOn (hankelFn H) (hankelLam H) i0.val (hankelM1 H + n) := by
    rw [← hdiff0]
    exact lemma3_periodic_right_extend hH (m1 := ⟨hankelM1 H, Nat.lt_succ_of_le hm1_le⟩)
      (m1' := m1') (i := i0) (j := j0) hij0 hj0_le_m1 hm1'lt
      (by omega) (by omega) hrow0 hm1'eq
  have hper : IsPeriodicOn (hankelFn H) (hankelLam H) (hankelM0 H) (hankelM1 H + n) :=
    fact2_periodic_union hleft hright hm0_le_i0 (by omega)
  refine ⟨hlam_pos, hlam_le, hm0_le, hm1_le, hm0_lt_m1, hlam_sub, hper, ?_⟩
  intro i j hij hrij
  refine ⟨hm0_min i j hij hrij, hm1_max i j hij hrij, ?_⟩
  let lam := hankelLam H
  let q := (j.val - i.val) / lam
  let r := (j.val - i.val) % lam
  have hr_lt : r < lam := Nat.mod_lt _ hlam_pos
  have hdm : lam * q + r = j.val - i.val := Nat.div_add_mod (j.val - i.val) lam
  have hi_ge : hankelM0 H ≤ i.val := hm0_min i j hij hrij
  have hj_le : j.val ≤ hankelM1 H := hm1_max i j hij hrij
  have hq_step : i.val + q * lam ≤ hankelM1 H := by
    rw [Nat.mul_comm q lam]
    omega
  have hrows := (lemma1_periodic_iff_rowEq hH hm1_le hm0_lt_m1 hlam_pos hlam_sub).mp hper
  have hrow_iq : rowEq H ⟨i.val, i.isLt⟩ ⟨i.val + q * lam, by omega⟩ :=
    hrows i.val q hi_ge hq_step
  have hrow_qj : rowEq H ⟨i.val + q * lam, by omega⟩ j :=
    rowEq_trans H (rowEq_symm H hrow_iq) hrij
  by_cases hr0 : r = 0
  · exact ⟨q, by rw [← hdm, hr0, Nat.add_zero]⟩
  · exfalso
    have hlt_qj : i.val + q * lam < j.val := by rw [Nat.mul_comm q lam]; omega
    have hmin := hlam_min ⟨i.val + q * lam, by omega⟩ j hlt_qj hrow_qj
    dsimp only at hmin
    rw [Nat.mul_comm q lam] at hmin
    omega

/-- **`[AJL03-E1]` Counterexample Witness:** At `m = 1, n = 0`, `H = (0, 0)ᵀ : Mat 1 0 Bool`
satisfies `m ≤ n + 1`, `IsHankel H`, `#row(H) < m + 1`, and `hankelLam H = 1`, falsifying the
printed `λ ∈ [1..n]` conclusion while confirming the repaired `λ ∈ [1..m]` range. -/
theorem ajl03_e1_printed_thm1_counterexample :
    let H : Mat 1 0 Bool := fun _ _ => false
    1 ≤ 0 + 1 ∧ IsHankel H ∧ numRows H < 1 + 1 ∧
      hankelLam H = 1 ∧ ¬ (hankelLam H ≤ 0) ∧ hankelLam H ≤ 1 := by
  refine ⟨by decide, fun _ _ _ _ _ => rfl, by decide, by decide, by decide, by decide⟩

/-- **Corollary 3 (`cor3_numRows_eq`):** Under the hypotheses of `Theorem 1`,
`#row(H) = hankelM0 H + hankelLam H + (m - hankelM1 H)`. -/
theorem cor3_numRows_eq {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph}
    (hm : m ≤ n + 1) (hH : IsHankel H) (hrow : numRows H < m + 1) :
    numRows H = hankelM0 H + hankelLam H + (m - hankelM1 H) := by
  obtain ⟨hlam1, _, hm0, hm1, hm01, hlam_sub, hper, hdvd⟩ := thm1_hankel_periodicity hm hH hrow
  have hcor2 := cor2_numRows_le_and_eq_iff hH hm1 hm01 hlam1 hlam_sub hper
  refine hcor2.2.mpr ?_
  intro r₁ r₂ hr₁ hr₂ heq
  by_contra hne
  rcases Nat.lt_trichotomy r₁.val r₂.val with h12 | h12 | h21
  · obtain ⟨hlo, hhi, k, hk⟩ := hdvd r₁ r₂ h12 heq
    simp only [nonPeriodicRowIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    have hr2_lt : r₂.val < hankelM0 H + hankelLam H := by
      rcases hr₂ with h | h
      · exact h
      · omega
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => simp at hk; omega
      | succ k' => exact Nat.succ_le_succ (Nat.zero_le k')
    have : r₂.val - r₁.val ≥ hankelLam H := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ hk1
    omega
  · exact hne (Fin.ext h12)
  · obtain ⟨hlo, hhi, k, hk⟩ := hdvd r₂ r₁ h21 (rowEq_symm H heq)
    simp only [nonPeriodicRowIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    have hr1_lt : r₁.val < hankelM0 H + hankelLam H := by
      rcases hr₁ with h | h
      · exact h
      · omega
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => simp at hk; omega
      | succ k' => exact Nat.succ_le_succ (Nat.zero_le k')
    have : r₁.val - r₂.val ≥ hankelLam H := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ hk1
    omega

/-- **Corollary 4 (`cor4_numCols_le_numRows`):** Let `m ≤ n + 1` and `H : Mat m n Alph` be
Hankel with `#row(H) < m + 1`. Then `#col(H) ≤ #row(H)`. -/
theorem cor4_numCols_le_numRows {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph}
    (hm : m ≤ n + 1) (hH : IsHankel H) (hrow : numRows H < m + 1) :
    numCols H ≤ numRows H := by
  obtain ⟨hlam1, _, hm0, hm1, hm01, hlam_sub, hper, _⟩ := thm1_hankel_periodicity hm hH hrow
  have hcor3 := cor3_numRows_eq hm hH hrow
  by_cases hbranch : hankelLam H ≤ (hankelM1 H + n - m) - hankelM0 H
  · have hm1' : hankelM1 H + n - m ≤ n := by omega
    have hm01' : hankelM0 H < hankelM1 H + n - m := by omega
    have hperT : IsPeriodicOn (hankelFn H.transpose) (hankelLam H)
        (hankelM0 H) ((hankelM1 H + n - m) + m) := by
      refine ⟨hlam1, by omega, fun x hx1 hx2 => ?_⟩
      have heq_sum : hankelM1 H + n - m + m = hankelM1 H + n := by omega
      rw [heq_sum] at hx2
      have h1 := hankelFn_transpose hH (z := x) (by omega)
      have h2 := hankelFn_transpose hH (z := x + hankelLam H) (by omega)
      rw [h1, h2]
      exact hper.2.2 x hx1 hx2
    have hcor2T := (cor2_numRows_le_and_eq_iff (isHankel_transpose hH) hm1' hm01' hlam1 hbranch
      hperT).1
    change numCols H ≤ hankelM0 H + hankelLam H + (n - (hankelM1 H + n - m)) at hcor2T
    have harith : hankelM0 H + hankelLam H + (n - (hankelM1 H + n - m)) =
        hankelM0 H + hankelLam H + (m - hankelM1 H) := by omega
    rw [harith, ← hcor3] at hcor2T
    exact hcor2T
  · -- Only occurs when `m = n + 1` and `m₁ - m₀ = λ`, forcing `#row(H) = n + 1 ≥ #col(H)`.
    have hfull : numRows H = n + 1 := by omega
    rw [hfull]
    exact numCols_le H

private def hankelExpandRow (m0 m1 c i : Nat) : Nat :=
  if i < m0 then i
  else if i < m1 + c * (m1 - m0) then m0 + (i - m0) % (m1 - m0)
  else i - c * (m1 - m0)

private theorem hankelExpandRow_le {m m0 m1 c i : Nat} (hm1 : m1 ≤ m) (hm01 : m0 < m1)
    (hi : i ≤ m + c * (m1 - m0)) : hankelExpandRow m0 m1 c i ≤ m := by
  unfold hankelExpandRow
  split_ifs with h1 h2
  · omega
  · have hmod := Nat.mod_lt (i - m0) (by omega : 0 < m1 - m0)
    omega
  · omega

private theorem hankelExpandRow_surj {m m0 m1 c r : Nat} (hm01 : m0 < m1) (hr : r ≤ m) :
    ∃ i ≤ m + c * (m1 - m0), hankelExpandRow m0 m1 c i = r := by
  by_cases hr1 : r < m0
  · refine ⟨r, by omega, ?_⟩
    simp [hankelExpandRow, hr1]
  · by_cases hr2 : r < m1
    · refine ⟨r, by omega, ?_⟩
      unfold hankelExpandRow
      have h1 : ¬ r < m0 := hr1
      have h2 : r < m1 + c * (m1 - m0) := by omega
      have hmod : (r - m0) % (m1 - m0) = r - m0 := Nat.mod_eq_of_lt (by omega)
      simp only [h1, ↓reduceIte, h2, hmod]
      omega
    · refine ⟨r + c * (m1 - m0), by omega, ?_⟩
      unfold hankelExpandRow
      have h1 : ¬ r + c * (m1 - m0) < m0 := by omega
      have h2 : ¬ r + c * (m1 - m0) < m1 + c * (m1 - m0) := by omega
      simp only [h1, ↓reduceIte, h2]
      omega

/-- **Lemma 4 (`lemma4_hankel_expansion` with inline Hankel closure proof):**
For arbitrary `m, n` and Hankel `H : Mat m n Alph` with `#row(H) < m + 1`, there exist
`m' ≥ n` and a Hankel matrix `H̃ : Mat m' n Alph` such that `#row(H̃) = #row(H)` and
`#col(H̃) = #col(H)`. -/
theorem lemma4_hankel_expansion {m n : Nat} {Alph : Type} [DecidableEq Alph] {H : Mat m n Alph}
    (hH : IsHankel H) (hrow : numRows H < m + 1) :
    ∃ (m' : Nat) (Htilde : Mat m' n Alph),
      n ≤ m' ∧ IsHankel Htilde ∧ numRows Htilde = numRows H ∧ numCols Htilde = numCols H := by
  obtain ⟨m0, m1, hm01, heq_m01⟩ := (numRows_lt_iff_exists_rowEq H).mp hrow
  let lam := m1.val - m0.val
  let c := n
  let m' := m + c * lam
  have hm0_le : m0.val ≤ m := Nat.le_of_lt_succ m0.isLt
  have hm1_le : m1.val ≤ m := Nat.le_of_lt_succ m1.isLt
  have hlam_pos : 1 ≤ lam := by omega
  have hm'_ge : n ≤ m' := by
    have hmul : c ≤ c * lam := Nat.le_mul_of_pos_right c hlam_pos
    omega
  let φ : Fin (m' + 1) → Fin (m + 1) := fun i =>
    ⟨hankelExpandRow m0.val m1.val c i.val,
      Nat.lt_succ_of_le (hankelExpandRow_le hm1_le hm01 (Nat.le_of_lt_succ i.isLt))⟩
  let Htilde : Mat m' n Alph := fun i j => H (φ i) j
  have hper : IsPeriodicOn (hankelFn H) lam m0.val (m1.val + n) :=
    (cor1_rowEq_iff_periodic hH hm01).mp heq_m01
  let ftilde : Nat → Alph := fun z =>
    if z < m0.val then hankelFn H z
    else if z < m1.val + c * lam then hankelFn H (m0.val + (z - m0.val) % lam)
    else hankelFn H (z - c * lam)
  have htilde_diag : ∀ (i : Fin (m' + 1)) (j : Fin (n + 1)),
      Htilde i j = ftilde (i.val + j.val) := by
    intro i j
    dsimp only [Htilde, φ]
    rw [hankelFn_eq_of_add hH]
    dsimp only [hankelExpandRow, ftilde]
    have hi := i.isLt
    have hj := j.isLt
    have hlam_def : m1.val - m0.val = lam := rfl
    rw [hlam_def]
    by_cases hi1 : i.val < m0.val
    · simp only [hi1, ↓reduceIte]
      by_cases hz1 : i.val + j.val < m0.val
      · simp [hz1]
      · by_cases hz2 : i.val + j.val < m1.val + c * lam
        · simp only [hz1, ↓reduceIte, hz2]
          have hmod := Nat.mod_lt (i.val + j.val - m0.val) hlam_pos
          have hdm := Nat.div_add_mod (i.val + j.val - m0.val) lam
          have hdvd : lam ∣ ((i.val + j.val) - (m0.val + (i.val + j.val - m0.val) % lam)) :=
            ⟨(i.val + j.val - m0.val) / lam, by omega⟩
          exact (isPeriodicOn_of_dvd hper (Nat.le_add_right _ _) (by omega) (by omega) hdvd).symm
        · simp only [hz1, ↓reduceIte, hz2]
          have hcl_ge : m1.val + c * lam ≤ i.val + j.val := by omega
          have hle_z : i.val + j.val - c * lam ≤ i.val + j.val := Nat.sub_le _ _
          have hsub_eq : (i.val + j.val) - (i.val + j.val - c * lam) = lam * c := by
            rw [Nat.mul_comm lam c]; omega
          have hdvd : lam ∣ ((i.val + j.val) - (i.val + j.val - c * lam)) := ⟨c, hsub_eq⟩
          exact (isPeriodicOn_of_dvd hper (by omega) hle_z (by omega) hdvd).symm
    · by_cases hi2 : i.val < m1.val + c * lam
      · simp only [hi1, ↓reduceIte, hi2]
        have hz1 : ¬ i.val + j.val < m0.val := by omega
        have hmod_i := Nat.mod_lt (i.val - m0.val) hlam_pos
        by_cases hz2 : i.val + j.val < m1.val + c * lam
        · simp only [hz1, ↓reduceIte, hz2]
          have hmod_z := Nat.mod_lt (i.val + j.val - m0.val) hlam_pos
          let a := m0.val + (i.val - m0.val) % lam + j.val
          let b := m0.val + (i.val + j.val - m0.val) % lam
          have hmod_eq : (i.val + j.val - m0.val) % lam = ((i.val - m0.val) % lam + j.val) % lam := by
            have hsum : i.val + j.val - m0.val = (i.val - m0.val) + j.val := by omega
            rw [hsum, Nat.mod_add_mod]
          have hle_b : b ≤ a := by
            dsimp [a, b]
            rw [hmod_eq]
            have := Nat.mod_le ((i.val - m0.val) % lam + j.val) lam
            omega
          have hdvd : lam ∣ (a - b) := by
            have hdm := Nat.div_add_mod ((i.val - m0.val) % lam + j.val) lam
            refine ⟨((i.val - m0.val) % lam + j.val) / lam, ?_⟩
            dsimp [a, b]
            rw [hmod_eq]
            omega
          exact (isPeriodicOn_of_dvd hper (by dsimp [b]; omega) hle_b (by dsimp [a]; omega) hdvd).symm
        · simp only [hz1, ↓reduceIte, hz2]
          have hdm := Nat.div_add_mod (i.val - m0.val) lam
          have hk_le : (i.val - m0.val) / lam ≤ c := by
            have h2 : i.val - m0.val < (c + 1) * lam := by
              have : m1.val = m0.val + lam := by omega
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h3 : (i.val - m0.val) / lam < c + 1 :=
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
            omega
          let a := i.val + j.val - c * lam
          let b := m0.val + (i.val - m0.val) % lam + j.val
          have hab : a ≤ b := by
            dsimp [a, b]
            have hmul : ((i.val - m0.val) / lam) * lam ≤ c * lam := Nat.mul_le_mul_right lam hk_le
            rw [Nat.mul_comm] at hdm
            omega
          have hdvd : lam ∣ (b - a) := by
            refine ⟨c - (i.val - m0.val) / lam, ?_⟩
            have hsub : (c - (i.val - m0.val) / lam) * lam = c * lam - ((i.val - m0.val) / lam) * lam :=
              Nat.sub_mul c _ lam
            rw [Nat.mul_comm, hsub]
            have hrem : ((i.val - m0.val) / lam) * lam = (i.val - m0.val) - (i.val - m0.val) % lam := by
              rw [Nat.mul_comm]; omega
            dsimp [a, b]
            omega
          exact (isPeriodicOn_of_dvd hper (by dsimp [a]; omega) hab (by dsimp [b]; omega) hdvd).symm
      · simp only [hi1, ↓reduceIte, hi2]
        have hz1 : ¬ i.val + j.val < m0.val := by omega
        have hz2 : ¬ i.val + j.val < m1.val + c * lam := by omega
        simp only [hz1, ↓reduceIte, hz2]
        congr 1
        omega
  have hHtilde : IsHankel Htilde := by
    intro i₁ i₂ j₁ j₂ hadd
    rw [htilde_diag i₁ j₁, htilde_diag i₂ j₂, hadd]
  have hsurj : Function.Surjective φ := by
    intro r
    obtain ⟨i, hi, heq⟩ := hankelExpandRow_surj (c := c) hm01 (Nat.le_of_lt_succ r.isLt)
    exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, Fin.ext heq⟩
  have hrow_eq : numRows Htilde = numRows H :=
    numRows_eq_of_rowEq_equiv H Htilde φ hsurj (fun a b => Iff.rfl)
  have hcol_eq : numCols Htilde = numCols H := by
    refine numCols_eq_of_colEq_equiv H Htilde id Function.surjective_id fun j₁ j₂ => ?_
    constructor
    · intro h i
      obtain ⟨a, ha⟩ := hsurj i
      have ha' := h a
      dsimp only [Mat.transpose, Htilde] at ha'
      rw [ha] at ha'
      exact ha'
    · intro h a
      exact h (φ a)
  exact ⟨m', Htilde, hm'_ge, hHtilde, hrow_eq, hcol_eq⟩

end Theorem1AndLemma4

end PNP.HankelPeriodicExpansionCore
