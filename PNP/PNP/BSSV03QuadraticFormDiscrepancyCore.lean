/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSSV03EmbeddedRectangleCore
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quadratic forms have small bias on embedded rectangles (Beame–Saks–Sun–Vee 2003)

This module contains the algebraic half of the time-space lower bound of Beame, Saks, Sun and
Vee (J. ACM 50(2), 2003). Over the prime field `𝔽_p = ZMod p` we study the decision problem

`QF_{n,p}(x) = [x^T M x = 0]`, where `M = cauchyMat n p` with `M i j = (a_i + a_j)⁻¹`,
`a_i = i + 1`.

## Results

* `sum_suppBox_chr`: orthogonality of the additive character `ψ = ZMod.stdAddChar` summed over
  all vectors supported on a set `U`.
* `lindsey_bound` (**Lindsey's lemma with weights**): if `N` is injective from vectors supported
  on `V` to coordinates in `U`, then for all `A ⊆ 𝔽_p^U`, `C ⊆ 𝔽_p^V` and all weights of modulus
  at most one, `|∑_{u ∈ A, v ∈ C} α(u) β(v) ψ(u^T N v)|² ≤ |A| |C| p^|U|`. The proof is
  Cauchy–Schwarz followed by exact orthogonality of the rows.
* `count_dev`: for every `a`, `b` and target `s`, the number of `(u, v) ∈ A × C` with
  `u^T N v + a(u) + b(v) = s` differs from `|A| |C| / p` by at most `√(|A| |C| p^|U|)`.
  The functions `a` and `b` are arbitrary; they absorb the quadratic terms inside each side and
  the contribution of the fixed background. Complex characters handle them: an arbitrary `a(u)`
  only multiplies the summand by a unit `ψ(c a(u))`, which Lindsey's lemma allows.
* `cauchy_mulVec_injective`: every `|U| × |V|` submatrix with `|V| ≤ |U|` of the Cauchy matrix is
  injective, by the polynomial argument behind the Cauchy determinant (a nonzero polynomial of
  degree `< |V|` cannot vanish at `|U|` points).
* `bssv03_quad_form_rect_bias`: **for every embedded rectangle `R` with sides `U`, `V`, the
  number of zeros of `x^T M x` in `R` differs from `|R| / p` by at most `√(|R| p^max(|U|,|V|))`.**
  Equivalently, if `R` has density `δ` in its slice and both sides have at least `m` variables,
  the fraction of zeros deviates from `1 / p` by at most `1 / √(δ p^m)`. The same bound holds
  for every target value `s` and, multiplied by `|S|`, for every target set `S`
  (`bssv03_quad_form_rect_bias_set`).

A remark on the method: the pairwise orthogonality argument cannot be carried out with real
indicator functions alone when the quadratic terms `a(u)` inside a side are present (the sums
`∑_u 1[u^T N v + a(u) = c]` are then not determined by `N v`). We therefore use the complex
standard character of `ZMod p`, whose values have modulus one.
-/

namespace PNP.BSSV03

open Finset Matrix

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section Characters

/-- The standard additive character of `ZMod p`, `j ↦ exp(2πij/p)`. -/
noncomputable abbrev chr : AddChar (ZMod p) ℂ := ZMod.stdAddChar

/-- Character values have modulus one. -/
theorem chr_norm (a : ZMod p) : ‖(chr a : ℂ)‖ = 1 := by
  rw [chr, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Complex conjugation negates the argument of the character. -/
theorem chr_conj (a : ZMod p) : (starRingEnd ℂ) (chr a) = chr (-a) := by
  rw [chr, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

/-- The character turns finite sums into products. -/
theorem chr_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    chr (∑ i ∈ s, f i) = ∏ i ∈ s, chr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Summing the character over a line: `∑_c ψ(c t) = p [t = 0]`. -/
theorem sum_chr_mul (t : ZMod p) :
    ∑ c : ZMod p, chr (c * t) = if t = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

/-- Vectors supported on `U`. -/
def suppBox (U : Finset (Fin n)) : Finset (Fin n → ZMod p) :=
  Fintype.piFinset (fun i => if i ∈ U then univ else {0})

/-- A vector is supported on `U` when it vanishes off `U`. -/
theorem mem_suppBox {U : Finset (Fin n)} {u : Fin n → ZMod p} :
    u ∈ suppBox U ↔ ∀ i, i ∉ U → u i = 0 := by
  simp only [suppBox, Fintype.mem_piFinset]
  constructor
  · intro h i hi
    have := h i
    simpa [hi] using this
  · intro h i
    by_cases hi : i ∈ U
    · simp [hi]
    · simp [hi, h i hi]

/-- There are `p ^ |U|` vectors supported on `U`. -/
theorem card_suppBox (U : Finset (Fin n)) : (suppBox (p := p) U).card = p ^ U.card := by
  rw [suppBox, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ U then (univ : Finset (ZMod p)) else {0}).card = if i ∈ U then p else 1 := by
    intro i
    split_ifs
    · rw [card_univ, ZMod.card]
    · rfl
  simp_rw [this]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- Vectors supported on `U` are closed under subtraction. -/
theorem sub_mem_suppBox {U : Finset (Fin n)} {u v : Fin n → ZMod p} (hu : u ∈ suppBox U)
    (hv : v ∈ suppBox U) : u - v ∈ suppBox U := by
  rw [mem_suppBox] at *
  intro i hi
  simp [hu i hi, hv i hi]

/-- **Orthogonality over a box.** `∑_{u supported on U} ψ(u · w) = p^|U|` if `w` vanishes on
`U`, and `0` otherwise. -/
theorem sum_suppBox_chr (U : Finset (Fin n)) (w : Fin n → ZMod p) :
    ∑ u ∈ suppBox U, chr (u ⬝ᵥ w) = if (∀ i ∈ U, w i = 0) then (p : ℂ) ^ U.card else 0 := by
  classical
  simp_rw [dotProduct, chr_sum]
  rw [suppBox, ← prod_univ_sum (fun i => if i ∈ U then (univ : Finset (ZMod p)) else {0})
    (fun i a => chr (a * w i))]
  have hfac : ∀ i, ∑ a ∈ (if i ∈ U then (univ : Finset (ZMod p)) else {0}), chr (a * w i) =
      if i ∈ U then (if w i = 0 then (p : ℂ) else 0) else 1 := by
    intro i
    by_cases hi : i ∈ U
    · simp only [hi, ite_true]
      exact sum_chr_mul (w i)
    · simp [hi]
  simp_rw [hfac]
  rw [prod_ite_mem, univ_inter]
  split_ifs with h
  · rw [prod_congr rfl (g := fun _ => (p : ℂ)) (fun i hi => by simp [h i hi]), prod_const]
  · push Not at h
    obtain ⟨i, hi, hwi⟩ := h
    exact prod_eq_zero hi (by simp [hwi])

end Characters

section Lindsey

/-- `|z|² = z z̄` for complex numbers. -/
theorem norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Lindsey's lemma with weights.** Let `N` be injective from vectors supported on `V` to their
`U`-coordinates. For `A ⊆ 𝔽_p^U`, `C ⊆ 𝔽_p^V` and weights `α`, `β` of modulus at most one,
`|∑_{u ∈ A} ∑_{v ∈ C} α(u) β(v) ψ(u^T N v)|² ≤ |A| |C| p^|U|`. -/
theorem lindsey_bound (U V : Finset (Fin n)) (N : Matrix (Fin n) (Fin n) (ZMod p))
    (hN : ∀ v ∈ suppBox V, (∀ i ∈ U, (N *ᵥ v) i = 0) → v = 0)
    (A C : Finset (Fin n → ZMod p)) (hA : A ⊆ suppBox U) (hC : C ⊆ suppBox V)
    (α β : (Fin n → ZMod p) → ℂ) (hα : ∀ u, ‖α u‖ ≤ 1) (hβ : ∀ v, ‖β v‖ ≤ 1) :
    ‖∑ u ∈ A, ∑ v ∈ C, α u * β v * chr (u ⬝ᵥ N *ᵥ v)‖ ^ 2 ≤
      A.card * C.card * (p : ℝ) ^ U.card := by
  classical
  set g : (Fin n → ZMod p) → ℂ := fun u => ∑ v ∈ C, β v * chr (u ⬝ᵥ N *ᵥ v) with hg
  have hrewrite : ∑ u ∈ A, ∑ v ∈ C, α u * β v * chr (u ⬝ᵥ N *ᵥ v) = ∑ u ∈ A, α u * g u := by
    refine sum_congr rfl (fun u _ => ?_)
    rw [hg, mul_sum]
    exact sum_congr rfl (fun v _ => by ring)
  rw [hrewrite]
  have h1 : ‖∑ u ∈ A, α u * g u‖ ≤ ∑ u ∈ A, ‖g u‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum (fun u _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hα u)
  have h2 : (∑ u ∈ A, ‖g u‖) ^ 2 ≤ A.card * ∑ u ∈ A, ‖g u‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have h3 : ∑ u ∈ A, ‖g u‖ ^ 2 ≤ ∑ u ∈ suppBox U, ‖g u‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
  -- The key identity: `∑_u |g u|² = p^|U| ∑_v |β v|²`.
  have hkey : ∑ u ∈ suppBox U, ‖g u‖ ^ 2 = (p : ℝ) ^ U.card * ∑ v ∈ C, ‖β v‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.ofReal_pow, norm_sq_eq_mul_conj]
    have hexp : ∀ u, g u * (starRingEnd ℂ) (g u) =
        ∑ v ∈ C, ∑ v' ∈ C, β v * (starRingEnd ℂ) (β v') * chr (u ⬝ᵥ N *ᵥ (v - v')) := by
      intro u
      rw [hg, map_sum, sum_mul_sum]
      refine sum_congr rfl (fun v _ => sum_congr rfl (fun v' _ => ?_))
      rw [map_mul, chr_conj, mulVec_sub, dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [hexp]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun v hv => ?_)
    rw [sum_comm]
    simp_rw [← mul_sum, sum_suppBox_chr]
    have hcond : ∀ v' ∈ C, (∀ i ∈ U, (N *ᵥ (v - v')) i = 0) ↔ v' = v := by
      intro v' hv'
      constructor
      · intro h
        have := hN (v - v') (sub_mem_suppBox (hC hv) (hC hv')) h
        exact (sub_eq_zero.mp this).symm
      · rintro rfl i _
        simp
    rw [sum_congr rfl (fun v' hv' => by rw [if_congr (hcond v' hv') rfl rfl])]
    simp_rw [mul_ite, mul_zero]
    simp only [sum_ite_eq', hv, ite_true]
    ring
  have h4 : ∑ v ∈ C, ‖β v‖ ^ 2 ≤ C.card := by
    calc ∑ v ∈ C, ‖β v‖ ^ 2 ≤ ∑ _v ∈ C, (1 : ℝ) :=
          sum_le_sum (fun v _ => pow_le_one₀ (norm_nonneg _) (hβ v))
      _ = C.card := by rw [sum_const, nsmul_eq_mul, mul_one]
  calc ‖∑ u ∈ A, α u * g u‖ ^ 2 ≤ (∑ u ∈ A, ‖g u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ A.card * ∑ u ∈ A, ‖g u‖ ^ 2 := h2
    _ ≤ A.card * ∑ u ∈ suppBox U, ‖g u‖ ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = A.card * ((p : ℝ) ^ U.card * ∑ v ∈ C, ‖β v‖ ^ 2) := by rw [hkey]
    _ ≤ A.card * ((p : ℝ) ^ U.card * C.card) := by gcongr
    _ = A.card * C.card * (p : ℝ) ^ U.card := by ring

end Lindsey

section Counting

/-- The indicator of `t = 0` as a character average. -/
theorem indicator_eq_avg (t : ZMod p) :
    (if t = 0 then (1 : ℂ) else 0) = (1 / p) * ∑ c : ZMod p, chr (c * t) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_chr_mul]
  split_ifs <;> simp [hp]

/-- **Bias of a twisted bilinear form on a product set.** Let `N` be injective from vectors
supported on `V` to their `U`-coordinates, `A ⊆ 𝔽_p^U` and `C ⊆ 𝔽_p^V`. For arbitrary functions
`a`, `b` and every target `s`, the number of pairs `(u, v) ∈ A × C` with
`u^T N v + a(u) + b(v) = s` differs from `|A| |C| / p` by at most `√(|A| |C| p^|U|)`. -/
theorem count_dev (U V : Finset (Fin n)) (N : Matrix (Fin n) (Fin n) (ZMod p))
    (hN : ∀ v ∈ suppBox V, (∀ i ∈ U, (N *ᵥ v) i = 0) → v = 0)
    (A C : Finset (Fin n → ZMod p)) (hA : A ⊆ suppBox U) (hC : C ⊆ suppBox V)
    (a b : (Fin n → ZMod p) → ZMod p) (s : ZMod p) :
    |(((A ×ˢ C).filter (fun uv => uv.1 ⬝ᵥ N *ᵥ uv.2 + a uv.1 + b uv.2 = s)).card : ℝ) -
        A.card * C.card / p| ≤ Real.sqrt (A.card * C.card * (p : ℝ) ^ U.card) := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set Q : (Fin n → ZMod p) × (Fin n → ZMod p) → ZMod p :=
    fun uv => uv.1 ⬝ᵥ N *ᵥ uv.2 + a uv.1 + b uv.2 with hQ
  set B : ℝ := Real.sqrt (A.card * C.card * (p : ℝ) ^ U.card) with hB
  -- character sum for a fixed frequency
  set Sc : ZMod p → ℂ := fun c => ∑ uv ∈ A ×ˢ C, chr (c * (Q uv - s)) with hSc
  have hcount : ((((A ×ˢ C).filter (fun uv => Q uv = s)).card : ℕ) : ℂ) =
      (1 / p) * ∑ c : ZMod p, Sc c := by
    rw [card_filter, hSc, sum_comm, mul_sum]
    push_cast
    refine sum_congr rfl (fun uv _ => ?_)
    rw [← indicator_eq_avg]
    by_cases h : Q uv = s
    · simp [h]
    · simp [h, sub_eq_zero]
  have hS0 : Sc 0 = A.card * C.card := by
    simp [hSc, card_product]
  have hSbound : ∀ c : ZMod p, c ≠ 0 → ‖Sc c‖ ≤ B := by
    intro c hc
    have hNc : ∀ v ∈ suppBox V, (∀ i ∈ U, ((c • N) *ᵥ v) i = 0) → v = 0 := by
      intro v hv h
      refine hN v hv (fun i hi => ?_)
      have := h i hi
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hc
    have hrew : Sc c = ∑ u ∈ A, ∑ v ∈ C, chr (c * a u) * chr (c * (b v - s)) *
        chr (u ⬝ᵥ (c • N) *ᵥ v) := by
      simp only [hSc]
      rw [sum_product]
      refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      congr 1
      simp only [hQ]
      ring
    have hl := lindsey_bound U V (c • N) hNc A C hA hC (fun u => chr (c * a u))
      (fun v => chr (c * (b v - s))) (fun u => (chr_norm _).le) (fun v => (chr_norm _).le)
    rw [hrew, hB]
    exact Real.le_sqrt_of_sq_le hl
  have hsplit : ∑ c : ZMod p, Sc c = Sc 0 + ∑ c ∈ univ.erase 0, Sc c :=
    (add_sum_erase _ _ (mem_univ 0)).symm
  have hdiff : (((((A ×ˢ C).filter (fun uv => Q uv = s)).card : ℝ) -
      A.card * C.card / p : ℝ) : ℂ) = (1 / p) * ∑ c ∈ univ.erase 0, Sc c := by
    push_cast
    rw [hcount, hsplit, hS0]
    field_simp
    ring
  have hnorm : ‖∑ c ∈ univ.erase (0 : ZMod p), Sc c‖ ≤ (p - 1) * B := by
    calc ‖∑ c ∈ univ.erase (0 : ZMod p), Sc c‖ ≤ ∑ c ∈ univ.erase (0 : ZMod p), ‖Sc c‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _c ∈ univ.erase (0 : ZMod p), B :=
          sum_le_sum (fun c hc => hSbound c (ne_of_mem_erase hc))
      _ = (p - 1) * B := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul]
          rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le]
          push_cast
          ring
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have habs : |((((A ×ˢ C).filter (fun uv => Q uv = s)).card : ℝ) - A.card * C.card / p)| =
      ‖(1 / (p : ℂ)) * ∑ c ∈ univ.erase 0, Sc c‖ := by
    rw [← hdiff, Complex.norm_real, Real.norm_eq_abs]
  show |((((A ×ˢ C).filter (fun uv => Q uv = s)).card : ℝ) - A.card * C.card / p)| ≤ B
  rw [habs, norm_mul]
  have hinv : ‖(1 / (p : ℂ))‖ = 1 / p := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hinv]
  calc 1 / (p : ℝ) * ‖∑ c ∈ univ.erase 0, Sc c‖ ≤ 1 / p * ((p - 1) * B) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ B := by
        rw [← mul_assoc, show 1 / (p : ℝ) * (p - 1) = 1 - 1 / p by field_simp]
        have : 0 ≤ 1 / (p : ℝ) := by positivity
        nlinarith

end Counting

section Cauchy

/-- The nodes `a_i = i + 1` of the Cauchy matrix. -/
def cauchyNode (i : Fin n) : ZMod p := ((i : ℕ) + 1 : ℕ)

/-- The symmetric Cauchy matrix `M i j = (a_i + a_j)⁻¹` over `𝔽_p`. -/
def cauchyMat (n p : ℕ) [Fact p.Prime] : Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => (cauchyNode i + cauchyNode j)⁻¹

/-- The Cauchy matrix `(a_i + a_j)⁻¹` is symmetric. -/
theorem cauchyMat_isSymm : (cauchyMat n p).IsSymm := by
  ext i j
  simp only [transpose_apply, cauchyMat]
  rw [add_comm]

/-- When `2 n < p`, no two nodes add up to zero in `𝔽_p`. -/
theorem cauchyNode_add_ne_zero (hp : 2 * n < p) (i j : Fin n) :
    cauchyNode (p := p) i + cauchyNode j ≠ 0 := by
  rw [cauchyNode, cauchyNode, ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- When `n < p`, the nodes `a_i = i + 1` are distinct in `𝔽_p`. -/
theorem cauchyNode_injective (hp : n < p) : Function.Injective (cauchyNode (n := n) (p := p)) := by
  intro i j h
  have h' := congrArg ZMod.val h
  simp only [cauchyNode, ZMod.val_natCast] at h'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact Fin.ext (by omega)

/-- **Every tall submatrix of the Cauchy matrix is injective.** If `|V| ≤ |U|` and `v` is
supported on `V` with `(M v)_i = 0` for all `i ∈ U`, then `v = 0`. The polynomial
`P(X) = ∑_{j ∈ V} v_j ∏_{k ∈ V \ {j}} (X + a_k)` has degree `< |V|` and vanishes at the `|U|`
points `a_i`, `i ∈ U`; hence `P = 0`, and evaluating at `-a_j` gives `v_j = 0`. -/
theorem cauchy_mulVec_injective (hp : 2 * n < p) (U V : Finset (Fin n)) (hcard : V.card ≤ U.card) :
    ∀ v ∈ suppBox V, (∀ i ∈ U, (cauchyMat n p *ᵥ v) i = 0) → v = 0 := by
  classical
  intro v hv hzero
  rw [mem_suppBox] at hv
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · funext j
    exact hv j (by simp [hVe])
  set y : Fin n → ZMod p := fun k => -cauchyNode k with hy
  set P : Polynomial (ZMod p) :=
    ∑ j ∈ V, Polynomial.C (v j) * Lagrange.nodal (V.erase j) y with hP
  have hinj : Function.Injective (cauchyNode (n := n) (p := p)) := cauchyNode_injective (by omega)
  have hyinj : Function.Injective y := fun a b h => hinj (neg_inj.mp h)
  have hmv : ∀ i, (cauchyMat n p *ᵥ v) i = ∑ j ∈ V, (cauchyNode i + cauchyNode j)⁻¹ * v j := by
    intro i
    simp only [mulVec, dotProduct, cauchyMat]
    exact (sum_subset (subset_univ V) (fun j _ hj => by simp [hv j hj])).symm
  have heval : ∀ i ∈ U, P.eval (cauchyNode i) = 0 := by
    intro i hi
    have hprod : ∀ j ∈ V, (∏ k ∈ V.erase j, (cauchyNode i - y k)) =
        (∏ k ∈ V, (cauchyNode i + cauchyNode k)) * (cauchyNode i + cauchyNode j)⁻¹ := by
      intro j hj
      rw [← mul_prod_erase V (fun k => cauchyNode i + cauchyNode k) hj]
      have hne := cauchyNode_add_ne_zero hp i j
      have hc : ∏ k ∈ V.erase j, (cauchyNode i - y k) =
          ∏ k ∈ V.erase j, (cauchyNode i + cauchyNode k) :=
        prod_congr rfl (fun k _ => by simp [hy, sub_neg_eq_add])
      rw [hc, mul_comm (cauchyNode i + cauchyNode j), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [hP, Polynomial.eval_finsetSum]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_nodal]
    rw [sum_congr rfl (fun j hj => by rw [hprod j hj])]
    have : ∑ j ∈ V, v j * ((∏ k ∈ V, (cauchyNode i + cauchyNode k)) *
        (cauchyNode i + cauchyNode j)⁻¹) =
        (∏ k ∈ V, (cauchyNode i + cauchyNode k)) * (cauchyMat n p *ᵥ v) i := by
      rw [hmv, mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    rw [this, hzero i hi, mul_zero]
  have hdeg : P.natDegree < (U.image (cauchyNode (n := n) (p := p))).card := by
    rw [card_image_of_injective _ hinj]
    have : P.natDegree ≤ V.card - 1 := by
      rw [hP]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Lagrange.natDegree_nodal, card_erase_of_mem hj]
    have := hVne.card_pos
    omega
  have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact heval i hi) hdeg
  funext j0
  by_cases hj0 : j0 ∈ V
  · have hev : P.eval (y j0) = v j0 * ∏ k ∈ V.erase j0, (y j0 - y k) := by
      rw [hP, Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_nodal]
      rw [← add_sum_erase V _ hj0]
      have : ∑ j ∈ V.erase j0, v j * ∏ k ∈ V.erase j, (y j0 - y k) = 0 := by
        refine sum_eq_zero (fun j hj => ?_)
        have hj0j : j0 ∈ V.erase j := mem_erase.mpr ⟨(ne_of_mem_erase hj).symm, hj0⟩
        rw [prod_eq_zero hj0j (sub_self _), mul_zero]
      rw [this, add_zero]
    have hne : ∏ k ∈ V.erase j0, (y j0 - y k) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro k hk
      exact sub_ne_zero.mpr (fun h => (ne_of_mem_erase hk) (hyinj h).symm)
    rw [hP0, Polynomial.eval_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_right hne
  · exact hv j0 hj0

end Cauchy

section Rectangle

/-- The quadratic form `x ↦ x^T N x`. -/
def qform (N : Matrix (Fin n) (Fin n) (ZMod p)) (x : Fin n → ZMod p) : ZMod p := x ⬝ᵥ N *ᵥ x

/-- **Polarization.** For symmetric `N`,
`Q(u + v + w) = 2 u^T N v + Q(u + w) + (Q(v + w) - Q(w))`. -/
theorem qform_polar {N : Matrix (Fin n) (Fin n) (ZMod p)} (hN : N.IsSymm)
    (u v w : Fin n → ZMod p) :
    qform N (u + v + w) = u ⬝ᵥ ((2 : ZMod p) • N) *ᵥ v + qform N (u + w) +
      (qform N (v + w) - qform N w) := by
  have hsym : ∀ a b : Fin n → ZMod p, b ⬝ᵥ N *ᵥ a = a ⬝ᵥ N *ᵥ b := by
    intro a b
    have : vecMul b N = N *ᵥ b := by
      conv_lhs => rw [← hN.eq]
      exact vecMul_transpose N b
    rw [dotProduct_mulVec, this, dotProduct_comm]
  simp only [qform, mulVec_add, dotProduct_add, add_dotProduct, smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  rw [hsym u v, hsym u w, hsym v w]
  ring

/-- Restriction of a vector to a set of coordinates, padded with zeros. -/
def maskZ (s : Finset (Fin n)) (x : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => if i ∈ s then x i else 0

/-- A restriction to `s` is supported on `s`. -/
theorem maskZ_mem_suppBox (s : Finset (Fin n)) (x : Fin n → ZMod p) :
    maskZ s x ∈ suppBox s := by
  rw [mem_suppBox]
  intro i hi
  simp [maskZ, hi]

/-- The background of an embedded rectangle, padded with zeros on the sides. -/
def bgVec (U V : Finset (Fin n)) (z : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => if i ∈ U ∨ i ∈ V then 0 else z i

/-- **Counting in an embedded rectangle.** For an embedded rectangle `R` with sides `U`, `V`, the
map `x ↦ (x|_U, x|_V)` is a bijection from `R` onto `A × C`, where `A`, `C` are the projections;
it transports every predicate. -/
theorem card_filter_rect {U V : Finset (Fin n)} {z : Fin n → ZMod p}
    {R : Finset (Fin n → ZMod p)} (hR : IsEmbeddedRect U V z R) (P : (Fin n → ZMod p) → Prop)
    [DecidablePred P] :
    (R.filter P).card = ((R.image (maskZ U) ×ˢ R.image (maskZ V)).filter
      (fun uv => P (uv.1 + uv.2 + bgVec U V z))).card := by
  classical
  have hdecomp : ∀ x ∈ R, maskZ U x + maskZ V x + bgVec U V z = x := by
    intro x hx
    funext i
    simp only [Pi.add_apply, maskZ, bgVec]
    by_cases hU : i ∈ U
    · have hV : i ∉ V := Finset.disjoint_left.mp hR.disjoint hU
      simp [hU, hV]
    · by_cases hV : i ∈ V
      · simp [hU, hV]
      · simp [hU, hV, hR.background x hx i hU hV]
  have hmem : ∀ x1 ∈ R, ∀ x2 ∈ R, maskZ U x1 + maskZ V x2 + bgVec U V z ∈ R := by
    intro x1 h1 x2 h2
    convert hR.mix_mem x1 h1 x2 h2 using 1
    funext i
    simp only [Pi.add_apply, maskZ, bgVec, mixOn]
    by_cases hU : i ∈ U
    · have hV : i ∉ V := Finset.disjoint_left.mp hR.disjoint hU
      simp [hU, hV]
    · by_cases hV : i ∈ V
      · simp [hU, hV]
      · simp [hU, hV, hR.background x1 h1 i hU hV]
  refine card_nbij' (fun x => (maskZ U x, maskZ V x)) (fun uv => uv.1 + uv.2 + bgVec U V z)
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    refine ⟨mem_product.mpr ⟨mem_image_of_mem _ hx.1, mem_image_of_mem _ hx.1⟩, ?_⟩
    rw [hdecomp x hx.1]
    exact hx.2
  · intro uv huv
    rw [mem_coe, mem_filter, mem_product] at huv
    rw [mem_coe, mem_filter]
    obtain ⟨⟨h1, h2⟩, hP⟩ := huv
    obtain ⟨x1, hx1, e1⟩ := mem_image.mp h1
    obtain ⟨x2, hx2, e2⟩ := mem_image.mp h2
    refine ⟨?_, hP⟩
    show uv.1 + uv.2 + bgVec U V z ∈ R
    rw [← e1, ← e2]
    exact hmem x1 hx1 x2 hx2
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    exact hdecomp x hx.1
  · intro uv huv
    rw [mem_coe, mem_filter, mem_product] at huv
    obtain ⟨⟨h1, h2⟩, _⟩ := huv
    obtain ⟨x1, _, e1⟩ := mem_image.mp h1
    obtain ⟨x2, _, e2⟩ := mem_image.mp h2
    have hu : ∀ i, i ∉ U → uv.1 i = 0 := mem_suppBox.mp (e1 ▸ maskZ_mem_suppBox U x1)
    have hv : ∀ i, i ∉ V → uv.2 i = 0 := mem_suppBox.mp (e2 ▸ maskZ_mem_suppBox V x2)
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [maskZ, Pi.add_apply, bgVec]
      by_cases hU : i ∈ U
      · have hV : i ∉ V := Finset.disjoint_left.mp hR.disjoint hU
        simp [hU, hv i hV]
      · simp [hU, hu i hU]
    · simp only [maskZ, Pi.add_apply, bgVec]
      by_cases hV : i ∈ V
      · have hU : i ∉ U := Finset.disjoint_right.mp hR.disjoint hV
        simp [hV, hu i hU]
      · simp [hV, hv i hV]

/-- The size of an embedded rectangle is the product of the sizes of its projections. -/
theorem card_rect {U V : Finset (Fin n)} {z : Fin n → ZMod p} {R : Finset (Fin n → ZMod p)}
    (hR : IsEmbeddedRect U V z R) :
    R.card = (R.image (maskZ U)).card * (R.image (maskZ V)).card := by
  classical
  have := card_filter_rect hR (fun _ => True)
  rw [filter_true_of_mem (fun _ _ => trivial), filter_true_of_mem (fun _ _ => trivial),
    card_product] at this
  exact this

/-- The bias bound when the second side is the smaller one. -/
theorem rect_bias_aux {N : Matrix (Fin n) (Fin n) (ZMod p)} (hsym : N.IsSymm)
    (hp2 : (2 : ZMod p) ≠ 0) {U V : Finset (Fin n)}
    (hinj : ∀ v ∈ suppBox V, (∀ i ∈ U, (N *ᵥ v) i = 0) → v = 0)
    {z : Fin n → ZMod p} {R : Finset (Fin n → ZMod p)} (hR : IsEmbeddedRect U V z R)
    (s : ZMod p) :
    |((R.filter (fun x => qform N x = s)).card : ℝ) - R.card / p| ≤
      Real.sqrt (R.card * (p : ℝ) ^ U.card) := by
  classical
  set A := R.image (maskZ U)
  set C := R.image (maskZ V)
  set w := bgVec U V z
  have hA : A ⊆ suppBox U := fun u hu => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    exact maskZ_mem_suppBox U x
  have hC : C ⊆ suppBox V := fun v hv => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hv
    exact maskZ_mem_suppBox V x
  have h2N : ∀ v ∈ suppBox V, (∀ i ∈ U, (((2 : ZMod p) • N) *ᵥ v) i = 0) → v = 0 := by
    intro v hv h
    refine hinj v hv (fun i hi => ?_)
    have := h i hi
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hp2
  have hcnt := card_filter_rect hR (fun x => qform N x = s)
  have hfilt : ((A ×ˢ C).filter (fun uv => qform N (uv.1 + uv.2 + w) = s)) =
      ((A ×ˢ C).filter (fun uv => uv.1 ⬝ᵥ ((2 : ZMod p) • N) *ᵥ uv.2 + qform N (uv.1 + w) +
        (qform N (uv.2 + w) - qform N w) = s)) := by
    refine filter_congr (fun uv _ => ?_)
    rw [qform_polar hsym]
  have hdev := count_dev U V ((2 : ZMod p) • N) h2N A C hA hC (fun u => qform N (u + w))
    (fun v => qform N (v + w) - qform N w) s
  rw [hcnt, hfilt, card_rect hR]
  push_cast
  exact hdev

/-- **BSSV03 bias bound for quadratic forms on embedded rectangles.** Let `N` be symmetric and
let every submatrix `N_{U,V}` with disjoint `U`, `V` and `|V| ≤ |U|` be injective. Then for every
embedded rectangle `R` with sides `U`, `V` and every target `s`, the number of `x ∈ R` with
`x^T N x = s` differs from `|R| / p` by at most `√(|R| p^max(|U|,|V|))`. -/
theorem quad_form_rect_bias_of_inj {N : Matrix (Fin n) (Fin n) (ZMod p)} (hsym : N.IsSymm)
    (hp2 : (2 : ZMod p) ≠ 0)
    (hinj : ∀ U V : Finset (Fin n), V.card ≤ U.card →
      ∀ v ∈ suppBox V, (∀ i ∈ U, (N *ᵥ v) i = 0) → v = 0)
    {U V : Finset (Fin n)} {z : Fin n → ZMod p} {R : Finset (Fin n → ZMod p)}
    (hR : IsEmbeddedRect U V z R) (s : ZMod p) :
    |((R.filter (fun x => qform N x = s)).card : ℝ) - R.card / p| ≤
      Real.sqrt (R.card * (p : ℝ) ^ max U.card V.card) := by
  rcases le_total V.card U.card with h | h
  · rw [max_eq_left h]
    exact rect_bias_aux hsym hp2 (hinj U V h) hR s
  · rw [max_eq_right h]
    exact rect_bias_aux hsym hp2 (hinj V U h) hR.symm s

/-- In `𝔽_p` with `p > 2`, the element `2` is nonzero. -/
theorem two_ne_zero_of_lt (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  omega

/-- The quadratic-form decision problem `QF_{n,p}(x) = [x^T M x = 0]` for the Cauchy matrix. -/
def QF (n p : ℕ) [Fact p.Prime] (x : Fin n → ZMod p) : Bool := decide (qform (cauchyMat n p) x = 0)

/-- **BSSV03 bias bound for `QF`.** For `p` prime with `2 n < p` and `2 < p`, and every embedded
rectangle `R` with sides `U`, `V`, the number of `x ∈ R` with `x^T M x = s` differs from
`|R| / p` by at most `√(|R| p^max(|U|,|V|))`. In particular, if both sides have at least `m`
variables and `R` has density `δ` in its slice, the fraction of zeros of the quadratic form in
`R` deviates from `1/p` by at most `1 / √(δ p^m)`. -/
theorem bssv03_quad_form_rect_bias (hp : 2 * n < p) (hp2 : 2 < p) {U V : Finset (Fin n)}
    {z : Fin n → ZMod p} {R : Finset (Fin n → ZMod p)} (hR : IsEmbeddedRect U V z R)
    (s : ZMod p) :
    |((R.filter (fun x => qform (cauchyMat n p) x = s)).card : ℝ) - R.card / p| ≤
      Real.sqrt (R.card * (p : ℝ) ^ max U.card V.card) :=
  quad_form_rect_bias_of_inj cauchyMat_isSymm (two_ne_zero_of_lt hp2)
    (fun U V h => cauchy_mulVec_injective hp U V h) hR s

/-- Target-set version of `bssv03_quad_form_rect_bias`: for every set `S` of values, the number
of `x ∈ R` with `x^T M x ∈ S` differs from `|S| |R| / p` by at most `|S| √(|R| p^max(|U|,|V|))`. -/
theorem bssv03_quad_form_rect_bias_set (hp : 2 * n < p) (hp2 : 2 < p) {U V : Finset (Fin n)}
    {z : Fin n → ZMod p} {R : Finset (Fin n → ZMod p)} (hR : IsEmbeddedRect U V z R)
    (S : Finset (ZMod p)) :
    |((R.filter (fun x => qform (cauchyMat n p) x ∈ S)).card : ℝ) - S.card * R.card / p| ≤
      S.card * Real.sqrt (R.card * (p : ℝ) ^ max U.card V.card) := by
  classical
  have hsplit : (R.filter (fun x => qform (cauchyMat n p) x ∈ S)).card =
      ∑ s ∈ S, (R.filter (fun x => qform (cauchyMat n p) x = s)).card := by
    rw [card_eq_sum_card_fiberwise (f := qform (cauchyMat n p)) (t := S)
      (s := R.filter (fun x => qform (cauchyMat n p) x ∈ S))
      (fun x hx => mem_coe.mpr (mem_filter.mp hx).2)]
    refine sum_congr rfl (fun s hs => congrArg card ?_)
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 ▸ hs⟩, h3⟩
  rw [hsplit]
  push_cast
  have : (S.card : ℝ) * R.card / p = ∑ _s ∈ S, (R.card : ℝ) / p := by
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [this, ← sum_sub_distrib]
  calc |∑ s ∈ S, (((R.filter (fun x => qform (cauchyMat n p) x = s)).card : ℝ) - R.card / p)|
      ≤ ∑ s ∈ S, |((R.filter (fun x => qform (cauchyMat n p) x = s)).card : ℝ) - R.card / p| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ S, Real.sqrt (R.card * (p : ℝ) ^ max U.card V.card) :=
        sum_le_sum (fun s _ => bssv03_quad_form_rect_bias hp hp2 hR s)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Rectangle


end PNP.BSSV03
