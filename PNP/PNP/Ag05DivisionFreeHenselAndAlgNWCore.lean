/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ag05AlgCircuitAndHSGLowerBoundCore
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Division-Free Hensel Lifting and the Algebraic Nisan–Wigderson Hitting-Set Generator (Agrawal 2005)

This module proves Direction 2 of Manindra Agrawal, *"Proving Lower Bounds Via Pseudo-random
Generators"*, *25th FSTTCS 2005*, LNCS 3821, pp. 92–105 (`doi:10.1007/11590156_6`): any
multilinear polynomial `f(y_1, ..., y_m)` with super-polynomial algebraic circuit complexity over
a characteristic-zero field yields a black-box hitting-set generator for algebraic circuits via
the algebraic Nisan–Wigderson polynomial map `z ↦ (f(z|_{S_1}), ..., f(z|_{S_n}))`.

1. **Schwartz–Zippel Grid Non-Vanishing (`exists_grid_eval_ne_zero`):**
   Derives grid non-vanishing for any nonzero `p : MvPolynomial (Fin n) 𝔽` over an integral
   domain on any grid `S^n` with `p.totalDegree < S.card`.
2. **Hasse Derivatives in `T` and Polynomial-Size Jet Circuits (`hasseDerivT`, `hasseDerivCircuit`):**
   Extracts the `r`-th Hasse derivative `[ε^r] Q(T + ε, y)` in DAG size `O(r^2 · size Q)`,
   proves the exact algebraic Taylor expansion `substT (f + e) Q = ∑_r substT f (H_r Q) · e^r`
   and the characteristic-zero composition law `H_1 (H_r Q) = (r + 1) · H_{r+1} Q`.
3. **Division-Free Linear Hensel Lifting (`ag05_division_free_hensel_circuit`):**
   Given `Q(f(y), y) = 0` with `c := (∂Q/∂T)(f(0), 0) ≠ 0`, the zero-division fixed-point
   iteration `g_{t+1} = g_t - c⁻¹ · Q(g_t, y)` satisfies `g_t - f ∈ ⟨y⟩^{t+1}` by pure
   polynomial ring algebra. After `m` steps (`deg f ≤ m`), Strassen truncation recovers
   `truncDeg m g_m = f` exactly in an explicit `AlgCircuit 𝔽 m` of size `O(m^3 · size Q)`.
4. **Minimal Vanishing Derivative + Shift (`ag05_nonzero_annihilator_gives_small_circuit`):**
   From ANY nonzero circuit `Q(T, y)` annihilating `f` over a characteristic-zero field, passes
   to the minimal non-vanishing Hasse derivative, shifts `y ↦ y + b` by Schwartz–Zippel, and
   extracts a polynomial-size circuit for `f`.
5. **Algebraic NW Generator & Direction 2 (`ag05_hard_poly_implies_alg_nw_hsg`):**
   Combines combinatorial `(n, t, m, a)`-designs (`AlgNWDesign`), subset-prefix circuits of
   size `≤ 3 · 2^a` for restricted multilinear blocks, and the algebraic hybrid argument to
   prove that circuit hardness of `f` produces an explicit black-box hitting set of size `|S|^t`.
-/

namespace PNP.Ag05DivisionFreeHenselAndAlgNWCore

open MvPolynomial
open PNP.Ag05AlgCircuitAndHSGLowerBoundCore

/-! ## Section 1: Schwartz–Zippel Grid Non-Vanishing -/

/-- Over any integral domain `𝔽`, a nonzero `n`-variate polynomial `p` of total degree `< |S|`
does not vanish identically on the grid `S^n`. -/
theorem exists_grid_eval_ne_zero {𝔽 : Type*} [CommRing 𝔽] [IsDomain 𝔽] [DecidableEq 𝔽]
    {n : ℕ} {p : MvPolynomial (Fin n) 𝔽} (hp : p ≠ 0) (S : Finset 𝔽)
    (hdeg : p.totalDegree < S.card) :
    ∃ x : Fin n → 𝔽, (∀ i : Fin n, x i ∈ S) ∧ MvPolynomial.eval x p ≠ 0 := by
  have hSpos : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hdeg
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp S
  set grid := Fintype.piFinset (fun _ : Fin n => S)
  set zeros := grid.filter (fun f => MvPolynomial.eval f p = 0)
  have hgridCard : grid.card = S.card ^ n := by
    simp [grid, Fintype.card_piFinset]
  have hSposQ : (0 : NNRat) < (S.card : NNRat) := by exact_mod_cast hSpos
  have hlt_one : (p.totalDegree : NNRat) / (S.card : NNRat) < 1 := by
    rw [div_lt_one hSposQ]
    exact_mod_cast hdeg
  have hratio_lt : (zeros.card : NNRat) / ((S.card : NNRat) ^ n) < 1 :=
    lt_of_le_of_lt hsz hlt_one
  have hpowPos : (0 : NNRat) < (S.card : NNRat) ^ n := pow_pos hSposQ n
  have hzeros_lt : zeros.card < grid.card := by
    rw [hgridCard]
    have hnn : (zeros.card : NNRat) < (S.card : NNRat) ^ n := by
      rwa [div_lt_one hpowPos] at hratio_lt
    exact_mod_cast hnn
  have hdiff : (grid \ zeros).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : grid ⊆ zeros := Finset.sdiff_eq_empty_iff_subset.mp hempty
    exact not_lt_of_ge (Finset.card_le_card hsub) hzeros_lt
  obtain ⟨x, hx⟩ := hdiff
  rw [Finset.mem_sdiff] at hx
  refine ⟨x, fun i => (Fintype.mem_piFinset.mp hx.1) i, ?_⟩
  intro hzero
  exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, hzero⟩)

/-- Canonical `D + 1`-element natural-number grid `{0, 1, ..., D}` embedded in a
characteristic-zero ring `𝔽`. -/
def natGrid (𝔽 : Type*) [Semiring 𝔽] [DecidableEq 𝔽] (D : ℕ) : Finset 𝔽 :=
  (Finset.range (D + 1)).image (fun k : ℕ => (k : 𝔽))

/-- Over a characteristic-zero ring `𝔽`, `natGrid 𝔽 D` has cardinality `D + 1`. -/
theorem card_natGrid (𝔽 : Type*) [Semiring 𝔽] [CharZero 𝔽] [DecidableEq 𝔽] (D : ℕ) :
    (natGrid 𝔽 D).card = D + 1 := by
  rw [natGrid, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

/-- Over a characteristic-zero integral domain `𝔽`, every nonzero multivariate polynomial `p`
is nonzero at some point `x : Fin n → 𝔽`. -/
theorem exists_eval_ne_zero {𝔽 : Type*} [CommRing 𝔽] [IsDomain 𝔽] [CharZero 𝔽] [DecidableEq 𝔽]
    {n : ℕ} {p : MvPolynomial (Fin n) 𝔽} (hp : p ≠ 0) :
    ∃ x : Fin n → 𝔽, MvPolynomial.eval x p ≠ 0 := by
  have hlt : p.totalDegree < (natGrid 𝔽 p.totalDegree).card := by
    rw [card_natGrid]; exact Nat.lt_succ_self _
  obtain ⟨x, _, hx⟩ := exists_grid_eval_ne_zero hp (natGrid 𝔽 p.totalDegree) hlt
  exact ⟨x, hx⟩

/-- Over a characteristic-zero integral domain `𝔽`, every nonzero polynomial in
`MvPolynomial (Fin n ⊕ Fin t) 𝔽` is nonzero at some point `α : Fin n ⊕ Fin t → 𝔽`. -/
theorem exists_eval_ne_zero_sum {𝔽 : Type*} [CommRing 𝔽] [IsDomain 𝔽] [CharZero 𝔽] [DecidableEq 𝔽]
    {n t : ℕ} {p : MvPolynomial (Fin n ⊕ Fin t) 𝔽} (hp : p ≠ 0) :
    ∃ α : Fin n ⊕ Fin t → 𝔽, MvPolynomial.eval α p ≠ 0 := by
  let e : Fin n ⊕ Fin t ≃ Fin (n + t) := finSumFinEquiv
  have hp' : MvPolynomial.rename (R := 𝔽) e p ≠ 0 := by
    intro h0
    apply hp
    have hinj := MvPolynomial.rename_injective (R := 𝔽) e e.injective
    apply hinj
    rw [h0, map_zero]
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hp'
  refine ⟨x ∘ e, ?_⟩
  rw [← MvPolynomial.eval_rename]
  exact hx

/-! ## Section 2: Hasse Derivatives in Variable `0` (`T`), Taylor Expansion, and Jet Circuits -/

/-- Substitute variable `0` (`T`) by `f : MvPolynomial (Fin m) 𝔽` and shift variables `i.succ`
down to `X i`. -/
noncomputable def substT {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (f : MvPolynomial (Fin m) 𝔽) :
    MvPolynomial (Fin (m + 1)) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽 :=
  MvPolynomial.aeval (Fin.cases f X)

/-- `substT f (X 0) = f`. -/
@[simp] theorem substT_X_zero {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (f : MvPolynomial (Fin m) 𝔽) :
    substT f (X (0 : Fin (m + 1))) = f := by
  simp [substT]

/-- `substT f (X i.succ) = X i`. -/
@[simp] theorem substT_X_succ {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (f : MvPolynomial (Fin m) 𝔽) (i : Fin m) :
    substT f (X i.succ) = X i := by
  simp [substT]

/-- `substT f (C c) = C c`. -/
@[simp] theorem substT_C {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (f : MvPolynomial (Fin m) 𝔽) (c : 𝔽) :
    substT f (C c) = C c := by
  simp [substT]

/-- Evaluating `substT f Q` at `y : Fin m → 𝔽` equals evaluating `Q` at `(eval y f, y)`. -/
theorem eval_substT {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (f : MvPolynomial (Fin m) 𝔽) (Q : MvPolynomial (Fin (m + 1)) 𝔽) (y : Fin m → 𝔽) :
    MvPolynomial.eval y (substT f Q) = MvPolynomial.eval (Fin.cases (MvPolynomial.eval y f) y) Q := by
  have h : (MvPolynomial.eval y).comp (substT f).toRingHom =
      MvPolynomial.eval (Fin.cases (MvPolynomial.eval y f) y) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [substT]
    · intro i; refine Fin.cases ?_ ?_ i <;> simp [substT]
  exact RingHom.congr_fun h Q

/-- The ring homomorphism shifting variable `0` (`T`) to `T + ε` in
`Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)` while fixing variables `y_i = X i.succ`. -/
noncomputable def shiftT {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ} :
    MvPolynomial (Fin (m + 1)) 𝔽 →+* Polynomial (MvPolynomial (Fin (m + 1)) 𝔽) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.cases (Polynomial.C (X (0 : Fin (m + 1))) + Polynomial.X)
      (fun i : Fin m => Polynomial.C (X i.succ)))

/-- `shiftT (C c) = Polynomial.C (C c)`. -/
@[simp] theorem shiftT_C {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ} (c : 𝔽) :
    shiftT (C c : MvPolynomial (Fin (m + 1)) 𝔽) = Polynomial.C (C c) := by
  simp [shiftT]

/-- `shiftT (X 0) = Polynomial.C (X 0) + Polynomial.X`. -/
@[simp] theorem shiftT_X_zero {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ} :
    shiftT (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) 𝔽) =
      Polynomial.C (X (0 : Fin (m + 1))) + Polynomial.X := by
  simp [shiftT]

/-- `shiftT (X i.succ) = Polynomial.C (X i.succ)`. -/
@[simp] theorem shiftT_X_succ {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ} (i : Fin m) :
    shiftT (X i.succ : MvPolynomial (Fin (m + 1)) 𝔽) = Polynomial.C (X i.succ) := by
  simp [shiftT]

/-- The `r`-th Hasse derivative of `Q(T, y)` with respect to `T = X 0`, defined as the
coefficient `[ε^r] Q(T + ε, y)`. -/
noncomputable def hasseDerivT {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (r : ℕ) (Q : MvPolynomial (Fin (m + 1)) 𝔽) : MvPolynomial (Fin (m + 1)) 𝔽 :=
  (shiftT Q).coeff r

/-- `hasseDerivT 0 Q = Q`. -/
theorem hasseDerivT_zero {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (Q : MvPolynomial (Fin (m + 1)) 𝔽) :
    hasseDerivT 0 Q = Q := by
  unfold hasseDerivT
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have hcomp : (Polynomial.evalRingHom (0 : MvPolynomial (Fin (m + 1)) 𝔽)).comp shiftT =
      RingHom.id (MvPolynomial (Fin (m + 1)) 𝔽) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; refine Fin.cases ?_ ?_ i <;> simp
  exact RingHom.congr_fun hcomp Q

/-- `hasseDerivT r (C c)` is `C c` for `r = 0` and `0` for `r > 0`. -/
theorem hasseDerivT_C {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ} (r : ℕ) (c : 𝔽) :
    hasseDerivT r (C c : MvPolynomial (Fin (m + 1)) 𝔽) = if r = 0 then C c else 0 := by
  rw [hasseDerivT, shiftT_C, Polynomial.coeff_C]

/-- `hasseDerivT r (X 0)` is `X 0` for `r = 0`, `1` for `r = 1`, and `0` for `r ≥ 2`. -/
theorem hasseDerivT_X_zero {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ} (r : ℕ) :
    hasseDerivT r (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) 𝔽) =
      if r = 0 then X 0 else if r = 1 then 1 else 0 := by
  rw [hasseDerivT, shiftT_X_zero, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
  rcases r with _ | r
  · simp
  · rcases r with _ | r <;> simp

/-- `hasseDerivT r (X i.succ)` is `X i.succ` for `r = 0` and `0` for `r > 0`. -/
theorem hasseDerivT_X_succ {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ} (r : ℕ) (i : Fin m) :
    hasseDerivT r (X i.succ : MvPolynomial (Fin (m + 1)) 𝔽) = if r = 0 then X i.succ else 0 := by
  rw [hasseDerivT, shiftT_X_succ, Polynomial.coeff_C]

/-- `hasseDerivT r` is additive. -/
theorem hasseDerivT_add {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (r : ℕ) (P Q : MvPolynomial (Fin (m + 1)) 𝔽) :
    hasseDerivT r (P + Q) = hasseDerivT r P + hasseDerivT r Q := by
  simp [hasseDerivT, map_add]

/-- `hasseDerivT r` commutes with scalar multiplication by `C c`. -/
theorem hasseDerivT_C_mul {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (r : ℕ) (c : 𝔽) (Q : MvPolynomial (Fin (m + 1)) 𝔽) :
    hasseDerivT r (C c * Q) = C c * hasseDerivT r Q := by
  rw [hasseDerivT, map_mul, shiftT_C, Polynomial.coeff_C_mul]
  rfl

/-- Leibniz / Cauchy-product rule for `hasseDerivT r (P * Q)`. -/
theorem hasseDerivT_mul {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (r : ℕ) (P Q : MvPolynomial (Fin (m + 1)) 𝔽) :
    hasseDerivT r (P * Q) =
      ∑ j ∈ Finset.range (r + 1), hasseDerivT j P * hasseDerivT (r - j) Q := by
  unfold hasseDerivT
  rw [map_mul, Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (shiftT P).coeff a * (shiftT Q).coeff b) r

/-- The polynomial degree of `shiftT Q` in `ε` is at most `Q.totalDegree`. -/
theorem natDegree_shiftT_le {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (Q : MvPolynomial (Fin (m + 1)) 𝔽) :
    (shiftT Q).natDegree ≤ Q.totalDegree := by
  conv_lhs => rw [Q.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hd_le : d.sum (fun _ e => e) ≤ Q.totalDegree :=
    Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ => s.sum (fun _ e => e)) hd
  refine le_trans ?_ hd_le
  have hmon : shiftT (monomial d (Q.coeff d)) =
      Polynomial.C (C (Q.coeff d)) *
        ∏ i ∈ d.support, (shiftT (X i)) ^ (d i) := by
    rw [monomial_eq, Finsupp.prod, map_mul, map_prod, shiftT_C]
    congr 1
    apply Finset.prod_congr rfl
    intro i _; exact map_pow _ _ _
  rw [hmon]
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  rw [Finsupp.sum]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans Polynomial.natDegree_pow_le ?_
  have hdeg1 : (shiftT (X i : MvPolynomial (Fin (m + 1)) 𝔽)).natDegree ≤ 1 := by
    refine Fin.cases ?_ ?_ i
    · rw [shiftT_X_zero]
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp [Polynomial.natDegree_X_le]
    · intro j
      rw [shiftT_X_succ, Polynomial.natDegree_C]
      exact Nat.zero_le 1
  nlinarith

/-- For `r > Q.totalDegree`, the `r`-th Hasse derivative vanishes identically. -/
theorem hasseDerivT_eq_zero_of_totalDegree_lt {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    {r : ℕ} {Q : MvPolynomial (Fin (m + 1)) 𝔽} (hr : Q.totalDegree < r) :
    hasseDerivT r Q = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_shiftT_le Q) hr)

/-- **Exact Algebraic Taylor Expansion in `T` (`substT_add_taylor`):**
For any `Q(T, y)` and any `f, e : MvPolynomial (Fin m) 𝔽`,
`Q(f + e, y) = ∑_{r=0}^{deg Q} (H_r Q)(f, y) · e^r`. -/
theorem substT_add_taylor {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (Q : MvPolynomial (Fin (m + 1)) 𝔽) (f e : MvPolynomial (Fin m) 𝔽) :
    substT (f + e) Q =
      ∑ r ∈ Finset.range (Q.totalDegree + 1), substT f (hasseDerivT r Q) * e ^ r := by
  let ev : Polynomial (MvPolynomial (Fin (m + 1)) 𝔽) →+* MvPolynomial (Fin m) 𝔽 :=
    Polynomial.eval₂RingHom (substT f).toRingHom e
  have hcomp : ev.comp shiftT = (substT (f + e)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ev (shiftT (C c)) = substT (f + e) (C c)
      rw [shiftT_C, substT_C]
      simp [ev]
    · intro i
      refine Fin.cases ?_ ?_ i
      · change ev (shiftT (X 0)) = substT (f + e) (X 0)
        rw [shiftT_X_zero, substT_X_zero, map_add]
        simp [ev]
      · intro j
        change ev (shiftT (X j.succ)) = substT (f + e) (X j.succ)
        rw [shiftT_X_succ, substT_X_succ]
        simp [ev]
  have h1 : substT (f + e) Q = ev (shiftT Q) := (RingHom.congr_fun hcomp Q).symm
  rw [h1]
  have hdeg : (shiftT Q).natDegree ≤ Q.totalDegree := natDegree_shiftT_le Q
  rw [Polynomial.as_sum_range_C_mul_X_pow' (shiftT Q) (Nat.lt_succ_of_le hdeg), map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp [ev, hasseDerivT]

/-- **Formal Taylor Expansion Around `T = f(y)` (`taylor_in_T`):**
Any `Q(T, y)` expands as `∑_{r=0}^{deg Q} rename Fin.succ ((H_r Q)(f, y)) · (T - f(y))^r`.
In particular, if `(H_r Q)(f, y) = 0` for all `r ≤ deg Q`, then `Q = 0`. -/
theorem taylor_in_T {𝔽 : Type*} [CommRing 𝔽] {m : ℕ}
    (Q : MvPolynomial (Fin (m + 1)) 𝔽) (f : MvPolynomial (Fin m) 𝔽) :
    Q = ∑ r ∈ Finset.range (Q.totalDegree + 1),
      MvPolynomial.rename Fin.succ (substT f (hasseDerivT r Q)) *
        (X (0 : Fin (m + 1)) - MvPolynomial.rename Fin.succ f) ^ r := by
  let liftF : MvPolynomial (Fin (m + 1)) 𝔽 →+* MvPolynomial (Fin (m + 1)) 𝔽 :=
    (MvPolynomial.rename (R := 𝔽) Fin.succ).toRingHom.comp (substT f).toRingHom
  let ev : Polynomial (MvPolynomial (Fin (m + 1)) 𝔽) →+* MvPolynomial (Fin (m + 1)) 𝔽 :=
    Polynomial.eval₂RingHom liftF (X (0 : Fin (m + 1)) - MvPolynomial.rename Fin.succ f)
  have hcomp : ev.comp shiftT = RingHom.id (MvPolynomial (Fin (m + 1)) 𝔽) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ev (shiftT (C c)) = C c
      rw [shiftT_C]
      simp [ev, liftF]
    · intro i
      refine Fin.cases ?_ ?_ i
      · change ev (shiftT (X 0)) = X 0
        rw [shiftT_X_zero, map_add]
        simp [ev, liftF]
      · intro j
        change ev (shiftT (X j.succ)) = X j.succ
        rw [shiftT_X_succ]
        simp [ev, liftF]
  have h1 : Q = ev (shiftT Q) := (RingHom.congr_fun hcomp Q).symm
  conv_lhs => rw [h1]
  have hdeg : (shiftT Q).natDegree ≤ Q.totalDegree := natDegree_shiftT_le Q
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (shiftT Q) (Nat.lt_succ_of_le hdeg), map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp [ev, liftF, hasseDerivT]

/-- **Hasse Derivative Composition Law (`hasseDerivT_one_comp`):**
`H_1 (H_r Q) = (r + 1) · H_{r+1} Q` over any commutative semiring `𝔽`. -/
theorem hasseDerivT_one_comp {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (r : ℕ) (Q : MvPolynomial (Fin (m + 1)) 𝔽) :
    hasseDerivT 1 (hasseDerivT r Q) = C ((r + 1 : ℕ) : 𝔽) * hasseDerivT (r + 1) Q := by
  let map1 : MvPolynomial (Fin (m + 1)) 𝔽 →+*
      Polynomial (Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)) :=
    (Polynomial.mapRingHom shiftT).comp shiftT
  let cc : MvPolynomial (Fin (m + 1)) 𝔽 →+*
      Polynomial (Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)) :=
    Polynomial.C.comp Polynomial.C
  let evalShift : Polynomial (MvPolynomial (Fin (m + 1)) 𝔽) →+*
      Polynomial (Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)) :=
    Polynomial.eval₂RingHom (R := MvPolynomial (Fin (m + 1)) 𝔽)
      (S := Polynomial (Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)))
      cc (Polynomial.C Polynomial.X + Polynomial.X)
  let map2 : MvPolynomial (Fin (m + 1)) 𝔽 →+*
      Polynomial (Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)) :=
    evalShift.comp shiftT
  have heq : map1 = map2 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change Polynomial.map shiftT (shiftT (C c)) = evalShift (shiftT (C c))
      rw [shiftT_C, Polynomial.map_C, shiftT_C]
      simp [evalShift, cc]
    · intro i
      refine Fin.cases ?_ ?_ i
      · change Polynomial.map shiftT (shiftT (X 0)) = evalShift (shiftT (X 0))
        rw [shiftT_X_zero, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, shiftT_X_zero]
        simp [evalShift, cc, add_assoc]
      · intro j
        change Polynomial.map shiftT (shiftT (X j.succ)) = evalShift (shiftT (X j.succ))
        rw [shiftT_X_succ, Polynomial.map_C, shiftT_X_succ]
        simp [evalShift, cc]
  have hcoeff := congrArg
    (fun p : Polynomial (Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)) => (p.coeff r).coeff 1)
    (RingHom.congr_fun heq Q)
  have hlhs : ((map1 Q).coeff r).coeff 1 = hasseDerivT 1 (hasseDerivT r Q) := by
    simp [map1, hasseDerivT, Polynomial.coeff_map]
  rw [hlhs] at hcoeff
  rw [hcoeff]
  have hdeg : (shiftT Q).natDegree ≤ Q.totalDegree := natDegree_shiftT_le Q
  have hsum : shiftT Q =
      ∑ k ∈ Finset.range (Q.totalDegree + 1),
        Polynomial.C (hasseDerivT k Q) * Polynomial.X ^ k := by
    simpa [hasseDerivT] using
      Polynomial.as_sum_range_C_mul_X_pow' (shiftT Q) (Nat.lt_succ_of_le hdeg)
  have hmap2 : map2 Q =
      ∑ k ∈ Finset.range (Q.totalDegree + 1),
        Polynomial.C (Polynomial.C (hasseDerivT k Q)) *
          (Polynomial.C Polynomial.X + Polynomial.X) ^ k := by
    change evalShift (shiftT Q) = _
    rw [hsum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow]
    simp [evalShift, cc]
  rw [hmap2, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ k : ℕ,
      ((Polynomial.C (Polynomial.C (hasseDerivT k Q)) *
          (Polynomial.C Polynomial.X + Polynomial.X) ^ k).coeff r).coeff 1 =
        if k = r + 1 then C ((r + 1 : ℕ) : 𝔽) * hasseDerivT (r + 1) Q else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rw [add_comm (Polynomial.C Polynomial.X) Polynomial.X]
    have hcomm :
        Commute (Polynomial.X : Polynomial (Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)))
          (Polynomial.C Polynomial.X) :=
      Polynomial.commute_X _
    rw [Commute.add_pow hcomm, Polynomial.finsetSum_coeff]
    have hinner : ∀ j ∈ Finset.range (k + 1),
        (Polynomial.X ^ j * (Polynomial.C Polynomial.X) ^ (k - j) *
            ((k.choose j : ℕ) : Polynomial (Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)))).coeff r =
          if j = r then
            Polynomial.X ^ (k - r) *
              ((k.choose r : ℕ) : Polynomial (MvPolynomial (Fin (m + 1)) 𝔽))
          else 0 := by
      intro j _
      have hC1 :
          (Polynomial.C (Polynomial.X : Polynomial (MvPolynomial (Fin (m + 1)) 𝔽))) ^ (k - j) =
            Polynomial.C (Polynomial.X ^ (k - j)) := Polynomial.C_pow.symm
      have hC2 :
          ((k.choose j : ℕ) : Polynomial (Polynomial (MvPolynomial (Fin (m + 1)) 𝔽))) =
            Polynomial.C ((k.choose j : ℕ) : Polynomial (MvPolynomial (Fin (m + 1)) 𝔽)) :=
        (Polynomial.C_eq_natCast _).symm
      rw [hC1, hC2, mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
      by_cases hj : j = r
      · rcases hj with rfl; simp
      · simp [hj, Ne.symm hj]
    rw [Finset.sum_congr rfl hinner, Polynomial.finsetSum_coeff]
    have houter : ∀ j ∈ Finset.range (k + 1),
        (if j = r then
            Polynomial.X ^ (k - r) *
              ((k.choose r : ℕ) : Polynomial (MvPolynomial (Fin (m + 1)) 𝔽))
          else 0).coeff 1 =
          if j = r ∧ k - r = 1 then ((k.choose r : ℕ) : MvPolynomial (Fin (m + 1)) 𝔽) else 0 := by
      intro j _
      by_cases hj : j = r
      · rcases hj with rfl
        simp only [↓reduceIte, true_and]
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
        by_cases hk1 : k - j = 1
        · simp [hk1]
        · simp [hk1, Ne.symm hk1]
      · simp [hj]
    rw [Finset.sum_congr rfl houter]
    by_cases hkr : k = r + 1
    · subst hkr
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r]
      · have hch : (r + 1).choose r = r + 1 := Nat.choose_succ_self_right r
        have hsub : r + 1 - r = 1 := by omega
        simp only [hsub, hch, and_self, ↓reduceIte]
        rw [mul_comm,
            show (((r + 1 : ℕ) : MvPolynomial (Fin (m + 1)) 𝔽)) = C ((r + 1 : ℕ) : 𝔽) by simp]
      · intro j _ hjne; simp [hjne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hkr, ↓reduceIte]
      have hsum0 : (∑ j ∈ Finset.range (k + 1),
          if j = r ∧ k - r = 1 then ((k.choose r : ℕ) : MvPolynomial (Fin (m + 1)) 𝔽) else 0) =
          0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        split_ifs with hcond
        · exfalso; apply hkr; omega
        · rfl
      rw [hsum0, mul_zero]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  by_cases hle : r + 1 ≤ Q.totalDegree
  · rw [Finset.sum_eq_single (r + 1)]
    · simp
    · intro k _ hkne; simp [hkne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · have hlt : Q.totalDegree < r + 1 := by omega
    rw [hasseDerivT_eq_zero_of_totalDegree_lt hlt, mul_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hkne : k ≠ r + 1 := by
      have hklt := Finset.mem_range.mp hk
      omega
    simp [hkne]

/-- Shift the `y` variables (`1..m`) by `b : Fin m → 𝔽` while leaving `T = X 0` untouched. -/
noncomputable def shiftY {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ} (b : Fin m → 𝔽) :
    MvPolynomial (Fin (m + 1)) 𝔽 →ₐ[𝔽] MvPolynomial (Fin (m + 1)) 𝔽 :=
  MvPolynomial.aeval (Fin.cases (X (0 : Fin (m + 1))) (fun i : Fin m => X i.succ + C (b i)))

/-- Shift all variables of an `m`-variate polynomial by `b : Fin m → 𝔽`. -/
noncomputable def shiftVars {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ} (b : Fin m → 𝔽) :
    MvPolynomial (Fin m) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽 :=
  MvPolynomial.aeval (fun i : Fin m => X i + C (b i))

/-- `shiftVars b` commutes with `substT` and `shiftY b`. -/
theorem substT_shiftY {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (b : Fin m → 𝔽) (f : MvPolynomial (Fin m) 𝔽) (Q : MvPolynomial (Fin (m + 1)) 𝔽) :
    substT (shiftVars b f) (shiftY b Q) = shiftVars b (substT f Q) := by
  have h : (substT (shiftVars b f)).comp (shiftY b) = (shiftVars b).comp (substT f) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ ?_ i <;> simp [substT, shiftY, shiftVars]
  exact AlgHom.congr_fun h Q

/-- `shiftY b` commutes with `hasseDerivT r`. -/
theorem hasseDerivT_shiftY {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (r : ℕ) (b : Fin m → 𝔽) (Q : MvPolynomial (Fin (m + 1)) 𝔽) :
    hasseDerivT r (shiftY b Q) = shiftY b (hasseDerivT r Q) := by
  unfold hasseDerivT
  have h : shiftT.comp (shiftY b).toRingHom =
      (Polynomial.mapRingHom (shiftY b).toRingHom).comp shiftT := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change shiftT (shiftY b (C c)) = Polynomial.map (shiftY b).toRingHom (shiftT (C c))
      simp [shiftY]
    · intro i
      refine Fin.cases ?_ ?_ i
      · change shiftT (shiftY b (X 0)) = Polynomial.map (shiftY b).toRingHom (shiftT (X 0))
        simp [shiftY]
      · intro j
        change shiftT (shiftY b (X j.succ)) = Polynomial.map (shiftY b).toRingHom (shiftT (X j.succ))
        simp [shiftY]
  have hfun := RingHom.congr_fun h Q
  have hc := congrArg (fun p => p.coeff r) hfun
  simpa [Polynomial.coeff_map] using hc

/-- Evaluating `shiftVars b p` at `y` equals evaluating `p` at `y + b`. -/
theorem eval_shiftVars {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (b : Fin m → 𝔽) (p : MvPolynomial (Fin m) 𝔽) (y : Fin m → 𝔽) :
    MvPolynomial.eval y (shiftVars b p) = MvPolynomial.eval (fun i => y i + b i) p := by
  have h : (MvPolynomial.eval y).comp (shiftVars b).toRingHom =
      MvPolynomial.eval (fun i => y i + b i) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shiftVars]
    · intro i; simp [shiftVars]
  exact RingHom.congr_fun h p

/-- `shiftVars (-b)` is the exact inverse of `shiftVars b`. -/
theorem shiftVars_neg_shiftVars {𝔽 : Type*} [CommRing 𝔽] {m : ℕ}
    (b : Fin m → 𝔽) (p : MvPolynomial (Fin m) 𝔽) :
    shiftVars (-b) (shiftVars b p) = p := by
  have h : (shiftVars (-b)).comp (shiftVars b) = AlgHom.id 𝔽 (MvPolynomial (Fin m) 𝔽) := by
    apply MvPolynomial.algHom_ext
    intro i; simp [shiftVars]
  exact AlgHom.congr_fun h p

/-- Shifting variables by a constant vector `b` does not increase total degree. -/
theorem totalDegree_shiftVars_le {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (b : Fin m → 𝔽) (p : MvPolynomial (Fin m) 𝔽) :
    (shiftVars b p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine le_trans (totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro d hd
  have hd_le : d.sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum (fun _ e => e)) hd
  refine le_trans ?_ hd_le
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
  refine le_trans (totalDegree_mul _ _) ?_
  simp only [shiftVars, aeval_C, algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans (totalDegree_finsetProd _ _) ?_
  rw [Finsupp.sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_pow]
  refine le_trans (totalDegree_pow _ _) ?_
  have hdeg1 :
      ((MvPolynomial.aeval (R := 𝔽) (fun j : Fin m => (X j : MvPolynomial (Fin m) 𝔽) + C (b j)))
        (X i)).totalDegree ≤ 1 := by
    rw [aeval_X]
    refine le_trans (totalDegree_add _ _) ?_
    simp only [totalDegree_C, max_eq_left (Nat.zero_le _)]
    refine le_trans (totalDegree_monomial_le (Finsupp.single i 1) (1 : 𝔽)) ?_
    simp
  nlinarith

/-- Single Hasse-derivative step (`j ≤ r`) for one gate `g` of `Q : AlgCircuit 𝔽 (m + 1)`. -/
def hasseRowStep {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {m r k : ℕ}
    (G₁ : AlgDAG 𝔽 (m + 1)) (wmap : Fin k → Fin (r + 1) → Fin G₁.numGates)
    (g : AlgGate 𝔽 (m + 1) k) (j : Fin (r + 1)) : G₁.ExtRes (fun G₂ => Fin G₂.numGates) :=
  match g with
  | .const c =>
      let gt := if j.val = 0 then AlgGate.const c else AlgGate.const 0
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .var i =>
      let gt :=
        if i = 0 then
          if j.val = 0 then AlgGate.var 0
          else if j.val = 1 then AlgGate.const 1
          else AlgGate.const 0
        else
          if j.val = 0 then AlgGate.var i else AlgGate.const 0
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .add u v =>
      let gt := AlgGate.add (wmap u j) (wmap v j)
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .scale c u =>
      let gt := AlgGate.scale c (wmap u j)
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .mul u v =>
      let uFn : ℕ → Fin G₁.numGates := fun t =>
        if ht : t < r + 1 then wmap u ⟨t, ht⟩ else wmap u ⟨0, Nat.zero_lt_succ r⟩
      let vFn : ℕ → Fin G₁.numGates := fun t =>
        if ht : t < r + 1 then wmap v ⟨t, ht⟩ else wmap v ⟨0, Nat.zero_lt_succ r⟩
      let prodRes := G₁.buildCauchyProducts uFn vFn j.val (j.val + 1)
      let sumRes := prodRes.dag.sumWires prodRes.out
      ⟨sumRes.dag, sumRes.ext.trans prodRes.ext, sumRes.out⟩

/-- Gate-count bound for `hasseRowStep`: adds at most `2 * r + 3` gates. -/
theorem hasseRowStep_numGates_le {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {m r k : ℕ}
    (G₁ : AlgDAG 𝔽 (m + 1)) (wmap : Fin k → Fin (r + 1) → Fin G₁.numGates)
    (g : AlgGate 𝔽 (m + 1) k) (j : Fin (r + 1)) :
    (hasseRowStep G₁ wmap g j).dag.numGates ≤ G₁.numGates + (2 * r + 3) := by
  cases g with
  | const c => dsimp [hasseRowStep]; omega
  | var i => dsimp [hasseRowStep]; omega
  | add u v => dsimp [hasseRowStep]; omega
  | scale c u => dsimp [hasseRowStep]; omega
  | mul u v =>
    dsimp only [hasseRowStep]
    let uFn : ℕ → Fin G₁.numGates := fun t =>
      if ht : t < r + 1 then wmap u ⟨t, ht⟩ else wmap u ⟨0, Nat.zero_lt_succ r⟩
    let vFn : ℕ → Fin G₁.numGates := fun t =>
      if ht : t < r + 1 then wmap v ⟨t, ht⟩ else wmap v ⟨0, Nat.zero_lt_succ r⟩
    have hsum := AlgDAG.sumWires_numGates_le
      (G₁.buildCauchyProducts uFn vFn j.val (j.val + 1)).dag
      (G₁.buildCauchyProducts uFn vFn j.val (j.val + 1)).out
    have h1 := AlgDAG.buildCauchyProducts_numGates G₁ uFn vFn j.val (j.val + 1)
    have h2 := AlgDAG.buildCauchyProducts_length G₁ uFn vFn j.val (j.val + 1)
    have hj : j.val ≤ r := Nat.lt_succ_iff.mp j.isLt
    exact le_trans hsum (by omega)

/-- Correctness of `hasseRowStep`: computes the `j`-th Hasse derivative of gate `g`. -/
theorem hasseRowStep_eval {𝔽 : Type*} [CommSemiring 𝔽] {m r k : ℕ}
    (G₁ : AlgDAG 𝔽 (m + 1)) (wmap : Fin k → Fin (r + 1) → Fin G₁.numGates)
    (poly : Fin k → MvPolynomial (Fin (m + 1)) 𝔽)
    (hwmap : ∀ u (s : Fin (r + 1)),
      G₁.evalWire (wmap u s).val (wmap u s).isLt = hasseDerivT s.val (poly u))
    (g : AlgGate 𝔽 (m + 1) k) (j : Fin (r + 1)) :
    let res := hasseRowStep G₁ wmap g j
    res.dag.evalWire res.out.val res.out.isLt =
      hasseDerivT j.val
        (match g with
         | .const c => C c
         | .var i => X i
         | .add u v => poly u + poly v
         | .mul u v => poly u * poly v
         | .scale c u => C c * poly u) := by
  cases g with
  | const c =>
    dsimp only [hasseRowStep, AlgDAG.lastWire]
    rw [hasseDerivT_C]
    split_ifs with h0
    · exact G₁.evalWire_push_const c _
    · rw [G₁.evalWire_push_const 0 _, map_zero]
  | var i =>
    dsimp only [hasseRowStep, AlgDAG.lastWire]
    refine Fin.cases ?_ ?_ i
    · rw [hasseDerivT_X_zero]
      simp only [↓reduceIte]
      split_ifs with h0 h1
      · exact G₁.evalWire_push_var 0 _
      · rw [G₁.evalWire_push_const 1 _, map_one]
      · rw [G₁.evalWire_push_const 0 _, map_zero]
    · intro idx
      rw [hasseDerivT_X_succ]
      have hne : idx.succ ≠ 0 := Fin.succ_ne_zero idx
      simp only [hne, ↓reduceIte]
      split_ifs with h0
      · exact G₁.evalWire_push_var idx.succ _
      · rw [G₁.evalWire_push_const 0 _, map_zero]
  | add u v =>
    dsimp only [hasseRowStep, AlgDAG.lastWire]
    rw [hasseDerivT_add, G₁.evalWire_push_add, hwmap u j, hwmap v j]
  | scale c u =>
    dsimp only [hasseRowStep, AlgDAG.lastWire]
    rw [hasseDerivT_C_mul, G₁.evalWire_push_scale, hwmap u j]
  | mul u v =>
    dsimp only [hasseRowStep]
    rw [hasseDerivT_mul, AlgDAG.sumWires_eval, AlgDAG.buildCauchyProducts_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have htLt : t < r + 1 := lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.succ_le_of_lt j.isLt)
    have hsubLt : j.val - t < r + 1 := by omega
    simp only [htLt, hsubLt, ↓reduceDIte]
    rw [hwmap u ⟨t, htLt⟩, hwmap v ⟨j.val - t, hsubLt⟩]

/-- Compute Hasse derivatives `0, ..., count - 1` for a single gate `g`. -/
def buildGateHasseRow {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {m : ℕ}
    (r : ℕ) (G : AlgDAG 𝔽 (m + 1)) {k : ℕ}
    (wmap : Fin k → Fin (r + 1) → Fin G.numGates) (g : AlgGate 𝔽 (m + 1) k) :
    (count : ℕ) → (hc : count ≤ r + 1) → G.ExtRes (fun G' => Fin count → Fin G'.numGates)
  | 0, _ => ⟨G, AlgDAG.Extends.refl G, fun i => nomatch i⟩
  | count + 1, hc =>
      let prev := buildGateHasseRow r G wmap g count (Nat.le_of_succ_le hc)
      let step := hasseRowStep prev.dag (fun u s => prev.ext.liftWire (wmap u s)) g ⟨count, hc⟩
      let row₂ : Fin (count + 1) → Fin step.dag.numGates := fun j =>
        if hj : j.val < count then step.ext.liftWire (prev.out ⟨j.val, hj⟩) else step.out
      ⟨step.dag, step.ext.trans prev.ext, row₂⟩

/-- Gate-count bound for `buildGateHasseRow`: adds at most `count * (2 * r + 3)` gates. -/
theorem buildGateHasseRow_numGates_le {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {m : ℕ}
    (r : ℕ) (G : AlgDAG 𝔽 (m + 1)) {k : ℕ}
    (wmap : Fin k → Fin (r + 1) → Fin G.numGates) (g : AlgGate 𝔽 (m + 1) k)
    (count : ℕ) (hc : count ≤ r + 1) :
    (buildGateHasseRow r G wmap g count hc).dag.numGates ≤ G.numGates + count * (2 * r + 3) := by
  induction count with
  | zero => simp [buildGateHasseRow]
  | succ count ih =>
    dsimp only [buildGateHasseRow]
    set prev := buildGateHasseRow r G wmap g count (Nat.le_of_succ_le hc)
    have hprev := ih (Nat.le_of_succ_le hc)
    have hstep := hasseRowStep_numGates_le prev.dag
      (fun u s => prev.ext.liftWire (wmap u s)) g ⟨count, hc⟩
    nlinarith

/-- Correctness of `buildGateHasseRow`. -/
theorem buildGateHasseRow_eval {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (r : ℕ) (G : AlgDAG 𝔽 (m + 1)) {k : ℕ}
    (wmap : Fin k → Fin (r + 1) → Fin G.numGates)
    (poly : Fin k → MvPolynomial (Fin (m + 1)) 𝔽)
    (hwmap : ∀ u (s : Fin (r + 1)),
      G.evalWire (wmap u s).val (wmap u s).isLt = hasseDerivT s.val (poly u))
    (g : AlgGate 𝔽 (m + 1) k) (count : ℕ) (hc : count ≤ r + 1) (j : Fin count) :
    (buildGateHasseRow r G wmap g count hc).dag.evalWire
        ((buildGateHasseRow r G wmap g count hc).out j).val
        ((buildGateHasseRow r G wmap g count hc).out j).isLt =
      hasseDerivT j.val
        (match g with
         | .const c => C c
         | .var i => X i
         | .add u v => poly u + poly v
         | .mul u v => poly u * poly v
         | .scale c u => C c * poly u) := by
  induction count with
  | zero => exact nomatch j
  | succ count ih =>
    have hprev := fun x => ih (Nat.le_of_succ_le hc) x
    dsimp only [buildGateHasseRow]
    set prev := buildGateHasseRow r G wmap g count (Nat.le_of_succ_le hc)
    set step := hasseRowStep prev.dag (fun u s => prev.ext.liftWire (wmap u s)) g ⟨count, hc⟩
    by_cases hj : j.val < count
    · simp only [hj, ↓reduceDIte]
      rw [step.ext.evalWire_lift]
      exact hprev ⟨j.val, hj⟩
    · have hjeq : j.val = count := by omega
      simp only [hj, ↓reduceDIte]
      have hstep := hasseRowStep_eval prev.dag (fun u s => prev.ext.liftWire (wmap u s))
        poly (fun u s => by rw [prev.ext.evalWire_lift]; exact hwmap u s) g ⟨count, hc⟩
      rw [hstep, hjeq]

/-- Prefix table computing Hasse derivatives `0..r` for the first `k ≤ Q.numGates` gates. -/
def hassePrefix {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {m : ℕ}
    (r : ℕ) (Q : AlgDAG 𝔽 (m + 1)) :
    (k : ℕ) → (hk : k ≤ Q.numGates) → HomogTable 𝔽 (m + 1) r k
  | 0, _ => ⟨AlgDAG.empty 𝔽 (m + 1), fun i => nomatch i⟩
  | k + 1, hk =>
      let prev := hassePrefix r Q k (Nat.le_of_succ_le hk)
      let step := buildGateHasseRow r prev.dag prev.wire (Q.gate ⟨k, hk⟩) (r + 1) le_rfl
      let wire' : Fin (k + 1) → Fin (r + 1) → Fin step.dag.numGates := fun j s =>
        if hj : j.val < k then step.ext.liftWire (prev.wire ⟨j.val, hj⟩ s) else step.out s
      ⟨step.dag, wire'⟩

/-- Gate-count bound for `hassePrefix`: at most `k * ((r + 1) * (2 * r + 3))` gates. -/
theorem hassePrefix_numGates_le {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {m : ℕ}
    (r : ℕ) (Q : AlgDAG 𝔽 (m + 1)) (k : ℕ) (hk : k ≤ Q.numGates) :
    (hassePrefix r Q k hk).dag.numGates ≤ k * ((r + 1) * (2 * r + 3)) := by
  induction k with
  | zero => simp [hassePrefix, AlgDAG.empty]
  | succ k ih =>
    dsimp only [hassePrefix]
    have hprev := ih (Nat.le_of_succ_le hk)
    have hrow := buildGateHasseRow_numGates_le r
      (hassePrefix r Q k (Nat.le_of_succ_le hk)).dag
      (hassePrefix r Q k (Nat.le_of_succ_le hk)).wire
      (Q.gate ⟨k, hk⟩) (r + 1) le_rfl
    have hmul : (k + 1) * ((r + 1) * (2 * r + 3)) =
        k * ((r + 1) * (2 * r + 3)) + (r + 1) * (2 * r + 3) := by ring
    omega

/-- Correctness of `hassePrefix`: wire `(j, s)` computes `hasseDerivT s (Q.evalWire j)`. -/
theorem hassePrefix_eval {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (r : ℕ) (Q : AlgDAG 𝔽 (m + 1)) (k : ℕ) (hk : k ≤ Q.numGates) (j : Fin k) (s : Fin (r + 1)) :
    (hassePrefix r Q k hk).dag.evalWire
        ((hassePrefix r Q k hk).wire j s).val
        ((hassePrefix r Q k hk).wire j s).isLt =
      hasseDerivT s.val (Q.evalWire j.val (lt_of_lt_of_le j.isLt hk)) := by
  induction k generalizing s with
  | zero => exact nomatch j
  | succ k ih =>
    have hprev := fun u t => ih (Nat.le_of_succ_le hk) u t
    dsimp only [hassePrefix]
    set prev := hassePrefix r Q k (Nat.le_of_succ_le hk)
    set step := buildGateHasseRow r prev.dag prev.wire (Q.gate ⟨k, hk⟩) (r + 1) le_rfl
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]
      rw [step.ext.evalWire_lift]
      exact hprev ⟨j.val, hj⟩ s
    · have hjk : j.val = k := by omega
      simp only [hj, ↓reduceDIte]
      have hrow := buildGateHasseRow_eval r prev.dag prev.wire
        (fun u : Fin k => Q.evalWire u.val (lt_of_lt_of_le u.isLt (Nat.le_of_succ_le hk)))
        (fun u t => hprev u t) (Q.gate ⟨k, hk⟩) (r + 1) le_rfl s
      rw [hrow]
      have hQ : Q.evalWire j.val (lt_of_lt_of_le j.isLt hk) = Q.evalWire k hk := by congr 1
      rw [hQ, AlgDAG.evalWire_eq Q k hk]
      cases Q.gate ⟨k, hk⟩ <;> rfl

/-- **Polynomial-Size Hasse Derivative Jet Circuit (`hasseDerivCircuit`):**
Given `Q : AlgCircuit 𝔽 (m + 1)` and order `r`, constructs an algebraic DAG circuit computing
`hasseDerivT r Q.evalPoly` in size `≤ Q.size * ((r + 1) * (2 * r + 3))`. -/
def hasseDerivCircuit {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {m : ℕ}
    (r : ℕ) (Q : AlgCircuit 𝔽 (m + 1)) : AlgCircuit 𝔽 (m + 1) :=
  let tbl := hassePrefix r Q.toAlgDAG Q.numGates le_rfl
  tbl.dag.toCircuit (tbl.wire Q.out ⟨r, Nat.lt_succ_self r⟩)

/-- Size bound for `hasseDerivCircuit`: `O(r^2 · Q.size)`. -/
theorem hasseDerivCircuit_size_le {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {m : ℕ}
    (r : ℕ) (Q : AlgCircuit 𝔽 (m + 1)) :
    (hasseDerivCircuit r Q).size ≤ Q.size * ((r + 1) * (2 * r + 3)) :=
  hassePrefix_numGates_le r Q.toAlgDAG Q.numGates le_rfl

/-- Correctness of `hasseDerivCircuit`: computes `hasseDerivT r Q.evalPoly`. -/
theorem hasseDerivCircuit_evalPoly {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (r : ℕ) (Q : AlgCircuit 𝔽 (m + 1)) :
    (hasseDerivCircuit r Q).evalPoly = hasseDerivT r Q.evalPoly :=
  hassePrefix_eval r Q.toAlgDAG Q.numGates le_rfl Q.out ⟨r, Nat.lt_succ_self r⟩

/-- Circuit shifting `y_i ↦ y_i + b_i` while keeping `T = X 0` fixed (`shiftY b Q.evalPoly`). -/
def shiftYCircuit {𝔽 : Type*} [Zero 𝔽] {m : ℕ}
    (b : Fin m → 𝔽) (Q : AlgCircuit 𝔽 (m + 1)) : AlgCircuit 𝔽 (m + 1) :=
  Q.shiftVarsCircuit (Fin.cases 0 b)

/-- Size bound for `shiftYCircuit`: at most `3 * (m + 1) + Q.size`. -/
theorem shiftYCircuit_size_le {𝔽 : Type*} [Zero 𝔽] {m : ℕ}
    (b : Fin m → 𝔽) (Q : AlgCircuit 𝔽 (m + 1)) :
    (shiftYCircuit b Q).size ≤ 3 * (m + 1) + Q.size := by
  unfold shiftYCircuit
  exact Q.shiftVarsCircuit_size_le _

/-- Correctness of `shiftYCircuit`: computes `shiftY b Q.evalPoly`. -/
theorem shiftYCircuit_evalPoly {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (b : Fin m → 𝔽) (Q : AlgCircuit 𝔽 (m + 1)) :
    (shiftYCircuit b Q).evalPoly = shiftY b Q.evalPoly := by
  unfold shiftYCircuit shiftY
  rw [AlgCircuit.shiftVarsCircuit_evalPoly]
  have hfn : (fun i : Fin (m + 1) => X i + C (Fin.cases (0 : 𝔽) b i)) =
      Fin.cases (X (0 : Fin (m + 1))) (fun j : Fin m => X j.succ + C (b j)) := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  rw [hfn]
  rfl

/-! ## Section 3: Division-Free Linear Hensel Lifting (`g_{t+1} = g_t - c⁻¹ · Q(g_t, y)`) -/

/-- `MinDegGe k p` holds when every monomial in `p.support` has total degree at least `k`
(i.e. `p` belongs to the `k`-th power of the homogeneous maximal ideal `⟨y_1, ..., y_m⟩^k`). -/
def MinDegGe {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (k : ℕ) (p : MvPolynomial (Fin m) 𝔽) : Prop :=
  ∀ d ∈ p.support, k ≤ d.sum (fun _ e => e)

/-- Every polynomial satisfies `MinDegGe 0`. -/
theorem minDegGe_zero {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (p : MvPolynomial (Fin m) 𝔽) : MinDegGe 0 p :=
  fun _ _ => Nat.zero_le _

/-- Monotonicity of `MinDegGe` in the threshold `k`. -/
theorem MinDegGe.mono {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    {k₁ k₂ : ℕ} {p : MvPolynomial (Fin m) 𝔽} (hle : k₁ ≤ k₂) (hp : MinDegGe k₂ p) :
    MinDegGe k₁ p :=
  fun d hd => le_trans hle (hp d hd)

/-- `MinDegGe 1 p` holds iff `p` has zero constant term (`MvPolynomial.eval 0 p = 0`). -/
theorem minDegGe_one_of_eval_zero {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    {p : MvPolynomial (Fin m) 𝔽} (h0 : MvPolynomial.eval 0 p = 0) :
    MinDegGe 1 p := by
  intro d hd
  by_contra hlt
  have hsum0 : d.sum (fun _ e => e) = 0 := by omega
  have hd0 : d = 0 := by
    ext i
    have hle : d i ≤ d.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.zero_apply]
    omega
  subst hd0
  have hev0 : MvPolynomial.eval (0 : Fin m → 𝔽) p = p.coeff 0 := by
    conv_lhs => rw [p.as_sum, map_sum]
    by_cases hmem0 : (0 : Fin m →₀ ℕ) ∈ p.support
    · rw [Finset.sum_eq_single (0 : Fin m →₀ ℕ)]
      · simp [monomial_zero']
      · intro e _ hene
        have hex : ∃ i : Fin m, e i ≠ 0 := by
          by_contra hall; push Not at hall
          apply hene; ext i; exact hall i
        obtain ⟨i, hi⟩ := hex
        rw [MvPolynomial.eval_monomial, Finsupp.prod]
        have hprod0 : (∏ j ∈ e.support, (0 : Fin m → 𝔽) j ^ e j) = 0 := by
          apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
          simp only [Pi.zero_apply]
          exact zero_pow hi
        rw [hprod0, mul_zero]
      · intro hnot; exact absurd hmem0 hnot
    · rw [notMem_support_iff.mp hmem0]
      apply Finset.sum_eq_zero
      intro e he
      have hene : e ≠ 0 := fun h => hmem0 (h ▸ he)
      have hex : ∃ i : Fin m, e i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hene; ext i; exact hall i
      obtain ⟨i, hi⟩ := hex
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      have hprod0 : (∏ j ∈ e.support, (0 : Fin m → 𝔽) j ^ e j) = 0 := by
        apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
        simp only [Pi.zero_apply]
        exact zero_pow hi
      rw [hprod0, mul_zero]
  rw [hev0] at h0
  exact (mem_support_iff.mp hd) h0

/-- `MinDegGe k` is closed under addition. -/
theorem MinDegGe.add {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    {k : ℕ} {p q : MvPolynomial (Fin m) 𝔽} (hp : MinDegGe k p) (hq : MinDegGe k q) :
    MinDegGe k (p + q) := by
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h1 | h2
  · exact hp d h1
  · exact hq d h2

/-- `MinDegGe k` is closed under negation. -/
theorem MinDegGe.neg {𝔽 : Type*} [CommRing 𝔽] {m : ℕ}
    {k : ℕ} {p : MvPolynomial (Fin m) 𝔽} (hp : MinDegGe k p) :
    MinDegGe k (-p) := by
  intro d hd
  rw [support_neg] at hd
  exact hp d hd

/-- `MinDegGe k` is closed under scalar multiplication `C c * p`. -/
theorem MinDegGe.C_mul {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    {k : ℕ} (c : 𝔽) {p : MvPolynomial (Fin m) 𝔽} (hp : MinDegGe k p) :
    MinDegGe k (C c * p) := by
  intro d hd
  have hp_mem : d ∈ p.support := by
    rw [mem_support_iff] at hd ⊢
    rw [coeff_C_mul] at hd
    intro h0; apply hd; rw [h0, mul_zero]
  exact hp d hp_mem

/-- Ideal product property: `MinDegGe k₁ p` and `MinDegGe k₂ q` imply `MinDegGe (k₁ + k₂) (p * q)`. -/
theorem MinDegGe.mul {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    {k₁ k₂ : ℕ} {p q : MvPolynomial (Fin m) 𝔽}
    (hp : MinDegGe k₁ p) (hq : MinDegGe k₂ q) :
    MinDegGe (k₁ + k₂) (p * q) := by
  intro d hd
  have hne : (p * q).coeff d ≠ 0 := mem_support_iff.mp hd
  rw [coeff_mul] at hne
  obtain ⟨x, hx, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hx1 : x.1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hterm)
  have hx2 : x.2 ∈ q.support := mem_support_iff.mpr (right_ne_zero_of_mul hterm)
  have hadd := Finset.mem_antidiagonal.mp hx
  have hlin : d.sum (fun _ e => e) =
      x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) := by
    rw [← hadd]
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have h1 := hp x.1 hx1
  have h2 := hq x.2 hx2
  omega

/-- If `MinDegGe (D + 1) (g - f)` and `f.totalDegree ≤ D`, then `truncDeg D g = f` identically. -/
theorem truncDeg_eq_of_minDegGe_sub {𝔽 : Type*} [CommRing 𝔽] {m : ℕ}
    {D : ℕ} {g f : MvPolynomial (Fin m) 𝔽}
    (hmin : MinDegGe (D + 1) (g - f)) (hdeg : f.totalDegree ≤ D) :
    truncDeg D g = f := by
  have hzero : truncDeg D (g - f) = 0 := by
    ext d
    rw [coeff_truncDeg]
    by_cases hd : d.sum (fun _ e => e) ≤ D
    · simp only [hd, ↓reduceIte]
      have hnot : d ∉ (g - f).support := fun hmem => by
        have := hmin d hmem; omega
      exact notMem_support_iff.mp hnot
    · simp [hd]
  rw [truncDeg_sub, truncDeg_eq_self_of_totalDegree_le hdeg] at hzero
  exact sub_eq_zero.mp hzero

/-- Division-free linear Hensel fixed-point recurrence `g_{t+1} = g_t - c⁻¹ · Q(g_t, y)`
starting from constant `g_0 = C c₀`. -/
noncomputable def henselIter {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (Q : MvPolynomial (Fin (m + 1)) 𝔽) (c₀ c : 𝔽) : ℕ → MvPolynomial (Fin m) 𝔽
  | 0 => C c₀
  | t + 1 =>
      let gt := henselIter Q c₀ c t
      gt + C (-c⁻¹) * substT gt Q

/-- **Division-Free Linear Hensel Convergence Theorem (`henselIter_minDegGe_sub`):**
If `Q(f(y), y) = 0` and `c := (H_1 Q)(f(0), 0) ≠ 0`, then at every step `t`,
`henselIter Q (eval 0 f) c t - f ∈ ⟨y⟩^{t + 1}` (`MinDegGe (t + 1)`). -/
theorem henselIter_minDegGe_sub {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (Q : MvPolynomial (Fin (m + 1)) 𝔽) (f : MvPolynomial (Fin m) 𝔽)
    (hroot : substT f Q = 0)
    (hc : MvPolynomial.eval 0 (substT f (hasseDerivT 1 Q)) ≠ 0) :
    ∀ t : ℕ,
      MinDegGe (t + 1)
        (henselIter Q (MvPolynomial.eval 0 f)
          (MvPolynomial.eval 0 (substT f (hasseDerivT 1 Q))) t - f) := by
  set c₀ := MvPolynomial.eval 0 f
  set c := MvPolynomial.eval 0 (substT f (hasseDerivT 1 Q))
  set h₁ := substT f (hasseDerivT 1 Q) - C c
  have hh₁ : MinDegGe 1 h₁ := by
    apply minDegGe_one_of_eval_zero
    simp [h₁, c]
  intro t
  induction t with
  | zero =>
    apply minDegGe_one_of_eval_zero
    simp [henselIter, c₀]
  | succ t ih =>
    set gt := henselIter Q c₀ c t
    set e := gt - f
    have hgt : gt = f + e := by ring
    have htaylor : substT gt Q =
        ∑ r ∈ Finset.range (Q.totalDegree + 1), substT f (hasseDerivT r Q) * e ^ r := by
      rw [hgt, substT_add_taylor]
    have hdecomp : ∃ R : MvPolynomial (Fin m) 𝔽,
        substT gt Q = (C c + h₁) * e + e * e * R := by
      rw [htaylor]
      rcases hD : Q.totalDegree with _ | D
      · exfalso
        have h1z : hasseDerivT 1 Q = 0 :=
          hasseDerivT_eq_zero_of_totalDegree_lt (by omega)
        have hc0 : c = 0 := by
          dsimp only [c]; rw [h1z, map_zero, map_zero]
        exact hc hc0
      · rcases D with _ | D'
        · refine ⟨0, ?_⟩
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          rw [hasseDerivT_zero, hroot, zero_mul, zero_add, pow_one]
          simp [h₁]
        · have hshift :
              ∑ r ∈ Finset.range (D' + 3), substT f (hasseDerivT r Q) * e ^ r =
                substT f (hasseDerivT 0 Q) * e ^ 0 +
                  substT f (hasseDerivT 1 Q) * e ^ 1 +
                  ∑ k ∈ Finset.range (D' + 1),
                    substT f (hasseDerivT (k + 2) Q) * e ^ (k + 2) := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            ring
          rw [hshift, hasseDerivT_zero, hroot, zero_mul, zero_add, pow_one]
          refine ⟨∑ k ∈ Finset.range (D' + 1), substT f (hasseDerivT (k + 2) Q) * e ^ k, ?_⟩
          have hfac :
              ∑ k ∈ Finset.range (D' + 1), substT f (hasseDerivT (k + 2) Q) * e ^ (k + 2) =
                e * e * ∑ k ∈ Finset.range (D' + 1), substT f (hasseDerivT (k + 2) Q) * e ^ k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [pow_succ, pow_succ]
            ring
          rw [hfac]
          have hcc1 : C c + h₁ = substT f (hasseDerivT 1 Q) := by
            dsimp only [h₁]; ring
          rw [hcc1]
    obtain ⟨R, hR⟩ := hdecomp
    have hstep :
        henselIter Q c₀ c (t + 1) - f =
          C (-c⁻¹) * (h₁ * e + e * e * R) := by
      change (gt + C (-c⁻¹) * substT gt Q) - f = _
      rw [hR]
      have hcc : C (-c⁻¹) * C c = (-1 : MvPolynomial (Fin m) 𝔽) := by
        rw [← map_mul, neg_mul, inv_mul_cancel₀ hc, map_neg, map_one]
      calc
        gt + C (-c⁻¹) * ((C c + h₁) * e + e * e * R) - f
            = e + (C (-c⁻¹) * C c) * e + C (-c⁻¹) * (h₁ * e + e * e * R) := by
              simp only [e]; ring
        _ = e + (-1) * e + C (-c⁻¹) * (h₁ * e + e * e * R) := by rw [hcc]
        _ = C (-c⁻¹) * (h₁ * e + e * e * R) := by ring
    rw [hstep]
    apply MinDegGe.C_mul
    apply MinDegGe.add
    · have h1 := MinDegGe.mul hh₁ ih
      exact h1.mono (by omega)
    · have h2 := MinDegGe.mul (MinDegGe.mul ih ih) (minDegGe_zero R)
      exact h2.mono (by omega)

/-- **Exact Degree-`m` Recovery:** After `m` division-free Hensel steps, degree-`≤ m` truncation
recovers `f` identically. -/
theorem truncDeg_henselIter_eq {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (Q : MvPolynomial (Fin (m + 1)) 𝔽) (f : MvPolynomial (Fin m) 𝔽)
    (hdeg : f.totalDegree ≤ m) (hroot : substT f Q = 0)
    (hc : MvPolynomial.eval 0 (substT f (hasseDerivT 1 Q)) ≠ 0) :
    truncDeg m
      (henselIter Q (MvPolynomial.eval 0 f)
        (MvPolynomial.eval 0 (substT f (hasseDerivT 1 Q))) m) = f :=
  truncDeg_eq_of_minDegGe_sub (henselIter_minDegGe_sub Q f hroot hc m) hdeg

/-- Single division-free Hensel update step `w ↦ w + C (-c⁻¹) * Q(w, y)` on a DAG `G`. -/
def henselStep {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (G : AlgDAG 𝔽 m) (varWires : Fin m → Fin G.numGates) (w : Fin G.numGates)
    (Q : AlgCircuit 𝔽 (m + 1)) (c : 𝔽) : G.ExtRes (fun G' => Fin G'.numGates) :=
  let inp : Fin (m + 1) → Fin G.numGates := Fin.cases w varWires
  let qRes := G.composeCircuit inp Q
  let gScale := AlgGate.scale (-c⁻¹) qRes.out
  let G₁ := qRes.dag.push gScale
  let ext₁ := qRes.dag.push_extends gScale
  let wScale := qRes.dag.lastWire gScale
  let gAdd := AlgGate.add (ext₁.liftWire (qRes.ext.liftWire w)) wScale
  let G₂ := G₁.push gAdd
  let ext₂ := G₁.push_extends gAdd
  ⟨G₂, ext₂.trans (ext₁.trans qRes.ext), G₁.lastWire gAdd⟩

/-- `henselStep` adds at most `Q.size + 2` gates. -/
theorem henselStep_numGates_le {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (G : AlgDAG 𝔽 m) (varWires : Fin m → Fin G.numGates) (w : Fin G.numGates)
    (Q : AlgCircuit 𝔽 (m + 1)) (c : 𝔽) :
    (henselStep G varWires w Q c).dag.numGates ≤ G.numGates + (Q.size + 2) := by
  change (G.composeCircuit (Fin.cases w varWires) Q).dag.numGates + 1 + 1 ≤ G.numGates + (Q.size + 2)
  have hq := G.composeCircuit_numGates_le (Fin.cases w varWires) Q
  omega

/-- Correctness of `henselStep`. -/
theorem henselStep_eval {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (G : AlgDAG 𝔽 m) (varWires : Fin m → Fin G.numGates) (w : Fin G.numGates)
    (Q : AlgCircuit 𝔽 (m + 1)) (c : 𝔽)
    (hvars : ∀ i : Fin m, G.evalWire (varWires i).val (varWires i).isLt = X i) :
    let res := henselStep G varWires w Q c
    res.dag.evalWire res.out.val res.out.isLt =
      G.evalWire w.val w.isLt + C (-c⁻¹) * substT (G.evalWire w.val w.isLt) Q.evalPoly := by
  unfold henselStep
  dsimp only [AlgDAG.lastWire]
  rw [AlgDAG.evalWire_push_add]
  rw [AlgDAG.evalWire_push_scale, AlgDAG.Extends.evalWire_lift,
      AlgDAG.Extends.evalWire_lift, AlgDAG.composeCircuit_eval]
  let inp : Fin (m + 1) → Fin G.numGates := Fin.cases w varWires
  have hinp : (fun i : Fin (m + 1) => G.evalWire (inp i).val (inp i).isLt) =
      Fin.cases (G.evalWire w.val w.isLt) X := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; exact hvars j
  change G.evalWire w.val w.isLt +
      C (-c⁻¹) * MvPolynomial.bind₁ (fun i => G.evalWire (inp i).val (inp i).isLt) Q.evalPoly = _
  rw [hinp]
  rfl

/-- Build the `t`-step division-free Hensel iteration DAG on top of `G₀` containing the `m`
variable wires `varWires i` (`X i`) and initial wire `w₀` (`C c₀`). Adds `≤ t * (Q.size + 2)` gates. -/
def henselIterLoop {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (G₀ : AlgDAG 𝔽 m) (varWires : Fin m → Fin G₀.numGates) (w₀ : Fin G₀.numGates)
    (Q : AlgCircuit 𝔽 (m + 1)) (c : 𝔽) :
    (t : ℕ) → G₀.ExtRes (fun G => Fin G.numGates)
  | 0 => ⟨G₀, AlgDAG.Extends.refl G₀, w₀⟩
  | t + 1 =>
      let prev := henselIterLoop G₀ varWires w₀ Q c t
      let step := henselStep prev.dag (fun i => prev.ext.liftWire (varWires i)) prev.out Q c
      ⟨step.dag, step.ext.trans prev.ext, step.out⟩

/-- Gate-count bound for `henselIterLoop`: adds at most `t * (Q.size + 2)` gates. -/
theorem henselIterLoop_numGates_le {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (G₀ : AlgDAG 𝔽 m) (varWires : Fin m → Fin G₀.numGates) (w₀ : Fin G₀.numGates)
    (Q : AlgCircuit 𝔽 (m + 1)) (c : 𝔽) (t : ℕ) :
    (henselIterLoop G₀ varWires w₀ Q c t).dag.numGates ≤ G₀.numGates + t * (Q.size + 2) := by
  induction t with
  | zero => simp [henselIterLoop]
  | succ t ih =>
    dsimp only [henselIterLoop]
    have hstep := henselStep_numGates_le (henselIterLoop G₀ varWires w₀ Q c t).dag
      (fun i => (henselIterLoop G₀ varWires w₀ Q c t).ext.liftWire (varWires i))
      (henselIterLoop G₀ varWires w₀ Q c t).out Q c
    exact le_trans hstep (by nlinarith)

/-- Correctness of `henselIterLoop`: computes `henselIter Q.evalPoly c₀ c t`. -/
theorem henselIterLoop_eval {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (G₀ : AlgDAG 𝔽 m) (varWires : Fin m → Fin G₀.numGates) (w₀ : Fin G₀.numGates)
    (Q : AlgCircuit 𝔽 (m + 1)) (c₀ c : 𝔽)
    (hvars : ∀ i : Fin m, G₀.evalWire (varWires i).val (varWires i).isLt = X i)
    (hw₀ : G₀.evalWire w₀.val w₀.isLt = C c₀) (t : ℕ) :
    (henselIterLoop G₀ varWires w₀ Q c t).dag.evalWire
        ((henselIterLoop G₀ varWires w₀ Q c t).out).val
        ((henselIterLoop G₀ varWires w₀ Q c t).out).isLt =
      henselIter Q.evalPoly c₀ c t := by
  induction t with
  | zero => simpa [henselIterLoop, henselIter] using hw₀
  | succ t ih =>
    dsimp only [henselIterLoop, henselIter]
    rw [henselStep_eval _ _ _ _ _ (fun i => by rw [AlgDAG.Extends.evalWire_lift]; exact hvars i)]
    rw [ih]

/-- Explicit algebraic circuit computing `henselIter Q.evalPoly c₀ c t` in size
`≤ m + 1 + t * (Q.size + 2)`. -/
def henselIterCircuit {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (Q : AlgCircuit 𝔽 (m + 1)) (c₀ c : 𝔽) (t : ℕ) : AlgCircuit 𝔽 m :=
  let Gv := AlgDAG.varDAG 𝔽 m
  let G₀ := Gv.push (.const c₀)
  let ext₀ := Gv.push_extends (.const c₀)
  let varWires : Fin m → Fin G₀.numGates := fun i => ext₀.liftWire ⟨i.val, i.isLt⟩
  let w₀ := Gv.lastWire (.const c₀)
  let res := henselIterLoop G₀ varWires w₀ Q c t
  res.dag.toCircuit res.out

/-- Size bound for `henselIterCircuit`: `≤ m + 1 + t * (Q.size + 2)`. -/
theorem henselIterCircuit_size_le {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (Q : AlgCircuit 𝔽 (m + 1)) (c₀ c : 𝔽) (t : ℕ) :
    (henselIterCircuit Q c₀ c t).size ≤ m + 1 + t * (Q.size + 2) :=
  henselIterLoop_numGates_le ((AlgDAG.varDAG 𝔽 m).push (.const c₀)) _ _ Q c t

/-- Correctness of `henselIterCircuit`: computes `henselIter Q.evalPoly c₀ c t`. -/
theorem henselIterCircuit_evalPoly {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (Q : AlgCircuit 𝔽 (m + 1)) (c₀ c : 𝔽) (t : ℕ) :
    (henselIterCircuit Q c₀ c t).evalPoly = henselIter Q.evalPoly c₀ c t := by
  unfold henselIterCircuit AlgCircuit.evalPoly AlgDAG.toCircuit
  dsimp only
  apply henselIterLoop_eval
  · intro i
    rw [((AlgDAG.varDAG 𝔽 m).push_extends (.const c₀)).evalWire_lift]
    exact AlgDAG.evalWire_varDAG i i.isLt
  · simp only [AlgDAG.lastWire]
    exact (AlgDAG.varDAG 𝔽 m).evalWire_push_const c₀ _

/-- **Division-Free Hensel Root-Extraction Circuit (`ag05_division_free_hensel_circuit`):**
Given `Q : AlgCircuit 𝔽 (m + 1)` annihilating `f` (`deg f ≤ m`) with nonzero linear derivative
`c := (H_1 Q)(f(0), 0) ≠ 0`, compiles `f` into an explicit `AlgCircuit 𝔽 m` of size
`≤ (m + 1 + m * (Q.size + 2)) * ((m + 1) * (2 * m + 3)) + (m + 2)`. -/
theorem ag05_division_free_hensel_circuit {𝔽 : Type*} [Field 𝔽] {m : ℕ}
    (Q : AlgCircuit 𝔽 (m + 1)) (f : MvPolynomial (Fin m) 𝔽)
    (hdeg : f.totalDegree ≤ m) (hroot : substT f Q.evalPoly = 0)
    (hc : MvPolynomial.eval 0 (substT f (hasseDerivT 1 Q.evalPoly)) ≠ 0) :
    ∃ C : AlgCircuit 𝔽 m,
      C.evalPoly = f ∧
      C.size ≤ (m + 1 + m * (Q.size + 2)) * ((m + 1) * (2 * m + 3)) + (m + 2) := by
  set c₀ := MvPolynomial.eval 0 f
  set c := MvPolynomial.eval 0 (substT f (hasseDerivT 1 Q.evalPoly))
  refine ⟨homogTruncCircuit m (henselIterCircuit Q c₀ c m), ?_, ?_⟩
  · rw [homogTruncCircuit_evalPoly, henselIterCircuit_evalPoly]
    exact truncDeg_henselIter_eq Q.evalPoly f hdeg hroot hc
  · have h1 := homogTruncCircuit_size_le m (henselIterCircuit Q c₀ c m)
    have h2 := henselIterCircuit_size_le Q c₀ c m
    have hmul : (henselIterCircuit Q c₀ c m).size * ((m + 1) * (2 * m + 3)) ≤
        (m + 1 + m * (Q.size + 2)) * ((m + 1) * (2 * m + 3)) :=
      Nat.mul_le_mul_right _ h2
    omega

/-! ## Section 4: Minimal Derivative + Shift + Full Annihilator-to-Circuit Reconstruction -/

/-- Explicit polynomial size bound for extracting a circuit computing `f` (`deg ≤ m`) from any
nonzero annihilating circuit `Q(T, y)` of degree `≤ D` and size `≤ sQ`. -/
def ag05HenselBound (m D sQ : ℕ) : ℕ :=
  let sDeriv := sQ * ((D + 1) * (2 * D + 3))
  let sShift := 3 * (m + 1) + sDeriv
  3 * m + ((m + 1 + m * (sShift + 2)) * ((m + 1) * (2 * m + 3)) + (m + 2))

/-- **Full Characteristic-Zero Annihilator-to-Circuit Theorem
(`ag05_nonzero_annihilator_gives_small_circuit`):**
Over any characteristic-zero field `𝔽`, if `f : MvPolynomial (Fin m) 𝔽` has `totalDegree ≤ m`
and is annihilated by a nonzero algebraic circuit `Q : AlgCircuit 𝔽 (m + 1)` of total degree
`≤ D` and size `≤ sQ`, then `f` is computed by an explicit `AlgCircuit 𝔽 m` of size
`≤ ag05HenselBound m D sQ`. -/
theorem ag05_nonzero_annihilator_gives_small_circuit
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] [DecidableEq 𝔽] {m D sQ : ℕ}
    (Q : AlgCircuit 𝔽 (m + 1)) (f : MvPolynomial (Fin m) 𝔽)
    (hfdeg : f.totalDegree ≤ m) (hQne : Q.evalPoly ≠ 0)
    (hQdeg : Q.evalPoly.totalDegree ≤ D) (hQsize : Q.size ≤ sQ)
    (hroot : substT f Q.evalPoly = 0) :
    ∃ C : AlgCircuit 𝔽 m, C.evalPoly = f ∧ C.size ≤ ag05HenselBound m D sQ := by
  classical
  have hex : ∃ k : ℕ, substT f (hasseDerivT k Q.evalPoly) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQne
    rw [taylor_in_T Q.evalPoly f]
    apply Finset.sum_eq_zero
    intro r _
    rw [hall r, map_zero, zero_mul]
  let kmin := Nat.find hex
  have hkmin_ne : substT f (hasseDerivT kmin Q.evalPoly) ≠ 0 := Nat.find_spec hex
  have hkmin_pos : 0 < kmin := by
    by_contra h0
    have hk0 : kmin = 0 := by omega
    apply hkmin_ne
    rw [hk0, hasseDerivT_zero]
    exact hroot
  let r := kmin - 1
  have hr_succ : r + 1 = kmin := by omega
  have hr_root : substT f (hasseDerivT r Q.evalPoly) = 0 := by
    by_contra hne
    have hle := Nat.find_min' hex hne
    omega
  have hr_le_D : r ≤ D := by
    by_contra hgt
    have hlt : Q.evalPoly.totalDegree < kmin := by omega
    apply hkmin_ne
    rw [hasseDerivT_eq_zero_of_totalDegree_lt hlt, map_zero]
  let Qstar := hasseDerivCircuit r Q
  have hQstar_root : substT f Qstar.evalPoly = 0 := by
    rw [hasseDerivCircuit_evalPoly]; exact hr_root
  have hQstar_d1_ne : substT f (hasseDerivT 1 Qstar.evalPoly) ≠ 0 := by
    rw [hasseDerivCircuit_evalPoly, hasseDerivT_one_comp, map_mul, substT_C, hr_succ]
    intro h0
    have hnat : (kmin : 𝔽) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hkmin_pos)
    apply hkmin_ne
    have hmul := congrArg (fun p => C ((kmin : 𝔽)⁻¹) * p) h0
    rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hnat, map_one, one_mul] at hmul
    exact hmul
  obtain ⟨b, hb⟩ := exists_eval_ne_zero hQstar_d1_ne
  let Qb := shiftYCircuit b Qstar
  let fb := shiftVars b f
  have hfb_deg : fb.totalDegree ≤ m := le_trans (totalDegree_shiftVars_le b f) hfdeg
  have hQb_root : substT fb Qb.evalPoly = 0 := by
    rw [shiftYCircuit_evalPoly, substT_shiftY, hQstar_root, map_zero]
  have hQb_c : MvPolynomial.eval 0 (substT fb (hasseDerivT 1 Qb.evalPoly)) ≠ 0 := by
    rw [shiftYCircuit_evalPoly, hasseDerivT_shiftY, substT_shiftY, eval_shiftVars]
    have h0b : (fun i : Fin m => (0 : Fin m → 𝔽) i + b i) = b := by
      funext i; simp
    rw [h0b]
    exact hb
  obtain ⟨Cb, hCb_eval, hCb_size⟩ :=
    ag05_division_free_hensel_circuit Qb fb hfb_deg hQb_root hQb_c
  refine ⟨Cb.shiftVarsCircuit (-b), ?_, ?_⟩
  · rw [AlgCircuit.shiftVarsCircuit_evalPoly, hCb_eval]
    exact shiftVars_neg_shiftVars b f
  · have h1 := Cb.shiftVarsCircuit_size_le (-b)
    have h2 : Qb.size ≤ 3 * (m + 1) + sQ * ((D + 1) * (2 * D + 3)) := by
      have hs1 := shiftYCircuit_size_le b Qstar
      have hs2 := hasseDerivCircuit_size_le r Q
      have hs3 : Q.size * ((r + 1) * (2 * r + 3)) ≤ sQ * ((D + 1) * (2 * D + 3)) := by
        apply Nat.mul_le_mul hQsize
        exact Nat.mul_le_mul (Nat.add_le_add_right hr_le_D 1) (by omega)
      exact le_trans hs1 (Nat.add_le_add_left (le_trans hs2 hs3) _)
    unfold ag05HenselBound
    dsimp only
    have hmul1 : m * (Qb.size + 2) ≤
        m * (3 * (m + 1) + sQ * ((D + 1) * (2 * D + 3)) + 2) :=
      Nat.mul_le_mul_left m (Nat.add_le_add_right h2 2)
    have hmul2 : (m + 1 + m * (Qb.size + 2)) * ((m + 1) * (2 * m + 3)) ≤
        (m + 1 + m * (3 * (m + 1) + sQ * ((D + 1) * (2 * D + 3)) + 2)) *
          ((m + 1) * (2 * m + 3)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-! ## Section 5: Sparse Multilinear Sub-Cube Circuit (`≤ 3 · 2^a` Gates) -/

/-- Subset of `Fin n` encoded by the binary bits of `idx : Fin (2 ^ L.length)` along a variable
list `L : List (Fin n)`. -/
def listSubsetOfBits {n : ℕ} : (L : List (Fin n)) → ℕ → Finset (Fin n)
  | [], _ => ∅
  | v :: rest, idx =>
      let sub := listSubsetOfBits rest (idx / 2)
      if idx % 2 = 1 then insert v sub else sub

/-- Every element of `listSubsetOfBits L idx` belongs to `L`. -/
theorem listSubsetOfBits_subset {n : ℕ} (L : List (Fin n)) (idx : ℕ) :
    ∀ x ∈ listSubsetOfBits L idx, x ∈ L := by
  induction L generalizing idx with
  | nil => intro x hx; exact absurd hx (Finset.notMem_empty x)
  | cons v rest ih =>
    intro x hx
    dsimp only [listSubsetOfBits] at hx
    split_ifs at hx with hbit
    · rcases Finset.mem_insert.mp hx with rfl | hrest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem v (ih (idx / 2) x hrest)
    · exact List.mem_cons_of_mem v (ih (idx / 2) x hx)

/-- On a duplicate-free list `L`, `listSubsetOfBits L` bijects `Fin (2 ^ L.length)` onto all
subsets `A ⊆ L.toFinset`. -/
theorem listSubsetOfBits_inj {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    {i j : ℕ} (hi : i < 2 ^ L.length) (hj : j < 2 ^ L.length)
    (heq : listSubsetOfBits L i = listSubsetOfBits L j) : i = j := by
  induction L generalizing i j with
  | nil => simp at hi hj; omega
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    have hnot : ∀ k, v ∉ listSubsetOfBits rest k := fun k hv =>
      hnd.1 (listSubsetOfBits_subset rest k v hv)
    dsimp only [listSubsetOfBits] at heq
    have hlen : (v :: rest).length = rest.length + 1 := rfl
    rw [hlen, pow_succ'] at hi hj
    have hmod : i % 2 = j % 2 := by
      by_cases h1 : i % 2 = 1 <;> by_cases h2 : j % 2 = 1
      · omega
      · exfalso
        simp only [h1, h2, ↓reduceIte] at heq
        have hv : v ∈ listSubsetOfBits rest (j / 2) := heq ▸ Finset.mem_insert_self v _
        exact hnot (j / 2) hv
      · exfalso
        simp only [h1, h2, ↓reduceIte] at heq
        have hv : v ∈ listSubsetOfBits rest (i / 2) := heq.symm ▸ Finset.mem_insert_self v _
        exact hnot (i / 2) hv
      · omega
    have hsub : listSubsetOfBits rest (i / 2) = listSubsetOfBits rest (j / 2) := by
      by_cases h1 : i % 2 = 1
      · have h2 : j % 2 = 1 := by omega
        simp only [h1, h2, ↓reduceIte] at heq
        ext x
        have hmem := Finset.ext_iff.mp heq x
        simp only [Finset.mem_insert] at hmem
        by_cases hxv : x = v
        · subst hxv; simp [hnot]
        · simpa [hxv] using hmem
      · have h2 : j % 2 ≠ 1 := by omega
        simp only [h1, h2, ↓reduceIte] at heq
        exact heq
    have hdiv := ih hnd.2 (by omega) (by omega) hsub
    omega

/-- Every subset `A` with `∀ x ∈ A, x ∈ L` is hit by `listSubsetOfBits L idx` for some
`idx < 2 ^ L.length`. -/
theorem exists_listSubsetOfBits {n : ℕ} (L : List (Fin n)) (A : Finset (Fin n))
    (hA : ∀ x ∈ A, x ∈ L) :
    ∃ idx : Fin (2 ^ L.length), listSubsetOfBits L idx.val = A := by
  induction L generalizing A with
  | nil =>
    have hA0 : A = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; exact absurd (hA x hx) (List.not_mem_nil)
    exact ⟨⟨0, by simp⟩, hA0.symm⟩
  | cons v rest ih =>
    have hsub : ∀ x ∈ A.erase v, x ∈ rest := by
      intro x hx
      have hmem := hA x (Finset.mem_of_mem_erase hx)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact absurd (Finset.ne_of_mem_erase hx) (by simp)
      · exact hrest
    obtain ⟨idx, hidx⟩ := ih (A.erase v) hsub
    have hlen : (v :: rest).length = rest.length + 1 := rfl
    by_cases hv : v ∈ A
    · refine ⟨⟨2 * idx.val + 1, ?_⟩, ?_⟩
      · rw [hlen, pow_succ']; omega
      · dsimp only [listSubsetOfBits]
        have hmod : (2 * idx.val + 1) % 2 = 1 := by omega
        have hdiv : (2 * idx.val + 1) / 2 = idx.val := by omega
        simp only [hmod, ↓reduceIte, hdiv, hidx, Finset.insert_erase hv]
    · refine ⟨⟨2 * idx.val, ?_⟩, ?_⟩
      · rw [hlen, pow_succ']; omega
      · dsimp only [listSubsetOfBits]
        have hmod : (2 * idx.val) % 2 ≠ 1 := by omega
        have hdiv : (2 * idx.val) / 2 = idx.val := by omega
        simp only [hmod, ↓reduceIte, hdiv, hidx, Finset.erase_eq_of_notMem hv]

/-- Multiply wire `vWire` onto each of the first `count` wires of `prev : Fin N → Fin G.numGates`,
adding exactly `count` gates. -/
def mulWireList {𝔽 : Type*} {n N : ℕ} (G : AlgDAG 𝔽 n)
    (vWire : Fin G.numGates) (prev : Fin N → Fin G.numGates) :
    (count : ℕ) → (hc : count ≤ N) → G.ExtRes (fun G' => Fin count → Fin G'.numGates)
  | 0, _ => ⟨G, AlgDAG.Extends.refl G, fun i => nomatch i⟩
  | count + 1, hc =>
      let res := mulWireList G vWire prev count (Nat.le_of_succ_le hc)
      let g := AlgGate.mul (res.ext.liftWire vWire) (res.ext.liftWire (prev ⟨count, hc⟩))
      let G₂ := res.dag.push g
      let ext₂ := res.dag.push_extends g
      let out' : Fin (count + 1) → Fin G₂.numGates := fun j =>
        if hj : j.val < count then ext₂.liftWire (res.out ⟨j.val, hj⟩) else res.dag.lastWire g
      ⟨G₂, ext₂.trans res.ext, out'⟩

/-- `mulWireList` adds exactly `count` gates. -/
theorem mulWireList_numGates {𝔽 : Type*} {n N : ℕ} (G : AlgDAG 𝔽 n)
    (vWire : Fin G.numGates) (prev : Fin N → Fin G.numGates) (count : ℕ) (hc : count ≤ N) :
    (mulWireList G vWire prev count hc).dag.numGates = G.numGates + count := by
  induction count with
  | zero => simp [mulWireList]
  | succ count ih =>
    dsimp only [mulWireList, AlgDAG.numGates_push]
    have hprev := ih (Nat.le_of_succ_le hc)
    omega

/-- Correctness of `mulWireList`: entry `j` computes `evalWire vWire * evalWire (prev j)`. -/
theorem mulWireList_eval {𝔽 : Type*} [CommSemiring 𝔽] {n N : ℕ} (G : AlgDAG 𝔽 n)
    (vWire : Fin G.numGates) (prev : Fin N → Fin G.numGates)
    (count : ℕ) (hc : count ≤ N) (j : Fin count) :
    (mulWireList G vWire prev count hc).dag.evalWire
        ((mulWireList G vWire prev count hc).out j).val
        ((mulWireList G vWire prev count hc).out j).isLt =
      G.evalWire vWire.val vWire.isLt *
        G.evalWire (prev ⟨j.val, lt_of_lt_of_le j.isLt hc⟩).val
          (prev ⟨j.val, lt_of_lt_of_le j.isLt hc⟩).isLt := by
  induction count with
  | zero => exact nomatch j
  | succ count ih =>
    dsimp only [mulWireList]
    set res := mulWireList G vWire prev count (Nat.le_of_succ_le hc)
    by_cases hj : j.val < count
    · simp only [hj, ↓reduceDIte]
      rw [(res.dag.push_extends _).evalWire_lift]
      exact ih (Nat.le_of_succ_le hc) ⟨j.val, hj⟩
    · have hjeq : j.val = count := by omega
      simp only [hj, ↓reduceDIte, AlgDAG.lastWire]
      rw [AlgDAG.evalWire_push_mul, res.ext.evalWire_lift, res.ext.evalWire_lift]
      have hfin : (⟨count, hc⟩ : Fin N) = ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ :=
        Fin.ext hjeq.symm
      rw [hfin]

/-- Build wires for ALL `2 ^ L.length` subset products `∏_{x ∈ listSubsetOfBits L idx} X x`
in exactly `2 ^ L.length` added gates. -/
def buildSubsetProds {𝔽 : Type*} [One 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (varWires : Fin n → Fin G.numGates) :
    (L : List (Fin n)) → G.ExtRes (fun G' => Fin (2 ^ L.length) → Fin G'.numGates)
  | [] =>
      let G₁ := G.push (.const 1)
      ⟨G₁, G.push_extends (.const 1), fun _ => G.lastWire (.const 1)⟩
  | v :: rest =>
      let prev := buildSubsetProds G varWires rest
      let mulRes := mulWireList prev.dag (prev.ext.liftWire (varWires v)) prev.out
        (2 ^ rest.length) le_rfl
      let out' : Fin (2 ^ (v :: rest).length) → Fin mulRes.dag.numGates := fun idx =>
        have hdiv : idx.val / 2 < 2 ^ rest.length := by
          have hlt : idx.val < 2 * 2 ^ rest.length := by
            simpa [List.length_cons, pow_succ'] using idx.isLt
          omega
        if idx.val % 2 = 1 then mulRes.out ⟨idx.val / 2, hdiv⟩
        else mulRes.ext.liftWire (prev.out ⟨idx.val / 2, hdiv⟩)
      ⟨mulRes.dag, mulRes.ext.trans prev.ext, out'⟩

/-- `buildSubsetProds` adds exactly `2 ^ L.length` gates. -/
theorem buildSubsetProds_numGates {𝔽 : Type*} [One 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (varWires : Fin n → Fin G.numGates) (L : List (Fin n)) :
    (buildSubsetProds G varWires L).dag.numGates = G.numGates + 2 ^ L.length := by
  induction L with
  | nil => simp [buildSubsetProds]
  | cons v rest ih =>
    dsimp only [buildSubsetProds]
    have hmul := mulWireList_numGates (buildSubsetProds G varWires rest).dag
      ((buildSubsetProds G varWires rest).ext.liftWire (varWires v))
      (buildSubsetProds G varWires rest).out (2 ^ rest.length) le_rfl
    exact hmul.trans (by rw [ih, List.length_cons, pow_succ']; omega)

/-- Correctness of `buildSubsetProds` on a duplicate-free variable list `L`. -/
theorem buildSubsetProds_eval {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (varWires : Fin n → Fin G.numGates)
    (hvars : ∀ i : Fin n, G.evalWire (varWires i).val (varWires i).isLt = X i)
    (L : List (Fin n)) (hnd : L.Nodup) (idx : Fin (2 ^ L.length)) :
    (buildSubsetProds G varWires L).dag.evalWire
        ((buildSubsetProds G varWires L).out idx).val
        ((buildSubsetProds G varWires L).out idx).isLt =
      ∏ x ∈ listSubsetOfBits L idx.val, X x := by
  induction L with
  | nil =>
    exact (G.evalWire_push_const 1 _).trans (by simp [listSubsetOfBits])
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    dsimp only [buildSubsetProds, listSubsetOfBits]
    have hdiv : idx.val / 2 < 2 ^ rest.length := by
      have hlt : idx.val < 2 * 2 ^ rest.length := by
        simpa [List.length_cons, pow_succ'] using idx.isLt
      omega
    have hnot : v ∉ listSubsetOfBits rest (idx.val / 2) := fun hv =>
      hnd.1 (listSubsetOfBits_subset rest (idx.val / 2) v hv)
    by_cases hbit : idx.val % 2 = 1
    · simp only [hbit, ↓reduceIte]
      rw [mulWireList_eval, AlgDAG.Extends.evalWire_lift, hvars v,
          ih hnd.2 ⟨idx.val / 2, hdiv⟩, Finset.prod_insert hnot]
    · simp only [hbit, ↓reduceIte]
      rw [AlgDAG.Extends.evalWire_lift, ih hnd.2 ⟨idx.val / 2, hdiv⟩]

/-- Scale each of the first `count ≤ N` wires `ws j` by scalar `coeffFn j`, adding `count` gates. -/
def scaleWireList {𝔽 : Type*} {n N : ℕ} (G : AlgDAG 𝔽 n)
    (ws : Fin N → Fin G.numGates) (coeffFn : Fin N → 𝔽) :
    (count : ℕ) → (hc : count ≤ N) → G.ExtRes (fun G' => List (Fin G'.numGates))
  | 0, _ => ⟨G, AlgDAG.Extends.refl G, []⟩
  | count + 1, hc =>
      let prev := scaleWireList G ws coeffFn count (Nat.le_of_succ_le hc)
      let g := AlgGate.scale (coeffFn ⟨count, hc⟩) (prev.ext.liftWire (ws ⟨count, hc⟩))
      let G₂ := prev.dag.push g
      let ext₂ := prev.dag.push_extends g
      ⟨G₂, ext₂.trans prev.ext, prev.out.map ext₂.liftWire ++ [prev.dag.lastWire g]⟩

/-- `scaleWireList` adds exactly `count` gates. -/
theorem scaleWireList_numGates {𝔽 : Type*} {n N : ℕ} (G : AlgDAG 𝔽 n)
    (ws : Fin N → Fin G.numGates) (coeffFn : Fin N → 𝔽) (count : ℕ) (hc : count ≤ N) :
    (scaleWireList G ws coeffFn count hc).dag.numGates = G.numGates + count := by
  induction count with
  | zero => simp [scaleWireList]
  | succ count ih =>
    dsimp only [scaleWireList, AlgDAG.numGates_push]
    have hprev := ih (Nat.le_of_succ_le hc)
    omega

/-- `scaleWireList` returns a list of length `count`. -/
theorem scaleWireList_length {𝔽 : Type*} {n N : ℕ} (G : AlgDAG 𝔽 n)
    (ws : Fin N → Fin G.numGates) (coeffFn : Fin N → 𝔽) (count : ℕ) (hc : count ≤ N) :
    (scaleWireList G ws coeffFn count hc).out.length = count := by
  induction count with
  | zero => simp [scaleWireList]
  | succ count ih =>
    dsimp only [scaleWireList]
    rw [List.length_append, List.length_map, List.length_singleton, ih (Nat.le_of_succ_le hc)]

/-- Sum of polynomials computed by `scaleWireList` equals `∑ j < count, C (coeffFn j) * eval (ws j)`. -/
theorem scaleWireList_sum {𝔽 : Type*} [CommSemiring 𝔽] {n N : ℕ} (G : AlgDAG 𝔽 n)
    (ws : Fin N → Fin G.numGates) (coeffFn : Fin N → 𝔽) (count : ℕ) (hc : count ≤ N) :
    let res := scaleWireList G ws coeffFn count hc
    (res.out.map (fun w => res.dag.evalWire w.val w.isLt)).sum =
      ∑ j ∈ Finset.range count,
        if hj : j < N then
          C (coeffFn ⟨j, hj⟩) * G.evalWire (ws ⟨j, hj⟩).val (ws ⟨j, hj⟩).isLt
        else 0 := by
  induction count with
  | zero => simp [scaleWireList]
  | succ count ih =>
    dsimp only [scaleWireList]
    set prev := scaleWireList G ws coeffFn count (Nat.le_of_succ_le hc)
    set g := AlgGate.scale (coeffFn ⟨count, hc⟩) (prev.ext.liftWire (ws ⟨count, hc⟩))
    rw [List.map_append, List.sum_append, List.map_map]
    have hmap : prev.out.map ((fun w : Fin (prev.dag.push g).numGates =>
        (prev.dag.push g).evalWire w.val w.isLt) ∘ (prev.dag.push_extends g).liftWire) =
      prev.out.map (fun w => prev.dag.evalWire w.val w.isLt) := by
      congr 1; funext w
      exact (prev.dag.push_extends g).evalWire_lift w
    rw [hmap, ih (Nat.le_of_succ_le hc), List.map_singleton, List.sum_singleton]
    simp only [AlgDAG.lastWire]
    have hlt : count < N := hc
    rw [AlgDAG.evalWire_push_scale, prev.ext.evalWire_lift, Finset.sum_range_succ]
    simp only [hlt, ↓reduceDIte]

/-- **Sparse Multilinear Block Compiler (`buildMultilinearOnList`):**
On top of a DAG `G` containing variable wires `varWires`, compiles ANY multilinear polynomial `P`
whose active variables lie in a duplicate-free list `L` (`L.length ≤ a`) using at most
`3 * 2 ^ L.length + 1` added gates. -/
noncomputable def buildMultilinearOnList {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (varWires : Fin n → Fin G.numGates)
    (L : List (Fin n)) (P : MvPolynomial (Fin n) 𝔽) :
    G.ExtRes (fun G' => Fin G'.numGates) :=
  let prodRes := buildSubsetProds G varWires L
  let coeffFn : Fin (2 ^ L.length) → 𝔽 := fun idx =>
    P.coeff (subsetExp (listSubsetOfBits L idx.val))
  let scaleRes := scaleWireList prodRes.dag prodRes.out coeffFn (2 ^ L.length) le_rfl
  let sumRes := scaleRes.dag.sumWires scaleRes.out
  ⟨sumRes.dag, sumRes.ext.trans (scaleRes.ext.trans prodRes.ext), sumRes.out⟩

/-- Gate-count bound for `buildMultilinearOnList`: adds at most `3 * 2 ^ L.length + 1` gates. -/
theorem buildMultilinearOnList_numGates_le {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (varWires : Fin n → Fin G.numGates)
    (L : List (Fin n)) (P : MvPolynomial (Fin n) 𝔽) :
    (buildMultilinearOnList G varWires L P).dag.numGates ≤
      G.numGates + 3 * 2 ^ L.length + 1 := by
  unfold buildMultilinearOnList
  dsimp only
  let prodRes := buildSubsetProds G varWires L
  let coeffFn : Fin (2 ^ L.length) → 𝔽 := fun idx =>
    P.coeff (subsetExp (listSubsetOfBits L idx.val))
  let scaleRes := scaleWireList prodRes.dag prodRes.out coeffFn (2 ^ L.length) le_rfl
  have h1 : prodRes.dag.numGates = G.numGates + 2 ^ L.length :=
    buildSubsetProds_numGates G varWires L
  have h2 : scaleRes.dag.numGates = prodRes.dag.numGates + 2 ^ L.length :=
    scaleWireList_numGates prodRes.dag prodRes.out coeffFn (2 ^ L.length) le_rfl
  have h3 : scaleRes.out.length = 2 ^ L.length :=
    scaleWireList_length prodRes.dag prodRes.out coeffFn (2 ^ L.length) le_rfl
  have h4 := scaleRes.dag.sumWires_numGates_le scaleRes.out
  exact le_trans h4 (by omega)

/-- Correctness of `buildMultilinearOnList`: computes `P` whenever `P` is multilinear and every
variable appearing in `P` belongs to the duplicate-free list `L`. -/
theorem buildMultilinearOnList_eval {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (varWires : Fin n → Fin G.numGates)
    (hvars : ∀ i : Fin n, G.evalWire (varWires i).val (varWires i).isLt = X i)
    (L : List (Fin n)) (hnd : L.Nodup) (P : MvPolynomial (Fin n) 𝔽)
    (hml : IsMultilinear P)
    (hsupp : ∀ d ∈ P.support, ∀ i : Fin n, d i ≠ 0 → i ∈ L) :
    let res := buildMultilinearOnList G varWires L P
    res.dag.evalWire res.out.val res.out.isLt = P := by
  unfold buildMultilinearOnList
  dsimp only
  rw [AlgDAG.sumWires_eval, scaleWireList_sum]
  have hterm :
      (∑ j ∈ Finset.range (2 ^ L.length),
        if hj : j < 2 ^ L.length then
          C (P.coeff (subsetExp (listSubsetOfBits L j))) *
            (buildSubsetProds G varWires L).dag.evalWire
              ((buildSubsetProds G varWires L).out ⟨j, hj⟩).val
              ((buildSubsetProds G varWires L).out ⟨j, hj⟩).isLt
        else 0) =
      ∑ j : Fin (2 ^ L.length),
        monomial (subsetExp (listSubsetOfBits L j.val))
          (P.coeff (subsetExp (listSubsetOfBits L j.val))) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      if hj : j < 2 ^ L.length then
        C (P.coeff (subsetExp (listSubsetOfBits L j))) *
          (buildSubsetProds G varWires L).dag.evalWire
            ((buildSubsetProds G varWires L).out ⟨j, hj⟩).val
            ((buildSubsetProds G varWires L).out ⟨j, hj⟩).isLt
      else 0) (2 ^ L.length)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [j.isLt, ↓reduceDIte]
    rw [buildSubsetProds_eval G varWires hvars L hnd j,
        ← monomial_subsetExp_eq_prod, C_mul_monomial, mul_one]
  rw [hterm]
  ext d
  rw [coeff_sum]
  by_cases hd : d ∈ P.support
  · have hd_eq : d = subsetExp d.support := by
      ext i
      simp only [subsetExp_apply, Finsupp.mem_support_iff]
      have hle := hml d hd i
      by_cases hi : d i = 0
      · simp [hi]
      · have h1 : d i = 1 := by omega
        simp [h1]
    have hA_sub : ∀ x ∈ d.support, x ∈ L := fun x hx =>
      hsupp d hd x (Finsupp.mem_support_iff.mp hx)
    obtain ⟨idx, hidx⟩ := exists_listSubsetOfBits L d.support hA_sub
    rw [Finset.sum_eq_single idx]
    · simp [hidx, ← hd_eq]
    · intro j _ hne
      rw [coeff_monomial]
      have hne_exp : subsetExp (listSubsetOfBits L j.val) ≠ d := by
        intro heq
        apply hne
        apply Fin.ext
        have hset := subsetExp_injective n (heq.trans (hd_eq.trans (congrArg subsetExp hidx.symm)))
        exact listSubsetOfBits_inj hnd j.isLt idx.isLt hset
      simp [hne_exp]
    · intro hnot; exact absurd (Finset.mem_univ idx) hnot
  · have hP0 : P.coeff d = 0 := notMem_support_iff.mp hd
    rw [hP0]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial]
    split_ifs with heq
    · rw [heq, hP0]
    · rfl

/-! ## Section 6: Algebraic Nisan–Wigderson Generator and Direction 2 Flagship -/

/-- A combinatorial `(n, t, m, a)`-design: `n` subsets of `Fin t`, each of cardinality `m`, with
pairwise intersections of size at most `a`. -/
structure AlgNWDesign (n t m a : ℕ) where
  -- The `n` coordinate blocks inside `Fin t`.
  sets : Fin n → Finset (Fin t)
  -- Each block has exact cardinality `m`.
  card_eq : ∀ i : Fin n, (sets i).card = m
  -- Distinct blocks overlap in at most `a` coordinates.
  inter_le : ∀ i j : Fin n, i ≠ j → (sets i ∩ sets j).card ≤ a

/-- Canonical order-preserving embedding `Fin m ↪ Fin t` enumerating `D.sets i`. -/
def AlgNWDesign.blockEmb {n t m a : ℕ} (D : AlgNWDesign n t m a) (i : Fin n) :
    Fin m ↪o Fin t :=
  (D.sets i).orderEmbOfFin (D.card_eq i)

/-- Every element in the range of `D.blockEmb i` belongs to `D.sets i`. -/
theorem AlgNWDesign.blockEmb_mem {n t m a : ℕ} (D : AlgNWDesign n t m a)
    (i : Fin n) (r : Fin m) :
    D.blockEmb i r ∈ D.sets i :=
  Finset.orderEmbOfFin_mem (D.sets i) (D.card_eq i) r

/-- The `i`-th coordinate polynomial `f(z|_{S_i}) : MvPolynomial (Fin t) 𝔽` of the algebraic
Nisan–Wigderson generator. -/
noncomputable def algNWCoord {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (i : Fin n) :
    MvPolynomial (Fin t) 𝔽 :=
  MvPolynomial.rename (D.blockEmb i) f

/-- Formal composition `P(f(z|_{S_1}), ..., f(z|_{S_n})) : MvPolynomial (Fin t) 𝔽`. -/
noncomputable def algNWSubst {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽)
    (P : MvPolynomial (Fin n) 𝔽) : MvPolynomial (Fin t) 𝔽 :=
  MvPolynomial.bind₁ (algNWCoord D f) P

/-- Pointwise evaluation map `G_f(z) = (f(z|_{S_1}), ..., f(z|_{S_n})) : Fin n → 𝔽`. -/
noncomputable def algNWPoint {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽)
    (z : Fin t → 𝔽) : Fin n → 𝔽 :=
  fun i => MvPolynomial.eval z (algNWCoord D f i)

/-- Evaluating `algNWSubst D f P` at `z` agrees with evaluating `P` at `algNWPoint D f z`. -/
theorem eval_algNWSubst {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽)
    (P : MvPolynomial (Fin n) 𝔽) (z : Fin t → 𝔽) :
    MvPolynomial.eval z (algNWSubst D f P) = MvPolynomial.eval (algNWPoint D f z) P := by
  unfold algNWSubst algNWPoint
  have h : (MvPolynomial.eval z).comp (MvPolynomial.bind₁ (algNWCoord D f)).toRingHom =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (algNWCoord D f i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  exact RingHom.congr_fun h P

/-- General total-degree bound for polynomial substitution `bind₁ g P`. -/
theorem totalDegree_bind₁_le {𝔽 : Type*} [CommSemiring 𝔽] {σ τ : Type*}
    (g : σ → MvPolynomial τ 𝔽) (B : ℕ) (hg : ∀ i, (g i).totalDegree ≤ B)
    (P : MvPolynomial σ 𝔽) :
    (MvPolynomial.bind₁ g P).totalDegree ≤ P.totalDegree * B := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine le_trans (totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro d hd
  have hd_le : d.sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum (fun _ e => e)) hd
  refine le_trans ?_ (Nat.mul_le_mul_right B hd_le)
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod, bind₁_C_right]
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, zero_add]
  refine le_trans (totalDegree_finsetProd _ _) ?_
  rw [Finsupp.sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [map_pow, bind₁_X_right]
  refine le_trans (totalDegree_pow _ _) ?_
  exact Nat.mul_le_mul_left (d i) (hg i)

/-- Total degree of `algNWSubst D f P` is at most `P.totalDegree * f.totalDegree`. -/
theorem totalDegree_algNWSubst_le {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (P : MvPolynomial (Fin n) 𝔽) :
    (algNWSubst D f P).totalDegree ≤ P.totalDegree * f.totalDegree := by
  apply totalDegree_bind₁_le
  intro i
  exact totalDegree_rename_le (D.blockEmb i) f

/-- Explicit black-box algebraic Nisan–Wigderson hitting set of size `|S|^t`, indexed by
`Fin (S.card ^ t)` via `Fintype.equivFin (Fin t → S)`. -/
noncomputable def algNWHittingSet {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (S : Finset 𝔽) :
    Fin (S.card ^ t) → (Fin n → 𝔽) :=
  let e : Fin (S.card ^ t) ≃ (Fin t → S) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  fun idx => algNWPoint D f (fun u => (e idx u).val)

/-- If `P` vanishes on every point of `algNWHittingSet D f S` and `P.totalDegree * f.totalDegree < |S|`,
then the formal composition `algNWSubst D f P` is identically zero. -/
theorem algNW_grid_vanish_implies_formal_zero
    {𝔽 : Type*} [CommRing 𝔽] [IsDomain 𝔽] [DecidableEq 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽)
    (S : Finset 𝔽) (P : MvPolynomial (Fin n) 𝔽)
    (hdeg : P.totalDegree * f.totalDegree < S.card)
    (hvan : ∀ idx : Fin (S.card ^ t), MvPolynomial.eval (algNWHittingSet D f S idx) P = 0) :
    algNWSubst D f P = 0 := by
  by_contra hne
  have hlt : (algNWSubst D f P).totalDegree < S.card :=
    lt_of_le_of_lt (totalDegree_algNWSubst_le D f P) hdeg
  obtain ⟨z, hzS, hz_ne⟩ := exists_grid_eval_ne_zero hne S hlt
  let e : Fin (S.card ^ t) ≃ (Fin t → S) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let zSub : Fin t → S := fun u => ⟨z u, hzS u⟩
  have hpt : algNWHittingSet D f S (e.symm zSub) = algNWPoint D f z := by
    unfold algNWHittingSet
    funext i
    congr 1
    funext u
    have heq : (Fintype.equivFinOfCardEq (α := Fin t → S) (n := S.card ^ t) (by simp)).symm
        ((Fintype.equivFinOfCardEq (α := Fin t → S) (n := S.card ^ t) (by simp)) zSub) = zSub :=
      Equiv.symm_apply_apply _ zSub
    change ((Fintype.equivFinOfCardEq (α := Fin t → S) (n := S.card ^ t) (by simp)).symm
        ((Fintype.equivFinOfCardEq (α := Fin t → S) (n := S.card ^ t) (by simp)) zSub) u).val = z u
    rw [heq]
  have hzero := hvan (e.symm zSub)
  rw [hpt, ← eval_algNWSubst] at hzero
  exact hz_ne hzero

/-- The `k`-th algebraic hybrid substitution (`0 ≤ k ≤ n`): variables `j < k` remain formal
indeterminates `X (Sum.inl j)` while variables `j ≥ k` are replaced by `f(z|_{S_j})`. -/
noncomputable def hybridSubst {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (k : ℕ) :
    Fin n → MvPolynomial (Fin n ⊕ Fin t) 𝔽 :=
  fun j => if j.val < k then X (Sum.inl j) else MvPolynomial.rename Sum.inr (algNWCoord D f j)

/-- The `k`-th algebraic hybrid polynomial `H_k(x, z) = P(x_0, ..., x_{k-1}, f(z|_{S_k}), ..., f(z|_{S_{n-1}}))`. -/
noncomputable def hybridPoly {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽)
    (P : MvPolynomial (Fin n) 𝔽) (k : ℕ) : MvPolynomial (Fin n ⊕ Fin t) 𝔽 :=
  MvPolynomial.bind₁ (hybridSubst D f k) P

/-- At `k = 0`, `hybridPoly D f P 0 = rename Sum.inr (algNWSubst D f P)`. -/
theorem hybridPoly_zero {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (P : MvPolynomial (Fin n) 𝔽) :
    hybridPoly D f P 0 = MvPolynomial.rename Sum.inr (algNWSubst D f P) := by
  unfold hybridPoly algNWSubst
  have h : MvPolynomial.bind₁ (hybridSubst D f 0) =
      (MvPolynomial.rename (R := 𝔽) Sum.inr).comp (MvPolynomial.bind₁ (algNWCoord D f)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [hybridSubst]
  exact AlgHom.congr_fun h P

/-- At `k = n`, `hybridPoly D f P n = rename Sum.inl P`. -/
theorem hybridPoly_full {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (P : MvPolynomial (Fin n) 𝔽) :
    hybridPoly D f P n = MvPolynomial.rename Sum.inl P := by
  unfold hybridPoly
  have h : MvPolynomial.bind₁ (hybridSubst D f n) = MvPolynomial.rename (R := 𝔽) Sum.inl := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [hybridSubst, j.isLt]
  exact AlgHom.congr_fun h P

/-- Existence of a hybrid transition index `k : Fin n` with `H_k = 0` and `H_{k+1} ≠ 0`
whenever `P ≠ 0` and `algNWSubst D f P = 0`. -/
theorem exists_hybrid_step {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (P : MvPolynomial (Fin n) 𝔽)
    (hPne : P ≠ 0) (hvan : algNWSubst D f P = 0) :
    ∃ k : Fin n, hybridPoly D f P k.val = 0 ∧ hybridPoly D f P (k.val + 1) ≠ 0 := by
  have h0 : hybridPoly D f P 0 = 0 := by rw [hybridPoly_zero, hvan, map_zero]
  have hn : hybridPoly D f P n ≠ 0 := by
    rw [hybridPoly_full]
    intro hzero
    apply hPne
    apply MvPolynomial.rename_injective (R := 𝔽) Sum.inl Sum.inl_injective
    rw [hzero, map_zero]
  suffices ∀ r ≤ n, hybridPoly D f P r ≠ 0 →
      ∃ k : Fin n, hybridPoly D f P k.val = 0 ∧ hybridPoly D f P (k.val + 1) ≠ 0 from
    this n le_rfl hn
  intro r hr hne
  induction r with
  | zero => exact absurd h0 hne
  | succ r ih =>
    by_cases hprev : hybridPoly D f P r = 0
    · exact ⟨⟨r, hr⟩, hprev, hne⟩
    · exact ih (Nat.le_of_succ_le hr) hprev

/-- Helper: partial specialization fixing all spectator variables in `Fin n ⊕ Fin t` to `α`,
mapping `Sum.inl k ↦ X 0` (`T`) and `Sum.inr (D.blockEmb k r) ↦ X r.succ` (`y_r`). -/
noncomputable def hybridSpecMap {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (k : Fin n) (α : Fin n ⊕ Fin t → 𝔽) :
    Fin n ⊕ Fin t → MvPolynomial (Fin (m + 1)) 𝔽
  | Sum.inl j => if j = k then X (0 : Fin (m + 1)) else C (α (Sum.inl j))
  | Sum.inr u =>
      if h : ∃ r : Fin m, D.blockEmb k r = u then X (Classical.choose h).succ
      else C (α (Sum.inr u))

/-- For any `r : Fin m`, `hybridSpecMap` sends `Sum.inr (D.blockEmb k r)` to `X r.succ`. -/
theorem hybridSpecMap_blockEmb {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (D : AlgNWDesign n t m a) (k : Fin n) (α : Fin n ⊕ Fin t → 𝔽) (r : Fin m) :
    hybridSpecMap D k α (Sum.inr (D.blockEmb k r)) = X r.succ := by
  unfold hybridSpecMap
  have hex : ∃ r' : Fin m, D.blockEmb k r' = D.blockEmb k r := ⟨r, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 2
  exact (D.blockEmb k).injective (Classical.choose_spec hex)

/-- Renaming/specializing a multilinear polynomial by sending each variable to either a distinct
variable `X (varMap i)` or a constant `C (constMap i)` preserves multilinearity, total degree
`≤ m`, and restricts active variables to those mapped to variables. -/
theorem isMultilinear_bind₁_var_or_const {𝔽 : Type*} [CommSemiring 𝔽] {m N : ℕ}
    (f : MvPolynomial (Fin m) 𝔽) (hml : IsMultilinear f)
    (g : Fin m → MvPolynomial (Fin N) 𝔽)
    (active : Fin m → Prop) [DecidablePred active]
    (varMap : Fin m → Fin N) (constMap : Fin m → 𝔽)
    (hg : ∀ r, g r = if active r then X (varMap r) else C (constMap r))
    (hinj : ∀ r₁ r₂, active r₁ → active r₂ → varMap r₁ = varMap r₂ → r₁ = r₂) :
    IsMultilinear (MvPolynomial.bind₁ g f) ∧
    (MvPolynomial.bind₁ g f).totalDegree ≤ m ∧
    (∀ d ∈ (MvPolynomial.bind₁ g f).support, ∀ v : Fin N, d v ≠ 0 →
      ∃ r : Fin m, active r ∧ varMap r = v) := by
  have hexp : MvPolynomial.bind₁ g f =
      ∑ e ∈ f.support,
        monomial (∑ r ∈ e.support.filter active, Finsupp.single (varMap r) (e r))
          (f.coeff e * ∏ r ∈ e.support.filter (fun r => ¬active r), (constMap r) ^ (e r)) := by
    conv_lhs => rw [f.as_sum, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [monomial_eq, Finsupp.prod, map_mul, map_prod, bind₁_C_right]
    have hsplit := (Finset.prod_filter_mul_prod_filter_not e.support active
      (fun r => (g r) ^ (e r))).symm
    have hprod : (∏ r ∈ e.support, (MvPolynomial.bind₁ g) (X r ^ e r)) =
        (∏ r ∈ e.support.filter active, (X (varMap r) : MvPolynomial (Fin N) 𝔽) ^ e r) *
        (∏ r ∈ e.support.filter (fun r => ¬active r), C (constMap r ^ e r)) := by
      have h1 : (∏ r ∈ e.support, (MvPolynomial.bind₁ g) (X r ^ e r)) =
          ∏ r ∈ e.support, (g r) ^ e r := by
        apply Finset.prod_congr rfl; intro r _; rw [map_pow, bind₁_X_right]
      rw [h1, hsplit]
      congr 1
      · apply Finset.prod_congr rfl
        intro r hr
        simp only [hg r, (Finset.mem_filter.mp hr).2, ↓reduceIte]
      · apply Finset.prod_congr rfl
        intro r hr
        simp only [hg r, (Finset.mem_filter.mp hr).2, ↓reduceIte, map_pow]
    rw [hprod, ← map_prod, mul_left_comm, ← map_mul]
    have hXprod :
        (∏ r ∈ e.support.filter active, (X (varMap r) : MvPolynomial (Fin N) 𝔽) ^ e r) =
          monomial (∑ r ∈ e.support.filter active, Finsupp.single (varMap r) (e r)) 1 := by
      induction (e.support.filter active) using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a s ha ih' =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih', X_pow_eq_monomial,
            monomial_mul_monomial, mul_one]
    rw [hXprod, mul_comm, C_mul_monomial, mul_one]
  have hsupp_all : ∀ d ∈ (MvPolynomial.bind₁ g f).support,
      ∃ e ∈ f.support, d = ∑ r ∈ e.support.filter active, Finsupp.single (varMap r) (e r) := by
    intro d hd
    rw [hexp] at hd
    have hne : (∑ e ∈ f.support,
        monomial (∑ r ∈ e.support.filter active, Finsupp.single (varMap r) (e r))
          (f.coeff e * ∏ r ∈ e.support.filter (fun r => ¬active r), (constMap r) ^ (e r))).coeff d ≠ 0 :=
      mem_support_iff.mp hd
    rw [coeff_sum] at hne
    obtain ⟨e, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [coeff_monomial] at hterm
    split_ifs at hterm with hdeq
    · exact ⟨e, he, hdeq.symm⟩
    · exact absurd rfl hterm
  refine ⟨?_, ?_, ?_⟩
  · intro d hd v
    obtain ⟨e, he, rfl⟩ := hsupp_all d hd
    rw [Finsupp.finsetSum_apply]
    by_cases hv : ∃ r ∈ e.support.filter active, varMap r = v
    · obtain ⟨r₀, hr₀, hr₀v⟩ := hv
      rw [Finset.sum_eq_single r₀]
      · rw [hr₀v, Finsupp.single_eq_same]; exact hml e he r₀
      · intro r hr hrne
        have hact₀ := (Finset.mem_filter.mp hr₀).2
        have hact := (Finset.mem_filter.mp hr).2
        have hneq : v ≠ varMap r := fun h => hrne (hinj r r₀ hact hact₀ (h.symm.trans hr₀v.symm))
        rw [Finsupp.single_eq_of_ne hneq]
      · intro hnot; exact absurd hr₀ hnot
    · push Not at hv
      have h0 : (∑ r ∈ e.support.filter active, Finsupp.single (varMap r) (e r) v) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finsupp.single_eq_of_ne (Ne.symm (hv r hr))]
      omega
  · have hdeg1 : ∀ r : Fin m, (g r).totalDegree ≤ 1 := by
      intro r
      rw [hg r]
      split_ifs
      · refine le_trans (totalDegree_monomial_le (Finsupp.single (varMap r) 1) (1 : 𝔽)) ?_
        simp
      · simp [totalDegree_C]
    calc
      (MvPolynomial.bind₁ g f).totalDegree ≤ f.totalDegree * 1 :=
        totalDegree_bind₁_le g 1 hdeg1 f
      _ = f.totalDegree := mul_one _
      _ ≤ m := hml.totalDegree_le
  · intro d hd v hdv
    obtain ⟨e, _, rfl⟩ := hsupp_all d hd
    rw [Finsupp.finsetSum_apply] at hdv
    obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdv
    refine ⟨r, (Finset.mem_filter.mp hr).2, ?_⟩
    by_contra hneq
    exact hrne (Finsupp.single_eq_of_ne (Ne.symm hneq))

/-- Single input-wire compilation step used by `buildNWInputList`. -/
noncomputable def buildNWInputStep {𝔽 : Type*} [CommSemiring 𝔽] {n t m : ℕ}
    (G₁ : AlgDAG 𝔽 (m + 1)) (varWires : Fin (m + 1) → Fin G₁.numGates)
    (k j : Fin n) (α : Fin n ⊕ Fin t → 𝔽)
    (L : List (Fin (m + 1))) (P : MvPolynomial (Fin (m + 1)) 𝔽) :
    G₁.ExtRes (fun G₂ => Fin G₂.numGates) :=
  if j.val < k.val then
    let gt := AlgGate.const (α (Sum.inl j))
    ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  else if j.val = k.val then
    ⟨G₁, AlgDAG.Extends.refl G₁, varWires 0⟩
  else
    buildMultilinearOnList G₁ varWires L P

/-- Gate-count bound for `buildNWInputStep`. -/
theorem buildNWInputStep_numGates_le {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (G₁ : AlgDAG 𝔽 (m + 1)) (varWires : Fin (m + 1) → Fin G₁.numGates)
    (k j : Fin n) (α : Fin n ⊕ Fin t → 𝔽)
    (L : List (Fin (m + 1))) (P : MvPolynomial (Fin (m + 1)) 𝔽)
    (hlen : j.val > k.val → L.length ≤ a) :
    (buildNWInputStep G₁ varWires k j α L P).dag.numGates ≤
      G₁.numGates + (3 * 2 ^ a + 1) := by
  unfold buildNWInputStep
  have hpow1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  split_ifs with hlt heq
  · dsimp only [AlgDAG.numGates_push]; omega
  · dsimp only; omega
  · have hgt : j.val > k.val := by omega
    have hl : L.length ≤ a := hlen hgt
    have hpow : 2 ^ L.length ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hl
    have hml := buildMultilinearOnList_numGates_le G₁ varWires L P
    omega

/-- Correctness of `buildNWInputStep`. -/
theorem buildNWInputStep_eval {𝔽 : Type*} [CommSemiring 𝔽] {n t m : ℕ}
    (G₁ : AlgDAG 𝔽 (m + 1)) (varWires : Fin (m + 1) → Fin G₁.numGates)
    (hvars : ∀ v : Fin (m + 1), G₁.evalWire (varWires v).val (varWires v).isLt = X v)
    (k j : Fin n) (α : Fin n ⊕ Fin t → 𝔽)
    (L : List (Fin (m + 1))) (P : MvPolynomial (Fin (m + 1)) 𝔽)
    (hlt_eq : j.val < k.val → P = C (α (Sum.inl j)))
    (heq_eq : j.val = k.val → P = X (0 : Fin (m + 1)))
    (hgt_ml : j.val > k.val →
      L.Nodup ∧ IsMultilinear P ∧ ∀ d ∈ P.support, ∀ v : Fin (m + 1), d v ≠ 0 → v ∈ L) :
    let res := buildNWInputStep G₁ varWires k j α L P
    res.dag.evalWire res.out.val res.out.isLt = P := by
  unfold buildNWInputStep
  split_ifs with hlt heq
  · dsimp only [AlgDAG.lastWire]
    rw [AlgDAG.evalWire_push_const, hlt_eq hlt]
  · dsimp only
    rw [hvars 0, heq_eq heq]
  · obtain ⟨hnd, hml, hsupp⟩ := hgt_ml (by omega)
    exact buildMultilinearOnList_eval G₁ varWires hvars L hnd P hml hsupp

/-- Helper: compile `n` polynomial inputs `polys : Fin n → MvPolynomial (Fin (m + 1)) 𝔽` onto a
base DAG `G` containing variable wires `varWires`, where each input is either a constant (`1` gate),
`X 0` (`0` gates), or a multilinear polynomial supported on a duplicate-free list `L_j` of length
`≤ a` (`≤ 3 * 2^a + 1` gates). -/
noncomputable def buildNWInputList {𝔽 : Type*} [CommSemiring 𝔽] {n t m : ℕ}
    (G : AlgDAG 𝔽 (m + 1)) (varWires : Fin (m + 1) → Fin G.numGates)
    (k : Fin n) (α : Fin n ⊕ Fin t → 𝔽)
    (lists : Fin n → List (Fin (m + 1))) (polys : Fin n → MvPolynomial (Fin (m + 1)) 𝔽) :
    (count : ℕ) → (hc : count ≤ n) → G.ExtRes (fun G' => Fin count → Fin G'.numGates)
  | 0, _ => ⟨G, AlgDAG.Extends.refl G, fun i => nomatch i⟩
  | count + 1, hc =>
      let prev := buildNWInputList G varWires k α lists polys count (Nat.le_of_succ_le hc)
      let j : Fin n := ⟨count, hc⟩
      let step := buildNWInputStep prev.dag (fun v => prev.ext.liftWire (varWires v))
        k j α (lists j) (polys j)
      let out' : Fin (count + 1) → Fin step.dag.numGates := fun i =>
        if hi : i.val < count then step.ext.liftWire (prev.out ⟨i.val, hi⟩) else step.out
      ⟨step.dag, step.ext.trans prev.ext, out'⟩

/-- Gate-count bound for `buildNWInputList`: adds at most `count * (3 * 2^a + 1)` gates when every
block list has length `≤ a`. -/
theorem buildNWInputList_numGates_le {𝔽 : Type*} [CommSemiring 𝔽] {n t m a : ℕ}
    (G : AlgDAG 𝔽 (m + 1)) (varWires : Fin (m + 1) → Fin G.numGates)
    (k : Fin n) (α : Fin n ⊕ Fin t → 𝔽)
    (lists : Fin n → List (Fin (m + 1))) (polys : Fin n → MvPolynomial (Fin (m + 1)) 𝔽)
    (hlen : ∀ j : Fin n, j.val > k.val → (lists j).length ≤ a)
    (count : ℕ) (hc : count ≤ n) :
    (buildNWInputList G varWires k α lists polys count hc).dag.numGates ≤
      G.numGates + count * (3 * 2 ^ a + 1) := by
  induction count with
  | zero => simp [buildNWInputList]
  | succ count ih =>
    dsimp only [buildNWInputList]
    have hprev := ih (Nat.le_of_succ_le hc)
    have hstep := buildNWInputStep_numGates_le
      (buildNWInputList G varWires k α lists polys count (Nat.le_of_succ_le hc)).dag
      (fun v => (buildNWInputList G varWires k α lists polys count (Nat.le_of_succ_le hc)).ext.liftWire
        (varWires v))
      k ⟨count, hc⟩ α (lists ⟨count, hc⟩) (polys ⟨count, hc⟩) (hlen ⟨count, hc⟩)
    nlinarith

/-- Correctness of `buildNWInputList`: entry `i` computes `polys i`. -/
theorem buildNWInputList_eval {𝔽 : Type*} [CommSemiring 𝔽] {n t m : ℕ}
    (G : AlgDAG 𝔽 (m + 1)) (varWires : Fin (m + 1) → Fin G.numGates)
    (hvars : ∀ v : Fin (m + 1), G.evalWire (varWires v).val (varWires v).isLt = X v)
    (k : Fin n) (α : Fin n ⊕ Fin t → 𝔽)
    (lists : Fin n → List (Fin (m + 1))) (polys : Fin n → MvPolynomial (Fin (m + 1)) 𝔽)
    (hlt_eq : ∀ j : Fin n, j.val < k.val → polys j = C (α (Sum.inl j)))
    (heq_eq : polys k = X (0 : Fin (m + 1)))
    (hgt_ml : ∀ j : Fin n, j.val > k.val →
      (lists j).Nodup ∧ IsMultilinear (polys j) ∧
        ∀ d ∈ (polys j).support, ∀ v : Fin (m + 1), d v ≠ 0 → v ∈ lists j)
    (count : ℕ) (hc : count ≤ n) (i : Fin count) :
    (buildNWInputList G varWires k α lists polys count hc).dag.evalWire
        ((buildNWInputList G varWires k α lists polys count hc).out i).val
        ((buildNWInputList G varWires k α lists polys count hc).out i).isLt =
      polys ⟨i.val, lt_of_lt_of_le i.isLt hc⟩ := by
  induction count with
  | zero => exact nomatch i
  | succ count ih =>
    have hprev := fun x => ih (Nat.le_of_succ_le hc) x
    dsimp only [buildNWInputList]
    set prev := buildNWInputList G varWires k α lists polys count (Nat.le_of_succ_le hc)
    set step := buildNWInputStep prev.dag (fun v => prev.ext.liftWire (varWires v))
      k ⟨count, hc⟩ α (lists ⟨count, hc⟩) (polys ⟨count, hc⟩)
    by_cases hi : i.val < count
    · simp only [hi, ↓reduceDIte]
      rw [step.ext.evalWire_lift]
      exact hprev ⟨i.val, hi⟩
    · have hieq : i.val = count := by omega
      simp only [hi, ↓reduceDIte]
      have hfin : (⟨i.val, lt_of_lt_of_le i.isLt hc⟩ : Fin n) = ⟨count, hc⟩ := Fin.ext hieq
      rw [hfin]
      exact buildNWInputStep_eval prev.dag (fun v => prev.ext.liftWire (varWires v))
        (fun v => by rw [prev.ext.evalWire_lift]; exact hvars v)
        k ⟨count, hc⟩ α (lists ⟨count, hc⟩) (polys ⟨count, hc⟩)
        (hlt_eq ⟨count, hc⟩)
        (fun heq => by
          have hk : (⟨count, hc⟩ : Fin n) = k := Fin.ext heq
          rw [hk]; exact heq_eq)
        (hgt_ml ⟨count, hc⟩)

/-- **Algebraic Hybrid Annihilating-Circuit Lemma
(`ag05_alg_nw_vanishing_gives_annihilating_circuit`):**
If `f : MvPolynomial (Fin m) 𝔽` is multilinear and a nonzero degree-`≤ d`, size-`≤ s_P` circuit
`C_P : AlgCircuit 𝔽 n` satisfies `algNWSubst D f C_P.evalPoly = 0` for a design
`D : AlgNWDesign n t m a`, then there exists an explicit algebraic circuit
`C_Q : AlgCircuit 𝔽 (m + 1)` of size `≤ (m + 1) + n * (3 * 2^a + 1) + s_P` and degree
`≤ d * max 1 m` with `C_Q.evalPoly ≠ 0` and `substT f C_Q.evalPoly = 0`. -/
theorem ag05_alg_nw_vanishing_gives_annihilating_circuit
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] [DecidableEq 𝔽] {n t m a d sP : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (hfml : IsMultilinear f)
    (CP : AlgCircuit 𝔽 n) (hPne : CP.evalPoly ≠ 0)
    (hPdeg : CP.evalPoly.totalDegree ≤ d) (hPsize : CP.size ≤ sP)
    (hvan : algNWSubst D f CP.evalPoly = 0) :
    ∃ CQ : AlgCircuit 𝔽 (m + 1),
      CQ.evalPoly ≠ 0 ∧
      CQ.evalPoly.totalDegree ≤ d * max 1 m ∧
      CQ.size ≤ (m + 1) + n * (3 * 2 ^ a + 1) + sP ∧
      substT f CQ.evalPoly = 0 := by
  classical
  obtain ⟨k, hHk0, hHk1_ne⟩ := exists_hybrid_step D f CP.evalPoly hPne hvan
  obtain ⟨α, hα⟩ := exists_eval_ne_zero_sum hHk1_ne
  let spec : MvPolynomial (Fin n ⊕ Fin t) 𝔽 →ₐ[𝔽] MvPolynomial (Fin (m + 1)) 𝔽 :=
    MvPolynomial.aeval (hybridSpecMap D k α)
  let Qpoly : MvPolynomial (Fin (m + 1)) 𝔽 := spec (hybridPoly D f CP.evalPoly (k.val + 1))
  have hQne : Qpoly ≠ 0 := by
    let β : Fin (m + 1) → 𝔽 :=
      Fin.cases (α (Sum.inl k)) (fun r => α (Sum.inr (D.blockEmb k r)))
    have hcomp : (MvPolynomial.eval β).comp spec.toRingHom = MvPolynomial.eval α := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [spec]
      · intro v
        cases v with
        | inl j =>
          by_cases hjk : j = k
          · subst hjk; simp [spec, hybridSpecMap, β]
          · simp [spec, hybridSpecMap, hjk]
        | inr u =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            spec, aeval_X, hybridSpecMap, eval_X]
          by_cases hex : ∃ r : Fin m, D.blockEmb k r = u
          · simp only [hex, ↓reduceDIte, eval_X, β, Fin.cases_succ, Classical.choose_spec hex]
          · simp only [hex, ↓reduceDIte, eval_C]
    intro h0
    apply hα
    have hev := RingHom.congr_fun hcomp (hybridPoly D f CP.evalPoly (k.val + 1))
    change MvPolynomial.eval β Qpoly = MvPolynomial.eval α (hybridPoly D f CP.evalPoly (k.val + 1))
      at hev
    rw [h0, map_zero] at hev
    exact hev.symm
  have hQroot : substT f Qpoly = 0 := by
    have hcomp : ((substT f).comp spec).comp (MvPolynomial.bind₁ (hybridSubst D f (k.val + 1))) =
        ((substT f).comp spec).comp (MvPolynomial.bind₁ (hybridSubst D f k.val)) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, bind₁_X_right, hybridSubst]
      by_cases hjk : j.val < k.val
      · have hlt : j.val < k.val + 1 := by omega
        simp only [hlt, hjk, ↓reduceIte]
      · by_cases hjeq : j.val = k.val
        · have hj_eq : j = k := Fin.ext hjeq
          rw [hj_eq]
          simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte]
          have hlhs : substT f (spec (X (Sum.inl k))) = f := by
            simp [spec, hybridSpecMap]
          rw [hlhs]
          have hf_id :
              ((substT f).comp spec).comp
                ((MvPolynomial.rename (R := 𝔽) Sum.inr).comp
                  (MvPolynomial.rename (R := 𝔽) (D.blockEmb k))) =
                AlgHom.id 𝔽 (MvPolynomial (Fin m) 𝔽) := by
            apply MvPolynomial.algHom_ext
            intro r
            change substT f (spec (MvPolynomial.rename Sum.inr (MvPolynomial.rename (D.blockEmb k) (X r)))) = X r
            rw [rename_X, rename_X]
            simp only [spec, aeval_X]
            rw [hybridSpecMap_blockEmb, substT_X_succ]
          exact (AlgHom.congr_fun hf_id f).symm
        · have hnot1 : ¬(j.val < k.val + 1) := by omega
          simp only [hnot1, hjk, ↓reduceIte]
    have hfun := AlgHom.congr_fun hcomp CP.evalPoly
    change substT f Qpoly = substT f (spec (hybridPoly D f CP.evalPoly k.val)) at hfun
    rw [hfun, hHk0, map_zero, map_zero]
  let polys : Fin n → MvPolynomial (Fin (m + 1)) 𝔽 :=
    fun j => spec (hybridSubst D f (k.val + 1) j)
  have hQbind : Qpoly = MvPolynomial.bind₁ polys CP.evalPoly := by
    have h : spec.comp (MvPolynomial.bind₁ (hybridSubst D f (k.val + 1))) =
        MvPolynomial.bind₁ polys := by
      apply MvPolynomial.algHom_ext
      intro j; simp [polys]
    exact AlgHom.congr_fun h CP.evalPoly
  let activeSet : Fin n → Finset (Fin (m + 1)) := fun j =>
    (Finset.univ.filter (fun r : Fin m => D.blockEmb k r ∈ D.sets j)).image Fin.succ
  let lists : Fin n → List (Fin (m + 1)) := fun j => (activeSet j).toList
  have hlists_nodup : ∀ j : Fin n, (lists j).Nodup := fun j => Finset.nodup_toList _
  have hlists_len : ∀ j : Fin n, j.val > k.val → (lists j).length ≤ a := by
    intro j hgt
    have hjk : k ≠ j := fun h => by subst h; omega
    rw [Finset.length_toList]
    have hcard : (activeSet j).card ≤ (D.sets k ∩ D.sets j).card := by
      unfold activeSet
      rw [Finset.card_image_of_injective _ (Fin.succ_injective m)]
      have hsub :
          (Finset.univ.filter (fun r : Fin m => D.blockEmb k r ∈ D.sets j)).image
              (D.blockEmb k) ⊆ D.sets k ∩ D.sets j := by
        intro u hu
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_inter.mpr ⟨D.blockEmb_mem k r, (Finset.mem_filter.mp hr).2⟩
      rw [← Finset.card_image_of_injective _ (D.blockEmb k).injective]
      exact Finset.card_le_card hsub
    exact le_trans hcard (D.inter_le k j hjk)
  have hgt_props : ∀ j : Fin n, j.val > k.val →
      IsMultilinear (polys j) ∧ (polys j).totalDegree ≤ m ∧
        ∀ d ∈ (polys j).support, ∀ v : Fin (m + 1), d v ≠ 0 → v ∈ lists j := by
    intro j hgt
    have hnot : ¬(j.val < k.val + 1) := by omega
    have hpoly_eq : polys j = MvPolynomial.bind₁
        (fun r : Fin m => hybridSpecMap D k α (Sum.inr (D.blockEmb j r))) f := by
      unfold polys hybridSubst algNWCoord
      simp only [hnot, ↓reduceIte]
      have hcomp : spec.comp ((MvPolynomial.rename (R := 𝔽) Sum.inr).comp
          (MvPolynomial.rename (R := 𝔽) (D.blockEmb j))) =
        MvPolynomial.bind₁ (fun r : Fin m => hybridSpecMap D k α (Sum.inr (D.blockEmb j r))) := by
        apply MvPolynomial.algHom_ext
        intro r; simp [spec]
      exact AlgHom.congr_fun hcomp f
    rw [hpoly_eq]
    let act : Fin m → Prop := fun r => ∃ r' : Fin m, D.blockEmb k r' = D.blockEmb j r
    let vMap : Fin m → Fin (m + 1) := fun r =>
      if h : act r then (Classical.choose h).succ else 0
    let cMap : Fin m → 𝔽 := fun r => α (Sum.inr (D.blockEmb j r))
    have hg : ∀ r : Fin m,
        hybridSpecMap D k α (Sum.inr (D.blockEmb j r)) =
          if act r then X (vMap r) else C (cMap r) := by
      intro r
      unfold hybridSpecMap vMap cMap
      by_cases h : act r
      · simp [h, act]
      · simp [h, act]
    have hinj : ∀ r₁ r₂, act r₁ → act r₂ → vMap r₁ = vMap r₂ → r₁ = r₂ := by
      intro r₁ r₂ h1 h2 heqv
      simp only [vMap, h1, h2, ↓reduceDIte] at heqv
      have hch : Classical.choose h1 = Classical.choose h2 := Fin.succ_injective m heqv
      have hemb : D.blockEmb j r₁ = D.blockEmb j r₂ := by
        rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, hch]
      exact (D.blockEmb j).injective hemb
    obtain ⟨hml', hdeg', hsupp'⟩ :=
      isMultilinear_bind₁_var_or_const f hfml _ act vMap cMap hg hinj
    refine ⟨hml', hdeg', ?_⟩
    intro d hd v hdv
    obtain ⟨r, hact, rfl⟩ := hsupp' d hd v hdv
    simp only [vMap, hact, ↓reduceDIte]
    rw [Finset.mem_toList]
    unfold activeSet
    refine Finset.mem_image.mpr ⟨Classical.choose hact, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Classical.choose_spec hact]
    exact D.blockEmb_mem j r
  have hpoly_lt : ∀ j : Fin n, j.val < k.val → polys j = C (α (Sum.inl j)) := by
    intro j hlt
    have hlt1 : j.val < k.val + 1 := by omega
    have hne : j ≠ k := fun h => by subst h; omega
    unfold polys hybridSubst
    simp only [hlt1, ↓reduceIte, spec, aeval_X, hybridSpecMap, hne]
  have hpoly_eq_k : polys k = X (0 : Fin (m + 1)) := by
    unfold polys hybridSubst
    simp only [Nat.lt_succ_self, ↓reduceIte, spec, aeval_X, hybridSpecMap]
  have hQdeg : Qpoly.totalDegree ≤ d * max 1 m := by
    rw [hQbind]
    have hdeg_in : ∀ j : Fin n, (polys j).totalDegree ≤ max 1 m := by
      intro j
      by_cases hlt : j.val < k.val
      · rw [hpoly_lt j hlt, totalDegree_C]; exact Nat.zero_le _
      · by_cases heq : j.val = k.val
        · have hj_eq : j = k := Fin.ext heq
          rw [hj_eq, hpoly_eq_k]
          refine le_trans (totalDegree_monomial_le (Finsupp.single (0 : Fin (m + 1)) 1) (1 : 𝔽)) ?_
          simp
        · exact le_trans (hgt_props j (by omega)).2.1 (le_max_right 1 m)
    exact le_trans (totalDegree_bind₁_le polys (max 1 m) hdeg_in CP.evalPoly)
      (Nat.mul_le_mul_right _ hPdeg)
  let G₀ := AlgDAG.varDAG 𝔽 (m + 1)
  let varWires : Fin (m + 1) → Fin G₀.numGates := fun v => ⟨v.val, v.isLt⟩
  let inpRes := buildNWInputList G₀ varWires k α lists polys n le_rfl
  let compRes := inpRes.dag.composeCircuit inpRes.out CP
  have heval : (compRes.dag.toCircuit compRes.out).evalPoly = Qpoly := by
    unfold AlgCircuit.evalPoly AlgDAG.toCircuit
    dsimp only
    rw [AlgDAG.composeCircuit_eval, hQbind]
    congr 1; congr 1; funext j
    exact buildNWInputList_eval G₀ varWires
      (fun v => AlgDAG.evalWire_varDAG v v.isLt) k α lists polys
      hpoly_lt hpoly_eq_k
      (fun j hgt => ⟨hlists_nodup j, (hgt_props j hgt).1, (hgt_props j hgt).2.2⟩)
      n le_rfl j
  refine ⟨compRes.dag.toCircuit compRes.out, ?_, ?_, ?_, ?_⟩
  · rw [heval]; exact hQne
  · rw [heval]; exact hQdeg
  · unfold AlgCircuit.size AlgDAG.toCircuit
    dsimp only
    have h1 : inpRes.dag.numGates ≤ G₀.numGates + n * (3 * 2 ^ a + 1) :=
      buildNWInputList_numGates_le G₀ varWires k α lists polys hlists_len n le_rfl
    have h2 : compRes.dag.numGates ≤ inpRes.dag.numGates + CP.size :=
      inpRes.dag.composeCircuit_numGates_le inpRes.out CP
    have hG0 : G₀.numGates = m + 1 := rfl
    omega
  · rw [heval]; exact hQroot

/-- Explicit hardness threshold required on `f(y_1, ..., y_m)` so that the algebraic
Nisan–Wigderson generator hits all `n`-variate degree-`≤ d` circuits of size `≤ s_P`. -/
def ag05HardnessThreshold (n m a d sP : ℕ) : ℕ :=
  ag05HenselBound m (d * max 1 m) ((m + 1) + n * (3 * 2 ^ a + 1) + sP)

/-- **Direction 2 Flagship (`ag05_hard_poly_implies_alg_nw_hsg` — Agrawal 2005, Thm. 4.4):**
Over any characteristic-zero field `𝔽` (in particular `ℚ`), let `D : AlgNWDesign n t m a` be a
combinatorial design and let `f : MvPolynomial (Fin m) 𝔽` be a multilinear polynomial that has
NO algebraic DAG circuit of size `≤ ag05HardnessThreshold n m a d sP`. Then for ANY finite grid
`S : Finset 𝔽` with `d * m < S.card`, the algebraic Nisan–Wigderson hitting set
`algNWHittingSet D f S` of cardinality `S.card ^ t` hits EVERY nonzero `n`-variate polynomial
of total degree `≤ d` computed by an algebraic circuit of size `≤ sP`. -/
theorem ag05_hard_poly_implies_alg_nw_hsg
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] [DecidableEq 𝔽] {n t m a d sP : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (hfml : IsMultilinear f)
    (hhard : ¬∃ C : AlgCircuit 𝔽 m, C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold n m a d sP)
    (S : Finset 𝔽) (hS : d * m < S.card) :
    IsHittingSet d sP (algNWHittingSet D f S) := by
  intro P ⟨hPdeg, CP, hCPeval, hCPsize⟩ hPne
  by_contra hnone
  push Not at hnone
  have hdeg_lt : P.totalDegree * f.totalDegree < S.card :=
    lt_of_le_of_lt (Nat.mul_le_mul hPdeg hfml.totalDegree_le) hS
  have hvan : algNWSubst D f CP.evalPoly = 0 := by
    rw [hCPeval]
    exact algNW_grid_vanish_implies_formal_zero D f S P hdeg_lt hnone
  have hCPne : CP.evalPoly ≠ 0 := by rwa [hCPeval]
  have hCPdeg : CP.evalPoly.totalDegree ≤ d := by rwa [hCPeval]
  obtain ⟨CQ, hCQne, hCQdeg, hCQsize, hCQroot⟩ :=
    ag05_alg_nw_vanishing_gives_annihilating_circuit D f hfml CP hCPne hCPdeg hCPsize hvan
  obtain ⟨Cf, hCfeval, hCfsize⟩ :=
    ag05_nonzero_annihilator_gives_small_circuit CQ f hfml.totalDegree_le hCQne hCQdeg hCQsize
      hCQroot
  exact hhard ⟨Cf, hCfeval, hCfsize⟩

end PNP.Ag05DivisionFreeHenselAndAlgNWCore
