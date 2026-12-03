/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BRSPPIntersectionClosureCore
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Polynomial and Rational Threshold Functions, and Adaptive Queries to `PP`

This module derives the circuit-complexity consequences of the Beigel–Reingold–Spielman
construction (R. Beigel, N. Reingold, D. Spielman, *PP is closed under intersection*,
J. Comput. System Sci. 50(2):191–202, 1995, doi:10.1006/jcss.1995.1017) and states exactly
how far the closure argument reaches for adaptive queries.

1. **Threshold functions (`Section 1`).** A Boolean function `f` on `{0,1}^n` is
   sign-represented by an integer polynomial `P` (`SignRep f P`) when `P` never vanishes on
   the cube and `f x ↔ 0 < P(x)`. It is a polynomial threshold function of degree `D`
   (`IsPTF f D`) when such a `P` has total degree at most `D`. A rational threshold
   representation (`RatThresholdRep`) is a sum of fractions `N i / Q i` with every
   denominator positive on the cube.
2. **Composition (`Section 2`).** Let `f i` be sign-represented by `P i` with
   `|P i (x)| < 2^d` and total degree at most `D`, and let `(w, θ)` be a nondegenerate
   threshold with `2 ∑ |w i| + 1 < 3^t`. Then the threshold of the `f i` is sign-represented by
   the single integer polynomial `brsH t d w θ P`, of total degree at most `k · d · t · D`
   (`ptf_threshold_compose`). Before the denominators are cleared, the same threshold is a sum
   of `k` fractions, each of total degree at most `d · t · D` (`rat_threshold_compose`). With
   unit weights `t = O(log k)`, so the polynomial degree is `O(k · D · log W · log k)` and each
   fraction has degree `O(D · log W · log k)`, where `2^d` is the weight bound `W`.
3. **Two linear threshold gates (`Section 3`).** Linear threshold functions are not closed
   under `AND`: `(x₀ ∨ x₁) ∧ (x₂ ∨ x₃)` is not one (`and_of_ors_not_ltf`). The `AND` of two
   linear threshold gates whose linear forms are bounded by `W` is a polynomial threshold
   function of degree at most `4 (log₂ (2W + 1) + 1)` (`and_two_ltf_isPTF`).
4. **Adaptive queries (`Section 4`).** A query tree (`QTree`) asks `PP` questions
   adaptively. Its accepting paths give a disjunction of conjunctions of literals, so the
   predicate it computes is in `PP` (`pp_query_tree`). The bit bound is polynomial in `2^D`
   for depth `D`, hence polynomial for `D = O(log n)`. For non-adaptive majority over `m`
   queries the bound is polynomial in `m` (`brsBits_maj_le`).

## Scope

* The degree bounds are upper bounds. The Minsky–Papert lower bounds for perceptrons are not
  formalized; the only lower bound here is the one-line fact that a single linear threshold
  gate does not suffice for the `AND` of two.
* "Rational threshold function" means a sum of fractions with positive denominators. Putting
  the sum over a common denominator multiplies the degrees, which is exactly the polynomial
  bound of `ptf_threshold_compose`.
* The query-tree theorem converts an adaptive tree of depth `D` into a disjunction over at
  most `2^D` accepting paths. Its bit bound is polynomial in `2^D`, so it yields
  `P^{PP[O(log n)]} ⊆ PP` per input length but says nothing about polynomially many adaptive
  queries; whether `P^{PP} = PP` is open.

All results use only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace PNP.BRSRationalPTFAndMajPPTheorem

open Finset MvPolynomial PNP.BRSNewmanRationalSignCore PNP.BRSPPIntersectionClosureCore

/-! ## Section 1: Polynomial and Rational Threshold Functions -/

variable {n : ℕ}

/-- The `0/1` embedding of a Boolean point into `ℤ^n`. -/
def cube (x : Fin n → Bool) : Fin n → ℤ :=
  fun i => if x i then 1 else 0

/-- `P` sign-represents `f`: `P` never vanishes on the cube and `f x ↔ 0 < P(x)`. -/
def SignRep (f : (Fin n → Bool) → Bool) (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ x, eval (cube x) P ≠ 0 ∧ (f x = true ↔ 0 < eval (cube x) P)

/-- `f` is a polynomial threshold function of degree at most `D`. -/
def IsPTF (f : (Fin n → Bool) → Bool) (D : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin n) ℤ, P.totalDegree ≤ D ∧ SignRep f P

/-- A rational threshold representation: every denominator is positive on the cube and
`f x ↔ θ < ∑ i, N i (x) / Q i (x)`. -/
def RatThresholdRep {ι : Type*} [Fintype ι] (f : (Fin n → Bool) → Bool)
    (N Q : ι → MvPolynomial (Fin n) ℤ) (θ : ℤ) : Prop :=
  ∀ x, (∀ i, 0 < eval (cube x) (Q i)) ∧
    (f x = true ↔ (θ : ℝ) < ∑ i, ((eval (cube x) (N i) : ℤ) : ℝ) / ((eval (cube x) (Q i) : ℤ) : ℝ))

/-- The `±1` value of a Boolean. -/
def bpm (b : Bool) : ℤ :=
  if b then 1 else -1

/-- The sign of a sign-representing polynomial is the `±1` value of the function. -/
theorem sign_eval_of_signRep {f : (Fin n → Bool) → Bool} {P : MvPolynomial (Fin n) ℤ}
    (h : SignRep f P) (x : Fin n → Bool) : (eval (cube x) P).sign = bpm (f x) := by
  obtain ⟨hne, hiff⟩ := h x
  cases hf : f x
  · have : ¬ 0 < eval (cube x) P := fun hp => by simp [hiff.2 hp] at hf
    exact Int.sign_eq_neg_one_of_neg (by omega)
  · exact Int.sign_eq_one_of_pos (hiff.1 hf)

/-! ## Section 2: The Composition Theorems -/

/-- Integer constants have total degree zero. -/
theorem totalDegree_intCast (c : ℤ) : ((c : MvPolynomial (Fin n) ℤ)).totalDegree = 0 := by
  rw [← map_intCast (C : ℤ →+* MvPolynomial (Fin n) ℤ) c, totalDegree_C]

/-- Powers of two have total degree zero. -/
theorem totalDegree_two_pow (k : ℕ) : ((2 : MvPolynomial (Fin n) ℤ) ^ k).totalDegree = 0 := by
  have : (2 : MvPolynomial (Fin n) ℤ) ^ k = C (2 ^ k) := by rw [map_pow, map_ofNat]
  rw [this, totalDegree_C]

/-- Total degree of Newman's product: at most `d · (t · D)`. -/
theorem totalDegree_newmanP (t d : ℕ) {P : MvPolynomial (Fin n) ℤ} {D : ℕ}
    (hP : P.totalDegree ≤ D) : (newmanP t d P).totalDegree ≤ d * (t * D) := by
  unfold newmanP
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ k ∈ range d, ((P + 2 ^ k) ^ t).totalDegree ≤ t * D := by
    intro k _
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    refine (totalDegree_add _ _).trans (max_le hP ?_)
    rw [totalDegree_two_pow]; exact Nat.zero_le _
  refine (sum_le_sum h).trans ?_
  simp

/-- Total degree of the odd part. -/
theorem totalDegree_brsA (t d : ℕ) {P : MvPolynomial (Fin n) ℤ} {D : ℕ}
    (hP : P.totalDegree ≤ D) : (brsA t d P).totalDegree ≤ d * (t * D) :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_newmanP t d hP)
    (totalDegree_newmanP t d (by rwa [totalDegree_neg])))

/-- Total degree of the even part. -/
theorem totalDegree_brsB (t d : ℕ) {P : MvPolynomial (Fin n) ℤ} {D : ℕ}
    (hP : P.totalDegree ≤ D) : (brsB t d P).totalDegree ≤ d * (t * D) :=
  (totalDegree_add _ _).trans (max_le (totalDegree_newmanP t d hP)
    (totalDegree_newmanP t d (by rwa [totalDegree_neg])))

/-- Total degree of the combiner: at most `k · (d · (t · D))`. -/
theorem totalDegree_brsH {ι : Type*} [Fintype ι] [DecidableEq ι] (t d : ℕ) (w : ι → ℤ)
    (θ : ℤ) {P : ι → MvPolynomial (Fin n) ℤ} {D : ℕ} (hP : ∀ i, (P i).totalDegree ≤ D) :
    (brsH t d w θ P).totalDegree ≤ Fintype.card ι * (d * (t * D)) := by
  have hprod : ∀ g : ι → MvPolynomial (Fin n) ℤ, (∀ j, (g j).totalDegree ≤ d * (t * D)) →
      (∏ j, g j).totalDegree ≤ Fintype.card ι * (d * (t * D)) := by
    intro g hg
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (sum_le_sum fun j _ => hg j).trans ?_
    simp
  have hc : ∀ (c : ℤ) (Y : MvPolynomial (Fin n) ℤ), Y.totalDegree ≤ Fintype.card ι * (d * (t * D)) →
      ((c : MvPolynomial (Fin n) ℤ) * Y).totalDegree ≤ Fintype.card ι * (d * (t * D)) := by
    intro c Y hY
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_intCast, zero_add]
    exact hY
  unfold brsH
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => hc _ _ (hprod _ ?_))
    intro j
    split_ifs
    · exact totalDegree_brsA t d (hP j)
    · exact totalDegree_brsB t d (hP j)
  · exact hc _ _ (hprod _ fun j => totalDegree_brsB t d (hP j))

/-- **BRS composition for polynomial threshold functions.** If `P i` sign-represents `f i`
with `|P i (x)| < 2^d`, and `(w, θ)` is a nondegenerate threshold with
`2 ∑ |w i| + 1 < 3^t`, then `brsH t d w θ P` sign-represents the threshold of the `f i` and has
total degree at most `k · (d · (t · D))`. -/
theorem ptf_threshold_compose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → (Fin n → Bool) → Bool) (P : ι → MvPolynomial (Fin n) ℤ) (D d t : ℕ)
    (hP : ∀ i, SignRep (f i) (P i)) (hdeg : ∀ i, (P i).totalDegree ≤ D)
    (hW : ∀ i x, |eval (cube x) (P i)| < 2 ^ d) (w : ι → ℤ) (θ : ℤ)
    (ht : 2 * ∑ i, |w i| + 1 < 3 ^ t) (hnd : ∀ x, ∑ i, w i * bpm (f i x) ≠ θ) :
    SignRep (fun x => decide (θ < ∑ i, w i * bpm (f i x))) (brsH t d w θ P) ∧
      (brsH t d w θ P).totalDegree ≤ Fintype.card ι * (d * (t * D)) := by
  refine ⟨fun x => ?_, totalDegree_brsH t d w θ hdeg⟩
  have heval : eval (cube x) (brsH t d w θ P) = brsH t d w θ fun i => eval (cube x) (P i) :=
    map_brsH (eval (cube x)) t d w θ P
  have hsign : ∀ i, (eval (cube x) (P i)).sign = bpm (f i x) := fun i =>
    sign_eval_of_signRep (hP i) x
  have key := brsH_sign t d w θ (fun i => eval (cube x) (P i)) (fun i => ((hP i) x).1)
    (fun i => hW i x) ht (by simpa [hsign] using hnd x)
  rw [heval]
  refine ⟨key.2, ?_⟩
  rw [decide_eq_true_iff]
  simpa [hsign] using key.1.symm

/-- Over the integers with positive denominators, the combiner is positive exactly when the
weighted sum of fractions exceeds `θ`. -/
theorem brsH_pos_iff_frac {ι : Type*} [Fintype ι] [DecidableEq ι] (t d : ℕ) (w : ι → ℤ)
    (θ : ℤ) (y : ι → ℤ) (hB : ∀ i, 0 < brsB t d (y i)) :
    0 < brsH t d w θ y ↔
      (θ : ℝ) < ∑ i, ((w i * brsA t d (y i) : ℤ) : ℝ) / ((brsB t d (y i) : ℤ) : ℝ) := by
  have hBr : ∀ i, 0 < brsB t d ((y i : ℤ) : ℝ) := fun i => by
    rw [← cast_brsB]; exact_mod_cast hB i
  have hcast : ((brsH t d w θ y : ℤ) : ℝ) = brsH t d w θ (fun i => ((y i : ℤ) : ℝ)) := by
    have h := map_brsH (Int.castRingHom ℝ) t d w θ y
    simpa using h
  rw [brsH_eq_mul _ _ _ _ _ (fun i => (hBr i).ne')] at hcast
  have hP : 0 < ∏ j, brsB t d ((y j : ℤ) : ℝ) := prod_pos fun j _ => hBr j
  have hsum : ∑ i, ((w i * brsA t d (y i) : ℤ) : ℝ) / ((brsB t d (y i) : ℤ) : ℝ) =
      ∑ i, (w i : ℝ) * (brsA t d ((y i : ℤ) : ℝ) / brsB t d ((y i : ℤ) : ℝ)) := by
    refine sum_congr rfl fun i _ => ?_
    push_cast
    rw [cast_brsA, cast_brsB]
    ring
  rw [hsum]
  constructor
  · intro h
    have h' : (0 : ℝ) < ((brsH t d w θ y : ℤ) : ℝ) := by exact_mod_cast h
    rw [hcast] at h'
    have := (pos_iff_pos_of_mul_pos h').2 hP
    linarith
  · intro h
    have : (0 : ℝ) < ((brsH t d w θ y : ℤ) : ℝ) := by
      rw [hcast]; exact mul_pos (by linarith) hP
    exact_mod_cast this

/-- **BRS composition for rational threshold functions.** Under the hypotheses of
`ptf_threshold_compose`, the threshold of the `f i` has a rational threshold representation
with numerators `w i · brsA (P i)` and denominators `brsB (P i)`, each of total degree at most
`d · (t · D)`. -/
theorem rat_threshold_compose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → (Fin n → Bool) → Bool) (P : ι → MvPolynomial (Fin n) ℤ) (D d t : ℕ)
    (hP : ∀ i, SignRep (f i) (P i)) (hdeg : ∀ i, (P i).totalDegree ≤ D)
    (hW : ∀ i x, |eval (cube x) (P i)| < 2 ^ d) (w : ι → ℤ) (θ : ℤ)
    (ht : 2 * ∑ i, |w i| + 1 < 3 ^ t) (hnd : ∀ x, ∑ i, w i * bpm (f i x) ≠ θ) :
    RatThresholdRep (fun x => decide (θ < ∑ i, w i * bpm (f i x)))
        (fun i => (w i : MvPolynomial (Fin n) ℤ) * brsA t d (P i)) (fun i => brsB t d (P i)) θ ∧
      (∀ i, ((w i : MvPolynomial (Fin n) ℤ) * brsA t d (P i)).totalDegree ≤ d * (t * D)) ∧
      (∀ i, (brsB t d (P i)).totalDegree ≤ d * (t * D)) := by
  have ht1 : 1 ≤ t := by
    by_contra h
    have h0 : t = 0 := by omega
    rw [h0, pow_zero] at ht
    have : 0 ≤ ∑ i, |w i| := sum_nonneg fun i _ => abs_nonneg _
    omega
  refine ⟨fun x => ?_, fun i => ?_, fun i => totalDegree_brsB t d (hdeg i)⟩
  · have hBpos : ∀ i, 0 < brsB t d (eval (cube x) (P i)) := by
      intro i
      have h := (brs_err_bound t d ht1 _ ((hP i) x).1 (hW i x)).1
      rw [← cast_brsB] at h
      exact_mod_cast h
    have hQ : ∀ i, eval (cube x) (brsB t d (P i)) = brsB t d (eval (cube x) (P i)) := fun i =>
      map_brsB (eval (cube x)) t d (P i)
    have hN : ∀ i, eval (cube x) ((w i : MvPolynomial (Fin n) ℤ) * brsA t d (P i)) =
        w i * brsA t d (eval (cube x) (P i)) := fun i => by
      rw [map_mul, map_intCast, map_brsA, Int.cast_id]
    refine ⟨fun i => by rw [hQ]; exact hBpos i, ?_⟩
    simp only [hQ, hN]
    rw [← brsH_pos_iff_frac t d w θ _ hBpos]
    have h := (ptf_threshold_compose f P D d t hP hdeg hW w θ ht hnd).1 x
    rw [map_brsH] at h
    exact h.2
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_intCast, zero_add]
    exact totalDegree_brsA t d (hdeg i)

/-! ## Section 3: Two Linear Threshold Gates -/

/-- `(x₀ ∨ x₁) ∧ (x₂ ∨ x₃)`. -/
def andOfOrs (x : Fin 4 → Bool) : Bool :=
  (x 0 || x 1) && (x 2 || x 3)

/-- **Linear threshold functions are not closed under `AND`.** No integer weights `a` and
threshold `c` satisfy `andOfOrs x ↔ c ≤ ∑ a i · x i` on all of `{0,1}^4`. -/
theorem and_of_ors_not_ltf (a : Fin 4 → ℤ) (c : ℤ) :
    ¬ ∀ x : Fin 4 → Bool, (andOfOrs x = true ↔ c ≤ ∑ i, a i * cube x i) := by
  intro h
  have h1 := (h ![true, false, true, false]).1 (by decide)
  have h2 := (h ![false, true, false, true]).1 (by decide)
  have h3 := (h ![true, true, false, false]).not.1 (by decide)
  have h4 := (h ![false, false, true, true]).not.1 (by decide)
  simp [Fin.sum_univ_four, cube] at h1 h2 h3 h4
  omega

/-- The odd integer linear form `2 (∑ a i x i - c) + 1` as a degree-one polynomial. -/
noncomputable def ltfPoly (a : Fin n → ℤ) (c : ℤ) : MvPolynomial (Fin n) ℤ :=
  2 * (∑ i, C (a i) * X i - C c) + 1

/-- Evaluation of `ltfPoly`. -/
theorem eval_ltfPoly (a : Fin n → ℤ) (c : ℤ) (x : Fin n → Bool) :
    eval (cube x) (ltfPoly a c) = 2 * (∑ i, a i * cube x i - c) + 1 := by
  simp [ltfPoly]

/-- `ltfPoly` has total degree at most one. -/
theorem totalDegree_ltfPoly (a : Fin n → ℤ) (c : ℤ) : (ltfPoly a c).totalDegree ≤ 1 := by
  unfold ltfPoly
  have h2 : (2 : MvPolynomial (Fin n) ℤ).totalDegree = 0 := by
    simpa using totalDegree_two_pow (n := n) 1
  have h1 : (1 : MvPolynomial (Fin n) ℤ).totalDegree = 0 := totalDegree_one
  have hsum : (∑ i, C (a i) * X i - C c : MvPolynomial (Fin n) ℤ).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X _).le
  refine (totalDegree_add _ _).trans (max_le ?_ (by rw [h1]; omega))
  refine (totalDegree_mul _ _).trans ?_
  rw [h2, zero_add]
  exact hsum

/-- `ltfPoly a c` sign-represents the gate `c ≤ ∑ a i x i`. -/
theorem signRep_ltfPoly (a : Fin n → ℤ) (c : ℤ) :
    SignRep (fun x => decide (c ≤ ∑ i, a i * cube x i)) (ltfPoly a c) := by
  intro x
  rw [eval_ltfPoly]
  refine ⟨by omega, ?_⟩
  rw [decide_eq_true_iff]
  omega

/-- **`AND` of two linear threshold gates is a low-degree PTF.** If both linear forms
satisfy `|∑ a i x i - c| ≤ W` on the cube, then the `AND` of the two gates is a polynomial
threshold function of degree at most `4 (log₂ (2W + 1) + 1)`. -/
theorem and_two_ltf_isPTF (a₁ a₂ : Fin n → ℤ) (c₁ c₂ : ℤ) (W : ℕ)
    (hW₁ : ∀ x : Fin n → Bool, |∑ i, a₁ i * cube x i - c₁| ≤ W)
    (hW₂ : ∀ x : Fin n → Bool, |∑ i, a₂ i * cube x i - c₂| ≤ W) :
    IsPTF (fun x => decide (c₁ ≤ ∑ i, a₁ i * cube x i) && decide (c₂ ≤ ∑ i, a₂ i * cube x i))
      (4 * (Nat.log 2 (2 * W + 1) + 1)) := by
  set d := Nat.log 2 (2 * W + 1) + 1
  have hd : 2 * W + 1 < 2 ^ d := Nat.lt_pow_succ_log_self (by norm_num) _
  have hd' : (2 * W + 1 : ℤ) < 2 ^ d := by exact_mod_cast hd
  set f : Fin 2 → (Fin n → Bool) → Bool :=
    ![fun x => decide (c₁ ≤ ∑ i, a₁ i * cube x i), fun x => decide (c₂ ≤ ∑ i, a₂ i * cube x i)]
  set P : Fin 2 → MvPolynomial (Fin n) ℤ := ![ltfPoly a₁ c₁, ltfPoly a₂ c₂]
  have hP : ∀ i, SignRep (f i) (P i) := by
    intro i; fin_cases i
    · exact signRep_ltfPoly a₁ c₁
    · exact signRep_ltfPoly a₂ c₂
  have hdeg : ∀ i, (P i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · exact totalDegree_ltfPoly a₁ c₁
    · exact totalDegree_ltfPoly a₂ c₂
  have hWb : ∀ i x, |eval (cube x) (P i)| < 2 ^ d := by
    intro i x; fin_cases i
    · have := abs_le.1 (hW₁ x)
      show |eval (cube x) (ltfPoly a₁ c₁)| < 2 ^ d
      rw [eval_ltfPoly, abs_lt]; constructor <;> linarith [this.1, this.2]
    · have := abs_le.1 (hW₂ x)
      show |eval (cube x) (ltfPoly a₂ c₂)| < 2 ^ d
      rw [eval_ltfPoly, abs_lt]; constructor <;> linarith [this.1, this.2]
  have hbpm : ∀ b : Bool, bpm b = 1 ∨ bpm b = -1 := fun b => by cases b <;> simp [bpm]
  obtain ⟨hrep, hdeg'⟩ := ptf_threshold_compose f P 1 d 2 hP hdeg hWb (fun _ => 1) 1 (by simp)
    (fun x => by
      simp only [Fin.sum_univ_two, one_mul]
      rcases hbpm (f 0 x) with h0 | h0 <;> rcases hbpm (f 1 x) with h1 | h1 <;> rw [h0, h1] <;>
        decide)
  refine ⟨_, hdeg'.trans (le_of_eq (by simp [d]; ring)), fun x => ?_⟩
  refine ⟨(hrep x).1, ?_⟩
  rw [← (hrep x).2]
  simp only [Fin.sum_univ_two, one_mul, f, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases decide (c₁ ≤ ∑ i, a₁ i * cube x i) <;> cases decide (c₂ ≤ ∑ i, a₂ i * cube x i) <;>
    decide

/-! ## Section 4: Adaptive Query Trees -/

/-- An adaptive query tree: a leaf returns a bit; a node asks query `q` and continues in the
`false` or `true` subtree. -/
inductive QTree (Q : Type*) where
  -- Stop and output a bit.
  | leaf : Bool → QTree Q
  -- Ask `q`; continue in the first subtree on `false` and the second on `true`.
  | node : Q → QTree Q → QTree Q → QTree Q

namespace QTree

variable {Q : Type*}

/-- Run a query tree against an answer function. -/
def eval (ans : Q → Bool) : QTree Q → Bool
  | leaf b => b
  | node q l r => if ans q then r.eval ans else l.eval ans

/-- Depth: the maximal number of queries on a path. -/
def depth : QTree Q → ℕ
  | leaf _ => 0
  | node _ l r => max l.depth r.depth + 1

/-- Number of internal nodes, i.e. queries that a non-adaptive simulation asks. -/
def size : QTree Q → ℕ
  | leaf _ => 0
  | node _ l r => l.size + r.size + 1

/-- The root-to-leaf paths: the list of `(query, answer)` pairs on the path and the leaf bit. -/
def paths : QTree Q → List (List (Q × Bool) × Bool)
  | leaf b => [([], b)]
  | node q l r => (l.paths.map fun p => ((q, false) :: p.1, p.2)) ++
      (r.paths.map fun p => ((q, true) :: p.1, p.2))

/-- The queries asked on input `ans`: exactly one root-to-leaf path. -/
def asked (ans : Q → Bool) : QTree Q → List Q
  | leaf _ => []
  | node q l r => q :: if ans q then r.asked ans else l.asked ans

/-- An adaptive run asks at most `depth` queries. -/
theorem asked_length_le (ans : Q → Bool) (T : QTree Q) : (T.asked ans).length ≤ T.depth := by
  induction T with
  | leaf b => simp [asked, depth]
  | node q l r ihl ihr =>
    simp only [asked, depth, List.length_cons]
    split_ifs
    · have := le_max_right l.depth r.depth; omega
    · have := le_max_left l.depth r.depth; omega

/-- The output depends only on the answers to the queries actually asked. -/
theorem eval_congr_asked (ans ans' : Q → Bool) (T : QTree Q)
    (h : ∀ q ∈ T.asked ans, ans q = ans' q) : T.eval ans = T.eval ans' := by
  induction T with
  | leaf b => rfl
  | node q l r ihl ihr =>
    have hq : ans q = ans' q := h q (by simp [asked])
    simp only [eval, ← hq]
    split_ifs with hc
    · exact ihr fun q' hq' => h q' (by simp [asked, hc, hq'])
    · exact ihl fun q' hq' => h q' (by simp [asked, hc, hq'])

/-- A tree of depth `D` has at most `2^D - 1` internal nodes. -/
theorem size_add_one_le (T : QTree Q) : T.size + 1 ≤ 2 ^ T.depth := by
  induction T with
  | leaf b => simp [size, depth]
  | node q l r ihl ihr =>
    simp only [size, depth, pow_succ]
    have hl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

/-- The complete tree of depth `k` whose node at address `σ` asks `label σ`. -/
def complete (label : List Bool → Q) : ℕ → List Bool → QTree Q
  | 0, _ => leaf false
  | k + 1, σ => node (label σ) (complete label k (σ ++ [false])) (complete label k (σ ++ [true]))

/-- The complete tree of depth `k` has exactly `2^k - 1` internal nodes, so a non-adaptive
simulation of `k` adaptive queries may need `2^k - 1` queries. -/
theorem size_complete (label : List Bool → Q) (k : ℕ) (σ : List Bool) :
    (complete label k σ).size + 1 = 2 ^ k := by
  induction k generalizing σ with
  | zero => simp [complete, size]
  | succ k ih =>
    simp only [complete, size, pow_succ]
    have h1 := ih (σ ++ [false])
    have h2 := ih (σ ++ [true])
    omega

/-- There are at most `2^depth` paths. -/
theorem paths_length_le (T : QTree Q) : T.paths.length ≤ 2 ^ T.depth := by
  induction T with
  | leaf b => simp [paths, depth]
  | node q l r ihl ihr =>
    simp only [paths, depth, List.length_append, List.length_map, pow_succ]
    have hl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

/-- Every path has at most `depth` queries. -/
theorem path_length_le (T : QTree Q) : ∀ p ∈ T.paths, p.1.length ≤ T.depth := by
  induction T with
  | leaf b => simp [paths]
  | node q l r ihl ihr =>
    intro p hp
    simp only [paths, List.mem_append, List.mem_map] at hp
    simp only [depth]
    rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
    · have := ihl p' hp'; have := le_max_left l.depth r.depth; simp; omega
    · have := ihr p' hp'; have := le_max_right l.depth r.depth; simp; omega

/-- **Path characterization.** A tree accepts exactly when some accepting path is consistent
with the answers. -/
theorem eval_iff_paths (ans : Q → Bool) (T : QTree Q) :
    T.eval ans = true ↔ ∃ p ∈ T.paths, p.2 = true ∧ ∀ qa ∈ p.1, ans qa.1 = qa.2 := by
  induction T with
  | leaf b => simp [eval, paths]
  | node q l r ihl ihr =>
    simp only [eval, paths, List.mem_append, List.mem_map]
    cases hq : ans q
    · simp only [Bool.false_eq_true, ↓reduceIte, ihl]
      constructor
      · rintro ⟨p, hp, h2, h3⟩
        refine ⟨_, Or.inl ⟨p, hp, rfl⟩, h2, fun qa hqa => ?_⟩
        rcases List.mem_cons.1 hqa with rfl | h
        · exact hq
        · exact h3 qa h
      · rintro ⟨p, (⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩), h2, h3⟩
        · exact ⟨p', hp', h2, fun qa hqa => h3 qa (by simp [hqa])⟩
        · have := h3 (q, true) (by simp); simp [hq] at this
    · simp only [↓reduceIte, ihr]
      constructor
      · rintro ⟨p, hp, h2, h3⟩
        refine ⟨_, Or.inr ⟨p, hp, rfl⟩, h2, fun qa hqa => ?_⟩
        rcases List.mem_cons.1 hqa with rfl | h
        · exact hq
        · exact h3 qa h
      · rintro ⟨p, (⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩), h2, h3⟩
        · have := h3 (q, false) (by simp); simp [hq] at this
        · exact ⟨p', hp', h2, fun qa hqa => h3 qa (by simp [hqa])⟩

end QTree

/-- `tOf` is monotone. -/
theorem tOf_mono {a b : ℕ} (h : a ≤ b) : tOf a ≤ tOf b := by
  unfold tOf
  have := Nat.log_mono_right (b := 3) (show 2 * a + 1 ≤ 2 * b + 1 by omega)
  omega

/-- `GapTable.brsBits` is monotone in every argument. -/
theorem brsBits_mono {k k' t t' d d' ω ω' β β' : ℕ} (hk : k ≤ k') (ht : t ≤ t') (hd : d ≤ d')
    (hω : ω ≤ ω') (hβ : β ≤ β') : GapTable.brsBits k t d ω β ≤ GapTable.brsBits k' t' d' ω' β' := by
  unfold GapTable.brsBits
  have h1 : β + d + 2 ≤ β' + d' + 2 := by omega
  have h2 : t * (β + d + 2) ≤ t' * (β' + d' + 2) := Nat.mul_le_mul ht h1
  have h3 : d * (t * (β + d + 2) + 1) ≤ d' * (t' * (β' + d' + 2) + 1) :=
    Nat.mul_le_mul hd (by omega)
  have h4 : k * (d * (t * (β + d + 2) + 1) + 2) ≤ k' * (d' * (t' * (β' + d' + 2) + 1) + 2) :=
    Nat.mul_le_mul hk (by omega)
  omega

/-- The bit bound of a `k`-fold intersection of `PP` predicates with `b` bits. -/
def andBits (k b : ℕ) : ℕ :=
  GapTable.brsBits k (tOf k) (b + 2) k (b + 2)

/-- `andBits` is monotone. -/
theorem andBits_mono {k k' b b' : ℕ} (hk : k ≤ k') (hb : b ≤ b') : andBits k b ≤ andBits k' b' :=
  brsBits_mono hk (tOf_mono hk) (by omega) hk (by omega)

/-- **Adaptive query trees over `PP`.** Let every query predicate `L q` be in `PP` with `b`
bits, and let `T` be a query tree of depth `D`. Then the predicate "`T` accepts when every
query `q` is answered by `L q x`" is in `PP`, with bits
`andBits (2^D) (andBits D (b + 2))`, polynomial in `2^D` and `b`. -/
theorem pp_query_tree {α Q : Type*} (L : Q → α → Prop) (b : α → ℕ)
    (hL : ∀ q, PPWith (L q) b) (T : QTree Q) :
    PPWith (fun x => T.eval (fun q => @decide (L q x) (Classical.propDecidable _)) = true)
      fun x => andBits (2 ^ T.depth) (andBits T.depth (b x + 2)) := by
  classical
  set D := T.depth
  -- Literals `L q ↔ a`, each with `b + 2` bits.
  have hLit : ∀ qa : Q × Bool, PPWith (fun x => L qa.1 x ↔ qa.2 = true) fun x => b x + 2 := by
    rintro ⟨q, a⟩
    cases a
    · exact (pp_compl (hL q)).congr fun x => by simp
    · exact ((hL q).mono fun x => by omega).congr fun x => by simp
  -- A path predicate is the intersection of its literals.
  have hPath : ∀ p ∈ T.paths, PPWith (fun x => p.2 = true ∧
      ∀ j : Fin p.1.length, (L (p.1.get j).1 x ↔ (p.1.get j).2 = true))
      fun x => andBits D (b x + 2) := by
    intro p hp
    cases hp2 : p.2
    · exact (pp_false.mono fun x => Nat.zero_le _).congr fun x => by simp
    · have h := pp_and_k (fun (j : Fin p.1.length) x => L (p.1.get j).1 x ↔ (p.1.get j).2 = true)
        (fun x => b x + 2) fun j => hLit _
      refine (h.mono fun x => ?_).congr fun x => by simp
      have := andBits_mono (k := p.1.length) (k' := D) (b := b x + 2) (b' := b x + 2)
        (by simpa using T.path_length_le p hp) le_rfl
      simpa [andBits] using this
  -- Index the paths by `Fin T.paths.length` and take the union.
  have hPath' : ∀ i : Fin T.paths.length, PPWith (fun x => (T.paths.get i).2 = true ∧
      ∀ j : Fin (T.paths.get i).1.length,
        (L ((T.paths.get i).1.get j).1 x ↔ ((T.paths.get i).1.get j).2 = true))
      fun x => andBits D (b x + 2) := fun i => hPath _ (List.get_mem _ _)
  have hOr := pp_or_k _ _ hPath'
  refine (hOr.mono fun x => ?_).congr fun x => ?_
  · have := andBits_mono (k := T.paths.length) (k' := 2 ^ D) (b := andBits D (b x + 2))
      (b' := andBits D (b x + 2)) (by simpa using T.paths_length_le) le_rfl
    simpa [andBits] using this
  · rw [QTree.eval_iff_paths]
    constructor
    · rintro ⟨i, h2, h3⟩
      refine ⟨_, List.get_mem _ _, h2, fun qa hqa => ?_⟩
      obtain ⟨j, rfl⟩ := List.get_of_mem hqa
      have := h3 j
      by_cases hq : L ((T.paths.get i).1.get j).1 x <;> simp_all
    · rintro ⟨p, hp, h2, h3⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hp
      refine ⟨i, h2, fun j => ?_⟩
      have := h3 ((T.paths.get i).1.get j) (List.get_mem _ _)
      by_cases hq : L ((T.paths.get i).1.get j).1 x <;> simp_all

/-- `2m + 1 < 3^(m + 1)`, used to bound `tOf m ≤ m + 1`. -/
theorem two_mul_add_one_lt_three_pow (m : ℕ) : 2 * m + 1 < 3 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

/-- `tOf m ≤ m + 1`. -/
theorem tOf_le (m : ℕ) : tOf m ≤ m + 1 := by
  unfold tOf
  have := Nat.log_lt_of_lt_pow (b := 3) (by omega) (two_mul_add_one_lt_three_pow m)
  omega

/-- **Non-adaptive majority stays polynomial.** The bit bound of a majority (or `k`-fold
intersection or union) of `m` `PP` predicates with `b` bits is at most
`4 (m + 1)^2 (b + 3)^2`. -/
theorem brsBits_maj_le (m b : ℕ) : andBits m b ≤ 4 * (m + 1) ^ 2 * (b + 3) ^ 2 := by
  unfold andBits GapTable.brsBits
  have ht := tOf_le m
  have h1 : tOf m * (b + 2 + (b + 2) + 2) ≤ (m + 1) * (2 * (b + 3)) :=
    Nat.mul_le_mul ht (by omega)
  have h2 : (b + 2) * (tOf m * (b + 2 + (b + 2) + 2) + 1) ≤
      (b + 3) * ((m + 1) * (2 * (b + 3)) + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : m * ((b + 2) * (tOf m * (b + 2 + (b + 2) + 2) + 1) + 2) ≤
      (m + 1) * ((b + 3) * ((m + 1) * (2 * (b + 3)) + 1) + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hu1 : m + 1 ≤ (m + 1) * (b + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have hu3 : 3 ≤ (m + 1) * (b + 3) := by nlinarith
  have e : (m + 1) * ((b + 3) * ((m + 1) * (2 * (b + 3)) + 1) + 2) =
      2 * ((m + 1) * (b + 3)) ^ 2 + (m + 1) * (b + 3) + 2 * (m + 1) := by ring
  have e2 : 4 * (m + 1) ^ 2 * (b + 3) ^ 2 = 4 * ((m + 1) * (b + 3)) ^ 2 := by ring
  have hsq : 3 * ((m + 1) * (b + 3)) ≤ ((m + 1) * (b + 3)) ^ 2 := by nlinarith
  rw [e] at h3
  rw [e2]
  omega

end PNP.BRSRationalPTFAndMajPPTheorem
