/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSSV03QuadraticFormDiscrepancyCore

/-!
# Superlinear time-space lower bounds for randomized branching programs (BSSV 2003)

This module combines the embedded-rectangle decomposition of branching programs
(`PNP.BSSV03EmbeddedRectangleCore`) with the bias bound for quadratic forms on embedded
rectangles (`PNP.BSSV03QuadraticFormDiscrepancyCore`) into the main theorems of Beame, Saks, Sun
and Vee, *Time-space trade-off lower bounds for randomized computation of decision problems*
(J. ACM 50(2), 2003).

## Problems

For a prime `p` and `M = cauchyMat n p` (`M i j = (i + j + 2)⁻¹` in `𝔽_p`) let
`QFset n p S x = [x^T M x ∈ S]`. Two instances are used:

* `QF n p = QFset n p {0}`, the zero test of the quadratic form (`QFset_zero_eq_QF`);
* `QFhalf n p = QFset n p {0, …, ⌊p/2⌋ - 1}`, a nearly balanced version.

Both are explicit polynomial-time problems: `qfEval` evaluates `x^T M x` with exactly
`2 n² + 2 n` field operations (`qfEval_fst`, `qfEval_snd`).

## Main results

* `bssv03_det_err_lb`: for a deterministic `p`-ary branching program run for `r ℓ` steps with
  `2 r ℓ ≤ (d + 1) n`, `m 2^(d+3) ≤ n` and any `τ > 0`, the number of inputs on which it differs
  from `QFset n p S` is at least `κ c p^n`, where
  `κ = min(|S|/p, 1 - |S|/p) - |S| √(1/(τ p^m))` and
  `c = 1 - 4^(d+3) (d ℓ + 1)/n - |St|^(r+1) 4^n τ`.
* `bssv03_rand_err_lb`: the same bound for the error of a randomized program (Yao's principle).
* `bssv03_rand_err_lb_asymptotic`: for every `C` and every `g ≥ 2` there are explicit thresholds
  `G = qfFieldExp C g` and `N = qfLenThreshold C g` such that, whenever `p ≥ 2^G`, `n ≥ N`,
  `p > 2 n`, the space is at most `n` bits and the length is at most `C n`, every randomized
  program has error at least `(min(|S|/p, 1 - |S|/p) - |S|/(g p)) (1 - 2/g)` on some input.
* **`bssv03_quadratic_form_timespace_lb` (BSSV03 Theorem 1, zero test).** For every `C` there is
  `N` such that for all `n ≥ N`, all primes `p > 2 n`, all space bounds `S ≤ n` and all
  randomized `p`-ary branching programs of length `T` and space `S`: if the program decides `QF`
  with error at most `1 / (2 p)` on every input, then `T > C n`. (The trivial program that always
  rejects has error about `1/p`, so no small-space program of linear length does better than a
  constant factor over the trivial one.)
* **`bssv03_balanced_quadratic_form_timespace_lb` (bounded error).** The same conclusion for
  `QFhalf` with two-sided error at most `1/3` on every input.
* **`bssv03_explicit_in_p_vs_bp_lb` (BSSV03 Theorem 2).** `QF` is computable with `O(n²)` field
  operations, and it can be computed by a deterministic program of length `n` with `p^n` states
  (`qfFullBP`), yet randomized programs with space at most `n` bits (in particular `S = o(n)`)
  need superlinear length: `T = ω(n)`.

## Exact form of the trade-off

The thresholds are explicit. With `d = 2C`, `K = 2 g 4^(d+3) (d + 1)`,
`qfBlocks C g = 2 C K + 1` and `qfFieldExp C g = 2^(d+4) (qfBlocks C g + 4)`, the bound
`T > C n` holds as soon as `p ≥ 2^(qfFieldExp C g)` and `n ≥ qfLenThreshold C g` (with `g = 8` for
the zero test and `g = 40` for the balanced problem). Since `qfFieldExp C g = 2^(O(C))` for fixed
`g`, this is the statement `T = Ω(n log log p)` for space at most `n` bits; with `p ≈ 2 n` it
reads `T = Ω(n log log n)`. The original paper obtains a stronger dependence on the space (for
example `T = Ω(n √(log(n/S) / log log(n/S)))` in the Boolean case). The version here uses the
large-field model (`p > 2 n`) and a cruder accounting of the rectangle labels (each class label
records its two read sets, which costs a factor `4^n`); this is why the field must be large.
-/

namespace PNP.BSSV03

open Finset Matrix

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section Problems

/-- The target-set quadratic-form problem `QFset n p S x = [x^T M x ∈ S]`. -/
def QFset (n p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (x : Fin n → ZMod p) : Bool :=
  decide (qform (cauchyMat n p) x ∈ S)

/-- The zero test is the instance `S = {0}`. -/
theorem QFset_zero_eq_QF : QFset n p {0} = QF n p := by
  funext x
  simp [QFset, QF]

/-- The values `0, 1, …, k - 1` of `𝔽_p`. -/
def lowVals (p k : ℕ) : Finset (ZMod p) := (range k).image (fun i : ℕ => (i : ZMod p))

omit [Fact p.Prime] in
/-- For `k ≤ p` the values `0, …, k - 1` are distinct in `𝔽_p`. -/
theorem card_lowVals {k : ℕ} (hk : k ≤ p) : (lowVals p k).card = k := by
  rw [lowVals, card_image_of_injOn, card_range]
  intro a ha b hb h
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast] at h'
  rw [mem_coe, mem_range] at ha hb
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'

/-- The nearly balanced quadratic-form problem `[x^T M x ∈ {0, …, ⌊p/2⌋ - 1}]`. -/
def QFhalf (n p : ℕ) [Fact p.Prime] (x : Fin n → ZMod p) : Bool := QFset n p (lowVals p (p / 2)) x

end Problems

section Explicit

/-- One row of the evaluation: `(∑_j M i j x j, number of operations)`. -/
def rowEval (M : Matrix (Fin n) (Fin n) (ZMod p)) (x : Fin n → ZMod p) (i : Fin n) :
    ZMod p × ℕ :=
  (List.finRange n).foldl (fun acc j => (acc.1 + M i j * x j, acc.2 + 2)) (0, 0)

/-- Straight-line evaluation of `x^T M x`, returning the value and the number of field
operations (one multiplication and one addition per inner term, and per row). -/
def qfEval (M : Matrix (Fin n) (Fin n) (ZMod p)) (x : Fin n → ZMod p) : ZMod p × ℕ :=
  (List.finRange n).foldl
    (fun acc i => (acc.1 + x i * (rowEval M x i).1, acc.2 + ((rowEval M x i).2 + 2))) (0, 0)

/-- A left fold that accumulates two sums computes the two sums. -/
theorem foldl_pair {α R : Type*} [AddCommMonoid R] (l : List α) (f : α → R) (g : α → ℕ) (a : R)
    (k : ℕ) :
    l.foldl (fun acc j => (acc.1 + f j, acc.2 + g j)) (a, k) =
      (a + (l.map f).sum, k + (l.map g).sum) := by
  induction l generalizing a k with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons, Prod.mk.injEq]
    constructor
    · rw [add_assoc]
    · ring

/-- One row of the evaluation computes `(M x)_i` with `2 n` operations. -/
theorem rowEval_eq (M : Matrix (Fin n) (Fin n) (ZMod p)) (x : Fin n → ZMod p) (i : Fin n) :
    rowEval M x i = ((M *ᵥ x) i, 2 * n) := by
  rw [rowEval, foldl_pair (List.finRange n) (fun j => M i j * x j) (fun _ => 2)]
  simp only [zero_add, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul,
    Prod.mk.injEq]
  refine ⟨?_, mul_comm _ _⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [← List.sum_ofFn]
  congr 1
  exact (List.ofFn_eq_map).symm

/-- `qfEval` computes the quadratic form. -/
theorem qfEval_fst (M : Matrix (Fin n) (Fin n) (ZMod p)) (x : Fin n → ZMod p) :
    (qfEval M x).1 = qform M x := by
  have := foldl_pair (List.finRange n) (fun i => x i * (rowEval M x i).1)
    (fun i => (rowEval M x i).2 + 2) 0 0
  rw [qfEval, this]
  simp only [zero_add, rowEval_eq, qform, dotProduct]
  rw [← List.sum_ofFn]
  congr 1
  exact (List.ofFn_eq_map).symm

/-- `qfEval` uses exactly `2 n² + 2 n` field operations. -/
theorem qfEval_snd (M : Matrix (Fin n) (Fin n) (ZMod p)) (x : Fin n → ZMod p) :
    (qfEval M x).2 = 2 * n * n + 2 * n := by
  have := foldl_pair (List.finRange n) (fun i => x i * (rowEval M x i).1)
    (fun i => (rowEval M x i).2 + 2) 0 0
  rw [qfEval, this]
  simp only [zero_add, rowEval_eq, List.map_const', List.length_finRange, List.sum_replicate,
    smul_eq_mul]
  ring

/-- `QF` is decided by the explicit `O(n²)` evaluator. -/
theorem QF_eq_qfEval (x : Fin n → ZMod p) : QF n p x = decide ((qfEval (cauchyMat n p) x).1 = 0) := by
  rw [qfEval_fst]
  rfl

/-- The deterministic program of length `n` that reads every variable once and remembers all of
them (`p^n` states, i.e. space `n log₂ p`). -/
def qfFullBP (hn : 0 < n) : QBP n (ZMod p) (Fin n → ZMod p) where
  start := 0
  query t _ := ⟨t % n, Nat.mod_lt _ hn⟩
  next t s a := if t < n then Function.update s ⟨t % n, Nat.mod_lt _ hn⟩ a else s
  accept s := QF n p s

/-- After `t ≤ n` steps the full-memory program has recorded `x_0, …, x_(t-1)`. -/
theorem qfFullBP_run (hn : 0 < n) (x : Fin n → ZMod p) :
    ∀ t, t ≤ n → (qfFullBP (p := p) hn).run x t = fun i : Fin n => if (i : ℕ) < t then x i else 0
  | 0, _ => by
    funext i
    simp [QBP.run_zero, qfFullBP]
  | t + 1, h => by
    have ih := qfFullBP_run hn x t (by omega)
    rw [QBP.run_succ, ih]
    funext i
    have ht : t % n = t := Nat.mod_eq_of_lt (by omega)
    simp only [qfFullBP, show t < n by omega, ite_true, Function.update_apply]
    by_cases hi : i = ⟨t % n, Nat.mod_lt _ hn⟩
    · subst hi
      simp [ht]
    · simp only [hi, ite_false]
      have : (i : ℕ) ≠ t := fun h => hi (Fin.ext (by simp [ht, h]))
      by_cases hlt : (i : ℕ) < t
      · simp [hlt, show (i : ℕ) < t + 1 by omega]
      · simp [hlt, show ¬ (i : ℕ) < t + 1 by omega]

/-- `qfFullBP` decides `QF` exactly in `n` steps. -/
theorem qfFullBP_eval (hn : 0 < n) (x : Fin n → ZMod p) :
    (qfFullBP (p := p) hn).eval n x = QF n p x := by
  rw [QBP.eval, qfFullBP_run hn x n le_rfl]
  have : (fun i : Fin n => if (i : ℕ) < n then x i else 0) = x := by
    funext i
    simp [i.isLt]
  rw [this]
  rfl

/-- The full-memory program has `p^n` states. -/
theorem card_qfFullBP_states : Fintype.card (Fin n → ZMod p) = p ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

end Explicit

section ErrorBound

variable {St : Type*}

/-- Inputs that are good for the colouring `A` and lie in a class of density at least `τ`. -/
noncomputable def denseGood [DecidableEq St] (P : QBP n (ZMod p) St) (ℓ r m : ℕ) (A : Finset (Fin r ⊕ Fin n))
    (τ : ℝ) : Finset (Fin n → ZMod p) :=
  univ.filter (fun x => P.IsGood ℓ r m A x ∧
    τ * (p : ℝ) ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card) ≤ (P.cls ℓ r A x).card)

/-- Dense good inputs form a union of classes. -/
theorem denseGood_closed [DecidableEq St] (P : QBP n (ZMod p) St) (ℓ r m : ℕ)
    (A : Finset (Fin r ⊕ Fin n)) (τ : ℝ) :
    ∀ x ∈ denseGood P ℓ r m A τ, ∀ y ∈ P.cls ℓ r A x, y ∈ denseGood P ℓ r m A τ := by
  intro x hx y hy
  obtain ⟨hU, hV, -⟩ := QBP.sides_eq_of_mem_cls hy
  have hcl := QBP.cls_eq_of_mem hy
  rw [denseGood, mem_filter] at hx ⊢
  refine ⟨mem_univ _, ?_⟩
  simp only [QBP.IsGood] at hx ⊢
  rw [hU, hV, hcl]
  exact hx.2

/-- Good inputs outside sparse classes: at least `G - |St|^(r+1) 4^n τ p^n` of them if at least
`G` inputs are good. -/
theorem card_denseGood_ge [Fintype St] [DecidableEq St] (P : QBP n (ZMod p) St) (ℓ r m : ℕ)
    (A : Finset (Fin r ⊕ Fin n)) {τ : ℝ} (hτ : 0 ≤ τ) {G : ℝ}
    (hG : G ≤ ((univ.filter (fun x => P.IsGood ℓ r m A x)).card : ℝ)) :
    G - (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * (τ * (p : ℝ) ^ n) ≤
      (denseGood P ℓ r m A τ).card := by
  classical
  have h1 := QBP.card_small_classes_le (P := P) (ℓ := ℓ) (r := r) A hτ
  rw [ZMod.card] at h1
  have hsub : univ.filter (fun x => P.IsGood ℓ r m A x) ⊆ denseGood P ℓ r m A τ ∪
      univ.filter (fun x => ((P.cls ℓ r A x).card : ℝ) <
        τ * (p : ℝ) ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card)) := by
    intro x hx
    by_cases hb : τ * (p : ℝ) ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card) ≤
        (P.cls ℓ r A x).card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hb⟩)
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  have h3R : ((univ.filter (fun x => P.IsGood ℓ r m A x)).card : ℝ) ≤
      (denseGood P ℓ r m A τ).card + ((univ.filter (fun x => ((P.cls ℓ r A x).card : ℝ) <
        τ * (p : ℝ) ^ ((P.sideU ℓ r A x).card + (P.sideV ℓ r A x).card))).card : ℝ) := by
    exact_mod_cast h3
  linarith

/-- The relative bias parameter of a dense class: `√(1/(τ p^m))`. -/
noncomputable def biasPar (p m : ℕ) (τ : ℝ) : ℝ := Real.sqrt (1 / (τ * (p : ℝ) ^ m))

/-- In a class with both sides of size `≥ m` and density `≥ τ`, the bias term is at most
`|K| √(1/(τ p^m))`. -/
theorem sqrt_le_biasPar {m a b : ℕ} {K τ : ℝ} (hτ : 0 < τ) (ha : m ≤ a) (hb : m ≤ b)
    (hK : τ * (p : ℝ) ^ (a + b) ≤ K) :
    Real.sqrt (K * (p : ℝ) ^ max a b) ≤ K * biasPar p m τ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hppos : (0 : ℝ) < p := by linarith
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hmax : m + max a b ≤ a + b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hpow : τ * ((p : ℝ) ^ m * (p : ℝ) ^ max a b) ≤ K := by
    rw [← pow_add]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 hmax) hτ.le) hK
  rw [biasPar, show K * Real.sqrt (1 / (τ * (p : ℝ) ^ m)) =
      Real.sqrt (K ^ 2 * (1 / (τ * (p : ℝ) ^ m))) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hKpos.le]]
  apply Real.sqrt_le_sqrt
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have : K * (p : ℝ) ^ max a b * (τ * (p : ℝ) ^ m) = K * (τ * ((p : ℝ) ^ m * (p : ℝ) ^ max a b)) := by
    ring
  rw [this, sq]
  exact mul_le_mul_of_nonneg_left hpow hKpos.le

/-- **Errors inside one dense class.** In a class with both sides of size `≥ m` and density
`≥ τ`, the program errs on at least a `min(|S|/p, 1 - |S|/p) - |S| √(1/(τ p^m))` fraction. -/
theorem class_err_ge [DecidableEq St] (hp : 2 * n < p) (hp2 : 2 < p) (P : QBP n (ZMod p) St)
    {ℓ r m : ℕ} (hℓ : 0 < ℓ) (A : Finset (Fin r ⊕ Fin n)) (S : Finset (ZMod p)) {τ : ℝ}
    (hτ : 0 < τ) {x : Fin n → ZMod p} (hx : x ∈ denseGood P ℓ r m A τ) :
    (min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * biasPar p m τ) *
        (P.cls ℓ r A x).card ≤
      (((P.cls ℓ r A x).filter (fun y => P.eval (r * ℓ) y ≠ QFset n p S y)).card : ℝ) := by
  classical
  rw [denseGood, mem_filter] at hx
  simp only [QBP.IsGood] at hx
  obtain ⟨-, ⟨hmU, hmV⟩, hbig⟩ := hx
  set K := P.cls ℓ r A x with hKdef
  have hR := QBP.cls_isEmbeddedRect (P := P) hℓ A x
  have hdev := bssv03_quad_form_rect_bias_set hp hp2 hR S
  have hsq := sqrt_le_biasPar hτ hmU hmV hbig
  set Z := (K.filter (fun y => qform (cauchyMat n p) y ∈ S)).card with hZ
  set δ := biasPar p m τ
  have hS0 : (0 : ℝ) ≤ S.card := by positivity
  have hdevK : |(Z : ℝ) - S.card * K.card / p| ≤ S.card * (K.card * δ) :=
    hdev.trans (mul_le_mul_of_nonneg_left hsq hS0)
  have hconst : ∀ y ∈ K, P.eval (r * ℓ) y = P.eval (r * ℓ) x := fun y hy =>
    QBP.eval_eq_of_mem_cls hy
  have hKnn : (0 : ℝ) ≤ K.card := by positivity
  have hmin1 : min ((S.card : ℝ) / p) (1 - S.card / p) ≤ S.card / p := min_le_left _ _
  have hmin2 : min ((S.card : ℝ) / p) (1 - S.card / p) ≤ 1 - S.card / p := min_le_right _ _
  cases hb : P.eval (r * ℓ) x with
  | true =>
    have hfilt : K.filter (fun y => P.eval (r * ℓ) y ≠ QFset n p S y) =
        K.filter (fun y => ¬ qform (cauchyMat n p) y ∈ S) := by
      refine filter_congr (fun y hy => ?_)
      rw [hconst y hy, hb]
      simp [QFset]
    rw [hfilt]
    have hsplit := card_filter_add_card_filter_not (s := K)
      (fun y => qform (cauchyMat n p) y ∈ S)
    have hsplitR : (Z : ℝ) + ((K.filter (fun y => ¬ qform (cauchyMat n p) y ∈ S)).card : ℝ) =
        K.card := by exact_mod_cast hsplit
    have := (abs_le.mp hdevK).2
    have e : (min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * δ) * K.card ≤
        (1 - S.card / p) * K.card - S.card * (K.card * δ) := by
      have := mul_le_mul_of_nonneg_right hmin2 hKnn
      nlinarith
    have : (S.card : ℝ) * K.card / p = S.card / p * K.card := by ring
    linarith
  | false =>
    have hfilt : K.filter (fun y => P.eval (r * ℓ) y ≠ QFset n p S y) =
        K.filter (fun y => qform (cauchyMat n p) y ∈ S) := by
      refine filter_congr (fun y hy => ?_)
      rw [hconst y hy, hb]
      simp [QFset]
    rw [hfilt]
    have := (abs_le.mp hdevK).1
    have e : (min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * δ) * K.card ≤
        S.card / p * K.card - S.card * (K.card * δ) := by
      have := mul_le_mul_of_nonneg_right hmin1 hKnn
      nlinarith
    have : (S.card : ℝ) * K.card / p = S.card / p * K.card := by ring
    show _ ≤ (Z : ℝ)
    linarith

/-- **Deterministic error lower bound.** A deterministic `p`-ary program run for `r ℓ` steps
with `2 r ℓ ≤ (d + 1) n` differs from `QFset n p S` on at least `κ c p^n` inputs, where
`κ = min(|S|/p, 1 - |S|/p) - |S| √(1/(τ p^m))` (assumed nonnegative) and
`c = 1 - 4^(d+3)(d ℓ + 1)/n - |St|^(r+1) 4^n τ`. -/
theorem bssv03_det_err_lb [Fintype St] [DecidableEq St] (hp : 2 * n < p) (hp2 : 2 < p)
    (P : QBP n (ZMod p) St) {ℓ r d m : ℕ} (hℓ : 0 < ℓ) (hn : 0 < n)
    (h2 : 2 * (r * ℓ) ≤ (d + 1) * n) (hm : m * 2 ^ (d + 3) ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (S : Finset (ZMod p))
    (hκ : 0 ≤ min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * biasPar p m τ) :
    (min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * biasPar p m τ) *
        (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n - (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ) *
          (p : ℝ) ^ n ≤
      ((univ.filter (fun x => P.eval (r * ℓ) x ≠ QFset n p S x)).card : ℝ) := by
  classical
  obtain ⟨A, hgood⟩ := P.exists_good_colouring hℓ hn h2 hm
  rw [ZMod.card] at hgood
  set κ := min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * biasPar p m τ
  set B := denseGood P ℓ r m A τ
  have hB := card_denseGood_ge P ℓ r m A hτ.le hgood
  have hsum := QBP.sum_cls_frac A B (denseGood_closed P ℓ r m A τ)
    (fun y => P.eval (r * ℓ) y ≠ QFset n p S y)
  have hlow : κ * B.card ≤ ∑ x ∈ B,
      (((P.cls ℓ r A x).filter (fun y => P.eval (r * ℓ) y ≠ QFset n p S y)).card : ℝ) /
        (P.cls ℓ r A x).card := by
    calc κ * B.card = ∑ _x ∈ B, κ := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        refine sum_le_sum (fun x hx => ?_)
        have hpos : (0 : ℝ) < (P.cls ℓ r A x).card := by
          exact_mod_cast card_pos.mpr ⟨x, QBP.mem_cls_self A x⟩
        rw [le_div_iff₀ hpos]
        exact class_err_ge hp hp2 P hℓ A S hτ hx
  rw [hsum] at hlow
  have hsub : ((B.filter (fun y => P.eval (r * ℓ) y ≠ QFset n p S y)).card : ℝ) ≤
      ((univ.filter (fun x => P.eval (r * ℓ) x ≠ QFset n p S x)).card : ℝ) := by
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ B))
  have : κ * ((1 - 4 ^ (d + 3) * (d * ℓ + 1) / n -
      (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ) * (p : ℝ) ^ n) ≤ κ * B.card := by
    apply mul_le_mul_of_nonneg_left _ hκ
    have : (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n - (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ) *
        (p : ℝ) ^ n = (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n) * (p : ℝ) ^ n -
          (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * (τ * (p : ℝ) ^ n) := by ring
    rw [this]
    exact hB
  calc κ * (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n -
        (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ) * (p : ℝ) ^ n
      = κ * ((1 - 4 ^ (d + 3) * (d * ℓ + 1) / n -
        (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ) * (p : ℝ) ^ n) := by ring
    _ ≤ κ * B.card := this
    _ ≤ _ := hlow.trans hsub

/-- Padding a randomized program to a longer length. -/
def RandQBP.pad {St Ω : Type*} [Fintype Ω] (R : RandQBP n (ZMod p) St Ω) (T : ℕ) :
    RandQBP n (ZMod p) St Ω where
  weight := R.weight
  weight_nonneg := R.weight_nonneg
  weight_sum := R.weight_sum
  prog ω := (R.prog ω).pad T

omit [Fact p.Prime] in
/-- Padding a randomized program does not change its error probabilities. -/
theorem RandQBP.errProb_pad {St Ω : Type*} [Fintype Ω] (R : RandQBP n (ZMod p) St Ω)
    {T T' : ℕ} (h : T ≤ T') (f : (Fin n → ZMod p) → Bool) (x : Fin n → ZMod p) :
    (R.pad T).errProb T' f x = R.errProb T f x := by
  simp only [RandQBP.errProb, RandQBP.pad, QBP.eval_pad _ T T' h]

/-- **Randomized error lower bound** (Yao's principle plus `bssv03_det_err_lb`): if a randomized
program errs with probability at most `ε` on every input, then `κ c ≤ ε`. -/
theorem bssv03_rand_err_lb [Fintype St] [DecidableEq St] {Ω : Type*} [Fintype Ω]
    (hp : 2 * n < p) (hp2 : 2 < p) (R : RandQBP n (ZMod p) St Ω) {ℓ r d m : ℕ} (hℓ : 0 < ℓ)
    (hn : 0 < n) (h2 : 2 * (r * ℓ) ≤ (d + 1) * n) (hm : m * 2 ^ (d + 3) ≤ n) {τ : ℝ}
    (hτ : 0 < τ) (S : Finset (ZMod p))
    (hκ : 0 ≤ min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * biasPar p m τ) {ε : ℝ}
    (herr : ∀ x, R.errProb (r * ℓ) (QFset n p S) x ≤ ε) :
    (min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * biasPar p m τ) *
        (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n - (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ) ≤ ε := by
  obtain ⟨ω, hω⟩ := R.exists_det_err_le (r * ℓ) (QFset n p S) ε herr
  have hdet := bssv03_det_err_lb hp hp2 (R.prog ω) hℓ hn h2 hm hτ S hκ
  rw [ZMod.card] at hω
  have hppos : (0 : ℝ) < (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  exact le_of_mul_le_mul_right (hdet.trans hω) hppos

end ErrorBound

section Asymptotic

/-- The colour-depth parameter `d = 2 C` used for length `T ≤ C n`. -/
def qfDepth (C : ℕ) : ℕ := 2 * C

/-- The block-length divisor `K = 2 g 4^(d+3) (d + 1)`: blocks have length `ℓ = ⌊n / K⌋`. -/
def qfBlkConst (C g : ℕ) : ℕ := 2 * g * 4 ^ (qfDepth C + 3) * (qfDepth C + 1)

/-- An upper bound `2 C K + 1` on the number of blocks. -/
def qfBlocks (C g : ℕ) : ℕ := 2 * C * qfBlkConst C g + 1

/-- The field-size exponent: the theorems need `p ≥ 2 ^ qfFieldExp C g`. -/
def qfFieldExp (C g : ℕ) : ℕ := 2 ^ (qfDepth C + 4) * (qfBlocks C g + 4)

/-- The input-length threshold. -/
def qfLenThreshold (C g : ℕ) : ℕ := qfBlkConst C g + 6 * 2 ^ (qfDepth C + 3) + 3 * g + 1

/-- The exponent inequality behind the choice of `qfFieldExp`. -/
theorem exp_ineq (a B n m g : ℕ) (hB : 1 ≤ B) (hn : 6 * B + 3 * g + 1 ≤ n)
    (hm : n < (m + 1) * B) : 2 ≤ m ∧ 3 * g + n * (a + 3) ≤ 2 * B * (a + 4) * (m - 2) := by
  have hm2 : 2 ≤ m := by
    by_contra h
    push Not at h
    have : (m + 1) * B ≤ 2 * B := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨hm2, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega]
  have h : n + 1 ≤ k * B + 3 * B := by nlinarith
  have h1 : 2 * (a + 4) * (n + 1) ≤ 2 * (a + 4) * (k * B + 3 * B) := Nat.mul_le_mul_left _ h
  have h2 : a * (6 * B + 3 * g + 1) ≤ a * n := Nat.mul_le_mul_left _ hn
  nlinarith

/-- **Parameter bookkeeping.** With `d = 2C`, `K = qfBlkConst C g`, `ℓ = ⌊n / K⌋`,
`r = ⌊T / ℓ⌋ + 1` and `m = ⌊n / 2^(d+3)⌋`, all side conditions of the error bound hold. -/
theorem qf_params (C g n T : ℕ) (hg : 2 ≤ g) (hn : qfLenThreshold C g ≤ n) (hT : T ≤ C * n) :
    0 < n / qfBlkConst C g ∧
    T ≤ (T / (n / qfBlkConst C g) + 1) * (n / qfBlkConst C g) ∧
    2 * ((T / (n / qfBlkConst C g) + 1) * (n / qfBlkConst C g)) ≤ (qfDepth C + 1) * n ∧
    T / (n / qfBlkConst C g) + 1 ≤ qfBlocks C g ∧
    g * (4 ^ (qfDepth C + 3) * (qfDepth C * (n / qfBlkConst C g) + 1)) ≤ n ∧
    2 ≤ n / 2 ^ (qfDepth C + 3) ∧
    3 * g + n * (qfBlocks C g + 1) + 2 * n ≤
      qfFieldExp C g * (n / 2 ^ (qfDepth C + 3) - 2) := by
  have hthr : qfLenThreshold C g = qfBlkConst C g + 6 * 2 ^ (qfDepth C + 3) + 3 * g + 1 := rfl
  have hKdef : qfBlkConst C g = 2 * g * 4 ^ (qfDepth C + 3) * (qfDepth C + 1) := rfl
  have hRdef : qfBlocks C g = 2 * C * qfBlkConst C g + 1 := rfl
  have hGdef : qfFieldExp C g = 2 * 2 ^ (qfDepth C + 3) * (qfBlocks C g + 4) := by
    simp only [qfFieldExp, pow_succ]
    ring
  have hd : qfDepth C = 2 * C := rfl
  have hB1 : 1 ≤ 2 ^ (qfDepth C + 3) := Nat.one_le_two_pow
  have hQ1 : 1 ≤ 4 ^ (qfDepth C + 3) := Nat.one_le_pow _ _ (by norm_num)
  have hK0 : 0 < qfBlkConst C g := by rw [hKdef]; positivity
  have hB0 : 0 < 2 ^ (qfDepth C + 3) := by positivity
  have hℓK : n / qfBlkConst C g * qfBlkConst C g ≤ n := Nat.div_mul_le_self n _
  have hnlt : n < n / qfBlkConst C g * qfBlkConst C g + qfBlkConst C g := Nat.lt_div_mul_add hK0
  have hmB : n / 2 ^ (qfDepth C + 3) * 2 ^ (qfDepth C + 3) ≤ n := Nat.div_mul_le_self n _
  have hmlt : n < (n / 2 ^ (qfDepth C + 3) + 1) * 2 ^ (qfDepth C + 3) := by
    have := Nat.lt_div_mul_add (a := n) hB0
    linarith
  generalize n / 2 ^ (qfDepth C + 3) = m at *
  generalize 2 ^ (qfDepth C + 3) = B at *
  generalize 4 ^ (qfDepth C + 3) = Q at *
  generalize qfFieldExp C g = G at *
  generalize qfLenThreshold C g = N at *
  generalize qfDepth C = d at *
  subst hd hthr hGdef
  generalize hl : n / qfBlkConst C g = ℓ at *
  generalize qfBlkConst C g = K at *
  have hK2 : 2 ≤ K := by
    rw [hKdef]
    have h1 : 1 ≤ g := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) h1) hQ1)
      (show 1 ≤ 2 * C + 1 by omega)
    simpa using this
  have hℓ : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · rw [h, zero_mul, zero_add] at hnlt
      omega
    · exact h
  have hTℓ : T / ℓ * ℓ ≤ T := Nat.div_mul_le_self T ℓ
  have hTlt : T < T / ℓ * ℓ + ℓ := Nat.lt_div_mul_add hℓ
  generalize T / ℓ = q at *
  have hKℓ : K ≤ ℓ * K := Nat.le_mul_of_pos_left K hℓ
  have hn2 : n ≤ 2 * (ℓ * K) := by omega
  have h2ℓ : 2 * ℓ ≤ n := by
    have : 2 * ℓ ≤ ℓ * K := by nlinarith
    omega
  refine ⟨hℓ, ?_, ?_, ?_, ?_, ?_⟩
  · have : (q + 1) * ℓ = q * ℓ + ℓ := by ring
    omega
  · have e1 : (q + 1) * ℓ = q * ℓ + ℓ := by ring
    have e2 : (2 * C + 1) * n = 2 * (C * n) + n := by ring
    omega
  · rw [hRdef]
    have hqℓ : q * ℓ ≤ (2 * C * K) * ℓ := by
      have h3 : C * n ≤ C * (2 * (ℓ * K)) := Nat.mul_le_mul_left C hn2
      have e : C * (2 * (ℓ * K)) = (2 * C * K) * ℓ := by ring
      omega
    have := Nat.le_of_mul_le_mul_right hqℓ hℓ
    omega
  · have h3 : 2 * (g * (Q * (2 * C * ℓ + 1))) ≤ ℓ * K + K := by
      rw [hKdef]
      nlinarith [Nat.zero_le (g * Q * ℓ), Nat.zero_le (g * Q * C)]
    omega
  · obtain ⟨hm2, hexp⟩ := exp_ineq (qfBlocks C g) B n m g hB1 (by omega) hmlt
    refine ⟨hm2, ?_⟩
    have : n * (qfBlocks C g + 1) + 2 * n = n * (qfBlocks C g + 3) := by ring
    linarith

/-- **Explicit randomized trade-off.** Let `g ≥ 2`, `n ≥ qfLenThreshold C g`, `2 n < p` and
`p ≥ 2 ^ qfFieldExp C g`. Every randomized `p`-ary program with at most `2 ^ Sp` states,
`Sp ≤ n`, and length `T ≤ C n` has error at least
`(min(|S|/p, 1 - |S|/p) - |S|/(g p)) (1 - 2/g)` on some input, for every target set `S`. -/
theorem bssv03_rand_err_lb_asymptotic {St Ω : Type*} [Fintype St] [DecidableEq St] [Fintype Ω]
    (C g : ℕ) (hg : 2 ≤ g) (hn : qfLenThreshold C g ≤ n) (hp : 2 * n < p)
    (hpG : 2 ^ qfFieldExp C g ≤ p) {Sp : ℕ} (hW : Fintype.card St ≤ 2 ^ Sp) (hSp : Sp ≤ n)
    (R : RandQBP n (ZMod p) St Ω) {T : ℕ} (hT : T ≤ C * n) (S : Finset (ZMod p))
    (hκ : 0 ≤ min ((S.card : ℝ) / p) (1 - S.card / p) - S.card / (g * p)) {ε : ℝ}
    (herr : ∀ x, R.errProb T (QFset n p S) x ≤ ε) :
    (min ((S.card : ℝ) / p) (1 - S.card / p) - S.card / (g * p)) * (1 - 2 / g) ≤ ε := by
  classical
  obtain ⟨hℓ, hTr, h2, hrb, hηnat, hm2, hexp⟩ := qf_params C g n T hg hn hT
  have hn0 : 0 < n := by
    have : 1 ≤ qfLenThreshold C g := by simp only [qfLenThreshold]; omega
    omega
  set d := qfDepth C with hd
  set ℓ := n / qfBlkConst C g with hℓdef
  set r := T / ℓ + 1 with hrdef
  set m := n / 2 ^ (d + 3) with hmdef
  set W := Fintype.card St with hWdef
  have hm : m * 2 ^ (d + 3) ≤ n := Nat.div_mul_le_self n _
  -- the state set is nonempty
  have hΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := R.weight_sum
    rw [univ_eq_empty, sum_empty] at this
    norm_num at this
  obtain ⟨ω0⟩ := hΩ
  have hW1 : 1 ≤ W := Fintype.card_pos_iff.mpr ⟨(R.prog ω0).start⟩
  -- real parameters
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hgpos : (0 : ℝ) < g := by linarith
  have hppos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set τ : ℝ := 1 / (g * (W : ℝ) ^ (r + 1) * 4 ^ n) with hτdef
  have hWpos : (0 : ℝ) < (W : ℝ) ^ (r + 1) := by
    have : (0 : ℝ) < W := by exact_mod_cast hW1
    positivity
  have hτ : 0 < τ := by positivity
  have hWτ : (W : ℝ) ^ (r + 1) * 4 ^ n * τ = 1 / g := by
    rw [hτdef]
    field_simp
  -- the coverage loss is at most `1/g`
  have hη : (4 : ℝ) ^ (d + 3) * (d * ℓ + 1) / n ≤ 1 / g := by
    rw [div_le_div_iff₀ hnR hgpos]
    have : ((g * (4 ^ (d + 3) * (d * ℓ + 1)) : ℕ) : ℝ) ≤ n := by exact_mod_cast hηnat
    push_cast at this
    linarith
  -- the bias parameter is at most `1/(g p)`
  have hδ : biasPar p m τ ≤ 1 / (g * p) := by
    have hnat : g ^ 3 * p ^ 2 * W ^ (r + 1) * 4 ^ n ≤ p ^ m := by
      have hg3 : g ^ 3 ≤ 2 ^ (3 * g) := by
        rw [pow_mul']
        exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 3
      have hWr : W ^ (r + 1) ≤ 2 ^ (n * (qfBlocks C g + 1)) := by
        calc W ^ (r + 1) ≤ (2 ^ Sp) ^ (r + 1) := Nat.pow_le_pow_left hW _
          _ = 2 ^ (Sp * (r + 1)) := by rw [← pow_mul]
          _ ≤ 2 ^ (n * (qfBlocks C g + 1)) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hSp (by omega))
      have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
      have hpm : p ^ 2 * 2 ^ (qfFieldExp C g * (m - 2)) ≤ p ^ m := by
        have : p ^ m = p ^ 2 * p ^ (m - 2) := by rw [← pow_add]; congr 1; omega
        rw [this, pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpG _)
      calc g ^ 3 * p ^ 2 * W ^ (r + 1) * 4 ^ n
          ≤ 2 ^ (3 * g) * p ^ 2 * 2 ^ (n * (qfBlocks C g + 1)) * 2 ^ (2 * n) := by
            rw [h4]
            gcongr
        _ = p ^ 2 * 2 ^ (3 * g + n * (qfBlocks C g + 1) + 2 * n) := by
            rw [pow_add, pow_add]
            ring
        _ ≤ p ^ 2 * 2 ^ (qfFieldExp C g * (m - 2)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)
        _ ≤ p ^ m := hpm
    have hreal : (g : ℝ) ^ 3 * (p : ℝ) ^ 2 * (W : ℝ) ^ (r + 1) * 4 ^ n ≤ (p : ℝ) ^ m := by
      exact_mod_cast hnat
    rw [biasPar, show 1 / ((g : ℝ) * p) = Real.sqrt ((1 / (g * p)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    have key : ((g : ℝ) * p) ^ 2 ≤ τ * (p : ℝ) ^ m := by
      rw [hτdef, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have : ((g : ℝ) * p) ^ 2 * (g * (W : ℝ) ^ (r + 1) * 4 ^ n) =
          (g : ℝ) ^ 3 * (p : ℝ) ^ 2 * (W : ℝ) ^ (r + 1) * 4 ^ n := by ring
      linarith
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) key
  -- assemble
  have hS0 : (0 : ℝ) ≤ S.card := by positivity
  have hκ' : min ((S.card : ℝ) / p) (1 - S.card / p) - S.card / (g * p) ≤
      min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * biasPar p m τ := by
    have : (S.card : ℝ) * biasPar p m τ ≤ S.card / (g * p) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hδ hS0
    linarith
  have herr' : ∀ x, (R.pad T).errProb (r * ℓ) (QFset n p S) x ≤ ε := fun x => by
    rw [RandQBP.errProb_pad R hTr]
    exact herr x
  have hp2 : 2 < p := by omega
  have hmain := bssv03_rand_err_lb hp hp2 (R.pad T) hℓ hn0 h2 hm hτ S (hκ.trans hκ') herr'
  have hc : 1 - 2 / (g : ℝ) ≤
      1 - 4 ^ (d + 3) * (d * ℓ + 1) / n - (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ := by
    rw [← hWdef, hWτ]
    have : 2 / (g : ℝ) = 1 / g + 1 / g := by ring
    linarith
  have hc0 : 0 ≤ 1 - 2 / (g : ℝ) := by
    rw [sub_nonneg, div_le_one hgpos]
    exact hgR
  calc (min ((S.card : ℝ) / p) (1 - S.card / p) - S.card / (g * p)) * (1 - 2 / g)
      ≤ (min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * biasPar p m τ) * (1 - 2 / g) :=
        mul_le_mul_of_nonneg_right hκ' hc0
    _ ≤ (min ((S.card : ℝ) / p) (1 - S.card / p) - S.card * biasPar p m τ) *
        (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n - (Fintype.card St : ℝ) ^ (r + 1) * 4 ^ n * τ) :=
        mul_le_mul_of_nonneg_left hc (hκ.trans hκ')
    _ ≤ ε := hmain

/-- **BSSV03 main theorem (zero test of the quadratic form).** For every `C` there is `N` such
that for all `n ≥ N`, all primes `p > 2 n`, all space bounds `Sp ≤ n` and every randomized
`p`-ary branching program with at most `2 ^ Sp` states: if the program, run for `T` steps,
decides `QF n p` with error at most `1/(2p)` on every input, then `T > C n`. -/
theorem bssv03_quadratic_form_timespace_lb (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (p : ℕ) [Fact p.Prime], 2 * n < p →
      ∀ (St : Type) [Fintype St] [DecidableEq St] (Sp : ℕ), Fintype.card St ≤ 2 ^ Sp → Sp ≤ n →
      ∀ (Ω : Type) [Fintype Ω] (R : RandQBP n (ZMod p) St Ω) (T : ℕ),
        (∀ x, R.errProb T (QF n p) x ≤ 1 / (2 * p)) → C * n < T := by
  refine ⟨qfLenThreshold C 8 + 2 ^ qfFieldExp C 8, fun n hn p _ hp St _ _ Sp hW hSp Ω _ R T herr => ?_⟩
  by_contra hT
  push Not at hT
  have hpG : 2 ^ qfFieldExp C 8 ≤ p := by
    have := Nat.le_add_left (2 ^ qfFieldExp C 8) (qfLenThreshold C 8)
    linarith
  have hppos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hmin : min ((({0} : Finset (ZMod p)).card : ℝ) / p) (1 - ({0} : Finset (ZMod p)).card / p) =
      1 / p := by
    rw [card_singleton, Nat.cast_one, min_eq_left]
    rw [le_sub_iff_add_le, ← add_div, div_le_one hppos]
    linarith
  have herr' : ∀ x, R.errProb T (QFset n p {0}) x ≤ 1 / (2 * p) := by
    rw [QFset_zero_eq_QF]
    exact herr
  have hκ : 0 ≤ min ((({0} : Finset (ZMod p)).card : ℝ) / p)
      (1 - ({0} : Finset (ZMod p)).card / p) - ({0} : Finset (ZMod p)).card / ((8 : ℕ) * p) := by
    rw [hmin, card_singleton, Nat.cast_one]
    push_cast
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hppos]
    linarith
  have := bssv03_rand_err_lb_asymptotic C 8 (by norm_num) (le_trans (Nat.le_add_right _ _) hn) hp
    hpG hW hSp R hT {0} hκ
    herr'
  rw [hmin, card_singleton, Nat.cast_one] at this
  push_cast at this
  have key : (1 / (p : ℝ) - 1 / (8 * p)) * (1 - 2 / 8) = 21 / 32 * (1 / p) := by
    field_simp
    ring
  rw [key] at this
  have : 21 / 32 * (1 / (p : ℝ)) ≤ 1 / 2 * (1 / p) := by
    calc 21 / 32 * (1 / (p : ℝ)) ≤ 1 / (2 * p) := this
      _ = 1 / 2 * (1 / p) := by field_simp
  have hinv : 0 < 1 / (p : ℝ) := by positivity
  nlinarith

/-- **BSSV03 bounded-error version.** For every `C` there is `N` such that for all `n ≥ N`, all
primes `p > 2 n`, all space bounds `Sp ≤ n` and every randomized `p`-ary branching program with
at most `2 ^ Sp` states: if the program, run for `T` steps, decides the nearly balanced problem
`QFhalf n p` with two-sided error at most `1/3` on every input, then `T > C n`. -/
theorem bssv03_balanced_quadratic_form_timespace_lb (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (p : ℕ) [Fact p.Prime], 2 * n < p →
      ∀ (St : Type) [Fintype St] [DecidableEq St] (Sp : ℕ), Fintype.card St ≤ 2 ^ Sp → Sp ≤ n →
      ∀ (Ω : Type) [Fintype Ω] (R : RandQBP n (ZMod p) St Ω) (T : ℕ),
        (∀ x, R.errProb T (QFhalf n p) x ≤ 1 / 3) → C * n < T := by
  refine ⟨qfLenThreshold C 40 + 2 ^ qfFieldExp C 40 + 4,
    fun n hn p _ hp St _ _ Sp hW hSp Ω _ R T herr => ?_⟩
  by_contra hT
  push Not at hT
  have hpG : 2 ^ qfFieldExp C 40 ≤ p := by
    have := Nat.le_add_left (2 ^ qfFieldExp C 40) (qfLenThreshold C 40)
    linarith
  have h4 : 4 ≤ n := le_trans (Nat.le_add_left _ _) hn
  have hp5 : 5 ≤ p := by omega
  have hppos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set k := p / 2 with hk
  have hkp : k ≤ p := Nat.div_le_self p 2
  have hcard : (lowVals p k).card = k := card_lowVals hkp
  have h2k : 2 * k ≤ p := Nat.mul_div_le p 2
  have h2k' : p ≤ 2 * k + 1 := by omega
  have hkR : (2 : ℝ) * k ≤ p := by exact_mod_cast h2k
  have hkR' : (p : ℝ) ≤ 2 * k + 1 := by exact_mod_cast h2k'
  have hmin : min (((lowVals p k).card : ℝ) / p) (1 - (lowVals p k).card / p) = k / p := by
    rw [hcard, min_eq_left]
    rw [le_sub_iff_add_le, ← add_div, div_le_one hppos]
    linarith
  have hκ : 0 ≤ min (((lowVals p k).card : ℝ) / p) (1 - (lowVals p k).card / p) -
      (lowVals p k).card / ((40 : ℕ) * p) := by
    rw [hmin, hcard]
    push_cast
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hppos]
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have := bssv03_rand_err_lb_asymptotic C 40 (by norm_num)
    (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hn) hp hpG hW hSp R hT
    (lowVals p k) hκ herr
  rw [hmin, hcard] at this
  push_cast at this
  have key : ((k : ℝ) / p - k / (40 * p)) * (1 - 2 / 40) = 741 / 800 * (k / p) := by
    field_simp
    ring
  rw [key] at this
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  rw [div_eq_mul_one_div (k : ℝ) p] at this
  have hinv : 0 < 1 / (p : ℝ) := by positivity
  have : 741 / 800 * (k : ℝ) ≤ 1 / 3 * p := by
    have h := mul_le_mul_of_nonneg_right this hppos.le
    rw [show 741 / 800 * ((k : ℝ) * (1 / p)) * p = 741 / 800 * k by field_simp] at h
    linarith
  nlinarith

/-- **BSSV03 Theorem 2: an explicit problem in `P` that small-space randomized branching
programs cannot decide in linear time.** `QF` is evaluated by `qfEval` with exactly
`2 n² + 2 n` field operations, it is decided exactly by the length-`n` program `qfFullBP` with
`p^n` states (space `n log₂ p`), and yet for every `C`, randomized programs with space at most
`n` bits and error at most `1/(2p)` need length greater than `C n` for all large `n`. -/
theorem bssv03_explicit_in_p_vs_bp_lb :
    (∀ (n p : ℕ) [Fact p.Prime] (x : Fin n → ZMod p),
      QF n p x = decide ((qfEval (cauchyMat n p) x).1 = 0) ∧
      (qfEval (cauchyMat n p) x).2 = 2 * n * n + 2 * n) ∧
    (∀ (n p : ℕ) [Fact p.Prime] (hn : 0 < n) (x : Fin n → ZMod p),
      (qfFullBP (p := p) hn).eval n x = QF n p x ∧ Fintype.card (Fin n → ZMod p) = p ^ n) ∧
    (∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (p : ℕ) [Fact p.Prime], 2 * n < p →
      ∀ (St : Type) [Fintype St] [DecidableEq St] (Sp : ℕ), Fintype.card St ≤ 2 ^ Sp → Sp ≤ n →
      ∀ (Ω : Type) [Fintype Ω] (R : RandQBP n (ZMod p) St Ω) (T : ℕ),
        (∀ x, R.errProb T (QF n p) x ≤ 1 / (2 * p)) → C * n < T) :=
  ⟨fun _ _ _ x => ⟨QF_eq_qfEval x, qfEval_snd _ x⟩,
    fun _ _ _ hn x => ⟨qfFullBP_eval hn x, card_qfFullBP_states⟩,
    bssv03_quadratic_form_timespace_lb⟩

end Asymptotic


end PNP.BSSV03
