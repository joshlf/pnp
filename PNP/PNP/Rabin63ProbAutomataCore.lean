/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.DFA
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Finite Automata Core (Rabin 1963)

Concrete probabilistic finite automata (`PFA n Σ`) and their stochastic-matrix semantics,
following Michael O. Rabin, *"Probabilistic automata"*, *Information and Control* **6**(3):230–245
(September 1963), `doi:10.1016/s0019-9958(63)90290-0`:

1. **Stochastic vectors and row-stochastic matrices:** `IsStochasticVec` (membership in the
   probability simplex `Δ_{n-1}`), `IsRowStochastic`, closure under matrix multiplication
   (`stochastic_one`, `stochastic_mul`), and preservation of the simplex under right multiplication
   (`stochastic_vecMatMul`).
2. **Probabilistic finite automata (`PFA n Σ`):** initial distribution `init`, symbol-indexed
   row-stochastic transition matrices `trans`, accepting state subset `accept`, multi-symbol
   transition product `transWord`, state distribution `dist`, and acceptance probability
   `acceptProb` lying in `[0, 1]`.
3. **`L₁` contraction and exact total-variation coupling:** `l1Dist` metric axioms, `L₁`
   non-expansiveness under every row-stochastic transition (`l1Dist_vecMatMul_le`,
   `l1Dist_distFrom_le`), and the exact total-variation inequality
   `|A.acceptProb (u ++ v) - A.acceptProb (w ++ v)| ≤ (1 / 2) * l1Dist (A.dist u) (A.dist w)`.
4. **Cut-point languages, DFA embedding, and algebraic closure:** `cutPointLang`,
   `IsIsolatedCutPoint`, exact `{0, 1}`-stochastic embedding `dfaToPFA` showing every regular
   language has a `(1 / 2)`-isolated cut-point at `λ = 1 / 2`, and closure under complement
   (`complementPFA`, `1 - p`), convex combination (`convexCombPFA`, `t * p_A + (1 - t) * p_B`),
   and Kronecker product (`productPFA`, `p_A * p_B`).
-/

namespace PNP.Rabin63ProbAutomataCore

open scoped BigOperators

/-! ## Section 1: Stochastic Vectors and Row-Stochastic Matrices -/

/-- A vector `v : Fin n → ℝ` lies in the probability simplex `Δ_{n-1}` iff every entry is
nonnegative and the entries sum to `1`. -/
def IsStochasticVec {n : ℕ} (v : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1)

/-- A square matrix `M : Matrix (Fin n) (Fin n) ℝ` is row-stochastic iff every entry is
nonnegative and every row sums to `1`. -/
def IsRowStochastic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1)

/-- Row-vector times matrix multiplication `(v · M)_j = ∑_i v_i · M_{i,j}`. -/
def vecMatMul {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun j => ∑ i, v i * M i j

/-- Every entry of a stochastic vector is bounded above by `1`. -/
theorem IsStochasticVec.le_one {n : ℕ} {v : Fin n → ℝ} (hv : IsStochasticVec v) (i : Fin n) :
    v i ≤ 1 := by
  have hle : v i ≤ ∑ j, v j :=
    Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)
  linarith [hv.2]

/-- Any stochastic vector forces the ambient dimension `n` to be strictly positive. -/
theorem IsStochasticVec.dim_pos {n : ℕ} {v : Fin n → ℝ} (hv : IsStochasticVec v) : 0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn
  have h0 : (∑ i : Fin 0, v i) = 0 := by simp
  linarith [hv.2]

/-- The identity matrix `1 : Matrix (Fin n) (Fin n) ℝ` is row-stochastic. -/
theorem stochastic_one (n : ℕ) : IsRowStochastic (1 : Matrix (Fin n) (Fin n) ℝ) := by
  constructor
  · intro i j
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  · intro i
    simp [Matrix.one_apply]

/-- The product of two row-stochastic matrices is row-stochastic. -/
theorem stochastic_mul {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsRowStochastic M) (hN : IsRowStochastic N) :
    IsRowStochastic (M * N) := by
  constructor
  · intro i k
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hM.1 i j) (hN.1 j k)
  · intro i
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ k, M i j * N j k = ∑ j, M i j * ∑ k, N j k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      _ = ∑ j, M i j * 1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hN.2 j]
      _ = ∑ j, M i j := by simp
      _ = 1 := hM.2 i

/-- Right multiplication by a row-stochastic matrix preserves the probability simplex `Δ_{n-1}`. -/
theorem stochastic_vecMatMul {n : ℕ} {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hv : IsStochasticVec v) (hM : IsRowStochastic M) :
    IsStochasticVec (vecMatMul v M) := by
  constructor
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hv.1 i) (hM.1 i j)
  · simp only [vecMatMul]
    rw [Finset.sum_comm]
    calc
      ∑ i, ∑ j, v i * M i j = ∑ i, v i * ∑ j, M i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      _ = ∑ i, v i * 1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hM.2 i]
      _ = ∑ i, v i := by simp
      _ = 1 := hv.2

/-- Right multiplication by the identity matrix leaves any row vector unchanged. -/
theorem vecMatMul_one {n : ℕ} (v : Fin n → ℝ) :
    vecMatMul v (1 : Matrix (Fin n) (Fin n) ℝ) = v := by
  funext j
  simp [vecMatMul, Matrix.one_apply]

/-- Associativity of row-vector-by-matrix multiplication `(v · M) · N = v · (M * N)`. -/
theorem vecMatMul_assoc {n : ℕ} (v : Fin n → ℝ) (M N : Matrix (Fin n) (Fin n) ℝ) :
    vecMatMul (vecMatMul v M) N = vecMatMul v (M * N) := by
  funext k
  simp only [vecMatMul, Matrix.mul_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Linearity of `vecMatMul` in its vector argument for vector differences. -/
theorem vecMatMul_sub {n : ℕ} (u v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    vecMatMul u M j - vecMatMul v M j = ∑ i, (u i - v i) * M i j := by
  simp only [vecMatMul, ← Finset.sum_sub_distrib, ← sub_mul]

/-- The `i`-th standard basis vector `e_i : Fin n → ℝ` (`1` at `i`, `0` elsewhere). -/
def basisVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

/-- Every standard basis vector lies in the probability simplex `Δ_{n-1}`. -/
theorem basisVec_stoch {n : ℕ} (i : Fin n) : IsStochasticVec (basisVec i) := by
  constructor
  · intro j
    by_cases h : j = i <;> simp [basisVec, h]
  · simp [basisVec]

/-! ## Section 2: Concrete Probabilistic Finite Automata (`PFA n Σ`) -/

/-- A probabilistic finite automaton over `n` states (`Fin n`) and input alphabet `Σ`,
specified by an initial probability distribution, symbol-indexed row-stochastic transition
matrices, and a subset of accepting states. -/
structure PFA (n : ℕ) (α : Type) where
  -- Initial probability distribution over states `Fin n`.
  init : Fin n → ℝ
  -- Proof that `init` lies in the probability simplex `Δ_{n-1}`.
  init_stoch : IsStochasticVec init
  -- Symbol-indexed transition matrices `M(a)`.
  trans : α → Matrix (Fin n) (Fin n) ℝ
  -- Proof that every transition matrix `M(a)` is row-stochastic.
  trans_stoch : ∀ a, IsRowStochastic (trans a)
  -- Set of accepting states `F ⊆ Fin n`.
  accept : Finset (Fin n)

namespace PFA

variable {n : ℕ} {α : Type}

/-- Every `PFA` has at least one state (`0 < n`), forced by its initial distribution summing to `1`. -/
theorem states_pos (A : PFA n α) : 0 < n :=
  A.init_stoch.dim_pos

/-- Multi-symbol transition matrix `M(w) = M(a₁) · … · M(a_k)` (with `M([]) = I`). -/
def transWord (A : PFA n α) : List α → Matrix (Fin n) (Fin n) ℝ
  | [] => 1
  | a :: w => A.trans a * A.transWord w

/-- `transWord` on the empty word is the identity matrix. -/
@[simp] theorem transWord_nil (A : PFA n α) : A.transWord [] = 1 := rfl

/-- `transWord` on a cons cell splits off the leading transition matrix. -/
@[simp] theorem transWord_cons (A : PFA n α) (a : α) (w : List α) :
    A.transWord (a :: w) = A.trans a * A.transWord w := rfl

/-- Every multi-symbol transition matrix `A.transWord w` is row-stochastic. -/
theorem transWord_stoch (A : PFA n α) (w : List α) : IsRowStochastic (A.transWord w) := by
  induction w with
  | nil => exact stochastic_one n
  | cons a w ih => exact stochastic_mul (A.trans_stoch a) ih

/-- Multi-symbol transition matrices form a monoid homomorphism from `(List α, ++)` to matrix
multiplication: `M(u ++ v) = M(u) * M(v)`. -/
theorem transWord_append (A : PFA n α) (u v : List α) :
    A.transWord (u ++ v) = A.transWord u * A.transWord v := by
  induction u with
  | nil => simp [transWord]
  | cons a u ih =>
      simp only [List.cons_append, transWord_cons, ih, Matrix.mul_assoc]

/-- State distribution obtained by running `A` from an arbitrary initial vector `v` on word `w`. -/
def distFrom (A : PFA n α) : (Fin n → ℝ) → List α → (Fin n → ℝ)
  | v, [] => v
  | v, a :: w => A.distFrom (vecMatMul v (A.trans a)) w

/-- `distFrom` on the empty word returns the starting vector unchanged. -/
@[simp] theorem distFrom_nil (A : PFA n α) (v : Fin n → ℝ) : A.distFrom v [] = v := rfl

/-- `distFrom` on a cons cell advances the vector by `A.trans a` and recurses. -/
@[simp] theorem distFrom_cons (A : PFA n α) (v : Fin n → ℝ) (a : α) (w : List α) :
    A.distFrom v (a :: w) = A.distFrom (vecMatMul v (A.trans a)) w := rfl

/-- `distFrom` equals a single right multiplication by `A.transWord w`. -/
theorem distFrom_eq_vecMatMul (A : PFA n α) (v : Fin n → ℝ) (w : List α) :
    A.distFrom v w = vecMatMul v (A.transWord w) := by
  induction w generalizing v with
  | nil => simp [vecMatMul_one]
  | cons a w ih =>
      rw [distFrom_cons, ih, transWord_cons, vecMatMul_assoc]

/-- `distFrom` decomposes across word concatenation `u ++ v`. -/
theorem distFrom_append (A : PFA n α) (v : Fin n → ℝ) (u w : List α) :
    A.distFrom v (u ++ w) = A.distFrom (A.distFrom v u) w := by
  rw [distFrom_eq_vecMatMul, distFrom_eq_vecMatMul, distFrom_eq_vecMatMul,
    transWord_append, vecMatMul_assoc]

/-- State distribution `π₀ · M(w)` reached by `A` from its initial distribution on word `w`. -/
def dist (A : PFA n α) (w : List α) : Fin n → ℝ :=
  A.distFrom A.init w

/-- `dist` on the empty word is the initial distribution `A.init`. -/
@[simp] theorem dist_nil (A : PFA n α) : A.dist [] = A.init := rfl

/-- `dist` on `u ++ v` continues from `A.dist u` along `v`. -/
theorem dist_append (A : PFA n α) (u v : List α) :
    A.dist (u ++ v) = A.distFrom (A.dist u) v :=
  A.distFrom_append A.init u v

/-- `dist` on `w ++ [a]` performs one right multiplication by `A.trans a`. -/
theorem dist_append_singleton (A : PFA n α) (w : List α) (a : α) :
    A.dist (w ++ [a]) = vecMatMul (A.dist w) (A.trans a) := by
  rw [dist_append, distFrom_cons, distFrom_nil]

/-- `dist` equals `vecMatMul A.init (A.transWord w)`. -/
theorem dist_eq_vecMatMul (A : PFA n α) (w : List α) :
    A.dist w = vecMatMul A.init (A.transWord w) :=
  A.distFrom_eq_vecMatMul A.init w

/-- For every word `w`, the state distribution `A.dist w` lies in the probability simplex
`Δ_{n-1}`. -/
theorem dist_stoch (A : PFA n α) (w : List α) : IsStochasticVec (A.dist w) := by
  rw [dist_eq_vecMatMul]
  exact stochastic_vecMatMul A.init_stoch (A.transWord_stoch w)

/-- Characteristic vector `η_F : Fin n → ℝ` of the accepting state subset `A.accept`. -/
def acceptVec (A : PFA n α) : Fin n → ℝ :=
  fun i => if i ∈ A.accept then 1 else 0

/-- Acceptance probability `p_A(w) = ∑_{i ∈ F} dist(A, w)_i`. -/
def acceptProb (A : PFA n α) (w : List α) : ℝ :=
  ∑ i ∈ A.accept, A.dist w i

/-- Acceptance probability expressed as the inner product `∑_i dist(A, w)_i · η_F(i)`. -/
theorem acceptProb_eq_dot (A : PFA n α) (w : List α) :
    A.acceptProb w = ∑ i, A.dist w i * A.acceptVec i := by
  simp only [acceptProb, acceptVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- Every acceptance probability is nonnegative: `0 ≤ A.acceptProb w`. -/
theorem acceptProb_nonneg (A : PFA n α) (w : List α) : 0 ≤ A.acceptProb w :=
  Finset.sum_nonneg fun i _ => (A.dist_stoch w).1 i

/-- Every acceptance probability is at most `1`: `A.acceptProb w ≤ 1`. -/
theorem acceptProb_le_one (A : PFA n α) (w : List α) : A.acceptProb w ≤ 1 := by
  unfold acceptProb
  have hle : ∑ i ∈ A.accept, A.dist w i ≤ ∑ i ∈ Finset.univ, A.dist w i :=
    Finset.sum_le_univ_sum_of_nonneg fun i => (A.dist_stoch w).1 i
  linarith [(A.dist_stoch w).2]

/-- Every acceptance probability lies in `[0, 1]`. -/
theorem acceptProb_bounds (A : PFA n α) (w : List α) :
    0 ≤ A.acceptProb w ∧ A.acceptProb w ≤ 1 :=
  ⟨A.acceptProb_nonneg w, A.acceptProb_le_one w⟩

end PFA

/-! ## Section 3: `L₁` Distance, Stochastic Contraction, and Total-Variation Coupling -/

/-- The `L₁` distance `∑_i |u_i - v_i|` between two real vectors on `Fin n`. -/
def l1Dist {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i, |u i - v i|

/-- `l1Dist` is nonnegative. -/
theorem l1Dist_nonneg {n : ℕ} (u v : Fin n → ℝ) : 0 ≤ l1Dist u v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `l1Dist u u = 0`. -/
@[simp] theorem l1Dist_self {n : ℕ} (u : Fin n → ℝ) : l1Dist u u = 0 := by
  simp [l1Dist]

/-- `l1Dist` is symmetric. -/
theorem l1Dist_comm {n : ℕ} (u v : Fin n → ℝ) : l1Dist u v = l1Dist v u := by
  simp only [l1Dist]
  refine Finset.sum_congr rfl fun i _ => abs_sub_comm (u i) (v i)

/-- Triangle inequality for `l1Dist`. -/
theorem l1Dist_triangle {n : ℕ} (u v w : Fin n → ℝ) :
    l1Dist u w ≤ l1Dist u v + l1Dist v w := by
  simp only [l1Dist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (u i) (v i) (w i)

/-- `l1Dist u v = 0` iff `u = v`. -/
theorem l1Dist_eq_zero_iff {n : ℕ} (u v : Fin n → ℝ) : l1Dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), |u i - v i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (u i - v i))).mp h
    funext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (hzero i (Finset.mem_univ i)))
  · rintro rfl
    exact l1Dist_self u

/-- **Stochastic `L₁` Non-Expansiveness:** Right multiplication by any row-stochastic matrix `M`
cannot increase `L₁` distance: `‖u·M - v·M‖₁ ≤ ‖u - v‖₁`. -/
theorem l1Dist_vecMatMul_le {n : ℕ} (u v : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsRowStochastic M) :
    l1Dist (vecMatMul u M) (vecMatMul v M) ≤ l1Dist u v := by
  calc
    l1Dist (vecMatMul u M) (vecMatMul v M)
        = ∑ j, |∑ i, (u i - v i) * M i j| := by
          simp only [l1Dist, vecMatMul_sub]
    _ ≤ ∑ j, ∑ i, |(u i - v i) * M i j| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, ∑ i, |u i - v i| * M i j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hM.1 i j)]
    _ = ∑ i, ∑ j, |u i - v i| * M i j := Finset.sum_comm
    _ = ∑ i, |u i - v i| * ∑ j, M i j := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    _ = ∑ i, |u i - v i| * 1 := by
          refine Finset.sum_congr rfl fun i _ => by rw [hM.2 i]
    _ = l1Dist u v := by simp [l1Dist]

/-- Multi-step `L₁` non-expansiveness along any word `w` for any `PFA`. -/
theorem l1Dist_distFrom_le {n : ℕ} {α : Type} (A : PFA n α)
    (u v : Fin n → ℝ) (w : List α) :
    l1Dist (A.distFrom u w) (A.distFrom v w) ≤ l1Dist u v := by
  rw [A.distFrom_eq_vecMatMul, A.distFrom_eq_vecMatMul]
  exact l1Dist_vecMatMul_le u v (A.transWord_stoch w)

/-- **Exact Total-Variation Subset Bound:** For any two equal-sum vectors `u, v : Fin n → ℝ`
(in particular, any two distributions in `Δ_{n-1}`) and any event `S : Finset (Fin n)`,
`|∑_{i ∈ S} u_i - ∑_{i ∈ S} v_i| ≤ (1 / 2) · l1Dist u v`. -/
theorem abs_sum_sub_le_half_l1Dist {n : ℕ} {u v : Fin n → ℝ}
    (hsum : ∑ i, u i = ∑ i, v i) (S : Finset (Fin n)) :
    |∑ i ∈ S, u i - ∑ i ∈ S, v i| ≤ (1 / 2 : ℝ) * l1Dist u v := by
  have htotal : (∑ i ∈ S, (u i - v i)) + (∑ i ∈ Sᶜ, (u i - v i)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hsum, sub_self]
  have hneg : ∑ i ∈ Sᶜ, (u i - v i) = -(∑ i ∈ S, (u i - v i)) := by linarith
  have h1 : |∑ i ∈ S, (u i - v i)| ≤ ∑ i ∈ S, |u i - v i| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ i ∈ Sᶜ, (u i - v i)| ≤ ∑ i ∈ Sᶜ, |u i - v i| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [hneg, abs_neg] at h2
  have hsplit : (∑ i ∈ S, |u i - v i|) + (∑ i ∈ Sᶜ, |u i - v i|) = l1Dist u v :=
    Finset.sum_add_sum_compl S (fun i => |u i - v i|)
  have hrew : ∑ i ∈ S, u i - ∑ i ∈ S, v i = ∑ i ∈ S, (u i - v i) :=
    (Finset.sum_sub_distrib ..).symm
  rw [hrew]
  linarith

/-- **Total-Variation Suffix Coupling Bound:** For any `PFA` `A` and any prefixes `u, w` and
common suffix `v`,
`|A.acceptProb (u ++ v) - A.acceptProb (w ++ v)| ≤ (1 / 2) · l1Dist (A.dist u) (A.dist w)`. -/
theorem abs_acceptProb_append_sub_le {n : ℕ} {α : Type} (A : PFA n α)
    (u w v : List α) :
    |A.acceptProb (u ++ v) - A.acceptProb (w ++ v)| ≤
      (1 / 2 : ℝ) * l1Dist (A.dist u) (A.dist w) := by
  have hsum : ∑ i, A.dist (u ++ v) i = ∑ i, A.dist (w ++ v) i := by
    rw [(A.dist_stoch (u ++ v)).2, (A.dist_stoch (w ++ v)).2]
  have htv : |A.acceptProb (u ++ v) - A.acceptProb (w ++ v)| ≤
      (1 / 2 : ℝ) * l1Dist (A.dist (u ++ v)) (A.dist (w ++ v)) :=
    abs_sum_sub_le_half_l1Dist hsum A.accept
  have hcontr : l1Dist (A.dist (u ++ v)) (A.dist (w ++ v)) ≤ l1Dist (A.dist u) (A.dist w) := by
    rw [A.dist_append u v, A.dist_append w v]
    exact l1Dist_distFrom_le A (A.dist u) (A.dist w) v
  linarith

/-! ## Section 4: Cut-Point Languages, Isolation, and Deterministic Embedding -/

/-- The cut-point language `T(A, λ) = { w | p_A(w) > λ }` of a probabilistic automaton `A` at
threshold `λ ∈ ℝ` (Rabin 1963, Definition 5). -/
def cutPointLang {n : ℕ} {α : Type} (A : PFA n α) (lam : ℝ) : Language α :=
  { w : List α | lam < A.acceptProb w }

/-- Membership characterization of `cutPointLang A lam`. -/
@[simp] theorem mem_cutPointLang {n : ℕ} {α : Type} (A : PFA n α) (lam : ℝ) (w : List α) :
    w ∈ cutPointLang A lam ↔ lam < A.acceptProb w :=
  Iff.rfl

/-- A cut-point `λ` is `δ`-isolated for `A` (`δ > 0`) iff `|p_A(w) - λ| ≥ δ` for every word `w`
(Rabin 1963, Definition 6). -/
def IsIsolatedCutPoint {n : ℕ} {α : Type} (A : PFA n α) (lam δ : ℝ) : Prop :=
  0 < δ ∧ ∀ w : List α, δ ≤ |A.acceptProb w - lam|

/-- Embeds a `Mathlib.Computability.DFA α (Fin n)` as a `{0, 1}`-stochastic `PFA n α`. -/
noncomputable def dfaToPFA {n : ℕ} {α : Type} (D : DFA α (Fin n)) : PFA n α where
  init := basisVec D.start
  init_stoch := basisVec_stoch D.start
  trans := fun a i j => if j = D.step i a then 1 else 0
  trans_stoch := fun a => by
    constructor
    · intro i j
      by_cases h : j = D.step i a <;> simp [h]
    · intro i
      simp
  accept := by
    classical
    exact Finset.univ.filter (fun i => i ∈ D.accept)

/-- One step of `dfaToPFA D` maps the basis vector at state `q` to the basis vector at
`D.step q a`. -/
theorem dfaToPFA_vecMatMul_basis {n : ℕ} {α : Type} (D : DFA α (Fin n))
    (q : Fin n) (a : α) :
    vecMatMul (basisVec q) ((dfaToPFA D).trans a) = basisVec (D.step q a) := by
  funext j
  simp only [vecMatMul, basisVec, dfaToPFA, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Multi-step distribution of `dfaToPFA D` from `basisVec q` is the basis vector at
`D.evalFrom q w`. -/
theorem dfaToPFA_distFrom {n : ℕ} {α : Type} (D : DFA α (Fin n))
    (q : Fin n) (w : List α) :
    (dfaToPFA D).distFrom (basisVec q) w = basisVec (D.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      rw [PFA.distFrom_cons, dfaToPFA_vecMatMul_basis, DFA.evalFrom_cons]
      exact ih (D.step q a)

/-- The state distribution of `dfaToPFA D` on word `w` is the point mass at `D.eval w`. -/
theorem dfaToPFA_dist {n : ℕ} {α : Type} (D : DFA α (Fin n)) (w : List α) :
    (dfaToPFA D).dist w = basisVec (D.eval w) :=
  dfaToPFA_distFrom D D.start w

/-- `dfaToPFA D` accepts `w` with probability `1` if `w ∈ D.accepts` and `0` otherwise. -/
theorem dfaToPFA_acceptProb {n : ℕ} {α : Type} (D : DFA α (Fin n)) (w : List α) :
    (dfaToPFA D).acceptProb w = by
      classical exact if w ∈ D.accepts then 1 else 0 := by
  classical
  rw [PFA.acceptProb, dfaToPFA_dist]
  change ∑ i ∈ Finset.univ.filter (fun i => i ∈ D.accept), basisVec (D.eval w) i = _
  simp only [basisVec]
  rw [Finset.sum_ite_eq']
  have hmem : D.eval w ∈ Finset.univ.filter (fun i => i ∈ D.accept) ↔ w ∈ D.accepts := by
    simp [DFA.mem_accepts]
  by_cases h : w ∈ D.accepts
  · simp [hmem, h]
  · simp [hmem, h]

/-- For every threshold `λ ∈ [0, 1)`, `dfaToPFA D` recognizes the exact language `D.accepts`. -/
theorem dfaToPFA_cutPointLang {n : ℕ} {α : Type} (D : DFA α (Fin n))
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    cutPointLang (dfaToPFA D) lam = D.accepts := by
  classical
  ext w
  rw [mem_cutPointLang, dfaToPFA_acceptProb]
  by_cases h : w ∈ D.accepts
  · simp [h]; linarith
  · simp [h]; linarith

/-- Every deterministic automaton embeds as a `(1 / 2)`-isolated `PFA` at cut-point `λ = 1 / 2`. -/
theorem dfaToPFA_isolated_half {n : ℕ} {α : Type} (D : DFA α (Fin n)) :
    IsIsolatedCutPoint (dfaToPFA D) (1 / 2) (1 / 2) := by
  classical
  refine ⟨by norm_num, fun w => ?_⟩
  rw [dfaToPFA_acceptProb]
  by_cases h : w ∈ D.accepts
  · simp [h]; norm_num
  · simp [h]

/-- Transports a `DFA α Q` over any finite state type `Q` into a `DFA α (Fin (Fintype.card Q))`
preserving the recognized language verbatim. -/
noncomputable def reindexDFA {Q α : Type} [Fintype Q] (D : DFA α Q) :
    DFA α (Fin (Fintype.card Q)) :=
  let e := Fintype.equivFin Q
  { start := e D.start
    step := fun i a => e (D.step (e.symm i) a)
    accept := { i | e.symm i ∈ D.accept } }

/-- Multi-step evaluation of `reindexDFA D` commutes with `Fintype.equivFin Q`. -/
theorem reindexDFA_evalFrom {Q α : Type} [Fintype Q] (D : DFA α Q) (q : Q) (w : List α) :
    (reindexDFA D).evalFrom (Fintype.equivFin Q q) w = Fintype.equivFin Q (D.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
      change (reindexDFA D).evalFrom
        (Fintype.equivFin Q (D.step ((Fintype.equivFin Q).symm (Fintype.equivFin Q q)) a)) w = _
      rw [Equiv.symm_apply_apply]
      exact ih (D.step q a)

/-- `reindexDFA D` recognizes the exact same language as `D`. -/
theorem reindexDFA_accepts {Q α : Type} [Fintype Q] (D : DFA α Q) :
    (reindexDFA D).accepts = D.accepts := by
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
  change (Fintype.equivFin Q).symm
    ((reindexDFA D).evalFrom (Fintype.equivFin Q D.start) w) ∈ D.accept ↔ _
  rw [reindexDFA_evalFrom, Equiv.symm_apply_apply]

/-- Every regular language `L : Language α` is recognized by a `PFA` with `(1 / 2)`-isolated
cut-point `λ = 1 / 2` and state count equal to any recognizing DFA. -/
theorem regular_has_isolated_pfa {α : Type} {L : Language α} (hL : L.IsRegular) :
    ∃ (n : ℕ) (A : PFA n α),
      IsIsolatedCutPoint A (1 / 2) (1 / 2) ∧ cutPointLang A (1 / 2) = L := by
  obtain ⟨Q, hfin, D, hacc⟩ := hL
  let _ : Fintype Q := hfin
  refine ⟨Fintype.card Q, dfaToPFA (reindexDFA D), dfaToPFA_isolated_half (reindexDFA D), ?_⟩
  rw [dfaToPFA_cutPointLang (reindexDFA D) (by norm_num) (by norm_num), reindexDFA_accepts, hacc]

/-! ## Section 5: Closure Operations (Complement, Convex Combination, Product) -/

/-- Complement `PFA`: identical dynamics with complemented accepting state set `A.acceptᶜ`. -/
def complementPFA {n : ℕ} {α : Type} (A : PFA n α) : PFA n α where
  init := A.init
  init_stoch := A.init_stoch
  trans := A.trans
  trans_stoch := A.trans_stoch
  accept := A.acceptᶜ

private theorem complementPFA_dist {n : ℕ} {α : Type} (A : PFA n α) (w : List α) :
    (complementPFA A).dist w = A.dist w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [PFA.dist_append_singleton, A.dist_append_singleton, ih]
      rfl

/-- `complementPFA A` has acceptance probability `1 - A.acceptProb w` on every word `w`. -/
theorem complementPFA_acceptProb {n : ℕ} {α : Type} (A : PFA n α) (w : List α) :
    (complementPFA A).acceptProb w = 1 - A.acceptProb w := by
  have hsum : (∑ i ∈ A.accept, A.dist w i) + (∑ i ∈ A.acceptᶜ, A.dist w i) = 1 := by
    rw [Finset.sum_add_sum_compl, (A.dist_stoch w).2]
  change ∑ i ∈ A.acceptᶜ, (complementPFA A).dist w i = 1 - ∑ i ∈ A.accept, A.dist w i
  rw [complementPFA_dist]
  linarith

/-- Convex combination `PFA` over `Fin (m + n)` whose acceptance probability on every word `w`
is `t * A.acceptProb w + (1 - t) * B.acceptProb w`. -/
def convexCombPFA {m n : ℕ} {α : Type} (A : PFA m α) (B : PFA n α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : PFA (m + n) α where
  init := fun k =>
    match finSumFinEquiv.symm k with
    | Sum.inl i => t * A.init i
    | Sum.inr j => (1 - t) * B.init j
  init_stoch := by
    constructor
    · intro k
      dsimp only
      cases finSumFinEquiv.symm k with
      | inl i => exact mul_nonneg ht0 (A.init_stoch.1 i)
      | inr j => exact mul_nonneg (by linarith) (B.init_stoch.1 j)
    · rw [← finSumFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, ← Finset.mul_sum,
        A.init_stoch.2, B.init_stoch.2]
      ring
  trans := fun a k l =>
    match finSumFinEquiv.symm k, finSumFinEquiv.symm l with
    | Sum.inl i, Sum.inl i' => A.trans a i i'
    | Sum.inr j, Sum.inr j' => B.trans a j j'
    | _, _ => 0
  trans_stoch := fun a => by
    constructor
    · intro k l
      dsimp only
      cases finSumFinEquiv.symm k <;> cases finSumFinEquiv.symm l
      · exact (A.trans_stoch a).1 _ _
      · exact le_refl (0 : ℝ)
      · exact le_refl (0 : ℝ)
      · exact (B.trans_stoch a).1 _ _
    · intro k
      rw [← finSumFinEquiv.sum_comp]
      dsimp only
      cases finSumFinEquiv.symm k with
      | inl i =>
          simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Finset.sum_const_zero,
            add_zero]
          exact (A.trans_stoch a).2 i
      | inr j =>
          simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Finset.sum_const_zero,
            zero_add]
          exact (B.trans_stoch a).2 j
  accept :=
    A.accept.map ⟨fun i => finSumFinEquiv (Sum.inl i),
      finSumFinEquiv.injective.comp Sum.inl_injective⟩ ∪
    B.accept.map ⟨fun j => finSumFinEquiv (Sum.inr j),
      finSumFinEquiv.injective.comp Sum.inr_injective⟩

private theorem convexCombPFA_dist_aux {m n : ℕ} {α : Type} (A : PFA m α) (B : PFA n α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (w : List α) :
    ∀ k : Fin (m + n),
      (convexCombPFA A B t ht0 ht1).dist w k =
        match finSumFinEquiv.symm k with
        | Sum.inl i => t * A.dist w i
        | Sum.inr j => (1 - t) * B.dist w j := by
  induction w using List.reverseRecOn with
  | nil =>
      intro k
      rfl
  | append_singleton w a ih =>
      intro k
      rw [PFA.dist_append_singleton, A.dist_append_singleton, B.dist_append_singleton]
      simp only [vecMatMul]
      rw [← finSumFinEquiv.sum_comp]
      cases hk : finSumFinEquiv.symm k with
      | inl i' =>
          simp only [Fintype.sum_sum_type]
          have hL : ∀ i : Fin m,
              (convexCombPFA A B t ht0 ht1).dist w (finSumFinEquiv (Sum.inl i)) *
                (convexCombPFA A B t ht0 ht1).trans a (finSumFinEquiv (Sum.inl i)) k =
              t * (A.dist w i * A.trans a i i') := by
            intro i
            rw [ih (finSumFinEquiv (Sum.inl i))]
            simp [convexCombPFA, hk, mul_assoc]
          have hR : ∀ j : Fin n,
              (convexCombPFA A B t ht0 ht1).dist w (finSumFinEquiv (Sum.inr j)) *
                (convexCombPFA A B t ht0 ht1).trans a (finSumFinEquiv (Sum.inr j)) k = 0 := by
            intro j
            simp [convexCombPFA, hk]
          simp_rw [hL, hR, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
      | inr j' =>
          simp only [Fintype.sum_sum_type]
          have hL : ∀ i : Fin m,
              (convexCombPFA A B t ht0 ht1).dist w (finSumFinEquiv (Sum.inl i)) *
                (convexCombPFA A B t ht0 ht1).trans a (finSumFinEquiv (Sum.inl i)) k = 0 := by
            intro i
            simp [convexCombPFA, hk]
          have hR : ∀ j : Fin n,
              (convexCombPFA A B t ht0 ht1).dist w (finSumFinEquiv (Sum.inr j)) *
                (convexCombPFA A B t ht0 ht1).trans a (finSumFinEquiv (Sum.inr j)) k =
              (1 - t) * (B.dist w j * B.trans a j j') := by
            intro j
            rw [ih (finSumFinEquiv (Sum.inr j))]
            simp [convexCombPFA, hk, mul_assoc]
          simp_rw [hL, hR, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]

/-- Acceptance probability of `convexCombPFA A B t` equals `t * p_A(w) + (1 - t) * p_B(w)`. -/
theorem convexCombPFA_acceptProb {m n : ℕ} {α : Type} (A : PFA m α) (B : PFA n α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (w : List α) :
    (convexCombPFA A B t ht0 ht1).acceptProb w =
      t * A.acceptProb w + (1 - t) * B.acceptProb w := by
  let embL : Fin m ↪ Fin (m + n) :=
    ⟨fun i => finSumFinEquiv (Sum.inl i), finSumFinEquiv.injective.comp Sum.inl_injective⟩
  let embR : Fin n ↪ Fin (m + n) :=
    ⟨fun j => finSumFinEquiv (Sum.inr j), finSumFinEquiv.injective.comp Sum.inr_injective⟩
  have hdisj : Disjoint (A.accept.map embL) (B.accept.map embR) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_map, embL, embR, Function.Embedding.coeFn_mk] at hk1 hk2
    obtain ⟨i, _, rfl⟩ := hk1
    obtain ⟨j, _, hj⟩ := hk2
    have := finSumFinEquiv.injective hj
    cases this
  change ∑ k ∈ A.accept.map embL ∪ B.accept.map embR,
      (convexCombPFA A B t ht0 ht1).dist w k =
    t * ∑ i ∈ A.accept, A.dist w i + (1 - t) * ∑ j ∈ B.accept, B.dist w j
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  have h1 : ∑ i ∈ A.accept, (convexCombPFA A B t ht0 ht1).dist w (embL i) =
      t * ∑ i ∈ A.accept, A.dist w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [convexCombPFA_dist_aux]
    simp [embL]
  have h2 : ∑ j ∈ B.accept, (convexCombPFA A B t ht0 ht1).dist w (embR j) =
      (1 - t) * ∑ j ∈ B.accept, B.dist w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [convexCombPFA_dist_aux]
    simp [embR]
  rw [h1, h2]

/-- Kronecker product `PFA` over `Fin (m * n)` whose acceptance probability on every word `w`
is the exact product `A.acceptProb w * B.acceptProb w`. -/
def productPFA {m n : ℕ} {α : Type} (A : PFA m α) (B : PFA n α) : PFA (m * n) α where
  init := fun k =>
    let p := finProdFinEquiv.symm k
    A.init p.1 * B.init p.2
  init_stoch := by
    constructor
    · intro k
      exact mul_nonneg (A.init_stoch.1 _) (B.init_stoch.1 _)
    · rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, B.init_stoch.2, mul_one]
      exact A.init_stoch.2
  trans := fun a k l =>
    let p := finProdFinEquiv.symm k
    let q := finProdFinEquiv.symm l
    A.trans a p.1 q.1 * B.trans a p.2 q.2
  trans_stoch := fun a => by
    constructor
    · intro k l
      exact mul_nonneg ((A.trans_stoch a).1 _ _) ((B.trans_stoch a).1 _ _)
    · intro k
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (B.trans_stoch a).2, mul_one]
      exact (A.trans_stoch a).2 _
  accept := (A.accept ×ˢ B.accept).map finProdFinEquiv.toEmbedding

/-- The state distribution of `productPFA A B` factorizes as the tensor product of `A.dist w` and
`B.dist w`. -/
theorem productPFA_dist {m n : ℕ} {α : Type} (A : PFA m α) (B : PFA n α)
    (w : List α) (k : Fin (m * n)) :
    (productPFA A B).dist w k =
      A.dist w (finProdFinEquiv.symm k).1 * B.dist w (finProdFinEquiv.symm k).2 := by
  induction w using List.reverseRecOn generalizing k with
  | nil => rfl
  | append_singleton w a ih =>
      rw [PFA.dist_append_singleton, A.dist_append_singleton, B.dist_append_singleton]
      simp only [vecMatMul]
      rw [← finProdFinEquiv.sum_comp]
      simp only [Fintype.sum_prod_type]
      have hterm : ∀ (i : Fin m) (j : Fin n),
          (productPFA A B).dist w (finProdFinEquiv (i, j)) *
            (productPFA A B).trans a (finProdFinEquiv (i, j)) k =
          (A.dist w i * A.trans a i (finProdFinEquiv.symm k).1) *
            (B.dist w j * B.trans a j (finProdFinEquiv.symm k).2) := by
        intro i j
        rw [ih (finProdFinEquiv (i, j))]
        simp only [productPFA, Equiv.symm_apply_apply]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Acceptance probability of `productPFA A B` equals `A.acceptProb w * B.acceptProb w`. -/
theorem productPFA_acceptProb {m n : ℕ} {α : Type} (A : PFA m α) (B : PFA n α)
    (w : List α) :
    (productPFA A B).acceptProb w = A.acceptProb w * B.acceptProb w := by
  change ∑ k ∈ (A.accept ×ˢ B.accept).map finProdFinEquiv.toEmbedding,
      (productPFA A B).dist w k =
    (∑ i ∈ A.accept, A.dist w i) * (∑ j ∈ B.accept, B.dist w j)
  rw [Finset.sum_map]
  have hterm : ∀ p ∈ A.accept ×ˢ B.accept,
      (productPFA A B).dist w (finProdFinEquiv.toEmbedding p) = A.dist w p.1 * B.dist w p.2 := by
    intro p _
    simp only [Equiv.coe_toEmbedding]
    rw [productPFA_dist]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

end PNP.Rabin63ProbAutomataCore
