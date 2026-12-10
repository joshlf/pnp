/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Dvir09MultiplicityKakeyaCore
import PNP.GUV09ParvareshVardyCodeCore

/-!
# Ritt Differential Algebra, Separants, & Pure-`ℕ` Simplex Monomial Counting (`KT22` Module 1)

This module develops the discrete simplex monomial-counting foundation and the differential-algebra
Separant uniqueness theory of Itay Kalev and Amnon Ta-Shma, *"Unbalanced Expanders from Multiplicity
Codes"*, *APPROX/RANDOM 2022*, LIPIcs Vol. 245, Article 12, pp. 12:1–12:14,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2022.12`, with zero analytic or external black-boxes:

1. **Pure-`ℕ` Beged-Dov Discrete Simplex Monomial Count (`Lemma 4`, `Section 1`):**
   - Constructs the finite `w`-weighted exponent simplex `weightedSimplex w t` by explicit recursion
     on dimension `m` and proves exact weighted-degree membership (`mem_weightedSimplex_iff`).
   - Proves **both** the strict Beged-Dov lower bound (`beged_dov_simplex_lower_bound_strict`:
     `t ^ m < m! * (∏ i, w i) * |M_{w, t}|` for all `m ≥ 1` and `w_i ≥ 1`) and the Beged-Dov upper
     bound (`beged_dov_simplex_upper_bound`: `m! * (∏ i, w i) * |M_{w, t}| ≤ (t + ∑ i, w i) ^ m`,
     Aharon Gavriel Beged-Dov, *SIAM J. Appl. Math.* 22(1):106–108, 1972, `doi:10.1137/0122012`)
     purely by elementary `ℕ` telescoping induction with zero calculus or `MeasureTheory`.
2. **Iterated Univariate Derivatives & Taylor Reconstruction (`Section 2`):**
   - Defines falling factorials `fallingFact n k` (`= k! * C(n, k)`), iterated formal derivatives
     `iterDeriv k P`, exact coefficient extraction (`coeff_iterDeriv`), compatibility with
     1D Hasse derivatives (`iterDeriv_eval_zero_eq_factorial_mul_coeff`), and shifted-monomial
     evaluation (`eval_iterDeriv_X_sub_C_pow`).
   - Defines explicit Taylor reconstruction `taylorFromDerivs` and `taylorMsgPoly` (`MsgPoly F n`)
     and proves exact evaluation and uniqueness whenever `ringChar F = 0 ∨ n ≤ ringChar F`
     (automatic over prime `ZMod p` for `n ≤ p`).
3. **Differential Polynomials & Ritt Derivation (`Definition 9`, `Lemma 10`, `Claim 11`, `Section 3`):**
   - Represents `F[X, Y_0, Y_1, ...]` uniformly as `MvPolynomial DiffVar F` with finite variable
     horizon predicate `UsesVarsUpTo s Q` and weighted degrees `weightedDeg wt Q`.
   - Constructs the Ritt derivation `rittDeriv1` (`Definition 9`) via `MvPolynomial.mkDerivation`,
     proves equivalence with the partial-derivative sum `∂Q/∂X + ∑_{i=0}^N (∂Q/∂Y_i) Y_{i+1}`,
     establishes the exact jet chain rule `(Q ∘ df)^{(ℓ)} = Q^{(ℓ)} ∘ df` (`Lemma 10`), and proves
     linearity, Leibniz product rule, and iteration (`Claim 11`).
4. **Repaired `Claim 12` (`[KT22-E1]`), Separant (`Definition 13`, `Lemma 14`), & ODE Uniqueness
   (`Lemma 15`, `Section 4`):**
   - Repairs `Claim 12(1)` from `=` to `≤` (`weightedDeg_yTotal_rittDeriv_le`) and exhibits the
     explicit characteristic-`p` counterexample `Q = Y_0 ^ p` (`kt22_e1_claim12_equality_counterexample`)
     where `rittDeriv 1 Q = 0` drops `(0, 1, 1, ...)`-degree from `p` to `0`.
   - Proves `Claim 12(2)` (`weightedDeg_excessOrder_rittDeriv_le`), defines `separant s Q`
     (`Definition 13`) and explicit remainder `rittRem s ℓ Q`, proves the linear top-variable
     decomposition `Q^{(ℓ)} = S_Q * Y_{s + ℓ} + R_ℓ` (`Lemma 14`), and proves exact recursive jet
     and `MsgPoly F n` ODE uniqueness under non-vanishing Separant (`Lemma 15`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KT22RittDifferentialAlgebraCore

open scoped BigOperators
open PNP.GUV09ParvareshVardyCodeCore

/-! ## Section 1: Discrete Weighted Simplex & Pure-`ℕ` Beged-Dov Lemma 4 -/

section BegedDovSimplex

/-- Weighted degree `∑ i : Fin m, w i * e i` of an `m`-tuple of exponents `e : Fin m → Nat`. -/
def weightedTupleDeg {m : Nat} (w : Fin m → Nat) (e : Fin m → Nat) : Nat :=
  ∑ i : Fin m, w i * e i

/-- Splits `weightedTupleDeg` along `Fin.snoc` into prefix sum plus last coordinate contribution. -/
theorem weightedTupleDeg_snoc {m : Nat} (w : Fin (m + 1) → Nat) (e : Fin m → Nat) (lastExp : Nat) :
    weightedTupleDeg w (Fin.snoc e lastExp) =
      weightedTupleDeg (Fin.init w) e + w (Fin.last m) * lastExp := by
  unfold weightedTupleDeg
  rw [Fin.sum_univ_castSucc]
  simp [Fin.init, Fin.snoc_castSucc, Fin.snoc_last]

/-- Splits `weightedTupleDeg` of any `e : Fin (m + 1) → Nat` into `Fin.init e` and `e (Fin.last m)`. -/
theorem weightedTupleDeg_succ {m : Nat} (w : Fin (m + 1) → Nat) (e : Fin (m + 1) → Nat) :
    weightedTupleDeg w e =
      weightedTupleDeg (Fin.init w) (Fin.init e) + w (Fin.last m) * e (Fin.last m) := by
  conv_lhs => rw [← Fin.snoc_init_self e]
  exact weightedTupleDeg_snoc w (Fin.init e) (e (Fin.last m))

/-- Embedding `e ↦ Fin.snoc e j` appending last exponent `j` to an `m`-tuple. -/
def snocEmbedding {m : Nat} (j : Nat) : (Fin m → Nat) ↪ (Fin (m + 1) → Nat) where
  toFun e := Fin.snoc e j
  inj' e₁ e₂ h := by
    funext i
    have hi := congrFun h (Fin.castSucc i)
    simpa [Fin.snoc_castSucc] using hi

/-- Computable finite set `M_{w, t}` of exponent tuples `e : Fin m → Nat` with `w`-weighted degree
at most `t` (assuming positive weights `w i ≥ 1`), constructed recursively on dimension `m`. -/
def weightedSimplex : {m : Nat} → (Fin m → Nat) → Nat → Finset (Fin m → Nat)
  | 0, _, _ => {Fin.elim0}
  | m + 1, w, t =>
      (Finset.range (t / w (Fin.last m) + 1)).biUnion fun j =>
        (weightedSimplex (Fin.init w) (t - w (Fin.last m) * j)).map (snocEmbedding j)

/-- Exact membership characterization of `weightedSimplex w t` under positive weights `∀ i, 1 ≤ w i`:
`e ∈ weightedSimplex w t ↔ weightedTupleDeg w e ≤ t`. -/
theorem mem_weightedSimplex_iff {m : Nat} {w : Fin m → Nat} (hw : ∀ i : Fin m, 1 ≤ w i)
    (t : Nat) (e : Fin m → Nat) :
    e ∈ weightedSimplex w t ↔ weightedTupleDeg w e ≤ t := by
  induction m generalizing t with
  | zero =>
    have he : e = Fin.elim0 := by ext i; exact Fin.elim0 i
    subst he
    simp [weightedSimplex, weightedTupleDeg]
  | succ m ih =>
    simp only [weightedSimplex, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    have hw_init : ∀ i : Fin m, 1 ≤ Fin.init w i := fun i => hw (Fin.castSucc i)
    have hw_last : 0 < w (Fin.last m) := hw (Fin.last m)
    constructor
    · rintro ⟨j, hj_lt, e₀, he₀, rfl⟩
      have hj_le : j ≤ t / w (Fin.last m) := Nat.lt_succ_iff.mp hj_lt
      have hmul_le : w (Fin.last m) * j ≤ t := by
        calc
          w (Fin.last m) * j ≤ w (Fin.last m) * (t / w (Fin.last m)) :=
            Nat.mul_le_mul_left _ hj_le
          _ ≤ t := Nat.mul_div_le t (w (Fin.last m))
      have he₀_deg : weightedTupleDeg (Fin.init w) e₀ ≤ t - w (Fin.last m) * j :=
        (ih hw_init (t - w (Fin.last m) * j) e₀).mp he₀
      change weightedTupleDeg w (Fin.snoc e₀ j) ≤ t
      rw [weightedTupleDeg_snoc]
      omega
    · intro hdeg
      rw [weightedTupleDeg_succ] at hdeg
      refine ⟨e (Fin.last m), ?_, Fin.init e, ?_, Fin.snoc_init_self e⟩
      · have hmul_le : e (Fin.last m) * w (Fin.last m) ≤ t := by
          rw [mul_comm]
          omega
        have hdiv : e (Fin.last m) ≤ t / w (Fin.last m) :=
          (Nat.le_div_iff_mul_le hw_last).mpr hmul_le
        exact Nat.lt_succ_of_le hdiv
      · refine (ih hw_init (t - w (Fin.last m) * e (Fin.last m)) (Fin.init e)).mpr ?_
        omega

/-- Dimension-`0` weighted simplex has cardinality `1`. -/
@[simp] theorem card_weightedSimplex_zero (w : Fin 0 → Nat) (t : Nat) :
    (weightedSimplex w t).card = 1 := rfl

/-- Exact cardinality recurrence for `weightedSimplex` from dimension `m` to `m + 1`. -/
theorem card_weightedSimplex_succ {m : Nat} (w : Fin (m + 1) → Nat) (t : Nat) :
    (weightedSimplex w t).card =
      ∑ j ∈ Finset.range (t / w (Fin.last m) + 1),
        (weightedSimplex (Fin.init w) (t - w (Fin.last m) * j)).card := by
  change ((Finset.range (t / w (Fin.last m) + 1)).biUnion fun j =>
      (weightedSimplex (Fin.init w) (t - w (Fin.last m) * j)).map (snocEmbedding j)).card = _
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => Finset.card_map (snocEmbedding j)
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨e₂, _, heq⟩
    have hlast := congrFun heq (Fin.last m)
    change Fin.snoc (α := fun _ => Nat) e₂ j₂ (Fin.last m) =
      Fin.snoc (α := fun _ => Nat) e₁ j₁ (Fin.last m) at hlast
    simp only [Fin.snoc_last] at hlast
    exact hne hlast.symm

/-- Elementary `ℕ` power-difference upper bound: for `a ≤ b`,
`b ^ (m + 1) ≤ a ^ (m + 1) + (m + 1) * (b - a) * b ^ m`. -/
theorem pow_succ_le_add_mul_sub {a b : Nat} (hab : a ≤ b) (m : Nat) :
    b ^ (m + 1) ≤ a ^ (m + 1) + (m + 1) * (b - a) * b ^ m := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul, mul_one]
    omega
  | succ m ih =>
    have hpow_le : a ^ (m + 1) ≤ b ^ (m + 1) := Nat.pow_le_pow_left hab (m + 1)
    have hmul : b * b ^ (m + 1) ≤ b * (a ^ (m + 1) + (m + 1) * (b - a) * b ^ m) :=
      Nat.mul_le_mul_left b ih
    have hsplit : b * a ^ (m + 1) = a * a ^ (m + 1) + (b - a) * a ^ (m + 1) := by
      have hba : a + (b - a) = b := by omega
      calc
        b * a ^ (m + 1) = (a + (b - a)) * a ^ (m + 1) := by rw [hba]
        _ = a * a ^ (m + 1) + (b - a) * a ^ (m + 1) := add_mul a (b - a) (a ^ (m + 1))
    have hstep : (b - a) * a ^ (m + 1) ≤ (b - a) * b ^ (m + 1) :=
      Nat.mul_le_mul_left (b - a) hpow_le
    calc
      b ^ (m + 2) = b * b ^ (m + 1) := by rw [pow_succ']
      _ ≤ b * (a ^ (m + 1) + (m + 1) * (b - a) * b ^ m) := hmul
      _ = b * a ^ (m + 1) + (m + 1) * (b - a) * (b * b ^ m) := by ring
      _ = a * a ^ (m + 1) + (b - a) * a ^ (m + 1) + (m + 1) * (b - a) * b ^ (m + 1) := by
            rw [hsplit, ← pow_succ']
            ring
      _ ≤ a * a ^ (m + 1) + (b - a) * b ^ (m + 1) + (m + 1) * (b - a) * b ^ (m + 1) := by omega
      _ = a ^ (m + 2) + (m + 2) * (b - a) * b ^ (m + 1) := by
            rw [← pow_succ']
            ring

/-- Elementary `ℕ` power-difference lower bound: for all `a, d, m : Nat`,
`a ^ (m + 1) + (m + 1) * d * a ^ m ≤ (a + d) ^ (m + 1)`. -/
theorem add_mul_pow_le_pow_succ (a d m : Nat) :
    a ^ (m + 1) + (m + 1) * d * a ^ m ≤ (a + d) ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul, mul_one]
    omega
  | succ m ih =>
    have hpow_le : a ^ (m + 1) ≤ (a + d) ^ (m + 1) :=
      Nat.pow_le_pow_left (Nat.le_add_right a d) (m + 1)
    calc
      a ^ (m + 2) + (m + 2) * d * a ^ (m + 1)
          = a * (a ^ (m + 1) + (m + 1) * d * a ^ m) + d * a ^ (m + 1) := by
            simp only [pow_succ']
            ring
      _ ≤ a * (a + d) ^ (m + 1) + d * (a + d) ^ (m + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left a ih) (Nat.mul_le_mul_left d hpow_le)
      _ = (a + d) ^ (m + 2) := by
            rw [← add_mul, ← pow_succ']

-- Telescoping discrete-step sum for the Beged-Dov lower bound: for any `q, r, d, m : Nat`,
-- `(d * q + r) ^ (m + 1) ≤ r ^ (m + 1) + ∑ j ∈ range q, (m + 1) * d * (d * (q - j) + r) ^ m`.
private theorem telescope_pow_lower (q r d m : Nat) :
    (d * q + r) ^ (m + 1) ≤
      r ^ (m + 1) + ∑ j ∈ Finset.range q, (m + 1) * d * (d * (q - j) + r) ^ m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hab : d * q + r ≤ d * (q + 1) + r := by
      rw [mul_add, mul_one]
      omega
    have hstep := pow_succ_le_add_mul_sub
      (a := d * q + r) (b := d * (q + 1) + r) hab m
    have hsub : (d * (q + 1) + r) - (d * q + r) = d := by
      rw [mul_add, mul_one]
      omega
    rw [hsub] at hstep
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    linarith [ih, hstep]

-- Telescoping discrete-step sum for the Beged-Dov upper bound: for any `q, r, d, s, m : Nat`,
-- `∑ j ∈ range (q + 1), (m + 1) * d * (d * (q - j) + r + s) ^ m ≤ (d * (q + 1) + r + s) ^ (m + 1)`.
private theorem telescope_pow_upper (q r d s m : Nat) :
    ∑ j ∈ Finset.range (q + 1), (m + 1) * d * (d * (q - j) + r + s) ^ m ≤
      (d * (q + 1) + r + s) ^ (m + 1) := by
  induction q with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, mul_zero, zero_add, mul_one]
    have h := add_mul_pow_le_pow_succ (r + s) d m
    have heq : r + s + d = d + r + s := by omega
    rw [heq] at h
    exact le_trans (Nat.le_add_left _ _) h
  | succ q ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hstep := add_mul_pow_le_pow_succ (d * (q + 1) + r + s) d m
    have heq : d * (q + 1) + r + s + d = d * (q + 1 + 1) + r + s := by ring
    rw [heq] at hstep
    linarith [ih, hstep]

/-- **Beged-Dov Discrete Simplex Monomial Lower Bound (`KT22 Lemma 4`, Strict Pure-`ℕ` Form):**
For every dimension `m ≥ 1`, positive weights `w : Fin m → Nat` (`∀ i, 1 ≤ w i`), and degree
budget `t : Nat`,
`t ^ m < m.factorial * (∏ i : Fin m, w i) * (weightedSimplex w t).card`.
Proved completely in elementary `ℕ` arithmetic without calculus or `MeasureTheory`. -/
theorem beged_dov_simplex_lower_bound_strict {m : Nat} (hm : 1 ≤ m)
    {w : Fin m → Nat} (hw : ∀ i : Fin m, 1 ≤ w i) (t : Nat) :
    t ^ m < m.factorial * (∏ i : Fin m, w i) * (weightedSimplex w t).card := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [card_weightedSimplex_succ, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      simp only [zero_add, Nat.factorial_one, one_mul, Fin.last_zero, pow_one,
        card_weightedSimplex_zero, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hd : 0 < w 0 := hw 0
      have hdiv := Nat.div_add_mod t (w 0)
      have hmod := Nat.mod_lt t hd
      rw [mul_add, mul_one]
      omega
    | succ m' =>
      let k := m' + 1
      have hk : 1 ≤ k := by omega
      have hw_init : ∀ i : Fin k, 1 ≤ Fin.init w i := fun i => hw (Fin.castSucc i)
      let d := w (Fin.last k)
      have hd : 1 ≤ d := hw (Fin.last k)
      let q := t / d
      let r := t % d
      have ht_eq : d * q + r = t := Nat.div_add_mod t d
      have hr_lt : r < d := Nat.mod_lt t (by omega)
      have hsub_eq : ∀ j ≤ q, t - d * j = d * (q - j) + r := by
        intro j hj
        have hmul : d * (q - j) = d * q - d * j := Nat.mul_sub_left_distrib d q j
        have hle : d * j ≤ d * q := Nat.mul_le_mul_left d hj
        omega
      have htele := telescope_pow_lower q r d k
      rw [ht_eq] at htele
      have hr_term : r ^ (k + 1) ≤ (k + 1) * d * r ^ k := by
        calc
          r ^ (k + 1) = r * r ^ k := by rw [pow_succ']
          _ ≤ d * r ^ k := Nat.mul_le_mul_right (r ^ k) (le_of_lt hr_lt)
          _ ≤ (k + 1) * d * r ^ k := by
                have h1 : 1 * (d * r ^ k) ≤ (k + 1) * (d * r ^ k) :=
                  Nat.mul_le_mul_right _ (by omega)
                simpa [mul_assoc] using h1
      have hsum_pow :
          t ^ (k + 1) ≤ ∑ j ∈ Finset.range (q + 1), (k + 1) * d * (t - d * j) ^ k := by
        rw [Finset.sum_range_succ]
        have hlast : t - d * q = r := by
          rw [hsub_eq q (le_refl q), Nat.sub_self, mul_zero, zero_add]
        rw [hlast]
        have hprefix :
            ∑ j ∈ Finset.range q, (k + 1) * d * (d * (q - j) + r) ^ k =
              ∑ j ∈ Finset.range q, (k + 1) * d * (t - d * j) ^ k := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hsub_eq j (le_of_lt (Finset.mem_range.mp hj))]
        rw [← hprefix]
        linarith [htele, hr_term]
      let P := ∏ i : Fin k, Fin.init w i
      have hterm_lt : ∀ j ∈ Finset.range (q + 1),
          (k + 1) * d * (t - d * j) ^ k <
            (k + 1) * d * (k.factorial * P * (weightedSimplex (Fin.init w) (t - d * j)).card) := by
        intro j _
        have hih := ih hk hw_init (t - d * j)
        exact Nat.mul_lt_mul_of_pos_left hih (by positivity)
      have hsum_lt :
          ∑ j ∈ Finset.range (q + 1), (k + 1) * d * (t - d * j) ^ k <
            ∑ j ∈ Finset.range (q + 1),
              (k + 1) * d * (k.factorial * P * (weightedSimplex (Fin.init w) (t - d * j)).card) := by
        refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ q)⟩ hterm_lt
      have hprod_succ : ∏ i : Fin (k + 1), w i = P * d := by
        rw [Fin.prod_univ_castSucc]
        rfl
      have hfact_succ : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      calc
        t ^ (k + 1) ≤ ∑ j ∈ Finset.range (q + 1), (k + 1) * d * (t - d * j) ^ k := hsum_pow
        _ < ∑ j ∈ Finset.range (q + 1),
              (k + 1) * d * (k.factorial * P * (weightedSimplex (Fin.init w) (t - d * j)).card) :=
            hsum_lt
        _ = (k + 1).factorial * (∏ i : Fin (k + 1), w i) * (weightedSimplex w t).card := by
            rw [card_weightedSimplex_succ, hprod_succ, hfact_succ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [q, d]
            ring

/-- Rational division form of **Beged-Dov Lemma 4 Lower Bound**:
`(t : ℚ) ^ m / (m! * ∏ i, w i) < |M_{w, t}|` for `m ≥ 1` and `∀ i, 1 ≤ w i`. -/
theorem beged_dov_simplex_lower_bound_rat {m : Nat} (hm : 1 ≤ m)
    {w : Fin m → Nat} (hw : ∀ i : Fin m, 1 ≤ w i) (t : Nat) :
    (t : ℚ) ^ m / ((m.factorial * ∏ i : Fin m, w i : Nat) : ℚ) <
      ((weightedSimplex w t).card : ℚ) := by
  have hprod_pos : 0 < ∏ i : Fin m, w i :=
    Finset.prod_pos fun i _ => hw i
  have hden_pos_nat : 0 < m.factorial * ∏ i : Fin m, w i :=
    Nat.mul_pos (Nat.factorial_pos m) hprod_pos
  have hden_pos : (0 : ℚ) < ((m.factorial * ∏ i : Fin m, w i : Nat) : ℚ) :=
    Nat.cast_pos.mpr hden_pos_nat
  rw [div_lt_iff₀ hden_pos]
  have hnat := beged_dov_simplex_lower_bound_strict hm hw t
  have hcast : ((t ^ m : Nat) : ℚ) <
      (((m.factorial * (∏ i : Fin m, w i) * (weightedSimplex w t).card : Nat)) : ℚ) :=
    Nat.cast_lt.mpr hnat
  push_cast at hcast ⊢
  linarith

/-- **Beged-Dov Discrete Simplex Monomial Upper Bound (`KT22 Lemma 4`, Upper Half):**
For every dimension `m : Nat`, positive weights `w : Fin m → Nat` (`∀ i, 1 ≤ w i`), and `t : Nat`,
`m.factorial * (∏ i : Fin m, w i) * (weightedSimplex w t).card ≤ (t + ∑ i : Fin m, w i) ^ m`. -/
theorem beged_dov_simplex_upper_bound {m : Nat}
    {w : Fin m → Nat} (hw : ∀ i : Fin m, 1 ≤ w i) (t : Nat) :
    m.factorial * (∏ i : Fin m, w i) * (weightedSimplex w t).card ≤
      (t + ∑ i : Fin m, w i) ^ m := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hw_init : ∀ i : Fin m, 1 ≤ Fin.init w i := fun i => hw (Fin.castSucc i)
    let d := w (Fin.last m)
    have hd : 1 ≤ d := hw (Fin.last m)
    let q := t / d
    let r := t % d
    have ht_eq : d * q + r = t := Nat.div_add_mod t d
    let P := ∏ i : Fin m, Fin.init w i
    let S := ∑ i : Fin m, Fin.init w i
    have hprod_succ : ∏ i : Fin (m + 1), w i = P * d := Fin.prod_univ_castSucc w
    have hsum_succ : ∑ i : Fin (m + 1), w i = S + d := Fin.sum_univ_castSucc w
    have hsub_eq : ∀ j ≤ q, t - d * j = d * (q - j) + r := by
      intro j hj
      have hmul : d * (q - j) = d * q - d * j := Nat.mul_sub_left_distrib d q j
      have hle : d * j ≤ d * q := Nat.mul_le_mul_left d hj
      omega
    have hlhs_eq :
        (m + 1).factorial * (∏ i : Fin (m + 1), w i) * (weightedSimplex w t).card =
          ∑ j ∈ Finset.range (q + 1),
            (m + 1) * d * (m.factorial * P * (weightedSimplex (Fin.init w) (t - d * j)).card) := by
      rw [card_weightedSimplex_succ, hprod_succ, Nat.factorial_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [q, d]
      ring
    rw [hlhs_eq, hsum_succ]
    calc
      ∑ j ∈ Finset.range (q + 1),
          (m + 1) * d * (m.factorial * P * (weightedSimplex (Fin.init w) (t - d * j)).card)
          ≤ ∑ j ∈ Finset.range (q + 1), (m + 1) * d * (t - d * j + S) ^ m := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Nat.mul_le_mul_left ((m + 1) * d) (ih hw_init (t - d * j))
      _ = ∑ j ∈ Finset.range (q + 1), (m + 1) * d * (d * (q - j) + r + S) ^ m := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hsub_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      _ ≤ (d * (q + 1) + r + S) ^ (m + 1) := telescope_pow_upper q r d S m
      _ ≤ (t + (S + d)) ^ (m + 1) := by
            refine Nat.pow_le_pow_left ?_ (m + 1)
            have : d * (q + 1) + r = d * q + r + d := by ring
            omega

end BegedDovSimplex

/-! ## Section 2: Univariate Iterated Derivatives `iterDeriv` & Taylor Reconstruction -/

section UnivariateIterDeriv

/-- Falling factorial `(n)_k = n * (n - 1) * ... * (n - k + 1)` (`KT22` Section 2 Preliminaries). -/
def fallingFact (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => fallingFact n k * (n - k)

/-- Step identity `(m + k + 1)_{k + 1} = (m + 1 + k)_k * (m + 1)`. -/
theorem fallingFact_add_succ (m k : Nat) :
    fallingFact (m + k + 1) (k + 1) = fallingFact (m + 1 + k) k * (m + 1) := by
  induction k generalizing m with
  | zero =>
    simp [fallingFact]
  | succ k ih =>
    calc
      fallingFact (m + (k + 1) + 1) (k + 2)
          = fallingFact (m + (k + 1) + 1) (k + 1) * (m + (k + 1) + 1 - (k + 1)) := rfl
      _ = fallingFact ((m + 1) + k + 1) (k + 1) * (m + 1) := by
            have h1 : m + (k + 1) + 1 = (m + 1) + k + 1 := by omega
            have h2 : m + (k + 1) + 1 - (k + 1) = m + 1 := by omega
            rw [h2, h1]
      _ = (fallingFact ((m + 1) + 1 + k) k * (m + 2)) * (m + 1) := by rw [ih (m + 1)]
      _ = (fallingFact (m + 1 + (k + 1)) k * (m + 1 + (k + 1) - k)) * (m + 1) := by
            have h1 : (m + 1) + 1 + k = m + 1 + (k + 1) := by omega
            have h2 : m + 1 + (k + 1) - k = m + 2 := by omega
            rw [h2, h1]
      _ = fallingFact (m + 1 + (k + 1)) (k + 1) * (m + 1) := rfl

/-- Left-factor recurrence `fallingFact (n + 1) (k + 1) = (n + 1) * fallingFact n k`. -/
theorem fallingFact_succ_succ (n k : Nat) :
    fallingFact (n + 1) (k + 1) = (n + 1) * fallingFact n k := by
  induction k with
  | zero => simp [fallingFact]
  | succ k ih =>
    calc
      fallingFact (n + 1) (k + 2)
          = fallingFact (n + 1) (k + 1) * (n + 1 - (k + 1)) := rfl
      _ = ((n + 1) * fallingFact n k) * (n - k) := by
            rw [ih, Nat.succ_sub_succ_eq_sub]
      _ = (n + 1) * fallingFact n (k + 1) := by
            change (n + 1) * fallingFact n k * (n - k) = (n + 1) * (fallingFact n k * (n - k))
            ring

/-- Combinatorial identity `(n)_k = k! * C(n, k)` (`KT22` Section 2 Preliminaries). -/
theorem fallingFact_eq_factorial_mul_choose (n k : Nat) :
    fallingFact n k = k.factorial * Nat.choose n k := by
  induction k generalizing n with
  | zero => simp [fallingFact]
  | succ k ih =>
    cases n with
    | zero =>
      simp only [fallingFact, Nat.zero_sub, mul_zero, Nat.choose_zero_succ]
    | succ n =>
      rw [fallingFact_succ_succ, ih n]
      have hs := Nat.add_one_mul_choose_eq n k
      rw [Nat.factorial_succ]
      calc
        (n + 1) * (k.factorial * n.choose k)
            = k.factorial * ((n + 1) * n.choose k) := by ring
        _ = k.factorial * ((n + 1).choose (k + 1) * (k + 1)) := by rw [hs]
        _ = (k + 1) * k.factorial * (n + 1).choose (k + 1) := by ring

/-- At `n = k`, `(k)_k = k!`. -/
theorem fallingFact_self (k : Nat) : fallingFact k k = k.factorial := by
  rw [fallingFact_eq_factorial_mul_choose, Nat.choose_self, mul_one]

/-- Iterated formal derivative `f^{(k)}` of a univariate polynomial `f : Polynomial R`. -/
noncomputable def iterDeriv {R : Type*} [CommSemiring R] : Nat → Polynomial R → Polynomial R
  | 0, P => P
  | k + 1, P => Polynomial.derivative (iterDeriv k P)

/-- `iterDeriv 0 P = P`. -/
@[simp] theorem iterDeriv_zero_order {R : Type*} [CommSemiring R] (P : Polynomial R) :
    iterDeriv 0 P = P := rfl

/-- `iterDeriv (k + 1) P = (iterDeriv k P).derivative`. -/
@[simp] theorem iterDeriv_succ {R : Type*} [CommSemiring R] (k : Nat) (P : Polynomial R) :
    iterDeriv (k + 1) P = Polynomial.derivative (iterDeriv k P) := rfl

/-- `iterDeriv k 0 = 0`. -/
@[simp] theorem iterDeriv_zero {R : Type*} [CommSemiring R] (k : Nat) :
    iterDeriv k (0 : Polynomial R) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterDeriv, ih]

/-- Additivity of `iterDeriv k`. -/
theorem iterDeriv_add {R : Type*} [CommSemiring R] (k : Nat) (P Q : Polynomial R) :
    iterDeriv k (P + Q) = iterDeriv k P + iterDeriv k Q := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterDeriv, ih, map_add]

/-- Scalar homogeneity of `iterDeriv k`. -/
theorem iterDeriv_smul {R : Type*} [CommSemiring R] (k : Nat) (c : R) (P : Polynomial R) :
    iterDeriv k (c • P) = c • iterDeriv k P := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterDeriv, ih, map_smul]

/-- Constant-multiplication homogeneity of `iterDeriv k`. -/
theorem iterDeriv_C_mul {R : Type*} [CommSemiring R] (k : Nat) (c : R) (P : Polynomial R) :
    iterDeriv k (Polynomial.C c * P) = Polynomial.C c * iterDeriv k P := by
  rw [← Polynomial.smul_eq_C_mul, iterDeriv_smul, Polynomial.smul_eq_C_mul]

/-- Subtraction preservation of `iterDeriv k` over a commutative ring. -/
theorem iterDeriv_sub {R : Type*} [CommRing R] (k : Nat) (P Q : Polynomial R) :
    iterDeriv k (P - Q) = iterDeriv k P - iterDeriv k Q := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterDeriv, ih, map_sub]

/-- `iterDeriv` commutes with `Finset.sum`. -/
theorem iterDeriv_finset_sum {R ι : Type*} [CommSemiring R] (k : Nat) (s : Finset ι)
    (f : ι → Polynomial R) :
    iterDeriv k (∑ i ∈ s, f i) = ∑ i ∈ s, iterDeriv k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, iterDeriv_add, ih, Finset.sum_insert ha]

/-- Composition law `iterDeriv (k₁ + k₂) P = iterDeriv k₁ (iterDeriv k₂ P)`. -/
theorem iterDeriv_add_order {R : Type*} [CommSemiring R] (k₁ k₂ : Nat) (P : Polynomial R) :
    iterDeriv (k₁ + k₂) P = iterDeriv k₁ (iterDeriv k₂ P) := by
  induction k₁ with
  | zero => simp
  | succ k₁ ih =>
    have hadd : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by omega
    rw [hadd, iterDeriv_succ, ih, iterDeriv_succ]

/-- Exact coefficient formula for `iterDeriv k P`:
`(iterDeriv k P).coeff m = P.coeff (m + k) * (fallingFact (m + k) k : R)`. -/
theorem coeff_iterDeriv {R : Type*} [CommSemiring R] (k : Nat) (P : Polynomial R) (m : Nat) :
    (iterDeriv k P).coeff m = P.coeff (m + k) * (fallingFact (m + k) k : R) := by
  induction k generalizing m with
  | zero => simp [fallingFact]
  | succ k ih =>
    rw [iterDeriv_succ, Polynomial.coeff_derivative, ih (m + 1)]
    have hadd : m + 1 + k = m + (k + 1) := by omega
    have hff := fallingFact_add_succ m k
    have hadd2 : m + k + 1 = m + (k + 1) := by omega
    rw [hadd2] at hff
    calc
      P.coeff (m + 1 + k) * (fallingFact (m + 1 + k) k : R) * ((m : R) + 1)
          = P.coeff (m + (k + 1)) *
              (((fallingFact (m + 1 + k) k * (m + 1) : Nat) : R)) := by
            rw [hadd]
            push_cast
            ring
      _ = P.coeff (m + (k + 1)) * (fallingFact (m + (k + 1)) (k + 1) : R) := by rw [← hff]

/-- Connection to 1D Hasse derivatives (`Dvir09MultiplicityKakeyaCore`):
at `x = 0`, `(iterDeriv k P).eval 0 = (k! : R) * P.coeff k`. -/
theorem iterDeriv_eval_zero_eq_factorial_mul_coeff {R : Type*} [CommSemiring R]
    (k : Nat) (P : Polynomial R) :
    (iterDeriv k P).eval 0 = (k.factorial : R) * P.coeff k := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_iterDeriv]
  simp only [zero_add, fallingFact_self]
  ring

/-- Degree decay of `iterDeriv`: if `P` has vanishing coefficients from `n` onward (`∀ j ≥ n, P.coeff j = 0`),
then `iterDeriv k P` has vanishing coefficients from `n - k` onward. -/
theorem coeff_iterDeriv_eq_zero_of_ge {R : Type*} [CommSemiring R] {n k m : Nat}
    {P : Polynomial R} (hP : ∀ j : Nat, n ≤ j → P.coeff j = 0) (hm : n - k ≤ m) :
    (iterDeriv k P).coeff m = 0 := by
  rw [coeff_iterDeriv, hP (m + k) (by omega), zero_mul]

/-- If `∀ j ≥ n, P.coeff j = 0`, then `iterDeriv k P = 0` for all `k ≥ n`. -/
theorem iterDeriv_eq_zero_of_ge {R : Type*} [CommSemiring R] {n k : Nat}
    {P : Polynomial R} (hP : ∀ j : Nat, n ≤ j → P.coeff j = 0) (hk : n ≤ k) :
    iterDeriv k P = 0 := by
  ext m
  rw [Polynomial.coeff_zero]
  exact coeff_iterDeriv_eq_zero_of_ge hP (by omega)

/-- Degree bound `(iterDeriv k P).natDegree ≤ P.natDegree - k`. -/
theorem natDegree_iterDeriv_le {R : Type*} [CommSemiring R] (k : Nat) (P : Polynomial R) :
    (iterDeriv k P).natDegree ≤ P.natDegree - k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_iterDeriv]
  have hgt : P.natDegree < m + k := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

/-- Shift equivariance of `iterDeriv`: `iterDeriv k (P.comp (X + C α)) = (iterDeriv k P).comp (X + C α)`. -/
theorem iterDeriv_comp_X_add_C {R : Type*} [CommRing R] (k : Nat) (P : Polynomial R) (α : R) :
    iterDeriv k (P.comp (Polynomial.X + Polynomial.C α)) =
      (iterDeriv k P).comp (Polynomial.X + Polynomial.C α) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterDeriv_succ, ih, Polynomial.derivative_comp]
    simp [iterDeriv_succ]

/-- Iterated formal derivative of a shifted monomial `(X - C α) ^ j`:
equals `(fallingFact j k : R) • (X - C α) ^ (j - k)` when `k ≤ j`, and `0` when `j < k`. -/
theorem iterDeriv_X_sub_C_pow {R : Type*} [CommRing R] (α : R) (j k : Nat) :
    iterDeriv k ((Polynomial.X - Polynomial.C α) ^ j) =
      if k ≤ j then
        Polynomial.C (fallingFact j k : R) * (Polynomial.X - Polynomial.C α) ^ (j - k)
      else 0 := by
  induction k with
  | zero => simp [fallingFact]
  | succ k ih =>
    rw [iterDeriv_succ, ih]
    by_cases hkj : k + 1 ≤ j
    · have hk_le : k ≤ j := by omega
      have hpos : 1 ≤ j - k := by omega
      simp only [hk_le, hkj, ↓reduceIte]
      rw [Polynomial.derivative_C_mul]
      have hsub_succ : j - k = (j - (k + 1)) + 1 := by omega
      rw [hsub_succ, Polynomial.derivative_pow]
      have hdx : Polynomial.derivative (Polynomial.X - Polynomial.C α) = 1 := by simp
      rw [hdx, mul_one]
      have hff : fallingFact j (k + 1) = fallingFact j k * (j - k) := rfl
      have hsub_exp : j - k - 1 = j - (k + 1) := by omega
      rw [hff, ← hsub_succ]
      push_cast
      simp [hsub_exp, ← mul_assoc, ← Polynomial.C_mul]
    · by_cases hk_eq : k = j
      · subst hk_eq
        simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C]
        have hfalse : ¬(k + 1 ≤ k) := by omega
        simp [hfalse]
      · have hk_not : ¬(k ≤ j) := by omega
        simp [hk_not, hkj]

/-- Evaluating `iterDeriv k ((X - C α) ^ j)` at `α` yields `k!` when `k = j` and `0` otherwise. -/
theorem eval_iterDeriv_X_sub_C_pow {R : Type*} [CommRing R] (α : R) (j k : Nat) :
    (iterDeriv k ((Polynomial.X - Polynomial.C α) ^ j)).eval α =
      if k = j then (k.factorial : R) else 0 := by
  rw [iterDeriv_X_sub_C_pow]
  by_cases hkj : k ≤ j
  · simp only [hkj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self]
    by_cases heq : k = j
    · subst heq
      simp [fallingFact_self]
    · have hne : j - k ≠ 0 := by omega
      simp [heq, zero_pow hne]
  · have hne : k ≠ j := by omega
    simp [hkj, hne]

/-- Every factorial `i!` with `i < n` is nonzero in a field `F` satisfying `ringChar F = 0 ∨ n ≤ ringChar F`. -/
theorem factorial_cast_ne_zero_of_lt_char {F : Type*} [Field F] {n i : Nat}
    (hchar : ringChar F = 0 ∨ n ≤ ringChar F) (hi : i < n) :
    (i.factorial : F) ≠ 0 := by
  rcases hchar with h0 | hle
  · intro hzero
    have hdiv : ringChar F ∣ i.factorial := (ringChar.spec F i.factorial).mp hzero
    rw [h0, zero_dvd_iff] at hdiv
    exact Nat.factorial_ne_zero i hdiv
  · intro hzero
    have hp : (ringChar F).Prime := by
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
      · exact hp
      · omega
    have hdiv : ringChar F ∣ i.factorial := (ringChar.spec F i.factorial).mp hzero
    have hnot : ∀ k : Nat, k < ringChar F → ¬(ringChar F ∣ k.factorial) := by
      intro k
      induction k with
      | zero =>
        intro _ hdvd
        exact hp.not_dvd_one hdvd
      | succ k ih =>
        intro hlt hdvd
        rw [Nat.factorial_succ] at hdvd
        rcases hp.prime.dvd_mul.mp hdvd with hd1 | hd2
        · have hle_k := Nat.le_of_dvd (Nat.succ_pos k) hd1
          omega
        · exact ih (by omega) hd2
    exact hnot i (by omega) hdiv

/-- Over `ZMod p` for prime `p`, `n ≤ p` immediately implies `ringChar (ZMod p) = 0 ∨ n ≤ ringChar (ZMod p)`. -/
theorem char_cond_zmod {p n : Nat} [Fact p.Prime] (hnp : n ≤ p) :
    ringChar (ZMod p) = 0 ∨ n ≤ ringChar (ZMod p) := by
  right
  simpa [ZMod.ringChar_zmod_n p] using hnp

/-- Explicit Taylor polynomial `∑_{i < n} (w_i / i!) (X - α)^i` matching `KT22` Algorithm 1 Line 6. -/
noncomputable def taylorFromDerivs {F : Type*} [Field F] (n : Nat) (α : F) (w : Fin n → F) :
    Polynomial F :=
  ∑ i : Fin n, Polynomial.C (w i * ((i.1.factorial : F))⁻¹) *
    (Polynomial.X - Polynomial.C α) ^ i.1

/-- Coefficients of `taylorFromDerivs n α w` vanish in all degrees `m ≥ n`. -/
theorem coeff_taylorFromDerivs_ge {F : Type*} [Field F] {n : Nat} (α : F) (w : Fin n → F)
    {m : Nat} (hm : n ≤ m) :
    (taylorFromDerivs n α w).coeff m = 0 := by
  unfold taylorFromDerivs
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hdeg : ((Polynomial.X - Polynomial.C α) ^ i.1).natDegree ≤ i.1 := by
    calc
      ((Polynomial.X - Polynomial.C α) ^ i.1).natDegree
          ≤ i.1 * (Polynomial.X - Polynomial.C α).natDegree := Polynomial.natDegree_pow_le
      _ ≤ i.1 * 1 := Nat.mul_le_mul_left i.1 (by compute_degree!)
      _ = i.1 := mul_one i.1
  have hlt : ((Polynomial.X - Polynomial.C α) ^ i.1).natDegree < m := lt_of_le_of_lt hdeg (lt_of_lt_of_le i.isLt hm)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

/-- Coefficient vector `MsgPoly F n` corresponding to `taylorFromDerivs n α w`. -/
noncomputable def taylorMsgPoly {F : Type*} [Field F] (n : Nat) (α : F) (w : Fin n → F) :
    MsgPoly F n :=
  fun i => (taylorFromDerivs n α w).coeff i.1

/-- `msgToPoly (taylorMsgPoly n α w)` reconstructs `taylorFromDerivs n α w` identically. -/
theorem msgToPoly_taylorMsgPoly {F : Type*} [Field F] (n : Nat) (α : F) (w : Fin n → F) :
    msgToPoly (taylorMsgPoly n α w) = taylorFromDerivs n α w := by
  ext m
  by_cases hm : m < n
  · rw [coeff_msgToPoly_lt _ hm]
    rfl
  · rw [coeff_msgToPoly_ge _ (by omega), coeff_taylorFromDerivs_ge α w (by omega)]

/-- Exact derivative interpolation: when `ringChar F = 0 ∨ n ≤ ringChar F`, for every `k < n`,
`(iterDeriv k (taylorFromDerivs n α w)).eval α = w ⟨k, hk⟩`. -/
theorem eval_iterDeriv_taylorFromDerivs {F : Type*} [Field F] {n : Nat}
    (hchar : ringChar F = 0 ∨ n ≤ ringChar F) (α : F) (w : Fin n → F)
    {k : Nat} (hk : k < n) :
    (iterDeriv k (taylorFromDerivs n α w)).eval α = w ⟨k, hk⟩ := by
  unfold taylorFromDerivs
  rw [iterDeriv_finset_sum, Polynomial.eval_finsetSum]
  have hterm : ∀ i : Fin n,
      (iterDeriv k (Polynomial.C (w i * ((i.1.factorial : F))⁻¹) *
          (Polynomial.X - Polynomial.C α) ^ i.1)).eval α =
        if i = ⟨k, hk⟩ then w ⟨k, hk⟩ else 0 := by
    intro i
    rw [iterDeriv_C_mul, Polynomial.eval_mul, Polynomial.eval_C, eval_iterDeriv_X_sub_C_pow]
    by_cases hik : k = i.1
    · subst hik
      have hfnz : (i.1.factorial : F) ≠ 0 := factorial_cast_ne_zero_of_lt_char hchar i.isLt
      have hieq : i = ⟨i.1, i.isLt⟩ := rfl
      simp [mul_assoc, inv_mul_cancel₀ hfnz]
    · have hine : i ≠ ⟨k, hk⟩ := fun h => hik (congrArg Fin.val h).symm
      simp [hik, hine]
  simp_rw [hterm]
  simp

/-- **Taylor Uniqueness Lemma (`eq_taylorFromDerivs_of_iterDeriv_eval`):**
Over any field `F` with `ringChar F = 0 ∨ n ≤ ringChar F`, any polynomial `P : Polynomial F` of
degree `< n` (`∀ j ≥ n, P.coeff j = 0`) is uniquely determined by `(iterDeriv i P).eval α` for
`0 ≤ i < n`, and equals `taylorFromDerivs n α (fun i => (iterDeriv i.1 P).eval α)`. -/
theorem eq_taylorFromDerivs_of_iterDeriv_eval {F : Type*} [Field F] {n : Nat}
    (hchar : ringChar F = 0 ∨ n ≤ ringChar F) (α : F)
    {P : Polynomial F} (hdeg : ∀ j : Nat, n ≤ j → P.coeff j = 0)
    (w : Fin n → F) (hw : ∀ i : Fin n, (iterDeriv i.1 P).eval α = w i) :
    P = taylorFromDerivs n α w := by
  let D : Polynomial F := P - taylorFromDerivs n α w
  suffices hD0 : D = 0 by exact sub_eq_zero.mp hD0
  have hD_deg : ∀ j : Nat, n ≤ j → D.coeff j = 0 := by
    intro j hj
    simp [D, Polynomial.coeff_sub, hdeg j hj, coeff_taylorFromDerivs_ge α w hj]
  have hD_eval : ∀ i : Fin n, (iterDeriv i.1 D).eval α = 0 := by
    intro i
    rw [iterDeriv_sub, Polynomial.eval_sub, hw i,
      eval_iterDeriv_taylorFromDerivs hchar α w i.isLt, sub_self]
  let Ds : Polynomial F := D.comp (Polynomial.X + Polynomial.C α)
  have hDs0 : Ds = 0 := by
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m < n
    · have hfnz : (m.factorial : F) ≠ 0 := factorial_cast_ne_zero_of_lt_char hchar hm
      have h0 : (iterDeriv m Ds).eval 0 = 0 := by
        dsimp only [Ds]
        rw [iterDeriv_comp_X_add_C, Polynomial.eval_comp]
        simpa using hD_eval ⟨m, hm⟩
      rw [iterDeriv_eval_zero_eq_factorial_mul_coeff] at h0
      exact (mul_eq_zero.mp h0).resolve_left hfnz
    · by_cases hDz : D = 0
      · simp [Ds, hDz]
      · have hnd : D.natDegree < n := by
          by_contra hge
          push Not at hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hDz (hD_deg D.natDegree hge)
        have hDs_nd : Ds.natDegree ≤ D.natDegree := by
          dsimp only [Ds]
          calc
            (D.comp (Polynomial.X + Polynomial.C α)).natDegree
                ≤ D.natDegree * (Polynomial.X + Polynomial.C α).natDegree :=
              Polynomial.natDegree_comp_le
            _ ≤ D.natDegree * 1 := Nat.mul_le_mul_left _ (by compute_degree!)
            _ = D.natDegree := mul_one _
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  calc
    D = D.comp ((Polynomial.X + Polynomial.C α).comp (Polynomial.X - Polynomial.C α)) := by
          simp
    _ = Ds.comp (Polynomial.X - Polynomial.C α) := by
          rw [← Polynomial.comp_assoc]
    _ = 0 := by rw [hDs0, Polynomial.zero_comp]

/-- `MsgPoly F n` uniqueness form of Taylor reconstruction. -/
theorem eq_taylorMsgPoly_of_iterDeriv_eval {F : Type*} [Field F] {n : Nat}
    (hchar : ringChar F = 0 ∨ n ≤ ringChar F) (α : F)
    (f : MsgPoly F n) (w : Fin n → F)
    (hw : ∀ i : Fin n, (iterDeriv i.1 (msgToPoly f)).eval α = w i) :
    f = taylorMsgPoly n α w := by
  apply msgToPoly_injective n
  rw [msgToPoly_taylorMsgPoly]
  exact eq_taylorFromDerivs_of_iterDeriv_eval hchar α
    (fun j hj => coeff_msgToPoly_ge f hj) w hw

end UnivariateIterDeriv

/-! ## Section 3: Differential Variables, Weighted Degrees, & Ritt Derivation (`Def 9`, `Lem 10`, `Claim 11`) -/

section RittDerivation

/-- Infinite variable alphabet `{X, Y_0, Y_1, ...}` for differential polynomials `F[X, Y_0, Y_1, ...]`. -/
inductive DiffVar : Type
  | X : DiffVar
  | Y : Nat → DiffVar
  deriving DecidableEq

/-- Finite variable-horizon predicate `Q ∈ R[X, Y_0, ..., Y_s]`: no monomial in `Q.support`
mentions `Y_j` for any `j > s`. -/
def UsesVarsUpTo {R : Type*} [CommSemiring R] (s : Nat) (Q : MvPolynomial DiffVar R) : Prop :=
  ∀ m ∈ Q.support, ∀ j : Nat, s < j → m (DiffVar.Y j) = 0

/-- Monotonicity of `UsesVarsUpTo` in the order bound `s`. -/
theorem UsesVarsUpTo.mono {R : Type*} [CommSemiring R] {s₁ s₂ : Nat}
    {Q : MvPolynomial DiffVar R} (h : UsesVarsUpTo s₁ Q) (hs : s₁ ≤ s₂) :
    UsesVarsUpTo s₂ Q :=
  fun m hm j hj => h m hm j (lt_of_le_of_lt hs hj)

/-- If `UsesVarsUpTo s Q` and `s < j`, then `DiffVar.Y j ∉ Q.vars`. -/
theorem notMem_vars_of_usesVarsUpTo {R : Type*} [CommSemiring R] {s j : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) (hj : s < j) :
    DiffVar.Y j ∉ Q.vars := by
  rw [MvPolynomial.mem_vars_iff_mem_support]
  rintro ⟨m, hm, hmem⟩
  exact Finsupp.mem_support_iff.mp hmem (hQ m hm j hj)

/-- `UsesVarsUpTo s` holds for constants `C c`. -/
theorem usesVarsUpTo_C {R : Type*} [CommSemiring R] (s : Nat) (c : R) :
    UsesVarsUpTo s (MvPolynomial.C c) := by
  intro m hm j _
  have hm0 : m = 0 := by
    by_contra hne
    have hcoeff : (MvPolynomial.C c : MvPolynomial DiffVar R).coeff m = 0 := by
      rw [MvPolynomial.coeff_C]
      simp [Ne.symm hne]
    exact MvPolynomial.mem_support_iff.mp hm hcoeff
  subst hm0
  rfl

/-- `UsesVarsUpTo s 0` and `UsesVarsUpTo s 1`. -/
theorem usesVarsUpTo_zero {R : Type*} [CommSemiring R] (s : Nat) :
    UsesVarsUpTo s (0 : MvPolynomial DiffVar R) := by
  simpa using usesVarsUpTo_C (R := R) s 0

/-- `UsesVarsUpTo s 1`. -/
theorem usesVarsUpTo_one {R : Type*} [CommSemiring R] (s : Nat) :
    UsesVarsUpTo s (1 : MvPolynomial DiffVar R) := by
  simpa using usesVarsUpTo_C (R := R) s 1

/-- `UsesVarsUpTo s (X .X)` holds for every `s`. -/
theorem usesVarsUpTo_X_var {R : Type*} [CommSemiring R] (s : Nat) :
    UsesVarsUpTo s (MvPolynomial.X DiffVar.X : MvPolynomial DiffVar R) := by
  intro m hm j _
  rw [MvPolynomial.X] at hm
  have hm_eq : m = Finsupp.single DiffVar.X 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm_eq
  simp

/-- `UsesVarsUpTo s (X (.Y i))` holds whenever `i ≤ s`. -/
theorem usesVarsUpTo_Y_var {R : Type*} [CommSemiring R] {s i : Nat} (hi : i ≤ s) :
    UsesVarsUpTo s (MvPolynomial.X (DiffVar.Y i) : MvPolynomial DiffVar R) := by
  intro m hm j hj
  rw [MvPolynomial.X] at hm
  have hm_eq : m = Finsupp.single (DiffVar.Y i) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm_eq
  have hne : DiffVar.Y i ≠ DiffVar.Y j := fun h => by
    cases h
    omega
  simp [Finsupp.single_apply, hne]

/-- `UsesVarsUpTo s` is closed under addition. -/
theorem usesVarsUpTo_add {R : Type*} [CommSemiring R] {s : Nat}
    {P Q : MvPolynomial DiffVar R} (hP : UsesVarsUpTo s P) (hQ : UsesVarsUpTo s Q) :
    UsesVarsUpTo s (P + Q) := by
  intro m hm j hj
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmP | hmQ
  · exact hP m hmP j hj
  · exact hQ m hmQ j hj

/-- `UsesVarsUpTo s` is closed under `Finset.sum`. -/
theorem usesVarsUpTo_finset_sum {R ι : Type*} [CommSemiring R] {s : Nat}
    (I : Finset ι) (f : ι → MvPolynomial DiffVar R)
    (hf : ∀ i ∈ I, UsesVarsUpTo s (f i)) :
    UsesVarsUpTo s (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using usesVarsUpTo_zero (R := R) s
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact usesVarsUpTo_add (hf a (Finset.mem_insert_self a I))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `UsesVarsUpTo s` is closed under scalar multiplication. -/
theorem usesVarsUpTo_smul {R : Type*} [CommSemiring R] {s : Nat} (c : R)
    {P : MvPolynomial DiffVar R} (hP : UsesVarsUpTo s P) :
    UsesVarsUpTo s (c • P) := by
  intro m hm j hj
  exact hP m (MvPolynomial.support_smul hm) j hj

/-- `UsesVarsUpTo s` is closed under negation over a commutative ring. -/
theorem usesVarsUpTo_neg {R : Type*} [CommRing R] {s : Nat}
    {P : MvPolynomial DiffVar R} (hP : UsesVarsUpTo s P) :
    UsesVarsUpTo s (-P) := by
  have h : -P = (-1 : R) • P := by simp
  rw [h]
  exact usesVarsUpTo_smul (-1 : R) hP

/-- `UsesVarsUpTo s` is closed under subtraction over a commutative ring. -/
theorem usesVarsUpTo_sub {R : Type*} [CommRing R] {s : Nat}
    {P Q : MvPolynomial DiffVar R} (hP : UsesVarsUpTo s P) (hQ : UsesVarsUpTo s Q) :
    UsesVarsUpTo s (P - Q) := by
  rw [sub_eq_add_neg]
  exact usesVarsUpTo_add hP (usesVarsUpTo_neg hQ)

/-- `UsesVarsUpTo s` is closed under multiplication. -/
theorem usesVarsUpTo_mul {R : Type*} [CommSemiring R] {s : Nat}
    {P Q : MvPolynomial DiffVar R} (hP : UsesVarsUpTo s P) (hQ : UsesVarsUpTo s Q) :
    UsesVarsUpTo s (P * Q) := by
  classical
  intro m hm j hj
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [Finsupp.add_apply, hP m₁ hm₁ j hj, hQ m₂ hm₂ j hj]

/-- `UsesVarsUpTo s` is closed under partial differentiation `MvPolynomial.pderiv v`. -/
theorem usesVarsUpTo_pderiv {R : Type*} [CommSemiring R] {s : Nat} (v : DiffVar)
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) :
    UsesVarsUpTo s (MvPolynomial.pderiv v Q) := by
  intro m hm j hj
  have hnz : (MvPolynomial.pderiv v Q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hnz
  have hQnz : Q.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 => hnz (by rw [h0, zero_mul])
  have hmem : m + Finsupp.single v 1 ∈ Q.support := MvPolynomial.mem_support_iff.mpr hQnz
  have h0 := hQ (m + Finsupp.single v 1) hmem j hj
  rw [Finsupp.add_apply] at h0
  omega

/-- Point evaluation of a differential polynomial at `X = α` and `Y_j = y j`. -/
noncomputable def evalJetPoint {R : Type*} [CommSemiring R] (α : R) (y : Nat → R)
    (Q : MvPolynomial DiffVar R) : R :=
  MvPolynomial.eval (fun | DiffVar.X => α | DiffVar.Y j => y j) Q

/-- If `UsesVarsUpTo s Q`, `evalJetPoint α y Q` depends on `y j` only for `0 ≤ j ≤ s`. -/
theorem evalJetPoint_congr_of_usesVarsUpTo {R : Type*} [CommSemiring R] {s : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q)
    (α : R) {y₁ y₂ : Nat → R} (hy : ∀ j : Nat, j ≤ s → y₁ j = y₂ j) :
    evalJetPoint α y₁ Q = evalJetPoint α y₂ Q := by
  unfold evalJetPoint
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  cases v with
  | X => rfl
  | Y j =>
    by_cases hjs : j ≤ s
    · dsimp only
      rw [hy j hjs]
    · exact absurd (hQ m hm j (by omega)) (Finsupp.mem_support_iff.mp hv)

/-- Monomial weight `∑_v wt(v) * m(v)` with respect to `wt : DiffVar → Nat`. -/
def monomialWeight (wt : DiffVar → Nat) (m : DiffVar →₀ Nat) : Nat :=
  m.sum fun v e => wt v * e

/-- Additivity of `monomialWeight` under exponent addition. -/
theorem monomialWeight_add (wt : DiffVar → Nat) (m₁ m₂ : DiffVar →₀ Nat) :
    monomialWeight wt (m₁ + m₂) = monomialWeight wt m₁ + monomialWeight wt m₂ := by
  unfold monomialWeight
  exact Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)

/-- Monomial weight of a single variable exponent `Finsupp.single v k`. -/
@[simp] theorem monomialWeight_single (wt : DiffVar → Nat) (v : DiffVar) (k : Nat) :
    monomialWeight wt (Finsupp.single v k) = wt v * k := by
  unfold monomialWeight
  exact Finsupp.sum_single_index (Nat.mul_zero _)

/-- Weighted degree of `Q : MvPolynomial DiffVar R` under `wt : DiffVar → Nat`. -/
noncomputable def weightedDeg {R : Type*} [CommSemiring R] (wt : DiffVar → Nat)
    (Q : MvPolynomial DiffVar R) : Nat :=
  Q.support.sup (monomialWeight wt)

/-- `weightedDeg wt 0 = 0`. -/
@[simp] theorem weightedDeg_zero {R : Type*} [CommSemiring R] (wt : DiffVar → Nat) :
    weightedDeg wt (0 : MvPolynomial DiffVar R) = 0 := by
  simp [weightedDeg]

/-- `weightedDeg wt (C c) = 0`. -/
@[simp] theorem weightedDeg_C {R : Type*} [CommSemiring R] (wt : DiffVar → Nat) (c : R) :
    weightedDeg wt (MvPolynomial.C c : MvPolynomial DiffVar R) = 0 := by
  unfold weightedDeg
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have hm0 : m = 0 := by
    by_contra hne
    have hcoeff : (MvPolynomial.C c : MvPolynomial DiffVar R).coeff m = 0 := by
      rw [MvPolynomial.coeff_C]
      simp [Ne.symm hne]
    exact MvPolynomial.mem_support_iff.mp hm hcoeff
  subst hm0
  simp [monomialWeight]

/-- `weightedDeg wt` of a single monomial `monomial m c` is `monomialWeight wt m` when `c ≠ 0`. -/
theorem weightedDeg_monomial_le {R : Type*} [CommSemiring R] (wt : DiffVar → Nat)
    (m : DiffVar →₀ Nat) (c : R) :
    weightedDeg wt (MvPolynomial.monomial m c) ≤ monomialWeight wt m := by
  unfold weightedDeg
  refine Finset.sup_le fun m' hm' => ?_
  have heq : m' = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  rw [heq]

/-- Exact `weightedDeg wt` of `monomial m c` when `c ≠ 0`. -/
theorem weightedDeg_monomial_of_ne_zero {R : Type*} [CommSemiring R] (wt : DiffVar → Nat)
    (m : DiffVar →₀ Nat) {c : R} (hc : c ≠ 0) :
    weightedDeg wt (MvPolynomial.monomial m c) = monomialWeight wt m := by
  classical
  unfold weightedDeg
  rw [MvPolynomial.support_monomial]
  simp [hc]

/-- Sub-ultrametricity of `weightedDeg` under addition. -/
theorem weightedDeg_add_le {R : Type*} [CommSemiring R] (wt : DiffVar → Nat)
    (P Q : MvPolynomial DiffVar R) :
    weightedDeg wt (P + Q) ≤ max (weightedDeg wt P) (weightedDeg wt Q) := by
  unfold weightedDeg
  refine Finset.sup_le fun m hm => ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmP | hmQ
  · exact le_max_of_le_left (Finset.le_sup hmP)
  · exact le_max_of_le_right (Finset.le_sup hmQ)

/-- Bound on `weightedDeg` of a `Finset.sum`. -/
theorem weightedDeg_finset_sum_le {R ι : Type*} [CommSemiring R] (wt : DiffVar → Nat)
    (I : Finset ι) (f : ι → MvPolynomial DiffVar R) {B : Nat}
    (hf : ∀ i ∈ I, weightedDeg wt (f i) ≤ B) :
    weightedDeg wt (∑ i ∈ I, f i) ≤ B := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (weightedDeg_add_le wt _ _)
      (max_le (hf a (Finset.mem_insert_self a I))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Scalar multiplication does not increase `weightedDeg`. -/
theorem weightedDeg_smul_le {R : Type*} [CommSemiring R] (wt : DiffVar → Nat)
    (c : R) (P : MvPolynomial DiffVar R) :
    weightedDeg wt (c • P) ≤ weightedDeg wt P := by
  unfold weightedDeg
  refine Finset.sup_le fun m hm => Finset.le_sup (MvPolynomial.support_smul hm)

/-- Subadditivity of `weightedDeg` under multiplication. -/
theorem weightedDeg_mul_le {R : Type*} [CommSemiring R] (wt : DiffVar → Nat)
    (P Q : MvPolynomial DiffVar R) :
    weightedDeg wt (P * Q) ≤ weightedDeg wt P + weightedDeg wt Q := by
  classical
  unfold weightedDeg
  refine Finset.sup_le fun m hm => ?_
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [monomialWeight_add]
  exact Nat.add_le_add (Finset.le_sup hm₁) (Finset.le_sup hm₂)

/-- Partial differentiation `pderiv v` decreases or preserves `weightedDeg wt` (and drops by at
least `wt v` whenever nonzero, so `weightedDeg wt (pderiv v Q) ≤ weightedDeg wt Q - wt v`). -/
theorem weightedDeg_pderiv_le {R : Type*} [CommSemiring R] (wt : DiffVar → Nat)
    (v : DiffVar) (Q : MvPolynomial DiffVar R) :
    weightedDeg wt (MvPolynomial.pderiv v Q) ≤ weightedDeg wt Q - wt v := by
  unfold weightedDeg
  refine Finset.sup_le fun m hm => ?_
  have hnz : (MvPolynomial.pderiv v Q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hnz
  have hQnz : Q.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 => hnz (by rw [h0, zero_mul])
  have hmem : m + Finsupp.single v 1 ∈ Q.support := MvPolynomial.mem_support_iff.mpr hQnz
  have hle : monomialWeight wt (m + Finsupp.single v 1) ≤ Q.support.sup (monomialWeight wt) :=
    Finset.le_sup hmem
  rw [monomialWeight_add, monomialWeight_single, mul_one] at hle
  omega

/-- The `(0, 1, 1, ...)` weight assigning `0` to `X` and `1` to every `Y_j` (`KT22` Claim 12(1),
Lemmas 18–19). -/
def yTotalWeight : DiffVar → Nat
  | DiffVar.X => 0
  | DiffVar.Y _ => 1

/-- The `(0^{s+2}, 1, 2, 3, ...)` excess-order weight assigning `0` to `X, Y_0, ..., Y_s` and
`j - s` to `Y_j` (`KT22` Claim 12(2)). -/
def excessOrderWeight (s : Nat) : DiffVar → Nat
  | DiffVar.X => 0
  | DiffVar.Y j => j - s

/-- The `(1, n, n - 1, ..., n - s)` interpolation weight assigning `1` to `X` and `n - j` to `Y_j`
(`KT22` Claims 16–17, Lemmas 18–19). -/
def ktWeight (n : Nat) : DiffVar → Nat
  | DiffVar.X => 1
  | DiffVar.Y j => n - j

/-- Generator action for the Ritt formal derivation (`KT22 Definition 9`):
`D(X) = 1` and `D(Y_i) = Y_{i + 1}`. -/
noncomputable def rittGen (R : Type*) [CommSemiring R] : DiffVar → MvPolynomial DiffVar R
  | DiffVar.X => 1
  | DiffVar.Y i => MvPolynomial.X (DiffVar.Y (i + 1))

/-- **Single-Step Ritt Derivation (`KT22 Definition 9`):**
Bundled `R`-algebra derivation on `MvPolynomial DiffVar R` sending `X ↦ 1` and `Y_i ↦ Y_{i + 1}`. -/
noncomputable def rittDeriv1 (R : Type*) [CommSemiring R] :
    Derivation R (MvPolynomial DiffVar R) (MvPolynomial DiffVar R) :=
  MvPolynomial.mkDerivation R (rittGen R)

/-- Action of `rittDeriv1` on `X`: `rittDeriv1 R (X .X) = 1`. -/
@[simp] theorem rittDeriv1_X (R : Type*) [CommSemiring R] :
    rittDeriv1 R (MvPolynomial.X DiffVar.X) = 1 := by
  simp [rittDeriv1, rittGen]

/-- Action of `rittDeriv1` on `Y_i`: `rittDeriv1 R (X (.Y i)) = X (.Y (i + 1))`. -/
@[simp] theorem rittDeriv1_Y (R : Type*) [CommSemiring R] (i : Nat) :
    rittDeriv1 R (MvPolynomial.X (DiffVar.Y i)) = MvPolynomial.X (DiffVar.Y (i + 1)) := by
  simp [rittDeriv1, rittGen]

/-- **Iterated Ritt Derivation `Q^{(ℓ)}` (`KT22 Definition 9`):**
`Q^{(0)} = Q` and `Q^{(ℓ + 1)} = rittDeriv1 R (Q^{(ℓ)})`. -/
noncomputable def rittDeriv {R : Type*} [CommSemiring R] :
    Nat → MvPolynomial DiffVar R → MvPolynomial DiffVar R
  | 0, Q => Q
  | ℓ + 1, Q => rittDeriv1 R (rittDeriv ℓ Q)

/-- `rittDeriv 0 Q = Q`. -/
@[simp] theorem rittDeriv_zero {R : Type*} [CommSemiring R] (Q : MvPolynomial DiffVar R) :
    rittDeriv 0 Q = Q := rfl

/-- `rittDeriv (ℓ + 1) Q = rittDeriv1 R (rittDeriv ℓ Q)`. -/
@[simp] theorem rittDeriv_succ {R : Type*} [CommSemiring R] (ℓ : Nat)
    (Q : MvPolynomial DiffVar R) :
    rittDeriv (ℓ + 1) Q = rittDeriv1 R (rittDeriv ℓ Q) := rfl

-- Truncated finite-horizon Ritt derivation up to `Y_N`, constructed recursively from `+` and `•`
-- on `MvPolynomial.pderiv`.
private noncomputable def rittApproxDeriv (R : Type*) [CommSemiring R] :
    Nat → Derivation R (MvPolynomial DiffVar R) (MvPolynomial DiffVar R)
  | 0 => MvPolynomial.pderiv DiffVar.X +
      (MvPolynomial.X (DiffVar.Y 1) : MvPolynomial DiffVar R) • MvPolynomial.pderiv (DiffVar.Y 0)
  | n + 1 => rittApproxDeriv R n +
      (MvPolynomial.X (DiffVar.Y (n + 2)) : MvPolynomial DiffVar R) •
        MvPolynomial.pderiv (DiffVar.Y (n + 1))

-- Evaluation formula for `rittApproxDeriv R N` as a `Finset.range (N + 1)` partial-derivative sum.
private theorem rittApproxDeriv_apply {R : Type*} [CommSemiring R] (N : Nat)
    (Q : MvPolynomial DiffVar R) :
    rittApproxDeriv R N Q =
      MvPolynomial.pderiv DiffVar.X Q +
        ∑ i ∈ Finset.range (N + 1),
          MvPolynomial.pderiv (DiffVar.Y i) Q * MvPolynomial.X (DiffVar.Y (i + 1)) := by
  induction N with
  | zero =>
    simp only [rittApproxDeriv, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
      zero_add, Finset.range_one, Finset.sum_singleton]
    rw [mul_comm (MvPolynomial.X (DiffVar.Y 1))]
  | succ N ih =>
    simp only [rittApproxDeriv, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    rw [ih, Finset.sum_range_succ _ (N + 1)]
    ring

/-- **Explicit Partial-Derivative Sum Formula for `rittDeriv1` (`KT22 Definition 9` Eq.):**
Whenever `UsesVarsUpTo N Q`,
`rittDeriv1 R Q = ∂Q/∂X + ∑_{i = 0}^{N} (∂Q/∂Y_i) * Y_{i + 1}`. -/
theorem rittDeriv1_eq_pderiv_sum {R : Type*} [CommSemiring R] {N : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo N Q) :
    rittDeriv1 R Q =
      MvPolynomial.pderiv DiffVar.X Q +
        ∑ i ∈ Finset.range (N + 1),
          MvPolynomial.pderiv (DiffVar.Y i) Q * MvPolynomial.X (DiffVar.Y (i + 1)) := by
  have hEq : rittDeriv1 R Q = rittApproxDeriv R N Q := by
    refine MvPolynomial.derivation_eq_of_forall_mem_vars fun v hv => ?_
    rw [rittApproxDeriv_apply]
    cases v with
    | X =>
      rw [rittDeriv1_X, MvPolynomial.pderiv_X_self]
      have hzero : ∑ i ∈ Finset.range (N + 1),
          (MvPolynomial.pderiv (DiffVar.Y i)) (MvPolynomial.X DiffVar.X) *
            (MvPolynomial.X (DiffVar.Y (i + 1)) : MvPolynomial DiffVar R) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : DiffVar.X ≠ DiffVar.Y i := fun h => DiffVar.noConfusion h
        rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul]
      rw [hzero, add_zero]
    | Y j =>
      have hj : j ≤ N := by
        by_contra hgt
        exact notMem_vars_of_usesVarsUpTo hQ (by omega) hv
      have hneX : DiffVar.Y j ≠ DiffVar.X := fun h => DiffVar.noConfusion h
      rw [rittDeriv1_Y, MvPolynomial.pderiv_X_of_ne hneX, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.pderiv_X_self, one_mul]
      · intro i _ hne
        have hne_var : DiffVar.Y j ≠ DiffVar.Y i := fun h => by
          cases h
          exact hne rfl
        rw [MvPolynomial.pderiv_X_of_ne hne_var, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  rw [hEq, rittApproxDeriv_apply]

/-- `rittDeriv1` shifts the variable horizon by `+ 1`: `UsesVarsUpTo s Q → UsesVarsUpTo (s + 1) (rittDeriv1 R Q)`. -/
theorem usesVarsUpTo_rittDeriv1 {R : Type*} [CommSemiring R] {s : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) :
    UsesVarsUpTo (s + 1) (rittDeriv1 R Q) := by
  rw [rittDeriv1_eq_pderiv_sum hQ]
  refine usesVarsUpTo_add ((usesVarsUpTo_pderiv DiffVar.X hQ).mono (Nat.le_succ s)) ?_
  refine usesVarsUpTo_finset_sum _ _ fun i hi => ?_
  have hi_le : i + 1 ≤ s + 1 := by
    have hlt := Finset.mem_range.mp hi
    omega
  exact usesVarsUpTo_mul ((usesVarsUpTo_pderiv (DiffVar.Y i) hQ).mono (Nat.le_succ s))
    (usesVarsUpTo_Y_var hi_le)

/-- `rittDeriv ℓ` shifts the variable horizon by `+ ℓ`: `UsesVarsUpTo s Q → UsesVarsUpTo (s + ℓ) (rittDeriv ℓ Q)`. -/
theorem usesVarsUpTo_rittDeriv {R : Type*} [CommSemiring R] {s : Nat} (ℓ : Nat)
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) :
    UsesVarsUpTo (s + ℓ) (rittDeriv ℓ Q) := by
  induction ℓ with
  | zero => simpa using hQ
  | succ ℓ ih =>
    have hadd : s + (ℓ + 1) = (s + ℓ) + 1 := by omega
    rw [hadd, rittDeriv_succ]
    exact usesVarsUpTo_rittDeriv1 ih

/-- Jet substitution `df = (X, f, f', f'', ...)` sending `X ↦ Polynomial.X` and `Y_i ↦ iterDeriv i f`. -/
noncomputable def jetSubst {R : Type*} [CommSemiring R] (f : Polynomial R) :
    DiffVar → Polynomial R
  | DiffVar.X => Polynomial.X
  | DiffVar.Y i => iterDeriv i f

/-- Composition `Q ∘ df` (`compJet Q f ∈ R[X]`) substituting `f` and its iterated derivatives into `Q`. -/
noncomputable def compJet {R : Type*} [CommSemiring R]
    (Q : MvPolynomial DiffVar R) (f : Polynomial R) : Polynomial R :=
  MvPolynomial.aeval (jetSubst f) Q

/-- Point evaluation of `compJet Q f` at `α` equals `evalJetPoint α (fun i => (iterDeriv i f).eval α) Q`. -/
theorem eval_compJet {R : Type*} [CommSemiring R] (Q : MvPolynomial DiffVar R)
    (f : Polynomial R) (α : R) :
    (compJet Q f).eval α = evalJetPoint α (fun i => (iterDeriv i f).eval α) Q := by
  unfold compJet evalJetPoint
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P v hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    cases v <;> simp [jetSubst]

/-- Single-step Ritt chain rule: `(compJet Q f).derivative = compJet (rittDeriv1 R Q) f`. -/
theorem derivative_compJet {R : Type*} [CommSemiring R]
    (Q : MvPolynomial DiffVar R) (f : Polynomial R) :
    Polynomial.derivative (compJet Q f) = compJet (rittDeriv1 R Q) f := by
  unfold compJet
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, Polynomial.derivative_mul, hP, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, MvPolynomial.aeval_X]
    cases v with
    | X =>
      simp only [jetSubst, Polynomial.derivative_X, rittDeriv1_X, map_one, mul_one]
      ring
    | Y i =>
      simp only [jetSubst, rittDeriv1_Y, MvPolynomial.aeval_X, iterDeriv_succ]
      ring

/-- **Ritt Differential Chain Rule (`KT22 Lemma 10`):**
For every differential polynomial `Q`, univariate polynomial `f`, and order `ℓ : Nat`,
`iterDeriv ℓ (compJet Q f) = compJet (rittDeriv ℓ Q) f`. -/
theorem iterDeriv_compJet {R : Type*} [CommSemiring R]
    (Q : MvPolynomial DiffVar R) (f : Polynomial R) (ℓ : Nat) :
    iterDeriv ℓ (compJet Q f) = compJet (rittDeriv ℓ Q) f := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [iterDeriv_succ, ih, derivative_compJet, rittDeriv_succ]

/-- **`KT22 Claim 11(1)` (Linearity of `rittDeriv ℓ`):**
`rittDeriv ℓ (a • Q + b • P) = a • rittDeriv ℓ Q + b • rittDeriv ℓ P`. -/
theorem rittDeriv_linear {R : Type*} [CommSemiring R] (ℓ : Nat) (a b : R)
    (Q P : MvPolynomial DiffVar R) :
    rittDeriv ℓ (a • Q + b • P) = a • rittDeriv ℓ Q + b • rittDeriv ℓ P := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp [rittDeriv_succ, ih, map_add, map_smul]

/-- Additivity of `rittDeriv ℓ`. -/
theorem rittDeriv_add {R : Type*} [CommSemiring R] (ℓ : Nat)
    (Q P : MvPolynomial DiffVar R) :
    rittDeriv ℓ (Q + P) = rittDeriv ℓ Q + rittDeriv ℓ P := by
  simpa using rittDeriv_linear ℓ (1 : R) (1 : R) Q P

/-- **`KT22 Claim 11(2)` (Leibniz Product Rule for `rittDeriv 1`):**
`rittDeriv 1 (P * Q) = rittDeriv 1 P * Q + P * rittDeriv 1 Q`. -/
theorem rittDeriv_one_mul {R : Type*} [CommSemiring R]
    (P Q : MvPolynomial DiffVar R) :
    rittDeriv 1 (P * Q) = rittDeriv 1 P * Q + P * rittDeriv 1 Q := by
  simp only [rittDeriv, Derivation.leibniz, smul_eq_mul]
  ring

/-- **`KT22 Claim 11(3)` (Repeated Derivation):**
`rittDeriv ℓ₂ (rittDeriv ℓ₁ Q) = rittDeriv (ℓ₁ + ℓ₂) Q`. -/
theorem rittDeriv_add_order {R : Type*} [CommSemiring R] (ℓ₁ ℓ₂ : Nat)
    (Q : MvPolynomial DiffVar R) :
    rittDeriv ℓ₂ (rittDeriv ℓ₁ Q) = rittDeriv (ℓ₁ + ℓ₂) Q := by
  induction ℓ₂ with
  | zero => simp
  | succ ℓ₂ ih =>
    have hadd : ℓ₁ + (ℓ₂ + 1) = (ℓ₁ + ℓ₂) + 1 := by omega
    rw [rittDeriv_succ, ih, hadd, rittDeriv_succ]

end RittDerivation

/-! ## Section 4: Repaired `Claim 12` (`[KT22-E1]`), Separant (`Def 13`), `Lemma 14`, & ODE Uniqueness (`Lem 15`) -/

section SeparantAndUniqueness

/-- Maximum `Y`-variable index appearing in `Q.vars` (or `0` if none). -/
noncomputable def maxVarOrder {R : Type*} [CommSemiring R] (Q : MvPolynomial DiffVar R) : Nat :=
  Q.vars.sup fun
    | DiffVar.X => 0
    | DiffVar.Y j => j

/-- Every polynomial `Q` satisfies `UsesVarsUpTo (maxVarOrder Q) Q`. -/
theorem usesVarsUpTo_maxVarOrder {R : Type*} [CommSemiring R] (Q : MvPolynomial DiffVar R) :
    UsesVarsUpTo (maxVarOrder Q) Q := by
  intro m hm j hj
  by_contra hne
  have hmem_vars : DiffVar.Y j ∈ Q.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
  have hle : j ≤ maxVarOrder Q :=
    Finset.le_sup (f := fun | DiffVar.X => 0 | DiffVar.Y k => k) hmem_vars
  omega

/-- Weighted degree of a single variable `X v` is at most `wt v`. -/
theorem weightedDeg_X_le {R : Type*} [CommSemiring R] (wt : DiffVar → Nat) (v : DiffVar) :
    weightedDeg wt (MvPolynomial.X v : MvPolynomial DiffVar R) ≤ wt v := by
  rw [MvPolynomial.X]
  refine le_trans (weightedDeg_monomial_le wt (Finsupp.single v 1) 1) ?_
  simp

/-- If `MvPolynomial.pderiv v Q ≠ 0`, then `wt v ≤ weightedDeg wt Q`. -/
theorem wt_le_weightedDeg_of_pderiv_ne_zero {R : Type*} [CommSemiring R] (wt : DiffVar → Nat)
    (v : DiffVar) {Q : MvPolynomial DiffVar R} (hne : MvPolynomial.pderiv v Q ≠ 0) :
    wt v ≤ weightedDeg wt Q := by
  have hsupp : (MvPolynomial.pderiv v Q).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hne
  rcases hsupp with ⟨m, hm⟩
  have hnz : (MvPolynomial.pderiv v Q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hnz
  have hQnz : Q.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 => hnz (by rw [h0, zero_mul])
  have hmem : m + Finsupp.single v 1 ∈ Q.support := MvPolynomial.mem_support_iff.mpr hQnz
  have hle : monomialWeight wt (m + Finsupp.single v 1) ≤ weightedDeg wt Q :=
    Finset.le_sup hmem
  rw [monomialWeight_add, monomialWeight_single, mul_one] at hle
  omega

/-- Single-step `yTotalWeight` non-increase under `rittDeriv1`. -/
theorem weightedDeg_yTotal_rittDeriv1_le {R : Type*} [CommSemiring R]
    (P : MvPolynomial DiffVar R) :
    weightedDeg yTotalWeight (rittDeriv1 R P) ≤ weightedDeg yTotalWeight P := by
  rw [rittDeriv1_eq_pderiv_sum (usesVarsUpTo_maxVarOrder P)]
  refine le_trans (weightedDeg_add_le yTotalWeight _ _) (max_le ?_ ?_)
  · simpa [yTotalWeight] using weightedDeg_pderiv_le yTotalWeight DiffVar.X P
  · refine weightedDeg_finset_sum_le yTotalWeight _ _ fun i _ => ?_
    by_cases hpz : MvPolynomial.pderiv (DiffVar.Y i) P = 0
    · simp [hpz]
    · have h1 : 1 ≤ weightedDeg yTotalWeight P := by
        simpa [yTotalWeight] using wt_le_weightedDeg_of_pderiv_ne_zero yTotalWeight (DiffVar.Y i) hpz
      have hpd := weightedDeg_pderiv_le yTotalWeight (DiffVar.Y i) P
      have hX := weightedDeg_X_le (R := R) yTotalWeight (DiffVar.Y (i + 1))
      simp only [yTotalWeight] at hpd hX
      calc
        weightedDeg yTotalWeight
            (MvPolynomial.pderiv (DiffVar.Y i) P * MvPolynomial.X (DiffVar.Y (i + 1)))
            ≤ weightedDeg yTotalWeight (MvPolynomial.pderiv (DiffVar.Y i) P) +
                weightedDeg yTotalWeight
                  (MvPolynomial.X (DiffVar.Y (i + 1)) : MvPolynomial DiffVar R) :=
              weightedDeg_mul_le _ _ _
        _ ≤ (weightedDeg yTotalWeight P - 1) + 1 := Nat.add_le_add hpd hX
        _ = weightedDeg yTotalWeight P := by omega

/-- **Repaired `KT22 Claim 12(1)` (`[KT22-E1]` — Inequality `≤` in Arbitrary Characteristic):**
For every differential polynomial `Q` and order `ℓ : Nat`,
`weightedDeg yTotalWeight (rittDeriv ℓ Q) ≤ weightedDeg yTotalWeight Q`. -/
theorem weightedDeg_yTotal_rittDeriv_le {R : Type*} [CommSemiring R] (ℓ : Nat)
    (Q : MvPolynomial DiffVar R) :
    weightedDeg yTotalWeight (rittDeriv ℓ Q) ≤ weightedDeg yTotalWeight Q := by
  induction ℓ with
  | zero => exact le_rfl
  | succ ℓ ih =>
    rw [rittDeriv_succ]
    exact le_trans (weightedDeg_yTotal_rittDeriv1_le _) ih

/-- **`[KT22-E1]` Characteristic-`p` Counterexample to Published `Claim 12(1)` Equality:**
Over `ZMod p` for any prime `p`, the polynomial `Q = Y_0 ^ p` satisfies `UsesVarsUpTo 0 Q` and
`weightedDeg yTotalWeight Q = p ≥ 2`, yet `rittDeriv 1 Q = 0`, so
`weightedDeg yTotalWeight (rittDeriv 1 Q) = 0 ≠ weightedDeg yTotalWeight Q`. -/
theorem kt22_e1_claim12_equality_counterexample (p : Nat) [hp : Fact p.Prime] :
    let Q : MvPolynomial DiffVar (ZMod p) := (MvPolynomial.X (DiffVar.Y 0)) ^ p
    UsesVarsUpTo 0 Q ∧
    weightedDeg yTotalWeight Q = p ∧
    rittDeriv 1 Q = 0 ∧
    weightedDeg yTotalWeight (rittDeriv 1 Q) ≠ weightedDeg yTotalWeight Q := by
  intro Q
  have hp_pos : 2 ≤ p := hp.out.two_le
  have hQ_mon : Q = MvPolynomial.monomial (Finsupp.single (DiffVar.Y 0) p) (1 : ZMod p) := by
    simp [Q, MvPolynomial.X_pow_eq_monomial]
  have huses : UsesVarsUpTo 0 Q := by
    rw [hQ_mon]
    intro m hm j hj
    have hm_eq : m = Finsupp.single (DiffVar.Y 0) p :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm_eq
    have hne : DiffVar.Y 0 ≠ DiffVar.Y j := fun h => by cases h; omega
    simp [Finsupp.single_apply, hne]
  have hdeg : weightedDeg yTotalWeight Q = p := by
    rw [hQ_mon, weightedDeg_monomial_of_ne_zero yTotalWeight _ one_ne_zero]
    simp [yTotalWeight]
  have hritt0 : rittDeriv 1 Q = 0 := by
    change rittDeriv1 (ZMod p) ((MvPolynomial.X (DiffVar.Y 0)) ^ p) = 0
    rw [(rittDeriv1 (ZMod p)).leibniz_pow, rittDeriv1_Y]
    simp [nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p]
  refine ⟨huses, hdeg, hritt0, ?_⟩
  rw [hritt0, weightedDeg_zero, hdeg]
  omega

/-- Single-step `excessOrderWeight s` increment by at most `+ 1` under `rittDeriv1`. -/
theorem weightedDeg_excessOrder_rittDeriv1_le {R : Type*} [CommSemiring R] (s : Nat)
    (P : MvPolynomial DiffVar R) :
    weightedDeg (excessOrderWeight s) (rittDeriv1 R P) ≤
      weightedDeg (excessOrderWeight s) P + 1 := by
  rw [rittDeriv1_eq_pderiv_sum (usesVarsUpTo_maxVarOrder P)]
  refine le_trans (weightedDeg_add_le (excessOrderWeight s) _ _) (max_le ?_ ?_)
  · have h := weightedDeg_pderiv_le (excessOrderWeight s) DiffVar.X P
    simp only [excessOrderWeight, Nat.sub_zero] at h
    omega
  · refine weightedDeg_finset_sum_le (excessOrderWeight s) _ _ fun i _ => ?_
    by_cases hpz : MvPolynomial.pderiv (DiffVar.Y i) P = 0
    · simp [hpz]
    · have hwt_le : i - s ≤ weightedDeg (excessOrderWeight s) P := by
        simpa [excessOrderWeight] using
          wt_le_weightedDeg_of_pderiv_ne_zero (excessOrderWeight s) (DiffVar.Y i) hpz
      have hpd := weightedDeg_pderiv_le (excessOrderWeight s) (DiffVar.Y i) P
      have hX := weightedDeg_X_le (R := R) (excessOrderWeight s) (DiffVar.Y (i + 1))
      simp only [excessOrderWeight] at hpd hX
      calc
        weightedDeg (excessOrderWeight s)
            (MvPolynomial.pderiv (DiffVar.Y i) P * MvPolynomial.X (DiffVar.Y (i + 1)))
            ≤ weightedDeg (excessOrderWeight s) (MvPolynomial.pderiv (DiffVar.Y i) P) +
                weightedDeg (excessOrderWeight s)
                  (MvPolynomial.X (DiffVar.Y (i + 1)) : MvPolynomial DiffVar R) :=
              weightedDeg_mul_le _ _ _
        _ ≤ (weightedDeg (excessOrderWeight s) P - (i - s)) + (i + 1 - s) :=
              Nat.add_le_add hpd hX
        _ ≤ weightedDeg (excessOrderWeight s) P + 1 := by omega

/-- **`KT22 Claim 12(2)` (`weightedDeg_excessOrder_rittDeriv_le`):**
If `UsesVarsUpTo s Q`, then `weightedDeg (excessOrderWeight s) (rittDeriv ℓ Q) ≤ ℓ` for all `ℓ`. -/
theorem weightedDeg_excessOrder_rittDeriv_le {R : Type*} [CommSemiring R] {s : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) (ℓ : Nat) :
    weightedDeg (excessOrderWeight s) (rittDeriv ℓ Q) ≤ ℓ := by
  induction ℓ with
  | zero =>
    rw [rittDeriv_zero]
    unfold weightedDeg
    refine Finset.sup_le fun m hm => ?_
    unfold monomialWeight Finsupp.sum
    refine le_of_eq (Finset.sum_eq_zero fun v _ => ?_)
    cases v with
    | X => simp [excessOrderWeight]
    | Y j =>
      dsimp only
      by_cases hjs : j ≤ s
      · have h0 : j - s = 0 := by omega
        simp [excessOrderWeight, h0]
      · rw [hQ m hm j (by omega), mul_zero]
  | succ ℓ ih =>
    rw [rittDeriv_succ]
    exact le_trans (weightedDeg_excessOrder_rittDeriv1_le s _) (Nat.add_le_add_right ih 1)

/-- **Separant `S_Q = ∂Q / ∂Y_s` (`KT22 Definition 13`):**
Partial derivative of `Q` with respect to the top order variable `Y_s`. -/
noncomputable def separant {R : Type*} [CommSemiring R] (s : Nat)
    (Q : MvPolynomial DiffVar R) : MvPolynomial DiffVar R :=
  MvPolynomial.pderiv (DiffVar.Y s) Q

/-- If `UsesVarsUpTo s Q`, then `UsesVarsUpTo s (separant s Q)`. -/
theorem usesVarsUpTo_separant {R : Type*} [CommSemiring R] {s : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) :
    UsesVarsUpTo s (separant s Q) :=
  usesVarsUpTo_pderiv (DiffVar.Y s) hQ

/-- Explicit lower-order remainder `R_ℓ = Q^{(ℓ)} - S_Q * Y_{s + ℓ}` in `KT22 Lemma 14`. -/
noncomputable def rittRem {R : Type*} [CommRing R] (s ℓ : Nat)
    (Q : MvPolynomial DiffVar R) : MvPolynomial DiffVar R :=
  rittDeriv ℓ Q - separant s Q * MvPolynomial.X (DiffVar.Y (s + ℓ))

/-- Algebraic decomposition `Q^{(ℓ)} = S_Q * Y_{s + ℓ} + R_ℓ` (`KT22 Lemma 14`, Part 1). -/
theorem rittDeriv_eq_separant_mul_add_rittRem {R : Type*} [CommRing R] (s ℓ : Nat)
    (Q : MvPolynomial DiffVar R) :
    rittDeriv ℓ Q =
      separant s Q * MvPolynomial.X (DiffVar.Y (s + ℓ)) + rittRem s ℓ Q := by
  unfold rittRem
  ring

/-- **Linear Top-Variable Decomposition (`KT22 Lemma 14`, Part 2):**
For every `Q` satisfying `UsesVarsUpTo s Q` and every `ℓ ≥ 1`, the remainder `rittRem s ℓ Q`
satisfies `UsesVarsUpTo (s + ℓ - 1) (rittRem s ℓ Q)` (so `Y_{s + ℓ}` does not appear in `R_ℓ`). -/
theorem usesVarsUpTo_rittRem {R : Type*} [CommRing R] {s : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    UsesVarsUpTo (s + ℓ - 1) (rittRem s ℓ Q) := by
  have haux : ∀ k : Nat, UsesVarsUpTo (s + k) (rittRem s (k + 1) Q) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      have h1 : rittRem s 1 Q =
          MvPolynomial.pderiv DiffVar.X Q +
            ∑ i ∈ Finset.range s,
              MvPolynomial.pderiv (DiffVar.Y i) Q * MvPolynomial.X (DiffVar.Y (i + 1)) := by
        unfold rittRem separant
        rw [rittDeriv_succ, rittDeriv_zero, rittDeriv1_eq_pderiv_sum hQ, Finset.sum_range_succ]
        ring
      rw [h1]
      refine usesVarsUpTo_add (usesVarsUpTo_pderiv DiffVar.X hQ) ?_
      refine usesVarsUpTo_finset_sum _ _ fun i hi => ?_
      have hi_lt : i < s := Finset.mem_range.mp hi
      exact usesVarsUpTo_mul (usesVarsUpTo_pderiv (DiffVar.Y i) hQ)
        (usesVarsUpTo_Y_var (by omega : i + 1 ≤ s))
    | succ k ih =>
      have hstep : rittRem s (k + 2) Q =
          rittDeriv1 R (separant s Q) * MvPolynomial.X (DiffVar.Y (s + (k + 1))) +
            rittDeriv1 R (rittRem s (k + 1) Q) := by
        change rittDeriv ((k + 1) + 1) Q -
            separant s Q * MvPolynomial.X (DiffVar.Y (s + (k + 2))) = _
        rw [rittDeriv_succ, rittDeriv_eq_separant_mul_add_rittRem s (k + 1) Q,
          map_add, Derivation.leibniz, rittDeriv1_Y]
        simp only [smul_eq_mul, show s + (k + 1) + 1 = s + (k + 2) by omega]
        ring
      rw [hstep]
      have hS : UsesVarsUpTo (s + (k + 1)) (rittDeriv1 R (separant s Q)) :=
        (usesVarsUpTo_rittDeriv1 (usesVarsUpTo_separant hQ)).mono (by omega)
      have hY : UsesVarsUpTo (s + (k + 1))
          (MvPolynomial.X (DiffVar.Y (s + (k + 1))) : MvPolynomial DiffVar R) :=
        usesVarsUpTo_Y_var (le_refl _)
      have hR : UsesVarsUpTo (s + (k + 1)) (rittDeriv1 R (rittRem s (k + 1) Q)) := by
        simpa [Nat.add_assoc] using usesVarsUpTo_rittDeriv1 ih
      exact usesVarsUpTo_add (usesVarsUpTo_mul hS hY) hR
  obtain ⟨k, rfl⟩ : ∃ k : Nat, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have hsub : s + (k + 1) - 1 = s + k := by omega
  rw [hsub]
  exact haux k

/-- `Y_{s + ℓ}` does not appear in `(rittRem s ℓ Q).vars` for `UsesVarsUpTo s Q` and `1 ≤ ℓ`. -/
theorem notMem_vars_rittRem_top {R : Type*} [CommRing R] {s : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    DiffVar.Y (s + ℓ) ∉ (rittRem s ℓ Q).vars :=
  notMem_vars_of_usesVarsUpTo (usesVarsUpTo_rittRem hQ hℓ) (by omega)

/-- Structural recursion building the unique higher-derivative jet prefix up to order `sStar + steps`
from initial values `b : Nat → F` (`0 ≤ i ≤ sStar`) via `KT22 Lemma 14–15`. -/
noncomputable def extendODEJetPrefix {F : Type*} [Field F] (sStar : Nat)
    (Q : MvPolynomial DiffVar F) (α : F) (b : Nat → F) : Nat → (Nat → F)
  | 0 => b
  | k + 1 =>
      let prev := extendODEJetPrefix sStar Q α b k
      let nextVal :=
        -evalJetPoint α prev (rittRem sStar (k + 1) Q) /
          evalJetPoint α b (separant sStar Q)
      fun j => if j = sStar + (k + 1) then nextVal else prev j

/-- Prefix stability: `extendODEJetPrefix` at step `k + 1` agrees with step `k` on all `j ≤ sStar + k`. -/
theorem extendODEJetPrefix_eq_prev {F : Type*} [Field F] (sStar : Nat)
    (Q : MvPolynomial DiffVar F) (α : F) (b : Nat → F) (k : Nat)
    {j : Nat} (hj : j ≤ sStar + k) :
    extendODEJetPrefix sStar Q α b (k + 1) j = extendODEJetPrefix sStar Q α b k j := by
  simp only [extendODEJetPrefix]
  have hne : j ≠ sStar + (k + 1) := by omega
  simp [hne]

/-- Stability across arbitrary larger step horizons `k₁ ≤ k₂` for `j ≤ sStar + k₁`. -/
theorem extendODEJetPrefix_stable {F : Type*} [Field F] (sStar : Nat)
    (Q : MvPolynomial DiffVar F) (α : F) (b : Nat → F) {k₁ k₂ j : Nat}
    (hk : k₁ ≤ k₂) (hj : j ≤ sStar + k₁) :
    extendODEJetPrefix sStar Q α b k₂ j = extendODEJetPrefix sStar Q α b k₁ j := by
  induction k₂ with
  | zero =>
    have hk0 : k₁ = 0 := by omega
    subst hk0; rfl
  | succ k₂ ih =>
    by_cases heq : k₁ = k₂ + 1
    · subst heq; rfl
    · have hk' : k₁ ≤ k₂ := by omega
      rw [extendODEJetPrefix_eq_prev sStar Q α b k₂ (by omega), ih hk']

/-- Explicit full ODE Taylor-jet extension `i ↦ b_i` (`KT22 Lemma 15` & `Algorithm 1` Line 5). -/
noncomputable def extendODEJet {F : Type*} [Field F] (sStar : Nat)
    (Q : MvPolynomial DiffVar F) (α : F) (b : Nat → F) (i : Nat) : F :=
  extendODEJetPrefix sStar Q α b (i - sStar) i

/-- On initial orders `i ≤ sStar`, `extendODEJet sStar Q α b i = b i`. -/
theorem extendODEJet_le {F : Type*} [Field F] (sStar : Nat)
    (Q : MvPolynomial DiffVar F) (α : F) (b : Nat → F) {i : Nat} (hi : i ≤ sStar) :
    extendODEJet sStar Q α b i = b i := by
  unfold extendODEJet
  have hsub : i - sStar = 0 := by omega
  rw [hsub]
  rfl

/-- **`KT22 Lemma 15` (Exact ODE Jet Determination from Non-Singular Separant):**
If `UsesVarsUpTo sStar Q`, `evalJetPoint α b (separant sStar Q) ≠ 0`, `compJet Q f = 0`, and
`∀ i ≤ sStar, (iterDeriv i f).eval α = b i`, then for EVERY `i : Nat`,
`(iterDeriv i f).eval α = extendODEJet sStar Q α b i`. -/
theorem ode_higher_derivs_eq_extendODEJet {F : Type*} [Field F] {sStar : Nat}
    {Q : MvPolynomial DiffVar F} (hQ : UsesVarsUpTo sStar Q)
    {α : F} {b : Nat → F} (hSep : evalJetPoint α b (separant sStar Q) ≠ 0)
    {f : Polynomial F} (hODE : compJet Q f = 0)
    (hinit : ∀ i : Nat, i ≤ sStar → (iterDeriv i f).eval α = b i) :
    ∀ i : Nat, (iterDeriv i f).eval α = extendODEJet sStar Q α b i := by
  have hprefix : ∀ (k : Nat) (i : Nat), i ≤ sStar + k →
      (iterDeriv i f).eval α = extendODEJetPrefix sStar Q α b k i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      exact hinit i (by omega)
    | succ k ih =>
      intro i hi
      by_cases hle : i ≤ sStar + k
      · rw [extendODEJetPrefix_eq_prev sStar Q α b k hle]
        exact ih i hle
      · have hi_eq : i = sStar + (k + 1) := by omega
        subst hi_eq
        have hzero_eval :
            (compJet (rittDeriv (k + 1) Q) f).eval α = 0 := by
          rw [← iterDeriv_compJet, hODE, iterDeriv_zero, Polynomial.eval_zero]
        rw [eval_compJet, rittDeriv_eq_separant_mul_add_rittRem sStar (k + 1) Q] at hzero_eval
        unfold evalJetPoint at hzero_eval
        rw [map_add, map_mul, MvPolynomial.eval_X] at hzero_eval
        change evalJetPoint α (fun j => (iterDeriv j f).eval α) (separant sStar Q) *
            (iterDeriv (sStar + (k + 1)) f).eval α +
          evalJetPoint α (fun j => (iterDeriv j f).eval α) (rittRem sStar (k + 1) Q) = 0
          at hzero_eval
        have hS_eq :
            evalJetPoint α (fun j => (iterDeriv j f).eval α) (separant sStar Q) =
              evalJetPoint α b (separant sStar Q) :=
          evalJetPoint_congr_of_usesVarsUpTo (usesVarsUpTo_separant hQ) α hinit
        have hR_eq :
            evalJetPoint α (fun j => (iterDeriv j f).eval α) (rittRem sStar (k + 1) Q) =
              evalJetPoint α (extendODEJetPrefix sStar Q α b k) (rittRem sStar (k + 1) Q) := by
          have hrem_vars := usesVarsUpTo_rittRem hQ (by omega : 1 ≤ k + 1)
          have hsub : sStar + (k + 1) - 1 = sStar + k := by omega
          rw [hsub] at hrem_vars
          exact evalJetPoint_congr_of_usesVarsUpTo hrem_vars α ih
        rw [hS_eq, hR_eq] at hzero_eval
        have hval :
            (iterDeriv (sStar + (k + 1)) f).eval α =
              -evalJetPoint α (extendODEJetPrefix sStar Q α b k) (rittRem sStar (k + 1) Q) /
                evalJetPoint α b (separant sStar Q) := by
          rw [eq_div_iff hSep, mul_comm]
          exact eq_neg_of_add_eq_zero_left hzero_eval
        simp only [extendODEJetPrefix, ↓reduceIte]
        exact hval
  intro i
  unfold extendODEJet
  exact hprefix (i - sStar) i (by omega)

/-- **`KT22 Lemma 15` (Jet Uniqueness Formulation):**
Any two univariate polynomials `f₁, f₂ : Polynomial F` solving `compJet Q f = 0` and sharing initial
derivatives `(iterDeriv i f).eval α = b i` (`0 ≤ i ≤ sStar`) at a non-singular Separant point
`evalJetPoint α b (separant sStar Q) ≠ 0` have identical derivatives of ALL orders at `α`. -/
theorem ode_jet_unique {F : Type*} [Field F] {sStar : Nat}
    {Q : MvPolynomial DiffVar F} (hQ : UsesVarsUpTo sStar Q)
    {α : F} {b : Nat → F} (hSep : evalJetPoint α b (separant sStar Q) ≠ 0)
    {f₁ f₂ : Polynomial F} (hODE₁ : compJet Q f₁ = 0) (hODE₂ : compJet Q f₂ = 0)
    (hinit₁ : ∀ i : Nat, i ≤ sStar → (iterDeriv i f₁).eval α = b i)
    (hinit₂ : ∀ i : Nat, i ≤ sStar → (iterDeriv i f₂).eval α = b i) (i : Nat) :
    (iterDeriv i f₁).eval α = (iterDeriv i f₂).eval α := by
  rw [ode_higher_derivs_eq_extendODEJet hQ hSep hODE₁ hinit₁ i,
    ode_higher_derivs_eq_extendODEJet hQ hSep hODE₂ hinit₂ i]

/-- Explicit `MsgPoly F n` ODE candidate reconstructed from `(α, b_0, ..., b_{s*})`
(`KT22 Algorithm 1` Lines 5–6 with `[KT22-E1]` `s*` index repair). -/
noncomputable def reconstructODEMsgPoly {F : Type*} [Field F] (n sStar : Nat)
    (Q : MvPolynomial DiffVar F) (α : F) (b : Nat → F) : MsgPoly F n :=
  taylorMsgPoly n α (fun i : Fin n => extendODEJet sStar Q α b i.1)

/-- Initial-condition preservation of `reconstructODEMsgPoly`: when `ringChar F = 0 ∨ n ≤ ringChar F`
and `i ≤ sStar` with `i < n`, `(iterDeriv i (msgToPoly (reconstructODEMsgPoly n sStar Q α b))).eval α = b i`. -/
theorem eval_iterDeriv_reconstructODEMsgPoly_le {F : Type*} [Field F] {n sStar : Nat}
    (hchar : ringChar F = 0 ∨ n ≤ ringChar F)
    (Q : MvPolynomial DiffVar F) (α : F) (b : Nat → F)
    {i : Nat} (hi_le : i ≤ sStar) (hi_lt : i < n) :
    (iterDeriv i (msgToPoly (reconstructODEMsgPoly n sStar Q α b))).eval α = b i := by
  unfold reconstructODEMsgPoly
  rw [msgToPoly_taylorMsgPoly, eval_iterDeriv_taylorFromDerivs hchar α _ hi_lt]
  exact extendODEJet_le sStar Q α b hi_le

/-- **`KT22 Lemma 15` + Taylor Reconstruction (`ode_msgPoly_unique`):**
When `ringChar F = 0 ∨ n ≤ ringChar F`, `UsesVarsUpTo sStar Q`, and `evalJetPoint α b (separant sStar Q) ≠ 0`,
any degree-`< n` message polynomial `f : MsgPoly F n` solving `compJet Q (msgToPoly f) = 0` with
`(iterDeriv i (msgToPoly f)).eval α = b i` for all `0 ≤ i ≤ sStar` equals
`reconstructODEMsgPoly n sStar Q α b`. -/
theorem ode_msgPoly_unique {F : Type*} [Field F] {n sStar : Nat}
    (hchar : ringChar F = 0 ∨ n ≤ ringChar F)
    {Q : MvPolynomial DiffVar F} (hQ : UsesVarsUpTo sStar Q)
    {α : F} {b : Nat → F} (hSep : evalJetPoint α b (separant sStar Q) ≠ 0)
    {f : MsgPoly F n} (hODE : compJet Q (msgToPoly f) = 0)
    (hinit : ∀ i : Nat, i ≤ sStar → (iterDeriv i (msgToPoly f)).eval α = b i) :
    f = reconstructODEMsgPoly n sStar Q α b := by
  apply eq_taylorMsgPoly_of_iterDeriv_eval hchar α f
  intro i
  exact ode_higher_derivs_eq_extendODEJet hQ hSep hODE hinit i.1

end SeparantAndUniqueness

end PNP.KT22RittDifferentialAlgebraCore
