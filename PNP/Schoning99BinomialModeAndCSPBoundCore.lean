/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Schoning99KSatWalkCore

/-!
# Schöning's Random Walk: Binomial-Mode Bound, `k`-SAT Success Probability, and CSPs
(`Schoning99BinomialModeAndCSPBoundCore`)

Second module of the formalization of Uwe Schöning, *A probabilistic algorithm for `k`-SAT and
constraint satisfaction problems*, *Proceedings of the 40th Annual IEEE Symposium on Foundations
of Computer Science (FOCS 1999)*, pp. 410–414, `doi:10.1109/sffcs.1999.814612`.

`PNP.Schoning99KSatWalkCore` reduced the walk to path counts of a biased walk on `ℕ`.  This
module turns those counts into the paper's success-probability bounds using only natural-number
arithmetic (no Stirling formula, no analysis):

1. **Section 1 — the binomial-mode inequality.**  If consecutive terms of the expansion of
   `(x + y) ^ s` rise up to index `m` and fall afterwards, then the `m`-th term is at least a
   `1 / (s + 1)` fraction of the whole (`binomial_mode_bound`).
2. **Section 2 — the optimal number of backward steps.**  Writing the probability of a path with
   `j + r` steps towards the solution and `r` steps away as
   `(1 / U) ^ j * Pr[Bin(j + 2r, 1 / (1 + U)) = r]`, the choice `r = ⌊j / (U - 1)⌋` makes `r`
   the mode of that binomial distribution, giving `biased_mode_ineq` and the line-walk bounds
   `exists_line_walk_bound` and `exists_lazy_line_walk_bound`.
3. **Section 3 — averaging over the uniform start** by the exact product formula
   `sum_pow_agree`: `∑ₐ x ^ (n - dist(a, b)) = (x + |β| - 1) ^ n`.
4. **Section 4 — Schöning's theorem for `k`-SAT (`k ≥ 3`).**  For every satisfiable `k`-CNF
   on `n` variables, one run of `3n` steps from a uniformly random assignment succeeds with
   probability at least `(1 / (3n + 1)) * (k / (2 (k - 1))) ^ n`
   (`schoning_success_prob_lower_bound`); for `3`-SAT this is `(3 / 4) ^ n / (3n + 1)`
   (`schoning_three_sat_success_prob`).
5. **Section 5 — constraint satisfaction problems.**  For `n` variables over a domain of `d`
   values and constraints of arity `k`, the walk re-assigns a uniformly chosen variable of a
   violated constraint to a uniformly chosen *different* value.  One run of `6n` steps succeeds
   with probability at least `(1 / ((6n + 1) (3n + 1))) * (k / (d (k - 1))) ^ n`
   (`csp_success_prob_lower_bound`), which is within a polynomial factor of the paper's
   `(d (1 - 1 / k)) ^ (-n)`; binary constraints over three values (such as graph
   `3`-colourability) give `(2 / 3) ^ n` (`three_valued_binary_csp_success_prob`).

## Scope

The polynomial factors are those produced by the elementary mode argument: `3n + 1` for
`k`-SAT, and `(6n + 1) (3n + 1)` for constraint satisfaction problems, where the second factor
and the doubled horizon pay for the steps that leave the distance unchanged (re-assigning a wrong
variable to another wrong value).  The paper's sharper `Θ(n ^ (-1/2))`-type factors obtained
from Stirling's formula are not reproduced.  The requirement `2 ≤ (k - 1) * (d - 1)` excludes
exactly the symmetric case `k = d = 2` (the `2`-SAT walk), treated separately in
`PNP.Schoning99RestartAmpAndSharpnessTheorem`.
-/

set_option autoImplicit false

namespace PNP.Schoning99BinomialModeAndCSPBoundCore

open Finset
open PNP.Schoning99KSatWalkCore

/-! ## Section 1: The binomial-mode inequality -/

/-- The `i`-th term `(s choose i) * x ^ i * y ^ (s - i)` of the binomial expansion of
`(x + y) ^ s`. -/
def binomTerm (x y s i : ℕ) : ℕ := s.choose i * x ^ i * y ^ (s - i)

/-- Consecutive binomial terms rise while `(i + 1) * y ≤ (s - i) * x`. -/
theorem binomTerm_le_succ (x y s i : ℕ) (hi : i < s) (h : (i + 1) * y ≤ (s - i) * x) :
    binomTerm x y s i ≤ binomTerm x y s (i + 1) := by
  unfold binomTerm
  have hc := Nat.choose_succ_right_eq s i
  have hy : y ^ (s - i) = y ^ (s - (i + 1)) * y := by
    rw [← pow_succ]
    congr 1
    omega
  have key : (i + 1) * (s.choose i * x ^ i * y ^ (s - i)) ≤
      (i + 1) * (s.choose (i + 1) * x ^ (i + 1) * y ^ (s - (i + 1))) := by
    calc (i + 1) * (s.choose i * x ^ i * y ^ (s - i))
        = s.choose i * x ^ i * y ^ (s - (i + 1)) * ((i + 1) * y) := by
          rw [hy]
          ring
      _ ≤ s.choose i * x ^ i * y ^ (s - (i + 1)) * ((s - i) * x) := Nat.mul_le_mul_left _ h
      _ = (s.choose (i + 1) * (i + 1)) * x ^ (i + 1) * y ^ (s - (i + 1)) := by
          rw [hc]
          ring
      _ = (i + 1) * (s.choose (i + 1) * x ^ (i + 1) * y ^ (s - (i + 1))) := by ring
  exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos i)

/-- Consecutive binomial terms fall once `(s - i) * x ≤ (i + 1) * y`. -/
theorem binomTerm_succ_le (x y s i : ℕ) (hi : i < s) (h : (s - i) * x ≤ (i + 1) * y) :
    binomTerm x y s (i + 1) ≤ binomTerm x y s i := by
  unfold binomTerm
  have hc := Nat.choose_succ_right_eq s i
  have hy : y ^ (s - i) = y ^ (s - (i + 1)) * y := by
    rw [← pow_succ]
    congr 1
    omega
  have key : (i + 1) * (s.choose (i + 1) * x ^ (i + 1) * y ^ (s - (i + 1))) ≤
      (i + 1) * (s.choose i * x ^ i * y ^ (s - i)) := by
    calc (i + 1) * (s.choose (i + 1) * x ^ (i + 1) * y ^ (s - (i + 1)))
        = (s.choose (i + 1) * (i + 1)) * x ^ (i + 1) * y ^ (s - (i + 1)) := by ring
      _ = s.choose i * x ^ i * y ^ (s - (i + 1)) * ((s - i) * x) := by
          rw [hc]
          ring
      _ ≤ s.choose i * x ^ i * y ^ (s - (i + 1)) * ((i + 1) * y) := Nat.mul_le_mul_left _ h
      _ = (i + 1) * (s.choose i * x ^ i * y ^ (s - i)) := by
          rw [hy]
          ring
  exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos i)

/-- Below a mode index `m`, the binomial terms are bounded by the `m`-th term. -/
theorem binomTerm_le_mode_of_le (x y s m : ℕ) (hm : m ≤ s) (h1 : m * y ≤ (s + 1 - m) * x) :
    ∀ d : ℕ, d ≤ m → binomTerm x y s (m - d) ≤ binomTerm x y s m := by
  intro d
  induction d with
  | zero => intro _; exact le_rfl
  | succ d ih =>
    intro hd
    have hstep : binomTerm x y s (m - (d + 1)) ≤ binomTerm x y s (m - (d + 1) + 1) := by
      apply binomTerm_le_succ x y s (m - (d + 1)) (by omega)
      calc (m - (d + 1) + 1) * y ≤ m * y := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (s + 1 - m) * x := h1
        _ ≤ (s - (m - (d + 1))) * x := Nat.mul_le_mul_right _ (by omega)
    have he : m - (d + 1) + 1 = m - d := by omega
    rw [he] at hstep
    exact hstep.trans (ih (by omega))

/-- Above a mode index `m`, the binomial terms are bounded by the `m`-th term. -/
theorem binomTerm_le_mode_of_ge (x y s m : ℕ) (h2 : (s - m) * x ≤ (m + 1) * y) :
    ∀ d : ℕ, m + d ≤ s → binomTerm x y s (m + d) ≤ binomTerm x y s m := by
  intro d
  induction d with
  | zero => intro _; exact le_rfl
  | succ d ih =>
    intro hd
    have hstep : binomTerm x y s (m + d + 1) ≤ binomTerm x y s (m + d) := by
      apply binomTerm_succ_le x y s (m + d) (by omega)
      calc (s - (m + d)) * x ≤ (s - m) * x := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (m + 1) * y := h2
        _ ≤ (m + d + 1) * y := Nat.mul_le_mul_right _ (by omega)
    exact hstep.trans (ih (by omega))

/-- **Binomial-mode inequality.**  If `m ≤ s` satisfies the two ratio conditions
`m * y ≤ (s + 1 - m) * x` and `(s - m) * x ≤ (m + 1) * y`, then the `m`-th term of the expansion
of `(x + y) ^ s` is its largest term, hence at least a `1 / (s + 1)` fraction of the total. -/
theorem binomial_mode_bound (x y s m : ℕ) (hm : m ≤ s) (h1 : m * y ≤ (s + 1 - m) * x)
    (h2 : (s - m) * x ≤ (m + 1) * y) : (x + y) ^ s ≤ (s + 1) * binomTerm x y s m := by
  rw [add_pow]
  calc ∑ i ∈ range (s + 1), x ^ i * y ^ (s - i) * (s.choose i)
      ≤ ∑ _i ∈ range (s + 1), binomTerm x y s m := by
        refine Finset.sum_le_sum fun i hi => ?_
        have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hle : binomTerm x y s i ≤ binomTerm x y s m := by
          rcases le_total i m with him | hmi
          · have := binomTerm_le_mode_of_le x y s m hm h1 (m - i) (by omega)
            rwa [show m - (m - i) = i by omega] at this
          · have := binomTerm_le_mode_of_ge x y s m h2 (i - m) (by omega)
            rwa [show m + (i - m) = i by omega] at this
        calc x ^ i * y ^ (s - i) * s.choose i = binomTerm x y s i := by
              unfold binomTerm
              ring
          _ ≤ binomTerm x y s m := hle
    _ = (s + 1) * binomTerm x y s m := by simp

/-! ## Section 2: The optimal number of backward steps -/

/-- **Mode inequality for the biased walk.**  If `r * (U - 1) ≤ j < (r + 1) * (U - 1)`, then `r`
is the mode of the binomial distribution with `j + 2r` trials and success probability
`1 / (1 + U)`, so `(1 + U) ^ (j + 2r) ≤ (j + 2r + 1) * (j + 2r choose r) * U ^ (j + r)`. -/
theorem biased_mode_ineq (U j r : ℕ) (hU : 1 ≤ U) (hr1 : r * (U - 1) ≤ j)
    (hr2 : j < (r + 1) * (U - 1)) :
    (1 + U) ^ (j + 2 * r) ≤ (j + 2 * r + 1) * ((j + 2 * r).choose r * U ^ (j + r)) := by
  obtain ⟨V, rfl⟩ : ∃ V, U = V + 1 := ⟨U - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hr1 hr2
  have e1 : r * (V + 1) = r * V + r := by ring
  have e2 : (r + 1) * (V + 1) = (r + 1) * V + r + 1 := by ring
  have hs1 : j + 2 * r + 1 - r = j + r + 1 := by omega
  have hsub : j + 2 * r - r = j + r := by omega
  have c1 : r * (V + 1) ≤ (j + 2 * r + 1 - r) * 1 := by
    rw [hs1, e1]
    omega
  have c2 : (j + 2 * r - r) * 1 ≤ (r + 1) * (V + 1) := by
    rw [hsub, e2]
    omega
  have h := binomial_mode_bound 1 (V + 1) (j + 2 * r) r (by omega) c1 c2
  simpa [binomTerm, hsub] using h

/-- For `U ≥ 2` the index `r = ⌊j / (U - 1)⌋` satisfies the mode conditions and is at most `j`. -/
theorem exists_mode_index (U j : ℕ) (hU : 2 ≤ U) :
    ∃ r : ℕ, r ≤ j ∧ r * (U - 1) ≤ j ∧ j < (r + 1) * (U - 1) := by
  refine ⟨j / (U - 1), Nat.div_le_self j (U - 1), Nat.div_mul_le_self j (U - 1), ?_⟩
  have h := Nat.lt_div_mul_add (a := j) (b := U - 1) (by omega)
  calc j < j / (U - 1) * (U - 1) + (U - 1) := h
    _ = (j / (U - 1) + 1) * (U - 1) := by ring

/-- **Line-walk bound.**  For the biased walk with one way down and `U ≥ 2` ways up, there is a
horizon `M ≤ 3j` at which a fraction of at least `(1 / (M + 1)) * (1 / U) ^ j` of the choice
sequences reaches `0` from `j`. -/
theorem exists_line_walk_bound (U j : ℕ) (hU : 2 ≤ U) :
    ∃ M : ℕ, M ≤ 3 * j ∧ (1 + U) ^ M ≤ (M + 1) * U ^ j * lineCount 0 U M j := by
  obtain ⟨r, hrj, hr1, hr2⟩ := exists_mode_index U j hU
  refine ⟨j + 2 * r, by omega, ?_⟩
  have hmode := biased_mode_ineq U j r (by omega) hr1 hr2
  have hpath := choose_mul_pow_le_lineCount U (j + 2 * r) j r rfl
  calc (1 + U) ^ (j + 2 * r) ≤ (j + 2 * r + 1) * ((j + 2 * r).choose r * U ^ (j + r)) := hmode
    _ = (j + 2 * r + 1) * U ^ j * ((j + 2 * r).choose r * U ^ r) := by
        rw [pow_add]
        ring
    _ ≤ (j + 2 * r + 1) * U ^ j * lineCount 0 U (j + 2 * r) j := Nat.mul_le_mul_left _ hpath

/-- **Lazy line-walk bound.**  For the lazy biased walk with one way down, `T ≤ 1 + U` ways to
stay and `U ≥ 2` ways up, there are a horizon `s ≤ 6j` and a number `M ≤ 3j` of genuine moves
such that a fraction of at least `(1 / ((s + 1) (M + 1))) * (1 / U) ^ j` of the choice sequences
of length `s` reaches `0` from `j`.  The number of genuine moves is chosen as the mode of a
second binomial distribution, with `s` trials and success probability `(1 + U) / (1 + T + U)`. -/
theorem exists_lazy_line_walk_bound (T U j : ℕ) (hU : 2 ≤ U) (hT : T ≤ 1 + U) :
    ∃ s M : ℕ, s ≤ 6 * j ∧ M ≤ 3 * j ∧
      (1 + T + U) ^ s ≤ (s + 1) * (M + 1) * U ^ j * lineCount T U s j := by
  obtain ⟨r, hrj, hr1, hr2⟩ := exists_mode_index U j hU
  obtain ⟨M, hM⟩ : ∃ M, M = j + 2 * r := ⟨_, rfl⟩
  obtain ⟨q, hq1, hq2⟩ : ∃ q, q * (1 + U) ≤ M * T ∧ M * T < q * (1 + U) + (1 + U) :=
    ⟨M * T / (1 + U), Nat.div_mul_le_self _ _, Nat.lt_div_mul_add (by omega)⟩
  have hqM : q ≤ M := by
    have h : q * (1 + U) ≤ M * (1 + U) := hq1.trans (Nat.mul_le_mul_left _ hT)
    exact Nat.le_of_mul_le_mul_right h (by omega)
  refine ⟨M + q, M, by omega, by omega, ?_⟩
  have hmode1 : (1 + U) ^ M ≤ (M + 1) * (M.choose r * U ^ (j + r)) := by
    rw [hM]
    exact biased_mode_ineq U j r (by omega) hr1 hr2
  have hsub1 : M + q + 1 - M = q + 1 := by omega
  have hsub2 : M + q - M = q := by omega
  have hmode2 : (1 + U + T) ^ (M + q) ≤ (M + q + 1) * binomTerm (1 + U) T (M + q) M := by
    apply binomial_mode_bound (1 + U) T (M + q) M (by omega)
    · rw [hsub1]
      have e : (q + 1) * (1 + U) = q * (1 + U) + (1 + U) := by ring
      rw [e]
      exact le_of_lt hq2
    · rw [hsub2]
      calc q * (1 + U) ≤ M * T := hq1
        _ ≤ (M + 1) * T := Nat.mul_le_mul_right _ (by omega)
  have hpath : M.choose r * U ^ r ≤ lineCount 0 U M j := by
    rw [hM]
    exact choose_mul_pow_le_lineCount U (j + 2 * r) j r rfl
  have hlayer := lazy_layer_le_lineCount T U (M + q) M j
  rw [hsub2] at hlayer
  unfold binomTerm at hmode2
  rw [hsub2] at hmode2
  calc (1 + T + U) ^ (M + q) = (1 + U + T) ^ (M + q) := by ring
    _ ≤ (M + q + 1) * ((M + q).choose M * (1 + U) ^ M * T ^ q) := hmode2
    _ ≤ (M + q + 1) * ((M + q).choose M * ((M + 1) * (M.choose r * U ^ (j + r))) * T ^ q) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmode1))
    _ = (M + q + 1) * (M + 1) * U ^ j * ((M + q).choose M * T ^ q * (M.choose r * U ^ r)) := by
        rw [pow_add]
        ring
    _ ≤ (M + q + 1) * (M + 1) * U ^ j * ((M + q).choose M * T ^ q * lineCount 0 U M j) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpath)
    _ ≤ (M + q + 1) * (M + 1) * U ^ j * lineCount T U (M + q) j :=
        Nat.mul_le_mul_left _ hlayer

/-! ## Section 3: Averaging over the uniform start -/

/-- **Exact averaging identity.**  Summing `x ^ (number of coordinates agreeing with b)` over all
`n`-tuples with entries in a finite type `β` gives `(x + |β| - 1) ^ n`: each coordinate
independently agrees in one way and disagrees in `|β| - 1` ways. -/
theorem sum_pow_agree {n : ℕ} {β : Type} [Fintype β] [DecidableEq β] (b : Fin n → β) (x : ℕ) :
    ∑ a : Fin n → β, x ^ (n - hammingDist a b) = (x + (Fintype.card β - 1)) ^ n := by
  have hterm : ∀ a : Fin n → β,
      x ^ (n - hammingDist a b) = ∏ i : Fin n, (if a i = b i then x else 1) := by
    intro a
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, card_agree_eq]
  have hinner : ∀ i : Fin n, ∑ v : β, (if v = b i then x else 1) = x + (Fintype.card β - 1) := by
    intro i
    rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
    simp [Finset.card_univ]
  calc ∑ a : Fin n → β, x ^ (n - hammingDist a b)
      = ∑ a : Fin n → β, ∏ i : Fin n, (if a i = b i then x else 1) :=
        Finset.sum_congr rfl fun a _ => hterm a
    _ = ∏ i : Fin n, ∑ v : β, (if v = b i then x else 1) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = (x + (Fintype.card β - 1)) ^ n := by
        rw [Finset.prod_congr rfl fun i _ => hinner i]
        simp

/-- **From counts to probabilities.**  A cross-multiplied counting bound
`num * total ≤ poly * den * successes` yields the probability bound
`(1 / poly) * (num / den) ≤ successes / total`. -/
theorem prob_bound_of_count_bound {S P Num Den Tot : ℚ} (hP : 0 < P) (hDen : 0 < Den)
    (hTot : 0 < Tot) (h : Num * Tot ≤ P * Den * S) : (1 / P) * (Num / Den) ≤ S / Tot := by
  rw [le_div_iff₀ hTot]
  have hE : 1 / P * (Num / Den) * Tot = Num * Tot / (P * Den) := by
    field_simp
  rw [hE, div_le_iff₀ (mul_pos hP hDen)]
  calc Num * Tot ≤ P * Den * S := h
    _ = S * (P * Den) := by ring

/-! ## Section 4: Schöning's theorem for `k`-SAT -/

section KSat

variable {k n : ℕ}

/-- **Per-start bound.**  For `k ≥ 3`, if `aStar` satisfies `φ` then from every start `a` the
`3n`-step walk succeeds along at least a `(1 / (3n + 1)) * (1 / (k - 1)) ^ dist(a, aStar)`
fraction of the `k ^ (3n)` choice sequences. -/
theorem pow_le_walkSuccCount_three_n (hk : 3 ≤ k) (φ : KCNF k n) (aStar : Assign n)
    (hs : evalKCNF φ aStar = true) (a : Assign n) :
    k ^ (3 * n) ≤
      (3 * n + 1) * (k - 1) ^ hammingDist a aStar * walkSuccCount φ (3 * n) a := by
  have hj : hammingDist a aStar ≤ n := hammingDist_le a aStar
  obtain ⟨M, hM, hbound⟩ := exists_line_walk_bound (k - 1) (hammingDist a aStar) (by omega)
  have hk1 : 1 + (k - 1) = k := by omega
  rw [hk1] at hbound
  have hline := lineCount_le_walkSuccCount (by omega) φ aStar hs M (hammingDist a aStar) a le_rfl
  have hmono : k ^ (3 * n - M) * walkSuccCount φ M a ≤ walkSuccCount φ (3 * n) a := by
    have h := pow_mul_hitCount_le (evalKCNF φ) (schoningStep φ) M (3 * n - M) a
    rw [Fintype.card_fin, show M + (3 * n - M) = 3 * n by omega] at h
    exact h
  calc k ^ (3 * n) = k ^ (3 * n - M) * k ^ M := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ k ^ (3 * n - M) *
          ((M + 1) * (k - 1) ^ hammingDist a aStar * lineCount 0 (k - 1) M (hammingDist a aStar)) :=
        Nat.mul_le_mul_left _ hbound
    _ ≤ k ^ (3 * n - M) * ((M + 1) * (k - 1) ^ hammingDist a aStar * walkSuccCount φ M a) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hline)
    _ = (M + 1) * (k - 1) ^ hammingDist a aStar * (k ^ (3 * n - M) * walkSuccCount φ M a) := by
        ring
    _ ≤ (M + 1) * (k - 1) ^ hammingDist a aStar * walkSuccCount φ (3 * n) a :=
        Nat.mul_le_mul_left _ hmono
    _ ≤ (3 * n + 1) * (k - 1) ^ hammingDist a aStar * walkSuccCount φ (3 * n) a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- **Schöning's theorem, counting form.**  For `k ≥ 3` and every satisfiable `k`-CNF `φ` on
`n` variables, among the `2 ^ n * k ^ (3n)` sample points (initial assignment, choice sequence)
of a `3n`-step run, the number of successful ones satisfies
`k ^ n * k ^ (3n) ≤ (3n + 1) * (k - 1) ^ n * successes`. -/
theorem schoning_success_count_lower_bound (hk : 3 ≤ k) (φ : KCNF k n) (hsat : Satisfiable φ) :
    k ^ n * k ^ (3 * n) ≤ (3 * n + 1) * (k - 1) ^ n * schoningSuccessCount φ (3 * n) := by
  obtain ⟨aStar, hs⟩ := hsat
  rw [schoningSuccessCount_eq_sum, Finset.mul_sum]
  have havg := sum_pow_agree (β := Bool) aStar (k - 1)
  have hk' : k - 1 + (Fintype.card Bool - 1) = k := by
    rw [Fintype.card_bool]
    omega
  rw [hk'] at havg
  calc k ^ n * k ^ (3 * n) = ∑ a : Assign n, (k - 1) ^ (n - hammingDist a aStar) * k ^ (3 * n) := by
        rw [← Finset.sum_mul, havg]
    _ ≤ ∑ a : Assign n, (3 * n + 1) * (k - 1) ^ n * walkSuccCount φ (3 * n) a := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hb := pow_le_walkSuccCount_three_n hk φ aStar hs a
        have hd := hammingDist_le a aStar
        have hpow : (k - 1) ^ n =
            (k - 1) ^ (n - hammingDist a aStar) * (k - 1) ^ hammingDist a aStar := by
          rw [← pow_add]
          congr 1
          omega
        calc (k - 1) ^ (n - hammingDist a aStar) * k ^ (3 * n)
            ≤ (k - 1) ^ (n - hammingDist a aStar) *
                ((3 * n + 1) * (k - 1) ^ hammingDist a aStar * walkSuccCount φ (3 * n) a) :=
              Nat.mul_le_mul_left _ hb
          _ = (3 * n + 1) * (k - 1) ^ n * walkSuccCount φ (3 * n) a := by
              rw [hpow]
              ring

/-- **Schöning's theorem (FOCS 1999) for `k`-SAT.**  For `k ≥ 3` and every satisfiable `k`-CNF
formula on `n` variables, a single run of the random walk — uniformly random initial assignment
followed by `3n` repair steps — finds a satisfying assignment with probability at least
`(1 / (3n + 1)) * (k / (2 (k - 1))) ^ n`.  Repeating the run on the order of
`(2 (k - 1) / k) ^ n` times (up to the polynomial factor) therefore finds one with constant
probability. -/
theorem schoning_success_prob_lower_bound (hk : 3 ≤ k) (φ : KCNF k n) (hsat : Satisfiable φ) :
    (1 / (3 * (n : ℚ) + 1)) * ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n ≤
      schoningSuccessProb φ (3 * n) := by
  have hcount := schoning_success_count_lower_bound hk φ hsat
  have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hcast : (k : ℚ) ^ n * (k : ℚ) ^ (3 * n) ≤
      (3 * (n : ℚ) + 1) * ((k : ℚ) - 1) ^ n * (schoningSuccessCount φ (3 * n) : ℚ) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hcount
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at h
    exact h
  have h := prob_bound_of_count_bound (S := (schoningSuccessCount φ (3 * n) : ℚ))
    (P := 3 * (n : ℚ) + 1) (Num := (k : ℚ) ^ n) (Den := (2 : ℚ) ^ n * ((k : ℚ) - 1) ^ n)
    (Tot := (2 : ℚ) ^ n * (k : ℚ) ^ (3 * n)) (by positivity)
    (mul_pos (by positivity) (pow_pos hk1 n)) (by positivity) (by
      calc (k : ℚ) ^ n * ((2 : ℚ) ^ n * (k : ℚ) ^ (3 * n))
          = (2 : ℚ) ^ n * ((k : ℚ) ^ n * (k : ℚ) ^ (3 * n)) := by ring
        _ ≤ (2 : ℚ) ^ n * ((3 * (n : ℚ) + 1) * ((k : ℚ) - 1) ^ n *
              (schoningSuccessCount φ (3 * n) : ℚ)) :=
            mul_le_mul_of_nonneg_left hcast (by positivity)
        _ = (3 * (n : ℚ) + 1) * ((2 : ℚ) ^ n * ((k : ℚ) - 1) ^ n) *
              (schoningSuccessCount φ (3 * n) : ℚ) := by ring)
  unfold schoningSuccessProb
  rw [div_pow, mul_pow]
  exact h

/-- **Schöning's bound for `3`-SAT.**  Every satisfiable `3`-CNF on `n` variables is solved by
one `3n`-step run with probability at least `(3 / 4) ^ n / (3n + 1)`, the source of the
`(4 / 3) ^ n` running time (up to polynomial factors). -/
theorem schoning_three_sat_success_prob (φ : KCNF 3 n) (hsat : Satisfiable φ) :
    (1 / (3 * (n : ℚ) + 1)) * ((3 : ℚ) / 4) ^ n ≤ schoningSuccessProb φ (3 * n) := by
  have h := schoning_success_prob_lower_bound (le_refl 3) φ hsat
  norm_num at h ⊢
  exact h

end KSat

/-! ## Section 5: Constraint satisfaction problems -/

/-- An assignment of one of `d` values to each of `n` variables. -/
abbrev CSPAssign (d n : ℕ) : Type := Fin n → Fin d

/-- A constraint of arity `k` over `n` variables with `d` values: the `k` variables it reads
(`scope`, in order) and the Boolean test `allowed` on the tuple of their values. -/
structure Constraint (k d n : ℕ) where
  scope : Fin k → Fin n
  allowed : (Fin k → Fin d) → Bool

/-- A constraint satisfaction instance: a finite list of arity-`k` constraints. -/
abbrev CSP (k d n : ℕ) : Type := List (Constraint k d n)

variable {k d n : ℕ}

/-- A constraint holds under `a` when the values `a` gives to its scope pass its test. -/
def Constraint.holds (C : Constraint k d n) (a : CSPAssign d n) : Bool :=
  C.allowed fun i => a (C.scope i)

/-- An instance is satisfied by `a` when every constraint holds. -/
def evalCSP (ψ : CSP k d n) (a : CSPAssign d n) : Bool := ψ.all fun C => C.holds a

/-- An instance is satisfiable when some assignment satisfies it. -/
def CSPSatisfiable (ψ : CSP k d n) : Prop := ∃ a : CSPAssign d n, evalCSP ψ a = true

/-- An instance is satisfied exactly when each of its constraints holds. -/
theorem evalCSP_eq_true_iff (ψ : CSP k d n) (a : CSPAssign d n) :
    evalCSP ψ a = true ↔ ∀ C ∈ ψ, C.holds a = true := by
  simp [evalCSP]

/-- The deterministic constraint selector: the first violated constraint in list order. -/
def pickViolated (ψ : CSP k d n) (a : CSPAssign d n) : Option (Constraint k d n) :=
  ψ.find? fun C => !C.holds a

/-- The selector returns `none` exactly on satisfying assignments. -/
theorem pickViolated_eq_none_iff (ψ : CSP k d n) (a : CSPAssign d n) :
    pickViolated ψ a = none ↔ evalCSP ψ a = true := by
  simp [pickViolated, evalCSP]

/-- A selected constraint belongs to the instance and is violated. -/
theorem pickViolated_some {ψ : CSP k d n} {a : CSPAssign d n} {C : Constraint k d n}
    (h : pickViolated ψ a = some C) : C ∈ ψ ∧ C.holds a = false := by
  unfold pickViolated at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-- The `c`-th of the `d - 1` values different from `v`, in increasing order (skipping `v`). -/
def otherVal (v : Fin d) (c : Fin (d - 1)) : Fin d :=
  if c.val < v.val then ⟨c.val, by have := c.isLt; omega⟩
  else ⟨c.val + 1, by have := c.isLt; omega⟩

/-- `otherVal v` never returns `v` itself. -/
theorem otherVal_ne (v : Fin d) (c : Fin (d - 1)) : otherVal v c ≠ v := by
  intro h
  have hv := congrArg Fin.val h
  unfold otherVal at hv
  split_ifs at hv with hlt
  · simp only at hv
    omega
  · simp only at hv
    omega

/-- Every value different from `v` is `otherVal v c` for some index `c`. -/
theorem exists_otherVal_eq (v u : Fin d) (h : u ≠ v) : ∃ c : Fin (d - 1), otherVal v c = u := by
  have hne : u.val ≠ v.val := fun e => h (Fin.ext e)
  have hu := u.isLt
  have hv := v.isLt
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨⟨u.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp [otherVal, hlt]
  · refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hnot : ¬ (u.val - 1 < v.val) := by omega
    simp only [otherVal, hnot, ↓reduceIte]
    omega

/-- One step of the walk for constraint satisfaction: in the selected violated constraint, take
the variable in scope position `c.1` and re-assign it to the `c.2`-th value different from its
current value.  There are `k * (d - 1)` equally likely choices. -/
def cspStep (ψ : CSP k d n) (a : CSPAssign d n) (c : Fin k × Fin (d - 1)) : CSPAssign d n :=
  match pickViolated ψ a with
  | none => a
  | some C => Function.update a (C.scope c.1) (otherVal (a (C.scope c.1)) c.2)

/-- The walk for constraint satisfaction on an explicit sample point: initial assignment `a₀`
and choice sequence `w`, halting as soon as the instance is satisfied. -/
def cspWalk (ψ : CSP k d n) (s : ℕ) (w : Fin s → Fin k × Fin (d - 1)) (a₀ : CSPAssign d n) :
    CSPAssign d n :=
  runWalk (evalCSP ψ) (cspStep ψ) s w a₀

/-- The number of choice sequences along which the walk from `a` satisfies the instance within
`s` steps. -/
def cspWalkSuccCount (ψ : CSP k d n) (s : ℕ) (a : CSPAssign d n) : ℕ :=
  hitCount (evalCSP ψ) (cspStep ψ) s a

/-- The number of sample points (initial assignment, choice sequence) for which the walk
satisfies the instance within `s` steps. -/
def cspSuccessCount (ψ : CSP k d n) (s : ℕ) : ℕ :=
  (univ.filter fun p : CSPAssign d n × (Fin s → Fin k × Fin (d - 1)) =>
    evalCSP ψ (cspWalk ψ s p.2 p.1) = true).card

/-- The sample space of one run has exactly `d ^ n * (k * (d - 1)) ^ s` points. -/
theorem card_csp_sample_space (k d n s : ℕ) :
    Fintype.card (CSPAssign d n × (Fin s → Fin k × Fin (d - 1))) =
      d ^ n * (k * (d - 1)) ^ s := by
  simp

/-- The exact success probability of one run with horizon `s`, under the uniform distribution on
initial assignments and choice sequences. -/
def cspSuccessProb (ψ : CSP k d n) (s : ℕ) : ℚ :=
  (cspSuccessCount ψ s : ℚ) / ((d : ℚ) ^ n * ((k : ℚ) * ((d : ℚ) - 1)) ^ s)

/-- The success count splits as a sum over the initial assignment of the per-start counts. -/
theorem cspSuccessCount_eq_sum (ψ : CSP k d n) (s : ℕ) :
    cspSuccessCount ψ s = ∑ a : CSPAssign d n, cspWalkSuccCount ψ s a := by
  unfold cspSuccessCount cspWalkSuccCount hitCount tallyCount cspWalk
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- On a violating assignment the step re-assigns a scope variable of a violated constraint. -/
theorem cspStep_of_unsat (ψ : CSP k d n) (a : CSPAssign d n) (h : evalCSP ψ a = false) :
    ∃ C ∈ ψ, C.holds a = false ∧ ∀ c : Fin k × Fin (d - 1),
      cspStep ψ a c = Function.update a (C.scope c.1) (otherVal (a (C.scope c.1)) c.2) := by
  cases hp : pickViolated ψ a with
  | none =>
    rw [(pickViolated_eq_none_iff ψ a).mp hp] at h
    cases h
  | some C =>
    obtain ⟨hmem, hfalse⟩ := pickViolated_some hp
    exact ⟨C, hmem, hfalse, fun c => by simp [cspStep, hp]⟩

/-- A constraint violated by `a` but satisfied by `aStar` reads a variable on which they differ. -/
theorem exists_disagreeing_scope (C : Constraint k d n) (a aStar : CSPAssign d n)
    (ha : C.holds a = false) (hs : C.holds aStar = true) :
    ∃ i : Fin k, a (C.scope i) ≠ aStar (C.scope i) := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have heq : (fun i => a (C.scope i)) = fun i => aStar (C.scope i) := funext hcon
  unfold Constraint.holds at ha hs
  rw [heq, hs] at ha
  cases ha

/-- **One-step dominance for constraint satisfaction.**  At an assignment `a` violating `ψ`,
relative to a solution `aStar`: one of the `k * (d - 1)` choices (the right variable, the right
value) lowers the Hamming distance by one, the `d - 2` choices re-assigning that same variable to
a wrong value do not raise it, and no choice raises it by more than one. -/
theorem cspStep_dominance (hd : 2 ≤ d) (ψ : CSP k d n) (aStar : CSPAssign d n)
    (hs : evalCSP ψ aStar = true) (a : CSPAssign d n) (ha : evalCSP ψ a = false) :
    ∃ (c₀ : Fin k × Fin (d - 1)) (S : Finset (Fin k × Fin (d - 1))), c₀ ∉ S ∧ S.card = d - 2 ∧
      hammingDist (cspStep ψ a c₀) aStar + 1 ≤ hammingDist a aStar ∧
      (∀ c ∈ S, hammingDist (cspStep ψ a c) aStar ≤ hammingDist a aStar) ∧
      ∀ c, hammingDist (cspStep ψ a c) aStar ≤ hammingDist a aStar + 1 := by
  obtain ⟨C, hmem, hfalse, hstep⟩ := cspStep_of_unsat ψ a ha
  obtain ⟨i₀, hi₀⟩ := exists_disagreeing_scope C a aStar hfalse
    ((evalCSP_eq_true_iff ψ aStar).mp hs C hmem)
  obtain ⟨v₀, hv₀⟩ := exists_otherVal_eq (a (C.scope i₀)) (aStar (C.scope i₀)) (Ne.symm hi₀)
  refine ⟨(i₀, v₀), ({i₀} : Finset (Fin k)) ×ˢ (univ.erase v₀), ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [Finset.card_product, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  · rw [hstep]
    exact le_of_eq (hammingDist_update_of_ne_of_eq a aStar _ _ hi₀ hv₀)
  · intro c hc
    rw [Finset.mem_product, Finset.mem_singleton] at hc
    rw [hstep, hc.1]
    exact hammingDist_update_le_of_ne a aStar _ _ hi₀
  · intro c
    rw [hstep]
    exact hammingDist_update_le a aStar _ _

/-- The alphabet of `k * (d - 1)` choices splits as one good choice, `d - 2` lazy choices and
`(k - 1) * (d - 1)` remaining choices. -/
theorem csp_choice_card (hk : 1 ≤ k) (hd : 2 ≤ d) :
    k * (d - 1) = 1 + (d - 2) + (k - 1) * (d - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have e1 : d' + 2 - 1 = d' + 1 := by omega
  have e2 : d' + 2 - 2 = d' := by omega
  have e3 : k' + 1 - 1 = k' := by omega
  rw [e1, e2, e3]
  ring

/-- **Coupling for constraint satisfaction.**  From a start within Hamming distance `j` of a
solution, the walk succeeds within `s` steps along at least as many choice sequences as the lazy
biased line walk with `d - 2` ways to stay and `(k - 1) * (d - 1)` ways up reaches `0` from `j`. -/
theorem lineCount_le_cspWalkSuccCount (hk : 1 ≤ k) (hd : 2 ≤ d) (ψ : CSP k d n)
    (aStar : CSPAssign d n) (hs : evalCSP ψ aStar = true) (s j : ℕ) (a : CSPAssign d n)
    (hj : hammingDist a aStar ≤ j) :
    lineCount (d - 2) ((k - 1) * (d - 1)) s j ≤ cspWalkSuccCount ψ s a := by
  refine lineCount_le_hitCount (evalCSP ψ) (cspStep ψ) (fun a => hammingDist a aStar)
    (d - 2) ((k - 1) * (d - 1)) ?_ ?_ ?_ s j a hj
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact csp_choice_card hk hd
  · intro b hb
    rw [(hammingDist_eq_zero_iff b aStar).mp hb]
    exact hs
  · exact fun b hb => cspStep_dominance hd ψ aStar hs b hb

/-- **Per-start bound for constraint satisfaction.**  If `(k - 1) * (d - 1) ≥ 2` and `aStar`
solves `ψ`, then from every start `a` the `6n`-step walk succeeds along at least a
`(1 / ((6n + 1) (3n + 1))) * (1 / ((k - 1) (d - 1))) ^ dist(a, aStar)` fraction of the choice
sequences. -/
theorem pow_le_cspWalkSuccCount_six_n (hk : 1 ≤ k) (hd : 2 ≤ d) (hU : 2 ≤ (k - 1) * (d - 1))
    (ψ : CSP k d n) (aStar : CSPAssign d n) (hs : evalCSP ψ aStar = true) (a : CSPAssign d n) :
    (k * (d - 1)) ^ (6 * n) ≤
      (6 * n + 1) * (3 * n + 1) * ((k - 1) * (d - 1)) ^ hammingDist a aStar *
        cspWalkSuccCount ψ (6 * n) a := by
  have hj : hammingDist a aStar ≤ n := hammingDist_le a aStar
  have hT : d - 2 ≤ 1 + (k - 1) * (d - 1) := by
    have hk2 : 1 ≤ k - 1 := by
      by_contra hcon
      have : k - 1 = 0 := by omega
      rw [this] at hU
      omega
    calc d - 2 ≤ 1 * (d - 1) := by omega
      _ ≤ (k - 1) * (d - 1) := Nat.mul_le_mul_right _ hk2
      _ ≤ 1 + (k - 1) * (d - 1) := Nat.le_add_left _ _
  obtain ⟨s, M, hs6, hM, hbound⟩ :=
    exists_lazy_line_walk_bound (d - 2) ((k - 1) * (d - 1)) (hammingDist a aStar) hU hT
  rw [← csp_choice_card hk hd] at hbound
  have hline := lineCount_le_cspWalkSuccCount hk hd ψ aStar hs s (hammingDist a aStar) a le_rfl
  have hmono : (k * (d - 1)) ^ (6 * n - s) * cspWalkSuccCount ψ s a ≤
      cspWalkSuccCount ψ (6 * n) a := by
    have h := pow_mul_hitCount_le (evalCSP ψ) (cspStep ψ) s (6 * n - s) a
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      show s + (6 * n - s) = 6 * n by omega] at h
    exact h
  have hpoly : (s + 1) * (M + 1) ≤ (6 * n + 1) * (3 * n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc (k * (d - 1)) ^ (6 * n) = (k * (d - 1)) ^ (6 * n - s) * (k * (d - 1)) ^ s := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ (k * (d - 1)) ^ (6 * n - s) *
          ((s + 1) * (M + 1) * ((k - 1) * (d - 1)) ^ hammingDist a aStar *
            lineCount (d - 2) ((k - 1) * (d - 1)) s (hammingDist a aStar)) :=
        Nat.mul_le_mul_left _ hbound
    _ ≤ (k * (d - 1)) ^ (6 * n - s) *
          ((s + 1) * (M + 1) * ((k - 1) * (d - 1)) ^ hammingDist a aStar *
            cspWalkSuccCount ψ s a) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hline)
    _ = (s + 1) * (M + 1) * ((k - 1) * (d - 1)) ^ hammingDist a aStar *
          ((k * (d - 1)) ^ (6 * n - s) * cspWalkSuccCount ψ s a) := by ring
    _ ≤ (s + 1) * (M + 1) * ((k - 1) * (d - 1)) ^ hammingDist a aStar *
          cspWalkSuccCount ψ (6 * n) a := Nat.mul_le_mul_left _ hmono
    _ ≤ (6 * n + 1) * (3 * n + 1) * ((k - 1) * (d - 1)) ^ hammingDist a aStar *
          cspWalkSuccCount ψ (6 * n) a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpoly)

/-- **Schöning's theorem for constraint satisfaction, counting form.**  If
`(k - 1) * (d - 1) ≥ 2` and `ψ` is satisfiable, then among the `d ^ n * (k (d - 1)) ^ (6n)`
sample points of a `6n`-step run the successful ones satisfy
`(k (d - 1)) ^ n * (k (d - 1)) ^ (6n) ≤ (6n + 1) (3n + 1) * ((k - 1) (d - 1)) ^ n * successes`. -/
theorem csp_success_count_lower_bound (hk : 1 ≤ k) (hd : 2 ≤ d) (hU : 2 ≤ (k - 1) * (d - 1))
    (ψ : CSP k d n) (hsat : CSPSatisfiable ψ) :
    (k * (d - 1)) ^ n * (k * (d - 1)) ^ (6 * n) ≤
      (6 * n + 1) * (3 * n + 1) * ((k - 1) * (d - 1)) ^ n * cspSuccessCount ψ (6 * n) := by
  obtain ⟨aStar, hs⟩ := hsat
  rw [cspSuccessCount_eq_sum, Finset.mul_sum]
  have havg := sum_pow_agree (β := Fin d) aStar ((k - 1) * (d - 1))
  have hk' : (k - 1) * (d - 1) + (Fintype.card (Fin d) - 1) = k * (d - 1) := by
    rw [Fintype.card_fin]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [hk'] at havg
  calc (k * (d - 1)) ^ n * (k * (d - 1)) ^ (6 * n)
      = ∑ a : CSPAssign d n,
          ((k - 1) * (d - 1)) ^ (n - hammingDist a aStar) * (k * (d - 1)) ^ (6 * n) := by
        rw [← Finset.sum_mul, havg]
    _ ≤ ∑ a : CSPAssign d n,
          (6 * n + 1) * (3 * n + 1) * ((k - 1) * (d - 1)) ^ n * cspWalkSuccCount ψ (6 * n) a := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hb := pow_le_cspWalkSuccCount_six_n hk hd hU ψ aStar hs a
        have hdist := hammingDist_le a aStar
        have hpow : ((k - 1) * (d - 1)) ^ n =
            ((k - 1) * (d - 1)) ^ (n - hammingDist a aStar) *
              ((k - 1) * (d - 1)) ^ hammingDist a aStar := by
          rw [← pow_add]
          congr 1
          omega
        calc ((k - 1) * (d - 1)) ^ (n - hammingDist a aStar) * (k * (d - 1)) ^ (6 * n)
            ≤ ((k - 1) * (d - 1)) ^ (n - hammingDist a aStar) *
                ((6 * n + 1) * (3 * n + 1) * ((k - 1) * (d - 1)) ^ hammingDist a aStar *
                  cspWalkSuccCount ψ (6 * n) a) := Nat.mul_le_mul_left _ hb
          _ = (6 * n + 1) * (3 * n + 1) * ((k - 1) * (d - 1)) ^ n *
                cspWalkSuccCount ψ (6 * n) a := by
              rw [hpow]
              ring

/-- **Schöning's theorem (FOCS 1999) for constraint satisfaction problems.**  Consider `n`
variables over `d ≥ 2` values and constraints of arity `k`, with `(k - 1) * (d - 1) ≥ 2`
(everything except the `2`-SAT case `k = d = 2`).  For every satisfiable instance, a single run —
uniformly random initial assignment followed by `6n` repair steps — finds a solution with
probability at least `(1 / ((6n + 1) (3n + 1))) * (k / (d (k - 1))) ^ n`.  Up to the polynomial
factor this is the paper's `(d (1 - 1 / k)) ^ (-n)`. -/
theorem csp_success_prob_lower_bound (hk : 1 ≤ k) (hd : 2 ≤ d) (hU : 2 ≤ (k - 1) * (d - 1))
    (ψ : CSP k d n) (hsat : CSPSatisfiable ψ) :
    (1 / ((6 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1))) *
        ((k : ℚ) / ((d : ℚ) * ((k : ℚ) - 1))) ^ n ≤ cspSuccessProb ψ (6 * n) := by
  have hcount := csp_success_count_lower_bound hk hd hU ψ hsat
  have hk2 : 2 ≤ k := by
    by_contra hcon
    have : k - 1 = 0 := by omega
    rw [this] at hU
    omega
  have hkq : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
  have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hd1 : (0 : ℚ) < (d : ℚ) - 1 := by linarith
  have hd0 : (0 : ℚ) < (d : ℚ) := by linarith
  have hk0 : (0 : ℚ) < (k : ℚ) := by linarith
  have hcast : ((k : ℚ) * ((d : ℚ) - 1)) ^ n * ((k : ℚ) * ((d : ℚ) - 1)) ^ (6 * n) ≤
      (6 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1) * (((k : ℚ) - 1) * ((d : ℚ) - 1)) ^ n *
        (cspSuccessCount ψ (6 * n) : ℚ) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hcount
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ d)] at h
    exact h
  have h := prob_bound_of_count_bound (S := (cspSuccessCount ψ (6 * n) : ℚ))
    (P := (6 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1)) (Num := ((k : ℚ) * ((d : ℚ) - 1)) ^ n)
    (Den := (d : ℚ) ^ n * (((k : ℚ) - 1) * ((d : ℚ) - 1)) ^ n)
    (Tot := (d : ℚ) ^ n * ((k : ℚ) * ((d : ℚ) - 1)) ^ (6 * n)) (by positivity)
    (mul_pos (pow_pos hd0 n) (pow_pos (mul_pos hk1 hd1) n))
    (mul_pos (pow_pos hd0 n) (pow_pos (mul_pos hk0 hd1) _)) (by
      calc ((k : ℚ) * ((d : ℚ) - 1)) ^ n * ((d : ℚ) ^ n * ((k : ℚ) * ((d : ℚ) - 1)) ^ (6 * n))
          = (d : ℚ) ^ n *
              (((k : ℚ) * ((d : ℚ) - 1)) ^ n * ((k : ℚ) * ((d : ℚ) - 1)) ^ (6 * n)) := by ring
        _ ≤ (d : ℚ) ^ n * ((6 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1) *
              (((k : ℚ) - 1) * ((d : ℚ) - 1)) ^ n * (cspSuccessCount ψ (6 * n) : ℚ)) :=
            mul_le_mul_of_nonneg_left hcast (by positivity)
        _ = (6 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1) *
              ((d : ℚ) ^ n * (((k : ℚ) - 1) * ((d : ℚ) - 1)) ^ n) *
              (cspSuccessCount ψ (6 * n) : ℚ) := by ring)
  have hratio : ((k : ℚ) * ((d : ℚ) - 1)) ^ n / ((d : ℚ) ^ n * (((k : ℚ) - 1) * ((d : ℚ) - 1)) ^ n) =
      ((k : ℚ) / ((d : ℚ) * ((k : ℚ) - 1))) ^ n := by
    rw [← mul_pow, ← div_pow]
    congr 1
    field_simp
  rw [hratio] at h
  exact h

/-- **Binary constraints over three values.**  For satisfiable instances with `k = 2` and
`d = 3` (for example graph `3`-colourability with one constraint per edge), a single `6n`-step
run succeeds with probability at least `(2 / 3) ^ n / ((6n + 1) (3n + 1))`, i.e. the walk
needs on the order of `(3 / 2) ^ n` repetitions. -/
theorem three_valued_binary_csp_success_prob (ψ : CSP 2 3 n) (hsat : CSPSatisfiable ψ) :
    (1 / ((6 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1))) * ((2 : ℚ) / 3) ^ n ≤
      cspSuccessProb ψ (6 * n) := by
  have h := csp_success_prob_lower_bound (k := 2) (d := 3) (by norm_num) (by norm_num)
    (by norm_num) ψ hsat
  norm_num at h ⊢
  exact h

/-- **Consistency with `k`-SAT.**  For Boolean variables (`d = 2`) the exponential rate
`k / (d (k - 1))` of the constraint-satisfaction bound is exactly the `k`-SAT rate
`k / (2 (k - 1))`. -/
theorem csp_rate_boolean (k : ℕ) :
    (k : ℚ) / (((2 : ℕ) : ℚ) * ((k : ℚ) - 1)) = (k : ℚ) / (2 * ((k : ℚ) - 1)) := by
  norm_num

end PNP.Schoning99BinomialModeAndCSPBoundCore
