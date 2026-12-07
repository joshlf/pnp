/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Schoning99KSatWalkCore
import PNP.Schoning99BinomialModeAndCSPBoundCore

/-!
# Schöning's Random Walk: Restarts, the `2`-SAT Boundary, and Sharpness
(`Schoning99RestartAmpAndSharpnessTheorem`)

Third module of the formalization of Uwe Schöning, *A probabilistic algorithm for `k`-SAT and
constraint satisfaction problems*, *Proceedings of the 40th Annual IEEE Symposium on Foundations
of Computer Science (FOCS 1999)*, pp. 410–414, `doi:10.1109/sffcs.1999.814612`.

`PNP.Schoning99BinomialModeAndCSPBoundCore` bounds the success probability of a single run.
This module turns that bound into the Monte Carlo algorithm and delimits it:

1. **Section 1 — independent restarts.**  The failure event of `T` independent runs has exactly
   `(2 ^ n * k ^ s - successes) ^ T` sample points (`restartFailCount_eq`), i.e. probability
   `(1 - p) ^ T` (`restartFailProb_eq`).  A Bernoulli-type inequality
   (`one_sub_pow_le_inv`: `(1 - p) ^ T ≤ 1 / (1 + T p)`) needs no exponential function and gives
   `schoning_restart_error_bound`: with `restartRounds k n * t` restarts of the `3n`-step walk,
   every satisfiable `k`-CNF (`k ≥ 3`) is solved except with probability `2 ^ (-t)`, while
   unsatisfiable formulas are never accepted (`restart_no_false_positive`).  For `3`-SAT the
   number of restarts per halving is `(3n + 1) * (⌊4 ^ n / 3 ^ n⌋ + 1)`.
2. **Section 2 — the `2`-SAT boundary (Papadimitriou 1991).**  For `k = 2` the walk is
   symmetric and the mode argument has no admissible index (`no_mode_index_of_symmetric`).
   A quadratic-potential argument (`symmetric_missCount_bound`) shows instead that on a
   satisfiable `2`-CNF the walk fails within `s` steps with probability at most
   `n (n + 1) / (s + 1)` from *every* start, hence succeeds with probability at least `1 / 2`
   within `2 n (n + 1)` steps (`papadimitriou_two_sat`).  By contrast, for `k ≥ 3` the
   comparison walk never does better than `(1 / (k - 1)) ^ j` from distance `j`, however long it
   runs (`biased_line_walk_never_exceeds`).
3. **Section 3 — the exponential base.**  `schoningBase k = 2 (k - 1) / k` is strictly below
   the brute-force base `2`, strictly increasing in `k`, and tends to `2` as `k → ∞`.
4. **Section 4 — sharpness.**  Zero steps (pure guessing) succeed with probability exactly
   `(number of solutions) / 2 ^ n` (`schoningSuccessCount_zero`), which for unique-solution
   formulas is exponentially worse than the walk (`schoning_beats_zero_step`).  The implication
   chain `chainFormula k n` has a unique solution, and from the fixed all-false start the walk
   succeeds within `s` steps with probability at most `(1 + s (k - 2)) / (k - 1) ^ n`
   (`chain_fixed_start_bound`), e.g. `(3n + 1) / 2 ^ n` for `3`-SAT at the paper's horizon:
   the random initial assignment is essential.
5. **Section 5 — kernel-checked witnesses.**  Exact success counts for concrete `3`-CNF
   formulas on three and four variables and for the `3`-colouring instance of the triangle,
   evaluated by `decide` through a tabulated dynamic-programming evaluator (`stepHitTable`).

## Scope

The chain formula realises the bias of the walk by repeating the literal `¬x_{i-1}` in `k - 1`
slots of the clause `x_i ∨ ¬x_{i-1} ∨ … ∨ ¬x_{i-1}`; as a set of literals each clause has only two
members, and the statement concerns the slot-choosing walk of `PNP.Schoning99KSatWalkCore`.
The `2`-SAT bound uses the horizon `2 n (n + 1)` produced by a reflecting comparison walk that
may stay at the maximal distance, slightly larger than Papadimitriou's `2 n ^ 2`.
-/

set_option autoImplicit false

namespace PNP.Schoning99RestartAmpAndSharpnessTheorem

open Finset
open PNP.Schoning99KSatWalkCore
open PNP.Schoning99BinomialModeAndCSPBoundCore

/-! ## Section 1: Independent restarts -/

/-- **Independent repetitions, counting form.**  Among all `T`-tuples of sample points, those in
which no component satisfies `P` number exactly `(number of points failing P) ^ T`. -/
theorem card_all_fail {Ω : Type} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] (T : ℕ) :
    (univ.filter fun f : Fin T → Ω => ∀ t, ¬ P (f t)).card =
      (univ.filter fun ω : Ω => ¬ P ω).card ^ T := by
  have hset : (univ.filter fun f : Fin T → Ω => ∀ t, ¬ P (f t)) =
      Fintype.piFinset (fun _ : Fin T => univ.filter fun ω : Ω => ¬ P ω) := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset]
  simp

variable {k n : ℕ}

/-- The event that the run with sample point `p = (a₀, w)` (initial assignment and choice
sequence) ends in a satisfying assignment within `s` steps. -/
def RunSucceeds (φ : KCNF k n) (s : ℕ) (p : Assign n × (Fin s → Fin k)) : Prop :=
  evalKCNF φ (schoningWalk φ s p.2 p.1) = true

instance (φ : KCNF k n) (s : ℕ) : DecidablePred (RunSucceeds φ s) := fun p => by
  unfold RunSucceeds
  infer_instance

/-- **Soundness of acceptance.**  A successful run exhibits a satisfying assignment. -/
theorem satisfiable_of_runSucceeds (φ : KCNF k n) (s : ℕ) (p : Assign n × (Fin s → Fin k))
    (h : RunSucceeds φ s p) : Satisfiable φ :=
  ⟨_, h⟩

/-- **Zero false positives, single run.**  An unsatisfiable formula has no successful sample
point at all, for any horizon. -/
theorem schoningSuccessCount_eq_zero_of_unsat (φ : KCNF k n) (h : ¬ Satisfiable φ) (s : ℕ) :
    schoningSuccessCount φ s = 0 := by
  unfold schoningSuccessCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  exact h ⟨_, hp⟩

/-- The number of `T`-tuples of independent runs (each with horizon `s`) in which every run
fails. -/
def restartFailCount (φ : KCNF k n) (s T : ℕ) : ℕ :=
  (univ.filter fun f : Fin T → Assign n × (Fin s → Fin k) =>
    ∀ t, ¬ RunSucceeds φ s (f t)).card

/-- **Exact failure count of `T` independent restarts**: `(2 ^ n * k ^ s - successes) ^ T`. -/
theorem restartFailCount_eq (φ : KCNF k n) (s T : ℕ) :
    restartFailCount φ s T = (2 ^ n * k ^ s - schoningSuccessCount φ s) ^ T := by
  unfold restartFailCount
  rw [card_all_fail]
  congr 1
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Assign n × (Fin s → Fin k)))) (RunSucceeds φ s)
  rw [Finset.card_univ, card_sample_space] at h
  have h2 : (univ.filter (RunSucceeds φ s)).card = schoningSuccessCount φ s := rfl
  omega

/-- The exact probability that all of `T` independent runs with horizon `s` fail. -/
def restartFailProb (φ : KCNF k n) (s T : ℕ) : ℚ :=
  (restartFailCount φ s T : ℚ) / ((2 : ℚ) ^ n * (k : ℚ) ^ s) ^ T

/-- **Independence.**  The failure probability of `T` restarts is the `T`-th power of the
single-run failure probability. -/
theorem restartFailProb_eq (hk : 1 ≤ k) (φ : KCNF k n) (s T : ℕ) :
    restartFailProb φ s T = (1 - schoningSuccessProb φ s) ^ T := by
  unfold restartFailProb schoningSuccessProb
  rw [restartFailCount_eq]
  have hle := schoningSuccessCount_le φ s
  have hk' : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hpos : (0 : ℚ) < (2 : ℚ) ^ n * (k : ℚ) ^ s := mul_pos (by positivity) (pow_pos hk' s)
  push_cast [Nat.cast_sub hle]
  rw [← div_pow, sub_div, div_self (ne_of_gt hpos)]

/-- **Zero false positives, with restarts.**  On an unsatisfiable formula no run of any restart
schedule succeeds. -/
theorem restart_no_false_positive (φ : KCNF k n) (h : ¬ Satisfiable φ) (s T : ℕ)
    (f : Fin T → Assign n × (Fin s → Fin k)) (t : Fin T) : ¬ RunSucceeds φ s (f t) :=
  fun hp => h ⟨_, hp⟩

/-- On an unsatisfiable formula all restarts fail with probability exactly `1`. -/
theorem restartFailProb_eq_one_of_unsat (hk : 1 ≤ k) (φ : KCNF k n) (h : ¬ Satisfiable φ)
    (s T : ℕ) : restartFailProb φ s T = 1 := by
  rw [restartFailProb_eq hk]
  simp [schoningSuccessProb, schoningSuccessCount_eq_zero_of_unsat φ h]

/-- **Bernoulli-type inequality.**  For `0 ≤ p ≤ 1`, `(1 - p) ^ T * (1 + T p) ≤ 1`. -/
theorem one_sub_pow_mul_le_one (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (T : ℕ) :
    (1 - p) ^ T * (1 + (T : ℚ) * p) ≤ 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hq : 0 ≤ 1 - p := by linarith
    have hpow : 0 ≤ (1 - p) ^ T := pow_nonneg hq T
    have hTp : (0 : ℚ) ≤ (T : ℚ) * p := mul_nonneg (Nat.cast_nonneg T) h0
    calc (1 - p) ^ (T + 1) * (1 + ((T + 1 : ℕ) : ℚ) * p)
        = (1 - p) ^ T * ((1 - p) * (1 + ((T : ℚ) + 1) * p)) := by
          push_cast
          ring
      _ ≤ (1 - p) ^ T * (1 + (T : ℚ) * p) := by
          apply mul_le_mul_of_nonneg_left _ hpow
          nlinarith [mul_nonneg hTp h0, mul_nonneg h0 h0]
      _ ≤ 1 := ih

/-- **Amplification without exponentials.**  For `0 ≤ p ≤ 1`, the probability `(1 - p) ^ T`
that `T` independent trials all fail is at most `1 / (1 + T p)`. -/
theorem one_sub_pow_le_inv (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (T : ℕ) :
    (1 - p) ^ T ≤ 1 / (1 + (T : ℚ) * p) := by
  have hTp : (0 : ℚ) ≤ (T : ℚ) * p := mul_nonneg (Nat.cast_nonneg T) h0
  rw [le_div_iff₀ (by linarith)]
  exact one_sub_pow_mul_le_one p h0 h1 T

/-- **Halving rounds.**  If `M` trials have expected number of successes `M p ≥ 1`, then
`M * t` trials all fail with probability at most `2 ^ (-t)`. -/
theorem one_sub_pow_le_half_pow (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (M t : ℕ)
    (hM : 1 ≤ (M : ℚ) * p) : (1 - p) ^ (M * t) ≤ 1 / 2 ^ t := by
  have hhalf : (1 - p) ^ M ≤ 1 / 2 :=
    (one_sub_pow_le_inv p h0 h1 M).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hq : 0 ≤ 1 - p := by linarith
  calc (1 - p) ^ (M * t) = ((1 - p) ^ M) ^ t := pow_mul _ _ _
    _ ≤ (1 / 2 : ℚ) ^ t := pow_le_pow_left₀ (pow_nonneg hq M) hhalf t
    _ = 1 / 2 ^ t := by rw [one_div_pow]

/-- The number of restarts of the `3n`-step walk that halves the failure probability:
`(3n + 1) * (⌊(2 (k - 1)) ^ n / k ^ n⌋ + 1)`, a polynomial factor times `(2 (k - 1) / k) ^ n`. -/
def restartRounds (k n : ℕ) : ℕ := (3 * n + 1) * ((2 * (k - 1)) ^ n / k ^ n + 1)

/-- **Schöning's Monte Carlo algorithm for `k`-SAT.**  For `k ≥ 3`, every satisfiable `k`-CNF
on `n` variables and every `t`: running `restartRounds k n * t` independent `3n`-step walks, the
probability that none of them finds a satisfying assignment is at most `2 ^ (-t)`. -/
theorem schoning_restart_error_bound (hk : 3 ≤ k) (φ : KCNF k n) (hsat : Satisfiable φ) (t : ℕ) :
    restartFailProb φ (3 * n) (restartRounds k n * t) ≤ 1 / 2 ^ t := by
  rw [restartFailProb_eq (by omega)]
  have hp0 := schoning_success_prob_lower_bound hk φ hsat
  have hpnn := schoningSuccessProb_nonneg φ (3 * n)
  have hp1 := schoningSuccessProb_le_one φ (3 * n)
  apply one_sub_pow_le_half_pow _ hpnn hp1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (2 * (k - 1)) ^ n / k ^ n := ⟨_, rfl⟩
  have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hA : (0 : ℚ) < (2 * ((k : ℚ) - 1)) ^ n := pow_pos (by linarith) n
  have hnat : (2 * (k - 1)) ^ n ≤ (Q + 1) * k ^ n := by
    have h := Nat.lt_div_mul_add (a := (2 * (k - 1)) ^ n) (b := k ^ n) (by positivity)
    rw [← hQ] at h
    calc (2 * (k - 1)) ^ n ≤ Q * k ^ n + k ^ n := le_of_lt h
      _ = (Q + 1) * k ^ n := by ring
  have hcast : (2 * ((k : ℚ) - 1)) ^ n ≤ ((Q : ℚ) + 1) * (k : ℚ) ^ n := by
    have h := (Nat.cast_le (α := ℚ)).mpr hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at h
    exact h
  have h3 : (0 : ℚ) < 3 * (n : ℚ) + 1 := by positivity
  have hM : restartRounds k n = (3 * n + 1) * (Q + 1) := by
    rw [hQ]
    rfl
  rw [hM]
  push_cast
  calc (1 : ℚ) ≤ ((Q : ℚ) + 1) * ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n := by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ hA]
        linarith
    _ = (3 * (n : ℚ) + 1) * ((Q : ℚ) + 1) *
          (1 / (3 * (n : ℚ) + 1) * ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n) := by
        field_simp
    _ ≤ (3 * (n : ℚ) + 1) * ((Q : ℚ) + 1) * schoningSuccessProb φ (3 * n) :=
        mul_le_mul_of_nonneg_left hp0 (by positivity)

/-- For `3`-SAT the number of restarts per halving round is
`(3n + 1) * (⌊4 ^ n / 3 ^ n⌋ + 1)`. -/
theorem restartRounds_three (n : ℕ) : restartRounds 3 n = (3 * n + 1) * (4 ^ n / 3 ^ n + 1) := by
  simp [restartRounds]

/-- **`3`-SAT in `(4 / 3) ^ n` restarts.**  Every satisfiable `3`-CNF on `n` variables is solved
by `(3n + 1) * (⌊4 ^ n / 3 ^ n⌋ + 1) * t` independent `3n`-step walks except with probability
at most `2 ^ (-t)`; unsatisfiable formulas are never accepted. -/
theorem three_sat_restart_error_bound (φ : KCNF 3 n) (t : ℕ) :
    (Satisfiable φ →
      restartFailProb φ (3 * n) ((3 * n + 1) * (4 ^ n / 3 ^ n + 1) * t) ≤ 1 / 2 ^ t) ∧
    (¬ Satisfiable φ → ∀ s T : ℕ, restartFailProb φ s T = 1) := by
  refine ⟨fun hsat => ?_, fun hunsat s T => restartFailProb_eq_one_of_unsat (by norm_num) φ hunsat s T⟩
  rw [← restartRounds_three]
  exact schoning_restart_error_bound (le_refl 3) φ hsat t

/-! ## Section 2: The `2`-SAT boundary -/

/-- **Degeneration of the mode argument at `k = 2`.**  For the symmetric walk (`U = k - 1 = 1`)
no number `r` of backward steps satisfies the mode conditions
`r * (U - 1) ≤ j < (r + 1) * (U - 1)` used for `k ≥ 3`. -/
theorem no_mode_index_of_symmetric (j : ℕ) :
    ¬ ∃ r : ℕ, r * (1 - 1) ≤ j ∧ j < (r + 1) * (1 - 1) := by
  rintro ⟨r, _, h⟩
  simp at h

/-- The quadratic potential `h(j) = j (2n + 1 - j)` of the reflecting symmetric walk satisfies
`h(j - 1) + h(min (j + 1) n) + 2 = 2 h(j)` for `1 ≤ j ≤ n`: it is the expected hitting time of
`0`. -/
theorem quadratic_potential_identity (n j : ℕ) (h : j + 1 ≤ n) :
    j * (2 * n + 1 - j) + min (j + 2) n * (2 * n + 1 - min (j + 2) n) + 2 =
      2 * ((j + 1) * (2 * n + 1 - (j + 1))) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = j + 1 + e := ⟨n - (j + 1), by omega⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have hm : min (j + 2) (j + 1 + 0) = j + 1 := by omega
    have e1 : 2 * (j + 1 + 0) + 1 - j = j + 3 := by omega
    have e2 : 2 * (j + 1 + 0) + 1 - (j + 1) = j + 2 := by omega
    rw [hm, e1, e2]
    ring
  · have hm : min (j + 2) (j + 1 + e) = j + 2 := by omega
    have e1 : 2 * (j + 1 + e) + 1 - j = j + 3 + 2 * e := by omega
    have e2 : 2 * (j + 1 + e) + 1 - (j + 1) = j + 2 + 2 * e := by omega
    have e3 : 2 * (j + 1 + e) + 1 - (j + 2) = j + 1 + 2 * e := by omega
    rw [hm, e1, e2, e3]
    ring

/-- **Symmetric walks hit in quadratic time.**  Let a repair walk with two choices carry a
distance function bounded by `n` such that distance `0` forces acceptance and, at every
rejecting state, one choice lowers the distance while the other raises it by at most `1`.  Then
from a state at distance at most `j ≤ n` the fraction of length-`s` choice sequences that miss
every accepting state is at most `j (2n + 1 - j) / (s + 1)`.  This is Markov's inequality for
the hitting time, proved by induction on the horizon with the quadratic potential. -/
theorem symmetric_missCount_bound {α ι : Type} [Fintype ι] [DecidableEq ι] (sat : α → Bool)
    (move : α → ι → α) (dist : α → ℕ) (n : ℕ) (hcard : Fintype.card ι = 2)
    (h0 : ∀ a, dist a = 0 → sat a = true) (hn : ∀ a, dist a ≤ n)
    (hstep : ∀ a, sat a = false →
      ∃ c₀ : ι, dist (move a c₀) + 1 ≤ dist a ∧ ∀ c, dist (move a c) ≤ dist a + 1) :
    ∀ (s j : ℕ) (a : α), dist a ≤ j → j ≤ n →
      (s + 1) * missCount sat move s a ≤ j * (2 * n + 1 - j) * 2 ^ s := by
  intro s
  induction s with
  | zero =>
    intro j a hj hjn
    cases hsat : sat a with
    | true => simp [missCount_of_sat sat move _ a hsat]
    | false =>
      have hd : dist a ≠ 0 := fun h => by rw [h0 a h] at hsat; cases hsat
      rw [missCount_zero_of_unsat sat move a hsat]
      have hpos : 0 < j * (2 * n + 1 - j) := Nat.mul_pos (by omega) (by omega)
      have h1 : (2 : ℕ) ^ 0 = 1 := rfl
      rw [h1]
      omega
  | succ s ih =>
    intro j a hj hjn
    cases hsat : sat a with
    | true => simp [missCount_of_sat sat move _ a hsat]
    | false =>
      have hd : dist a ≠ 0 := fun h => by rw [h0 a h] at hsat; cases hsat
      obtain ⟨c₀, hdown, hup⟩ := hstep a hsat
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hrec : missCount sat move (s + 1) a = missCount sat move s (move a c₀) +
          ∑ c ∈ ({c₀} : Finset ι)ᶜ, missCount sat move s (move a c) := by
        rw [missCount_succ_of_unsat sat move s a hsat, ← Finset.sum_add_sum_compl {c₀},
          Finset.sum_singleton]
      have hcompl : (({c₀} : Finset ι)ᶜ).card = 1 := by
        rw [Finset.card_compl, Finset.card_singleton, hcard]
      have hb1 : (s + 1) * missCount sat move s (move a c₀) ≤
          j' * (2 * n + 1 - j') * 2 ^ s := ih j' _ (by omega) (by omega)
      have hb2 : (s + 1) * ∑ c ∈ ({c₀} : Finset ι)ᶜ, missCount sat move s (move a c) ≤
          min (j' + 2) n * (2 * n + 1 - min (j' + 2) n) * 2 ^ s := by
        rw [Finset.mul_sum]
        calc ∑ c ∈ ({c₀} : Finset ι)ᶜ, (s + 1) * missCount sat move s (move a c)
            ≤ ∑ _c ∈ ({c₀} : Finset ι)ᶜ,
                min (j' + 2) n * (2 * n + 1 - min (j' + 2) n) * 2 ^ s :=
              Finset.sum_le_sum fun c _ => ih (min (j' + 2) n) (move a c) (by
                have h1 := hup c
                have h2 := hn (move a c)
                omega) (by omega)
          _ = min (j' + 2) n * (2 * n + 1 - min (j' + 2) n) * 2 ^ s := by
              rw [Finset.sum_const, hcompl, one_smul]
      have hid := quadratic_potential_identity n j' hjn
      have htriv : missCount sat move (s + 1) a ≤ 2 * 2 ^ s := by
        have h := missCount_le_pow sat move (s + 1) a
        rw [hcard, pow_succ] at h
        omega
      obtain ⟨X, hX⟩ : ∃ X, X = missCount sat move (s + 1) a := ⟨_, rfl⟩
      obtain ⟨H, hH⟩ : ∃ H, H = (j' + 1) * (2 * n + 1 - (j' + 1)) := ⟨_, rfl⟩
      obtain ⟨Hm, hHm⟩ : ∃ Hm, Hm = j' * (2 * n + 1 - j') := ⟨_, rfl⟩
      obtain ⟨Hp, hHp⟩ : ∃ Hp, Hp = min (j' + 2) n * (2 * n + 1 - min (j' + 2) n) := ⟨_, rfl⟩
      obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ s := ⟨_, rfl⟩
      rw [← hHm, ← hHp, ← hH] at hid
      rw [← hHm, ← hP] at hb1
      rw [← hHp, ← hP] at hb2
      rw [← hX, ← hP] at htriv
      have hsum : (s + 1) * X ≤ (Hm + Hp) * P := by
        calc (s + 1) * X = (s + 1) * missCount sat move s (move a c₀) +
              (s + 1) * ∑ c ∈ ({c₀} : Finset ι)ᶜ, missCount sat move s (move a c) := by
              rw [hX, hrec]
              ring
          _ ≤ Hm * P + Hp * P := Nat.add_le_add hb1 hb2
          _ = (Hm + Hp) * P := by ring
      rw [← hX, ← hH, pow_succ, ← hP]
      rcases Nat.lt_or_ge (s + 1) H with hbig | hsmall
      · calc (s + 1 + 1) * X ≤ H * X := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H * (2 * P) := Nat.mul_le_mul_left _ htriv
          _ = H * (P * 2) := by ring
      · have h6 : (s + 2) * (Hm + Hp + 2) = (s + 2) * (2 * H) := by rw [hid]
        have h5 : (s + 2) * (Hm + Hp) ≤ 2 * (s + 1) * H := by nlinarith
        have key : (s + 1) * ((s + 1 + 1) * X) ≤ (s + 1) * (H * (P * 2)) := by
          calc (s + 1) * ((s + 1 + 1) * X) = (s + 2) * ((s + 1) * X) := by ring
            _ ≤ (s + 2) * ((Hm + Hp) * P) := Nat.mul_le_mul_left _ hsum
            _ = ((s + 2) * (Hm + Hp)) * P := by ring
            _ ≤ (2 * (s + 1) * H) * P := Nat.mul_le_mul_right _ h5
            _ = (s + 1) * (H * (P * 2)) := by ring
        exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos s)

/-- The number of choice sequences `w : Fin s → Fin k` along which the walk from `a` fails to
find a satisfying assignment within `s` steps. -/
def walkFailCount (φ : KCNF k n) (s : ℕ) (a : Assign n) : ℕ :=
  missCount (evalKCNF φ) (schoningStep φ) s a

/-- Successes and failures partition the `k ^ s` choice sequences. -/
theorem walkSuccCount_add_walkFailCount (φ : KCNF k n) (s : ℕ) (a : Assign n) :
    walkSuccCount φ s a + walkFailCount φ s a = k ^ s := by
  have h := hitCount_add_missCount (evalKCNF φ) (schoningStep φ) s a
  rw [Fintype.card_fin] at h
  exact h

/-- **The `2`-SAT walk fails with probability at most `n (n + 1) / (s + 1)`.**  On a satisfiable
`2`-CNF with `n` variables, from every initial assignment, at most an `n (n + 1) / (s + 1)`
fraction of the `2 ^ s` choice sequences of length `s` fail. -/
theorem two_sat_fail_bound (φ : KCNF 2 n) (hsat : Satisfiable φ) (s : ℕ) (a : Assign n) :
    (s + 1) * walkFailCount φ s a ≤ n * (n + 1) * 2 ^ s := by
  obtain ⟨aStar, hs⟩ := hsat
  have h := symmetric_missCount_bound (evalKCNF φ) (schoningStep φ)
    (fun a => hammingDist a aStar) n (by simp)
    (fun b hb => by rw [(hammingDist_eq_zero_iff b aStar).mp hb]; exact hs)
    (fun b => hammingDist_le b aStar)
    (fun b hb => by
      obtain ⟨c₀, hc₀⟩ := schoningStep_dist_decreases φ b aStar hb hs
      exact ⟨c₀, le_of_eq hc₀, fun c => schoningStep_dist_le φ b aStar c⟩)
    s n a (hammingDist_le a aStar) le_rfl
  have e : 2 * n + 1 - n = n + 1 := by omega
  rw [e] at h
  exact h

/-- **Papadimitriou's `2`-SAT walk (1991).**  On a satisfiable `2`-CNF with `n` variables the
random walk started from *any* assignment finds a satisfying assignment within `2 n (n + 1)`
steps with probability at least `1 / 2`: at least half of the choice sequences succeed. -/
theorem papadimitriou_two_sat (φ : KCNF 2 n) (hsat : Satisfiable φ) (a : Assign n) :
    2 ^ (2 * (n * (n + 1))) ≤ 2 * walkSuccCount φ (2 * (n * (n + 1))) a := by
  have hfail := two_sat_fail_bound φ hsat (2 * (n * (n + 1))) a
  have hpart := walkSuccCount_add_walkFailCount φ (2 * (n * (n + 1))) a
  obtain ⟨N, hN⟩ : ∃ N, N = n * (n + 1) := ⟨_, rfl⟩
  rw [← hN] at hfail hpart ⊢
  have h2 : 2 * walkFailCount φ (2 * N) a ≤ 2 ^ (2 * N) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.zero_mul] at hfail ⊢
      omega
    · have key : N * (2 * walkFailCount φ (2 * N) a) ≤ N * 2 ^ (2 * N) := by
        calc N * (2 * walkFailCount φ (2 * N) a)
            ≤ (2 * N + 1) * walkFailCount φ (2 * N) a := by nlinarith
          _ ≤ N * 2 ^ (2 * N) := hfail
      exact Nat.le_of_mul_le_mul_left key hpos
  omega

/-- **The biased walk does not improve with time.**  For `k ≥ 2` and every horizon `s`, the
comparison walk with one way down and `k - 1` ways up reaches `0` from `j` along at most a
`(1 / (k - 1)) ^ j` fraction of the `k ^ s` choice sequences.  For `k ≥ 3` this is exponentially
small in `j`, so longer runs cannot replace restarts, whereas for `k = 2` the symmetric walk
succeeds with probability tending to `1` (`two_sat_fail_bound`). -/
theorem biased_line_walk_never_exceeds (hk : 1 ≤ k) (s j : ℕ) :
    lineCount 0 (k - 1) s j * (k - 1) ^ j ≤ k ^ s := by
  have h := lineCount_mul_pow_le (k - 1) s j
  rwa [show 1 + (k - 1) = k by omega] at h

/-! ## Section 3: The exponential base `2 (k - 1) / k` -/

/-- The base of Schöning's running time: `(2 (k - 1) / k) ^ n` restarts suffice, up to a
polynomial factor. -/
def schoningBase (k : ℕ) : ℚ := 2 * ((k : ℚ) - 1) / (k : ℚ)

/-- `schoningBase k = 2 - 2 / k`. -/
theorem schoningBase_eq (k : ℕ) (hk : 1 ≤ k) : schoningBase k = 2 - 2 / (k : ℚ) := by
  have hk' : (k : ℚ) ≠ 0 := by positivity
  unfold schoningBase
  field_simp

/-- For `2`-SAT the base is `1`: no exponential factor. -/
theorem schoningBase_two : schoningBase 2 = 1 := by
  norm_num [schoningBase]

/-- For `3`-SAT the base is `4 / 3`. -/
theorem schoningBase_three : schoningBase 3 = 4 / 3 := by
  norm_num [schoningBase]

/-- For `4`-SAT the base is `3 / 2`. -/
theorem schoningBase_four : schoningBase 4 = 3 / 2 := by
  norm_num [schoningBase]

/-- **Strictly better than brute force.**  For every fixed `k ≥ 1` the base is below `2`. -/
theorem schoningBase_lt_two (k : ℕ) (hk : 1 ≤ k) : schoningBase k < 2 := by
  have hk' : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  rw [schoningBase_eq k hk]
  have : (0 : ℚ) < 2 / (k : ℚ) := by positivity
  linarith

/-- The base is strictly increasing in `k`: wider clauses are harder for the walk. -/
theorem schoningBase_strictMono (k : ℕ) (hk : 1 ≤ k) : schoningBase k < schoningBase (k + 1) := by
  have hk' : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  rw [schoningBase_eq k hk, schoningBase_eq (k + 1) (by omega)]
  push_cast
  have h : (2 : ℚ) / ((k : ℚ) + 1) < 2 / (k : ℚ) :=
    div_lt_div_of_pos_left (by norm_num) hk' (by linarith)
  linarith

/-- **Exponential saving over brute force.**  `schoningBase k ^ n = 2 ^ n * ((k - 1) / k) ^ n`:
the walk beats exhaustive search over `2 ^ n` assignments by the factor `((k - 1) / k) ^ n`. -/
theorem schoningBase_pow (k n : ℕ) :
    schoningBase k ^ n = 2 ^ n * (((k : ℚ) - 1) / (k : ℚ)) ^ n := by
  unfold schoningBase
  rw [← mul_pow, mul_div_assoc]

/-- The single-run success bound `(k / (2 (k - 1))) ^ n` is the reciprocal of
`schoningBase k ^ n`. -/
theorem inv_schoningBase_pow (k n : ℕ) :
    ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n = 1 / schoningBase k ^ n := by
  unfold schoningBase
  rw [one_div, ← inv_pow, inv_div]

/-- **The limit `k → ∞`.**  The base tends to the brute-force base `2`: for every `ε > 0`, all
sufficiently large `k` have `2 - ε < schoningBase k < 2`. -/
theorem schoningBase_tendsto_two (ε : ℚ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 - ε < schoningBase k ∧ schoningBase k < 2 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨K + 1, fun k hk => ?_⟩
  have hKk : (K : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : K < k)
  have hpos : (0 : ℚ) < 2 / ε := by positivity
  have hk0 : (0 : ℚ) < (k : ℚ) := by linarith
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, schoningBase_lt_two k hk1⟩
  rw [schoningBase_eq k hk1]
  have h1 : 2 / ε < (k : ℚ) := by linarith
  have h2 : 2 < (k : ℚ) * ε := (div_lt_iff₀ hε).mp h1
  have h3 : 2 / (k : ℚ) < ε := by
    rw [div_lt_iff₀ hk0]
    linarith
  linarith

/-! ## Section 4: Sharpness -/

/-- **Zero steps is brute-force guessing.**  With horizon `0` the successful sample points are
exactly the satisfying assignments. -/
theorem schoningSuccessCount_zero (φ : KCNF k n) :
    schoningSuccessCount φ 0 = (univ.filter fun a : Assign n => evalKCNF φ a = true).card := by
  rw [schoningSuccessCount_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold walkSuccCount hitCount
  rw [tallyCount_zero]

/-- **Zero-step sharpness.**  A formula with a unique satisfying assignment is solved by pure
guessing (horizon `0`) with probability exactly `1 / 2 ^ n`. -/
theorem zero_step_unique_solution (φ : KCNF k n) (aStar : Assign n)
    (huniq : ∀ a, evalKCNF φ a = true ↔ a = aStar) :
    schoningSuccessCount φ 0 = 1 ∧ schoningSuccessProb φ 0 = 1 / 2 ^ n := by
  have hcount : schoningSuccessCount φ 0 = 1 := by
    rw [schoningSuccessCount_zero]
    have hset : (univ.filter fun a : Assign n => evalKCNF φ a = true) = {aStar} := by
      ext a
      simp [huniq]
    rw [hset, Finset.card_singleton]
  refine ⟨hcount, ?_⟩
  unfold schoningSuccessProb
  rw [hcount]
  simp

/-- For `3`-SAT and `n ≥ 8`: `(3n + 1) * 2 ^ n < 3 ^ n`. -/
theorem three_n_add_one_mul_two_pow_lt (n : ℕ) (hn : 8 ≤ n) : (3 * n + 1) * 2 ^ n < 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc (3 * (m + 1) + 1) * 2 ^ (m + 1) = (6 * m + 8) * 2 ^ m := by ring
      _ ≤ (9 * m + 3) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((3 * m + 1) * 2 ^ m) := by ring
      _ < 3 * 3 ^ m := by omega
      _ = 3 ^ (m + 1) := by ring

/-- **The walk eventually beats guessing for every `k ≥ 2`.**  There is a threshold `n₀`
(depending on `k`) beyond which `(3n + 1) * (k - 1) ^ n < k ^ n`. -/
theorem exists_threshold_pow_lt (k : ℕ) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (3 * n + 1) * (k - 1) ^ n < k ^ n := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hb : 1 ≤ b := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * (b * b) + 1 := ⟨_, rfl⟩
  have hbm : b ≤ 2 * m := by nlinarith
  have hbase : (3 * (2 * m) + 1) * b ^ (2 * m) < (b + 1) ^ (2 * m) := by
    have hterm := choose_mul_pow_le_add_pow b 1 (2 * m) (2 * m - 2)
    have hsub : 2 * m - (2 * m - 2) = 2 := by omega
    have hchoose : (2 * m).choose (2 * m - 2) = m * (2 * m - 1) := by
      rw [Nat.choose_symm (by omega : 2 ≤ 2 * m), Nat.choose_two_right, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [hsub, hchoose] at hterm
    simp only [one_pow, mul_one] at hterm
    have hpow : b ^ (2 * m) = b * b * b ^ (2 * m - 2) := by
      rw [← pow_two, ← pow_add]
      congr 1
      omega
    have hpos : 0 < b ^ (2 * m - 2) := pow_pos (by omega) _
    have hcoef : (3 * (2 * m) + 1) * (b * b) < m * (2 * m - 1) := by
      have e : 2 * m - 1 = 8 * (b * b) + 1 := by omega
      rw [e, hm]
      nlinarith [Nat.zero_le (b * b), Nat.zero_le (b * b * (b * b))]
    calc (3 * (2 * m) + 1) * b ^ (2 * m)
        = ((3 * (2 * m) + 1) * (b * b)) * b ^ (2 * m - 2) := by
          rw [hpow]
          ring
      _ < (m * (2 * m - 1)) * b ^ (2 * m - 2) := mul_lt_mul_of_pos_right hcoef hpos
      _ ≤ (b + 1) ^ (2 * m) := hterm
  refine ⟨2 * m, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ j hj ih =>
    have hbj : b ≤ j := hbm.trans hj
    calc (3 * (j + 1) + 1) * b ^ (j + 1) = ((3 * j + 4) * b) * b ^ j := by ring
      _ ≤ ((b + 1) * (3 * j + 1)) * b ^ j := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (b + 1) * ((3 * j + 1) * b ^ j) := by ring
      _ < (b + 1) * (b + 1) ^ j := mul_lt_mul_of_pos_left ih (by omega)
      _ = (b + 1) ^ (j + 1) := by ring

/-- **Zero-step versus `3n`-step sharpness.**  For every `k ≥ 3` there is a threshold `n₀` such
that for all `n ≥ n₀` and every `k`-CNF on `n` variables with a unique satisfying assignment,
pure guessing (probability `1 / 2 ^ n`) is strictly worse than the lower bound
`(1 / (3n + 1)) * (k / (2 (k - 1))) ^ n` guaranteed for one `3n`-step run, and hence strictly
worse than the run itself. -/
theorem schoning_beats_zero_step (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (φ : KCNF k n) (aStar : Assign n),
      (∀ a, evalKCNF φ a = true ↔ a = aStar) →
        schoningSuccessProb φ 0 < (1 / (3 * (n : ℚ) + 1)) * ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n ∧
        schoningSuccessProb φ 0 < schoningSuccessProb φ (3 * n) := by
  obtain ⟨n₀, hn₀⟩ := exists_threshold_pow_lt k (by omega)
  refine ⟨n₀, fun n hn φ aStar huniq => ?_⟩
  have hlt := hn₀ n hn
  have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hcast : (3 * (n : ℚ) + 1) * ((k : ℚ) - 1) ^ n < (k : ℚ) ^ n := by
    have h := (Nat.cast_lt (α := ℚ)).mpr hlt
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at h
    exact h
  have hD : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hB : (0 : ℚ) < ((k : ℚ) - 1) ^ n := pow_pos hk1 n
  have hA : (0 : ℚ) < 3 * (n : ℚ) + 1 := by positivity
  have hfirst : schoningSuccessProb φ 0 <
      (1 / (3 * (n : ℚ) + 1)) * ((k : ℚ) / (2 * ((k : ℚ) - 1))) ^ n := by
    rw [(zero_step_unique_solution φ aStar huniq).2, div_pow, mul_pow]
    have hE : 1 / (3 * (n : ℚ) + 1) * ((k : ℚ) ^ n / ((2 : ℚ) ^ n * ((k : ℚ) - 1) ^ n)) =
        (k : ℚ) ^ n / ((3 * (n : ℚ) + 1) * ((2 : ℚ) ^ n * ((k : ℚ) - 1) ^ n)) := by
      field_simp
    rw [hE, div_lt_div_iff₀ hD (mul_pos hA (mul_pos hD hB))]
    calc 1 * ((3 * (n : ℚ) + 1) * ((2 : ℚ) ^ n * ((k : ℚ) - 1) ^ n))
        = ((3 * (n : ℚ) + 1) * ((k : ℚ) - 1) ^ n) * (2 : ℚ) ^ n := by ring
      _ < (k : ℚ) ^ n * (2 : ℚ) ^ n := mul_lt_mul_of_pos_right hcast hD
  exact ⟨hfirst, lt_of_lt_of_le hfirst
    (schoning_success_prob_lower_bound hk φ ⟨aStar, (huniq aStar).mpr rfl⟩)⟩

/-! ### The implication chain: a unique-solution formula trapping the fixed-start walk -/

/-- Clause `i` of the implication chain on `k` slots: slot `0` holds the positive literal `x_i`,
and every other slot holds `¬x_{i-1}` (or again `x_i` when `i = 0`).  Logically it says
`x_{i-1} → x_i`, and clause `0` forces `x_0`. -/
def chainClause (k : ℕ) {n : ℕ} (i : Fin n) : KClause k n := fun c =>
  if c.val = 0 ∨ i.val = 0 then ⟨i, true⟩
  else ⟨⟨i.val - 1, by have := i.isLt; omega⟩, false⟩

/-- The implication chain `x_0 ∧ (x_0 → x_1) ∧ … ∧ (x_{n-2} → x_{n-1})` as a `k`-slot formula. -/
def chainFormula (k n : ℕ) : KCNF k n := (List.finRange n).map (chainClause k)

/-- The assignment whose first `m` variables are true and the rest false. -/
def prefixAssign (n m : ℕ) : Assign n := fun i => decide (i.val < m)

/-- Every chain clause belongs to the chain formula. -/
theorem chainClause_mem (k : ℕ) {n : ℕ} (i : Fin n) : chainClause k i ∈ chainFormula k n :=
  List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- Under the prefix assignment with `m` true variables, clause `i` of the chain is falsified
exactly when `i = m` (the first false variable). -/
theorem chainClause_false_iff (hk : 2 ≤ k) {n : ℕ} (i : Fin n) (m : ℕ) :
    evalClause (chainClause k i) (prefixAssign n m) = false ↔ i.val = m := by
  rw [evalClause_eq_false_iff]
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩
    simp [chainClause, prefixAssign] at h0
    by_cases hi : i.val = 0
    · omega
    · have h1 := h ⟨1, by omega⟩
      simp [chainClause, prefixAssign, hi] at h1
      omega
  · intro him c
    by_cases hc : c.val = 0 ∨ i.val = 0
    · simp [chainClause, prefixAssign, hc]
      omega
    · have hi : i.val ≠ 0 := fun e => hc (Or.inr e)
      simp [chainClause, prefixAssign, hc]
      omega

/-- A prefix assignment with fewer than `n` true variables falsifies the chain formula. -/
theorem evalKCNF_chain_prefix_false (hk : 2 ≤ k) {n m : ℕ} (hm : m < n) :
    evalKCNF (chainFormula k n) (prefixAssign n m) = false := by
  rw [← Bool.not_eq_true, evalKCNF_eq_true_iff]
  intro h
  have h1 := h _ (chainClause_mem k ⟨m, hm⟩)
  rw [(chainClause_false_iff hk ⟨m, hm⟩ m).mpr rfl] at h1
  cases h1

/-- The all-true assignment satisfies the chain formula. -/
theorem evalKCNF_chain_full (hk : 2 ≤ k) (n : ℕ) :
    evalKCNF (chainFormula k n) (prefixAssign n n) = true := by
  rw [evalKCNF_eq_true_iff]
  intro C hC
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
  by_contra hcon
  rw [Bool.not_eq_true] at hcon
  have h1 := (chainClause_false_iff hk i n).mp hcon
  have h2 := i.isLt
  omega

/-- The chain formula is satisfiable. -/
theorem chainFormula_satisfiable (hk : 2 ≤ k) (n : ℕ) : Satisfiable (chainFormula k n) :=
  ⟨prefixAssign n n, evalKCNF_chain_full hk n⟩

/-- **Unique solution.**  The all-true assignment is the only satisfying assignment of the
chain formula. -/
theorem chain_unique_solution (k n : ℕ) (a : Assign n)
    (h : evalKCNF (chainFormula k n) a = true) : a = prefixAssign n n := by
  have hall : ∀ m : ℕ, ∀ i : Fin n, i.val = m → a i = true := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have hC := (evalKCNF_eq_true_iff _ a).mp h _ (chainClause_mem k i)
      obtain ⟨c, hc⟩ := (evalClause_eq_true_iff _ a).mp hC
      simpa [chainClause, hi] using hc
    | succ m ih =>
      intro i hi
      have hC := (evalKCNF_eq_true_iff _ a).mp h _ (chainClause_mem k i)
      obtain ⟨c, hc⟩ := (evalClause_eq_true_iff _ a).mp hC
      by_cases hc0 : c.val = 0 ∨ i.val = 0
      · simpa [chainClause, hc0] using hc
      · have hprev := ih ⟨i.val - 1, by have := i.isLt; omega⟩ (by simp only; omega)
        simp [chainClause, hc0, hprev] at hc
  funext i
  simp [prefixAssign, hall i.val i rfl]

/-- On a prefix assignment with `m < n` true variables the selector picks chain clause `m`. -/
theorem pickUnsatClause_chain (hk : 2 ≤ k) {n m : ℕ} (hm : m < n) :
    pickUnsatClause (chainFormula k n) (prefixAssign n m) = some (chainClause k ⟨m, hm⟩) := by
  cases hp : pickUnsatClause (chainFormula k n) (prefixAssign n m) with
  | none =>
    rw [pickUnsatClause_eq_none_iff, evalKCNF_chain_prefix_false hk hm] at hp
    cases hp
  | some C =>
    obtain ⟨hmem, hfalse⟩ := pickUnsatClause_some hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    have hi := (chainClause_false_iff hk i m).mp hfalse
    have he : i = ⟨m, hm⟩ := Fin.ext hi
    rw [he]

/-- **The walk on the chain is a walk on prefixes.**  From the prefix assignment with `m < n`
true variables, slot `0` (or any slot when `m = 0`) extends the prefix to `m + 1`, and each of
the other `k - 1` slots shortens it to `m - 1`. -/
theorem schoningStep_chain (hk : 2 ≤ k) {n m : ℕ} (hm : m < n) (c : Fin k) :
    schoningStep (chainFormula k n) (prefixAssign n m) c =
      if c.val = 0 ∨ m = 0 then prefixAssign n (m + 1) else prefixAssign n (m - 1) := by
  simp only [schoningStep, pickUnsatClause_chain hk hm]
  by_cases hc : c.val = 0 ∨ m = 0
  · simp only [hc, ↓reduceIte]
    have hvar : (chainClause k (⟨m, hm⟩ : Fin n) c).var = ⟨m, hm⟩ := by
      simp [chainClause, hc]
    rw [hvar]
    funext x
    by_cases hx : x = ⟨m, hm⟩
    · subst hx
      rw [flipBit_apply_self]
      simp [prefixAssign]
    · rw [flipBit_apply_of_ne _ hx]
      have hne : x.val ≠ m := fun e => hx (Fin.ext e)
      simp only [prefixAssign]
      exact decide_eq_decide.mpr (by omega)
  · simp only [hc, ↓reduceIte]
    have hm0 : m ≠ 0 := fun e => hc (Or.inr e)
    have hvar : (chainClause k (⟨m, hm⟩ : Fin n) c).var = ⟨m - 1, by omega⟩ := by
      simp [chainClause, hc]
    rw [hvar]
    funext x
    by_cases hx : x = ⟨m - 1, by omega⟩
    · subst hx
      rw [flipBit_apply_self]
      simp [prefixAssign]
      omega
    · rw [flipBit_apply_of_ne _ hx]
      have hne : x.val ≠ m - 1 := fun e => hx (Fin.ext e)
      simp only [prefixAssign]
      exact decide_eq_decide.mpr (by omega)

/-- **Ladder trap principle.**  Suppose the states `st 0, …, st N` of a repair walk with
`1 + U` choices form a ladder: `st m` is rejecting for `m < N`; from `st 0` every choice leads to
`st 1`; and from `st m` with `1 ≤ m < N` exactly one choice climbs to `st (m + 1)` while all `U`
others fall back to `st (m - 1)`.  Then for every horizon `s` the walk from `st m` reaches an
accepting state along at most a `(U ^ m + s (U - 1)) / U ^ N` fraction of the choice
sequences. -/
theorem ladder_trap {α ι : Type} [Fintype ι] [DecidableEq ι] (sat : α → Bool)
    (move : α → ι → α) (st : ℕ → α) (N U : ℕ) (hU : 1 ≤ U) (hcard : Fintype.card ι = 1 + U)
    (hunsat : ∀ m, m < N → sat (st m) = false)
    (hbottom : 0 < N → ∀ c, move (st 0) c = st 1)
    (hmid : ∀ m, 1 ≤ m → m < N →
      ∃ c₀, move (st m) c₀ = st (m + 1) ∧ ∀ c, c ≠ c₀ → move (st m) c = st (m - 1)) :
    ∀ s m : ℕ, m ≤ N →
      hitCount sat move s (st m) * U ^ N ≤ (1 + U) ^ s * (U ^ m + s * (U - 1)) := by
  have htop : ∀ s : ℕ, hitCount sat move s (st N) * U ^ N ≤
      (1 + U) ^ s * (U ^ N + s * (U - 1)) := by
    intro s
    have h := hitCount_le_pow sat move s (st N)
    rw [hcard] at h
    calc hitCount sat move s (st N) * U ^ N ≤ (1 + U) ^ s * U ^ N := Nat.mul_le_mul_right _ h
      _ ≤ (1 + U) ^ s * (U ^ N + s * (U - 1)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  intro s
  induction s with
  | zero =>
    intro m hm
    rcases Nat.lt_or_ge m N with hlt | hge
    · rw [hitCount_zero_of_unsat sat move _ (hunsat m hlt)]
      simp
    · have he : m = N := by omega
      rw [he]
      exact htop 0
  | succ s ih =>
    intro m hm
    rcases Nat.lt_or_ge m N with hlt | hge
    · rw [hitCount_succ_of_unsat sat move s _ (hunsat m hlt)]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        have hsum : ∑ c : ι, hitCount sat move s (move (st 0) c) =
            (1 + U) * hitCount sat move s (st 1) := by
          rw [Finset.sum_congr rfl fun c _ => by rw [hbottom hlt c], Finset.sum_const,
            Finset.card_univ, hcard, smul_eq_mul]
        have ih1 := ih 1 (by omega)
        rw [hsum]
        have hU' : U = 1 + (U - 1) := by omega
        calc (1 + U) * hitCount sat move s (st 1) * U ^ N
            = (1 + U) * (hitCount sat move s (st 1) * U ^ N) := by ring
          _ ≤ (1 + U) * ((1 + U) ^ s * (U ^ 1 + s * (U - 1))) := Nat.mul_le_mul_left _ ih1
          _ = (1 + U) ^ (s + 1) * (U + s * (U - 1)) := by ring
          _ = (1 + U) ^ (s + 1) * (U ^ 0 + (s + 1) * (U - 1)) := by
              congr 1
              rw [pow_zero, Nat.add_mul, Nat.one_mul]
              omega
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨c₀, hc₀, hother⟩ := hmid (m' + 1) (by omega) hlt
        have hcompl : (({c₀} : Finset ι)ᶜ).card = U := by
          rw [Finset.card_compl, Finset.card_singleton, hcard]
          omega
        have hsum : ∑ c : ι, hitCount sat move s (move (st (m' + 1)) c) =
            hitCount sat move s (st (m' + 2)) + U * hitCount sat move s (st m') := by
          rw [← Finset.sum_add_sum_compl {c₀}, Finset.sum_singleton, hc₀]
          congr 1
          rw [Finset.sum_congr rfl fun c hc => by
            rw [hother c (by simpa using hc), Nat.add_sub_cancel], Finset.sum_const, hcompl,
            smul_eq_mul]
        have ihup := ih (m' + 2) (by omega)
        have ihdown := ih m' (by omega)
        rw [hsum]
        calc (hitCount sat move s (st (m' + 2)) + U * hitCount sat move s (st m')) * U ^ N
            = hitCount sat move s (st (m' + 2)) * U ^ N +
                U * (hitCount sat move s (st m') * U ^ N) := by ring
          _ ≤ (1 + U) ^ s * (U ^ (m' + 2) + s * (U - 1)) +
                U * ((1 + U) ^ s * (U ^ m' + s * (U - 1))) :=
              Nat.add_le_add ihup (Nat.mul_le_mul_left _ ihdown)
          _ = (1 + U) ^ (s + 1) * (U ^ (m' + 1) + s * (U - 1)) := by ring
          _ ≤ (1 + U) ^ (s + 1) * (U ^ (m' + 1) + (s + 1) * (U - 1)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left
                (Nat.mul_le_mul_right _ (Nat.le_succ s)) _)
    · have he : m = N := by omega
      rw [he]
      exact htop (s + 1)

/-- **Fixed-start trap.**  On the chain formula with `k ≥ 2` slots and `n` variables, the walk
started from the fixed all-false assignment (the antipode of the unique solution) succeeds
within `s` steps along at most a `(1 + s (k - 2)) / (k - 1) ^ n` fraction of the `k ^ s` choice
sequences. -/
theorem chain_fixed_start_bound (hk : 2 ≤ k) (n s : ℕ) :
    walkSuccCount (chainFormula k n) s (prefixAssign n 0) * (k - 1) ^ n ≤
      k ^ s * (1 + s * (k - 2)) := by
  have h := ladder_trap (evalKCNF (chainFormula k n)) (schoningStep (chainFormula k n))
    (prefixAssign n) n (k - 1) (by omega) (by rw [Fintype.card_fin]; omega)
    (fun m hm => evalKCNF_chain_prefix_false hk hm)
    (fun hn c => by rw [schoningStep_chain hk hn c]; simp)
    (fun m hm1 hmn => ⟨⟨0, by omega⟩, by rw [schoningStep_chain hk hmn]; simp, fun c hc => by
      have hcv : c.val ≠ 0 := fun e => hc (Fin.ext e)
      have hcond : ¬ (c.val = 0 ∨ m = 0) := by omega
      rw [schoningStep_chain hk hmn c]
      simp only [hcond, ↓reduceIte]⟩)
    s 0 (Nat.zero_le n)
  have e1 : 1 + (k - 1) = k := by omega
  have e2 : k - 1 - 1 = k - 2 := by omega
  rw [e1, e2, pow_zero] at h
  exact h

/-- **Random starts are essential (`3`-SAT).**  For the chain formula with three slots on `n`
variables — a satisfiable formula with a unique solution — a `3n`-step run from a uniformly
random start succeeds with probability at least `(3 / 4) ^ n / (3n + 1)`, whereas from the
fixed all-false start at most a `(3n + 1) / 2 ^ n` fraction of the `3 ^ (3n)` choice sequences
succeed: no better than brute force, up to the polynomial factor. -/
theorem chain_uniform_vs_fixed_start (n : ℕ) :
    (1 / (3 * (n : ℚ) + 1)) * ((3 : ℚ) / 4) ^ n ≤
        schoningSuccessProb (chainFormula 3 n) (3 * n) ∧
      walkSuccCount (chainFormula 3 n) (3 * n) (prefixAssign n 0) * 2 ^ n ≤
        3 ^ (3 * n) * (3 * n + 1) := by
  refine ⟨schoning_three_sat_success_prob _ (chainFormula_satisfiable (by norm_num) n), ?_⟩
  have h := chain_fixed_start_bound (k := 3) (by norm_num) n (3 * n)
  simp only [Nat.reduceSub, Nat.mul_one] at h
  calc walkSuccCount (chainFormula 3 n) (3 * n) (prefixAssign n 0) * 2 ^ n
      ≤ 3 ^ (3 * n) * (1 + 3 * n) := h
    _ = 3 ^ (3 * n) * (3 * n + 1) := by ring

/-! ## Section 5: Kernel-checked concrete witnesses -/

section ConcreteWitnesses

/-- Tabulated dynamic programming for `hitCount`: layer `s` stores `hitCount sat move s (dec i)`
for each encoded state `i : Fin N`, avoiding exponential recomputation during kernel reduction. -/
def stepHitTable {α ι : Type} (N B : ℕ) (sat : α → Bool) (move : α → ι → α)
    (enc : α → Fin N) (dec : Fin N → α) (choices : List ι) : ℕ → List ℕ
  | 0 => (List.finRange N).map fun i => if sat (dec i) then 1 else 0
  | s + 1 =>
    let prev := stepHitTable N B sat move enc dec choices s
    (List.finRange N).map fun i =>
      if sat (dec i) then B ^ (s + 1)
      else (choices.map fun c => prev.getD (enc (move (dec i) c)).val 0).sum

/-- Every layer of `stepHitTable` has length `N`. -/
theorem stepHitTable_length {α ι : Type} (N B : ℕ) (sat : α → Bool) (move : α → ι → α)
    (enc : α → Fin N) (dec : Fin N → α) (choices : List ι) (s : ℕ) :
    (stepHitTable N B sat move enc dec choices s).length = N := by
  cases s <;> simp [stepHitTable]

/-- **Soundness of tabulated DP.**  When `enc`/`dec` biject `α` with `Fin N` and `choices` sums
over `ι`, entry `i` of layer `s` equals `hitCount sat move s (dec i)`. -/
theorem stepHitTable_getD {α ι : Type} [Fintype ι] (N : ℕ) (sat : α → Bool) (move : α → ι → α)
    (enc : α → Fin N) (dec : Fin N → α) (hleft : ∀ a, dec (enc a) = a)
    (choices : List ι) (hsum : ∀ g : ι → ℕ, (choices.map g).sum = ∑ c : ι, g c) :
    ∀ (s : ℕ) (i : Fin N),
      (stepHitTable N (Fintype.card ι) sat move enc dec choices s).getD i.val 0 =
        hitCount sat move s (dec i) := by
  intro s
  induction s with
  | zero =>
    intro i
    simp only [stepHitTable]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt]),
      Option.getD_some, List.getElem_map, List.getElem_finRange]
    have hfi : Fin.cast (List.length_finRange) ⟨i.val, by simp [i.isLt]⟩ = i := Fin.ext rfl
    rw [hfi]
    cases hsat : sat (dec i) with
    | true => simp [hitCount_of_sat sat move 0 (dec i) hsat]
    | false => simp [hitCount_zero_of_unsat sat move (dec i) hsat]
  | succ s ih =>
    intro i
    simp only [stepHitTable]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt]),
      Option.getD_some, List.getElem_map, List.getElem_finRange]
    have hfi : Fin.cast (List.length_finRange) ⟨i.val, by simp [i.isLt]⟩ = i := Fin.ext rfl
    rw [hfi]
    cases hsat : sat (dec i) with
    | true => simp [hitCount_of_sat sat move (s + 1) (dec i) hsat]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hitCount_succ_of_unsat sat move s (dec i) hsat, hsum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih (enc (move (dec i) c)), hleft]

/-- The sum of a list of length `N` equals the `Fin N` sum of its `getD` entries. -/
theorem list_sum_eq_fin_sum {N : ℕ} (l : List ℕ) (hlen : l.length = N) :
    l.sum = ∑ i : Fin N, l.getD i.val 0 := by
  have heq : l = (List.finRange N).map fun i => l.getD i.val 0 := by
    apply List.ext_getElem
    · simp [hlen]
    · intro idx h1 h2
      rw [List.getElem_map, List.getElem_finRange, List.getD_eq_getElem?_getD]
      simp only [Fin.val_cast, List.getElem?_eq_getElem h1, Option.getD_some]
  conv_lhs => rw [heq]
  rw [Fin.sum_univ_def]

/-- **Total-count equivalence.**  Summing layer `s` of `stepHitTable` yields the exact sum of
`hitCount sat move s a` over all states `a : α`. -/
theorem stepHitTable_sum {α ι : Type} [Fintype α] [Fintype ι] (N : ℕ) (sat : α → Bool)
    (move : α → ι → α) (enc : α → Fin N) (dec : Fin N → α)
    (hleft : ∀ a, dec (enc a) = a) (hright : ∀ i, enc (dec i) = i)
    (choices : List ι) (hsum : ∀ g : ι → ℕ, (choices.map g).sum = ∑ c : ι, g c) (s : ℕ) :
    (stepHitTable N (Fintype.card ι) sat move enc dec choices s).sum =
      ∑ a : α, hitCount sat move s a := by
  rw [list_sum_eq_fin_sum _ (stepHitTable_length _ _ _ _ _ _ _ s)]
  calc ∑ i : Fin N, (stepHitTable N (Fintype.card ι) sat move enc dec choices s).getD i.val 0
      = ∑ i : Fin N, hitCount sat move s (dec i) :=
        Finset.sum_congr rfl fun i _ => stepHitTable_getD N sat move enc dec hleft choices hsum s i
    _ = ∑ a : α, hitCount sat move s a :=
        Fintype.sum_equiv ⟨dec, enc, hright, hleft⟩ _ _ fun _ => rfl

/-- Binary encoding of `Assign 3` into `Fin 8`. -/
def encAssign3 (a : Assign 3) : Fin 8 :=
  ⟨(if a 0 then 1 else 0) + 2 * (if a 1 then 1 else 0) + 4 * (if a 2 then 1 else 0), by
    cases a 0 <;> cases a 1 <;> cases a 2 <;> decide⟩

/-- Binary decoding of `Fin 8` into `Assign 3`. -/
def decAssign3 (i : Fin 8) : Assign 3 :=
  ![i.val % 2 == 1, (i.val / 2) % 2 == 1, (i.val / 4) % 2 == 1]

/-- `decAssign3` is left-inverse to `encAssign3`. -/
theorem decAssign3_encAssign3 (a : Assign 3) : decAssign3 (encAssign3 a) = a := by
  funext j
  fin_cases j <;> cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [decAssign3, encAssign3, h0, h1, h2]

/-- `encAssign3` is left-inverse to `decAssign3`. -/
theorem encAssign3_decAssign3 (i : Fin 8) : encAssign3 (decAssign3 i) = i := by
  fin_cases i <;> decide

/-- Binary encoding of `Assign 4` into `Fin 16`. -/
def encAssign4 (a : Assign 4) : Fin 16 :=
  ⟨(if a 0 then 1 else 0) + 2 * (if a 1 then 1 else 0) +
    4 * (if a 2 then 1 else 0) + 8 * (if a 3 then 1 else 0), by
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> decide⟩

/-- Binary decoding of `Fin 16` into `Assign 4`. -/
def decAssign4 (i : Fin 16) : Assign 4 :=
  ![i.val % 2 == 1, (i.val / 2) % 2 == 1, (i.val / 4) % 2 == 1, (i.val / 8) % 2 == 1]

/-- `decAssign4` is left-inverse to `encAssign4`. -/
theorem decAssign4_encAssign4 (a : Assign 4) : decAssign4 (encAssign4 a) = a := by
  funext j
  fin_cases j <;> cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [decAssign4, encAssign4, h0, h1, h2, h3]

/-- `encAssign4` is left-inverse to `decAssign4`. -/
theorem encAssign4_decAssign4 (i : Fin 16) : encAssign4 (decAssign4 i) = i := by
  fin_cases i <;> decide

/-- Base-`3` encoding of `CSPAssign 3 3` into `Fin 27`. -/
def encCSP33 (a : CSPAssign 3 3) : Fin 27 :=
  ⟨(a 0).val + 3 * (a 1).val + 9 * (a 2).val, by
    have h0 := (a 0).isLt
    have h1 := (a 1).isLt
    have h2 := (a 2).isLt
    omega⟩

/-- Base-`3` decoding of `Fin 27` into `CSPAssign 3 3`. -/
def decCSP33 (i : Fin 27) (j : Fin 3) : Fin 3 :=
  ⟨(i.val / 3 ^ j.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- `decCSP33` is left-inverse to `encCSP33`. -/
theorem decCSP33_encCSP33 (a : CSPAssign 3 3) : decCSP33 (encCSP33 a) = a := by
  funext j
  apply Fin.ext
  have h0 := (a 0).isLt
  have h1 := (a 1).isLt
  have h2 := (a 2).isLt
  fin_cases j
  · change ((a 0).val + 3 * (a 1).val + 9 * (a 2).val) / 1 % 3 = (a 0).val; omega
  · change ((a 0).val + 3 * (a 1).val + 9 * (a 2).val) / 3 % 3 = (a 1).val; omega
  · change ((a 0).val + 3 * (a 1).val + 9 * (a 2).val) / 9 % 3 = (a 2).val; omega

/-- `encCSP33` is left-inverse to `decCSP33`. -/
theorem encCSP33_decCSP33 (i : Fin 27) : encCSP33 (decCSP33 i) = i := by
  fin_cases i <;> decide

/-- Choice list for `Fin k × Fin (d - 1)`. -/
def cspChoices (k d : ℕ) : List (Fin k × Fin (d - 1)) :=
  (List.finRange k).flatMap fun i => (List.finRange (d - 1)).map fun j => (i, j)

private theorem list_sum_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Summing over `cspChoices k d` equals the `Fintype` sum over `Fin k × Fin (d - 1)`. -/
theorem cspChoices_sum (k d : ℕ) (g : Fin k × Fin (d - 1) → ℕ) :
    ((cspChoices k d).map g).sum = ∑ c : Fin k × Fin (d - 1), g c := by
  unfold cspChoices
  rw [List.map_flatMap, list_sum_flatMap, Fintype.sum_prod_type, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.map_map, Fin.sum_univ_def]
  rfl

/-- Concrete `3`-CNF on `3` variables forbidding every assignment except `(true, true, true)`. -/
def witnessPhi3 : KCNF 3 3 :=
  [ ![⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩],
    ![⟨0, false⟩, ⟨1, true⟩, ⟨2, true⟩],
    ![⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩],
    ![⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩],
    ![⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩],
    ![⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩],
    ![⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩] ]

/-- Concrete unsatisfiable `3`-CNF on `3` variables forbidding all `8` assignments. -/
def witnessUnsat3 : KCNF 3 3 :=
  ![⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩] :: witnessPhi3

/-- `3`-colouring constraint asserting that vertices `u` and `v` receive distinct colours. -/
def neqEdge (u v : Fin 3) : Constraint 2 3 3 :=
  ⟨![u, v], fun t => t 0 != t 1⟩

/-- Concrete binary `3`-valued CSP encoding proper `3`-colouring of the triangle `K_3`. -/
def triangleColoringCSP : CSP 2 3 3 :=
  [neqEdge 0 1, neqEdge 1 2, neqEdge 0 2]

/-- **Executable walk trace (`3`-SAT, `n = 3`).**  Starting from `(false, false, false)` on
`witnessPhi3`, the choice sequence `![0, 1, 2]` reaches the unique satisfying assignment
`(true, true, true)` in `3` steps. -/
theorem witnessPhi3_walk_trace :
    evalKCNF witnessPhi3 (schoningWalk witnessPhi3 3 ![0, 1, 2] (fun _ => false)) = true ∧
    evalKCNF witnessPhi3 (fun _ => true) = true ∧
    evalKCNF witnessPhi3 (fun _ => false) = false := by
  decide

/-- **Executable `3`-SAT (`n = 3`) exact counts and Schöning bound.**  On `witnessPhi3`:
at horizon `s = 3`, `6` of `27` walks from `(false, false, false)` and `90` of `8 * 27 = 216`
total sample points succeed; at Schöning's horizon `s = 3n = 9`, exactly `114,246` of
`8 * 3 ^ 9 = 157,464` sample points succeed, satisfying the exact rational lower bound
`(1 / 10) * (3 / 4) ^ 3 ≤ schoningSuccessProb witnessPhi3 9`. -/
theorem witnessPhi3_exact_counts :
    walkSuccCount witnessPhi3 3 (fun _ => false) = 6 ∧
    schoningSuccessCount witnessPhi3 3 = 90 ∧
    schoningSuccessCount witnessPhi3 9 = 114246 ∧
    schoningSuccessProb witnessPhi3 9 = (114246 : ℚ) / (8 * 3 ^ 9) ∧
    (1 / (3 * (3 : ℚ) + 1)) * ((3 : ℚ) / 4) ^ 3 ≤ schoningSuccessProb witnessPhi3 9 := by
  have htab := stepHitTable_sum 8 (evalKCNF witnessPhi3) (schoningStep witnessPhi3)
    encAssign3 decAssign3 decAssign3_encAssign3 encAssign3_decAssign3 (List.finRange 3)
    (fun g => (Fin.sum_univ_def g).symm)
  have hget := stepHitTable_getD 8 (evalKCNF witnessPhi3) (schoningStep witnessPhi3)
    encAssign3 decAssign3 decAssign3_encAssign3 (List.finRange 3)
    (fun g => (Fin.sum_univ_def g).symm)
  have hF : decAssign3 0 = (fun _ : Fin 3 => false) := by
    funext j; fin_cases j <;> decide
  have h1 : walkSuccCount witnessPhi3 3 (fun _ => false) = 6 := by
    rw [← hF]
    change hitCount (evalKCNF witnessPhi3) (schoningStep witnessPhi3) 3 (decAssign3 0) = 6
    rw [← hget 3 0]
    decide
  have h2 : schoningSuccessCount witnessPhi3 3 = 90 := by
    rw [schoningSuccessCount_eq_sum]
    change ∑ a : Assign 3, hitCount (evalKCNF witnessPhi3) (schoningStep witnessPhi3) 3 a = 90
    rw [← htab 3]
    decide
  have h3 : schoningSuccessCount witnessPhi3 9 = 114246 := by
    rw [schoningSuccessCount_eq_sum]
    change ∑ a : Assign 3, hitCount (evalKCNF witnessPhi3) (schoningStep witnessPhi3) 9 a = 114246
    rw [← htab 9]
    decide
  have h4 : schoningSuccessProb witnessPhi3 9 = (114246 : ℚ) / (8 * 3 ^ 9) := by
    unfold schoningSuccessProb
    rw [h3]
    norm_num
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h4]
  norm_num

/-- **Executable `3`-SAT (`n = 4`) exact counts, fixed-start trap, and Schöning bound.**  On
`chainFormula 3 4` at horizon `s = 3n = 12`: from the antipodal start `(false, false, false, false)`
exactly `103,089` of `3 ^ 12 = 531,441` walks succeed (verifying the trap bound
`103089 * 2 ^ 4 ≤ 3 ^ 12 * 13`), while across all `16 * 3 ^ 12 = 8,503,056` sample points
exactly `4,699,760` succeed, exceeding `(1 / 13) * (3 / 4) ^ 4`. -/
theorem witnessChain34_exact_counts :
    walkSuccCount (chainFormula 3 4) 4 (prefixAssign 4 0) = 3 ∧
    walkSuccCount (chainFormula 3 4) 12 (prefixAssign 4 0) = 103089 ∧
    schoningSuccessCount (chainFormula 3 4) 12 = 4699760 ∧
    schoningSuccessProb (chainFormula 3 4) 12 = (4699760 : ℚ) / (16 * 3 ^ 12) ∧
    (1 / (3 * (4 : ℚ) + 1)) * ((3 : ℚ) / 4) ^ 4 ≤ schoningSuccessProb (chainFormula 3 4) 12 := by
  have htab := stepHitTable_sum 16 (evalKCNF (chainFormula 3 4)) (schoningStep (chainFormula 3 4))
    encAssign4 decAssign4 decAssign4_encAssign4 encAssign4_decAssign4 (List.finRange 3)
    (fun g => (Fin.sum_univ_def g).symm)
  have hget := stepHitTable_getD 16 (evalKCNF (chainFormula 3 4)) (schoningStep (chainFormula 3 4))
    encAssign4 decAssign4 decAssign4_encAssign4 (List.finRange 3)
    (fun g => (Fin.sum_univ_def g).symm)
  have hF : decAssign4 0 = prefixAssign 4 0 := by
    funext j; fin_cases j <;> decide
  have h1 : walkSuccCount (chainFormula 3 4) 4 (prefixAssign 4 0) = 3 := by
    rw [← hF]
    change hitCount (evalKCNF (chainFormula 3 4)) (schoningStep (chainFormula 3 4)) 4
      (decAssign4 0) = 3
    rw [← hget 4 0]
    decide
  have h2 : walkSuccCount (chainFormula 3 4) 12 (prefixAssign 4 0) = 103089 := by
    rw [← hF]
    change hitCount (evalKCNF (chainFormula 3 4)) (schoningStep (chainFormula 3 4)) 12
      (decAssign4 0) = 103089
    rw [← hget 12 0]
    decide
  have h3 : schoningSuccessCount (chainFormula 3 4) 12 = 4699760 := by
    rw [schoningSuccessCount_eq_sum]
    change ∑ a : Assign 4, hitCount (evalKCNF (chainFormula 3 4))
      (schoningStep (chainFormula 3 4)) 12 a = 4699760
    rw [← htab 12]
    decide
  have h4 : schoningSuccessProb (chainFormula 3 4) 12 = (4699760 : ℚ) / (16 * 3 ^ 12) := by
    unfold schoningSuccessProb
    rw [h3]
    norm_num
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h4]
  norm_num

/-- **Executable unsatisfiable `3`-SAT (`n = 3`) witness.**  `witnessUnsat3` is unsatisfiable
and has `0` successful walks at horizon `9`. -/
theorem witnessUnsat3_zero_accept :
    ¬ Satisfiable witnessUnsat3 ∧
    schoningSuccessCount witnessUnsat3 9 = 0 ∧
    schoningSuccessProb witnessUnsat3 9 = 0 := by
  have hunsat : ¬ Satisfiable witnessUnsat3 := by
    rintro ⟨a, ha⟩
    have h0 : ∀ b : Assign 3, evalKCNF witnessUnsat3 b = false := by decide
    rw [h0 a] at ha
    cases ha
  have hc := schoningSuccessCount_eq_zero_of_unsat witnessUnsat3 hunsat 9
  refine ⟨hunsat, hc, ?_⟩
  simp [schoningSuccessProb, hc]

/-- **Executable `3`-colouring (`d = 3, n = 3`) witness.**  On `triangleColoringCSP`:
starting from the monochromatic colouring `(0, 0, 0)`, the two-step choice sequence
`![(1, 0), (1, 1)]` produces a proper `3`-colouring; `8` of `16` two-step walks from `(0, 0, 0)`
succeed; at horizon `s = 0` exactly `6` assignments are proper colourings; at horizon `s = 6`
exactly `109,056` of `27 * 4 ^ 6 = 110,592` sample points succeed; and at Schöning's CSP horizon
`s = 6n = 18` exactly `1,855,419,580,416` of `27 * 4 ^ 18 = 1,855,425,871,872` sample points
succeed, satisfying `(1 / (19 * 10)) * (2 / 3) ^ 3 ≤ cspSuccessProb triangleColoringCSP 18`. -/
theorem witnessTriangleColoring_exact_counts :
    evalCSP triangleColoringCSP
      (cspWalk triangleColoringCSP 2 ![(1, 0), (1, 1)] (fun _ => 0)) = true ∧
    cspWalkSuccCount triangleColoringCSP 2 (fun _ => 0) = 8 ∧
    cspSuccessCount triangleColoringCSP 0 = 6 ∧
    cspSuccessCount triangleColoringCSP 6 = 109056 ∧
    cspSuccessCount triangleColoringCSP 18 = 1855419580416 ∧
    (1 / ((6 * (3 : ℚ) + 1) * (3 * (3 : ℚ) + 1))) * ((2 : ℚ) / 3) ^ 3 ≤
      cspSuccessProb triangleColoringCSP 18 := by
  have htab := stepHitTable_sum 27 (evalCSP triangleColoringCSP) (cspStep triangleColoringCSP)
    encCSP33 decCSP33 decCSP33_encCSP33 encCSP33_decCSP33 (cspChoices 2 3) (cspChoices_sum 2 3)
  have hget := stepHitTable_getD 27 (evalCSP triangleColoringCSP) (cspStep triangleColoringCSP)
    encCSP33 decCSP33 decCSP33_encCSP33 (cspChoices 2 3) (cspChoices_sum 2 3)
  have hZ : decCSP33 0 = (fun _ : Fin 3 => (0 : Fin 3)) := by
    funext j; fin_cases j <;> decide
  have htrace : evalCSP triangleColoringCSP
      (cspWalk triangleColoringCSP 2 ![(1, 0), (1, 1)] (fun _ => 0)) = true := by decide
  have h2 : cspWalkSuccCount triangleColoringCSP 2 (fun _ => 0) = 8 := by
    rw [← hZ]
    change hitCount (evalCSP triangleColoringCSP) (cspStep triangleColoringCSP) 2 (decCSP33 0) = 8
    rw [← hget 2 0]
    decide
  have h0 : cspSuccessCount triangleColoringCSP 0 = 6 := by
    rw [cspSuccessCount_eq_sum]
    change ∑ a : CSPAssign 3 3,
      hitCount (evalCSP triangleColoringCSP) (cspStep triangleColoringCSP) 0 a = 6
    rw [← htab 0]
    decide
  have h6 : cspSuccessCount triangleColoringCSP 6 = 109056 := by
    rw [cspSuccessCount_eq_sum]
    change ∑ a : CSPAssign 3 3,
      hitCount (evalCSP triangleColoringCSP) (cspStep triangleColoringCSP) 6 a = 109056
    rw [← htab 6]
    decide
  have h18 : cspSuccessCount triangleColoringCSP 18 = 1855419580416 := by
    rw [cspSuccessCount_eq_sum]
    change ∑ a : CSPAssign 3 3,
      hitCount (evalCSP triangleColoringCSP) (cspStep triangleColoringCSP) 18 a = 1855419580416
    rw [← htab 18]
    decide
  refine ⟨htrace, h2, h0, h6, h18, ?_⟩
  unfold cspSuccessProb
  rw [h18]
  norm_num

end ConcreteWitnesses

end PNP.Schoning99RestartAmpAndSharpnessTheorem
