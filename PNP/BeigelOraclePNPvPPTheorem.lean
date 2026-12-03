/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeigelAC0PerceptronSwitchingCore

/-!
# Beigel's Oracle: `P^{NP^A} ⊄ PP^A`

This module carries out the oracle construction of Richard Beigel, *"Perceptrons, `PP`, and the
Polynomial Hierarchy"* (*Computational Complexity* 4(4):339–349, 1994, `doi:10.1007/BF01263422`),
using the weight-order lower bound for `ODD-MAX-BIT` from `PNP.BeigelPerceptronOrderDegreeCore`
and the machine-to-perceptron translation from `PNP.BeigelAC0PerceptronSwitchingCore`.

## Model

* An oracle is `A : ℕ → ℕ → Bool`; `A n i` is the membership bit of the `i`-th string of length
  `n`, and the length-`n` slice consists of the indices `i < 2ⁿ`.
* The test language is `L_OMB(A)(n) = OMB_{2ⁿ}(A n 0, …, A n (2ⁿ - 1))`: the largest string of
  length `n` in `A` has odd index. Binary search with `n + 1` adaptive `NP^A` queries decides it
  (`lomb_in_PNP`), so `L_OMB(A) ∈ P^{NP^A} = Δ₂^{P,A} ⊆ PH^A`.
* A clocked polynomial-time `PP` oracle machine (`PPOracleMachine`) is described, on input length
  `n`, by `paths n ≤ 2^{time n}` nondeterministic paths, each an oracle query tree of height
  `≤ time n` whose queries have length `≤ time n`, with `time n ≤ c (n + 1)^k`. It accepts by
  strict majority of accepting paths. Fueled operational machines map into this model via
  `PNP.BeigelAC0PerceptronSwitchingCore.unroll_height_le`.

## Main results

1. **Finite stage (`diag_stage`):** if `2 · 2^T + 1 < 3^{2ⁿ / (32 T²)}` for `T = time n + 1`, then
   for every background oracle `B` some filling `y` of the length-`n` slice makes the machine
   disagree with `L_OMB` at length `n`. The proof compiles the machine into a `PP` query machine on
   the slice and applies the bound `3^{N / (32 T²)} ≤ 2 · paths + 1`.
2. **Infinite oracle (`beigel_oracle_separation`):** for every sequence of clocked polynomial-time
   `PP` oracle machines there is an oracle `A` such that `L_OMB(A) ∈ P^{NP^A}` but no machine in the
   sequence decides `L_OMB(A)`. Stages use increasing lengths `n_e`, each chosen beyond all query
   lengths of earlier stages, so later stages never disturb earlier diagonalizations.
3. **Relativization barrier (`no_relativizing_PNP_in_PP`):** for any such sequence, the
   statement "for every oracle `A`, some machine in the sequence decides `L_OMB(A)`" is false.
   Hence no relativizing argument shows `P^{NP} ⊆ PP` (and so none shows `PH ⊆ PP`); Toda's
   theorem `PH ⊆ P^{PP}` cannot be sharpened to `PH ⊆ PP` by relativizing techniques.

## Scope

* The separating language is `L_OMB ∈ P^{NP^A}` (adaptive queries). The statement
  `P^{NP^A}_{tt} ⊄ PP^A` is **not** proved and is false for every oracle: Beigel, Hemachandra,
  and Wechsung showed `P^{NP}_{tt} = P^{NP[O(log n)]} ⊆ PP` by a relativizing argument.
* The enumeration of machines is an arbitrary sequence of `PPOracleMachine`s; identifying it with
  an enumeration of all clocked Turing machines is outside this module.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BeigelOraclePNPvPPTheorem

open scoped BigOperators Classical
open PNP.SherstovApproxDegreeDualCore PNP.BeigelPerceptronOrderDegreeCore
open PNP.BeigelAC0PerceptronSwitchingCore

/-! ## Section 1: Oracles, the Test Language, and Its `P^{NP^A}` Upper Bound -/

/-- An oracle: `A n i` is the membership bit of the `i`-th string of length `n`. -/
abbrev Orc := ℕ → ℕ → Bool

/-- An oracle query: a string length together with a string index. -/
abbrev Query := ℕ × ℕ

/-- The oracle as a predicate on queries. -/
def asFun (A : Orc) : Query → Bool := fun q => A q.1 q.2

/-- The length-`n` slice of an oracle. -/
def sliceOf (A : Orc) (n : ℕ) : Fin (2 ^ n) → Bool := fun i => A n i.val

/-- The test language `L_OMB(A)`: at length `n`, the `OMB` of the length-`n` slice. -/
def lomb (A : Orc) (n : ℕ) : Bool := ombBool (2 ^ n) (sliceOf A n)

/-- The `NP^A` search predicate only reads the slice. -/
theorem existsAbove_slice (A : Orc) (n : ℕ) :
    existsAbove n (sliceToNat (sliceOf A n)) = existsAbove n (A n) := by
  funext c
  apply Bool.eq_iff_iff.mpr
  rw [existsAbove_eq_true_iff, existsAbove_eq_true_iff]
  constructor
  · rintro ⟨i, hi, hci, hAi⟩
    refine ⟨i, hi, hci, ?_⟩
    simpa [sliceToNat, sliceOf, hi] using hAi
  · rintro ⟨i, hi, hci, hAi⟩
    refine ⟨i, hi, hci, ?_⟩
    simpa [sliceToNat, sliceOf, hi] using hAi

/-- **`L_OMB(A) ∈ P^{NP^A}` (`lomb_in_PNP`):** the `(n + 1)`-query binary search over the `NP^A`
predicate `existsAbove n (A n)` decides `L_OMB(A)` at length `n`. -/
theorem lomb_in_PNP (A : Orc) (n : ℕ) :
    ClockedOracle.outcome (ombSearchTree n) (existsAbove n (A n)) = some (lomb A n) ∧
      qtHeight (ombSearchTree n) = n + 1 := by
  refine ⟨?_, ombSearchTree_height n⟩
  rw [← existsAbove_slice]
  exact ombSearchTree_outcome n (sliceOf A n)

/-! ## Section 2: Clocked Polynomial-Time `PP` Oracle Machines -/

/-- All queries in a query tree have string length at most `T`. -/
def QTLengthLe (T : ℕ) : ClockedOracle.QueryTree Query → Prop
  | .halt _ => True
  | .query q next => q.1 ≤ T ∧ ∀ b, QTLengthLe T (next b)

/-- A query tree whose queries have length `≤ T` cannot distinguish oracles that agree on all
strings of length `≤ T`. -/
theorem outcome_congr_of_lengthLe {T : ℕ} (A B : Orc) (hAB : ∀ n' i, n' ≤ T → A n' i = B n' i) :
    ∀ tree : ClockedOracle.QueryTree Query, QTLengthLe T tree →
      ClockedOracle.outcome tree (asFun A) = ClockedOracle.outcome tree (asFun B)
  | .halt _, _ => rfl
  | .query q next, ⟨hq, hnext⟩ => by
      simp only [ClockedOracle.outcome]
      have hqa : asFun A q = asFun B q := hAB q.1 q.2 hq
      rw [hqa]
      exact outcome_congr_of_lengthLe A B hAB (next (asFun B q)) (hnext _)

/-- A clocked polynomial-time `PP` oracle machine, presented by its path query trees. -/
structure PPOracleMachine where
  -- Number of nondeterministic paths on input length `n`.
  paths : ℕ → ℕ
  -- The oracle query tree followed by each path on input length `n`.
  tree : (n : ℕ) → Fin (paths n) → ClockedOracle.QueryTree Query
  -- The clock on input length `n`.
  time : ℕ → ℕ
  -- Each path makes at most `time n` queries.
  height_le : ∀ n p, qtHeight (tree n p) ≤ time n
  -- There are at most `2 ^ time n` paths.
  paths_le : ∀ n, paths n ≤ 2 ^ time n
  -- Every query has length at most `time n`.
  query_len : ∀ n p, QTLengthLe (time n) (tree n p)
  -- Coefficient of the polynomial clock bound.
  c : ℕ
  -- Exponent of the polynomial clock bound.
  k : ℕ
  -- The clock is polynomial.
  time_poly : ∀ n, time n ≤ c * (n + 1) ^ k

/-- Number of accepting paths of `M` on input length `n` relative to oracle `A`. -/
def PPOracleMachine.acc (M : PPOracleMachine) (A : Orc) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p => ClockedOracle.outcome (M.tree n p) (asFun A) = some true).card

/-- Strict-majority acceptance of `M` on input length `n` relative to oracle `A`. -/
def PPOracleMachine.accepts (M : PPOracleMachine) (A : Orc) (n : ℕ) : Bool :=
  decide (M.paths n < 2 * M.acc A n)

/-- Acceptance at length `n` depends only on strings of length `≤ time n`. -/
theorem PPOracleMachine.accepts_congr (M : PPOracleMachine) (A B : Orc) (n : ℕ)
    (hAB : ∀ n' i, n' ≤ M.time n → A n' i = B n' i) : M.accepts A n = M.accepts B n := by
  have hacc : M.acc A n = M.acc B n := by
    unfold PPOracleMachine.acc
    congr 1
    apply Finset.filter_congr
    intro p _
    rw [outcome_congr_of_lengthLe A B hAB (M.tree n p) (M.query_len n p)]
  unfold PPOracleMachine.accepts
  rw [hacc]

/-- `L_OMB` at length `n` depends only on the length-`n` slice. -/
theorem lomb_congr (A B : Orc) (n : ℕ) (hAB : ∀ i, A n i = B n i) : lomb A n = lomb B n := by
  unfold lomb sliceOf
  simp only [hAB]

/-! ## Section 3: The Finite Diagonalization Stage -/

/-- Overwrite the length-`n` slice of `B` with `y` (indices `≥ 2ⁿ` of that length are cleared). -/
def patch (B : Orc) (n : ℕ) (y : Fin (2 ^ n) → Bool) : Orc :=
  fun n' i => if n' = n then (if h : i < 2 ^ n then y ⟨i, h⟩ else false) else B n' i

/-- The length-`n` slice of `patch B n y` is `y`. -/
theorem sliceOf_patch (B : Orc) (n : ℕ) (y : Fin (2 ^ n) → Bool) : sliceOf (patch B n y) n = y := by
  funext i
  simp [sliceOf, patch, i.isLt]

/-- Patching slice `n` leaves every other length unchanged. -/
theorem patch_of_ne (B : Orc) (n : ℕ) (y : Fin (2 ^ n) → Bool) {n' : ℕ} (h : n' ≠ n) (i : ℕ) :
    patch B n y n' i = B n' i := by
  simp [patch, h]

/-- The growth condition that lets stage `n` defeat machine `M`. -/
def Good (M : PPOracleMachine) (n : ℕ) : Prop :=
  (2 : ℝ) * 2 ^ (M.time n + 1) + 1 < (3 : ℝ) ^ (2 ^ n / (32 * (M.time n + 1) ^ 2))

private theorem getD_false_eq_true_iff' (o : Option Bool) :
    o.getD false = true ↔ o = some true := by
  cases o with
  | none => simp
  | some b => cases b <;> simp

/-- **Main Theorem 1: finite stage (`diag_stage`).** If the growth condition holds at length `n`,
then for every background oracle `B` some filling `y` of the length-`n` slice makes `M` disagree
with `L_OMB` at length `n`. -/
theorem diag_stage (M : PPOracleMachine) (n : ℕ) (B : Orc) (hgood : Good M n) :
    ∃ y : Fin (2 ^ n) → Bool, M.accepts (patch B n y) n ≠ lomb (patch B n y) n := by
  by_contra hall
  push Not at hall
  let N : ℕ := 2 ^ n
  let t : ℕ := M.time n + 1
  let enc : Query → Option (Fin N) := fun q =>
    if h : q.1 = n ∧ q.2 < 2 ^ n then some ⟨q.2, h.2⟩ else none
  let bg : Query → Bool := asFun (patch B n fun _ => false)
  have hslice : ∀ y : Fin N → Bool, sliceOracle enc bg y = asFun (patch B n y) := by
    intro y
    funext q
    obtain ⟨a, i⟩ := q
    by_cases h : a = n ∧ i < 2 ^ n
    · obtain ⟨rfl, hi⟩ := h
      simp [sliceOracle, enc, asFun, patch, hi]
    · have hnone : enc (a, i) = none := by simp [enc, h]
      simp only [sliceOracle, hnone, bg, asFun, patch]
      by_cases ha : a = n
      · subst ha
        have hi : ¬ i < 2 ^ a := fun hi => h ⟨rfl, hi⟩
        simp [hi]
      · simp [ha]
  let Mt : PPTreeMachine N := ⟨M.paths n, fun p => compileQT enc bg (M.tree n p)⟩
  have hdepth : Mt.DepthLe t := fun p =>
    ((compileQT_depth_le enc bg (M.tree n p)).trans (M.height_le n p)).trans (Nat.le_succ _)
  have heval : ∀ y, Mt.eval y = M.accepts (patch B n y) n := by
    intro y
    have hacc : Mt.acc y = M.acc (patch B n y) n := by
      unfold PPTreeMachine.acc PPOracleMachine.acc
      congr 1
      apply Finset.filter_congr
      intro p _
      show (compileQT enc bg (M.tree n p)).eval y = true ↔ _
      rw [compileQT_eval, hslice, getD_false_eq_true_iff']
    unfold PPTreeMachine.eval PPOracleMachine.accepts
    rw [hacc]
  have hcomp : ∀ y, Mt.eval y = ombBool N y := by
    intro y
    rw [heval, hall y]
    unfold lomb
    rw [sliceOf_patch]
  have hlb := ppTree_omb_paths_lb (Nat.succ_pos _) Mt hdepth hcomp
  have hpaths : (Mt.paths : ℝ) ≤ 2 ^ t := by
    have h1 : M.paths n ≤ 2 ^ t :=
      (M.paths_le n).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact_mod_cast h1
  have hgood' := hgood
  unfold Good at hgood'
  have : (3 : ℝ) ^ (N / (32 * t ^ 2)) ≤ 2 * 2 ^ t + 1 := by linarith
  exact absurd this (not_le.mpr hgood')

/-! ## Section 4: Polynomials Lose to Exponentials -/

private theorem sq_le_two_pow (s : ℕ) (hs : 4 ≤ s) : s ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
      rw [pow_succ 2 s]
      nlinarith

/-- For every polynomial bound `D (n + 1)^K` and every `b`, some `n ≥ b` has `D (n + 1)^K ≤ 2ⁿ`. -/
theorem exists_poly_le_two_pow (D K b : ℕ) : ∃ n, b ≤ n ∧ D * (n + 1) ^ K ≤ 2 ^ n := by
  let s : ℕ := D + K + b + 4
  have hs4 : 4 ≤ s := by omega
  have hsq := sq_le_two_pow s hs4
  have hlin : D + s * K + 1 ≤ 2 ^ s := by
    have h0 : s * (K + 2) ≤ s * s := Nat.mul_le_mul_left s (by omega)
    have h1 : s * (K + 2) = s * K + 2 * s := by ring
    have h2 : s * s = s ^ 2 := (pow_two s).symm
    omega
  have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  refine ⟨2 ^ s - 1, ?_, ?_⟩
  · have := Nat.lt_two_pow_self (n := s)
    omega
  · have hn1 : 2 ^ s - 1 + 1 = 2 ^ s := Nat.sub_add_cancel hpos
    rw [hn1, ← pow_mul]
    have hD : D ≤ 2 ^ D := (Nat.lt_two_pow_self).le
    calc
      D * 2 ^ (s * K) ≤ 2 ^ D * 2 ^ (s * K) := Nat.mul_le_mul_right _ hD
      _ = 2 ^ (D + s * K) := (pow_add 2 D (s * K)).symm
      _ ≤ 2 ^ (2 ^ s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Every clocked polynomial-time `PP` machine satisfies the growth condition at arbitrarily
large lengths. -/
theorem exists_good (M : PPOracleMachine) (b : ℕ) : ∃ n, b ≤ n ∧ Good M n := by
  obtain ⟨n, hbn, hpoly⟩ := exists_poly_le_two_pow (32 * (M.c + 3) ^ 3) (3 * M.k) b
  refine ⟨n, hbn, ?_⟩
  have htime0 := M.time_poly n
  set T : ℕ := M.time n + 1 with hT
  set u : ℕ := (n + 1) ^ M.k with hu
  have hu1 : 1 ≤ u := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have htime : M.time n ≤ M.c * u := htime0
  have hT2 : T + 2 ≤ (M.c + 3) * u := by
    have hexp : (M.c + 3) * u = M.c * u + 3 * u := by ring
    omega
  have hcube : 32 * T ^ 2 * (T + 2) ≤ 2 ^ n := by
    have h1 : 32 * T ^ 2 * (T + 2) ≤ 32 * (T + 2) ^ 3 := by
      have : T ^ 2 ≤ (T + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    have h2 : (T + 2) ^ 3 ≤ ((M.c + 3) * u) ^ 3 := Nat.pow_le_pow_left hT2 3
    have h3 : ((M.c + 3) * u) ^ 3 = (M.c + 3) ^ 3 * (n + 1) ^ (3 * M.k) := by
      rw [mul_pow, hu, ← pow_mul, Nat.mul_comm M.k 3]
    calc
      32 * T ^ 2 * (T + 2) ≤ 32 * (T + 2) ^ 3 := h1
      _ ≤ 32 * ((M.c + 3) * u) ^ 3 := Nat.mul_le_mul_left _ h2
      _ = 32 * (M.c + 3) ^ 3 * (n + 1) ^ (3 * M.k) := by rw [h3]; ring
      _ ≤ 2 ^ n := hpoly
  have hden : 0 < 32 * T ^ 2 := by positivity
  have hq : T + 2 ≤ 2 ^ n / (32 * T ^ 2) :=
    (Nat.le_div_iff_mul_le hden).mpr (by nlinarith)
  have hnat : 2 * 2 ^ T + 1 < 3 ^ (2 ^ n / (32 * T ^ 2)) := by
    have h3 : 3 ^ (T + 2) ≤ 3 ^ (2 ^ n / (32 * T ^ 2)) := Nat.pow_le_pow_right (by norm_num) hq
    have h4 : 2 ^ T ≤ 3 ^ T := Nat.pow_le_pow_left (by norm_num) T
    have h5 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    have h6 : 3 ^ (T + 2) = 9 * 3 ^ T := by rw [pow_add]; ring
    omega
  unfold Good
  rw [← hT]
  exact_mod_cast hnat

/-! ## Section 5: The Infinite Oracle -/

/-- A stage length for machine `M` beyond the bound `b`. -/
noncomputable def chooseLen (M : PPOracleMachine) (b : ℕ) : ℕ :=
  Classical.choose (exists_good M b)

/-- The chosen stage length is beyond `b` and satisfies the growth condition. -/
theorem chooseLen_spec (M : PPOracleMachine) (b : ℕ) :
    b ≤ chooseLen M b ∧ Good M (chooseLen M b) :=
  Classical.choose_spec (exists_good M b)

/-- A slice filling defeating `M` at length `n` over background `B`. -/
noncomputable def chooseY (M : PPOracleMachine) (n : ℕ) (B : Orc) (h : Good M n) :
    Fin (2 ^ n) → Bool :=
  Classical.choose (diag_stage M n B h)

/-- The chosen filling defeats `M`. -/
theorem chooseY_spec (M : PPOracleMachine) (n : ℕ) (B : Orc) (h : Good M n) :
    M.accepts (patch B n (chooseY M n B h)) n ≠ lomb (patch B n (chooseY M n B h)) n :=
  Classical.choose_spec (diag_stage M n B h)

/-- The oracle and the length bound after `e` stages: all lengths `≥` the bound are still empty
of modifications, and stage `e` defeats machine `Ms e`. -/
noncomputable def stage (Ms : ℕ → PPOracleMachine) : ℕ → Orc × ℕ
  | 0 => (fun _ _ => false, 0)
  | e + 1 =>
      let s := stage Ms e
      let n := chooseLen (Ms e) s.2
      (patch s.1 n (chooseY (Ms e) n s.1 (chooseLen_spec (Ms e) s.2).2),
        max (n + 1) ((Ms e).time n + 2))

/-- The length used by stage `e`. -/
noncomputable def stageLen (Ms : ℕ → PPOracleMachine) (e : ℕ) : ℕ :=
  chooseLen (Ms e) (stage Ms e).2

/-- Unfolding one stage: the oracle after stage `e + 1` patches slice `stageLen Ms e`. -/
theorem stage_succ_fst (Ms : ℕ → PPOracleMachine) (e : ℕ) :
    (stage Ms (e + 1)).1 = patch (stage Ms e).1 (stageLen Ms e)
      (chooseY (Ms e) (stageLen Ms e) (stage Ms e).1 (chooseLen_spec (Ms e) (stage Ms e).2).2) :=
  rfl

/-- Stage `e` works at a length no smaller than the current bound. -/
theorem bound_le_stageLen (Ms : ℕ → PPOracleMachine) (e : ℕ) : (stage Ms e).2 ≤ stageLen Ms e :=
  (chooseLen_spec (Ms e) (stage Ms e).2).1

/-- The bound after stage `e` exceeds the stage length. -/
theorem stageLen_lt_bound (Ms : ℕ → PPOracleMachine) (e : ℕ) :
    stageLen Ms e < (stage Ms (e + 1)).2 := by
  show stageLen Ms e < max (stageLen Ms e + 1) ((Ms e).time (stageLen Ms e) + 2)
  omega

/-- The bound after stage `e` exceeds every query length of machine `Ms e` at its stage length. -/
theorem time_lt_bound (Ms : ℕ → PPOracleMachine) (e : ℕ) :
    (Ms e).time (stageLen Ms e) < (stage Ms (e + 1)).2 := by
  show (Ms e).time (stageLen Ms e) < max (stageLen Ms e + 1) ((Ms e).time (stageLen Ms e) + 2)
  omega

/-- Bounds are monotone across stages. -/
theorem bound_mono (Ms : ℕ → PPOracleMachine) (e : ℕ) :
    ∀ d, (stage Ms e).2 ≤ (stage Ms (e + d)).2
  | 0 => le_rfl
  | d + 1 => (bound_mono Ms e d).trans
      (((bound_le_stageLen Ms (e + d)).trans (stageLen_lt_bound Ms (e + d)).le))

/-- After `e` stages the bound is at least `e`. -/
theorem le_bound (Ms : ℕ → PPOracleMachine) : ∀ e, e ≤ (stage Ms e).2
  | 0 => le_rfl
  | e + 1 => by
      have h1 := le_bound Ms e
      have h2 := bound_le_stageLen Ms e
      have h3 := stageLen_lt_bound Ms e
      omega

/-- Later stages never change lengths below an earlier bound. -/
theorem stage_agree (Ms : ℕ → PPOracleMachine) (e : ℕ) :
    ∀ d n' i, n' < (stage Ms e).2 → (stage Ms (e + d)).1 n' i = (stage Ms e).1 n' i
  | 0, _, _, _ => rfl
  | d + 1, n', i, hn' => by
      have hne : n' ≠ stageLen Ms (e + d) := by
        have h1 := bound_mono Ms e d
        have h2 := bound_le_stageLen Ms (e + d)
        omega
      rw [← Nat.add_assoc, stage_succ_fst, patch_of_ne _ _ _ hne]
      exact stage_agree Ms e d n' i hn'

/-- The limit oracle: length `n'` is read off after stage `n' + 1`, when it is final. -/
noncomputable def finalOracle (Ms : ℕ → PPOracleMachine) : Orc :=
  fun n' i => (stage Ms (n' + 1)).1 n' i

/-- The limit oracle agrees with every stage below that stage's bound. -/
theorem finalOracle_agree (Ms : ℕ → PPOracleMachine) (e n' i : ℕ) (hn' : n' < (stage Ms e).2) :
    finalOracle Ms n' i = (stage Ms e).1 n' i := by
  unfold finalOracle
  rcases le_total e (n' + 1) with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]
    exact stage_agree Ms e d n' i hn'
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]
    exact (stage_agree Ms (n' + 1) d n' i (lt_of_lt_of_le (Nat.lt_succ_self n') (le_bound Ms _))).symm

/-- **Main Theorem 2: Beigel's oracle (`beigel_oracle_separation`).** For every sequence of
clocked polynomial-time `PP` oracle machines there is an oracle `A` such that `L_OMB(A)` is
decided by the `(n + 1)`-query `P^{NP^A}` binary search at every length, while every machine in
the sequence errs on `L_OMB(A)` at some length. -/
theorem beigel_oracle_separation (Ms : ℕ → PPOracleMachine) :
    ∃ A : Orc,
      (∀ n, ClockedOracle.outcome (ombSearchTree n) (existsAbove n (A n)) = some (lomb A n) ∧
        qtHeight (ombSearchTree n) = n + 1) ∧
      ∀ e, ∃ n, (Ms e).accepts A n ≠ lomb A n := by
  refine ⟨finalOracle Ms, fun n => lomb_in_PNP _ n, fun e => ⟨stageLen Ms e, ?_⟩⟩
  have hdef := chooseY_spec (Ms e) (stageLen Ms e) (stage Ms e).1
    (chooseLen_spec (Ms e) (stage Ms e).2).2
  rw [← stage_succ_fst] at hdef
  have hacc : (Ms e).accepts (finalOracle Ms) (stageLen Ms e) =
      (Ms e).accepts (stage Ms (e + 1)).1 (stageLen Ms e) :=
    (Ms e).accepts_congr _ _ _ fun n' i hn' =>
      finalOracle_agree Ms (e + 1) n' i (lt_of_le_of_lt hn' (time_lt_bound Ms e))
  have hlomb : lomb (finalOracle Ms) (stageLen Ms e) = lomb (stage Ms (e + 1)).1 (stageLen Ms e) :=
    lomb_congr _ _ _ fun i => finalOracle_agree Ms (e + 1) _ i (stageLen_lt_bound Ms e)
  rw [hacc, hlomb]
  exact hdef

/-- **Main Theorem 3: relativization barrier (`no_relativizing_PNP_in_PP`).** For every sequence
of clocked polynomial-time `PP` oracle machines, it is false that for every oracle `A` some
machine of the sequence decides `L_OMB(A) ∈ P^{NP^A}`. Hence no relativizing proof establishes
`P^{NP} ⊆ PP`, and none sharpens Toda's `PH ⊆ P^{PP}` to `PH ⊆ PP`. -/
theorem no_relativizing_PNP_in_PP (Ms : ℕ → PPOracleMachine) :
    ¬ ∀ A : Orc, ∃ e, ∀ n, (Ms e).accepts A n = lomb A n := by
  intro h
  obtain ⟨A, _, hsep⟩ := beigel_oracle_separation Ms
  obtain ⟨e, he⟩ := h A
  obtain ⟨n, hn⟩ := hsep e
  exact hn (he n)

end PNP.BeigelOraclePNPvPPTheorem
