/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IK22CliqueCocliqueProductBound

/-!
# Indzhev–Kiefer UFA Complementation Upper and Lower Bounds (Theorem 3 & Proposition 11)

Formalizes the main automata-theoretic theorems of Emil Indzhev and Stefan Kiefer,
*"On Complementing Unambiguous Automata and Graphs With Many Cliques and Cocliques"*
(*Information Processing Letters* 177, 106270, 2022, `https://doi.org/10.1016/j.ipl.2022.106270`,
`https://arxiv.org/abs/2105.07470`), strictly via squared `Nat` inequalities (without
measure theory, square roots, or logarithms):

1. **Forward/Backward Determinization Dichotomy (`ik22_fwd_or_bwd_bound`):**
   For every finite `n`-state UFA `N`, either `|Q_f|^2 ≤ (n + 1) * 2^n` or
   `|Q_b|^2 ≤ (n + 1) * 2^n` (equivalently `(min |Q_f| |Q_b|)^2 ≤ (n + 1) * 2^n`).
2. **Main Complementation Upper Bound (`ik22_theorem3_ufa_complement_bound`, `Theorem 3`):**
   Every `n`-state UFA `N` admits a complement UFA `U` with `m` states satisfying
   `m^2 ≤ (n + 1) * 2^n` (covering `n ≥ 0`, including `n = 0`).
3. **Exponential Separation vs General NFA Complementation & Jirásek et al. Threshold:**
   For every `n ≥ 2`, `m < 2^n` (`ik22_strictly_below_two_pow_n`), and for every `n ≥ 6`,
   `m^4 < (2^n)^3` (`ik22_sub_three_quarters_exp_from_six`, i.e., `m < 2^{0.75 n}`).
4. **Tightness for Forward/Backward Complementation (`ik22_prop11_tightness_witness`,
   `Proposition 11`):**
   For every `n ≥ 0`, there is an `n`-state UFA `N` over a finite alphabet whose forward and
   backward determinizations both satisfy `(n + 1) * 2^n ≤ 4 * |Q_f|^2` and
   `(n + 1) * 2^n ≤ 4 * |Q_b|^2`.
5. **Edge-Case & Small-`n` Witnesses (`ik22_zero_state_edge_case`, `ik22_small_n_witnesses`):**
   Verifies `n = 0` (`|Q_f| = |Q_b| = 1 = (0 + 1) * 2^0`) and explicit split/complete witnesses
   for `n = 0..4`.
-/

namespace PNP.IK22UFAComplementTheorem

open PNP.RS59FiniteAutomataCore
open PNP.IK22UFABackwardAndGraphCore
open PNP.IK22CliqueCocliqueProductBound

/-! ## Section 1: Main Complementation Theorem (Theorem 3) and Separation Bounds -/

section MainTheorem

/-- **Forward/Backward Determinization Dichotomy:** for every finite UFA `N` on `Q`,
either `(fwdCount N)^2 ≤ (|Q| + 1) * 2^|Q|` or `(bwdCount N)^2 ≤ (|Q| + 1) * 2^|Q|`, and hence
`(min (fwdCount N) (bwdCount N))^2 ≤ (|Q| + 1) * 2^|Q|`. -/
theorem ik22_fwd_or_bwd_bound {Q α : Type} [Fintype Q] [DecidableEq Q]
    {N : RS59NFA Q α} (hU : IsUFA N) :
    (fwdCount N ^ 2 ≤ (Fintype.card Q + 1) * 2 ^ Fintype.card Q ∨
      bwdCount N ^ 2 ≤ (Fintype.card Q + 1) * 2 ^ Fintype.card Q) ∧
    (min (fwdCount N) (bwdCount N)) ^ 2 ≤ (Fintype.card Q + 1) * 2 ^ Fintype.card Q := by
  obtain ⟨hf_le, hb_le⟩ := ik22_lemma5_ufa_to_graph hU
  have hmin_le : min (fwdCount N) (bwdCount N) ≤
      min (reachGraph N).cliques.card (reachGraph N).cocliques.card :=
    le_min (le_trans (min_le_left _ _) hf_le) (le_trans (min_le_right _ _) hb_le)
  have hmin_sq : (min (fwdCount N) (bwdCount N)) ^ 2 ≤
      (Fintype.card Q + 1) * 2 ^ Fintype.card Q :=
    (Nat.pow_le_pow_left hmin_le 2).trans (min_cliques_cocliques_sq_le (reachGraph N))
  refine ⟨?_, hmin_sq⟩
  rcases le_total (fwdCount N) (bwdCount N) with hle | hle
  · left; simpa [min_eq_left hle] using hmin_sq
  · right; simpa [min_eq_right hle] using hmin_sq

/-- **Indzhev–Kiefer Theorem 3 (`thm:main`):** for every `n`-state UFA `N` (`n ≥ 0`), there
exists a UFA `U` recognizing the complement language `{ w | ¬ N.accepts w }` whose state count
`m = Fintype.card Q'` satisfies `m^2 ≤ (n + 1) * 2^n`. -/
theorem ik22_theorem3_ufa_complement_bound {Q α : Type} [Fintype Q] [DecidableEq Q]
    {N : RS59NFA Q α} (hU : IsUFA N) :
    ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (U : RS59NFA Q' α),
      IsUFA U ∧ (∀ w, U.accepts w ↔ ¬ N.accepts w) ∧
      (Fintype.card Q') ^ 2 ≤ (Fintype.card Q + 1) * 2 ^ Fintype.card Q := by
  obtain ⟨Q', hF', hD', U, hUU, hAcc, hcard⟩ := ik22_lemma4_min_fwd_bwd_complement N
  refine ⟨Q', hF', hD', U, hUU, hAcc, ?_⟩
  exact (Nat.pow_le_pow_left hcard 2).trans (ik22_fwd_or_bwd_bound hU).2

private theorem succ_lt_two_pow_of_two_le {n : ℕ} (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by decide : 1 < 2) hn)) with
        h | h
      · subst h; decide
      · have ih' := ih h
        calc
          n + 1 + 1 < 2 * (n + 1) := by omega
          _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih' (by decide)
          _ = 2 ^ (n + 1) := by ring

private theorem succ_sq_lt_two_pow_of_six_le {n : ℕ} (hn : 6 ≤ n) : (n + 1) ^ 2 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases eq_or_lt_of_le hn with h | h
      · have hn5 : n = 5 := by omega
        subst hn5
        decide
      · have hn6 : 6 ≤ n := Nat.lt_succ_iff.mp h
        have ih' := ih hn6
        have hnn : 2 < n * n := by
          calc
            2 < 6 := by decide
            _ ≤ n := hn6
            _ ≤ n * n := Nat.le_mul_self n
        have hstep : (n + 1 + 1) ^ 2 < 2 * (n + 1) ^ 2 := by
          have hexp1 : (n + 1 + 1) ^ 2 = n * n + 4 * n + 4 := by ring
          have hexp2 : 2 * (n + 1) ^ 2 = 2 * (n * n) + 4 * n + 2 := by ring
          omega
        calc
          (n + 1 + 1) ^ 2 < 2 * (n + 1) ^ 2 := hstep
          _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih' (by decide)
          _ = 2 ^ (n + 1) := by ring

/-- Strict separation below the `2^n` general NFA complementation barrier: for every UFA `N`
with `n ≥ 2` states, any witness `Q'` satisfying `(Fintype.card Q')^2 ≤ (n + 1) * 2^n` satisfies
`Fintype.card Q' < 2^n` (strictly below Rabin–Scott / Meyer–Fischer `2^n` NFA blowup). -/
theorem ik22_strictly_below_two_pow_n {n m : ℕ} (hn : 2 ≤ n) (hm : m ^ 2 ≤ (n + 1) * 2 ^ n) :
    m < 2 ^ n := by
  have hlt1 : (n + 1) * 2 ^ n < 2 ^ n * 2 ^ n :=
    Nat.mul_lt_mul_of_pos_right (succ_lt_two_pow_of_two_le hn) (pow_pos (by decide) n)
  have hlt2 : m ^ 2 < (2 ^ n) ^ 2 := by
    calc
      m ^ 2 ≤ (n + 1) * 2 ^ n := hm
      _ < 2 ^ n * 2 ^ n := hlt1
      _ = (2 ^ n) ^ 2 := (sq _).symm
  by_contra hge
  have hle : 2 ^ n ≤ m := Nat.le_of_not_lt hge
  have hsq : (2 ^ n) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hle 2
  omega

/-- Strict `m < 2^{3n/4}` bound for all `n ≥ 6` (`m^4 < (2^n)^3`), strictly beating Jirásek et
al.'s `n * 2^{0.786 n}` (`Proposition 2`) in pure `Nat` arithmetic. -/
theorem ik22_sub_three_quarters_exp_from_six {n m : ℕ} (hn : 6 ≤ n)
    (hm : m ^ 2 ≤ (n + 1) * 2 ^ n) :
    m ^ 4 < (2 ^ n) ^ 3 := by
  have hlt_sq : (n + 1) ^ 2 < 2 ^ n := succ_sq_lt_two_pow_of_six_le hn
  have hpow4 : m ^ 4 ≤ (n + 1) ^ 2 * (2 ^ n) ^ 2 := by
    calc
      m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ ((n + 1) * 2 ^ n) ^ 2 := Nat.pow_le_pow_left hm 2
      _ = (n + 1) ^ 2 * (2 ^ n) ^ 2 := mul_pow _ _ _
  have hlt_cube : (n + 1) ^ 2 * (2 ^ n) ^ 2 < (2 ^ n) ^ 3 := by
    calc
      (n + 1) ^ 2 * (2 ^ n) ^ 2 < 2 ^ n * (2 ^ n) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlt_sq (pow_pos (pow_pos (by decide) n) 2)
      _ = (2 ^ n) ^ 3 := by ring
  exact Nat.lt_of_le_of_lt hpow4 hlt_cube

end MainTheorem

/-! ## Section 2: Tightness for Forward/Backward Complementation (Proposition 11) & Witnesses -/

section TightnessAndWitnesses

/-- **Indzhev–Kiefer Proposition 11 (`prop:tight-Jirasek`):** for every `n ≥ 0`, there exists a
finite alphabet `α` (`IKConverseSym (Fin n)`) and an `n`-state UFA `N : RS59NFA (Fin n) α` such
that BOTH its forward and backward determinizations require at least `(1/2) * sqrt(n + 1) * 2^{n/2}`
states in exact squared `Nat` form: `(n + 1) * 2^n ≤ 4 * (fwdCount N)^2` and
`(n + 1) * 2^n ≤ 4 * (bwdCount N)^2`. -/
theorem ik22_prop11_tightness_witness (n : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (N : RS59NFA (Fin n) α),
      IsUFA N ∧
      (n + 1) * 2 ^ n ≤ 4 * (fwdCount N) ^ 2 ∧
      (n + 1) * 2 ^ n ≤ 4 * (bwdCount N) ^ 2 := by
  obtain ⟨G, hcl, hco⟩ := ik22_theorem10_graph_clique_coclique_bounds.2 n
  obtain ⟨hU, hfwd, hbwd⟩ := ik22_lemma6_graph_to_ufa G
  refine ⟨IKConverseSym (Fin n), inferInstance, inferInstance, converseUFA G, hU, ?_, ?_⟩
  · exact hcl.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hfwd 2))
  · exact hco.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbwd 2))

/-- **`n = 0` Boundary Case Witness:** for every `0`-state NFA `N : RS59NFA (Fin 0) α`, both
forward and backward determinizations have `1` reachable state (`{∅}`), `N` is vacuously a UFA,
and `(0 + 1) * 2^0 = 1` matches `1^2 ≤ 1` (showing why `(n + 1)` rather than `n` is essential at
`n = 0`). -/
theorem ik22_zero_state_edge_case {α : Type} (N : RS59NFA (Fin 0) α) :
    IsUFA N ∧
      fwdCount N = 1 ∧
      bwdCount N = 1 ∧
      (Fintype.card (Fin 0) + 1) * 2 ^ Fintype.card (Fin 0) = 1 ∧
      (fwdCount N) ^ 2 ≤ (Fintype.card (Fin 0) + 1) * 2 ^ Fintype.card (Fin 0) := by
  refine ⟨fun w => ⟨fun r => False.elim (Fin.elim0 (r.state 0))⟩,
    fwdCount_eq_one_of_isEmpty N, bwdCount_eq_one_of_isEmpty N, ?_, ?_⟩
  · simp
  · rw [fwdCount_eq_one_of_isEmpty N]
    simp

/-- Verified small-`n` witnesses (`n = 0..4`): exact `completeGraph` clique/coclique products
(`1, 4, 12, 32, 80`) and explicit split-graph `(k, n)` parameters satisfying both Theorem 10
squared lower bounds `(n + 1) * 2^n ≤ 4 * (2^k)^2` and `(n + 1) * 2^n ≤ 4 * ((k + 1) * 2^(n - k))^2`. -/
theorem ik22_small_n_witnesses :
    ((completeGraph 0).cliques.card * (completeGraph 0).cocliques.card = 1 ∧
     (completeGraph 1).cliques.card * (completeGraph 1).cocliques.card = 4 ∧
     (completeGraph 2).cliques.card * (completeGraph 2).cocliques.card = 12 ∧
     (completeGraph 3).cliques.card * (completeGraph 3).cocliques.card = 32 ∧
     (completeGraph 4).cliques.card * (completeGraph 4).cocliques.card = 80) ∧
    (∀ n ∈ [0, 1, 2, 3, 4], ∃ k ≤ n,
      (n + 1) * 2 ^ n ≤ 4 * (2 ^ k) ^ 2 ∧
      (n + 1) * 2 ^ n ≤ 4 * ((k + 1) * 2 ^ (n - k)) ^ 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using (completeGraph_cliques_mul_cocliques 0).2.2
  · simpa using (completeGraph_cliques_mul_cocliques 1).2.2
  · simpa using (completeGraph_cliques_mul_cocliques 2).2.2
  · simpa using (completeGraph_cliques_mul_cocliques 3).2.2
  · simpa using (completeGraph_cliques_mul_cocliques 4).2.2
  · intro n _
    exact ik_optimal_split_k n

end TightnessAndWitnesses

end PNP.IK22UFAComplementTheorem
