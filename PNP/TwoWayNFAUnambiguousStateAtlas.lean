/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PetrovOkhotin2NFAtoUFACore
import PNP.OrderedPrefixTableRankTheorem
import PNP.PetrovOkhotinOptimalityBarrierTheorem
import PNP.RS59FiniteAutomataCore
import PNP.RS59TwoWayCrossingTableCore
import PNP.RS59DecisionAndSeparationTheorem

/-!
# Two-Way NFA to Unambiguous Finite Automaton State Complexity Atlas

Top-level synthesis module for Semyon Petrov and Alexander Okhotin, *"A Lower Bound on the
State Complexity of Transforming Two-Way Nondeterministic Finite Automata to Unambiguous Finite
Automata"* (`https://arxiv.org/abs/2412.06283`, 2024; DLT 2025,
`https://doi.org/10.1007/978-3-032-01475-7_8`), integrated with the Rabin–Scott (1959) two-way
automata and Shepherdson crossing-table formalization.

This atlas aggregates, without direct `Mathlib` imports:
- **Exact rank and combinatorial formula (`Theorems 1–4`):** Any UFA recognizing the language of
  the `n`-state universal 2NFA `universal2NFA n hn` (`n ≥ 1`) requires at least `po24Bound n`
  states (`po24_2nfa_to_ufa_lower_bound`), equal to the `ℚ`-rank of `universalMatrix n` and
  `orderedMatrix n` and to `|OrderedPrefixTable n|`.
- **Repaired Stirling asymptotic and classical separations (`Theorem 5`):**
  `(n + 1) * (Nat.factorial n)^2 ≤ 2 * po24Bound n` (`1 ≤ n`) via
  `Nat.stirlingSecond (n + 1) n = (n + 1).choose 2`, together with `2^n * n! < po24Bound n` and
  `2n * n! < po24Bound n` for all `n ≥ 3`.
- **Schmidt-rank optimality barrier (`Theorem 6`):** For every finite-state `TwoWayNFA Q α`,
  every Schmidt matrix has `ℚ`-rank at most `po24Bound (Fintype.card Q)`.
- **Deterministic crossing-table contrast (`RS59`):** Every `TwoWayDFA` converts cleanly to an
  unambiguous `RS59NFA` via Shepherdson's construction (`shepherdson_2dfa_to_1dfa`,
  `dfaToNFA_isUnambiguous`), contrasting with the super-exponential-factorial lower bound for
  `TwoWayNFA` → UFA determinization/unambiguization.
-/

namespace PNP.TwoWayNFAUnambiguousStateAtlas

open PNP.PetrovOkhotin2NFAtoUFACore
open PNP.OrderedPrefixTableRankTheorem
open PNP.PetrovOkhotinOptimalityBarrierTheorem
open PNP.RS59FiniteAutomataCore
open PNP.RS59TwoWayCrossingTableCore
open PNP.RS59DecisionAndSeparationTheorem

/-- End-to-end Petrov–Okhotin state-complexity and optimality package for a given state count
`n ≥ 1`. -/
structure PO24StateComplexityPackage (n : ℕ) where
  -- Positivity witness `n ≥ 1`.
  hn : 0 < n
  -- Matrix reduction and full row rank identity (`Theorems 1–3`, `Corollary 1`).
  rank_eq_bound :
    (universalMatrix n).rank = po24Bound n ∧
    (orderedMatrix n).rank = po24Bound n ∧
    Fintype.card (OrderedPrefixTable n) = po24Bound n
  -- Lower bound for every UFA recognizing `L(universal2NFA n hn)` (`Theorem 4`).
  ufa_lower_bound :
    ∀ {Q : Type} [Fintype Q] (U : RS59NFA Q (UniversalSym n)),
      IsUnambiguousNFA U →
      (∀ w, U.accepts w ↔ (universal2NFA n hn).accepts w) →
      po24Bound n ≤ Fintype.card Q
  -- Repaired Stirling `k = n` bound (`Theorem 5`, natural-number and rational forms).
  stirling_lower_bound :
    (n + 1) * (Nat.factorial n) ^ 2 ≤ 2 * po24Bound n ∧
    ((n + 1 : ℚ) / 2) * (Nat.factorial n : ℚ) ^ 2 ≤ (po24Bound n : ℚ)
  -- Schmidt-rank optimality barrier for every `n`-state 2NFA (`Theorem 6`).
  optimality_barrier :
    ∀ {Q α ι κ : Type} [Fintype Q] [Fintype κ] (_hQ : Fintype.card Q = n)
      (A : TwoWayNFA Q α) (X : ι → List α) (Y : κ → List α),
      (schmidtMatrix A.accepts X Y).rank ≤ po24Bound n

/-- Canonical constructor for `PO24StateComplexityPackage n` for all `n ≥ 1`. -/
theorem mkPO24Package {n : ℕ} (hn : 0 < n) : PO24StateComplexityPackage n :=
  { hn := hn
    rank_eq_bound :=
      ⟨(universalMatrix_rank_eq_card_ordered n).trans (orderedPrefixTable_card_eq_po24Bound n),
       (orderedMatrix_rank_eq_card n).trans (orderedPrefixTable_card_eq_po24Bound n),
       orderedPrefixTable_card_eq_po24Bound n⟩
    ufa_lower_bound := fun U hU hL => po24_2nfa_to_ufa_lower_bound hn U hU hL
    stirling_lower_bound := ⟨two_mul_po24Bound_ge hn, po24Bound_ge_rat hn⟩
    optimality_barrier := fun hQ A X Y => hQ ▸ arbitrary_2nfa_schmidt_rank_le A X Y }

/-- **Universal 2NFA Strict Classical-Barrier Separation:** For every `n ≥ 3`, every unambiguous
NFA `U` recognizing `L(universal2NFA n hn)` strictly exceeds both `2^n · n!` and `2n · n!` states,
and satisfies `((n + 1)/2) * (n!)^2 ≤ |Q|`. -/
theorem universal2NFA_strictly_exceeds_classical_barriers {n : ℕ} (hn : 3 ≤ n)
    {Q : Type} [Fintype Q] (U : RS59NFA Q (UniversalSym n)) (hU : IsUnambiguousNFA U)
    (hL : ∀ w, U.accepts w ↔ (universal2NFA n (Nat.lt_of_lt_of_le (by decide) hn)).accepts w) :
    2 ^ n * Nat.factorial n < Fintype.card Q ∧
    2 * n * Nat.factorial n < Fintype.card Q ∧
    ((n + 1 : ℚ) / 2) * (Nat.factorial n : ℚ) ^ 2 ≤ (Fintype.card Q : ℚ) := by
  have hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  have hlb := po24_2nfa_to_ufa_lower_bound hnpos U hU hL
  have hrat : (po24Bound n : ℚ) ≤ (Fintype.card Q : ℚ) := Nat.cast_le.mpr hlb
  refine ⟨lt_of_lt_of_le (po24Bound_gt_two_pow_mul_factorial hn) hlb,
    lt_of_lt_of_le (po24Bound_gt_two_mul_n_mul_factorial hn) hlb,
    le_trans (po24Bound_ge_rat hnpos) hrat⟩

/-- **Shepherdson 2DFA → Unambiguous 1NFA Bridge:** Every `TwoWayDFA Q α` (`[Fintype Q]`,
`[DecidableEq Q]`) admits an unambiguous one-way NFA `RS59NFA.dfaToNFA (shepherdsonDFA A)`
recognizing the exact same language as `A`. -/
theorem twoWayDFA_has_equivalent_unambiguousNFA {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : TwoWayDFA Q α) :
    let N := RS59NFA.dfaToNFA (shepherdsonDFA A)
    IsUnambiguousNFA N ∧ ∀ w, N.accepts w ↔ A.accepts w := by
  refine ⟨dfaToNFA_isUnambiguous (shepherdsonDFA A), fun w => ?_⟩
  exact (RS59NFA.dfaToNFA_accepts (shepherdsonDFA A) w).trans (shepherdson_2dfa_to_1dfa A w)

/-- **Combined Rank-Exactness and Barrier Theorem (`Theorems 1–6`):** Unifies matrix reduction,
linear independence, Stirling exact enumeration, the repaired `k = n` lower bound, the strict
`2^n · n!` and `2n · n!` separations, concrete witness values for `n = 1..4`, the Schmidt-rank
optimality barrier, and Rabin–Scott's two-way/one-way and exponential NFA-to-DFA anchors. -/
theorem po24_2nfa_to_ufa_atlas_theorem :
    (∀ (n : ℕ) (hn : 0 < n) {Q : Type} [Fintype Q] (U : RS59NFA Q (UniversalSym n)),
      IsUnambiguousNFA U →
      (∀ w, U.accepts w ↔ (universal2NFA n hn).accepts w) →
      po24Bound n ≤ Fintype.card Q) ∧
    (∀ n : ℕ, 1 ≤ n → (n + 1) * (Nat.factorial n) ^ 2 ≤ 2 * po24Bound n) ∧
    (∀ n : ℕ, 3 ≤ n → 2 ^ n * Nat.factorial n < po24Bound n ∧
      2 * n * Nat.factorial n < po24Bound n) ∧
    (∀ {Q α ι κ : Type} [Fintype Q] [Fintype κ]
      (A : TwoWayNFA Q α) (X : ι → List α) (Y : κ → List α),
      (schmidtMatrix A.accepts X Y).rank ≤ po24Bound (Fintype.card Q)) ∧
    (po24Bound 1 = 1 ∧ po24Bound 2 = 7 ∧ po24Bound 3 = 115 ∧ po24Bound 4 = 3451 ∧
      Nat.stirlingSecond 3 2 = 3 ∧ (3 + 1) * (Nat.factorial 3) ^ 2 ≤ 2 * po24Bound 3) ∧
    (∀ {α : Type} (L : List α → Prop),
      (RecognizedBy2DFA L ↔ RecognizedBy1DFA L) ∧ (RecognizedBy1DFA L ↔ RecognizedByNFA L)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ w, (nthFromEndNFA k).subsetDFA.accepts w ↔ (nthFromEndNFA k).accepts w) ∧
      Fintype.card (Finset (Fin (k + 1))) = 2 ^ (k + 1)) := by
  refine ⟨fun _ hn _ _ U hU hL => po24_2nfa_to_ufa_lower_bound hn U hU hL,
    fun _ hn => two_mul_po24Bound_ge hn,
    fun _ hn => ⟨po24Bound_gt_two_pow_mul_factorial hn,
      po24Bound_gt_two_mul_n_mul_factorial hn⟩,
    fun A X Y => arbitrary_2nfa_schmidt_rank_le A X Y,
    po24_erratum_thm5_witness,
    fun L => ⟨(rs59_two_way_eq_one_way L).1, (rs59_two_way_eq_one_way L).2.1⟩,
    fun _ hk =>
      ⟨fun w => ((rs59_nfa_to_dfa_exp_separation hk).2.2.1 w).trans
        ((rs59_nfa_to_dfa_exp_separation hk).2.1 w).symm,
       (rs59_nfa_to_dfa_exp_separation hk).2.2.2.1⟩⟩

end PNP.TwoWayNFAUnambiguousStateAtlas
