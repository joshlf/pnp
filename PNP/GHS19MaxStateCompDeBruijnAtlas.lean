/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MF71AutomataSuccinctnessCore
import PNP.GHS19DeBruijnFactorEulerCore
import PNP.GHS19UniformLangStateCompCore
import PNP.GHS19ConjugateDeBruijnMaxSCTheorem

/-!
# Maximal State Complexity and Generalized de Bruijn Words: Atlas

This module collects the main results of the formalization of D. Gabric, Š. Holub, and
J. Shallit, *Maximal state complexity and generalized de Bruijn words*, Information and Computation
284 (2022), article 104689, `doi:10.1016/j.ic.2021.104689` (author version
`doi:10.48550/arXiv.1903.05442`), and restates them in terms of the automaton size measure
`dfaSize` of the Meyer–Fischer succinctness module.

## Main Theorems

1. **Automaton forms (`ghs19_uniform_lang_dfa_bound`, `ghs19_conjugate_dfa_upper_bound`,
   `ghs19_gen_debruijn_dfa_lower_bound`, `ghs19_gen_debruijn_min_dfa`):** every uniform-length
   language with `N ≥ 3r + 1` and every conjugacy class is accepted by a deterministic automaton
   within the respective bound, while every automaton for the conjugacy class of a generalized de
   Bruijn word needs the full `2v + N (N - 2r - 1) + 1` states.
2. **Table 3 (`ghs19_binary_bound_table`, `ghs19_binary_max_table`):** the maximum state
   complexity of the conjugates of a binary word of length `N = 1, …, 10` is
   `3, 5, 7, 11, 15, 21, 29, 39, 49, 61` (OEIS `A316936`).
3. **Table 2 (`ghs19_table2_gen_debruijn`, `ghs19_table2_attain_maximum`):** the words listed in
   Table 2 for the twelve small cases are generalized de Bruijn words and attain the maximum.
4. **Summary (`ghs19_max_state_complexity_atlas`):** existence of generalized de Bruijn words of
   every length, the two-level criterion, the factor count, the uniform-length bound with its
   equality case, and the characterization of maximal conjugacy classes.
-/

namespace PNP.GHS19MaxStateCompDeBruijnAtlas

open PNP.GHS19DeBruijnFactorEulerCore PNP.GHS19UniformLangStateCompCore
open PNP.GHS19ConjugateDeBruijnMaxSCTheorem
open PNP.MF71AutomataSuccinctnessCore (dfaSize)

/-! ## Section 1: Automaton Forms of the Bounds -/

section Automata

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Theorem 6 for automata.** A language of `m` words of length `N ≥ 3r + 1` over `k ≥ 2`
letters, `r = ⌊log_k m⌋`, is accepted by a complete deterministic automaton with at most
`2v + m (N - 2r - 1) + 1` states. -/
theorem ghs19_uniform_lang_dfa_bound (hk : 2 ≤ Fintype.card α) {L : Finset (List α)} {N : ℕ}
    (hL : IsUniform L N) (hN : 3 * Nat.log (Fintype.card α) L.card + 1 ≤ N) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q),
      D.accepts = langOf L ∧ dfaSize D ≤ uniformBound (Fintype.card α) N L.card := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨Q, hQ, D, hD, hsize⟩ := exists_dfa_card_eq_stateComplexity (langOf L)
    (finite_range_leftQuotient_uniform hL)
  exact ⟨Q, hQ, D, hD, hsize.le.trans (ghs19_uniform_lang_state_complexity_bound hk hL hN)⟩

/-- **Theorem 7 for automata, upper bound.** The conjugates of any word of length `N ≥ 1` over
`k ≥ 2` letters are accepted by a complete deterministic automaton with at most
`2v + N (N - 2r - 1) + 1` states. -/
theorem ghs19_conjugate_dfa_upper_bound (hk : 2 ≤ Fintype.card α) {w : List α} (hw : w ≠ []) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q), D.accepts = langOf (conjFinset w) ∧
      (dfaSize D : ℤ) ≤ ghsBound (Fintype.card α) w.length w.length := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨Q, hQ, D, hD, hsize⟩ := exists_dfa_card_eq_stateComplexity (langOf (conjFinset w))
    (finite_range_leftQuotient_uniform (conjFinset_uniform w))
  refine ⟨Q, hQ, D, hD, ?_⟩
  rw [hsize]
  exact (ghs19_conjugate_state_complexity_max_iff_gen_debruijn hk hw).1

/-- **Theorem 7 for automata, lower bound.** Every deterministic automaton accepting the
conjugates of a generalized de Bruijn word of length `N` has at least `2v + N (N - 2r - 1) + 1`
states. -/
theorem ghs19_gen_debruijn_dfa_lower_bound (hk : 2 ≤ Fintype.card α) {w : List α}
    (hw : w ≠ []) (hg : IsGenDeBruijn w) {Q : Type} [Fintype Q] (D : DFA α Q)
    (hD : D.accepts = langOf (conjFinset w)) :
    ghsBound (Fintype.card α) w.length w.length ≤ (dfaSize D : ℤ) := by
  rw [← (ghs19_conjugate_state_complexity_max_iff_gen_debruijn hk hw).2.mpr hg]
  exact_mod_cast stateComplexity_le_dfaSize D hD

/-- **Minimal automata of generalized de Bruijn words.** For a generalized de Bruijn word `w` of
length `N`, the least number of states of a deterministic automaton accepting the conjugates of
`w` is exactly `2v + N (N - 2r - 1) + 1`, the largest value possible for a word of length `N`. -/
theorem ghs19_gen_debruijn_min_dfa (hk : 2 ≤ Fintype.card α) {w : List α} (hw : w ≠ [])
    (hg : IsGenDeBruijn w) :
    IsLeast
      { n : ℤ | ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q),
        D.accepts = langOf (conjFinset w) ∧ (dfaSize D : ℤ) = n }
      (ghsBound (Fintype.card α) w.length w.length) := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  constructor
  · obtain ⟨Q, hQ, D, hD, hsize⟩ := exists_dfa_card_eq_stateComplexity (langOf (conjFinset w))
      (finite_range_leftQuotient_uniform (conjFinset_uniform w))
    refine ⟨Q, hQ, D, hD, ?_⟩
    rw [hsize]
    exact (ghs19_conjugate_state_complexity_max_iff_gen_debruijn hk hw).2.mpr hg
  · rintro n ⟨Q, _, D, hD, rfl⟩
    exact ghs19_gen_debruijn_dfa_lower_bound hk hw hg D hD

end Automata

/-! ## Section 2: Table 3, Maximum State Complexity for Binary Words -/

section Table3

/-- The values of the bound `2v + N (N - 2r - 1) + 1` for `k = 2` and `N = 1, …, 10`. -/
theorem ghs19_binary_bound_table (N : ℕ) (hN1 : 1 ≤ N) (hN10 : N ≤ 10) :
    ghsBound 2 N N = ([3, 5, 7, 11, 15, 21, 29, 39, 49, 61] : List ℤ).getD (N - 1) 0 := by
  interval_cases N <;> decide

/-- **Table 3.** For `1 ≤ N ≤ 10` the maximum state complexity of the conjugates of a binary word
of length `N` is the `N`-th entry of `3, 5, 7, 11, 15, 21, 29, 39, 49, 61` (OEIS `A316936`). -/
theorem ghs19_binary_max_table (N : ℕ) (hN1 : 1 ≤ N) (hN10 : N ≤ 10) :
    IsGreatest
      { s : ℤ | ∃ w : List (Fin 2), w.length = N ∧
        (stateComplexity (langOf (conjFinset w)) : ℤ) = s }
      (([3, 5, 7, 11, 15, 21, 29, 39, 49, 61] : List ℤ).getD (N - 1) 0) := by
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have h := ghs19_max_conjugate_state_complexity (α := Fin 2) (by rw [hcard]) hN1
  rw [hcard, ghs19_binary_bound_table N hN1 hN10] at h
  exact h

end Table3

/-! ## Section 3: Table 2, Maximal Words in the Small Cases -/

section Table2

/-- The binary words of Table 2: for each `2 ≤ N ≤ 10` the generalized de Bruijn words of length
`N`, up to conjugation and exchange of letters. -/
def table2Binary : List (List (Fin 2)) :=
  [[0, 1], [0, 0, 1], [0, 0, 1, 1], [0, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1],
    [0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 0, 1, 1, 1],
    [0, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 0, 1], [0, 0, 0, 0, 1, 0, 1, 1, 1, 1],
    [0, 0, 0, 1, 0, 1, 1, 1, 0, 1]]

/-- The ternary words of Table 2, of lengths `3` and `4`. -/
def table2Ternary : List (List (Fin 3)) :=
  [[0, 1, 2], [0, 0, 1, 2], [0, 1, 0, 2]]

/-- The quaternary word of Table 2, of length `4`. -/
def table2Quaternary : List (List (Fin 4)) :=
  [[0, 1, 2, 3]]

/-- A word over `{0, …, k-1}` that passes the two-level test on its code is a generalized de
Bruijn word. -/
theorem isGenDeBruijn_of_gdbCode {k : ℕ} (hk : 2 ≤ k) {w : List (Fin k)} (hw : w ≠ [])
    (h : gdbCode k w.length (Nat.log k w.length)
      (rotCodes k w.length w.length (wordCode k w)) = true) : IsGenDeBruijn w :=
  (gdbCode_eq_true_iff hk (List.length_pos_iff.mpr hw) rfl rfl).mp h

/-- **Table 2.** Every word listed in Table 2 is a generalized de Bruijn word. -/
theorem ghs19_table2_gen_debruijn :
    (∀ w ∈ table2Binary, IsGenDeBruijn w) ∧ (∀ w ∈ table2Ternary, IsGenDeBruijn w) ∧
      ∀ w ∈ table2Quaternary, IsGenDeBruijn w := by
  have h2 : ∀ w ∈ table2Binary, w ≠ [] ∧ gdbCode 2 w.length (Nat.log 2 w.length)
      (rotCodes 2 w.length w.length (wordCode 2 w)) = true := by decide +kernel
  have h3 : ∀ w ∈ table2Ternary, w ≠ [] ∧ gdbCode 3 w.length (Nat.log 3 w.length)
      (rotCodes 3 w.length w.length (wordCode 3 w)) = true := by decide +kernel
  have h4 : ∀ w ∈ table2Quaternary, w ≠ [] ∧ gdbCode 4 w.length (Nat.log 4 w.length)
      (rotCodes 4 w.length w.length (wordCode 4 w)) = true := by decide +kernel
  exact ⟨fun w hw => isGenDeBruijn_of_gdbCode (by norm_num) (h2 w hw).1 (h2 w hw).2,
    fun w hw => isGenDeBruijn_of_gdbCode (by norm_num) (h3 w hw).1 (h3 w hw).2,
    fun w hw => isGenDeBruijn_of_gdbCode (by norm_num) (h4 w hw).1 (h4 w hw).2⟩

/-- **Table 2, maximality.** Every binary word `w` listed in Table 2 attains the maximum
`sc(C(w)) = 2v + N (N - 2r - 1) + 1` for its length. -/
theorem ghs19_table2_attain_maximum (w : List (Fin 2)) (hw : w ∈ table2Binary) :
    (stateComplexity (langOf (conjFinset w)) : ℤ) = ghsBound 2 w.length w.length := by
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hne : w ≠ [] := by
    intro h
    rw [h] at hw
    revert hw
    decide
  have h := (ghs19_conjugate_state_complexity_max_iff_gen_debruijn (α := Fin 2)
    (by rw [hcard]) hne).2.mpr (ghs19_table2_gen_debruijn.1 w hw)
  rwa [hcard] at h

end Table2

/-! ## Section 4: Summary -/

section Summary

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Maximal state complexity and generalized de Bruijn words.** Over an alphabet with `k ≥ 2`
letters:

1. (Corollary 1) generalized de Bruijn words of every length `N ≥ 1` exist;
2. (Proposition 1 and Proposition 8) a nonempty word `w` of length `N` is a generalized de Bruijn
   word iff `γ_r(w) = k^r` and `γ_{r+1}(w) = N` for `r = ⌊log_k N⌋`, and then its circular factors
   number `(k^{r+1} - 1)/(k - 1) + N (N - r)` in total;
3. (Theorem 6) a language `L` of `m` words of length `N ≥ 3r + 1`, `r = ⌊log_k m⌋`, has
   `sc(L) ≤ 2v + m (N - 2r - 1) + 1`;
4. (Theorem 7) every nonempty word `w` of length `N` satisfies
   `sc(C(w)) ≤ 2v + N (N - 2r - 1) + 1`, with equality iff `w` is a generalized de Bruijn word. -/
theorem ghs19_max_state_complexity_atlas (hk : 2 ≤ Fintype.card α) :
    (∀ N, 1 ≤ N → ∃ w : List α, w.length = N ∧ IsGenDeBruijn w) ∧
      (∀ w : List α, w ≠ [] →
        (IsGenDeBruijn w ↔
          circFactorCount w (Nat.log (Fintype.card α) w.length) =
              Fintype.card α ^ Nat.log (Fintype.card α) w.length ∧
            circFactorCount w (Nat.log (Fintype.card α) w.length + 1) = w.length) ∧
        (IsGenDeBruijn w →
          ∑ i ∈ Finset.range (w.length + 1), circFactorCount w i =
            (Fintype.card α ^ (Nat.log (Fintype.card α) w.length + 1) - 1) /
                (Fintype.card α - 1) +
              w.length * (w.length - Nat.log (Fintype.card α) w.length))) ∧
      (∀ (L : Finset (List α)) (N : ℕ), IsUniform L N →
        3 * Nat.log (Fintype.card α) L.card + 1 ≤ N →
        stateComplexity (langOf L) ≤ uniformBound (Fintype.card α) N L.card) ∧
      ∀ w : List α, w ≠ [] →
        (stateComplexity (langOf (conjFinset w)) : ℤ) ≤
            ghsBound (Fintype.card α) w.length w.length ∧
          ((stateComplexity (langOf (conjFinset w)) : ℤ) =
            ghsBound (Fintype.card α) w.length w.length ↔ IsGenDeBruijn w) :=
  ⟨fun N hN => ghs19_exists_gen_debruijn_word hk N hN,
    fun _ hw => ⟨ghs19_gen_debruijn_iff_two_levels hw hk,
      fun hg => ghs19_gen_debruijn_factor_sum hw hk hg⟩,
    fun _ _ hL hN => ghs19_uniform_lang_state_complexity_bound hk hL hN,
    fun _ hw => ghs19_conjugate_state_complexity_max_iff_gen_debruijn hk hw⟩

/-- **Sharpness of Theorem 6.** The six-word language of Figure 3 has `N = 3r` and state
complexity `22 > 21`, and the six-word language of Figure 4 has `N = 3r + 1` and attains the bound
`27` although only five of its six prefixes of length `r + 1 = 3` are distinct. -/
theorem ghs19_theorem6_sharpness :
    (uniformBound 2 6 6 = 21 ∧ stateComplexity (langOf fig3Words.toFinset) = 22) ∧
      (uniformBound 2 7 6 = 27 ∧ stateComplexity (langOf fig4Words.toFinset) = 27 ∧
        takeCount fig4Words.toFinset 3 = 5) :=
  ⟨⟨ghs19_fig3_state_complexity.2.2.2.1, ghs19_fig3_state_complexity.2.2.2.2⟩,
    ghs19_fig4_state_complexity.2.2.1, ghs19_fig4_state_complexity.2.2.2.1,
    ghs19_fig4_state_complexity.2.2.2.2.1⟩

end Summary

end PNP.GHS19MaxStateCompDeBruijnAtlas
