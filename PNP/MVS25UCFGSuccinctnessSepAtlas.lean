/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Earley70ChartItemsCore
import PNP.Earley70CompletenessAndSoundnessCore
import PNP.Earley70CubicAndUnambiguousBoundsTheorem
import PNP.MF71AutomataSuccinctnessCore
import PNP.MVS25UCFGModelAndParseSplitCore
import PNP.MVS25UCFGNeatnessAndLowerBoundTheorem
import PNP.MVS25UCFGSetDiscrepancyCore

/-!
# Mengel-Vinall-Smeeth (2025) Unambiguous CFG Succinctness Separation Atlas

This atlas module synthesizes the end-to-end formalization of Stefan Mengel and Harry
Vinall-Smeeth, *A Lower Bound on Unambiguous Context Free Grammars via Communication Complexity*
(*Proc. ACM Manag. Data* / PODS 2025, `arXiv:2412.03199`, `doi:10.1145/3725225`), and bridges its
main results cleanly to the Meyer-Fischer (1971) automata/grammar succinctness hierarchy
(`PNP.MF71AutomataSuccinctnessCore`) and the Earley (1970) cubic-vs-quadratic parsing bounds
(`PNP.Earley70CubicAndUnambiguousBoundsTheorem`).

This module has **zero direct `Mathlib` imports**, importing only local `PNP.*` modules.

## Contents

1. **Flagship Theorem 1 & Succinctness Separations (`Section 1`):**
   - `mvs25_theorem1_flagship`: bundles the `O(log n)` ambiguous CFG (`appAMathlibCFG n`), the
     exact `Theta(n^2)` NFA characterization for fixed-length `L_n` (`mvsLangNFA` upper bound
     `n^2 + 2n` and lower bound `n^2 + 2 <= nfaSize M`, `[MVS25-E5]`), the `(n + 2)`-state NFA for
     the unbounded-length companion `L_n^{unb}`, and the `2^{Omega(n)}` lower bound on every
     `SentenceUnambiguous` `EarleyCFG` accepting `L_n` (via both the `O(|G|^2)` CNF-normalization
     path `[MVS25-E1]` and the sharp nonterminal-count path).
   - `mvs25_double_exponential_cfg_vs_ucfg_separation`: instantiates `n = 2^k` (`k >= 13`) to
     certify a double-exponential `O(k)` vs `2^{Omega(2^k)}` separation between ambiguous and
     unambiguous CFGs.
   - `mvs25_exponential_nfa_vs_ucfg_separation`: certifies an exponential `Theta(n^2)` vs
     `2^{Omega(n)}` separation between NFAs and unambiguous CFGs on `L_n`.
2. **Meyer-Fischer (1971) Succinctness Hierarchy Bridge (`Section 2`):**
   - `mvs25_mf71_succinctness_hierarchy`: places MF71's exact `2^k` NFA-to-DFA blowup, MF71's
     exponential `O(k)`-CFG-to-`2^k`-DFA blowup, and MVS25's double-exponential
     `O(k)`-CFG-to-`2^{Omega(2^k)}`-uCFG blowup side by side under `MF71`'s `nfaSize`, `dfaSize`,
     and `cfgSize`.
3. **Earley (1970) Parsing-vs-Size Trade-Off Bridge (`Section 3`):**
   - `mvs25_earley70_parsing_vs_size_tradeoff`: pairs Earley's general `O(|w|^3)` parser on the
     `O(log n)` ambiguous grammar `appACFG n` with Earley's `O(|w|^2)` parser on any reduced
     `SentenceUnambiguous` grammar `G` for `L_n`, showing that achieving Earley's quadratic regime
     on `L_n` forces exponential grammar blowup `2^{n / 30} <= |G|`.
4. **Errata, Negative Controls, and Communication-Complexity Core (`Section 4` and `Section 5`):**
   - `mvs25_cold_p2_errata_and_controls_capstone`: kernel-checked verification receipt covering all
     five formalization repairs and boundary controls (`[MVS25-E1]` through `[MVS25-E5]`).
   - `mvs25_communication_complexity_core_summary`: reference entry point packaging Proposition 7,
     Lemma 15, Theorem 17 (fixed-partition `2^m < ell^2`), Lemma 21, Lemma 23, and Proposition 16.
-/

set_option autoImplicit false

namespace PNP.MVS25UCFGSuccinctnessSepAtlas

open PNP.Earley70ChartItemsCore
open PNP.Earley70CompletenessAndSoundnessCore
open PNP.Earley70CubicAndUnambiguousBoundsTheorem
open PNP.MF71AutomataSuccinctnessCore
open PNP.MVS25UCFGModelAndParseSplitCore
open PNP.MVS25UCFGNeatnessAndLowerBoundTheorem
open PNP.MVS25UCFGSetDiscrepancyCore

/-! ## Section 1: Flagship MVS25 Theorem 1 and Succinctness Separations -/

/-- **Flagship MVS25 Theorem 1 (Complete Formal Synthesis with `[MVS25-E1..E5]`):**
For every `n >= 1`, the fixed-length binary language `L_n = mvsLang n` satisfies:
1. **Ambiguous CFG upper bound (`[MVS25-E4]`):** `appAMathlibCFG n` recognizes `mvsLang n` with
   `cfgRuleCount <= 6 * Nat.log 2 n + 8` and `cfgSize <= 24 * Nat.log 2 n + 31`.
2. **Exact NFA state complexity (`[MVS25-E5]`):** `mvsLangNFA n hn` recognizes `mvsLang n` with
   `nfaSize = n^2 + 2 * n`, and EVERY finite NFA accepting `mvsLang n` requires at least `n^2 + 2`
   states (refuting the paper's `Theta(n)` remark for fixed-length `L_n`).
3. **Unbounded-length NFA companion (`[MVS25-E5]`):** `mvsUnboundedNFA n hn` recognizes
   `mvsUnboundedLang n` with `n + 2` states (`O(n)`), and `mvsLang n` is its exact length-`2n`
   slice.
4. **Unambiguous CFG exponential lower bound (`Theorem 12`, `[MVS25-E1..E3]`):** Every
   `SentenceUnambiguous` `EarleyCFG G` accepting `mvsLang n` satisfies
   `2^(n / 4) < (16384 * n * |G|^2)^6`, `2^(n / 4) < (4096 * n * |G|)^6`,
   `2^(n / 60) <= |G|` (`n >= 4800`), and `2^(n / 30) <= |G|` (`n >= 4000`). -/
theorem mvs25_theorem1_flagship {n : ℕ} (hn : 1 ≤ n) :
    ((appAMathlibCFG n).language = mvsLang n ∧
      cfgRuleCount (appAMathlibCFG n) ≤ 6 * Nat.log 2 n + 8 ∧
      cfgSize (appAMathlibCFG n) ≤ 24 * Nat.log 2 n + 31) ∧
    ((mvsLangNFA n hn).accepts = mvsLang n ∧
      nfaSize (mvsLangNFA n hn) = n ^ 2 + 2 * n ∧
      (∀ {Q : Type} [Fintype Q] (M : NFA Bool Q),
        M.accepts = mvsLang n → n ^ 2 + 2 ≤ nfaSize M)) ∧
    ((mvsUnboundedNFA n hn).accepts = mvsUnboundedLang n ∧
      nfaSize (mvsUnboundedNFA n hn) = n + 2 ∧
      mvsLang n = { w : List Bool | w.length = 2 * n ∧ w ∈ mvsUnboundedLang n }) ∧
    (∀ {N : Type} (G : EarleyCFG N Bool),
      earleyLang G = mvsLang n → SentenceUnambiguous G →
      2 ^ (n / 4) < (16384 * n * (mvsGrammarSize G) ^ 2) ^ 6 ∧
      2 ^ (n / 4) < (4096 * n * mvsGrammarSize G) ^ 6 ∧
      (4800 ≤ n → 2 ^ (n / 60) ≤ mvsGrammarSize G) ∧
      (4000 ≤ n → 2 ^ (n / 30) ≤ mvsGrammarSize G)) := by
  refine ⟨mvs25_appA_small_cfg hn, ?_, ?_, ?_⟩
  · have hNFA := mvsLangNFA_correct hn
    exact ⟨hNFA.1, hNFA.2, fun M hM => mvsLang_nfa_lower_bound hn M hM⟩
  · have hUnb := mvsUnboundedNFA_correct hn
    exact ⟨hUnb.1, hUnb.2, mvsLang_eq_fixed_length_unbounded n⟩
  · intro N G hlang hu
    have h12 := mvs25_theorem12_ucfg_lower_bound hn G hlang hu
    exact ⟨h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2⟩

/-- **Double-Exponential CFG-vs-uCFG Succinctness Separation (`O(k)` vs `2^{Omega(2^k)}`):**
For every `k >= 13`, setting `n = 2^k` (`>= 8192`):
- the ambiguous grammar `appAMathlibCFG (2^k)` accepts `mvsLang (2^k)` with `MF71.cfgSize` at most
  `24 * k + 31` (`mvsGrammarSize (appACFG (2^k)) <= 12 * k + 15`), while
- EVERY `SentenceUnambiguous` `EarleyCFG G` accepting `mvsLang (2^k)` requires
  `2^(2^k / 30) <= mvsGrammarSize G` (and `2^(2^k / 60) <= mvsGrammarSize G` via `O(|G|^2)` CNF). -/
theorem mvs25_double_exponential_cfg_vs_ucfg_separation (k : ℕ) (hk : 13 ≤ k) :
    (appAMathlibCFG (2 ^ k)).language = mvsLang (2 ^ k) ∧
    cfgSize (appAMathlibCFG (2 ^ k)) ≤ 24 * k + 31 ∧
    mvsGrammarSize (appACFG (2 ^ k)) ≤ 12 * k + 15 ∧
    (∀ {N : Type} (G : EarleyCFG N Bool),
      earleyLang G = mvsLang (2 ^ k) → SentenceUnambiguous G →
      2 ^ (2 ^ k / 60) ≤ mvsGrammarSize G ∧
      2 ^ (2 ^ k / 30) ≤ mvsGrammarSize G) := by
  have hpow4800 : 4800 ≤ 2 ^ k := by
    have h13 : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hval : 4800 ≤ 2 ^ 13 := by decide
    exact Nat.le_trans hval h13
  have hn1 : 1 ≤ 2 ^ k := by omega
  have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by omega) k
  have hcfg := mvs25_appA_small_cfg hn1
  have hsz := appACFG_size_bounds (2 ^ k)
  rw [hlog] at hcfg hsz
  refine ⟨hcfg.1, hcfg.2.2, hsz.2, ?_⟩
  intro N G hlang hu
  have h12 := mvs25_theorem12_ucfg_lower_bound hn1 G hlang hu
  exact ⟨h12.2.2.2.1 hpow4800, h12.2.2.2.2 (by omega)⟩

/-- **Exponential NFA-vs-uCFG Succinctness Separation (`Theta(n^2)` vs `2^{Omega(n)}`):**
For every `n >= 4800`, `mvsLangNFA n` recognizes `mvsLang n` with `n^2 + 2 * n` states (tight up to
the lower bound `n^2 + 2`), while every `SentenceUnambiguous` `EarleyCFG` accepting `mvsLang n`
requires at least `2^(n / 30)` size (`2^(n / 60)` via the `O(|G|^2)` CNF path). -/
theorem mvs25_exponential_nfa_vs_ucfg_separation {n : ℕ} (hn : 4800 ≤ n) :
    (mvsLangNFA n (by omega)).accepts = mvsLang n ∧
    nfaSize (mvsLangNFA n (by omega)) = n ^ 2 + 2 * n ∧
    (∀ {Q : Type} [Fintype Q] (M : NFA Bool Q),
      M.accepts = mvsLang n → n ^ 2 + 2 ≤ nfaSize M) ∧
    (∀ {N : Type} (G : EarleyCFG N Bool),
      earleyLang G = mvsLang n → SentenceUnambiguous G →
      2 ^ (n / 60) ≤ mvsGrammarSize G ∧
      2 ^ (n / 30) ≤ mvsGrammarSize G) := by
  have hn1 : 1 ≤ n := by omega
  have hNFA := mvsLangNFA_correct hn1
  refine ⟨hNFA.1, hNFA.2, fun M hM => mvsLang_nfa_lower_bound hn1 M hM, ?_⟩
  intro N G hlang hu
  have h12 := mvs25_theorem12_ucfg_lower_bound hn1 G hlang hu
  exact ⟨h12.2.2.2.1 hn, h12.2.2.2.2 (by omega)⟩

/-! ## Section 2: Bridge to Meyer-Fischer (1971) Automata & Grammar Succinctness -/

/-- **Unified Meyer-Fischer (1971) + Mengel-Vinall-Smeeth (2025) Succinctness Hierarchy:**
For every `k >= 13`, compares three landmark succinctness separations over `Bool` under `MF71`'s
`nfaSize`, `dfaSize`, and `cfgSize` measures:
1. **MF71 NFA -> DFA (`k` vs `2^k`):** `shiftRegisterNFA k` has `k` states, every equivalent DFA
   requires `>= 2^k` states, and powerset determinization achieves `2^k`.
2. **MF71 CFG -> DFA (`4k + 3` vs `2^k + 2`):** `pow2CFG k` has `cfgSize = 4k + 3` for the
   singleton `{true^(2^k)}`, yet every equivalent DFA requires `>= 2^k + 2` states.
3. **MVS25 CFG / NFA -> uCFG (`O(k)` / `O(4^k)` vs `2^{Omega(2^k)}`):** `appAMathlibCFG (2^k)` has
   `cfgSize <= 24k + 31`, `mvsLangNFA (2^k)` has `(2^k)^2 + 2 * 2^k` states, yet every
   `SentenceUnambiguous` `EarleyCFG` accepting `mvsLang (2^k)` requires size `>= 2^(2^k / 30)`. -/
theorem mvs25_mf71_succinctness_hierarchy (k : ℕ) (hk : 13 ≤ k) :
    (nfaSize (shiftRegisterNFA k (by omega)) = k ∧
      (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
        D.accepts = (shiftRegisterNFA k (by omega)).accepts → 2 ^ k ≤ dfaSize D) ∧
      (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
        D.accepts = (shiftRegisterNFA k (by omega)).accepts ∧ dfaSize D = 2 ^ k)) ∧
    (cfgSize (pow2CFG k) = 4 * k + 3 ∧
      (pow2CFG k).language = ({List.replicate (2 ^ k) true} : Language Bool) ∧
      (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
        D.accepts = (pow2CFG k).language → 2 ^ k + 2 ≤ dfaSize D)) ∧
    ((appAMathlibCFG (2 ^ k)).language = mvsLang (2 ^ k) ∧
      cfgSize (appAMathlibCFG (2 ^ k)) ≤ 24 * k + 31 ∧
      nfaSize (mvsLangNFA (2 ^ k) (Nat.one_le_two_pow)) = (2 ^ k) ^ 2 + 2 * 2 ^ k ∧
      (∀ {N : Type} (G : EarleyCFG N Bool),
        earleyLang G = mvsLang (2 ^ k) → SentenceUnambiguous G →
        2 ^ (2 ^ k / 60) ≤ mvsGrammarSize G ∧
        2 ^ (2 ^ k / 30) ≤ mvsGrammarSize G)) := by
  have hmf_nfa := mf71_nfa_dfa_exact_2_pow_n k (by omega)
  have hmf_cfg := pow2CFG_succinctness k
  have hmvs := mvs25_double_exponential_cfg_vs_ucfg_separation k hk
  have hnfa := mvsLangNFA_correct (n := 2 ^ k) Nat.one_le_two_pow
  exact ⟨hmf_nfa, hmf_cfg, ⟨hmvs.1, hmvs.2.1, hnfa.2, hmvs.2.2.2⟩⟩

/-! ## Section 3: Bridge to Earley (1970) Cubic vs. Quadratic Parsing Bounds -/

/-- **Earley (1970) Parsing Speed vs. MVS25 Grammar Size Trade-Off:**
For every `n >= 4800`, on the exact same `EarleyCFG` model and `SentenceUnambiguous` predicate:
1. The compact ambiguous grammar `appACFG n` recognizes `mvsLang n` with `O(log n)` size
   (`mvsGrammarSize <= 12 * log2 n + 15`, `rules.length <= 6 * log2 n + 8`) and admits Earley's
   universal cubic bound `O(|w|^3)` on every input word `w`.
2. Every reduced `SentenceUnambiguous` grammar `G` recognizing `mvsLang n` qualifies for Earley's
   quadratic parsing bound `earleyWork G w <= (3 + |G.rules|) * templateCount G * (|w| + 1)^2` on
   every input word `w`, **but necessarily suffers exponential grammar blowup**
   `2^(n / 30) <= mvsGrammarSize G` (and `2^(n / 60) <= mvsGrammarSize G` via CNF). -/
theorem mvs25_earley70_parsing_vs_size_tradeoff {n : ℕ} (hn : 4800 ≤ n) :
    (earleyLang (appACFG n) = mvsLang n ∧
      (appACFG n).rules.length ≤ 6 * Nat.log 2 n + 8 ∧
      mvsGrammarSize (appACFG n) ≤ 12 * Nat.log 2 n + 15 ∧
      (∀ w : List Bool,
        earleyWork (appACFG n) w ≤
          ((2 + (appACFG n).rules.length) * templateCount (appACFG n) +
            templateCount (appACFG n) ^ 2) * (w.length + 1) ^ 3)) ∧
    (∀ {N : Type} [DecidableEq N] (G : EarleyCFG N Bool),
      earleyLang G = mvsLang n → IsReduced G → SentenceUnambiguous G →
      (∀ w : List Bool,
        earleyWork G w ≤ (3 + G.rules.length) * templateCount G * (w.length + 1) ^ 2) ∧
      2 ^ (n / 60) ≤ mvsGrammarSize G ∧
      2 ^ (n / 30) ≤ mvsGrammarSize G) := by
  have hn1 : 1 ≤ n := by omega
  have hsz := appACFG_size_bounds n
  refine ⟨⟨appACFG_lang hn1, hsz.1, hsz.2, fun w => earley70_general_cubic_bound (appACFG n) w⟩, ?_⟩
  intro N _ G hlang hred hu
  have h12 := mvs25_theorem12_ucfg_lower_bound hn1 G hlang hu
  exact ⟨fun w => earley70_reduced_sentenceUnambiguous_quadratic_bound hred hu w,
    h12.2.2.2.1 hn, h12.2.2.2.2 (by omega)⟩

/-! ## Section 4: Verification Errata and Negative Controls Capstone (`[MVS25-E1..E5]`) -/

/-- **Kernel-Checked Errata and Negative-Control Capstone (`[MVS25-E1..E5]`):**
Bundles all five formalization repairs and sharp threshold counterexamples:
1. **`[MVS25-E1]`:** Explicit 4-child non-CNF counterexample where heavy-child descent fails to
   find a balanced node in `[2n/3, 4n/3]` (`non_cnf_four_child_counterexample`), motivating the
   explicit `O(|G|^2)` unambiguous CNF conversion (`mvs25_ucfg_to_cnf_quad`).
2. **`[MVS25-E2]`:** Exact `m >= 4` threshold for Lemma 18(2), with negative controls
   `m in {1, 2, 3}` failing `2^(7m) < (12^m - 8^m)^2` and `m >= 4` succeeding.
3. **`[MVS25-E3]`:** Exact `n >= 24` (`m >= 6`) threshold for Lemma 21 (`n = 20` fails vs `n = 24`
   succeeds) and worst-case `+4` spare-rebalance check (`prop16_spare_small_n_check`).
4. **`[MVS25-E4]`:** Exact word counts `|L_1| = 1`, `|L_2| = 7`, `|L_3| = 37`, and full `37/37`
   acceptance of `L_3` by the repaired `appACFG 3` (including `A_i -> A_{i-1} B_{i-1}`, `A_{i_j}`
   leaf indexing, and `n = 1`).
5. **`[MVS25-E5]`:** Exact NFA state complexity `Theta(n^2)` for fixed-length `mvsLang n`
   (`n^2 + 2 <= nfaSize M` for every NFA accepting `mvsLang n`, matched by `mvsLangNFA` with
   `n^2 + 2n` states), contrasted with the `(n + 2)`-state unbounded-length companion
   `mvsUnboundedNFA`. -/
theorem mvs25_cold_p2_errata_and_controls_capstone :
    (∃ (N : ℕ) (children : List ℕ),
      N = 4 ∧ children = [1, 1, 1, 1] ∧ children.sum = N ∧
      ∀ c ∈ children, ¬ (N ≤ 3 * c)) ∧
    (((12 ^ 1 - 8 ^ 1) ^ 2 ≤ 2 ^ (7 * 1)) ∧
      ((12 ^ 2 - 8 ^ 2) ^ 2 ≤ 2 ^ (7 * 2)) ∧
      ((12 ^ 3 - 8 ^ 3) ^ 2 ≤ 2 ^ (7 * 3)) ∧
      (∀ {m : ℕ}, 4 ≤ m → 2 ^ (7 * m) < (12 ^ m - 8 ^ m) ^ 2)) ∧
    ((¬ (3 * (20 + 8) ≤ 4 * 20) ∧ 3 * (24 + 8) ≤ 4 * 24) ∧
      (4 * (23 / 4) < 24 ∧ 24 ≤ 4 * (24 / 4))) ∧
    ((mvsSetLang 1).card = 1 ∧
      (mvsSetLang 2).card = 7 ∧
      (mvsSetLang 3).card = 37 ∧
      (∀ U ∈ mvsSetLang 3, setToWord 3 U ∈ earleyLang (appACFG 3))) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n),
      (mvsLangNFA n hn).accepts = mvsLang n ∧
      nfaSize (mvsLangNFA n hn) = n ^ 2 + 2 * n ∧
      (∀ {Q : Type} [Fintype Q] (M : NFA Bool Q),
        M.accepts = mvsLang n → n ^ 2 + 2 ≤ nfaSize M) ∧
      (mvsUnboundedNFA n hn).accepts = mvsUnboundedLang n ∧
      nfaSize (mvsUnboundedNFA n hn) = n + 2) := by
  refine ⟨non_cnf_four_child_counterexample, ?_, ?_, mvs25_appA_n123_witness, ?_⟩
  · exact ⟨lemma18_part2_neg_controls.1, lemma18_part2_neg_controls.2.1,
      lemma18_part2_neg_controls.2.2, fun hm => lemma18_part2_ineq hm⟩
  · exact ⟨lemma21_small_n_boundary_check, prop16_spare_small_n_check⟩
  · intro n hn
    have h1 := mvsLangNFA_correct hn
    have h2 := mvsUnboundedNFA_correct hn
    exact ⟨h1.1, h1.2, fun M hM => mvsLang_nfa_lower_bound hn M hM, h2.1, h2.2⟩

/-! ## Section 5: Communication-Complexity Core Summary -/

/-- **MVS25 Communication-Complexity Core Summary:**
Exports the key communication-complexity theorems driving Theorem 12 in one entry point:
1. **Theorem 17 (Fixed-partition cover bound, `m >= 4`):** every disjoint cover of
   `mvsSetLang (4 * m)` by set rectangles sharing the canonical `(X, Y)` half-partition
   `intervalSet (4 * m) 0 (4 * m)` has `2^m < Rs.length^2`.
2. **Proposition 16 (Divisible-by-4 balanced ordered cover bound, `m >= 6`):** every disjoint cover
   of `mvsSetLang (4 * m)` by balanced ordered set rectangles has `2^m < (64 * Rs.length)^6`.
3. **Proposition 16 (General `n >= 1` balanced ordered cover bound):** every disjoint cover of
   `mvsSetLang n` by balanced ordered set rectangles has `2^(n / 4) < (1024 * Rs.length)^6`. -/
theorem mvs25_communication_complexity_core_summary :
    (∀ {m : ℕ} (_hm : 4 ≤ m)
      {Rs : List (Finset (Finset (Fin (2 * (4 * m)))))},
      IsDisjointSetCover (4 * m) Rs →
      (∀ R ∈ Rs, IsSetRect (4 * m) (intervalSet (4 * m) 0 (4 * m))
        (Finset.univ \ intervalSet (4 * m) 0 (4 * m)) R) →
      2 ^ m < Rs.length ^ 2) ∧
    (∀ {m : ℕ} (_hm : 6 ≤ m) {Rs : List (Finset (Finset (Fin (2 * (4 * m)))))},
      IsDisjointSetCover (4 * m) Rs →
      (∀ R ∈ Rs, IsBalancedOrderedSetRect (4 * m) R) →
      2 ^ m < (64 * Rs.length) ^ 6) ∧
    (∀ {n : ℕ} (_hn : 1 ≤ n) {Rs : List (Finset (Finset (Fin (2 * n))))},
      IsDisjointSetCover n Rs →
      (∀ R ∈ Rs, IsBalancedOrderedSetRect n R) →
      2 ^ (n / 4) < (1024 * Rs.length) ^ 6) :=
  ⟨fun {_m} hm {_Rs} hcov hrect => theorem17_fixed_partition_cover_lb hm hcov hrect,
   fun {_m} hm {_Rs} hcov hbal => prop16_div4 hm hcov hbal,
   fun {_n} hn {_Rs} hcov hbal => prop16_general_disjoint_cover_lb hn hcov hbal⟩

end PNP.MVS25UCFGSuccinctnessSepAtlas
