/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HolubMT19TowerUpperAndFactorCore
import PNP.HolubMT19SubsequenceLowerTheorem
import PNP.HolubMT19PrefixAndInfinTowersTheorem
import PNP.HolubMT19InfinTowersTheorem

set_option autoImplicit false

/-!
# Alternating Towers Atlas (Holub–Masopust–Thomazo 2019, Complete Verification)

Unified public interface packaging every major theorem, tightness construction, separation gap,
and concrete computational witness across all sections of Holub, Masopust, and Thomazo (*Info.
Comput.* 265:77–93, 2019, `doi:10.1016/j.ic.2019.01.004`; `arXiv:1705.02813v1`):

1. **Table 1(a) — Alternating Towers of Subsequences (`table1a_subsequence_atlas`):**
   NFA upper bound `O(n^|Σ|)` (`Theorem 1`), unbounded-height characterization, tight exponential
   `(2n - 3)`-ary NFA lower bound `2^(2n-3) + 2` (`Corollary 8`), tight binary NFA-vs-DFA quadratic
   bound `d(e+1) + 2` / `n^2 - n + 2` (`Theorem 3`, `Corollary 4`), `k`-ary NFA lower bound
   `Ω((n/2k)^k)` (`Theorem 5`, `Corollaries 6–7`), polynomial/linear-alphabet DFA determinizations
   (`Theorems 13–14`), `k`-ary DFA lower bound `Ω((n/4k)^k)` (`Theorem 15`, `Corollary 16`), and
   the exponential `2^n` `(n+2)`-vs-`2` total-DFA subsequence tower (`Theorem 12`).
2. **Table 1(b) — Alternating Towers of Prefixes (`table1b_prefix_atlas`):**
   `PrefixPattern` infinite-tower characterization (`Theorem 17`), non-regular `2`-state vs CF
   tower separation (`Example 18`), quadratic `PartialDFA` / total `RS59DFA` upper bounds
   `⌊n₁ n₂ / 2⌋ + 1` and `⌊n₁ n₂ / 2⌋` (`Lemma 19`, `Theorem 20`) with exact tightness (`Theorem 21`,
   `Corollaries 22` & `22 Total`), NFA upper/lower bounds `2^(n₁+n₂-1) - 2^(n₁-1) - 2^(n₂-1) + 1`
   and `2^(n₁+n₂-2) - 2^(n₂-1) + 2` (`Theorems 9`, `Corollaries 10–11`, `Corollary 23`), and the
   pure-`ℕ` superpolynomial binary NFA prefix-tower theorem (`Corollary 24`).
3. **Subsequence-vs-Prefix DFA Gaps & Computational Witnesses (`dfa_subseq_vs_prefix_gap`,
   `holubMT19_witnesses_and_errata`):**
   Explicit exponential separation between subsequence (`2^n`) and prefix (`≤ n + 2`) towers on total
   `(n+2)`-vs-`2` DFAs, plus concrete `decide` witnesses for `starCounterNFA`, `rawPrefixCE_thm9`,
   `ex18K`/`ex18L`, `total2dDFA` vs `partial2dDFA`, and `holubMT19_lemma19`.
-/

namespace PNP.HolubMT19

open PNP.RS59FiniteAutomataCore
open PNP.Ang87DFAMyhillNerodeCore

/-! ## Section 1: Table 1(a) — Alternating Subsequence Tower Bounds -/

/-- **Table 1(a), General & NFA Subsequence Bounds (`Theorems 1, 3, 5`, `Corollaries 4, 6–8`):**
Packages the general `O(n^|Σ|)` NFA upper bound, finite/infinite dichotomy, binary NFA-vs-DFA
quadratic bound `d(e+1)+2` (`n^2-n+2`), `k`-ary NFA lower bound `Ω((n/2k)^k)`, and `(2n-3)`-letter
exponential NFA lower bound `2^(2n-3) + 2`. -/
theorem table1a_nfa_subsequence_bounds :
    (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁]
      [Fintype α] [DecidableEq α] (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) {n : ℕ},
      2 ≤ n → Fintype.card Q₀ ≤ n → Fintype.card Q₁ ≤ n →
      ¬ HasInfSubseqTower N₀.accepts N₁.accepts →
      ∀ {ws : List (List α)}, IsSubseqTower N₀.accepts N₁.accepts ws →
      ws.length ≤ (n ^ (Fintype.card α + 1) - 1) / (n - 1)) ∧
    (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁]
      [Fintype α] [DecidableEq α] (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α),
      (∀ B : ℕ, ∃ ws : List (List α), IsSubseqTower N₀.accepts N₁.accepts ws ∧ B ≤ ws.length) →
      HasInfSubseqTower N₀.accepts N₁.accepts) ∧
    (∀ {n : ℕ}, 2 ≤ n → n % 2 = 0 →
      Fintype.card (Option (Fin (n - 1))) = n ∧ Fintype.card (Fin n) = n ∧ Fintype.card BinSym = 2 ∧
      (∃ ws : List (List BinSym),
        IsSubseqTower (binaryThm3NFA (n - 1)).accepts (binaryThm3DFA (n - 1)).accepts ws ∧
        ws.length = n * n - n + 2) ∧
      ¬ HasInfSubseqTower (binaryThm3NFA (n - 1)).accepts (binaryThm3DFA (n - 1)).accepts) ∧
    (∀ {k n : ℕ}, 2 ≤ k → 2 * k ≤ n →
      let m := k - 1; let ds := List.replicate m ((n - 2) / m)
      let e₀ := if (n - 1) % 2 = 1 then n - 1 else n - 2
      Fintype.card (A5State ds) ≤ n ∧ Fintype.card (Fin (e₀ + 1)) ≤ n ∧
      Fintype.card (TowerSym ds.length 0) = k ∧
      (∃ ws : List (List (TowerSym ds.length 0)),
        IsSubseqTower (subseqThm5NFA_A ds 0).accepts (subseqThm5DFA_B ds.length e₀).accepts ws ∧
        n ^ k ≤ (2 * k) ^ k * ws.length) ∧
      ¬ HasInfSubseqTower (subseqThm5NFA_A ds 0).accepts (subseqThm5DFA_B ds.length e₀).accepts) ∧
    (∀ {n : ℕ}, 3 ≤ n →
      let ds := List.replicate (n - 2) 1; let es := List.replicate (n - 2) 1
      Fintype.card (A5State ds) = n ∧ Fintype.card (B5State es 1) = n ∧
      Fintype.card (TowerSym ds.length es.length) = 2 * n - 3 ∧
      (∃ ws : List (List (TowerSym ds.length es.length)),
        IsSubseqTower (subseqThm5NFA_A ds es.length).accepts
          (subseqThm5NFA_B ds.length es 1).accepts ws ∧
        ws.length = 2 ^ (2 * n - 3) + 2) ∧
      ¬ HasInfSubseqTower (subseqThm5NFA_A ds es.length).accepts
        (subseqThm5NFA_B ds.length es 1).accepts) :=
  ⟨by intro _ _ _ _ _ _ _ _ _ N₀ N₁ n hn h0 h1 hno ws htw
      exact holubMT19_theorem1_closed_form N₀ N₁ hn h0 h1 hno htw,
   fun N₀ N₁ harb => holubMT19_arb_height_imp_inf_tower N₀ N₁ harb,
   fun hn heven => holubMT19_corollary4 hn heven,
   fun hk hn => holubMT19_corollary7 _ _ hk hn,
   fun hn => holubMT19_corollary8 _ hn⟩

/-- **Table 1(a), DFA Subsequence Bounds & Alphabet Reductions (`Theorems 12–15`, `Corollary 16`):**
Packages both alphabet-expanding NFA-to-DFA reductions (`O(n^2)` over `|Σ|+n₁+n₂` and `O(|Σ| n)` over
`|Σ|(1+n₁+n₂)`), the `k`-ary DFA lower bound `Ω((n/4k)^k)`, and the `(n+2)`-vs-`2` total-DFA
subsequence tower of exponential height `2^n`. -/
theorem table1a_dfa_subsequence_bounds :
    (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁]
      [Fintype α] [DecidableEq α] (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α),
      (∀ k : ℕ, (∃ ws, IsSubseqTower N₀.accepts N₁.accepts ws ∧ ws.length = k) ↔
        (∃ ws', IsSubseqTower (detDFA13Left (Q₁ := Q₁) N₀).accepts
          (detDFA13Right (Q₀ := Q₀) N₁).accepts ws' ∧ ws'.length = k)) ∧
      (HasInfSubseqTower N₀.accepts N₁.accepts ↔
        HasInfSubseqTower (detDFA13Left (Q₁ := Q₁) N₀).accepts
          (detDFA13Right (Q₀ := Q₀) N₁).accepts)) ∧
    (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁]
      [Fintype α] [DecidableEq α] (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α),
      (∀ k : ℕ, (∃ ws, IsSubseqTower N₀.accepts N₁.accepts ws ∧ ws.length = k) ↔
        (∃ ws', IsSubseqTower (detDFA14Left (Q₁ := Q₁) N₀).accepts
          (detDFA14Right (Q₀ := Q₀) N₁).accepts ws' ∧ ws'.length = k)) ∧
      (HasInfSubseqTower N₀.accepts N₁.accepts ↔
        HasInfSubseqTower (detDFA14Left (Q₁ := Q₁) N₀).accepts
          (detDFA14Right (Q₀ := Q₀) N₁).accepts)) ∧
    (∀ {k n : ℕ}, 2 ≤ k → 4 * k ≤ n →
      ∃ (Q₀ Q₁ α : Type) (_ : Fintype Q₀) (_ : Fintype Q₁) (_ : Fintype α)
        (A : RS59DFA Q₀ α) (B : RS59DFA Q₁ α) (ws : List (List α)),
        Fintype.card Q₀ ≤ n ∧ Fintype.card Q₁ ≤ n ∧ Fintype.card α = k ∧
        IsSubseqTower A.accepts B.accepts ws ∧ n ^ k ≤ (4 * k) ^ k * ws.length ∧
        ¬ HasInfSubseqTower A.accepts B.accepts) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      Fintype.card (Option (Fin (n + 1))) = n + 2 ∧ Fintype.card Bool = 2 ∧
      (∃ ws : List (List (Sym12 n)), ws.length = 2 ^ n ∧
        IsSubseqTower (dfa12A n).accepts (dfa12B n).accepts ws) ∧
      ¬ HasInfSubseqTower (dfa12A n).accepts (dfa12B n).accepts) :=
  ⟨fun N₀ N₁ => ⟨(holubMT19_theorem13 N₀ N₁).2.2.2.1, (holubMT19_theorem13 N₀ N₁).2.2.2.2⟩,
   fun N₀ N₁ => ⟨(holubMT19_theorem14 N₀ N₁).2.2.2.1, (holubMT19_theorem14 N₀ N₁).2.2.2.2⟩,
   fun hk hn => holubMT19_corollary16 hk hn,
   fun hn => holubMT19_theorem12 _ hn⟩

/-! ## Section 2: Table 1(b) — Alternating Prefix Tower Bounds -/

/-- **Table 1(b), DFA Quadratic Upper & Tight Lower Bounds (`Lemma 19`, `Theorems 20–21`, `Corollary 22`):**
Packages the pure-`ℕ` inequality, exact quadratic bounds `⌊n₁ n₂ / 2⌋ + 1` (nonempty `PartialDFA`)
and `⌊n₁ n₂ / 2⌋` (nonempty total `RS59DFA`), tight even `PartialDFA` towers (`⌊n₁ n₂ / 2⌋ + 1`),
and tight `2d`-vs-`2` total `RS59DFA` binary prefix towers (`2d = (2d * 2) / 2`). -/
theorem table1b_dfa_prefix_bounds :
    (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [Fintype Q₁]
      (A : PartialDFA Q₀ α) (B : PartialDFA Q₁ α),
      (∃ u, A.accepts u) → (∃ v, B.accepts v) →
      ¬ HasInfPrefixTower A.accepts B.accepts →
      ∀ {ws : List (List α)}, IsPrefixTower A.accepts B.accepts ws →
      ws.length ≤ (Fintype.card Q₀ * Fintype.card Q₁) / 2 + 1) ∧
    (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [Fintype Q₁]
      (A : RS59DFA Q₀ α) (B : RS59DFA Q₁ α),
      (∃ u, A.accepts u) → (∃ v, B.accepts v) →
      ¬ HasInfPrefixTower A.accepts B.accepts →
      ∀ {ws : List (List α)}, IsPrefixTower A.accepts B.accepts ws →
      ws.length ≤ (Fintype.card Q₀ * Fintype.card Q₁) / 2) ∧
    (∀ {n₁ n₂ : ℕ}, 2 ≤ n₁ → 2 ≤ n₂ → n₁ % 2 = 0 → n₂ % 2 = 0 →
      ∃ (Q₀ Q₁ : Type) (_ : Fintype Q₀) (_ : Fintype Q₁)
        (A : PartialDFA Q₀ BinSym) (B : PartialDFA Q₁ BinSym) (ws : List (List BinSym)),
        Fintype.card Q₀ = n₁ ∧ Fintype.card Q₁ = n₂ ∧
        IsPrefixTower A.accepts B.accepts ws ∧ ws.length = (n₁ * n₂) / 2 + 1 ∧
        ¬ HasInfPrefixTower A.accepts B.accepts) ∧
    (∀ {d : ℕ} (hd : 1 ≤ d),
      Fintype.card (Fin d × Bool) = 2 * d ∧ Fintype.card Bool = 2 ∧
      (∃ ws : List (List BinSym),
        IsPrefixTower (total2dDFA d hd).accepts total2StateBinDFA.accepts ws ∧
        ws.length = (2 * d * 2) / 2) ∧
      ¬ HasInfPrefixTower (total2dDFA d hd).accepts total2StateBinDFA.accepts) :=
  ⟨fun A B hA hB hno _ htow => holubMT19_theorem20_partial A B hA hB hno htow,
   fun A B hA hB hno _ htow => holubMT19_theorem20_total A B hA hB hno htow,
   fun hn1 hn2 he1 he2 => holubMT19_corollary22 hn1 hn2 he1 he2,
   fun hd => holubMT19_corollary22_total hd⟩

/-- **Table 1(b), Prefix Characterization, NFA Bounds, & Binary Superpolynomiality
(`Theorem 17`, `Example 18`, `Theorem 9`, `Corollaries 10–11, 23–24`):**
Packages the 6-state `PrefixPattern` characterization of infinite prefix towers, the `2`-state vs
context-free non-regular separation, NFA upper/lower exponential prefix bounds, the `n`-vs-`2`
NFA-vs-DFA tower of height `2^n`, and superpolynomial binary NFA towers exceeding every `n^p`. -/
theorem table1b_nfa_and_infinite_prefix_bounds :
    (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁]
      (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α),
      HasInfPrefixTower N₀.accepts N₁.accepts ↔
        ∃ σ σ₁ σ₂ τ τ₁ τ₂, PrefixPattern N₀ N₁ σ σ₁ σ₂ τ τ₁ τ₂) ∧
    (Fintype.card Bool = 2 ∧ AngDFA.IsRegularLang (rs59DFAToAngDFA ex18K).lang ∧
      ¬ AngDFA.IsRegularLang ex18L ∧ (∀ w, ¬ (ex18K.accepts w ∧ ex18L w = true)) ∧
      (∀ k : ℕ, ∃ ws : List (List Bool),
        IsPrefixTower ex18K.accepts (fun w => ex18L w = true) ws ∧ ws.length = 2 * k) ∧
      ¬ HasInfPrefixTower ex18K.accepts (fun w => ex18L w = true)) ∧
    (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁]
      (A : RS59NFA Q₀ α) (B : RS59NFA Q₁ α), 1 ≤ Fintype.card Q₀ →
      1 ≤ Fintype.card Q₁ → ¬ HasInfPrefixTower A.accepts B.accepts →
      ∀ {ws : List (List α)}, IsPrefixTower A.accepts B.accepts ws →
      ws.length ≤ 2 ^ (Fintype.card Q₀ + Fintype.card Q₁ - 1) -
        2 ^ (Fintype.card Q₀ - 1) - 2 ^ (Fintype.card Q₁ - 1) + 1) ∧
    (∀ {n₁ n₂ : ℕ}, 2 ≤ n₁ → 2 ≤ n₂ →
      ∃ (Q₀ Q₁ α : Type) (_ : Fintype Q₀) (_ : Fintype Q₁) (_ : Fintype α)
        (A : RS59NFA Q₀ α) (B : RS59NFA Q₁ α) (ws : List (List α)),
        Fintype.card Q₀ = n₁ ∧ Fintype.card Q₁ = n₂ ∧ Fintype.card α = n₁ + n₂ - 2 ∧
        IsPrefixTower A.accepts B.accepts ws ∧ ws.length = 2 ^ (n₁ + n₂ - 2) - 2 ^ (n₂ - 1) + 2 ∧
        ¬ HasInfPrefixTower A.accepts B.accepts) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      ∃ (Q₀ Q₁ α : Type) (_ : Fintype Q₀) (_ : Fintype Q₁) (_ : Fintype α)
        (A : RS59NFA Q₀ α) (B : RS59DFA Q₁ α) (ws : List (List α)),
        Fintype.card Q₀ = n ∧ Fintype.card Q₁ = 2 ∧ Fintype.card α = n ∧
        IsPrefixTower A.accepts B.accepts ws ∧ ws.length = 2 ^ n ∧
        ¬ HasInfSubseqTower A.accepts B.accepts ∧ ¬ HasInfPrefixTower A.accepts B.accepts) ∧
    (∀ p : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ (Q₀ Q₁ : Type) (_ : Fintype Q₀) (_ : Fintype Q₁)
        (A : RS59NFA Q₀ Bool) (B : RS59NFA Q₁ Bool) (ws : List (List Bool)),
        Fintype.card Q₀ ≤ n ∧ Fintype.card Q₁ ≤ n ∧
        IsPrefixTower A.accepts B.accepts ws ∧ n ^ p < ws.length ∧
        ¬ HasInfPrefixTower A.accepts B.accepts) :=
  ⟨fun N₀ N₁ => holubMT19_theorem17 N₀ N₁,
   holubMT19_example18,
   holubMT19_corollary23.1,
   fun hn1 hn2 => holubMT19_corollary23.2 hn1 hn2,
   fun hn => holubMT19_corollary11 hn,
   fun p => holubMT19_corollary24 p⟩

/-! ## Section 3: Exponential Subsequence-vs-Prefix DFA Gaps & Concrete Witnesses -/

/-- **Exponential Subsequence-vs-Prefix Gap on Total DFAs (`Theorem 12`, `Corollary 16`, `Theorem 20`):**
Contrast between subsequence and prefix towers for total `RS59DFA`s:
1. For `(n+2)`-vs-`2` total DFAs, there exists a finite subsequence tower of exponential height
   `2^n` with no infinite subsequence tower (`Theorem 12`), whereas **every** finite prefix tower
   between **any** two nonempty total DFAs of sizes `n + 2` and `2` (without an infinite prefix
   tower) has height at most `((n + 2) * 2) / 2 = n + 2` (`Theorem 20`).
2. For `n`-state total DFAs over fixed `k`-ary alphabets (`n ≥ 4k`), subsequence towers reach
   `n^k / (4k)^k` (`Corollary 16`), whereas all prefix towers stay bounded by `⌊n^2 / 2⌋` (`Theorem 20`). -/
theorem dfa_subseq_vs_prefix_gap :
    (∀ {n : ℕ}, 1 ≤ n →
      Fintype.card (Option (Fin (n + 1))) = n + 2 ∧ Fintype.card Bool = 2 ∧
      (∃ ws : List (List (Sym12 n)), ws.length = 2 ^ n ∧
        IsSubseqTower (dfa12A n).accepts (dfa12B n).accepts ws) ∧
      ¬ HasInfSubseqTower (dfa12A n).accepts (dfa12B n).accepts ∧
      (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [Fintype Q₁]
        (A : RS59DFA Q₀ α) (B : RS59DFA Q₁ α),
        Fintype.card Q₀ = n + 2 → Fintype.card Q₁ = 2 →
        (∃ u, A.accepts u) → (∃ v, B.accepts v) →
        ¬ HasInfPrefixTower A.accepts B.accepts →
        ∀ {ws : List (List α)}, IsPrefixTower A.accepts B.accepts ws →
        ws.length ≤ n + 2)) ∧
    (∀ {k n : ℕ}, 2 ≤ k → 4 * k ≤ n →
      (∃ (Q₀ Q₁ α : Type) (_ : Fintype Q₀) (_ : Fintype Q₁) (_ : Fintype α)
        (A : RS59DFA Q₀ α) (B : RS59DFA Q₁ α) (ws : List (List α)),
        Fintype.card Q₀ ≤ n ∧ Fintype.card Q₁ ≤ n ∧ Fintype.card α = k ∧
        IsSubseqTower A.accepts B.accepts ws ∧ n ^ k ≤ (4 * k) ^ k * ws.length ∧
        ¬ HasInfSubseqTower A.accepts B.accepts) ∧
      (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [Fintype Q₁]
        (A : RS59DFA Q₀ α) (B : RS59DFA Q₁ α),
        Fintype.card Q₀ ≤ n → Fintype.card Q₁ ≤ n →
        (∃ u, A.accepts u) → (∃ v, B.accepts v) →
        ¬ HasInfPrefixTower A.accepts B.accepts →
        ∀ {ws : List (List α)}, IsPrefixTower A.accepts B.accepts ws →
        ws.length ≤ (n * n) / 2)) := by
  refine ⟨fun {n} hn => ?_, fun {k n} hk hn => ?_⟩
  · obtain ⟨h0, h1, hsub, hno⟩ := holubMT19_theorem12 n hn
    refine ⟨h0, h1, hsub, hno, fun A B hq0 hq1 hAne hBne hno_p _ htow => ?_⟩
    have hbd := holubMT19_theorem20_total A B hAne hBne hno_p htow
    rw [hq0, hq1] at hbd
    omega
  · refine ⟨holubMT19_corollary16 hk hn, fun {Q₀ Q₁ _} _ _ A B hq0 hq1 hAne hBne hno_p _ htow => ?_⟩
    have hbd := holubMT19_theorem20_total A B hAne hBne hno_p htow
    have hmul : Fintype.card Q₀ * Fintype.card Q₁ ≤ n * n := Nat.mul_le_mul hq0 hq1
    exact Nat.le_trans hbd (Nat.div_le_div_right hmul)

/-- **Concrete `decide` & Errata Witnesses (`[HolubMT19-E1]`, `[E2]`, `[P2-1]`):**
1. `[E1]` Greedy-factorization counterexample `starCounterNFA` (`depth = 3`, `4` cycle factors),
   paired with exact `towerWeight` arithmetic checks.
2. `[E2]` Direct counterexample `rawPrefixCE_thm9` showing why the raw 1-state `B` construction
   in Theorem 9 fails prefix-tower alternation without the repaired `B9State` automaton.
3. `[P2-1]` Concrete `4`-vs-`2` DFA prefix gap (`PartialDFA` height `5` vs total `RS59DFA` tight
   height `4`), plus `decide` checks on `ex18K`/`ex18L` (`k = 2` prefix tower) and `holubMT19_lemma19`. -/
theorem holubMT19_witnesses_and_errata :
    (starCounterWalk.IsAccepting starCounterNFA ∧
      (∀ w : NFAWalk (Fin 5) (Fin 8), w.IsValid starCounterNFA → w.IsSimple → w.states.length ≤ 3) ∧
      (greedyFactorize starCounterWalk).countP (·.isCycle) = 4) ∧
    (towerWeight 3 2 = 12 ∧ towerWeight 2 3 = 14 ∧ (2 ^ 4 - 1) / (2 - 1) = 15) ∧
    (∃ u : List (TowerSym 2 1), (nfa9B 2 [1]).accepts (u.take 7) ∧
      (nfa9B 2 [1]).accepts (u.take 8) ∧
      ¬ IsPrefixTower (nfa9A [1, 1] 1).accepts (nfa9B 2 [1]).accepts
        ((List.range (u.length + 1)).map u.take)) ∧
    ((∃ ws : List (List BinSym),
      IsPrefixTower (partial2dDFA 2 (by omega)).accepts (binaryThm3DFA 1).accepts ws ∧
      ws.length = 5) ∧
      (∃ ws : List (List BinSym),
        IsPrefixTower (total2dDFA 2 (by omega)).accepts total2StateBinDFA.accepts ws ∧
        ws.length = 4)) ∧
    (ex18K.accept (ex18K.eval (ex18Word 2 0)) = true ∧
      ex18L (ex18Word 2 0) = false ∧
      ex18K.accept (ex18K.eval (ex18Word 2 1)) = false ∧
      ex18L (ex18Word 2 1) = true ∧
      ex18K.accept (ex18K.eval (ex18Word 2 2)) = true ∧
      ex18L (ex18Word 2 2) = false ∧
      ex18K.accept (ex18K.eval (ex18Word 2 3)) = false ∧
      ex18L (ex18Word 2 3) = true ∧
      (4 * min (2 * 2) (3 * 1) ≤ (2 + 3) * (2 + 1) ∧
        4 * min (2 * 2) (3 * 1) + 2 ≤ (2 + 3) * (2 + 1))) := by
  refine ⟨?_, by decide, rawPrefixCE_thm9, ?_, by decide⟩
  · obtain ⟨h1, _, h3, h4⟩ := starCounterNFA_refutes_depth_bound
    exact ⟨h1, h3, h4⟩
  · obtain ⟨_, _, _, h21, _⟩ := holubMT19_theorem21 (d := 2) (e := 1) (by omega) (by omega) (by decide)
    obtain ⟨_, _, h22t, _⟩ := holubMT19_corollary22_total (d := 2) (by omega)
    exact ⟨h21, h22t⟩

/-! ## Section 4: Master Atlas Theorem -/

/-- **Holub–Masopust–Thomazo (2019), Complete Formalization Atlas (`§4.4`):**
Combines Table 1(a) subsequence bounds, Table 1(b) prefix bounds, exponential subsequence-vs-prefix
total-DFA separations, and verified errata/tightness witnesses under a single zero-Mathlib
top-level theorem. -/
theorem holubMT19_alternating_towers_atlas :
    (∀ {n : ℕ}, 3 ≤ n →
      let ds := List.replicate (n - 2) 1; let es := List.replicate (n - 2) 1
      Fintype.card (A5State ds) = n ∧ Fintype.card (B5State es 1) = n ∧
      Fintype.card (TowerSym ds.length es.length) = 2 * n - 3 ∧
      (∃ ws : List (List (TowerSym ds.length es.length)),
        IsSubseqTower (subseqThm5NFA_A ds es.length).accepts
          (subseqThm5NFA_B ds.length es 1).accepts ws ∧
        ws.length = 2 ^ (2 * n - 3) + 2) ∧
      ¬ HasInfSubseqTower (subseqThm5NFA_A ds es.length).accepts
        (subseqThm5NFA_B ds.length es 1).accepts) ∧
    (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [Fintype Q₁]
      (A : RS59DFA Q₀ α) (B : RS59DFA Q₁ α),
      (∃ u, A.accepts u) → (∃ v, B.accepts v) →
      ¬ HasInfPrefixTower A.accepts B.accepts →
      ∀ {ws : List (List α)}, IsPrefixTower A.accepts B.accepts ws →
      ws.length ≤ (Fintype.card Q₀ * Fintype.card Q₁) / 2) ∧
    (∀ {n₁ n₂ : ℕ}, 2 ≤ n₁ → 2 ≤ n₂ → n₁ % 2 = 0 → n₂ % 2 = 0 →
      ∃ (Q₀ Q₁ : Type) (_ : Fintype Q₀) (_ : Fintype Q₁)
        (A : PartialDFA Q₀ BinSym) (B : PartialDFA Q₁ BinSym) (ws : List (List BinSym)),
        Fintype.card Q₀ = n₁ ∧ Fintype.card Q₁ = n₂ ∧
        IsPrefixTower A.accepts B.accepts ws ∧ ws.length = (n₁ * n₂) / 2 + 1 ∧
        ¬ HasInfPrefixTower A.accepts B.accepts) ∧
    (∀ p : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ (Q₀ Q₁ : Type) (_ : Fintype Q₀) (_ : Fintype Q₁)
        (A : RS59NFA Q₀ Bool) (B : RS59NFA Q₁ Bool) (ws : List (List Bool)),
        Fintype.card Q₀ ≤ n ∧ Fintype.card Q₁ ≤ n ∧
        IsPrefixTower A.accepts B.accepts ws ∧ n ^ p < ws.length ∧
        ¬ HasInfPrefixTower A.accepts B.accepts) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (∃ ws : List (List (Sym12 n)), ws.length = 2 ^ n ∧
        IsSubseqTower (dfa12A n).accepts (dfa12B n).accepts ws) ∧
      (∀ {Q₀ Q₁ α : Type} [Fintype Q₀] [Fintype Q₁]
        (A : RS59DFA Q₀ α) (B : RS59DFA Q₁ α),
        Fintype.card Q₀ = n + 2 → Fintype.card Q₁ = 2 →
        (∃ u, A.accepts u) → (∃ v, B.accepts v) →
        ¬ HasInfPrefixTower A.accepts B.accepts →
        ∀ {ws : List (List α)}, IsPrefixTower A.accepts B.accepts ws →
        ws.length ≤ n + 2)) :=
  ⟨table1a_nfa_subsequence_bounds.2.2.2.2,
   table1b_dfa_prefix_bounds.2.1,
   table1b_dfa_prefix_bounds.2.2.1,
   table1b_nfa_and_infinite_prefix_bounds.2.2.2.2.2,
   fun hn => ⟨(dfa_subseq_vs_prefix_gap.1 hn).2.2.1, (dfa_subseq_vs_prefix_gap.1 hn).2.2.2.2⟩⟩

end PNP.HolubMT19
