/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ang87DFAMyhillNerodeCore
import PNP.RS59FiniteAutomataCore
import PNP.EM65FiniteTransducerCore
import PNP.KutribMW24UnaryXNFADeterminizationCore
import PNP.FleischerS20LexSmallestFactorCore
import PNP.FleischerS20LexSmallestStateComplexityTheorem
import PNP.FleischerS20SuccessorTransducerTheorem

/-!
# State Complexity of Lexicographically Smallest Words and Successors — Atlas (Fleischer & Shallit 2020)

Unified public atlas packaging the complete formalization of Lukas Fleischer & Jeffrey Shallit,
*The State Complexity of Lexicographically Smallest Words and Computing Successors*,
DLT 2020 (`https://doi.org/10.1007/978-3-030-48516-0_7`) /
IJFCS 2021 (`https://doi.org/10.1142/s0129054121420028`) /
arXiv:2003.08249v1 (`https://doi.org/10.48550/arXiv.2003.08249`).

This module carries **zero direct Mathlib imports** and exposes:

1. **Concrete Errata & Boundary Witnesses (`Section 1`):**
   - `fs20_e3_lem5_bullet1_counterexample` and `fs20_e3_lem5_bullet2_counterexample`: `decide`
     refutations of both literal comparison bullets in Lemma 5 (`[FS20-E3]`).
   - `fs20_e4_lem7_three_bool_counterexample`: refutation of the literal 3-boolean activity
     component in Lemma 7 when `|z_i| ≥ 2` (`[FS20-E4]`).
   - `fs20_e6_thm9_formula_gap_decide` and `fs20_e6_thm9_exact_state_counts`: concrete
     verification of the exact `Thm9State k` sizes `6, 11, 19` at `k = 1, 2, 3` (`[FS20-E6]`).
   - `fs20_e6_thm18_k3_decide_witness` and `fs20_e6_thm18_k3_counterexample_and_repair`:
     concrete refutation of the paper's `k = 3` witness `2 #^{30} ↦ 2 #^{32}` (both because
     `3 ∤ 32` and because `3 #^{30} ∈ L_3` lies strictly between them) alongside verification of
     the repaired successor pair `3 #^{90} ↦ 1 #^{92}` in `thm18Lang 3` (`[FS20-E6]`).
   - `fs20_e7_cor13_empty_length_counterexample`: concrete witness showing that
     `noLargerSameLen L` strictly contains `langSameLenGe (lexLargest L)` at lengths absent from
     `L`, justifying the disjoint-union repair `langSameLenGe (lexLargest L) ⊔ noSameLen L`
     (`noLargerSameLen_iff_disjoint_union`, `[FS20-E7]`).
2. **Master Bundle (`Section 2`):**
   - `fleischerS20_complete_atlas`: single unified theorem bundling Lemmas 1–5 (repaired),
     pure-`ℕ` Fine–Wilf, repaired Lemma 7, Theorems 8–9, Corollaries 10–11, Theorem 12,
     repaired Corollaries 13–14, repaired Theorem 15, Lemma 16, repaired Theorems 17–18, and
     Corollary 19.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.FleischerS20LexSmallestAtlas

open PNP.Ang87DFAMyhillNerodeCore
open PNP.RS59FiniteAutomataCore
open PNP.EM65FiniteTransducerCore
open PNP.KutribMW24UnaryXNFADeterminizationCore
open PNP.FleischerS20LexSmallestFactorCore
open PNP.FleischerS20LexSmallestStateComplexityTheorem
open PNP.FleischerS20SuccessorTransducerTheorem

/-! ## Section 1: Concrete Errata & Boundary Witnesses -/

/-- **Erratum `[FS20-E3]` Witness 1 (Lemma 5, Bullet 1):**
`t₁ = (ε, 1, 00)` and `t₂ = (0, 1, 1)` over `Fin 2` share `|x z| = 2` and `y₁ = y₂ = 1`, with
`x₁ z₁ < x₂ z₂`, yet at `m = 1` we have `t₂.word 1 < t₁.word 1`. -/
theorem fs20_e3_lem5_bullet1_counterexample :
    let t₁ : FactorTuple (Fin 2) := ⟨[], [1], [0, 0]⟩
    let t₂ : FactorTuple (Fin 2) := ⟨[0], [1], [1]⟩
    (t₁.x ++ t₁.z).length = (t₂.x ++ t₂.z).length ∧
      t₁.y = t₂.y ∧
      radixLt (t₁.x ++ t₁.z) (t₂.x ++ t₂.z) ∧
      radixLt (t₂.word 1) (t₁.word 1) :=
  lem5_bullet1_counterexample

/-- **Erratum `[FS20-E3]` Witness 2 (Lemma 5, Bullet 2):**
`t₁ = (0, 1, 1)` and `t₂ = (01, 0, ε)` over `Fin 2` share `|x z| = 2` and `|y| = 1` with
`y₁ ≠ y₂` and `x₁ y₁ < x₂ y₂`, yet at `m = 2` we have `t₂.word 2 < t₁.word 2`. -/
theorem fs20_e3_lem5_bullet2_counterexample :
    let t₁ : FactorTuple (Fin 2) := ⟨[0], [1], [1]⟩
    let t₂ : FactorTuple (Fin 2) := ⟨[0, 1], [0], []⟩
    (t₁.x ++ t₁.z).length = (t₂.x ++ t₂.z).length ∧
      t₁.y.length = t₂.y.length ∧
      t₁.y ≠ t₂.y ∧
      radixLt (t₁.x ++ t₁.y) (t₂.x ++ t₂.y) ∧
      radixLt (t₂.word 2) (t₁.word 2) :=
  lem5_bullet2_counterexample

/-- **Erratum `[FS20-E4]` Witness (Lemma 7, 3-Boolean Activity Component):**
For `t = (ε, 0, 112)` over `Fin 3`, the prefixes `u₁ = 0^{20} 1` and `u₂ = 0^{20} 11` agree on
`|u| mod |y|` and on all three boolean activity flags `(False, True, False)`, yet appending `2`
separates them with respect to `t`. -/
theorem fs20_e4_lem7_three_bool_counterexample :
    let t : FactorTuple (Fin 3) := ⟨[], [0], [1, 1, 2]⟩
    let u₁ : List (Fin 3) := List.replicate 20 0 ++ [1]
    let u₂ : List (Fin 3) := List.replicate 20 0 ++ [1, 1]
    u₁.length % t.y.length = u₂.length % t.y.length ∧
      (¬ ∃ m : ℕ, u₁ <+: t.x ++ repeatWord t.y m) ∧
      (¬ ∃ m : ℕ, u₂ <+: t.x ++ repeatWord t.y m) ∧
      (u₁ <+: t.word 20 ∧ u₂ <+: t.word 20) ∧
      (∀ m : ℕ, u₁ ≠ t.word m) ∧
      (∀ m : ℕ, u₂ ≠ t.word m) ∧
      (∀ m : ℕ, u₁ ++ [2] ≠ t.word m) ∧
      u₂ ++ [2] = t.word 20 :=
  lem7_three_bool_counterexample

private theorem nthPrime_zero_eq : nthPrime 0 = 2 := by
  have h : Nat.count Nat.Prime 2 = 0 := by decide
  unfold nthPrime; rw [← h]; exact Nat.nth_count Nat.prime_two

private theorem nthPrime_one_eq : nthPrime 1 = 3 := by
  have h : Nat.count Nat.Prime 3 = 1 := by decide
  unfold nthPrime; rw [← h]; exact Nat.nth_count Nat.prime_three

private theorem nthPrime_two_eq : nthPrime 2 = 5 := by
  have h : Nat.count Nat.Prime 5 = 2 := by decide
  unfold nthPrime; rw [← h]; exact Nat.nth_count (by decide)

/-- **Erratum `[FS20-E6]` Arithmetic Witness (Theorem 9, `k = 1, 2, 3`):**
Decidable verification that the exact binary DFA state count `(k^2 + k + 6) / 2 + ∑_{i < k} p_i`
yields `6, 11, 19` at `k = 1, 2, 3`, strictly exceeding `k^2 + ∑_{i < k} p_i` (`3` and `9`) at
`k = 1, 2`. -/
theorem fs20_e6_thm9_formula_gap_decide :
    ((1 ^ 2 + 1 + 6) / 2 + 2 = 6 ∧ 1 ^ 2 + 2 = 3 ∧ 3 < 6) ∧
    ((2 ^ 2 + 2 + 6) / 2 + (2 + 3) = 11 ∧ 2 ^ 2 + (2 + 3) = 9 ∧ 9 < 11) ∧
    ((3 ^ 2 + 3 + 6) / 2 + (2 + 3 + 5) = 19 ∧ 3 ^ 2 + (2 + 3 + 5) = 19) := by
  decide

/-- **Erratum `[FS20-E6]` Exact Cardinality Witness (Theorem 9, `Thm9State 1..3`):**
`Thm9State k` has exact cardinalities `6`, `11`, and `19` for `k = 1, 2, 3`. -/
theorem fs20_e6_thm9_exact_state_counts :
    Fintype.card (Thm9State 1) = 6 ∧
    Fintype.card (Thm9State 2) = 11 ∧
    Fintype.card (Thm9State 3) = 19 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [thm9State_card 1, Fin.sum_univ_one]; simp [nthPrime_zero_eq]
  · rw [thm9State_card 2, Fin.sum_univ_two]; simp [nthPrime_zero_eq, nthPrime_one_eq]
  · rw [thm9State_card 3, Fin.sum_univ_three]
    simp [nthPrime_zero_eq, nthPrime_one_eq, nthPrime_two_eq]

/-- **Erratum `[FS20-E6]` Decidable Witness (Theorem 18, `k = 3`, `P = 30`):**
Concrete `decide` check over `SuccSym 3` (`p₀ = 2, p₁ = 3, p₂ = 5`):
1. The paper's claimed successor `2 #^{32}` fails `3 ∣ 32`, and `3 #^{30}` (`5 ∣ 30`) lies
   strictly between `2 #^{30}` and `2 #^{32}` in radix order.
2. In the repaired pair `3 #^{90} ↦ 1 #^{92}` (`ℓ = 3`), `5 ∣ 90`, `2 ∣ 92`, and `91` is
   indivisible by all three primes `2, 3, 5`. -/
theorem fs20_e6_thm18_k3_decide_witness :
    let w_in : List (SuccSym 3) := .digit ⟨1, by decide⟩ :: List.replicate 30 .hash
    let w_mid : List (SuccSym 3) := .digit ⟨2, by decide⟩ :: List.replicate 30 .hash
    let w_paper : List (SuccSym 3) := .digit ⟨1, by decide⟩ :: List.replicate 32 .hash
    let u_rep : List (SuccSym 3) := .digit ⟨2, by decide⟩ :: List.replicate 90 .hash
    let v_rep : List (SuccSym 3) := .digit ⟨0, by decide⟩ :: List.replicate 92 .hash
    (3 ∣ 30 ∧ ¬ (3 ∣ 32) ∧ 5 ∣ 30) ∧
    (radixLtBool w_in w_mid = true ∧ radixLtBool w_mid w_paper = true) ∧
    (5 ∣ 90 ∧ 2 ∣ 92 ∧ ¬ (2 ∣ 91) ∧ ¬ (3 ∣ 91) ∧ ¬ (5 ∣ 91)) ∧
    radixLtBool u_rep v_rep = true := by
  decide

/-- **Erratum `[FS20-E6]` Language-Level Witness (Theorem 18, `thm18Lang 3`):**
For `k = 3` (`P = 30`, primes `2, 3, 5`):
- `w_mid = 3 #^{30}` belongs to `thm18Lang 3` and lies strictly between `2 #^{30}` and `2 #^{32}`,
  while `2 #^{32} ∉ thm18Lang 3` (hence `¬ IsLSuccessor (thm18Lang 3) (2 #^{30}) (2 #^{32})`).
- The repaired pair `(3 #^{90}, 1 #^{92})` satisfies `IsLSuccessor (thm18Lang 3) (3 #^{90}) (1 #^{92})`. -/
theorem fs20_e6_thm18_k3_counterexample_and_repair :
    let w_in : List (SuccSym 3) := .digit ⟨1, by decide⟩ :: List.replicate 30 .hash
    let w_mid : List (SuccSym 3) := .digit ⟨2, by decide⟩ :: List.replicate 30 .hash
    let w_paper : List (SuccSym 3) := .digit ⟨1, by decide⟩ :: List.replicate 32 .hash
    let u_rep : List (SuccSym 3) := .digit ⟨2, by decide⟩ :: List.replicate 90 .hash
    let v_rep : List (SuccSym 3) := .digit ⟨0, by decide⟩ :: List.replicate 92 .hash
    thm18Lang 3 w_in ∧ thm18Lang 3 w_mid ∧ ¬ thm18Lang 3 w_paper ∧
      radixLt w_in w_mid ∧ radixLt w_mid w_paper ∧
      ¬ IsLSuccessor (thm18Lang 3) w_in w_paper ∧
      IsLSuccessor (thm18Lang 3) u_rep v_rep := by
  intro w_in w_mid w_paper u_rep v_rep
  have hdec := fs20_e6_thm18_k3_decide_witness
  have hw_in : thm18Lang 3 w_in := ⟨⟨1, by decide⟩, 30, by rw [nthPrime_one_eq]; decide, rfl⟩
  have hw_mid : thm18Lang 3 w_mid := ⟨⟨2, by decide⟩, 30, by rw [nthPrime_two_eq]; decide, rfl⟩
  have hw_paper_not : ¬ thm18Lang 3 w_paper := by
    rintro ⟨i, m, hdvd, heq⟩
    have h1 := (List.cons.inj heq).1
    have h2 := congrArg List.length (List.cons.inj heq).2
    simp only [List.length_replicate] at h2
    have hi : i = ⟨1, by decide⟩ := (SuccSym.digit.inj h1).symm
    subst hi; subst h2
    rw [nthPrime_one_eq] at hdvd
    exact (by decide : ¬ (3 ∣ 32)) hdvd
  have hlt1 : radixLt w_in w_mid := (radixLtBool_eq_true_iff w_in w_mid).mp hdec.2.1.1
  have hlt2 : radixLt w_mid w_paper := (radixLtBool_eq_true_iff w_mid w_paper).mp hdec.2.1.2
  have hnot_succ : ¬ IsLSuccessor (thm18Lang 3) w_in w_paper := fun h => hw_paper_not h.1
  have hsucc_rep : IsLSuccessor (thm18Lang 3) u_rep v_rep := by
    refine ⟨⟨⟨0, by decide⟩, 92, by rw [nthPrime_zero_eq]; decide, rfl⟩,
      (radixLtBool_eq_true_iff u_rep v_rep).mp hdec.2.2.2, ?_⟩
    rintro w ⟨i, m, hdvd, rfl⟩ hlt_u
    have hm_ge : 90 ≤ m := by
      rcases hlt_u with hlen | ⟨hlen, _⟩
      · simp only [u_rep, List.length_cons, List.length_replicate] at hlen; omega
      · simp only [u_rep, List.length_cons, List.length_replicate] at hlen; omega
    by_cases hm90 : m = 90
    · exfalso; subst hm90
      rcases hlt_u with hlen | ⟨_, hlex⟩
      · simp [u_rep] at hlen
      · rw [lexLt_cons_cons] at hlex
        rcases hlex with hdl | ⟨_, hrep⟩
        · have : (2 : ℕ) < i.val := hdl; omega
        · exact lexLt_irrefl _ hrep
    · by_cases hm91 : m = 91
      · exfalso; subst hm91
        rcases i with ⟨iv, hiv⟩
        match iv, hiv with
        | 0, _ => rw [nthPrime_zero_eq] at hdvd; exact (by decide : ¬ (2 ∣ 91)) hdvd
        | 1, _ => rw [nthPrime_one_eq] at hdvd; exact (by decide : ¬ (3 ∣ 91)) hdvd
        | 2, _ => rw [nthPrime_two_eq] at hdvd; exact (by decide : ¬ (5 ∣ 91)) hdvd
      · by_cases hm92 : m = 92
        · subst hm92
          by_cases hi0 : i = ⟨0, by decide⟩
          · subst hi0; exact Or.inl rfl
          · refine Or.inr (Or.inr ⟨by simp [v_rep], ?_⟩)
            rw [lexLt_cons_cons]
            left
            change 0 < i.val
            have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            omega
        · exact Or.inr (Or.inl (by simp [v_rep]; omega))
  exact ⟨hw_in, hw_mid, hw_paper_not, hlt1, hlt2, hnot_succ, hsucc_rep⟩

/-- **Erratum `[FS20-E7]` Witness (Corollary 13 & Theorem 15, Empty-Length Discrepancy):**
For `L = { [true, false] }` and `v = [true]` (a length absent from `L`), `noLargerSameLen L v`
and `noSameLen L v` both hold, while `langSameLenGe (lexLargest L) v` is false. Thus
`B_≥(L) = langSameLenGe (lexLargest L) ⊔ noSameLen L` strictly requires the `X(L)` component. -/
theorem fs20_e7_cor13_empty_length_counterexample :
    let L : List Bool → Prop := fun w => w = [true, false]
    noLargerSameLen L [true] ∧
    noSameLen L [true] ∧
    ¬ langSameLenGe (lexLargest L) [true] := by
  intro L
  refine ⟨?_, ?_, ?_⟩
  · intro u hu hlen; subst hu; simp at hlen
  · intro u hu hlen; subst hu; simp at hlen
  · rintro ⟨u, ⟨hu, _⟩, hlen, _⟩; subst hu; simp at hlen

/-! ## Section 2: Unified Public Atlas Bundle (`Fleischer & Shallit 2020`) -/

/-- **Complete Fleischer & Shallit (2020) Atlas Bundle:**
Packages all main structural, state-complexity, and unambiguous-transducer theorems of
*The State Complexity of Lexicographically Smallest Words and Computing Successors*
(DLT 2020 / IJFCS 2021 / arXiv:2003.08249v1), including every repaired statement:
1. Thinness & dual symmetry of `S(L)` and `B(L)` (`lexSmallest_isThin`, `lexLargest_isThin`,
   `lexLargest_iff_lexSmallest_dual`).
2. Factor lemmas (`fleischerS20_lemma1`–`fleischerS20_lemma4`), pure-`ℕ` Fine–Wilf
   (`fine_wilf_nat`), and repaired periodic decomposition (`fleischerS20_lemma5_repaired`).
3. Repaired Myhill–Nerode bound (`fleischerS20_lemma7_repaired`), exact and subexponential
   DFA upper bounds (`fleischerS20_theorem8_exact`, `fleischerS20_theorem8_lexLargest_exact`),
   matching `landauG` / `2^{√(n/4)}` / superpolynomial NFA lower bounds (`fleischerS20_theorem9_landauG`),
   and tight summaries (`fleischerS20_corollary10`, `fleischerS20_corollary11`).
4. Thin-language `2n`-state UFA (`fleischerS20_theorem12`), repaired `B_≥(L)` UFA and `X(L)` DFA
   (`fleischerS20_corollary13_repaired_exact`, `fleischerS20_corollary14_exact`),
   length-preserving unambiguous successor transducer (`fleischerS20_theorem15_explicit`),
   `n`-padding lemma (`fleischerS20_lemma16`), full unambiguous successor transducer
   (`fleischerS20_theorem17_explicit`), primorial transducer lower bound
   (`fleischerS20_theorem18_landauG`), and tight transducer summary (`fleischerS20_corollary19`). -/
theorem fleischerS20_complete_atlas :
    -- (1) Thinness & order-dual symmetry of `S(L)` and `B(L)`.
    (∀ (α : Type) [LinearOrder α] (L : List α → Prop),
      IsThin (lexSmallest L) ∧ IsThin (lexLargest L)) ∧
    -- (2) Repaired Lemma 5 periodic representation (`≤ 2n^3 + n + 1` short + `≤ n` periodic tuples).
    (∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
      (M : AngDFA α Q), 3 ≤ Fintype.card Q → Nonempty (RepairedLemma5Rep M)) ∧
    -- (3) Repaired Lemma 7 finite Myhill–Nerode index (`O(n^6 + n^4 · landauF n)`).
    (∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
      (M : AngDFA α Q), 3 ≤ Fintype.card Q → RepairedLemma5Rep M →
      Finite (NerodeState (lexSmallestBool (dfaLangProp M))) ∧
        nerodeIndex (lexSmallestBool (dfaLangProp M)) ≤ lexSmallestDFABoundCore (Fintype.card Q)) ∧
    -- (4) Exact DFA upper bounds for `S(L)` and `B(L)` (Theorem 8).
    (∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q] (M : AngDFA α Q),
      (∃ (k : ℕ) (D : AngDFA α (Fin k)), k ≤ lexSmallestDFABound (Fintype.card Q) ∧
        ∀ w : List α, D.lang w = true ↔ lexSmallest (dfaLangProp M) w) ∧
      (∃ (k : ℕ) (D : AngDFA α (Fin k)), k ≤ lexSmallestDFABound (Fintype.card Q) ∧
        ∀ w : List α, D.lang w = true ↔ lexLargest (dfaLangProp M) w)) ∧
    -- (5) Exact `landauG` binary NFA lower bound for `S(L)` (Theorem 9).
    (∀ n : ℕ, 7 ≤ n → ∃ A : AngDFA Bool (Fin n),
      ∀ (Q : Type) [Fintype Q] (N : RS59NFA Q Bool),
        (∀ w : List Bool, N.accepts w ↔ lexSmallest (dfaLangProp A) w) →
        landauG ((n - 3) / 2) ≤ Fintype.card Q) ∧
    -- (6) Tight subexponential UB vs `2^{√(n/4)}` / superpolynomial LB for `S(L)` (Corollary 10).
    ((∀ c : ℕ, ∃ N : ℕ, ∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
        (M : AngDFA α Q), N ≤ Fintype.card Q →
        ∃ (k : ℕ) (D : AngDFA α (Fin k)), k ^ c ≤ 2 ^ Fintype.card Q ∧
          ∀ w : List α, D.lang w = true ↔ lexSmallest (dfaLangProp M) w) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : AngDFA Bool (Fin n),
        ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
          (∀ w : List Bool, NFA.accepts w ↔ lexSmallest (dfaLangProp A) w) →
          2 ^ Nat.sqrt (n / 4) ≤ Fintype.card Q) ∧
      (∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : AngDFA Bool (Fin n),
        ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
          (∀ w : List Bool, NFA.accepts w ↔ lexSmallest (dfaLangProp A) w) →
          n ^ c ≤ Fintype.card Q)) ∧
    -- (7) Tight subexponential UB vs `2^{√(n/4)}` / superpolynomial LB for `B(L)` (Corollary 11).
    ((∀ c : ℕ, ∃ N : ℕ, ∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
        (M : AngDFA α Q), N ≤ Fintype.card Q →
        ∃ (k : ℕ) (D : AngDFA α (Fin k)), k ^ c ≤ 2 ^ Fintype.card Q ∧
          ∀ w : List α, D.lang w = true ↔ lexLargest (dfaLangProp M) w) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : AngDFA Bool (Fin n),
        ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
          (∀ w : List Bool, NFA.accepts w ↔ lexLargest (dfaLangProp A) w) →
          2 ^ Nat.sqrt (n / 4) ≤ Fintype.card Q) ∧
      (∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : AngDFA Bool (Fin n),
        ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
          (∀ w : List Bool, NFA.accepts w ↔ lexLargest (dfaLangProp A) w) →
          n ^ c ≤ Fintype.card Q)) ∧
    -- (8) Thin-language `2n`-state UFA for `L_≤` and `L_≥` (Theorem 12).
    (∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
      (M : AngDFA α Q), IsThin (dfaLangProp M) →
      Fintype.card (Q × Bool) = 2 * Fintype.card Q ∧
      IsUnambiguousNFA (ufaLe M) ∧
      (∀ v : List α, (ufaLe M).accepts v ↔ langSameLenLe (dfaLangProp M) v) ∧
      IsUnambiguousNFA (ufaGe M) ∧
      (∀ v : List α, (ufaGe M).accepts v ↔ langSameLenGe (dfaLangProp M) v)) ∧
    -- (9) Repaired Corollary 13 (`B_≥(L)` UFA) and Corollary 14 (`X(L)` DFA).
    (∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q] (M : AngDFA α Q),
      (∃ (k : ℕ) (N : RS59NFA (Fin k) α),
        k ≤ 2 * lexSmallestDFABound (Fintype.card Q) + 2 * Fintype.card Q ^ 2 + 1 +
            landauF (Fintype.card Q) ∧
        IsUnambiguousNFA N ∧
        ∀ v : List α, N.accepts v ↔ noLargerSameLen (dfaLangProp M) v) ∧
      (∃ (k : ℕ) (D : AngDFA α (Fin k)),
        k ≤ 2 * Fintype.card Q ^ 2 + 1 + landauF (Fintype.card Q) ∧
        ∀ u : List α, D.lang u = true ↔ noSameLen (dfaLangProp M) u)) ∧
    -- (10) Repaired Theorem 15 (letter-to-letter unambiguous length-preserving successor transducer).
    (∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q] (M : AngDFA α Q),
      ∃ (k : ℕ) (T : NormFST (Fin k) α α),
        k ≤ Fintype.card Q + Fintype.card Q * Fintype.card α ^ 2 *
            (2 * lexSmallestDFABound (Fintype.card Q) + 2 * Fintype.card Q ^ 2 + 1 +
              landauF (Fintype.card Q)) *
            lexSmallestDFABound (Fintype.card Q) *
            (2 * (Fintype.card Q + 1) ^ 2 + 1 + landauF (Fintype.card Q + 1)) ∧
        (∀ e ∈ T.trans, (∃ a : α, e.inp = some a) ∧ (∃ b : α, e.out = some b)) ∧
        IsUnambiguousNormFST T ∧
        ∀ u v : List α, (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp M) u v ∧ v.length = u.length) ∧
    -- (11) Lemma 16 (`n`-padding bound & exact padded successor reduction).
    (∀ (α Q : Type) [LinearOrder α] [Fintype Q] (M : AngDFA α Q) (u : List α),
      (∀ v : List α, IsLSuccessor (dfaLangProp M) u v →
        u.length ≤ v.length ∧ v.length ≤ u.length + Fintype.card Q) ∧
      (∀ w : List (PadSym α),
        (IsLSuccessor (dfaLangProp (padDFA M))
            (List.replicate (Fintype.card Q) PadSym.pad ++ u.map PadSym.sym) w ∧
          w.length = (List.replicate (Fintype.card Q) PadSym.pad ++ u.map PadSym.sym).length) ↔
        ∃ v : List α, IsLSuccessor (dfaLangProp M) u v ∧
          w = List.replicate (Fintype.card Q + u.length - v.length) PadSym.pad ++ v.map PadSym.sym)) ∧
    -- (12) Repaired Theorem 17 (explicit full unambiguous successor transducer).
    (∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q] (M : AngDFA α Q),
      ∃ (k : ℕ) (T : NormFST (Fin k) α α),
        k ≤ (Fintype.card Q + 1) *
            ((Fintype.card Q + 2) + (Fintype.card Q + 2) * (Fintype.card α + 1) ^ 2 *
              (2 * lexSmallestDFABound (Fintype.card Q + 2) + 2 * (Fintype.card Q + 2) ^ 2 + 1 +
                landauF (Fintype.card Q + 2)) *
              lexSmallestDFABound (Fintype.card Q + 2) *
              (2 * (Fintype.card Q + 3) ^ 2 + 1 + landauF (Fintype.card Q + 3))) ∧
        IsUnambiguousNormFST T ∧
        ∀ u v : List α, (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp M) u v) ∧
    -- (13) Repaired Theorem 18 (`landauG (n - 2)` transducer lower bound) & Corollary 19.
    ((∀ n : ℕ, 4 ≤ n → ∃ (k : ℕ) (A : AngDFA (SuccSym k) (Fin n)),
      ∀ (Q : Type) [Fintype Q] (T : NormFST Q (SuccSym k) (SuccSym k)),
        (∀ u v : List (SuccSym k), (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp A) u v) →
        landauG (n - 2) ≤ Fintype.card Q) ∧
      ((∀ (α : Type) [Fintype α] [LinearOrder α] (c : ℕ),
        ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (M : AngDFA α Q),
          N ≤ Fintype.card Q →
          ∃ (k : ℕ) (T : NormFST (Fin k) α α), k ^ c ≤ 2 ^ Fintype.card Q ∧
            IsUnambiguousNormFST T ∧
            ∀ u v : List α, (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp M) u v) ∧
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (k : ℕ) (A : AngDFA (SuccSym k) (Fin n)),
          ∀ (Q : Type) [Fintype Q] (T : NormFST Q (SuccSym k) (SuccSym k)),
            (∀ u v : List (SuccSym k), (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp A) u v) →
            2 ^ Nat.sqrt ((n - 2) / 4) ≤ Fintype.card Q) ∧
        (∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (k : ℕ) (A : AngDFA (SuccSym k) (Fin n)),
          ∀ (Q : Type) [Fintype Q] (T : NormFST Q (SuccSym k) (SuccSym k)),
            (∀ u v : List (SuccSym k), (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp A) u v) →
            n ^ c ≤ Fintype.card Q))) :=
  ⟨fun _ _ L => ⟨lexSmallest_isThin L, lexLargest_isThin L⟩,
   fun _ _ _ _ _ _ M hn => fleischerS20_lemma5_repaired M hn,
   fun _ _ _ _ _ _ M hn rep => fleischerS20_lemma7_repaired M hn rep,
   fun _ _ _ _ _ _ M => ⟨fleischerS20_theorem8_exact M, fleischerS20_theorem8_lexLargest_exact M⟩,
   fleischerS20_theorem9_landauG,
   fleischerS20_corollary10,
   fleischerS20_corollary11,
   fun _ _ _ _ _ _ M hthin => fleischerS20_theorem12 M hthin,
   fun _ _ _ _ _ _ M => ⟨fleischerS20_corollary13_repaired_exact M, fleischerS20_corollary14_exact M⟩,
   fun _ _ _ _ _ _ M => fleischerS20_theorem15_explicit M,
   fun _ _ _ _ M u => fleischerS20_lemma16 M u,
   fun _ _ _ _ _ _ M => fleischerS20_theorem17_explicit M,
   ⟨fleischerS20_theorem18_landauG, fleischerS20_corollary19⟩⟩

end PNP.FleischerS20LexSmallestAtlas
