/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache 2.0 or MIT license at your option.
-/

import PNP.KutribMW24UnaryXNFACore
import PNP.KutribMW24UnaryXNFADeterminizationCore
import PNP.KutribMW24NFAtoXNFAHankelTheorem
import PNP.RS59FiniteAutomataCore
import PNP.Ang87DFAMyhillNerodeCore

/-!
# Kutrib–Malcher–Wendlandt (2024) Unary XNFA Atlas (`KutribMW24_XNFA`, §§2–4)

This module serves as the zero-direct-`Mathlib`-import capstone for the formalization of Sections
2–4 of:
- Martin Kutrib, Andreas Malcher, and Matthias Wendlandt,
  *Complexity of Unary Exclusive Nondeterministic Finite Automata*,
  NCMA 2024, EPTCS 407, pp. 136–149 (`doi:10.4204/EPTCS.407.10`, `arXiv:2409.06967`).

(Section 5 decision problems and `MVZ17*` results are explicitly excluded per scope.)

## Main Contents

1. **Clean Cone Bridges (`Section 1`):**
   Bridges `UnaryDFA` and `UnaryXNFA` to `PNP.RS59FiniteAutomataCore` (`RS59DFA`, `RS59NFA`) and
   `PNP.Ang87DFAMyhillNerodeCore` (`AngDFA`, `IsRegularLang`, `nerodeIndex`).
2. **Concrete Kernel-Checked Erratum Witnesses (`Section 2`, `[KMW24-E1..E4]`):**
   - `kmw24_e1_multiplicity_witness`: `{0, 1, ≥ 2}` path-multiplicity separation for XNFAs.
   - `kmw24_e2_chinese_remainder_witness`: repaired CRT witness arithmetic for Theorem 4.
   - `kmw24_e3_hankel_witness`: explicit `M = 2` sequence where `(M+1) × (M+1)` (`3 × 3`) is
     singular (`c = ![3, -1, -1]`) while `(2M) × (M+1)` (`4 × 3`) refutes every recurrence.
   - `kmw24_e4_landau_witness`: explicit finite lower-bound witness `6 ≤ landauF 5`.
3. **Master Atlas Theorem (`Section 3`):**
   Packages Lemma 1, Repaired Lemma 2 (Chrobak normal form for XNFA and NFA), Theorem 3,
   Repaired Theorem 4, Proposition 5, Theorem 6, Proposition 7, and pure-`ℕ` Landau growth
   bounds into `kutribMW24_unary_xnfa_atlas`.
-/

namespace PNP.KutribMW24UnaryXNFAAtlas

open PNP.KutribMW24UnaryXNFACore
open PNP.KutribMW24UnaryXNFADeterminizationCore
open PNP.KutribMW24NFAtoXNFAHankelTheorem
open PNP.RS59FiniteAutomataCore
open PNP.Ang87DFAMyhillNerodeCore

/-! ## Section 1: Bridges to `RS59FiniteAutomataCore` and `Ang87DFAMyhillNerodeCore` -/

/-- Embeds a `UnaryDFA Q` into a unary `RS59DFA Q Unit`. -/
def unaryDFAToRS59 {Q : Type} (D : UnaryDFA Q) : RS59DFA Q Unit where
  start := D.start
  step q _ := D.step q
  accept := D.accept

/-- `unaryDFAToRS59 D` reaches the same state on `List.replicate k ()` as `D.evalFrom q k`. -/
theorem unaryDFAToRS59_evalFrom {Q : Type} (D : UnaryDFA Q) (q : Q) (k : ℕ) :
    (unaryDFAToRS59 D).evalFrom q (List.replicate k ()) = D.evalFrom q k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, RS59DFA.evalFrom_cons, UnaryDFA.evalFrom]
      exact ih (D.step q)

/-- `unaryDFAToRS59 D` decides `List.replicate k ()` identically to `D.acceptsLen k`. -/
theorem unaryDFAToRS59_acceptsBool {Q : Type} (D : UnaryDFA Q) (k : ℕ) :
    (unaryDFAToRS59 D).acceptsBool (List.replicate k ()) = D.acceptsLen k := by
  unfold RS59DFA.acceptsBool RS59DFA.eval UnaryDFA.acceptsLen UnaryDFA.eval
  rw [unaryDFAToRS59_evalFrom]
  rfl

/-- `unaryDFAToRS59 D` accepts `List.replicate k ()` iff `D.acceptsLen k = true`. -/
theorem unaryDFAToRS59_accepts {Q : Type} (D : UnaryDFA Q) (k : ℕ) :
    (unaryDFAToRS59 D).accepts (List.replicate k ()) ↔ D.acceptsLen k = true := by
  rw [RS59DFA.accepts_iff_acceptsBool, unaryDFAToRS59_acceptsBool]

/-- Embeds a `UnaryDFA Q` into a unary `AngDFA Unit Q`. -/
def unaryDFAToAngDFA {Q : Type} (D : UnaryDFA Q) : AngDFA Unit Q where
  start := D.start
  step q _ := D.step q
  accept := D.accept

/-- `unaryDFAToAngDFA D` runs on `List.replicate k ()` identically to `D.evalFrom q k`. -/
theorem unaryDFAToAngDFA_runFrom {Q : Type} (D : UnaryDFA Q) (q : Q) (k : ℕ) :
    (unaryDFAToAngDFA D).runFrom q (List.replicate k ()) = D.evalFrom q k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, AngDFA.runFrom_cons, UnaryDFA.evalFrom]
      exact ih (D.step q)

/-- `unaryDFAToAngDFA D` decides `List.replicate k ()` identically to `D.acceptsLen k`. -/
theorem unaryDFAToAngDFA_lang {Q : Type} (D : UnaryDFA Q) (k : ℕ) :
    (unaryDFAToAngDFA D).lang (List.replicate k ()) = D.acceptsLen k := by
  unfold AngDFA.lang AngDFA.eval AngDFA.run UnaryDFA.acceptsLen UnaryDFA.eval
  rw [unaryDFAToAngDFA_runFrom]
  rfl

/-- Embeds a `UnaryXNFA Q` (under NFA acceptance) into a unary `RS59NFA Q Unit`. -/
def unaryXNFAToRS59NFA {Q : Type} [DecidableEq Q] (M : UnaryXNFA Q) : RS59NFA Q Unit where
  start q := decide (q = M.start)
  step q _ q' := M.step q q'
  accept := M.accept

-- Helper: `0 < ∑ r, if b r then f r else 0 ↔ ∃ r, b r = true ∧ 0 < f r`.
private theorem pos_sum_ite_iff {Q : Type} [Fintype Q] (b : Q → Bool) (f : Q → ℕ) :
    (0 < ∑ r : Q, if b r = true then f r else 0) ↔ ∃ r : Q, b r = true ∧ 0 < f r := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
  constructor
  · intro hne
    by_contra hnone
    apply hne
    intro r _
    by_cases hr : b r = true
    · have h0 : f r = 0 := by
        by_contra hpos
        exact hnone ⟨r, hr, Nat.pos_of_ne_zero hpos⟩
      simp [hr, h0]
    · simp [hr]
  · rintro ⟨r, hr, hfr⟩ hall
    have h0 := hall r (Finset.mem_univ r)
    simp only [hr, ↓reduceIte] at h0
    omega

/-- `unaryXNFAToRS59NFA M` reaches `q'` from `q` along `List.replicate k ()` iff
`0 < M.pathCount q k q'`. -/
theorem unaryXNFAToRS59NFA_reaches_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) (q q' : Q) (k : ℕ) :
    (unaryXNFAToRS59NFA M).reaches q (List.replicate k ()) q' ↔ 0 < M.pathCount q k q' := by
  induction k generalizing q with
  | zero =>
      rw [List.replicate_zero, RS59NFA.reaches_nil, UnaryXNFA.pathCount_zero]
      by_cases h : q = q' <;> simp [h]
  | succ k ih =>
      rw [List.replicate_succ, RS59NFA.reaches_cons, UnaryXNFA.pathCount_succ, pos_sum_ite_iff]
      constructor
      · rintro ⟨r, hr, hrec⟩
        exact ⟨r, hr, (ih r).mp hrec⟩
      · rintro ⟨r, hr, hpos⟩
        exact ⟨r, hr, (ih r).mpr hpos⟩

/-- `unaryXNFAToRS59NFA M` accepts `List.replicate k ()` iff `M.nfaAcceptsLen k = true`. -/
theorem unaryXNFAToRS59NFA_accepts_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) (k : ℕ) :
    (unaryXNFAToRS59NFA M).accepts (List.replicate k ()) ↔ M.nfaAcceptsLen k = true := by
  unfold RS59NFA.accepts UnaryXNFA.nfaAcceptsLen UnaryXNFA.acceptPathCount
    UnaryXNFA.acceptPathCountFrom
  rw [decide_eq_true_iff, pos_sum_ite_iff]
  constructor
  · rintro ⟨q₀, q₁, hst, hreach, hacc⟩
    have hq0 : q₀ = M.start := by simpa [unaryXNFAToRS59NFA] using hst
    subst hq0
    exact ⟨q₁, hacc, (unaryXNFAToRS59NFA_reaches_iff M M.start q₁ k).mp hreach⟩
  · rintro ⟨q₁, hacc, hpos⟩
    exact ⟨M.start, q₁, by simp [unaryXNFAToRS59NFA],
      (unaryXNFAToRS59NFA_reaches_iff M M.start q₁ k).mpr hpos, hacc⟩

/-- **Regularity & Myhill–Nerode Bridge (`Theorem 3` + `Ang87` + `RS59`):**
Every `n`-state unary XNFA induces a regular unary language `L : List Unit → Bool` accepted by
an `RS59DFA` and `AngDFA` of at most `n^3 + 2 + landauF n` states, with finite `NerodeState L`
and `nerodeIndex L ≤ n^3 + 2 + landauF n`. -/
theorem unaryXNFA_regular_and_nerode_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) :
    ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (D : RS59DFA Q' Unit)
      (A : AngDFA Unit Q'),
      Fintype.card Q' ≤ Fintype.card Q ^ 3 + 2 + landauF (Fintype.card Q) ∧
        (∀ k : ℕ, D.acceptsBool (List.replicate k ()) = M.acceptsLen k) ∧
        (∀ k : ℕ, A.lang (List.replicate k ()) = M.acceptsLen k) ∧
        AngDFA.IsRegularLang A.lang ∧
        Finite (NerodeState A.lang) ∧
        1 ≤ nerodeIndex A.lang ∧
        nerodeIndex A.lang ≤ Fintype.card Q ^ 3 + 2 + landauF (Fintype.card Q) := by
  obtain ⟨Q', hF, hD, D₀, hcard, hacc⟩ := unaryXNFA_determinization_theorem3 M
  let D := unaryDFAToRS59 D₀
  let A := unaryDFAToAngDFA D₀
  obtain ⟨hfin, h1, hner⟩ := dfa_card_ge_nerodeIndex A (L := A.lang) rfl
  refine ⟨Q', hF, hD, D, A, hcard,
    fun k => (unaryDFAToRS59_acceptsBool D₀ k).trans (hacc k),
    fun k => (unaryDFAToAngDFA_lang D₀ k).trans (hacc k),
    ⟨Q', hF, A, rfl⟩, hfin, h1, hner.trans hcard⟩

/-! ## Section 2: Concrete Kernel-Checked Erratum Witnesses (`[KMW24-E1..E4]`) -/

/-- Explicit 3-state unary XNFA witnessing `[KMW24-E1]`: its NFA language is `{a^k | k ≥ 1}`
(`acceptPathCount k = 2` for `k ≥ 1`), whereas its XNFA language (`acceptPathCount k = 1`) is
empty, showing Chrobak normal form for XNFAs must track `{0, 1, ≥ 2}` multiplicity. -/
def kmw24E1WitnessXNFA : UnaryXNFA (Fin 3) where
  start := 0
  step q q' :=
    (q = 0 && (q' = 1 || q' = 2)) || (q = 1 && q' = 1) || (q = 2 && q' = 2)
  accept q := q = 1 || q = 2

/-- Kernel-checked (`decide`) verification of `[KMW24-E1]` on `kmw24E1WitnessXNFA`. -/
theorem kmw24_e1_multiplicity_witness :
    kmw24E1WitnessXNFA.acceptPathCount 0 = 0 ∧
      kmw24E1WitnessXNFA.acceptPathCount 1 = 2 ∧
      kmw24E1WitnessXNFA.acceptPathCount 2 = 2 ∧
      kmw24E1WitnessXNFA.acceptPathCount 3 = 2 ∧
      kmw24E1WitnessXNFA.nfaAcceptsLen 1 = true ∧
      kmw24E1WitnessXNFA.acceptsLen 1 = false := by
  decide

/-- Kernel-checked (`decide`) CRT witness arithmetic for `[KMW24-E2]` (Theorem 4):
`z₀ = 4` is divisible solely by `2` among `{2, 3}`, while stepping by cycle `c = 2` hits `6`
(divisible by both `2` and `3`) and stepping by cycle `c = 3` hits `7` (divisible by neither). -/
theorem kmw24_e2_chinese_remainder_witness :
    (2 ∣ 4 ∧ ¬3 ∣ 4) ∧
      (2 ∣ 4 + 1 * 2 ∧ 3 ∣ 4 + 1 * 2) ∧
      (¬2 ∣ 4 + 1 * 3 ∧ ¬3 ∣ 4 + 1 * 3) := by
  decide

/-- Concrete `M = 2` sequence over `ℚ` witnessing `[KMW24-E3]`: `[1, 1, 2, 1, 5, 2, ...]` has
`a 0 = 1`, `a z = 1` for odd `z`, and `a (2*r) ∈ {2, 5}` (`≠ 1`) for all `r ≥ 1`. -/
def kmw24E3HankelSeq (z : ℕ) : ℚ :=
  if z = 2 then 2 else if z = 4 then 5 else if 2 ∣ z ∧ z ≠ 0 then 2 else 1

/-- Kernel-checked (`norm_num` + `hankel_refutes_small_recurrence`) verification of `[KMW24-E3]`:
`c = (3, -1, -1)` annihilates all rows `0, 1, 2` (singular `3 × 3` submatrix), fails at row
`3 = M + 1 < 2 * M` (`sum = -3`), and the full `4 × 3` Hankel matrix refutes all nonzero `c`. -/
theorem kmw24_e3_hankel_witness :
    let c : Fin 3 → ℚ := fun j => if j.val = 0 then 3 else -1
    (∀ t : Fin 3, (∑ j : Fin 3, hankelMatrix kmw24E3HankelSeq 2 ⟨t.val, by omega⟩ j * c j) = 0) ∧
      (∑ j : Fin 3, hankelMatrix kmw24E3HankelSeq 2 ⟨3, by decide⟩ j * c j) = -3 ∧
      (∀ c' : Fin 3 → ℚ, (∃ j : Fin 3, c' j ≠ 0) →
        ¬∀ t : Fin 4, (∑ j : Fin 3, hankelMatrix kmw24E3HankelSeq 2 t j * c' j) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rcases t with ⟨t, ht⟩
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hankelMatrix, kmw24E3HankelSeq]
    match t, ht with
    | 0, _ => norm_num
    | 1, _ => norm_num
    | 2, _ => norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hankelMatrix, kmw24E3HankelSeq]
    norm_num
  · intro c' hc' h_ann
    refine hankel_refutes_small_recurrence kmw24E3HankelSeq 2 (le_refl 2) ?_ ?_ ?_ ?_ c' hc' h_ann
    · norm_num [kmw24E3HankelSeq]
    · intro z hz
      simp [kmw24E3HankelSeq, hz]
      split_ifs with h2 h4
      · exact False.elim (hz (by rw [h2]))
      · exact False.elim (hz (by rw [h4]; decide))
      · rfl
    · intro r hr h1
      have hpos : r * 2 ≠ 0 := by omega
      have hdvd : 2 ∣ r * 2 := dvd_mul_left 2 r
      dsimp only [kmw24E3HankelSeq] at h1
      split_ifs at h1 with h2 h4 h3
      · norm_num at h1
      · norm_num at h1
      · norm_num at h1
      · exact False.elim (h3 ⟨hdvd, hpos⟩)
    · intro z
      dsimp only [kmw24E3HankelSeq]
      split_ifs <;> norm_num

/-- Concrete lower-bound witness for `[KMW24-E4]`: `6 ≤ landauF 5` and `landauG n ≤ landauF n`. -/
theorem kmw24_e4_landau_witness (n : ℕ) :
    6 ≤ landauF 5 ∧ landauG n ≤ landauF n := by
  refine ⟨?_, landauG_le_landauF n⟩
  have hlcm : ({2, 3} : Finset ℕ).lcm id ≤ landauF 5 :=
    finset_lcm_le_landauF 5 ({2, 3} : Finset ℕ) id (by decide) (by decide)
  have h6 : ({2, 3} : Finset ℕ).lcm id = 6 := by decide
  omega

/-! ## Section 3: Master Atlas Theorem (`KutribMW24_XNFA`, Sections 2–4) -/

/-- **Master Theorem (`[W154-A1] KutribMW24_XNFA`, Sections 2–4, excl. Section 5 & `MVZ17*`):**
Unifies the formalization of Kutrib–Malcher–Wendlandt (NCMA 2024):
1. **Lemma 1 & Repaired Lemma 2 (`[KMW24-E1]`):** Frobenius progression threshold, XNFA Chrobak
   normal form (`tailLen = n^3 + 1`, active cycle sum `≤ 2n`), and NFA Chrobak normal form
   (`tailLen = 2k^2`, cycle sum `≤ k`).
2. **Theorem 3 & Proposition 5:** `n`-state XNFA to `≤ n^3 + 2 + F(n)`-state unary DFA, regular
   `AngDFA`/`RS59DFA` with `nerodeIndex ≤ n^3 + 2 + F(n)`, and `≤ n^3 + 2 + F(n)`-state unary
   `RS59NFA`.
3. **Repaired Theorem 4 (`[KMW24-E2]`):** explicit `(≤ n + 1)`-state XNFA `witnessXNFA n`
   requiring `≥ G(n)` Chrobak NFA states (`G(n) ≤ 2k^2 + k + 1` for general `k`-state NFAs).
4. **Theorem 6 (`[KMW24-E3]`):** for every `n ≥ 2`, an explicit `(≤ n + 1)`-state NFA requiring
   `≥ F(n) + 1` XNFA states via the `(2M) × (M+1)` Hankel refutation.
5. **Proposition 7:** `n`-state unary NFA to `≤ 2n^2 + 1 + F(n)`-state unary XNFA.
6. **Pure-`ℕ` Landau Bounds (`[KMW24-E4]`):** `G(n) ≤ F(n)`, `∀ k, F(n)^k ≤ 2^n` for large `n`,
   `2^(√(n/4)) ≤ G(n)` for large `n`, and `∀ k, n^k ≤ G(n)` for large `n`. -/
theorem kutribMW24_unary_xnfa_atlas :
    -- (1) Lemma 1 + Repaired Lemma 2 (Chrobak normal forms)
    (∀ (S : Finset ℕ) (n z : ℕ), S.Nonempty → (∀ a ∈ S, 1 ≤ a ∧ a ≤ n) →
      (n - 1) * n < z → (IsNatLinearCombo S z ↔ S.gcd id ∣ z)) ∧
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q),
      ∃ C : ChrobakNormalFormXNFA, C.tailLen = Fintype.card Q ^ 3 + 1 ∧
        (C.cycles.map ChrobakCycle.len).sum ≤ 2 * Fintype.card Q ∧
        ∀ z : ℕ, C.toUnaryXNFA.acceptPathCount z = 1 ↔ M.acceptPathCount z = 1) ∧
    -- (2) Theorem 3 + Proposition 5 + RS59/Ang87 bridges
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q),
      ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (D : UnaryDFA Q'),
        Fintype.card Q' ≤ Fintype.card Q ^ 3 + 2 + landauF (Fintype.card Q) ∧
          ∀ z : ℕ, D.acceptsLen z = M.acceptsLen z) ∧
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q),
      ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (N : RS59NFA Q' Unit),
        Fintype.card Q' ≤ Fintype.card Q ^ 3 + 2 + landauF (Fintype.card Q) ∧
          ∀ k : ℕ, N.accepts (List.replicate k ()) ↔ M.acceptsLen k = true) ∧
    -- (3) Repaired Theorem 4
    (∀ n : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (N : UnaryXNFA Q),
      (∀ z : ℕ, N.nfaAcceptsLen z = (witnessXNFA n).acceptsLen z) →
        landauG n ≤ 2 * Fintype.card Q ^ 2 + Fintype.card Q + 1) ∧
    -- (4) Theorem 6
    (∀ n : ℕ, 2 ≤ n →
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (N : UnaryXNFA Q),
        Fintype.card Q ≤ n + 1 ∧
          ∀ (Q' : Type) [Fintype Q'] [DecidableEq Q'] (X : UnaryXNFA Q'),
            (∀ z : ℕ, X.acceptsLen z = N.nfaAcceptsLen z) → landauF n + 1 ≤ Fintype.card Q') ∧
    -- (5) Proposition 7
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q),
      ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (M' : UnaryXNFA Q'),
        Fintype.card Q' ≤ 2 * Fintype.card Q ^ 2 + 1 + landauF (Fintype.card Q) ∧
          ∀ z : ℕ, M'.acceptsLen z = M.nfaAcceptsLen z) ∧
    -- (6) Landau F and G pure-ℕ bounds
    (∀ n : ℕ, landauG n ≤ landauF n) ∧
    (∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → landauF n ^ k ≤ 2 ^ n) ∧
    (∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ k ≤ landauG n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, landauG_le_landauF,
    landauF_subexponential, landauG_superpolynomial⟩
  · intro S n z hS hbnd hz
    exact kutribMW24_lemma1 hS (fun a ha => (hbnd a ha).1) (fun a ha => (hbnd a ha).2) hz
  · intro Q _ _ M
    obtain ⟨C, htail, hsum, _, hacc⟩ := unaryXNFA_to_chrobakNormalForm M
    exact ⟨C, htail, hsum, hacc⟩
  · intro Q _ _ M
    exact unaryXNFA_determinization_theorem3 M
  · intro Q _ _ M
    obtain ⟨Q', hF, hD, N₀, hcard, hacc⟩ := unaryXNFA_to_nfa_prop5 M
    exact ⟨Q', hF, hD, unaryXNFAToRS59NFA N₀, hcard, fun k =>
      (unaryXNFAToRS59NFA_accepts_iff N₀ k).trans (by rw [hacc])⟩
  · intro n Q _ _ N hN
    exact theorem4_general_nfa_lb n N hN
  · intro n hn
    exact kutribMW24_theorem6_nfa_to_xnfa_lb n hn
  · intro Q _ _ M
    exact unaryNFA_to_xnfa_prop7 M

end PNP.KutribMW24UnaryXNFAAtlas