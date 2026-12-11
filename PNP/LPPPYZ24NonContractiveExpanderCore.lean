/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BMRS02BipartiteExpanderStorageCore

/-!
# Non-Contractive Bipartite Expanders & Hall Key-Assignment Core (`LPPPYZ24` §§2–3)

This module formalizes the bipartite expander definitions, probabilistic existence lemmas,
concrete refutation witnesses, and Hall-matching key assignment from Kasper Green Larsen,
Rasmus Pagh, Giuseppe Persiano, Toniann Pitassi, Kevin Yeo, and Or Zamir,
*"Optimal Non-Adaptive Cell Probe Dictionaries and Hashing"* (*ICALP 2024*, LIPIcs Vol. 297,
Art. 104, pp. 104:1–104:12, `https://doi.org/10.4230/LIPIcs.ICALP.2024.104`;
`https://arxiv.org/abs/2308.16042`; `ECCC` report `2020/003`):

1. **Bipartite Expanders & Non-Contractive Graphs (`Section 1`, Definitions 4–6):**
   - Bridges `BMRS02BipartiteExpanderStorageCore.BipartiteGraph u s t` and `nbrs G S` (`Γ(S)`).
   - Defines `(K, A)`-expanders (`IsKAExpander`), `(≤ Kmax, A)`-expanders (`IsLeKExpander`),
     `(≤ Kmax)`-non-contractive expanders (`IsNonContractive`, i.e., `A = 1`), and
     `(≤ n, 2)`-expanders (`IsLeKTwoExpander`), plus a direct bridge from `IsVertexExpander`.
2. **Sharp Rational Binomial & Geometric Bounds (`Section 2`):**
   - Proves `(m + 1) ^ m ≤ (11 / 4 : ℚ) * m ^ m` via `j! ≥ 2 * 3 ^ (j - 2)` for `j ≥ 2`, yielding
     `Nat.choose a r * r ^ r ≤ ((11 / 4 : ℚ) * a) ^ r` (`11 / 4 = 2.75 > e`), sharp enough to close
     both `Lemma 9` (`+ 5`) and repaired `Lemma 12` (`+ 8`) without external real-exponential bounds.
3. **Lemma 9 & Concrete Witness (`Section 3`):**
   - Proves `lpppyz24_lemma9_nonContractive_exists`: for all `1 ≤ n ≤ u`, `2 * n ≤ s`, and
     `t ≥ Nat.ceil (Real.logb 2 ((u : ℝ) / n) / Real.logb 2 ((s : ℝ) / n)) + 5`, there exists a
     `(≤ n)`-non-contractive bipartite graph `G : BipartiteGraph u s t`.
   - Exhibits the concrete computable `(u = 6, n = 2, s = 4, t = 2)` non-contractive expander
     `witnessGraph642` (`isNonContractive_witnessGraph642`).
4. **Repaired Lemma 12 & Counterexamples (`Section 4`):**
   - Mechanizes explicit refutation witnesses (`lemma12_s_eq_2n_refutation`,
     `lemma12_plus4_to_plus7_refutation`) demonstrating why the published `Lemma 12` hypothesis
     `s ≥ 2n` fails `(2n / s)^(t - 2) = 1` and why `+ 4`, `+ 6`, and `+ 7` fail the union bound
     once the missing `e^(2i)` factor from `binom(s, 2i)` is restored.
   - Proves `lpppyz24_lemma12_two_expander_exists` under the repaired hypothesis `4 * n ≤ s` and
     `t ≥ Nat.ceil (2 * Real.logb 2 ((u : ℝ) / n) / Real.logb 2 ((s : ℝ) / n)) + 8`.
5. **Hall's Marriage Theorem & Key Assignment (`Section 5`, Theorem 7):**
   - Packages `Finset.all_card_le_biUnion_card_iff_exists_injective` as `hall_marriage_iff` and
     derives `hall_nonContractive_matching` assigning distinct right cells to any `|X| ≤ n` keys.
-/

set_option autoImplicit false

namespace PNP.LPPPYZ24NonContractiveExpanderCore

open scoped BigOperators
open PNP.BMRS02BipartiteExpanderStorageCore

/-! ## Section 1: `(K, A)`-Expanders & `(≤ Kmax)`-Non-Contractive Expanders -/

section ExpanderDefs

/-- **Definition 5 (`(K, A)`-expander):** A `(u, s, t)`-bipartite graph `G` is a `(K, A)`-expander
if every left subset `S ⊆ Fin u` of cardinality `K` has neighborhood `|nbrs G S| ≥ A * K`. -/
def IsKAExpander {u s t : Nat} (G : BipartiteGraph u s t) (K : Nat) (A : ℚ) : Prop :=
  ∀ S : Finset (Fin u), S.card = K → A * (S.card : ℚ) ≤ ((nbrs G S).card : ℚ)

/-- **Definition 5 (`(≤ Kmax, A)`-expander):** Every left subset `S ⊆ Fin u` of cardinality at most
`Kmax` has neighborhood `|nbrs G S| ≥ A * |S|`. -/
def IsLeKExpander {u s t : Nat} (G : BipartiteGraph u s t) (Kmax : Nat) (A : ℚ) : Prop :=
  ∀ S : Finset (Fin u), S.card ≤ Kmax → A * (S.card : ℚ) ≤ ((nbrs G S).card : ℚ)

/-- Characterization of `(≤ Kmax, A)`-expanders as `(K, A)`-expanders for all `K ≤ Kmax`. -/
theorem isLeKExpander_iff_forall_le {u s t : Nat} (G : BipartiteGraph u s t) (Kmax : Nat) (A : ℚ) :
    IsLeKExpander G Kmax A ↔ ∀ K : Nat, K ≤ Kmax → IsKAExpander G K A := by
  constructor
  · intro h K hK S hS
    exact h S (hS ▸ hK)
  · intro h S hS
    exact h S.card hS S rfl

/-- **Definition 6 (`(≤ Kmax)`-non-contractive expander):** A `(≤ Kmax, 1)`-expander, i.e., every
left subset of size `≤ Kmax` satisfies `|nbrs G S| ≥ |S|`. -/
def IsNonContractive {u s t : Nat} (G : BipartiteGraph u s t) (Kmax : Nat) : Prop :=
  IsLeKExpander G Kmax 1

/-- Natural-number characterization of `(≤ Kmax)`-non-contractive expanders. -/
theorem isNonContractive_iff {u s t : Nat} (G : BipartiteGraph u s t) (Kmax : Nat) :
    IsNonContractive G Kmax ↔ ∀ S : Finset (Fin u), S.card ≤ Kmax → S.card ≤ (nbrs G S).card := by
  constructor
  · intro h S hS
    have hq := h S hS
    rw [one_mul] at hq
    exact_mod_cast hq
  · intro h S hS
    rw [one_mul]
    exact_mod_cast h S hS

/-- Abbreviation for `(≤ n, 2)`-expanders used in `n`-wise independent hashing (`Section 3`). -/
def IsLeKTwoExpander {u s t : Nat} (G : BipartiteGraph u s t) (n : Nat) : Prop :=
  IsLeKExpander G n 2

/-- Natural-number characterization of `(≤ n, 2)`-expanders. -/
theorem isLeKTwoExpander_iff {u s t : Nat} (G : BipartiteGraph u s t) (n : Nat) :
    IsLeKTwoExpander G n ↔
      ∀ S : Finset (Fin u), S.card ≤ n → 2 * S.card ≤ (nbrs G S).card := by
  constructor
  · intro h S hS
    have hq := h S hS
    exact_mod_cast hq
  · intro h S hS
    exact_mod_cast h S hS

/-- Every `(≤ n, 2)`-expander is in particular `(≤ n)`-non-contractive. -/
theorem isLeKTwoExpander_to_nonContractive {u s t n : Nat} {G : BipartiteGraph u s t}
    (h : IsLeKTwoExpander G n) : IsNonContractive G n := by
  rw [isNonContractive_iff]
  intro S hS
  have h2 := (isLeKTwoExpander_iff G n).mp h S hS
  omega

/-- Bridge from `BMRS02BipartiteExpanderStorageCore.IsVertexExpander` to `IsLeKExpander`. -/
theorem vertexExpander_to_isLeKExpander {u s t Kmax : Nat} {G : BipartiteGraph u s t} {α : ℚ}
    (hexp : IsVertexExpander G Kmax α) : IsLeKExpander G Kmax ((1 - α) * (t : ℚ)) := by
  intro S hS
  exact hexp S hS

end ExpanderDefs

/-! ## Section 2: Sharp Rational `(11 / 4)` Binomial Bound & Geometric Sums -/

section RationalBinomialBounds

private theorem factorial_ge_two_mul_three_pow (j : Nat) (hj : 2 ≤ j) :
    2 * 3 ^ (j - 2) ≤ j.factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero => decide
  | succ k ih =>
      have hk : 2 ≤ k + 2 := by omega
      have ih' := ih hk
      have hsub1 : k + 1 + 2 - 2 = k + 1 := by omega
      have hsub2 : k + 2 - 2 = k := by omega
      rw [hsub1, Nat.pow_succ]
      rw [hsub2] at ih'
      have hfac : (k + 1 + 2).factorial = (k + 3) * (k + 2).factorial :=
        Nat.factorial_succ (k + 2)
      rw [hfac]
      calc
        2 * (3 ^ k * 3) = 3 * (2 * 3 ^ k) := by ring
        _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul (by omega) ih'

private theorem succ_pow_le_quarter_eleven_mul_pow (m : Nat) :
    ((m + 1 : Nat) ^ m : ℚ) ≤ (11 / 4 : ℚ) * (m ^ m : ℚ) := by
  cases m with
  | zero => norm_num
  | succ m' =>
      let m := m' + 1
      change ((m + 1 : Nat) ^ m : ℚ) ≤ (11 / 4 : ℚ) * (m ^ m : ℚ)
      have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
      have hbinNat : (m + 1) ^ m = ∑ j ∈ Finset.range (m + 1), Nat.choose m j * m ^ (m - j) := by
        have h := add_pow 1 m m
        rw [Nat.add_comm] at h
        simpa [one_pow, one_mul, mul_comm] using h
      have hbinq : ((m + 1 : Nat) ^ m : ℚ) =
          ∑ j ∈ Finset.range (m + 1), ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ) := by
        exact_mod_cast hbinNat
      have hbound_each : ∀ j ∈ Finset.range (m + 1),
          ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ) ≤
            (m ^ m : ℚ) * (if j ≤ 1 then (1 : ℚ) else (1 : ℚ) / (2 * (3 ^ (j - 2) : ℚ))) := by
        intro j hj
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hj1 : j ≤ 1
        · simp only [hj1, ↓reduceIte, mul_one]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with rfl | rfl
          · simp
          · have hsub : m - 1 + 1 = m := by omega
            simp [Nat.choose_one_right, ← pow_succ', hsub]
        · simp only [hj1, ↓reduceIte]
          have hj2 : 2 ≤ j := by omega
          have hfac_le := factorial_ge_two_mul_three_pow j hj2
          have hdesc : Nat.choose m j * j.factorial ≤ m ^ j := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow m j
          have hnat : Nat.choose m j * m ^ (m - j) * (2 * 3 ^ (j - 2)) ≤ m ^ m := by
            calc
              Nat.choose m j * m ^ (m - j) * (2 * 3 ^ (j - 2))
                ≤ Nat.choose m j * m ^ (m - j) * j.factorial :=
                    Nat.mul_le_mul_left _ hfac_le
              _ = (Nat.choose m j * j.factorial) * m ^ (m - j) := by ring
              _ ≤ m ^ j * m ^ (m - j) := Nat.mul_le_mul_right _ hdesc
              _ = m ^ (j + (m - j)) := (Nat.pow_add m j (m - j)).symm
              _ = m ^ m := by rw [Nat.add_sub_of_le hjle]
          have hqnat : ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ) * (2 * (3 ^ (j - 2) : ℚ)) ≤
              ((m : ℚ) ^ m) := by
            push_cast [Nat.cast_mul, Nat.cast_pow]
            exact_mod_cast hnat
          have hden_pos : (0 : ℚ) < 2 * (3 ^ (j - 2) : ℚ) := by positivity
          calc
            ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ)
              ≤ (m ^ m : ℚ) / (2 * (3 ^ (j - 2) : ℚ)) := (le_div_iff₀ hden_pos).mpr hqnat
            _ = (m ^ m : ℚ) * ((1 : ℚ) / (2 * (3 ^ (j - 2) : ℚ))) := by ring
      have hgeom : ∀ t : Nat,
          ∑ j ∈ Finset.range (t + 1),
            (if j ≤ 1 then (1 : ℚ) else (1 : ℚ) / (2 * (3 ^ (j - 2) : ℚ))) ≤ 11 / 4 := by
        intro t
        cases t with
        | zero => norm_num
        | succ t' =>
            have hsub : ∀ r : Nat,
                ∑ j ∈ Finset.range r, (1 : ℚ) / (2 * (3 ^ j : ℚ)) =
                  3 / 4 - (3 : ℚ) / (4 * (3 ^ r : ℚ)) := by
              intro r
              induction r with
              | zero => norm_num
              | succ r' ih =>
                  rw [Finset.sum_range_succ, ih]
                  have hpow : (3 ^ (r' + 1) : ℚ) = 3 * (3 ^ r' : ℚ) := by rw [pow_succ]; ring
                  rw [hpow]
                  have hpos : (0 : ℚ) < (3 ^ r' : ℚ) := by positivity
                  field_simp
                  ring
            have htail : ∑ x ∈ Finset.range t',
                (if x + 2 ≤ 1 then (1 : ℚ) else 1 / (2 * 3 ^ (x + 2 - 2))) =
                ∑ x ∈ Finset.range t', (1 : ℚ) / (2 * (3 ^ x : ℚ)) := by
              refine Finset.sum_congr rfl ?_
              intro x _
              have hnot : ¬ (x + 2 ≤ 1) := by omega
              simp only [hnot, ↓reduceIte]
              have hsub2 : x + 2 - 2 = x := by omega
              rw [hsub2]
            have hsplit0 :
                ∑ j ∈ Finset.range (t' + 2),
                  (if j ≤ 1 then (1 : ℚ) else 1 / (2 * 3 ^ (j - 2))) =
                1 + 1 + ∑ x ∈ Finset.range t', (1 : ℚ) / (2 * (3 ^ x : ℚ)) := by
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              simp only [Nat.zero_le, ↓reduceIte, le_refl]
              rw [← htail]
              ring_nf
            rw [hsplit0, hsub t']
            have hpos : (0 : ℚ) ≤ (3 : ℚ) / (4 * (3 ^ t' : ℚ)) := by positivity
            linarith
      calc
        ((m + 1 : Nat) ^ m : ℚ)
          = ∑ j ∈ Finset.range (m + 1), ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ) := hbinq
        _ ≤ ∑ j ∈ Finset.range (m + 1),
              (m ^ m : ℚ) * (if j ≤ 1 then (1 : ℚ) else (1 : ℚ) / (2 * (3 ^ (j - 2) : ℚ))) :=
            Finset.sum_le_sum hbound_each
        _ = (m ^ m : ℚ) * ∑ j ∈ Finset.range (m + 1),
              (if j ≤ 1 then (1 : ℚ) else (1 : ℚ) / (2 * (3 ^ (j - 2) : ℚ))) := by
            rw [← Finset.mul_sum]
        _ ≤ (m ^ m : ℚ) * (11 / 4 : ℚ) :=
            mul_le_mul_of_nonneg_left (hgeom m) (pow_nonneg (le_of_lt hm_pos) m)
        _ = (11 / 4 : ℚ) * (m ^ m : ℚ) := by ring

/-- Sharp rational factorial lower bound `(r ^ r : ℚ) ≤ (11 / 4) ^ r * r!`. -/
theorem pow_le_quarter_eleven_pow_mul_factorial (r : Nat) :
    (r ^ r : ℚ) ≤ (11 / 4 : ℚ) ^ r * (r.factorial : ℚ) := by
  induction r with
  | zero => norm_num
  | succ k ih =>
      have hsucc := succ_pow_le_quarter_eleven_mul_pow k
      have hk1_nonneg : (0 : ℚ) ≤ (k + 1 : ℚ) := by positivity
      have h11_nonneg : (0 : ℚ) ≤ (11 / 4 : ℚ) := by norm_num
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      calc
        ((k : ℚ) + 1) ^ k * ((k : ℚ) + 1)
          ≤ ((11 / 4 : ℚ) * (k : ℚ) ^ k) * ((k : ℚ) + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ hk1_nonneg
              exact_mod_cast hsucc
        _ ≤ ((11 / 4 : ℚ) * ((11 / 4 : ℚ) ^ k * (k.factorial : ℚ))) * ((k : ℚ) + 1) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih h11_nonneg) hk1_nonneg
        _ = (11 / 4 : ℚ) ^ (k + 1) * (((k : ℚ) + 1) * (k.factorial : ℚ)) := by
              rw [pow_succ]; ring

/-- Sharp rational binomial upper bound `Nat.choose a r * r ^ r ≤ ((11 / 4 : ℚ) * a) ^ r`. -/
theorem choose_mul_pow_le_quarter_eleven_pow (a r : Nat) :
    ((Nat.choose a r * r ^ r : Nat) : ℚ) ≤ ((11 / 4 : ℚ) * (a : ℚ)) ^ r := by
  have h1 : ((Nat.choose a r * r.factorial : Nat) : ℚ) ≤ (a : ℚ) ^ r := by
    have hnat : Nat.choose a r * r.factorial ≤ a ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow a r
    exact_mod_cast hnat
  push_cast at h1
  have hch_nonneg : (0 : ℚ) ≤ (Nat.choose a r : ℚ) := by positivity
  have hc_nonneg : (0 : ℚ) ≤ (11 / 4 : ℚ) ^ r := by positivity
  push_cast
  calc
    (Nat.choose a r : ℚ) * (r : ℚ) ^ r
      ≤ (Nat.choose a r : ℚ) * ((11 / 4 : ℚ) ^ r * (r.factorial : ℚ)) :=
        mul_le_mul_of_nonneg_left (pow_le_quarter_eleven_pow_mul_factorial r) hch_nonneg
    _ = (11 / 4 : ℚ) ^ r * ((Nat.choose a r : ℚ) * (r.factorial : ℚ)) := by ring
    _ ≤ (11 / 4 : ℚ) ^ r * (a : ℚ) ^ r := mul_le_mul_of_nonneg_left h1 hc_nonneg
    _ = ((11 / 4 : ℚ) * (a : ℚ)) ^ r := by rw [mul_pow]

/-- Any finite geometric sum `∑_{i=1}^n q^i` with `0 ≤ q < 1 / 2` is strictly less than `1`. -/
theorem geom_sum_Icc_one_lt_one {q : ℚ} (hq0 : 0 ≤ q) (hq : q < 1 / 2) (n : Nat) :
    ∑ i ∈ Finset.Icc 1 n, q ^ i < 1 := by
  have hhalf : ∀ m : Nat, ∑ i ∈ Finset.Icc 1 m, (1 / 2 : ℚ) ^ i = 1 - (1 / 2 : ℚ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by
          simp only [Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert hnot, ih, pow_succ]
        ring
  have hle : ∑ i ∈ Finset.Icc 1 n, q ^ i ≤ ∑ i ∈ Finset.Icc 1 n, (1 / 2 : ℚ) ^ i := by
    refine Finset.sum_le_sum ?_
    intro i _
    exact pow_le_pow_left₀ hq0 (le_of_lt hq) i
  rw [hhalf n] at hle
  have hpow_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ n := by positivity
  linarith

end RationalBinomialBounds

/-! ## Section 3: Probabilistic Existence (`Lemma 9`) & Concrete `(6, 4, 2)` Witness -/

section Lemma9AndWitness

private theorem card_bipartite_nbrs_subset_eq (u s t : Nat) (S : Finset (Fin u))
    (T : Finset (Fin s)) :
    ((Finset.univ : Finset (BipartiteGraph u s t)).filter (fun G => nbrs G S ⊆ T)).card =
      T.card ^ (S.card * t) * s ^ ((u - S.card) * t) := by
  classical
  let allowed : Fin u → Finset (Fin t → Fin s) := fun x =>
    if x ∈ S then Finset.univ.filter (fun f => ∀ j : Fin t, f j ∈ T) else Finset.univ
  have hfilt_eq :
      (Finset.univ : Finset (BipartiteGraph u s t)).filter (fun G => nbrs G S ⊆ T) =
        Fintype.piFinset allowed := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    constructor
    · intro hG x
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        exact hG (mem_nbrs_of_mem G hx j)
      · simp [hx]
    · intro hG v hv
      rcases Finset.mem_biUnion.mp hv with ⟨x, hx, hvx⟩
      rcases Finset.mem_image.mp hvx with ⟨j, _, rfl⟩
      have hxG := hG x
      simp only [hx, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hxG
      exact hxG j
  have hrow_card :
      (Finset.univ.filter (fun f : Fin t → Fin s => ∀ j : Fin t, f j ∈ T)).card = T.card ^ t := by
    have hpi :
        Finset.univ.filter (fun f : Fin t → Fin s => ∀ j : Fin t, f j ∈ T) =
          Fintype.piFinset (fun _ : Fin t => T) := by
      ext f
      simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    simp
  rw [hfilt_eq, Fintype.card_piFinset]
  have hsplit : (Finset.univ : Finset (Fin u)) = S ∪ (Finset.univ \ S) := by
    ext x
    simp
  have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
  calc
    ∏ x : Fin u, (allowed x).card
      = (∏ x ∈ S, (allowed x).card) * (∏ x ∈ Finset.univ \ S, (allowed x).card) := by
          conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    _ = (∏ _x ∈ S, T.card ^ t) * (∏ _x ∈ Finset.univ \ S, s ^ t) := by
          congr 1
          · refine Finset.prod_congr rfl ?_
            intro x hx
            simp [allowed, hx, hrow_card]
          · refine Finset.prod_congr rfl ?_
            intro x hx
            have hnx : x ∉ S := (Finset.mem_sdiff.mp hx).2
            simp [allowed, hnx]
    _ = (T.card ^ t) ^ S.card * (s ^ t) ^ (Finset.univ \ S).card := by
          simp
    _ = T.card ^ (S.card * t) * s ^ ((u - S.card) * t) := by
          have hsub : (Finset.univ \ S).card = u - S.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
          rw [hsub, ← Nat.pow_mul, ← Nat.pow_mul, mul_comm t S.card, mul_comm t (u - S.card)]

private theorem exists_bipartite_all_subsets_ge {u s t n k : Nat}
    (hn : 1 ≤ n) (hnu : n ≤ u) (hk : 1 ≤ k) (hks : k * n ≤ s) {q : ℚ}
    (hq0 : 0 ≤ q) (hq : q < 1 / 2)
    (hstep : ∀ i ∈ Finset.Icc 1 n,
      ((Nat.choose u i * Nat.choose s (k * i) * (k * i) ^ (i * t) : Nat) : ℚ) ≤
        q ^ i * (s ^ (i * t) : ℚ)) :
    ∃ G : BipartiteGraph u s t, IsLeKExpander G n (k : ℚ) := by
  classical
  have hs_pos : 0 < s := by
    have h1 : 1 ≤ k * n := Nat.mul_le_mul hk hn
    omega
  let badSets : Finset (Finset (Fin u)) :=
    (Finset.univ : Finset (Finset (Fin u))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ n)
  let badAll : Finset (BipartiteGraph u s t) :=
    badSets.biUnion (fun S =>
      (Finset.univ : Finset (BipartiteGraph u s t)).filter (fun G => (nbrs G S).card < k * S.card))
  have hbad_sub :
      badAll ⊆
        (Finset.Icc 1 n).biUnion (fun i =>
          (Finset.powersetCard i (Finset.univ : Finset (Fin u))).biUnion (fun S =>
            (Finset.powersetCard (k * i) (Finset.univ : Finset (Fin s))).biUnion (fun T =>
              (Finset.univ : Finset (BipartiteGraph u s t)).filter (fun G => nbrs G S ⊆ T)))) := by
    intro G hG
    rcases Finset.mem_biUnion.mp hG with ⟨S, hS, hGS⟩
    have hScard := (Finset.mem_filter.mp hS).2
    have hlt := (Finset.mem_filter.mp hGS).2
    have hki_le_s : k * S.card ≤ s := le_trans (Nat.mul_le_mul_left k hScard.2) hks
    have hdiff_le : k * S.card - (nbrs G S).card ≤
        ((Finset.univ : Finset (Fin s)) \ nbrs G S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      have hnb_le : (nbrs G S).card ≤ s := by
        calc
          (nbrs G S).card ≤ (Finset.univ : Finset (Fin s)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = s := by simp
      omega
    rcases Finset.exists_subset_card_eq hdiff_le with ⟨F, hFsub, hFcard⟩
    let T : Finset (Fin s) := nbrs G S ∪ F
    have hdisj : Disjoint (nbrs G S) F := by
      rw [Finset.disjoint_right]
      intro v hvF hvN
      exact (Finset.mem_sdiff.mp (hFsub hvF)).2 hvN
    have hTcard : T.card = k * S.card := by
      rw [Finset.card_union_of_disjoint hdisj, hFcard]
      omega
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr hScard, ?_⟩
    refine Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr
      ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ G, Finset.subset_union_left⟩
  have hbad_card : (badAll.card : ℚ) < (s ^ (u * t) : ℚ) := by
    have hsum1 : (badAll.card : ℚ) ≤
        ∑ i ∈ Finset.Icc 1 n,
          ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
            ∑ T ∈ Finset.powersetCard (k * i) (Finset.univ : Finset (Fin s)),
              (((Finset.univ : Finset (BipartiteGraph u s t)).filter
                (fun G => nbrs G S ⊆ T)).card : ℚ) := by
      have hnat : badAll.card ≤
          ∑ i ∈ Finset.Icc 1 n,
            ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
              ∑ T ∈ Finset.powersetCard (k * i) (Finset.univ : Finset (Fin s)),
                ((Finset.univ : Finset (BipartiteGraph u s t)).filter
                  (fun G => nbrs G S ⊆ T)).card := by
        calc
          badAll.card
            ≤ ((Finset.Icc 1 n).biUnion (fun i =>
                (Finset.powersetCard i (Finset.univ : Finset (Fin u))).biUnion (fun S =>
                  (Finset.powersetCard (k * i) (Finset.univ : Finset (Fin s))).biUnion (fun T =>
                    (Finset.univ : Finset (BipartiteGraph u s t)).filter
                      (fun G => nbrs G S ⊆ T))))).card :=
              Finset.card_le_card hbad_sub
          _ ≤ ∑ i ∈ Finset.Icc 1 n,
                ((Finset.powersetCard i (Finset.univ : Finset (Fin u))).biUnion (fun S =>
                  (Finset.powersetCard (k * i) (Finset.univ : Finset (Fin s))).biUnion (fun T =>
                    (Finset.univ : Finset (BipartiteGraph u s t)).filter
                      (fun G => nbrs G S ⊆ T)))).card := Finset.card_biUnion_le
          _ ≤ _ := by
              refine Finset.sum_le_sum ?_
              intro i _
              calc
                _ ≤ ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
                      ((Finset.powersetCard (k * i) (Finset.univ : Finset (Fin s))).biUnion
                        (fun T => (Finset.univ : Finset (BipartiteGraph u s t)).filter
                          (fun G => nbrs G S ⊆ T))).card := Finset.card_biUnion_le
                _ ≤ _ := Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      exact_mod_cast hnat
    have hsum2 :
        (∑ i ∈ Finset.Icc 1 n,
          ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
            ∑ T ∈ Finset.powersetCard (k * i) (Finset.univ : Finset (Fin s)),
              (((Finset.univ : Finset (BipartiteGraph u s t)).filter
                (fun G => nbrs G S ⊆ T)).card : ℚ)) =
        ∑ i ∈ Finset.Icc 1 n,
          ((Nat.choose u i * Nat.choose s (k * i) * (k * i) ^ (i * t) *
            s ^ ((u - i) * t) : Nat) : ℚ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hinner :
          ∀ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
            (∑ T ∈ Finset.powersetCard (k * i) (Finset.univ : Finset (Fin s)),
              (((Finset.univ : Finset (BipartiteGraph u s t)).filter
                (fun G => nbrs G S ⊆ T)).card : ℚ)) =
            ((Nat.choose s (k * i) * ((k * i) ^ (i * t) * s ^ ((u - i) * t)) : Nat) : ℚ) := by
        intro S hS
        have hScard : S.card = i := (Finset.mem_powersetCard.mp hS).2
        have hterm :
            ∀ T ∈ Finset.powersetCard (k * i) (Finset.univ : Finset (Fin s)),
              (((Finset.univ : Finset (BipartiteGraph u s t)).filter
                (fun G => nbrs G S ⊆ T)).card : ℚ) =
              (((k * i) ^ (i * t) * s ^ ((u - i) * t) : Nat) : ℚ) := by
          intro T hT
          have hTcard : T.card = k * i := (Finset.mem_powersetCard.mp hT).2
          rw [card_bipartite_nbrs_subset_eq u s t S T, hScard, hTcard]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    have hs_ut_pos : (0 : ℚ) < (s ^ (u * t) : ℚ) := by positivity
    have hsum3 :
        ∑ i ∈ Finset.Icc 1 n,
          ((Nat.choose u i * Nat.choose s (k * i) * (k * i) ^ (i * t) *
            s ^ ((u - i) * t) : Nat) : ℚ) ≤
        (s ^ (u * t) : ℚ) * ∑ i ∈ Finset.Icc 1 n, q ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro i hi
      have hiu : i ≤ u := le_trans (Finset.mem_Icc.mp hi).2 hnu
      have hpow_eq : (s ^ (u * t) : ℚ) = (s ^ (i * t) : ℚ) * (s ^ ((u - i) * t) : ℚ) := by
        have hnat : u * t = i * t + (u - i) * t := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hiu]
        rw [hnat, pow_add]
      have hst : (0 : ℚ) ≤ (s ^ ((u - i) * t) : ℚ) := by positivity
      have hstep_i := hstep i hi
      calc
        ((Nat.choose u i * Nat.choose s (k * i) * (k * i) ^ (i * t) *
            s ^ ((u - i) * t) : Nat) : ℚ)
          = ((Nat.choose u i * Nat.choose s (k * i) * (k * i) ^ (i * t) : Nat) : ℚ) *
              (s ^ ((u - i) * t) : ℚ) := by push_cast; ring
        _ ≤ (q ^ i * (s ^ (i * t) : ℚ)) * (s ^ ((u - i) * t) : ℚ) :=
            mul_le_mul_of_nonneg_right hstep_i hst
        _ = (s ^ (i * t) : ℚ) * (s ^ ((u - i) * t) : ℚ) * q ^ i := by ring
        _ = (s ^ (u * t) : ℚ) * q ^ i := by rw [← hpow_eq]
    have hgeom := geom_sum_Icc_one_lt_one hq0 hq n
    calc
      (badAll.card : ℚ)
        ≤ (s ^ (u * t) : ℚ) * ∑ i ∈ Finset.Icc 1 n, q ^ i := le_trans hsum1 (hsum2 ▸ hsum3)
      _ < (s ^ (u * t) : ℚ) * 1 := mul_lt_mul_of_pos_left hgeom hs_ut_pos
      _ = (s ^ (u * t) : ℚ) := mul_one _
  have huniv_card : ((Finset.univ : Finset (BipartiteGraph u s t)).card : ℚ) = (s ^ (u * t) : ℚ) := by
    have hnat : (Finset.univ : Finset (BipartiteGraph u s t)).card = s ^ (u * t) := by
      simp [Finset.card_univ, Fintype.card_pi, ← Nat.pow_mul, mul_comm t u]
    exact_mod_cast hnat
  have hlt_nat : badAll.card < (Finset.univ : Finset (BipartiteGraph u s t)).card := by
    exact_mod_cast (huniv_card ▸ hbad_card)
  have hdiff_ne : ((Finset.univ : Finset (BipartiteGraph u s t)) \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub_u : (Finset.univ : Finset (BipartiteGraph u s t)) ⊆ badAll :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub_u
    omega
  rcases hdiff_ne with ⟨G, hG⟩
  have hGnbad : G ∉ badAll := (Finset.mem_sdiff.mp hG).2
  refine ⟨G, ?_⟩
  intro S hS
  by_cases hS0 : S.card = 0
  · simp [hS0]
  · have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
    have hge : k * S.card ≤ (nbrs G S).card := by
      by_contra hlt
      push Not at hlt
      apply hGnbad
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, ⟨hS1, hS⟩⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ G, hlt⟩
    exact_mod_cast hge

private theorem log_ratio_rpow_ge {u s n : Nat} (hn : 1 ≤ n) (hnu : n ≤ u) (hsn : 2 * n ≤ s) :
    let L := Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))
    0 ≤ L ∧ ((u : ℝ) / (n : ℝ)) = ((s : ℝ) / (n : ℝ)) ^ L := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn2 : (2 : ℝ) ≤ (s : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    exact_mod_cast hsn
  have hun1 : (1 : ℝ) ≤ (u : ℝ) / (n : ℝ) := by
    rw [one_le_div hn_pos]
    exact_mod_cast hnu
  have hsn_pos : (0 : ℝ) < (s : ℝ) / (n : ℝ) := by linarith
  have hun_pos : (0 : ℝ) < (u : ℝ) / (n : ℝ) := by linarith
  have hlog_sn_pos : 0 < Real.logb 2 ((s : ℝ) / (n : ℝ)) := by
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have hmono : Real.logb 2 2 ≤ Real.logb 2 ((s : ℝ) / (n : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hsn2
    linarith
  have hlog_un_nonneg : 0 ≤ Real.logb 2 ((u : ℝ) / (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) hun1
  refine ⟨div_nonneg hlog_un_nonneg (le_of_lt hlog_sn_pos), ?_⟩
  have hbase : (2 : ℝ) ^ Real.logb 2 ((s : ℝ) / (n : ℝ)) = (s : ℝ) / (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hsn_pos
  have htarget : (2 : ℝ) ^ Real.logb 2 ((u : ℝ) / (n : ℝ)) = (u : ℝ) / (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hun_pos
  calc
    ((u : ℝ) / (n : ℝ))
      = (2 : ℝ) ^ Real.logb 2 ((u : ℝ) / (n : ℝ)) := htarget.symm
    _ = (2 : ℝ) ^ (Real.logb 2 ((s : ℝ) / (n : ℝ)) *
          (Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ)))) := by
        rw [mul_div_cancel₀ _ (ne_of_gt hlog_sn_pos)]
    _ = ((2 : ℝ) ^ Real.logb 2 ((s : ℝ) / (n : ℝ))) ^
          (Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))) := by
        rw [Real.rpow_mul (by norm_num)]
    _ = ((s : ℝ) / (n : ℝ)) ^
          (Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))) := by
        rw [hbase]

/-- **LPPPYZ24 Lemma 9 (Existence of `(≤ n)`-Non-Contractive Expander):**
For every `1 ≤ n ≤ u`, `2 * n ≤ s`, and integer degree
`t ≥ ⌈log₂(u / n) / log₂(s / n)⌉ + 5`, there exists a `(≤ n)`-non-contractive
`(u, s, t)`-bipartite graph `G : BipartiteGraph u s t`. -/
theorem lpppyz24_lemma9_nonContractive_exists {u s n t : Nat}
    (hn : 1 ≤ n) (hnu : n ≤ u) (hsn : 2 * n ≤ s)
    (ht : Nat.ceil (Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))) + 5 ≤ t) :
    ∃ G : BipartiteGraph u s t, IsNonContractive G n := by
  have ht5 : 5 ≤ t := by omega
  have hlog := log_ratio_rpow_ge hn hnu hsn
  let L : ℝ := Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))
  have hL0 : 0 ≤ L := hlog.1
  have hrpow : ((u : ℝ) / (n : ℝ)) = ((s : ℝ) / (n : ℝ)) ^ L := hlog.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn2 : (2 : ℝ) ≤ (s : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]; exact_mod_cast hsn
  have hsn1 : (1 : ℝ) ≤ (s : ℝ) / (n : ℝ) := by linarith
  have hsn_pos : (0 : ℝ) < (s : ℝ) / (n : ℝ) := by linarith
  have hceil_le : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
  have ht_real : L + 4 ≤ ((t - 1 : Nat) : ℝ) := by
    change Nat.ceil L + 5 ≤ t at ht
    have h1 : Nat.ceil L + 4 ≤ t - 1 := by omega
    have h2 : (Nat.ceil L : ℝ) + 4 ≤ ((t - 1 : Nat) : ℝ) := by exact_mod_cast h1
    linarith
  have hrpow_t : 16 * ((u : ℝ) / (n : ℝ)) ≤ ((s : ℝ) / (n : ℝ)) ^ (t - 1) := by
    calc
      16 * ((u : ℝ) / (n : ℝ))
        = (2 : ℝ) ^ (4 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ L := by rw [← hrpow]; norm_num
      _ ≤ ((s : ℝ) / (n : ℝ)) ^ (4 : ℝ) * ((s : ℝ) / (n : ℝ)) ^ L :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hsn2 (by norm_num))
            (Real.rpow_nonneg (le_of_lt hsn_pos) L)
      _ = ((s : ℝ) / (n : ℝ)) ^ (L + 4) := by
          rw [← Real.rpow_add hsn_pos]; ring_nf
      _ ≤ ((s : ℝ) / (n : ℝ)) ^ ((t - 1 : Nat) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hsn1 ht_real
      _ = ((s : ℝ) / (n : ℝ)) ^ (t - 1) := Real.rpow_natCast _ _
  have hnat_bound : 16 * u * n ^ (t - 2) ≤ s ^ (t - 1) := by
    have hr : 16 * (u : ℝ) * (n : ℝ) ^ (t - 2) ≤ (s : ℝ) ^ (t - 1) := by
      have hnt1 : (0 : ℝ) < (n : ℝ) ^ (t - 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hrpow_t (le_of_lt hnt1)
      rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hnt1)] at hmul
      have hpow_n : (n : ℝ) ^ (t - 1) = (n : ℝ) * (n : ℝ) ^ (t - 2) := by
        have ht1 : t - 1 = (t - 2) + 1 := by omega
        rw [ht1, pow_succ']
      rw [hpow_n] at hmul
      have hcancel : 16 * ((u : ℝ) / (n : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (t - 2)) =
          16 * (u : ℝ) * (n : ℝ) ^ (t - 2) := by
        field_simp [ne_of_gt hn_pos]
      linarith
    exact_mod_cast hr
  have hq_bound : (16 * u * n ^ (t - 2) : ℚ) ≤ (s ^ (t - 1) : ℚ) := by exact_mod_cast hnat_bound
  have h1n_le_s : 1 * n ≤ s := by omega
  refine exists_bipartite_all_subsets_ge hn hnu (by decide) h1n_le_s (q := 121 / 256)
    (by norm_num) (by norm_num) ?_
  intro i hi
  have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hcu := choose_mul_pow_le_quarter_eleven_pow u i
  have hcs := choose_mul_pow_le_quarter_eleven_pow s i
  have hit : i * t = i + i + i * (t - 2) := by
    have : t = 1 + 1 + (t - 2) := by omega
    conv_lhs => rw [this]
    ring
  have hin_pow : (i : ℚ) ^ (t - 2) ≤ (n : ℚ) ^ (t - 2) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi_le) (t - 2)
  have hbase_i : (11 / 4 : ℚ) * (u : ℚ) * ((11 / 4 : ℚ) * (s : ℚ)) * (i : ℚ) ^ (t - 2) ≤
      (121 / 256 : ℚ) * (s : ℚ) ^ t := by
    have ht_eq : (s : ℚ) ^ t = (s : ℚ) * (s : ℚ) ^ (t - 1) := by
      have : t = (t - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [ht_eq]
    have hs_nonneg : (0 : ℚ) ≤ (s : ℚ) := by positivity
    have h1 : (11 / 4 : ℚ) ^ 2 * (u : ℚ) * (i : ℚ) ^ (t - 2) ≤ (121 / 256 : ℚ) * (s : ℚ) ^ (t - 1) := by
      calc
        (11 / 4 : ℚ) ^ 2 * (u : ℚ) * (i : ℚ) ^ (t - 2)
          ≤ (11 / 4 : ℚ) ^ 2 * (u : ℚ) * (n : ℚ) ^ (t - 2) :=
            mul_le_mul_of_nonneg_left hin_pow (by positivity)
        _ = (121 / 256 : ℚ) * (16 * (u : ℚ) * (n : ℚ) ^ (t - 2)) := by ring
        _ ≤ (121 / 256 : ℚ) * (s : ℚ) ^ (t - 1) :=
            mul_le_mul_of_nonneg_left hq_bound (by norm_num)
    calc
      (11 / 4 : ℚ) * (u : ℚ) * ((11 / 4 : ℚ) * (s : ℚ)) * (i : ℚ) ^ (t - 2)
        = (s : ℚ) * ((11 / 4 : ℚ) ^ 2 * (u : ℚ) * (i : ℚ) ^ (t - 2)) := by ring
      _ ≤ (s : ℚ) * ((121 / 256 : ℚ) * (s : ℚ) ^ (t - 1)) :=
          mul_le_mul_of_nonneg_left h1 hs_nonneg
      _ = (121 / 256 : ℚ) * ((s : ℚ) * (s : ℚ) ^ (t - 1)) := by ring
  have hpow_i : ((11 / 4 : ℚ) * (u : ℚ) * ((11 / 4 : ℚ) * (s : ℚ)) * (i : ℚ) ^ (t - 2)) ^ i ≤
      ((121 / 256 : ℚ) * (s : ℚ) ^ t) ^ i :=
    pow_le_pow_left₀ (by positivity) hbase_i i
  push_cast
  simp only [one_mul]
  have hid : ((Nat.choose u i : ℚ) * (Nat.choose s i : ℚ) * (i : ℚ) ^ (i * t)) =
      ((Nat.choose u i : ℚ) * (i : ℚ) ^ i) * ((Nat.choose s i : ℚ) * (i : ℚ) ^ i) *
        ((i : ℚ) ^ (t - 2)) ^ i := by
    rw [hit, pow_add, pow_add, ← pow_mul, mul_comm (t - 2) i]
    ring
  rw [hid]
  calc
    ((Nat.choose u i : ℚ) * (i : ℚ) ^ i) * ((Nat.choose s i : ℚ) * (i : ℚ) ^ i) *
        ((i : ℚ) ^ (t - 2)) ^ i
      ≤ ((11 / 4 : ℚ) * (u : ℚ)) ^ i * ((11 / 4 : ℚ) * (s : ℚ)) ^ i * ((i : ℚ) ^ (t - 2)) ^ i := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast at hcu hcs
        exact mul_le_mul hcu hcs (by positivity) (by positivity)
    _ = ((11 / 4 : ℚ) * (u : ℚ) * ((11 / 4 : ℚ) * (s : ℚ)) * (i : ℚ) ^ (t - 2)) ^ i := by
        rw [← mul_pow, ← mul_pow]
    _ ≤ ((121 / 256 : ℚ) * (s : ℚ) ^ t) ^ i := hpow_i
    _ = (121 / 256 : ℚ) ^ i * (s : ℚ) ^ (i * t) := by rw [mul_pow, ← pow_mul, mul_comm t i]

/-- Concrete computable `(u = 6, n = 2, s = 4, t = 2)` bipartite graph mapping each `x ∈ Fin 6`
to a distinct `2`-element subset of `Fin 4`. -/
def witnessGraph642 : BipartiteGraph 6 4 2
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩, ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨5, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩

/-- Kernel-decidable proof that `witnessGraph642` is `(≤ 2)`-non-contractive. -/
theorem isNonContractive_witnessGraph642 : IsNonContractive witnessGraph642 2 := by
  rw [isNonContractive_iff]
  have hdec : ∀ S : Finset (Fin 6), S.card ≤ 2 → S.card ≤ (nbrs witnessGraph642 S).card := by
    decide
  exact hdec

end Lemma9AndWitness

/-! ## Section 4: Repaired `Lemma 12` (`s ≥ 4n`, `+ 8`) & Explicit Refutations -/

section RepairedLemma12

/-- **Refutation of `s ≥ 2n` in Published `Lemma 12`:**
When `s = 2 * n` (`n ≥ 1`, `u ≥ n`, `t ≥ 2`), the union-bound factor `(2n / s)^(t - 2)` equals `1`,
so both `e * (u/n) * (2n/s)^(t - 2)` and the restored `e^3 * (u/n) * (2n/s)^(t - 2)` strictly
exceed `1`, falsifying the published `Lemma 12` union bound for all `t ≥ 2`. -/
theorem lemma12_s_eq_2n_refutation {u n t : Nat} (hn : 1 ≤ n) (hnu : n ≤ u) (_ht : 2 ≤ t) :
    let s : Nat := 2 * n
    1 < Real.exp 1 * ((u : ℝ) / (n : ℝ)) * (2 * (n : ℝ) / (s : ℝ)) ^ (t - 2) ∧
    1 < Real.exp 1 ^ 3 * ((u : ℝ) / (n : ℝ)) * (2 * (n : ℝ) / (s : ℝ)) ^ (t - 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hratio : 2 * (n : ℝ) / ((2 * n : Nat) : ℝ) = 1 := by
    push_cast
    field_simp [ne_of_gt hn_pos]
  have hun : (1 : ℝ) ≤ (u : ℝ) / (n : ℝ) := by
    rw [one_le_div hn_pos]; exact_mod_cast hnu
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3 : (8 : ℝ) < Real.exp 1 ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ < Real.exp 1 ^ 3 := by gcongr
  dsimp only
  rw [hratio, one_pow, mul_one, mul_one]
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) < 2 * 1 := by norm_num
      _ ≤ Real.exp 1 * ((u : ℝ) / (n : ℝ)) := by gcongr
  · calc (1 : ℝ) < 8 * 1 := by norm_num
      _ ≤ Real.exp 1 ^ 3 * ((u : ℝ) / (n : ℝ)) := by gcongr

/-- **Refutation of `+ 4`, `+ 6`, and `+ 7` in `Lemma 12` after Restoring `e^(2i)`:**
At `s = 4 * n`, `u = n` (`log₂(u/n) = 0`), restoring the dropped `e^(2i)` factor from `binom(s, 2i)`
gives base `e^3 * (1/2)^(t - 2)`:
1. `+ 4` (`t = 4`): `e^3 / 4 > 5 > 1` (even the `i = 1` term exceeds `1`);
2. `+ 6` (`t = 6`): `e^3 / 16 > 5 / 4 > 1` (the `i = 1` term still exceeds `1`);
3. `+ 7` (`t = 7`): `e^3 / 32 < 1` for `i = 1`, yet `∑_{i=1}^2 (e^3 / 32)^i > 1`;
4. `+ 8` (`t = 8`): `e^3 / 64 < (11/4)^3 / 64 = 1331 / 4096 < 1 / 3` and `∑_{i=1}^n < 1 / 2 < 1`. -/
theorem lemma12_plus4_to_plus7_refutation :
    (5 : ℝ) < Real.exp 1 ^ 3 * (1 / 2 : ℝ) ^ (4 - 2) ∧
    (5 / 4 : ℝ) < Real.exp 1 ^ 3 * (1 / 2 : ℝ) ^ (6 - 2) ∧
    (1 : ℝ) < ∑ i ∈ Finset.Icc 1 2, (Real.exp 1 ^ 3 * (1 / 2 : ℝ) ^ (7 - 2)) ^ i ∧
    Real.exp 1 ^ 3 * (1 / 2 : ℝ) ^ (8 - 2) < (1 / 3 : ℝ) := by
  have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3_gt : (20079 / 1000 : ℝ) < Real.exp 1 ^ 3 := by
    calc (20079 / 1000 : ℝ) < (2718 / 1000 : ℝ) ^ 3 := by norm_num
      _ < Real.exp 1 ^ 3 := by gcongr
  have he3_lt : Real.exp 1 ^ 3 < (20124 / 1000 : ℝ) := by
    have he0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    calc Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 := by gcongr
      _ < (20124 / 1000 : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (1 / 2 : ℝ) ^ (4 - 2) = 1 / 4 by norm_num]
    linarith
  · rw [show (1 / 2 : ℝ) ^ (6 - 2) = 1 / 16 by norm_num]
    linarith
  · have h12 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [h12, Finset.sum_pair (by decide), pow_one, show (1 / 2 : ℝ) ^ (7 - 2) = 1 / 32 by norm_num]
    nlinarith
  · rw [show (1 / 2 : ℝ) ^ (8 - 2) = 1 / 64 by norm_num]
    linarith

/-- **Repaired LPPPYZ24 Lemma 12 (Existence of `(≤ n, 2)`-Expander):**
For every `1 ≤ n ≤ u`, `4 * n ≤ s`, and integer degree
`t ≥ ⌈2 * log₂(u / n) / log₂(s / n)⌉ + 8`, there exists a `(≤ n, 2)`-expander
`G : BipartiteGraph u s t`. -/
theorem lpppyz24_lemma12_two_expander_exists {u s n t : Nat}
    (hn : 1 ≤ n) (hnu : n ≤ u) (hsn : 4 * n ≤ s)
    (ht : Nat.ceil (2 * Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))) + 8 ≤ t) :
    ∃ G : BipartiteGraph u s t, IsLeKTwoExpander G n := by
  have ht8 : 8 ≤ t := by omega
  have hsn2 : 2 * n ≤ s := by omega
  have hlog := log_ratio_rpow_ge hn hnu hsn2
  let L0 : ℝ := Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))
  let L : ℝ := 2 * Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))
  have hL_eq : L = 2 * L0 := by simp [L, L0, mul_div_assoc]
  have hL0_nonneg : 0 ≤ L0 := hlog.1
  have hrpow0 : ((u : ℝ) / (n : ℝ)) = ((s : ℝ) / (n : ℝ)) ^ L0 := hlog.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn4 : (4 : ℝ) ≤ (s : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]; exact_mod_cast hsn
  have hhalf_ge2 : (2 : ℝ) ≤ (s : ℝ) / (2 * (n : ℝ)) := by
    have : (s : ℝ) / (2 * (n : ℝ)) = ((s : ℝ) / (n : ℝ)) / 2 := by ring
    linarith
  have hhalf_ge1 : (1 : ℝ) ≤ (s : ℝ) / (2 * (n : ℝ)) := by linarith
  have hhalf_pos : (0 : ℝ) < (s : ℝ) / (2 * (n : ℝ)) := by linarith
  have hsn_le_sq : (s : ℝ) / (n : ℝ) ≤ ((s : ℝ) / (2 * (n : ℝ))) ^ (2 : ℝ) := by
    have hsq : ((s : ℝ) / (2 * (n : ℝ))) ^ (2 : ℝ) = ((s : ℝ) / (n : ℝ)) ^ 2 / 4 := by
      rw [Real.rpow_two]; ring
    rw [hsq, le_div_iff₀ (by norm_num)]
    nlinarith
  have hbase_rpow : ((u : ℝ) / (n : ℝ)) ≤ ((s : ℝ) / (2 * (n : ℝ))) ^ L := by
    have hr1 : ((s : ℝ) / (n : ℝ)) ^ L0 ≤ (((s : ℝ) / (2 * (n : ℝ))) ^ (2 : ℝ)) ^ L0 :=
      Real.rpow_le_rpow (by linarith) hsn_le_sq hL0_nonneg
    rw [← Real.rpow_mul (le_of_lt hhalf_pos)] at hr1
    have h2L : (2 : ℝ) * L0 = L := hL_eq.symm
    rw [h2L] at hr1
    exact le_trans (le_of_eq hrpow0) hr1
  have ht_real : L + 6 ≤ ((t - 2 : Nat) : ℝ) := by
    change Nat.ceil L + 8 ≤ t at ht
    have h1 : Nat.ceil L + 6 ≤ t - 2 := by omega
    have h2 : (Nat.ceil L : ℝ) + 6 ≤ ((t - 2 : Nat) : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil L]
  have hrpow_t : 64 * ((u : ℝ) / (n : ℝ)) ≤ ((s : ℝ) / (2 * (n : ℝ))) ^ (t - 2) := by
    calc
      64 * ((u : ℝ) / (n : ℝ))
        = (2 : ℝ) ^ (6 : ℝ) * ((u : ℝ) / (n : ℝ)) := by norm_num
      _ ≤ ((s : ℝ) / (2 * (n : ℝ))) ^ (6 : ℝ) * ((s : ℝ) / (2 * (n : ℝ))) ^ L :=
          mul_le_mul (Real.rpow_le_rpow (by norm_num) hhalf_ge2 (by norm_num)) hbase_rpow
            (by positivity) (Real.rpow_nonneg (le_of_lt hhalf_pos) 6)
      _ = ((s : ℝ) / (2 * (n : ℝ))) ^ (L + 6) := by
          rw [← Real.rpow_add hhalf_pos]; ring_nf
      _ ≤ ((s : ℝ) / (2 * (n : ℝ))) ^ ((t - 2 : Nat) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hhalf_ge1 ht_real
      _ = ((s : ℝ) / (2 * (n : ℝ))) ^ (t - 2) := Real.rpow_natCast _ _
  have hnat_bound : 64 * u * 2 * (2 * n) ^ (t - 3) ≤ s ^ (t - 2) := by
    have hr : 64 * (u : ℝ) * (2 * (n : ℝ)) ^ (t - 2) ≤ (n : ℝ) * (s : ℝ) ^ (t - 2) := by
      have hden_pos : (0 : ℝ) < (2 * (n : ℝ)) ^ (t - 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hrpow_t (le_of_lt hden_pos)
      rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hn_pos)
      have hcancel : (n : ℝ) * (64 * ((u : ℝ) / (n : ℝ)) * (2 * (n : ℝ)) ^ (t - 2)) =
          64 * (u : ℝ) * (2 * (n : ℝ)) ^ (t - 2) := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have hsplit : (2 * (n : ℝ)) ^ (t - 2) = (n : ℝ) * (2 * (2 * (n : ℝ)) ^ (t - 3)) := by
      have ht2 : t - 2 = (t - 3) + 1 := by omega
      rw [ht2, pow_succ']
      ring
    rw [hsplit] at hr
    have hr2 : (n : ℝ) * (64 * (u : ℝ) * 2 * (2 * (n : ℝ)) ^ (t - 3)) ≤
        (n : ℝ) * (s : ℝ) ^ (t - 2) := by
      linarith
    have hr3 := le_of_mul_le_mul_left hr2 hn_pos
    exact_mod_cast hr3
  have hq_bound : (64 * u * 2 * (2 * n) ^ (t - 3) : ℚ) ≤ (s ^ (t - 2) : ℚ) := by
    exact_mod_cast hnat_bound
  refine exists_bipartite_all_subsets_ge hn hnu (by decide) (by omega) (q := 1331 / 4096)
    (by norm_num) (by norm_num) ?_
  intro i hi
  have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hcu := choose_mul_pow_le_quarter_eleven_pow u i
  have hcs := choose_mul_pow_le_quarter_eleven_pow s (2 * i)
  have hit : i * t = i + 2 * i + i * (t - 3) := by
    have : t = 1 + 2 + (t - 3) := by omega
    conv_lhs => rw [this]
    ring
  have hin_pow : (2 * (i : ℚ)) ^ (t - 3) ≤ (2 * (n : ℚ)) ^ (t - 3) :=
    pow_le_pow_left₀ (by positivity) (by
      have : i ≤ n := hi_le
      exact_mod_cast Nat.mul_le_mul_left 2 this) (t - 3)
  have hbase_i :
      (11 / 4 : ℚ) * (u : ℚ) * ((11 / 4 : ℚ) * (s : ℚ)) ^ 2 * 2 * (2 * (i : ℚ)) ^ (t - 3) ≤
        (1331 / 4096 : ℚ) * (s : ℚ) ^ t := by
    have ht_eq : (s : ℚ) ^ t = (s : ℚ) ^ 2 * (s : ℚ) ^ (t - 2) := by
      have : t = 2 + (t - 2) := by omega
      conv_lhs => rw [this, pow_add]
    rw [ht_eq]
    have hs2_nonneg : (0 : ℚ) ≤ (s : ℚ) ^ 2 := by positivity
    have h1 :
        (11 / 4 : ℚ) ^ 3 * (u : ℚ) * 2 * (2 * (i : ℚ)) ^ (t - 3) ≤
          (1331 / 4096 : ℚ) * (s : ℚ) ^ (t - 2) := by
      calc
        (11 / 4 : ℚ) ^ 3 * (u : ℚ) * 2 * (2 * (i : ℚ)) ^ (t - 3)
          ≤ (11 / 4 : ℚ) ^ 3 * (u : ℚ) * 2 * (2 * (n : ℚ)) ^ (t - 3) :=
            mul_le_mul_of_nonneg_left hin_pow (by positivity)
        _ = (1331 / 4096 : ℚ) * (64 * (u : ℚ) * 2 * (2 * (n : ℚ)) ^ (t - 3)) := by ring
        _ ≤ (1331 / 4096 : ℚ) * (s : ℚ) ^ (t - 2) :=
            mul_le_mul_of_nonneg_left hq_bound (by norm_num)
    calc
      (11 / 4 : ℚ) * (u : ℚ) * ((11 / 4 : ℚ) * (s : ℚ)) ^ 2 * 2 * (2 * (i : ℚ)) ^ (t - 3)
        = (s : ℚ) ^ 2 * ((11 / 4 : ℚ) ^ 3 * (u : ℚ) * 2 * (2 * (i : ℚ)) ^ (t - 3)) := by ring
      _ ≤ (s : ℚ) ^ 2 * ((1331 / 4096 : ℚ) * (s : ℚ) ^ (t - 2)) :=
          mul_le_mul_of_nonneg_left h1 hs2_nonneg
      _ = (1331 / 4096 : ℚ) * ((s : ℚ) ^ 2 * (s : ℚ) ^ (t - 2)) := by ring
  have hpow_i :
      ((11 / 4 : ℚ) * (u : ℚ) * ((11 / 4 : ℚ) * (s : ℚ)) ^ 2 * 2 * (2 * (i : ℚ)) ^ (t - 3)) ^ i ≤
        ((1331 / 4096 : ℚ) * (s : ℚ) ^ t) ^ i :=
    pow_le_pow_left₀ (by positivity) hbase_i i
  push_cast
  have hid :
      ((Nat.choose u i : ℚ) * (Nat.choose s (2 * i) : ℚ) * (2 * (i : ℚ)) ^ (i * t)) =
        ((Nat.choose u i : ℚ) * (i : ℚ) ^ i) *
          ((Nat.choose s (2 * i) : ℚ) * (2 * (i : ℚ)) ^ (2 * i)) *
          (2 : ℚ) ^ i * ((2 * (i : ℚ)) ^ (t - 3)) ^ i := by
    have hsplit_pow : (2 * (i : ℚ)) ^ (i * t) =
        (2 * (i : ℚ)) ^ i * (2 * (i : ℚ)) ^ (2 * i) * (2 * (i : ℚ)) ^ (i * (t - 3)) := by
      rw [hit, pow_add, pow_add]
    have h2i_split : (2 * (i : ℚ)) ^ i = (2 : ℚ) ^ i * (i : ℚ) ^ i := by
      rw [mul_pow]
    rw [hsplit_pow, h2i_split, ← pow_mul, mul_comm (t - 3) i]
    ring
  rw [hid]
  have hcs' : (Nat.choose s (2 * i) : ℚ) * (2 * (i : ℚ)) ^ (2 * i) ≤
      (((11 / 4 : ℚ) * (s : ℚ)) ^ 2) ^ i := by
    rw [← pow_mul]
    push_cast at hcs
    exact hcs
  calc
    ((Nat.choose u i : ℚ) * (i : ℚ) ^ i) *
        ((Nat.choose s (2 * i) : ℚ) * (2 * (i : ℚ)) ^ (2 * i)) *
        (2 : ℚ) ^ i * ((2 * (i : ℚ)) ^ (t - 3)) ^ i
      ≤ ((11 / 4 : ℚ) * (u : ℚ)) ^ i * (((11 / 4 : ℚ) * (s : ℚ)) ^ 2) ^ i *
          (2 : ℚ) ^ i * ((2 * (i : ℚ)) ^ (t - 3)) ^ i := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (by exact_mod_cast hcu) hcs' (by positivity) (by positivity)
    _ = ((11 / 4 : ℚ) * (u : ℚ) * ((11 / 4 : ℚ) * (s : ℚ)) ^ 2 * 2 * (2 * (i : ℚ)) ^ (t - 3)) ^ i := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
    _ ≤ ((1331 / 4096 : ℚ) * (s : ℚ) ^ t) ^ i := hpow_i
    _ = (1331 / 4096 : ℚ) ^ i * (s : ℚ) ^ (i * t) := by rw [mul_pow, ← pow_mul, mul_comm t i]

end RepairedLemma12

/-! ## Section 5: Hall's Marriage Theorem (`Theorem 7`) & Non-Contractive Key Assignment -/

section HallMatching

/-- **Theorem 7 (Hall's Marriage Theorem for Finite Bipartite Neighborhoods):**
A finite bipartite graph with left vertices `X` and neighborhood map `adj : X → Finset Y` admits
an injective `X`-perfect matching `f : X → Y` (`f x ∈ adj x`) if and only if every subset
`S ⊆ Finset.univ` satisfies `|S| ≤ |S.biUnion adj|`. -/
theorem hall_marriage_iff {X Y : Type} [Fintype X] [DecidableEq Y] (adj : X → Finset Y) :
    (∀ S : Finset X, S.card ≤ (S.biUnion adj).card) ↔
      ∃ f : X → Y, Function.Injective f ∧ ∀ x : X, f x ∈ adj x := by
  simpa using (Finset.all_card_le_biUnion_card_iff_exists_injective (t := adj))

/-- **Non-Contractive Key Assignment:**
Given any `(≤ n)`-non-contractive `(u, s, t)`-bipartite graph `G` and any key subset `X ⊆ Fin u`
of cardinality `|X| ≤ n`, Hall's Marriage Theorem yields an injective slot assignment
`slot : { x : Fin u // x ∈ X } → Fin s` routing every key `x ∈ X` to one of its `t` neighbors
`G x j`. -/
theorem hall_nonContractive_matching {u s t n : Nat} (G : BipartiteGraph u s t)
    (hG : IsNonContractive G n) {X : Finset (Fin u)} (hXn : X.card ≤ n) :
    ∃ slot : { x : Fin u // x ∈ X } → Fin s,
      Function.Injective slot ∧ ∀ x : { x : Fin u // x ∈ X }, ∃ j : Fin t, G x.1 j = slot x := by
  classical
  let adj : { x : Fin u // x ∈ X } → Finset (Fin s) := fun x => Finset.univ.image (G x.1)
  have hhall : ∀ S : Finset { x : Fin u // x ∈ X }, S.card ≤ (S.biUnion adj).card := by
    intro S
    let S' : Finset (Fin u) := S.image Subtype.val
    have hS'card : S'.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    have hS'sub : S' ⊆ X := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact y.2
    have hS'n : S'.card ≤ n := le_trans (Finset.card_le_card hS'sub) hXn
    have hnc := (isNonContractive_iff G n).mp hG S' hS'n
    have hnb_eq : nbrs G S' = S.biUnion adj := by
      ext v
      simp only [nbrs, adj, S', Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, j, rfl⟩
        exact ⟨y, hy, j, rfl⟩
      · rintro ⟨y, hy, j, rfl⟩
        exact ⟨y.1, ⟨y, hy, rfl⟩, j, rfl⟩
    rw [← hS'card, ← hnb_eq]
    exact hnc
  rcases (hall_marriage_iff adj).mp hhall with ⟨slot, hinj, hmem⟩
  refine ⟨slot, hinj, ?_⟩
  intro x
  rcases Finset.mem_image.mp (hmem x) with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

end HallMatching

end PNP.LPPPYZ24NonContractiveExpanderCore
