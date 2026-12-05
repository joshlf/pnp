/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.DFA
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Rabin63IsolatedCutPointCore
import PNP.Rabin63ProbAutomataCore

/-!
# Rabin (1963) Flagship Theorems: Reduction, Non-Regularity, Stability, and Concrete Witnesses

This module establishes the three flagship theorems of Michael O. Rabin, *"Probabilistic
automata"*, *Information and Control* **6**(3):230–245 (September 1963),
`doi:10.1016/s0019-9958(63)90290-0`, together with kernel-verified concrete witnesses:

1. **Flagship Theorem 1 (`rabin63_isolated_cutpoint_iff_bounded_dfa`):**
   A language `L` is regular iff it is accepted by a probabilistic finite automaton with a
   `δ`-isolated cut-point, with exact `(1 / 2)`-isolation in the `REG → PFA` direction and
   quantitative state bounds `(1 + 1 / (2 * δ))^{n - 1} ≤ (1 + |F| / δ)^{n - 1}` in the
   `PFA → DFA` direction.
2. **Flagship Theorem 2 (`rabin63_nonregular_cutpoint_separation`):**
   - The concrete 2-state binary-fraction automaton `binaryFracPFA` satisfies the exact
     reversed dyadic expansion identity `p(w) = ∑_{i < |w|} (if w[|w|-1-i] then 2^{-(i+1)} else 0)`.
   - Its acceptance probabilities are dense in `[0, 1]`, so distinct cut-points in `(0, 1)` yield
     distinct languages — an uncountable family from a single 2-state `PFA`, whereas `REG` is
     countable, forcing non-regular cut-point languages unconditionally.
   - **Two explicit concrete non-regular witnesses:** (a) the 2-state `binaryFracPFA` at the
     lacunary irrational cut-point `∑' n, (1/2)^{(n+1)^2}`, and (b) a 4-state rational-weight `PFA`
     `rationalNonRegPFA` at the rational cut-point `λ = 1 / 2` accepting `0^m 1^n` iff `m > n`.
3. **Flagship Theorem 3 (`rabin63_stability_and_witnesses`):**
   - Dobrushin `L₁` contraction for scrambling and actual (strictly positive) `PFA`s, yielding
     Rabin's uniform-in-word-length Stability Theorem (`cutPointLang A' lam = cutPointLang A lam`
     under sufficiently small transition/initial perturbations, with entrywise threshold
     `ε < 2 * δ * γ` for `γ`-actual automata independent of state count `n`).
   - Sharpness counterexample (`idPFA` vs. `perturbedIdPFA`) proving that without scrambling
     (`α < 1`), arbitrarily small perturbations flip arbitrarily long words even at `δ = 1 / 2`.
   - Kernel-checked rational evaluations of `binaryFracPFA` on `[]`, `[0]`, `[1]`, `[0, 1]`,
     `[1, 0]`, `[1, 1]` and a concrete 2-state `(1 / 6)`-isolated, `(1 / 4)`-actual `PFA`.
-/

namespace PNP.Rabin63NonRegularAndStabilityTheorem

open scoped BigOperators
open PNP.Rabin63IsolatedCutPointCore
open PNP.Rabin63ProbAutomataCore

/-! ## Section 1: Flagship Theorem 1 — Isolated Cut-Point Characterization of `REG` -/

/-- **Flagship Theorem 1 (`rabin63_isolated_cutpoint_iff_bounded_dfa`):**
Full quantitative equivalence between regular languages and isolated cut-point `PFA` languages:
1. A language `L` is regular iff it is the `δ`-isolated cut-point language of some `PFA`.
2. Every `m`-state `DFA` embeds as an `m`-state `{0, 1}`-stochastic `PFA` with `δ = 1 / 2` at
   `λ = 1 / 2`.
3. Every `δ`-isolated `n`-state `PFA` compiles to a `DFA` with at most
   `(1 + 1 / (2 * δ)) ^ (n - 1)` states (and at most `(1 + |F| / δ) ^ (n - 1)` states). -/
theorem rabin63_isolated_cutpoint_iff_bounded_dfa {α : Type} :
    (∀ L : Language α,
      (∃ (n : ℕ) (A : PFA n α) (lam δ : ℝ),
        IsIsolatedCutPoint A lam δ ∧ cutPointLang A lam = L) ↔ L.IsRegular) ∧
    (∀ {m : ℕ} (D : DFA α (Fin m)),
      IsIsolatedCutPoint (dfaToPFA D) (1 / 2) (1 / 2) ∧
      cutPointLang (dfaToPFA D) (1 / 2) = D.accepts) ∧
    (∀ {n : ℕ} (A : PFA n α) {lam δ : ℝ},
      IsIsolatedCutPoint A lam δ →
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q),
        D.accepts = cutPointLang A lam ∧
        (Fintype.card Q : ℝ) ≤ (1 + 1 / (2 * δ)) ^ (n - 1) ∧
        (Fintype.card Q : ℝ) ≤ (1 + (A.accept.card : ℝ) / δ) ^ (n - 1)) := by
  refine ⟨fun L => ?_, fun {_} D => ?_, fun {_} A {_ _} hiso => ?_⟩
  · constructor
    · rintro ⟨n, A, lam, δ, hiso, rfl⟩
      exact rabin63_isolated_cutpoint_isRegular A hiso
    · intro hreg
      obtain ⟨n, A, hiso, hacc⟩ := regular_has_isolated_pfa hreg
      exact ⟨n, A, 1 / 2, 1 / 2, hiso, hacc⟩
  · exact ⟨dfaToPFA_isolated_half D, dfaToPFA_cutPointLang D (by norm_num) (by norm_num)⟩
  · obtain ⟨Q, hfin, D, hacc, hb1, _, hb3⟩ := rabin63_isolated_cutpoint_regular A hiso
    exact ⟨Q, hfin, D, hacc, hb1, hb3⟩

/-! ## Section 2: Rabin's 2-State Binary-Fraction `PFA` and Uncountability -/

/-- Rabin's 2-state binary-fraction probabilistic automaton over `Bool` (`false = 0`, `true = 1`):
`init = (1, 0)`, `M(0) = [[1, 0], [1/2, 1/2]]`, `M(1) = [[1/2, 1/2], [0, 1]]`, `accept = {1}`. -/
noncomputable def binaryFracPFA : PFA 2 Bool where
  init := ![1, 0]
  init_stoch := by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
  trans := fun b =>
    if b then ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]]
    else ![![(1 : ℝ), 0], ![1 / 2, 1 / 2]]
  trans_stoch := fun b => by
    cases b
    · constructor
      · intro i j; fin_cases i <;> fin_cases j <;> norm_num
      · intro i; fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num
    · constructor
      · intro i j; fin_cases i <;> fin_cases j <;> norm_num
      · intro i; fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num
  accept := {1}

/-- Acceptance probability of `binaryFracPFA` on `w` equals the mass on state `1`. -/
theorem binaryFracPFA_acceptProb_eq_dist1 (w : List Bool) :
    binaryFracPFA.acceptProb w = binaryFracPFA.dist w 1 := by
  simp [PFA.acceptProb, binaryFracPFA]

/-- `binaryFracPFA` accepts the empty word with probability `0`. -/
theorem binaryFracPFA_acceptProb_nil : binaryFracPFA.acceptProb [] = 0 := by
  rw [binaryFracPFA_acceptProb_eq_dist1]
  simp [binaryFracPFA]

/-- Exact one-symbol recurrence for `binaryFracPFA`: appending bit `b` halves the current
probability and adds `1 / 2` iff `b = true`. -/
theorem binaryFracPFA_acceptProb_append_singleton (w : List Bool) (b : Bool) :
    binaryFracPFA.acceptProb (w ++ [b]) =
      (binaryFracPFA.acceptProb w + if b then 1 else 0) / 2 := by
  have hsum : binaryFracPFA.dist w 0 + binaryFracPFA.dist w 1 = 1 := by
    simpa [Fin.sum_univ_two] using (binaryFracPFA.dist_stoch w).2
  rw [binaryFracPFA_acceptProb_eq_dist1, binaryFracPFA_acceptProb_eq_dist1,
    PFA.dist_append_singleton]
  simp only [vecMatMul, Fin.sum_univ_two]
  cases b
  · have h01 : binaryFracPFA.trans false 0 1 = 0 := by simp [binaryFracPFA]
    have h11 : binaryFracPFA.trans false 1 1 = 1 / 2 := by simp [binaryFracPFA]
    rw [h01, h11]
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  · have h01 : binaryFracPFA.trans true 0 1 = 1 / 2 := by simp [binaryFracPFA]
    have h11 : binaryFracPFA.trans true 1 1 = 1 := by simp [binaryFracPFA]
    rw [h01, h11]
    simp only [↓reduceIte]
    linarith

/-- Exact concatenation identity for `binaryFracPFA`:
`p(u ++ z) = p(u) / 2^{|z|} + p(z)`. -/
theorem binaryFracPFA_acceptProb_append (u z : List Bool) :
    binaryFracPFA.acceptProb (u ++ z) =
      binaryFracPFA.acceptProb u / (2 : ℝ) ^ z.length + binaryFracPFA.acceptProb z := by
  induction z using List.reverseRecOn with
  | nil =>
      simp [binaryFracPFA_acceptProb_nil]
  | append_singleton z b ih =>
      rw [← List.append_assoc, binaryFracPFA_acceptProb_append_singleton,
        binaryFracPFA_acceptProb_append_singleton, ih, List.length_append, List.length_singleton,
        pow_succ]
      ring

/-- Exact closed-form dyadic expansion of `binaryFracPFA.acceptProb w`:
`p(w) = ∑_{i < |w|} (if w[|w| - 1 - i] then (1 / 2) ^ (i + 1) else 0)`. -/
theorem binaryFracPFA_acceptProb_closed_form (w : List Bool) :
    binaryFracPFA.acceptProb w =
      ∑ i : Fin w.length, if w[w.length - 1 - i.1] then (1 / 2 : ℝ) ^ (i.1 + 1) else 0 := by
  induction w using List.reverseRecOn with
  | nil =>
      simp [binaryFracPFA_acceptProb_nil]
  | append_singleton w b ih =>
      rw [binaryFracPFA_acceptProb_append_singleton, ih]
      have hlen : (w ++ [b]).length = w.length + 1 := by simp
      let e : Fin (w.length + 1) ≃ Fin (w ++ [b]).length := finCongr hlen.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      have hhead : (w ++ [b])[(w ++ [b]).length - 1 - (e 0).1] = b := by
        have hidx : (w ++ [b]).length - 1 - (e 0).1 = w.length := by simp [e]
        simp only [hidx]
        simp
      have htail : ∀ i : Fin w.length,
          (if (w ++ [b])[(w ++ [b]).length - 1 - (e i.succ).1] then
              (1 / 2 : ℝ) ^ ((e i.succ).1 + 1)
            else 0) =
          (if w[w.length - 1 - i.1] then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) / 2 := by
        intro i
        have hidx : (w ++ [b]).length - 1 - (e i.succ).1 = w.length - 1 - i.1 := by
          simp [e]; omega
        have hlt : w.length - 1 - i.1 < w.length := by omega
        have hget : (w ++ [b])[(w ++ [b]).length - 1 - (e i.succ).1] = w[w.length - 1 - i.1] := by
          simp only [hidx]
          exact List.getElem_append_left hlt
        have heval : (e i.succ).1 = i.1 + 1 := rfl
        rw [hget, heval]
        cases w[w.length - 1 - i.1]
        · simp
        · simp [pow_succ]; ring
      rw [hhead]
      simp_rw [htail, ← Finset.sum_div]
      have he0 : (e 0).1 = 0 := rfl
      rw [he0]
      cases b
      · simp
      · simp; ring

/-- Constructs a `k`-bit word whose reversed binary fraction under `binaryFracPFA` equals
`m / 2^k` whenever `m < 2^k`. -/
def dyadicWord : ℕ → ℕ → List Bool
  | _, 0 => []
  | m, k + 1 => dyadicWord (m % 2 ^ k) k ++ [decide (2 ^ k ≤ m)]

/-- `dyadicWord m k` always has length `k`. -/
theorem dyadicWord_length (m k : ℕ) : (dyadicWord m k).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [dyadicWord, ih]

/-- For every `m < 2^k`, `binaryFracPFA` accepts `dyadicWord m k` with exact probability
`m / 2^k`. -/
theorem binaryFracPFA_dyadicWord (k m : ℕ) (hm : m < 2 ^ k) :
    binaryFracPFA.acceptProb (dyadicWord m k) = (m : ℝ) / (2 : ℝ) ^ k := by
  induction k generalizing m with
  | zero =>
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      simp [dyadicWord, binaryFracPFA_acceptProb_nil]
  | succ k ih =>
      simp only [dyadicWord]
      rw [binaryFracPFA_acceptProb_append_singleton, ih (m % 2 ^ k) (Nat.mod_lt m (by positivity))]
      by_cases hge : 2 ^ k ≤ m
      · have hmod : m % 2 ^ k = m - 2 ^ k := by
          have hlt2 : m < 2 ^ k + 2 ^ k := by
            simpa [pow_succ, mul_two] using hm
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.cast_sub hge, pow_succ]
        simp only [decide_eq_true hge, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
        ring
      · have hlt : m < 2 ^ k := Nat.lt_of_not_ge hge
        have hmod : m % 2 ^ k = m := Nat.mod_eq_of_lt hlt
        rw [hmod, pow_succ]
        simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, add_zero]
        field_simp

/-- Density of `binaryFracPFA` acceptance probabilities in `[0, 1]`: every non-empty open
subinterval `(a, b) ⊆ [0, 1]` contains `binaryFracPFA.acceptProb w` for some word `w`. -/
theorem binaryFracPFA_dense_in_unit_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ w : List Bool, a < binaryFracPFA.acceptProb w ∧ binaryFracPFA.acceptProb w < b := by
  have hdiff : 0 < b - a := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hdiff (by norm_num : (1 / 2 : ℝ) < 1)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hgap : 1 < (b - a) * (2 : ℝ) ^ k := by
    have hpow : ((1 / 2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by simp [one_div]
    rw [hpow, div_lt_iff₀ h2k_pos] at hk
    linarith
  let m : ℕ := Nat.floor (a * (2 : ℝ) ^ k) + 1
  have hm_gt : a * (2 : ℝ) ^ k < (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (a * (2 : ℝ) ^ k)
  have hm_le : (m : ℝ) ≤ a * (2 : ℝ) ^ k + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    have := Nat.floor_le (mul_nonneg ha (le_of_lt h2k_pos))
    linarith
  have hm_lt_b : (m : ℝ) < b * (2 : ℝ) ^ k := by linarith
  have hm_lt_2k : m < 2 ^ k := by
    have h1 : (m : ℝ) < (2 : ℝ) ^ k := by
      have : b * (2 : ℝ) ^ k ≤ 1 * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hb (le_of_lt h2k_pos)
      linarith
    exact_mod_cast h1
  refine ⟨dyadicWord m k, ?_, ?_⟩
  · rw [binaryFracPFA_dyadicWord k m hm_lt_2k, lt_div_iff₀ h2k_pos]
    exact hm_gt
  · rw [binaryFracPFA_dyadicWord k m hm_lt_2k, div_lt_iff₀ h2k_pos]
    exact hm_lt_b

/-- Distinct cut-points in `[0, 1]` yield distinct cut-point languages of `binaryFracPFA`. -/
theorem binaryFracPFA_cutPointLang_injective_on_Icc :
    Set.InjOn (fun lam : ℝ => cutPointLang binaryFracPFA lam) (Set.Icc (0 : ℝ) 1) := by
  intro lam₁ h₁ lam₂ h₂ heq
  dsimp only at heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨w, hw1, hw2⟩ := binaryFracPFA_dense_in_unit_interval h₁.1 hlt h₂.2
    have hin : w ∈ cutPointLang binaryFracPFA lam₁ := hw1
    rw [heq, mem_cutPointLang] at hin
    linarith
  · obtain ⟨w, hw1, hw2⟩ := binaryFracPFA_dense_in_unit_interval h₂.1 hgt h₁.2
    have hin : w ∈ cutPointLang binaryFracPFA lam₂ := hw1
    rw [← heq, mem_cutPointLang] at hin
    linarith

/-- The family of cut-point languages of `binaryFracPFA` for `λ ∈ (0, 1)` is uncountable. -/
theorem binaryFracPFA_cutPointLang_uncountable :
    ¬ ((fun lam : ℝ => cutPointLang binaryFracPFA lam) '' Set.Ioo (0 : ℝ) 1).Countable := by
  intro hcount
  have hinj : Set.InjOn (fun lam : ℝ => cutPointLang binaryFracPFA lam) (Set.Ioo (0 : ℝ) 1) :=
    binaryFracPFA_cutPointLang_injective_on_Icc.mono Set.Ioo_subset_Icc_self
  have hIoo_count : (Set.Ioo (0 : ℝ) 1).Countable :=
    (Set.mapsTo_image _ _).countable_of_injOn hinj hcount
  have hnot : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    norm_num
  exact hnot hIoo_count

/-- A concrete finitary encoding of a `DFA α (Fin n)`: `(start, step, accept)`. -/
private abbrev FinDFACode (α : Type) :=
  Σ n : ℕ, Fin n × (Fin n → α → Fin n) × Finset (Fin n)

private def decodeFinDFA {α : Type} (c : FinDFACode α) : Language α :=
  ({ start := c.2.1
     step := c.2.2.1
     accept := (c.2.2.2 : Set (Fin c.1)) } : DFA α (Fin c.1)).accepts

/-- The set of regular languages over any finite alphabet `α` is countable. -/
theorem regular_languages_countable (α : Type) [Fintype α] :
    ({ L : Language α | L.IsRegular } : Set (Language α)).Countable := by
  have _ : Countable (FinDFACode α) := by
    unfold FinDFACode
    infer_instance
  have hsub : ({ L : Language α | L.IsRegular } : Set (Language α)) ⊆
      Set.range (@decodeFinDFA α) := by
    intro L hL
    classical
    obtain ⟨Q, hfin, D, hacc⟩ := hL
    let _ : Fintype Q := hfin
    let D' := reindexDFA D
    refine ⟨⟨Fintype.card Q, D'.start, D'.step,
      Finset.univ.filter (fun i => i ∈ D'.accept)⟩, ?_⟩
    have hEqDFA :
        ({ start := D'.start
           step := D'.step
           accept := ((Finset.univ.filter (fun i => i ∈ D'.accept) : Finset _) :
             Set (Fin (Fintype.card Q))) } : DFA α (Fin (Fintype.card Q))) = D' := by
      cases D'
      congr 1
      ext i
      simp
    simp only [decodeFinDFA, hEqDFA]
    exact (reindexDFA_accepts D).trans hacc
  exact (Set.countable_range (@decodeFinDFA α)).mono hsub

/-- **Uncountability Corollary:** There exists `λ ∈ (0, 1)` for which
`cutPointLang binaryFracPFA lam` is non-regular. -/
theorem binaryFracPFA_exists_nonregular_cutpoint :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ¬ (cutPointLang binaryFracPFA lam).IsRegular := by
  by_contra hall
  push Not at hall
  have hsub :
      ((fun lam : ℝ => cutPointLang binaryFracPFA lam) '' Set.Ioo (0 : ℝ) 1) ⊆
        { L : Language Bool | L.IsRegular } := by
    rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    exact hall lam h0 h1
  exact binaryFracPFA_cutPointLang_uncountable ((regular_languages_countable Bool).mono hsub)

/-! ## Section 3: Two Explicit Concrete Non-Regular Witnesses -/

/-- Helper: if a language `L` admits an infinite sequence `u : ℕ → List α` of pairwise
Myhill–Nerode inequivalent prefixes, then `L` is not regular. -/
theorem not_regular_of_infinite_mn {α : Type} {L : Language α}
    (u : ℕ → List α)
    (hsep : ∀ r s : ℕ, r < s → ∃ z : List α, (u r ++ z ∈ L) ↔ ¬ (u s ++ z ∈ L)) :
    ¬ L.IsRegular := by
  rintro ⟨Q, hfin, D, hacc⟩
  let _ : Fintype Q := hfin
  obtain ⟨r, s, hne, heval⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => D.eval (u k))
  have hsame : ∀ z : List α, (u r ++ z ∈ L) ↔ (u s ++ z ∈ L) := by
    intro z
    rw [← hacc, DFA.mem_accepts, DFA.mem_accepts]
    simp only [DFA.eval, DFA.evalFrom_of_append]
    change D.evalFrom (D.eval (u r)) z ∈ D.accept ↔ D.evalFrom (D.eval (u s)) z ∈ D.accept
    rw [heval]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨z, hz⟩ := hsep r s hlt
    by_cases h : u r ++ z ∈ L
    · exact hz.mp h ((hsame z).mp h)
    · exact h (hz.mpr (fun hs => h ((hsame z).mpr hs)))
  · obtain ⟨z, hz⟩ := hsep s r hgt
    by_cases h : u s ++ z ∈ L
    · exact hz.mp h ((hsame z).mpr h)
    · exact h (hz.mpr (fun hr => h ((hsame z).mp hr)))

/-- Explicit lacunary binary irrational cut-point `λ_lac = ∑' n, (1 / 2) ^ ((n + 1) ^ 2)`. -/
noncomputable def lacunaryCutPoint : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ ((n + 1) * (n + 1))

private theorem lacunary_summable :
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ ((n + 1) * (n + 1))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) summable_geometric_two
  have hexp : n ≤ (n + 1) * (n + 1) := by nlinarith
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) hexp

private theorem lacunary_shift_summable (k : ℕ) :
    Summable (fun j : ℕ => (1 / 2 : ℝ) ^ ((j + k + 1) * (j + k + 1))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) summable_geometric_two
  have hexp : j ≤ (j + k + 1) * (j + k + 1) := by nlinarith
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) hexp

private theorem lacunary_bounds : 0 < lacunaryCutPoint ∧ lacunaryCutPoint < 1 := by
  constructor
  · have hterm : (1 / 2 : ℝ) ^ ((0 + 1) * (0 + 1)) ≤ lacunaryCutPoint :=
      lacunary_summable.le_tsum 0 (fun _ _ => by positivity)
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ ((0 + 1) * (0 + 1)) by positivity]
  · have hsplit := lacunary_summable.sum_add_tsum_nat_add 1
    have htail_le :
        (∑' k : ℕ, (1 / 2 : ℝ) ^ ((k + 1 + 1) * (k + 1 + 1))) ≤
          ∑' k : ℕ, (1 / 2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ k := by
      refine Summable.tsum_le_tsum (fun k => ?_)
        (lacunary_shift_summable 1)
        (summable_geometric_two.mul_left _)
      rw [← pow_add]
      have hexp : 4 + k ≤ (k + 1 + 1) * (k + 1 + 1) := by nlinarith
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hexp
    have htail_val : (∑' k : ℕ, (1 / 2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ k) = 1 / 8 := by
      rw [tsum_mul_left, tsum_geometric_two]
      norm_num
    have hhead : ∑ i ∈ Finset.range 1, (1 / 2 : ℝ) ^ ((i + 1) * (i + 1)) = 1 / 2 := by
      simp
    unfold lacunaryCutPoint
    linarith

/-- **Explicit Concrete 2-State Non-Regular Cut-Point Witness:**
`binaryFracPFA` at the explicit lacunary cut-point `lacunaryCutPoint ∈ (0, 1)` recognizes a
non-regular language (witnessed by an explicit infinite Myhill–Nerode family). -/
theorem binaryFracPFA_lacunary_nonregular :
    0 < lacunaryCutPoint ∧ lacunaryCutPoint < 1 ∧
      ¬ (cutPointLang binaryFracPFA lacunaryCutPoint).IsRegular := by
  refine ⟨lacunary_bounds.1, lacunary_bounds.2, ?_⟩
  let u : ℕ → List Bool := fun r => dyadicWord 1 (2 * r + 2)
  refine not_regular_of_infinite_mn u fun r s hrs => ?_
  let e : ℕ := (r + 1) * (r + 1)
  let M : ℕ := ∑ i ∈ Finset.range (r + 1), 2 ^ (e - (i + 1) * (i + 1))
  have hsplit := lacunary_summable.sum_add_tsum_nat_add (r + 1)
  have hhead_mul :
      (2 : ℝ) ^ e * (∑ i ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ ((i + 1) * (i + 1))) =
        (M : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hle : (i + 1) * (i + 1) ≤ e := Nat.mul_le_mul hi hi
    have hsub : e = (e - (i + 1) * (i + 1)) + (i + 1) * (i + 1) := (Nat.sub_add_cancel hle).symm
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    conv_lhs => rw [hsub, pow_add]
    field_simp
  let tail : ℝ := ∑' j : ℕ, (1 / 2 : ℝ) ^ ((j + (r + 1) + 1) * (j + (r + 1) + 1))
  have htail_summable :
      Summable (fun j : ℕ => (1 / 2 : ℝ) ^ ((j + (r + 1) + 1) * (j + (r + 1) + 1))) :=
    lacunary_shift_summable (r + 1)
  have htail_pos : 0 < tail := by
    have h0 : (1 / 2 : ℝ) ^ ((0 + (r + 1) + 1) * (0 + (r + 1) + 1)) ≤ tail :=
      htail_summable.le_tsum 0 (fun _ _ => by positivity)
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ ((0 + (r + 1) + 1) * (0 + (r + 1) + 1)) by positivity]
  have hM_lt : M < 2 ^ e := by
    have h1 : (M : ℝ) < (2 : ℝ) ^ e * lacunaryCutPoint := by
      unfold lacunaryCutPoint
      rw [← hsplit, mul_add, hhead_mul]
      have h2epos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
      linarith [mul_pos h2epos htail_pos]
    have h2 : (2 : ℝ) ^ e * lacunaryCutPoint < (2 : ℝ) ^ e := by
      have h2epos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
      nlinarith [lacunary_bounds.2]
    have h3 : (M : ℝ) < (2 : ℝ) ^ e := lt_trans h1 h2
    exact_mod_cast h3
  have htail_scaled : (2 : ℝ) ^ e * tail =
      ∑' j : ℕ, (1 / 2 : ℝ) ^ ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hle : e ≤ (j + (r + 1) + 1) * (j + (r + 1) + 1) := by
      dsimp only [e]; nlinarith
    have hadd : (j + (r + 1) + 1) * (j + (r + 1) + 1) =
        e + ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e) := (Nat.add_sub_of_le hle).symm
    conv_lhs => rw [hadd, pow_add]
    rw [one_div, inv_pow, inv_pow]
    field_simp
  have htail_lb : (1 / 2 : ℝ) ^ (2 * r + 3) < (2 : ℝ) ^ e * tail := by
    rw [htail_scaled]
    have hsc_sum :
        Summable (fun j : ℕ => (1 / 2 : ℝ) ^ ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e)) := by
      have hmul := htail_summable.mul_left ((2 : ℝ) ^ e)
      refine hmul.congr fun j => ?_
      have hle : e ≤ (j + (r + 1) + 1) * (j + (r + 1) + 1) := by dsimp only [e]; nlinarith
      have hadd : (j + (r + 1) + 1) * (j + (r + 1) + 1) =
          e + ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e) := (Nat.add_sub_of_le hle).symm
      conv_lhs => rw [hadd, pow_add]
      rw [one_div, inv_pow, inv_pow]
      field_simp
    have h2terms :
        (∑ j ∈ Finset.range 2, (1 / 2 : ℝ) ^ ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e)) ≤
          ∑' j : ℕ, (1 / 2 : ℝ) ^ ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e) :=
      hsc_sum.sum_le_tsum (Finset.range 2) (fun _ _ => by positivity)
    have h0exp : (0 + (r + 1) + 1) * (0 + (r + 1) + 1) - e = 2 * r + 3 := by
      dsimp only [e]
      have hsq : (0 + (r + 1) + 1) * (0 + (r + 1) + 1) = (r + 1) * (r + 1) + (2 * r + 3) := by ring
      omega
    have hsum2 :
        ∑ j ∈ Finset.range 2, (1 / 2 : ℝ) ^ ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e) =
          (1 / 2 : ℝ) ^ (2 * r + 3) +
            (1 / 2 : ℝ) ^ ((1 + (r + 1) + 1) * (1 + (r + 1) + 1) - e) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, h0exp]
    have hterm1_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((1 + (r + 1) + 1) * (1 + (r + 1) + 1) - e) := by
      positivity
    linarith
  have htail_ub : (2 : ℝ) ^ e * tail < (1 / 2 : ℝ) ^ (2 * r + 2) := by
    rw [htail_scaled]
    have hsc_sum :
        Summable (fun j : ℕ => (1 / 2 : ℝ) ^ ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e)) := by
      have hmul := htail_summable.mul_left ((2 : ℝ) ^ e)
      refine hmul.congr fun j => ?_
      have hle : e ≤ (j + (r + 1) + 1) * (j + (r + 1) + 1) := by dsimp only [e]; nlinarith
      have hadd : (j + (r + 1) + 1) * (j + (r + 1) + 1) =
          e + ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e) := (Nat.add_sub_of_le hle).symm
      conv_lhs => rw [hadd, pow_add]
      rw [one_div, inv_pow, inv_pow]
      field_simp
    have hgeom_sum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * r + 3) * ((1 / 4 : ℝ) ^ j)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_geom :
        (∑' j : ℕ, (1 / 2 : ℝ) ^ ((j + (r + 1) + 1) * (j + (r + 1) + 1) - e)) ≤
          ∑' j : ℕ, (1 / 2 : ℝ) ^ (2 * r + 3) * ((1 / 4 : ℝ) ^ j) := by
      refine Summable.tsum_le_tsum (fun j => ?_) hsc_sum hgeom_sum
      have h14 : (1 / 4 : ℝ) ^ j = (1 / 2 : ℝ) ^ (2 * j) := by
        rw [pow_mul]
        norm_num
      rw [h14, ← pow_add]
      have hexp : 2 * r + 3 + 2 * j ≤ (j + (r + 1) + 1) * (j + (r + 1) + 1) - e := by
        dsimp only [e]
        have hsq : (j + (r + 1) + 1) * (j + (r + 1) + 1) =
            (r + 1) * (r + 1) + (2 * r + 3) + j * (j + 2 * r + 4) := by ring
        have hj : 2 * j ≤ j * (j + 2 * r + 4) := by nlinarith
        omega
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hexp
    have hgeom_val :
        (∑' j : ℕ, (1 / 2 : ℝ) ^ (2 * r + 3) * ((1 / 4 : ℝ) ^ j)) =
          (1 / 2 : ℝ) ^ (2 * r + 3) * (4 / 3 : ℝ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hstrict : (1 / 2 : ℝ) ^ (2 * r + 3) * (4 / 3 : ℝ) < (1 / 2 : ℝ) ^ (2 * r + 2) := by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * r + 2) := by positivity
      have hpow : (1 / 2 : ℝ) ^ (2 * r + 3) = (1 / 2 : ℝ) ^ (2 * r + 2) * (1 / 2) := by
        rw [pow_succ]
      rw [hpow]
      linarith
    linarith
  let z : List Bool := dyadicWord M e
  refine ⟨z, ?_⟩
  have h2epos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hp_z : binaryFracPFA.acceptProb z = (M : ℝ) / (2 : ℝ) ^ e :=
    binaryFracPFA_dyadicWord e M hM_lt
  have hlen_z : z.length = e := dyadicWord_length M e
  have hp_ur : binaryFracPFA.acceptProb (u r) = (1 / 2 : ℝ) ^ (2 * r + 2) := by
    have h1lt : 1 < 2 ^ (2 * r + 2) := by
      have : 2 ^ 1 ≤ 2 ^ (2 * r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [binaryFracPFA_dyadicWord (2 * r + 2) 1 h1lt]
    simp [one_div, inv_pow]
  have hp_us : binaryFracPFA.acceptProb (u s) = (1 / 2 : ℝ) ^ (2 * s + 2) := by
    have h1lt : 1 < 2 ^ (2 * s + 2) := by
      have : 2 ^ 1 ≤ 2 ^ (2 * s + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [binaryFracPFA_dyadicWord (2 * s + 2) 1 h1lt]
    simp [one_div, inv_pow]
  have hlam_eq : lacunaryCutPoint = ((M : ℝ) + (2 : ℝ) ^ e * tail) / (2 : ℝ) ^ e := by
    rw [eq_div_iff (ne_of_gt h2epos)]
    unfold lacunaryCutPoint
    rw [← hsplit, mul_comm, mul_add, hhead_mul]
  have hur_in : u r ++ z ∈ cutPointLang binaryFracPFA lacunaryCutPoint := by
    rw [mem_cutPointLang, binaryFracPFA_acceptProb_append, hlen_z, hp_ur, hp_z, hlam_eq,
      ← add_div, div_lt_div_iff_of_pos_right h2epos]
    linarith
  have hus_out : ¬ (u s ++ z ∈ cutPointLang binaryFracPFA lacunaryCutPoint) := by
    rw [mem_cutPointLang, not_lt, binaryFracPFA_acceptProb_append, hlen_z, hp_us, hp_z, hlam_eq,
      ← add_div, div_le_div_iff_of_pos_right h2epos]
    have hus_le : (1 / 2 : ℝ) ^ (2 * s + 2) ≤ (1 / 2 : ℝ) ^ (2 * r + 3) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith
  exact ⟨fun _ => hus_out, fun _ => hur_in⟩

/-- 2-state geometric decay `PFA` accepting `false^m ++ true^n` with probability `1 - (1 / 2)^m`. -/
noncomputable def decayFalsePFA : PFA 2 Bool where
  init := ![1, 0]
  init_stoch := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
  trans := fun b =>
    if b then 1 else ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]]
  trans_stoch := fun b => by
    cases b
    · constructor
      · intro i j; fin_cases i <;> fin_cases j <;> norm_num
      · intro i; fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num
    · exact stochastic_one 2
  accept := {1}

/-- 2-state geometric decay `PFA` accepting `false^m ++ true^n` with probability `(1 / 2)^n`. -/
noncomputable def decayTruePFA : PFA 2 Bool where
  init := ![1, 0]
  init_stoch := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
  trans := fun b =>
    if b then ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]] else 1
  trans_stoch := fun b => by
    cases b
    · exact stochastic_one 2
    · constructor
      · intro i j; fin_cases i <;> fin_cases j <;> norm_num
      · intro i; fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num
  accept := {0}

private theorem decayFalsePFA_dist (m n : ℕ) :
    decayFalsePFA.dist (List.replicate m false ++ List.replicate n true) 0 = (1 / 2 : ℝ) ^ m := by
  have htrue : ∀ (w : List Bool) (k : ℕ),
      decayFalsePFA.dist (w ++ List.replicate k true) = decayFalsePFA.dist w := by
    intro w k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.replicate_succ', ← List.append_assoc, PFA.dist_append_singleton]
        have h1 : decayFalsePFA.trans true = 1 := rfl
        rw [h1, vecMatMul_one, ih]
  rw [htrue]
  induction m with
  | zero => simp [decayFalsePFA]
  | succ m ih =>
      rw [List.replicate_succ', PFA.dist_append_singleton]
      simp only [vecMatMul, Fin.sum_univ_two]
      have h00 : decayFalsePFA.trans false 0 0 = 1 / 2 := by simp [decayFalsePFA]
      have h10 : decayFalsePFA.trans false 1 0 = 0 := by simp [decayFalsePFA]
      rw [h00, h10, ih, pow_succ]
      ring

private theorem decayTruePFA_dist (m n : ℕ) :
    decayTruePFA.dist (List.replicate m false ++ List.replicate n true) 0 = (1 / 2 : ℝ) ^ n := by
  have hfalse : ∀ k : ℕ, decayTruePFA.dist (List.replicate k false) = decayTruePFA.init := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ', PFA.dist_append_singleton]
        have h1 : decayTruePFA.trans false = 1 := rfl
        rw [h1, vecMatMul_one, ih]
  induction n with
  | zero =>
      simp only [List.replicate_zero, List.append_nil, hfalse, pow_zero]
      simp [decayTruePFA]
  | succ n ih =>
      rw [List.replicate_succ', ← List.append_assoc, PFA.dist_append_singleton]
      simp only [vecMatMul, Fin.sum_univ_two]
      have h00 : decayTruePFA.trans true 0 0 = 1 / 2 := by simp [decayTruePFA]
      have h10 : decayTruePFA.trans true 1 0 = 0 := by simp [decayTruePFA]
      rw [h00, h10, ih, pow_succ]
      ring

/-- Explicit 4-state rational-weight `PFA` (convex combination of `decayFalsePFA` and
`decayTruePFA` with weight `1 / 2`) whose rational cut-point `λ = 1 / 2` language is non-regular. -/
noncomputable def rationalNonRegPFA : PFA 4 Bool :=
  convexCombPFA decayFalsePFA decayTruePFA (1 / 2) (by norm_num) (by norm_num)

/-- Exact acceptance probability of `rationalNonRegPFA` on `false^m ++ true^n`:
`1 / 2 + ((1 / 2)^n - (1 / 2)^m) / 2`. -/
theorem rationalNonRegPFA_acceptProb (m n : ℕ) :
    rationalNonRegPFA.acceptProb (List.replicate m false ++ List.replicate n true) =
      1 / 2 + ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m) / 2 := by
  unfold rationalNonRegPFA
  rw [convexCombPFA_acceptProb]
  have h1 : decayFalsePFA.acceptProb (List.replicate m false ++ List.replicate n true) =
      1 - (1 / 2 : ℝ) ^ m := by
    have hsum :
        decayFalsePFA.dist (List.replicate m false ++ List.replicate n true) 0 +
        decayFalsePFA.dist (List.replicate m false ++ List.replicate n true) 1 = 1 := by
      simpa [Fin.sum_univ_two] using
        (decayFalsePFA.dist_stoch (List.replicate m false ++ List.replicate n true)).2
    have h0 := decayFalsePFA_dist m n
    have hacc1 : decayFalsePFA.acceptProb (List.replicate m false ++ List.replicate n true) =
        decayFalsePFA.dist (List.replicate m false ++ List.replicate n true) 1 := by
      change ∑ i ∈ ({1} : Finset (Fin 2)),
        decayFalsePFA.dist (List.replicate m false ++ List.replicate n true) i = _
      simp
    rw [hacc1]
    linarith
  have h2 : decayTruePFA.acceptProb (List.replicate m false ++ List.replicate n true) =
      (1 / 2 : ℝ) ^ n := by
    have hacc0 : decayTruePFA.acceptProb (List.replicate m false ++ List.replicate n true) =
        decayTruePFA.dist (List.replicate m false ++ List.replicate n true) 0 := by
      change ∑ i ∈ ({0} : Finset (Fin 2)),
        decayTruePFA.dist (List.replicate m false ++ List.replicate n true) i = _
      simp
    rw [hacc0]
    exact decayTruePFA_dist m n
  rw [h1, h2]
  ring

/-- **Explicit Concrete Rational-Cut-Point (`λ = 1 / 2`) Non-Regular Witness:**
`rationalNonRegPFA` accepts `false^m ++ true^n` at cut-point `λ = 1 / 2` iff `n < m`, hence
`cutPointLang rationalNonRegPFA (1 / 2)` is non-regular. -/
theorem rationalNonRegPFA_nonregular :
    (∀ m n : ℕ,
      (List.replicate m false ++ List.replicate n true ∈ cutPointLang rationalNonRegPFA (1 / 2)) ↔
        n < m) ∧
    ¬ (cutPointLang rationalNonRegPFA (1 / 2)).IsRegular := by
  have hmem : ∀ m n : ℕ,
      (List.replicate m false ++ List.replicate n true ∈ cutPointLang rationalNonRegPFA (1 / 2)) ↔
        n < m := by
    intro m n
    rw [mem_cutPointLang, rationalNonRegPFA_acceptProb]
    constructor
    · intro hlt
      have hpow : (1 / 2 : ℝ) ^ m < (1 / 2 : ℝ) ^ n := by linarith
      by_contra hnot
      have hle : m ≤ n := Nat.le_of_not_lt hnot
      have hge : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hle
      linarith
    · intro hlt
      have hpow : (1 / 2 : ℝ) ^ m < (1 / 2 : ℝ) ^ n :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
      linarith
  refine ⟨hmem, ?_⟩
  refine not_regular_of_infinite_mn (fun m => List.replicate m false) fun r s hrs => ?_
  refine ⟨List.replicate r true, ?_⟩
  rw [hmem r r, hmem s r]
  constructor
  · intro hr; omega
  · intro hns; exact False.elim (hns hrs)

/-- **Flagship Theorem 2 (`rabin63_nonregular_cutpoint_separation`):**
Unites Rabin's non-regularity and uncountability theorem:
1. Exact closed-form dyadic expansion of `binaryFracPFA`,
2. Distinct cut-points in `(0, 1)` yield distinct languages (uncountable family vs. countable
   `REG`), forcing non-regular cut-point languages unconditionally,
3. Explicit concrete 2-state lacunary non-regular witness, and
4. Explicit concrete 4-state rational-weight, rational-cut-point (`λ = 1 / 2`) non-regular
   witness. -/
theorem rabin63_nonregular_cutpoint_separation :
    (∀ w : List Bool, binaryFracPFA.acceptProb w =
      ∑ i : Fin w.length, if w[w.length - 1 - i.1] then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) ∧
    (∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 →
      cutPointLang binaryFracPFA lam₁ ≠ cutPointLang binaryFracPFA lam₂) ∧
    ¬ ((fun lam : ℝ => cutPointLang binaryFracPFA lam) '' Set.Ioo (0 : ℝ) 1).Countable ∧
    ({ L : Language Bool | L.IsRegular } : Set (Language Bool)).Countable ∧
    (0 < lacunaryCutPoint ∧ lacunaryCutPoint < 1 ∧
      ¬ (cutPointLang binaryFracPFA lacunaryCutPoint).IsRegular) ∧
    ¬ (cutPointLang rationalNonRegPFA (1 / 2)).IsRegular :=
  ⟨binaryFracPFA_acceptProb_closed_form,
   fun _ _ h0 hlt h1 heq => ne_of_lt hlt
     (binaryFracPFA_cutPointLang_injective_on_Icc ⟨le_of_lt h0, le_of_lt (lt_trans hlt h1)⟩
       ⟨le_of_lt (lt_trans h0 hlt), le_of_lt h1⟩ heq),
   binaryFracPFA_cutPointLang_uncountable,
   regular_languages_countable Bool,
   binaryFracPFA_lacunary_nonregular,
   rationalNonRegPFA_nonregular.2⟩

/-! ## Section 4: Dobrushin Contraction and Rabin's Stability Theorem (Theorem 4) -/

/-- A row-stochastic matrix `M` has Dobrushin contraction factor at most `α` iff the total
variation distance between any two rows is at most `α`:
`(1 / 2) * ∑_j |M_{i₁, j} - M_{i₂, j}| ≤ α`. -/
def IsDobrushinContractive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Prop :=
  ∀ i₁ i₂ : Fin n, (1 / 2 : ℝ) * ∑ j : Fin n, |M i₁ j - M i₂ j| ≤ α

/-- A `PFA` is `γ`-actual (Rabin 1963: strictly positive transition entries) iff `γ > 0` and
every entry of every transition matrix is at least `γ`. -/
def IsActualPFA {n : ℕ} {α : Type} (A : PFA n α) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ (a : α) (i j : Fin n), γ ≤ A.trans a i j

/-- Every row-stochastic matrix with entries bounded below by `γ ≥ 0` is Dobrushin-contractive
with factor `1 - n * γ`. -/
theorem actual_matrix_dobrushin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsRowStochastic M) {γ : ℝ} (hγ : ∀ i j, γ ≤ M i j) :
    IsDobrushinContractive M (1 - (n : ℝ) * γ) := by
  intro i₁ i₂
  have hpt : ∀ j : Fin n, |M i₁ j - M i₂ j| = M i₁ j + M i₂ j - 2 * min (M i₁ j) (M i₂ j) := by
    intro j
    rw [min_def]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  have hmin : (n : ℝ) * γ ≤ ∑ j : Fin n, min (M i₁ j) (M i₂ j) := by
    calc
      (n : ℝ) * γ = ∑ _j : Fin n, γ := by simp
      _ ≤ ∑ j : Fin n, min (M i₁ j) (M i₂ j) :=
            Finset.sum_le_sum fun j _ => le_min (hγ i₁ j) (hγ i₂ j)
  have hsum : ∑ j : Fin n, |M i₁ j - M i₂ j| = 2 - 2 * ∑ j : Fin n, min (M i₁ j) (M i₂ j) := by
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hM.2 i₁, hM.2 i₂]
    ring
  linarith

/-- For a `γ`-actual `n`-state `PFA`, the contraction factor `1 - n * γ` lies in `[0, 1)`. -/
theorem actual_contraction_bounds {n : ℕ} {α : Type} (A : PFA n α) {γ : ℝ}
    (hact : IsActualPFA A γ) (a : α) :
    0 ≤ 1 - (n : ℝ) * γ ∧ 1 - (n : ℝ) * γ < 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr A.states_pos
  have hne : Nonempty (Fin n) := ⟨⟨0, A.states_pos⟩⟩
  obtain ⟨i₀⟩ := hne
  have hle1 : (n : ℝ) * γ ≤ 1 := by
    calc
      (n : ℝ) * γ = ∑ _j : Fin n, γ := by simp
      _ ≤ ∑ j : Fin n, A.trans a i₀ j := Finset.sum_le_sum fun j _ => hact.2 a i₀ j
      _ = 1 := (A.trans_stoch a).2 i₀
  exact ⟨by linarith, by nlinarith [hact.1]⟩

/-- **Dobrushin `L₁`-Contraction Theorem (`dobrushin_l1_contraction`):**
If `M` is Dobrushin-contractive with factor `α ≥ 0` and `u, v : Fin n → ℝ` have equal coordinate
sums (`∑ u_i = ∑ v_i`, e.g., any two probability distributions), then
`l1Dist (vecMatMul u M) (vecMatMul v M) ≤ α * l1Dist u v`. -/
theorem dobrushin_l1_contraction {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    (hD : IsDobrushinContractive M α) {u v : Fin n → ℝ} (hsum : ∑ i, u i = ∑ i, v i) :
    l1Dist (vecMatMul u M) (vecMatMul v M) ≤ α * l1Dist u v := by
  let d : Fin n → ℝ := fun i => u i - v i
  let dp : Fin n → ℝ := fun i => max (d i) 0
  let dm : Fin n → ℝ := fun i => max (-d i) 0
  have hd_sub : ∀ i, d i = dp i - dm i := by
    intro i; simp only [dp, dm, max_def]; split_ifs <;> linarith
  have hd_abs : ∀ i, |d i| = dp i + dm i := by
    intro i
    simp only [dp, dm, max_def]
    split_ifs with h1 h2
    · have : d i = 0 := by linarith
      rw [this]; simp
    · rw [abs_of_nonpos h1]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
    · linarith
  have hd_sum : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, hsum, sub_self]
  let S : ℝ := ∑ i, dp i
  have hS_eq : ∑ i, dm i = S := by
    have h0 : ∑ i, (dp i - dm i) = 0 := by
      rw [← hd_sum]; exact Finset.sum_congr rfl fun i _ => (hd_sub i).symm
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have hS_l1 : l1Dist u v = 2 * S := by
    have : l1Dist u v = ∑ i, (dp i + dm i) := by
      simp only [l1Dist]
      exact Finset.sum_congr rfl fun i _ => hd_abs i
    rw [this, Finset.sum_add_distrib, hS_eq]
    ring
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => le_max_right _ _
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hl10 : l1Dist u v = 0 := by linarith
    have huv : u = v := (l1Dist_eq_zero_iff u v).mp hl10
    subst huv
    simp
  · have hcoord : ∀ j : Fin n,
        vecMatMul u M j - vecMatMul v M j =
          (1 / S) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, dp i₁ * dm i₂ * (M i₁ j - M i₂ j) := by
      intro j
      rw [vecMatMul_sub]
      have hexp :
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, dp i₁ * dm i₂ * (M i₁ j - M i₂ j) =
            S * ∑ i : Fin n, (dp i - dm i) * M i j := by
        have h1 : ∀ i₁ i₂ : Fin n,
            dp i₁ * dm i₂ * (M i₁ j - M i₂ j) =
              dp i₁ * M i₁ j * dm i₂ - dp i₁ * (dm i₂ * M i₂ j) := by
          intro i₁ i₂; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hS_eq, ← Finset.sum_mul]
        have hS_def : ∑ x : Fin n, dp x = S := rfl
        rw [hS_def]
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
        ring
      rw [hexp]
      have hrewrite : ∑ i : Fin n, (u i - v i) * M i j = ∑ i : Fin n, (dp i - dm i) * M i j :=
        Finset.sum_congr rfl fun i _ => by rw [← hd_sub i]
      rw [hrewrite]
      have hSne : S ≠ 0 := ne_of_gt hSpos
      field_simp
    calc
      l1Dist (vecMatMul u M) (vecMatMul v M)
          = ∑ j : Fin n, |(1 / S) *
              ∑ i₁ : Fin n, ∑ i₂ : Fin n, dp i₁ * dm i₂ * (M i₁ j - M i₂ j)| := by
            simp only [l1Dist]; exact Finset.sum_congr rfl fun j _ => congrArg abs (hcoord j)
      _ = (1 / S) * ∑ j : Fin n,
              |∑ i₁ : Fin n, ∑ i₂ : Fin n, dp i₁ * dm i₂ * (M i₁ j - M i₂ j)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / S)]
      _ ≤ (1 / S) * ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
              dp i₁ * dm i₂ * |M i₁ j - M i₂ j| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₁ _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₂ _ => ?_)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))]
      _ = (1 / S) * ∑ i₁ : Fin n, ∑ i₂ : Fin n,
              dp i₁ * dm i₂ * ∑ j : Fin n, |M i₁ j - M i₂ j| := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            rw [Finset.mul_sum]
      _ ≤ (1 / S) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, dp i₁ * dm i₂ * (2 * α) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₁ _ =>
              Finset.sum_le_sum fun i₂ _ => ?_) (by positivity)
            have h2α : ∑ j : Fin n, |M i₁ j - M i₂ j| ≤ 2 * α := by linarith [hD i₁ i₂]
            exact mul_le_mul_of_nonneg_left h2α (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = α * l1Dist u v := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hS_eq]
            have hS_def : ∑ x : Fin n, dp x = S := rfl
            rw [← Finset.sum_mul, hS_def, hS_l1]
            have hSne : S ≠ 0 := ne_of_gt hSpos
            field_simp

/-- Uniform-in-length `L₁` perturbation bound for Dobrushin-contractive `PFA`s:
if `A` has contraction factor `α ∈ [0, 1)`, initial `L₁` drift `≤ ε₀`, and per-symbol row-`L₁`
matrix drift `≤ ε`, then `l1Dist (A'.dist w) (A.dist w) ≤ ε₀ + ε / (1 - α)` for ALL words `w`. -/
theorem rabin63_dist_perturbation_bound {n : ℕ} {α : Type} (A A' : PFA n α)
    {c ε₀ ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hD : ∀ a : α, IsDobrushinContractive (A.trans a) c)
    (hε₀ : 0 ≤ ε₀) (hinit : l1Dist A'.init A.init ≤ ε₀)
    (hε : 0 ≤ ε)
    (hmat : ∀ (a : α) (i : Fin n), ∑ j : Fin n, |A'.trans a i j - A.trans a i j| ≤ ε)
    (w : List α) :
    l1Dist (A'.dist w) (A.dist w) ≤ ε₀ + ε / (1 - c) := by
  induction w using List.reverseRecOn with
  | nil =>
      simp only [PFA.dist_nil]
      have hdiv : 0 ≤ ε / (1 - c) := div_nonneg hε (by linarith)
      linarith
  | append_singleton w a ih =>
      rw [PFA.dist_append_singleton, PFA.dist_append_singleton]
      have htri := l1Dist_triangle
        (vecMatMul (A'.dist w) (A'.trans a))
        (vecMatMul (A'.dist w) (A.trans a))
        (vecMatMul (A.dist w) (A.trans a))
      have h1 : l1Dist (vecMatMul (A'.dist w) (A'.trans a))
          (vecMatMul (A'.dist w) (A.trans a)) ≤ ε := by
        calc
          l1Dist (vecMatMul (A'.dist w) (A'.trans a)) (vecMatMul (A'.dist w) (A.trans a))
              = ∑ j : Fin n, |∑ i : Fin n, A'.dist w i * (A'.trans a i j - A.trans a i j)| := by
                simp only [l1Dist, vecMatMul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_sub_distrib]
                exact congrArg abs (Finset.sum_congr rfl fun i _ => (mul_sub ..).symm)
          _ ≤ ∑ j : Fin n, ∑ i : Fin n, A'.dist w i * |A'.trans a i j - A.trans a i j| := by
                refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_of_nonneg ((A'.dist_stoch w).1 i)]
          _ = ∑ i : Fin n, A'.dist w i * ∑ j : Fin n, |A'.trans a i j - A.trans a i j| := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
          _ ≤ ∑ i : Fin n, A'.dist w i * ε :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left (hmat a i) ((A'.dist_stoch w).1 i)
          _ = ε := by
                rw [← Finset.sum_mul, (A'.dist_stoch w).2, one_mul]
      have h2 : l1Dist (vecMatMul (A'.dist w) (A.trans a))
          (vecMatMul (A.dist w) (A.trans a)) ≤ c * l1Dist (A'.dist w) (A.dist w) := by
        have hsum : ∑ i, A'.dist w i = ∑ i, A.dist w i := by
          rw [(A'.dist_stoch w).2, (A.dist_stoch w).2]
        exact dobrushin_l1_contraction (hD a) hsum
      have halg : ε + c * (ε₀ + ε / (1 - c)) ≤ ε₀ + ε / (1 - c) := by
        have h1c : 1 - c ≠ 0 := by linarith
        have hfrac : ε + c * (ε / (1 - c)) = ε / (1 - c) := by
          field_simp
          ring
        nlinarith
      have hcmul : c * l1Dist (A'.dist w) (A.dist w) ≤ c * (ε₀ + ε / (1 - c)) :=
        mul_le_mul_of_nonneg_left ih hc0
      linarith

/-- **Rabin's Stability Theorem (Rabin 1963, Theorem 4 — General Dobrushin Form):**
If `A` is Dobrushin-contractive with factor `c ∈ [0, 1)` and has a `δ`-isolated cut-point `λ`,
then any stochastic perturbation `A'` (with the same accepting set) satisfying
`(1 / 2) * (ε₀ + ε / (1 - c)) < δ` satisfies `|A'.acceptProb w - A.acceptProb w| < δ` for all
words `w` and therefore recognizes the exact same cut-point language:
`cutPointLang A' lam = cutPointLang A lam`. -/
theorem rabin63_stability_theorem {n : ℕ} {α : Type} (A A' : PFA n α)
    {lam δ c ε₀ ε : ℝ}
    (hiso : IsIsolatedCutPoint A lam δ)
    (hacc : A'.accept = A.accept)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hD : ∀ a : α, IsDobrushinContractive (A.trans a) c)
    (hε₀ : 0 ≤ ε₀) (hinit : l1Dist A'.init A.init ≤ ε₀)
    (hε : 0 ≤ ε)
    (hmat : ∀ (a : α) (i : Fin n), ∑ j : Fin n, |A'.trans a i j - A.trans a i j| ≤ ε)
    (hsmall : (1 / 2 : ℝ) * (ε₀ + ε / (1 - c)) < δ) :
    (∀ w : List α, |A'.acceptProb w - A.acceptProb w| < δ) ∧
    cutPointLang A' lam = cutPointLang A lam := by
  have hprob : ∀ w : List α, |A'.acceptProb w - A.acceptProb w| < δ := by
    intro w
    have hsum : ∑ i, A'.dist w i = ∑ i, A.dist w i := by
      rw [(A'.dist_stoch w).2, (A.dist_stoch w).2]
    have htv : |A'.acceptProb w - A.acceptProb w| ≤
        (1 / 2 : ℝ) * l1Dist (A'.dist w) (A.dist w) := by
      unfold PFA.acceptProb
      rw [hacc]
      exact abs_sum_sub_le_half_l1Dist hsum A.accept
    have hdist := rabin63_dist_perturbation_bound A A' hc0 hc1 hD hε₀ hinit hε hmat w
    linarith
  refine ⟨hprob, ?_⟩
  ext w
  simp only [mem_cutPointLang]
  have hpw := hprob w
  have hisow := hiso.2 w
  rw [abs_lt] at hpw
  rcases lt_or_ge lam (A.acceptProb w) with hgt | hle
  · have h1 : δ ≤ A.acceptProb w - lam := by rwa [abs_of_pos (by linarith)] at hisow
    constructor
    · intro _; exact hgt
    · intro _; linarith
  · have h2 : δ ≤ lam - A.acceptProb w := by
      rw [abs_of_nonpos (by linarith)] at hisow; linarith
    constructor
    · intro h'; linarith
    · intro h'; linarith

/-- **Rabin's Actual-Automaton Stability Corollary:**
For a `γ`-actual (`M(a)_{ij} ≥ γ > 0`) `PFA` with `δ`-isolated cut-point `λ`, ANY entrywise
perturbation `|M'(a)_{ij} - M(a)_{ij}| ≤ ε_entry` with `ε_entry < 2 * δ * γ` (independent of
the state count `n`!) and identical initial distribution and accepting states preserves
`cutPointLang A' lam = cutPointLang A lam` across all words of arbitrary length. -/
theorem rabin63_actual_stability_theorem {n : ℕ} {α : Type} (A A' : PFA n α)
    {lam δ γ ε_entry : ℝ}
    (hiso : IsIsolatedCutPoint A lam δ)
    (hact : IsActualPFA A γ)
    (hinit : A'.init = A.init)
    (hacc : A'.accept = A.accept)
    (hmat : ∀ (a : α) (i j : Fin n), |A'.trans a i j - A.trans a i j| ≤ ε_entry)
    (hsmall : ε_entry < 2 * δ * γ) :
    cutPointLang A' lam = cutPointLang A lam := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    have hcb := actual_contraction_bounds A hact a₀
    have hD : ∀ a : α, IsDobrushinContractive (A.trans a) (1 - (n : ℝ) * γ) :=
      fun a => actual_matrix_dobrushin (A.trans_stoch a) (hact.2 a)
    have hinit_l1 : l1Dist A'.init A.init ≤ 0 := by rw [hinit, l1Dist_self]
    have hrow : ∀ (a : α) (i : Fin n),
        ∑ j : Fin n, |A'.trans a i j - A.trans a i j| ≤ (n : ℝ) * ε_entry := by
      intro a i
      calc
        ∑ j : Fin n, |A'.trans a i j - A.trans a i j|
            ≤ ∑ _j : Fin n, ε_entry := Finset.sum_le_sum fun j _ => hmat a i j
        _ = (n : ℝ) * ε_entry := by simp
    have hsmall' : (1 / 2 : ℝ) * (0 + ((n : ℝ) * ε_entry) / (1 - (1 - (n : ℝ) * γ))) < δ := by
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr A.states_pos
      have hγ : 0 < γ := hact.1
      have hsimp : (1 / 2 : ℝ) * (0 + ((n : ℝ) * ε_entry) / (1 - (1 - (n : ℝ) * γ))) =
          ε_entry / (2 * γ) := by
        have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn
        have hne_g : γ ≠ 0 := ne_of_gt hγ
        field_simp
        ring
      rw [hsimp, div_lt_iff₀ (by linarith)]
      linarith
    have hε_nonneg : 0 ≤ (n : ℝ) * ε_entry := by
      have h0 := hmat a₀ ⟨0, A.states_pos⟩ ⟨0, A.states_pos⟩
      have hεe : 0 ≤ ε_entry := le_trans (abs_nonneg _) h0
      exact mul_nonneg (Nat.cast_nonneg n) hεe
    exact (rabin63_stability_theorem A A' hiso hacc hcb.1 hcb.2 hD
      (le_refl 0) hinit_l1 hε_nonneg hrow hsmall').2
  · ext w
    cases w with
    | nil =>
        simp only [mem_cutPointLang, PFA.acceptProb, PFA.dist_nil, hinit, hacc]
    | cons a _ =>
        exact False.elim (hα ⟨a⟩)

/-! ## Section 5: Sharpness Counterexample (Non-Scrambling Instability) & Kernel Witnesses -/

/-- The 2-state identity `PFA` over `Unit` (`init = (1, 0)`, `M(()) = I`, `accept = {0}`), which
is non-scrambling (`α = 1`) and accepts every word with probability `1`. -/
noncomputable def idPFA : PFA 2 Unit where
  init := ![1, 0]
  init_stoch := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
  trans := fun _ => 1
  trans_stoch := fun _ => stochastic_one 2
  accept := {0}

/-- Perturbed version of `idPFA` leaking probability mass `ε ∈ (0, 1)` from state `0` to the
rejecting sink state `1` at every step. -/
noncomputable def perturbedIdPFA (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : PFA 2 Unit where
  init := ![1, 0]
  init_stoch := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
  trans := fun _ => ![![1 - ε, ε], ![0, 1]]
  trans_stoch := fun _ => by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · intro i; fin_cases i <;> rw [Fin.sum_univ_two] <;> simp
  accept := {0}

/-- **Sharpness of Scrambling (`rabin63_nonscrambling_instability`):**
`idPFA` has a maximally `(1 / 2)`-isolated cut-point at `λ = 1 / 2`, yet for EVERY `ε ∈ (0, 1)`
an entrywise `ε`-perturbation `perturbedIdPFA ε` flips the acceptance of sufficiently long words
`()^k`, changing the cut-point language. -/
theorem rabin63_nonscrambling_instability :
    IsIsolatedCutPoint idPFA (1 / 2) (1 / 2) ∧
    ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1),
      (∀ (a : Unit) (i j : Fin 2),
        |(perturbedIdPFA ε h0 h1).trans a i j - idPFA.trans a i j| ≤ ε) ∧
      cutPointLang (perturbedIdPFA ε h0 h1) (1 / 2) ≠ cutPointLang idPFA (1 / 2) := by
  have hid_dist : ∀ w : List Unit, idPFA.dist w = ![1, 0] := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w _ ih =>
        rw [PFA.dist_append_singleton]
        change vecMatMul (idPFA.dist w) 1 = ![1, 0]
        rw [vecMatMul_one, ih]
  have hid_prob : ∀ w : List Unit, idPFA.acceptProb w = 1 := by
    intro w
    change ∑ i ∈ ({0} : Finset (Fin 2)), idPFA.dist w i = 1
    rw [Finset.sum_singleton, hid_dist w]
    rfl
  refine ⟨⟨by norm_num, fun w => by rw [hid_prob w]; norm_num⟩, fun ε h0 h1 => ?_⟩
  constructor
  · intro _ i j
    fin_cases i <;> fin_cases j <;>
      simp [perturbedIdPFA, idPFA, abs_of_pos h0, le_of_lt h0]
  · have hpert : ∀ k : ℕ,
        (perturbedIdPFA ε h0 h1).acceptProb (List.replicate k ()) = (1 - ε) ^ k := by
      intro k
      have hdist0 : (perturbedIdPFA ε h0 h1).dist (List.replicate k ()) 0 = (1 - ε) ^ k := by
        induction k with
        | zero => simp [perturbedIdPFA]
        | succ k ih =>
            rw [List.replicate_succ', PFA.dist_append_singleton]
            simp only [vecMatMul, Fin.sum_univ_two]
            have h00 : (perturbedIdPFA ε h0 h1).trans () 0 0 = 1 - ε := by simp [perturbedIdPFA]
            have h10 : (perturbedIdPFA ε h0 h1).trans () 1 0 = 0 := by simp [perturbedIdPFA]
            rw [h00, h10, ih, pow_succ]
            ring
      change ∑ i ∈ ({0} : Finset (Fin 2)),
        (perturbedIdPFA ε h0 h1).dist (List.replicate k ()) i = (1 - ε) ^ k
      rw [Finset.sum_singleton]
      exact hdist0
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 - ε < 1)
    intro heq
    have hin : List.replicate k () ∈ cutPointLang idPFA (1 / 2) := by
      rw [mem_cutPointLang, hid_prob]; norm_num
    rw [← heq, mem_cutPointLang, hpert k] at hin
    linarith

/-- Concrete 2-state `(1 / 6)`-isolated, `(1 / 4)`-actual `PFA` over `Bool` recognizing
`{ w | w.getLast? = some true }` at cut-point `λ = 1 / 2`. -/
noncomputable def isolatedWitnessPFA : PFA 2 Bool where
  init := ![3 / 4, 1 / 4]
  init_stoch := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
  trans := fun b =>
    if b then ![![(1 / 4 : ℝ), 3 / 4], ![1 / 3, 2 / 3]]
    else ![![(3 / 4 : ℝ), 1 / 4], ![2 / 3, 1 / 3]]
  trans_stoch := fun b => by
    cases b
    · constructor
      · intro i j; fin_cases i <;> fin_cases j <;> norm_num
      · intro i; fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num
    · constructor
      · intro i j; fin_cases i <;> fin_cases j <;> norm_num
      · intro i; fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num
  accept := {1}

/-- Kernel-checked verification of `isolatedWitnessPFA`: `(1 / 6)`-isolated at `λ = 1 / 2`,
`(1 / 4)`-actual, Dobrushin-contractive with factor `1 / 12`, and exact cut-point language
`{ w | w.getLast? = some true }`. -/
theorem isolatedWitnessPFA_verified :
    IsIsolatedCutPoint isolatedWitnessPFA (1 / 2) (1 / 6) ∧
    IsActualPFA isolatedWitnessPFA (1 / 4) ∧
    (∀ b : Bool, IsDobrushinContractive (isolatedWitnessPFA.trans b) (1 / 12)) ∧
    cutPointLang isolatedWitnessPFA (1 / 2) = { w : List Bool | w.getLast? = some true } := by
  have hbounds : ∀ w : List Bool,
      (w.getLast? = some true → (2 / 3 : ℝ) ≤ isolatedWitnessPFA.acceptProb w) ∧
      (w.getLast? ≠ some true → isolatedWitnessPFA.acceptProb w ≤ (1 / 3 : ℝ)) := by
    intro w
    cases w using List.reverseRecOn with
    | nil =>
        have h0 : isolatedWitnessPFA.acceptProb [] = 1 / 4 := by
          simp [PFA.acceptProb, isolatedWitnessPFA]
        constructor
        · intro h; simp at h
        · intro _; linarith
    | append_singleton u b =>
        have hst := isolatedWitnessPFA.dist_stoch u
        have h0 : 0 ≤ isolatedWitnessPFA.dist u 0 := hst.1 0
        have h1 : 0 ≤ isolatedWitnessPFA.dist u 1 := hst.1 1
        have hsum : isolatedWitnessPFA.dist u 0 + isolatedWitnessPFA.dist u 1 = 1 := by
          simpa [Fin.sum_univ_two] using hst.2
        have hprob : isolatedWitnessPFA.acceptProb (u ++ [b]) =
            vecMatMul (isolatedWitnessPFA.dist u) (isolatedWitnessPFA.trans b) 1 := by
          rw [PFA.acceptProb, PFA.dist_append_singleton]
          simp [isolatedWitnessPFA]
        cases b
        · have hval : isolatedWitnessPFA.acceptProb (u ++ [false]) =
              isolatedWitnessPFA.dist u 0 * (1 / 4) + isolatedWitnessPFA.dist u 1 * (1 / 3) := by
            rw [hprob]; simp [vecMatMul, Fin.sum_univ_two, isolatedWitnessPFA]
          constructor
          · intro h; simp at h
          · intro _; linarith
        · have hval : isolatedWitnessPFA.acceptProb (u ++ [true]) =
              isolatedWitnessPFA.dist u 0 * (3 / 4) + isolatedWitnessPFA.dist u 1 * (2 / 3) := by
            rw [hprob]; simp [vecMatMul, Fin.sum_univ_two, isolatedWitnessPFA]
          constructor
          · intro _; linarith
          · intro h; simp at h
  refine ⟨⟨by norm_num, fun w => ?_⟩, ⟨by norm_num, fun b i j => ?_⟩, fun b i₁ i₂ => ?_, ?_⟩
  · by_cases h : w.getLast? = some true
    · have hge := (hbounds w).1 h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hle := (hbounds w).2 h
      rw [abs_of_nonpos (by linarith)]; linarith
  · cases b <;> fin_cases i <;> fin_cases j <;> simp [isolatedWitnessPFA] <;> norm_num
  · cases b <;> fin_cases i₁ <;> fin_cases i₂ <;>
      rw [Fin.sum_univ_two] <;> simp [isolatedWitnessPFA] <;> norm_num
  · ext w
    rw [mem_cutPointLang]
    change (1 / 2 : ℝ) < isolatedWitnessPFA.acceptProb w ↔ w.getLast? = some true
    constructor
    · intro hlt
      by_contra hne
      have hle := (hbounds w).2 hne
      linarith
    · intro hEq
      have hge := (hbounds w).1 hEq
      linarith

/-- Kernel-checked exact rational evaluations of `binaryFracPFA` on `[]`, `[0]`, `[1]`, `[0, 1]`,
`[1, 0]`, `[1, 1]` (`0, 0, 1/2, 1/2, 1/4, 3/4`) proved directly by algebraic reduction. -/
theorem binaryFracPFA_concrete_evaluations :
    binaryFracPFA.acceptProb [] = 0 ∧
    binaryFracPFA.acceptProb [false] = 0 ∧
    binaryFracPFA.acceptProb [true] = 1 / 2 ∧
    binaryFracPFA.acceptProb [false, true] = 1 / 2 ∧
    binaryFracPFA.acceptProb [true, false] = 1 / 4 ∧
    binaryFracPFA.acceptProb [true, true] = 3 / 4 := by
  have h0 : binaryFracPFA.acceptProb [] = 0 := binaryFracPFA_acceptProb_nil
  have h1 : binaryFracPFA.acceptProb [false] = 0 := by
    simpa [h0] using binaryFracPFA_acceptProb_append_singleton [] false
  have h2 : binaryFracPFA.acceptProb [true] = 1 / 2 := by
    simpa [h0] using binaryFracPFA_acceptProb_append_singleton [] true
  have h3 : binaryFracPFA.acceptProb [false, true] = 1 / 2 := by
    have := binaryFracPFA_acceptProb_append_singleton [false] true
    simpa [h1] using this
  have h4 : binaryFracPFA.acceptProb [true, false] = 1 / 4 := by
    have hstep : binaryFracPFA.acceptProb [true, false] =
        (binaryFracPFA.acceptProb [true] + 0) / 2 := by
      simpa using binaryFracPFA_acceptProb_append_singleton [true] false
    rw [h2] at hstep
    linarith
  have h5 : binaryFracPFA.acceptProb [true, true] = 3 / 4 := by
    have hstep : binaryFracPFA.acceptProb [true, true] =
        (binaryFracPFA.acceptProb [true] + 1) / 2 := by
      simpa using binaryFracPFA_acceptProb_append_singleton [true] true
    rw [h2] at hstep
    linarith
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- **Flagship Theorem 3 (`rabin63_stability_and_witnesses`):**
Unites Rabin's Stability Theorem (general Dobrushin and `γ`-actual forms), sharpness of
scrambling (`idPFA` vs. `perturbedIdPFA`), kernel-verified concrete evaluations of
`binaryFracPFA`, and the concrete 2-state `(1 / 6)`-isolated `(1 / 4)`-actual `PFA`. -/
theorem rabin63_stability_and_witnesses :
    (∀ {n : ℕ} {α : Type} (A A' : PFA n α) {lam δ γ ε_entry : ℝ},
      IsIsolatedCutPoint A lam δ → IsActualPFA A γ →
      A'.init = A.init → A'.accept = A.accept →
      (∀ (a : α) (i j : Fin n), |A'.trans a i j - A.trans a i j| ≤ ε_entry) →
      ε_entry < 2 * δ * γ →
      cutPointLang A' lam = cutPointLang A lam) ∧
    (IsIsolatedCutPoint idPFA (1 / 2) (1 / 2) ∧
      ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1),
        (∀ (a : Unit) (i j : Fin 2),
          |(perturbedIdPFA ε h0 h1).trans a i j - idPFA.trans a i j| ≤ ε) ∧
        cutPointLang (perturbedIdPFA ε h0 h1) (1 / 2) ≠ cutPointLang idPFA (1 / 2)) ∧
    (binaryFracPFA.acceptProb [] = 0 ∧
      binaryFracPFA.acceptProb [false] = 0 ∧
      binaryFracPFA.acceptProb [true] = 1 / 2 ∧
      binaryFracPFA.acceptProb [false, true] = 1 / 2 ∧
      binaryFracPFA.acceptProb [true, false] = 1 / 4 ∧
      binaryFracPFA.acceptProb [true, true] = 3 / 4) ∧
    (IsIsolatedCutPoint isolatedWitnessPFA (1 / 2) (1 / 6) ∧
      IsActualPFA isolatedWitnessPFA (1 / 4) ∧
      (∀ b : Bool, IsDobrushinContractive (isolatedWitnessPFA.trans b) (1 / 12)) ∧
      cutPointLang isolatedWitnessPFA (1 / 2) = { w : List Bool | w.getLast? = some true }) :=
  ⟨@rabin63_actual_stability_theorem,
   rabin63_nonscrambling_instability,
   binaryFracPFA_concrete_evaluations,
   isolatedWitnessPFA_verified⟩

end PNP.Rabin63NonRegularAndStabilityTheorem
