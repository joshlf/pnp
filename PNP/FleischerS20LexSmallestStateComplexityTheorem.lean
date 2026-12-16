/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FleischerS20LexSmallestFactorCore
import PNP.KutribMW24UnaryXNFADeterminizationCore
import PNP.KutribMW24NFAtoXNFAHankelTheorem
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight State Complexity of `S(L)` and `B(L)` (Fleischer & Shallit 2020, Section 3)

This module proves the repaired Lemma 7 Myhill–Nerode upper bound, Theorem 8, Theorem 9, and
Corollaries 10–11 from Section 3 of:
- Lukas Fleischer and Jeffrey Shallit, *The State Complexity of Lexicographically Smallest Words
  and Computing Successors*, DLT 2020 (`doi:10.1007/978-3-030-48516-0_7`), IJFCS 2021
  (`doi:10.1142/s0129054121420028`), `arXiv:2003.08249` (`doi:10.48550/arXiv.2003.08249`).

## Main Contents

1. **Repaired Lemma 7 & 3-Boolean Counterexample (`Section 1`, `[FS20-E4]`):**
   Refutes the paper's 3-boolean activity component on `a^* bbc` (`|z| ≥ 2`) and proves a direct
   Fine–Wilf Myhill–Nerode witness map `Φ` bounding `nerodeIndex (S(L))` by
   `lexSmallestDFABoundCore n = O(n^6 + n^4 · landauF n)` via `Ang87DFAMyhillNerodeCore.minDFA`
   and `KutribMW24UnaryXNFADeterminizationCore.finset_lcm_le_landauF`.
2. **Theorem 8 (`Section 2`):**
   Exact finite DFA upper bound `lexSmallestDFABound n` and pure-`ℕ` subexponential bound
   `(|Q'|^c ≤ 2^n)` for both `S(L)` and (by `OrderDual` symmetry) `B(L)`.
3. **Theorem 9 (`Section 3`, `[FS20-E6]`):**
   Constructs the exact `((k^2 + k + 6) / 2 + ∑_{i < k} p_i)`-state binary witness DFA `thm9DFA k`
   (correcting the paper's `k^2 + ∑ p_i` undercount at `k = 1, 2`), proves every NFA for
   `S(L(thm9DFA k))` requires at least `∏_{i < k} p_i` states, and derives the `n`-state binary
   family bounds `landauG ((n - 3) / 2)`, `2 ^ Nat.sqrt (n / 4)`, and superpolynomial `n ^ c`.
4. **Corollaries 10 & 11 (`Section 4`):**
   Matching upper and lower state-complexity bounds for `S(L)` and `B(L)`.
-/

set_option autoImplicit false

namespace PNP.FleischerS20LexSmallestStateComplexityTheorem

open PNP.Ang87DFAMyhillNerodeCore
open PNP.RS59FiniteAutomataCore
open PNP.FleischerS20LexSmallestFactorCore
open PNP.KutribMW24UnaryXNFADeterminizationCore
open PNP.KutribMW24NFAtoXNFAHankelTheorem

/-! ## Section 1: Repaired Lemma 7 (`[FS20-E4]`) & 3-Boolean Activity Counterexample -/

/-- **Counterexample refuting the paper's 3-boolean activity component in Lemma 7 (`[FS20-E4]`):**
For `t = (ε, a, bbc)` over `{0, 1, 2}` (`|z| = 3 ≥ 2`), the two prefixes `u₁ = a^{20} b` and
`u₂ = a^{20} bb` share the exact same length mod `|y| = 1` and the exact same 3-boolean activity
tuple `(False, True, False)` (neither is a prefix of `a^*`, both are prefixes of `a^* bbc`,
neither belongs to `a^* bbc`), yet appending `c` separates them (`u₁ c ∉ a^* bbc` while
`u₂ c ∈ a^* bbc`). -/
theorem lem7_three_bool_counterexample :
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
      u₂ ++ [2] = t.word 20 := by
  intro t u₁ u₂
  have hrep : repeatWord ([0] : List (Fin 3)) 20 = List.replicate 20 0 := by decide
  have hmem0 : ∀ m (a : Fin 3), a ∈ repeatWord ([0] : List (Fin 3)) m → a = 0 := by
    intro m a ha
    induction m with
    | zero => simp at ha
    | succ m ih =>
        rw [repeatWord_succ, List.mem_append] at ha
        rcases ha with h1 | h2
        · simpa using h1
        · exact ih h2
  have h1_mem : (1 : Fin 3) ∈ u₁ := by simp [u₁]
  have h2_mem : (1 : Fin 3) ∈ u₂ := by simp [u₂]
  have hnot_pre1 : ¬ ∃ m : ℕ, u₁ <+: t.x ++ repeatWord t.y m := by
    rintro ⟨m, hpre⟩
    have := hmem0 m 1 (hpre.subset h1_mem)
    exact (by decide : (1 : Fin 3) ≠ 0) this
  have hnot_pre2 : ¬ ∃ m : ℕ, u₂ <+: t.x ++ repeatWord t.y m := by
    rintro ⟨m, hpre⟩
    have := hmem0 m 1 (hpre.subset h2_mem)
    exact (by decide : (1 : Fin 3) ≠ 0) this
  have hpre1 : u₁ <+: t.word 20 := by
    refine ⟨[1, 2], ?_⟩
    simp [u₁, t, FactorTuple.word]
  have hpre2 : u₂ <+: t.word 20 := by
    refine ⟨[2], ?_⟩
    simp [u₂, t, FactorTuple.word]
  have hnot_eq1 : ∀ m : ℕ, u₁ ≠ t.word m := by
    intro m heq
    have h2in : (2 : Fin 3) ∈ t.word m := by simp [t, FactorTuple.word]
    rw [← heq] at h2in
    simp only [u₁, List.mem_append, List.mem_replicate, List.mem_singleton] at h2in
    rcases h2in with ⟨_, h0⟩ | h1
    · exact (by decide : (2 : Fin 3) ≠ 0) h0
    · exact (by decide : (2 : Fin 3) ≠ 1) h1
  have hnot_eq2 : ∀ m : ℕ, u₂ ≠ t.word m := by
    intro m heq
    have h2in : (2 : Fin 3) ∈ t.word m := by simp [t, FactorTuple.word]
    rw [← heq] at h2in
    simp only [u₂, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at h2in
    rcases h2in with ⟨_, h0⟩ | h1 | h1
    · exact (by decide : (2 : Fin 3) ≠ 0) h0
    · exact (by decide : (2 : Fin 3) ≠ 1) h1
    · exact (by decide : (2 : Fin 3) ≠ 1) h1
  have hnot_ext1 : ∀ m : ℕ, u₁ ++ [2] ≠ t.word m := by
    intro m heq
    have hlen : (u₁ ++ [2]).length = (t.word m).length := congrArg List.length heq
    simp only [u₁, t, FactorTuple.word_length, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] at hlen
    have hm : m = 19 := by omega
    subst hm
    have hbad : u₁ ++ [2] ≠ t.word 19 := by decide
    exact hbad heq
  have hext2 : u₂ ++ [2] = t.word 20 := by decide
  exact ⟨by decide, hnot_pre1, hnot_pre2, ⟨hpre1, hpre2⟩, hnot_eq1, hnot_eq2, hnot_ext1, hext2⟩

/-- Classical Boolean decision function for `lexSmallest L`. -/
noncomputable def lexSmallestBool {α : Type} [LinearOrder α] (L : List α → Prop)
    (w : List α) : Bool := by
  classical
  exact decide (lexSmallest L w)

/-- `lexSmallestBool L w = true` iff `lexSmallest L w`. -/
theorem lexSmallestBool_eq_true_iff {α : Type} [LinearOrder α] (L : List α → Prop) (w : List α) :
    lexSmallestBool L w = true ↔ lexSmallest L w := by
  classical
  simp [lexSmallestBool]

/-- Explicit DFA state-count upper bound for `S(L(M))` when `n = |Q| ≥ 3`:
`1 + (2n^3 + 2n + 1)(3n^3 + 2n + 1) + n(2n^3 + 2n + 1) + n(n^3 + 1) · landauF n`. -/
def lexSmallestDFABoundCore (n : ℕ) : ℕ :=
  1 + (2 * n ^ 3 + 2 * n + 1) * (3 * n ^ 3 + 2 * n + 1) +
    n * (2 * n ^ 3 + 2 * n + 1) + n * (n ^ 3 + 1) * landauF n

/-- General DFA state-count upper bound for `S(L(M))` valid for all `n ≥ 1` (padding `n < 3` to `3`). -/
def lexSmallestDFABound (n : ℕ) : ℕ :=
  lexSmallestDFABoundCore (max n 3)

/-- Polynomial-times-Landau bound: for `n ≥ 3`, `lexSmallestDFABoundCore n ≤ 14 * n ^ 6 * landauF n`. -/
theorem lexSmallestDFABoundCore_le {n : ℕ} (hn : 3 ≤ n) :
    lexSmallestDFABoundCore n ≤ 14 * n ^ 6 * landauF n := by
  unfold lexSmallestDFABoundCore
  have hF : 1 ≤ landauF n := one_le_landauF n
  have hn2 : 9 ≤ n ^ 2 := by nlinarith
  have hn3 : 27 ≤ n ^ 3 := by
    have : n ^ 3 = n * n ^ 2 := by ring
    nlinarith
  have hn4 : n ^ 4 = n ^ 2 * n ^ 2 := by ring
  have hn6 : n ^ 6 = n ^ 3 * n ^ 3 := by ring
  have hn6_4 : n ^ 6 = n ^ 2 * n ^ 4 := by ring
  have hpoly : 1 + (2 * n ^ 3 + 2 * n + 1) * (3 * n ^ 3 + 2 * n + 1) +
      n * (2 * n ^ 3 + 2 * n + 1) ≤ 12 * n ^ 6 := by
    have h10 : (2 * n ^ 3 + 2 * n + 1) * (3 * n ^ 3 + 2 * n + 1) =
        6 * n ^ 6 + 10 * n ^ 4 + 5 * n ^ 3 + 4 * n ^ 2 + 4 * n + 1 := by ring
    have h11 : n * (2 * n ^ 3 + 2 * n + 1) = 2 * n ^ 4 + 2 * n ^ 2 + n := by ring
    have hA : 12 * n ^ 4 ≤ 4 * n ^ 6 := by nlinarith
    have hB : 5 * n ^ 3 ≤ n ^ 6 := by nlinarith
    have hC : 6 * n ^ 2 + 5 * n + 2 ≤ n ^ 6 := by nlinarith
    linarith
  have hterm2 : n * (n ^ 3 + 1) * landauF n ≤ 2 * n ^ 6 * landauF n := by
    refine Nat.mul_le_mul_right (landauF n) ?_
    have : n * (n ^ 3 + 1) = n ^ 4 + n := by ring
    nlinarith
  have hterm1 : 1 + (2 * n ^ 3 + 2 * n + 1) * (3 * n ^ 3 + 2 * n + 1) +
      n * (2 * n ^ 3 + 2 * n + 1) ≤ 12 * n ^ 6 * landauF n :=
    hpoly.trans (Nat.le_mul_of_pos_right _ hF)
  calc
    1 + (2 * n ^ 3 + 2 * n + 1) * (3 * n ^ 3 + 2 * n + 1) +
        n * (2 * n ^ 3 + 2 * n + 1) + n * (n ^ 3 + 1) * landauF n
        ≤ 12 * n ^ 6 * landauF n + 2 * n ^ 6 * landauF n := Nat.add_le_add hterm1 hterm2
    _ = 14 * n ^ 6 * landauF n := by ring

-- Helper: indexing equality across two equal lists without motive-typing issues.
private theorem list_getElem_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(h ▸ hi) := by
  subst h; rfl

-- Helper: division-remainder identity when `L % p = r` and `a % p = r` and `a ≤ L`.
private theorem add_div_mul_of_mod_eq {a L p : ℕ} (hle : a ≤ L) (hmod : L % p = a % p) :
    a + (L - a) / p * p = L := by
  have hdvd : p ∣ (L - a) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 := Nat.div_add_mod L p
    have h2 := Nat.div_add_mod a p
    have hq : a / p ≤ L / p := Nat.div_le_div_right hle
    have hsub : L - a = p * (L / p - a / p) := by
      rw [Nat.mul_sub_left_distrib]; omega
    rw [hsub, Nat.mul_mod_right]
  have hmul : (L - a) / p * p = L - a := Nat.div_mul_cancel hdvd
  omega

-- Helper: if `d ∣ L_lcm` and `a % L_lcm = b % L_lcm`, then `a % d = b % d`.
private theorem mod_eq_of_dvd_of_mod_eq {a b d L_lcm : ℕ} (hd : d ∣ L_lcm)
    (hmod : a % L_lcm = b % L_lcm) : a % d = b % d := by
  rw [← Nat.mod_mod_of_dvd a hd, hmod, Nat.mod_mod_of_dvd b hd]

-- Helper: if `t` is periodic with `p ∣ L_lcm`, the winning tuple at length `L > 2n^3 + 2n`
-- depends strictly on `L % L_lcm`.
private theorem winning_tuple_mod_invariant {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) (rep : RepairedLemma5Rep M)
    {tStar : FactorTuple α} (htStar : tStar ∈ rep.periodicTuples)
    {L₁ L₂ : ℕ} (hL₁ : 2 * Fintype.card Q ^ 3 + 2 * Fintype.card Q < L₁)
    (hL₂ : 2 * Fintype.card Q ^ 3 + 2 * Fintype.card Q < L₂)
    (hmod : L₁ % (rep.periodicTuples.image (fun t => t.y.length)).lcm id =
            L₂ % (rep.periodicTuples.image (fun t => t.y.length)).lcm id)
    (hmatch₁ : L₁ % tStar.y.length = (tStar.x ++ tStar.z).length % tStar.y.length)
    (hmin₁ : lexSmallest (dfaLangProp M)
      (tStar.word ((L₁ - (tStar.x ++ tStar.z).length) / tStar.y.length))) :
    L₂ % tStar.y.length = (tStar.x ++ tStar.z).length % tStar.y.length ∧
      lexSmallest (dfaLangProp M)
        (tStar.word ((L₂ - (tStar.x ++ tStar.z).length) / tStar.y.length)) := by
  set n := Fintype.card Q
  set Y := rep.periodicTuples.image (fun t => t.y.length)
  set L_lcm := Y.lcm id
  have hpS := rep.periodic_spec tStar htStar
  have hdvdS : tStar.y.length ∣ L_lcm :=
    Finset.dvd_lcm (Finset.mem_image_of_mem _ htStar)
  have hmatch₂ : L₂ % tStar.y.length = (tStar.x ++ tStar.z).length % tStar.y.length := by
    rw [← mod_eq_of_dvd_of_mod_eq hdvdS hmod, hmatch₁]
  refine ⟨hmatch₂, ?_⟩
  let m₁ := (L₁ - (tStar.x ++ tStar.z).length) / tStar.y.length
  let m₂ := (L₂ - (tStar.x ++ tStar.z).length) / tStar.y.length
  have hxzS : (tStar.x ++ tStar.z).length ≤ n ^ 3 := hpS.2.2.1
  have hlen1S : (tStar.word m₁).length = L₁ := by
    rw [FactorTuple.word_length]
    exact add_div_mul_of_mod_eq (by omega) hmatch₁
  have hlen2S : (tStar.word m₂).length = L₂ := by
    rw [FactorTuple.word_length]
    exact add_div_mul_of_mod_eq (by omega) hmatch₂
  obtain ⟨w₂, hw₂_min, hw₂_len, _⟩ :=
    exists_lexSmallest_of_mem (L := dfaLangProp M) (hpS.1.mem_lang m₂)
  rw [hlen2S] at hw₂_len
  obtain ⟨t', ht', m₂', ht'_eq⟩ := rep.covers_long w₂ hw₂_min (by
    change 2 * n ^ 3 + n < w₂.length; omega)
  have hp' := rep.periodic_spec t' ht'
  have hxz' : (t'.x ++ t'.z).length ≤ n ^ 3 := hp'.2.2.1
  have ht'_match₂ : L₂ % t'.y.length = (t'.x ++ t'.z).length % t'.y.length := by
    rw [← hw₂_len, ht'_eq, FactorTuple.word_length]
    exact Nat.add_mul_mod_self_right _ _ _
  by_cases heq_t : t' = tStar
  · subst heq_t
    have hm_eq : m₂' = m₂ := by
      have hl : (t'.word m₂').length = (t'.word m₂).length := by
        rw [← ht'_eq, hw₂_len, hlen2S]
      simp only [FactorTuple.word_length] at hl
      have hpos : 0 < t'.y.length := List.length_pos_of_ne_nil hp'.2.1
      exact Nat.eq_of_mul_eq_mul_right hpos (by omega)
    change lexSmallest (dfaLangProp M) (t'.word m₂)
    rwa [← hm_eq, ← ht'_eq]
  · exfalso
    have hdvd' : t'.y.length ∣ L_lcm := Finset.dvd_lcm (Finset.mem_image_of_mem _ ht')
    have ht'_match₁ : L₁ % t'.y.length = (t'.x ++ t'.z).length % t'.y.length := by
      rw [mod_eq_of_dvd_of_mod_eq hdvd' hmod, ht'_match₂]
    let m₁' := (L₁ - (t'.x ++ t'.z).length) / t'.y.length
    have hlen1' : (t'.word m₁').length = L₁ := by
      rw [FactorTuple.word_length]
      exact add_div_mul_of_mod_eq (by omega) ht'_match₁
    have hlen2' : (t'.word m₂').length = L₂ := by rw [← ht'_eq, hw₂_len]
    -- Their infinite rays must differ (otherwise cycle-disjointness + simple-cycle + uniqueness forces `t' = tStar`).
    have hray_ne : ∃ k : ℕ, tStar.ray hpS.2.1 k ≠ t'.ray hp'.2.1 k := by
      by_contra hall
      push Not at hall
      have hpeq : tStar.y.length = t'.y.length :=
        ray_eq_imp_period_eq M hpS.1 hp'.1 (rep.periodic_disjoint tStar htStar t' ht')
          hpS.2.1 hp'.2.1 hall
      have hreq : (tStar.x ++ tStar.z).length % tStar.y.length =
          (t'.x ++ t'.z).length % t'.y.length := by
        rw [← hmatch₂, hpeq, ht'_match₂]
      exact heq_t (rep.periodic_unique_mod tStar htStar t' ht' hpeq hreq).symm
    classical
    let d := Nat.find hray_ne
    have hd_ne : tStar.ray hpS.2.1 d ≠ t'.ray hp'.2.1 d := Nat.find_spec hray_ne
    have hd_pre : ∀ j < d, tStar.ray hpS.2.1 j = t'.ray hp'.2.1 j := fun j hj =>
      not_not.mp (Nat.find_min hray_ne hj)
    have htxS : tStar.x.length ≤ n ^ 3 := by simp at hxzS; omega
    have htx' : t'.x.length ≤ n ^ 3 := by simp at hxz'; omega
    have hzS : tStar.z.length ≤ n ^ 3 := by simp at hxzS; omega
    have hz' : t'.z.length ≤ n ^ 3 := by simp at hxz'; omega
    have hd_lt : d < n ^ 3 + tStar.y.length + t'.y.length := by
      by_contra hge
      have hall := periodic_ray_eq_of_agree (a := n ^ 3)
        (List.length_pos_of_ne_nil hpS.2.1) (List.length_pos_of_ne_nil hp'.2.1)
        (fun k hk => tStar.ray_periodic hpS.2.1 (by omega))
        (fun k hk => t'.ray_periodic hp'.2.1 (by omega))
        (fun k _ hk2 => hd_pre k (by omega))
      exact hd_ne (hall d (by omega))
    have hd_lt_lim : d < n ^ 3 + 2 * n := by
      have hyS_le : tStar.y.length ≤ n := hpS.2.2.2
      have hy'_le : t'.y.length ≤ n := hp'.2.2.2
      omega
    have hsp1S : tStar.x.length + m₁ * tStar.y.length = L₁ - tStar.z.length := by
      have := hlen1S; simp only [FactorTuple.word_length, List.length_append] at this; omega
    have hsp1' : t'.x.length + m₁' * t'.y.length = L₁ - t'.z.length := by
      have := hlen1'; simp only [FactorTuple.word_length, List.length_append] at this; omega
    have hsp2S : tStar.x.length + m₂ * tStar.y.length = L₂ - tStar.z.length := by
      have := hlen2S; simp only [FactorTuple.word_length, List.length_append] at this; omega
    have hsp2' : t'.x.length + m₂' * t'.y.length = L₂ - t'.z.length := by
      have := hlen2'; simp only [FactorTuple.word_length, List.length_append] at this; omega
    rcases lt_trichotomy (tStar.ray hpS.2.1 d) (t'.ray hp'.2.1 d) with hlt | heq | hgt
    · -- `tStar.ray d < t'.ray d`, contradicting `w₂ = t'.word m₂' ∈ S(L(M))` at length `L₂`!
      have hlt2 : lexLt (tStar.word m₂) (t'.word m₂') := by
        rw [lexLt_iff_exists_diff (hlen2S.trans hlen2'.symm)]
        refine ⟨d, by rw [hlen2S]; omega, by rw [hlen2']; omega, ?_, ?_⟩
        · intro j hj
          have e1 := tStar.word_getElem_eq_ray hpS.2.1 m₂ j (by rw [hsp2S]; omega)
          have e2 := t'.word_getElem_eq_ray hp'.2.1 m₂' j (by rw [hsp2']; omega)
          exact e1.trans ((hd_pre j hj).trans e2.symm)
        · have e1 := tStar.word_getElem_eq_ray hpS.2.1 m₂ d (by rw [hsp2S]; omega)
          have e2 := t'.word_getElem_eq_ray hp'.2.1 m₂' d (by rw [hsp2']; omega)
          rw [e1, e2]; exact hlt
      have hrad : radixLt (tStar.word m₂) w₂ :=
        Or.inr ⟨by rw [hlen2S, hw₂_len], by rwa [ht'_eq]⟩
      exact (radixLe_iff_not_radixLt _ _).mp
        (hw₂_min.2 (tStar.word m₂) (hpS.1.mem_lang m₂) (by rw [hlen2S, hw₂_len])) hrad
    · exact hd_ne heq
    · -- `t'.ray d < tStar.ray d`, contradicting `tStar.word m₁ ∈ S(L(M))` at length `L₁`!
      have hlt1 : lexLt (t'.word m₁') (tStar.word m₁) := by
        rw [lexLt_iff_exists_diff (hlen1'.trans hlen1S.symm)]
        refine ⟨d, by rw [hlen1']; omega, by rw [hlen1S]; omega, ?_, ?_⟩
        · intro j hj
          have e1 := t'.word_getElem_eq_ray hp'.2.1 m₁' j (by rw [hsp1']; omega)
          have e2 := tStar.word_getElem_eq_ray hpS.2.1 m₁ j (by rw [hsp1S]; omega)
          exact e1.trans ((hd_pre j hj).symm.trans e2.symm)
        · have e1 := t'.word_getElem_eq_ray hp'.2.1 m₁' d (by rw [hsp1']; omega)
          have e2 := tStar.word_getElem_eq_ray hpS.2.1 m₁ d (by rw [hsp1S]; omega)
          rw [e1, e2]; exact hgt
      have hrad : radixLt (t'.word m₁') (tStar.word m₁) :=
        Or.inr ⟨hlen1'.trans hlen1S.symm, hlt1⟩
      exact (radixLe_iff_not_radixLt _ _).mp
        (hmin₁.2 (t'.word m₁') (hp'.1.mem_lang m₁') (hlen1'.trans hlen1S.symm)) hrad

-- Helper: two long prefixes `u₁, u₂` (`≥ 2n^3 + 2n + 1`) with matching `(t, pos, len % L_lcm)`
-- are Myhill–Nerode equivalent for `lexSmallestBool (dfaLangProp M)`.
private theorem long_prefix_nerodeEquiv {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) (rep : RepairedLemma5Rep M)
    {t : FactorTuple α} (ht : t ∈ rep.periodicTuples) {pos : ℕ} (hpos : pos ≤ t.z.length)
    {u₁ u₂ : List α}
    (hu₁_ge : 2 * Fintype.card Q ^ 3 + 2 * Fintype.card Q + 1 ≤ u₁.length)
    (hu₂_ge : 2 * Fintype.card Q ^ 3 + 2 * Fintype.card Q + 1 ≤ u₂.length)
    (hmod : u₁.length % (rep.periodicTuples.image (fun t => t.y.length)).lcm id =
            u₂.length % (rep.periodicTuples.image (fun t => t.y.length)).lcm id)
    (hu₁_eq : u₁ = t.rayTake (rep.periodic_spec t ht).2.1 (u₁.length - pos) ++ t.z.take pos)
    (hu₂_eq : u₂ = t.rayTake (rep.periodic_spec t ht).2.1 (u₂.length - pos) ++ t.z.take pos) :
    NerodeEquiv (lexSmallestBool (dfaLangProp M)) u₁ u₂ := by
  set n := Fintype.card Q
  set Y := rep.periodicTuples.image (fun t => t.y.length)
  set L_lcm := Y.lcm id
  have hpt := rep.periodic_spec t ht
  have hy := hpt.2.1
  have hxz_t : (t.x ++ t.z).length ≤ n ^ 3 := hpt.2.2.1
  have htx : t.x.length ≤ n ^ 3 := by simp at hxz_t; omega
  have htz : t.z.length ≤ n ^ 3 := by simp at hxz_t; omega
  -- Prove one direction symmetrically: `(ua ++ s) ∈ S(L) → (ub ++ s) ∈ S(L)`.
  have hdir : ∀ (ua ub s : List α),
      2 * n ^ 3 + 2 * n + 1 ≤ ua.length → 2 * n ^ 3 + 2 * n + 1 ≤ ub.length →
      ua.length % L_lcm = ub.length % L_lcm →
      ua = t.rayTake hy (ua.length - pos) ++ t.z.take pos →
      ub = t.rayTake hy (ub.length - pos) ++ t.z.take pos →
      lexSmallest (dfaLangProp M) (ua ++ s) →
      lexSmallest (dfaLangProp M) (ub ++ s) := by
    intro ua ub s hua_ge hub_ge hab_mod hua_eq hub_eq hmin_a
    let La := (ua ++ s).length
    let Lb := (ub ++ s).length
    have hLa_gt : 2 * n ^ 3 + 2 * n < La := by simp only [La, List.length_append]; omega
    have hLb_gt : 2 * n ^ 3 + 2 * n < Lb := by simp only [Lb, List.length_append]; omega
    have hLab_mod : La % L_lcm = Lb % L_lcm := by
      rw [show La = ua.length + s.length from List.length_append,
        show Lb = ub.length + s.length from List.length_append,
        Nat.add_mod, hab_mod, ← Nat.add_mod]
    obtain ⟨tStar, htStar, ma, hwa_eq⟩ := rep.covers_long (ua ++ s) hmin_a (by
      change 2 * n ^ 3 + n < La; omega)
    have hptS := rep.periodic_spec tStar htStar
    have hyS := hptS.2.1
    have hxzS : (tStar.x ++ tStar.z).length ≤ n ^ 3 := hptS.2.2.1
    have htxS : tStar.x.length ≤ n ^ 3 := by simp at hxzS; omega
    have htzS : tStar.z.length ≤ n ^ 3 := by simp at hxzS; omega
    have hmatch_a : La % tStar.y.length = (tStar.x ++ tStar.z).length % tStar.y.length := by
      simp only [La, hwa_eq, FactorTuple.word_length]
      exact Nat.add_mul_mod_self_right _ _ _
    have hma_eq : ma = (La - (tStar.x ++ tStar.z).length) / tStar.y.length := by
      have hl : (tStar.word ma).length = La := congrArg List.length hwa_eq.symm
      rw [FactorTuple.word_length] at hl
      have hpos_y : 0 < tStar.y.length := List.length_pos_of_ne_nil hyS
      rw [← hl, Nat.add_sub_cancel_left, Nat.mul_div_cancel ma hpos_y]
    obtain ⟨hmatch_b, hmin_b⟩ := winning_tuple_mod_invariant M rep htStar hLa_gt hLb_gt hLab_mod
      hmatch_a (by rwa [← hma_eq, ← hwa_eq])
    let mb := (Lb - (tStar.x ++ tStar.z).length) / tStar.y.length
    have hwb_len : (tStar.word mb).length = Lb := by
      rw [FactorTuple.word_length]
      exact add_div_mul_of_mod_eq (by omega) hmatch_b
    -- Step 1: Fine–Wilf shows `t.ray = tStar.ray`, and cycle-disjointness gives `|t.y| = |tStar.y|`.
    have hsp_a : tStar.x.length + ma * tStar.y.length = La - tStar.z.length := by
      have hl : (tStar.word ma).length = La := congrArg List.length hwa_eq.symm
      simp only [FactorTuple.word_length, List.length_append] at hl; omega
    have hsp_b : tStar.x.length + mb * tStar.y.length = Lb - tStar.z.length := by
      have := hwb_len; simp only [FactorTuple.word_length, List.length_append] at this; omega
    have hagree_pre : ∀ k : ℕ, k < ua.length - n ^ 3 → t.ray hy k = tStar.ray hyS k := by
      intro k hk
      have hk_ua : k < ua.length := by omega
      have h1 : (ua ++ s)[k]'(by simp only [List.length_append]; omega) = t.ray hy k := by
        rw [List.getElem_append_left hk_ua, list_getElem_of_eq hua_eq k hk_ua,
          List.getElem_append_left (by simp; omega), FactorTuple.rayTake_getElem]
      have h2 : (ua ++ s)[k]'(by simp only [List.length_append]; omega) = tStar.ray hyS k := by
        rw [list_getElem_of_eq hwa_eq k (by simp only [List.length_append]; omega)]
        exact tStar.word_getElem_eq_ray hyS ma k (by rw [hsp_a]; simp only [La, List.length_append]; omega)
      exact h1.symm.trans h2
    have hray_all : ∀ k : ℕ, t.ray hy k = tStar.ray hyS k := by
      intro k
      by_cases hlo : k < n ^ 3
      · exact hagree_pre k (by omega)
      · exact periodic_ray_eq_of_agree (a := n ^ 3)
          (List.length_pos_of_ne_nil hy) (List.length_pos_of_ne_nil hyS)
          (fun j hj => t.ray_periodic hy (by omega))
          (fun j hj => tStar.ray_periodic hyS (by omega))
          (fun j _ hj2 => hagree_pre j (by
            have hy1_le : t.y.length ≤ n := hpt.2.2.2
            have hy2_le : tStar.y.length ≤ n := hptS.2.2.2
            omega))
          k (by omega)
    have hpeq : t.y.length = tStar.y.length :=
      ray_eq_imp_period_eq M hpt.1 hptS.1 (rep.periodic_disjoint t ht tStar htStar) hy hyS hray_all
    -- Step 2: Show `ub ++ s = tStar.word mb` character-by-character!
    have hEq_b : ub ++ s = tStar.word mb := by
      apply List.ext_getElem
      · exact hwb_len.symm
      · intro j hj1 hj2
        have hjp_dvd : t.y.length ∣ L_lcm := Finset.dvd_lcm (Finset.mem_image_of_mem _ ht)
        let K := max (pos + s.length) tStar.z.length
        by_cases hj_pre : j < Lb - K
        · have hj_ub : j < ub.length := by simp only [Lb, List.length_append] at hj_pre; omega
          have hj_ray : j < (t.rayTake hy (ub.length - pos)).length := by
            simp only [FactorTuple.rayTake_length]
            simp only [Lb, List.length_append, K] at hj_pre
            omega
          have hL_j : (ub ++ s)[j]'hj1 = t.ray hy j := by
            rw [List.getElem_append_left hj_ub, list_getElem_of_eq hub_eq j hj_ub,
              List.getElem_append_left hj_ray, FactorTuple.rayTake_getElem]
          have hR_j : (tStar.word mb)[j]'hj2 = tStar.ray hyS j :=
            tStar.word_getElem_eq_ray hyS mb j (by rw [hsp_b]; simp only [K] at hj_pre; omega)
          rw [hL_j, hR_j, hray_all j]
        · let d := Lb - j
          have hj_lt_Lb : j < Lb := hj1
          have hd_pos : 1 ≤ d := by dsimp only [d]; omega
          have hd_le : d ≤ n ^ 3 + s.length := by simp only [d, K] at hj_pre ⊢; omega
          let ja := La - d
          have hja_ge : n ^ 3 ≤ ja := by simp only [ja, La, List.length_append]; omega
          have hj_ge : n ^ 3 ≤ j := by simp only [Lb, List.length_append] at hj_pre ⊢; omega
          have hja_lt : ja < La := by omega
          have hmod_j : ja % t.y.length = j % t.y.length := by
            have hLmod_p : La % t.y.length = Lb % t.y.length :=
              mod_eq_of_dvd_of_mod_eq hjp_dvd hLab_mod
            have hdle_a : d ≤ La := by simp only [La, List.length_append]; omega
            have hdle_b : d ≤ Lb := by dsimp only [d]; omega
            have hpa : 0 < t.y.length := List.length_pos_of_ne_nil hy
            have hrem1 : (ja % t.y.length + d % t.y.length) % t.y.length = La % t.y.length := by
              rw [← Nat.add_mod, show ja + d = La by omega]
            have hrem2 : (j % t.y.length + d % t.y.length) % t.y.length = Lb % t.y.length := by
              rw [← Nat.add_mod, show j + d = Lb by omega]
            let p := t.y.length
            let a1 := ja % p
            let a2 := j % p
            let o := d % p
            have hstep : (a1 + o) % p = (a2 + o) % p := by
              dsimp only [a1, a2, o, p]; rw [hrem1, hrem2, hLmod_p]
            have ha1 : a1 < p := Nat.mod_lt _ hpa
            have ha2 : a2 < p := Nat.mod_lt _ hpa
            have ho : o < p := Nat.mod_lt _ hpa
            change a1 = a2
            by_cases hc1 : a1 + o < p <;> by_cases hc2 : a2 + o < p
            · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hstep; omega
            · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_sub_mod (by omega : p ≤ a2 + o),
                Nat.mod_eq_of_lt (by omega : a2 + o - p < p)] at hstep; omega
            · rw [Nat.mod_eq_of_lt hc2, Nat.mod_eq_sub_mod (by omega : p ≤ a1 + o),
                Nat.mod_eq_of_lt (by omega : a1 + o - p < p)] at hstep; omega
            · rw [Nat.mod_eq_sub_mod (by omega : p ≤ a1 + o),
                Nat.mod_eq_of_lt (by omega : a1 + o - p < p),
                Nat.mod_eq_sub_mod (by omega : p ≤ a2 + o),
                Nat.mod_eq_of_lt (by omega : a2 + o - p < p)] at hstep; omega
          have hR_eq : t.ray hy ja = t.ray hy j :=
            t.ray_eq_of_mod_eq hy (by omega) (by omega) hmod_j
          -- Compare `(ub ++ s)[j]` with `(ua ++ s)[ja]`
          have hlhs_eq : (ub ++ s)[j]'hj1 = (ua ++ s)[ja]'hja_lt := by
            by_cases hds : d ≤ s.length
            · have hge_b : ub.length ≤ j := by simp only [d, Lb, List.length_append] at hds ⊢; omega
              have hge_a : ua.length ≤ ja := by simp only [ja, La, List.length_append]; omega
              rw [List.getElem_append_right hge_b, List.getElem_append_right hge_a]
              congr 1
              simp only [ja, d, La, Lb, List.length_append] at hj_lt_Lb hge_b hge_a ⊢
              omega
            · have hlt_b : j < ub.length := by simp only [d, Lb, List.length_append] at hds ⊢; omega
              have hlt_a : ja < ua.length := by simp only [ja, La, List.length_append]; omega
              rw [List.getElem_append_left hlt_b, List.getElem_append_left hlt_a,
                list_getElem_of_eq hub_eq j hlt_b, list_getElem_of_eq hua_eq ja hlt_a]
              by_cases hdps : d ≤ pos + s.length
              · have hge_b : (t.rayTake hy (ub.length - pos)).length ≤ j := by
                  simp only [FactorTuple.rayTake_length]; simp only [d, Lb, List.length_append] at hdps ⊢; omega
                have hge_a : (t.rayTake hy (ua.length - pos)).length ≤ ja := by
                  simp only [FactorTuple.rayTake_length, ja, La, List.length_append]; omega
                rw [List.getElem_append_right hge_b, List.getElem_append_right hge_a,
                  List.getElem_take, List.getElem_take]
                congr 1; simp only [FactorTuple.rayTake_length, ja, d, La, Lb, List.length_append]; omega
              · have hlt_rb : j < (t.rayTake hy (ub.length - pos)).length := by
                  simp only [FactorTuple.rayTake_length]; simp only [d, Lb, List.length_append] at hdps ⊢; omega
                have hlt_ra : ja < (t.rayTake hy (ua.length - pos)).length := by
                  simp only [FactorTuple.rayTake_length, ja, La, List.length_append]; omega
                rw [List.getElem_append_left hlt_rb, List.getElem_append_left hlt_ra,
                  FactorTuple.rayTake_getElem, FactorTuple.rayTake_getElem]
                exact hR_eq.symm
          -- Compare `(tStar.word mb)[j]` with `(tStar.word ma)[ja]`
          have hrhs_eq : (tStar.word mb)[j]'hj2 =
              (tStar.word ma)[ja]'(by rw [← hwa_eq]; exact hja_lt) := by
            by_cases hdz : d ≤ tStar.z.length
            · have h1 := tStar.word_getElem_suffix mb j (by rw [hsp_b]; simp only [d] at hdz ⊢; omega) hj2
              have h2 := tStar.word_getElem_suffix ma ja (by rw [hsp_a]; simp only [ja]; omega)
                (by rw [← hwa_eq]; exact hja_lt)
              rw [h1, h2]; congr 1; rw [hsp_a, hsp_b]; simp only [ja, d]; omega
            · have h1 := tStar.word_getElem_eq_ray hyS mb j (by rw [hsp_b]; simp only [d] at hdz ⊢; omega)
              have h2 := tStar.word_getElem_eq_ray hyS ma ja (by rw [hsp_a]; simp only [ja]; omega)
              rw [h1, h2, ← hray_all j, ← hray_all ja]
              exact hR_eq.symm
          have hmatch_ja : (ua ++ s)[ja]'hja_lt =
              (tStar.word ma)[ja]'(by rw [← hwa_eq]; exact hja_lt) := by simp [hwa_eq]
          exact hlhs_eq.trans (hmatch_ja.trans hrhs_eq.symm)
    rwa [hEq_b]
  intro s
  apply Bool.eq_iff_iff.mpr
  rw [lexSmallestBool_eq_true_iff, lexSmallestBool_eq_true_iff]
  exact ⟨hdir u₁ u₂ s hu₁_ge hu₂_ge hmod hu₁_eq hu₂_eq,
         hdir u₂ u₁ s hu₂_ge hu₁_ge hmod.symm hu₂_eq hu₁_eq⟩

/-- **Repaired Lemma 7 (`Fleischer & Shallit 2020`, p. 7–8, `[FS20-E4]`):**
Given an `n`-state DFA `M` (`n ≥ 3`) with `RepairedLemma5Rep M`, the Myhill–Nerode index of
`S(L(M))` is finite and bounded by `lexSmallestDFABoundCore n = O(n^6 + n^4 · landauF n)`. -/
theorem fleischerS20_lemma7_repaired {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) (hn : 3 ≤ Fintype.card Q)
    (rep : RepairedLemma5Rep M) :
    Finite (NerodeState (lexSmallestBool (dfaLangProp M))) ∧
      nerodeIndex (lexSmallestBool (dfaLangProp M)) ≤ lexSmallestDFABoundCore (Fintype.card Q) := by
  classical
  set n := Fintype.card Q
  set L_S := lexSmallestBool (dfaLangProp M)
  set P := rep.periodicTuples
  set Y := P.image (fun t => t.y.length)
  set L_lcm := Y.lcm id
  set T := 2 * n ^ 3 + 2 * n + 1
  have hY_pos : ∀ p ∈ Y, 1 ≤ p := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    exact List.length_pos_of_ne_nil (rep.periodic_spec t ht).2.1
  have hLlcm_pos : 0 < L_lcm :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun p hp => Nat.ne_of_gt (hY_pos p hp))
  have hLlcm_le : L_lcm ≤ landauF n :=
    finset_lcm_le_landauF n Y id hY_pos rep.period_sum_le
  -- Finite witness type for `Φ : NerodeState L_S → WitnessIdx`.
  let WitnessIdx :=
    Unit ⊕ (Fin T × Fin (T + n ^ 3)) ⊕ ({t // t ∈ P} × Fin T) ⊕
      ({t // t ∈ P} × Fin (n ^ 3 + 1) × Fin L_lcm)
  -- For any live long prefix `u`, extract its `(t, pos)` decomposition.
  have hlong_decomp : ∀ u s : List α, T ≤ u.length → lexSmallest (dfaLangProp M) (u ++ s) →
      ∃ (t : {t // t ∈ P}) (pos : Fin (n ^ 3 + 1)),
        pos.val ≤ t.1.z.length ∧
        u = t.1.rayTake (rep.periodic_spec t.1 t.2).2.1 (u.length - pos.val) ++ t.1.z.take pos.val := by
    intro u s hu hmin
    obtain ⟨t, ht, m, hweq⟩ := rep.covers_long (u ++ s) hmin (by
      change 2 * n ^ 3 + n < (u ++ s).length; simp only [List.length_append]; omega)
    have hpt := rep.periodic_spec t ht
    have hy := hpt.2.1
    have hxz_t : (t.x ++ t.z).length ≤ n ^ 3 := hpt.2.2.1
    have htz : t.z.length ≤ n ^ 3 := by simp at hxz_t; omega
    let prefLen := t.x.length + m * t.y.length
    have hword_split : u ++ s = t.rayTake hy prefLen ++ t.z := by
      rw [hweq, ← t.xy_eq_rayTake hy m]; rfl
    by_cases hle : u.length ≤ prefLen
    · refine ⟨⟨t, ht⟩, ⟨0, Nat.succ_pos _⟩, Nat.zero_le _, ?_⟩
      simp only [Nat.sub_zero, List.take_zero, List.append_nil]
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        rw [FactorTuple.rayTake_getElem]
        have h1 : (u ++ s)[j]'(by simp only [List.length_append]; omega) = u[j]'hj1 :=
          List.getElem_append_left hj1
        have h2 : (u ++ s)[j]'(by simp only [List.length_append]; omega) = t.ray hy j := by
          have hget : (u ++ s)[j]'(by simp only [List.length_append]; omega) =
              (t.rayTake hy prefLen ++ t.z)[j]'(by rw [← hword_split]; simp only [List.length_append]; omega) := by
            simp [hword_split]
          rw [hget, List.getElem_append_left (by simp; omega), FactorTuple.rayTake_getElem]
        exact h1.symm.trans h2
    · let pos := u.length - prefLen
      have hpos_le_z : pos ≤ t.z.length := by
        have hl : (u ++ s).length = prefLen + t.z.length := by
          rw [hword_split]; simp
        simp only [List.length_append] at hl; omega
      refine ⟨⟨t, ht⟩, ⟨pos, by omega⟩, hpos_le_z, ?_⟩
      have hsub_eq : u.length - pos = prefLen := by omega
      rw [hsub_eq]
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hpos_le_z]; omega
      · intro j hj1 hj2
        have h1 : (u ++ s)[j]'(by simp only [List.length_append]; omega) = u[j]'hj1 :=
          List.getElem_append_left hj1
        have h2 : (u ++ s)[j]'(by simp only [List.length_append]; omega) =
            (t.rayTake hy prefLen ++ t.z)[j]'(by rw [← hword_split]; simp only [List.length_append]; omega) := by
          simp [hword_split]
        rw [← h1, h2]
        by_cases hjp : j < prefLen
        · rw [List.getElem_append_left (by simp [hjp]), List.getElem_append_left (by simp [hjp])]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_take]
  -- Define `Φ : NerodeState L_S → WitnessIdx` via `Φ_word : List α → WitnessIdx`
  -- without intermediate `let`/`have` binders so `simp` reduces every branch directly.
  let Φ_word : List α → WitnessIdx := fun u =>
    if hlive : ∃ s : List α, lexSmallest (dfaLangProp M) (u ++ s) then
      if hshort : u.length < T then
        if htot : (u ++ Classical.choose hlive).length < T + n ^ 3 then
          Sum.inr (Sum.inl (⟨u.length, hshort⟩, ⟨(u ++ Classical.choose hlive).length, htot⟩))
        else
          Sum.inr (Sum.inr (Sum.inl
            (⟨Classical.choose (rep.covers_long (u ++ Classical.choose hlive)
                (Classical.choose_spec hlive) (by
                  change 2 * n ^ 3 + n < (u ++ Classical.choose hlive).length; omega)),
              (Classical.choose_spec (rep.covers_long (u ++ Classical.choose hlive)
                (Classical.choose_spec hlive) (by
                  change 2 * n ^ 3 + n < (u ++ Classical.choose hlive).length; omega))).1⟩,
             ⟨u.length, hshort⟩)))
      else
        Sum.inr (Sum.inr (Sum.inr
          (Classical.choose (hlong_decomp u (Classical.choose hlive) (by omega)
              (Classical.choose_spec hlive)),
           Classical.choose (Classical.choose_spec (hlong_decomp u (Classical.choose hlive)
              (by omega) (Classical.choose_spec hlive))),
           ⟨u.length % L_lcm, Nat.mod_lt _ hLlcm_pos⟩)))
    else
      Sum.inl ()
  let Φ : NerodeState L_S → WitnessIdx := fun c => Φ_word (Quotient.out c)
  -- Prove `Φ` is injective!
  have hinj : Function.Injective Φ := by
    intro c₁ c₂ hΦ
    set u₁ := Quotient.out c₁
    set u₂ := Quotient.out c₂
    have hner_eq : NerodeEquiv L_S u₁ u₂ → c₁ = c₂ := fun h => by
      calc
        c₁ = ⟦u₁⟧ := (Quotient.out_eq c₁).symm
        _ = ⟦u₂⟧ := Quotient.sound h
        _ = c₂ := Quotient.out_eq c₂
    apply hner_eq
    change Φ_word u₁ = Φ_word u₂ at hΦ
    dsimp only [Φ_word] at hΦ
    by_cases hl1 : ∃ s : List α, lexSmallest (dfaLangProp M) (u₁ ++ s) <;>
      by_cases hl2 : ∃ s : List α, lexSmallest (dfaLangProp M) (u₂ ++ s)
    · simp only [hl1, hl2, ↓reduceDIte] at hΦ
      have hs₁ := Classical.choose_spec hl1
      have hs₂ := Classical.choose_spec hl2
      by_cases hsh1 : u₁.length < T <;> by_cases hsh2 : u₂.length < T
      · simp only [hsh1, hsh2, ↓reduceDIte] at hΦ
        by_cases ht1 : (u₁ ++ Classical.choose hl1).length < T + n ^ 3 <;>
          by_cases ht2 : (u₂ ++ Classical.choose hl2).length < T + n ^ 3
        · simp only [ht1, ht2, ↓reduceDIte] at hΦ
          have hp := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hΦ))
          have hlen_u : u₁.length = u₂.length := congrArg Fin.val hp.1
          have hlen_tot : (u₁ ++ Classical.choose hl1).length =
              (u₂ ++ Classical.choose hl2).length := congrArg Fin.val hp.2
          have hw_eq : u₁ ++ Classical.choose hl1 = u₂ ++ Classical.choose hl2 :=
            lexSmallest_isThin (dfaLangProp M) (u₁ ++ Classical.choose hl1)
              (u₂ ++ Classical.choose hl2) hs₁ hs₂ hlen_tot
          have hu_eq : u₁ = u₂ := by
            have h1 := List.take_left (l₁ := u₁) (l₂ := Classical.choose hl1)
            have h2 := List.take_left (l₁ := u₂) (l₂ := Classical.choose hl2)
            rw [← h1, hw_eq, hlen_u, h2]
          rw [hu_eq]; exact (nerodeEquiv_equivalence L_S).refl _
        · simp only [ht1, ht2, ↓reduceDIte] at hΦ; cases hΦ
        · simp only [ht1, ht2, ↓reduceDIte] at hΦ; cases hΦ
        · simp only [ht1, ht2, ↓reduceDIte] at hΦ
          have hp := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hΦ)))
          have hcov1 := rep.covers_long (u₁ ++ Classical.choose hl1) hs₁ (by
            change 2 * n ^ 3 + n < (u₁ ++ Classical.choose hl1).length; dsimp only [T] at ht1; omega)
          have hcov2 := rep.covers_long (u₂ ++ Classical.choose hl2) hs₂ (by
            change 2 * n ^ 3 + n < (u₂ ++ Classical.choose hl2).length; dsimp only [T] at ht2; omega)
          let t₁ := Classical.choose hcov1
          let t₂ := Classical.choose hcov2
          have ht₁_spec := Classical.choose_spec hcov1
          have ht₂_spec := Classical.choose_spec hcov2
          have ht_eq : t₁ = t₂ := congrArg Subtype.val hp.1
          have hlen_eq : u₁.length = u₂.length := congrArg Fin.val hp.2
          have hu_ray : ∀ (u s : List α) (t : FactorTuple α) (ht : t ∈ P) (m : ℕ),
              u.length < T → ¬ ((u ++ s).length < T + n ^ 3) → u ++ s = t.word m →
              u = t.rayTake (rep.periodic_spec t ht).2.1 u.length := by
            intro u s t ht m hu_lt htot_ge hweq
            have hpt := rep.periodic_spec t ht
            have htz : t.z.length ≤ n ^ 3 := by
              have hxz := hpt.2.2.1
              rw [List.length_append] at hxz
              dsimp only [n]; omega
            have hsp : t.x.length + m * t.y.length = (u ++ s).length - t.z.length := by
              have hl : (t.word m).length = (u ++ s).length := congrArg List.length hweq.symm
              rw [FactorTuple.word_length] at hl
              rw [List.length_append] at hl
              omega
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              rw [FactorTuple.rayTake_getElem]
              have h1 : (u ++ s)[j]'(by simp only [List.length_append]; omega) = u[j]'hj1 :=
                List.getElem_append_left hj1
              have h2 : (u ++ s)[j]'(by simp only [List.length_append]; omega) =
                  (t.word m)[j]'(by rw [← hweq]; simp only [List.length_append]; omega) := by
                simp [hweq]
              rw [← h1, h2]
              exact t.word_getElem_eq_ray hpt.2.1 m j (by rw [hsp]; omega)
          obtain ⟨m₁, hm₁⟩ := ht₁_spec.2
          obtain ⟨m₂, hm₂⟩ := ht₂_spec.2
          have hu₁_r := hu_ray u₁ (Classical.choose hl1) t₁ ht₁_spec.1 m₁ hsh1 ht1 hm₁
          have hu₂_r := hu_ray u₂ (Classical.choose hl2) t₂ ht₂_spec.1 m₂ hsh2 ht2 hm₂
          have hu_eq : u₁ = u₂ := by
            rw [hu₁_r, hu₂_r]
            simp only [ht_eq, hlen_eq]
          rw [hu_eq]; exact (nerodeEquiv_equivalence L_S).refl _
      · exfalso
        simp only [hsh1, hsh2, ↓reduceDIte] at hΦ
        split_ifs at hΦ <;> cases hΦ
      · exfalso
        simp only [hsh1, hsh2, ↓reduceDIte] at hΦ
        split_ifs at hΦ <;> cases hΦ
      · simp only [hsh1, hsh2, ↓reduceDIte] at hΦ
        have hp := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hΦ)))
        have hp2 := Prod.mk.inj hp.2
        have hdec1 := hlong_decomp u₁ (Classical.choose hl1) (by omega) hs₁
        have hdec2 := hlong_decomp u₂ (Classical.choose hl2) (by omega) hs₂
        have hp1_ex := Classical.choose_spec hdec1
        have hp2_ex := Classical.choose_spec hdec2
        have hsp1 := Classical.choose_spec hp1_ex
        have hsp2 := Classical.choose_spec hp2_ex
        have ht_eq : Classical.choose hdec1 = Classical.choose hdec2 := hp.1
        have hpos_eq : Classical.choose hp1_ex = Classical.choose hp2_ex := hp2.1
        have hmod_eq : u₁.length % L_lcm = u₂.length % L_lcm := congrArg Fin.val hp2.2
        have hu₂_eq' : u₂ = (Classical.choose hdec1).1.rayTake
            (rep.periodic_spec (Classical.choose hdec1).1 (Classical.choose hdec1).2).2.1
            (u₂.length - (Classical.choose hp1_ex).val) ++
            (Classical.choose hdec1).1.z.take (Classical.choose hp1_ex).val := by
          have h2 := hsp2.2
          rw [← hpos_eq] at h2
          simpa [ht_eq] using h2
        have hT1 : 2 * Fintype.card Q ^ 3 + 2 * Fintype.card Q + 1 ≤ u₁.length := by
          dsimp only [T, n] at hsh1; omega
        have hT2 : 2 * Fintype.card Q ^ 3 + 2 * Fintype.card Q + 1 ≤ u₂.length := by
          dsimp only [T, n] at hsh2; omega
        exact long_prefix_nerodeEquiv M rep (Classical.choose hdec1).2 hsp1.1
          hT1 hT2 hmod_eq hsp1.2 hu₂_eq'
    · simp only [hl1, hl2, ↓reduceDIte] at hΦ; split_ifs at hΦ
    · simp only [hl1, hl2, ↓reduceDIte] at hΦ; split_ifs at hΦ
    · intro s
      apply Bool.eq_iff_iff.mpr
      rw [lexSmallestBool_eq_true_iff, lexSmallestBool_eq_true_iff]
      exact ⟨fun h => False.elim (hl1 ⟨s, h⟩), fun h => False.elim (hl2 ⟨s, h⟩)⟩
  have hfin : Finite (NerodeState L_S) := Finite.of_injective Φ hinj
  refine ⟨hfin, ?_⟩
  unfold nerodeIndex
  have hle_card : Nat.card (NerodeState L_S) ≤ Fintype.card WitnessIdx := by
    rw [← Nat.card_eq_fintype_card (α := WitnessIdx)]
    exact Nat.card_le_card_of_injective Φ hinj
  have hcard_W : Fintype.card WitnessIdx =
      1 + T * (T + n ^ 3) + P.card * T + P.card * (n ^ 3 + 1) * L_lcm := by
    simp only [WitnessIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe]
    ring
  have hT_eq : T + n ^ 3 = 3 * n ^ 3 + 2 * n + 1 := by dsimp only [T]; ring
  have hstep1 : P.card * T ≤ n * T := Nat.mul_le_mul_right T rep.periodic_card
  have hstep2 : P.card * (n ^ 3 + 1) * L_lcm ≤ n * (n ^ 3 + 1) * landauF n :=
    Nat.mul_le_mul (Nat.mul_le_mul_right (n ^ 3 + 1) rep.periodic_card) hLlcm_le
  unfold lexSmallestDFABoundCore
  calc
    Nat.card (NerodeState L_S) ≤ Fintype.card WitnessIdx := hle_card
    _ = 1 + T * (T + n ^ 3) + P.card * T + P.card * (n ^ 3 + 1) * L_lcm := hcard_W
    _ ≤ 1 + T * (3 * n ^ 3 + 2 * n + 1) + n * T + n * (n ^ 3 + 1) * landauF n := by
        rw [hT_eq]; omega

/-! ## Section 2: Theorem 8 (DFA Upper Bounds for `S(L)` and `B(L)`) -/

-- Helper: pad any DFA `M` with `3 - |Q|` unreachable dummy states so `|Q'| = max |Q| 3 ≥ 3`.
private def padDFAToAtLeast3 {α Q : Type} [Fintype Q] (M : AngDFA α Q) :
    AngDFA α (Q ⊕ Fin (3 - Fintype.card Q)) where
  start := Sum.inl M.start
  step s a :=
    match s with
    | Sum.inl q => Sum.inl (M.step q a)
    | Sum.inr d => Sum.inr d
  accept s :=
    match s with
    | Sum.inl q => M.accept q
    | Sum.inr _ => false

-- Helper: `padDFAToAtLeast3 M` runs identically to `M` on `Sum.inl q`.
private theorem padDFAToAtLeast3_runFrom {α Q : Type} [Fintype Q] (M : AngDFA α Q)
    (q : Q) (w : List α) :
    (padDFAToAtLeast3 M).runFrom (Sum.inl q) w = Sum.inl (M.runFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

-- Helper: `padDFAToAtLeast3 M` accepts the exact same language as `M`.
private theorem padDFAToAtLeast3_lang {α Q : Type} [Fintype Q] (M : AngDFA α Q) :
    (padDFAToAtLeast3 M).lang = M.lang := by
  funext w
  change (padDFAToAtLeast3 M).accept ((padDFAToAtLeast3 M).runFrom (Sum.inl M.start) w) = _
  rw [padDFAToAtLeast3_runFrom]
  rfl

-- Helper: `padDFAToAtLeast3 M` has exactly `max (Fintype.card Q) 3` states.
private theorem padDFAToAtLeast3_card {Q : Type} [Fintype Q] :
    Fintype.card (Q ⊕ Fin (3 - Fintype.card Q)) = max (Fintype.card Q) 3 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- **Theorem 8 — Exact Finite Upper Bound (`Fleischer & Shallit 2020`, p. 8):**
For every `n`-state DFA `M` over a finite linearly ordered alphabet `α`, `S(L(M))` is recognized
by a concrete `AngDFA` of at most `lexSmallestDFABound n` (`= O(n^6 + n^4 · landauF n)`) states. -/
theorem fleischerS20_theorem8_exact {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) :
    ∃ (k : ℕ) (D : AngDFA α (Fin k)),
      k ≤ lexSmallestDFABound (Fintype.card Q) ∧
      ∀ w : List α, D.lang w = true ↔ lexSmallest (dfaLangProp M) w := by
  classical
  let M3 := padDFAToAtLeast3 M
  have hcard3 : Fintype.card (Q ⊕ Fin (3 - Fintype.card Q)) = max (Fintype.card Q) 3 :=
    padDFAToAtLeast3_card
  have hge3 : 3 ≤ Fintype.card (Q ⊕ Fin (3 - Fintype.card Q)) := by omega
  obtain ⟨rep⟩ := fleischerS20_lemma5_repaired M3 hge3
  obtain ⟨hfin, hner⟩ := fleischerS20_lemma7_repaired M3 hge3 rep
  have hlang_eq : dfaLangProp M3 = dfaLangProp M := by
    funext w; simp [dfaLangProp, M3, padDFAToAtLeast3_lang]
  let _instF : Fintype (NerodeState (lexSmallestBool (dfaLangProp M3))) :=
    Fintype.ofFinite _
  let Dfin := (minDFA (lexSmallestBool (dfaLangProp M3))).equivFinDFA
  refine ⟨Fintype.card (NerodeState (lexSmallestBool (dfaLangProp M3))), Dfin, ?_, fun w => ?_⟩
  · have hmin := (minDFA_minimal (lexSmallestBool (dfaLangProp M3))).2
    rw [hmin]
    simpa [lexSmallestDFABound, hcard3] using hner
  · rw [AngDFA.equivFinDFA_lang, minDFA_lang_eq, lexSmallestBool_eq_true_iff, hlang_eq]

-- Helper: polynomial `14 * n^6` is eventually dominated by `2^n` (pure-`ℕ`).
private theorem poly_le_two_pow (c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (14 * n ^ 6) ^ c ≤ 2 ^ n := by
  have hpow : ∀ m : ℕ, 10 ≤ m → m ^ 3 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have hstep : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by nlinarith
        calc
          (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
          _ ≤ m ^ 3 + m ^ 3 := Nat.add_le_add_left hstep _
          _ = 2 * m ^ 3 := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [pow_succ']
  let U := max 11 (10 * c + 5)
  refine ⟨2 ^ U, fun n hn => ?_⟩
  have hn_ge2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 11)
    ((Nat.pow_le_pow_right (by decide) (le_max_left 11 _)).trans hn)
  let L := Nat.clog 2 n
  have hU_lt : U - 1 < L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    ((Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : U - 1 < U)).trans_le hn)
  have h14n6 : 14 * n ^ 6 ≤ 2 ^ (6 * L + 4) := by
    have hnL : n ≤ 2 ^ L := Nat.le_pow_clog (by decide) n
    calc
      14 * n ^ 6 ≤ 2 ^ 4 * (2 ^ L) ^ 6 :=
        Nat.mul_le_mul (by decide : 14 ≤ 2 ^ 4) (Nat.pow_le_pow_left hnL 6)
      _ = 2 ^ (6 * L + 4) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hexp : c * (6 * L + 4) ≤ n := by
    have hLm1 : 10 ≤ L - 1 := by omega
    have hL2 : L ≤ 2 * (L - 1) := by omega
    have hcube : (L - 1) ^ 3 ≤ 2 ^ (L - 1) := hpow (L - 1) hLm1
    have hlt_n : 2 ^ (L - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn_ge2
    have hbound : c * (6 * L + 4) ≤ (L - 1) ^ 3 := by
      have h1 : 6 * L + 4 ≤ 16 * (L - 1) := by omega
      have h2 : c * 16 ≤ (L - 1) * (L - 1) := by
        have hc : 10 * c + 4 ≤ L - 1 := by omega
        nlinarith
      calc
        c * (6 * L + 4) ≤ c * (16 * (L - 1)) := Nat.mul_le_mul_left c h1
        _ = (c * 16) * (L - 1) := by ring
        _ ≤ ((L - 1) * (L - 1)) * (L - 1) := Nat.mul_le_mul_right _ h2
        _ = (L - 1) ^ 3 := by ring
    omega
  calc
    (14 * n ^ 6) ^ c ≤ (2 ^ (6 * L + 4)) ^ c := Nat.pow_le_pow_left h14n6 c
    _ = 2 ^ (c * (6 * L + 4)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hexp

/-- **Theorem 8 — Pure-`ℕ` Subexponential Bound (`Fleischer & Shallit 2020`, p. 8):**
For every exponent `c : ℕ`, there exists `N : ℕ` such that for every DFA `M` with `n ≥ N` states,
`S(L(M))` is recognized by a DFA of `k` states with `k ^ c ≤ 2 ^ n`. -/
theorem fleischerS20_theorem8_subexponential (c : ℕ) :
    ∃ N : ℕ, ∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
      (M : AngDFA α Q), N ≤ Fintype.card Q →
      ∃ (k : ℕ) (D : AngDFA α (Fin k)),
        k ^ c ≤ 2 ^ Fintype.card Q ∧
        ∀ w : List α, D.lang w = true ↔ lexSmallest (dfaLangProp M) w := by
  obtain ⟨N₁, hF⟩ := landauF_subexponential (2 * c)
  obtain ⟨N₂, hP⟩ := poly_le_two_pow (2 * c)
  refine ⟨max 3 (max N₁ N₂), fun α Q _ _ _ _ M hn => ?_⟩
  set n := Fintype.card Q
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨k, D, hk_le, hlang⟩ := fleischerS20_theorem8_exact M
  have hk_bound : k ≤ 14 * n ^ 6 * landauF n := by
    have heq : max n 3 = n := Nat.max_eq_left hn3
    rw [lexSmallestDFABound, heq] at hk_le
    exact hk_le.trans (lexSmallestDFABoundCore_le hn3)
  have hsq : (k ^ c) ^ 2 ≤ (2 ^ n) ^ 2 := calc
    (k ^ c) ^ 2 = k ^ (2 * c) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (14 * n ^ 6 * landauF n) ^ (2 * c) := Nat.pow_le_pow_left hk_bound (2 * c)
    _ = (14 * n ^ 6) ^ (2 * c) * (landauF n) ^ (2 * c) := mul_pow _ _ _
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul (hP n hn2) (hF n hn1)
    _ = (2 ^ n) ^ 2 := by ring
  have hk_c : k ^ c ≤ 2 ^ n := by
    by_contra hgt
    have hlt : 2 ^ n < k ^ c := by omega
    have hsq_lt : (2 ^ n) ^ 2 < (k ^ c) ^ 2 := by
      rw [sq, sq]
      exact Nat.mul_lt_mul'' hlt hlt
    omega
  exact ⟨k, D, hk_c, hlang⟩

-- Helper: lift a DFA over `α` to the order-dual alphabet `OrderDual α`.
private def dualAlphabetDFA {α Q : Type} (M : AngDFA α Q) : AngDFA (OrderDual α) Q where
  start := M.start
  step q a := M.step q (OrderDual.ofDual a)
  accept := M.accept

-- Helper: `dualAlphabetDFA M` evaluates identically on `w` as `M` on `ofDualWord w`.
private theorem dualAlphabetDFA_runFrom {α Q : Type} (M : AngDFA α Q) (q : Q)
    (w : List (OrderDual α)) :
    (dualAlphabetDFA M).runFrom q w = M.runFrom q (ofDualWord w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q (OrderDual.ofDual a))

-- Helper: `dualAlphabetDFA M` accepts `w` iff `M` accepts `ofDualWord w`.
private theorem dualAlphabetDFA_lang {α Q : Type} (M : AngDFA α Q) (w : List (OrderDual α)) :
    (dualAlphabetDFA M).lang w = M.lang (ofDualWord w) := by
  change (dualAlphabetDFA M).accept ((dualAlphabetDFA M).runFrom M.start w) = _
  rw [dualAlphabetDFA_runFrom]; rfl

-- Helper: pull a DFA over `OrderDual α` back to `α`.
private def undualAlphabetDFA {α Q : Type} (D : AngDFA (OrderDual α) Q) : AngDFA α Q where
  start := D.start
  step q a := D.step q (OrderDual.toDual a)
  accept := D.accept

-- Helper: `undualAlphabetDFA D` accepts `w` iff `D` accepts `toDualWord w`.
private theorem undualAlphabetDFA_lang {α Q : Type} (D : AngDFA (OrderDual α) Q) (w : List α) :
    (undualAlphabetDFA D).lang w = D.lang (toDualWord w) := by
  have haux : ∀ q : Q, (undualAlphabetDFA D).runFrom q w = D.runFrom q (toDualWord w) := by
    induction w with
    | nil => intro q; rfl
    | cons a w ih => intro q; exact ih (D.step q (OrderDual.toDual a))
  change (undualAlphabetDFA D).accept ((undualAlphabetDFA D).runFrom D.start w) = _
  rw [haux]; rfl

/-- **Theorem 8 — Symmetric Upper Bound for `B(L)` (`OrderDual` transfer):**
For every `n`-state DFA `M`, `B(L(M))` is recognized by a DFA of at most `lexSmallestDFABound n`
states. -/
theorem fleischerS20_theorem8_lexLargest_exact {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) :
    ∃ (k : ℕ) (D : AngDFA α (Fin k)),
      k ≤ lexSmallestDFABound (Fintype.card Q) ∧
      ∀ w : List α, D.lang w = true ↔ lexLargest (dfaLangProp M) w := by
  obtain ⟨k, D, hk, hlang⟩ := fleischerS20_theorem8_exact (dualAlphabetDFA M)
  refine ⟨k, undualAlphabetDFA D, hk, fun w => ?_⟩
  rw [undualAlphabetDFA_lang, hlang, lexLargest_iff_lexSmallest_dual]
  have hdual_eq : dfaLangProp (dualAlphabetDFA M) = fun u => dfaLangProp M (ofDualWord u) := by
    funext u; simp [dfaLangProp, dualAlphabetDFA_lang]
  rw [hdual_eq]

/-- **Theorem 8 — Symmetric Subexponential Bound for `B(L)`:**
For every `c : ℕ`, there exists `N` such that for every `n ≥ N`-state DFA `M`, `B(L(M))` is
recognized by a DFA of `k` states with `k ^ c ≤ 2 ^ n`. -/
theorem fleischerS20_theorem8_lexLargest_subexponential (c : ℕ) :
    ∃ N : ℕ, ∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
      (M : AngDFA α Q), N ≤ Fintype.card Q →
      ∃ (k : ℕ) (D : AngDFA α (Fin k)),
        k ^ c ≤ 2 ^ Fintype.card Q ∧
        ∀ w : List α, D.lang w = true ↔ lexLargest (dfaLangProp M) w := by
  obtain ⟨N, hN⟩ := fleischerS20_theorem8_subexponential c
  refine ⟨N, fun α Q _ _ _ _ M hn => ?_⟩
  obtain ⟨k, D, hk, hlang⟩ := hN (OrderDual α) Q (dualAlphabetDFA M) hn
  refine ⟨k, undualAlphabetDFA D, hk, fun w => ?_⟩
  rw [undualAlphabetDFA_lang, hlang, lexLargest_iff_lexSmallest_dual]
  have hdual_eq : dfaLangProp (dualAlphabetDFA M) = fun u => dfaLangProp M (ofDualWord u) := by
    funext u; simp [dfaLangProp, dualAlphabetDFA_lang]
  rw [hdual_eq]

/-! ## Section 3: Theorem 9 (`[FS20-E6]` Exact Binary Witness DFA & NFA Lower Bound) -/

/-- The binary witness language `L_k` of Theorem 9 (`false = 0 < true = 1`):
`1^* ∪ ⋃_{i < k} 1^{i+1} 0^{k - i} {1^m | ¬ (p_i ∣ m)}`. -/
def thm9Lang (k : ℕ) (w : List Bool) : Prop :=
  (∃ m : ℕ, w = List.replicate m true) ∨
    ∃ (i : Fin k) (m : ℕ), ¬ (nthPrime i.val ∣ m) ∧
      w = List.replicate (i.val + 1) true ++ List.replicate (k - i.val) false ++
        List.replicate m true

/-- Exact minimal DFA state space for `thm9Lang k` (`[FS20-E6]`):
`(k + 2)` spine states + `k(k - 1)/2` intermediate-zero states + `∑_{i < k} p_i` cycle states +
`1` dead sink = `(k^2 + k + 6) / 2 + ∑_{i < k} p_i` states. -/
inductive Thm9State (k : ℕ) : Type where
  -- All-`1` prefix spine: `j = 0..k` reads `1^j`; `j = k + 1` reads `1^{≥ k + 1}`.
  | spine (j : Fin (k + 2))
  -- Intermediate `0`-chain after `1^{i+1} 0^{r+1}` where `r + 1 < k - i`.
  | zeroChain (i : Fin k) (r : Fin (k - 1 - i.val))
  -- Prime-modulus cycle state after `1^{i+1} 0^{k - i} 1^m` with `m % p_i = r`.
  | cycle (i : Fin k) (r : Fin (nthPrime i.val))
  -- Absorbing dead sink state.
  | dead

noncomputable instance instDecidableEqThm9State (k : ℕ) : DecidableEq (Thm9State k) :=
  Classical.decEq _

/-- Explicit equivalence placing `Thm9State k` into a finite sum of `Fin`/Sigma types. -/
def thm9StateEquiv (k : ℕ) :
    Thm9State k ≃
      (Fin (k + 2) ⊕ (Σ i : Fin k, Fin (k - 1 - i.val))) ⊕
        ((Σ i : Fin k, Fin (nthPrime i.val)) ⊕ Unit) where
  toFun
    | .spine j => Sum.inl (Sum.inl j)
    | .zeroChain i r => Sum.inl (Sum.inr ⟨i, r⟩)
    | .cycle i r => Sum.inr (Sum.inl ⟨i, r⟩)
    | .dead => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (Sum.inl j) => .spine j
    | Sum.inl (Sum.inr ⟨i, r⟩) => .zeroChain i r
    | Sum.inr (Sum.inl ⟨i, r⟩) => .cycle i r
    | Sum.inr (Sum.inr ()) => .dead
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with (j | ⟨i, r⟩) | (⟨i, r⟩ | ⟨⟩) <;> rfl

noncomputable instance instFintypeThm9State (k : ℕ) : Fintype (Thm9State k) :=
  Fintype.ofEquiv _ (thm9StateEquiv k).symm

/-- **Exact State Count of `Thm9State k` (`[FS20-E6]`):**
`Fintype.card (Thm9State k) = (k^2 + k + 6) / 2 + ∑ i : Fin k, nthPrime i.val`.
(Corrects the paper's `k^2 + ∑ p_i` undercount at `k = 1` (`6` vs `3`) and `k = 2` (`11` vs `9`).) -/
theorem thm9State_card (k : ℕ) :
    Fintype.card (Thm9State k) = (k ^ 2 + k + 6) / 2 + ∑ i : Fin k, nthPrime i.val := by
  have hsum_zero : 2 * (∑ i : Fin k, (k - 1 - i.val)) = k * (k - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Fin.sum_univ_succ]
        have htail : (∑ i : Fin k, (k + 1 - 1 - i.succ.val)) =
            ∑ i : Fin k, (k - 1 - i.val) :=
          Finset.sum_congr rfl fun i _ => by simp; omega
        rw [htail, Nat.mul_add, ih]
        simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
        cases k with
        | zero => simp
        | succ m =>
            have h1 : (m + 1) * (m + 1 - 1) = (m + 1) * m := by simp
            have h2 : (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
            omega
  have hcard_eq : Fintype.card (Thm9State k) =
      (k + 2) + (∑ i : Fin k, (k - 1 - i.val)) + (∑ i : Fin k, nthPrime i.val) + 1 := by
    rw [Fintype.card_congr (thm9StateEquiv k)]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit]
    ring
  rw [hcard_eq]
  have h2eq : 2 * ((k + 2) + (∑ i : Fin k, (k - 1 - i.val)) + 1) = k ^ 2 + k + 6 := by
    have hk_cases : k * (k - 1) + 2 * k + 6 = k ^ 2 + k + 6 := by
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  have hdiv : (k ^ 2 + k + 6) / 2 = (k + 2) + (∑ i : Fin k, (k - 1 - i.val)) + 1 := by
    rw [← h2eq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  omega

/-- Concrete binary witness DFA for `thm9Lang k`. -/
noncomputable def thm9DFA (k : ℕ) : AngDFA Bool (Thm9State k) where
  start := .spine ⟨0, Nat.succ_pos _⟩
  step s a :=
    match s, a with
    | .spine j, true =>
        if h : j.val + 1 < k + 2 then .spine ⟨j.val + 1, h⟩
        else .spine ⟨k + 1, Nat.lt_succ_self _⟩
    | .spine j, false =>
        if h1 : 1 ≤ j.val ∧ j.val ≤ k then
          let i : Fin k := ⟨j.val - 1, by omega⟩
          if h2 : 0 < k - 1 - i.val then .zeroChain i ⟨0, h2⟩
          else .cycle i ⟨0, (nthPrime_prime i.val).pos⟩
        else .dead
    | .zeroChain i r, false =>
        if h : r.val + 1 < k - 1 - i.val then .zeroChain i ⟨r.val + 1, h⟩
        else .cycle i ⟨0, (nthPrime_prime i.val).pos⟩
    | .zeroChain _ _, true => .dead
    | .cycle i r, true =>
        .cycle i ⟨(r.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_prime i.val).pos⟩
    | .cycle _ _, false => .dead
    | .dead, _ => .dead
  accept s :=
    match s with
    | .spine _ => true
    | .zeroChain _ _ => false
    | .cycle _ r => decide (r.val ≠ 0)
    | .dead => false

-- Helper: running `thm9DFA k` from `.dead` stays at `.dead`.
private theorem thm9DFA_runFrom_dead (k : ℕ) (w : List Bool) :
    (thm9DFA k).runFrom .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact ih

-- Helper: running `thm9DFA k` from `.cycle i r` on `w` accepts iff `w = 1^m` and `(r + m) % p_i ≠ 0`.
private theorem thm9DFA_runFrom_cycle_accept (k : ℕ) (i : Fin k) (r : Fin (nthPrime i.val))
    (w : List Bool) :
    (thm9DFA k).accept ((thm9DFA k).runFrom (.cycle i r) w) = true ↔
      ∃ m : ℕ, w = List.replicate m true ∧ ¬ (nthPrime i.val ∣ (r.val + m)) := by
  induction w generalizing r with
  | nil =>
      simp only [AngDFA.runFrom_nil, thm9DFA, decide_eq_true_eq]
      constructor
      · intro hr
        refine ⟨0, rfl, ?_⟩
        intro hdvd
        have hlt := r.isLt
        have h0 : r.val = 0 := Nat.eq_zero_of_dvd_of_lt (by simpa using hdvd) hlt
        exact hr h0
      · rintro ⟨m, hm, hndvd⟩
        have hm0 : m = 0 := by
          have := congrArg List.length hm; simpa using this.symm
        subst hm0
        intro hr0; apply hndvd; simp [hr0]
  | cons a w ih =>
      cases a with
      | false =>
          simp only [AngDFA.runFrom_cons]
          change (thm9DFA k).accept ((thm9DFA k).runFrom .dead w) = true ↔ _
          rw [thm9DFA_runFrom_dead]
          constructor
          · intro h; simp [thm9DFA] at h
          · rintro ⟨m, hm, _⟩
            cases m with
            | zero => simp at hm
            | succ m => simp [List.replicate_succ] at hm
      | true =>
          simp only [AngDFA.runFrom_cons]
          let r' : Fin (nthPrime i.val) :=
            ⟨(r.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_prime i.val).pos⟩
          change (thm9DFA k).accept ((thm9DFA k).runFrom (.cycle i r') w) = true ↔ _
          rw [ih r']
          have hmod_dvd : ∀ m' : ℕ,
              (nthPrime i.val ∣ (r'.val + m')) ↔ (nthPrime i.val ∣ (r.val + (m' + 1))) := fun m' => by
            rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
            dsimp only [r']
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r.val + 1 + m' = r.val + (m' + 1) by omega]
          constructor
          · rintro ⟨m', rfl, hndvd⟩
            exact ⟨m' + 1, by simp [List.replicate_succ], fun h => hndvd ((hmod_dvd m').mpr h)⟩
          · rintro ⟨m, hm, hndvd⟩
            cases m with
            | zero => simp at hm
            | succ m' =>
                simp only [List.replicate_succ, List.cons.injEq, true_and] at hm
                exact ⟨m', hm, fun h => hndvd ((hmod_dvd m').mp h)⟩

-- Helper: running `thm9DFA k` from `.zeroChain i r` on `w`.
private theorem thm9DFA_runFrom_zeroChain_accept (k : ℕ) (i : Fin k) :
    ∀ (rem : ℕ) (r : Fin (k - 1 - i.val)), (k - 1 - i.val) - r.val = rem →
      ∀ w : List Bool,
        (thm9DFA k).accept ((thm9DFA k).runFrom (.zeroChain i r) w) = true ↔
          ∃ m : ℕ, ¬ (nthPrime i.val ∣ m) ∧
            w = List.replicate rem false ++ List.replicate m true := by
  intro rem
  induction rem with
  | zero => intro r hr; omega
  | succ rem ih =>
      intro r hr w
      cases w with
      | nil =>
          simp only [AngDFA.runFrom_nil, thm9DFA, Bool.false_eq_true, false_iff]
          rintro ⟨m, _, hm⟩
          have := congrArg List.length hm
          simp only [List.length_nil, List.length_append, List.length_replicate] at this
          omega
      | cons a w =>
          cases a with
          | true =>
              simp only [AngDFA.runFrom_cons]
              change (thm9DFA k).accept ((thm9DFA k).runFrom .dead w) = true ↔ _
              rw [thm9DFA_runFrom_dead]
              simp only [thm9DFA, Bool.false_eq_true, false_iff]
              rintro ⟨m, _, hm⟩
              simp [List.replicate_succ] at hm
          | false =>
              simp only [AngDFA.runFrom_cons]
              by_cases hlt : r.val + 1 < k - 1 - i.val
              · have hstep : (thm9DFA k).step (.zeroChain i r) false =
                    .zeroChain i ⟨r.val + 1, hlt⟩ := by
                  simp only [thm9DFA, hlt, ↓reduceDIte]
                have hris := r.isLt
                rw [hstep, ih ⟨r.val + 1, hlt⟩ (by change k - 1 - i.val - (r.val + 1) = rem; omega) w]
                simp [List.replicate_succ]
              · have hris := r.isLt
                have hrem0 : rem = 0 := by omega
                subst hrem0
                have hstep : (thm9DFA k).step (.zeroChain i r) false =
                    .cycle i ⟨0, (nthPrime_prime i.val).pos⟩ := by
                  simp only [thm9DFA, hlt, ↓reduceDIte]
                rw [hstep, thm9DFA_runFrom_cycle_accept]
                simp only [Nat.zero_add, List.replicate_succ, List.replicate_zero, List.cons_append,
                  List.nil_append, List.cons.injEq, true_and]
                exact ⟨fun ⟨m, hw, hnd⟩ => ⟨m, hnd, hw⟩, fun ⟨m, hnd, hw⟩ => ⟨m, hw, hnd⟩⟩

-- Helper: running `thm9DFA k` from `.spine j` on `w`.
private theorem thm9DFA_runFrom_spine_accept (k : ℕ) (w : List Bool) :
    ∀ j : Fin (k + 2),
      (thm9DFA k).accept ((thm9DFA k).runFrom (.spine j) w) = true ↔
        (∃ m : ℕ, w = List.replicate m true) ∨
          ∃ (i : Fin k) (m : ℕ), j.val ≤ i.val + 1 ∧ ¬ (nthPrime i.val ∣ m) ∧
            w = List.replicate (i.val + 1 - j.val) true ++
              List.replicate (k - i.val) false ++ List.replicate m true := by
  induction w with
  | nil =>
      intro j
      simp only [AngDFA.runFrom_nil, thm9DFA, true_iff]
      exact Or.inl ⟨0, rfl⟩
  | cons a w ih =>
      intro j
      cases a with
      | true =>
          simp only [AngDFA.runFrom_cons]
          by_cases hlt : j.val + 1 < k + 2
          · have hstep : (thm9DFA k).step (.spine j) true = .spine ⟨j.val + 1, hlt⟩ := by
              simp only [thm9DFA, hlt, ↓reduceDIte]
            rw [hstep, ih ⟨j.val + 1, hlt⟩]
            constructor
            · rintro (⟨m, rfl⟩ | ⟨i, m, hle, hnd, rfl⟩)
              · exact Or.inl ⟨m + 1, by simp [List.replicate_succ]⟩
              · have hle' : j.val + 1 ≤ i.val + 1 := hle
                refine Or.inr ⟨i, m, by omega, hnd, ?_⟩
                rw [show i.val + 1 - j.val = (i.val + 1 - (j.val + 1)) + 1 by omega,
                  List.replicate_succ, List.cons_append, List.cons_append]
            · rintro (⟨m, hm⟩ | ⟨i, m, hle, hnd, hm⟩)
              · cases m with
                | zero => simp at hm
                | succ m =>
                    simp only [List.replicate_succ, List.cons.injEq, true_and] at hm
                    exact Or.inl ⟨m, hm⟩
              · by_cases heq : j.val = i.val + 1
                · rw [heq, Nat.sub_self, List.replicate_zero, List.nil_append] at hm
                  have hi_lt := i.isLt
                  rw [show k - i.val = (k - i.val - 1) + 1 by omega,
                    List.replicate_succ, List.cons_append] at hm
                  simp at hm
                · refine Or.inr ⟨i, m, by change j.val + 1 ≤ i.val + 1; omega, hnd, ?_⟩
                  rw [show i.val + 1 - j.val = (i.val + 1 - (j.val + 1)) + 1 by omega,
                    List.replicate_succ, List.cons_append, List.cons_append,
                    List.cons.injEq] at hm
                  exact hm.2
          · have hj_lt := j.isLt
            have hjk : j.val = k + 1 := by omega
            have hstep : (thm9DFA k).step (.spine j) true = .spine ⟨k + 1, Nat.lt_succ_self _⟩ := by
              simp only [thm9DFA, hlt, ↓reduceDIte]
            rw [hstep, ih ⟨k + 1, Nat.lt_succ_self _⟩]
            constructor
            · rintro (⟨m, rfl⟩ | ⟨i, _, hle, _, _⟩)
              · exact Or.inl ⟨m + 1, by simp [List.replicate_succ]⟩
              · have hi_lt := i.isLt; change k + 1 ≤ i.val + 1 at hle; omega
            · rintro (⟨m, hm⟩ | ⟨i, _, hle, _, _⟩)
              · cases m with
                | zero => simp at hm
                | succ m =>
                    simp only [List.replicate_succ, List.cons.injEq, true_and] at hm
                    exact Or.inl ⟨m, hm⟩
              · have hi_lt := i.isLt; omega
      | false =>
          simp only [AngDFA.runFrom_cons]
          by_cases h1 : 1 ≤ j.val ∧ j.val ≤ k
          · let i0 : Fin k := ⟨j.val - 1, by omega⟩
            by_cases h2 : 0 < k - 1 - i0.val
            · have hstep : (thm9DFA k).step (.spine j) false = .zeroChain i0 ⟨0, h2⟩ := by
                simp only [thm9DFA, h1]
                exact dite_eq_left_of_eq_true (eq_true h2)
              rw [hstep, thm9DFA_runFrom_zeroChain_accept k i0 (k - 1 - i0.val) ⟨0, h2⟩ (by simp) w]
              constructor
              · rintro ⟨m, hnd, rfl⟩
                refine Or.inr ⟨i0, m, by dsimp only [i0]; omega, hnd, ?_⟩
                have h0 : i0.val + 1 - j.val = 0 := by dsimp only [i0]; omega
                rw [h0, List.replicate_zero, List.nil_append,
                  show k - i0.val = (k - 1 - i0.val) + 1 by omega,
                  List.replicate_succ, List.cons_append]
              · rintro (⟨m, hm⟩ | ⟨i, m, hle, hnd, hm⟩)
                · cases m with
                  | zero => simp at hm
                  | succ m => simp [List.replicate_succ] at hm
                · have heq_i : i.val + 1 - j.val = 0 := by
                    by_contra hne
                    rw [show i.val + 1 - j.val = (i.val + 1 - j.val - 1) + 1 by omega,
                      List.replicate_succ] at hm
                    simp at hm
                  have hi_eq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
                  subst hi_eq
                  rw [heq_i, List.replicate_zero, List.nil_append,
                    show k - i0.val = (k - 1 - i0.val) + 1 by omega,
                    List.replicate_succ, List.cons_append, List.cons.injEq] at hm
                  exact ⟨m, hnd, hm.2⟩
            · have hstep : (thm9DFA k).step (.spine j) false =
                  .cycle i0 ⟨0, (nthPrime_prime i0.val).pos⟩ := by
                simp only [thm9DFA, h1]
                exact dite_eq_right_of_eq_false (eq_false h2)
              rw [hstep, thm9DFA_runFrom_cycle_accept]
              constructor
              · rintro ⟨m, rfl, hnd⟩
                refine Or.inr ⟨i0, m, by dsimp only [i0]; omega, by simpa using hnd, ?_⟩
                have h0 : i0.val + 1 - j.val = 0 := by dsimp only [i0]; omega
                have hk1 : k - i0.val = 1 := by omega
                rw [h0, hk1]; simp
              · rintro (⟨m, hm⟩ | ⟨i, m, hle, hnd, hm⟩)
                · cases m with
                  | zero => simp at hm
                  | succ m => simp [List.replicate_succ] at hm
                · have heq_i : i.val + 1 - j.val = 0 := by
                    by_contra hne
                    rw [show i.val + 1 - j.val = (i.val + 1 - j.val - 1) + 1 by omega,
                      List.replicate_succ] at hm
                    simp at hm
                  have hi_eq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
                  subst hi_eq
                  have hk1 : k - i0.val = 1 := by omega
                  rw [heq_i, hk1] at hm
                  simp only [List.replicate_zero, List.nil_append, List.replicate_one,
                    List.cons_append, List.cons.injEq, true_and] at hm
                  exact ⟨m, hm, by simpa using hnd⟩
          · have hstep : (thm9DFA k).step (.spine j) false = .dead := by simp [thm9DFA, h1]
            rw [hstep, thm9DFA_runFrom_dead]
            simp only [thm9DFA, Bool.false_eq_true, false_iff]
            rintro (⟨m, hm⟩ | ⟨i, m, hle, _, hm⟩)
            · cases m with
              | zero => simp at hm
              | succ m => simp [List.replicate_succ] at hm
            · have heq_i : i.val + 1 - j.val = 0 := by
                by_contra hne
                rw [show i.val + 1 - j.val = (i.val + 1 - j.val - 1) + 1 by omega,
                  List.replicate_succ, List.cons_append, List.cons_append] at hm
                simp at hm
              omega

/-- Exact language correctness of `thm9DFA k`. -/
theorem thm9DFA_lang_iff (k : ℕ) (w : List Bool) :
    (thm9DFA k).lang w = true ↔ thm9Lang k w := by
  change (thm9DFA k).accept ((thm9DFA k).runFrom (.spine ⟨0, Nat.succ_pos _⟩) w) = true ↔ _
  rw [thm9DFA_runFrom_spine_accept]
  unfold thm9Lang
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, m, _, hnd, hw⟩
    exact ⟨i, m, hnd, by simpa using hw⟩
  · rintro ⟨i, m, hnd, hw⟩
    exact ⟨i, m, Nat.zero_le _, hnd, by simpa using hw⟩

-- Helper: extract a concrete state sequence from `N.reaches q (List.replicate L a) q'`.
private theorem nfa_reaches_replicate_trace {Q α : Type} (N : RS59NFA Q α) (a : α) :
    ∀ (L : ℕ) (q q' : Q), N.reaches q (List.replicate L a) q' →
      ∃ f : Fin (L + 1) → Q, f 0 = q ∧ f (Fin.last L) = q' ∧
        ∀ t : Fin L, N.step (f t.castSucc) a (f t.succ) = true := by
  intro L
  induction L with
  | zero =>
      intro q q' h
      rw [List.replicate_zero, RS59NFA.reaches_nil] at h
      subst h
      exact ⟨fun _ => q, rfl, rfl, fun t => Fin.elim0 t⟩
  | succ L ih =>
      intro q q' h
      rw [List.replicate_succ, RS59NFA.reaches_cons] at h
      obtain ⟨q₁, hstep, hrest⟩ := h
      obtain ⟨f, hf0, hflast, hfstep⟩ := ih q₁ q' hrest
      refine ⟨Fin.cons q f, rfl, hflast, fun t => ?_⟩
      cases t using Fin.cases with
      | zero => simpa [hf0] using hstep
      | succ t => exact hfstep t

-- Helper: rebuild `N.reaches` on `List.replicate (b - a) sym` from a trace `f`.
private theorem nfa_reaches_of_trace_slice {Q α : Type} (N : RS59NFA Q α) (sym : α)
    {L : ℕ} (f : Fin (L + 1) → Q)
    (hfstep : ∀ t : Fin L, N.step (f t.castSucc) sym (f t.succ) = true) :
    ∀ (a len : ℕ) (h : a + len ≤ L),
      N.reaches (f ⟨a, by omega⟩) (List.replicate len sym) (f ⟨a + len, by omega⟩) := by
  intro a len
  induction len generalizing a with
  | zero => intro h; simp
  | succ len ih =>
      intro h
      rw [List.replicate_succ, RS59NFA.reaches_cons]
      refine ⟨f ⟨a + 1, by omega⟩, hfstep ⟨a, by omega⟩, ?_⟩
      have hrec := ih (a + 1) (by omega)
      simpa only [show a + 1 + len = a + (len + 1) by omega] using hrec

-- Helper: product of pairwise coprime numbers dividing `M` divides `M`.
private theorem prod_fin_dvd_of_coprime {k M : ℕ} (g : Fin k → ℕ)
    (hcop : ∀ i j : Fin k, i ≠ j → Nat.Coprime (g i) (g j))
    (hdvd : ∀ i : Fin k, g i ∣ M) : (∏ i : Fin k, g i) ∣ M := by
  have hcop_prod : ∀ (a : Fin k) (s : Finset (Fin k)), a ∉ s →
      Nat.Coprime (g a) (∏ i ∈ s, g i) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert b t hb iht =>
        intro ha
        rw [Finset.prod_insert hb, Nat.coprime_mul_iff_right]
        have hab : a ≠ b := fun h => ha (h ▸ Finset.mem_insert_self b t)
        exact ⟨hcop a b hab, iht (fun h => ha (Finset.mem_insert_of_mem h))⟩
  have haux : ∀ s : Finset (Fin k), (∏ i ∈ s, g i) ∣ M := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact (hcop_prod a s ha).mul_dvd_of_dvd_of_dvd (hdvd a) ih
  exact haux Finset.univ

/-- **Theorem 9 — Exact Primorial NFA Lower Bound (`Fleischer & Shallit 2020`, p. 8–9):**
For every `k ≥ 1`, every NFA recognizing `S(thm9Lang k)` has at least `∏ i : Fin k, nthPrime i.val`
states. -/
theorem thm9_nfa_lb (k : ℕ) (hk : 1 ≤ k) {Q : Type} [Fintype Q] (N : RS59NFA Q Bool)
    (hacc : ∀ w : List Bool, N.accepts w ↔ lexSmallest (thm9Lang k) w) :
    (∏ i : Fin k, nthPrime i.val) ≤ Fintype.card Q := by
  set P := ∏ i : Fin k, nthPrime i.val
  have hP_pos : 0 < P :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (nthPrime_prime i.val).ne_zero)
  -- Step 1: `1^{k + 1 + P} ∈ S(thm9Lang k)`.
  have h1_min : lexSmallest (thm9Lang k) (List.replicate (k + 1 + P) true) := by
    refine ⟨Or.inl ⟨k + 1 + P, rfl⟩, fun v hv hvlen => ?_⟩
    rcases hv with ⟨m, rfl⟩ | ⟨i, m, hndvd, rfl⟩
    · simp only [List.length_replicate] at hvlen
      subst hvlen; exact radixLe_refl _
    · exfalso
      simp only [List.length_append, List.length_replicate] at hvlen
      have hmP : m = P := by omega
      subst hmP
      exact hndvd (Finset.dvd_prod_of_mem (fun j : Fin k => nthPrime j.val) (Finset.mem_univ i))
  -- Step 2: Suppose `|Q| < P`; extract a pumping loop of length `1 ≤ ℓ < P` inside an accepting run.
  by_contra hlt_Q
  have hQ_lt_P : Fintype.card Q < P := by omega
  obtain ⟨q₀, q₁, hst, hreach, hfin⟩ := (hacc _).mpr h1_min
  obtain ⟨f, hf0, hflast, hfstep⟩ := nfa_reaches_replicate_trace N true (k + 1 + P) q₀ q₁ hreach
  let g : Fin (Fintype.card Q + 1) → Q := fun t => f ⟨t.val, by omega⟩
  have hnot_inj : ¬ Function.Injective g := fun hinj => by
    have := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin] at this
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
  -- WLOG `a.val < b.val`.
  have hpair : ∃ u v : Fin (Fintype.card Q + 1), u.val < v.val ∧ g u = g v := by
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨a, b, hlt, hab_eq⟩
    · exact False.elim (hab_ne (Fin.ext heq))
    · exact ⟨b, a, hgt, hab_eq.symm⟩
  obtain ⟨u, v, huv_lt, huv_eq⟩ := hpair
  let ℓ := v.val - u.val
  have hℓ_pos : 1 ≤ ℓ := by omega
  have hℓ_lt_P : ℓ < P := by omega
  -- Pump the loop `u → v` once to accept `1^{k + 1 + P + ℓ}`.
  have hseg1 : N.reaches q₀ (List.replicate u.val true) (g u) := by
    have := nfa_reaches_of_trace_slice N true f hfstep 0 u.val (by omega)
    simpa [hf0, g] using this
  have hloop : N.reaches (g u) (List.replicate ℓ true) (g u) := by
    have := nfa_reaches_of_trace_slice N true f hfstep u.val ℓ (by omega)
    have hidx : (⟨u.val + ℓ, by omega⟩ : Fin (k + 1 + P + 1)) = ⟨v.val, by omega⟩ :=
      Fin.ext (by dsimp only [ℓ]; omega)
    rw [hidx] at this
    simpa [g, huv_eq] using this
  have hseg3 : N.reaches (g u) (List.replicate (k + 1 + P - u.val) true) q₁ := by
    have := nfa_reaches_of_trace_slice N true f hfstep u.val (k + 1 + P - u.val) (by omega)
    have hidx : (⟨u.val + (k + 1 + P - u.val), by omega⟩ : Fin (k + 1 + P + 1)) =
        Fin.last (k + 1 + P) := Fin.ext (by simp; omega)
    rw [hidx, hflast] at this
    simpa [g] using this
  have hpump_reach : N.reaches q₀ (List.replicate (k + 1 + P + ℓ) true) q₁ := by
    have h12 : N.reaches q₀ (List.replicate (u.val + ℓ) true) (g u) := by
      rw [List.replicate_add, RS59NFA.reaches_append]
      exact ⟨g u, hseg1, hloop⟩
    have hall : N.reaches q₀ (List.replicate ((u.val + ℓ) + (k + 1 + P - u.val)) true) q₁ := by
      rw [List.replicate_add, RS59NFA.reaches_append]
      exact ⟨g u, h12, hseg3⟩
    simpa only [show (u.val + ℓ) + (k + 1 + P - u.val) = k + 1 + P + ℓ by omega] using hall
  have hpump_min : lexSmallest (thm9Lang k) (List.replicate (k + 1 + P + ℓ) true) :=
    (hacc _).mp ⟨q₀, q₁, hst, hpump_reach, hfin⟩
  -- Step 3: Some prime `p_i` does not divide `ℓ`, hence does not divide `P + ℓ`.
  have hex_i : ∃ i : Fin k, ¬ (nthPrime i.val ∣ ℓ) := by
    by_contra hall
    push Not at hall
    have hdvd_P : P ∣ ℓ := prod_fin_dvd_of_coprime (fun i : Fin k => nthPrime i.val)
      (fun i j hij => nthPrime_coprime (fun h => hij (Fin.ext h))) hall
    have hle := Nat.le_of_dvd hℓ_pos hdvd_P
    omega
  obtain ⟨i, hi_ndvd⟩ := hex_i
  have hi_ndvd_sum : ¬ (nthPrime i.val ∣ (P + ℓ)) := by
    intro hdvd
    have hiP : nthPrime i.val ∣ P :=
      Finset.dvd_prod_of_mem (fun j : Fin k => nthPrime j.val) (Finset.mem_univ i)
    exact hi_ndvd ((Nat.dvd_add_right hiP).mp hdvd)
  let w_alt := List.replicate (i.val + 1) true ++ List.replicate (k - i.val) false ++
    List.replicate (P + ℓ) true
  have hw_alt_mem : thm9Lang k w_alt := Or.inr ⟨i, P + ℓ, hi_ndvd_sum, rfl⟩
  have hw_alt_len : w_alt.length = (List.replicate (k + 1 + P + ℓ) true).length := by
    simp only [w_alt, List.length_append, List.length_replicate]; omega
  have hw_alt_lt : radixLt w_alt (List.replicate (k + 1 + P + ℓ) true) := by
    refine Or.inr ⟨hw_alt_len, ?_⟩
    rw [lexLt_iff_factor hw_alt_len]
    refine ⟨List.replicate (i.val + 1) true, false, true,
      List.replicate (k - i.val - 1) false ++ List.replicate (P + ℓ) true,
      List.replicate (k - i.val - 1 + P + ℓ) true, ?_, ?_, by simp; omega, by decide⟩
    · simp only [w_alt, List.append_assoc]
      have hki : List.replicate (k - i.val) false = false :: List.replicate (k - i.val - 1) false := by
        have h : k - i.val = (k - i.val - 1) + 1 := by omega
        conv_lhs => rw [h, List.replicate_succ]
      rw [hki, List.cons_append]
    · rw [show k + 1 + P + ℓ = (i.val + 1) + ((k - i.val - 1 + P + ℓ) + 1) by omega,
        List.replicate_add]
      rfl
  exact (radixLe_iff_not_radixLt _ _).mp (hpump_min.2 w_alt hw_alt_mem hw_alt_len) hw_alt_lt

-- Helper: `nthPrime i ≥ i + 2` for all `i : ℕ`.
private theorem add_two_le_nthPrime (i : ℕ) : i + 2 ≤ nthPrime i := by
  induction i with
  | zero => exact (nthPrime_prime 0).two_le
  | succ i ih =>
      have hlt : nthPrime i < nthPrime (i + 1) := nthPrime_strictMono (Nat.lt_succ_self i)
      omega

-- Helper: `Fintype.card (Thm9State k) ≤ 2 * (∑ i ∈ Finset.range k, nthPrime i) + 3` for all `k`.
private theorem thm9State_card_le_two_sum (k : ℕ) :
    Fintype.card (Thm9State k) ≤ 2 * (∑ i ∈ Finset.range k, nthPrime i) + 3 := by
  have hsum_fin : (∑ i : Fin k, nthPrime i.val) = ∑ i ∈ Finset.range k, nthPrime i :=
    Fin.sum_univ_eq_sum_range nthPrime k
  rw [thm9State_card, hsum_fin]
  have hlb_all : ∀ m : ℕ, m ^ 2 + 3 * m ≤ 2 * ∑ i ∈ Finset.range m, nthPrime i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Nat.mul_add]
        have hp := add_two_le_nthPrime m
        have hstep : (m + 1) ^ 2 + 3 * (m + 1) = (m ^ 2 + 3 * m) + 2 * (m + 2) := by ring
        linarith
  have hlb := hlb_all k
  have hdiv : (k ^ 2 + k + 6) / 2 ≤ (∑ i ∈ Finset.range k, nthPrime i) + 3 := by omega
  omega

-- Helper: pad any `AngDFA α Q` with `n - Fintype.card Q` unreachable states to `Fin n`.
private def padDFAPlus {α Q : Type} (M : AngDFA α Q) (extra : ℕ) :
    AngDFA α (Q ⊕ Fin extra) where
  start := Sum.inl M.start
  step s a := match s with | Sum.inl q => Sum.inl (M.step q a) | Sum.inr d => Sum.inr d
  accept s := match s with | Sum.inl q => M.accept q | Sum.inr _ => false

private theorem padDFAPlus_runFrom {α Q : Type} (M : AngDFA α Q) (extra : ℕ)
    (q : Q) (u : List α) :
    (padDFAPlus M extra).runFrom (Sum.inl q) u = Sum.inl (M.runFrom q u) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (M.step q a)

private noncomputable def padDFAToExact {α Q : Type} [Fintype Q] (M : AngDFA α Q)
    (n : ℕ) (h : Fintype.card Q ≤ n) : AngDFA α (Fin n) :=
  have hcard : Fintype.card (Q ⊕ Fin (n - Fintype.card Q)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  (padDFAPlus M (n - Fintype.card Q)).mapEquiv ((Fintype.equivFin _).trans (finCongr hcard))

-- Helper: `padDFAToExact` preserves the accepted language verbatim.
private theorem padDFAToExact_lang {α Q : Type} [Fintype Q] (M : AngDFA α Q)
    (n : ℕ) (h : Fintype.card Q ≤ n) :
    (padDFAToExact M n h).lang = M.lang := by
  unfold padDFAToExact
  rw [AngDFA.mapEquiv_lang]
  funext w
  change (padDFAPlus M (n - Fintype.card Q)).accept
    ((padDFAPlus M (n - Fintype.card Q)).runFrom (Sum.inl M.start) w) = _
  rw [padDFAPlus_runFrom]
  rfl

/-- **Theorem 9 — `landauG` Family Lower Bound:**
For every `n ≥ 7`, there exists an `n`-state binary DFA `A` such that every NFA recognizing
`S(L(A))` has at least `landauG ((n - 3) / 2)` states. -/
theorem fleischerS20_theorem9_landauG (n : ℕ) (hn : 7 ≤ n) :
    ∃ A : AngDFA Bool (Fin n),
      ∀ (Q : Type) [Fintype Q] (N : RS59NFA Q Bool),
        (∀ w : List Bool, N.accepts w ↔ lexSmallest (dfaLangProp A) w) →
        landauG ((n - 3) / 2) ≤ Fintype.card Q := by
  let m := (n - 3) / 2
  let k := landauGPrefixLen m
  have hm2 : 2 ≤ m := by omega
  have hk_pos : 1 ≤ k := by
    have h1 : 1 ∈ (Finset.range (m + 1)).filter fun r => (∑ i ∈ Finset.range r, nthPrime i) ≤ m := by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.sum_range_one]
      have hp0 : nthPrime 0 = 2 := by
        unfold nthPrime
        exact Nat.nth_prime_zero_eq_two
      omega
    exact Finset.le_sup (f := id) h1
  have hsum_le : (∑ i ∈ Finset.range k, nthPrime i) ≤ m := (landauGPrefixLen_spec m).2
  have hcard_le : Fintype.card (Thm9State k) ≤ n := by
    have := thm9State_card_le_two_sum k
    omega
  refine ⟨padDFAToExact (thm9DFA k) n hcard_le, fun Q _ N hacc => ?_⟩
  have hlang : ∀ w, dfaLangProp (padDFAToExact (thm9DFA k) n hcard_le) w ↔ thm9Lang k w := by
    intro w; simp [dfaLangProp, padDFAToExact_lang, thm9DFA_lang_iff]
  have hacc' : ∀ w, N.accepts w ↔ lexSmallest (thm9Lang k) w := by
    intro w
    rw [hacc w]
    have hfn : dfaLangProp (padDFAToExact (thm9DFA k) n hcard_le) = thm9Lang k := by
      funext u; exact propext (hlang u)
    rw [hfn]
  have hlb := thm9_nfa_lb k hk_pos N hacc'
  have hprod : (∏ i : Fin k, nthPrime i.val) = landauG m := by
    unfold landauG
    exact Fin.prod_univ_eq_prod_range nthPrime k
  rwa [hprod] at hlb

-- Helper: number of primes `≤ 2 * r` is at most `r` for `r ≥ 2` (2 plus odd numbers in `[3, 2r]`).
private theorem card_primes_le_two_mul {r : ℕ} (hr : 2 ≤ r) :
    ((Finset.range (2 * r + 1)).filter Nat.Prime).card ≤ r := by
  let Pm := (Finset.range (2 * r + 1)).filter Nat.Prime
  let f : ℕ → ℕ := fun p => if p = 2 then 0 else (p - 1) / 2
  have hmaps : ∀ p ∈ Pm, f p ∈ Finset.range r := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hlt := Finset.mem_range.mp hpf.1
    rw [Finset.mem_range]
    dsimp only [f]
    split_ifs with h2
    · omega
    · omega
  have hinj : Set.InjOn f (Pm : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_filter.mp hp₁
    have h2 := Finset.mem_filter.mp hp₂
    dsimp only [f] at heq
    by_cases e1 : p₁ = 2 <;> by_cases e2 : p₂ = 2
    · exact e1.trans e2.symm
    · simp only [e1, e2, ↓reduceIte] at heq
      have hp2_ge3 : 3 ≤ p₂ := by have := h2.2.two_le; omega
      omega
    · simp only [e1, e2, ↓reduceIte] at heq
      have hp1_ge3 : 3 ≤ p₁ := by have := h1.2.two_le; omega
      omega
    · simp only [e1, e2, ↓reduceIte] at heq
      have ho1 : p₁ % 2 = 1 := (h1.2.eq_two_or_odd.resolve_left e1)
      have ho2 : p₂ % 2 = 1 := (h2.2.eq_two_or_odd.resolve_left e2)
      omega
  have hle : Pm.card ≤ (Finset.range r).card := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using hle

-- Helper: cube vs `2^m` bound (`m ≥ 10 → m^3 ≤ 2^m`).
private theorem cube_le_two_pow_local {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have hstep : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by nlinarith
      calc
        (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
        _ ≤ m ^ 3 + m ^ 3 := Nat.add_le_add_left hstep _
        _ = 2 * m ^ 3 := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']

-- Helper: Chebyshev-style primorial lower bound `2 ^ r ≤ ∏_{p ≤ 2r, p prime} p` for `r ≥ 2^65`.
private theorem two_pow_le_prod_primes {r : ℕ} (hr : 2 ^ 65 ≤ r) :
    2 ^ r ≤ ∏ p ∈ (Finset.range (2 * r + 1)).filter Nat.Prime, p := by
  let Pm := (Finset.range (2 * r + 1)).filter Nat.Prime
  let s := Nat.sqrt (2 * r)
  have h_cb := Nat.four_pow_le_two_mul_add_one_mul_centralBinom r
  rw [Nat.centralBinom_eq_two_mul_choose] at h_cb
  have h_split : (2 * r).choose r ≤ (2 * r) ^ s * ∏ p ∈ Pm, p := by
    rw [← Nat.prod_pow_factorization_choose (2 * r) r (by omega),
      ← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * r + 1)) (· ≤ s)]
    have h_filt_eq : ∀ Q : Finset ℕ,
        (∏ p ∈ Q, p ^ ((2 * r).choose r).factorization p) =
          ∏ p ∈ Q.filter Nat.Prime, p ^ ((2 * r).choose r).factorization p := fun Q => by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
      have hnp : ¬p.Prime := fun hpr => hpnot (Finset.mem_filter.mpr ⟨hp, hpr⟩)
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    let Psmall := ((Finset.range (2 * r + 1)).filter (· ≤ s)).filter Nat.Prime
    let Pbig := ((Finset.range (2 * r + 1)).filter fun p => ¬p ≤ s).filter Nat.Prime
    have h1 : (∏ p ∈ Psmall, p ^ ((2 * r).choose r).factorization p) ≤ (2 * r) ^ s := by
      have hcard : Psmall.card ≤ s := by
        have hsub : Psmall ⊆ Finset.Icc 1 s := fun p hp => by
          have hp1 := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨hp1.2.pos, (Finset.mem_filter.mp hp1.1).2⟩
        exact (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 s)
      calc
        ∏ p ∈ Psmall, p ^ ((2 * r).choose r).factorization p ≤ ∏ _p ∈ Psmall, (2 * r) :=
          Finset.prod_le_prod fun _ _ => Nat.pow_factorization_choose_le (by omega)
        _ = (2 * r) ^ Psmall.card := by simp
        _ ≤ (2 * r) ^ s := Nat.pow_le_pow_right (by omega) hcard
    have h2 : (∏ p ∈ Pbig, p ^ ((2 * r).choose r).factorization p) ≤ ∏ p ∈ Pm, p := by
      have hle_p : (∏ p ∈ Pbig, p ^ ((2 * r).choose r).factorization p) ≤ ∏ p ∈ Pbig, p :=
        Finset.prod_le_prod fun p hp => by
          have hp1 := Finset.mem_filter.mp hp
          have hp_gt : s < p := by have := (Finset.mem_filter.mp hp1.1).2; omega
          have hexp1 : ((2 * r).choose r).factorization p ≤ 1 :=
            Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hp_gt)
          calc
            p ^ ((2 * r).choose r).factorization p ≤ p ^ 1 :=
              Nat.pow_le_pow_right hp1.2.pos hexp1
            _ = p := pow_one p
      have hsub : Pbig ⊆ Pm := fun p hp => by
        have hp1 := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1.1).1, hp1.2⟩
      exact hle_p.trans (Finset.prod_le_prod_of_subset_of_one_le hsub
        fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
    rw [h_filt_eq ((Finset.range (2 * r + 1)).filter (· ≤ s)),
      h_filt_eq ((Finset.range (2 * r + 1)).filter fun p => ¬p ≤ s)]
    exact Nat.mul_le_mul h1 h2
  let L := Nat.clog 2 (2 * r + 1)
  have h66_lt_L : 66 < L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by
    calc 2 ^ 66 = 2 * 2 ^ 65 := by ring
      _ ≤ 2 * r := Nat.mul_le_mul_left 2 hr
      _ < 2 * r + 1 := Nat.lt_succ_self _)
  have h16L2 : 16 * L ^ 2 ≤ 2 * r := by
    have hpow : 64 * (L - 1) ^ 2 < 2 * r + 1 := calc
      64 * (L - 1) ^ 2 ≤ (L - 1) * (L - 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (L - 1) ^ 3 := by ring
      _ ≤ 2 ^ (L - 1) := cube_le_two_pow_local (by omega)
      _ < 2 * r + 1 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    have hL2 : L ≤ 2 * (L - 1) := by omega
    have h16 : 16 * L ^ 2 ≤ 16 * (2 * (L - 1)) ^ 2 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hL2 2)
    have h64 : 16 * (2 * (L - 1)) ^ 2 = 64 * (L - 1) ^ 2 := by ring
    omega
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : (s + 1) ^ 2 ≤ 8 * r := by
    have h_sqrt : s ^ 2 ≤ 2 * r := Nat.sqrt_le' (2 * r)
    have h4s : (s + 1) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    omega
  have hLs_le_r : L * (s + 1) ≤ r := by
    have hsq : (L * (s + 1)) ^ 2 ≤ r ^ 2 := calc
      (L * (s + 1)) ^ 2 = L ^ 2 * (s + 1) ^ 2 := by ring
      _ ≤ L ^ 2 * (8 * r) := Nat.mul_le_mul_left _ hs_sq
      _ = (8 * L ^ 2) * r := by ring
      _ ≤ r * r := Nat.mul_le_mul_right r (by omega)
      _ = r ^ 2 := by ring
    by_contra hgt
    have hlt : r < L * (s + 1) := by omega
    nlinarith
  have h_small : (2 * r + 1) * (2 * r) ^ s ≤ 2 ^ r := by
    have h2L : 2 * r + 1 ≤ 2 ^ L := Nat.le_pow_clog (by decide) (2 * r + 1)
    calc
      (2 * r + 1) * (2 * r) ^ s ≤ (2 ^ L) * (2 ^ L) ^ s :=
        Nat.mul_le_mul h2L (Nat.pow_le_pow_left (le_trans (Nat.le_succ _) h2L) s)
      _ = 2 ^ (L * (s + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hLs_le_r
  have h4r : 2 ^ r * 2 ^ r ≤ 2 ^ r * ∏ p ∈ Pm, p := calc
    2 ^ r * 2 ^ r = 4 ^ r := by rw [← pow_add, show 4 = 2 ^ 2 from rfl, ← pow_mul]; congr 1; ring
    _ ≤ (2 * r + 1) * (2 * r).choose r := h_cb
    _ ≤ (2 * r + 1) * ((2 * r) ^ s * ∏ p ∈ Pm, p) := Nat.mul_le_mul_left _ h_split
    _ = ((2 * r + 1) * (2 * r) ^ s) * ∏ p ∈ Pm, p := by ring
    _ ≤ 2 ^ r * ∏ p ∈ Pm, p := Nat.mul_le_mul h_small le_rfl
  exact Nat.le_of_mul_le_mul_left h4r (pow_pos (by decide) r)

/-- **Theorem 9 — Pure-`ℕ` `2 ^ √(n / 4)` NFA Lower Bound (`[FS20-E6]`):**
For all sufficiently large `n`, there exists an `n`-state binary DFA `A` such that every NFA
recognizing `S(L(A))` has at least `2 ^ Nat.sqrt (n / 4)` states. -/
theorem fleischerS20_theorem9_exp_sqrt_lb :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ A : AngDFA Bool (Fin n),
        ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
          (∀ w : List Bool, NFA.accepts w ↔ lexSmallest (dfaLangProp A) w) →
          2 ^ Nat.sqrt (n / 4) ≤ Fintype.card Q := by
  let M₀ := 2 ^ 65
  refine ⟨4 * M₀ ^ 2, fun n hn => ?_⟩
  let r := Nat.sqrt (n / 4)
  have hr_ge : M₀ ≤ r := Nat.le_sqrt.mpr (by
    have : 4 * (M₀ * M₀) = 4 * M₀ ^ 2 := by ring
    omega)
  have hr_ge3 : 3 ≤ r := le_trans (by decide : 3 ≤ 2 ^ 65) hr_ge
  have h4r_le : 4 * r ^ 2 ≤ n := by
    have hsq : r ^ 2 ≤ n / 4 := Nat.sqrt_le' (n / 4)
    have hmul : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
    omega
  let Pm := (Finset.range (2 * r + 1)).filter Nat.Prime
  let k := Nat.count Nat.Prime (2 * r + 1)
  have hk_card : k = Pm.card := Nat.count_eq_card_filter_range (p := Nat.Prime) (2 * r + 1)
  have hk_img : Pm = (Finset.range k).image nthPrime := by
    ext p
    simp only [Pm, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hp_lt, hp⟩
      have hp_rng : p ∈ Set.range nthPrime := by
        rw [show Set.range nthPrime = { q | Nat.Prime q } from
          Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
        exact hp
      obtain ⟨i, rfl⟩ := hp_rng
      refine ⟨i, ?_, rfl⟩
      by_contra hge
      have hcnt_p := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
      have hlt : i < k := calc
        i = Nat.count Nat.Prime (nthPrime i) := hcnt_p.symm
        _ < Nat.count Nat.Prime (nthPrime i + 1) :=
          Nat.count_lt_count_succ_iff.mpr (nthPrime_prime i)
        _ ≤ k := Nat.count_monotone Nat.Prime (by omega)
      exact hge hlt
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, nthPrime_prime i⟩
      by_contra hge
      have hcnt := Nat.count_monotone Nat.Prime (by omega : 2 * r + 1 ≤ nthPrime i)
      have hci : Nat.count Nat.Prime (nthPrime i) = i :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
      rw [hci] at hcnt
      omega
  have hk_pos : 1 ≤ k := by
    rw [hk_card]
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  have hk_le_r : k ≤ r := by
    rw [hk_card]
    exact card_primes_le_two_mul (by omega)
  have hsum_le : (∑ i : Fin k, nthPrime i.val) ≤ 2 * r ^ 2 := by
    have hEq : ∑ p ∈ Pm, p = ∑ i ∈ Finset.range k, nthPrime i := by
      rw [hk_img, Finset.sum_image (fun i _ j _ hij => nthPrime_strictMono.injective hij)]
    rw [Fin.sum_univ_eq_sum_range, ← hEq]
    calc
      ∑ p ∈ Pm, p ≤ ∑ _p ∈ Pm, (2 * r) := Finset.sum_le_sum fun p hp => by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
      _ = Pm.card * (2 * r) := by simp
      _ ≤ r * (2 * r) := Nat.mul_le_mul_right _ (card_primes_le_two_mul (by omega))
      _ = 2 * r ^ 2 := by ring
  have hcard_le : Fintype.card (Thm9State k) ≤ n := by
    rw [thm9State_card]
    have hquad : (k ^ 2 + k + 6) / 2 ≤ r ^ 2 := by
      have hk2 : k ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hk_le_r 2
      have hr_ineq : r + 6 ≤ r ^ 2 := by nlinarith
      omega
    omega
  refine ⟨padDFAToExact (thm9DFA k) n hcard_le, fun Q _ NFA hacc => ?_⟩
  have hlang : dfaLangProp (padDFAToExact (thm9DFA k) n hcard_le) = thm9Lang k := by
    funext w; exact propext (by simp [dfaLangProp, padDFAToExact_lang, thm9DFA_lang_iff])
  have hlb := thm9_nfa_lb k hk_pos NFA (fun w => by rw [hacc w, hlang])
  have hprod_eq : (∏ i : Fin k, nthPrime i.val) = ∏ p ∈ Pm, p := by
    rw [Fin.prod_univ_eq_prod_range, hk_img,
      Finset.prod_image (fun i _ j _ hij => nthPrime_strictMono.injective hij)]
  rw [hprod_eq] at hlb
  exact (two_pow_le_prod_primes hr_ge).trans hlb

/-- **Theorem 9 — Pure-`ℕ` Superpolynomial NFA Lower Bound:**
For every exponent `c : ℕ`, there exists `N` such that for every `n ≥ N`, there is an `n`-state
binary DFA whose `S(L)` requires at least `n ^ c` states in every NFA. -/
theorem fleischerS20_theorem9_superpolynomial (c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ A : AngDFA Bool (Fin n),
        ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
          (∀ w : List Bool, NFA.accepts w ↔ lexSmallest (dfaLangProp A) w) →
          n ^ c ≤ Fintype.card Q := by
  obtain ⟨N₀, hG⟩ := landauG_superpolynomial (c + 1)
  refine ⟨max 16 (max (2 * N₀ + 6) (2 * 4 ^ c + 6)), fun n hn => ?_⟩
  have hn7 : 7 ≤ n := by omega
  have hm_ge : N₀ ≤ (n - 3) / 2 := by omega
  have hm4 : 4 ^ c ≤ (n - 3) / 2 := by omega
  obtain ⟨A, hA⟩ := fleischerS20_theorem9_landauG n hn7
  refine ⟨A, fun Q _ NFA hacc => ?_⟩
  have h1 := hA Q NFA hacc
  have h2 := hG ((n - 3) / 2) hm_ge
  have h3 : n ^ c ≤ ((n - 3) / 2) ^ (c + 1) := by
    have h4m : n ≤ 4 * ((n - 3) / 2) := by omega
    calc
      n ^ c ≤ (4 * ((n - 3) / 2)) ^ c := Nat.pow_le_pow_left h4m c
      _ = 4 ^ c * ((n - 3) / 2) ^ c := mul_pow _ _ _
      _ ≤ ((n - 3) / 2) * ((n - 3) / 2) ^ c := Nat.mul_le_mul_right _ hm4
      _ = ((n - 3) / 2) ^ (c + 1) := by rw [pow_succ']
  exact h3.trans (h2.trans h1)

/-! ## Section 4: Corollaries 10 and 11 (Matching Tight Bounds for `S(L)` and `B(L)`) -/

/-- **Corollary 10 (`Fleischer & Shallit 2020`, p. 9):**
Matching subexponential DFA upper bound and `2 ^ √(n / 4)` / superpolynomial NFA lower bound
for recognizing `S(L)`. -/
theorem fleischerS20_corollary10 :
    (∀ c : ℕ, ∃ N : ℕ, ∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
        (M : AngDFA α Q), N ≤ Fintype.card Q →
        ∃ (k : ℕ) (D : AngDFA α (Fin k)),
          k ^ c ≤ 2 ^ Fintype.card Q ∧
          ∀ w : List α, D.lang w = true ↔ lexSmallest (dfaLangProp M) w) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ A : AngDFA Bool (Fin n),
          ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
            (∀ w : List Bool, NFA.accepts w ↔ lexSmallest (dfaLangProp A) w) →
            2 ^ Nat.sqrt (n / 4) ≤ Fintype.card Q) ∧
    (∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ A : AngDFA Bool (Fin n),
          ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
            (∀ w : List Bool, NFA.accepts w ↔ lexSmallest (dfaLangProp A) w) →
            n ^ c ≤ Fintype.card Q) :=
  ⟨fleischerS20_theorem8_subexponential,
   fleischerS20_theorem9_exp_sqrt_lb,
   fleischerS20_theorem9_superpolynomial⟩

-- Helper: bit-flipping involution on `List Bool` reverses `radixLe` on equal-length words.
private def flipBits (w : List Bool) : List Bool := w.map (!·)

private theorem flipBits_flipBits (w : List Bool) : flipBits (flipBits w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change (!(!a)) :: flipBits (flipBits w) = a :: w
      rw [ih]; cases a <;> rfl

private theorem flipBits_length (w : List Bool) : (flipBits w).length = w.length := by
  simp [flipBits]

private theorem lexLt_flipBits_iff {u v : List Bool} (hlen : u.length = v.length) :
    lexLt (flipBits u) (flipBits v) ↔ lexLt v u := by
  induction u generalizing v with
  | nil => cases v with | nil => simp [flipBits] | cons _ _ => simp at hlen
  | cons a u ih =>
      cases v with
      | nil => simp at hlen
      | cons b v =>
          change lexLt ((!a) :: flipBits u) ((!b) :: flipBits v) ↔ lexLt (b :: v) (a :: u)
          rw [lexLt_cons_cons, lexLt_cons_cons, ih (Nat.succ.inj hlen)]
          cases a <;> cases b <;> simp

private theorem radixLe_flipBits_iff {u v : List Bool} (hlen : u.length = v.length) :
    radixLe (flipBits u) (flipBits v) ↔ radixLe v u := by
  unfold radixLe radixLt
  simp only [flipBits_length, hlen, lt_self_iff_false, false_or, true_and]
  rw [lexLt_flipBits_iff hlen]
  constructor
  · rintro (heq | hlex)
    · have : u = v := by simpa [flipBits_flipBits] using congrArg flipBits heq
      exact Or.inl this.symm
    · exact Or.inr hlex
  · rintro (rfl | hlex)
    · exact Or.inl rfl
    · exact Or.inr hlex

private def flipDFA {Q : Type} (A : AngDFA Bool Q) : AngDFA Bool Q where
  start := A.start
  step q a := A.step q (!a)
  accept := A.accept

private theorem flipDFA_lang {Q : Type} (A : AngDFA Bool Q) (w : List Bool) :
    (flipDFA A).lang w = A.lang (flipBits w) := by
  have haux : ∀ q : Q, (flipDFA A).runFrom q w = A.runFrom q (flipBits w) := by
    induction w with
    | nil => intro q; rfl
    | cons a w ih => intro q; exact ih (A.step q (!a))
  change (flipDFA A).accept ((flipDFA A).runFrom A.start w) = _
  rw [haux]; rfl

private def flipNFA {Q : Type} (N : RS59NFA Q Bool) : RS59NFA Q Bool where
  start := N.start
  step q a q' := N.step q (!a) q'
  accept := N.accept

private theorem flipNFA_accepts {Q : Type} (N : RS59NFA Q Bool) (w : List Bool) :
    (flipNFA N).accepts w ↔ N.accepts (flipBits w) := by
  have hreach : ∀ q q' : Q, (flipNFA N).reaches q w q' ↔ N.reaches q (flipBits w) q' := by
    induction w with
    | nil => intro q q'; rfl
    | cons a w ih =>
        intro q q'
        simp only [flipBits, List.map_cons, RS59NFA.reaches_cons, flipNFA]
        exact exists_congr fun q₁ => and_congr_right fun _ => ih q₁ q'
  unfold RS59NFA.accepts
  exact exists_congr fun q₀ => exists_congr fun q₁ =>
    and_congr_right fun _ => and_congr_left fun _ => hreach q₀ q₁

private theorem lexLargest_flipDFA_iff {Q : Type} (A : AngDFA Bool Q) (w : List Bool) :
    lexLargest (dfaLangProp (flipDFA A)) w ↔ lexSmallest (dfaLangProp A) (flipBits w) := by
  unfold lexLargest lexSmallest dfaLangProp
  rw [flipDFA_lang]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h v hv hvlen
    have hv' := h (flipBits v) (by rw [flipDFA_lang, flipBits_flipBits]; exact hv)
      (by simpa [flipBits_length] using hvlen)
    have hfl := (radixLe_flipBits_iff (u := v) (v := flipBits w)
      (by simpa [flipBits_length] using hvlen)).mp (by simpa [flipBits_flipBits] using hv')
    exact hfl
  · intro h v hv hvlen
    have hv' := h (flipBits v) (by rwa [flipDFA_lang] at hv)
      (by simpa [flipBits_length] using hvlen)
    exact (radixLe_flipBits_iff (u := w) (v := v) hvlen.symm).mp hv'

/-- **Corollary 11 (`Fleischer & Shallit 2020`, p. 9):**
Matching subexponential DFA upper bound and `2 ^ √(n / 4)` / superpolynomial NFA lower bound
for recognizing `B(L)`. -/
theorem fleischerS20_corollary11 :
    (∀ c : ℕ, ∃ N : ℕ, ∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
        (M : AngDFA α Q), N ≤ Fintype.card Q →
        ∃ (k : ℕ) (D : AngDFA α (Fin k)),
          k ^ c ≤ 2 ^ Fintype.card Q ∧
          ∀ w : List α, D.lang w = true ↔ lexLargest (dfaLangProp M) w) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ A : AngDFA Bool (Fin n),
          ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
            (∀ w : List Bool, NFA.accepts w ↔ lexLargest (dfaLangProp A) w) →
            2 ^ Nat.sqrt (n / 4) ≤ Fintype.card Q) ∧
    (∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ A : AngDFA Bool (Fin n),
          ∀ (Q : Type) [Fintype Q] (NFA : RS59NFA Q Bool),
            (∀ w : List Bool, NFA.accepts w ↔ lexLargest (dfaLangProp A) w) →
            n ^ c ≤ Fintype.card Q) := by
  refine ⟨fleischerS20_theorem8_lexLargest_subexponential, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := fleischerS20_theorem9_exp_sqrt_lb
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨A, hA⟩ := hN n hn
    refine ⟨flipDFA A, fun Q _ NFA hacc => ?_⟩
    refine hA Q (flipNFA NFA) fun w => ?_
    rw [flipNFA_accepts, hacc, lexLargest_flipDFA_iff, flipBits_flipBits]
  · intro c
    obtain ⟨N, hN⟩ := fleischerS20_theorem9_superpolynomial c
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨A, hA⟩ := hN n hn
    refine ⟨flipDFA A, fun Q _ NFA hacc => ?_⟩
    refine hA Q (flipNFA NFA) fun w => ?_
    rw [flipNFA_accepts, hacc, lexLargest_flipDFA_iff, flipBits_flipBits]

end PNP.FleischerS20LexSmallestStateComplexityTheorem
