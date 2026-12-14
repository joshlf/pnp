/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.JJ25MultipleConcatUpperBoundCore
import PNP.JJ25KPlusOneAndKWitnessesCore
import PNP.JJ25TernaryOptimalityAndBinaryLBTheorem

/-!
# Multiple Concatenation of Regular Languages: `k`-Letter Optimality, All-2-State (`k ≥ 4`), Lower Bounds, and Atlas
This module completes the verified rescoped formalization of Jozef Jirásek and Galina Jirásková,
*State Complexity of Multiple Concatenation* (`https://arxiv.org/abs/2511.03814v2`, extending
DCFS 2020 `https://doi.org/10.1007/978-3-030-62536-8_7`), building on
`PNP.JJ25MultipleConcatUpperBoundCore`, `PNP.JJ25KPlusOneAndKWitnessesCore`, and
`PNP.JJ25TernaryOptimalityAndBinaryLBTheorem`.
## Main Results
1. **Section 1 — `Theorem 17` & `Corollary 18` (`k`-letter tightness, `3 ≤ k`):** Pairwise
   distinguishability of all valid tuples of `thm17WitnessDFA`, proving exact `#τₖ` tightness
   over `Fin k` for `2 ≤ n₀`, `2 ≤ n (k - 1)`, and `3 ≤ n i` (`0 < i < k - 1`), and exact
   ternary optimality at `k = 3` (`Corollary 18`).
2. **Section 2 — `Claim 20` & Guarded `Proposition 21` (`4 ≤ k`, all `nᵢ = 2`):** Exact `#τₖ`
   tightness of `prop21WitnessDFA` strictly guarded to `4 ≤ k`, together with explicit
   counterexample witnesses refuting `Claim 20 (c1)` over `{[0, 0], [2], [3]}*` at `k = 4`
   and refuting `Proposition 21` at `k = 2` (`min ≤ 1 < 6`) and `k = 3` (`min ≤ 7 < 15`).
3. **Section 3 — `Example 22`, `Theorem 23`, `Figure 15` Typo Witness, and `Theorem 24`:**
   Exact binary `(n₀ - 1) + 2^{-2k+2} 2^{∑_{i ≥ 1} nᵢ}` and ternary
   `2^{-2k+2} n₀ 2^{∑_{i ≥ 1} nᵢ}` lower bounds in both `ℕ` and `ℚ`, plus the `Figure 15`
   caption `2^{2k-1}` typo witness (`6 < 10` at `(3, 4, 3)`).
4. **Section 4 — `JJ25MultipleConcatAtlas` & `JJ25MultipleConcatPackage`:** Unified verified
   package bundling every rescoped theorem (`Lemma 1` through `Theorem 24`) without broken
   `Proposition 8` or unguarded `Proposition 21`.
-/

namespace PNP.JJ25MultipleConcatAtlas

open PNP.MF71AutomataSuccinctnessCore
open PNP.RS59FiniteAutomataCore
open PNP.JJ25MultipleConcatUpperBoundCore
open PNP.JJ25KPlusOneAndKWitnessesCore
open PNP.JJ25TernaryOptimalityAndBinaryLBTheorem

/-! ## Section 1: `Theorem 17` Distinguishability and `Corollary 18` (`3 ≤ k`) -/
private abbrev T17T {k : ℕ} (n : Fin k → ℕ) := ConcatTuple (fun j => Fin (n j))
private abbrev T17V {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ) (hn0 : 2 ≤ n ⟨0, by omega⟩)
    (hnLast : 2 ≤ n ⟨k - 1, by omega⟩) (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) :=
  IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
private lemma jj25_replicate_succ_append {α : Type*} (t : ℕ) (a : α) :
    List.replicate (t + 1) a = List.replicate t a ++ [a] := by
  induction t with
  | zero => rfl
  | succ u ih =>
    show a :: List.replicate (u + 1) a = a :: (List.replicate u a ++ [a])
    rw [ih]
private lemma thm17_accept_concat_iff {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (T : ConcatTuple (fun i => Fin (n i))) :
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept T = true ↔
    ⟨n ⟨k - 1, k_sub_one_lt hk⟩ - 1, by omega⟩ ∈ T ⟨k - 1, k_sub_one_lt hk⟩ := by
  simp only [concatSubsetDFA, decide_eq_true_eq]; constructor
  · rintro ⟨q, hq, ha⟩; rw [thm17_accept_iff] at ha
    have hqeq : q = ⟨n ⟨k - 1, k_sub_one_lt hk⟩ - 1, by omega⟩ := Fin.ext ha; exact hqeq ▸ hq
  · intro hmem; exact ⟨⟨n ⟨k - 1, k_sub_one_lt hk⟩ - 1, by omega⟩, hmem, by rw [thm17_accept_iff]⟩
private lemma thm17_sep_last_pos {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) {T₁ T₂ : ConcatTuple (fun i => Fin (n i))}
    {q : Fin (n ⟨k - 1, k_sub_one_lt hk⟩)} (hq0 : 0 < q.val)
    (h1 : q ∈ T₁ ⟨k - 1, k_sub_one_lt hk⟩) (h2 : q ∉ T₂ ⟨k - 1, k_sub_one_lt hk⟩) :
    ∃ z : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₁ z) ≠
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₂ z) := by
  let m := n ⟨k - 1, k_sub_one_lt hk⟩; let t := m - 1 - q.val; refine ⟨List.replicate t ⟨k - 1, k_sub_one_lt hk⟩, ?_⟩
  have hacc1 : (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
      ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
        T₁ (List.replicate t ⟨k - 1, k_sub_one_lt hk⟩)) = true := by
    rw [thm17_accept_concat_iff, thm17_eval_replicate_last_self_component, Finset.mem_image]; refine ⟨q, h1, ?_⟩
    have hadd := iterate_thm17LastSelfStep_add (by omega : 0 < m) t q.val hq0 (by omega)
    exact hadd.trans (Fin.ext (by dsimp [t, m]; omega))
  have hacc2 : (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
      ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
        T₂ (List.replicate t ⟨k - 1, k_sub_one_lt hk⟩)) = false := by
    rw [Bool.eq_false_iff]; intro ha
    rw [thm17_accept_concat_iff, thm17_eval_replicate_last_self_component, Finset.mem_image] at ha
    rcases ha with ⟨r, hr, hreq⟩
    by_cases hr0 : r.val = 0
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hr', iterate_thm17LastSelfStep_zero] at hreq
      have hv := congrArg Fin.val hreq; dsimp [m] at hv; omega
    · by_cases hlt : r.val + t < m
      · have hadd := iterate_thm17LastSelfStep_add (by omega : 0 < m) t r.val (by omega) hlt
        have hr_eq : (⟨r.val, by omega⟩ : Fin m) = r := Fin.ext rfl; rw [hr_eq] at hadd
        rw [hadd] at hreq; have hv := congrArg Fin.val hreq
        have hreq' : r = q := Fin.ext (by dsimp [t, m] at hv ⊢; omega); exact h2 (hreq' ▸ hr)
      · have hzero := iterate_thm17LastSelfStep_to_zero (by omega : 0 < m) t r.val (by omega) r.isLt (by omega)
        have hr_eq : (⟨r.val, r.isLt⟩ : Fin m) = r := Fin.ext rfl; rw [hr_eq] at hzero
        rw [hzero] at hreq; have hv := congrArg Fin.val hreq; dsimp [m] at hv; omega
  rw [hacc1, hacc2]; decide
private lemma thm17_sep_last_asymm {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) {T₁ T₂ : ConcatTuple (fun i => Fin (n i))}
    {q : Fin (n ⟨k - 1, k_sub_one_lt hk⟩)}
    (h1 : q ∈ T₁ ⟨k - 1, k_sub_one_lt hk⟩) (h2 : q ∉ T₂ ⟨k - 1, k_sub_one_lt hk⟩) :
    ∃ z : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₁ z) ≠
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₂ z) := by
  by_cases hq0 : 0 < q.val
  · exact thm17_sep_last_pos hk n hn0 hnLast hnMid hq0 h1 h2
  · have hqzero : q = ⟨0, Nat.lt_of_lt_of_le (by omega) hnLast⟩ := Fin.ext (by dsimp; omega); rw [hqzero] at h1 h2
    let a : Fin k := ⟨k - 2, by omega⟩
    let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
    have hstep1 : ⟨1, hnLast⟩ ∈ (D.step T₁ a) ⟨k - 1, k_sub_one_lt hk⟩ := by
      change ⟨1, hnLast⟩ ∈ (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T₁ a ⟨k - 1, k_sub_one_lt hk⟩
      rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T₁ a (by dsimp; omega)]
      have hmem_img : ⟨1, hnLast⟩ ∈ (T₁ ⟨k - 1, k_sub_one_lt hk⟩).image
          (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩).step r a) := by
        rw [Finset.mem_image]; refine ⟨⟨0, Nat.lt_of_lt_of_le (by omega) hnLast⟩, h1, ?_⟩
        rw [thm17_step_last_prev]; ext; simp [finCycleStep, Nat.mod_eq_of_lt hnLast]
      split_ifs <;> [exact Finset.mem_insert_of_mem hmem_img; exact hmem_img]
    have hstep2 : ⟨1, hnLast⟩ ∉ (D.step T₂ a) ⟨k - 1, k_sub_one_lt hk⟩ := by
      change ⟨1, hnLast⟩ ∉ (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T₂ a ⟨k - 1, k_sub_one_lt hk⟩
      rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T₂ a (by dsimp; omega)]
      have hnot_img : ⟨1, hnLast⟩ ∉ (T₂ ⟨k - 1, k_sub_one_lt hk⟩).image
          (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩).step r a) := by
        rw [Finset.mem_image]; rintro ⟨r, hr, hreq⟩
        rw [thm17_step_last_prev] at hreq; have hv := congrArg Fin.val hreq; simp only [finCycleStep] at hv
        have hr0 : r.val = 0 := by
          by_cases hlt : r.val + 1 < n ⟨k - 1, k_sub_one_lt hk⟩
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hmod : r.val + 1 = n ⟨k - 1, k_sub_one_lt hk⟩ := by have := r.isLt; omega
            rw [hmod, Nat.mod_self] at hv; omega
        exact h2 ((Fin.ext hr0 : r = ⟨0, Nat.lt_of_lt_of_le (by omega) hnLast⟩) ▸ hr)
      split_ifs
      · rw [Finset.mem_insert]; rintro (h01 | hmem)
        · have hv := congrArg Fin.val h01; dsimp at hv; omega
        · exact hnot_img hmem
      · exact hnot_img
    obtain ⟨z', hz'⟩ := thm17_sep_last_pos hk n hn0 hnLast hnMid (by dsimp; omega) hstep1 hstep2; exact ⟨a :: z', hz'⟩
private lemma thm17_sep_last {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) {T₁ T₂ : ConcatTuple (fun i => Fin (n i))}
    (hne : T₁ ⟨k - 1, k_sub_one_lt hk⟩ ≠ T₂ ⟨k - 1, k_sub_one_lt hk⟩) :
    ∃ z : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₁ z) ≠
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₂ z) := by
  by_contra hnone
  push Not at hnone; apply hne; ext q; constructor
  · intro h1; by_contra h2; obtain ⟨z, hz⟩ := thm17_sep_last_asymm hk n hn0 hnLast hnMid h1 h2; exact hz (hnone z)
  · intro h2; by_contra h1; obtain ⟨z, hz⟩ := thm17_sep_last_asymm hk n hn0 hnLast hnMid h2 h1; exact hz (hnone z).symm
private lemma thm17_eval_replicate_zero_comp0 {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (T : ConcatTuple (fun i => Fin (n i))) (t : ℕ) :
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
    T (List.replicate t ⟨0, by omega⟩)) ⟨0, by omega⟩ =
    (T ⟨0, by omega⟩).image ((finCycleStep (n ⟨0, by omega⟩) (by omega))^[t]) := by
  induction t with
  | zero => simp [RS59DFA.evalFrom_nil]
  | succ t ih =>
    rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
      RS59DFA.evalFrom_nil, thm17_concatStep_zero, ih, Finset.image_image]
    congr 1; funext q
    simp only [Function.comp_apply, thm17_step_zero_self, Function.iterate_succ_apply']
private lemma thm17_step_comp0_of_ne0 {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i))) (a : Fin k) (ha : a.val ≠ 0) :
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a ⟨0, by omega⟩ =
    T ⟨0, by omega⟩ := by
  rw [thm17_concatStep_zero]; have hid : (fun q : Fin (n ⟨0, by omega⟩) =>
      (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨0, by omega⟩).step q a) = id := by
    funext q; exact thm17_step_other hk n hn0 hnLast hnMid ⟨0, by omega⟩ a
      (fun h => ha (congrArg Fin.val h).symm) (by intro h; dsimp at h; omega)
      (by intro h; dsimp at h; omega) q
  rw [hid, Finset.image_id]
private lemma thm17_push_21_of_f0_diff {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    {U₁ U₂ : ConcatTuple (fun i => Fin (n i))}
    (hf1 : ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∈ U₁ ⟨0, by omega⟩)
    (hf2 : ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ U₂ ⟨0, by omega⟩) :
    let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
    let W₁ := D.evalFrom U₁ [⟨2, by omega⟩, ⟨1, by omega⟩]
    let W₂ := D.evalFrom U₂ [⟨2, by omega⟩, ⟨1, by omega⟩]
    ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨1, by omega⟩⟩ ∈ W₁ ⟨1, by omega⟩ ∧
    ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨1, by omega⟩⟩ ∉ W₂ ⟨1, by omega⟩ := by
  dsimp only; let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let V₁ := D.step U₁ ⟨2, by omega⟩
  let V₂ := D.step U₂ ⟨2, by omega⟩
  have hV10 : V₁ i0 = U₁ i0 := thm17_step_comp0_of_ne0 hk n hn0 hnLast hnMid U₁ ⟨2, by omega⟩ (by dsimp; omega)
  have hV20 : V₂ i0 = U₂ i0 := thm17_step_comp0_of_ne0 hk n hn0 hnLast hnMid U₂ ⟨2, by omega⟩ (by dsimp; omega)
  have hV2_le1 : ∀ y : Fin (n i1), y ∈ V₂ i1 → y.val ≤ 1 := by
    intro y hy; change y ∈ (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U₂ ⟨2, by omega⟩ ⟨0 + 1, i1.isLt⟩ at hy
    rw [thm17_concatStep_succ] at hy; have himg : ∀ z ∈ (U₂ i1).image
        (fun q : Fin (n i1) => (thm17WitnessDFA k hk n hn0 hnLast hnMid i1).step q ⟨2, by omega⟩),
        z.val ≤ 1 := by
      intro z hz; rw [Finset.mem_image] at hz; rcases hz with ⟨q, _, rfl⟩
      have hs := thm17_step_mid_succ hk n hn0 hnLast hnMid i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega) q
      rw [hs]; split_ifs <;> simp
    split_ifs at hy with hacc
    · rcases Finset.mem_insert.mp hy with rfl | hz
      · simp
      · exact himg y hz
    · exact himg y hy
  have hW10 : (D.step V₁ i1) i0 = U₁ i0 := by
    rw [thm17_step_comp0_of_ne0 hk n hn0 hnLast hnMid V₁ i1 (by dsimp [i1]; omega), hV10]
  have hW20 : (D.step V₂ i1) i0 = U₂ i0 := by
    rw [thm17_step_comp0_of_ne0 hk n hn0 hnLast hnMid V₂ i1 (by dsimp [i1]; omega), hV20]
  let h0k : 0 < k := Nat.lt_of_succ_lt (by omega : 0 + 1 < k)
  have hacc1 : ∃ q : Fin (n ⟨0, h0k⟩), q ∈ (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step V₁ i1 ⟨0, h0k⟩ ∧
      (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨0, h0k⟩).accept q = true := by
    change ∃ q : Fin (n i0), q ∈ (D.step V₁ i1) i0 ∧ _; rw [hW10]; exact ⟨_, hf1, by rw [thm17_accept_iff]⟩
  have hacc2 : ¬ ∃ q : Fin (n ⟨0, h0k⟩), q ∈ (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step V₂ i1 ⟨0, h0k⟩ ∧
      (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨0, h0k⟩).accept q = true := by
    change ¬ ∃ q : Fin (n i0), q ∈ (D.step V₂ i1) i0 ∧ _; rw [hW20]; rintro ⟨q, hq, ha⟩; rw [thm17_accept_iff] at ha
    exact hf2 ((Fin.ext ha : q = ⟨n i0 - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by omega) hn0) Nat.zero_lt_one⟩) ▸ hq)
  have hn1 : 3 ≤ n i1 := hnMid i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega); constructor
  · change ⟨0, _⟩ ∈ (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step V₁ i1 ⟨0 + 1, by omega⟩
    rw [thm17_concatStep_succ]; have hacc1' : ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step V₁ i1 ⟨0, h0k⟩,
        (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨0, h0k⟩).accept q = true := hacc1
    simp only [hacc1', ↓reduceIte]; exact Finset.mem_insert_self _ _
  · change ⟨0, _⟩ ∉ (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step V₂ i1 ⟨0 + 1, by omega⟩
    rw [thm17_concatStep_succ]; have hacc2' : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step V₂ i1 ⟨0, h0k⟩,
        (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨0, h0k⟩).accept q = true := hacc2
    simp only [hacc2', ↓reduceIte, Finset.mem_image]; rintro ⟨y, hy, hyeq⟩
    have hs := thm17_step_mid_self hk n hn0 hnLast hnMid i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega) y
    rw [hs] at hyeq; have hv := congrArg Fin.val hyeq
    have hyle := hV2_le1 y hy; simp only [finCycleStep, Nat.mod_eq_of_lt (show y.val + 1 < n i1 by omega)] at hv
    omega
private lemma thm17_push_0 {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) {T₁ T₂ : ConcatTuple (fun i => Fin (n i))}
    (hne : T₁ ⟨0, by omega⟩ ≠ T₂ ⟨0, by omega⟩) : ∃ w : List (Fin k), ∃ j : Fin k, 0 < j.val ∧
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₁ w) j ≠
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₂ w) j := by
  let i0 : Fin k := ⟨0, by omega⟩
  have push_asymm : ∀ (A₁ A₂ : ConcatTuple (fun i => Fin (n i))) (q : Fin (n i0)), q ∈ A₁ i0 → q ∉ A₂ i0 →
      ∃ w : List (Fin k), ∃ j : Fin k, 0 < j.val ∧
        ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom A₁ w) j ≠
        ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom A₂ w) j := by
    intro A₁ A₂ q hq1 hq2; let t := n i0 - 1 - q.val; let w0 : List (Fin k) := List.replicate t i0
    let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid); let U₁ := D.evalFrom A₁ w0
    let U₂ := D.evalFrom A₂ w0; have hf1 : ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∈ U₁ ⟨0, by omega⟩ := by
      dsimp only [U₁, D, w0]; rw [thm17_eval_replicate_zero_comp0, Finset.mem_image]; refine ⟨q, hq1, Fin.ext ?_⟩
      rw [iterate_finCycleStep]; rw [Nat.mod_eq_of_lt (show q.val + t < n ⟨0, by omega⟩ by dsimp [t, i0]; omega)]
      dsimp [t, i0]; omega
    have hf2 : ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ U₂ ⟨0, by omega⟩ := by
      dsimp only [U₂, D, w0]; rw [thm17_eval_replicate_zero_comp0, Finset.mem_image]
      rintro ⟨r, hr, hreq⟩; have hv := congrArg Fin.val hreq; rw [iterate_finCycleStep] at hv
      have hreq' : r = q := by
        ext
        by_cases hlt : r.val + t < n ⟨0, by omega⟩
        · rw [Nat.mod_eq_of_lt hlt] at hv; dsimp [t, i0] at hv; omega
        · have hlt2 : r.val + t - n ⟨0, by omega⟩ < n ⟨0, by omega⟩ := by
            have := r.isLt; dsimp [t, i0]; omega
          have hmod : (r.val + t) % n ⟨0, by omega⟩ = r.val + t - n ⟨0, by omega⟩ := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
          rw [hmod] at hv; have := r.isLt; dsimp [t, i0] at hv; omega
      exact hq2 (hreq' ▸ hr)
    obtain ⟨hmem1, hmem2⟩ := thm17_push_21_of_f0_diff hk n hn0 hnLast hnMid hf1 hf2
    refine ⟨w0 ++ [⟨2, by omega⟩, ⟨1, by omega⟩], ⟨1, by omega⟩, by dsimp; omega, ?_⟩
    rw [RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]; intro heq; exact hmem2 (heq ▸ hmem1)
  by_contra hnone
  push Not at hnone; apply hne; ext q; constructor
  · intro h1; by_contra h2; obtain ⟨w, j, hj, hne'⟩ := push_asymm T₁ T₂ q h1 h2; exact hne' (hnone w j hj)
  · intro h2; by_contra h1; obtain ⟨w, j, hj, hne'⟩ := push_asymm T₂ T₁ q h2 h1; exact hne' (hnone w j hj).symm
private lemma thm17_eval_replicate_mid_no_insert {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k) (hi0 : 0 < i.val) (hil : i.val + 1 < k)
    (T : T17T n) (hno0 : i.val = 1 → ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ T ⟨0, by omega⟩) (t : ℕ) :
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
    T (List.replicate t i)) i = (T i).image ((finCycleStep (n i) (thm17_pos hk n hn0 hnLast hnMid i))^[t]) := by
  let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
  have hcomp0_keep : ∀ s : ℕ, i.val = 1 → (D.evalFrom T (List.replicate s i)) ⟨0, by omega⟩ = T ⟨0, by omega⟩ := by
    intro s hi1; induction s with
    | zero => rfl
    | succ s ihs =>
      rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      rw [thm17_step_comp0_of_ne0 hk n hn0 hnLast hnMid _ i (by omega), ihs]
  induction t with
  | zero => simp [RS59DFA.evalFrom_nil]
  | succ t ih =>
    rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
    set U := D.evalFrom T (List.replicate t i)
    rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid U i hi0]
    have hno_acc : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U i
            ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩,
        (thm17WitnessDFA k hk n hn0 hnLast hnMid
          ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).accept q = true := by
      by_cases hi1 : i.val = 1
      · have hidx : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin k) =
            ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have hstep0 : ∀ (j : Fin k), j = ⟨0, by omega⟩ → ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
                (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U i j,
              (thm17WitnessDFA k hk n hn0 hnLast hnMid j).accept q = true := by
          rintro _ rfl ⟨q, hq, ha⟩; rw [thm17_step_comp0_of_ne0 hk n hn0 hnLast hnMid U i (by omega)] at hq
          have hU0 : U ⟨0, by omega⟩ = T ⟨0, by omega⟩ := hcomp0_keep t hi1; rw [hU0] at hq
          rw [thm17_accept_iff] at ha; exact hno0 hi1 ((Fin.ext ha : q = ⟨n ⟨0, by omega⟩ - 1, by omega⟩) ▸ hq)
        exact hstep0 _ hidx
      · let prev : Fin k := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        have hprev_pos : 0 < prev.val := by dsimp [prev]; omega
        have hprev_lt : prev.val + 1 < k := by dsimp [prev]; omega
        have hnprev : 3 ≤ n prev := hnMid prev hprev_pos hprev_lt; rintro ⟨q, hq, ha⟩
        change q ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U i prev at hq
        rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid U i hprev_pos] at hq; have hle1 : ∀ z ∈ (U prev).image
            (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid prev).step r i), z.val ≤ 1 := by
          intro z hz; rw [Finset.mem_image] at hz; rcases hz with ⟨r, _, rfl⟩
          have hi_eq : i = ⟨prev.val + 1, hprev_lt⟩ := Fin.ext (by dsimp [prev]; omega)
          rw [hi_eq, thm17_step_mid_succ hk n hn0 hnLast hnMid prev hprev_pos hprev_lt r]; split_ifs <;> simp
        rw [thm17_accept_iff] at ha; split_ifs at hq with hacc_p
        · rcases Finset.mem_insert.mp hq with rfl | hz
          · change 0 = n prev - 1 at ha; omega
          · have hqle := hle1 q hz; dsimp [prev] at ha hqle hnprev; omega
        · have hqle := hle1 q hq; dsimp [prev] at ha hqle hnprev; omega
    simp only [hno_acc, ↓reduceIte, ih, Finset.image_image]; congr 1; funext q
    simp only [Function.comp_apply, thm17_step_mid_self hk n hn0 hnLast hnMid i hi0 hil, Function.iterate_succ_apply']
private lemma thm17_step_mid_collapse_props {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (i : Fin k) (hi0 : 0 < i.val) (hil : i.val + 1 < k)
    (T : T17T n)
    (hV : T17V hk n hn0 hnLast hnMid T) :
    let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
    let U := D.step T ⟨i.val + 1, hil⟩; (∀ q ∈ U i, q.val ≤ 1) ∧
    (⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ T i → ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ U i) ∧
    (⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉ T i → ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉ U i) := by
  dsimp only; let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
  let a : Fin k := ⟨i.val + 1, hil⟩
  have himg_le1 : ∀ z ∈ (T i).image (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step r a), z.val ≤ 1 := by
    intro z hz; rw [Finset.mem_image] at hz; rcases hz with ⟨r, _, rfl⟩
    rw [thm17_step_mid_succ hk n hn0 hnLast hnMid i hi0 hil r]; split_ifs <;> simp
  have hno_prev_acc : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉ T i → ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩,
        (thm17WitnessDFA k hk n hn0 hnLast hnMid
          ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).accept q = true := by
    intro h0not; let prev : Fin k := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have hnot_in_T : ¬ ∃ q ∈ T prev, (thm17WitnessDFA k hk n hn0 hnLast hnMid prev).accept q = true := by
      rintro ⟨q, hq, ha⟩; have hi_succ : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h0in := hV.accept_next (i := i.val - 1) (by omega) ⟨q, hq, ha⟩; exact h0not (hi_succ ▸ h0in)
    have hstep_id : ∀ q : Fin (n prev), (thm17WitnessDFA k hk n hn0 hnLast hnMid prev).step q a = q := by
      intro q; exact thm17_step_other hk n hn0 hnLast hnMid prev a
        (fun h => by have := congrArg Fin.val h; dsimp [prev, a] at this; omega)
        (by intro h; dsimp [prev, a] at h; omega)
        (by intro h; dsimp [prev, a] at h; omega) q
    rintro ⟨q, hq, ha⟩; by_cases hp0 : prev.val = 0
    · have hprev0 : prev = ⟨0, by omega⟩ := Fin.ext hp0
      have hcast : ∀ (j : Fin k), j = ⟨0, by omega⟩ → ∀ (r : Fin (n j)), r ∈ (concatSubsetDFA (by omega : 0 < k)
            (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a j → r ∈ T j := by
        rintro _ rfl r hr; rw [thm17_step_comp0_of_ne0 hk n hn0 hnLast hnMid T a (by dsimp [a]; omega)] at hr
        exact hr
      exact hnot_in_T ⟨q, hcast prev hprev0 q hq, ha⟩
    · have hpos : 0 < prev.val := by omega
      change q ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a prev at hq
      rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T a hpos] at hq
      have himg_eq : (T prev).image (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid prev).step r a) = T prev := by
        have hfn : (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid prev).step r a) = id :=
          funext hstep_id
        rw [hfn, Finset.image_id]
      rw [himg_eq] at hq; split_ifs at hq with hacc_pp
      · rcases Finset.mem_insert.mp hq with rfl | hqT
        · rw [thm17_accept_zero_false] at ha; exact Bool.false_ne_true ha
        · exact hnot_in_T ⟨q, hqT, ha⟩
      · exact hnot_in_T ⟨q, hq, ha⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    change q ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a i at hq
    rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T a hi0] at hq; split_ifs at hq with hacc
    · rcases Finset.mem_insert.mp hq with rfl | hz
      · simp
      · exact himg_le1 q hz
    · exact himg_le1 q hq
  · intro h0in
    change ⟨0, _⟩ ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a i
    rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T a hi0]
    have h0img : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ (T i).image
        (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step r a) := by
      rw [Finset.mem_image]; refine ⟨⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩, h0in, ?_⟩
      rw [thm17_step_mid_succ hk n hn0 hnLast hnMid i hi0 hil]; simp
    split_ifs <;> [exact Finset.mem_insert_self _ _; exact h0img]
  · intro h0not
    change ⟨0, _⟩ ∉ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a i
    rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T a hi0]
    simp only [hno_prev_acc h0not, ↓reduceIte, Finset.mem_image]; rintro ⟨r, hr, hreq⟩
    rw [thm17_step_mid_succ hk n hn0 hnLast hnMid i hi0 hil r] at hreq; by_cases hr0 : r.val = 0
    · exact h0not ((Fin.ext hr0 : r = ⟨0, _⟩) ▸ hr)
    · simp only [hr0, ↓reduceIte] at hreq; have hv := congrArg Fin.val hreq; dsimp at hv; omega
private lemma thm17_step_mid_not_accept_on_succ {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k) (hi0 : 0 < i.val) (hil : i.val + 1 < k)
    (T : T17T n) (hV : T17V hk n hn0 hnLast hnMid T) :
    ¬ ∃ q ∈ ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
    T ⟨i.val + 1, hil⟩) i, (thm17WitnessDFA k hk n hn0 hnLast hnMid i).accept q = true := by
  have hle1 := (thm17_step_mid_collapse_props hk n hn0 hnLast hnMid i hi0 hil T hV).1; have hni := hnMid i hi0 hil
  rintro ⟨q, hq, ha⟩; rw [thm17_accept_iff] at ha; have := hle1 q hq; omega
private lemma thm17_step_self_after_le1_no_zero {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k) (hi0 : 0 < i.val) (hil : i.val + 1 < k)
    (T : T17T n) (hle1 : ∀ q ∈ T i, q.val ≤ 1)
    (hno_prev : ¬ ∃ q ∈ ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T i)
    ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, (thm17WitnessDFA k hk n hn0 hnLast hnMid
    ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).accept q = true) :
    ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T i) i := by
  have hni := hnMid i hi0 hil; rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T i hi0]
  simp only [hno_prev, ↓reduceIte, Finset.mem_image]; rintro ⟨q, hq, hqeq⟩
  rw [thm17_step_mid_self hk n hn0 hnLast hnMid i hi0 hil q] at hqeq; have hv := congrArg Fin.val hqeq
  have hqle := hle1 q hq; simp only [finCycleStep, Nat.mod_eq_of_lt (show q.val + 1 < n i by omega)] at hv
  omega
private lemma thm17_eval_mid_next_component {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (i : Fin k) (hi0 : 0 < i.val) (hi2 : i.val + 2 < k)
    (T : T17T n) (t : ℕ) :
    let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
    let j : Fin k := ⟨i.val + 1, by omega⟩
    (∀ s < t, ¬ ∃ q ∈ (D.evalFrom T (List.replicate (s + 1) i)) i,
        (thm17WitnessDFA k hk n hn0 hnLast hnMid i).accept q = true) →
    (D.evalFrom T (List.replicate t i)) j = T j := by
  intro D j hno; induction t with
  | zero => rfl
  | succ t ih =>
    rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
    have hrec := ih (fun s hs => hno s (Nat.lt_succ_of_lt hs)); have hno_t := hno t (Nat.lt_succ_self t)
    rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil] at hno_t
    change (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        (D.evalFrom T (List.replicate t i)) i ⟨i.val + 1, by omega⟩ = T j
    rw [thm17_concatStep_succ]
    have hi_eta : (⟨i.val, Nat.lt_of_succ_lt (by omega : i.val + 1 < k)⟩ : Fin k) = i := Fin.ext rfl
    have hno_t' : ¬ ∃ q : Fin (n ⟨i.val, Nat.lt_of_succ_lt (by omega : i.val + 1 < k)⟩),
        q ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
          (D.evalFrom T (List.replicate t i)) i
          ⟨i.val, Nat.lt_of_succ_lt (by omega : i.val + 1 < k)⟩ ∧
        (thm17WitnessDFA k hk n hn0 hnLast hnMid
          ⟨i.val, Nat.lt_of_succ_lt (by omega : i.val + 1 < k)⟩).accept q = true := by
      have hcast : ∀ (m : Fin k), m = i → ¬ ∃ q : Fin (n m), q ∈ (concatSubsetDFA (by omega : 0 < k)
              (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
              (D.evalFrom T (List.replicate t i)) i m ∧
            (thm17WitnessDFA k hk n hn0 hnLast hnMid m).accept q = true := by
        rintro _ rfl; exact hno_t
      exact hcast _ hi_eta
    simp only [hno_t', ↓reduceIte]
    have hid : (fun q : Fin (n j) => (thm17WitnessDFA k hk n hn0 hnLast hnMid j).step q i) = id := by
      funext q; exact thm17_step_other hk n hn0 hnLast hnMid j i
        (fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega)
        (by intro h; dsimp [j] at h; omega)
        (by intro h; dsimp [j] at h; omega) q
    change ((D.evalFrom T (List.replicate t i)) j).image
      (fun q : Fin (n j) => (thm17WitnessDFA k hk n hn0 hnLast hnMid j).step q i) = T j
    rw [hid, Finset.image_id, hrec]
private lemma thm17_mid_step_reach {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k) (hi0 : 0 < i.val) (hil : i.val + 1 < k)
    (A : T17T n) {q₀ s : ℕ} (hq₀ : q₀ + s < n i) (hmem : ⟨q₀, by omega⟩ ∈ A i) :
    ⟨q₀ + s, hq₀⟩ ∈ ((concatSubsetDFA (by omega : 0 < k)
    (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom A (List.replicate s i)) i := by
  induction s with
  | zero => simpa [RS59DFA.evalFrom_nil] using hmem
  | succ s ihs =>
    rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
      RS59DFA.evalFrom_nil, thm17_concatStep_of_pos hk n hn0 hnLast hnMid _ i hi0]
    have hm : ⟨q₀ + (s + 1), hq₀⟩ ∈ (((concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom A (List.replicate s i)) i).image
        (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step q i) := by
      rw [Finset.mem_image]; refine ⟨⟨q₀ + s, by omega⟩, ihs (by omega) hmem, ?_⟩
      rw [thm17_step_mid_self hk n hn0 hnLast hnMid i hi0 hil]
      ext; simp [finCycleStep, Nat.mod_eq_of_lt (show q₀ + s + 1 < n i by omega)]; omega
    split_ifs <;> [exact Finset.mem_insert_of_mem hm; exact hm]
private lemma thm17_mid_step_bound {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k) (hi0 : 0 < i.val) (hil : i.val + 1 < k)
    (A : T17T n) (hA0 : ∀ q ∈ A i, q.val = 0) {s : ℕ} (hs : s ≤ n i - 2) : ∀ q ∈ ((concatSubsetDFA (by omega : 0 < k)
    (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom A (List.replicate s i)) i, q.val ≤ s := by
  have hni : 3 ≤ n i := hnMid i hi0 hil; induction s with
  | zero => intro q hq; rw [List.replicate_zero, RS59DFA.evalFrom_nil] at hq; have := hA0 q hq; omega
  | succ s ihs =>
    intro q hq; rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
      RS59DFA.evalFrom_nil, thm17_concatStep_of_pos hk n hn0 hnLast hnMid _ i hi0] at hq
    have himg_le : ∀ z ∈ (((concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom A (List.replicate s i)) i).image
        (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step r i), z.val ≤ s + 1 := by
      intro z hz; rw [Finset.mem_image] at hz; rcases hz with ⟨r, hr, rfl⟩
      rw [thm17_step_mid_self hk n hn0 hnLast hnMid i hi0 hil r]; have hrle := ihs (by omega) r hr
      simp [finCycleStep, Nat.mod_eq_of_lt (show r.val + 1 < n i by omega)]; omega
    split_ifs at hq with hacc
    · rcases Finset.mem_insert.mp hq with rfl | hz
      · simp
      · exact himg_le q hz
    · exact himg_le q hq
private lemma thm17_push_mid_from_zero_lt {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k) (hi0 : 0 < i.val) (hi2 : i.val + 2 < k)
    {U₁ U₂ : T17T n} (hV1 : T17V hk n hn0 hnLast hnMid U₁) (hV2 : T17V hk n hn0 hnLast hnMid U₂)
    (h0_1 : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ U₁ i) (h0_2 : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉ U₂ i) :
    ∃ w : List (Fin k), ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom U₁ w)
    ⟨i.val + 1, by omega⟩ ≠
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom U₂ w)
    ⟨i.val + 1, by omega⟩ := by
  let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
  let j1 : Fin k := ⟨i.val + 1, by omega⟩
  let j2 : Fin k := ⟨i.val + 2, hi2⟩; have hni : 3 ≤ n i := hnMid i hi0 (by omega)
  have clear_j1 : ∀ (A : T17T n), T17V hk n hn0 hnLast hnMid A →
      ⟨0, thm17_pos hk n hn0 hnLast hnMid j1⟩ ∉ (D.evalFrom A [j2, j1]) j1 := by
    intro A hVA; let B := D.step A j2
    have hVB : T17V hk n hn0 hnLast hnMid B := concatStepTuple_valid (by omega : 0 < k) _ hVA j2
    have hBle1 : ∀ q ∈ B j1, q.val ≤ 1 :=
      (thm17_step_mid_collapse_props hk n hn0 hnLast hnMid j1 (by dsimp [j1]; omega) hi2 A hVA).1
    have hno_i : ¬ ∃ q ∈ (D.step B j1) ⟨j1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j1.isLt⟩,
        (thm17WitnessDFA k hk n hn0 hnLast hnMid
          ⟨j1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j1.isLt⟩).accept q = true := by
      have hidx : (⟨j1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j1.isLt⟩ : Fin k) = i := Fin.ext (by simp [j1])
      have hna := thm17_step_mid_not_accept_on_succ hk n hn0 hnLast hnMid i hi0 (by omega) B hVB
      have hcast : ∀ (m : Fin k), m = i →
          ¬ ∃ q ∈ (D.step B j1) m, (thm17WitnessDFA k hk n hn0 hnLast hnMid m).accept q = true := by
        rintro _ rfl; exact hna
      exact hcast _ hidx
    exact thm17_step_self_after_le1_no_zero hk n hn0 hnLast hnMid j1 (by dsimp [j1]; omega) hi2 B hBle1 hno_i
  have hstep_j2_0 : ∀ (A : T17T n), T17V hk n hn0 hnLast hnMid A →
      (⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ A i → ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ (D.step A j2) i) ∧
      (⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉ A i → ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉ (D.step A j2) i) := by
    intro A hVA; have hid_i : (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step q j2) = id := by
      funext q; exact thm17_step_other hk n hn0 hnLast hnMid i j2
        (fun h => by have := congrArg Fin.val h; dsimp [j2] at this; omega)
        (by intro h; dsimp [j2] at h; omega)
        (by intro h; dsimp [j2] at h; omega) q
    constructor
    · intro h0A
      change ⟨0, _⟩ ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step A j2 i
      rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid A j2 hi0, hid_i, Finset.image_id]; split_ifs
      · exact Finset.mem_insert_self _ _
      · exact h0A
    · intro h0not; let prev : Fin k := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      have hnot_in_A : ¬ ∃ q ∈ A prev, (thm17WitnessDFA k hk n hn0 hnLast hnMid prev).accept q = true := by
        rintro ⟨q, hq, ha⟩; have hi_succ : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact h0not (hi_succ ▸ hVA.accept_next (i := i.val - 1) (by omega) ⟨q, hq, ha⟩)
      have hid_prev : (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid prev).step q j2) = id := by
        funext q; exact thm17_step_other hk n hn0 hnLast hnMid prev j2
          (fun h => by have := congrArg Fin.val h; dsimp [prev, j2] at this; omega)
          (by intro h; dsimp [prev, j2] at h; omega)
          (by intro h; dsimp [prev, j2] at h; omega) q
      have hno_prev : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
            (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step A j2 prev,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid prev).accept q = true := by
        rintro ⟨q, hq, ha⟩; by_cases hp0 : prev.val = 0
        · have hprev0 : prev = ⟨0, by omega⟩ := Fin.ext hp0
          have hcast : ∀ (m : Fin k), m = ⟨0, by omega⟩ → ∀ (r : Fin (n m)), r ∈ (concatSubsetDFA (by omega : 0 < k)
                (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step A j2 m → r ∈ A m := by
            rintro _ rfl r hr; rw [thm17_step_comp0_of_ne0 hk n hn0 hnLast hnMid A j2 (by dsimp [j2]; omega)] at hr
            exact hr
          exact hnot_in_A ⟨q, hcast prev hprev0 q hq, ha⟩
        · have hpos : 0 < prev.val := by omega
          change q ∈ (concatSubsetDFA (by omega : 0 < k)
            (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step A j2 prev at hq
          rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid A j2 hpos, hid_prev, Finset.image_id] at hq
          split_ifs at hq with hacc_pp
          · rcases Finset.mem_insert.mp hq with rfl | hqA
            · rw [thm17_accept_zero_false] at ha; exact Bool.false_ne_true ha
            · exact hnot_in_A ⟨q, hqA, ha⟩
          · exact hnot_in_A ⟨q, hq, ha⟩
      change ⟨0, _⟩ ∉ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step A j2 i
      rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid A j2 hi0, hid_i, Finset.image_id]
      dsimp only [prev] at hno_prev; simp only [hno_prev, ↓reduceIte]; exact h0not
  let P₁ := D.evalFrom U₁ [j2, j1]; let P₂ := D.evalFrom U₂ [j2, j1]
  have hVP1 : T17V hk n hn0 hnLast hnMid P₁ := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ U₁ hV1
  have hVP2 : T17V hk n hn0 hnLast hnMid P₂ := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ U₂ hV2
  have hP1_0 : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ P₁ i :=
    (thm17_step_mid_collapse_props hk n hn0 hnLast hnMid i hi0 (by omega) (D.step U₁ j2)
      (concatStepTuple_valid (by omega : 0 < k) _ hV1 j2)).2.1 ((hstep_j2_0 U₁ hV1).1 h0_1)
  have hP2_0 : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉ P₂ i :=
    (thm17_step_mid_collapse_props hk n hn0 hnLast hnMid i hi0 (by omega) (D.step U₂ j2)
      (concatStepTuple_valid (by omega : 0 < k) _ hV2 j2)).2.2 ((hstep_j2_0 U₂ hV2).2 h0_2)
  have hP2_le1 : ∀ q ∈ P₂ i, q.val ≤ 1 :=
    (thm17_step_mid_collapse_props hk n hn0 hnLast hnMid i hi0 (by omega) (D.step U₂ j2)
      (concatStepTuple_valid (by omega : 0 < k) _ hV2 j2)).1
  have hP2_j1_0 : ⟨0, thm17_pos hk n hn0 hnLast hnMid j1⟩ ∉ P₂ j1 := clear_j1 U₂ hV2
  have hP2_no0 : i.val = 1 → ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ P₂ ⟨0, by omega⟩ := by
    intro hi1 hf0; have h0in := hVP2.accept_next (i := 0) (by omega) ⟨_, hf0, by rw [thm17_accept_iff]⟩
    have hi_eq : (⟨0 + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega); exact hP2_0 (hi_eq ▸ h0in)
  let wA := [j2, j1] ++ List.replicate (n i - 1) i; by_cases hA_ne : (D.evalFrom U₁ wA) j1 ≠ (D.evalFrom U₂ wA) j1
  · exact ⟨wA, hA_ne⟩
  · push Not at hA_ne
    let Q₁ := D.evalFrom U₁ wA; let Q₂ := D.evalFrom U₂ wA
    have hQ1_eq : Q₁ = D.evalFrom P₁ (List.replicate (n i - 1) i) := by
      dsimp only [Q₁, P₁, wA]; rw [RS59DFA.evalFrom_append]
    have hQ2_eq : Q₂ = D.evalFrom P₂ (List.replicate (n i - 1) i) := by
      dsimp only [Q₂, P₂, wA]; rw [RS59DFA.evalFrom_append]
    have hQ1_last : ⟨n i - 1, by omega⟩ ∈ Q₁ i := by
      rw [hQ1_eq]; have hm := thm17_mid_step_reach hk n hn0 hnLast hnMid i hi0 (by omega) P₁
        (q₀ := 0) (s := n i - 1) (by omega) hP1_0
      simpa using hm
    have hQ2_sub0 : ∀ q ∈ Q₂ i, q.val = 0 := by
      intro q hq; rw [hQ2_eq, thm17_eval_replicate_mid_no_insert hk n hn0 hnLast hnMid i hi0 (by omega) P₂ hP2_no0,
        Finset.mem_image] at hq
      rcases hq with ⟨r, hr, rfl⟩
      have hrle := hP2_le1 r hr; have hrne0 : r.val ≠ 0 := fun h0 => hP2_0 ((Fin.ext h0 : r = ⟨0, _⟩) ▸ hr)
      have hr1 : r.val = 1 := by omega
      rw [iterate_finCycleStep, hr1, Nat.add_comm 1 (n i - 1), Nat.sub_add_cancel (by omega), Nat.mod_self]
    let R₁ := D.evalFrom Q₁ [j2, j1]; let R₂ := D.evalFrom Q₂ [j2, j1]
    have hVQ1 : T17V hk n hn0 hnLast hnMid Q₁ := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ U₁ hV1
    have hVQ2 : T17V hk n hn0 hnLast hnMid Q₂ := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ U₂ hV2
    have hR1_1 : ⟨1, by omega⟩ ∈ R₁ i := by
      have hstep1 : ⟨n i - 1, by omega⟩ ∈ (D.step Q₁ j2) i := by
        change ⟨n i - 1, by omega⟩ ∈ (concatSubsetDFA (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step Q₁ j2 i
        rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid Q₁ j2 hi0]
        have hid_i : (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step q j2) = id := by
          funext q; exact thm17_step_other hk n hn0 hnLast hnMid i j2
            (fun h => by have := congrArg Fin.val h; dsimp [j2] at this; omega)
            (by intro h; dsimp [j2] at h; omega)
            (by intro h; dsimp [j2] at h; omega) q
        rw [hid_i, Finset.image_id]; split_ifs <;> [exact Finset.mem_insert_of_mem hQ1_last; exact hQ1_last]
      change ⟨1, by omega⟩ ∈ (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step (D.step Q₁ j2) j1 i
      rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid (D.step Q₁ j2) j1 hi0]
      have hm : ⟨1, by omega⟩ ∈ ((D.step Q₁ j2) i).image
          (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step q j1) := by
        rw [Finset.mem_image]; refine ⟨⟨n i - 1, by omega⟩, hstep1, ?_⟩
        rw [thm17_step_mid_succ hk n hn0 hnLast hnMid i hi0 (by omega)]; simp [show n i - 1 ≠ 0 by omega]
      split_ifs <;> [exact Finset.mem_insert_of_mem hm; exact hm]
    have hR2_sub0 : ∀ q ∈ R₂ i, q.val = 0 := by
      have hstep2 : ∀ q ∈ (D.step Q₂ j2) i, q.val = 0 := by
        intro q hq
        change q ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step Q₂ j2 i at hq
        rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid Q₂ j2 hi0] at hq
        have hid_i : (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step r j2) = id := by
          funext r; exact thm17_step_other hk n hn0 hnLast hnMid i j2
            (fun h => by have := congrArg Fin.val h; dsimp [j2] at this; omega)
            (by intro h; dsimp [j2] at h; omega)
            (by intro h; dsimp [j2] at h; omega) r
        rw [hid_i, Finset.image_id] at hq; split_ifs at hq with hacc
        · rcases Finset.mem_insert.mp hq with rfl | hqQ
          · rfl
          · exact hQ2_sub0 q hqQ
        · exact hQ2_sub0 q hq
      intro q hq; change q ∈ (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step (D.step Q₂ j2) j1 i at hq
      rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid (D.step Q₂ j2) j1 hi0] at hq
      have himg0 : ∀ z ∈ ((D.step Q₂ j2) i).image
          (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step r j1), z.val = 0 := by
        intro z hz; rw [Finset.mem_image] at hz; rcases hz with ⟨r, hr, rfl⟩
        rw [thm17_step_mid_succ hk n hn0 hnLast hnMid i hi0 (by omega) r]; simp [hstep2 r hr]
      split_ifs at hq with hacc
      · rcases Finset.mem_insert.mp hq with rfl | hz
        · rfl
        · exact himg0 q hz
      · exact himg0 q hq
    have hR2_j1_0 : ⟨0, thm17_pos hk n hn0 hnLast hnMid j1⟩ ∉ R₂ j1 := clear_j1 Q₂ hVQ2
    refine ⟨wA ++ [j2, j1] ++ List.replicate (n i - 2) i, ?_⟩
    rw [List.append_assoc, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append,
      RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
    have hmem1 : ⟨0, thm17_pos hk n hn0 hnLast hnMid j1⟩ ∈ (D.evalFrom R₁ (List.replicate (n i - 2) i)) j1 := by
      have hVR1 : T17V hk n hn0 hnLast hnMid (D.evalFrom R₁ (List.replicate (n i - 2) i)) :=
        concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ R₁
          (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ Q₁ hVQ1)
      have hf1 := thm17_mid_step_reach hk n hn0 hnLast hnMid i hi0 (by omega) R₁
        (q₀ := 1) (s := n i - 2) (by omega) hR1_1
      have hfin : (⟨1 + (n i - 2), by omega⟩ : Fin (n i)) = ⟨n i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin] at hf1; exact hVR1.accept_next (i := i.val) (by omega) ⟨_, hf1, by rw [thm17_accept_iff]⟩
    have hmem2 : ⟨0, thm17_pos hk n hn0 hnLast hnMid j1⟩ ∉ (D.evalFrom R₂ (List.replicate (n i - 2) i)) j1 := by
      have hR2_keep := thm17_eval_mid_next_component hk n hn0 hnLast hnMid i hi0 hi2 R₂ (n i - 2) (by
          intro s hs; rintro ⟨q, hq, ha⟩; rw [thm17_accept_iff] at ha
          have hle := thm17_mid_step_bound hk n hn0 hnLast hnMid i hi0 (by omega) R₂ hR2_sub0
            (by omega : s + 1 ≤ n i - 2) q hq
          omega)
      rw [hR2_keep]; exact hR2_j1_0
    intro heq; exact hmem2 (heq ▸ hmem1)
private lemma thm17_eval_replicate_last_self_prev_collapse {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : T17T n)
    (hV : T17V hk n hn0 hnLast hnMid T) :
    let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
    let m1 := n ⟨k - 1, k_sub_one_lt hk⟩; let ik2 : Fin k := ⟨k - 2, by omega⟩
    let U := D.evalFrom T (List.replicate (m1 - 1) ⟨k - 1, k_sub_one_lt hk⟩)
    (∀ q : Fin m1, q ∈ U ⟨k - 1, k_sub_one_lt hk⟩ → q.val = 0) ∧
    (∀ q : Fin (n ik2), q ∈ U ik2 → q.val ≤ 1) ∧
    (⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∈ T ik2 → ⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∈ U ik2) ∧
    (⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∉ T ik2 → ⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∉ U ik2) := by
  dsimp only; let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
  let m1 := n ⟨k - 1, k_sub_one_lt hk⟩; let ik2 : Fin k := ⟨k - 2, by omega⟩
  have hm1_2 : 2 ≤ m1 := hnLast
  have h1 : ∀ q : Fin m1, q ∈ (D.evalFrom T (List.replicate (m1 - 1) ⟨k - 1, k_sub_one_lt hk⟩))
      ⟨k - 1, k_sub_one_lt hk⟩ → q.val = 0 := by
    intro q hq; rw [thm17_eval_replicate_last_self_component, Finset.mem_image] at hq; rcases hq with ⟨r, _, rfl⟩
    by_cases hr0 : r.val = 0
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hr', iterate_thm17LastSelfStep_zero]
    · have hzero := iterate_thm17LastSelfStep_to_zero (by omega : 0 < m1) (m1 - 1) r.val (by omega) r.isLt (by omega)
      have hr' : (⟨r.val, r.isLt⟩ : Fin m1) = r := Fin.ext rfl; rw [hr'] at hzero; rw [hzero]
  have hstep_t : ∀ t : ℕ, 1 ≤ t →
      let U := D.evalFrom T (List.replicate t ⟨k - 1, k_sub_one_lt hk⟩); (∀ q : Fin (n ik2), q ∈ U ik2 → q.val ≤ 1) ∧
      (⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∈ T ik2 → ⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∈ U ik2) ∧
      (⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∉ T ik2 → ⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∉ U ik2) := by
    intro t ht; induction t with
    | zero => omega
    | succ t ih =>
      have hk2_eq : (⟨ik2.val + 1, by dsimp [ik2]; omega⟩ : Fin k) =
          ⟨k - 1, k_sub_one_lt hk⟩ := Fin.ext (by dsimp [ik2]; omega)
      by_cases ht0 : t = 0
      · subst ht0; have hp := thm17_step_mid_collapse_props hk n hn0 hnLast hnMid ik2
          (by dsimp [ik2]; omega) (by dsimp [ik2]; omega) T hV
        rw [hk2_eq] at hp; simpa [D, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil] using hp
      · obtain ⟨ih1, ih2, ih3⟩ := ih (by omega); dsimp only
        rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
        have hVU := concatSubsetDFA_evalFrom_valid (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid) (List.replicate t ⟨k - 1, k_sub_one_lt hk⟩) T hV
        have hp := thm17_step_mid_collapse_props hk n hn0 hnLast hnMid ik2
          (by dsimp [ik2]; omega) (by dsimp [ik2]; omega) _ hVU
        rw [hk2_eq] at hp; exact ⟨hp.1, fun h => hp.2.1 (ih2 h), fun h => hp.2.2 (ih3 h)⟩
  obtain ⟨h2, h3, h4⟩ := hstep_t (m1 - 1) (by omega); exact ⟨h1, h2, h3, h4⟩
private lemma thm17_eval_k2_last_trace {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : T17T n) (t : ℕ) :
    let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
    let m1 := n ⟨k - 1, k_sub_one_lt hk⟩; let ik2 : Fin k := ⟨k - 2, by omega⟩
    ∀ x : Fin m1, x ∈ (D.evalFrom T (List.replicate t ik2)) ⟨k - 1, k_sub_one_lt hk⟩ ↔
        (∃ y ∈ T ⟨k - 1, k_sub_one_lt hk⟩, (finCycleStep m1 (by omega))^[t] y = x) ∨
        (∃ s < t, (∃ q : Fin (n ik2), q ∈ (D.evalFrom T (List.replicate (s + 1) ik2)) ik2 ∧
            (thm17WitnessDFA k hk n hn0 hnLast hnMid ik2).accept q = true) ∧
          (finCycleStep m1 (by omega))^[t - 1 - s] ⟨0, by omega⟩ = x) := by
  dsimp only; let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
  let m1 := n ⟨k - 1, k_sub_one_lt hk⟩; let a : Fin k := ⟨k - 2, by omega⟩
  induction t with
  | zero => intro x; simp [RS59DFA.evalFrom_nil]
  | succ t ih =>
    intro x; rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
    set U := D.evalFrom T (List.replicate t a)
    change x ∈ (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U a ⟨k - 1, k_sub_one_lt hk⟩ ↔ _
    rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid U a (by dsimp; omega)]
    have himg : (U ⟨k - 1, k_sub_one_lt hk⟩).image
        (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩).step q a) =
        (U ⟨k - 1, k_sub_one_lt hk⟩).image (finCycleStep m1 (by omega)) := by
      congr 1; funext q; exact thm17_step_last_prev hk n hn0 hnLast hnMid q
    rw [himg]; have hidx : (⟨(⟨k - 1, k_sub_one_lt hk⟩ : Fin k).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (k_sub_one_lt hk)⟩ : Fin k) = a :=
      Fin.ext (by dsimp [a]; omega)
    have hcond_iff : (∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
            (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U a ⟨(⟨k - 1, k_sub_one_lt hk⟩ : Fin k).val - 1,
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (k_sub_one_lt hk)⟩,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨(⟨k - 1, k_sub_one_lt hk⟩ : Fin k).val - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) (k_sub_one_lt hk)⟩).accept q = true) ↔
        (∃ q : Fin (n a), q ∈ (D.evalFrom T (List.replicate (t + 1) a)) a ∧
          (thm17WitnessDFA k hk n hn0 hnLast hnMid a).accept q = true) := by
      rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      have hcast : ∀ (m : Fin k), m = a → ((∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
              (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U a m,
            (thm17WitnessDFA k hk n hn0 hnLast hnMid m).accept q = true) ↔
          (∃ q : Fin (n a), q ∈ (D.step U a) a ∧ (thm17WitnessDFA k hk n hn0 hnLast hnMid a).accept q = true)) := by
        rintro _ rfl; rfl
      exact hcast _ hidx
    have hmem_img_iff : x ∈ (U ⟨k - 1, k_sub_one_lt hk⟩).image (finCycleStep m1 (by omega)) ↔
        (∃ y ∈ T ⟨k - 1, k_sub_one_lt hk⟩, (finCycleStep m1 (by omega))^[t + 1] y = x) ∨
        (∃ s < t, (∃ q : Fin (n a), q ∈ (D.evalFrom T (List.replicate (s + 1) a)) a ∧
            (thm17WitnessDFA k hk n hn0 hnLast hnMid a).accept q = true) ∧
          (finCycleStep m1 (by omega))^[t - s] ⟨0, by omega⟩ = x) := by
      rw [Finset.mem_image]; constructor
      · rintro ⟨z, hz, rfl⟩; rcases (ih z).mp hz with ⟨y, hy, rfl⟩ | ⟨s, hs, hacc, rfl⟩
        · exact Or.inl ⟨y, hy, Function.iterate_succ_apply' _ _ _⟩
        · refine Or.inr ⟨s, hs, hacc, ?_⟩
          have hsub : t - s = (t - 1 - s) + 1 := by omega
          rw [hsub, Function.iterate_succ_apply']
      · rintro (⟨y, hy, rfl⟩ | ⟨s, hs, hacc, rfl⟩)
        · refine ⟨(finCycleStep m1 (by omega))^[t] y, (ih _).mpr (Or.inl ⟨y, hy, rfl⟩),
            (Function.iterate_succ_apply' _ _ _).symm⟩
        · have hsub : t - s = (t - 1 - s) + 1 := by omega
          refine ⟨(finCycleStep m1 (by omega))^[t - 1 - s] ⟨0, by omega⟩, (ih _).mpr (Or.inr ⟨s, hs, hacc, rfl⟩), ?_⟩
          rw [hsub, Function.iterate_succ_apply']
    constructor
    · intro hx; by_cases hacc_t : ∃ q : Fin (n a), q ∈ (D.evalFrom T (List.replicate (t + 1) a)) a ∧
          (thm17WitnessDFA k hk n hn0 hnLast hnMid a).accept q = true
      · have hacc_l := hcond_iff.mpr hacc_t; simp only [hacc_l, ↓reduceIte, Finset.mem_insert] at hx
        rcases hx with rfl | hx_img
        · exact Or.inr ⟨t, Nat.lt_succ_self t, hacc_t, by simp⟩
        · rcases hmem_img_iff.mp hx_img with h1 | ⟨s, hs, hacc, hfx⟩
          · exact Or.inl h1
          · exact Or.inr ⟨s, Nat.lt_succ_of_lt hs, hacc, by simpa using hfx⟩
      · have hacc_l : ¬ _ := fun h => hacc_t (hcond_iff.mp h); simp only [hacc_l, ↓reduceIte] at hx
        rcases hmem_img_iff.mp hx with h1 | ⟨s, hs, hacc, hfx⟩
        · exact Or.inl h1
        · exact Or.inr ⟨s, Nat.lt_succ_of_lt hs, hacc, by simpa using hfx⟩
    · rintro (h1 | ⟨s, hs, hacc, hfx⟩)
      · have hx_img := hmem_img_iff.mpr (Or.inl h1); split_ifs
        · exact Finset.mem_insert_of_mem hx_img
        · exact hx_img
      · by_cases hst : s = t
        · subst hst; have hacc_l := hcond_iff.mpr hacc
          simp only [hacc_l, ↓reduceIte, Finset.mem_insert]; left; simpa using hfx.symm
        · have hslt : s < t := by omega
          have hx_img := hmem_img_iff.mpr (Or.inr ⟨s, hslt, hacc, by simpa using hfx⟩)
          split_ifs <;> [exact Finset.mem_insert_of_mem hx_img; exact hx_img]
private lemma thm17_push_mid_from_zero_k2 {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) {U₁ U₂ : T17T n} (hV1 : T17V hk n hn0 hnLast hnMid U₁)
    (hV2 : T17V hk n hn0 hnLast hnMid U₂) (heq_last : U₁ ⟨k - 1, k_sub_one_lt hk⟩ = U₂ ⟨k - 1, k_sub_one_lt hk⟩)
    (h0_1 : ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, by omega⟩⟩ ∈ U₁ ⟨k - 2, by omega⟩)
    (h0_2 : ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, by omega⟩⟩ ∉ U₂ ⟨k - 2, by omega⟩) :
    ∃ w : List (Fin k), ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom U₁ w)
    ⟨k - 1, k_sub_one_lt hk⟩ ≠
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom U₂ w)
    ⟨k - 1, k_sub_one_lt hk⟩ := by
  let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
  let ik2 : Fin k := ⟨k - 2, by omega⟩
  let ik1 : Fin k := ⟨k - 1, k_sub_one_lt hk⟩; let m1 := n ik1; let m2 := n ik2; have hm1 : 2 ≤ m1 := hnLast
  have hm2 : 3 ≤ m2 := hnMid ik2 (by dsimp [ik2]; omega) (by dsimp [ik2]; omega)
  let wClear := List.replicate (m1 - 1) ik1; let P₁ := D.evalFrom U₁ wClear
  let P₂ := D.evalFrom U₂ wClear; have hVP1 := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wClear U₁ hV1
  have hVP2 := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wClear U₂ hV2
  obtain ⟨hP1_last0, hP1_le1, hP1_0in, _⟩ := thm17_eval_replicate_last_self_prev_collapse hk n hn0 hnLast hnMid U₁ hV1
  obtain ⟨hP2_last0, hP2_le1, _, hP2_0not⟩ :=
    thm17_eval_replicate_last_self_prev_collapse hk n hn0 hnLast hnMid U₂ hV2
  have hP1_0 : ⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∈ P₁ ik2 := hP1_0in h0_1
  have hP2_0 : ⟨0, thm17_pos hk n hn0 hnLast hnMid ik2⟩ ∉ P₂ ik2 := hP2_0not h0_2
  have hP_last_eq : P₁ ik1 = P₂ ik1 := by
    dsimp only [P₁, P₂, wClear, D]
    rw [thm17_eval_replicate_last_self_component, thm17_eval_replicate_last_self_component, heq_last]
  have hP2_no0 : ik2.val = 1 → ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ P₂ ⟨0, by omega⟩ := by
    intro hi1 hf0; have h0in := hVP2.accept_next (i := 0) (by omega) ⟨_, hf0, by rw [thm17_accept_iff]⟩
    have hi_eq : (⟨0 + 1, by omega⟩ : Fin k) = ik2 := Fin.ext (by simpa using hi1.symm); exact hP2_0 (hi_eq ▸ h0in)
  let wA := wClear ++ List.replicate (m2 - 1) ik2; by_cases hA_ne : (D.evalFrom U₁ wA) ik1 ≠ (D.evalFrom U₂ wA) ik1
  · exact ⟨wA, hA_ne⟩
  · push Not at hA_ne; let Q₁ := D.evalFrom U₁ wA
    let Q₂ := D.evalFrom U₂ wA; have hQ1_eq : Q₁ = D.evalFrom P₁ (List.replicate (m2 - 1) ik2) := by
      dsimp only [Q₁, P₁, wA]; rw [RS59DFA.evalFrom_append]
    have hQ2_eq : Q₂ = D.evalFrom P₂ (List.replicate (m2 - 1) ik2) := by
      dsimp only [Q₂, P₂, wA]; rw [RS59DFA.evalFrom_append]
    have hm2_n : 3 ≤ n ik2 := hm2; have hQ1_last_k2 : ⟨m2 - 1, by omega⟩ ∈ Q₁ ik2 := by
      rw [hQ1_eq]; have hm := thm17_mid_step_reach hk n hn0 hnLast hnMid ik2 (by dsimp [ik2]; omega)
        (by dsimp [ik2]; omega) P₁ (q₀ := 0) (s := m2 - 1) (by change 0 + (n ik2 - 1) < n ik2; omega) hP1_0
      simpa using hm
    have hQ1_0_k1 : ⟨0, by omega⟩ ∈ Q₁ ik1 := by
      rw [hQ1_eq, thm17_eval_k2_last_trace]; refine Or.inr ⟨m2 - 2, by omega, ?_, ?_⟩
      · have hsub : (m2 - 2) + 1 = m2 - 1 := by omega
        rw [hsub]; have hlt_k2 : m2 - 1 < n ⟨k - 2, by omega⟩ := by change n ik2 - 1 < n ik2; omega
        exact ⟨⟨m2 - 1, hlt_k2⟩, by simpa [hQ1_eq] using hQ1_last_k2, by rw [thm17_accept_iff]⟩
      · have hzero : m2 - 1 - 1 - (m2 - 2) = 0 := by omega
        rw [hzero]; rfl
    have hQ2_0_k1 : ⟨0, by omega⟩ ∈ Q₂ ik1 := by dsimp only [Q₂]; rw [← hA_ne]; exact hQ1_0_k1
    have hmod_zero : (m2 - 1) % m1 = 0 := by
      rw [hQ2_eq, thm17_eval_k2_last_trace] at hQ2_0_k1
      rcases hQ2_0_k1 with ⟨y, hy, hyeq⟩ | ⟨s, hs, ⟨q, hq, ha⟩, hfeq⟩
      · have hy0 := hP2_last0 y hy; have hv := congrArg Fin.val hyeq
        rw [iterate_finCycleStep, hy0, Nat.zero_add] at hv; exact hv
      · rw [thm17_eval_replicate_mid_no_insert hk n hn0 hnLast hnMid ik2
            (by dsimp [ik2]; omega) (by dsimp [ik2]; omega) P₂ hP2_no0, Finset.mem_image] at hq
        rcases hq with ⟨r, hr, rfl⟩
        have hrle := hP2_le1 r hr; have hrne0 : r.val ≠ 0 := fun h0 => hP2_0 ((Fin.ext h0 : r = ⟨0, _⟩) ▸ hr)
        have hr1 : r.val = 1 := by omega
        rw [thm17_accept_iff] at ha; rw [iterate_finCycleStep, hr1] at ha; have hs_eq : s = m2 - 3 := by
          have hlt : 1 + (s + 1) < m2 ∨ 1 + (s + 1) = m2 := by omega
          rcases hlt with hlt | heq
          · rw [Nat.mod_eq_of_lt hlt] at ha; change 1 + (s + 1) = n ik2 - 1 at ha; change s = n ik2 - 3; omega
          · rw [heq, Nat.mod_self] at ha; change 0 = n ik2 - 1 at ha; omega
        have hv := congrArg Fin.val hfeq; rw [iterate_finCycleStep, Nat.zero_add, hs_eq] at hv
        have hsub : m2 - 1 - 1 - (m2 - 3) = 1 := by omega
        rw [hsub, Nat.mod_eq_of_lt hm1] at hv; dsimp at hv; omega
    have hQ2_sub0 : ∀ q ∈ Q₂ ik2, q.val = 0 := by
      intro q hq; rw [hQ2_eq, thm17_eval_replicate_mid_no_insert hk n hn0 hnLast hnMid ik2
          (by dsimp [ik2]; omega) (by dsimp [ik2]; omega) P₂ hP2_no0, Finset.mem_image] at hq
      rcases hq with ⟨r, hr, rfl⟩
      have hrle := hP2_le1 r hr; have hrne0 : r.val ≠ 0 := fun h0 => hP2_0 ((Fin.ext h0 : r = ⟨0, _⟩) ▸ hr)
      have hr1 : r.val = 1 := by omega
      rw [iterate_finCycleStep, hr1, Nat.add_comm 1 (m2 - 1), Nat.sub_add_cancel (by omega), Nat.mod_self]
    let R₁ := D.evalFrom Q₁ wClear; let R₂ := D.evalFrom Q₂ wClear
    have hVQ1 := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wA U₁ hV1
    have hVQ2 := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wA U₂ hV2
    obtain ⟨_, _, _, _⟩ := thm17_eval_replicate_last_self_prev_collapse hk n hn0 hnLast hnMid Q₁ hVQ1
    obtain ⟨hR2_last0, _, _, _⟩ := thm17_eval_replicate_last_self_prev_collapse hk n hn0 hnLast hnMid Q₂ hVQ2
    have hR1_1 : ⟨1, by omega⟩ ∈ R₁ ik2 := by
      have hreach_1 : ∀ t : ℕ, 1 ≤ t → ⟨1, by omega⟩ ∈ (D.evalFrom Q₁ (List.replicate t ik1)) ik2 := by
        intro t ht; induction t with
        | zero => omega
        | succ t ih =>
          have hk2_eq : (⟨ik2.val + 1, by dsimp [ik2]; omega⟩ : Fin k) = ik1 := Fin.ext (by dsimp [ik2, ik1]; omega)
          by_cases ht0 : t = 0
          · subst ht0; change ⟨1, by omega⟩ ∈ (D.step Q₁ ik1) ik2
            rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid Q₁ ik1 (by dsimp [ik2]; omega)]
            have hm : ⟨1, by omega⟩ ∈ (Q₁ ik2).image
                (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ik2).step q ik1) := by
              rw [Finset.mem_image]; refine ⟨⟨m2 - 1, by omega⟩, hQ1_last_k2, ?_⟩
              rw [← hk2_eq, thm17_step_mid_succ hk n hn0 hnLast hnMid ik2
                (by dsimp [ik2]; omega) (by dsimp [ik2]; omega)]
              simp [show m2 - 1 ≠ 0 by omega]
            split_ifs <;> [exact Finset.mem_insert_of_mem hm; exact hm]
          · rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
            rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid _ ik1 (by dsimp [ik2]; omega)]
            have hm : ⟨1, by omega⟩ ∈ ((D.evalFrom Q₁ (List.replicate t ik1)) ik2).image
                (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ik2).step q ik1) := by
              rw [Finset.mem_image]; refine ⟨⟨1, by omega⟩, ih (by omega), ?_⟩
              rw [← hk2_eq, thm17_step_mid_succ hk n hn0 hnLast hnMid ik2
                (by dsimp [ik2]; omega) (by dsimp [ik2]; omega)]
              simp
            split_ifs <;> [exact Finset.mem_insert_of_mem hm; exact hm]
      exact hreach_1 (m1 - 1) (by omega)
    have hR2_sub0 : ∀ q ∈ R₂ ik2, q.val = 0 := by
      have hstay0 : ∀ t : ℕ, ∀ q ∈ (D.evalFrom Q₂ (List.replicate t ik1)) ik2, q.val = 0 := by
        intro t; induction t with
        | zero => simpa [RS59DFA.evalFrom_nil] using hQ2_sub0
        | succ t ih =>
          intro q hq
          rw [jj25_replicate_succ_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil] at hq
          rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid _ ik1 (by dsimp [ik2]; omega)] at hq
          have hk2_eq : (⟨ik2.val + 1, by dsimp [ik2]; omega⟩ : Fin k) = ik1 := Fin.ext (by dsimp [ik2, ik1]; omega)
          have himg0 : ∀ z ∈ ((D.evalFrom Q₂ (List.replicate t ik1)) ik2).image
              (fun r => (thm17WitnessDFA k hk n hn0 hnLast hnMid ik2).step r ik1), z.val = 0 := by
            intro z hz; rw [Finset.mem_image] at hz; rcases hz with ⟨r, hr, rfl⟩
            rw [← hk2_eq, thm17_step_mid_succ hk n hn0 hnLast hnMid ik2
              (by dsimp [ik2]; omega) (by dsimp [ik2]; omega) r]
            simp [ih r hr]
          split_ifs at hq with hacc
          · rcases Finset.mem_insert.mp hq with rfl | hz
            · rfl
            · exact himg0 q hz
          · exact himg0 q hq
      exact hstay0 (m1 - 1)
    refine ⟨wA ++ wClear ++ List.replicate (m2 - 2) ik2, ?_⟩
    have hsplit1 : D.evalFrom U₁ (wA ++ wClear ++ List.replicate (m2 - 2) ik2) =
        D.evalFrom R₁ (List.replicate (m2 - 2) ik2) := by
      simp only [R₁, Q₁, RS59DFA.evalFrom_append]
    have hsplit2 : D.evalFrom U₂ (wA ++ wClear ++ List.replicate (m2 - 2) ik2) =
        D.evalFrom R₂ (List.replicate (m2 - 2) ik2) := by
      simp only [R₂, Q₂, RS59DFA.evalFrom_append]
    rw [hsplit1, hsplit2]
    have hmem1 : ⟨0, by omega⟩ ∈ (D.evalFrom R₁ (List.replicate (m2 - 2) ik2)) ik1 := by
      rw [thm17_eval_k2_last_trace]; refine Or.inr ⟨m2 - 3, by omega, ?_, ?_⟩
      · have hsub : (m2 - 3) + 1 = m2 - 2 := by omega
        rw [hsub]; have hlt_k2 : 1 + (m2 - 2) < n ik2 := by change 1 + (n ik2 - 2) < n ik2; omega
        have hf1 := thm17_mid_step_reach hk n hn0 hnLast hnMid ik2 (by dsimp [ik2]; omega)
          (by dsimp [ik2]; omega) R₁ (q₀ := 1) (s := m2 - 2) hlt_k2 hR1_1
        refine ⟨⟨1 + (m2 - 2), hlt_k2⟩, hf1, ?_⟩
        rw [thm17_accept_iff]; change 1 + (n ik2 - 2) = n ik2 - 1; omega
      · have hzero : m2 - 2 - 1 - (m2 - 3) = 0 := by omega
        rw [hzero]; rfl
    have hmem2 : ⟨0, by omega⟩ ∉ (D.evalFrom R₂ (List.replicate (m2 - 2) ik2)) ik1 := by
      rw [thm17_eval_k2_last_trace]; rintro (⟨y, hy, hyeq⟩ | ⟨s, hs, ⟨q, hq, ha⟩, _⟩)
      · have hy0 := hR2_last0 y hy; have hv := congrArg Fin.val hyeq
        rw [iterate_finCycleStep, hy0, Nat.zero_add] at hv; have hsucc : m2 - 1 = (m2 - 2) + 1 := by omega
        rw [hsucc, Nat.add_mod, hv, Nat.zero_add, Nat.mod_mod_of_dvd _ (dvd_refl _),
          Nat.mod_eq_of_lt (by omega : 1 < m1)] at hmod_zero
        omega
      · rw [thm17_accept_iff] at ha; have hsle : s + 1 ≤ n ik2 - 2 := by change s < n ik2 - 2 at hs; omega
        have hle := thm17_mid_step_bound hk n hn0 hnLast hnMid ik2 (by dsimp [ik2]; omega)
          (by dsimp [ik2]; omega) R₂ hR2_sub0 hsle q hq
        change q.val = n ik2 - 1 at ha; omega
    intro heq; rw [← heq] at hmem2; exact hmem2 hmem1
private lemma thm17_push_mid {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k) (hi0 : 0 < i.val) (hil : i.val + 1 < k)
    {T₁ T₂ : T17T n} (hV1 : T17V hk n hn0 hnLast hnMid T₁) (hV2 : T17V hk n hn0 hnLast hnMid T₂)
    (hne : T₁ i ≠ T₂ i) (_hgt : ∀ j : Fin k, i.val < j.val → T₁ j = T₂ j) :
    ∃ w : List (Fin k), ∃ j : Fin k, i.val < j.val ∧
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₁ w) j ≠
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₂ w) j := by
  let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
  have hni : 3 ≤ n i := hnMid i hi0 hil
  have from_zero : ∀ (U₁ U₂ : T17T n), T17V hk n hn0 hnLast hnMid U₁ → T17V hk n hn0 hnLast hnMid U₂ →
      ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ U₁ i →
      ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉ U₂ i →
      ∃ w : List (Fin k), ∃ j : Fin k, i.val < j.val ∧ (D.evalFrom U₁ w) j ≠ (D.evalFrom U₂ w) j := by
    intro U₁ U₂ hVU1 hVU2 h01 h02; by_cases hgtU : ∃ j : Fin k, i.val < j.val ∧ U₁ j ≠ U₂ j
    · obtain ⟨j, hj, hnej⟩ := hgtU; exact ⟨[], j, hj, by simpa [RS59DFA.evalFrom_nil] using hnej⟩
    · push Not at hgtU; by_cases hi2 : i.val + 2 < k
      · obtain ⟨w, hw⟩ := thm17_push_mid_from_zero_lt hk n hn0 hnLast hnMid i hi0 hi2 hVU1 hVU2 h01 h02
        exact ⟨w, ⟨i.val + 1, by omega⟩, by dsimp; omega, hw⟩
      · have hik2 : i = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlast_eq : U₁ ⟨k - 1, k_sub_one_lt hk⟩ = U₂ ⟨k - 1, k_sub_one_lt hk⟩ :=
          hgtU ⟨k - 1, k_sub_one_lt hk⟩ (by dsimp; omega)
        have hcast : ∀ (m : Fin k), m = ⟨k - 2, by omega⟩ → ⟨0, thm17_pos hk n hn0 hnLast hnMid m⟩ ∈ U₁ m →
            ⟨0, thm17_pos hk n hn0 hnLast hnMid m⟩ ∉ U₂ m →
            ∃ w : List (Fin k), (D.evalFrom U₁ w) ⟨k - 1, k_sub_one_lt hk⟩ ≠
              (D.evalFrom U₂ w) ⟨k - 1, k_sub_one_lt hk⟩ := by
          rintro _ rfl h1 h2; exact thm17_push_mid_from_zero_k2 hk n hn0 hnLast hnMid hVU1 hVU2 hlast_eq h1 h2
        obtain ⟨w, hw⟩ := hcast i hik2 h01 h02; exact ⟨w, ⟨k - 1, k_sub_one_lt hk⟩, by dsimp; omega, hw⟩
  have push_direct : ∀ (A₁ A₂ : T17T n), T17V hk n hn0 hnLast hnMid A₁ → T17V hk n hn0 hnLast hnMid A₂ →
      (i.val = 1 → ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ A₁ ⟨0, by omega⟩) →
      (i.val = 1 → ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ A₂ ⟨0, by omega⟩) →
      ∀ q : Fin (n i), 0 < q.val → q ∈ A₁ i → q ∉ A₂ i →
      ∃ w : List (Fin k), ∃ j : Fin k, i.val < j.val ∧ (D.evalFrom A₁ w) j ≠ (D.evalFrom A₂ w) j := by
    intro A₁ A₂ hVA1 hVA2 hn1 hn2 q hq0 hq1 hq2; let t := n i - q.val
    let U₁ := D.evalFrom A₁ (List.replicate t i); let U₂ := D.evalFrom A₂ (List.replicate t i)
    have h0U1 : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ U₁ i := by
      dsimp only [U₁]
      rw [thm17_eval_replicate_mid_no_insert hk n hn0 hnLast hnMid i hi0 hil A₁ hn1, Finset.mem_image]
      refine ⟨q, hq1, Fin.ext ?_⟩
      rw [iterate_finCycleStep]; dsimp [t]; rw [Nat.add_sub_of_le (le_of_lt q.isLt), Nat.mod_self]
    have h0U2 : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∉ U₂ i := by
      dsimp only [U₂]
      rw [thm17_eval_replicate_mid_no_insert hk n hn0 hnLast hnMid i hi0 hil A₂ hn2, Finset.mem_image]
      rintro ⟨r, hr, hreq⟩; have hv := congrArg Fin.val hreq; rw [iterate_finCycleStep] at hv
      have hreq' : r = q := by
        ext
        by_cases hlt : r.val + t < n i
        · rw [Nat.mod_eq_of_lt hlt] at hv; dsimp [t] at hv; omega
        · have hlt2 : r.val + t - n i < n i := by have := r.isLt; dsimp [t]; omega
          have hmod : (r.val + t) % n i = r.val + t - n i := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
          rw [hmod] at hv; dsimp [t] at hv; omega
      exact hq2 (hreq' ▸ hr)
    obtain ⟨w2, j, hj, hne2⟩ := from_zero U₁ U₂ (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ A₁ hVA1)
      (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ A₂ hVA2) h0U1 h0U2
    exact ⟨List.replicate t i ++ w2, j, hj, by simpa [RS59DFA.evalFrom_append] using hne2⟩
  by_cases h0_1 : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ T₁ i
  · by_cases h0_2 : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ T₂ i
    · have stage1_asymm : ∀ (A₁ A₂ : T17T n), T17V hk n hn0 hnLast hnMid A₁ → T17V hk n hn0 hnLast hnMid A₂ →
          ∀ q : Fin (n i), 0 < q.val → q ∈ A₁ i → q ∉ A₂ i →
          ∃ w : List (Fin k), ∃ j : Fin k, i.val < j.val ∧ (D.evalFrom A₁ w) j ≠ (D.evalFrom A₂ w) j := by
        intro A₁ A₂ hVA1 hVA2 q hq0 hq1 hq2; by_cases hi1 : i.val = 1
        · by_cases hf1 : ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∈ A₁ ⟨0, by omega⟩
          · by_cases hf2 : ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∈ A₂ ⟨0, by omega⟩
            · let B₁ := D.step A₁ ⟨0, by omega⟩
              let B₂ := D.step A₂ ⟨0, by omega⟩
              have hVB1 := concatStepTuple_valid (by omega : 0 < k) _ hVA1 ⟨0, by omega⟩
              have hVB2 := concatStepTuple_valid (by omega : 0 < k) _ hVA2 ⟨0, by omega⟩
              have hno_f0 : ∀ (A : T17T n), T17V hk n hn0 hnLast hnMid A →
                  ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∈ A ⟨0, by omega⟩ →
                  ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ (D.step A ⟨0, by omega⟩) ⟨0, by omega⟩ := by
                intro A hVA hfA; obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp hVA.head_card
                have hqf : q₀ = ⟨n ⟨0, by omega⟩ - 1, by omega⟩ := by
                  rw [hq₀, Finset.mem_singleton] at hfA; exact hfA.symm
                rw [thm17_concatStep_zero, hq₀, hqf, Finset.image_singleton, Finset.mem_singleton,
                  thm17_step_zero_self]
                intro heq; have hv := congrArg Fin.val heq; have h1le : 1 ≤ n ⟨0, by omega⟩ := by omega
                simp only [finCycleStep, Nat.sub_add_cancel h1le, Nat.mod_self] at hv; omega
              have hB_i : ∀ (A : T17T n), T17V hk n hn0 hnLast hnMid A →
                  ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∈ A ⟨0, by omega⟩ →
                  (D.step A ⟨0, by omega⟩) i = A i := by
                intro A hVA hfA; have hi_eq : i = ⟨0 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hstep1 : (D.step A ⟨0, by omega⟩) ⟨0 + 1, by omega⟩ = A ⟨0 + 1, by omega⟩ := by
                  change (concatSubsetDFA (by omega : 0 < k)
                    (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step A ⟨0, by omega⟩ ⟨0 + 1, by omega⟩ = _
                  rw [thm17_concatStep_succ]; let h0k : 0 < k := Nat.lt_of_succ_lt (by omega : 0 + 1 < k)
                  have hno_acc : ¬ ∃ r ∈ (concatSubsetDFA (by omega : 0 < k)
                        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step A ⟨0, by omega⟩ ⟨0, h0k⟩,
                      (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨0, h0k⟩).accept r = true := by
                    rintro ⟨r, hr, ha⟩; rw [thm17_accept_iff] at ha
                    exact hno_f0 A hVA hfA ((Fin.ext ha : r = ⟨n ⟨0, h0k⟩ - 1, by omega⟩) ▸ hr)
                  simp only [hno_acc, ↓reduceIte]; have hid : (fun r : Fin (n ⟨1, by omega⟩) =>
                      (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨1, by omega⟩).step r ⟨0, by omega⟩) = id := by
                    funext r; exact thm17_step_other hk n hn0 hnLast hnMid ⟨1, by omega⟩ ⟨0, by omega⟩
                      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                      (by intro h; dsimp at h; omega) (by intro h; dsimp at h; omega) r
                  rw [hid, Finset.image_id]
                have hcast : ∀ (m : Fin k), m = ⟨0 + 1, by omega⟩ → (D.step A ⟨0, by omega⟩) m = A m := by
                  rintro _ rfl; exact hstep1
                exact hcast i hi_eq
              have hq1B : q ∈ B₁ i := by dsimp only [B₁]; rw [hB_i A₁ hVA1 hf1]; exact hq1
              have hq2B : q ∉ B₂ i := by dsimp only [B₂]; rw [hB_i A₂ hVA2 hf2]; exact hq2
              obtain ⟨w, j, hj, hneB⟩ := push_direct B₁ B₂ hVB1 hVB2
                (fun _ => hno_f0 A₁ hVA1 hf1) (fun _ => hno_f0 A₂ hVA2 hf2) q hq0 hq1B hq2B
              exact ⟨⟨0, by omega⟩ :: w, j, hj, by simpa [RS59DFA.evalFrom_cons, B₁, B₂] using hneB⟩
            · obtain ⟨hW1, hW2⟩ := thm17_push_21_of_f0_diff hk n hn0 hnLast hnMid hf1 hf2
              let w21 : List (Fin k) := [⟨2, by omega⟩, ⟨1, by omega⟩]
              have hi_eq : (⟨1, by omega⟩ : Fin k) = i := Fin.ext hi1.symm
              have hcast1 : ∀ (m : Fin k), (⟨1, by omega⟩ : Fin k) = m →
                  ⟨0, thm17_pos hk n hn0 hnLast hnMid m⟩ ∈ (D.evalFrom A₁ w21) m ∧
                  ⟨0, thm17_pos hk n hn0 hnLast hnMid m⟩ ∉ (D.evalFrom A₂ w21) m := by
                rintro _ rfl; exact ⟨hW1, hW2⟩
              obtain ⟨hW1', hW2'⟩ := hcast1 i hi_eq
              obtain ⟨w2, j, hj, hne2⟩ := from_zero (D.evalFrom A₁ w21) (D.evalFrom A₂ w21)
                (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ A₁ hVA1)
                (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ A₂ hVA2) hW1' hW2'
              exact ⟨w21 ++ w2, j, hj, by simpa [RS59DFA.evalFrom_append] using hne2⟩
          · by_cases hf2 : ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∈ A₂ ⟨0, by omega⟩
            · obtain ⟨hW2, hW1⟩ := thm17_push_21_of_f0_diff hk n hn0 hnLast hnMid hf2 hf1
              let w21 : List (Fin k) := [⟨2, by omega⟩, ⟨1, by omega⟩]
              have hi_eq : (⟨1, by omega⟩ : Fin k) = i := Fin.ext hi1.symm
              have hcast2 : ∀ (m : Fin k), (⟨1, by omega⟩ : Fin k) = m →
                  ⟨0, thm17_pos hk n hn0 hnLast hnMid m⟩ ∈ (D.evalFrom A₂ w21) m ∧
                  ⟨0, thm17_pos hk n hn0 hnLast hnMid m⟩ ∉ (D.evalFrom A₁ w21) m := by
                rintro _ rfl; exact ⟨hW2, hW1⟩
              obtain ⟨hW2', hW1'⟩ := hcast2 i hi_eq
              obtain ⟨w2, j, hj, hne2⟩ := from_zero (D.evalFrom A₂ w21) (D.evalFrom A₁ w21)
                (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ A₂ hVA2)
                (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ A₁ hVA1) hW2' hW1'
              exact ⟨w21 ++ w2, j, hj, by simpa [RS59DFA.evalFrom_append] using hne2.symm⟩
            · exact push_direct A₁ A₂ hVA1 hVA2 (fun _ => hf1) (fun _ => hf2) q hq0 hq1 hq2
        · exact push_direct A₁ A₂ hVA1 hVA2 (fun h => absurd h hi1) (fun h => absurd h hi1) q hq0 hq1 hq2
      by_contra hnone
      push Not at hnone; apply hne; ext q; by_cases hq0 : q.val = 0
      · have hq' : q = ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ := Fin.ext hq0; rw [hq']; exact iff_of_true h0_1 h0_2
      · constructor
        · intro h1; by_contra h2; obtain ⟨w, j, hj, hne'⟩ := stage1_asymm T₁ T₂ hV1 hV2 q (by omega) h1 h2
          exact hne' (hnone w j hj)
        · intro h2; by_contra h1; obtain ⟨w, j, hj, hne'⟩ := stage1_asymm T₂ T₁ hV2 hV1 q (by omega) h2 h1
          exact hne' (hnone w j hj).symm
    · exact from_zero T₁ T₂ hV1 hV2 h0_1 h0_2
  · by_cases h0_2 : ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ ∈ T₂ i
    · obtain ⟨w, j, hj, hne'⟩ := from_zero T₂ T₁ hV2 hV1 h0_2 h0_1; exact ⟨w, j, hj, hne'.symm⟩
    · have hno0_1 : i.val = 1 → ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ T₁ ⟨0, by omega⟩ := by
        intro hi1 hf0; have hi_eq : (⟨0 + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
        exact h0_1 (hi_eq ▸ hV1.accept_next (i := 0) (by omega) ⟨_, hf0, by rw [thm17_accept_iff]⟩)
      have hno0_2 : i.val = 1 → ⟨n ⟨0, by omega⟩ - 1, by omega⟩ ∉ T₂ ⟨0, by omega⟩ := by
        intro hi1 hf0; have hi_eq : (⟨0 + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
        exact h0_2 (hi_eq ▸ hV2.accept_next (i := 0) (by omega) ⟨_, hf0, by rw [thm17_accept_iff]⟩)
      by_contra hnone
      push Not at hnone; apply hne; ext q; by_cases hq0 : q.val = 0
      · have hq' : q = ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩ := Fin.ext hq0; rw [hq']; exact iff_of_false h0_1 h0_2
      · constructor
        · intro h1; by_contra h2; obtain ⟨w, j, hj, hne'⟩ := push_direct T₁ T₂ hV1 hV2 hno0_1 hno0_2 q (by omega) h1 h2
          exact hne' (hnone w j hj)
        · intro h2; by_contra h1; obtain ⟨w, j, hj, hne'⟩ := push_direct T₂ T₁ hV2 hV1 hno0_2 hno0_1 q (by omega) h2 h1
          exact hne' (hnone w j hj).symm

/-- Every pair of distinct valid tuples of `thm17WitnessDFA` is distinguishable in `concatSubsetDFA`. -/
theorem thm17_valid_distinguishable {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T₁ T₂ : ConcatTuple (fun i => Fin (n i)))
    (hV1 : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T₁)
    (hV2 : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T₂)
    (hne : T₁ ≠ T₂) :
    ∃ z : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
        ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₁ z) ≠
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).accept
        ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T₂ z) := by
  let D := concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
  have hmax : ∀ (d : ℕ) (U₁ U₂ : ConcatTuple (fun i => Fin (n i))),
      IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) U₁ →
      IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) U₂ →
      (∃ i : Fin k, k - 1 - i.val ≤ d ∧ U₁ i ≠ U₂ i) →
      ∃ z : List (Fin k), D.accept (D.evalFrom U₁ z) ≠ D.accept (D.evalFrom U₂ z) := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro U₁ U₂ hVU1 hVU2 hdiff; let S : Finset (Fin k) := Finset.univ.filter (fun j => U₁ j ≠ U₂ j)
      have hSne : S.Nonempty := by
        rcases hdiff with ⟨i, _, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let imax := S.max' hSne; have himax_mem : imax ∈ S := Finset.max'_mem S hSne
      have himax_ne : U₁ imax ≠ U₂ imax := (Finset.mem_filter.mp himax_mem).2
      have himax_gt : ∀ j : Fin k, imax.val < j.val → U₁ j = U₂ j := by
        intro j hj; by_contra hnej
        have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnej⟩; have hle := Finset.le_max' S j hjmem
        have : j.val ≤ imax.val := hle; omega
      have himax_d : k - 1 - imax.val ≤ d := by
        rcases hdiff with ⟨i, hid, hi⟩
        have hle := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩); have : i.val ≤ imax.val := hle
        omega
      by_cases hlast : imax.val + 1 = k
      · have heq_last : imax = ⟨k - 1, k_sub_one_lt hk⟩ := Fin.ext (by dsimp; omega)
        exact thm17_sep_last hk n hn0 hnLast hnMid (heq_last ▸ himax_ne)
      · by_cases hi0 : imax.val = 0
        · have heq0 : imax = ⟨0, by omega⟩ := Fin.ext hi0
          obtain ⟨w, j, hj, hnej⟩ := thm17_push_0 hk n hn0 hnLast hnMid (heq0 ▸ himax_ne)
          have hlt : k - 1 - j.val < d := by omega
          obtain ⟨z, hz⟩ := ih (k - 1 - j.val) hlt (D.evalFrom U₁ w) (D.evalFrom U₂ w)
            (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ w U₁ hVU1)
            (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ w U₂ hVU2)
            ⟨j, le_refl _, hnej⟩
          exact ⟨w ++ z, by simpa [RS59DFA.evalFrom_append] using hz⟩
        · obtain ⟨w, j, hj, hnej⟩ := thm17_push_mid hk n hn0 hnLast hnMid imax
            (by omega) (by omega) hVU1 hVU2 himax_ne himax_gt
          have hlt : k - 1 - j.val < d := by omega
          obtain ⟨z, hz⟩ := ih (k - 1 - j.val) hlt (D.evalFrom U₁ w) (D.evalFrom U₂ w)
            (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ w U₁ hVU1)
            (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ w U₂ hVU2)
            ⟨j, le_refl _, hnej⟩
          exact ⟨w ++ z, by simpa [RS59DFA.evalFrom_append] using hz⟩
  have hex : ∃ i : Fin k, T₁ i ≠ T₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  exact hmax (k - 1) T₁ T₂ hV1 hV2 ⟨i, by omega, hi⟩

/-- **Theorem 17 (`thm:k_letter_witness`):** For every `3 ≤ k` and sizes `2 ≤ n₀`, `2 ≤ n (k - 1)`,
and `3 ≤ n i` (`0 < i < k - 1`), the `k`-letter witness family `thm17WitnessDFA` achieves exact
multiple-concatenation state complexity `#τₖ(n)`: every recognizing DFA has size at least `#τₖ(n)`. -/
theorem thm17_k_witness_exact {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA (Fin k) Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (thm17WitnessDFA k hk n hn0 hnLast hnMid i))) :
    tauBound (by omega : 2 ≤ k) n ≤ dfaSize D := by
  have hlb := valid_tuple_lower_bound_of_reach_dist (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
    (thm17_all_valid_reachable hk n hn0 hnLast hnMid)
    (thm17_valid_distinguishable hk n hn0 hnLast hnMid) D hD
  have hcard : Fintype.card { S : ConcatTuple (fun i => Fin (n i)) //
      IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) S } =
      tauBound (by omega : 2 ≤ k) n := by
    have hcard_eq := thm6_valid_card_eq_tauBound (by omega : 2 ≤ k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
      (fun i => by
        by_cases h0 : i.val = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0; rw [Fintype.card_fin]; exact hi0 ▸ hn0
        · by_cases hl : i.val + 1 = k
          · have hil : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [Fintype.card_fin]; exact hil ▸ hnLast
          · rw [Fintype.card_fin]; have := hnMid i (by omega) (by omega); omega)
      (fun i => ⟨n i - 1, Nat.sub_lt (thm17_pos hk n hn0 hnLast hnMid i) Nat.zero_lt_one⟩)
      (fun i q => by simp [thm17WitnessDFA, Fin.ext_iff])
      (fun i h => by
        have hv := congrArg Fin.val h; have hni : 2 ≤ n i := by
          by_cases h0 : i.val = 0
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0; exact hi0 ▸ hn0
          · by_cases hl : i.val + 1 = k
            · have hil : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega); exact hil ▸ hnLast
            · have := hnMid i (by omega) (by omega); omega
        dsimp [thm17WitnessDFA] at hv; omega)
    simpa [Fintype.card_fin] using hcard_eq
  rw [hcard] at hlb; exact hlb

/-- **Corollary 18 (`cor:ternary_k3_tight`):** Over the ternary alphabet `Fin 3`, for all
`2 ≤ n₀`, `3 ≤ n₁`, and `2 ≤ n₂`, there exist DFAs `(A₀, A₁, A₂)` of sizes `(n₀, n₁, n₂)` whose
three-fold concatenation achieves exact state complexity `#τ₃(n₀, n₁, n₂)`. -/
theorem cor18_k3_ternary_tight (n : Fin 3 → ℕ) (hn0 : 2 ≤ n 0) (hn1 : 3 ≤ n 1) (hn2 : 2 ≤ n 2) :
    ∃ (A : (i : Fin 3) → RS59DFA (Fin (n i)) (Fin 3)), (∃ (Q₀ : Type) (_ : Fintype Q₀) (D₀ : DFA (Fin 3) Q₀),
        D₀.accepts = kConcat (fun i => rs59Lang (A i)) ∧
        dfaSize D₀ ≤ tauBound (by omega : 2 ≤ 3) n) ∧
      (∀ (Q' : Type) [Fintype Q'] (D : DFA (Fin 3) Q'), D.accepts = kConcat (fun i => rs59Lang (A i)) →
        tauBound (by omega : 2 ≤ 3) n ≤ dfaSize D) := by
  have hnMid : ∀ i : Fin 3, 0 < i.val → i.val + 1 < 3 → 3 ≤ n i := by
    intro i hi0 hi1; have hi_eq : i = 1 := Fin.ext (by omega); exact hi_eq ▸ hn1
  let A := thm17WitnessDFA 3 (by omega) n hn0 hn2 hnMid
  refine ⟨A, ?_, fun Q' _ D hD => thm17_k_witness_exact (by omega) n hn0 hn2 hnMid D hD⟩
  obtain ⟨Q₀, inst₀, D₀, hD₀_acc, hD₀_sz⟩ := thm6_mathlib_dfa_upper_bound (by omega : 2 ≤ 3)
    (fun i => rs59ToMathlibDFA (A i))
    (fun i => by
      rw [Fintype.card_fin]; rcases i with ⟨iv, hiv⟩
      rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2) with rfl | rfl | rfl
      · exact hn0
      · exact le_trans (by omega : 2 ≤ 3) hn1
      · exact hn2)
  exact ⟨Q₀, inst₀, D₀, hD₀_acc, by simpa [Fintype.card_fin] using hD₀_sz⟩

/-! ## Section 2: All-2-State `k`-Letter Witnesses (`Claim 20` & Guarded `Proposition 21`, `4 ≤ k`) -/

/-- Parity-indexed reset letter `rᵢ ∈ {0, 1} ⊆ Fin k` for `prop21WitnessDFA` (`2 ≤ k`). -/
def prop21ResetLetter (k : ℕ) (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  if i.val % 2 = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- The all-2-state `k`-letter witness DFA family `Aᵢ` of Proposition 21 (`2 ≤ k`, reset-first
convention matching Figure 12): `A₀` swaps on `0`; middle `Aᵢ` (`0 < i < k - 1`) resets to `0` on
`rᵢ` and swaps on `i + 1`; `A_{k-1}` resets to `0` on `r_{k-1}` and swaps on `k - 1`. -/
def prop21WitnessDFA (k : ℕ) (hk : 2 ≤ k) (i : Fin k) : RS59DFA (Fin 2) (Fin k) where
  start := 0
  step := fun q a =>
    if i.val = 0 then
      if a.val = 0 then finCycleStep 2 Nat.zero_lt_two q else q
    else if i.val + 1 = k then
      if a = prop21ResetLetter k hk i then 0
      else if a.val + 1 = k then finCycleStep 2 Nat.zero_lt_two q
      else q
    else
      if a = prop21ResetLetter k hk i then 0
      else if a.val = i.val + 1 then finCycleStep 2 Nat.zero_lt_two q
      else q
  accept q := decide (q = 1)
private lemma prop21_accept_iff (k : ℕ) (hk : 2 ≤ k) (i : Fin k) (q : Fin 2) :
    (prop21WitnessDFA k hk i).accept q = true ↔ q = 1 := by
  simp [prop21WitnessDFA]
private lemma prop21_accept_zero (k : ℕ) (hk : 2 ≤ k) (i : Fin k) : (prop21WitnessDFA k hk i).accept 0 = false := by
  simp [prop21WitnessDFA]
private lemma prop21_step_zero_zero (k : ℕ) (hk : 2 ≤ k) (q : Fin 2) :
    (prop21WitnessDFA k hk ⟨0, by omega⟩).step q ⟨0, by omega⟩ = finCycleStep 2 Nat.zero_lt_two q := by
  simp [prop21WitnessDFA]
private lemma prop21_step_zero_ne (k : ℕ) (hk : 2 ≤ k) (a : Fin k) (ha : a.val ≠ 0) (q : Fin 2) :
    (prop21WitnessDFA k hk ⟨0, by omega⟩).step q a = q := by
  simp [prop21WitnessDFA, ha]
private lemma prop21_step_reset (k : ℕ) (hk : 2 ≤ k) (i : Fin k) (hi0 : 0 < i.val) (q : Fin 2) :
    (prop21WitnessDFA k hk i).step q (prop21ResetLetter k hk i) = 0 := by
  have hi0' : i.val ≠ 0 := by omega
  dsimp only [prop21WitnessDFA]; by_cases hil : i.val + 1 = k
  · simp [hi0', hil]
  · simp [hi0', hil]
private lemma prop21_step_mid_swap (k : ℕ) (hk : 4 ≤ k) (i : Fin k) (hi0 : 0 < i.val)
    (hil : i.val + 1 < k) (q : Fin 2) :
    (prop21WitnessDFA k (by omega) i).step q ⟨i.val + 1, hil⟩ = finCycleStep 2 Nat.zero_lt_two q := by
  have hi0' : i.val ≠ 0 := by omega
  have hil' : i.val + 1 ≠ k := by omega
  have hne : (⟨i.val + 1, hil⟩ : Fin k) ≠ prop21ResetLetter k (by omega) i := by
    intro h; have hv := congrArg Fin.val h; dsimp [prop21ResetLetter] at hv; split_ifs at hv; dsimp at hv; omega
  simp [prop21WitnessDFA, hi0', hil', hne]
private lemma prop21_step_last_swap (k : ℕ) (hk : 4 ≤ k) (q : Fin 2) :
    (prop21WitnessDFA k (by omega) ⟨k - 1, by omega⟩).step q ⟨k - 1, by omega⟩ =
    finCycleStep 2 Nat.zero_lt_two q := by
  have hi0' : (⟨k - 1, by omega⟩ : Fin k).val ≠ 0 := by dsimp; omega
  have hil' : (⟨k - 1, by omega⟩ : Fin k).val + 1 = k := by dsimp; omega
  have hne : (⟨k - 1, by omega⟩ : Fin k) ≠ prop21ResetLetter k (by omega) ⟨k - 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp [prop21ResetLetter] at hv; split_ifs at hv <;> (dsimp at hv; omega)
  simp [prop21WitnessDFA, hi0', hil', hne]
private lemma prop21_step_other (k : ℕ) (hk : 2 ≤ k) (i a : Fin k) (q : Fin 2) (h0 : i.val = 0 → a.val ≠ 0)
    (hres : 0 < i.val → a ≠ prop21ResetLetter k hk i) (hmid : 0 < i.val → i.val + 1 < k → a.val ≠ i.val + 1)
    (hlast : i.val + 1 = k → a.val + 1 ≠ k) : (prop21WitnessDFA k hk i).step q a = q := by
  dsimp only [prop21WitnessDFA]; by_cases hi0 : i.val = 0
  · simp [hi0, h0 hi0]
  · have hpos : 0 < i.val := by omega
    by_cases hil : i.val + 1 = k
    · simp [hi0, hil, hres hpos, hlast hil]
    · simp [hi0, hil, hres hpos, hmid hpos (by omega)]

/-- **Counterexample to unguarded `Proposition 21` at `k = 2`:** For `k = 2`, the all-2-state
witness family `prop21WitnessDFA 2` yields the empty language (since `a₁ = r₁` resets `A₁` to `0`),
which is recognized by a `1`-state DFA (`1 < 6 = #τ₂(2, 2)`). -/
theorem prop21_k2_counterexample : ∃ (Q' : Type) (_ : Fintype Q') (D : DFA (Fin 2) Q'),
      D.accepts = kConcat (fun i => rs59Lang (prop21WitnessDFA 2 (by omega) i)) ∧
      dfaSize D ≤ 1 ∧
      dfaSize D < tauBound (by omega : 2 ≤ 2) (fun _ : Fin 2 => 2) := by
  have hempty : kConcat (fun i => rs59Lang (prop21WitnessDFA 2 (by omega) i)) = (∅ : Set (List (Fin 2))) := by
    ext w; change (w ∈ kConcat (fun i => rs59Lang (prop21WitnessDFA 2 (by omega) i))) ↔ False
    simp only [iff_false]; rw [kConcat_iff_exists_tuple]; rintro ⟨ws, hacc, _⟩; have h1 := hacc 1
    have hnever : ∀ u : List (Fin 2), (prop21WitnessDFA 2 (by omega) 1).evalFrom 0 u = 0 := by
      intro u; induction u with
      | nil => rfl
      | cons a u ih =>
        have hstep0 : (prop21WitnessDFA 2 (by omega) 1).step 0 a = 0 := by
          rcases a with ⟨av, hav⟩
          rcases (by omega : av = 0 ∨ av = 1) with rfl | rfl <;> rfl
        simpa [RS59DFA.evalFrom_cons, hstep0] using ih
    have hfalse : (prop21WitnessDFA 2 (by omega) 1).accept
        ((prop21WitnessDFA 2 (by omega) 1).eval (ws 1)) = false := by
      change (prop21WitnessDFA 2 (by omega) 1).accept ((prop21WitnessDFA 2 (by omega) 1).evalFrom 0 (ws 1)) = false
      rw [hnever (ws 1)]; rfl
    rw [mem_rs59Lang] at h1; exact Bool.false_ne_true (hfalse.symm.trans h1)
  let D : DFA (Fin 2) Unit := ⟨fun _ _ => (), (), (∅ : Set Unit)⟩
  have hD_acc : D.accepts = (∅ : Set (List (Fin 2))) := by
    ext w; change (D.eval w ∈ (∅ : Set Unit)) ↔ (w ∈ (∅ : Set (List (Fin 2)))); simp [Set.mem_empty_iff_false]
  refine ⟨Unit, inferInstance, D, hD_acc.trans hempty.symm, by simp [dfaSize], ?_⟩
  rw [tauBound_two]; simp [dfaSize]

/-- Explicit 7-state minimal DFA transition function recognizing the `k = 3` language of
`prop21WitnessDFA 3`, refuting unguarded `Proposition 21` at `k = 3` (`7 < 15 = #τ₃(2, 2, 2)`). -/
def prop21K3MinStep (s : Fin 7) (a : Fin 3) : Fin 7 :=
  match s.val, a.val with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 3
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 4
  | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 5
  | 4, 0 => 3 | 4, 1 => 3 | 4, 2 => 6
  | 5, 0 => 3 | 5, 1 => 5 | 5, 2 => 5
  | _, 0 => 3 | _, 1 => 6 | _, _ => 4

/-- Explicit 7-state minimal `RS59DFA` recognizing `kConcat (prop21WitnessDFA 3)`. -/
def prop21K3MinDFA : RS59DFA (Fin 7) (Fin 3) where
  start := 0
  step := prop21K3MinStep
  accept s := decide (s = 5 ∨ s = 6)
private def prop21K3Quot (T : ConcatTuple (fun _ : Fin 3 => Fin 2)) : Fin 7 := if T 1 = ∅ then 0 else if T 2 = ∅ then
    if (1 : Fin 2) ∈ T 0 then 1 else 2
  else if (1 : Fin 2) ∈ T 2 then
    if (0 : Fin 2) ∈ T 2 then 5 else 6
  else
    if T 0 = {0} ∧ T 1 = {1} ∧ T 2 = {0} then 4 else 3
private def prop21K3ReachPred (T : ConcatTuple (fun _ : Fin 3 => Fin 2)) : Prop :=
  (T 0).card = 1 ∧ (T 0 = ∅ → T 1 = ∅) ∧ (T 1 = ∅ → T 2 = ∅) ∧
    ((1 : Fin 2) ∈ T 0 → (0 : Fin 2) ∈ T 1) ∧ ((1 : Fin 2) ∈ T 1 → (0 : Fin 2) ∈ T 2) ∧
    ¬ (T 0 = {1} ∧ T 1 = {0} ∧ T 2 = {1})
private def prop21K3StepOK (s0 s1 s2 : Finset (Fin 2)) (a : Fin 3) : Bool :=
  let U : ConcatTuple (fun _ : Fin 3 => Fin 2) := fun i =>
    match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2
  let pred : ConcatTuple (fun _ : Fin 3 => Fin 2) → Bool := fun T =>
    decide ((T 0).card = 1) && (decide (T 0 ≠ ∅) || decide (T 1 = ∅)) && (decide (T 1 ≠ ∅) || decide (T 2 = ∅)) &&
      (decide ((1 : Fin 2) ∉ T 0) || decide ((0 : Fin 2) ∈ T 1)) &&
      (decide ((1 : Fin 2) ∉ T 1) || decide ((0 : Fin 2) ∈ T 2)) &&
      !decide (T 0 = {1} ∧ T 1 = {0} ∧ T 2 = {1})
  let V := (concatSubsetDFA (by omega : 0 < 3) (prop21WitnessDFA 3 (by omega))).step U a
  !pred U || (pred V && decide (prop21K3Quot V = prop21K3MinDFA.step (prop21K3Quot U) a))
private lemma prop21_k3_quot_step (T : ConcatTuple (fun _ : Fin 3 => Fin 2)) (hR : prop21K3ReachPred T) (a : Fin 3) :
    prop21K3ReachPred ((concatSubsetDFA (by omega : 0 < 3) (prop21WitnessDFA 3 (by omega))).step T a) ∧
    prop21K3Quot ((concatSubsetDFA (by omega : 0 < 3) (prop21WitnessDFA 3 (by omega))).step T a) =
    prop21K3MinDFA.step (prop21K3Quot T) a := by
  have hall : ∀ (s0 s1 s2 : Finset (Fin 2)) (a : Fin 3), prop21K3StepOK s0 s1 s2 a = true := by decide
  have hU : T = (fun i : Fin 3 => match i with | ⟨0, _⟩ => T 0 | ⟨1, _⟩ => T 1 | ⟨2, _⟩ => T 2) := by
    funext ⟨iv, hiv⟩; rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2) with rfl | rfl | rfl <;> rfl
  have hok := hall (T 0) (T 1) (T 2) a; dsimp only [prop21K3StepOK] at hok; rw [hU]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hok
  rcases hR with ⟨hc, h01, h12, ha0, ha1, hbad⟩
  have hnot_pre : ¬ ((((((T 0).card = 1 ∧ (T 0 ≠ ∅ ∨ T 1 = ∅)) ∧ (T 1 ≠ ∅ ∨ T 2 = ∅)) ∧
      ((1 : Fin 2) ∉ T 0 ∨ (0 : Fin 2) ∈ T 1)) ∧ ((1 : Fin 2) ∉ T 1 ∨ (0 : Fin 2) ∈ T 2)) ∧
      ¬ (T 0 = {1} ∧ T 1 = {0} ∧ T 2 = {1})) → False := by
    intro hf; apply hf; refine ⟨⟨⟨⟨⟨hc, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hbad⟩
    · by_cases h : T 0 = ∅; exact Or.inr (h01 h); exact Or.inl h
    · by_cases h : T 1 = ∅; exact Or.inr (h12 h); exact Or.inl h
    · by_cases h : (1 : Fin 2) ∈ T 0; exact Or.inr (ha0 h); exact Or.inl h
    · by_cases h : (1 : Fin 2) ∈ T 1; exact Or.inr (ha1 h); exact Or.inl h
  rcases hok with hfalse | ⟨⟨⟨⟨⟨⟨hc', h01'⟩, h12'⟩, ha0'⟩, ha1'⟩, hbad'⟩, hq'⟩
  · exfalso; exact hnot_pre (by
      intro hp; simp only [Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq] at hfalse
      rcases hp with ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩
      rcases hfalse with ((((h | h) | h) | h) | h) | h
      · exact h c1
      · rcases c2 with h2 | h2; exact h.1 h2; exact h.2 h2
      · rcases c3 with h3 | h3; exact h.1 h3; exact h.2 h3
      · rcases c4 with h4 | h4; exact h.1 h4; exact h.2 h4
      · rcases c5 with h5 | h5; exact h.1 h5; exact h.2 h5
      · exact c6 h)
  · exact ⟨⟨hc', fun h => h01'.resolve_left (not_not.mpr h), fun h => h12'.resolve_left (not_not.mpr h),
      fun h => ha0'.resolve_left (not_not.mpr h),
      fun h => ha1'.resolve_left (not_not.mpr h), hbad'⟩, hq'⟩

/-- **Counterexample to unguarded `Proposition 21` at `k = 3`:** For `k = 3`, the all-2-state
witness family `prop21WitnessDFA 3` has a `7`-state recognizing DFA, strictly below
`#τ₃(2, 2, 2) = 15` (`7 < 15`). -/
theorem prop21_k3_counterexample : ∃ (Q' : Type) (_ : Fintype Q') (D : DFA (Fin 3) Q'),
      D.accepts = kConcat (fun i => rs59Lang (prop21WitnessDFA 3 (by omega) i)) ∧
      dfaSize D ≤ 7 ∧
      dfaSize D < tauBound (by omega : 2 ≤ 3) (fun _ : Fin 3 => 2) := by
  let C := concatSubsetDFA (by omega : 0 < 3) (prop21WitnessDFA 3 (by omega))
  have hsim : ∀ w : List (Fin 3), prop21K3ReachPred (C.eval w) ∧ prop21K3Quot (C.eval w) = prop21K3MinDFA.eval w := by
    intro w; induction w using List.reverseRecOn with
    | nil =>
      refine ⟨?_, ?_⟩
      · change prop21K3ReachPred (concatInitTuple (by omega : 0 < 3) (prop21WitnessDFA 3 (by omega)))
        unfold prop21K3ReachPred; decide
      · change prop21K3Quot (concatInitTuple (by omega : 0 < 3) (prop21WitnessDFA 3 (by omega))) = 0; decide
    | append_singleton w a ih =>
      rw [rs59_eval_append_single, rs59_eval_append_single]
      obtain ⟨hR', hQ'⟩ := prop21_k3_quot_step (C.eval w) ih.1 a; exact ⟨hR', hQ'.trans (by rw [ih.2])⟩
  have hacc : ∀ T : ConcatTuple (fun _ : Fin 3 => Fin 2),
      prop21K3ReachPred T → C.accept T = prop21K3MinDFA.accept (prop21K3Quot T) := by
    intro T hR; have hdec : ∀ (s0 s1 s2 : Finset (Fin 2)),
        let U : ConcatTuple (fun _ : Fin 3 => Fin 2) := fun i =>
          match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2
        (s0.card = 1 ∧ (s1 = ∅ → s2 = ∅)) →
        (concatSubsetDFA (by omega : 0 < 3) (prop21WitnessDFA 3 (by omega))).accept U =
          prop21K3MinDFA.accept (prop21K3Quot U) := by decide
    have hU : T = (fun i : Fin 3 => match i with | ⟨0, _⟩ => T 0 | ⟨1, _⟩ => T 1 | ⟨2, _⟩ => T 2) := by
      funext ⟨iv, hiv⟩; rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2) with rfl | rfl | rfl <;> rfl
    rw [hU]; exact hdec (T 0) (T 1) (T 2) ⟨hR.1, hR.2.2.1⟩
  refine ⟨Fin 7, inferInstance, rs59ToMathlibDFA prop21K3MinDFA, ?_, by simp [dfaSize], ?_⟩
  · ext w; rw [rs59ToMathlibDFA_accepts, ← concatSubsetDFA_accepts (by omega : 0 < 3)]
    change (prop21K3MinDFA.accept (prop21K3MinDFA.eval w) = true) ↔ (C.accept (C.eval w) = true)
    rw [← (hsim w).2, hacc (C.eval w) (hsim w).1]
  · rw [tauBound_three]; simp [dfaSize]

/-- **Counterexample to `Claim 20 (c1)` at `k = 4`:** Starting from `({0}, {0}, {0}, {0})`, every
word in the submonoid `{[0, 0], [2], [3]}*` preserves the invariant
`0 ∈ T 3 ∧ (1 ∈ T 2 → 1 ∈ T 3)`, so the valid all-nonempty tuple `({0}, {0}, {1}, {0})` is
unreachable in `{[0, 0], [2], [3]}*`. -/
theorem claim20_c1_k4_counterexample :
    let C := concatSubsetDFA (by omega : 0 < 4) (prop21WitnessDFA 4 (by omega))
    let T0 : ConcatTuple (fun _ : Fin 4 => Fin 2) := fun _ => {0}
    let Ttarget : ConcatTuple (fun _ : Fin 4 => Fin 2) := fun i =>
      match i with | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {0} | ⟨2, _⟩ => {1} | ⟨3, _⟩ => {0}
    IsValidTuple (by omega : 0 < 4) (prop21WitnessDFA 4 (by omega)) Ttarget ∧
    ∀ ws : List (List (Fin 4)), (∀ b ∈ ws, b = [0, 0] ∨ b = [2] ∨ b = [3]) → C.evalFrom T0 ws.flatten ≠ Ttarget := by
  dsimp only; let C := concatSubsetDFA (by omega : 0 < 4) (prop21WitnessDFA 4 (by omega))
  let T0 : ConcatTuple (fun _ : Fin 4 => Fin 2) := fun _ => {0}
  let Ttarget : ConcatTuple (fun _ : Fin 4 => Fin 2) := fun i =>
    match i with | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {0} | ⟨2, _⟩ => {1} | ⟨3, _⟩ => {0}
  have hV_target : IsValidTuple (by omega : 0 < 4) (prop21WitnessDFA 4 (by omega)) Ttarget := by
    refine ⟨by decide, fun {i} hi => ?_, fun {i} hi => ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [Ttarget]
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [Ttarget, prop21WitnessDFA]
  have hinv_step : ∀ (T : ConcatTuple (fun _ : Fin 4 => Fin 2)) (b : List (Fin 4)), (b = [0, 0] ∨ b = [2] ∨ b = [3]) →
      (T 0 = {0} ∧ (T 2).Nonempty ∧ (0 : Fin 2) ∈ T 3 ∧ ((1 : Fin 2) ∈ T 2 → (1 : Fin 2) ∈ T 3)) →
      ((C.evalFrom T b) 0 = {0} ∧ ((C.evalFrom T b) 2).Nonempty ∧ (0 : Fin 2) ∈ (C.evalFrom T b) 3 ∧
        ((1 : Fin 2) ∈ (C.evalFrom T b) 2 → (1 : Fin 2) ∈ (C.evalFrom T b) 3)) := by
    intro T b hb; have hdec : ∀ (s0 s1 s2 s3 : Finset (Fin 2)),
        let U : ConcatTuple (fun _ : Fin 4 => Fin 2) := fun i =>
          match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2 | ⟨3, _⟩ => s3
        (s0 = {0} ∧ s2.Nonempty ∧ (0 : Fin 2) ∈ s3 ∧ ((1 : Fin 2) ∈ s2 → (1 : Fin 2) ∈ s3)) →
        let C4 := concatSubsetDFA (by omega : 0 < 4) (prop21WitnessDFA 4 (by omega))
        ((C4.evalFrom U [0, 0]) 0 = {0} ∧ ((C4.evalFrom U [0, 0]) 2).Nonempty ∧
          (0 : Fin 2) ∈ (C4.evalFrom U [0, 0]) 3 ∧
          ((1 : Fin 2) ∈ (C4.evalFrom U [0, 0]) 2 → (1 : Fin 2) ∈ (C4.evalFrom U [0, 0]) 3)) ∧
        ((C4.evalFrom U [2]) 0 = {0} ∧ ((C4.evalFrom U [2]) 2).Nonempty ∧ (0 : Fin 2) ∈ (C4.evalFrom U [2]) 3 ∧
          ((1 : Fin 2) ∈ (C4.evalFrom U [2]) 2 → (1 : Fin 2) ∈ (C4.evalFrom U [2]) 3)) ∧
        ((C4.evalFrom U [3]) 0 = {0} ∧ ((C4.evalFrom U [3]) 2).Nonempty ∧ (0 : Fin 2) ∈ (C4.evalFrom U [3]) 3 ∧
          ((1 : Fin 2) ∈ (C4.evalFrom U [3]) 2 → (1 : Fin 2) ∈ (C4.evalFrom U [3]) 3)) := by
      dsimp only; decide
    have hU : T = (fun i : Fin 4 =>
        match i with | ⟨0, _⟩ => T 0 | ⟨1, _⟩ => T 1 | ⟨2, _⟩ => T 2 | ⟨3, _⟩ => T 3) := by
      funext ⟨iv, hiv⟩; rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [hU]; intro hinv; have hall := hdec (T 0) (T 1) (T 2) (T 3) hinv; rcases hb with rfl | rfl | rfl
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  refine ⟨hV_target, fun ws hws => ?_⟩
  have hinv_all : (C.evalFrom T0 ws.flatten) 0 = {0} ∧ ((C.evalFrom T0 ws.flatten) 2).Nonempty ∧
      (0 : Fin 2) ∈ (C.evalFrom T0 ws.flatten) 3 ∧
      ((1 : Fin 2) ∈ (C.evalFrom T0 ws.flatten) 2 → (1 : Fin 2) ∈ (C.evalFrom T0 ws.flatten) 3) := by
    induction ws using List.reverseRecOn with
    | nil =>
      change T0 0 = {0} ∧ (T0 2).Nonempty ∧ (0 : Fin 2) ∈ T0 3 ∧ ((1 : Fin 2) ∈ T0 2 → (1 : Fin 2) ∈ T0 3); decide
    | append_singleton ws b ih =>
      rw [List.flatten_append, List.flatten_singleton, RS59DFA.evalFrom_append]
      exact hinv_step _ b (hws b (by simp)) (ih (fun c hc => hws c (by simp [hc])))
  intro heq; rw [heq] at hinv_all
  have hbad : (1 : Fin 2) ∈ Ttarget 3 := hinv_all.2.2.2 (by decide); exact absurd hbad (by decide)

/-! ### Guarded `Proposition 21` (`4 ≤ k`): Reachability and Distinguishability -/
private abbrev P21T (k : ℕ) := ConcatTuple (fun _ : Fin k => Fin 2)
private abbrev P21V {k : ℕ} (hk : 4 ≤ k) := IsValidTuple (by omega : 0 < k) (prop21WitnessDFA k (by omega))
private lemma prop21_concatStep_zero {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (a : Fin k) :
    (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).step T a ⟨0, by omega⟩ =
    (T ⟨0, by omega⟩).image (fun q => (prop21WitnessDFA k (by omega) ⟨0, by omega⟩).step q a) := by
  rw [concatSubsetDFA_step_apply, epsPropagate_apply_zero]
private lemma prop21_concatStep_succ {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (a : Fin k) {m : ℕ} (hm : m + 1 < k) :
    (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).step T a ⟨m + 1, hm⟩ =
    if (1 : Fin 2) ∈ (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).step
    T a ⟨m, Nat.lt_of_succ_lt hm⟩ then
    insert (0 : Fin 2) ((T ⟨m + 1, hm⟩).image (fun q => (prop21WitnessDFA k (by omega) ⟨m + 1, hm⟩).step q a)) else
    (T ⟨m + 1, hm⟩).image (fun q => (prop21WitnessDFA k (by omega) ⟨m + 1, hm⟩).step q a) := by
  change concatStepTuple (prop21WitnessDFA k (by omega)) T a ⟨m + 1, hm⟩ = _; rw [concatStepTuple_succ_apply]
  have hiff : (∃ q ∈ concatStepTuple (prop21WitnessDFA k (by omega)) T a ⟨m, Nat.lt_of_succ_lt hm⟩,
      (prop21WitnessDFA k (by omega) ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true) ↔
      (1 : Fin 2) ∈ (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).step
        T a ⟨m, Nat.lt_of_succ_lt hm⟩ := by
    constructor
    · rintro ⟨q, hq, ha⟩; rw [prop21_accept_iff] at ha; exact ha ▸ hq
    · intro h1; exact ⟨1, h1, rfl⟩
  simp only [hiff]; rfl
private lemma prop21_concatStep_of_pos {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (a : Fin k) {j : Fin k} (hj : 0 < j.val) :
    (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).step T a j =
    if (1 : Fin 2) ∈ (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).step
    T a ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ then
    insert (0 : Fin 2) ((T j).image (fun q => (prop21WitnessDFA k (by omega) j).step q a)) else
    (T j).image (fun q => (prop21WitnessDFA k (by omega) j).step q a) := by
  rcases j with ⟨jv, hjv⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj); exact prop21_concatStep_succ hk T a hjv
private lemma prop21_fin2_swap_image (S : Finset (Fin 2)) : S.image (finCycleStep 2 Nat.zero_lt_two) =
    (if (0 : Fin 2) ∈ S then {(1 : Fin 2)} else ∅) ∪ (if (1 : Fin 2) ∈ S then {(0 : Fin 2)} else ∅) := by
  have hdec : ∀ S : Finset (Fin 2), S.image (finCycleStep 2 Nat.zero_lt_two) =
        (if (0 : Fin 2) ∈ S then {(1 : Fin 2)} else ∅) ∪
        (if (1 : Fin 2) ∈ S then {(0 : Fin 2)} else ∅) := by decide
  exact hdec S
private lemma prop21_mem_swap_iff (S : Finset (Fin 2)) :
    ((1 : Fin 2) ∈ S.image (finCycleStep 2 Nat.zero_lt_two) ↔ (0 : Fin 2) ∈ S) ∧
    ((0 : Fin 2) ∈ S.image (finCycleStep 2 Nat.zero_lt_two) ↔ (1 : Fin 2) ∈ S) := by
  have hdec : ∀ S : Finset (Fin 2), ((1 : Fin 2) ∈ S.image (finCycleStep 2 Nat.zero_lt_two) ↔ (0 : Fin 2) ∈ S) ∧
      ((0 : Fin 2) ∈ S.image (finCycleStep 2 Nat.zero_lt_two) ↔ (1 : Fin 2) ∈ S) := by decide
  exact hdec S
private lemma prop21_image_zero_eq (S : Finset (Fin 2)) :
    S.image (fun _ : Fin 2 => (0 : Fin 2)) = if S.Nonempty then {(0 : Fin 2)} else ∅ := by
  have hdec : ∀ S : Finset (Fin 2),
      S.image (fun _ : Fin 2 => (0 : Fin 2)) = if S.Nonempty then {(0 : Fin 2)} else ∅ := by decide
  exact hdec S
@[simp] private lemma prop21_cycle_zero : finCycleStep 2 Nat.zero_lt_two 0 = 1 := by decide
@[simp] private lemma prop21_cycle_one : finCycleStep 2 Nat.zero_lt_two 1 = 0 := by decide
@[simp] private lemma prop21_swap_zero :
    ({(0 : Fin 2)} : Finset (Fin 2)).image (finCycleStep 2 Nat.zero_lt_two) = {1} := by decide
@[simp] private lemma prop21_swap_one :
    ({(1 : Fin 2)} : Finset (Fin 2)).image (finCycleStep 2 Nat.zero_lt_two) = {0} := by decide
@[simp] private lemma prop21_swap_both :
    ({(0 : Fin 2), 1} : Finset (Fin 2)).image (finCycleStep 2 Nat.zero_lt_two) = {0, 1} := by decide
@[simp] private lemma prop21_swap_empty : (∅ : Finset (Fin 2)).image (finCycleStep 2 Nat.zero_lt_two) = ∅ := rfl
@[simp] private lemma prop21_one_not_mem_zero : (1 : Fin 2) ∉ ({(0 : Fin 2)} : Finset (Fin 2)) := by decide
@[simp] private lemma prop21_zero_not_mem_one : (0 : Fin 2) ∉ ({(1 : Fin 2)} : Finset (Fin 2)) := by decide
@[simp] private lemma prop21_one_mem_both : (1 : Fin 2) ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)) := by decide
@[simp] private lemma prop21_insert_1_0 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by decide
@[simp] private lemma prop21_insert_0_01 : insert (0 : Fin 2) ({0, 1} : Finset (Fin 2)) = {0, 1} := by decide
@[simp] private lemma prop21_insert_zero_one :
    insert (0 : Fin 2) ({(1 : Fin 2)} : Finset (Fin 2)) = {0, 1} := by decide
@[simp] private lemma prop21_insert_zero_both :
    insert (0 : Fin 2) ({(0 : Fin 2), 1} : Finset (Fin 2)) = {0, 1} := by decide
@[simp] private lemma prop21_insert_zero_zero : insert (0 : Fin 2) ({(0 : Fin 2)} : Finset (Fin 2)) = {0} := by decide
@[simp] private lemma prop21_zero_mem_both : (0 : Fin 2) ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)) := by decide
@[simp] private lemma prop21_zero_ne_one_fin2 : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {1} := by decide
@[simp] private lemma prop21_one_ne_zero_fin2 : ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {0} := by decide
@[simp] private lemma prop21_both_ne_zero_fin2 : ({(0 : Fin 2), 1} : Finset (Fin 2)) ≠ {0} := by decide
@[simp] private lemma prop21_both_ne_one_fin2 : ({(0 : Fin 2), 1} : Finset (Fin 2)) ≠ {1} := by decide
@[simp] private lemma prop21_one_ne_both_fin2 : ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {0, 1} := by decide
@[simp] private lemma prop21_empty_ne_both_fin2 : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
@[simp] private lemma prop21_zero_ne_both_fin2 : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {0, 1} := by decide
private lemma prop21_step_letter_gt1 {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (hV : P21V hk T)
    (a : Fin k) (ha2 : 2 ≤ a.val) (hal : a.val + 1 < k) :
    let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))
    let m : Fin k := ⟨a.val - 1, by omega⟩
    (∀ j : Fin k, j.val < m.val → (D.step T a) j = T j) ∧
    (D.step T a) m = (if (1 : Fin 2) ∈ T ⟨m.val - 1, by omega⟩ then
        insert (0 : Fin 2) ((T m).image (finCycleStep 2 Nat.zero_lt_two))
      else (T m).image (finCycleStep 2 Nat.zero_lt_two)) ∧
    (D.step T a) a = (if (1 : Fin 2) ∈ (D.step T a) m then insert (0 : Fin 2) (T a) else T a) ∧
    (∀ j : Fin k, a.val < j.val → (D.step T a) j = T j) := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let m : Fin k := ⟨a.val - 1, by omega⟩
  have hid : ∀ j : Fin k, j ≠ m → ∀ q : Fin 2, (prop21WitnessDFA k (by omega) j).step q a = q := by
    intro j hj q; refine prop21_step_other k (by omega) j a q (by intro _; omega) ?_ ?_ ?_
    · intro _ h
      have hv := congrArg Fin.val h; dsimp [prop21ResetLetter] at hv; split_ifs at hv <;> (dsimp at hv; omega)
    · intro _ _ heq; apply hj; ext; dsimp [m]; omega
    · intro _; omega
  have hlt_nat : ∀ jv : ℕ, (hjv : jv < k) → jv < m.val → (D.step T a) ⟨jv, hjv⟩ = T ⟨jv, hjv⟩ := by
    intro jv hjv hlt; induction jv with
    | zero =>
      rw [prop21_concatStep_zero hk]; have hfn : (fun q => (prop21WitnessDFA k (by omega) ⟨0, hjv⟩).step q a) = id :=
        funext (hid ⟨0, hjv⟩ (fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega))
      rw [hfn, Finset.image_id]
    | succ s ihs =>
      have hs_lt : s < k := Nat.lt_of_succ_lt hjv; rw [prop21_concatStep_succ hk, ihs hs_lt (by omega)]
      have hfn : (fun q => (prop21WitnessDFA k (by omega) ⟨s + 1, hjv⟩).step q a) = id :=
        funext (hid ⟨s + 1, hjv⟩ (fun h => by have := congrArg Fin.val h; dsimp [m] at this hlt; omega))
      rw [hfn, Finset.image_id]; split_ifs with h1
      · exact Finset.insert_eq_of_mem (hV.accept_next hjv ⟨1, h1, rfl⟩)
      · rfl
  have hm_eq : (D.step T a) m = (if (1 : Fin 2) ∈ T ⟨m.val - 1, by omega⟩ then
        insert (0 : Fin 2) ((T m).image (finCycleStep 2 Nat.zero_lt_two))
      else (T m).image (finCycleStep 2 Nat.zero_lt_two)) := by
    rw [prop21_concatStep_of_pos hk T a (by dsimp [m]; omega)]
    have hprev := hlt_nat (m.val - 1) (by dsimp [m]; omega) (by dsimp [m]; omega)
    have hfn : (fun q => (prop21WitnessDFA k (by omega) m).step q a) = finCycleStep 2 Nat.zero_lt_two := by
      funext q; have ha_eq : a = ⟨m.val + 1, by dsimp [m]; omega⟩ := Fin.ext (by dsimp [m]; omega)
      rw [ha_eq]; exact prop21_step_mid_swap k hk m (by dsimp [m]; omega) (by dsimp [m]; omega) q
    rw [hprev, hfn]
  have ha_eq : (D.step T a) a = (if (1 : Fin 2) ∈ (D.step T a) m then insert (0 : Fin 2) (T a) else T a) := by
    rw [prop21_concatStep_of_pos hk T a (by omega)]
    have hfn : (fun q => (prop21WitnessDFA k (by omega) a).step q a) = id :=
      funext (hid a (fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega))
    rw [hfn, Finset.image_id]
  have hgt_nat : ∀ d : ℕ, (hd : a.val + 1 + d < k) → (D.step T a) ⟨a.val + 1 + d, hd⟩ = T ⟨a.val + 1 + d, hd⟩ := by
    intro d; induction d with
    | zero =>
      intro hd; rw [prop21_concatStep_succ hk]
      have hfn : (fun q => (prop21WitnessDFA k (by omega) ⟨a.val + 1, hd⟩).step q a) = id :=
        funext (hid ⟨a.val + 1, hd⟩ (fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega))
      rw [hfn, Finset.image_id]; have ha_1 : ((1 : Fin 2) ∈ (D.step T a) ⟨a.val, Nat.lt_of_succ_lt hd⟩) ↔
          ((1 : Fin 2) ∈ T ⟨a.val, Nat.lt_of_succ_lt hd⟩) := by
        have hidx : (⟨a.val, Nat.lt_of_succ_lt hd⟩ : Fin k) = a := Fin.ext rfl; rw [hidx, ha_eq]; split_ifs
        · simp [Finset.mem_insert]
        · rfl
      split_ifs with h1
      · exact Finset.insert_eq_of_mem (hV.accept_next hd ⟨1, ha_1.mp h1, rfl⟩)
      · rfl
    | succ d ihd =>
      intro hd; change (D.step T a) ⟨(a.val + 1 + d) + 1, hd⟩ = T ⟨(a.val + 1 + d) + 1, hd⟩
      rw [prop21_concatStep_succ hk, ihd (Nat.lt_of_succ_lt hd)]
      have hfn : (fun q => (prop21WitnessDFA k (by omega) ⟨a.val + 1 + d + 1, hd⟩).step q a) = id :=
        funext (hid ⟨a.val + 1 + d + 1, hd⟩ (fun h => by
          have := congrArg Fin.val h; dsimp [m] at this; omega))
      rw [hfn, Finset.image_id]; split_ifs with h1
      · exact Finset.insert_eq_of_mem (hV.accept_next hd ⟨1, h1, rfl⟩)
      · rfl
  refine ⟨fun j hj => by rcases j with ⟨jv, hjv⟩; exact hlt_nat jv hjv hj, hm_eq, ha_eq, ?_⟩
  intro ⟨jv, hjv⟩ hgt; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a.val + 1 ≤ jv by dsimp at hgt; omega)
  have heq : (⟨jv, hjv⟩ : Fin k) = ⟨a.val + 1 + d, by omega⟩ := Fin.ext hd; rw [heq]; exact hgt_nat d (by omega)
private lemma prop21_step_letter_last {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (hV : P21V hk T) :
    let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let a : Fin k := ⟨k - 1, by omega⟩
    let k2 : Fin k := ⟨k - 2, by omega⟩
    let k3 : Fin k := ⟨k - 3, by omega⟩
    (∀ j : Fin k, j.val < k - 2 → (D.step T a) j = T j) ∧
    (D.step T a) k2 = (if (1 : Fin 2) ∈ T k3 then
        insert (0 : Fin 2) ((T k2).image (finCycleStep 2 Nat.zero_lt_two))
      else (T k2).image (finCycleStep 2 Nat.zero_lt_two)) ∧
    (D.step T a) a = (if (1 : Fin 2) ∈ (D.step T a) k2 then
        insert (0 : Fin 2) ((T a).image (finCycleStep 2 Nat.zero_lt_two))
      else (T a).image (finCycleStep 2 Nat.zero_lt_two)) := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let a : Fin k := ⟨k - 1, by omega⟩
  let k2 : Fin k := ⟨k - 2, by omega⟩
  let k3 : Fin k := ⟨k - 3, by omega⟩
  have hid : ∀ j : Fin k, j.val < k - 2 → ∀ q : Fin 2, (prop21WitnessDFA k (by omega) j).step q a = q := by
    intro j hj q; refine prop21_step_other k (by omega) j a q (by intro _; dsimp [a]; omega) ?_ ?_ ?_
    · intro _ h
      have hv := congrArg Fin.val h; dsimp [prop21ResetLetter, a] at hv; split_ifs at hv <;> (dsimp at hv; omega)
    · intro _ _; dsimp [a]; omega
    · intro _; omega
  have hlt_nat : ∀ jv : ℕ, (hjv : jv < k) → jv < k - 2 → (D.step T a) ⟨jv, hjv⟩ = T ⟨jv, hjv⟩ := by
    intro jv hjv hlt; induction jv with
    | zero =>
      rw [prop21_concatStep_zero hk]; have hfn : (fun q => (prop21WitnessDFA k (by omega) ⟨0, hjv⟩).step q a) = id :=
        funext (hid ⟨0, hjv⟩ (by dsimp; omega))
      rw [hfn, Finset.image_id]
    | succ s ihs =>
      have hs_lt : s < k := Nat.lt_of_succ_lt hjv; rw [prop21_concatStep_succ hk, ihs hs_lt (by omega)]
      have hfn : (fun q => (prop21WitnessDFA k (by omega) ⟨s + 1, hjv⟩).step q a) = id :=
        funext (hid ⟨s + 1, hjv⟩ (by dsimp; omega))
      rw [hfn, Finset.image_id]; split_ifs with h1
      · exact Finset.insert_eq_of_mem (hV.accept_next hjv ⟨1, h1, rfl⟩)
      · rfl
  have hk2_eq : (D.step T a) k2 = (if (1 : Fin 2) ∈ T k3 then
        insert (0 : Fin 2) ((T k2).image (finCycleStep 2 Nat.zero_lt_two))
      else (T k2).image (finCycleStep 2 Nat.zero_lt_two)) := by
    rw [prop21_concatStep_of_pos hk T a (by dsimp [k2]; omega)]; have hprev := hlt_nat (k - 3) (by omega) (by omega)
    have hidx : (⟨k2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k2.isLt⟩ : Fin k) = k3 :=
      Fin.ext (by dsimp [k2, k3]; omega)
    have hfn : (fun q => (prop21WitnessDFA k (by omega) k2).step q a) = finCycleStep 2 Nat.zero_lt_two := by
      funext q; have ha_eq : a = ⟨k2.val + 1, by dsimp [k2]; omega⟩ := Fin.ext (by dsimp [a, k2]; omega)
      rw [ha_eq]; exact prop21_step_mid_swap k hk k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega) q
    rw [hidx, hprev, hfn]
  have ha_eq : (D.step T a) a = (if (1 : Fin 2) ∈ (D.step T a) k2 then
        insert (0 : Fin 2) ((T a).image (finCycleStep 2 Nat.zero_lt_two))
      else (T a).image (finCycleStep 2 Nat.zero_lt_two)) := by
    rw [prop21_concatStep_of_pos hk T a (by dsimp [a]; omega)]
    have hidx : (⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ : Fin k) = k2 :=
      Fin.ext (by dsimp [a, k2]; omega)
    have hfn : (fun q => (prop21WitnessDFA k (by omega) a).step q a) = finCycleStep 2 Nat.zero_lt_two := by
      funext q; exact prop21_step_last_swap k hk q
    rw [hidx, hfn]
  exact ⟨fun j hj => by rcases j with ⟨jv, hjv⟩; exact hlt_nat jv hjv hj, hk2_eq, ha_eq⟩
private lemma prop21_step_letter_1 {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (_hV : P21V hk T) :
    let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let a1 : Fin k := ⟨1, by omega⟩
    (D.step T a1) ⟨0, by omega⟩ = T ⟨0, by omega⟩ ∧
    (∀ j : Fin k, 0 < j.val → j.val % 2 = 1 →
      (D.step T a1) j = if (T j).Nonempty ∨ (1 : Fin 2) ∈ T ⟨j.val - 1, by omega⟩ then {0} else ∅) ∧
    (∀ j : Fin k, 0 < j.val → j.val % 2 = 0 → (D.step T a1) j = T j) := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let a1 : Fin k := ⟨1, by omega⟩
  have h0 : (D.step T a1) ⟨0, by omega⟩ = T ⟨0, by omega⟩ := by
    rw [prop21_concatStep_zero hk]
    have hfn : (fun q => (prop21WitnessDFA k (by omega) ⟨0, by omega⟩).step q a1) = id :=
      funext (prop21_step_zero_ne k (by omega) a1 (by dsimp [a1]; omega))
    rw [hfn, Finset.image_id]
  have hall : ∀ jv : ℕ, (hjv : jv < k) → 0 < jv → if jv % 2 = 1 then
        (D.step T a1) ⟨jv, hjv⟩ = if (T ⟨jv, hjv⟩).Nonempty ∨ (1 : Fin 2) ∈ T ⟨jv - 1, by omega⟩ then {0} else ∅
      else
        (D.step T a1) ⟨jv, hjv⟩ = T ⟨jv, hjv⟩ := by
    intro jv hjv hpos; induction jv with
    | zero => omega
    | succ s ihs =>
      by_cases hodd : (s + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte]; rw [prop21_concatStep_succ hk]
        have hres : (fun q => (prop21WitnessDFA k (by omega) ⟨s + 1, hjv⟩).step q a1) = (fun _ => (0 : Fin 2)) := by
          funext q
          have ha_eq : a1 = prop21ResetLetter k (by omega) ⟨s + 1, hjv⟩ := by simp [a1, prop21ResetLetter, hodd]
          rw [ha_eq]; exact prop21_step_reset k (by omega) ⟨s + 1, hjv⟩ (by dsimp; omega) q
        rw [hres, prop21_image_zero_eq]
        have hprev : (D.step T a1) ⟨s, Nat.lt_of_succ_lt hjv⟩ = T ⟨s, Nat.lt_of_succ_lt hjv⟩ := by
          by_cases hs0 : s = 0
          · subst hs0; exact h0
          · have ih := ihs (Nat.lt_of_succ_lt hjv) (by omega); have heven : s % 2 ≠ 1 := by omega
            simp only [heven, ↓reduceIte] at ih; exact ih
        rw [hprev]; by_cases h1 : (1 : Fin 2) ∈ T ⟨s, Nat.lt_of_succ_lt hjv⟩
        · by_cases hne : (T ⟨s + 1, hjv⟩).Nonempty <;> simp [h1, hne]
        · by_cases hne : (T ⟨s + 1, hjv⟩).Nonempty <;> simp [h1, hne]
      · simp only [hodd, ↓reduceIte]; rw [prop21_concatStep_succ hk]
        have hid : (fun q => (prop21WitnessDFA k (by omega) ⟨s + 1, hjv⟩).step q a1) = id := by
          funext q; refine prop21_step_other k (by omega) ⟨s + 1, hjv⟩ a1 q (by intro h; dsimp at h; omega) ?_ ?_ ?_
          · intro _ h; have hv := congrArg Fin.val h; simp [a1, prop21ResetLetter, hodd] at hv
          · intro _ _; dsimp [a1]; omega
          · intro _; dsimp [a1]; omega
        rw [hid, Finset.image_id]; have hsodd : s % 2 = 1 := by omega
        have ih := ihs (Nat.lt_of_succ_lt hjv) (by omega); simp only [hsodd, ↓reduceIte] at ih
        have hno1 : (1 : Fin 2) ∉ (concatSubsetDFA (by omega : 0 < k)
            (prop21WitnessDFA k (by omega))).step T a1 ⟨s, Nat.lt_of_succ_lt hjv⟩ := by
          change (1 : Fin 2) ∉ (D.step T a1) ⟨s, Nat.lt_of_succ_lt hjv⟩; rw [ih]; split_ifs <;> simp
        simp only [hno1, ↓reduceIte]
  refine ⟨h0, ?_, ?_⟩
  · intro ⟨jv, hjv⟩ hpos hodd; have h := hall jv hjv hpos; simpa [hodd] using h
  · intro ⟨jv, hjv⟩ hpos heven; have h := hall jv hjv hpos; have hne : jv % 2 ≠ 1 := by dsimp at heven; omega
    simpa [hne] using h
private lemma prop21_step_letter_0 {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (_hV : P21V hk T) :
    let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let a0 : Fin k := ⟨0, by omega⟩
    (D.step T a0) a0 = (T a0).image (finCycleStep 2 Nat.zero_lt_two) ∧
    (D.step T a0) ⟨1, by omega⟩ = (if (1 : Fin 2) ∈ (D.step T a0) a0 then insert (0 : Fin 2) (T ⟨1, by omega⟩)
       else T ⟨1, by omega⟩) ∧
    (∀ j : Fin k, 0 < j.val → j.val % 2 = 0 →
      (D.step T a0) j = if (T j).Nonempty ∨ (1 : Fin 2) ∈ T ⟨j.val - 1, by omega⟩ then {0} else ∅) ∧
    (∀ j : Fin k, 2 ≤ j.val → j.val % 2 = 1 → (D.step T a0) j = T j) := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let a0 : Fin k := ⟨0, by omega⟩
  have h0 : (D.step T a0) a0 = (T a0).image (finCycleStep 2 Nat.zero_lt_two) := by
    rw [prop21_concatStep_zero hk]
    exact congrArg (Finset.image · (T a0)) (funext (prop21_step_zero_zero k (by omega)))
  have h1 : (D.step T a0) ⟨1, by omega⟩ = (if (1 : Fin 2) ∈ (D.step T a0) a0 then insert (0 : Fin 2) (T ⟨1, by omega⟩)
       else T ⟨1, by omega⟩) := by
    change (D.step T a0) ⟨0 + 1, by omega⟩ = _; rw [prop21_concatStep_succ hk]
    have hid : (fun q => (prop21WitnessDFA k (by omega) ⟨1, by omega⟩).step q a0) = id := by
      funext q; refine prop21_step_other k (by omega) ⟨1, by omega⟩ a0 q (by intro h; dsimp at h; omega) ?_ ?_ ?_
      · intro _ h; have hv := congrArg Fin.val h; simp [a0, prop21ResetLetter] at hv
      · intro _ _; dsimp [a0]; omega
      · intro _; dsimp [a0]; omega
    rw [hid, Finset.image_id]
  have hall : ∀ jv : ℕ, (hjv : jv < k) → 2 ≤ jv → if jv % 2 = 0 then
        (D.step T a0) ⟨jv, hjv⟩ = if (T ⟨jv, hjv⟩).Nonempty ∨ (1 : Fin 2) ∈ T ⟨jv - 1, by omega⟩ then {0} else ∅
      else
        (D.step T a0) ⟨jv, hjv⟩ = T ⟨jv, hjv⟩ := by
    intro jv hjv hge2; induction jv with
    | zero => omega
    | succ s ihs =>
      by_cases heven : (s + 1) % 2 = 0
      · simp only [heven, ↓reduceIte]; rw [prop21_concatStep_succ hk]
        have hres : (fun q => (prop21WitnessDFA k (by omega) ⟨s + 1, hjv⟩).step q a0) = (fun _ => (0 : Fin 2)) := by
          funext q; have ha_eq : a0 = prop21ResetLetter k (by omega) ⟨s + 1, hjv⟩ := by
            have hne1 : (s + 1) % 2 ≠ 1 := by omega
            simp [a0, prop21ResetLetter, hne1]
          rw [ha_eq]; exact prop21_step_reset k (by omega) ⟨s + 1, hjv⟩ (by dsimp; omega) q
        rw [hres, prop21_image_zero_eq]; have hprev_1 : ((1 : Fin 2) ∈ (D.step T a0) ⟨s, Nat.lt_of_succ_lt hjv⟩) ↔
            ((1 : Fin 2) ∈ T ⟨s, Nat.lt_of_succ_lt hjv⟩) := by
          by_cases hs1 : s = 1
          · subst hs1; rw [h1]; split_ifs <;> simp [Finset.mem_insert]
          · have ih := ihs (Nat.lt_of_succ_lt hjv) (by omega); have hsodd : s % 2 ≠ 0 := by omega
            simp only [hsodd, ↓reduceIte] at ih; rw [ih]
        by_cases h1m : (1 : Fin 2) ∈ T ⟨s, Nat.lt_of_succ_lt hjv⟩
        · have h1m' : (1 : Fin 2) ∈ (concatSubsetDFA (by omega : 0 < k)
              (prop21WitnessDFA k (by omega))).step T a0 ⟨s, Nat.lt_of_succ_lt hjv⟩ :=
            hprev_1.mpr h1m
          by_cases hne : (T ⟨s + 1, hjv⟩).Nonempty <;> simp [h1m, h1m', hne]
        · have h1m' : (1 : Fin 2) ∉ (concatSubsetDFA (by omega : 0 < k)
              (prop21WitnessDFA k (by omega))).step T a0 ⟨s, Nat.lt_of_succ_lt hjv⟩ :=
            fun h => h1m (hprev_1.mp h)
          by_cases hne : (T ⟨s + 1, hjv⟩).Nonempty <;> simp [h1m, h1m', hne]
      · simp only [heven, ↓reduceIte]; rw [prop21_concatStep_succ hk]
        have hid : (fun q => (prop21WitnessDFA k (by omega) ⟨s + 1, hjv⟩).step q a0) = id := by
          funext q; refine prop21_step_other k (by omega) ⟨s + 1, hjv⟩ a0 q (by intro h; dsimp at h; omega) ?_ ?_ ?_
          · intro _ h; have hv := congrArg Fin.val h; have hodd : (s + 1) % 2 = 1 := by omega
            simp [a0, prop21ResetLetter, hodd] at hv
          · intro _ _; dsimp [a0]; omega
          · intro _; dsimp [a0]; omega
        rw [hid, Finset.image_id]; have hseven : s % 2 = 0 := by omega
        have ih := ihs (Nat.lt_of_succ_lt hjv) (by omega); simp only [hseven, ↓reduceIte] at ih
        have hno1 : (1 : Fin 2) ∉ (concatSubsetDFA (by omega : 0 < k)
            (prop21WitnessDFA k (by omega))).step T a0 ⟨s, Nat.lt_of_succ_lt hjv⟩ := by
          change (1 : Fin 2) ∉ (D.step T a0) ⟨s, Nat.lt_of_succ_lt hjv⟩; rw [ih]; split_ifs <;> simp
        simp only [hno1, ↓reduceIte]
  refine ⟨h0, h1, ?_, ?_⟩
  · intro ⟨jv, hjv⟩ hpos heven; have h := hall jv hjv (by dsimp at hpos heven; omega); simpa [heven] using h
  · intro ⟨jv, hjv⟩ hge2 hodd; have h := hall jv hjv hge2; have hne : jv % 2 ≠ 0 := by dsimp at hodd; omega
    simpa [hne] using h
private lemma prop21_reach_prefix_zeros {k : ℕ} (hk : 4 ≤ k) (m : ℕ) (hm : m < k) : ∃ w : List (Fin k),
    (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).eval w =
    fun j : Fin k => if j.val ≤ m then {(0 : Fin 2)} else ∅ := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); induction m with
  | zero =>
    refine ⟨[], ?_⟩
    funext ⟨jv, hjv⟩; cases jv with
    | zero =>
      change (concatInitTuple (by omega : 0 < k) (prop21WitnessDFA k (by omega))) ⟨0, hjv⟩ = _
      rw [concatInitTuple, epsPropagate_apply_zero]; simp [prop21WitnessDFA]
    | succ r =>
      change (concatInitTuple (by omega : 0 < k) (prop21WitnessDFA k (by omega))) ⟨r + 1, hjv⟩ = _
      simp only [show ¬ (r + 1 ≤ 0) by omega, ↓reduceIte]; have hne_rec : ∀ t : ℕ, (ht : t < k) → t ≠ 0 →
          (concatInitTuple (by omega : 0 < k) (prop21WitnessDFA k (by omega))) ⟨t, ht⟩ = ∅ := by
        intro t ht ht0; cases t with
        | zero => exact absurd rfl ht0
        | succ s =>
          induction s with
          | zero =>
            unfold concatInitTuple
            rw [epsPropagate_apply_succ _ _ ht, epsPropagate_apply_zero]
            have h0_eq : (⟨0, Nat.lt_of_succ_lt ht⟩ : Fin k) = ⟨0, by omega⟩ := rfl
            have h1_ne : (⟨0 + 1, ht⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            dsimp only; rw [dite_eq_left_of_eq_true (eq_true h0_eq), dite_eq_right_of_eq_false (eq_false h1_ne)]
            simp [prop21WitnessDFA]
          | succ s ihs =>
            have ih0 := ihs (by omega) (by omega); unfold concatInitTuple at ih0 ⊢
            rw [epsPropagate_apply_succ _ _ ht]; have hne : (⟨s + 1 + 1, ht⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have h0' : epsPropagate (prop21WitnessDFA k (by omega)) _ ⟨s + 1, Nat.lt_of_succ_lt ht⟩ = ∅ := ih0
            dsimp only; rw [h0', dite_eq_right_of_eq_false (eq_false hne)]
            simp only [Finset.notMem_empty, false_and, exists_false, ↓reduceIte]
      exact hne_rec (r + 1) hjv (by omega)
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih (by omega); let Z : P21T k := fun j => if j.val ≤ m then {0} else ∅
    have hVZ : P21V hk Z := by
      change P21V hk (fun j : Fin k => if j.val ≤ m then {(0 : Fin 2)} else ∅); rw [← hw]
      exact concatSubsetDFA_eval_valid (by omega : 0 < k) _ w
    by_cases hm0 : m = 0
    · subst hm0; refine ⟨w ++ [⟨0, by omega⟩, ⟨0, by omega⟩], ?_⟩
      rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw]
      rw [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      obtain ⟨h10, h11, h1e, h1o⟩ := prop21_step_letter_0 hk Z hVZ
      have hV1 := concatStepTuple_valid (by omega : 0 < k) _ hVZ ⟨0, by omega⟩
      obtain ⟨h20, h21, h2e, h2o⟩ := prop21_step_letter_0 hk (D.step Z ⟨0, by omega⟩) hV1
      have h10' : (D.step Z ⟨0, by omega⟩) ⟨0, by omega⟩ = {1} := by rw [h10]; simp [Z]
      have h11' : (D.step Z ⟨0, by omega⟩) ⟨1, by omega⟩ = {0} := by rw [h11, h10']; simp [Z]
      have h1gt : ∀ j : Fin k, 2 ≤ j.val → (D.step Z ⟨0, by omega⟩) j = ∅ := by
        intro j hj; by_cases he : j.val % 2 = 0
        · have hZj : Z j = ∅ := by simp [Z]; omega
          have hZp : Z ⟨j.val - 1, by omega⟩ = ∅ := by simp [Z]; omega
          rw [h1e j (by omega) he, hZj, hZp]; simp
        · rw [h1o j hj (by omega)]; simp [Z]; omega
      funext ⟨jv, hjv⟩; rcases (by omega : jv = 0 ∨ jv = 1 ∨ 2 ≤ jv) with rfl | rfl | hj2
      · rw [h20, h10']; simp
      · have h20' : (D.step (D.step Z ⟨0, by omega⟩) ⟨0, by omega⟩) ⟨0, by omega⟩ = {0} := by
          rw [h20, h10']; simp
        rw [h21, h20', h11']; simp
      · simp only [show ¬ (jv ≤ 1) by omega, ↓reduceIte]; by_cases he : jv % 2 = 0
        · rw [h2e ⟨jv, hjv⟩ (by dsimp; omega) he, h1gt ⟨jv, hjv⟩ hj2]; by_cases hj2' : jv = 2
          · rw [show (⟨jv - 1, by omega⟩ : Fin k) = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega), h11']; simp
          · rw [h1gt ⟨jv - 1, by omega⟩ (by dsimp; omega)]; simp
        · rw [h2o ⟨jv, hjv⟩ hj2 (by dsimp; omega), h1gt ⟨jv, hjv⟩ hj2]
    · by_cases hml : m + 1 < k - 1
      · -- 1 ≤ m and m + 1 < k - 1: [m + 1, m + 1]!
        let a : Fin k := ⟨m + 1, hm⟩; refine ⟨w ++ [a, a], ?_⟩
        rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw,
          RS59DFA.evalFrom_cons, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
        obtain ⟨h1lt, h1m, h1a, h1gt⟩ := prop21_step_letter_gt1 hk Z hVZ a (by dsimp [a]; omega) (by dsimp [a]; omega)
        have hV1 := concatStepTuple_valid (by omega : 0 < k) _ hVZ a
        obtain ⟨h2lt, h2m, h2a, h2gt⟩ := prop21_step_letter_gt1 hk (D.step Z a) hV1 a (by dsimp [a]; omega)
          (by dsimp [a]; omega)
        have hm_eq : (⟨a.val - 1, by omega⟩ : Fin k) = ⟨m, by omega⟩ := Fin.ext (by simp [a])
        have h1m' : (D.step Z a) ⟨m, by omega⟩ = {1} := by
          have hZm : Z ⟨a.val - 1, by omega⟩ = {0} := by rw [hm_eq]; simp [Z]
          have hZp : Z ⟨(⟨a.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ = {0} := by
            simp only [Z, a]; split_ifs with hle; rfl; omega
          rw [← hm_eq, h1m, hZm, hZp]; simp
        have h1a' : (D.step Z a) a = {0} := by rw [h1a, hm_eq, h1m']; simp [Z, a]
        have h2m' : (D.step (D.step Z a) a) ⟨m, by omega⟩ = {0} := by
          rw [← hm_eq, h2m]; have hprev_eq : (⟨(⟨a.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
              ⟨m - 1, by omega⟩ := Fin.ext (by simp [a])
          rw [hprev_eq, h1lt ⟨m - 1, by omega⟩ (by dsimp [a]; omega), hm_eq, h1m']; simp [Z, show m - 1 ≤ m by omega]
        funext ⟨jv, hjv⟩; by_cases hjlt : jv < m
        · simp only [show jv ≤ m + 1 by omega, ↓reduceIte]
          rw [h2lt ⟨jv, hjv⟩ (by dsimp [a]; omega), h1lt ⟨jv, hjv⟩ (by dsimp [a]; omega)]
          simp [Z, show jv ≤ m by omega]
        · by_cases hjm : jv = m
          · rw [show (⟨jv, hjv⟩ : Fin k) = ⟨m, by omega⟩ from Fin.ext hjm]
            simp only [show m ≤ m + 1 by omega, ↓reduceIte]; exact h2m'
          · by_cases hjm1 : jv = m + 1
            · subst hjm1; have ha' : (⟨m + 1, hjv⟩ : Fin k) = a := rfl; rw [ha', h2a, hm_eq, h2m', h1a']; simp [a]
            · simp only [show ¬ (jv ≤ m + 1) by omega, ↓reduceIte]
              rw [h2gt ⟨jv, hjv⟩ (by dsimp [a]; omega), h1gt ⟨jv, hjv⟩ (by dsimp [a]; omega)]
              simp [Z, show ¬ (jv ≤ m) by omega]
      · -- m = k - 2, m + 1 = k - 1: [k - 1] then [1] (if (k - 2) % 2 = 1) or [0, 0] (if (k - 2) % 2 = 0)!
        have hm_eq : m = k - 2 := by omega
        subst hm_eq; let ak : Fin k := ⟨k - 1, by omega⟩
        obtain ⟨h1lt, h1k2, h1k1⟩ := prop21_step_letter_last hk Z hVZ
        have hV1 := concatStepTuple_valid (by omega : 0 < k) _ hVZ ak
        have h1k2' : (D.step Z ak) ⟨k - 2, by omega⟩ = {1} := by rw [h1k2]; simp [Z, show k - 3 ≤ k - 2 by omega]
        have h1k1' : (D.step Z ak) ak = {0} := by rw [h1k1, h1k2']; simp [Z, ak, show ¬ (k - 1 ≤ k - 2) by omega]
        by_cases hodd : (k - 2) % 2 = 1
        · refine ⟨w ++ [ak, ⟨1, by omega⟩], ?_⟩
          rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw,
            RS59DFA.evalFrom_cons, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
          obtain ⟨h20, h2o, h2e⟩ := prop21_step_letter_1 hk (D.step Z ak) hV1; funext ⟨jv, hjv⟩
          simp only [show jv ≤ k - 2 + 1 by omega, ↓reduceIte]; by_cases hj0 : jv = 0
          · subst hj0; rw [h20, h1lt ⟨0, hjv⟩ (by dsimp; omega)]; simp [Z]
          · by_cases hjo : jv % 2 = 1
            · rw [h2o ⟨jv, hjv⟩ (by dsimp; omega) hjo]; by_cases hjk2 : jv = k - 2
              · subst hjk2; rw [h1k2']; simp
              · rw [h1lt ⟨jv, hjv⟩ (by dsimp; omega)]; simp [Z, show jv ≤ k - 2 by omega]
            · rw [h2e ⟨jv, hjv⟩ (by dsimp; omega) (by dsimp; omega)]; by_cases hjk1 : jv = k - 1
              · rw [show (⟨jv, hjv⟩ : Fin k) = ak from Fin.ext hjk1]; exact h1k1'
              · rw [h1lt ⟨jv, hjv⟩ (by dsimp; omega)]; simp [Z, show jv ≤ k - 2 by omega]
        · refine ⟨w ++ [ak, ⟨0, by omega⟩, ⟨0, by omega⟩], ?_⟩
          rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw,
            RS59DFA.evalFrom_cons, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
          let U1 := D.step Z ak; let U2 := D.step U1 ⟨0, by omega⟩
          have hVU2 := concatStepTuple_valid (by omega : 0 < k) _ hV1 ⟨0, by omega⟩
          obtain ⟨h20, h21, h2e, h2o⟩ := prop21_step_letter_0 hk U1 hV1
          obtain ⟨h30, h31, h3e, h3o⟩ := prop21_step_letter_0 hk U2 hVU2; have hU2_0 : U2 ⟨0, by omega⟩ = {1} := by
            dsimp only [U2]; rw [h20]; dsimp only [U1]; rw [h1lt ⟨0, by omega⟩ (by dsimp; omega)]; simp [Z]
          have hU2_1 : U2 ⟨1, by omega⟩ = {0} := by
            dsimp only [U2]; rw [h21]; dsimp only [U2] at hU2_0; rw [hU2_0]
            dsimp only [U1]; rw [h1lt ⟨1, by omega⟩ (by dsimp; omega)]; simp [Z, show 1 ≤ k - 2 by omega]
          have hU2_ge2 : ∀ j : Fin k, 2 ≤ j.val → U2 j = {0} := by
            intro j hj; by_cases hje : j.val % 2 = 0
            · dsimp only [U2]; rw [h2e j (by omega) hje]; dsimp only [U1]; by_cases hjk2 : j.val = k - 2
              · have hne : ((D.step Z ak) j).Nonempty := by
                  rw [show j = ⟨k - 2, by omega⟩ from Fin.ext hjk2, h1k2']; simp
                simp [hne]
              · have hj1 : (D.step Z ak) j = {0} := by
                  rw [h1lt j (by omega)]; simp [Z, show j.val ≤ k - 2 by omega]
                simp [hj1]
            · dsimp only [U2]; rw [h2o j hj (by omega)]; dsimp only [U1]; by_cases hjk1 : j.val = k - 1
              · have heq : j = ak := Fin.ext hjk1; rw [heq]; exact h1k1'
              · rw [h1lt j (by omega)]; simp [Z, show j.val ≤ k - 2 by omega]
          funext ⟨jv, hjv⟩; simp only [show jv ≤ k - 2 + 1 by omega, ↓reduceIte]; by_cases hj0 : jv = 0
          · subst hj0; rw [h30, hU2_0]; simp
          · by_cases hj1 : jv = 1
            · subst hj1; have h30' : (D.step U2 ⟨0, by omega⟩) ⟨0, by omega⟩ = {0} := by rw [h30, hU2_0]; simp
              rw [h31, h30', hU2_1]; simp
            · by_cases hje : jv % 2 = 0
              · rw [h3e ⟨jv, hjv⟩ (by dsimp; omega) hje, hU2_ge2 ⟨jv, hjv⟩ (by dsimp; omega)]; simp
              · rw [h3o ⟨jv, hjv⟩ (by dsimp; omega) (by dsimp; omega), hU2_ge2 ⟨jv, hjv⟩ (by dsimp; omega)]
private lemma prop21_fin2_cases (S : Finset (Fin 2)) (hne : S.Nonempty) : S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  have hdec : ∀ S : Finset (Fin 2), S.Nonempty → S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide
  exact hdec S hne
private lemma prop21_round1_loop {k : ℕ} (hk : 4 ≤ k) (T : P21T k)
    (m bound p1 : ℕ) (hm : m < k) (hbm : bound ≤ m) (hbk : bound ≤ k - 2)
    (hT_ne : ∀ j : Fin k, j.val ≤ m → (T j).Nonempty)
    (u0 uLast : Finset (Fin 2))
    (r : ℕ) (hr2 : 2 ≤ r) (hrb : r ≤ bound)
    (U : P21T k)
    (hVU : P21V hk U)
    (hU0 : U ⟨0, by omega⟩ = u0)
    (hU1 : p1 = 1 → U ⟨1, by omega⟩ = {0, 1})
    (hUlast : U ⟨k - 1, by omega⟩ = uLast)
    (hU_lt : ∀ j : Fin k, 2 ≤ j.val → j.val < r → j.val % 2 = p1 → U j = T j)
    (hU_ge : ∀ j : Fin k, r ≤ j.val → j.val ≤ k - 2 → j.val % 2 = p1 → U j = if j.val ≤ m then {0} else ∅)
    (hU_oth : ∀ j : Fin k, r - 1 ≤ j.val → j.val ≤ k - 2 → j.val % 2 ≠ p1 → U j = if j.val ≤ m then {0} else ∅)
    (hU_ne : ∀ j : Fin k, 1 ≤ j.val → j.val ≤ m → (U j).Nonempty)
    (hU_emp : ∀ j : Fin k, m < j.val → U j = ∅) :
    ∃ w : List (Fin k),
      let W := (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom U w
      W ⟨0, by omega⟩ = u0 ∧
      (p1 = 1 → W ⟨1, by omega⟩ = {0, 1}) ∧
      W ⟨k - 1, by omega⟩ = uLast ∧
      (∀ j : Fin k, 2 ≤ j.val → j.val < bound → j.val % 2 = p1 → W j = T j) ∧
      (∀ j : Fin k, bound ≤ j.val → j.val ≤ k - 2 → j.val % 2 = p1 → W j = if j.val ≤ m then {0} else ∅) ∧
      (∀ j : Fin k, bound - 1 ≤ j.val → j.val ≤ k - 2 → j.val % 2 ≠ p1 → W j = if j.val ≤ m then {0} else ∅) ∧
      (∀ j : Fin k, 1 ≤ j.val → j.val ≤ m → (W j).Nonempty) ∧
      (∀ j : Fin k, m < j.val → W j = ∅) := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))
  induction hd : bound - r generalizing r U with
  | zero =>
    have hreq : r = bound := by omega
    subst hreq; exact ⟨[], hU0, hU1, hUlast, hU_lt, hU_ge, hU_oth, hU_ne, hU_emp⟩
  | succ d ih =>
    have hr_lt : r < bound := by omega
    by_cases hrp : r % 2 = p1
    · have hUr : U ⟨r, by omega⟩ = {0} := by
        simpa [show r ≤ m by omega] using hU_ge ⟨r, by omega⟩ (le_refl r) (by dsimp; omega) hrp
      have hUr_prev : U ⟨r - 1, by omega⟩ = {0} := by
        have hne : (r - 1) % 2 ≠ p1 := by omega
        simpa [show r - 1 ≤ m by omega] using hU_oth ⟨r - 1, by omega⟩ (le_refl _) (by dsimp; omega) hne
      have hUr_next : U ⟨r + 1, by omega⟩ = {0} := by
        have hne : (r + 1) % 2 ≠ p1 := by omega
        by_cases hle : r + 1 ≤ k - 2
        · simpa [show r + 1 ≤ m by omega] using hU_oth ⟨r + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hne
        · exfalso; omega
      have hTr_cases := prop21_fin2_cases (T ⟨r, by omega⟩) (hT_ne ⟨r, by omega⟩ (by dsimp; omega))
      have hstep : ∃ ws : List (Fin k),
          let V := D.evalFrom U ws; V ⟨0, by omega⟩ = u0 ∧
          (p1 = 1 → V ⟨1, by omega⟩ = {0, 1}) ∧
          V ⟨k - 1, by omega⟩ = uLast ∧
          (∀ j : Fin k, 2 ≤ j.val → j.val < r + 1 → j.val % 2 = p1 → V j = T j) ∧
          (∀ j : Fin k, r + 1 ≤ j.val → j.val ≤ k - 2 → j.val % 2 = p1 → V j = if j.val ≤ m then {0} else ∅) ∧
          (∀ j : Fin k, r ≤ j.val → j.val ≤ k - 2 → j.val % 2 ≠ p1 → V j = if j.val ≤ m then {0} else ∅) ∧
          (∀ j : Fin k, 1 ≤ j.val → j.val ≤ m → (V j).Nonempty) ∧
          (∀ j : Fin k, m < j.val → V j = ∅) := by
        rcases hTr_cases with hTr0 | hTr1 | hTr01
        · refine ⟨[], hU0, hU1, hUlast, ?_, fun j hj1 hj2 hp => hU_ge j (by omega) hj2 hp,
            fun j hj1 hj2 hp => hU_oth j (by omega) hj2 hp, hU_ne, hU_emp⟩
          intro j hj2 hjlt hp; simp only [RS59DFA.evalFrom_nil]; by_cases hjr : j.val = r
          · have hjeq : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [hjeq, hUr, hTr0]
          · exact hU_lt j hj2 (by omega) hp
        · let a : Fin k := ⟨r + 1, by omega⟩
          refine ⟨[a], ?_⟩
          dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
          obtain ⟨hlt, hm_eq, ha_eq, hgt⟩ := prop21_step_letter_gt1 hk U hVU a (by dsimp [a]; omega)
            (by dsimp [a]; omega)
          have hma : (⟨a.val - 1, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by simp [a])
          have hVr : (D.step U a) ⟨r, by omega⟩ = {1} := by
            rw [← hma, hm_eq]; have hidx : (⟨(⟨a.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
                ⟨r - 1, by omega⟩ := Fin.ext (by simp [a])
            rw [hidx, hUr_prev, hma, hUr]; simp
          have hVa : (D.step U a) a = {0} := by dsimp only [D] at hVr; rw [ha_eq, hma, hVr, hUr_next]; simp
          refine ⟨(hlt ⟨0, by omega⟩ (by dsimp [a]; omega)).trans hU0,
            fun hp1 => (hlt ⟨1, by omega⟩ (by dsimp [a]; omega)).trans (hU1 hp1),
            (hgt ⟨k - 1, by omega⟩ (by dsimp [a]; omega)).trans hUlast, ?_, ?_, ?_, ?_, ?_⟩
          · intro j hj2 hjlt hp; by_cases hjr : j.val = r
            · have hjeq : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [hjeq, hVr, hTr1]
            · exact (hlt j (by dsimp [a]; omega)).trans (hU_lt j hj2 (by omega) hp)
          · intro j hj1 hj2 hp; have hgt' : a.val < j.val := by dsimp [a]; omega
            exact (hgt j hgt').trans (hU_ge j (by omega) hj2 hp)
          · intro j hj1 hj2 hp; by_cases hja : j = a
            · rw [hja, hVa]; simp [a, show r + 1 ≤ m by omega]
            · have hgt' : a.val < j.val := by
                have : j.val ≠ r := fun h => hp (h ▸ hrp)
                have : j.val ≠ r + 1 := fun h => hja (Fin.ext (by dsimp [a]; omega)); dsimp [a]; omega
              exact (hgt j hgt').trans (hU_oth j (by omega) hj2 hp)
          · intro j hj1 hjm; by_cases hjlt : j.val < r
            · rw [hlt j (by dsimp [a]; omega)]; exact hU_ne j hj1 hjm
            · by_cases hjr : j.val = r
              · have hjeq : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [hjeq, hVr]; simp
              · by_cases hja : j = a
                · rw [hja, hVa]; simp
                · have : j.val ≠ r + 1 := fun h => hja (Fin.ext (by dsimp [a]; omega))
                  rw [hgt j (by dsimp [a]; omega)]; exact hU_ne j hj1 hjm
          · intro j hjm; exact (hgt j (by dsimp [a]; omega)).trans (hU_emp j hjm)
        · let a0 : Fin k := ⟨r, by omega⟩
          let a1 : Fin k := ⟨r + 1, by omega⟩
          refine ⟨[a0, a1], ?_⟩
          dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; let V1 := D.step U a0
          have hVV1 := concatStepTuple_valid (by omega : 0 < k) _ hVU a0
          obtain ⟨h1lt, h1m, h1a, h1gt⟩ := prop21_step_letter_gt1 hk U hVU a0 (by dsimp [a0]; omega)
            (by dsimp [a0]; omega)
          obtain ⟨h2lt, h2m, h2a, h2gt⟩ := prop21_step_letter_gt1 hk V1 hVV1 a1 (by dsimp [a1]; omega)
            (by dsimp [a1]; omega)
          have hV1_prev1 : (1 : Fin 2) ∈ V1 ⟨r - 1, by omega⟩ := by
            have hm_eq : (⟨a0.val - 1, by omega⟩ : Fin k) = ⟨r - 1, by omega⟩ := Fin.ext (by simp [a0])
            dsimp only [V1]; rw [← hm_eq, h1m]; have hUr' : U ⟨a0.val - 1, by omega⟩ = {0} := hm_eq.symm ▸ hUr_prev
            rw [hUr']; split_ifs <;> simp
          have hV1_r : V1 ⟨r, by omega⟩ = {0} := by
            have ha0_eq : (⟨r, by omega⟩ : Fin k) = a0 := rfl
            have hm_eq : (⟨a0.val - 1, by omega⟩ : Fin k) = ⟨r - 1, by omega⟩ := Fin.ext (by simp [a0])
            have hprev1 : (1 : Fin 2) ∈ (concatSubsetDFA (by omega : 0 < k)
                (prop21WitnessDFA k (by omega))).step U a0 ⟨r - 1, by omega⟩ := hV1_prev1
            dsimp only [V1]; rw [ha0_eq, h1a, hm_eq]; simp only [hprev1, ↓reduceIte, a0, hUr]; simp
          have hV2_r : (D.step V1 a1) ⟨r, by omega⟩ = {0, 1} := by
            have hm_eq : (⟨a1.val - 1, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by simp [a1])
            have hp_eq : (⟨(⟨a1.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
                ⟨r - 1, by omega⟩ := Fin.ext (by simp [a1])
            rw [← hm_eq, h2m, hp_eq, hm_eq, hV1_r]; simp only [hV1_prev1, ↓reduceIte]; simp
          have hV2_next : (D.step V1 a1) a1 = {0} := by
            have hm_eq : (⟨a1.val - 1, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by simp [a1])
            have hV1_a1 : V1 a1 = {0} := (h1gt a1 (by dsimp [a0, a1]; omega)).trans hUr_next
            rw [h2a, hm_eq, hV2_r, hV1_a1]; simp
          have hV1_ne : ∀ j : Fin k, 1 ≤ j.val → j.val ≤ m → (V1 j).Nonempty := by
            intro j hj1 hjm; by_cases hjl : j.val < r - 1
            · dsimp only [V1]; rw [h1lt j (by dsimp [a0]; omega)]; exact hU_ne j hj1 hjm
            · by_cases hjp : j.val = r - 1
              · have heq : j = ⟨r - 1, by omega⟩ := Fin.ext hjp; exact ⟨1, heq ▸ hV1_prev1⟩
              · by_cases hjr : j.val = r
                · have heq : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [heq, hV1_r]; simp
                · dsimp only [V1]; rw [h1gt j (by dsimp [a0]; omega)]; exact hU_ne j hj1 hjm
          refine ⟨(h2lt ⟨0, by omega⟩ (by dsimp [a1]; omega)).trans
              ((h1lt ⟨0, by omega⟩ (by dsimp [a0]; omega)).trans hU0),
            fun hp1 => by
              have hr3 : 3 ≤ r := by omega
              exact (h2lt ⟨1, by omega⟩ (by dsimp [a1]; omega)).trans
                ((h1lt ⟨1, by omega⟩ (by dsimp [a0]; omega)).trans (hU1 hp1)),
            (h2gt ⟨k - 1, by omega⟩ (by dsimp [a1]; omega)).trans
              ((h1gt ⟨k - 1, by omega⟩ (by dsimp [a0]; omega)).trans hUlast), ?_, ?_, ?_, ?_, ?_⟩
          · intro j hj2 hjlt hp; by_cases hjr : j.val = r
            · have heq : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [heq, hV2_r, hTr01]
            · have hjlt2 : j.val < r - 1 := by omega
              exact (h2lt j (by dsimp [a1]; omega)).trans
                ((h1lt j (by dsimp [a0]; omega)).trans (hU_lt j hj2 (by omega) hp))
          · intro j hj1 hj2 hp; have hgt1 : a1.val < j.val := by dsimp [a1]; omega
            exact (h2gt j hgt1).trans ((h1gt j (by dsimp [a0, a1] at hgt1 ⊢; omega)).trans
              (hU_ge j (by omega) hj2 hp))
          · intro j hj1 hj2 hp; by_cases hja1 : j = a1
            · rw [hja1, hV2_next]; simp [a1, show r + 1 ≤ m by omega]
            · have hgt1 : a1.val < j.val := by
                have : j.val ≠ r := fun h => hp (h ▸ hrp)
                have : j.val ≠ r + 1 := fun h => hja1 (Fin.ext (by dsimp [a1]; omega)); dsimp [a1]; omega
              exact (h2gt j hgt1).trans ((h1gt j (by dsimp [a0, a1] at hgt1 ⊢; omega)).trans
                (hU_oth j (by omega) hj2 hp))
          · intro j hj1 hjm; by_cases hjl : j.val < r
            · rw [h2lt j (by dsimp [a1]; omega)]; exact hV1_ne j hj1 hjm
            · by_cases hjr : j.val = r
              · have heq : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [heq, hV2_r]; simp
              · by_cases hja1 : j = a1
                · rw [hja1, hV2_next]; simp
                · have : j.val ≠ r + 1 := fun h => hja1 (Fin.ext (by dsimp [a1]; omega))
                  rw [h2gt j (by dsimp [a1]; omega)]; exact hV1_ne j hj1 hjm
          · intro j hjm
            exact (h2gt j (by dsimp [a1]; omega)).trans ((h1gt j (by dsimp [a0]; omega)).trans (hU_emp j hjm))
      obtain ⟨ws, hws0, hws1, hwsl, hwslt, hwsge, hwsoth, hwsne, hwsemp⟩ := hstep; let V := D.evalFrom U ws
      have hVV := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ ws U hVU
      obtain ⟨wrest, hw0, hw1, hwl, hwlt, hwge, hwoth, hwne, hwemp⟩ :=
        ih (r + 1) (by omega) (by omega) V hVV hws0 hws1 hwsl hwslt hwsge hwsoth hwsne hwsemp (by omega)
      refine ⟨ws ++ wrest, ?_⟩
      simpa [RS59DFA.evalFrom_append, V, D] using And.intro hw0 (And.intro hw1 (And.intro hwl (And.intro hwlt
          (And.intro hwge (And.intro hwoth (And.intro hwne hwemp))))))
    · -- r % 2 ≠ p1: skip r!
      obtain ⟨wrest, hw⟩ := ih (r + 1) (by omega) (by omega) U hVU hU0 hU1 hUlast
        (fun j hj2 hjlt hp => hU_lt j hj2 (by
          have : j.val ≠ r := fun h => hrp (h ▸ hp); omega) hp)
        (fun j hj1 hj2 hp => hU_ge j (by omega) hj2 hp)
        (fun j hj1 hj2 hp => hU_oth j (by omega) hj2 hp)
        hU_ne hU_emp (by omega)
      exact ⟨wrest, hw⟩
private lemma prop21_round2_loop {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (hVT : P21V hk T) (m p2 : ℕ) (hm : m < k)
    (hT_ne : ∀ j : Fin k, j.val ≤ m → (T j).Nonempty) (hT_emp : ∀ j : Fin k, m < j.val → T j = ∅)
    (hp2_choice : (p2 = 0 → T ⟨0, by omega⟩ = {0}) ∧ (p2 = 1 → T ⟨0, by omega⟩ = {0} → T ⟨1, by omega⟩ ≠ {0, 1}))
    (r : ℕ) (hr : r ≤ k - 3) (U : P21T k) (hVU : P21V hk U)
    (hU_done : ∀ j : Fin k, (j.val = 0 ∨ r < j.val ∨ j.val % 2 ≠ p2) → U j = T j)
    (hU_todo : ∀ j : Fin k, 1 ≤ j.val → j.val ≤ r → j.val % 2 = p2 → U j = if j.val ≤ m then {0} else ∅) :
    ∃ w : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom U w = T := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); induction r generalizing U with
  | zero =>
    refine ⟨[], ?_⟩
    rw [RS59DFA.evalFrom_nil]; funext j
    exact hU_done j (by by_cases hj0 : j.val = 0 <;> [exact Or.inl hj0; exact Or.inr (Or.inl (by omega))])
  | succ r ih =>
    by_cases hskip : (r + 1) % 2 ≠ p2 ∨ m ≤ r + 1
    · refine ih (by omega) U hVU ?_ (fun j hj1 hjr hp => hU_todo j hj1 (by omega) hp)
      intro j hj; by_cases hjeq : j.val = r + 1
      · rcases hskip with hne | hle
        · exact hU_done j (Or.inr (Or.inr (hjeq ▸ hne)))
        · by_cases hlt : m < r + 1
          · by_cases hjp : j.val % 2 = p2
            · rw [hU_todo j (by omega) (by omega) hjp]; simp [show ¬ (j.val ≤ m) by omega, hT_emp j (by omega)]
            · exact hU_done j (Or.inr (Or.inr hjp))
          · have hmeq : m = r + 1 := by omega
            by_cases hjp : j.val % 2 = p2
            · rw [hU_todo j (by omega) (by omega) hjp]; simp only [show j.val ≤ m by omega, ↓reduceIte]
              have hT_emp_next : T ⟨r + 2, by omega⟩ = ∅ := hT_emp ⟨r + 2, by omega⟩ (by dsimp; omega)
              have hno1 : (1 : Fin 2) ∉ T j := by
                intro h1; have h1' : (1 : Fin 2) ∈ T ⟨r + 1, by omega⟩ := (Fin.ext hjeq : j = ⟨r + 1, by omega⟩) ▸ h1
                have h0in := hVT.accept_next (i := r + 1) (by omega) ⟨1, h1', rfl⟩
                rw [hT_emp_next] at h0in; exact Finset.notMem_empty _ h0in
              rcases prop21_fin2_cases (T j) (hT_ne j (by omega)) with h0 | h1 | h01
              · exact h0.symm
              · exfalso; exact hno1 (by rw [h1]; simp)
              · exfalso; exact hno1 (by rw [h01]; simp)
            · exact hU_done j (Or.inr (Or.inr hjp))
      · exact hU_done j (by
          rcases hj with h0 | hgt | hne
          · exact Or.inl h0
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr hne))
    · push Not at hskip; obtain ⟨hrp, hrm⟩ := hskip; have hUr : U ⟨r + 1, by omega⟩ = {0} := by
        simpa [show r + 1 ≤ m by omega] using hU_todo ⟨r + 1, by omega⟩ (by dsimp; omega) (le_refl _) hrp
      have hU_prev : U ⟨r, by omega⟩ = T ⟨r, by omega⟩ := hU_done ⟨r, by omega⟩ (by
          by_cases hr0 : r = 0
          · exact Or.inl hr0
          · exact Or.inr (Or.inr (by dsimp; omega)))
      have hU_next : U ⟨r + 2, by omega⟩ = T ⟨r + 2, by omega⟩ :=
        hU_done ⟨r + 2, by omega⟩ (Or.inr (Or.inl (by dsimp; omega)))
      have hTr_cases := prop21_fin2_cases (T ⟨r + 1, by omega⟩) (hT_ne ⟨r + 1, by omega⟩ (by dsimp; omega))
      have hstep : ∃ ws : List (Fin k),
          let V := D.evalFrom U ws; (∀ j : Fin k, (j.val = 0 ∨ r < j.val ∨ j.val % 2 ≠ p2) → V j = T j) ∧
          (∀ j : Fin k, 1 ≤ j.val → j.val ≤ r → j.val % 2 = p2 → V j = if j.val ≤ m then {0} else ∅) := by
        rcases hTr_cases with hTr0 | hTr1 | hTr01
        · refine ⟨[], ?_, fun j hj1 hjr hp => hU_todo j hj1 (by omega) hp⟩
          intro j hj; simp only [RS59DFA.evalFrom_nil]; by_cases hjeq : j.val = r + 1
          · have heq : j = ⟨r + 1, by omega⟩ := Fin.ext hjeq; rw [heq, hUr, hTr0]
          · exact hU_done j (by
              rcases hj with h0 | hgt | hne
              · exact Or.inl h0
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr hne))
        · let a : Fin k := ⟨r + 2, by omega⟩
          refine ⟨[a], ?_⟩
          dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
          obtain ⟨hlt, hm_eq, ha_eq, hgt⟩ := prop21_step_letter_gt1 hk U hVU a (by dsimp [a]; omega)
            (by dsimp [a]; omega)
          have hma : (⟨a.val - 1, by omega⟩ : Fin k) = ⟨r + 1, by omega⟩ := Fin.ext (by simp [a])
          have hno1_prev : (1 : Fin 2) ∉ T ⟨r, by omega⟩ := by
            intro h1; have h0in := hVT.accept_next (i := r) (by omega) ⟨1, h1, rfl⟩
            rw [hTr1] at h0in; exact absurd h0in prop21_zero_not_mem_one
          have h0_next : (0 : Fin 2) ∈ T ⟨r + 2, by omega⟩ :=
            hVT.accept_next (i := r + 1) (by omega) ⟨1, by rw [hTr1]; simp, rfl⟩
          have hVr : (D.step U a) ⟨r + 1, by omega⟩ = {1} := by
            rw [← hma, hm_eq]; have hidx : (⟨(⟨a.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
                ⟨r, by omega⟩ := Fin.ext (by simp [a])
            rw [hidx, hU_prev, hma, hUr]; simp [hno1_prev]
          have hVa : (D.step U a) a = T a := by
            rw [ha_eq, hma, hVr, hU_next]; simp only [Finset.mem_singleton, ↓reduceIte]
            exact Finset.insert_eq_of_mem h0_next
          refine ⟨?_, fun j hj1 hjr hp =>
            (hlt j (by dsimp [a]; omega)).trans (hU_todo j hj1 (by omega) hp)⟩
          intro j hj; by_cases hjlt : j.val < r + 1
          · exact (hlt j (by dsimp [a]; omega)).trans
              (hU_done j (by rcases hj with h0 | hgt | hne; exact Or.inl h0; omega; exact Or.inr (Or.inr hne)))
          · by_cases hjeq : j.val = r + 1
            · have heq : j = ⟨r + 1, by omega⟩ := Fin.ext hjeq; rw [heq, hVr, hTr1]
            · by_cases hja : j = a
              · rw [hja, hVa]
              · exact (hgt j (by
                  have : j.val ≠ r + 2 := fun h => hja (Fin.ext (by dsimp [a]; omega))
                  dsimp [a]; omega)).trans (hU_done j (Or.inr (Or.inl (by omega))))
        · -- T[r + 1] = {0, 1}
          have h0_next : (0 : Fin 2) ∈ T ⟨r + 2, by omega⟩ :=
            hVT.accept_next (i := r + 1) (by omega) ⟨1, by rw [hTr01]; simp, rfl⟩
          by_cases h1_prev : (1 : Fin 2) ∈ T ⟨r, by omega⟩
          · let a : Fin k := ⟨r + 2, by omega⟩
            refine ⟨[a], ?_⟩
            dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
            obtain ⟨hlt, hm_eq, ha_eq, hgt⟩ := prop21_step_letter_gt1 hk U hVU a (by dsimp [a]; omega)
              (by dsimp [a]; omega)
            have hma : (⟨a.val - 1, by omega⟩ : Fin k) = ⟨r + 1, by omega⟩ := Fin.ext (by simp [a])
            have hVr : (D.step U a) ⟨r + 1, by omega⟩ = {0, 1} := by
              rw [← hma, hm_eq]; have hidx : (⟨(⟨a.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
                  ⟨r, by omega⟩ := Fin.ext (by simp [a])
              rw [hidx, hU_prev, hma, hUr]; simp [h1_prev]
            have hVa : (D.step U a) a = T a := by
              rw [ha_eq, hma, hVr, hU_next]; simp only [prop21_one_mem_both, ↓reduceIte]
              exact Finset.insert_eq_of_mem h0_next
            refine ⟨?_, fun j hj1 hjr hp =>
              (hlt j (by dsimp [a]; omega)).trans (hU_todo j hj1 (by omega) hp)⟩
            intro j hj; by_cases hjlt : j.val < r + 1
            · exact (hlt j (by dsimp [a]; omega)).trans
                (hU_done j (by rcases hj with h0 | hgt | hne; exact Or.inl h0; omega; exact Or.inr (Or.inr hne)))
            · by_cases hjeq : j.val = r + 1
              · have heq : j = ⟨r + 1, by omega⟩ := Fin.ext hjeq; rw [heq, hVr, hTr01]
              · by_cases hja : j = a
                · rw [hja, hVa]
                · exact (hgt j (by
                    have : j.val ≠ r + 2 := fun h => hja (Fin.ext (by dsimp [a]; omega))
                    dsimp [a]; omega)).trans (hU_done j (Or.inr (Or.inl (by omega))))
          · -- 1 ∉ T[r], so T[r] = {0}! Also r ≥ 1 (cannot have r = 0, p2 = 1, T[0] = {0}, T[1] = {0, 1}!)
            have hTr_prev0 : T ⟨r, by omega⟩ = {0} := by
              rcases prop21_fin2_cases (T ⟨r, by omega⟩) (hT_ne ⟨r, by omega⟩ (by dsimp; omega)) with h0 | h1 | h01
              · exact h0
              · exfalso; exact h1_prev (by rw [h1]; simp)
              · exfalso; exact h1_prev (by rw [h01]; simp)
            have hr_pos : 1 ≤ r := by
              by_contra h0
              have hr0 : r = 0 := by omega
              subst hr0; have hp2_1 : p2 = 1 := by omega
              exact hp2_choice.2 hp2_1 hTr_prev0 hTr01
            have hU_prev2 : U ⟨r - 1, by omega⟩ = {0} := by
              by_cases hr1 : r = 1
              · subst hr1; have hp2_0 : p2 = 0 := by omega
                exact (hU_done ⟨0, by omega⟩ (Or.inl rfl)).trans (hp2_choice.1 hp2_0)
              · have hsame : (r - 1) % 2 = p2 := by omega
                simpa [show r - 1 ≤ m by omega]
                  using hU_todo ⟨r - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hsame
            let a1 : Fin k := ⟨r + 2, by omega⟩
            let a0 : Fin k := ⟨r + 1, by omega⟩
            refine ⟨[a1, a0, a0], ?_⟩
            dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; let V1 := D.step U a1
            let V2 := D.step V1 a0; let V3 := D.step V2 a0
            have hVV1 := concatStepTuple_valid (by omega : 0 < k) _ hVU a1
            have hVV2 := concatStepTuple_valid (by omega : 0 < k) _ hVV1 a0
            obtain ⟨h1lt, h1m, h1a, h1gt⟩ := prop21_step_letter_gt1 hk U hVU a1 (by dsimp [a1]; omega)
              (by dsimp [a1]; omega)
            obtain ⟨h2lt, h2m, h2a, h2gt⟩ := prop21_step_letter_gt1 hk V1 hVV1 a0 (by dsimp [a0]; omega)
              (by dsimp [a0]; omega)
            obtain ⟨h3lt, h3m, h3a, h3gt⟩ := prop21_step_letter_gt1 hk V2 hVV2 a0 (by dsimp [a0]; omega)
              (by dsimp [a0]; omega)
            have hV1_r1 : V1 ⟨r + 1, by omega⟩ = {1} := by
              have hma : (⟨a1.val - 1, by omega⟩ : Fin k) = ⟨r + 1, by omega⟩ := Fin.ext (by simp [a1])
              have hidx : (⟨(⟨a1.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
                  ⟨r, by omega⟩ := Fin.ext (by simp [a1])
              dsimp only [V1]; rw [← hma, h1m, hidx, hU_prev, hma, hUr]; simp [h1_prev]
            have hV1_r2 : V1 a1 = T a1 := by
              have hma : (⟨a1.val - 1, by omega⟩ : Fin k) = ⟨r + 1, by omega⟩ := Fin.ext (by simp [a1])
              dsimp only [V1]; rw [h1a, hma]; dsimp only [V1] at hV1_r1; rw [hV1_r1, hU_next]
              simp only [Finset.mem_singleton, ↓reduceIte]; exact Finset.insert_eq_of_mem h0_next
            have hV1_r : V1 ⟨r, by omega⟩ = {0} :=
              (h1lt ⟨r, by omega⟩ (by dsimp [a1]; omega)).trans (hU_prev.trans hTr_prev0)
            have hV1_rm1 : V1 ⟨r - 1, by omega⟩ = {0} :=
              (h1lt ⟨r - 1, by omega⟩ (by dsimp [a1]; omega)).trans hU_prev2
            have hV2_r : V2 ⟨r, by omega⟩ = {1} := by
              have hma : (⟨a0.val - 1, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by simp [a0])
              have hidx : (⟨(⟨a0.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
                  ⟨r - 1, by omega⟩ := Fin.ext (by simp [a0])
              dsimp only [V2]; rw [← hma, h2m, hidx, hV1_rm1, hma, hV1_r]; simp
            have hV2_r1 : V2 a0 = {0, 1} := by
              have hma : (⟨a0.val - 1, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by simp [a0])
              dsimp only [V2]; rw [h2a, hma]; dsimp only [V2] at hV2_r; rw [hV2_r, show V1 a0 = {1} from hV1_r1]; simp
            have hV2_rm1 : V2 ⟨r - 1, by omega⟩ = {0} := (h2lt ⟨r - 1, by omega⟩ (by dsimp [a0]; omega)).trans hV1_rm1
            have hV3_r : V3 ⟨r, by omega⟩ = {0} := by
              have hma : (⟨a0.val - 1, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by simp [a0])
              have hidx : (⟨(⟨a0.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
                  ⟨r - 1, by omega⟩ := Fin.ext (by simp [a0])
              dsimp only [V3]; rw [← hma, h3m, hidx, hV2_rm1, hma, hV2_r]; simp
            have hV3_r1 : V3 a0 = {0, 1} := by
              have hma : (⟨a0.val - 1, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by simp [a0])
              dsimp only [V3]; rw [h3a, hma]; dsimp only [V3] at hV3_r; rw [hV3_r, hV2_r1]; simp
            refine ⟨?_, fun j hj1 hjr hp => by
              have hjlt : j.val < r := by
                have : j.val ≠ r := fun h => by omega
                omega
              exact (h3lt j (by dsimp [a0]; omega)).trans ((h2lt j (by dsimp [a0]; omega)).trans
                  ((h1lt j (by dsimp [a1]; omega)).trans (hU_todo j hj1 (by omega) hp)))⟩
            intro j hj; by_cases hjlt : j.val < r
            · exact (h3lt j (by dsimp [a0]; omega)).trans ((h2lt j (by dsimp [a0]; omega)).trans
                  ((h1lt j (by dsimp [a1]; omega)).trans
                    (hU_done j (by rcases hj with h0 | hgt | hne; exact Or.inl h0; omega; exact Or.inr (Or.inr hne)))))
            · by_cases hjr : j.val = r
              · have heq : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [heq]; exact hV3_r.trans hTr_prev0.symm
              · by_cases hjr1 : j.val = r + 1
                · have heq : j = a0 := Fin.ext (by dsimp [a0]; omega); rw [heq]
                  exact hV3_r1.trans (show T a0 = {0, 1} from hTr01).symm
                · by_cases hja1 : j = a1
                  · rw [hja1, h3gt a1 (by dsimp [a0, a1]; omega)]; dsimp only [V2]
                    rw [h2gt a1 (by dsimp [a0, a1]; omega)]; exact hV1_r2
                  · exact (h3gt j (by dsimp [a0]; omega)).trans ((h2gt j (by dsimp [a0]; omega)).trans ((h1gt j (by
                          have : j.val ≠ r + 2 := fun h => hja1 (Fin.ext (by dsimp [a1]; omega))
                          dsimp [a1]; omega)).trans (hU_done j (Or.inr (Or.inl (by omega))))))
      obtain ⟨ws, hws_done, hws_todo⟩ := hstep
      have hVV := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ ws U hVU
      obtain ⟨wrest, hw⟩ := ih (by omega) (D.evalFrom U ws) hVV hws_done hws_todo
      exact ⟨ws ++ wrest, by simpa [RS59DFA.evalFrom_append, D] using hw⟩
private lemma prop21_no1_of_next_empty {k : ℕ} (hk : 4 ≤ k) {U : P21T k} (hV : P21V hk U)
    {j : Fin k} (hj : j.val + 1 < k) (hemp : U ⟨j.val + 1, hj⟩ = ∅) : (1 : Fin 2) ∉ U j := by
  intro h1; have h0in := hV.accept_next hj ⟨1, h1, rfl⟩; rw [hemp] at h0in; exact Finset.notMem_empty _ h0in
private lemma prop21_eq_zero_of_next_empty {k : ℕ} (hk : 4 ≤ k) {U : P21T k} (hV : P21V hk U)
    {j : Fin k} (hj : j.val + 1 < k) (hne : (U j).Nonempty) (hemp : U ⟨j.val + 1, hj⟩ = ∅) : U j = {0} := by
  have hno1 := prop21_no1_of_next_empty hk hV hj hemp; rcases prop21_fin2_cases (U j) hne with h0 | h1 | h01
  · exact h0
  · exact absurd (by rw [h1]; simp) hno1
  · exact absurd (by rw [h01]; simp) hno1
private lemma prop21_r1_prep_and_loop {k : ℕ} (hk : 4 ≤ k) (T : P21T k)
    (m bound p1 : ℕ) (hm : m < k) (hbm : bound ≤ m) (hbk : bound ≤ k - 2)
    (hbound1 : 1 ≤ bound) (hp1 : p1 = 0 ∨ p1 = 1) (hm_p1 : p1 = 1 → 2 ≤ bound)
    (hT_ne : ∀ j : Fin k, j.val ≤ m → (T j).Nonempty)
    (uLast : Finset (Fin 2)) (huLast_ne : m = k - 1 → uLast.Nonempty)
    (huLast_emp : m < k - 1 → uLast = ∅)
    (hp1_last : p1 = 1 → m = k - 1 → (k - 1) % 2 = 1 ∨ uLast = {0})
    (Z : P21T k)
    (hVZ : P21V hk Z)
    (hZ0 : Z ⟨0, by omega⟩ = if p1 = 1 then {0} else T ⟨0, by omega⟩)
    (hZmid : ∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 2 → Z j = if j.val ≤ m then {0} else ∅)
    (hZlast : Z ⟨k - 1, by omega⟩ = uLast) :
    ∃ w : List (Fin k),
      let W := (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom Z w
      W ⟨0, by omega⟩ = (if p1 = 1 then {1} else T ⟨0, by omega⟩) ∧
      (p1 = 1 → W ⟨1, by omega⟩ = {0, 1}) ∧
      W ⟨k - 1, by omega⟩ = uLast ∧
      (∀ j : Fin k, 2 ≤ j.val → j.val < bound → j.val % 2 = p1 → W j = T j) ∧
      (∀ j : Fin k, bound ≤ j.val → j.val ≤ k - 2 → j.val % 2 = p1 → W j = if j.val ≤ m then {0} else ∅) ∧
      (∀ j : Fin k, bound - 1 ≤ j.val → j.val ≤ k - 2 → j.val % 2 ≠ p1 → W j = if j.val ≤ m then {0} else ∅) ∧
      (∀ j : Fin k, 1 ≤ j.val → j.val ≤ m → (W j).Nonempty) ∧
      (∀ j : Fin k, m < j.val → W j = ∅) := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))
  have hZne : ∀ j : Fin k, 1 ≤ j.val → j.val ≤ m → (Z j).Nonempty := by
    intro j hj1 hjm; by_cases hjl : j.val = k - 1
    · rw [show j = ⟨k - 1, by omega⟩ from Fin.ext hjl, hZlast]; exact huLast_ne (by omega)
    · rw [hZmid j hj1 (by omega)]; simp [hjm]
  have hZemp : ∀ j : Fin k, m < j.val → Z j = ∅ := by
    intro j hjm; by_cases hjl : j.val = k - 1
    · rw [show j = ⟨k - 1, by omega⟩ from Fin.ext hjl, hZlast]; exact huLast_emp (by omega)
    · rw [hZmid j (by omega) (by omega)]; simp [show ¬ (j.val ≤ m) by omega]
  rcases hp1 with rfl | rfl
  · simp only [zero_ne_one, ↓reduceIte] at hZ0 ⊢; by_cases hb1 : bound = 1
    · subst hb1; exact ⟨[], hZ0, False.elim, hZlast, fun j hj2 hjlt _ => by omega,
        fun j hj1 hj2 _ => hZmid j hj1 hj2, fun j hj1 hj2 _ => hZmid j (by omega) hj2,
        hZne, hZemp⟩
    · simpa only [zero_ne_one, ↓reduceIte, false_implies, true_and] using
        prop21_round1_loop hk T m bound 0 hm hbm hbk hT_ne (T ⟨0, by omega⟩) uLast
          2 (le_refl 2) (by omega) Z hVZ hZ0 (fun h => absurd h Nat.zero_ne_one) hZlast
          (fun j hj2 hjlt _ => by omega)
          (fun j hj2 hjle _ => hZmid j (by omega) hjle)
          (fun j hj1 hjle _ => hZmid j (by omega) hjle) hZne hZemp
  · simp only [↓reduceIte] at hZ0 ⊢; have hb2 : 2 ≤ bound := hm_p1 rfl; let U1 := D.step Z ⟨0, by omega⟩
    let U2 := D.step U1 ⟨2, by omega⟩
    have hVU1 := concatStepTuple_valid (by omega : 0 < k) _ hVZ ⟨0, by omega⟩
    have hVU2 := concatStepTuple_valid (by omega : 0 < k) _ hVU1 ⟨2, by omega⟩
    obtain ⟨h10, h11, h1e, h1o⟩ := prop21_step_letter_0 hk Z hVZ
    obtain ⟨h2lt, h2m, h2a, h2gt⟩ := prop21_step_letter_gt1 hk U1 hVU1 ⟨2, by omega⟩
      (by dsimp; omega) (by dsimp; omega)
    have hU1_0 : U1 ⟨0, by omega⟩ = {1} := by dsimp only [U1]; rw [h10, hZ0]; simp
    have hU1_mid : ∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 2 → U1 j = if j.val ≤ m then {0} else ∅ := by
      intro j hj1 hj2; by_cases hj1' : j.val = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1']; dsimp only [U1]
        rw [h11]; dsimp only [U1] at hU1_0; rw [hU1_0, hZmid ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        simp [show 1 ≤ m by omega]
      · by_cases hje : j.val % 2 = 0
        · dsimp only [U1]; rw [h1e j (by omega) hje]; by_cases hjm : j.val ≤ m
          · simp [hZmid j hj1 hj2, hjm]
          · simp only [hjm, ↓reduceIte, hZemp j (by omega), Finset.not_nonempty_empty, false_or]
            have hno1 : (1 : Fin 2) ∉ Z ⟨j.val - 1, by omega⟩ := prop21_no1_of_next_empty hk hVZ (by dsimp; omega) (by
                have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
                rw [hjeq]; exact hZemp j (by omega))
            simp [hno1]
        · dsimp only [U1]; rw [h1o j (by omega) (by omega), hZmid j hj1 hj2]
    have hU1_last : U1 ⟨k - 1, by omega⟩ = uLast := by
      let ak : Fin k := ⟨k - 1, by omega⟩
      by_cases hml : m < k - 1
      · rw [huLast_emp hml]; by_cases hke : (k - 1) % 2 = 0
        · dsimp only [U1]; rw [h1e ak (by dsimp [ak]; omega) hke, hZlast, huLast_emp hml]
          have hno1 : (1 : Fin 2) ∉ Z ⟨ak.val - 1, by omega⟩ :=
            prop21_no1_of_next_empty hk hVZ (by dsimp [ak]; omega) (by
              have heq : (⟨ak.val - 1 + 1, by omega⟩ : Fin k) = ak := Fin.ext (by dsimp [ak]; omega)
              rw [heq, hZlast, huLast_emp hml])
          simp [hno1]
        · dsimp only [U1]; rw [h1o ak (by dsimp [ak]; omega) (by dsimp [ak]; omega), hZlast, huLast_emp hml]
      · have hmeq : m = k - 1 := by omega
        rcases hp1_last rfl hmeq with hodd | hu0
        · dsimp only [U1]; rw [h1o ak (by dsimp [ak]; omega) (by dsimp [ak]; omega), hZlast]
        · dsimp only [U1]; by_cases hke : (k - 1) % 2 = 0
          · rw [h1e ak (by dsimp [ak]; omega) hke, hZlast, hu0]; simp
          · rw [h1o ak (by dsimp [ak]; omega) (by dsimp [ak]; omega), hZlast]
    have hU2_0 : U2 ⟨0, by omega⟩ = {1} := (h2lt ⟨0, by omega⟩ (by dsimp; omega)).trans hU1_0
    have hU2_1 : U2 ⟨1, by omega⟩ = {0, 1} := by
      dsimp only [U2]; rw [show (⟨1, by omega⟩ : Fin k) = ⟨(⟨2, by omega⟩ : Fin k).val - 1, by omega⟩ from rfl, h2m]
      have h0eq : (⟨(⟨(⟨2, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
          ⟨0, by omega⟩ := rfl
      have h1eq : (⟨(⟨2, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) = ⟨1, by omega⟩ := rfl
      rw [h0eq, hU1_0, h1eq, hU1_mid ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; simp [show 1 ≤ m by omega]
    have hU2_mid : ∀ j : Fin k, 2 ≤ j.val → j.val ≤ k - 2 → U2 j = if j.val ≤ m then {0} else ∅ := by
      intro j hj2 hjk; by_cases hj2' : j.val = 2
      · rw [show j = ⟨2, by omega⟩ from Fin.ext hj2']; dsimp only [U2]
        rw [h2a, show (⟨(⟨2, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) = ⟨1, by omega⟩ from rfl]
        dsimp only [U2] at hU2_1; rw [hU2_1, hU1_mid ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        simp [show 2 ≤ m by omega]
      · exact (h2gt j (by dsimp; omega)).trans (hU1_mid j (by omega) hjk)
    have hU2_last : U2 ⟨k - 1, by omega⟩ = uLast := (h2gt ⟨k - 1, by omega⟩ (by dsimp; omega)).trans hU1_last
    obtain ⟨wR1, hW⟩ := prop21_round1_loop hk T m bound 1 hm hbm hbk hT_ne {1} uLast
      2 (le_refl 2) hb2 U2 hVU2 hU2_0 (fun _ => hU2_1) hU2_last
      (fun j hj2 hjlt _ => by omega) (fun j hj2 hjk _ => hU2_mid j hj2 hjk)
      (fun j hj1 hjk hne => hU2_mid j (by omega) hjk)
      (fun j hj1 hjm => by
        by_cases hj1' : j.val = 1
        · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1', hU2_1]; simp
        · by_cases hjl : j.val = k - 1
          · rw [show j = ⟨k - 1, by omega⟩ from Fin.ext hjl, hU2_last]; exact huLast_ne (by omega)
          · rw [hU2_mid j (by omega) (by omega)]; simp [hjm])
      (fun j hjm => by
        by_cases hjl : j.val = k - 1
        · rw [show j = ⟨k - 1, by omega⟩ from Fin.ext hjl, hU2_last]; exact huLast_emp (by omega)
        · rw [hU2_mid j (by omega) (by omega)]; simp [show ¬ (j.val ≤ m) by omega])
    refine ⟨[⟨0, by omega⟩, ⟨2, by omega⟩] ++ wR1, ?_⟩
    simpa [RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil, U1, U2, D] using hW
private lemma prop21_apply_reset {k : ℕ} (hk : 4 ≤ k) (m p1 : ℕ) (hp1 : p1 = 0 ∨ p1 = 1) (u0 : Finset (Fin 2))
    (P R : P21T k) (hVP : P21V hk P)
    (hR_eq : R = (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).step P
    (if p1 = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩)) (hP0 : P ⟨0, by omega⟩ = if p1 = 1 then {1} else u0)
    (hP1 : p1 = 1 → P ⟨1, by omega⟩ = {0, 1}) (hPne : ∀ j : Fin k, 1 ≤ j.val → j.val ≤ m → (P j).Nonempty)
    (hPemp : ∀ j : Fin k, m < j.val → P j = ∅) : R ⟨0, by omega⟩ = (if p1 = 1 then {0} else u0) ∧
    (p1 = 1 → R ⟨1, by omega⟩ = {0, 1}) ∧ (∀ j : Fin k, 2 ≤ j.val → j.val % 2 = p1 → R j = P j) ∧
    (∀ j : Fin k, 1 ≤ j.val → j.val % 2 ≠ p1 → R j = if j.val ≤ m then {0} else ∅) := by
  subst hR_eq; let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); rcases hp1 with rfl | rfl
  · simp only [zero_ne_one, ↓reduceIte] at hP0 ⊢; obtain ⟨hr0, hro, hre⟩ := prop21_step_letter_1 hk P hVP
    refine ⟨hr0.trans hP0, False.elim, fun j hj2 hje => hre j (by omega) hje, fun j hj1 hne => ?_⟩
    rw [hro j hj1 (by omega)]; by_cases hjm : j.val ≤ m
    · simp [hPne j hj1 hjm, hjm]
    · simp only [hjm, ↓reduceIte, hPemp j (by omega), Finset.not_nonempty_empty, false_or]
      have hno1 := prop21_no1_of_next_empty hk hVP (j := ⟨j.val - 1, by omega⟩) (by dsimp; omega) (by
        have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
        rw [heq]; exact hPemp j (by omega))
      simp [hno1]
  · simp only [↓reduceIte] at hP0 ⊢; obtain ⟨hr0, hr1, hre, hro⟩ := prop21_step_letter_0 hk P hVP
    have hR0 : (D.step P ⟨0, by omega⟩) ⟨0, by omega⟩ = {0} := by rw [hr0, hP0]; simp
    refine ⟨hR0, fun _ => by rw [hr1, hR0, hP1 rfl]; simp, fun j hj2 hjo => hro j hj2 hjo, fun j hj1 hne => ?_⟩
    rw [hre j hj1 (by omega)]; by_cases hjm : j.val ≤ m
    · simp [hPne j hj1 hjm, hjm]
    · simp only [hjm, ↓reduceIte, hPemp j (by omega), Finset.not_nonempty_empty, false_or]
      have hno1 := prop21_no1_of_next_empty hk hVP (j := ⟨j.val - 1, by omega⟩) (by dsimp; omega) (by
        have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
        rw [heq]; exact hPemp j (by omega))
      simp [hno1]
private lemma prop21_set_last {k : ℕ} (hk : 4 ≤ k) (u0 targetLast : Finset (Fin 2)) (U : P21T k) (hVU : P21V hk U)
    (hU0 : U ⟨0, by omega⟩ = u0)
    (hUmid : ∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 2 → U j = {0})
    (hUlast : U ⟨k - 1, by omega⟩ = {0}) (htl : targetLast.Nonempty) :
    ∃ ws : List (Fin k),
      let V := (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom U ws
      V ⟨0, by omega⟩ = u0 ∧
      (∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 2 → V j = {0}) ∧
      V ⟨k - 1, by omega⟩ = targetLast := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let ak : Fin k := ⟨k - 1, by omega⟩
  let k2 : Fin k := ⟨k - 2, by omega⟩
  let k3 : Fin k := ⟨k - 3, by omega⟩
  rcases prop21_fin2_cases targetLast htl with rfl | rfl | rfl
  · exact ⟨[], hU0, hUmid, hUlast⟩
  · let V1 := D.step U ak; have hVV1 := concatStepTuple_valid (by omega : 0 < k) _ hVU ak
    obtain ⟨h1lt, h1k2, h1k1⟩ := prop21_step_letter_last hk U hVU; have hV1_k2 : V1 k2 = {1} := by
      dsimp only [V1]; rw [h1k2, hUmid k3 (by dsimp [k3]; omega) (by dsimp [k3]; omega),
        hUmid k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega)]; simp
    have hV1_k1 : V1 ak = {0, 1} := by
      dsimp only [V1]; rw [h1k1]; dsimp only [V1] at hV1_k2; rw [hV1_k2, hUlast]; simp
    have finish_from : ∀ (W : P21T k), P21V hk W →
        W ⟨0, by omega⟩ = u0 → (∀ j : Fin k, 1 ≤ j.val → j.val < k - 2 → W j = {0}) →
        W k2 = {1} → W ak = {0} →
        (D.step W ak) ⟨0, by omega⟩ = u0 ∧
        (∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 2 → (D.step W ak) j = {0}) ∧
        (D.step W ak) ak = {1} := by
      intro W hVW hW0 hWlt hWk2 hWak; obtain ⟨hlt, hk2, hk1⟩ := prop21_step_letter_last hk W hVW
      have hk2' : (D.step W ak) k2 = {0} := by
        rw [hk2, hWlt k3 (by dsimp [k3]; omega) (by dsimp [k3]; omega), hWk2]; simp
      refine ⟨(hlt ⟨0, by omega⟩ (by dsimp; omega)).trans hW0, fun j hj1 hj2 => ?_, by
        rw [hk1, hk2', hWak]; simp⟩
      by_cases hjk2 : j.val = k - 2
      · rw [show j = k2 from Fin.ext hjk2, hk2']
      · exact (hlt j (by omega)).trans (hWlt j hj1 (by omega))
    by_cases hodd : (k - 1) % 2 = 1
    · refine ⟨[ak, ⟨1, by omega⟩, ak], ?_⟩
      dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; let V2 := D.step V1 ⟨1, by omega⟩
      have hVV2 := concatStepTuple_valid (by omega : 0 < k) _ hVV1 ⟨1, by omega⟩
      obtain ⟨h20, h2o, h2e⟩ := prop21_step_letter_1 hk V1 hVV1
      exact finish_from V2 hVV2 ((h20.trans (h1lt ⟨0, by omega⟩ (by dsimp; omega))).trans hU0) (fun j hj1 hjlt => by
          by_cases hjo : j.val % 2 = 1
          · have hV1j : V1 j = {0} := (h1lt j hjlt).trans (hUmid j hj1 (by omega))
            dsimp only [V2]; rw [h2o j (by omega) hjo, hV1j]; simp
          · dsimp only [V2]; rw [h2e j (by omega) (by omega)]; dsimp only [V1]
            rw [h1lt j hjlt, hUmid j hj1 (by omega)])
        (by dsimp only [V2]; rw [h2e k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega), hV1_k2])
        (by dsimp only [V2]; rw [h2o ak (by dsimp [ak]; omega) hodd, hV1_k1]; simp)
    · refine ⟨[ak, ⟨0, by omega⟩, ⟨0, by omega⟩, ak], ?_⟩
      dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; have step0_keep : ∀ (A : P21T k), P21V hk A →
          (∀ j : Fin k, 1 ≤ j.val → j.val < k - 2 → A j = {0}) → A k2 = {1} → (A ak).Nonempty →
          (D.step A ⟨0, by omega⟩) ⟨0, by omega⟩ = (A ⟨0, by omega⟩).image (finCycleStep 2 Nat.zero_lt_two) ∧
          (∀ j : Fin k, 1 ≤ j.val → j.val < k - 2 → (D.step A ⟨0, by omega⟩) j = {0}) ∧
          (D.step A ⟨0, by omega⟩) k2 = {1} ∧ (D.step A ⟨0, by omega⟩) ak = {0} := by
        intro A hVA hAlt hAk2 hAak; obtain ⟨h0, h1, he, ho⟩ := prop21_step_letter_0 hk A hVA
        refine ⟨h0, fun j hj1 hjlt => ?_, by rw [ho k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega), hAk2],
          by rw [he ak (by dsimp [ak]; omega) (by dsimp [ak]; omega)]; simp [hAak]⟩
        by_cases hj1' : j.val = 1
        · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1', h1, hAlt ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          split_ifs <;> simp
        · by_cases hje : j.val % 2 = 0
          · rw [he j (by omega) hje, hAlt j hj1 hjlt]; simp
          · rw [ho j (by omega) (by omega), hAlt j hj1 hjlt]
      let V2 := D.step V1 ⟨0, by omega⟩
      let V3 := D.step V2 ⟨0, by omega⟩
      have hVV2 := concatStepTuple_valid (by omega : 0 < k) _ hVV1 ⟨0, by omega⟩
      have hVV3 := concatStepTuple_valid (by omega : 0 < k) _ hVV2 ⟨0, by omega⟩
      obtain ⟨h20, h2lt, h2k2, h2ak⟩ := step0_keep V1 hVV1
        (fun j hj1 hjlt => (h1lt j hjlt).trans (hUmid j hj1 (by omega))) hV1_k2 (by rw [hV1_k1]; simp)
      obtain ⟨h30, h3lt, h3k2, h3ak⟩ := step0_keep V2 hVV2 h2lt h2k2 (by dsimp only [V2]; rw [h2ak]; simp)
      have hswap2 : ∀ S : Finset (Fin 2),
          (S.image (finCycleStep 2 Nat.zero_lt_two)).image (finCycleStep 2 Nat.zero_lt_two) = S := by decide
      have hV3_0 : V3 ⟨0, by omega⟩ = u0 := by
        dsimp only [V3]; rw [h30]; dsimp only [V2]; rw [h20]; dsimp only [V1]
        rw [h1lt ⟨0, by omega⟩ (by dsimp; omega), hU0, hswap2]
      exact finish_from V3 hVV3 hV3_0 h3lt h3k2 h3ak
  · refine ⟨[ak, ak], ?_⟩
    dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; let V1 := D.step U ak
    have hVV1 := concatStepTuple_valid (by omega : 0 < k) _ hVU ak
    obtain ⟨h1lt, h1k2, h1k1⟩ := prop21_step_letter_last hk U hVU
    obtain ⟨h2lt, h2k2, h2k1⟩ := prop21_step_letter_last hk V1 hVV1; have hV1_k2 : V1 k2 = {1} := by
      dsimp only [V1]; rw [h1k2, hUmid k3 (by dsimp [k3]; omega) (by dsimp [k3]; omega),
        hUmid k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega)]; simp
    have hV1_k1 : V1 ak = {0, 1} := by
      dsimp only [V1]; rw [h1k1]; dsimp only [V1] at hV1_k2; rw [hV1_k2, hUlast]; simp
    have hV2_k2 : (D.step V1 ak) k2 = {0} := by
      have hV1k3 : V1 k3 = {0} := (h1lt k3 (by dsimp [k3]; omega)).trans
        (hUmid k3 (by dsimp [k3]; omega) (by dsimp [k3]; omega))
      rw [h2k2, hV1k3, hV1_k2]; simp
    refine ⟨(h2lt ⟨0, by omega⟩ (by dsimp; omega)).trans ((h1lt ⟨0, by omega⟩ (by dsimp; omega)).trans hU0),
      fun j hj1 hj2 => ?_, by
        dsimp only [D, ak, k2] at hV2_k2 hV1_k1; rw [h2k1, hV2_k2, hV1_k1]; simp⟩
    by_cases hjk2 : j.val = k - 2
    · rw [show j = k2 from Fin.ext hjk2, hV2_k2]
    · exact (h2lt j (by omega)).trans ((h1lt j (by omega)).trans (hUmid j hj1 hj2))
private lemma prop21_idx_case_parity {k jv p1 p2 : ℕ} (hk : 4 ≤ k) (hjv : jv < k)
    (hp1 : p1 = 0 ∨ p1 = 1) (hp2 : p2 = 1 - p1) (hj : jv = 0 ∨ k - 3 < jv ∨ jv % 2 ≠ p2)
    (h1 : jv ≠ k - 1) (h2 : jv ≠ k - 2) : (jv = 0 ∨ jv % 2 = p1) ∧ jv ≤ k - 3 := by
  rcases hp1 with rfl | rfl <;> rcases hj with h0 | hgt | hne <;> omega
private lemma prop21_idx_one_p1 {k p1 p2 : ℕ} (hk : 4 ≤ k) (hp1 : p1 = 0 ∨ p1 = 1) (hp2 : p2 = 1 - p1)
    (hj : (1 : ℕ) = 0 ∨ k - 3 < 1 ∨ 1 % 2 ≠ p2) : p1 = 1 := by
  rcases hp1 with rfl | rfl <;> rcases hj with h0 | hgt | hne <;> omega
private lemma prop21_reach_case2a {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (hV : P21V hk T)
    (p1 p2 : ℕ) (hp1 : p1 = 0 ∨ p1 = 1) (hp2_def : p2 = 1 - p1) (hlast_p1 : (k - 1) % 2 = p1)
    (hp1_props : p1 = 1 → T ⟨0, by omega⟩ = {0} ∧ 1 ≤ k - 1 ∧ T ⟨1, by omega⟩ = {0, 1})
    (hp2_choice : (p2 = 0 → T ⟨0, by omega⟩ = {0}) ∧ (p2 = 1 → T ⟨0, by omega⟩ = {0} → T ⟨1, by omega⟩ ≠ {0, 1}))
    (hT_ne_all : ∀ j : Fin k, (T j).Nonempty) (U0 : P21T k) (hVU0 : P21V hk U0)
    (hU0_0 : U0 ⟨0, by omega⟩ = if p1 = 1 then {0} else T ⟨0, by omega⟩)
    (hU0_all0 : ∀ j : Fin k, 1 ≤ j.val → U0 j = {0}) :
    ∃ w : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom U0 w = T := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let ak : Fin k := ⟨k - 1, by omega⟩
  let k2 : Fin k := ⟨k - 2, by omega⟩
  let k3 : Fin k := ⟨k - 3, by omega⟩
  let preLast : Finset (Fin 2) := if (1 : Fin 2) ∈ T k2 then (if T ak = {0} then {1} else {0}) else T ak
  have hpre_ne : preLast.Nonempty := by dsimp only [preLast]; split_ifs <;> [simp; simp; exact hT_ne_all ak]
  obtain ⟨wL, hL0, hLmid, hLlast⟩ := prop21_set_last hk
    (if p1 = 1 then {0} else T ⟨0, by omega⟩) preLast U0 hVU0 hU0_0
    (fun j hj1 _ => hU0_all0 j hj1) (hU0_all0 ak (by dsimp [ak]; omega)) hpre_ne
  let U1 := D.evalFrom U0 wL; have hVU1 := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wL U0 hVU0
  obtain ⟨wR1, hW0, hW1, hWlast, hWlt, _, _, hWne, hWemp⟩ := prop21_r1_prep_and_loop hk T (k - 1)
    (k - 2) p1 (by omega) (by omega) (le_refl _) (by omega) hp1 (fun _ => by omega)
    (fun j _ => hT_ne_all j) preLast (fun _ => hpre_ne) (fun h => by omega)
    (fun _ _ => Or.inl (by omega)) U1 hVU1 hL0
    (fun j hj1 hjk => by simpa [show j.val ≤ k - 1 by omega] using hLmid j hj1 hjk) hLlast
  let W := D.evalFrom U1 wR1; have hVW := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wR1 U1 hVU1
  let aR : Fin k := if p1 = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let R := D.step W aR; have hVR := concatStepTuple_valid (by omega : 0 < k) _ hVW aR
  obtain ⟨hR0, hR1, hRp1, hRp2⟩ := prop21_apply_reset hk (k - 1) p1 hp1 (T ⟨0, by omega⟩)
    W R hVW rfl hW0 hW1 hWne hWemp
  have hR_lt_p1 : ∀ j : Fin k, (j.val = 0 ∨ j.val % 2 = p1) → j.val ≤ k - 3 → R j = T j := by
    intro j hj hjk; by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hR0]; rcases hp1 with rfl | rfl <;> simp [hp1_props]
    · by_cases hj1 : j.val = 1
      · have hp1' : p1 = 1 := by rcases hj with h0 | hp <;> omega
        rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, hR1 hp1', (hp1_props hp1').2.2]
      · exact (hRp1 j (by omega) (by rcases hj with h0 | hp <;> omega)).trans
          (hWlt j (by omega) (by omega) (by rcases hj with h0 | hp <;> omega))
  have hR_k2 : R k2 = {0} := by
    simpa [k2, show k - 2 ≤ k - 1 by omega] using hRp2 k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega)
  have hR_k3 : R k3 = T k3 := hR_lt_p1 k3 (Or.inr (by dsimp [k3]; omega)) (by dsimp [k3]; omega)
  have hR_ak : R ak = preLast := (hRp1 ak (by dsimp [ak]; omega) hlast_p1).trans hWlast
  have hpre_step : (1 : Fin 2) ∈ T k2 →
      insert (0 : Fin 2) (preLast.image (finCycleStep 2 Nat.zero_lt_two)) = T ak := by
    intro h1k2; have h0ak : (0 : Fin 2) ∈ T ak :=
      (show (⟨k - 2 + 1, by omega⟩ : Fin k) = ak from Fin.ext (by dsimp [ak]; omega)) ▸
        hV.accept_next (i := k - 2) (by omega) ⟨1, h1k2, rfl⟩
    dsimp only [preLast]; simp only [h1k2, ↓reduceIte]
    rcases prop21_fin2_cases (T ak) (hT_ne_all ak) with h0 | h1 | h01
    · rw [h0]; simp
    · rw [h1] at h0ak; exact absurd (show (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) from h0ak) (by simp)
    · rw [h01]; simp
  have hset_k2 : ∃ wk2 : List (Fin k),
      let V := D.evalFrom R wk2; (∀ j : Fin k, (j.val = 0 ∨ k - 3 < j.val ∨ j.val % 2 ≠ p2) → V j = T j) ∧
      (∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 3 → j.val % 2 = p2 → V j = if j.val ≤ k - 1 then {0} else ∅) := by
    have finish_ak : (D.step R ak) k2 = T k2 → (D.step R ak) ak = T ak → ∃ wk2 : List (Fin k),
          let V := D.evalFrom R wk2; (∀ j : Fin k, (j.val = 0 ∨ k - 3 < j.val ∨ j.val % 2 ≠ p2) → V j = T j) ∧
          (∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 3 → j.val % 2 = p2 → V j = if j.val ≤ k - 1 then {0} else ∅) := by
      intro hVk2 hVak; obtain ⟨hlt, _, _⟩ := prop21_step_letter_last hk R hVR
      refine ⟨[ak], fun j hj => ?_, fun j hj1 hjk hp => by
        dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; rw [hlt j (by omega)]; exact hRp2 j hj1 (by omega)⟩
      dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; by_cases hja : j = ak
      · rw [hja, hVak]
      · by_cases hjk2 : j = k2
        · rw [hjk2, hVk2]
        · have hne1 : j.val ≠ k - 1 := fun h => hja (Fin.ext (by dsimp [ak]; exact h))
          have hne2 : j.val ≠ k - 2 := fun h => hjk2 (Fin.ext (by dsimp [k2]; exact h))
          have hok := prop21_idx_case_parity hk j.isLt hp1 hp2_def hj hne1 hne2; rw [hlt j (by omega)]
          exact hR_lt_p1 j hok.1 hok.2
    rcases prop21_fin2_cases (T k2) (hT_ne_all k2) with hTk2_0 | hTk2_1 | hTk2_01
    · refine ⟨[], fun j hj => ?_, fun j hj1 _ hp => hRp2 j hj1 (by omega)⟩
      dsimp only [RS59DFA.evalFrom_nil]; by_cases hja : j = ak
      · rw [hja, hR_ak]; dsimp only [preLast]; simp [hTk2_0]
      · by_cases hjk2 : j = k2
        · rw [hjk2, hR_k2, hTk2_0]
        · have hne1 : j.val ≠ k - 1 := fun h => hja (Fin.ext (by dsimp [ak]; exact h))
          have hne2 : j.val ≠ k - 2 := fun h => hjk2 (Fin.ext (by dsimp [k2]; exact h))
          have hok := prop21_idx_case_parity hk j.isLt hp1 hp2_def hj hne1 hne2; exact hR_lt_p1 j hok.1 hok.2
    · have hno1_k3 : (1 : Fin 2) ∉ T k3 := by
        intro h1; have h0in := hV.accept_next (i := k - 3) (by omega) ⟨1, h1, rfl⟩
        rw [show (⟨k - 3 + 1, by omega⟩ : Fin k) = k2 from Fin.ext (by dsimp [k2]; omega), hTk2_1] at h0in
        exact absurd (show (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) from h0in) (by simp)
      obtain ⟨_, hk2_eq, hk1_eq⟩ := prop21_step_letter_last hk R hVR
      have hVk2 : (D.step R ak) k2 = {1} := by rw [hk2_eq, hR_k3, hR_k2]; simp [hno1_k3]
      exact finish_ak (hVk2.trans hTk2_1.symm) (by
        dsimp only [D, ak, k2] at hVk2; rw [hk1_eq, hVk2, hR_ak]; simp only [Finset.mem_singleton, ↓reduceIte]
        exact hpre_step (by rw [hTk2_1]; simp))
    · by_cases h1k3 : (1 : Fin 2) ∈ T k3
      · obtain ⟨_, hk2_eq, hk1_eq⟩ := prop21_step_letter_last hk R hVR
        have hVk2 : (D.step R ak) k2 = {0, 1} := by rw [hk2_eq, hR_k3, hR_k2]; simp only [h1k3, ↓reduceIte]; simp
        exact finish_ak (hVk2.trans hTk2_01.symm) (by
          dsimp only [D, ak, k2] at hVk2; rw [hk1_eq, hVk2, hR_ak]; simp only [prop21_one_mem_both, ↓reduceIte]
          exact hpre_step (by rw [hTk2_01]; simp))
      · have hTk3_0 : T k3 = {0} := by
          rcases prop21_fin2_cases (T k3) (hT_ne_all k3) with h0 | h1 | h01
          · exact h0
          · exact absurd (by rw [h1]; simp) h1k3
          · exact absurd (by rw [h01]; simp) h1k3
        have hk5 : 5 ≤ k := by
          by_contra hlt
          have hp1_1 : p1 = 1 := by omega
          have hk3_1 : k3 = ⟨1, by omega⟩ := Fin.ext (by dsimp [k3]; omega)
          rw [hk3_1, (hp1_props hp1_1).2.2] at hTk3_0; exact absurd hTk3_0 (by simp)
        let k4 : Fin k := ⟨k - 4, by omega⟩
        have hR_k4 : R k4 = {0} := by
          simpa [k4, show k - 4 ≤ k - 1 by omega] using hRp2 k4 (by dsimp [k4]; omega) (by dsimp [k4]; omega)
        refine ⟨[ak, k2, k2], ?_⟩
        dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; let V1 := D.step R ak; let V2 := D.step V1 k2
        have hVV1 := concatStepTuple_valid (by omega : 0 < k) _ hVR ak
        have hVV2 := concatStepTuple_valid (by omega : 0 < k) _ hVV1 k2
        obtain ⟨h1lt, h1k2, h1k1⟩ := prop21_step_letter_last hk R hVR
        obtain ⟨h2lt, h2m, h2a, h2gt⟩ := prop21_step_letter_gt1 hk V1 hVV1 k2 (by dsimp [k2]; omega)
          (by dsimp [k2]; omega)
        obtain ⟨h3lt, h3m, h3a, h3gt⟩ := prop21_step_letter_gt1 hk V2 hVV2 k2 (by dsimp [k2]; omega)
          (by dsimp [k2]; omega)
        have hma : (⟨k2.val - 1, by omega⟩ : Fin k) = k3 := Fin.ext (by dsimp [k2, k3]; omega)
        have hidx : (⟨(⟨k2.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) = k4 :=
          Fin.ext (by dsimp [k2, k4]; omega)
        have hV1_k2 : V1 k2 = {1} := by dsimp only [V1]; rw [h1k2, hR_k3, hR_k2]; simp [h1k3]
        have hV1_ak : V1 ak = T ak := by
          dsimp only [V1]; rw [h1k1]; dsimp only [V1, D, ak, k2] at hV1_k2; rw [hV1_k2, hR_ak]
          simp only [Finset.mem_singleton, ↓reduceIte]; exact hpre_step (by rw [hTk2_01]; simp)
        have hV1_k3 : V1 k3 = {0} := (h1lt k3 (by dsimp [k3]; omega)).trans (hR_k3.trans hTk3_0)
        have hV1_k4 : V1 k4 = {0} := (h1lt k4 (by dsimp [k4]; omega)).trans hR_k4
        have hV2_k3 : V2 k3 = {1} := by dsimp only [V2]; rw [← hma, h2m, hidx, hV1_k4, hma, hV1_k3]; simp
        have hV2_k2 : V2 k2 = {0, 1} := by
          dsimp only [V2]; rw [h2a, hma]; dsimp only [V2, D] at hV2_k3; rw [hV2_k3, hV1_k2]; simp
        have hV2_k4 : V2 k4 = {0} := (h2lt k4 (by dsimp [k2, k4]; omega)).trans hV1_k4
        have hV3_k3 : (D.step V2 k2) k3 = {0} := by rw [← hma, h3m, hidx, hV2_k4, hma, hV2_k3]; simp
        have hV3_k2 : (D.step V2 k2) k2 = {0, 1} := by dsimp only [D] at hV3_k3; rw [h3a, hma, hV3_k3, hV2_k2]; simp
        have hlt_all : ∀ j : Fin k, j.val < k - 3 → (D.step V2 k2) j = R j := fun j hjlt =>
          (h3lt j (by dsimp [k2]; omega)).trans ((h2lt j (by dsimp [k2]; omega)).trans (h1lt j (by omega)))
        refine ⟨fun j hj => ?_, fun j hj1 hjk hp => by
          rw [hlt_all j (by omega)]; exact hRp2 j hj1 (by omega)⟩
        by_cases hja : j = ak
        · rw [hja]; exact (h3gt ak (by dsimp [k2, ak]; omega)).trans
            ((h2gt ak (by dsimp [k2, ak]; omega)).trans hV1_ak)
        · by_cases hjk2 : j = k2
          · rw [hjk2, hV3_k2, hTk2_01]
          · by_cases hjk3 : j = k3
            · rw [hjk3, hV3_k3, hTk3_0]
            · have hne1 : j.val ≠ k - 1 := fun h => hja (Fin.ext (by dsimp [ak]; exact h))
              have hne2 : j.val ≠ k - 2 := fun h => hjk2 (Fin.ext (by dsimp [k2]; exact h))
              have hne3 : j.val ≠ k - 3 := fun h => hjk3 (Fin.ext (by dsimp [k3]; exact h))
              have hok := prop21_idx_case_parity hk j.isLt hp1 hp2_def hj hne1 hne2; rw [hlt_all j (by omega)]
              exact hR_lt_p1 j hok.1 hok.2
  obtain ⟨wk2, hVdone, hVtodo⟩ := hset_k2
  obtain ⟨wR2, hwR2⟩ := prop21_round2_loop hk T hV (k - 1) p2 (by omega) (fun j _ => hT_ne_all j)
    (fun j h => by omega) hp2_choice (k - 3) (le_refl _) (D.evalFrom R wk2)
    (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wk2 R hVR) hVdone hVtodo
  refine ⟨wL ++ wR1 ++ [aR] ++ wk2 ++ wR2, ?_⟩
  simpa [RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil, U1, W, R, D] using hwR2
private lemma prop21_reach_case2b {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (hV : P21V hk T)
    (p1 p2 : ℕ) (hp1 : p1 = 0 ∨ p1 = 1) (hp2_def : p2 = 1 - p1) (hlast_p2 : (k - 1) % 2 ≠ p1)
    (hp1_props : p1 = 1 → T ⟨0, by omega⟩ = {0} ∧ 1 ≤ k - 1 ∧ T ⟨1, by omega⟩ = {0, 1})
    (hp2_choice : (p2 = 0 → T ⟨0, by omega⟩ = {0}) ∧ (p2 = 1 → T ⟨0, by omega⟩ = {0} → T ⟨1, by omega⟩ ≠ {0, 1}))
    (hT_ne_all : ∀ j : Fin k, (T j).Nonempty) (U0 : P21T k) (hVU0 : P21V hk U0)
    (hU0_0 : U0 ⟨0, by omega⟩ = if p1 = 1 then {0} else T ⟨0, by omega⟩)
    (hU0_all0 : ∀ j : Fin k, 1 ≤ j.val → U0 j = {0}) :
    ∃ w : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom U0 w = T := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let ak : Fin k := ⟨k - 1, by omega⟩
  let k2 : Fin k := ⟨k - 2, by omega⟩
  let k3 : Fin k := ⟨k - 3, by omega⟩
  let preK2 : Finset (Fin 2) :=
    if T ak = {0} then T k2 else if T ak = {1} then {1} else if T k2 = {0, 1} then {0, 1} else {0}
  let postLast : List (Fin k) :=
    if T ak = {0} then [] else if T ak = {1} then [ak] else if T k2 = {0} then [ak, ak] else [ak]
  have hpre_ne : preK2.Nonempty := by dsimp only [preK2]; split_ifs <;> [exact hT_ne_all k2; simp; simp; simp]
  obtain ⟨wR1, hW0, hW1, hWlast, hWlt, hWge, hWoth, hWne, _⟩ := prop21_r1_prep_and_loop hk T (k - 1)
    (k - 2) p1 (by omega) (by omega) (le_refl _) (by omega) hp1 (fun _ => by omega)
    (fun j _ => hT_ne_all j) {0} (fun _ => by simp) (fun h => by omega) (fun _ _ => Or.inr rfl)
    U0 hVU0 hU0_0 (fun j hj1 _ => by simpa [show j.val ≤ k - 1 by omega] using hU0_all0 j hj1)
    (hU0_all0 ak (by dsimp [ak]; omega))
  let W := D.evalFrom U0 wR1; have hVW := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wR1 U0 hVU0
  have hW_last : W ak = {0} := hWlast; have hW_k2 : W k2 = {0} := by
    change (D.evalFrom U0 wR1) k2 = {0}
    simpa [k2, show k - 2 ≤ k - 1 by omega] using hWge k2 (le_refl _) (le_refl _) (by dsimp [k2]; omega)
  have hW_k3 : W k3 = {0} := by
    change (D.evalFrom U0 wR1) k3 = {0}
    simpa [k3, show k - 3 ≤ k - 1 by omega]
      using hWoth k3 (by dsimp [k3]; omega) (by dsimp [k3]; omega) (by dsimp [k3]; omega)
  have hset_pre : ∃ wpre : List (Fin k),
      let P := D.evalFrom W wpre; P ⟨0, by omega⟩ = (if p1 = 1 then {1} else T ⟨0, by omega⟩) ∧
      (p1 = 1 → P ⟨1, by omega⟩ = {0, 1}) ∧
      (∀ j : Fin k, 2 ≤ j.val → j.val < k - 2 → j.val % 2 = p1 → P j = T j) ∧
      P k2 = preK2 ∧ (∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 1 → (P j).Nonempty) := by
    rcases prop21_fin2_cases preK2 hpre_ne with hp0 | hp1' | hp01
    · exact ⟨[], hW0, hW1, hWlt, hp0 ▸ hW_k2, hWne⟩
    · obtain ⟨hlt, hk2_eq, hk1_eq⟩ := prop21_step_letter_last hk W hVW
      have hPk2 : (D.step W ak) k2 = {1} := by rw [hk2_eq, hW_k3, hW_k2]; simp
      have hPak : (D.step W ak) ak = {0, 1} := by dsimp only [D, ak, k2] at hPk2; rw [hk1_eq, hPk2, hW_last]; simp
      refine ⟨[ak], (hlt ⟨0, by omega⟩ (by dsimp; omega)).trans hW0,
        fun h => (hlt ⟨1, by omega⟩ (by dsimp; omega)).trans (hW1 h),
        fun j hj2 hjlt hp => (hlt j hjlt).trans (hWlt j hj2 hjlt hp), hPk2.trans hp1'.symm,
        fun j hj1 hjm => ?_⟩
      dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; by_cases hjlt : j.val < k - 2
      · rw [hlt j hjlt]; exact hWne j hj1 hjm
      · by_cases hjk2 : j = k2
        · rw [hjk2, hPk2]; simp
        · have : j.val ≠ k - 2 := fun h => hjk2 (Fin.ext (by dsimp [k2]; exact h))
          rw [show j = ak from Fin.ext (by dsimp [ak]; omega), hPak]; simp
    · let V1 := D.step W k2; have hVV1 := concatStepTuple_valid (by omega : 0 < k) _ hVW k2
      obtain ⟨h1lt, h1m, h1a, h1gt⟩ := prop21_step_letter_gt1 hk W hVW k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega)
      obtain ⟨h2lt, h2k2, h2k1⟩ := prop21_step_letter_last hk V1 hVV1
      have hma : (⟨k2.val - 1, by omega⟩ : Fin k) = k3 := Fin.ext (by dsimp [k2, k3]; omega)
      have hV1_k3_1 : (1 : Fin 2) ∈ V1 k3 := by
        have hWma : W ⟨k2.val - 1, by omega⟩ = {0} := hma.symm ▸ hW_k3
        dsimp only [V1]; rw [← hma, h1m, hWma]; split_ifs <;> simp
      have hV1_k2 : V1 k2 = {0} := by
        have h1_in : (1 : Fin 2) ∈ (concatSubsetDFA (by omega : 0 < k)
            (prop21WitnessDFA k (by omega))).step W k2 k3 := hV1_k3_1
        dsimp only [V1]; rw [h1a, hma, hW_k2]; simp only [h1_in, ↓reduceIte]; simp
      have hV1_ak : V1 ak = {0} := (h1gt ak (by dsimp [k2, ak]; omega)).trans hW_last
      have hV2_k2 : (D.step V1 ak) k2 = {0, 1} := by
        have h1_in : (1 : Fin 2) ∈ V1 ⟨k - 3, by omega⟩ := hV1_k3_1
        rw [h2k2, hV1_k2]; simp only [h1_in, ↓reduceIte]; simp
      have hV2_ak : (D.step V1 ak) ak = {0, 1} := by dsimp only [D, ak, k2] at hV2_k2; rw [h2k1, hV2_k2, hV1_ak]; simp
      refine ⟨[k2, ak],
        (h2lt ⟨0, by omega⟩ (by dsimp; omega)).trans ((h1lt ⟨0, by omega⟩ (by dsimp [k2]; omega)).trans hW0),
        fun h => by
          have hk5 : 5 ≤ k := by omega
          exact (h2lt ⟨1, by omega⟩ (by dsimp; omega)).trans ((h1lt ⟨1, by omega⟩
            (by dsimp [k2]; omega)).trans (hW1 h)),
        fun j hj2 hjlt hp => by
          have hjlt3 : j.val < k - 3 := by omega
          exact (h2lt j (by omega)).trans ((h1lt j (by dsimp [k2]; omega)).trans (hWlt j hj2 hjlt hp)),
        hV2_k2.trans hp01.symm, fun j hj1 hjm => ?_⟩
      dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; by_cases hjlt3 : j.val < k - 3
      · exact ((h2lt j (by omega)).trans (h1lt j (by dsimp [k2]; omega))).symm ▸ hWne j hj1 hjm
      · by_cases hjk3 : j = k3
        · rw [hjk3, h2lt k3 (by dsimp [k3]; omega)]; exact ⟨1, hV1_k3_1⟩
        · by_cases hjk2 : j = k2
          · rw [hjk2, hV2_k2]; simp
          · have : j.val ≠ k - 3 := fun h => hjk3 (Fin.ext (by dsimp [k3]; exact h))
            have : j.val ≠ k - 2 := fun h => hjk2 (Fin.ext (by dsimp [k2]; exact h))
            rw [show j = ak from Fin.ext (by dsimp [ak]; omega), hV2_ak]; simp
  obtain ⟨wpre, hP0, hP1, hPlt, hPk2, hPne⟩ := hset_pre; let P := D.evalFrom W wpre
  have hVP := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wpre W hVW
  let aR : Fin k := if p1 = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let R := D.step P aR; have hVR := concatStepTuple_valid (by omega : 0 < k) _ hVP aR
  obtain ⟨hR0, hR1, hRp1, hRp2⟩ := prop21_apply_reset hk (k - 1) p1 hp1 (T ⟨0, by omega⟩)
    P R hVP rfl hP0 hP1 hPne (fun j hj => by omega)
  have hR_k2 : R k2 = preK2 := (hRp1 k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega)).trans hPk2
  have hR_k3 : R k3 = {0} := by
    simpa [k3, show k - 3 ≤ k - 1 by omega] using hRp2 k3 (by dsimp [k3]; omega) (by dsimp [k3]; omega)
  have hR_ak : R ak = {0} := by
    simpa [ak, show k - 1 ≤ k - 1 by omega] using hRp2 ak (by dsimp [ak]; omega) (by dsimp [ak]; omega)
  have hpost : (∀ j : Fin k, j.val < k - 2 → (D.evalFrom R postLast) j = R j) ∧
      (D.evalFrom R postLast) k2 = T k2 ∧ (D.evalFrom R postLast) ak = T ak := by
    rcases prop21_fin2_cases (T ak) (hT_ne_all ak) with hTak0 | hTak1 | hTak01
    · have hpre : preK2 = T k2 := by dsimp only [preK2]; simp [hTak0]
      have hpl : postLast = [] := by dsimp only [postLast]; simp [hTak0]
      rw [hpl, RS59DFA.evalFrom_nil]; exact ⟨fun _ _ => rfl, hR_k2.trans hpre, hR_ak.trans hTak0.symm⟩
    · have hTk2_0 : T k2 = {0} := by
        have hno1 : (1 : Fin 2) ∉ T k2 := by
          intro h1; have h0in := hV.accept_next (i := k - 2) (by omega) ⟨1, h1, rfl⟩
          rw [show (⟨k - 2 + 1, by omega⟩ : Fin k) = ak from Fin.ext (by dsimp [ak]; omega), hTak1] at h0in
          exact absurd (show (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) from h0in) (by simp)
        rcases prop21_fin2_cases (T k2) (hT_ne_all k2) with h0 | h1 | h01
        · exact h0
        · exact absurd (by rw [h1]; simp) hno1
        · exact absurd (by rw [h01]; simp) hno1
      have hpre : preK2 = {1} := by dsimp only [preK2]; simp [hTak1]
      have hpl : postLast = [ak] := by dsimp only [postLast]; simp [hTak1]
      rw [hpl, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      obtain ⟨hlt, hk2_eq, hk1_eq⟩ := prop21_step_letter_last hk R hVR
      have hVk2 : (D.step R ak) k2 = {0} := by rw [hk2_eq, hR_k3, hR_k2, hpre]; simp
      exact ⟨hlt, hVk2.trans hTk2_0.symm, by dsimp only [D, ak, k2] at hVk2; rw [hk1_eq, hVk2, hR_ak, hTak1]; simp⟩
    · have hne0 : T ak ≠ {0} := by rw [hTak01]; simp
      have hne1 : T ak ≠ {1} := by rw [hTak01]; simp
      rcases prop21_fin2_cases (T k2) (hT_ne_all k2) with hTk2_0 | hTk2_1 | hTk2_01
      · have hpre : preK2 = {0} := by dsimp only [preK2]; simp [hne0, hne1, hTk2_0]
        have hpl : postLast = [ak, ak] := by dsimp only [postLast]; simp [hne0, hne1, hTk2_0]
        rw [hpl, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; let V1 := D.step R ak
        have hVV1 := concatStepTuple_valid (by omega : 0 < k) _ hVR ak
        obtain ⟨h1lt, h1k2, h1k1⟩ := prop21_step_letter_last hk R hVR
        obtain ⟨h2lt, h2k2, h2k1⟩ := prop21_step_letter_last hk V1 hVV1
        have hV1_k2 : V1 k2 = {1} := by dsimp only [V1]; rw [h1k2, hR_k3, hR_k2, hpre]; simp
        have hV1_ak : V1 ak = {0, 1} := by
          dsimp only [V1]; rw [h1k1]; dsimp only [V1, D, ak, k2] at hV1_k2; rw [hV1_k2, hR_ak]; simp
        have hV1_k3 : V1 k3 = {0} := (h1lt k3 (by dsimp [k3]; omega)).trans hR_k3
        have hV2_k2 : (D.step V1 ak) k2 = {0} := by rw [h2k2, hV1_k3, hV1_k2]; simp
        exact ⟨fun j hj => (h2lt j hj).trans (h1lt j hj), hV2_k2.trans hTk2_0.symm, by
          dsimp only [D, ak, k2] at hV2_k2; rw [h2k1, hV2_k2, hV1_ak, hTak01]; simp⟩
      · have hne01 : T k2 ≠ {0, 1} := by rw [hTk2_1]; simp
        have hne0' : T k2 ≠ {0} := by rw [hTk2_1]; simp
        have hpre : preK2 = {0} := by dsimp only [preK2]; simp [hne0, hne1, hne01]
        have hpl : postLast = [ak] := by dsimp only [postLast]; simp [hne0, hne1, hne0']
        rw [hpl, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
        obtain ⟨hlt, hk2_eq, hk1_eq⟩ := prop21_step_letter_last hk R hVR
        have hVk2 : (D.step R ak) k2 = {1} := by rw [hk2_eq, hR_k3, hR_k2, hpre]; simp
        exact ⟨hlt, hVk2.trans hTk2_1.symm, by dsimp only [D, ak, k2] at hVk2; rw [hk1_eq, hVk2, hR_ak, hTak01]; simp⟩
      · have hne0' : T k2 ≠ {0} := by rw [hTk2_01]; simp
        have hpre : preK2 = {0, 1} := by dsimp only [preK2]; simp [hne0, hne1, hTk2_01]
        have hpl : postLast = [ak] := by dsimp only [postLast]; simp [hne0, hne1, hne0']
        rw [hpl, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
        obtain ⟨hlt, hk2_eq, hk1_eq⟩ := prop21_step_letter_last hk R hVR
        have hVk2 : (D.step R ak) k2 = {0, 1} := by rw [hk2_eq, hR_k3, hR_k2, hpre]; simp
        exact ⟨hlt, hVk2.trans hTk2_01.symm, by dsimp only [D, ak, k2] at hVk2; rw [hk1_eq, hVk2, hR_ak, hTak01]; simp⟩
  let V := D.evalFrom R postLast; have hVV := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ postLast R hVR
  have hVdone : ∀ j : Fin k, (j.val = 0 ∨ k - 3 < j.val ∨ j.val % 2 ≠ p2) → V j = T j := by
    intro j hj; by_cases hja : j = ak
    · rw [hja]; exact hpost.2.2
    · by_cases hjk2 : j = k2
      · rw [hjk2]; exact hpost.2.1
      · have hne1 : j.val ≠ k - 1 := fun h => hja (Fin.ext (by dsimp [ak]; exact h))
        have hne2 : j.val ≠ k - 2 := fun h => hjk2 (Fin.ext (by dsimp [k2]; exact h))
        have hok := prop21_idx_case_parity hk j.isLt hp1 hp2_def hj hne1 hne2
        dsimp only [V]; rw [hpost.1 j (by omega)]; by_cases hj0 : j.val = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hR0]; rcases hp1 with rfl | rfl <;> simp [hp1_props]
        · by_cases hj1 : j.val = 1
          · have hp1' : p1 = 1 := prop21_idx_one_p1 hk hp1 hp2_def (hj1 ▸ hj)
            rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, hR1 hp1', (hp1_props hp1').2.2]
          · have hjp1 : j.val % 2 = p1 := hok.1.resolve_left hj0
            exact (hRp1 j (by omega) hjp1).trans (hPlt j (by omega) (by omega) hjp1)
  obtain ⟨wR2, hwR2⟩ := prop21_round2_loop hk T hV (k - 1) p2 (by omega) (fun j _ => hT_ne_all j)
    (fun j h => by omega) hp2_choice (k - 3) (le_refl _) V hVV hVdone (fun j hj1 hjk hp => by
      dsimp only [V]; rw [hpost.1 j (by omega)]; exact hRp2 j hj1 (by omega))
  refine ⟨wR1 ++ wpre ++ [aR] ++ postLast ++ wR2, ?_⟩
  simpa [RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil, W, P, R, V, D] using hwR2
private lemma prop21_all_valid_reachable {k : ℕ} (hk : 4 ≤ k) (T : P21T k) (hV : P21V hk T) :
    ∃ w : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).eval w = T := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))
  let Sne : Finset (Fin k) := Finset.univ.filter (fun j => (T j).Nonempty)
  have hSne_ne : Sne.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.card_pos.mp (by rw [hV.head_card]; omega)⟩⟩
  let mFin := Sne.max' hSne_ne; let m := mFin.val; have hm_lt : m < k := mFin.isLt
  have hT_emp : ∀ j : Fin k, m < j.val → T j = ∅ := by
    intro j hj; by_contra hne; have hle : j.val ≤ m := Finset.le_max' Sne j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    omega
  have hT_ne : ∀ j : Fin k, j.val ≤ m → (T j).Nonempty := by
    intro j hj; by_contra hnot; have hem : T j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    have hprop : ∀ d : ℕ, (hd : j.val + d < k) → T ⟨j.val + d, hd⟩ = ∅ := by
      intro d; induction d with
      | zero => intro _; simpa using hem
      | succ d ihd => intro hd; exact hV.empty_next hd (ihd (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    have hmem_m : (T mFin).Nonempty := (Finset.mem_filter.mp (Finset.max'_mem Sne hSne_ne)).2
    rw [show mFin = ⟨j.val + d, by omega⟩ from Fin.ext hd, hprop d (by omega)] at hmem_m
    exact Finset.not_nonempty_empty hmem_m
  have hT0_cases : T ⟨0, by omega⟩ = {0} ∨ T ⟨0, by omega⟩ = {1} := by
    obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp hV.head_card; rcases (by omega : q₀.val = 0 ∨ q₀.val = 1) with h0 | h1
    · left; rw [hq₀, show q₀ = 0 from Fin.ext h0]
    · right; rw [hq₀, show q₀ = 1 from Fin.ext h1]
  let p1 : ℕ := if T ⟨0, by omega⟩ = {0} ∧ 1 ≤ m ∧ T ⟨1, by omega⟩ = {0, 1} then 1 else 0
  let p2 : ℕ := 1 - p1; have hp1_range : p1 = 0 ∨ p1 = 1 := by dsimp only [p1]; split_ifs <;> [right; left] <;> rfl
  have hp1_props : p1 = 1 → T ⟨0, by omega⟩ = {0} ∧ 1 ≤ m ∧ T ⟨1, by omega⟩ = {0, 1} := by
    intro h; dsimp only [p1] at h; split_ifs at h with hc; exact hc
  have hp2_choice : (p2 = 0 → T ⟨0, by omega⟩ = {0}) ∧
      (p2 = 1 → T ⟨0, by omega⟩ = {0} → T ⟨1, by omega⟩ ≠ {0, 1}) := by
    constructor
    · intro hp2; exact (hp1_props (by omega)).1
    · intro hp2 hT0 hT1
      have hp1_0 : p1 = 0 := by omega
      dsimp only [p1] at hp1_0; by_cases hm1 : 1 ≤ m
      · simp [hT0, hm1, hT1] at hp1_0
      · rw [hT_emp ⟨1, by omega⟩ (by dsimp; omega)] at hT1; exact absurd hT1 (by simp)
  have prep_Z0 : ∀ (Z : P21T k), P21V hk Z → (∀ j : Fin k, Z j = if j.val ≤ m then {0} else ∅) → ∃ w0 : List (Fin k),
        let U := D.evalFrom Z w0; U ⟨0, by omega⟩ = (if p1 = 1 then {0} else T ⟨0, by omega⟩) ∧
        (∀ j : Fin k, 1 ≤ j.val → U j = if j.val ≤ m then {0} else ∅) := by
    intro Z hVZ hZ; by_cases hflip : p1 = 0 ∧ T ⟨0, by omega⟩ = {1}
    · refine ⟨[⟨0, by omega⟩], ?_, fun j hj1 => ?_⟩
      · simp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil, show p1 ≠ 1 by omega, ↓reduceIte, hflip.2]
        rw [(prop21_step_letter_0 hk Z hVZ).1, hZ ⟨0, by omega⟩]; simp
      · dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
        obtain ⟨h10, h11, h1e, h1o⟩ := prop21_step_letter_0 hk Z hVZ
        have h10' : (D.step Z ⟨0, by omega⟩) ⟨0, by omega⟩ = {1} := by rw [h10, hZ ⟨0, by omega⟩]; simp
        by_cases hj1' : j.val = 1
        · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1', h11, h10', hZ ⟨1, by omega⟩]; have hm1 : 1 ≤ m := by
            by_contra hlt
            have := prop21_no1_of_next_empty hk hV (j := ⟨0, by omega⟩) (by dsimp; omega)
              (hT_emp ⟨1, by omega⟩ (by dsimp; omega))
            exact this (by rw [hflip.2]; simp)
          simp [hm1]
        · by_cases hje : j.val % 2 = 0
          · rw [h1e j hj1 hje, hZ j, hZ ⟨j.val - 1, by omega⟩]; by_cases hjm : j.val ≤ m
            · simp [hjm]
            · by_cases hjm1 : j.val - 1 ≤ m <;> simp [hjm, hjm1]
          · rw [h1o j (by omega) (by omega), hZ j]
    · refine ⟨[], ?_, fun j _ => by simpa [RS59DFA.evalFrom_nil] using hZ j⟩
      rw [RS59DFA.evalFrom_nil, hZ ⟨0, by omega⟩]; simp only [Nat.zero_le, ↓reduceIte]
      rcases hp1_range with hp0 | hp1'
      · simp only [hp0, zero_ne_one, ↓reduceIte]; rcases hT0_cases with h0 | h1
        · exact h0.symm
        · exact absurd ⟨hp0, h1⟩ hflip
      · simp [hp1']
  obtain ⟨wZ, hwZ⟩ := prop21_reach_prefix_zeros hk m hm_lt; let Z : P21T k := fun j => if j.val ≤ m then {0} else ∅
  have hVZ : P21V hk Z := by
    have hZeq : D.eval wZ = Z := hwZ; rw [← hZeq]; exact concatSubsetDFA_eval_valid (by omega : 0 < k) _ wZ
  by_cases hm0 : m = 0
  · have hT0 : T ⟨0, by omega⟩ = {0} := prop21_eq_zero_of_next_empty hk hV (j := ⟨0, by omega⟩) (by dsimp; omega)
        (hT_ne ⟨0, by omega⟩ (Nat.zero_le m)) (hT_emp ⟨1, by omega⟩ (by dsimp; omega))
    refine ⟨wZ, hwZ.trans ?_⟩
    funext j; by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hT0]; simp [hm0]
    · simp only [show ¬ (j.val ≤ m) by omega, ↓reduceIte]; exact (hT_emp j (by omega)).symm
  · by_cases hm_lt_last : m < k - 1
    · -- Case 1: 1 ≤ m ≤ k - 2
      have hm2_p1 : p1 = 1 → 2 ≤ m := by
        intro hp1'; by_contra hlt; have := prop21_no1_of_next_empty hk hV (j := ⟨1, by omega⟩) (by dsimp; omega)
          (hT_emp ⟨2, by omega⟩ (by dsimp; omega))
        exact this (by rw [(hp1_props hp1').2.2]; simp)
      obtain ⟨w0, hU0_0, hU0_ge1⟩ := prep_Z0 Z hVZ (fun _ => rfl); let U0 := D.evalFrom Z w0
      have hVU0 := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ w0 Z hVZ
      obtain ⟨wR1, hW0, hW1, _, hWlt, _, _, hWne, hWemp⟩ := prop21_r1_prep_and_loop hk T m m p1
        hm_lt (le_refl m) (by omega) (by omega) hp1_range hm2_p1 hT_ne ∅ (fun h => by omega)
        (fun _ => rfl) (fun _ h => by omega) U0 hVU0 hU0_0 (fun j hj1 _ => hU0_ge1 j hj1)
        (by simpa [show ¬ (k - 1 ≤ m) by omega] using hU0_ge1 ⟨k - 1, by omega⟩ (by dsimp; omega))
      let W := D.evalFrom U0 wR1; have hVW := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ wR1 U0 hVU0
      let aR : Fin k := if p1 = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      let R := D.step W aR; have hVR := concatStepTuple_valid (by omega : 0 < k) _ hVW aR
      obtain ⟨hR0, hR1, hRp1, hRp2⟩ := prop21_apply_reset hk m p1 hp1_range (T ⟨0, by omega⟩)
        W R hVW rfl hW0 hW1 hWne hWemp
      have hR_done : ∀ j : Fin k, (j.val = 0 ∨ k - 3 < j.val ∨ j.val % 2 ≠ p2) → R j = T j := by
        intro j hj; by_cases hj0 : j.val = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hR0]; rcases hp1_range with hp0 | hp1'
          · simp [hp0]
          · simp [hp1', (hp1_props hp1').1]
        · by_cases hjm : m < j.val
          · rw [hT_emp j hjm]; by_cases hjp : j.val % 2 = p1
            · by_cases hj1 : j.val = 1
              · omega
              · exact (hRp1 j (by omega) hjp).trans (hWemp j hjm)
            · simpa [show ¬ (j.val ≤ m) by omega] using hRp2 j (by omega) hjp
          · by_cases hj1 : j.val = 1
            · have hp1' : p1 = 1 := by rcases hj with h0 | hgt | hne <;> omega
              rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, hR1 hp1', (hp1_props hp1').2.2]
            · by_cases hjp : j.val % 2 = p1
              · rw [hRp1 j (by omega) hjp]; by_cases hjltm : j.val < m
                · exact hWlt j (by omega) hjltm hjp
                · have hW_m0 := prop21_eq_zero_of_next_empty hk hVW (j := j) (by omega)
                    (hWne j (by omega) (by omega)) (hWemp ⟨j.val + 1, by omega⟩ (by dsimp; omega))
                  have hT_m0 := prop21_eq_zero_of_next_empty hk hV (j := j) (by omega)
                    (hT_ne j (by omega)) (hT_emp ⟨j.val + 1, by omega⟩ (by dsimp; omega))
                  dsimp only [W]; rw [hW_m0, hT_m0]
              · have hjeq : j.val = k - 2 := by rcases hj with h0 | hgt | hne <;> omega
                rw [hRp2 j (by omega) hjp]; simp only [show j.val ≤ m by omega, ↓reduceIte]
                exact (prop21_eq_zero_of_next_empty hk hV (j := j) (by omega)
                  (hT_ne j (by omega)) (hT_emp ⟨j.val + 1, by omega⟩ (by dsimp; omega))).symm
      obtain ⟨wR2, hwR2⟩ := prop21_round2_loop hk T hV m p2 hm_lt hT_ne hT_emp hp2_choice
        (k - 3) (le_refl _) R hVR hR_done (fun j hj1 _ hp => hRp2 j hj1 (by omega))
      refine ⟨wZ ++ w0 ++ wR1 ++ [aR] ++ wR2, ?_⟩
      rw [RS59DFA.eval, List.append_assoc, List.append_assoc, List.append_assoc,
        rs59_evalFrom_append, ← RS59DFA.eval, hwZ,
        rs59_evalFrom_append, rs59_evalFrom_append, rs59_evalFrom_append]
      simpa [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil, U0, W, R, D] using hwR2
    · -- Case 2: m = k - 1 (all components nonempty!)
      have hm_eq : m = k - 1 := by omega
      have hT_ne_all : ∀ j : Fin k, (T j).Nonempty := fun j => hT_ne j (by omega)
      obtain ⟨w0, hU0_0, hU0_ge1⟩ := prep_Z0 Z hVZ (fun _ => rfl); let U0 := D.evalFrom Z w0
      have hVU0 := concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ w0 Z hVZ
      have hU0_all0 : ∀ j : Fin k, 1 ≤ j.val → U0 j = {0} := fun j hj1 => by
        simpa [show j.val ≤ m by omega] using hU0_ge1 j hj1
      have hp1_props' : p1 = 1 → T ⟨0, by omega⟩ = {0} ∧ 1 ≤ k - 1 ∧ T ⟨1, by omega⟩ = {0, 1} :=
        fun h => by obtain ⟨h0, h1, h2⟩ := hp1_props h; exact ⟨h0, by omega, h2⟩
      by_cases hlast_p1 : (k - 1) % 2 = p1
      · obtain ⟨w2, hw2⟩ := prop21_reach_case2a hk T hV p1 p2 hp1_range rfl hlast_p1
          hp1_props' hp2_choice hT_ne_all U0 hVU0 hU0_0 hU0_all0
        refine ⟨wZ ++ w0 ++ w2, ?_⟩
        rw [RS59DFA.eval, List.append_assoc, rs59_evalFrom_append, ← RS59DFA.eval, hwZ,
          rs59_evalFrom_append]; exact hw2
      · obtain ⟨w2, hw2⟩ := prop21_reach_case2b hk T hV p1 p2 hp1_range rfl hlast_p1
          hp1_props' hp2_choice hT_ne_all U0 hVU0 hU0_0 hU0_all0
        refine ⟨wZ ++ w0 ++ w2, ?_⟩
        rw [RS59DFA.eval, List.append_assoc, rs59_evalFrom_append, ← RS59DFA.eval, hwZ,
          rs59_evalFrom_append]; exact hw2
private lemma prop21_accept_concat_iff {k : ℕ} (hk : 4 ≤ k) (T : P21T k) :
    (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).accept T = true ↔
    (1 : Fin 2) ∈ T ⟨k - 1, by omega⟩ := by
  simp only [concatSubsetDFA, decide_eq_true_eq]; constructor
  · rintro ⟨q, hq, ha⟩; rw [prop21_accept_iff] at ha; exact ha ▸ hq
  · intro h1; exact ⟨1, h1, rfl⟩
private lemma prop21_sep_last {k : ℕ} (hk : 4 ≤ k) {T₁ T₂ : P21T k} (hV1 : P21V hk T₁) (hV2 : P21V hk T₂)
    (hne : T₁ ⟨k - 1, by omega⟩ ≠ T₂ ⟨k - 1, by omega⟩) :
    ∃ z : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).accept
    ((concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom T₁ z) ≠
    (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).accept
    ((concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom T₂ z) := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega)); let ak : Fin k := ⟨k - 1, by omega⟩
  by_cases h1diff : ((1 : Fin 2) ∈ T₁ ak) ≠ ((1 : Fin 2) ∈ T₂ ak)
  · refine ⟨[], ?_⟩
    intro heq; have hiff : D.accept T₁ = true ↔ D.accept T₂ = true := by
      simpa [RS59DFA.evalFrom_nil, D] using congrArg (· = true) heq
    rw [prop21_accept_concat_iff hk, prop21_accept_concat_iff hk] at hiff; exact h1diff (propext hiff)
  · have h0diff : ((0 : Fin 2) ∈ T₁ ak) ≠ ((0 : Fin 2) ∈ T₂ ak) := by
      intro h0eq; apply hne; ext q; rcases (by omega : q.val = 0 ∨ q.val = 1) with hq0 | hq1
      · rw [show q = 0 from Fin.ext hq0]; exact eq_iff_iff.mp h0eq
      · rw [show q = 1 from Fin.ext hq1]; exact eq_iff_iff.mp (Classical.not_not.mp h1diff)
    refine ⟨[ak], ?_⟩
    intro heq; have hiff : D.accept (D.step T₁ ak) = true ↔ D.accept (D.step T₂ ak) = true := by
      simpa [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil] using congrArg (· = true) heq
    rw [prop21_accept_concat_iff hk, prop21_accept_concat_iff hk] at hiff; have h1_step : ∀ (T : P21T k), P21V hk T →
        ((1 : Fin 2) ∈ (D.step T ak) ak ↔ (0 : Fin 2) ∈ T ak) := by
      intro T hV; rw [(prop21_step_letter_last hk T hV).2.2]; split_ifs
      · simp only [Finset.mem_insert, show (1 : Fin 2) ≠ 0 by decide, false_or]; exact (prop21_mem_swap_iff (T ak)).1
      · exact (prop21_mem_swap_iff (T ak)).1
    rw [h1_step T₁ hV1, h1_step T₂ hV2] at hiff; exact h0diff (propext hiff)
private lemma prop21_valid_distinguishable {k : ℕ} (hk : 4 ≤ k) (T₁ T₂ : P21T k) (hV1 : P21V hk T₁) (hV2 : P21V hk T₂)
    (hne : T₁ ≠ T₂) : ∃ z : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).accept
    ((concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom T₁ z) ≠
    (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).accept
    ((concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom T₂ z) := by
  let D := concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))
  have push_step : ∀ (U₁ U₂ : P21T k) (i : Fin k), P21V hk U₁ → P21V hk U₂ → i.val + 1 < k → U₁ i ≠ U₂ i →
      ∃ w : List (Fin k), ∃ j : Fin k, i.val < j.val ∧ (D.evalFrom U₁ w) j ≠ (D.evalFrom U₂ w) j := by
    intro U₁ U₂ i hVU1 hVU2 hil hnei; by_cases hi0 : i.val = 0
    · -- i = 0: singletons {0} vs {1}; [1, 2] puts 0 ∈ W[1] iff 1 ∈ U[0]!
      have heq0 : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq0] at hnei ⊢
      have h1diff : ((1 : Fin 2) ∈ U₁ ⟨0, by omega⟩) ≠ ((1 : Fin 2) ∈ U₂ ⟨0, by omega⟩) := by
        intro heq; obtain ⟨q1, hq1⟩ := Finset.card_eq_one.mp hVU1.head_card
        obtain ⟨q2, hq2⟩ := Finset.card_eq_one.mp hVU2.head_card; apply hnei; rw [hq1, hq2]; congr 1
        rcases (by omega : q1.val = 0 ∨ q1.val = 1) with h10 | h11 <;>
          rcases (by omega : q2.val = 0 ∨ q2.val = 1) with h20 | h21
        · exact Fin.ext (h10.trans h20.symm)
        · exfalso; have hiff := eq_iff_iff.mp heq
          rw [hq1, hq2, show q1 = 0 from Fin.ext h10, show q2 = 1 from Fin.ext h21] at hiff
          exact absurd (hiff.mpr (by simp)) (by simp)
        · exfalso; have hiff := eq_iff_iff.mp heq
          rw [hq1, hq2, show q1 = 1 from Fin.ext h11, show q2 = 0 from Fin.ext h20] at hiff
          exact absurd (hiff.mp (by simp)) (by simp)
        · exact Fin.ext (h11.trans h21.symm)
      refine ⟨[⟨1, by omega⟩, ⟨2, by omega⟩], ⟨1, by omega⟩, by dsimp; omega, ?_⟩
      have h0_in : ∀ (U : P21T k), P21V hk U →
          ((0 : Fin 2) ∈ (D.evalFrom U [⟨1, by omega⟩, ⟨2, by omega⟩]) ⟨1, by omega⟩ ↔
            (1 : Fin 2) ∈ U ⟨0, by omega⟩) := by
        intro U hVU; dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]; let V := D.step U ⟨1, by omega⟩
        have hVV := concatStepTuple_valid (by omega : 0 < k) _ hVU ⟨1, by omega⟩
        obtain ⟨h10, h1o, _⟩ := prop21_step_letter_1 hk U hVU
        obtain ⟨_, h2m, _, _⟩ := prop21_step_letter_gt1 hk V hVV ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hV1 : V ⟨1, by omega⟩ = {0} ∨ V ⟨1, by omega⟩ = ∅ := by
          dsimp only [V]; rw [h1o ⟨1, by omega⟩ (by dsimp; omega) rfl]; split_ifs <;> [left; right] <;> rfl
        have hstep1 : (D.step V ⟨2, by omega⟩) ⟨1, by omega⟩ = if (1 : Fin 2) ∈ U ⟨0, by omega⟩ then
              insert (0 : Fin 2) ((V ⟨1, by omega⟩).image (finCycleStep 2 Nat.zero_lt_two))
            else (V ⟨1, by omega⟩).image (finCycleStep 2 Nat.zero_lt_two) := by
          have hV0 : V ⟨0, by omega⟩ = U ⟨0, by omega⟩ := h10
          have h0eq : (⟨(⟨(⟨2, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
              ⟨0, by omega⟩ := rfl
          rw [show (⟨1, by omega⟩ : Fin k) = ⟨(⟨2, by omega⟩ : Fin k).val - 1, by omega⟩ from rfl, h2m, h0eq, hV0]
        rw [hstep1]; rcases hV1 with hV1 | hV1 <;> rw [hV1] <;> split_ifs <;> simp [*]
      intro heq; have hiff := congrArg (fun S => (0 : Fin 2) ∈ S) heq
      rw [h0_in U₁ hVU1, h0_in U₂ hVU2] at hiff; exact h1diff hiff
    · by_cases hi2 : i.val + 2 < k
      · -- 1 ≤ i ≤ k - 3:
        let ri1 : Fin k := prop21ResetLetter k (by omega) ⟨i.val + 1, by omega⟩
        let a2 : Fin k := ⟨i.val + 2, hi2⟩
        have from_one : ∀ (A₁ A₂ : P21T k), P21V hk A₁ → P21V hk A₂ → ((1 : Fin 2) ∈ A₁ i) ≠ ((1 : Fin 2) ∈ A₂ i) →
            (D.evalFrom A₁ [ri1, a2]) ⟨i.val + 1, by omega⟩ ≠
            (D.evalFrom A₂ [ri1, a2]) ⟨i.val + 1, by omega⟩ := by
          intro A₁ A₂ hVA1 hVA2 h1diff; have h0_in : ∀ (A : P21T k), P21V hk A →
              ((0 : Fin 2) ∈ (D.evalFrom A [ri1, a2]) ⟨i.val + 1, by omega⟩ ↔ (1 : Fin 2) ∈ A i) := by
            intro A hVA; dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
            let V := D.step A ri1; have hVV := concatStepTuple_valid (by omega : 0 < k) _ hVA ri1
            have hVi_1 : ((1 : Fin 2) ∈ V i) ↔ ((1 : Fin 2) ∈ A i) := by
              by_cases hodd : (i.val + 1) % 2 = 1
              · have hri1 : ri1 = ⟨1, by omega⟩ := by simp [ri1, prop21ResetLetter, hodd]
                dsimp only [V]; rw [hri1, (prop21_step_letter_1 hk A hVA).2.2 i (by omega) (by omega)]
              · have hri1 : ri1 = ⟨0, by omega⟩ := by simp [ri1, prop21ResetLetter, hodd]
                dsimp only [V]; rw [hri1]; by_cases hi1 : i.val = 1
                · have heq1 : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [heq1, (prop21_step_letter_0 hk A hVA).2.1]
                  split_ifs <;> simp [Finset.mem_insert]
                · rw [(prop21_step_letter_0 hk A hVA).2.2.2 i (by omega) (by omega)]
            have hVi1_sub : V ⟨i.val + 1, by omega⟩ = {0} ∨ V ⟨i.val + 1, by omega⟩ = ∅ := by
              by_cases hodd : (i.val + 1) % 2 = 1
              · have hri1 : ri1 = ⟨1, by omega⟩ := by simp [ri1, prop21ResetLetter, hodd]
                dsimp only [V]; rw [hri1, (prop21_step_letter_1 hk A hVA).2.1 ⟨i.val + 1, by omega⟩
                  (by dsimp; omega) hodd]
                split_ifs <;> [left; right] <;> rfl
              · have hri1 : ri1 = ⟨0, by omega⟩ := by simp [ri1, prop21ResetLetter, hodd]
                dsimp only [V]; rw [hri1, (prop21_step_letter_0 hk A hVA).2.2.1 ⟨i.val + 1, by omega⟩
                  (by dsimp; omega) (by dsimp; omega)]
                split_ifs <;> [left; right] <;> rfl
            have hstep_i1 : (D.step V a2) ⟨i.val + 1, by omega⟩ = if (1 : Fin 2) ∈ V i then
                  insert (0 : Fin 2) ((V ⟨i.val + 1, by omega⟩).image (finCycleStep 2 Nat.zero_lt_two))
                else (V ⟨i.val + 1, by omega⟩).image (finCycleStep 2 Nat.zero_lt_two) := by
              by_cases ha2_last : i.val + 3 < k
              · obtain ⟨_, h2m, _, _⟩ := prop21_step_letter_gt1 hk V hVV a2 (by dsimp [a2]; omega)
                  (by dsimp [a2]; omega)
                have hidx : (⟨a2.val - 1, by omega⟩ : Fin k) = ⟨i.val + 1, by omega⟩ := Fin.ext (by simp [a2])
                have hidxp : (⟨(⟨a2.val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) = i :=
                  Fin.ext (by simp [a2])
                rw [← hidx, h2m, hidxp, hidx]
              · have ha2_eq : a2 = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp [a2]; omega)
                have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                have hi_eq : i = ⟨k - 3, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [ha2_eq, hi1_eq, (prop21_step_letter_last hk V hVV).2.1, ← hi_eq]
            rw [hstep_i1]; by_cases h1A : (1 : Fin 2) ∈ A i
            · have h1V := hVi_1.mpr h1A; rcases hVi1_sub with hsub | hsub <;> simp [hsub, h1V, h1A]
            · have h1V : (1 : Fin 2) ∉ V i := fun h => h1A (hVi_1.mp h)
              rcases hVi1_sub with hsub | hsub <;> simp [hsub, h1V, h1A]
          intro heq; have hiff := congrArg (fun S => (0 : Fin 2) ∈ S) heq
          rw [h0_in A₁ hVA1, h0_in A₂ hVA2] at hiff; exact h1diff hiff
        by_cases h1diff : ((1 : Fin 2) ∈ U₁ i) ≠ ((1 : Fin 2) ∈ U₂ i)
        · exact ⟨[ri1, a2], ⟨i.val + 1, by omega⟩, by dsimp; omega, from_one U₁ U₂ hVU1 hVU2 h1diff⟩
        · have h0diff : ((0 : Fin 2) ∈ U₁ i) ≠ ((0 : Fin 2) ∈ U₂ i) := by
            intro h0eq; apply hnei; ext q; rcases (by omega : q.val = 0 ∨ q.val = 1) with hq0 | hq1
            · rw [show q = 0 from Fin.ext hq0]; exact eq_iff_iff.mp h0eq
            · rw [show q = 1 from Fin.ext hq1]; exact eq_iff_iff.mp (Classical.not_not.mp h1diff)
          let a1 : Fin k := ⟨i.val + 1, by omega⟩
          have h1_after : ∀ (U : P21T k), P21V hk U → ((1 : Fin 2) ∈ (D.step U a1) i ↔ (0 : Fin 2) ∈ U i) := by
            intro U hVU; have hidx : (⟨a1.val - 1, by omega⟩ : Fin k) = i := Fin.ext (by simp [a1])
            rw [show (D.step U a1) i = (D.step U a1) ⟨a1.val - 1, by omega⟩ from congrArg _ hidx.symm,
              (prop21_step_letter_gt1 hk U hVU a1 (by dsimp [a1]; omega) (by dsimp [a1]; omega)).2.1,
              show U ⟨a1.val - 1, by omega⟩ = U i from congrArg _ hidx]
            split_ifs
            · simp only [Finset.mem_insert, show (1 : Fin 2) ≠ 0 by decide, false_or]
              exact (prop21_mem_swap_iff (U i)).1
            · exact (prop21_mem_swap_iff (U i)).1
          have h1diff' : ((1 : Fin 2) ∈ (D.step U₁ a1) i) ≠ ((1 : Fin 2) ∈ (D.step U₂ a1) i) := by
            rw [h1_after U₁ hVU1, h1_after U₂ hVU2]; exact h0diff
          refine ⟨a1 :: [ri1, a2], ⟨i.val + 1, by omega⟩, by dsimp; omega, ?_⟩
          exact from_one (D.step U₁ a1) (D.step U₂ a1) (concatStepTuple_valid (by omega : 0 < k) _ hVU1 a1)
            (concatStepTuple_valid (by omega : 0 < k) _ hVU2 a1) h1diff'
      · -- i = k - 2:
        have hik2 : i = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega); rw [hik2] at hnei ⊢
        let ak : Fin k := ⟨k - 1, by omega⟩
        let k2 : Fin k := ⟨k - 2, by omega⟩
        let k3 : Fin k := ⟨k - 3, by omega⟩
        let rk1 : Fin k := prop21ResetLetter k (by omega) ak
        have hrk1_props : ∀ (A : P21T k), P21V hk A → (D.step A rk1) k2 = A k2 ∧
            ((D.step A rk1) ak = {0} ∨ (D.step A rk1) ak = ∅) ∧ (1 : Fin 2) ∉ (D.step A rk1) k3 := by
          intro A hVA; by_cases hodd : (k - 1) % 2 = 1
          · have hr : rk1 = ⟨1, by omega⟩ := by simp [rk1, prop21ResetLetter, ak, hodd]
            obtain ⟨_, h1o, h1e⟩ := prop21_step_letter_1 hk A hVA; rw [hr]
            refine ⟨h1e k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega), ?_, ?_⟩
            · rw [h1o ak (by dsimp [ak]; omega) hodd]; split_ifs <;> [left; right] <;> rfl
            · rw [h1o k3 (by dsimp [k3]; omega) (by dsimp [k3]; omega)]; split_ifs <;> simp
          · have hr : rk1 = ⟨0, by omega⟩ := by simp [rk1, prop21ResetLetter, ak, hodd]
            obtain ⟨_, _, h0e, h0o⟩ := prop21_step_letter_0 hk A hVA; rw [hr]
            refine ⟨h0o k2 (by dsimp [k2]; omega) (by dsimp [k2]; omega), ?_, ?_⟩
            · rw [h0e ak (by dsimp [ak]; omega) (by dsimp [ak]; omega)]; split_ifs <;> [left; right] <;> rfl
            · rw [h0e k3 (by dsimp [k3]; omega) (by dsimp [k3]; omega)]; split_ifs <;> simp
        have from_zero : ∀ (A₁ A₂ : P21T k), P21V hk A₁ → P21V hk A₂ → ((0 : Fin 2) ∈ A₁ k2) ≠ ((0 : Fin 2) ∈ A₂ k2) →
            (D.evalFrom A₁ [rk1, ak]) ak ≠ (D.evalFrom A₂ [rk1, ak]) ak := by
          intro A₁ A₂ hVA1 hVA2 h0diff; have h0_in : ∀ (A : P21T k), P21V hk A →
              ((0 : Fin 2) ∈ (D.evalFrom A [rk1, ak]) ak ↔ (0 : Fin 2) ∈ A k2) := by
            intro A hVA; dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
            let V := D.step A rk1; have hVV := concatStepTuple_valid (by omega : 0 < k) _ hVA rk1
            obtain ⟨_, h2k2, h2k1⟩ := prop21_step_letter_last hk V hVV; obtain ⟨hVk2, hVak_sub, _⟩ := hrk1_props A hVA
            change V k2 = A k2 at hVk2; change V ak = {0} ∨ V ak = ∅ at hVak_sub
            have h1_step_k2 : ((1 : Fin 2) ∈ (D.step V ak) k2) ↔ ((0 : Fin 2) ∈ A k2) := by
              rw [h2k2, hVk2]; split_ifs
              · simp only [Finset.mem_insert, show (1 : Fin 2) ≠ 0 by decide, false_or]
                exact (prop21_mem_swap_iff (A k2)).1
              · exact (prop21_mem_swap_iff (A k2)).1
            rw [h2k1]; by_cases h0A : (0 : Fin 2) ∈ A k2
            · have h1k := h1_step_k2.mpr h0A; dsimp only [D, ak, k2] at h1k; dsimp only [ak] at hVak_sub
              rcases hVak_sub with hsub | hsub <;> simp [hsub, h1k, h0A]
            · have h1k : (1 : Fin 2) ∉ (D.step V ak) k2 := fun h => h0A (h1_step_k2.mp h)
              dsimp only [D, ak, k2] at h1k; dsimp only [ak] at hVak_sub
              rcases hVak_sub with hsub | hsub <;> simp [hsub, h1k, h0A]
          intro heq; have hiff := congrArg (fun S => (0 : Fin 2) ∈ S) heq
          rw [h0_in A₁ hVA1, h0_in A₂ hVA2] at hiff; exact h0diff hiff
        by_cases h0diff : ((0 : Fin 2) ∈ U₁ k2) ≠ ((0 : Fin 2) ∈ U₂ k2)
        · exact ⟨[rk1, ak], ak, by dsimp [k2, ak]; omega, from_zero U₁ U₂ hVU1 hVU2 h0diff⟩
        · have h1diff : ((1 : Fin 2) ∈ U₁ k2) ≠ ((1 : Fin 2) ∈ U₂ k2) := by
            intro h1eq; apply hnei; ext q; rcases (by omega : q.val = 0 ∨ q.val = 1) with hq0 | hq1
            · rw [show q = 0 from Fin.ext hq0]; exact eq_iff_iff.mp (Classical.not_not.mp h0diff)
            · rw [show q = 1 from Fin.ext hq1]; exact eq_iff_iff.mp h1eq
          have h0_after : ∀ (U : P21T k), P21V hk U →
              ((0 : Fin 2) ∈ (D.evalFrom U [rk1, ak]) k2 ↔ (1 : Fin 2) ∈ U k2) := by
            intro U hVU; dsimp only [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
            let V := D.step U rk1; have hVV := concatStepTuple_valid (by omega : 0 < k) _ hVU rk1
            obtain ⟨hVk2, _, hVk3_no1⟩ := hrk1_props U hVU
            change V k2 = U k2 at hVk2; change (1 : Fin 2) ∉ V k3 at hVk3_no1
            rw [(prop21_step_letter_last hk V hVV).2.1, hVk2]; dsimp only [k3] at hVk3_no1
            simp only [hVk3_no1, ↓reduceIte]; exact (prop21_mem_swap_iff (U k2)).2
          have h0diff' : ((0 : Fin 2) ∈ (D.evalFrom U₁ [rk1, ak]) k2) ≠
              ((0 : Fin 2) ∈ (D.evalFrom U₂ [rk1, ak]) k2) := by
            rw [h0_after U₁ hVU1, h0_after U₂ hVU2]; exact h1diff
          refine ⟨[rk1, ak] ++ [rk1, ak], ak, by dsimp [k2, ak]; omega, ?_⟩
          rw [RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
          exact from_zero (D.evalFrom U₁ [rk1, ak]) (D.evalFrom U₂ [rk1, ak])
            (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ U₁ hVU1)
            (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ U₂ hVU2) h0diff'
  have hmax : ∀ (d : ℕ) (U₁ U₂ : P21T k), P21V hk U₁ → P21V hk U₂ → (∃ i : Fin k, k - 1 - i.val ≤ d ∧ U₁ i ≠ U₂ i) →
      ∃ z : List (Fin k), D.accept (D.evalFrom U₁ z) ≠ D.accept (D.evalFrom U₂ z) := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro U₁ U₂ hVU1 hVU2 hdiff; let S : Finset (Fin k) := Finset.univ.filter (fun j => U₁ j ≠ U₂ j)
      have hSne : S.Nonempty := by
        rcases hdiff with ⟨i, _, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let imax := S.max' hSne; have himax_ne : U₁ imax ≠ U₂ imax := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have himax_d : k - 1 - imax.val ≤ d := by
        rcases hdiff with ⟨i, hid, hi⟩
        have hle : i.val ≤ imax.val := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩); omega
      by_cases hlast : imax.val + 1 = k
      · have heq : imax = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact prop21_sep_last hk hVU1 hVU2 (heq ▸ himax_ne)
      · obtain ⟨w, j, hj, hnej⟩ := push_step U₁ U₂ imax hVU1 hVU2 (by omega) himax_ne
        have hlt : k - 1 - j.val < d := by omega
        obtain ⟨z, hz⟩ := ih (k - 1 - j.val) hlt (D.evalFrom U₁ w) (D.evalFrom U₂ w)
          (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ w U₁ hVU1)
          (concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ w U₂ hVU2)
          ⟨j, le_refl _, hnej⟩
        exact ⟨w ++ z, by simpa [RS59DFA.evalFrom_append] using hz⟩
  have hex : ∃ i : Fin k, T₁ i ≠ T₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  exact hmax (k - 1) T₁ T₂ hV1 hV2 ⟨i, by omega, hi⟩

/-- **Claim 20 (Verified Positive Core for `4 ≤ k`):** For every `4 ≤ k`, every valid tuple of `prop21WitnessDFA k` is
reachable from the initial tuple and pairwise distinguishable in `concatSubsetDFA` (contrast
`claim20_c1_k4_counterexample`, which refutes the paper's submonoid `(c1)` claim at `k = 4`). -/
theorem claim20_positive_k_ge_4 {k : ℕ} (hk : 4 ≤ k) : (∀ T : ConcatTuple (fun _ : Fin k => Fin 2),
      IsValidTuple (by omega : 0 < k) (prop21WitnessDFA k (by omega)) T →
      ∃ w : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).eval w = T) ∧
    (∀ T₁ T₂ : ConcatTuple (fun _ : Fin k => Fin 2),
      IsValidTuple (by omega : 0 < k) (prop21WitnessDFA k (by omega)) T₁ →
      IsValidTuple (by omega : 0 < k) (prop21WitnessDFA k (by omega)) T₂ → T₁ ≠ T₂ →
      ∃ z : List (Fin k), (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).accept
          ((concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom T₁ z) ≠
        (concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).accept
          ((concatSubsetDFA (by omega : 0 < k) (prop21WitnessDFA k (by omega))).evalFrom T₂ z)) :=
  ⟨prop21_all_valid_reachable hk, prop21_valid_distinguishable hk⟩

/-- **Proposition 21 (Strictly Guarded `4 ≤ k`, `prop:all2`):** For every `4 ≤ k`, the all-2-state `k`-letter witness
family `prop21WitnessDFA k` achieves exact multiple-concatenation state complexity `#τₖ(2, ..., 2)`: every recognizing
DFA has size at least `#τₖ(2, ..., 2)`. (`k = 2, 3` are refuted by `prop21_k2_counterexample` and
`prop21_k3_counterexample`.) -/
theorem prop21_all2_tight_k_ge_4 {k : ℕ} (hk : 4 ≤ k) {Q' : Type} [Fintype Q'] (D : DFA (Fin k) Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (prop21WitnessDFA k (by omega) i))) :
    tauBound (by omega : 2 ≤ k) (fun _ : Fin k => 2) ≤ dfaSize D := by
  have hlb := valid_tuple_lower_bound_of_reach_dist (by omega : 0 < k) (prop21WitnessDFA k (by omega))
    (prop21_all_valid_reachable hk) (prop21_valid_distinguishable hk) D hD
  have hcard : Fintype.card { S : ConcatTuple (fun _ : Fin k => Fin 2) //
      IsValidTuple (by omega : 0 < k) (prop21WitnessDFA k (by omega)) S } =
      tauBound (by omega : 2 ≤ k) (fun _ : Fin k => 2) := by
    simpa [Fintype.card_fin] using thm6_valid_card_eq_tauBound (by omega : 2 ≤ k) (prop21WitnessDFA k (by omega))
      (fun _ => by simp) (fun _ => (1 : Fin 2)) (fun _ _ => rfl) (fun _ => Fin.zero_ne_one)
  rw [hcard] at hlb; exact hlb

/-! ## Section 3: Top-Level Verified Rescoped Atlas (`JJ25MultipleConcatPackage`) -/

/-- Unified verified package for the rescoped core of Jirásek and Jirásková, *State Complexity of Multiple
Concatenation* (`https://arxiv.org/abs/2511.03814v2` / DCFS '20 `https://doi.org/10.1007/978-3-030-62536-8_7`),
bundling `Thm 6`, `Thm 14–15`, `Ex 16`, `Thm 17`, `Cor 18`, `Thm 19`, `Claim 20` (`4 ≤ k` + `k = 4` CE), strictly
guarded `Prop 21` (`4 ≤ k` + `k = 2, 3` CEs), `Ex 22`, `Thm 23` (`1 / 2^{2k - 2}` + `Fig 15` typo), and `Thm 24` —
excluding broken `Prop 8` (`2 ≤ j ≤ k - 1`) and unguarded `Prop 21` (`k = 2, 3`). -/
structure JJ25MultipleConcatPackage : Prop where
  thm6_upper_bound : ∀ {k : ℕ} (hk : 2 ≤ k) {Q : Fin k → Type} {α : Type} [∀ i, Fintype (Q i)]
    (D : (i : Fin k) → DFA α (Q i)), (∀ i : Fin k, 2 ≤ Fintype.card (Q i)) →
    ∃ (Q' : Type) (_ : Fintype Q') (M : DFA α Q'),
      M.accepts = kConcat (fun i => (D i).accepts) ∧ dfaSize M ≤ tauBound hk (fun i => Fintype.card (Q i))
  thm14_tight : ∀ {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i) {Q' : Type} [Fintype Q']
    (D : DFA (Option (Fin k)) Q'), D.accepts = kConcat (fun i => rs59Lang (thm14WitnessDFA k n hn i)) →
    tauBound hk n ≤ dfaSize D
  thm15_tight : ∀ {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) {Q' : Type} [Fintype Q']
    (D : DFA (Option (Fin k)) Q'), D.accepts = kConcat (fun i => rs59Lang (thm15WitnessDFA k hk n hn i)) →
    tauBound hk n ≤ dfaSize D
  ex16_binary_k2_tight : ∀ (n₀ n₁ : ℕ) (hn0 : 2 ≤ n₀) (hn1 : 2 ≤ n₁) {Q' : Type} [Fintype Q']
    (D : DFA Bool Q'), D.accepts = kConcat (fun i : Fin 2 =>
      rs59Lang (ex16PairDFAs n₀ n₁ (by omega) (by omega) i)) → tauBound (le_refl 2) ![n₀, n₁] ≤ dfaSize D
  thm17_k_letter_tight : ∀ {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ) (hn0 : 2 ≤ n ⟨0, by omega⟩)
    (hnLast : 2 ≤ n ⟨k - 1, by omega⟩) (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA (Fin k) Q'),
    D.accepts = kConcat (fun i => rs59Lang (thm17WitnessDFA k hk n hn0 hnLast hnMid i)) →
    tauBound (by omega : 2 ≤ k) n ≤ dfaSize D
  cor18_ternary_k3_tight : ∀ (n : Fin 3 → ℕ), 2 ≤ n 0 → 3 ≤ n 1 → 2 ≤ n 2 →
    ∃ A : (i : Fin 3) → RS59DFA (Fin (n i)) (Fin 3), (∃ (Q₀ : Type) (_ : Fintype Q₀) (D₀ : DFA (Fin 3) Q₀),
        D₀.accepts = kConcat (fun i => rs59Lang (A i)) ∧ dfaSize D₀ ≤ tauBound (by omega : 2 ≤ 3) n) ∧
      (∀ (Q' : Type) [Fintype Q'] (D : DFA (Fin 3) Q'),
        D.accepts = kConcat (fun i => rs59Lang (A i)) → tauBound (by omega : 2 ≤ 3) n ≤ dfaSize D)
  thm19_binary_k3_impossible : ∀ {Q : Fin 3 → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) Bool), (∀ i : Fin 3, 2 ≤ Fintype.card (Q i)) →
    ¬ ∀ (Q' : Type) [Fintype Q'] (D : DFA Bool Q'), D.accepts = kConcat (fun i => rs59Lang (A i)) →
      tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) ≤ dfaSize D
  prop21_all2_guarded : ∀ {k : ℕ} (hk : 4 ≤ k) {Q' : Type} [Fintype Q'] (D : DFA (Fin k) Q'),
    D.accepts = kConcat (fun i => rs59Lang (prop21WitnessDFA k (by omega) i)) →
    tauBound (by omega : 2 ≤ k) (fun _ : Fin k => 2) ≤ dfaSize D
  prop21_k2_k3_refuted : (∃ (Q' : Type) (_ : Fintype Q') (D : DFA (Fin 2) Q'),
      D.accepts = kConcat (fun i => rs59Lang (prop21WitnessDFA 2 (by omega) i)) ∧
      dfaSize D ≤ 1 ∧ dfaSize D < tauBound (by omega : 2 ≤ 2) (fun _ : Fin 2 => 2)) ∧
    (∃ (Q' : Type) (_ : Fintype Q') (D : DFA (Fin 3) Q'),
      D.accepts = kConcat (fun i => rs59Lang (prop21WitnessDFA 3 (by omega) i)) ∧
      dfaSize D ≤ 7 ∧ dfaSize D < tauBound (by omega : 2 ≤ 3) (fun _ : Fin 3 => 2))
  claim20_c1_refuted : ∃ Ttarget : ConcatTuple (fun _ : Fin 4 => Fin 2),
    IsValidTuple (by omega : 0 < 4) (prop21WitnessDFA 4 (by omega)) Ttarget ∧ Ttarget 0 = {0} ∧
    ∀ ws : List (List (Fin 4)), (∀ b ∈ ws, b = [0, 0] ∨ b = [2] ∨ b = [3]) →
      (concatSubsetDFA (by omega : 0 < 4) (prop21WitnessDFA 4 (by omega))).evalFrom
        (fun _ => {0}) ws.flatten ≠ Ttarget
  thm23_binary_lb_rat : ∀ {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn0 : 2 ≤ n ⟨0, by omega⟩)
    (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i) {Q' : Type} [Fintype Q'] (D : DFA Bool Q'),
    D.accepts = kConcat (fun i => rs59Lang (pipeWitnessDFA hk n hn0 hnTail i)) →
    ((n ⟨0, by omega⟩ - 1 : ℕ) : ℚ) +
      (1 / (2 : ℚ) ^ (2 * k - 2)) * (2 : ℚ) ^ (∑ j : Fin (k - 1), n ⟨j.val + 1, by omega⟩) ≤ (dfaSize D : ℚ)
  fig15_typo_refuted : (((3 - 1 : ℕ) : ℚ) + (1 / (2 : ℚ) ^ (2 * 3 - 1)) * (2 : ℚ) ^ (4 + 3)) = 6 ∧
    (((3 - 1 : ℕ) : ℚ) + (1 / (2 : ℚ) ^ (2 * 3 - 2)) * (2 : ℚ) ^ (4 + 3)) = 10 ∧ (6 : ℚ) < 10
  thm24_ternary_lb_rat : ∀ {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn0 : 2 ≤ n ⟨0, by omega⟩)
    (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i) {Q' : Type} [Fintype Q'] (D : DFA (Fin 3) Q'),
    D.accepts = kConcat (fun i => rs59Lang (pipeWitnessFin3DFA hk n hn0 hnTail i)) →
    (1 / (2 : ℚ) ^ (2 * k - 2)) * (n ⟨0, by omega⟩ : ℚ) *
      (2 : ℚ) ^ (∑ j : Fin (k - 1), n ⟨j.val + 1, by omega⟩) ≤ (dfaSize D : ℚ)

/-- Kernel-checked witness inhabiting `JJ25MultipleConcatPackage`. -/
theorem jj25MultipleConcatPackage : JJ25MultipleConcatPackage where
  thm6_upper_bound := fun hk => thm6_mathlib_dfa_upper_bound hk
  thm14_tight := fun hk n hn => thm14_tight_state_complexity hk n hn
  thm15_tight := fun hk n hn => thm15_tight_state_complexity hk n hn
  ex16_binary_k2_tight := fun n₀ n₁ hn0 hn1 => ex16_tight_state_complexity n₀ n₁ hn0 hn1
  thm17_k_letter_tight := fun hk n hn0 hnLast hnMid => thm17_k_witness_exact hk n hn0 hnLast hnMid
  cor18_ternary_k3_tight := cor18_k3_ternary_tight
  thm19_binary_k3_impossible := fun A hn2 => thm19_k3_binary_not_tight A hn2
  prop21_all2_guarded := fun hk => prop21_all2_tight_k_ge_4 hk
  prop21_k2_k3_refuted := ⟨prop21_k2_counterexample, prop21_k3_counterexample⟩
  claim20_c1_refuted := ⟨_, claim20_c1_k4_counterexample.1, rfl, claim20_c1_k4_counterexample.2⟩
  thm23_binary_lb_rat := fun hk n hn0 hnTail => thm23_binary_lower_bound_rat hk n hn0 hnTail
  fig15_typo_refuted := by have ⟨h6, h10, _, _⟩ := fig15_caption_typo_witness; exact ⟨h6, h10, by linarith⟩
  thm24_ternary_lb_rat := fun hk n hn0 hnTail => thm24_ternary_lower_bound_rat hk n hn0 hnTail

end PNP.JJ25MultipleConcatAtlas
