/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KUW88IndependenceOracleCore
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Deterministic and Randomized Parallel Round Lower Bounds (KUW88)

This module proves unconditional round lower bounds for parallel independence-oracle search,
following Karp, Upfal, and Wigderson (*The complexity of parallel search*, J. Comput. System Sci.
36(2):225-253, 1988, `doi:10.1016/0022-0000(88)90027-x`).

Main results:
1. **Counterexamples to simplified lower-bound rules** (`Section 1`):
   - `small_threshold_cheat_breaks_blind_size_rule`: any blind size-threshold adversary
     `Q ↦ decide (Q.card ≤ t)` with `t < n` is solved in 1 round using `n` parallel queries
     `{0..t-1}` and `{0..t-1, x}`.
   - `pair_query_breaks_naive_unit_prefix_rule`: the naive block-or-prefix rule
     `(∀ j, |Q ∩ B_j| ≤ 1) ∨ Q ⊆ B_0 ∪ ... ∪ B_{k-1}` is solved in 1 round using `n²` pair
     queries `{u, v}` whenever every block has size at least `2` and `k > 0`.
2. **Deterministic `Ω(n / log(2p))` lower bound for Lexicographically First Basis** (`Section 2`):
   - `IsLexFirstBasis.unique` proves uniqueness of the lexicographically first basis.
   - `kuw88_det_lfmis_lower_bound` proves via `2^t > p` pigeonhole on `chainPairIndepSys` that
     any deterministic `p`-processor parallel algorithm solving `IsLexFirstBasis` on `2 * m`
     elements requires `r * (Nat.log 2 p + 1) ≥ m` rounds, i.e. `Ω(n / log(2p))`.
3. **Exact `ℚ` binomial concentration and `Ω((n / log(2p))^{1/3})` lower bound** (`Section 3`):
   - Elementary rational binomial MGF upper and lower tail bounds over `unifDist (U → Fin k)`
     (without invoking `ℝ` or transcendental functions).
   - `kuw88_rand_partition_matroid_lower_bound`: via Yao's minimax on uniform random `m`-level
     quadratic-threshold partition matroids (`t_j = 512 * L * (j + 1)^2`), every randomized
     `p`-processor algorithm achieving basis-search success probability `> 1 / 3` on all
     matroids of size `n ≥ 2048 * L * m^3` requires `r ≥ m - 1 = Ω((n / log(2p))^{1/3})` rounds
     (with the deterministic `Ω((n / log(2p))^{1/3})` lower bound as an immediate corollary).

Honest scope note: `kuw88_det_lfmis_lower_bound` establishes the full `Ω(n / log(2p))`
deterministic bound for sequential / lexicographically first basis search, while
`kuw88_rand_partition_matroid_lower_bound` establishes the genuine KUW88 `Ω((n / log(2p))^{1/3})`
partition-matroid lower bound for both deterministic and randomized unordered basis search
(which Khanna, Putterman, and Song 2025 later showed is tight up to polylogarithmic factors for
partition matroids, leaving the `Ω̃(n^{1/3})` vs. `O(√n)` gap in general independence systems).
Prior-art note: `cslib-frontier` includes separate matroid/matching query modules
(`Algorithms/Lean/Query/Matroid/IndepQuery.lean` and `Algorithms/Matching/MVV.lean`).
-/

namespace PNP.KUW88DeterministicAndRandLBCore

open PNP.NisanZuckermanExtractorCore
open PNP.KUW88IndependenceOracleCore

/-! ## Section 1: Formalized Counterexamples to Naive Adversary Rules -/

/-- One-round `n`-query deterministic algorithm testing `Q₀ = finPrefix n t` and all single-element
extensions `insert ⟨j, _⟩ Q₀`, then outputting `Q₀`. -/
def blindThresholdAlg (n t : ℕ) : ParQueryAlg n n 1 :=
  ParQueryAlg.step
    (fun j : Fin n => if j.val < t then finPrefix n t else insert j (finPrefix n t))
    (fun _ => ParQueryAlg.done (finPrefix n t))

/-- Any fixed cardinality-threshold system `(Q ∈ ℐ ↔ Q.card ≤ t)` with `t < n` is solved in 1
parallel round by `blindThresholdAlg n t` using `n` queries. -/
theorem small_threshold_cheat_breaks_blind_size_rule {n t : ℕ} (ht : t < n)
    (sys : IndepSys n)
    (hsmall : ∀ S : Finset (Fin n), S.card ≤ t → sys.indep S = true)
    (hlarge : ∀ S : Finset (Fin n), t < S.card → sys.indep S = false) :
    (blindThresholdAlg n t).SolvesBasis sys := by
  unfold ParQueryAlg.SolvesBasis blindThresholdAlg ParQueryAlg.eval IsBasis
  have hcard : (finPrefix n t).card = t := by
    have hbij : finPrefix n t =
        (Finset.range t).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (le_of_lt ht)⟩) := by
      ext y
      simp only [mem_finPrefix, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range]
      constructor
      · intro hy
        exact ⟨y.val, hy, by ext; rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hbij, Finset.card_image_of_injective]
    · simp [Finset.card_attach, Finset.card_range]
    · intro a b hab
      ext
      exact congrArg Fin.val hab
  change IsBasis sys (finPrefix n t)
  refine ⟨hsmall _ (le_of_eq hcard), fun x hx => ?_⟩
  have hlt : t < (insert x (finPrefix n t)).card := by
    rw [Finset.card_insert_of_notMem hx, hcard]
    exact Nat.lt_succ_self t
  exact hlarge _ hlt

/-- Naive block-or-prefix system: `S` is independent iff `S` meets each block at most once or is
contained in the first `k` blocks. -/
def naiveUnitOrPrefixSys {n m : ℕ} (f : Fin n → Fin m) (k : Fin m) : IndepSys n where
  indep S := decide ((∀ j : Fin m, blockHitCount f j S ≤ 1) ∨ ∀ x ∈ S, f x < k)
  empty_indep := by simp [blockHitCount]
  down_closed {A B} hAB hB := by
    simp only [decide_eq_true_eq] at hB ⊢
    rcases hB with hunit | hpref
    · exact Or.inl (fun j => le_trans (blockHitCount_mono f j hAB) (hunit j))
    · exact Or.inr (fun x hx => hpref x (hAB hx))

/-- One-round `(n * n)`-query algorithm testing all pairs `{u, v}` and outputting the set of
elements `u` whose pairs with all `v` test independent. -/
def pairDistinguishAlg (n : ℕ) : ParQueryAlg n (n * n) 1 :=
  ParQueryAlg.step
    (fun idx : Fin (n * n) =>
      if h : idx.val / n < n ∧ idx.val % n < n then
        {⟨idx.val / n, h.1⟩, ⟨idx.val % n, h.2⟩}
      else ∅)
    (fun ans =>
      ParQueryAlg.done
        (Finset.univ.filter (fun u : Fin n =>
          ∀ v : Fin n,
            ans ⟨u.val * n + v.val, by
              have hu := u.isLt
              have hv := v.isLt
              nlinarith⟩ = true)))

/-- Whenever `k > 0` and every block `f⁻¹(j)` has size at least `2`, `pairDistinguishAlg n`
solves `naiveUnitOrPrefixSys f k` in 1 round with `n * n` pair queries. -/
theorem pair_query_breaks_naive_unit_prefix_rule {n m : ℕ} (hn : 0 < n)
    (f : Fin n → Fin m) (k : Fin m) (hk : 0 < k.val)
    (hblocks : ∀ j : Fin m, 2 ≤ (Finset.univ.filter (fun x : Fin n => decide (f x = j))).card) :
    (pairDistinguishAlg n).SolvesBasis (naiveUnitOrPrefixSys f k) := by
  unfold ParQueryAlg.SolvesBasis pairDistinguishAlg ParQueryAlg.eval IsBasis
  have hpair_ans : ∀ u v : Fin n,
      (naiveUnitOrPrefixSys f k).indep {u, v} = true ↔
        ¬ (f u = f v ∧ u ≠ v ∧ k ≤ f u) := by
    intro u v
    unfold naiveUnitOrPrefixSys
    simp only [decide_eq_true_eq]
    constructor
    · rintro (hunit | hpref) ⟨heq, hne, hge⟩
      · have hu_mem : u ∈ ({u, v} : Finset (Fin n)).filter (fun x => decide (f x = f u)) := by
          simp
        have hv_mem : v ∈ ({u, v} : Finset (Fin n)).filter (fun x => decide (f x = f u)) := by
          simp [heq]
        have h2 : 2 ≤ blockHitCount f (f u) {u, v} := by
          unfold blockHitCount
          have hsub : ({u, v} : Finset (Fin n)) ⊆ ({u, v} : Finset (Fin n)).filter (fun x => decide (f x = f u)) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu_mem
            · rw [Finset.mem_singleton.mp hx']; exact hv_mem
          have hcard2 : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair hne
          exact hcard2 ▸ Finset.card_le_card hsub
        have hle := hunit (f u)
        omega
      · have hlt := hpref u (Finset.mem_insert_self u {v})
        exact not_lt_of_ge hge hlt
    · intro hnot
      by_cases hku : f u < k
      · by_cases hkv : f v < k
        · right
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hku
          · rw [Finset.mem_singleton.mp hx']; exact hkv
        · left
          intro j
          by_cases hju : j = f u
          · subst hju
            have hne_f : f v ≠ f u := fun h => hkv (h ▸ hku)
            have hf : ({u, v} : Finset (Fin n)).filter (fun x => decide (f x = f u)) = {u} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
              constructor
              · rintro ⟨rfl | rfl, hx⟩ <;> [rfl; exact absurd hx hne_f]
              · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
            unfold blockHitCount
            rw [hf, Finset.card_singleton]
          · by_cases hjv : j = f v
            · subst hjv
              have hf : ({u, v} : Finset (Fin n)).filter (fun x => decide (f x = f v)) = {v} := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
                constructor
                · rintro ⟨rfl | rfl, hx⟩ <;> [exact absurd hx.symm hju; rfl]
                · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
              unfold blockHitCount
              rw [hf, Finset.card_singleton]
            · have hf : ({u, v} : Finset (Fin n)).filter (fun x => decide (f x = j)) = ∅ := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  decide_eq_true_eq, Finset.notMem_empty, iff_false]
                rintro ⟨rfl | rfl, hx⟩
                · exact hju hx.symm
                · exact hjv hx.symm
              unfold blockHitCount
              rw [hf, Finset.card_empty]
              omega
      · have hge : k ≤ f u := not_lt.mp hku
        left
        intro j
        by_cases hju : j = f u
        · subst hju
          have hv_diff : f v ≠ f u ∨ v = u := by
            by_contra hcon
            push Not at hcon
            exact hnot ⟨hcon.1.symm, hcon.2.symm, hge⟩
          have hf : ({u, v} : Finset (Fin n)).filter (fun x => decide (f x = f u)) = {u} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · rcases hv_diff with hne | rfl
                · exact absurd hx hne
                · rfl
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          unfold blockHitCount
          rw [hf, Finset.card_singleton]
        · by_cases hjv : j = f v
          · subst hjv
            have hf : ({u, v} : Finset (Fin n)).filter (fun x => decide (f x = f v)) = {v} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
              constructor
              · rintro ⟨rfl | rfl, hx⟩ <;> [exact absurd hx.symm hju; rfl]
              · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
            unfold blockHitCount
            rw [hf, Finset.card_singleton]
          · have hf : ({u, v} : Finset (Fin n)).filter (fun x => decide (f x = j)) = ∅ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                decide_eq_true_eq, Finset.notMem_empty, iff_false]
              rintro ⟨rfl | rfl, hx⟩
              · exact hju hx.symm
              · exact hjv hx.symm
            unfold blockHitCount
            rw [hf, Finset.card_empty]
            omega
  have hout_eq :
      (Finset.univ.filter (fun u : Fin n =>
        ∀ v : Fin n,
          (naiveUnitOrPrefixSys f k).indep
            (if h : (u.val * n + v.val) / n < n ∧ (u.val * n + v.val) % n < n then
              {⟨(u.val * n + v.val) / n, h.1⟩, ⟨(u.val * n + v.val) % n, h.2⟩}
            else ∅) = true)) =
        Finset.univ.filter (fun u : Fin n => f u < k) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hdivmod : ∀ v : Fin n,
        (u.val * n + v.val) / n = u.val ∧ (u.val * n + v.val) % n = v.val := by
      intro v
      have hv := v.isLt
      constructor
      · rw [Nat.mul_comm u.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, add_zero]
      · rw [Nat.mul_comm u.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    constructor
    · intro hall
      by_contra hge
      have hku : k ≤ f u := not_lt.mp hge
      have hb := hblocks (f u)
      have hex_v : ∃ v : Fin n, v ≠ u ∧ f v = f u := by
        have hsub : ¬ ((Finset.univ.filter (fun x : Fin n => decide (f x = f u))) ⊆ {u}) := by
          intro hsub
          have hle := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hle
          omega
        rw [Finset.not_subset] at hsub
        rcases hsub with ⟨v, hvmem, hvnot⟩
        rw [Finset.mem_filter, decide_eq_true_eq] at hvmem
        exact ⟨v, Finset.mem_singleton.not.mp hvnot, hvmem.2⟩
      rcases hex_v with ⟨v, hvu, hfvu⟩
      have htrue := hall v
      have hdm := hdivmod v
      have hcond : (u.val * n + v.val) / n < n ∧ (u.val * n + v.val) % n < n := by
        rw [hdm.1, hdm.2]; exact ⟨u.isLt, v.isLt⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)] at htrue
      have hq1 : (⟨(u.val * n + v.val) / n, hcond.1⟩ : Fin n) = u := Fin.ext hdm.1
      have hq2 : (⟨(u.val * n + v.val) % n, hcond.2⟩ : Fin n) = v := Fin.ext hdm.2
      rw [hq1, hq2, hpair_ans] at htrue
      exact htrue ⟨hfvu.symm, hvu.symm, hku⟩
    · intro hlt v
      have hdm := hdivmod v
      have hcond : (u.val * n + v.val) / n < n ∧ (u.val * n + v.val) % n < n := by
        rw [hdm.1, hdm.2]; exact ⟨u.isLt, v.isLt⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      have hq1 : (⟨(u.val * n + v.val) / n, hcond.1⟩ : Fin n) = u := Fin.ext hdm.1
      have hq2 : (⟨(u.val * n + v.val) % n, hcond.2⟩ : Fin n) = v := Fin.ext hdm.2
      rw [hq1, hq2, hpair_ans]
      rintro ⟨_, _, hge⟩
      exact not_lt_of_ge hge hlt
  change IsBasis (naiveUnitOrPrefixSys f k)
    (Finset.univ.filter (fun u : Fin n =>
      ∀ v : Fin n,
        (naiveUnitOrPrefixSys f k).indep
          (if h : (u.val * n + v.val) / n < n ∧ (u.val * n + v.val) % n < n then
            {⟨(u.val * n + v.val) / n, h.1⟩, ⟨(u.val * n + v.val) % n, h.2⟩}
          else ∅) = true))
  rw [hout_eq]
  constructor
  · unfold naiveUnitOrPrefixSys
    simp only [decide_eq_true_eq]
    right
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx
    have hge : k ≤ f x := by
      have hx' := hx
      rw [Finset.mem_filter] at hx'
      exact not_lt.mp (fun h => hx' ⟨Finset.mem_univ x, h⟩)
    unfold naiveUnitOrPrefixSys
    simp only [decide_eq_false_iff_not, not_or]
    constructor
    · push Not
      refine ⟨⟨0, hk.trans k.isLt⟩, ?_⟩
      let j₀ : Fin m := ⟨0, hk.trans k.isLt⟩
      have hj₀_lt : j₀ < k := hk
      have hsub : (Finset.univ.filter (fun y : Fin n => decide (f y = j₀))) ⊆
          (insert x (Finset.univ.filter (fun u : Fin n => f u < k))).filter
            (fun y : Fin n => decide (f y = j₀)) := by
        intro y hy
        rw [Finset.mem_filter, decide_eq_true_eq] at hy ⊢
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy.2 ▸ hj₀_lt⟩), hy.2⟩
      have hle := hblocks j₀
      have hle2 := Finset.card_le_card hsub
      change (Finset.univ.filter (fun x : Fin n => decide (f x = j₀))).card ≤
          (Finset.filter (fun y : Fin n => decide (f y = j₀))
            (insert x (Finset.univ.filter (fun u : Fin n => f u < k)))).card at hle2
      have hcnt_eq :
          blockHitCount f ⟨0, hk.trans k.isLt⟩
            (insert x (Finset.univ.filter (fun u : Fin n => f u < k))) =
          (Finset.filter (fun y : Fin n => decide (f y = j₀))
            (insert x (Finset.univ.filter (fun u : Fin n => f u < k)))).card := rfl
      omega
    · push Not
      exact ⟨x, Finset.mem_insert_self x _, hge⟩

/-! ## Section 2: Deterministic `Ω(n / log(2p))` Lower Bound for Lex-First Basis Search -/

/-- Uniqueness of the lexicographically first basis of any independence system `sys`. -/
theorem IsLexFirstBasis.unique {n : ℕ} {sys : IndepSys n} {B₁ B₂ : Finset (Fin n)}
    (h₁ : IsLexFirstBasis sys B₁) (h₂ : IsLexFirstBasis sys B₂) : B₁ = B₂ := by
  have hprefix : ∀ k : ℕ, ∀ x : Fin n, x.val < k → (x ∈ B₁ ↔ x ∈ B₂) := by
    intro k
    induction k with
    | zero =>
        intro x hx
        exact absurd hx (Nat.not_lt_zero _)
    | succ k ih =>
        intro x hx
        by_cases hlt : x.val < k
        · exact ih x hlt
        · have hxk : x.val = k := by omega
          have hfilt : B₁.filter (fun y => y < x) = B₂.filter (fun y => y < x) := by
            ext y
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hy, hyx⟩
              have hyk : y.val < k := hxk ▸ hyx
              exact ⟨(ih y hyk).mp hy, hyx⟩
            · rintro ⟨hy, hyx⟩
              have hyk : y.val < k := hxk ▸ hyx
              exact ⟨(ih y hyk).mpr hy, hyx⟩
          rw [h₁.2 x, h₂.2 x, hfilt]
  ext x
  exact hprefix n x x.isLt

/-- Predicate that query `S` contains all canonical chain choices from `chainElem` on window
`[off, off + t)` according to `τ : Fin t → Bool`. -/
private def matchesWindow {m : ℕ} (off t : ℕ) (ht : off + t ≤ m)
    (S : Finset (Fin (2 * m))) (τ : Fin t → Bool) : Prop :=
  ∀ u : Fin t,
    (⟨2 * (off + u.val) + if τ u then 1 else 0, by
      have hu := u.isLt; split_ifs <;> omega⟩ : Fin (2 * m)) ∈ S

/-- A subset `S` has no even/odd pair collision on the window `[off, off + t)`. -/
private def windowConflictFree {m : ℕ} (off t : ℕ) (ht : off + t ≤ m)
    (S : Finset (Fin (2 * m))) : Prop :=
  ∀ u : Fin t,
    ¬ (evenPairElem ⟨off + u.val, by have hu := u.isLt; omega⟩ ∈ S ∧
       oddPairElem ⟨off + u.val, by have hu := u.isLt; omega⟩ ∈ S)

/-- If `S` is conflict-free on `[off, off + t)`, at most one pattern `τ : Fin t → Bool` can match
`S` on that window. -/
private theorem matchesWindow_unique {m off t : ℕ} (ht : off + t ≤ m)
    {S : Finset (Fin (2 * m))} (hfree : windowConflictFree off t ht S)
    {τ₁ τ₂ : Fin t → Bool} (h₁ : matchesWindow off t ht S τ₁) (h₂ : matchesWindow off t ht S τ₂) :
    τ₁ = τ₂ := by
  funext u
  have m₁ := h₁ u
  have m₂ := h₂ u
  by_contra hne
  have hc := hfree u
  cases hb₁ : τ₁ u <;> cases hb₂ : τ₂ u
  · exact hne (hb₁.trans hb₂.symm)
  · simp only [hb₁, Bool.false_eq_true, ↓reduceIte, add_zero] at m₁
    simp only [hb₂, ↓reduceIte] at m₂
    exact hc ⟨m₁, m₂⟩
  · simp only [hb₁, ↓reduceIte] at m₁
    simp only [hb₂, Bool.false_eq_true, ↓reduceIte, add_zero] at m₂
    exact hc ⟨m₂, m₁⟩
  · exact hne (hb₁.trans hb₂.symm)

/-- Pigeonhole window-avoidance lemma: given `p` queries and `t = Nat.log 2 p + 1` (so
`2 ^ t > p`), there is a bit pattern `τ : Fin t → Bool` that no conflict-free query matches. -/
private theorem exists_avoiding_window {m off t p : ℕ} (ht : off + t ≤ m) (hpow : p < 2 ^ t)
    (q : Fin p → Finset (Fin (2 * m))) :
    ∃ τ : Fin t → Bool,
      ∀ j : Fin p, windowConflictFree off t ht (q j) → ¬ matchesWindow off t ht (q j) τ := by
  classical
  let matched : Finset (Fin t → Bool) :=
    Finset.univ.filter (fun τ => ∃ j : Fin p, windowConflictFree off t ht (q j) ∧ matchesWindow off t ht (q j) τ)
  have hle_card : matched.card ≤ p := by
    have hsub : matched ⊆ Finset.univ.biUnion (fun j : Fin p =>
        Finset.univ.filter (fun τ => windowConflictFree off t ht (q j) ∧ matchesWindow off t ht (q j) τ)) := by
      intro τ hτ
      rw [Finset.mem_filter] at hτ
      rcases hτ.2 with ⟨j, hf, hm⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hf, hm⟩⟩
    have hcard_bi : (Finset.univ.biUnion (fun j : Fin p =>
        Finset.univ.filter (fun τ =>
          windowConflictFree off t ht (q j) ∧ matchesWindow off t ht (q j) τ))).card ≤
        ∑ j : Fin p, (Finset.univ.filter (fun τ =>
          windowConflictFree off t ht (q j) ∧ matchesWindow off t ht (q j) τ)).card :=
      Finset.card_biUnion_le
    have heach : ∀ j : Fin p,
        (Finset.univ.filter (fun τ =>
          windowConflictFree off t ht (q j) ∧ matchesWindow off t ht (q j) τ)).card ≤ 1 := by
      intro j
      refine Finset.card_le_one.mpr ?_
      intro τ₁ hτ₁ τ₂ hτ₂
      rw [Finset.mem_filter] at hτ₁ hτ₂
      exact matchesWindow_unique ht hτ₁.2.1 hτ₁.2.2 hτ₂.2.2
    have hsum : (∑ j : Fin p,
        (Finset.univ.filter (fun τ =>
          windowConflictFree off t ht (q j) ∧
          matchesWindow off t ht (q j) τ)).card) ≤ p := by
      calc
        (∑ j : Fin p, (Finset.univ.filter _).card) ≤ ∑ _j : Fin p, 1 := Finset.sum_le_sum fun j _ => heach j
        _ = p := by simp
    exact le_trans (Finset.card_le_card hsub) (le_trans hcard_bi hsum)
  have hcard_univ : (Finset.univ : Finset (Fin t → Bool)).card = 2 ^ t := by
    simp [Fintype.card_pi]
  have hlt_univ : matched.card < (Finset.univ : Finset (Fin t → Bool)).card := by
    rw [hcard_univ]; omega
  have hnonempty : (Finset.univ \ matched).Nonempty := by
    refine Finset.sdiff_nonempty.mpr ?_
    intro hsub
    exact not_lt_of_ge (Finset.card_le_card hsub) hlt_univ
  rcases hnonempty with ⟨τ, hτ⟩
  rw [Finset.mem_sdiff, Finset.mem_filter] at hτ
  refine ⟨τ, fun j hf hm => hτ.2 ⟨Finset.mem_univ τ, j, hf, hm⟩⟩

/-- Key invariance step: if two configurations `σ₁, σ₂ : Fin m → Bool` agree on `< off + t`, and on
the window `[off, off + t)` their pattern `τ` matches NO conflict-free query among `q`, then
every query `q j` evaluates identically under `chainPairIndepSys σ₁` and `chainPairIndepSys σ₂`. -/
private theorem chainPair_queries_agree_of_avoiding {m off t p : ℕ} (ht : off + t ≤ m)
    {q : Fin p → Finset (Fin (2 * m))}
    {σ₁ σ₂ : Fin m → Bool}
    (hpref : ∀ i : Fin m, i.val < off + t → σ₁ i = σ₂ i)
    (havoid : ∀ j : Fin p, windowConflictFree off t ht (q j) →
      ¬ matchesWindow off t ht (q j) (fun u : Fin t => σ₁ ⟨off + u.val, by have hu := u.isLt; omega⟩)) :
    ∀ j : Fin p, (chainPairIndepSys σ₁).indep (q j) = (chainPairIndepSys σ₂).indep (q j) := by
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [mem_chainPairIndepSys, mem_chainPairIndepSys]
  suffices hsuff : ∀ σₐ σᵦ : Fin m → Bool,
      (∀ i : Fin m, i.val < off + t → σₐ i = σᵦ i) →
      (windowConflictFree off t ht (q j) →
        ¬ matchesWindow off t ht (q j) (fun u : Fin t => σₐ ⟨off + u.val, by have hu := u.isLt; omega⟩)) →
      ((∀ i : Fin m, ¬(evenPairElem i ∈ q j ∧ oddPairElem i ∈ q j)) ∧
       (∀ i : Fin m, ¬(σₐ i = true ∧ evenPairElem i ∈ q j ∧
         ∀ s : Fin m, s < i → chainElem σₐ s ∈ q j))) →
      ((∀ i : Fin m, ¬(evenPairElem i ∈ q j ∧ oddPairElem i ∈ q j)) ∧
       (∀ i : Fin m, ¬(σᵦ i = true ∧ evenPairElem i ∈ q j ∧
         ∀ s : Fin m, s < i → chainElem σᵦ s ∈ q j))) by
    constructor
    · exact hsuff σ₁ σ₂ hpref (havoid j)
    · refine hsuff σ₂ σ₁ (fun i hi => (hpref i hi).symm) ?_
      intro hf hm
      apply havoid j hf
      intro u
      have hidx : (⟨off + u.val, by have hu := u.isLt; omega⟩ : Fin m).val < off + t := by
        simp
      have hσ := hpref ⟨off + u.val, by have hu := u.isLt; omega⟩ hidx
      have m_u := hm u
      simpa [hσ] using m_u
  rintro σₐ σᵦ hab hno ⟨hpair, hchain⟩
  refine ⟨hpair, fun i ⟨hσi, hevi, halls⟩ => ?_⟩
  by_cases hi_lt : i.val < off + t
  · refine hchain i ⟨(hab i hi_lt).symm ▸ hσi, hevi, fun s hs => ?_⟩
    have hs_lt : s.val < off + t := lt_trans hs hi_lt
    have hch : chainElem σₐ s = chainElem σᵦ s := by
      ext
      simp [chainElem, hab s hs_lt]
    exact hch ▸ halls s hs
  · have hfree : windowConflictFree off t ht (q j) := by
      intro u ⟨hev, hodd⟩
      exact hpair ⟨off + u.val, by have hu := u.isLt; omega⟩ ⟨hev, hodd⟩
    apply hno hfree
    intro u
    have hu_lt : (⟨off + u.val, by have hu := u.isLt; omega⟩ : Fin m) < i := by
      change off + u.val < i.val
      have hu := u.isLt
      omega
    have hmem := halls ⟨off + u.val, by have hu := u.isLt; omega⟩ hu_lt
    have heq_el :
        (⟨2 * (off + u.val) + if σₐ ⟨off + u.val, by have hu := u.isLt; omega⟩ then 1 else 0,
          by have hu := u.isLt; split_ifs <;> omega⟩ : Fin (2 * m)) =
        chainElem σᵦ ⟨off + u.val, by have hu := u.isLt; omega⟩ := by
      ext
      have hidx : (⟨off + u.val, by have hu := u.isLt; omega⟩ : Fin m).val < off + t := by
        simp
      have hσ := hab ⟨off + u.val, by have hu := u.isLt; omega⟩ hidx
      simp [chainElem, hσ]
    exact heq_el ▸ hmem

/-- Recursive adversary theorem for `chainPairIndepSys`: whenever `off + k * (Nat.log 2 p + 1) < m`,
any `k`-round deterministic parallel algorithm agrees on two configurations extending a fixed
prefix `σ₀` that differ at `off + k * (Nat.log 2 p + 1)`. -/
private theorem kuw88_det_lfmis_adversary_aux {m p : ℕ} :
    ∀ (k off : ℕ) (alg : ParQueryAlg (2 * m) p k) (σ₀ : Fin m → Bool),
      off + k * (Nat.log 2 p + 1) < m →
      ∃ σ₁ σ₂ : Fin m → Bool,
        (∀ i : Fin m, i.val < off → σ₁ i = σ₀ i ∧ σ₂ i = σ₀ i) ∧
        alg.eval (chainPairIndepSys σ₁) = alg.eval (chainPairIndepSys σ₂) ∧
        chainBasis σ₁ ≠ chainBasis σ₂ := by
  intro k
  induction k with
  | zero =>
      intro off alg σ₀ hoff
      let idx : Fin m := ⟨off, by omega⟩
      let σ₁ : Fin m → Bool := fun i => if i = idx then false else σ₀ i
      let σ₂ : Fin m → Bool := fun i => if i = idx then true else σ₀ i
      refine ⟨σ₁, σ₂, fun i hi => ?_, ?_, ?_⟩
      · have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl off hi
        simp [σ₁, σ₂, hne]
      · cases alg with
        | done B => rfl
      · intro hbasis
        have hmem1 : evenPairElem idx ∈ chainBasis σ₁ :=
          (evenPairElem_mem_chainBasis_iff σ₁ idx).mpr (by simp [σ₁])
        have hmem2 : evenPairElem idx ∈ chainBasis σ₂ := hbasis ▸ hmem1
        rw [evenPairElem_mem_chainBasis_iff] at hmem2
        simp [σ₂] at hmem2
  | succ k ih =>
      intro off alg σ₀ hbound
      cases alg with
      | step q next =>
          let t := Nat.log 2 p + 1
          have ht_le : off + t ≤ m := by
            have h1 : t ≤ (k + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos k)
            change off + (Nat.log 2 p + 1) ≤ m
            dsimp only [t] at h1
            omega
          have hpow : p < 2 ^ t := Nat.lt_pow_succ_log_self (by norm_num) p
          obtain ⟨τ, havoid⟩ := exists_avoiding_window ht_le hpow q
          let σ₀' : Fin m → Bool := fun i =>
            if h1 : off ≤ i.val then
              if h2 : i.val < off + t then τ ⟨i.val - off, by omega⟩
              else σ₀ i
            else σ₀ i
          have hbound' : (off + t) + k * t < m := by
            calc
              (off + t) + k * t = off + (k + 1) * t := by ring
              _ < m := hbound
          obtain ⟨σ₁, σ₂, hagree', heval', hdiff'⟩ := ih (off + t)
            (next (fun j => (chainPairIndepSys σ₀').indep (q j))) σ₀' hbound'
          have hagree₁_pref : ∀ i : Fin m, i.val < off + t → σ₁ i = σ₀' i :=
            fun i hi => (hagree' i hi).1
          have hagree₂_pref : ∀ i : Fin m, i.val < off + t → σ₂ i = σ₀' i :=
            fun i hi => (hagree' i hi).2
          have hσ₀'_window : ∀ u : Fin t, σ₀' ⟨off + u.val, by have hu := u.isLt; omega⟩ = τ u := by
            intro u
            have hu := u.isLt
            simp [σ₀', hu]
          have hq₁ : ∀ j : Fin p,
              (chainPairIndepSys σ₁).indep (q j) = (chainPairIndepSys σ₀').indep (q j) := by
            refine chainPair_queries_agree_of_avoiding ht_le hagree₁_pref ?_
            intro j hf hm
            apply havoid j hf
            intro u
            have hidx : (⟨off + u.val, by have hu := u.isLt; omega⟩ : Fin m).val < off + t :=
              Nat.add_lt_add_left u.isLt off
            have h1 : σ₁ ⟨off + u.val, by have hu := u.isLt; omega⟩ = τ u := by
              rw [hagree₁_pref _ hidx, hσ₀'_window u]
            simpa [h1] using hm u
          have hq₂ : ∀ j : Fin p,
              (chainPairIndepSys σ₂).indep (q j) = (chainPairIndepSys σ₀').indep (q j) := by
            refine chainPair_queries_agree_of_avoiding ht_le hagree₂_pref ?_
            intro j hf hm
            apply havoid j hf
            intro u
            have hidx : (⟨off + u.val, by have hu := u.isLt; omega⟩ : Fin m).val < off + t :=
              Nat.add_lt_add_left u.isLt off
            have h2 : σ₂ ⟨off + u.val, by have hu := u.isLt; omega⟩ = τ u := by
              rw [hagree₂_pref _ hidx, hσ₀'_window u]
            simpa [h2] using hm u
          refine ⟨σ₁, σ₂, fun i hi => ?_, ?_, hdiff'⟩
          · have h1 := hagree₁_pref i (by omega)
            have h2 := hagree₂_pref i (by omega)
            have hnot : ¬ off ≤ i.val := not_le.mpr hi
            simp only [σ₀', hnot, ↓reduceDIte] at h1 h2
            exact ⟨h1, h2⟩
          · have hans₁ : (fun j => (chainPairIndepSys σ₁).indep (q j)) =
                (fun j => (chainPairIndepSys σ₀').indep (q j)) := funext hq₁
            have hans₂ : (fun j => (chainPairIndepSys σ₂).indep (q j)) =
                (fun j => (chainPairIndepSys σ₀').indep (q j)) := funext hq₂
            simp only [ParQueryAlg.eval]
            rw [hans₁, hans₂]
            exact heval'

/-- **KUW88 Deterministic `Ω(n / log(2p))` Lower Bound for Lexicographically First Basis Search**:
every deterministic `p`-processor parallel algorithm solving `IsLexFirstBasis` on all `2 * m`-element
independence systems requires `r ≥ m / (Nat.log 2 p + 1)` rounds (strictly super-polylogarithmic
for any `p = poly(n)`). -/
theorem kuw88_det_lfmis_lower_bound {m p r : ℕ}
    (hr : r * (Nat.log 2 p + 1) < m)
    (alg : ParQueryAlg (2 * m) p r) :
    ∃ σ : Fin m → Bool, ¬ IsLexFirstBasis (chainPairIndepSys σ) (alg.eval (chainPairIndepSys σ)) := by
  obtain ⟨σ₁, σ₂, _, heval, hdiff⟩ :=
    kuw88_det_lfmis_adversary_aux r 0 alg (fun _ => false) (by simpa using hr)
  by_contra hboth
  push Not at hboth
  have h1 : alg.eval (chainPairIndepSys σ₁) = chainBasis σ₁ :=
    IsLexFirstBasis.unique (hboth σ₁) (chainBasis_isLexFirstBasis σ₁)
  have h2 : alg.eval (chainPairIndepSys σ₂) = chainBasis σ₂ :=
    IsLexFirstBasis.unique (hboth σ₂) (chainBasis_isLexFirstBasis σ₂)
  exact hdiff (h1.symm.trans (heval.trans h2))

/-! ## Section 3: Exact `ℚ` Binomial Concentration and `Ω((n / log(2p))^{1/3})` Partition-Matroid LB -/

/-- Number of elements of `U` mapped to `target` by `g : Fin n → Fin k`. -/
def hitCountFin {n k : ℕ} (U : Finset (Fin n)) (target : Fin k) (g : Fin n → Fin k) : ℕ :=
  (U.filter (fun x => decide (g x = target))).card

/-- Exact rational MGF identity over `g : Fin n → Fin k`:
`∑ g : Fin n → Fin k, r ^ hitCountFin U target g = ((k : ℚ) - 1 + r) ^ U.card * (k : ℚ) ^ (n - U.card)`. -/
theorem sum_pow_hitCountFin {n k : ℕ} (hk : 0 < k) (U : Finset (Fin n)) (target : Fin k)
    (r : ℚ) :
    (∑ g : Fin n → Fin k, r ^ hitCountFin U target g) =
      ((k : ℚ) - 1 + r) ^ U.card * (k : ℚ) ^ (n - U.card) := by
  let F : Fin n → Fin k → ℚ := fun x c => if x ∈ U then (if c = target then r else 1) else 1
  have hprod_sum :
      (∏ x : Fin n, ∑ c : Fin k, F x c) = ∑ g : Fin n → Fin k, ∏ x : Fin n, F x (g x) :=
    Fintype.prod_sum F
  have hlhs :
      (∑ g : Fin n → Fin k, r ^ hitCountFin U target g) =
        ∑ g : Fin n → Fin k, ∏ x : Fin n, F x (g x) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have hsplit :
        (∏ x : Fin n, F x (g x)) =
          (∏ x ∈ U, (if g x = target then r else 1)) * ∏ x ∈ (Finset.univ \ U), (1 : ℚ) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ U)]
      rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun x hx => ?_
        simp [F, hx]
      · refine Finset.prod_congr rfl fun x hx => ?_
        have hxnot : x ∉ U := (Finset.mem_sdiff.mp hx).2
        simp [F, hxnot]
    rw [hsplit, Finset.prod_const_one, mul_one]
    have hfilter_prod :
        (∏ x ∈ U, (if g x = target then r else 1)) =
          (∏ _x ∈ U.filter (fun x => decide (g x = target)), r) *
          (∏ _x ∈ U.filter (fun x => ¬ decide (g x = target)), (1 : ℚ)) := by
      rw [Finset.prod_ite]
      congr 1 <;> congr 1 <;> ext x <;> simp
    rw [hfilter_prod, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  have hrhs :
      (∏ x : Fin n, ∑ c : Fin k, F x c) =
        ((k : ℚ) - 1 + r) ^ U.card * (k : ℚ) ^ (n - U.card) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ U)]
    rw [mul_comm]
    have hU : (∏ x ∈ U, ∑ c : Fin k, F x c) = ((k : ℚ) - 1 + r) ^ U.card := by
      have hterm : ∀ x ∈ U, (∑ c : Fin k, F x c) = (k : ℚ) - 1 + r := by
        intro x hx
        have hsum_ite : (∑ c : Fin k, F x c) =
            (∑ _c : Fin k, (1 : ℚ)) - (1 : ℚ) + r := by
          have hs : (∑ c : Fin k, F x c) = r + ∑ _c ∈ Finset.univ.erase target, (1 : ℚ) := by
            have heq : (∑ c : Fin k, F x c) = ∑ c : Fin k, (if c = target then r else 1) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp [F, hx]
            rw [heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ target)]
            simp only [↓reduceIte, add_right_inj]
            refine Finset.sum_congr rfl fun c hc => ?_
            simp [(Finset.mem_erase.mp hc).1]
          rw [hs]
          have hcard_erase : (Finset.univ.erase target).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ target), Finset.card_fin]
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hcard_erase]
          have hk1 : (1 : ℕ) ≤ k := hk
          rw [Nat.cast_sub hk1]
          ring
        rw [hsum_ite]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      calc
        (∏ x ∈ U, ∑ c : Fin k, F x c) = ∏ _x ∈ U, ((k : ℚ) - 1 + r) := Finset.prod_congr rfl hterm
        _ = ((k : ℚ) - 1 + r) ^ U.card := by rw [Finset.prod_const]
    have hcomp : (∏ x ∈ Finset.univ \ U, ∑ c : Fin k, F x c) = (k : ℚ) ^ (n - U.card) := by
      have hterm : ∀ x ∈ Finset.univ \ U, (∑ c : Fin k, F x c) = (k : ℚ) := by
        intro x hx
        have hxnot : x ∉ U := (Finset.mem_sdiff.mp hx).2
        simp [F, hxnot]
      have hcard_sdiff : (Finset.univ \ U).card = n - U.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      calc
        (∏ x ∈ Finset.univ \ U, ∑ c : Fin k, F x c) = ∏ _x ∈ Finset.univ \ U, (k : ℚ) :=
          Finset.prod_congr rfl hterm
        _ = (k : ℚ) ^ (Finset.univ \ U).card := by rw [Finset.prod_const]
        _ = (k : ℚ) ^ (n - U.card) := by rw [hcard_sdiff]
    rw [hU, hcomp]
  rw [hlhs, ← hprod_sum, hrhs]

/-- Expected MGF over `unifDist (Fin n → Fin k)`. -/
theorem expect_pow_hitCountFin {n k : ℕ} (hk : 0 < k) (U : Finset (Fin n)) (target : Fin k)
    (r : ℚ) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    expect (unifDist (Fin n → Fin k)) (fun g => r ^ hitCountFin U target g) =
      (1 - (k : ℚ)⁻¹ + (k : ℚ)⁻¹ * r) ^ U.card := by
  let _inst : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  unfold expect
  simp only [unifDist_apply, ← Finset.mul_sum, Fintype.card_fun, Fintype.card_fin]
  rw [sum_pow_hitCountFin hk U target r]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hpow : ((k ^ n : ℕ) : ℚ) = (k : ℚ) ^ U.card * (k : ℚ) ^ (n - U.card) := by
    rw [Nat.cast_pow, ← pow_add]
    congr 1
    have hle : U.card ≤ n := by simpa using Finset.card_le_univ U
    exact (Nat.add_sub_cancel' hle).symm
  have hbase : 1 - (k : ℚ)⁻¹ + (k : ℚ)⁻¹ * r = ((k : ℚ) - 1 + r) / (k : ℚ) := by
    field_simp
  rw [hbase, div_pow, hpow]
  have hkne2 : (k : ℚ) ^ (n - U.card) ≠ 0 := pow_ne_zero _ hk_ne
  have hkne3 : (k : ℚ) ^ U.card ≠ 0 := pow_ne_zero _ hk_ne
  field_simp

/-- Elementary factorial bound: `2 ^ (j - 1) ≤ j!` for all `j : ℕ`. -/
private theorem two_pow_pred_le_factorial : ∀ j : ℕ, 2 ^ (j - 1) ≤ Nat.factorial j
  | 0 => by simp
  | 1 => by simp
  | j + 2 => by
      have ih := two_pow_pred_le_factorial (j + 1)
      have hge : 2 ≤ j + 2 := by omega
      calc
        2 ^ (j + 2 - 1) = 2 ^ (j + 1 - 1) * 2 := by simp [pow_succ]
        _ ≤ Nat.factorial (j + 1) * (j + 2) := Nat.mul_le_mul ih hge
        _ = Nat.factorial (j + 2) := by rw [Nat.factorial_succ (j + 1), mul_comm (j + 2)]

/-- Elementary binomial-factorial bound: `Nat.choose k j * Nat.factorial j ≤ k ^ j`. -/
private theorem choose_mul_factorial_le_pow (k : ℕ) :
    ∀ j : ℕ, Nat.choose k j * Nat.factorial j ≤ k ^ j
  | 0 => by simp
  | j + 1 => by
      have ih := choose_mul_factorial_le_pow k j
      have hid := Nat.choose_succ_right_eq k j
      have hsub : k - j ≤ k := Nat.sub_le k j
      calc
        Nat.choose k (j + 1) * Nat.factorial (j + 1)
          = (Nat.choose k (j + 1) * (j + 1)) * Nat.factorial j := by
              rw [Nat.factorial_succ]; ring
        _ = (Nat.choose k j * (k - j)) * Nat.factorial j := by rw [hid]
        _ = (Nat.choose k j * Nat.factorial j) * (k - j) := by ring
        _ ≤ k ^ j * k := Nat.mul_le_mul ih hsub
        _ = k ^ (j + 1) := by rw [pow_succ]

/-- Rational geometric partial-sum bound: `∑ j ∈ range m, (1 / 2 : ℚ) ^ j ≤ 2`. -/
private theorem sum_half_pow_le_two (m : ℕ) : (∑ j ∈ Finset.range m, (1 / 2 : ℚ) ^ j) ≤ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hexact : (∑ j ∈ Finset.range m, (1 / 2 : ℚ) ^ j) = 2 - 2 * (1 / 2 : ℚ) ^ m := by
        clear ih
        induction m with
        | zero => norm_num
        | succ m ih2 =>
            rw [Finset.sum_range_succ, ih2, pow_succ]
            ring
      rw [Finset.sum_range_succ, hexact]
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ m := by positivity
      linarith

/-- Bernoulli's inequality for nonnegative rational increments: `1 + k * a ≤ (1 + a) ^ k`. -/
private theorem one_add_mul_le_pow_nonneg {a : ℚ} (ha : 0 ≤ a) :
    ∀ k : ℕ, 1 + (k : ℚ) * a ≤ (1 + a) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := one_add_mul_le_pow_nonneg ha k
      have hmul : (1 + (k : ℚ) * a) * (1 + a) ≤ (1 + a) ^ k * (1 + a) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hnn : 0 ≤ (k : ℚ) * a ^ 2 := by positivity
      calc
        1 + ((k + 1 : ℕ) : ℚ) * a = 1 + (k : ℚ) * a + a := by push_cast; ring
        _ ≤ (1 + (k : ℚ) * a) * (1 + a) := by nlinarith
        _ ≤ (1 + a) ^ k * (1 + a) := hmul
        _ = (1 + a) ^ (k + 1) := by rw [pow_succ]

/-- For `k ≥ 1` and `0 ≤ x ≤ 1/2`, `(1 + x / k) ^ k ≤ 1 + x + x ^ 2`. -/
theorem one_add_div_pow_le {k : ℕ} (hk : 0 < k) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 + x / (k : ℚ)) ^ k ≤ 1 + x + x ^ 2 := by
  rw [add_comm 1 (x / (k : ℚ)), add_pow]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (x / (k : ℚ)) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) ≤
        if j = 0 then 1 else if j = 1 then x else x ^ 2 * (1 / 2 : ℚ) ^ (j - 2) * (1 / 2 : ℚ) := by
    intro j _
    rw [one_pow, mul_one]
    rcases j with _ | _ | j
    · simp
    · simp [hk_ne]
    · simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, one_ne_zero]
      have hcf : (Nat.choose k (j + 2) : ℚ) * (Nat.factorial (j + 2) : ℚ) ≤ (k : ℚ) ^ (j + 2) := by
        exact_mod_cast choose_mul_factorial_le_pow k (j + 2)
      have hfac : (2 : ℚ) ^ (j + 1) ≤ (Nat.factorial (j + 2) : ℚ) := by
        exact_mod_cast two_pow_pred_le_factorial (j + 2)
      have hfac_pos : (0 : ℚ) < (Nat.factorial (j + 2) : ℚ) := by positivity
      have hch_le : (Nat.choose k (j + 2) : ℚ) ≤ (k : ℚ) ^ (j + 2) / (2 : ℚ) ^ (j + 1) := by
        calc
          (Nat.choose k (j + 2) : ℚ) ≤ (k : ℚ) ^ (j + 2) / (Nat.factorial (j + 2) : ℚ) :=
            (le_div_iff₀ hfac_pos).mpr hcf
          _ ≤ (k : ℚ) ^ (j + 2) / (2 : ℚ) ^ (j + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      have hpow_le : x ^ (j + 2) ≤ x ^ 2 * (1 / 2 : ℚ) ^ j := by
        rw [add_comm j 2, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx1 j) (by positivity)
      have h2_le : (2 : ℚ) ≤ (2 : ℚ) ^ (j + 1) := by
        have : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (by omega) 2
        exact_mod_cast this
      calc
        (x / (k : ℚ)) ^ (j + 2) * (Nat.choose k (j + 2) : ℚ)
          ≤ (x / (k : ℚ)) ^ (j + 2) * ((k : ℚ) ^ (j + 2) / (2 : ℚ) ^ (j + 1)) :=
              mul_le_mul_of_nonneg_left hch_le (by positivity)
        _ = x ^ (j + 2) / (2 : ℚ) ^ (j + 1) := by
              rw [div_pow]
              have hkpow : (k : ℚ) ^ (j + 2) ≠ 0 := pow_ne_zero _ hk_ne
              field_simp
        _ ≤ (x ^ 2 * (1 / 2 : ℚ) ^ j) / (2 : ℚ) ^ (j + 1) :=
              div_le_div_of_nonneg_right hpow_le (by positivity)
        _ ≤ (x ^ 2 * (1 / 2 : ℚ) ^ j) / 2 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) h2_le
        _ = x ^ 2 * (1 / 2 : ℚ) ^ (j + 2 - 2) * (1 / 2 : ℚ) := by
              rw [show j + 2 - 2 = j by omega]
              ring
  have hsum_le :
      (∑ j ∈ Finset.range (k + 1), (x / (k : ℚ)) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) ≤
        ∑ j ∈ Finset.range (k + 1),
          (if j = 0 then (1 : ℚ) else if j = 1 then x else x ^ 2 * (1 / 2 : ℚ) ^ (j - 2) * (1 / 2 : ℚ)) :=
    Finset.sum_le_sum hterm
  refine le_trans hsum_le ?_
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte]
  rcases k with _ | k'
  · omega
  · rw [Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have htail :
        (∑ j ∈ Finset.range k',
          (if j + 1 + 1 = 1 then x else x ^ 2 * (1 / 2 : ℚ) ^ (j + 1 + 1 - 2) * (1 / 2 : ℚ))) =
          x ^ 2 * (1 / 2 : ℚ) * ∑ j ∈ Finset.range k', (1 / 2 : ℚ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne1 : j + 1 + 1 ≠ 1 := by omega
      have hsub : j + 1 + 1 - 2 = j := by omega
      simp only [hne1, ↓reduceIte, hsub]
      ring
    rw [htail]
    have hgeo := sum_half_pow_le_two k'
    have hxsq : (0 : ℚ) ≤ x ^ 2 := by positivity
    nlinarith

/-- For any `k ≥ 1`, `(1 + 1 / k) ^ k ≤ 3`. -/
theorem one_add_inv_pow_le_three {k : ℕ} (hk : 0 < k) : (1 + (k : ℚ)⁻¹) ^ k ≤ 3 := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  rw [← one_div, add_comm 1 _, add_pow]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((1 : ℚ) / (k : ℚ)) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) ≤
        if j = 0 then 1 else (1 / 2 : ℚ) ^ (j - 1) := by
    intro j _
    rw [one_pow, mul_one]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hcf : (Nat.choose k (j + 1) : ℚ) * (Nat.factorial (j + 1) : ℚ) ≤ (k : ℚ) ^ (j + 1) := by
        exact_mod_cast choose_mul_factorial_le_pow k (j + 1)
      have hfac : (2 : ℚ) ^ j ≤ (Nat.factorial (j + 1) : ℚ) := by
        have hnat := two_pow_pred_le_factorial (j + 1)
        simp only [Nat.add_sub_cancel] at hnat
        exact_mod_cast hnat
      have hfac_pos : (0 : ℚ) < (Nat.factorial (j + 1) : ℚ) := by positivity
      have hch_le : (Nat.choose k (j + 1) : ℚ) ≤ (k : ℚ) ^ (j + 1) / (2 : ℚ) ^ j := by
        calc
          (Nat.choose k (j + 1) : ℚ) ≤ (k : ℚ) ^ (j + 1) / (Nat.factorial (j + 1) : ℚ) :=
            (le_div_iff₀ hfac_pos).mpr hcf
          _ ≤ (k : ℚ) ^ (j + 1) / (2 : ℚ) ^ j :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      calc
        ((1 : ℚ) / (k : ℚ)) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ)
          ≤ ((1 : ℚ) / (k : ℚ)) ^ (j + 1) * ((k : ℚ) ^ (j + 1) / (2 : ℚ) ^ j) :=
              mul_le_mul_of_nonneg_left hch_le (by positivity)
        _ = (1 / 2 : ℚ) ^ j := by
              have hr : (1 / 2 : ℚ) ^ j = 1 / (2 : ℚ) ^ j := by rw [div_pow, one_pow]
              rw [div_pow, one_pow, hr]
              have hkpow : (k : ℚ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hk_ne
              have hpow2 : (2 : ℚ) ^ j ≠ 0 := by positivity
              field_simp
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  linarith [sum_half_pow_le_two k]

/-- For any `k ≥ 1`, `2 ≤ (1 + 1 / k) ^ k` by Bernoulli's inequality. -/
theorem two_le_one_add_inv_pow {k : ℕ} (hk : 0 < k) : (2 : ℚ) ≤ (1 + (k : ℚ)⁻¹) ^ k := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hb := one_add_mul_le_pow_nonneg (show (0 : ℚ) ≤ (k : ℚ)⁻¹ by positivity) k
  have hmul : 1 + (k : ℚ) * (k : ℚ)⁻¹ = 2 := by field_simp; ring
  linarith

/-- For `k ≥ 1` and `0 ≤ x ≤ 1 / 2`, `(1 - x / k) ^ k ≤ 1 / (1 + x)`. -/
theorem one_sub_div_pow_le {k : ℕ} (hk : 0 < k) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x / (k : ℚ)) ^ k ≤ 1 / (1 + x) := by
  have hsub_nn : 0 ≤ 1 - x / (k : ℚ) := by
    have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hdiv : x / (k : ℚ) ≤ 1 / 2 :=
      div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
    linarith
  have hadd_pos : 0 < 1 + x / (k : ℚ) := by positivity
  have hmul_le : (1 - x / (k : ℚ)) * (1 + x / (k : ℚ)) ≤ 1 := by nlinarith [sq_nonneg (x / (k : ℚ))]
  have hpow_le : (1 - x / (k : ℚ)) ^ k * (1 + x / (k : ℚ)) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hsub_nn (le_of_lt hadd_pos)) hmul_le
  have hbern : 1 + x ≤ (1 + x / (k : ℚ)) ^ k := by
    have hb := one_add_mul_le_pow_nonneg (show (0 : ℚ) ≤ x / (k : ℚ) by positivity) k
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hEq : (k : ℚ) * (x / (k : ℚ)) = x := by field_simp
    linarith
  have hpos1 : (0 : ℚ) < 1 + x := by linarith
  have h1 : (1 - x / (k : ℚ)) ^ k * (1 + x) ≤ (1 - x / (k : ℚ)) ^ k * (1 + x / (k : ℚ)) ^ k :=
    mul_le_mul_of_nonneg_left hbern (pow_nonneg hsub_nn k)
  exact (le_div_iff₀ hpos1).mpr (le_trans h1 hpow_le)

/-- Pure rational arithmetic bound `3 ^ (16 * L) / 2 ^ (32 * L) ≤ (1 / 2 : ℚ) ^ (6 * L)`. -/
private theorem three_16_div_two_32_le (L : ℕ) :
    (3 : ℚ) ^ (16 * L) / (2 : ℚ) ^ (32 * L) ≤ (1 / 2 : ℚ) ^ (6 * L) := by
  have hbase : ((3 : ℚ) ^ 16 / (2 : ℚ) ^ 32) ≤ (1 / 2 : ℚ) ^ 6 := by norm_num
  have hpow := pow_le_pow_left₀ (by positivity) hbase L
  calc
    (3 : ℚ) ^ (16 * L) / (2 : ℚ) ^ (32 * L)
      = ((3 : ℚ) ^ 16 / (2 : ℚ) ^ 32) ^ L := by rw [div_pow, ← pow_mul, ← pow_mul]
    _ ≤ ((1 / 2 : ℚ) ^ 6) ^ L := hpow
    _ = (1 / 2 : ℚ) ^ (6 * L) := by rw [← pow_mul]

/-- Pure rational Chernoff upper tail for `hitCountFin U target` over `unifDist (Fin n → Fin k)`. -/
theorem probEvent_hitCountFin_upper {n k K L mu_top Δ a : ℕ}
    (hk : 0 < k) (hK : 8 ≤ K) (U : Finset (Fin n)) (target : Fin k)
    (hU : U.card ≤ k * mu_top) (hmu : mu_top ≤ 8 * L * K ^ 2)
    (hΔ : 32 * L * K ≤ Δ) (ha : mu_top + Δ ≤ a) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    probEvent (unifDist (Fin n → Fin k)) (fun g => decide (a ≤ hitCountFin U target g)) ≤
      (1 / 2 : ℚ) ^ (6 * L) := by
  let _inst : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let r : ℚ := 1 + (K : ℚ)⁻¹
  have hKpos : 0 < K := by omega
  have hr1 : 1 ≤ r := by dsimp [r]; linarith [show (0 : ℚ) ≤ (K : ℚ)⁻¹ by positivity]
  have hr_pos : 0 < r := by positivity
  have hmarkov := markov_probEvent (unifDist (Fin n → Fin k))
    (fun g => r ^ hitCountFin U target g) (fun g => by positivity) (c := r ^ a)
  have hprob_le :
      probEvent (unifDist (Fin n → Fin k)) (fun g => decide (a ≤ hitCountFin U target g)) ≤
        probEvent (unifDist (Fin n → Fin k)) (fun g => decide (r ^ a ≤ r ^ hitCountFin U target g)) := by
    refine probEvent_mono _ fun g hg => ?_
    rw [decide_eq_true_eq] at hg ⊢
    exact pow_le_pow_right₀ hr1 hg
  have hm_le : r ^ a * probEvent (unifDist (Fin n → Fin k))
      (fun g => decide (r ^ a ≤ r ^ hitCountFin U target g)) ≤
      (1 + (K : ℚ)⁻¹ / (k : ℚ)) ^ U.card := by
    rw [expect_pow_hitCountFin hk U target r] at hmarkov
    have hbase : 1 - (k : ℚ)⁻¹ + (k : ℚ)⁻¹ * r = 1 + (K : ℚ)⁻¹ / (k : ℚ) := by
      dsimp [r]
      ring
    rwa [hbase] at hmarkov
  have hstep1 : (1 + (K : ℚ)⁻¹ / (k : ℚ)) ^ U.card ≤
      ((1 + (K : ℚ)⁻¹ / (k : ℚ)) ^ k) ^ mu_top := by
    have hge1 : 1 ≤ 1 + (K : ℚ)⁻¹ / (k : ℚ) := by linarith [show (0 : ℚ) ≤ (K : ℚ)⁻¹ / (k : ℚ) by positivity]
    calc
      (1 + (K : ℚ)⁻¹ / (k : ℚ)) ^ U.card
        ≤ (1 + (K : ℚ)⁻¹ / (k : ℚ)) ^ (k * mu_top) := pow_le_pow_right₀ hge1 hU
      _ = ((1 + (K : ℚ)⁻¹ / (k : ℚ)) ^ k) ^ mu_top := by rw [pow_mul]
  have hx1 : (K : ℚ)⁻¹ ≤ 1 / 2 := by
    have hK2 : (2 : ℚ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
    simpa [one_div] using inv_anti₀ (by norm_num) hK2
  have hpowk : (1 + (K : ℚ)⁻¹ / (k : ℚ)) ^ k ≤ r * (1 + ((K : ℚ) ^ 2)⁻¹) := by
    have h1 := one_add_div_pow_le hk (by positivity) hx1
    refine le_trans h1 ?_
    dsimp [r]
    have hnn : 0 ≤ (K : ℚ)⁻¹ * ((K : ℚ) ^ 2)⁻¹ := by positivity
    calc
      1 + (K : ℚ)⁻¹ + ((K : ℚ)⁻¹) ^ 2 = 1 + (K : ℚ)⁻¹ + ((K : ℚ) ^ 2)⁻¹ := by rw [inv_pow]
      _ ≤ 1 + (K : ℚ)⁻¹ + ((K : ℚ) ^ 2)⁻¹ + (K : ℚ)⁻¹ * ((K : ℚ) ^ 2)⁻¹ := by linarith
      _ = (1 + (K : ℚ)⁻¹) * (1 + ((K : ℚ) ^ 2)⁻¹) := by ring
  have hr_pow_a : r ^ (mu_top + Δ) ≤ r ^ a := pow_le_pow_right₀ hr1 ha
  have hfinal_num :
      ((1 + (K : ℚ)⁻¹ / (k : ℚ)) ^ k) ^ mu_top ≤ r ^ mu_top * (1 + ((K : ℚ) ^ 2)⁻¹) ^ mu_top := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hpowk mu_top
  have hcancel :
      (1 + ((K : ℚ) ^ 2)⁻¹) ^ mu_top ≤ (3 : ℚ) ^ (8 * L) := by
    have hge1 : 1 ≤ 1 + ((K : ℚ) ^ 2)⁻¹ := by linarith [show (0 : ℚ) ≤ ((K : ℚ) ^ 2)⁻¹ by positivity]
    calc
      (1 + ((K : ℚ) ^ 2)⁻¹) ^ mu_top
        ≤ (1 + ((K : ℚ) ^ 2)⁻¹) ^ (8 * L * K ^ 2) := pow_le_pow_right₀ hge1 hmu
      _ = ((1 + ((K ^ 2 : ℕ) : ℚ)⁻¹) ^ (K ^ 2)) ^ (8 * L) := by
            rw [mul_comm (8 * L) (K ^ 2), pow_mul]; push_cast; rfl
      _ ≤ (3 : ℚ) ^ (8 * L) :=
            pow_le_pow_left₀ (by positivity) (one_add_inv_pow_le_three (by positivity)) (8 * L)
  have hden : (2 : ℚ) ^ (32 * L) ≤ r ^ Δ := by
    have h2 : (2 : ℚ) ≤ r ^ K := two_le_one_add_inv_pow hKpos
    calc
      (2 : ℚ) ^ (32 * L) ≤ (r ^ K) ^ (32 * L) := pow_le_pow_left₀ (by norm_num) h2 (32 * L)
      _ = r ^ (32 * L * K) := by rw [← pow_mul, mul_comm K (32 * L)]
      _ ≤ r ^ Δ := pow_le_pow_right₀ hr1 hΔ
  have hr_mu_pos : 0 < r ^ mu_top := pow_pos hr_pos mu_top
  have hr_Δ_pos : 0 < r ^ Δ := pow_pos hr_pos Δ
  have hr_a_pos : 0 < r ^ a := pow_pos hr_pos a
  have hprob_upper :
      probEvent (unifDist (Fin n → Fin k)) (fun g => decide (r ^ a ≤ r ^ hitCountFin U target g)) ≤
        (r ^ mu_top * (1 + ((K : ℚ) ^ 2)⁻¹) ^ mu_top) / r ^ (mu_top + Δ) := by
    refine le_trans ((le_div_iff₀' hr_a_pos).mpr (le_trans hm_le (le_trans hstep1 hfinal_num))) ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hr_pow_a
  have hsimp :
      (r ^ mu_top * (1 + ((K : ℚ) ^ 2)⁻¹) ^ mu_top) / r ^ (mu_top + Δ) =
        (1 + ((K : ℚ) ^ 2)⁻¹) ^ mu_top / r ^ Δ := by
    rw [pow_add]
    have hne : r ^ mu_top ≠ 0 := ne_of_gt hr_mu_pos
    field_simp
  have hbound :
      (1 + ((K : ℚ) ^ 2)⁻¹) ^ mu_top / r ^ Δ ≤ (3 : ℚ) ^ (8 * L) / (2 : ℚ) ^ (32 * L) :=
    div_le_div₀ (by positivity) hcancel (by positivity) hden
  have h3_le : (3 : ℚ) ^ (8 * L) ≤ (3 : ℚ) ^ (16 * L) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact le_trans hprob_le (le_trans hprob_upper (hsimp ▸ le_trans hbound
    (le_trans (div_le_div_of_nonneg_right h3_le (by positivity)) (three_16_div_two_32_le L))))

/-- Pure rational Chernoff lower tail for `hitCountFin U target` over `unifDist (Fin n → Fin k)`. -/
theorem probEvent_hitCountFin_lower {n k K L mu_bot Δ a : ℕ}
    (hk : 0 < k) (hK : 8 ≤ K) (U : Finset (Fin n)) (target : Fin k)
    (hU : k * mu_bot ≤ U.card) (hmu : mu_bot ≤ 8 * L * K ^ 2)
    (hΔ : 32 * L * K ≤ Δ) (ha : a + Δ ≤ mu_bot) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    probEvent (unifDist (Fin n → Fin k)) (fun g => decide (hitCountFin U target g ≤ a)) ≤
      (1 / 2 : ℚ) ^ (6 * L) := by
  let _inst : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let r : ℚ := 1 - (K : ℚ)⁻¹
  have hKpos : 0 < K := by omega
  have hK2 : (2 : ℚ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  have hx1 : (K : ℚ)⁻¹ ≤ 1 / 2 := by simpa [one_div] using inv_anti₀ (by norm_num) hK2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_le1 : r ≤ 1 := by dsimp [r]; linarith [show (0 : ℚ) ≤ (K : ℚ)⁻¹ by positivity]
  have hprob_le :
      probEvent (unifDist (Fin n → Fin k)) (fun g => decide (hitCountFin U target g ≤ a)) ≤
        probEvent (unifDist (Fin n → Fin k)) (fun g => decide (r ^ a ≤ r ^ hitCountFin U target g)) := by
    refine probEvent_mono _ fun g hg => ?_
    rw [decide_eq_true_eq] at hg ⊢
    exact pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 hg
  have hmarkov := markov_probEvent (unifDist (Fin n → Fin k))
    (fun g => r ^ hitCountFin U target g) (fun g => by positivity) (c := r ^ a)
  rw [expect_pow_hitCountFin hk U target r] at hmarkov
  have hbase : 1 - (k : ℚ)⁻¹ + (k : ℚ)⁻¹ * r = 1 - (K : ℚ)⁻¹ / (k : ℚ) := by
    dsimp [r]
    ring
  rw [hbase] at hmarkov
  have hsub_nn : 0 ≤ 1 - (K : ℚ)⁻¹ / (k : ℚ) := by
    have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have : (K : ℚ)⁻¹ / (k : ℚ) ≤ 1 / 2 := div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
    linarith
  have hsub_le1 : 1 - (K : ℚ)⁻¹ / (k : ℚ) ≤ 1 := by linarith [show (0 : ℚ) ≤ (K : ℚ)⁻¹ / (k : ℚ) by positivity]
  have hstep1 : (1 - (K : ℚ)⁻¹ / (k : ℚ)) ^ U.card ≤
      ((1 - (K : ℚ)⁻¹ / (k : ℚ)) ^ k) ^ mu_bot := by
    calc
      (1 - (K : ℚ)⁻¹ / (k : ℚ)) ^ U.card
        ≤ (1 - (K : ℚ)⁻¹ / (k : ℚ)) ^ (k * mu_bot) :=
          pow_le_pow_of_le_one hsub_nn hsub_le1 hU
      _ = ((1 - (K : ℚ)⁻¹ / (k : ℚ)) ^ k) ^ mu_bot := by rw [pow_mul]
  have hpowk : (1 - (K : ℚ)⁻¹ / (k : ℚ)) ^ k ≤ 1 / (1 + (K : ℚ)⁻¹) :=
    one_sub_div_pow_le hk (by positivity) hx1
  have hstep2 : ((1 - (K : ℚ)⁻¹ / (k : ℚ)) ^ k) ^ mu_bot ≤ (1 / (1 + (K : ℚ)⁻¹)) ^ mu_bot :=
    pow_le_pow_left₀ (pow_nonneg hsub_nn k) hpowk mu_bot
  have hra_pos : 0 < r ^ a := pow_pos hr_pos a
  have hdiv_r :
      (1 / (1 + (K : ℚ)⁻¹)) ^ mu_bot / r ^ a ≤
        ((1 / (1 + (K : ℚ)⁻¹)) / r) ^ mu_bot * r ^ Δ := by
    have ha_le : r ^ mu_bot ≤ r ^ (a + Δ) :=
      pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 ha
    have ha_rw : (1 : ℚ) / r ^ a = r ^ Δ / r ^ (a + Δ) := by
      rw [pow_add]
      have : r ^ Δ ≠ 0 := ne_of_gt (pow_pos hr_pos Δ)
      field_simp
    calc
      (1 / (1 + (K : ℚ)⁻¹)) ^ mu_bot / r ^ a
        = (1 / (1 + (K : ℚ)⁻¹)) ^ mu_bot * (1 / r ^ a) := div_eq_mul_one_div _ _
      _ = (1 / (1 + (K : ℚ)⁻¹)) ^ mu_bot * (r ^ Δ / r ^ (a + Δ)) := by rw [ha_rw]
      _ ≤ (1 / (1 + (K : ℚ)⁻¹)) ^ mu_bot * (r ^ Δ / r ^ mu_bot) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (pow_pos hr_pos mu_bot) ha_le
      _ = ((1 / (1 + (K : ℚ)⁻¹)) / r) ^ mu_bot * r ^ Δ := by
            rw [div_pow]; ring
  have hratio : (1 / (1 + (K : ℚ)⁻¹)) / r ≤ (1 + ((K : ℚ) ^ 2)⁻¹) ^ 2 := by
    dsimp [r]
    have hK0 : (K : ℚ) ≠ 0 := by positivity
    have hsq_pos : 0 < 1 - ((K : ℚ) ^ 2)⁻¹ := by
      have hKsq : ((K : ℚ) ^ 2)⁻¹ ≤ 1 / 4 := by rw [← inv_pow]; nlinarith [hx1]
      linarith
    have hprod : (1 + (K : ℚ)⁻¹) * (1 - (K : ℚ)⁻¹) = 1 - ((K : ℚ) ^ 2)⁻¹ := by
      field_simp; ring
    have hinv_le : (1 - ((K : ℚ) ^ 2)⁻¹)⁻¹ ≤ 1 + 2 * ((K : ℚ) ^ 2)⁻¹ := by
      refine (inv_le_iff_one_le_mul₀ hsq_pos).mpr ?_
      have hx2 : ((K : ℚ) ^ 2)⁻¹ ≤ 1 / 2 := by
        have hsqinv : ((K : ℚ) ^ 2)⁻¹ = (K : ℚ)⁻¹ * (K : ℚ)⁻¹ := by rw [← inv_pow, sq]
        nlinarith [hx1]
      have hlin : (1 - ((K : ℚ) ^ 2)⁻¹) * (1 + 2 * ((K : ℚ) ^ 2)⁻¹) =
          1 + ((K : ℚ) ^ 2)⁻¹ * (1 - 2 * ((K : ℚ) ^ 2)⁻¹) := by ring
      rw [mul_comm, hlin]
      have hterm_nn : 0 ≤ ((K : ℚ) ^ 2)⁻¹ * (1 - 2 * ((K : ℚ) ^ 2)⁻¹) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    calc
      (1 / (1 + (K : ℚ)⁻¹)) / (1 - (K : ℚ)⁻¹) = (1 - ((K : ℚ) ^ 2)⁻¹)⁻¹ := by
        rw [← hprod, one_div, div_eq_mul_inv, mul_inv_rev, mul_comm (1 - (K : ℚ)⁻¹)⁻¹]
      _ ≤ 1 + 2 * ((K : ℚ) ^ 2)⁻¹ := hinv_le
      _ ≤ (1 + ((K : ℚ) ^ 2)⁻¹) ^ 2 := by
            have hsq : (1 + ((K : ℚ) ^ 2)⁻¹) ^ 2 = 1 + 2 * ((K : ℚ) ^ 2)⁻¹ + (((K : ℚ) ^ 2)⁻¹) ^ 2 := by ring
            nlinarith [sq_nonneg ((K : ℚ) ^ 2)⁻¹]
  have hnum_le : ((1 / (1 + (K : ℚ)⁻¹)) / r) ^ mu_bot ≤ (3 : ℚ) ^ (16 * L) := by
    have h1 := pow_le_pow_left₀ (by positivity) hratio mu_bot
    have hge1 : 1 ≤ 1 + ((K : ℚ) ^ 2)⁻¹ := by linarith [show (0 : ℚ) ≤ ((K : ℚ) ^ 2)⁻¹ by positivity]
    calc
      ((1 / (1 + (K : ℚ)⁻¹)) / r) ^ mu_bot
        ≤ ((1 + ((K : ℚ) ^ 2)⁻¹) ^ 2) ^ mu_bot := h1
      _ = (1 + ((K : ℚ) ^ 2)⁻¹) ^ (2 * mu_bot) := by rw [← pow_mul]
      _ ≤ (1 + ((K : ℚ) ^ 2)⁻¹) ^ (16 * L * K ^ 2) :=
            pow_le_pow_right₀ hge1 (by nlinarith)
      _ = ((1 + ((K ^ 2 : ℕ) : ℚ)⁻¹) ^ (K ^ 2)) ^ (16 * L) := by
            rw [mul_comm (16 * L) (K ^ 2), pow_mul]; push_cast; rfl
      _ ≤ (3 : ℚ) ^ (16 * L) :=
            pow_le_pow_left₀ (by positivity) (one_add_inv_pow_le_three (by positivity)) (16 * L)
  have hr_pow_K : r ^ K ≤ 1 / 2 := by
    have hmul1 : r * (1 + (K : ℚ)⁻¹) ≤ 1 := by
      dsimp [r]; nlinarith [sq_nonneg (K : ℚ)⁻¹]
    have hpow1 : r ^ K * (1 + (K : ℚ)⁻¹) ^ K ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (le_of_lt hr_pos) (by positivity)) hmul1
    have h2 : (2 : ℚ) ≤ (1 + (K : ℚ)⁻¹) ^ K := two_le_one_add_inv_pow hKpos
    have hpow2 : r ^ K * 2 ≤ r ^ K * (1 + (K : ℚ)⁻¹) ^ K :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt hr_pos) K)
    linarith
  have hden_le : r ^ Δ ≤ (1 / 2 : ℚ) ^ (32 * L) := by
    calc
      r ^ Δ ≤ r ^ (32 * L * K) := pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 hΔ
      _ = (r ^ K) ^ (32 * L) := by rw [← pow_mul, mul_comm K (32 * L)]
      _ ≤ (1 / 2 : ℚ) ^ (32 * L) := pow_le_pow_left₀ (by positivity) hr_pow_K (32 * L)
  have hcombine :
      ((1 / (1 + (K : ℚ)⁻¹)) / r) ^ mu_bot * r ^ Δ ≤ (3 : ℚ) ^ (16 * L) / (2 : ℚ) ^ (32 * L) := by
    have heq : (3 : ℚ) ^ (16 * L) / (2 : ℚ) ^ (32 * L) = (3 : ℚ) ^ (16 * L) * (1 / 2 : ℚ) ^ (32 * L) := by
      rw [div_eq_mul_one_div]
      congr 1
      rw [← one_div_pow]
    rw [heq]
    exact mul_le_mul hnum_le hden_le (by positivity) (by positivity)
  have hm_div : probEvent (unifDist (Fin n → Fin k))
      (fun g => decide (r ^ a ≤ r ^ hitCountFin U target g)) ≤
      ((1 / (1 + (K : ℚ)⁻¹)) ^ mu_bot) / r ^ a :=
    (le_div_iff₀' hra_pos).mpr (le_trans hmarkov (le_trans hstep1 hstep2))
  exact le_trans hprob_le (le_trans hm_div (le_trans hdiv_r (le_trans hcombine (three_16_div_two_32_le L))))

/-- Quadratic capacity schedule `t_j = 512 * L * (j + 1)^2` for the hard partition-matroid
distribution. -/
def kuwCapacity (L m : ℕ) (j : Fin m) : ℕ :=
  512 * L * (j.val + 1) ^ 2

/-- Idealized round-`s` oracle answer ignoring blocks strictly above `s`. -/
def idealIndep (n m L : ℕ) (f : Fin n → Fin m) (s : ℕ) (Q : Finset (Fin n)) : Bool :=
  decide (∀ j : Fin m, j.val ≤ s → blockHitCount f j Q ≤ kuwCapacity L m j)

/-- Idealized evaluation of `alg` using `idealIndep` from starting round `s`. -/
def idealEval (n m L : ℕ) : ∀ {p k : ℕ}, ℕ → ParQueryAlg n p k → (Fin n → Fin m) → Finset (Fin n)
  | _, 0, _, ParQueryAlg.done B, _ => B
  | _, _ + 1, s, ParQueryAlg.step q next, f =>
      idealEval n m L (s + 1) (next (fun j => idealIndep n m L f s (q j))) f

/-- Boolean indicator that every query made along `idealEval` agrees with the true partition
matroid oracle `thresholdPartitionSys f (kuwCapacity L m)`. -/
def idealQueriesAgree (n m L : ℕ) :
    ∀ {p k : ℕ}, ℕ → ParQueryAlg n p k → (Fin n → Fin m) → Bool
  | _, 0, _, ParQueryAlg.done _, _ => true
  | _, _ + 1, s, ParQueryAlg.step q next, f =>
      decide (∀ j : Fin _,
        idealIndep n m L f s (q j) = (thresholdPartitionSys f (kuwCapacity L m)).indep (q j)) &&
      idealQueriesAgree n m L (s + 1) (next (fun j => idealIndep n m L f s (q j))) f

/-- Whenever `idealQueriesAgree 0 alg f = true`, the actual algorithm output equals `idealEval 0 alg f`. -/
theorem eval_eq_idealEval_of_agree {n m L p : ℕ} :
    ∀ {k : ℕ} (s : ℕ) (alg : ParQueryAlg n p k) (f : Fin n → Fin m),
      idealQueriesAgree n m L s alg f = true →
      alg.eval (thresholdPartitionSys f (kuwCapacity L m)) = idealEval n m L s alg f := by
  intro k s alg f hagree
  induction alg generalizing s with
  | done B => rfl
  | step q next ih =>
      simp only [idealQueriesAgree, Bool.and_eq_true, decide_eq_true_eq] at hagree
      have hans : (fun j => (thresholdPartitionSys f (kuwCapacity L m)).indep (q j)) =
          (fun j => idealIndep n m L f s (q j)) := by
        funext j
        exact (hagree.1 j).symm
      simp only [ParQueryAlg.eval, idealEval, hans]
      exact ih _ (s + 1) hagree.2

/-- Prefix coloring projection retaining only elements mapped to blocks `< s`. -/
def projBelow {n m : ℕ} (s : ℕ) (f : Fin n → Fin m) (x : Fin n) : Option (Fin s) :=
  if h : (f x).val < s then some ⟨(f x).val, h⟩ else none

/-- Combining a prefix projection `φ : Fin n → Option (Fin s)` with a suffix coloring
`g : Fin n → Fin (m - s)` (requires `s ≤ m`). -/
def combineColoring {n m s : ℕ} (hs : s ≤ m) (φ : Fin n → Option (Fin s))
    (g : Fin n → Fin (m - s)) (x : Fin n) : Fin m :=
  match φ x with
  | some j => ⟨j.val, lt_of_lt_of_le j.isLt hs⟩
  | none => ⟨s + (g x).val, by have hg := (g x).isLt; omega⟩

/-- `projBelow s` recovers `φ` on `combineColoring hs φ g`. -/
theorem projBelow_combineColoring {n m s : ℕ} (hs : s ≤ m) (φ : Fin n → Option (Fin s))
    (g : Fin n → Fin (m - s)) :
    projBelow s (combineColoring hs φ g) = φ := by
  funext x
  unfold projBelow combineColoring
  cases h : φ x with
  | some j =>
      have hj := j.isLt
      simp [hj]
  | none =>
      have hnot : ¬ s + (g x).val < s := by omega
      simp [hnot]

/-- Lower blocks `< s` have identical hit counts for `combineColoring hs φ g` depending only on `φ`. -/
theorem blockHitCount_combine_lt {n m s : ℕ} (hs : s ≤ m) (φ : Fin n → Option (Fin s))
    (g : Fin n → Fin (m - s)) {j : Fin m} (hj : j.val < s) (Q : Finset (Fin n)) :
    blockHitCount (combineColoring hs φ g) j Q =
      (Q.filter (fun x => decide (φ x = some ⟨j.val, hj⟩))).card := by
  unfold blockHitCount combineColoring
  congr 1
  ext x
  simp only [Finset.mem_filter, decide_eq_true_eq, and_congr_right_iff]
  intro _
  cases h : φ x with
  | some a =>
      simp only [Option.some.injEq, Fin.ext_iff]
  | none =>
      have hne : (⟨s + (g x).val, by have hg := (g x).isLt; omega⟩ : Fin m) ≠ j := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      simp [hne]

/-- Upper blocks `s + u` (`u : Fin (m - s)`) count hits inside the unrevealed set
`U(φ) = {x | φ x = none}` via `hitCountFin`. -/
theorem blockHitCount_combine_ge {n m s : ℕ} (hs : s ≤ m) (φ : Fin n → Option (Fin s))
    (g : Fin n → Fin (m - s)) (u : Fin (m - s)) (Q : Finset (Fin n)) :
    blockHitCount (combineColoring hs φ g) ⟨s + u.val, by have hu := u.isLt; omega⟩ Q =
      hitCountFin (Q.filter (fun x => decide (φ x = none))) u g := by
  unfold blockHitCount hitCountFin combineColoring
  congr 1
  ext x
  simp only [Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hxQ, hfx⟩
    cases h : φ x with
    | some a =>
        exfalso
        simp only [h] at hfx
        have hv := congrArg Fin.val hfx
        have ha := a.isLt
        dsimp at hv
        omega
    | none =>
        simp only [h] at hfx
        have hv := congrArg Fin.val hfx
        dsimp at hv
        exact ⟨⟨hxQ, rfl⟩, Fin.ext (by omega)⟩
  · rintro ⟨⟨hxQ, hnone⟩, rfl⟩
    refine ⟨hxQ, ?_⟩
    simp [hnone]

/-- Fiber counting identity via `Fintype.prod_sum`: summing over all suffix colorings
`g : Fin n → Fin (m - s)` weights each coloring `f` satisfying `projBelow s f = φ` by exactly
`(m - s) ^ known.card`, where `known = {x | φ x ≠ none}`. -/
theorem sum_fiber_combineColoring {n m s : ℕ} (hs : s ≤ m) (φ : Fin n → Option (Fin s))
    (E : (Fin n → Fin m) → ℚ) :
    (∑ g : Fin n → Fin (m - s), E (combineColoring hs φ g)) =
      (m - s : ℚ) ^ (Finset.univ.filter (fun x : Fin n => decide (φ x ≠ none))).card *
        ∑ f : Fin n → Fin m, if projBelow s f = φ then E f else 0 := by
  let known := Finset.univ.filter (fun x : Fin n => decide (φ x ≠ none))
  have hexpand : ∀ g : Fin n → Fin (m - s),
      E (combineColoring hs φ g) =
        ∑ f : Fin n → Fin m, if combineColoring hs φ g = f then E f else 0 := by
    intro g
    symm
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc
    (∑ g : Fin n → Fin (m - s), E (combineColoring hs φ g))
      = ∑ g : Fin n → Fin (m - s),
          ∑ f : Fin n → Fin m, if combineColoring hs φ g = f then E f else 0 :=
          Finset.sum_congr rfl fun g _ => hexpand g
    _ = ∑ f : Fin n → Fin m,
          ∑ g : Fin n → Fin (m - s), if combineColoring hs φ g = f then E f else 0 :=
          Finset.sum_comm
    _ = ∑ f : Fin n → Fin m,
          (∑ g : Fin n → Fin (m - s), if combineColoring hs φ g = f then (1 : ℚ) else 0) * E f := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> ring
    _ = ∑ f : Fin n → Fin m,
          ((m - s : ℚ) ^ known.card * if projBelow s f = φ then E f else 0) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          let F : Fin n → Fin (m - s) → ℚ := fun x c =>
            if (match φ x with
                | some j => (⟨j.val, lt_of_lt_of_le j.isLt hs⟩ : Fin m)
                | none => ⟨s + c.val, by have hc := c.isLt; omega⟩) = f x
            then 1 else 0
          have hprod :
              (∑ g : Fin n → Fin (m - s), if combineColoring hs φ g = f then (1 : ℚ) else 0) =
                ∏ x : Fin n, ∑ c : Fin (m - s), F x c := by
            rw [Fintype.prod_sum F]
            refine Finset.sum_congr rfl fun g _ => ?_
            by_cases heq : combineColoring hs φ g = f
            · simp only [heq, ↓reduceIte]
              symm
              refine Finset.prod_eq_one fun x _ => ?_
              have hx := congrFun heq x
              dsimp [combineColoring] at hx
              dsimp [F]
              simp only [hx, ↓reduceIte]
            · simp only [heq, ↓reduceIte]
              have hex : ∃ x : Fin n, combineColoring hs φ g x ≠ f x := by
                by_contra hno
                push Not at hno
                exact heq (funext hno)
              rcases hex with ⟨x₀, hx₀⟩
              symm
              refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
              dsimp [combineColoring] at hx₀
              dsimp [F]
              simp only [hx₀, ↓reduceIte]
          rw [hprod]
          by_cases hproj : projBelow s f = φ
          · simp only [hproj, ↓reduceIte]
            have hcoord : ∀ x : Fin n,
                (∑ c : Fin (m - s), F x c) = if φ x ≠ none then (m - s : ℚ) else 1 := by
              intro x
              have hpx : projBelow s f x = φ x := congrFun hproj x
              unfold projBelow at hpx
              cases hφx : φ x with
              | some j =>
                  have hif : (if (some j : Option (Fin s)) ≠ none then (m - s : ℚ) else 1) = (m - s : ℚ) := by simp
                  rw [hif]
                  simp only [hφx] at hpx
                  split_ifs at hpx with hlt
                  · have hfx_eq : f x = ⟨j.val, lt_of_lt_of_le j.isLt hs⟩ := by
                      have hval := congrArg Fin.val (Option.some.inj hpx)
                      ext
                      exact hval
                    have hsum_c : (∑ c : Fin (m - s), F x c) = ∑ _c : Fin (m - s), (1 : ℚ) := by
                      refine Finset.sum_congr rfl fun c _ => ?_
                      dsimp [F]
                      rw [hφx, hfx_eq]
                      simp
                    rw [hsum_c]
                    simp [Nat.cast_sub hs]
              | none =>
                  have hif : (if (none : Option (Fin s)) ≠ none then (m - s : ℚ) else 1) = 1 := by simp
                  rw [hif]
                  simp only [hφx] at hpx
                  have hs_le : s ≤ (f x).val := by
                    by_contra hlt
                    simp only [not_le] at hlt
                    rw [dite_eq_left_of_eq_true (eq_true hlt)] at hpx
                    exact absurd hpx (by simp)
                  let c₀ : Fin (m - s) := ⟨(f x).val - s, by have hf := (f x).isLt; omega⟩
                  have hsum_c : (∑ c : Fin (m - s), F x c) =
                      ∑ c : Fin (m - s), if c = c₀ then (1 : ℚ) else 0 := by
                    refine Finset.sum_congr rfl fun c _ => ?_
                    dsimp [F]
                    rw [hφx]
                    by_cases hc : c = c₀
                    · subst hc
                      have hmatch : (⟨s + c₀.val, by have hc' := c₀.isLt; omega⟩ : Fin m) = f x := by
                        ext; dsimp [c₀]; omega
                      simp only [hmatch, ↓reduceIte]
                    · have hnomatch : (⟨s + c.val, by have hc' := c.isLt; omega⟩ : Fin m) ≠ f x := by
                        intro heq2
                        apply hc
                        ext
                        have hv := congrArg Fin.val heq2
                        dsimp [c₀] at hv ⊢
                        omega
                      simp only [hnomatch, hc, ↓reduceIte]
                  rw [hsum_c, Finset.sum_ite_eq']
                  simp
            have hprod_eval : (∏ x : Fin n, ∑ c : Fin (m - s), F x c) = (m - s : ℚ) ^ known.card := by
              calc
                (∏ x : Fin n, ∑ c : Fin (m - s), F x c)
                  = ∏ x : Fin n, (if φ x ≠ none then (m - s : ℚ) else 1) :=
                      Finset.prod_congr rfl fun x _ => hcoord x
                _ = (∏ _x ∈ Finset.univ.filter (fun x : Fin n => decide (φ x ≠ none)), (m - s : ℚ)) *
                      (∏ _x ∈ Finset.univ.filter (fun x : Fin n => ¬ decide (φ x ≠ none)), (1 : ℚ)) := by
                      rw [Finset.prod_ite]
                      congr 1 <;> congr 1 <;> ext x <;> simp
                _ = (m - s : ℚ) ^ known.card := by
                      rw [Finset.prod_const, Finset.prod_const_one, mul_one]
            rw [hprod_eval]
          · simp only [hproj, ↓reduceIte, mul_zero]
            have hex : ∃ x₀ : Fin n, projBelow s f x₀ ≠ φ x₀ := by
              by_contra hno
              push Not at hno
              exact hproj (funext hno)
            rcases hex with ⟨x₀, hx₀⟩
            have hzero : (∑ c : Fin (m - s), F x₀ c) = 0 := by
              refine Finset.sum_eq_zero fun c _ => ?_
              dsimp [F]
              have hne : (match φ x₀ with
                  | some j => (⟨j.val, lt_of_lt_of_le j.isLt hs⟩ : Fin m)
                  | none => ⟨s + c.val, by have hc := c.isLt; omega⟩) ≠ f x₀ := by
                intro heq
                apply hx₀
                unfold projBelow
                cases hφ : φ x₀ with
                | some j =>
                    rw [hφ] at heq
                    have hv := congrArg Fin.val heq
                    dsimp at hv
                    have hjlt : (f x₀).val < s := by
                      have := j.isLt; omega
                    rw [dite_eq_left_of_eq_true (eq_true hjlt)]
                    congr 1
                    ext
                    exact hv.symm
                | none =>
                    rw [hφ] at heq
                    have hv := congrArg Fin.val heq
                    dsimp at hv
                    have hnot : ¬ (f x₀).val < s := by omega
                    rw [dite_eq_right_of_eq_false (eq_false hnot)]
              simp only [hne, ↓reduceIte]
            have hprod0 : (∏ x : Fin n, ∑ c : Fin (m - s), F x c) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ x₀) hzero
            rw [hprod0, zero_mul]
    _ = (m - s : ℚ) ^ known.card * ∑ f : Fin n → Fin m, if projBelow s f = φ then E f else 0 := by
          rw [Finset.mul_sum]

/-- Fiber expectation reduction: if a Boolean event `P` on colorings `Fin n → Fin m` has
conditional probability `≤ ε` on every prefix fiber `φ : Fin n → Option (Fin s)` (`s < m`),
then `probEvent (unifDist (Fin n → Fin m)) P ≤ ε`. -/
theorem probEvent_le_of_fiber {n m s : ℕ} (hs : s < m)
    (P : (Fin n → Fin m) → Bool) {ε : ℚ}
    (hfib : ∀ φ : Fin n → Option (Fin s),
      letI : Nonempty (Fin (m - s)) := ⟨⟨0, by omega⟩⟩
      probEvent (unifDist (Fin n → Fin (m - s))) (fun g => P (combineColoring (le_of_lt hs) φ g)) ≤ ε) :
    letI : Nonempty (Fin m) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le s) hs⟩⟩
    probEvent (unifDist (Fin n → Fin m)) P ≤ ε := by
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le s) hs
  let _instm : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let _instk : Nonempty (Fin (m - s)) := ⟨⟨0, by omega⟩⟩
  have hms_pos : (0 : ℚ) < (m : ℚ) - (s : ℚ) := by
    have : (s : ℚ) < (m : ℚ) := Nat.cast_lt.mpr hs
    linarith
  have hfib_sum : ∀ φ : Fin n → Option (Fin s),
      (∑ f : Fin n → Fin m, if projBelow s f = φ then (if P f = true then (1 : ℚ) else 0) else 0) ≤
        ε * ∑ f : Fin n → Fin m, if projBelow s f = φ then (1 : ℚ) else 0 := by
    intro φ
    have h1 := hfib φ
    unfold probEvent at h1
    simp only [unifDist_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h1
    have hpow_pos : (0 : ℚ) < ((m - s : ℕ) : ℚ) ^ n := by
      have : 0 < m - s := by omega
      positivity
    have hmul_eq :
        (∑ g : Fin n → Fin (m - s),
          if P (combineColoring (le_of_lt hs) φ g) = true then (((m - s : ℕ) : ℚ) ^ n)⁻¹ else 0) =
        (∑ g : Fin n → Fin (m - s),
          if P (combineColoring (le_of_lt hs) φ g) = true then (1 : ℚ) else 0) *
          (((m - s : ℕ) : ℚ) ^ n)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    rw [hmul_eq] at h1
    have hmul : (∑ g : Fin n → Fin (m - s), if P (combineColoring (le_of_lt hs) φ g) = true then (1 : ℚ) else 0) ≤
        ε * ((m - s : ℕ) : ℚ) ^ n := (mul_inv_le_iff₀ hpow_pos).mp h1
    have hL := sum_fiber_combineColoring (le_of_lt hs) φ (fun f => if P f = true then (1 : ℚ) else 0)
    have hR := sum_fiber_combineColoring (le_of_lt hs) φ (fun _ => (1 : ℚ))
    have hR_val : (∑ _g : Fin n → Fin (m - s), (1 : ℚ)) = ((m - s : ℕ) : ℚ) ^ n := by
      simp [Finset.sum_const, Fintype.card_fin]
    rw [hL, ← hR_val, hR] at hmul
    have hfac_pos :
        (0 : ℚ) < (m - s : ℚ) ^ (Finset.univ.filter (fun x : Fin n => decide (φ x ≠ none))).card :=
      pow_pos hms_pos _
    rw [← mul_assoc, mul_comm ε _, mul_assoc] at hmul
    exact le_of_mul_le_mul_left hmul hfac_pos
  have hsum_all := Finset.sum_le_sum fun φ (_ : φ ∈ Finset.univ) => hfib_sum φ
  rw [← Finset.mul_sum] at hsum_all
  have hswapL :
      (∑ φ : Fin n → Option (Fin s), ∑ f : Fin n → Fin m,
        if projBelow s f = φ then (if P f = true then (1 : ℚ) else 0) else 0) =
      ∑ f : Fin n → Fin m, if P f = true then (1 : ℚ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have heq : (∑ φ : Fin n → Option (Fin s),
        if projBelow s f = φ then (if P f = true then (1 : ℚ) else 0) else 0) =
      ∑ φ : Fin n → Option (Fin s),
        if φ = projBelow s f then (if P f = true then (1 : ℚ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hpf : projBelow s f = φ
      · simp only [hpf, ↓reduceIte]
      · have hpf' : φ ≠ projBelow s f := fun h => hpf h.symm
        simp only [hpf, hpf', ↓reduceIte]
    rw [heq, Finset.sum_ite_eq']
    simp
  have hswapR :
      (∑ φ : Fin n → Option (Fin s), ∑ f : Fin n → Fin m,
        if projBelow s f = φ then (1 : ℚ) else 0) = (m : ℚ) ^ n := by
    rw [Finset.sum_comm]
    have h1 : ∀ f : Fin n → Fin m,
        (∑ φ : Fin n → Option (Fin s), if projBelow s f = φ then (1 : ℚ) else 0) = 1 := by
      intro f
      have heq : (∑ φ : Fin n → Option (Fin s), if projBelow s f = φ then (1 : ℚ) else 0) =
          ∑ φ : Fin n → Option (Fin s), if φ = projBelow s f then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        by_cases hpf : projBelow s f = φ
        · simp only [hpf, ↓reduceIte]
        · have hpf' : φ ≠ projBelow s f := fun h => hpf h.symm
          simp only [hpf, hpf', ↓reduceIte]
      rw [heq, Finset.sum_ite_eq']
      simp
    rw [Finset.sum_congr rfl fun f _ => h1 f]
    simp [Finset.sum_const, Fintype.card_fin]
  rw [hswapL, hswapR] at hsum_all
  unfold probEvent
  simp only [unifDist_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hmul_eq2 :
      (∑ x : Fin n → Fin m, if P x = true then (((m : ℕ) : ℚ) ^ n)⁻¹ else 0) =
      (∑ x : Fin n → Fin m, if P x = true then (1 : ℚ) else 0) * (((m : ℕ) : ℚ) ^ n)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hmul_eq2]
  have hm_pos : (0 : ℚ) < ((m : ℕ) : ℚ) ^ n := by positivity
  exact (mul_inv_le_iff₀ hm_pos).mpr (by simpa [mul_comm] using hsum_all)

/-- Predicate asserting that `F : (Fin n → Fin m) → α` depends only on `projBelow s`. -/
def IsPrefixMeasurable {α : Type} {n m : ℕ} (s : ℕ) (F : (Fin n → Fin m) → α) : Prop :=
  ∀ f₁ f₂ : Fin n → Fin m, projBelow s f₁ = projBelow s f₂ → F f₁ = F f₂

/-- `idealIndep n m L · u Q` is prefix-measurable at level `s` whenever `u < s`. -/
theorem idealIndep_prefixMeasurable {n m L u s : ℕ} (hus : u < s) (Q : Finset (Fin n)) :
    IsPrefixMeasurable s (fun f : Fin n → Fin m => idealIndep n m L f u Q) := by
  intro f₁ f₂ hproj
  unfold idealIndep
  simp only [decide_eq_decide]
  refine forall₂_congr fun j hju => ?_
  have hj_lt : j.val < s := lt_of_le_of_lt hju hus
  have hbh : blockHitCount f₁ j Q = blockHitCount f₂ j Q := by
    unfold blockHitCount
    congr 1
    ext x
    simp only [Finset.mem_filter, decide_eq_true_eq, and_congr_right_iff]
    intro _
    have hpx := congrFun hproj x
    unfold projBelow at hpx
    by_cases h1 : (f₁ x).val < s <;> by_cases h2 : (f₂ x).val < s
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hpx
      have hv := congrArg Fin.val (Option.some.inj hpx)
      simp only at hv
      exact ⟨fun heq => Fin.ext (hv.symm.trans (congrArg Fin.val heq)),
        fun heq => Fin.ext (hv.trans (congrArg Fin.val heq))⟩
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at hpx
      exact absurd hpx (by simp)
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at hpx
      exact absurd hpx (by simp)
    · constructor
      · intro heq; exact absurd (heq ▸ hj_lt) h1
      · intro heq; exact absurd (heq ▸ hj_lt) h2
  rw [hbh]

/-- Arithmetic midpoint-margin lemma for quadratic capacities `kuwCapacity L m`. -/
private theorem kuw_capacity_margins (L s : ℕ) (hL : 1 ≤ L) :
    let K := 8 * (s + 2)
    let mu_mid := 256 * L * ((s + 1) ^ 2 + (s + 2) ^ 2)
    let Δ := 256 * L * (2 * s + 3)
    8 ≤ K ∧
    mu_mid ≤ 8 * L * K ^ 2 ∧
    32 * L * K ≤ Δ ∧
    512 * L * (s + 1) ^ 2 + Δ ≤ mu_mid ∧
    mu_mid + Δ ≤ 512 * L * (s + 2) ^ 2 := by
  dsimp only
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · have : (s + 1) ^ 2 ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  · nlinarith
  · have hadd : (s + 1) ^ 2 + (2 * s + 3) = (s + 2) ^ 2 := by ring
    nlinarith
  · have hadd : (s + 1) ^ 2 + (2 * s + 3) = (s + 2) ^ 2 := by ring
    nlinarith

/-- One-query agreement lemma at round `s` (`s + 1 < m`): for any prefix-measurable query `Q`
at level `s`, `idealIndep` differs from the true partition-matroid oracle with probability at most
`m * (1 / 2) ^ (6 * L)`. -/
theorem probEvent_idealIndep_mismatch_le {n m L s : ℕ} (hs : s + 1 < m) (hL : 1 ≤ L)
    (Q : (Fin n → Fin m) → Finset (Fin n)) (hQ : IsPrefixMeasurable s Q) :
    letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    probEvent (unifDist (Fin n → Fin m))
      (fun f => !(idealIndep n m L f s (Q f) ==
        (thresholdPartitionSys f (kuwCapacity L m)).indep (Q f))) ≤
      (m : ℚ) * (1 / 2 : ℚ) ^ (6 * L) := by
  have hs_lt : s < m := Nat.lt_of_succ_lt hs
  have hm_pos : 0 < m := by omega
  let _instm : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  refine probEvent_le_of_fiber hs_lt _ fun φ => ?_
  let k := m - s
  have hk_ge2 : 2 ≤ k := by omega
  have hk_pos : 0 < k := by omega
  let _instk : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  let f₀ := combineColoring (le_of_lt hs_lt) φ (fun _ => ⟨0, hk_pos⟩)
  let Q₀ := Q f₀
  have hQ_const : ∀ g : Fin n → Fin (m - s), Q (combineColoring (le_of_lt hs_lt) φ g) = Q₀ := by
    intro g
    refine hQ _ _ ?_
    rw [projBelow_combineColoring, projBelow_combineColoring]
  let U₀ := Q₀.filter (fun x => decide (φ x = none))
  let K := 8 * (s + 2)
  let mu_mid := 256 * L * ((s + 1) ^ 2 + (s + 2) ^ 2)
  let Δ := 256 * L * (2 * s + 3)
  obtain ⟨hK8, hmu_le, hΔ_le, hlow_eq, hhigh_eq⟩ := kuw_capacity_margins L s hL
  by_cases hbig : k * mu_mid ≤ U₀.card
  · let u₀ : Fin k := ⟨0, hk_pos⟩
    have hsub : probEvent (unifDist (Fin n → Fin k))
        (fun g => !(idealIndep n m L (combineColoring (le_of_lt hs_lt) φ g) s
            (Q (combineColoring (le_of_lt hs_lt) φ g)) ==
          (thresholdPartitionSys (combineColoring (le_of_lt hs_lt) φ g) (kuwCapacity L m)).indep
            (Q (combineColoring (le_of_lt hs_lt) φ g)))) ≤
        probEvent (unifDist (Fin n → Fin k))
          (fun g => decide (hitCountFin U₀ u₀ g ≤ kuwCapacity L m ⟨s, hs_lt⟩)) := by
      refine probEvent_mono _ fun g hg => ?_
      rw [hQ_const g] at hg
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hg
      rw [decide_eq_true_eq]
      by_contra hgt
      push Not at hgt
      have hhit : kuwCapacity L m ⟨s, hs_lt⟩ < blockHitCount (combineColoring (le_of_lt hs_lt) φ g) ⟨s, hs_lt⟩ Q₀ := by
        have hrw := blockHitCount_combine_ge (le_of_lt hs_lt) φ g u₀ Q₀
        simpa [u₀] using hrw ▸ hgt
      have hid : idealIndep n m L (combineColoring (le_of_lt hs_lt) φ g) s Q₀ = false := by
        unfold idealIndep
        rw [decide_eq_false_iff_not]
        push Not
        exact ⟨⟨s, hs_lt⟩, le_refl s, hhit⟩
      have hreal : (thresholdPartitionSys (combineColoring (le_of_lt hs_lt) φ g)
          (kuwCapacity L m)).indep Q₀ = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        rw [mem_thresholdPartitionSys] at htrue
        exact not_lt_of_ge (htrue ⟨s, hs_lt⟩) hhit
      exact hg (hid.trans hreal.symm)
    have htail := probEvent_hitCountFin_lower hk_pos hK8 U₀ u₀ hbig hmu_le hΔ_le
      (by simpa [kuwCapacity] using hlow_eq)
    have hm1 : (1 : ℚ) ≤ m := by
      have : 0 < m := by omega
      exact_mod_cast this
    calc
      probEvent (unifDist (Fin n → Fin k)) _
        ≤ (1 / 2 : ℚ) ^ (6 * L) := le_trans hsub htail
      _ ≤ (m : ℚ) * (1 / 2 : ℚ) ^ (6 * L) := by nlinarith [show (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (6 * L) by positivity]
  · have hsmall : U₀.card ≤ k * mu_mid := Nat.le_of_lt (not_le.mp hbig)
    have hsub :
        probEvent (unifDist (Fin n → Fin k))
          (fun g => !(idealIndep n m L (combineColoring (le_of_lt hs_lt) φ g) s
              (Q (combineColoring (le_of_lt hs_lt) φ g)) ==
            (thresholdPartitionSys (combineColoring (le_of_lt hs_lt) φ g) (kuwCapacity L m)).indep
              (Q (combineColoring (le_of_lt hs_lt) φ g)))) ≤
          ∑ u ∈ Finset.univ.filter (fun u : Fin k => 1 ≤ u.val),
            probEvent (unifDist (Fin n → Fin k))
              (fun g => decide (kuwCapacity L m
                ⟨s + u.val, by have hu := u.isLt; omega⟩ + 1 ≤ hitCountFin U₀ u g)) := by
      simp only [probEvent]
      refine le_trans (Finset.sum_le_sum fun g _ => ?_) (le_of_eq Finset.sum_comm)
      split_ifs with hmismatch
      · have hex : ∃ u : Fin k, 1 ≤ u.val ∧
            kuwCapacity L m ⟨s + u.val, by have hu := u.isLt; omega⟩ + 1 ≤ hitCountFin U₀ u g := by
          have hne : idealIndep n m L (combineColoring (le_of_lt hs_lt) φ g) s Q₀ ≠
              (thresholdPartitionSys (combineColoring (le_of_lt hs_lt) φ g) (kuwCapacity L m)).indep Q₀ := by
            rw [hQ_const g] at hmismatch
            intro heq
            rw [heq] at hmismatch
            simp at hmismatch
          have himp : (∀ j : Fin m, j.val ≤ s →
              blockHitCount (combineColoring (le_of_lt hs_lt) φ g) j Q₀ ≤ kuwCapacity L m j) ∧
              ∃ j : Fin m, kuwCapacity L m j < blockHitCount (combineColoring (le_of_lt hs_lt) φ g) j Q₀ := by
            by_cases hid : idealIndep n m L (combineColoring (le_of_lt hs_lt) φ g) s Q₀ = true
            · refine ⟨by simpa [idealIndep] using hid, ?_⟩
              have hfalse : (thresholdPartitionSys (combineColoring (le_of_lt hs_lt) φ g)
                  (kuwCapacity L m)).indep Q₀ = false :=
                Bool.eq_false_iff.mpr fun ht => hne (hid.trans ht.symm)
              rw [Bool.eq_false_iff, ne_eq, mem_thresholdPartitionSys] at hfalse
              push Not at hfalse
              exact hfalse
            · exfalso
              have hidf : idealIndep n m L (combineColoring (le_of_lt hs_lt) φ g) s Q₀ = false :=
                Bool.eq_false_iff.mpr hid
              have hrf : (thresholdPartitionSys (combineColoring (le_of_lt hs_lt) φ g)
                  (kuwCapacity L m)).indep Q₀ = false := by
                rw [Bool.eq_false_iff, ne_eq, mem_thresholdPartitionSys]
                intro hall
                apply hid
                unfold idealIndep
                rw [decide_eq_true_eq]
                exact fun j _ => hall j
              exact hne (hidf.trans hrf.symm)
          rcases himp.2 with ⟨j, hj⟩
          have hj_ge : s + 1 ≤ j.val := by
            by_contra hle
            exact not_lt_of_ge (himp.1 j (by omega)) hj
          let u : Fin k := ⟨j.val - s, by have hjm := j.isLt; omega⟩
          refine ⟨u, by dsimp [u]; omega, ?_⟩
          have hjeq : (⟨s + u.val, by have hu := u.isLt; omega⟩ : Fin m) = j := by
            ext; dsimp [u]; omega
          rw [← hjeq, blockHitCount_combine_ge (le_of_lt hs_lt) φ g u Q₀] at hj
          exact hj
        rcases hex with ⟨u, hu1, hubd⟩
        have hu_mem : u ∈ Finset.univ.filter (fun u : Fin k => 1 ≤ u.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1⟩
        have hle_single := Finset.single_le_sum
          (f := fun u : Fin k => if decide (kuwCapacity L m
            ⟨s + u.val, by have hu := u.isLt; omega⟩ + 1 ≤ hitCountFin U₀ u g) = true
            then (unifDist (Fin n → Fin k)).p g else 0)
          (fun _ _ => by split_ifs; exact (unifDist _).nonneg g; exact le_rfl) hu_mem
        have hcond : decide (kuwCapacity L m
            ⟨s + u.val, by have hu := u.isLt; omega⟩ + 1 ≤ hitCountFin U₀ u g) = true :=
          decide_eq_true hubd
        have hterm : (if decide (kuwCapacity L m
            ⟨s + u.val, by have hu := u.isLt; omega⟩ + 1 ≤ hitCountFin U₀ u g) = true
            then (unifDist (Fin n → Fin k)).p g else 0) = (unifDist (Fin n → Fin k)).p g := by
          simp only [hcond, ↓reduceIte]
        exact le_trans hterm.symm.le hle_single
      · exact Finset.sum_nonneg fun _ _ => by split_ifs; exact (unifDist _).nonneg g; exact le_rfl
    have heach : ∀ u ∈ Finset.univ.filter (fun u : Fin k => 1 ≤ u.val),
        probEvent (unifDist (Fin n → Fin k))
          (fun g => decide (kuwCapacity L m ⟨s + u.val, by have hu := u.isLt; omega⟩ + 1 ≤ hitCountFin U₀ u g)) ≤
          (1 / 2 : ℚ) ^ (6 * L) := by
      intro u hu
      have hu1 : 1 ≤ u.val := (Finset.mem_filter.mp hu).2
      have ha : mu_mid + Δ ≤ kuwCapacity L m ⟨s + u.val, by have hu2 := u.isLt; omega⟩ + 1 := by
        have hsq : (s + 2) ^ 2 ≤ (s + u.val + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hcap : 512 * L * (s + 2) ^ 2 ≤ kuwCapacity L m ⟨s + u.val, by have hu2 := u.isLt; omega⟩ := by
          unfold kuwCapacity
          dsimp
          exact Nat.mul_le_mul_left _ hsq
        omega
      exact probEvent_hitCountFin_upper hk_pos hK8 U₀ u hsmall hmu_le hΔ_le ha
    have hcard_le : (Finset.univ.filter (fun u : Fin k => 1 ≤ u.val)).card ≤ m := by
      calc
        (Finset.univ.filter (fun u : Fin k => 1 ≤ u.val)).card ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_filter_le _ _
        _ = k := Finset.card_fin k
        _ ≤ m := Nat.sub_le m s
    calc
      probEvent (unifDist (Fin n → Fin k)) _
        ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin k => 1 ≤ u.val), (1 / 2 : ℚ) ^ (6 * L) :=
            le_trans hsub (Finset.sum_le_sum heach)
      _ = ((Finset.univ.filter (fun u : Fin k => 1 ≤ u.val)).card : ℚ) * (1 / 2 : ℚ) ^ (6 * L) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℚ) * (1 / 2 : ℚ) ^ (6 * L) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)

/-- Recursive union bound on idealized-query mismatch probability across `k` remaining rounds. -/
private theorem probEvent_idealQueriesAgree_false_le {n m L p : ℕ} (hL : 1 ≤ L) :
    ∀ {k : ℕ} (s : ℕ) (hsk : s + k < m),
      ∀ (F : (Fin n → Fin m) → ParQueryAlg n p k), IsPrefixMeasurable s F →
        letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
        probEvent (unifDist (Fin n → Fin m)) (fun f => !idealQueriesAgree n m L s (F f) f) ≤
          ((k * p * m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L) := by
  intro k
  induction k with
  | zero =>
      intro s hsk F _
      let _instm : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      have h0 : ∀ f : Fin n → Fin m, idealQueriesAgree n m L s (F f) f = true := by
        intro f
        cases F f
        rfl
      simp [probEvent, h0]
  | succ k ih =>
      intro s hsk F hF
      let _instm : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      let qF : (Fin n → Fin m) → Fin p → Finset (Fin n) := fun f =>
        match F f with
        | ParQueryAlg.step q _ => q
      let nextF : (Fin n → Fin m) → ParQueryAlg n p k := fun f =>
        match F f with
        | ParQueryAlg.step q next => next (fun j => idealIndep n m L f s (q j))
      have hqF_meas : ∀ j : Fin p, IsPrefixMeasurable s (fun f => qF f j) := by
        intro j f₁ f₂ hproj
        have hFeq := hF f₁ f₂ hproj
        dsimp [qF]
        rw [hFeq]
      have hnextF_meas : IsPrefixMeasurable (s + 1) nextF := by
        intro f₁ f₂ hproj
        have hproj_s : projBelow s f₁ = projBelow s f₂ := by
          funext x
          have hx := congrFun hproj x
          unfold projBelow at hx ⊢
          by_cases h1 : (f₁ x).val < s <;> by_cases h2 : (f₂ x).val < s
          · have h1' : (f₁ x).val < s + 1 := Nat.lt_succ_of_lt h1
            have h2' : (f₂ x).val < s + 1 := Nat.lt_succ_of_lt h2
            rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
            rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h2')] at hx
            have hv := congrArg Fin.val (Option.some.inj hx)
            congr 1; ext; exact hv
          · have h1' : (f₁ x).val < s + 1 := Nat.lt_succ_of_lt h1
            by_cases h2' : (f₂ x).val < s + 1
            · rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h2')] at hx
              have hv := congrArg Fin.val (Option.some.inj hx)
              dsimp at hv
              exfalso; omega
            · rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_right_of_eq_false (eq_false h2')] at hx
              exact absurd hx (by simp)
          · have h2' : (f₂ x).val < s + 1 := Nat.lt_succ_of_lt h2
            by_cases h1' : (f₁ x).val < s + 1
            · rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h2')] at hx
              have hv := congrArg Fin.val (Option.some.inj hx)
              dsimp at hv
              exfalso; omega
            · rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_left_of_eq_true (eq_true h2')] at hx
              exact absurd hx (by simp)
          · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        have hFeq := hF f₁ f₂ hproj_s
        cases hFf₁ : F f₁ with
        | step q₁ next₁ =>
            have hFf₂ : F f₂ = ParQueryAlg.step q₁ next₁ := hFeq.symm.trans hFf₁
            dsimp [nextF]
            rw [hFf₁, hFf₂]
            refine congrArg next₁ (funext fun j => ?_)
            exact idealIndep_prefixMeasurable (Nat.lt_succ_self s) (q₁ j) f₁ f₂ hproj
      have hsplit :
          probEvent (unifDist (Fin n → Fin m)) (fun f => !idealQueriesAgree n m L s (F f) f) ≤
            (∑ j : Fin p, probEvent (unifDist (Fin n → Fin m))
              (fun f => !(idealIndep n m L f s (qF f j) ==
                (thresholdPartitionSys f (kuwCapacity L m)).indep (qF f j)))) +
            probEvent (unifDist (Fin n → Fin m)) (fun f => !idealQueriesAgree n m L (s + 1) (nextF f) f) := by
        simp only [probEvent]
        rw [Finset.sum_comm (f := fun j f => if (!(idealIndep n m L f s (qF f j) ==
            (thresholdPartitionSys f (kuwCapacity L m)).indep (qF f j))) = true
            then (unifDist (Fin n → Fin m)).p f else 0)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun f _ => ?_
        have hexF : ∃ (q : Fin p → Finset (Fin n)) (next : (Fin p → Bool) → ParQueryAlg n p k),
            F f = ParQueryAlg.step q next := by
          generalize hFf : F f = alg
          cases alg with
          | step q next => exact ⟨q, next, rfl⟩
        rcases hexF with ⟨q, next, hFf⟩
        by_cases hbadF : (!idealQueriesAgree n m L s (F f) f) = true
        · simp only [hbadF, ↓reduceIte]
          rw [hFf] at hbadF
          simp only [idealQueriesAgree, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hbadF
          rcases hbadF with hqbad | hnextbad
          · push Not at hqbad
            rcases hqbad with ⟨j, hj⟩
            have hcond : (!(idealIndep n m L f s (qF f j) ==
                (thresholdPartitionSys f (kuwCapacity L m)).indep (qF f j))) = true := by
              simp [qF, hFf, hj]
            have hterm : (if (!(idealIndep n m L f s (qF f j) ==
                (thresholdPartitionSys f (kuwCapacity L m)).indep (qF f j))) = true
                then (unifDist (Fin n → Fin m)).p f else 0) = (unifDist (Fin n → Fin m)).p f := by
              simp only [hcond, ↓reduceIte]
            have hle_sum : (unifDist (Fin n → Fin m)).p f ≤ ∑ j' : Fin p,
                if (!(idealIndep n m L f s (qF f j') ==
                  (thresholdPartitionSys f (kuwCapacity L m)).indep (qF f j'))) = true
                then (unifDist (Fin n → Fin m)).p f else 0 := by
              conv_lhs => rw [← hterm]
              refine Finset.single_le_sum (N := ℚ) (fun _ _ => ?_) (Finset.mem_univ j)
              split_ifs
              · exact (unifDist _).nonneg f
              · exact le_rfl
            linarith [show (0 : ℚ) ≤ if (!idealQueriesAgree n m L (s + 1) (nextF f) f) = true
              then (unifDist (Fin n → Fin m)).p f else 0 by
                split_ifs; exact (unifDist _).nonneg f; exact le_rfl]
          · have hnext_val : nextF f = next (fun j => idealIndep n m L f s (q j)) := by
              dsimp [nextF]; rw [hFf]; rfl
            have hnext_eq : (!idealQueriesAgree n m L (s + 1) (nextF f) f) = true := by
              rw [hnext_val, hnextbad]
              rfl
            have hite2 : (if (!idealQueriesAgree n m L (s + 1) (nextF f) f) = true
                then (unifDist (Fin n → Fin m)).p f else 0) = (unifDist (Fin n → Fin m)).p f := by
              simp only [hnext_eq, ↓reduceIte]
            have hsum_nn : 0 ≤ ∑ j' : Fin p,
                if (!(idealIndep n m L f s (qF f j') ==
                  (thresholdPartitionSys f (kuwCapacity L m)).indep (qF f j'))) = true
                then (unifDist (Fin n → Fin m)).p f else 0 :=
              Finset.sum_nonneg fun _ _ => by
                split_ifs; exact (unifDist _).nonneg f; exact le_rfl
            linarith [hite2, hsum_nn]
        · simp only [hbadF, Bool.false_eq_true, ↓reduceIte]
          exact add_nonneg (Finset.sum_nonneg fun _ _ => by
              split_ifs; exact (unifDist _).nonneg f; exact le_rfl)
            (by split_ifs; exact (unifDist _).nonneg f; exact le_rfl)
      have hs1 : s + 1 < m := by omega
      have hq_bounds : (∑ j : Fin p, probEvent (unifDist (Fin n → Fin m))
          (fun f => !(idealIndep n m L f s (qF f j) ==
            (thresholdPartitionSys f (kuwCapacity L m)).indep (qF f j)))) ≤
          ((p * m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L) := by
        calc
          (∑ j : Fin p, probEvent (unifDist (Fin n → Fin m)) _)
            ≤ ∑ _j : Fin p, (m : ℚ) * (1 / 2 : ℚ) ^ (6 * L) :=
                Finset.sum_le_sum fun j _ => probEvent_idealIndep_mismatch_le hs1 hL _ (hqF_meas j)
          _ = (p : ℚ) * ((m : ℚ) * (1 / 2 : ℚ) ^ (6 * L)) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = ((p * m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L) := by push_cast; ring
      have hih := ih (s + 1) (by omega) nextF hnextF_meas
      have hcomb : ((p * m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L) +
          ((k * p * m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L) =
          (((k + 1) * p * m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L) := by
        push_cast; ring
      linarith [hsplit, hq_bounds, hih]

/-- Arithmetic inequality: for any `r` and `m` with `r + 2 ≤ m`, twice the sum of `(j + 1)^2`
over `j ∈ [r, m)` is at most `(m - r) * ((m - 1)^2 + m^2)`. -/
private theorem two_mul_sum_sq_le (m : ℕ) :
    ∀ k : ℕ, 2 ≤ k → k ≤ m →
      2 * (∑ u ∈ Finset.range k, (m - k + u + 1) ^ 2) ≤ k * ((m - 1) ^ 2 + m ^ 2) := by
  intro k hk2 hkm
  induction k, hk2 using Nat.le_induction with
  | base =>
      have hm2 : 2 ≤ m := hkm
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hm1 : 1 ≤ m := by omega
      zify [hm1, hm2]
      linarith
  | @succ k hk2 ih =>
      have hih := ih (Nat.le_of_lt hkm)
      have hsplit : (∑ u ∈ Finset.range (k + 1), (m - (k + 1) + u + 1) ^ 2) =
          (m - k) ^ 2 + ∑ u ∈ Finset.range k, (m - k + u + 1) ^ 2 := by
        rw [Finset.sum_range_succ']
        have h0 : m - (k + 1) + 0 + 1 = m - k := by omega
        rw [h0, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have heq : m - (k + 1) + (u + 1) + 1 = m - k + u + 1 := by omega
        rw [heq]
      rw [hsplit]
      have hlow : 2 * (m - k) ^ 2 ≤ (m - 1) ^ 2 + m ^ 2 := by
        have hle1 : m - k ≤ m - 1 := by omega
        have hle2 : m - k ≤ m := by omega
        have sq1 : (m - k) ^ 2 ≤ (m - 1) ^ 2 := Nat.pow_le_pow_left hle1 2
        have sq2 : (m - k) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hle2 2
        omega
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Probability that the full ground set `Fin n` puts at most `kuwCapacity L m ⟨m - 1, _⟩`
elements into block `m - 1` is at most `(1 / 2) ^ (6 * L)` whenever `n ≥ 4 * m * cap`. -/
private theorem probEvent_univ_last_block_small {n m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (hn : 2048 * L * m ^ 3 ≤ n) :
    let last : Fin m := ⟨m - 1, by omega⟩
    letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    probEvent (unifDist (Fin n → Fin m))
      (fun f => decide (blockHitCount f last Finset.univ ≤ kuwCapacity L m last)) ≤
      (1 / 2 : ℚ) ^ (6 * L) := by
  let last : Fin m := ⟨m - 1, by omega⟩
  let cap := kuwCapacity L m last
  have hm_pos : 0 < m := by omega
  let _instm : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hcap_val : cap = 512 * L * m ^ 2 := by
    dsimp [cap, kuwCapacity, last]
    have : m - 1 + 1 = m := by omega
    rw [this]
  have hn_ge : m * (4 * cap) ≤ n := by
    rw [hcap_val]
    calc
      m * (4 * (512 * L * m ^ 2)) = 2048 * L * m ^ 3 := by ring
      _ ≤ n := hn
  let r : ℚ := 1 / 2
  have hprob_le :
      probEvent (unifDist (Fin n → Fin m))
        (fun f => decide (blockHitCount f last Finset.univ ≤ cap)) ≤
      probEvent (unifDist (Fin n → Fin m))
        (fun f => decide (r ^ cap ≤ r ^ hitCountFin Finset.univ last f)) := by
    refine probEvent_mono _ fun f hf => ?_
    rw [decide_eq_true_eq] at hf ⊢
    have heq : hitCountFin Finset.univ last f = blockHitCount f last Finset.univ := rfl
    rw [heq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hf
  have hmarkov := markov_probEvent (unifDist (Fin n → Fin m))
    (fun f => r ^ hitCountFin Finset.univ last f) (fun f => by positivity) (c := r ^ cap)
  rw [expect_pow_hitCountFin hm_pos Finset.univ last r] at hmarkov
  have hbase : 1 - (m : ℚ)⁻¹ + (m : ℚ)⁻¹ * r = 1 - (1 / 2 : ℚ) / (m : ℚ) := by
    dsimp [r]; ring
  rw [hbase, Finset.card_univ, Fintype.card_fin] at hmarkov
  have hsub_nn : 0 ≤ 1 - (1 / 2 : ℚ) / (m : ℚ) := by
    have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm_pos
    have : (1 / 2 : ℚ) / (m : ℚ) ≤ 1 / 2 := div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
    linarith
  have hsub_le1 : 1 - (1 / 2 : ℚ) / (m : ℚ) ≤ 1 := by
    linarith [show (0 : ℚ) ≤ (1 / 2 : ℚ) / (m : ℚ) by positivity]
  have hstep1 : (1 - (1 / 2 : ℚ) / (m : ℚ)) ^ n ≤
      ((1 - (1 / 2 : ℚ) / (m : ℚ)) ^ m) ^ (4 * cap) := by
    calc
      (1 - (1 / 2 : ℚ) / (m : ℚ)) ^ n ≤ (1 - (1 / 2 : ℚ) / (m : ℚ)) ^ (m * (4 * cap)) :=
        pow_le_pow_of_le_one hsub_nn hsub_le1 hn_ge
      _ = ((1 - (1 / 2 : ℚ) / (m : ℚ)) ^ m) ^ (4 * cap) := by rw [pow_mul]
  have hpowm : (1 - (1 / 2 : ℚ) / (m : ℚ)) ^ m ≤ 2 / 3 := by
    have h1 := one_sub_div_pow_le hm_pos (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℚ) ≤ 1 / 2)
    norm_num at h1 ⊢
    exact h1
  have hstep2 : ((1 - (1 / 2 : ℚ) / (m : ℚ)) ^ m) ^ (4 * cap) ≤ (2 / 3 : ℚ) ^ (4 * cap) :=
    pow_le_pow_left₀ (pow_nonneg hsub_nn m) hpowm (4 * cap)
  have hrcap_pos : (0 : ℚ) < r ^ cap := by dsimp [r]; positivity
  have hdiv_bound : (2 / 3 : ℚ) ^ (4 * cap) / r ^ cap ≤ (1 / 2 : ℚ) ^ (6 * L) := by
    have heq : (2 / 3 : ℚ) ^ (4 * cap) / r ^ cap = (32 / 81 : ℚ) ^ cap := by
      rw [pow_mul (2 / 3 : ℚ) 4 cap]
      dsimp [r]
      rw [← div_pow]
      congr 1
      norm_num
    rw [heq]
    have hle_half : (32 / 81 : ℚ) ^ cap ≤ (1 / 2 : ℚ) ^ cap :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) cap
    have hcap_ge : 6 * L ≤ cap := by
      rw [hcap_val]
      have hm4 : 4 ≤ m ^ 2 := by nlinarith
      nlinarith
    exact le_trans hle_half (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcap_ge)
  have hm_div := (le_div_iff₀' hrcap_pos).mpr (le_trans hmarkov (le_trans hstep1 hstep2))
  exact le_trans hprob_le (le_trans hm_div hdiv_bound)

/-- Idealized basis failure bound: any candidate output `B` depending only on `projBelow r` (`r ≤ m - 2`)
satisfies `IsBasis` on `thresholdPartitionSys f (kuwCapacity L m)` with probability at most
`2 * (1 / 2) ^ (6 * L)`. -/
private theorem probEvent_prefix_basis_le {n m L r : ℕ} (hm : 2 ≤ m) (hrm : r + 2 ≤ m) (hL : 1 ≤ L)
    (hn : 2048 * L * m ^ 3 ≤ n) (B : (Fin n → Fin m) → Finset (Fin n)) (hB : IsPrefixMeasurable r B) :
    letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    probEvent (unifDist (Fin n → Fin m))
      (fun f => isBasisBool (thresholdPartitionSys f (kuwCapacity L m)) (B f)) ≤
      2 * (1 / 2 : ℚ) ^ (6 * L) := by
  let last : Fin m := ⟨m - 1, by omega⟩
  let cap := kuwCapacity L m last
  have hr_lt : r < m := by omega
  have hm_pos : 0 < m := by omega
  let _instm : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have h1 :
      probEvent (unifDist (Fin n → Fin m))
        (fun f => isBasisBool (thresholdPartitionSys f (kuwCapacity L m)) (B f)) ≤
      probEvent (unifDist (Fin n → Fin m))
        (fun f => decide (blockHitCount f last Finset.univ ≤ cap)) +
      probEvent (unifDist (Fin n → Fin m))
        (fun f => decide (cap < blockHitCount f last Finset.univ) &&
          isBasisBool (thresholdPartitionSys f (kuwCapacity L m)) (B f)) := by
    unfold probEvent
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => ?_
    by_cases hbas : isBasisBool (thresholdPartitionSys f (kuwCapacity L m)) (B f) = true
    · by_cases hsm : blockHitCount f last Finset.univ ≤ cap
      · have hnot : ¬ cap < blockHitCount f last Finset.univ := not_lt_of_ge hsm
        simp [hbas, hsm, hnot]
      · have hgt : cap < blockHitCount f last Finset.univ := not_le.mp hsm
        simp [hbas, hsm, hgt]
    · simp only [hbas, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      split_ifs <;> linarith [(unifDist (Fin n → Fin m)).nonneg f]
  have hlast_bound := probEvent_univ_last_block_small hm hL hn
  have hfib_bound :
      probEvent (unifDist (Fin n → Fin m))
        (fun f => decide (cap < blockHitCount f last Finset.univ) &&
          isBasisBool (thresholdPartitionSys f (kuwCapacity L m)) (B f)) ≤
      (1 / 2 : ℚ) ^ (6 * L) := by
    refine probEvent_le_of_fiber hr_lt _ fun φ => ?_
    let k := m - r
    have hk2 : 2 ≤ k := by omega
    have hk_pos : 0 < k := by omega
    let _instk : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    let f₀ := combineColoring (le_of_lt hr_lt) φ (fun _ => ⟨0, hk_pos⟩)
    let B₀ := B f₀
    have hB_const : ∀ g : Fin n → Fin (m - r), B (combineColoring (le_of_lt hr_lt) φ g) = B₀ := by
      intro g
      refine hB _ _ ?_
      rw [projBelow_combineColoring, projBelow_combineColoring]
    let U₀ := B₀.filter (fun x => decide (φ x = none))
    let K := 8 * m
    let mu_top := 256 * L * ((m - 1) ^ 2 + m ^ 2)
    let Δ := 256 * L * (2 * (m - 2) + 3)
    have hK8 : 8 ≤ K := by dsimp [K]; omega
    have hmu_le : mu_top ≤ 8 * L * K ^ 2 := by
      have : (m - 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp [mu_top, K]
      nlinarith
    have hΔ_le : 32 * L * K ≤ Δ := by
      have hm_eq : 2 * (m - 2) + 3 = 2 * m - 1 := by omega
      have hm_le2 : m ≤ 2 * m - 1 := by omega
      dsimp [Δ, K]
      rw [hm_eq]
      nlinarith
    have ha_le : mu_top + Δ ≤ cap := by
      have hlast_eq : cap = 512 * L * m ^ 2 := by
        dsimp [cap, kuwCapacity, last]
        have : m - 1 + 1 = m := by omega
        rw [this]
      have hsq_eq : (m - 1) ^ 2 + (2 * (m - 2) + 3) = m ^ 2 := by
        have hm1 : 1 ≤ m := by omega
        have hm2 : 2 ≤ m := hm
        zify [hm1, hm2]
        ring
      dsimp [mu_top, Δ]
      nlinarith
    let u_last : Fin k := ⟨k - 1, by omega⟩
    by_cases hU_big : k * mu_top < U₀.card
    · have hzero : ∀ g : Fin n → Fin k,
          (decide (cap < blockHitCount (combineColoring (le_of_lt hr_lt) φ g) last Finset.univ) &&
            isBasisBool (thresholdPartitionSys (combineColoring (le_of_lt hr_lt) φ g) (kuwCapacity L m))
              (B (combineColoring (le_of_lt hr_lt) φ g))) = false := by
        intro g
        rw [hB_const g, Bool.and_eq_false_iff]
        right
        rw [Bool.eq_false_iff]
        intro htrue
        rw [isBasisBool_eq_true_iff] at htrue
        rcases htrue with ⟨hind, _⟩
        rw [mem_thresholdPartitionSys] at hind
        have hsum_rem :
            U₀.card = ∑ u : Fin k, hitCountFin U₀ u g :=
          (sum_blockHitCount g U₀).symm
        have hle_sum :
            (∑ u : Fin k, hitCountFin U₀ u g) ≤
              ∑ u : Fin k, kuwCapacity L m ⟨r + u.val, by have hu := u.isLt; omega⟩ := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← blockHitCount_combine_ge (le_of_lt hr_lt) φ g u B₀]
          exact hind ⟨r + u.val, by have hu := u.isLt; omega⟩
        have hcap_sum :
            (∑ u : Fin k, kuwCapacity L m ⟨r + u.val, by have hu := u.isLt; omega⟩) ≤ k * mu_top := by
          have hfin_eq :
              (∑ u : Fin k, kuwCapacity L m ⟨r + u.val, by have hu := u.isLt; omega⟩) =
                512 * L * ∑ u ∈ Finset.range k, (m - k + u + 1) ^ 2 := by
            calc
              (∑ u : Fin k, kuwCapacity L m ⟨r + u.val, by have hu := u.isLt; omega⟩)
                = ∑ u : Fin k, 512 * L * (m - k + u.val + 1) ^ 2 := by
                    refine Finset.sum_congr rfl fun u _ => ?_
                    unfold kuwCapacity
                    have hr_eq : m - k = r := by omega
                    dsimp
                    rw [hr_eq]
              _ = 512 * L * ∑ u : Fin k, (m - k + u.val + 1) ^ 2 := by
                    rw [Finset.mul_sum]
              _ = 512 * L * ∑ u ∈ Finset.range k, (m - k + u + 1) ^ 2 := by
                    rw [Fin.sum_univ_eq_sum_range (fun u => (m - k + u + 1) ^ 2)]
          have h2sq := two_mul_sum_sq_le m k hk2 (Nat.sub_le m r)
          rw [hfin_eq]
          dsimp [mu_top]
          nlinarith
        exact absurd (lt_of_lt_of_le hU_big (le_trans hsum_rem.le (le_trans hle_sum hcap_sum))) (lt_irrefl _)
      simp [probEvent, hzero]
    · have hU_le : U₀.card ≤ k * mu_top := not_lt.mp hU_big
      have hmono :
          probEvent (unifDist (Fin n → Fin k))
            (fun g => decide (cap < blockHitCount (combineColoring (le_of_lt hr_lt) φ g) last Finset.univ) &&
              isBasisBool (thresholdPartitionSys (combineColoring (le_of_lt hr_lt) φ g) (kuwCapacity L m))
                (B (combineColoring (le_of_lt hr_lt) φ g))) ≤
          probEvent (unifDist (Fin n → Fin k))
            (fun g => decide (cap ≤ hitCountFin U₀ u_last g)) := by
        refine probEvent_mono _ fun g hg => ?_
        rw [hB_const g, Bool.and_eq_true, decide_eq_true_eq, isBasisBool_eq_true_iff] at hg
        rw [decide_eq_true_eq]
        rcases hg with ⟨huniv_gt, ⟨hind, hmax⟩⟩
        have hlast_eq : (⟨r + u_last.val, by have hu := u_last.isLt; omega⟩ : Fin m) = last := by
          ext; dsimp [u_last, last, k]; omega
        have hhit_eq : hitCountFin U₀ u_last g =
            blockHitCount (combineColoring (le_of_lt hr_lt) φ g) last B₀ := by
          rw [← hlast_eq, blockHitCount_combine_ge (le_of_lt hr_lt) φ g u_last B₀]
        rw [hhit_eq]
        by_contra hlt_cap
        have hlt_strict : blockHitCount (combineColoring (le_of_lt hr_lt) φ g) last B₀ < cap := not_le.mp hlt_cap
        have hex_x : ∃ x : Fin n, x ∉ B₀ ∧ combineColoring (le_of_lt hr_lt) φ g x = last := by
          have hnot_sub : ¬ (Finset.univ.filter (fun x => decide (combineColoring (le_of_lt hr_lt) φ g x = last)) ⊆
              B₀.filter (fun x => decide (combineColoring (le_of_lt hr_lt) φ g x = last))) := by
            intro hsub
            have hle := Finset.card_le_card hsub
            unfold blockHitCount at huniv_gt hlt_strict
            omega
          rw [Finset.not_subset] at hnot_sub
          rcases hnot_sub with ⟨x, hxU, hxB⟩
          rw [Finset.mem_filter, decide_eq_true_eq] at hxU
          refine ⟨x, ?_, hxU.2⟩
          intro hxmem
          exact hxB (Finset.mem_filter.mpr ⟨hxmem, decide_eq_true hxU.2⟩)
        rcases hex_x with ⟨x, hxnot, hxlast⟩
        have hins_ind : (thresholdPartitionSys (combineColoring (le_of_lt hr_lt) φ g) (kuwCapacity L m)).indep
            (insert x B₀) = true := by
          rw [mem_thresholdPartitionSys]
          rw [mem_thresholdPartitionSys] at hind
          intro j
          by_cases hj : j = last
          · subst hj
            have hcnt : blockHitCount (combineColoring (le_of_lt hr_lt) φ g) last (insert x B₀) =
                blockHitCount (combineColoring (le_of_lt hr_lt) φ g) last B₀ + 1 := by
              unfold blockHitCount
              rw [Finset.filter_insert]
              simp only [hxlast, decide_true, ↓reduceIte]
              exact Finset.card_insert_of_notMem (fun h => hxnot (Finset.mem_filter.mp h).1)
            rw [hcnt]
            exact hlt_strict
          · have hcnt : blockHitCount (combineColoring (le_of_lt hr_lt) φ g) j (insert x B₀) =
                blockHitCount (combineColoring (le_of_lt hr_lt) φ g) j B₀ := by
              unfold blockHitCount
              rw [Finset.filter_insert]
              have hne : decide (combineColoring (le_of_lt hr_lt) φ g x = j) = false := by
                rw [decide_eq_false_iff_not, hxlast]
                exact fun h => hj h.symm
              simp [hne]
            rw [hcnt]
            exact hind j
        exact Bool.false_ne_true ((hmax x hxnot).symm.trans hins_ind)
      exact le_trans hmono (probEvent_hitCountFin_upper hk_pos hK8 U₀ u_last hU_le hmu_le hΔ_le ha_le)
  linarith

/-- **KUW88 Partition-Matroid Randomized Round Lower Bound**:
Let `m ≥ 2`, `r + 2 ≤ m`, and choose `L := Nat.log 2 (r * p * m + 2) + 1` (so `L = O(log(2 p m))`)
and `n ≥ 2048 * L * m ^ 3` (so `m = Ω((n / log(2 p n))^{1/3})`).
Then EVERY `r`-round `p`-processor randomized parallel algorithm `R : RandParAlg n p r`
has basis-search success probability `≤ (r * p * m + 2) * (1 / 2) ^ (6 * L) ≤ 1 / 3` on at least
one partition matroid `thresholdPartitionMatroid f (kuwCapacity L m)`! -/
theorem kuw88_rand_partition_matroid_lower_bound {n m p r : ℕ} (hm : 2 ≤ m) (hrm : r + 2 ≤ m)
    (hn : 2048 * (Nat.log 2 (r * p * m + 2) + 1) * m ^ 3 ≤ n)
    (R : RandParAlg n p r) :
    ∃ f : Fin n → Fin m,
      R.successProb (thresholdPartitionMatroid f (kuwCapacity (Nat.log 2 (r * p * m + 2) + 1) m)).toIndepSys ≤
        (1 / 3 : ℚ) := by
  let L := Nat.log 2 (r * p * m + 2) + 1
  have hL : 1 ≤ L := by omega
  have hm_pos : 0 < m := by omega
  let _instm : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let D := unifDist (Fin n → Fin m)
  let F := fun f : Fin n → Fin m => (thresholdPartitionMatroid f (kuwCapacity L m)).toIndepSys
  have hdet : ∀ d : ParQueryAlg n p r,
      probEvent D (fun f => d.solvesBasisBool (F f)) ≤ (1 / 3 : ℚ) := by
    intro d
    let B_ideal : (Fin n → Fin m) → Finset (Fin n) := fun f => idealEval n m L 0 d f
    have hB_meas : IsPrefixMeasurable r B_ideal := by
      have hgen : ∀ {k : ℕ} (s : ℕ) (alg : ParQueryAlg n p k),
          IsPrefixMeasurable (s + k) (fun f => idealEval n m L s alg f) := by
        intro k s alg
        induction alg generalizing s with
        | done B =>
            intro f₁ f₂ _
            rfl
        | @step k q next ih =>
            intro f₁ f₂ hproj
            have hans : (fun j => idealIndep n m L f₁ s (q j)) =
                (fun j => idealIndep n m L f₂ s (q j)) := by
              funext j
              exact idealIndep_prefixMeasurable (by omega : s < s + (k + 1)) (q j) f₁ f₂ hproj
            simp only [idealEval, hans]
            have hih := ih (fun j => idealIndep n m L f₂ s (q j)) (s + 1) f₁ f₂
            have hidx : s + 1 + k = s + (k + 1) := by ring
            rw [hidx] at hih
            exact hih hproj
      simpa using hgen 0 d
    have hsplit_sol :
        probEvent D (fun f => d.solvesBasisBool (F f)) ≤
          probEvent D (fun f => !idealQueriesAgree n m L 0 d f) +
          probEvent D (fun f => isBasisBool (F f) (B_ideal f)) := by
      simp only [probEvent]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun f _ => ?_
      by_cases hsol : d.solvesBasisBool (F f) = true
      · simp only [hsol, ↓reduceIte]
        by_cases hag : idealQueriesAgree n m L 0 d f = true
        · have hev : d.eval (F f) = B_ideal f := eval_eq_idealEval_of_agree 0 d f hag
          have hb : isBasisBool (F f) (B_ideal f) = true := by
            unfold ParQueryAlg.solvesBasisBool at hsol
            rwa [← hev]
          simp only [hb, ↓reduceIte]
          have hnn : 0 ≤ if (!idealQueriesAgree n m L 0 d f) = true then D.p f else 0 := by
            split_ifs; exact D.nonneg f; exact le_rfl
          linarith
        · have hnot : (!idealQueriesAgree n m L 0 d f) = true := by simp [hag]
          simp only [hnot, ↓reduceIte]
          have hnn : 0 ≤ if isBasisBool (F f) (B_ideal f) = true then D.p f else 0 := by
            split_ifs; exact D.nonneg f; exact le_rfl
          linarith
      · simp [hsol]
        exact add_nonneg
          (by split_ifs; exact D.nonneg f; exact le_rfl)
          (by split_ifs; exact D.nonneg f; exact le_rfl)
    have hq_err := probEvent_idealQueriesAgree_false_le (n := n) (m := m) (p := p) hL 0
      (by omega : 0 + r < m) (fun _ => d) (fun _ _ _ => rfl)
    have hb_err := probEvent_prefix_basis_le hm hrm hL hn B_ideal hB_meas
    have hpowL : r * p * m + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) (r * p * m + 2)
    have hsum_err :
        ((r * p * m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L) + 2 * (1 / 2 : ℚ) ^ (6 * L) ≤ (1 / 3 : ℚ) := by
      have hfactor :
          ((r * p * m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L) + 2 * (1 / 2 : ℚ) ^ (6 * L) =
            ((r * p * m + 2 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L) := by
        push_cast; ring
      rw [hfactor]
      have h1 : ((r * p * m + 2 : ℕ) : ℚ) ≤ (2 : ℚ) ^ L := by exact_mod_cast le_of_lt hpowL
      have h2 : (2 : ℚ) ^ L * (1 / 2 : ℚ) ^ (6 * L) = (1 / 2 : ℚ) ^ (5 * L) := by
        rw [show 6 * L = L + 5 * L by omega, pow_add (1 / 2 : ℚ) L (5 * L), ← mul_assoc, ← mul_pow]
        norm_num
      have h3 : (1 / 2 : ℚ) ^ (5 * L) ≤ (1 / 2 : ℚ) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc
        ((r * p * m + 2 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (6 * L)
          ≤ (2 : ℚ) ^ L * (1 / 2 : ℚ) ^ (6 * L) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℚ) ^ (5 * L) := h2
        _ ≤ (1 / 2 : ℚ) ^ 5 := h3
        _ ≤ (1 / 3 : ℚ) := by norm_num
    exact le_trans hsplit_sol (le_trans (add_le_add hq_err hb_err) hsum_err)
  obtain ⟨f, _, hf_le⟩ := yao_minimax_par_search D F hdet R
  exact ⟨f, hf_le⟩

/-- Deterministic `Ω((n / log(2 p n))^{1/3})` lower bound for unordered basis search on matroids,
obtained as an immediate corollary of `kuw88_rand_partition_matroid_lower_bound`. -/
theorem kuw88_det_partition_matroid_lower_bound {n m p r : ℕ} (hm : 2 ≤ m) (hrm : r + 2 ≤ m)
    (hn : 2048 * (Nat.log 2 (r * p * m + 2) + 1) * m ^ 3 ≤ n)
    (alg : ParQueryAlg n p r) :
    ∃ f : Fin n → Fin m,
      ¬ alg.SolvesBasis (thresholdPartitionMatroid f (kuwCapacity (Nat.log 2 (r * p * m + 2) + 1) m)).toIndepSys := by
  obtain ⟨f, hf⟩ := kuw88_rand_partition_matroid_lower_bound hm hrm hn (RandParAlg.ofDet alg)
  rw [RandParAlg.successProb_ofDet] at hf
  refine ⟨f, fun hsol => ?_⟩
  have htrue : alg.solvesBasisBool
      (thresholdPartitionMatroid f (kuwCapacity (Nat.log 2 (r * p * m + 2) + 1) m)).toIndepSys = true :=
    (alg.solvesBasisBool_eq_true_iff _).mpr hsol
  simp only [htrue, ↓reduceIte] at hf
  norm_num at hf

end PNP.KUW88DeterministicAndRandLBCore



