/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HolubMT19PrefixAndInfinTowersTheorem
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Alternating Prefix Towers & Tightness Bounds (Holub–Masopust–Thomazo 2019, Section 4)

Formalizes Section 6 (`Towers of prefixes`) of Holub, Masopust, and Thomazo (*Information and
Computation* 265:77–93, 2019, `doi:10.1016/j.ic.2019.01.004`; `arXiv:1705.02813v1`):

1. **`PrefixPattern` & `holubMT19_theorem17` (`[HolubMT19-E3]`):** Exact 6-state product-pattern
   characterization of infinite alternating prefix towers between two `RS59NFA`s via
   `RS59NFA.subsetDFA (prodNFA N₀ N₁)`, using repaired unconditionally non-negative exponents
   `(ℓ₁ + 1) * k₁ * k₂ - ℓ₁` and `(ℓ₂ + 1) * k₁ * k₂ - ℓ₂ - 1`.
2. **`holubMT19_example18`:** Explicit `2`-state regular `ex18K` vs non-regular context-free
   `ex18L` admitting finite prefix towers of all even heights `2k`, yet no infinite prefix tower.
3. **`holubMT19_lemma19`, `holubMT19_theorem20_partial`, & `holubMT19_theorem20_total` (`[P2-1]`):**
   Pure-`ℕ` inequality and exact quadratic upper bounds `⌊n₁ n₂ / 2⌋ + 1` (`PartialDFA`) and
   `⌊n₁ n₂ / 2⌋` (total `RS59DFA`).
4. **`holubMT19_theorem21`, `holubMT19_corollary22`, & `holubMT19_corollary22_total` (`[P2-1]`):**
   Tight binary `2d`-state vs `(e+1)`-state `PartialDFA` prefix tower of height `d(e+1)+1`
   (`⌊n₁ n₂ / 2⌋ + 1` for even `n₁, n₂ ≥ 2`), plus tight `2d`-state vs `2`-state total `RS59DFA`
   binary prefix towers hitting `(2 * d * 2) / 2 = 2 * d`.
5. **`holubMT19_corollary23` (`[E2]`):** Empty-free powerset determinization (`2^n - 1` states)
   giving NFA upper bound `2^(n₁+n₂-1) - 2^(n₁-1) - 2^(n₂-1) + 1`, matched with the repaired
   `Corollary 10` lower bound `2^(n₁+n₂-2) - 2^(n₂-1) + 2`.
6. **`holubMT19_corollary24`:** Pure-`ℕ` fixed-width `bitLen` binary NFA encoding yielding
   superpolynomial binary NFA prefix towers (`∀ p, ∃ n₀, ∀ n ≥ n₀, ... ∧ n^p < ws.length`).
-/

namespace PNP.HolubMT19

open PNP.RS59FiniteAutomataCore
open PNP.Ang87DFAMyhillNerodeCore

/-! ## Section 0: Shared Prefix-Tower & Arithmetic Helpers -/

private theorem take_prefix_take_le {α : Type*} {w : List α} {i j : ℕ} (h : i ≤ j) :
    w.take i <+: w.take j :=
  ⟨(w.take j).drop i, by
    rw [show w.take i = (w.take j).take i by rw [List.take_take, Nat.min_eq_left h],
      List.take_append_drop]⟩

private theorem inf_tower_pair_of_hasInf {α : Type*} {rel : List α → List α → Prop}
    {K L : List α → Prop} (h : HasInfTowerWith rel K L) :
    ∃ u v : ℕ → List α, (∀ t, rel (u t) (v t) ∧ rel (v t) (u (t + 1))) ∧
      (∀ t, K (u t)) ∧ (∀ t, L (v t)) := by
  obtain ⟨w, h0, hw⟩ := h
  obtain ⟨s, hk0, hs⟩ : ∃ s : ℕ → List α, K (s 0) ∧
      ∀ i, rel (s i) (s (i + 1)) ∧ (K (s i) → L (s (i + 1))) ∧ (L (s i) → K (s (i + 1))) :=
    h0.elim (fun ha => ⟨w, ha, hw⟩)
      (fun hb => ⟨fun i => w (i + 1), (hw 0).2.2 hb, fun i => hw (i + 1)⟩)
  have halt : ∀ t, K (s (2 * t)) ∧ L (s (2 * t + 1)) := fun t => by
    induction t with
    | zero => exact ⟨hk0, (hs 0).2.1 hk0⟩
    | succ _ ih => exact ⟨(hs _).2.2 ih.2, (hs _).2.1 ((hs _).2.2 ih.2)⟩
  exact ⟨fun t => s (2 * t), fun t => s (2 * t + 1),
    fun _ => ⟨(hs _).1, (hs _).1⟩, fun t => (halt t).1, fun t => (halt t).2⟩

private theorem hasInfPrefixTower_of_even_odd {α : Type*} {K L : List α → Prop}
    (u v : ℕ → List α) (hpre : ∀ t, u t <+: v t ∧ v t <+: u (t + 1))
    (hK : ∀ t, K (u t)) (hL : ∀ t, L (v t)) : HasInfPrefixTower K L := by
  by_cases hnon_disj : ∃ w, K w ∧ L w
  · rcases hnon_disj with ⟨w, hw0, hw1⟩
    exact ⟨fun _ => w, .inl hw0, fun _ => ⟨List.prefix_refl w, fun _ => hw1, fun _ => hw0⟩⟩
  · refine ⟨fun i => if i % 2 = 0 then u (i / 2) else v (i / 2), .inl (hK 0), fun i => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · have hi1 : (i + 1) % 2 = 1 := by omega
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      simp only [he, ↓reduceIte, hi1, reduceCtorEq, hdiv]
      exact ⟨(hpre (i / 2)).1, fun _ => hL (i / 2),
        fun h => absurd ⟨hK (i / 2), h⟩ (hnon_disj ⟨_, ·⟩)⟩
    · have hi1 : (i + 1) % 2 = 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      simp only [ho, reduceCtorEq, ↓reduceIte, hi1, hdiv]
      exact ⟨(hpre (i / 2)).2, fun h => absurd ⟨h, hL (i / 2)⟩ (hnon_disj ⟨_, ·⟩),
        fun _ => hK (i / 2 + 1)⟩

private theorem prefix_tower_mono {α : Type*} {K L : List α → Prop} {ws : List (List α)}
    (htow : IsPrefixTower K L ws) :
    ∀ {a b : ℕ} (ha : a ≤ b) (hb : b < ws.length), ws[a] <+: ws[b] := by
  intro a b hab hb
  induction hab with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
      exact (ih (Nat.lt_of_succ_lt hb)).trans (htow.2 m hb).1

/-! ## Section 4.1: Product NFA Pattern Characterization (`Theorem 17 [E3]`) -/

/-- Direct product NFA `N₀ × N₁` over `Q₀ × Q₁` running `N₀` and `N₁` in lockstep. -/
def prodNFA {Q₀ Q₁ α : Type} (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) :
    RS59NFA (Q₀ × Q₁) α where
  start := fun p => N₀.start p.1 && N₁.start p.2
  step := fun p a q => N₀.step p.1 a q.1 && N₁.step p.2 a q.2
  accept := fun p => N₀.accept p.1 && N₁.accept p.2

private theorem prodNFA_reaches_iff {Q₀ Q₁ α : Type} (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α)
    (p q : Q₀ × Q₁) (w : List α) :
    (prodNFA N₀ N₁).reaches p w q ↔ N₀.reaches p.1 w q.1 ∧ N₁.reaches p.2 w q.2 := by
  induction w generalizing p with
  | nil => simp [RS59NFA.reaches_nil, Prod.ext_iff]
  | cons a w ih =>
      simp only [RS59NFA.reaches_cons, prodNFA, Bool.and_eq_true]
      constructor
      · rintro ⟨r, ⟨h0, h1⟩, hr⟩
        obtain ⟨hr0, hr1⟩ := (ih r).mp hr
        exact ⟨⟨r.1, h0, hr0⟩, ⟨r.2, h1, hr1⟩⟩
      · rintro ⟨⟨r0, h0, hr0⟩, ⟨r1, h1, hr1⟩⟩
        exact ⟨(r0, r1), ⟨h0, h1⟩, (ih (r0, r1)).mpr ⟨hr0, hr1⟩⟩

private theorem nfa_reaches_repWord {Q α : Type} (N : RS59NFA Q α) {q : Q} {z : List α}
    (hz : N.reaches q z q) (m : ℕ) : N.reaches q (repWord m z) q := by
  induction m with
  | zero => exact (RS59NFA.reaches_nil N q q).mpr rfl
  | succ m ih => rw [repWord, nfa_reaches_append]; exact ⟨q, hz, ih⟩

private theorem nfa_reaches_repWord_mul {Q α : Type} (N : RS59NFA Q α) {q : Q} {z : List α}
    {k : ℕ} (hz : N.reaches q (repWord k z) q) (m : ℕ) :
    N.reaches q (repWord (k * m) z) q := by
  induction m with
  | zero => simp [repWord]
  | succ m ih => rw [Nat.mul_succ, repWord_add, nfa_reaches_append]; exact ⟨q, ih, hz⟩

private theorem iter_back_cycle {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α)
    (X : Finset Q) (z : List α) (hback : ∀ a ∈ X, ∃ b ∈ X, N.reaches b z a)
    {target : Q} (ht : target ∈ X) :
    ∃ s ∈ X, ∃ k l : ℕ, 1 ≤ k ∧ N.reaches s (repWord k z) s ∧ N.reaches s (repWord l z) target := by
  classical
  let stepBack : Q → Q := fun a => if h : a ∈ X then Classical.choose (hback a h) else a
  let g : ℕ → Q := Nat.rec target fun _ p => stepBack p
  have hgX : ∀ t, g t ∈ X := fun t => by
    induction t with
    | zero => exact ht
    | succ t ih =>
        change (if h : g t ∈ X then Classical.choose (hback (g t) h) else g t) ∈ X
        rw [dite_eq_left_of_eq_true (eq_true ih)]
        exact (Classical.choose_spec (hback _ ih)).1
  have hgStep : ∀ t, N.reaches (g (t + 1)) z (g t) := fun t => by
    change N.reaches (if h : g t ∈ X then Classical.choose (hback (g t) h) else g t) z (g t)
    rw [dite_eq_left_of_eq_true (eq_true (hgX t))]
    exact (Classical.choose_spec (hback _ (hgX t))).2
  have hgDiff : ∀ a b, a ≤ b → N.reaches (g b) (repWord (b - a) z) (g a) := fun a b hab => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab; rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => exact (RS59NFA.reaches_nil N _ _).mpr rfl
    | succ d ih =>
        rw [repWord, nfa_reaches_append, ← Nat.add_assoc]
        exact ⟨g (a + d), hgStep (a + d), ih⟩
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card Q + 1) => g t.1) (by simp)
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨g i.1, hgX i.1, j.1 - i.1, i.1, by omega,
      heq ▸ hgDiff i.1 j.1 (le_of_lt hlt), hgDiff 0 i.1 (Nat.zero_le _)⟩
  · exact ⟨g j.1, hgX j.1, i.1 - j.1, j.1, by omega,
      heq.symm ▸ hgDiff j.1 i.1 (le_of_lt hlt), hgDiff 0 j.1 (Nat.zero_le _)⟩

/-- Six-state product-automaton pattern `(σ, σ₁, σ₂, τ, τ₁, τ₂)` characterizing existence of an
infinite alternating tower of prefixes between `N₀` and `N₁`. -/
def PrefixPattern {Q₀ Q₁ α : Type} (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α)
    (σ σ₁ σ₂ τ τ₁ τ₂ : Q₀ × Q₁) : Prop :=
  N₀.accept σ₁.1 = true ∧ N₁.accept τ₁.2 = true ∧
  (∃ u, reachesOptNFA (prodNFA N₀ N₁) none u σ) ∧
  (∃ x, (prodNFA N₀ N₁).reaches σ x σ₁ ∧ (prodNFA N₀ N₁).reaches σ x σ₂) ∧
  (∃ y, (prodNFA N₀ N₁).reaches τ y τ₁ ∧ (prodNFA N₀ N₁).reaches τ y τ₂) ∧
  (∃ u₁, (prodNFA N₀ N₁).reaches σ₂ u₁ τ) ∧
  (∃ u₂, (prodNFA N₀ N₁).reaches τ₂ u₂ σ)

/-- **Holub–Masopust–Thomazo (2019), Theorem 17 (`[HolubMT19-E3]`):**
Two NFAs `N₀, N₁` possess an infinite prefix tower iff there exists a `PrefixPattern` in
`prodNFA N₀ N₁`, proved via `RS59NFA.subsetDFA (prodNFA N₀ N₁)` and repaired non-negative
loop exponents `(ℓ₁ + 1) * k₁ * k₂ - ℓ₁` and `(ℓ₂ + 1) * k₁ * k₂ - ℓ₂ - 1`. -/
theorem holubMT19_theorem17 {Q₀ Q₁ α : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) :
    HasInfPrefixTower N₀.accepts N₁.accepts ↔
      ∃ σ σ₁ σ₂ τ τ₁ τ₂, PrefixPattern N₀ N₁ σ σ₁ σ₂ τ τ₁ τ₂ := by
  constructor
  · intro hinf
    obtain ⟨u_seq, v_seq, hpre, hA, hB⟩ := inf_tower_pair_of_hasInf hinf
    have hu_mono : ∀ a b, a ≤ b → u_seq a <+: u_seq b := fun a b hab => by
      induction hab with
      | refl => exact List.prefix_refl _
      | step _ ih => exact ih.trans ((hpre _).1.trans (hpre _).2)
    let D := (prodNFA N₀ N₁).subsetDFA
    obtain ⟨i, j, hij, heqD⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun t : Fin (Fintype.card (Finset (Q₀ × Q₁)) + 1) => D.eval (u_seq t.1)) (by simp)
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm heqD.symm (by have := Fin.val_ne_of_ne hij; omega)
    let u := u_seq i.1
    obtain ⟨zX, hzX⟩ := (hpre i.1).1
    obtain ⟨zY, hzY⟩ : v_seq i.1 <+: u_seq j.1 :=
      (hpre i.1).2.trans (hu_mono (i.1 + 1) j.1 hlt)
    let X := D.eval u
    let Y := D.eval (v_seq i.1)
    have hX_Y : Y = D.evalFrom X zX := by
      dsimp only [Y, X, u, RS59DFA.eval]; rw [← hzX, RS59DFA.evalFrom_append]
    have hX_loop : X = D.evalFrom X (zX ++ zY) := by
      change D.eval (u_seq i.1) = _
      rw [heqD]; dsimp only [RS59DFA.eval]
      rw [← hzY, ← hzX, List.append_assoc, RS59DFA.evalFrom_append]; rfl
    have hbackX : ∀ a ∈ X, ∃ b ∈ X, (prodNFA N₀ N₁).reaches b (zX ++ zY) a := fun a ha => by
      rw [hX_loop] at ha; exact (RS59NFA.subsetDFA_evalFrom_mem _ _ _ _).mp ha
    obtain ⟨q₀, f₁, hq0s, hq0r, hf1⟩ := hA i.1
    obtain ⟨p₀, f₂, hp0s, hp0r, hf2⟩ := hB i.1
    obtain ⟨q₁, hq1_u, _⟩ := (nfa_reaches_append N₁).mp (hzX ▸ hp0r)
    have hf1_X : (f₁, q₁) ∈ X := by
      dsimp only [X, RS59DFA.eval]
      rw [RS59NFA.subsetDFA_evalFrom_mem]
      refine ⟨(q₀, p₀), ?_, (prodNFA_reaches_iff N₀ N₁ _ _ _).mpr ⟨hq0r, hq1_u⟩⟩
      simp [D, RS59NFA.subsetDFA, prodNFA, hq0s, hp0s]
    obtain ⟨q₀', f₁', hq0's, hq0'r, _⟩ := hA j.1
    obtain ⟨q₂, hq2_v, _⟩ := (nfa_reaches_append N₀).mp (hzY ▸ hq0'r)
    have hf2_Y : (q₂, f₂) ∈ Y := by
      dsimp only [Y, RS59DFA.eval]
      rw [RS59NFA.subsetDFA_evalFrom_mem]
      refine ⟨(q₀', p₀), ?_, (prodNFA_reaches_iff N₀ N₁ _ _ _).mpr ⟨hq2_v, hp0r⟩⟩
      simp [D, RS59NFA.subsetDFA, prodNFA, hq0's, hp0s]
    rw [hX_Y, RS59NFA.subsetDFA_evalFrom_mem] at hf2_Y
    obtain ⟨y₀, hy0_X, hy0_r⟩ := hf2_Y
    obtain ⟨⟨s₁, t₁⟩, hst1_X, k₁, l₁, hk1, hcyc1, htail1⟩ :=
      iter_back_cycle (prodNFA N₀ N₁) X (zX ++ zY) hbackX hf1_X
    obtain ⟨⟨s₂, t₂⟩, hst2_X, k₂, l₂, hk2, hcyc2, htail2⟩ :=
      iter_back_cycle (prodNFA N₀ N₁) X (zX ++ zY) hbackX hy0_X
    dsimp only [X, RS59DFA.eval] at hst1_X hst2_X
    rw [RS59NFA.subsetDFA_evalFrom_mem] at hst1_X hst2_X
    obtain ⟨a₀, ha0_s, ha0_r⟩ := hst1_X
    obtain ⟨b₀, hb0_s, hb0_r⟩ := hst2_X
    simp only [D, RS59NFA.subsetDFA, Finset.mem_filter, Finset.mem_univ, true_and,
      prodNFA, Bool.and_eq_true] at ha0_s hb0_s
    rw [prodNFA_reaches_iff] at ha0_r hb0_r hcyc1 htail1 hcyc2 htail2
    let z := zX ++ zY
    let x := repWord l₁ z
    let y := repWord l₂ z ++ zX
    let u₁ := repWord ((l₁ + 1) * k₁ * k₂ - l₁) z
    let u₂ := zY ++ repWord ((l₂ + 1) * k₁ * k₂ - l₂ - 1) z
    have hmul_k1 : l₁ ≤ (l₁ + 1) * k₁ * k₂ := by
      have : 1 ≤ k₁ * k₂ := Nat.mul_pos hk1 hk2; nlinarith
    have hmul_k2 : l₂ + 1 ≤ (l₂ + 1) * k₁ * k₂ := by
      have : 1 ≤ k₁ * k₂ := Nat.mul_pos hk1 hk2; nlinarith
    have hxu1_eq : x ++ u₁ = repWord ((l₁ + 1) * k₁ * k₂) z := by
      dsimp only [x, u₁]; rw [← repWord_add, Nat.add_sub_cancel' hmul_k1]
    have hyu2_eq : y ++ u₂ = repWord ((l₂ + 1) * k₁ * k₂) z := by
      dsimp only [y, u₂]
      rw [List.append_assoc, ← List.append_assoc zX zY, ← List.append_assoc,
        repWord_succ_right, ← repWord_add,
        show l₂ + 1 + ((l₂ + 1) * k₁ * k₂ - l₂ - 1) = (l₂ + 1) * k₁ * k₂ by omega]
    have hx_loop1 : N₀.reaches s₁ (x ++ u₁) s₁ := by
      rw [hxu1_eq, show (l₁ + 1) * k₁ * k₂ = k₁ * ((l₁ + 1) * k₂) by ring]
      exact nfa_reaches_repWord_mul N₀ hcyc1.1 _
    have hx_loop2 : N₁.reaches t₂ (x ++ u₁) t₂ := by
      rw [hxu1_eq, show (l₁ + 1) * k₁ * k₂ = k₂ * ((l₁ + 1) * k₁) by ring]
      exact nfa_reaches_repWord_mul N₁ hcyc2.2 _
    have hy_loop1 : N₀.reaches s₁ (y ++ u₂) s₁ := by
      rw [hyu2_eq, show (l₂ + 1) * k₁ * k₂ = k₁ * ((l₂ + 1) * k₂) by ring]
      exact nfa_reaches_repWord_mul N₀ hcyc1.1 _
    have hy_loop2 : N₁.reaches t₂ (y ++ u₂) t₂ := by
      rw [hyu2_eq, show (l₂ + 1) * k₁ * k₂ = k₂ * ((l₂ + 1) * k₁) by ring]
      exact nfa_reaches_repWord_mul N₁ hcyc2.2 _
    obtain ⟨s', hs'_x, hs'_u1⟩ := (nfa_reaches_append N₀).mp hx_loop1
    obtain ⟨t₃, ht3_x, ht3_u1⟩ := (nfa_reaches_append N₁).mp hx_loop2
    obtain ⟨s₃, hs3_y, hs3_u2⟩ := (nfa_reaches_append N₀).mp hy_loop1
    obtain ⟨t', ht'_y, ht'_u2⟩ := (nfa_reaches_append N₁).mp hy_loop2
    have hty_f2 : N₁.reaches t₂ y f₂ :=
      (nfa_reaches_append N₁).mpr ⟨y₀.2, htail2.2, ((prodNFA_reaches_iff N₀ N₁ _ _ _).mp hy0_r).2⟩
    refine ⟨(s₁, t₂), (f₁, t₃), (s', t₃), (s₁, t₂), (s₃, f₂), (s₃, t'),
      hf1, hf2, ⟨u, (a₀.1, b₀.2), ?_, ?_⟩, ⟨x, ?_, ?_⟩, ⟨y, ?_, ?_⟩, ⟨u₁, ?_⟩, ⟨u₂, ?_⟩⟩
    · simp [prodNFA, ha0_s.1, hb0_s.2]
    · exact (prodNFA_reaches_iff N₀ N₁ _ _ _).mpr ⟨ha0_r.1, hb0_r.2⟩
    · exact (prodNFA_reaches_iff N₀ N₁ _ _ _).mpr ⟨htail1.1, ht3_x⟩
    · exact (prodNFA_reaches_iff N₀ N₁ _ _ _).mpr ⟨hs'_x, ht3_x⟩
    · exact (prodNFA_reaches_iff N₀ N₁ _ _ _).mpr ⟨hs3_y, hty_f2⟩
    · exact (prodNFA_reaches_iff N₀ N₁ _ _ _).mpr ⟨hs3_y, ht'_y⟩
    · exact (prodNFA_reaches_iff N₀ N₁ _ _ _).mpr ⟨hs'_u1, ht3_u1⟩
    · exact (prodNFA_reaches_iff N₀ N₁ _ _ _).mpr ⟨hs3_u2, ht'_u2⟩
  · rintro ⟨σ, σ₁, σ₂, τ, τ₁, τ₂, hf1, hf2, ⟨u, q₀, hq0s, hq0r⟩,
      ⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩, ⟨u₁, hu1⟩, ⟨u₂, hu2⟩⟩
    rw [prodNFA_reaches_iff] at hq0r hx1 hx2 hy1 hy2 hu1 hu2
    simp only [prodNFA, Bool.and_eq_true] at hq0s
    let blk := x ++ u₁ ++ y ++ u₂
    have hcycle : ∀ t, N₀.reaches σ.1 (repWord t blk) σ.1 ∧ N₁.reaches σ.2 (repWord t blk) σ.2 :=
      fun t =>
        (prodNFA_reaches_iff N₀ N₁ _ _ _).mp <| nfa_reaches_repWord (prodNFA N₀ N₁)
          ((prodNFA_reaches_iff N₀ N₁ _ _ _).mpr
            ⟨(nfa_reaches_append N₀).mpr ⟨τ₂.1, (nfa_reaches_append N₀).mpr ⟨τ.1,
                (nfa_reaches_append N₀).mpr ⟨σ₂.1, hx2.1, hu1.1⟩, hy2.1⟩, hu2.1⟩,
             (nfa_reaches_append N₁).mpr ⟨τ₂.2, (nfa_reaches_append N₁).mpr ⟨τ.2,
                (nfa_reaches_append N₁).mpr ⟨σ₂.2, hx2.2, hu1.2⟩, hy2.2⟩, hu2.2⟩⟩) t
    let uSeq : ℕ → List α := fun t => u ++ repWord t blk ++ x
    let vSeq : ℕ → List α := fun t => u ++ repWord t blk ++ x ++ u₁ ++ y
    refine hasInfPrefixTower_of_even_odd uSeq vSeq (fun t => ⟨⟨u₁ ++ y, ?_⟩, ⟨u₂ ++ x, ?_⟩⟩)
      (fun t => ⟨q₀.1, σ₁.1, hq0s.1, ?_, hf1⟩) (fun t => ⟨q₀.2, τ₁.2, hq0s.2, ?_, hf2⟩)
    · simp only [uSeq, vSeq, List.append_assoc]
    · simp only [uSeq, vSeq, ← repWord_succ_right, blk, List.append_assoc]
    · exact (nfa_reaches_append N₀).mpr
        ⟨σ.1, (nfa_reaches_append N₀).mpr ⟨σ.1, hq0r.1, (hcycle t).1⟩, hx1.1⟩
    · have hv : vSeq t = u ++ repWord t blk ++ (x ++ u₁ ++ y) := by simp [vSeq, List.append_assoc]
      rw [hv, nfa_reaches_append]
      refine ⟨σ.2, (nfa_reaches_append N₁).mpr ⟨σ.2, hq0r.2, (hcycle t).2⟩, ?_⟩
      exact (nfa_reaches_append N₁).mpr
        ⟨τ.2, (nfa_reaches_append N₁).mpr ⟨σ₂.2, hx2.2, hu1.2⟩, hy1.2⟩

/-! ## Section 4.2: Non-Regular Prefix Towers & Quadratic DFA Bounds (`Example 18`, `Lemma 19`, `Theorem 20`) -/

/-- Two-state total `RS59DFA` recognizing `{a, b}^* a` (`false = a`, `true = b`) for `Example 18`. -/
def ex18K : RS59DFA Bool Bool where
  start := false
  step := fun _ x => !x
  accept := id

/-- Context-free non-regular language `{a^m (b a^*)^n b | m > n ≥ 0}` (`false = a`, `true = b`)
for `Example 18`. -/
def ex18L (w : List Bool) : Bool :=
  (w.getLast? == some true) && decide (0 < (w.takeWhile (!·)).length) &&
    decide (w.count true ≤ (w.takeWhile (!·)).length)

/-- Word `w_j` of the `2k`-element prefix tower between `ex18K` and `ex18L`. -/
def ex18Word (k j : ℕ) : List Bool :=
  List.replicate k false ++ (List.replicate (j / 2) [true, false]).flatten ++
    if j % 2 = 1 then [true] else []

private theorem ex18K_accepts_iff (w : List Bool) : ex18K.accepts w ↔ w.getLast? = some false := by
  have h : ∀ s u, ex18K.evalFrom s u = true ↔ (u = [] ∧ s = true) ∨ u.getLast? = some false := by
    intro s u; induction u generalizing s with
    | nil => simp [RS59DFA.evalFrom]
    | cons x xs ih =>
        cases xs with
        | nil => cases x <;> simp [RS59DFA.evalFrom, ex18K]
        | cons _ _ => exact (ih _).trans (by simp)
  exact (h false w).trans (by simp)

private theorem takeWhile_rep_false_append (k : ℕ) : ∀ (r : List Bool),
    (r = [] ∨ r.head? = some true) →
    (List.replicate k false ++ r).takeWhile (!·) = List.replicate k false := by
  intro r hr
  induction k with
  | zero =>
      rw [List.replicate_zero, List.nil_append]
      rcases hr with rfl | hhd
      · rfl
      · cases r with
        | nil => cases hhd
        | cons x _ =>
            obtain rfl : x = true := by simpa using hhd
            rw [List.takeWhile_cons]; simp
  | succ k ih => simp [List.replicate_succ, ih]

private theorem count_true_rep_false (k : ℕ) : (List.replicate k false).count true = 0 := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]

private theorem count_true_pairs (m : ℕ) : ((List.replicate m [true, false]).flatten).count true = m := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, List.flatten_cons, ih]

private theorem flatten_rep_succ_right {α : Type*} (m : ℕ) (blk : List α) :
    (List.replicate (m + 1) blk).flatten = (List.replicate m blk).flatten ++ blk := by
  induction m with
  | zero => simp
  | succ m ih =>
      conv_lhs => rw [List.replicate_succ, List.flatten_cons, ih]
      simp [List.replicate_succ, List.append_assoc]

private theorem getLast?_rep_succ {α : Type*} (n : ℕ) (x : α) :
    (List.replicate (n + 1) x).getLast? = some x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.getLast?_cons_of_ne_nil (by simp)]
      exact ih

private theorem takeWhile_prefix_of_getLast_true :
    ∀ {u v : List Bool}, u.getLast? = some true → u <+: v → v.takeWhile (!·) = u.takeWhile (!·) := by
  intro u v hlast hpre
  obtain ⟨t, rfl⟩ := hpre
  induction u with
  | nil => simp at hlast
  | cons x xs ih =>
      cases x with
      | true => simp
      | false =>
          have hxs : xs ≠ [] := by intro h; subst h; simp at hlast
          have hlast' : xs.getLast? = some true := by rwa [List.getLast?_cons_of_ne_nil hxs] at hlast
          simp [ih hlast']

/-- **Holub–Masopust–Thomazo (2019), Example 18:**
`ex18K` is a 2-state regular language, `ex18L` is non-regular (proved via `Ang87` distinguishing
prefixes `List.replicate m false`), both are disjoint, they yield prefix towers of height `2 * k`
for every `k : ℕ`, and yet `¬ HasInfPrefixTower ex18K.accepts (fun w => ex18L w = true)`. -/
theorem holubMT19_example18 :
    Fintype.card Bool = 2 ∧
    AngDFA.IsRegularLang (rs59DFAToAngDFA ex18K).lang ∧
    ¬ AngDFA.IsRegularLang ex18L ∧
    (∀ w, ¬ (ex18K.accepts w ∧ ex18L w = true)) ∧
    (∀ k : ℕ, ∃ ws : List (List Bool),
      IsPrefixTower ex18K.accepts (fun w => ex18L w = true) ws ∧ ws.length = 2 * k) ∧
    ¬ HasInfPrefixTower ex18K.accepts (fun w => ex18L w = true) := by
  have hdisj : ∀ w, ¬ (ex18K.accepts w ∧ ex18L w = true) := by
    intro w ⟨hk, hl⟩
    rw [ex18K_accepts_iff] at hk
    simp only [ex18L, Bool.and_eq_true, beq_iff_eq] at hl
    rw [hk] at hl; simp at hl
  refine ⟨Fintype.card_bool, ⟨Bool, inferInstance, rs59DFAToAngDFA ex18K, rfl⟩, ?_, hdisj, ?_, ?_⟩
  · rintro ⟨Q, _, M, hM⟩
    let p : Fin (Fintype.card Q + 1) → List Bool := fun i => List.replicate (i.1 + 1) false
    have hpd : PairwiseDistinguishable ex18L p := by
      intro i j hij
      wlog hlt : i.1 < j.1 generalizing i j
      · obtain ⟨z, hz⟩ := this j i hij.symm (by have := Fin.val_ne_of_ne hij; omega)
        exact ⟨z, hz.symm⟩
      let z := List.replicate (j.1 + 1) true
      have hz_ne : z ≠ [] := by simp [z]
      have hz_last : z.getLast? = some true := getLast?_rep_succ j.1 true
      have htw_eq : ∀ m, (List.replicate (m + 1) false ++ z).takeWhile (!·) =
          List.replicate (m + 1) false := fun m =>
        takeWhile_rep_false_append (m + 1) z (.inr (by simp [z, List.replicate_succ]))
      have hcnt_z : z.count true = j.1 + 1 := by
        dsimp only [z]; induction (j.1 + 1) with
        | zero => rfl
        | succ _ ih => simp [List.replicate_succ, ih]
      refine ⟨z, ?_⟩
      have h1 : ex18L (p i ++ z) = false := by
        simp only [p, ex18L, htw_eq i.1, List.count_append, count_true_rep_false, hcnt_z,
          Nat.zero_add, List.length_replicate, decide_eq_true_eq, Bool.and_eq_false_imp,
          Bool.and_eq_true, beq_iff_eq, decide_eq_false_iff_not]
        intro _; omega
      have h2 : ex18L (p j ++ z) = true := by
        simp only [p, ex18L, htw_eq j.1, List.count_append, count_true_rep_false, hcnt_z,
          Nat.zero_add, List.length_replicate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨⟨?_, Nat.succ_pos _⟩, le_refl _⟩
        rw [List.getLast?_append_of_ne_nil _ hz_ne, hz_last]
      rw [h1, h2]; decide
    have hle := pairwiseDistinguishable_card_le M hM p hpd
    omega
  · intro k
    cases k with
    | zero => exact ⟨[], ⟨fun h => absurd rfl h, fun _ hi => by simp at hi⟩, rfl⟩
    | succ k' =>
        let k := k' + 1
        refine ⟨(List.range (2 * k)).map (ex18Word k), ?_, by simp [k]⟩
        refine isTowerWith_of_parity hdisj (fun i hi => ?_) (fun i hi => ?_)
        · simp only [List.length_map, List.length_range] at hi
          simp only [List.getElem_map, List.getElem_range]
          rcases Nat.mod_two_eq_zero_or_one i with he | ho
          · have h1 : (i + 1) % 2 = 1 := by omega
            have h2 : (i + 1) / 2 = i / 2 := by omega
            exact ⟨[true], by simp [ex18Word, he, h1, h2, List.append_assoc]⟩
          · have h1 : (i + 1) % 2 = 0 := by omega
            have h2 : (i + 1) / 2 = i / 2 + 1 := by omega
            exact ⟨[false], by
              simp [ex18Word, ho, h1, h2, flatten_rep_succ_right, List.append_assoc]⟩
        · simp only [List.length_map, List.length_range] at hi
          simp only [List.getElem_map, List.getElem_range]
          constructor
          · intro he
            rw [ex18K_accepts_iff]
            simp only [ex18Word, he, reduceCtorEq, ↓reduceIte, List.append_nil]
            cases hm : i / 2 with
            | zero => simp [k, getLast?_rep_succ]
            | succ m =>
                rw [flatten_rep_succ_right, ← List.append_assoc,
                  List.getLast?_append_of_ne_nil _ (by simp)]
                simp
          · intro ho
            simp only [ex18Word, ho, ↓reduceIte, ex18L, Bool.and_eq_true, beq_iff_eq,
              decide_eq_true_eq]
            have hlast : (List.replicate k false ++
                (List.replicate (i / 2) [true, false]).flatten ++ [true]).getLast? = some true := by
              rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
            have htw : (List.replicate k false ++
                (List.replicate (i / 2) [true, false]).flatten ++ [true]).takeWhile (!·) =
                List.replicate k false := by
              rw [List.append_assoc]
              apply takeWhile_rep_false_append
              cases hm : i / 2 with
              | zero => right; simp
              | succ m => right; simp [List.replicate_succ, List.flatten_cons]
            refine ⟨⟨hlast, by rw [htw, List.length_replicate]; exact Nat.succ_pos _⟩, ?_⟩
            rw [htw, List.length_replicate, List.count_append, List.count_append,
              count_true_rep_false, count_true_pairs]
            simp [k]; omega
  · intro hinf
    obtain ⟨u, v, hpre, hK, hL⟩ := inf_tower_pair_of_hasInf hinf
    have hv_mono : ∀ t, v 0 <+: v t := fun t => by
      induction t with
      | zero => exact List.prefix_refl _
      | succ t ih => exact ih.trans ((hpre t).2.trans (hpre (t + 1)).1)
    have hL0 := hL 0
    simp only [ex18L, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL0
    let m := ((v 0).takeWhile (!·)).length
    have hcount_bd : ∀ t, (v t).count true ≤ m := fun t => by
      have hLt := hL t
      simp only [ex18L, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLt
      have h2 := hLt.2
      rwa [takeWhile_prefix_of_getLast_true hL0.1.1 (hv_mono t)] at h2
    have hcount_step : ∀ t, (v t).count true + 1 ≤ (v (t + 1)).count true := fun t => by
      obtain ⟨d₁, hd1⟩ := (hpre t).2
      obtain ⟨d₂, hd2⟩ := (hpre (t + 1)).1
      have hd2_ne : d₂ ≠ [] := by
        intro h; subst h; simp only [List.append_nil] at hd2
        exact hdisj _ ⟨hK (t + 1), hd2 ▸ hL (t + 1)⟩
      have hv1_last : (v (t + 1)).getLast? = some true := by
        have h := hL (t + 1); simp only [ex18L, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
      rw [← hd2, List.getLast?_append_of_ne_nil _ hd2_ne] at hv1_last
      have htrue_d2 : 1 ≤ d₂.count true := by
        induction d₂ using List.reverseRecOn with
        | nil => simp at hv1_last
        | append_singleton p x =>
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq] at hv1_last
            subst hv1_last; simp
      rw [← hd2, ← hd1, List.count_append, List.count_append]; omega
    have hge : ∀ t, t ≤ (v t).count true := fun t => by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih => have := hcount_step t; omega
    have := hge (m + 1)
    have := hcount_bd (m + 1)
    omega

/-- **Holub–Masopust–Thomazo (2019), Lemma 19:**
Pure-`ℕ` inequality `4 * min (k₁ * k₂) (l₁ * l₂) ≤ (k₁ + l₁) * (k₂ + l₂)` (and `+ 2` when
`k₁ * k₂ ≠ l₁ * l₂`) whenever `0 < k₁ + k₂` and `0 < l₁ + l₂`. -/
theorem holubMT19_lemma19 {k₁ l₁ k₂ l₂ : ℕ} (hk : 0 < k₁ + k₂) (hl : 0 < l₁ + l₂) :
    4 * min (k₁ * k₂) (l₁ * l₂) ≤ (k₁ + l₁) * (k₂ + l₂) ∧
    (k₁ * k₂ ≠ l₁ * l₂ → 4 * min (k₁ * k₂) (l₁ * l₂) + 2 ≤ (k₁ + l₁) * (k₂ + l₂)) := by
  have hcore : ∀ a₁ b₁ a₂ b₂ : ℕ, 0 < a₁ + a₂ → 0 < b₁ + b₂ → a₁ ≤ b₁ →
      4 * min (a₁ * a₂) (b₁ * b₂) ≤ (a₁ + b₁) * (a₂ + b₂) ∧
      (a₁ * a₂ ≠ b₁ * b₂ → 4 * min (a₁ * a₂) (b₁ * b₂) + 2 ≤ (a₁ + b₁) * (a₂ + b₂)) := by
    intro a₁ b₁ a₂ b₂ ha hb hab
    by_cases h0 : a₁ = 0 ∨ a₂ = 0 ∨ b₁ = 0 ∨ b₂ = 0
    · have hmin0 : min (a₁ * a₂) (b₁ * b₂) = 0 := by rcases h0 with rfl | rfl | rfl | rfl <;> simp
      rw [hmin0]; refine ⟨Nat.zero_le _, fun hne => ?_⟩
      rcases h0 with rfl | rfl | rfl | rfl
      · have hpos : 0 < b₁ * b₂ := Nat.pos_of_ne_zero (by simpa using hne.symm)
        have hb1 : 0 < b₁ := Nat.pos_of_mul_pos_right hpos
        have hb2 : 0 < b₂ := Nat.pos_of_mul_pos_left hpos
        nlinarith
      · have hpos : 0 < b₁ * b₂ := Nat.pos_of_ne_zero (by simpa using hne.symm)
        have hb1 : 0 < b₁ := Nat.pos_of_mul_pos_right hpos
        have hb2 : 0 < b₂ := Nat.pos_of_mul_pos_left hpos
        nlinarith
      · have hpos : 0 < a₁ * a₂ := Nat.pos_of_ne_zero (by simpa using hne)
        have ha1 : 0 < a₁ := Nat.pos_of_mul_pos_right hpos
        have ha2 : 0 < a₂ := Nat.pos_of_mul_pos_left hpos
        nlinarith
      · have hpos : 0 < a₁ * a₂ := Nat.pos_of_ne_zero (by simpa using hne)
        have ha1 : 0 < a₁ := Nat.pos_of_mul_pos_right hpos
        have ha2 : 0 < a₂ := Nat.pos_of_mul_pos_left hpos
        nlinarith
    · have ha1 : 1 ≤ a₁ := by omega
      have ha2 : 1 ≤ a₂ := by omega
      have hb1 : 1 ≤ b₁ := by omega
      have hb2 : 1 ≤ b₂ := by omega
      by_cases ha2b2 : a₂ ≤ b₂
      · have hle : a₁ * a₂ ≤ b₁ * b₂ := Nat.mul_le_mul hab ha2b2
        rw [min_eq_left hle]
        refine ⟨by nlinarith, fun hne => ?_⟩
        have hlt : a₁ < b₁ ∨ a₂ < b₂ := by
          by_contra hno
          have : a₁ = b₁ := by omega
          have : a₂ = b₂ := by omega
          exact hne (by subst_vars; rfl)
        rcases hlt with h1 | h2 <;> nlinarith
      · have hb2a2 : b₂ ≤ a₂ := by omega
        obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hab
        obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hb2a2
        by_cases hcmp : (a₁ + d₁) * b₂ ≤ a₁ * (b₂ + d₂)
        · rw [min_eq_right hcmp]
          have hid : (a₁ + (a₁ + d₁)) * (b₂ + d₂ + b₂) =
              4 * ((a₁ + d₁) * b₂) + d₁ * d₂ + 2 * (a₁ * (b₂ + d₂) - (a₁ + d₁) * b₂) := by
            zify [hcmp]; ring
          rw [hid]; refine ⟨by omega, fun hne => by
            have : (a₁ + d₁) * b₂ < a₁ * (b₂ + d₂) := by omega
            omega⟩
        · have hlt : a₁ * (b₂ + d₂) ≤ (a₁ + d₁) * b₂ := by omega
          rw [min_eq_left hlt]
          have hid : (a₁ + (a₁ + d₁)) * (b₂ + d₂ + b₂) =
              4 * (a₁ * (b₂ + d₂)) + d₁ * d₂ + 2 * ((a₁ + d₁) * b₂ - a₁ * (b₂ + d₂)) := by
            zify [hlt]; ring
          rw [hid]; refine ⟨by omega, fun hne => by
            have : a₁ * (b₂ + d₂) < (a₁ + d₁) * b₂ := by omega
            omega⟩
  rcases le_total k₁ l₁ with h | h
  · exact hcore k₁ l₁ k₂ l₂ hk hl h
  · have := hcore l₁ k₁ l₂ k₂ hl hk h
    rw [min_comm (k₁ * k₂) (l₁ * l₂), Nat.add_comm k₁ l₁, Nat.add_comm k₂ l₂]
    exact ⟨this.1, fun hne => this.2 hne.symm⟩

private theorem card_filter_true_add_false {Q : Type} [Fintype Q] (p : Q → Bool) :
    (Finset.univ.filter (fun q => p q = true)).card +
      (Finset.univ.filter (fun q => p q = false)).card = Fintype.card Q := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q))
    (p := fun q => p q = true)
  simpa [Finset.card_univ, Bool.not_eq_true] using hpart

private theorem partialDFA_prefix_bound_of_all_defined {Q₀ Q₁ α : Type}
    [Fintype Q₀] [Fintype Q₁] (A : PartialDFA Q₀ α) (B : PartialDFA Q₁ α)
    (hAne : ∃ u, A.accepts u) (hBne : ∃ v, B.accepts v)
    (hno_inf : ¬ HasInfPrefixTower A.accepts B.accepts)
    {ws : List (List α)} (htow : IsPrefixTower A.accepts B.accepts ws)
    (hdef : ∀ (i : ℕ) (hi : i < ws.length), (A.eval? ws[i]).isSome ∧ (B.eval? ws[i]).isSome) :
    ws.length ≤ (Fintype.card Q₀ * Fintype.card Q₁) / 2 := by
  classical
  cases ws with
  | nil => simp
  | cons w₀ rest =>
      let ws := w₀ :: rest
      have hdisj := disjoint_of_not_hasInfPrefixTower hno_inf
      let FA : Finset Q₀ := Finset.univ.filter (fun q => A.accept q = true)
      let NA : Finset Q₀ := Finset.univ.filter (fun q => A.accept q = false)
      let FB : Finset Q₁ := Finset.univ.filter (fun q => B.accept q = true)
      let NB : Finset Q₁ := Finset.univ.filter (fun q => B.accept q = false)
      let X : Finset (Q₀ × Q₁) := FA ×ˢ NB
      let Y : Finset (Q₀ × Q₁) := NA ×ˢ FB
      have hFA_pos : 0 < FA.card := by
        obtain ⟨u, q, _, hacc⟩ := hAne
        exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩⟩
      have hFB_pos : 0 < FB.card := by
        obtain ⟨v, q, _, hacc⟩ := hBne
        exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩⟩
      have hcard_Q0 : FA.card + NA.card = Fintype.card Q₀ := card_filter_true_add_false A.accept
      have hcard_Q1 : FB.card + NB.card = Fintype.card Q₁ := card_filter_true_add_false B.accept
      have hX_card : X.card = FA.card * NB.card := Finset.card_product _ _
      have hY_card : Y.card = NA.card * FB.card := Finset.card_product _ _
      have hlem := holubMT19_lemma19 (k₁ := FA.card) (l₁ := NA.card) (k₂ := NB.card) (l₂ := FB.card)
        (by omega) (by omega)
      rw [hcard_Q0, Nat.add_comm NB.card FB.card, hcard_Q1, ← hX_card, ← hY_card] at hlem
      let p : Fin ws.length → Q₀ × Q₁ := fun i =>
        ((A.eval? ws[i.1]).get (hdef i.1 i.2).1, (B.eval? ws[i.1]).get (hdef i.1 i.2).2)
      have hpA : ∀ i : Fin ws.length, A.eval? ws[i.1] = some (p i).1 := fun i =>
        (Option.some_get (hdef i.1 i.2).1).symm
      have hpB : ∀ i : Fin ws.length, B.eval? ws[i.1] = some (p i).2 := fun i =>
        (Option.some_get (hdef i.1 i.2).2).symm
      have hinj : Function.Injective p := by
        have hlt_absurd : ∀ (i j : Fin ws.length), p i = p j → i.1 < j.1 → False := by
          intro i j hij hlt
          have hi1 : i.1 + 1 < ws.length := lt_of_le_of_lt hlt j.2
          obtain ⟨u, hu⟩ := (htow.2 i.1 hi1).1
          obtain ⟨v, hv⟩ := prefix_tower_mono htow (Nat.succ_le_of_lt hlt) j.2
          have hstep_A : A.evalFrom? (some (p i).1) (u ++ v) = some (p i).1 := by
            rw [← hpA i, ← PartialDFA.eval?_append, ← List.append_assoc, hu]
            change A.eval? ((w₀ :: rest)[i.1.succ] ++ v) = A.eval? ws[i.1]
            rw [hv, hpA j, hpA i, hij]
          have hstep_B : B.evalFrom? (some (p i).2) (u ++ v) = some (p i).2 := by
            rw [← hpB i, ← PartialDFA.eval?_append, ← List.append_assoc, hu]
            change B.eval? ((w₀ :: rest)[i.1.succ] ++ v) = B.eval? ws[i.1]
            rw [hv, hpB j, hpB i, hij]
          have hrep_A : ∀ t, A.evalFrom? (some (p i).1) (repWord t (u ++ v)) = some (p i).1 := fun t => by
            induction t with | zero => simp [repWord] | succ t ih =>
              rw [repWord, PartialDFA.evalFrom?_append, hstep_A, ih]
          have hrep_B : ∀ t, B.evalFrom? (some (p i).2) (repWord t (u ++ v)) = some (p i).2 := fun t => by
            induction t with | zero => simp [repWord] | succ t ih =>
              rw [repWord, PartialDFA.evalFrom?_append, hstep_B, ih]
          let f0 : ℕ → List α := fun t => ws[i.1] ++ repWord t (u ++ v)
          let f1 : ℕ → List α := fun t => ws[i.1] ++ repWord t (u ++ v) ++ u
          have hfA0 : ∀ t, A.accepts (f0 t) ↔ A.accepts ws[i.1] := fun t => by
            simp only [PartialDFA.accepts, f0, PartialDFA.eval?_append, hpA i, hrep_A t]
          have hfB0 : ∀ t, B.accepts (f0 t) ↔ B.accepts ws[i.1] := fun t => by
            simp only [PartialDFA.accepts, f0, PartialDFA.eval?_append, hpB i, hrep_B t]
          have hfA1 : ∀ t, A.accepts (f1 t) ↔ A.accepts ws[i.1 + 1] := fun t => by
            dsimp only [PartialDFA.accepts, f1]
            rw [PartialDFA.eval?_append, PartialDFA.eval?_append, hpA i, hrep_A t, ← hpA i,
              ← PartialDFA.eval?_append, hu]
          have hfB1 : ∀ t, B.accepts (f1 t) ↔ B.accepts ws[i.1 + 1] := fun t => by
            dsimp only [PartialDFA.accepts, f1]
            rw [PartialDFA.eval?_append, PartialDFA.eval?_append, hpB i, hrep_B t, ← hpB i,
              ← PartialDFA.eval?_append, hu]
          rcases isTowerWith_mem_union htow i.1 i.2 with hAi | hBi
          · have hBi1 := (htow.2 i.1 hi1).2.1 hAi
            exact hno_inf (hasInfPrefixTower_of_even_odd f0 f1 (fun t => ⟨⟨u, rfl⟩,
              ⟨v, by simp [f0, f1, ← repWord_succ_right, List.append_assoc]⟩⟩)
              (fun t => (hfA0 t).mpr hAi) (fun t => (hfB1 t).mpr hBi1))
          · have hAi1 := (htow.2 i.1 hi1).2.2 hBi
            exact hno_inf (hasInfPrefixTower_of_even_odd f1 (fun t => f0 (t + 1)) (fun t =>
              ⟨⟨v, by simp [f0, f1, ← repWord_succ_right, List.append_assoc]⟩, ⟨u, rfl⟩⟩)
              (fun t => (hfA1 t).mpr hAi1) (fun t => (hfB0 (t + 1)).mpr hBi))
        intro i j hij
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact hlt_absurd i j hij hlt
        · exact hlt_absurd j i hij.symm hlt
      have hmem_X : ∀ i : Fin ws.length, A.accepts ws[i.1] → p i ∈ X := fun i hAi => by
        obtain ⟨q, hq, ha⟩ := hAi
        have hq_eq : (p i).1 = q := Option.some.inj ((hpA i).symm.trans hq)
        have hnb : B.accept (p i).2 = false := by
          cases hb : B.accept (p i).2 with
          | false => rfl
          | true => exact absurd ⟨⟨_, (hpA i), hq_eq ▸ ha⟩, ⟨_, (hpB i), hb⟩⟩ (hdisj _)
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq ▸ ha⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩⟩
      have hmem_Y : ∀ i : Fin ws.length, B.accepts ws[i.1] → p i ∈ Y := fun i hBi => by
        obtain ⟨q, hq, hb⟩ := hBi
        have hq_eq : (p i).2 = q := Option.some.inj ((hpB i).symm.trans hq)
        have hna : A.accept (p i).1 = false := by
          cases ha : A.accept (p i).1 with
          | false => rfl
          | true => exact absurd ⟨⟨_, (hpA i), ha⟩, ⟨_, (hpB i), hq_eq ▸ hb⟩⟩ (hdisj _)
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq ▸ hb⟩⟩
      have hpar : ∀ {K0 L0 : List α → Prop}, (∀ u, ¬ (K0 u ∧ L0 u)) → IsPrefixTower K0 L0 ws →
          K0 (ws.head (by simp [ws])) → ∀ (i : ℕ) (hi : i < ws.length),
            (i % 2 = 0 → K0 ws[i]) ∧ (i % 2 = 1 → L0 ws[i]) := by
        intro K0 L0 _ htw hk0 i hi
        induction i with
        | zero => exact ⟨fun _ => hk0, fun h => by omega⟩
        | succ i ih =>
            obtain ⟨ihk, ihl⟩ := ih (Nat.lt_of_succ_lt hi)
            rcases Nat.mod_two_eq_zero_or_one i with he | ho
            · exact ⟨fun h => by omega, fun _ => (htw.2 i hi).2.1 (ihk he)⟩
            · exact ⟨fun _ => (htw.2 i hi).2.2 (ihl ho), fun h => by omega⟩
      let evFun : Fin ((ws.length + 1) / 2) → Fin ws.length := fun k => ⟨2 * k.1, by omega⟩
      let odFun : Fin (ws.length / 2) → Fin ws.length := fun k => ⟨2 * k.1 + 1, by omega⟩
      have hev_inj : Function.Injective evFun := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [evFun] at this; omega)
      have hod_inj : Function.Injective odFun := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [odFun] at this; omega)
      have hbd : ((ws.length + 1) / 2 ≤ X.card ∧ ws.length / 2 ≤ Y.card) ∨
          ((ws.length + 1) / 2 ≤ Y.card ∧ ws.length / 2 ≤ X.card) := by
        rcases htow.1 (by simp) with hA0 | hB0
        · have hp0 := hpar hdisj htow hA0
          left; constructor
          · let f : Fin ((ws.length + 1) / 2) → {q // q ∈ X} :=
              fun k => ⟨p (evFun k), hmem_X _ ((hp0 _ (evFun k).2).1 (by simp [evFun]))⟩
            have hf : Function.Injective f := fun a b h => hev_inj (hinj (congrArg Subtype.val h))
            simpa using Fintype.card_le_of_injective f hf
          · let f : Fin (ws.length / 2) → {q // q ∈ Y} :=
              fun k => ⟨p (odFun k), hmem_Y _ ((hp0 _ (odFun k).2).2 (by simp [odFun]))⟩
            have hf : Function.Injective f := fun a b h => hod_inj (hinj (congrArg Subtype.val h))
            simpa using Fintype.card_le_of_injective f hf
        · have hp0 := hpar (fun u ⟨hb, ha⟩ => hdisj u ⟨ha, hb⟩) (isTowerWith_symm htow) hB0
          right; constructor
          · let f : Fin ((ws.length + 1) / 2) → {q // q ∈ Y} :=
              fun k => ⟨p (evFun k), hmem_Y _ ((hp0 _ (evFun k).2).1 (by simp [evFun]))⟩
            have hf : Function.Injective f := fun a b h => hev_inj (hinj (congrArg Subtype.val h))
            simpa using Fintype.card_le_of_injective f hf
          · let f : Fin (ws.length / 2) → {q // q ∈ X} :=
              fun k => ⟨p (odFun k), hmem_X _ ((hp0 _ (odFun k).2).2 (by simp [odFun]))⟩
            have hf : Function.Injective f := fun a b h => hod_inj (hinj (congrArg Subtype.val h))
            simpa using Fintype.card_le_of_injective f hf
      dsimp only [ws] at hbd
      by_cases hxy : X.card = Y.card
      · have h1 := hlem.1
        rcases hbd with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
      · have h2 := hlem.2 hxy
        rcases hbd with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega

/-- **Holub–Masopust–Thomazo (2019), Theorem 20 (`PartialDFA` Bound):**
For nonempty partial DFAs `A` (`n₁` states) and `B` (`n₂` states) admitting no infinite prefix
tower, every finite prefix tower has height at most `⌊n₁ n₂ / 2⌋ + 1`. -/
theorem holubMT19_theorem20_partial {Q₀ Q₁ α : Type} [Fintype Q₀] [Fintype Q₁]
    (A : PartialDFA Q₀ α) (B : PartialDFA Q₁ α)
    (hAne : ∃ u, A.accepts u) (hBne : ∃ v, B.accepts v)
    (hno_inf : ¬ HasInfPrefixTower A.accepts B.accepts)
    {ws : List (List α)} (htow : IsPrefixTower A.accepts B.accepts ws) :
    ws.length ≤ (Fintype.card Q₀ * Fintype.card Q₁) / 2 + 1 := by
  have heval_pre : ∀ {Q : Type} (M : PartialDFA Q α) {u v : List α},
      u <+: v → (M.eval? v).isSome → (M.eval? u).isSome := by
    intro Q M u v ⟨t, ht⟩ hv
    rw [← ht, PartialDFA.eval?_append] at hv
    cases hu : M.eval? u with
    | some _ => rfl
    | none => rw [hu, PartialDFA.evalFrom?_none] at hv; simp at hv
  have hdef : ∀ (i : ℕ) (hi : i < (ws.take (ws.length - 1)).length),
      (A.eval? (ws.take (ws.length - 1))[i]).isSome ∧
      (B.eval? (ws.take (ws.length - 1))[i]).isSome := by
    intro i hi
    have hil : i + 1 < ws.length := by rw [List.length_take] at hi; omega
    have hi_ws : i < ws.length := Nat.lt_of_succ_lt hil
    rw [List.getElem_take]
    rcases isTowerWith_mem_union htow i hi_ws with hAi | hBi
    · have hBi1 := (htow.2 i hil).2.1 hAi
      obtain ⟨qA, hqA, _⟩ := hAi; obtain ⟨qB, hqB, _⟩ := hBi1
      exact ⟨by simp [hqA], heval_pre B (htow.2 i hil).1 (by simp [hqB])⟩
    · have hAi1 := (htow.2 i hil).2.2 hBi
      obtain ⟨qB, hqB, _⟩ := hBi; obtain ⟨qA, hqA, _⟩ := hAi1
      exact ⟨heval_pre A (htow.2 i hil).1 (by simp [hqA]), by simp [hqB]⟩
  have hbd := partialDFA_prefix_bound_of_all_defined A B hAne hBne hno_inf
    (isTowerWith_take (ws.length - 1) htow) hdef
  rw [List.length_take] at hbd; omega

/-- **Holub–Masopust–Thomazo (2019), Theorem 20 (Total `RS59DFA` Bound `[P2-1]`):**
For nonempty total `RS59DFA`s `A` (`n₁` states) and `B` (`n₂` states) admitting no infinite prefix
tower, every finite prefix tower has height at most `⌊n₁ n₂ / 2⌋` (strictly tighter by `1` than
partial DFAs because `w_r` remains defined in `A × B`). -/
theorem holubMT19_theorem20_total {Q₀ Q₁ α : Type} [Fintype Q₀] [Fintype Q₁]
    (A : RS59DFA Q₀ α) (B : RS59DFA Q₁ α)
    (hAne : ∃ u, A.accepts u) (hBne : ∃ v, B.accepts v)
    (hno_inf : ¬ HasInfPrefixTower A.accepts B.accepts)
    {ws : List (List α)} (htow : IsPrefixTower A.accepts B.accepts ws) :
    ws.length ≤ (Fintype.card Q₀ * Fintype.card Q₁) / 2 := by
  let pA := rs59DFAToPartialDFA A
  let pB := rs59DFAToPartialDFA B
  have heqA : pA.accepts = A.accepts := funext fun w => propext (rs59DFAToPartialDFA_accepts A w)
  have heqB : pB.accepts = B.accepts := funext fun w => propext (rs59DFAToPartialDFA_accepts B w)
  exact partialDFA_prefix_bound_of_all_defined pA pB (heqA ▸ hAne) (heqB ▸ hBne)
    (heqA ▸ heqB ▸ hno_inf) (heqA ▸ heqB ▸ htow) fun i _ =>
      ⟨by simp [pA, PartialDFA.eval?, rs59DFAToPartialDFA_evalFrom],
       by simp [pB, PartialDFA.eval?, rs59DFAToPartialDFA_evalFrom]⟩

/-! ## Section 4.3: Tightness & Exponential Gaps (`Theorem 21`, `Corollaries 22–24`) -/

/-- Binary `2d`-state `PartialDFA` realizing `binaryThm3NFA d` (`Theorem 21`, Figure 12). -/
def partial2dDFA (d : ℕ) (hd : 1 ≤ d) : PartialDFA (Fin d × Bool) BinSym where
  start := (⟨0, hd⟩, true)
  step := fun (i, ev) s => match s with
    | .b => some (i, !ev)
    | .a => if h : i.1 + 1 < d then some (⟨i.1 + 1, h⟩, true) else none
  accept := Prod.snd

/-- `partial2dDFA d hd` recognizes the exact same language as `binaryThm3NFA d`. -/
theorem partial2dDFA_accepts_iff {d : ℕ} (hd : 1 ≤ d) (w : List BinSym) :
    (partial2dDFA d hd).accepts w ↔ (binaryThm3NFA d).accepts w := by
  have heval : ∀ w : List BinSym, (partial2dDFA d hd).eval? w =
      if h : w.count .a < d then some (⟨w.count .a, h⟩, decide (trailingB w % 2 = 0)) else none := by
    intro w; induction w using List.reverseRecOn with
    | nil =>
        have h0 : 0 < d := by omega
        simp [PartialDFA.eval?, partial2dDFA, h0, trailingB_nil]
    | append_singleton u sym ih =>
        rw [PartialDFA.eval?_append, ih]
        cases sym with
        | b =>
            have hcb : (u ++ [BinSym.b]).count BinSym.a = u.count BinSym.a := by simp
            rw [hcb]; split_ifs with hlt
            · simp only [PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil, partial2dDFA,
                trailingB_append_b, Option.some.injEq, Prod.ext_iff]
              refine ⟨trivial, ?_⟩
              by_cases hp : trailingB u % 2 = 0
              · have : (trailingB u + 1) % 2 ≠ 0 := by omega
                simp [hp, this]
              · have : (trailingB u + 1) % 2 = 0 := by omega
                simp [hp, this]
            · simp
        | a =>
            have hca : (u ++ [BinSym.a]).count BinSym.a = u.count BinSym.a + 1 := by simp
            rw [hca]; split_ifs with h1 h2 h2
            · simp only [PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil, partial2dDFA,
                h2, ↓reduceDIte, trailingB_append_a, Nat.zero_mod, decide_true]
            · simp only [PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil, partial2dDFA,
                h2, ↓reduceDIte]
            · omega
            · simp
  rw [binaryThm3NFA_accepts_iff hd w]
  unfold PartialDFA.accepts
  rw [heval w]
  split_ifs with hlt
  · simp [partial2dDFA]; omega
  · simp; omega

private theorem thm3BaseWord_prefix_props {d e i : ℕ} (hd : 1 ≤ d) (he_odd : e % 2 = 1)
    (hi : i ≤ d * (e + 1)) :
    let u := (thm3BaseWord d e).take i
    u.count .a ≤ d - 1 ∧ trailingB u % 2 = i % 2 ∧ (i % 2 = 1 → (binaryThm3DFA e).accepts u) := by
  let blk := repWord e [BinSym.b] ++ [BinSym.a]
  have hblk_len : blk.length = e + 1 := by simp [blk]
  have hcount_b : ∀ k : ℕ, (repWord k [BinSym.b]).count .a = 0 := fun k => by
    induction k with | zero => rfl | succ k ih => simp [repWord, ih]
  have hcount_blk : blk.count .a = 1 := by simp [blk, hcount_b]
  have hcount_rep : ∀ k : ℕ, (repWord k blk).count .a = k := fun k => by
    induction k with | zero => rfl | succ k ih => rw [repWord, List.count_append, hcount_blk, ih, Nat.add_comm]
  have htb_blk : ∀ k r : ℕ, trailingB (repWord k blk ++ repWord r [BinSym.b]) = r := fun k r => by
    induction r with
    | zero => cases k with
      | zero => rfl
      | succ k => rw [← repWord_succ_right]; simp only [repWord, blk, List.append_nil, ← List.append_assoc,
          trailingB_append_a]
    | succ r ih => rw [← repWord_succ_right, ← List.append_assoc, trailingB_append_b, ih]
  have htake_repB : ∀ m t, t ≤ m → (repWord m [BinSym.b]).take t = repWord t [BinSym.b] := fun m => by
    induction m with
    | zero => intro t ht; cases t with | zero => rfl | succ _ => omega
    | succ m ih => intro t ht; cases t with | zero => rfl | succ t => simp [repWord, ih t (by omega)]
  have htake_rep : ∀ q m r (rest : List BinSym), r ≤ e + 1 →
      (repWord (q + m) blk ++ rest).take (q * (e + 1) + r) =
      repWord q blk ++ (repWord m blk ++ rest).take r := fun q m r rest _ => by
    induction q with
    | zero => simp [repWord]
    | succ q ih =>
        have hn : (q + 1) * (e + 1) + r = (e + 1) + (q * (e + 1) + r) := by rw [Nat.succ_mul]; omega
        rw [Nat.succ_add, repWord, List.append_assoc, hn, List.take_append, hblk_len,
          List.take_of_length_le (by rw [hblk_len]; omega), Nat.add_sub_cancel_left, ih]
        simp only [repWord, blk, List.append_assoc]
  have heval_rep : ∀ k : ℕ,
      (binaryThm3DFA e).evalFrom? (some ⟨0, Nat.succ_pos e⟩) (repWord k blk) = some ⟨0, Nat.succ_pos e⟩ :=
    fun k => by induction k with
    | zero => rfl
    | succ k ih => rw [repWord, PartialDFA.evalFrom?_append, binaryThm3DFA_eval_block, ih]
  have hev_mod : (e + 1) % 2 = 0 := by omega
  by_cases hi1 : i < (d - 1) * (e + 1)
  · let q := i / (e + 1)
    let r := i % (e + 1)
    have hq_lt : q < d - 1 := Nat.div_lt_iff_lt_mul (Nat.succ_pos e) |>.mpr (by nlinarith)
    have hr_le : r ≤ e := by
      have : i % (e + 1) < e + 1 := Nat.mod_lt i (Nat.succ_pos e)
      dsimp only [r]; omega
    have hi_eq : i = q * (e + 1) + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod i (e + 1)).symm
    have hsplit_m : d - 1 = q + (d - 1 - q) := by omega
    have htake_u : (thm3BaseWord d e).take i = repWord q blk ++ repWord r [BinSym.b] := by
      dsimp only [thm3BaseWord]
      conv_lhs => rw [hsplit_m, hi_eq, htake_rep q (d - 1 - q) r (repWord (e + 1) [BinSym.b]) (by omega)]
      obtain ⟨m', hm'⟩ : ∃ m', d - 1 - q = m' + 1 := ⟨d - 2 - q, by omega⟩
      rw [hm', repWord, List.append_assoc,
        List.take_append_of_le_length (by rw [hblk_len]; omega),
        show blk = repWord e [BinSym.b] ++ [BinSym.a] from rfl,
        List.take_append_of_le_length (by simp; omega), htake_repB e r hr_le]
    dsimp only; rw [htake_u]
    refine ⟨by simp only [List.count_append, hcount_rep, hcount_b, Nat.add_zero]; omega, ?_, fun hodd => ?_⟩
    · rw [htb_blk, hi_eq, Nat.add_mod, Nat.mul_mod, hev_mod]; simp
    · have hr_odd : r % 2 = 1 := by rw [hi_eq, Nat.add_mod, Nat.mul_mod, hev_mod] at hodd; simpa using hodd
      refine ⟨⟨r, by omega⟩, ?_, by simpa [binaryThm3DFA] using hr_odd⟩
      rw [PartialDFA.eval?, show (binaryThm3DFA e).start = ⟨0, Nat.succ_pos e⟩ from rfl,
        PartialDFA.evalFrom?_append, heval_rep q, binaryThm3DFA_eval_repB hr_le]
  · let r := i - (d - 1) * (e + 1)
    have hr_le : r ≤ e + 1 := by
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      rw [hd_eq, Nat.succ_mul] at hi; omega
    have hi_eq : i = (d - 1) * (e + 1) + r := by omega
    have htake_u : (thm3BaseWord d e).take i = repWord (d - 1) blk ++ repWord r [BinSym.b] := by
      have h := htake_rep (d - 1) 0 r (repWord (e + 1) [BinSym.b]) hr_le
      rw [Nat.add_zero] at h
      change List.take ((d - 1) * (e + 1) + r) (thm3BaseWord d e) =
          repWord (d - 1) blk ++ List.take r ([] ++ repWord (e + 1) [BinSym.b]) at h
      rw [List.nil_append, htake_repB (e + 1) r hr_le] at h
      rw [hi_eq]; exact h
    dsimp only; rw [htake_u]
    refine ⟨by simp only [List.count_append, hcount_rep, hcount_b, Nat.add_zero]; exact le_refl _, ?_,
      fun hodd => ?_⟩
    · rw [htb_blk, hi_eq, Nat.add_mod, Nat.mul_mod, hev_mod]; simp
    · have hr_odd : r % 2 = 1 := by rw [hi_eq, Nat.add_mod, Nat.mul_mod, hev_mod] at hodd; simpa using hodd
      have hr_lt : r ≤ e := by omega
      refine ⟨⟨r, by omega⟩, ?_, by simpa [binaryThm3DFA] using hr_odd⟩
      rw [PartialDFA.eval?, show (binaryThm3DFA e).start = ⟨0, Nat.succ_pos e⟩ from rfl,
        PartialDFA.evalFrom?_append, heval_rep (d - 1), binaryThm3DFA_eval_repB hr_lt]

/-- **Holub–Masopust–Thomazo (2019), Theorem 21:**
For `d ≥ 1` and odd `e ≥ 1`, the `2d`-state `partial2dDFA d hd` and `(e+1)`-state `binaryThm3DFA e`
yield a binary prefix tower of height `d * (e + 1) + 1` and no infinite prefix tower. -/
theorem holubMT19_theorem21 {d e : ℕ} (hd : 1 ≤ d) (he_pos : 1 ≤ e) (he_odd : e % 2 = 1) :
    Fintype.card (Fin d × Bool) = 2 * d ∧ Fintype.card (Fin (e + 1)) = e + 1 ∧
    Fintype.card BinSym = 2 ∧
    (∃ ws : List (List BinSym),
      IsPrefixTower (partial2dDFA d hd).accepts (binaryThm3DFA e).accepts ws ∧
      ws.length = d * (e + 1) + 1) ∧
    ¬ HasInfPrefixTower (partial2dDFA d hd).accepts (binaryThm3DFA e).accepts := by
  obtain ⟨_, _, _, _, _, hno_sub⟩ := holubMT19_theorem3 hd he_pos he_odd
  have heqA : (partial2dDFA d hd).accepts = (binaryThm3NFA d).accepts :=
    funext fun w => propext (partial2dDFA_accepts_iff hd w)
  have hdisj : ∀ u, ¬ ((partial2dDFA d hd).accepts u ∧ (binaryThm3DFA e).accepts u) := by
    rw [heqA]
    intro u ⟨hA, hB⟩
    have := (binaryThm3NFA_accepts_iff hd u).mp hA
    have := binaryThm3DFA_accepts_props u hB
    omega
  let ws := (List.range (d * (e + 1) + 1)).map (fun i => (thm3BaseWord d e).take i)
  refine ⟨by simp [Nat.mul_comm], by simp, rfl, ⟨ws, ?_, by simp [ws]⟩, ?_⟩
  · refine isTowerWith_of_parity hdisj (fun i hi => ?_) (fun i hi => ?_)
    · simp only [ws, List.length_map, List.length_range] at hi
      simp only [ws, List.getElem_map, List.getElem_range]
      exact take_prefix_take_le (Nat.le_succ i)
    · simp only [ws, List.length_map, List.length_range] at hi
      simp only [ws, List.getElem_map, List.getElem_range]
      have hp := thm3BaseWord_prefix_props (d := d) (e := e) (i := i) hd he_odd (by omega)
      exact ⟨fun hev => (partial2dDFA_accepts_iff hd _).mpr
          ((binaryThm3NFA_accepts_iff hd _).mpr ⟨hp.1, by rw [hp.2.1, hev]⟩),
        fun hodd => hp.2.2 hodd⟩
  · exact fun hinf => hno_sub (heqA ▸ hasInfPrefixTower_to_subseqTower hinf)

/-- **Holub–Masopust–Thomazo (2019), Corollary 22 (`PartialDFA` Tightness):**
For all even `n₁, n₂ ≥ 2`, there exist binary `PartialDFA`s with `n₁` and `n₂` states having a
prefix tower of height `⌊n₁ n₂ / 2⌋ + 1` and no infinite prefix tower. -/
theorem holubMT19_corollary22 {n₁ n₂ : ℕ} (hn1 : 2 ≤ n₁) (hn2 : 2 ≤ n₂)
    (he1 : n₁ % 2 = 0) (he2 : n₂ % 2 = 0) :
    ∃ (Q₀ Q₁ : Type) (_ : Fintype Q₀) (_ : Fintype Q₁)
      (A : PartialDFA Q₀ BinSym) (B : PartialDFA Q₁ BinSym) (ws : List (List BinSym)),
      Fintype.card Q₀ = n₁ ∧ Fintype.card Q₁ = n₂ ∧
      IsPrefixTower A.accepts B.accepts ws ∧ ws.length = (n₁ * n₂) / 2 + 1 ∧
      ¬ HasInfPrefixTower A.accepts B.accepts := by
  let d := n₁ / 2
  let e := n₂ - 1
  have hd : 1 ≤ d := by omega
  have he_pos : 1 ≤ e := by omega
  have he_odd : e % 2 = 1 := by omega
  obtain ⟨hQ0, hQ1, _, ⟨ws, htow, hlen⟩, hno⟩ := holubMT19_theorem21 hd he_pos he_odd
  refine ⟨Fin d × Bool, Fin (e + 1), inferInstance, inferInstance,
    partial2dDFA d hd, binaryThm3DFA e, ws, by rw [hQ0]; omega, by rw [hQ1]; omega,
    htow, ?_, hno⟩
  rw [hlen]
  have hmul : d * (e + 1) = (n₁ * n₂) / 2 := by
    have hn1_eq : n₁ = 2 * d := by omega
    have hn2_eq : n₂ = e + 1 := by omega
    rw [hn1_eq, hn2_eq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  omega

/-- Total `2d`-state binary `RS59DFA` realizing `{w | w.count .a < d ∧ w.getLast? ≠ some .b}`
using `(⟨d - 1, hd⟩, true)` as the shared non-accepting sink state (`[HolubMT19-P2-1]`). -/
def total2dDFA (d : ℕ) (hd : 1 ≤ d) : RS59DFA (Fin d × Bool) BinSym where
  start := (⟨0, hd⟩, false)
  step := fun (i, sink) s => match s with
    | .b => (i, true)
    | .a => if h : i.1 + 1 < d then (⟨i.1 + 1, h⟩, false) else (⟨d - 1, by omega⟩, true)
  accept := fun p => !p.2

/-- Total `2`-state binary `RS59DFA` recognizing `{w | w.getLast? = some .b}`. -/
def total2StateBinDFA : RS59DFA Bool BinSym where
  start := false
  step := fun _ s => match s with | .b => true | .a => false
  accept := id

/-- **Holub–Masopust–Thomazo (2019), Corollary 22 Total (`[P2-1]`):**
For `d ≥ 1`, the `2d`-state total `total2dDFA d hd` and `2`-state total `total2StateBinDFA` yield
a binary prefix tower of exact tight height `2 * d = (2 * d * 2) / 2` and no infinite prefix
tower. -/
theorem holubMT19_corollary22_total {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (Fin d × Bool) = 2 * d ∧ Fintype.card Bool = 2 ∧
    (∃ ws : List (List BinSym),
      IsPrefixTower (total2dDFA d hd).accepts total2StateBinDFA.accepts ws ∧
      ws.length = (2 * d * 2) / 2) ∧
    ¬ HasInfPrefixTower (total2dDFA d hd).accepts total2StateBinDFA.accepts := by
  have hevalA : ∀ w : List BinSym, (total2dDFA d hd).eval w =
      if h : w.count .a < d then (⟨w.count .a, h⟩, decide (w.getLast? = some .b))
      else (⟨d - 1, by omega⟩, true) := by
    intro w; induction w using List.reverseRecOn with
    | nil =>
        have h0 : 0 < d := by omega
        simp [RS59DFA.eval, RS59DFA.evalFrom, total2dDFA, h0]
    | append_singleton u sym ih =>
        rw [RS59DFA.eval_append, ih]
        cases sym with
        | b =>
            have hcb : (u ++ [BinSym.b]).count BinSym.a = u.count BinSym.a := by simp
            rw [hcb]; split_ifs <;> simp [total2dDFA]
        | a =>
            have hca : (u ++ [BinSym.a]).count BinSym.a = u.count BinSym.a + 1 := by simp
            rw [hca]; split_ifs with h1 h2 h2
            · simp [total2dDFA, h2]
            · simp [total2dDFA, h2]
            · omega
            · dsimp only [RS59DFA.evalFrom, total2dDFA]
              split_ifs with hbad
              · omega
              · rfl
  have haccA : ∀ w : List BinSym,
      (total2dDFA d hd).accepts w ↔ w.count .a < d ∧ w.getLast? ≠ some .b := fun w => by
    unfold RS59DFA.accepts
    rw [hevalA w]
    split_ifs with hlt <;> simp [total2dDFA, hlt]
  have haccB : ∀ w : List BinSym,
      total2StateBinDFA.accepts w ↔ w.getLast? = some .b := fun w => by
    have h : ∀ s u, total2StateBinDFA.evalFrom s u = true ↔
        (u = [] ∧ s = true) ∨ u.getLast? = some .b := fun s u => by
      induction u generalizing s with
      | nil => simp [RS59DFA.evalFrom]
      | cons x xs ih =>
          cases xs with
          | nil => cases x <;> simp [RS59DFA.evalFrom, total2StateBinDFA]
          | cons _ _ => exact (ih _).trans (by simp)
    exact (h false w).trans (by simp)
  have hdisj : ∀ w, ¬ ((total2dDFA d hd).accepts w ∧ total2StateBinDFA.accepts w) :=
    fun w ⟨hA, hB⟩ => (haccA w).mp hA |>.2 ((haccB w).mp hB)
  let base := repWord (d - 1) [BinSym.b, BinSym.a] ++ [BinSym.b]
  have hcount_pair : ∀ m : ℕ, (repWord m [BinSym.b, BinSym.a]).count .a = m := fun m => by
    induction m with | zero => rfl | succ m ih => simp [repWord, ih]
  have htake_pair : ∀ (k : ℕ) (hk : k ≤ d - 1),
      base.take (2 * k) = repWord k [BinSym.b, BinSym.a] ∧
      (k < d - 1 → base.take (2 * k + 1) = repWord k [BinSym.b, BinSym.a] ++ [BinSym.b]) := by
    intro k hk
    have hlen_k : (repWord k [BinSym.b, BinSym.a]).length = 2 * k := by simp [Nat.mul_comm]
    have hsplit : d - 1 = k + (d - 1 - k) := by omega
    have hrep_split : repWord (d - 1) [BinSym.b, BinSym.a] =
        repWord k [BinSym.b, BinSym.a] ++ repWord (d - 1 - k) [BinSym.b, BinSym.a] := by
      conv_lhs => rw [hsplit, repWord_add]
    dsimp only [base]; rw [hrep_split, List.append_assoc]
    constructor
    · rw [List.take_append_of_le_length (by rw [hlen_k]), List.take_of_length_le (by rw [hlen_k])]
    · intro hlt
      obtain ⟨m, hm⟩ : ∃ m, d - 1 - k = m + 1 := ⟨d - 2 - k, by omega⟩
      rw [hm, repWord, List.append_assoc,
        List.take_append, hlen_k, show 2 * k + 1 - 2 * k = 1 by omega,
        List.take_of_length_le (by rw [hlen_k]; omega)]
      simp
  let ws := (List.range (2 * d)).map (fun i => base.take i)
  refine ⟨by simp [Nat.mul_comm], by simp, ⟨ws, ?_, by simp [ws]⟩, ?_⟩
  · refine isTowerWith_of_parity hdisj (fun i hi => ?_) (fun i hi => ?_)
    · simp only [ws, List.length_map, List.length_range] at hi
      simp only [ws, List.getElem_map, List.getElem_range]
      exact take_prefix_take_le (Nat.le_succ i)
    · simp only [ws, List.length_map, List.length_range] at hi
      simp only [ws, List.getElem_map, List.getElem_range]
      have hcnt : (base.take i).count .a ≤ d - 1 := by
        calc (base.take i).count .a ≤ base.count .a := (List.take_sublist i base).count_le .a
          _ = d - 1 := by simp [base, hcount_pair]
      constructor
      · intro he
        obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
        rw [haccA]
        refine ⟨by omega, ?_⟩
        rw [(htake_pair k (by omega)).1]
        cases k with
        | zero => simp [repWord]
        | succ k => rw [← repWord_succ_right, List.getLast?_append_of_ne_nil _ (by simp)]; simp
      · intro ho
        obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
        rw [haccB]
        by_cases hk : k < d - 1
        · rw [(htake_pair k (by omega)).2 hk, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
        · have hk_eq : k = d - 1 := by omega
          have hlen_base : base.length = 2 * d - 1 := by
            simp [base]; omega
          have heq_len : 2 * k + 1 = base.length := by omega
          rw [heq_len, List.take_length]
          dsimp only [base]; rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
  · intro hinf
    obtain ⟨u, v, hpre, hA, hB⟩ := inf_tower_pair_of_hasInf hinf
    have hstep_a : ∀ t, (u t).count .a + 1 ≤ (u (t + 1)).count .a := fun t => by
      obtain ⟨d₁, hd1⟩ := (hpre t).1
      obtain ⟨d₂, hd2⟩ := (hpre t).2
      have hv_last : (v t).getLast? = some .b := (haccB _).mp (hB t)
      have hu_last : (u (t + 1)).getLast? ≠ some .b := ((haccA _).mp (hA (t + 1))).2
      have hd2_ne : d₂ ≠ [] := by
        intro h; subst h; simp only [List.append_nil] at hd2
        exact hu_last (hd2 ▸ hv_last)
      have hd2_last : d₂.getLast? ≠ some .b := by
        intro h; apply hu_last; rw [← hd2, List.getLast?_append_of_ne_nil _ hd2_ne]; exact h
      have hd2_a : d₂.getLast hd2_ne = .a := by
        have hgl := List.getLast?_eq_some_getLast hd2_ne
        cases hl : d₂.getLast hd2_ne with
        | a => rfl
        | b => rw [hl] at hgl; exact absurd hgl hd2_last
      have ha_mem : BinSym.a ∈ d₂ := hd2_a ▸ List.getLast_mem hd2_ne
      have ha_pos : 1 ≤ d₂.count .a := List.count_pos_iff.mpr ha_mem
      rw [← hd2, ← hd1, List.count_append, List.count_append]; omega
    have hge : ∀ t, t ≤ (u t).count .a := fun t => by
      induction t with | zero => exact Nat.zero_le _ | succ t ih => have := hstep_a t; omega
    have hlt := ((haccA _).mp (hA d)).1
    have := hge d
    omega

/-- Empty-free subset determinization `PartialDFA` of an `RS59NFA` on `{S : Finset Q // S.Nonempty}`,
having `2^|Q| - 1` states (`Corollary 23`). -/
def nonemptySubsetPartialDFA {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (hS₀ : (Finset.univ.filter (fun q => N.start q = true)).Nonempty) :
    PartialDFA {S : Finset Q // S.Nonempty} α where
  start := ⟨Finset.univ.filter (fun q => N.start q = true), hS₀⟩
  step := fun S a =>
    let S' := Finset.univ.filter (fun q' => ∃ q ∈ S.1, N.step q a q' = true)
    if h : S'.Nonempty then some ⟨S', h⟩ else none
  accept := fun S => decide (∃ q ∈ S.1, N.accept q = true)

/-- `nonemptySubsetPartialDFA N hS₀` recognizes the exact same language as `N`. -/
theorem nonemptySubsetPartialDFA_accepts {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (hS₀ : (Finset.univ.filter (fun q => N.start q = true)).Nonempty)
    (w : List α) : (nonemptySubsetPartialDFA N hS₀).accepts w ↔ N.accepts w := by
  have hevalFrom : ∀ (w : List α) (S : {S : Finset Q // S.Nonempty}),
      (nonemptySubsetPartialDFA N hS₀).evalFrom? (some S) w =
        if h : ((RS59NFA.subsetDFA N).evalFrom S.1 w).Nonempty then
          some ⟨(RS59NFA.subsetDFA N).evalFrom S.1 w, h⟩
        else none := by
    intro w; induction w with
    | nil => intro S; simp [RS59DFA.evalFrom_nil, S.2]
    | cons a w ih =>
        intro S
        have hst : (nonemptySubsetPartialDFA N hS₀).step S a =
            if h : ((RS59NFA.subsetDFA N).step S.1 a).Nonempty then
              some ⟨(RS59NFA.subsetDFA N).step S.1 a, h⟩
            else none := rfl
        rw [PartialDFA.evalFrom?_cons, hst]
        by_cases h1 : ((RS59NFA.subsetDFA N).step S.1 a).Nonempty
        · simp only [h1, ↓reduceDIte]
          rw [ih ⟨_, h1⟩, RS59DFA.evalFrom_cons]
        · simp only [h1, ↓reduceDIte]
          rw [PartialDFA.evalFrom?_none]
          have hempty : (RS59NFA.subsetDFA N).step S.1 a = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp h1
          have hsub_empty : ∀ (u : List α), (RS59NFA.subsetDFA N).evalFrom ∅ u = ∅ := fun u => by
            induction u with
            | nil => rfl
            | cons b u ihu =>
                rw [RS59DFA.evalFrom_cons, show (RS59NFA.subsetDFA N).step ∅ b = ∅ by
                  ext x; simp [RS59NFA.subsetDFA], ihu]
          rw [RS59DFA.evalFrom_cons, hempty, hsub_empty]
          simp [Finset.not_nonempty_empty]
  rw [← RS59NFA.subsetDFA_accepts N w]
  unfold PartialDFA.accepts PartialDFA.eval? RS59DFA.accepts RS59DFA.eval
  rw [hevalFrom w (nonemptySubsetPartialDFA N hS₀).start]
  split_ifs with hne
  · simp [nonemptySubsetPartialDFA, RS59NFA.subsetDFA]
  · constructor
    · rintro ⟨_, h, _⟩; exact False.elim h
    · simp only [RS59NFA.subsetDFA, decide_eq_true_eq]
      rintro ⟨q, hq, _⟩
      exact absurd ⟨q, hq⟩ hne

/-- Cardinality of `{S : Finset Q // S.Nonempty}` is `2 ^ Fintype.card Q - 1`. -/
theorem card_nonemptySubset (Q : Type) [Fintype Q] [DecidableEq Q] :
    Fintype.card {S : Finset Q // S.Nonempty} = 2 ^ Fintype.card Q - 1 := by
  let e : Option {S : Finset Q // S.Nonempty} ≃ Finset Q :=
    { toFun := fun | none => ∅ | some S => S.1
      invFun := fun S => if h : S.Nonempty then some ⟨S, h⟩ else none
      left_inv := fun o => by
        cases o with
        | none => simp
        | some S => simp [S.2]
      right_inv := fun S => by
        by_cases h : S.Nonempty
        · simp [h]
        · simp [Finset.not_nonempty_iff_eq_empty.mp h] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_option, Fintype.card_finset] at hc
  omega

/-- **Holub–Masopust–Thomazo (2019), Corollary 23 (`[E2]`):**
For `n₁, n₂ ≥ 1`, any two NFAs with `n₁` and `n₂` states and no infinite prefix tower have
prefix tower height at most `2 ^ (n₁ + n₂ - 1) - 2 ^ (n₁ - 1) - 2 ^ (n₂ - 1) + 1`. Moreover, for
`n₁, n₂ ≥ 2`, `Theorem 9` / `Corollary 10` yields a matching exponential prefix tower of height
`2 ^ (n₁ + n₂ - 2) - 2 ^ (n₂ - 1) + 2`. -/
theorem holubMT19_corollary23 :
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
        ¬ HasInfPrefixTower A.accepts B.accepts) := by
  refine ⟨?_, ?_⟩
  · intro Q₀ Q₁ α _ _ _ _ A B hn1 hn2 hno_inf ws htow
    have htriv : 1 ≤ 2 ^ (Fintype.card Q₀ + Fintype.card Q₁ - 1) -
        2 ^ (Fintype.card Q₀ - 1) - 2 ^ (Fintype.card Q₁ - 1) + 1 := Nat.le_add_left _ _
    by_cases hAne : ∃ u, A.accepts u
    · by_cases hBne : ∃ v, B.accepts v
      · have hSA : (Finset.univ.filter (fun q => A.start q = true)).Nonempty := by
          obtain ⟨u, q₀, _, hs0, _⟩ := hAne; exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩⟩
        have hSB : (Finset.univ.filter (fun q => B.start q = true)).Nonempty := by
          obtain ⟨v, q₀, _, hs0, _⟩ := hBne; exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩⟩
        let dA := nonemptySubsetPartialDFA A hSA
        let dB := nonemptySubsetPartialDFA B hSB
        have heqA : dA.accepts = A.accepts :=
          funext fun w => propext (nonemptySubsetPartialDFA_accepts A hSA w)
        have heqB : dB.accepts = B.accepts :=
          funext fun w => propext (nonemptySubsetPartialDFA_accepts B hSB w)
        have hbd := holubMT19_theorem20_partial dA dB (heqA ▸ hAne) (heqB ▸ hBne)
          (heqA ▸ heqB ▸ hno_inf) (heqA ▸ heqB ▸ htow)
        rw [card_nonemptySubset, card_nonemptySubset] at hbd
        let a := 2 ^ (Fintype.card Q₀ - 1)
        let b := 2 ^ (Fintype.card Q₁ - 1)
        have ha1 : 1 ≤ a := Nat.one_le_pow _ _ (by omega)
        have hb1 : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
        have hpowA : 2 ^ Fintype.card Q₀ = 2 * a := by
          dsimp only [a]
          conv_lhs => rw [show Fintype.card Q₀ = (Fintype.card Q₀ - 1) + 1 by omega]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hpowB : 2 ^ Fintype.card Q₁ = 2 * b := by
          dsimp only [b]
          conv_lhs => rw [show Fintype.card Q₁ = (Fintype.card Q₁ - 1) + 1 by omega]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hpowAB : 2 ^ (Fintype.card Q₀ + Fintype.card Q₁ - 1) = 2 * a * b := by
          dsimp only [a, b]
          rw [show Fintype.card Q₀ + Fintype.card Q₁ - 1 =
              1 + (Fintype.card Q₀ - 1) + (Fintype.card Q₁ - 1) by omega,
            Nat.pow_add, Nat.pow_add, Nat.pow_one]
        have hprod_eq : (2 * a - 1) * (2 * b - 1) = 2 * (2 * a * b - a - b) + 1 := by
          have h0 : a ≤ 2 * a * b := by nlinarith
          have h1' : a + b ≤ 2 * a * b := by nlinarith
          have h1 : b ≤ 2 * a * b - a := by omega
          have h2a : 1 ≤ 2 * a := by omega
          have h2b : 1 ≤ 2 * b := by omega
          zify [h2a, h2b, h0, h1]; ring
        rw [hpowA, hpowB, hprod_eq] at hbd
        rw [hpowAB]; change ws.length ≤ 2 * a * b - a - b + 1
        omega
      · cases ws with
        | nil => simp
        | cons w rest =>
            cases rest with
            | nil => simp [htriv]
            | cons w₁ _ =>
                rcases isTowerWith_mem_union htow 0 (by simp) with hA | hB
                · exact absurd ((htow.2 0 (by simp)).2.1 hA) (fun h => hBne ⟨w₁, h⟩)
                · exact absurd hB (fun h => hBne ⟨w, h⟩)
    · cases ws with
      | nil => simp
      | cons w rest =>
          cases rest with
          | nil => simp [htriv]
          | cons w₁ _ =>
              rcases isTowerWith_mem_union htow 0 (by simp) with hA | hB
              · exact absurd hA (fun h => hAne ⟨w, h⟩)
              · exact absurd ((htow.2 0 (by simp)).2.2 hB) (fun h => hAne ⟨w₁, h⟩)
  · intro n₁ n₂ hn1 hn2
    obtain ⟨Q₀, Q₁, α, _, _, _, A, B, ws, hQ0, hQ1, hSig, htow, hlen, _, hno⟩ :=
      holubMT19_corollary10 hn1 hn2
    exact ⟨Q₀, Q₁, α, inferInstance, inferInstance, inferInstance, A, B, ws,
      hQ0, hQ1, hSig, htow, hlen, hno⟩

/-! ### Fixed-Width Binary Encoding (`Corollary 24`, Pure-`ℕ` `bitLen`) -/

private def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, x => decide (x % 2 = 1) :: natToBits L (x / 2)

private theorem natToBits_length (L x : ℕ) : (natToBits L x).length = L := by
  induction L generalizing x with | zero => rfl | succ L ih => simp [natToBits, ih]

private theorem natToBits_inj : ∀ (L x y : ℕ), x < 2 ^ L → y < 2 ^ L →
    natToBits L x = natToBits L y → x = y := by
  intro L; induction L with
  | zero => intro x y hx hy _; omega
  | succ L ih =>
      intro x y hx hy heq
      simp only [natToBits, List.cons.injEq, decide_eq_decide] at heq
      have hdiv := ih (x / 2) (y / 2) (by rw [Nat.pow_succ'] at hx; omega)
        (by rw [Nat.pow_succ'] at hy; omega) heq.2
      omega

private def towerSymToNat {m_A m_B : ℕ} : TowerSym m_A m_B → ℕ
  | .b => 0
  | .a i => i.1 + 1
  | .c j => m_A + j.1 + 1

private theorem towerSymToNat_lt {m_A m_B : ℕ} (s : TowerSym m_A m_B) :
    towerSymToNat s < m_A + m_B + 1 := by
  cases s with
  | b => simp only [towerSymToNat]; omega
  | a i => simp only [towerSymToNat]; have := i.2; omega
  | c j => simp only [towerSymToNat]; have := j.2; omega

private theorem towerSymToNat_inj {m_A m_B : ℕ} :
    Function.Injective (towerSymToNat (m_A := m_A) (m_B := m_B)) := by
  intro x y h
  cases x <;> cases y <;> simp only [towerSymToNat] at h
  · rfl
  · omega
  · omega
  · omega
  · exact congrArg TowerSym.a (Fin.ext (by omega))
  · rename_i i j; have := i.2; have := j.2; omega
  · omega
  · rename_i i j; have := i.2; have := j.2; omega
  · exact congrArg TowerSym.c (Fin.ext (by omega))

/-- Fixed-width `L`-bit binary encoding (`2 ≤ L`) of an `RS59NFA Q α` into a binary `RS59NFA` on
`Q ⊕ (Q × α × Fin (L - 1))`. -/
def binEncodeNFA {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (N : RS59NFA Q α) (L : ℕ) (_hL : 2 ≤ L) (enc : α → List Bool) :
    RS59NFA (Q ⊕ (Q × α × Fin (L - 1))) Bool where
  start := fun | .inl q => N.start q | .inr _ => false
  accept := fun | .inl q => N.accept q | .inr _ => false
  step := fun s b s' => match s, s' with
    | .inl q, .inr (q₀, a, k) => decide (q₀ = q ∧ k.1 = 0 ∧ (enc a)[0]? = some b)
    | .inr (q, a, k), .inr (q', a', k') =>
        decide (q' = q ∧ a' = a ∧ k'.1 = k.1 + 1 ∧ (enc a)[k.1 + 1]? = some b)
    | .inr (q, a, k), .inl q' =>
        decide (k.1 + 1 = L - 1 ∧ N.step q a q' = true ∧ (enc a)[L - 1]? = some b)
    | _, _ => false

/-- Concatenated binary encoding `(w.map enc).flatten` of a word `w : List α`. -/
def binEncodeWord {α : Type} (enc : α → List Bool) (w : List α) : List Bool :=
  (w.map enc).flatten

private theorem binEncodeWord_prefix_iff {α : Type} {enc : α → List Bool} {L : ℕ}
    (hL : 1 ≤ L) (hlen : ∀ a, (enc a).length = L) (hinj : Function.Injective enc) :
    ∀ {w₁ w₂ : List α}, binEncodeWord enc w₁ <+: binEncodeWord enc w₂ ↔ w₁ <+: w₂ := by
  intro w₁; induction w₁ with
  | nil => intro w₂; simp [binEncodeWord]
  | cons a w₁ ih =>
      intro w₂; cases w₂ with
      | nil =>
          simp only [binEncodeWord, List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil,
            List.prefix_nil]
          constructor
          · intro h; have := congrArg List.length h; simp [hlen a] at this; omega
          · intro h; cases h
      | cons b w₂ =>
          simp only [binEncodeWord, List.map_cons, List.flatten_cons]
          constructor
          · rintro ⟨t, ht⟩
            have ha_eq : enc a = enc b := by
              have h1 := congrArg (List.take L) ht
              rwa [List.append_assoc, List.take_left' (hlen a), List.take_left' (hlen b)] at h1
            obtain rfl : a = b := hinj ha_eq
            have hrem : (w₁.map enc).flatten ++ t = (w₂.map enc).flatten := by
              have h1 := congrArg (List.drop L) ht
              rwa [List.append_assoc, List.drop_left' (hlen a), List.drop_left' (hlen a)] at h1
            exact List.cons_prefix_cons.mpr ⟨rfl, ih.mp ⟨t, hrem⟩⟩
          · intro h
            obtain ⟨rfl, hpre⟩ : a = b ∧ w₁ <+: w₂ := by simpa using h
            obtain ⟨t, ht⟩ := (ih).mpr hpre
            exact ⟨t, by dsimp only [binEncodeWord] at ht; rw [List.append_assoc, ht]⟩

private theorem binEncodeNFA_accepts_iff {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (N : RS59NFA Q α) (L : ℕ) (hL : 2 ≤ L) (enc : α → List Bool)
    (hlen : ∀ a, (enc a).length = L) (u : List Bool) :
    (binEncodeNFA N L hL enc).accepts u ↔ ∃ w : List α, N.accepts w ∧ u = binEncodeWord enc w := by
  let E := binEncodeNFA N L hL enc
  have hstep_fwd : ∀ q q' a, N.step q a q' = true → E.reaches (.inl q) (enc a) (.inl q') := by
    intro q q' a hst
    have htail : ∀ (m : ℕ) (k : Fin (L - 1)), m = L - 2 - k.1 →
        E.reaches (.inr (q, a, k)) ((enc a).drop (k.1 + 1)) (.inl q') := by
      intro m; induction m with
      | zero =>
          intro k hm
          have hk_eq : k.1 + 1 = L - 1 := by omega
          have hdrop : (enc a).drop (k.1 + 1) = [(enc a)[L - 1]'(by rw [hlen]; omega)] := by
            rw [hk_eq, List.drop_eq_getElem_cons (by rw [hlen]; omega),
              List.drop_eq_nil_of_le (by rw [hlen]; omega)]
          rw [hdrop, RS59NFA.reaches_cons]
          exact ⟨.inl q', by simp [E, binEncodeNFA, hk_eq, hst, hlen, (by omega : L - 1 < L)],
            (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
      | succ m ih =>
          intro k hm
          have hk_lt : k.1 + 1 < L - 1 := by omega
          have hk_len : k.1 + 1 < (enc a).length := by rw [hlen]; omega
          have hdrop : (enc a).drop (k.1 + 1) =
              (enc a)[k.1 + 1]'hk_len :: (enc a).drop (k.1 + 2) :=
            List.drop_eq_getElem_cons hk_len
          rw [hdrop, RS59NFA.reaches_cons]
          let k' : Fin (L - 1) := ⟨k.1 + 1, hk_lt⟩
          have hk'_val : k'.1 = k.1 + 1 := rfl
          refine ⟨.inr (q, a, k'), ?_, ih k' (by omega)⟩
          simp [E, binEncodeNFA, k', hk_len]
    have ha_pos : 0 < (enc a).length := by rw [hlen]; omega
    have hsplit : enc a = (enc a)[0]'ha_pos :: (enc a).drop 1 := by
      simpa using List.drop_eq_getElem_cons ha_pos
    rw [hsplit, RS59NFA.reaches_cons]
    refine ⟨.inr (q, a, ⟨0, by omega⟩), ?_, htail (L - 2) ⟨0, by omega⟩ rfl⟩
    simp [E, binEncodeNFA, ha_pos]
  have htail_bwd : ∀ (u : List Bool) (q q' : Q) (a : α) (k : Fin (L - 1)),
      E.reaches (.inr (q, a, k)) u (.inl q') →
      ∃ u₂, u = (enc a).drop (k.1 + 1) ++ u₂ ∧ ∃ qm, N.step q a qm = true ∧
        E.reaches (.inl qm) u₂ (.inl q') := by
    intro u; induction u with
    | nil => intro q q' a k hr; rw [RS59NFA.reaches_nil] at hr; cases hr
    | cons b u ih =>
        intro q q' a k hr
        rw [RS59NFA.reaches_cons] at hr
        rcases hr with ⟨s₁, hst, hr1⟩
        cases s₁ with
        | inl qm =>
            have hpar : k.1 + 1 = L - 1 ∧ N.step q a qm = true ∧ (enc a)[L - 1]? = some b := by
              simpa [E, binEncodeNFA] using hst
            have hdrop : (enc a).drop (k.1 + 1) = [b] := by
              rw [hpar.1, List.drop_eq_getElem_cons (by rw [hlen]; omega)]
              have hget : (enc a)[L - 1]'(by rw [hlen]; omega) = b := by
                have := hpar.2.2; rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at this
                exact Option.some.inj this
              rw [hget, List.drop_eq_nil_of_le (by rw [hlen]; omega)]
            exact ⟨u, by rw [hdrop]; rfl, qm, hpar.2.1, hr1⟩
        | inr p =>
            rcases p with ⟨q₁, a₁, k₁⟩
            have hpar : q₁ = q ∧ a₁ = a ∧ k₁.1 = k.1 + 1 ∧ (enc a)[k.1 + 1]? = some b := by
              simpa [E, binEncodeNFA] using hst
            obtain ⟨rfl, rfl, hk1, hb⟩ := hpar
            obtain ⟨u₂, hu, qm, hqm, hr2⟩ := ih q₁ q' a₁ k₁ hr1
            have hk_len : k.1 + 1 < (enc a₁).length := by rw [hlen]; omega
            have hdrop : (enc a₁).drop (k.1 + 1) = b :: (enc a₁).drop (k₁.1 + 1) := by
              rw [List.drop_eq_getElem_cons hk_len, hk1]
              have hget : (enc a₁)[k.1 + 1]'hk_len = b := by
                rw [List.getElem?_eq_getElem hk_len] at hb; exact Option.some.inj hb
              rw [hget]
            exact ⟨u₂, by rw [hdrop, List.cons_append, hu], qm, hqm, hr2⟩
  have hbwd : ∀ (len : ℕ) (u : List Bool), u.length = len → ∀ q q',
      E.reaches (.inl q) u (.inl q') → ∃ w : List α, N.reaches q w q' ∧ u = binEncodeWord enc w := by
    intro len; induction len using Nat.strong_induction_on with
    | h len ih =>
        intro u hu q q' hr
        cases u with
        | nil => rw [RS59NFA.reaches_nil] at hr; cases hr; exact ⟨[], rfl, rfl⟩
        | cons b u' =>
            rw [RS59NFA.reaches_cons] at hr
            rcases hr with ⟨s₁, hst, hr1⟩
            cases s₁ with
            | inl _ => simp [E, binEncodeNFA] at hst
            | inr p =>
                rcases p with ⟨q₀, a, k⟩
                have hpar : q₀ = q ∧ k.1 = 0 ∧ (enc a)[0]? = some b := by
                  simpa [E, binEncodeNFA] using hst
                obtain ⟨rfl, hk0, hb⟩ := hpar
                obtain ⟨u₂, hu', qm, hstep, hr2⟩ := htail_bwd u' q₀ q' a k hr1
                have ha_pos : 0 < (enc a).length := by rw [hlen]; omega
                have hdrop0 : enc a = b :: (enc a).drop (k.1 + 1) := by
                  have h1 := List.drop_eq_getElem_cons ha_pos
                  have hget : (enc a)[0]'ha_pos = b := by
                    rw [List.getElem?_eq_getElem ha_pos] at hb; exact Option.some.inj hb
                  simpa [hk0, hget] using h1
                have hu_len : u₂.length < len := by
                  have hlen_u' := congrArg List.length hu'
                  rw [List.length_append, List.length_drop, hlen a, hk0] at hlen_u'
                  rw [← hu]; simp only [List.length_cons]; omega
                obtain ⟨w', hrw', hu2_eq⟩ := ih u₂.length hu_len u₂ rfl qm q' hr2
                exact ⟨a :: w', (RS59NFA.reaches_cons N q₀ a w' q').mpr ⟨qm, hstep, hrw'⟩, by
                  dsimp only [binEncodeWord] at hu2_eq
                  rw [binEncodeWord, List.map_cons, List.flatten_cons, ← hu2_eq, hdrop0,
                    List.cons_append, ← hu']⟩
  constructor
  · rintro ⟨s₀, s₁, hs, hr, ha⟩
    cases s₀ with
    | inr _ => simp [binEncodeNFA] at hs
    | inl q₀ =>
        cases s₁ with
        | inr _ => simp [binEncodeNFA] at ha
        | inl q₁ =>
            obtain ⟨w, hrw, rfl⟩ := hbwd u.length u rfl q₀ q₁ hr
            exact ⟨w, ⟨q₀, q₁, hs, hrw, ha⟩, rfl⟩
  · rintro ⟨w, ⟨q₀, q₁, hs, hrw, ha⟩, rfl⟩
    refine ⟨.inl q₀, .inl q₁, hs, ?_, ha⟩
    have hfwd : ∀ w q₀ q₁, N.reaches q₀ w q₁ →
        E.reaches (.inl q₀) (binEncodeWord enc w) (.inl q₁) := fun w => by
      induction w with
      | nil => intro q₀ q₁ hr; rw [RS59NFA.reaches_nil] at hr; subst hr; rfl
      | cons a w ih =>
          intro q₀ q₁ hr
          rw [RS59NFA.reaches_cons] at hr; rcases hr with ⟨qm, hst, hr'⟩
          rw [binEncodeWord, List.map_cons, List.flatten_cons, nfa_reaches_append]
          exact ⟨.inl qm, hstep_fwd q₀ qm a hst, ih qm q₁ hr'⟩
    exact hfwd w q₀ q₁ hrw

private def findExp4 (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if (2 ^ (k + 1) + 2) ^ 4 ≤ n then k + 1 else findExp4 n k

private theorem findExp4_spec {n : ℕ} (hn : 3 ^ 4 ≤ n) (s₀ : ℕ) (hs0_le : (2 ^ s₀ + 2) ^ 4 ≤ n)
    (hs0_n : s₀ ≤ n) :
    let s := findExp4 n n
    s₀ ≤ s ∧ (2 ^ s + 2) ^ 4 ≤ n ∧ n < (2 ^ (s + 1) + 2) ^ 4 := by
  have hgen : ∀ k, (∀ t, t ≤ k → s₀ ≤ t → (2 ^ t + 2) ^ 4 ≤ n → s₀ ≤ findExp4 n k) ∧
      (2 ^ (findExp4 n k) + 2) ^ 4 ≤ n ∧
      (n < (2 ^ (k + 1) + 2) ^ 4 → n < (2 ^ (findExp4 n k + 1) + 2) ^ 4) := fun k => by
    induction k with
    | zero =>
        refine ⟨fun t ht hst _ => by omega, by simpa [findExp4] using hn, fun h => by simpa [findExp4] using h⟩
    | succ k ih =>
        dsimp only [findExp4]; split_ifs with hle
        · refine ⟨fun t _ hst _ => ?_, hle, fun h => by omega⟩
          by_contra hlt; have : k + 1 < s₀ := by omega
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : t ≤ k + 1)
          omega
        · refine ⟨fun t ht hst htn => ?_, ih.2.1, fun _ => ih.2.2 (by omega)⟩
          have htk : t ≤ k := by
            rcases Nat.lt_or_eq_of_le ht with h | rfl
            · omega
            · exact absurd htn hle
          exact ih.1 t htk hst htn
  have htop : n < (2 ^ (n + 1) + 2) ^ 4 := by
    have h1 : n < 2 ^ (n + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
    have h2 : 2 ^ (n + 1) ≤ (2 ^ (n + 1) + 2) ^ 4 := by
      have : 1 ≤ 2 ^ (n + 1) + 2 := by omega
      calc 2 ^ (n + 1) ≤ 2 ^ (n + 1) + 2 := by omega
        _ = (2 ^ (n + 1) + 2) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ (n + 1) + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h := hgen n
  exact ⟨h.1 s₀ hs0_n (le_refl _) hs0_le, h.2.1, h.2.2 htop⟩

/-- **Holub–Masopust–Thomazo (2019), Corollary 24 (Pure-`ℕ` Binary NFA Tower):**
For every polynomial degree `p : ℕ`, there exists `n₀` such that for all `n ≥ n₀`, two binary
`RS59NFA`s with at most `n` states yield a prefix tower of height strictly greater than `n ^ p`
and no infinite prefix tower. -/
theorem holubMT19_corollary24 (p : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ (Q₀ Q₁ : Type) (_ : Fintype Q₀) (_ : Fintype Q₁)
        (A : RS59NFA Q₀ Bool) (B : RS59NFA Q₁ Bool) (ws : List (List Bool)),
        Fintype.card Q₀ ≤ n ∧ Fintype.card Q₁ ≤ n ∧
        IsPrefixTower A.accepts B.accepts ws ∧ n ^ p < ws.length ∧
        ¬ HasInfPrefixTower A.accepts B.accepts := by
  have hlin_pow : ∀ a s : ℕ, 2 * a + 6 ≤ s → a * (s + 2) < 2 ^ s := by
    intro a s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    clear hs; induction d with
    | zero =>
        rw [Nat.add_zero]
        induction a with
        | zero => simp
        | succ a iha =>
            have hpow : 2 ^ (2 * (a + 1) + 6) = 4 * 2 ^ (2 * a + 6) := by
              rw [show 2 * (a + 1) + 6 = (2 * a + 6) + 2 by omega, Nat.pow_add]; ring
            have h64 : 64 ≤ 2 ^ (2 * a + 6) := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ 2 * a + 6)
              simpa using this
            rw [hpow]; nlinarith
    | succ d ih =>
        conv_rhs => rw [show 2 * a + 6 + (d + 1) = (2 * a + 6 + d) + 1 by omega, Nat.pow_succ]
        have hstep : a * (2 * a + 6 + (d + 1) + 2) ≤ 2 * (a * (2 * a + 6 + d + 2)) := by
          have : 2 * a + 6 + (d + 1) + 2 ≤ 2 * (2 * a + 6 + d + 2) := by omega
          calc a * (2 * a + 6 + (d + 1) + 2)
            _ ≤ a * (2 * (2 * a + 6 + d + 2)) := Nat.mul_le_mul_left a this
            _ = 2 * (a * (2 * a + 6 + d + 2)) := Nat.mul_left_comm a 2 _
        omega
  let s₀ := 8 * p + 6
  refine ⟨(2 ^ s₀ + 2) ^ 4, fun n hn => ?_⟩
  have hn_base : 3 ^ 4 ≤ n := le_trans (by decide : 3 ^ 4 ≤ (2 ^ 6 + 2) ^ 4)
    (le_trans (Nat.pow_le_pow_left (by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ s₀); omega) 4) hn)
  have hs0_n : s₀ ≤ n := by
    have h1 : s₀ < 2 ^ s₀ := Nat.lt_two_pow_self
    have h2 : 2 ^ s₀ ≤ (2 ^ s₀ + 2) ^ 4 := by
      calc 2 ^ s₀ ≤ 2 ^ s₀ + 2 := by omega
        _ = (2 ^ s₀ + 2) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ s₀ + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨hs0_le, hn_lb, hn_ub⟩ := findExp4_spec hn_base s₀ hn hs0_n
  set s := findExp4 n n
  let m := 2 ^ s
  have hm8 : 8 ≤ m := by
    have : 2 ^ 6 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ s)
    dsimp only [m]; omega
  let ds := List.replicate m 1
  let es := List.replicate m 1
  let L := bitLen (2 * m)
  have hpow_L : 2 * m < 2 ^ L := lt_two_pow_bitLen (2 * m)
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L ≤ 1 := by omega
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hL1
    omega
  have hL_le : L ≤ 2 * m := bitLen_le_self (2 * m)
  obtain ⟨hca, hcb, hcs, ⟨ws0, htow0, hlen0⟩, _, hno0⟩ :=
    holubMT19_theorem9 ds es (by simp [ds]; omega)
      (fun d hd => by rw [(List.mem_replicate.mp hd).2])
      (fun e he => by rw [(List.mem_replicate.mp he).2])
  have hds_len : ds.length = m := List.length_replicate
  have hes_len : es.length = m := List.length_replicate
  let A₀ := nfa9A ds es.length
  let B₀ := nfa9B ds.length es
  let enc' : TowerSym ds.length es.length → List Bool := fun sym => natToBits L (towerSymToNat sym)
  have henc'_len : ∀ sym, (enc' sym).length = L := fun sym => natToBits_length L _
  have henc'_inj : Function.Injective enc' := fun x y h => towerSymToNat_inj <|
    natToBits_inj L _ _
      (by have := towerSymToNat_lt x; omega)
      (by have := towerSymToNat_lt y; omega) h
  let A := binEncodeNFA A₀ L hL2 enc'
  let B := binEncodeNFA B₀ L hL2 enc'
  have hdisj0 : ∀ w, ¬ (A₀.accepts w ∧ B₀.accepts w) :=
    disjoint_of_not_hasInfPrefixTower hno0
  have hdisjB : ∀ u, ¬ (A.accepts u ∧ B.accepts u) := by
    rintro u ⟨hA, hB⟩
    obtain ⟨w₁, hw1, rfl⟩ := (binEncodeNFA_accepts_iff A₀ L hL2 enc' henc'_len u).mp hA
    obtain ⟨w₂, hw2, heq⟩ := (binEncodeNFA_accepts_iff B₀ L hL2 enc' henc'_len _).mp hB
    have hpre1 : w₁ <+: w₂ :=
      (binEncodeWord_prefix_iff (by omega : 1 ≤ L) henc'_len henc'_inj).mp
        (heq ▸ List.prefix_refl _)
    have hpre2 : w₂ <+: w₁ :=
      (binEncodeWord_prefix_iff (by omega : 1 ≤ L) henc'_len henc'_inj).mp
        (heq.symm ▸ List.prefix_refl _)
    obtain ⟨t, ht⟩ := hpre1
    have hlen_t : t.length = 0 := by
      have hlen1 := congrArg List.length ht
      have hlen2 := hpre2.length_le
      rw [List.length_append] at hlen1; omega
    obtain rfl : t = [] := List.length_eq_zero_iff.mp hlen_t
    rw [List.append_nil] at ht; subst ht
    exact hdisj0 w₁ ⟨hw1, hw2⟩
  have hsum_rep : ∀ c, natSum (List.replicate c 1) = c := fun c => by
    induction c with | zero => rfl | succ k ih => simp [List.replicate_succ, natSum, ih, Nat.add_comm]
  have hpoly : m + 2 + (m + 2) * ((m + m + 1) * (2 * m)) ≤ (m + 2) ^ 4 := by
    have h1 : 1 + (m + m + 1) * (2 * m) ≤ (m + 2) ^ 3 := by
      have hm2 : (m + 2) ^ 3 = m ^ 3 + 6 * m ^ 2 + 12 * m + 8 := by ring
      rw [hm2]; nlinarith
    calc m + 2 + (m + 2) * ((m + m + 1) * (2 * m))
      _ = (m + 2) * (1 + (m + m + 1) * (2 * m)) := by ring
      _ ≤ (m + 2) * (m + 2) ^ 3 := Nat.mul_le_mul_left (m + 2) h1
      _ = (m + 2) ^ 4 := by ring
  refine ⟨_, _, inferInstance, inferInstance, A, B, ws0.map (binEncodeWord enc'), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hca, hcs]
    dsimp only [ds]; rw [hsum_rep m, hds_len]
    have hL_mul : (m + 1) * ((m + m + 1) * (L - 1)) ≤ (m + 1) * ((m + m + 1) * (2 * m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have hmono : m + 1 + (m + 1) * ((m + m + 1) * (2 * m)) ≤
        m + 2 + (m + 2) * ((m + m + 1) * (2 * m)) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))
    exact le_trans (le_trans (le_trans (Nat.add_le_add_left hL_mul _) hmono) hpoly) hn_lb
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hcb, hcs]
    dsimp only [es]; rw [hsum_rep m, hds_len]
    have hL_mul : (m + 2) * ((m + m + 1) * (L - 1)) ≤ (m + 2) * ((m + m + 1) * (2 * m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    exact le_trans (le_trans (Nat.add_le_add_left hL_mul _) hpoly) hn_lb
  · exact isTowerWith_map_of_disj (binEncodeWord enc')
      (fun h => (binEncodeWord_prefix_iff (by omega : 1 ≤ L) henc'_len henc'_inj).mpr h)
      (fun {w} hw => (binEncodeNFA_accepts_iff A₀ L hL2 enc' henc'_len _).mpr ⟨w, hw, rfl⟩)
      (fun {w} hw => (binEncodeNFA_accepts_iff B₀ L hL2 enc' henc'_len _).mpr ⟨w, hw, rfl⟩)
      hdisjB htow0
  · rw [List.length_map, hlen0]
    have hprod2 : ∀ c, natProd ((List.replicate c 1).map (· + 1)) = 2 ^ c := fun c => by
      induction c with
      | zero => rfl
      | succ c ih =>
          simp only [List.replicate_succ, List.map_cons, natProd, ih]
          rw [Nat.pow_succ]; ring
    have hws_lb : 2 ^ (2 * m) ≤ 2 * natProd (es.map (· + 1)) * (natProd (ds.map (· + 1)) - 1) + 2 := by
      dsimp only [ds, es]; rw [hprod2 m]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, Nat.pow_add]
      obtain ⟨t, ht⟩ : ∃ t, 2 ^ m = t + 1 := ⟨2 ^ m - 1, by omega⟩
      rw [ht]; simp only [Nat.add_sub_cancel]; nlinarith
    have hn_lt : n < 2 ^ (4 * (s + 2)) := by
      have hbase : 2 ^ (s + 1) + 2 ≤ 2 ^ (s + 2) := by
        conv_rhs => rw [show s + 2 = (s + 1) + 1 by omega, Nat.pow_succ]
        have : 2 ≤ 2 ^ (s + 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      calc n < (2 ^ (s + 1) + 2) ^ 4 := hn_ub
        _ ≤ (2 ^ (s + 2)) ^ 4 := Nat.pow_le_pow_left hbase 4
        _ = 2 ^ (4 * (s + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm (s + 2) 4]
    cases p with
    | zero =>
        simp only [Nat.pow_zero]
        have h2m : 2 ≤ 2 ^ (2 * m) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
        exact lt_of_lt_of_le (by omega : 1 < 2 ^ (2 * m)) hws_lb
    | succ p' =>
        have hp_pos : (p' + 1) ≠ 0 := Nat.succ_ne_zero p'
        have hpow_np : n ^ (p' + 1) < 2 ^ (4 * (p' + 1) * (s + 2)) := by
          calc n ^ (p' + 1) < (2 ^ (4 * (s + 2))) ^ (p' + 1) := Nat.pow_lt_pow_left hn_lt hp_pos
            _ = 2 ^ (4 * (p' + 1) * (s + 2)) := by
                rw [← Nat.pow_mul]; exact congrArg (2 ^ ·) (by ring)
        have hexp_lt : 4 * (p' + 1) * (s + 2) < 2 * m := by
          have h1 := hlin_pow (4 * (p' + 1)) s (by dsimp only [s₀] at hs0_le; omega)
          dsimp only [m]; omega
        have hpow_exp : 2 ^ (4 * (p' + 1) * (s + 2)) ≤ 2 ^ (2 * m) :=
          Nat.pow_le_pow_right (by omega) (le_of_lt hexp_lt)
        exact lt_of_lt_of_le (lt_of_lt_of_le hpow_np hpow_exp) hws_lb
  · intro hinf
    obtain ⟨u, v, hpre, hAu, hBv⟩ := inf_tower_pair_of_hasInf hinf
    choose wA hwA using fun t => (binEncodeNFA_accepts_iff A₀ L hL2 enc' henc'_len (u t)).mp (hAu t)
    choose wB hwB using fun t => (binEncodeNFA_accepts_iff B₀ L hL2 enc' henc'_len (v t)).mp (hBv t)
    refine hno0 (hasInfPrefixTower_of_even_odd wA wB (fun t => ⟨?_, ?_⟩)
      (fun t => (hwA t).1) (fun t => (hwB t).1))
    · exact (binEncodeWord_prefix_iff (by omega : 1 ≤ L) henc'_len henc'_inj).mp
        (by rw [← (hwA t).2, ← (hwB t).2]; exact (hpre t).1)
    · exact (binEncodeWord_prefix_iff (by omega : 1 ≤ L) henc'_len henc'_inj).mp
        (by rw [← (hwB t).2, ← (hwA (t + 1)).2]; exact (hpre t).2)

end PNP.HolubMT19
