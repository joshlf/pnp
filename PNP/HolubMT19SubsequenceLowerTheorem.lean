/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HolubMT19TowerUpperAndFactorCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Alternating Subsequence Tower Lower Bounds (Holub–Masopust–Thomazo 2019)

Formalizes the finite alternating subsequence tower lower bounds from Holub, Masopust, and
Thomazo (*Information and Computation* 265:77–93, 2019, `doi:10.1016/j.ic.2019.01.004`;
`arXiv:1705.02813v1`), Sections 3–4 (`Theorem 3`, `Corollary 4`, `Theorem 5`, `Corollaries 6–8`,
and repaired `Theorem 12`). Determinization, `Theorem 9`, `Theorem 15`, and prefix tower bounds
continue in `PNP/HolubMT19PrefixAndInfinTowersTheorem.lean`.
-/

namespace PNP.HolubMT19

open PNP.RS59FiniteAutomataCore

/-! ## Section 0: Pure-`Nat` Helpers, Repetition, and Shared Elimination Lemmas -/

/-- Sum of a list of natural numbers. -/
def natSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + natSum xs

/-- Product of a list of natural numbers. -/
def natProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * natProd xs

/-- `natProd` distributes over list append. -/
theorem natProd_append (xs ys : List ℕ) : natProd (xs ++ ys) = natProd xs * natProd ys := by
  induction xs with | nil => simp [natProd] | cons x xs ih => simp [natProd, ih, Nat.mul_assoc]

/-- `natProd` of a mapped `+1` list is positive. -/
theorem natProd_succ_pos (xs : List ℕ) : 1 ≤ natProd (xs.map (· + 1)) := by
  induction xs with
  | nil => simp [natProd]
  | cons x xs ih => simp only [List.map_cons, natProd]; exact Nat.mul_pos (Nat.succ_pos x) ih

/-- Lower bound on `natProd (xs.map (· + 1))` from a pointwise bound `c ≤ x`. -/
theorem pow_le_natProd_succ {xs : List ℕ} {c : ℕ} (hc : ∀ x ∈ xs, c ≤ x) :
    (c + 1) ^ xs.length ≤ natProd (xs.map (· + 1)) := by
  induction xs with
  | nil => simp [natProd]
  | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, natProd, Nat.pow_succ']
      exact Nat.mul_le_mul (Nat.succ_le_succ (hc x List.mem_cons_self))
        (ih fun y hy => hc y (List.mem_cons_of_mem _ hy))

/-- Lower bound on `natProd xs` from a pointwise bound `c ≤ x`. -/
theorem pow_le_natProd {xs : List ℕ} {c : ℕ} (hc : ∀ x ∈ xs, c ≤ x) : c ^ xs.length ≤ natProd xs := by
  induction xs with
  | nil => simp [natProd]
  | cons x xs ih =>
      simp only [List.length_cons, natProd, Nat.pow_succ']
      exact Nat.mul_le_mul (hc x List.mem_cons_self) (ih fun y hy => hc y (List.mem_cons_of_mem _ hy))

/-- Prefix take step `xs.take (k + 1) = xs.take k ++ [xs[k]]` for `k < xs.length`. -/
theorem take_add_one_eq {α : Type*} {xs : List α} {k : ℕ} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k =>
          rw [List.take_succ_cons, List.take_succ_cons, List.getElem_cons_succ,
            ih (Nat.lt_of_succ_lt_succ hk), List.cons_append]

/-- Concatenates `n` copies of word `w`. -/
def repWord {α : Type*} : ℕ → List α → List α
  | 0, _ => []
  | n + 1, w => w ++ repWord n w

/-- Length of `repWord n w`. -/
@[simp] theorem repWord_length {α : Type*} (n : ℕ) (w : List α) : (repWord n w).length = n * w.length := by
  induction n with | zero => simp [repWord] | succ n ih => simp [repWord, ih, Nat.succ_mul, Nat.add_comm]

/-- Appending one more copy on the right equals `repWord (n + 1) w`. -/
theorem repWord_succ_right {α : Type*} (n : ℕ) (w : List α) : repWord n w ++ w = repWord (n + 1) w := by
  induction n with | zero => simp [repWord] | succ n ih => simp only [repWord, List.append_assoc, ih]

/-- Splitting `repWord (a + b) w` as `repWord a w ++ repWord b w`. -/
theorem repWord_add {α : Type*} (a b : ℕ) (w : List α) : repWord (a + b) w = repWord a w ++ repWord b w := by
  induction a with | zero => simp [repWord] | succ a ih => simp [repWord, Nat.succ_add, ih, List.append_assoc]

/-- Decomposition of a sublist of `u ++ v` into matching sublists of `u` and `v`. -/
theorem sublist_append_split {α : Type*} {u v w : List α} (h : u ++ v <+ w) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ u <+ w₁ ∧ v <+ w₂ := by
  induction u generalizing w with
  | nil => exact ⟨[], w, rfl, List.Sublist.refl [], h⟩
  | cons a u ih =>
      induction w with
      | nil => cases h
      | cons b w ihw =>
          cases h with
          | cons _ hsub => obtain ⟨w₁, w₂, rfl, hu, hv⟩ := ihw hsub; exact ⟨_ :: w₁, w₂, rfl, .cons _ hu, hv⟩
          | cons_cons _ hsub =>
              obtain ⟨w₁, w₂, rfl, hu, hv⟩ := ih hsub; exact ⟨_ :: w₁, w₂, rfl, .cons_cons _ hu, hv⟩

/-- Prefix membership characterization of `List.count` upper bound. -/
theorem count_le_append_left {α : Type*} [DecidableEq α] {w₁ w₂ p s : List α}
    (h : w₁ ++ w₂ = p ++ s) (hlen : w₁.length ≤ p.length) (x : α) : w₁.count x ≤ p.count x := by
  have hp : p = w₁ ++ p.drop w₁.length := by
    have htake : p.take w₁.length = w₁ := by
      have h1 := congrArg (List.take w₁.length) h
      rw [List.take_left, List.take_append_of_le_length hlen] at h1; exact h1.symm
    conv_lhs => rw [← List.take_append_drop w₁.length p, htake]
  rw [hp, List.count_append]; exact Nat.le_add_right _ _

/-- If `w₁ ++ w₂ = p ++ x :: s` and `p.length < w₁.length`, then `w₂ <+ s`. -/
theorem suffix_sublist_of_split_gt {α : Type*} {w₁ w₂ p s : List α} {x : α}
    (h : w₁ ++ w₂ = p ++ x :: s) (hlt : p.length < w₁.length) : w₂ <+ s := by
  have hd := congrArg (List.drop w₁.length) h
  rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_lt hlt), List.nil_append] at hd
  rw [hd]; cases hd1 : w₁.length - p.length with
  | zero => omega
  | succ k => simp [List.drop_succ_cons]; exact List.drop_sublist _ _

/-- Suffix monotonicity across last occurrence when `x`-counts match and are positive. -/
theorem sublist_after_last_eq {α : Type*} [DecidableEq α] {x : α} {p₀ s₀ p₁ s₁ : List α}
    (hsub : p₀ ++ x :: s₀ <+ p₁ ++ x :: s₁) (hc₀ : s₀.count x = 0) (hc₁ : s₁.count x = 0)
    (heq : (p₀ ++ x :: s₀).count x = (p₁ ++ x :: s₁).count x) : s₀ <+ s₁ := by
  have hsub' : (p₀ ++ [x]) ++ s₀ <+ p₁ ++ x :: s₁ := by
    rw [List.append_assoc, List.singleton_append]; exact hsub
  obtain ⟨w₁, w₂, hsplit, hw1, hw2⟩ := sublist_append_split hsub'
  have hc_le := hw1.count_le x
  have hcs : (p₀ ++ [x]).count x = p₀.count x + 1 := by simp
  rw [hcs] at hc_le
  simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte, hc₀, hc₁] at heq
  have hlt : p₁.length < w₁.length := by
    by_contra hle; have := count_le_append_left hsplit.symm (Nat.le_of_not_lt hle) x; omega
  exact hw2.trans (suffix_sublist_of_split_gt hsplit.symm hlt)

/-- Decomposition of a word containing `x` at its last occurrence. -/
theorem exists_last_occ_decomp {α : Type*} [DecidableEq α] {x : α} {w : List α}
    (hx : 0 < w.count x) : ∃ p s : List α, w = p ++ x :: s ∧ s.count x = 0 := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
      by_cases hw : 0 < w.count x
      · obtain ⟨p, s, rfl, hcs⟩ := ih hw; exact ⟨a :: p, s, rfl, hcs⟩
      · have hw0 : w.count x = 0 := Nat.eq_zero_of_not_pos hw
        have hax : a = x := by
          by_contra hne; simp only [List.count_cons, beq_iff_eq, hne, ↓reduceIte, hw0] at hx; omega
        subst hax; exact ⟨[], w, rfl, hw0⟩

/-- Appending along a valid `RS59NFA` walk yields `reaches`. -/
theorem nfa_reaches_append {Q α : Type} (N : RS59NFA Q α) {q q' : Q} {u v : List α} :
    N.reaches q (u ++ v) q' ↔ ∃ qm, N.reaches q u qm ∧ N.reaches qm v q' := by
  induction u generalizing q with
  | nil =>
      simp only [List.nil_append, RS59NFA.reaches_nil]
      exact ⟨fun h => ⟨q, rfl, h⟩, fun ⟨qm, hqm, hr⟩ => hqm ▸ hr⟩
  | cons a u ih =>
      simp only [List.cons_append, RS59NFA.reaches_cons]
      exact ⟨fun ⟨q₁, hst, hr⟩ => let ⟨qm, hru, hrv⟩ := (ih (q := q₁)).mp hr; ⟨qm, ⟨q₁, hst, hru⟩, hrv⟩,
        fun ⟨qm, ⟨q₁, hst, hru⟩, hrv⟩ => ⟨q₁, hst, (ih (q := q₁)).mpr ⟨qm, hru, hrv⟩⟩⟩

/-- Dropping a prefix ending in `sym` preserves `N.accepts` whenever every `sym`-step lands in `N.start`. -/
theorem nfa_suffix_after_start_step {Q α : Type} (N : RS59NFA Q α) (sym : α)
    (hstep : ∀ q₁ q₂, N.step q₁ sym q₂ = true → N.start q₂ = true)
    {p s : List α} (hacc : N.accepts (p ++ sym :: s)) : N.accepts s := by
  obtain ⟨q₀, qf, _, hr, ha⟩ := hacc
  obtain ⟨q₁, _, hr2⟩ := (nfa_reaches_append N).mp hr
  rw [RS59NFA.reaches_cons] at hr2; rcases hr2 with ⟨q₂, hst, hrs⟩
  exact ⟨q₂, qf, hstep q₁ q₂ hst, hrs, ha⟩

/-- Bounded monotone function `ℕ → ℕ` is eventually constant. -/
theorem monotone_bounded_eventually_const {f : ℕ → ℕ} {M : ℕ}
    (hmono : ∀ t, f t ≤ f (t + 1)) (hbd : ∀ t, f t ≤ M) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → f t = f t₀ := by
  have hle_all : ∀ a b, a ≤ b → f a ≤ f b := fun a b hab => by
    induction hab with | refl => exact le_refl _ | step _ ih => exact le_trans ih (hmono _)
  by_contra hno; push Not at hno
  have hstrict : ∀ k : ℕ, ∃ t : ℕ, k ≤ f t := fun k => by
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
        obtain ⟨t₁, _⟩ := ih; obtain ⟨t₂, ht2le, ht2ne⟩ := hno t₁
        have hlt := Nat.lt_of_le_of_ne (hle_all t₁ t₂ ht2le) (Ne.symm ht2ne); exact ⟨t₂, by omega⟩
  obtain ⟨t, ht⟩ := hstrict (M + 1); have := hbd t; omega

/-- Every `Bool`-valued sequence on `ℕ` admits a strictly monotone subsequence on which it is constant. -/
theorem nat_bool_inf_subseq (p : ℕ → Bool) :
    ∃ (c : Bool) (g : ℕ → ℕ), (∀ k, g k < g (k + 1)) ∧ (∀ k, p (g k) = c) := by
  by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, p n = true
  · classical
    let g : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0)) fun _ prev => Classical.choose (hinf (prev + 1))
    refine ⟨true, g, fun k => (Classical.choose_spec (hinf (g k + 1))).1, fun k => ?_⟩
    cases k with
    | zero => exact (Classical.choose_spec (hinf 0)).2
    | succ k => exact (Classical.choose_spec (hinf (g k + 1))).2
  · push Not at hinf; obtain ⟨N, hN⟩ := hinf
    exact ⟨false, fun k => N + k, fun k => Nat.add_lt_add_left (Nat.lt_succ_self k) N,
      fun k => Bool.eq_false_iff.mpr (hN (N + k) (Nat.le_add_right N k))⟩

/-- Index-to-membership parity helper for any infinite tower starting at `K (w 0) ∨ L (w 0)`. -/
theorem tower_even_or_odd_from {α : Type*} {K L : List α → Prop} {w : ℕ → List α}
    (h0 : K (w 0) ∨ L (w 0))
    (ht : ∀ i, w i <+ w (i + 1) ∧ (K (w i) → L (w (i + 1))) ∧ (L (w i) → K (w (i + 1)))) :
    ∀ t : ℕ, (K (w t) ∧ L (w (t + 1))) ∨ (L (w t) ∧ K (w (t + 1))) := by
  intro t; induction t with
  | zero => exact h0.elim (fun h => Or.inl ⟨h, (ht 0).2.1 h⟩) (fun h => Or.inr ⟨h, (ht 0).2.2 h⟩)
  | succ t ih =>
      rcases ih with ⟨_, hl⟩ | ⟨_, hk⟩
      · exact Or.inr ⟨hl, (ht _).2.2 hl⟩
      · exact Or.inl ⟨hk, (ht _).2.1 hk⟩

/-- Generic letter-elimination lemma for infinite subsequence towers over disjoint `K, L`. -/
theorem tower_elim_sym {α : Type*} [DecidableEq α] {K L : List α → Prop}
    (hdisj : ∀ u, ¬(K u ∧ L u)) {P Q : List α → Prop} (sym : α) (M : ℕ)
    (hbound : ∀ w, P w → K w → w.count sym ≤ M)
    (hzero : ∀ w, P w → w.count sym = 0 → Q w)
    (hdropK : ∀ p s, P (p ++ sym :: s) → K (p ++ sym :: s) → K s)
    (hdropL : ∀ p s, P (p ++ sym :: s) → L (p ++ sym :: s) → L s)
    (hdropQ : ∀ p s, P (p ++ sym :: s) → s.count sym = 0 → Q s)
    {w : ℕ → List α} (h0 : K (w 0) ∨ L (w 0))
    (ht : ∀ i, w i <+ w (i + 1) ∧ (K (w i) → L (w (i + 1))) ∧ (L (w i) → K (w (i + 1))))
    (hp : ∀ i, P (w i)) :
    ∃ u : ℕ → List α, (K (u 0) ∨ L (u 0)) ∧
      (∀ i, u i <+ u (i + 1) ∧ (K (u i) → L (u (i + 1))) ∧ (L (u i) → K (u (i + 1)))) ∧
      (∀ i, Q (u i)) := by
  classical
  have hbd : ∀ i, (w i).count sym ≤ M := fun i =>
    (tower_even_or_odd_from h0 ht i).elim (fun ⟨hK, _⟩ => hbound _ (hp i) hK)
      (fun ⟨_, hK⟩ => le_trans ((ht i).1.count_le sym) (hbound _ (hp (i + 1)) hK))
  obtain ⟨T₀, hT₀⟩ := monotone_bounded_eventually_const (fun t => (ht t).1.count_le sym) hbd
  by_cases hc0 : (w T₀).count sym = 0
  · refine ⟨fun i => w (T₀ + i), ?_, fun i => ht (T₀ + i), fun i =>
      hzero _ (hp (T₀ + i)) (by rw [hT₀ (T₀ + i) (by omega)]; exact hc0)⟩
    rcases tower_even_or_odd_from h0 ht T₀ with ⟨hK, _⟩ | ⟨hL, _⟩ <;> [exact Or.inl hK; exact Or.inr hL]
  · have hpos : ∀ i, 0 < (w (T₀ + i)).count sym := fun i => by
      rw [hT₀ (T₀ + i) (by omega)]; exact Nat.pos_of_ne_zero hc0
    let dec : ℕ → List α × List α := fun i =>
      (Classical.choose (exists_last_occ_decomp (hpos i)),
       Classical.choose (Classical.choose_spec (exists_last_occ_decomp (hpos i))))
    have hdec : ∀ i, w (T₀ + i) = (dec i).1 ++ sym :: (dec i).2 ∧ (dec i).2.count sym = 0 :=
      fun i => Classical.choose_spec (Classical.choose_spec (exists_last_occ_decomp (hpos i)))
    refine ⟨fun i => (dec i).2, ?_, fun i => ⟨?_, fun hK => ?_, fun hL => ?_⟩,
      fun i => hdropQ _ _ ((hdec i).1 ▸ hp (T₀ + i)) (hdec i).2⟩
    · rcases tower_even_or_odd_from h0 ht T₀ with ⟨hK, _⟩ | ⟨hL, _⟩
      · exact Or.inl (hdropK _ _ ((hdec 0).1 ▸ hp T₀) ((hdec 0).1 ▸ hK))
      · exact Or.inr (hdropL _ _ ((hdec 0).1 ▸ hp T₀) ((hdec 0).1 ▸ hL))
    · exact sublist_after_last_eq (p₀ := (dec i).1) (p₁ := (dec (i + 1)).1)
        (by rw [← (hdec i).1, ← (hdec (i + 1)).1]; exact (ht (T₀ + i)).1) (hdec i).2 (hdec (i + 1)).2
        (by rw [← (hdec i).1, ← (hdec (i + 1)).1, hT₀ (T₀ + i) (by omega), hT₀ (T₀ + (i + 1)) (by omega)])
    · rcases tower_even_or_odd_from h0 ht (T₀ + i) with ⟨_, hL⟩ | ⟨hL, _⟩
      · exact hdropL _ _ ((hdec (i + 1)).1 ▸ hp _) ((hdec (i + 1)).1 ▸ hL)
      · exact absurd ⟨hK, hdropL _ _ ((hdec i).1 ▸ hp _) ((hdec i).1 ▸ hL)⟩ (hdisj _)
    · rcases tower_even_or_odd_from h0 ht (T₀ + i) with ⟨hK, _⟩ | ⟨_, hK⟩
      · exact absurd ⟨hdropK _ _ ((hdec i).1 ▸ hp _) ((hdec i).1 ▸ hK), hL⟩ (hdisj _)
      · exact hdropK _ _ ((hdec (i + 1)).1 ▸ hp _) ((hdec (i + 1)).1 ▸ hK)

/-- Builds a `HasInfSubseqTower` from even/odd mapped sequences over disjoint languages `K', L'`. -/
theorem inf_subseq_tower_extract {α : Type*} {K' L' : List α → Prop}
    (hdisj : ∀ u, ¬(K' u ∧ L' u)) (hmap : ℕ → List α)
    (heven : ∀ k, K' (hmap (2 * k)) ∧ hmap (2 * k) <+ hmap (2 * k + 1))
    (hodd : ∀ k, L' (hmap (2 * k + 1)) ∧ hmap (2 * k + 1) <+ hmap (2 * (k + 1))) :
    HasInfSubseqTower K' L' := by
  refine ⟨hmap, Or.inl (heven 0).1, fun i => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i with he | ho
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
    exact ⟨(heven k).2, fun _ => (hodd k).1, fun hL => absurd ⟨(heven k).1, hL⟩ (hdisj _)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact ⟨(hodd k).2, fun hK => absurd ⟨hK, (hodd k).1⟩ (hdisj _), fun _ => (heven (k + 1)).1⟩

/-- If an infinite subsequence tower exists in disjoint `K, L`, then `i ≤ (w i).length` for all `i`. -/
theorem inf_tower_strict_len {α : Type*} {K L : List α → Prop} (hdisj : ∀ u, ¬(K u ∧ L u))
    {w : ℕ → List α} (h0 : K (w 0) ∨ L (w 0))
    (ht : ∀ i, w i <+ w (i + 1) ∧ (K (w i) → L (w (i + 1))) ∧ (L (w i) → K (w (i + 1)))) :
    (∀ i, (w i).length < (w (i + 1)).length) ∧ (∀ i, i ≤ (w i).length) := by
  have hmem : ∀ i, K (w i) ∨ L (w i) := fun i => by
    induction i with
    | zero => exact h0
    | succ i ih => exact ih.elim (fun h => Or.inr ((ht i).2.1 h)) (fun h => Or.inl ((ht i).2.2 h))
  have hlt : ∀ i, (w i).length < (w (i + 1)).length := fun i => by
    have hsub := (ht i).1
    have hne : w i ≠ w (i + 1) := fun heq =>
      (hmem i).elim (fun hk => hdisj _ ⟨hk, heq ▸ (ht i).2.1 hk⟩)
        (fun hl => hdisj _ ⟨heq ▸ (ht i).2.2 hl, hl⟩)
    exact (Nat.lt_or_eq_of_le hsub.length_le).elim id fun heq => absurd (hsub.eq_of_length heq) hne
  refine ⟨hlt, fun i => ?_⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (hlt i)

/-- Strict length growth along finite `IsSubseqTower` between disjoint languages. -/
theorem finite_tower_strict_len {α : Type*} {K L : List α → Prop} (hdisj : ∀ u, ¬(K u ∧ L u))
    {ws : List (List α)} (ht : IsSubseqTower K L ws) :
    ∀ (i : ℕ) (hi : i < ws.length), i ≤ ws[i].length := by
  have hmem : ∀ (i : ℕ) (hi : i < ws.length), K ws[i] ∨ L ws[i] := by
    intro i; induction i with
    | zero =>
        intro hi
        simpa [List.head_eq_getElem_zero] using ht.1 (List.ne_nil_of_length_pos hi)
    | succ i ih =>
        intro hi
        exact (ih (by omega)).elim (fun h => Or.inr (ht.2 i hi |>.2.1 h))
          (fun h => Or.inl (ht.2 i hi |>.2.2 h))
  intro i; induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
      intro hi; have hprev := ih (by omega); have hstep := ht.2 i hi
      have hne : ws[i] ≠ ws[i + 1] := fun heq =>
        (hmem i (by omega)).elim (fun hk => hdisj _ ⟨hk, heq ▸ hstep.2.1 hk⟩)
          (fun hl => hdisj _ ⟨heq ▸ hstep.2.2 hl, hl⟩)
      have hlt : ws[i].length < ws[i + 1].length :=
        (Nat.lt_or_eq_of_le hstep.1.length_le).elim id fun heq => absurd (hstep.1.eq_of_length heq) hne
      omega

/-- Equivalence decomposing `(i : Fin (d :: ds).length) × Fin (d :: ds)[i]` for counting states. -/
def sigmaConsEquiv (d : ℕ) (ds : List ℕ) :
    ((i : Fin (d :: ds).length) × Fin (d :: ds)[i]) ≃
      Fin d ⊕ ((i : Fin ds.length) × Fin ds[i]) where
  toFun p := match p with
    | ⟨⟨0, _⟩, j⟩ => Sum.inl j
    | ⟨⟨i + 1, hi⟩, j⟩ => Sum.inr ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, j⟩
  invFun s := match s with
    | Sum.inl j => ⟨⟨0, Nat.succ_pos _⟩, j⟩
    | Sum.inr ⟨i, j⟩ => ⟨⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩, j⟩
  left_inv p := by rcases p with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
  right_inv s := by rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Cardinality of `(i : Fin ds.length) × Fin ds[i]` equals `natSum ds`. -/
theorem card_sigma_fin (ds : List ℕ) : Fintype.card ((i : Fin ds.length) × Fin ds[i]) = natSum ds := by
  induction ds with
  | nil => simp [natSum]
  | cons d ds ih => rw [Fintype.card_congr (sigmaConsEquiv d ds), Fintype.card_sum, Fintype.card_fin, ih, natSum]

/-- Generic occurrence bound along an `RS59NFA` walk via an integral state potential `rank`. -/
theorem nfa_count_le_of_rank {Q α : Type} [DecidableEq α] (N : RS59NFA Q α)
    (sym : α) (P : α → Prop) (hgood : Q → Prop) (rank : Q → ℕ)
    (hback : ∀ q q' a, P a → hgood q' → N.step q a q' = true →
      hgood q ∧ (a ≠ sym → rank q' ≤ rank q) ∧ (a = sym → rank q' + 1 ≤ rank q))
    {q q' : Q} {w : List α} (hw : ∀ a ∈ w, P a) (hq' : hgood q') (hr : N.reaches q w q') :
    hgood q ∧ w.count sym + rank q' ≤ rank q := by
  induction w generalizing q with
  | nil => rw [RS59NFA.reaches_nil] at hr; subst hr; exact ⟨hq', by simp⟩
  | cons a w ih =>
      rw [RS59NFA.reaches_cons] at hr; rcases hr with ⟨q₁, hst, hr1⟩
      obtain ⟨hq1, hcnt⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hr1
      obtain ⟨hq, hne, heq⟩ := hback q q₁ a (hw a List.mem_cons_self) hq1 hst
      refine ⟨hq, ?_⟩
      by_cases ha : a = sym
      · subst ha; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; have := heq rfl; omega
      · simp only [List.count_cons, beq_iff_eq, ha, ↓reduceIte]; have := hne ha; omega

/-! ## Section 1: Binary Lower Bound (Theorem 3 & Corollary 4) -/

/-- Binary alphabet `{a, b}` used in Theorem 3 and Corollary 4. -/
inductive BinSym : Type | a | b deriving DecidableEq, Repr

instance : Fintype BinSym where elems := {.a, .b}; complete x := by cases x <;> simp

/-- Cardinality of `BinSym` is `2`. -/
@[simp] theorem card_binSym : Fintype.card BinSym = 2 := rfl

/-- Helper counting trailing `BinSym.b`s on a reversed word. -/
def trailingBRev : List BinSym → ℕ | [] => 0 | .a :: _ => 0 | .b :: xs => trailingBRev xs + 1

/-- Length of the longest suffix of `BinSym.b` symbols at the end of a `List BinSym`. -/
def trailingB (w : List BinSym) : ℕ := trailingBRev w.reverse

/-- The empty word has `0` trailing `BinSym.b` symbols. -/
@[simp] theorem trailingB_nil : trailingB [] = 0 := rfl
/-- Appending `BinSym.a` resets the trailing `BinSym.b` count to `0`. -/
@[simp] theorem trailingB_append_a (w : List BinSym) : trailingB (w ++ [BinSym.a]) = 0 := by
  simp [trailingB, trailingBRev]
/-- Appending `BinSym.b` increments the trailing `BinSym.b` count by `1`. -/
@[simp] theorem trailingB_append_b (w : List BinSym) : trailingB (w ++ [BinSym.b]) = trailingB w + 1 := by
  simp [trailingB, trailingBRev]

/-- Nondeterministic binary automaton `A_d` of Theorem 3 (`d + 1` states over `BinSym`). -/
def binaryThm3NFA (d : ℕ) : RS59NFA (Option (Fin d)) BinSym where
  start := fun q => q.isSome
  accept := fun q => match q with | some j => decide (j.1 = 0) | none => false
  step := fun q s q' =>
    match q, s, q' with
    | some i, .a, some j => decide (j.1 + 1 = i.1)
    | some i, .b, some j => decide (0 < i.1 ∧ j = i)
    | some i, .b, none => decide (i.1 = 0)
    | none, .b, some j => decide (j.1 = 0)
    | _, _, _ => false

/-- Deterministic binary `PartialDFA` `B_e` of Theorem 3 (`e + 1` states over `BinSym`). -/
def binaryThm3DFA (e : ℕ) : PartialDFA (Fin (e + 1)) BinSym where
  start := ⟨0, Nat.succ_pos e⟩
  step := fun q s =>
    match s with
    | .b => if h : q.1 < e then some ⟨q.1 + 1, by omega⟩ else none
    | .a => if q.1 = e then some ⟨0, Nat.succ_pos e⟩ else none
  accept := fun q => decide (q.1 % 2 = 1)

private theorem binaryThm3NFA_reaches_inv {d : ℕ} {i : Fin d} {w : List BinSym}
    {q' : Option (Fin d)} (hr : (binaryThm3NFA d).reaches (some i) w q') :
    match q' with
    | some j => j.1 + w.count .a ≤ i.1 ∧ (j.1 = 0 → trailingB w % 2 = 0)
    | none => w.count .a ≤ i.1 ∧ trailingB w % 2 = 1 := by
  induction w using List.reverseRecOn generalizing q' with
  | nil => rw [RS59NFA.reaches_nil] at hr; subst hr; exact ⟨by simp, fun _ => rfl⟩
  | append_singleton u sym ih =>
      obtain ⟨qm, hru, hstep⟩ := (nfa_reaches_append (binaryThm3NFA d)).mp hr
      rw [RS59NFA.reaches_cons] at hstep; rcases hstep with ⟨q1, hst, hnil⟩
      rw [RS59NFA.reaches_nil] at hnil; obtain rfl : q1 = q' := hnil; have hqm := ih hru
      cases sym with
      | a => cases qm with | none => simp [binaryThm3NFA] at hst | some m => cases q1 with
          | none => simp [binaryThm3NFA] at hst
          | some j =>
              have heq : j.1 + 1 = m.1 := by simpa [binaryThm3NFA] using hst
              simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
                List.count_nil, trailingB_append_a]
              exact ⟨by omega, fun _ => by simp⟩
      | b =>
          have hcb : (u ++ [BinSym.b]).count BinSym.a = u.count BinSym.a := by simp
          rw [hcb]; cases qm with
          | none => cases q1 with
            | none => simp [binaryThm3NFA] at hst
            | some j => have hj0 : j.1 = 0 := by simpa [binaryThm3NFA] using hst
                        exact ⟨by omega, fun _ => by simp only [trailingB_append_b]; have := hqm.2; omega⟩
          | some m => cases q1 with
            | none => have hm0 : m.1 = 0 := by simpa [binaryThm3NFA] using hst
                      exact ⟨by omega, by simp only [trailingB_append_b]; have := hqm.2 hm0; omega⟩
            | some j => rcases (by simpa [binaryThm3NFA] using hst : 0 < m.1 ∧ j = m) with ⟨hmpos, rfl⟩
                        exact ⟨hqm.1, fun hj0 => absurd hj0 (by omega)⟩

private theorem binaryThm3NFA_reaches_from_count {d : ℕ} (hd : 1 ≤ d) :
    ∀ (w : List BinSym) (c : ℕ) (hcd : c < d), w.count .a ≤ c →
      ∃ q' : Option (Fin d), (binaryThm3NFA d).reaches (some ⟨c, hcd⟩) w q' ∧
        match q' with
        | some j => j.1 + w.count .a = c ∧ (j.1 = 0 → trailingB w % 2 = 0)
        | none => w.count .a = c ∧ trailingB w % 2 = 1 := by
  intro w; induction w using List.reverseRecOn with
  | nil => intro c hcd _; refine ⟨some ⟨c, hcd⟩, (RS59NFA.reaches_nil _ _ _).mpr rfl, by simp⟩
  | append_singleton u sym ih =>
      intro c hcd hc; obtain ⟨qm, hru, hqm⟩ := ih c hcd (le_trans (by simp [List.count_append]) hc)
      cases sym with
      | a =>
          have hc1 : u.count .a + 1 ≤ c := by simpa using hc
          obtain ⟨m, rfl, hm_pos, hm_eq⟩ : ∃ m : Fin d, qm = some m ∧ 0 < m.1 ∧ m.1 + u.count .a = c := by
            cases qm with | none => omega | some m => exact ⟨m, rfl, by omega, hqm.1⟩
          refine ⟨some ⟨m.1 - 1, by omega⟩, (nfa_reaches_append (binaryThm3NFA d)).mpr ⟨some m, hru, ?_⟩, ?_⟩
          · rw [RS59NFA.reaches_cons]
            exact ⟨some ⟨m.1 - 1, by omega⟩, (by simp [binaryThm3NFA]; omega), (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
          · simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
              List.count_nil, trailingB_append_a]; exact ⟨by omega, fun _ => by simp⟩
      | b =>
          have hcb : (u ++ [BinSym.b]).count BinSym.a = u.count BinSym.a := by simp
          cases qm with
          | none =>
              refine ⟨some ⟨0, hd⟩, (nfa_reaches_append (binaryThm3NFA d)).mpr ⟨none, hru, ?_⟩, ?_⟩
              · rw [RS59NFA.reaches_cons]
                exact ⟨some ⟨0, hd⟩, by simp [binaryThm3NFA], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
              · rw [hcb, trailingB_append_b]; exact ⟨by simp [hqm.1], fun _ => by have := hqm.2; omega⟩
          | some m =>
              by_cases hm0 : m.1 = 0
              · refine ⟨none, (nfa_reaches_append (binaryThm3NFA d)).mpr ⟨some m, hru, ?_⟩, ?_⟩
                · rw [RS59NFA.reaches_cons]
                  exact ⟨none, by simp [binaryThm3NFA, hm0], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
                · rw [hcb, trailingB_append_b]; exact ⟨by omega, by have := hqm.2 hm0; omega⟩
              · refine ⟨some m, (nfa_reaches_append (binaryThm3NFA d)).mpr ⟨some m, hru, ?_⟩, ?_⟩
                · rw [RS59NFA.reaches_cons]
                  exact ⟨some m, by simp [binaryThm3NFA, Nat.pos_of_ne_zero hm0], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
                · rw [hcb, trailingB_append_b]; exact ⟨hqm.1, fun h => absurd h hm0⟩

/-- Exact characterization of the language accepted by `binaryThm3NFA d` (`1 ≤ d`). -/
theorem binaryThm3NFA_accepts_iff {d : ℕ} (hd : 1 ≤ d) (w : List BinSym) :
    (binaryThm3NFA d).accepts w ↔ w.count .a ≤ d - 1 ∧ trailingB w % 2 = 0 := by
  constructor
  · rintro ⟨q₀, q₁, hs, hr, ha⟩; cases q₀ with
    | none => simp [binaryThm3NFA] at hs
    | some i =>
        have hinv := binaryThm3NFA_reaches_inv hr
        cases q₁ with
        | none => simp [binaryThm3NFA] at ha
        | some j => have hj0 : j.1 = 0 := by simpa [binaryThm3NFA] using ha
                    exact ⟨by omega, hinv.2 hj0⟩
  · rintro ⟨hc, hev⟩
    obtain ⟨q', hr, hq'⟩ := binaryThm3NFA_reaches_from_count hd w (w.count .a) (by omega) (le_refl _)
    cases q' with
    | none => omega
    | some j =>
        exact ⟨some ⟨w.count .a, by omega⟩, some j, rfl, hr, by simpa [binaryThm3NFA] using (by omega : j.1 = 0)⟩

private theorem binaryThm3DFA_eval_inv (e : ℕ) (w : List BinSym) (q : Fin (e + 1))
    (hev : (binaryThm3DFA e).eval? w = some q) :
    w.length = w.count .a * (e + 1) + q.1 ∧ trailingB w % 2 = q.1 % 2 := by
  induction w using List.reverseRecOn generalizing q with
  | nil => simp only [PartialDFA.eval?, PartialDFA.evalFrom?_nil] at hev
           obtain ⟨rfl⟩ := Option.some.inj hev; simp [binaryThm3DFA]
  | append_singleton u sym ih =>
      simp only [PartialDFA.eval?, PartialDFA.evalFrom?_append] at hev
      cases hu : (binaryThm3DFA e).evalFrom? (some (binaryThm3DFA e).start) u with
      | none => rw [hu, PartialDFA.evalFrom?_none] at hev; cases hev
      | some qm =>
          have ih_m := ih qm hu; rw [hu, PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil] at hev
          cases sym with
          | b => dsimp only [binaryThm3DFA] at hev; split_ifs at hev with hlt
                 obtain ⟨rfl⟩ := Option.some.inj hev
                 simp only [List.length_append, List.length_singleton, List.count_append, List.count_cons,
                   beq_iff_eq, reduceCtorEq, ↓reduceIte, List.count_nil, Nat.add_zero, trailingB_append_b]; omega
          | a => dsimp only [binaryThm3DFA] at hev; split_ifs at hev with heq
                 obtain ⟨rfl⟩ := Option.some.inj hev
                 simp only [List.length_append, List.length_singleton, List.count_append, List.count_cons,
                   beq_self_eq_true, ↓reduceIte, List.count_nil, trailingB_append_a]
                 exact ⟨by rw [Nat.succ_mul]; omega, by simp⟩

/-- Any word accepted by `binaryThm3DFA e` has odd `trailingB` and length `< (w.count .a + 1) * (e + 1)`. -/
theorem binaryThm3DFA_accepts_props {e : ℕ} (w : List BinSym) (hacc : (binaryThm3DFA e).accepts w) :
    trailingB w % 2 = 1 ∧ w.length < (w.count .a + 1) * (e + 1) := by
  obtain ⟨q, hev, ha⟩ := hacc; have hinv := binaryThm3DFA_eval_inv e w q hev
  exact ⟨hinv.2.trans (by simpa [binaryThm3DFA] using ha), by rw [Nat.succ_mul]; omega⟩

/-- Evaluating `repWord j [BinSym.b]` from start in `binaryThm3DFA e` (`j ≤ e`) reaches `⟨j, _⟩`. -/
theorem binaryThm3DFA_eval_repB {e j : ℕ} (hj : j ≤ e) :
    (binaryThm3DFA e).evalFrom? (some ⟨0, Nat.succ_pos e⟩) (repWord j [BinSym.b]) =
      some ⟨j, Nat.lt_succ_of_le hj⟩ := by
  induction j with
  | zero => simp [repWord]
  | succ j ih =>
      rw [← repWord_succ_right, PartialDFA.evalFrom?_append, ih (Nat.le_of_succ_le hj)]
      simp only [PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil, binaryThm3DFA]
      split_ifs with hlt <;> [rfl; omega]

/-- Language evaluation of `binaryThm3DFA e` along `(b^e ++ [a])` loops. -/
theorem binaryThm3DFA_eval_block {e : ℕ} :
    (binaryThm3DFA e).evalFrom? (some ⟨0, Nat.succ_pos e⟩) (repWord e [BinSym.b] ++ [BinSym.a]) =
      some ⟨0, Nat.succ_pos e⟩ := by
  rw [PartialDFA.evalFrom?_append, binaryThm3DFA_eval_repB (le_refl e),
    PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil]; simp [binaryThm3DFA]

/-- Base word `(b^e a)^{d-1} b^{e+1}` whose prefixes form the core of Theorem 3's tower. -/
def thm3BaseWord (d e : ℕ) : List BinSym :=
  repWord (d - 1) (repWord e [BinSym.b] ++ [BinSym.a]) ++ repWord (e + 1) [BinSym.b]

/-- Exact length of `thm3BaseWord d e` for `1 ≤ d` is `d * (e + 1)`. -/
theorem thm3BaseWord_length {d : ℕ} (hd : 1 ≤ d) (e : ℕ) : (thm3BaseWord d e).length = d * (e + 1) := by
  rw [thm3BaseWord, List.length_append, repWord_length, List.length_append, repWord_length,
    repWord_length, List.length_singleton, List.length_singleton, Nat.mul_one, Nat.mul_one,
    ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]

/-- Explicit tower of height `d * (e + 1) + 2` for Theorem 3. -/
def thm3TowerWords (d e : ℕ) : List (List BinSym) :=
  (List.range (d * (e + 1) + 1)).map (fun i => (thm3BaseWord d e).take i) ++
    [repWord (d - 1) (repWord e [BinSym.b] ++ [BinSym.a]) ++ repWord e [BinSym.b] ++ [BinSym.a, BinSym.b]]

private theorem thm3_rep_eval {e : ℕ} (k : ℕ) :
    (binaryThm3DFA e).evalFrom? (some ⟨0, Nat.succ_pos e⟩)
      (repWord k (repWord e [BinSym.b] ++ [BinSym.a])) = some ⟨0, Nat.succ_pos e⟩ := by
  induction k with
  | zero => simp [repWord]
  | succ k ih => rw [repWord, PartialDFA.evalFrom?_append, binaryThm3DFA_eval_block, ih]

private theorem thm3BaseWord_take_split {d e i : ℕ} (hd : 1 ≤ d) (he : e % 2 = 1)
    (hi : i ≤ d * (e + 1)) :
    let u := (thm3BaseWord d e).take i
    u.count .a ≤ d - 1 ∧ trailingB u % 2 = i % 2 ∧ (i % 2 = 1 → (binaryThm3DFA e).accepts u) := by
  let blk := repWord e [BinSym.b] ++ [BinSym.a]
  have hblk_len : blk.length = e + 1 := by simp [blk]
  have hcount_b : ∀ k : ℕ, (repWord k [BinSym.b]).count .a = 0 := fun k => by
    induction k with
    | zero => simp [repWord]
    | succ k ihk => simp [repWord, ihk]
  have hcount_rep : ∀ k : ℕ, (repWord k blk).count .a = k := fun k => by
    induction k with
    | zero => simp [repWord]
    | succ k ihk => simp [repWord, ihk, blk, hcount_b]
  have htb_blk : ∀ k r : ℕ, trailingB (repWord k blk ++ repWord r [BinSym.b]) = r := fun k r => by
    induction r with
    | zero =>
        cases k with
        | zero => simp [repWord]
        | succ k =>
            rw [← repWord_succ_right]; dsimp only [blk, repWord]
            rw [List.append_nil, ← List.append_assoc, trailingB_append_a]
    | succ r ihr => rw [← repWord_succ_right, ← List.append_assoc, trailingB_append_b, ihr]
  have htake_repB : ∀ m t, t ≤ m → (repWord m [BinSym.b]).take t = repWord t [BinSym.b] := fun m => by
    induction m with
    | zero =>
        intro t ht
        cases t with
        | zero => simp [repWord]
        | succ _ => omega
    | succ m ihm =>
        intro t ht
        cases t with
        | zero => simp [repWord]
        | succ t => simp [repWord, ihm t (by omega)]
  have hrep_take : ∀ m j, j ≤ m * (e + 1) →
      ∃ k r, k ≤ m ∧ r ≤ e ∧ (repWord m blk).take j = repWord k blk ++ repWord r [BinSym.b] ∧
        j = k * (e + 1) + r ∧ (k = m → r = 0) := by
    intro m; induction m with
    | zero =>
        intro j hj
        cases j with
        | zero => exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, by simp [repWord], by simp, fun _ => rfl⟩
        | succ _ => omega
    | succ m ihm =>
        intro j hj; by_cases hj1 : j < e + 1
        · refine ⟨0, j, Nat.zero_le _, by omega, ?_, by simp, fun h => by omega⟩
          have h1 : repWord (m + 1) blk = blk ++ repWord m blk := rfl
          rw [h1, List.take_append_of_le_length (by rw [hblk_len]; omega),
            show blk = repWord e [BinSym.b] ++ [BinSym.a] from rfl,
            List.take_append_of_le_length (by simp; omega), htake_repB e j (by omega)]
          simp [repWord]
        · obtain ⟨k, r, hkm, hre, htk, hj_eq, hkm0⟩ := ihm (j - (e + 1)) (by rw [Nat.succ_mul] at hj; omega)
          refine ⟨k + 1, r, Nat.succ_le_succ hkm, hre, ?_, by rw [Nat.succ_mul]; omega, fun h => hkm0 (by omega)⟩
          have h1 : repWord (m + 1) blk = blk ++ repWord m blk := rfl
          rw [h1, List.take_append, hblk_len, List.take_of_length_le (by rw [hblk_len]; omega), htk]
          simp [repWord, List.append_assoc]
  have heven_blk : (e + 1) % 2 = 0 := by omega
  by_cases hi1 : i ≤ (d - 1) * (e + 1)
  · obtain ⟨k, r, hkm, hre, htk, hi_eq, hkm0⟩ := hrep_take (d - 1) i hi1
    have htake : (thm3BaseWord d e).take i = repWord k blk ++ repWord r [BinSym.b] := by
      rw [thm3BaseWord, List.take_append_of_le_length (by simp; exact hi1), htk]
    rw [htake]; refine ⟨?_, ?_, fun hodd => ?_⟩
    · simp only [List.count_append, hcount_rep, hcount_b, Nat.add_zero]
      by_cases hke : k = d - 1
      · have := hkm0 hke; omega
      · omega
    · rw [htb_blk, hi_eq, Nat.add_mod, Nat.mul_mod, heven_blk]; simp
    · have hr_odd : r % 2 = 1 := by rw [hi_eq, Nat.add_mod, Nat.mul_mod, heven_blk] at hodd; simpa using hodd
      refine ⟨⟨r, by omega⟩, ?_, by simpa [binaryThm3DFA] using hr_odd⟩
      rw [PartialDFA.eval?, show (binaryThm3DFA e).start = ⟨0, Nat.succ_pos e⟩ from rfl,
        PartialDFA.evalFrom?_append, thm3_rep_eval, binaryThm3DFA_eval_repB hre]
  · have hrem : i - (d - 1) * (e + 1) ≤ e + 1 := by rw [show d = (d - 1) + 1 by omega, Nat.succ_mul] at hi; omega
    set r := i - (d - 1) * (e + 1)
    have htake : (thm3BaseWord d e).take i = repWord (d - 1) blk ++ repWord r [BinSym.b] := by
      rw [thm3BaseWord, List.take_append, repWord_length, hblk_len, htake_repB (e + 1) r hrem,
        List.take_of_length_le (by simp; omega)]
    rw [htake]; refine ⟨by simp [hcount_rep, hcount_b], ?_, fun hodd => ?_⟩
    · rw [htb_blk, show i = (d - 1) * (e + 1) + r by omega, Nat.add_mod, Nat.mul_mod, heven_blk]; simp
    · have hr_odd : r % 2 = 1 := by
        rw [show i = (d - 1) * (e + 1) + r by omega, Nat.add_mod, Nat.mul_mod, heven_blk] at hodd; simpa using hodd
      refine ⟨⟨r, by omega⟩, ?_, by simpa [binaryThm3DFA] using hr_odd⟩
      rw [PartialDFA.eval?, show (binaryThm3DFA e).start = ⟨0, Nat.succ_pos e⟩ from rfl,
        PartialDFA.evalFrom?_append, thm3_rep_eval, binaryThm3DFA_eval_repB (by omega : r ≤ e)]

/-- **Theorem 3** (Holub–Masopust–Thomazo 2019, `Theorem 3`): Tight `d * (e + 1) + 2` binary lower
and upper bound between a `(d + 1)`-state NFA and an `(e + 1)`-state `PartialDFA`. -/
theorem holubMT19_theorem3 {d e : ℕ} (hd : 1 ≤ d) (he_pos : 1 ≤ e) (he_odd : e % 2 = 1) :
    Fintype.card (Option (Fin d)) = d + 1 ∧ Fintype.card (Fin (e + 1)) = e + 1 ∧ Fintype.card BinSym = 2 ∧
    (∃ ws : List (List BinSym), IsSubseqTower (binaryThm3NFA d).accepts (binaryThm3DFA e).accepts ws ∧
      ws.length = d * (e + 1) + 2) ∧
    (∀ ws : List (List BinSym),
      IsSubseqTower (binaryThm3NFA d).accepts (binaryThm3DFA e).accepts ws → ws.length ≤ d * (e + 1) + 2) ∧
    ¬ HasInfSubseqTower (binaryThm3NFA d).accepts (binaryThm3DFA e).accepts := by
  have hdisj : ∀ u, ¬((binaryThm3NFA d).accepts u ∧ (binaryThm3DFA e).accepts u) := by
    intro u ⟨hA, hB⟩; have := (binaryThm3NFA_accepts_iff hd u).mp hA; have := binaryThm3DFA_accepts_props u hB; omega
  refine ⟨by simp, by simp, rfl, ⟨thm3TowerWords d e, ?_, by simp [thm3TowerWords]⟩, ?_, ?_⟩
  · have hlast_acc : (binaryThm3DFA e).accepts
        (repWord (d - 1) (repWord e [BinSym.b] ++ [BinSym.a]) ++ repWord e [BinSym.b] ++ [BinSym.a, BinSym.b]) := by
      refine ⟨⟨1, by omega⟩, ?_, by simp [binaryThm3DFA]⟩
      have hlast : repWord e [BinSym.b] ++ [BinSym.a, BinSym.b] =
          (repWord e [BinSym.b] ++ [BinSym.a]) ++ [BinSym.b] := by simp [List.append_assoc]
      rw [PartialDFA.eval?, show (binaryThm3DFA e).start = ⟨0, Nat.succ_pos e⟩ from rfl,
        List.append_assoc, PartialDFA.evalFrom?_append, thm3_rep_eval, hlast, PartialDFA.evalFrom?_append,
        binaryThm3DFA_eval_block, PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil]
      simp [binaryThm3DFA, show 0 < e by omega]
    refine ⟨fun hne => ?_, fun i hi => ?_⟩
    · simp only [thm3TowerWords, List.head_append_of_ne_nil (by simp :
        (List.range (d * (e + 1) + 1)).map (fun i => (thm3BaseWord d e).take i) ≠ []),
        List.head_map, List.head_range]
      exact Or.inl ((binaryThm3NFA_accepts_iff hd []).mpr (by simp))
    · have hi_lt : i ≤ d * (e + 1) := by simp [thm3TowerWords] at hi; omega
      by_cases hi_last : i < d * (e + 1)
      · have h0 := thm3BaseWord_take_split hd he_odd (Nat.le_of_lt hi_last)
        have h1 := thm3BaseWord_take_split hd he_odd (by omega : i + 1 ≤ d * (e + 1))
        have hgi : (thm3TowerWords d e)[i] = (thm3BaseWord d e).take i := by
          simp [thm3TowerWords, List.getElem_append_left, hi_lt]
        have hgi1 : (thm3TowerWords d e)[i + 1] = (thm3BaseWord d e).take (i + 1) := by
          simp [thm3TowerWords, List.getElem_append_left, show i + 1 < d * (e + 1) + 1 by omega]
        rw [hgi, hgi1]
        refine ⟨List.IsPrefix.sublist ⟨((thm3BaseWord d e).drop i).take 1, ?_⟩, fun hA => ?_, fun hB => ?_⟩
        · have ht := List.take_append_drop i ((thm3BaseWord d e).take (i + 1))
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ i), List.drop_take,
            show i + 1 - i = 1 by omega] at ht; exact ht
        · have hev := ((binaryThm3NFA_accepts_iff hd _).mp hA).2; exact h1.2.2 (by omega)
        · have hodd := (binaryThm3DFA_accepts_props _ hB).1; exact (binaryThm3NFA_accepts_iff hd _).mpr ⟨h1.1, by omega⟩
      · obtain rfl : i = d * (e + 1) := by omega
        have hgi : (thm3TowerWords d e)[d * (e + 1)] = thm3BaseWord d e := by
          simp [thm3TowerWords, List.getElem_append_left, thm3BaseWord_length hd]
        have hgi1 : (thm3TowerWords d e)[d * (e + 1) + 1] =
            repWord (d - 1) (repWord e [BinSym.b] ++ [BinSym.a]) ++
              repWord e [BinSym.b] ++ [BinSym.a, BinSym.b] := by
          simp [thm3TowerWords, List.getElem_append_right]
        rw [hgi, hgi1]
        have hlast_sub : thm3BaseWord d e <+
            repWord (d - 1) (repWord e [BinSym.b] ++ [BinSym.a]) ++
              repWord e [BinSym.b] ++ [BinSym.a, BinSym.b] := by
          rw [thm3BaseWord, ← repWord_succ_right e [BinSym.b], List.append_assoc]
          exact List.Sublist.append_left (by simp) _
        exact ⟨hlast_sub, fun _ => hlast_acc, fun hB => absurd (binaryThm3DFA_accepts_props _ hB).1 (by
          have h0 := thm3BaseWord_take_split hd he_odd (le_refl (d * (e + 1)))
          rw [List.take_of_length_le (le_of_eq (thm3BaseWord_length hd e))] at h0
          have hev_len : (d * (e + 1)) % 2 = 0 := by rw [Nat.mul_mod, show (e + 1) % 2 = 0 by omega]; simp
          omega)⟩
  · intro ws htw; by_contra hgt; have hstrict := finite_tower_strict_len hdisj htw
    have hmem : ∀ (i : ℕ) (hi : i < ws.length),
        (binaryThm3NFA d).accepts ws[i] ∨ (binaryThm3DFA e).accepts ws[i] := by
      intro i; induction i with
      | zero =>
          intro hi
          simpa [List.head_eq_getElem_zero] using htw.1 (List.ne_nil_of_length_pos hi)
      | succ i ih =>
          intro hi
          exact (ih (by omega)).elim (fun h => Or.inr (htw.2 i hi |>.2.1 h))
            (fun h => Or.inl (htw.2 i hi |>.2.2 h))
    have chk : ∀ j (hj1 : j + 1 < ws.length), d * (e + 1) ≤ ws[j].length → (binaryThm3DFA e).accepts ws[j] → False := by
      intro j hj1 hjlen hjB
      have hlen_lt := (binaryThm3DFA_accepts_props ws[j] hjB).2
      have hca : d ≤ ws[j].count .a := by
        by_contra hlt; have := Nat.mul_le_mul_right (e + 1) (by omega : ws[j].count .a + 1 ≤ d); omega
      have hA_ca := ((binaryThm3NFA_accepts_iff hd _).mp ((htw.2 j hj1).2.2 hjB)).1
      have := (htw.2 j hj1).1.count_le .a; omega
    rcases hmem (d * (e + 1)) (by omega) with hA | hB
    · exact chk (d * (e + 1) + 1) (by omega) (le_trans (by omega) (hstrict _ (by omega))) ((htw.2 _ (by omega)).2.1 hA)
    · exact chk (d * (e + 1)) (by omega) (hstrict _ (by omega)) hB
  · intro ⟨w, h0, ht⟩; have hstrict := inf_tower_strict_len hdisj h0 ht
    have chk : ∀ t, d * (e + 1) ≤ (w t).length → (binaryThm3DFA e).accepts (w t) →
        (binaryThm3NFA d).accepts (w (t + 1)) → False := by
      intro t hlen hB hA; have hB' := binaryThm3DFA_accepts_props (w t) hB
      have hca : d ≤ (w t).count .a := by
        by_contra hlt; have := Nat.mul_le_mul_right (e + 1) (by omega : (w t).count .a + 1 ≤ d); omega
      have := (ht t).1.count_le .a; have := ((binaryThm3NFA_accepts_iff hd _).mp hA).1; omega
    rcases tower_even_or_odd_from h0 ht (d * (e + 1)) with ⟨_, hB⟩ | ⟨hB, hA⟩
    · exact chk (d * (e + 1) + 1) (by have := hstrict.2 (d * (e + 1) + 1); omega) hB ((ht _).2.2 hB)
    · exact chk (d * (e + 1)) (hstrict.2 (d * (e + 1))) hB hA

/-- **Corollary 4** (Holub–Masopust–Thomazo 2019, `Corollary 4`): For every even `n ≥ 2`, a binary
`n`-state NFA and `n`-state `PartialDFA` achieve height `n^2 - n + 2` with no infinite tower. -/
theorem holubMT19_corollary4 {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    Fintype.card (Option (Fin (n - 1))) = n ∧ Fintype.card (Fin n) = n ∧ Fintype.card BinSym = 2 ∧
    (∃ ws : List (List BinSym),
      IsSubseqTower (binaryThm3NFA (n - 1)).accepts (binaryThm3DFA (n - 1)).accepts ws ∧
      ws.length = n * n - n + 2) ∧
    ¬ HasInfSubseqTower (binaryThm3NFA (n - 1)).accepts (binaryThm3DFA (n - 1)).accepts := by
  obtain ⟨_, _, hSig, ⟨ws, htw, hlen⟩, _, hno⟩ :=
    holubMT19_theorem3 (d := n - 1) (e := n - 1) (by omega) (by omega) (by omega)
  refine ⟨by simp [Nat.sub_add_cancel (by omega : 1 ≤ n)], by simp, hSig, ⟨ws, htw, ?_⟩, hno⟩
  rw [hlen, show n - 1 + 1 = n by omega]
  have hn_sq : n ≤ n * n := Nat.le_mul_self n
  zify [show 1 ≤ n by omega, hn_sq]; ring

/-! ## Section 2: General Subsequence Lower Bounds (Theorem 5 & Corollaries 6–8) -/

/-- Alphabet `Σ_{m_A} ∪ Γ_{m_B}` of size `m_A + m_B + 1` used in Theorems 5 and 9. -/
inductive TowerSym (m_A m_B : ℕ) : Type | b | a (i : Fin m_A) | c (j : Fin m_B)
  deriving DecidableEq, Repr

/-- Explicit equivalence between `TowerSym m_A m_B` and `Unit ⊕ Fin m_A ⊕ Fin m_B`. -/
def towerSymEquiv (m_A m_B : ℕ) : TowerSym m_A m_B ≃ Unit ⊕ Fin m_A ⊕ Fin m_B where
  toFun | .b => Sum.inl () | .a i => Sum.inr (Sum.inl i) | .c j => Sum.inr (Sum.inr j)
  invFun | Sum.inl () => .b | Sum.inr (Sum.inl i) => .a i | Sum.inr (Sum.inr j) => .c j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (i | j) <;> rfl

instance instFintypeTowerSym (m_A m_B : ℕ) : Fintype (TowerSym m_A m_B) :=
  Fintype.ofEquiv _ (towerSymEquiv m_A m_B).symm

/-- Cardinality of `TowerSym m_A m_B` equals `m_A + m_B + 1`. -/
@[simp] theorem card_towerSym (m_A m_B : ℕ) : Fintype.card (TowerSym m_A m_B) = m_A + m_B + 1 := by
  rw [Fintype.card_congr (towerSymEquiv m_A m_B), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]; simp; omega

/-- Counts trailing `.b`s on a reversed `List (TowerSym m_A m_B)`. -/
def trailingB5Rev {m_A m_B : ℕ} : List (TowerSym m_A m_B) → ℕ
  | [] => 0 | .b :: xs => trailingB5Rev xs + 1 | _ :: _ => 0

/-- Number of trailing `.b` symbols at the end of a word over `TowerSym m_A m_B`. -/
def trailingB5 {m_A m_B : ℕ} (w : List (TowerSym m_A m_B)) : ℕ := trailingB5Rev w.reverse

/-- The empty word has `0` trailing `.b` symbols. -/
@[simp] theorem trailingB5_nil {m_A m_B : ℕ} : trailingB5 ([] : List (TowerSym m_A m_B)) = 0 := rfl
/-- Appending `.b` increments the trailing `.b` count by `1`. -/
@[simp] theorem trailingB5_append_b {m_A m_B : ℕ} (w : List (TowerSym m_A m_B)) :
    trailingB5 (w ++ [TowerSym.b]) = trailingB5 w + 1 := by simp [trailingB5, trailingB5Rev]
/-- Appending `.a i` resets the trailing `.b` count to `0`. -/
@[simp] theorem trailingB5_append_a {m_A m_B : ℕ} (w : List (TowerSym m_A m_B)) (i : Fin m_A) :
    trailingB5 (w ++ [TowerSym.a i]) = 0 := by simp [trailingB5, trailingB5Rev]
/-- Appending `.c j` resets the trailing `.b` count to `0`. -/
@[simp] theorem trailingB5_append_c {m_A m_B : ℕ} (w : List (TowerSym m_A m_B)) (j : Fin m_B) :
    trailingB5 (w ++ [TowerSym.c j]) = 0 := by simp [trailingB5, trailingB5Rev]

/-- State space of `subseqThm5NFA_A`: `0_A`, `(0, 0)`, and `{(k+1, j)}` of size `natSum ds + 2`. -/
inductive A5State (ds : List ℕ) : Type
  | a0 | pair0 | step (i : Fin ds.length) (j : Fin ds[i]) deriving DecidableEq, Repr

/-- Explicit equivalence establishing `Fintype.card (A5State ds) = natSum ds + 2`. -/
def a5StateEquiv (ds : List ℕ) : A5State ds ≃ Unit ⊕ Unit ⊕ ((i : Fin ds.length) × Fin ds[i]) where
  toFun | .a0 => Sum.inl () | .pair0 => Sum.inr (Sum.inl ()) | .step i j => Sum.inr (Sum.inr ⟨i, j⟩)
  invFun | Sum.inl () => .a0 | Sum.inr (Sum.inl ()) => .pair0 | Sum.inr (Sum.inr ⟨i, j⟩) => .step i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (⟨⟩ | ⟨_, _⟩) <;> rfl

instance instFintypeA5State (ds : List ℕ) : Fintype (A5State ds) := Fintype.ofEquiv _ (a5StateEquiv ds).symm

/-- State count of `A5State ds` is `natSum ds + 2`. -/
@[simp] theorem card_a5State (ds : List ℕ) : Fintype.card (A5State ds) = natSum ds + 2 := by
  rw [Fintype.card_congr (a5StateEquiv ds), Fintype.card_sum, Fintype.card_sum, card_sigma_fin]; simp; omega

/-- State space of `subseqThm5NFA_B`: `{(0, j)}_{j ≤ e₀}` and `{(k+1, j)}` of size `natSum es + e₀ + 1`. -/
inductive B5State (es : List ℕ) (e₀ : ℕ) : Type
  | zero (j : Fin (e₀ + 1)) | step (i : Fin es.length) (j : Fin es[i]) deriving DecidableEq, Repr

/-- Explicit equivalence establishing `Fintype.card (B5State es e₀) = natSum es + e₀ + 1`. -/
def b5StateEquiv (es : List ℕ) (e₀ : ℕ) :
    B5State es e₀ ≃ Fin (e₀ + 1) ⊕ ((i : Fin es.length) × Fin es[i]) where
  toFun | .zero j => Sum.inl j | .step i j => Sum.inr ⟨i, j⟩
  invFun | Sum.inl j => .zero j | Sum.inr ⟨i, j⟩ => .step i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with j | ⟨_, _⟩ <;> rfl

instance instFintypeB5State (es : List ℕ) (e₀ : ℕ) : Fintype (B5State es e₀) :=
  Fintype.ofEquiv _ (b5StateEquiv es e₀).symm

/-- State count of `B5State es e₀` is `natSum es + e₀ + 1`. -/
@[simp] theorem card_b5State (es : List ℕ) (e₀ : ℕ) :
    Fintype.card (B5State es e₀) = natSum es + e₀ + 1 := by
  rw [Fintype.card_congr (b5StateEquiv es e₀), Fintype.card_sum, Fintype.card_fin, card_sigma_fin]; omega

/-- Automaton `A_{m_A, m_B, d}` of Theorem 5. -/
def subseqThm5NFA_A (ds : List ℕ) (m_B : ℕ) : RS59NFA (A5State ds) (TowerSym ds.length m_B) where
  start := fun | .a0 => false | _ => true
  accept := fun | .pair0 => true | _ => false
  step := fun q s q' => match q, s, q' with
    | .pair0, .b, .a0 => true | .a0, .b, .pair0 => true
    | .a0, .c _, .pair0 => true | .a0, .c _, .step _ _ => true
    | .step i j, .b, .step i' j' => decide (i' = i ∧ j'.1 = j.1)
    | .step i j, .a k, .step i' j' => decide ((k.1 < i.1 ∧ i' = i ∧ j'.1 = j.1) ∨
        (k = i ∧ ((0 < j.1 ∧ i' = i ∧ j'.1 + 1 = j.1) ∨ (j.1 = 0 ∧ i'.1 < i.1))))
    | .step i j, .a k, .pair0 => decide (k = i ∧ j.1 = 0)
    | _, _, _ => false

/-- Automaton `B_{m_A, m_B, e}` of Theorem 5. -/
def subseqThm5NFA_B (m_A : ℕ) (es : List ℕ) (e₀ : ℕ) :
    RS59NFA (B5State es e₀) (TowerSym m_A es.length) where
  start := fun | .zero j => decide (j.1 = 0) | .step _ _ => true
  accept := fun | .zero j => decide (j.1 % 2 = 1) | .step _ _ => false
  step := fun q s q' => match q, s, q' with
    | .zero j, .b, .zero j' => decide (j'.1 = j.1 + 1)
    | .zero j, .a _, .zero j' => decide ((j.1 = 0 ∨ j.1 = e₀) ∧ j'.1 = 0)
    | .step i j, .b, .step i' j' => decide (i' = i ∧ j'.1 = j.1)
    | .step i j, .a _, .step i' j' => decide (i' = i ∧ j'.1 = j.1)
    | .step i j, .c l, .step i' j' => decide ((l.1 < i.1 ∧ i' = i ∧ j'.1 = j.1) ∨
        (l = i ∧ ((0 < j.1 ∧ i' = i ∧ j'.1 + 1 = j.1) ∨ (j.1 = 0 ∧ i'.1 < i.1))))
    | .step i j, .c l, .zero j' => decide (l = i ∧ j.1 = 0 ∧ j'.1 = 0)
    | _, _, _ => false

/-- Deterministic `(e₀ + 1)`-state `PartialDFA` realizing `subseqThm5NFA_B` when `es = []`. -/
def subseqThm5DFA_B (m_A e₀ : ℕ) : PartialDFA (Fin (e₀ + 1)) (TowerSym m_A 0) where
  start := ⟨0, Nat.succ_pos e₀⟩
  step := fun q s => match s with
    | .b => if h : q.1 < e₀ then some ⟨q.1 + 1, by omega⟩ else none
    | .a _ => if q.1 = 0 ∨ q.1 = e₀ then some ⟨0, Nat.succ_pos e₀⟩ else none
    | .c j => Fin.elim0 j
  accept := fun q => decide (q.1 % 2 = 1)

/-- Language equivalence between `subseqThm5DFA_B` and `subseqThm5NFA_B m_A [] e₀`. -/
theorem subseqThm5DFA_B_accepts_iff (m_A e₀ : ℕ) (w : List (TowerSym m_A 0)) :
    (subseqThm5DFA_B m_A e₀).accepts w ↔ (subseqThm5NFA_B m_A [] e₀).accepts w := by
  have hrec : ∀ q₀ q₁ : Fin (e₀ + 1),
      (subseqThm5DFA_B m_A e₀).evalFrom? (some q₀) w = some q₁ ↔
      (subseqThm5NFA_B m_A [] e₀).reaches (.zero q₀) w (.zero q₁) := by
    intro q₀ q₁; induction w generalizing q₀ with
    | nil => simp only [PartialDFA.evalFrom?_nil, Option.some.injEq, RS59NFA.reaches_nil]
             exact ⟨fun h => by rw [h], fun h => by cases h; rfl⟩
    | cons sym w ih =>
        rw [PartialDFA.evalFrom?_cons, RS59NFA.reaches_cons]; constructor
        · intro h; cases hst : (subseqThm5DFA_B m_A e₀).step q₀ sym with
          | none => rw [hst, PartialDFA.evalFrom?_none] at h; cases h
          | some q₂ =>
              rw [hst] at h; refine ⟨.zero q₂, ?_, (ih q₂).mp h⟩
              cases sym with
              | b =>
                  dsimp [subseqThm5DFA_B] at hst
                  split_ifs at hst with hlt
                  obtain ⟨rfl⟩ := Option.some.inj hst; simp [subseqThm5NFA_B]
              | a _ =>
                  dsimp [subseqThm5DFA_B] at hst
                  split_ifs at hst with h0e
                  obtain ⟨rfl⟩ := Option.some.inj hst; simpa [subseqThm5NFA_B] using h0e
              | c j => exact Fin.elim0 j
        · rintro ⟨qm, hst, hrm⟩; cases qm with
          | step i _ => exact Fin.elim0 i
          | zero q₂ =>
              have hstep : (subseqThm5DFA_B m_A e₀).step q₀ sym = some q₂ := by
                cases sym with
                | b =>
                    have heq : q₂.1 = q₀.1 + 1 := by simpa [subseqThm5NFA_B] using hst
                    have hlt : q₀.1 < e₀ := by omega
                    dsimp [subseqThm5DFA_B]; simp only [hlt, ↓reduceDIte]
                    exact congrArg some (Fin.ext heq.symm)
                | a _ =>
                    have h0e : (q₀.1 = 0 ∨ q₀.1 = e₀) ∧ q₂.1 = 0 := by simpa [subseqThm5NFA_B] using hst
                    dsimp [subseqThm5DFA_B]; simp only [h0e.1, ↓reduceIte]
                    exact congrArg some (Fin.ext h0e.2.symm)
                | c j => exact Fin.elim0 j
              rw [hstep]; exact (ih q₂).mpr hrm
  constructor
  · rintro ⟨q₁, hev, ha⟩
    exact ⟨.zero ⟨0, Nat.succ_pos e₀⟩, .zero q₁, by simp [subseqThm5NFA_B], (hrec _ _).mp hev, ha⟩
  · rintro ⟨q₀, q₁, hs, hr, ha⟩; cases q₀ with | step i _ => exact Fin.elim0 i | zero q₀ =>
      cases q₁ with | step i _ => exact Fin.elim0 i | zero q₁ =>
        have hq0 : q₀ = ⟨0, Nat.succ_pos e₀⟩ := by ext; simpa [subseqThm5NFA_B] using hs
        subst hq0; exact ⟨q₁, (hrec _ _).mpr hr, ha⟩

private theorem subseqThm5NFA_A_even_trailingB {ds : List ℕ} {m_B : ℕ}
    {q₀ q₁ : A5State ds} {w : List (TowerSym ds.length m_B)}
    (hs : (subseqThm5NFA_A ds m_B).start q₀ = true)
    (hr : (subseqThm5NFA_A ds m_B).reaches q₀ w q₁) :
    match q₁ with | .pair0 => trailingB5 w % 2 = 0 | .a0 => trailingB5 w % 2 = 1 | .step _ _ => True := by
  induction w using List.reverseRecOn generalizing q₁ with
  | nil => rw [RS59NFA.reaches_nil] at hr; subst hr
           cases q₀ with | a0 => simp [subseqThm5NFA_A] at hs | pair0 => rfl | step _ _ => trivial
  | append_singleton u sym ih =>
      obtain ⟨qm, hru, hstep⟩ := (nfa_reaches_append (subseqThm5NFA_A ds m_B)).mp hr
      rw [RS59NFA.reaches_cons] at hstep; rcases hstep with ⟨q2, hst, hnil⟩
      rw [RS59NFA.reaches_nil] at hnil; obtain rfl : q2 = q₁ := hnil; have hqm := ih hru
      cases sym with
      | b => cases qm with
        | pair0 => cases q2 with | a0 => rw [trailingB5_append_b]; omega | _ => simp [subseqThm5NFA_A] at hst
        | a0 => cases q2 with | pair0 => rw [trailingB5_append_b]; omega | _ => simp [subseqThm5NFA_A] at hst
        | step _ _ => cases q2 with | step _ _ => trivial | _ => simp [subseqThm5NFA_A] at hst
      | a _ => cases q2 with
        | pair0 => rw [trailingB5_append_a]
        | a0 => cases qm <;> simp [subseqThm5NFA_A] at hst
        | step _ _ => trivial
      | c _ => cases q2 with
        | pair0 => rw [trailingB5_append_c]
        | a0 => cases qm <;> simp [subseqThm5NFA_A] at hst
        | step _ _ => trivial

private theorem subseqThm5NFA_B_odd_trailingB {m_A : ℕ} {es : List ℕ} {e₀ : ℕ}
    {q₀ q₁ : B5State es e₀} {w : List (TowerSym m_A es.length)}
    (hs : (subseqThm5NFA_B m_A es e₀).start q₀ = true)
    (hr : (subseqThm5NFA_B m_A es e₀).reaches q₀ w q₁) :
    match q₁ with | .zero j => trailingB5 w % 2 = j.1 % 2 | .step _ _ => True := by
  induction w using List.reverseRecOn generalizing q₁ with
  | nil => rw [RS59NFA.reaches_nil] at hr; subst hr; cases q₀ with
    | zero j => have hj0 : j.1 = 0 := by simpa [subseqThm5NFA_B] using hs
                simp [hj0]
    | step _ _ => trivial
  | append_singleton u sym ih =>
      obtain ⟨qm, hru, hstep⟩ := (nfa_reaches_append (subseqThm5NFA_B m_A es e₀)).mp hr
      rw [RS59NFA.reaches_cons] at hstep; rcases hstep with ⟨q2, hst, hnil⟩
      rw [RS59NFA.reaches_nil] at hnil; obtain rfl : q2 = q₁ := hnil; have hqm := ih hru
      cases sym with
      | b => cases q2 with | step _ _ => trivial | zero j' => cases qm with
        | step _ _ => simp [subseqThm5NFA_B] at hst
        | zero j =>
            dsimp at hqm
            have heq : j'.1 = j.1 + 1 := by simpa [subseqThm5NFA_B] using hst
            rw [trailingB5_append_b]; omega
      | a _ => cases q2 with | step _ _ => trivial | zero j' => cases qm with
        | step _ _ => simp [subseqThm5NFA_B] at hst
        | zero j => have hj0 : j'.1 = 0 := (by simpa [subseqThm5NFA_B] using hst : _ ∧ j'.1 = 0).2; simp [hj0]
      | c _ => cases q2 with | step _ _ => trivial | zero j' => cases qm with
        | zero _ => simp [subseqThm5NFA_B] at hst
        | step _ _ =>
            rcases (by simpa [subseqThm5NFA_B] using hst : _ ∧ _ ∧ j'.1 = 0) with ⟨_, _, hj0⟩; simp [hj0]

/-- `subseqThm5NFA_A` and `subseqThm5NFA_B` recognize disjoint languages. -/
theorem subseqThm5_disjoint {ds es : List ℕ} {m_B e₀ : ℕ} (hm : m_B = es.length) :
    ∀ u : List (TowerSym ds.length m_B),
      ¬((subseqThm5NFA_A ds m_B).accepts u ∧ (subseqThm5NFA_B ds.length es e₀).accepts (hm ▸ u)) := by
  subst hm; rintro u ⟨⟨q₀, q₁, hsA, hrA, haA⟩, ⟨p₀, p₁, hsB, hrB, haB⟩⟩
  cases q₁ <;> simp [subseqThm5NFA_A] at haA
  cases p₁ with
  | step _ _ => simp [subseqThm5NFA_B] at haB
  | zero j =>
      have hj : j.1 % 2 = 1 := by simpa [subseqThm5NFA_B] using haB
      have h1 := subseqThm5NFA_A_even_trailingB hsA hrA
      have h2 := subseqThm5NFA_B_odd_trailingB hsB hrB
      dsimp at h1 h2; omega

/-- Inductive word `u_k` for `0 ≤ k ≤ m_A` (`Theorem 5`). -/
def uA5 (ds : List ℕ) (m_B e₀ : ℕ) : ℕ → List (TowerSym ds.length m_B)
  | 0 => repWord e₀ [TowerSym.b]
  | k + 1 => if h : k < ds.length then repWord ds[k] (uA5 ds m_B e₀ k ++ [.a ⟨k, h⟩]) ++ uA5 ds m_B e₀ k
      else uA5 ds m_B e₀ k

/-- Inductive word `u_{m_A + k}` for `0 ≤ k ≤ m_B` (`Theorem 5`). -/
def uB5 (ds es : List ℕ) (e₀ : ℕ) : ℕ → List (TowerSym ds.length es.length)
  | 0 => uA5 ds es.length e₀ ds.length
  | k + 1 => if h : k < es.length then repWord es[k] (uB5 ds es e₀ k ++ [.c ⟨k, h⟩]) ++ uB5 ds es e₀ k
      else uB5 ds es e₀ k

/-- Alphabet restriction predicate `w ∈ Σ_k^*`. -/
def InSigma5 {m_A m_B : ℕ} (k : ℕ) (w : List (TowerSym m_A m_B)) : Prop :=
  ∀ sym ∈ w, match sym with | .b => True | .a i => i.1 < k | .c _ => False

/-- Alphabet restriction predicate `w ∈ (Σ_{m_A} ∪ Γ_k)^*`. -/
def InGamma5 {m_A m_B : ℕ} (k : ℕ) (w : List (TowerSym m_A m_B)) : Prop :=
  ∀ sym ∈ w, match sym with | .c j => j.1 < k | _ => True

/-- Exact length `(uA5 ds m_B e₀ k).length + 1 = (e₀ + 1) * natProd ((ds.take k).map (· + 1))`. -/
theorem uA5_length (ds : List ℕ) (m_B e₀ : ℕ) :
    ∀ k ≤ ds.length, (uA5 ds m_B e₀ k).length + 1 = (e₀ + 1) * natProd ((ds.take k).map (· + 1)) := by
  intro k hk; induction k with
  | zero => simp [uA5, natProd]
  | succ k ih =>
      have hk' : k < ds.length := hk
      have hu : uA5 ds m_B e₀ (k + 1) =
          repWord ds[k] (uA5 ds m_B e₀ k ++ [.a ⟨k, hk'⟩]) ++ uA5 ds m_B e₀ k := by
        rw [uA5, dite_eq_left_of_eq_true (eq_true hk')]
      rw [hu, List.length_append, repWord_length, List.length_append, List.length_singleton,
        take_add_one_eq hk', List.map_append, natProd_append, List.map_singleton]
      dsimp [natProd]; rw [← Nat.mul_assoc, ← ih (Nat.le_of_lt hk')]; ring

/-- Exact length `(uB5 ds es e₀ k).length + 1 = (e₀ + 1) * ∏(d_i + 1) * ∏_{j<k}(e_j + 1)`. -/
theorem uB5_length (ds es : List ℕ) (e₀ : ℕ) :
    ∀ k ≤ es.length, (uB5 ds es e₀ k).length + 1 =
      (e₀ + 1) * natProd (ds.map (· + 1)) * natProd ((es.take k).map (· + 1)) := by
  intro k hk; induction k with
  | zero =>
      rw [uB5]; have := uA5_length ds es.length e₀ ds.length (le_refl _)
      simpa [List.take_length, natProd] using this
  | succ k ih =>
      have hk' : k < es.length := hk
      have hu : uB5 ds es e₀ (k + 1) =
          repWord es[k] (uB5 ds es e₀ k ++ [.c ⟨k, hk'⟩]) ++ uB5 ds es e₀ k := by
        rw [uB5, dite_eq_left_of_eq_true (eq_true hk')]
      rw [hu, List.length_append, repWord_length, List.length_append, List.length_singleton,
        take_add_one_eq hk', List.map_append, natProd_append, List.map_singleton]
      dsimp [natProd]; rw [← Nat.mul_assoc, ← ih (Nat.le_of_lt hk')]; ring

private theorem trailingB5_append_nonb {m_A m_B : ℕ} (p q : List (TowerSym m_A m_B))
    {x : TowerSym m_A m_B} (hx : x ≠ .b) : trailingB5 (p ++ x :: q) = trailingB5 q := by
  induction q using List.reverseRecOn with
  | nil => cases x with | b => exact absurd rfl hx | a i => simp | c j => simp
  | append_singleton q sym ih =>
      rw [show p ++ x :: (q ++ [sym]) = (p ++ x :: q) ++ [sym] by simp]
      cases sym with
      | b => simp only [trailingB5_append_b, ih]
      | a _ => simp only [trailingB5_append_a]
      | c _ => simp only [trailingB5_append_c]

/-- Prefix parity-alternation invariant for blocks ending with `e₀` trailing `.b`s. -/
def AltTrailingB5 {m_A m_B : ℕ} (e₀ : ℕ) (w : List (TowerSym m_A m_B)) : Prop :=
  trailingB5 w = e₀ ∧ w ≠ [] ∧
    ∀ i, i < w.length →
      trailingB5 (w.take (i + 1)) % 2 ≠ trailingB5 (w.take i) % 2 ∧ trailingB5 (w.take (i + 1)) ≤ e₀

private theorem altTrailingB5_rep {m_A m_B e₀ : ℕ} (he : 1 ≤ e₀) :
    AltTrailingB5 e₀ (repWord e₀ [TowerSym.b] : List (TowerSym m_A m_B)) := by
  have htb : ∀ k : ℕ, trailingB5 (repWord k [TowerSym.b] : List (TowerSym m_A m_B)) = k := fun k => by
    induction k with | zero => rfl | succ k ihk => rw [← repWord_succ_right, trailingB5_append_b, ihk]
  have htake : ∀ m t, t ≤ m →
      (repWord m [TowerSym.b] : List (TowerSym m_A m_B)).take t = repWord t [TowerSym.b] := fun m => by
    induction m with
    | zero => intro t ht; cases t with | zero => simp [repWord] | succ _ => omega
    | succ m ihm => intro t ht; cases t with | zero => simp [repWord] | succ t => simp [repWord, ihm t (by omega)]
  refine ⟨htb e₀, by cases e₀ with | zero => omega | succ _ => simp [repWord], fun i hi => ?_⟩
  simp only [repWord_length, List.length_singleton, Nat.mul_one] at hi
  rw [htake e₀ (i + 1) hi, htake e₀ i (Nat.le_of_lt hi), htb, htb]; omega

private theorem altTrailingB5_step {m_A m_B e₀ : ℕ} (he_odd : e₀ % 2 = 1)
    {u : List (TowerSym m_A m_B)} (hu : AltTrailingB5 e₀ u) (d : ℕ) {x : TowerSym m_A m_B} (hx : x ≠ .b) :
    AltTrailingB5 e₀ (repWord d (u ++ [x]) ++ u) := by
  have ht_app : ∀ p, trailingB5 (p ++ [x]) = 0 := fun p => by
    cases x with | b => exact absurd rfl hx | a i => simp | c j => simp
  induction d with
  | zero => simpa [repWord] using hu
  | succ d ih =>
      have hsplit : repWord (d + 1) (u ++ [x]) ++ u = (u ++ [x]) ++ (repWord d (u ++ [x]) ++ u) := by
        simp [repWord, List.append_assoc]
      rw [hsplit]; refine ⟨?_, by cases u <;> simp_all, fun i hi => ?_⟩
      · rw [List.append_assoc, show [x] ++ (repWord d (u ++ [x]) ++ u) = x :: (repWord d (u ++ [x]) ++ u) from rfl,
          trailingB5_append_nonb u _ hx]; exact ih.1
      · by_cases hi_u : i < u.length
        · rw [List.append_assoc, List.take_append_of_le_length (by omega),
            List.take_append_of_le_length (by omega)]; exact hu.2.2 i hi_u
        · by_cases hi_x : i = u.length
          · subst hi_x
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
              List.append_assoc, List.take_append_of_le_length (le_refl _), List.take_length,
              ht_app, hu.1]; omega
          · have hi_ge : u.length + 1 ≤ i := by omega
            have hi' : i - (u.length + 1) < (repWord d (u ++ [x]) ++ u).length := by
              simp only [List.length_append, List.length_singleton] at hi ⊢; omega
            have h1 : ((u ++ [x]) ++ (repWord d (u ++ [x]) ++ u)).take (i + 1) =
                (u ++ [x]) ++ (repWord d (u ++ [x]) ++ u).take (i - (u.length + 1) + 1) := by
              rw [List.take_append, List.take_of_length_le (by simp; omega)]
              simp only [List.length_append, List.length_singleton]; congr 2; omega
            have h0 : ((u ++ [x]) ++ (repWord d (u ++ [x]) ++ u)).take i =
                (u ++ [x]) ++ (repWord d (u ++ [x]) ++ u).take (i - (u.length + 1)) := by
              rw [List.take_append, List.take_of_length_le (by simp; omega)]
              simp only [List.length_append, List.length_singleton]
            rw [h1, h0, List.append_assoc u [x], List.append_assoc u [x],
              show [x] ++ _ = x :: _ from rfl, show [x] ++ _ = x :: _ from rfl,
              trailingB5_append_nonb u _ hx, trailingB5_append_nonb u _ hx]
            exact ih.2.2 _ hi'

private theorem take_repWord_prefix {α : Type*} (b w : List α) (d : ℕ) (v : List α)
    (hv : v <+: repWord d b ++ w) :
    (∃ ℓ r, ℓ < d ∧ r ≤ b.length ∧ v = repWord ℓ b ++ b.take r) ∨
    (∃ u, u <+: w ∧ v = repWord d b ++ u) := by
  induction d generalizing v with
  | zero => right; exact ⟨v, by simpa [repWord] using hv, by simp [repWord]⟩
  | succ d ih =>
      have hv' : v <+: b ++ (repWord d b ++ w) := by simpa [repWord, List.append_assoc] using hv
      obtain ⟨t, ht⟩ := hv'
      by_cases hlen : v.length ≤ b.length
      · have h1 := congrArg (List.take v.length) ht
        rw [List.take_left, List.take_append_of_le_length hlen] at h1
        exact Or.inl ⟨0, v.length, Nat.succ_pos _, hlen, by simp [repWord]; exact h1⟩
      · have hb_take : (v ++ t).take b.length = b := by rw [ht, List.take_left]
        have hb_pref : b = v.take b.length :=
          hb_take.symm.trans (List.take_append_of_le_length (by omega))
        have hv_split : v = b ++ v.drop b.length := by
          conv_lhs => rw [← List.take_append_drop b.length v, ← hb_pref]
        have hdrop_pref : v.drop b.length <+: repWord d b ++ w := by
          refine ⟨t, ?_⟩; have hd := congrArg (List.drop b.length) ht
          rwa [List.drop_append_of_le_length (by omega), List.drop_left] at hd
        rcases ih (v.drop b.length) hdrop_pref with ⟨ℓ, r, hl, hr, hveq⟩ | ⟨u, hu, hveq⟩
        · exact Or.inl ⟨ℓ + 1, r, Nat.succ_lt_succ hl, hr, by rw [hv_split, hveq]; simp [repWord, List.append_assoc]⟩
        · exact Or.inr ⟨u, hu, by rw [hv_split, hveq]; simp [repWord, List.append_assoc]⟩

private theorem prefix_step_split {α : Type*} (u : List α) (x : α) (d : ℕ) (v : List α)
    (hv : v <+: repWord d (u ++ [x]) ++ u) : ∃ ℓ v', ℓ ≤ d ∧ v' <+: u ∧ v = repWord ℓ (u ++ [x]) ++ v' := by
  rcases take_repWord_prefix (u ++ [x]) u d v hv with ⟨ℓ, r, hl, hr, hveq⟩ | ⟨v', hv', hveq⟩
  · by_cases hru : r ≤ u.length
    · refine ⟨ℓ, u.take r, Nat.le_of_lt hl, List.take_prefix _ _, ?_⟩
      rwa [List.take_append_of_le_length hru] at hveq
    · have heq : r = u.length + 1 := by simp only [List.length_append, List.length_singleton] at hr; omega
      subst heq; rw [List.take_of_length_le (by simp)] at hveq
      exact ⟨ℓ + 1, [], hl, List.nil_prefix, by rw [hveq, ← repWord_succ_right]; simp⟩
  · exact ⟨d, v', le_refl _, hv', hveq⟩

private theorem reaches_A5_inSigma5 {ds : List ℕ} {m_B : ℕ} (i : Fin ds.length) (j : Fin ds[i])
    {w : List (TowerSym ds.length m_B)} (hw : InSigma5 i.1 w) :
    (subseqThm5NFA_A ds m_B).reaches (.step i j) w (.step i j) := by
  induction w with
  | nil => exact (RS59NFA.reaches_nil _ _ _).mpr rfl
  | cons sym w ih =>
      rw [RS59NFA.reaches_cons]; have hsym := hw sym List.mem_cons_self
      refine ⟨.step i j, ?_, ih fun s hs => hw s (List.mem_cons_of_mem _ hs)⟩
      cases sym with
      | b => simp [subseqThm5NFA_A]
      | a r => dsimp only [InSigma5] at hsym; simpa [subseqThm5NFA_A] using hsym
      | c _ => cases hsym

private theorem reaches_B5_inGamma5 {m_A : ℕ} {es : List ℕ} {e₀ : ℕ} (i : Fin es.length) (j : Fin es[i])
    {w : List (TowerSym m_A es.length)} (hw : InGamma5 i.1 w) :
    (subseqThm5NFA_B m_A es e₀).reaches (.step i j) w (.step i j) := by
  induction w with
  | nil => exact (RS59NFA.reaches_nil _ _ _).mpr rfl
  | cons sym w ih =>
      rw [RS59NFA.reaches_cons]; have hsym := hw sym List.mem_cons_self
      refine ⟨.step i j, ?_, ih fun s hs => hw s (List.mem_cons_of_mem _ hs)⟩
      cases sym with
      | b => simp [subseqThm5NFA_B]
      | a _ => simp [subseqThm5NFA_B]
      | c l => dsimp only [InGamma5] at hsym; simpa [subseqThm5NFA_B] using hsym

private theorem reaches_A5_step_chain {ds : List ℕ} {m_B : ℕ} (k : Fin ds.length)
    {u : List (TowerSym ds.length m_B)} (hu : InSigma5 k.1 u)
    {q_end : A5State ds} (hq : q_end = .pair0 ∨ ∃ i j, q_end = .step i j ∧ i.1 < k.1)
    (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ ds[k]) :
    (subseqThm5NFA_A ds m_B).reaches (.step k ⟨m - 1, by omega⟩) (repWord m (u ++ [.a k])) q_end := by
  induction m with
  | zero => omega
  | succ m ih =>
      have h1 : repWord (m + 1) (u ++ [TowerSym.a k]) = (u ++ [.a k]) ++ repWord m (u ++ [.a k]) := rfl
      rw [h1, nfa_reaches_append]; cases m with
      | zero =>
          refine ⟨q_end, (nfa_reaches_append _).mpr ⟨.step k ⟨0, by omega⟩, reaches_A5_inSigma5 k _ hu, ?_⟩,
            (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
          rw [RS59NFA.reaches_cons]; refine ⟨q_end, ?_, (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
          rcases hq with rfl | ⟨i, j, heq, hik⟩
          · simp [subseqThm5NFA_A]
          · subst heq; simp [subseqThm5NFA_A]; exact Fin.lt_def.mpr hik
      | succ m =>
          refine ⟨.step k ⟨m, by omega⟩, (nfa_reaches_append _).mpr ⟨.step k ⟨m + 1, by omega⟩,
            reaches_A5_inSigma5 k _ hu, ?_⟩, ih (Nat.succ_pos m) (by omega)⟩
          rw [RS59NFA.reaches_cons]
          exact ⟨.step k ⟨m, by omega⟩, by simp [subseqThm5NFA_A], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩

private theorem reaches_B5_step_chain {m_A : ℕ} {es : List ℕ} {e₀ : ℕ} (k : Fin es.length)
    {u : List (TowerSym m_A es.length)} (hu : InGamma5 k.1 u)
    {q_end : B5State es e₀} (hq : q_end = .zero ⟨0, Nat.succ_pos _⟩ ∨ ∃ i j, q_end = .step i j ∧ i.1 < k.1)
    (m : ℕ) (hm1 : 1 ≤ m) (hme : m ≤ es[k]) :
    (subseqThm5NFA_B m_A es e₀).reaches (.step k ⟨m - 1, by omega⟩) (repWord m (u ++ [.c k])) q_end := by
  induction m with
  | zero => omega
  | succ m ih =>
      have h1 : repWord (m + 1) (u ++ [TowerSym.c k]) = (u ++ [.c k]) ++ repWord m (u ++ [.c k]) := rfl
      rw [h1, nfa_reaches_append]; cases m with
      | zero =>
          refine ⟨q_end, (nfa_reaches_append _).mpr ⟨.step k ⟨0, by omega⟩, reaches_B5_inGamma5 k _ hu, ?_⟩,
            (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
          rw [RS59NFA.reaches_cons]; refine ⟨q_end, ?_, (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
          rcases hq with rfl | ⟨i, j, heq, hik⟩
          · simp [subseqThm5NFA_B]
          · subst heq; simp [subseqThm5NFA_B]; exact Fin.lt_def.mpr hik
      | succ m =>
          refine ⟨.step k ⟨m, by omega⟩, (nfa_reaches_append _).mpr ⟨.step k ⟨m + 1, by omega⟩,
            reaches_B5_inGamma5 k _ hu, ?_⟩, ih (Nat.succ_pos m) (by omega)⟩
          rw [RS59NFA.reaches_cons]
          exact ⟨.step k ⟨m, by omega⟩, by simp [subseqThm5NFA_B], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩

private theorem prefix_repWord_b {α : Type*} (b : α) :
    ∀ (n : ℕ) (v : List α), v <+: repWord n [b] → ∃ m ≤ n, v = repWord m [b] := by
  intro n; induction n with
  | zero =>
      intro v hv; obtain ⟨t, ht⟩ := hv
      cases v with
      | nil => exact ⟨0, le_refl 0, rfl⟩
      | cons _ _ => simp [repWord] at ht
  | succ n ih =>
      intro v hv
      cases v with
      | nil => exact ⟨0, Nat.zero_le _, rfl⟩
      | cons sym v =>
          obtain ⟨t, ht⟩ := hv
          simp only [repWord, List.cons_append, List.cons.injEq] at ht
          obtain ⟨rfl, ht'⟩ := ht
          obtain ⟨m, hm, rfl⟩ := ih v ⟨t, ht'⟩; exact ⟨m + 1, Nat.succ_le_succ hm, rfl⟩

private theorem mem_repWord_b {α : Type*} {b s : α} :
    ∀ {n : ℕ}, s ∈ repWord n [b] → s = b := by
  intro n hs; induction n with
  | zero => simp [repWord] at hs
  | succ n ih =>
      simp only [repWord, List.mem_append, List.mem_singleton] at hs
      exact hs.elim id ih

private theorem trailingB5_repWord_nonb {m_A m_B : ℕ} (u : List (TowerSym m_A m_B))
    (x : TowerSym m_A m_B) (hx : x ≠ .b) (ℓ : ℕ) (v : List (TowerSym m_A m_B)) :
    trailingB5 (repWord (ℓ + 1) (u ++ [x]) ++ v) = trailingB5 v := by
  rw [← repWord_succ_right, show (repWord ℓ (u ++ [x]) ++ (u ++ [x])) ++ v =
      (repWord ℓ (u ++ [x]) ++ u) ++ x :: v by simp [List.append_assoc]]
  exact trailingB5_append_nonb _ v hx

private theorem reaches_B5_zero_eq {m_A : ℕ} {es : List ℕ} {e₀ : ℕ}
    {q₀ : B5State es e₀} {w : List (TowerSym m_A es.length)} {j₁ : Fin (e₀ + 1)} (j₂ : Fin (e₀ + 1))
    (hj : j₁.1 = j₂.1) (hr : (subseqThm5NFA_B m_A es e₀).reaches q₀ w (.zero j₁)) :
    (subseqThm5NFA_B m_A es e₀).reaches q₀ w (.zero j₂) := by
  obtain rfl : j₁ = j₂ := Fin.ext hj
  exact hr

private theorem uA5_eval_inv {ds es : List ℕ} {e₀ : ℕ} (hds : ∀ d ∈ ds, 1 ≤ d)
    (he_pos : 1 ≤ e₀) (he_odd : e₀ % 2 = 1) :
    ∀ k ≤ ds.length, InSigma5 k (uA5 ds es.length e₀ k) ∧ AltTrailingB5 e₀ (uA5 ds es.length e₀ k) ∧
      (∀ v, v <+: uA5 ds es.length e₀ k → trailingB5 v % 2 = 0 →
        ∃ q, (q = A5State.pair0 ∨ ∃ i j, q = .step i j ∧ i.1 < k) ∧
          (subseqThm5NFA_A ds es.length).reaches q v .pair0) ∧
      (∀ v, v <+: uA5 ds es.length e₀ k → ∃ htb : trailingB5 v ≤ e₀,
        (subseqThm5NFA_B ds.length es e₀).reaches (.zero ⟨0, Nat.succ_pos _⟩) v
          (.zero ⟨trailingB5 v, Nat.lt_succ_of_le htb⟩)) := by
  intro k hk; induction k with
  | zero =>
      have htb_rep : ∀ m, trailingB5 (repWord m [TowerSym.b] : List (TowerSym ds.length es.length)) = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [← repWord_succ_right, trailingB5_append_b, ih]
      have hB_rep : ∀ m (hm : m ≤ e₀),
          (subseqThm5NFA_B ds.length es e₀).reaches (.zero ⟨0, Nat.succ_pos _⟩)
            (repWord m [.b]) (.zero ⟨m, Nat.lt_succ_of_le hm⟩) := by
        intro m hm; induction m with
        | zero => simp [repWord]
        | succ m ih =>
            rw [← repWord_succ_right, nfa_reaches_append]
            refine ⟨.zero ⟨m, by omega⟩, ih (by omega), ?_⟩
            rw [RS59NFA.reaches_cons]
            exact ⟨.zero ⟨m + 1, by omega⟩, by simp [subseqThm5NFA_B], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
      have hA_rep : ∀ m, m % 2 = 0 →
          (subseqThm5NFA_A ds es.length).reaches .pair0 (repWord m [.b]) .pair0 := by
        intro m hm
        have hstep2 : ∀ t, (subseqThm5NFA_A ds es.length).reaches .pair0 (repWord (2 * t) [.b]) .pair0 := by
          intro t; induction t with
          | zero => simp [repWord]
          | succ t iht =>
              rw [show 2 * (t + 1) = 2 * t + 2 by omega, repWord_add, nfa_reaches_append]
              refine ⟨.pair0, iht, ?_⟩
              change (subseqThm5NFA_A ds es.length).reaches .pair0 [.b, .b] .pair0
              rw [RS59NFA.reaches_cons]; refine ⟨.a0, by simp [subseqThm5NFA_A], ?_⟩
              rw [RS59NFA.reaches_cons]
              exact ⟨.pair0, by simp [subseqThm5NFA_A], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
        obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩; exact hstep2 t
      refine ⟨fun s hs => by rw [uA5] at hs; rw [mem_repWord_b hs]; trivial,
        altTrailingB5_rep he_pos, fun v hv hev => ?_, fun v hv => ?_⟩
      · obtain ⟨m, hm, rfl⟩ := prefix_repWord_b TowerSym.b e₀ v (by simpa [uA5] using hv)
        rw [htb_rep] at hev; exact ⟨.pair0, Or.inl rfl, by simpa [uA5] using hA_rep m hev⟩
      · obtain ⟨m, hm, rfl⟩ := prefix_repWord_b TowerSym.b e₀ v (by simpa [uA5] using hv)
        refine ⟨by rw [htb_rep]; exact hm, ?_⟩; simp only [htb_rep]; exact hB_rep m hm
  | succ k ih =>
      obtain ⟨hsig, halt, hA_ih, hB_ih⟩ := ih (Nat.le_of_lt hk)
      have hdk : 1 ≤ ds[k] := hds ds[k] (List.getElem_mem hk)
      have hu_eq : uA5 ds es.length e₀ (k + 1) =
          repWord ds[k] (uA5 ds es.length e₀ k ++ [.a ⟨k, hk⟩]) ++ uA5 ds es.length e₀ k := by
        dsimp only [uA5]; split_ifs <;> [rfl; omega]
      have hin1 : InSigma5 (k + 1) (uA5 ds es.length e₀ k ++ [.a ⟨k, hk⟩]) := fun s hs => by
        simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · have := hsig s hs; cases s <;> simp_all; omega
        · dsimp only [InSigma5]; exact Nat.lt_succ_self k
      have hsig' : InSigma5 (k + 1) (uA5 ds es.length e₀ (k + 1)) := by
        rw [hu_eq]
        have hrep : ∀ n, InSigma5 (k + 1) (repWord n (uA5 ds es.length e₀ k ++ [.a ⟨k, hk⟩])) := by
          intro n; induction n with
          | zero => simp [InSigma5, repWord]
          | succ n ihn =>
              intro s hs; rw [repWord, List.mem_append] at hs
              rcases hs with hs | hs
              · exact hin1 s hs
              · exact ihn s hs
        intro s hs; simp only [List.mem_append] at hs
        rcases hs with hs | hs
        · exact hrep _ s hs
        · exact hin1 s (List.mem_append_left _ hs)
      refine ⟨hsig', hu_eq ▸ altTrailingB5_step he_odd halt ds[k] (by simp), fun v hv hev => ?_, fun v hv => ?_⟩
      · rw [hu_eq] at hv; obtain ⟨ℓ, v', hl, hv', rfl⟩ := prefix_step_split _ _ ds[k] v hv
        have hev' : trailingB5 v' % 2 = 0 := by
          cases ℓ with
          | zero => simpa [repWord] using hev
          | succ _ => rwa [trailingB5_repWord_nonb _ _ (by simp)] at hev
        obtain ⟨s, hs_loc, hr_s⟩ := hA_ih v' hv' hev'
        cases ℓ with
        | zero =>
            rcases hs_loc with rfl | ⟨i, j, rfl, hik⟩
            · exact ⟨.pair0, Or.inl rfl, by simpa [repWord] using hr_s⟩
            · exact ⟨.step i j, Or.inr ⟨i, j, rfl, Nat.lt_succ_of_lt hik⟩, by simpa [repWord] using hr_s⟩
        | succ ℓ =>
            let kFin : Fin ds.length := ⟨k, hk⟩
            have hlt_k : ℓ < ds[kFin] := Nat.lt_of_succ_le (by simpa [kFin] using hl)
            exact ⟨.step kFin ⟨ℓ, hlt_k⟩, Or.inr ⟨kFin, ⟨ℓ, hlt_k⟩, rfl, Nat.lt_succ_self k⟩,
              (nfa_reaches_append _).mpr
                ⟨s, reaches_A5_step_chain kFin hsig hs_loc (ℓ + 1) (Nat.succ_pos _) hl, hr_s⟩⟩
      · rw [hu_eq] at hv; obtain ⟨ℓ, v', _, hv', rfl⟩ := prefix_step_split _ _ ds[k] v hv
        obtain ⟨htb_v', hr_v'⟩ := hB_ih v' hv'
        have hblk : (subseqThm5NFA_B ds.length es e₀).reaches (.zero ⟨0, Nat.succ_pos _⟩)
            (uA5 ds es.length e₀ k ++ [.a ⟨k, hk⟩]) (.zero ⟨0, Nat.succ_pos _⟩) := by
          obtain ⟨htb_full, hr_full⟩ := hB_ih _ List.prefix_rfl
          have hr_e0 := reaches_B5_zero_eq ⟨e₀, Nat.lt_succ_self _⟩ halt.1 hr_full
          rw [nfa_reaches_append]; refine ⟨.zero ⟨e₀, Nat.lt_succ_self _⟩, hr_e0, ?_⟩
          rw [RS59NFA.reaches_cons]
          exact ⟨.zero ⟨0, Nat.succ_pos _⟩, by simp [subseqThm5NFA_B], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
        have hrep_b : ∀ m, (subseqThm5NFA_B ds.length es e₀).reaches (.zero ⟨0, Nat.succ_pos _⟩)
            (repWord m (uA5 ds es.length e₀ k ++ [.a ⟨k, hk⟩])) (.zero ⟨0, Nat.succ_pos _⟩) := by
          intro m; induction m with
          | zero => simp [repWord]
          | succ m ihm => rw [repWord, nfa_reaches_append]; exact ⟨_, hblk, ihm⟩
        have htb_eq : trailingB5 (repWord ℓ (uA5 ds es.length e₀ k ++ [.a ⟨k, hk⟩]) ++ v') = trailingB5 v' := by
          cases ℓ with
          | zero => simp [repWord]
          | succ _ => exact trailingB5_repWord_nonb _ _ (by simp) _ _
        refine ⟨by rw [htb_eq]; exact htb_v', reaches_B5_zero_eq
          ⟨trailingB5 (repWord ℓ (uA5 ds es.length e₀ k ++ [.a ⟨k, hk⟩]) ++ v'),
            Nat.lt_succ_of_le (by rw [htb_eq]; exact htb_v')⟩ htb_eq.symm
          ((nfa_reaches_append _).mpr ⟨.zero ⟨0, Nat.succ_pos _⟩, hrep_b ℓ, hr_v'⟩)⟩

private theorem uB5_eval_inv {ds es : List ℕ} {e₀ : ℕ} (hds : ∀ d ∈ ds, 1 ≤ d) (hes : ∀ e ∈ es, 1 ≤ e)
    (he_pos : 1 ≤ e₀) (he_odd : e₀ % 2 = 1) :
    ∀ k ≤ es.length, InGamma5 k (uB5 ds es e₀ k) ∧ AltTrailingB5 e₀ (uB5 ds es e₀ k) ∧
      (∀ v, v <+: uB5 ds es e₀ k → trailingB5 v % 2 = 0 →
        ∃ q, (subseqThm5NFA_A ds es.length).start q = true ∧ (subseqThm5NFA_A ds es.length).reaches q v .pair0) ∧
      (∀ v, v <+: uB5 ds es e₀ k → trailingB5 v % 2 = 1 →
        ∃ q j_odd, (q = B5State.zero ⟨0, Nat.succ_pos _⟩ ∨ ∃ i j, q = .step i j ∧ i.1 < k) ∧
          j_odd.1 % 2 = 1 ∧ (subseqThm5NFA_B ds.length es e₀).reaches q v (.zero j_odd)) ∧
      (∃ q_full, (q_full = B5State.zero ⟨0, Nat.succ_pos _⟩ ∨ ∃ i j, q_full = .step i j ∧ i.1 < k) ∧
        (subseqThm5NFA_B ds.length es e₀).reaches q_full (uB5 ds es e₀ k) (.zero ⟨e₀, Nat.lt_succ_self _⟩)) := by
  intro k hk; induction k with
  | zero =>
      obtain ⟨hsig, halt, hA, hB⟩ := uA5_eval_inv hds he_pos he_odd ds.length (le_refl _)
      have hB_full := hB _ List.prefix_rfl
      refine ⟨fun s hs => by have := hsig s hs; cases s <;> simp_all, halt, fun v hv hev => ?_,
        fun v hv hodd => ?_, ⟨.zero ⟨0, Nat.succ_pos _⟩, Or.inl rfl,
          reaches_B5_zero_eq ⟨e₀, Nat.lt_succ_self _⟩ halt.1 hB_full.2⟩⟩
      · obtain ⟨q, hq, hr⟩ := hA v (by simpa [uB5] using hv) hev
        refine ⟨q, ?_, hr⟩; rcases hq with rfl | ⟨i, j, rfl, _⟩ <;> simp [subseqThm5NFA_A]
      · obtain ⟨htb, hr⟩ := hB v (by simpa [uB5] using hv)
        exact ⟨.zero ⟨0, Nat.succ_pos _⟩, ⟨trailingB5 v, by omega⟩, Or.inl rfl, hodd, hr⟩
  | succ k ih =>
      obtain ⟨hgam, halt, hA_ih, hB_ih, q_full, hqf_loc, hqf_reach⟩ := ih (Nat.le_of_lt hk)
      have hek : 1 ≤ es[k] := hes es[k] (List.getElem_mem hk)
      have hu_eq : uB5 ds es e₀ (k + 1) =
          repWord es[k] (uB5 ds es e₀ k ++ [.c ⟨k, hk⟩]) ++ uB5 ds es e₀ k := by
        dsimp only [uB5]; split_ifs <;> [rfl; omega]
      have hin1 : InGamma5 (k + 1) (uB5 ds es e₀ k ++ [.c ⟨k, hk⟩]) := fun s hs => by
        simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · have := hgam s hs; cases s <;> simp_all; omega
        · dsimp only [InGamma5]; exact Nat.lt_succ_self k
      have hgam' : InGamma5 (k + 1) (uB5 ds es e₀ (k + 1)) := by
        rw [hu_eq]
        have hrep : ∀ n, InGamma5 (k + 1) (repWord n (uB5 ds es e₀ k ++ [.c ⟨k, hk⟩])) := by
          intro n; induction n with
          | zero => simp [InGamma5, repWord]
          | succ n ihn =>
              intro s hs; rw [repWord, List.mem_append] at hs
              rcases hs with hs | hs
              · exact hin1 s hs
              · exact ihn s hs
        intro s hs; simp only [List.mem_append] at hs
        rcases hs with hs | hs
        · exact hrep _ s hs
        · exact hin1 s (List.mem_append_left _ hs)
      have hdrop : ∃ w_drop, uB5 ds es e₀ k = w_drop ++ [.b] ∧
          w_drop <+: uB5 ds es e₀ k ∧ trailingB5 w_drop = e₀ - 1 := by
        obtain ⟨u, sym, hu⟩ : ∃ u sym, uB5 ds es e₀ k = u ++ [sym] := by
          cases hrev : (uB5 ds es e₀ k).reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) halt.2.1
          | cons sym u => exact ⟨u.reverse, sym, by have := congrArg List.reverse hrev; simpa using this⟩
        have htb := halt.1; rw [hu] at htb
        cases sym with
        | a _ => rw [trailingB5_append_a] at htb; omega
        | c _ => rw [trailingB5_append_c] at htb; omega
        | b => rw [trailingB5_append_b] at htb; exact ⟨u, hu, ⟨[.b], hu.symm⟩, by omega⟩
      obtain ⟨w_drop, hw_eq, hw_pref, htb_drop⟩ := hdrop
      obtain ⟨t, ht_start, ht_reach⟩ := hA_ih w_drop hw_pref (by rw [htb_drop]; omega)
      have hA_blk : ∀ s, (subseqThm5NFA_A ds es.length).start s = true →
          (subseqThm5NFA_A ds es.length).reaches t (uB5 ds es e₀ k ++ [.c ⟨k, hk⟩]) s := by
        intro s hs_s; rw [hw_eq, List.append_assoc, nfa_reaches_append]; refine ⟨.pair0, ht_reach, ?_⟩
        change (subseqThm5NFA_A ds es.length).reaches .pair0 [.b, .c ⟨k, hk⟩] s
        rw [RS59NFA.reaches_cons]; refine ⟨.a0, by simp [subseqThm5NFA_A], ?_⟩
        rw [RS59NFA.reaches_cons]; refine ⟨s, ?_, (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
        cases s with
        | a0 => simp [subseqThm5NFA_A] at hs_s
        | pair0 => simp [subseqThm5NFA_A]
        | step _ _ => simp [subseqThm5NFA_A]
      have hA_rep : ∀ m, 1 ≤ m → ∀ s, (subseqThm5NFA_A ds es.length).start s = true →
          (subseqThm5NFA_A ds es.length).reaches t (repWord m (uB5 ds es e₀ k ++ [.c ⟨k, hk⟩])) s := by
        intro m hm s hs_s; induction m with
        | zero => omega
        | succ m ih =>
            cases m with
            | zero => simpa [repWord] using hA_blk s hs_s
            | succ m =>
                have h1 : repWord (m + 2) (uB5 ds es e₀ k ++ [.c ⟨k, hk⟩]) =
                    (uB5 ds es e₀ k ++ [.c ⟨k, hk⟩]) ++
                      repWord (m + 1) (uB5 ds es e₀ k ++ [.c ⟨k, hk⟩]) := rfl
                rw [h1, nfa_reaches_append]; exact ⟨t, hA_blk t ht_start, ih (Nat.succ_pos m)⟩
      refine ⟨hgam', hu_eq ▸ altTrailingB5_step he_odd halt es[k] (by simp),
        fun v hv hev => ?_, fun v hv hodd => ?_, ?_⟩
      · rw [hu_eq] at hv; obtain ⟨ℓ, v', _, hv', rfl⟩ := prefix_step_split _ _ es[k] v hv
        have hev' : trailingB5 v' % 2 = 0 := by
          cases ℓ with
          | zero => simpa [repWord] using hev
          | succ _ => rwa [trailingB5_repWord_nonb _ _ (by simp)] at hev
        obtain ⟨s, hs_s, hr_s⟩ := hA_ih v' hv' hev'
        cases ℓ with
        | zero => exact ⟨s, hs_s, by simpa [repWord] using hr_s⟩
        | succ ℓ =>
            exact ⟨t, ht_start, (nfa_reaches_append _).mpr ⟨s, hA_rep (ℓ + 1) (Nat.succ_pos _) s hs_s, hr_s⟩⟩
      · rw [hu_eq] at hv; obtain ⟨ℓ, v', hl, hv', rfl⟩ := prefix_step_split _ _ es[k] v hv
        have hodd' : trailingB5 v' % 2 = 1 := by
          cases ℓ with
          | zero => simpa [repWord] using hodd
          | succ _ => rwa [trailingB5_repWord_nonb _ _ (by simp)] at hodd
        obtain ⟨s', j_odd, hs'_loc, hj_odd, hr_s'⟩ := hB_ih v' hv' hodd'
        cases ℓ with
        | zero =>
            refine ⟨s', j_odd, ?_, hj_odd, by simpa [repWord] using hr_s'⟩
            rcases hs'_loc with rfl | ⟨i, j, rfl, hik⟩ <;>
              [exact Or.inl rfl; exact Or.inr ⟨i, j, rfl, Nat.lt_succ_of_lt hik⟩]
        | succ ℓ =>
            let kFin : Fin es.length := ⟨k, hk⟩
            have hlt_k : ℓ < es[kFin] := Nat.lt_of_succ_le (by simpa [kFin] using hl)
            exact ⟨.step kFin ⟨ℓ, hlt_k⟩, j_odd,
              Or.inr ⟨kFin, ⟨ℓ, hlt_k⟩, rfl, Nat.lt_succ_self k⟩, hj_odd,
              (nfa_reaches_append _).mpr
                ⟨s', reaches_B5_step_chain kFin hgam hs'_loc (ℓ + 1) (Nat.succ_pos _) hl, hr_s'⟩⟩
      · let kFin : Fin es.length := ⟨k, hk⟩
        have hek_lt : es[kFin] - 1 < es[kFin] :=
          Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa [kFin] using hek)) (Nat.succ_pos 0)
        refine ⟨.step kFin ⟨es[kFin] - 1, hek_lt⟩,
          Or.inr ⟨kFin, ⟨es[kFin] - 1, hek_lt⟩, rfl, Nat.lt_succ_self k⟩, ?_⟩
        rw [hu_eq, nfa_reaches_append]
        exact ⟨q_full, reaches_B5_step_chain kFin hgam hqf_loc es[k] hek (le_refl _), hqf_reach⟩

private theorem subseqThm5NFA_A_count_a_le {ds : List ℕ} {m_B : ℕ} (k : Fin ds.length)
    {w : List (TowerSym ds.length m_B)} (hw : InSigma5 (k.1 + 1) w) {q : A5State ds}
    (hr : (subseqThm5NFA_A ds m_B).reaches q w .pair0) : w.count (.a k) ≤ ds[k] := by
  let P : TowerSym ds.length m_B → Prop := fun a =>
    match a with | .b => True | .a i => i.1 < k.1 + 1 | .c _ => False
  let hgood : A5State ds → Prop := fun q => match q with | .step i _ => i.1 ≤ k.1 | _ => True
  let rank : A5State ds → ℕ := fun q => match q with | .step i j => if i.1 = k.1 then j.1 + 1 else 0 | _ => 0
  have hrk := nfa_count_le_of_rank (subseqThm5NFA_A ds m_B) (.a k) P hgood rank (fun q q' a ha hq' hst => by
    cases a with
    | c _ => cases ha
    | b => cases q with
      | a0 => cases q' with
        | pair0 => exact ⟨trivial, fun _ => by simp [rank], fun h => by cases h⟩
        | _ => simp [subseqThm5NFA_A] at hst
      | pair0 => cases q' with
        | a0 => exact ⟨trivial, fun _ => by simp [rank], fun h => by cases h⟩
        | _ => simp [subseqThm5NFA_A] at hst
      | step i j => cases q' with
        | step i' j' =>
            rcases (by simpa [subseqThm5NFA_A] using hst : i' = i ∧ j'.1 = j.1) with ⟨hi', hj⟩
            exact ⟨hi' ▸ hq', fun _ => by simp [rank, hi', hj], fun h => by cases h⟩
        | _ => simp [subseqThm5NFA_A] at hst
    | a r =>
        have hrle : r.1 ≤ k.1 := Nat.lt_succ_iff.mp ha
        cases q with
        | a0 => simp [subseqThm5NFA_A] at hst
        | pair0 => simp [subseqThm5NFA_A] at hst
        | step i j => cases q' with
          | a0 => simp [subseqThm5NFA_A] at hst
          | pair0 =>
              rcases (by simpa [subseqThm5NFA_A] using hst : r = i ∧ j.1 = 0) with ⟨rfl, hj0⟩
              refine ⟨hrle, fun hne => ?_, fun heq => ?_⟩
              · have : r.1 ≠ k.1 := fun h => hne (by rw [Fin.ext h])
                simp [rank, this]
              · have : r.1 = k.1 := congrArg Fin.val (TowerSym.a.inj heq)
                simp [rank, this, hj0]
          | step i' j' =>
              have hst' := (by simpa [subseqThm5NFA_A] using hst :
                (r.1 < i.1 ∧ i' = i ∧ j'.1 = j.1) ∨
                (r = i ∧ ((0 < j.1 ∧ i' = i ∧ j'.1 + 1 = j.1) ∨ (j.1 = 0 ∧ i'.1 < i.1))))
              rcases hst' with ⟨hri, hi'eq, hj⟩ | ⟨rfl, hbr⟩
              · have hik : i.1 ≤ k.1 := by rw [← hi'eq]; exact hq'
                refine ⟨hik, fun _ => by simp [rank, hi'eq, hj], fun heq => ?_⟩
                exfalso; obtain rfl := TowerSym.a.inj heq; omega
              · refine ⟨hrle, fun hne => ?_, fun heq => ?_⟩
                · have hrk : r.1 ≠ k.1 := fun h => hne (by rw [Fin.ext h])
                  rcases hbr with ⟨_, hi'eq, _⟩ | ⟨_, hik⟩
                  · simp [rank, hrk, hi'eq]
                  · have hik' : i'.1 ≠ k.1 := by omega
                    simp [rank, hrk, hik']
                · obtain rfl := TowerSym.a.inj heq
                  rcases hbr with ⟨_, hi'eq, hj'⟩ | ⟨hj0, hik⟩
                  · simp only [rank, hi'eq, ↓reduceIte]; omega
                  · have hik' : i'.1 ≠ r.1 := by omega
                    simp [rank, hik', hj0])
    (fun a ha => by cases a <;> [trivial; exact hw _ ha; exact hw _ ha]) trivial hr
  have hrm : rank q ≤ ds[k] := by
    cases q with
    | a0 | pair0 => exact Nat.zero_le _
    | step i j =>
        simp only [rank]; split_ifs with h
        · have : ds[i] = ds[k] := by congr 1; exact Fin.ext h
          exact this ▸ j.isLt
        · exact Nat.zero_le _
  omega

private theorem subseqThm5NFA_B_count_c_le {m_A : ℕ} {es : List ℕ} {e₀ : ℕ} (k : Fin es.length)
    {w : List (TowerSym m_A es.length)} (hw : InGamma5 (k.1 + 1) w) {q qf : B5State es e₀}
    (ha : (subseqThm5NFA_B m_A es e₀).accept qf = true) (hr : (subseqThm5NFA_B m_A es e₀).reaches q w qf) :
    w.count (.c k) ≤ es[k] := by
  let P : TowerSym m_A es.length → Prop := fun a => match a with | .c j => j.1 < k.1 + 1 | _ => True
  let hgood : B5State es e₀ → Prop := fun q => match q with | .step i _ => i.1 ≤ k.1 | .zero _ => True
  let rank : B5State es e₀ → ℕ := fun q => match q with | .step i j => if i.1 = k.1 then j.1 + 1 else 0 | .zero _ => 0
  have hqf_good : hgood qf := by
    cases qf with
    | zero _ => trivial
    | step _ _ => simp [subseqThm5NFA_B] at ha
  have hrk := nfa_count_le_of_rank (subseqThm5NFA_B m_A es e₀) (.c k) P hgood rank (fun q q' a haP hq' hst => by
    cases a with
    | b => cases q with
      | zero _ => cases q' with
        | zero _ => exact ⟨trivial, fun _ => by simp [rank], fun h => by cases h⟩
        | step _ _ => simp [subseqThm5NFA_B] at hst
      | step i j => cases q' with
        | zero _ => simp [subseqThm5NFA_B] at hst
        | step i' j' =>
            rcases (by simpa [subseqThm5NFA_B] using hst : i' = i ∧ j'.1 = j.1) with ⟨hi', hj⟩
            exact ⟨hi' ▸ hq', fun _ => by simp [rank, hi', hj], fun h => by cases h⟩
    | a _ => cases q with
      | zero _ => cases q' with
        | zero _ => exact ⟨trivial, fun _ => by simp [rank], fun h => by cases h⟩
        | step _ _ => simp [subseqThm5NFA_B] at hst
      | step i j => cases q' with
        | zero _ => simp [subseqThm5NFA_B] at hst
        | step i' j' =>
            rcases (by simpa [subseqThm5NFA_B] using hst : i' = i ∧ j'.1 = j.1) with ⟨hi', hj⟩
            exact ⟨hi' ▸ hq', fun _ => by simp [rank, hi', hj], fun h => by cases h⟩
    | c l =>
        have hlle : l.1 ≤ k.1 := Nat.lt_succ_iff.mp haP
        cases q with
        | zero _ => simp [subseqThm5NFA_B] at hst
        | step i j => cases q' with
          | zero _ =>
              rcases (by simpa [subseqThm5NFA_B] using hst : l = i ∧ j.1 = 0 ∧ _) with ⟨rfl, hj0, _⟩
              refine ⟨hlle, fun hne => ?_, fun heq => ?_⟩
              · have : l.1 ≠ k.1 := fun h => hne (by rw [Fin.ext h])
                simp [rank, this]
              · have : l.1 = k.1 := congrArg Fin.val (TowerSym.c.inj heq)
                simp [rank, this, hj0]
          | step i' j' =>
              have hst' := (by simpa [subseqThm5NFA_B] using hst :
                (l.1 < i.1 ∧ i' = i ∧ j'.1 = j.1) ∨
                (l = i ∧ ((0 < j.1 ∧ i' = i ∧ j'.1 + 1 = j.1) ∨ (j.1 = 0 ∧ i'.1 < i.1))))
              rcases hst' with ⟨hli, hi'eq, hj⟩ | ⟨rfl, hbr⟩
              · have hik : i.1 ≤ k.1 := by rw [← hi'eq]; exact hq'
                refine ⟨hik, fun _ => by simp [rank, hi'eq, hj], fun heq => ?_⟩
                exfalso; obtain rfl := TowerSym.c.inj heq; omega
              · refine ⟨hlle, fun hne => ?_, fun heq => ?_⟩
                · have hlk : l.1 ≠ k.1 := fun h => hne (by rw [Fin.ext h])
                  rcases hbr with ⟨_, hi'eq, _⟩ | ⟨_, hik⟩
                  · simp [rank, hlk, hi'eq]
                  · have hik' : i'.1 ≠ k.1 := by omega
                    simp [rank, hlk, hik']
                · obtain rfl := TowerSym.c.inj heq
                  rcases hbr with ⟨_, hi'eq, hj'⟩ | ⟨hj0, hik⟩
                  · simp only [rank, hi'eq, ↓reduceIte]; omega
                  · have hik' : i'.1 ≠ l.1 := by omega
                    simp [rank, hik', hj0])
    (fun a ha => by cases a <;> [trivial; trivial; exact hw _ ha]) hqf_good hr
  have hrm : rank q ≤ es[k] := by
    cases q with
    | zero _ => exact Nat.zero_le _
    | step i j =>
        simp only [rank]; split_ifs with h
        · have : es[i] = es[k] := by congr 1; exact Fin.ext h
          exact this ▸ j.isLt
        · exact Nat.zero_le _
  omega

private theorem noInfTower5 {ds es : List ℕ} {e₀ : ℕ}
    (w : ℕ → List (TowerSym ds.length es.length))
    (h0 : (subseqThm5NFA_A ds es.length).accepts (w 0) ∨ (subseqThm5NFA_B ds.length es e₀).accepts (w 0))
    (ht : ∀ i, w i <+ w (i + 1) ∧
      ((subseqThm5NFA_A ds es.length).accepts (w i) → (subseqThm5NFA_B ds.length es e₀).accepts (w (i + 1))) ∧
      ((subseqThm5NFA_B ds.length es e₀).accepts (w i) → (subseqThm5NFA_A ds es.length).accepts (w (i + 1)))) :
    False := by
  have hdisj : ∀ u, ¬((subseqThm5NFA_A ds es.length).accepts u ∧ (subseqThm5NFA_B ds.length es e₀).accepts u) :=
    subseqThm5_disjoint rfl
  have h_sig0 : ∀ u : ℕ → List (TowerSym ds.length es.length),
      ((subseqThm5NFA_A ds es.length).accepts (u 0) ∨ (subseqThm5NFA_B ds.length es e₀).accepts (u 0)) →
      (∀ i, u i <+ u (i + 1) ∧
        ((subseqThm5NFA_A ds es.length).accepts (u i) → (subseqThm5NFA_B ds.length es e₀).accepts (u (i + 1))) ∧
        ((subseqThm5NFA_B ds.length es e₀).accepts (u i) → (subseqThm5NFA_A ds es.length).accepts (u (i + 1)))) →
      (∀ i, InSigma5 0 (u i)) → False := by
    intro u hu0 hut hsig
    have hB_reach : ∀ v, InSigma5 0 v → ∀ (q q' : B5State es e₀),
        (subseqThm5NFA_B ds.length es e₀).reaches q v q' →
        match q with
        | .step _ _ => ∃ i' j', q' = .step i' j'
        | .zero j => ∃ j', q' = .zero j' ∧ j'.1 = j.1 + v.length := by
      intro v hv q q' hr; induction v generalizing q with
      | nil => rw [RS59NFA.reaches_nil] at hr; subst hr; cases q with
        | step i j => exact ⟨i, j, rfl⟩
        | zero j => exact ⟨j, rfl, by simp⟩
      | cons sym v ih =>
          rw [RS59NFA.reaches_cons] at hr; rcases hr with ⟨q₁, hst, hr1⟩
          have hsym := hv sym List.mem_cons_self
          have hv' : InSigma5 0 v := fun s hs => hv s (List.mem_cons_of_mem _ hs)
          cases sym with
          | a _ | c _ => cases hsym
          | b => cases q with
            | step _ _ => cases q₁ with | zero _ => simp [subseqThm5NFA_B] at hst | step _ _ => exact ih hv' _ hr1
            | zero j => cases q₁ with | step _ _ => simp [subseqThm5NFA_B] at hst | zero j1 =>
                have hj1 : j1.1 = j.1 + 1 := by simpa [subseqThm5NFA_B] using hst
                obtain ⟨j', rfl, heq⟩ := ih hv' _ hr1; exact ⟨j', rfl, by simp; omega⟩
    have hB_len : ∀ v, InSigma5 0 v → (subseqThm5NFA_B ds.length es e₀).accepts v → v.length ≤ e₀ := by
      rintro v hv ⟨q₀, q', hs, hr, ha⟩; have hr' := hB_reach v hv q₀ q' hr
      cases q₀ with
      | step _ _ => obtain ⟨_, _, rfl⟩ := hr'; simp [subseqThm5NFA_B] at ha
      | zero j => have hj0 : j.1 = 0 := by simpa [subseqThm5NFA_B] using hs
                  obtain ⟨j', rfl, heq⟩ := hr'; omega
    have hstrict := inf_tower_strict_len hdisj hu0 hut
    rcases tower_even_or_odd_from hu0 hut (e₀ + 1) with ⟨_, hB⟩ | ⟨hB, _⟩
    · have hlen1 := hstrict.2 (e₀ + 1 + 1); have hlen2 := hB_len _ (hsig _) hB; omega
    · have hlen1 := hstrict.2 (e₀ + 1); have hlen2 := hB_len _ (hsig _) hB; omega
  have hA_a : ∀ (k : Fin ds.length) q₁ q₂,
      (subseqThm5NFA_A ds es.length).step q₁ (.a k) q₂ = true → (subseqThm5NFA_A ds es.length).start q₂ = true := by
    intro k q₁ q₂ hst; cases q₂ with
    | a0 => cases q₁ <;> simp [subseqThm5NFA_A] at hst
    | pair0 | step _ _ => rfl
  have hB_a : ∀ (k : Fin ds.length) q₁ q₂,
      (subseqThm5NFA_B ds.length es e₀).step q₁ (.a k) q₂ = true →
      (subseqThm5NFA_B ds.length es e₀).start q₂ = true := by
    intro k q₁ q₂ hst; cases q₂ with
    | zero j' => cases q₁ with
      | step _ _ => simp [subseqThm5NFA_B] at hst
      | zero _ =>
          have hj0 : j' = 0 := (by simpa [subseqThm5NFA_B] using hst : _ ∧ j' = 0).2
          simp [subseqThm5NFA_B, hj0]
    | step _ _ => rfl
  have hA_c : ∀ (k : Fin es.length) q₁ q₂,
      (subseqThm5NFA_A ds es.length).step q₁ (.c k) q₂ = true → (subseqThm5NFA_A ds es.length).start q₂ = true := by
    intro k q₁ q₂ hst; cases q₂ with
    | a0 => cases q₁ <;> simp [subseqThm5NFA_A] at hst
    | pair0 | step _ _ => rfl
  have hB_c : ∀ (k : Fin es.length) q₁ q₂,
      (subseqThm5NFA_B ds.length es e₀).step q₁ (.c k) q₂ = true →
      (subseqThm5NFA_B ds.length es e₀).start q₂ = true := by
    intro k q₁ q₂ hst; cases q₂ with
    | zero j' => cases q₁ with
      | zero _ => simp [subseqThm5NFA_B] at hst
      | step _ _ =>
          rcases (by simpa [subseqThm5NFA_B] using hst : _ ∧ _ ∧ j' = 0) with ⟨_, _, rfl⟩
          simp [subseqThm5NFA_B]
    | step _ _ => rfl
  have h_sig : ∀ k ≤ ds.length, ∀ u : ℕ → List (TowerSym ds.length es.length),
      ((subseqThm5NFA_A ds es.length).accepts (u 0) ∨ (subseqThm5NFA_B ds.length es e₀).accepts (u 0)) →
      (∀ i, u i <+ u (i + 1) ∧
        ((subseqThm5NFA_A ds es.length).accepts (u i) → (subseqThm5NFA_B ds.length es e₀).accepts (u (i + 1))) ∧
        ((subseqThm5NFA_B ds.length es e₀).accepts (u i) → (subseqThm5NFA_A ds es.length).accepts (u (i + 1)))) →
      (∀ i, InSigma5 k (u i)) → False := by
    intro k hk; induction k with
    | zero => exact h_sig0
    | succ k ih =>
        intro u hu0 hut hsig
        obtain ⟨u', hu'0, hu't, hu'Q⟩ := tower_elim_sym hdisj (P := InSigma5 (k + 1)) (Q := InSigma5 k)
          (.a ⟨k, hk⟩) ds[k]
          (fun w hw ⟨_, qf, _, hr, ha⟩ => by
            cases qf with
            | a0 | step _ _ => simp [subseqThm5NFA_A] at ha
            | pair0 => exact subseqThm5NFA_A_count_a_le ⟨k, hk⟩ hw hr)
          (fun w hw _ s hs => by
            have := hw s hs
            cases s with
            | b => trivial
            | c _ => exact this
            | a r =>
                dsimp only [InSigma5] at this ⊢
                have hne : r ≠ ⟨k, hk⟩ := fun heq => by subst heq; have := List.count_pos_iff.mpr hs; omega
                have : r.1 ≠ k := fun h => hne (Fin.ext h); omega)
          (fun p s _ hK => nfa_suffix_after_start_step _ _ (hA_a ⟨k, hk⟩) hK)
          (fun p s _ hL => nfa_suffix_after_start_step _ _ (hB_a ⟨k, hk⟩) hL)
          (fun p s hp _ sym hs => by
            have := hp sym (by simp [hs])
            cases sym with
            | b => trivial
            | c _ => exact this
            | a r =>
                dsimp only [InSigma5] at this ⊢
                have hne : r ≠ ⟨k, hk⟩ := fun heq => by subst heq; have := List.count_pos_iff.mpr hs; omega
                have : r.1 ≠ k := fun h => hne (Fin.ext h); omega)
          hu0 hut hsig
        exact ih (Nat.le_of_lt hk) u' hu'0 hu't hu'Q
  have h_gam : ∀ k ≤ es.length, ∀ u : ℕ → List (TowerSym ds.length es.length),
      ((subseqThm5NFA_A ds es.length).accepts (u 0) ∨ (subseqThm5NFA_B ds.length es e₀).accepts (u 0)) →
      (∀ i, u i <+ u (i + 1) ∧
        ((subseqThm5NFA_A ds es.length).accepts (u i) → (subseqThm5NFA_B ds.length es e₀).accepts (u (i + 1))) ∧
        ((subseqThm5NFA_B ds.length es e₀).accepts (u i) → (subseqThm5NFA_A ds es.length).accepts (u (i + 1)))) →
      (∀ i, InGamma5 k (u i)) → False := by
    intro k hk; induction k with
    | zero =>
        intro u hu0 hut hgam
        exact h_sig ds.length (le_refl _) u hu0 hut fun i sym hs => by
          have := hgam i sym hs; cases sym with | b => trivial | a r => exact r.isLt | c _ => cases this
    | succ k ih =>
        intro u hu0 hut hgam
        obtain ⟨u', hu'0, hu't, hu'Q⟩ := tower_elim_sym (K := (subseqThm5NFA_B ds.length es e₀).accepts)
          (L := (subseqThm5NFA_A ds es.length).accepts) (fun x hx => hdisj x ⟨hx.2, hx.1⟩)
          (P := InGamma5 (k + 1)) (Q := InGamma5 k) (.c ⟨k, hk⟩) es[k]
          (fun w hw ⟨_, qf, _, hr, ha⟩ => subseqThm5NFA_B_count_c_le ⟨k, hk⟩ hw ha hr)
          (fun w hw _ s hs => by
            have := hw s hs
            cases s with
            | b | a _ => trivial
            | c r =>
                dsimp only [InGamma5] at this ⊢
                have hne : r ≠ ⟨k, hk⟩ := fun heq => by subst heq; have := List.count_pos_iff.mpr hs; omega
                have : r.1 ≠ k := fun h => hne (Fin.ext h); omega)
          (fun p s _ hB => nfa_suffix_after_start_step _ _ (hB_c ⟨k, hk⟩) hB)
          (fun p s _ hA => nfa_suffix_after_start_step _ _ (hA_c ⟨k, hk⟩) hA)
          (fun p s hp _ sym hs => by
            have := hp sym (by simp [hs])
            cases sym with
            | b | a _ => trivial
            | c r =>
                dsimp only [InGamma5] at this ⊢
                have hne : r ≠ ⟨k, hk⟩ := fun heq => by subst heq; have := List.count_pos_iff.mpr hs; omega
                have : r.1 ≠ k := fun h => hne (Fin.ext h); omega)
          (hu0.elim Or.inr Or.inl) (fun i => ⟨(hut i).1, (hut i).2.2, (hut i).2.1⟩) hgam
        exact ih (Nat.le_of_lt hk) u' (hu'0.elim Or.inr Or.inl)
          (fun i => ⟨(hu't i).1, (hu't i).2.2, (hu't i).2.1⟩) hu'Q
  exact h_gam es.length (le_refl _) w h0 ht fun _ sym _ => by cases sym with | c r => exact r.isLt | _ => trivial

/-- Base word `u_{m_A + m_B} b` of Theorem 5. -/
def thm5BaseWord (ds es : List ℕ) (e₀ : ℕ) : List (TowerSym ds.length es.length) :=
  uB5 ds es e₀ es.length ++ [TowerSym.b]

/-- Explicit tower of height `(e₀ + 1) * ∏(d_i + 1) * ∏(e_j + 1) + 2` for Theorem 5. -/
def thm5TowerWords (ds es : List ℕ) (e₀ : ℕ) (hmA : 1 ≤ ds.length) :
    List (List (TowerSym ds.length es.length)) :=
  (List.range ((thm5BaseWord ds es e₀).length + 1)).map (fun i => (thm5BaseWord ds es e₀).take i) ++
    [uB5 ds es e₀ es.length ++ [TowerSym.a ⟨0, hmA⟩, TowerSym.b]]

/-- **Theorem 5** (Holub–Masopust–Thomazo 2019, `Theorem 5`): General finite subsequence tower
lower bound `(e₀ + 1) * ∏(d_i + 1) * ∏(e_j + 1) + 2` without infinite towers. -/
theorem holubMT19_theorem5 (ds es : List ℕ) (e₀ : ℕ) (hmA : 1 ≤ ds.length)
    (hds : ∀ d ∈ ds, 1 ≤ d) (hes : ∀ e ∈ es, 1 ≤ e) (he_pos : 1 ≤ e₀) (he_odd : e₀ % 2 = 1) :
    Fintype.card (A5State ds) = natSum ds + 2 ∧
    Fintype.card (B5State es e₀) = natSum es + e₀ + 1 ∧
    Fintype.card (TowerSym ds.length es.length) = ds.length + es.length + 1 ∧
    (∃ ws : List (List (TowerSym ds.length es.length)),
      IsSubseqTower (subseqThm5NFA_A ds es.length).accepts (subseqThm5NFA_B ds.length es e₀).accepts ws ∧
      ws.length = (e₀ + 1) * natProd (ds.map (· + 1)) * natProd (es.map (· + 1)) + 2) ∧
    ¬ HasInfSubseqTower (subseqThm5NFA_A ds es.length).accepts (subseqThm5NFA_B ds.length es e₀).accepts := by
  obtain ⟨_, halt, hA_uB, hB_uB, q_full, hqf_loc, hqf_reach⟩ :=
    uB5_eval_inv hds hes he_pos he_odd es.length (le_refl _)
  have hdisj := subseqThm5_disjoint (ds := ds) (es := es) (e₀ := e₀) rfl
  have hlen_uB := uB5_length ds es e₀ es.length (le_refl _); simp only [List.take_length] at hlen_uB
  have hlen_base : (thm5BaseWord ds es e₀).length =
      (e₀ + 1) * natProd (ds.map (· + 1)) * natProd (es.map (· + 1)) := by simp [thm5BaseWord, hlen_uB]
  have hdrop : ∃ w_drop, uB5 ds es e₀ es.length = w_drop ++ [.b] ∧
      w_drop <+: uB5 ds es e₀ es.length ∧ trailingB5 w_drop = e₀ - 1 := by
    obtain ⟨u, sym, hu⟩ : ∃ u sym, uB5 ds es e₀ es.length = u ++ [sym] := by
      cases hrev : (uB5 ds es e₀ es.length).reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) halt.2.1
      | cons sym u => exact ⟨u.reverse, sym, by have := congrArg List.reverse hrev; simpa using this⟩
    have htb := halt.1; rw [hu] at htb
    cases sym with
    | a _ => rw [trailingB5_append_a] at htb; omega
    | c _ => rw [trailingB5_append_c] at htb; omega
    | b => rw [trailingB5_append_b] at htb; exact ⟨u, hu, ⟨[.b], hu.symm⟩, by omega⟩
  obtain ⟨w_drop, hw_eq, hw_pref, htb_drop⟩ := hdrop
  have hbase_accA : (subseqThm5NFA_A ds es.length).accepts (thm5BaseWord ds es e₀) := by
    obtain ⟨t, ht_start, ht_reach⟩ := hA_uB w_drop hw_pref (by rw [htb_drop]; omega)
    refine ⟨t, .pair0, ht_start, ?_, rfl⟩
    rw [thm5BaseWord, hw_eq, List.append_assoc, nfa_reaches_append]; refine ⟨.pair0, ht_reach, ?_⟩
    change (subseqThm5NFA_A ds es.length).reaches .pair0 [.b, .b] .pair0
    rw [RS59NFA.reaches_cons]; refine ⟨.a0, by simp [subseqThm5NFA_A], ?_⟩
    rw [RS59NFA.reaches_cons]; exact ⟨.pair0, by simp [subseqThm5NFA_A], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
  have hlast_accB :
      (subseqThm5NFA_B ds.length es e₀).accepts (uB5 ds es e₀ es.length ++ [.a ⟨0, hmA⟩, .b]) := by
    have hqf_s : (subseqThm5NFA_B ds.length es e₀).start q_full = true := by
      rcases hqf_loc with rfl | ⟨_, _, rfl, _⟩ <;> simp [subseqThm5NFA_B]
    refine ⟨q_full, .zero ⟨1, by omega⟩, hqf_s, ?_, by simp [subseqThm5NFA_B]⟩
    rw [show uB5 ds es e₀ es.length ++ [TowerSym.a ⟨0, hmA⟩, TowerSym.b] =
        (uB5 ds es e₀ es.length ++ [.a ⟨0, hmA⟩]) ++ [.b] from by rw [List.append_assoc]; rfl,
      nfa_reaches_append]
    refine ⟨.zero ⟨0, Nat.succ_pos _⟩,
      (nfa_reaches_append _).mpr ⟨.zero ⟨e₀, Nat.lt_succ_self _⟩, hqf_reach, ?_⟩, ?_⟩
    · rw [RS59NFA.reaches_cons]
      exact ⟨.zero ⟨0, Nat.succ_pos _⟩, by simp [subseqThm5NFA_B], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
    · rw [RS59NFA.reaches_cons]
      exact ⟨.zero ⟨1, by omega⟩, by simp [subseqThm5NFA_B], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩
  refine ⟨card_a5State ds, card_b5State es e₀, card_towerSym _ _,
    ⟨thm5TowerWords ds es e₀ hmA, ?_, by simp [thm5TowerWords, hlen_base]⟩,
    fun ⟨w, h0, ht⟩ => noInfTower5 w h0 ht⟩
  have htb_take_base : ∀ i ≤ (uB5 ds es e₀ es.length).length,
      (thm5BaseWord ds es e₀).take i = (uB5 ds es e₀ es.length).take i := fun i hi => by
    rw [thm5BaseWord, List.take_append_of_le_length hi]
  have hacc_prefix : ∀ i ≤ (thm5BaseWord ds es e₀).length,
      (trailingB5 ((thm5BaseWord ds es e₀).take i) % 2 = 0 →
        (subseqThm5NFA_A ds es.length).accepts ((thm5BaseWord ds es e₀).take i)) ∧
      (trailingB5 ((thm5BaseWord ds es e₀).take i) % 2 = 1 →
        (subseqThm5NFA_B ds.length es e₀).accepts ((thm5BaseWord ds es e₀).take i)) := by
    intro i hi; by_cases hi_u : i ≤ (uB5 ds es e₀ es.length).length
    · rw [htb_take_base i hi_u]; constructor
      · intro hev; obtain ⟨q, hqs, hqr⟩ := hA_uB _ (List.take_prefix _ _) hev; exact ⟨q, .pair0, hqs, hqr, rfl⟩
      · intro hodd; obtain ⟨q, j_odd, hqloc, hj_odd, hqr⟩ := hB_uB _ (List.take_prefix _ _) hodd
        have hqs : (subseqThm5NFA_B ds.length es e₀).start q = true := by
          rcases hqloc with rfl | ⟨_, _, rfl, _⟩ <;> simp [subseqThm5NFA_B]
        exact ⟨q, .zero j_odd, hqs, hqr, by simpa [subseqThm5NFA_B] using hj_odd⟩
    · have hi_eq : i = (thm5BaseWord ds es e₀).length := by
        simp only [thm5BaseWord, List.length_append, List.length_singleton] at hi; omega
      rw [hi_eq, List.take_length]; refine ⟨fun _ => hbase_accA, fun hodd => ?_⟩
      simp [thm5BaseWord, trailingB5_append_b, halt.1] at hodd; omega
  have hflip : ∀ i < (thm5BaseWord ds es e₀).length,
      trailingB5 ((thm5BaseWord ds es e₀).take (i + 1)) % 2 ≠ trailingB5 ((thm5BaseWord ds es e₀).take i) % 2 := by
    intro i hi
    have hi_u : i ≤ (uB5 ds es e₀ es.length).length := by
      simp only [thm5BaseWord, List.length_append, List.length_singleton] at hi; omega
    by_cases hi_lt : i < (uB5 ds es e₀ es.length).length
    · rw [htb_take_base (i + 1) hi_lt, htb_take_base i (Nat.le_of_lt hi_lt)]; exact (halt.2.2 i hi_lt).1
    · obtain rfl : i = (uB5 ds es e₀ es.length).length := by omega
      rw [htb_take_base _ (le_refl _), List.take_length, thm5BaseWord, List.take_of_length_le (by simp)]
      simp [trailingB5_append_b, halt.1]; omega
  refine ⟨fun hne => ?_, fun i hi => ?_⟩
  · simp only [thm5TowerWords, List.head_append_of_ne_nil (by simp :
      (List.range ((thm5BaseWord ds es e₀).length + 1)).map (fun i => (thm5BaseWord ds es e₀).take i) ≠ []),
      List.head_map, List.head_range]; exact Or.inl ((hacc_prefix 0 (Nat.zero_le _)).1 (by simp))
  · have hi_le : i ≤ (thm5BaseWord ds es e₀).length := by simp [thm5TowerWords] at hi; omega
    by_cases hi_lt : i < (thm5BaseWord ds es e₀).length
    · have h1 : ∀ k (hk : k < (thm5BaseWord ds es e₀).length + 1) (hk' : k < (thm5TowerWords ds es e₀ hmA).length),
          (thm5TowerWords ds es e₀ hmA)[k]'hk' = ((List.range ((thm5BaseWord ds es e₀).length + 1)).map
            (fun j => (thm5BaseWord ds es e₀).take j) ++
            [uB5 ds es e₀ es.length ++ [.a ⟨0, hmA⟩, .b]])[k]'(by simp; omega) := fun _ _ _ => rfl
      have hgi : (thm5TowerWords ds es e₀ hmA)[i] = (thm5BaseWord ds es e₀).take i :=
        (h1 i (by omega) (by omega)).trans (by rw [List.getElem_append_left (by simp; omega)]; simp)
      have hgi1 : (thm5TowerWords ds es e₀ hmA)[i + 1] = (thm5BaseWord ds es e₀).take (i + 1) :=
        (h1 (i + 1) (by omega) hi).trans (by rw [List.getElem_append_left (by simp; omega)]; simp)
      rw [hgi, hgi1]; have hf := hflip i hi_lt
      have h0 := hacc_prefix i (Nat.le_of_lt hi_lt); have h1 := hacc_prefix (i + 1) (by omega)
      refine ⟨List.IsPrefix.sublist ⟨((thm5BaseWord ds es e₀).drop i).take 1, ?_⟩, fun hA => ?_, fun hB => ?_⟩
      · have ht := List.take_append_drop i ((thm5BaseWord ds es e₀).take (i + 1))
        rwa [List.take_take, Nat.min_eq_left (Nat.le_succ i), List.drop_take, show i + 1 - i = 1 by omega] at ht
      · exact h1.2 (by by_contra hno; exact hdisj _ ⟨hA, h0.2 (by omega)⟩)
      · exact h1.1 (by by_contra hno; exact hdisj _ ⟨h0.1 (by omega), hB⟩)
    · obtain rfl : i = (thm5BaseWord ds es e₀).length := by omega
      have hgi : (thm5TowerWords ds es e₀ hmA)[(thm5BaseWord ds es e₀).length] = thm5BaseWord ds es e₀ := by
        simp [thm5TowerWords, List.getElem_append_left]
      have hgi1 : (thm5TowerWords ds es e₀ hmA)[(thm5BaseWord ds es e₀).length + 1] =
          uB5 ds es e₀ es.length ++ [.a ⟨0, hmA⟩, .b] := by simp [thm5TowerWords, List.getElem_append_right]
      rw [hgi, hgi1]; exact ⟨by rw [thm5BaseWord]; exact List.Sublist.append_left (by simp) _, fun _ => hlast_accB,
        fun hB => absurd ⟨hbase_accA, hB⟩ (hdisj _)⟩

/-- **Corollary 6** (Holub–Masopust–Thomazo 2019, `Corollary 6`): With `m_B = 0`, the second
automaton determinizes to an `(e₀ + 1)`-state `PartialDFA` achieving `(e₀ + 1) * ∏(d_i + 1) + 2`. -/
theorem holubMT19_corollary6 (ds : List ℕ) (e₀ : ℕ) (hmA : 1 ≤ ds.length)
    (hds : ∀ d ∈ ds, 1 ≤ d) (he_pos : 1 ≤ e₀) (he_odd : e₀ % 2 = 1) :
    Fintype.card (A5State ds) = natSum ds + 2 ∧ Fintype.card (Fin (e₀ + 1)) = e₀ + 1 ∧
    Fintype.card (TowerSym ds.length 0) = ds.length + 1 ∧
    (∃ ws : List (List (TowerSym ds.length 0)),
      IsSubseqTower (subseqThm5NFA_A ds 0).accepts (subseqThm5DFA_B ds.length e₀).accepts ws ∧
      ws.length = (e₀ + 1) * natProd (ds.map (· + 1)) + 2) ∧
    ¬ HasInfSubseqTower (subseqThm5NFA_A ds 0).accepts (subseqThm5DFA_B ds.length e₀).accepts := by
  obtain ⟨hQ1, _, hSig, ⟨ws, htw, hlen⟩, hno⟩ := holubMT19_theorem5 ds [] e₀ hmA hds (by simp) he_pos he_odd
  have heq : (subseqThm5DFA_B ds.length e₀).accepts = (subseqThm5NFA_B ds.length [] e₀).accepts := by
    funext w; exact propext (subseqThm5DFA_B_accepts_iff ds.length e₀ w)
  refine ⟨hQ1, by simp, by simp, ⟨ws, heq ▸ htw, by simpa [natProd] using hlen⟩, heq ▸ hno⟩

/-- **Corollary 7** (Holub–Masopust–Thomazo 2019, `Corollary 7`): For fixed alphabet size `k ≥ 2`
and `n ≥ 2 * k`, an NFA and `PartialDFA` of at most `n` states achieve height `≥ n^k / (2k)^k`. -/
theorem holubMT19_corollary7 (k n : ℕ) (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    let m := k - 1; let ds := List.replicate m ((n - 2) / m)
    let e₀ := if (n - 1) % 2 = 1 then n - 1 else n - 2
    Fintype.card (A5State ds) ≤ n ∧ Fintype.card (Fin (e₀ + 1)) ≤ n ∧
    Fintype.card (TowerSym ds.length 0) = k ∧
    (∃ ws : List (List (TowerSym ds.length 0)),
      IsSubseqTower (subseqThm5NFA_A ds 0).accepts (subseqThm5DFA_B ds.length e₀).accepts ws ∧
      n ^ k ≤ (2 * k) ^ k * ws.length) ∧
    ¬ HasInfSubseqTower (subseqThm5NFA_A ds 0).accepts (subseqThm5DFA_B ds.length e₀).accepts := by
  intro m ds e₀; have hm : 1 ≤ m := by omega
  have hsum_rep : ∀ (c x : ℕ), natSum (List.replicate c x) = c * x := fun c x => by
    induction c with | zero => simp [natSum] | succ _ ih => simp only [List.replicate_succ, natSum, ih]; ring
  have hq_le : (n - 2) / m ≥ 2 := (Nat.le_div_iff_mul_le hm).mpr (by rw [show m = k - 1 from rfl]; omega)
  have hds : ∀ d ∈ ds, 1 ≤ d := fun d hd => by obtain rfl : d = (n - 2) / m := (List.mem_replicate.mp hd).2; omega
  have he_pos : 1 ≤ e₀ := by dsimp [e₀]; split_ifs <;> omega
  have he_odd : e₀ % 2 = 1 := by dsimp [e₀]; split_ifs with h <;> omega
  obtain ⟨hQ1, hQ2, hSig, ⟨ws, htw, hlen⟩, hno⟩ :=
    holubMT19_corollary6 ds e₀ (by simp [ds, List.length_replicate, hm]) hds he_pos he_odd
  refine ⟨by rw [hQ1]; dsimp [ds]; rw [hsum_rep]; have := Nat.mul_div_le (n - 2) m; omega,
    by rw [hQ2]; dsimp [e₀]; split_ifs <;> omega, by rw [hSig]; simp [ds, m]; omega, ⟨ws, htw, ?_⟩, hno⟩
  have hdiv_lt : n - 1 ≤ m * ((n - 2) / m + 1) := by
    have hlt : n - 2 < (n - 2) / m * m + m := Nat.lt_div_mul_add hm
    rw [Nat.mul_comm] at hlt; rw [Nat.mul_add, Nat.mul_one]; omega
  have hnm1 : n = (n - 1) + 1 := by omega
  have hk2 : 2 ≤ k := by omega
  have hn_e : n ≤ (2 * k) * (e₀ + 1) := by nlinarith [show n - 1 ≤ 2 * (e₀ + 1) by dsimp [e₀]; split_ifs <;> omega]
  have hn_q : n ≤ (2 * k) * ((n - 2) / m + 1) := by nlinarith [show 2 * m ≤ 2 * k by omega]
  have hpow_m : n ^ m ≤ (2 * k) ^ m * natProd (ds.map (· + 1)) := by
    have hlb := pow_le_natProd_succ (xs := ds) (c := (n - 2) / m) fun d hd => by
      obtain rfl := (List.mem_replicate.mp hd).2; exact le_refl _
    simp only [ds, List.length_replicate] at hlb
    calc n ^ m ≤ ((2 * k) * ((n - 2) / m + 1)) ^ m := Nat.pow_le_pow_left hn_q m
      _ = (2 * k) ^ m * ((n - 2) / m + 1) ^ m := Nat.mul_pow _ _ _
      _ ≤ (2 * k) ^ m * natProd (ds.map (· + 1)) := Nat.mul_le_mul_left _ hlb
  have hk_eq : m + 1 = k := by omega
  calc n ^ k = n * n ^ m := by rw [← hk_eq, Nat.pow_succ']
    _ ≤ ((2 * k) * (e₀ + 1)) * ((2 * k) ^ m * natProd (ds.map (· + 1))) := Nat.mul_le_mul hn_e hpow_m
    _ = (2 * k) ^ k * ((e₀ + 1) * natProd (ds.map (· + 1))) := by rw [← hk_eq, Nat.pow_succ']; ring
    _ ≤ (2 * k) ^ k * ws.length := by rw [hlen]; exact Nat.mul_le_mul_left _ (by omega)

/-- **Corollary 8** (Holub–Masopust–Thomazo 2019, `Corollary 8`): For `n ≥ 3`, two `n`-state NFAs
over `2n - 3` letters achieve height `2^(2n - 3) + 2` with no infinite tower. -/
theorem holubMT19_corollary8 (n : ℕ) (hn : 3 ≤ n) :
    let ds := List.replicate (n - 2) 1; let es := List.replicate (n - 2) 1
    Fintype.card (A5State ds) = n ∧ Fintype.card (B5State es 1) = n ∧
    Fintype.card (TowerSym ds.length es.length) = 2 * n - 3 ∧
    (∃ ws : List (List (TowerSym ds.length es.length)),
      IsSubseqTower (subseqThm5NFA_A ds es.length).accepts (subseqThm5NFA_B ds.length es 1).accepts ws ∧
      ws.length = 2 ^ (2 * n - 3) + 2) ∧
    ¬ HasInfSubseqTower (subseqThm5NFA_A ds es.length).accepts (subseqThm5NFA_B ds.length es 1).accepts := by
  intro ds es; have hm : 1 ≤ ds.length := by simp [ds]; omega
  have hsum : ∀ c, natSum (List.replicate c 1) = c := fun c => by
    induction c with | zero => rfl | succ _ ih => simp only [List.replicate_succ, natSum, ih]; omega
  have hprod2 : ∀ c, natProd ((List.replicate c 1).map (· + 1)) = 2 ^ c := fun c => by
    induction c with
    | zero => rfl | succ _ ih => simp only [List.replicate_succ, List.map_cons, natProd, ih, Nat.pow_succ']
  obtain ⟨hQ1, hQ2, hSig, ⟨ws, htw, hlen⟩, hno⟩ := holubMT19_theorem5 ds es 1 hm
    (fun d hd => by obtain rfl := (List.mem_replicate.mp hd).2; exact le_refl 1)
    (fun e he => by obtain rfl := (List.mem_replicate.mp he).2; exact le_refl 1) (le_refl 1) rfl
  refine ⟨by rw [hQ1]; simp [ds, hsum]; omega, by rw [hQ2]; simp [es, hsum]; omega,
    by rw [hSig]; simp [ds, es]; omega, ⟨ws, htw, ?_⟩, hno⟩
  rw [hlen]; simp only [ds, es, hprod2, show (1 + 1) * 2 ^ (n - 2) * 2 ^ (n - 2) = 2 ^ (2 * n - 3) by
    rw [show 1 + 1 = 2 ^ 1 by rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega]

/-! ### Section 3: Exponential Subsequence Tower Lower Bound for DFAs (Theorem 12) -/
/-- Alphabet for Theorem 12 (`none` represents `b`, `some (i, j)` represents `a_{i,j}`). -/
abbrev Sym12 (n : Nat) : Type := Option (Fin (n + 1) × Fin (n + 1))
private def f12 (n k : Nat) : Fin (n + 1) := ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
private lemma f12_val {n k : Nat} (hk : k ≤ n) : (f12 n k).val = k := Nat.mod_eq_of_lt (by omega)
/-- Letter `a_{i,j}` in `Sym12 n`, reducing indices modulo `n + 1`. -/
def sym12A (n i j : Nat) : Sym12 n := some (f12 n i, f12 n j)
/-- Partial `(n + 1)`-state DFA `A_n` from Holub-Masopust-Thomazo Theorem 12. -/
def partialDFA12A (n : Nat) : PartialDFA (Fin (n + 1)) (Sym12 n) where
  start := f12 n n; accept q := decide (q.val = 0); step q sym := if q.val = 0 then none else match sym with
    | none => some q | some (i, j) => if j.val < q.val then (if i.val = q.val then some j else some q) else none
/-- Total `(n + 2)`-state DFA `A_n` obtained by completing `partialDFA12A n`. -/
def dfa12A (n : Nat) : RS59DFA (Option (Fin (n + 1))) (Sym12 n) := (partialDFA12A n).toTotalRS59DFA
/-- Two-state total DFA `B_n` accepting words ending in `b` (`none`). -/
def dfa12B (n : Nat) : RS59DFA Bool (Sym12 n) := { start := false, step := fun _ s => s == none, accept := id }
private lemma evalFrom12_cons (n : Nat) (q : Fin (n + 1)) (x : Sym12 n) (xs : List (Sym12 n)) :
    (partialDFA12A n).evalFrom? (some q) (x :: xs) =
      (partialDFA12A n).evalFrom? ((partialDFA12A n).step q x) xs := by simp [PartialDFA.evalFrom?]
private lemma evalFrom12_append (n : Nat) (s : Option (Fin (n + 1))) (u v : List (Sym12 n)) :
    (partialDFA12A n).evalFrom? s (u ++ v) = (partialDFA12A n).evalFrom? ((partialDFA12A n).evalFrom? s u) v := by
  induction u generalizing s with | nil => cases s <;> simp [PartialDFA.evalFrom?] | cons _ _ ih =>
    cases s with | none => simp | some _ => rw [List.cons_append, evalFrom12_cons]; exact ih _
private lemma step12_sym {n q r s : Nat} (hq : 1 ≤ q) (hqn : q ≤ n) (hrn : r ≤ n) (hsq : s < q) :
    (partialDFA12A n).step (f12 n q) (sym12A n r s) = some (f12 n (if r = q then s else q)) := by
  dsimp only [partialDFA12A, sym12A]; rw [f12_val hqn, f12_val hrn, f12_val (by omega : s ≤ n)]
  by_cases h : r = q <;> simp [h, hsq, show q ≠ 0 by omega]
private lemma dfa12B_accepts_iff (n : Nat) (w : List (Sym12 n)) : (dfa12B n).accepts w ↔ w.getLast? = some none := by
  have h : ∀ s u, (dfa12B n).evalFrom s u = true ↔ (u = [] ∧ s = true) ∨ u.getLast? = some none := fun s u => by
    induction u generalizing s with | nil => simp [RS59DFA.evalFrom] | cons _ xs ih =>
      cases xs with | nil => simp [RS59DFA.evalFrom, dfa12B] | cons _ _ => exact (ih _).trans (by simp)
  exact (h false w).trans (by simp)
private lemma log2_bounds (i k : Nat) (hi : 2 ≤ i) (hik : i < 2 ^ k) :
    1 ≤ i.log2 ∧ i.log2 < k ∧ 2 ^ i.log2 ≤ i ∧ i < 2 ^ (i.log2 + 1) ∧ i - 2 ^ i.log2 < 2 ^ i.log2 := by
  have h : 2 ^ i.log2 ≤ i ∧ i < 2 ^ (i.log2 + 1) := (Nat.log2_eq_iff (by omega)).mp rfl
  exact ⟨Nat.le_of_not_lt fun h0 => by simp [Nat.lt_one_iff.mp h0] at h; omega, Nat.lt_of_not_ge fun hk => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; omega, h.1, h.2, by rw [Nat.pow_succ] at h; omega⟩
/-- Inductive witness family `w_k(i)` for Holub-Masopust-Thomazo Theorem 12. -/
def w12 (n k i : Nat) : List (Sym12 n) :=
  if _ : i = 0 then [sym12A n k 0] else if _ : i = 1 then [sym12A n k 0, none]
  else sym12A n k i.log2 :: (w12 n k (2 ^ i.log2 - 1) ++ w12 n i.log2 (i - 2 ^ i.log2))
termination_by i
decreasing_by all_goals have := (Nat.log2_eq_iff (by omega)).mp rfl; have := Nat.one_le_pow i.log2 2 (by decide); omega
private lemma w12_zero (n k : Nat) : w12 n k 0 = [sym12A n k 0] := by conv_lhs => rw [w12]; simp
private lemma w12_one (n k : Nat) : w12 n k 1 = [sym12A n k 0, none] := by conv_lhs => rw [w12]; simp
private lemma w12_succ2_eq (n k i : Nat) (hi : 2 ≤ i) : w12 n k i = sym12A n k i.log2 :: (w12 n k (2 ^ i.log2 - 1) ++
    w12 n i.log2 (i - 2 ^ i.log2)) := by conv_lhs => rw [w12]; simp [show i ≠ 0 by omega, show i ≠ 1 by omega]
private lemma w12_stay (n k p i : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n) (hik : i < 2 ^ k)
    (hrel : k < p ∨ (p < k ∧ i < 2 ^ p)) :
    (partialDFA12A n).evalFrom? (some (f12 n p)) (w12 n k i) = some (f12 n p) := by
  induction i using Nat.strong_induction_on generalizing k with | h i ih =>
    have hkp : k ≠ p := by rcases hrel with h | ⟨h, _⟩ <;> omega
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · rw [w12_zero, evalFrom12_cons, step12_sym hp1 hpn hkn hp1]; simp [hkp, PartialDFA.evalFrom?]
    · rw [w12_one, evalFrom12_cons, step12_sym hp1 hpn hkn hp1]
      simp only [hkp, ↓reduceIte, evalFrom12_cons]; dsimp only [partialDFA12A]; simp [f12_val hpn, show p ≠ 0 by omega]
    · rcases log2_bounds i k hi2 hik with ⟨hm1, _, hle, _, hsub⟩
      have hmp : i.log2 < p := by rcases hrel with h | ⟨_, hip⟩; omega; exact (log2_bounds i p hi2 hip).2.1
      have := Nat.one_le_pow i.log2 2 (by decide)
      rw [w12_succ2_eq n k i hi2, evalFrom12_cons, step12_sym hp1 hpn hkn hmp]
      simp only [hkp, ↓reduceIte, evalFrom12_append]
      rw [ih _ (by omega) k hk hkn (by omega) (hrel.elim Or.inl fun ⟨h, _⟩ => Or.inr ⟨h,
        by have := Nat.pow_le_pow_right (by decide : 0 < 2) hmp; omega⟩)]
      exact ih _ (by omega) i.log2 hm1 (by omega) hsub (Or.inl hmp)
private lemma w12_eval_A (n k i : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) (hik : i < 2 ^ k) (hev : i % 2 = 0) :
    (partialDFA12A n).evalFrom? (some (f12 n k)) (w12 n k i) = some 0 := by
  induction i using Nat.strong_induction_on generalizing k with | h i ih =>
    rcases (by omega : i = 0 ∨ 2 ≤ i) with rfl | hi2
    · rw [w12_zero, evalFrom12_cons, step12_sym hk hkn hkn hk]; simp [PartialDFA.evalFrom?, f12]
    · rcases log2_bounds i k hi2 hik with ⟨hm1, hmk, hle, _, hsub⟩; have := Nat.one_le_pow i.log2 2 (by decide)
      rw [w12_succ2_eq n k i hi2, evalFrom12_cons, step12_sym hk hkn hkn hmk]; simp only [↓reduceIte, evalFrom12_append]
      rw [w12_stay n k i.log2 (2 ^ i.log2 - 1) hk hkn hm1 (by omega) (by omega) (Or.inr ⟨hmk, by omega⟩)]
      exact ih _ (by omega) i.log2 hm1 (by omega) hsub (by rw [← Nat.succ_pred_eq_of_pos hm1, Nat.pow_succ] at *; omega)
private lemma w12_getLast (n k i : Nat) (hk : 1 ≤ k) (hik : i < 2 ^ k) (hodd : i % 2 = 1) :
    (w12 n k i).getLast? = some none := by
  induction i using Nat.strong_induction_on generalizing k with | h i ih =>
    rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi2; · rw [w12_one]; rfl
    rcases log2_bounds i k hi2 hik with ⟨hm1, _, hle, _, hsub⟩; have := Nat.one_le_pow i.log2 2 (by decide)
    have h := ih _ (by omega) i.log2 hm1 hsub (by rw [← Nat.succ_pred_eq_of_pos hm1, Nat.pow_succ] at *; omega)
    rwa [w12_succ2_eq n k i hi2, ← List.cons_append, List.getLast?_append_of_ne_nil _ (fun e => by simp [e] at h)]
private lemma w12_sublist (n k i : Nat) (hk : 1 ≤ k) (hik : i + 1 < 2 ^ k) : w12 n k i <+ w12 n k (i + 1) := by
  induction i using Nat.strong_induction_on generalizing k with | h i ih =>
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · rw [w12_zero, w12_one]; simp
    · rw [w12_succ2_eq n k 2 (by omega), show (2 : Nat).log2 = 1 from rfl, Nat.pow_one]
      exact .cons _ (List.sublist_append_left _ _)
    · rcases log2_bounds i k hi2 (by omega) with ⟨hm1, _, hle, _, _⟩; have := Nat.one_le_pow i.log2 2 (by decide)
      by_cases hlt1 : i + 1 < 2 ^ (i.log2 + 1)
      · rw [w12_succ2_eq n k i hi2, w12_succ2_eq n k (i + 1) (by omega),
          (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, hlt1⟩]
        exact .cons_cons _ (.append_left (by
          rw [show i + 1 - 2 ^ i.log2 = (i - 2 ^ i.log2) + 1 by omega]; exact ih _ (by omega) i.log2 hm1 (by omega)) _)
      · have heq : i + 1 = 2 ^ (i.log2 + 1) := by omega
        have hlog1 : (i + 1).log2 = i.log2 + 1 := by
          rw [heq]; exact (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr
            ⟨le_rfl, Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)⟩
        rw [w12_succ2_eq n k (i + 1) (by omega), hlog1, heq, Nat.sub_self, ← heq, Nat.add_sub_cancel]
        exact .cons _ (List.sublist_append_left _ _)
private lemma tower12_mid {α : Type*} {c b₀ : α} {s₁ v p₂ s₂ : List α} (h1 : c :: s₁ <+ v)
    (h2 : v <+ p₂ ++ c :: s₂) (hp₂ : c ∉ p₂) (hs₂ : c ∉ s₂) (hl : v.getLast? = some b₀) (hc : c ≠ b₀) :
    ∃ ms, s₁ <+ ms ∧ ms <+ s₂ ∧ ms.getLast? = some b₀ := by
  have ts : ∀ {b₁ a₂ : List α}, c :: b₁ <+ a₂ ++ c :: s₂ → c ∉ a₂ → b₁ <+ s₂ := fun {b₁ a₂} h ha => by
    induction a₂ with
    | nil => cases h with | cons _ h' => exact absurd (h'.mem List.mem_cons_self) hs₂ | cons_cons _ h' => exact h'
    | cons _ _ ih => cases h with
      | cons _ h' => exact ih h' fun m => ha (List.mem_cons_of_mem _ m)
      | cons_cons => exact absurd List.mem_cons_self ha
  induction v with | nil => simp at h1 | cons x vs ih => cases vs with
  | nil => cases h1 with | cons _ h' => simp at h' | cons_cons => exact absurd (by simp at hl; exact hl) hc
  | cons y ys =>
    have hlv : (y :: ys).getLast? = some b₀ := by rwa [List.getLast?_cons_cons] at hl
    by_cases hx : x = c
    · subst hx; refine ⟨y :: ys, ?_, ts h2 hp₂, hlv⟩
      cases h1 with | cons _ h' => exact (List.sublist_cons_self _ _).trans h' | cons_cons _ h' => exact h'
    · exact ih (by cases h1 with | cons _ h' => exact h' | cons_cons => exact absurd rfl hx)
        ((List.sublist_cons_self _ _).trans h2) hlv
private lemma mono_bounded_const {f : Nat → Nat} : ∀ k, (∀ t, f t ≤ f (t + 1) ∧ f t < k) →
    ∃ c < k, ∃ t₀, ∀ t, f (t₀ + t) = c := fun k hk => by
  induction k generalizing f with | zero => exact absurd (hk 0).2 (by omega) | succ k ih =>
    by_cases h : ∃ t₀, f t₀ = k
    · rcases h with ⟨t₀, ht₀⟩; refine ⟨k, Nat.lt_succ_self k, t₀, fun t => ?_⟩
      induction t with | zero => exact ht₀ | succ t _ =>
        rw [Nat.add_succ, Nat.succ_eq_add_one]; have := (hk (t₀ + t)).1; have := (hk (t₀ + t + 1)).2; omega
    · rcases ih (fun t => ⟨(hk t).1, by have := (hk t).2; have hn := not_exists.mp h t; omega⟩)
        with ⟨c, hc, t₀, e⟩; exact ⟨c, by omega, t₀, e⟩
private lemma evalFrom12_lt {n : Nat} : ∀ {q : Fin (n + 1)} {u : List (Sym12 n)} {q' : Fin (n + 1)},
    (partialDFA12A n).evalFrom? (some q) u = some q' → ∀ r s, some (r, s) ∈ u → s.val < q.val := by
  intro q u; induction u generalizing q with | nil => simp | cons x xs ih =>
    intro q' hev r s hm; rw [evalFrom12_cons] at hev; cases hx : (partialDFA12A n).step q x with
    | none => simp [hx] at hev
    | some q₁ =>
      rw [hx] at hev; have hq1 : q₁.val ≤ q.val ∧ ∀ r' s', x = some (r', s') → s'.val < q.val := by
        cases x <;> dsimp [partialDFA12A] at hx <;> split_ifs at hx <;> cases hx <;>
          exact ⟨by omega, fun _ _ h => by cases h <;> omega⟩
      rcases List.mem_cons.mp hm with h | h; exact hq1.2 r s h.symm; exact Nat.lt_of_lt_of_le (ih hev r s h) hq1.1
private lemma dfa12_exit {n : Nat} {K : Fin (n + 1)} (hK : K.val ≠ 0) (u : List (Sym12 n))
    (hev : (partialDFA12A n).evalFrom? (some K) u = some 0) : ∃ j : Fin (n + 1), j.val < K.val ∧
      ∃ p q : List (Sym12 n), u = p ++ some (K, j) :: q ∧ (∀ s, some (K, s) ∉ p) ∧
      (partialDFA12A n).evalFrom? (some j) q = some 0 := by
  induction u with
  | nil => exact absurd ((congrArg Fin.val (Option.some.inj hev)).trans (Fin.val_zero _)) hK
  | cons x xs ih =>
    rw [evalFrom12_cons] at hev; dsimp only [partialDFA12A] at hev; simp only [hK, ↓reduceIte] at hev
    cases x with
    | none => rcases ih hev with ⟨j, hj, p, q, rfl, hp, he⟩
              exact ⟨j, hj, none :: p, q, rfl, fun t m => hp t (by simpa using m), he⟩
    | some rs =>
      rcases rs with ⟨r, s⟩; by_cases hsk : s.val < K.val
      · simp only [hsk, ↓reduceIte] at hev
        by_cases hrk : r.val = K.val
        · simp only [hrk, ↓reduceIte] at hev
          exact ⟨s, hsk, [], xs, (Fin.ext hrk : r = K) ▸ rfl, fun _ => by simp, hev⟩
        · simp only [hrk, ↓reduceIte] at hev; rcases ih hev with ⟨j, hj, p, q, rfl, hp, he⟩
          exact ⟨j, hj, some (r, s) :: p, q, rfl, fun t m => by
            rcases List.mem_cons.mp m with h | h; exact hrk (by cases h; rfl); exact hp t h, he⟩
      · simp [hsk] at hev
private lemma noInfTower12_pair (n : Nat) : ∀ k (K : Fin (n + 1)), K.val = k → ∀ u v : Nat → List (Sym12 n),
    (∀ t, u t <+ v t ∧ v t <+ u (t + 1)) → (∀ t, (partialDFA12A n).evalFrom? (some K) (u t) = some 0) →
      (∀ t, (v t).getLast? = some none) → False := by
  intro k; induction k using Nat.strong_induction_on with | h k ih =>
    intro K hk u v huv hA hB; rcases (by omega : k = 0 ∨ 1 ≤ k) with rfl | hk1
    · have ha := hA 1; cases h : u 1 with
      | nil => have hb := hB 0; have h0 := (huv 0).2; rw [h] at h0; rw [List.sublist_nil.mp h0] at hb; simp at hb
      | cons _ _ => rw [h, evalFrom12_cons] at ha; dsimp only [partialDFA12A] at ha; simp [hk] at ha
    · have D := fun t => dfa12_exit (by omega : K.val ≠ 0) (u t) (hA t)
      have hmono : ∀ t, (D t).choose.val ≤ (D (t + 1)).choose.val := fun t => by
        rcases (D t).choose_spec.2 with ⟨_, _, heq, _, _⟩; rcases (D (t + 1)).choose_spec.2 with ⟨_, _, heq1, hp1, he1⟩
        have hm := ((huv t).1.trans (huv t).2).mem (Eq.mpr (congrArg (some (K, (D t).choose) ∈ ·) heq) (by simp))
        rw [heq1] at hm; rcases List.mem_append.mp hm with h | h; exact absurd h (hp1 _)
        rcases List.mem_cons.mp h with h | h
        exact le_of_eq (by injection h with h; exact congrArg (fun p => p.2.val) h)
        exact le_of_lt (evalFrom12_lt he1 K _ h)
      rcases mono_bounded_const k (fun t => ⟨hmono t, by rw [← hk]; exact (D t).choose_spec.1⟩) with
        ⟨j₀, hj₀, t₀, hj_eq⟩
      let jF : Fin (n + 1) := ⟨j₀, by omega⟩
      have hsplit : ∀ t, ∃ p q : List (Sym12 n), u (t₀ + t) = p ++ some (K, jF) :: q ∧ (∀ s, some (K, s) ∉ p) ∧
          (partialDFA12A n).evalFrom? (some jF) q = some 0 := fun t => by
        rcases (D (t₀ + t)).choose_spec.2 with ⟨p, q, heq, hp, he⟩
        have hjeq : (D (t₀ + t)).choose = jF := Fin.ext (hj_eq t); exact ⟨p, q, by rwa [← hjeq], hp, by rwa [← hjeq]⟩
      have hmid : ∀ t, ∃ ms, (hsplit t).choose_spec.choose <+ ms ∧ ms <+ (hsplit (t + 1)).choose_spec.choose ∧
          ms.getLast? = some none := fun t => by
        rcases (hsplit t).choose_spec.choose_spec with ⟨hu1, _, _⟩
        rcases (hsplit (t + 1)).choose_spec.choose_spec with ⟨hu2, hp2, he2⟩
        refine tower12_mid ((List.sublist_append_right _ _).trans (by rw [← hu1]; exact (huv (t₀ + t)).1))
          (by rw [← hu2, ← Nat.add_assoc]; exact (huv (t₀ + t)).2) (hp2 _)
          (fun hm => by have := evalFrom12_lt he2 K jF hm; simp [jF] at this) (hB (t₀ + t)) (by simp)
      exact ih j₀ hj₀ jF rfl (fun t => (hsplit t).choose_spec.choose) (fun t => (hmid t).choose) (fun t =>
        ⟨(hmid t).choose_spec.1, (hmid t).choose_spec.2.1⟩) (fun t => (hsplit t).choose_spec.choose_spec.2.2)
        (fun t => (hmid t).choose_spec.2.2)
/-- **Holub-Masopust-Thomazo (2019), Theorem 12**: For every `n ≥ 1`, a total `(n + 2)`-state DFA and a `2`-state
DFA recognize disjoint languages with a subsequence tower of height `2 ^ n` and no infinite subsequence tower. -/
theorem holubMT19_theorem12 (n : Nat) (hn : 1 ≤ n) : Fintype.card (Option (Fin (n + 1))) = n + 2 ∧
    Fintype.card Bool = 2 ∧ (∃ ws : List (List (Sym12 n)), ws.length = 2 ^ n ∧
      IsSubseqTower (dfa12A n).accepts (dfa12B n).accepts ws) ∧
    ¬ HasInfSubseqTower (dfa12A n).accepts (dfa12B n).accepts := by
  have hacc : ∀ w, (dfa12A n).accepts w ↔ (partialDFA12A n).evalFrom? (some (f12 n n)) w = some 0 := fun w => by
    rw [dfa12A, PartialDFA.toTotalRS59DFA_accepts]; exact ⟨fun ⟨q, hq, ha⟩ => by
      dsimp only [partialDFA12A] at ha; have hq0 : q = 0 := Fin.ext (by simp [of_decide_eq_true ha])
      rwa [hq0] at hq, fun hq => ⟨0, hq, by simp [partialDFA12A]⟩⟩
  have hdisj : ∀ w, ¬ ((dfa12A n).accepts w ∧ (dfa12B n).accepts w) := fun w ⟨ha, hb⟩ => by
    rw [dfa12B_accepts_iff, List.getLast?_eq_some_iff] at hb; rcases hb with ⟨u, rfl⟩
    rw [hacc, evalFrom12_append] at ha
    cases hs : (partialDFA12A n).evalFrom? (some (f12 n n)) u with
    | none => rw [hs] at ha; simp at ha
    | some q => rw [hs, evalFrom12_cons] at ha; dsimp only [partialDFA12A] at ha
                by_cases hq0 : q.val = 0 <;> simp [hq0] at ha; cases ha; exact hq0 rfl
  refine ⟨by simp, by simp, ⟨(List.range (2 ^ n)).map (w12 n n), by simp, isTowerWith_of_parity
    (ws := (List.range (2 ^ n)).map (w12 n n)) (hdisj := hdisj)
    (fun i hi => by simp at hi ⊢; exact w12_sublist n n i hn hi)
    (fun i hi => by simp at hi ⊢; exact ⟨fun hp => (hacc _).mpr (w12_eval_A n n i hn le_rfl hi hp), fun hp =>
      (dfa12B_accepts_iff n _).mpr (w12_getLast n n i hn hi hp)⟩)⟩, ?_⟩
  rintro ⟨w, hw0, hw⟩; obtain ⟨s, hs0, hs⟩ : ∃ s : Nat → List (Sym12 n), (dfa12A n).accepts (s 0) ∧
      ∀ i, s i <+ s (i + 1) ∧ ((dfa12A n).accepts (s i) → (dfa12B n).accepts (s (i + 1))) ∧
        ((dfa12B n).accepts (s i) → (dfa12A n).accepts (s (i + 1))) :=
    hw0.elim (fun h => ⟨w, h, hw⟩) (fun h => ⟨fun i => w (i + 1), (hw 0).2.2 h, fun i => hw (i + 1)⟩)
  have halt : ∀ t, (dfa12A n).accepts (s (2 * t)) ∧ (dfa12B n).accepts (s (2 * t + 1)) := fun t => by
    induction t with | zero => exact ⟨hs0, (hs 0).2.1 hs0⟩ | succ t ih =>
      have ha := (hs (2 * t + 1)).2.2 ih.2; exact ⟨ha, (hs _).2.1 ha⟩
  exact noInfTower12_pair n n (f12 n n) (f12_val le_rfl) (fun t => s (2 * t)) (fun t => s (2 * t + 1))
    (fun t => ⟨(hs _).1, (hs _).1⟩) (fun t => (hacc _).mp (halt t).1) (fun t => (dfa12B_accepts_iff n _).mp (halt t).2)
end PNP.HolubMT19
