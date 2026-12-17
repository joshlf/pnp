/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24CAMPBroadcastCore

/-!
# Adversarial Scheduler and `N`-Solo Execution Core (Gay–Mostéfaoui–Perrin 2024)

Formalizes Algorithm 1 (`adversarial_scheduler`), Definition 4 (`α_{k,N,B,B}`, `β_{k,N,B,B}`,
`γ_{k,N,B,B,j}`), Lemmas 5–12, and Lemma 14 of:
- Sylvain Gay, Achour Mostéfaoui, and Matthieu Perrin, *"No Symmetric Broadcast Abstraction
  Characterizes $k$-Set-Agreement in Message-Passing Systems"*, OPODIS 2024, LIPIcs Vol. 324,
  Art. 21, pp. 21:1–21:20 (`https://doi.org/10.4230/LIPIcs.OPODIS.2024.21`).

Includes full machine-checked resolution of:
- The `while local_del < N ∨ openInv ≠ none ∨ ¬curSelfDel` round-completion condition ensuring
  both `return` and self-delivery complete before the next broadcast invocation or loop exit.
- The fair round-robin completion suffix `α^+` past Line 26 ensuring global termination and full
  `CAMP_n[k-SA]` admissibility while preserving the `N`-solo prefix verbatim.
- Last-`N` post-reset message selection across both Subcase 1A (reset after self-delivery) and
  Subcase 1B (reset before self-delivery, `-1 → 0`) of Line 25, plus Line-23 pre-invocation
  receives and clean solo/pair truncation `γ_j`.
-/

namespace PNP.GayMP24AdversarialSchedulerCore

open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: Finite List, Pigeonhole & `Fin` Utilities (`0`-Mathlib) -/

section Helpers

-- Pop the first element satisfying `pred`, preserving FIFO order on remaining elements.
/-- Pop the first element of `xs` satisfying `pred`, returning `(elem, rest)`. -/
def popFirst {α : Type} (pred : α → Bool) : List α → Option (α × List α)
  | [] => none
  | x :: xs =>
    if pred x then some (x, xs)
    else (popFirst pred xs).map fun (y, rest) => (y, x :: rest)

/-- Any element returned by `popFirst` belonged to the input list and satisfies `pred`. -/
theorem popFirst_mem {α : Type} {pred : α → Bool} {xs rest : List α} {y : α}
    (h : popFirst pred xs = some (y, rest)) : y ∈ xs ∧ pred y = true := by
  induction xs generalizing rest y with
  | nil => simp [popFirst] at h
  | cons x xs ih =>
    simp only [popFirst] at h
    by_cases hp : pred x
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, hp⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
        Prod.mk.injEq] at h
      obtain ⟨⟨y', rest'⟩, hrec, rfl, rfl⟩ := h
      have hih := ih hrec
      exact ⟨List.mem_cons_of_mem x hih.1, hih.2⟩

/-- Any element remaining in `rest` after `popFirst` belonged to the input list. -/
theorem popFirst_mem_rest {α : Type} {pred : α → Bool} {xs rest : List α} {y z : α}
    (h : popFirst pred xs = some (y, rest)) (hz : z ∈ rest) : z ∈ xs := by
  induction xs generalizing rest y with
  | nil => simp [popFirst] at h
  | cons x xs ih =>
    simp only [popFirst] at h
    by_cases hp : pred x
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact List.mem_cons_of_mem x hz
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
        Prod.mk.injEq] at h
      obtain ⟨⟨y', rest'⟩, hrec, _, rfl⟩ := h
      cases List.mem_cons.1 hz with
      | inl hzx => subst hzx; exact List.mem_cons_self
      | inr hzr => exact List.mem_cons_of_mem x (ih hrec hzr)

private theorem popFirst_nodup_map {α β : Type} (f : α → β) {pred : α → Bool}
    {xs rest : List α} {y : α}
    (h : popFirst pred xs = some (y, rest)) (hnd : (xs.map f).Nodup) :
    (rest.map f).Nodup := by
  induction xs generalizing rest y with
  | nil => simp [popFirst] at h
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [popFirst] at h
    by_cases hp : pred x
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact hnd.2
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
        Prod.mk.injEq] at h
      obtain ⟨⟨y', rest'⟩, hrec, _, rfl⟩ := h
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hrec hnd.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨z, hzrest, hzf⟩ := hmem
      apply hnd.1
      rw [List.mem_map]
      exact ⟨z, popFirst_mem_rest hrec hzrest, hzf⟩

/-- Popping with `popFirst` either hits `target` or preserves its index `≤ idx` in `rest`. -/
theorem popFirst_idx_step {α : Type} {pred : α → Bool} {xs rest : List α}
    {y target : α} {idx : Nat}
    (hpop : popFirst pred xs = some (y, rest))
    (hget : xs[idx]? = some target) :
    y = target ∨ ∃ idx' ≤ idx, rest[idx']? = some target := by
  induction xs generalizing rest y idx with
  | nil => simp [popFirst] at hpop
  | cons x xs ih =>
    simp only [popFirst] at hpop
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      by_cases hp : pred x
      · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
        exact Or.inl hpop.1.symm
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
          Prod.mk.injEq] at hpop
        obtain ⟨⟨y', rest'⟩, _, _, rfl⟩ := hpop
        exact Or.inr ⟨0, Nat.le_refl 0, rfl⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      by_cases hp : pred x
      · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
        obtain ⟨_, rfl⟩ := hpop
        exact Or.inr ⟨idx', Nat.le_succ idx', hget⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
          Prod.mk.injEq] at hpop
        obtain ⟨⟨y', rest'⟩, hrec, rfl, hrestEq⟩ := hpop
        subst hrestEq
        cases ih hrec hget with
        | inl hhit => exact Or.inl hhit
        | inr hrest =>
          obtain ⟨j, hjle, hjget⟩ := hrest
          exact Or.inr ⟨j + 1, Nat.succ_le_succ hjle, hjget⟩

/-- Under `(xs.map f).Nodup`, any element remaining in `rest` has `f z ≠ f y`. -/
theorem popFirst_nodup_ne {α β : Type} (f : α → β) {pred : α → Bool}
    {xs rest : List α} {y z : α}
    (h : popFirst pred xs = some (y, rest)) (hnd : (xs.map f).Nodup)
    (hz : z ∈ rest) : f z ≠ f y := by
  induction xs generalizing rest y with
  | nil => simp [popFirst] at h
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [popFirst] at h
    by_cases hp : pred x
    · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro heq
      apply hnd.1
      rw [← heq]
      exact List.mem_map_of_mem hz
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
        Prod.mk.injEq] at h
      obtain ⟨⟨y', rest'⟩, hrec, rfl, hrestEq⟩ := h
      subst hrestEq
      cases List.mem_cons.1 hz with
      | inl hzx =>
        subst hzx
        intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map_of_mem (popFirst_mem hrec).1
      | inr hzr => exact ih hrec hnd.2 hzr

/-- When `pred target = true`, `popFirst` either pops `target` or moves it to index `< idx`. -/
theorem popFirst_idx_lt_of_pred {α : Type} {pred : α → Bool} {xs rest : List α}
    {y target : α} {idx : Nat}
    (hpop : popFirst pred xs = some (y, rest))
    (hget : xs[idx]? = some target) (hpred : pred target = true) :
    y = target ∨ ∃ idx' < idx, rest[idx']? = some target := by
  induction xs generalizing rest y idx with
  | nil => simp [popFirst] at hpop
  | cons x xs ih =>
    simp only [popFirst] at hpop
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [hpred, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
      exact Or.inl hpop.1.symm
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      by_cases hp : pred x
      · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
        obtain ⟨_, rfl⟩ := hpop
        exact Or.inr ⟨idx', Nat.lt_succ_self idx', hget⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
          Prod.mk.injEq] at hpop
        obtain ⟨⟨y', rest'⟩, hrec, rfl, hrestEq⟩ := hpop
        subst hrestEq
        cases ih hrec hget with
        | inl hhit => exact Or.inl hhit
        | inr hrest =>
          obtain ⟨j, hjlt, hjl⟩ := hrest
          exact Or.inr ⟨j + 1, Nat.succ_lt_succ hjlt, hjl⟩

/-- Appending `ys` preserves `xs[idx]? = some x`. -/
theorem getElem?_append_of_some {α : Type} {xs : List α} {idx : Nat} {x : α}
    (h : xs[idx]? = some x) (ys : List α) : (xs ++ ys)[idx]? = some x := by
  have hlt : idx < xs.length := by
    by_cases hlt : idx < xs.length
    · exact hlt
    · have hnone : xs[idx]? = none := List.getElem?_eq_none (Nat.not_lt.1 hlt)
      rw [hnone] at h; cases h
  rw [List.getElem?_append_left hlt]
  exact h

/-- Any member `x ∈ xs` occurs at some index `idx`. -/
theorem getElem?_of_mem {α : Type} {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ idx : Nat, xs[idx]? = some x := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    cases List.mem_cons.1 hx with
    | inl h => subst h; exact ⟨0, rfl⟩
    | inr h =>
      obtain ⟨idx, hidx⟩ := ih h
      exact ⟨idx + 1, hidx⟩

/-- `popFirst` returns `none` iff every element fails `pred`. -/
theorem popFirst_none_iff {α : Type} {pred : α → Bool} {xs : List α} :
    popFirst pred xs = none ↔ ∀ x ∈ xs, pred x = false := by
  induction xs with
  | nil => simp [popFirst]
  | cons a xs ih =>
    simp only [popFirst]
    by_cases hp : pred a
    · simp only [hp, ↓reduceIte, reduceCtorEq, false_iff]
      intro h; have := h a List.mem_cons_self; rw [hp] at this; cases this
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff]
      constructor
      · intro h x hx
        cases List.mem_cons.1 hx with
        | inl hxa =>
          subst hxa
          cases hp' : pred x with
          | false => rfl
          | true => exact absurd hp' hp
        | inr hxs => exact ih.1 h x hxs
      · intro h
        exact ih.2 fun x hx => h x (List.mem_cons_of_mem a hx)

private theorem filterMap_length_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f x with
    | none => simp; omega
    | some _ => simp; omega

private theorem mem_filterMap_iff {α β : Type} {f : α → Option β} {xs : List α} {b : β} :
    b ∈ xs.filterMap f ↔ ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.mem_cons]
    cases hfx : f x with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨a, ha, hfa⟩; exact ⟨a, Or.inr ha, hfa⟩
      · rintro ⟨a, hax | ha, hfa⟩
        · subst hax; rw [hfx] at hfa; cases hfa
        · exact ⟨a, ha, hfa⟩
    | some y =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨a, ha, hfa⟩)
        · exact ⟨x, Or.inl rfl, hfx⟩
        · exact ⟨a, Or.inr ha, hfa⟩
      · rintro ⟨a, hax | ha, hfa⟩
        · subst hax; rw [hfx] at hfa; cases hfa; exact Or.inl rfl
        · exact Or.inr ⟨a, ha, hfa⟩

-- First decided value for `(p, ksa)` in `ksaDec`, if any.
/-- Look up the value decided by process `p` for `ksa` instance `ksa` in `decs`. -/
def decidedAt {n : Nat} (decs : List (Fin n × Nat × Nat)) (p : Fin n)
    (ksa : Nat) : Option Nat :=
  match decs with
  | [] => none
  | (q, ksa', w) :: rest =>
    if q == p && ksa' == ksa then some w else decidedAt rest p ksa

/-- Under per-process uniqueness, `decidedAt` equals `some w` iff `(p, ksa, w) ∈ decs`. -/
theorem decidedAt_some_iff {n : Nat} {decs : List (Fin n × Nat × Nat)} {p : Fin n}
    {ksa w : Nat} (huniq : ∀ q k w₁ w₂, (q, k, w₁) ∈ decs → (q, k, w₂) ∈ decs → w₁ = w₂) :
    decidedAt decs p ksa = some w ↔ (p, ksa, w) ∈ decs := by
  induction decs with
  | nil => simp [decidedAt]
  | cons hd tl ih =>
    rcases hd with ⟨q, k', w'⟩
    simp only [decidedAt]
    have huniq_tl : ∀ q₀ k₀ w₁ w₂, (q₀, k₀, w₁) ∈ tl → (q₀, k₀, w₂) ∈ tl → w₁ = w₂ :=
      fun q₀ k₀ w₁ w₂ h₁ h₂ =>
        huniq q₀ k₀ w₁ w₂ (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂)
    by_cases heq : (q == p && k' == ksa) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq]
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      constructor
      · intro hw; subst hw; exact List.mem_cons_self
      · intro hm
        cases List.mem_cons.1 hm with
        | inl h => injection h with _ hrest; injection hrest with _ hw; exact hw.symm
        | inr h => exact huniq q k' w' w List.mem_cons_self (List.mem_cons_of_mem _ h)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      rw [ih huniq_tl]
      constructor
      · intro hm; exact List.mem_cons_of_mem _ hm
      · intro hm
        cases List.mem_cons.1 hm with
        | inl h =>
          injection h with hqp hrest
          injection hrest with hk' _
          exfalso; apply heq
          simp [hqp, hk']
        | inr h => exact h

/-- If `decidedAt decs p ksa = some w`, then `(p, ksa, w) ∈ decs`. -/
theorem decidedAt_isSome_mem {n : Nat} {decs : List (Fin n × Nat × Nat)}
    {p : Fin n} {ksa w : Nat} (h : decidedAt decs p ksa = some w) :
    (p, ksa, w) ∈ decs := by
  induction decs with
  | nil => simp [decidedAt] at h
  | cons hd tl ih =>
    rcases hd with ⟨q, k', w'⟩
    simp only [decidedAt] at h
    by_cases heq : (q == p && k' == ksa) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      subst h; exact List.mem_cons_self
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- If `(p, ksa, w) ∈ decs`, then `decidedAt decs p ksa` is `some`. -/
theorem mem_decidedAt_isSome {n : Nat} {decs : List (Fin n × Nat × Nat)}
    {p : Fin n} {ksa w : Nat} (hm : (p, ksa, w) ∈ decs) :
    ∃ w', decidedAt decs p ksa = some w' := by
  induction decs with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨q, k', w'⟩
    simp only [decidedAt]
    by_cases heq : (q == p && k' == ksa) = true
    · simp only [heq, ↓reduceIte]
      exact ⟨w', rfl⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      cases List.mem_cons.1 hm with
      | inl h =>
        injection h with hqp hrest
        injection hrest with hk' _
        exfalso; apply heq; simp [hqp, hk']
      | inr h => exact ih h

-- Collect all distinct decided values for `k`-SA object `ksa`.
/-- Deduplicated list of values decided in `decs` for `ksa`. -/
def valsForKSA {n : Nat} (decs : List (Fin n × Nat × Nat)) (ksa : Nat) : List Nat :=
  match decs with
  | [] => []
  | (_, k', w) :: rest =>
    let tail := valsForKSA rest ksa
    if k' == ksa then
      if w ∈ tail then tail else w :: tail
    else tail

/-- `valsForKSA decs ksa` contains no duplicate values. -/
theorem valsForKSA_nodup {n : Nat} (decs : List (Fin n × Nat × Nat)) (ksa : Nat) :
    (valsForKSA decs ksa).Nodup := by
  induction decs with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    rcases hd with ⟨_, k', w⟩
    simp only [valsForKSA]
    by_cases hk : (k' == ksa) = true
    · simp only [hk, ↓reduceIte]
      by_cases hw : w ∈ valsForKSA tl ksa
      · simp [hw, ih]
      · simp [hw, List.nodup_cons.2 ⟨hw, ih⟩]
    · simp [hk, ih]

/-- Membership in `valsForKSA decs ksa` characterizes values decided for `ksa`. -/
theorem mem_valsForKSA_iff {n : Nat} (decs : List (Fin n × Nat × Nat)) (ksa w : Nat) :
    w ∈ valsForKSA decs ksa ↔ ∃ q, (q, ksa, w) ∈ decs := by
  induction decs with
  | nil => simp [valsForKSA]
  | cons hd tl ih =>
    rcases hd with ⟨q, k', u⟩
    simp only [valsForKSA]
    by_cases hk : (k' == ksa) = true
    · have hkEq : k' = ksa := by simp only [beq_iff_eq] at hk; exact hk
      subst hkEq
      simp only [hk, ↓reduceIte]
      by_cases hu : u ∈ valsForKSA tl k'
      · simp only [hu, ↓reduceIte, ih]
        constructor
        · rintro ⟨q₀, hq₀⟩; exact ⟨q₀, List.mem_cons_of_mem _ hq₀⟩
        · rintro ⟨q₀, hq₀⟩
          cases List.mem_cons.1 hq₀ with
          | inl heq =>
            injection heq with _ hrest; injection hrest with _ huw; subst huw
            exact ih.1 hu
          | inr hm => exact ⟨q₀, hm⟩
      · simp only [hu, ↓reduceIte, List.mem_cons, ih]
        constructor
        · intro h
          rcases h with rfl | ⟨q₀, hq₀⟩
          · exact ⟨q, Or.inl rfl⟩
          · exact ⟨q₀, Or.inr hq₀⟩
        · rintro ⟨q₀, hq₀⟩
          rcases hq₀ with heq | hm
          · injection heq with _ hrest; injection hrest with _ huw; exact Or.inl huw
          · exact Or.inr ⟨q₀, hm⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨q₀, hq₀⟩; exact ⟨q₀, List.mem_cons_of_mem _ hq₀⟩
      · rintro ⟨q₀, hq₀⟩
        cases List.mem_cons.1 hq₀ with
        | inl heq =>
          injection heq with _ hrest; injection hrest with hkEq _
          exfalso; apply hk; simp [hkEq]
        | inr hm => exact ⟨q₀, hm⟩

-- Check whether all first `k` active processes `< k` have decided on `ksa`.
/-- `true` iff every process `p_0, ..., p_{k-1}` has decided `ksa` in `decs`. -/
def allDecidedBelow {n : Nat} (k : Nat) (hkn : k + 1 ≤ n)
    (decs : List (Fin n × Nat × Nat)) (ksa : Nat) : Bool :=
  (List.finRange k).all fun j =>
    (decidedAt decs ⟨j.val, by omega⟩ ksa).isSome

/-- Characterization of `allDecidedBelow k hkn decs ksa = true`. -/
theorem allDecidedBelow_true_iff {n : Nat} (k : Nat) (hkn : k + 1 ≤ n)
    (decs : List (Fin n × Nat × Nat)) (ksa : Nat) :
    allDecidedBelow k hkn decs ksa = true ↔
      ∀ j : Fin k, ∃ w, decidedAt decs ⟨j.val, by omega⟩ ksa = some w := by
  simp only [allDecidedBelow, List.all_eq_true, List.mem_finRange]
  constructor
  · intro h j
    have hj := h j trivial
    cases hd : decidedAt decs ⟨j.val, by omega⟩ ksa with
    | none => rw [hd] at hj; cases hj
    | some w => exact ⟨w, rfl⟩
  · intro h j _
    obtain ⟨w, hw⟩ := h j
    simp [hw]

/-- If `allDecidedBelow` is `false`, some `j < k` has not decided `ksa`. -/
theorem not_allDecidedBelow_exists {n : Nat} (k : Nat) (hkn : k + 1 ≤ n)
    (decs : List (Fin n × Nat × Nat)) (ksa : Nat)
    (h : allDecidedBelow k hkn decs ksa = false) :
    ∃ j : Fin k, decidedAt decs ⟨j.val, by omega⟩ ksa = none := by
  classical
  by_cases hex : ∃ j : Fin k, decidedAt decs ⟨j.val, by omega⟩ ksa = none
  · exact hex
  · exfalso
    have hall : ∀ j : Fin k, ∃ w, decidedAt decs ⟨j.val, by omega⟩ ksa = some w := by
      intro j
      cases hd : decidedAt decs ⟨j.val, by omega⟩ ksa with
      | none => exact absurd ⟨j, hd⟩ hex
      | some w => exact ⟨w, rfl⟩
    have ht := (allDecidedBelow_true_iff k hkn decs ksa).2 hall
    rw [ht] at h; cases h

-- Select an oracle value in `α^+` keeping at most `k` distinct decided values on `ksa`.
private def oracleKSAVal {n : Nat} (k : Nat) (decs : List (Fin n × Nat × Nat))
    (ksa val : Nat) : Nat :=
  let vs := valsForKSA decs ksa
  if vs.length < k then val
  else match vs with
    | h :: _ => h
    | [] => val

private theorem oracleKSAVal_valid {n : Nat} (k : Nat) (hk : 1 ≤ k)
    (decs : List (Fin n × Nat × Nat)) (props : List (Fin n × Nat × Nat))
    (p : Fin n) (ksa val : Nat)
    (hsub : ∀ q k' w', (q, k', w') ∈ decs → ∃ q₀, (q₀, k', w') ∈ props)
    (hprop : (p, ksa, val) ∈ props)
    (hlen : (valsForKSA decs ksa).length ≤ k) :
    (∃ q, (q, ksa, oracleKSAVal k decs ksa val) ∈ props) ∧
    DistinctCountAtMost
      (fun u => u = oracleKSAVal k decs ksa val ∨ ∃ q, (q, ksa, u) ∈ decs) k ∧
    ((∀ k', (valsForKSA decs k').length ≤ k) →
      ∀ k', (valsForKSA ((p, ksa, oracleKSAVal k decs ksa val) :: decs) k').length ≤ k) := by
  have hmain : (∃ q, (q, ksa, oracleKSAVal k decs ksa val) ∈ props) ∧
      DistinctCountAtMost
        (fun u => u = oracleKSAVal k decs ksa val ∨ ∃ q, (q, ksa, u) ∈ decs) k := by
    simp only [oracleKSAVal]
    by_cases hlt : (valsForKSA decs ksa).length < k
    · simp only [hlt, ↓reduceIte]
      refine ⟨⟨p, hprop⟩, ?_⟩
      intro l hnd hP
      have hcov := distinctCountAtMost_of_subset
        (fun u => u = val ∨ ∃ q, (q, ksa, u) ∈ decs) (val :: valsForKSA decs ksa) (fun u hu => by
          rcases hu with rfl | hq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem val ((mem_valsForKSA_iff decs ksa u).2 hq)) l hnd hP
      simp only [List.length_cons] at hcov
      omega
    · simp only [hlt, ↓reduceIte]
      cases hvs : valsForKSA decs ksa with
      | nil =>
        rw [hvs] at hlt
        simp only [List.length_nil] at hlt
        omega
      | cons h tl =>
        have hmem : h ∈ valsForKSA decs ksa := by rw [hvs]; exact List.mem_cons_self
        obtain ⟨q₀, hq₀⟩ := (mem_valsForKSA_iff decs ksa h).1 hmem
        refine ⟨hsub q₀ ksa h hq₀, ?_⟩
        intro l hnd hP
        have hcov := distinctCountAtMost_of_subset
          (fun u => u = h ∨ ∃ q, (q, ksa, u) ∈ decs) (valsForKSA decs ksa) (fun u hu => by
            rcases hu with rfl | hq
            · exact hmem
            · exact (mem_valsForKSA_iff decs ksa u).2 hq) l hnd hP
        exact Nat.le_trans hcov hlen
  refine ⟨hmain.1, hmain.2, fun hlenAll k' => ?_⟩
  simp only [valsForKSA]
  by_cases hkEq : (ksa == k') = true
  · simp only [hkEq, ↓reduceIte]
    have hk' : ksa = k' := by simp only [beq_iff_eq] at hkEq; exact hkEq
    subst hk'
    by_cases hwMem : oracleKSAVal k decs ksa val ∈ valsForKSA decs ksa
    · simp only [hwMem, ↓reduceIte]; exact hlen
    · simp only [hwMem, ↓reduceIte]
      have hnd : (oracleKSAVal k decs ksa val :: valsForKSA decs ksa).Nodup :=
        List.nodup_cons.2 ⟨hwMem, valsForKSA_nodup decs ksa⟩
      exact hmain.2 (oracleKSAVal k decs ksa val :: valsForKSA decs ksa) hnd (fun u hu => by
        cases List.mem_cons.1 hu with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr ((mem_valsForKSA_iff decs ksa u).1 h))
  · simp only [hkEq, Bool.false_eq_true, ↓reduceIte]; exact hlenAll k'

-- Deduplicated list length bounded by active processes `< bound` excluding `jMiss`.
private theorem nodup_length_le_fin_erase {n k : Nat} (l : List Nat) (hnd : l.Nodup)
    (decs : List (Fin n × Nat × Nat)) (ksa : Nat) (jMiss : Fin k)
    (hcover : ∀ u ∈ l, ∃ q : Fin n, (q, ksa, u) ∈ decs)
    (hactive : ∀ q w, (q, ksa, w) ∈ decs → q.val < k ∧ q.val ≠ jMiss.val)
    (huniq : ∀ q k' w₁ w₂, (q, k', w₁) ∈ decs → (q, k', w₂) ∈ decs → w₁ = w₂) :
    l.length ≤ k - 1 := by
  classical
  let avail : List (Fin k) := (List.finRange k).erase jMiss
  have hlen_avail : avail.length = k - 1 := by
    have hmem : jMiss ∈ List.finRange k := List.mem_finRange jMiss
    have h := List.length_erase_of_mem hmem
    simp only [List.length_finRange] at h
    exact h
  let getFor : Fin k → Option Nat := fun j =>
    if hj : j.val < n then decidedAt decs ⟨j.val, hj⟩ ksa else none
  let mapped : List Nat := avail.filterMap getFor
  have hsub : ∀ u ∈ l, u ∈ mapped := by
    intro u hu
    obtain ⟨q, hqm⟩ := hcover u hu
    obtain ⟨hqlt, hqne⟩ := hactive q u hqm
    have hjmem : (⟨q.val, hqlt⟩ : Fin k) ∈ avail := by
      have hne' : (⟨q.val, hqlt⟩ : Fin k) ≠ jMiss := by
        intro h; apply hqne; exact congrArg (@Fin.val k) h
      exact (List.mem_erase_of_ne hne').2 (List.mem_finRange _)
    have hdu : decidedAt decs q ksa = some u := (decidedAt_some_iff huniq).2 hqm
    have hget : getFor ⟨q.val, hqlt⟩ = some u := by
      simp only [getFor, q.isLt, ↓reduceDIte]
      exact hdu
    exact mem_filterMap_iff.2 ⟨⟨q.val, hqlt⟩, hjmem, hget⟩
  exact Nat.le_trans (nodup_length_le_of_subset hnd hsub)
    (Nat.le_trans (filterMap_length_le getFor avail) (Nat.le_of_eq hlen_avail))

-- Simple pigeonhole principle (`0`-Mathlib): any map `Fin (M + 1) → Fin M` collides.
/-- Finite pigeonhole principle from `Fin (M + 1)` to `Fin M`. -/
theorem pigeonhole_fin {M : Nat} (f : Fin (M + 1) → Fin M) :
    ∃ a b : Fin (M + 1), a ≠ b ∧ f a = f b := by
  induction M with
  | zero => exact absurd (f ⟨0, Nat.zero_lt_succ 0⟩).isLt (Nat.not_lt_zero _)
  | succ m ih =>
    by_cases hex : ∃ a : Fin (m + 1), f ⟨a.val, by omega⟩ = ⟨m, Nat.lt_succ_self m⟩
    · by_cases hex2 : ∃ a b : Fin (m + 1), a ≠ b ∧
          f ⟨a.val, by omega⟩ = ⟨m, Nat.lt_succ_self m⟩ ∧
          f ⟨b.val, by omega⟩ = ⟨m, Nat.lt_succ_self m⟩
      · obtain ⟨a, b, hab, ha, hb⟩ := hex2
        exact ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩,
          fun heq => hab (Fin.ext (congrArg (@Fin.val (m + 2)) heq)), ha.trans hb.symm⟩
      · obtain ⟨a0, ha0⟩ := hex
        by_cases hlast : (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).val = m
        · have hfl : f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext hlast
          refine ⟨⟨a0.val, by omega⟩, ⟨m + 1, Nat.lt_succ_self (m + 1)⟩, ?_, ha0.trans hfl.symm⟩
          intro h; have hv := congrArg (@Fin.val (m + 2)) h; dsimp at hv; omega
        · let g : Fin (m + 1) → Fin m := fun x =>
            if hx : x = a0 then
              ⟨(f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).val, by
                have hlt := (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).isLt
                omega⟩
            else
              ⟨(f ⟨x.val, by omega⟩).val, by
                have hlt := (f ⟨x.val, by omega⟩).isLt
                have hne : (f ⟨x.val, by omega⟩).val ≠ m := by
                  intro hvm
                  apply hex2
                  exact ⟨a0, x, fun hax => hx hax.symm, ha0, Fin.ext hvm⟩
                omega⟩
          obtain ⟨u, v, huv, hguv⟩ := ih g
          let liftIdx : Fin (m + 1) → Fin (m + 2) := fun x =>
            if x = a0 then ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ else ⟨x.val, by omega⟩
          have hfu : (f (liftIdx u)).val = (g u).val := by
            simp only [liftIdx, g]
            by_cases hu : u = a0 <;> simp [hu]
          have hfv : (f (liftIdx v)).val = (g v).val := by
            simp only [liftIdx, g]
            by_cases hv : v = a0 <;> simp [hv]
          have hne_lift : liftIdx u ≠ liftIdx v := by
            intro heq
            have hv := congrArg (@Fin.val (m + 2)) heq
            simp only [liftIdx] at hv
            by_cases hu : u = a0 <;> by_cases hv' : v = a0 <;> simp [hu, hv'] at hv
            · subst hu; subst hv'; exact huv rfl
            · have := v.isLt; omega
            · have := u.isLt; omega
            · exact huv (Fin.ext hv)
          exact ⟨liftIdx u, liftIdx v, hne_lift, Fin.ext (by rw [hfu, hfv]; exact congrArg (@Fin.val m) hguv)⟩
    · let g : Fin (m + 1) → Fin m := fun a =>
        ⟨(f ⟨a.val, by omega⟩).val, by
          have hlt := (f ⟨a.val, by omega⟩).isLt
          have hne : (f ⟨a.val, by omega⟩).val ≠ m := by
            intro hvm; exact hex ⟨a, Fin.ext hvm⟩
          omega⟩
      obtain ⟨u, v, huv, hguv⟩ := ih g
      refine ⟨⟨u.val, by omega⟩, ⟨v.val, by omega⟩,
        fun heq => huv (Fin.ext (congrArg (@Fin.val (m + 2)) heq)), Fin.ext ?_⟩
      exact congrArg (@Fin.val m) hguv

end Helpers

/-! ## Section 2: `Algorithm 1` State Machine (`[P2-1]`, `[P2-2]`, `[E1]`, `[E2]`) -/

section SchedulerDef

/-- Canonical inclusion `Fin (k + 1) → Fin n` along `hkn : k + 1 ≤ n`. -/
def finInc {n k : Nat} (hkn : k + 1 ≤ n) (i : Fin (k + 1)) : Fin n :=
  Fin.castLE hkn i

/-- `finInc` is injective. -/
theorem finInc_inj {n k : Nat} (hkn : k + 1 ≤ n) {i j : Fin (k + 1)}
    (h : finInc hkn i = finInc hkn j) : i = j :=
  fin_castLE_inj h

/-- Control phases of Algorithm 1 and its fair round-robin completion suffix `α^+`. -/
inductive SchedPhase (k : Nat) where
  -- Executing `while localDel < N ∨ inCall ∨ ¬curSelfDel` step for active process `i`.
  | loopStep (i : Fin (k + 1))
  -- Line 11: Immediate self-reception of `send msg to p_i`.
  | selfRecv (i : Fin (k + 1)) (msg : P2PMsg)
  -- Line 17–20: Immediate `k`-SA decision following `ksa.propose(val)` at `p_i`.
  | loopKSADecide (i : Fin (k + 1)) (ksa val : Nat)
  -- Line 22–24: Pre-invocation delivery of pending `p_k → p_{k+1}` messages (`[E2]`).
  | drainL23
  -- Fair round-robin completion suffix `α^+` (`[P2-2]`), alternating recv / step across `2*(k+1)` slots.
  | suffixStep (slot : Nat)
  -- Immediate `oracleKSA` decision following `ksa.propose(val)` during `α^+`.
  | suffixKSADecide (i : Fin (k + 1)) (ksa val : Nat) (nextSlot : Nat)
  deriving DecidableEq, Repr

/-- Full state of Algorithm 1 + fair completion suffix `α^+`. -/
structure SchedState (n k : Nat) (State : Type) where
  -- Current control phase.
  phase : SchedPhase k
  -- Current local state of each process for `B : BImpl n`.
  bState : Fin n → State
  -- Next fresh broadcast message ID (`synch` invocations).
  nextBId : Nat
  -- Next fresh point-to-point message ID.
  nextP2PId : Nat
  -- Currently open (unreturned) broadcast call per process.
  openInv : Fin n → Option BMsg
  -- Broadcast message IDs invoked so far.
  invIds : List Nat
  -- FIFO queue of unreceived P2P messages `(sender, receiver, msg)`.
  pendingP2P : List (Fin n × Fin n × P2PMsg)
  -- Complete history of P2P triples sent so far.
  allSent : List (Fin n × Fin n × P2PMsg)
  -- Complete history of P2P message IDs sent so far.
  allSentIds : List Nat
  -- Complete history of P2P message IDs received so far.
  allRecvdIds : List Nat
  -- Recorded `(p, ksa, val)` proposals.
  ksaProp : List (Fin n × Nat × Nat)
  -- Recorded `(p, ksa, w)` decisions (`decided[ksa][j]`).
  ksaDec : List (Fin n × Nat × Nat)
  -- Algorithm 1 `local_del` counter (`-1` on Line 25 reset, incremented on Line 15).
  localDel : Int
  -- Message of the currently active `B.sync-broadcast` round at `p_i`, if any.
  curMsg : Option BMsg
  -- Whether `curMsg` has already self-delivered at `p_i` (`[P2-1]`).
  curSelfDel : Bool
  -- Messages invoked by `p_i` strictly after the last Line-25 reset in iteration `i` (`[E1]`).
  postResetInv : Fin (k + 1) → List BMsg
  -- Tick `sBase.tick` when the last `drainL23` finished during iteration `k - 1`, if any (`[E1]`).
  lastResetEndTick : Option Nat
  -- Exact tick count (`currentTick`).
  tick : Nat

/-- Project a `SchedState` to `BEnvState n B.State`. -/
def SchedState.toBEnv {n k : Nat} {State : Type} (s : SchedState n k State) :
    BEnvState n State where
  st := s.bState
  openInv := s.openInv
  invIds := s.invIds
  sent := s.allSent
  sentIds := s.allSentIds
  recvdIds := s.allRecvdIds
  ksaProp := s.ksaProp
  ksaDec := s.ksaDec

/-- Initial state of Algorithm 1 on `B : BImpl n`. -/
def initSchedState {n : Nat} (k : Nat) (B : BImpl n) : SchedState n k B.State where
  phase := .loopStep ⟨0, Nat.zero_lt_succ k⟩
  bState := B.init
  nextBId := 0
  nextP2PId := 0
  openInv := fun _ => none
  invIds := []
  pendingP2P := []
  allSent := []
  allSentIds := []
  allRecvdIds := []
  ksaProp := []
  ksaDec := []
  localDel := 0
  curMsg := none
  curSelfDel := true
  postResetInv := fun _ => []
  lastResetEndTick := none
  tick := 0

/-- Single deterministic step of repaired Algorithm 1 + fair completion suffix `α^+` (`[P2-1]`,
`[P2-2]`, `[E1]`, `[E2]`). Returns `(nextState, emittedCAMPStep)`. -/
def schedStep {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n)
    (s : SchedState n k B.State) : SchedState n k B.State × Option (CAMPStep n) :=
  let sBase : SchedState n k B.State := { s with tick := s.tick + 1 }
  match s.phase with
  | .loopStep i =>
    let pi := finInc hkn i
    if (s.openInv pi).isNone && s.curSelfDel then
      if s.localDel < (N : Int) then
        let m : BMsg := ⟨s.nextBId, 0⟩
        ({ sBase with
            bState := setAt s.bState pi (B.onBcastInvoke pi (s.bState pi) m)
            nextBId := s.nextBId + 1
            openInv := setAt s.openInv pi (some m)
            invIds := m.id :: s.invIds
            curMsg := some m
            curSelfDel := false
            postResetInv := setAt s.postResetInv i (s.postResetInv i ++ [m]) },
          some ⟨pi, .bcastInvoke m⟩)
      else
        let nextPh :=
          if hlt : i.val + 1 < k + 1 then .loopStep ⟨i.val + 1, hlt⟩
          else .suffixStep 0
        ({ sBase with
            phase := nextPh
            localDel := 0
            curMsg := none
            curSelfDel := true },
          none)
    else
      match B.nextStep pi (s.bState pi) with
      | .idle =>
        (sBase, some ⟨pi, .localStep⟩)
      | .internal nxt =>
        ({ sBase with bState := setAt s.bState pi nxt }, some ⟨pi, .localStep⟩)
      | .send to pay nxt =>
        let msg : P2PMsg := ⟨s.nextP2PId, pay⟩
        let s1 :=
          { sBase with
            bState := setAt s.bState pi nxt
            nextP2PId := s.nextP2PId + 1
            allSent := (pi, to, msg) :: s.allSent
            allSentIds := msg.id :: s.allSentIds }
        if to == pi then
          ({ s1 with phase := .selfRecv i msg }, some ⟨pi, .send to msg⟩)
        else
          ({ s1 with pendingP2P := s.pendingP2P ++ [(pi, to, msg)] },
            some ⟨pi, .send to msg⟩)
      | .ksaPropose ksa val nxt =>
        ({ sBase with
            phase := .loopKSADecide i ksa val
            bState := setAt s.bState pi nxt
            ksaProp := (pi, ksa, val) :: s.ksaProp },
          some ⟨pi, .ksaPropose ksa val⟩)
      | .bcastDeliver sender m nxt =>
        let isSelf := sender == pi
        let s1 :=
          { sBase with
            bState := setAt s.bState pi nxt
            localDel := if isSelf then s.localDel + 1 else s.localDel
            curSelfDel := if isSelf && s.curMsg == some m then true else s.curSelfDel }
        (s1, some ⟨pi, .bcastDeliver sender m⟩)
      | .bcastReturn m nxt =>
        ({ sBase with
            bState := setAt s.bState pi nxt
            openInv := setAt s.openInv pi none },
          some ⟨pi, .bcastReturn m⟩)
  | .selfRecv i msg =>
    let pi := finInc hkn i
    ({ sBase with
        phase := .loopStep i
        bState := setAt s.bState pi (B.onReceive pi (s.bState pi) pi msg)
        allRecvdIds := msg.id :: s.allRecvdIds },
      some ⟨pi, .receive pi msg⟩)
  | .loopKSADecide i ksa val =>
    let pi := finInc hkn i
    let pk := finInc hkn ⟨k - 1, by omega⟩
    let w : Nat :=
      if i.val = k && allDecidedBelow k hkn s.ksaDec ksa then
        match decidedAt s.ksaDec pk ksa with
        | some wk => wk
        | none => val
      else val
    let s1 :=
      { sBase with
        bState := setAt s.bState pi (B.onKSADecide pi (s.bState pi) ksa w)
        ksaDec := (pi, ksa, w) :: s.ksaDec }
    if i.val + 1 = k && allDecidedBelow k hkn s1.ksaDec ksa then
      ({ s1 with
          phase := .drainL23
          localDel := -1
          postResetInv := setAt s.postResetInv i [] },
        some ⟨pi, .ksaDecide ksa w⟩)
    else
      ({ s1 with phase := .loopStep i }, some ⟨pi, .ksaDecide ksa w⟩)
  | .drainL23 =>
    let pk := finInc hkn ⟨k - 1, by omega⟩
    let pk1 := finInc hkn ⟨k, Nat.lt_succ_self k⟩
    match popFirst (fun e : Fin n × Fin n × P2PMsg => e.1 == pk && e.2.1 == pk1)
        s.pendingP2P with
    | some ((_, _, msg), rest) =>
      ({ sBase with
          bState := setAt s.bState pk1 (B.onReceive pk1 (s.bState pk1) pk msg)
          pendingP2P := rest
          allRecvdIds := msg.id :: s.allRecvdIds },
        some ⟨pk1, .receive pk msg⟩)
    | none =>
      ({ sBase with
          phase := .loopStep ⟨k - 1, by omega⟩
          lastResetEndTick := some sBase.tick },
        none)
  | .suffixStep slot =>
    let total := 2 * (k + 1)
    let pIdx : Fin (k + 1) := ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩
    let p := finInc hkn pIdx
    let nxtSlot := (slot + 1) % total
    if slot % 2 = 0 then
      match popFirst (fun e : Fin n × Fin n × P2PMsg => e.2.1 == p) s.pendingP2P with
      | some ((ps, _, msg), rest) =>
        ({ sBase with
            phase := .suffixStep nxtSlot
            bState := setAt s.bState p (B.onReceive p (s.bState p) ps msg)
            pendingP2P := rest
            allRecvdIds := msg.id :: s.allRecvdIds },
          some ⟨p, .receive ps msg⟩)
      | none =>
        ({ sBase with phase := .suffixStep nxtSlot }, none)
    else
      match B.nextStep p (s.bState p) with
      | .idle =>
        ({ sBase with phase := .suffixStep nxtSlot }, some ⟨p, .localStep⟩)
      | .internal nxt =>
        ({ sBase with phase := .suffixStep nxtSlot, bState := setAt s.bState p nxt },
          some ⟨p, .localStep⟩)
      | .send to pay nxt =>
        let msg : P2PMsg := ⟨s.nextP2PId, pay⟩
        ({ sBase with
            phase := .suffixStep nxtSlot
            bState := setAt s.bState p nxt
            nextP2PId := s.nextP2PId + 1
            pendingP2P := s.pendingP2P ++ [(p, to, msg)]
            allSent := (p, to, msg) :: s.allSent
            allSentIds := msg.id :: s.allSentIds },
          some ⟨p, .send to msg⟩)
      | .ksaPropose ksa val nxt =>
        ({ sBase with
            phase := .suffixKSADecide pIdx ksa val nxtSlot
            bState := setAt s.bState p nxt
            ksaProp := (p, ksa, val) :: s.ksaProp },
          some ⟨p, .ksaPropose ksa val⟩)
      | .bcastDeliver sender m nxt =>
        ({ sBase with phase := .suffixStep nxtSlot, bState := setAt s.bState p nxt },
          some ⟨p, .bcastDeliver sender m⟩)
      | .bcastReturn m nxt =>
        ({ sBase with
            phase := .suffixStep nxtSlot
            bState := setAt s.bState p nxt
            openInv := setAt s.openInv p none },
          some ⟨p, .bcastReturn m⟩)
  | .suffixKSADecide i ksa val nxtSlot =>
    let p := finInc hkn i
    let w := oracleKSAVal k s.ksaDec ksa val
    ({ sBase with
        phase := .suffixStep nxtSlot
        bState := setAt s.bState p (B.onKSADecide p (s.bState p) ksa w)
        ksaDec := (p, ksa, w) :: s.ksaDec },
      some ⟨p, .ksaDecide ksa w⟩)

/-- Execute `t` ticks of `schedStep` starting from `initSchedState k B`. -/
def runSchedState {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n) :
    Nat → SchedState n k B.State
  | 0 => initSchedState k B
  | t + 1 => (schedStep hkn hk N B (runSchedState hkn hk N B t)).1

/-- Complete admissible execution `α_{k,N,B,B}^+` (`CAMPTrace n`) obtained by running
repaired Algorithm 1 followed by the fair round-robin completion suffix (`[P2-1]`, `[P2-2]`). -/
def alphaPlusTrace {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n) :
    CAMPTrace n :=
  fun t => (schedStep hkn hk N B (runSchedState hkn hk N B t)).2

/-- Broadcast execution `β_{k,N,B,B}^+ := extractBTrace α_{k,N,B,B}^+` (Definition 4). -/
def betaPlusTrace {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat) (B : BImpl n) :
    BTrace n BMsg :=
  extractBTrace (alphaPlusTrace hkn hk N B)

end SchedulerDef

/-! ## Section 3: Scheduler State Invariants and `Lemmas 5–10` for `α^+` -/

section AlphaInvariants

/-- Core inductive invariant maintained at every tick of `runSchedState hkn hk N B`. -/
structure SchedInv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (B : BImpl n)
    (t : Nat) (s : SchedState n k B.State) : Prop where
  tick_eq : s.tick = t
  envReach : BEnvReachable k B s.toBEnv
  invIds_lt : ∀ bid ∈ s.invIds, bid < s.nextBId
  sentIds_lt : ∀ pid ∈ s.allSentIds, pid < s.nextP2PId
  recvdIds_lt : ∀ rid ∈ s.allRecvdIds, rid < s.nextP2PId
  sent_lt : ∀ e ∈ s.allSent, e.2.2.id ∈ s.allSentIds ∧ e.2.2.id < s.nextP2PId
  pend_sub : ∀ e ∈ s.pendingP2P, e ∈ s.allSent ∧ e.2.2.id ∉ s.allRecvdIds ∧ e.2.2.id < s.nextP2PId
  pend_nodup : (s.pendingP2P.map (fun e => e.2.2.id)).Nodup
  ksaDec_sub_prop : ∀ q k' w, (q, k', w) ∈ s.ksaDec →
    (∃ v, (q, k', v) ∈ s.ksaProp) ∧ (∃ q₀, (q₀, k', w) ∈ s.ksaProp)
  ksaDec_uniq : ∀ q k' w₁ w₂, (q, k', w₁) ∈ s.ksaDec → (q, k', w₂) ∈ s.ksaDec → w₁ = w₂
  ksaProp_uniq : ∀ q k' v₁ v₂, (q, k', v₁) ∈ s.ksaProp → (q, k', v₂) ∈ s.ksaProp → v₁ = v₂
  ksaDec_active : ∀ q k' w, (q, k', w) ∈ s.ksaDec → q.val < k + 1
  ksaDec_len : ∀ k', (valsForKSA s.ksaDec k').length ≤ k
  ksaProp_active : ∀ q k' v, (q, k', v) ∈ s.ksaProp → q.val < k + 1
  openInv_active : ∀ q, q.val ≥ k + 1 → s.openInv q = none
  phase_inv : match s.phase with
    | .loopStep i =>
      (∀ q, q ≠ finInc hkn i → s.openInv q = none) ∧
      (∀ q k' w, (q, k', w) ∈ s.ksaDec → q.val ≤ i.val) ∧
      (∀ q k' v, (q, k', v) ∈ s.ksaProp → q.val ≤ i.val)
    | .selfRecv i msg =>
      (∀ q, q ≠ finInc hkn i → s.openInv q = none) ∧
      (∀ q k' w, (q, k', w) ∈ s.ksaDec → q.val ≤ i.val) ∧
      (∀ q k' v, (q, k', v) ∈ s.ksaProp → q.val ≤ i.val) ∧
      (finInc hkn i, finInc hkn i, msg) ∈ s.allSent ∧
      msg.id ∉ s.allRecvdIds ∧
      (∀ e ∈ s.pendingP2P, e.2.2.id ≠ msg.id) ∧
      msg.id < s.nextP2PId
    | .loopKSADecide i ksa val =>
      (∀ q, q ≠ finInc hkn i → s.openInv q = none) ∧
      (∀ q k' w, (q, k', w) ∈ s.ksaDec → q.val ≤ i.val) ∧
      (∀ q k' v, (q, k', v) ∈ s.ksaProp → q.val ≤ i.val) ∧
      (finInc hkn i, ksa, val) ∈ s.ksaProp ∧
      (∀ w', (finInc hkn i, ksa, w') ∉ s.ksaDec)
    | .drainL23 =>
      (∀ q, q ≠ finInc hkn ⟨k - 1, by omega⟩ → s.openInv q = none) ∧
      (∀ q k' w, (q, k', w) ∈ s.ksaDec → q.val ≤ k - 1) ∧
      (∀ q k' v, (q, k', v) ∈ s.ksaProp → q.val ≤ k - 1)
    | .suffixStep _ =>
      ∀ q, s.openInv q = none
    | .suffixKSADecide i ksa val _ =>
      (∀ q, s.openInv q = none) ∧
      (finInc hkn i, ksa, val) ∈ s.ksaProp ∧
      (∀ w', (finInc hkn i, ksa, w') ∉ s.ksaDec)

private theorem schedInv_zero {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (B : BImpl n) :
    SchedInv hkn hk B 0 (initSchedState k B) where
  tick_eq := rfl
  envReach := BEnvReachable.init
  invIds_lt := fun _ h => by cases h
  sentIds_lt := fun _ h => by cases h
  recvdIds_lt := fun _ h => by cases h
  sent_lt := fun _ h => by cases h
  pend_sub := fun _ h => by cases h
  pend_nodup := List.nodup_nil
  ksaDec_sub_prop := fun _ _ _ h => by cases h
  ksaDec_uniq := fun _ _ _ _ h => by cases h
  ksaProp_uniq := fun _ _ _ _ h => by cases h
  ksaDec_active := fun _ _ _ h => by cases h
  ksaDec_len := fun _ => Nat.zero_le _
  ksaProp_active := fun _ _ _ h => by cases h
  openInv_active := fun _ _ => rfl
  phase_inv :=
    And.intro (fun _ _ => rfl)
      (And.intro (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))

private theorem loop_ksaDec_len_le {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (decs : List (Fin n × Nat × Nat)) (i : Fin (k + 1)) (pi : Fin n)
    (hpi : pi = finInc hkn i) (ksa val w : Nat)
    (huniq : ∀ q k' w₁ w₂, (q, k', w₁) ∈ decs → (q, k', w₂) ∈ decs → w₁ = w₂)
    (hbound : ∀ q k' w', (q, k', w') ∈ decs → q.val ≤ i.val)
    (hnopi : ∀ w', (pi, ksa, w') ∉ decs)
    (hw : w = if i.val = k && allDecidedBelow k hkn decs ksa then
        match decidedAt decs (finInc hkn ⟨k - 1, by omega⟩) ksa with
        | some wk => wk
        | none => val
      else val)
    (hlen : ∀ k', (valsForKSA decs k').length ≤ k) :
    (∀ k', (valsForKSA ((pi, ksa, w) :: decs) k').length ≤ k) ∧
    DistinctCountAtMost (fun u => u = w ∨ ∃ q, (q, ksa, u) ∈ decs) k := by
  have hdcm : DistinctCountAtMost (fun u => u = w ∨ ∃ q, (q, ksa, u) ∈ decs) k := by
    by_cases heqK : i.val = k ∧ allDecidedBelow k hkn decs ksa = true
    · obtain ⟨hik, hall⟩ := heqK
      have hwk : ∃ wk, decidedAt decs (finInc hkn ⟨k - 1, by omega⟩) ksa = some wk :=
        (allDecidedBelow_true_iff k hkn decs ksa).1 hall ⟨k - 1, by omega⟩
      obtain ⟨wk, hwkEq⟩ := hwk
      have hwEq : w = wk := by simp [hw, hik, hall, hwkEq]
      rw [hwEq]
      intro l hnd hP
      have hcov := distinctCountAtMost_of_subset
        (fun u => u = wk ∨ ∃ q, (q, ksa, u) ∈ decs) (valsForKSA decs ksa) (fun u hu => by
          rcases hu with huEq | hq
          · rw [huEq]
            exact (mem_valsForKSA_iff decs ksa wk).2
              ⟨finInc hkn ⟨k - 1, by omega⟩, decidedAt_isSome_mem hwkEq⟩
          · exact (mem_valsForKSA_iff decs ksa u).2 hq) l hnd hP
      exact Nat.le_trans hcov (hlen ksa)
    · by_cases hik : i.val = k
      · have hallf : allDecidedBelow k hkn decs ksa = false := by
          cases hb : allDecidedBelow k hkn decs ksa with
          | false => rfl
          | true => exact absurd ⟨hik, hb⟩ heqK
        obtain ⟨jMiss, hjMiss⟩ := not_allDecidedBelow_exists k hkn decs ksa hallf
        have hactive : ∀ q w', (q, ksa, w') ∈ decs → q.val < k ∧ q.val ≠ jMiss.val := by
          intro q w' hq
          have hle := hbound q ksa w' hq
          have hne_pi : q ≠ pi := fun he => hnopi w' (he ▸ hq)
          have hne_k : q.val ≠ k := by
            intro hqk; apply hne_pi; exact Fin.ext (by rw [hpi]; simp [finInc, hik, hqk])
          have hne_j : q.val ≠ jMiss.val := by
            intro hqj
            have hqEq : q = ⟨jMiss.val, by omega⟩ := Fin.ext hqj
            obtain ⟨w'', hw''⟩ := mem_decidedAt_isSome (hqEq ▸ hq)
            rw [hjMiss] at hw''; cases hw''
          exact ⟨by omega, hne_j⟩
        have hl1 : (valsForKSA decs ksa).length ≤ k - 1 :=
          nodup_length_le_fin_erase (valsForKSA decs ksa) (valsForKSA_nodup decs ksa)
            decs ksa jMiss (fun u hu => (mem_valsForKSA_iff decs ksa u).1 hu) hactive huniq
        intro l hnd hP
        have hcov := distinctCountAtMost_of_subset
          (fun u => u = w ∨ ∃ q, (q, ksa, u) ∈ decs) (w :: valsForKSA decs ksa) (fun u hu => by
            rcases hu with rfl | hq
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem w ((mem_valsForKSA_iff decs ksa u).2 hq)) l hnd hP
        simp only [List.length_cons] at hcov
        omega
      · have hltK : i.val < k := by have := i.isLt; omega
        let jMiss : Fin k := ⟨i.val, hltK⟩
        have hactive : ∀ q w', (q, ksa, w') ∈ decs → q.val < k ∧ q.val ≠ jMiss.val := by
          intro q w' hq
          have hle := hbound q ksa w' hq
          have hne_pi : q ≠ pi := fun he => hnopi w' (he ▸ hq)
          have hne_j : q.val ≠ jMiss.val := by
            intro hqj; apply hne_pi; exact Fin.ext (by rw [hpi]; exact hqj)
          exact ⟨by omega, hne_j⟩
        have hl1 : (valsForKSA decs ksa).length ≤ k - 1 :=
          nodup_length_le_fin_erase (valsForKSA decs ksa) (valsForKSA_nodup decs ksa)
            decs ksa jMiss (fun u hu => (mem_valsForKSA_iff decs ksa u).1 hu) hactive huniq
        intro l hnd hP
        have hcov := distinctCountAtMost_of_subset
          (fun u => u = w ∨ ∃ q, (q, ksa, u) ∈ decs) (w :: valsForKSA decs ksa) (fun u hu => by
            rcases hu with rfl | hq
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem w ((mem_valsForKSA_iff decs ksa u).2 hq)) l hnd hP
        simp only [List.length_cons] at hcov
        omega
  refine ⟨?_, hdcm⟩
  intro k'
  simp only [valsForKSA]
  by_cases hkEq : (ksa == k') = true
  · simp only [hkEq, ↓reduceIte]
    have hk' : ksa = k' := by simp only [beq_iff_eq] at hkEq; exact hkEq
    subst hk'
    by_cases hwMem : w ∈ valsForKSA decs ksa
    · simp only [hwMem, ↓reduceIte]; exact hlen ksa
    · simp only [hwMem, ↓reduceIte]
      have hnd : (w :: valsForKSA decs ksa).Nodup :=
        List.nodup_cons.2 ⟨hwMem, valsForKSA_nodup decs ksa⟩
      exact hdcm (w :: valsForKSA decs ksa) hnd (fun u hu => by
        cases List.mem_cons.1 hu with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr ((mem_valsForKSA_iff decs ksa u).1 h))
  · simp only [hkEq, Bool.false_eq_true, ↓reduceIte]; exact hlen k'

private theorem schedInv_step {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {t : Nat} {s : SchedState n k B.State}
    (hinv : SchedInv hkn hk B t s) :
    SchedInv hkn hk B (t + 1) (schedStep hkn hk N B s).1 := by
  classical
  cases hph : s.phase with
  | loopStep i =>
    obtain ⟨hopOther, hdecB, hpropB⟩ := by simpa [hph] using hinv.phase_inv
    simp only [schedStep, hph]
    by_cases hcond : ((s.openInv (finInc hkn i)).isNone && s.curSelfDel) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      obtain ⟨hopenNone, _⟩ := hcond
      by_cases hN : s.localDel < (N : Int)
      · simp only [hN, ↓reduceIte]
        have hfreshB : s.nextBId ∉ s.invIds := fun hm =>
          Nat.lt_irrefl _ (hinv.invIds_lt s.nextBId hm)
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.envInvoke (finInc hkn i) ⟨s.nextBId, 0⟩
              hinv.envReach hopenNone hfreshB
            invIds_lt := fun bid h => by
              cases List.mem_cons.1 h with
              | inl he => subst he; exact Nat.lt_succ_self _
              | inr hm => exact Nat.lt_trans (hinv.invIds_lt bid hm) (Nat.lt_succ_self _)
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := fun q hq => by
              have hne : q ≠ finInc hkn i := fun he => by
                have hiLt : (finInc hkn i).val < k + 1 := i.isLt; subst he; omega
              simp [setAt_ne _ _ hne, hinv.openInv_active q hq]
            phase_inv := ⟨fun q hq => by simp [setAt_ne _ _ hq, hopOther q hq],
              hdecB, hpropB⟩ }
      · simp only [hN, ↓reduceIte]
        by_cases hlt : i.val + 1 < k + 1
        · simp only [hlt, ↓reduceDIte]
          exact
            { tick_eq := by simp [hinv.tick_eq]
              envReach := hinv.envReach
              invIds_lt := hinv.invIds_lt
              sentIds_lt := hinv.sentIds_lt
              recvdIds_lt := hinv.recvdIds_lt
              sent_lt := hinv.sent_lt
              pend_sub := hinv.pend_sub
              pend_nodup := hinv.pend_nodup
              ksaDec_sub_prop := hinv.ksaDec_sub_prop
              ksaDec_uniq := hinv.ksaDec_uniq
              ksaProp_uniq := hinv.ksaProp_uniq
              ksaDec_active := hinv.ksaDec_active
              ksaDec_len := hinv.ksaDec_len
              ksaProp_active := hinv.ksaProp_active
              openInv_active := hinv.openInv_active
              phase_inv := ⟨fun q _ => by
                by_cases hqi : q = finInc hkn i
                · subst hqi; exact hopenNone
                · exact hopOther q hqi,
                fun q k' w h => Nat.le_trans (hdecB q k' w h) (Nat.le_succ _),
                fun q k' v h => Nat.le_trans (hpropB q k' v h) (Nat.le_succ _)⟩ }
        · simp only [hlt, ↓reduceDIte]
          exact
            { tick_eq := by simp [hinv.tick_eq]
              envReach := hinv.envReach
              invIds_lt := hinv.invIds_lt
              sentIds_lt := hinv.sentIds_lt
              recvdIds_lt := hinv.recvdIds_lt
              sent_lt := hinv.sent_lt
              pend_sub := hinv.pend_sub
              pend_nodup := hinv.pend_nodup
              ksaDec_sub_prop := hinv.ksaDec_sub_prop
              ksaDec_uniq := hinv.ksaDec_uniq
              ksaProp_uniq := hinv.ksaProp_uniq
              ksaDec_active := hinv.ksaDec_active
              ksaDec_len := hinv.ksaDec_len
              ksaProp_active := hinv.ksaProp_active
              openInv_active := hinv.openInv_active
              phase_inv := fun q => by
                by_cases hqi : q = finInc hkn i
                · subst hqi; exact hopenNone
                · exact hopOther q hqi }
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hcs := hsafe s.toBEnv hinv.envReach (finInc hkn i)
      cases hns : B.nextStep (finInc hkn i) (s.bState (finInc hkn i)) with
      | idle =>
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := hinv.envReach
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := hinv.openInv_active
            phase_inv := ⟨hopOther, hdecB, hpropB⟩ }
      | internal nxt =>
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.algInternal (finInc hkn i) nxt hinv.envReach hns
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := hinv.openInv_active
            phase_inv := ⟨hopOther, hdecB, hpropB⟩ }
      | send to pay nxt =>
        have hfreshP : s.nextP2PId ∉ s.allSentIds := fun hm =>
          Nat.lt_irrefl _ (hinv.sentIds_lt s.nextP2PId hm)
        have hfreshR : s.nextP2PId ∉ s.allRecvdIds := fun hm =>
          Nat.lt_irrefl _ (hinv.recvdIds_lt s.nextP2PId hm)
        have hreach' := BEnvReachable.algSend (finInc hkn i) to pay s.nextP2PId nxt
          hinv.envReach hns hfreshP
        by_cases hself : to = finInc hkn i
        · subst hself
          simp only [beq_self_eq_true, ↓reduceIte]
          exact
            { tick_eq := by simp [hinv.tick_eq]
              envReach := hreach'
              invIds_lt := hinv.invIds_lt
              sentIds_lt := fun pid h => by
                cases List.mem_cons.1 h with
                | inl he => subst he; exact Nat.lt_succ_self _
                | inr hm => exact Nat.lt_trans (hinv.sentIds_lt pid hm) (Nat.lt_succ_self _)
              recvdIds_lt := fun rid hr =>
                Nat.lt_trans (hinv.recvdIds_lt rid hr) (Nat.lt_succ_self _)
              sent_lt := fun e he => by
                cases List.mem_cons.1 he with
                | inl heq => subst heq; exact ⟨List.mem_cons_self, by dsimp; omega⟩
                | inr hm =>
                  have ⟨h1, h2⟩ := hinv.sent_lt e hm
                  exact ⟨List.mem_cons_of_mem _ h1, Nat.lt_trans h2 (Nat.lt_succ_self _)⟩
              pend_sub := fun e he => by
                have ⟨h1, h2, h3⟩ := hinv.pend_sub e he
                exact ⟨List.mem_cons_of_mem _ h1, h2, Nat.lt_trans h3 (Nat.lt_succ_self _)⟩
              pend_nodup := hinv.pend_nodup
              ksaDec_sub_prop := hinv.ksaDec_sub_prop
              ksaDec_uniq := hinv.ksaDec_uniq
              ksaProp_uniq := hinv.ksaProp_uniq
              ksaDec_active := hinv.ksaDec_active
              ksaDec_len := hinv.ksaDec_len
              ksaProp_active := hinv.ksaProp_active
              openInv_active := hinv.openInv_active
              phase_inv := ⟨hopOther, hdecB, hpropB, List.mem_cons_self, hfreshR,
                fun e he => by have h3 := (hinv.pend_sub e he).2.2; dsimp; omega, by dsimp; omega⟩ }
        · have hbne : (to == finInc hkn i) = false := beq_false_of_ne hself
          simp only [hbne, Bool.false_eq_true, ↓reduceIte]
          have hpend_nd : ((s.pendingP2P ++ [(finInc hkn i, to, (⟨s.nextP2PId, pay⟩ : P2PMsg))]).map
              (fun e : Fin n × Fin n × P2PMsg => e.2.2.id)).Nodup := by
            rw [List.map_append, List.map_singleton]
            refine List.nodup_append.2 ⟨hinv.pend_nodup,
              List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
            intro a ha b hb heq
            rw [List.mem_singleton] at hb
            rw [List.mem_map] at ha
            obtain ⟨e, he, hea⟩ := ha
            have hlt := (hinv.pend_sub e he).2.2
            dsimp at hb
            omega
          exact
            { tick_eq := by simp [hinv.tick_eq]
              envReach := hreach'
              invIds_lt := hinv.invIds_lt
              sentIds_lt := fun pid h => by
                cases List.mem_cons.1 h with
                | inl he => subst he; exact Nat.lt_succ_self _
                | inr hm => exact Nat.lt_trans (hinv.sentIds_lt pid hm) (Nat.lt_succ_self _)
              recvdIds_lt := fun rid hr =>
                Nat.lt_trans (hinv.recvdIds_lt rid hr) (Nat.lt_succ_self _)
              sent_lt := fun e he => by
                cases List.mem_cons.1 he with
                | inl heq => subst heq; exact ⟨List.mem_cons_self, by dsimp; omega⟩
                | inr hm =>
                  have ⟨h1, h2⟩ := hinv.sent_lt e hm
                  exact ⟨List.mem_cons_of_mem _ h1, Nat.lt_trans h2 (Nat.lt_succ_self _)⟩
              pend_sub := fun e he => by
                rcases List.mem_append.1 he with hm | hs
                · have ⟨h1, h2, h3⟩ := hinv.pend_sub e hm
                  exact ⟨List.mem_cons_of_mem _ h1, h2, Nat.lt_trans h3 (Nat.lt_succ_self _)⟩
                · rw [List.mem_singleton] at hs; subst hs
                  exact ⟨List.mem_cons_self, hfreshR, by dsimp; omega⟩
              pend_nodup := hpend_nd
              ksaDec_sub_prop := hinv.ksaDec_sub_prop
              ksaDec_uniq := hinv.ksaDec_uniq
              ksaProp_uniq := hinv.ksaProp_uniq
              ksaDec_active := hinv.ksaDec_active
              ksaDec_len := hinv.ksaDec_len
              ksaProp_active := hinv.ksaProp_active
              openInv_active := hinv.openInv_active
              phase_inv := ⟨hopOther, hdecB, hpropB⟩ }
      | ksaPropose ksa val nxt =>
        have hfreshProp : ∀ v, (finInc hkn i, ksa, v) ∉ s.ksaProp := hcs.1 ksa val nxt hns
        have hnoDec : ∀ w', (finInc hkn i, ksa, w') ∉ s.ksaDec := fun w' hm => by
          obtain ⟨⟨v, hv⟩, _⟩ := hinv.ksaDec_sub_prop (finInc hkn i) ksa w' hm
          exact hfreshProp v hv
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.algKSAPropose (finInc hkn i) ksa val nxt
              hinv.envReach hns hfreshProp
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := fun q k' w' h => by
              have ⟨h1, h2⟩ := hinv.ksaDec_sub_prop q k' w' h
              exact ⟨⟨h1.choose, List.mem_cons_of_mem _ h1.choose_spec⟩,
                     ⟨h2.choose, List.mem_cons_of_mem _ h2.choose_spec⟩⟩
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := fun q k' v₁ v₂ h₁ h₂ => by
              cases List.mem_cons.1 h₁ with
              | inl he₁ =>
                injection he₁ with hq₁ hk₁; injection hk₁ with hkEq₁ hv₁
                cases List.mem_cons.1 h₂ with
                | inl he₂ =>
                  injection he₂ with _ hk₂; injection hk₂ with _ hv₂; exact hv₁.trans hv₂.symm
                | inr hm₂ => subst hq₁; subst hkEq₁; exact absurd hm₂ (hfreshProp v₂)
              | inr hm₁ =>
                cases List.mem_cons.1 h₂ with
                | inl he₂ =>
                  injection he₂ with hq₂ hk₂; injection hk₂ with hkEq₂ _
                  subst hq₂; subst hkEq₂; exact absurd hm₁ (hfreshProp v₁)
                | inr hm₂ => exact hinv.ksaProp_uniq q k' v₁ v₂ hm₁ hm₂
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := fun q k' v h => by
              cases List.mem_cons.1 h with
              | inl he => injection he with hq _; subst hq; exact i.isLt
              | inr hm => exact hinv.ksaProp_active q k' v hm
            openInv_active := hinv.openInv_active
            phase_inv := ⟨hopOther, hdecB, fun q k' v h => by
              cases List.mem_cons.1 h with
              | inl he => injection he with hq _; subst hq; exact Nat.le_refl _
              | inr hm => exact hpropB q k' v hm,
              List.mem_cons_self, hnoDec⟩ }
      | bcastDeliver sender m nxt =>
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.algBcastDeliver (finInc hkn i) sender m nxt hinv.envReach hns
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := hinv.openInv_active
            phase_inv := ⟨hopOther, hdecB, hpropB⟩ }
      | bcastReturn m nxt =>
        have hopenm : s.openInv (finInc hkn i) = some m := hcs.2 m nxt hns
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.algBcastReturn (finInc hkn i) m nxt hinv.envReach hns hopenm
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := fun q hq => by
              by_cases hqi : q = finInc hkn i
              · subst hqi; simp
              · simp [setAt_ne _ _ hqi, hinv.openInv_active q hq]
            phase_inv := ⟨fun q hq => by simp [setAt_ne _ _ hq, hopOther q hq], hdecB, hpropB⟩ }
  | selfRecv i msg =>
    have hpv := hinv.phase_inv
    rw [hph] at hpv
    dsimp only at hpv
    obtain ⟨hopOther, hdecB, hpropB, hsent, hfresh, hpne, hltP⟩ := hpv
    simp only [schedStep, hph]
    exact
      { tick_eq := by simp [hinv.tick_eq]
        envReach := BEnvReachable.envReceive (finInc hkn i) (finInc hkn i) msg
          hinv.envReach hsent hfresh
        invIds_lt := hinv.invIds_lt
        sentIds_lt := hinv.sentIds_lt
        recvdIds_lt := fun rid hr => by
          cases List.mem_cons.1 hr with
          | inl he => subst he; exact hltP
          | inr hm => exact hinv.recvdIds_lt rid hm
        sent_lt := hinv.sent_lt
        pend_sub := fun e he => by
          have ⟨h1, h2, h3⟩ := hinv.pend_sub e he
          refine ⟨h1, ?_, h3⟩
          intro hm
          cases List.mem_cons.1 hm with
          | inl hid => exact absurd hid (hpne e he)
          | inr hmr => exact h2 hmr
        pend_nodup := hinv.pend_nodup
        ksaDec_sub_prop := hinv.ksaDec_sub_prop
        ksaDec_uniq := hinv.ksaDec_uniq
        ksaProp_uniq := hinv.ksaProp_uniq
        ksaDec_active := hinv.ksaDec_active
        ksaDec_len := hinv.ksaDec_len
        ksaProp_active := hinv.ksaProp_active
        openInv_active := hinv.openInv_active
        phase_inv := ⟨hopOther, hdecB, hpropB⟩ }
  | loopKSADecide i ksa val =>
    have hpv := hinv.phase_inv
    rw [hph] at hpv
    dsimp only at hpv
    obtain ⟨hopOther, hdecB, hpropB, hpropMem, hnoDec⟩ := hpv
    simp only [schedStep, hph]
    let pi := finInc hkn i
    let pk := finInc hkn ⟨k - 1, by omega⟩
    let w : Nat := if i.val = k && allDecidedBelow k hkn s.ksaDec ksa then
        match decidedAt s.ksaDec pk ksa with | some wk => wk | none => val
      else val
    have ⟨hlen', hdcm'⟩ := loop_ksaDec_len_le hkn hk s.ksaDec i pi rfl ksa val w
      hinv.ksaDec_uniq hdecB hnoDec rfl hinv.ksaDec_len
    have hvalProp : ∃ q, (q, ksa, w) ∈ s.ksaProp := by
      by_cases heqK : i.val = k ∧ allDecidedBelow k hkn s.ksaDec ksa = true
      · obtain ⟨hik, hall⟩ := heqK
        obtain ⟨wk, hwkEq⟩ := (allDecidedBelow_true_iff k hkn s.ksaDec ksa).1 hall ⟨k - 1, by omega⟩
        have hwkEq' : decidedAt s.ksaDec pk ksa = some wk := hwkEq
        have htrue : (decide (i.val = k) && allDecidedBelow k hkn s.ksaDec ksa) = true := by
          simp [hik, hall]
        have hwEq : w = wk := by
          dsimp only [w]
          simp only [htrue, ↓reduceIte, hwkEq']
        rw [hwEq]
        exact (hinv.ksaDec_sub_prop pk ksa wk (decidedAt_isSome_mem hwkEq)).2
      · have hwEq : w = val := by
          by_cases hik : i.val = k
          · have hf : allDecidedBelow k hkn s.ksaDec ksa = false := by
              cases hb : allDecidedBelow k hkn s.ksaDec ksa with
              | false => rfl
              | true => exact absurd ⟨hik, hb⟩ heqK
            simp [w, hik, hf]
          · simp [w, hik]
        rw [hwEq]
        exact ⟨pi, hpropMem⟩
    have hreach' := BEnvReachable.envKSADecide pi ksa w hinv.envReach
      ⟨val, hpropMem⟩ hnoDec hvalProp hdcm'
    have hsub' : ∀ q k' w', (q, k', w') ∈ (pi, ksa, w) :: s.ksaDec →
        (∃ v, (q, k', v) ∈ s.ksaProp) ∧ (∃ q₀, (q₀, k', w') ∈ s.ksaProp) := by
      intro q k' w' hm
      cases List.mem_cons.1 hm with
      | inl he =>
        injection he with hq hk'; injection hk' with hkEq hwEq
        subst hq; subst hkEq; subst hwEq
        exact ⟨⟨val, hpropMem⟩, hvalProp⟩
      | inr hm' => exact hinv.ksaDec_sub_prop q k' w' hm'
    have huniq' : ∀ q k' w₁ w₂, (q, k', w₁) ∈ (pi, ksa, w) :: s.ksaDec →
        (q, k', w₂) ∈ (pi, ksa, w) :: s.ksaDec → w₁ = w₂ := by
      intro q k' w₁ w₂ h₁ h₂
      cases List.mem_cons.1 h₁ with
      | inl he₁ =>
        injection he₁ with hq₁ hk₁; injection hk₁ with hkEq₁ hw₁
        cases List.mem_cons.1 h₂ with
        | inl he₂ =>
          injection he₂ with _ hk₂; injection hk₂ with _ hw₂; exact hw₁.trans hw₂.symm
        | inr hm₂ => subst hq₁; subst hkEq₁; exact absurd hm₂ (hnoDec w₂)
      | inr hm₁ =>
        cases List.mem_cons.1 h₂ with
        | inl he₂ =>
          injection he₂ with hq₂ hk₂; injection hk₂ with hkEq₂ _
          subst hq₂; subst hkEq₂; exact absurd hm₁ (hnoDec w₁)
        | inr hm₂ => exact hinv.ksaDec_uniq q k' w₁ w₂ hm₁ hm₂
    have hact' : ∀ q k' w', (q, k', w') ∈ (pi, ksa, w) :: s.ksaDec → q.val < k + 1 := by
      intro q k' w' hm
      cases List.mem_cons.1 hm with
      | inl he => injection he with hq _; subst hq; exact i.isLt
      | inr hm' => exact hinv.ksaDec_active q k' w' hm'
    have hbound' : ∀ q k' w', (q, k', w') ∈ (pi, ksa, w) :: s.ksaDec → q.val ≤ i.val := by
      intro q k' w' hm
      cases List.mem_cons.1 hm with
      | inl he => injection he with hq _; subst hq; exact Nat.le_refl _
      | inr hm' => exact hdecB q k' w' hm'
    by_cases htrig : (i.val + 1 = k && allDecidedBelow k hkn ((pi, ksa, w) :: s.ksaDec) ksa) = true
    · have htrig' := htrig
      dsimp only [pi, pk, w] at htrig'
      simp only [htrig', ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htrig
      have hik1 : i.val = k - 1 := by omega
      have hiEq : i = ⟨k - 1, by omega⟩ := Fin.ext hik1
      refine
        { tick_eq := by simp [hinv.tick_eq]
          envReach := hreach'
          invIds_lt := hinv.invIds_lt
          sentIds_lt := hinv.sentIds_lt
          recvdIds_lt := hinv.recvdIds_lt
          sent_lt := hinv.sent_lt
          pend_sub := hinv.pend_sub
          pend_nodup := hinv.pend_nodup
          ksaDec_sub_prop := hsub'
          ksaDec_uniq := huniq'
          ksaProp_uniq := hinv.ksaProp_uniq
          ksaDec_active := hact'
          ksaDec_len := hlen'
          ksaProp_active := hinv.ksaProp_active
          openInv_active := hinv.openInv_active
          phase_inv := ⟨fun q hq => hopOther q (by simpa [hiEq] using hq),
            fun q k' w' hm => by simpa [hik1] using hbound' q k' w' hm,
            fun q k' v hm => by simpa [hik1] using hpropB q k' v hm⟩ }
    · have htrig' := htrig
      dsimp only [pi, pk, w] at htrig'
      simp only [htrig', Bool.false_eq_true, ↓reduceIte]
      exact
        { tick_eq := by simp [hinv.tick_eq]
          envReach := hreach'
          invIds_lt := hinv.invIds_lt
          sentIds_lt := hinv.sentIds_lt
          recvdIds_lt := hinv.recvdIds_lt
          sent_lt := hinv.sent_lt
          pend_sub := hinv.pend_sub
          pend_nodup := hinv.pend_nodup
          ksaDec_sub_prop := hsub'
          ksaDec_uniq := huniq'
          ksaProp_uniq := hinv.ksaProp_uniq
          ksaDec_active := hact'
          ksaDec_len := hlen'
          ksaProp_active := hinv.ksaProp_active
          openInv_active := hinv.openInv_active
          phase_inv := ⟨hopOther, hbound', hpropB⟩ }
  | drainL23 =>
    have hpv := hinv.phase_inv
    rw [hph] at hpv
    dsimp only at hpv
    obtain ⟨hopOther, hdecB, hpropB⟩ := hpv
    simp only [schedStep, hph]
    let pk := finInc hkn ⟨k - 1, by omega⟩
    let pk1 := finInc hkn ⟨k, Nat.lt_succ_self k⟩
    cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg => e.1 == pk && e.2.1 == pk1)
        s.pendingP2P with
    | none =>
      exact
        { tick_eq := by simp [hinv.tick_eq]
          envReach := hinv.envReach
          invIds_lt := hinv.invIds_lt
          sentIds_lt := hinv.sentIds_lt
          recvdIds_lt := hinv.recvdIds_lt
          sent_lt := hinv.sent_lt
          pend_sub := hinv.pend_sub
          pend_nodup := hinv.pend_nodup
          ksaDec_sub_prop := hinv.ksaDec_sub_prop
          ksaDec_uniq := hinv.ksaDec_uniq
          ksaProp_uniq := hinv.ksaProp_uniq
          ksaDec_active := hinv.ksaDec_active
          ksaDec_len := hinv.ksaDec_len
          ksaProp_active := hinv.ksaProp_active
          openInv_active := hinv.openInv_active
          phase_inv := ⟨hopOther, hdecB, hpropB⟩ }
    | some yr =>
      rcases yr with ⟨⟨ps', pr', msg⟩, rest⟩
      have ⟨hm, hpred⟩ := popFirst_mem hpop
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨hps, hpr⟩ := hpred
      have ⟨hsent, hfresh, hltP⟩ := hinv.pend_sub _ hm
      have hsent' : (pk, pk1, msg) ∈ s.allSent := by rw [← hps, ← hpr]; exact hsent
      exact
        { tick_eq := by simp [hinv.tick_eq]
          envReach := BEnvReachable.envReceive pk pk1 msg hinv.envReach hsent' hfresh
          invIds_lt := hinv.invIds_lt
          sentIds_lt := hinv.sentIds_lt
          recvdIds_lt := fun rid hr => by
            cases List.mem_cons.1 hr with
            | inl he => subst he; exact hltP
            | inr hmr => exact hinv.recvdIds_lt rid hmr
          sent_lt := hinv.sent_lt
          pend_sub := fun e he => by
            have hOrig := popFirst_mem_rest hpop he
            have ⟨h1, h2, h3⟩ := hinv.pend_sub e hOrig
            refine ⟨h1, ?_, h3⟩
            intro hr
            cases List.mem_cons.1 hr with
            | inl hid => exact popFirst_nodup_ne (fun x => x.2.2.id) hpop hinv.pend_nodup he hid
            | inr hmr => exact h2 hmr
          pend_nodup := popFirst_nodup_map (fun x => x.2.2.id) hpop hinv.pend_nodup
          ksaDec_sub_prop := hinv.ksaDec_sub_prop
          ksaDec_uniq := hinv.ksaDec_uniq
          ksaProp_uniq := hinv.ksaProp_uniq
          ksaDec_active := hinv.ksaDec_active
          ksaDec_len := hinv.ksaDec_len
          ksaProp_active := hinv.ksaProp_active
          openInv_active := hinv.openInv_active
          phase_inv := ⟨hopOther, hdecB, hpropB⟩ }
  | suffixStep slot =>
    have hopenNone : ∀ q, s.openInv q = none := by
      have hpv := hinv.phase_inv
      rw [hph] at hpv
      exact hpv
    simp only [schedStep, hph]
    let pIdx : Fin (k + 1) := ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩
    let p := finInc hkn pIdx
    by_cases hev : slot % 2 = 0
    · simp only [hev, ↓reduceIte]
      cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg => e.2.1 == p) s.pendingP2P with
      | none =>
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := hinv.envReach
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := hinv.openInv_active
            phase_inv := hopenNone }
      | some yr =>
        rcases yr with ⟨⟨ps', pr', msg⟩, rest⟩
        have ⟨hm, hpred⟩ := popFirst_mem hpop
        simp only [beq_iff_eq] at hpred
        have ⟨hsent, hfresh, hltP⟩ := hinv.pend_sub _ hm
        have hsent' : (ps', p, msg) ∈ s.allSent := by rw [← hpred]; exact hsent
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.envReceive ps' p msg hinv.envReach hsent' hfresh
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := fun rid hr => by
              cases List.mem_cons.1 hr with
              | inl he => subst he; exact hltP
              | inr hmr => exact hinv.recvdIds_lt rid hmr
            sent_lt := hinv.sent_lt
            pend_sub := fun e he => by
              have hOrig := popFirst_mem_rest hpop he
              have ⟨h1, h2, h3⟩ := hinv.pend_sub e hOrig
              refine ⟨h1, ?_, h3⟩
              intro hr
              cases List.mem_cons.1 hr with
              | inl hid => exact popFirst_nodup_ne (fun x => x.2.2.id) hpop hinv.pend_nodup he hid
              | inr hmr => exact h2 hmr
            pend_nodup := popFirst_nodup_map (fun x => x.2.2.id) hpop hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := hinv.openInv_active
            phase_inv := hopenNone }
    · simp only [hev, ↓reduceIte]
      have hcs := hsafe s.toBEnv hinv.envReach p
      cases hns : B.nextStep p (s.bState p) with
      | idle =>
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := hinv.envReach
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := hinv.openInv_active
            phase_inv := hopenNone }
      | internal nxt =>
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.algInternal p nxt hinv.envReach hns
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := hinv.openInv_active
            phase_inv := hopenNone }
      | send to pay nxt =>
        have hfreshP : s.nextP2PId ∉ s.allSentIds := fun hm =>
          Nat.lt_irrefl _ (hinv.sentIds_lt s.nextP2PId hm)
        have hfreshR : s.nextP2PId ∉ s.allRecvdIds := fun hm =>
          Nat.lt_irrefl _ (hinv.recvdIds_lt s.nextP2PId hm)
        have hpend_nd : ((s.pendingP2P ++ [(p, to, (⟨s.nextP2PId, pay⟩ : P2PMsg))]).map
            (fun e : Fin n × Fin n × P2PMsg => e.2.2.id)).Nodup := by
          rw [List.map_append, List.map_singleton]
          refine List.nodup_append.2 ⟨hinv.pend_nodup,
            List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
          intro a ha b hb heq
          rw [List.mem_singleton] at hb
          rw [List.mem_map] at ha
          obtain ⟨e, he, hea⟩ := ha
          have hlt := (hinv.pend_sub e he).2.2
          dsimp at hb
          omega
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.algSend p to pay s.nextP2PId nxt hinv.envReach hns hfreshP
            invIds_lt := hinv.invIds_lt
            sentIds_lt := fun pid h => by
              cases List.mem_cons.1 h with
              | inl he => subst he; exact Nat.lt_succ_self _
              | inr hm => exact Nat.lt_trans (hinv.sentIds_lt pid hm) (Nat.lt_succ_self _)
            recvdIds_lt := fun rid hr =>
              Nat.lt_trans (hinv.recvdIds_lt rid hr) (Nat.lt_succ_self _)
            sent_lt := fun e he => by
              cases List.mem_cons.1 he with
              | inl heq => subst heq; exact ⟨List.mem_cons_self, by dsimp; omega⟩
              | inr hm =>
                have ⟨h1, h2⟩ := hinv.sent_lt e hm
                exact ⟨List.mem_cons_of_mem _ h1, Nat.lt_trans h2 (Nat.lt_succ_self _)⟩
            pend_sub := fun e he => by
              rcases List.mem_append.1 he with hm | hs
              · have ⟨h1, h2, h3⟩ := hinv.pend_sub e hm
                exact ⟨List.mem_cons_of_mem _ h1, h2, Nat.lt_trans h3 (Nat.lt_succ_self _)⟩
              · rw [List.mem_singleton] at hs; subst hs
                exact ⟨List.mem_cons_self, hfreshR, by dsimp; omega⟩
            pend_nodup := hpend_nd
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := hinv.openInv_active
            phase_inv := hopenNone }
      | ksaPropose ksa val nxt =>
        have hfreshProp : ∀ v, (p, ksa, v) ∉ s.ksaProp := hcs.1 ksa val nxt hns
        have hnoDec : ∀ w', (p, ksa, w') ∉ s.ksaDec := fun w' hm => by
          obtain ⟨⟨v, hv⟩, _⟩ := hinv.ksaDec_sub_prop p ksa w' hm
          exact hfreshProp v hv
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.algKSAPropose p ksa val nxt hinv.envReach hns hfreshProp
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := fun q k' w' h => by
              have ⟨h1, h2⟩ := hinv.ksaDec_sub_prop q k' w' h
              exact ⟨⟨h1.choose, List.mem_cons_of_mem _ h1.choose_spec⟩,
                     ⟨h2.choose, List.mem_cons_of_mem _ h2.choose_spec⟩⟩
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := fun q k' v₁ v₂ h₁ h₂ => by
              cases List.mem_cons.1 h₁ with
              | inl he₁ =>
                injection he₁ with hq₁ hk₁; injection hk₁ with hkEq₁ hv₁
                cases List.mem_cons.1 h₂ with
                | inl he₂ =>
                  injection he₂ with _ hk₂; injection hk₂ with _ hv₂; exact hv₁.trans hv₂.symm
                | inr hm₂ => subst hq₁; subst hkEq₁; exact absurd hm₂ (hfreshProp v₂)
              | inr hm₁ =>
                cases List.mem_cons.1 h₂ with
                | inl he₂ =>
                  injection he₂ with hq₂ hk₂; injection hk₂ with hkEq₂ _
                  subst hq₂; subst hkEq₂; exact absurd hm₁ (hfreshProp v₁)
                | inr hm₂ => exact hinv.ksaProp_uniq q k' v₁ v₂ hm₁ hm₂
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := fun q k' v h => by
              cases List.mem_cons.1 h with
              | inl he => injection he with hq _; subst hq; exact pIdx.isLt
              | inr hm => exact hinv.ksaProp_active q k' v hm
            openInv_active := hinv.openInv_active
            phase_inv := ⟨hopenNone, List.mem_cons_self, hnoDec⟩ }
      | bcastDeliver sender m nxt =>
        exact
          { tick_eq := by simp [hinv.tick_eq]
            envReach := BEnvReachable.algBcastDeliver p sender m nxt hinv.envReach hns
            invIds_lt := hinv.invIds_lt
            sentIds_lt := hinv.sentIds_lt
            recvdIds_lt := hinv.recvdIds_lt
            sent_lt := hinv.sent_lt
            pend_sub := hinv.pend_sub
            pend_nodup := hinv.pend_nodup
            ksaDec_sub_prop := hinv.ksaDec_sub_prop
            ksaDec_uniq := hinv.ksaDec_uniq
            ksaProp_uniq := hinv.ksaProp_uniq
            ksaDec_active := hinv.ksaDec_active
            ksaDec_len := hinv.ksaDec_len
            ksaProp_active := hinv.ksaProp_active
            openInv_active := hinv.openInv_active
            phase_inv := hopenNone }
      | bcastReturn m nxt =>
        have hopenm := hcs.2 m nxt hns
        dsimp only [SchedState.toBEnv] at hopenm
        rw [hopenNone p] at hopenm
        cases hopenm
  | suffixKSADecide i ksa val _ =>
    have hpv := hinv.phase_inv
    rw [hph] at hpv
    dsimp only at hpv
    obtain ⟨hopenNone, hpropMem, hnoDec⟩ := hpv
    simp only [schedStep, hph]
    let p := finInc hkn i
    let w := oracleKSAVal k s.ksaDec ksa val
    have hsubAll : ∀ q k' w', (q, k', w') ∈ s.ksaDec → ∃ q₀, (q₀, k', w') ∈ s.ksaProp :=
      fun q k' w' h => (hinv.ksaDec_sub_prop q k' w' h).2
    have ⟨hvalProp, hdcm, hlen'⟩ := oracleKSAVal_valid k (by omega) s.ksaDec s.ksaProp
      p ksa val hsubAll hpropMem (hinv.ksaDec_len ksa)
    exact
      { tick_eq := by simp [hinv.tick_eq]
        envReach := BEnvReachable.envKSADecide p ksa w hinv.envReach
          ⟨val, hpropMem⟩ hnoDec hvalProp hdcm
        invIds_lt := hinv.invIds_lt
        sentIds_lt := hinv.sentIds_lt
        recvdIds_lt := hinv.recvdIds_lt
        sent_lt := hinv.sent_lt
        pend_sub := hinv.pend_sub
        pend_nodup := hinv.pend_nodup
        ksaDec_sub_prop := fun q k' w' hm => by
          cases List.mem_cons.1 hm with
          | inl he =>
            injection he with hq hk'; injection hk' with hkEq hwEq
            subst hq; subst hkEq; subst hwEq
            exact ⟨⟨val, hpropMem⟩, hvalProp⟩
          | inr hm' => exact hinv.ksaDec_sub_prop q k' w' hm'
        ksaDec_uniq := fun q k' w₁ w₂ h₁ h₂ => by
          cases List.mem_cons.1 h₁ with
          | inl he₁ =>
            injection he₁ with hq₁ hk₁; injection hk₁ with hkEq₁ hw₁
            cases List.mem_cons.1 h₂ with
            | inl he₂ =>
              injection he₂ with _ hk₂; injection hk₂ with _ hw₂; exact hw₁.trans hw₂.symm
            | inr hm₂ => subst hq₁; subst hkEq₁; exact absurd hm₂ (hnoDec w₂)
          | inr hm₁ =>
            cases List.mem_cons.1 h₂ with
            | inl he₂ =>
              injection he₂ with hq₂ hk₂; injection hk₂ with hkEq₂ _
              subst hq₂; subst hkEq₂; exact absurd hm₁ (hnoDec w₁)
            | inr hm₂ => exact hinv.ksaDec_uniq q k' w₁ w₂ hm₁ hm₂
        ksaProp_uniq := hinv.ksaProp_uniq
        ksaDec_active := fun q k' w' hm => by
          cases List.mem_cons.1 hm with
          | inl he => injection he with hq _; subst hq; exact i.isLt
          | inr hm' => exact hinv.ksaDec_active q k' w' hm'
        ksaDec_len := hlen' hinv.ksaDec_len
        ksaProp_active := hinv.ksaProp_active
        openInv_active := hinv.openInv_active
        phase_inv := hopenNone }

/-- `SchedInv` holds at every tick `t` of `runSchedState`. -/
theorem runSchedState_inv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) (t : Nat) :
    SchedInv hkn hk B t (runSchedState hkn hk N B t) := by
  induction t with
  | zero => exact schedInv_zero hkn hk B
  | succ t ih => exact schedInv_step hkn hk N B hsafe ih

end AlphaInvariants

/-! ## Section 4: Prefix Trace Invariants and `Lemmas 5–10` for `α^+` -/

section TraceInvariants

/-- Single-step state-transition and emitted-step summary for `schedStep`. -/
structure SchedStepSummary {n k : Nat} (B : BImpl n)
    (s s' : SchedState n k B.State) (step? : Option (CAMPStep n)) : Prop where
  bState_spec : match step? with
    | none => s'.bState = s.bState
    | some stp =>
      (∀ q, q ≠ stp.proc → s'.bState q = s.bState q) ∧
      match stp.act with
      | .bcastInvoke msg =>
        s'.bState stp.proc = B.onBcastInvoke stp.proc (s.bState stp.proc) msg
      | .receive sender msg =>
        s'.bState stp.proc = B.onReceive stp.proc (s.bState stp.proc) sender msg
      | .ksaDecide ksa val =>
        s'.bState stp.proc = B.onKSADecide stp.proc (s.bState stp.proc) ksa val
      | .localStep =>
        (B.nextStep stp.proc (s.bState stp.proc) matches .internal _) →
          ∃ next, B.nextStep stp.proc (s.bState stp.proc) = .internal next ∧
            s'.bState stp.proc = next
      | .send to msg =>
        ∃ next, B.nextStep stp.proc (s.bState stp.proc) = .send to msg.payload next ∧
          s'.bState stp.proc = next
      | .ksaPropose ksa val =>
        ∃ next, B.nextStep stp.proc (s.bState stp.proc) = .ksaPropose ksa val next ∧
          s'.bState stp.proc = next
      | .bcastDeliver sender msg =>
        ∃ next, B.nextStep stp.proc (s.bState stp.proc) = .bcastDeliver sender msg next ∧
          s'.bState stp.proc = next
      | .bcastReturn msg =>
        ∃ next, B.nextStep stp.proc (s.bState stp.proc) = .bcastReturn msg next ∧
          s'.bState stp.proc = next
  nextBId_le : s.nextBId ≤ s'.nextBId
  nextP2PId_le : s.nextP2PId ≤ s'.nextP2PId
  allSent_mono : ∀ e ∈ s.allSent, e ∈ s'.allSent
  allRecvd_mono : ∀ r ∈ s.allRecvdIds, r ∈ s'.allRecvdIds
  ksaProp_mono : ∀ e ∈ s.ksaProp, e ∈ s'.ksaProp
  ksaDec_mono : ∀ e ∈ s.ksaDec, e ∈ s'.ksaDec
  bcastInvoke_spec : ∀ p m, step? = some ⟨p, .bcastInvoke m⟩ →
    m.id = s.nextBId ∧ s'.nextBId = s.nextBId + 1 ∧ s.openInv p = none ∧ s'.openInv p = some m
  bcastReturn_spec : ∀ p m, step? = some ⟨p, .bcastReturn m⟩ →
    s.openInv p = some m ∧ s'.openInv p = none
  openInv_change : ∀ p, s'.openInv p = s.openInv p ∨
    (∃ m, s.openInv p = none ∧ s'.openInv p = some m ∧ step? = some ⟨p, .bcastInvoke m⟩) ∨
    (∃ m, s.openInv p = some m ∧ s'.openInv p = none ∧ step? = some ⟨p, .bcastReturn m⟩)
  send_spec : ∀ p to m, step? = some ⟨p, .send to m⟩ →
    m.id = s.nextP2PId ∧ s'.nextP2PId = s.nextP2PId + 1 ∧ (p, to, m) ∈ s'.allSent
  allSent_new : ∀ e, e ∈ s'.allSent → e ∉ s.allSent → step? = some ⟨e.1, .send e.2.1 e.2.2⟩
  recv_spec : ∀ pr ps m, step? = some ⟨pr, .receive ps m⟩ →
    (ps, pr, m) ∈ s.allSent ∧ m.id ∉ s.allRecvdIds ∧ m.id ∈ s'.allRecvdIds
  ksaProp_new : ∀ e, e ∈ s'.ksaProp → e ∉ s.ksaProp →
    step? = some ⟨e.1, .ksaPropose e.2.1 e.2.2⟩
  ksaPropose_spec : ∀ p ksa v, step? = some ⟨p, .ksaPropose ksa v⟩ →
    (∀ v', (p, ksa, v') ∉ s.ksaProp) ∧ (p, ksa, v) ∈ s'.ksaProp
  ksaDecide_spec : ∀ p ksa w, step? = some ⟨p, .ksaDecide ksa w⟩ →
    (∀ w', (p, ksa, w') ∉ s.ksaDec) ∧ (p, ksa, w) ∈ s'.ksaDec

private theorem schedStepSummary_none {n k : Nat} {B : BImpl n}
    {s s' : SchedState n k B.State}
    (hb : s'.bState = s.bState)
    (hnb : s'.nextBId = s.nextBId) (hnp : s'.nextP2PId = s.nextP2PId)
    (ho : s'.openInv = s.openInv) (hs : s'.allSent = s.allSent)
    (hr : s'.allRecvdIds = s.allRecvdIds) (hkp : s'.ksaProp = s.ksaProp)
    (hkd : s'.ksaDec = s.ksaDec) :
    SchedStepSummary B s s' none :=
  { bState_spec := hb
    nextBId_le := Nat.le_of_eq hnb.symm
    nextP2PId_le := Nat.le_of_eq hnp.symm
    allSent_mono := fun _ h => by rw [hs]; exact h
    allRecvd_mono := fun _ h => by rw [hr]; exact h
    ksaProp_mono := fun _ h => by rw [hkp]; exact h
    ksaDec_mono := fun _ h => by rw [hkd]; exact h
    bcastInvoke_spec := fun _ _ h => by cases h
    bcastReturn_spec := fun _ _ h => by cases h
    openInv_change := fun _ => Or.inl (by rw [ho])
    send_spec := fun _ _ _ h => by cases h
    allSent_new := fun _ hm hn => absurd (by rwa [hs] at hm) hn
    recv_spec := fun _ _ _ h => by cases h
    ksaProp_new := fun _ hm hn => absurd (by rwa [hkp] at hm) hn
    ksaPropose_spec := fun _ _ _ h => by cases h
    ksaDecide_spec := fun _ _ _ h => by cases h }

private theorem schedStepSummary_localStep {n k : Nat} {B : BImpl n}
    {s s' : SchedState n k B.State} {p : Fin n}
    (hb : (∀ q, q ≠ p → s'.bState q = s.bState q) ∧
      ((B.nextStep p (s.bState p) matches .internal _) →
        ∃ next, B.nextStep p (s.bState p) = .internal next ∧ s'.bState p = next))
    (hnb : s'.nextBId = s.nextBId) (hnp : s'.nextP2PId = s.nextP2PId)
    (ho : s'.openInv = s.openInv) (hs : s'.allSent = s.allSent)
    (hr : s'.allRecvdIds = s.allRecvdIds) (hkp : s'.ksaProp = s.ksaProp)
    (hkd : s'.ksaDec = s.ksaDec) :
    SchedStepSummary B s s' (some ⟨p, .localStep⟩) :=
  { bState_spec := hb
    nextBId_le := Nat.le_of_eq hnb.symm
    nextP2PId_le := Nat.le_of_eq hnp.symm
    allSent_mono := fun _ h => by rw [hs]; exact h
    allRecvd_mono := fun _ h => by rw [hr]; exact h
    ksaProp_mono := fun _ h => by rw [hkp]; exact h
    ksaDec_mono := fun _ h => by rw [hkd]; exact h
    bcastInvoke_spec := fun _ _ h => by cases h
    bcastReturn_spec := fun _ _ h => by cases h
    openInv_change := fun _ => Or.inl (by rw [ho])
    send_spec := fun _ _ _ h => by cases h
    allSent_new := fun _ hm hn => absurd (by rwa [hs] at hm) hn
    recv_spec := fun _ _ _ h => by cases h
    ksaProp_new := fun _ hm hn => absurd (by rwa [hkp] at hm) hn
    ksaPropose_spec := fun _ _ _ h => by cases h
    ksaDecide_spec := fun _ _ _ h => by cases h }

private theorem schedStepSummary_bcastDeliver {n k : Nat} {B : BImpl n}
    {s s' : SchedState n k B.State} {p q : Fin n} {m : BMsg}
    (hb : (∀ q₀, q₀ ≠ p → s'.bState q₀ = s.bState q₀) ∧
      ∃ next, B.nextStep p (s.bState p) = .bcastDeliver q m next ∧ s'.bState p = next)
    (hnb : s'.nextBId = s.nextBId) (hnp : s'.nextP2PId = s.nextP2PId)
    (ho : s'.openInv = s.openInv) (hs : s'.allSent = s.allSent)
    (hr : s'.allRecvdIds = s.allRecvdIds) (hkp : s'.ksaProp = s.ksaProp)
    (hkd : s'.ksaDec = s.ksaDec) :
    SchedStepSummary B s s' (some ⟨p, .bcastDeliver q m⟩) :=
  { bState_spec := hb
    nextBId_le := Nat.le_of_eq hnb.symm
    nextP2PId_le := Nat.le_of_eq hnp.symm
    allSent_mono := fun _ h => by rw [hs]; exact h
    allRecvd_mono := fun _ h => by rw [hr]; exact h
    ksaProp_mono := fun _ h => by rw [hkp]; exact h
    ksaDec_mono := fun _ h => by rw [hkd]; exact h
    bcastInvoke_spec := fun _ _ h => by cases h
    bcastReturn_spec := fun _ _ h => by cases h
    openInv_change := fun _ => Or.inl (by rw [ho])
    send_spec := fun _ _ _ h => by cases h
    allSent_new := fun _ hm hn => absurd (by rwa [hs] at hm) hn
    recv_spec := fun _ _ _ h => by cases h
    ksaProp_new := fun _ hm hn => absurd (by rwa [hkp] at hm) hn
    ksaPropose_spec := fun _ _ _ h => by cases h
    ksaDecide_spec := fun _ _ _ h => by cases h }

private theorem schedStep_summary {n k : Nat} {hkn : k + 1 ≤ n} {hk : 2 ≤ k} {N : Nat}
    {B : BImpl n} (s : SchedState n k B.State) (hsafe : BImplClientSafe k B)
    (hinv : SchedInv hkn hk B s.tick s) :
    SchedStepSummary B s (schedStep hkn hk N B s).1 (schedStep hkn hk N B s).2 := by
  cases hph : s.phase with
  | loopStep i =>
    simp only [schedStep, hph]
    by_cases hc : ((s.openInv (finInc hkn i)).isNone && s.curSelfDel) = true
    · simp only [hc, ↓reduceIte]
      by_cases hn : s.localDel < (N : Int)
      · simp only [hn, ↓reduceIte]
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        refine
          { nextBId_le := Nat.le_succ _
            nextP2PId_le := Nat.le_refl _
            allSent_mono := fun _ h => h
            allRecvd_mono := fun _ h => h
            ksaProp_mono := fun _ h => h
            ksaDec_mono := fun _ h => h
            bcastInvoke_spec := fun p m h => by
              simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.bcastInvoke.injEq] at h
              obtain ⟨hp, rfl⟩ := h; subst hp; exact ⟨rfl, rfl, hc.1, setAt_self _ _ _⟩
            bcastReturn_spec := fun _ _ h => by cases h
            openInv_change := fun p => by
              by_cases hp : p = finInc hkn i
              · subst hp; exact Or.inr (Or.inl ⟨⟨s.nextBId, 0⟩, hc.1, setAt_self _ _ _, rfl⟩)
              · exact Or.inl (setAt_ne _ _ hp)
            send_spec := fun _ _ _ h => by cases h
            allSent_new := fun _ hm hn' => absurd hm hn'
            recv_spec := fun _ _ _ h => by cases h
            ksaProp_new := fun _ hm hn' => absurd hm hn'
            ksaPropose_spec := fun _ _ _ h => by cases h
            ksaDecide_spec := fun _ _ _ h => by cases h
            bState_spec := ⟨fun q hq => setAt_ne _ _ hq, setAt_self _ _ _⟩ }
      · simp only [hn, ↓reduceIte]
        by_cases hl : i.val + 1 < k + 1 <;> simp only [hl, ↓reduceDIte] <;>
          exact schedStepSummary_none rfl rfl rfl rfl rfl rfl rfl rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hcs := hsafe s.toBEnv hinv.envReach (finInc hkn i)
      cases hns : B.nextStep (finInc hkn i) (s.bState (finInc hkn i)) with
      | idle =>
        refine schedStepSummary_localStep ⟨fun _ _ => rfl, fun hm => ?_⟩ rfl rfl rfl rfl rfl rfl rfl
        rw [hns] at hm; cases hm
      | internal nxt =>
        exact schedStepSummary_localStep
          ⟨fun q hq => setAt_ne _ _ hq, fun _ => ⟨nxt, hns, setAt_self _ _ _⟩⟩
          rfl rfl rfl rfl rfl rfl rfl
      | send to pay nxt =>
        dsimp only
        by_cases hs : (to == finInc hkn i) = true
        · simp only [hs, ↓reduceIte]
          refine
            { nextBId_le := Nat.le_refl _
              nextP2PId_le := Nat.le_succ _
              allSent_mono := fun _ h => List.mem_cons_of_mem _ h
              allRecvd_mono := fun _ h => h
              ksaProp_mono := fun _ h => h
              ksaDec_mono := fun _ h => h
              bcastInvoke_spec := fun _ _ h => by cases h
              bcastReturn_spec := fun _ _ h => by cases h
              openInv_change := fun _ => Or.inl rfl
              send_spec := fun p to' m h => by
                simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.send.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨rfl, rfl, List.mem_cons_self⟩
              allSent_new := fun e hm hn' => by
                cases List.mem_cons.1 hm with
                | inl hx => rw [hx]
                | inr htail => exact absurd htail hn'
              recv_spec := fun _ _ _ h => by cases h
              ksaProp_new := fun _ hm hn' => absurd hm hn'
              ksaPropose_spec := fun _ _ _ h => by cases h
              ksaDecide_spec := fun _ _ _ h => by cases h
              bState_spec := ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩ }
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          refine
            { nextBId_le := Nat.le_refl _
              nextP2PId_le := Nat.le_succ _
              allSent_mono := fun _ h => List.mem_cons_of_mem _ h
              allRecvd_mono := fun _ h => h
              ksaProp_mono := fun _ h => h
              ksaDec_mono := fun _ h => h
              bcastInvoke_spec := fun _ _ h => by cases h
              bcastReturn_spec := fun _ _ h => by cases h
              openInv_change := fun _ => Or.inl rfl
              send_spec := fun p to' m h => by
                simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.send.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨rfl, rfl, List.mem_cons_self⟩
              allSent_new := fun e hm hn' => by
                cases List.mem_cons.1 hm with
                | inl hx => rw [hx]
                | inr htail => exact absurd htail hn'
              recv_spec := fun _ _ _ h => by cases h
              ksaProp_new := fun _ hm hn' => absurd hm hn'
              ksaPropose_spec := fun _ _ _ h => by cases h
              ksaDecide_spec := fun _ _ _ h => by cases h
              bState_spec := ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩ }
      | ksaPropose ksa val nxt =>
        refine
          { nextBId_le := Nat.le_refl _
            nextP2PId_le := Nat.le_refl _
            allSent_mono := fun _ h => h
            allRecvd_mono := fun _ h => h
            ksaProp_mono := fun _ h => List.mem_cons_of_mem _ h
            ksaDec_mono := fun _ h => h
            bcastInvoke_spec := fun _ _ h => by cases h
            bcastReturn_spec := fun _ _ h => by cases h
            openInv_change := fun _ => Or.inl rfl
            send_spec := fun _ _ _ h => by cases h
            allSent_new := fun _ hm hn' => absurd hm hn'
            recv_spec := fun _ _ _ h => by cases h
            ksaProp_new := fun e hm hn' => by
              cases List.mem_cons.1 hm with
              | inl hx => rw [hx]
              | inr htail => exact absurd htail hn'
            ksaPropose_spec := fun p ksa' v h => by
              simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.ksaPropose.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hcs.1 ksa val nxt hns, List.mem_cons_self⟩
            ksaDecide_spec := fun _ _ _ h => by cases h
            bState_spec := ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩ }
      | bcastDeliver sender m nxt =>
        exact schedStepSummary_bcastDeliver
          ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩
          rfl rfl rfl rfl rfl rfl rfl
      | bcastReturn m nxt =>
        refine
          { nextBId_le := Nat.le_refl _
            nextP2PId_le := Nat.le_refl _
            allSent_mono := fun _ h => h
            allRecvd_mono := fun _ h => h
            ksaProp_mono := fun _ h => h
            ksaDec_mono := fun _ h => h
            bcastInvoke_spec := fun _ _ h => by cases h
            bcastReturn_spec := fun p m' h => by
              simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.bcastReturn.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨hcs.2 m nxt hns, setAt_self _ _ _⟩
            openInv_change := fun p => by
              by_cases hp : p = finInc hkn i
              · subst hp; exact Or.inr (Or.inr ⟨m, hcs.2 m nxt hns, setAt_self _ _ _, rfl⟩)
              · exact Or.inl (setAt_ne _ _ hp)
            send_spec := fun _ _ _ h => by cases h
            allSent_new := fun _ hm hn' => absurd hm hn'
            recv_spec := fun _ _ _ h => by cases h
            ksaProp_new := fun _ hm hn' => absurd hm hn'
            ksaPropose_spec := fun _ _ _ h => by cases h
            ksaDecide_spec := fun _ _ _ h => by cases h
            bState_spec := ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩ }
  | selfRecv i msg =>
    have hpv := hinv.phase_inv
    rw [hph] at hpv
    dsimp only at hpv
    obtain ⟨_, _, _, hsent, hfresh, _, _⟩ := hpv
    simp only [schedStep, hph]
    exact
      { nextBId_le := Nat.le_refl _
        nextP2PId_le := Nat.le_refl _
        allSent_mono := fun _ h => h
        allRecvd_mono := fun _ h => List.mem_cons_of_mem _ h
        ksaProp_mono := fun _ h => h
        ksaDec_mono := fun _ h => h
        bcastInvoke_spec := fun _ _ h => by cases h
        bcastReturn_spec := fun _ _ h => by cases h
        openInv_change := fun _ => Or.inl rfl
        send_spec := fun _ _ _ h => by cases h
        allSent_new := fun _ hm hn' => absurd hm hn'
        recv_spec := fun pr ps m h => by
          simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.receive.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hsent, hfresh, List.mem_cons_self⟩
        ksaProp_new := fun _ hm hn' => absurd hm hn'
        ksaPropose_spec := fun _ _ _ h => by cases h
        ksaDecide_spec := fun _ _ _ h => by cases h
        bState_spec := ⟨fun q hq => setAt_ne _ _ hq, setAt_self _ _ _⟩ }
  | loopKSADecide i ksa val =>
    have hpv := hinv.phase_inv
    rw [hph] at hpv
    dsimp only at hpv
    obtain ⟨_, _, _, _, hnoDec⟩ := hpv
    simp only [schedStep, hph]
    let pi := finInc hkn i
    let pk := finInc hkn ⟨k - 1, by omega⟩
    let w : Nat := if i.val = k && allDecidedBelow k hkn s.ksaDec ksa then
        match decidedAt s.ksaDec pk ksa with | some wk => wk | none => val
      else val
    have hbranch : ∀ s'' : SchedState n k B.State,
        s''.nextBId = s.nextBId → s''.nextP2PId = s.nextP2PId →
        s''.openInv = s.openInv → s''.allSent = s.allSent →
        s''.allRecvdIds = s.allRecvdIds → s''.ksaProp = s.ksaProp →
        s''.ksaDec = (pi, ksa, w) :: s.ksaDec →
        s''.bState = setAt s.bState pi (B.onKSADecide pi (s.bState pi) ksa w) →
        SchedStepSummary B s s'' (some ⟨pi, .ksaDecide ksa w⟩) := fun s'' h1 h2 h3 h4 h5 h6 h7 h8 =>
      { nextBId_le := Nat.le_of_eq h1.symm
        nextP2PId_le := Nat.le_of_eq h2.symm
        allSent_mono := fun _ h => by rw [h4]; exact h
        allRecvd_mono := fun _ h => by rw [h5]; exact h
        ksaProp_mono := fun _ h => by rw [h6]; exact h
        ksaDec_mono := fun _ h => by rw [h7]; exact List.mem_cons_of_mem _ h
        bcastInvoke_spec := fun _ _ h => by cases h
        bcastReturn_spec := fun _ _ h => by cases h
        openInv_change := fun _ => Or.inl (by rw [h3])
        send_spec := fun _ _ _ h => by cases h
        allSent_new := fun _ hm hn' => absurd (by rwa [h4] at hm) hn'
        recv_spec := fun _ _ _ h => by cases h
        ksaProp_new := fun _ hm hn' => absurd (by rwa [h6] at hm) hn'
        ksaPropose_spec := fun _ _ _ h => by cases h
        ksaDecide_spec := fun p ksa' w' h => by
          simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.ksaDecide.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hnoDec, by rw [h7]; exact List.mem_cons_self⟩
        bState_spec := ⟨fun q hq => by rw [h8, setAt_ne _ _ hq], by rw [h8, setAt_self]⟩ }
    by_cases htrig : (i.val + 1 = k && allDecidedBelow k hkn ((pi, ksa, w) :: s.ksaDec) ksa) = true
    · have htrig' := htrig
      dsimp only [pi, pk, w] at htrig'
      simp only [htrig', ↓reduceIte]
      exact hbranch _ rfl rfl rfl rfl rfl rfl rfl rfl
    · have htrig' := htrig
      dsimp only [pi, pk, w] at htrig'
      simp only [htrig', Bool.false_eq_true, ↓reduceIte]
      exact hbranch _ rfl rfl rfl rfl rfl rfl rfl rfl
  | drainL23 =>
    simp only [schedStep, hph]
    cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
        e.1 == finInc hkn ⟨k - 1, by omega⟩ && e.2.1 == finInc hkn ⟨k, Nat.lt_succ_self k⟩)
        s.pendingP2P with
    | none => exact schedStepSummary_none rfl rfl rfl rfl rfl rfl rfl rfl
    | some yr =>
      rcases yr with ⟨⟨ps', pr', msg⟩, rest⟩
      have ⟨hm, hpred⟩ := popFirst_mem hpop
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨hps, hpr⟩ := hpred
      have ⟨hsent, hfresh, _⟩ := hinv.pend_sub _ hm
      have hsent' : (finInc hkn ⟨k - 1, by omega⟩, finInc hkn ⟨k, Nat.lt_succ_self k⟩, msg) ∈
          s.allSent := by rw [← hps, ← hpr]; exact hsent
      exact
        { nextBId_le := Nat.le_refl _
          nextP2PId_le := Nat.le_refl _
          allSent_mono := fun _ h => h
          allRecvd_mono := fun _ h => List.mem_cons_of_mem _ h
          ksaProp_mono := fun _ h => h
          ksaDec_mono := fun _ h => h
          bcastInvoke_spec := fun _ _ h => by cases h
          bcastReturn_spec := fun _ _ h => by cases h
          openInv_change := fun _ => Or.inl rfl
          send_spec := fun _ _ _ h => by cases h
          allSent_new := fun _ hm hn' => absurd hm hn'
          recv_spec := fun pr ps m h => by
            simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.receive.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨hsent', hfresh, List.mem_cons_self⟩
          ksaProp_new := fun _ hm hn' => absurd hm hn'
          ksaPropose_spec := fun _ _ _ h => by cases h
          ksaDecide_spec := fun _ _ _ h => by cases h
          bState_spec := ⟨fun q hq => setAt_ne _ _ hq, setAt_self _ _ _⟩ }
  | suffixStep slot =>
    have hopenNone : ∀ q, s.openInv q = none := by
      have hpv := hinv.phase_inv
      rw [hph] at hpv
      exact hpv
    simp only [schedStep, hph]
    by_cases he : slot % 2 = 0
    · simp only [he, ↓reduceIte]
      cases hpop : popFirst (fun e : Fin n × Fin n × P2PMsg =>
          e.2.1 == finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
          s.pendingP2P with
      | none => exact schedStepSummary_none rfl rfl rfl rfl rfl rfl rfl rfl
      | some yr =>
        rcases yr with ⟨⟨ps', pr', msg⟩, rest⟩
        have ⟨hm, hpred⟩ := popFirst_mem hpop
        simp only [beq_iff_eq] at hpred
        have ⟨hsent, hfresh, _⟩ := hinv.pend_sub _ hm
        have hsent' : (ps', finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩,
            msg) ∈ s.allSent := by rw [← hpred]; exact hsent
        exact
          { nextBId_le := Nat.le_refl _
            nextP2PId_le := Nat.le_refl _
            allSent_mono := fun _ h => h
            allRecvd_mono := fun _ h => List.mem_cons_of_mem _ h
            ksaProp_mono := fun _ h => h
            ksaDec_mono := fun _ h => h
            bcastInvoke_spec := fun _ _ h => by cases h
            bcastReturn_spec := fun _ _ h => by cases h
            openInv_change := fun _ => Or.inl rfl
            send_spec := fun _ _ _ h => by cases h
            allSent_new := fun _ hm hn' => absurd hm hn'
            recv_spec := fun pr ps m h => by
              simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.receive.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hsent', hfresh, List.mem_cons_self⟩
            ksaProp_new := fun _ hm hn' => absurd hm hn'
            ksaPropose_spec := fun _ _ _ h => by cases h
            ksaDecide_spec := fun _ _ _ h => by cases h
            bState_spec := ⟨fun q hq => setAt_ne _ _ hq, setAt_self _ _ _⟩ }
    · simp only [he, ↓reduceIte]
      have hcs := hsafe s.toBEnv hinv.envReach (finInc hkn ⟨(slot / 2) % (k + 1),
          Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
      cases hns : B.nextStep (finInc hkn ⟨(slot / 2) % (k + 1),
          Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
          (s.bState (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)) with
      | idle =>
        refine schedStepSummary_localStep ⟨fun _ _ => rfl, fun hm => ?_⟩ rfl rfl rfl rfl rfl rfl rfl
        rw [hns] at hm; cases hm
      | internal nxt =>
        exact schedStepSummary_localStep
          ⟨fun q hq => setAt_ne _ _ hq, fun _ => ⟨nxt, hns, setAt_self _ _ _⟩⟩
          rfl rfl rfl rfl rfl rfl rfl
      | send to pay nxt =>
        exact
          { nextBId_le := Nat.le_refl _
            nextP2PId_le := Nat.le_succ _
            allSent_mono := fun _ h => List.mem_cons_of_mem _ h
            allRecvd_mono := fun _ h => h
            ksaProp_mono := fun _ h => h
            ksaDec_mono := fun _ h => h
            bcastInvoke_spec := fun _ _ h => by cases h
            bcastReturn_spec := fun _ _ h => by cases h
            openInv_change := fun _ => Or.inl rfl
            send_spec := fun p to' m h => by
              simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.send.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨rfl, rfl, List.mem_cons_self⟩
            allSent_new := fun e hm hn' => by
              cases List.mem_cons.1 hm with
              | inl hx => rw [hx]
              | inr htail => exact absurd htail hn'
            recv_spec := fun _ _ _ h => by cases h
            ksaProp_new := fun _ hm hn' => absurd hm hn'
            ksaPropose_spec := fun _ _ _ h => by cases h
            ksaDecide_spec := fun _ _ _ h => by cases h
            bState_spec := ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩ }
      | ksaPropose ksa val nxt =>
        exact
          { nextBId_le := Nat.le_refl _
            nextP2PId_le := Nat.le_refl _
            allSent_mono := fun _ h => h
            allRecvd_mono := fun _ h => h
            ksaProp_mono := fun _ h => List.mem_cons_of_mem _ h
            ksaDec_mono := fun _ h => h
            bcastInvoke_spec := fun _ _ h => by cases h
            bcastReturn_spec := fun _ _ h => by cases h
            openInv_change := fun _ => Or.inl rfl
            send_spec := fun _ _ _ h => by cases h
            allSent_new := fun _ hm hn' => absurd hm hn'
            recv_spec := fun _ _ _ h => by cases h
            ksaProp_new := fun e hm hn' => by
              cases List.mem_cons.1 hm with
              | inl hx => rw [hx]
              | inr htail => exact absurd htail hn'
            ksaPropose_spec := fun p ksa' v h => by
              simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.ksaPropose.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hcs.1 ksa val nxt hns, List.mem_cons_self⟩
            ksaDecide_spec := fun _ _ _ h => by cases h
            bState_spec := ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩ }
      | bcastDeliver sender m nxt =>
        exact schedStepSummary_bcastDeliver
          ⟨fun q hq => setAt_ne _ _ hq, ⟨nxt, hns, setAt_self _ _ _⟩⟩
          rfl rfl rfl rfl rfl rfl rfl
      | bcastReturn m nxt =>
        have hm := hcs.2 m nxt hns
        dsimp only [SchedState.toBEnv] at hm
        rw [hopenNone _] at hm
        cases hm
  | suffixKSADecide i ksa val _ =>
    have hpv := hinv.phase_inv
    rw [hph] at hpv
    dsimp only at hpv
    obtain ⟨_, _, hnoDec⟩ := hpv
    simp only [schedStep, hph]
    exact
      { nextBId_le := Nat.le_refl _
        nextP2PId_le := Nat.le_refl _
        allSent_mono := fun _ h => h
        allRecvd_mono := fun _ h => h
        ksaProp_mono := fun _ h => h
        ksaDec_mono := fun _ h => List.mem_cons_of_mem _ h
        bcastInvoke_spec := fun _ _ h => by cases h
        bcastReturn_spec := fun _ _ h => by cases h
        openInv_change := fun _ => Or.inl rfl
        send_spec := fun _ _ _ h => by cases h
        allSent_new := fun _ hm hn' => absurd hm hn'
        recv_spec := fun _ _ _ h => by cases h
        ksaProp_new := fun _ hm hn' => absurd hm hn'
        ksaPropose_spec := fun _ _ _ h => by cases h
        ksaDecide_spec := fun p ksa' w' h => by
          simp only [Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.ksaDecide.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hnoDec, List.mem_cons_self⟩
        bState_spec := ⟨fun q hq => setAt_ne _ _ hq, setAt_self _ _ _⟩ }

/-- `SchedStepSummary` holds at every tick `t` of `runSchedState`. -/
theorem runSchedState_summary {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) (t : Nat) :
    SchedStepSummary B (runSchedState hkn hk N B t)
      (runSchedState hkn hk N B (t + 1)) (alphaPlusTrace hkn hk N B t) := by
  have hi0 := runSchedState_inv hkn hk N B hsafe t
  have hinv : SchedInv hkn hk B (runSchedState hkn hk N B t).tick
      (runSchedState hkn hk N B t) := by rw [hi0.tick_eq]; exact hi0
  exact schedStep_summary (runSchedState hkn hk N B t) hsafe hinv

/-- Monotonicity of IDs, sent/received logs, and KSA proposals/decisions over ticks. -/
theorem runSchedState_mono_all {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    (runSchedState hkn hk N B t₁).nextBId ≤ (runSchedState hkn hk N B t₂).nextBId ∧
    (runSchedState hkn hk N B t₁).nextP2PId ≤ (runSchedState hkn hk N B t₂).nextP2PId ∧
    (∀ e ∈ (runSchedState hkn hk N B t₁).allSent, e ∈ (runSchedState hkn hk N B t₂).allSent) ∧
    (∀ r ∈ (runSchedState hkn hk N B t₁).allRecvdIds,
      r ∈ (runSchedState hkn hk N B t₂).allRecvdIds) ∧
    (∀ e ∈ (runSchedState hkn hk N B t₁).ksaProp, e ∈ (runSchedState hkn hk N B t₂).ksaProp) ∧
    (∀ e ∈ (runSchedState hkn hk N B t₁).ksaDec, e ∈ (runSchedState hkn hk N B t₂).ksaDec) := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | succ t ih =>
    by_cases heq : t₁ = t + 1
    · subst heq
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
    · have h1 := ih (by omega)
      have h2 := runSchedState_summary hkn hk N B hsafe t
      exact ⟨Nat.le_trans h1.1 h2.nextBId_le,
             Nat.le_trans h1.2.1 h2.nextP2PId_le,
             fun e he => h2.allSent_mono e (h1.2.2.1 e he),
             fun r hr => h2.allRecvd_mono r (h1.2.2.2.1 r hr),
             fun e he => h2.ksaProp_mono e (h1.2.2.2.2.1 e he),
             fun e he => h2.ksaDec_mono e (h1.2.2.2.2.2 e he)⟩

/-- Every `ksaPropose` in `schedStep` is immediately followed by `ksaDecide` on the next tick. -/
theorem schedStep_propose_next_decide {n k : Nat} {hkn : k + 1 ≤ n} {hk : 2 ≤ k} {N : Nat}
    {B : BImpl n} {s : SchedState n k B.State} {p : Fin n} {ksa v : Nat}
    (h : (schedStep hkn hk N B s).2 = some ⟨p, .ksaPropose ksa v⟩) :
    ∃ w, (schedStep hkn hk N B (schedStep hkn hk N B s).1).2 = some ⟨p, .ksaDecide ksa w⟩ := by
  cases hph : s.phase with
  | loopStep i =>
    simp only [schedStep, hph] at h ⊢
    by_cases hc : ((s.openInv (finInc hkn i)).isNone && s.curSelfDel) = true
    · simp only [hc, ↓reduceIte] at h
      by_cases hn : s.localDel < (N : Int)
      · simp [hn] at h
      · simp only [hn, ↓reduceIte] at h
        by_cases hl : i.val + 1 < k + 1 <;> simp at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hns : B.nextStep (finInc hkn i) (s.bState (finInc hkn i)) with
      | idle => simp [hns] at h
      | internal _ => simp [hns] at h
      | send to _ _ =>
        simp only [hns] at h
        by_cases hs : (to == finInc hkn i) = true <;> simp [hs] at h
      | ksaPropose ksa' val' nxt =>
        simp only [hns, Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.ksaPropose.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hact : ∀ (c : Bool) (a b : SchedState n k B.State) (x : Option (CAMPStep n)),
            (if c = true then (a, x) else (b, x)).2 = x := fun c _ _ _ => by cases c <;> rfl
        rw [hact]
        exact ⟨_, rfl⟩
      | bcastDeliver _ _ _ => simp [hns] at h
      | bcastReturn _ _ => simp [hns] at h
  | selfRecv _ _ => simp [schedStep, hph] at h
  | loopKSADecide _ _ _ =>
    simp only [schedStep, hph] at h
    repeat (first | split at h | cases h)
  | drainL23 =>
    simp only [schedStep, hph] at h
    repeat (first | split at h | cases h)
  | suffixStep slot =>
    simp only [schedStep, hph] at h ⊢
    by_cases he : slot % 2 = 0
    · simp only [he, ↓reduceIte] at h
      repeat (first | split at h | cases h)
    · simp only [he, ↓reduceIte] at h ⊢
      cases hns : B.nextStep (finInc hkn ⟨(slot / 2) % (k + 1),
          Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)
          (s.bState (finInc hkn ⟨(slot / 2) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩)) with
      | idle => simp [hns] at h
      | internal _ => simp [hns] at h
      | send _ _ _ => simp [hns] at h
      | ksaPropose ksa' val' nxt =>
        simp only [hns, Option.some.injEq, CAMPStep.mk.injEq, CAMPAction.ksaPropose.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, rfl⟩
      | bcastDeliver _ _ _ => simp [hns] at h
      | bcastReturn _ _ => simp [hns] at h
  | suffixKSADecide _ _ _ _ => simp [schedStep, hph] at h

/-- Intermediate-value theorem for `openInv` becoming `some m` between `t₁` and `t₂`. -/
theorem openInv_ivt_inv {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {p : Fin n} {m : BMsg} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (hneq : (runSchedState hkn hk N B t₁).openInv p ≠ some m)
    (heq : (runSchedState hkn hk N B t₂).openInv p = some m) :
    ∃ t_inv, t₁ ≤ t_inv ∧ t_inv < t₂ ∧
      alphaPlusTrace hkn hk N B t_inv = some ⟨p, .bcastInvoke m⟩ := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact absurd heq hneq
  | succ t ih =>
    by_cases hle' : t₁ = t + 1
    · subst hle'; exact absurd heq hneq
    · by_cases hprev : (runSchedState hkn hk N B t).openInv p = some m
      · obtain ⟨ti, h1, h2, hinv⟩ := ih (by omega) hprev
        exact ⟨ti, h1, Nat.lt_trans h2 (Nat.lt_succ_self _), hinv⟩
      · rcases (runSchedState_summary hkn hk N B hsafe t).openInv_change p with
          hsame | ⟨m', _, hnew, hemit⟩ | ⟨m', _, hnew, _⟩
        · exact absurd (hsame ▸ heq) hprev
        · rw [hnew] at heq; injection heq with hmEq; subst hmEq
          exact ⟨t, by omega, Nat.lt_succ_self _, hemit⟩
        · rw [hnew] at heq; cases heq

/-- Intermediate-value theorem for `openInv` leaving `some m` between `t₁` and `t₂`. -/
theorem openInv_ivt_ret {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {p : Fin n} {m : BMsg} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (heq : (runSchedState hkn hk N B t₁).openInv p = some m)
    (hneq : (runSchedState hkn hk N B t₂).openInv p ≠ some m) :
    ∃ t_ret, t₁ ≤ t_ret ∧ t_ret < t₂ ∧
      alphaPlusTrace hkn hk N B t_ret = some ⟨p, .bcastReturn m⟩ := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact absurd heq hneq
  | succ t ih =>
    by_cases hle' : t₁ = t + 1
    · subst hle'; exact absurd heq hneq
    · by_cases hprev : (runSchedState hkn hk N B t).openInv p = some m
      · rcases (runSchedState_summary hkn hk N B hsafe t).openInv_change p with
          hsame | ⟨m', hnone, _, _⟩ | ⟨m', hsome, _, hemit⟩
        · exact absurd (hsame.symm ▸ hprev) hneq
        · rw [hnone] at hprev; cases hprev
        · rw [hsome] at hprev; injection hprev with hmEq; subst hmEq
          exact ⟨t, by omega, Nat.lt_succ_self _, hemit⟩
      · obtain ⟨tr, h1, h2, hret⟩ := ih (by omega) hprev
        exact ⟨tr, h1, Nat.lt_trans h2 (Nat.lt_succ_self _), hret⟩

/-- Broadcast message IDs invoked in `alphaPlusTrace` are unique across ticks. -/
theorem alphaPlus_bcastInvoke_unique {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (B : BImpl n) (hsafe : BImplClientSafe k B) {t₁ t₂ : Nat}
    {p₁ p₂ : Fin n} {m : BMsg}
    (h₁ : alphaPlusTrace hkn hk N B t₁ = some ⟨p₁, .bcastInvoke m⟩)
    (h₂ : alphaPlusTrace hkn hk N B t₂ = some ⟨p₂, .bcastInvoke m⟩) : t₁ = t₂ := by
  have c₁ := (runSchedState_summary hkn hk N B hsafe t₁).bcastInvoke_spec p₁ m h₁
  have c₂ := (runSchedState_summary hkn hk N B hsafe t₂).bcastInvoke_spec p₂ m h₂
  by_cases hlt : t₁ < t₂
  · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₁ + 1 ≤ t₂)).1; omega
  · by_cases hgt : t₂ < t₁
    · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₂ + 1 ≤ t₁)).1; omega
    · omega

/-- Every `bWellFormed` condition (`Lemma 5`) holds for `betaPlusTrace`. -/
theorem alphaPlus_bWellFormed {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) :
    BWellFormed (betaPlusTrace hkn hk N B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ p₁ p₂ m h₁ h₂
    simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨⟨q₁, a₁⟩, hq₁, hs₁⟩ := h₁; obtain ⟨⟨q₂, a₂⟩, hq₂, hs₂⟩ := h₂
    cases a₁ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₁
    cases a₂ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₂
    obtain ⟨rfl, rfl⟩ := hs₁; obtain ⟨rfl, rfl⟩ := hs₂
    exact alphaPlus_bcastInvoke_unique hkn hk N B hsafe hq₁ hq₂
  · intro t₁ t₂ p m h₁ h₂
    simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨⟨q₁, a₁⟩, hq₁, hs₁⟩ := h₁; obtain ⟨⟨q₂, a₂⟩, hq₂, hs₂⟩ := h₂
    cases a₁ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₁
    cases a₂ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₂
    obtain ⟨hq1, hm1⟩ := hs₁; obtain ⟨hq2, hm2⟩ := hs₂
    have hq₁' : alphaPlusTrace hkn hk N B t₁ = some ⟨p, .bcastReturn m⟩ := by rw [← hq1, ← hm1]; exact hq₁
    have hq₂' : alphaPlusTrace hkn hk N B t₂ = some ⟨p, .bcastReturn m⟩ := by rw [← hq2, ← hm2]; exact hq₂
    have c₁ := (runSchedState_summary hkn hk N B hsafe t₁).bcastReturn_spec p m hq₁'
    have c₂ := (runSchedState_summary hkn hk N B hsafe t₂).bcastReturn_spec p m hq₂'
    have h0 : (runSchedState hkn hk N B 0).openInv p ≠ some m := by
      simp [runSchedState, initSchedState]
    by_cases hlt : t₁ < t₂
    · obtain ⟨ti₀, _, _, hinv₀⟩ := openInv_ivt_inv hkn hk N B hsafe (Nat.zero_le t₁) h0 c₁.1
      have hn₁ : (runSchedState hkn hk N B (t₁ + 1)).openInv p ≠ some m := by
        rw [c₁.2]; simp
      obtain ⟨ti₁, _, _, hinv₁⟩ := openInv_ivt_inv hkn hk N B hsafe hlt hn₁ c₂.1
      have heq := alphaPlus_bcastInvoke_unique hkn hk N B hsafe hinv₀ hinv₁
      omega
    · by_cases hgt : t₂ < t₁
      · obtain ⟨ti₀, _, _, hinv₀⟩ := openInv_ivt_inv hkn hk N B hsafe (Nat.zero_le t₂) h0 c₂.1
        have hn₂ : (runSchedState hkn hk N B (t₂ + 1)).openInv p ≠ some m := by
          rw [c₂.2]; simp
        obtain ⟨ti₂, _, _, hinv₂⟩ := openInv_ivt_inv hkn hk N B hsafe hgt hn₂ c₁.1
        have heq := alphaPlus_bcastInvoke_unique hkn hk N B hsafe hinv₀ hinv₂
        omega
      · omega
  · intro t p m ht
    simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at ht
    obtain ⟨⟨q, a⟩, hq, hs⟩ := ht
    cases a <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs
    obtain ⟨hqEq, hmEq⟩ := hs
    have hq' : alphaPlusTrace hkn hk N B t = some ⟨p, .bcastReturn m⟩ := by rw [← hqEq, ← hmEq]; exact hq
    have c := (runSchedState_summary hkn hk N B hsafe t).bcastReturn_spec p m hq'
    have h0 : (runSchedState hkn hk N B 0).openInv p ≠ some m := by
      simp [runSchedState, initSchedState]
    obtain ⟨ti, _, hlt, hinv⟩ := openInv_ivt_inv hkn hk N B hsafe (Nat.zero_le t) h0 c.1
    exact ⟨ti, hlt, by simp [betaPlusTrace, extractBTrace, hinv, CAMPStep.toBStep, CAMPAction.toBAction]⟩
  · intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
    simp only [betaPlusTrace, extractBTrace, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨⟨q₁, a₁⟩, hq₁, hs₁⟩ := h₁; obtain ⟨⟨q₂, a₂⟩, hq₂, hs₂⟩ := h₂
    cases a₁ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₁
    cases a₂ <;> simp [CAMPStep.toBStep, CAMPAction.toBAction] at hs₂
    obtain ⟨hq1, hm1⟩ := hs₁; obtain ⟨hq2, hm2⟩ := hs₂
    have hq₁' : alphaPlusTrace hkn hk N B t₁ = some ⟨p, .bcastInvoke m₁⟩ := by rw [← hq1, ← hm1]; exact hq₁
    have hq₂' : alphaPlusTrace hkn hk N B t₂ = some ⟨p, .bcastInvoke m₂⟩ := by rw [← hq2, ← hm2]; exact hq₂
    have c₁ := (runSchedState_summary hkn hk N B hsafe t₁).bcastInvoke_spec p m₁ hq₁'
    have c₂ := (runSchedState_summary hkn hk N B hsafe t₂).bcastInvoke_spec p m₂ hq₂'
    have hn2 : (runSchedState hkn hk N B t₂).openInv p ≠ some m₁ := by rw [c₂.2.2.1]; simp
    obtain ⟨tr, hle, htr, hret⟩ := openInv_ivt_ret hkn hk N B hsafe hlt c₁.2.2.2 hn2
    exact ⟨tr, Nat.lt_of_lt_of_le (Nat.lt_succ_self t₁) hle, htr,
      by simp [betaPlusTrace, extractBTrace, hret, CAMPStep.toBStep, CAMPAction.toBAction]⟩

/-- Every element of `allSent` at tick `t` was emitted by `.send` at some `t' < t`. -/
theorem mem_allSent_exists_send {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {t : Nat} {e : Fin n × Fin n × P2PMsg}
    (hm : e ∈ (runSchedState hkn hk N B t).allSent) :
    ∃ t' < t, alphaPlusTrace hkn hk N B t' = some ⟨e.1, .send e.2.1 e.2.2⟩ := by
  induction t with
  | zero => simp [runSchedState, initSchedState] at hm
  | succ t ih =>
    by_cases hprev : e ∈ (runSchedState hkn hk N B t).allSent
    · obtain ⟨t', hlt, hs⟩ := ih hprev
      exact ⟨t', Nat.lt_trans hlt (Nat.lt_succ_self _), hs⟩
    · exact ⟨t, Nat.lt_succ_self _,
        (runSchedState_summary hkn hk N B hsafe t).allSent_new e hm hprev⟩

/-- Every element of `ksaProp` at tick `t` was emitted by `.ksaPropose` at some `t' < t`. -/
theorem mem_ksaProp_exists_propose {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {t : Nat} {e : Fin n × Nat × Nat}
    (hm : e ∈ (runSchedState hkn hk N B t).ksaProp) :
    ∃ t' < t, alphaPlusTrace hkn hk N B t' = some ⟨e.1, .ksaPropose e.2.1 e.2.2⟩ := by
  induction t with
  | zero => simp [runSchedState, initSchedState] at hm
  | succ t ih =>
    by_cases hprev : e ∈ (runSchedState hkn hk N B t).ksaProp
    · obtain ⟨t', hlt, hp⟩ := ih hprev
      exact ⟨t', Nat.lt_trans hlt (Nat.lt_succ_self _), hp⟩
    · exact ⟨t, Nat.lt_succ_self _,
        (runSchedState_summary hkn hk N B hsafe t).ksaProp_new e hm hprev⟩

/-- P2P send events emitting the same `P2PMsg` happen at a unique tick in `alphaPlusTrace`. -/
theorem alphaPlus_send_id_unique {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) {t₁ t₂ : Nat} {p₁ p₂ to₁ to₂ : Fin n}
    {m : P2PMsg}
    (h₁ : alphaPlusTrace hkn hk N B t₁ = some ⟨p₁, .send to₁ m⟩)
    (h₂ : alphaPlusTrace hkn hk N B t₂ = some ⟨p₂, .send to₂ m⟩) : t₁ = t₂ := by
  have c₁ := (runSchedState_summary hkn hk N B hsafe t₁).send_spec p₁ to₁ m h₁
  have c₂ := (runSchedState_summary hkn hk N B hsafe t₂).send_spec p₂ to₂ m h₂
  by_cases hlt : t₁ < t₂
  · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₁ + 1 ≤ t₂)).2.1; omega
  · by_cases hgt : t₂ < t₁
    · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₂ + 1 ≤ t₁)).2.1; omega
    · omega

/-- `SR-Validity` (`Lemma 6`) for `alphaPlusTrace`. -/
theorem alphaPlus_srValidity {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) : SRValidity (alphaPlusTrace hkn hk N B) := by
  intro t pr ps msg hrec
  have ⟨hsent, _, _⟩ := (runSchedState_summary hkn hk N B hsafe t).recv_spec pr ps msg hrec
  exact mem_allSent_exists_send hkn hk N B hsafe hsent

/-- `SR-NoDuplication` (`Lemma 6`) for `alphaPlusTrace`. -/
theorem alphaPlus_srNoDuplication {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (B : BImpl n) (hsafe : BImplClientSafe k B) :
    SRNoDuplication (alphaPlusTrace hkn hk N B) := by
  intro t₁ t₂ pr ps₁ ps₂ msg h₁ h₂
  have c₁ := (runSchedState_summary hkn hk N B hsafe t₁).recv_spec pr ps₁ msg h₁
  have c₂ := (runSchedState_summary hkn hk N B hsafe t₂).recv_spec pr ps₂ msg h₂
  by_cases hlt : t₁ < t₂
  · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₁ + 1 ≤ t₂)).2.2.2.1
    exact absurd (hm msg.id c₁.2.2) c₂.2.1
  · by_cases hgt : t₂ < t₁
    · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₂ + 1 ≤ t₁)).2.2.2.1
      exact absurd (hm msg.id c₂.2.2) c₁.2.1
    · omega

private theorem list_exists_max_bound {α : Type} (l : List α)
    (P : α → Nat → Prop) (h : ∀ a ∈ l, ∃ t : Nat, P a t) :
    ∃ T : Nat, ∀ a ∈ l, ∃ t < T, P a t := by
  induction l with
  | nil => exact ⟨0, fun _ ha => by cases ha⟩
  | cons a xs ih =>
    obtain ⟨ta, hta⟩ := h a List.mem_cons_self
    obtain ⟨Txs, hTxs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    refine ⟨max (ta + 1) Txs, fun x hx => ?_⟩
    cases List.mem_cons.1 hx with
    | inl hxa => subst hxa; exact ⟨ta, Nat.lt_of_lt_of_le (Nat.lt_succ_self ta) (Nat.le_max_left _ _), hta⟩
    | inr hxx =>
      obtain ⟨t, ht, hP⟩ := hTxs x hxx
      exact ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _), hP⟩

/-- `KSA-Validity` (`Lemma 7`) for `alphaPlusTrace`. -/
theorem alphaPlus_ksaValidity {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) : KSAValidity (alphaPlusTrace hkn hk N B) := by
  intro t p ksa w hdec
  have ⟨_, hmem⟩ := (runSchedState_summary hkn hk N B hsafe t).ksaDecide_spec p ksa w hdec
  have hi1 := runSchedState_inv hkn hk N B hsafe (t + 1)
  obtain ⟨_, ⟨q, hq⟩⟩ := hi1.ksaDec_sub_prop p ksa w hmem
  obtain ⟨t', hlt, hp⟩ := mem_ksaProp_exists_propose hkn hk N B hsafe hq
  have hne : t' ≠ t := fun he => by rw [he, hdec] at hp; cases hp
  exact ⟨t', by omega, q, hp⟩

/-- `KSA-Agreement` (`Lemma 8`) for `alphaPlusTrace`. -/
theorem alphaPlus_ksaAgreement {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) :
    KSAAgreement (alphaPlusTrace hkn hk N B) k := by
  intro ksa l hnd hl
  obtain ⟨T, hT⟩ := list_exists_max_bound l (fun w t =>
    ∃ p, alphaPlusTrace hkn hk N B t = some ⟨p, .ksaDecide ksa w⟩) hl
  have hsub : ∀ w ∈ l, w ∈ valsForKSA (runSchedState hkn hk N B T).ksaDec ksa := by
    intro w hw
    obtain ⟨t, hlt, p, hp⟩ := hT w hw
    have ⟨_, hmem⟩ := (runSchedState_summary hkn hk N B hsafe t).ksaDecide_spec p ksa w hp
    have hmemT := (runSchedState_mono_all hkn hk N B hsafe (by omega : t + 1 ≤ T)).2.2.2.2.2 _ hmem
    exact (mem_valsForKSA_iff _ ksa w).2 ⟨p, hmemT⟩
  exact Nat.le_trans (nodup_length_le_of_subset hnd hsub)
    ((runSchedState_inv hkn hk N B hsafe T).ksaDec_len ksa)

/-- `KSA-Termination` (`Lemma 9`) for `alphaPlusTrace`. -/
theorem alphaPlus_ksaTermination {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (_hsafe : BImplClientSafe k B) :
    KSATermination (alphaPlusTrace hkn hk N B) := by
  intro t p ksa v _ hp
  obtain ⟨w, hw⟩ := schedStep_propose_next_decide hp
  exact ⟨t + 1, Nat.lt_succ_self t, w, hw⟩

/-- `KSA-OneShot` (`Lemma 9`) for `alphaPlusTrace`. -/
theorem alphaPlus_ksaOneShot {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) :
    KSAOneShot (alphaPlusTrace hkn hk N B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ p ksa v₁ v₂ h₁ h₂
    have c₁ := (runSchedState_summary hkn hk N B hsafe t₁).ksaPropose_spec p ksa v₁ h₁
    have c₂ := (runSchedState_summary hkn hk N B hsafe t₂).ksaPropose_spec p ksa v₂ h₂
    by_cases hlt : t₁ < t₂
    · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₁ + 1 ≤ t₂)).2.2.2.2.1 _ c₁.2
      exact absurd hm (c₂.1 v₁)
    · by_cases hgt : t₂ < t₁
      · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₂ + 1 ≤ t₁)).2.2.2.2.1 _ c₂.2
        exact absurd hm (c₁.1 v₂)
      · omega
  · intro t₁ t₂ p ksa w₁ w₂ h₁ h₂
    have c₁ := (runSchedState_summary hkn hk N B hsafe t₁).ksaDecide_spec p ksa w₁ h₁
    have c₂ := (runSchedState_summary hkn hk N B hsafe t₂).ksaDecide_spec p ksa w₂ h₂
    by_cases hlt : t₁ < t₂
    · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₁ + 1 ≤ t₂)).2.2.2.2.2 _ c₁.2
      exact absurd hm (c₂.1 w₁)
    · by_cases hgt : t₂ < t₁
      · have hm := (runSchedState_mono_all hkn hk N B hsafe (by omega : t₂ + 1 ≤ t₁)).2.2.2.2.2 _ c₂.2
        exact absurd hm (c₁.1 w₂)
      · omega
  · intro t p ksa w hdec
    have ⟨_, hmem⟩ := (runSchedState_summary hkn hk N B hsafe t).ksaDecide_spec p ksa w hdec
    have hi1 := runSchedState_inv hkn hk N B hsafe (t + 1)
    obtain ⟨⟨v, hv⟩, _⟩ := hi1.ksaDec_sub_prop p ksa w hmem
    obtain ⟨t', hlt, hp⟩ := mem_ksaProp_exists_propose hkn hk N B hsafe hv
    have hne : t' ≠ t := fun he => by rw [he, hdec] at hp; cases hp
    exact ⟨t', by omega, v, hp⟩

/-- Per-step state evolution invariant (`Lemma 10`) for `B`'s state in `alphaPlusTrace`. -/
theorem alphaPlus_bState_evolution {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) (hsafe : BImplClientSafe k B) :
    let st := fun t => (runSchedState hkn hk N B t).bState
    st 0 = B.init ∧
    ∀ t, match alphaPlusTrace hkn hk N B t with
      | none => st (t + 1) = st t
      | some s =>
        (∀ q, q ≠ s.proc → st (t + 1) q = st t q) ∧
        match s.act with
        | .bcastInvoke msg => st (t + 1) s.proc = B.onBcastInvoke s.proc (st t s.proc) msg
        | .receive sender msg => st (t + 1) s.proc = B.onReceive s.proc (st t s.proc) sender msg
        | .ksaDecide ksa val => st (t + 1) s.proc = B.onKSADecide s.proc (st t s.proc) ksa val
        | .localStep =>
          (B.nextStep s.proc (st t s.proc) matches .internal _) →
            ∃ next, B.nextStep s.proc (st t s.proc) = .internal next ∧ st (t + 1) s.proc = next
        | .send to msg =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .send to msg.payload next ∧ st (t + 1) s.proc = next
        | .ksaPropose ksa val =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .ksaPropose ksa val next ∧ st (t + 1) s.proc = next
        | .bcastDeliver sender msg =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .bcastDeliver sender msg next ∧ st (t + 1) s.proc = next
        | .bcastReturn msg =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .bcastReturn msg next ∧ st (t + 1) s.proc = next := by
  refine ⟨rfl, fun t => ?_⟩
  exact (runSchedState_summary hkn hk N B hsafe t).bState_spec

end TraceInvariants

/-! ## Section 5: Termination (`Lemma 11`), `SR-Termination` (`Lemma 12`), and Full Admissibility -/

section TerminationAndAdmissibility

/-- Numeric rank of scheduler control phases showing sequential progress `0 -> ... -> k -> suffix`. -/
def phaseRank {k : Nat} : SchedPhase k → Nat
  | .loopStep i => i.val
  | .selfRecv i _ => i.val
  | .loopKSADecide i _ _ => i.val
  | .drainL23 => k - 1
  | .suffixStep _ => k + 1
  | .suffixKSADecide _ _ _ _ => k + 1

/-- Single-step monotonicity and upper bound of `phaseRank`. -/
theorem schedStep_phaseRank_mono {n k : Nat} {hkn : k + 1 ≤ n} {hk : 2 ≤ k} {N : Nat}
    {B : BImpl n} (s : SchedState n k B.State) (hbound : phaseRank s.phase ≤ k + 1) :
    phaseRank s.phase ≤ phaseRank (schedStep hkn hk N B s).1.phase ∧
    phaseRank (schedStep hkn hk N B s).1.phase ≤ k + 1 := by
  cases hph : s.phase with
  | loopStep i =>
    simp only [schedStep, hph, phaseRank] at hbound ⊢
    by_cases hc : ((s.openInv (finInc hkn i)).isNone && s.curSelfDel) = true
    · simp only [hc, ↓reduceIte]
      by_cases hn : s.localDel < (N : Int)
      · simp only [hn, ↓reduceIte]; exact ⟨Nat.le_refl _, hbound⟩
      · simp only [hn, ↓reduceIte]
        by_cases hl : i.val + 1 < k + 1
        · simp only [hl, ↓reduceDIte]; omega
        · simp only [hl, ↓reduceDIte]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases B.nextStep (finInc hkn i) (s.bState (finInc hkn i)) with
      | idle => exact ⟨Nat.le_refl _, by omega⟩
      | internal _ => exact ⟨Nat.le_refl _, by omega⟩
      | send to _ _ =>
        dsimp only
        by_cases hs : (to == finInc hkn i) = true
        · simp only [hs, ↓reduceIte]; exact ⟨Nat.le_refl _, hbound⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, hbound⟩
      | ksaPropose _ _ _ => exact ⟨Nat.le_refl _, by omega⟩
      | bcastDeliver _ _ _ => exact ⟨Nat.le_refl _, by omega⟩
      | bcastReturn _ _ => exact ⟨Nat.le_refl _, by omega⟩
  | selfRecv i _ =>
    have := i.isLt
    simp only [schedStep, hph, phaseRank]
    omega
  | loopKSADecide i ksa val =>
    have := i.isLt
    simp only [schedStep, hph]
    by_cases hik : i.val + 1 = k
    · simp only [hik, decide_true, Bool.true_and]
      have hconst : ∀ (b : Bool) (a₁ a₂ : SchedState n k B.State × Option (CAMPStep n)),
          a₁.1.phase = .drainL23 → a₂.1.phase = .loopStep i →
          phaseRank (if b = true then a₁ else a₂).1.phase = i.val := by
        intro b a₁ a₂ h₁ h₂; cases b <;> simp [h₁, h₂, phaseRank] <;> omega
      rw [hconst _ _ _ rfl rfl]
      simp only [phaseRank]; omega
    · simp only [hik, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, phaseRank]
      omega
  | drainL23 =>
    simp only [schedStep, hph]
    cases popFirst _ s.pendingP2P <;> simp [phaseRank] <;> omega
  | suffixStep slot =>
    simp only [schedStep, hph]
    by_cases he : slot % 2 = 0
    · simp only [he, ↓reduceIte]
      cases popFirst _ s.pendingP2P <;> simp [phaseRank]
    · simp only [he, ↓reduceIte]
      cases B.nextStep _ _ <;> simp [phaseRank]
  | suffixKSADecide _ _ _ _ => simp [schedStep, hph, phaseRank]

/-- Multi-step monotonicity and upper bound of `phaseRank` along `runSchedState`. -/
theorem runSchedState_phaseRank_mono {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    phaseRank (runSchedState hkn hk N B t₁).phase ≤
      phaseRank (runSchedState hkn hk N B t₂).phase ∧
    phaseRank (runSchedState hkn hk N B t₂).phase ≤ k + 1 := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0
    simp [runSchedState, initSchedState, phaseRank]
  | succ t ih =>
    by_cases heq : t₁ = t + 1
    · subst heq
      have ht := runSchedState_phaseRank_mono_self hkn hk N B t
      have hs := schedStep_phaseRank_mono (hkn := hkn) (hk := hk) (N := N)
        (runSchedState hkn hk N B t) ht
      exact ⟨Nat.le_refl _, hs.2⟩
    · have h1 := ih (by omega)
      have hs := schedStep_phaseRank_mono (hkn := hkn) (hk := hk) (N := N)
        (runSchedState hkn hk N B t) h1.2
      exact ⟨Nat.le_trans h1.1 hs.1, hs.2⟩
where
  runSchedState_phaseRank_mono_self {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
      (B : BImpl n) (t : Nat) : phaseRank (runSchedState hkn hk N B t).phase ≤ k + 1 := by
    induction t with
    | zero => simp [runSchedState, initSchedState, phaseRank]
    | succ t ih =>
      exact (schedStep_phaseRank_mono (hkn := hkn) (hk := hk) (N := N)
        (runSchedState hkn hk N B t) ih).2

/-- Once `runSchedState` reaches `.suffixStep`, it remains in suffix phases thereafter. -/
theorem suffix_phase_stays_suffix {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) {t₀ : Nat} {slot₀ : Nat}
    (hsuf : (runSchedState hkn hk N B t₀).phase = .suffixStep slot₀)
    (hsb : slot₀ < 2 * (k + 1)) {t : Nat} (hle : t₀ ≤ t) :
    (∃ slot < 2 * (k + 1), (runSchedState hkn hk N B t).phase = .suffixStep slot) ∨
    (∃ i ksa val ns, ns < 2 * (k + 1) ∧
      (runSchedState hkn hk N B t).phase = .suffixKSADecide i ksa val ns) := by
  induction t with
  | zero =>
    have h0 : t₀ = 0 := by omega
    subst h0; exact Or.inl ⟨slot₀, hsb, hsuf⟩
  | succ t ih =>
    by_cases heq : t₀ = t + 1
    · subst heq; exact Or.inl ⟨slot₀, hsb, hsuf⟩
    · have hmod : ∀ x, x % (2 * (k + 1)) < 2 * (k + 1) :=
        fun x => Nat.mod_lt x (by omega)
      rcases ih (by omega) with ⟨slot, hlt, hph⟩ | ⟨i, ksa, val, ns, hlt, hph⟩
      · simp only [runSchedState, schedStep, hph]
        by_cases he : slot % 2 = 0
        · simp only [he, ↓reduceIte]
          cases popFirst _ (runSchedState hkn hk N B t).pendingP2P with
          | none => exact Or.inl ⟨_, hmod _, rfl⟩
          | some yr => rcases yr with ⟨⟨_, _, _⟩, _⟩; exact Or.inl ⟨_, hmod _, rfl⟩
        · simp only [he, ↓reduceIte]
          cases B.nextStep _ _ with
          | idle => exact Or.inl ⟨_, hmod _, rfl⟩
          | internal _ => exact Or.inl ⟨_, hmod _, rfl⟩
          | send _ _ _ => exact Or.inl ⟨_, hmod _, rfl⟩
          | ksaPropose _ _ _ => exact Or.inr ⟨_, _, _, _, hmod _, rfl⟩
          | bcastDeliver _ _ _ => exact Or.inl ⟨_, hmod _, rfl⟩
          | bcastReturn _ _ => exact Or.inl ⟨_, hmod _, rfl⟩
      · simp only [runSchedState, schedStep, hph]
        exact Or.inl ⟨ns, hlt, rfl⟩

private def suffixDist (k target : Nat) : SchedPhase k → Nat
  | .suffixStep slot => 2 * ((target + 2 * (k + 1) - slot) % (2 * (k + 1)))
  | .suffixKSADecide _ _ _ ns => 2 * ((target + 2 * (k + 1) - ns) % (2 * (k + 1))) + 1
  | _ => 0

/-- Round-robin fairness: once in `.suffixStep`, every slot `target < 2 * (k + 1)` is visited. -/
theorem suffix_visits_slot {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k) (N : Nat)
    (B : BImpl n) {t₀ : Nat} {slot₀ : Nat}
    (hsuf : (runSchedState hkn hk N B t₀).phase = .suffixStep slot₀)
    (hsb : slot₀ < 2 * (k + 1)) (target : Nat) (htb : target < 2 * (k + 1))
    (t : Nat) (hle : t₀ ≤ t) :
    ∃ t' ≥ t, (runSchedState hkn hk N B t').phase = .suffixStep target := by
  suffices h : ∀ d t, t₀ ≤ t →
      suffixDist k target (runSchedState hkn hk N B t).phase ≤ d →
      ∃ t' ≥ t, (runSchedState hkn hk N B t').phase = .suffixStep target from
    h (suffixDist k target (runSchedState hkn hk N B t).phase) t hle (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro t ht hle0
    rcases suffix_phase_stays_suffix hkn hk N B hsuf hsb ht with
      ⟨slot, hslt, hph⟩ | ⟨i, ksa, val, ns, _, hph⟩
    · rw [hph] at hle0
      simp only [suffixDist] at hle0
      have hmod0 : (target + 2 * (k + 1) - slot) % (2 * (k + 1)) = 0 := by omega
      have heq : slot = target := by
        by_cases hle' : slot ≤ target
        · have hlt : target + 2 * (k + 1) - slot = 2 * (k + 1) + (target - slot) := by omega
          rw [hlt, Nat.add_mod_left] at hmod0
          have hlt2 : target - slot < 2 * (k + 1) := by omega
          rw [Nat.mod_eq_of_lt hlt2] at hmod0
          omega
        · have hlt2 : target + 2 * (k + 1) - slot < 2 * (k + 1) := by omega
          rw [Nat.mod_eq_of_lt hlt2] at hmod0
          omega
      subst heq
      exact ⟨t, Nat.le_refl _, hph⟩
    · rw [hph] at hle0; simp [suffixDist] at hle0
  | succ d ih =>
    intro t ht hdist
    rcases suffix_phase_stays_suffix hkn hk N B hsuf hsb ht with
      ⟨slot, hslt, hph⟩ | ⟨i, ksa, val, ns, hnslt, hph⟩
    · by_cases heq : slot = target
      · subst heq; exact ⟨t, Nat.le_refl _, hph⟩
      · have hnxt_lt : (slot + 1) % (2 * (k + 1)) < 2 * (k + 1) := Nat.mod_lt _ (by omega)
        have hstep_dec : (target + 2 * (k + 1) - (slot + 1) % (2 * (k + 1))) % (2 * (k + 1)) + 1 =
            (target + 2 * (k + 1) - slot) % (2 * (k + 1)) := by
          have hneq : (target + 2 * (k + 1) - slot) % (2 * (k + 1)) ≠ 0 := by
            intro h0
            by_cases hle' : slot ≤ target
            · have h1 : target + 2 * (k + 1) - slot = 2 * (k + 1) + (target - slot) := by omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
              exact heq (by omega)
            · rw [Nat.mod_eq_of_lt (by omega)] at h0
              omega
          have hnext : (target + 2 * (k + 1) - (slot + 1) % (2 * (k + 1))) % (2 * (k + 1)) =
              (target + 2 * (k + 1) - slot - 1) % (2 * (k + 1)) := by
            by_cases hs1 : slot + 1 < 2 * (k + 1)
            · rw [Nat.mod_eq_of_lt hs1]
              have : target + 2 * (k + 1) - (slot + 1) = target + 2 * (k + 1) - slot - 1 := by omega
              rw [this]
            · have hlast : slot + 1 = 2 * (k + 1) := by omega
              rw [hlast, Nat.mod_self]
              have h1 : target + 2 * (k + 1) - 0 = 2 * (k + 1) + target := by omega
              have h2 : target + 2 * (k + 1) - slot - 1 = target := by omega
              rw [h1, h2, Nat.add_mod_left]
          rw [hnext]
          have hmod_lt : (target + 2 * (k + 1) - slot) % (2 * (k + 1)) < 2 * (k + 1) :=
            Nat.mod_lt _ (by omega)
          by_cases hle' : slot ≤ target
          · have h1 : target + 2 * (k + 1) - slot = 2 * (k + 1) + (target - slot) := by omega
            have h2 : target + 2 * (k + 1) - slot - 1 = 2 * (k + 1) + (target - slot - 1) := by omega
            rw [h2, h1, Nat.add_mod_left, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        have hph1 : (runSchedState hkn hk N B (t + 1)).phase =
            .suffixStep ((slot + 1) % (2 * (k + 1))) ∨
            ∃ i ksa val, (runSchedState hkn hk N B (t + 1)).phase =
              .suffixKSADecide i ksa val ((slot + 1) % (2 * (k + 1))) := by
          simp only [runSchedState, schedStep, hph]
          by_cases he : slot % 2 = 0
          · simp only [he, ↓reduceIte]
            cases popFirst _ (runSchedState hkn hk N B t).pendingP2P with
            | none => exact Or.inl rfl
            | some yr => rcases yr with ⟨⟨_, _, _⟩, _⟩; exact Or.inl rfl
          · simp only [he, ↓reduceIte]
            cases B.nextStep _ _ with
            | idle => exact Or.inl rfl
            | internal _ => exact Or.inl rfl
            | send _ _ _ => exact Or.inl rfl
            | ksaPropose _ _ _ => exact Or.inr ⟨_, _, _, rfl⟩
            | bcastDeliver _ _ _ => exact Or.inl rfl
            | bcastReturn _ _ => exact Or.inl rfl
        have hdist1 : suffixDist k target (runSchedState hkn hk N B (t + 1)).phase ≤ d := by
          rw [hph] at hdist
          simp only [suffixDist] at hdist
          rcases hph1 with h1 | ⟨i, ksa, val, h1⟩
          · rw [h1]; simp only [suffixDist]; omega
          · rw [h1]; simp only [suffixDist]; omega
        obtain ⟨t', ht', ht'ph⟩ := ih (t + 1) (by omega) hdist1
        exact ⟨t', by omega, ht'ph⟩
    · have hph1 : (runSchedState hkn hk N B (t + 1)).phase = .suffixStep ns := by
        simp [runSchedState, schedStep, hph]
      have hdist1 : suffixDist k target (runSchedState hkn hk N B (t + 1)).phase ≤ d := by
        rw [hph] at hdist
        simp only [suffixDist] at hdist
        rw [hph1]
        simp only [suffixDist]
        omega
      obtain ⟨t', ht', ht'ph⟩ := ih (t + 1) (by omega) hdist1
      exact ⟨t', by omega, ht'ph⟩

/-- Before suffix, every emitted step belongs to `0..k` and respects `phaseRank`. -/
theorem step_proc_bound_before_suffix {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (B : BImpl n) {t : Nat} {stp : CAMPStep n}
    (hst : alphaPlusTrace hkn hk N B t = some stp) :
    stp.proc.val < k + 1 ∧
    (phaseRank (runSchedState hkn hk N B t).phase ≤ k →
      ((runSchedState hkn hk N B t).phase = .drainL23 ∧
        stp.proc = finInc hkn ⟨k, Nat.lt_succ_self k⟩) ∨
      stp.proc.val ≤ phaseRank (runSchedState hkn hk N B t).phase) := by
  dsimp only [alphaPlusTrace] at hst
  cases hph : (runSchedState hkn hk N B t).phase with
  | loopStep i =>
    simp only [schedStep, hph] at hst
    by_cases hc : (((runSchedState hkn hk N B t).openInv (finInc hkn i)).isNone &&
        (runSchedState hkn hk N B t).curSelfDel) = true
    · simp only [hc, ↓reduceIte] at hst
      by_cases hn : (runSchedState hkn hk N B t).localDel < (N : Int)
      · simp only [hn, ↓reduceIte, Option.some.injEq] at hst
        rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
      · simp only [hn, ↓reduceIte] at hst
        cases hst
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hst
      cases hns : B.nextStep (finInc hkn i)
          ((runSchedState hkn hk N B t).bState (finInc hkn i)) with
      | idle =>
        simp only [hns, Option.some.injEq] at hst
        rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
      | internal _ =>
        simp only [hns, Option.some.injEq] at hst
        rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
      | send to _ _ =>
        simp only [hns] at hst
        by_cases hs : (to == finInc hkn i) = true
        · simp only [hs, ↓reduceIte, Option.some.injEq] at hst
          rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
          rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
      | ksaPropose _ _ _ =>
        simp only [hns, Option.some.injEq] at hst
        rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
      | bcastDeliver _ _ _ =>
        simp only [hns, Option.some.injEq] at hst
        rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
      | bcastReturn _ _ =>
        simp only [hns, Option.some.injEq] at hst
        rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
  | selfRecv i _ =>
    simp only [schedStep, hph, Option.some.injEq] at hst
    rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
  | loopKSADecide i ksa val =>
    simp only [schedStep, hph] at hst
    have hact : ∀ (c : Bool) (a b : SchedState n k B.State) (x : Option (CAMPStep n)),
        (if c = true then (a, x) else (b, x)).2 = x := fun c _ _ _ => by cases c <;> rfl
    rw [hact] at hst
    injection hst with hst
    rw [← hst]; exact ⟨i.isLt, fun _ => Or.inr (by simp [finInc, phaseRank])⟩
  | drainL23 =>
    simp only [schedStep, hph] at hst
    split at hst
    · simp only [Option.some.injEq] at hst
      rw [← hst]
      exact ⟨Nat.lt_succ_self k, fun _ => Or.inl ⟨rfl, rfl⟩⟩
    · cases hst
  | suffixStep slot =>
    simp only [schedStep, hph] at hst
    by_cases he : slot % 2 = 0
    · simp only [he, ↓reduceIte] at hst
      split at hst
      · simp only [Option.some.injEq] at hst
        rw [← hst]
        exact ⟨Nat.mod_lt _ (Nat.zero_lt_succ k), fun hle => by simp [phaseRank] at hle; omega⟩
      · cases hst
    · simp only [he, ↓reduceIte] at hst
      split at hst <;> simp only [Option.some.injEq] at hst <;> rw [← hst] <;>
        exact ⟨Nat.mod_lt _ (Nat.zero_lt_succ k), fun hle => by simp [phaseRank] at hle; omega⟩
  | suffixKSADecide i _ _ _ =>
    simp only [schedStep, hph, Option.some.injEq] at hst
    rw [← hst]
    exact ⟨i.isLt, fun hle => by simp [phaseRank] at hle; omega⟩

/-- Process `q < k` retains its initial state and no open invocation while `phaseRank < q`. -/
theorem bState_untouched_before_rank {n k : Nat} (hkn : k + 1 ≤ n) (hk : 2 ≤ k)
    (N : Nat) (B : BImpl n) (hsafe : BImplClientSafe k B) (t : Nat)
    {q : Fin n} (hql : q.val < k) (hgt : phaseRank (runSchedState hkn hk N B t).phase < q.val) :
    (runSchedState hkn hk N B t).bState q = B.init q ∧
    (runSchedState hkn hk N B t).openInv q = none := by
  induction t with
  | zero => simp [runSchedState, initSchedState]
  | succ t ih =>
    have h1 := runSchedState_phaseRank_mono hkn hk N B (by omega : t ≤ t + 1)
    have hgt_t : phaseRank (runSchedState hkn hk N B t).phase < q.val := by omega
    have ⟨ihb, iho⟩ := ih hgt_t
    have hbSpec := (runSchedState_summary hkn hk N B hsafe t).bState_spec
    have hoChg := (runSchedState_summary hkn hk N B hsafe t).openInv_change q
    have hq_ne_step : ∀ stp, alphaPlusTrace hkn hk N B t = some stp → stp.proc ≠ q := by
      intro stp hst heq
      have ⟨_, hbd⟩ := step_proc_bound_before_suffix hkn hk N B hst
      rcases hbd (by omega) with ⟨_, hp⟩ | hp
      · rw [hp] at heq; have hv := congrArg (@Fin.val n) heq; dsimp [finInc] at hv; omega
      · rw [heq] at hp; omega
    have hbEq : (runSchedState hkn hk N B (t + 1)).bState q =
        (runSchedState hkn hk N B t).bState q := by
      cases hst : alphaPlusTrace hkn hk N B t with
      | none => rw [hst] at hbSpec; exact congrFun hbSpec q
      | some stp =>
        rw [hst] at hbSpec
        exact hbSpec.1 q (hq_ne_step stp hst).symm
    have hoEq : (runSchedState hkn hk N B (t + 1)).openInv q =
        (runSchedState hkn hk N B t).openInv q := by
      rcases hoChg with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · exact h
      · exact absurd rfl (hq_ne_step _ h)
      · exact absurd rfl (hq_ne_step _ h)
    exact ⟨hbEq.trans ihb, hoEq.trans iho⟩

end TerminationAndAdmissibility

end PNP.GayMP24AdversarialSchedulerCore
