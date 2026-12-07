/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Image
import Mathlib.Data.List.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Externally-Observable State Machines & Refinement Mappings (Abadi & Lamport 1991)

This module establishes the foundational semantic model of Martín Abadi and Leslie Lamport,
*"The existence of refinement mappings"*, *Theoretical Computer Science* **82**(2):253–284
(May 1991, `doi:10.1016/0304-3975(91)90224-p`; preliminary LICS 1988). It builds on the
refinement-mapping tradition of Abadi & Lamport (1988/1991), Lynch & Vaandrager (1995)
forward/backward simulations, Lamport (1994) TLA, and prior interactive-prover mechanizations
of refinement mappings and prophecy variables (e.g., Merz's Isabelle/TLA development and
Jung et al.'s Iris prophecy-variable formalization).

## Contents

1. **Stuttering Equivalence (`StutterMap`, `StutterExt`, `stutterFree`, `StutterEq`):**
   - `StutterMap r`: monotone surjections `r : ℕ → ℕ` starting at `0` with unit-or-zero steps
     (`r (n + 1) = r n ∨ r (n + 1) = r n + 1`).
   - `stutterFree β`: canonical stutter-free reduction collapsing every finite stuttering
     plateau while preserving infinite final stuttering.
   - Equivalence theorem (`stutterEq_iff_exists_stutterExt`): `StutterEq β₁ β₂` holds iff `β₁`
     and `β₂` share a common stuttering-free base via `StutterExt`, yielding functoriality
     under pointwise projection (`StutterEq.map`).
2. **Externally-Observable State Machines (`Spec E I`):**
   - `Spec E I` pairs an external (visible) state type `E`, an internal (private) state type `I`,
     initial predicate `Init`, transition relation `Next` (with stuttering built into `Step`),
     and supplementary liveness property `L ⊆ (ℕ → E × I)`.
   - `Beh S`, external projection `projE`, exact external traces `BehE S`, stuttering-closed
     external traces `StutterBehE S`, and implementation relations `ImplementsLockstep` and
     `Implements`.
3. **Structural Hypotheses of Abadi–Lamport Completeness:**
   - Finite valid executions (`ValidPrefix`) and reachability (`Reachable`).
   - Machine closure (`MachineClosed`), stepwise finite invisible nondeterminism (`HasFIN`)
     with prefix-finiteness (`hasFIN_validInternalExecs_finite`), internal continuity
     (`InternallyContinuous`), and stuttering-closed specifications (`StutterClosedSpec`).
4. **Refinement Mappings (`RefMap`) & Flagship Theorem 1:**
   - `RefMap S₁ S₂ f` preserves initial states, reachable transitions (up to stuttering),
     and supplementary liveness.
   - `al91_refMap_sound_and_composable`: every refinement mapping unconditionally certifies
     both lockstep and stuttering-closed implementation, admits an identity mapping, and
     composes transitively.
-/

namespace PNP.AL91StateMachineSpecCore

open Set

/-! ## Section 1: Stuttering Maps, Canonical Stutter Reduction, and Stuttering Equivalence -/

/-- A stuttering index map `r : ℕ → ℕ` starts at `0`, advances by `0` or `1` at each step,
and hits every natural number (surjective). -/
structure StutterMap (r : ℕ → ℕ) : Prop where
  -- Starts at index `0`.
  zero : r 0 = 0
  -- Each step either stutters (`r n`) or advances by `1` (`r n + 1`).
  step : ∀ n, r (n + 1) = r n ∨ r (n + 1) = r n + 1
  -- Unbounded / surjective onto `ℕ`.
  surj : ∀ k, ∃ n, r n = k

/-- The identity function is a stuttering map. -/
theorem stutterMap_id : StutterMap id where
  zero := rfl
  step _ := Or.inr rfl
  surj k := ⟨k, rfl⟩

/-- Stuttering maps are monotone. -/
theorem StutterMap.monotone {r : ℕ → ℕ} (hr : StutterMap r) : Monotone r := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases hr.step n with h | h <;> omega

/-- Composition of two stuttering maps is a stuttering map. -/
theorem StutterMap.comp {r₁ r₂ : ℕ → ℕ} (h₁ : StutterMap r₁) (h₂ : StutterMap r₂) :
    StutterMap (r₂ ∘ r₁) where
  zero := by simp [h₁.zero, h₂.zero]
  step n := by
    change r₂ (r₁ (n + 1)) = r₂ (r₁ n) ∨ r₂ (r₁ (n + 1)) = r₂ (r₁ n) + 1
    rcases h₁.step n with h | h
    · left; rw [h]
    · rw [h]; exact h₂.step (r₁ n)
  surj k := by
    obtain ⟨m, hm⟩ := h₂.surj k
    obtain ⟨n, hn⟩ := h₁.surj m
    exact ⟨n, by simp [hn, hm]⟩

/-- Discrete intermediate value theorem for a `0`/`1`-stepping function: every value between
`r a` and `r b` is attained at some index `m` with `a ≤ m ≤ b`. -/
theorem exists_eq_of_step_zero_one {r : ℕ → ℕ}
    (hstep : ∀ n, r (n + 1) = r n ∨ r (n + 1) = r n + 1)
    {a b v : ℕ} (hab : a ≤ b) (hlo : r a ≤ v) (hhi : v ≤ r b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ r m = v := by
  induction b with
  | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha
      exact ⟨0, le_rfl, le_rfl, le_antisymm hlo hhi⟩
  | succ b ih =>
      by_cases hlt : a ≤ b
      · by_cases hv : v ≤ r b
        · obtain ⟨m, hma, hmb, hrm⟩ := ih hlt hv
          exact ⟨m, hma, Nat.le_succ_of_le hmb, hrm⟩
        · have hv' : v = r (b + 1) := by
            rcases hstep b with h | h <;> omega
          exact ⟨b + 1, hab, le_rfl, hv'.symm⟩
      · have ha : a = b + 1 := by omega
        subst ha
        exact ⟨b + 1, le_rfl, le_rfl, le_antisymm hlo hhi⟩

/-- Extending a finite `0`/`1`-stepping prefix `r` past index `n` by unit increments yields
a full `StutterMap`. -/
def stutterTail (r : ℕ → ℕ) (n : ℕ) (k : ℕ) : ℕ :=
  if k ≤ n then r k else r n + (k - n)

/-- `stutterTail r n` agrees with `r` on all indices `k ≤ n`. -/
theorem stutterTail_eq_of_le (r : ℕ → ℕ) {n k : ℕ} (hk : k ≤ n) :
    stutterTail r n k = r k := by
  simp [stutterTail, hk]

/-- Any `0`/`1`-stepping prefix starting at `r 0 = 0` extends via `stutterTail r n` to a
`StutterMap`. -/
theorem stutterMap_stutterTail {r : ℕ → ℕ} {n : ℕ} (h0 : r 0 = 0)
    (hstep : ∀ k, k < n → r (k + 1) = r k ∨ r (k + 1) = r k + 1) :
    StutterMap (stutterTail r n) where
  zero := by simp [stutterTail, h0]
  step k := by
    by_cases hk : k < n
    · have hk1 : k + 1 ≤ n := hk
      have hk0 : k ≤ n := Nat.le_of_lt hk
      simp only [stutterTail, hk0, hk1, ↓reduceIte]
      exact hstep k hk
    · by_cases hkeq : k = n
      · subst hkeq
        right
        simp [stutterTail]
      · have hgt : ¬ k ≤ n := by omega
        have hgt1 : ¬ k + 1 ≤ n := by omega
        right
        simp only [stutterTail, hgt, hgt1, ↓reduceIte]
        omega
  surj m := by
    by_cases hm : m ≤ r n
    · have hstep' : ∀ k, stutterTail r n (k + 1) = stutterTail r n k ∨
          stutterTail r n (k + 1) = stutterTail r n k + 1 := by
        intro k
        by_cases hk : k < n
        · have hk0 : k ≤ n := Nat.le_of_lt hk
          have hk1 : k + 1 ≤ n := hk
          simp only [stutterTail, hk0, hk1, ↓reduceIte]
          exact hstep k hk
        · by_cases hkeq : k = n
          · subst hkeq; right; simp [stutterTail]
          · have hgt : ¬ k ≤ n := by omega
            have hgt1 : ¬ k + 1 ≤ n := by omega
            right; simp only [stutterTail, hgt, hgt1, ↓reduceIte]; omega
      have hlo : stutterTail r n 0 ≤ m := by simp [stutterTail, h0]
      have hhi : m ≤ stutterTail r n n := by simp [stutterTail, hm]
      obtain ⟨k, _, _, hkm⟩ := exists_eq_of_step_zero_one hstep' (Nat.zero_le n) hlo hhi
      exact ⟨k, hkm⟩
    · refine ⟨n + (m - r n), ?_⟩
      have hgt : ¬ n + (m - r n) ≤ n := by omega
      simp only [stutterTail, hgt, ↓reduceIte]
      omega

/-- `StutterExt β γ` holds when `β` is obtained from `γ` by inserting finite stuttering
steps via a stuttering map `r`. -/
def StutterExt {α : Type*} (β γ : ℕ → α) : Prop :=
  ∃ r : ℕ → ℕ, StutterMap r ∧ ∀ n, β n = γ (r n)

/-- Every behavior is a stuttering extension of itself. -/
theorem StutterExt.refl {α : Type*} (β : ℕ → α) : StutterExt β β :=
  ⟨id, stutterMap_id, fun _ => rfl⟩

/-- Stuttering extension is transitive. -/
theorem StutterExt.trans {α : Type*} {β γ δ : ℕ → α}
    (h₁ : StutterExt β γ) (h₂ : StutterExt γ δ) : StutterExt β δ := by
  obtain ⟨r₁, hr₁, hβ⟩ := h₁
  obtain ⟨r₂, hr₂, hγ⟩ := h₂
  exact ⟨r₂ ∘ r₁, hr₁.comp hr₂, fun n => by simp [hβ n, hγ (r₁ n)]⟩

/-- Stuttering extension commutes with pointwise mapping. -/
theorem StutterExt.map {α α' : Type*} (f : α → α') {β γ : ℕ → α}
    (h : StutterExt β γ) : StutterExt (f ∘ β) (f ∘ γ) := by
  obtain ⟨r, hr, hβ⟩ := h
  exact ⟨r, hr, fun n => by simp [hβ n]⟩

/-- The next strictly later index where `β` changes value from `β n`, if any exists. -/
noncomputable def nextChange {α : Type*} (β : ℕ → α) (n : ℕ) : Option ℕ :=
  open Classical in
  if h : ∃ m, n < m ∧ β m ≠ β n then some (Nat.find h) else none

/-- Sequence of canonical change indices of `β`, freezing at the last change if `β`
eventually becomes constant. -/
noncomputable def changeIdx {α : Type*} (β : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      match nextChange β (changeIdx β k) with
      | some m => m
      | none => changeIdx β k

/-- Canonical stutter-free reduction `♮β` of an infinite behavior `β`. -/
noncomputable def stutterFree {α : Type*} (β : ℕ → α) : ℕ → α :=
  fun k => β (changeIdx β k)

/-- Specification of `nextChange β n = some m`: `m` is the least index `> n` with `β m ≠ β n`. -/
theorem nextChange_eq_some_iff {α : Type*} (β : ℕ → α) (n m : ℕ) :
    nextChange β n = some m ↔
      n < m ∧ β m ≠ β n ∧ ∀ j, n < j → j < m → β j = β n := by
  classical
  unfold nextChange
  split_ifs with h
  · constructor
    · intro hm
      have heq : Nat.find h = m := Option.some.inj hm
      subst heq
      obtain ⟨hlt, hne⟩ := Nat.find_spec h
      refine ⟨hlt, hne, fun j hnj hjm => ?_⟩
      by_contra hjne
      exact Nat.find_min h hjm ⟨hnj, hjne⟩
    · rintro ⟨hlt, hne, hmin⟩
      congr 1
      apply le_antisymm
      · exact Nat.find_min' h ⟨hlt, hne⟩
      · by_contra hlt'
        push Not at hlt'
        obtain ⟨h1, h2⟩ := Nat.find_spec h
        exact h2 (hmin _ h1 hlt')
  · constructor
    · intro h'
      cases h'
    · rintro ⟨hlt, hne, _⟩
      exact (h ⟨m, hlt, hne⟩).elim

/-- Specification of `nextChange β n = none`: `β` is constant on all indices `≥ n`. -/
theorem nextChange_eq_none_iff {α : Type*} (β : ℕ → α) (n : ℕ) :
    nextChange β n = none ↔ ∀ m, n ≤ m → β m = β n := by
  classical
  unfold nextChange
  split_ifs with h
  · constructor
    · intro h'; cases h'
    · intro hall
      obtain ⟨m, hnm, hne⟩ := h
      exact (hne (hall m (Nat.le_of_lt hnm))).elim
  · constructor
    · intro _ m hnm
      rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
      · rfl
      · by_contra hne
        exact h ⟨m, hlt, hne⟩
    · intro _; rfl

/-- `changeIdx β` is monotone. -/
theorem changeIdx_mono {α : Type*} (β : ℕ → α) : Monotone (changeIdx β) := by
  refine monotone_nat_of_le_succ fun k => ?_
  change changeIdx β k ≤ match nextChange β (changeIdx β k) with
    | some m => m | none => changeIdx β k
  cases h : nextChange β (changeIdx β k) with
  | none => exact le_rfl
  | some m =>
      have ⟨hlt, _, _⟩ := (nextChange_eq_some_iff β _ m).1 h
      exact Nat.le_of_lt hlt

/-- If `nextChange β (changeIdx β k) = some m`, then `β` stays equal to `β (changeIdx β k)`
on `[changeIdx β k, m)`. -/
theorem eq_of_le_lt_nextChange {α : Type*} (β : ℕ → α) {n m j : ℕ}
    (h : nextChange β n = some m) (hnj : n ≤ j) (hjm : j < m) :
    β j = β n := by
  rcases Nat.eq_or_lt_of_le hnj with rfl | hlt
  · rfl
  · exact ((nextChange_eq_some_iff β n m).1 h).2.2 j hlt hjm

/-- Counting the number of change points strictly inside `(0, n]`. -/
noncomputable def changeCount {α : Type*} (β : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      open Classical in
      if β (n + 1) = β n then changeCount β n else changeCount β n + 1

/-- `changeCount β` starts at `0` and steps by `0` or `1`. -/
theorem changeCount_step {α : Type*} (β : ℕ → α) (n : ℕ) :
    changeCount β (n + 1) = changeCount β n ∨ changeCount β (n + 1) = changeCount β n + 1 := by
  classical
  change (if β (n + 1) = β n then changeCount β n else changeCount β n + 1) = changeCount β n ∨
    (if β (n + 1) = β n then changeCount β n else changeCount β n + 1) = changeCount β n + 1
  split_ifs <;> simp

/-- Key invariant linking `changeCount β n` and `changeIdx β`: at every `n`,
`changeIdx β (changeCount β n) ≤ n`, `β` is constant on `[changeIdx β (changeCount β n), n]`,
and `nextChange β (changeIdx β (changeCount β n))` cannot land at or before `n`. -/
theorem changeIdx_changeCount_spec {α : Type*} (β : ℕ → α) (n : ℕ) :
    changeIdx β (changeCount β n) ≤ n ∧
    (∀ j, changeIdx β (changeCount β n) ≤ j → j ≤ n → β j = β n) ∧
    (∀ m, nextChange β (changeIdx β (changeCount β n)) = some m → n < m) := by
  classical
  induction n with
  | zero =>
      refine ⟨le_rfl, fun j hj1 hj2 => ?_, fun m hm => ?_⟩
      · have hj : j = 0 := by omega
        subst hj; rfl
      · exact ((nextChange_eq_some_iff β 0 m).1 hm).1
  | succ n ih =>
      obtain ⟨hle, hconst, hnext⟩ := ih
      set k := changeCount β n
      by_cases heq : β (n + 1) = β n
      · have hck : changeCount β (n + 1) = k := by simp [changeCount, heq, k]
        rw [hck]
        refine ⟨Nat.le_succ_of_le hle, fun j hj1 hj2 => ?_, fun m hm => ?_⟩
        · rcases Nat.eq_or_lt_of_le hj2 with rfl | hlt
          · rfl
          · exact (hconst j hj1 (Nat.lt_succ_iff.1 hlt)).trans heq.symm
        · have hnm := hnext m hm
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hnm) with hlt' | heq'
          · exact hlt'
          · exfalso
            have hne := ((nextChange_eq_some_iff β (changeIdx β k) m).1 hm).2.1
            have hbn : β (changeIdx β k) = β n := hconst _ le_rfl hle
            rw [← heq', hbn] at hne
            exact hne heq
      · have hck : changeCount β (n + 1) = k + 1 := by simp [changeCount, heq, k]
        rw [hck]
        have hbn : β (changeIdx β k) = β n := hconst _ le_rfl hle
        have hnc : nextChange β (changeIdx β k) = some (n + 1) := by
          rw [nextChange_eq_some_iff]
          refine ⟨Nat.lt_succ_of_le hle, ?_, fun j hj1 hj2 => ?_⟩
          · rw [hbn]; exact heq
          · exact (hconst j (Nat.le_of_lt hj1) (Nat.lt_succ_iff.1 hj2)).trans hbn.symm
        have hci : changeIdx β (k + 1) = n + 1 := by simp [changeIdx, hnc]
        rw [hci]
        refine ⟨le_rfl, fun j hj1 hj2 => ?_, fun m hm => ?_⟩
        · have hj : j = n + 1 := le_antisymm hj2 hj1
          subst hj; rfl
        · exact ((nextChange_eq_some_iff β (n + 1) m).1 hm).1

/-- Every behavior `β` is a stuttering extension of its canonical stutter-free form
`stutterFree β`. -/
theorem stutterExt_stutterFree {α : Type*} (β : ℕ → α) : StutterExt β (stutterFree β) := by
  classical
  by_cases hunb : ∀ k, ∃ n, changeCount β n = k
  · refine ⟨changeCount β, ⟨rfl, changeCount_step β, hunb⟩, fun n => ?_⟩
    obtain ⟨hle, hconst, _⟩ := changeIdx_changeCount_spec β n
    exact (hconst (changeIdx β (changeCount β n)) le_rfl hle).symm
  · push Not at hunb
    obtain ⟨K, hK⟩ := hunb
    have hltK : ∀ n, changeCount β n < K := by
      intro n
      by_contra hge
      push Not at hge
      have h0 : changeCount β 0 ≤ K := Nat.zero_le K
      obtain ⟨m, _, _, hm⟩ :=
        exists_eq_of_step_zero_one (changeCount_step β) (Nat.zero_le n) h0 hge
      exact hK m hm
    have hexN : ∃ N, ∀ n, N ≤ n → changeCount β n = changeCount β N := by
      have hmono : Monotone (changeCount β) :=
        monotone_nat_of_le_succ fun i => by rcases changeCount_step β i with h | h <;> omega
      have hbound : ∀ M : ℕ, (∀ n, changeCount β n ≤ M) →
          ∃ N, ∀ n, N ≤ n → changeCount β n = changeCount β N := by
        intro M
        induction M with
        | zero =>
            intro hM
            exact ⟨0, fun n _ => by have := hM n; have := hM 0; omega⟩
        | succ M ih =>
            intro hM
            by_cases hex : ∃ N, changeCount β N = M + 1
            · obtain ⟨N, hN⟩ := hex
              refine ⟨N, fun n hNn => ?_⟩
              have hle : M + 1 ≤ changeCount β n := hN ▸ hmono hNn
              have hge : changeCount β n ≤ M + 1 := hM n
              omega
            · push Not at hex
              exact ih fun n => by have := hM n; have := hex n; omega
      exact hbound K (fun n => Nat.le_of_lt (hltK n))
    obtain ⟨N, hNconst⟩ := hexN
    have hβconst : ∀ n, N ≤ n → β n = β N := by
      intro n hNn
      induction n, hNn using Nat.le_induction with
      | base => rfl
      | succ m hNm ih =>
          have hstep1 : changeCount β (m + 1) = changeCount β m := by
            rw [hNconst (m + 1) (Nat.le_succ_of_le hNm), hNconst m hNm]
          have hbm : β (m + 1) = β m := by
            by_contra hne
            have : changeCount β (m + 1) = changeCount β m + 1 := by simp [changeCount, hne]
            omega
          exact hbm.trans ih
    have hncN : nextChange β (changeIdx β (changeCount β N)) = none := by
      rw [nextChange_eq_none_iff]
      obtain ⟨hleN, hconstN, _⟩ := changeIdx_changeCount_spec β N
      have hciN : β (changeIdx β (changeCount β N)) = β N := hconstN _ le_rfl hleN
      intro m hm
      by_cases hmN : m ≤ N
      · exact (hconstN m hm hmN).trans hciN.symm
      · exact (hβconst m (by omega)).trans hciN.symm
    have hci_ge : ∀ j, changeCount β N ≤ j →
        changeIdx β j = changeIdx β (changeCount β N) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
          simp only [changeIdx, ih, hncN]
    refine ⟨stutterTail (changeCount β) N,
      stutterMap_stutterTail rfl (fun k _ => changeCount_step β k), fun n => ?_⟩
    by_cases hn : n ≤ N
    · rw [stutterTail_eq_of_le _ hn]
      obtain ⟨hle, hconst, _⟩ := changeIdx_changeCount_spec β n
      exact (hconst _ le_rfl hle).symm
    · have hge : N ≤ n := by omega
      have hst : stutterTail (changeCount β) N n = changeCount β N + (n - N) := by
        simp [stutterTail, hn]
      unfold stutterFree
      rw [hst, hci_ge _ (Nat.le_add_right _ _)]
      obtain ⟨hleN, hconstN, _⟩ := changeIdx_changeCount_spec β N
      exact (hβconst n hge).trans (hconstN _ le_rfl hleN).symm

/-- Stuttering extension preserves the canonical stutter-free form `stutterFree`. -/
theorem stutterFree_eq_of_stutterExt {α : Type*} {β γ : ℕ → α}
    (h : StutterExt β γ) : stutterFree β = stutterFree γ := by
  classical
  obtain ⟨r, hr, hβ⟩ := h
  have hinv : ∀ k,
      changeIdx γ k ≤ r (changeIdx β k) ∧
      (∀ j, changeIdx γ k ≤ j → j ≤ r (changeIdx β k) → γ j = γ (changeIdx γ k)) := by
    intro k
    induction k with
    | zero =>
        simp only [changeIdx, hr.zero]
        refine ⟨le_rfl, fun j hj1 hj2 => ?_⟩
        have hj : j = 0 := by omega
        rw [hj]
    | succ k ih =>
        obtain ⟨hle, hconst⟩ := ih
        set a := changeIdx β k
        set b := changeIdx γ k
        have hba : β a = γ b := by
          rw [hβ a]
          exact hconst (r a) hle le_rfl
        cases hnca : nextChange β a with
        | some a' =>
            have hciβ : changeIdx β (k + 1) = a' := by simp [changeIdx, a, hnca]
            obtain ⟨haa', hneβ, hminβ⟩ := (nextChange_eq_some_iff β a a').1 hnca
            have hraa' : r a ≤ r a' := hr.monotone (Nat.le_of_lt haa')
            have hneγ : γ (r a') ≠ γ b := by rw [← hβ a', ← hba]; exact hneβ
            have hbra' : b < r a' := by
              by_contra hle'
              push Not at hle'
              have : r a' = b := le_antisymm hle' (hle.trans hraa')
              rw [this] at hneγ
              exact hneγ rfl
            have hexγ : ∃ j, b < j ∧ γ j ≠ γ b := ⟨r a', hbra', hneγ⟩
            have hncb : nextChange γ b = some (Nat.find hexγ) := by
              unfold nextChange
              simp [hexγ]
            set b' := Nat.find hexγ
            have hciγ : changeIdx γ (k + 1) = b' := by simp [changeIdx, b, hncb]
            obtain ⟨hbb', hneb', _⟩ := (nextChange_eq_some_iff γ b b').1 hncb
            have hb'le : b' ≤ r a' := Nat.find_min' hexγ ⟨hbra', hneγ⟩
            have hrab' : r a < b' := by
              by_contra hle'
              push Not at hle'
              exact hneb' (hconst b' (Nat.le_of_lt hbb') hle')
            have hb'eq : r a' = b' := by
              by_contra hne'
              have hb'lt : b' < r a' := Nat.lt_of_le_of_ne hb'le (Ne.symm hne')
              obtain ⟨m, ham, hma', hrm⟩ :=
                exists_eq_of_step_zero_one hr.step (Nat.le_of_lt haa')
                  (Nat.le_of_lt hrab') (Nat.le_of_lt hb'lt)
              have ham' : a < m := by
                rcases Nat.eq_or_lt_of_le ham with rfl | hlt
                · omega
                · exact hlt
              have hma'' : m < a' := by
                rcases Nat.eq_or_lt_of_le hma' with rfl | hlt
                · omega
                · exact hlt
              have hbm : β m = β a := hminβ m ham' hma''
              rw [hβ m, hrm, hba] at hbm
              exact hneb' hbm
            rw [hciβ, hciγ, hb'eq]
            refine ⟨le_rfl, fun j hj1 hj2 => ?_⟩
            have hj : j = b' := by omega
            rw [hj]
        | none =>
            have hciβ : changeIdx β (k + 1) = a := by simp [changeIdx, a, hnca]
            have hallβ : ∀ m, a ≤ m → β m = β a := (nextChange_eq_none_iff β a).1 hnca
            have hncb : nextChange γ b = none := by
              rw [nextChange_eq_none_iff]
              intro j hbj
              by_cases hjra : j ≤ r a
              · exact hconst j hbj hjra
              · obtain ⟨m, hrm⟩ := hr.surj j
                have ham : a ≤ m := by
                  by_contra hlt
                  push Not at hlt
                  have : r m ≤ r a := hr.monotone (Nat.le_of_lt hlt)
                  omega
                have hbm := hallβ m ham
                rw [hβ m, hrm, hba] at hbm
                exact hbm
            have hciγ : changeIdx γ (k + 1) = b := by simp [changeIdx, b, hncb]
            rw [hciβ, hciγ]
            exact ⟨hle, hconst⟩
  funext k
  obtain ⟨hle, hconst⟩ := hinv k
  change β (changeIdx β k) = γ (changeIdx γ k)
  rw [hβ (changeIdx β k)]
  exact hconst _ hle le_rfl

/-- Two infinite behaviors are stuttering-equivalent iff they have identical canonical
stutter-free reductions. -/
def StutterEq {α : Type*} (β₁ β₂ : ℕ → α) : Prop :=
  stutterFree β₁ = stutterFree β₂

/-- Reflexivity of stuttering equivalence. -/
theorem StutterEq.refl {α : Type*} (β : ℕ → α) : StutterEq β β := rfl

/-- Symmetry of stuttering equivalence. -/
theorem StutterEq.symm {α : Type*} {β₁ β₂ : ℕ → α} (h : StutterEq β₁ β₂) :
    StutterEq β₂ β₁ := Eq.symm h

/-- Transitivity of stuttering equivalence. -/
theorem StutterEq.trans {α : Type*} {β₁ β₂ β₃ : ℕ → α}
    (h₁ : StutterEq β₁ β₂) (h₂ : StutterEq β₂ β₃) : StutterEq β₁ β₃ := Eq.trans h₁ h₂

/-- Stuttering extension implies stuttering equivalence. -/
theorem stutterEq_of_stutterExt {α : Type*} {β γ : ℕ → α} (h : StutterExt β γ) :
    StutterEq β γ := stutterFree_eq_of_stutterExt h

/-- Characterization of `StutterEq`: two behaviors are stuttering-equivalent iff they are
both stuttering extensions of a common behavior. -/
theorem stutterEq_iff_exists_stutterExt {α : Type*} (β₁ β₂ : ℕ → α) :
    StutterEq β₁ β₂ ↔ ∃ γ, StutterExt β₁ γ ∧ StutterExt β₂ γ := by
  constructor
  · intro h
    refine ⟨stutterFree β₁, stutterExt_stutterFree β₁, ?_⟩
    rw [h]
    exact stutterExt_stutterFree β₂
  · rintro ⟨γ, h₁, h₂⟩
    exact (stutterFree_eq_of_stutterExt h₁).trans (stutterFree_eq_of_stutterExt h₂).symm

/-- Stuttering equivalence is preserved by any pointwise map `f`. -/
theorem StutterEq.map {α α' : Type*} (f : α → α') {β₁ β₂ : ℕ → α}
    (h : StutterEq β₁ β₂) : StutterEq (f ∘ β₁) (f ∘ β₂) := by
  rw [stutterEq_iff_exists_stutterExt] at h ⊢
  obtain ⟨γ, h₁, h₂⟩ := h
  exact ⟨f ∘ γ, h₁.map f, h₂.map f⟩

/-- A behavior property `P` is stuttering-closed if it is invariant under `StutterEq`. -/
def StutterClosed {α : Type*} (P : Set (ℕ → α)) : Prop :=
  ∀ β₁ β₂, StutterEq β₁ β₂ → β₁ ∈ P → β₂ ∈ P

/-- `Set.univ` is stuttering-closed. -/
theorem stutterClosed_univ {α : Type*} : StutterClosed (Set.univ : Set (ℕ → α)) :=
  fun _ _ _ _ => trivial

/-- Stuttering-closed properties are preserved under stuttering extension in both directions. -/
theorem StutterClosed.iff_of_stutterExt {α : Type*} {P : Set (ℕ → α)} (hP : StutterClosed P)
    {β γ : ℕ → α} (h : StutterExt β γ) : β ∈ P ↔ γ ∈ P :=
  ⟨hP β γ (stutterEq_of_stutterExt h), hP γ β (stutterEq_of_stutterExt h).symm⟩

/-! ## Section 2: Externally-Observable State Machine Specifications (`Spec`) -/

/-- An externally-observable state machine specification `Spec E I` in the sense of
Abadi & Lamport (1991), with external state `E`, internal state `I`, initial predicate `Init`,
transition relation `Next`, and supplementary liveness property `L`. -/
structure Spec (E I : Type*) where
  -- Initial state predicate on `(external, internal)` pairs.
  Init : E × I → Prop
  -- Non-stuttering transition relation (stuttering is always permitted via `Step`).
  Next : E × I → E × I → Prop
  -- Supplementary liveness / acceptance property on infinite behaviors.
  L : Set (ℕ → E × I)

namespace Spec

variable {E I I₁ I₂ I₃ : Type*}

/-- Reflexive (stuttering-allowing) transition relation `[Next]_v`: either a `Next` transition
or a stuttering step `s' = s`. -/
def Step (S : Spec E I) (s s' : E × I) : Prop :=
  S.Next s s' ∨ s' = s

/-- Every state can take a stuttering step to itself. -/
theorem step_refl (S : Spec E I) (s : E × I) : S.Step s s := Or.inr rfl

/-- Project an infinite state behavior `ℕ → E × I` onto its externally visible trace `ℕ → E`. -/
def projE (σ : ℕ → E × I) : ℕ → E := fun n => (σ n).1

/-- Machine behaviors (safety part): infinite sequences starting in `Init` where every adjacent
pair satisfies `Step`. -/
def MachineBeh (S : Spec E I) : Set (ℕ → E × I) :=
  { σ | S.Init (σ 0) ∧ ∀ n, S.Step (σ n) (σ (n + 1)) }

/-- Full behaviors of `S`: machine behaviors that also satisfy the supplementary property `L`. -/
def Beh (S : Spec E I) : Set (ℕ → E × I) :=
  { σ | σ ∈ S.MachineBeh ∧ σ ∈ S.L }

/-- Externally visible behaviors `Π_E(Beh(S))` of specification `S`. -/
def BehE (S : Spec E I) : Set (ℕ → E) :=
  projE '' S.Beh

/-- Stuttering closure of the externally visible behaviors of `S`. -/
def StutterBehE (S : Spec E I) : Set (ℕ → E) :=
  { β | ∃ σ ∈ S.Beh, StutterEq β (projE σ) }

/-- Exact lockstep external trace inclusion `BehE S₁ ⊆ BehE S₂`. -/
def ImplementsLockstep (S₁ : Spec E I₁) (S₂ : Spec E I₂) : Prop :=
  S₁.BehE ⊆ S₂.BehE

/-- Stuttering-closed trace inclusion (`S₁` implements `S₂`): every externally visible behavior
of `S₁` is stuttering-equivalent to an externally visible behavior of `S₂`. -/
def Implements (S₁ : Spec E I₁) (S₂ : Spec E I₂) : Prop :=
  S₁.StutterBehE ⊆ S₂.StutterBehE

/-- Equivalent pointwise formulation of `Implements S₁ S₂`. -/
theorem implements_iff (S₁ : Spec E I₁) (S₂ : Spec E I₂) :
    Implements S₁ S₂ ↔ ∀ σ₁ ∈ S₁.Beh, ∃ σ₂ ∈ S₂.Beh, StutterEq (projE σ₁) (projE σ₂) := by
  constructor
  · intro h σ₁ hσ₁
    exact h ⟨σ₁, hσ₁, StutterEq.refl _⟩
  · intro h β ⟨σ₁, hσ₁, hβ⟩
    obtain ⟨σ₂, hσ₂, h12⟩ := h σ₁ hσ₁
    exact ⟨σ₂, hσ₂, hβ.trans h12⟩

/-- `Implements` is reflexive. -/
theorem implements_refl (S : Spec E I) : Implements S S := fun _ h => h

/-- `Implements` is transitive. -/
theorem implements_trans {S₁ : Spec E I₁} {S₂ : Spec E I₂} {S₃ : Spec E I₃}
    (h₁₂ : Implements S₁ S₂) (h₂₃ : Implements S₂ S₃) : Implements S₁ S₃ :=
  Set.Subset.trans h₁₂ h₂₃

/-- Lockstep trace inclusion implies stuttering-closed implementation. -/
theorem implements_of_lockstep {S₁ : Spec E I₁} {S₂ : Spec E I₂}
    (h : ImplementsLockstep S₁ S₂) : Implements S₁ S₂ := by
  rw [implements_iff]
  intro σ₁ hσ₁
  obtain ⟨σ₂, hσ₂, heq⟩ := h ⟨σ₁, hσ₁, rfl⟩
  exact ⟨σ₂, hσ₂, by rw [heq]; exact StutterEq.refl _⟩

/-- When `S₂.BehE` is stuttering-closed, stuttering-closed implementation implies exact
lockstep trace inclusion. -/
theorem implementsLockstep_of_implements {S₁ : Spec E I₁} {S₂ : Spec E I₂}
    (hImpl : Implements S₁ S₂) (hStut : StutterClosed S₂.BehE) :
    ImplementsLockstep S₁ S₂ := by
  rintro β ⟨σ₁, hσ₁, rfl⟩
  obtain ⟨σ₂, hσ₂, hst⟩ := (implements_iff S₁ S₂).1 hImpl σ₁ hσ₁
  exact hStut (projE σ₂) (projE σ₁) hst.symm ⟨σ₂, hσ₂, rfl⟩

/-- Stuttering extension preserves machine behaviors. -/
theorem machineBeh_of_stutterExt {S : Spec E I} {σ σ' : ℕ → E × I}
    (hσ : σ ∈ S.MachineBeh) (hext : StutterExt σ' σ) : σ' ∈ S.MachineBeh := by
  obtain ⟨r, hr, hσ'⟩ := hext
  refine ⟨?_, fun n => ?_⟩
  · rw [hσ' 0, hr.zero]
    exact hσ.1
  · rw [hσ' n, hσ' (n + 1)]
    rcases hr.step n with h | h
    · rw [h]; exact S.step_refl _
    · rw [h]; exact hσ.2 (r n)

/-- If `S.L` is stuttering-closed, then stuttering extension preserves full behaviors `S.Beh`. -/
theorem beh_of_stutterExt {S : Spec E I} (hL : StutterClosed S.L) {σ σ' : ℕ → E × I}
    (hσ : σ ∈ S.Beh) (hext : StutterExt σ' σ) : σ' ∈ S.Beh :=
  ⟨machineBeh_of_stutterExt hσ.1 hext, hL σ σ' (stutterEq_of_stutterExt hext).symm hσ.2⟩

/-! ## Section 3: Finite Executions, Reachability, Machine Closure, `FIN`, and Continuity -/

/-- A non-empty list `u` is a valid finite execution prefix of `S` if its first state satisfies
`Init` and every consecutive pair satisfies `Step`. -/
def ValidPrefix (S : Spec E I) (u : List (E × I)) : Prop :=
  ∃ hne : u ≠ [],
    S.Init (u[0]'(List.length_pos_of_ne_nil hne)) ∧
    ∀ k (hk : k + 1 < u.length), S.Step (u[k]'(Nat.lt_of_succ_lt hk)) u[k + 1]

/-- A singleton `[s]` is a valid prefix iff `S.Init s`. -/
theorem validPrefix_singleton (S : Spec E I) (s : E × I) :
    S.ValidPrefix [s] ↔ S.Init s := by
  constructor
  · rintro ⟨_, h0, _⟩; exact h0
  · intro h0
    exact ⟨List.cons_ne_nil _ _, h0, fun k hk => by simp at hk⟩

/-- Appending a valid successor `s'` to a valid prefix `u` yields a valid prefix. -/
theorem validPrefix_append_singleton {S : Spec E I} {u : List (E × I)} {s s' : E × I}
    (hu : S.ValidPrefix u) (hlast : u.getLast? = some s) (hstep : S.Step s s') :
    S.ValidPrefix (u ++ [s']) := by
  obtain ⟨hne, hinit, hsteps⟩ := hu
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
  refine ⟨by simp, ?_, fun k hk => ?_⟩
  · have h0 : (u ++ [s'])[0]'(by simp) = u[0]'hpos :=
      List.getElem_append_left hpos
    simpa [h0] using hinit
  · simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k + 1 < u.length
    · have hk1 : (u ++ [s'])[k]'(by simp; omega) = u[k]'(Nat.lt_of_succ_lt hlt) :=
        List.getElem_append_left (Nat.lt_of_succ_lt hlt)
      have hk2 : (u ++ [s'])[k + 1]'(by simp; omega) = u[k + 1]'hlt :=
        List.getElem_append_left hlt
      simpa [hk1, hk2] using hsteps k hlt
    · have hkeq : k + 1 = u.length := by omega
      have hklt : k < u.length := by omega
      have hlast_eq : u[k]'hklt = s := by
        have hgl : u.getLast hne = u[u.length - 1]'(Nat.sub_lt hpos Nat.one_pos) :=
          List.getLast_eq_getElem hne
        rw [List.getLast?_eq_some_getLast hne] at hlast
        have hs : u.getLast hne = s := Option.some.inj hlast
        have hidx : k = u.length - 1 := by omega
        subst hidx
        exact hgl.symm.trans hs
      have hk1 : (u ++ [s'])[k]'(by simp; omega) = u[k]'hklt :=
        List.getElem_append_left hklt
      have hk2 : (u ++ [s'])[k + 1]'(by simp; omega) = s' := by
        have hge : u.length ≤ k + 1 := by omega
        rw [List.getElem_append_right hge]
        simp [hkeq]
      simpa [hk1, hk2, hlast_eq] using hstep

/-- Every length-`(n+1)` prefix of a machine behavior is a valid finite prefix. -/
theorem validPrefix_of_machineBeh {S : Spec E I} {σ : ℕ → E × I}
    (hσ : σ ∈ S.MachineBeh) (n : ℕ) :
    S.ValidPrefix (List.ofFn (fun k : Fin (n + 1) => σ k)) := by
  refine ⟨by simp, ?_, fun k hk => ?_⟩
  · simp only [List.getElem_ofFn]; exact hσ.1
  · simp only [List.getElem_ofFn]; exact hσ.2 k

/-- A state `s` is reachable in `S` if it is the last state of some valid finite execution. -/
def Reachable (S : Spec E I) (s : E × I) : Prop :=
  ∃ u, S.ValidPrefix u ∧ u.getLast? = some s

/-- Every initial state is reachable. -/
theorem reachable_of_init {S : Spec E I} {s : E × I} (h : S.Init s) : S.Reachable s :=
  ⟨[s], (validPrefix_singleton S s).2 h, rfl⟩

/-- Reachability is closed under `Step`. -/
theorem reachable_step {S : Spec E I} {s s' : E × I}
    (hs : S.Reachable s) (hstep : S.Step s s') : S.Reachable s' := by
  obtain ⟨u, hu, hlast⟩ := hs
  exact ⟨u ++ [s'], validPrefix_append_singleton hu hlast hstep, by simp⟩

/-- Every state occurring in a machine behavior is reachable. -/
theorem reachable_of_machineBeh {S : Spec E I} {σ : ℕ → E × I}
    (hσ : σ ∈ S.MachineBeh) (n : ℕ) : S.Reachable (σ n) := by
  induction n with
  | zero => exact reachable_of_init hσ.1
  | succ n ih => exact reachable_step ih (hσ.2 n)

/-- Every state occurring in a behavior of `S` is reachable. -/
theorem reachable_of_beh {S : Spec E I} {σ : ℕ → E × I} (hσ : σ ∈ S.Beh) (n : ℕ) :
    S.Reachable (σ n) := reachable_of_machineBeh hσ.1 n

/-- An infinite behavior `σ` extends a finite list `u` if they agree on all indices of `u`. -/
def ExtendsPrefix {α : Type*} (u : List α) (σ : ℕ → α) : Prop :=
  ∀ k (hk : k < u.length), σ k = u[k]

/-- A specification `S` is machine-closed if every finite valid execution prefix extends to
a full behavior in `S.Beh` (satisfying the supplementary liveness property `S.L`). -/
def MachineClosed (S : Spec E I) : Prop :=
  ∀ u, S.ValidPrefix u → ∃ σ ∈ S.Beh, ExtendsPrefix u σ

/-- Every pure safety specification (`S.L = Set.univ`) is machine-closed: any finite prefix
extends by stuttering at its final state forever. -/
theorem machineClosed_of_univ_L {S : Spec E I} (hL : S.L = Set.univ) : S.MachineClosed := by
  intro u hu
  obtain ⟨hne, hinit, hsteps⟩ := hu
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
  let last := u.getLast hne
  let σ : ℕ → E × I := fun k => if hk : k < u.length then u[k] else last
  refine ⟨σ, ⟨⟨?_, fun k => ?_⟩, ?_⟩, fun k hk => ?_⟩
  · simpa [σ, hpos] using hinit
  · by_cases hk1 : k + 1 < u.length
    · have hk0 : k < u.length := Nat.lt_of_succ_lt hk1
      simpa [σ, hk0, hk1] using hsteps k hk1
    · by_cases hk0 : k < u.length
      · have hkeq : k = u.length - 1 := by omega
        have hlast : u[k]'hk0 = last := by
          simp only [last, List.getLast_eq_getElem hne]
          congr 1
        simp only [σ, hk0, hk1, ↓reduceDIte, hlast]
        exact S.step_refl last
      · simp only [σ, hk0, hk1, ↓reduceDIte]
        exact S.step_refl last
  · rw [hL]; trivial
  · simp [σ, hk]

/-- Finite invisible nondeterminism (`FIN`): for every external state `e`, only finitely many
internal initial states exist, and from every state `s` and next external state `e'`, only
finitely many next internal states exist. -/
structure HasFIN (S : Spec E I) : Prop where
  -- Finitely many initial internal states for each external state `e`.
  init_finite : ∀ e : E, { i : I | S.Init (e, i) }.Finite
  -- Finitely many successor internal states from `s` for each next external state `e'`.
  step_finite : ∀ (s : E × I) (e' : E), { i' : I | S.Step s (e', i') }.Finite

/-- Any specification with a finite internal state space automatically satisfies `HasFIN`. -/
theorem hasFIN_of_finite (S : Spec E I) [Finite I] : S.HasFIN where
  init_finite _ := Set.toFinite _
  step_finite _ _ := Set.toFinite _

/-- The set of valid finite internal-state sequences matching a given external trace `es`. -/
def ValidInternalExecs (S : Spec E I) (es : List E) : Set (List I) :=
  { is : List I | is.length = es.length ∧ S.ValidPrefix (es.zip is) }

/-- Under `HasFIN S`, for every non-empty finite external trace `es`, there are only finitely
many matching valid internal-state executions of `S`. -/
theorem hasFIN_validInternalExecs_finite {S : Spec E I} (hFIN : S.HasFIN)
    (es : List E) (hne : es ≠ []) : (S.ValidInternalExecs es).Finite := by
  induction es using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton es e' ih =>
      by_cases hes : es = []
      · subst hes
        have hsub : S.ValidInternalExecs [e'] ⊆
            (fun i => [i]) '' { i : I | S.Init (e', i) } := by
          rintro is ⟨hlen, hvp⟩
          cases is with
          | nil => simp at hlen
          | cons i rest =>
              cases rest with
              | nil =>
                  have hinit : S.Init (e', i) := (validPrefix_singleton S (e', i)).1 hvp
                  exact ⟨i, hinit, rfl⟩
              | cons _ _ => simp at hlen
        exact ((hFIN.init_finite e').image (fun i => [i])).subset hsub
      · have hfin_prev : (S.ValidInternalExecs es).Finite := ih hes
        let nextSet : List I → Set I := fun is =>
          match is.getLast? with
          | some i => { i' : I | S.Step (es.getLast hes, i) (e', i') }
          | none => ∅
        have hfin_union :
            (⋃ is ∈ S.ValidInternalExecs es, (fun i' => is ++ [i']) '' nextSet is).Finite := by
          refine hfin_prev.biUnion fun is _ => ?_
          apply Set.Finite.image
          unfold nextSet
          cases is.getLast? with
          | none => exact Set.finite_empty
          | some i => exact hFIN.step_finite (es.getLast hes, i) e'
        refine hfin_union.subset ?_
        rintro is' ⟨hlen', hvp'⟩
        have his'_ne : is' ≠ [] := by
          intro h0; simp [h0] at hlen'
        set is := is'.dropLast
        set i' := is'.getLast his'_ne
        have his'_eq : is ++ [i'] = is' := List.dropLast_append_getLast his'_ne
        have hlen_is : is.length = es.length := by
          have : (is ++ [i']).length = (es ++ [e']).length := by rw [his'_eq, hlen']
          simp at this
          exact this
        have his_ne : is ≠ [] := by
          intro h0; simp [h0] at hlen_is; exact hes (List.eq_nil_of_length_eq_zero hlen_is.symm)
        have hzip_eq : (es ++ [e']).zip is' = es.zip is ++ [(e', i')] := by
          rw [← his'_eq, List.zip_append (by simp [hlen_is])]
          rfl
        rw [hzip_eq] at hvp'
        obtain ⟨hne_z, hinit_z, hsteps_z⟩ := hvp'
        have hpos_es : 0 < es.length := List.length_pos_of_ne_nil hes
        have hlen_z : (es.zip is).length = es.length := by simp [hlen_is]
        have hvp_prev : S.ValidPrefix (es.zip is) := by
          have hne_prev : es.zip is ≠ [] := by
            intro h0
            have h0' : (es.zip is).length = 0 := by simp [h0]
            omega
          refine ⟨hne_prev, ?_, fun k hk => ?_⟩
          · have h0 : (es.zip is ++ [(e', i')])[0]'(by simp) =
                (es.zip is)[0]'(by simp [hlen_z]; exact hpos_es) :=
              List.getElem_append_left (by simp [hlen_z]; exact hpos_es)
            simpa [h0] using hinit_z
          · have hk1 : (es.zip is ++ [(e', i')])[k]'(by simp; omega) =
                (es.zip is)[k]'(Nat.lt_of_succ_lt hk) :=
              List.getElem_append_left (Nat.lt_of_succ_lt hk)
            have hk2 : (es.zip is ++ [(e', i')])[k + 1]'(by simp; omega) =
                (es.zip is)[k + 1]'hk :=
              List.getElem_append_left hk
            simpa [hk1, hk2] using hsteps_z k (by simp; omega)
        have his_mem : is ∈ S.ValidInternalExecs es := ⟨hlen_is, hvp_prev⟩
        refine Set.mem_biUnion his_mem ⟨i', ?_, his'_eq⟩
        have hlast_is : is.getLast? = some (is.getLast his_ne) :=
          List.getLast?_eq_some_getLast his_ne
        simp only [nextSet, hlast_is, Set.mem_ofPred_eq]
        have hk_last : (es.length - 1) + 1 < (es.zip is ++ [(e', i')]).length := by
          simp [hlen_z]; omega
        have hstep_last := hsteps_z (es.length - 1) hk_last
        have hlhs : (es.zip is ++ [(e', i')])[es.length - 1]'(Nat.lt_of_succ_lt hk_last) =
            (es.getLast hes, is.getLast his_ne) := by
          have hlt : es.length - 1 < (es.zip is).length := by simp [hlen_z]; omega
          rw [List.getElem_append_left hlt, List.getElem_zip]
          rw [List.getLast_eq_getElem hes, List.getLast_eq_getElem his_ne]
          simp [hlen_is]
        have hrhs : (es.zip is ++ [(e', i')])[es.length - 1 + 1]'hk_last = (e', i') := by
          have hge : (es.zip is).length ≤ es.length - 1 + 1 := by simp [hlen_z]; omega
          rw [List.getElem_append_right hge]
          simp [hlen_z]
        simpa [hlhs, hrhs] using hstep_last

/-- Internal continuity (Abadi & Lamport 1991, Section 2.2): if every finite prefix of `σ`
extends to a behavior in `S.Beh` and the external trace `projE σ` belongs to `S.BehE`, then
`σ` itself belongs to `S.Beh`. -/
def InternallyContinuous (S : Spec E I) : Prop :=
  ∀ σ : ℕ → E × I,
    (∀ n : ℕ, ∃ τ ∈ S.Beh, ∀ k ≤ n, τ k = σ k) →
    projE σ ∈ S.BehE →
    σ ∈ S.Beh

/-- A specification whose supplementary liveness property `S.L` depends only on the externally
visible trace `projE σ` is automatically internally continuous. -/
theorem internallyContinuous_of_externalLiveness {S : Spec E I}
    (hExt : ∀ σ τ : ℕ → E × I, projE σ = projE τ → (σ ∈ S.L ↔ τ ∈ S.L)) :
    S.InternallyContinuous := by
  intro σ hpref ⟨τ₀, hτ₀, hproj⟩
  refine ⟨⟨?_, fun n => ?_⟩, ?_⟩
  · obtain ⟨τ, hτ, h0⟩ := hpref 0
    have heq : τ 0 = σ 0 := h0 0 le_rfl
    rw [← heq]
    exact hτ.1.1
  · obtain ⟨τ, hτ, hn⟩ := hpref (n + 1)
    have h1 : τ n = σ n := hn n (Nat.le_succ n)
    have h2 : τ (n + 1) = σ (n + 1) := hn (n + 1) le_rfl
    rw [← h1, ← h2]
    exact hτ.1.2 n
  · exact (hExt τ₀ σ hproj).1 hτ₀.2

/-- Every pure safety specification (`S.L = Set.univ`) is internally continuous. -/
theorem internallyContinuous_of_univ_L {S : Spec E I} (hL : S.L = Set.univ) :
    S.InternallyContinuous :=
  internallyContinuous_of_externalLiveness fun _ _ _ => by simp [hL]

/-- A specification is stuttering-closed if both its supplementary property `S.L` and its
externally visible behavior set `S.BehE` are closed under stuttering equivalence. -/
structure StutterClosedSpec (S : Spec E I) : Prop where
  -- Supplementary liveness property `S.L` is stuttering-closed.
  live_closed : StutterClosed S.L
  -- Externally visible behavior set `S.BehE` is stuttering-closed.
  behE_closed : StutterClosed S.BehE

/-! ## Section 4: Refinement Mappings (`RefMap`) and Flagship Theorem 1 -/

/-- Lift a state-level refinement mapping `f : E × I₁ → I₂` pointwise to infinite behaviors,
preserving the externally visible state component `E`. -/
def mapBeh (f : E × I₁ → I₂) (σ : ℕ → E × I₁) : ℕ → E × I₂ :=
  fun n => ((σ n).1, f (σ n))

/-- Lifting a behavior via `mapBeh f` preserves its externally visible projection `projE`. -/
@[simp] theorem projE_mapBeh (f : E × I₁ → I₂) (σ : ℕ → E × I₁) :
    projE (mapBeh f σ) = projE σ := rfl

/-- A refinement mapping `f : E × I₁ → I₂` from `S₁` to `S₂` (Abadi & Lamport 1991,
Section 2.3) preserves initial states, simulates every step from a reachable state of `S₁`
by a step (or stuttering step) of `S₂`, and maps full behaviors of `S₁` into `S₂.L`. -/
structure RefMap (S₁ : Spec E I₁) (S₂ : Spec E I₂) (f : E × I₁ → I₂) : Prop where
  -- Initial states of `S₁` map to initial states of `S₂`.
  init_preserves : ∀ s, S₁.Init s → S₂.Init (s.1, f s)
  -- Reachable transitions of `S₁` map to transitions (or stuttering steps) of `S₂`.
  step_preserves : ∀ s s', S₁.Reachable s → S₁.Step s s' → S₂.Step (s.1, f s) (s'.1, f s')
  -- Full behaviors of `S₁` map into the supplementary liveness property `S₂.L`.
  live_preserves : ∀ σ ∈ S₁.Beh, mapBeh f σ ∈ S₂.L

/-- Construct a `RefMap` from a global step-preservation proof (independent of reachability). -/
theorem RefMap.ofGlobal {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂}
    (hInit : ∀ s, S₁.Init s → S₂.Init (s.1, f s))
    (hStep : ∀ s s', S₁.Step s s' → S₂.Step (s.1, f s) (s'.1, f s'))
    (hLive : ∀ σ ∈ S₁.Beh, mapBeh f σ ∈ S₂.L) :
    RefMap S₁ S₂ f :=
  ⟨hInit, fun s s' _ h => hStep s s' h, hLive⟩

/-- A refinement mapping maps every valid finite prefix of `S₁` to a valid finite prefix of `S₂`. -/
theorem RefMap.map_validPrefix {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂}
    (hf : RefMap S₁ S₂ f) {u : List (E × I₁)} (hu : S₁.ValidPrefix u) :
    S₂.ValidPrefix (u.map fun s => (s.1, f s)) := by
  induction u using List.reverseRecOn with
  | nil =>
      obtain ⟨hne, _, _⟩ := hu
      exact (hne rfl).elim
  | append_singleton u s' ih =>
      by_cases hu0 : u = []
      · subst hu0
        have hinit : S₁.Init s' := (validPrefix_singleton S₁ s').1 hu
        simpa [validPrefix_singleton] using hf.init_preserves s' hinit
      · obtain ⟨hne, hinit, hsteps⟩ := hu
        have hpos : 0 < u.length := List.length_pos_of_ne_nil hu0
        have hu_vp : S₁.ValidPrefix u := by
          refine ⟨hu0, ?_, fun k hk => ?_⟩
          · have h0 : (u ++ [s'])[0]'(by simp) = u[0]'hpos :=
              List.getElem_append_left hpos
            simpa [h0] using hinit
          · have hk1 : (u ++ [s'])[k]'(by simp; omega) = u[k]'(Nat.lt_of_succ_lt hk) :=
              List.getElem_append_left (Nat.lt_of_succ_lt hk)
            have hk2 : (u ++ [s'])[k + 1]'(by simp; omega) = u[k + 1]'hk :=
              List.getElem_append_left hk
            simpa [hk1, hk2] using hsteps k (by simp; omega)
        have hih := ih hu_vp
        set s := u.getLast hu0
        have hreach : S₁.Reachable s := ⟨u, hu_vp, List.getLast?_eq_some_getLast hu0⟩
        have hstep_s : S₁.Step s s' := by
          have hk : (u.length - 1) + 1 < (u ++ [s']).length := by simp; omega
          have hst := hsteps (u.length - 1) hk
          have hlhs : (u ++ [s'])[u.length - 1]'(Nat.lt_of_succ_lt hk) = s := by
            rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem hu0]
          have hrhs : (u ++ [s'])[u.length - 1 + 1]'hk = s' := by
            rw [List.getElem_append_right (by omega)]
            have : u.length - 1 + 1 - u.length = 0 := by omega
            simp [this]
          simpa [hlhs, hrhs] using hst
        have hlast_map : (u.map fun x => (x.1, f x)).getLast? = some (s.1, f s) := by
          rw [List.getLast?_map, List.getLast?_eq_some_getLast hu0]
          rfl
        simpa [List.map_append] using
          validPrefix_append_singleton hih hlast_map (hf.step_preserves s s' hreach hstep_s)

/-- A refinement mapping preserves reachability. -/
theorem RefMap.map_reachable {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂}
    (hf : RefMap S₁ S₂ f) {s : E × I₁} (hs : S₁.Reachable s) :
    S₂.Reachable (s.1, f s) := by
  obtain ⟨u, hu, hlast⟩ := hs
  refine ⟨u.map fun x => (x.1, f x), hf.map_validPrefix hu, ?_⟩
  rw [List.getLast?_map, hlast]
  rfl

/-- A refinement mapping maps every full behavior of `S₁` to a full behavior of `S₂`. -/
theorem RefMap.map_beh {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂}
    (hf : RefMap S₁ S₂ f) {σ : ℕ → E × I₁} (hσ : σ ∈ S₁.Beh) :
    mapBeh f σ ∈ S₂.Beh := by
  refine ⟨⟨hf.init_preserves (σ 0) hσ.1.1, fun n => ?_⟩, hf.live_preserves σ hσ⟩
  exact hf.step_preserves (σ n) (σ (n + 1)) (reachable_of_beh hσ n) (hσ.1.2 n)

/-- Soundness (lockstep): a refinement mapping from `S₁` to `S₂` implies `BehE S₁ ⊆ BehE S₂`. -/
theorem RefMap.sound_lockstep {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂}
    (hf : RefMap S₁ S₂ f) : ImplementsLockstep S₁ S₂ := by
  rintro β ⟨σ, hσ, rfl⟩
  exact ⟨mapBeh f σ, hf.map_beh hσ, rfl⟩

/-- Soundness (stuttering-closed): a refinement mapping implies `Implements S₁ S₂`. -/
theorem RefMap.sound {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂}
    (hf : RefMap S₁ S₂ f) : Implements S₁ S₂ :=
  implements_of_lockstep hf.sound_lockstep

/-- The identity projection `Prod.snd` is a refinement mapping from any `S` to itself. -/
theorem RefMap.id (S : Spec E I) : RefMap S S Prod.snd where
  init_preserves _ h := h
  step_preserves _ _ _ h := h
  live_preserves _ h := h.2

/-- Composition of two refinement mappings is a refinement mapping. -/
theorem RefMap.comp {S₁ : Spec E I₁} {S₂ : Spec E I₂} {S₃ : Spec E I₃}
    {f : E × I₁ → I₂} {g : E × I₂ → I₃}
    (hf : RefMap S₁ S₂ f) (hg : RefMap S₂ S₃ g) :
    RefMap S₁ S₃ (fun s => g (s.1, f s)) where
  init_preserves s hs := hg.init_preserves (s.1, f s) (hf.init_preserves s hs)
  step_preserves s s' hreach hstep :=
    hg.step_preserves (s.1, f s) (s'.1, f s') (hf.map_reachable hreach)
      (hf.step_preserves s s' hreach hstep)
  live_preserves σ hσ := hg.live_preserves (mapBeh f σ) (hf.map_beh hσ)

/-- **Flagship Theorem 1 (Soundness & Composability of Refinement Mappings —
Abadi & Lamport 1991, Proposition 1):**
Every refinement mapping `RefMap S₁ S₂ f` unconditionally implies both lockstep trace inclusion
(`BehE S₁ ⊆ BehE S₂`) and stuttering-closed trace inclusion (`Implements S₁ S₂`); the identity
projection is always a refinement mapping; and refinement mappings compose transitively. -/
theorem al91_refMap_sound_and_composable :
    (∀ {E I₁ I₂ : Type} {S₁ : Spec E I₁} {S₂ : Spec E I₂} {f : E × I₁ → I₂},
      RefMap S₁ S₂ f → ImplementsLockstep S₁ S₂ ∧ Implements S₁ S₂) ∧
    (∀ {E I : Type} (S : Spec E I), RefMap S S Prod.snd) ∧
    (∀ {E I₁ I₂ I₃ : Type} {S₁ : Spec E I₁} {S₂ : Spec E I₂} {S₃ : Spec E I₃}
      {f : E × I₁ → I₂} {g : E × I₂ → I₃},
      RefMap S₁ S₂ f → RefMap S₂ S₃ g → RefMap S₁ S₃ (fun s => g (s.1, f s))) :=
  ⟨fun hf => ⟨hf.sound_lockstep, hf.sound⟩, RefMap.id, fun hf hg => hf.comp hg⟩

end Spec

end PNP.AL91StateMachineSpecCore

