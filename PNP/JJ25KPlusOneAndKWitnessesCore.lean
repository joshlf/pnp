/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic
import PNP.JJ25MultipleConcatUpperBoundCore

/-!
# Multiple Concatenation Witnesses: `(k + 1)`-Letter and Binary `k = 2` Alphabets

This module formalizes Sections 4.1–4.3 of Jozef Jirásek and Galina Jirásková,
*"State Complexity of Multiple Concatenation"* (`https://arxiv.org/abs/2511.03814v2`,
extending DCFS 2020 `https://doi.org/10.1007/978-3-030-62536-8_7`), proving tightness of the
general upper bound `#τₖ` from `PNP.JJ25MultipleConcatUpperBoundCore` for `(k + 1)`-letter
alphabets and for binary `k = 2`:

1. **Universal Shift/Copy Block (`Lemma 13`):** Word construction `shiftCopyWord` inside
   `concatSubsetDFA` setting component `i` (`1 ≤ i < k`) from `{0}` to any nonempty subset
   `S ⊆ Fin nᵢ` while preserving all other valid components `j ≠ i` (avoiding `fᵢ` when `fᵢ ∉ S`).
2. **`(k + 1)`-Letter Witnesses (`Theorem 14`):** Tight witnesses reaching `#τₖ` for
   `n₁, ..., nₖ ≥ 3`.
3. **`(k + 1)`-Letter Witnesses with Two-State DFAs (`Theorem 15`):** Tight witnesses reaching
   `#τₖ` for arbitrary `n₁, ..., nₖ ≥ 2` via parity-indexed `I/J` contractions.
4. **Binary `k = 2` Witnesses (`Example 16`):** Binary tight witnesses for `k = 2` across all
   size regimes `n₁, n₂ ≥ 1`.

Section 4.4 (`k`-letter witnesses, ternary `k = 3` optimality, and binary/ternary two-state
lower bounds) is formalized in `PNP.JJ25TernaryOptimalityAndBinaryLBTheorem`.
-/

namespace PNP.JJ25KPlusOneAndKWitnessesCore

open PNP.MF71AutomataSuccinctnessCore
open PNP.RS59FiniteAutomataCore
open PNP.JJ25MultipleConcatUpperBoundCore

/-! ## Section 1: Abstract Shift/Copy Word and `Lemma 13` -/

/-- Step function advancing states in `Fin n` by `+1` below `n - 1` and clamping/wrapping cleanly:
for `0`-indexed `q : Fin n`, if `q.val + 1 < n` returns `⟨q.val + 1, _⟩`, else `f`. -/
def finStepClamp (n : ℕ) (hn : 0 < n) (q : Fin n) : Fin n :=
  if h : q.val + 1 < n then ⟨q.val + 1, h⟩ else ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

/-- Cyclic shift on `Fin n` sending `q` to `⟨(q.val + 1) % n, _⟩`. -/
def finCycleStep (n : ℕ) (hn : 0 < n) (q : Fin n) : Fin n :=
  ⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Iteration of `finCycleStep n hn` advances `q` by `t` steps modulo `n`. -/
theorem iterate_finCycleStep {n : ℕ} (hn : 0 < n) (q : Fin n) (t : ℕ) :
    ((finCycleStep n hn)^[t] q).val = (q.val + t) % n := by
  induction t generalizing q with
  | zero => simp [Nat.mod_eq_of_lt q.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [finCycleStep]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl n), ← Nat.add_mod, Nat.add_assoc,
      Nat.add_comm 1 t]

/-- When `q.val + t < n`, any step function `step` agreeing with `q ↦ q.val + 1` on `r.val + 1 < n`
iterates `t` times from `q` to `⟨q.val + t, _⟩`. -/
theorem iterate_step_add {n : ℕ} (step : Fin n → Fin n)
    (hstep : ∀ r : Fin n, ∀ h : r.val + 1 < n, step r = ⟨r.val + 1, h⟩)
    (q : Fin n) (t : ℕ) (ht : q.val + t < n) :
    (step^[t] q) = ⟨q.val + t, ht⟩ := by
  induction t generalizing q with
  | zero => ext; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hq1 : q.val + 1 < n := by omega
    rw [hstep q hq1]
    have hq2 : (⟨q.val + 1, hq1⟩ : Fin n).val + t < n := by dsimp; omega
    have hrec := ih ⟨q.val + 1, hq1⟩ hq2
    have hv : ((step^[t] ⟨q.val + 1, hq1⟩) : Fin n).val = (⟨q.val + (t + 1), ht⟩ : Fin n).val := by
      calc ((step^[t] ⟨q.val + 1, hq1⟩) : Fin n).val
        _ = (⟨q.val + 1, hq1⟩ : Fin n).val + t := congrArg Fin.val hrec
        _ = q.val + (t + 1) := by dsimp; omega
    exact Fin.ext hv

/-- Preimage of a subset `S ⊆ Fin n` under `+ (m : ℕ)` for construction of `Lemma 13`:
extracts elements `r ∈ S` with `m < r.val` as `⟨r.val - m, _⟩`. -/
def shiftBackFinset {n : ℕ} (m : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  (S.filter (fun r : Fin n => m < r.val)).image (fun r => ⟨r.val - m, by omega⟩)

/-- If `S` is nonempty and `m` is its minimum element, `shiftBackFinset m.val S` has strictly
smaller cardinality than `S` (or equals `S.erase m` mapped), with `0 ∉ shiftBackFinset m.val S`. -/
theorem shiftBackFinset_props {n : ℕ} {S : Finset (Fin n)} (hne : S.Nonempty) :
    let m := S.min' hne
    (shiftBackFinset m.val S).card = S.card - 1 ∧
    (⟨0, Fin.pos m⟩ : Fin n) ∉ shiftBackFinset m.val S ∧
    (∀ q ∈ shiftBackFinset m.val S, q.val + m.val < n ∧
      (∀ t ≤ m.val, q.val + t ≤ n - 1 ∧
        ((⟨n - 1, Nat.sub_lt (Fin.pos m) Nat.zero_lt_one⟩ : Fin n) ∉ S →
          q.val + t < n - 1))) ∧
    ((S \ {m}).Nonempty → (shiftBackFinset m.val S).Nonempty) := by
  intro m
  have hm_mem : m ∈ S := Finset.min'_mem S hne
  have hm_le : ∀ r ∈ S, m ≤ r := fun r hr => Finset.min'_le S r hr
  have hfilter : S.filter (fun r : Fin n => m.val < r.val) = S.erase m := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hlt⟩
      exact ⟨fun hEq => by subst hEq; exact lt_irrefl _ hlt, hr⟩
    · rintro ⟨hne', hr⟩
      have hle := hm_le r hr
      exact ⟨hr, lt_of_le_of_ne hle (Ne.symm (Fin.val_ne_of_ne hne'))⟩
  have hinj : Set.InjOn (fun r : Fin n => (⟨r.val - m.val, by omega⟩ : Fin n))
      (S.filter (fun r : Fin n => m.val < r.val)) := by
    intro r₁ hr₁ r₂ hr₂ hEq
    have h1 := (Finset.mem_filter.mp hr₁).2
    have h2 := (Finset.mem_filter.mp hr₂).2
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    exact Fin.ext (by omega)
  have hcard : (shiftBackFinset m.val S).card = S.card - 1 := by
    unfold shiftBackFinset
    rw [Finset.card_image_of_injOn hinj, hfilter, Finset.card_erase_of_mem hm_mem]
  refine ⟨hcard, ?_, ?_, ?_⟩
  · intro h0
    unfold shiftBackFinset at h0
    rw [Finset.mem_image] at h0
    obtain ⟨r, hr, hEq⟩ := h0
    have hlt := (Finset.mem_filter.mp hr).2
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    omega
  · intro q hq
    unfold shiftBackFinset at hq
    rw [Finset.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    have hlt : m.val < r.val := (Finset.mem_filter.mp hr).2
    have hrmem : r ∈ S := (Finset.mem_filter.mp hr).1
    have hlt' : (S.min' hne).val < r.val := hlt
    have hqval : (⟨r.val - m.val, by omega⟩ : Fin n).val = r.val - (S.min' hne).val := rfl
    refine ⟨by rw [hqval]; omega, fun t ht => ⟨by rw [hqval]; omega, fun hnf => ?_⟩⟩
    have hrne : r.val ≠ n - 1 := by
      intro h
      apply hnf
      have heq : (⟨n - 1, Nat.sub_lt (Fin.pos m) Nat.zero_lt_one⟩ : Fin n) = r := Fin.ext h.symm
      rw [heq]
      exact hrmem
    rw [hqval]
    omega
  · intro hdiff
    obtain ⟨r, hr⟩ := hdiff
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
    have hlt : m.val < r.val := lt_of_le_of_ne (hm_le r hr.1) (Ne.symm (Fin.val_ne_of_ne hr.2))
    refine ⟨⟨r.val - m.val, by omega⟩, ?_⟩
    unfold shiftBackFinset
    rw [Finset.mem_image]
    exact ⟨r, Finset.mem_filter.mpr ⟨hr.1, hlt⟩, rfl⟩

/-- `finStepClamp` agrees with `fun q => q.val + 1` below `n - 1`, so iterating `t` times with
`q.val + t < n` yields `⟨q.val + t, _⟩`. -/
theorem iterate_finStepClamp {n : ℕ} (hn : 0 < n) (q : Fin n) (t : ℕ) (ht : q.val + t < n) :
    (finStepClamp n hn)^[t] q = ⟨q.val + t, ht⟩ :=
  iterate_step_add (finStepClamp n hn) (fun r hr => by simp [finStepClamp, hr]) q t ht

/-- `concatSubsetDFA.evalFrom` preserves `IsValidTuple` over arbitrary words. -/
theorem concatSubsetDFA_evalFrom_valid {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (w : List α) (S : ConcatTuple Q) (hS : IsValidTuple hk A S) :
    IsValidTuple hk A ((concatSubsetDFA hk A).evalFrom S w) := by
  induction w generalizing S with
  | nil => exact hS
  | cons a w ih => exact ih _ (concatStepTuple_valid hk A hS a)

/-- Iterating `(concatSubsetDFA hk A).evalFrom` on `List.replicate t w` equals iterating single
`evalFrom · w`. -/
theorem concatSubsetDFA_evalFrom_replicate {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (S : ConcatTuple Q) (w : List α) (t : ℕ) :
    (concatSubsetDFA hk A).evalFrom S (List.replicate t w).flatten =
      (fun T => (concatSubsetDFA hk A).evalFrom T w)^[t] S := by
  induction t generalizing S with
  | zero => simp [RS59DFA.evalFrom_nil]
  | succ t ih =>
    simp only [List.replicate_succ, List.flatten_cons, RS59DFA.evalFrom_append,
      Function.iterate_succ_apply]
    exact ih ((concatSubsetDFA hk A).evalFrom S w)

/-- **Abstract `Lemma 13` Word Constructor:** Builds a word from abstract `resetWord` (which inserts
`0` into component `i` while fixing all other components) and `shiftWord` (which advances `Fin n`
states by `+1` below `n - 1` while fixing all other components). -/
def abstractShiftCopyWord {α : Type} {n : ℕ} (resetWord shiftWord : List α)
    (S : Finset (Fin n)) (fuel : ℕ) : List α :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if hne : S.Nonempty then
      let m := S.min' hne
      let S' := shiftBackFinset m.val S
      if _h2 : S'.Nonempty then
        abstractShiftCopyWord resetWord shiftWord S' fuel' ++
          resetWord ++ (List.replicate m.val shiftWord).flatten
      else
        (List.replicate m.val shiftWord).flatten
    else
      []

private theorem evalFrom_replicate_shiftWord {k : ℕ} (hk : 0 < k) {n : Fin k → ℕ} {α : Type}
    (A : (j : Fin k) → RS59DFA (Fin (n j)) α)
    {i : Fin k} (hn : 2 ≤ n i) (P : ConcatTuple (fun j => Fin (n j)) → Prop)
    (hP_ext : ∀ T₁ T₂, (∀ j, j ≠ i → T₁ j = T₂ j) → P T₁ → P T₂)
    (shiftWord : List α)
    (hshift : ∀ (T : ConcatTuple (fun j => Fin (n j))) (S₀ : Finset (Fin (n i))),
      IsValidTuple hk A T → P T →
      T i = S₀ →
      (∀ q ∈ S₀, q.val + 1 < n i) →
      ((∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T ⟨i.val + 1, hi⟩) ∨
        (∀ q ∈ S₀, q.val + 1 < n i - 1)) →
      (concatSubsetDFA hk A).evalFrom T shiftWord i =
        S₀.image (finStepClamp (n i) (by omega)) ∧
      (∀ j : Fin k, j ≠ i → (concatSubsetDFA hk A).evalFrom T shiftWord j = T j))
    (t : ℕ) (T : ConcatTuple (fun j => Fin (n j))) (S₀ : Finset (Fin (n i)))
    (hTvalid : IsValidTuple hk A T) (hTP : P T) (hTi : T i = S₀)
    (hbound : ∀ q ∈ S₀, q.val + t < n i)
    (hsafe : (∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T ⟨i.val + 1, hi⟩) ∨
      (∀ q ∈ S₀, q.val + t < n i - 1)) :
    (concatSubsetDFA hk A).evalFrom T (List.replicate t shiftWord).flatten i =
      S₀.image ((finStepClamp (n i) (by omega))^[t]) ∧
    (∀ j : Fin k, j ≠ i →
      (concatSubsetDFA hk A).evalFrom T (List.replicate t shiftWord).flatten j = T j) := by
  induction t generalizing T S₀ with
  | zero =>
    rw [List.replicate_zero, List.flatten_nil, RS59DFA.evalFrom_nil, Function.iterate_zero]
    exact ⟨by simp [hTi], fun _ _ => rfl⟩
  | succ t ih =>
    simp only [List.replicate_succ, List.flatten_cons, RS59DFA.evalFrom_append]
    have hb1 : ∀ q ∈ S₀, q.val + 1 < n i := fun q hq => by
      have := hbound q hq; omega
    have hsafe1 : (∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T ⟨i.val + 1, hi⟩) ∨
        (∀ q ∈ S₀, q.val + 1 < n i - 1) := by
      rcases hsafe with hl | hr
      · exact Or.inl hl
      · exact Or.inr fun q hq => by have := hr q hq; omega
    obtain ⟨h1i, h1o⟩ := hshift T S₀ hTvalid hTP hTi hb1 hsafe1
    set T₁ := (concatSubsetDFA hk A).evalFrom T shiftWord
    have hT₁valid : IsValidTuple hk A T₁ := concatSubsetDFA_evalFrom_valid hk A shiftWord T hTvalid
    have hT₁P : P T₁ := hP_ext T T₁ (fun j hj => (h1o j hj).symm) hTP
    have hbnext : ∀ q' ∈ S₀.image (finStepClamp (n i) (by omega)), q'.val + t < n i := by
      intro q' hq'
      rw [Finset.mem_image] at hq'
      obtain ⟨q, hq, rfl⟩ := hq'
      have hq1 : q.val + 1 < n i := hb1 q hq
      have hqt : q.val + (t + 1) < n i := hbound q hq
      simp only [finStepClamp, hq1, ↓reduceDIte]
      omega
    have hsafenext :
        (∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T₁ ⟨i.val + 1, hi⟩) ∨
          (∀ q' ∈ S₀.image (finStepClamp (n i) (by omega)), q'.val + t < n i - 1) := by
      rcases hsafe with hl | hr
      · left; intro hi
        have hne : (⟨i.val + 1, hi⟩ : Fin k) ≠ i := fun hEq => by
          have := congrArg Fin.val hEq; dsimp at this; omega
        rw [h1o _ hne]; exact hl hi
      · right; intro q' hq'
        rw [Finset.mem_image] at hq'
        obtain ⟨q, hq, rfl⟩ := hq'
        have hq1 : q.val + 1 < n i := hb1 q hq
        have hqt : q.val + (t + 1) < n i - 1 := hr q hq
        simp only [finStepClamp, hq1, ↓reduceDIte]
        omega
    obtain ⟨h2i, h2o⟩ := ih T₁ (S₀.image (finStepClamp (n i) (by omega))) hT₁valid hT₁P h1i
      hbnext hsafenext
    refine ⟨?_, fun j hj => (h2o j hj).trans (h1o j hj)⟩
    rw [h2i, Finset.image_image]
    rfl

/-- Exact specification of `(concatSubsetDFA hk A).evalFrom T w` under `abstractShiftCopyWord`:
starting from any valid `T` with `T i = {0}` (and `s_{i+1} ∈ T (i + 1)` whenever `i + 1 < k`
and `⟨n i - 1, _⟩ ∈ S`), reading `abstractShiftCopyWord resetWord shiftWord S fuel` (with
`S.Nonempty` and `S.card ≤ fuel`) sets component `i` to `S` and leaves every other component
`j ≠ i` equal to `T j`. -/
theorem lemma13_abstract {k : ℕ} (hk : 0 < k) {n : Fin k → ℕ} {α : Type}
    (A : (j : Fin k) → RS59DFA (Fin (n j)) α)
    {i : Fin k} (hn : 2 ≤ n i)
    (hstart : (A i).start = (⟨0, by omega⟩ : Fin (n i)))
    (P : ConcatTuple (fun j => Fin (n j)) → Prop)
    (hP_ext : ∀ T₁ T₂, (∀ j, j ≠ i → T₁ j = T₂ j) → P T₁ → P T₂)
    (resetWord shiftWord : List α)
    (hreset : ∀ (T : ConcatTuple (fun j => Fin (n j))),
      IsValidTuple hk A T → P T →
      ((∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T ⟨i.val + 1, hi⟩) ∨
        (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) ∉ T i) →
      (concatSubsetDFA hk A).evalFrom T resetWord i = insert (A i).start (T i) ∧
      (∀ j : Fin k, j ≠ i → (concatSubsetDFA hk A).evalFrom T resetWord j = T j))
    (hshift : ∀ (T : ConcatTuple (fun j => Fin (n j))) (S₀ : Finset (Fin (n i))),
      IsValidTuple hk A T → P T →
      T i = S₀ →
      (∀ q ∈ S₀, q.val + 1 < n i) →
      ((∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T ⟨i.val + 1, hi⟩) ∨
        (∀ q ∈ S₀, q.val + 1 < n i - 1)) →
      (concatSubsetDFA hk A).evalFrom T shiftWord i =
        S₀.image (finStepClamp (n i) (by omega)) ∧
      (∀ j : Fin k, j ≠ i → (concatSubsetDFA hk A).evalFrom T shiftWord j = T j))
    (fuel : ℕ) (S : Finset (Fin (n i))) (hS : S.Nonempty) (hfuel : S.card ≤ fuel)
    (T : ConcatTuple (fun j => Fin (n j))) (hTvalid : IsValidTuple hk A T) (hTP : P T)
    (hTi : T i = ({⟨0, by omega⟩} : Finset (Fin (n i))))
    (hTnext : (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) ∈ S →
      ∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T ⟨i.val + 1, hi⟩) :
    (concatSubsetDFA hk A).evalFrom T (abstractShiftCopyWord resetWord shiftWord S fuel) i = S ∧
    (∀ j : Fin k, j ≠ i →
      (concatSubsetDFA hk A).evalFrom T (abstractShiftCopyWord resetWord shiftWord S fuel) j =
        T j) := by
  induction fuel generalizing S T with
  | zero => exfalso; exact absurd hfuel (Nat.not_le_of_gt hS.card_pos)
  | succ fuel' ih =>
    unfold abstractShiftCopyWord; simp only [hS, ↓reduceDIte]
    set m := S.min' hS; set S' := shiftBackFinset m.val S
    have hprops := shiftBackFinset_props hS; dsimp only at hprops
    obtain ⟨hcard', h0nS', hqbound, hsdiff⟩ := hprops
    by_cases h2 : S'.Nonempty
    · simp only [h2, ↓reduceDIte]
      have hfuel' : S'.card ≤ fuel' := by rw [hcard']; have hpos : 0 < S.card := hS.card_pos; omega
      have hTnext' : (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) ∈ S' →
          ∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T ⟨i.val + 1, hi⟩ := by
        intro hmem hi; unfold S' shiftBackFinset at hmem; rw [Finset.mem_image] at hmem
        obtain ⟨r, hr, hrEq⟩ := hmem
        have hr_lt := (Finset.mem_filter.mp hr).2; have hr_mem := (Finset.mem_filter.mp hr).1
        have hv := congrArg Fin.val hrEq; dsimp only at hv; have hrval : r.val = n i - 1 := by omega
        have heq : (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) = r := Fin.ext hrval.symm
        exact hTnext (by rw [heq]; exact hr_mem) hi
      obtain ⟨h1i, h1o⟩ := ih S' h2 hfuel' T hTvalid hTP hTi hTnext'
      rw [RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
      set T₁ := (concatSubsetDFA hk A).evalFrom T (abstractShiftCopyWord resetWord shiftWord S' fuel')
      have hT₁valid : IsValidTuple hk A T₁ := concatSubsetDFA_evalFrom_valid hk A _ T hTvalid
      have hT₁P : P T₁ := hP_ext T T₁ (fun j hj => (h1o j hj).symm) hTP
      have hreset_pre : (∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T₁ ⟨i.val + 1, hi⟩) ∨
            (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) ∉ T₁ i := by
        by_cases hmem : (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) ∈ S'
        · left; intro hi
          have hne : (⟨i.val + 1, hi⟩ : Fin k) ≠ i := fun hEq => by
            have := congrArg Fin.val hEq; dsimp at this; omega
          rw [h1o _ hne]; exact hTnext' hmem hi
        · right; rw [h1i]; exact hmem
      obtain ⟨h2i, h2o⟩ := hreset T₁ hT₁valid hT₁P hreset_pre
      set T₂ := (concatSubsetDFA hk A).evalFrom T₁ resetWord
      have hT₂valid : IsValidTuple hk A T₂ := concatSubsetDFA_evalFrom_valid hk A _ T₁ hT₁valid
      have hT₂P : P T₂ := hP_ext T₁ T₂ (fun j hj => (h2o j hj).symm) hT₁P
      have hT₂i : T₂ i = insert (⟨0, by omega⟩ : Fin (n i)) S' := by rw [h2i, h1i, hstart]
      have hb_ins : ∀ q ∈ insert (⟨0, by omega⟩ : Fin (n i)) S', q.val + m.val < n i := fun q hq =>
        (Finset.mem_insert.mp hq).elim (fun h => by subst h; simp [m.isLt]) (fun h => (hqbound q h).1)
      have hsafe_ins : (∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T₂ ⟨i.val + 1, hi⟩) ∨
            (∀ q ∈ insert (⟨0, by omega⟩ : Fin (n i)) S', q.val + m.val < n i - 1) := by
        by_cases hf : (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) ∈ S
        · left; intro hi
          have hne : (⟨i.val + 1, hi⟩ : Fin k) ≠ i := fun hEq => by
            have := congrArg Fin.val hEq; dsimp at this; omega
          rw [h2o _ hne, h1o _ hne]; exact hTnext hf hi
        · right; intro q hq; rw [Finset.mem_insert] at hq; rcases hq with rfl | hqS'
          · have hmS : m ∈ S := Finset.min'_mem S hS
            have hmne : m.val ≠ n i - 1 := fun heq => hf (by
              rw [(Fin.ext heq.symm : (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) = m)]
              exact hmS)
            simp only [zero_add]; have := m.isLt; omega
          · exact ((hqbound q hqS').2 m.val (le_refl _)).2 hf
      obtain ⟨h3i, h3o⟩ := evalFrom_replicate_shiftWord hk A hn P hP_ext shiftWord hshift m.val T₂
          (insert ⟨0, by omega⟩ S') hT₂valid hT₂P hT₂i hb_ins hsafe_ins
      refine ⟨?_, fun j hj => (h3o j hj).trans ((h2o j hj).trans (h1o j hj))⟩
      rw [h3i]; ext r; rw [Finset.mem_image]; constructor
      · rintro ⟨q, hq, rfl⟩; have hqm : q.val + m.val < n i := hb_ins q hq
        rw [iterate_finStepClamp (by omega) q m.val hqm]; rw [Finset.mem_insert] at hq
        rcases hq with rfl | hqS'
        · rw [(Fin.ext (by simp) : (⟨(⟨0, by omega⟩ : Fin (n i)).val + m.val, hqm⟩ : Fin (n i)) = m)]
          exact Finset.min'_mem S hS
        · unfold S' shiftBackFinset at hqS'; rw [Finset.mem_image] at hqS'
          obtain ⟨r₀, hr₀, rfl⟩ := hqS'
          have hr₀m : m.val < r₀.val := (Finset.mem_filter.mp hr₀).2
          have hr₀S : r₀ ∈ S := (Finset.mem_filter.mp hr₀).1
          rw [(Fin.ext (by dsimp only; omega) :
            (⟨(⟨r₀.val - m.val, _⟩ : Fin (n i)).val + m.val, hqm⟩ : Fin (n i)) = r₀)]; exact hr₀S
      · intro hr; have hle : m ≤ r := Finset.min'_le S r hr; by_cases hrm : r = m
        · refine ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _, ?_⟩
          have h0m : (⟨0, by omega⟩ : Fin (n i)).val + m.val < n i := by simp [m.isLt]
          rw [iterate_finStepClamp (by omega) ⟨0, by omega⟩ m.val h0m]; subst hrm; ext; simp
        · have hlt : m.val < r.val := lt_of_le_of_ne hle (Ne.symm (Fin.val_ne_of_ne hrm))
          have hqmem : (⟨r.val - m.val, by omega⟩ : Fin (n i)) ∈ S' := by
            unfold S' shiftBackFinset; rw [Finset.mem_image]; exact ⟨r, Finset.mem_filter.mpr ⟨hr, hlt⟩, rfl⟩
          refine ⟨⟨r.val - m.val, by omega⟩, Finset.mem_insert_of_mem hqmem, ?_⟩
          have hqm : (⟨r.val - m.val, by omega⟩ : Fin (n i)).val + m.val < n i := by dsimp only; omega
          rw [iterate_finStepClamp (by omega) ⟨r.val - m.val, by omega⟩ m.val hqm]; ext; dsimp only; omega
    · simp only [h2, ↓reduceDIte]
      have hsdiff_empty : ¬ (S \ {m}).Nonempty := fun hne' => h2 (hsdiff hne')
      have hSequiv : S = {m} := by
        ext r; rw [Finset.mem_singleton]; constructor
        · intro hr; by_contra hne'
          exact hsdiff_empty ⟨r, Finset.mem_sdiff.mpr ⟨hr, fun hmem => hne' (Finset.mem_singleton.mp hmem)⟩⟩
        · rintro rfl; exact Finset.min'_mem S hS
      have hbm : ∀ q ∈ ({⟨0, by omega⟩} : Finset (Fin (n i))), q.val + m.val < n i := by
        intro q hq; rw [Finset.mem_singleton] at hq; subst hq; simp [m.isLt]
      have hsafe_m : (∀ (hi : i.val + 1 < k), (A ⟨i.val + 1, hi⟩).start ∈ T ⟨i.val + 1, hi⟩) ∨
            (∀ q ∈ ({⟨0, by omega⟩} : Finset (Fin (n i))), q.val + m.val < n i - 1) := by
        by_cases hf : (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) ∈ S
        · exact Or.inl (hTnext hf)
        · right; intro q hq; rw [Finset.mem_singleton] at hq; subst hq; have hmS : m ∈ S := Finset.min'_mem S hS
          have hmne : m.val ≠ n i - 1 := fun heq => hf (by
            rw [(Fin.ext heq.symm : (⟨n i - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (n i)) = m)]
            exact hmS)
          simp only [zero_add]; have := m.isLt; omega
      obtain ⟨h3i, h3o⟩ := evalFrom_replicate_shiftWord hk A hn P hP_ext shiftWord hshift m.val T {⟨0, by omega⟩}
          hTvalid hTP hTi hbm hsafe_m
      refine ⟨?_, h3o⟩
      rw [h3i]
      trans ({m} : Finset (Fin (n i)))
      · ext r
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨q, rfl, rfl⟩
          rw [iterate_finStepClamp (by omega) ⟨0, by omega⟩ m.val (by simp [m.isLt])]
          ext; simp
        · rintro rfl
          refine ⟨⟨0, by omega⟩, rfl, ?_⟩
          rw [iterate_finStepClamp (by omega) ⟨0, by omega⟩ m.val (by simp [m.isLt])]
          ext; simp
      · exact hSequiv.symm

/-- Helper: single-step evaluation on `concatSubsetDFA` gives componentwise `epsPropagate`. -/
theorem concatSubsetDFA_step_apply {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (T : ConcatTuple Q) (a : α) :
    (concatSubsetDFA hk A).step T a =
      epsPropagate A (fun i => (T i).image (fun q => (A i).step q a)) := rfl

/-- Helper: characterizing `(epsPropagate A U) i` cleanly via component `0` and `i.pred` accept. -/
theorem epsPropagate_apply_zero {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) (U : ConcatTuple Q) :
    epsPropagate A U ⟨0, hk⟩ = U ⟨0, hk⟩ := rfl

/-- Helper: characterizing `epsPropagate A U ⟨m + 1, hm⟩` without exposing `epsPropagateAux`. -/
theorem epsPropagate_apply_succ {k : ℕ} {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (U : ConcatTuple Q) {m : ℕ} (hm : m + 1 < k) :
    epsPropagate A U ⟨m + 1, hm⟩ =
      if ∃ q ∈ epsPropagate A U ⟨m, Nat.lt_of_succ_lt hm⟩,
          (A ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true then
        insert (A ⟨m + 1, hm⟩).start (U ⟨m + 1, hm⟩)
      else
        U ⟨m + 1, hm⟩ := rfl

/-- Helper: characterizing a one-step transition of `concatSubsetDFA` at component `⟨m + 1, hm⟩`. -/
theorem concatStepTuple_succ_apply {k : ℕ} {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (T : ConcatTuple Q) (a : α) {m : ℕ} (hm : m + 1 < k) :
    concatStepTuple A T a ⟨m + 1, hm⟩ =
      if ∃ q ∈ concatStepTuple A T a ⟨m, Nat.lt_of_succ_lt hm⟩,
          (A ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true then
        insert (A ⟨m + 1, hm⟩).start ((T ⟨m + 1, hm⟩).image (fun q => (A ⟨m + 1, hm⟩).step q a))
      else
        (T ⟨m + 1, hm⟩).image (fun q => (A ⟨m + 1, hm⟩).step q a) := rfl

/-- Helper: direct membership equivalence for `IsCoreachableSingleton (simpleConcatNFA hk A) x`:
if `z` accepts in `simpleConcatNFA hk A` starting from `p` iff `p = x`, then `{x}` is co-reachable. -/
theorem isCoreachableSingleton_of_reverse {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (x : Q) (z : List α)
    (hz : ∀ p : Q, (∃ f : Q, N.accept f = true ∧ N.reaches p z f) ↔ p = x) :
    IsCoreachableSingleton N x := by
  refine ⟨z.reverse, ?_⟩
  ext p
  rw [Finset.mem_singleton]
  unfold RS59DFA.eval
  rw [RS59NFA.subsetDFA_evalFrom_mem]
  have hz' := hz p
  constructor
  · rintro ⟨f, hf, hreach⟩
    change f ∈ Finset.univ.filter (fun q => N.accept q = true) at hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hreach' : N.reaches p z f := by
      have hr := (reverseGenNFA_reaches N f z.reverse p).mp hreach
      simpa [List.reverse_reverse] using hr
    exact hz'.mp ⟨f, hf, hreach'⟩
  · rintro rfl
    obtain ⟨f, hf, hreach⟩ := hz'.mpr rfl
    refine ⟨f, ?_, (reverseGenNFA_reaches N f z.reverse p).mpr
      (by simpa [List.reverse_reverse] using hreach)⟩
    change f ∈ Finset.univ.filter (fun q => N.accept q = true)
    simp [hf]

/-- Helper: one-step backward characterization in `reverseGenNFA N`:
stepping `R` on `a` yields `{p | ∃ y ∈ R, N.step p a y = true}`. -/
theorem reverseGenNFA_step_image {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (R : Finset Q) (a : α) :
    (RS59NFA.subsetDFA (reverseGenNFA N)).step R a =
      Finset.univ.filter (fun p => ∃ y ∈ R, N.step p a y = true) := rfl

/-- Initial subset of `RS59NFA.subsetDFA (reverseGenNFA (simpleConcatNFA hk A))` when the final
DFA accepts uniquely at `fLast`. -/
theorem reverseGenNFA_simpleConcat_start_singleton {k : ℕ} (hk : 0 < k) {Q : Fin k → Type}
    {α : Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin k) → RS59DFA (Q i) α) (fLast : Q ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
    (hacc : ∀ q, (A ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).accept q = decide (q = fLast)) :
    (RS59NFA.subsetDFA (reverseGenNFA (simpleConcatNFA hk A))).start =
      {⟨⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, fLast⟩} := by
  ext x
  rw [Finset.mem_singleton]
  change x ∈ Finset.univ.filter (fun y => (simpleConcatNFA hk A).accept y = true) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, simpleConcatNFA, decide_eq_true_eq]
  rcases x with ⟨xi, xq⟩
  constructor
  · rintro ⟨hxi, hxa⟩
    have hxi' : xi = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext hxi
    subst hxi'
    rw [hacc, decide_eq_true_eq] at hxa
    subst hxa
    rfl
  · intro hx
    cases hx
    refine ⟨rfl, ?_⟩
    rw [hacc]
    simp

/-- Helper: in `concatSubsetDFA hk A`, when component `0` has `Finset.card = 1` initially and `A 0`
maps that single state deterministically, advancing by `t` copies of `a` moves `{q}` to
`{(A 0).evalFrom q (List.replicate t a)}`. -/
theorem concatSubsetDFA_evalFrom_head_singleton {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (T : ConcatTuple Q) (q₀ : Q ⟨0, hk⟩) (hq₀ : T ⟨0, hk⟩ = {q₀}) (a : α) :
    (concatSubsetDFA hk A).step T a ⟨0, hk⟩ = {(A ⟨0, hk⟩).step q₀ a} := by
  rw [concatSubsetDFA_step_apply hk A T a, epsPropagate_apply_zero, hq₀, Finset.image_singleton]

/-! ## Section 2: `(k + 1)`-Letter Tight Witnesses (`Theorem 14`, `nᵢ ≥ 3`) -/

/-- The `(k + 1)`-letter witness DFA `Aᵢ` from Theorem 14 (`nᵢ ≥ 3`) over `Option (Fin k)`
(`none` = `b`, `some j` = `aⱼ`), with circular shift on `some i`, contraction `0 ↦ 1` on `none`,
start state `0`, and unique accepting state `nᵢ - 1`. -/
def thm14WitnessDFA (k : ℕ) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i) (i : Fin k) :
    RS59DFA (Fin (n i)) (Option (Fin k)) where
  start := ⟨0, by have := hn i; omega⟩
  step := fun q a =>
    match a with
    | some j => if j = i then finCycleStep (n i) (by have := hn i; omega) q else q
    | none => if q.val = 0 then ⟨1, by have := hn i; omega⟩ else q
  accept := fun q => decide (q.val = n i - 1)

/-- `thm14WitnessDFA` has start state `0` disjoint from its unique accepting state `n i - 1`
when `3 ≤ n i`. -/
theorem thm14_accept_start_false {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i) (i : Fin k) :
    (thm14WitnessDFA k n hn i).accept (thm14WitnessDFA k n hn i).start = false := by
  have := hn i
  simp [thm14WitnessDFA, decide_eq_false_iff_not]
  omega

/-- Auxiliary: step of `thm14WitnessDFA k n hn j` under `some r` when `j ≠ r` is the identity. -/
@[simp] theorem thm14_step_some_ne {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    {j r : Fin k} (hne : j ≠ r) (q : Fin (n j)) :
    (thm14WitnessDFA k n hn j).step q (some r) = q := by
  simp [thm14WitnessDFA, hne.symm]

/-- Auxiliary: step of `thm14WitnessDFA k n hn r` under `some r` is `finCycleStep`. -/
@[simp] theorem thm14_step_some_self {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (r : Fin k) (q : Fin (n r)) :
    (thm14WitnessDFA k n hn r).step q (some r) = finCycleStep (n r) (by have := hn r; omega) q := by
  simp [thm14WitnessDFA]

/-- In `concatSubsetDFA hk (thm14WitnessDFA k n hn)`, reading `some r` on a valid tuple `T` fixes
all components `m < r.val`, shifts `r` when `f_{r-1} ∉ T (r - 1)`, updates `r + 1` via `fᵣ`,
and fixes all components `m > r.val + 1`. -/
private theorem thm14_step_some_components {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (r : Fin k) (T : ConcatTuple (fun i => Fin (n i)))
    (hT : IsValidTuple hk (thm14WitnessDFA k n hn) T)
    (hprev : ∀ (m : ℕ) (hm : m + 1 < k), m + 1 = r.val →
      ¬ ∃ q ∈ T ⟨m, Nat.lt_of_succ_lt hm⟩,
        (thm14WitnessDFA k n hn ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true) :
    let U := (concatSubsetDFA hk (thm14WitnessDFA k n hn)).step T (some r)
    (∀ (m : ℕ) (hm : m < k), m < r.val → U ⟨m, hm⟩ = T ⟨m, hm⟩) ∧
    (U r = (T r).image (finCycleStep (n r) (by have := hn r; omega))) ∧
    (∀ hr1 : r.val + 1 < k,
      U ⟨r.val + 1, hr1⟩ =
        if ∃ q ∈ (T r).image (finCycleStep (n r) (by have := hn r; omega)),
            (thm14WitnessDFA k n hn r).accept q = true then
          insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩))
            (T ⟨r.val + 1, hr1⟩)
        else T ⟨r.val + 1, hr1⟩) ∧
    (∀ (m : ℕ) (hm : m < k), r.val + 1 < m → U ⟨m, hm⟩ = T ⟨m, hm⟩) := by
  let A := thm14WitnessDFA k n hn; intro U
  have hlt : ∀ (m : ℕ) (hm : m < k), m < r.val → U ⟨m, hm⟩ = T ⟨m, hm⟩ := by
    intro m hm hmr; induction m with
    | zero =>
      change (concatSubsetDFA hk A).step T (some r) ⟨0, hm⟩ = T ⟨0, hm⟩
      rw [concatSubsetDFA_step_apply, epsPropagate_apply_zero]
      have hne : (⟨0, hm⟩ : Fin k) ≠ r := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [A, thm14_step_some_ne _ _ hne]
    | succ m ih =>
      have hmm : m < k := Nat.lt_of_succ_lt hm; have ih' := ih hmm (by omega)
      change concatStepTuple A T (some r) ⟨m + 1, hm⟩ = T ⟨m + 1, hm⟩; rw [concatStepTuple_succ_apply]
      have hne : (⟨m + 1, hm⟩ : Fin k) ≠ r := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have himg : (T ⟨m + 1, hm⟩).image (fun q => (A ⟨m + 1, hm⟩).step q (some r)) = T ⟨m + 1, hm⟩ := by
        simp [A, thm14_step_some_ne _ _ hne]
      rw [himg]; have hu : concatStepTuple A T (some r) ⟨m, hmm⟩ = U ⟨m, hmm⟩ := rfl; rw [hu, ih']
      split_ifs with hacc <;> [exact Finset.insert_eq_self.mpr (hT.accept_next hm hacc); rfl]
  have hr_eq : U r = (T r).image (finCycleStep (n r) (by have := hn r; omega)) := by
    rcases r with ⟨rval, hrlt⟩; cases rval with
    | zero =>
      change (concatSubsetDFA hk A).step T (some ⟨0, hrlt⟩) ⟨0, hrlt⟩ = _
      rw [concatSubsetDFA_step_apply, epsPropagate_apply_zero]; congr 1
    | succ m =>
      have hmm : m < k := Nat.lt_of_succ_lt hrlt
      have hprev_eq : U ⟨m, hmm⟩ = T ⟨m, hmm⟩ := hlt m hmm (by dsimp; omega)
      change concatStepTuple A T (some ⟨m + 1, hrlt⟩) ⟨m + 1, hrlt⟩ = _; rw [concatStepTuple_succ_apply]
      have hnotacc : ¬ ∃ q ∈ concatStepTuple A T (some ⟨m + 1, hrlt⟩) ⟨m, hmm⟩,
          (A ⟨m, hmm⟩).accept q = true := by
        have hu : concatStepTuple A T (some ⟨m + 1, hrlt⟩) ⟨m, hmm⟩ = U ⟨m, hmm⟩ := rfl
        rw [hu, hprev_eq]; exact hprev m hrlt rfl
      simp only [hnotacc, ↓reduceIte]; congr 1; funext q; exact thm14_step_some_self n hn ⟨m + 1, hrlt⟩ q
  have hr1_eq : ∀ hr1 : r.val + 1 < k, U ⟨r.val + 1, hr1⟩ =
        if ∃ q ∈ (T r).image (finCycleStep (n r) (by have := hn r; omega)),
            (thm14WitnessDFA k n hn r).accept q = true then
          insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩)) (T ⟨r.val + 1, hr1⟩)
        else T ⟨r.val + 1, hr1⟩ := by
    intro hr1; change concatStepTuple A T (some r) ⟨r.val + 1, hr1⟩ = _; rw [concatStepTuple_succ_apply]
    have hne : (⟨r.val + 1, hr1⟩ : Fin k) ≠ r := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have himg : (T ⟨r.val + 1, hr1⟩).image (fun q => (A ⟨r.val + 1, hr1⟩).step q (some r)) =
        T ⟨r.val + 1, hr1⟩ := by simp [A, thm14_step_some_ne _ _ hne]
    rw [himg]; have hprevr : concatStepTuple A T (some r) ⟨r.val, Nat.lt_of_succ_lt hr1⟩ = U r := by congr 1
    rw [hprevr, hr_eq]; split_ifs <;> rfl
  have hgt : ∀ (m : ℕ) (hm : m < k), r.val + 1 < m → U ⟨m, hm⟩ = T ⟨m, hm⟩ := by
    intro m hm hmr; induction m with
    | zero => omega
    | succ m ih =>
      have hmm : m < k := Nat.lt_of_succ_lt hm
      have hne : (⟨m + 1, hm⟩ : Fin k) ≠ r := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      change concatStepTuple A T (some r) ⟨m + 1, hm⟩ = T ⟨m + 1, hm⟩; rw [concatStepTuple_succ_apply]
      have himg : (T ⟨m + 1, hm⟩).image (fun q => (A ⟨m + 1, hm⟩).step q (some r)) =
          T ⟨m + 1, hm⟩ := by simp [A, thm14_step_some_ne _ _ hne]
      rw [himg]
      have hprev_eq_acc : (∃ q ∈ concatStepTuple A T (some r) ⟨m, hmm⟩, (A ⟨m, hmm⟩).accept q = true) ↔
          (∃ q ∈ T ⟨m, hmm⟩, (A ⟨m, hmm⟩).accept q = true) := by
        by_cases hm1 : m = r.val + 1
        · subst hm1
          have hr_m : concatStepTuple A T (some r) ⟨r.val + 1, hmm⟩ = U ⟨r.val + 1, hmm⟩ := rfl
          rw [hr_m, hr1_eq hmm]
          split_ifs
          · have hm3 := hn ⟨r.val + 1, hmm⟩
            constructor
            · rintro ⟨q, hq, hacc⟩
              rw [Finset.mem_insert] at hq
              rcases hq with rfl | hq
              · exfalso
                simp only [A, thm14WitnessDFA, decide_eq_true_eq] at hacc
                omega
              · exact ⟨q, hq, hacc⟩
            · rintro ⟨q, hq, hacc⟩
              exact ⟨q, Finset.mem_insert_of_mem hq, hacc⟩
          · rfl
        · have ih' := ih hmm (by omega)
          have hr_m : concatStepTuple A T (some r) ⟨m, hmm⟩ = U ⟨m, hmm⟩ := rfl
          rw [hr_m, ih']
      split_ifs with hacc
      · exact Finset.insert_eq_self.mpr (hT.accept_next hm (hprev_eq_acc.mp hacc))
      · rfl
  exact ⟨hlt, hr_eq, hr1_eq, hgt⟩

/-- Single-letter `RS59DFA.evalFrom` reduction helper. -/
@[simp] private theorem rs59_evalFrom_singleton {Q α : Type} (A : RS59DFA Q α) (q : Q) (a : α) :
    A.evalFrom q [a] = A.step q a := rfl

private theorem list_replicate_succ_append {α : Type} (n : ℕ) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (x :: ·) ih

/-- Auxiliary: iterating `some r` `t` times (`t ≤ n r`) on `concatSubsetDFA hk (thm14WitnessDFA)`
from a valid tuple `T` with `T r = {0}` and non-accepting prefixes `< r`:
component `r` becomes `{⟨t % n r, _⟩}`, component `r + 1` stays `T (r + 1)` while `t < n r - 1`
and becomes `insert 0 (T (r + 1))` when `n r - 1 ≤ t ≤ n r`, and all other components are fixed. -/
private theorem thm14_eval_replicate_some {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (r : Fin k) (T : ConcatTuple (fun i => Fin (n i)))
    (hT : IsValidTuple hk (thm14WitnessDFA k n hn) T)
    (hTr : T r = {⟨0, by have := hn r; omega⟩})
    (hprev : ∀ (m : ℕ) (hm : m < k), m < r.val →
      ¬ ∃ q ∈ T ⟨m, hm⟩, (thm14WitnessDFA k n hn ⟨m, hm⟩).accept q = true)
    (t : ℕ) (ht : t ≤ n r) :
    let T' := (concatSubsetDFA hk (thm14WitnessDFA k n hn)).evalFrom T
      (List.replicate t (some r))
    (∀ j : Fin k, j.val < r.val → T' j = T j) ∧
    (T' r = {⟨t % n r, Nat.mod_lt _ (by have := hn r; omega)⟩}) ∧
    (∀ hr1 : r.val + 1 < k,
      (t < n r - 1 → T' ⟨r.val + 1, hr1⟩ = T ⟨r.val + 1, hr1⟩) ∧
      (n r - 1 ≤ t → T' ⟨r.val + 1, hr1⟩ =
        insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩))
          (T ⟨r.val + 1, hr1⟩))) ∧
    (∀ j : Fin k, r.val + 1 < j.val → T' j = T j) := by
  let A := thm14WitnessDFA k n hn
  have hnr := hn r
  induction t with
  | zero =>
    rw [List.replicate_zero, RS59DFA.evalFrom_nil]
    refine ⟨fun _ _ => rfl, ?_, fun _ => ⟨fun _ => rfl, fun h => by omega⟩, fun _ _ => rfl⟩
    simp only [Nat.zero_mod]
    exact hTr
  | succ t ih =>
    have ht' : t ≤ n r := by omega
    obtain ⟨ih_lt, ih_r, ih_r1, ih_gt⟩ := ih ht'
    rw [list_replicate_succ_append, RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
    set Tt := (concatSubsetDFA hk A).evalFrom T (List.replicate t (some r))
    have hTt_valid : IsValidTuple hk A Tt := concatSubsetDFA_evalFrom_valid hk A _ T hT
    have hTt_prev : ∀ (m : ℕ) (hm : m + 1 < k), m + 1 = r.val →
        ¬ ∃ q ∈ Tt ⟨m, Nat.lt_of_succ_lt hm⟩, (A ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true := by
      intro m hm hmr
      rw [ih_lt _ (by dsimp; omega)]
      exact hprev m (Nat.lt_of_succ_lt hm) (by omega)
    have hstep := thm14_step_some_components hk n hn r Tt hTt_valid hTt_prev
    dsimp only at hstep
    obtain ⟨hs_lt, hs_r, hs_r1, hs_gt⟩ := hstep
    have himg : (Tt r).image (finCycleStep (n r) (by omega)) =
        {⟨(t + 1) % n r, Nat.mod_lt _ (by omega)⟩} := by
      rw [ih_r, Finset.image_singleton]
      congr 1; ext; simp [finCycleStep]
    refine ⟨fun j hj => (hs_lt j.val j.isLt hj).trans (ih_lt j hj), hs_r.trans himg, ?_,
      fun j hj => (hs_gt j.val j.isLt hj).trans (ih_gt j hj)⟩
    intro hr1
    constructor
    · intro hlt1
      have hPrev : Tt ⟨r.val + 1, hr1⟩ = T ⟨r.val + 1, hr1⟩ := (ih_r1 hr1).1 (by omega)
      rw [hs_r1 hr1, himg, hPrev]
      have hnot : ¬ ∃ q ∈ ({⟨(t + 1) % n r, Nat.mod_lt _ (by omega)⟩} : Finset (Fin (n r))),
          (thm14WitnessDFA k n hn r).accept q = true := by
        rintro ⟨q, hq, hqa⟩
        rw [Finset.mem_singleton] at hq; subst hq
        simp only [thm14WitnessDFA, decide_eq_true_eq] at hqa
        rw [Nat.mod_eq_of_lt (by omega)] at hqa
        omega
      simp only [hnot, ↓reduceIte]
    · intro hge
      rcases Nat.eq_or_lt_of_le hge with hhit | hpost
      · have hPrev : Tt ⟨r.val + 1, hr1⟩ = T ⟨r.val + 1, hr1⟩ := (ih_r1 hr1).1 (by omega)
        rw [hs_r1 hr1, himg, hPrev]
        have hyes : ∃ q ∈ ({⟨(t + 1) % n r, Nat.mod_lt _ (by omega)⟩} : Finset (Fin (n r))),
            (thm14WitnessDFA k n hn r).accept q = true := by
          refine ⟨⟨(t + 1) % n r, Nat.mod_lt _ (by omega)⟩, Finset.mem_singleton_self _, ?_⟩
          simp only [thm14WitnessDFA, decide_eq_true_eq]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [hyes, ↓reduceIte]
      · have hPrev : Tt ⟨r.val + 1, hr1⟩ =
            insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩))
              (T ⟨r.val + 1, hr1⟩) :=
          (ih_r1 hr1).2 (by omega)
        rw [hs_r1 hr1, hPrev]
        split_ifs
        · rw [Finset.insert_idem]
        · rfl

/-- Auxiliary: iterating `some r` `n r` times fixes all components `j ≠ r + 1` (under valid `T` with
`T r = {0}` and non-accepting prefixes `< r`) and inserts `0` into component `r + 1`. -/
private theorem thm14_eval_reset_word {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (r : Fin k) (T : ConcatTuple (fun i => Fin (n i)))
    (hT : IsValidTuple hk (thm14WitnessDFA k n hn) T)
    (hTr : T r = {⟨0, by have := hn r; omega⟩})
    (hprev : ∀ (m : ℕ) (hm : m < k), m < r.val →
      ¬ ∃ q ∈ T ⟨m, hm⟩, (thm14WitnessDFA k n hn ⟨m, hm⟩).accept q = true) :
    let T' := (concatSubsetDFA hk (thm14WitnessDFA k n hn)).evalFrom T
      (List.replicate (n r) (some r))
    (∀ j : Fin k, j.val ≠ r.val + 1 → T' j = T j) ∧
    (∀ hr1 : r.val + 1 < k, T' ⟨r.val + 1, hr1⟩ =
      insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩))
        (T ⟨r.val + 1, hr1⟩)) := by
  have hnr := hn r
  have hev := thm14_eval_replicate_some hk n hn r T hT hTr hprev (n r) (le_refl _)
  dsimp only at hev
  obtain ⟨hlt, hr_eq, h_r1, hgt⟩ := hev
  refine ⟨fun j hj => ?_, fun hr1 => (h_r1 hr1).2 (by omega)⟩
  rcases lt_trichotomy j.val r.val with h1 | h2 | h3
  · exact hlt j h1
  · have hjr : j = r := Fin.ext h2
    subst hjr
    rw [hr_eq, hTr]
    congr 1
    exact Fin.ext (Nat.mod_self _)
  · exact hgt j (by omega)

/-- Auxiliary: single step of `some i` as `shiftWord` in `lemma13_abstract` for `thm14WitnessDFA`. -/
private theorem thm14_eval_shift_word {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (i : Fin k) (T : ConcatTuple (fun j => Fin (n j)))
    (S₀ : Finset (Fin (n i)))
    (hT : IsValidTuple hk (thm14WitnessDFA k n hn) T)
    (hprev : ∀ (m : ℕ) (hm : m < k), m < i.val →
      ¬ ∃ q ∈ T ⟨m, hm⟩, (thm14WitnessDFA k n hn ⟨m, hm⟩).accept q = true)
    (hTi : T i = S₀)
    (hbound : ∀ q ∈ S₀, q.val + 1 < n i)
    (hsafe : (∀ hi : i.val + 1 < k, (thm14WitnessDFA k n hn ⟨i.val + 1, hi⟩).start ∈
        T ⟨i.val + 1, hi⟩) ∨ ∀ q ∈ S₀, q.val + 1 < n i - 1) :
    (concatSubsetDFA hk (thm14WitnessDFA k n hn)).evalFrom T [some i] i =
      S₀.image (finStepClamp (n i) (by have := hn i; omega)) ∧
    (∀ j : Fin k, j ≠ i →
      (concatSubsetDFA hk (thm14WitnessDFA k n hn)).evalFrom T [some i] j = T j) := by
  rw [rs59_evalFrom_singleton]
  have hstep := thm14_step_some_components hk n hn i T hT (fun m hm hmr =>
    hprev m (Nat.lt_of_succ_lt hm) (by omega))
  dsimp only at hstep
  obtain ⟨hs_lt, hs_i, hs_i1, hs_gt⟩ := hstep
  have himg_eq : (T i).image (finCycleStep (n i) (by have := hn i; omega)) =
      S₀.image (finStepClamp (n i) (by have := hn i; omega)) := by
    rw [hTi]
    exact Finset.image_congr (fun q hq => by
      have hq1 := hbound q hq
      ext
      simp [finCycleStep, finStepClamp, hq1, Nat.mod_eq_of_lt hq1])
  refine ⟨hs_i.trans himg_eq, fun j hj => ?_⟩
  rcases lt_trichotomy j.val i.val with h1 | h2 | h3
  · exact hs_lt j.val j.isLt h1
  · exact absurd (Fin.ext h2) hj
  · by_cases hi1 : j.val = i.val + 1
    · have hij1 : i.val + 1 < k := by rw [← hi1]; exact j.isLt
      have hj' : j = ⟨i.val + 1, hij1⟩ := Fin.ext hi1
      subst hj'
      rw [hs_i1 hij1, himg_eq]
      rcases hsafe with hl | hr
      · split_ifs
        · exact Finset.insert_eq_self.mpr (hl hij1)
        · rfl
      · have hnot : ¬ ∃ q ∈ S₀.image (finStepClamp (n i) (by have := hn i; omega)),
            (thm14WitnessDFA k n hn i).accept q = true := by
          rintro ⟨q, hq, hqa⟩
          rw [Finset.mem_image] at hq
          obtain ⟨q₀, hq₀, rfl⟩ := hq
          have hq1 := hbound q₀ hq₀
          have hq2 := hr q₀ hq₀
          simp only [finStepClamp, hq1, ↓reduceDIte, thm14WitnessDFA, decide_eq_true_eq] at hqa
          omega
        simp only [hnot, ↓reduceIte]
    · exact hs_gt j.val j.isLt (by omega)

/-- Word reaching `({0}, ..., {0}, ∅, ..., ∅)` up to prefix index `ℓ < k` in `thm14WitnessDFA`. -/
def thm14PrefixWord (k : ℕ) (n : Fin k → ℕ) (ℓ : ℕ) : List (Option (Fin k)) :=
  (List.range ℓ).flatMap (fun r => if hr : r < k then List.replicate (n ⟨r, hr⟩) (some ⟨r, hr⟩) else [])

/-- Specification of `thm14PrefixWord`: sets components `j ≤ ℓ` to `{0}` and `j > ℓ` to `∅`. -/
private theorem thm14_eval_prefixWord {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (ℓ : ℕ) (hℓ : ℓ < k) :
    let T := (concatSubsetDFA hk (thm14WitnessDFA k n hn)).eval (thm14PrefixWord k n ℓ)
    (∀ j : Fin k, j.val ≤ ℓ → T j = {⟨0, by have := hn j; omega⟩}) ∧
    (∀ j : Fin k, ℓ < j.val → T j = ∅) := by
  let A := thm14WitnessDFA k n hn
  induction ℓ with
  | zero =>
    simp only [thm14PrefixWord, List.range_zero, List.flatMap_nil, RS59DFA.eval, RS59DFA.evalFrom_nil]
    have h0 : (concatSubsetDFA hk A).start ⟨0, hk⟩ = {⟨0, by have := hn ⟨0, hk⟩; omega⟩} := by
      change concatInitTuple hk A ⟨0, hk⟩ = _
      rw [concatInitTuple, epsPropagate_apply_zero]
      rfl
    have hgt : ∀ j : Fin k, 0 < j.val → (concatSubsetDFA hk A).start j = ∅ := by
      have h1_empty : ∀ h1 : 1 < k, (concatSubsetDFA hk A).start ⟨1, h1⟩ = ∅ := by
        intro h1
        change concatInitTuple hk A ⟨1, h1⟩ = ∅
        unfold concatInitTuple
        rw [epsPropagate_apply_succ, epsPropagate_apply_zero]
        have h3 := hn ⟨0, hk⟩
        have h0_eq : (⟨0, Nat.lt_of_succ_lt h1⟩ : Fin k) = ⟨0, hk⟩ := rfl
        have h1_ne : (⟨1, h1⟩ : Fin k) ≠ ⟨0, hk⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true h0_eq), dite_eq_right_of_eq_false (eq_false h1_ne)]
        apply ite_eq_right
        rintro ⟨q, hq, hqa⟩
        rw [Finset.mem_singleton] at hq; subst hq
        simp only [A, thm14WitnessDFA, decide_eq_true_eq] at hqa
        omega
      intro j hj
      rcases j with ⟨jval, hjlt⟩
      dsimp at hj
      induction jval with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => exact h1_empty hjlt
        | succ m' => exact (concatInitTuple_valid hk A).empty_next hjlt (ih (Nat.lt_of_succ_lt hjlt) (by omega))
    refine ⟨fun j hj => ?_, fun j hj => hgt j hj⟩
    have hj0 : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
    rw [hj0]; exact h0
  | succ ℓ ih =>
    have hℓ' : ℓ < k := by omega
    obtain ⟨ih_le, ih_gt⟩ := ih hℓ'
    have happ : thm14PrefixWord k n (ℓ + 1) =
        thm14PrefixWord k n ℓ ++ List.replicate (n ⟨ℓ, hℓ'⟩) (some ⟨ℓ, hℓ'⟩) := by
      simp [thm14PrefixWord, List.range_succ, hℓ']
    set T0 := (concatSubsetDFA hk A).eval (thm14PrefixWord k n ℓ)
    have hT0_valid : IsValidTuple hk A T0 := concatSubsetDFA_eval_valid hk A _
    have hT0_prev : ∀ (m : ℕ) (hm : m < k), m < ℓ →
        ¬ ∃ q ∈ T0 ⟨m, hm⟩, (A ⟨m, hm⟩).accept q = true := by
      intro m hm hmm ⟨q, hq, hqa⟩
      rw [ih_le ⟨m, hm⟩ (by dsimp; omega), Finset.mem_singleton] at hq
      subst hq
      exact Bool.false_ne_true ((thm14_accept_start_false n hn ⟨m, hm⟩).symm.trans hqa)
    have hres := thm14_eval_reset_word hk n hn ⟨ℓ, hℓ'⟩ T0 hT0_valid
      (ih_le ⟨ℓ, hℓ'⟩ (le_refl _)) hT0_prev
    dsimp only at hres
    obtain ⟨hfix, hsucc⟩ := hres
    have hev : (concatSubsetDFA hk A).eval (thm14PrefixWord k n (ℓ + 1)) =
        (concatSubsetDFA hk A).evalFrom T0 (List.replicate (n ⟨ℓ, hℓ'⟩) (some ⟨ℓ, hℓ'⟩)) := by
      rw [happ, RS59DFA.eval, RS59DFA.evalFrom_append]
      rfl
    dsimp only
    rw [hev]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · by_cases hjl : j.val = ℓ + 1
      · have hj' : j = ⟨ℓ + 1, hℓ⟩ := Fin.ext hjl
        subst hj'
        rw [hsucc hℓ, ih_gt ⟨ℓ + 1, hℓ⟩ (by dsimp; omega)]
        simp
      · rw [hfix j hjl]
        exact ih_le j (by omega)
    · have hjl : j.val ≠ ℓ + 1 := by omega
      rw [hfix j hjl]
      exact ih_gt j (by omega)

/-- Word setting components `m, m - 1, ..., 1` downward to `S m, ..., S 1` in `thm14WitnessDFA`. -/
def thm14DownwardWord (k : ℕ) (n : Fin k → ℕ)
    (S : ConcatTuple (fun i => Fin (n i))) : ℕ → List (Option (Fin k))
  | 0 => []
  | m + 1 =>
    if hm : m + 1 < k then
      abstractShiftCopyWord
        (List.replicate (n ⟨m, Nat.lt_of_succ_lt hm⟩) (some ⟨m, Nat.lt_of_succ_lt hm⟩))
        [some ⟨m + 1, hm⟩]
        (S ⟨m + 1, hm⟩) (n ⟨m + 1, hm⟩) ++
      thm14DownwardWord k n S m
    else []

/-- Specification of `thm14DownwardWord`: starting with components `≤ m` at `{0}` and `> m` at `S`,
updates components `1..m` to `S 1..S m` while preserving `0` at `{0}` and `> m` at `S`. -/
private theorem thm14_eval_downwardWord {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (S : ConcatTuple (fun i => Fin (n i))) (hS : IsValidTuple hk (thm14WitnessDFA k n hn) S)
    (m : ℕ) (hm : m < k)
    (hnonempty : ∀ j : Fin k, 0 < j.val → j.val ≤ m → (S j).Nonempty)
    (T : ConcatTuple (fun i => Fin (n i))) (hT : IsValidTuple hk (thm14WitnessDFA k n hn) T)
    (hTle : ∀ j : Fin k, j.val ≤ m → T j = {⟨0, by have := hn j; omega⟩})
    (hTgt : ∀ j : Fin k, m < j.val → T j = S j) :
    let T' := (concatSubsetDFA hk (thm14WitnessDFA k n hn)).evalFrom T (thm14DownwardWord k n S m)
    T' ⟨0, hk⟩ = {⟨0, by have := hn ⟨0, hk⟩; omega⟩} ∧
    (∀ j : Fin k, 0 < j.val → T' j = S j) := by
  let A := thm14WitnessDFA k n hn
  induction m generalizing T with
  | zero =>
    simp only [thm14DownwardWord, RS59DFA.evalFrom_nil]
    exact ⟨hTle ⟨0, hk⟩ (le_refl 0), fun j hj => hTgt j hj⟩
  | succ m ih =>
    have hmm : m < k := Nat.lt_of_succ_lt hm
    simp only [thm14DownwardWord, hm, ↓reduceDIte, RS59DFA.evalFrom_append]
    set i : Fin k := ⟨m + 1, hm⟩
    set p : Fin k := ⟨m, hmm⟩
    have hstep := lemma13_abstract hk A (i := i) (by have := hn i; omega) rfl
      (fun T' => ∀ j : Fin k, j.val < i.val → T' j = {⟨0, by have := hn j; omega⟩})
      (fun T₁ T₂ heq hP j hj => by
        have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
        rw [← heq j hji]; exact hP j hj)
      (List.replicate (n p) (some p)) [some i]
      (fun T' hT' hPT' _ => by
        have hprev : ∀ (r : ℕ) (hr : r < k), r < p.val →
            ¬ ∃ q ∈ T' ⟨r, hr⟩, (A ⟨r, hr⟩).accept q = true := by
          intro r hr hrm ⟨q, hq, hqa⟩
          rw [hPT' ⟨r, hr⟩ (by dsimp [i, p] at *; omega), Finset.mem_singleton] at hq
          subst hq
          exact Bool.false_ne_true ((thm14_accept_start_false n hn ⟨r, hr⟩).symm.trans hqa)
        have hres := thm14_eval_reset_word hk n hn p T' hT'
          (hPT' p (by dsimp [i, p]; omega)) hprev
        dsimp only at hres
        refine ⟨hres.2 hm, fun j hj => hres.1 j (fun hEq => hj (Fin.ext hEq))⟩)
      (fun T' S₀ hT' hPT' hTi hb hsafe => by
        have hprev : ∀ (r : ℕ) (hr : r < k), r < i.val →
            ¬ ∃ q ∈ T' ⟨r, hr⟩, (A ⟨r, hr⟩).accept q = true := by
          intro r hr hrm ⟨q, hq, hqa⟩
          rw [hPT' ⟨r, hr⟩ hrm, Finset.mem_singleton] at hq
          subst hq
          exact Bool.false_ne_true ((thm14_accept_start_false n hn ⟨r, hr⟩).symm.trans hqa)
        exact thm14_eval_shift_word hk n hn i T' S₀ hT' hprev hTi hb hsafe)
      (n i) (S i) (hnonempty i (by dsimp [i]; omega) (le_refl _))
      (by simpa [Fintype.card_fin] using Finset.card_le_univ (S i))
      T hT (fun j hj => hTle j (by dsimp [i] at hj; omega))
      (hTle i (le_refl _)) (fun hf hi1 => by
        have hacc : ∃ q ∈ S i, (A i).accept q = true :=
          ⟨_, hf, by simp [A, thm14WitnessDFA]⟩
        have hs0 := hS.accept_next hi1 hacc
        rw [hTgt ⟨i.val + 1, hi1⟩ (by dsimp [i]; omega)]
        exact hs0)
    obtain ⟨h1i, h1o⟩ := hstep
    set T₁ := (concatSubsetDFA hk A).evalFrom T _
    have hT₁_valid : IsValidTuple hk A T₁ := concatSubsetDFA_evalFrom_valid hk A _ T hT
    have hT₁_le : ∀ j : Fin k, j.val ≤ m → T₁ j = {⟨0, by have := hn j; omega⟩} := by
      intro j hj
      have hne : j ≠ i := fun h => by subst h; dsimp [i] at hj; omega
      rw [h1o j hne]; exact hTle j (by omega)
    have hT₁_gt : ∀ j : Fin k, m < j.val → T₁ j = S j := by
      intro j hj
      by_cases hji : j = i
      · subst hji; exact h1i
      · rw [h1o j hji]; exact hTgt j (by
          have : j.val ≠ m + 1 := fun h => hji (Fin.ext (by dsimp [i]; omega))
          omega)
    exact ih hmm (fun j h0 hj => hnonempty j h0 (by omega)) T₁ hT₁_valid hT₁_le hT₁_gt

/-- Every valid tuple is reachable in `concatSubsetDFA hk (thm14WitnessDFA k n hn)`. -/
theorem thm14_all_valid_reachable {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (S : {S : ConcatTuple (fun i => Fin (n i)) // IsValidTuple hk (thm14WitnessDFA k n hn) S}) :
    ∃ w : List (Option (Fin k)), (concatSubsetDFA hk (thm14WitnessDFA k n hn)).eval w = S.1 := by
  let A := thm14WitnessDFA k n hn
  obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp S.2.head_card
  have hq0_lt : q₀.val < n ⟨0, hk⟩ := q₀.isLt
  let act := Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ (S.1 i).Nonempty)
  by_cases hact : act.Nonempty
  · let ℓ := act.max' hact
    have hℓ_mem : ℓ ∈ act := Finset.max'_mem act hact
    have hℓ_pos : 0 < ℓ.val := (Finset.mem_filter.mp hℓ_mem).2.1
    have hℓ_ne : (S.1 ℓ).Nonempty := (Finset.mem_filter.mp hℓ_mem).2.2
    have hnonempty : ∀ j : Fin k, 0 < j.val → j.val ≤ ℓ.val → (S.1 j).Nonempty := by
      intro j hj0 hjℓ
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdrop : ∀ d : ℕ, (hd : j.val + d < k) → S.1 ⟨j.val + d, hd⟩ = ∅ := by
        intro d
        induction d with
        | zero => intro hd; convert hempty
        | succ d ihd =>
          intro hd
          exact S.2.empty_next hd (ihd (Nat.lt_of_succ_lt hd))
      have hℓeq : ℓ = ⟨j.val + (ℓ.val - j.val), by omega⟩ := Fin.ext (by dsimp; omega)
      have hSℓ := hdrop (ℓ.val - j.val) (by omega)
      rw [← hℓeq] at hSℓ
      exact hℓ_ne.ne_empty hSℓ
    have hgt_empty : ∀ j : Fin k, ℓ.val < j.val → S.1 j = ∅ := fun j hjℓ => by
      by_contra hne; exact absurd (Finset.le_max' act j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by omega, Finset.nonempty_iff_ne_empty.mpr hne⟩)) (not_le_of_gt hjℓ)
    refine ⟨thm14PrefixWord k n ℓ.val ++ thm14DownwardWord k n S.1 ℓ.val ++
      List.replicate q₀.val (some ⟨0, hk⟩), ?_⟩
    rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
    have hp := thm14_eval_prefixWord hk n hn ℓ.val ℓ.isLt; dsimp only at hp
    set T₁ := (concatSubsetDFA hk A).evalFrom (concatSubsetDFA hk A).start (thm14PrefixWord k n ℓ.val)
    have hT₁_valid : IsValidTuple hk A T₁ := concatSubsetDFA_eval_valid hk A _
    have hd := thm14_eval_downwardWord hk n hn S.1 S.2 ℓ.val ℓ.isLt hnonempty T₁ hT₁_valid hp.1
      (fun j hj => (hp.2 j hj).trans (hgt_empty j hj).symm)
    dsimp only at hd; set T₂ := (concatSubsetDFA hk A).evalFrom T₁ (thm14DownwardWord k n S.1 ℓ.val)
    have hrep := thm14_eval_replicate_some hk n hn ⟨0, hk⟩ T₂ (concatSubsetDFA_evalFrom_valid hk A _ T₁ hT₁_valid)
      hd.1 (fun _ _ hm => False.elim (Nat.not_lt_zero _ hm)) q₀.val (le_of_lt hq0_lt); dsimp only at hrep
    funext j; rcases Nat.eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
    · have hjz : j = ⟨0, hk⟩ := Fin.ext hj0.symm; subst hjz; rw [hrep.2.1, hq₀]
      congr 1; ext; dsimp; exact Nat.mod_eq_of_lt hq0_lt
    · by_cases hj1 : j.val = 1
      · have h1k : (⟨0, hk⟩ : Fin k).val + 1 < k := by dsimp; omega
        have hj' : j = ⟨(⟨0, hk⟩ : Fin k).val + 1, h1k⟩ := Fin.ext (by dsimp; omega); subst hj'
        by_cases hltf : q₀.val < n ⟨0, hk⟩ - 1
        · rw [(hrep.2.2.1 h1k).1 hltf]; exact hd.2 _ (by dsimp; omega)
        · have hge : n ⟨0, hk⟩ - 1 ≤ q₀.val := by omega
          have hq0_eq : q₀.val = n ⟨0, hk⟩ - 1 := by omega
          rw [(hrep.2.2.1 h1k).2 hge, hd.2 _ (by dsimp; omega)]
          exact Finset.insert_eq_self.mpr (S.2.accept_next h1k
            ⟨q₀, by rw [hq₀]; exact Finset.mem_singleton_self _, by simp [thm14WitnessDFA, hq0_eq]⟩)
      · rw [hrep.2.2.2 j (by dsimp; omega)]; exact hd.2 j hjpos
  · have hEmpty : ∀ j : Fin k, 0 < j.val → S.1 j = ∅ := fun j hj => by
      by_contra hne; exact hact ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj, Finset.nonempty_iff_ne_empty.mpr hne⟩⟩
    refine ⟨List.replicate q₀.val (some ⟨0, hk⟩), ?_⟩
    have hp := thm14_eval_prefixWord hk n hn 0 hk; dsimp only at hp
    simp only [thm14PrefixWord, List.range_zero, List.flatMap_nil, RS59DFA.eval, RS59DFA.evalFrom_nil] at hp
    have hrep := thm14_eval_replicate_some hk n hn ⟨0, hk⟩ (concatSubsetDFA hk A).start
      (concatInitTuple_valid hk A) (hp.1 ⟨0, hk⟩ (le_refl 0))
      (fun _ _ hm => False.elim (Nat.not_lt_zero _ hm)) q₀.val (le_of_lt hq0_lt)
    dsimp only at hrep; rw [RS59DFA.eval]; funext j; rcases Nat.eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
    · have hjz : j = ⟨0, hk⟩ := Fin.ext hj0.symm; subst hjz; rw [hrep.2.1, hq₀]
      congr 1; ext; dsimp; exact Nat.mod_eq_of_lt hq0_lt
    · by_cases hj1 : j.val = 1
      · have h1k : (⟨0, hk⟩ : Fin k).val + 1 < k := by dsimp; omega
        have hj' : j = ⟨(⟨0, hk⟩ : Fin k).val + 1, h1k⟩ := Fin.ext (by dsimp; omega)
        subst hj'
        have hq0_ltf : q₀.val < n ⟨0, hk⟩ - 1 := by
          by_contra hge
          have hq0_eq : q₀.val = n ⟨0, hk⟩ - 1 := by omega
          have hacc0 : ∃ q ∈ S.1 ⟨0, hk⟩, (A ⟨0, hk⟩).accept q = true :=
            ⟨q₀, by rw [hq₀]; exact Finset.mem_singleton_self _, by simp [A, thm14WitnessDFA, hq0_eq]⟩
          have hmem1 := S.2.accept_next h1k hacc0
          rw [hEmpty _ (by dsimp; omega)] at hmem1
          exact Finset.notMem_empty _ hmem1
        rw [(hrep.2.2.1 h1k).1 hq0_ltf, hp.2 _ (by dsimp; omega), hEmpty _ (by dsimp; omega)]
      · rw [hrep.2.2.2 j (by dsimp; omega), hp.2 j hjpos, hEmpty j hjpos]

/-- Reverse step on `{⟨r, q⟩}` (`0 < q.val`) under `some r` in `thm14WitnessDFA`. -/
private theorem thm14_rev_step_some {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (r : Fin k) (q : Fin (n r)) (hq : 0 < q.val) :
    (RS59NFA.subsetDFA (reverseGenNFA (simpleConcatNFA hk (thm14WitnessDFA k n hn)))).step
      {⟨r, q⟩} (some r) = {⟨r, ⟨q.val - 1, by omega⟩⟩} := by
  let A := thm14WitnessDFA k n hn
  rw [reverseGenNFA_step_image]
  ext ⟨pi, pq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left,
    simpleConcatNFA_step_eq_true]
  constructor
  · rintro (⟨hpi, hstep⟩ | ⟨hi, hreq, _, hzero⟩)
    · subst hpi
      have heq := eq_of_heq hstep
      simp only [thm14_step_some_self, finCycleStep] at heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      have hnr := hn pi
      have hlt : pq.val + 1 < n pi := by
        by_contra hge
        have hpqe : pq.val = n pi - 1 := by omega
        rw [hpqe, Nat.sub_add_cancel (by omega), Nat.mod_self] at hv
        omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      have hpqv : pq.val = q.val - 1 := by omega
      congr 1; exact Fin.ext hpqv
    · dsimp only [A, thm14WitnessDFA] at hzero
      rw [Fin.heq_ext_iff (congrArg n hreq)] at hzero
      have hq0 : q.val = 0 := hzero
      omega
  · intro hEq
    cases hEq
    left
    refine ⟨rfl, heq_of_eq ?_⟩
    simp only [thm14_step_some_self, finCycleStep]
    ext; dsimp only
    rw [Nat.sub_add_cancel hq, Nat.mod_eq_of_lt q.isLt]

/-- Reverse step on `{⟨r, 0⟩}` (`0 < r.val`) under `none` (`b`) in `thm14WitnessDFA`. -/
private theorem thm14_rev_step_none {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (r : Fin k) (hr : 0 < r.val) :
    (RS59NFA.subsetDFA (reverseGenNFA (simpleConcatNFA hk (thm14WitnessDFA k n hn)))).step
      {⟨r, ⟨0, by have := hn r; omega⟩⟩} none =
      {⟨⟨r.val - 1, by omega⟩,
        ⟨n ⟨r.val - 1, by omega⟩ - 1, Nat.sub_lt (by have := hn ⟨r.val - 1, by omega⟩; omega)
          Nat.zero_lt_one⟩⟩} := by
  let A := thm14WitnessDFA k n hn
  rw [reverseGenNFA_step_image]
  ext ⟨pi, pq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left,
    simpleConcatNFA_step_eq_true]
  constructor
  · rintro (⟨hpi, hstep⟩ | ⟨hi, hreq, hacc, _⟩)
    · subst hpi
      have heq := eq_of_heq hstep
      have hnr := hn pi
      simp only [thm14WitnessDFA] at heq
      split_ifs at heq with hpq0
      · have := congrArg Fin.val heq; simp at this
      · have := congrArg Fin.val heq; dsimp only at this; exact absurd this hpq0
    · have hv : r.val = pi.val + 1 := by simpa using congrArg Fin.val hreq
      have hpi_eq : pi = ⟨r.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hnp := hn pi
      simp only [thm14WitnessDFA, decide_eq_true_eq] at hacc
      split_ifs at hacc with hpq0
      · dsimp only at hacc; omega
      · have hn_eq : n pi = n ⟨r.val - 1, by omega⟩ := congrArg n hpi_eq
        refine Sigma.ext hpi_eq ((Fin.heq_ext_iff hn_eq).mpr ?_)
        dsimp only
        rw [hacc, hn_eq]
  · intro hEq
    cases hEq
    right
    have hi : (⟨r.val - 1, by omega⟩ : Fin k).val + 1 < k := by dsimp; omega
    have hr_eq : (⟨(⟨r.val - 1, by omega⟩ : Fin k).val + 1, hi⟩ : Fin k) = r :=
      Fin.ext (by dsimp; omega)
    refine ⟨hi, hr_eq.symm, ?_, ?_⟩
    · have hnp := hn ⟨r.val - 1, by omega⟩
      simp only [thm14WitnessDFA]
      split_ifs with hz
      · omega
      · simp
    · dsimp only [thm14WitnessDFA]
      rw [Fin.heq_ext_iff (congrArg n hr_eq.symm)]

/-- Every singleton `{x}` is co-reachable in `simpleConcatNFA hk (thm14WitnessDFA k n hn)`. -/
theorem thm14_all_singletons_coreachable {k : ℕ} (hk : 0 < k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    (x : Σ i : Fin k, Fin (n i)) :
    IsCoreachableSingleton (simpleConcatNFA hk (thm14WitnessDFA k n hn)) x := by
  let A := thm14WitnessDFA k n hn
  let N := simpleConcatNFA hk A
  let fLast : Fin (n ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :=
    ⟨n ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - 1,
     Nat.sub_lt (by have := hn ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩; omega) Nat.zero_lt_one⟩
  have hstart : (RS59NFA.subsetDFA (reverseGenNFA N)).start =
      {⟨⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, fLast⟩} :=
    reverseGenNFA_simpleConcat_start_singleton hk A fLast (fun q => by
      apply Bool.eq_iff_iff.mpr
      simp only [A, thm14WitnessDFA, decide_eq_true_eq, Fin.ext_iff]
      rfl)
  have hrep_some : ∀ (r : Fin k) (q : Fin (n r)) (t : ℕ) (ht : t ≤ q.val),
      (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom {⟨r, q⟩} (List.replicate t (some r)) =
        {⟨r, ⟨q.val - t, by omega⟩⟩} := by
    intro r q t
    induction t generalizing q with
    | zero => intro _; simp [RS59DFA.evalFrom_nil]
    | succ t ih =>
      intro ht
      rw [List.replicate_succ, ← List.singleton_append, RS59DFA.evalFrom_append,
        rs59_evalFrom_singleton, thm14_rev_step_some hk n hn r q (by omega),
        ih ⟨q.val - 1, by omega⟩ (by dsimp; omega)]
      congr 1; congr 1; exact Fin.ext (by dsimp; omega)
  have hfinal_reach : ∀ (d : ℕ) (hd : d ≤ k - 1),
      ∃ w : List (Option (Fin k)),
        (RS59NFA.subsetDFA (reverseGenNFA N)).eval w =
          {⟨⟨k - 1 - d, by omega⟩,
            ⟨n ⟨k - 1 - d, by omega⟩ - 1,
             Nat.sub_lt (by have := hn ⟨k - 1 - d, by omega⟩; omega) Nat.zero_lt_one⟩⟩} := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨[], ?_⟩
      simpa [RS59DFA.eval, RS59DFA.evalFrom_nil] using hstart
    | succ d ih =>
      intro hd
      obtain ⟨w, hw⟩ := ih (by omega)
      let cur : Fin k := ⟨k - 1 - d, by omega⟩
      have hcur_pos : 0 < cur.val := by dsimp [cur]; omega
      let fCur : Fin (n cur) := ⟨n cur - 1, Nat.sub_lt (by have := hn cur; omega) Nat.zero_lt_one⟩
      refine ⟨w ++ List.replicate (n cur - 1) (some cur) ++ [none], ?_⟩
      rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
      change (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom
        ((RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom
          ((RS59NFA.subsetDFA (reverseGenNFA N)).eval w)
          (List.replicate (n cur - 1) (some cur))) [none] = _
      rw [hw, hrep_some cur fCur (n cur - 1) (le_refl _)]
      have hsub : fCur.val - (n cur - 1) = 0 := by dsimp [fCur]; omega
      have hz : (⟨cur, ⟨fCur.val - (n cur - 1), by omega⟩⟩ : Σ i : Fin k, Fin (n i)) =
          ⟨cur, ⟨0, by have := hn cur; omega⟩⟩ := by
        congr 1; exact Fin.ext hsub
      rw [hz, rs59_evalFrom_singleton, thm14_rev_step_none hk n hn cur hcur_pos]
      have hidx : (⟨cur.val - 1, by dsimp [cur]; omega⟩ : Fin k) = ⟨k - 1 - (d + 1), by omega⟩ :=
        Fin.ext (by dsimp [cur]; omega)
      congr 2
  rcases x with ⟨xi, xq⟩
  obtain ⟨w, hw⟩ := hfinal_reach (k - 1 - xi.val) (by omega)
  have hxi : (⟨k - 1 - (k - 1 - xi.val), by omega⟩ : Fin k) = xi :=
    Fin.ext (by dsimp; omega)
  let fXi : Fin (n xi) := ⟨n xi - 1, Nat.sub_lt (by have := hn xi; omega) Nat.zero_lt_one⟩
  refine ⟨w ++ List.replicate (n xi - 1 - xq.val) (some xi), ?_⟩
  rw [RS59DFA.eval, RS59DFA.evalFrom_append]
  change (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom
    ((RS59NFA.subsetDFA (reverseGenNFA N)).eval w) (List.replicate (n xi - 1 - xq.val) (some xi)) = _
  rw [hw]
  have hfx : (⟨⟨k - 1 - (k - 1 - xi.val), by omega⟩,
      ⟨n ⟨k - 1 - (k - 1 - xi.val), by omega⟩ - 1,
       Nat.sub_lt (by have := hn ⟨k - 1 - (k - 1 - xi.val), by omega⟩; omega) Nat.zero_lt_one⟩⟩ :
      Σ i : Fin k, Fin (n i)) = ⟨xi, fXi⟩ := by
    refine Sigma.ext hxi ((Fin.heq_ext_iff (congrArg n hxi)).mpr ?_)
    dsimp only [fXi]
    rw [congrArg n hxi]
  rw [hfx, hrep_some xi fXi (n xi - 1 - xq.val) (by dsimp [fXi]; omega)]
  have hqeq : (⟨fXi.val - (n xi - 1 - xq.val), by omega⟩ : Fin (n xi)) = xq :=
    Fin.ext (by dsimp [fXi]; have := xq.isLt; omega)
  rw [hqeq]

/-- **Theorem 14 (`thm:k+1`, Tight `(k + 1)`-Letter Lower Bound for `nᵢ ≥ 3`):** For `k ≥ 2` and
all `nᵢ ≥ 3`, every finite DFA recognizing `kConcat (fun i => rs59Lang (thm14WitnessDFA k n hn i))`
requires at least `#τₖ(n)` states, matching the upper bound `thm6_mathlib_dfa_upper_bound` with
exact equality for `validTupleDFA`. -/
theorem thm14_tight_state_complexity {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 3 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA (Option (Fin k)) Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (thm14WitnessDFA k n hn i))) :
    tauBound hk n ≤ dfaSize D := by
  have hk0 : 0 < k := by omega
  let A := thm14WitnessDFA k n hn
  have hns : ∀ i : Fin k, i.val + 1 < k → (A i).accept (A i).start = false :=
    fun i _ => thm14_accept_start_false n hn i
  have hlb := dfa_lower_bound_of_all_valid_reachable_and_coreachable hk0 A hns
    (thm14_all_valid_reachable hk0 n hn) (thm14_all_singletons_coreachable hk0 n hn) D hD
  have heq := thm6_valid_card_eq_tauBound hk A
    (fun i => by simpa [Fintype.card_fin] using (by have := hn i; omega : 2 ≤ n i))
    (fun i => ⟨n i - 1, Nat.sub_lt (by have := hn i; omega) Nat.zero_lt_one⟩)
    (fun i q => by apply Bool.eq_iff_iff.mpr; simp only [A, thm14WitnessDFA, decide_eq_true_eq, Fin.ext_iff])
    (fun i => fun hEq => by have hval := congrArg Fin.val hEq; change 0 = n i - 1 at hval; have := hn i; omega)
  have htau : tauBound hk (fun i => Fintype.card (Fin (n i))) = tauBound hk n := by
    congr 1; funext i; exact Fintype.card_fin (n i)
  omega

/-! ## Section 3: `(k + 1)`-Letter Tight Witnesses (`Theorem 15`, arbitrary `nᵢ ≥ 2`) -/

/-- Index parity class `I` for Theorem 15 (`thm:aj_dvojky`): in 0-based `Fin k`, `i < k - 1`
has `i.val % 2 = (k - 1) % 2` (matching 1-based `(i + 1) % 2 = k % 2`). -/
def thm15InI (k : ℕ) (i : Fin k) : Bool :=
  decide (i.val < k - 1 ∧ i.val % 2 = (k - 1) % 2)

/-- The `(k + 1)`-letter witness DFA `Aᵢ` from Theorem 15 (`thm:aj_dvojky`) for arbitrary
`k ≥ 2` and `nᵢ ≥ 2` (including two-state automata). -/
def thm15WitnessDFA (k : ℕ) (_hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (i : Fin k) :
    RS59DFA (Fin (n i)) (Option (Fin k)) where
  start := ⟨0, by have := hn i; omega⟩
  step := fun q a =>
    if i.val < k - 1 then
      match a with
      | some r =>
        if r.val = k - 1 then
          if thm15InI k i then finStepClamp (n i) (by have := hn i; omega) q else q
        else if r = i then finCycleStep (n i) (by have := hn i; omega) q else q
      | none =>
        if !thm15InI k i then finStepClamp (n i) (by have := hn i; omega) q else q
    else
      match a with
      | some r => if r.val = k - 1 then finStepClamp (n i) (by have := hn i; omega) q else q
      | none => finCycleStep (n i) (by have := hn i; omega) q
  accept := fun q => decide (q.val = n i - 1)

/-- Start state `0` is non-accepting in `thm15WitnessDFA` whenever `2 ≤ n i`. -/
theorem thm15_accept_start_false {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (i : Fin k) :
    (thm15WitnessDFA k hk n hn i).accept (thm15WitnessDFA k hk n hn i).start = false := by
  have := hn i
  simp [thm15WitnessDFA, decide_eq_false_iff_not]
  omega

/-- For `r.val < k - 1` and `j ≠ r`, `some r` acts as the identity on `thm15WitnessDFA ... j`. -/
@[simp] theorem thm15_step_some_lt_ne {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    {j r : Fin k} (hr : r.val < k - 1) (hne : j ≠ r) (q : Fin (n j)) :
    (thm15WitnessDFA k hk n hn j).step q (some r) = q := by
  have hrne : r.val ≠ k - 1 := by omega
  simp only [thm15WitnessDFA, hrne, ↓reduceIte, hne.symm]
  split_ifs <;> rfl

/-- For `r.val < k - 1`, `some r` acts as `finCycleStep` on `thm15WitnessDFA ... r`. -/
@[simp] theorem thm15_step_some_lt_self {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    {r : Fin k} (hr : r.val < k - 1) (q : Fin (n r)) :
    (thm15WitnessDFA k hk n hn r).step q (some r) =
      finCycleStep (n r) (by have := hn r; omega) q := by
  have hrne : r.val ≠ k - 1 := by omega
  simp [thm15WitnessDFA, hr, hrne]

/-- Componentwise characterization of one step on `some r` (`r.val < k - 1`) in
`concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)`. -/
private theorem thm15_step_some_lt_components {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (r : Fin k) (hr : r.val < k - 1) (T : ConcatTuple (fun i => Fin (n i)))
    (hT : IsValidTuple hk0 (thm15WitnessDFA k hk n hn) T)
    (hprev : ∀ (m : ℕ) (hm : m + 1 < k), m + 1 = r.val →
      ¬ ∃ q ∈ T ⟨m, Nat.lt_of_succ_lt hm⟩,
        (thm15WitnessDFA k hk n hn ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true) :
    let U := (concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)).step T (some r)
    (∀ (m : ℕ) (hm : m < k), m < r.val → U ⟨m, hm⟩ = T ⟨m, hm⟩) ∧
    (U r = (T r).image (finCycleStep (n r) (by have := hn r; omega))) ∧
    (∀ hr1 : r.val + 1 < k,
      U ⟨r.val + 1, hr1⟩ =
        if ∃ q ∈ (T r).image (finCycleStep (n r) (by have := hn r; omega)),
            (thm15WitnessDFA k hk n hn r).accept q = true then
          insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩))
            (T ⟨r.val + 1, hr1⟩)
        else T ⟨r.val + 1, hr1⟩) ∧
    (∀ (m : ℕ) (hm : m < k), r.val + 1 < m → U ⟨m, hm⟩ = T ⟨m, hm⟩) := by
  let A := thm15WitnessDFA k hk n hn; intro U
  have hlt : ∀ (m : ℕ) (hm : m < k), m < r.val → U ⟨m, hm⟩ = T ⟨m, hm⟩ := by
    intro m hm hmr; induction m with
    | zero =>
      change (concatSubsetDFA hk0 A).step T (some r) ⟨0, hm⟩ = T ⟨0, hm⟩
      rw [concatSubsetDFA_step_apply, epsPropagate_apply_zero]
      have hne : (⟨0, hm⟩ : Fin k) ≠ r := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [A, thm15_step_some_lt_ne hk n hn hr hne]
    | succ m ih =>
      have hmm : m < k := Nat.lt_of_succ_lt hm; have ih' := ih hmm (by omega)
      change concatStepTuple A T (some r) ⟨m + 1, hm⟩ = T ⟨m + 1, hm⟩; rw [concatStepTuple_succ_apply]
      have hne : (⟨m + 1, hm⟩ : Fin k) ≠ r := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
      have himg : (T ⟨m + 1, hm⟩).image (fun q => (A ⟨m + 1, hm⟩).step q (some r)) = T ⟨m + 1, hm⟩ := by
        simp [A, thm15_step_some_lt_ne hk n hn hr hne]
      rw [himg]; have hu : concatStepTuple A T (some r) ⟨m, hmm⟩ = U ⟨m, hmm⟩ := rfl; rw [hu, ih']
      split_ifs with hacc <;> [exact Finset.insert_eq_self.mpr (hT.accept_next hm hacc); rfl]
  have hr_eq : U r = (T r).image (finCycleStep (n r) (by have := hn r; omega)) := by
    rcases r with ⟨rval, hrlt⟩; dsimp at hr; cases rval with
    | zero =>
      change (concatSubsetDFA hk0 A).step T (some ⟨0, hrlt⟩) ⟨0, hrlt⟩ = _
      rw [concatSubsetDFA_step_apply, epsPropagate_apply_zero]; congr 1; funext q
      exact thm15_step_some_lt_self hk n hn hr q
    | succ m =>
      have hmm : m < k := Nat.lt_of_succ_lt hrlt
      have hprev_eq : U ⟨m, hmm⟩ = T ⟨m, hmm⟩ := hlt m hmm (by dsimp; omega)
      change concatStepTuple A T (some ⟨m + 1, hrlt⟩) ⟨m + 1, hrlt⟩ = _; rw [concatStepTuple_succ_apply]
      have hnotacc : ¬ ∃ q ∈ concatStepTuple A T (some ⟨m + 1, hrlt⟩) ⟨m, hmm⟩,
          (A ⟨m, hmm⟩).accept q = true := by
        have hu : concatStepTuple A T (some ⟨m + 1, hrlt⟩) ⟨m, hmm⟩ = U ⟨m, hmm⟩ := rfl
        rw [hu, hprev_eq]; exact hprev m hrlt rfl
      simp only [hnotacc, ↓reduceIte]; congr 1; funext q; exact thm15_step_some_lt_self hk n hn hr q
  have hr1_eq : ∀ hr1 : r.val + 1 < k, U ⟨r.val + 1, hr1⟩ =
        if ∃ q ∈ (T r).image (finCycleStep (n r) (by have := hn r; omega)),
            (thm15WitnessDFA k hk n hn r).accept q = true then
          insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩)) (T ⟨r.val + 1, hr1⟩)
        else T ⟨r.val + 1, hr1⟩ := by
    intro hr1; change concatStepTuple A T (some r) ⟨r.val + 1, hr1⟩ = _; rw [concatStepTuple_succ_apply]
    have hne : (⟨r.val + 1, hr1⟩ : Fin k) ≠ r := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
    have himg : (T ⟨r.val + 1, hr1⟩).image (fun q => (A ⟨r.val + 1, hr1⟩).step q (some r)) =
        T ⟨r.val + 1, hr1⟩ := by simp [A, thm15_step_some_lt_ne hk n hn hr hne]
    rw [himg]; have hprevr : concatStepTuple A T (some r) ⟨r.val, Nat.lt_of_succ_lt hr1⟩ = U r := rfl
    rw [hprevr, hr_eq]; split_ifs <;> rfl
  have hgt : ∀ (m : ℕ) (hm : m < k), r.val + 1 < m → U ⟨m, hm⟩ = T ⟨m, hm⟩ := by
    intro m hm hmr; induction m with
    | zero => omega
    | succ m ih =>
      have hmm : m < k := Nat.lt_of_succ_lt hm
      have hne : (⟨m + 1, hm⟩ : Fin k) ≠ r := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
      change concatStepTuple A T (some r) ⟨m + 1, hm⟩ = T ⟨m + 1, hm⟩; rw [concatStepTuple_succ_apply]
      have himg : (T ⟨m + 1, hm⟩).image (fun q => (A ⟨m + 1, hm⟩).step q (some r)) =
          T ⟨m + 1, hm⟩ := by simp [A, thm15_step_some_lt_ne hk n hn hr hne]
      rw [himg]
      have hprev_eq_acc : (∃ q ∈ concatStepTuple A T (some r) ⟨m, hmm⟩, (A ⟨m, hmm⟩).accept q = true) ↔
          (∃ q ∈ T ⟨m, hmm⟩, (A ⟨m, hmm⟩).accept q = true) := by
        by_cases hm1 : m = r.val + 1
        · subst hm1
          have hr_m : concatStepTuple A T (some r) ⟨r.val + 1, hmm⟩ = U ⟨r.val + 1, hmm⟩ := rfl
          rw [hr_m, hr1_eq hmm]
          split_ifs
          · have hm2 := hn ⟨r.val + 1, hmm⟩
            constructor
            · rintro ⟨q, hq, hacc⟩
              rw [Finset.mem_insert] at hq
              rcases hq with rfl | hq
              · exfalso
                simp only [A, thm15WitnessDFA, decide_eq_true_eq] at hacc
                omega
              · exact ⟨q, hq, hacc⟩
            · rintro ⟨q, hq, hacc⟩
              exact ⟨q, Finset.mem_insert_of_mem hq, hacc⟩
          · rfl
        · have ih' := ih hmm (by omega)
          have hr_m : concatStepTuple A T (some r) ⟨m, hmm⟩ = U ⟨m, hmm⟩ := rfl
          rw [hr_m, ih']
      split_ifs with hacc
      · exact Finset.insert_eq_self.mpr (hT.accept_next hm (hprev_eq_acc.mp hacc))
      · rfl
  exact ⟨hlt, hr_eq, hr1_eq, hgt⟩

/-- Iterating `some r` (`r.val < k - 1`) `t` times from `{q₀}` with `q₀.val + t ≤ n r`:
component `r` becomes `{⟨(q₀.val + t) % n r, _⟩}`, `r + 1` stays `T (r + 1)` while `q₀.val + t < n r - 1`
and becomes `insert 0 (T (r + 1))` when `n r - 1 ≤ q₀.val + t`, and all other components remain fixed. -/
private theorem thm15_eval_replicate_some_lt {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (r : Fin k) (hr : r.val < k - 1) (T : ConcatTuple (fun i => Fin (n i)))
    (hT : IsValidTuple hk0 (thm15WitnessDFA k hk n hn) T)
    (q₀ : Fin (n r)) (hTr : T r = {q₀})
    (hprev : ∀ (m : ℕ) (hm : m < k), m < r.val →
      ¬ ∃ q ∈ T ⟨m, hm⟩, (thm15WitnessDFA k hk n hn ⟨m, hm⟩).accept q = true)
    (t : ℕ) (ht : q₀.val + t ≤ n r) :
    let T' := (concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)).evalFrom T
      (List.replicate t (some r))
    (∀ j : Fin k, j.val < r.val → T' j = T j) ∧
    (T' r = {⟨(q₀.val + t) % n r, Nat.mod_lt _ (by have := hn r; omega)⟩}) ∧
    (∀ hr1 : r.val + 1 < k,
      (q₀.val + t < n r - 1 → T' ⟨r.val + 1, hr1⟩ = T ⟨r.val + 1, hr1⟩) ∧
      (n r - 1 ≤ q₀.val + t → q₀.val < n r - 1 → T' ⟨r.val + 1, hr1⟩ =
        insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩))
          (T ⟨r.val + 1, hr1⟩)) ∧
      ((⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩)) ∈
          T ⟨r.val + 1, hr1⟩ →
        T' ⟨r.val + 1, hr1⟩ = T ⟨r.val + 1, hr1⟩)) ∧
    (∀ j : Fin k, r.val + 1 < j.val → T' j = T j) := by
  let A := thm15WitnessDFA k hk n hn
  have hnr := hn r
  induction t with
  | zero =>
    rw [List.replicate_zero, RS59DFA.evalFrom_nil]
    refine ⟨fun _ _ => rfl, ?_, fun _ => ⟨fun _ => rfl, fun h1 h2 => by omega, fun _ => rfl⟩,
      fun _ _ => rfl⟩
    rw [hTr]; congr 1; ext; simp [Nat.mod_eq_of_lt q₀.isLt]
  | succ t ih =>
    have ht' : q₀.val + t ≤ n r := by omega
    obtain ⟨ih_lt, ih_r, ih_r1, ih_gt⟩ := ih ht'
    rw [list_replicate_succ_append, RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
    set Tt := (concatSubsetDFA hk0 A).evalFrom T (List.replicate t (some r))
    have hTt_valid : IsValidTuple hk0 A Tt := concatSubsetDFA_evalFrom_valid hk0 A _ T hT
    have hTt_prev : ∀ (m : ℕ) (hm : m + 1 < k), m + 1 = r.val →
        ¬ ∃ q ∈ Tt ⟨m, Nat.lt_of_succ_lt hm⟩, (A ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true := by
      intro m hm hmr
      rw [ih_lt _ (by dsimp; omega)]
      exact hprev m (Nat.lt_of_succ_lt hm) (by omega)
    have hstep := thm15_step_some_lt_components hk hk0 n hn r hr Tt hTt_valid hTt_prev
    dsimp only at hstep
    obtain ⟨hs_lt, hs_r, hs_r1, hs_gt⟩ := hstep
    have himg : (Tt r).image (finCycleStep (n r) (by omega)) =
        {⟨(q₀.val + (t + 1)) % n r, Nat.mod_lt _ (by omega)⟩} := by
      rw [ih_r, Finset.image_singleton]
      congr 1; ext; simp [finCycleStep, Nat.add_assoc]
    refine ⟨fun j hj => (hs_lt j.val j.isLt hj).trans (ih_lt j hj), hs_r.trans himg, ?_,
      fun j hj => (hs_gt j.val j.isLt hj).trans (ih_gt j hj)⟩
    intro hr1
    refine ⟨?_, ?_, ?_⟩
    · intro hlt1
      have hPrev : Tt ⟨r.val + 1, hr1⟩ = T ⟨r.val + 1, hr1⟩ := (ih_r1 hr1).1 (by omega)
      rw [hs_r1 hr1, himg, hPrev]
      have hnot : ¬ ∃ q ∈ ({⟨(q₀.val + (t + 1)) % n r, Nat.mod_lt _ (by omega)⟩} :
          Finset (Fin (n r))), (thm15WitnessDFA k hk n hn r).accept q = true := by
        rintro ⟨q, hq, hqa⟩
        rw [Finset.mem_singleton] at hq; subst hq
        simp only [thm15WitnessDFA, decide_eq_true_eq] at hqa
        rw [Nat.mod_eq_of_lt (by omega)] at hqa
        omega
      simp only [hnot, ↓reduceIte]
    · intro hge hqlt
      rcases Nat.eq_or_lt_of_le hge with hhit | hpost
      · have hPrev : Tt ⟨r.val + 1, hr1⟩ = T ⟨r.val + 1, hr1⟩ := (ih_r1 hr1).1 (by omega)
        rw [hs_r1 hr1, himg, hPrev]
        have hyes : ∃ q ∈ ({⟨(q₀.val + (t + 1)) % n r, Nat.mod_lt _ (by omega)⟩} :
            Finset (Fin (n r))), (thm15WitnessDFA k hk n hn r).accept q = true := by
          refine ⟨_, Finset.mem_singleton_self _, ?_⟩
          simp only [thm15WitnessDFA, decide_eq_true_eq]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [hyes, ↓reduceIte]
      · have hPrev : Tt ⟨r.val + 1, hr1⟩ =
            insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩))
              (T ⟨r.val + 1, hr1⟩) :=
          (ih_r1 hr1).2.1 (by omega) hqlt
        rw [hs_r1 hr1, hPrev]
        split_ifs
        · rw [Finset.insert_idem]
        · rfl
    · intro h0mem
      have hPrev : Tt ⟨r.val + 1, hr1⟩ = T ⟨r.val + 1, hr1⟩ := (ih_r1 hr1).2.2 h0mem
      rw [hs_r1 hr1, hPrev]
      split_ifs
      · exact Finset.insert_eq_self.mpr h0mem
      · rfl

/-- Reset word for `thm15WitnessDFA`: iterating `some r` (`r.val < k - 1`) `n r` times from `T r = {0}`
inserts `0` into `T (r + 1)` and preserves every other component. -/
private theorem thm15_eval_reset_lt {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (r : Fin k) (hr : r.val < k - 1)
    (T : ConcatTuple (fun i => Fin (n i)))
    (hT : IsValidTuple hk0 (thm15WitnessDFA k hk n hn) T)
    (hTr : T r = {⟨0, by have := hn r; omega⟩})
    (hprev : ∀ (m : ℕ) (hm : m < k), m < r.val →
      ¬ ∃ q ∈ T ⟨m, hm⟩, (thm15WitnessDFA k hk n hn ⟨m, hm⟩).accept q = true) :
    let T' := (concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)).evalFrom T
      (List.replicate (n r) (some r))
    (∀ j : Fin k, j.val ≠ r.val + 1 → T' j = T j) ∧
    (∀ hr1 : r.val + 1 < k, T' ⟨r.val + 1, hr1⟩ =
      insert (⟨0, by have := hn ⟨r.val + 1, hr1⟩; omega⟩ : Fin (n ⟨r.val + 1, hr1⟩))
        (T ⟨r.val + 1, hr1⟩)) := by
  have hnr := hn r
  have hev := thm15_eval_replicate_some_lt hk hk0 n hn r hr T hT ⟨0, by omega⟩ hTr hprev (n r) (by simp)
  dsimp only at hev; obtain ⟨hlt, hr_eq, h_r1, hgt⟩ := hev
  refine ⟨fun j hj => ?_, fun hr1 => (h_r1 hr1).2.1 (by omega) (by omega)⟩
  rcases lt_trichotomy j.val r.val with h1 | h2 | h3
  · exact hlt j h1
  · have hjr : j = r := Fin.ext h2; subst hjr; rw [hr_eq, hTr]; congr 1; exact Fin.ext (by simp [Nat.mod_self])
  · exact hgt j (by omega)

/-- Balancing word `u = ∏_{r ∈ I} aᵣ^{nᵣ - 1}` returning components in `I` from `{1}` back to `{0}`
after reading `a_k` (`some ⟨k - 1, _⟩`). -/
def thm15RepairWord (k : ℕ) (n : Fin k → ℕ) (m : ℕ) : List (Option (Fin k)) :=
  match m with
  | 0 => []
  | m' + 1 =>
    if hm : m' < k then
      if thm15InI k ⟨m', hm⟩ then
        thm15RepairWord k n m' ++ List.replicate (n ⟨m', hm⟩ - 1) (some ⟨m', hm⟩)
      else thm15RepairWord k n m'
    else thm15RepairWord k n m'

/-- Helper: reading `thm15RepairWord k n m` restores every `j < m` with `j ∈ I` from `{1}` to `{0}`,
while keeping `j ∉ I` at `{0}`, `j ≥ m` (`j ∈ I`) at `{1}`, and component `k - 1` fixed. -/
private theorem thm15_eval_repairWord {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i)))
    (hT : IsValidTuple hk0 (thm15WitnessDFA k hk n hn) T)
    (hI_pre : ∀ j : Fin k, thm15InI k j = true → T j = {⟨1, by have := hn j; omega⟩})
    (hJ_pre : ∀ j : Fin k, j.val < k - 1 → thm15InI k j = false →
      T j = {⟨0, by have := hn j; omega⟩})
    (m : ℕ) (hm : m ≤ k - 1) :
    let T' := (concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)).evalFrom T (thm15RepairWord k n m)
    (∀ j : Fin k, j.val < k - 1 →
      ((j.val < m ∨ thm15InI k j = false) → T' j = {⟨0, by have := hn j; omega⟩}) ∧
      (m ≤ j.val → thm15InI k j = true → T' j = {⟨1, by have := hn j; omega⟩})) ∧
    (T' ⟨k - 1, by omega⟩ = T ⟨k - 1, by omega⟩) := by
  let A := thm15WitnessDFA k hk n hn; induction m with
  | zero =>
    refine ⟨fun j hj => ⟨fun h => ?_, fun _ hI => hI_pre j hI⟩, rfl⟩
    exact h.elim (fun hlt => absurd hlt (Nat.not_lt_zero _)) (hJ_pre j hj)
  | succ m' ih =>
    have hm' : m' ≤ k - 1 := (by omega); obtain ⟨ih_lt, ih_last⟩ := ih hm'; have hm'_k : m' < k := by omega
    simp only [thm15RepairWord, hm'_k, ↓reduceDIte]
    set Tm := (concatSubsetDFA hk0 A).evalFrom T (thm15RepairWord k n m')
    have hTm_valid : IsValidTuple hk0 A Tm := concatSubsetDFA_evalFrom_valid hk0 A _ T hT
    by_cases hI : thm15InI k ⟨m', hm'_k⟩ = true
    · simp only [hI, ↓reduceIte, RS59DFA.evalFrom_append]
      have hm'_lt : m' < k - 1 := by have hp := hI; simp only [thm15InI, decide_eq_true_eq] at hp; exact hp.1
      have hprev : ∀ (p : ℕ) (hp : p < k), p < m' → ¬ ∃ q ∈ Tm ⟨p, hp⟩, (A ⟨p, hp⟩).accept q = true := by
        intro p hp hpm ⟨q, hq, hqa⟩
        rw [(ih_lt ⟨p, hp⟩ (by dsimp; omega)).1 (Or.inl hpm), Finset.mem_singleton] at hq; subst hq
        exact Bool.false_ne_true ((thm15_accept_start_false hk n hn ⟨p, hp⟩).symm.trans hqa)
      have hrep := thm15_eval_replicate_some_lt hk hk0 n hn ⟨m', hm'_k⟩ hm'_lt Tm hTm_valid
        ⟨1, by have := hn ⟨m', hm'_k⟩; omega⟩ ((ih_lt ⟨m', hm'_k⟩ hm'_lt).2 (le_refl _) hI)
        hprev (n ⟨m', hm'_k⟩ - 1) (by dsimp; have := hn ⟨m', hm'_k⟩; omega)
      dsimp only at hrep; obtain ⟨hl, hm_eq, hm_succ, hg⟩ := hrep
      refine ⟨fun j hj => ?_, ?_⟩
      · refine ⟨fun h => ?_, fun hle hIj => ?_⟩
        · rcases lt_trichotomy j.val m' with h1 | h2 | h3
          · exact (hl j h1).trans ((ih_lt j hj).1 (Or.inl h1))
          · have hj' : j = ⟨m', hm'_k⟩ := Fin.ext h2; subst hj'; rw [hm_eq]
            have hnr := hn ⟨m', hm'_k⟩
            have hmod : (1 + (n ⟨m', hm'_k⟩ - 1)) % n ⟨m', hm'_k⟩ = 0 := by
              rw [show 1 + (n ⟨m', hm'_k⟩ - 1) = n ⟨m', hm'_k⟩ by omega, Nat.mod_self]
            congr 1; exact Fin.ext hmod
          · by_cases hs : j.val = m' + 1
            · have hm1_k : m' + 1 < k := (by omega); have hj' : j = ⟨m' + 1, hm1_k⟩ := Fin.ext hs; subst hj'
              have hnotI : thm15InI k ⟨m' + 1, hm1_k⟩ = false := by
                have hp := hI
                simp only [thm15InI, decide_eq_true_eq, decide_eq_false_iff_not, not_and] at hp ⊢
                intro _
                have hp2 := hp.2
                omega
              have hTm0 := (ih_lt ⟨m' + 1, hm1_k⟩ hj).1 (Or.inr hnotI)
              rw [(hm_succ hm1_k).2.2 (by rw [hTm0]; exact Finset.mem_singleton_self _), hTm0]
            · rw [hg j (by omega)]
              have hF : thm15InI k j = false := by
                rcases h with hlt | hF
                · omega
                · exact hF
              exact (ih_lt j hj).1 (Or.inr hF)
        · have hjgt : m' < j.val := by omega
          have hjgt1 : m' + 1 < j.val ∨ j.val = m' + 1 := by omega
          rcases hjgt1 with hjg | hs
          · rw [hg j (by omega)]
            exact (ih_lt j hj).2 (by omega) hIj
          · exfalso
            have hp := hI
            simp only [thm15InI, decide_eq_true_eq] at hp hIj
            omega
      · have hm1_lt : m' + 1 < k - 1 := by
          have hp := hI
          simp only [thm15InI, decide_eq_true_eq] at hp
          have : (m' + 1) % 2 ≠ (k - 1) % 2 := by omega
          omega
        rw [hg ⟨k - 1, by omega⟩ (by dsimp; omega), ih_last]
    · have hIf : thm15InI k ⟨m', hm'_k⟩ = false := Bool.eq_false_iff.mpr hI
      simp only [hI, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun j hj => ⟨fun h => ?_, fun hle hIj => (ih_lt j hj).2 (by omega) hIj⟩, ih_last⟩
      rcases h with hlt | hF
      · by_cases hjm : j.val = m'
        · have hj' : j = ⟨m', hm'_k⟩ := Fin.ext hjm
          subst hj'
          exact (ih_lt ⟨m', hm'_k⟩ hj).1 (Or.inr hIf)
        · exact (ih_lt j hj).1 (Or.inl (by omega))
      · exact (ih_lt j hj).1 (Or.inr hF)

/-- Shift step on component `k - 1` using `[some ⟨k - 1, _⟩] ++ thm15RepairWord k n (k - 1)`:
advances component `k - 1` by `finStepClamp` while restoring all components `< k - 1` to `{0}`. -/
private theorem thm15_eval_shift_last {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i)))
    (S₀ : Finset (Fin (n ⟨k - 1, by omega⟩)))
    (hT : IsValidTuple hk0 (thm15WitnessDFA k hk n hn) T)
    (hprev : ∀ j : Fin k, j.val < k - 1 → T j = {⟨0, by have := hn j; omega⟩})
    (hTi : T ⟨k - 1, by omega⟩ = S₀)
    (_hbound : ∀ q ∈ S₀, q.val + 1 < n ⟨k - 1, by omega⟩) :
    let shiftWord := [some (⟨k - 1, by omega⟩ : Fin k)] ++ thm15RepairWord k n (k - 1)
    (concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)).evalFrom T shiftWord ⟨k - 1, by omega⟩ =
      S₀.image (finStepClamp (n ⟨k - 1, by omega⟩) (by have := hn ⟨k - 1, by omega⟩; omega)) ∧
    (∀ j : Fin k, j ≠ ⟨k - 1, by omega⟩ →
      (concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)).evalFrom T shiftWord j = T j) := by
  let A := thm15WitnessDFA k hk n hn; let ak : Fin k := ⟨k - 1, by omega⟩; dsimp only
  rw [RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
  set T₁ := (concatSubsetDFA hk0 A).step T (some ak)
  have hT₁_valid : IsValidTuple hk0 A T₁ := concatStepTuple_valid hk0 A hT (some ak)
  have hT₁_lt : ∀ (m : ℕ) (hm : m < k), m < k - 1 → T₁ ⟨m, hm⟩ =
        if thm15InI k ⟨m, hm⟩ then {⟨1, by have := hn ⟨m, hm⟩; omega⟩}
        else {⟨0, by have := hn ⟨m, hm⟩; omega⟩} := by
    intro m hm hmm; induction m with
    | zero =>
      change (concatSubsetDFA hk0 A).step T (some ak) ⟨0, hm⟩ = _
      rw [concatSubsetDFA_step_apply, epsPropagate_apply_zero, hprev ⟨0, hm⟩ hmm, Finset.image_singleton]
      have h0v : (⟨0, hm⟩ : Fin k).val < k - 1 := hmm; have hakv : ak.val = k - 1 := rfl
      simp only [A, thm15WitnessDFA, h0v, hakv, ↓reduceIte]; split_ifs with hI
      · have h0lt := hn ⟨0, hm⟩; congr 1; ext; simp [finStepClamp, show (0 : ℕ) + 1 < n ⟨0, hm⟩ by omega]
      · rfl
    | succ m ih =>
      have hmm' : m < k := Nat.lt_of_succ_lt hm; have ih' := ih hmm' (by omega)
      change concatStepTuple A T (some ak) ⟨m + 1, hm⟩ = _
      rw [concatStepTuple_succ_apply, hprev ⟨m + 1, hm⟩ hmm, Finset.image_singleton]
      have hstep_m1 : (A ⟨m + 1, hm⟩).step ⟨0, by have := hn ⟨m + 1, hm⟩; omega⟩ (some ak) =
          if thm15InI k ⟨m + 1, hm⟩ then ⟨1, by have := hn ⟨m + 1, hm⟩; omega⟩
          else ⟨0, by have := hn ⟨m + 1, hm⟩; omega⟩ := by
        have hm1v : (⟨m + 1, hm⟩ : Fin k).val < k - 1 := hmm; have hakv : ak.val = k - 1 := rfl
        simp only [A, thm15WitnessDFA, hm1v, hakv, ↓reduceIte]; split_ifs with hI
        · have h0lt := hn ⟨m + 1, hm⟩; ext; simp [finStepClamp, show (0 : ℕ) + 1 < n ⟨m + 1, hm⟩ by omega]
        · rfl
      rw [hstep_m1]; have hu : concatStepTuple A T (some ak) ⟨m, hmm'⟩ = T₁ ⟨m, hmm'⟩ := rfl; rw [hu, ih']
      by_cases hIm : thm15InI k ⟨m, hmm'⟩ = true
      · by_cases hIm1 : thm15InI k ⟨m + 1, hm⟩ = true
        · exfalso; simp only [thm15InI, decide_eq_true_eq] at hIm hIm1; omega
        · have hIm1f : thm15InI k ⟨m + 1, hm⟩ = false := Bool.eq_false_iff.mpr hIm1
          simp only [hIm, hIm1f, ↓reduceIte, Bool.false_eq_true]
          split_ifs <;> [exact Finset.insert_eq_self.mpr (Finset.mem_singleton_self _); rfl]
      · have hImf : thm15InI k ⟨m, hmm'⟩ = false := Bool.eq_false_iff.mpr hIm
        have hno : ¬ ∃ q ∈ ({⟨0, by have := hn ⟨m, hmm'⟩; omega⟩} : Finset (Fin (n ⟨m, hmm'⟩))),
            (A ⟨m, hmm'⟩).accept q = true := by
          rintro ⟨q, hq, hqa⟩; rw [Finset.mem_singleton] at hq; subst hq
          exact Bool.false_ne_true ((thm15_accept_start_false hk n hn ⟨m, hmm'⟩).symm.trans hqa)
        simp only [hImf, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (fun h => absurd h hno)]
        by_cases hc : thm15InI k ⟨m + 1, hm⟩ = true <;> simp [hc]
  have hT₁_last : T₁ ak = S₀.image (finStepClamp (n ak) (by have := hn ak; omega)) := by
    have hgen_last : ∀ (i : Fin k), i.val = k - 1 → T₁ i = (T i).image (fun q => (A i).step q (some ak)) := by
      intro i hi; rcases i with ⟨iv, ilt⟩; cases iv with
      | zero => dsimp at hi; omega
      | succ m =>
        have hmm : m < k := Nat.lt_of_succ_lt ilt; have hm_lt : m < k - 1 := by dsimp at hi; omega
        have hprev_eq : T₁ ⟨m, hmm⟩ = {⟨0, by have := hn ⟨m, hmm⟩; omega⟩} := by
          have hf : thm15InI k ⟨m, hmm⟩ = false := by
            simp only [thm15InI, decide_eq_false_iff_not, not_and]; intro _; dsimp at hi; omega
          rw [hT₁_lt m hmm hm_lt, hf]; simp
        change concatStepTuple A T (some ak) ⟨m + 1, ilt⟩ = _; rw [concatStepTuple_succ_apply]
        have hno : ¬ ∃ q ∈ concatStepTuple A T (some ak) ⟨m, hmm⟩, (A ⟨m, hmm⟩).accept q = true := by
          have hu : concatStepTuple A T (some ak) ⟨m, hmm⟩ = T₁ ⟨m, hmm⟩ := rfl; rw [hu, hprev_eq]
          rintro ⟨q, hq, hqa⟩; rw [Finset.mem_singleton] at hq; subst hq
          exact Bool.false_ne_true ((thm15_accept_start_false hk n hn ⟨m, hmm⟩).symm.trans hqa)
        simp only [hno, ↓reduceIte]
    rw [hgen_last ak rfl, hTi]; apply Finset.image_congr
    intro q _
    simp only [A, thm15WitnessDFA, ak]
    have hlt : ¬ (k - 1 < k - 1) := lt_irrefl _
    simp only [hlt, ↓reduceIte]
  have hrep := thm15_eval_repairWord hk hk0 n hn T₁ hT₁_valid
    (fun j hI => by
      have hj : j.val < k - 1 := by
        simp only [thm15InI, decide_eq_true_eq] at hI; exact hI.1
      rw [hT₁_lt j.val j.isLt hj, hI]; rfl)
    (fun j hj hF => by rw [hT₁_lt j.val j.isLt hj, hF]; rfl)
    (k - 1) (le_refl _)
  dsimp only at hrep
  refine ⟨hrep.2.trans hT₁_last, fun j hj => ?_⟩
  have hjl : j.val < k - 1 := by
    have : j.val ≠ k - 1 := fun h => hj (Fin.ext h)
    omega
  rw [(hrep.1 j hjl).1 (Or.inl hjl), hprev j hjl]

/-- Prefix word for `thm15WitnessDFA` (`0..ℓ` set to `{0}`). -/
def thm15PrefixWord (k : ℕ) (n : Fin k → ℕ) (ℓ : ℕ) : List (Option (Fin k)) :=
  (List.range ℓ).flatMap (fun r => if hr : r < k then List.replicate (n ⟨r, hr⟩) (some ⟨r, hr⟩) else [])

/-- Specification of `thm15PrefixWord` for `ℓ < k` (including `ℓ = k - 1`). -/
private theorem thm15_eval_prefixWord {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (ℓ : ℕ) (hℓ : ℓ < k) :
    let T := (concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)).eval (thm15PrefixWord k n ℓ)
    (∀ j : Fin k, j.val ≤ ℓ → T j = {⟨0, by have := hn j; omega⟩}) ∧
    (∀ j : Fin k, ℓ < j.val → T j = ∅) := by
  let A := thm15WitnessDFA k hk n hn
  induction ℓ with
  | zero =>
    simp only [thm15PrefixWord, List.range_zero, List.flatMap_nil, RS59DFA.eval, RS59DFA.evalFrom_nil]
    have h0 : (concatSubsetDFA hk0 A).start ⟨0, hk0⟩ = {⟨0, by have := hn ⟨0, hk0⟩; omega⟩} := by
      change concatInitTuple hk0 A ⟨0, hk0⟩ = _; rw [concatInitTuple, epsPropagate_apply_zero]; rfl
    have hgt : ∀ j : Fin k, 0 < j.val → (concatSubsetDFA hk0 A).start j = ∅ := by
      have h1_empty : ∀ h1 : 1 < k, (concatSubsetDFA hk0 A).start ⟨1, h1⟩ = ∅ := by
        intro h1
        change concatInitTuple hk0 A ⟨1, h1⟩ = ∅
        unfold concatInitTuple
        rw [epsPropagate_apply_succ, epsPropagate_apply_zero]
        have h3 := hn ⟨0, hk0⟩
        have h0_eq : (⟨0, Nat.lt_of_succ_lt h1⟩ : Fin k) = ⟨0, hk0⟩ := rfl
        have h1_ne : (⟨1, h1⟩ : Fin k) ≠ ⟨0, hk0⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true h0_eq), dite_eq_right_of_eq_false (eq_false h1_ne)]
        apply ite_eq_right
        rintro ⟨q, hq, hqa⟩
        rw [Finset.mem_singleton] at hq; subst hq
        simp only [A, thm15WitnessDFA, decide_eq_true_eq] at hqa
        omega
      intro j hj
      rcases j with ⟨jval, hjlt⟩
      dsimp at hj
      induction jval with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => exact h1_empty hjlt
        | succ m' =>
          exact (concatInitTuple_valid hk0 A).empty_next hjlt (ih (Nat.lt_of_succ_lt hjlt) (by omega))
    refine ⟨fun j hj => ?_, fun j hj => hgt j hj⟩
    have hj0 : j = ⟨0, hk0⟩ := Fin.ext (by dsimp; omega)
    rw [hj0]; exact h0
  | succ ℓ ih =>
    have hℓ' : ℓ < k := by omega
    have hℓ_lt : ℓ < k - 1 := by omega
    obtain ⟨ih_le, ih_gt⟩ := ih hℓ'
    have happ : thm15PrefixWord k n (ℓ + 1) =
        thm15PrefixWord k n ℓ ++ List.replicate (n ⟨ℓ, hℓ'⟩) (some ⟨ℓ, hℓ'⟩) := by
      simp [thm15PrefixWord, List.range_succ, hℓ']
    set T0 := (concatSubsetDFA hk0 A).eval (thm15PrefixWord k n ℓ)
    have hT0_valid : IsValidTuple hk0 A T0 := concatSubsetDFA_eval_valid hk0 A _
    have hT0_prev : ∀ (m : ℕ) (hm : m < k), m < ℓ →
        ¬ ∃ q ∈ T0 ⟨m, hm⟩, (A ⟨m, hm⟩).accept q = true := by
      intro m hm hmm ⟨q, hq, hqa⟩
      rw [ih_le ⟨m, hm⟩ (by dsimp; omega), Finset.mem_singleton] at hq
      subst hq
      exact Bool.false_ne_true ((thm15_accept_start_false hk n hn ⟨m, hm⟩).symm.trans hqa)
    have hres := thm15_eval_reset_lt hk hk0 n hn ⟨ℓ, hℓ'⟩ hℓ_lt T0 hT0_valid
      (ih_le ⟨ℓ, hℓ'⟩ (le_refl _)) hT0_prev
    dsimp only at hres
    obtain ⟨hfix, hsucc⟩ := hres
    have hev : (concatSubsetDFA hk0 A).eval (thm15PrefixWord k n (ℓ + 1)) =
        (concatSubsetDFA hk0 A).evalFrom T0 (List.replicate (n ⟨ℓ, hℓ'⟩) (some ⟨ℓ, hℓ'⟩)) := by
      rw [happ, RS59DFA.eval, RS59DFA.evalFrom_append]; rfl
    dsimp only; rw [hev]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · by_cases hjl : j.val = ℓ + 1
      · have hj' : j = ⟨ℓ + 1, hℓ⟩ := Fin.ext hjl
        subst hj'
        rw [hsucc hℓ, ih_gt ⟨ℓ + 1, hℓ⟩ (by dsimp; omega)]
        simp
      · rw [hfix j hjl]; exact ih_le j (by omega)
    · have hjl : j.val ≠ ℓ + 1 := by omega
      rw [hfix j hjl]; exact ih_gt j (by omega)

/-- Downward word setting components `m, m - 1, ..., 1` (`m ≤ k - 2`) in `thm15WitnessDFA`. -/
def thm15DownwardWord (k : ℕ) (n : Fin k → ℕ)
    (S : ConcatTuple (fun i => Fin (n i))) : ℕ → List (Option (Fin k))
  | 0 => []
  | m + 1 =>
    if hm : m + 1 < k then
      abstractShiftCopyWord
        (List.replicate (n ⟨m, Nat.lt_of_succ_lt hm⟩) (some ⟨m, Nat.lt_of_succ_lt hm⟩))
        [some ⟨m + 1, hm⟩]
        (S ⟨m + 1, hm⟩) (n ⟨m + 1, hm⟩) ++
      thm15DownwardWord k n S m
    else []

/-- Specification of `thm15DownwardWord` (`m ≤ k - 2`). -/
private theorem thm15_eval_downwardWord {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (S : ConcatTuple (fun i => Fin (n i))) (hS : IsValidTuple hk0 (thm15WitnessDFA k hk n hn) S)
    (m : ℕ) (hm : m ≤ k - 2)
    (hnonempty : ∀ j : Fin k, 0 < j.val → j.val ≤ m → (S j).Nonempty)
    (T : ConcatTuple (fun i => Fin (n i))) (hT : IsValidTuple hk0 (thm15WitnessDFA k hk n hn) T)
    (hTle : ∀ j : Fin k, j.val ≤ m → T j = {⟨0, by have := hn j; omega⟩})
    (hTgt : ∀ j : Fin k, m < j.val → T j = S j) :
    let T' := (concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)).evalFrom T (thm15DownwardWord k n S m)
    T' ⟨0, hk0⟩ = {⟨0, by have := hn ⟨0, hk0⟩; omega⟩} ∧
    (∀ j : Fin k, 0 < j.val → T' j = S j) := by
  let A := thm15WitnessDFA k hk n hn
  induction m generalizing T with
  | zero =>
    simp only [thm15DownwardWord, RS59DFA.evalFrom_nil]
    exact ⟨hTle ⟨0, hk0⟩ (le_refl 0), fun j hj => hTgt j hj⟩
  | succ m ih =>
    have hm_k : m + 1 < k := by omega
    have hmm : m < k := Nat.lt_of_succ_lt hm_k
    have hm_lt : m < k - 1 := by omega
    simp only [thm15DownwardWord, hm_k, ↓reduceDIte, RS59DFA.evalFrom_append]
    set i : Fin k := ⟨m + 1, hm_k⟩
    set p : Fin k := ⟨m, hmm⟩
    have hi_lt : i.val < k - 1 := by dsimp [i]; omega
    have hstep := lemma13_abstract hk0 A (i := i) (hn i) rfl
      (fun T' => ∀ j : Fin k, j.val < i.val → T' j = {⟨0, by have := hn j; omega⟩})
      (fun T₁ T₂ heq hP j hj => by
        have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
        rw [← heq j hji]; exact hP j hj)
      (List.replicate (n p) (some p)) [some i]
      (fun T' hT' hPT' _ => by
        have hprev : ∀ (r : ℕ) (hr : r < k), r < p.val →
            ¬ ∃ q ∈ T' ⟨r, hr⟩, (A ⟨r, hr⟩).accept q = true := by
          intro r hr hrm ⟨q, hq, hqa⟩
          rw [hPT' ⟨r, hr⟩ (by dsimp [i, p] at *; omega), Finset.mem_singleton] at hq
          subst hq
          exact Bool.false_ne_true ((thm15_accept_start_false hk n hn ⟨r, hr⟩).symm.trans hqa)
        have hres := thm15_eval_reset_lt hk hk0 n hn p hm_lt T' hT'
          (hPT' p (by dsimp [i, p]; omega)) hprev
        dsimp only at hres
        refine ⟨hres.2 hm_k, fun j hj => hres.1 j (fun hEq => hj (Fin.ext hEq))⟩)
      (fun T' S₀ hT' hPT' hTi hb hsafe => by
        have hprev : ∀ (r : ℕ) (hr : r < k), r < i.val →
            ¬ ∃ q ∈ T' ⟨r, hr⟩, (A ⟨r, hr⟩).accept q = true := by
          intro r hr hrm ⟨q, hq, hqa⟩
          rw [hPT' ⟨r, hr⟩ hrm, Finset.mem_singleton] at hq
          subst hq
          exact Bool.false_ne_true ((thm15_accept_start_false hk n hn ⟨r, hr⟩).symm.trans hqa)
        rw [rs59_evalFrom_singleton]
        have hsc := thm15_step_some_lt_components hk hk0 n hn i hi_lt T' hT'
          (fun r hr hri => hprev r (Nat.lt_of_succ_lt hr) (by omega))
        dsimp only at hsc
        obtain ⟨hs_lt, hs_i, hs_i1, hs_gt⟩ := hsc
        have himg_eq : (T' i).image (finCycleStep (n i) (by have := hn i; omega)) =
            S₀.image (finStepClamp (n i) (by have := hn i; omega)) := by
          rw [hTi]
          exact Finset.image_congr (fun q hq => by
            have hq1 := hb q hq
            ext; simp [finCycleStep, finStepClamp, hq1, Nat.mod_eq_of_lt hq1])
        refine ⟨hs_i.trans himg_eq, fun j hj => ?_⟩
        rcases lt_trichotomy j.val i.val with h1 | h2 | h3
        · exact hs_lt j.val j.isLt h1
        · exact absurd (Fin.ext h2) hj
        · by_cases hi1 : j.val = i.val + 1
          · have hij1 : i.val + 1 < k := by rw [← hi1]; exact j.isLt
            have hj' : j = ⟨i.val + 1, hij1⟩ := Fin.ext hi1
            subst hj'
            rw [hs_i1 hij1, himg_eq]
            rcases hsafe with hl | hr
            · split_ifs
              · exact Finset.insert_eq_self.mpr (hl hij1)
              · rfl
            · have hnot : ¬ ∃ q ∈ S₀.image (finStepClamp (n i) (by have := hn i; omega)),
                  (thm15WitnessDFA k hk n hn i).accept q = true := by
                rintro ⟨q, hq, hqa⟩
                rw [Finset.mem_image] at hq
                obtain ⟨q₀, hq₀, rfl⟩ := hq
                have hq1 := hb q₀ hq₀
                have hq2 := hr q₀ hq₀
                simp only [finStepClamp, hq1, ↓reduceDIte, thm15WitnessDFA,
                  decide_eq_true_eq] at hqa
                omega
              simp only [hnot, ↓reduceIte]
          · exact hs_gt j.val j.isLt (by omega))
      (n i) (S i) (hnonempty i (by dsimp [i]; omega) (le_refl _))
      (by simpa [Fintype.card_fin] using Finset.card_le_univ (S i))
      T hT (fun j hj => hTle j (by dsimp [i] at hj; omega))
      (hTle i (le_refl _)) (fun hf hi1 => by
        have hacc : ∃ q ∈ S i, (A i).accept q = true :=
          ⟨_, hf, by simp [A, thm15WitnessDFA]⟩
        have hs0 := hS.accept_next hi1 hacc
        rw [hTgt ⟨i.val + 1, hi1⟩ (by dsimp [i]; omega)]
        exact hs0)
    obtain ⟨h1i, h1o⟩ := hstep
    set T₁ := (concatSubsetDFA hk0 A).evalFrom T _
    have hT₁_valid : IsValidTuple hk0 A T₁ := concatSubsetDFA_evalFrom_valid hk0 A _ T hT
    have hT₁_le : ∀ j : Fin k, j.val ≤ m → T₁ j = {⟨0, by have := hn j; omega⟩} := by
      intro j hj
      have hne : j ≠ i := fun h => by subst h; dsimp [i] at hj; omega
      rw [h1o j hne]; exact hTle j (by omega)
    have hT₁_gt : ∀ j : Fin k, m < j.val → T₁ j = S j := by
      intro j hj
      by_cases hji : j = i
      · subst hji; exact h1i
      · rw [h1o j hji]; exact hTgt j (by
          have : j.val ≠ m + 1 := fun h => hji (Fin.ext (by dsimp [i]; omega))
          omega)
    exact ih (by omega) (fun j h0 hj => hnonempty j h0 (by omega)) T₁ hT₁_valid hT₁_le hT₁_gt

/-- Every valid tuple is reachable in `concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)`. -/
theorem thm15_all_valid_reachable {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (S : {S : ConcatTuple (fun i => Fin (n i)) //
      IsValidTuple hk0 (thm15WitnessDFA k hk n hn) S}) :
    ∃ w : List (Option (Fin k)),
      (concatSubsetDFA hk0 (thm15WitnessDFA k hk n hn)).eval w = S.1 := by
  let A := thm15WitnessDFA k hk n hn
  obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp S.2.head_card; have hq0_lt : q₀.val < n ⟨0, hk0⟩ := q₀.isLt
  have hfinish : ∀ (T : ConcatTuple (fun i => Fin (n i))), IsValidTuple hk0 A T →
      T ⟨0, hk0⟩ = {⟨0, by have := hn ⟨0, hk0⟩; omega⟩} → (∀ j : Fin k, 0 < j.val → T j = S.1 j) →
      (concatSubsetDFA hk0 A).evalFrom T (List.replicate q₀.val (some ⟨0, hk0⟩)) = S.1 := by
    intro T hT hT0 hTgt
    have hrep := thm15_eval_replicate_some_lt hk hk0 n hn ⟨0, hk0⟩ (by dsimp; omega) T hT
      ⟨0, by have := hn ⟨0, hk0⟩; omega⟩ hT0 (fun _ _ hm => False.elim (Nat.not_lt_zero _ hm))
      q₀.val (by dsimp; omega)
    dsimp only at hrep; funext j; rcases Nat.eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
    · have hjz : j = ⟨0, hk0⟩ := Fin.ext hj0.symm; subst hjz; rw [hrep.2.1, hq₀]
      congr 1; ext; dsimp; simp [Nat.mod_eq_of_lt hq0_lt]
    · by_cases hj1 : j.val = 1
      · have h1k : (⟨0, hk0⟩ : Fin k).val + 1 < k := by dsimp; omega
        have hj' : j = ⟨(⟨0, hk0⟩ : Fin k).val + 1, h1k⟩ := Fin.ext (by dsimp; omega); subst hj'
        by_cases hltf : q₀.val < n ⟨0, hk0⟩ - 1
        · rw [(hrep.2.2.1 h1k).1 (by simpa using hltf), hTgt _ (by dsimp; omega)]
        · have hge : n ⟨0, hk0⟩ - 1 ≤ q₀.val := by omega
          have hq0_eq : q₀.val = n ⟨0, hk0⟩ - 1 := (by omega); have hn0 := hn ⟨0, hk0⟩
          rw [(hrep.2.2.1 h1k).2.1 (by simpa using hge) (by show (0 : ℕ) < n ⟨0, hk0⟩ - 1; omega),
            hTgt _ (by dsimp; omega)]
          have hacc0 : ∃ q ∈ S.1 ⟨0, hk0⟩, (A ⟨0, hk0⟩).accept q = true :=
            ⟨q₀, by rw [hq₀]; exact Finset.mem_singleton_self _, by simp [A, thm15WitnessDFA, hq0_eq]⟩
          exact Finset.insert_eq_self.mpr (S.2.accept_next h1k hacc0)
      · rw [hrep.2.2.2 j (by dsimp; omega), hTgt j hjpos]
  let ak : Fin k := ⟨k - 1, by omega⟩; by_cases hlast : (S.1 ak).Nonempty
  · have hnonempty : ∀ j : Fin k, 0 < j.val → j.val ≤ k - 2 → (S.1 j).Nonempty := by
      intro j hj0 hjℓ; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdrop : ∀ d : ℕ, (hd : j.val + d < k) → S.1 ⟨j.val + d, hd⟩ = ∅ := by
        intro d; induction d with
        | zero => intro hd; convert hempty
        | succ d ihd => intro hd; exact S.2.empty_next hd (ihd (Nat.lt_of_succ_lt hd))
      have hakeq : ak = ⟨j.val + (k - 1 - j.val), by omega⟩ := Fin.ext (by dsimp [ak]; omega)
      have hSak := hdrop (k - 1 - j.val) (by omega); rw [← hakeq] at hSak; exact hlast.ne_empty hSak
    let wPre := thm15PrefixWord k n (k - 1)
    let wLast := abstractShiftCopyWord (List.replicate (n ⟨k - 2, by omega⟩) (some ⟨k - 2, by omega⟩))
      ([some ak] ++ thm15RepairWord k n (k - 1)) (S.1 ak) (n ak)
    let wDown := thm15DownwardWord k n S.1 (k - 2)
    refine ⟨wPre ++ wLast ++ wDown ++ List.replicate q₀.val (some ⟨0, hk0⟩), ?_⟩
    rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
    have hp := thm15_eval_prefixWord hk hk0 n hn (k - 1) (by omega); dsimp only at hp
    set T₁ := (concatSubsetDFA hk0 A).evalFrom (concatSubsetDFA hk0 A).start wPre
    have hT₁_valid : IsValidTuple hk0 A T₁ := concatSubsetDFA_eval_valid hk0 A _
    have hlast_step := lemma13_abstract hk0 A (i := ak) (hn ak) rfl
      (fun T' => ∀ j : Fin k, j.val < k - 1 → T' j = {⟨0, by have := hn j; omega⟩})
      (fun T'₁ T'₂ heq hP j hj => by
        have hji : j ≠ ak := fun h => by subst h; dsimp [ak] at hj; omega
        rw [← heq j hji]; exact hP j hj)
      (List.replicate (n ⟨k - 2, by omega⟩) (some ⟨k - 2, by omega⟩))
      ([some ak] ++ thm15RepairWord k n (k - 1))
      (fun T' hT' hPT' _ => by
        have hprev : ∀ (r : ℕ) (hr : r < k), r < k - 2 → ¬ ∃ q ∈ T' ⟨r, hr⟩, (A ⟨r, hr⟩).accept q = true := by
          intro r hr hrm ⟨q, hq, hqa⟩; rw [hPT' ⟨r, hr⟩ (by dsimp; omega), Finset.mem_singleton] at hq
          subst hq; exact Bool.false_ne_true ((thm15_accept_start_false hk n hn ⟨r, hr⟩).symm.trans hqa)
        have hres := thm15_eval_reset_lt hk hk0 n hn ⟨k - 2, by omega⟩ (by dsimp; omega) T' hT'
          (hPT' ⟨k - 2, by omega⟩ (by dsimp; omega)) hprev; dsimp only at hres
        have hak_eq : (⟨(⟨k - 2, by omega⟩ : Fin k).val + 1, by dsimp; omega⟩ : Fin k) = ak :=
          Fin.ext (by dsimp [ak]; omega)
        have h_ins := hres.2 (by omega)
        refine ⟨?_, fun j hj => hres.1 j (fun hEq => hj (Fin.ext (by dsimp [ak]; omega)))⟩
        have h_cast : ∀ {i j : Fin k} (h : i = j) (f₁ f₂ : (idx : Fin k) → Finset (Fin (n idx))),
            f₁ i = f₂ i → f₁ j = f₂ j := by intro i j h _ _ hi; subst h; exact hi
        exact h_cast hak_eq
          (fun idx => (concatSubsetDFA hk0 A).evalFrom T'
            (List.replicate (n ⟨k - 2, by omega⟩) (some ⟨k - 2, by omega⟩)) idx)
          (fun idx => insert (A idx).start (T' idx)) h_ins)
      (fun T' S₀ hT' hPT' hTi hb _ => thm15_eval_shift_last hk hk0 n hn T' S₀ hT' hPT' hTi hb)
      (n ak) (S.1 ak) hlast (by simpa [Fintype.card_fin] using Finset.card_le_univ (S.1 ak))
      T₁ hT₁_valid (fun j hj => hp.1 j (by omega)) (hp.1 ak (le_refl _))
      (fun _ hi1 => False.elim (by dsimp [ak] at hi1; omega))
    obtain ⟨h2_last, h2_other⟩ := hlast_step; set T₂ := (concatSubsetDFA hk0 A).evalFrom T₁ wLast
    have hT₂_valid : IsValidTuple hk0 A T₂ := concatSubsetDFA_evalFrom_valid hk0 A _ T₁ hT₁_valid
    have hT₂_le : ∀ j : Fin k, j.val ≤ k - 2 → T₂ j = {⟨0, by have := hn j; omega⟩} := by
      intro j hj; have hne : j ≠ ak := fun h => by subst h; dsimp [ak] at hj; omega
      rw [h2_other j hne]; exact hp.1 j (by omega)
    have hT₂_gt : ∀ j : Fin k, k - 2 < j.val → T₂ j = S.1 j := by
      intro j hj; have hj' : j = ak := Fin.ext (by dsimp [ak]; omega); subst hj'; exact h2_last
    have hd := thm15_eval_downwardWord hk hk0 n hn S.1 S.2 (k - 2) (le_refl _) hnonempty T₂ hT₂_valid hT₂_le hT₂_gt
    dsimp only at hd; set T₃ := (concatSubsetDFA hk0 A).evalFrom T₂ wDown
    exact hfinish T₃ (concatSubsetDFA_evalFrom_valid hk0 A _ T₂ hT₂_valid) hd.1 hd.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hlast
    let act := Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ i.val < k - 1 ∧ (S.1 i).Nonempty)
    by_cases hact : act.Nonempty
    · let ℓ := act.max' hact; have hℓ_mem : ℓ ∈ act := Finset.max'_mem act hact
      have hℓ_lt : ℓ.val < k - 1 := (Finset.mem_filter.mp hℓ_mem).2.2.1
      have hℓ_ne : (S.1 ℓ).Nonempty := (Finset.mem_filter.mp hℓ_mem).2.2.2
      have hnonempty : ∀ j : Fin k, 0 < j.val → j.val ≤ ℓ.val → (S.1 j).Nonempty := by
        intro j hj0 hjℓ; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdrop : ∀ d : ℕ, (hd : j.val + d < k) → S.1 ⟨j.val + d, hd⟩ = ∅ := by
          intro d; induction d with
          | zero => intro hd; convert hempty
          | succ d ihd => intro hd; exact S.2.empty_next hd (ihd (Nat.lt_of_succ_lt hd))
        have hℓeq : ℓ = ⟨j.val + (ℓ.val - j.val), by omega⟩ := Fin.ext (by dsimp; omega)
        have hSℓ := hdrop (ℓ.val - j.val) (by omega); rw [← hℓeq] at hSℓ; exact hℓ_ne.ne_empty hSℓ
      have hgt_empty : ∀ j : Fin k, ℓ.val < j.val → S.1 j = ∅ := by
        intro j hjℓ; by_cases hjk : j.val = k - 1
        · have hj' : j = ak := Fin.ext (by dsimp [ak]; exact hjk); subst hj'; exact hlast
        · by_contra hne
          exact absurd (Finset.le_max' act j (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by omega, by omega, Finset.nonempty_iff_ne_empty.mpr hne⟩)) (not_le_of_gt hjℓ)
      refine ⟨thm15PrefixWord k n ℓ.val ++ thm15DownwardWord k n S.1 ℓ.val ++
        List.replicate q₀.val (some ⟨0, hk0⟩), ?_⟩
      rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
      have hp := thm15_eval_prefixWord hk hk0 n hn ℓ.val (by omega); dsimp only at hp
      set T₁ := (concatSubsetDFA hk0 A).evalFrom (concatSubsetDFA hk0 A).start (thm15PrefixWord k n ℓ.val)
      have hT₁_valid : IsValidTuple hk0 A T₁ := concatSubsetDFA_eval_valid hk0 A _
      have hd := thm15_eval_downwardWord hk hk0 n hn S.1 S.2 ℓ.val (by omega) hnonempty
        T₁ hT₁_valid hp.1 (fun j hj => (hp.2 j hj).trans (hgt_empty j hj).symm)
      dsimp only at hd; set T₂ := (concatSubsetDFA hk0 A).evalFrom T₁ (thm15DownwardWord k n S.1 ℓ.val)
      exact hfinish T₂ (concatSubsetDFA_evalFrom_valid hk0 A _ T₁ hT₁_valid) hd.1 hd.2
    · have hEmpty : ∀ j : Fin k, 0 < j.val → S.1 j = ∅ := by
        intro j hj; by_cases hjk : j.val = k - 1
        · have hj' : j = ak := Fin.ext (by dsimp [ak]; exact hjk); subst hj'; exact hlast
        · by_contra hne; exact hact ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj, by omega, Finset.nonempty_iff_ne_empty.mpr hne⟩⟩
      have hp := thm15_eval_prefixWord hk hk0 n hn 0 hk0; dsimp only at hp
      simp only [thm15PrefixWord, List.range_zero, List.flatMap_nil, RS59DFA.eval, RS59DFA.evalFrom_nil] at hp
      refine ⟨List.replicate q₀.val (some ⟨0, hk0⟩), ?_⟩; rw [RS59DFA.eval]
      exact hfinish (concatSubsetDFA hk0 A).start (concatInitTuple_valid hk0 A)
        (hp.1 ⟨0, hk0⟩ (le_refl 0)) (fun j hj => (hp.2 j hj).trans (hEmpty j hj).symm)

/-- Reverse step on `{⟨r, q⟩}` (`0 < q.val`) under `some r` (`r.val < k - 1`) in `thm15WitnessDFA`. -/
private theorem thm15_rev_step_some_lt {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (r : Fin k) (hr : r.val < k - 1) (q : Fin (n r)) (hq : 0 < q.val) :
    (RS59NFA.subsetDFA (reverseGenNFA (simpleConcatNFA hk0 (thm15WitnessDFA k hk n hn)))).step
      {⟨r, q⟩} (some r) = {⟨r, ⟨q.val - 1, by omega⟩⟩} := by
  let A := thm15WitnessDFA k hk n hn
  rw [reverseGenNFA_step_image]
  ext ⟨pi, pq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left,
    simpleConcatNFA_step_eq_true]
  constructor
  · rintro (⟨hpi, hstep⟩ | ⟨hi, hreq, _, hzero⟩)
    · subst hpi
      have heq := eq_of_heq hstep
      simp only [thm15_step_some_lt_self hk n hn hr, finCycleStep] at heq
      have hv := congrArg Fin.val heq; dsimp only at hv
      have hnr := hn pi
      have hlt : pq.val + 1 < n pi := by
        by_contra hge
        have hpqe : pq.val = n pi - 1 := by omega
        rw [hpqe, Nat.sub_add_cancel (by omega), Nat.mod_self] at hv; omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      congr 1; exact Fin.ext (by dsimp; omega)
    · dsimp only [A, thm15WitnessDFA] at hzero
      rw [Fin.heq_ext_iff (congrArg n hreq)] at hzero
      have hq0 : q.val = 0 := hzero
      omega
  · intro hEq; cases hEq; left
    refine ⟨rfl, heq_of_eq ?_⟩
    simp only [thm15_step_some_lt_self hk n hn hr, finCycleStep]
    ext; dsimp only; rw [Nat.sub_add_cancel hq, Nat.mod_eq_of_lt q.isLt]

/-- Reverse step on `{⟨⟨k - 1, _⟩, q⟩}` (`0 < q.val`) under `none` in `thm15WitnessDFA`. -/
private theorem thm15_rev_step_none_last {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (q : Fin (n ⟨k - 1, by omega⟩)) (hq : 0 < q.val) :
    (RS59NFA.subsetDFA (reverseGenNFA (simpleConcatNFA hk0 (thm15WitnessDFA k hk n hn)))).step
      {⟨⟨k - 1, by omega⟩, q⟩} none = {⟨⟨k - 1, by omega⟩, ⟨q.val - 1, by omega⟩⟩} := by
  let A := thm15WitnessDFA k hk n hn
  rw [reverseGenNFA_step_image]
  ext ⟨pi, pq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left,
    simpleConcatNFA_step_eq_true]
  constructor
  · rintro (⟨hpi, hstep⟩ | ⟨hi, hreq, _, hzero⟩)
    · subst hpi
      have heq := eq_of_heq hstep
      have hnot : ¬ ((⟨k - 1, by omega⟩ : Fin k).val < k - 1) := by dsimp; omega
      simp only [thm15WitnessDFA, hnot, ↓reduceIte, finCycleStep] at heq
      have hv := congrArg Fin.val heq; dsimp only at hv
      have hnr := hn ⟨k - 1, by omega⟩
      have hlt : pq.val + 1 < n ⟨k - 1, by omega⟩ := by
        by_contra hge
        have hpqe : pq.val = n ⟨k - 1, by omega⟩ - 1 := by omega
        rw [hpqe, Nat.sub_add_cancel (by omega), Nat.mod_self] at hv; omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      congr 1; exact Fin.ext (by dsimp; omega)
    · dsimp only [A, thm15WitnessDFA] at hzero
      rw [Fin.heq_ext_iff (congrArg n hreq)] at hzero
      have hq0 : q.val = 0 := hzero
      omega
  · intro hEq; cases hEq; left
    refine ⟨rfl, heq_of_eq ?_⟩
    have hnot : ¬ ((⟨k - 1, by omega⟩ : Fin k).val < k - 1) := by dsimp; omega
    simp only [thm15WitnessDFA, hnot, ↓reduceIte, finCycleStep]
    ext; dsimp only; rw [Nat.sub_add_cancel hq, Nat.mod_eq_of_lt q.isLt]

/-- Reverse cross-component step from `{⟨r, 0⟩}` (`0 < r.val`) to `{⟨r - 1, f_{r-1}⟩}`:
via `none` when `(r - 1) ∈ I`, and via `some ⟨k - 1, _⟩` when `(r - 1) ∉ I`. -/
private theorem thm15_rev_step_cross {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (r : Fin k) (hr : 0 < r.val) :
    let sym := if thm15InI k ⟨r.val - 1, by omega⟩ then (none : Option (Fin k))
      else some ⟨k - 1, by omega⟩
    (RS59NFA.subsetDFA (reverseGenNFA (simpleConcatNFA hk0 (thm15WitnessDFA k hk n hn)))).step
      {⟨r, ⟨0, by have := hn r; omega⟩⟩} sym =
      {⟨⟨r.val - 1, by omega⟩,
        ⟨n ⟨r.val - 1, by omega⟩ - 1, Nat.sub_lt (by have := hn ⟨r.val - 1, by omega⟩; omega)
          Nat.zero_lt_one⟩⟩} := by
  let A := thm15WitnessDFA k hk n hn
  let prev : Fin k := ⟨r.val - 1, by omega⟩
  have hprev_lt : prev.val < k - 1 := by dsimp [prev]; omega
  intro sym
  rw [reverseGenNFA_step_image]
  ext ⟨pi, pq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left,
    simpleConcatNFA_step_eq_true]
  by_cases hI : thm15InI k prev = true
  · have hsym : sym = none := by
      simp only [sym, show thm15InI k ⟨r.val - 1, by omega⟩ = true from hI, ↓reduceIte]
    have hnotI_r : r.val < k - 1 ∧ thm15InI k r = false := by
      have hp := hI
      simp only [thm15InI, decide_eq_true_eq, prev] at hp
      have hr_lt : r.val < k - 1 := by
        have : r.val ≠ k - 1 := by intro h; omega
        omega
      refine ⟨hr_lt, ?_⟩
      simp only [thm15InI, decide_eq_false_iff_not, not_and]
      intro _; omega
    rw [hsym]
    constructor
    · rintro (⟨hpi, hstep⟩ | ⟨hi, hreq, hacc, _⟩)
      · subst hpi
        have heq := eq_of_heq hstep
        simp only [thm15WitnessDFA, hnotI_r.1, ↓reduceIte, hnotI_r.2, Bool.not_false] at heq
        have hnr := hn pi
        have hv := congrArg Fin.val heq
        dsimp [finStepClamp] at hv
        split_ifs at hv
        · dsimp only at hv; omega
      · have hv : r.val = pi.val + 1 := by simpa using congrArg Fin.val hreq
        have hpi_eq : pi = prev := Fin.ext (by dsimp [prev]; omega)
        have hpi_lt : pi.val < k - 1 := by omega
        have hpi_I : thm15InI k pi = true := by rw [hpi_eq]; exact hI
        simp only [thm15WitnessDFA, hpi_lt, ↓reduceIte, hpi_I, Bool.not_true,
          decide_eq_true_eq] at hacc
        have hn_eq : n pi = n prev := congrArg n hpi_eq
        refine Sigma.ext hpi_eq ((Fin.heq_ext_iff hn_eq).mpr ?_)
        dsimp only [prev] at hn_eq
        exact hacc.trans (congrArg (· - 1) hn_eq)
    · intro hEq; cases hEq; right
      have hi : prev.val + 1 < k := by dsimp [prev]; omega
      have hr_eq : (⟨prev.val + 1, hi⟩ : Fin k) = r := Fin.ext (by dsimp [prev]; omega)
      refine ⟨hi, hr_eq.symm, ?_, ?_⟩
      · have hnp := hn prev
        have hltp : (⟨r.val - 1, by omega⟩ : Fin k).val < k - 1 := hprev_lt
        have hIp : thm15InI k ⟨r.val - 1, by omega⟩ = true := hI
        simp only [thm15WitnessDFA, hltp, ↓reduceIte, hIp, Bool.not_true, decide_eq_true_eq]
        dsimp
      · dsimp only [A, thm15WitnessDFA]
        rw [Fin.heq_ext_iff (congrArg n hr_eq.symm)]
  · have hIf : thm15InI k prev = false := Bool.eq_false_iff.mpr hI
    have hsym : sym = some ⟨k - 1, by omega⟩ := by
      simp only [sym, show thm15InI k ⟨r.val - 1, by omega⟩ = false from hIf,
        Bool.false_eq_true, ↓reduceIte]
    rw [hsym]
    constructor
    · rintro (⟨hpi, hstep⟩ | ⟨hi, hreq, hacc, _⟩)
      · subst hpi
        have heq := eq_of_heq hstep
        by_cases hrl : pi.val < k - 1
        · have hIr : thm15InI k pi = true := by
            simp only [thm15InI, decide_eq_true_eq, decide_eq_false_iff_not, not_and, prev] at hIf ⊢
            refine ⟨hrl, ?_⟩
            by_contra hne
            exact hIf (by omega) (by omega)
          simp only [thm15WitnessDFA, hrl, ↓reduceIte, hIr] at heq
          have hnr := hn pi
          have hv' := congrArg Fin.val heq
          dsimp only [finStepClamp] at hv'
          split_ifs at hv'
          · dsimp only at hv'; omega
        · simp only [thm15WitnessDFA, hrl, ↓reduceIte] at heq
          have hnr := hn pi
          have hv' := congrArg Fin.val heq
          dsimp only [finStepClamp] at hv'
          split_ifs at hv'
          · dsimp only at hv'; omega
      · have hv : r.val = pi.val + 1 := by simpa using congrArg Fin.val hreq
        have hpi_eq : pi = prev := Fin.ext (by dsimp [prev]; omega)
        have hpi_lt : pi.val < k - 1 := by omega
        have hpi_If : thm15InI k pi = false := by rw [hpi_eq]; exact hIf
        simp only [thm15WitnessDFA, hpi_lt, ↓reduceIte, hpi_If, decide_eq_true_eq] at hacc
        have hn_eq : n pi = n prev := congrArg n hpi_eq
        refine Sigma.ext hpi_eq ((Fin.heq_ext_iff hn_eq).mpr ?_)
        dsimp only [prev] at hn_eq
        exact hacc.trans (congrArg (· - 1) hn_eq)
    · intro hEq; cases hEq; right
      have hi : prev.val + 1 < k := by dsimp [prev]; omega
      have hr_eq : (⟨prev.val + 1, hi⟩ : Fin k) = r := Fin.ext (by dsimp [prev]; omega)
      refine ⟨hi, hr_eq.symm, ?_, ?_⟩
      · have hnp := hn prev
        have hltp : (⟨r.val - 1, by omega⟩ : Fin k).val < k - 1 := hprev_lt
        have hIfp : thm15InI k ⟨r.val - 1, by omega⟩ = false := hIf
        simp only [thm15WitnessDFA, hltp, hIfp, decide_eq_true_eq]
        dsimp
      · dsimp only [A, thm15WitnessDFA]
        rw [Fin.heq_ext_iff (congrArg n hr_eq.symm)]

/-- Every singleton `{x}` is co-reachable in `simpleConcatNFA hk0 (thm15WitnessDFA k hk n hn)`. -/
theorem thm15_all_singletons_coreachable {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (x : Σ i : Fin k, Fin (n i)) :
    IsCoreachableSingleton (simpleConcatNFA hk0 (thm15WitnessDFA k hk n hn)) x := by
  let A := thm15WitnessDFA k hk n hn; let N := simpleConcatNFA hk0 A; let last : Fin k := ⟨k - 1, by omega⟩
  let fLast : Fin (n last) := ⟨n last - 1, Nat.sub_lt (by have := hn last; omega) Nat.zero_lt_one⟩
  have hstart : (RS59NFA.subsetDFA (reverseGenNFA N)).start = {⟨last, fLast⟩} :=
    reverseGenNFA_simpleConcat_start_singleton hk0 A fLast (fun q => by
      apply Bool.eq_iff_iff.mpr; simp only [A, thm15WitnessDFA, decide_eq_true_eq, Fin.ext_iff]; rfl)
  have hrep_some : ∀ (r : Fin k) (hr : r.val < k - 1) (q : Fin (n r)) (t : ℕ) (ht : t ≤ q.val),
      (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom {⟨r, q⟩} (List.replicate t (some r)) =
        {⟨r, ⟨q.val - t, by omega⟩⟩} := by
    intro r hr q t; induction t generalizing q with
    | zero => intro _; simp [RS59DFA.evalFrom_nil]
    | succ t ih =>
      intro ht; rw [List.replicate_succ, ← List.singleton_append, RS59DFA.evalFrom_append,
        rs59_evalFrom_singleton, thm15_rev_step_some_lt hk hk0 n hn r hr q (by omega),
        ih ⟨q.val - 1, by omega⟩ (by dsimp; omega)]
      congr 1; congr 1; exact Fin.ext (by dsimp; omega)
  have hrep_none_last : ∀ (q : Fin (n last)) (t : ℕ) (ht : t ≤ q.val),
      (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom {⟨last, q⟩} (List.replicate t none) =
        {⟨last, ⟨q.val - t, by omega⟩⟩} := by
    intro q t; induction t generalizing q with
    | zero => intro _; simp [RS59DFA.evalFrom_nil]
    | succ t ih =>
      intro ht; rw [List.replicate_succ, ← List.singleton_append, RS59DFA.evalFrom_append,
        rs59_evalFrom_singleton, thm15_rev_step_none_last hk hk0 n hn q (by omega),
        ih ⟨q.val - 1, by omega⟩ (by dsimp; omega)]
      congr 1; congr 1; exact Fin.ext (by dsimp; omega)
  have hfinal_reach : ∀ (d : ℕ) (hd : d ≤ k - 1),
      ∃ w : List (Option (Fin k)), (RS59NFA.subsetDFA (reverseGenNFA N)).eval w =
        {⟨⟨k - 1 - d, by omega⟩, ⟨n ⟨k - 1 - d, by omega⟩ - 1,
          Nat.sub_lt (by have := hn ⟨k - 1 - d, by omega⟩; omega) Nat.zero_lt_one⟩⟩} := by
    intro d; induction d with
    | zero => intro _; refine ⟨[], ?_⟩; simpa [RS59DFA.eval, RS59DFA.evalFrom_nil] using hstart
    | succ d ih =>
      intro hd; obtain ⟨w, hw⟩ := ih (by omega); let cur : Fin k := ⟨k - 1 - d, by omega⟩
      have hcur_pos : 0 < cur.val := by dsimp [cur]; omega
      let fCur : Fin (n cur) := ⟨n cur - 1, Nat.sub_lt (by have := hn cur; omega) Nat.zero_lt_one⟩
      let sym := if thm15InI k ⟨cur.val - 1, by omega⟩ then (none : Option (Fin k)) else some last
      let stepPre : List (Option (Fin k)) :=
        if cur.val = k - 1 then List.replicate (n cur - 1) none else List.replicate (n cur - 1) (some cur)
      refine ⟨w ++ stepPre ++ [sym], ?_⟩; rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_append]
      change (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom ((RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom
        ((RS59NFA.subsetDFA (reverseGenNFA N)).eval w) stepPre) [sym] = _; rw [hw]
      have hzero_reach : (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom {⟨cur, fCur⟩} stepPre =
          {⟨cur, ⟨0, by have := hn cur; omega⟩⟩} := by
        by_cases hc : cur.val = k - 1
        · have hce : cur = last := Fin.ext (by dsimp [last]; exact hc)
          have hn_eq : n cur = n last := congrArg n hce
          let fCurLast : Fin (n last) := ⟨fCur.val, by rw [← hn_eq]; exact fCur.isLt⟩
          have hf_eq : (⟨cur, fCur⟩ : Σ i : Fin k, Fin (n i)) = ⟨last, fCurLast⟩ :=
            Sigma.ext hce ((Fin.heq_ext_iff hn_eq).mpr rfl)
          simp only [stepPre, hc, ↓reduceIte]
          rw [hf_eq, hrep_none_last fCurLast (n cur - 1) (by dsimp [fCurLast, fCur]; omega)]
          refine congrArg singleton (Sigma.ext hce.symm ((Fin.heq_ext_iff hn_eq.symm).mpr ?_))
          dsimp only [fCurLast, fCur]; omega
        · have hcl : cur.val < k - 1 := (by omega); simp only [stepPre, hc, ↓reduceIte]
          rw [hrep_some cur hcl fCur (n cur - 1) (le_refl _)]; congr 1; congr 1
          exact Fin.ext (by dsimp [fCur]; omega)
      rw [hzero_reach, rs59_evalFrom_singleton, thm15_rev_step_cross hk hk0 n hn cur hcur_pos]
      have hidx : (⟨cur.val - 1, by dsimp [cur]; omega⟩ : Fin k) = ⟨k - 1 - (d + 1), by omega⟩ :=
        Fin.ext (by dsimp [cur]; omega)
      refine congrArg singleton (Sigma.ext hidx ((Fin.heq_ext_iff (congrArg n hidx)).mpr ?_))
      dsimp only; rw [congrArg n hidx]
  rcases x with ⟨xi, xq⟩; obtain ⟨w, hw⟩ := hfinal_reach (k - 1 - xi.val) (by omega)
  have hxi : (⟨k - 1 - (k - 1 - xi.val), by omega⟩ : Fin k) = xi := Fin.ext (by dsimp; omega)
  let fXi : Fin (n xi) := ⟨n xi - 1, Nat.sub_lt (by have := hn xi; omega) Nat.zero_lt_one⟩
  have hfx : (⟨⟨k - 1 - (k - 1 - xi.val), by omega⟩, ⟨n ⟨k - 1 - (k - 1 - xi.val), by omega⟩ - 1,
        Nat.sub_lt (by have := hn ⟨k - 1 - (k - 1 - xi.val), by omega⟩; omega) Nat.zero_lt_one⟩⟩ :
      Σ i : Fin k, Fin (n i)) = ⟨xi, fXi⟩ := by
    refine Sigma.ext hxi ((Fin.heq_ext_iff (congrArg n hxi)).mpr ?_); dsimp only [fXi]; rw [congrArg n hxi]
  by_cases hxl : xi.val = k - 1
  · refine ⟨w ++ List.replicate (n xi - 1 - xq.val) none, ?_⟩
    rw [RS59DFA.eval, RS59DFA.evalFrom_append]
    change (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom
      ((RS59NFA.subsetDFA (reverseGenNFA N)).eval w) (List.replicate (n xi - 1 - xq.val) none) = _
    have hxie : xi = last := Fin.ext (by dsimp [last]; exact hxl)
    have hn_eq : n xi = n last := congrArg n hxie
    let fXiLast : Fin (n last) := ⟨fXi.val, by rw [← hn_eq]; exact fXi.isLt⟩
    have hfx' : (⟨xi, fXi⟩ : Σ i : Fin k, Fin (n i)) = ⟨last, fXiLast⟩ :=
      Sigma.ext hxie ((Fin.heq_ext_iff hn_eq).mpr rfl)
    rw [hw, hfx, hfx', hrep_none_last fXiLast (n xi - 1 - xq.val) (by dsimp [fXiLast, fXi]; omega)]
    refine congrArg singleton (Sigma.ext hxie.symm ((Fin.heq_ext_iff hn_eq.symm).mpr ?_))
    dsimp only [fXiLast, fXi]; have := xq.isLt; omega
  · refine ⟨w ++ List.replicate (n xi - 1 - xq.val) (some xi), ?_⟩
    rw [RS59DFA.eval, RS59DFA.evalFrom_append]
    change (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom
      ((RS59NFA.subsetDFA (reverseGenNFA N)).eval w)
      (List.replicate (n xi - 1 - xq.val) (some xi)) = _
    rw [hw, hfx, hrep_some xi (by omega) fXi (n xi - 1 - xq.val) (by dsimp [fXi]; omega)]
    congr 1; congr 1; exact Fin.ext (by dsimp [fXi]; have := xq.isLt; omega)

/-- **Theorem 15 (`thm:aj_dvojky`, Tight `(k + 1)`-Letter Lower Bound for Arbitrary `nᵢ ≥ 2`):**
For `k ≥ 2` and arbitrary `nᵢ ≥ 2` (including two-state DFAs), every finite DFA recognizing
`kConcat (fun i => rs59Lang (thm15WitnessDFA k hk n hn i))` requires at least `#τₖ(n)` states,
matching `thm6_mathlib_dfa_upper_bound`. -/
theorem thm15_tight_state_complexity {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA (Option (Fin k)) Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (thm15WitnessDFA k hk n hn i))) :
    tauBound hk n ≤ dfaSize D := by
  have hk0 : 0 < k := by omega
  let A := thm15WitnessDFA k hk n hn
  have hns : ∀ i : Fin k, i.val + 1 < k → (A i).accept (A i).start = false :=
    fun i _ => thm15_accept_start_false hk n hn i
  have hlb := dfa_lower_bound_of_all_valid_reachable_and_coreachable hk0 A hns
    (thm15_all_valid_reachable hk hk0 n hn) (thm15_all_singletons_coreachable hk hk0 n hn) D hD
  have heq := thm6_valid_card_eq_tauBound hk A
    (fun i => by simpa [Fintype.card_fin] using hn i)
    (fun i => ⟨n i - 1, Nat.sub_lt (by have := hn i; omega) Nat.zero_lt_one⟩)
    (fun i q => by
      apply Bool.eq_iff_iff.mpr
      simp only [A, thm15WitnessDFA, decide_eq_true_eq, Fin.ext_iff])
    (fun i => by
      intro hEq
      have hval := congrArg Fin.val hEq
      change 0 = n i - 1 at hval
      have := hn i
      omega)
  have htau : tauBound hk (fun i => Fintype.card (Fin (n i))) = tauBound hk n := by
    congr 1; funext i; exact Fintype.card_fin (n i)
  omega

/-! ## Section 4: Binary `k = 2` Witnesses (`Example 16`, `n₀, n₁ ≥ 1`) -/

/-- Inverse cyclic shift on `Fin n`: `q ↦ (q + (n - 1)) % n`. -/
def finCyclePred (n : ℕ) (hn : 0 < n) (q : Fin n) : Fin n :=
  ⟨(q.val + (n - 1)) % n, Nat.mod_lt _ hn⟩

/-- `finCycleStep` and `finCyclePred` are left/right inverses on `Fin n` (`0 < n`). -/
theorem finCycleStep_finCyclePred {n : ℕ} (hn : 0 < n) (q : Fin n) :
    finCycleStep n hn (finCyclePred n hn q) = q := by
  ext
  simp only [finCycleStep, finCyclePred, Nat.mod_add_mod]
  have hq : q.val < n := q.isLt
  rw [show q.val + (n - 1) + 1 = q.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

/-- `finCyclePred` is left inverse to `finCycleStep` on `Fin n` (`0 < n`). -/
theorem finCyclePred_finCycleStep {n : ℕ} (hn : 0 < n) (q : Fin n) :
    finCyclePred n hn (finCycleStep n hn q) = q := by
  ext
  simp only [finCycleStep, finCyclePred, Nat.mod_add_mod]
  have hq : q.val < n := q.isLt
  rw [show q.val + 1 + (n - 1) = q.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

/-- First binary witness DFA `A` (`n₀ ≥ 1`) from Example 16 (`fig:nase_dva`): `true` (`a`) cycles
`(0, ..., n₀ - 1)`, `false` (`b`) sends `[0 .. n₀ - 2] ↦ 0` and fixes `n₀ - 1`. -/
def ex16DFA_A (n₀ : ℕ) (hn0 : 0 < n₀) : RS59DFA (Fin n₀) Bool where
  start := ⟨0, hn0⟩
  step := fun q a => if a then finCycleStep n₀ hn0 q
    else if q.val = n₀ - 1 then q else ⟨0, hn0⟩
  accept := fun q => decide (q.val = n₀ - 1)

/-- Second binary witness DFA `B` (`n₁ ≥ 1`) from Example 16 (`fig:nase_dva`): `true` (`a`) cycles
`(0, ..., n₁ - 1)`, `false` (`b`) fixes `0` and cycles `(1, ..., n₁ - 1, 0)`. -/
def ex16DFA_B (n₁ : ℕ) (hn1 : 0 < n₁) : RS59DFA (Fin n₁) Bool where
  start := ⟨0, hn1⟩
  step := fun q a => if a then finCycleStep n₁ hn1 q
    else if q.val = 0 then ⟨0, hn1⟩ else finCycleStep n₁ hn1 q
  accept := fun q => decide (q.val = n₁ - 1)

/-- State count of component `i : Fin 2` in Example 16 (`0 ↦ n₀`, `1 ↦ n₁`). -/
abbrev ex16Size (n₀ n₁ : ℕ) (i : Fin 2) : ℕ :=
  Nat.casesOn i.val n₀ (fun _ => n₁)

/-- Binary `2`-tuple pair `i ↦ ex16DFA_A / ex16DFA_B`. -/
def ex16PairDFAs (n₀ n₁ : ℕ) (hn0 : 0 < n₀) (hn1 : 0 < n₁) :
    (i : Fin 2) → RS59DFA (Fin (ex16Size n₀ n₁ i)) Bool
  | ⟨0, _⟩ => ex16DFA_A n₀ hn0
  | ⟨1, _⟩ => ex16DFA_B n₁ hn1

private lemma kConcat_fin2 {α : Type} (L : Fin 2 → Language α) :
    kConcat L = L ⟨0, Nat.zero_lt_two⟩ * L ⟨1, Nat.one_lt_two⟩ := by
  rw [kConcat_succ, kConcat_succ, kConcat_zero, mul_one]; rfl

/-- **Example 16 (Case `n₁ = 1`, `n₀ ≥ 1`):** When `n₁ = 1`, `rs59Lang (ex16DFA_B 1 _) = univ`, and
every finite DFA recognizing `kConcat ![rs59Lang (ex16DFA_A n₀ _), rs59Lang (ex16DFA_B 1 _)]`
requires at least `n₀` states (matching the `n₀`-state DFA fusing `f₀` loops). -/
theorem ex16_case_n1_one (n₀ : ℕ) (hn0 : 1 ≤ n₀) {Q' : Type} [Fintype Q'] (D : DFA Bool Q')
    (hD : D.accepts = kConcat (fun i : Fin 2 =>
      rs59Lang (ex16PairDFAs n₀ 1 hn0 Nat.zero_lt_one i))) :
    n₀ ≤ dfaSize D := by
  let L := kConcat (fun i : Fin 2 => rs59Lang (ex16PairDFAs n₀ 1 hn0 Nat.zero_lt_one i))
  have hB : ∀ v : List Bool, (ex16DFA_B 1 Nat.zero_lt_one).accepts v := fun v => by
    simp only [RS59DFA.accepts, RS59DFA.eval, ex16DFA_B, decide_eq_true_eq]
    have hl := ((ex16DFA_B 1 Nat.zero_lt_one).evalFrom ⟨0, Nat.zero_lt_one⟩ v).isLt; omega
  have hL : ∀ w : List Bool, w ∈ L ↔ ∃ u v, u ++ v = w ∧ (ex16DFA_A n₀ hn0).accepts u := fun w => by
    dsimp only [L]; rw [kConcat_fin2, Language.mem_mul]
    exact ⟨fun ⟨u, hu, v, _, huv⟩ => ⟨u, v, huv, (mem_rs59Lang (ex16DFA_A n₀ hn0) u).mp hu⟩,
      fun ⟨u, v, huv, hu⟩ => ⟨u, (mem_rs59Lang (ex16DFA_A n₀ hn0) u).mpr hu, v,
        (mem_rs59Lang (ex16DFA_B 1 Nat.zero_lt_one) v).mpr (hB v), huv⟩⟩
  let w : Fin n₀ → List Bool := fun i => List.replicate i.val true
  refine myhill_nerode_dfa_card_lower_bound L D hD w ?_ |> fun h => by simpa [Fintype.card_fin] using h
  intro i j hij; wlog hlt : i.val < j.val generalizing i j
  · obtain ⟨z, hz⟩ := this j i hij.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm (Fin.val_ne_of_ne hij)))
    exact ⟨z, ⟨fun hi hj => (hz.mp hj) hi, fun hnj => Classical.byContradiction fun hni => hnj (hz.mpr hni)⟩⟩
  have heval_rep : ∀ t : ℕ, (ex16DFA_A n₀ hn0).eval (List.replicate t true) =
      ⟨t % n₀, Nat.mod_lt _ hn0⟩ := by
    intro t; induction t with
    | zero => simp [RS59DFA.eval, RS59DFA.evalFrom_nil, ex16DFA_A]
    | succ t ih =>
      rw [list_replicate_succ_append, RS59DFA.eval, RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
      change (ex16DFA_A n₀ hn0).step ((ex16DFA_A n₀ hn0).eval (List.replicate t true)) true = _
      rw [ih]; ext; simp [ex16DFA_A, finCycleStep]
  have hrep_len : ∀ t : ℕ, ∀ u : List Bool, u <+: List.replicate t true →
      u = List.replicate u.length true := fun t u ⟨v, hv⟩ =>
    List.eq_replicate_iff.mpr ⟨rfl, fun a ha => (List.mem_replicate.mp (hv ▸ List.mem_append_left v ha)).2⟩
  refine ⟨List.replicate (n₀ - 1 - j.val) true, ⟨fun hi => False.elim ?_, fun hj => False.elim (hj ?_)⟩⟩
  · rw [hL] at hi; rcases hi with ⟨u, v, huv, hu⟩
    have hpre : u <+: List.replicate (i.val + (n₀ - 1 - j.val)) true := ⟨v, by rw [List.replicate_add]; exact huv⟩
    have hlen : u.length ≤ i.val + (n₀ - 1 - j.val) := by
      have ht := congrArg List.length huv; dsimp only [w] at ht
      rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate] at ht; omega
    rw [hrep_len _ u hpre, RS59DFA.accepts, heval_rep] at hu
    simp only [ex16DFA_A, decide_eq_true_eq] at hu; rw [Nat.mod_eq_of_lt (by omega : u.length < n₀)] at hu; omega
  · rw [hL]; refine ⟨w j ++ List.replicate (n₀ - 1 - j.val) true, [], List.append_nil _, ?_⟩
    dsimp only [w]
    rw [RS59DFA.accepts, ← List.replicate_add, show j.val + (n₀ - 1 - j.val) = n₀ - 1 by omega, heval_rep]
    simp [ex16DFA_A, Nat.mod_eq_of_lt (show n₀ - 1 < n₀ by omega)]

private abbrev ex16DFA (n₀ n₁ : ℕ) (hn0 : 0 < n₀) (hn1 : 0 < n₁) :=
  concatSubsetDFA Nat.zero_lt_two (ex16PairDFAs n₀ n₁ hn0 hn1)

private lemma ex16_step_comp0 {n₀ n₁ : ℕ} (hn0 : 0 < n₀) (hn1 : 0 < n₁)
    (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i)))
    (j : Fin n₀) (hj : T ⟨0, Nat.zero_lt_two⟩ = {j}) (a : Bool) :
    (ex16DFA n₀ n₁ hn0 hn1).step T a ⟨0, Nat.zero_lt_two⟩ =
      ({(ex16DFA_A n₀ hn0).step j a} : Finset (Fin n₀)) := by
  rw [concatSubsetDFA_step_apply, epsPropagate_apply_zero, hj, Finset.image_singleton]; rfl

private lemma ex16_step_comp1 {n₀ n₁ : ℕ} (hn0 : 0 < n₀) (hn1 : 0 < n₁)
    (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i)))
    (j : Fin n₀) (hj : T ⟨0, Nat.zero_lt_two⟩ = {j}) (a : Bool) :
    (ex16DFA n₀ n₁ hn0 hn1).step T a ⟨1, Nat.one_lt_two⟩ =
      if (ex16DFA_A n₀ hn0).step j a = ⟨n₀ - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩ then
        (insert ⟨0, hn1⟩ ((T ⟨1, Nat.one_lt_two⟩).image
          (fun q => (ex16DFA_B n₁ hn1).step q a)) : Finset (Fin n₁))
      else
        ((T ⟨1, Nat.one_lt_two⟩).image (fun q => (ex16DFA_B n₁ hn1).step q a) : Finset (Fin n₁)) := by
  let A := ex16PairDFAs n₀ n₁ hn0 hn1
  have h0s : concatStepTuple A T a ⟨0, Nat.zero_lt_two⟩ = {(ex16DFA_A n₀ hn0).step j a} :=
    ex16_step_comp0 hn0 hn1 T j hj a
  change concatStepTuple A T a ⟨1, Nat.one_lt_two⟩ = _
  rw [concatStepTuple_succ_apply]
  have hacc_iff : (∃ q ∈ concatStepTuple A T a ⟨0, Nat.zero_lt_two⟩,
      (A ⟨0, Nat.zero_lt_two⟩).accept q = true) ↔
      (ex16DFA_A n₀ hn0).step j a = ⟨n₀ - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩ := by
    rw [h0s]; simp only [Finset.mem_singleton, exists_eq_left, A, ex16PairDFAs, ex16DFA_A,
      decide_eq_true_eq]
    rw [Fin.ext_iff]
  by_cases h : (ex16DFA_A n₀ hn0).step j a = ⟨n₀ - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩
  · simp only [h, hacc_iff.mpr h, ↓reduceIte]; rfl
  · have h' : ¬ ∃ q ∈ concatStepTuple A T a ⟨0, Nat.zero_lt_two⟩,
        (A ⟨0, Nat.zero_lt_two⟩).accept q = true := fun h1 => h (hacc_iff.mp h1)
    simp only [h, h', ↓reduceIte]; rfl

private lemma rs59_eval_append {Q α : Type} (D : RS59DFA Q α) (a b : List α) :
    D.eval (a ++ b) = D.evalFrom (D.eval a) b :=
  RS59DFA.evalFrom_append D D.start a b

private lemma ex16_mem_kConcat_iff {n₀ n₁ : ℕ} (hn0 : 0 < n₀) (hn1 : 0 < n₁)
    (w z : List Bool) (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i)))
    (hw : (ex16DFA n₀ n₁ hn0 hn1).eval w = T) :
    w ++ z ∈ kConcat (fun i : Fin 2 => rs59Lang (ex16PairDFAs n₀ n₁ hn0 hn1 i)) ↔
      (⟨n₁ - 1, Nat.sub_lt hn1 Nat.zero_lt_one⟩ : Fin n₁) ∈
        (ex16DFA n₀ n₁ hn0 hn1).evalFrom T z ⟨1, Nat.one_lt_two⟩ := by
  rw [← concatSubsetDFA_accepts Nat.zero_lt_two (ex16PairDFAs n₀ n₁ hn0 hn1)]
  unfold RS59DFA.accepts
  rw [rs59_eval_append, hw]
  dsimp only [concatSubsetDFA]
  simp only [Nat.reduceSub, ex16PairDFAs]
  exact ⟨fun h => by
      have ⟨q, hq, hqa⟩ := @of_decide_eq_true _ Finset.decidableExistsAndFinsetCoe h
      exact (Fin.ext (by simpa [ex16DFA_B] using hqa) : q = ⟨n₁ - 1, _⟩) ▸ hq,
    fun h => @decide_eq_true _ Finset.decidableExistsAndFinsetCoe
      ⟨⟨n₁ - 1, _⟩, h, by simp [ex16DFA_B]⟩⟩

private lemma finCycleStep_pred_iter {n : ℕ} (hn : 0 < n) (t : ℕ) (z : Fin n) :
    (finCycleStep n hn)^[t] ((finCyclePred n hn)^[t] z) = z := by
  induction t with | zero => rfl | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', finCycleStep_finCyclePred, ih]

private lemma ex16_eval_false_shift {n₀ n₁ : ℕ} (hn0 : 1 ≤ n₀) (hn1 : 2 ≤ n₁) :
    ∀ (t : ℕ) (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i)))
      (j : Fin n₀) (ins0 : Bool) (U : Finset (Fin n₁)),
      T ⟨0, Nat.zero_lt_two⟩ = {j} →
      ((ins0 = true ∧ j.val = n₀ - 1) ∨ (ins0 = false ∧ j.val = 0 ∧ 2 ≤ n₀)) →
      (∀ z ∈ U, 1 ≤ z.val ∧ z.val + t < n₁) →
      T ⟨1, Nat.one_lt_two⟩ = (if ins0 then insert (⟨0, by omega⟩ : Fin n₁) U else U) →
      (ex16DFA n₀ n₁ hn0 (by omega)).evalFrom T (List.replicate t false) ⟨0, Nat.zero_lt_two⟩ = {j} ∧
      (ex16DFA n₀ n₁ hn0 (by omega)).evalFrom T (List.replicate t false) ⟨1, Nat.one_lt_two⟩ =
        if ins0 then insert (⟨0, by omega⟩ : Fin n₁) (U.image ((finCycleStep n₁ (by omega))^[t]))
        else U.image ((finCycleStep n₁ (by omega))^[t]) := by
  intro t; induction t with
  | zero =>
    intro T j ins0 U h0 _ _ hT1; rw [List.replicate_zero, RS59DFA.evalFrom_nil]
    exact ⟨h0, by rw [hT1]; cases ins0 <;> simp⟩
  | succ t ih =>
    intro T j ins0 U h0 hmode hU hT1; rw [List.replicate_succ, RS59DFA.evalFrom_cons]
    have hjstep : (ex16DFA_A n₀ hn0).step j false = j := by
      rcases hmode with ⟨_, hjf⟩ | ⟨_, hj0, _⟩
      · simp [ex16DFA_A, hjf]
      · simp [ex16DFA_A, hj0, show (0 : ℕ) ≠ n₀ - 1 by omega]; exact Fin.ext hj0.symm
    have hs0 : (ex16DFA n₀ n₁ hn0 (by omega)).step T false ⟨0, Nat.zero_lt_two⟩ = {j} := by
      rw [ex16_step_comp0 hn0 (by omega) T j h0 false, hjstep]
    let U' : Finset (Fin n₁) := U.image (finCycleStep n₁ (by omega))
    have hU'b : ∀ z' ∈ U', 1 ≤ z'.val ∧ z'.val + t < n₁ := fun z' hz' => by
      rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
      have := hU z hz; simp only [finCycleStep, Nat.mod_eq_of_lt (by omega : z.val + 1 < n₁)]; omega
    have hstep_z : ∀ z ∈ U, (ex16DFA_B n₁ (by omega)).step z false = finCycleStep n₁ (by omega) z :=
      fun z hz => by have := hU z hz; simp [ex16DFA_B, show z.val ≠ 0 by omega]
    have hs1 : (ex16DFA n₀ n₁ hn0 (by omega)).step T false ⟨1, Nat.one_lt_two⟩ =
        if ins0 then insert (⟨0, by omega⟩ : Fin n₁) U' else U' := by
      rw [ex16_step_comp1 hn0 (by omega) T j h0 false, hjstep, hT1]
      rcases hmode with ⟨rfl, hjf⟩ | ⟨rfl, hj0, _⟩
      · have hjeq : j = ⟨n₀ - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩ := Fin.ext hjf
        simp only [hjeq, ↓reduceIte]; ext x; simp only [U', Finset.mem_insert, Finset.mem_image]; constructor
        · rintro (rfl | ⟨y, hy, hyx⟩); · exact Or.inl rfl
          rcases hy with rfl | hy'; · left; rw [← hyx]; simp [ex16DFA_B]
          · exact Or.inr ⟨y, hy', by rw [← hyx, hstep_z y hy']⟩
        · rintro (rfl | ⟨y, hy, hyx⟩); exact Or.inl rfl; exact Or.inr ⟨y, Or.inr hy, by rw [← hyx, hstep_z y hy]⟩
      · have hjne : j ≠ ⟨n₀ - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [hjne, Bool.false_eq_true, ↓reduceIte]; ext x; simp only [U', Finset.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ => ⟨y, hy, by rw [← hyx, hstep_z y hy]⟩,
          fun ⟨y, hy, hyx⟩ => ⟨y, hy, by rw [← hyx, hstep_z y hy]⟩⟩
    obtain ⟨ih0, ih1⟩ := ih ((ex16DFA n₀ n₁ hn0 (by omega)).step T false) j ins0 U' hs0 hmode hU'b hs1
    refine ⟨ih0, ?_⟩; rw [ih1]; dsimp only [U']; rw [Finset.image_image]
    exact congrArg (fun S => if ins0 then insert (⟨0, by omega⟩ : Fin n₁) S else S)
      (Finset.image_congr fun z _ => (Function.iterate_succ_apply _ _ _).symm)

private lemma ex16_split_min {n₁ : ℕ} (hn1 : 2 ≤ n₁) (U : Finset (Fin n₁)) (hUne : U.Nonempty)
    (h0nU : (⟨0, by omega⟩ : Fin n₁) ∉ U) :
    let m : Fin n₁ := U.min' hUne
    let S' : Finset (Fin n₁) := (U.erase m).image (fun x => ⟨x.val - m.val, by omega⟩)
    1 ≤ m.val ∧ m ∈ U ∧ (∀ y ∈ S', 1 ≤ y.val ∧ y.val + m.val < n₁) ∧
      (⟨0, by omega⟩ : Fin n₁) ∉ S' ∧ S'.card + 1 = U.card ∧
      insert m (S'.image ((finCycleStep n₁ (by omega))^[m.val])) = U := by
  intro m S'
  have hm_U : m ∈ U := U.min'_mem hUne
  have hm_pos : 1 ≤ m.val := by have h0 : m.val ≠ 0 := fun h => h0nU ((Fin.ext h : m = ⟨0, by omega⟩) ▸ hm_U); omega
  have hm_le : ∀ x ∈ U, m ≤ x := fun x hx => U.min'_le x hx
  have hS'b : ∀ y ∈ S', 1 ≤ y.val ∧ y.val + m.val < n₁ := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hle := hm_le x (Finset.mem_erase.mp hx).2
    have hlt : m.val < x.val := lt_of_le_of_ne hle (fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h.symm))
    dsimp only; have := x.isLt; omega
  have h0_nS' : (⟨0, by omega⟩ : Fin n₁) ∉ S' := fun h => by obtain ⟨b1, _⟩ := hS'b _ h; dsimp only at b1; omega
  have hcard : S'.card + 1 = U.card := by
    have hinj : S'.card = (U.erase m).card := Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => by
      have hle1 := hm_le x₁ (Finset.mem_erase.mp hx₁).2; have hle2 := hm_le x₂ (Finset.mem_erase.mp hx₂).2
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
    rw [hinj, Finset.card_erase_add_one hm_U]
  have hrec : insert m (S'.image ((finCycleStep n₁ (by omega))^[m.val])) = U := by
    ext x; simp only [Finset.mem_insert, Finset.mem_image, S']; constructor
    · rintro (rfl | ⟨y, ⟨x0, hx0, rfl⟩, rfl⟩); exact hm_U
      have hle := hm_le x0 (Finset.mem_erase.mp hx0).2
      have heq : (finCycleStep n₁ (by omega))^[m.val] ⟨x0.val - m.val, by omega⟩ = x0 := by
        rw [Fin.ext_iff, iterate_finCycleStep]; dsimp only
        rw [show x0.val - m.val + m.val = x0.val by omega, Nat.mod_eq_of_lt x0.isLt]
      rw [heq]; exact (Finset.mem_erase.mp hx0).2
    · intro hxU; by_cases hxm : x = m; exact Or.inl hxm
      have hle := hm_le x hxU
      refine Or.inr ⟨⟨x.val - m.val, by omega⟩, ⟨x, Finset.mem_erase.mpr ⟨hxm, hxU⟩, rfl⟩, ?_⟩
      rw [Fin.ext_iff, iterate_finCycleStep]; dsimp only
      rw [show x.val - m.val + m.val = x.val by omega, Nat.mod_eq_of_lt x.isLt]
  exact ⟨hm_pos, hm_U, hS'b, h0_nS', hcard, hrec⟩

private lemma ex16_eval_ab_shift {n₀ n₁ : ℕ} (hn0 : 1 ≤ n₀) (hn1 : 2 ≤ n₁)
    (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i)))
    (j_prev j_tgt : Fin n₀) (ins0 : Bool) (m : Fin n₁) (S' : Finset (Fin n₁))
    (hT0 : T ⟨0, Nat.zero_lt_two⟩ = {j_prev}) (hstepA : (ex16DFA_A n₀ hn0).step j_prev true = j_tgt)
    (hmode : (ins0 = true ∧ j_tgt.val = n₀ - 1) ∨ (ins0 = false ∧ j_tgt.val = 0 ∧ 2 ≤ n₀))
    (hT1 : T ⟨1, Nat.one_lt_two⟩ = insert (⟨0, by omega⟩ : Fin n₁) S')
    (hm : 1 ≤ m.val) (hS' : ∀ y ∈ S', 1 ≤ y.val ∧ y.val + m.val < n₁) :
    (ex16DFA n₀ n₁ hn0 (by omega)).evalFrom T (true :: List.replicate (m.val - 1) false)
      ⟨0, Nat.zero_lt_two⟩ = {j_tgt} ∧
    (ex16DFA n₀ n₁ hn0 (by omega)).evalFrom T (true :: List.replicate (m.val - 1) false)
      ⟨1, Nat.one_lt_two⟩ =
      if ins0 then insert (⟨0, by omega⟩ : Fin n₁)
        (insert m (S'.image ((finCycleStep n₁ (by omega))^[m.val])))
      else insert m (S'.image ((finCycleStep n₁ (by omega))^[m.val])) := by
  rw [RS59DFA.evalFrom_cons]
  have hT1_0 : (ex16DFA n₀ n₁ hn0 (by omega)).step T true ⟨0, Nat.zero_lt_two⟩ = {j_tgt} := by
    rw [ex16_step_comp0 hn0 (by omega) T j_prev hT0 true, hstepA]
  let U : Finset (Fin n₁) := insert ⟨1, by omega⟩ (S'.image (finCycleStep n₁ (by omega)))
  have hU_bound : ∀ z ∈ U, 1 ≤ z.val ∧ z.val + (m.val - 1) < n₁ := fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · dsimp only; have := m.isLt; omega
    · rcases Finset.mem_image.mp hz' with ⟨y, hy, rfl⟩
      have := hS' y hy; simp only [finCycleStep, Nat.mod_eq_of_lt (by omega : y.val + 1 < n₁)]; omega
  have hT1_1 : (ex16DFA n₀ n₁ hn0 (by omega)).step T true ⟨1, Nat.one_lt_two⟩ =
      if ins0 then insert (⟨0, by omega⟩ : Fin n₁) U else U := by
    rw [ex16_step_comp1 hn0 (by omega) T j_prev hT0 true, hstepA, hT1]
    have himg : (insert (⟨0, by omega⟩ : Fin n₁) S').image
        (fun q => (ex16DFA_B n₁ (by omega)).step q true) = U := by
      have h0 : (ex16DFA_B n₁ (by omega)).step ⟨0, by omega⟩ true = ⟨1, by omega⟩ := by
        ext; simp [ex16DFA_B, finCycleStep, Nat.mod_eq_of_lt hn1]
      have h1 : S'.image (fun q => (ex16DFA_B n₁ (by omega)).step q true) =
          S'.image (finCycleStep n₁ (by omega)) := Finset.image_congr fun y _ => by simp [ex16DFA_B]
      dsimp only [U]; rw [Finset.image_insert, h0, h1]
    rcases hmode with ⟨rfl, hjf⟩ | ⟨rfl, hj0, _⟩
    · have hjeq : j_tgt = ⟨n₀ - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩ := Fin.ext hjf
      simp only [hjeq, ↓reduceIte, himg]
    · have hjne : j_tgt ≠ ⟨n₀ - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp only [hjne, Bool.false_eq_true, ↓reduceIte, himg]
  obtain ⟨hf0, hf1⟩ := ex16_eval_false_shift hn0 hn1 (m.val - 1)
    ((ex16DFA n₀ n₁ hn0 (by omega)).step T true) j_tgt ins0 U hT1_0 hmode hU_bound hT1_1
  refine ⟨hf0, ?_⟩; rw [hf1]
  have himgU : U.image ((finCycleStep n₁ (by omega))^[m.val - 1]) =
      insert m (S'.image ((finCycleStep n₁ (by omega))^[m.val])) := by
    have hm1 : (finCycleStep n₁ (by omega))^[m.val - 1] ⟨1, by omega⟩ = m := by
      rw [Fin.ext_iff, iterate_finCycleStep]
      have := m.isLt; rw [Nat.mod_eq_of_lt (by omega : 1 + (m.val - 1) < n₁)]; omega
    dsimp only [U]; rw [Finset.image_insert, hm1, Finset.image_image]; congr 1
    apply Finset.image_congr; intro y _; dsimp only [Function.comp_apply]
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, show (m.val - 1) + 1 = m.val by omega]
  cases ins0 <;> simp [himgU]

private lemma ex16_eval_false_tail_fin1 {n₁ : ℕ} (hn1 : 2 ≤ n₁) :
    ∀ (t : ℕ) (U : ConcatTuple (fun i : Fin 2 => Fin (ex16Size 1 n₁ i))),
      U ⟨0, Nat.zero_lt_two⟩ = ({⟨0, Nat.zero_lt_one⟩} : Finset (Fin 1)) → t < n₁ →
      ((⟨n₁ - 1, by omega⟩ : Fin n₁) ∈
        (ex16DFA 1 n₁ Nat.zero_lt_one (by omega)).evalFrom U (List.replicate t false) ⟨1, Nat.one_lt_two⟩ ↔
        ∃ q : Fin n₁, q ∈ U ⟨1, Nat.one_lt_two⟩ ∧ q.val ≠ 0 ∧ q.val + t = n₁ - 1) := by
  intro t; induction t with
  | zero =>
    intro U _ _; rw [List.replicate_zero, RS59DFA.evalFrom_nil]
    exact ⟨fun hm => ⟨⟨n₁ - 1, by omega⟩, hm, by dsimp only; omega, by dsimp only; omega⟩,
      fun ⟨q, hqU, _, hqv⟩ => (Fin.ext hqv : q = ⟨n₁ - 1, by omega⟩) ▸ hqU⟩
  | succ t ih =>
    intro U hU0 ht; rw [List.replicate_succ, RS59DFA.evalFrom_cons]
    have hstep0 : (ex16DFA_A 1 Nat.zero_lt_one).step ⟨0, Nat.zero_lt_one⟩ false = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (by omega)
    have hs0 : (ex16DFA 1 n₁ Nat.zero_lt_one (by omega)).step U false ⟨0, Nat.zero_lt_two⟩ =
        ({⟨0, Nat.zero_lt_one⟩} : Finset (Fin 1)) := by
      rw [ex16_step_comp0 Nat.zero_lt_one (by omega) U ⟨0, Nat.zero_lt_one⟩ hU0 false, hstep0]
    have hs1 : (ex16DFA 1 n₁ Nat.zero_lt_one (by omega)).step U false ⟨1, Nat.one_lt_two⟩ =
        (insert (⟨0, by omega⟩ : Fin n₁)
          ((U ⟨1, Nat.one_lt_two⟩).image (fun q => (ex16DFA_B n₁ (by omega)).step q false))) := by
      rw [ex16_step_comp1 Nat.zero_lt_one (by omega) U ⟨0, Nat.zero_lt_one⟩ hU0 false, hstep0]
      simp only [↓reduceIte]
    rw [ih ((ex16DFA 1 n₁ Nat.zero_lt_one (by omega)).step U false) hs0 (by omega), hs1]; constructor
    · rintro ⟨q', hq'mem, hq'0, hq'eq⟩
      rcases Finset.mem_insert.mp hq'mem with rfl | hq'img; exact absurd rfl hq'0
      rcases Finset.mem_image.mp hq'img with ⟨q, hqU, rfl⟩
      have hq0 : q.val ≠ 0 := fun h0 => hq'0 (by simp [ex16DFA_B, h0])
      have hqstep : ((ex16DFA_B n₁ (by omega)).step q false).val = (q.val + 1) % n₁ := by
        simp [ex16DFA_B, finCycleStep, hq0]
      rw [hqstep] at hq'eq
      have hqlt : q.val + 1 < n₁ := by
        by_contra hge; have hqn : q.val + 1 = n₁ := by have := q.isLt; omega
        exact hq'0 (by rw [hqstep, hqn, Nat.mod_self])
      rw [Nat.mod_eq_of_lt hqlt] at hq'eq; exact ⟨q, hqU, hq0, by omega⟩
    · rintro ⟨q, hqU, hq0, hqeq⟩
      have hqstep : ((ex16DFA_B n₁ (by omega)).step q false).val = q.val + 1 := by
        simp [ex16DFA_B, finCycleStep, hq0, Nat.mod_eq_of_lt (by omega : q.val + 1 < n₁)]
      exact ⟨(ex16DFA_B n₁ (by omega)).step q false,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hqU), by rw [hqstep]; omega, by rw [hqstep]; omega⟩

/-- **Example 16 (Case `n₀ = 1`, `n₁ ≥ 2`):** When `n₀ = 1`, `rs59Lang (ex16DFA_A 1 _) = univ`,
and every finite DFA recognizing `kConcat ![ex16DFA_A 1, ex16DFA_B n₁]` requires at least
`2^(n₁ - 1)` states (`tauBound 2 ![1, n₁] = 2^(n₁ - 1)`). -/
theorem ex16_case_n0_one (n₁ : ℕ) (hn1 : 2 ≤ n₁) {Q' : Type} [Fintype Q'] (D : DFA Bool Q')
    (hD : D.accepts = kConcat (fun i : Fin 2 =>
      rs59Lang (ex16PairDFAs 1 n₁ Nat.zero_lt_one (by omega) i))) : 2 ^ (n₁ - 1) ≤ dfaSize D := by
  have hcardS : Fintype.card {S : Finset (Fin n₁) // (⟨0, by omega⟩ : Fin n₁) ∈ S} = 2 ^ (n₁ - 1) := by
    let f : Fin (n₁ - 1) → Fin n₁ := fun r => ⟨r.val + 1, by omega⟩
    let g : Fin n₁ → Fin (n₁ - 1) := fun q => ⟨q.val - 1, by omega⟩
    let e : {S : Finset (Fin n₁) // (⟨0, by omega⟩ : Fin n₁) ∈ S} ≃ Finset (Fin (n₁ - 1)) :=
      { toFun := fun S => (S.1.erase (⟨0, by omega⟩ : Fin n₁)).image g
        invFun := fun U => ⟨insert (⟨0, by omega⟩ : Fin n₁) (U.image f),
          Finset.mem_insert_self (⟨0, by omega⟩ : Fin n₁) (U.image f)⟩
        left_inv := fun S => Subtype.ext (by
          ext q; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, f, g]; constructor
          · rintro (rfl | ⟨r, ⟨y, ⟨hy0, hyS⟩, rfl⟩, hyq⟩); · exact S.2
            · have hy_pos : 1 ≤ y.val := Nat.pos_of_ne_zero (fun h => hy0 (Fin.ext h))
              exact (Fin.ext (by have := congrArg Fin.val hyq; dsimp only at this; omega) : y = q) ▸ hyS
          · intro hqS; by_cases hq0 : q.val = 0; · exact Or.inl (Fin.ext hq0)
            · refine Or.inr ⟨⟨q.val - 1, by omega⟩, ⟨q, ⟨fun h => hq0 (congrArg Fin.val h), hqS⟩, rfl⟩,
                Fin.ext (by dsimp only; omega)⟩)
        right_inv := fun U => by
          ext r; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_insert, f, g]; constructor
          · rintro ⟨q, ⟨hqne, (hq0 | ⟨r', hr'U, hr'q⟩)⟩, hqr⟩
            · exact absurd (Fin.ext (by have := congrArg Fin.val hq0; exact this)) hqne
            · have h1 := congrArg Fin.val hr'q; have h2 := congrArg Fin.val hqr; dsimp only at h1 h2
              exact (Fin.ext (by omega) : r' = r) ▸ hr'U
          · intro hrU; refine ⟨⟨r.val + 1, by omega⟩, ⟨fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega, Or.inr ⟨r, hrU, rfl⟩⟩,
              Fin.ext (by dsimp only; omega)⟩ }
    rw [Fintype.card_congr e, Fintype.card_finset, Fintype.card_fin]
  have hreach_all : ∀ (c : ℕ) (S : Finset (Fin n₁)), S.card = c → (⟨0, by omega⟩ : Fin n₁) ∈ S →
      ∃ w : List Bool, (ex16DFA 1 n₁ Nat.zero_lt_one (by omega)).eval w ⟨0, Nat.zero_lt_two⟩ =
          ({⟨0, Nat.zero_lt_one⟩} : Finset (Fin 1)) ∧
        (ex16DFA 1 n₁ Nat.zero_lt_one (by omega)).eval w ⟨1, Nat.one_lt_two⟩ = S := by
    intro c; induction c using Nat.strong_induction_on with
    | h c ih =>
      intro S hcard h0S; by_cases hS0 : S = {⟨0, by omega⟩}
      · refine ⟨[], ?_⟩; rw [RS59DFA.eval, RS59DFA.evalFrom_nil]
        have hs0 : (ex16DFA 1 n₁ Nat.zero_lt_one (by omega)).start ⟨0, Nat.zero_lt_two⟩ =
            ({⟨0, Nat.zero_lt_one⟩} : Finset (Fin 1)) := by
          dsimp only [ex16DFA, concatSubsetDFA, concatInitTuple]
          rw [epsPropagate_apply_zero]; simp [ex16PairDFAs, ex16DFA_A]
        have hs1 : (ex16DFA 1 n₁ Nat.zero_lt_one (by omega)).start ⟨1, Nat.one_lt_two⟩ =
            ({(⟨0, by omega⟩ : Fin n₁)} : Finset (Fin n₁)) := by
          dsimp only [ex16DFA, concatSubsetDFA, concatInitTuple]
          have hne : (⟨1, Nat.one_lt_two⟩ : Fin 2) ≠ ⟨0, Nat.zero_lt_two⟩ := by decide
          rw [epsPropagate_apply_succ, dite_eq_right_of_eq_false (eq_false hne)]; split_ifs with hacc
          · simp [ex16PairDFAs, ex16DFA_B]
          · exfalso; apply hacc; refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, by simp [ex16PairDFAs, ex16DFA_A]⟩
            have hs0' := hs0; dsimp only [ex16DFA, concatSubsetDFA, concatInitTuple] at hs0'
            exact hs0' ▸ Finset.mem_singleton_self _
        exact ⟨hs0, by rw [hs1, hS0]⟩
      · have hne : (S.erase ⟨0, by omega⟩).Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; apply hS0; ext x; rw [Finset.mem_singleton]
          exact ⟨fun hx => by_contra fun hx0 => Finset.notMem_empty x
            (hem ▸ Finset.mem_erase.mpr ⟨hx0, hx⟩), fun hx => hx ▸ h0S⟩
        obtain ⟨hm, _, hS'b, h0_nS', hS'c, hrec⟩ :=
          ex16_split_min hn1 (S.erase ⟨0, by omega⟩) hne (Finset.notMem_erase _ _)
        let m : Fin n₁ := (S.erase ⟨0, by omega⟩).min' hne
        let S' : Finset (Fin n₁) := ((S.erase ⟨0, by omega⟩).erase m).image (fun x => ⟨x.val - m.val, by omega⟩)
        have hS'lt : (insert (⟨0, by omega⟩ : Fin n₁) S').card < c := by
          have hce := Finset.card_erase_add_one h0S; rw [Finset.card_insert_of_notMem h0_nS', hS'c]; omega
        obtain ⟨w', hw0', hw1'⟩ := ih (insert ⟨0, by omega⟩ S').card hS'lt
          (insert ⟨0, by omega⟩ S') rfl (Finset.mem_insert_self _ _)
        refine ⟨w' ++ (true :: List.replicate (m.val - 1) false), ?_⟩; rw [rs59_eval_append]
        have hstepA : (ex16DFA_A 1 Nat.zero_lt_one).step ⟨0, Nat.zero_lt_one⟩ true =
            ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        obtain ⟨hr0, hr1⟩ := ex16_eval_ab_shift (le_refl 1) hn1
          ((ex16DFA 1 n₁ Nat.zero_lt_one (by omega)).eval w') ⟨0, Nat.zero_lt_one⟩
          ⟨0, Nat.zero_lt_one⟩ true m S' hw0' hstepA (Or.inl ⟨rfl, rfl⟩) hw1' hm hS'b
        have hrec' : insert m (S'.image ((finCycleStep n₁ (by omega))^[m.val])) = S.erase ⟨0, by omega⟩ := hrec
        refine ⟨hr0, ?_⟩; simp only [hr1, ↓reduceIte]; rw [hrec', Finset.insert_erase h0S]
  choose w hw0 hw1 using fun S : {S : Finset (Fin n₁) // (⟨0, by omega⟩ : Fin n₁) ∈ S} =>
    hreach_all S.1.card S.1 rfl S.2
  rw [← hcardS]
  refine myhill_nerode_dfa_card_lower_bound
    (kConcat (fun i : Fin 2 => rs59Lang (ex16PairDFAs 1 n₁ Nat.zero_lt_one (by omega) i))) D hD w ?_
  intro S T hST
  have hdiff : ∃ q : Fin n₁, (q ∈ S.1 ∧ q ∉ T.1) ∨ (q ∈ T.1 ∧ q ∉ S.1) := by
    by_contra hnone; apply hST; apply Subtype.ext; ext q
    exact ⟨fun hqS => by_contra fun hqT => hnone ⟨q, Or.inl ⟨hqS, hqT⟩⟩,
      fun hqT => by_contra fun hqS => hnone ⟨q, Or.inr ⟨hqT, hqS⟩⟩⟩
  obtain ⟨q, hq_side⟩ := hdiff
  have hq0 : q ≠ ⟨0, by omega⟩ := fun h => by
    rcases hq_side with ⟨_, hT⟩ | ⟨_, hS⟩; exact hT (h ▸ T.2); exact hS (h ▸ S.2)
  have hq_pos : 1 ≤ q.val := Nat.pos_of_ne_zero (fun h => hq0 (Fin.ext h))
  refine ⟨List.replicate (n₁ - 1 - q.val) false, ?_⟩
  have hacc : ∀ U : {S : Finset (Fin n₁) // (⟨0, by omega⟩ : Fin n₁) ∈ S},
      w U ++ List.replicate (n₁ - 1 - q.val) false ∈
      kConcat (fun i : Fin 2 => rs59Lang (ex16PairDFAs 1 n₁ Nat.zero_lt_one (by omega) i)) ↔ q ∈ U.1 := fun U => by
    rw [ex16_mem_kConcat_iff Nat.zero_lt_one (by omega) (w U) _ _ rfl,
      ex16_eval_false_tail_fin1 hn1 (n₁ - 1 - q.val) _ (hw0 U) (by omega), hw1 U]
    exact ⟨fun ⟨q', hq'U, _, _⟩ => (Fin.ext (by omega) : q' = q) ▸ hq'U,
      fun hqU => ⟨q, hqU, by omega, by omega⟩⟩
  rw [hacc S, hacc T]
  rcases hq_side with ⟨hqS, hqT⟩ | ⟨hqT, hqS⟩
  · exact ⟨fun _ => hqT, fun _ => hqS⟩
  · exact ⟨fun h => False.elim (hqS h), fun h => False.elim (h hqT)⟩

private lemma ex16_eval_true_below {n₀ n₁ : ℕ} (hn0 : 2 ≤ n₀) (hn1 : 2 ≤ n₁) :
    ∀ (t : ℕ) (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i))) (j : Fin n₀),
      T ⟨0, Nat.zero_lt_two⟩ = {j} → (hlt : j.val + t < n₀ - 1) →
      ((ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate t true)
          ⟨0, Nat.zero_lt_two⟩ = ({(⟨j.val + t, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) ∧
        (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate t true)
          ⟨1, Nat.one_lt_two⟩ = ((T ⟨1, Nat.one_lt_two⟩).image ((finCycleStep n₁ (by omega))^[t]) :
            Finset (Fin n₁))) := by
  intro t; induction t with
  | zero =>
    intro T j hj _; rw [List.replicate_zero, RS59DFA.evalFrom_nil]
    exact ⟨by simpa [Fin.ext_iff] using hj, by ext x; simp⟩
  | succ t ih =>
    intro T j hj hlt; rw [list_replicate_succ_append, RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
    obtain ⟨ih0, ih1⟩ := ih T j hj (by omega)
    have hs0 := ex16_step_comp0 (by omega) (by omega) _ ⟨j.val + t, by omega⟩ ih0 true
    have hs1 := ex16_step_comp1 (by omega) (by omega) _ ⟨j.val + t, by omega⟩ ih0 true
    have hstep0 : (ex16DFA_A n₀ (by omega)).step ⟨j.val + t, by omega⟩ true = ⟨j.val + (t + 1), by omega⟩ := by
      ext; simp [ex16DFA_A, finCycleStep, Nat.mod_eq_of_lt (by omega : j.val + t + 1 < n₀)]; omega
    have hne : (⟨j.val + (t + 1), by omega⟩ : Fin n₀) ≠ ⟨n₀ - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [hstep0] at hs0 hs1; simp only [hne, ↓reduceIte] at hs1; refine ⟨hs0, ?_⟩; rw [hs1, ih1]
    rw [Finset.image_image]; apply Finset.image_congr; intro q _
    simp [ex16DFA_B, (Function.iterate_succ_apply' _ _ _).symm]

private lemma ex16_eval_true_to_end {n₀ n₁ : ℕ} (hn0 : 2 ≤ n₀) (hn1 : 2 ≤ n₁)
    (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i)))
    (hT0 : T ⟨0, Nat.zero_lt_two⟩ = ({(⟨0, by omega⟩ : Fin n₀)} : Finset (Fin n₀))) :
    (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate (n₀ - 1) true)
      ⟨0, Nat.zero_lt_two⟩ = ({(⟨n₀ - 1, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) ∧
    (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate (n₀ - 1) true)
      ⟨1, Nat.one_lt_two⟩ = (insert (⟨0, by omega⟩ : Fin n₁)
        ((T ⟨1, Nat.one_lt_two⟩).image ((finCycleStep n₁ (by omega))^[n₀ - 1])) : Finset (Fin n₁)) := by
  have hrep : List.replicate (n₀ - 1) true = List.replicate (n₀ - 2) true ++ [true] := by
    rw [← list_replicate_succ_append, show n₀ - 2 + 1 = n₀ - 1 by omega]
  rw [hrep, RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
  obtain ⟨hb0, hb1⟩ := ex16_eval_true_below hn0 hn1 (n₀ - 2) T ⟨0, by omega⟩ hT0 (by simp; omega)
  have hb0' : (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate (n₀ - 2) true)
      ⟨0, Nat.zero_lt_two⟩ = ({(⟨n₀ - 2, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) := by simpa using hb0
  have hstep : (ex16DFA_A n₀ (by omega)).step ⟨n₀ - 2, by omega⟩ true = ⟨n₀ - 1, by omega⟩ := by
    ext; simp [ex16DFA_A, finCycleStep, show n₀ - 2 + 1 = n₀ - 1 by omega,
      Nat.mod_eq_of_lt (by omega : n₀ - 1 < n₀)]
  have hs0 := ex16_step_comp0 (by omega) (by omega) _ ⟨n₀ - 2, by omega⟩ hb0' true
  have hs1 := ex16_step_comp1 (by omega) (by omega) _ ⟨n₀ - 2, by omega⟩ hb0' true
  rw [hstep] at hs0 hs1; simp only [↓reduceIte, hb1] at hs1; refine ⟨hs0, ?_⟩; rw [hs1]; congr 1
  rw [Finset.image_image]; apply Finset.image_congr; intro q _
  simp [ex16DFA_B, ← Function.iterate_succ_apply', show n₀ - 2 + 1 = n₀ - 1 by omega]

private lemma ex16_eval_true_base {n₀ n₁ : ℕ} (hn0 : 2 ≤ n₀) (hn1 : 2 ≤ n₁) :
    ∀ t : ℕ, (ht : t ≤ n₀ - 1) →
    ((ex16DFA n₀ n₁ (by omega) (by omega)).eval (List.replicate t true) ⟨0, Nat.zero_lt_two⟩ =
        ({(⟨t, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) ∧
      (ex16DFA n₀ n₁ (by omega) (by omega)).eval (List.replicate t true) ⟨1, Nat.one_lt_two⟩ =
        (if t = n₀ - 1 then {(⟨0, by omega⟩ : Fin n₁)} else ∅ : Finset (Fin n₁))) := by
  intro t; induction t with
  | zero =>
    intro _; rw [List.replicate_zero, RS59DFA.eval, RS59DFA.evalFrom_nil]
    have hs0 : (ex16DFA n₀ n₁ (by omega) (by omega)).start ⟨0, Nat.zero_lt_two⟩ =
        ({(⟨0, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) := by
      dsimp only [ex16DFA, concatSubsetDFA, concatInitTuple]
      rw [epsPropagate_apply_zero]; simp [ex16PairDFAs, ex16DFA_A]
    have hs1 : (ex16DFA n₀ n₁ (by omega) (by omega)).start ⟨1, Nat.one_lt_two⟩ = (∅ : Finset (Fin n₁)) := by
      dsimp only [ex16DFA, concatSubsetDFA, concatInitTuple]
      have hne : (⟨1, Nat.one_lt_two⟩ : Fin 2) ≠ ⟨0, Nat.zero_lt_two⟩ := by decide
      rw [epsPropagate_apply_succ, dite_eq_right_of_eq_false (eq_false hne)]; split_ifs with hacc
      · exfalso; have hs0' := hs0; dsimp only [ex16DFA, concatSubsetDFA, concatInitTuple] at hs0'
        rw [hs0'] at hacc; rcases hacc with ⟨q, hq, hqa⟩; rw [Finset.mem_singleton] at hq; subst hq
        simp [ex16PairDFAs, ex16DFA_A] at hqa; omega
      · rfl
    exact ⟨hs0, by simp only [hs1, show (0 : ℕ) ≠ n₀ - 1 by omega, ↓reduceIte]⟩
  | succ t ih =>
    intro ht; obtain ⟨ih0, ih1⟩ := ih (by omega)
    rw [list_replicate_succ_append, rs59_eval_append, rs59_evalFrom_singleton]
    have hstep0 : (ex16DFA_A n₀ (by omega)).step ⟨t, by omega⟩ true = ⟨t + 1, by omega⟩ := by
      ext; simp [ex16DFA_A, finCycleStep, Nat.mod_eq_of_lt (by omega : t + 1 < n₀)]
    have hs0 := ex16_step_comp0 (by omega) (by omega) _ ⟨t, by omega⟩ ih0 true
    have hs1 := ex16_step_comp1 (by omega) (by omega) _ ⟨t, by omega⟩ ih0 true
    rw [hstep0] at hs0 hs1; refine ⟨hs0, ?_⟩
    rw [hs1, ih1]; simp only [show t ≠ n₀ - 1 by omega, ↓reduceIte, Finset.image_empty]
    by_cases hteq : t + 1 = n₀ - 1; · simp [hteq]
    · simp only [hteq, show (⟨t + 1, by omega⟩ : Fin n₀) ≠ ⟨n₀ - 1, by omega⟩ from
        fun h => hteq (congrArg Fin.val h), ↓reduceIte]

private lemma ex16_eval_true_tail {n₀ n₁ : ℕ} (hn0 : 2 ≤ n₀) (hn1 : 2 ≤ n₁) :
    ∀ (m : ℕ) (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i))), m ≤ n₁ - 1 →
      ((⟨n₁ - 1, by omega⟩ : Fin n₁) ∈
        (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate m true) ⟨1, Nat.one_lt_two⟩ ↔
        ∃ r : Fin n₁, r ∈ T ⟨1, Nat.one_lt_two⟩ ∧ (finCycleStep n₁ (by omega))^[m] r = ⟨n₁ - 1, by omega⟩) := by
  intro m; induction m with
  | zero =>
    intro T _; rw [List.replicate_zero, RS59DFA.evalFrom_nil]; simp only [Function.iterate_zero, id_eq]
    exact ⟨fun h => ⟨(⟨n₁ - 1, by omega⟩ : Fin n₁), h, rfl⟩, fun ⟨r, hr, heq⟩ => heq ▸ hr⟩
  | succ m ih =>
    intro T hm; rw [List.replicate_succ, RS59DFA.evalFrom_cons]
    rw [ih ((ex16DFA n₀ n₁ (by omega) (by omega)).step T true) (by omega)]
    have himg_eq : (T ⟨1, Nat.one_lt_two⟩).image (fun q => (ex16DFA_B n₁ (by omega)).step q true) =
        (T ⟨1, Nat.one_lt_two⟩).image (finCycleStep n₁ (by omega)) := by ext y; simp [ex16DFA_B]
    have hsub1 : (T ⟨1, Nat.one_lt_two⟩).image (finCycleStep n₁ (by omega)) ⊆
        (ex16DFA n₀ n₁ (by omega) (by omega)).step T true ⟨1, Nat.one_lt_two⟩ := fun x hx => by
      dsimp only [ex16DFA, concatSubsetDFA, RS59DFA.step]; rw [concatStepTuple_succ_apply]
      dsimp only [ex16PairDFAs]; rw [himg_eq]
      by_cases hacc : ∃ q ∈ concatStepTuple (ex16PairDFAs n₀ n₁ (by omega) (by omega)) T true
          ⟨0, Nat.zero_lt_two⟩, (ex16DFA_A n₀ (by omega)).accept q = true
      · simp only [hacc, ↓reduceIte]; exact Finset.mem_insert_of_mem hx
      · simp only [hacc, ↓reduceIte]; exact hx
    have hsub2 : (ex16DFA n₀ n₁ (by omega) (by omega)).step T true ⟨1, Nat.one_lt_two⟩ ⊆
        insert (⟨0, by omega⟩ : Fin n₁) ((T ⟨1, Nat.one_lt_two⟩).image (finCycleStep n₁ (by omega))) :=
      fun x hx => by
        dsimp only [ex16DFA, concatSubsetDFA, RS59DFA.step] at hx; rw [concatStepTuple_succ_apply] at hx
        dsimp only [ex16PairDFAs] at hx; rw [himg_eq] at hx
        by_cases hacc : ∃ q ∈ concatStepTuple (ex16PairDFAs n₀ n₁ (by omega) (by omega)) T true
            ⟨0, Nat.zero_lt_two⟩, (ex16DFA_A n₀ (by omega)).accept q = true
        · simp only [hacc, ↓reduceIte] at hx; exact hx
        · simp only [hacc, ↓reduceIte] at hx; exact Finset.mem_insert_of_mem hx
    constructor
    · rintro ⟨r', hr'mem, hr'eq⟩; rcases Finset.mem_insert.mp (hsub2 hr'mem) with rfl | hr'img
      · exfalso; have hval := congrArg Fin.val hr'eq; rw [iterate_finCycleStep] at hval; dsimp only at hval
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m < n₁)] at hval; omega
      · rcases Finset.mem_image.mp hr'img with ⟨r, hr, hrr'⟩
        exact ⟨r, hr, by rw [Function.iterate_succ_apply, hrr']; exact hr'eq⟩
    · rintro ⟨r, hr, hreq⟩; exact ⟨finCycleStep n₁ (by omega) r, hsub1 (Finset.mem_image_of_mem _ hr),
        by rw [← Function.iterate_succ_apply]; exact hreq⟩

private lemma ex16_collapse_false {n₀ n₁ : ℕ} (hn0 : 2 ≤ n₀) (hn1 : 2 ≤ n₁)
    (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i))) (j : Fin n₀) (hT0 : T ⟨0, Nat.zero_lt_two⟩ = {j}) :
    ∀ t : ℕ, ((ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate t false) ⟨0, Nat.zero_lt_two⟩ =
        (if t = 0 then {j} else if j.val = n₀ - 1 then {(⟨n₀ - 1, by omega⟩ : Fin n₀)}
          else {(⟨0, by omega⟩ : Fin n₀)})) ∧
      (∀ q : Fin n₁, q ∈ (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate t false)
        ⟨1, Nat.one_lt_two⟩ → q.val = 0 ∨ t < q.val) ∧
      (1 ≤ t → j.val = n₀ - 1 → (⟨0, by omega⟩ : Fin n₁) ∈
        (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate t false) ⟨1, Nat.one_lt_two⟩) := by
  intro t; induction t with
  | zero =>
    rw [List.replicate_zero, RS59DFA.evalFrom_nil]
    refine ⟨by rw [hT0]; rfl, fun q _ => ?_, fun h => by omega⟩
    exact if h0 : q.val = 0 then Or.inl h0 else Or.inr (Nat.pos_of_ne_zero h0)
  | succ t ih =>
    obtain ⟨ih0, ih_b, _⟩ := ih; rw [list_replicate_succ_append, RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
    let T' := (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate t false)
    have hstep_b : ∀ y ∈ T' ⟨1, Nat.one_lt_two⟩, ((ex16DFA_B n₁ (by omega)).step y false).val = 0 ∨
        t + 1 < ((ex16DFA_B n₁ (by omega)).step y false).val := by
      intro y hy; rcases ih_b y hy with hy0 | hyt
      · left; simp [ex16DFA_B, hy0]
      · by_cases hyn : y.val + 1 = n₁
        · left; simp [ex16DFA_B, finCycleStep, show y.val ≠ 0 by omega, hyn]
        · right; have := y.isLt; simp [ex16DFA_B, finCycleStep, show y.val ≠ 0 by omega,
            Nat.mod_eq_of_lt (by omega : y.val + 1 < n₁)]; omega
    by_cases hjf : j.val = n₀ - 1
    · have hT'0 : T' ⟨0, Nat.zero_lt_two⟩ = ({(⟨n₀ - 1, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) := by
        change (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate t false) ⟨0, Nat.zero_lt_two⟩ = _
        rw [ih0]; split_ifs
        · exact congrArg singleton (Fin.ext hjf)
        · rfl
      have hstep : (ex16DFA_A n₀ (by omega)).step ⟨n₀ - 1, by omega⟩ false = ⟨n₀ - 1, by omega⟩ := by
        simp [ex16DFA_A]
      have hs0 := ex16_step_comp0 (by omega) (by omega) T' ⟨n₀ - 1, by omega⟩ hT'0 false
      have hs1 := ex16_step_comp1 (by omega) (by omega) T' ⟨n₀ - 1, by omega⟩ hT'0 false
      rw [hstep] at hs0 hs1; simp only [Nat.add_one_ne_zero, ↓reduceIte, hjf] at hs1 ⊢
      refine ⟨hs0, fun q hq => ?_, fun _ _ => hs1 ▸ Finset.mem_insert_self _ _⟩
      rw [hs1, Finset.mem_insert, Finset.mem_image] at hq
      rcases hq with rfl | ⟨y, hy, rfl⟩; exact Or.inl rfl; exact hstep_b y hy
    · let j_cur : Fin n₀ := if t = 0 then j else ⟨0, by omega⟩
      have hjc_ne : j_cur.val ≠ n₀ - 1 := by
        dsimp only [j_cur]; by_cases ht0 : t = 0 <;> simp [ht0, hjf, show (0 : ℕ) ≠ n₀ - 1 by omega]
      have hT'0 : T' ⟨0, Nat.zero_lt_two⟩ = {j_cur} := by
        change (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T (List.replicate t false) ⟨0, Nat.zero_lt_two⟩ = _
        rw [ih0]; dsimp only [j_cur]; by_cases ht0 : t = 0 <;> simp [ht0, hjf]
      have hstep : (ex16DFA_A n₀ (by omega)).step j_cur false = ⟨0, by omega⟩ := by simp [ex16DFA_A, hjc_ne]
      have h0ne : (⟨0, by omega⟩ : Fin n₀) ≠ ⟨n₀ - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hs0 := ex16_step_comp0 (by omega) (by omega) T' j_cur hT'0 false
      have hs1 := ex16_step_comp1 (by omega) (by omega) T' j_cur hT'0 false
      rw [hstep] at hs0 hs1; simp only [h0ne, ↓reduceIte] at hs1
      refine ⟨?_, fun q hq => ?_, fun _ h => absurd h hjf⟩
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, hjf]; exact hs0
      · rw [hs1, Finset.mem_image] at hq; rcases hq with ⟨y, hy, rfl⟩; exact hstep_b y hy

private lemma ex16_distinguish_comp0_lt {n₀ n₁ : ℕ} (hn0 : 2 ≤ n₀) (hn1 : 2 ≤ n₁)
    (T₁ T₂ : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i))) (j₁ j₂ : Fin n₀)
    (hj₁ : T₁ ⟨0, Nat.zero_lt_two⟩ = {j₁}) (hj₂ : T₂ ⟨0, Nat.zero_lt_two⟩ = {j₂}) (hjlt : j₁.val < j₂.val) :
    ∃ z : List Bool,
      ((⟨n₁ - 1, by omega⟩ : Fin n₁) ∈
        (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T₁ z ⟨1, Nat.one_lt_two⟩) ↔
      ((⟨n₁ - 1, by omega⟩ : Fin n₁) ∉
        (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T₂ z ⟨1, Nat.one_lt_two⟩) := by
  have hj2lt : j₂.val < n₀ := j₂.isLt; have hj1lt : j₁.val < n₀ := j₁.isLt
  let tailLen := if n₀ % n₁ = 0 then n₁ - 2 else n₁ - 1
  refine ⟨List.replicate (n₀ - 1 - j₂.val) true ++ List.replicate n₁ false ++
    List.replicate n₀ true ++ List.replicate tailLen true, ?_⟩
  have hpref1 := ex16_eval_true_below hn0 hn1 (n₀ - 1 - j₂.val) T₁ j₁ hj₁ (by omega)
  have hpref2_0 : (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T₂
      (List.replicate (n₀ - 1 - j₂.val) true) ⟨0, Nat.zero_lt_two⟩ =
      ({(⟨n₀ - 1, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) := by
    by_cases hj2eq : j₂.val = n₀ - 1
    · simp only [hj2eq, Nat.sub_self, List.replicate_zero, RS59DFA.evalFrom_nil]
      rw [hj₂]; congr 1; exact Fin.ext hj2eq
    · rw [show n₀ - 1 - j₂.val = (n₀ - 2 - j₂.val) + 1 by omega, list_replicate_succ_append,
        RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
      have hb := ex16_eval_true_below hn0 hn1 (n₀ - 2 - j₂.val) T₂ j₂ hj₂ (by omega)
      have hb' : (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T₂ (List.replicate (n₀ - 2 - j₂.val) true)
          ⟨0, Nat.zero_lt_two⟩ = ({(⟨n₀ - 2, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) := by
        rw [hb.1]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [ex16_step_comp0 (by omega) (by omega) _ ⟨n₀ - 2, by omega⟩ hb' true]; congr 1; ext
      simp [ex16DFA_A, finCycleStep, show n₀ - 2 + 1 = n₀ - 1 by omega, Nat.mod_eq_of_lt (by omega : n₀ - 1 < n₀)]
  obtain ⟨hc1_0, hc1_sub, _⟩ := ex16_collapse_false hn0 hn1
    ((ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T₁ (List.replicate (n₀ - 1 - j₂.val) true))
    ⟨j₁.val + (n₀ - 1 - j₂.val), by omega⟩ hpref1.1 n₁
  obtain ⟨hc2_0, hc2_sub, hc2_0in⟩ := ex16_collapse_false hn0 hn1
    ((ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T₂ (List.replicate (n₀ - 1 - j₂.val) true))
    ⟨n₀ - 1, by omega⟩ hpref2_0 n₁
  let W₁ := (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom
    ((ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T₁ (List.replicate (n₀ - 1 - j₂.val) true))
    (List.replicate n₁ false)
  let W₂ := (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom
    ((ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom T₂ (List.replicate (n₀ - 1 - j₂.val) true))
    (List.replicate n₁ false)
  have hmid1_eq0 : W₁ ⟨0, Nat.zero_lt_two⟩ = ({(⟨0, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) := by
    have hne : j₁.val + (n₀ - 1 - j₂.val) ≠ n₀ - 1 := by omega
    dsimp only [W₁]; simp only [hc1_0, show n₁ ≠ 0 by omega, hne, ↓reduceIte]
  have hmid1_sub : W₁ ⟨1, Nat.one_lt_two⟩ ⊆ ({(⟨0, by omega⟩ : Fin n₁)} : Finset (Fin n₁)) := fun q hq =>
    Finset.mem_singleton.mpr ((hc1_sub q hq).elim (fun h => Fin.ext h) fun h => by have := q.isLt; omega)
  have hmid2_eq0 : W₂ ⟨0, Nat.zero_lt_two⟩ = ({(⟨n₀ - 1, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) := by
    dsimp only [W₂]; simp only [hc2_0, show n₁ ≠ 0 by omega, ↓reduceIte]
  have hmid2_eq1 : W₂ ⟨1, Nat.one_lt_two⟩ = ({(⟨0, by omega⟩ : Fin n₁)} : Finset (Fin n₁)) := by
    ext q; rw [Finset.mem_singleton]
    exact ⟨fun hq => (hc2_sub q hq).elim (fun h => Fin.ext h) fun h => by have := q.isLt; omega,
      fun hq => hq ▸ hc2_0in (by omega) rfl⟩
  have ha2 : (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom W₂ (List.replicate n₀ true) ⟨1, Nat.one_lt_two⟩ =
      (insert (⟨0, by omega⟩ : Fin n₁) {(⟨n₀ % n₁, Nat.mod_lt _ (by omega)⟩ : Fin n₁)} : Finset (Fin n₁)) := by
    have hrep2 : List.replicate n₀ true = [true] ++ List.replicate (n₀ - 1) true := by
      rw [← List.replicate_one, ← List.replicate_add, show 1 + (n₀ - 1) = n₀ by omega]
    rw [hrep2, RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
    have hstepA1 : (ex16DFA_A n₀ (by omega)).step ⟨n₀ - 1, by omega⟩ true = ⟨0, by omega⟩ := by
      ext; simp [ex16DFA_A, finCycleStep, show n₀ - 1 + 1 = n₀ by omega]
    have h0ne : (⟨0, by omega⟩ : Fin n₀) ≠ ⟨n₀ - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hs10 := ex16_step_comp0 (by omega) (by omega) W₂ ⟨n₀ - 1, by omega⟩ hmid2_eq0 true
    have hs11 := ex16_step_comp1 (by omega) (by omega) W₂ ⟨n₀ - 1, by omega⟩ hmid2_eq0 true
    rw [hstepA1] at hs10 hs11; simp only [h0ne, ↓reduceIte, hmid2_eq1, Finset.image_singleton] at hs11
    obtain ⟨_, he1⟩ := ex16_eval_true_to_end hn0 hn1 _ hs10
    rw [he1, hs11, Finset.image_singleton]; congr 2
    ext; simp [ex16DFA_B, finCycleStep, iterate_finCycleStep, show 1 + (n₀ - 1) = n₀ by omega]
  have ha1 : (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom W₁ (List.replicate n₀ true) ⟨1, Nat.one_lt_two⟩ =
      (insert (⟨1, by omega⟩ : Fin n₁) ((W₁ ⟨1, Nat.one_lt_two⟩).image ((finCycleStep n₁ (by omega))^[n₀])) :
        Finset (Fin n₁)) := by
    have hrep1 : List.replicate n₀ true = List.replicate (n₀ - 1) true ++ [true] := by
      rw [← list_replicate_succ_append, show n₀ - 1 + 1 = n₀ by omega]
    rw [hrep1, RS59DFA.evalFrom_append, rs59_evalFrom_singleton]
    obtain ⟨he0, he1⟩ := ex16_eval_true_to_end hn0 hn1 W₁ hmid1_eq0
    have hstepA : (ex16DFA_A n₀ (by omega)).step ⟨n₀ - 1, by omega⟩ true = ⟨0, by omega⟩ := by
      ext; simp [ex16DFA_A, finCycleStep, show n₀ - 1 + 1 = n₀ by omega]
    have h0ne : (⟨0, by omega⟩ : Fin n₀) ≠ ⟨n₀ - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hs := ex16_step_comp1 (by omega) (by omega) _ ⟨n₀ - 1, by omega⟩ he0 true
    rw [hstepA, he1, Finset.image_insert] at hs; simp only [h0ne, ↓reduceIte] at hs
    rw [hs]; congr 1
    · ext; simp [ex16DFA_B, finCycleStep, Nat.mod_eq_of_lt hn1]
    · rw [Finset.image_image]; apply Finset.image_congr; intro z _
      simp [ex16DFA_B, ← Function.iterate_succ_apply', show n₀ - 1 + 1 = n₀ by omega]
  simp only [RS59DFA.evalFrom_append]
  change _ ∈ (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom
      ((ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom W₁ (List.replicate n₀ true))
      (List.replicate tailLen true) ⟨1, Nat.one_lt_two⟩ ↔
    _ ∉ (ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom
      ((ex16DFA n₀ n₁ (by omega) (by omega)).evalFrom W₂ (List.replicate n₀ true))
      (List.replicate tailLen true) ⟨1, Nat.one_lt_two⟩
  rw [ex16_eval_true_tail hn0 hn1 tailLen _ (by dsimp only [tailLen]; split_ifs <;> omega),
    ex16_eval_true_tail hn0 hn1 tailLen _ (by dsimp only [tailLen]; split_ifs <;> omega), ha1, ha2]
  by_cases hdiv : n₀ % n₁ = 0
  · simp only [tailLen, hdiv, ↓reduceIte]
    have hT1 : ∃ r : Fin n₁, r ∈ insert (⟨1, by omega⟩ : Fin n₁)
        ((W₁ ⟨1, Nat.one_lt_two⟩).image ((finCycleStep n₁ (by omega))^[n₀])) ∧
        (finCycleStep n₁ (by omega))^[n₁ - 2] r = ⟨n₁ - 1, by omega⟩ :=
      ⟨⟨1, by omega⟩, Finset.mem_insert_self _ _, by
        rw [Fin.ext_iff, iterate_finCycleStep]; dsimp only
        rw [Nat.mod_eq_of_lt (by omega : 1 + (n₁ - 2) < n₁)]; omega⟩
    have hT2 : ¬ ∃ r : Fin n₁, r ∈ (insert (⟨0, by omega⟩ : Fin n₁)
        ({(⟨n₀ % n₁, Nat.mod_lt _ (by omega)⟩ : Fin n₁)} : Finset (Fin n₁)) : Finset (Fin n₁)) ∧
        (finCycleStep n₁ (by omega))^[n₁ - 2] r = ⟨n₁ - 1, by omega⟩ := by
      rintro ⟨r, hr, hreq⟩
      have hr0 : r = ⟨0, by omega⟩ := by
        rcases Finset.mem_insert.mp hr with rfl | hr'; rfl
        rw [Finset.mem_singleton] at hr'; rw [hr']; ext; exact hdiv
      rw [hr0, Fin.ext_iff, iterate_finCycleStep] at hreq; dsimp only at hreq
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n₁ - 2 < n₁)] at hreq; omega
    simp only [hdiv] at hT2; exact ⟨fun _ h => hT2 h, fun _ => hT1⟩
  · simp only [tailLen, hdiv, ↓reduceIte]
    have hT2 : ∃ r : Fin n₁, r ∈ (insert (⟨0, by omega⟩ : Fin n₁)
        ({(⟨n₀ % n₁, Nat.mod_lt _ (by omega)⟩ : Fin n₁)} : Finset (Fin n₁)) : Finset (Fin n₁)) ∧
        (finCycleStep n₁ (by omega))^[n₁ - 1] r = ⟨n₁ - 1, by omega⟩ :=
      ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _, by
        rw [Fin.ext_iff, iterate_finCycleStep]; dsimp only
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n₁ - 1 < n₁)]⟩
    have hT1 : ¬ ∃ r : Fin n₁, r ∈ insert (⟨1, by omega⟩ : Fin n₁)
        ((W₁ ⟨1, Nat.one_lt_two⟩).image ((finCycleStep n₁ (by omega))^[n₀])) ∧
        (finCycleStep n₁ (by omega))^[n₁ - 1] r = ⟨n₁ - 1, by omega⟩ := by
      rintro ⟨r, hr, hreq⟩; rcases Finset.mem_insert.mp hr with rfl | hr_img
      · rw [Fin.ext_iff, iterate_finCycleStep] at hreq; dsimp only at hreq
        rw [show 1 + (n₁ - 1) = n₁ by omega, Nat.mod_self] at hreq; omega
      · rcases Finset.mem_image.mp hr_img with ⟨u, huU, rfl⟩
        have hu0 : u = ⟨0, by omega⟩ := Finset.mem_singleton.mp (hmid1_sub huU)
        rw [hu0, Fin.ext_iff, iterate_finCycleStep, iterate_finCycleStep] at hreq
        dsimp only at hreq; simp only [Nat.zero_add, Nat.mod_add_mod] at hreq
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : n₁ - 1 < n₁)] at hreq
        have hn0m := Nat.mod_lt n₀ (by omega : 0 < n₁)
        rw [show n₀ % n₁ + (n₁ - 1) = n₁ + (n₀ % n₁ - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hreq; omega
    exact ⟨fun h => False.elim (hT1 h), fun h => False.elim (h hT2)⟩

/-- **Example 16 (`thm:two_nase`, Case `n₀, n₁ ≥ 2`):** Reachability and pairwise distinguishability
in `concatSubsetDFA` for the binary concatenation witness (`2 ≤ n₀`, `2 ≤ n₁`), proving exact
state complexity `#τ₂(![n₀, n₁]) = (n₀ - 1) 2^{n₁} + 2^{n₁ - 1}`. -/
theorem ex16_tight_state_complexity (n₀ n₁ : ℕ) (hn0 : 2 ≤ n₀) (hn1 : 2 ≤ n₁)
    {Q' : Type} [Fintype Q'] (D : DFA Bool Q')
    (hD : D.accepts = kConcat (fun i : Fin 2 =>
      rs59Lang (ex16PairDFAs n₀ n₁ (by omega) (by omega) i))) :
    tauBound (le_refl 2) ![n₀, n₁] ≤ dfaSize D := by
  let A := ex16PairDFAs n₀ n₁ (by omega) (by omega)
  have hvalid_shape : ∀ (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i))),
      IsValidTuple Nat.zero_lt_two A T → ∃ j : Fin n₀, T ⟨0, Nat.zero_lt_two⟩ = {j} ∧
        (j.val = n₀ - 1 → (⟨0, by omega⟩ : Fin n₁) ∈ T ⟨1, Nat.one_lt_two⟩) := by
    intro T hT; obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hT.head_card
    exact ⟨j, hj, fun hjf0 => hT.accept_next (by omega : 0 + 1 < 2)
      ⟨j, hj ▸ Finset.mem_singleton_self _, by simp [A, ex16PairDFAs, ex16DFA_A, hjf0]⟩⟩
  have hreach : ∀ (c : ℕ) (T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i))),
      IsValidTuple Nat.zero_lt_two A T → (T ⟨1, Nat.one_lt_two⟩).card = c →
      ∃ w : List Bool, (ex16DFA n₀ n₁ (by omega) (by omega)).eval w = T := by
    intro c; induction c using Nat.strong_induction_on with
    | h c ih =>
      intro T hT hcard; obtain ⟨j, hj0, hjf0⟩ := hvalid_shape T hT
      have make_ext : ∀ (w : List Bool) (j' : Fin n₀) (S' : Finset (Fin n₁)),
          (ex16DFA n₀ n₁ (by omega) (by omega)).eval w ⟨0, Nat.zero_lt_two⟩ = {j'} →
          (ex16DFA n₀ n₁ (by omega) (by omega)).eval w ⟨1, Nat.one_lt_two⟩ = S' →
          j' = j → S' = T ⟨1, Nat.one_lt_two⟩ → (ex16DFA n₀ n₁ (by omega) (by omega)).eval w = T := by
        intro w j' S' h0 h1 rfl rfl; funext ⟨iv, ilt⟩; cases iv with
        | zero => exact h0.trans hj0.symm | succ iv' => cases iv' with | zero => exact h1 | succ _ => omega
      by_cases hS_empty : T ⟨1, Nat.one_lt_two⟩ = ∅
      · have hjlt : j.val < n₀ - 1 := by
          by_contra hge; have h0in := hjf0 (by have := j.isLt; omega)
          rw [hS_empty] at h0in; exact Finset.notMem_empty _ h0in
        obtain ⟨hb0, hb1⟩ := ex16_eval_true_base hn0 hn1 j.val (by omega)
        exact ⟨List.replicate j.val true, make_ext _ j ∅ hb0
          (by simp only [hb1, show j.val ≠ n₀ - 1 by omega, ↓reduceIte]) rfl hS_empty.symm⟩
      · have step1_f0 : ∀ (S : Finset (Fin n₁)), S.card = c → (⟨0, by omega⟩ : Fin n₁) ∈ S →
            ∃ w, (ex16DFA n₀ n₁ (by omega) (by omega)).eval w ⟨0, Nat.zero_lt_two⟩ =
                ({(⟨n₀ - 1, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) ∧
              (ex16DFA n₀ n₁ (by omega) (by omega)).eval w ⟨1, Nat.one_lt_two⟩ = S := by
          intro S hSc h0S; by_cases hS0 : S = {⟨0, by omega⟩}
          · obtain ⟨hb0, hb1⟩ := ex16_eval_true_base hn0 hn1 (n₀ - 1) (le_refl _)
            exact ⟨List.replicate (n₀ - 1) true, hb0, by simp only [hb1, ↓reduceIte, hS0]⟩
          · have hne : (S.erase ⟨0, by omega⟩).Nonempty := by
              by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
              apply hS0; ext x; rw [Finset.mem_singleton]
              exact ⟨fun hx => by_contra fun hx0 => Finset.notMem_empty x
                (hem ▸ Finset.mem_erase.mpr ⟨hx0, hx⟩), fun hx => hx ▸ h0S⟩
            obtain ⟨hm, _, hS'b, h0_nS', hS'c, hrec⟩ :=
              ex16_split_min hn1 (S.erase ⟨0, by omega⟩) hne (Finset.notMem_erase _ _)
            let m : Fin n₁ := (S.erase ⟨0, by omega⟩).min' hne
            let S' : Finset (Fin n₁) := ((S.erase ⟨0, by omega⟩).erase m).image (fun x => ⟨x.val - m.val, by omega⟩)
            let T_prev : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i)) :=
              fun ⟨iv, ilt⟩ => match iv, ilt with
                | 0, _ => ({(⟨n₀ - 2, by omega⟩ : Fin n₀)} : Finset (Fin n₀))
                | 1, _ => insert (⟨0, by omega⟩ : Fin n₁) S' | _ + 2, _ => False.elim (by omega)
            have hT_prev_valid : IsValidTuple Nat.zero_lt_two A T_prev :=
              ⟨by simp [T_prev], fun {i} hi hz => by
                  have hi0 : i = 0 := (by omega); subst hi0; dsimp only [T_prev] at hz
                  exact False.elim (Finset.notMem_empty _ (hz ▸ Finset.mem_singleton_self _)),
                fun {i} hi hacc => by
                  have hi0 : i = 0 := (by omega); subst hi0; rcases hacc with ⟨q, hq, hqa⟩
                  change q ∈ ({(⟨n₀ - 2, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) at hq
                  rw [Finset.mem_singleton] at hq; subst hq
                  simp [A, ex16PairDFAs, ex16DFA_A, show n₀ - 2 ≠ n₀ - 1 by omega] at hqa⟩
            have hprev_card : (T_prev ⟨1, Nat.one_lt_two⟩).card < c := by
              have hce := Finset.card_erase_add_one h0S; change (insert (⟨0, by omega⟩ : Fin n₁) S').card < c
              rw [Finset.card_insert_of_notMem h0_nS', hS'c]; omega
            obtain ⟨w_prev, hw_prev⟩ := ih (T_prev ⟨1, Nat.one_lt_two⟩).card hprev_card T_prev hT_prev_valid rfl
            refine ⟨w_prev ++ (true :: List.replicate (m.val - 1) false), ?_⟩; rw [rs59_eval_append, hw_prev]
            have hstepA : (ex16DFA_A n₀ (by omega)).step ⟨n₀ - 2, by omega⟩ true = ⟨n₀ - 1, by omega⟩ := by
              ext; simp [ex16DFA_A, finCycleStep, show n₀ - 2 + 1 = n₀ - 1 by omega,
                Nat.mod_eq_of_lt (by omega : n₀ - 1 < n₀)]
            obtain ⟨hr0, hr1⟩ := ex16_eval_ab_shift (by omega) hn1 T_prev ⟨n₀ - 2, by omega⟩
              ⟨n₀ - 1, by omega⟩ true m S' rfl hstepA (Or.inl ⟨rfl, rfl⟩) rfl hm hS'b
            have hrec' : insert m (S'.image ((finCycleStep n₁ (by omega))^[m.val])) = S.erase ⟨0, by omega⟩ := hrec
            refine ⟨hr0, ?_⟩; simp only [hr1, ↓reduceIte]; rw [hrec', Finset.insert_erase h0S]
        have step2_zero_n0 : ∀ (S : Finset (Fin n₁)), S.card = c → S.Nonempty → (⟨0, by omega⟩ : Fin n₁) ∉ S →
            ∃ w, (ex16DFA n₀ n₁ (by omega) (by omega)).eval w ⟨0, Nat.zero_lt_two⟩ =
                ({(⟨0, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) ∧
              (ex16DFA n₀ n₁ (by omega) (by omega)).eval w ⟨1, Nat.one_lt_two⟩ = S := by
          intro S hSc hSne h0nS
          obtain ⟨hm, _, hS'b, h0_nS', hS'c, hrec⟩ := ex16_split_min hn1 S hSne h0nS
          let m : Fin n₁ := S.min' hSne
          let S' : Finset (Fin n₁) := (S.erase m).image (fun x => ⟨x.val - m.val, by omega⟩)
          have hR0_card : (insert (⟨0, by omega⟩ : Fin n₁) S').card = c := by
            rw [Finset.card_insert_of_notMem h0_nS', hS'c, hSc]
          obtain ⟨wf, hwf0, hwf1⟩ := step1_f0 (insert ⟨0, by omega⟩ S') hR0_card (Finset.mem_insert_self _ _)
          refine ⟨wf ++ (true :: List.replicate (m.val - 1) false), ?_⟩; rw [rs59_eval_append]
          have hstepA : (ex16DFA_A n₀ (by omega)).step ⟨n₀ - 1, by omega⟩ true = ⟨0, by omega⟩ := by
            ext; simp [ex16DFA_A, finCycleStep, show n₀ - 1 + 1 = n₀ by omega]
          obtain ⟨hr0, hr1⟩ := ex16_eval_ab_shift (by omega) hn1
            ((ex16DFA n₀ n₁ (by omega) (by omega)).eval wf) ⟨n₀ - 1, by omega⟩
            ⟨0, by omega⟩ false m S' hwf0 hstepA (Or.inr ⟨rfl, rfl, hn0⟩) hwf1 hm hS'b
          exact ⟨hr0, by simp only [hr1, Bool.false_eq_true, ↓reduceIte]; exact hrec⟩
        have step3_zero_all : ∀ (S : Finset (Fin n₁)), S.card = c → S.Nonempty →
            ∃ w, (ex16DFA n₀ n₁ (by omega) (by omega)).eval w ⟨0, Nat.zero_lt_two⟩ =
                ({(⟨0, by omega⟩ : Fin n₀)} : Finset (Fin n₀)) ∧
              (ex16DFA n₀ n₁ (by omega) (by omega)).eval w ⟨1, Nat.one_lt_two⟩ = S := by
          intro S hSc hSne; by_cases h0S : (⟨0, by omega⟩ : Fin n₁) ∈ S
          · by_cases h1S : (⟨1, by omega⟩ : Fin n₁) ∈ S
            · let R : Finset (Fin n₁) := S.image (finCyclePred n₁ (by omega))
              have hRc : R.card = c := by
                rw [← hSc]; apply Finset.card_image_of_injective; intro a b hab
                have := congrArg (finCycleStep n₁ (by omega)) hab
                rwa [finCycleStep_finCyclePred, finCycleStep_finCyclePred] at this
              have h0R : (⟨0, by omega⟩ : Fin n₁) ∈ R := Finset.mem_image.mpr ⟨⟨1, by omega⟩, h1S,
                Fin.ext (by simp [finCyclePred, show 1 + (n₁ - 1) = n₁ by omega])⟩
              obtain ⟨wf, hwf0, hwf1⟩ := step1_f0 R hRc h0R; refine ⟨wf ++ [true], ?_⟩
              rw [rs59_eval_append, rs59_evalFrom_singleton]
              have hstepA : (ex16DFA_A n₀ (by omega)).step ⟨n₀ - 1, by omega⟩ true = ⟨0, by omega⟩ := by
                ext; simp [ex16DFA_A, finCycleStep, show n₀ - 1 + 1 = n₀ by omega]
              have h0ne : (⟨0, by omega⟩ : Fin n₀) ≠ ⟨n₀ - 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              refine ⟨by rw [ex16_step_comp0 (by omega) (by omega) _ ⟨n₀ - 1, by omega⟩ hwf0 true, hstepA], ?_⟩
              rw [ex16_step_comp1 (by omega) (by omega) _ ⟨n₀ - 1, by omega⟩ hwf0 true, hstepA, hwf1]
              simp only [h0ne, ↓reduceIte]; dsimp only [R]; rw [Finset.image_image]; trans S.image id
              · apply Finset.image_congr; intro z _; simp [ex16DFA_B, finCycleStep_finCyclePred]
              · exact Finset.image_id
            · let R : Finset (Fin n₁) :=
                insert ⟨n₁ - 1, by omega⟩ ((S.erase ⟨0, by omega⟩).image (finCyclePred n₁ (by omega)))
              have h0nR : (⟨0, by omega⟩ : Fin n₁) ∉ R := by
                rw [Finset.mem_insert, Finset.mem_image]; rintro (h0n | ⟨x, hx, hx0⟩)
                · have := congrArg Fin.val h0n; dsimp only at this; omega
                · have hx1 : x = ⟨1, by omega⟩ := by
                    have := congrArg (finCycleStep n₁ (by omega)) hx0; rw [finCycleStep_finCyclePred] at this
                    rw [this]; ext; simp [finCycleStep, Nat.mod_eq_of_lt hn1]
                  exact h1S (hx1 ▸ (Finset.mem_erase.mp hx).2)
              have hn_nm : (⟨n₁ - 1, by omega⟩ : Fin n₁) ∉
                  (S.erase ⟨0, by omega⟩).image (finCyclePred n₁ (by omega)) := by
                rw [Finset.mem_image]; rintro ⟨x, hx, hxn⟩
                have hx0 : x = ⟨0, by omega⟩ := by
                  have := congrArg (finCycleStep n₁ (by omega)) hxn; rw [finCycleStep_finCyclePred] at this
                  rw [this]; ext; simp [finCycleStep, show n₁ - 1 + 1 = n₁ by omega]
                exact (Finset.mem_erase.mp hx).1 hx0
              have hRc : R.card = c := by
                rw [Finset.card_insert_of_notMem hn_nm]
                have hinj : ((S.erase ⟨0, by omega⟩).image (finCyclePred n₁ (by omega))).card =
                    (S.erase ⟨0, by omega⟩).card := by
                  apply Finset.card_image_of_injective; intro a b hab
                  have := congrArg (finCycleStep n₁ (by omega)) hab
                  rwa [finCycleStep_finCyclePred, finCycleStep_finCyclePred] at this
                rw [hinj, Finset.card_erase_add_one h0S, hSc]
              obtain ⟨wz, hwz0, hwz1⟩ := step2_zero_n0 R hRc ⟨⟨n₁ - 1, by omega⟩, Finset.mem_insert_self _ _⟩ h0nR
              refine ⟨wz ++ [false], ?_⟩; rw [rs59_eval_append, rs59_evalFrom_singleton]
              have hstepA : (ex16DFA_A n₀ (by omega)).step ⟨0, by omega⟩ false = ⟨0, by omega⟩ := by
                simp [ex16DFA_A, show (0 : ℕ) ≠ n₀ - 1 by omega]
              have h0ne : (⟨0, by omega⟩ : Fin n₀) ≠ ⟨n₀ - 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              refine ⟨by rw [ex16_step_comp0 (by omega) (by omega) _ ⟨0, by omega⟩ hwz0 false, hstepA], ?_⟩
              rw [ex16_step_comp1 (by omega) (by omega) _ ⟨0, by omega⟩ hwz0 false, hstepA, hwz1]
              simp only [h0ne, ↓reduceIte]
              have hpn0 : ∀ z ∈ S.erase ⟨0, by omega⟩, (finCyclePred n₁ (by omega) z).val ≠ 0 := fun z hz h => by
                have hst := congrArg (finCycleStep n₁ (by omega))
                  (Fin.ext h : finCyclePred n₁ (by omega) z = ⟨0, by omega⟩)
                rw [finCycleStep_finCyclePred] at hst
                have hz1 : z = ⟨1, by omega⟩ := by rw [hst]; ext; simp [finCycleStep, Nat.mod_eq_of_lt hn1]
                exact h1S (hz1 ▸ (Finset.mem_erase.mp hz).2)
              ext x; simp only [R, Finset.mem_image, Finset.mem_insert]; constructor
              · rintro ⟨y, (rfl | ⟨z, hz, rfl⟩), rfl⟩
                · simpa [ex16DFA_B, finCycleStep, show n₁ - 1 ≠ 0 by omega, show n₁ - 1 + 1 = n₁ by omega] using h0S
                · simp [ex16DFA_B, hpn0 z hz, finCycleStep_finCyclePred]; exact (Finset.mem_erase.mp hz).2
              · intro hxS; by_cases hx0 : x = ⟨0, by omega⟩
                · exact ⟨⟨n₁ - 1, by omega⟩, Or.inl rfl, by
                    rw [hx0]; simp [ex16DFA_B, finCycleStep, show n₁ - 1 ≠ 0 by omega,
                      show n₁ - 1 + 1 = n₁ by omega]⟩
                · have hx_er := Finset.mem_erase.mpr ⟨hx0, hxS⟩
                  exact ⟨finCyclePred n₁ (by omega) x, Or.inr ⟨x, hx_er, rfl⟩,
                    by simp [ex16DFA_B, hpn0 x hx_er, finCycleStep_finCyclePred]⟩
          · exact step2_zero_n0 S hSc hSne h0S
        by_cases hjf : j.val = n₀ - 1
        · obtain ⟨wf, hwf0, hwf1⟩ := step1_f0 (T ⟨1, Nat.one_lt_two⟩) hcard (hjf0 hjf)
          exact ⟨wf, make_ext wf ⟨n₀ - 1, by omega⟩ (T ⟨1, Nat.one_lt_two⟩) hwf0 hwf1 (Fin.ext hjf.symm) rfl⟩
        · have hjlt : j.val < n₀ - 1 := by have := j.isLt; omega
          let R : Finset (Fin n₁) := (T ⟨1, Nat.one_lt_two⟩).image ((finCyclePred n₁ (by omega))^[j.val])
          have hRc : R.card = c := by
            rw [← hcard]; apply Finset.card_image_of_injective; intro a b hab
            rw [← finCycleStep_pred_iter (by omega) j.val a, ← finCycleStep_pred_iter (by omega) j.val b, hab]
          have hRne : R.Nonempty := by
            obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty; exact ⟨_, Finset.mem_image_of_mem _ hy⟩
          obtain ⟨wz, hwz0, hwz1⟩ := step3_zero_all R hRc hRne
          obtain ⟨hb0, hb1⟩ := ex16_eval_true_below hn0 hn1 j.val
            ((ex16DFA n₀ n₁ (by omega) (by omega)).eval wz) ⟨0, by omega⟩ hwz0 (by simp; omega)
          refine ⟨wz ++ List.replicate j.val true, make_ext _ j _
            (by rw [rs59_eval_append, hb0]; congr 1; exact Fin.ext (by simp)) ?_ rfl rfl⟩
          rw [rs59_eval_append, hb1, hwz1]; dsimp only [R]; rw [Finset.image_image]
          trans (T ⟨1, Nat.one_lt_two⟩).image id
          · apply Finset.image_congr; intro z _; exact finCycleStep_pred_iter (by omega) j.val z
          · exact Finset.image_id
  let V := {T : ConcatTuple (fun i : Fin 2 => Fin (ex16Size n₀ n₁ i)) // IsValidTuple Nat.zero_lt_two A T}
  choose w hw using fun T : V => hreach (T.1 ⟨1, Nat.one_lt_two⟩).card T.1 T.2 rfl
  have hcardV : Fintype.card V = tauBound (le_refl 2) ![n₀, n₁] := by
    have heq := thm6_valid_card_eq_tauBound (le_refl 2) A
      (fun ⟨iv, ilt⟩ => match iv, ilt with
        | 0, _ => by rw [Fintype.card_fin]; exact hn0
        | 1, _ => by rw [Fintype.card_fin]; exact hn1 | _ + 2, _ => False.elim (by omega))
      (fun ⟨iv, ilt⟩ => match iv, ilt with
        | 0, _ => (⟨n₀ - 1, by omega⟩ : Fin n₀)
        | 1, _ => (⟨n₁ - 1, by omega⟩ : Fin n₁) | _ + 2, _ => False.elim (by omega))
      (fun ⟨iv, ilt⟩ q => match iv, ilt, q with
        | 0, _, q => by apply Bool.eq_iff_iff.mpr; simp [A, ex16PairDFAs, ex16DFA_A, Fin.ext_iff]
        | 1, _, q => by apply Bool.eq_iff_iff.mpr; simp [A, ex16PairDFAs, ex16DFA_B, Fin.ext_iff]
        | _ + 2, _, _ => False.elim (by omega))
      (fun ⟨iv, ilt⟩ => match iv, ilt with
        | 0, _ => fun h => by have hv := congrArg Fin.val h; change 0 = n₀ - 1 at hv; omega
        | 1, _ => fun h => by have hv := congrArg Fin.val h; change 0 = n₁ - 1 at hv; omega
        | _ + 2, _ => False.elim (by omega))
    have htau : tauBound (le_refl 2) (fun i : Fin 2 => Fintype.card (Fin (ex16Size n₀ n₁ i))) =
        tauBound (le_refl 2) ![n₀, n₁] := by
      congr 1; funext ⟨iv, ilt⟩; match iv with
      | 0 => simp [ex16Size, Fintype.card_fin] | 1 => simp [ex16Size, Fintype.card_fin] | _ + 2 => omega
    dsimp only [V]; rw [heq, htau]
  rw [← hcardV]
  refine myhill_nerode_dfa_card_lower_bound
    (kConcat (fun i : Fin 2 => rs59Lang (ex16PairDFAs n₀ n₁ (by omega) (by omega) i))) D hD w ?_
  intro T₁ T₂ hTne; by_cases hcomp1 : T₁.1 ⟨1, Nat.one_lt_two⟩ = T₂.1 ⟨1, Nat.one_lt_two⟩
  · obtain ⟨j₁, hj₁, _⟩ := hvalid_shape T₁.1 T₁.2; obtain ⟨j₂, hj₂, _⟩ := hvalid_shape T₂.1 T₂.2
    have hjne : j₁ ≠ j₂ := fun hjeq => hTne (Subtype.ext (by
      funext ⟨iv, ilt⟩; cases iv with
      | zero => rw [hj₁, hj₂, hjeq] | succ iv' => cases iv' with | zero => exact hcomp1 | succ _ => omega))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hjlt | hjgt
    · obtain ⟨z, hz⟩ := ex16_distinguish_comp0_lt hn0 hn1 T₁.1 T₂.1 j₁ j₂ hj₁ hj₂ hjlt
      exact ⟨z, by rwa [ex16_mem_kConcat_iff _ _ (w T₁) z T₁.1 (hw T₁),
        ex16_mem_kConcat_iff _ _ (w T₂) z T₂.1 (hw T₂)]⟩
    · obtain ⟨z, hz⟩ := ex16_distinguish_comp0_lt hn0 hn1 T₂.1 T₁.1 j₂ j₁ hj₂ hj₁ hjgt; refine ⟨z, ?_⟩
      rw [ex16_mem_kConcat_iff _ _ (w T₁) z T₁.1 (hw T₁), ex16_mem_kConcat_iff _ _ (w T₂) z T₂.1 (hw T₂)]
      exact ⟨fun h1 h2 => (hz.mp h2) h1, fun hn2 => Classical.byContradiction fun hn1 => hn2 (hz.mpr hn1)⟩
  · have hdiff : ∃ q : Fin n₁, (q ∈ T₁.1 ⟨1, Nat.one_lt_two⟩ ∧ q ∉ T₂.1 ⟨1, Nat.one_lt_two⟩) ∨
        (q ∈ T₂.1 ⟨1, Nat.one_lt_two⟩ ∧ q ∉ T₁.1 ⟨1, Nat.one_lt_two⟩) := by
      by_contra hnone; apply hcomp1; ext q
      exact ⟨fun hq1 => by_contra fun hq2 => hnone ⟨q, Or.inl ⟨hq1, hq2⟩⟩,
        fun hq2 => by_contra fun hq1 => hnone ⟨q, Or.inr ⟨hq2, hq1⟩⟩⟩
    obtain ⟨q, hq_side⟩ := hdiff
    have hex : ∀ r : Fin n₁, (finCycleStep n₁ (by omega))^[n₁ - 1 - q.val] r =
        ⟨n₁ - 1, by omega⟩ ↔ r = q := by
      intro r; rw [Fin.ext_iff, iterate_finCycleStep]; constructor
      · intro hr; dsimp only at hr; have hr_lt := r.isLt; have hq_lt := q.isLt
        by_cases hsum : r.val + (n₁ - 1 - q.val) < n₁
        · rw [Nat.mod_eq_of_lt hsum] at hr; exact Fin.ext (by omega)
        · rw [show r.val + (n₁ - 1 - q.val) = n₁ + (r.val - q.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hr; omega
      · rintro rfl; dsimp only; rw [Nat.mod_eq_of_lt (by omega : r.val + (n₁ - 1 - r.val) < n₁)]; omega
    refine ⟨List.replicate (n₁ - 1 - q.val) true, ?_⟩
    rw [ex16_mem_kConcat_iff _ _ (w T₁) _ T₁.1 (hw T₁), ex16_mem_kConcat_iff _ _ (w T₂) _ T₂.1 (hw T₂),
      ex16_eval_true_tail hn0 hn1 (n₁ - 1 - q.val) T₁.1 (by omega),
      ex16_eval_true_tail hn0 hn1 (n₁ - 1 - q.val) T₂.1 (by omega)]
    simp only [hex, exists_eq_right]; rcases hq_side with ⟨hq1, hq2⟩ | ⟨hq2, hq1⟩
    · exact ⟨fun _ => hq2, fun _ => hq1⟩
    · exact ⟨fun h => False.elim (hq1 h), fun h => False.elim (h hq2)⟩
