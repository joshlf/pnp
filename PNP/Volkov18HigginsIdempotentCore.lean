/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GK12DigraphIntervalCore

/-!
# Higgins Doubling Transformation and Idempotent Synchronizing Automata Core (Volkov 2019)

Foundational definitions, reset thresholds, properness, and the Higgins doubling transformation
`A ↦ H(A)` from Section 1, Section 2 (`Lemma 1`, repaired `Theorem 2`), and Section 4 of
Mikhail V. Volkov, *"Slowly Synchronizing Automata with Idempotent Letters of Low Rank"*,
*Journal of Automata, Languages and Combinatorics* 24(2–4):375–386 (2019)
(`https://doi.org/10.25596/jalc-2019-375`, `https://doi.org/10.48550/arXiv.1807.07048`):

1. **Idempotent Letters, Letter Rank, Reset Threshold, and Properness (`Section 1`):**
   defines idempotent words and letters (`IsIdempotentWord`, `IsIdempotentLetter`), letter rank
   (`letterRank`), exact reset threshold (`HasResetThreshold`, `resetThreshold`), proper
   synchronizing automata (`IsProperSync`), automaton isomorphisms (`AutoIso`), and a certified
   computable bitmask BFS lower-bound checker (`noSingletonWithin`).
2. **Higgins Doubling Construction `higginsAuto` (`Section 2`, `Lemma 1`):** maps `A = ⟨Q, Σ⟩`
   to `H(A) = ⟨Q ⊕ Q, Option Σ⟩` where `none` (`b`) projects both copies onto `Q' := Sum.inr`
   and `some j` (`a_j`) fixes `Q := Sum.inl` while acting by `A.step · j` from `Q'` into `Q`.
   Proves `Lemma 1` unconditionally for every finite automaton: every letter of `H(A)` is
   idempotent and has exact rank `|Q| = |Q ⊕ Q| / 2`.
3. **Repaired `Theorem 2` (`|Q| ≥ 2` and `|Q| = 1` Boundary):** proves
   `(higginsAuto A).IsSynchronizable ↔ A.IsSynchronizable` for arbitrary `A`, constructs the
   alternating normalizer `reduceHiggins`, proves `rt(H(A)) = 2 * rt(A)` whenever `2 ≤ |Q|`, and
   resolves the `|Q| = 1` boundary where `rt(A) = 0` (`[]` synchronizes `Q`) while `rt(H(A)) = 1`
   (`[none]` synchronizes `Q ⊕ Q`, refuting literal `rt(H(A)) = 2 * rt(A)` at `|Q| = 1`).
4. **Preservation Properties (`Section 4`):** proves that `H(A)` preserves strong connectivity
   (for nonempty alphabets) and essential-letter / proper synchronization (`AllLettersEssential`,
   `IsProperSync`).
-/

set_option autoImplicit false

namespace PNP.Volkov18HigginsIdempotentCore

open PNP.GK12DigraphIntervalCore
open PNP.GK12DigraphIntervalCore.DetAuto

/-! ## Section 1: Idempotent Letters, Rank, Reset Threshold, Properness, and Isomorphism -/

section BasicConcepts

variable {Q Q₁ Q₂ α : Type*}

/-- A word `w` acts as an idempotent self-map on `A` if `q.w² = q.w` for all states `q`. -/
def IsIdempotentWord (A : DetAuto Q α) (w : List α) : Prop :=
  ∀ q : Q, A.run q (w ++ w) = A.run q w

/-- A letter `a` is idempotent in `A` if `A.step (A.step q a) a = A.step q a` for all `q`. -/
def IsIdempotentLetter (A : DetAuto Q α) (a : α) : Prop :=
  ∀ q : Q, A.step (A.step q a) a = A.step q a

/-- Letter idempotency coincides with 1-letter word idempotency. -/
theorem isIdempotentLetter_iff_word (A : DetAuto Q α) (a : α) :
    IsIdempotentLetter A a ↔ IsIdempotentWord A [a] := by
  simp [IsIdempotentLetter, IsIdempotentWord, DetAuto.run]

/-- Every input letter of `A` acts as an idempotent self-map on `Q`. -/
def AllLettersIdempotent (A : DetAuto Q α) : Prop :=
  ∀ a : α, IsIdempotentLetter A a

/-- The image `Q.a = {A.step q a | q ∈ Q}` of letter `a` in a finite automaton `A`. -/
def letterImg [Fintype Q] [DecidableEq Q] (A : DetAuto Q α) (a : α) : Finset Q :=
  Finset.univ.image (fun q => A.step q a)

/-- Membership in `letterImg A a`. -/
@[simp] theorem mem_letterImg [Fintype Q] [DecidableEq Q] (A : DetAuto Q α) (a : α) (x : Q) :
    x ∈ letterImg A a ↔ ∃ q : Q, A.step q a = x := by
  simp [letterImg]

/-- The rank `|Q.a|` of letter `a` with respect to a finite automaton `A`. -/
def letterRank [Fintype Q] [DecidableEq Q] (A : DetAuto Q α) (a : α) : ℕ :=
  (letterImg A a).card

/-- Relational predicate asserting that `k` is the exact reset threshold of `A`. -/
def HasResetThreshold (A : DetAuto Q α) (k : ℕ) : Prop :=
  (∃ w : List α, A.IsSyncWord w ∧ w.length = k) ∧
  (∀ w : List α, A.IsSyncWord w → k ≤ w.length)

/-- Any automaton satisfying `HasResetThreshold A k` is synchronizable. -/
theorem HasResetThreshold.isSynchronizable {A : DetAuto Q α} {k : ℕ}
    (h : HasResetThreshold A k) : A.IsSynchronizable :=
  let ⟨w, hw, _⟩ := h.1
  ⟨w, hw⟩

/-- Reset thresholds are unique whenever they exist. -/
theorem hasResetThreshold_unique {A : DetAuto Q α} {k₁ k₂ : ℕ}
    (h₁ : HasResetThreshold A k₁) (h₂ : HasResetThreshold A k₂) : k₁ = k₂ := by
  obtain ⟨w₁, hw₁, hl₁⟩ := h₁.1
  obtain ⟨w₂, hw₂, hl₂⟩ := h₂.1
  have h12 : k₁ ≤ k₂ := hl₂ ▸ h₁.2 w₂ hw₂
  have h21 : k₂ ≤ k₁ := hl₁ ▸ h₂.2 w₁ hw₁
  omega

/-- Exact reset threshold `rt(A)` of a synchronizing automaton `A` (`0` if non-synchronizing). -/
noncomputable def resetThreshold (A : DetAuto Q α) : ℕ := by
  classical
  exact if h : A.IsSynchronizable then
    Nat.find (show ∃ k : ℕ, ∃ w : List α, A.IsSyncWord w ∧ w.length = k from
      let ⟨w, hw⟩ := h
      ⟨w.length, w, hw, rfl⟩)
  else 0

/-- A synchronizing automaton always attains its `resetThreshold`. -/
theorem hasResetThreshold_resetThreshold {A : DetAuto Q α} (h : A.IsSynchronizable) :
    HasResetThreshold A (resetThreshold A) := by
  classical
  have hex : ∃ k : ℕ, ∃ w : List α, A.IsSyncWord w ∧ w.length = k :=
    let ⟨w, hw⟩ := h
    ⟨w.length, w, hw, rfl⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ w : List α, A.IsSyncWord w → Nat.find hex ≤ w.length :=
    fun w hw => Nat.find_min' hex ⟨w, hw, rfl⟩
  have hdef : resetThreshold A = Nat.find hex := by
    classical
    simp only [resetThreshold, h, ↓reduceDIte]
  rw [hdef]
  exact ⟨hspec, hmin⟩

/-- `HasResetThreshold A k` holds iff `A` is synchronizing and `resetThreshold A = k`. -/
theorem hasResetThreshold_iff_resetThreshold {A : DetAuto Q α} {k : ℕ} :
    HasResetThreshold A k ↔ A.IsSynchronizable ∧ resetThreshold A = k := by
  constructor
  · intro hk
    have hsync := hk.isSynchronizable
    exact ⟨hsync, hasResetThreshold_unique (hasResetThreshold_resetThreshold hsync) hk⟩
  · rintro ⟨hsync, rfl⟩
    exact hasResetThreshold_resetThreshold hsync

/-- A synchronizing word `w` gives an upper bound `resetThreshold A ≤ w.length`. -/
theorem resetThreshold_le_of_isSyncWord {A : DetAuto Q α} {w : List α} (hw : A.IsSyncWord w) :
    resetThreshold A ≤ w.length :=
  (hasResetThreshold_resetThreshold ⟨w, hw⟩).2 w hw

/-- Every subsingleton automaton is synchronized by the empty word with `rt = 0`. -/
theorem hasResetThreshold_of_subsingleton [Subsingleton Q] (A : DetAuto Q α) :
    HasResetThreshold A 0 :=
  ⟨⟨[], fun _ _ => Subsingleton.elim _ _, rfl⟩, fun _ _ => Nat.zero_le _⟩

/-- Every synchronizing automaton with at least two states has positive reset threshold (`≥ 1`). -/
theorem one_le_length_of_isSyncWord_of_two_le [Fintype Q] (hQ : 2 ≤ Fintype.card Q)
    {A : DetAuto Q α} {w : List α} (hw : A.IsSyncWord w) : 1 ≤ w.length := by
  by_contra hlt
  have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hw0
  have hsub : Subsingleton Q := ⟨fun s t => hw s t⟩
  have hle : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- A letter `a` is redundant for synchronization if `A` admits a reset word omitting `a`. -/
def IsSyncExcluding (A : DetAuto Q α) (a : α) : Prop :=
  ∃ w : List α, A.IsSyncWord w ∧ a ∉ w

/-- Every synchronizing word of `A` uses every input letter of `α`. -/
def AllLettersEssential (A : DetAuto Q α) : Prop :=
  A.IsSynchronizable ∧ ∀ a : α, ¬ IsSyncExcluding A a

/-- Equivalent phrasing of `AllLettersEssential`: synchronizing and every reset word hits all `a`. -/
theorem allLettersEssential_iff (A : DetAuto Q α) :
    AllLettersEssential A ↔ A.IsSynchronizable ∧ ∀ w : List α, A.IsSyncWord w → ∀ a : α, a ∈ w := by
  constructor
  · rintro ⟨hsync, hno⟩
    refine ⟨hsync, fun w hw a => ?_⟩
    by_contra hnot
    exact hno a ⟨w, hw, hnot⟩
  · rintro ⟨hsync, hall⟩
    refine ⟨hsync, fun a ⟨w, hw, hnot⟩ => hnot (hall w hw a)⟩

/-- A non-binary synchronizing automaton is *proper* if `|α| > 2` and no letter can be omitted
from the alphabet without losing synchronizability. -/
def IsProperSync [Fintype α] (A : DetAuto Q α) : Prop :=
  2 < Fintype.card α ∧ AllLettersEssential A

/-- Isomorphism between deterministic automata sharing the same input alphabet. -/
structure AutoIso (A : DetAuto Q₁ α) (B : DetAuto Q₂ α) where
  -- Underlying state bijection `e : Q₁ ≃ Q₂`.
  toEquiv : Q₁ ≃ Q₂
  -- Equivariance of transitions under `e`.
  map_step : ∀ (q : Q₁) (a : α), toEquiv (A.step q a) = B.step (toEquiv q) a

namespace AutoIso

/-- Word execution commutes with an automaton isomorphism. -/
theorem map_run {A : DetAuto Q₁ α} {B : DetAuto Q₂ α} (e : AutoIso A B) :
    ∀ (w : List α) (q : Q₁), e.toEquiv (A.run q w) = B.run (e.toEquiv q) w := by
  intro w
  induction w with
  | nil => intro q; rfl
  | cons a w ih =>
    intro q
    simp only [DetAuto.run_cons, ih, e.map_step]

/-- Reset words are preserved and reflected by automaton isomorphisms. -/
theorem isSyncWord_iff {A : DetAuto Q₁ α} {B : DetAuto Q₂ α} (e : AutoIso A B)
    (w : List α) : A.IsSyncWord w ↔ B.IsSyncWord w := by
  constructor
  · intro hw s t
    obtain ⟨s₁, rfl⟩ := e.toEquiv.surjective s
    obtain ⟨t₁, rfl⟩ := e.toEquiv.surjective t
    rw [← e.map_run, ← e.map_run, hw s₁ t₁]
  · intro hw s t
    apply e.toEquiv.injective
    rw [e.map_run, e.map_run]
    exact hw (e.toEquiv s) (e.toEquiv t)

/-- Synchronizability is preserved by automaton isomorphisms. -/
theorem isSynchronizable_iff {A : DetAuto Q₁ α} {B : DetAuto Q₂ α} (e : AutoIso A B) :
    A.IsSynchronizable ↔ B.IsSynchronizable := by
  simp only [DetAuto.IsSynchronizable, e.isSyncWord_iff]

/-- Exact reset thresholds are preserved by automaton isomorphisms. -/
theorem hasResetThreshold_iff {A : DetAuto Q₁ α} {B : DetAuto Q₂ α} (e : AutoIso A B)
    (k : ℕ) : HasResetThreshold A k ↔ HasResetThreshold B k := by
  simp only [HasResetThreshold, e.isSyncWord_iff]

/-- Strong connectivity is preserved by automaton isomorphisms. -/
theorem stronglyConnected_iff {A : DetAuto Q₁ α} {B : DetAuto Q₂ α} (e : AutoIso A B) :
    A.StronglyConnected ↔ B.StronglyConnected := by
  constructor
  · intro hSC x y
    obtain ⟨x₁, rfl⟩ := e.toEquiv.surjective x
    obtain ⟨y₁, rfl⟩ := e.toEquiv.surjective y
    obtain ⟨w, hw⟩ := hSC x₁ y₁
    exact ⟨w, by rw [← e.map_run, hw]⟩
  · intro hSC x y
    obtain ⟨w, hw⟩ := hSC (e.toEquiv x) (e.toEquiv y)
    exact ⟨w, e.toEquiv.injective (by rw [e.map_run, hw])⟩

/-- Letter idempotency is preserved by automaton isomorphisms. -/
theorem allLettersIdempotent_iff {A : DetAuto Q₁ α} {B : DetAuto Q₂ α} (e : AutoIso A B) :
    AllLettersIdempotent A ↔ AllLettersIdempotent B := by
  constructor
  · intro h a q
    obtain ⟨q₁, rfl⟩ := e.toEquiv.surjective q
    rw [← e.map_step, ← e.map_step, h a q₁]
  · intro h a q
    apply e.toEquiv.injective
    rw [e.map_step, e.map_step]
    exact h a (e.toEquiv q)

end AutoIso

end BasicConcepts

/-! ## Section 2: Computable Bitmask Subset-BFS Lower-Bound Verifier -/

section BitmaskBfs

/-- Updates a subset bitmask on `Fin n` by applying `step · a` to every set bit. -/
def maskStep {n : ℕ} {α : Type*} (step : Fin n → α → Fin n) (mask : ℕ) (a : α) : ℕ :=
  (List.finRange n).foldl (fun acc i =>
    if mask.testBit i.val then acc ||| (1 <<< (step i a).val) else acc) 0

/-- Bitmask with all `n` bits `0..n-1` set (`2^n - 1`). -/
def fullBitmask (n : ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => acc ||| (1 <<< i.val)) 0

/-- Returns `true` iff `mask` is a singleton bitmask `2^j` for some `j : Fin n`. -/
def isSingletonMask (n : ℕ) (mask : ℕ) : Bool :=
  (List.finRange n).any (fun j => mask == (1 <<< j.val))

/-- Deduplicates a list of bitmasks while preserving exact membership. -/
def dedupMasks : List ℕ → List ℕ
  | [] => []
  | m :: ms =>
      let rest := dedupMasks ms
      if m ∈ rest then rest else m :: rest

/-- Advances a BFS frontier of bitmasks by one step over every letter in `letters`. -/
def maskFrontier {n : ℕ} {α : Type*} (step : Fin n → α → Fin n) (letters : List α)
    (front : List ℕ) : List ℕ :=
  dedupMasks (front.flatMap (fun m => letters.map (maskStep step m)))

/-- Checks whether no singleton bitmask is reachable within `d` steps from `front`. -/
def noSingletonWithin {n : ℕ} {α : Type*} (step : Fin n → α → Fin n) (letters : List α) :
    ℕ → List ℕ → Bool
  | 0, front => front.all (fun m => !isSingletonMask n m)
  | d + 1, front =>
      front.all (fun m => !isSingletonMask n m) &&
        noSingletonWithin step letters d (maskFrontier step letters front)

/-- Iterates `maskStep` along a word `w : List α`. -/
def runMask {n : ℕ} {α : Type*} (step : Fin n → α → Fin n) : ℕ → List α → ℕ
  | mask, [] => mask
  | mask, a :: w => runMask step (maskStep step mask a) w

private theorem testBit_one_of_pos {m : ℕ} (hm : 0 < m) : Nat.testBit 1 m = false := by
  cases h : Nat.testBit 1 m with
  | false => rfl
  | true =>
    exfalso
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    omega

private theorem testBit_foldl_or {n : ℕ} (f : Fin n → Fin n) (p : Fin n → Bool) :
    ∀ (l : List (Fin n)) (acc k : ℕ),
      (l.foldl (fun a i => if p i then a ||| (1 <<< (f i).val) else a) acc).testBit k =
        (acc.testBit k || l.any (fun i => p i && decide ((f i).val = k))) := by
  intro l
  induction l with
  | nil => intro acc k; simp
  | cons x xs ih =>
    intro acc k
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    cases hp : p x with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases hkx : (f x).val = k
      · subst hkx
        simp
      · have hne : decide ((f x).val = k) = false := decide_eq_false hkx
        have hbit : (decide ((f x).val ≤ k) && Nat.testBit 1 (k - (f x).val)) = false := by
          by_cases hle : (f x).val ≤ k
          · have h1 : Nat.testBit 1 (k - (f x).val) = false := testBit_one_of_pos (by omega)
            simp [hle, h1]
          · simp [hle]
        rw [hbit, hne]
        simp

private theorem testBit_fullBitmask (n : ℕ) (i : Fin n) :
    (fullBitmask n).testBit i.val = true := by
  unfold fullBitmask
  have h := testBit_foldl_or (n := n) id (fun _ => true) (List.finRange n) 0 i.val
  simp only [id_eq, ↓reduceIte] at h
  rw [h]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
    Bool.true_and, decide_eq_true_eq]
  exact ⟨i, rfl⟩

private theorem testBit_maskStep_iff {n : ℕ} {α : Type*} (step : Fin n → α → Fin n)
    (mask : ℕ) (a : α) (k : ℕ) :
    (maskStep step mask a).testBit k = true ↔
      ∃ i : Fin n, mask.testBit i.val = true ∧ (step i a).val = k := by
  unfold maskStep
  rw [testBit_foldl_or (f := fun j => step j a) (p := fun j => mask.testBit j.val)]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]

private theorem mem_dedupMasks (m : ℕ) (l : List ℕ) : m ∈ dedupMasks l ↔ m ∈ l := by
  induction l with
  | nil => simp [dedupMasks]
  | cons x xs ih =>
    simp only [dedupMasks]
    split_ifs with h
    · rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h1 => h1.elim (fun he => by subst he; exact ih.mp h) id⟩
    · simp [ih]

private theorem testBit_runMask_full {n : ℕ} {α : Type*} (A : DetAuto (Fin n) α)
    (w : List α) (k : ℕ) :
    (runMask A.step (fullBitmask n) w).testBit k = true ↔
      ∃ s : Fin n, (A.run s w).val = k := by
  have hlt_full : ∀ j, (fullBitmask n).testBit j = true → j < n := by
    intro j hj
    unfold fullBitmask at hj
    have h := testBit_foldl_or (n := n) id (fun _ => true) (List.finRange n) 0 j
    simp only [id_eq, ↓reduceIte] at h
    rw [h] at hj
    simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
      Bool.true_and, decide_eq_true_eq] at hj
    obtain ⟨i, rfl⟩ := hj
    exact i.isLt
  have hgen : ∀ (v : List α) (mask : ℕ),
      (∀ j, mask.testBit j = true → j < n) →
      ∀ (j : ℕ), (runMask A.step mask v).testBit j = true ↔
        ∃ s : Fin n, mask.testBit s.val = true ∧ (A.run s v).val = j := by
    intro v
    induction v with
    | nil =>
      intro mask hlt j
      simp only [runMask, DetAuto.run_nil]
      constructor
      · intro hj; exact ⟨⟨j, hlt j hj⟩, hj, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact hs
    | cons a v ih =>
      intro mask _ j
      simp only [runMask, DetAuto.run_cons]
      have hlt_step : ∀ m, (maskStep A.step mask a).testBit m = true → m < n := by
        intro m hm
        rw [testBit_maskStep_iff] at hm
        obtain ⟨i, _, rfl⟩ := hm
        exact (A.step i a).isLt
      rw [ih _ hlt_step]
      constructor
      · rintro ⟨q, hq, hrun⟩
        rw [testBit_maskStep_iff] at hq
        obtain ⟨s, hs, hsq⟩ := hq
        exact ⟨s, hs, by rw [Fin.ext hsq]; exact hrun⟩
      · rintro ⟨s, hs, hrun⟩
        exact ⟨A.step s a, (testBit_maskStep_iff A.step mask a _).mpr ⟨s, hs, rfl⟩, hrun⟩
  rw [hgen w (fullBitmask n) hlt_full k]
  exact ⟨fun ⟨s, _, hr⟩ => ⟨s, hr⟩, fun ⟨s, hr⟩ => ⟨s, testBit_fullBitmask n s, hr⟩⟩

private theorem isSingletonMask_of_isSyncWord {n : ℕ} (hn : 1 ≤ n) {α : Type*}
    (A : DetAuto (Fin n) α) {w : List α} (hsync : A.IsSyncWord w) :
    isSingletonMask n (runMask A.step (fullBitmask n) w) = true := by
  let q₀ : Fin n := A.run ⟨0, hn⟩ w
  have heq_mask : runMask A.step (fullBitmask n) w = 1 <<< q₀.val := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hkq : k = q₀.val
    · subst hkq
      have hL : (runMask A.step (fullBitmask n) w).testBit q₀.val = true :=
        (testBit_runMask_full A w q₀.val).mpr ⟨⟨0, hn⟩, rfl⟩
      rw [hL]
      simp
    · have hL : (runMask A.step (fullBitmask n) w).testBit k = false := by
        by_contra hne
        have ht : (runMask A.step (fullBitmask n) w).testBit k = true := by
          cases h : (runMask A.step (fullBitmask n) w).testBit k <;> simp_all
        obtain ⟨s, hs⟩ := (testBit_runMask_full A w k).mp ht
        have hsq : A.run s w = q₀ := hsync s ⟨0, hn⟩
        rw [hsq] at hs
        exact hkq hs.symm
      have hR : (1 <<< q₀.val).testBit k = false := by
        simp only [Nat.testBit_shiftLeft, ge_iff_le]
        by_cases hle : q₀.val ≤ k
        · have h1 : Nat.testBit 1 (k - q₀.val) = false := testBit_one_of_pos (by omega)
          simp [hle, h1]
        · simp [hle]
      rw [hL, hR]
  rw [heq_mask]
  unfold isSingletonMask
  simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
  exact ⟨q₀, rfl⟩

/-- **Soundness of `noSingletonWithin`:** if `noSingletonWithin A.step letters d [fullBitmask n]`
evaluates to `true` and `letters` covers the whole alphabet `α`, then no word of length `≤ d`
synchronizes `A`. -/
theorem noSingletonWithin_sound {n : ℕ} (hn : 1 ≤ n) {α : Type*}
    (A : DetAuto (Fin n) α) (letters : List α) (hletters : ∀ a : α, a ∈ letters)
    (d : ℕ) (hcheck : noSingletonWithin A.step letters d [fullBitmask n] = true) :
    ∀ w : List α, w.length ≤ d → ¬ A.IsSyncWord w := by
  have hgen : ∀ (d : ℕ) (front : List ℕ),
      noSingletonWithin A.step letters d front = true →
      ∀ (m : ℕ), m ∈ front → ∀ (w : List α), w.length ≤ d →
        isSingletonMask n (runMask A.step m w) = false := by
    intro d
    induction d with
    | zero =>
      intro front hchk m hm w hw
      cases w with
      | nil =>
        simp only [noSingletonWithin, List.all_eq_true, Bool.not_eq_true'] at hchk
        exact hchk m hm
      | cons _ _ => simp at hw
    | succ d ih =>
      intro front hchk m hm w hw
      simp only [noSingletonWithin, Bool.and_eq_true, List.all_eq_true,
        Bool.not_eq_true'] at hchk
      cases w with
      | nil => exact hchk.1 m hm
      | cons a w =>
        simp only [List.length_cons] at hw
        have hm' : maskStep A.step m a ∈ maskFrontier A.step letters front := by
          unfold maskFrontier
          rw [mem_dedupMasks, List.mem_flatMap]
          exact ⟨m, hm, List.mem_map.mpr ⟨a, hletters a, rfl⟩⟩
        exact ih (maskFrontier A.step letters front) hchk.2
          (maskStep A.step m a) hm' w (by omega)
  intro w hw hsync
  have hfalse := hgen d [fullBitmask n] hcheck (fullBitmask n) (List.mem_cons_self ..) w hw
  have htrue := isSingletonMask_of_isSyncWord hn A hsync
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- Advances a BFS frontier by one step while skipping bitmasks already in `seen` or `front`. -/
def maskFrontierBfs {n : ℕ} {α : Type*} (step : Fin n → α → Fin n) (letters : List α)
    (seen front : List ℕ) : List ℕ :=
  dedupMasks ((front.flatMap (fun m => letters.map (maskStep step m))).filter
    (fun m => !(m ∈ seen) && !(m ∈ front)))

/-- Visited-tracking BFS checking whether no singleton bitmask is reachable within `d` steps. -/
def noSingletonWithinBfs {n : ℕ} {α : Type*} (step : Fin n → α → Fin n) (letters : List α) :
    ℕ → List ℕ → List ℕ → Bool
  | 0, _, front => front.all (fun m => !isSingletonMask n m)
  | d + 1, seen, front =>
      front.all (fun m => !isSingletonMask n m) &&
        noSingletonWithinBfs step letters d (seen ++ front)
          (maskFrontierBfs step letters seen front)

/-- **Soundness of `noSingletonWithinBfs`:** if `noSingletonWithinBfs` returns `true` from
`seen = []` and `front = [fullBitmask n]`, then no word of length `≤ d` synchronizes `A`. -/
theorem noSingletonWithinBfs_sound {n : ℕ} (hn : 1 ≤ n) {α : Type*}
    (A : DetAuto (Fin n) α) (letters : List α) (hletters : ∀ a : α, a ∈ letters)
    (d : ℕ) (hcheck : noSingletonWithinBfs A.step letters d [] [fullBitmask n] = true) :
    ∀ w : List α, w.length ≤ d → ¬ A.IsSyncWord w := by
  have hgen : ∀ (d : ℕ) (seen front : List ℕ),
      (∀ m ∈ seen, isSingletonMask n m = false) →
      (∀ m ∈ seen, ∀ a ∈ letters, maskStep A.step m a ∈ seen ∨ maskStep A.step m a ∈ front) →
      noSingletonWithinBfs A.step letters d seen front = true →
      ∀ (m : ℕ), (m ∈ seen ∨ m ∈ front) → ∀ (w : List α), w.length ≤ d →
        isSingletonMask n (runMask A.step m w) = false := by
    intro d
    induction d with
    | zero =>
      intro seen front hseen _ hchk m hm w hw
      cases w with
      | nil =>
        simp only [noSingletonWithinBfs, List.all_eq_true, Bool.not_eq_true'] at hchk
        rcases hm with hms | hmf
        · exact hseen m hms
        · exact hchk m hmf
      | cons _ _ => simp at hw
    | succ d ih =>
      intro seen front hseen hstep_seen hchk m hm w hw
      simp only [noSingletonWithinBfs, Bool.and_eq_true, List.all_eq_true,
        Bool.not_eq_true'] at hchk
      have hseen' : ∀ m' ∈ seen ++ front, isSingletonMask n m' = false := by
        intro m' hm'
        rcases List.mem_append.mp hm' with hms | hmf
        · exact hseen m' hms
        · exact hchk.1 m' hmf
      have hstep' : ∀ m' ∈ seen ++ front, ∀ a ∈ letters,
          maskStep A.step m' a ∈ seen ++ front ∨
            maskStep A.step m' a ∈ maskFrontierBfs A.step letters seen front := by
        intro m' hm' a ha
        rcases List.mem_append.mp hm' with hms | hmf
        · rcases hstep_seen m' hms a ha with hs | hf
          · exact Or.inl (List.mem_append_left _ hs)
          · exact Or.inl (List.mem_append_right _ hf)
        · by_cases hy : maskStep A.step m' a ∈ seen ++ front
          · exact Or.inl hy
          · right
            unfold maskFrontierBfs
            rw [mem_dedupMasks, List.mem_filter, List.mem_flatMap]
            refine ⟨⟨m', hmf, List.mem_map.mpr ⟨a, ha, rfl⟩⟩, ?_⟩
            rw [List.mem_append, not_or] at hy
            simp [hy.1, hy.2]
      cases w with
      | nil =>
        rcases hm with hms | hmf
        · exact hseen m hms
        · exact hchk.1 m hmf
      | cons a w =>
        simp only [List.length_cons] at hw
        have hm' : maskStep A.step m a ∈ seen ++ front ∨
            maskStep A.step m a ∈ maskFrontierBfs A.step letters seen front := by
          apply hstep' m _ a (hletters a)
          rcases hm with hms | hmf
          · exact List.mem_append_left _ hms
          · exact List.mem_append_right _ hmf
        exact ih (seen ++ front) (maskFrontierBfs A.step letters seen front) hseen' hstep'
          hchk.2 (maskStep A.step m a) hm' w (by omega)
  intro w hw hsync
  have hfalse := hgen d [] [fullBitmask n] (fun _ h => by cases h) (fun _ h => by cases h)
    hcheck (fullBitmask n) (Or.inr (List.mem_cons_self ..)) w hw
  have htrue := isSingletonMask_of_isSyncWord hn A hsync
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

end BitmaskBfs

/-! ## Section 3: Higgins Doubling Construction (`H(A)`) and Lemma 1 -/

section HigginsConstruction

variable {Q α : Type*}

/-- **Higgins Doubling Transformation `H(A)` (Volkov Section 2):** maps `A = ⟨Q, Σ⟩` to a
deterministic automaton on state space `Q ⊕ Q` and alphabet `Option α` (`none` represents the
auxiliary projection letter `b`, while `some j` represents `a_j`):
- `i.a_j = i` (`Sum.inl i` fixed) and `i'.a_j = i.σ_j` (`Sum.inr i ↦ Sum.inl (A.step i j)`),
- `i.b = i'.b = i'` (`Sum.inl i` and `Sum.inr i` both map to `Sum.inr i`). -/
def higginsAuto (A : DetAuto Q α) : DetAuto (Q ⊕ Q) (Option α) where
  step
    | Sum.inl q, none => Sum.inr q
    | Sum.inr q, none => Sum.inr q
    | Sum.inl q, some _ => Sum.inl q
    | Sum.inr q, some j => Sum.inl (A.step q j)

/-- Action of `none` (`b`) on either copy of `Q`. -/
@[simp] theorem higginsAuto_step_none_inl (A : DetAuto Q α) (q : Q) :
    (higginsAuto A).step (Sum.inl q) none = Sum.inr q := rfl

/-- Action of `none` (`b`) on `Q' := Sum.inr`. -/
@[simp] theorem higginsAuto_step_none_inr (A : DetAuto Q α) (q : Q) :
    (higginsAuto A).step (Sum.inr q) none = Sum.inr q := rfl

/-- Action of `some j` (`a_j`) on `Q := Sum.inl`. -/
@[simp] theorem higginsAuto_step_some_inl (A : DetAuto Q α) (q : Q) (j : α) :
    (higginsAuto A).step (Sum.inl q) (some j) = Sum.inl q := rfl

/-- Action of `some j` (`a_j`) on `Q' := Sum.inr`. -/
@[simp] theorem higginsAuto_step_some_inr (A : DetAuto Q α) (q : Q) (j : α) :
    (higginsAuto A).step (Sum.inr q) (some j) = Sum.inl (A.step q j) := rfl

/-- **Lemma 1 (Volkov), Part 1:** every letter of `higginsAuto A` acts as an idempotent
self-map on `Q ⊕ Q`. -/
theorem higginsAuto_allLettersIdempotent (A : DetAuto Q α) :
    AllLettersIdempotent (higginsAuto A) := by
  intro θ r
  cases θ with
  | none => cases r <;> rfl
  | some j => cases r <;> rfl

/-- Exact image of `none` (`b`) in `higginsAuto A` is `Sum.inr '' Q`. -/
theorem higginsAuto_letterImg_none [Fintype Q] [DecidableEq Q] (A : DetAuto Q α) :
    letterImg (higginsAuto A) none = Finset.univ.image Sum.inr := by
  ext r
  simp only [mem_letterImg, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq⟩
    cases q with
    | inl x => exact ⟨x, hq⟩
    | inr x => exact ⟨x, hq⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Sum.inl x, rfl⟩

/-- Exact image of `some j` (`a_j`) in `higginsAuto A` is `Sum.inl '' Q`. -/
theorem higginsAuto_letterImg_some [Fintype Q] [DecidableEq Q] (A : DetAuto Q α) (j : α) :
    letterImg (higginsAuto A) (some j) = Finset.univ.image Sum.inl := by
  ext r
  simp only [mem_letterImg, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq⟩
    cases q with
    | inl x => exact ⟨x, hq⟩
    | inr x => exact ⟨A.step x j, hq⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Sum.inl x, rfl⟩

/-- **Lemma 1 (Volkov), Part 2:** every letter of `higginsAuto A` has exact rank
`|Q| = |Q ⊕ Q| / 2`, unconditionally for every finite automaton `A` (even with non-surjective
transitions). -/
theorem higginsAuto_letterRank [Fintype Q] [DecidableEq Q] (A : DetAuto Q α) (θ : Option α) :
    letterRank (higginsAuto A) θ = Fintype.card Q ∧
      2 * letterRank (higginsAuto A) θ = Fintype.card (Q ⊕ Q) := by
  have hrank : letterRank (higginsAuto A) θ = Fintype.card Q := by
    cases θ with
    | none =>
      unfold letterRank
      rw [higginsAuto_letterImg_none, Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_univ]
    | some j =>
      unfold letterRank
      rw [higginsAuto_letterImg_some, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_univ]
  refine ⟨hrank, ?_⟩
  rw [hrank, Fintype.card_sum]
  ring

/-- Morphism `χ : List α → List (Option α)` mapping each letter `j` to `[none, some j]` (`b a_j`).
-/
def higginsEncode (w : List α) : List (Option α) :=
  w.flatMap (fun j => [none, some j])

/-- Encoding of the empty word is empty. -/
@[simp] theorem higginsEncode_nil : higginsEncode ([] : List α) = [] := rfl

/-- Encoding of `j :: w` prepends `[none, some j]`. -/
@[simp] theorem higginsEncode_cons (j : α) (w : List α) :
    higginsEncode (j :: w) = none :: some j :: higginsEncode w := rfl

/-- Encoding preserves word concatenation. -/
theorem higginsEncode_append (u v : List α) :
    higginsEncode (u ++ v) = higginsEncode u ++ higginsEncode v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [higginsEncode_cons, ih]

/-- `higginsEncode` doubles word length. -/
@[simp] theorem higginsEncode_length (w : List α) :
    (higginsEncode w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [higginsEncode_cons, List.length_cons, ih]
    omega

/-- Membership characterization for `higginsEncode w`. -/
theorem mem_higginsEncode_iff (w : List α) (θ : Option α) :
    θ ∈ higginsEncode w ↔ ∃ a ∈ w, θ = none ∨ θ = some a := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [higginsEncode_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨a, ha, h⟩)
      · exact ⟨x, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨x, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨a, Or.inr ha, h⟩
    · rintro ⟨a, rfl | ha, h⟩
      · rcases h with rfl | rfl <;> simp
      · right; right; exact ⟨a, ha, h⟩

/-- On `Sum.inl q`, running `higginsEncode w` coincides with `Sum.inl (A.run q w)` for all `w`. -/
theorem higginsAuto_run_higginsEncode_inl (A : DetAuto Q α) (q : Q) (w : List α) :
    (higginsAuto A).run (Sum.inl q) (higginsEncode w) = Sum.inl (A.run q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons j w ih =>
    simp only [higginsEncode_cons, DetAuto.run_cons, higginsAuto_step_none_inl,
      higginsAuto_step_some_inr]
    exact ih (A.step q j)

/-- On `Sum.inr q`, running `higginsEncode w` coincides with `Sum.inl (A.run q w)` whenever
`w ≠ []` (specifically excluding `w = []`, which exposes the `|Q| = 1` boundary). -/
theorem higginsAuto_run_higginsEncode_inr (A : DetAuto Q α) (q : Q) {w : List α} (hw : w ≠ []) :
    (higginsAuto A).run (Sum.inr q) (higginsEncode w) = Sum.inl (A.run q w) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons j w =>
    simp only [higginsEncode_cons, DetAuto.run_cons, higginsAuto_step_none_inr,
      higginsAuto_step_some_inr]
    exact higginsAuto_run_higginsEncode_inl A (A.step q j) w

/-- If `w ≠ []` synchronizes `A`, then `higginsEncode w` synchronizes `higginsAuto A`. -/
theorem higginsAuto_isSyncWord_encode (A : DetAuto Q α) {w : List α} (hne : w ≠ [])
    (hw : A.IsSyncWord w) : (higginsAuto A).IsSyncWord (higginsEncode w) := by
  intro s t
  cases s with
  | inl qs =>
    cases t with
    | inl qt =>
      rw [higginsAuto_run_higginsEncode_inl, higginsAuto_run_higginsEncode_inl, hw qs qt]
    | inr qt =>
      rw [higginsAuto_run_higginsEncode_inl, higginsAuto_run_higginsEncode_inr _ _ hne, hw qs qt]
  | inr qs =>
    cases t with
    | inl qt =>
      rw [higginsAuto_run_higginsEncode_inr _ _ hne, higginsAuto_run_higginsEncode_inl, hw qs qt]
    | inr qt =>
      rw [higginsAuto_run_higginsEncode_inr _ _ hne,
        higginsAuto_run_higginsEncode_inr _ _ hne, hw qs qt]

end HigginsConstruction

/-! ## Section 4: Word Normalizer and Repaired Theorem 2 (`|Q| ≥ 2` and `|Q| = 1`) -/

section RepairedTheorem2

variable {Q α : Type*}

/-- Collapses adjacent `[none, none]` to `[none]` and adjacent `[some s, some t]` to `[some s]`
while preserving the exact action of `higginsAuto A` on every state. -/
def reduceHiggins {α : Type*} : List (Option α) → List (Option α)
  | [] => []
  | [x] => [x]
  | none :: none :: rest => reduceHiggins (none :: rest)
  | some s :: some _ :: rest => reduceHiggins (some s :: rest)
  | none :: some a :: rest => none :: reduceHiggins (some a :: rest)
  | some s :: none :: rest => some s :: reduceHiggins (none :: rest)
termination_by l => l.length

/-- Inductive predicate characterizing words over `Option α` in which `none` and `some _`
strictly alternate. -/
inductive HigginsAlternates {α : Type*} : List (Option α) → Prop
  | nil : HigginsAlternates []
  | single (x : Option α) : HigginsAlternates [x]
  | none_some (a : α) {rest : List (Option α)} :
      HigginsAlternates (some a :: rest) → HigginsAlternates (none :: some a :: rest)
  | some_none (a : α) {rest : List (Option α)} :
      HigginsAlternates (none :: rest) → HigginsAlternates (some a :: none :: rest)

private theorem reduceHiggins_length_le (l : List (Option α)) :
    (reduceHiggins l).length ≤ l.length := by
  match l with
  | [] => simp [reduceHiggins]
  | [x] => simp [reduceHiggins]
  | none :: none :: rest =>
    rw [reduceHiggins]
    exact le_trans (reduceHiggins_length_le (none :: rest)) (by simp)
  | some s :: some _ :: rest =>
    rw [reduceHiggins]
    exact le_trans (reduceHiggins_length_le (some s :: rest)) (by simp)
  | none :: some a :: rest =>
    rw [reduceHiggins, List.length_cons]
    have ih := reduceHiggins_length_le (some a :: rest)
    simp only [List.length_cons] at ih ⊢
    omega
  | some s :: none :: rest =>
    rw [reduceHiggins, List.length_cons]
    have ih := reduceHiggins_length_le (none :: rest)
    simp only [List.length_cons] at ih ⊢
    omega
termination_by l.length

private theorem mem_reduceHiggins_subset (l : List (Option α)) :
    ∀ θ ∈ reduceHiggins l, θ ∈ l := by
  match l with
  | [] => intro θ h; rw [reduceHiggins] at h; exact h
  | [x] => intro θ h; rw [reduceHiggins] at h; exact h
  | none :: none :: rest =>
    intro θ h
    rw [reduceHiggins] at h
    have ih := mem_reduceHiggins_subset (none :: rest) θ h
    simp only [List.mem_cons] at ih ⊢
    rcases ih with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hrest)
  | some s :: some _ :: rest =>
    intro θ h
    rw [reduceHiggins] at h
    have ih := mem_reduceHiggins_subset (some s :: rest) θ h
    simp only [List.mem_cons] at ih ⊢
    rcases ih with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hrest)
  | none :: some a :: rest =>
    intro θ h
    rw [reduceHiggins, List.mem_cons] at h
    rcases h with rfl | htail
    · simp
    · exact List.mem_cons_of_mem _ (mem_reduceHiggins_subset (some a :: rest) θ htail)
  | some s :: none :: rest =>
    intro θ h
    rw [reduceHiggins, List.mem_cons] at h
    rcases h with rfl | htail
    · simp
    · exact List.mem_cons_of_mem _ (mem_reduceHiggins_subset (none :: rest) θ htail)
termination_by l.length

private theorem higginsAuto_run_reduceHiggins (A : DetAuto Q α) (l : List (Option α)) :
    ∀ r : Q ⊕ Q, (higginsAuto A).run r (reduceHiggins l) = (higginsAuto A).run r l := by
  match l with
  | [] => intro r; rw [reduceHiggins]
  | [x] => intro r; rw [reduceHiggins]
  | none :: none :: rest =>
    intro r
    rw [reduceHiggins, higginsAuto_run_reduceHiggins A (none :: rest) r]
    simp only [DetAuto.run_cons]
    have hid : (higginsAuto A).step ((higginsAuto A).step r none) none =
        (higginsAuto A).step r none := higginsAuto_allLettersIdempotent A none r
    rw [hid]
  | some s :: some t :: rest =>
    intro r
    rw [reduceHiggins, higginsAuto_run_reduceHiggins A (some s :: rest) r]
    simp only [DetAuto.run_cons]
    have hid : (higginsAuto A).step ((higginsAuto A).step r (some s)) (some t) =
        (higginsAuto A).step r (some s) := by
      cases r <;> rfl
    rw [hid]
  | none :: some a :: rest =>
    intro r
    rw [reduceHiggins, DetAuto.run_cons, DetAuto.run_cons]
    exact higginsAuto_run_reduceHiggins A (some a :: rest) ((higginsAuto A).step r none)
  | some s :: none :: rest =>
    intro r
    rw [reduceHiggins, DetAuto.run_cons, DetAuto.run_cons]
    exact higginsAuto_run_reduceHiggins A (none :: rest) ((higginsAuto A).step r (some s))
termination_by l.length

private theorem reduceHiggins_cons_head_and_alt :
    ∀ (n : ℕ) (l : List (Option α)), l.length ≤ n →
      (∀ r, l = none :: r → ∃ r', reduceHiggins l = none :: r') ∧
      (∀ a r, l = some a :: r → ∃ r', reduceHiggins l = some a :: r') ∧
      HigginsAlternates (reduceHiggins l) := by
  intro n
  induction n with
  | zero =>
    intro l hlen
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    refine ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
    simp only [reduceHiggins]
    exact HigginsAlternates.nil
  | succ n ih =>
    intro l hlen
    match l with
    | [] =>
      refine ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
      simp only [reduceHiggins]
      exact HigginsAlternates.nil
    | [x] =>
      refine ⟨?_, ?_, ?_⟩
      · intro r h
        cases x with
        | none => exact ⟨[], by simp [reduceHiggins]⟩
        | some _ => cases h
      · intro a r h
        cases x with
        | none => cases h
        | some b =>
          cases h
          exact ⟨[], by simp [reduceHiggins]⟩
      · simp only [reduceHiggins]
        exact HigginsAlternates.single x
    | none :: none :: rest =>
      have ih1 := ih (none :: rest) (by simp only [List.length_cons] at hlen ⊢; omega)
      refine ⟨?_, (fun _ _ h => by cases h), ?_⟩
      · intro r _
        rw [reduceHiggins]
        exact ih1.1 rest rfl
      · rw [reduceHiggins]
        exact ih1.2.2
    | some s :: some _ :: rest =>
      have ih1 := ih (some s :: rest) (by simp only [List.length_cons] at hlen ⊢; omega)
      refine ⟨(fun _ h => by cases h), ?_, ?_⟩
      · intro a r h
        cases h
        rw [reduceHiggins]
        exact ih1.2.1 s rest rfl
      · rw [reduceHiggins]
        exact ih1.2.2
    | none :: some a :: rest =>
      have ih1 := ih (some a :: rest) (by simp only [List.length_cons] at hlen ⊢; omega)
      refine ⟨?_, (fun _ _ h => by cases h), ?_⟩
      · intro r _
        rw [reduceHiggins]
        exact ⟨reduceHiggins (some a :: rest), rfl⟩
      · obtain ⟨r', hr'⟩ := ih1.2.1 a rest rfl
        have halt : HigginsAlternates (some a :: r') := hr' ▸ ih1.2.2
        rw [reduceHiggins, hr']
        exact HigginsAlternates.none_some a halt
    | some s :: none :: rest =>
      have ih1 := ih (none :: rest) (by simp only [List.length_cons] at hlen ⊢; omega)
      refine ⟨(fun _ h => by cases h), ?_, ?_⟩
      · intro a r h
        cases h
        rw [reduceHiggins]
        exact ⟨reduceHiggins (none :: rest), rfl⟩
      · obtain ⟨r', hr'⟩ := ih1.1 rest rfl
        have halt : HigginsAlternates (none :: r') := hr' ▸ ih1.2.2
        rw [reduceHiggins, hr']
        exact HigginsAlternates.some_none s halt

private theorem higginsAlternates_classification {w : List (Option α)}
    (hw : HigginsAlternates w) :
    (∃ v : List α, w = higginsEncode v) ∨
    (∃ v : List α, w = higginsEncode v ++ [none]) ∨
    (∃ (a : α) (v : List α), w = some a :: higginsEncode v) ∨
    (∃ (a : α) (v : List α), w = some a :: higginsEncode v ++ [none]) := by
  induction hw with
  | nil => exact Or.inl ⟨[], rfl⟩
  | single x =>
    cases x with
    | none => exact Or.inr (Or.inl ⟨[], rfl⟩)
    | some a => exact Or.inr (Or.inr (Or.inl ⟨a, [], rfl⟩))
  | none_some a h ih =>
    rcases ih with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨b, v, hv⟩ | ⟨b, v, hv⟩
    · cases v with
      | nil => simp at hv
      | cons c cs => simp at hv
    · cases v with
      | nil => simp at hv
      | cons c cs => simp at hv
    · cases hv
      exact Or.inl ⟨a :: v, rfl⟩
    · cases hv
      exact Or.inr (Or.inl ⟨a :: v, by simp [higginsEncode_cons]⟩)
  | some_none a h ih =>
    rcases ih with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨b, v, hv⟩ | ⟨b, v, hv⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a, v, by rw [hv]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, v, by rw [hv, List.cons_append]⟩))
    · simp at hv
    · simp at hv

/-- **Decoding Lemma for Higgins Words:** any synchronizing word `U` for `higginsAuto A` produces
a synchronizing word `v` for `A` whose encoded length `2 * v.length ≤ U.length`, using only
letters `a` with `some a ∈ U`. Moreover, if `2 ≤ Fintype.card Q`, then `none ∈ U` and `v ≠ []`. -/
theorem higginsAuto_decode_syncWord (A : DetAuto Q α) {U : List (Option α)}
    (hU : (higginsAuto A).IsSyncWord U) :
    ∃ v : List α, A.IsSyncWord v ∧ 2 * v.length ≤ U.length ∧
      (∀ a ∈ v, some a ∈ U) ∧
      ((v = [] ∧ (U = [] ∨ Subsingleton Q)) ∨ v ≠ []) := by
  let W := reduceHiggins U
  have hW_sync : (higginsAuto A).IsSyncWord W := by
    intro s t
    rw [higginsAuto_run_reduceHiggins, higginsAuto_run_reduceHiggins]
    exact hU s t
  have hW_len : W.length ≤ U.length := reduceHiggins_length_le U
  have hW_alt : HigginsAlternates W := (reduceHiggins_cons_head_and_alt U.length U le_rfl).2.2
  have hW_sub : ∀ θ ∈ W, θ ∈ U := mem_reduceHiggins_subset U
  rcases higginsAlternates_classification hW_alt with
    ⟨v, hWv⟩ | ⟨v, hWv⟩ | ⟨a, v, hWv⟩ | ⟨a, v, hWv⟩
  · have hv_sync : A.IsSyncWord v := by
      intro s t
      have h := hW_sync (Sum.inl s) (Sum.inl t)
      rw [hWv, higginsAuto_run_higginsEncode_inl, higginsAuto_run_higginsEncode_inl] at h
      exact Sum.inl.inj h
    have hv_len : 2 * v.length ≤ U.length := by
      have hl : W.length = 2 * v.length := by rw [hWv, higginsEncode_length]
      omega
    have hv_mem : ∀ c ∈ v, some c ∈ U := fun c hc =>
      hW_sub (some c) (hWv ▸ (mem_higginsEncode_iff v (some c)).mpr ⟨c, hc, Or.inr rfl⟩)
    by_cases hv0 : v = []
    · subst hv0
      have hW0 : W = [] := by simp [hWv]
      have hU_sub_or_nil : U = [] ∨ Subsingleton Q := by
        right
        exact ⟨fun s t => hv_sync s t⟩
      exact ⟨[], hv_sync, by simp, hv_mem, Or.inl ⟨rfl, hU_sub_or_nil⟩⟩
    · exact ⟨v, hv_sync, hv_len, hv_mem, Or.inr hv0⟩
  · have hv_sync : A.IsSyncWord v := by
      intro s t
      have h := hW_sync (Sum.inl s) (Sum.inl t)
      rw [hWv, DetAuto.run_append, DetAuto.run_append,
        higginsAuto_run_higginsEncode_inl, higginsAuto_run_higginsEncode_inl] at h
      simp only [DetAuto.run_cons, DetAuto.run_nil, higginsAuto_step_none_inl] at h
      exact Sum.inr.inj h
    have hv_len : 2 * v.length ≤ U.length := by
      have hl : W.length = 2 * v.length + 1 := by
        rw [hWv, List.length_append, higginsEncode_length]; rfl
      omega
    have hv_mem : ∀ c ∈ v, some c ∈ U := fun c hc =>
      hW_sub (some c) (hWv ▸ List.mem_append_left _
        ((mem_higginsEncode_iff v (some c)).mpr ⟨c, hc, Or.inr rfl⟩))
    by_cases hv0 : v = []
    · subst hv0
      exact ⟨[], hv_sync, by simp, hv_mem, Or.inl ⟨rfl, Or.inr ⟨fun s t => hv_sync s t⟩⟩⟩
    · exact ⟨v, hv_sync, hv_len, hv_mem, Or.inr hv0⟩
  · have hv_sync : A.IsSyncWord v := by
      intro s t
      have h := hW_sync (Sum.inl s) (Sum.inl t)
      rw [hWv, DetAuto.run_cons, DetAuto.run_cons, higginsAuto_step_some_inl,
        higginsAuto_step_some_inl, higginsAuto_run_higginsEncode_inl,
        higginsAuto_run_higginsEncode_inl] at h
      exact Sum.inl.inj h
    have hv_len : 2 * v.length ≤ U.length := by
      have hl : W.length = 2 * v.length + 1 := by
        rw [hWv, List.length_cons, higginsEncode_length]
      omega
    have hv_mem : ∀ c ∈ v, some c ∈ U := fun c hc =>
      hW_sub (some c) (hWv ▸ List.mem_cons_of_mem _
        ((mem_higginsEncode_iff v (some c)).mpr ⟨c, hc, Or.inr rfl⟩))
    by_cases hv0 : v = []
    · subst hv0
      exact ⟨[], hv_sync, by simp, hv_mem, Or.inl ⟨rfl, Or.inr ⟨fun s t => hv_sync s t⟩⟩⟩
    · exact ⟨v, hv_sync, hv_len, hv_mem, Or.inr hv0⟩
  · have hv_sync : A.IsSyncWord v := by
      intro s t
      have h := hW_sync (Sum.inl s) (Sum.inl t)
      rw [hWv, DetAuto.run_append, DetAuto.run_append] at h
      simp only [DetAuto.run_cons, DetAuto.run_nil, higginsAuto_step_some_inl,
        higginsAuto_run_higginsEncode_inl, higginsAuto_step_none_inl] at h
      exact Sum.inr.inj h
    have hv_len : 2 * v.length ≤ U.length := by
      have hl : W.length = 2 * v.length + 2 := by
        rw [hWv, List.length_append, List.length_cons, higginsEncode_length]; rfl
      omega
    have hv_mem : ∀ c ∈ v, some c ∈ U := fun c hc =>
      hW_sub (some c) (hWv ▸ List.mem_cons_of_mem _
        (List.mem_append_left _ ((mem_higginsEncode_iff v (some c)).mpr ⟨c, hc, Or.inr rfl⟩)))
    by_cases hv0 : v = []
    · subst hv0
      exact ⟨[], hv_sync, by simp, hv_mem, Or.inl ⟨rfl, Or.inr ⟨fun s t => hv_sync s t⟩⟩⟩
    · exact ⟨v, hv_sync, hv_len, hv_mem, Or.inr hv0⟩

/-- **Theorem 2 (Volkov), Synchronizability Equivalence:** `H(A)` is synchronizing iff `A` is
synchronizing, for arbitrary automata `A`. -/
theorem higginsAuto_isSynchronizable_iff (A : DetAuto Q α) :
    (higginsAuto A).IsSynchronizable ↔ A.IsSynchronizable := by
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨v, hv, _⟩ := higginsAuto_decode_syncWord A hU
    exact ⟨v, hv⟩
  · rintro ⟨w, hw⟩
    by_cases hw0 : w = []
    · subst hw0
      refine ⟨[none], fun s t => ?_⟩
      have hsub : ∀ x y : Q, x = y := fun x y => hw x y
      cases s with
      | inl xs =>
        cases t with
        | inl xt => simp [hsub xs xt]
        | inr xt => simp [hsub xs xt]
      | inr xs =>
        cases t with
        | inl xt => simp [hsub xs xt]
        | inr xt => simp [hsub xs xt]
    · exact ⟨higginsEncode w, higginsAuto_isSyncWord_encode A hw0 hw⟩

/-- **Repaired Theorem 2 (`|Q| ≥ 2`):** whenever `2 ≤ Fintype.card Q`, `HasResetThreshold`
doubles exactly under Higgins doubling (`rt(H(A)) = 2 * rt(A)`). -/
theorem higginsAuto_hasResetThreshold_of_two_le [Fintype Q] (hQ : 2 ≤ Fintype.card Q)
    (A : DetAuto Q α) (k : ℕ) :
    HasResetThreshold A k → HasResetThreshold (higginsAuto A) (2 * k) := by
  rintro ⟨⟨w, hw, hwlen⟩, hmin⟩
  have hwne : w ≠ [] := by
    intro h0
    subst h0
    have := one_le_length_of_isSyncWord_of_two_le hQ hw
    simp at this
  refine ⟨⟨higginsEncode w, higginsAuto_isSyncWord_encode A hwne hw,
    by rw [higginsEncode_length, hwlen]⟩, ?_⟩
  intro U hU
  obtain ⟨v, hv, hlen, _⟩ := higginsAuto_decode_syncWord A hU
  have hk_le : k ≤ v.length := hmin v hv
  omega

/-- Exact `resetThreshold` equality for `2 ≤ Fintype.card Q` and synchronizing `A`. -/
theorem higginsAuto_resetThreshold_of_two_le [Fintype Q] (hQ : 2 ≤ Fintype.card Q)
    (A : DetAuto Q α) (hSync : A.IsSynchronizable) :
    resetThreshold (higginsAuto A) = 2 * resetThreshold A := by
  have h1 := hasResetThreshold_resetThreshold hSync
  have h2 := higginsAuto_hasResetThreshold_of_two_le hQ A (resetThreshold A) h1
  exact (hasResetThreshold_iff_resetThreshold.mp h2).2

/-- **Repaired Theorem 2 (`|Q| = 1` Boundary):** when `Fintype.card Q = 1`, `rt(A) = 0` (`[]`
resets `A`), whereas `rt(H(A)) = 1` (`[none]` resets `Q ⊕ Q` while `[]` leaves `inl q ≠ inr q`),
refuting literal `rt(H(A)) = 2 * rt(A)`. -/
theorem higginsAuto_hasResetThreshold_of_card_one [Fintype Q] (hQ : Fintype.card Q = 1)
    (A : DetAuto Q α) :
    HasResetThreshold A 0 ∧ HasResetThreshold (higginsAuto A) 1 := by
  have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hQ2 : 2 ≤ Fintype.card (Q ⊕ Q) := by rw [Fintype.card_sum, hQ]
  refine ⟨hasResetThreshold_of_subsingleton A, ?_⟩
  refine ⟨⟨[none], fun s t => ?_, rfl⟩, ?_⟩
  · cases s <;> cases t <;>
      simp only [DetAuto.run_cons, DetAuto.run_nil, higginsAuto_step_none_inl,
        higginsAuto_step_none_inr] <;>
      exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro U hU
    exact one_le_length_of_isSyncWord_of_two_le hQ2 hU

/-- Concrete 1-state counterexample to literal Theorem 2 at `|Q| = 1`: `rt(A) = 0`, `rt(H(A)) = 1`.
-/
theorem theorem2_card_one_counterexample :
    let A : DetAuto (Fin 1) Unit := ⟨fun q _ => q⟩
    HasResetThreshold A 0 ∧ HasResetThreshold (higginsAuto A) 1 ∧
      resetThreshold (higginsAuto A) ≠ 2 * resetThreshold A := by
  intro A
  have h := higginsAuto_hasResetThreshold_of_card_one (Q := Fin 1) (by simp) A
  have hrA : resetThreshold A = 0 := (hasResetThreshold_iff_resetThreshold.mp h.1).2
  have hrH : resetThreshold (higginsAuto A) = 1 :=
    (hasResetThreshold_iff_resetThreshold.mp h.2).2
  refine ⟨h.1, h.2, ?_⟩
  rw [hrA, hrH]
  omega

end RepairedTheorem2

/-! ## Section 5: Section 4 Preservation (Strong Connectivity & Properness) -/

section Section4Preservation

variable {Q α : Type*}

private def sumCollapse (r : Q ⊕ Q) : Q :=
  Sum.elim id id r

private theorem higginsAuto_reaches_proj (A : DetAuto Q α) {r₁ r₂ : Q ⊕ Q}
    (h : (higginsAuto A).Reaches r₁ r₂) : A.Reaches (sumCollapse r₁) (sumCollapse r₂) := by
  obtain ⟨w, rfl⟩ := h
  induction w generalizing r₁ with
  | nil => exact A.reaches_refl _
  | cons θ w ih =>
    rw [DetAuto.run_cons]
    have hstep : A.Reaches (sumCollapse r₁) (sumCollapse ((higginsAuto A).step r₁ θ)) := by
      cases θ with
      | none => cases r₁ <;> exact A.reaches_refl _
      | some j =>
        cases r₁ with
        | inl q => exact A.reaches_refl q
        | inr q => exact ⟨[j], rfl⟩
    exact A.reaches_trans hstep ih

/-- **Section 4 Preservation (Strong Connectivity):** for any nonempty alphabet `α`, `H(A)` is
strongly connected iff `A` is strongly connected. (The backward implication even holds unconditionally
without `Nonempty α`.) -/
theorem higginsAuto_stronglyConnected_iff [Nonempty α] (A : DetAuto Q α) :
    (higginsAuto A).StronglyConnected ↔ A.StronglyConnected := by
  constructor
  · intro hSC x y
    simpa [sumCollapse] using higginsAuto_reaches_proj A (hSC (Sum.inl x) (Sum.inl y))
  · intro hSC r₁ r₂
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hto_inl : ∀ r : Q ⊕ Q, ∃ x : Q, (higginsAuto A).Reaches r (Sum.inl x) := by
      intro r
      cases r with
      | inl q => exact ⟨q, (higginsAuto A).reaches_refl _⟩
      | inr q => exact ⟨A.step q a₀, ⟨[some a₀], rfl⟩⟩
    obtain ⟨x, hx⟩ := hto_inl r₁
    let y : Q := sumCollapse r₂
    obtain ⟨w, hw⟩ := hSC x y
    have h_inl : (higginsAuto A).Reaches (Sum.inl x) (Sum.inl y) :=
      ⟨higginsEncode w, by rw [higginsAuto_run_higginsEncode_inl, hw]⟩
    have h_fin : (higginsAuto A).Reaches (Sum.inl y) r₂ := by
      cases r₂ with
      | inl q => exact (higginsAuto A).reaches_refl _
      | inr q => exact ⟨[none], rfl⟩
    exact (higginsAuto A).reaches_trans hx ((higginsAuto A).reaches_trans h_inl h_fin)

/-- For `2 ≤ Fintype.card Q`, no synchronizing word of `higginsAuto A` can omit `none` (`b`). -/
theorem higginsAuto_not_isSyncExcluding_none [Fintype Q] (hQ : 2 ≤ Fintype.card Q)
    (A : DetAuto Q α) : ¬ IsSyncExcluding (higginsAuto A) none := by
  rintro ⟨w, hw, hnone⟩
  have hfix : ∀ (u : List (Option α)), none ∉ u →
      ∀ q : Q, (higginsAuto A).run (Sum.inl q) u = Sum.inl q := by
    intro u
    induction u with
    | nil => intro _ q; rfl
    | cons θ u ih =>
      intro hu q
      have hne : θ ≠ none := fun h => hu (h ▸ List.mem_cons_self ..)
      cases θ with
      | none => exact absurd rfl hne
      | some _ =>
        rw [DetAuto.run_cons, higginsAuto_step_some_inl]
        exact ih (fun hx => hu (List.mem_cons_of_mem _ hx)) q
  have hsub : Subsingleton Q := ⟨fun s t => by
    have h := hw (Sum.inl s) (Sum.inl t)
    rw [hfix w hnone s, hfix w hnone t] at h
    exact Sum.inl.inj h⟩
  have hle : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- **Section 4 Preservation (Essential Letters):** whenever `2 ≤ Fintype.card Q`, `higginsAuto A`
uses every letter essentially in every reset word iff `A` does. -/
theorem higginsAuto_allLettersEssential_iff [Fintype Q] (hQ : 2 ≤ Fintype.card Q)
    (A : DetAuto Q α) :
    AllLettersEssential (higginsAuto A) ↔ AllLettersEssential A := by
  constructor
  · rintro ⟨hsyncH, hessH⟩
    refine ⟨(higginsAuto_isSynchronizable_iff A).mp hsyncH, ?_⟩
    rintro a ⟨w, hw, ha⟩
    have hwne : w ≠ [] := by
      intro h0
      subst h0
      exact absurd (one_le_length_of_isSyncWord_of_two_le hQ hw) (by simp)
    apply hessH (some a)
    refine ⟨higginsEncode w, higginsAuto_isSyncWord_encode A hwne hw, ?_⟩
    rw [mem_higginsEncode_iff]
    rintro ⟨c, hc, hc_eq⟩
    rcases hc_eq with hnone | hsome
    · cases hnone
    · have := Option.some.inj hsome
      subst this
      exact ha hc
  · rintro ⟨hsyncA, hessA⟩
    refine ⟨(higginsAuto_isSynchronizable_iff A).mpr hsyncA, ?_⟩
    intro θ hEx
    cases θ with
    | none => exact higginsAuto_not_isSyncExcluding_none hQ A hEx
    | some a =>
      obtain ⟨U, hU, haU⟩ := hEx
      obtain ⟨v, hv, _, hv_mem, _⟩ := higginsAuto_decode_syncWord A hU
      exact hessA a ⟨v, hv, fun ha => haU (hv_mem a ha)⟩

/-- **Section 4 Preservation (Properness):** for any non-binary automaton `A` (`2 < |α|`) with
`2 ≤ |Q|`, `H(A)` is proper synchronizing iff `A` is proper synchronizing; and for any binary
automaton `A` (`|α| = 2`, `2 ≤ |Q|`), `H(A)` is proper synchronizing iff every reset word of `A`
uses both letters of `α`. -/
theorem higginsAuto_isProperSync_iff [Fintype Q] [Fintype α] (hQ : 2 ≤ Fintype.card Q)
    (hAlpha : 2 ≤ Fintype.card α) (A : DetAuto Q α) :
    IsProperSync (higginsAuto A) ↔ AllLettersEssential A := by
  have hOpt : 2 < Fintype.card (Option α) := by
    rw [Fintype.card_option]
    omega
  constructor
  · rintro ⟨_, hessH⟩
    exact (higginsAuto_allLettersEssential_iff hQ A).mp hessH
  · intro hessA
    exact ⟨hOpt, (higginsAuto_allLettersEssential_iff hQ A).mpr hessA⟩

/-- When `2 < |α|` and `2 ≤ |Q|`, `IsProperSync (higginsAuto A) ↔ IsProperSync A`. -/
theorem higginsAuto_isProperSync_iff_of_nonbinary [Fintype Q] [Fintype α]
    (hQ : 2 ≤ Fintype.card Q) (hAlpha : 2 < Fintype.card α) (A : DetAuto Q α) :
    IsProperSync (higginsAuto A) ↔ IsProperSync A := by
  rw [higginsAuto_isProperSync_iff hQ (by omega) A]
  exact ⟨fun h => ⟨hAlpha, h⟩, fun h => h.2⟩

end Section4Preservation

end PNP.Volkov18HigginsIdempotentCore
