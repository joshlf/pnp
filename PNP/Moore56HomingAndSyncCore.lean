/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Moore56SequentialMachineCore

/-!
# Machine Equivalence, Homing Sequences, and Synchronizing Words (Moore 1956)

Constructive equivalence testing, preset homing sequence bounds, and synchronizing (reset) word
characterizations building on `PNP.Moore56SequentialMachineCore` and Edward F. Moore,
*"Gedanken-Experiments on Sequential Machines"*, in *Automata Studies* (C. E. Shannon and
J. McCarthy, eds., Annals of Mathematics Studies 34, Princeton University Press, 1956),
pp. 129–153, `doi:10.1515/9781400882618-006`.

## Main Components

1. **Moore's Theorem 2 (`moore56_machine_equiv_bound`) and Verified Decider (`decideMooreEquiv`):**
   - Forms the disjoint-union machine `mooreDisjointUnion M₁ M₂` on `Q₁ ⊕ Q₂`, proving that two
     finite Moore machines of sizes `n` and `m` are input-output equivalent from `(s₁, s₂)` iff
     they agree on all input words of length `≤ n + m - 1` (and in fact `≤ n + m - 2`).
   - Implements a computable polynomial-step table-refinement decider `decideMooreEquiv` and
     proves `decideMooreEquiv_iff : decideMooreEquiv M₁ s₁ M₂ s₂ = true ↔ MachEquiv M₁ s₁ M₂ s₂`.
2. **Preset Homing Sequences (`IsHomingSeq`) and Sharp `≤ n(n - 1)/2` Existence Bound:**
   - Defines preset homing sequences (`IsHomingSeq`) and preset distinguishing sequences
     (`IsDistinguishingSeq`) for both Moore and Mealy machines.
   - Proves a pushforward equivalence-class rank monotonicity lemma (`card_relClasses_pushforward_ge`)
     and uses it to show that every reduced `n`-state Moore machine admits a preset homing
     sequence of length `≤ (n - 1) * (n - 2) / 2` (and hence `≤ n * (n - 1) / 2`,
     `moore56_reduced_has_homing_seq`).
3. **Synchronizing Words (`IsSyncWord`), Pair-Graph Characterization, Cubic Bound, and Decider:**
   - Proves the exact pair-merging characterization (`moore56_synchronizable_iff_pairs_mergeable`):
     a finite machine is synchronizable iff every pair of states can be merged by some word.
   - Proves that every mergeable pair merges within `≤ n(n - 1)/2` steps and every synchronizable
     `n`-state machine admits a synchronizing word of length `≤ (n - 1) * n * (n - 1) / 2`
     (`moore56_sync_word_cubic_bound`).
   - Implements the computable backward pair-graph decider `decideSynchronizable` with
     `decideSynchronizable_iff : decideSynchronizable M = true ↔ IsSynchronizable M`.
-/

namespace PNP.Moore56HomingAndSyncCore

open PNP.Moore56SequentialMachineCore

/-! ## Section 1: Disjoint-Union Machine, Moore's Theorem 2, and `decideMooreEquiv` -/

section MachineEquivalence

variable {Q₁ Q₂ α Ω : Type*}

/-- The disjoint-union Moore machine `M₁ ⊔ M₂` on `Q₁ ⊕ Q₂`. -/
def mooreDisjointUnion (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) :
    MooreMach (Q₁ ⊕ Q₂) α Ω where
  step
    | Sum.inl q, a => Sum.inl (M₁.step q a)
    | Sum.inr q, a => Sum.inr (M₂.step q a)
  out
    | Sum.inl q => M₁.out q
    | Sum.inr q => M₂.out q

/-- Running `mooreDisjointUnion M₁ M₂` from `Sum.inl s₁` stays in `Q₁` and matches `M₁.run`. -/
theorem disjointUnion_run_inl (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω)
    (s₁ : Q₁) (w : List α) :
    (mooreDisjointUnion M₁ M₂).run (Sum.inl s₁) w = Sum.inl (M₁.run s₁ w) := by
  induction w generalizing s₁ with
  | nil => rfl
  | cons a w ih => exact ih (M₁.step s₁ a)

/-- Running `mooreDisjointUnion M₁ M₂` from `Sum.inr s₂` stays in `Q₂` and matches `M₂.run`. -/
theorem disjointUnion_run_inr (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω)
    (s₂ : Q₂) (w : List α) :
    (mooreDisjointUnion M₁ M₂).run (Sum.inr s₂) w = Sum.inr (M₂.run s₂ w) := by
  induction w generalizing s₂ with
  | nil => rfl
  | cons a w ih => exact ih (M₂.step s₂ a)

/-- Output traces of `mooreDisjointUnion M₁ M₂` from `Sum.inl s₁` match `M₁.outTrace s₁`. -/
theorem disjointUnion_outTrace_inl (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω)
    (s₁ : Q₁) (w : List α) :
    (mooreDisjointUnion M₁ M₂).outTrace (Sum.inl s₁) w = M₁.outTrace s₁ w := by
  induction w generalizing s₁ with
  | nil => rfl
  | cons a w ih =>
    rw [MooreMach.outTrace_cons, MooreMach.outTrace_cons]
    exact congrArg (M₁.out s₁ :: ·) (ih (M₁.step s₁ a))

/-- Output traces of `mooreDisjointUnion M₁ M₂` from `Sum.inr s₂` match `M₂.outTrace s₂`. -/
theorem disjointUnion_outTrace_inr (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω)
    (s₂ : Q₂) (w : List α) :
    (mooreDisjointUnion M₁ M₂).outTrace (Sum.inr s₂) w = M₂.outTrace s₂ w := by
  induction w generalizing s₂ with
  | nil => rfl
  | cons a w ih =>
    rw [MooreMach.outTrace_cons, MooreMach.outTrace_cons]
    exact congrArg (M₂.out s₂ :: ·) (ih (M₂.step s₂ a))

/-- Two pointed Moore machines `(M₁, s₁)` and `(M₂, s₂)` are input-output equivalent
(`MachEquiv`) if they produce identical output traces on every input word. -/
def MachEquiv (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁) (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂) : Prop :=
  ∀ w : List α, M₁.outTrace s₁ w = M₂.outTrace s₂ w

/-- Bounded-length input-output equivalence up to input word length `k`. -/
def MachEquivK (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁) (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂)
    (k : ℕ) : Prop :=
  ∀ w : List α, w.length ≤ k → M₁.outTrace s₁ w = M₂.outTrace s₂ w

/-- `MachEquiv` is equivalent to `Indist` in the disjoint-union machine. -/
theorem machEquiv_iff_indist_disjointUnion (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁)
    (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂) :
    MachEquiv M₁ s₁ M₂ s₂ ↔ Indist (mooreDisjointUnion M₁ M₂) (Sum.inl s₁) (Sum.inr s₂) := by
  constructor
  · intro h w
    rw [disjointUnion_outTrace_inl, disjointUnion_outTrace_inr]
    exact h w
  · intro h w
    have hw := h w
    rwa [disjointUnion_outTrace_inl, disjointUnion_outTrace_inr] at hw

/-- `MachEquivK` is equivalent to `IndistK` in the disjoint-union machine. -/
theorem machEquivK_iff_indistK_disjointUnion (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁)
    (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂) (k : ℕ) :
    MachEquivK M₁ s₁ M₂ s₂ k ↔
      IndistK (mooreDisjointUnion M₁ M₂) k (Sum.inl s₁) (Sum.inr s₂) := by
  constructor
  · intro h w hw
    rw [disjointUnion_outTrace_inl, disjointUnion_outTrace_inr]
    exact h w hw
  · intro h w hw
    have h' := h w hw
    rwa [disjointUnion_outTrace_inl, disjointUnion_outTrace_inr] at h'

/-- **Sharp Moore Theorem 2 (`moore56_machine_equiv_bound_sharp`):**
Two finite Moore machines of sizes `n` and `m` are equivalent from `(s₁, s₂)` iff they agree on
all input words of length `≤ n + m - 2` (i.e., output traces of length `≤ n + m - 1`). -/
theorem moore56_machine_equiv_bound_sharp [Fintype Q₁] [Fintype Q₂]
    (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁) (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂) :
    MachEquiv M₁ s₁ M₂ s₂ ↔
      MachEquivK M₁ s₁ M₂ s₂ (Fintype.card Q₁ + Fintype.card Q₂ - 2) := by
  have h1 : 1 ≤ Fintype.card Q₁ := Fintype.card_pos_iff.mpr ⟨s₁⟩
  have h2 : 1 ≤ Fintype.card Q₂ := Fintype.card_pos_iff.mpr ⟨s₂⟩
  have hsum : Fintype.card (Q₁ ⊕ Q₂) = Fintype.card Q₁ + Fintype.card Q₂ := Fintype.card_sum
  rw [machEquiv_iff_indist_disjointUnion, machEquivK_iff_indistK_disjointUnion, ← hsum]
  exact (moore56_distinguishability_bound_n_sub_2 (mooreDisjointUnion M₁ M₂)
    (by omega) (Sum.inl s₁) (Sum.inr s₂)).symm

/-- **Moore's Theorem 2 (`moore56_machine_equiv_bound`):**
Two finite Moore machines `M₁` (`n` states) and `M₂` (`m` states) are input-output equivalent
from `(s₁, s₂)` iff they produce identical output traces on all input words of length
`≤ n + m - 1`. -/
theorem moore56_machine_equiv_bound [Fintype Q₁] [Fintype Q₂]
    (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁) (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂) :
    MachEquiv M₁ s₁ M₂ s₂ ↔
      MachEquivK M₁ s₁ M₂ s₂ (Fintype.card Q₁ + Fintype.card Q₂ - 1) := by
  have h1 : 1 ≤ Fintype.card Q₁ := Fintype.card_pos_iff.mpr ⟨s₁⟩
  have h2 : 1 ≤ Fintype.card Q₂ := Fintype.card_pos_iff.mpr ⟨s₂⟩
  have hsum : Fintype.card (Q₁ ⊕ Q₂) = Fintype.card Q₁ + Fintype.card Q₂ := Fintype.card_sum
  rw [machEquiv_iff_indist_disjointUnion, machEquivK_iff_indistK_disjointUnion, ← hsum]
  exact (moore56_distinguishability_bound_n_sub_1 (mooreDisjointUnion M₁ M₂)
    (by omega) (Sum.inl s₁) (Sum.inr s₂)).symm

/-- Initial pair table of `(q₁, q₂) ∈ Q₁ × Q₂` whose immediate Moore outputs agree. -/
def equivInit [Fintype Q₁] [Fintype Q₂] [DecidableEq Ω]
    (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) : Finset (Q₁ × Q₂) :=
  Finset.univ.filter (fun p => M₁.out p.1 = M₂.out p.2)

/-- One step of partition-table refinement on `Q₁ × Q₂`: retain pairs whose successors under
every input symbol remain in the table `R`. -/
def equivStep [Fintype α] [DecidableEq Q₁] [DecidableEq Q₂]
    (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω)
    (R : Finset (Q₁ × Q₂)) : Finset (Q₁ × Q₂) :=
  R.filter (fun p => ∀ a : α, (M₁.step p.1 a, M₂.step p.2 a) ∈ R)

/-- `k`-fold refinement table computing exact `MachEquivK · · · · k`. -/
def equivIter [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype α] [DecidableEq Ω]
    (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) (k : ℕ) : Finset (Q₁ × Q₂) :=
  (equivStep M₁ M₂)^[k] (equivInit M₁ M₂)

/-- Membership in `equivIter M₁ M₂ k` characterizes `MachEquivK M₁ q₁ M₂ q₂ k` exactly. -/
theorem mem_equivIter_iff [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype α] [DecidableEq Ω]
    (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) (k : ℕ) :
    ∀ q₁ q₂, (q₁, q₂) ∈ equivIter M₁ M₂ k ↔ MachEquivK M₁ q₁ M₂ q₂ k := by
  induction k with
  | zero =>
    intro q₁ q₂
    simp only [equivIter, Function.iterate_zero, id_eq, equivInit, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h w hw
      cases w with
      | nil => simpa using h
      | cons a w => simp at hw
    · intro h
      have h0 := h [] (by simp)
      simpa using h0
  | succ k ih =>
    intro q₁ q₂
    have hstep : equivIter M₁ M₂ (k + 1) = equivStep M₁ M₂ (equivIter M₁ M₂ k) := by
      simp [equivIter, Function.iterate_succ_apply']
    rw [hstep, equivStep, Finset.mem_filter]
    constructor
    · rintro ⟨hk, hall⟩ w hw
      cases w with
      | nil => exact (ih q₁ q₂).mp hk [] (Nat.zero_le k)
      | cons a w =>
        simp only [List.length_cons] at hw
        have h0 := (ih q₁ q₂).mp hk [] (Nat.zero_le k)
        simp only [MooreMach.outTrace_nil, List.cons.injEq, and_true] at h0
        simp only [MooreMach.outTrace_cons, List.cons.injEq]
        exact ⟨h0, (ih (M₁.step q₁ a) (M₂.step q₂ a)).mp (hall a) w (by omega)⟩
    · intro h
      refine ⟨(ih q₁ q₂).mpr (fun w hw => h w (Nat.le_succ_of_le hw)), fun a => ?_⟩
      apply (ih (M₁.step q₁ a) (M₂.step q₂ a)).mpr
      intro w hw
      have ha := h (a :: w) (by simp; omega)
      simp only [MooreMach.outTrace_cons, List.cons.injEq] at ha
      exact ha.2

/-- Computable polynomial-step decider for Moore machine equivalence `MachEquiv M₁ s₁ M₂ s₂`. -/
def decideMooreEquiv [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype α] [DecidableEq Ω]
    (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁) (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂) : Bool :=
  decide ((s₁, s₂) ∈ equivIter M₁ M₂ (Fintype.card Q₁ + Fintype.card Q₂ - 1))

/-- Soundness and completeness of `decideMooreEquiv`: returns `true` iff `MachEquiv M₁ s₁ M₂ s₂`. -/
theorem decideMooreEquiv_iff [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype α] [DecidableEq Ω]
    (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁) (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂) :
    decideMooreEquiv M₁ s₁ M₂ s₂ = true ↔ MachEquiv M₁ s₁ M₂ s₂ := by
  unfold decideMooreEquiv
  rw [decide_eq_true_eq, mem_equivIter_iff, ← moore56_machine_equiv_bound]

end MachineEquivalence

/-! ## Section 2: Equivalence Pushforward Rank Bound and Preset Homing Sequences -/

section HomingSequences

variable {Q α Ω : Type*}

/-- A preset input word `w` is a *homing sequence* for a Moore machine `M` if the observed output
trace `M.outTrace s w` uniquely determines the final state `M.run s w`. -/
def IsHomingSeq (M : MooreMach Q α Ω) (w : List α) : Prop :=
  ∀ s t : Q, M.outTrace s w = M.outTrace t w → M.run s w = M.run t w

/-- A preset input word `w` is a *distinguishing (state-diagnosing) sequence* for a Moore machine
`M` if the observed output trace `M.outTrace s w` uniquely determines the initial state `s`. -/
def IsDistinguishingSeq (M : MooreMach Q α Ω) (w : List α) : Prop :=
  ∀ s t : Q, M.outTrace s w = M.outTrace t w → s = t

/-- Every preset distinguishing sequence is a preset homing sequence. -/
theorem IsDistinguishingSeq.isHomingSeq {M : MooreMach Q α Ω} {w : List α}
    (h : IsDistinguishingSeq M w) : IsHomingSeq M w :=
  fun s t htr => congrArg (fun q => M.run q w) (h s t htr)

/-- A preset input word `w` is a *homing sequence* for a Mealy machine `M` if the observed output
trace uniquely determines the final state. -/
def MealyIsHomingSeq (M : MealyMach Q α Ω) (w : List α) : Prop :=
  ∀ s t : Q, M.outTrace s w = M.outTrace t w → M.run s w = M.run t w

/-- A preset input word `w` is a *distinguishing sequence* for a Mealy machine `M` if the observed
output trace uniquely determines the initial state. -/
def MealyIsDistinguishingSeq (M : MealyMach Q α Ω) (w : List α) : Prop :=
  ∀ s t : Q, M.outTrace s w = M.outTrace t w → s = t

/-- Merges the equivalence classes of `x` and `y` inside an equivalence relation `E`. -/
def mergePair (E : Q → Q → Prop) (x y : Q) (u v : Q) : Prop :=
  E u v ∨ (E u x ∧ E y v) ∨ (E u y ∧ E x v)

/-- `mergePair E x y` is an equivalence relation whenever `E` is. -/
theorem mergePair_equivalence {E : Q → Q → Prop} (hE : Equivalence E) (x y : Q) :
    Equivalence (mergePair E x y) where
  refl u := Or.inl (hE.refl u)
  symm := by
    intro u v h
    rcases h with huv | ⟨hux, hyv⟩ | ⟨huy, hxv⟩
    · exact Or.inl (hE.symm huv)
    · exact Or.inr (Or.inr ⟨hE.symm hyv, hE.symm hux⟩)
    · exact Or.inr (Or.inl ⟨hE.symm hxv, hE.symm huy⟩)
  trans := by
    intro u v w huv hvw
    rcases huv with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hvw with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl (hE.trans h1 h3)
    · exact Or.inr (Or.inl ⟨hE.trans h1 h3, h4⟩)
    · exact Or.inr (Or.inr ⟨hE.trans h1 h3, h4⟩)
    · exact Or.inr (Or.inl ⟨h1, hE.trans h2 h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h4⟩)
    · exact Or.inl (hE.trans h1 h4)
    · exact Or.inr (Or.inr ⟨h1, hE.trans h2 h3⟩)
    · exact Or.inl (hE.trans h1 h4)
    · exact Or.inr (Or.inr ⟨h1, h4⟩)

/-- Merging one pair `(x, y)` reduces the number of equivalence classes by at most `1`. -/
theorem card_relClasses_mergePair_ge [Fintype Q] {E : Q → Q → Prop} (hE : Equivalence E)
    (x y : Q) :
    (relClasses E).card ≤ (relClasses (mergePair E x y)).card + 1 := by
  classical
  have hM : Equivalence (mergePair E x y) := mergePair_equivalence hE x y
  have hsub : ∀ u v, E u v → mergePair E x y u v := fun _ _ h => Or.inl h
  let S : Finset (Finset Q) := (relClasses E).erase (relClass E y)
  have hinj : Set.InjOn (coarsenClass (mergePair E x y)) (S : Set (Finset Q)) := by
    intro C₁ hC₁ C₂ hC₂ hEq
    simp only [S, Finset.mem_coe, Finset.mem_erase, relClasses, Finset.mem_image,
      Finset.mem_univ, true_and] at hC₁ hC₂
    obtain ⟨hne₁, ⟨u, rfl⟩⟩ := hC₁
    obtain ⟨hne₂, ⟨v, rfl⟩⟩ := hC₂
    rw [coarsenClass_relClass hM hE hsub u, coarsenClass_relClass hM hE hsub v] at hEq
    have huv : mergePair E x y u v := (relClass_eq_iff hM).mp hEq
    have hnyu : ¬ E y u := fun h => hne₁ ((relClass_eq_iff hE).mpr (hE.symm h))
    have hnyv : ¬ E y v := fun h => hne₂ ((relClass_eq_iff hE).mpr (hE.symm h))
    rcases huv with h | ⟨_, hyv⟩ | ⟨huy, _⟩
    · exact (relClass_eq_iff hE).mpr h
    · exact False.elim (hnyv hyv)
    · exact False.elim (hnyu (hE.symm huy))
  have himg_sub : S.image (coarsenClass (mergePair E x y)) ⊆ relClasses (mergePair E x y) := by
    intro D hD
    simp only [Finset.mem_image, S, Finset.mem_erase, relClasses, Finset.mem_image,
      Finset.mem_univ, true_and] at hD ⊢
    obtain ⟨C, ⟨_, ⟨q, rfl⟩⟩, rfl⟩ := hD
    exact ⟨q, (coarsenClass_relClass hM hE hsub q).symm⟩
  have hcardS : S.card = (relClasses E).card - 1 :=
    Finset.card_erase_of_mem (relClass_mem_relClasses E y)
  have hcard_le : S.card ≤ (relClasses (mergePair E x y)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  have hpos : 1 ≤ (relClasses E).card :=
    Finset.one_le_card.mpr ⟨relClass E y, relClass_mem_relClasses E y⟩
  omega

/-- Iteratively merges a list of pairs `(x, y)` into an equivalence relation `E`. -/
def mergeEdges (E : Q → Q → Prop) : List (Q × Q) → Q → Q → Prop
  | [], u, v => E u v
  | (x, y) :: es, u, v => mergeEdges (mergePair E x y) es u v

/-- `mergeEdges E es` is an equivalence relation whenever `E` is. -/
theorem mergeEdges_equivalence {E : Q → Q → Prop} (hE : Equivalence E) (es : List (Q × Q)) :
    Equivalence (mergeEdges E es) := by
  induction es generalizing E with
  | nil => exact hE
  | cons p es ih => exact ih (mergePair_equivalence hE p.1 p.2)

/-- `E` refines `mergeEdges E es`. -/
theorem mergeEdges_of_rel {E : Q → Q → Prop} (es : List (Q × Q)) {u v : Q} (h : E u v) :
    mergeEdges E es u v := by
  induction es generalizing E with
  | nil => exact h
  | cons p es ih => exact ih (Or.inl h)

/-- Every pair `(x, y)` in `es` is related under `mergeEdges E es`. -/
theorem mergeEdges_of_mem {E : Q → Q → Prop} (hE : Equivalence E) {es : List (Q × Q)}
    {x y : Q} (hmem : (x, y) ∈ es) : mergeEdges E es x y := by
  induction es generalizing E with
  | nil => simp at hmem
  | cons p es ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact mergeEdges_of_rel es (Or.inr (Or.inl ⟨hE.refl x, hE.refl y⟩))
    · exact ih (mergePair_equivalence hE p.1 p.2) htail

/-- Merging `m` pairs reduces the equivalence-class count by at most `m`. -/
theorem card_relClasses_mergeEdges_ge [Fintype Q] {E : Q → Q → Prop} (hE : Equivalence E)
    (es : List (Q × Q)) :
    (relClasses E).card ≤ (relClasses (mergeEdges E es)).card + es.length := by
  induction es generalizing E with
  | nil => simp [mergeEdges]
  | cons p es ih =>
    have h1 := card_relClasses_mergePair_ge hE p.1 p.2
    have h2 := ih (mergePair_equivalence hE p.1 p.2)
    have heq : mergeEdges E (p :: es) = mergeEdges (mergePair E p.1 p.2) es := rfl
    rw [heq, List.length_cons]
    omega

/-- **Pushforward Equivalence-Class Rank Bound (`card_relClasses_pushforward_ge`):**
Let `E` be an equivalence relation on a finite type `Q` and `f : Q → Q` any transition map.
If `F` is an equivalence relation contained in the equivalence closure of
`{(f q₁, f q₂) | E q₁ q₂}`, then `F` has at least as many equivalence classes as `E`. -/
theorem card_relClasses_pushforward_ge [Fintype Q] {E F : Q → Q → Prop}
    (hE : Equivalence E) (hF : Equivalence F) (f : Q → Q)
    (huniv : ∀ G : Q → Q → Prop, Equivalence G →
      (∀ q₁ q₂, E q₁ q₂ → G (f q₁) (f q₂)) → ∀ x y, F x y → G x y) :
    (relClasses E).card ≤ (relClasses F).card := by
  classical
  let s : Setoid Q := Setoid.mk E hE
  let rep : Q → Q := fun q => Quotient.out (Quotient.mk s q)
  have hrep_rel : ∀ q, E q (rep q) := fun q =>
    Quotient.exact (Quotient.out_eq (Quotient.mk s q)).symm
  have hrep_eq : ∀ q₁ q₂, E q₁ q₂ → rep q₁ = rep q₂ := fun q₁ q₂ h =>
    congrArg Quotient.out (Quotient.sound h)
  have hrep_idem : ∀ q, rep (rep q) = rep q := fun q =>
    (hrep_eq q (rep q) (hrep_rel q)).symm
  let reps : Finset Q := Finset.univ.filter (fun q => q = rep q)
  let nonReps : Finset Q := Finset.univ.filter (fun q => q ≠ rep q)
  have hreps_card : reps.card = (relClasses E).card := by
    have hinj : Set.InjOn (relClass E) (reps : Set Q) := by
      intro a ha b hb hEq
      simp only [reps, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hab : E a b := (relClass_eq_iff hE).mp hEq
      rw [ha, hb]
      exact hrep_eq a b hab
    have himg : reps.image (relClass E) = relClasses E := by
      ext C
      simp only [Finset.mem_image, reps, Finset.mem_filter, Finset.mem_univ, true_and,
        relClasses]
      constructor
      · rintro ⟨q, _, rfl⟩
        exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨rep q, (hrep_idem q).symm, (relClass_eq_iff hE).mpr (hE.symm (hrep_rel q))⟩
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hpart : reps.card + nonReps.card = Fintype.card Q := by
    have hdisj : Disjoint reps nonReps := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [reps, nonReps, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    have hunion : reps ∪ nonReps = Finset.univ := by
      ext q
      simp only [Finset.mem_union, reps, nonReps, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact em (q = rep q)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  let es : List (Q × Q) := nonReps.toList.map (fun q => (f q, f (rep q)))
  have hes_len : es.length = nonReps.card := by
    simp [es]
  let G : Q → Q → Prop := mergeEdges Eq es
  have hG : Equivalence G := mergeEdges_equivalence eq_equivalence es
  have hG_card : (relClasses E).card ≤ (relClasses G).card := by
    have hge := card_relClasses_mergeEdges_ge eq_equivalence es
    rw [card_relClasses_eq_card, hes_len] at hge
    change Fintype.card Q ≤ (relClasses G).card + nonReps.card at hge
    omega
  have hG_rep : ∀ q, G (f q) (f (rep q)) := by
    intro q
    by_cases hq : q = rep q
    · rw [← hq]
      exact hG.refl (f q)
    · apply mergeEdges_of_mem eq_equivalence
      simp only [es, List.mem_map, Finset.mem_toList, nonReps, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨q, hq, rfl⟩
  have hG_push : ∀ q₁ q₂, E q₁ q₂ → G (f q₁) (f q₂) := by
    intro q₁ q₂ h12
    have h1 := hG_rep q₁
    have h2 := hG_rep q₂
    rw [hrep_eq q₁ q₂ h12] at h1
    exact hG.trans h1 (hG.symm h2)
  have hFG : ∀ x y, F x y → G x y := huniv G hG hG_push
  exact le_trans hG_card (card_relClasses_le_of_refines hG hF hFG)

/-- Two states `q₁, q₂` are *co-uncertain after `w`* (`HomingPair M w q₁ q₂`) if they can be
reached via `w` from two initial states that produced identical output traces on `w`. -/
def HomingPair (M : MooreMach Q α Ω) (w : List α) (q₁ q₂ : Q) : Prop :=
  ∃ s₁ s₂ : Q, M.outTrace s₁ w = M.outTrace s₂ w ∧ M.run s₁ w = q₁ ∧ M.run s₂ w = q₂

/-- The equivalence closure of `HomingPair M w` on `Q`, defined via its universal property. -/
def HomingEq (M : MooreMach Q α Ω) (w : List α) (q₁ q₂ : Q) : Prop :=
  ∀ G : Q → Q → Prop, Equivalence G → (∀ a b, HomingPair M w a b → G a b) → G q₁ q₂

/-- `HomingEq M w` is an equivalence relation on `Q`. -/
theorem homingEq_equivalence (M : MooreMach Q α Ω) (w : List α) :
    Equivalence (HomingEq M w) where
  refl _ _ hG _ := hG.refl _
  symm h G hG hsub := hG.symm (h G hG hsub)
  trans h1 h2 G hG hsub := hG.trans (h1 G hG hsub) (h2 G hG hsub)

/-- Every `HomingPair M w` pair lies in `HomingEq M w`. -/
theorem homingEq_of_pair (M : MooreMach Q α Ω) (w : List α) {q₁ q₂ : Q}
    (h : HomingPair M w q₁ q₂) : HomingEq M w q₁ q₂ :=
  fun _ _ hsub => hsub q₁ q₂ h

/-- At `w = []`, `HomingEq M []` coincides with equality of immediate Moore outputs. -/
theorem homingEq_nil_iff (M : MooreMach Q α Ω) (q₁ q₂ : Q) :
    HomingEq M [] q₁ q₂ ↔ M.out q₁ = M.out q₂ := by
  constructor
  · intro h
    apply h (fun a b => M.out a = M.out b)
      ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    rintro a b ⟨s₁, s₂, htr, rfl, rfl⟩
    simpa using htr
  · intro hout
    apply homingEq_of_pair
    exact ⟨q₁, q₂, by simpa using hout, rfl, rfl⟩

/-- If `HomingEq M w` has `Fintype.card Q` classes, then `w` is a preset homing sequence. -/
theorem isHomingSeq_of_card_homingEq [Fintype Q] (M : MooreMach Q α Ω) (w : List α)
    (hcard : (relClasses (HomingEq M w)).card = Fintype.card Q) :
    IsHomingSeq M w := by
  intro s t htr
  apply eq_of_card_relClasses_eq (homingEq_equivalence M w) hcard
  exact homingEq_of_pair M w ⟨s, t, htr, rfl, rfl⟩

/-- When a reduced `n`-state Moore machine still has `p < n` homing-equivalence classes after `w`
(with `p ≥ 2`), there exists an input word `u` of length `≤ p - 1` that splits at least one
`HomingEq M w` class. -/
theorem exists_short_homing_split [Fintype Q] (M : MooreMach Q α Ω) (hRed : IsReduced M)
    (w : List α) (hp2 : 2 ≤ (relClasses (HomingEq M w)).card)
    (hplt : (relClasses (HomingEq M w)).card < Fintype.card Q) :
    ∃ u : List α, u.length ≤ (relClasses (HomingEq M w)).card - 1 ∧
      ∃ q₁ q₂ : Q, HomingEq M w q₁ q₂ ∧ M.outTrace q₁ u ≠ M.outTrace q₂ u := by
  set p := (relClasses (HomingEq M w)).card
  by_contra hno
  push Not at hno
  have href : ∀ q₁ q₂, HomingEq M w q₁ q₂ → IndistK M (p - 1) q₁ q₂ := by
    intro q₁ q₂ h12 u hu
    exact hno u hu q₁ q₂ h12
  have hle_p : (relClasses (IndistK M (p - 1))).card ≤ p :=
    card_relClasses_le_of_refines (indistK_equivalence M (p - 1))
      (homingEq_equivalence M w) href
  have hneq_pair : ∃ a b : Q, HomingEq M w a b ∧ a ≠ b := by
    by_contra hall
    push Not at hall
    have hsub_eq : ∀ a b, HomingEq M w a b → a = b := hall
    have hge := card_relClasses_le_of_refines (homingEq_equivalence M w) eq_equivalence
      (fun a b h => by subst h; exact (homingEq_equivalence M w).refl a)
    have hle := card_relClasses_le_of_refines eq_equivalence (homingEq_equivalence M w) hsub_eq
    rw [card_relClasses_eq_card] at hle
    omega
  obtain ⟨a, b, hab_hom, hab_ne⟩ := hneq_pair
  have hab_k : IndistK M (p - 1) a b := href a b hab_hom
  have hab_not_ind : ¬ Indist M a b := fun h => hab_ne (hRed a b h)
  have hStrict : ∀ j < p - 1, ∃ s t, IndistK M j s t ∧ ¬ IndistK M (j + 1) s t := by
    intro j hj
    by_contra hstab_neg
    push Not at hstab_neg
    have hstab : ∀ s t, IndistK M j s t ↔ IndistK M (j + 1) s t :=
      fun s t => ⟨hstab_neg s t, indistK_mono_succ M j⟩
    have hfull := moore56_partition_stabilization M j hstab a b
    have hj_ab : IndistK M j a b := indistK_antitone M (by omega) hab_k
    exact hab_not_ind (hfull.mp hj_ab)
  have hc0 : 2 ≤ (relClasses (IndistK M 0)).card := by
    by_contra hlt2
    have hconst : ∀ s t : Q, M.out s = M.out t := by
      intro s t
      by_contra hne
      have h2 := two_le_card_relClasses (indistK_equivalence M 0)
        (fun h => hne ((indistK_zero_iff M s t).mp h))
      omega
    have hstab0 : ∀ s t, IndistK M 0 s t ↔ IndistK M 1 s t := by
      intro s t
      refine ⟨fun _ => (indistK_succ_iff M 0 s t).mpr
        ⟨hconst s t, fun x => (indistK_zero_iff M _ _).mpr (hconst _ _)⟩,
        indistK_mono_succ M 0⟩
    have h0 := moore56_partition_stabilization M 0 hstab0 a b
    exact hab_not_ind (h0.mp ((indistK_zero_iff M a b).mpr (hconst a b)))
  have hchain := card_relClasses_chain_ge
    (fun k => indistK_equivalence M k)
    (fun k _ _ h => indistK_mono_succ M k h)
    hStrict
  omega

/-- Appending a splitting word `u` strictly increases the number of `HomingEq` classes. -/
theorem card_homingEq_append_gt [Fintype Q] (M : MooreMach Q α Ω) (w u : List α)
    {q₁ q₂ : Q} (h12 : HomingEq M w q₁ q₂) (hsplit : M.outTrace q₁ u ≠ M.outTrace q₂ u) :
    (relClasses (HomingEq M w)).card < (relClasses (HomingEq M (w ++ u))).card := by
  let E' : Q → Q → Prop := fun a b => HomingEq M w a b ∧ M.outTrace a u = M.outTrace b u
  have hE' : Equivalence E' := {
    refl := fun a => ⟨(homingEq_equivalence M w).refl a, rfl⟩
    symm := fun ⟨h1, h2⟩ => ⟨(homingEq_equivalence M w).symm h1, h2.symm⟩
    trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨(homingEq_equivalence M w).trans h1 h3, h2.trans h4⟩
  }
  have hlt : (relClasses (HomingEq M w)).card < (relClasses E').card :=
    card_relClasses_lt_of_strict_refines (homingEq_equivalence M w) hE'
      (fun _ _ h => h.1) h12 (fun h => hsplit h.2)
  have hpush : (relClasses E').card ≤ (relClasses (HomingEq M (w ++ u))).card := by
    apply card_relClasses_pushforward_ge hE' (homingEq_equivalence M (w ++ u)) (fun q => M.run q u)
    intro G hG hG_push x y hxy
    apply hxy G hG
    rintro a b ⟨s₁, s₂, htr, rfl, rfl⟩
    have hde := (MooreMach.outTrace_append_eq_iff M s₁ s₂ w u).mp htr
    rw [MooreMach.run_append, MooreMach.run_append]
    apply hG_push
    exact ⟨homingEq_of_pair M w ⟨s₁, s₂, hde.1, rfl, rfl⟩, hde.2⟩
  exact lt_of_lt_of_le hlt hpush

/-- Inductive helper for preset homing sequence construction from an arbitrary prefix `w`. -/
theorem exists_homing_extension_aux [Fintype Q] (M : MooreMach Q α Ω) (hRed : IsReduced M) :
    ∀ (d : ℕ) (w : List α),
      2 ≤ (relClasses (HomingEq M w)).card →
      Fintype.card Q - (relClasses (HomingEq M w)).card = d →
      ∃ v : List α, IsHomingSeq M (w ++ v) ∧
        2 * v.length ≤
          (Fintype.card Q - (relClasses (HomingEq M w)).card) *
            (Fintype.card Q + (relClasses (HomingEq M w)).card - 3) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w hp2 hd
    set n := Fintype.card Q
    set p := (relClasses (HomingEq M w)).card
    have hp_le : p ≤ n := card_relClasses_le (HomingEq M w)
    by_cases hpeq : p = n
    · refine ⟨[], ?_, ?_⟩
      · simpa using isHomingSeq_of_card_homingEq M w hpeq
      · simp [hpeq]
    · have hplt : p < n := lt_of_le_of_ne hp_le hpeq
      obtain ⟨u, hulen, q₁, q₂, h12, hsplit⟩ := exists_short_homing_split M hRed w hp2 hplt
      have hgt := card_homingEq_append_gt M w u h12 hsplit
      set p' := (relClasses (HomingEq M (w ++ u))).card
      have hp'_le : p' ≤ n := card_relClasses_le (HomingEq M (w ++ u))
      have hd' : n - p' < d := by omega
      obtain ⟨v', hv'_hom, hv'_len⟩ := ih (n - p') hd' (w ++ u) (by omega) rfl
      refine ⟨u ++ v', ?_, ?_⟩
      · rwa [← List.append_assoc]
      · have hlen : (u ++ v').length = u.length + v'.length := List.length_append
        rw [hlen]
        change 2 * v'.length ≤ (n - p') * (n + p' - 3) at hv'_len
        have hstep_alg :
            2 * (p - 1) + (n - p') * (n + p' - 3) ≤ (n - p) * (n + p - 3) := by
          zify [show 1 ≤ p by omega, show p' ≤ n by omega, show p ≤ n by omega,
            show 3 ≤ n + p' by omega, show 3 ≤ n + p by omega]
          nlinarith
        omega

/-- **Sharp Moore Preset Homing Sequence Theorem (`moore56_reduced_has_homing_seq_sharp`):**
Every reduced `n`-state Moore machine admits a preset homing sequence of length at most
`(n - 1) * (n - 2) / 2`. -/
theorem moore56_reduced_has_homing_seq_sharp [Fintype Q] (M : MooreMach Q α Ω)
    (hRed : IsReduced M) :
    ∃ w : List α, IsHomingSeq M w ∧
      w.length ≤ (Fintype.card Q - 1) * (Fintype.card Q - 2) / 2 := by
  by_cases hn2 : 2 ≤ Fintype.card Q
  · have hp2 : 2 ≤ (relClasses (HomingEq M [])).card := by
      have hne_st : ∃ s t : Q, s ≠ t := by
        by_contra hall
        push Not at hall
        have hsub : Subsingleton Q := ⟨hall⟩
        have hle1 : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      obtain ⟨s, t, hst⟩ := hne_st
      by_contra hlt2
      have hconst : ∀ a b : Q, M.out a = M.out b := by
        intro a b
        by_contra hne
        have h2 := two_le_card_relClasses (homingEq_equivalence M [])
          (fun h => hne ((homingEq_nil_iff M a b).mp h))
        omega
      have hstab0 : ∀ a b, IndistK M 0 a b ↔ IndistK M 1 a b := by
        intro a b
        refine ⟨fun _ => (indistK_succ_iff M 0 a b).mpr
          ⟨hconst a b, fun x => (indistK_zero_iff M _ _).mpr (hconst _ _)⟩,
          indistK_mono_succ M 0⟩
      have h0 := moore56_partition_stabilization M 0 hstab0 s t
      exact hst (hRed s t (h0.mp ((indistK_zero_iff M s t).mpr (hconst s t))))
    obtain ⟨w, hw_hom, hw_len⟩ :=
      exists_homing_extension_aux M hRed (Fintype.card Q - (relClasses (HomingEq M [])).card)
        [] hp2 rfl
    refine ⟨w, by simpa using hw_hom, ?_⟩
    set n := Fintype.card Q
    set p := (relClasses (HomingEq M [])).card
    have hp_le : p ≤ n := card_relClasses_le (HomingEq M [])
    have hquad : (n - p) * (n + p - 3) ≤ (n - 1) * (n - 2) := by
      zify [hp_le, show 3 ≤ n + p by omega, show 1 ≤ n by omega, show 2 ≤ n by omega]
      nlinarith
    have h2le : 2 * w.length ≤ (n - 1) * (n - 2) := le_trans hw_len hquad
    omega
  · refine ⟨[], ?_, by simp⟩
    intro s t _
    have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim _ _

/-- **Moore's Preset Homing Sequence Existence Theorem (`moore56_reduced_has_homing_seq`):**
Every reduced `n`-state Moore machine admits a preset homing sequence of length at most
`n * (n - 1) / 2`. -/
theorem moore56_reduced_has_homing_seq [Fintype Q] (M : MooreMach Q α Ω)
    (hRed : IsReduced M) :
    ∃ w : List α, IsHomingSeq M w ∧
      w.length ≤ Fintype.card Q * (Fintype.card Q - 1) / 2 := by
  obtain ⟨w, hhom, hlen⟩ := moore56_reduced_has_homing_seq_sharp M hRed
  refine ⟨w, hhom, le_trans hlen ?_⟩
  apply Nat.div_le_div_right
  have h1 : Fintype.card Q - 2 ≤ Fintype.card Q := Nat.sub_le _ _
  calc
    (Fintype.card Q - 1) * (Fintype.card Q - 2)
        ≤ (Fintype.card Q - 1) * Fintype.card Q := Nat.mul_le_mul_left _ h1
    _ = Fintype.card Q * (Fintype.card Q - 1) := Nat.mul_comm _ _

end HomingSequences

/-! ## Section 3: Synchronizing Words, Pair-Graph Characterization, Cubic Bound, and Decider -/

section SynchronizingWords

variable {Q α Ω : Type*}

/-- A word `w` is a *synchronizing (reset) word* for `M` if running `w` drives all states to
the exact same destination state. -/
def IsSyncWord (M : MooreMach Q α Ω) (w : List α) : Prop :=
  ∀ s t : Q, M.run s w = M.run t w

/-- A machine `M` is *synchronizable* if it admits at least one synchronizing word. -/
def IsSynchronizable (M : MooreMach Q α Ω) : Prop :=
  ∃ w : List α, IsSyncWord M w

/-- Every pair of states `(s, t)` can be merged by some input word. -/
def PairsMergeable (M : MooreMach Q α Ω) : Prop :=
  ∀ s t : Q, ∃ w : List α, M.run s w = M.run t w

/-- `n * (n - 1)` is always even. -/
theorem even_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    simpa [Nat.mul_comm] using Nat.even_mul_succ_self k |>.two_dvd

/-- `Nat.choose n 2 = n * (n - 1) / 2`. -/
theorem choose_two_eq (n : ℕ) : n.choose 2 = n * (n - 1) / 2 := by
  exact Nat.choose_two_right n

/-- **Pair-Merging Length Bound (`moore56_pair_merge_length_bound`):**
If two states `s, t` of an `n`-state Moore machine can be merged by some word, then they can be
merged by a word of length at most `n * (n - 1) / 2`. -/
theorem moore56_pair_merge_length_bound [Fintype Q] (M : MooreMach Q α Ω)
    {s t : Q} (hmerge : ∃ w : List α, M.run s w = M.run t w) :
    ∃ w : List α, w.length ≤ Fintype.card Q * (Fintype.card Q - 1) / 2 ∧
      M.run s w = M.run t w := by
  classical
  have hex : ∃ L : ℕ, ∃ w : List α, w.length = L ∧ M.run s w = M.run t w := by
    obtain ⟨w, hw⟩ := hmerge
    exact ⟨w.length, w, rfl, hw⟩
  let L := Nat.find hex
  obtain ⟨w, hwlen, hwmerge⟩ := Nat.find_spec hex
  refine ⟨w, ?_, hwmerge⟩
  rw [hwlen]
  let pairs : Finset (Finset Q) := Finset.powersetCard 2 (Finset.univ : Finset Q)
  have hpairs_card : pairs.card = Fintype.card Q * (Fintype.card Q - 1) / 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, choose_two_eq]
  have hne_before : ∀ k : Fin L, M.run s (w.take k.val) ≠ M.run t (w.take k.val) := by
    intro k heq
    have hlt : k.val < L := k.isLt
    have hspec := Nat.find_min hex hlt
    exact hspec ⟨w.take k.val, by rw [List.length_take, hwlen]; omega, heq⟩
  let visit : Fin L → {P : Finset Q // P ∈ pairs} := fun k =>
    ⟨{M.run s (w.take k.val), M.run t (w.take k.val)}, by
      simp only [pairs, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (hne_before k)⟩⟩
  have hinj : Function.Injective visit := by
    have hcontra : ∀ i j : Fin L, visit i = visit j → i.val < j.val → False := by
      intro i j hij hlt
      have hset : ({M.run s (w.take i.val), M.run t (w.take i.val)} : Finset Q) =
          {M.run s (w.take j.val), M.run t (w.take j.val)} := congrArg Subtype.val hij
      let w' : List α := w.take i.val ++ w.drop j.val
      have hw'_len : w'.length < L := by
        simp only [w', List.length_append, List.length_take, List.length_drop, hwlen]
        omega
      have hw_split : w = w.take j.val ++ w.drop j.val := (List.take_append_drop j.val w).symm
      have hmerge_j : M.run (M.run s (w.take j.val)) (w.drop j.val) =
          M.run (M.run t (w.take j.val)) (w.drop j.val) := by
        rw [← MooreMach.run_append, ← MooreMach.run_append, ← hw_split]
        exact hwmerge
      have hsi_mem : M.run s (w.take i.val) ∈
          ({M.run s (w.take j.val), M.run t (w.take j.val)} : Finset Q) := by
        rw [← hset]
        simp
      have hti_mem : M.run t (w.take i.val) ∈
          ({M.run s (w.take j.val), M.run t (w.take j.val)} : Finset Q) := by
        rw [← hset]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsi_mem hti_mem
      have hw'_merge : M.run s w' = M.run t w' := by
        simp only [w', MooreMach.run_append]
        rcases hsi_mem with hs | hs <;> rcases hti_mem with ht | ht
        · rw [hs, ht]
        · rw [hs, ht]; exact hmerge_j
        · rw [hs, ht]; exact hmerge_j.symm
        · rw [hs, ht]
      exact Nat.find_min hex hw'_len ⟨w', rfl, hw'_merge⟩
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hcontra i j hij hlt
    · exact hcontra j i hij.symm hlt
  have hle : Fintype.card (Fin L) ≤ Fintype.card {P : Finset Q // P ∈ pairs} :=
    Fintype.card_le_of_injective visit hinj
  rw [Fintype.card_fin, Fintype.card_coe, hpairs_card] at hle
  exact hle

/-- Inductive image-shrinking helper for constructing a synchronizing word from pairwise merges. -/
theorem exists_sync_word_from_subset [Fintype Q] [DecidableEq Q] (M : MooreMach Q α Ω)
    (hPairs : PairsMergeable M) :
    ∀ (k : ℕ) (S : Finset Q), S.card ≤ k + 1 →
      ∃ w : List α, w.length ≤ k * (Fintype.card Q * (Fintype.card Q - 1) / 2) ∧
        (S.image (fun q => M.run q w)).card ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro S hS
    refine ⟨[], by simp, ?_⟩
    simpa using hS
  | succ k ih =>
    intro S hS
    by_cases hle1 : S.card ≤ 1
    · refine ⟨[], by simp, ?_⟩
      simpa using hle1
    · have hgt1 : 1 < S.card := by omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hgt1
      obtain ⟨u, hulen, humerge⟩ := moore56_pair_merge_length_bound M (hPairs q₁ q₂)
      let S' : Finset Q := S.image (fun q => M.run q u)
      have hS'_eq : S' = (S.erase q₂).image (fun q => M.run q u) := by
        ext x
        simp only [S', Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨q, hq, rfl⟩
          by_cases hqq2 : q = q₂
          · subst hqq2
            exact ⟨q₁, ⟨hne, hq₁⟩, humerge⟩
          · exact ⟨q, ⟨hqq2, hq⟩, rfl⟩
        · rintro ⟨q, ⟨_, hq⟩, rfl⟩
          exact ⟨q, hq, rfl⟩
      have hS'_card : S'.card ≤ k + 1 := by
        have h1 : S'.card ≤ (S.erase q₂).card := by
          rw [hS'_eq]
          exact Finset.card_image_le
        have h2 : (S.erase q₂).card = S.card - 1 := Finset.card_erase_of_mem hq₂
        omega
      obtain ⟨v, hvlen, hvcard⟩ := ih S' hS'_card
      refine ⟨u ++ v, ?_, ?_⟩
      · simp only [List.length_append, Nat.succ_mul]
        omega
      · have himg : S.image (fun q => M.run q (u ++ v)) = S'.image (fun q => M.run q v) := by
          ext x
          simp only [S', Finset.mem_image]
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨M.run q u, ⟨q, hq, rfl⟩, (MooreMach.run_append M q u v).symm⟩
          · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
            exact ⟨q, hq, MooreMach.run_append M q u v⟩
        rw [himg]
        exact hvcard

/-- **Cubic Synchronizing Word Upper Bound (`moore56_sync_word_cubic_bound`):**
Every finite Moore machine with `n` states in which every pair of states is mergeable admits a
synchronizing word of length at most `(n - 1) * n * (n - 1) / 2`. -/
theorem moore56_sync_word_cubic_bound [Fintype Q] (M : MooreMach Q α Ω)
    (hPairs : PairsMergeable M) :
    ∃ w : List α, IsSyncWord M w ∧
      w.length ≤ (Fintype.card Q - 1) * Fintype.card Q * (Fintype.card Q - 1) / 2 := by
  classical
  have hcard : (Finset.univ : Finset Q).card ≤ (Fintype.card Q - 1) + 1 := by
    rw [Finset.card_univ]
    omega
  obtain ⟨w, hwlen, hwcard⟩ := exists_sync_word_from_subset M hPairs (Fintype.card Q - 1)
    Finset.univ hcard
  refine ⟨w, ?_, ?_⟩
  · intro s t
    have hs : M.run s w ∈ (Finset.univ : Finset Q).image (fun q => M.run q w) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ s)
    have ht : M.run t w ∈ (Finset.univ : Finset Q).image (fun q => M.run q w) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ t)
    exact Finset.card_le_one.mp hwcard _ hs _ ht
  · have hdiv_eq :
        (Fintype.card Q - 1) * (Fintype.card Q * (Fintype.card Q - 1) / 2) =
          (Fintype.card Q - 1) * Fintype.card Q * (Fintype.card Q - 1) / 2 := by
      obtain ⟨m, hm⟩ := even_mul_pred (Fintype.card Q)
      rw [hm, Nat.mul_div_right _ (by omega), Nat.mul_assoc, hm]
      have hcomm : (Fintype.card Q - 1) * (2 * m) = 2 * ((Fintype.card Q - 1) * m) := by ring
      rw [hcomm, Nat.mul_div_right _ (by omega)]
    rwa [hdiv_eq] at hwlen

/-- **Pair-Graph Characterization of Synchronizability (`moore56_synchronizable_iff_pairs_mergeable`):**
A finite Moore machine is synchronizable iff every pair of states can be merged by some word. -/
theorem moore56_synchronizable_iff_pairs_mergeable [Fintype Q] (M : MooreMach Q α Ω) :
    IsSynchronizable M ↔ PairsMergeable M := by
  constructor
  · rintro ⟨w, hw⟩ s t
    exact ⟨w, hw s t⟩
  · intro hPairs
    obtain ⟨w, hw, _⟩ := moore56_sync_word_cubic_bound M hPairs
    exact ⟨w, hw⟩

/-- Initial diagonal of already-merged state pairs `{(q, q) | q ∈ Q}`. -/
def mergeInit [Fintype Q] [DecidableEq Q] : Finset (Q × Q) :=
  Finset.univ.filter (fun p => p.1 = p.2)

/-- One backward reachability step on the pair graph `Q × Q`. -/
def mergeStep [Fintype Q] [DecidableEq Q] [Fintype α]
    (M : MooreMach Q α Ω) (S : Finset (Q × Q)) : Finset (Q × Q) :=
  S ∪ Finset.univ.filter (fun p : Q × Q => ∃ a : α, (M.step p.1 a, M.step p.2 a) ∈ S)

/-- `k`-fold backward pair-graph reachability set. -/
def mergeIter [Fintype Q] [DecidableEq Q] [Fintype α]
    (M : MooreMach Q α Ω) (k : ℕ) : Finset (Q × Q) :=
  (mergeStep M)^[k] mergeInit

/-- `(s, t) ∈ mergeIter M k` iff `s` and `t` can be merged by a word of length `≤ k`. -/
theorem mem_mergeIter_iff [Fintype Q] [DecidableEq Q] [Fintype α]
    (M : MooreMach Q α Ω) (k : ℕ) :
    ∀ s t : Q, (s, t) ∈ mergeIter M k ↔ ∃ w : List α, w.length ≤ k ∧ M.run s w = M.run t w := by
  induction k with
  | zero =>
    intro s t
    simp only [mergeIter, Function.iterate_zero, id_eq, mergeInit, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨[], le_rfl, by simpa using h⟩
    · rintro ⟨w, hw, hrun⟩
      cases w with
      | nil => simpa using hrun
      | cons a w => simp at hw
  | succ k ih =>
    intro s t
    have hstep : mergeIter M (k + 1) = mergeStep M (mergeIter M k) := by
      simp [mergeIter, Function.iterate_succ_apply']
    rw [hstep, mergeStep, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases h with hk | ⟨_, a, ha⟩
      · obtain ⟨w, hlen, hrun⟩ := (ih s t).mp hk
        exact ⟨w, Nat.le_succ_of_le hlen, hrun⟩
      · obtain ⟨w, hlen, hrun⟩ := (ih (M.step s a) (M.step t a)).mp ha
        exact ⟨a :: w, by simp; omega, hrun⟩
    · rintro ⟨w, hlen, hrun⟩
      cases w with
      | nil =>
        left
        exact (ih s t).mpr ⟨[], Nat.zero_le k, hrun⟩
      | cons a w =>
        right
        simp only [List.length_cons] at hlen
        refine ⟨Finset.mem_univ _, a, (ih (M.step s a) (M.step t a)).mpr ⟨w, by omega, hrun⟩⟩

/-- Computable pair-graph decider for synchronizability of a finite Moore machine. -/
def decideSynchronizable [Fintype Q] [DecidableEq Q] [Fintype α]
    (M : MooreMach Q α Ω) : Bool :=
  decide (∀ p : Q × Q, p ∈ mergeIter M (Fintype.card Q * (Fintype.card Q - 1) / 2))

/-- Soundness and completeness of `decideSynchronizable`. -/
theorem decideSynchronizable_iff [Fintype Q] [DecidableEq Q] [Fintype α]
    (M : MooreMach Q α Ω) :
    decideSynchronizable M = true ↔ IsSynchronizable M := by
  unfold decideSynchronizable
  rw [decide_eq_true_eq, moore56_synchronizable_iff_pairs_mergeable]
  constructor
  · intro hall s t
    obtain ⟨w, _, hrun⟩ := (mem_mergeIter_iff M _ s t).mp (hall (s, t))
    exact ⟨w, hrun⟩
  · intro hPairs p
    obtain ⟨w, hlen, hrun⟩ := moore56_pair_merge_length_bound M (hPairs p.1 p.2)
    exact (mem_mergeIter_iff M _ p.1 p.2).mpr ⟨w, hlen, hrun⟩

end SynchronizingWords

end PNP.Moore56HomingAndSyncCore
