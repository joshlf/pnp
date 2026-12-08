/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GJ78ThreePartitionReductionCore
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jones–Landweber–Lien (1977) & Murata (1989): Free-Choice Petri Net Non-Liveness `NP`-Completeness

This module formalizes ordinary Petri nets, siphons and traps, Commoner's siphon-trap liveness
characterization for Free-Choice nets, the concrete 4-place non-Free-Choice deadlock-free non-live
guard witness, and the `NP`-completeness of Free-Choice Petri Net Non-Liveness via polynomial-time
siphon-trap verification and a linear-size reduction from `3-SAT`, following:

- N. D. Jones, L. H. Landweber, and Y. E. Lien, *"Complexity of some problems in Petri nets"*,
  *Theoretical Computer Science* **4**(3):277–299 (1977),
  `doi:10.1016/0304-3975(77)90014-7`.
- T. Murata, *"Petri nets: properties, analysis and applications"*,
  *Proceedings of the IEEE* **77**(4):541–580 (1989), `doi:10.1109/5.24143`.

## Main Results

1. **Ordinary Petri Nets, Firing Semantics, Liveness, Deadlock-Freedom & Free-Choice:**
   - `PetriNet P T` with `{0, 1}` presets and postsets (`pre, post : T → Finset P`), markings
     `Marking P := P → ℕ`, firing sequences `Firable`, reachability `Reachable`, `IsLive`,
     `IsDeadlockFree`, and `IsFreeChoice` (proved equivalent to the Garey–Johnson `[MS3]` /
     `NonLivenessOfFreeChoicePetriNetsWanted` single-input-or-disjoint characterization).
2. **Siphons, Traps, Maximal Trap & General Deadlock-Freedom (`Murata '89`):**
   - `IsSiphon`, `IsTrap`, `siphon_empty_invariant`, `trap_marked_invariant`.
   - Exact one-by-one peeling construction of the unique maximal trap `maxTrap N S ⊆ S` together
     with a strictly ordered drainage sequence for `S \ maxTrap N S`.
   - `commoner_implies_deadlock_free`: for **arbitrary** ordinary Petri nets (without Free-Choice),
     if every transition has a nonempty preset and every nonempty siphon contains an initially
     marked trap, then the net is deadlock-free.
3. **Commoner's Siphon-Trap Liveness Theorem for Free-Choice Nets (`commoner_theorem_free_choice`):**
   - For every Free-Choice Petri net `(N, M₀)`, `(N, M₀)` is live if and only if every effective
     siphon `S` (i.e. `(N.postset S).Nonempty`) contains an initially marked trap `Q ⊆ S`
     (equivalently `IsMarked M₀ (N.maxTrap S)`).
   - Sufficiency uses maximal dead-transition stabilization and monotone token accumulation on
     places whose postsets are dead; necessity uses Free-Choice allocation and strict decrease of
     the exponential drainage potential `∑_{i < k} 2^i · M(p_i)`.
4. **Non-Free-Choice Counterexample Guard (`nonFC_four_place_deadlock_free_non_live_witness`):**
   - Without Free-Choice, Commoner's siphon-trap condition still guarantees deadlock-freedom but
     fails to guarantee liveness: the concrete 4-place, 5-transition non-Free-Choice net
     `guardNet4` with `M₀ = ![1, 1, 0, 0]` satisfies Commoner's condition (its unique nonempty
     siphon is `Finset.univ`, which is an initially marked trap), is deadlock-free, can fire its
     synchronization transition `t₄` after `[t₀, t₁]`, yet becomes permanently non-live after
     `[t₀, t₁, t₄]` reaches `![1, 0, 0, 0]`.
5. **`NP`-Completeness of Free-Choice Petri Net Non-Liveness (`JLL '77`, `[MS3]`):**
   - **`NP` membership (`fcNonLive_verifier_iff`):** explicit polynomial-time Boolean verifier
     `verifyNonLiveSiphon` checking `(N.postset S).Nonempty ∧ IsSiphon N S ∧ ¬ IsMarked M₀ (maxTrap N S)`.
   - **`NP`-hardness (`jll77_3sat_to_fcNonLive_iff`):** linear-size reduction from
     `PNP.GJ78StrongNP.Formula3SAT` producing a Free-Choice net with `v + 3c` places and
     `2v + c` transitions such that `Satisfiable3SAT φ ↔ ¬ (jllNet φ).IsLive (jllM0 φ)`.
-/

set_option autoImplicit false

namespace PNP.JLL77FreeChoicePetriNonLivenessCore

open PNP.GJ78StrongNP

/-! ## Section 1: Ordinary Petri Nets, Firing Semantics, Liveness, and Free-Choice -/

/-- An ordinary (`{0, 1}`-weighted) Petri net over finite place set `P` and transition set `T`. -/
structure PetriNet (P T : Type*) [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T] where
  -- Input places (`pre t`) consumed by firing transition `t`.
  pre : T → Finset P
  -- Output places (`post t`) produced by firing transition `t`.
  post : T → Finset P

/-- A marking assigns a nonnegative token count to every place. -/
abbrev Marking (P : Type*) := P → ℕ

namespace PetriNet

variable {P T : Type*} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]

/-- Transition `t` is enabled at marking `M` iff every input place `p ∈ N.pre t` holds at least
one token. -/
def Enabled (N : PetriNet P T) (t : T) (M : Marking P) : Prop :=
  ∀ p ∈ N.pre t, 1 ≤ M p

instance instDecidableEnabled (N : PetriNet P T) (t : T) (M : Marking P) :
    Decidable (N.Enabled t M) :=
  inferInstanceAs (Decidable (∀ p ∈ N.pre t, 1 ≤ M p))

/-- Firing transition `t` at marking `M`: removes `1` token from each `p ∈ N.pre t` and adds `1`
token to each `p ∈ N.post t`. -/
def fire (N : PetriNet P T) (t : T) (M : Marking P) : Marking P :=
  fun p => M p - (if p ∈ N.pre t then 1 else 0) + (if p ∈ N.post t then 1 else 0)

/-- Multi-step firing relation: `N.Firable M σ M'` holds iff firing sequence `σ` is enabled
step-by-step from `M` and produces `M'`. -/
inductive Firable (N : PetriNet P T) : Marking P → List T → Marking P → Prop
  | nil (M : Marking P) : Firable N M [] M
  | cons {M M' : Marking P} {t : T} {σ : List T}
      (hen : N.Enabled t M) (hrest : Firable N (N.fire t M) σ M') :
      Firable N M (t :: σ) M'

/-- Marking `M'` is reachable from `M` iff some firing sequence leads from `M` to `M'`. -/
def Reachable (N : PetriNet P T) (M M' : Marking P) : Prop :=
  ∃ σ : List T, N.Firable M σ M'

/-- Reflexivity of `Reachable`. -/
theorem reachable_refl (N : PetriNet P T) (M : Marking P) : N.Reachable M M :=
  ⟨[], Firable.nil M⟩

/-- Single firing step implies `Reachable`. -/
theorem reachable_step {N : PetriNet P T} {M : Marking P} {t : T} (hen : N.Enabled t M) :
    N.Reachable M (N.fire t M) :=
  ⟨[t], Firable.cons hen (Firable.nil _)⟩

/-- Concatenation of firable sequences. -/
theorem firable_append {N : PetriNet P T} {M₁ M₂ M₃ : Marking P} {σ₁ σ₂ : List T}
    (h₁ : N.Firable M₁ σ₁ M₂) (h₂ : N.Firable M₂ σ₂ M₃) :
    N.Firable M₁ (σ₁ ++ σ₂) M₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hen _ ih => exact Firable.cons hen (ih h₂)

/-- Transitivity of `Reachable`. -/
theorem reachable_trans {N : PetriNet P T} {M₁ M₂ M₃ : Marking P}
    (h₁ : N.Reachable M₁ M₂) (h₂ : N.Reachable M₂ M₃) :
    N.Reachable M₁ M₃ := by
  rcases h₁ with ⟨σ₁, h₁⟩
  rcases h₂ with ⟨σ₂, h₂⟩
  exact ⟨σ₁ ++ σ₂, firable_append h₁ h₂⟩

/-- Liveness (Murata 1989, §IV): from every reachable marking `M`, every transition `t` can still
be enabled after some further firing sequence. -/
def IsLive (N : PetriNet P T) (M₀ : Marking P) : Prop :=
  ∀ M, N.Reachable M₀ M → ∀ t : T, ∃ M', N.Reachable M M' ∧ N.Enabled t M'

/-- Deadlock-freedom: every reachable marking enables at least one transition. -/
def IsDeadlockFree (N : PetriNet P T) (M₀ : Marking P) : Prop :=
  ∀ M, N.Reachable M₀ M → ∃ t : T, N.Enabled t M

/-- Every live net with at least one transition is deadlock-free. -/
theorem isDeadlockFree_of_isLive {N : PetriNet P T} {M₀ : Marking P}
    [Nonempty T] (hlive : N.IsLive M₀) : N.IsDeadlockFree M₀ := by
  intro M hreach
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨M', hMM', hen⟩ := hlive M hreach t₀
  rcases hMM' with ⟨σ, hσ⟩
  cases hσ with
  | nil => exact ⟨t₀, hen⟩
  | cons hen₁ _ => exact ⟨_, hen₁⟩

/-- Free-Choice condition (Jones–Landweber–Lien 1977; Murata 1989): whenever two distinct
transitions share an input place `p`, `p` is the sole input place of both transitions. -/
def IsFreeChoice (N : PetriNet P T) : Prop :=
  ∀ t₁ t₂ : T, ∀ p : P, p ∈ N.pre t₁ → p ∈ N.pre t₂ → t₁ ≠ t₂ →
    N.pre t₁ = {p} ∧ N.pre t₂ = {p}

instance instDecidableIsFreeChoice (N : PetriNet P T) : Decidable N.IsFreeChoice :=
  inferInstanceAs (Decidable (∀ t₁ t₂ : T, ∀ p : P,
    p ∈ N.pre t₁ → p ∈ N.pre t₂ → t₁ ≠ t₂ → N.pre t₁ = {p} ∧ N.pre t₂ = {p}))

/-- Equivalence between `IsFreeChoice` and the Garey–Johnson `[MS3]` / `NonLivenessOfFreeChoicePetriNetsWanted`
formulation: for every transition `t`, either `|pre t| = 1` or `pre t` is disjoint from `pre t'`
for every `t' ≠ t` (under nonempty presets). -/
theorem isFreeChoice_iff_card_one_or_disjoint (N : PetriNet P T) :
    N.IsFreeChoice ↔
      ∀ t : T, (N.pre t).card = 1 ∨ ∀ t' : T, t' ≠ t → Disjoint (N.pre t) (N.pre t') := by
  constructor
  · intro hfc t
    by_cases hcard : (N.pre t).card = 1
    · exact Or.inl hcard
    · right
      intro t' ht'
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (hfc t t' p hp₁ hp₂ ht'.symm).1
      rw [h1] at hcard
      simp at hcard
  · intro h t₁ t₂ p hp₁ hp₂ hne12
    constructor
    · rcases h t₁ with hcard | hdisj
      · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
        rw [hq] at hp₁ ⊢
        have := Finset.mem_singleton.mp hp₁
        subst this; rfl
      · exact False.elim ((Finset.disjoint_left.mp (hdisj t₂ hne12.symm)) hp₁ hp₂)
    · rcases h t₂ with hcard | hdisj
      · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
        rw [hq] at hp₂ ⊢
        have := Finset.mem_singleton.mp hp₂
        subst this; rfl
      · exact False.elim ((Finset.disjoint_left.mp (hdisj t₁ hne12)) hp₂ hp₁)

/-! ## Section 2: Siphons, Traps, Maximal Trap Peeling, and Deadlock-Freedom -/

/-- Preset of a place set `S`: transitions outputting to at least one place in `S`. -/
def preset (N : PetriNet P T) (S : Finset P) : Finset T :=
  Finset.univ.filter fun t => (N.post t ∩ S).Nonempty

/-- Postset of a place set `S`: transitions taking input from at least one place in `S`. -/
def postset (N : PetriNet P T) (S : Finset P) : Finset T :=
  Finset.univ.filter fun t => (N.pre t ∩ S).Nonempty

/-- Membership characterization of `preset`. -/
theorem mem_preset_iff (N : PetriNet P T) (S : Finset P) (t : T) :
    t ∈ N.preset S ↔ ∃ p ∈ S, p ∈ N.post t := by
  simp only [preset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]
  constructor
  · rintro ⟨p, h1, h2⟩; exact ⟨p, h2, h1⟩
  · rintro ⟨p, h1, h2⟩; exact ⟨p, h2, h1⟩

/-- Membership characterization of `postset`. -/
theorem mem_postset_iff (N : PetriNet P T) (S : Finset P) (t : T) :
    t ∈ N.postset S ↔ ∃ p ∈ S, p ∈ N.pre t := by
  simp only [postset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]
  constructor
  · rintro ⟨p, h1, h2⟩; exact ⟨p, h2, h1⟩
  · rintro ⟨p, h1, h2⟩; exact ⟨p, h2, h1⟩

/-- A place set `S` is a **siphon** (Murata 1989) iff `preset S ⊆ postset S`: every transition
adding a token to `S` also consumes a token from `S`. -/
def IsSiphon (N : PetriNet P T) (S : Finset P) : Prop :=
  N.preset S ⊆ N.postset S

instance instDecidableIsSiphon (N : PetriNet P T) (S : Finset P) : Decidable (N.IsSiphon S) :=
  inferInstanceAs (Decidable (N.preset S ⊆ N.postset S))

/-- A place set `Q` is a **trap** (Murata 1989) iff `postset Q ⊆ preset Q`: every transition
removing a token from `Q` also returns a token to `Q`. -/
def IsTrap (N : PetriNet P T) (Q : Finset P) : Prop :=
  N.postset Q ⊆ N.preset Q

instance instDecidableIsTrap (N : PetriNet P T) (Q : Finset P) : Decidable (N.IsTrap Q) :=
  inferInstanceAs (Decidable (N.postset Q ⊆ N.preset Q))

/-- A place set `S` is **marked** at `M` iff at least one place in `S` holds a token. -/
def IsMarked (M : Marking P) (S : Finset P) : Prop :=
  ∃ p ∈ S, 0 < M p

instance instDecidableIsMarked (M : Marking P) (S : Finset P) : Decidable (IsMarked M S) :=
  inferInstanceAs (Decidable (∃ p ∈ S, 0 < M p))

/-- **Siphon Empty-Invariance (`siphon_empty_invariant`):**
Once a siphon `S` is completely empty, it stays empty at every reachable marking, and no
transition in `postset S` can ever be enabled again. -/
theorem siphon_empty_invariant {N : PetriNet P T} {S : Finset P} (hsiph : N.IsSiphon S)
    {M M' : Marking P} (hempty : ∀ p ∈ S, M p = 0) (hreach : N.Reachable M M') :
    (∀ p ∈ S, M' p = 0) ∧ (∀ t ∈ N.postset S, ¬ N.Enabled t M') := by
  have hstep : ∀ {M₁ M₂ : Marking P} {σ : List T}, N.Firable M₁ σ M₂ →
      (∀ p ∈ S, M₁ p = 0) → ∀ p ∈ S, M₂ p = 0 := by
    intro M₁ M₂ σ hfir
    induction hfir with
    | nil _ => intro h; exact h
    | @cons M₁ M₂ t σ hen _ ih =>
      intro h₁
      refine ih fun p hp => ?_
      have ht_not_post : t ∉ N.postset S := by
        intro ht
        obtain ⟨q, hqS, hqpre⟩ := (N.mem_postset_iff S t).mp ht
        have hpos := hen q hqpre
        have hz := h₁ q hqS
        omega
      have ht_not_pre : t ∉ N.preset S := fun ht => ht_not_post (hsiph ht)
      have hp_not_post : p ∉ N.post t := fun h => ht_not_pre ((N.mem_preset_iff S t).mpr ⟨p, hp, h⟩)
      have hp_not_pre : p ∉ N.pre t := fun h => ht_not_post ((N.mem_postset_iff S t).mpr ⟨p, hp, h⟩)
      simp [fire, hp_not_pre, hp_not_post, h₁ p hp]
  rcases hreach with ⟨σ, hσ⟩
  have hempty' := hstep hσ hempty
  refine ⟨hempty', fun t ht hen => ?_⟩
  obtain ⟨q, hqS, hqpre⟩ := (N.mem_postset_iff S t).mp ht
  have := hen q hqpre
  have := hempty' q hqS
  omega

/-- **Trap Marked-Invariance (`trap_marked_invariant`):**
Once a trap `Q` holds at least one token, it remains marked at every reachable marking. -/
theorem trap_marked_invariant {N : PetriNet P T} {Q : Finset P} (htrap : N.IsTrap Q)
    {M M' : Marking P} (hmark : IsMarked M Q) (hreach : N.Reachable M M') :
    IsMarked M' Q := by
  rcases hreach with ⟨σ, hσ⟩
  induction hσ with
  | nil _ => exact hmark
  | @cons M₁ M₂ t σ hen _ ih =>
    refine ih ?_
    by_cases ht : t ∈ N.postset Q
    · obtain ⟨q, hqQ, hqpost⟩ := (N.mem_preset_iff Q t).mp (htrap ht)
      refine ⟨q, hqQ, ?_⟩
      simp [fire, hqpost]
    · obtain ⟨q, hqQ, hqpos⟩ := hmark
      have hq_not_pre : q ∉ N.pre t := fun h => ht ((N.mem_postset_iff Q t).mpr ⟨q, hqQ, h⟩)
      refine ⟨q, hqQ, ?_⟩
      simp [fire, hq_not_pre]
      omega

/-- Commoner's siphon-trap condition for all nonempty siphons (Murata 1989). -/
def SatisfiesCommoner (N : PetriNet P T) (M₀ : Marking P) : Prop :=
  ∀ S : Finset P, S.Nonempty → N.IsSiphon S → ∃ Q ⊆ S, N.IsTrap Q ∧ IsMarked M₀ Q

/-- Effective Commoner condition: every siphon with at least one outgoing transition contains an
initially marked trap. -/
def SatisfiesCommonerEffective (N : PetriNet P T) (M₀ : Marking P) : Prop :=
  ∀ S : Finset P, (N.postset S).Nonempty → N.IsSiphon S → ∃ Q ⊆ S, N.IsTrap Q ∧ IsMarked M₀ Q

/-- `SatisfiesCommoner` implies `SatisfiesCommonerEffective`. -/
theorem satisfiesCommonerEffective_of_satisfiesCommoner {N : PetriNet P T} {M₀ : Marking P}
    (h : N.SatisfiesCommoner M₀) : N.SatisfiesCommonerEffective M₀ := by
  intro S hpost hsiph
  obtain ⟨t, ht⟩ := hpost
  obtain ⟨p, hpS, _⟩ := (N.mem_postset_iff S t).mp ht
  exact h S ⟨p, hpS⟩ hsiph

/-- **General Deadlock-Freedom from Commoner's Condition (Murata 1989):**
Without assuming Free-Choice, if every transition has a nonempty preset and every effective siphon
contains an initially marked trap, then `(N, M₀)` is deadlock-free. -/
theorem commoner_implies_deadlock_free {N : PetriNet P T} {M₀ : Marking P}
    [Nonempty T] (hcomm : N.SatisfiesCommonerEffective M₀) : N.IsDeadlockFree M₀ := by
  intro M hreach
  by_contra hdead
  push Not at hdead
  let S : Finset P := Finset.univ.filter fun p => M p = 0
  have hall_post : ∀ t : T, t ∈ N.postset S := by
    intro t
    have hnot : ¬ N.Enabled t M := hdead t
    unfold Enabled at hnot
    push Not at hnot
    rcases hnot with ⟨p, hppre, hlt⟩
    refine (N.mem_postset_iff S t).mpr ⟨p, ?_, hppre⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hsiph : N.IsSiphon S := fun t _ => hall_post t
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hpost : (N.postset S).Nonempty := ⟨t₀, hall_post t₀⟩
  obtain ⟨Q, hQS, htrap, hmark⟩ := hcomm S hpost hsiph
  obtain ⟨q, hqQ, hqpos⟩ := trap_marked_invariant htrap hmark hreach
  have hqS : q ∈ S := hQS hqQ
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hqS
  omega

/-- A place `p ∈ S` is a **leak place** of `S` if some outgoing transition `t` of `p` outputs
nothing back into `S`. -/
def IsLeak (N : PetriNet P T) (S : Finset P) (p : P) : Prop :=
  ∃ t : T, p ∈ N.pre t ∧ Disjoint (N.post t) S

instance instDecidableIsLeak (N : PetriNet P T) (S : Finset P) (p : P) :
    Decidable (N.IsLeak S p) :=
  inferInstanceAs (Decidable (∃ t : T, p ∈ N.pre t ∧ Disjoint (N.post t) S))

/-- `S` is a trap iff `S` contains no leak place. -/
theorem isTrap_iff_no_leak (N : PetriNet P T) (S : Finset P) :
    N.IsTrap S ↔ ∀ p ∈ S, ¬ N.IsLeak S p := by
  constructor
  · intro htrap p hp ⟨t, hpre, hdisj⟩
    have ht : t ∈ N.postset S := (N.mem_postset_iff S t).mpr ⟨p, hp, hpre⟩
    obtain ⟨q, hqS, hqpost⟩ := (N.mem_preset_iff S t).mp (htrap ht)
    exact (Finset.disjoint_left.mp hdisj) hqpost hqS
  · intro hnoleak t ht
    obtain ⟨p, hpS, hppre⟩ := (N.mem_postset_iff S t).mp ht
    have hnot : ¬ N.IsLeak S p := hnoleak p hpS
    unfold IsLeak at hnot
    push Not at hnot
    have hnd := hnot t hppre
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨q, hqpost, hqS⟩
    exact (N.mem_preset_iff S t).mpr ⟨q, hqS, hqpost⟩

/-- One-by-one trap-peeling step on a place subset `S` using a fixed linear enumeration of `P`:
removes the first leak place (if any) and returns `(peeled_list_rev, remaining_trap)`.
We use fuel `k` so termination is purely structural and computable. -/
def peelTrap (N : PetriNet P T) (enum : List P) : ℕ → Finset P → List P × Finset P
  | 0, cur => ([], cur)
  | k + 1, cur =>
    match enum.find? (fun p => decide (p ∈ cur ∧ N.IsLeak cur p)) with
    | none => ([], cur)
    | some p =>
      let res := peelTrap N enum k (cur.erase p)
      (p :: res.1, res.2)

/-- The canonical maximal trap inside `S` obtained by peeling all leak places. -/
noncomputable def maxTrap (N : PetriNet P T) (S : Finset P) : Finset P :=
  (peelTrap N (Finset.univ.toList) S.card S).2

/-- The ordered list of peeled places `S \ maxTrap N S`, where earlier elements escape before
later ones. -/
noncomputable def peeledOrder (N : PetriNet P T) (S : Finset P) : List P :=
  (peelTrap N (Finset.univ.toList) S.card S).1

/-- Inductive specification of `peelTrap`: returns `(peeled, Q)` such that `Q ⊆ cur`,
`peeled` is nodup and disjoint from `Q`, `cur = Q ∪ peeled.toFinset`, every trap `Q' ⊆ cur`
satisfies `Q' ⊆ Q`, when `cur.card ≤ fuel` `Q` is a trap, and every `p = peeled[i]` has an escape
transition disjoint from `Q ∪ {peeled[j] | j ≥ i}`. -/
theorem peelTrap_spec (N : PetriNet P T) (enum : List P) (henum : ∀ p : P, p ∈ enum) :
    ∀ (fuel : ℕ) (cur : Finset P),
      let res := peelTrap N enum fuel cur
      res.2 ⊆ cur ∧
      res.1.Nodup ∧
      (∀ p ∈ res.1, p ∉ res.2) ∧
      (∀ p, p ∈ cur ↔ p ∈ res.2 ∨ p ∈ res.1) ∧
      (∀ Q' ⊆ cur, N.IsTrap Q' → Q' ⊆ res.2) ∧
      (cur.card ≤ fuel → N.IsTrap res.2) ∧
      (∀ (i : Fin res.1.length),
        ∃ t : T, res.1[i.val] ∈ N.pre t ∧
          (∀ q ∈ res.2, q ∉ N.post t) ∧
          (∀ (j : Fin res.1.length), i.val ≤ j.val → res.1[j.val] ∉ N.post t)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur
    dsimp only [peelTrap]
    refine ⟨Finset.Subset.refl _, List.nodup_nil, by simp, by simp, fun Q' hQ' _ => hQ', ?_, ?_⟩
    · intro hcard
      have hemp : cur = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hemp
      intro t ht
      obtain ⟨p, hp, _⟩ := (N.mem_postset_iff ∅ t).mp ht
      simp at hp
    · intro i; exact absurd i.isLt (by simp)
  | succ k ih =>
    intro cur
    suffices ∀ res : List P × Finset P, res = peelTrap N enum (k + 1) cur →
        res.2 ⊆ cur ∧
        res.1.Nodup ∧
        (∀ p ∈ res.1, p ∉ res.2) ∧
        (∀ p, p ∈ cur ↔ p ∈ res.2 ∨ p ∈ res.1) ∧
        (∀ Q' ⊆ cur, N.IsTrap Q' → Q' ⊆ res.2) ∧
        (cur.card ≤ k + 1 → N.IsTrap res.2) ∧
        (∀ (i : Fin res.1.length),
          ∃ t : T, res.1[i.val] ∈ N.pre t ∧
            (∀ q ∈ res.2, q ∉ N.post t) ∧
            (∀ (j : Fin res.1.length), i.val ≤ j.val → res.1[j.val] ∉ N.post t)) from
      this _ rfl
    intro res hres
    simp only [peelTrap] at hres
    cases hfind : enum.find? (fun p => decide (p ∈ cur ∧ N.IsLeak cur p)) with
    | none =>
      rw [hfind] at hres; dsimp only at hres; subst hres
      refine ⟨Finset.Subset.refl _, List.nodup_nil, by simp, by simp, fun Q' hQ' _ => hQ', ?_, ?_⟩
      · intro _
        rw [isTrap_iff_no_leak]
        intro p hp hleak
        have hnone := List.find?_eq_none.mp hfind p (henum p)
        simp [hp, hleak] at hnone
      · intro i; exact absurd i.isLt (by simp)
    | some p =>
      rw [hfind] at hres; dsimp only at hres; subst hres
      have hprop := List.find?_some hfind
      simp only [decide_eq_true_eq] at hprop
      rcases hprop with ⟨hpcur, hpleak⟩
      have hcard_lt : (cur.erase p).card < cur.card := Finset.card_erase_lt_of_mem hpcur
      obtain ⟨hsub, hnd, hdisj, hpart, hmax, htrap, hesc⟩ := ih (cur.erase p)
      set prev := peelTrap N enum k (cur.erase p)
      have hp_not_res2 : p ∉ prev.2 := fun h => (Finset.notMem_erase p cur) (hsub h)
      have hp_not_res1 : p ∉ prev.1 := fun h =>
        (Finset.notMem_erase p cur) ((hpart p).mpr (Or.inr h))
      refine ⟨Finset.Subset.trans hsub (Finset.erase_subset p cur),
        List.nodup_cons.mpr ⟨hp_not_res1, hnd⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp_not_res2
        · exact hdisj q hq'
      · intro q
        by_cases hqp : q = p
        · subst hqp; simp [hpcur]
        · have hmem_er : q ∈ cur.erase p ↔ q ∈ cur := by simp [Finset.mem_erase, hqp]
          rw [← hmem_er, hpart q]
          simp [hqp]
      · intro Q' hQ' hQ'trap
        have hp_not_Q' : p ∉ Q' := by
          intro hpQ'
          rcases hpleak with ⟨t, hpre, hdisj_cur⟩
          have ht : t ∈ N.postset Q' := (N.mem_postset_iff Q' t).mpr ⟨p, hpQ', hpre⟩
          obtain ⟨q, hqQ', hqpost⟩ := (N.mem_preset_iff Q' t).mp (hQ'trap ht)
          exact (Finset.disjoint_left.mp hdisj_cur) hqpost (hQ' hqQ')
        exact hmax Q' (Finset.subset_erase.mpr ⟨hQ', hp_not_Q'⟩) hQ'trap
      · intro hcard
        exact htrap (by omega)
      · rintro ⟨i, hi_lt⟩
        cases i with
        | zero =>
          rcases hpleak with ⟨t, hpre, hdisj_cur⟩
          refine ⟨t, hpre, ?_, ?_⟩
          · intro q hq
            exact Finset.disjoint_right.mp hdisj_cur (Finset.erase_subset p cur (hsub hq))
          · rintro ⟨j, hj_lt⟩ _
            have hjmem : (p :: prev.1)[j]'hj_lt ∈ p :: prev.1 := List.getElem_mem hj_lt
            have hjcur : (p :: prev.1)[j]'hj_lt ∈ cur := by
              rcases List.mem_cons.mp hjmem with h | h
              · rwa [h]
              · exact Finset.erase_subset p cur ((hpart _).mpr (Or.inr h))
            exact Finset.disjoint_right.mp hdisj_cur hjcur
        | succ i' =>
          have hi' : i' < prev.1.length := by
            simp only [List.length_cons] at hi_lt; omega
          obtain ⟨t, hpre, hnot2, hnot1⟩ := hesc ⟨i', hi'⟩
          refine ⟨t, hpre, hnot2, ?_⟩
          rintro ⟨j, hj_lt⟩ hj
          cases j with
          | zero => simp at hj
          | succ j' =>
            have hj' : j' < prev.1.length := by
              simp only [List.length_cons] at hj_lt; omega
            have hle : i' ≤ j' := Nat.le_of_succ_le_succ hj
            exact hnot1 ⟨j', hj'⟩ hle

/-- `maxTrap N S` is a trap contained in `S`. -/
theorem maxTrap_subset_and_isTrap (N : PetriNet P T) (S : Finset P) :
    N.maxTrap S ⊆ S ∧ N.IsTrap (N.maxTrap S) := by
  have h := peelTrap_spec N Finset.univ.toList (fun p => Finset.mem_toList.mpr (Finset.mem_univ p))
    S.card S
  exact ⟨h.1, h.2.2.2.2.2.1 (le_refl _)⟩

/-- Every trap `Q ⊆ S` is contained in `maxTrap N S`. -/
theorem subset_maxTrap_of_isTrap {N : PetriNet P T} {S Q : Finset P}
    (hQS : Q ⊆ S) (htrap : N.IsTrap Q) : Q ⊆ N.maxTrap S := by
  have h := peelTrap_spec N Finset.univ.toList (fun p => Finset.mem_toList.mpr (Finset.mem_univ p))
    S.card S
  exact h.2.2.2.2.1 Q hQS htrap

/-- `S` contains an initially marked trap iff `maxTrap N S` is initially marked. -/
theorem exists_marked_trap_iff_maxTrap_marked (N : PetriNet P T) (M₀ : Marking P) (S : Finset P) :
    (∃ Q ⊆ S, N.IsTrap Q ∧ IsMarked M₀ Q) ↔ IsMarked M₀ (N.maxTrap S) := by
  constructor
  · rintro ⟨Q, hQS, htrap, p, hpQ, hpos⟩
    exact ⟨p, subset_maxTrap_of_isTrap hQS htrap hpQ, hpos⟩
  · intro hmark
    obtain ⟨hsub, htrap⟩ := maxTrap_subset_and_isTrap N S
    exact ⟨N.maxTrap S, hsub, htrap, hmark⟩

/-! ## Section 3: Commoner's Siphon-Trap Liveness Theorem for Free-Choice Nets -/

/-- Set of transitions that are permanently dead from marking `M`. -/
noncomputable def deadTransitions (N : PetriNet P T) (M : Marking P) : Finset T := by
  classical
  exact Finset.univ.filter fun t => ∀ M', N.Reachable M M' → ¬ N.Enabled t M'

/-- Dead transitions can only grow along reachability. -/
theorem deadTransitions_mono {N : PetriNet P T} {M₁ M₂ : Marking P}
    (hreach : N.Reachable M₁ M₂) :
    N.deadTransitions M₁ ⊆ N.deadTransitions M₂ := by
  classical
  intro t ht
  simp only [deadTransitions, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  intro M' hM'
  exact ht M' (reachable_trans hreach hM')

/-- From any reachable marking `M₁`, there exists a reachable marking `M₂` whose dead-transition
set is maximal (every transition outside `deadTransitions M₂` is live at `M₂`). -/
theorem exists_max_deadTransitions (N : PetriNet P T) (M₁ : Marking P) :
    ∃ M₂ : Marking P, N.Reachable M₁ M₂ ∧
      ∀ M', N.Reachable M₂ M' → N.deadTransitions M' = N.deadTransitions M₂ := by
  classical
  have haux : ∀ k : ℕ, ∀ M : Marking P,
      Fintype.card T - (N.deadTransitions M).card ≤ k →
      ∃ M₂, N.Reachable M M₂ ∧
        ∀ M', N.Reachable M₂ M' → N.deadTransitions M' = N.deadTransitions M₂ := by
    intro k
    induction k with
    | zero =>
      intro M hk
      refine ⟨M, reachable_refl N M, fun M' hM' => ?_⟩
      have hsub := deadTransitions_mono hM'
      have hle : (N.deadTransitions M').card ≤ Fintype.card T := Finset.card_le_univ _
      have hge : Fintype.card T ≤ (N.deadTransitions M).card := by omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    | succ k ih =>
      intro M hk
      by_cases hmax : ∀ M', N.Reachable M M' → N.deadTransitions M' = N.deadTransitions M
      · exact ⟨M, reachable_refl N M, hmax⟩
      · push Not at hmax
        obtain ⟨M', hMM', hne⟩ := hmax
        have hsub := deadTransitions_mono hMM'
        have hssub : N.deadTransitions M ⊂ N.deadTransitions M' :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
        have hcard_lt : (N.deadTransitions M).card < (N.deadTransitions M').card :=
          Finset.card_lt_card hssub
        obtain ⟨M₂, hM'M₂, hM₂max⟩ := ih M' (by omega)
        exact ⟨M₂, reachable_trans hMM' hM'M₂, hM₂max⟩
  exact haux (Fintype.card T) M₁ (Nat.sub_le _ _)

/-- **Free-Choice Dead-Postset Lemma:**
At a maximal-dead marking `M₂` of a Free-Choice net, if `t` is dead at `M₂` and `p ∈ N.pre t`,
then **every** transition taking input from `p` is also dead at `M₂`. -/
theorem fc_postset_dead_of_dead_pre {N : PetriNet P T} (hfc : N.IsFreeChoice)
    {M₂ : Marking P}
    {t : T} (ht : t ∈ N.deadTransitions M₂) {p : P} (hp : p ∈ N.pre t) :
    N.postset {p} ⊆ N.deadTransitions M₂ := by
  classical
  intro t' ht'
  obtain ⟨q, hq, hqpre⟩ := (N.mem_postset_iff {p} t').mp ht'
  have hqp : q = p := Finset.mem_singleton.mp hq
  rcases hqp with rfl
  by_cases hteq : t' = t
  · rwa [hteq]
  · by_contra hlive
    have ht_dead : ∀ M', N.Reachable M₂ M' → ¬ N.Enabled t M' := by
      simpa [deadTransitions] using ht
    have hnot_dead : ¬ (∀ M', N.Reachable M₂ M' → ¬ N.Enabled t' M') := by
      simpa [deadTransitions] using hlive
    push Not at hnot_dead
    obtain ⟨M', hM', hen'⟩ := hnot_dead
    have hpre_eq : N.pre t = {q} := (hfc t t' q hp hqpre (Ne.symm hteq)).1
    have hen_t : N.Enabled t M' := by
      intro r hr
      rw [hpre_eq, Finset.mem_singleton] at hr
      subst hr
      exact hen' r hqpre
    exact ht_dead M' hM' hen_t

/-- **Commoner Sufficiency for Free-Choice Nets (`commoner_implies_isLive_fc`):**
In any Free-Choice Petri net, if every effective siphon contains an initially marked trap, then
`(N, M₀)` is live. -/
theorem commoner_implies_isLive_fc {N : PetriNet P T} {M₀ : Marking P}
    (hfc : N.IsFreeChoice) (hcomm : N.SatisfiesCommonerEffective M₀) :
    N.IsLive M₀ := by
  classical
  by_contra hnotlive
  unfold IsLive at hnotlive
  push Not at hnotlive
  obtain ⟨M₁, hM₀M₁, tStar, htStar_dead⟩ := hnotlive
  obtain ⟨M₂, hM₁M₂, hmax⟩ := exists_max_deadTransitions N M₁
  have hM₀M₂ : N.Reachable M₀ M₂ := reachable_trans hM₀M₁ hM₁M₂
  let D : Finset T := N.deadTransitions M₂
  have htStar_D : tStar ∈ D := by
    have h1 : tStar ∈ N.deadTransitions M₁ := by
      simp only [deadTransitions, Finset.mem_filter, Finset.mem_univ, true_and]
      exact htStar_dead
    exact deadTransitions_mono hM₁M₂ h1
  -- Set of all places whose entire postset lies in `D`
  let DeadOut : Finset P := Finset.univ.filter fun p => N.postset {p} ⊆ D
  -- No transition fired from `M₂` can ever decrease a token count in `DeadOut`
  have hmono_deadOut : ∀ {M M' : Marking P}, N.Reachable M₂ M → N.Reachable M M' →
      ∀ p ∈ DeadOut, M p ≤ M' p := by
    intro M M' hM₂M hMM' p hp
    rcases hMM' with ⟨σ, hσ⟩
    induction hσ with
    | nil _ => exact le_rfl
    | @cons Ma Mb t σ hen hrest ih =>
      have ht_notD : t ∉ D := by
        intro htD
        have hdd : ∀ M'', N.Reachable M₂ M'' → ¬ N.Enabled t M'' := by
          simpa [D, deadTransitions] using htD
        exact hdd Ma hM₂M hen
      have hp_not_pre : p ∉ N.pre t := by
        intro hppre
        have hsub : N.postset {p} ⊆ D := by simpa [DeadOut] using hp
        have htpost : t ∈ N.postset {p} := (N.mem_postset_iff {p} t).mpr ⟨p, by simp, hppre⟩
        exact ht_notD (hsub htpost)
      have hstep_le : Ma p ≤ N.fire t Ma p := by
        simp [fire, hp_not_pre]
      exact le_trans hstep_le (ih (reachable_trans hM₂M (reachable_step hen)))
  -- Accumulate tokens on `DeadOut` to reach `M₃` maximizing `|{p ∈ DeadOut | M₃ p ≥ 1}|`
  have haccum : ∀ k : ℕ, ∀ M : Marking P, N.Reachable M₂ M →
      (DeadOut.filter fun p => M p = 0).card ≤ k →
      ∃ M₃ : Marking P, N.Reachable M M₃ ∧
        ∀ p ∈ DeadOut, M₃ p = 0 → ∀ M', N.Reachable M₃ M' → M' p = 0 := by
    intro k
    induction k with
    | zero =>
      intro M _ hk
      refine ⟨M, reachable_refl N M, fun p hp hzero => ?_⟩
      have hemp : (DeadOut.filter fun q => M q = 0) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      have hmem : p ∈ DeadOut.filter (fun q => M q = 0) := by simp [hp, hzero]
      rw [hemp] at hmem
      simp at hmem
    | succ k ih =>
      intro M hM₂M hk
      by_cases hdone : ∀ p ∈ DeadOut, M p = 0 → ∀ M', N.Reachable M M' → M' p = 0
      · exact ⟨M, reachable_refl N M, hdone⟩
      · push Not at hdone
        obtain ⟨p₀, hp₀, hp₀_zero, M', hMM', hp₀_pos⟩ := hdone
        have hsub : (DeadOut.filter fun q => M' q = 0) ⊆ (DeadOut.filter fun q => M q = 0) := by
          intro q hq
          simp only [Finset.mem_filter] at hq ⊢
          have hle := hmono_deadOut hM₂M hMM' q hq.1
          exact ⟨hq.1, by omega⟩
        have hssub : (DeadOut.filter fun q => M' q = 0) ⊂ (DeadOut.filter fun q => M q = 0) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
          have hmem : p₀ ∈ DeadOut.filter (fun q => M q = 0) := by simp [hp₀, hp₀_zero]
          rw [← heq] at hmem
          simp only [Finset.mem_filter] at hmem
          exact hp₀_pos hmem.2
        have hcard_lt := Finset.card_lt_card hssub
        obtain ⟨M₃, hM'M₃, hM₃done⟩ := ih M' (reachable_trans hM₂M hMM') (by omega)
        exact ⟨M₃, reachable_trans hMM' hM'M₃, hM₃done⟩
  obtain ⟨M₃, hM₂M₃, hM₃stuck⟩ := haccum DeadOut.card M₂ (reachable_refl N M₂) (Finset.card_filter_le _ _)
  let S : Finset P := DeadOut.filter fun p => M₃ p = 0
  -- (1) `tStar ∈ N.postset S`, so `(N.postset S).Nonempty`
  have hM₀M₃ : N.Reachable M₀ M₃ := reachable_trans hM₀M₂ hM₂M₃
  have htStar_not_en : ¬ N.Enabled tStar M₃ := by
    have hdd : ∀ M', N.Reachable M₂ M' → ¬ N.Enabled tStar M' := by
      simpa [D, deadTransitions] using htStar_D
    exact hdd M₃ hM₂M₃
  unfold Enabled at htStar_not_en
  push Not at htStar_not_en
  obtain ⟨pStar, hpStar_pre, hpStar_zero⟩ := htStar_not_en
  have hpStar_S : pStar ∈ S := by
    simp only [S, DeadOut, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fc_postset_dead_of_dead_pre hfc htStar_D hpStar_pre, by omega⟩
  have hpostS : (N.postset S).Nonempty := ⟨tStar, (N.mem_postset_iff S tStar).mpr ⟨pStar, hpStar_S, hpStar_pre⟩⟩
  -- (2) `S` is a siphon
  have hsiph : N.IsSiphon S := by
    intro t ht
    obtain ⟨p, hpS, hppost⟩ := (N.mem_preset_iff S t).mp ht
    simp only [S, Finset.mem_filter] at hpS
    have ht_D : t ∈ D := by
      by_contra ht_notD
      have ht_notD3 : t ∉ N.deadTransitions M₃ := by rwa [hmax M₃ hM₂M₃]
      simp only [deadTransitions, Finset.mem_filter, Finset.mem_univ, true_and] at ht_notD3
      push Not at ht_notD3
      obtain ⟨M', hM₃M', hent⟩ := ht_notD3
      have hM'step : N.Reachable M₃ (N.fire t M') := reachable_trans hM₃M' (reachable_step hent)
      have hz := hM₃stuck p hpS.1 hpS.2 (N.fire t M') hM'step
      simp [fire, hppost] at hz
    have ht_not_en : ¬ N.Enabled t M₃ := by
      have hdd : ∀ M', N.Reachable M₂ M' → ¬ N.Enabled t M' := by
        simpa [D, deadTransitions] using ht_D
      exact hdd M₃ hM₂M₃
    unfold Enabled at ht_not_en
    push Not at ht_not_en
    obtain ⟨q, hqpre, hqzero⟩ := ht_not_en
    refine (N.mem_postset_iff S t).mpr ⟨q, ?_, hqpre⟩
    simp only [S, DeadOut, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fc_postset_dead_of_dead_pre hfc ht_D hqpre, by omega⟩
  -- (3) Contradict Commoner's condition: `S` is completely empty at `M₃`
  obtain ⟨Q, hQS, htrap, hmark⟩ := hcomm S hpostS hsiph
  obtain ⟨q, hqQ, hqpos⟩ := trap_marked_invariant htrap hmark hM₀M₃
  have hqS : q ∈ S := hQS hqQ
  simp only [S, Finset.mem_filter] at hqS
  omega

/-- **Commoner Necessity for Free-Choice Nets (`isLive_implies_commoner_fc`):**
In any live Free-Choice Petri net, every effective siphon `S` contains an initially marked trap.
Proof: let `Q = maxTrap N S`, `L = peeledOrder N S`. If `Q` is unmarked at `M₀`, then the
exponential drainage potential `W(M) = ∑_{i < L.length} 2^i · M(L[i])` strictly decreases along
allocated Free-Choice transitions while keeping `Q` unmarked, reaching a marking where `S` is
completely empty and killing every `t ∈ postset S`. -/
theorem isLive_implies_commoner_fc {N : PetriNet P T} {M₀ : Marking P}
    (hfc : N.IsFreeChoice) (hlive : N.IsLive M₀) :
    N.SatisfiesCommonerEffective M₀ := by
  classical
  intro S hpostS hsiph
  rw [exists_marked_trap_iff_maxTrap_marked]
  by_contra hnotmark
  let enum := (Finset.univ : Finset P).toList
  have henum : ∀ p : P, p ∈ enum := fun p => Finset.mem_toList.mpr (Finset.mem_univ p)
  have hspec := peelTrap_spec N enum henum S.card S
  set Q := N.maxTrap S
  set L := N.peeledOrder S
  have hQ_sub : Q ⊆ S := hspec.1
  have hL_nd : L.Nodup := hspec.2.1
  have hL_disj : ∀ p ∈ L, p ∉ Q := hspec.2.2.1
  have hS_part : ∀ p, p ∈ S ↔ p ∈ Q ∨ p ∈ L := hspec.2.2.2.1
  have hL_esc : ∀ i : Fin L.length, ∃ t : T, L[i.val] ∈ N.pre t ∧
      (∀ q ∈ Q, q ∉ N.post t) ∧
      (∀ j : Fin L.length, i.val ≤ j.val → L[j.val] ∉ N.post t) := hspec.2.2.2.2.2.2
  choose escT hesc_pre hesc_notQ hesc_notGe using hL_esc
  -- Exponential drainage potential on the peeled places `L`: `∑ i : Fin L.length, 2 ^ i.val * M (L[i.val])`
  let pot : Marking P → ℕ := fun M => ∑ i : Fin L.length, 2 ^ i.val * M (L[i.val])
  -- Helper: geometric sum bound `∑_{j < i} 2^j < 2^i`
  have hgeom : ∀ (n : ℕ) (i : Fin n),
      (∑ j : Fin n, if j.val < i.val then 2 ^ j.val else 0) < 2 ^ i.val := by
    intro n i
    have haux : ∀ m : ℕ, ∀ (f : Fin n → ℕ),
        (∀ j, f j = if j.val < m then 2 ^ j.val else 0) →
        ∑ j : Fin n, f j < 2 ^ m := by
      intro m
      induction m with
      | zero =>
        intro f hf
        have h0 : ∑ j : Fin n, f j = 0 := Finset.sum_eq_zero fun j _ => by simp [hf j]
        rw [h0]; norm_num
      | succ m ihm =>
        intro f hf
        by_cases hm : m < n
        · let jm : Fin n := ⟨m, hm⟩
          have hsplit : ∑ j : Fin n, f j =
              f jm + ∑ j : Fin n, (if j.val < m then 2 ^ j.val else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm)]
            congr 1
            rw [← Finset.sum_erase_add _ (fun j : Fin n => if j.val < m then 2 ^ j.val else 0)
              (Finset.mem_univ jm)]
            have hzm : (if jm.val < m then 2 ^ jm.val else 0) = 0 := by simp [jm]
            rw [hzm, add_zero]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjne : j.val ≠ m := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            rw [hf j]
            by_cases hjlt : j.val < m
            · have : j.val < m + 1 := by omega
              simp [hjlt, this]
            · have : ¬ j.val < m + 1 := by omega
              simp [hjlt, this]
          rw [hsplit, hf jm]
          have hltm : jm.val < m + 1 := by simp [jm]
          simp only [hltm, ite_true, jm]
          have hprev := ihm (fun j => if j.val < m then 2 ^ j.val else 0) (fun _ => rfl)
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
          omega
        · have heq : ∑ j : Fin n, f j = ∑ j : Fin n, (if j.val < m then 2 ^ j.val else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hf j]
            have h1 : j.val < m := by omega
            have h2 : j.val < m + 1 := by omega
            simp [h1, h2]
          rw [heq]
          have hprev := ihm (fun j => if j.val < m then 2 ^ j.val else 0) (fun _ => rfl)
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
          omega
    exact haux i.val _ (fun _ => rfl)
  -- Helper: firing `escT i` at an enabled marking `M` preserves `Q` empty and strictly decreases `pot`!
  have hfire_esc : ∀ (M : Marking P) (i : Fin L.length),
      (∀ q ∈ Q, M q = 0) → N.Enabled (escT i) M →
      (∀ q ∈ Q, N.fire (escT i) M q = 0) ∧ pot (N.fire (escT i) M) < pot M := by
    intro M i hQzero hen
    constructor
    · intro q hqQ
      have hnotpost := hesc_notQ i q hqQ
      simp [fire, hnotpost, hQzero q hqQ]
    · have hi_pos : 1 ≤ M (L[i.val]) := hen (L[i.val]) (hesc_pre i)
      have hi_notpost : L[i.val] ∉ N.post (escT i) := hesc_notGe i i (le_refl _)
      have hi_drop : N.fire (escT i) M (L[i.val]) + 1 = M (L[i.val]) := by
        simp only [fire, hesc_pre i, hi_notpost, ↓reduceIte, add_zero]
        omega
      have hterm_le : ∀ j : Fin L.length, j ≠ i →
          2 ^ j.val * N.fire (escT i) M (L[j.val]) ≤
            2 ^ j.val * M (L[j.val]) + (if j.val < i.val then 2 ^ j.val else 0) := by
        intro j hj
        by_cases hjlt : j.val < i.val
        · simp only [hjlt, ite_true]
          have hstep : N.fire (escT i) M (L[j.val]) ≤ M (L[j.val]) + 1 := by
            simp only [fire]
            split_ifs <;> omega
          have := Nat.mul_le_mul_left (2 ^ j.val) hstep
          linarith
        · simp only [hjlt, ite_false, add_zero]
          have hnotpost : L[j.val] ∉ N.post (escT i) := hesc_notGe i j (by omega)
          have hstep : N.fire (escT i) M (L[j.val]) ≤ M (L[j.val]) := by
            simp only [fire, hnotpost, ↓reduceIte, add_zero]
            exact Nat.sub_le _ _
          exact Nat.mul_le_mul_left (2 ^ j.val) hstep
      have hsum_erase :
          ∑ j ∈ Finset.univ.erase i, 2 ^ j.val * N.fire (escT i) M (L[j.val]) ≤
            ∑ j ∈ Finset.univ.erase i, 2 ^ j.val * M (L[j.val]) +
            ∑ j ∈ Finset.univ.erase i, (if j.val < i.val then 2 ^ j.val else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j hj => hterm_le j (Finset.mem_erase.mp hj).1
      have hgeom_i : ∑ j ∈ Finset.univ.erase i, (if j.val < i.val then 2 ^ j.val else 0) < 2 ^ i.val := by
        have heq : ∑ j ∈ Finset.univ.erase i, (if j.val < i.val then 2 ^ j.val else 0) =
            ∑ j : Fin L.length, (if j.val < i.val then 2 ^ j.val else 0) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
          simp
        rw [heq]
        exact hgeom L.length i
      show ∑ j : Fin L.length, 2 ^ j.val * N.fire (escT i) M (L[j.val]) <
           ∑ j : Fin L.length, 2 ^ j.val * M (L[j.val])
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun j : Fin L.length => 2 ^ j.val * M (L[j.val])) (Finset.mem_univ i)]
      have hi_eq : 2 ^ i.val * M (L[i.val]) = 2 ^ i.val * N.fire (escT i) M (L[i.val]) + 2 ^ i.val := by
        rw [← hi_drop]; ring
      omega
  -- Strong induction on `w = pot M`: can always drain to a marking with `Q` empty and `pot = 0`!
  have hdrain : ∀ w : ℕ, ∀ M : Marking P,
      N.Reachable M₀ M → (∀ q ∈ Q, M q = 0) → pot M ≤ w →
      ∃ M_end : Marking P, N.Reachable M₀ M_end ∧ ∀ p ∈ S, M_end p = 0 := by
    intro w
    induction w with
    | zero =>
      intro M hreach hQzero hpot
      refine ⟨M, hreach, fun p hpS => ?_⟩
      rcases (hS_part p).mp hpS with hpQ | hpL
      · exact hQzero p hpQ
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpL
        have hterm : 2 ^ i * M L[i] ≤ pot M :=
          Finset.single_le_sum (f := fun j : Fin L.length => 2 ^ j.val * M L[j.val])
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i, hi⟩)
        have hpow_pos : 0 < 2 ^ i := Nat.pow_pos (by norm_num)
        have : 2 ^ i * M L[i] = 0 := by omega
        exact (Nat.mul_eq_zero.mp this).resolve_left (Nat.ne_of_gt hpow_pos)
    | succ w ih =>
      intro M hreach hQzero hpot
      by_cases hzero : pot M = 0
      · exact ih M hreach hQzero (by omega)
      · -- Some `i₀ : Fin L.length` has `M (L[i₀.val]) ≥ 1`
        -- Case 1: some marked `L[i]` has `N.pre (escT i) = {L[i]}` -> fire `escT i` immediately!
        by_cases hquick : ∃ i : Fin L.length, 1 ≤ M (L[i.val]) ∧ N.pre (escT i) = {L[i.val]}
        · rcases hquick with ⟨i, hpos, hpre_eq⟩
          have hen : N.Enabled (escT i) M := by
            intro r hr; rw [hpre_eq, Finset.mem_singleton] at hr; subst hr; exact hpos
          obtain ⟨hQ', hpot'⟩ := hfire_esc M i hQzero hen
          exact ih (N.fire (escT i) M) (reachable_trans hreach (reachable_step hen)) hQ' (by omega)
        · -- Case 2: EVERY marked `L[i]` has `|N.pre (escT i)| ≥ 2`, hence by Free-Choice
          -- `escT i` is the UNIQUE transition taking input from `L[i]`!
          push Not at hquick
          have hex_pos : ∃ i₀ : Fin L.length, 1 ≤ M (L[i₀.val]) := by
            by_contra hall0
            push Not at hall0
            apply hzero
            exact Finset.sum_eq_zero fun j _ => by
              have : M L[j.val] = 0 := by have := hall0 j; omega
              simp [this]
          obtain ⟨i₀, _⟩ := hex_pos
          obtain ⟨M_hit, ⟨σ, hσ⟩, hen_i₀⟩ := hlive M hreach (escT i₀)
          -- Take the first transition along `σ ++ [escT i₀]` that lies in `N.postset S`!
          have hfull : N.Firable M (σ ++ [escT i₀]) (N.fire (escT i₀) M_hit) :=
            firable_append hσ (Firable.cons hen_i₀ (Firable.nil _))
          have hex_post : ∃ t ∈ σ ++ [escT i₀], t ∈ N.postset S := by
            refine ⟨escT i₀, by simp, (N.mem_postset_iff S (escT i₀)).mpr
              ⟨L[i₀.val], (hS_part _).mpr (Or.inr (List.getElem_mem i₀.isLt)), hesc_pre i₀⟩⟩
          -- Induction on firing sequence to extract the first step in `N.postset S`
          have hfirst : ∀ (Ma Mb : Marking P) (τ : List T),
              N.Firable Ma τ Mb → (∀ p ∈ S, Ma p = M p) →
              (∃ t ∈ τ, t ∈ N.postset S) →
              ∃ (Mc : Marking P) (t : T), N.Reachable Ma Mc ∧ (∀ p ∈ S, Mc p = M p) ∧
                N.Enabled t Mc ∧ t ∈ N.postset S := by
            intro Ma Mb τ hfir
            induction hfir with
            | nil _ =>
              intro _ ⟨t, ht, _⟩; simp at ht
            | @cons Ma' Mb' t τ hen hrest ihτ =>
              intro hagree hex
              by_cases htS : t ∈ N.postset S
              · exact ⟨Ma', t, reachable_refl N Ma', hagree, hen, htS⟩
              · have ht_not_pre : t ∉ N.preset S := fun h => htS (hsiph h)
                have hagree' : ∀ p ∈ S, N.fire t Ma' p = M p := by
                  intro p hpS
                  have hp1 : p ∉ N.pre t := fun h => htS ((N.mem_postset_iff S t).mpr ⟨p, hpS, h⟩)
                  have hp2 : p ∉ N.post t := fun h => ht_not_pre ((N.mem_preset_iff S t).mpr ⟨p, hpS, h⟩)
                  simp [fire, hp1, hp2, hagree p hpS]
                have hex' : ∃ t' ∈ τ, t' ∈ N.postset S := by
                  rcases hex with ⟨t', ht'mem, ht'S⟩
                  rcases List.mem_cons.mp ht'mem with rfl | ht'mem'
                  · exact absurd ht'S htS
                  · exact ⟨t', ht'mem', ht'S⟩
                obtain ⟨Mc, t₁, hrc, hag, hent₁, ht₁S⟩ := ihτ hagree' hex'
                exact ⟨Mc, t₁, reachable_trans (reachable_step hen) hrc, hag, hent₁, ht₁S⟩
          obtain ⟨Mc, t, hMMc, hMc_eq, hent, htS⟩ :=
            hfirst M _ (σ ++ [escT i₀]) hfull (fun _ _ => rfl) hex_post
          -- Pick ANY `p ∈ N.pre t ∩ S`: since `t` is enabled at `Mc` and `Mc |_S = M |_S`, `M p ≥ 1`!
          obtain ⟨p, hpS, hppre⟩ := (N.mem_postset_iff S t).mp htS
          have hp_pos : 1 ≤ M p := by
            rw [← hMc_eq p hpS]
            exact hent p hppre
          have hp_notQ : p ∉ Q := fun h => by have := hQzero p h; omega
          have hp_L : p ∈ L := (hS_part p).mp hpS |>.resolve_left hp_notQ
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp_L
          let i : Fin L.length := ⟨idx, hidx⟩
          -- By `hquick` and `hfc`, `t` MUST equal `escT i`!
          have ht_eq : t = escT i := by
            by_contra hne
            have h1 := (hfc (escT i) t L[i.val] (hesc_pre i) hppre (Ne.symm hne)).1
            exact hquick i hp_pos h1
          subst ht_eq
          have hMc_Qzero : ∀ q ∈ Q, Mc q = 0 := fun q hq => by
            rw [hMc_eq q (hQ_sub hq)]; exact hQzero q hq
          have hMc_pot : pot Mc = pot M := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hMc_eq L[j.val] ((hS_part _).mpr (Or.inr (List.getElem_mem j.isLt)))]
          obtain ⟨hQ', hpot'⟩ := hfire_esc Mc i hMc_Qzero hent
          rw [hMc_pot] at hpot'
          exact ih (N.fire (escT i) Mc)
            (reachable_trans (reachable_trans hreach hMMc) (reachable_step hent))
            hQ' (by omega)
  have hQ0 : ∀ q ∈ Q, M₀ q = 0 := by
    intro q hq
    by_contra hne
    exact hnotmark ⟨q, hq, Nat.pos_of_ne_zero hne⟩
  obtain ⟨M_end, hreach_end, hempty_end⟩ := hdrain (pot M₀) M₀ (reachable_refl N M₀) hQ0 (le_refl _)
  obtain ⟨t_dead, ht_dead⟩ := hpostS
  obtain ⟨M', hreach', hen'⟩ := hlive M_end hreach_end t_dead
  exact (siphon_empty_invariant hsiph hempty_end hreach').2 t_dead ht_dead hen'

/-- **Commoner's Siphon-Trap Liveness Theorem for Free-Choice Petri Nets (Murata 1989, Thm. 15):**
A Free-Choice Petri net `(N, M₀)` is live if and only if every effective siphon contains an
initially marked trap (equivalently `IsMarked M₀ (N.maxTrap S)`). -/
theorem commoner_theorem_free_choice {N : PetriNet P T} {M₀ : Marking P}
    (hfc : N.IsFreeChoice) :
    N.IsLive M₀ ↔ N.SatisfiesCommonerEffective M₀ :=
  ⟨isLive_implies_commoner_fc hfc, commoner_implies_isLive_fc hfc⟩

/-- Polynomial-time siphon-trap non-liveness certificate verifier: checks whether `S` is an
effective siphon whose maximal trap `N.maxTrap S` is unmarked at `M₀`. -/
noncomputable def verifyNonLiveSiphon (N : PetriNet P T) (M₀ : Marking P) (S : Finset P) : Bool :=
  decide ((N.postset S).Nonempty ∧ N.IsSiphon S ∧ ¬ IsMarked M₀ (N.maxTrap S))

/-- **Exact `NP` Certificate Soundness & Completeness (`fcNonLive_verifier_iff`):**
For every Free-Choice Petri net `(N, M₀)`, `(N, M₀)` is non-live if and only if there exists a
place subset `S : Finset P` accepted by `verifyNonLiveSiphon N M₀`. -/
theorem fcNonLive_verifier_iff {N : PetriNet P T} {M₀ : Marking P} (hfc : N.IsFreeChoice) :
    ¬ N.IsLive M₀ ↔ ∃ S : Finset P, N.verifyNonLiveSiphon M₀ S = true := by
  rw [commoner_theorem_free_choice hfc]
  unfold SatisfiesCommonerEffective verifyNonLiveSiphon
  simp only [decide_eq_true_eq, not_forall]
  constructor
  · rintro ⟨S, h⟩
    push Not at h
    rcases h with ⟨hpost, hsiph, hnot⟩
    refine ⟨S, hpost, hsiph, ?_⟩
    rw [← exists_marked_trap_iff_maxTrap_marked]
    rintro ⟨Q, hQS, htrap, hmark⟩
    exact hnot Q hQS htrap hmark
  · rintro ⟨S, hpost, hsiph, hnot⟩
    refine ⟨S, ?_⟩
    push Not
    refine ⟨hpost, hsiph, ?_⟩
    rw [← exists_marked_trap_iff_maxTrap_marked] at hnot
    intro Q hQS htrap hmark
    exact hnot ⟨Q, hQS, htrap, hmark⟩

end PetriNet

/-! ## Section 4: Non-Free-Choice 4-Place Guard Witness (`Deadlock-Free`, `SatisfiesCommoner`, `¬ IsLive`) -/

section NonFCGuardWitness

/-- The concrete 4-place, 5-transition non-Free-Choice Petri net `guardNet4`:
- `t₀ : {0} → {1}`, `t₁ : {1} → {2}`, `t₂ : {2} → {3}`, `t₃ : {3} → {0}` (4-place token ring),
- `t₄ : {1, 2} → {0}` (2-input synchronization sharing place `1` with `t₁`, violating Free-Choice). -/
def guardNet4 : PetriNet (Fin 4) (Fin 5) where
  pre := fun t =>
    match t with
    | 0 => {0}
    | 1 => {1}
    | 2 => {2}
    | 3 => {3}
    | 4 => {1, 2}
  post := fun t =>
    match t with
    | 0 => {1}
    | 1 => {2}
    | 2 => {3}
    | 3 => {0}
    | 4 => {0}

/-- Initial marking `M₀ = ![1, 1, 0, 0]` (two tokens) for `guardNet4`. -/
def guardM0 : Marking (Fin 4) := ![1, 1, 0, 0]

/-- `guardNet4` is **not** Free-Choice: `t₁` and `t₄` share input place `1`, while `t₄` has two
input places `{1, 2}`. -/
theorem guardNet4_not_freeChoice : ¬ guardNet4.IsFreeChoice := by
  intro hfc
  have h := (hfc 1 4 1 (by decide) (by decide) (by decide)).2
  have h2 : (2 : Fin 4) ∈ guardNet4.pre 4 := by decide
  rw [h] at h2
  simp at h2

/-- Every nonempty siphon of `guardNet4` equals `Finset.univ`, which is an initially marked trap! -/
theorem guardNet4_satisfiesCommoner : guardNet4.SatisfiesCommoner guardM0 := by
  intro S hne hsiph
  have hall : S = Finset.univ := by
    have hstep : ∀ (p q : Fin 4) (t : Fin 5), q ∈ S → q ∈ guardNet4.post t →
        guardNet4.pre t = {p} → p ∈ S := by
      intro p q t hqS hqpost hpre
      have ht : t ∈ guardNet4.postset S := hsiph ((guardNet4.mem_preset_iff S t).mpr ⟨q, hqS, hqpost⟩)
      obtain ⟨r, hrS, hrpre⟩ := (guardNet4.mem_postset_iff S t).mp ht
      rw [hpre, Finset.mem_singleton] at hrpre
      rwa [← hrpre]
    have h01 : (1 : Fin 4) ∈ S → (0 : Fin 4) ∈ S := fun h => hstep 0 1 0 h (by decide) (by decide)
    have h12 : (2 : Fin 4) ∈ S → (1 : Fin 4) ∈ S := fun h => hstep 1 2 1 h (by decide) (by decide)
    have h23 : (3 : Fin 4) ∈ S → (2 : Fin 4) ∈ S := fun h => hstep 2 3 2 h (by decide) (by decide)
    have h30 : (0 : Fin 4) ∈ S → (3 : Fin 4) ∈ S := fun h => hstep 3 0 3 h (by decide) (by decide)
    obtain ⟨p, hp⟩ := hne
    have h0 : (0 : Fin 4) ∈ S := by
      fin_cases p
      · exact hp
      · exact h01 hp
      · exact h01 (h12 hp)
      · exact h01 (h12 (h23 hp))
    have h3 : (3 : Fin 4) ∈ S := h30 h0
    have h2 : (2 : Fin 4) ∈ S := h23 h3
    have h1 : (1 : Fin 4) ∈ S := h12 h2
    ext x
    fin_cases x <;> simp [h0, h1, h2, h3]
  subst hall
  refine ⟨Finset.univ, Finset.Subset.refl _, ?_, ⟨0, Finset.mem_univ 0, by decide⟩⟩
  intro t _
  fin_cases t
  · exact (guardNet4.mem_preset_iff Finset.univ 0).mpr ⟨1, Finset.mem_univ 1, by decide⟩
  · exact (guardNet4.mem_preset_iff Finset.univ 1).mpr ⟨2, Finset.mem_univ 2, by decide⟩
  · exact (guardNet4.mem_preset_iff Finset.univ 2).mpr ⟨3, Finset.mem_univ 3, by decide⟩
  · exact (guardNet4.mem_preset_iff Finset.univ 3).mpr ⟨0, Finset.mem_univ 0, by decide⟩
  · exact (guardNet4.mem_preset_iff Finset.univ 4).mpr ⟨0, Finset.mem_univ 0, by decide⟩

/-- `guardNet4` is **deadlock-free** (by `commoner_implies_deadlock_free`!). -/
theorem guardNet4_deadlockFree : guardNet4.IsDeadlockFree guardM0 :=
  PetriNet.commoner_implies_deadlock_free
    (PetriNet.satisfiesCommonerEffective_of_satisfiesCommoner guardNet4_satisfiesCommoner)

/-- Transition `4` IS genuinely fireable in `guardNet4` after `[0, 1]`, and firing `[0, 1, 4]`
reaches `![1, 0, 0, 0]`, from which token sum `= 1` is invariant and transition `4` is permanently
dead (`¬ IsLive`). -/
theorem guardNet4_t4_fires_then_dies :
    (∃ M₁, guardNet4.Reachable guardM0 M₁ ∧ guardNet4.Enabled 4 M₁) ∧
    ¬ guardNet4.IsLive guardM0 := by
  have hen0 : guardNet4.Enabled 0 guardM0 := by decide
  have hm1 : guardNet4.fire 0 guardM0 = ![0, 2, 0, 0] := by
    funext p; fin_cases p <;> decide
  have hen1 : guardNet4.Enabled 1 ![0, 2, 0, 0] := by decide
  have hm2 : guardNet4.fire 1 ![0, 2, 0, 0] = ![0, 1, 1, 0] := by
    funext p; fin_cases p <;> decide
  have hen4 : guardNet4.Enabled 4 ![0, 1, 1, 0] := by decide
  have hm3 : guardNet4.fire 4 ![0, 1, 1, 0] = ![1, 0, 0, 0] := by
    funext p; fin_cases p <;> decide
  have hreach2 : guardNet4.Reachable guardM0 ![0, 1, 1, 0] := by
    refine ⟨[0, 1], PetriNet.Firable.cons hen0 ?_⟩
    rw [hm1]
    refine PetriNet.Firable.cons hen1 ?_
    rw [hm2]
    exact PetriNet.Firable.nil _
  have hreach3 : guardNet4.Reachable guardM0 ![1, 0, 0, 0] := by
    have hstep := PetriNet.reachable_step hen4
    rw [hm3] at hstep
    exact PetriNet.reachable_trans hreach2 hstep
  -- From any marking with total token count `≤ 1`, token sum stays `≤ 1` forever and `t₄` is disabled
  have hsum_inv : ∀ {Ma Mb : Marking (Fin 4)} {σ : List (Fin 5)},
      guardNet4.Firable Ma σ Mb → (∑ p : Fin 4, Ma p) ≤ 1 → (∑ p : Fin 4, Mb p) ≤ 1 := by
    intro Ma Mb σ hfir
    induction hfir with
    | nil _ => intro h; exact h
    | @cons Ma' Mb' t σ hen _ ih =>
      intro hsum
      refine ih ?_
      have hexp : ∑ p : Fin 4, Ma' p = Ma' 0 + Ma' 1 + Ma' 2 + Ma' 3 := by
        simp [Fin.sum_univ_four, add_assoc]
      fin_cases t
      · change (∑ p : Fin 4, guardNet4.fire 0 Ma' p) ≤ 1
        have hexp' : ∑ p : Fin 4, guardNet4.fire 0 Ma' p =
            guardNet4.fire 0 Ma' 0 + guardNet4.fire 0 Ma' 1 +
            guardNet4.fire 0 Ma' 2 + guardNet4.fire 0 Ma' 3 := by
          simp [Fin.sum_univ_four, add_assoc]
        have h0 : 1 ≤ Ma' 0 := hen 0 (by decide)
        have hf0 : guardNet4.fire 0 Ma' 0 = Ma' 0 - 1 := by simp [PetriNet.fire, guardNet4]
        have hf1 : guardNet4.fire 0 Ma' 1 = Ma' 1 + 1 := by simp [PetriNet.fire, guardNet4]
        have hf2 : guardNet4.fire 0 Ma' 2 = Ma' 2 := by simp [PetriNet.fire, guardNet4]
        have hf3 : guardNet4.fire 0 Ma' 3 = Ma' 3 := by simp [PetriNet.fire, guardNet4]
        omega
      · change (∑ p : Fin 4, guardNet4.fire 1 Ma' p) ≤ 1
        have hexp' : ∑ p : Fin 4, guardNet4.fire 1 Ma' p =
            guardNet4.fire 1 Ma' 0 + guardNet4.fire 1 Ma' 1 +
            guardNet4.fire 1 Ma' 2 + guardNet4.fire 1 Ma' 3 := by
          simp [Fin.sum_univ_four, add_assoc]
        have h1 : 1 ≤ Ma' 1 := hen 1 (by decide)
        have hf0 : guardNet4.fire 1 Ma' 0 = Ma' 0 := by simp [PetriNet.fire, guardNet4]
        have hf1 : guardNet4.fire 1 Ma' 1 = Ma' 1 - 1 := by simp [PetriNet.fire, guardNet4]
        have hf2 : guardNet4.fire 1 Ma' 2 = Ma' 2 + 1 := by simp [PetriNet.fire, guardNet4]
        have hf3 : guardNet4.fire 1 Ma' 3 = Ma' 3 := by simp [PetriNet.fire, guardNet4]
        omega
      · change (∑ p : Fin 4, guardNet4.fire 2 Ma' p) ≤ 1
        have hexp' : ∑ p : Fin 4, guardNet4.fire 2 Ma' p =
            guardNet4.fire 2 Ma' 0 + guardNet4.fire 2 Ma' 1 +
            guardNet4.fire 2 Ma' 2 + guardNet4.fire 2 Ma' 3 := by
          simp [Fin.sum_univ_four, add_assoc]
        have h2 : 1 ≤ Ma' 2 := hen 2 (by decide)
        have hf0 : guardNet4.fire 2 Ma' 0 = Ma' 0 := by simp [PetriNet.fire, guardNet4]
        have hf1 : guardNet4.fire 2 Ma' 1 = Ma' 1 := by simp [PetriNet.fire, guardNet4]
        have hf2 : guardNet4.fire 2 Ma' 2 = Ma' 2 - 1 := by simp [PetriNet.fire, guardNet4]
        have hf3 : guardNet4.fire 2 Ma' 3 = Ma' 3 + 1 := by simp [PetriNet.fire, guardNet4]
        omega
      · change (∑ p : Fin 4, guardNet4.fire 3 Ma' p) ≤ 1
        have hexp' : ∑ p : Fin 4, guardNet4.fire 3 Ma' p =
            guardNet4.fire 3 Ma' 0 + guardNet4.fire 3 Ma' 1 +
            guardNet4.fire 3 Ma' 2 + guardNet4.fire 3 Ma' 3 := by
          simp [Fin.sum_univ_four, add_assoc]
        have h3 : 1 ≤ Ma' 3 := hen 3 (by decide)
        have hf0 : guardNet4.fire 3 Ma' 0 = Ma' 0 + 1 := by simp [PetriNet.fire, guardNet4]
        have hf1 : guardNet4.fire 3 Ma' 1 = Ma' 1 := by simp [PetriNet.fire, guardNet4]
        have hf2 : guardNet4.fire 3 Ma' 2 = Ma' 2 := by simp [PetriNet.fire, guardNet4]
        have hf3 : guardNet4.fire 3 Ma' 3 = Ma' 3 - 1 := by simp [PetriNet.fire, guardNet4]
        omega
      · have h1 : 1 ≤ Ma' 1 := hen 1 (by decide)
        have h2 : 1 ≤ Ma' 2 := hen 2 (by decide)
        omega
  refine ⟨⟨![0, 1, 1, 0], hreach2, hen4⟩, ?_⟩
  intro hlive
  obtain ⟨M', ⟨σ, hσ⟩, hen4'⟩ := hlive ![1, 0, 0, 0] hreach3 4
  have hsum3 : (∑ p : Fin 4, (![1, 0, 0, 0] : Marking (Fin 4)) p) ≤ 1 := by decide
  have hsum' := hsum_inv hσ hsum3
  have hexp' : ∑ p : Fin 4, M' p = M' 0 + M' 1 + M' 2 + M' 3 := by
    simp [Fin.sum_univ_four, add_assoc]
  have h1 : 1 ≤ M' 1 := hen4' 1 (by decide)
  have h2 : 1 ≤ M' 2 := hen4' 2 (by decide)
  omega

/-- **Consolidated Non-Free-Choice Guard Witness (`nonFC_four_place_deadlock_free_non_live_witness`):**
Demonstrates that without the Free-Choice hypothesis, Commoner's siphon-trap condition still
prevents deadlock yet fails to guarantee liveness (4 places, 5 transitions, `t₄` initially fireable
then permanently dead). -/
theorem nonFC_four_place_deadlock_free_non_live_witness :
    ¬ guardNet4.IsFreeChoice ∧
    guardNet4.SatisfiesCommoner guardM0 ∧
    guardNet4.IsDeadlockFree guardM0 ∧
    (∃ M₁, guardNet4.Reachable guardM0 M₁ ∧ guardNet4.Enabled 4 M₁) ∧
    ¬ guardNet4.IsLive guardM0 :=
  ⟨guardNet4_not_freeChoice, guardNet4_satisfiesCommoner, guardNet4_deadlockFree,
   guardNet4_t4_fires_then_dies.1, guardNet4_t4_fires_then_dies.2⟩

end NonFCGuardWitness

/-! ## Section 5: `3-SAT ≤_p` Free-Choice Petri Net Non-Liveness (Jones–Landweber–Lien 1977) -/

section JLL77Reduction

/-- Extract the `k`-th literal (`k : Fin 3`) of a `3-SAT` clause `c`. -/
def clauseLit {v : ℕ} (c : Clause3 v) (k : Fin 3) : Lit3 v :=
  match k with
  | 0 => c.l1
  | 1 => c.l2
  | 2 => c.l3

/-- `evalClause3 a c = true` iff some `k : Fin 3` has `a (clauseLit c k).var = (clauseLit c k).pos`. -/
theorem evalClause3_iff_exists_fin3 {v : ℕ} (a : Fin v → Bool) (c : Clause3 v) :
    evalClause3 a c = true ↔ ∃ k : Fin 3, a (clauseLit c k).var = (clauseLit c k).pos := by
  rw [evalClause3_eq_true_iff, evalLit3_eq_true_iff, evalLit3_eq_true_iff, evalLit3_eq_true_iff]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)

/-- Place type of the Jones–Landweber–Lien (1977) Free-Choice reduction for `v` variables and `c`
clauses: `v` variable places `inl i` and `3c` literal-occurrence places `inr (j, k)`. -/
abbrev JLLPlace (v c : ℕ) := Fin v ⊕ (Fin c × Fin 3)

/-- Transition type of the Jones–Landweber–Lien (1977) Free-Choice reduction: `2v` variable-assignment
transitions `inl (i, b)` and `c` clause-falsification reset transitions `inr j`. -/
abbrev JLLTrans (v c : ℕ) := (Fin v × Bool) ⊕ Fin c

/-- Decidable membership predicate for the postset of variable transition `inl (i, b)`. -/
def jllFalsifiesPlace (φ : Formula3SAT) (i : Fin φ.numVars) (b : Bool) :
    JLLPlace φ.numVars φ.clauses.length → Prop
  | Sum.inl _ => False
  | Sum.inr (j, k) =>
    let l := clauseLit (φ.clauses[j.val]) k
    l.var = i ∧ l.pos = !b

instance (φ : Formula3SAT) (i : Fin φ.numVars) (b : Bool) :
    DecidablePred (jllFalsifiesPlace φ i b) := by
  intro p
  cases p with
  | inl _ => exact isFalse id
  | inr jk => dsimp only [jllFalsifiesPlace]; infer_instance

/-- The Jones–Landweber–Lien (1977) Free-Choice Petri net for a nonempty `3-CNF` formula `φ`:
- `inl (i, b)` consumes `{inl i}` and produces tokens at every occurrence `inr (j, k)` whose
  literal is **falsified** by setting `x_i := b` (i.e., `lit.var = i ∧ lit.pos = !b`).
- `inr j` consumes `{inr (j, 0), inr (j, 1), inr (j, 2)}` (enabled iff clause `j` is falsified)
  and replenishes every variable place `{inl i | i : Fin φ.numVars}`. -/
def jllNetNonempty (φ : Formula3SAT) : PetriNet (JLLPlace φ.numVars φ.clauses.length)
    (JLLTrans φ.numVars φ.clauses.length) where
  pre := fun t =>
    match t with
    | Sum.inl (i, _) => {Sum.inl i}
    | Sum.inr j => {Sum.inr (j, 0), Sum.inr (j, 1), Sum.inr (j, 2)}
  post := fun t =>
    match t with
    | Sum.inl (i, b) => Finset.univ.filter (jllFalsifiesPlace φ i b)
    | Sum.inr _ => Finset.univ.image Sum.inl

/-- Initial marking of `jllNetNonempty φ`: `1` token at each variable place `inl i`, `0` at every
literal-occurrence place `inr (j, k)`. -/
def jllM0Nonempty (φ : Formula3SAT) : Marking (JLLPlace φ.numVars φ.clauses.length)
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- `jllNetNonempty φ` is unconditionally **Free-Choice**. -/
theorem jllNetNonempty_isFreeChoice (φ : Formula3SAT) : (jllNetNonempty φ).IsFreeChoice := by
  intro t₁ t₂ p hp₁ hp₂ hne
  cases t₁ with
  | inl ib₁ =>
    rcases ib₁ with ⟨i₁, b₁⟩
    cases t₂ with
    | inl ib₂ =>
      rcases ib₂ with ⟨i₂, b₂⟩
      simp only [jllNetNonempty, Finset.mem_singleton] at hp₁ hp₂
      subst hp₁
      have : i₁ = i₂ := Sum.inl.inj hp₂
      subst this
      simp [jllNetNonempty]
    | inr j₂ =>
      simp only [jllNetNonempty, Finset.mem_singleton, Finset.mem_insert] at hp₁ hp₂
      subst hp₁
      rcases hp₂ with h | h | h <;> cases h
  | inr j₁ =>
    cases t₂ with
    | inl ib₂ =>
      rcases ib₂ with ⟨i₂, b₂⟩
      simp only [jllNetNonempty, Finset.mem_singleton, Finset.mem_insert] at hp₁ hp₂
      subst hp₂
      rcases hp₁ with h | h | h <;> cases h
    | inr j₂ =>
      simp only [jllNetNonempty, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      have hj : j₁ = j₂ := by
        rcases hp₁ with rfl | rfl | rfl <;>
        rcases hp₂ with h | h | h <;>
        exact (Prod.mk.inj (Sum.inr.inj h)).1
      exact absurd (congrArg Sum.inr hj) hne

/-- **Jones–Landweber–Lien (1977) Core Reduction Equivalence (`jll77_nonempty_iff`):**
For every `3-CNF` formula `φ` with at least one clause (`0 < φ.clauses.length`),
`Satisfiable3SAT φ ↔ ¬ (jllNetNonempty φ).IsLive (jllM0Nonempty φ)`. -/
theorem jll77_nonempty_iff (φ : Formula3SAT) (hc : 0 < φ.clauses.length) :
    Satisfiable3SAT φ ↔ ¬ (jllNetNonempty φ).IsLive (jllM0Nonempty φ) := by
  have hv : 0 < φ.numVars := by
    have c0 : Clause3 φ.numVars := φ.clauses[0]'hc
    exact Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ c0.l1.var))
  rw [PetriNet.commoner_theorem_free_choice (jllNetNonempty_isFreeChoice φ)]
  unfold PetriNet.SatisfiesCommonerEffective
  push Not
  constructor
  · -- Forward (`Satisfiable3SAT φ → ∃ bad effective siphon S`)
    rintro ⟨a, ha⟩
    have hpick : ∀ j : Fin φ.clauses.length, ∃ k : Fin 3,
        a (clauseLit (φ.clauses[j.val]) k).var = (clauseLit (φ.clauses[j.val]) k).pos := by
      intro j
      exact (evalClause3_iff_exists_fin3 a _).mp (ha _ (List.getElem_mem j.isLt))
    choose kPick hkPick using hpick
    let S : Finset (JLLPlace φ.numVars φ.clauses.length) :=
      (Finset.univ.image Sum.inl) ∪ (Finset.univ.image fun j : Fin φ.clauses.length => Sum.inr (j, kPick j))
    refine ⟨S, ?_, ?_, ?_⟩
    · -- `(postset S).Nonempty`: `inl (⟨0, hv⟩, true) ∈ postset S`
      refine ⟨Sum.inl (⟨0, hv⟩, true), ((jllNetNonempty φ).mem_postset_iff S _).mpr ?_⟩
      refine ⟨Sum.inl ⟨0, hv⟩, ?_, by simp [jllNetNonempty]⟩
      simp [S]
    · -- `IsSiphon S`
      intro t ht
      obtain ⟨p, hpS, hppost⟩ := ((jllNetNonempty φ).mem_preset_iff S t).mp ht
      cases t with
      | inl ib =>
        rcases ib with ⟨i, b⟩
        refine ((jllNetNonempty φ).mem_postset_iff S _).mpr ⟨Sum.inl i, by simp [S], by simp [jllNetNonempty]⟩
      | inr j =>
        refine ((jllNetNonempty φ).mem_postset_iff S _).mpr ⟨Sum.inr (j, kPick j), ?_, ?_⟩
        · simp [S]
        · simp only [jllNetNonempty, Finset.mem_insert, Finset.mem_singleton]
          generalize kPick j = k
          fin_cases k <;> simp
    · -- No initially marked trap `Q ⊆ S`
      rintro Q hQS htrap ⟨p, hpQ, hpos⟩
      cases p with
      | inr jk => simp [jllM0Nonempty] at hpos
      | inl i =>
        let t : JLLTrans φ.numVars φ.clauses.length := Sum.inl (i, a i)
        have ht_post : t ∈ (jllNetNonempty φ).postset Q :=
          ((jllNetNonempty φ).mem_postset_iff Q t).mpr ⟨Sum.inl i, hpQ, by simp [jllNetNonempty, t]⟩
        obtain ⟨q, hqQ, hqpost⟩ := ((jllNetNonempty φ).mem_preset_iff Q t).mp (htrap ht_post)
        have hqS : q ∈ S := hQS hqQ
        cases q with
        | inl i' => simp [jllNetNonempty, jllFalsifiesPlace, t] at hqpost
        | inr jk =>
          rcases jk with ⟨j, k⟩
          simp only [jllNetNonempty, jllFalsifiesPlace, t, Finset.mem_filter, Finset.mem_univ,
            true_and] at hqpost
          simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hqS
          rcases hqS with ⟨_, h⟩ | ⟨j', hj'⟩
          · cases h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hj')
            have htrue := hkPick j'
            rw [hqpost.1, hqpost.2] at htrue
            cases ha_val : a i <;> simp [ha_val] at htrue
  · -- Backward (`∃ bad effective siphon S → Satisfiable3SAT φ`)
    rintro ⟨S, hpostS, hsiph, hnotrap⟩
    -- (1) `S` must contain some `Sum.inl i₀`
    have hex_var : ∃ i₀ : Fin φ.numVars, Sum.inl i₀ ∈ S := by
      obtain ⟨t, ht⟩ := hpostS
      obtain ⟨p, hpS, _⟩ := ((jllNetNonempty φ).mem_postset_iff S t).mp ht
      cases p with
      | inl i => exact ⟨i, hpS⟩
      | inr jk =>
        rcases jk with ⟨j, k⟩
        let l := clauseLit (φ.clauses[j.val]) k
        let t_in : JLLTrans φ.numVars φ.clauses.length := Sum.inl (l.var, !l.pos)
        have ht_in : t_in ∈ (jllNetNonempty φ).preset S := by
          refine ((jllNetNonempty φ).mem_preset_iff S t_in).mpr ⟨Sum.inr (j, k), hpS, ?_⟩
          simp [jllNetNonempty, jllFalsifiesPlace, t_in, l]
        obtain ⟨q, hqS, hqpre⟩ := ((jllNetNonempty φ).mem_postset_iff S t_in).mp (hsiph ht_in)
        simp only [jllNetNonempty, t_in, Finset.mem_singleton] at hqpre
        subst hqpre
        exact ⟨l.var, hqS⟩
    obtain ⟨i₀, hi₀S⟩ := hex_var
    -- (2) For every clause `j`, some occurrence `Sum.inr (j, k)` lies in `S`
    have hcl_hit : ∀ j : Fin φ.clauses.length, ∃ k : Fin 3, Sum.inr (j, k) ∈ S := by
      intro j
      have ht_in : Sum.inr j ∈ (jllNetNonempty φ).preset S :=
        ((jllNetNonempty φ).mem_preset_iff S (Sum.inr j)).mpr
          ⟨Sum.inl i₀, hi₀S, by simp [jllNetNonempty]⟩
      obtain ⟨q, hqS, hqpre⟩ := ((jllNetNonempty φ).mem_postset_iff S (Sum.inr j)).mp (hsiph ht_in)
      simp only [jllNetNonempty, Finset.mem_insert, Finset.mem_singleton] at hqpre
      rcases hqpre with rfl | rfl | rfl
      · exact ⟨0, hqS⟩
      · exact ⟨1, hqS⟩
      · exact ⟨2, hqS⟩
    -- (3) Whenever `Sum.inr (j, k) ∈ S` has variable `i`, `Sum.inl i ∈ S`
    have hocc_implies_var : ∀ (j : Fin φ.clauses.length) (k : Fin 3),
        Sum.inr (j, k) ∈ S → Sum.inl (clauseLit (φ.clauses[j.val]) k).var ∈ S := by
      intro j k hjkS
      let l := clauseLit (φ.clauses[j.val]) k
      let t_in : JLLTrans φ.numVars φ.clauses.length := Sum.inl (l.var, !l.pos)
      have ht_in : t_in ∈ (jllNetNonempty φ).preset S :=
        ((jllNetNonempty φ).mem_preset_iff S t_in).mpr
          ⟨Sum.inr (j, k), hjkS, by simp [jllNetNonempty, jllFalsifiesPlace, t_in, l]⟩
      obtain ⟨q, hqS, hqpre⟩ := ((jllNetNonempty φ).mem_postset_iff S t_in).mp (hsiph ht_in)
      simp only [jllNetNonempty, t_in, Finset.mem_singleton] at hqpre
      rwa [← hqpre]
    -- (4) No variable `i` can have BOTH a positive and a negative occurrence in `S`
    have hconsistent : ∀ (i : Fin φ.numVars)
        (j₁ : Fin φ.clauses.length) (k₁ : Fin 3) (j₂ : Fin φ.clauses.length) (k₂ : Fin 3),
        Sum.inr (j₁, k₁) ∈ S → clauseLit (φ.clauses[j₁.val]) k₁ = ⟨i, true⟩ →
        Sum.inr (j₂, k₂) ∈ S → clauseLit (φ.clauses[j₂.val]) k₂ = ⟨i, false⟩ → False := by
      intro i j₁ k₁ j₂ k₂ h1 hl1 h2 hl2
      have hiS : Sum.inl i ∈ S := by
        have h := hocc_implies_var j₁ k₁ h1
        rw [hl1] at h
        exact h
      -- Construct the initially marked trap `Q_cand := {Sum.inl i, Sum.inr (j₁, k₁), Sum.inr (j₂, k₂)} ⊆ S`!
      let Q_cand : Finset (JLLPlace φ.numVars φ.clauses.length) :=
        {Sum.inl i, Sum.inr (j₁, k₁), Sum.inr (j₂, k₂)}
      have hQsub : Q_cand ⊆ S := by
        intro q hq
        simp only [Q_cand, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact hiS
        · exact h1
        · exact h2
      have hQmark : PetriNet.IsMarked (jllM0Nonempty φ) Q_cand :=
        ⟨Sum.inl i, by simp [Q_cand], by simp [jllM0Nonempty]⟩
      have hQtrap : (jllNetNonempty φ).IsTrap Q_cand := by
        intro t ht
        obtain ⟨q, hqQ, hqpre⟩ := ((jllNetNonempty φ).mem_postset_iff Q_cand t).mp ht
        cases t with
        | inl ib =>
          rcases ib with ⟨i', b⟩
          simp only [jllNetNonempty, Finset.mem_singleton] at hqpre
          subst hqpre
          simp only [Q_cand, Finset.mem_insert, Finset.mem_singleton] at hqQ
          have hi' : i' = i := by
            rcases hqQ with h | h | h
            · exact Sum.inl.inj h
            · cases h
            · cases h
          subst hi'
          cases b
          · -- `b = false` falsifies positive literal `(i', true)` at `(j₁, k₁) ∈ Q_cand`!
            refine ((jllNetNonempty φ).mem_preset_iff Q_cand _).mpr ⟨Sum.inr (j₁, k₁), by simp [Q_cand], ?_⟩
            dsimp only [jllNetNonempty]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only [jllFalsifiesPlace]
            rw [hl1]
            simp
          · -- `b = true` falsifies negative literal `(i', false)` at `(j₂, k₂) ∈ Q_cand`!
            refine ((jllNetNonempty φ).mem_preset_iff Q_cand _).mpr ⟨Sum.inr (j₂, k₂), by simp [Q_cand], ?_⟩
            dsimp only [jllNetNonempty]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only [jllFalsifiesPlace]
            rw [hl2]
            simp
        | inr j =>
          -- Every clause transition `inr j` outputs to ALL `Sum.inl r`, in particular `Sum.inl i ∈ Q_cand`!
          refine ((jllNetNonempty φ).mem_preset_iff Q_cand _).mpr ⟨Sum.inl i, by simp [Q_cand], ?_⟩
          simp [jllNetNonempty]
      exact hnotrap Q_cand hQsub hQtrap hQmark
    -- (5) Define truth assignment `a i := true` iff some positive occurrence of `i` lies in `S`
    let a : Fin φ.numVars → Bool := fun i =>
      decide (∃ (j : Fin φ.clauses.length) (k : Fin 3),
        Sum.inr (j, k) ∈ S ∧ clauseLit (φ.clauses[j.val]) k = ⟨i, true⟩)
    refine ⟨a, fun cl hcl => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcl
    rw [evalClause3_iff_exists_fin3]
    obtain ⟨k, hkS⟩ := hcl_hit ⟨idx, hidx⟩
    refine ⟨k, ?_⟩
    rcases hldef : clauseLit (φ.clauses[idx]) k with ⟨v, p⟩
    cases p
    · -- `clauseLit = ⟨v, false⟩`: show `a v = false`
      simp only [a, decide_eq_false_iff_not]
      rintro ⟨j₁, k₁, h1, hl1⟩
      exact hconsistent v j₁ k₁ ⟨idx, hidx⟩ k h1 hl1 hkS hldef
    · -- `clauseLit = ⟨v, true⟩`: show `a v = true`
      simp only [a, decide_eq_true_eq]
      exact ⟨⟨idx, hidx⟩, k, hkS, hldef⟩

/-- Concrete finite-index instance of **Free-Choice Petri Net Non-Liveness** (`[MS3]`):
`numPlaces` places (`Fin numPlaces`), `numTrans` transitions (`Fin numTrans`), `{0, 1}` presets
and postsets, initial marking `M₀ : Fin numPlaces → ℕ`, and proof that the net is Free-Choice. -/
structure FCNetInst where
  -- Number of places `n`.
  numPlaces : ℕ
  -- Number of transitions `m`.
  numTrans : ℕ
  -- The underlying ordinary Petri net on `Fin numPlaces` and `Fin numTrans`.
  net : PetriNet (Fin numPlaces) (Fin numTrans)
  -- Initial marking `M₀ : Fin numPlaces → ℕ`.
  init : Marking (Fin numPlaces)
  -- Proof that `net` satisfies the Free-Choice property.
  hfc : net.IsFreeChoice

/-- Decision predicate for Free-Choice Petri Net Non-Liveness (`[MS3]`). -/
def FCNonLiveYes (inst : FCNetInst) : Prop :=
  ¬ inst.net.IsLive inst.init

/-- `NumberProblem` packaging for Free-Choice Petri Net Non-Liveness (`bitLen` measures total
places + transitions + initial tokens; `maxVal` is max initial token count). -/
def fcNonLiveProblem : NumberProblem FCNetInst where
  Yes := FCNonLiveYes
  bitLen inst := inst.numPlaces + inst.numTrans + (∑ p : Fin inst.numPlaces, inst.init p) + 1
  maxVal inst := (Finset.univ.sup inst.init) + 1

/-- Reindex a `PetriNet` along equivalences of its place and transition sets. -/
def reindexPetriNet {P₁ P₂ T₁ T₂ : Type*}
    [Fintype P₁] [Fintype P₂] [Fintype T₁] [Fintype T₂]
    [DecidableEq P₁] [DecidableEq P₂] [DecidableEq T₁] [DecidableEq T₂]
    (eP : P₁ ≃ P₂) (eT : T₁ ≃ T₂) (N : PetriNet P₁ T₁) : PetriNet P₂ T₂ where
  pre := fun t => (N.pre (eT.symm t)).map eP.toEmbedding
  post := fun t => (N.post (eT.symm t)).map eP.toEmbedding

/-- Reindexing preserves `IsFreeChoice`. -/
theorem reindexPetriNet_isFreeChoice {P₁ P₂ T₁ T₂ : Type*}
    [Fintype P₁] [Fintype P₂] [Fintype T₁] [Fintype T₂]
    [DecidableEq P₁] [DecidableEq P₂] [DecidableEq T₁] [DecidableEq T₂]
    (eP : P₁ ≃ P₂) (eT : T₁ ≃ T₂) {N : PetriNet P₁ T₁} (hfc : N.IsFreeChoice) :
    (reindexPetriNet eP eT N).IsFreeChoice := by
  intro t₁ t₂ p hp₁ hp₂ hne
  simp only [reindexPetriNet, Finset.mem_map, Equiv.coe_toEmbedding] at hp₁ hp₂
  rcases hp₁ with ⟨p₁, hp₁', rfl⟩
  rcases hp₂ with ⟨p₂, hp₂', heq⟩
  have hp12 : p₂ = p₁ := eP.injective heq
  subst hp12
  have hne' : eT.symm t₁ ≠ eT.symm t₂ := fun h => hne (eT.symm.injective h)
  obtain ⟨h1, h2⟩ := hfc (eT.symm t₁) (eT.symm t₂) p₂ hp₁' hp₂' hne'
  simp [reindexPetriNet, h1, h2]

/-- Reindexing preserves `Enabled`, `fire`, `Firable`, `Reachable`, and `IsLive`. -/
theorem reindexPetriNet_isLive_iff {P₁ P₂ T₁ T₂ : Type*}
    [Fintype P₁] [Fintype P₂] [Fintype T₁] [Fintype T₂]
    [DecidableEq P₁] [DecidableEq P₂] [DecidableEq T₁] [DecidableEq T₂]
    (eP : P₁ ≃ P₂) (eT : T₁ ≃ T₂) (N : PetriNet P₁ T₁) (M₀ : Marking P₁) :
    (reindexPetriNet eP eT N).IsLive (fun p => M₀ (eP.symm p)) ↔ N.IsLive M₀ := by
  let N₂ := reindexPetriNet eP eT N
  have hen_iff : ∀ (t : T₁) (M : Marking P₁),
      N₂.Enabled (eT t) (fun p => M (eP.symm p)) ↔ N.Enabled t M := by
    intro t M
    simp only [PetriNet.Enabled, N₂, reindexPetriNet, Finset.mem_map, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply]
    constructor
    · intro h p hp; simpa using h (eP p) ⟨p, hp, rfl⟩
    · rintro h p ⟨q, hq, rfl⟩; simpa using h q hq
  have hfire : ∀ (t : T₁) (M : Marking P₁),
      N₂.fire (eT t) (fun p => M (eP.symm p)) = fun p => N.fire t M (eP.symm p) := by
    intro t M
    funext p
    have hpre : p ∈ N₂.pre (eT t) ↔ eP.symm p ∈ N.pre t := by
      simp [N₂, reindexPetriNet]
    have hpost : p ∈ N₂.post (eT t) ↔ eP.symm p ∈ N.post t := by
      simp [N₂, reindexPetriNet]
    simp only [PetriNet.fire, hpre, hpost]
  have hfir_fwd : ∀ {Ma Mb : Marking P₁} {σ : List T₁},
      N.Firable Ma σ Mb →
      N₂.Firable (fun p => Ma (eP.symm p)) (σ.map eT) (fun p => Mb (eP.symm p)) := by
    intro Ma Mb σ h
    induction h with
    | nil _ => exact PetriNet.Firable.nil _
    | @cons Ma' Mb' t σ hen _ ih =>
      simp only [List.map_cons]
      refine PetriNet.Firable.cons ((hen_iff t Ma').mpr hen) ?_
      rw [hfire t Ma']
      exact ih
  have hfir_bwd : ∀ {Ma₂ Mb₂ : Marking P₂} {σ₂ : List T₂},
      N₂.Firable Ma₂ σ₂ Mb₂ →
      N.Firable (fun p => Ma₂ (eP p)) (σ₂.map eT.symm) (fun p => Mb₂ (eP p)) := by
    intro Ma₂ Mb₂ σ₂ h
    induction h with
    | nil _ => exact PetriNet.Firable.nil _
    | @cons Ma₂' Mb₂' t₂ σ₂ hen _ ih =>
      simp only [List.map_cons]
      have hen₁ : N.Enabled (eT.symm t₂) (fun p => Ma₂' (eP p)) := by
        have h1 : (fun p => (fun q => Ma₂' (eP q)) (eP.symm p)) = Ma₂' := by funext p; simp
        have h2 : eT (eT.symm t₂) = t₂ := eT.apply_symm_apply t₂
        exact (hen_iff (eT.symm t₂) (fun q => Ma₂' (eP q))).mp (by rwa [h1, h2])
      refine PetriNet.Firable.cons hen₁ ?_
      have hf : (fun p => N₂.fire t₂ Ma₂' (eP p)) = N.fire (eT.symm t₂) (fun q => Ma₂' (eP q)) := by
        have h1 : (fun p => (fun q => Ma₂' (eP q)) (eP.symm p)) = Ma₂' := by funext p; simp
        have h2 := hfire (eT.symm t₂) (fun q => Ma₂' (eP q))
        rw [eT.apply_symm_apply t₂, h1] at h2
        funext p
        have := congrFun h2 (eP p)
        simpa using this
      rwa [← hf]
  constructor
  · intro hlive₂ M ⟨σ, hσ⟩ t
    obtain ⟨M₂', ⟨σ₂, hσ₂⟩, hent₂⟩ := hlive₂ (fun p => M (eP.symm p)) ⟨σ.map eT, hfir_fwd hσ⟩ (eT t)
    refine ⟨fun p => M₂' (eP p), ⟨σ₂.map eT.symm, ?_⟩, ?_⟩
    · have h1 := hfir_bwd hσ₂
      simpa using h1
    · have h1 : (fun p => (fun q => M₂' (eP q)) (eP.symm p)) = M₂' := by funext p; simp
      exact (hen_iff t (fun q => M₂' (eP q))).mp (by rwa [h1])
  · intro hlive₁ M₂ ⟨σ₂, hσ₂⟩ t₂
    have h1 := hfir_bwd hσ₂
    have h0 : (fun p => M₀ (eP.symm (eP p))) = M₀ := by funext p; simp
    rw [h0] at h1
    obtain ⟨M₁', ⟨σ₁, hσ₁⟩, hent₁⟩ := hlive₁ (fun p => M₂ (eP p)) ⟨σ₂.map eT.symm, h1⟩ (eT.symm t₂)
    refine ⟨fun p => M₁' (eP.symm p), ⟨σ₁.map eT, ?_⟩, ?_⟩
    · have h2 := hfir_fwd hσ₁
      have h3 : (fun p => M₂ (eP (eP.symm p))) = M₂ := by funext p; simp
      rwa [h3] at h2
    · have h4 := (hen_iff (eT.symm t₂) M₁').mpr hent₁
      rwa [eT.apply_symm_apply t₂] at h4

/-- Canonical explicit equivalence `JLLPlace v c ≃ Fin (v + 3 * c)`. -/
def jllPlaceEquiv (v c : ℕ) : JLLPlace v c ≃ Fin (v + 3 * c) :=
  (Equiv.sumCongr (Equiv.refl (Fin v))
    ((Equiv.prodComm (Fin c) (Fin 3)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Explicit equivalence `Bool ≃ Fin 2`. -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical explicit equivalence `JLLTrans v c ≃ Fin (2 * v + c)`. -/
def jllTransEquiv (v c : ℕ) : JLLTrans v c ≃ Fin (2 * v + c) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl (Fin v)) boolEquivFin2).trans
      ((Equiv.prodComm (Fin v) (Fin 2)).trans finProdFinEquiv))
    (Equiv.refl (Fin c))).trans finSumFinEquiv

/-- Fixed 1-place, 1-transition dead Free-Choice net used for the trivial empty-clause `3-SAT`
instance (`φ.clauses = []`, which is always satisfiable). -/
def trivialDeadFCInst : FCNetInst where
  numPlaces := 1
  numTrans := 1
  net := { pre := fun _ => {0}, post := fun _ => ∅ }
  init := fun _ => 0
  hfc := fun t₁ t₂ _ _ _ hne => absurd (Subsingleton.elim t₁ t₂) hne

/-- `trivialDeadFCInst` is non-live. -/
theorem trivialDeadFCInst_nonLive : FCNonLiveYes trivialDeadFCInst := by
  intro hlive
  unfold trivialDeadFCInst at hlive
  dsimp only at hlive
  obtain ⟨M', ⟨σ, hσ⟩, hen⟩ := hlive _ (PetriNet.reachable_refl _ _) 0
  cases hσ with
  | nil =>
    have h0 : 1 ≤ (0 : ℕ) := hen 0 (by simp)
    omega
  | @cons _ _ t _ hent _ =>
    have h0 : 1 ≤ (0 : ℕ) := hent 0 (by simp)
    omega

/-- **Complete Polynomial-Time Reduction `reduce3SATToFCNonLive` (`3-SAT ≤_p FC-NonLive`):**
Compiles any `Formula3SAT` `φ` into a concrete `FCNetInst` with `≤ 3 · φ.size` places,
`≤ 2 · φ.size` transitions, and `maxVal ≤ 2`. -/
def reduce3SATToFCNonLive (φ : Formula3SAT) : FCNetInst :=
  if φ.clauses.length = 0 then
    trivialDeadFCInst
  else
    { numPlaces := φ.numVars + 3 * φ.clauses.length
      numTrans := 2 * φ.numVars + φ.clauses.length
      net := reindexPetriNet (jllPlaceEquiv φ.numVars φ.clauses.length)
               (jllTransEquiv φ.numVars φ.clauses.length) (jllNetNonempty φ)
      init := fun p => jllM0Nonempty φ ((jllPlaceEquiv φ.numVars φ.clauses.length).symm p)
      hfc := reindexPetriNet_isFreeChoice _ _ (jllNetNonempty_isFreeChoice φ) }

/-- **Exact Reduction Correctness (`jll77_3sat_to_fcNonLive_iff`):**
For every `3-CNF` formula `φ`, `Satisfiable3SAT φ ↔ FCNonLiveYes (reduce3SATToFCNonLive φ)`. -/
theorem jll77_3sat_to_fcNonLive_iff (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ FCNonLiveYes (reduce3SATToFCNonLive φ) := by
  unfold reduce3SATToFCNonLive
  split_ifs with h0
  · constructor
    · intro _; exact trivialDeadFCInst_nonLive
    · intro _
      refine ⟨fun _ => false, fun cl hcl => ?_⟩
      have : φ.clauses = [] := List.eq_nil_of_length_eq_zero h0
      rw [this] at hcl
      simp at hcl
  · have hc : 0 < φ.clauses.length := Nat.pos_of_ne_zero h0
    unfold FCNonLiveYes
    rw [reindexPetriNet_isLive_iff]
    exact jll77_nonempty_iff φ hc

/-- Linear size and constant magnitude (`maxVal ≤ 2`) bounds for `reduce3SATToFCNonLive φ`. -/
theorem jll77_reduction_linear_bounds (φ : Formula3SAT) :
    fcNonLiveProblem.bitLen (reduce3SATToFCNonLive φ) ≤ 7 * threeSATProblem.bitLen φ ∧
    fcNonLiveProblem.maxVal (reduce3SATToFCNonLive φ) ≤ 2 := by
  unfold reduce3SATToFCNonLive fcNonLiveProblem threeSATProblem Formula3SAT.size
  split_ifs with h0
  · change (1 + 1 + (∑ _p : Fin 1, (0 : ℕ)) + 1 ≤ 7 * (φ.numVars + φ.clauses.length + 1)) ∧
      ((Finset.univ.sup fun _ : Fin 1 => (0 : ℕ)) + 1 ≤ 2)
    have hsup0 : (Finset.univ.sup fun _ : Fin 1 => (0 : ℕ)) ≤ 1 :=
      Finset.sup_le fun _ _ => Nat.zero_le 1
    simp only [Finset.sum_const_zero]
    omega
  · simp only
    have hinit_le : ∀ p : Fin (φ.numVars + 3 * φ.clauses.length),
        jllM0Nonempty φ ((jllPlaceEquiv φ.numVars φ.clauses.length).symm p) ≤ 1 := by
      intro p
      cases (jllPlaceEquiv φ.numVars φ.clauses.length).symm p <;> simp [jllM0Nonempty]
    have hsum_le : (∑ p : Fin (φ.numVars + 3 * φ.clauses.length),
        jllM0Nonempty φ ((jllPlaceEquiv φ.numVars φ.clauses.length).symm p)) ≤
        φ.numVars + 3 * φ.clauses.length := by
      calc ∑ p : Fin (φ.numVars + 3 * φ.clauses.length),
              jllM0Nonempty φ ((jllPlaceEquiv φ.numVars φ.clauses.length).symm p)
          ≤ ∑ _p : Fin (φ.numVars + 3 * φ.clauses.length), 1 :=
            Finset.sum_le_sum fun p _ => hinit_le p
        _ = φ.numVars + 3 * φ.clauses.length := by simp
    have hsup_le : Finset.univ.sup (fun p : Fin (φ.numVars + 3 * φ.clauses.length) =>
        jllM0Nonempty φ ((jllPlaceEquiv φ.numVars φ.clauses.length).symm p)) ≤ 1 :=
      Finset.sup_le fun p _ => hinit_le p
    constructor <;> omega

/-- **Strong `NP`-Hardness of Free-Choice Petri Net Non-Liveness (`jll77_fcNonLive_isStronglyNPHard`):**
In any computational model `M : CompModel` in which `reduce3SATToFCNonLive` is polynomial-time
computable, `fcNonLiveProblem` is strongly `NP`-hard (and hence `NP`-hard) relative to `3-SAT`. -/
theorem jll77_fcNonLive_isStronglyNPHard (M : CompModel) (tb : Poly)
    (hcomp : M.Computes reduce3SATToFCNonLive (fun φ => tb.eval (threeSATProblem.bitLen φ))) :
    IsStronglyNPHard M threeSATProblem fcNonLiveProblem ∧
    IsNPHard M threeSATProblem fcNonLiveProblem := by
  let r : PolyReduces M threeSATProblem fcNonLiveProblem :=
    { map := reduce3SATToFCNonLive
      timeBound := tb
      sizeBound := Poly.const 7 |>.mul Poly.idBound
      computes := hcomp
      len_le := fun φ => by
        have hb := (jll77_reduction_linear_bounds φ).1
        have hev : ((Poly.const 7).mul Poly.idBound).eval (threeSATProblem.bitLen φ) =
            7 * (threeSATProblem.bitLen φ + 1) := by
          simp [Poly.eval, Poly.const, Poly.idBound, Poly.mul]
        omega
      iff_yes := jll77_3sat_to_fcNonLive_iff }
  have hs : IsStronglyNPHard M threeSATProblem fcNonLiveProblem :=
    isStronglyNPHard_of_polyVal_reduction r (Poly.const 2) fun φ => by
      simpa [Poly.eval, Poly.const] using (jll77_reduction_linear_bounds φ).2
  exact ⟨hs, isNPHard_of_isStronglyNPHard hs⟩

end JLL77Reduction

/-! ## Section 6: Master Synthesis Theorem -/

/-- **Master Synthesis for Jones–Landweber–Lien (1977) & Murata (1989):**
Packages:
1. General deadlock-freedom from Commoner's condition without Free-Choice;
2. Commoner's exact siphon-trap liveness equivalence for Free-Choice Petri nets;
3. Exact polynomial-time siphon-trap `NP` certificate verifier (`verifyNonLiveSiphon`);
4. The concrete 4-place non-Free-Choice deadlock-free non-live guard witness (`guardNet4`);
5. Exact linear-size `3-SAT ≤_p FC-NonLive` reduction with constant `maxVal ≤ 2`. -/
theorem jll77_murata89_free_choice_nonliveness_main :
    (∀ {P T : Type} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T] [Nonempty T]
        (N : PetriNet P T) (M₀ : Marking P),
      N.SatisfiesCommonerEffective M₀ → N.IsDeadlockFree M₀) ∧
    (∀ {P T : Type} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]
        (N : PetriNet P T) (M₀ : Marking P),
      N.IsFreeChoice → (N.IsLive M₀ ↔ N.SatisfiesCommonerEffective M₀)) ∧
    (∀ {P T : Type} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]
        (N : PetriNet P T) (M₀ : Marking P),
      N.IsFreeChoice → (¬ N.IsLive M₀ ↔ ∃ S : Finset P, N.verifyNonLiveSiphon M₀ S = true)) ∧
    (¬ guardNet4.IsFreeChoice ∧ guardNet4.SatisfiesCommoner guardM0 ∧
      guardNet4.IsDeadlockFree guardM0 ∧ ¬ guardNet4.IsLive guardM0) ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ FCNonLiveYes (reduce3SATToFCNonLive φ)) ∧
      fcNonLiveProblem.bitLen (reduce3SATToFCNonLive φ) ≤ 7 * threeSATProblem.bitLen φ ∧
      fcNonLiveProblem.maxVal (reduce3SATToFCNonLive φ) ≤ 2) :=
  ⟨fun _ _ hc => PetriNet.commoner_implies_deadlock_free hc,
   fun _ _ hfc => PetriNet.commoner_theorem_free_choice hfc,
   fun _ _ hfc => PetriNet.fcNonLive_verifier_iff hfc,
   ⟨guardNet4_not_freeChoice, guardNet4_satisfiesCommoner,
    guardNet4_deadlockFree, guardNet4_t4_fires_then_dies.2⟩,
   fun φ => ⟨jll77_3sat_to_fcNonLive_iff φ, (jll77_reduction_linear_bounds φ).1,
     (jll77_reduction_linear_bounds φ).2⟩⟩

end PNP.JLL77FreeChoicePetriNonLivenessCore
