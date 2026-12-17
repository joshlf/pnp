/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LombardyS22QuotientTheorem
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Nat.Log

/-!
# Domain Split, Predecessor Class Split, and Fast Predecessor Class Split Algorithms
(Lombardy & Sakarovitch 2022)

This module formalizes Sections 5–7 of Sylvain Lombardy and Jacques Sakarovitch,
*"Morphisms and Minimisation of Weighted Automata"*, *Fundamenta Informaticae*
186(1-4):195–218, 2022 (`doi:10.46298/fi.8870`; `arXiv:2112.09387v5`). It builds on the
weighted-automaton core `PNP.LombardyS22WeightedCore` and on the coarsest-congruence and
protoalgorithm results of `PNP.LombardyS22QuotientTheorem`, and works over an arbitrary
`[Semiring K]` with decidable equality. Every algorithm runs on the augmented automaton `Ã`
from the initial partition `P₀ = {{i}, Q, {t}}`, and is modelled as a nondeterministic
transition system (`StepRun`), so each theorem covers every popping order, processing order,
and choice among largest parts.

## Main Results

1. **Definition 6.1, Lemma 6.2, Example 6.3 (Section A1):** simplifiable signatures
   (`HasSimplifiableSignatures`); they hold for every automaton over an additively cancellative
   semiring (`lemma6_2_of_isLeftCancelAdd`) and for every deterministic automaton over any
   semiring (`lemma6_2_of_isDeterministic`), and fail for the nondeterministic Boolean
   automaton `𝒜₂` (`autA2_not_hasSimplifiableSignatures`).
2. **Weak sort (Section 5.1, Section A2):** `weakSort` is a permutation of its input that
   groups equal keys contiguously (`weakSort_perm`, `weakSort_weaklySorted`).
3. **Example automata (Sections 2 and 7, Section A3):** `𝒜₁` with its coarsest congruence
   `{{p}, {q, r}}`, the Fibonacci circuit automata `ℱ_k`, and the Railroad automata, whose
   coarsest congruence is the pair partition (`railroadPairs_eq_coarsestCongruence`).
4. **Algorithms (Sections B1–B6):** PCSA and FPCSA share one step relation parameterized by
   an omission policy (`PolicyStep`, `pcsaStep`, `fpcsaStep`); DSA is round based
   (`dsaStep`). Their correctness rests on invariants recording refinement of `P₀`,
   coarseness relative to every congruence below `P₀` (Proposition 4.2), queue coverage of
   unstable classes, extraction counts, and work.
5. **Theorem 5.1 (Section C2):** DSA and PCSA terminate; every terminal run ends at the lift
   of the coarsest congruence of `A`; each state is processed at most `|Q|` times, DSA uses at
   most `|Q|` rounds, and the work is at most `|Q| · ∑ₚ (deg(p) + 1)` (`theorem5_1`).
6. **Theorem 6.4 (Section C3):** for every automaton, each state is extracted at most
   `1 + ⌊log₂ |Q|⌋` times by FPCSA (`theorem6_4_fpcsa_bounds`); with simplifiable signatures,
   every terminal FPCSA run ends at the lift of the coarsest congruence (`theorem6_4`). The
   correctness proof follows the split history: every class is generated from stable sets and
   queued splitters by disjoint unions and differences, and simplifiability makes every
   generated set stable.
7. **Negative controls (Section D):** a six-state nondeterministic Boolean automaton on which
   a kernel-checked FPCSA run ends at a partition that is not a congruence
   (`nfa6_fpcsa_incorrect`), so the hypothesis of Theorem 6.4 cannot be dropped; and a
   two-state `ℤ`-automaton showing that the initial queue must contain `Q` even when
   signatures are simplifiable (`zOmit_initial_queue_needs_Q`).
8. **Theorem 6.4 on the examples (Section E):** FPCSA computes the minimal quotients of
   `ℱ_k`, of the Railroad automata, and of `𝒜₁`, with logarithmic extraction bounds
   (`fibAut_fpcsa`, `railroad_fpcsa`, `autA1_fpcsa`).

The negative-control computations use `decide +kernel`, so they are checked by the kernel
rather than by compiled evaluation. Running times are modelled by the work counters of the transition
systems; this module proves no machine runtime theorem.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.LombardyS22

/-! ## Section A1: Simplifiable Signatures (Definition 6.1, Lemma 6.2, Example 6.3) -/

section SimplifiableSignatures

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- **Definition 6.1:** an automaton has *simplifiable signatures* if, for every subset `D` of
`Q`, every subset `C ⊆ D`, and every pair of states `p, q`, equal signatures with respect to `D`
and to `C` force equal signatures with respect to `D \ C`. -/
def HasSimplifiableSignatures (A : KAutomaton K α Q) : Prop :=
  ∀ (p q : Q) (C D : Finset Q), C ⊆ D → sig A p D = sig A q D → sig A p C = sig A q C →
    sig A p (D \ C) = sig A q (D \ C)

/-- **k-way peeling (Section 6.2):** with simplifiable signatures, if `p` and `q` agree on `D`
and on every member of a pairwise-disjoint family `𝒞` of subsets of `D`, then they agree on
the remainder `D \ ⋃ 𝒞`. This is the binary Definition 6.1 applied once per member of `𝒞`. -/
theorem sig_sdiff_biUnion_eq {A : KAutomaton K α Q} (hA : HasSimplifiableSignatures A)
    {p q : Q} {D : Finset Q} (𝒞 : Finset (Finset Q))
    (hdisj : (𝒞 : Set (Finset Q)).PairwiseDisjoint id) (hsub : ∀ C ∈ 𝒞, C ⊆ D)
    (hC : ∀ C ∈ 𝒞, sig A p C = sig A q C) (hD : sig A p D = sig A q D) :
    sig A p (D \ 𝒞.biUnion id) = sig A q (D \ 𝒞.biUnion id) := by
  induction 𝒞 using Finset.induction with
  | empty => simpa using hD
  | @insert C 𝒞 hC𝒞 ih =>
      have hdisj' : (𝒞 : Set (Finset Q)).PairwiseDisjoint id :=
        hdisj.subset (by simp [Set.subset_insert])
      have ih' := ih hdisj' (fun C' h => hsub C' (Finset.mem_insert_of_mem h))
        (fun C' h => hC C' (Finset.mem_insert_of_mem h))
      have hCsub : C ⊆ D \ 𝒞.biUnion id := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_biUnion]
        refine ⟨hsub C (Finset.mem_insert_self C 𝒞) hx, ?_⟩
        rintro ⟨C', hC', hxC'⟩
        have hne : C ≠ C' := fun h => hC𝒞 (h ▸ hC')
        have hdj : Disjoint C C' :=
          hdisj (by simp) (by simp [hC']) hne
        exact Finset.disjoint_left.mp hdj hx hxC'
      have key := hA p q C _ hCsub ih' (hC C (Finset.mem_insert_self C 𝒞))
      have hset : D \ (insert C 𝒞).biUnion id = (D \ 𝒞.biUnion id) \ C := by
        rw [Finset.biUnion_insert, sdiff_sdiff_left, Finset.union_comm]
        rfl
      rw [hset]
      exact key

/-- **Lemma 6.2 (cancellative case):** if the additive monoid of `K` is cancellative, then
every `K`-automaton has simplifiable signatures. -/
theorem lemma6_2_of_isLeftCancelAdd [IsLeftCancelAdd K] (A : KAutomaton K α Q) :
    HasSimplifiableSignatures A := by
  intro p q C D hCD hD hC
  funext a
  have hp := congrFun (sig_sdiff_add A p hCD) a
  have hq := congrFun (sig_sdiff_add A q hCD) a
  simp only [Pi.add_apply] at hp hq
  have h : sig A p C a + sig A p (D \ C) a = sig A p C a + sig A q (D \ C) a := by
    rw [add_comm, hp, congrFun hD a, ← hq, add_comm, congrFun hC a]
  exact add_left_cancel h

/-- A `K`-automaton is *deterministic* (sequential) if for every state `p` and letter `a` there
is at most one state `q` with a nonzero transition `E(p, a, q)`. -/
def IsDeterministic (A : KAutomaton K α Q) : Prop :=
  ∀ (p : Q) (a : α) (q q' : Q), A.trans p a q ≠ 0 → A.trans p a q' ≠ 0 → q = q'

/-- In a deterministic automaton, a signature at a letter `a` is concentrated on the unique
`a`-successor `r` of `p`. -/
theorem sig_eq_ite_of_unique {A : KAutomaton K α Q} {p : Q} {a : α} {r : Q}
    (hr : ∀ r', r' ≠ r → A.trans p a r' = 0) (X : Finset Q) :
    sig A p X a = if r ∈ X then A.trans p a r else 0 := by
  rw [sig_apply]
  have h : ∀ q ∈ X, A.trans p a q = if r = q then A.trans p a r else 0 := by
    intro q _
    by_cases hq : r = q
    · subst hq; simp
    · simp only [hq, ↓reduceIte]; exact hr q (Ne.symm hq)
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]

/-- **Lemma 6.2 (deterministic formula):** in a deterministic automaton, `sig[p, D \ C](a)` is
`sig[p, D](a)` if `sig[p, C](a) = 0` and `0` otherwise. The paper states it for `C ⊆ D`; the
inclusion is not needed. -/
theorem lemma6_2_deterministic_formula [DecidableEq K] {A : KAutomaton K α Q}
    (hA : IsDeterministic A) (p : Q) (C D : Finset Q) (a : α) :
    sig A p (D \ C) a = if sig A p C a = 0 then sig A p D a else 0 := by
  by_cases hex : ∃ r, A.trans p a r ≠ 0
  · obtain ⟨r, hr⟩ := hex
    have huniq : ∀ r', r' ≠ r → A.trans p a r' = 0 := by
      intro r' hne
      by_contra h
      exact hne (hA p a r' r h hr)
    rw [sig_eq_ite_of_unique huniq, sig_eq_ite_of_unique huniq, sig_eq_ite_of_unique huniq]
    by_cases hrC : r ∈ C
    · simp [hrC, hr]
    · by_cases hrD : r ∈ D <;> simp [hrC, hrD]
  · simp only [not_exists, not_not] at hex
    have hz : ∀ X : Finset Q, sig A p X a = 0 := fun X => by
      rw [sig_apply]; exact Finset.sum_eq_zero fun q _ => hex q
    simp [hz]

/-- **Lemma 6.2 (deterministic case):** every deterministic `K`-automaton has simplifiable
signatures, over an arbitrary semiring `K`. -/
theorem lemma6_2_of_isDeterministic {A : KAutomaton K α Q} (hA : IsDeterministic A) :
    HasSimplifiableSignatures A := by
  classical
  intro p q C D _ hD hC
  funext a
  rw [lemma6_2_deterministic_formula hA p C D a, lemma6_2_deterministic_formula hA q C D a,
    congrFun hD a, congrFun hC a]

end SimplifiableSignatures

/-- Lemma 6.2 instantiated over the Boolean semiring: deterministic Boolean automata have
simplifiable signatures. -/
theorem lemma6_2_boolWeight_deterministic {α Q : Type} [Fintype Q] [DecidableEq Q]
    {A : KAutomaton BoolWeight α Q} (hA : IsDeterministic A) : HasSimplifiableSignatures A :=
  lemma6_2_of_isDeterministic hA

/-- Lemma 6.2 instantiated over `ZMod 6`: deterministic `ZMod 6`-automata have simplifiable
signatures, regardless of zero divisors. -/
theorem lemma6_2_zmod6_deterministic {α Q : Type} [Fintype Q] [DecidableEq Q]
    {A : KAutomaton (ZMod 6) α Q} (hA : IsDeterministic A) : HasSimplifiableSignatures A :=
  lemma6_2_of_isDeterministic hA

/-- Boolean addition is not cancellative: `1 + 1 = 1 + 0` while `1 ≠ 0`. -/
theorem boolWeight_not_isLeftCancelAdd : ¬ IsLeftCancelAdd BoolWeight := by
  intro h
  have h1 : (1 : BoolWeight) + 1 = 1 + 0 := BoolWeight.ext rfl
  have h2 : (1 : BoolWeight) = 0 := add_left_cancel h1
  exact absurd (congrArg BoolWeight.val h2) (by decide)

/-- `ZMod 6` has zero divisors: `2 * 3 = 0` with `2 ≠ 0` and `3 ≠ 0`. -/
theorem zmod6_zero_divisors : (2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 := by
  decide

/-- **Example 6.3:** the nondeterministic Boolean automaton `𝒜₂` (Figure 3) with states
`p = 0`, `q = 1`, `r = 2`, `s = 3` and letters `a = 0`, `b = 1`; transitions `p -a-> r`,
`r -a-> p`, `p -a-> s`, `q -a-> s`, `s -b-> q`; initial `p`; final `r` and `s`. -/
def autA2 : KAutomaton BoolWeight (Fin 2) (Fin 4) where
  init q := ⟨decide (q = 0)⟩
  trans p a q := ⟨decide ((p, a, q) = (0, 0, 2) ∨ (p, a, q) = (2, 0, 0) ∨ (p, a, q) = (0, 0, 3) ∨
    (p, a, q) = (1, 0, 3) ∨ (p, a, q) = (3, 1, 1))⟩
  final q := ⟨decide (q = 2 ∨ q = 3)⟩

/-- Example 6.3: `sig[p, {r, s}] = sig[q, {r, s}]`. -/
theorem autA2_sig_rs : sig autA2 0 {2, 3} = sig autA2 1 {2, 3} := by
  decide

/-- Example 6.3: `sig[p, {s}] = sig[q, {s}]`. -/
theorem autA2_sig_s : sig autA2 0 {3} = sig autA2 1 {3} := by
  decide

/-- Example 6.3: `sig[p, {r}] ≠ sig[q, {r}]`. -/
theorem autA2_sig_r_ne : sig autA2 0 {2} ≠ sig autA2 1 {2} := by
  decide

/-- **Example 6.3:** `𝒜₂` does not have simplifiable signatures. -/
theorem autA2_not_hasSimplifiableSignatures : ¬ HasSimplifiableSignatures autA2 := by
  intro h
  have key := h 0 1 {3} {2, 3} (by decide) autA2_sig_rs autA2_sig_s
  have hset : ({2, 3} : Finset (Fin 4)) \ {3} = {2} := by decide
  rw [hset] at key
  exact autA2_sig_r_ne key

/-- `𝒜₂` is not deterministic: `p` has two `a`-successors `r` and `s`. -/
theorem autA2_not_isDeterministic : ¬ IsDeterministic autA2 := by
  intro h
  exact absurd (h 0 0 2 3 (by decide) (by decide)) (by decide)

/-! ## Section A2: The Weak Sort (Section 5.1) -/

section WeakSort

/-- **Weakly sorted list (Section 5.1):** elements with equal `f`-values are contiguous in `l`:
whenever `x, y, z` occur in this order in `l` and `f x = f z`, then also `f y = f x`. -/
def WeaklySorted {X Y : Type} (f : X → Y) (l : List X) : Prop :=
  ∀ x y z, [x, y, z].Sublist l → f x = f z → f y = f x

/-- **Weak sort (Section 5.1):** gather the elements of `l` by `f`-value, taking the values in
order of first occurrence; elements with the same value keep their relative order. -/
def weakSort {X Y : Type} [DecidableEq Y] (f : X → Y) (l : List X) : List X :=
  ((l.map f).dedup).flatMap (fun k => l.filter (fun x => decide (f x = k)))

/-- The groups of the weak sort: one block per distinct `f`-value occurring in `l`. -/
def weakSortGroups {X Y : Type} [DecidableEq Y] (f : X → Y) (l : List X) : List (List X) :=
  ((l.map f).dedup).map (fun k => l.filter (fun x => decide (f x = k)))

/-- Concatenating the `f`-filters of `l` over a duplicate-free key list covering every
`f`-value of `l` yields a permutation of `l`. -/
theorem perm_flatMap_filter {X Y : Type} [DecidableEq Y] (f : X → Y) :
    ∀ (ks : List Y) (l : List X), ks.Nodup → (∀ x ∈ l, f x ∈ ks) →
      (ks.flatMap fun k => l.filter (fun x => decide (f x = k))).Perm l
  | [], l, _, hl => by
      have hnil : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        simpa using hl x hx
      subst hnil
      simp
  | k :: ks, l, hnd, hl => by
      rw [List.flatMap_cons]
      have hk : k ∉ ks := (List.nodup_cons.mp hnd).1
      have hrest : (ks.flatMap fun k' => l.filter (fun x => decide (f x = k'))) =
          ks.flatMap fun k' =>
            (l.filter (fun x => !decide (f x = k))).filter (fun x => decide (f x = k')) := by
        refine List.flatMap_congr fun k' hk' => ?_
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases hx : f x = k'
        · have hne : k' ≠ k := fun h => hk (h ▸ hk')
          simp [hx, hne]
        · simp [hx]
      rw [hrest]
      have ih := perm_flatMap_filter f ks (l.filter (fun x => !decide (f x = k)))
        (List.nodup_cons.mp hnd).2 (by
          intro x hx
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
          rcases List.mem_cons.mp (hl x hx.1) with h | h
          · exact absurd h hx.2
          · exact h)
      exact (List.Perm.append_left _ ih).trans (List.filter_append_perm _ l)

/-- **Weak sort:** `weakSort f l` is a permutation of `l`. -/
theorem weakSort_perm {X Y : Type} [DecidableEq Y] (f : X → Y) (l : List X) :
    (weakSort f l).Perm l :=
  perm_flatMap_filter f _ l (List.nodup_dedup _) fun x hx =>
    List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Prepending a block of constant key `k` to a weakly sorted list with no element of key `k`
keeps it weakly sorted. -/
theorem weaklySorted_append {X Y : Type} {f : X → Y} {k : Y} {B W : List X}
    (hB : ∀ x ∈ B, f x = k) (hW : ∀ x ∈ W, f x ≠ k) (hWs : WeaklySorted f W) :
    WeaklySorted f (B ++ W) := by
  intro x y z hs hxz
  obtain ⟨l₁, l₂, heq, h₁, h₂⟩ := List.sublist_append_iff.mp hs
  rcases l₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l₁⟩⟩⟩⟩
  · simp only [List.nil_append] at heq
    subst heq
    exact hWs x y z h₂ hxz
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact absurd (hxz.symm.trans (hB x (h₁.subset (by simp)))) (hW z (h₂.subset (by simp)))
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact absurd (hxz.symm.trans (hB x (h₁.subset (by simp)))) (hW z (h₂.subset (by simp)))
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl, rfl, -⟩ := heq
    exact (hB y (h₁.subset (by simp))).trans (hB x (h₁.subset (by simp))).symm
  · simp at heq

/-- Concatenating the `f`-filters of `l` over a duplicate-free key list is weakly sorted. -/
theorem weaklySorted_flatMap_filter {X Y : Type} [DecidableEq Y] (f : X → Y) (l : List X) :
    ∀ ks : List Y, ks.Nodup →
      WeaklySorted f (ks.flatMap fun k => l.filter (fun x => decide (f x = k)))
  | [], _ => by
      intro x y z hs _
      simp at hs
  | k :: ks, hnd => by
      rw [List.flatMap_cons]
      refine weaklySorted_append (k := k) (fun x hx => ?_) (fun x hx => ?_)
        (weaklySorted_flatMap_filter f l ks (List.nodup_cons.mp hnd).2)
      · simpa using (List.mem_filter.mp hx).2
      · obtain ⟨k', hk', hx'⟩ := List.mem_flatMap.mp hx
        have hfx : f x = k' := by simpa using (List.mem_filter.mp hx').2
        intro h
        exact (List.nodup_cons.mp hnd).1 (by rw [← h, hfx]; exact hk')

/-- **Weak sort:** `weakSort f l` is weakly sorted with respect to `f`. -/
theorem weakSort_weaklySorted {X Y : Type} [DecidableEq Y] (f : X → Y) (l : List X) :
    WeaklySorted f (weakSort f l) :=
  weaklySorted_flatMap_filter f l _ (List.nodup_dedup _)

/-- Flattening the weak-sort groups yields the weak sort. -/
theorem weakSortGroups_flatten {X Y : Type} [DecidableEq Y] (f : X → Y) (l : List X) :
    (weakSortGroups f l).flatten = weakSort f l := by
  rw [weakSort, List.flatMap_def]
  rfl

/-- Every weak-sort group is nonempty. -/
theorem ne_nil_of_mem_weakSortGroups {X Y : Type} [DecidableEq Y] {f : X → Y} {l : List X}
    {g : List X} (hg : g ∈ weakSortGroups f l) : g ≠ [] := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, by simp⟩)

/-- All elements of a weak-sort group have the same key. -/
theorem key_eq_of_mem_weakSortGroups {X Y : Type} [DecidableEq Y] {f : X → Y} {l : List X}
    {g : List X} (hg : g ∈ weakSortGroups f l) {x y : X} (hx : x ∈ g) (hy : y ∈ g) :
    f x = f y := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
  have hxk : f x = k := by simpa using (List.mem_filter.mp hx).2
  have hyk : f y = k := by simpa using (List.mem_filter.mp hy).2
  rw [hxk, hyk]

/-- Distinct weak-sort groups have distinct keys. -/
theorem weakSortGroups_pairwise {X Y : Type} [DecidableEq Y] (f : X → Y) (l : List X) :
    (weakSortGroups f l).Pairwise (fun g h => ∀ x ∈ g, ∀ y ∈ h, f x ≠ f y) := by
  rw [weakSortGroups, List.pairwise_map]
  refine List.Pairwise.imp ?_ (List.nodup_dedup (l.map f))
  intro k k' hne x hx y hy hxy
  have hxk : f x = k := by simpa using (List.mem_filter.mp hx).2
  have hyk : f y = k' := by simpa using (List.mem_filter.mp hy).2
  exact hne (hxk.symm.trans (hxy.trans hyk))

end WeakSort

/-! ## Section A3: The Example Automata `𝒜₁`, `ℱ_k`, and Railroad(`n`) -/

section ComplexitySuite

/-- **Example 2.1 / Figure 1:** the `ℤ`-automaton `𝒜₁` with states `p = 0`, `q = 1`, `r = 2`
and letters `a = 0`, `b = 1`: `I = (2, 1, 0)`, `T = (0, 1, 1)`, and
`E = [[-a, -b, 2b], [a, -b, a + 2b], [a, a, b]]`. -/
def autA1 : KAutomaton ℤ (Fin 2) (Fin 3) where
  init q := if q = 0 then 2 else if q = 1 then 1 else 0
  trans p a q :=
    if (p, a, q) = (0, 0, 0) then -1 else if (p, a, q) = (0, 1, 1) then -1 else
    if (p, a, q) = (0, 1, 2) then 2 else if (p, a, q) = (1, 0, 0) then 1 else
    if (p, a, q) = (1, 1, 1) then -1 else if (p, a, q) = (1, 0, 2) then 1 else
    if (p, a, q) = (1, 1, 2) then 2 else if (p, a, q) = (2, 0, 0) then 1 else
    if (p, a, q) = (2, 0, 1) then 1 else if (p, a, q) = (2, 1, 2) then 1 else 0
  final q := if q = 0 then 0 else 1

/-- The partition `{{p}, {q, r}}` of the states of `𝒜₁`. -/
def autA1Partition : FinEquiv (Fin 3) :=
  FinEquiv.kernelEquiv fun q : Fin 3 => decide (q = 0)

/-- **Example 3.7:** the partition `{{p}, {q, r}}` is a congruence of `𝒜₁`. -/
theorem autA1Partition_isCongruenceEqs : IsCongruenceEqs autA1 autA1Partition := by
  unfold IsCongruenceEqs
  decide

/-- The partition `{{p}, {q, r}}` is the coarsest congruence of `𝒜₁`: final weights already
separate `p` from `q` and `r`. -/
theorem autA1Partition_eq_coarsestCongruence : autA1Partition = coarsestCongruence autA1 := by
  refine eq_coarsestCongruence_of_maximal autA1Partition_isCongruenceEqs fun P hP p q hpq => ?_
  have key : ∀ p q : Fin 3, autA1.final p = autA1.final q → autA1Partition.rel p q := by
    decide
  exact key p q (hP.2 p q hpq)

/-- `𝒜₁` has simplifiable signatures (`ℤ` is additively cancellative). -/
theorem autA1_hasSimplifiableSignatures : HasSimplifiableSignatures autA1 :=
  lemma6_2_of_isLeftCancelAdd autA1

/-- The Fibonacci morphism `φ` on `{a, b}*` (with `a = 0`, `b = 1`): `φ(a) = ab`, `φ(b) = a`. -/
def fibMorph (u : List (Fin 2)) : List (Fin 2) :=
  u.flatMap fun c => if c = 0 then [0, 1] else [0]

/-- `φ` is a monoid morphism. -/
theorem fibMorph_append (u v : List (Fin 2)) : fibMorph (u ++ v) = fibMorph u ++ fibMorph v :=
  List.flatMap_append

/-- Iterates of `φ` are monoid morphisms. -/
theorem fibMorph_iterate_append (n : ℕ) (u v : List (Fin 2)) :
    fibMorph^[n] (u ++ v) = fibMorph^[n] u ++ fibMorph^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply, fibMorph_append, ih]

/-- The `k`-th Fibonacci word `w_k = φ^k(a)`. -/
def fibWord (k : ℕ) : List (Fin 2) :=
  fibMorph^[k] [0]

/-- Sanity check: `w_4 = abaababa`. -/
theorem fibWord_four : fibWord 4 = [0, 1, 0, 0, 1, 0, 1, 0] := by
  decide

/-- **Section 7:** `w_{k+2} = w_{k+1} w_k`. -/
theorem fibWord_succ_succ (k : ℕ) : fibWord (k + 2) = fibWord (k + 1) ++ fibWord k := by
  have h0 : fibMorph [0] = [0] ++ [1] := by decide
  have h1 : fibMorph [1] = [0] := by decide
  unfold fibWord
  rw [Function.iterate_add_apply fibMorph (k + 1) 1 [0], Function.iterate_one, h0,
    fibMorph_iterate_append, Function.iterate_add_apply fibMorph k 1 [1], Function.iterate_one, h1]

/-- **Section 7:** the lengths of Fibonacci words satisfy the Fibonacci recurrence. -/
theorem fibWord_length_succ_succ (k : ℕ) :
    (fibWord (k + 2)).length = (fibWord (k + 1)).length + (fibWord k).length := by
  rw [fibWord_succ_succ, List.length_append]

/-- Fibonacci words are nonempty. -/
theorem fibWord_length_pos : ∀ k : ℕ, 0 < (fibWord k).length
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      rw [fibWord_length_succ_succ]
      have := fibWord_length_pos (k + 1)
      omega

/-- **Section 7:** the Boolean circuit automaton `ℱ_k`: states `0, …, |w_k| - 1`, state `0`
initial, all states final, and a transition `i → i + 1 (mod |w_k|)` labelled by the `i`-th
letter of `w_k`. -/
def fibAut (k : ℕ) : KAutomaton BoolWeight (Fin 2) (Fin (fibWord k).length) where
  init q := ⟨decide (q.val = 0)⟩
  trans p a q := ⟨decide (q.val = (p.val + 1) % (fibWord k).length ∧ (fibWord k).get p = a)⟩
  final _ := 1

/-- A Boolean weight `⟨decide P⟩` is nonzero iff `P` holds. -/
theorem boolWeight_mk_decide_ne_zero_iff {P : Prop} [Decidable P] :
    (⟨decide P⟩ : BoolWeight) ≠ 0 ↔ P := by
  by_cases hP : P
  · simp only [hP, decide_true, iff_true]
    intro h
    exact absurd (congrArg BoolWeight.val h) (by decide)
  · simp only [hP, decide_false, iff_false, not_not]
    rfl

/-- `ℱ_k` is deterministic. -/
theorem fibAut_isDeterministic (k : ℕ) : IsDeterministic (fibAut k) := by
  intro p a q q' hq hq'
  have h1 := boolWeight_mk_decide_ne_zero_iff.mp hq
  have h2 := boolWeight_mk_decide_ne_zero_iff.mp hq'
  exact Fin.ext (h1.1.trans h2.1.symm)

/-- `ℱ_k` has simplifiable signatures (Lemma 6.2, deterministic case). -/
theorem fibAut_hasSimplifiableSignatures (k : ℕ) : HasSimplifiableSignatures (fibAut k) :=
  lemma6_2_of_isDeterministic (fibAut_isDeterministic k)

/-- Edge weights of the Railroad automaton (Figure 4): `railroadWeight s c t` is the coefficient
of letter `c` on the transition from the source of parity `s` (`0` for paper state `2p - 1`,
`1` for `2p`) to the target of parity `t` (`0` for `2p + 1`, `1` for `2p + 2`). -/
def railroadWeight (s c t : Fin 2) : ℤ :=
  if s = 0 then (if c = 0 then 1 else if t = 0 then 2 else 0)
  else (if c = 0 then (if t = 0 then 0 else 2) else 1)

/-- Parity of a natural number, as an element of `Fin 2`. -/
def finParity (i : ℕ) : Fin 2 :=
  ⟨i % 2, Nat.mod_lt i (by decide)⟩

/-- **Section 7:** the `n`-th Railroad `ℤ`-automaton, 0-indexed (paper state `2p - 1` is state
`2p - 2` and paper state `2p` is state `2p - 1`): transitions go from pair `j` to pair `j + 1`
with weights `railroadWeight`; state `0` is initial and the last pair is final. -/
def railroad (n : ℕ) : KAutomaton ℤ (Fin 2) (Fin (2 * n)) where
  init q := if q.val = 0 then 1 else 0
  trans p a q :=
    if q.val / 2 = p.val / 2 + 1 then railroadWeight (finParity p.val) a (finParity q.val) else 0
  final q := if q.val / 2 + 1 = n then 1 else 0

/-- The partition of the Railroad states into pairs `{2p - 1, 2p}` (0-indexed `{2j, 2j + 1}`). -/
def railroadPairs (n : ℕ) : FinEquiv (Fin (2 * n)) :=
  FinEquiv.kernelEquiv fun q : Fin (2 * n) => q.val / 2

/-- Every source of the Railroad automaton sends total weight `2` on each letter into the next
pair. -/
theorem railroadWeight_sum (s c : Fin 2) : railroadWeight s c 0 + railroadWeight s c 1 = 2 := by
  revert s c
  decide

/-- The states of pair `m < n` are exactly `2m` and `2m + 1`. -/
theorem railroad_filter_eq_pair {n m : ℕ} (hm : m < n) :
    (Finset.univ.filter fun q : Fin (2 * n) => q.val / 2 = m) =
      {⟨2 * m, by omega⟩, ⟨2 * m + 1, by omega⟩} := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Total weight sent by `x` on letter `c` into pair `m`. -/
theorem railroad_sum_filter (n : ℕ) (x : Fin (2 * n)) (c : Fin 2) (m : ℕ) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * n) => q.val / 2 = m), (railroad n).trans x c q =
      if m = x.val / 2 + 1 ∧ m < n then 2 else 0 := by
  by_cases hm : m < n
  · rw [railroad_filter_eq_pair hm, Finset.sum_pair (by simp [Fin.ext_iff])]
    have e0 : 2 * m / 2 = m := by omega
    have e1 : (2 * m + 1) / 2 = m := by omega
    have p0 : finParity (2 * m) = 0 := Fin.ext (show 2 * m % 2 = 0 by omega)
    have p1 : finParity (2 * m + 1) = 1 := Fin.ext (show (2 * m + 1) % 2 = 1 by omega)
    simp only [railroad, e0, e1, p0, p1]
    split_ifs <;> first | exact railroadWeight_sum _ _ | omega
  · have hempty : (Finset.univ.filter fun q : Fin (2 * n) => q.val / 2 = m) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      have := q.isLt
      omega
    rw [hempty]
    simp [hm]

/-- Class sums of the Railroad automaton with respect to the pair partition. -/
theorem railroad_sum_classOf (n : ℕ) (x y : Fin (2 * n)) (c : Fin 2) :
    ∑ q ∈ (railroadPairs n).classOf y, (railroad n).trans x c q =
      if y.val / 2 = x.val / 2 + 1 ∧ y.val / 2 < n then 2 else 0 := by
  have hcl : (railroadPairs n).classOf y =
      Finset.univ.filter (fun q : Fin (2 * n) => q.val / 2 = y.val / 2) := by
    ext q
    rw [FinEquiv.mem_classOf, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ q, Eq.symm h⟩, fun h => Eq.symm h.2⟩
  rw [hcl, railroad_sum_filter]

/-- **Section 7:** the pair partition `{2p - 1, 2p}` is a congruence of the Railroad automaton. -/
theorem railroadPairs_isCongruenceEqs (n : ℕ) : IsCongruenceEqs (railroad n) (railroadPairs n) := by
  refine ⟨fun p q hpq c C hC => ?_, fun p q hpq => ?_⟩
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hC
    have hpq' : p.val / 2 = q.val / 2 := hpq
    rw [railroad_sum_classOf, railroad_sum_classOf, hpq']
  · have hpq' : p.val / 2 = q.val / 2 := hpq
    simp only [railroad, hpq']

/-- Total weight sent by `x` on letter `c`: `2` unless `x` lies in the last pair. -/
theorem railroad_sum_univ (n : ℕ) (x : Fin (2 * n)) (c : Fin 2) :
    ∑ q, (railroad n).trans x c q = if x.val / 2 + 1 < n then 2 else 0 := by
  have h : ∑ q, (railroad n).trans x c q =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * n) => q.val / 2 = x.val / 2 + 1),
        (railroad n).trans x c q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.val / 2 = x.val / 2 + 1
    · simp [hq]
    · simp [railroad, hq]
  rw [h, railroad_sum_filter]
  simp

/-- Futures of the Railroad automaton: a state of pair `j` has future `2^|w|` on words `w` of
length exactly `n - 1 - j` and `0` on all other words. -/
theorem railroad_fut (n : ℕ) : ∀ (w : List (Fin 2)) (x : Fin (2 * n)),
    (railroad n).fut x w = if x.val / 2 + 1 + w.length = n then 2 ^ w.length else 0
  | [], x => by simp [railroad]
  | c :: w, x => by
      rw [KAutomaton.fut_cons]
      have hc : ∀ q, (railroad n).trans x c q * (railroad n).fut q w =
          (railroad n).trans x c q *
            (if x.val / 2 + 1 + 1 + w.length = n then 2 ^ w.length else 0) := by
        intro q
        by_cases hq : q.val / 2 = x.val / 2 + 1
        · rw [railroad_fut n w q, hq]
        · have h0 : (railroad n).trans x c q = 0 := by simp [railroad, hq]
          rw [h0, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun q _ => hc q, ← Finset.sum_mul, railroad_sum_univ,
        List.length_cons]
      split_ifs <;> omega

/-- **Section 7:** the pair partition is the coarsest congruence of the Railroad automaton:
states of different pairs have different futures. -/
theorem railroadPairs_eq_coarsestCongruence (n : ℕ) :
    railroadPairs n = coarsestCongruence (railroad n) := by
  refine eq_coarsestCongruence_of_maximal (railroadPairs_isCongruenceEqs n)
    fun P hP x y hxy => ?_
  have hfut := congrFun (prop3_8_congruence_fut_eq hP hxy) (List.replicate (n - 1 - x.val / 2) 0)
  rw [railroad_fut, railroad_fut, List.length_replicate] at hfut
  have hlt := x.isLt
  have hx : x.val / 2 + 1 + (n - 1 - x.val / 2) = n := by omega
  show x.val / 2 = y.val / 2
  by_contra hne
  have hy : ¬ (y.val / 2 + 1 + (n - 1 - x.val / 2) = n) := by omega
  simp only [hx, hy, ↓reduceIte] at hfut
  exact pow_ne_zero _ two_ne_zero hfut

/-- The Railroad automaton has simplifiable signatures (`ℤ` is additively cancellative). -/
theorem railroad_hasSimplifiableSignatures (n : ℕ) : HasSimplifiableSignatures (railroad n) :=
  lemma6_2_of_isLeftCancelAdd (railroad n)

end ComplexitySuite

/-! ## Section B1: Runs of Transition Systems -/

/-- A run of `n` steps of a transition relation `step` starting from `s₀`. -/
inductive StepRun {σ : Type} (step : σ → σ → Prop) (s₀ : σ) : ℕ → σ → Prop where
  -- The empty run.
  | refl : StepRun step s₀ 0 s₀
  -- Extend a run by one step.
  | tail {n : ℕ} {s s' : σ} : StepRun step s₀ n s → step s s' → StepRun step s₀ (n + 1) s'

/-- Invariant principle for runs: an invariant established initially and preserved by every
step along a run holds at the end of every run. -/
theorem StepRun.inv {σ : Type} {step : σ → σ → Prop} {s₀ : σ} {I : ℕ → σ → Prop}
    (h0 : I 0 s₀) (hstep : ∀ n s s', StepRun step s₀ n s → I n s → step s s' → I (n + 1) s')
    {n : ℕ} {s : σ} (h : StepRun step s₀ n s) : I n s := by
  induction h with
  | refl => exact h0
  | tail hrun hs ih => exact hstep _ _ _ hrun ih hs

/-- If every run has length at most `B` and every non-terminal reachable state can step, then
some run reaches a terminal state. -/
theorem StepRun.exists_terminal {σ : Type} {step : σ → σ → Prop} {s₀ : σ} (Term : σ → Prop)
    (B : ℕ) (hbound : ∀ n s, StepRun step s₀ n s → n ≤ B)
    (hprog : ∀ n s, StepRun step s₀ n s → ¬ Term s → ∃ s', step s s') :
    ∃ n s, StepRun step s₀ n s ∧ Term s := by
  suffices H : ∀ k n s, B - n = k → StepRun step s₀ n s →
      ∃ n' s', StepRun step s₀ n' s' ∧ Term s' from H _ 0 s₀ rfl .refl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro n s hk hrun
      by_cases ht : Term s
      · exact ⟨n, s, hrun, ht⟩
      · obtain ⟨s', hs'⟩ := hprog n s hrun ht
        have hrun' := hrun.tail hs'
        have hb := hbound _ _ hrun'
        exact ih (B - (n + 1)) (by omega) (n + 1) s' rfl hrun'

/-! ## Section B2: Parts of a Class in a Refinement -/

section Parts

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The class of `x` belongs to the set of classes. -/
theorem FinEquiv.classOf_mem_classes (P : FinEquiv Q) (x : Q) : P.classOf x ∈ P.classes :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- A class containing `x` is the class of `x`. -/
theorem FinEquiv.eq_classOf_of_mem {P : FinEquiv Q} {X : Finset Q} (hX : X ∈ P.classes) {x : Q}
    (hx : x ∈ X) : X = P.classOf x := by
  rw [FinEquiv.classes, Finset.mem_image] at hX
  obtain ⟨r, _, rfl⟩ := hX
  exact (P.classOf_eq_iff r x).mpr ((P.mem_classOf r x).mp hx)

/-- The parts of `X` in a partition `P'`: the classes of `P'` contained in `X`. -/
def partsIn (P' : FinEquiv Q) (X : Finset Q) : Finset (Finset Q) :=
  P'.classes.filter (· ⊆ X)

/-- Membership in `partsIn`. -/
theorem mem_partsIn {P' : FinEquiv Q} {X Y : Finset Q} :
    Y ∈ partsIn P' X ↔ Y ∈ P'.classes ∧ Y ⊆ X :=
  Finset.mem_filter

/-- In a refinement `P'` of `P`, the `P'`-class of `x` is a part of the `P`-class of `x`. -/
theorem classOf_mem_partsIn {P P' : FinEquiv Q} (h : P'.IsFinerThan P) (x : Q) :
    P'.classOf x ∈ partsIn P' (P.classOf x) :=
  mem_partsIn.mpr ⟨P'.classOf_mem_classes x, fun y hy =>
    (P.mem_classOf x y).mpr (h x y ((P'.mem_classOf x y).mp hy))⟩

/-- The parts of a set are pairwise disjoint. -/
theorem partsIn_pairwiseDisjoint (P' : FinEquiv Q) (X : Finset Q) :
    ((partsIn P' X : Finset (Finset Q)) : Set (Finset Q)).PairwiseDisjoint id :=
  P'.classes_pairwiseDisjoint.subset fun _ hD => (mem_partsIn.mp (Finset.mem_coe.mp hD)).1

/-- In a refinement, every class of `P` is the union of its parts. -/
theorem biUnion_partsIn {P P' : FinEquiv Q} (h : P'.IsFinerThan P) {X : Finset Q}
    (hX : X ∈ P.classes) : (partsIn P' X).biUnion id = X :=
  (FinEquiv.eq_biUnion_classes_of_saturated fun _ hr =>
    FinEquiv.classOf_subset_of_isFinerThan h hX hr).symm

/-- Distinct parts are disjoint. -/
theorem disjoint_of_mem_partsIn {P' : FinEquiv Q} {X Y Z : Finset Q} (hY : Y ∈ partsIn P' X)
    (hZ : Z ∈ partsIn P' X) (hYZ : Y ≠ Z) : Disjoint Y Z :=
  partsIn_pairwiseDisjoint P' X (Finset.mem_coe.mpr hY) (Finset.mem_coe.mpr hZ) hYZ

/-- Two distinct parts of `X` have total size at most `|X|`. -/
theorem card_add_card_le_of_partsIn {P' : FinEquiv Q} {X Y Z : Finset Q}
    (hY : Y ∈ partsIn P' X) (hZ : Z ∈ partsIn P' X) (hYZ : Y ≠ Z) :
    Y.card + Z.card ≤ X.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_of_mem_partsIn hY hZ hYZ)]
  exact Finset.card_le_card (Finset.union_subset (mem_partsIn.mp hY).2 (mem_partsIn.mp hZ).2)

/-- Every part is nonempty. -/
theorem card_pos_of_mem_partsIn {P' : FinEquiv Q} {X Y : Finset Q} (hY : Y ∈ partsIn P' X) :
    0 < Y.card :=
  Finset.card_pos.mpr (P'.classes_nonempty (mem_partsIn.mp hY).1)

/-- If a class has at most one part, that part is the class itself. -/
theorem eq_of_partsIn_card_le_one {P P' : FinEquiv Q} (h : P'.IsFinerThan P) {X X' : Finset Q}
    (hX : X ∈ P.classes) (hX' : X' ∈ partsIn P' X) (hcard : (partsIn P' X).card ≤ 1) :
    X' = X := by
  have hsingle : partsIn P' X = {X'} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hX', fun Y hY => Finset.card_le_one.mp hcard Y hY X' hX'⟩
  rw [← biUnion_partsIn h hX, hsingle, Finset.singleton_biUnion]
  rfl

/-- If a class has at least two parts, each part is strictly smaller than the class. -/
theorem card_lt_of_one_lt_partsIn {P' : FinEquiv Q} {X X' : Finset Q} (hX' : X' ∈ partsIn P' X)
    (hcard : 1 < (partsIn P' X).card) : X'.card < X.card := by
  obtain ⟨Y, hY, hne⟩ := Finset.exists_mem_ne hcard X'
  have h1 := card_add_card_le_of_partsIn hX' hY hne.symm
  have h2 := card_pos_of_mem_partsIn hY
  omega

/-- A part that is no larger than another part has at most half the size of the class. -/
theorem two_mul_card_le_of_partsIn {P' : FinEquiv Q} {X X' L : Finset Q} (hX' : X' ∈ partsIn P' X)
    (hL : L ∈ partsIn P' X) (hne : X' ≠ L) (hle : X'.card ≤ L.card) : 2 * X'.card ≤ X.card := by
  have := card_add_card_le_of_partsIn hX' hL hne
  omega

/-- The parts of a class in the same partition are the class alone. -/
theorem partsIn_self {P : FinEquiv Q} {X : Finset Q} (hX : X ∈ P.classes) : partsIn P X = {X} := by
  ext Y
  rw [mem_partsIn, Finset.mem_singleton]
  constructor
  · rintro ⟨hY, hYX⟩
    obtain ⟨y, hy⟩ := P.classes_nonempty hY
    rw [FinEquiv.eq_classOf_of_mem hY hy, FinEquiv.eq_classOf_of_mem hX (hYX hy)]
  · rintro rfl
    exact ⟨hX, Finset.Subset.refl _⟩

/-- Removing all parts but one from a class leaves exactly that part. -/
theorem sdiff_biUnion_erase_partsIn {P P' : FinEquiv Q} (h : P'.IsFinerThan P) {X X' : Finset Q}
    (hX : X ∈ P.classes) (hX' : X' ∈ partsIn P' X) :
    X \ ((partsIn P' X).erase X').biUnion id = X' := by
  ext y
  rw [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hyX, hy⟩
    rw [← biUnion_partsIn h hX, Finset.mem_biUnion] at hyX
    obtain ⟨Z, hZ, hyZ⟩ := hyX
    by_contra hyX'
    exact hy ⟨Z, Finset.mem_erase.mpr ⟨fun hZX' => hyX' (hZX' ▸ hyZ), hZ⟩, hyZ⟩
  · intro hy
    refine ⟨(mem_partsIn.mp hX').2 hy, ?_⟩
    rintro ⟨Z, hZ, hyZ⟩
    obtain ⟨hZX', hZ⟩ := Finset.mem_erase.mp hZ
    exact Finset.disjoint_left.mp (disjoint_of_mem_partsIn hX' hZ (Ne.symm hZX')) hy hyZ

end Parts

/-! ## Section B3: Generated Families of Stable Sets -/

/-- The family of sets generated from `S` by disjoint unions and by differences `X \ Y` with
`Y ⊆ X`. This records how the splitters omitted by the "All but the largest" strategy are
recovered from the processed ones (the split-history induction of Theorem 6.4). -/
inductive GenSets {Q : Type} [DecidableEq Q] (S : Finset Q → Prop) : Finset Q → Prop where
  -- Generators.
  | base {X : Finset Q} : S X → GenSets S X
  -- The empty set.
  | empty : GenSets S ∅
  -- Disjoint unions.
  | union {X Y : Finset Q} : GenSets S X → GenSets S Y → Disjoint X Y → GenSets S (X ∪ Y)
  -- Differences with a contained set.
  | diff {X Y : Finset Q} : GenSets S X → GenSets S Y → Y ⊆ X → GenSets S (X \ Y)

section GenSetsLemmas

variable {Q : Type} [DecidableEq Q]

/-- Generated families are monotone in their generators. -/
theorem GenSets.mono {S T : Finset Q → Prop} (hST : ∀ X, S X → GenSets T X) {X : Finset Q}
    (h : GenSets S X) : GenSets T X := by
  induction h with
  | base hX => exact hST _ hX
  | empty => exact .empty
  | union _ _ hd ihX ihY => exact .union ihX ihY hd
  | diff _ _ hs ihX ihY => exact .diff ihX ihY hs

/-- Generated families are closed under pairwise-disjoint finite unions. -/
theorem GenSets.biUnion {S : Finset Q → Prop} {𝒳 : Finset (Finset Q)}
    (hdisj : ((𝒳 : Finset (Finset Q)) : Set (Finset Q)).PairwiseDisjoint id)
    (h : ∀ Y ∈ 𝒳, GenSets S Y) : GenSets S (𝒳.biUnion id) := by
  induction 𝒳 using Finset.induction_on with
  | empty => simpa using GenSets.empty
  | @insert Y 𝒳 hY ih =>
      rw [Finset.biUnion_insert]
      have hdisj' : ((𝒳 : Finset (Finset Q)) : Set (Finset Q)).PairwiseDisjoint id :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert Y 𝒳))
      refine .union (h Y (Finset.mem_insert_self Y 𝒳))
        (ih hdisj' fun Z hZ => h Z (Finset.mem_insert_of_mem hZ)) ?_
      rw [Finset.disjoint_biUnion_right]
      intro Z hZ
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self Y 𝒳))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hZ)) (fun hYZ => hY (hYZ ▸ hZ))

end GenSetsLemmas

section Simplifiable

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- Simplifiable signatures restricted to pairs of `P`-equivalent states (the only pairs whose
signatures the refinement algorithms ever compare). -/
def SimplifiableOn (A : KAutomaton K α Q) (P : FinEquiv Q) : Prop :=
  ∀ p q, P.rel p q → ∀ C D : Finset Q, C ⊆ D → sig A p D = sig A q D → sig A p C = sig A q C →
    sig A p (D \ C) = sig A q (D \ C)

/-- Simplifiable signatures imply simplifiability on every partition. -/
theorem HasSimplifiableSignatures.simplifiableOn {A : KAutomaton K α Q}
    (h : HasSimplifiableSignatures A) (P : FinEquiv Q) : SimplifiableOn A P :=
  fun p q _ C D hCD hD hC => h p q C D hCD hD hC

/-- Simplifiability on `P` is inherited by finer partitions. -/
theorem SimplifiableOn.of_isFinerThan {A : KAutomaton K α Q} {P P' : FinEquiv Q}
    (h : SimplifiableOn A P) (hP' : P'.IsFinerThan P) : SimplifiableOn A P' :=
  fun p q hpq => h p q (hP' p q hpq)

/-- If `P` has simplifiable signatures, it is stable with respect to every set generated from
sets it is stable with respect to. -/
theorem GenSets.isStableWrt {A : KAutomaton K α Q} {P : FinEquiv Q} (hsimp : SimplifiableOn A P)
    {S : Finset Q → Prop} (hS : ∀ Y, S Y → IsStableWrt A P Y) {X : Finset Q}
    (h : GenSets S X) : IsStableWrt A P X := by
  induction h with
  | base hY => exact hS _ hY
  | empty => exact isStableWrt_empty A P
  | union _ _ hd ihX ihY => exact ihX.union ihY hd
  | diff _ _ hs ihX ihY => exact fun p q hpq => hsimp p q hpq _ _ hs (ihX p q hpq) (ihY p q hpq)

end Simplifiable

/-! ## Section B4: Predecessor Class Split Algorithms (PCSA and FPCSA) -/

section PCS

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K] [Fintype α] [DecidableEq K]

/-- Refinement of every class of `P` by the signatures with respect to a splitter `D`. -/
def sigRefine (A : KAutomaton K α Q) (P : FinEquiv Q) (D : Finset Q) : FinEquiv Q :=
  P.refineBy fun p => sig A p D

/-- Signature refinement is finer than the original partition. -/
theorem sigRefine_isFinerThan (A : KAutomaton K α Q) (P : FinEquiv Q) (D : Finset Q) :
    (sigRefine A P D).IsFinerThan P :=
  FinEquiv.refineBy_isFinerThan P _

/-- After refining by `D`, the partition is stable with respect to `D`. -/
theorem isStableWrt_sigRefine (A : KAutomaton K α Q) (P : FinEquiv Q) (D : Finset Q) :
    IsStableWrt A (sigRefine A P D) D :=
  fun _ _ h => h.2

/-- **Proposition 4.2 (splitter step):** a congruence finer than `P` stays finer than the
refinement of `P` by any class of `P`. -/
theorem isFinerThan_sigRefine {A : KAutomaton K α Q} {P R : FinEquiv Q}
    (hR : IsCongruenceEqs A R) (hRP : R.IsFinerThan P) {D : Finset Q} (hD : D ∈ P.classes) :
    R.IsFinerThan (sigRefine A P D) :=
  FinEquiv.isFinerThan_refineBy hRP fun p q h =>
    isStableWrt_of_congruence_coarser_class hR hRP hD p q h

/-- In-degree of a state: the number of pairs `(p, a)` with a transition `p --a--> q`. -/
def inDeg (A : KAutomaton K α Q) (q : Q) : ℕ :=
  (Finset.univ.filter fun pa : Q × α => A.trans pa.1 pa.2 q ≠ 0).card

/-- Out-degree of a state: the number of pairs `(a, q)` with a transition `p --a--> q`. -/
def outDeg (A : KAutomaton K α Q) (p : Q) : ℕ :=
  (Finset.univ.filter fun aq : α × Q => A.trans p aq.1 aq.2 ≠ 0).card

/-- State of a predecessor class split run: current partition, splitter queue, per-state
extraction counters, and the accumulated number of inspected transitions and states. -/
structure PCSState (Q : Type) where
  -- Current partition.
  part : FinEquiv Q
  -- Splitter classes waiting to be processed.
  queue : Finset (Finset Q)
  -- Number of extracted splitters containing each state.
  ext : Q → ℕ
  -- Number of inspected incoming transitions and splitter states so far.
  work : ℕ

/-- Queue update after splitting by a splitter: a class `X` still waiting in `W` is replaced by
all its parts; a class not in `W` that splits contributes its parts except the omitted ones. -/
def queueUpdate (P P' : FinEquiv Q) (W : Finset (Finset Q))
    (om : Finset Q → Finset (Finset Q)) : Finset (Finset Q) :=
  P.classes.biUnion fun X =>
    if X ∈ W then partsIn P' X
    else if 1 < (partsIn P' X).card then partsIn P' X \ om X else ∅

/-- One iteration processing the splitter `D` with omission choice `om`. -/
def pcsNext (A : KAutomaton K α Q) (s : PCSState Q) (D : Finset Q)
    (om : Finset Q → Finset (Finset Q)) : PCSState Q where
  part := sigRefine A s.part D
  queue := queueUpdate s.part (sigRefine A s.part D) (s.queue.erase D) om
  ext := fun p => if p ∈ D then s.ext p + 1 else s.ext p
  work := s.work + ∑ q ∈ D, (inDeg A q + 1)

/-- Admissible omissions: each splitting class omits at most one of its parts. -/
def IsValidOmission (P P' : FinEquiv Q) (om : Finset Q → Finset (Finset Q)) : Prop :=
  ∀ X ∈ P.classes, 1 < (partsIn P' X).card → om X ⊆ partsIn P' X ∧ (om X).card ≤ 1

/-- The PCSA policy: nothing is omitted. -/
def NoOmission (_P _P' : FinEquiv Q) (om : Finset Q → Finset (Finset Q)) : Prop :=
  ∀ X, om X = ∅

/-- The "All but the largest" policy of FPCSA: each splitting class omits exactly one of its
largest parts. -/
def IsLargestOmission (P P' : FinEquiv Q) (om : Finset Q → Finset (Finset Q)) : Prop :=
  ∀ X ∈ P.classes, 1 < (partsIn P' X).card →
    ∃ L ∈ partsIn P' X, om X = {L} ∧ ∀ Y ∈ partsIn P' X, Y.card ≤ L.card

/-- One step under an omission policy `Pol`: pop any splitter `D` from the queue. -/
def PolicyStep (A : KAutomaton K α Q)
    (Pol : FinEquiv Q → FinEquiv Q → (Finset Q → Finset (Finset Q)) → Prop)
    (s s' : PCSState Q) : Prop :=
  ∃ D ∈ s.queue, ∃ om, Pol s.part (sigRefine A s.part D) om ∧ s' = pcsNext A s D om

/-- One step of the Predecessor Class Split Algorithm (PCSA), for any popping order. -/
def pcsaStep (A : KAutomaton K α Q) (s s' : PCSState Q) : Prop :=
  PolicyStep A NoOmission s s'

/-- One step of the Fast Predecessor Class Split Algorithm (FPCSA), for any popping order and
any choice among largest parts. -/
def fpcsaStep (A : KAutomaton K α Q) (s s' : PCSState Q) : Prop :=
  PolicyStep A IsLargestOmission s s'

/-- The initial state of a predecessor class split run. -/
def pcsInit (P₀ : FinEquiv Q) (W₀ : Finset (Finset Q)) : PCSState Q :=
  ⟨P₀, W₀, fun _ => 0, 0⟩

/-- The empty omission is admissible. -/
theorem NoOmission.isValid {P P' : FinEquiv Q} {om : Finset Q → Finset (Finset Q)}
    (h : NoOmission P P' om) : IsValidOmission P P' om := fun X _ _ => by
  rw [h X]
  exact ⟨Finset.empty_subset _, by simp⟩

/-- Largest-part omissions are admissible. -/
theorem IsLargestOmission.isValid {P P' : FinEquiv Q} {om : Finset Q → Finset (Finset Q)}
    (h : IsLargestOmission P P' om) : IsValidOmission P P' om := fun X hX hcard => by
  obtain ⟨L, hL, hom, -⟩ := h X hX hcard
  rw [hom]
  exact ⟨Finset.singleton_subset_iff.mpr hL, by simp⟩

/-- Characterization of the queue after an update, at the new class of a state `x`. -/
theorem mem_queueUpdate_classOf {P P' : FinEquiv Q} (h : P'.IsFinerThan P)
    {W : Finset (Finset Q)} {om : Finset Q → Finset (Finset Q)} (x : Q) :
    P'.classOf x ∈ queueUpdate P P' W om ↔
      P.classOf x ∈ W ∨ (P.classOf x ∉ W ∧ 1 < (partsIn P' (P.classOf x)).card ∧
        P'.classOf x ∉ om (P.classOf x)) := by
  unfold queueUpdate
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨Y, hY, hmem⟩
    have hxY : x ∈ Y := by
      by_cases h1 : Y ∈ W
      · rw [ite_eq_left h1] at hmem
        exact (mem_partsIn.mp hmem).2 (P'.mem_classOf_self x)
      · rw [ite_eq_right h1] at hmem
        by_cases h2 : 1 < (partsIn P' Y).card
        · rw [ite_eq_left h2] at hmem
          exact (mem_partsIn.mp (Finset.mem_sdiff.mp hmem).1).2 (P'.mem_classOf_self x)
        · rw [ite_eq_right h2] at hmem
          exact absurd hmem (Finset.notMem_empty _)
    obtain rfl := FinEquiv.eq_classOf_of_mem hY hxY
    by_cases h1 : P.classOf x ∈ W
    · exact Or.inl h1
    · rw [ite_eq_right h1] at hmem
      by_cases h2 : 1 < (partsIn P' (P.classOf x)).card
      · rw [ite_eq_left h2] at hmem
        exact Or.inr ⟨h1, h2, (Finset.mem_sdiff.mp hmem).2⟩
      · rw [ite_eq_right h2] at hmem
        exact absurd hmem (Finset.notMem_empty _)
  · rintro (h1 | ⟨h1, h2, h3⟩)
    · refine ⟨P.classOf x, P.classOf_mem_classes x, ?_⟩
      rw [ite_eq_left h1]
      exact classOf_mem_partsIn h x
    · refine ⟨P.classOf x, P.classOf_mem_classes x, ?_⟩
      rw [ite_eq_right h1, ite_eq_left h2]
      exact Finset.mem_sdiff.mpr ⟨classOf_mem_partsIn h x, h3⟩

/-- Every queued class after an update is a class of the refined partition. -/
theorem queueUpdate_subset_classes (P P' : FinEquiv Q) (W : Finset (Finset Q))
    (om : Finset Q → Finset (Finset Q)) : queueUpdate P P' W om ⊆ P'.classes := by
  intro Y hY
  unfold queueUpdate at hY
  rw [Finset.mem_biUnion] at hY
  obtain ⟨X, _, hmem⟩ := hY
  by_cases h1 : X ∈ W
  · rw [ite_eq_left h1] at hmem
    exact (mem_partsIn.mp hmem).1
  · rw [ite_eq_right h1] at hmem
    by_cases h2 : 1 < (partsIn P' X).card
    · rw [ite_eq_left h2] at hmem
      exact (mem_partsIn.mp (Finset.mem_sdiff.mp hmem).1).1
    · rw [ite_eq_right h2] at hmem
      exact absurd hmem (Finset.notMem_empty _)

/-- Parts of a class still waiting in `W` are queued after the update. -/
theorem mem_queueUpdate_of_mem {P P' : FinEquiv Q} {W : Finset (Finset Q)}
    {om : Finset Q → Finset (Finset Q)} {X Y : Finset Q} (hX : X ∈ P.classes) (hXW : X ∈ W)
    (hY : Y ∈ partsIn P' X) : Y ∈ queueUpdate P P' W om := by
  unfold queueUpdate
  rw [Finset.mem_biUnion]
  exact ⟨X, hX, by rw [ite_eq_left hXW]; exact hY⟩

/-- Non-omitted parts of a splitting class not waiting in `W` are queued after the update. -/
theorem mem_queueUpdate_of_split {P P' : FinEquiv Q} {W : Finset (Finset Q)}
    {om : Finset Q → Finset (Finset Q)} {X Y : Finset Q} (hX : X ∈ P.classes) (hXW : X ∉ W)
    (hcard : 1 < (partsIn P' X).card) (hY : Y ∈ partsIn P' X) (hYo : Y ∉ om X) :
    Y ∈ queueUpdate P P' W om := by
  unfold queueUpdate
  rw [Finset.mem_biUnion]
  exact ⟨X, hX, by rw [ite_eq_right hXW, ite_eq_left hcard]; exact Finset.mem_sdiff.mpr ⟨hY, hYo⟩⟩

/-- Structural invariant: the queue holds current classes, the partition refines `P₀`, and every
congruence finer than `P₀` is finer than the partition (**Proposition 4.2**). -/
def PCSStructInv (A : KAutomaton K α Q) (P₀ : FinEquiv Q) (s : PCSState Q) : Prop :=
  s.queue ⊆ s.part.classes ∧ s.part.IsFinerThan P₀ ∧
    ∀ R : FinEquiv Q, IsCongruenceEqs A R → R.IsFinerThan P₀ → R.IsFinerThan s.part

/-- The structural invariant is preserved by every policy step. -/
theorem PCSStructInv.step {A : KAutomaton K α Q} {P₀ : FinEquiv Q}
    {Pol : FinEquiv Q → FinEquiv Q → (Finset Q → Finset (Finset Q)) → Prop} {s s' : PCSState Q}
    (hinv : PCSStructInv A P₀ s) (hstep : PolicyStep A Pol s s') : PCSStructInv A P₀ s' := by
  obtain ⟨D, hD, om, _, rfl⟩ := hstep
  obtain ⟨hq, hfine, hmax⟩ := hinv
  refine ⟨queueUpdate_subset_classes _ _ _ _, ?_, fun R hR hR₀ => ?_⟩
  · exact FinEquiv.isFinerThan_trans (sigRefine_isFinerThan A s.part D) hfine
  · exact isFinerThan_sigRefine hR (hmax R hR hR₀) (hq hD)

/-- Generation invariant: every class of the current partition is generated from the sets the
partition is already stable with respect to and the queued splitters. -/
def PCSGenInv (A : KAutomaton K α Q) (s : PCSState Q) : Prop :=
  ∀ X ∈ s.part.classes, GenSets (fun Y => IsStableWrt A s.part Y ∨ Y ∈ s.queue) X

/-- **Theorem 6.4 (split-history induction step):** the generation invariant is preserved by
every step with admissible omissions. -/
theorem PCSGenInv.step {A : KAutomaton K α Q} {P₀ : FinEquiv Q}
    {Pol : FinEquiv Q → FinEquiv Q → (Finset Q → Finset (Finset Q)) → Prop}
    (hPol : ∀ P P' om, Pol P P' om → IsValidOmission P P' om) {s s' : PCSState Q}
    (hstr : PCSStructInv A P₀ s) (hinv : PCSGenInv A s) (hstep : PolicyStep A Pol s s') :
    PCSGenInv A s' := by
  obtain ⟨D, hD, om, hpol, rfl⟩ := hstep
  have hvalid := hPol _ _ _ hpol
  have hq := hstr.1
  set P' := sigRefine A s.part D with hP'
  have hfine : P'.IsFinerThan s.part := sigRefine_isFinerThan A s.part D
  set W' := queueUpdate s.part P' (s.queue.erase D) om with hW'
  -- Every old generator is generated by the new generators.
  have hgen : ∀ Y, (IsStableWrt A s.part Y ∨ Y ∈ s.queue) →
      GenSets (fun Z => IsStableWrt A P' Z ∨ Z ∈ W') Y := by
    rintro Y (hY | hY)
    · exact .base (Or.inl (hY.of_isFinerThan hfine))
    · by_cases hYD : Y = D
      · subst hYD
        exact .base (Or.inl (isStableWrt_sigRefine A s.part Y))
      · have hYc := hq hY
        rw [← biUnion_partsIn hfine hYc]
        refine GenSets.biUnion (partsIn_pairwiseDisjoint P' Y) fun Z hZ => .base (Or.inr ?_)
        exact mem_queueUpdate_of_mem hYc (Finset.mem_erase.mpr ⟨hYD, hY⟩) hZ
  intro X' hX'
  change X' ∈ P'.classes at hX'
  show GenSets (fun Z => IsStableWrt A P' Z ∨ Z ∈ W') X'
  obtain ⟨x, hx⟩ := P'.classes_nonempty hX'
  obtain rfl := FinEquiv.eq_classOf_of_mem hX' hx
  have hXc := s.part.classOf_mem_classes x
  have hXgen : GenSets (fun Z => IsStableWrt A P' Z ∨ Z ∈ W') (s.part.classOf x) :=
    (hinv _ hXc).mono hgen
  have hpart := classOf_mem_partsIn hfine x
  by_cases hmem : P'.classOf x ∈ W'
  · exact .base (Or.inr hmem)
  · rw [hW', mem_queueUpdate_classOf hfine] at hmem
    push Not at hmem
    obtain ⟨hnotW, hrest⟩ := hmem
    by_cases hcard : 1 < (partsIn P' (s.part.classOf x)).card
    · have hom := hrest hnotW hcard
      obtain ⟨hsub, hle⟩ := hvalid _ hXc hcard
      have hothers : ∀ Z ∈ (partsIn P' (s.part.classOf x)).erase (P'.classOf x),
          GenSets (fun Z => IsStableWrt A P' Z ∨ Z ∈ W') Z := by
        intro Z hZ
        obtain ⟨hZne, hZ⟩ := Finset.mem_erase.mp hZ
        refine .base (Or.inr ?_)
        refine mem_queueUpdate_of_split hXc hnotW hcard hZ fun hZo => hZne ?_
        exact Finset.card_le_one.mp hle Z hZo _ hom
      have hU := GenSets.biUnion ((partsIn_pairwiseDisjoint P' _).subset
        (Finset.coe_subset.mpr (Finset.erase_subset _ _))) hothers
      have hsubX : ((partsIn P' (s.part.classOf x)).erase (P'.classOf x)).biUnion id ⊆
          s.part.classOf x := by
        intro y hy
        rw [Finset.mem_biUnion] at hy
        obtain ⟨Z, hZ, hyZ⟩ := hy
        exact (mem_partsIn.mp (Finset.mem_erase.mp hZ).2).2 hyZ
      have := GenSets.diff hXgen hU hsubX
      rwa [sdiff_biUnion_erase_partsIn hfine hXc hpart] at this
    · rw [eq_of_partsIn_card_le_one hfine hXc hpart (by omega)]
      exact hXgen

/-- Queue invariant for PCSA: every class is either queued or already stable. -/
def PCSQueueInv (A : KAutomaton K α Q) (s : PCSState Q) : Prop :=
  ∀ X ∈ s.part.classes, IsStableWrt A s.part X ∨ X ∈ s.queue

/-- The PCSA queue invariant is preserved by PCSA steps. -/
theorem PCSQueueInv.step {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {s s' : PCSState Q}
    (_hstr : PCSStructInv A P₀ s) (hinv : PCSQueueInv A s) (hstep : pcsaStep A s s') :
    PCSQueueInv A s' := by
  obtain ⟨D, hD, om, hpol, rfl⟩ := hstep
  have hfine : (sigRefine A s.part D).IsFinerThan s.part := sigRefine_isFinerThan A s.part D
  intro X' hX'
  change X' ∈ (sigRefine A s.part D).classes at hX'
  show IsStableWrt A (sigRefine A s.part D) X' ∨
    X' ∈ queueUpdate s.part (sigRefine A s.part D) (s.queue.erase D) om
  obtain ⟨x, hx⟩ := (sigRefine A s.part D).classes_nonempty hX'
  obtain rfl := FinEquiv.eq_classOf_of_mem hX' hx
  have hXc := s.part.classOf_mem_classes x
  have hpart := classOf_mem_partsIn hfine x
  by_cases hmem : (sigRefine A s.part D).classOf x ∈
      queueUpdate s.part (sigRefine A s.part D) (s.queue.erase D) om
  · exact Or.inr hmem
  · left
    rw [mem_queueUpdate_classOf hfine] at hmem
    push Not at hmem
    obtain ⟨hnotW, hrest⟩ := hmem
    have hcard : ¬ 1 < (partsIn (sigRefine A s.part D) (s.part.classOf x)).card := by
      intro hcard
      have hmem' := hrest hnotW hcard
      rw [hpol] at hmem'
      exact Finset.notMem_empty _ hmem'
    have heq := eq_of_partsIn_card_le_one hfine hXc hpart (by omega)
    rw [heq]
    by_cases hXD : s.part.classOf x = D
    · rw [hXD]
      exact isStableWrt_sigRefine A s.part D
    · rcases hinv _ hXc with hst | hW
      · exact hst.of_isFinerThan hfine
      · exact absurd (Finset.mem_erase.mpr ⟨hXD, hW⟩) hnotW

/-- Potential invariant with a monotone potential `φ` of class sizes: the extraction count of a
state plus its queue status plus the potential of its class never exceeds one plus the potential
of its initial class. -/
def PCSPotInv (φ : ℕ → ℕ) (P₀ : FinEquiv Q) (s : PCSState Q) : Prop :=
  ∀ p, s.ext p + (if s.part.classOf p ∈ s.queue then 1 else 0) + φ (s.part.classOf p).card ≤
    1 + φ (P₀.classOf p).card

/-- The potential invariant is preserved by every step whose newly queued parts of
non-waiting classes decrease the potential by at least one. -/
theorem PCSPotInv.step {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {φ : ℕ → ℕ} (hmono : Monotone φ)
    {Pol : FinEquiv Q → FinEquiv Q → (Finset Q → Finset (Finset Q)) → Prop}
    (hφ : ∀ P P' om, Pol P P' om → P'.IsFinerThan P → ∀ X ∈ P.classes, ∀ X' ∈ partsIn P' X,
      1 < (partsIn P' X).card → X' ∉ om X → φ X'.card + 1 ≤ φ X.card)
    {s s' : PCSState Q} (hstr : PCSStructInv A P₀ s) (hinv : PCSPotInv φ P₀ s)
    (hstep : PolicyStep A Pol s s') : PCSPotInv φ P₀ s' := by
  obtain ⟨D, hD, om, hpol, rfl⟩ := hstep
  have hfine : (sigRefine A s.part D).IsFinerThan s.part := sigRefine_isFinerThan A s.part D
  intro p
  have hold := hinv p
  have hpart := classOf_mem_partsIn hfine p
  have hXc := s.part.classOf_mem_classes p
  have hsubcard : ((sigRefine A s.part D).classOf p).card ≤ (s.part.classOf p).card :=
    Finset.card_le_card (mem_partsIn.mp hpart).2
  have hmono' := hmono hsubcard
  show (if p ∈ D then s.ext p + 1 else s.ext p) +
      (if (sigRefine A s.part D).classOf p ∈
        queueUpdate s.part (sigRefine A s.part D) (s.queue.erase D) om then 1 else 0) +
      φ ((sigRefine A s.part D).classOf p).card ≤ 1 + φ (P₀.classOf p).card
  have hdec : (sigRefine A s.part D).classOf p ∈
      queueUpdate s.part (sigRefine A s.part D) (s.queue.erase D) om →
      s.part.classOf p ∉ s.queue.erase D →
      φ ((sigRefine A s.part D).classOf p).card + 1 ≤ φ (s.part.classOf p).card := by
    intro hmem hnot
    rw [mem_queueUpdate_classOf hfine] at hmem
    rcases hmem with h1 | ⟨_, h2, h3⟩
    · exact absurd h1 hnot
    · exact hφ _ _ _ hpol hfine _ hXc _ hpart h2 h3
  by_cases hpD : p ∈ D
  · have hDeq : D = s.part.classOf p := FinEquiv.eq_classOf_of_mem (hstr.1 hD) hpD
    have hnot : s.part.classOf p ∉ s.queue.erase D := by
      rw [← hDeq]
      exact Finset.notMem_erase D s.queue
    have hin : s.part.classOf p ∈ s.queue := hDeq ▸ hD
    rw [ite_eq_left hin] at hold
    rw [ite_eq_left hpD]
    by_cases hmem : (sigRefine A s.part D).classOf p ∈
        queueUpdate s.part (sigRefine A s.part D) (s.queue.erase D) om
    · rw [ite_eq_left hmem]
      have := hdec hmem hnot
      omega
    · rw [ite_eq_right hmem]
      omega
  · rw [ite_eq_right hpD]
    by_cases hin : s.part.classOf p ∈ s.queue
    · have hXD : s.part.classOf p ≠ D := fun h => hpD (h ▸ s.part.mem_classOf_self p)
      have hmem : (sigRefine A s.part D).classOf p ∈
          queueUpdate s.part (sigRefine A s.part D) (s.queue.erase D) om :=
        (mem_queueUpdate_classOf hfine p).mpr (Or.inl (Finset.mem_erase.mpr ⟨hXD, hin⟩))
      rw [ite_eq_left hin] at hold
      rw [ite_eq_left hmem]
      omega
    · have hnot : s.part.classOf p ∉ s.queue.erase D := fun h => hin (Finset.mem_of_mem_erase h)
      rw [ite_eq_right hin] at hold
      by_cases hmem : (sigRefine A s.part D).classOf p ∈
          queueUpdate s.part (sigRefine A s.part D) (s.queue.erase D) om
      · rw [ite_eq_left hmem]
        have := hdec hmem hnot
        omega
      · rw [ite_eq_right hmem]
        omega

/-- Work accounting invariant: the total work equals `∑ₚ ext(p) · (inDeg(p) + 1)`. -/
def PCSWorkInv (A : KAutomaton K α Q) (s : PCSState Q) : Prop :=
  s.work = ∑ p, s.ext p * (inDeg A p + 1)

/-- The work accounting invariant is preserved by every step. -/
theorem PCSWorkInv.step {A : KAutomaton K α Q}
    {Pol : FinEquiv Q → FinEquiv Q → (Finset Q → Finset (Finset Q)) → Prop} {s s' : PCSState Q}
    (hinv : PCSWorkInv A s) (hstep : PolicyStep A Pol s s') : PCSWorkInv A s' := by
  obtain ⟨D, -, om, -, rfl⟩ := hstep
  show s.work + ∑ q ∈ D, (inDeg A q + 1) =
    ∑ p, (if p ∈ D then s.ext p + 1 else s.ext p) * (inDeg A p + 1)
  rw [hinv]
  have h : ∀ p, (if p ∈ D then s.ext p + 1 else s.ext p) * (inDeg A p + 1) =
      s.ext p * (inDeg A p + 1) + if p ∈ D then inDeg A p + 1 else 0 := by
    intro p
    by_cases hp : p ∈ D
    · rw [ite_eq_left hp, ite_eq_left hp]
      ring
    · rw [ite_eq_right hp, ite_eq_right hp]
      ring
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_add_distrib (s := Finset.univ),
    Finset.sum_ite_mem, Finset.univ_inter]

/-- Step counting invariant: the number of steps is at most the total number of extractions. -/
theorem PCSState.sum_ext_step {A : KAutomaton K α Q} {P₀ : FinEquiv Q}
    {Pol : FinEquiv Q → FinEquiv Q → (Finset Q → Finset (Finset Q)) → Prop} {s s' : PCSState Q}
    (hstr : PCSStructInv A P₀ s) (hstep : PolicyStep A Pol s s') :
    ∑ p, s.ext p + 1 ≤ ∑ p, s'.ext p := by
  obtain ⟨D, hD, om, -, rfl⟩ := hstep
  show ∑ p, s.ext p + 1 ≤ ∑ p, (if p ∈ D then s.ext p + 1 else s.ext p)
  have h : ∀ p, (if p ∈ D then s.ext p + 1 else s.ext p) = s.ext p + if p ∈ D then 1 else 0 := by
    intro p
    by_cases hp : p ∈ D <;> simp [hp]
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, ← Finset.card_eq_sum_ones]
  have := Finset.card_pos.mpr (s.part.classes_nonempty (hstr.1 hD))
  omega

/-- Combined invariant of every run under a policy with admissible omissions. -/
theorem pcs_run_inv {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {W₀ : Finset (Finset Q)}
    {Pol : FinEquiv Q → FinEquiv Q → (Finset Q → Finset (Finset Q)) → Prop}
    (hPol : ∀ P P' om, Pol P P' om → IsValidOmission P P' om)
    {φ : ℕ → ℕ} (hmono : Monotone φ)
    (hφ : ∀ P P' om, Pol P P' om → P'.IsFinerThan P → ∀ X ∈ P.classes, ∀ X' ∈ partsIn P' X,
      1 < (partsIn P' X).card → X' ∉ om X → φ X'.card + 1 ≤ φ X.card)
    (hW₀ : W₀ ⊆ P₀.classes) (hinit : ∀ X ∈ P₀.classes, IsStableWrt A P₀ X ∨ X ∈ W₀)
    {n : ℕ} {s : PCSState Q} (h : StepRun (PolicyStep A Pol) (pcsInit P₀ W₀) n s) :
    PCSStructInv A P₀ s ∧ PCSGenInv A s ∧ PCSPotInv φ P₀ s ∧ PCSWorkInv A s ∧
      n ≤ ∑ p, s.ext p := by
  refine StepRun.inv (I := fun n s => PCSStructInv A P₀ s ∧ PCSGenInv A s ∧ PCSPotInv φ P₀ s ∧
    PCSWorkInv A s ∧ n ≤ ∑ p, s.ext p) ?_ ?_ h
  · refine ⟨⟨hW₀, FinEquiv.isFinerThan_refl _, fun R _ hR₀ => hR₀⟩, ?_, ?_, ?_, ?_⟩
    · intro X hX
      rcases hinit X hX with h1 | h1
      · exact .base (Or.inl h1)
      · exact .base (Or.inr h1)
    · intro p
      show 0 + (if P₀.classOf p ∈ W₀ then 1 else 0) + φ (P₀.classOf p).card ≤
        1 + φ (P₀.classOf p).card
      split_ifs <;> omega
    · show 0 = ∑ p : Q, 0 * (inDeg A p + 1)
      simp
    · exact Nat.zero_le _
  · rintro n s s' - ⟨hstr, hgen, hpot, hwork, hn⟩ hstep
    have := PCSState.sum_ext_step hstr hstep
    exact ⟨hstr.step hstep, PCSGenInv.step hPol hstr hgen hstep,
      PCSPotInv.step hmono hφ hstr hpot hstep, hwork.step hstep, by omega⟩

/-- The PCSA queue invariant holds along every PCSA run. -/
theorem pcsa_run_queueInv {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {W₀ : Finset (Finset Q)}
    (hW₀ : W₀ ⊆ P₀.classes) (hinit : ∀ X ∈ P₀.classes, IsStableWrt A P₀ X ∨ X ∈ W₀)
    {n : ℕ} {s : PCSState Q} (h : StepRun (pcsaStep A) (pcsInit P₀ W₀) n s) :
    PCSStructInv A P₀ s ∧ PCSQueueInv A s := by
  refine StepRun.inv (I := fun _ s => PCSStructInv A P₀ s ∧ PCSQueueInv A s) ?_ ?_ h
  · exact ⟨⟨hW₀, FinEquiv.isFinerThan_refl _, fun R _ hR₀ => hR₀⟩, hinit⟩
  rintro n s s' - ⟨hstr, hq⟩ hstep
  exact ⟨hstr.step hstep, hq.step hstr hstep⟩

/-- At a terminal state (empty queue) satisfying the structural invariant and stability with
respect to all classes, the partition is the coarsest congruence below `P₀`. -/
theorem pcs_terminal_of_stable {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {s : PCSState Q}
    (hfin : ∀ p q, P₀.rel p q → A.final p = A.final q) (hstr : PCSStructInv A P₀ s)
    (hstab : ∀ X ∈ s.part.classes, IsStableWrt A s.part X) :
    IsCongruenceEqs A s.part ∧ s.part.IsFinerThan P₀ ∧
      ∀ R : FinEquiv Q, IsCongruenceEqs A R → R.IsFinerThan P₀ → R.IsFinerThan s.part :=
  ⟨(isCongruenceEqs_iff_stable A s.part).mpr
      ⟨hstab, fun p q hpq => hfin p q (hstr.2.1 p q hpq)⟩, hstr.2.1, hstr.2.2⟩

/-- PCSA splitting with the identity potential: a newly queued part of a split class is strictly
smaller. -/
theorem noOmission_potential {P P' : FinEquiv Q} {om : Finset Q → Finset (Finset Q)}
    (_ : NoOmission P P' om) (_ : P'.IsFinerThan P) :
    ∀ X ∈ P.classes, ∀ X' ∈ partsIn P' X, 1 < (partsIn P' X).card → X' ∉ om X →
      X'.card + 1 ≤ X.card :=
  fun _ _ _ hX' hcard _ => card_lt_of_one_lt_partsIn hX' hcard

/-- FPCSA splitting with the logarithmic potential: a newly queued part of a split class has at
most half its size, so its `log₂` size drops by one (the halving step of Theorem 6.4). -/
theorem largestOmission_potential {P P' : FinEquiv Q} {om : Finset Q → Finset (Finset Q)}
    (h : IsLargestOmission P P' om) (_ : P'.IsFinerThan P) :
    ∀ X ∈ P.classes, ∀ X' ∈ partsIn P' X, 1 < (partsIn P' X).card → X' ∉ om X →
      Nat.log 2 X'.card + 1 ≤ Nat.log 2 X.card := by
  intro X hX X' hX' hcard hnot
  obtain ⟨L, hL, hom, hmax⟩ := h X hX hcard
  have hne : X' ≠ L := fun heq => hnot (by rw [hom, heq]; exact Finset.mem_singleton_self L)
  have h2 := two_mul_card_le_of_partsIn hX' hL hne (hmax X' hX')
  have hpos := card_pos_of_mem_partsIn hX'
  calc Nat.log 2 X'.card + 1 = Nat.log 2 (X'.card * 2) := (Nat.log_mul_base (by norm_num)
        (by omega)).symm
    _ ≤ Nat.log 2 X.card := Nat.log_mono_right (by omega)

end PCS

/-! ## Section B5: Run-Level Helpers for Predecessor Class Split Runs -/

section PCSRuns

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K] [Fintype α] [DecidableEq K]

/-- Termwise comparison of finite sums of natural numbers. -/
theorem nat_sum_le_sum {ι : Type} {s : Finset ι} {f g : ι → ℕ} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 := h a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      omega

/-- The work accounting invariant turns a uniform bound `B` on extraction counts into the bound
`work ≤ B · ∑ₚ (inDeg(p) + 1)`. -/
theorem work_le_of_ext_le {A : KAutomaton K α Q} {s : PCSState Q} (hw : PCSWorkInv A s) {B : ℕ}
    (h : ∀ p, s.ext p ≤ B) : s.work ≤ B * ∑ p, (inDeg A p + 1) := by
  rw [hw, Finset.mul_sum]
  exact nat_sum_le_sum fun p _ => Nat.mul_le_mul_right _ (h p)

/-- For every pair of partitions there is a largest-part omission choice. -/
theorem exists_isLargestOmission (P P' : FinEquiv Q) :
    ∃ om : Finset Q → Finset (Finset Q), IsLargestOmission P P' om := by
  have key : ∀ X : Finset Q, ∃ S : Finset (Finset Q), X ∈ P.classes →
      1 < (partsIn P' X).card →
        ∃ L ∈ partsIn P' X, S = {L} ∧ ∀ Y ∈ partsIn P' X, Y.card ≤ L.card := by
    intro X
    by_cases h : 1 < (partsIn P' X).card
    · obtain ⟨L, hL, hmax⟩ :=
        Finset.exists_max_image (partsIn P' X) Finset.card (Finset.card_pos.mp (by omega))
      exact ⟨{L}, fun _ _ => ⟨L, hL, rfl, hmax⟩⟩
    · exact ⟨∅, fun _ h' => absurd h' h⟩
  choose om hom using key
  exact ⟨om, fun X hX hc => hom X hX hc⟩

/-- If every run has length at most `B` and the policy allows some omission choice for every
pair of partitions, then some run reaches an empty queue. -/
theorem pcs_exists_terminal {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {W₀ : Finset (Finset Q)}
    {Pol : FinEquiv Q → FinEquiv Q → (Finset Q → Finset (Finset Q)) → Prop}
    (hex : ∀ P P', ∃ om, Pol P P' om) (B : ℕ)
    (hB : ∀ n s, StepRun (PolicyStep A Pol) (pcsInit P₀ W₀) n s → n ≤ B) :
    ∃ n s, StepRun (PolicyStep A Pol) (pcsInit P₀ W₀) n s ∧ s.queue = ∅ := by
  refine StepRun.exists_terminal (fun s : PCSState Q => s.queue = ∅) B hB fun n s _ hne => ?_
  obtain ⟨D, hD⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨om, hom⟩ := hex s.part (sigRefine A s.part D)
  exact ⟨_, D, hD, om, hom, rfl⟩

/-- Building one policy step from an explicitly computed refined partition `P` and queue `W`;
the extraction counters and work are those of `pcsNext`. -/
theorem policyStep_of {A : KAutomaton K α Q}
    {Pol : FinEquiv Q → FinEquiv Q → (Finset Q → Finset (Finset Q)) → Prop} {s : PCSState Q}
    {D : Finset Q} {om : Finset Q → Finset (Finset Q)} {P : FinEquiv Q} {W : Finset (Finset Q)}
    (hD : D ∈ s.queue) (hP : sigRefine A s.part D = P) (hpol : Pol s.part P om)
    (hW : queueUpdate s.part P (s.queue.erase D) om = W) :
    PolicyStep A Pol s ⟨P, W, (pcsNext A s D om).ext, (pcsNext A s D om).work⟩ := by
  subst hP hW
  exact ⟨D, hD, om, hpol, rfl⟩

end PCSRuns

/-! ## Section B6: The Domain Split Algorithm (DSA) -/

section DSA

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K] [Fintype α] [DecidableEq K]

/-- Key of the Domain Split step on a class `C`: states of `C` are keyed by their global
signature with respect to the current partition, and states outside `C` share one key. -/
def dsaKey (A : KAutomaton K α Q) (P : FinEquiv Q) (C : Finset Q) (p : Q) : Option (Q → α → K) :=
  if p ∈ C then some (gsig A P p) else none

/-- One Domain Split refinement: split the class `C` by global signatures. -/
def dsaRefine (A : KAutomaton K α Q) (P : FinEquiv Q) (C : Finset Q) : FinEquiv Q :=
  P.refineBy (dsaKey A P C)

/-- A Domain Split refinement is finer than the original partition. -/
theorem dsaRefine_isFinerThan (A : KAutomaton K α Q) (P : FinEquiv Q) (C : Finset Q) :
    (dsaRefine A P C).IsFinerThan P :=
  FinEquiv.refineBy_isFinerThan P _

/-- **Proposition 4.2 (Domain Split step):** a congruence finer than `P` stays finer than the
Domain Split refinement of any class of `P`. -/
theorem isFinerThan_dsaRefine {A : KAutomaton K α Q} {P R : FinEquiv Q}
    (hR : IsCongruenceEqs A R) (hRP : R.IsFinerThan P) {C : Finset Q} (hC : C ∈ P.classes) :
    R.IsFinerThan (dsaRefine A P C) := by
  refine FinEquiv.isFinerThan_refineBy hRP fun p q hpq => ?_
  have hPpq := hRP p q hpq
  unfold dsaKey
  by_cases hp : p ∈ C
  · have hq : q ∈ C := (P.mem_same_class_iff hC hp).mpr hPpq
    rw [ite_eq_left hp, ite_eq_left hq]
    exact congrArg some (funext fun r =>
      isStableWrt_of_congruence_coarser_class hR hRP (P.classOf_mem_classes r) p q hpq)
  · have hq : q ∉ C := fun hq => hp ((P.mem_same_class_iff hC hq).mpr (P.iseqv.symm hPpq))
    rw [ite_eq_right hp, ite_eq_right hq]

/-- Outside the processed class, Domain Split refinement does not change classes. -/
theorem dsaRefine_classOf_of_not_mem {A : KAutomaton K α Q} {P : FinEquiv Q} {C : Finset Q}
    (hC : C ∈ P.classes) {x : Q} (hx : x ∉ C) : (dsaRefine A P C).classOf x = P.classOf x := by
  ext y
  rw [FinEquiv.mem_classOf, FinEquiv.mem_classOf]
  refine ⟨fun h => h.1, fun h => (FinEquiv.refineBy_rel _ _ _ _).mpr ⟨h, ?_⟩⟩
  have hy : y ∉ C := fun hy => hx ((P.mem_same_class_iff hC hy).mpr (P.iseqv.symm h))
  simp only [dsaKey, ite_eq_right hx, ite_eq_right hy]

/-- Every class other than the processed one survives a Domain Split refinement. -/
theorem mem_dsaRefine_classes_of_ne {A : KAutomaton K α Q} {P : FinEquiv Q} {C X : Finset Q}
    (hC : C ∈ P.classes) (hX : X ∈ P.classes) (hXC : X ≠ C) :
    X ∈ (dsaRefine A P C).classes := by
  obtain ⟨x, hx⟩ := P.classes_nonempty hX
  have hxC : x ∉ C := fun h =>
    hXC ((FinEquiv.eq_classOf_of_mem hX hx).trans (FinEquiv.eq_classOf_of_mem hC h).symm)
  rw [FinEquiv.eq_classOf_of_mem hX hx, ← dsaRefine_classOf_of_not_mem (A := A) hC hxC]
  exact FinEquiv.classOf_mem_classes _ x

/-- If the processed class is not split, the partition is unchanged. -/
theorem dsaRefine_eq_of_partsIn_card_le_one {A : KAutomaton K α Q} {P : FinEquiv Q}
    {C : Finset Q} (hC : C ∈ P.classes) (h : (partsIn (dsaRefine A P C) C).card ≤ 1) :
    dsaRefine A P C = P := by
  have hfine := dsaRefine_isFinerThan A P C
  refine FinEquiv.ext fun p q => ⟨fun h' => h'.1, fun hpq => ?_⟩
  by_cases hp : p ∈ C
  · have hpart := classOf_mem_partsIn hfine p
    rw [← FinEquiv.eq_classOf_of_mem hC hp] at hpart
    have heq := eq_of_partsIn_card_le_one hfine hC hpart h
    have hq : q ∈ C := (P.mem_same_class_iff hC hp).mpr hpq
    rw [← heq] at hq
    exact ((dsaRefine A P C).mem_classOf p q).mp hq
  · have hq : q ∈ P.classOf p := (P.mem_classOf p q).mpr hpq
    rw [← dsaRefine_classOf_of_not_mem (A := A) hC hp] at hq
    exact ((dsaRefine A P C).mem_classOf p q).mp hq

/-- If the processed class is not split, all its states have the same global signature. -/
theorem gsig_eq_of_partsIn_card_le_one {A : KAutomaton K α Q} {P : FinEquiv Q} {C : Finset Q}
    (hC : C ∈ P.classes) (h : (partsIn (dsaRefine A P C) C).card ≤ 1) {p q : Q} (hp : p ∈ C)
    (hq : q ∈ C) : gsig A P p = gsig A P q := by
  have hrel : (dsaRefine A P C).rel p q := by
    rw [dsaRefine_eq_of_partsIn_card_le_one hC h]
    exact (P.mem_same_class_iff hC hp).mp hq
  have hk := ((FinEquiv.refineBy_rel _ _ _ _).mp hrel).2
  simp only [dsaKey, ite_eq_left hp, ite_eq_left hq, Option.some.injEq] at hk
  exact hk

/-- If the processed class is split, the number of classes strictly increases. -/
theorem classes_card_lt_dsaRefine {A : KAutomaton K α Q} {P : FinEquiv Q} {C : Finset Q}
    (hC : C ∈ P.classes) (h : 1 < (partsIn (dsaRefine A P C) C).card) :
    P.classes.card < (dsaRefine A P C).classes.card := by
  refine FinEquiv.classes_card_lt_of_strict_finer (dsaRefine_isFinerThan A P C) fun heq => ?_
  rw [heq, partsIn_self hC, Finset.card_singleton] at h
  exact absurd h (lt_irrefl 1)

/-- State of a Domain Split run: current partition, classes still to be processed in the
current round, classes scheduled for the next round, whether the current round has split a
class, the number of started rounds, per-state extraction counters, and accumulated work. -/
structure DSAState (Q : Type) where
  -- Current partition.
  part : FinEquiv Q
  -- Classes still to be processed in the current round.
  cur : Finset (Finset Q)
  -- Classes scheduled for the next round.
  next : Finset (Finset Q)
  -- Whether some class has been split during the current round.
  dirty : Bool
  -- Number of rounds started so far.
  rounds : ℕ
  -- Number of processed classes containing each state.
  ext : Q → ℕ
  -- Number of inspected outgoing transitions and processed states so far.
  work : ℕ

/-- Processing one class `C` of the current round: split it by global signatures, schedule its
non-singleton parts (or `C` itself, if it is not split) for the next round. -/
def dsaProcess (A : KAutomaton K α Q) (s : DSAState Q) (C : Finset Q) : DSAState Q where
  part := dsaRefine A s.part C
  cur := s.cur.erase C
  next := s.next ∪ (partsIn (dsaRefine A s.part C) C).filter fun Y => 1 < Y.card
  dirty := s.dirty || decide (1 < (partsIn (dsaRefine A s.part C) C).card)
  rounds := s.rounds
  ext := fun p => if p ∈ C then s.ext p + 1 else s.ext p
  work := s.work + ∑ p ∈ C, (outDeg A p + 1)

/-- Starting a new round: the scheduled classes become the classes of the current round. -/
def dsaNewRound (s : DSAState Q) : DSAState Q :=
  { s with cur := s.next, next := ∅, dirty := false, rounds := s.rounds + 1 }

/-- One step of the Domain Split Algorithm: process any class of the current round, or start a
new round once the current round is exhausted and has split some class. -/
def dsaStep (A : KAutomaton K α Q) (s s' : DSAState Q) : Prop :=
  (∃ C ∈ s.cur, s' = dsaProcess A s C) ∨ (s.cur = ∅ ∧ s.dirty = true ∧ s' = dsaNewRound s)

/-- The initial state of a Domain Split run, inside its first round. -/
def dsaInit (P₀ : FinEquiv Q) (W₀ : Finset (Finset Q)) : DSAState Q :=
  ⟨P₀, W₀, ∅, false, 1, fun _ => 0, 0⟩

/-- Invariant of Domain Split runs. -/
structure DSAInv (A : KAutomaton K α Q) (P₀ : FinEquiv Q) (s : DSAState Q) : Prop where
  -- Classes of the current round are current classes.
  cur_sub : s.cur ⊆ s.part.classes
  -- Scheduled classes are current classes.
  next_sub : s.next ⊆ s.part.classes
  -- No class is both in the current round and scheduled.
  next_not_cur : ∀ X ∈ s.next, X ∉ s.cur
  -- The partition refines `P₀`.
  fine : s.part.IsFinerThan P₀
  -- Every congruence finer than `P₀` is finer than the partition (Proposition 4.2).
  coarse : ∀ R : FinEquiv Q, IsCongruenceEqs A R → R.IsFinerThan P₀ → R.IsFinerThan s.part
  -- Every non-singleton class is in the current round or scheduled.
  cover : ∀ X ∈ s.part.classes, 1 < X.card → X ∈ s.cur ∨ X ∈ s.next
  -- In a round without splits, the scheduled classes have constant global signatures.
  stable : s.dirty = false → ∀ X ∈ s.next, ∀ p ∈ X, ∀ q ∈ X, gsig A s.part p = gsig A s.part q
  -- Each completed round except the last has split at least one class.
  rounds_le : s.rounds + P₀.classes.card ≤ s.part.classes.card + (if s.dirty then 0 else 1)
  -- At most one class containing a given state is processed per round.
  ext_le : ∀ p, s.ext p + (if s.part.classOf p ∈ s.cur then 1 else 0) ≤ s.rounds
  -- Work accounting.
  work_eq : s.work = ∑ p, s.ext p * (outDeg A p + 1)

/-- The Domain Split invariant is preserved by processing a class of the current round. -/
theorem DSAInv.process {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {s : DSAState Q}
    (hinv : DSAInv A P₀ s) {C : Finset Q} (hCcur : C ∈ s.cur) :
    DSAInv A P₀ (dsaProcess A s C) := by
  have hC : C ∈ s.part.classes := hinv.cur_sub hCcur
  have hfine := dsaRefine_isFinerThan A s.part C
  -- A part of `C` is never a class of the current round other than `C`.
  have hpart_not_cur : ∀ X ∈ partsIn (dsaRefine A s.part C) C, X ∉ s.cur.erase C := by
    intro X hX hXcur
    obtain ⟨hXne, hXcur⟩ := Finset.mem_erase.mp hXcur
    obtain ⟨x, hx⟩ := (dsaRefine A s.part C).classes_nonempty (mem_partsIn.mp hX).1
    exact hXne ((FinEquiv.eq_classOf_of_mem (hinv.cur_sub hXcur) hx).trans
      (FinEquiv.eq_classOf_of_mem hC ((mem_partsIn.mp hX).2 hx)).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨hXC, hX⟩ := Finset.mem_erase.mp hX
    exact mem_dsaRefine_classes_of_ne hC (hinv.cur_sub hX) hXC
  · intro X hX
    rcases Finset.mem_union.mp hX with hX | hX
    · exact mem_dsaRefine_classes_of_ne hC (hinv.next_sub hX)
        fun h => hinv.next_not_cur X hX (h ▸ hCcur)
    · exact (mem_partsIn.mp (Finset.mem_filter.mp hX).1).1
  · intro X hX
    rcases Finset.mem_union.mp hX with hX | hX
    · exact fun h => hinv.next_not_cur X hX (Finset.mem_of_mem_erase h)
    · exact hpart_not_cur X (Finset.mem_filter.mp hX).1
  · exact FinEquiv.isFinerThan_trans hfine hinv.fine
  · exact fun R hR hR₀ => isFinerThan_dsaRefine hR (hinv.coarse R hR hR₀) hC
  · intro X hX hcard
    change X ∈ (dsaRefine A s.part C).classes at hX
    obtain ⟨x, hx⟩ := (dsaRefine A s.part C).classes_nonempty hX
    have hXeq := FinEquiv.eq_classOf_of_mem hX hx
    by_cases hxC : x ∈ C
    · right
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hcard⟩)
      have hmem := classOf_mem_partsIn hfine x
      rw [← FinEquiv.eq_classOf_of_mem hC hxC] at hmem
      rw [hXeq]
      exact hmem
    · change X ∈ s.cur.erase C ∨
        X ∈ s.next ∪ (partsIn (dsaRefine A s.part C) C).filter fun Y => 1 < Y.card
      rw [hXeq, dsaRefine_classOf_of_not_mem hC hxC] at hcard ⊢
      rcases hinv.cover _ (s.part.classOf_mem_classes x) hcard with h | h
      · refine Or.inl (Finset.mem_erase.mpr ⟨fun h' => hxC ?_, h⟩)
        exact h' ▸ s.part.mem_classOf_self x
      · exact Or.inr (Finset.mem_union_left _ h)
  · intro h X hX p hp q hq
    change (s.dirty || decide (1 < (partsIn (dsaRefine A s.part C) C).card)) = false at h
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    have hle : (partsIn (dsaRefine A s.part C) C).card ≤ 1 := by omega
    change gsig A (dsaRefine A s.part C) p = gsig A (dsaRefine A s.part C) q
    rw [dsaRefine_eq_of_partsIn_card_le_one hC hle]
    rcases Finset.mem_union.mp hX with hX | hX
    · exact hinv.stable h.1 X hX p hp q hq
    · have hsub := (mem_partsIn.mp (Finset.mem_filter.mp hX).1).2
      exact gsig_eq_of_partsIn_card_le_one hC hle (hsub hp) (hsub hq)
  · change s.rounds + P₀.classes.card ≤ (dsaRefine A s.part C).classes.card +
      (if (s.dirty || decide (1 < (partsIn (dsaRefine A s.part C) C).card)) then 0 else 1)
    have h1 := hinv.rounds_le
    by_cases hsplit : 1 < (partsIn (dsaRefine A s.part C) C).card
    · have h2 := classes_card_lt_dsaRefine hC hsplit
      rw [show (s.dirty || decide (1 < (partsIn (dsaRefine A s.part C) C).card)) = true by
        simp [hsplit], ite_eq_left rfl]
      split_ifs at h1 <;> omega
    · rw [show (s.dirty || decide (1 < (partsIn (dsaRefine A s.part C) C).card)) = s.dirty by
        simp [hsplit], dsaRefine_eq_of_partsIn_card_le_one hC (by omega)]
      exact h1
  · intro p
    change (if p ∈ C then s.ext p + 1 else s.ext p) +
        (if (dsaRefine A s.part C).classOf p ∈ s.cur.erase C then 1 else 0) ≤ s.rounds
    have hold := hinv.ext_le p
    by_cases hp : p ∈ C
    · have hCp := FinEquiv.eq_classOf_of_mem hC hp
      rw [← hCp, ite_eq_left hCcur] at hold
      have hnot : (dsaRefine A s.part C).classOf p ∉ s.cur.erase C := by
        refine hpart_not_cur _ ?_
        have hmem := classOf_mem_partsIn hfine p
        rw [← hCp] at hmem
        exact hmem
      rw [ite_eq_left hp, ite_eq_right hnot]
      omega
    · rw [dsaRefine_classOf_of_not_mem hC hp, ite_eq_right hp]
      have hne : s.part.classOf p ≠ C := fun h => hp (h ▸ s.part.mem_classOf_self p)
      by_cases hin : s.part.classOf p ∈ s.cur
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hne, hin⟩)]
        rw [ite_eq_left hin] at hold
        exact hold
      · rw [ite_eq_right fun h => hin (Finset.mem_of_mem_erase h)]
        rw [ite_eq_right hin] at hold
        exact hold
  · change s.work + ∑ p ∈ C, (outDeg A p + 1) =
      ∑ p, (if p ∈ C then s.ext p + 1 else s.ext p) * (outDeg A p + 1)
    rw [hinv.work_eq]
    have h : ∀ p, (if p ∈ C then s.ext p + 1 else s.ext p) * (outDeg A p + 1) =
        s.ext p * (outDeg A p + 1) + if p ∈ C then outDeg A p + 1 else 0 := by
      intro p
      by_cases hp : p ∈ C
      · rw [ite_eq_left hp, ite_eq_left hp]
        ring
      · rw [ite_eq_right hp, ite_eq_right hp]
        ring
    rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_add_distrib (s := Finset.univ),
      Finset.sum_ite_mem, Finset.univ_inter]

/-- The Domain Split invariant is preserved by starting a new round. -/
theorem DSAInv.newRound {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {s : DSAState Q}
    (hinv : DSAInv A P₀ s) (hcur : s.cur = ∅) (hdirty : s.dirty = true) :
    DSAInv A P₀ (dsaNewRound s) := by
  refine ⟨hinv.next_sub, Finset.empty_subset _, fun X hX => absurd hX (Finset.notMem_empty X),
    hinv.fine, hinv.coarse, fun X hX hcard => ?_, fun _ X hX => absurd hX (Finset.notMem_empty X),
    ?_, fun p => ?_, hinv.work_eq⟩
  · rcases hinv.cover X hX hcard with h | h
    · rw [hcur] at h
      exact absurd h (Finset.notMem_empty X)
    · exact Or.inl h
  · change s.rounds + 1 + P₀.classes.card ≤ s.part.classes.card + (if false = true then 0 else 1)
    have h1 := hinv.rounds_le
    rw [hdirty, ite_eq_left rfl] at h1
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · change s.ext p + (if s.part.classOf p ∈ s.next then 1 else 0) ≤ s.rounds + 1
    have h1 := hinv.ext_le p
    rw [hcur, ite_eq_right (Finset.notMem_empty _)] at h1
    split_ifs <;> omega

/-- Combined invariant of every Domain Split run: the invariant `DSAInv`, plus the step count
bound `n + 1 ≤ ∑ₚ ext(p) + rounds`. -/
theorem dsa_run_inv {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {W₀ : Finset (Finset Q)}
    (hW₀ : W₀ ⊆ P₀.classes) (hcov : ∀ X ∈ P₀.classes, 1 < X.card → X ∈ W₀) {n : ℕ}
    {s : DSAState Q} (h : StepRun (dsaStep A) (dsaInit P₀ W₀) n s) :
    DSAInv A P₀ s ∧ n + 1 ≤ ∑ p, s.ext p + s.rounds := by
  refine StepRun.inv (I := fun n s => DSAInv A P₀ s ∧ n + 1 ≤ ∑ p, s.ext p + s.rounds) ?_ ?_ h
  · refine ⟨⟨hW₀, Finset.empty_subset _, fun X hX => absurd hX (Finset.notMem_empty X),
      FinEquiv.isFinerThan_refl _, fun R _ hR₀ => hR₀, fun X hX hc => Or.inl (hcov X hX hc),
      fun _ X hX => absurd hX (Finset.notMem_empty X), ?_, fun p => ?_, ?_⟩, ?_⟩
    · change 1 + P₀.classes.card ≤ P₀.classes.card + (if false = true then 0 else 1)
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · change 0 + (if P₀.classOf p ∈ W₀ then 1 else 0) ≤ 1
      split_ifs <;> omega
    · change 0 = ∑ p : Q, 0 * (outDeg A p + 1)
      simp
    · change 0 + 1 ≤ ∑ p : Q, (0 : ℕ) + 1
      simp
  · rintro n s s' - ⟨hinv, hn⟩ (⟨C, hC, rfl⟩ | ⟨hcur, hdirty, rfl⟩)
    · refine ⟨hinv.process hC, ?_⟩
      change n + 1 + 1 ≤ ∑ p, (if p ∈ C then s.ext p + 1 else s.ext p) + s.rounds
      have h : ∀ p, (if p ∈ C then s.ext p + 1 else s.ext p) =
          s.ext p + if p ∈ C then 1 else 0 := by
        intro p
        by_cases hp : p ∈ C <;> simp [hp]
      rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter, ← Finset.card_eq_sum_ones]
      have := Finset.card_pos.mpr (s.part.classes_nonempty (hinv.cur_sub hC))
      omega
    · exact ⟨hinv.newRound hcur hdirty, by change n + 1 + 1 ≤ ∑ p, s.ext p + (s.rounds + 1); omega⟩

/-- **Domain Split correctness:** at a terminal state (empty round without splits), the partition
is a congruence finer than `P₀` and coarser than every congruence finer than `P₀`. -/
theorem dsa_terminal {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {s : DSAState Q}
    (hfin : ∀ p q, P₀.rel p q → A.final p = A.final q) (hinv : DSAInv A P₀ s)
    (hcur : s.cur = ∅) (hdirty : s.dirty = false) :
    IsCongruenceEqs A s.part ∧ s.part.IsFinerThan P₀ ∧
      ∀ R : FinEquiv Q, IsCongruenceEqs A R → R.IsFinerThan P₀ → R.IsFinerThan s.part := by
  refine ⟨(isCongruenceEqs_iff_gsig A s.part fun p q hpq => hfin p q (hinv.fine p q hpq)).mpr
    fun p q hpq => ?_, hinv.fine, hinv.coarse⟩
  have hp := s.part.mem_classOf_self p
  have hq := (s.part.mem_classOf p q).mpr hpq
  by_cases hcard : 1 < (s.part.classOf p).card
  · rcases hinv.cover _ (s.part.classOf_mem_classes p) hcard with h | h
    · rw [hcur] at h
      exact absurd h (Finset.notMem_empty _)
    · exact hinv.stable hdirty _ h p hp q hq
  · rw [Finset.card_le_one.mp (by omega) p hp q hq]

/-- Along every Domain Split run, `rounds ≤ |P| + 1 - |P₀|` and each state is processed at most
`rounds` times. -/
theorem DSAInv.ext_le_rounds {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {s : DSAState Q}
    (hinv : DSAInv A P₀ s) (p : Q) : s.ext p ≤ s.rounds := by
  have := hinv.ext_le p
  omega

/-- The number of rounds is bounded by the number of classes that can still be created. -/
theorem DSAInv.rounds_add_le {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {s : DSAState Q}
    (hinv : DSAInv A P₀ s) : s.rounds + P₀.classes.card ≤ Fintype.card Q + 1 := by
  have h1 := hinv.rounds_le
  have h2 := FinEquiv.classes_card_le_card s.part
  split_ifs at h1 <;> omega

/-- The Domain Split work invariant turns a bound on extraction counts into a work bound. -/
theorem DSAInv.work_le {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {s : DSAState Q}
    (hinv : DSAInv A P₀ s) {B : ℕ} (h : ∀ p, s.ext p ≤ B) :
    s.work ≤ B * ∑ p, (outDeg A p + 1) := by
  rw [hinv.work_eq, Finset.mul_sum]
  exact nat_sum_le_sum fun p _ => Nat.mul_le_mul_right _ (h p)

/-- Some Domain Split run reaches a terminal state. -/
theorem dsa_exists_terminal {A : KAutomaton K α Q} {P₀ : FinEquiv Q} {W₀ : Finset (Finset Q)}
    (hW₀ : W₀ ⊆ P₀.classes) (hcov : ∀ X ∈ P₀.classes, 1 < X.card → X ∈ W₀) :
    ∃ n s, StepRun (dsaStep A) (dsaInit P₀ W₀) n s ∧ s.cur = ∅ ∧ s.dirty = false := by
  have hB : ∀ n s, StepRun (dsaStep A) (dsaInit P₀ W₀) n s →
      n ≤ (Fintype.card Q + 1) * (Fintype.card Q + 1) := by
    intro n s h
    obtain ⟨hinv, hn⟩ := dsa_run_inv hW₀ hcov h
    have hr := hinv.rounds_add_le
    have hsum : ∑ p, s.ext p ≤ ∑ _p : Q, (Fintype.card Q + 1) :=
      nat_sum_le_sum fun p _ => (hinv.ext_le_rounds p).trans (by omega)
    rw [Finset.sum_const_nat fun _ _ => rfl, Finset.card_univ] at hsum
    nlinarith
  have hprog : ∀ n s, StepRun (dsaStep A) (dsaInit P₀ W₀) n s →
      ¬ (s.cur = ∅ ∧ s.dirty = false) → ∃ s', dsaStep A s s' := by
    intro n s _ hterm
    by_cases hcur : s.cur = ∅
    · have hd : s.dirty = true := by
        cases hd : s.dirty
        · exact absurd ⟨hcur, hd⟩ hterm
        · rfl
      exact ⟨_, Or.inr ⟨hcur, hd, rfl⟩⟩
    · obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hcur
      exact ⟨_, Or.inl ⟨C, hC, rfl⟩⟩
  obtain ⟨n, s, hrun, hs⟩ := StepRun.exists_terminal
    (fun s : DSAState Q => s.cur = ∅ ∧ s.dirty = false) _ hB hprog
  exact ⟨n, s, hrun, hs.1, hs.2⟩

end DSA

/-! ## Section C1: The Augmented Initial Partition and Queue -/

section AugmentedInstance

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- The class `Q` of all true states in the augmented state space. -/
def trueClass (Q : Type) [Fintype Q] [DecidableEq Q] : Finset (AugState Q) :=
  Finset.univ.image AugState.trueState

/-- The initial queue `W₀ = {Q, {t}}` of the predecessor class split algorithms. -/
def augPcsQueue (Q : Type) [Fintype Q] [DecidableEq Q] : Finset (Finset (AugState Q)) :=
  {trueClass Q, {AugState.finalState}}

/-- The initial queue `{Q}` of the Domain Split Algorithm. -/
def augDsaQueue (Q : Type) [Fintype Q] [DecidableEq Q] : Finset (Finset (AugState Q)) :=
  {trueClass Q}

/-- Membership in the true class. -/
theorem mem_trueClass {s : AugState Q} : s ∈ trueClass Q ↔ ∃ q, s = .trueState q := by
  simp only [trueClass, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨q, h⟩ => ⟨q, h.symm⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩⟩

/-- In `P₀`, the class of every true state is the true class. -/
theorem augInitialPartition_classOf_trueState (q : Q) :
    (augInitialPartition Q).classOf (.trueState q) = trueClass Q := by
  ext s
  rw [FinEquiv.mem_classOf, mem_trueClass]
  cases s with
  | initState => exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩
  | finalState => exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩
  | trueState r => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => trivial⟩

/-- In `P₀`, the class of `i` is `{i}`. -/
theorem augInitialPartition_classOf_initState :
    (augInitialPartition Q).classOf .initState = {.initState} :=
  (liftEquivToAug_isEq10 _).1

/-- In `P₀`, the class of `t` is `{t}`. -/
theorem augInitialPartition_classOf_finalState :
    (augInitialPartition Q).classOf .finalState = {.finalState} :=
  (liftEquivToAug_isEq10 _).2

/-- The classes of `P₀` are `{i}`, `Q`, and `{t}`. -/
theorem augInitialPartition_classes_cases {X : Finset (AugState Q)}
    (hX : X ∈ (augInitialPartition Q).classes) :
    X = {.initState} ∨ X = trueClass Q ∨ X = {.finalState} := by
  rw [FinEquiv.classes, Finset.mem_image] at hX
  obtain ⟨s, _, rfl⟩ := hX
  cases s with
  | initState => exact Or.inl augInitialPartition_classOf_initState
  | trueState q => exact Or.inr (Or.inl (augInitialPartition_classOf_trueState q))
  | finalState => exact Or.inr (Or.inr augInitialPartition_classOf_finalState)

/-- With at least one true state, the true class is a class of `P₀`. -/
theorem trueClass_mem_classes [Nonempty Q] : trueClass Q ∈ (augInitialPartition Q).classes := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  rw [← augInitialPartition_classOf_trueState q]
  exact FinEquiv.classOf_mem_classes _ _

/-- `{i}` is a class of `P₀`. -/
theorem singleton_initState_mem_classes :
    ({.initState} : Finset (AugState Q)) ∈ (augInitialPartition Q).classes := by
  rw [← augInitialPartition_classOf_initState]
  exact FinEquiv.classOf_mem_classes _ _

/-- `{t}` is a class of `P₀`. -/
theorem singleton_finalState_mem_classes :
    ({.finalState} : Finset (AugState Q)) ∈ (augInitialPartition Q).classes := by
  rw [← augInitialPartition_classOf_finalState]
  exact FinEquiv.classOf_mem_classes _ _

/-- The number of augmented states is `|Q| + 2`. -/
theorem card_augState : Fintype.card (AugState Q) = Fintype.card Q + 2 := by
  rw [Fintype.card_eq_sum_ones, sum_augState, ← Fintype.card_eq_sum_ones]
  omega

/-- With at least one true state, `P₀` has (at least) three classes. -/
theorem three_le_augInitialPartition_classes_card [Nonempty Q] :
    3 ≤ (augInitialPartition Q).classes.card := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hq : AugState.trueState q ∈ trueClass Q := mem_trueClass.mpr ⟨q, rfl⟩
  have h3 : ({{.initState}, trueClass Q, {.finalState}} : Finset (Finset (AugState Q))).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, fun h => by rw [← h] at hq; simp at hq,
      fun h => by simpa using congrArg (AugState.initState ∈ ·) h,
      fun h => by rw [h] at hq; simp at hq, rfl⟩
  rw [← h3]
  refine Finset.card_le_card fun X hX => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl | rfl
  · exact singleton_initState_mem_classes
  · exact trueClass_mem_classes
  · exact singleton_finalState_mem_classes

/-- Every class of `P₀` has at most `|Q|` states (for nonempty `Q`). -/
theorem augInitialPartition_classOf_card_le [Nonempty Q] (s : AugState Q) :
    ((augInitialPartition Q).classOf s).card ≤ Fintype.card Q := by
  have hpos : 0 < Fintype.card Q := Fintype.card_pos
  cases s with
  | initState => rw [augInitialPartition_classOf_initState, Finset.card_singleton]; omega
  | finalState => rw [augInitialPartition_classOf_finalState, Finset.card_singleton]; omega
  | trueState q =>
      rw [augInitialPartition_classOf_trueState, trueClass]
      exact Finset.card_image_le.trans (le_of_eq (Finset.card_univ (α := Q)))

/-- The initial queue `W₀ = {Q, {t}}` consists of classes of `P₀`. -/
theorem augPcsQueue_subset [Nonempty Q] :
    augPcsQueue Q ⊆ (augInitialPartition Q).classes := by
  intro X hX
  simp only [augPcsQueue, Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl
  · exact trueClass_mem_classes
  · exact singleton_finalState_mem_classes

/-- No transition of an augmented automaton enters `i`. -/
theorem augment_trans_to_initState' (A : KAutomaton K α Q) (s : AugState Q) (sym : AugSym α) :
    (augment A).trans s sym .initState = 0 := by
  cases s <;> cases sym <;> rfl

/-- Every partition is stable with respect to `{i}`, which has no predecessors. -/
theorem isStableWrt_singleton_initState (A : KAutomaton K α Q) (P : FinEquiv (AugState Q)) :
    IsStableWrt (augment A) P {.initState} := fun p q _ => by
  funext sym
  rw [sig_apply, sig_apply, Finset.sum_singleton, Finset.sum_singleton,
    augment_trans_to_initState', augment_trans_to_initState']

/-- Every class of `P₀` is either stable or in `W₀ = {Q, {t}}` (the class `{i}` is never
used as a splitter, since `i` has no predecessors). -/
theorem augPcsQueue_init (A : KAutomaton K α Q) :
    ∀ X ∈ (augInitialPartition Q).classes,
      IsStableWrt (augment A) (augInitialPartition Q) X ∨ X ∈ augPcsQueue Q := by
  intro X hX
  rcases augInitialPartition_classes_cases hX with rfl | rfl | rfl
  · exact Or.inl (isStableWrt_singleton_initState A _)
  · exact Or.inr (by simp [augPcsQueue])
  · exact Or.inr (by simp [augPcsQueue])

/-- The Domain Split initial queue `{Q}` contains every non-singleton class of `P₀`. -/
theorem augDsaQueue_cover :
    ∀ X ∈ (augInitialPartition Q).classes, 1 < X.card → X ∈ augDsaQueue Q := by
  intro X hX hcard
  rcases augInitialPartition_classes_cases hX with rfl | rfl | rfl
  · simp at hcard
  · simp [augDsaQueue]
  · simp at hcard

/-- The Domain Split initial queue consists of classes of `P₀`. -/
theorem augDsaQueue_subset [Nonempty Q] : augDsaQueue Q ⊆ (augInitialPartition Q).classes := by
  intro X hX
  rw [augDsaQueue, Finset.mem_singleton] at hX
  exact hX ▸ trueClass_mem_classes

/-- The true states of an augmented subset. -/
def augPre (X : Finset (AugState Q)) : Finset Q :=
  Finset.univ.filter fun q => AugState.trueState q ∈ X

/-- True states of a difference. -/
theorem augPre_sdiff (C D : Finset (AugState Q)) : augPre (D \ C) = augPre D \ augPre C := by
  ext q
  simp [augPre, Finset.mem_sdiff]

/-- True states are monotone in the subset. -/
theorem augPre_mono {C D : Finset (AugState Q)} (h : C ⊆ D) : augPre C ⊆ augPre D := by
  intro q hq
  simp only [augPre, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact h hq

/-- Rewriting a sum over a subset as a sum over all augmented states. -/
theorem sum_augSubset {M : Type} [AddCommMonoid M] (X : Finset (AugState Q))
    (f : AugState Q → M) :
    ∑ s ∈ X, f s = (if AugState.initState ∈ X then f .initState else 0) +
      (∑ q, if AugState.trueState q ∈ X then f (.trueState q) else 0) +
      (if AugState.finalState ∈ X then f .finalState else 0) := by
  have h := sum_augState (fun s => if s ∈ X then f s else 0)
  beta_reduce at h
  rw [Finset.sum_ite_mem, Finset.univ_inter] at h
  exact h

/-- Letter signatures of true states in `Ã` are signatures in `A`. -/
theorem sig_augment_letter (A : KAutomaton K α Q) (p : Q) (X : Finset (AugState Q)) (a : α) :
    sig (augment A) (.trueState p) X (.letter a) = sig A p (augPre X) a := by
  rw [sig_apply, sig_apply, augPre, Finset.sum_filter, sum_augSubset]
  have h1 : (augment A).trans (.trueState p) (.letter a) .initState = 0 := rfl
  have h2 : (augment A).trans (.trueState p) (.letter a) .finalState = 0 := rfl
  have h3 : ∀ q, (augment A).trans (.trueState p) (.letter a) (.trueState q) = A.trans p a q :=
    fun _ => rfl
  simp only [h1, h2, h3, ite_self, zero_add, add_zero]

/-- The end-marker signature of a true state in `Ã` is its final weight, if `t` is counted. -/
theorem sig_augment_marker (A : KAutomaton K α Q) (p : Q) (X : Finset (AugState Q)) :
    sig (augment A) (.trueState p) X .marker =
      if AugState.finalState ∈ X then A.final p else 0 := by
  rw [sig_apply, sum_augSubset]
  have h1 : (augment A).trans (.trueState p) .marker .initState = 0 := rfl
  have h2 : (augment A).trans (.trueState p) .marker .finalState = A.final p := rfl
  have h3 : ∀ q, (augment A).trans (.trueState p) .marker (.trueState q) = 0 := fun _ => rfl
  simp only [h1, h2, h3, ite_self, Finset.sum_const_zero, zero_add]

/-- **Simplifiable signatures transfer to the augmented automaton** on `P₀`-equivalent pairs:
letter signatures reduce to signatures in `A`, and the end-marker signature is the final weight
gated by membership of `t`, which needs no cancellation. -/
theorem simplifiableOn_augment {A : KAutomaton K α Q} (hA : HasSimplifiableSignatures A) :
    SimplifiableOn (augment A) (augInitialPartition Q) := by
  intro s₁ s₂ hs C D hCD hD hC
  cases s₁ <;> cases s₂ <;> first | rfl | exact hs.elim | skip
  rename_i p q
  funext sym
  cases sym with
  | letter a =>
      have hD' : sig A p (augPre D) = sig A q (augPre D) := funext fun b => by
        rw [← sig_augment_letter, ← sig_augment_letter, hD]
      have hC' : sig A p (augPre C) = sig A q (augPre C) := funext fun b => by
        rw [← sig_augment_letter, ← sig_augment_letter, hC]
      rw [sig_augment_letter, sig_augment_letter, augPre_sdiff]
      exact congrFun (hA p q _ _ (augPre_mono hCD) hD' hC') a
  | marker =>
      have hD' := congrFun hD .marker
      rw [sig_augment_marker, sig_augment_marker] at hD' ⊢
      by_cases htC : AugState.finalState ∈ C
      · rw [ite_eq_right fun h => (Finset.mem_sdiff.mp h).2 htC,
          ite_eq_right fun h => (Finset.mem_sdiff.mp h).2 htC]
      · by_cases htD : AugState.finalState ∈ D
        · rw [ite_eq_left htD, ite_eq_left htD] at hD'
          rw [ite_eq_left (Finset.mem_sdiff.mpr ⟨htD, htC⟩),
            ite_eq_left (Finset.mem_sdiff.mpr ⟨htD, htC⟩)]
          exact hD'
        · rw [ite_eq_right fun h => htD (Finset.mem_sdiff.mp h).1,
            ite_eq_right fun h => htD (Finset.mem_sdiff.mp h).1]

end AugmentedInstance

/-! ## Section C2: Theorem 5.1 (Domain Split and Predecessor Class Split Algorithms) -/

section Theorem51

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K] [Fintype α] [DecidableEq K]

/-- **Theorem 5.1 (PCSA, every run):** along every PCSA run on `Ã` from `P₀` and
`W₀ = {Q, {t}}`, with any popping order: each state is extracted at most `|Q|` times, the work is
at most `|Q| · ∑ₚ (inDeg(p) + 1)`, the number of steps is at most the total number of
extractions, and, once the queue is empty, the partition is the lift of the coarsest congruence
of `A`. -/
theorem theorem5_1_pcsa_run [Nonempty Q] (A : KAutomaton K α Q) {n : ℕ}
    {s : PCSState (AugState Q)}
    (h : StepRun (pcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s) :
    (s.queue = ∅ → s.part = liftEquivToAug (coarsestCongruence A)) ∧
    (∀ p, s.ext p ≤ Fintype.card Q) ∧
    s.work ≤ Fintype.card Q * ∑ p, (inDeg (augment A) p + 1) ∧
    n ≤ ∑ p, s.ext p := by
  obtain ⟨hstr, -, hpot, hwork, hn⟩ := pcs_run_inv (Pol := NoOmission)
    (fun _ _ _ h => h.isValid) (φ := id) monotone_id
    (fun _ _ _ h hf => noOmission_potential h hf) augPcsQueue_subset (augPcsQueue_init A) h
  have hext : ∀ p, s.ext p ≤ Fintype.card Q := fun p => by
    have h1 := hpot p
    have h2 := Finset.card_pos.mpr ⟨p, s.part.mem_classOf_self p⟩
    have h3 := augInitialPartition_classOf_card_le p
    simp only [id_eq] at h1
    split_ifs at h1 <;> omega
  refine ⟨fun hq => ?_, hext, work_le_of_ext_le hwork hext, hn⟩
  obtain ⟨-, hqinv⟩ := pcsa_run_queueInv augPcsQueue_subset (augPcsQueue_init A) h
  obtain ⟨hP, hP₀, hmax⟩ := pcs_terminal_of_stable (augInitialPartition_final A) hstr
    fun X hX => (hqinv X hX).resolve_right fun h => by
      rw [hq] at h
      exact Finset.notMem_empty X h
  exact eq_lift_coarsest_of_maximal hP hP₀ hmax

/-- **Theorem 5.1 (PCSA, termination):** some PCSA run on `Ã` from `P₀` and `W₀ = {Q, {t}}`
empties its queue. -/
theorem theorem5_1_pcsa_exists [Nonempty Q] (A : KAutomaton K α Q) :
    ∃ n s, StepRun (pcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s ∧
      s.queue = ∅ := by
  refine pcs_exists_terminal (Pol := NoOmission) (fun _ _ => ⟨fun _ => ∅, fun _ => rfl⟩)
    (Fintype.card (AugState Q) * Fintype.card Q) fun n s h => ?_
  obtain ⟨-, hext, -, hn⟩ := theorem5_1_pcsa_run A h
  have hsum : ∑ p, s.ext p ≤ ∑ _p : AugState Q, Fintype.card Q := nat_sum_le_sum fun p _ => hext p
  rw [Finset.sum_const_nat fun _ _ => rfl, Finset.card_univ] at hsum
  omega

/-- **Theorem 5.1 (DSA, every run):** along every Domain Split run on `Ã` from `P₀` and `{Q}`,
with any processing order: there are at most `|Q|` rounds, each state is processed at most `|Q|`
times, the work is at most `|Q| · ∑ₚ (outDeg(p) + 1)`, the number of steps is bounded by the
number of extractions plus rounds, and at a terminal state the partition is the lift of the
coarsest congruence of `A`. -/
theorem theorem5_1_dsa_run [Nonempty Q] (A : KAutomaton K α Q) {n : ℕ}
    {s : DSAState (AugState Q)}
    (h : StepRun (dsaStep (augment A)) (dsaInit (augInitialPartition Q) (augDsaQueue Q)) n s) :
    (s.cur = ∅ → s.dirty = false → s.part = liftEquivToAug (coarsestCongruence A)) ∧
    s.rounds ≤ Fintype.card Q ∧
    (∀ p, s.ext p ≤ Fintype.card Q) ∧
    s.work ≤ Fintype.card Q * ∑ p, (outDeg (augment A) p + 1) ∧
    n + 1 ≤ ∑ p, s.ext p + s.rounds := by
  obtain ⟨hinv, hn⟩ := dsa_run_inv augDsaQueue_subset augDsaQueue_cover h
  have hr : s.rounds ≤ Fintype.card Q := by
    have h1 := hinv.rounds_add_le
    have h2 := three_le_augInitialPartition_classes_card (Q := Q)
    rw [card_augState] at h1
    omega
  have hext : ∀ p, s.ext p ≤ Fintype.card Q := fun p => (hinv.ext_le_rounds p).trans hr
  refine ⟨fun hcur hdirty => ?_, hr, hext, hinv.work_le hext, hn⟩
  obtain ⟨hP, hP₀, hmax⟩ := dsa_terminal (augInitialPartition_final A) hinv hcur hdirty
  exact eq_lift_coarsest_of_maximal hP hP₀ hmax

/-- **Theorem 5.1 (DSA, termination):** some Domain Split run on `Ã` from `P₀` and `{Q}`
reaches a terminal state. -/
theorem theorem5_1_dsa_exists [Nonempty Q] (A : KAutomaton K α Q) :
    ∃ n s, StepRun (dsaStep (augment A)) (dsaInit (augInitialPartition Q) (augDsaQueue Q)) n s ∧
      s.cur = ∅ ∧ s.dirty = false :=
  dsa_exists_terminal augDsaQueue_subset augDsaQueue_cover

/-- **Theorem 5.1:** the Domain Split Algorithm and the Predecessor Class Split Algorithm
compute the minimal quotient: both terminate, every terminal run ends at the lift of the coarsest
congruence of `A`, and every state is processed at most `n = |Q|` times. -/
theorem theorem5_1 [Nonempty Q] (A : KAutomaton K α Q) :
    (∃ n s, StepRun (dsaStep (augment A)) (dsaInit (augInitialPartition Q) (augDsaQueue Q)) n s ∧
      s.cur = ∅ ∧ s.dirty = false) ∧
    (∀ n s, StepRun (dsaStep (augment A)) (dsaInit (augInitialPartition Q) (augDsaQueue Q)) n s →
      s.cur = ∅ → s.dirty = false →
        s.part = liftEquivToAug (coarsestCongruence A) ∧ ∀ p, s.ext p ≤ Fintype.card Q) ∧
    (∃ n s, StepRun (pcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s ∧
      s.queue = ∅) ∧
    (∀ n s, StepRun (pcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s →
      s.queue = ∅ →
        s.part = liftEquivToAug (coarsestCongruence A) ∧ ∀ p, s.ext p ≤ Fintype.card Q) :=
  ⟨theorem5_1_dsa_exists A,
    fun _ _ h hc hd => ⟨(theorem5_1_dsa_run A h).1 hc hd, (theorem5_1_dsa_run A h).2.2.1⟩,
    theorem5_1_pcsa_exists A,
    fun _ _ h hq => ⟨(theorem5_1_pcsa_run A h).1 hq, (theorem5_1_pcsa_run A h).2.1⟩⟩

end Theorem51

/-! ## Section C3: Theorem 6.4 (The Fast Predecessor Class Split Algorithm) -/

section Theorem64

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K] [Fintype α] [DecidableEq K]

/-- **Theorem 6.4 (bounds, every run):** along every FPCSA run on `Ã` from `P₀` and
`W₀ = {Q, {t}}` (for an arbitrary automaton), each state is extracted at most `1 + ⌊log₂ |Q|⌋`
times, the work is at most `(1 + ⌊log₂ |Q|⌋) · ∑ₚ (inDeg(p) + 1)`, and the number of steps is at
most the total number of extractions. -/
theorem theorem6_4_fpcsa_bounds [Nonempty Q] (A : KAutomaton K α Q) {n : ℕ}
    {s : PCSState (AugState Q)}
    (h : StepRun (fpcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s) :
    (∀ p, s.ext p ≤ 1 + Nat.log 2 (Fintype.card Q)) ∧
    s.work ≤ (1 + Nat.log 2 (Fintype.card Q)) * ∑ p, (inDeg (augment A) p + 1) ∧
    n ≤ ∑ p, s.ext p := by
  obtain ⟨-, -, hpot, hwork, hn⟩ := pcs_run_inv (Pol := IsLargestOmission)
    (fun _ _ _ h => h.isValid) (φ := Nat.log 2) (fun _ _ h => Nat.log_mono_right h)
    (fun _ _ _ h hf => largestOmission_potential h hf) augPcsQueue_subset (augPcsQueue_init A) h
  have hext : ∀ p, s.ext p ≤ 1 + Nat.log 2 (Fintype.card Q) := fun p => by
    have h1 := hpot p
    have h2 : Nat.log 2 ((augInitialPartition Q).classOf p).card ≤
        Nat.log 2 (Fintype.card Q) := Nat.log_mono_right (augInitialPartition_classOf_card_le p)
    split_ifs at h1 <;> omega
  exact ⟨hext, work_le_of_ext_le hwork hext, hn⟩

/-- **Theorem 6.4 (correctness):** if `A` has simplifiable signatures, every FPCSA run on `Ã`
from `P₀` and `W₀ = {Q, {t}}` that empties its queue ends at the lift of the coarsest congruence
of `A`. The proof is the split-history induction recorded by the generation invariant: every
current class is generated by stable sets and queued splitters through disjoint unions and
differences, and simplifiability turns generated sets into stable ones. -/
theorem theorem6_4_fpcsa_correct [Nonempty Q] {A : KAutomaton K α Q}
    (hA : HasSimplifiableSignatures A) {n : ℕ} {s : PCSState (AugState Q)}
    (h : StepRun (fpcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s)
    (hq : s.queue = ∅) : s.part = liftEquivToAug (coarsestCongruence A) := by
  obtain ⟨hstr, hgen, -⟩ := pcs_run_inv (Pol := IsLargestOmission)
    (fun _ _ _ h => h.isValid) (φ := Nat.log 2) (fun _ _ h => Nat.log_mono_right h)
    (fun _ _ _ h hf => largestOmission_potential h hf) augPcsQueue_subset (augPcsQueue_init A) h
  have hsimp : SimplifiableOn (augment A) s.part :=
    (simplifiableOn_augment hA).of_isFinerThan hstr.2.1
  obtain ⟨hP, hP₀, hmax⟩ := pcs_terminal_of_stable (augInitialPartition_final A) hstr
    fun X hX => (hgen X hX).isStableWrt hsimp fun Y hY => hY.resolve_right fun h => by
      rw [hq] at h
      exact Finset.notMem_empty Y h
  exact eq_lift_coarsest_of_maximal hP hP₀ hmax

/-- Some FPCSA run on `Ã` from `P₀` and `W₀ = {Q, {t}}` empties its queue. -/
theorem theorem6_4_fpcsa_exists [Nonempty Q] (A : KAutomaton K α Q) :
    ∃ n s, StepRun (fpcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s ∧
      s.queue = ∅ := by
  refine pcs_exists_terminal (Pol := IsLargestOmission) exists_isLargestOmission
    (Fintype.card (AugState Q) * (1 + Nat.log 2 (Fintype.card Q))) fun n s h => ?_
  obtain ⟨hext, -, hn⟩ := theorem6_4_fpcsa_bounds A h
  have hsum : ∑ p, s.ext p ≤ ∑ _p : AugState Q, (1 + Nat.log 2 (Fintype.card Q)) :=
    nat_sum_le_sum fun p _ => hext p
  rw [Finset.sum_const_nat fun _ _ => rfl, Finset.card_univ] at hsum
  omega

/-- **Theorem 6.4:** if `A` has simplifiable signatures, FPCSA ("All but the largest") computes
the minimal quotient: it terminates, every terminal run ends at the lift of the coarsest
congruence of `A`, and every state is extracted at most `1 + ⌊log₂ |Q|⌋` times, so the total work
is `O((m + n) log n)`. -/
theorem theorem6_4 [Nonempty Q] {A : KAutomaton K α Q} (hA : HasSimplifiableSignatures A) :
    (∃ n s, StepRun (fpcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s ∧
      s.queue = ∅) ∧
    ∀ n s, StepRun (fpcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s →
      s.queue = ∅ → s.part = liftEquivToAug (coarsestCongruence A) ∧
        (∀ p, s.ext p ≤ 1 + Nat.log 2 (Fintype.card Q)) ∧
        s.work ≤ (1 + Nat.log 2 (Fintype.card Q)) * ∑ p, (inDeg (augment A) p + 1) :=
  ⟨theorem6_4_fpcsa_exists A, fun _ _ h hq =>
    ⟨theorem6_4_fpcsa_correct hA h hq, (theorem6_4_fpcsa_bounds A h).1,
      (theorem6_4_fpcsa_bounds A h).2.1⟩⟩

/-- **Theorem 6.4 for additively cancellative semirings** (via Lemma 6.2). -/
theorem theorem6_4_of_isLeftCancelAdd [IsLeftCancelAdd K] [Nonempty Q] (A : KAutomaton K α Q)
    {n : ℕ} {s : PCSState (AugState Q)}
    (h : StepRun (fpcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s)
    (hq : s.queue = ∅) : s.part = liftEquivToAug (coarsestCongruence A) :=
  theorem6_4_fpcsa_correct (lemma6_2_of_isLeftCancelAdd A) h hq

/-- **Theorem 6.4 for deterministic automata over any semiring** (via Lemma 6.2). -/
theorem theorem6_4_of_isDeterministic [Nonempty Q] {A : KAutomaton K α Q}
    (hdet : IsDeterministic A) {n : ℕ} {s : PCSState (AugState Q)}
    (h : StepRun (fpcsaStep (augment A)) (pcsInit (augInitialPartition Q) (augPcsQueue Q)) n s)
    (hq : s.queue = ∅) : s.part = liftEquivToAug (coarsestCongruence A) :=
  theorem6_4_fpcsa_correct (lemma6_2_of_isDeterministic hdet) h hq

end Theorem64

/-! ## Section D: Negative Controls (Hypotheses of Theorem 6.4 and the Initial Queue) -/

section NegativeControls

/-- The image of a set of states `S ⊆ Fin n` among the true states of the augmented space. -/
def augImg {n : ℕ} (S : Finset (Fin n)) : Finset (AugState (Fin n)) :=
  S.image AugState.trueState

/-- A six-state nondeterministic Boolean automaton over `{a, b}` (`a = 0`, `b = 1`) with
initial states `0, 1`, final states `2, 3, 4`, and transitions `0 -a-> 2`, `0 -a-> 4`,
`1 -a-> 4`, `2 -b-> 5`, `3 -b-> 5`, `4 -b-> 0`. It witnesses the remark after Theorem 6.4 that
FPCSA is not warranted for nondeterministic Boolean automata: some FPCSA run on it ends at a
partition that is not a congruence. -/
def nfa6 : KAutomaton BoolWeight (Fin 2) (Fin 6) where
  init q := ⟨decide (q.val < 2)⟩
  trans p a q := ⟨decide ((p, a, q) = (0, 0, 2) ∨ (p, a, q) = (0, 0, 4) ∨ (p, a, q) = (1, 0, 4) ∨
    (p, a, q) = (2, 1, 5) ∨ (p, a, q) = (3, 1, 5) ∨ (p, a, q) = (4, 1, 0))⟩
  final q := ⟨decide (2 ≤ q.val ∧ q.val ≤ 4)⟩

/-- The lifted partition `{i} | {0, 1} | {2, 3, 4} | {5} | {t}` of the states of `nfa6`. -/
def nfa6P1 : FinEquiv (AugState (Fin 6)) :=
  liftEquivToAug (FinEquiv.kernelEquiv fun q : Fin 6 =>
    if q.val < 2 then (0 : Fin 3) else if q.val < 5 then 1 else 2)

/-- The lifted partition `{i} | {0, 1} | {2, 3} | {4} | {5} | {t}` of the states of `nfa6`. -/
def nfa6P2 : FinEquiv (AugState (Fin 6)) :=
  liftEquivToAug (FinEquiv.kernelEquiv fun q : Fin 6 =>
    if q.val < 2 then (0 : Fin 4) else if q.val < 4 then 1 else if q.val = 4 then 2 else 3)

/-- The initial FPCSA state on `nfa6`: partition `P₀` and queue `W₀ = {Q, {t}}`. -/
def nfa6S0 : PCSState (AugState (Fin 6)) :=
  pcsInit (augInitialPartition (Fin 6)) (augPcsQueue (Fin 6))

/-- First omission: the largest part `{2, 3, 4}` of `Q` is not queued. -/
def nfa6Om1 : Finset (AugState (Fin 6)) → Finset (Finset (AugState (Fin 6))) :=
  fun _ => {augImg {2, 3, 4}}

/-- Second omission: the largest part `{2, 3}` of `{2, 3, 4}` is not queued. -/
def nfa6Om2 : Finset (AugState (Fin 6)) → Finset (Finset (AugState (Fin 6))) :=
  fun _ => {augImg {2, 3}}

/-- After popping `Q`: partition `nfa6P1`, queue `{{t}, {0, 1}, {5}}`. -/
def nfa6S1 : PCSState (AugState (Fin 6)) :=
  ⟨nfa6P1, {{.finalState}, augImg {0, 1}, augImg {5}},
    (pcsNext (augment nfa6) nfa6S0 (trueClass (Fin 6)) nfa6Om1).ext,
    (pcsNext (augment nfa6) nfa6S0 (trueClass (Fin 6)) nfa6Om1).work⟩

/-- After popping `{5}`: partition `nfa6P2`, queue `{{t}, {0, 1}, {4}}`. -/
def nfa6S2 : PCSState (AugState (Fin 6)) :=
  ⟨nfa6P2, {{.finalState}, augImg {0, 1}, augImg {4}},
    (pcsNext (augment nfa6) nfa6S1 (augImg {5}) nfa6Om2).ext,
    (pcsNext (augment nfa6) nfa6S1 (augImg {5}) nfa6Om2).work⟩

/-- After popping `{4}` (no split): queue `{{t}, {0, 1}}`. -/
def nfa6S3 : PCSState (AugState (Fin 6)) :=
  ⟨nfa6P2, {{.finalState}, augImg {0, 1}},
    (pcsNext (augment nfa6) nfa6S2 (augImg {4}) fun _ => ∅).ext,
    (pcsNext (augment nfa6) nfa6S2 (augImg {4}) fun _ => ∅).work⟩

/-- After popping `{0, 1}` (no split): queue `{{t}}`. -/
def nfa6S4 : PCSState (AugState (Fin 6)) :=
  ⟨nfa6P2, {{.finalState}},
    (pcsNext (augment nfa6) nfa6S3 (augImg {0, 1}) fun _ => ∅).ext,
    (pcsNext (augment nfa6) nfa6S3 (augImg {0, 1}) fun _ => ∅).work⟩

/-- After popping `{t}` (no split): the queue is empty and the partition is `nfa6P2`. -/
def nfa6S5 : PCSState (AugState (Fin 6)) :=
  ⟨nfa6P2, ∅,
    (pcsNext (augment nfa6) nfa6S4 {.finalState} fun _ => ∅).ext,
    (pcsNext (augment nfa6) nfa6S4 {.finalState} fun _ => ∅).work⟩

/-- FPCSA step 1 on `nfa6`: pop `Q`, which splits into `{0, 1}`, `{2, 3, 4}`, `{5}`. -/
theorem nfa6_step1 : fpcsaStep (augment nfa6) nfa6S0 nfa6S1 := by
  refine policyStep_of (by decide +kernel) (FinEquiv.ext (by decide +kernel)) ?_
    (by decide +kernel)
  unfold IsLargestOmission
  decide +kernel

/-- FPCSA step 2 on `nfa6`: pop `{5}`, which splits `{2, 3, 4}` into `{2, 3}` and `{4}`. -/
theorem nfa6_step2 : fpcsaStep (augment nfa6) nfa6S1 nfa6S2 := by
  refine policyStep_of (by decide +kernel) (FinEquiv.ext (by decide +kernel)) ?_
    (by decide +kernel)
  unfold IsLargestOmission
  decide +kernel

/-- FPCSA step 3 on `nfa6`: pop `{4}`, which splits nothing. -/
theorem nfa6_step3 : fpcsaStep (augment nfa6) nfa6S2 nfa6S3 := by
  refine policyStep_of (by decide +kernel) (FinEquiv.ext (by decide +kernel)) ?_
    (by decide +kernel)
  unfold IsLargestOmission
  decide +kernel

/-- FPCSA step 4 on `nfa6`: pop `{0, 1}`, which splits nothing. -/
theorem nfa6_step4 : fpcsaStep (augment nfa6) nfa6S3 nfa6S4 := by
  refine policyStep_of (by decide +kernel) (FinEquiv.ext (by decide +kernel)) ?_
    (by decide +kernel)
  unfold IsLargestOmission
  decide +kernel

/-- FPCSA step 5 on `nfa6`: pop `{t}`, which splits nothing. -/
theorem nfa6_step5 : fpcsaStep (augment nfa6) nfa6S4 nfa6S5 := by
  refine policyStep_of (by decide +kernel) (FinEquiv.ext (by decide +kernel)) ?_
    (by decide +kernel)
  unfold IsLargestOmission
  decide +kernel

/-- The five-step FPCSA run on `nfa6` from `P₀` and `W₀ = {Q, {t}}`. -/
theorem nfa6_run : StepRun (fpcsaStep (augment nfa6))
    (pcsInit (augInitialPartition (Fin 6)) (augPcsQueue (Fin 6))) 5 nfa6S5 :=
  ((((StepRun.refl.tail nfa6_step1).tail nfa6_step2).tail nfa6_step3).tail nfa6_step4).tail
    nfa6_step5

/-- The final partition of the run is not a congruence of `Ã`: `0` and `1` are equivalent, but
`0 -a-> 2` enters the class `{2, 3}` while `1` has no `a`-transition into it. -/
theorem nfa6P2_not_isCongruenceEqs : ¬ IsCongruenceEqs (augment nfa6) nfa6P2 := by
  intro h
  have key := h.1 (.trueState 0) (.trueState 1) (by decide +kernel) (.letter 0) (augImg {2, 3})
    (by decide +kernel)
  revert key
  decide +kernel

/-- **FPCSA fails without simplifiable signatures:** an FPCSA run on `nfa6` from `P₀` and
`W₀ = {Q, {t}}` empties its queue at a partition that is neither a congruence nor the lift of
the coarsest congruence. PCSA, by contrast, is correct on every automaton (Theorem 5.1). -/
theorem nfa6_fpcsa_incorrect :
    StepRun (fpcsaStep (augment nfa6))
      (pcsInit (augInitialPartition (Fin 6)) (augPcsQueue (Fin 6))) 5 nfa6S5 ∧
    nfa6S5.queue = ∅ ∧ ¬ IsCongruenceEqs (augment nfa6) nfa6S5.part ∧
    nfa6S5.part ≠ liftEquivToAug (coarsestCongruence nfa6) := by
  refine ⟨nfa6_run, rfl, nfa6P2_not_isCongruenceEqs, fun h => nfa6P2_not_isCongruenceEqs ?_⟩
  change IsCongruenceEqs (augment nfa6) nfa6S5.part
  rw [h]
  exact ((remark3_11_augCongruence_iff nfa6 _).mp (coarsestCongruence_isCongruenceEqs nfa6)).2

/-- `nfa6` does not have simplifiable signatures; this follows from the failing FPCSA run and
the correctness part of Theorem 6.4. -/
theorem nfa6_not_hasSimplifiableSignatures : ¬ HasSimplifiableSignatures nfa6 := fun hA =>
  nfa6_fpcsa_incorrect.2.2.2 (theorem6_4_fpcsa_correct hA nfa6_run rfl)

/-- A two-state `ℤ`-automaton over a one-letter alphabet with `I = (1, 0)`, `T = (0, 0)`, and
transitions `0 -1-> 0` and `1 -2-> 0`. All final weights vanish, so the splitter `{t}` alone
separates nothing, while the splitter `Q` separates `0` from `1`. -/
def zOmit : KAutomaton ℤ (Fin 1) (Fin 2) where
  init q := if q.val = 0 then 1 else 0
  trans p _ q := if q.val = 0 then (if p.val = 0 then 1 else 2) else 0
  final _ := 0

/-- The initial state of a run on `zOmit` from `P₀` whose queue omits `Q`. -/
def zOmitS0 : PCSState (AugState (Fin 2)) :=
  pcsInit (augInitialPartition (Fin 2)) {{.finalState}}

/-- After popping `{t}` (no split): the queue is empty and the partition is still `P₀`. -/
def zOmitS1 : PCSState (AugState (Fin 2)) :=
  ⟨augInitialPartition (Fin 2), ∅,
    (pcsNext (augment zOmit) zOmitS0 {.finalState} fun _ => ∅).ext,
    (pcsNext (augment zOmit) zOmitS0 {.finalState} fun _ => ∅).work⟩

/-- The FPCSA step on `zOmit` popping `{t}`; the largest-part condition holds vacuously. -/
theorem zOmit_fpcsa_step : fpcsaStep (augment zOmit) zOmitS0 zOmitS1 := by
  refine policyStep_of (by decide +kernel) (FinEquiv.ext (by decide +kernel)) ?_
    (by decide +kernel)
  unfold IsLargestOmission
  decide +kernel

/-- The same step is also a PCSA step. -/
theorem zOmit_pcsa_step : pcsaStep (augment zOmit) zOmitS0 zOmitS1 :=
  policyStep_of (by decide +kernel) (FinEquiv.ext (by decide +kernel)) (fun _ => rfl)
    (by decide +kernel)

/-- `P₀` is not a congruence of the augmented `zOmit`: the class sums into `Q` are `1` and `2`. -/
theorem zOmit_not_isCongruenceEqs :
    ¬ IsCongruenceEqs (augment zOmit) (augInitialPartition (Fin 2)) := by
  intro h
  have key := h.1 (.trueState 0) (.trueState 1) trivial (.letter 0) (trueClass (Fin 2))
    trueClass_mem_classes
  revert key
  decide +kernel

/-- **The initial queue must contain `Q`, even over `ℤ`:** `zOmit` has simplifiable signatures,
yet both a PCSA and an FPCSA run from `P₀` with the queue `{{t}}` instead of `W₀ = {Q, {t}}`
empty the queue at `P₀`, which is neither a congruence nor the lift of the coarsest
congruence. -/
theorem zOmit_initial_queue_needs_Q :
    HasSimplifiableSignatures zOmit ∧
    StepRun (pcsaStep (augment zOmit)) zOmitS0 1 zOmitS1 ∧
    StepRun (fpcsaStep (augment zOmit)) zOmitS0 1 zOmitS1 ∧
    zOmitS1.queue = ∅ ∧ ¬ IsCongruenceEqs (augment zOmit) zOmitS1.part ∧
    zOmitS1.part ≠ liftEquivToAug (coarsestCongruence zOmit) := by
  refine ⟨lemma6_2_of_isLeftCancelAdd zOmit, StepRun.refl.tail zOmit_pcsa_step,
    StepRun.refl.tail zOmit_fpcsa_step, rfl, zOmit_not_isCongruenceEqs, fun h =>
      zOmit_not_isCongruenceEqs ?_⟩
  change IsCongruenceEqs (augment zOmit) zOmitS1.part
  rw [h]
  exact ((remark3_11_augCongruence_iff zOmit _).mp (coarsestCongruence_isCongruenceEqs zOmit)).2

end NegativeControls

/-! ## Section E: Theorem 6.4 on the Example Automata of Sections 2 and 7 -/

section ComplexitySuiteRuns

/-- **FPCSA on the Fibonacci automata `ℱ_k`** (deterministic, hence simplifiable): some run
terminates, and every terminating run ends at the lift of the coarsest congruence, with every
state extracted at most `1 + ⌊log₂ |w_k|⌋` times. -/
theorem fibAut_fpcsa (k : ℕ) :
    (∃ n s, StepRun (fpcsaStep (augment (fibAut k)))
      (pcsInit (augInitialPartition _) (augPcsQueue _)) n s ∧ s.queue = ∅) ∧
    ∀ n s, StepRun (fpcsaStep (augment (fibAut k)))
      (pcsInit (augInitialPartition _) (augPcsQueue _)) n s →
      s.queue = ∅ → s.part = liftEquivToAug (coarsestCongruence (fibAut k)) ∧
        (∀ p, s.ext p ≤ 1 + Nat.log 2 (fibWord k).length) ∧
        s.work ≤
          (1 + Nat.log 2 (fibWord k).length) * ∑ p, (inDeg (augment (fibAut k)) p + 1) := by
  have : Nonempty (Fin (fibWord k).length) := ⟨⟨0, fibWord_length_pos k⟩⟩
  refine ⟨theorem6_4_fpcsa_exists _, fun n s h hq => ?_⟩
  obtain ⟨hext, hwork, -⟩ := theorem6_4_fpcsa_bounds (fibAut k) h
  rw [Fintype.card_fin] at hext hwork
  exact ⟨theorem6_4_of_isDeterministic (fibAut_isDeterministic k) h hq, hext, hwork⟩

/-- **FPCSA on the Railroad automata** (over `ℤ`, hence simplifiable), for `n ≥ 1`: some run
terminates, and every terminating run ends at the lift of the pair partition, with every state
extracted at most `1 + ⌊log₂ (2n)⌋` times. -/
theorem railroad_fpcsa {n : ℕ} (hn : 1 ≤ n) :
    (∃ m s, StepRun (fpcsaStep (augment (railroad n)))
      (pcsInit (augInitialPartition _) (augPcsQueue _)) m s ∧ s.queue = ∅) ∧
    ∀ m s, StepRun (fpcsaStep (augment (railroad n)))
      (pcsInit (augInitialPartition _) (augPcsQueue _)) m s →
      s.queue = ∅ → s.part = liftEquivToAug (railroadPairs n) ∧
        (∀ p, s.ext p ≤ 1 + Nat.log 2 (2 * n)) ∧
        s.work ≤ (1 + Nat.log 2 (2 * n)) * ∑ p, (inDeg (augment (railroad n)) p + 1) := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  refine ⟨theorem6_4_fpcsa_exists _, fun m s h hq => ?_⟩
  obtain ⟨hext, hwork, -⟩ := theorem6_4_fpcsa_bounds (railroad n) h
  rw [Fintype.card_fin] at hext hwork
  refine ⟨?_, hext, hwork⟩
  rw [railroadPairs_eq_coarsestCongruence]
  exact theorem6_4_of_isLeftCancelAdd (railroad n) h hq

/-- **FPCSA on `𝒜₁`** (Example 2.1, over `ℤ`): some run terminates, and every terminating run
ends at the lift of the partition `{{p}, {q, r}}` of Example 3.7, with every state extracted at
most twice. -/
theorem autA1_fpcsa :
    (∃ n s, StepRun (fpcsaStep (augment autA1))
      (pcsInit (augInitialPartition _) (augPcsQueue _)) n s ∧ s.queue = ∅) ∧
    ∀ n s, StepRun (fpcsaStep (augment autA1))
      (pcsInit (augInitialPartition _) (augPcsQueue _)) n s →
      s.queue = ∅ → s.part = liftEquivToAug autA1Partition ∧ (∀ p, s.ext p ≤ 2) := by
  refine ⟨theorem6_4_fpcsa_exists _, fun n s h hq => ?_⟩
  obtain ⟨hext, -, -⟩ := theorem6_4_fpcsa_bounds autA1 h
  have hlog : Nat.log 2 (Fintype.card (Fin 3)) = 1 := by
    rw [Fintype.card_fin]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  rw [hlog] at hext
  refine ⟨?_, hext⟩
  rw [autA1Partition_eq_coarsestCongruence]
  exact theorem6_4_of_isLeftCancelAdd autA1 h hq

end ComplexitySuiteRuns

end PNP.LombardyS22
