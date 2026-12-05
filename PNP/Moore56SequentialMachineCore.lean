/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential Machine Core (Moore 1956)

Foundational theory of finite-state sequential machines following Edward F. Moore,
*"Gedanken-Experiments on Sequential Machines"*, in *Automata Studies* (C. E. Shannon and
J. McCarthy, eds., Annals of Mathematics Studies 34, Princeton University Press, 1956),
pp. 129–153, `doi:10.1515/9781400882618-006`.

## Main Components

1. **Finite Equivalence-Class Partitions (`relClasses`):**
   - Represents the equivalence classes of an equivalence relation on a finite state space `Q`
     as a `Finset (Finset Q)`, proving monotonicity and strict cardinality growth under strict
     refinement, plus a generic descending-chain stabilization bound.
2. **Moore and Mealy Sequential Machines (`MooreMach`, `MealyMach`):**
   - Concrete transition semantics (`run`, `outTrace`) and exact bidirectional simulation
     (`MooreMach.toMealy` preserving state count, `MealyMach.toMoore` over `Q × Ω`).
3. **`k`-Indistinguishability and Strict-Partition Stabilization:**
   - `IndistK M k s t` (agreement on all input words of length `≤ k`) and full state
     indistinguishability `Indist M s t`, congruence under transitions, monotonicity, and
     **Strict-Partition Stabilization** (`moore56_partition_stabilization`): if
     `IndistK M k = IndistK M (k + 1)` then `IndistK M k = Indist M`.
4. **Moore's Theorem 6 (`moore56_distinguishability_bound_n_sub_1`):**
   - In any `n`-state Moore machine (`n ≥ 1`), two states are indistinguishable iff they agree
     on all input words of length `≤ n - 1` (and in fact `≤ n - 2` whenever `n ≥ 2`, since any
     non-constant output already splits the state space into at least `2` classes at `k = 0`,
     corresponding to output traces of length `≤ n - 1`).
   - Analogous exact `n - 1` input-length bound for `n`-state Mealy machines
     (`mealy_distinguishability_bound_n_sub_1`).
5. **Reduced Machines and Unique Quotient (`IsReduced`, `mooreQuotient`):**
   - Constructive quotient by `Indist M` yielding an equivalent reduced machine with `≤ |Q|`
     states, unique up to Moore machine isomorphism (`MooreIso`) among equivalent reduced
     state-matched machines.

## Prior Art and Scope

General deterministic finite automata already appear in `Mathlib.Computability.DFA` and
`PNP.FiniteAutomata`. This module develops Moore and Mealy output-producing sequential machines
and Moore's (`1956`) distinguishability and reduction theorems in Lean 4.
-/

namespace PNP.Moore56SequentialMachineCore

/-! ## Section 1: Finite Equivalence-Class Partitions -/

section EquivalencePartitions

variable {Q : Type*} [Fintype Q]

/-- The `Finset` equivalence class of `s` under a binary relation `R` on a finite type `Q`. -/
noncomputable def relClass (R : Q → Q → Prop) (s : Q) : Finset Q := by
  classical
  exact Finset.univ.filter (fun t => R s t)

/-- Membership in `relClass R s` is characterized by `R s t`. -/
theorem mem_relClass {R : Q → Q → Prop} {s t : Q} : t ∈ relClass R s ↔ R s t := by
  classical
  simp [relClass]

/-- For an equivalence relation `R`, `s` always belongs to `relClass R s`. -/
theorem self_mem_relClass {R : Q → Q → Prop} (hR : Equivalence R) (s : Q) :
    s ∈ relClass R s :=
  mem_relClass.mpr (hR.refl s)

/-- Two elements have the same `relClass` under an equivalence relation `R` iff `R s t`. -/
theorem relClass_eq_iff {R : Q → Q → Prop} (hR : Equivalence R) {s t : Q} :
    relClass R s = relClass R t ↔ R s t := by
  constructor
  · intro h
    have ht : t ∈ relClass R s := h ▸ self_mem_relClass hR t
    exact mem_relClass.mp ht
  · intro hst
    ext x
    simp only [mem_relClass]
    exact ⟨fun hsx => hR.trans (hR.symm hst) hsx, fun htx => hR.trans hst htx⟩

/-- The finite set of equivalence classes of `R` on `Q`. -/
noncomputable def relClasses (R : Q → Q → Prop) : Finset (Finset Q) := by
  classical
  exact Finset.univ.image (relClass R)

/-- Every `relClass R s` belongs to `relClasses R`. -/
theorem relClass_mem_relClasses (R : Q → Q → Prop) (s : Q) :
    relClass R s ∈ relClasses R := by
  classical
  exact Finset.mem_image_of_mem (relClass R) (Finset.mem_univ s)

/-- The number of equivalence classes on `Q` is at most `Fintype.card Q`. -/
theorem card_relClasses_le (R : Q → Q → Prop) :
    (relClasses R).card ≤ Fintype.card Q := by
  classical
  simpa [relClasses] using Finset.card_image_le (f := relClass R) (s := Finset.univ)

/-- On a nonempty finite type, every relation has at least one class in `relClasses R`. -/
theorem one_le_card_relClasses [Nonempty Q] (R : Q → Q → Prop) :
    1 ≤ (relClasses R).card := by
  obtain ⟨s⟩ := ‹Nonempty Q›
  exact Finset.one_le_card.mpr ⟨relClass R s, relClass_mem_relClasses R s⟩

/-- A relation with at least two inequivalent elements has at least two classes. -/
theorem two_le_card_relClasses {R : Q → Q → Prop} (hR : Equivalence R) {s t : Q}
    (hne : ¬ R s t) : 2 ≤ (relClasses R).card := by
  classical
  have h1 : relClass R s ∈ relClasses R := relClass_mem_relClasses R s
  have h2 : relClass R t ∈ relClasses R := relClass_mem_relClasses R t
  have hneq : relClass R s ≠ relClass R t := fun h => hne ((relClass_eq_iff hR).mp h)
  have hsub : ({relClass R s, relClass R t} : Finset (Finset Q)) ⊆ relClasses R := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc
    2 = ({relClass R s, relClass R t} : Finset (Finset Q)).card := by
      rw [Finset.card_pair hneq]
    _ ≤ (relClasses R).card := Finset.card_le_card hsub

/-- If `(relClasses R).card = Fintype.card Q`, then `R` is equality. -/
theorem eq_of_card_relClasses_eq {R : Q → Q → Prop} (hR : Equivalence R)
    (hcard : (relClasses R).card = Fintype.card Q) {s t : Q} (h : R s t) : s = t := by
  classical
  have hinj : Function.Injective (relClass R) := by
    rw [← Set.injOn_univ]
    have hEq : (Finset.univ.image (relClass R)).card = (Finset.univ : Finset Q).card := by
      simpa [relClasses] using hcard
    simpa [Finset.coe_univ] using Finset.injOn_of_card_image_eq hEq
  exact hinj ((relClass_eq_iff hR).mpr h)

/-- The equivalence classes of equality have cardinality `Fintype.card Q`. -/
theorem card_relClasses_eq_card :
    (relClasses (Eq : Q → Q → Prop)).card = Fintype.card Q := by
  classical
  have hinj : Function.Injective (relClass (Eq : Q → Q → Prop)) := by
    intro s t h
    exact (relClass_eq_iff eq_equivalence).mp h
  simpa [relClasses] using Finset.card_image_of_injective (Finset.univ : Finset Q) hinj

/-- Coarsening map sending each fine class `C` to the union of `R₁`-relatives of elements in `C`. -/
noncomputable def coarsenClass (R₁ : Q → Q → Prop) (C : Finset Q) : Finset Q := by
  classical
  exact Finset.univ.filter (fun t => ∃ s ∈ C, R₁ s t)

/-- `coarsenClass R₁` maps `relClass R₂ q` onto `relClass R₁ q` whenever `R₂` refines `R₁`. -/
theorem coarsenClass_relClass {R₁ R₂ : Q → Q → Prop} (hR₁ : Equivalence R₁) (hR₂ : Equivalence R₂)
    (hsub : ∀ s t, R₂ s t → R₁ s t) (q : Q) :
    coarsenClass R₁ (relClass R₂ q) = relClass R₁ q := by
  classical
  ext t
  simp only [coarsenClass, mem_relClass, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hqs, hst⟩
    exact hR₁.trans (hsub q s hqs) hst
  · intro hqt
    exact ⟨q, hR₂.refl q, hqt⟩

/-- Refining an equivalence relation never decreases its number of classes. -/
theorem card_relClasses_le_of_refines {R₁ R₂ : Q → Q → Prop} (hR₁ : Equivalence R₁)
    (hR₂ : Equivalence R₂) (hsub : ∀ s t, R₂ s t → R₁ s t) :
    (relClasses R₁).card ≤ (relClasses R₂).card := by
  classical
  have himg : relClasses R₁ = (relClasses R₂).image (coarsenClass R₁) := by
    ext C
    simp only [relClasses, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨relClass R₂ q, ⟨q, rfl⟩, coarsenClass_relClass hR₁ hR₂ hsub q⟩
    · rintro ⟨D, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, (coarsenClass_relClass hR₁ hR₂ hsub q).symm⟩
  rw [himg]
  exact Finset.card_image_le

/-- Strictly refining an equivalence relation strictly increases its number of classes. -/
theorem card_relClasses_lt_of_strict_refines {R₁ R₂ : Q → Q → Prop} (hR₁ : Equivalence R₁)
    (hR₂ : Equivalence R₂) (hsub : ∀ s t, R₂ s t → R₁ s t) {s t : Q}
    (h1 : R₁ s t) (h2 : ¬ R₂ s t) :
    (relClasses R₁).card < (relClasses R₂).card := by
  classical
  have himg : relClasses R₁ = (relClasses R₂).image (coarsenClass R₁) := by
    ext C
    simp only [relClasses, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨relClass R₂ q, ⟨q, rfl⟩, coarsenClass_relClass hR₁ hR₂ hsub q⟩
    · rintro ⟨D, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, (coarsenClass_relClass hR₁ hR₂ hsub q).symm⟩
  rw [himg]
  have hs : relClass R₂ s ∈ relClasses R₂ := relClass_mem_relClasses R₂ s
  have ht : relClass R₂ t ∈ relClasses R₂ := relClass_mem_relClasses R₂ t
  have hneq : relClass R₂ s ≠ relClass R₂ t := fun h => h2 ((relClass_eq_iff hR₂).mp h)
  have hfeq : coarsenClass R₁ (relClass R₂ s) = coarsenClass R₁ (relClass R₂ t) := by
    rw [coarsenClass_relClass hR₁ hR₂ hsub s, coarsenClass_relClass hR₁ hR₂ hsub t]
    exact (relClass_eq_iff hR₁).mpr h1
  have himg_eq :
      (relClasses R₂).image (coarsenClass R₁) =
        ((relClasses R₂).erase (relClass R₂ t)).image (coarsenClass R₁) := by
    ext C
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨D, hD, rfl⟩
      by_cases hDt : D = relClass R₂ t
      · subst hDt
        exact ⟨relClass R₂ s, ⟨hneq, hs⟩, hfeq⟩
      · exact ⟨D, ⟨hDt, hD⟩, rfl⟩
    · rintro ⟨D, ⟨_, hD⟩, rfl⟩
      exact ⟨D, hD, rfl⟩
  calc
    ((relClasses R₂).image (coarsenClass R₁)).card
        = (((relClasses R₂).erase (relClass R₂ t)).image (coarsenClass R₁)).card := by
            rw [himg_eq]
    _ ≤ ((relClasses R₂).erase (relClass R₂ t)).card := Finset.card_image_le
    _ < (relClasses R₂).card := Finset.card_erase_lt_of_mem ht

/-- If a descending chain of equivalence relations strictly refines at every step `< k`, then the
number of classes at step `k` is at least `(relClasses (R 0)).card + k`. -/
theorem card_relClasses_chain_ge {R : ℕ → Q → Q → Prop}
    (hEq : ∀ j, Equivalence (R j))
    (hMono : ∀ j s t, R (j + 1) s t → R j s t)
    {k : ℕ}
    (hStrict : ∀ j < k, ∃ s t, R j s t ∧ ¬ R (j + 1) s t) :
    (relClasses (R 0)).card + k ≤ (relClasses (R k)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj => hStrict j (Nat.lt_succ_of_lt hj))
    obtain ⟨s, t, h1, h2⟩ := hStrict k (Nat.lt_succ_self k)
    have hlt := card_relClasses_lt_of_strict_refines (hEq k) (hEq (k + 1)) (hMono k) h1 h2
    omega

/-- Any descending chain of equivalence relations on `Q` whose step `0` has `c₀` classes must
stabilize at some index `j ≤ Fintype.card Q - c₀`. -/
theorem exists_stabilization_step {R : ℕ → Q → Q → Prop}
    (hEq : ∀ j, Equivalence (R j))
    (hMono : ∀ j s t, R (j + 1) s t → R j s t) :
    ∃ j ≤ Fintype.card Q - (relClasses (R 0)).card,
      ∀ s t, R j s t ↔ R (j + 1) s t := by
  by_contra h
  push Not at h
  have hStrict : ∀ j < Fintype.card Q - (relClasses (R 0)).card + 1,
      ∃ s t, R j s t ∧ ¬ R (j + 1) s t := by
    intro j hj
    obtain ⟨s, t, hne⟩ := h j (by omega)
    rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨s, t, h1, h2⟩
    · exact False.elim (h1 (hMono j s t h2))
  have hge := card_relClasses_chain_ge hEq hMono hStrict
  have hle := card_relClasses_le (R (Fintype.card Q - (relClasses (R 0)).card + 1))
  have hle0 := card_relClasses_le (R 0)
  omega

/-- Cardinality of the quotient `Quotient s` equals `(relClasses s.r).card`. -/
theorem card_quotient_eq_card_relClasses (s : Setoid Q)
    [Fintype (Quotient s)] :
    Fintype.card (Quotient s) = (relClasses s.r).card := by
  classical
  let toCls : Quotient s → {C : Finset Q // C ∈ relClasses s.r} :=
    Quotient.lift (fun q => ⟨relClass s.r q, relClass_mem_relClasses s.r q⟩) (by
      intro a b hab
      exact Subtype.ext ((relClass_eq_iff s.iseqv).mpr hab))
  have hbij : Function.Bijective toCls := by
    constructor
    · intro x y hxy
      induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b =>
          apply Quotient.sound
          exact (relClass_eq_iff s.iseqv).mp (congrArg Subtype.val hxy)
    · rintro ⟨C, hC⟩
      simp only [relClasses, Finset.mem_image, Finset.mem_univ, true_and] at hC
      obtain ⟨q, rfl⟩ := hC
      exact ⟨Quotient.mk s q, rfl⟩
  rw [Fintype.card_of_bijective hbij, Fintype.card_coe]

end EquivalencePartitions

/-! ## Section 2: Moore and Mealy Sequential Machines -/

/-- A concrete Moore sequential machine with state space `Q`, input alphabet `α`, output
alphabet `Ω`, transition function `step`, and state-dependent output function `out`. -/
structure MooreMach (Q α Ω : Type*) where
  -- Single-step state transition function `δ : Q → α → Q`.
  step : Q → α → Q
  -- State output function `λ : Q → Ω`.
  out : Q → Ω

/-- A concrete Mealy sequential machine whose output depends on both the current state and the
applied input symbol. -/
structure MealyMach (Q α Ω : Type*) where
  -- Single-step state transition function `δ : Q → α → Q`.
  step : Q → α → Q
  -- Transition output function `λ : Q → α → Ω`.
  out : Q → α → Ω

namespace MooreMach

variable {Q α Ω : Type*}

/-- Iterated transition of a Moore machine along an input word `w`. -/
def run (M : MooreMach Q α Ω) : Q → List α → Q
  | s, [] => s
  | s, a :: w => run M (M.step s a) w

/-- `run` on the empty word leaves the state unchanged. -/
@[simp]
theorem run_nil (M : MooreMach Q α Ω) (s : Q) : M.run s [] = s := rfl

/-- `run` on `a :: w` steps by `a` and continues along `w`. -/
@[simp]
theorem run_cons (M : MooreMach Q α Ω) (s : Q) (a : α) (w : List α) :
    M.run s (a :: w) = M.run (M.step s a) w := rfl

/-- `run` respects word concatenation. -/
theorem run_append (M : MooreMach Q α Ω) (s : Q) (u v : List α) :
    M.run s (u ++ v) = M.run (M.run s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih (M.step s a)

/-- Output trace produced by a Moore machine starting from state `s` on input word `w`.
Includes the initial state output `M.out s`, so `(M.outTrace s w).length = w.length + 1`. -/
def outTrace (M : MooreMach Q α Ω) : Q → List α → List Ω
  | s, [] => [M.out s]
  | s, a :: w => M.out s :: outTrace M (M.step s a) w

/-- `outTrace` on the empty word is the singleton list of the initial state output. -/
@[simp]
theorem outTrace_nil (M : MooreMach Q α Ω) (s : Q) : M.outTrace s [] = [M.out s] := rfl

/-- `outTrace` on `a :: w` prepends `M.out s` to the trace from `M.step s a`. -/
@[simp]
theorem outTrace_cons (M : MooreMach Q α Ω) (s : Q) (a : α) (w : List α) :
    M.outTrace s (a :: w) = M.out s :: M.outTrace (M.step s a) w := rfl

/-- The output trace on `w` has length `w.length + 1`. -/
theorem outTrace_length (M : MooreMach Q α Ω) (s : Q) (w : List α) :
    (M.outTrace s w).length = w.length + 1 := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- `outTrace` is always nonempty. -/
theorem outTrace_ne_nil (M : MooreMach Q α Ω) (s : Q) (w : List α) :
    M.outTrace s w ≠ [] := by
  cases w <;> simp

/-- The last symbol of `M.outTrace s w` is the output of the final state `M.run s w`. -/
theorem getLast_outTrace (M : MooreMach Q α Ω) (s : Q) (w : List α) :
    (M.outTrace s w).getLast (M.outTrace_ne_nil s w) = M.out (M.run s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [outTrace_cons, run_cons]
    rw [List.getLast_cons (M.outTrace_ne_nil (M.step s a) w)]
    exact ih (M.step s a)

/-- Output traces along a concatenated word `u ++ v` decompose into the prefix trace on `u`
followed by the tail of the trace from `M.run s u` on `v`. -/
theorem outTrace_append (M : MooreMach Q α Ω) (s : Q) (u v : List α) :
    M.outTrace s (u ++ v) = M.outTrace s u ++ (M.outTrace (M.run s u) v).tail := by
  induction u generalizing s with
  | nil =>
    cases v <;> simp
  | cons a u ih =>
    simp only [List.cons_append, outTrace_cons, run_cons]
    rw [ih (M.step s a)]

/-- Two states produce the same output trace on `u ++ v` iff they agree on `u` and their
successor states after `u` agree on `v`. -/
theorem outTrace_append_eq_iff (M : MooreMach Q α Ω) (s t : Q) (u v : List α) :
    M.outTrace s (u ++ v) = M.outTrace t (u ++ v) ↔
      M.outTrace s u = M.outTrace t u ∧ M.outTrace (M.run s u) v = M.outTrace (M.run t u) v := by
  induction u generalizing s t with
  | nil =>
    simp only [List.nil_append, outTrace_nil, run_nil, List.cons.injEq, and_true]
    constructor
    · intro h
      refine ⟨?_, h⟩
      have hhead := congrArg List.head? h
      cases v <;> simpa using hhead
    · exact fun ⟨_, hv⟩ => hv
  | cons a u ih =>
    simp only [List.cons_append, outTrace_cons, run_cons, List.cons.injEq]
    rw [ih (M.step s a) (M.step t a)]
    tauto

/-- Converts a Moore machine to a Mealy machine on the exact same state space by emitting the
post-transition Moore output `M.out (M.step s a)` on each transition `(s, a)`. -/
def toMealy (M : MooreMach Q α Ω) : MealyMach Q α Ω where
  step := M.step
  out s a := M.out (M.step s a)

end MooreMach

namespace MealyMach

variable {Q α Ω : Type*}

/-- Iterated transition of a Mealy machine along an input word `w`. -/
def run (M : MealyMach Q α Ω) : Q → List α → Q
  | s, [] => s
  | s, a :: w => run M (M.step s a) w

/-- `run` on the empty word leaves the state unchanged. -/
@[simp]
theorem run_nil (M : MealyMach Q α Ω) (s : Q) : M.run s [] = s := rfl

/-- `run` on `a :: w` steps by `a` and continues along `w`. -/
@[simp]
theorem run_cons (M : MealyMach Q α Ω) (s : Q) (a : α) (w : List α) :
    M.run s (a :: w) = M.run (M.step s a) w := rfl

/-- `run` respects word concatenation. -/
theorem run_append (M : MealyMach Q α Ω) (s : Q) (u v : List α) :
    M.run s (u ++ v) = M.run (M.run s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih (M.step s a)

/-- Output trace produced by a Mealy machine starting from state `s` on input word `w`.
Has length equal to `w.length`. -/
def outTrace (M : MealyMach Q α Ω) : Q → List α → List Ω
  | _, [] => []
  | s, a :: w => M.out s a :: outTrace M (M.step s a) w

/-- `outTrace` on the empty word is empty. -/
@[simp]
theorem outTrace_nil (M : MealyMach Q α Ω) (s : Q) : M.outTrace s [] = [] := rfl

/-- `outTrace` on `a :: w` emits `M.out s a` followed by the trace from `M.step s a`. -/
@[simp]
theorem outTrace_cons (M : MealyMach Q α Ω) (s : Q) (a : α) (w : List α) :
    M.outTrace s (a :: w) = M.out s a :: M.outTrace (M.step s a) w := rfl

/-- The Mealy output trace on `w` has length `w.length`. -/
theorem outTrace_length (M : MealyMach Q α Ω) (s : Q) (w : List α) :
    (M.outTrace s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Mealy output traces split cleanly across word concatenation. -/
theorem outTrace_append (M : MealyMach Q α Ω) (s : Q) (u v : List α) :
    M.outTrace s (u ++ v) = M.outTrace s u ++ M.outTrace (M.run s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [ih (M.step s a)]

/-- Converts a Mealy machine to an equivalent Moore machine over the product state space `Q × Ω`
by latching the last emitted output symbol into the second state component. -/
def toMoore (M : MealyMach Q α Ω) : MooreMach (Q × Ω) α Ω where
  step p a := (M.step p.1 a, M.out p.1 a)
  out p := p.2

end MealyMach

/-! ### Exact Bidirectional Moore ↔ Mealy Simulation -/

/-- `MooreMach.toMealy` preserves iterated state transitions identically. -/
theorem moore_toMealy_run {Q α Ω : Type*} (M : MooreMach Q α Ω) (s : Q) (w : List α) :
    M.toMealy.run s w = M.run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (M.step s a)

/-- `MooreMach.toMealy` reproduces the tail of the Moore output trace on every word `w`. -/
theorem moore_toMealy_outTrace {Q α Ω : Type*} (M : MooreMach Q α Ω) (s : Q) (w : List α) :
    M.out s :: M.toMealy.outTrace s w = M.outTrace s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [MealyMach.outTrace_cons, MooreMach.outTrace_cons, MooreMach.toMealy]
    exact congrArg (M.out s :: ·) (ih (M.step s a))

/-- `MealyMach.toMoore` tracks the Mealy state in its first component on every word `w`. -/
theorem mealy_toMoore_run_fst {Q α Ω : Type*} (M : MealyMach Q α Ω) (s : Q) (o₀ : Ω)
    (w : List α) : (M.toMoore.run (s, o₀) w).1 = M.run s w := by
  induction w generalizing s o₀ with
  | nil => rfl
  | cons a w ih => exact ih (M.step s a) (M.out s a)

/-- `MealyMach.toMoore` emits `o₀` followed by the exact Mealy output trace on every word `w`. -/
theorem mealy_toMoore_outTrace {Q α Ω : Type*} (M : MealyMach Q α Ω) (s : Q) (o₀ : Ω)
    (w : List α) : M.toMoore.outTrace (s, o₀) w = o₀ :: M.outTrace s w := by
  induction w generalizing s o₀ with
  | nil => rfl
  | cons a w ih =>
    simp only [MooreMach.outTrace_cons, MealyMach.outTrace_cons, MealyMach.toMoore]
    exact congrArg (o₀ :: ·) (ih (M.step s a) (M.out s a))

/-- Bidirectional Moore ↔ Mealy simulation summary: Moore embeds into Mealy with the same state
space, and Mealy embeds into Moore with `|Q| · |Ω|` states, preserving traces up to the single
initial output symbol. -/
theorem moore_mealy_bidirectional_simulation {Q α Ω : Type*} [Fintype Q] [Fintype Ω] :
    (∀ (M : MooreMach Q α Ω) (s : Q) (w : List α),
      M.toMealy.run s w = M.run s w ∧ M.out s :: M.toMealy.outTrace s w = M.outTrace s w) ∧
    (∀ (M : MealyMach Q α Ω) (s : Q) (o₀ : Ω) (w : List α),
      (M.toMoore.run (s, o₀) w).1 = M.run s w ∧
      M.toMoore.outTrace (s, o₀) w = o₀ :: M.outTrace s w) ∧
    Fintype.card (Q × Ω) = Fintype.card Q * Fintype.card Ω :=
  ⟨fun M s w => ⟨moore_toMealy_run M s w, moore_toMealy_outTrace M s w⟩,
   fun M s o₀ w => ⟨mealy_toMoore_run_fst M s o₀ w, mealy_toMoore_outTrace M s o₀ w⟩,
   Fintype.card_prod Q Ω⟩

/-! ## Section 3: `k`-Indistinguishability, Stabilization, and Moore's Theorem 6 -/

section Indistinguishability

variable {Q α Ω : Type*}

/-- Two states `s, t` of a Moore machine `M` are `k`-indistinguishable (`IndistK M k s t`) if
they produce identical output traces on every input word of length at most `k`. -/
def IndistK (M : MooreMach Q α Ω) (k : ℕ) (s t : Q) : Prop :=
  ∀ w : List α, w.length ≤ k → M.outTrace s w = M.outTrace t w

/-- Two states `s, t` of a Moore machine `M` are indistinguishable (`Indist M s t`) if they
produce identical output traces on every finite input word. -/
def Indist (M : MooreMach Q α Ω) (s t : Q) : Prop :=
  ∀ w : List α, M.outTrace s w = M.outTrace t w

/-- `IndistK M k` is an equivalence relation on `Q`. -/
theorem indistK_equivalence (M : MooreMach Q α Ω) (k : ℕ) : Equivalence (IndistK M k) where
  refl _ _ _ := rfl
  symm h w hw := (h w hw).symm
  trans h1 h2 w hw := (h1 w hw).trans (h2 w hw)

/-- `Indist M` is an equivalence relation on `Q`. -/
theorem indist_equivalence (M : MooreMach Q α Ω) : Equivalence (Indist M) where
  refl _ _ := rfl
  symm h w := (h w).symm
  trans h1 h2 w := (h1 w).trans (h2 w)

/-- `0`-indistinguishability is equality of immediate state outputs. -/
theorem indistK_zero_iff (M : MooreMach Q α Ω) (s t : Q) :
    IndistK M 0 s t ↔ M.out s = M.out t := by
  constructor
  · intro h
    have h0 := h [] (by simp)
    simpa using h0
  · intro h w hw
    cases w with
    | nil => simpa using h
    | cons a w => simp at hw

/-- Recursive characterization of `(k + 1)`-indistinguishability: outputs match immediately and
all single-symbol successors are `k`-indistinguishable. -/
theorem indistK_succ_iff (M : MooreMach Q α Ω) (k : ℕ) (s t : Q) :
    IndistK M (k + 1) s t ↔ M.out s = M.out t ∧ ∀ a : α, IndistK M k (M.step s a) (M.step t a) := by
  constructor
  · intro h
    refine ⟨(indistK_zero_iff M s t).mp (fun w hw => h w (by omega)), fun a w hw => ?_⟩
    have ha := h (a :: w) (by simp; omega)
    simp only [MooreMach.outTrace_cons, List.cons.injEq] at ha
    exact ha.2
  · rintro ⟨hout, hstep⟩ w hw
    cases w with
    | nil => simpa using hout
    | cons a w =>
      simp only [List.length_cons] at hw
      simp only [MooreMach.outTrace_cons, List.cons.injEq]
      exact ⟨hout, hstep a w (by omega)⟩

/-- `IndistK M` is antitone in `k`: `(k + 1)`-indistinguishability implies `k`-indistinguishability. -/
theorem indistK_mono_succ (M : MooreMach Q α Ω) (k : ℕ) {s t : Q}
    (h : IndistK M (k + 1) s t) : IndistK M k s t :=
  fun w hw => h w (Nat.le_succ_of_le hw)

/-- Monotonicity of `IndistK M` for arbitrary `k₁ ≤ k₂`. -/
theorem indistK_antitone (M : MooreMach Q α Ω) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s t : Q}
    (h : IndistK M k₂ s t) : IndistK M k₁ s t :=
  fun w hw => h w (le_trans hw hk)

/-- Full indistinguishability implies `k`-indistinguishability for every `k`. -/
theorem indist_imp_indistK (M : MooreMach Q α Ω) (k : ℕ) {s t : Q}
    (h : Indist M s t) : IndistK M k s t :=
  fun w _ => h w

/-- `Indist M` is a congruence under single-symbol transitions. -/
theorem indist_step (M : MooreMach Q α Ω) {s t : Q} (h : Indist M s t) (a : α) :
    Indist M (M.step s a) (M.step t a) := by
  intro w
  have ha := h (a :: w)
  simp only [MooreMach.outTrace_cons, List.cons.injEq] at ha
  exact ha.2

/-- `Indist M` is a congruence under iterated transitions along any word `u`. -/
theorem indist_run (M : MooreMach Q α Ω) {s t : Q} (h : Indist M s t) (u : List α) :
    Indist M (M.run s u) (M.run t u) := by
  induction u generalizing s t with
  | nil => exact h
  | cons a u ih => exact ih (indist_step M h a)

/-- `Indist M` implies immediate output equality. -/
theorem indist_out (M : MooreMach Q α Ω) {s t : Q} (h : Indist M s t) :
    M.out s = M.out t :=
  (indistK_zero_iff M s t).mp (indist_imp_indistK M 0 h)

/-- **Strict-Partition Stabilization Theorem (`moore56_partition_stabilization`):**
If `IndistK M k` agrees with `IndistK M (k + 1)`, then `IndistK M k` agrees with `IndistK M m`
for every `m ≥ k`, and therefore coincides with full state indistinguishability `Indist M`. -/
theorem moore56_partition_stabilization (M : MooreMach Q α Ω) (k : ℕ)
    (hstab : ∀ s t, IndistK M k s t ↔ IndistK M (k + 1) s t) :
    ∀ s t, IndistK M k s t ↔ Indist M s t := by
  have hall : ∀ d s t, IndistK M k s t → IndistK M (k + d) s t := by
    intro d
    induction d with
    | zero => intro s t h; simpa using h
    | succ d ih =>
      intro s t h
      have h1 : IndistK M (k + 1) s t := (hstab s t).mp h
      rw [show k + (d + 1) = (k + d) + 1 by omega, indistK_succ_iff]
      refine ⟨((indistK_succ_iff M k s t).mp h1).1, fun a => ?_⟩
      exact ih (M.step s a) (M.step t a) (((indistK_succ_iff M k s t).mp h1).2 a)
  intro s t
  refine ⟨fun h w => ?_, fun h => indist_imp_indistK M k h⟩
  by_cases hlen : w.length ≤ k
  · exact h w hlen
  · have hge := hall (w.length - k) s t h
    exact hge w (by omega)

/-- **Sharp Moore Distinguishability Bound (`moore56_distinguishability_bound_n_sub_2`):**
In any finite Moore machine with `n = Fintype.card Q` states (`n ≥ 2`), two states are
indistinguishable iff they agree on all input words of length `≤ n - 2` (equivalently, on all
output traces of length `≤ n - 1`). -/
theorem moore56_distinguishability_bound_n_sub_2 [Fintype Q] (M : MooreMach Q α Ω)
    (hn : 2 ≤ Fintype.card Q) :
    ∀ s t, IndistK M (Fintype.card Q - 2) s t ↔ Indist M s t := by
  by_cases hconst : ∀ s t : Q, M.out s = M.out t
  · have hstab0 : ∀ s t, IndistK M 0 s t ↔ IndistK M 1 s t := by
      intro s t
      constructor
      · intro _
        rw [indistK_succ_iff]
        exact ⟨hconst s t, fun a => (indistK_zero_iff M _ _).mpr (hconst _ _)⟩
      · exact indistK_mono_succ M 0
    have h0 := moore56_partition_stabilization M 0 hstab0
    intro s t
    exact ⟨fun h => (h0 s t).mp (indistK_antitone M (Nat.zero_le _) h),
      fun h => indist_imp_indistK M _ h⟩
  · push Not at hconst
    obtain ⟨s₀, t₀, hne⟩ := hconst
    have hc0 : 2 ≤ (relClasses (IndistK M 0)).card :=
      two_le_card_relClasses (indistK_equivalence M 0) (fun h => hne ((indistK_zero_iff M s₀ t₀).mp h))
    obtain ⟨j, hjle, hstab⟩ := exists_stabilization_step
      (fun k => indistK_equivalence M k)
      (fun k _ _ h => indistK_mono_succ M k h)
    have hj : j ≤ Fintype.card Q - 2 := by omega
    have hst := moore56_partition_stabilization M j hstab
    intro s t
    exact ⟨fun h => (hst s t).mp (indistK_antitone M hj h),
      fun h => indist_imp_indistK M _ h⟩

/-- **Moore's Theorem 6 (`moore56_distinguishability_bound_n_sub_1`):**
In any finite Moore machine with `n = Fintype.card Q ≥ 1` states, two states are
indistinguishable iff they produce identical output traces on all input words of length
`≤ n - 1`. Equivalently, any two distinguishable states are separated by an input word of
length `≤ n - 1` (and `≤ n - 2` whenever `n ≥ 2`). -/
theorem moore56_distinguishability_bound_n_sub_1 [Fintype Q] (M : MooreMach Q α Ω)
    (hn : 1 ≤ Fintype.card Q) :
    ∀ s t, IndistK M (Fintype.card Q - 1) s t ↔ Indist M s t := by
  by_cases hn2 : 2 ≤ Fintype.card Q
  · intro s t
    have h2 := moore56_distinguishability_bound_n_sub_2 M hn2 s t
    exact ⟨fun h => h2.mp (indistK_antitone M (by omega) h),
      fun h => indist_imp_indistK M _ h⟩
  · intro s t
    have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hst : s = t := Subsingleton.elim s t
    subst hst
    exact ⟨fun _ => (indist_equivalence M).refl s, fun _ => (indistK_equivalence M _).refl s⟩

/-- Separating-word form of Moore's Theorem 6: any two distinguishable states in an `n`-state
Moore machine (`n ≥ 1`) are separated by an input word of length `≤ n - 1`. -/
theorem moore56_exists_distinguishing_word [Fintype Q] (M : MooreMach Q α Ω)
    {s t : Q} (hdist : ¬ Indist M s t) :
    ∃ w : List α, w.length ≤ Fintype.card Q - 1 ∧ M.outTrace s w ≠ M.outTrace t w := by
  have hn : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨s⟩
  have hnotk : ¬ IndistK M (Fintype.card Q - 1) s t :=
    fun h => hdist ((moore56_distinguishability_bound_n_sub_1 M hn s t).mp h)
  unfold IndistK at hnotk
  push Not at hnotk
  exact hnotk

/-- Sharp separating-word form of Moore's Theorem 6: any two distinguishable states in an
`n`-state Moore machine (`n ≥ 2`) are separated by an input word of length `≤ n - 2`
(corresponding to an output trace of length `≤ n - 1`). -/
theorem moore56_exists_distinguishing_word_sharp [Fintype Q] (M : MooreMach Q α Ω)
    {s t : Q} (hdist : ¬ Indist M s t) :
    ∃ w : List α, w.length ≤ Fintype.card Q - 2 ∧ M.outTrace s w ≠ M.outTrace t w := by
  have hne : s ≠ t := fun h => hdist (h ▸ (indist_equivalence M).refl s)
  have hn2 : 2 ≤ Fintype.card Q := by
    by_contra hlt
    have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hne (Subsingleton.elim s t)
  have hnotk : ¬ IndistK M (Fintype.card Q - 2) s t :=
    fun h => hdist ((moore56_distinguishability_bound_n_sub_2 M hn2 s t).mp h)
  unfold IndistK at hnotk
  push Not at hnotk
  exact hnotk

/-! ### Mealy `k`-Indistinguishability and Exact `n - 1` Bound -/

/-- Two states `s, t` of a Mealy machine `M` are `k`-indistinguishable if they emit identical
output traces on every input word of length at most `k`. -/
def MealyIndistK (M : MealyMach Q α Ω) (k : ℕ) (s t : Q) : Prop :=
  ∀ w : List α, w.length ≤ k → M.outTrace s w = M.outTrace t w

/-- Two states `s, t` of a Mealy machine `M` are indistinguishable if they emit identical output
traces on every input word. -/
def MealyIndist (M : MealyMach Q α Ω) (s t : Q) : Prop :=
  ∀ w : List α, M.outTrace s w = M.outTrace t w

/-- `MealyIndistK M k` is an equivalence relation. -/
theorem mealyIndistK_equivalence (M : MealyMach Q α Ω) (k : ℕ) :
    Equivalence (MealyIndistK M k) where
  refl _ _ _ := rfl
  symm h w hw := (h w hw).symm
  trans h1 h2 w hw := (h1 w hw).trans (h2 w hw)

/-- `MealyIndistK M (k + 1)` splits into immediate transition output equality and
`k`-indistinguishability of all successors. -/
theorem mealyIndistK_succ_iff (M : MealyMach Q α Ω) (k : ℕ) (s t : Q) :
    MealyIndistK M (k + 1) s t ↔
      ∀ a : α, M.out s a = M.out t a ∧ MealyIndistK M k (M.step s a) (M.step t a) := by
  constructor
  · intro h a
    have ha : ∀ w : List α, w.length ≤ k →
        M.out s a :: M.outTrace (M.step s a) w = M.out t a :: M.outTrace (M.step t a) w := by
      intro w hw
      simpa using h (a :: w) (by simp; omega)
    have h0 := ha [] (Nat.zero_le k)
    simp only [List.cons.injEq] at h0
    refine ⟨h0.1, fun w hw => ?_⟩
    exact (List.cons.inj (ha w hw)).2
  · intro h w hw
    cases w with
    | nil => rfl
    | cons a w =>
      simp only [List.length_cons] at hw
      simp only [MealyMach.outTrace_cons, List.cons.injEq]
      exact ⟨(h a).1, (h a).2 w (by omega)⟩

/-- `MealyIndistK M` is antitone in `k`. -/
theorem mealyIndistK_antitone (M : MealyMach Q α Ω) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s t : Q}
    (h : MealyIndistK M k₂ s t) : MealyIndistK M k₁ s t :=
  fun w hw => h w (le_trans hw hk)

/-- Strict-partition stabilization for Mealy machines. -/
theorem mealy_partition_stabilization (M : MealyMach Q α Ω) (k : ℕ)
    (hstab : ∀ s t, MealyIndistK M k s t ↔ MealyIndistK M (k + 1) s t) :
    ∀ s t, MealyIndistK M k s t ↔ MealyIndist M s t := by
  have hall : ∀ d s t, MealyIndistK M k s t → MealyIndistK M (k + d) s t := by
    intro d
    induction d with
    | zero => intro s t h; simpa using h
    | succ d ih =>
      intro s t h
      have h1 : MealyIndistK M (k + 1) s t := (hstab s t).mp h
      rw [show k + (d + 1) = (k + d) + 1 by omega, mealyIndistK_succ_iff]
      intro a
      have ha := (mealyIndistK_succ_iff M k s t).mp h1 a
      exact ⟨ha.1, ih (M.step s a) (M.step t a) ha.2⟩
  intro s t
  refine ⟨fun h w => ?_, fun h w _ => h w⟩
  by_cases hlen : w.length ≤ k
  · exact h w hlen
  · exact hall (w.length - k) s t h w (by omega)

/-- Exact `n - 1` input-length distinguishability bound for `n`-state Mealy machines (`n ≥ 1`). -/
theorem mealy_distinguishability_bound_n_sub_1 [Fintype Q] (M : MealyMach Q α Ω)
    (hn : 1 ≤ Fintype.card Q) :
    ∀ s t, MealyIndistK M (Fintype.card Q - 1) s t ↔ MealyIndist M s t := by
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  have hc0 : 1 ≤ (relClasses (MealyIndistK M 0)).card :=
    one_le_card_relClasses (MealyIndistK M 0)
  obtain ⟨j, hjle, hstab⟩ := exists_stabilization_step
    (fun k => mealyIndistK_equivalence M k)
    (fun k _ _ h => mealyIndistK_antitone M (Nat.le_succ k) h)
  have hj : j ≤ Fintype.card Q - 1 := by omega
  have hst := mealy_partition_stabilization M j hstab
  intro s t
  exact ⟨fun h => (hst s t).mp (mealyIndistK_antitone M hj h), fun h w _ => h w⟩

end Indistinguishability

/-! ## Section 4: Reduced Machines, Quotient Reduction, and Uniqueness up to Isomorphism -/

section ReductionAndQuotient

variable {Q Q₁ Q₂ α Ω : Type*}

/-- A Moore machine `M` is *reduced* (minimal in state redundancy) if every pair of
indistinguishable states is equal. -/
def IsReduced (M : MooreMach Q α Ω) : Prop :=
  ∀ s t : Q, Indist M s t → s = t

/-- An isomorphism between two Moore machines `M₁` and `M₂` over the same input and output
alphabets: a bijection on states commuting with `step` and preserving `out`. -/
structure MooreIso (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) where
  -- Underlying bijection between state spaces.
  toEquiv : Q₁ ≃ Q₂
  -- Commutation with single-step transitions.
  map_step : ∀ (q : Q₁) (a : α), toEquiv (M₁.step q a) = M₂.step (toEquiv q) a
  -- Preservation of state outputs.
  map_out : ∀ q : Q₁, M₂.out (toEquiv q) = M₁.out q

/-- A Moore isomorphism commutes with iterated transitions `run`. -/
theorem MooreIso.map_run {M₁ : MooreMach Q₁ α Ω} {M₂ : MooreMach Q₂ α Ω}
    (φ : MooreIso M₁ M₂) (q : Q₁) (w : List α) :
    φ.toEquiv (M₁.run q w) = M₂.run (φ.toEquiv q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [MooreMach.run_cons]
    rw [ih (M₁.step q a), φ.map_step q a]

/-- A Moore isomorphism preserves output traces on every input word. -/
theorem MooreIso.map_outTrace {M₁ : MooreMach Q₁ α Ω} {M₂ : MooreMach Q₂ α Ω}
    (φ : MooreIso M₁ M₂) (q : Q₁) (w : List α) :
    M₂.outTrace (φ.toEquiv q) w = M₁.outTrace q w := by
  induction w generalizing q with
  | nil => simp [φ.map_out]
  | cons a w ih =>
    simp only [MooreMach.outTrace_cons, φ.map_out, ← φ.map_step, ih (M₁.step q a)]

/-- The inverse of a Moore isomorphism is a Moore isomorphism. -/
def MooreIso.symm {M₁ : MooreMach Q₁ α Ω} {M₂ : MooreMach Q₂ α Ω}
    (φ : MooreIso M₁ M₂) : MooreIso M₂ M₁ where
  toEquiv := φ.toEquiv.symm
  map_step q a := by
    apply φ.toEquiv.injective
    rw [φ.toEquiv.apply_symm_apply, φ.map_step, φ.toEquiv.apply_symm_apply]
  map_out q := by
    have h := φ.map_out (φ.toEquiv.symm q)
    rw [φ.toEquiv.apply_symm_apply] at h
    exact h.symm

/-- Setoid on `Q` induced by state indistinguishability `Indist M`. -/
def indistSetoid (M : MooreMach Q α Ω) : Setoid Q where
  r := Indist M
  iseqv := indist_equivalence M

/-- The quotient state space `Q / Indist M` of a Moore machine `M`. -/
abbrev QuotientState (M : MooreMach Q α Ω) : Type _ :=
  Quotient (indistSetoid M)

/-- Canonical projection from `Q` to `QuotientState M`. -/
def toQuotient (M : MooreMach Q α Ω) (q : Q) : QuotientState M :=
  Quotient.mk (indistSetoid M) q

/-- The reduced quotient Moore machine `mooreQuotient M` on `QuotientState M`. -/
def mooreQuotient (M : MooreMach Q α Ω) : MooreMach (QuotientState M) α Ω where
  step := Quotient.lift (fun q a => toQuotient M (M.step q a)) (by
    intro s t hst
    funext a
    exact Quotient.sound (indist_step M hst a))
  out := Quotient.lift M.out (fun _ _ hst => indist_out M hst)

/-- `toQuotient M` commutes with single-step transitions. -/
@[simp]
theorem toQuotient_step (M : MooreMach Q α Ω) (q : Q) (a : α) :
    (mooreQuotient M).step (toQuotient M q) a = toQuotient M (M.step q a) := rfl

/-- `toQuotient M` preserves immediate outputs. -/
@[simp]
theorem toQuotient_out (M : MooreMach Q α Ω) (q : Q) :
    (mooreQuotient M).out (toQuotient M q) = M.out q := rfl

/-- `toQuotient M` commutes with iterated runs. -/
theorem toQuotient_run (M : MooreMach Q α Ω) (q : Q) (w : List α) :
    (mooreQuotient M).run (toQuotient M q) w = toQuotient M (M.run q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- Every state `q` and its quotient image `toQuotient M q` produce identical output traces on
every word `w`. -/
theorem mooreQuotient_outTrace (M : MooreMach Q α Ω) (q : Q) (w : List α) :
    (mooreQuotient M).outTrace (toQuotient M q) w = M.outTrace q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [MooreMach.outTrace_cons, toQuotient_out, toQuotient_step, ih (M.step q a)]

/-- The quotient machine `mooreQuotient M` is always reduced. -/
theorem mooreQuotient_isReduced (M : MooreMach Q α Ω) : IsReduced (mooreQuotient M) := by
  intro x y hxy
  induction x using Quotient.ind with
  | _ s =>
    induction y using Quotient.ind with
    | _ t =>
      apply Quotient.sound
      intro w
      have hw : (mooreQuotient M).outTrace (toQuotient M s) w =
          (mooreQuotient M).outTrace (toQuotient M t) w := hxy w
      rwa [mooreQuotient_outTrace, mooreQuotient_outTrace] at hw

-- `QuotientState M` is finite whenever `Q` is finite.
noncomputable instance quotientStateFintype [Fintype Q] (M : MooreMach Q α Ω) :
    Fintype (QuotientState M) := by
  classical
  exact Fintype.ofSurjective (toQuotient M) (fun x => Quotient.inductionOn x (fun q => ⟨q, rfl⟩))

/-- The quotient machine has at most as many states as the original machine `M`. -/
theorem card_quotientState_le [Fintype Q] (M : MooreMach Q α Ω)
    [Fintype (QuotientState M)] :
    Fintype.card (QuotientState M) ≤ Fintype.card Q := by
  rw [card_quotient_eq_card_relClasses (indistSetoid M)]
  exact card_relClasses_le (Indist M)

/-- Two machines `M₁` and `M₂` are *state-equivalent* (`StateSetEquiv M₁ M₂`) if every state of
`M₁` has a behaviorally equivalent state in `M₂` and vice versa (Moore's Definition 5 of machine
equivalence). -/
def StateSetEquiv (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) : Prop :=
  (∀ s₁ : Q₁, ∃ s₂ : Q₂, ∀ w : List α, M₁.outTrace s₁ w = M₂.outTrace s₂ w) ∧
  (∀ s₂ : Q₂, ∃ s₁ : Q₁, ∀ w : List α, M₁.outTrace s₁ w = M₂.outTrace s₂ w)

/-- Every machine `M` is state-equivalent to its quotient `mooreQuotient M`. -/
theorem stateSetEquiv_mooreQuotient (M : MooreMach Q α Ω) :
    StateSetEquiv M (mooreQuotient M) := by
  constructor
  · intro s
    exact ⟨toQuotient M s, fun w => (mooreQuotient_outTrace M s w).symm⟩
  · intro x
    induction x using Quotient.ind with
    | _ s => exact ⟨s, fun w => (mooreQuotient_outTrace M s w).symm⟩

/-- **Uniqueness of Reduced Machines up to Isomorphism (`moore56_reduced_unique_iso`):**
Any two reduced Moore machines that are state-equivalent (`StateSetEquiv M₁ M₂`) are isomorphic. -/
theorem moore56_reduced_unique_iso {M₁ : MooreMach Q₁ α Ω} {M₂ : MooreMach Q₂ α Ω}
    (hR₁ : IsReduced M₁) (hR₂ : IsReduced M₂) (heq : StateSetEquiv M₁ M₂) :
    Nonempty (MooreIso M₁ M₂) := by
  classical
  choose f hf using heq.1
  choose g hg using heq.2
  have hgf : ∀ s₁ : Q₁, g (f s₁) = s₁ := by
    intro s₁
    apply hR₁
    intro w
    exact (hg (f s₁) w).trans (hf s₁ w).symm
  have hfg : ∀ s₂ : Q₂, f (g s₂) = s₂ := by
    intro s₂
    apply hR₂
    intro w
    exact (hf (g s₂) w).symm.trans (hg s₂ w)
  refine ⟨{
    toEquiv := ⟨f, g, hgf, hfg⟩
    map_step := fun q a => by
      apply hR₂
      intro w
      have h1 := hf (M₁.step q a) w
      have h2 := hf q (a :: w)
      simp only [MooreMach.outTrace_cons, List.cons.injEq] at h2
      exact h1.symm.trans h2.2
    map_out := fun q => by
      have h0 := hf q []
      simpa using h0.symm
  }⟩

/-- **Moore's Reduction Existence and Uniqueness Theorem (`moore56_reduction_theorem`):**
Every finite Moore machine `M` admits a reduced state-equivalent quotient `mooreQuotient M` with
at most `|Q|` states, and any reduced machine state-equivalent to `M` is isomorphic to
`mooreQuotient M` (and therefore has the exact same number of states). -/
theorem moore56_reduction_theorem [Fintype Q] (M : MooreMach Q α Ω)
    [Fintype (QuotientState M)] :
    IsReduced (mooreQuotient M) ∧
    StateSetEquiv M (mooreQuotient M) ∧
    Fintype.card (QuotientState M) ≤ Fintype.card Q ∧
    (∀ (Q' : Type*) (M' : MooreMach Q' α Ω),
      IsReduced M' → StateSetEquiv M M' → Nonempty (MooreIso (mooreQuotient M) M')) := by
  refine ⟨mooreQuotient_isReduced M, stateSetEquiv_mooreQuotient M, card_quotientState_le M, ?_⟩
  intro Q' M' hR' heq'
  apply moore56_reduced_unique_iso (mooreQuotient_isReduced M) hR'
  constructor
  · intro x
    induction x using Quotient.ind with
    | _ s =>
      obtain ⟨s', hs'⟩ := heq'.1 s
      exact ⟨s', fun w => (mooreQuotient_outTrace M s w).trans (hs' w)⟩
  · intro s'
    obtain ⟨s, hs⟩ := heq'.2 s'
    exact ⟨toQuotient M s, fun w => (mooreQuotient_outTrace M s w).trans (hs w)⟩

end ReductionAndQuotient

end PNP.Moore56SequentialMachineCore
