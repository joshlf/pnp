/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import PNP.RamadgeWonhamControllabilityCore

/-!
# Lin–Wonham (1988) Observability vs. Normality & Tsitsiklis (1989) `PSPACE`-Hardness

This module formalizes partial-observation supervisory control, the strict separation between
normality and observability, the non-existence of supremal observable sublanguages, and the
`PSPACE`-hardness of partial-observation supervisor existence via `k`-DFA intersection emptiness:

1. **Lin–Wonham (1988) Partial-Observation Supervisory Control (`doi:10.1016/0020-0255(88)90001-1`):**
   - Feasible partial-observation supervisors (`PartialObsSupervisor`) whose control action depends
     only on the natural projection `proj Σo s`.
   - Language observability (`IsObservable`), its equivalence to all-event observability on
     controllable languages (`isObservable_all_events_iff_of_controllable`), and the **Lin–Wonham
     Partial-Observation Supervisor Existence Theorem** (`lw88_partial_obs_supervisor_existence`).
   - Language normality (`IsNormal`), proof that normality implies observability
     (`isObservable_of_isNormal`), arbitrary-union closure (`isNormal_sUnion`), and unique supremal
     normal (`supN`) and controllable-normal (`supCN`) sublanguages.
2. **Strict Separation `Normal ⊊ Observable` & Non-Existence of Supremal Observable Sublanguages
   (`lw88_normal_strict_subset_observable_and_no_supO`):**
   - On the 3-event plant `L = {[], [a], [b], [a, c], [b, c]}` with `Σo = {c}`, `Σuc = ∅`, and
     specification `K = {[], [a], [b], [a, c]}`:
     - `K₁ = prefixes({[a, c]}) = {[], [a], [a, c]}` is prefix-closed, controllable, and
       **observable**, yet **not normal** (since `proj {c} [b] = [] = proj {c} []` while `[b] ∈ L \ K₁`).
     - `K₂ = {[], [a], [b]}` is prefix-closed, controllable, observable, and normal.
     - Their union `K₁ ∪ K₂ = K` is **not observable** (`proj {c} [a] = proj {c} [b]`,
       `[a, c] ∈ K`, `[b, c] ∈ L`, yet `[b, c] ∉ K`), so `K` has **no supremal observable
       sublanguage** (neither unconstrained nor among controllable prefix-closed sublanguages),
       while `supN L Σo K = K₂ ⊊ K`.
3. **Tsitsiklis (1989) `PSPACE`-Hardness via `k`-DFA Intersection (`doi:10.1007/BF02551817`,
   `Kozen 1977` `doi:10.1109/SFCS.1977.16`):**
   - Exact linear-size finite-automaton reduction from `k`-DFA intersection non-emptiness to
     nonblocking partial-observation supervisor existence
     (`tsitsiklis89_dfa_inter_iff_nonblocking_po_supervisor`,
     `tsitsiklis89_spec_automaton_state_count`).
   - Direct polynomial-size Kozen (1977) reduction from arbitrary `s`-cell space-bounded
     deterministic Turing machine acceptance (`AcceptsInSpace M s x`) to `(s + 1)`-DFA intersection
     non-emptiness (`kozen77_space_tm_iff_dfa_inter`), yielding end-to-end `PSPACE`-hardness of
     partial-observation supervisor existence (`tsitsiklis89_pspace_hardness_po_supervisor`).
-/

set_option autoImplicit false

namespace PNP.LinWonhamObservabilityNormalityCore

open PNP.RamadgeWonhamControllabilityCore

/-! ## Section 1: Partial-Observation Supervisors, Observability, & Normality (Lin–Wonham '88) -/

section ObservabilityAndNormality

variable {α : Type*} [DecidableEq α]

/-- A partial-observation admissible supervisor with observable event set `Σo : Finset Σ`:
in addition to never disabling uncontrollable events `Σuc`, its control decision depends solely on
the natural projection `proj Σo s` of the observed trace. -/
structure PartialObsSupervisor (α : Type*) [DecidableEq α] (Euc : Set α) (Eo : Finset α)
    extends Supervisor α Euc where
  -- Observation feasibility: indistinguishable traces receive identical control patterns.
  feasible : ∀ s s' : List α, proj Eo s = proj Eo s' → enable s = enable s'

/-- **Lin–Wonham (1988) Observability:** a language `K` is observable with respect to plant
language `L`, uncontrollable events `Σuc`, and observable events `Σo` when for every pair of
indistinguishable prefixes `s, s' ∈ prefixClosure K` (`proj Σo s = proj Σo s'`) and every
controllable event `σ ∉ Σuc`, if `s ++ [σ] ∈ prefixClosure K` and `s' ++ [σ] ∈ L`, then
`s' ++ [σ] ∈ prefixClosure K`. -/
def IsObservable (L : DESLang α) (Euc : Set α) (Eo : Finset α) (K : DESLang α) : Prop :=
  ∀ s s' : List α, ∀ σ : α,
    σ ∉ Euc → proj Eo s = proj Eo s' →
    s ∈ prefixClosure K → s ++ [σ] ∈ prefixClosure K →
    s' ∈ prefixClosure K → s' ++ [σ] ∈ L →
    s' ++ [σ] ∈ prefixClosure K

/-- For a prefix-closed language `K`, observability simplifies directly to membership in `K`. -/
theorem isObservable_iff_of_prefixClosed {L K : DESLang α} {Euc : Set α} {Eo : Finset α}
    (hK : IsPrefixClosed K) :
    IsObservable L Euc Eo K ↔
      ∀ s s' : List α, ∀ σ : α,
        σ ∉ Euc → proj Eo s = proj Eo s' →
        s ∈ K → s ++ [σ] ∈ K → s' ∈ K → s' ++ [σ] ∈ L → s' ++ [σ] ∈ K := by
  simp [IsObservable, hK.prefixClosure_eq]

/-- On a controllable language `K`, restricting observability to controllable events `σ ∉ Σuc` is
equivalent to requiring the observability implication for every event `σ : Σ`. -/
theorem isObservable_all_events_iff_of_controllable {L K : DESLang α} {Euc : Set α}
    {Eo : Finset α} (hctrl : IsControllable L Euc K) :
    IsObservable L Euc Eo K ↔
      ∀ s s' : List α, ∀ σ : α,
        proj Eo s = proj Eo s' →
        s ∈ prefixClosure K → s ++ [σ] ∈ prefixClosure K →
        s' ∈ prefixClosure K → s' ++ [σ] ∈ L →
        s' ++ [σ] ∈ prefixClosure K := by
  constructor
  · intro hobs s s' σ hproj hs hsσ hs' hs'L
    by_cases hσ : σ ∈ Euc
    · exact hctrl s' hs' σ hσ hs'L
    · exact hobs s s' σ hσ hproj hs hsσ hs' hs'L
  · intro hall s s' σ _ hproj hs hsσ hs' hs'L
    exact hall s s' σ hproj hs hsσ hs' hs'L

/-- The closed-loop language of any partial-observation supervisor is observable with respect to
`(L, Σuc, Σo)`. -/
theorem isObservable_closedLoopLang {L : DESLang α} {Euc : Set α} {Eo : Finset α}
    (f : PartialObsSupervisor α Euc Eo) :
    IsObservable L Euc Eo (closedLoopLang L f.toSupervisor) := by
  rw [isObservable_iff_of_prefixClosed (isPrefixClosed_closedLoopLang f.toSupervisor)]
  intro s s' σ _ hproj _ hsσ hs' hs'L
  have hσ : σ ∈ f.enable s := (closedLoopLang_dropLast hsσ).2
  rw [f.feasible s s' hproj] at hσ
  exact closedLoopLang.snoc hs' hσ hs'L

/-- Canonical Lin–Wonham partial-observation supervisor realizing a prefix-closed controllable
observable specification `K`: enables `Σuc` plus every event `σ` that extends some trace in `K`
having the same projection as `s`. -/
def canonicalPOSupervisor (Euc : Set α) (Eo : Finset α) (K : DESLang α) :
    PartialObsSupervisor α Euc Eo where
  enable s := Euc ∪ { σ | ∃ u ∈ K, proj Eo u = proj Eo s ∧ u ++ [σ] ∈ K }
  admissible _ _ hσ := Or.inl hσ
  feasible s s' hproj := by
    simp [hproj]

/-- **Lin–Wonham (1988) Partial-Observation Supervisor Existence Theorem:**
Let `L` be a plant language and `K ⊆ L` be nonempty. There exists a feasible admissible
partial-observation supervisor `f` with `closedLoopLang L f.toSupervisor = K` iff `K` is
prefix-closed, controllable with respect to `(L, Σuc)`, and observable with respect to
`(L, Σuc, Σo)`. -/
theorem lw88_partial_obs_supervisor_existence {L K : DESLang α} {Euc : Set α} {Eo : Finset α}
    (hKsub : K ⊆ L) (hKne : K.Nonempty) :
    (∃ f : PartialObsSupervisor α Euc Eo, closedLoopLang L f.toSupervisor = K) ↔
      IsPrefixClosed K ∧ IsControllable L Euc K ∧ IsObservable L Euc Eo K := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨isPrefixClosed_closedLoopLang f.toSupervisor,
      isControllable_closedLoopLang f.toSupervisor,
      isObservable_closedLoopLang f⟩
  · rintro ⟨hKpc, hKctrl, hKobs⟩
    refine ⟨canonicalPOSupervisor Euc Eo K, ?_⟩
    apply Set.Subset.antisymm
    · intro w hw
      induction hw with
      | nil _ => exact hKpc.nil_mem hKne
      | snoc _ hσ hsL ih =>
        rename_i s' σ _
        rcases hσ with huc | ⟨u, huK, hproj, huσK⟩
        · exact (isControllable_iff_of_prefixClosed hKpc).mp hKctrl s' ih σ huc hsL
        · by_cases hσuc : σ ∈ Euc
          · exact (isControllable_iff_of_prefixClosed hKpc).mp hKctrl s' ih σ hσuc hsL
          · exact (isObservable_iff_of_prefixClosed hKpc).mp hKobs u s' σ hσuc hproj
              huK huσK ih hsL
    · intro w hw
      induction w using List.reverseRecOn with
      | nil => exact closedLoopLang.nil (hKsub hw)
      | append_singleton s σ ih =>
        have hsK : s ∈ K := hKpc (s ++ [σ]) hw s ⟨[σ], rfl⟩
        exact closedLoopLang.snoc (ih hsK) (Or.inr ⟨s, hsK, rfl, hw⟩) (hKsub hw)

/-- **Lin–Wonham (1988) Normality:** a language `K` is normal with respect to plant language `L`
and observable events `Σo` when `prefixClosure K = invProjLang Σo (projLang Σo (prefixClosure K)) ∩ L`. -/
def IsNormal (L : DESLang α) (Eo : Finset α) (K : DESLang α) : Prop :=
  prefixClosure K = invProjLang Eo (projLang Eo (prefixClosure K)) ∩ L

/-- Pointwise characterization of normality for sublanguages `K ⊆ L` of a prefix-closed plant `L`. -/
theorem isNormal_iff_of_subset {L K : DESLang α} {Eo : Finset α}
    (hL : IsPrefixClosed L) (hKsub : K ⊆ L) :
    IsNormal L Eo K ↔
      ∀ s ∈ L, ∀ u ∈ prefixClosure K, proj Eo s = proj Eo u → s ∈ prefixClosure K := by
  have hpcSub : prefixClosure K ⊆ L := by
    rintro u ⟨v, hv⟩
    exact hL (u ++ v) (hKsub hv) u ⟨v, rfl⟩
  constructor
  · intro hnorm s hsL u hu hproj
    rw [hnorm]
    exact ⟨⟨u, hu, hproj.symm⟩, hsL⟩
  · intro h
    apply Set.Subset.antisymm
    · intro u hu
      exact ⟨⟨u, hu, rfl⟩, hpcSub hu⟩
    · rintro s ⟨⟨u, hu, hproj⟩, hsL⟩
      exact h s hsL u hu hproj.symm

/-- A language `K` is normal iff its prefix closure `prefixClosure K` is normal. -/
theorem isNormal_prefixClosure_iff (L : DESLang α) (Eo : Finset α) (K : DESLang α) :
    IsNormal L Eo (prefixClosure K) ↔ IsNormal L Eo K := by
  simp [IsNormal, prefixClosure_idem]

/-- **Lin–Wonham (1988) Proposition 4.1:** every normal sublanguage `K ⊆ L` of a prefix-closed
plant `L` is observable (for every choice of uncontrollable event set `Σuc`). -/
theorem isObservable_of_isNormal {L K : DESLang α} {Euc : Set α} {Eo : Finset α}
    (hL : IsPrefixClosed L) (hKsub : K ⊆ L) (hnorm : IsNormal L Eo K) :
    IsObservable L Euc Eo K := by
  have hpt := (isNormal_iff_of_subset hL hKsub).mp hnorm
  intro s s' σ _ hproj _ hsσ _ hs'L
  have hproj' : proj Eo (s' ++ [σ]) = proj Eo (s ++ [σ]) := by
    rw [proj_append, proj_append, hproj]
  exact hpt (s' ++ [σ]) hs'L (s ++ [σ]) hsσ hproj'

/-- The empty language is always normal. -/
theorem isNormal_empty (L : DESLang α) (Eo : Finset α) : IsNormal L Eo ∅ := by
  ext w
  simp [prefixClosure_empty, projLang, invProjLang]

/-- Normality is closed under arbitrary unions (`⋃₀`). -/
theorem isNormal_sUnion {L : DESLang α} {Eo : Finset α} {ℱ : Set (DESLang α)}
    (h : ∀ K ∈ ℱ, IsNormal L Eo K) :
    IsNormal L Eo (⋃₀ ℱ) := by
  unfold IsNormal
  ext w
  simp only [prefixClosure_sUnion, Set.mem_inter_iff, invProjLang, Set.mem_ofPred_eq, projLang,
    Set.mem_image, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨K, hK, hwK⟩
    have hKe := h K hK
    rw [hKe] at hwK
    rcases hwK with ⟨⟨u, hu, hproj⟩, hwL⟩
    exact ⟨⟨u, ⟨K, hK, hu⟩, hproj⟩, hwL⟩
  · rintro ⟨⟨u, ⟨K, hK, hu⟩, hproj⟩, hwL⟩
    refine ⟨K, hK, ?_⟩
    rw [h K hK]
    exact ⟨⟨u, hu, hproj⟩, hwL⟩

/-- **Supremal Normal Sublanguage (`supN`):** the union of all normal sublanguages of `K` with
respect to `(L, Σo)`. -/
def supN (L : DESLang α) (Eo : Finset α) (K : DESLang α) : DESLang α :=
  ⋃₀ { M | M ⊆ K ∧ IsNormal L Eo M }

/-- `supN L Σo K` is contained in `K`. -/
theorem supN_subset (L : DESLang α) (Eo : Finset α) (K : DESLang α) :
    supN L Eo K ⊆ K := by
  rintro w ⟨M, ⟨hMK, _⟩, hwM⟩
  exact hMK hwM

/-- `supN L Σo K` is normal with respect to `(L, Σo)`. -/
theorem supN_normal (L : DESLang α) (Eo : Finset α) (K : DESLang α) :
    IsNormal L Eo (supN L Eo K) :=
  isNormal_sUnion fun _ hM => hM.2

/-- Every normal sublanguage `M ⊆ K` is contained in `supN L Σo K`. -/
theorem subset_supN {L K M : DESLang α} {Eo : Finset α}
    (hMK : M ⊆ K) (hMnorm : IsNormal L Eo M) :
    M ⊆ supN L Eo K :=
  Set.subset_sUnion_of_mem ⟨hMK, hMnorm⟩

/-- Uniqueness of the supremal normal sublanguage `supN`. -/
theorem supN_unique {L K S : DESLang α} {Eo : Finset α}
    (hSK : S ⊆ K) (hSnorm : IsNormal L Eo S)
    (hmax : ∀ M, M ⊆ K → IsNormal L Eo M → M ⊆ S) :
    S = supN L Eo K :=
  Set.Subset.antisymm (subset_supN hSK hSnorm) (hmax _ (supN_subset L Eo K) (supN_normal L Eo K))

/-- `supN` preserves prefix-closedness. -/
theorem isPrefixClosed_supN {L K : DESLang α} {Eo : Finset α} (hK : IsPrefixClosed K) :
    IsPrefixClosed (supN L Eo K) := by
  have hpcSub : prefixClosure (supN L Eo K) ⊆ K :=
    (prefixClosure_mono (supN_subset L Eo K)).trans hK.prefixClosure_eq.subset
  have hpcNorm : IsNormal L Eo (prefixClosure (supN L Eo K)) :=
    (isNormal_prefixClosure_iff L Eo (supN L Eo K)).mpr (supN_normal L Eo K)
  exact prefixClosure_eq_self_iff.mp
    (Set.Subset.antisymm (subset_supN hpcSub hpcNorm) (subset_prefixClosure _))

/-- **Supremal Controllable and Normal Sublanguage (`supCN`):** the unique largest sublanguage
of `K` that is simultaneously controllable with respect to `(L, Σuc)` and normal with respect to
`(L, Σo)`. -/
def supCN (L : DESLang α) (Euc : Set α) (Eo : Finset α) (K : DESLang α) : DESLang α :=
  ⋃₀ { M | M ⊆ K ∧ IsControllable L Euc M ∧ IsNormal L Eo M }

/-- `supCN` is contained in `K`, controllable, normal, universal, and preserves prefix-closedness. -/
theorem supCN_properties {L K : DESLang α} {Euc : Set α} {Eo : Finset α}
    (hK : IsPrefixClosed K) :
    supCN L Euc Eo K ⊆ K ∧
    IsControllable L Euc (supCN L Euc Eo K) ∧
    IsNormal L Eo (supCN L Euc Eo K) ∧
    IsPrefixClosed (supCN L Euc Eo K) ∧
    (∀ M, M ⊆ K → IsControllable L Euc M → IsNormal L Eo M → M ⊆ supCN L Euc Eo K) := by
  have hsub : supCN L Euc Eo K ⊆ K := by
    rintro w ⟨M, ⟨hMK, _, _⟩, hwM⟩
    exact hMK hwM
  have hctrl : IsControllable L Euc (supCN L Euc Eo K) :=
    isControllable_sUnion fun _ hM => hM.2.1
  have hnorm : IsNormal L Eo (supCN L Euc Eo K) :=
    isNormal_sUnion fun _ hM => hM.2.2
  have huniv : ∀ M, M ⊆ K → IsControllable L Euc M → IsNormal L Eo M → M ⊆ supCN L Euc Eo K :=
    fun _ hMK hMc hMn => Set.subset_sUnion_of_mem ⟨hMK, hMc, hMn⟩
  have hpc : IsPrefixClosed (supCN L Euc Eo K) := by
    have hpcSub : prefixClosure (supCN L Euc Eo K) ⊆ K :=
      (prefixClosure_mono hsub).trans hK.prefixClosure_eq.subset
    have hpcC : IsControllable L Euc (prefixClosure (supCN L Euc Eo K)) :=
      (isControllable_prefixClosure_iff _ _ _).mpr hctrl
    have hpcN : IsNormal L Eo (prefixClosure (supCN L Euc Eo K)) :=
      (isNormal_prefixClosure_iff _ _ _).mpr hnorm
    exact prefixClosure_eq_self_iff.mp
      (Set.Subset.antisymm (huniv _ hpcSub hpcC hpcN) (subset_prefixClosure _))
  exact ⟨hsub, hctrl, hnorm, hpc, huniv⟩

end ObservabilityAndNormality

/-! ## Section 2: Strict Separation `Normal ⊊ Observable` & Non-Existence of `supO` -/

section LinWonhamCounterexample

/-- Three-event alphabet `{a, b, c}` for the Lin–Wonham (1988) observability vs. normality
separation and non-existence of supremal observable sublanguages. -/
inductive LWEvent : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- Plant language `L = {[], [a], [b], [a, c], [b, c]}`. -/
def lwPlantL : DESLang LWEvent :=
  { w | w = [] ∨ w = [.a] ∨ w = [.b] ∨ w = [.a, .c] ∨ w = [.b, .c] }

/-- Legal specification `K = {[], [a], [b], [a, c]}` (forbidding `[b, c]`). -/
def lwSpecK : DESLang LWEvent :=
  { w | w = [] ∨ w = [.a] ∨ w = [.b] ∨ w = [.a, .c] }

/-- Sublanguage `K₁ = prefixes({[a, c]}) = {[], [a], [a, c]}`: controllable and observable yet NOT
normal under `Σo = {c}`. -/
def lwSubK₁ : DESLang LWEvent :=
  { w | w = [] ∨ w = [.a] ∨ w = [.a, .c] }

/-- Sublanguage `K₂ = {[], [a], [b]}`: controllable, observable, and normal under `Σo = {c}`. -/
def lwSubK₂ : DESLang LWEvent :=
  { w | w = [] ∨ w = [.a] ∨ w = [.b] }

/-- Observable event set `Σo = {c}` (both `a` and `b` are unobservable). -/
def lwObs : Finset LWEvent := { LWEvent.c }

/-- Uncontrollable event set `Σuc = ∅` (all three events controllable). -/
def lwUnctrl : Set LWEvent := ∅

private theorem prefix_of_pair {α : Type*} {x y : α} {u : List α} (hu : u <+: [x, y]) :
    u = [] ∨ u = [x] ∨ u = [x, y] := by
  rcases hu with ⟨v, hv⟩
  cases u with
  | nil => exact Or.inl rfl
  | cons a u' =>
    simp only [List.cons_append, List.cons.injEq] at hv
    rcases hv with ⟨rfl, hv'⟩
    cases u' with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b u'' =>
      simp only [List.cons_append, List.cons.injEq] at hv'
      rcases hv' with ⟨rfl, hv''⟩
      rcases List.append_eq_nil_iff.mp hv'' with ⟨rfl, _⟩
      exact Or.inr (Or.inr rfl)

private theorem prefix_of_singleton {α : Type*} {x : α} {u : List α} (hu : u <+: [x]) :
    u = [] ∨ u = [x] := by
  rcases hu with ⟨v, hv⟩
  cases u with
  | nil => exact Or.inl rfl
  | cons a u' =>
    simp only [List.cons_append, List.cons.injEq] at hv
    rcases hv with ⟨rfl, hv'⟩
    rcases List.append_eq_nil_iff.mp hv' with ⟨rfl, _⟩
    exact Or.inr rfl

/-- `lwPlantL` is prefix-closed. -/
theorem lwPlantL_isPrefixClosed : IsPrefixClosed lwPlantL := by
  intro w hw u hu
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · rw [List.prefix_nil.mp hu]; exact Or.inl rfl
  · rcases prefix_of_singleton hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases prefix_of_singleton hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases prefix_of_pair hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rcases prefix_of_pair hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- `lwSpecK` is prefix-closed. -/
theorem lwSpecK_isPrefixClosed : IsPrefixClosed lwSpecK := by
  intro w hw u hu
  rcases hw with rfl | rfl | rfl | rfl
  · rw [List.prefix_nil.mp hu]; exact Or.inl rfl
  · rcases prefix_of_singleton hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases prefix_of_singleton hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases prefix_of_pair hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- `lwSubK₁` is prefix-closed. -/
theorem lwSubK₁_isPrefixClosed : IsPrefixClosed lwSubK₁ := by
  intro w hw u hu
  rcases hw with rfl | rfl | rfl
  · rw [List.prefix_nil.mp hu]; exact Or.inl rfl
  · rcases prefix_of_singleton hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases prefix_of_pair hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- `lwSubK₂` is prefix-closed. -/
theorem lwSubK₂_isPrefixClosed : IsPrefixClosed lwSubK₂ := by
  intro w hw u hu
  rcases hw with rfl | rfl | rfl
  · rw [List.prefix_nil.mp hu]; exact Or.inl rfl
  · rcases prefix_of_singleton hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases prefix_of_singleton hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

/-- **Lin–Wonham (1988) Strict Separation `Normal ⊊ Observable` & Non-Existence of Supremal
Observable Sublanguages:**
1. `K₁ = prefixes({[a, c]})` is prefix-closed, controllable, and **observable**, yet **not normal**.
2. `K₂ = {[], [a], [b]}` is prefix-closed, controllable, observable, and normal.
3. `K = K₁ ∪ K₂ = {[], [a], [b], [a, c]}` is **not observable**.
4. `K` admits **no supremal observable sublanguage** (even restricting to controllable prefix-closed
   sublanguages), whereas `supN lwPlantL lwObs lwSpecK = K₂` exists uniquely and strictly misses
   `[a, c] ∈ K₁`. -/
theorem lw88_normal_strict_subset_observable_and_no_supO :
    (IsPrefixClosed lwSubK₁ ∧ IsControllable lwPlantL lwUnctrl lwSubK₁ ∧
      IsObservable lwPlantL lwUnctrl lwObs lwSubK₁ ∧ ¬ IsNormal lwPlantL lwObs lwSubK₁) ∧
    (IsPrefixClosed lwSubK₂ ∧ IsControllable lwPlantL lwUnctrl lwSubK₂ ∧
      IsObservable lwPlantL lwUnctrl lwObs lwSubK₂ ∧ IsNormal lwPlantL lwObs lwSubK₂) ∧
    (lwSubK₁ ∪ lwSubK₂ = lwSpecK ∧ ¬ IsObservable lwPlantL lwUnctrl lwObs lwSpecK) ∧
    (¬ ∃ S : DESLang LWEvent, S ⊆ lwSpecK ∧ IsObservable lwPlantL lwUnctrl lwObs S ∧
      ∀ M, M ⊆ lwSpecK → IsPrefixClosed M → IsControllable lwPlantL lwUnctrl M →
        IsObservable lwPlantL lwUnctrl lwObs M → M ⊆ S) ∧
    supN lwPlantL lwObs lwSpecK = lwSubK₂ := by
  have hctrlAll : ∀ K : DESLang LWEvent, IsControllable lwPlantL lwUnctrl K := by
    intro K _ _ _ hσ _
    exact False.elim hσ
  have hK1obs : IsObservable lwPlantL lwUnctrl lwObs lwSubK₁ := by
    rw [isObservable_iff_of_prefixClosed lwSubK₁_isPrefixClosed]
    intro s s' σ _ hproj hs hsσ hs' hs'L
    rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;> cases σ
    all_goals
      simp only [lwSubK₁, lwPlantL, Set.mem_ofPred_eq, List.nil_append, List.cons_append,
        List.cons.injEq, reduceCtorEq, and_false, or_false, and_true, or_true] at hsσ hs'L ⊢
  have hK1notNorm : ¬ IsNormal lwPlantL lwObs lwSubK₁ := by
    intro hnorm
    have hK1subL : lwSubK₁ ⊆ lwPlantL := by
      rintro w (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have hb : [LWEvent.b] ∈ prefixClosure lwSubK₁ :=
      (isNormal_iff_of_subset lwPlantL_isPrefixClosed hK1subL).mp hnorm
        [.b] (Or.inr (Or.inr (Or.inl rfl))) [] (subset_prefixClosure _ (Or.inl rfl))
        (by decide)
    rw [lwSubK₁_isPrefixClosed.prefixClosure_eq] at hb
    rcases hb with h | h | h <;> cases h
  have hK2subL : lwSubK₂ ⊆ lwPlantL := by
    rintro w (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hK2norm : IsNormal lwPlantL lwObs lwSubK₂ := by
    rw [isNormal_iff_of_subset lwPlantL_isPrefixClosed hK2subL]
    intro s hsL u hu hproj
    rw [lwSubK₂_isPrefixClosed.prefixClosure_eq] at hu ⊢
    rcases hsL with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · rcases hu with rfl | rfl | rfl <;> simp [proj, lwObs] at hproj
    · rcases hu with rfl | rfl | rfl <;> simp [proj, lwObs] at hproj
  have hK2obs : IsObservable lwPlantL lwUnctrl lwObs lwSubK₂ :=
    isObservable_of_isNormal lwPlantL_isPrefixClosed hK2subL hK2norm
  have hunion : lwSubK₁ ∪ lwSubK₂ = lwSpecK := by
    ext w
    simp only [Set.mem_union, lwSubK₁, lwSubK₂, lwSpecK, Set.mem_ofPred_eq]
    tauto
  have hKnotObs : ¬ IsObservable lwPlantL lwUnctrl lwObs lwSpecK := by
    intro hobs
    have hbc : [LWEvent.b, LWEvent.c] ∈ lwSpecK :=
      (isObservable_iff_of_prefixClosed lwSpecK_isPrefixClosed).mp hobs
        [.a] [.b] .c (by simp [lwUnctrl]) (by decide)
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rcases hbc with h | h | h | h <;> cases h
  have hnoSupO :
      ¬ ∃ S : DESLang LWEvent, S ⊆ lwSpecK ∧ IsObservable lwPlantL lwUnctrl lwObs S ∧
        ∀ M, M ⊆ lwSpecK → IsPrefixClosed M → IsControllable lwPlantL lwUnctrl M →
          IsObservable lwPlantL lwUnctrl lwObs M → M ⊆ S := by
    rintro ⟨S, hSK, hSobs, hmax⟩
    have hK1subK : lwSubK₁ ⊆ lwSpecK := by rw [← hunion]; exact Set.subset_union_left
    have hK2subK : lwSubK₂ ⊆ lwSpecK := by rw [← hunion]; exact Set.subset_union_right
    have h1 : lwSubK₁ ⊆ S := hmax lwSubK₁ hK1subK lwSubK₁_isPrefixClosed (hctrlAll _) hK1obs
    have h2 : lwSubK₂ ⊆ S := hmax lwSubK₂ hK2subK lwSubK₂_isPrefixClosed (hctrlAll _) hK2obs
    have hEq : S = lwSpecK :=
      Set.Subset.antisymm hSK (by rw [← hunion]; exact Set.union_subset h1 h2)
    rw [hEq] at hSobs
    exact hKnotObs hSobs
  have hsupN : supN lwPlantL lwObs lwSpecK = lwSubK₂ := by
    have hK2subK : lwSubK₂ ⊆ lwSpecK := by rw [← hunion]; exact Set.subset_union_right
    apply Set.Subset.antisymm
    · intro w hw
      have hpcS : IsPrefixClosed (supN lwPlantL lwObs lwSpecK) :=
        isPrefixClosed_supN lwSpecK_isPrefixClosed
      have hsubL : supN lwPlantL lwObs lwSpecK ⊆ lwPlantL := by
        intro u hu
        rcases supN_subset lwPlantL lwObs lwSpecK hu with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      have hpt := (isNormal_iff_of_subset lwPlantL_isPrefixClosed hsubL).mp
        (supN_normal lwPlantL lwObs lwSpecK)
      rcases supN_subset lwPlantL lwObs lwSpecK hw with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso
        have hbc : [LWEvent.b, LWEvent.c] ∈ prefixClosure (supN lwPlantL lwObs lwSpecK) :=
          hpt [.b, .c] (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            [.a, .c] (subset_prefixClosure _ hw) (by decide)
        rw [hpcS.prefixClosure_eq] at hbc
        rcases supN_subset lwPlantL lwObs lwSpecK hbc with h | h | h | h <;> cases h
    · exact subset_supN hK2subK hK2norm
  exact ⟨⟨lwSubK₁_isPrefixClosed, hctrlAll _, hK1obs, hK1notNorm⟩,
    ⟨lwSubK₂_isPrefixClosed, hctrlAll _, hK2obs, hK2norm⟩,
    ⟨hunion, hKnotObs⟩, hnoSupO, hsupN⟩

end LinWonhamCounterexample

/-! ## Section 3: Tsitsiklis (1989) Reduction from `k`-DFA Intersection to PO Supervisor Existence -/

section Tsitsiklis89Reduction

/-- Concrete finite-state complete DFA over finite state space `Fin numStates`. -/
structure FinDFA (Γ : Type*) where
  -- Number of states.
  numStates : ℕ
  -- Nonempty state space witness.
  numStates_pos : 0 < numStates
  -- Start state.
  start : Fin numStates
  -- Total deterministic transition function.
  step : Fin numStates → Γ → Fin numStates
  -- Boolean acceptance predicate on states.
  accept : Fin numStates → Bool

/-- Multi-step evaluation of a `FinDFA` from state `q` along word `w`. -/
def FinDFA.evalFrom {Γ : Type*} (D : FinDFA Γ) : Fin D.numStates → List Γ → Fin D.numStates
  | q, [] => q
  | q, a :: w => D.evalFrom (D.step q a) w

/-- `FinDFA.evalFrom` distributes over word concatenation. -/
theorem FinDFA.evalFrom_append {Γ : Type*} (D : FinDFA Γ) (q : Fin D.numStates) (u v : List Γ) :
    D.evalFrom q (u ++ v) = D.evalFrom (D.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (D.step q a)

/-- Boolean acceptance of word `w` by `FinDFA D`. -/
def FinDFA.accepts {Γ : Type*} (D : FinDFA Γ) (w : List Γ) : Bool :=
  D.accept (D.evalFrom D.start w)

/-- **`k`-DFA Intersection Non-Emptiness:** there exists a word `w : List Γ` simultaneously
accepted by every DFA in `Ds`. -/
def DFAInterNonempty {Γ : Type*} (Ds : List (FinDFA Γ)) : Prop :=
  ∃ w : List Γ, ∀ D ∈ Ds, D.accepts w = true

/-- Equivalent indexed formulation of `DFAInterNonempty`. -/
theorem dfaInterNonempty_iff_forall_fin {Γ : Type*} (Ds : List (FinDFA Γ)) :
    DFAInterNonempty Ds ↔ ∃ w : List Γ, ∀ i : Fin Ds.length, (Ds.get i).accepts w = true := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, fun i => hw (Ds.get i) (List.get_mem Ds i)⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun D hD => ?_⟩
    rcases List.mem_iff_get.mp hD with ⟨i, rfl⟩
    exact hw i

/-- Event alphabet for Tsitsiklis (1989)'s reduction from `k`-DFA intersection to nonblocking
partial-observation supervisor existence: `sym c` replays a letter of `Γ`, `tag i` is an
unobservable, uncontrollable branch selector for DFA `i : Fin k`, and `endEv` is the sole terminal
completion event. -/
inductive TsEvent (Γ : Type*) (k : ℕ) : Type _
  | sym (c : Γ)
  | tag (i : Fin k)
  | endEv
  deriving DecidableEq

/-- Plant generated language `L` for Tsitsiklis (1989)'s `k`-branch construction:
`{[]} ∪ {tag i :: w.map sym} ∪ {tag i :: w.map sym ++ [endEv]}`. -/
def tsPlantL {Γ : Type*} (k : ℕ) : DESLang (TsEvent Γ k) :=
  { s | s = [] ∨
    (∃ (i : Fin k) (w : List Γ), s = TsEvent.tag i :: w.map TsEvent.sym) ∨
    (∃ (i : Fin k) (w : List Γ), s = TsEvent.tag i :: w.map TsEvent.sym ++ [TsEvent.endEv]) }

/-- Marked language `Lm` of Tsitsiklis (1989)'s plant: completed branch traces ending in `endEv`. -/
def tsPlantLm {Γ : Type*} (k : ℕ) : DESLang (TsEvent Γ k) :=
  { s | ∃ (i : Fin k) (w : List Γ), s = TsEvent.tag i :: w.map TsEvent.sym ++ [TsEvent.endEv] }

/-- Legal prefix-closed specification `E(Ds)` for Tsitsiklis (1989)'s reduction: forbids `endEv`
on branch `i` unless `w` is accepted by DFA `Ds[i]`. -/
def tsSpecE {Γ : Type*} (Ds : List (FinDFA Γ)) : DESLang (TsEvent Γ Ds.length) :=
  { s | s = [] ∨
    (∃ (i : Fin Ds.length) (w : List Γ), s = TsEvent.tag i :: w.map TsEvent.sym) ∨
    (∃ (i : Fin Ds.length) (w : List Γ),
      (Ds.get i).accepts w = true ∧
      s = TsEvent.tag i :: w.map TsEvent.sym ++ [TsEvent.endEv]) }

/-- Uncontrollable events in Tsitsiklis (1989)'s reduction: all branch selectors `tag i`. -/
def tsUnctrl (Γ : Type*) (k : ℕ) : Set (TsEvent Γ k) :=
  { e | ∃ i : Fin k, e = TsEvent.tag i }

/-- Observable events in Tsitsiklis (1989)'s reduction: all symbol events `sym c` and `endEv`
(every branch tag `tag i` is unobservable). -/
def tsObs (Γ : Type*) [Fintype Γ] [DecidableEq Γ] (k : ℕ) : Finset (TsEvent Γ k) :=
  (Finset.univ.image TsEvent.sym) ∪ { TsEvent.endEv }

/-- State space of the explicit finite-state `DESAutomaton` recognizing `tsSpecE Ds`:
initial state, one state per `(i, q)` across the `k` input DFAs, plus one terminal accepting state. -/
abbrev TsSpecState {Γ : Type*} (Ds : List (FinDFA Γ)) : Type :=
  Unit ⊕ (Σ i : Fin Ds.length, Fin (Ds.get i).numStates) ⊕ Unit

/-- Explicit finite-state `DESAutomaton` whose generated language is exactly `tsSpecE Ds` and
whose total state count is `2 + ∑ i, (Ds.get i).numStates` (linear in the input size). -/
def tsSpecAutomaton {Γ : Type*} (Ds : List (FinDFA Γ)) :
    DESAutomaton (TsEvent Γ Ds.length) (TsSpecState Ds) where
  start := Sum.inl ()
  marked := { Sum.inr (Sum.inr ()) }
  uncontrollable := tsUnctrl Γ Ds.length
  step
    | Sum.inl (), TsEvent.tag i => some (Sum.inr (Sum.inl ⟨i, (Ds.get i).start⟩))
    | Sum.inr (Sum.inl ⟨i, q⟩), TsEvent.sym c =>
        some (Sum.inr (Sum.inl ⟨i, (Ds.get i).step q c⟩))
    | Sum.inr (Sum.inl ⟨i, q⟩), TsEvent.endEv =>
        if (Ds.get i).accept q = true then some (Sum.inr (Sum.inr ())) else none
    | _, _ => none

private theorem tsSpecAutomaton_evalFrom_sym {Γ : Type*} (Ds : List (FinDFA Γ))
    (i : Fin Ds.length) (q : Fin (Ds.get i).numStates) (w : List Γ) :
    (tsSpecAutomaton Ds).evalFrom (Sum.inr (Sum.inl ⟨i, q⟩)) (w.map TsEvent.sym) =
      some (Sum.inr (Sum.inl ⟨i, (Ds.get i).evalFrom q w⟩)) := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    simp only [List.map_cons, DESAutomaton.evalFrom, tsSpecAutomaton, Option.bind_some]
    exact ih ((Ds.get i).step q c)

private theorem tsSpecAutomaton_evalFrom_none_of_end {Γ : Type*} (Ds : List (FinDFA Γ))
    (e : TsEvent Γ Ds.length) (u : List (TsEvent Γ Ds.length)) :
    (tsSpecAutomaton Ds).evalFrom (Sum.inr (Sum.inr ())) (e :: u) = none := by
  simp [DESAutomaton.evalFrom, tsSpecAutomaton]

/-- Exact state count of `tsSpecAutomaton Ds`: `2 + ∑ i, (Ds.get i).numStates`. -/
theorem tsitsiklis89_spec_automaton_state_count {Γ : Type*} (Ds : List (FinDFA Γ)) :
    Fintype.card (TsSpecState Ds) = 2 + ∑ i : Fin Ds.length, (Ds.get i).numStates := by
  simp only [TsSpecState, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_fin]
  omega

/-- Exact language match: `(tsSpecAutomaton Ds).generatedLang = tsSpecE Ds`. -/
theorem tsSpecAutomaton_generatedLang_eq {Γ : Type*} (Ds : List (FinDFA Γ)) :
    (tsSpecAutomaton Ds).generatedLang = tsSpecE Ds := by
  ext s
  constructor
  · intro hs
    cases s with
    | nil => exact Or.inl rfl
    | cons e tl =>
      cases e with
      | sym c =>
        simp [DESAutomaton.generatedLang, DESAutomaton.evalFrom, tsSpecAutomaton] at hs
      | endEv =>
        simp [DESAutomaton.generatedLang, DESAutomaton.evalFrom, tsSpecAutomaton] at hs
      | tag i =>
        simp only [DESAutomaton.generatedLang, Set.mem_ofPred_eq, DESAutomaton.evalFrom,
          tsSpecAutomaton, Option.bind_some] at hs
        have haux : ∀ (q : Fin (Ds.get i).numStates) (u : List (TsEvent Γ Ds.length)),
            ((tsSpecAutomaton Ds).evalFrom (Sum.inr (Sum.inl ⟨i, q⟩)) u).isSome →
            (∃ w : List Γ, u = w.map TsEvent.sym) ∨
            (∃ w : List Γ, (Ds.get i).accept ((Ds.get i).evalFrom q w) = true ∧
              u = w.map TsEvent.sym ++ [TsEvent.endEv]) := by
          intro q u
          induction u generalizing q with
          | nil =>
            intro _
            exact Or.inl ⟨[], rfl⟩
          | cons e' u' ih =>
            intro hu
            cases e' with
            | tag _ =>
              simp [DESAutomaton.evalFrom, tsSpecAutomaton] at hu
            | sym c =>
              simp only [DESAutomaton.evalFrom, tsSpecAutomaton, Option.bind_some] at hu
              rcases ih ((Ds.get i).step q c) hu with ⟨w, rfl⟩ | ⟨w, hacc, rfl⟩
              · exact Or.inl ⟨c :: w, rfl⟩
              · exact Or.inr ⟨c :: w, hacc, rfl⟩
            | endEv =>
              simp only [DESAutomaton.evalFrom, tsSpecAutomaton] at hu
              split at hu
              · rename_i hacc
                cases u' with
                | nil => exact Or.inr ⟨[], hacc, rfl⟩
                | cons e'' u'' =>
                  simp [DESAutomaton.evalFrom] at hu
              · simp at hu
        rcases haux (Ds.get i).start tl hs with ⟨w, rfl⟩ | ⟨w, hacc, rfl⟩
        · exact Or.inr (Or.inl ⟨i, w, rfl⟩)
        · exact Or.inr (Or.inr ⟨i, w, hacc, rfl⟩)
  · rintro (rfl | ⟨i, w, rfl⟩ | ⟨i, w, hacc, rfl⟩)
    · rfl
    · change ((tsSpecAutomaton Ds).evalFrom (Sum.inl ()) (TsEvent.tag i :: w.map TsEvent.sym)).isSome
      rw [DESAutomaton.evalFrom]
      change ((some (Sum.inr (Sum.inl ⟨i, (Ds.get i).start⟩))).bind
        (fun q' => (tsSpecAutomaton Ds).evalFrom q' (w.map TsEvent.sym))).isSome
      rw [Option.bind_some, tsSpecAutomaton_evalFrom_sym]
      rfl
    · change ((tsSpecAutomaton Ds).evalFrom (Sum.inl ())
        (TsEvent.tag i :: (w.map TsEvent.sym ++ [TsEvent.endEv]))).isSome
      rw [DESAutomaton.evalFrom]
      change ((some (Sum.inr (Sum.inl ⟨i, (Ds.get i).start⟩))).bind
        (fun q' => (tsSpecAutomaton Ds).evalFrom q' (w.map TsEvent.sym ++ [TsEvent.endEv]))).isSome
      rw [Option.bind_some, DESAutomaton.evalFrom_append, tsSpecAutomaton_evalFrom_sym,
        Option.bind_some]
      simp only [DESAutomaton.evalFrom, tsSpecAutomaton]
      rw [show (Ds.get i).accept ((Ds.get i).evalFrom (Ds.get i).start w) = true from hacc]
      rfl

private theorem proj_tsObs_tag_sym {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {k : ℕ}
    (i : Fin k) (w : List Γ) :
    proj (tsObs Γ k) (TsEvent.tag i :: w.map TsEvent.sym) = w.map TsEvent.sym := by
  have htag : TsEvent.tag i ∉ tsObs Γ k := by
    simp [tsObs]
  rw [proj_cons]
  simp only [htag, ↓reduceIte]
  apply proj_eq_self
  intro e he
  rcases List.mem_map.mp he with ⟨c, _, rfl⟩
  simp [tsObs]

private theorem tsPlantL_prefixClosed {Γ : Type*} (k : ℕ) :
    IsPrefixClosed (tsPlantL (Γ := Γ) k) := by
  intro s hs u hu
  rcases hu with ⟨v, rfl⟩
  rcases hs with h | ⟨i, w, h⟩ | ⟨i, w, h⟩
  · rcases List.append_eq_nil_iff.mp h with ⟨rfl, _⟩
    exact Or.inl rfl
  · cases u with
    | nil => exact Or.inl rfl
    | cons e u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      have hmap : u' <+: w.map TsEvent.sym := ⟨v, h'⟩
      have hlen : u'.length ≤ w.length := by
        have := hmap.length_le
        simpa using this
      refine Or.inr (Or.inl ⟨i, w.take u'.length, ?_⟩)
      have htake : (w.map TsEvent.sym).take u'.length = u' := by
        rw [← h', List.take_left]
      rw [List.map_take, htake]
  · cases u with
    | nil => exact Or.inl rfl
    | cons e u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      cases v with
      | nil =>
        simp only [List.append_nil] at h'
        exact Or.inr (Or.inr ⟨i, w, by simp [h']⟩)
      | cons b v' =>
        have hlen : u'.length ≤ (w.map (TsEvent.sym (k := k))).length := by
          have := congrArg List.length h'
          simp only [List.length_append, List.length_cons, List.length_map, List.length_nil] at this ⊢
          omega
        have htake : (w.map (TsEvent.sym (k := k)) ++ [TsEvent.endEv]).take u'.length = u' := by
          rw [← h', List.take_left]
        rw [List.take_append_of_le_length hlen, ← List.map_take] at htake
        exact Or.inr (Or.inl ⟨i, w.take u'.length, by rw [htake]⟩)

private theorem ts_mem_closedLoop_transfer {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {k : ℕ}
    (f : PartialObsSupervisor (TsEvent Γ k) (tsUnctrl Γ k) (tsObs Γ k))
    (i₀ i : Fin k) (w : List Γ)
    (h0 : TsEvent.tag i₀ :: w.map TsEvent.sym ∈ closedLoopLang (tsPlantL k) f.toSupervisor) :
    TsEvent.tag i :: w.map TsEvent.sym ∈ closedLoopLang (tsPlantL k) f.toSupervisor := by
  induction w using List.reverseRecOn with
  | nil =>
    have hnil : ([] : List (TsEvent Γ k)) ∈ closedLoopLang (tsPlantL k) f.toSupervisor :=
      closedLoopLang.nil (Or.inl rfl)
    have htag : [TsEvent.tag i] ∈ tsPlantL (Γ := Γ) k := Or.inr (Or.inl ⟨i, [], rfl⟩)
    exact closedLoopLang.snoc hnil (f.admissible [] ⟨i, rfl⟩) htag
  | append_singleton w c ih =>
    have h0' : (TsEvent.tag i₀ :: w.map TsEvent.sym) ++ [TsEvent.sym c] ∈
        closedLoopLang (tsPlantL k) f.toSupervisor := by
      simpa [List.map_append] using h0
    obtain ⟨hprev0, hsc⟩ := closedLoopLang_dropLast h0'
    have hprev := ih hprev0
    have hproj : proj (tsObs Γ k) (TsEvent.tag i₀ :: w.map TsEvent.sym) =
        proj (tsObs Γ k) (TsEvent.tag i :: w.map TsEvent.sym) := by
      rw [proj_tsObs_tag_sym, proj_tsObs_tag_sym]
    rw [f.feasible _ _ hproj] at hsc
    have hL : (TsEvent.tag i :: w.map TsEvent.sym) ++ [TsEvent.sym c] ∈ tsPlantL (Γ := Γ) k :=
      Or.inr (Or.inl ⟨i, w ++ [c], by simp [List.map_append]⟩)
    simpa [List.map_append] using closedLoopLang.snoc hprev hsc hL

/-- **Tsitsiklis (1989) `k`-DFA Intersection Reduction Theorem:**
For any nonempty list `Ds` of finite automata over a finite alphabet `Γ`, there exists a
nonblocking feasible partial-observation supervisor realizing a closed-loop language inside
`tsSpecE Ds` iff `⋂_{D ∈ Ds} L(D) ≠ ∅`. -/
theorem tsitsiklis89_dfa_inter_iff_nonblocking_po_supervisor
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (Ds : List (FinDFA Γ)) (hne : 0 < Ds.length) :
    (∃ f : PartialObsSupervisor (TsEvent Γ Ds.length) (tsUnctrl Γ Ds.length) (tsObs Γ Ds.length),
      IsNonblocking (tsPlantL Ds.length) (tsPlantLm Ds.length) f.toSupervisor ∧
      closedLoopLang (tsPlantL Ds.length) f.toSupervisor ⊆ tsSpecE Ds) ↔
      DFAInterNonempty Ds := by
  rw [dfaInterNonempty_iff_forall_fin]
  constructor
  · rintro ⟨f, hnb, hsub⟩
    let i₀ : Fin Ds.length := ⟨0, hne⟩
    have htag0 : [TsEvent.tag i₀] ∈ closedLoopLang (tsPlantL Ds.length) f.toSupervisor :=
      closedLoopLang.snoc (closedLoopLang.nil (Or.inl rfl)) (f.admissible [] ⟨i₀, rfl⟩)
        (Or.inr (Or.inl ⟨i₀, [], rfl⟩))
    rw [← hnb] at htag0
    rcases htag0 with ⟨v, hvCL, hvLm⟩
    rcases hvLm with ⟨j, w, heq⟩
    have hj : j = i₀ := by
      cases heq
      rfl
    subst hj
    have h0w : TsEvent.tag i₀ :: w.map TsEvent.sym ++ [TsEvent.endEv] ∈
        closedLoopLang (tsPlantL Ds.length) f.toSupervisor := by
      simpa [heq] using hvCL
    have h0w' : (TsEvent.tag i₀ :: w.map TsEvent.sym) ++ [TsEvent.endEv] ∈
        closedLoopLang (tsPlantL Ds.length) f.toSupervisor := h0w
    obtain ⟨h0pre, hend0⟩ := closedLoopLang_dropLast h0w'
    refine ⟨w, fun i => ?_⟩
    have hipre : TsEvent.tag i :: w.map TsEvent.sym ∈
        closedLoopLang (tsPlantL Ds.length) f.toSupervisor :=
      ts_mem_closedLoop_transfer f i₀ i w h0pre
    have hproj : proj (tsObs Γ Ds.length) (TsEvent.tag i₀ :: w.map TsEvent.sym) =
        proj (tsObs Γ Ds.length) (TsEvent.tag i :: w.map TsEvent.sym) := by
      rw [proj_tsObs_tag_sym, proj_tsObs_tag_sym]
    have hendi : TsEvent.endEv ∈ f.enable (TsEvent.tag i :: w.map TsEvent.sym) := by
      rwa [← f.feasible _ _ hproj]
    have hiend : (TsEvent.tag i :: w.map TsEvent.sym) ++ [TsEvent.endEv] ∈
        closedLoopLang (tsPlantL Ds.length) f.toSupervisor :=
      closedLoopLang.snoc hipre hendi (Or.inr (Or.inr ⟨i, w, rfl⟩))
    have hinE := hsub hiend
    rcases hinE with h | ⟨j', w', h⟩ | ⟨j', w', hacc, h⟩
    · simp at h
    · exfalso
      have hlast : TsEvent.endEv ∈ (TsEvent.tag j' :: w'.map TsEvent.sym) := by
        rw [← h]
        simp
      simp at hlast
    · simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨hji, hrest⟩
      have hji' : i = j' := TsEvent.tag.inj hji
      subst hji'
      have hwmap : w.map TsEvent.sym = w'.map TsEvent.sym := List.append_inj_left' hrest rfl
      have hweq : w = w' := List.map_injective_iff.mpr (fun _ _ h => TsEvent.sym.inj h) hwmap
      subst hweq
      exact hacc
  · rintro ⟨w, hw⟩
    -- Build the partial-observation supervisor enabling exactly the unique prefix chain of
    -- `w.map sym ++ [endEv]` on every branch `i`.
    let f : PartialObsSupervisor (TsEvent Γ Ds.length) (tsUnctrl Γ Ds.length)
        (tsObs Γ Ds.length) :=
      { enable := fun s =>
          tsUnctrl Γ Ds.length ∪
            { e | ∃ u : List Γ, proj (tsObs Γ Ds.length) s = u.map TsEvent.sym ∧
              ((∃ c : Γ, e = TsEvent.sym c ∧ (u ++ [c]) <+: w) ∨
               (e = TsEvent.endEv ∧ u = w)) }
        admissible := fun _ _ h => Or.inl h
        feasible := fun _ _ hproj => by simp [hproj] }
    have hcl_char : ∀ s, s ∈ closedLoopLang (tsPlantL Ds.length) f.toSupervisor →
        s = [] ∨
        (∃ (i : Fin Ds.length) (u : List Γ), u <+: w ∧ s = TsEvent.tag i :: u.map TsEvent.sym) ∨
        (∃ i : Fin Ds.length, s = TsEvent.tag i :: w.map TsEvent.sym ++ [TsEvent.endEv]) := by
      intro s hs
      induction hs with
      | nil _ => exact Or.inl rfl
      | snoc _ hσ hsL ih =>
        rename_i s' σ _
        rcases ih with rfl | ⟨i, u, huw, rfl⟩ | ⟨i, rfl⟩
        · rcases hσ with ⟨j, rfl⟩ | ⟨u, huproj, ⟨c, rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact Or.inr (Or.inl ⟨j, [], List.nil_prefix, rfl⟩)
          · rcases hsL with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
          · rcases hsL with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
        · rcases hσ with ⟨j, rfl⟩ | ⟨u', huproj, ⟨c, rfl, huc⟩ | ⟨rfl, huwEq⟩⟩
          · rcases hsL with h | ⟨j', w', h⟩ | ⟨j', w', h⟩
            · simp at h
            · exfalso
              have hmem : TsEvent.tag j ∈ w'.map TsEvent.sym := by
                simp only [List.cons_append, List.cons.injEq] at h
                rw [← h.2]
                simp
              simp at hmem
            · exfalso
              have hmem : TsEvent.tag j ∈ w'.map TsEvent.sym ++ [TsEvent.endEv] := by
                simp only [List.cons_append, List.cons.injEq] at h
                rw [← h.2]
                simp
              simp at hmem
          · rw [proj_tsObs_tag_sym] at huproj
            have hu'eq : u = u' :=
              List.map_injective_iff.mpr (fun _ _ h => TsEvent.sym.inj h) huproj
            subst hu'eq
            exact Or.inr (Or.inl ⟨i, u ++ [c], huc, by simp [List.map_append]⟩)
          · rw [proj_tsObs_tag_sym] at huproj
            have hueq : u = u' :=
              List.map_injective_iff.mpr (fun _ _ h => TsEvent.sym.inj h) huproj
            rw [hueq, huwEq]
            exact Or.inr (Or.inr ⟨i, rfl⟩)
        · exfalso
          rcases hsL with h | ⟨j', w', h⟩ | ⟨j', w', h⟩
          · simp at h
          · have hmem : (TsEvent.endEv : TsEvent Γ Ds.length) ∈
                w'.map (TsEvent.sym (k := Ds.length)) := by
              simp only [List.cons_append, List.cons.injEq] at h
              rw [← h.2]
              simp
            simp at hmem
          · have hlen := congrArg List.length h
            simp only [List.length_append, List.length_cons, List.length_map, List.length_nil] at hlen
            have hprefix : w.map TsEvent.sym ++ [TsEvent.endEv] ++ [σ] =
                w'.map TsEvent.sym ++ [TsEvent.endEv] := by
              simp only [List.cons_append, List.cons.injEq] at h
              simpa [List.append_assoc] using h.2
            have hmem : (TsEvent.endEv : TsEvent Γ Ds.length) ∈
                w'.map (TsEvent.sym (k := Ds.length)) := by
              have hdrop := List.append_inj_left' hprefix rfl
              rw [← hdrop]
              simp
            simp at hmem
    have hbranch_in : ∀ (i : Fin Ds.length) (u : List Γ), u <+: w →
        TsEvent.tag i :: u.map TsEvent.sym ∈ closedLoopLang (tsPlantL Ds.length) f.toSupervisor := by
      intro i u huw
      induction u using List.reverseRecOn with
      | nil =>
        exact closedLoopLang.snoc (closedLoopLang.nil (Or.inl rfl))
          (f.admissible [] ⟨i, rfl⟩) (Or.inr (Or.inl ⟨i, [], rfl⟩))
      | append_singleton u c ih =>
        have hprev := ih (List.IsPrefix.trans ⟨[c], rfl⟩ huw)
        have hstep : TsEvent.sym c ∈ f.enable (TsEvent.tag i :: u.map TsEvent.sym) :=
          Or.inr ⟨u, proj_tsObs_tag_sym i u, Or.inl ⟨c, rfl, huw⟩⟩
        have hL : (TsEvent.tag i :: u.map TsEvent.sym) ++ [TsEvent.sym c] ∈
            tsPlantL (Γ := Γ) Ds.length :=
          Or.inr (Or.inl ⟨i, u ++ [c], by simp [List.map_append]⟩)
        simpa [List.map_append] using closedLoopLang.snoc hprev hstep hL
    have hbranch_end : ∀ i : Fin Ds.length,
        TsEvent.tag i :: w.map TsEvent.sym ++ [TsEvent.endEv] ∈
          closedLoopLang (tsPlantL Ds.length) f.toSupervisor := by
      intro i
      have hpre := hbranch_in i w List.prefix_rfl
      have hstep : TsEvent.endEv ∈ f.enable (TsEvent.tag i :: w.map TsEvent.sym) :=
        Or.inr ⟨w, proj_tsObs_tag_sym i w, Or.inr ⟨rfl, rfl⟩⟩
      exact closedLoopLang.snoc hpre hstep (Or.inr (Or.inr ⟨i, w, rfl⟩))
    refine ⟨f, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · rintro s ⟨v, hvCL, _⟩
        exact isPrefixClosed_closedLoopLang f.toSupervisor _ hvCL s ⟨v, rfl⟩
      · intro s hs
        rcases hcl_char s hs with rfl | ⟨i, u, huw, rfl⟩ | ⟨i, rfl⟩
        · let i₀ : Fin Ds.length := ⟨0, hne⟩
          exact ⟨TsEvent.tag i₀ :: w.map TsEvent.sym ++ [TsEvent.endEv],
            hbranch_end i₀, ⟨i₀, w, rfl⟩⟩
        · rcases huw with ⟨r, hr⟩
          refine ⟨r.map TsEvent.sym ++ [TsEvent.endEv], ?_, ⟨i, w, ?_⟩⟩
          · have heq : (TsEvent.tag i :: u.map TsEvent.sym) ++
                (r.map TsEvent.sym ++ [TsEvent.endEv]) =
                TsEvent.tag i :: w.map TsEvent.sym ++ [TsEvent.endEv] := by
              rw [← hr, List.map_append]
              simp [List.append_assoc]
            rw [heq]
            exact hbranch_end i
          · rw [← hr, List.map_append]
            simp [List.append_assoc]
        · exact ⟨[], by simpa using hbranch_end i, ⟨i, w, by simp⟩⟩
    · intro s hs
      rcases hcl_char s hs with rfl | ⟨i, u, _, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, u, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, w, hw i, rfl⟩)

end Tsitsiklis89Reduction

/-! ## Section 4: Kozen (1977) `SpaceTM → k-DFA Intersection` & End-to-End `PSPACE`-Hardness -/

section Kozen77AndPSpaceHardness

/-- Tape head movement direction of a deterministic space-bounded Turing machine. -/
inductive TMDir : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Deterministic single-tape space-bounded Turing machine with `numStates ≥ 3` states (`0` start,
`1` accept, `2` reject) and `tapeSize ≥ 1` tape alphabet (`0` blank). -/
structure SpaceBoundedTM where
  -- Number of control states (`≥ 3`).
  numStates : ℕ
  -- Guarantee distinct start (`0`), accept (`1`), and reject (`2`) states.
  numStates_ge : 3 ≤ numStates
  -- Size of tape alphabet (`≥ 1`, with `0` blank).
  tapeSize : ℕ
  -- Nonempty tape alphabet.
  tapeSize_pos : 0 < tapeSize
  -- Transition function `(q, a) ↦ (q', a', dir)`.
  trans : Fin numStates → Fin tapeSize → Fin numStates × Fin tapeSize × TMDir

/-- Start state `0` of `SpaceBoundedTM`. -/
def SpaceBoundedTM.startState (M : SpaceBoundedTM) : Fin M.numStates :=
  ⟨0, by have := M.numStates_ge; omega⟩

/-- Accepting state `1` of `SpaceBoundedTM`. -/
def SpaceBoundedTM.acceptState (M : SpaceBoundedTM) : Fin M.numStates :=
  ⟨1, by have := M.numStates_ge; omega⟩

/-- Rejecting state `2` of `SpaceBoundedTM`. -/
def SpaceBoundedTM.rejectState (M : SpaceBoundedTM) : Fin M.numStates :=
  ⟨2, by have := M.numStates_ge; omega⟩

/-- Blank symbol `0` of `SpaceBoundedTM`. -/
def SpaceBoundedTM.blank (M : SpaceBoundedTM) : Fin M.tapeSize :=
  ⟨0, M.tapeSize_pos⟩

/-- Configuration of `M` within tape width `s` (`0 < s`): control state, head position, and tape
contents `Fin s → Fin M.tapeSize`. -/
structure SpaceCfg (M : SpaceBoundedTM) (s : ℕ) where
  -- Current control state.
  state : Fin M.numStates
  -- Current tape head position in `Fin s`.
  head : Fin s
  -- Current tape contents across `s` cells.
  tape : Fin s → Fin M.tapeSize

/-- Initial `s`-cell configuration of `M` on input `x : List (Fin M.tapeSize)`: head at cell `0`,
state `startState`, tape cells filled with `x` padded by blank. -/
def initSpaceCfg (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s) (x : List (Fin M.tapeSize)) :
    SpaceCfg M s where
  state := M.startState
  head := ⟨0, hs⟩
  tape j := x.getD j.val M.blank

/-- Single bounded-space transition step of `M` within `s` cells (accept and reject states are
absorbing; moving past cell `0` or `s - 1` clamps to the boundary). -/
def stepSpaceCfg (M : SpaceBoundedTM) {s : ℕ} (cfg : SpaceCfg M s) : SpaceCfg M s :=
  if cfg.state = M.acceptState ∨ cfg.state = M.rejectState then
    cfg
  else
    let res := M.trans cfg.state (cfg.tape cfg.head)
    let q' := res.1
    let a' := res.2.1
    let dir := res.2.2
    let head' : Fin s :=
      match dir with
      | .left => if h : 0 < cfg.head.val then ⟨cfg.head.val - 1, by omega⟩ else cfg.head
      | .stay => cfg.head
      | .right => if h : cfg.head.val + 1 < s then ⟨cfg.head.val + 1, h⟩ else cfg.head
    { state := q'
      head := head'
      tape := fun j => if j = cfg.head then a' else cfg.tape j }

/-- `M` accepts input `x` within tape space `s` if some finite number of steps from `initSpaceCfg`
reaches `acceptState`. -/
def AcceptsInSpace (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s) (x : List (Fin M.tapeSize)) : Prop :=
  ∃ t : ℕ, ((stepSpaceCfg M)^[t] (initSpaceCfg M s hs x)).state = M.acceptState

/-- Cell symbol encoding a single tape square: `Option (Fin M.numStates) × Fin M.tapeSize`, where
`some q` marks the unique head position with control state `q`, and `none` marks a non-head cell. -/
abbrev CellSym (M : SpaceBoundedTM) : Type :=
  Option (Fin M.numStates) × Fin M.tapeSize

/-- Configuration-trace symbol: `some c` is a tape cell symbol and `none` is the configuration
delimiter `#`. -/
abbrev TraceSym (M : SpaceBoundedTM) : Type :=
  Option (CellSym M)

/-- Encode configuration `cfg` as a length-`s` list of `CellSym M`. -/
def encodeSpaceCfg {M : SpaceBoundedTM} {s : ℕ} (cfg : SpaceCfg M s) : List (CellSym M) :=
  (List.finRange s).map fun j => (if j = cfg.head then some cfg.state else none, cfg.tape j)

/-- Encode a single configuration block followed by delimiter `#` (`none`). -/
def encodeSpaceBlock {M : SpaceBoundedTM} {s : ℕ} (cfg : SpaceCfg M s) : List (TraceSym M) :=
  (encodeSpaceCfg cfg).map some ++ [none]

/-- Encode a computation history of length `T` (`c₀ # c₁ # ... # c_T #`). -/
def encodeHistory (M : SpaceBoundedTM) {s : ℕ} (c₀ : SpaceCfg M s) : ℕ → List (TraceSym M)
  | 0 => encodeSpaceBlock c₀
  | t + 1 => encodeHistory M c₀ t ++ encodeSpaceBlock ((stepSpaceCfg M)^[t + 1] c₀)

/-- Helper computing the head state arriving at a non-head cell from its left neighbor. -/
def fromLeftCell (M : SpaceBoundedTM) (left : Option (CellSym M)) : Option (Fin M.numStates) :=
  match left with
  | some (some qL, aL) =>
    if qL = M.acceptState ∨ qL = M.rejectState then none
    else if (M.trans qL aL).2.2 = TMDir.right then some (M.trans qL aL).1 else none
  | _ => none

/-- Helper computing the head state arriving at a non-head cell from its right neighbor. -/
def fromRightCell (M : SpaceBoundedTM) (right : Option (CellSym M)) : Option (Fin M.numStates) :=
  match right with
  | some (some qR, aR) =>
    if qR = M.acceptState ∨ qR = M.rejectState then none
    else if (M.trans qR aR).2.2 = TMDir.left then some (M.trans qR aR).1 else none
  | _ => none

/-- Local cell transition rule at position `j : Fin s` computed solely from the 3-cell neighborhood
`(left, mid, right)` in the previous configuration (`left = none` when `j = 0`, `right = none`
when `j + 1 = s`). -/
def localNextCell (M : SpaceBoundedTM) (s : ℕ) (j : Fin s)
    (left : Option (CellSym M)) (mid : CellSym M) (right : Option (CellSym M)) : CellSym M :=
  match mid.1 with
  | some q =>
    if q = M.acceptState ∨ q = M.rejectState then
      (some q, mid.2)
    else
      let res := M.trans q mid.2
      let staysHere : Bool :=
        match res.2.2 with
        | .stay => true
        | .left => decide (j.val = 0)
        | .right => decide (j.val + 1 = s)
      (if staysHere then some res.1 else none, res.2.1)
  | none =>
    let arrived : Option (Fin M.numStates) :=
      match fromLeftCell M left with
      | some q => some q
      | none => fromRightCell M right
    (arrived, mid.2)

/-- Exact correctness of `localNextCell`: on any valid configuration `cfg`, `localNextCell` at
position `j` produces the exact cell symbol of `stepSpaceCfg M cfg` at position `j`. -/
theorem localNextCell_eq_stepSpaceCfg (M : SpaceBoundedTM) {s : ℕ} (cfg : SpaceCfg M s)
    (j : Fin s) :
    let cellAt : Fin s → CellSym M := fun k =>
      (if k = cfg.head then some cfg.state else none, cfg.tape k)
    let left : Option (CellSym M) :=
      if h : 0 < j.val then some (cellAt ⟨j.val - 1, by omega⟩) else none
    let right : Option (CellSym M) :=
      if h : j.val + 1 < s then some (cellAt ⟨j.val + 1, h⟩) else none
    localNextCell M s j left (cellAt j) right =
      (if j = (stepSpaceCfg M cfg).head then some (stepSpaceCfg M cfg).state else none,
        (stepSpaceCfg M cfg).tape j) := by
  dsimp only
  by_cases hj : j = cfg.head
  · subst hj
    simp only [↓reduceIte, localNextCell, stepSpaceCfg]
    by_cases hhalt : cfg.state = M.acceptState ∨ cfg.state = M.rejectState
    · simp [hhalt]
    · simp only [hhalt, ↓reduceIte]
      cases hdir : (M.trans cfg.state (cfg.tape cfg.head)).2.2 with
      | left =>
        by_cases h0 : 0 < cfg.head.val
        · have hne : cfg.head ≠ ⟨cfg.head.val - 1, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have h0' : cfg.head.val ≠ 0 := by omega
          simp [h0, hne, h0']
        · have h0' : cfg.head.val = 0 := by omega
          simp [h0']
      | stay =>
        simp
      | right =>
        by_cases hs : cfg.head.val + 1 < s
        · have hne : cfg.head ≠ ⟨cfg.head.val + 1, hs⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hs' : cfg.head.val + 1 ≠ s := by omega
          simp [hs, hne, hs']
        · have hs' : cfg.head.val + 1 = s := by omega
          simp [hs']
  · simp only [hj, ↓reduceIte, localNextCell, stepSpaceCfg]
    let left : Option (CellSym M) :=
      if h : 0 < j.val then
        some (if (⟨j.val - 1, by omega⟩ : Fin s) = cfg.head then some cfg.state else none,
          cfg.tape ⟨j.val - 1, by omega⟩)
      else none
    let right : Option (CellSym M) :=
      if h : j.val + 1 < s then
        some (if (⟨j.val + 1, h⟩ : Fin s) = cfg.head then some cfg.state else none,
          cfg.tape ⟨j.val + 1, h⟩)
      else none
    have hL_none : (∀ h : 0 < j.val,
        (⟨j.val - 1, by omega⟩ : Fin s) = cfg.head →
        cfg.state = M.acceptState ∨ cfg.state = M.rejectState ∨
        (M.trans cfg.state (cfg.tape cfg.head)).2.2 ≠ TMDir.right) →
        fromLeftCell M left = none := by
      intro hnotL
      dsimp only [left, fromLeftCell]
      by_cases h0 : 0 < j.val
      · simp only [h0, ↓reduceDIte]
        by_cases heq : (⟨j.val - 1, by omega⟩ : Fin s) = cfg.head
        · simp only [heq, ↓reduceIte]
          rcases hnotL h0 heq with ha | hr | hdir
          · simp [ha]
          · simp [hr]
          · by_cases hh : cfg.state = M.acceptState ∨ cfg.state = M.rejectState
            · simp [hh]
            · simp [hh, hdir]
        · simp [heq]
      · simp [h0]
    have hR_none : (∀ h : j.val + 1 < s,
        (⟨j.val + 1, h⟩ : Fin s) = cfg.head →
        cfg.state = M.acceptState ∨ cfg.state = M.rejectState ∨
        (M.trans cfg.state (cfg.tape cfg.head)).2.2 ≠ TMDir.left) →
        fromRightCell M right = none := by
      intro hnotR
      dsimp only [right, fromRightCell]
      by_cases hsj : j.val + 1 < s
      · simp only [hsj, ↓reduceDIte]
        by_cases heq : (⟨j.val + 1, hsj⟩ : Fin s) = cfg.head
        · simp only [heq, ↓reduceIte]
          rcases hnotR hsj heq with ha | hr | hdir
          · simp [ha]
          · simp [hr]
          · by_cases hh : cfg.state = M.acceptState ∨ cfg.state = M.rejectState
            · simp [hh]
            · simp [hh, hdir]
        · simp [heq]
      · simp [hsj]
    change (match fromLeftCell M left with | some q => some q | none => fromRightCell M right,
      cfg.tape j) = _
    by_cases hhalt : cfg.state = M.acceptState ∨ cfg.state = M.rejectState
    · have hL := hL_none fun _ _ => hhalt.imp id Or.inl
      have hR := hR_none fun _ _ => hhalt.imp id Or.inl
      simp only [hhalt, ↓reduceIte, hj, hL, hR]
    · simp only [hhalt, ↓reduceIte, hj]
      cases hdir : (M.trans cfg.state (cfg.tape cfg.head)).2.2 with
      | left =>
        have hL := hL_none fun _ _ => Or.inr (Or.inr (by simp [hdir]))
        by_cases hRcond : ∃ h : j.val + 1 < s, (⟨j.val + 1, h⟩ : Fin s) = cfg.head
        · rcases hRcond with ⟨hsj, heq⟩
          have hpos : 0 < cfg.head.val := by
            have hv := congrArg Fin.val heq; dsimp at hv; omega
          have hjhead : j = ⟨cfg.head.val - 1, by omega⟩ := by
            apply Fin.ext; have hv := congrArg Fin.val heq; dsimp at hv; dsimp; omega
          have hR_val : fromRightCell M right = some (M.trans cfg.state (cfg.tape cfg.head)).1 := by
            dsimp only [right, fromRightCell]
            simp only [hsj, ↓reduceDIte, heq, ↓reduceIte, hhalt, hdir]
          rw [hL, hR_val]
          simp [hpos, hjhead]
        · push Not at hRcond
          have hR := hR_none fun hsj heq => False.elim (hRcond hsj heq)
          have hnotEq : j ≠ (if h : 0 < cfg.head.val then ⟨cfg.head.val - 1, by omega⟩ else cfg.head) := by
            by_cases hpos : 0 < cfg.head.val
            · simp only [hpos, ↓reduceDIte]
              intro heq
              have hval := congrArg Fin.val heq
              dsimp at hval
              have hheadLt : cfg.head.val < s := cfg.head.isLt
              have hsj : j.val + 1 < s := by omega
              exact hRcond hsj (Fin.ext (by dsimp; omega))
            · simp only [hpos, ↓reduceDIte]
              exact hj
          rw [hL, hR]
          simp [hnotEq]
      | stay =>
        have hL := hL_none fun _ _ => Or.inr (Or.inr (by simp [hdir]))
        have hR := hR_none fun _ _ => Or.inr (Or.inr (by simp [hdir]))
        rw [hL, hR]
        simp [hj]
      | right =>
        have hR := hR_none fun _ _ => Or.inr (Or.inr (by simp [hdir]))
        by_cases hLcond : ∃ h : 0 < j.val, (⟨j.val - 1, by omega⟩ : Fin s) = cfg.head
        · rcases hLcond with ⟨h0j, heq⟩
          have hshead : cfg.head.val + 1 < s := by
            have hv := congrArg Fin.val heq; dsimp at hv; have := j.isLt; omega
          have hjhead : j = ⟨cfg.head.val + 1, hshead⟩ := by
            apply Fin.ext; have hv := congrArg Fin.val heq; dsimp at hv; dsimp; omega
          have hL_val : fromLeftCell M left = some (M.trans cfg.state (cfg.tape cfg.head)).1 := by
            dsimp only [left, fromLeftCell]
            simp only [h0j, ↓reduceDIte, heq, ↓reduceIte, hhalt, hdir]
          rw [hL_val]
          simp [hshead, hjhead]
        · push Not at hLcond
          have hL := hL_none fun h0j heq => False.elim (hLcond h0j heq)
          have hnotEq : j ≠ (if h : cfg.head.val + 1 < s then ⟨cfg.head.val + 1, h⟩ else cfg.head) := by
            by_cases hshead : cfg.head.val + 1 < s
            · simp only [hshead, ↓reduceDIte]
              intro heq
              have hval := congrArg Fin.val heq
              dsimp at hval
              have h0j : 0 < j.val := by omega
              exact hLcond h0j (Fin.ext (by dsimp; omega))
            · simp only [hshead, ↓reduceDIte]
              exact hj
          rw [hL, hR]
          simp [hnotEq]

/-- Helper converting a `Fintype` DFA specification into a concrete `FinDFA` via `Fintype.equivFin`. -/
noncomputable def finDFAOfFintype {Γ Q : Type*} [Fintype Q] [Nonempty Q]
    (start : Q) (step : Q → Γ → Q) (accept : Q → Bool) : FinDFA Γ :=
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  { numStates := Fintype.card Q
    numStates_pos := Fintype.card_pos
    start := e start
    step := fun q a => e (step (e.symm q) a)
    accept := fun q => accept (e.symm q) }

private theorem finDFAOfFintype_evalFrom {Γ Q : Type*} [Fintype Q] [Nonempty Q]
    (start : Q) (step : Q → Γ → Q) (accept : Q → Bool) (q : Q) (w : List Γ) :
    (finDFAOfFintype start step accept).evalFrom ((Fintype.equivFin Q) q) w =
      (Fintype.equivFin Q) (w.foldl step q) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [FinDFA.evalFrom, finDFAOfFintype, Equiv.symm_apply_apply, List.foldl_cons]
    exact ih (step q a)

/-- Acceptance of `finDFAOfFintype` coincides with `accept (w.foldl step start)`. -/
theorem finDFAOfFintype_accepts {Γ Q : Type*} [Fintype Q] [Nonempty Q]
    (start : Q) (step : Q → Γ → Q) (accept : Q → Bool) (w : List Γ) :
    (finDFAOfFintype start step accept).accepts w = accept (w.foldl step start) := by
  unfold FinDFA.accepts
  change accept ((Fintype.equivFin Q).symm
    ((finDFAOfFintype start step accept).evalFrom ((Fintype.equivFin Q) start) w)) = _
  rw [finDFAOfFintype_evalFrom, Equiv.symm_apply_apply]

/-- State type of the format/init/accept DFA in Kozen (1977)'s reduction:
- `initPos p`: matching position `p : Fin (s + 1)` of the initial configuration block `c₀ #`,
  with `p = s` expecting `#`
- `blockPos p sawHead sawAcc`: reading a subsequent configuration block at position `p : Fin (s + 1)`,
  recording whether the current block has seen `acceptState` (and `sawHead` tracks whether we are at
  the end of a valid block whose `accept` flag was set)
- `dead`: sink state. -/
inductive FormatState (s : ℕ) : Type
  | initPos (p : Fin (s + 1)) (sawAcc : Bool)
  | blockPos (p : Fin (s + 1)) (sawAcc : Bool) (lastAccepted : Bool)
  | dead
  deriving DecidableEq

/-- Fintype instance for `FormatState s`. -/
instance instFintypeFormatState (s : ℕ) : Fintype (FormatState s) :=
  let e : FormatState s ≃
      (Fin (s + 1) × Bool) ⊕ (Fin (s + 1) × Bool × Bool) ⊕ Unit :=
    { toFun
        | .initPos p b => Sum.inl (p, b)
        | .blockPos p b l => Sum.inr (Sum.inl (p, b, l))
        | .dead => Sum.inr (Sum.inr ())
      invFun
        | Sum.inl (p, b) => .initPos p b
        | Sum.inr (Sum.inl (p, b, l)) => .blockPos p b l
        | Sum.inr (Sum.inr ()) => .dead
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Nonempty instance for `FormatState s`. -/
instance instNonemptyFormatState (s : ℕ) : Nonempty (FormatState s) := ⟨.dead⟩

/-- Exact state count of `FormatState s`: `6 * (s + 1) + 1`. -/
theorem card_formatState (s : ℕ) : Fintype.card (FormatState s) = 6 * (s + 1) + 1 := by
  let e : FormatState s ≃
      (Fin (s + 1) × Bool) ⊕ (Fin (s + 1) × Bool × Bool) ⊕ Unit :=
    { toFun
        | .initPos p b => Sum.inl (p, b)
        | .blockPos p b l => Sum.inr (Sum.inl (p, b, l))
        | .dead => Sum.inr (Sum.inr ())
      invFun
        | Sum.inl (p, b) => .initPos p b
        | Sum.inr (Sum.inl (p, b, l)) => .blockPos p b l
        | Sum.inr (Sum.inr ()) => .dead
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  omega

/-- Transition function of `dfaFormatInitAccept`: verifies block framing (`s` cell symbols then `#`),
exact match of the first block with `initSpaceCfg M s hs x`, and presence of `acceptState` in the
final completed block. -/
def formatStep (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s) (x : List (Fin M.tapeSize)) :
    FormatState s → TraceSym M → FormatState s
  | .initPos p sawAcc, sym =>
    if hp : p.val < s then
      let c0 := initSpaceCfg M s hs x
      let expected : CellSym M :=
        (if (⟨p.val, hp⟩ : Fin s) = c0.head then some c0.state else none, c0.tape ⟨p.val, hp⟩)
      match sym with
      | some c =>
        if c = expected then
          .initPos ⟨p.val + 1, by omega⟩ (sawAcc || decide (c.1 = some M.acceptState))
        else .dead
      | none => .dead
    else
      match sym with
      | none => .blockPos ⟨0, by omega⟩ false sawAcc
      | some _ => .dead
  | .blockPos p sawAcc _, sym =>
    if hp : p.val < s then
      match sym with
      | some c =>
        .blockPos ⟨p.val + 1, by omega⟩ (sawAcc || decide (c.1 = some M.acceptState)) false
      | none => .dead
    else
      match sym with
      | none => .blockPos ⟨0, by omega⟩ false sawAcc
      | some _ => .dead
  | .dead, _ => .dead

/-- Acceptance predicate of `dfaFormatInitAccept`: at block boundary `p = 0` immediately after a
completed block that contained `acceptState`. -/
def formatAccept (s : ℕ) : FormatState s → Bool
  | .blockPos p _ lastAcc => decide (p.val = 0) && lastAcc
  | _ => false

/-- Concrete `FinDFA` checking block framing, initial configuration, and final acceptance. -/
noncomputable def dfaFormatInitAccept (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) : FinDFA (TraceSym M) :=
  finDFAOfFintype (.initPos ⟨0, by omega⟩ false) (formatStep M s hs x) (formatAccept s)

/-- State type of the `j`-th local-window consistency DFA in Kozen (1977)'s reduction:
records the position `p : Fin (s + 1)` in the current block, the expected cell at position `j`
(if `hasPrev = true`), and the partial window `(left, mid, right)` being accumulated for the NEXT
block. -/
inductive CellCheckState (M : SpaceBoundedTM) (s : ℕ) : Type
  | alive (p : Fin (s + 1)) (expected : Option (CellSym M))
      (wLeft : Option (CellSym M)) (wMid : Option (CellSym M)) (wRight : Option (CellSym M))
  | dead
  deriving DecidableEq

/-- Fintype instance for `CellCheckState M s`. -/
instance instFintypeCellCheckState (M : SpaceBoundedTM) (s : ℕ) :
    Fintype (CellCheckState M s) :=
  let T := Fin (s + 1) × Option (CellSym M) × Option (CellSym M) ×
    Option (CellSym M) × Option (CellSym M)
  let e : CellCheckState M s ≃ T ⊕ Unit :=
    { toFun
        | .alive p exp l m r => Sum.inl (p, exp, l, m, r)
        | .dead => Sum.inr ()
      invFun
        | Sum.inl (p, exp, l, m, r) => .alive p exp l m r
        | Sum.inr () => .dead
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _, _, _, _⟩ | ⟨⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Nonempty instance for `CellCheckState M s`. -/
instance instNonemptyCellCheckState (M : SpaceBoundedTM) (s : ℕ) :
    Nonempty (CellCheckState M s) := ⟨.dead⟩

/-- Exact state count of `CellCheckState M s`: polynomial (linear in `s`) for fixed `M`. -/
theorem card_cellCheckState (M : SpaceBoundedTM) (s : ℕ) :
    Fintype.card (CellCheckState M s) =
      (s + 1) * (Fintype.card (Option (CellSym M))) ^ 4 + 1 := by
  let T := Fin (s + 1) × Option (CellSym M) × Option (CellSym M) ×
    Option (CellSym M) × Option (CellSym M)
  let e : CellCheckState M s ≃ T ⊕ Unit :=
    { toFun
        | .alive p exp l m r => Sum.inl (p, exp, l, m, r)
        | .dead => Sum.inr ()
      invFun
        | Sum.inl (p, exp, l, m, r) => .alive p exp l m r
        | Sum.inr () => .dead
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _, _, _, _⟩ | ⟨⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [T, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

/-- Transition function of `dfaCellCheck M s j`: verifies position `j` in each block matches
`localNextCell` applied to the `(j-1, j, j+1)` window of the previous block. -/
def cellCheckStep (M : SpaceBoundedTM) (s : ℕ) (j : Fin s) :
    CellCheckState M s → TraceSym M → CellCheckState M s
  | .alive p exp wL wM wR, sym =>
    if hp : p.val < s then
      match sym with
      | none => .dead
      | some c =>
        let ok : Bool :=
          if p.val = j.val then
            match exp with
            | none => true
            | some e => decide (c = e)
          else true
        if !ok then .dead
        else
          let wL' := if p.val + 1 = j.val then some c else wL
          let wM' := if p.val = j.val then some c else wM
          let wR' := if p.val = j.val + 1 then some c else wR
          .alive ⟨p.val + 1, by omega⟩ exp wL' wM' wR'
    else
      match sym with
      | some _ => .dead
      | none =>
        match wM with
        | none => .dead
        | some m =>
          let nextExp := localNextCell M s j wL m wR
          .alive ⟨0, by omega⟩ (some nextExp) none none none
  | .dead, _ => .dead

/-- Acceptance predicate of `dfaCellCheck`: accepts at any block boundary `p = 0` that has not
entered `dead`. -/
def cellCheckAccept (M : SpaceBoundedTM) (s : ℕ) : CellCheckState M s → Bool
  | .alive p _ _ _ _ => decide (p.val = 0)
  | .dead => false

/-- Concrete `FinDFA` checking local transition consistency at cell `j : Fin s`. -/
noncomputable def dfaCellCheck (M : SpaceBoundedTM) (s : ℕ) (j : Fin s) :
    FinDFA (TraceSym M) :=
  finDFAOfFintype (.alive ⟨0, by omega⟩ none none none none) (cellCheckStep M s j)
    (cellCheckAccept M s)

/-- The `(s + 1)`-element DFA list of Kozen (1977)'s reduction for machine `M`, space bound `s`,
and input `x`. -/
noncomputable def kozenDFAs (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) : List (FinDFA (TraceSym M)) :=
  dfaFormatInitAccept M s hs x :: (List.finRange s).map (dfaCellCheck M s)

/-- `kozenDFAs` has exact length `s + 1`. -/
theorem kozenDFAs_length (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s) (x : List (Fin M.tapeSize)) :
    (kozenDFAs M s hs x).length = s + 1 := by
  simp [kozenDFAs]

/-- Polynomial state-count bound for Tsitsiklis (1989)'s specification automaton compiled from
`kozenDFAs M s hs x`: exact closed form quadratic in `s` (`O(s²)` for fixed `M`). -/
theorem kozenDFAs_total_states (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) :
    Fintype.card (TsSpecState (kozenDFAs M s hs x)) =
      2 + (6 * (s + 1) + 1) +
        s * ((s + 1) * (Fintype.card (Option (CellSym M))) ^ 4 + 1) := by
  rw [tsitsiklis89_spec_automaton_state_count]
  have hsum : (∑ i : Fin (kozenDFAs M s hs x).length, ((kozenDFAs M s hs x).get i).numStates) =
      ((kozenDFAs M s hs x).map FinDFA.numStates).sum := by
    have hgen : ∀ (l : List (FinDFA (TraceSym M))),
        (∑ i : Fin l.length, (l.get i).numStates) = (l.map FinDFA.numStates).sum := by
      intro l
      induction l with
      | nil => simp
      | cons d tl ih =>
        rw [List.map_cons, List.sum_cons, ← ih]
        simp [Fin.sum_univ_succ]
    exact hgen (kozenDFAs M s hs x)
  rw [hsum]
  have hmap : ∀ (l : List (Fin s)) (c : ℕ), (l.map (fun _ => c)).sum = l.length * c := by
    intro l c
    induction l with
    | nil => simp
    | cons _ tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring
  simp only [kozenDFAs, List.map_cons, List.sum_cons, List.map_map, dfaFormatInitAccept,
    dfaCellCheck, finDFAOfFintype, Function.comp_def, card_formatState, card_cellCheckState]
  rw [hmap (List.finRange s) ((s + 1) * (Fintype.card (Option (CellSym M))) ^ 4 + 1)]
  simp only [List.length_finRange]
  omega

private theorem formatStep_dead_foldl (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) (w : List (TraceSym M)) :
    w.foldl (formatStep M s hs x) .dead = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem cellCheckStep_dead_foldl (M : SpaceBoundedTM) (s : ℕ) (j : Fin s)
    (w : List (TraceSym M)) :
    w.foldl (cellCheckStep M s j) .dead = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem foldl_formatStep_init_aux (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) :
    let c0 := initSpaceCfg M s hs x
    ∀ (k : ℕ) (hk : k ≤ s),
      let pref := ((List.finRange s).take k).map fun j =>
        some (if j = c0.head then some c0.state else none, c0.tape j)
      pref.foldl (formatStep M s hs x) (.initPos ⟨0, by omega⟩ false) =
        .initPos ⟨k, by omega⟩
          (decide (k > 0 ∧ c0.state = M.acceptState)) := by
  intro c0 k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < s := by omega
    have htake : (List.finRange s).take (k + 1) = (List.finRange s).take k ++ [⟨k, hk'⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk'])]
      simp
    simp only [htake, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [ih (by omega)]
    simp only [formatStep, hk', ↓reduceDIte]
    have hhead0 : c0.head = ⟨0, hs⟩ := rfl
    have hstate0 : c0.state = M.startState := rfl
    have hne : M.startState ≠ M.acceptState := by
      intro h; have hv := congrArg Fin.val h
      simp [SpaceBoundedTM.startState, SpaceBoundedTM.acceptState] at hv
    by_cases hk0 : k = 0
    · subst hk0
      simp [c0, hhead0, hstate0, hne]
    · have hneq : (⟨k, hk'⟩ : Fin s) ≠ c0.head := by
        intro h; have hv := congrArg Fin.val h; simp [c0, hhead0] at hv; omega
      simp [c0, hneq, hstate0, hne]

private theorem foldl_formatStep_initBlock (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) :
    (encodeSpaceBlock (initSpaceCfg M s hs x)).foldl (formatStep M s hs x)
      (.initPos ⟨0, by omega⟩ false) =
      .blockPos ⟨0, by omega⟩ false false := by
  have h1 := foldl_formatStep_init_aux M s hs x s (le_refl s)
  have htake : (List.finRange s).take s = List.finRange s := by
    rw [List.take_of_length_le (by simp)]
  simp only [htake] at h1
  unfold encodeSpaceBlock encodeSpaceCfg
  rw [List.foldl_append, List.map_map]
  change ([none] : List (TraceSym M)).foldl (formatStep M s hs x)
    (((List.finRange s).map fun j =>
      some (if j = (initSpaceCfg M s hs x).head then some (initSpaceCfg M s hs x).state else none,
        (initSpaceCfg M s hs x).tape j)).foldl (formatStep M s hs x)
        (.initPos ⟨0, by omega⟩ false)) = _
  rw [h1]
  have hne : M.startState ≠ M.acceptState := by
    intro h; have hv := congrArg Fin.val h
    simp [SpaceBoundedTM.startState, SpaceBoundedTM.acceptState] at hv
  simp [formatStep, initSpaceCfg, hne]

private theorem foldl_formatStep_block_aux (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) (cfg : SpaceCfg M s) (lastAcc : Bool) :
    ∀ (k : ℕ) (hk : k ≤ s),
      let pref := ((List.finRange s).take k).map fun j =>
        some (if j = cfg.head then some cfg.state else none, cfg.tape j)
      pref.foldl (formatStep M s hs x) (.blockPos ⟨0, by omega⟩ false lastAcc) =
        .blockPos ⟨k, by omega⟩ (decide (cfg.head.val < k ∧ cfg.state = M.acceptState))
          (if k = 0 then lastAcc else false) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < s := by omega
    have htake : (List.finRange s).take (k + 1) = (List.finRange s).take k ++ [⟨k, hk'⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk'])]
      simp
    simp only [htake, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [ih (by omega)]
    simp only [formatStep, hk', ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte]
    congr 1
    by_cases hhead : (⟨k, hk'⟩ : Fin s) = cfg.head
    · have hv : cfg.head.val = k := by simpa using (congrArg Fin.val hhead).symm
      by_cases hacc : cfg.state = M.acceptState
      · simp [hhead, hacc, hv]
      · simp [hhead, hacc, hv]
    · have hv : cfg.head.val ≠ k := by
        intro h; exact hhead (Fin.ext h.symm)
      have hiff : cfg.head.val < k + 1 ↔ cfg.head.val < k := by omega
      simp [hhead, hiff]

private theorem foldl_formatStep_block (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) (cfg : SpaceCfg M s) (lastAcc : Bool) :
    (encodeSpaceBlock cfg).foldl (formatStep M s hs x)
      (.blockPos ⟨0, by omega⟩ false lastAcc) =
      .blockPos ⟨0, by omega⟩ false (decide (cfg.state = M.acceptState)) := by
  have h1 := foldl_formatStep_block_aux M s hs x cfg lastAcc s (le_refl s)
  have htake : (List.finRange s).take s = List.finRange s := by
    rw [List.take_of_length_le (by simp)]
  simp only [htake] at h1
  unfold encodeSpaceBlock encodeSpaceCfg
  rw [List.foldl_append, List.map_map]
  change ([none] : List (TraceSym M)).foldl (formatStep M s hs x)
    (((List.finRange s).map fun j =>
      some (if j = cfg.head then some cfg.state else none, cfg.tape j)).foldl
        (formatStep M s hs x) (.blockPos ⟨0, by omega⟩ false lastAcc)) = _
  rw [h1]
  have hlt : cfg.head.val < s := cfg.head.isLt
  simp [formatStep, hlt]

private theorem foldl_cellCheck_block_aux (M : SpaceBoundedTM) (s : ℕ) (j : Fin s)
    (cfg : SpaceCfg M s) (exp : Option (CellSym M))
    (hexp : ∀ e, exp = some e →
      e = (if j = cfg.head then some cfg.state else none, cfg.tape j)) :
    let cellAt : Fin s → CellSym M := fun k =>
      (if k = cfg.head then some cfg.state else none, cfg.tape k)
    ∀ (k : ℕ) (hk : k ≤ s),
      let pref := ((List.finRange s).take k).map fun i => some (cellAt i)
      pref.foldl (cellCheckStep M s j) (.alive ⟨0, by omega⟩ exp none none none) =
        .alive ⟨k, by omega⟩ exp
          (if h : 0 < j.val ∧ j.val - 1 < k then some (cellAt ⟨j.val - 1, by omega⟩) else none)
          (if j.val < k then some (cellAt j) else none)
          (if h : j.val + 1 < k then some (cellAt ⟨j.val + 1, by omega⟩) else none) := by
  intro cellAt k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < s := by omega
    have htake : (List.finRange s).take (k + 1) = (List.finRange s).take k ++ [⟨k, hk'⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk'])]
      simp
    simp only [htake, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [ih (by omega)]
    have hok : (!if k = j.val then
        match exp with
        | none => true
        | some e => decide (cellAt ⟨k, hk'⟩ = e)
      else true) = false := by
      by_cases hkj : k = j.val
      · subst hkj
        have hfin : (⟨j.val, hk'⟩ : Fin s) = j := Fin.ext rfl
        cases exp with
        | none => simp
        | some e =>
          have he := hexp e rfl
          simp [hfin, cellAt, he]
      · simp [hkj]
    have hstep_eq :
        cellCheckStep M s j
          (.alive ⟨k, by omega⟩ exp
            (if h : 0 < j.val ∧ j.val - 1 < k then some (cellAt ⟨j.val - 1, by omega⟩) else none)
            (if j.val < k then some (cellAt j) else none)
            (if h : j.val + 1 < k then some (cellAt ⟨j.val + 1, by omega⟩) else none))
          (some (cellAt ⟨k, hk'⟩)) =
        .alive ⟨k + 1, by omega⟩ exp
          (if k + 1 = j.val then some (cellAt ⟨k, hk'⟩)
            else if h : 0 < j.val ∧ j.val - 1 < k then some (cellAt ⟨j.val - 1, by omega⟩) else none)
          (if k = j.val then some (cellAt ⟨k, hk'⟩)
            else if j.val < k then some (cellAt j) else none)
          (if k = j.val + 1 then some (cellAt ⟨k, hk'⟩)
            else if h : j.val + 1 < k then some (cellAt ⟨j.val + 1, by omega⟩) else none) := by
      unfold cellCheckStep
      simp only [hk', ↓reduceDIte]
      by_cases hkj : k = j.val
      · subst hkj
        have hfin : (⟨j.val, hk'⟩ : Fin s) = j := Fin.ext rfl
        cases exp with
        | none => simp
        | some e =>
          have he := hexp e rfl
          simp [hfin, cellAt, he]
      · simp [hkj]
    rw [hstep_eq]
    clear hok hstep_eq
    congr 1
    · by_cases hkj : k + 1 = j.val
      · have h0j : 0 < j.val := by omega
        have hfin : (⟨k, hk'⟩ : Fin s) = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [hkj, h0j, hfin]
      · have hiff : (0 < j.val ∧ j.val - 1 < k + 1) ↔ (0 < j.val ∧ j.val - 1 < k) := by omega
        by_cases h : 0 < j.val ∧ j.val - 1 < k
        · have h' : 0 < j.val ∧ j.val - 1 < k + 1 := hiff.mpr h
          simp [hkj, h, h']
        · have h' : ¬(0 < j.val ∧ j.val - 1 < k + 1) := mt hiff.mp h
          simp [hkj, h, h']
    · by_cases hkj : k = j.val
      · simp [hkj]
      · have hiff : j.val < k + 1 ↔ j.val < k := by omega
        simp [hkj, hiff]
    · by_cases hkj : k = j.val + 1
      · simp [hkj]
      · have hiff : j.val + 1 < k + 1 ↔ j.val + 1 < k := by omega
        by_cases h : j.val + 1 < k
        · have h' : j.val + 1 < k + 1 := hiff.mpr h
          simp [hkj, h, h']
        · have h' : ¬(j.val + 1 < k + 1) := mt hiff.mp h
          simp [hkj, h, h']

private theorem foldl_cellCheck_block (M : SpaceBoundedTM) (s : ℕ) (j : Fin s)
    (cfg : SpaceCfg M s) (exp : Option (CellSym M))
    (hexp : ∀ e, exp = some e →
      e = (if j = cfg.head then some cfg.state else none, cfg.tape j)) :
    (encodeSpaceBlock cfg).foldl (cellCheckStep M s j)
      (.alive ⟨0, by omega⟩ exp none none none) =
      .alive ⟨0, by omega⟩
        (some (if j = (stepSpaceCfg M cfg).head then some (stepSpaceCfg M cfg).state else none,
          (stepSpaceCfg M cfg).tape j))
        none none none := by
  have h1 := foldl_cellCheck_block_aux M s j cfg exp hexp s (le_refl s)
  have htake : (List.finRange s).take s = List.finRange s := by
    rw [List.take_of_length_le (by simp)]
  simp only [htake] at h1
  unfold encodeSpaceBlock encodeSpaceCfg
  rw [List.foldl_append, List.map_map]
  change ([none] : List (TraceSym M)).foldl (cellCheckStep M s j)
    (((List.finRange s).map fun i =>
      some (if i = cfg.head then some cfg.state else none, cfg.tape i)).foldl
        (cellCheckStep M s j) (.alive ⟨0, by omega⟩ exp none none none)) = _
  rw [h1]
  have hjlt : j.val < s := j.isLt
  simp only [List.foldl_cons, List.foldl_nil, cellCheckStep, lt_irrefl, ↓reduceDIte, hjlt, ↓reduceIte]
  have hL : (if h : 0 < j.val ∧ j.val - 1 < s then
      some (if (⟨j.val - 1, by omega⟩ : Fin s) = cfg.head then some cfg.state else none,
        cfg.tape ⟨j.val - 1, by omega⟩) else none) =
      (if h : 0 < j.val then
      some (if (⟨j.val - 1, by omega⟩ : Fin s) = cfg.head then some cfg.state else none,
        cfg.tape ⟨j.val - 1, by omega⟩) else none) := by
    by_cases h0 : 0 < j.val
    · have h' : 0 < j.val ∧ j.val - 1 < s := ⟨h0, by omega⟩
      simp [h0, h']
    · simp [h0]
  rw [hL]
  congr 2
  exact localNextCell_eq_stepSpaceCfg M cfg j

private theorem encodeHistory_accepted (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) (t : ℕ)
    (ht : ((stepSpaceCfg M)^[t] (initSpaceCfg M s hs x)).state = M.acceptState) :
    ∀ D ∈ kozenDFAs M s hs x, D.accepts (encodeHistory M (initSpaceCfg M s hs x) t) = true := by
  let c0 := initSpaceCfg M s hs x
  have hfmt : ∀ n, (encodeHistory M c0 n).foldl (formatStep M s hs x)
      (.initPos ⟨0, by omega⟩ false) =
      .blockPos ⟨0, by omega⟩ false (decide (((stepSpaceCfg M)^[n] c0).state = M.acceptState)) := by
    intro n
    induction n with
    | zero =>
      have hne : M.startState ≠ M.acceptState := by
        intro h; have := congrArg Fin.val h
        simp [SpaceBoundedTM.startState, SpaceBoundedTM.acceptState] at this
      simpa [encodeHistory, c0, initSpaceCfg, hne] using foldl_formatStep_initBlock M s hs x
    | succ n ih =>
      simp only [encodeHistory, List.foldl_append, ih]
      exact foldl_formatStep_block M s hs x ((stepSpaceCfg M)^[n + 1] c0) _
  have hcell : ∀ (j : Fin s) (n : ℕ),
      (encodeHistory M c0 n).foldl (cellCheckStep M s j)
        (.alive ⟨0, by omega⟩ none none none none) =
        .alive ⟨0, by omega⟩
          (some (if j = ((stepSpaceCfg M)^[n + 1] c0).head then
              some ((stepSpaceCfg M)^[n + 1] c0).state else none,
            ((stepSpaceCfg M)^[n + 1] c0).tape j))
          none none none := by
    intro j n
    induction n with
    | zero =>
      simpa [encodeHistory] using foldl_cellCheck_block M s j c0 none (fun _ h => by cases h)
    | succ n ih =>
      simp only [encodeHistory, List.foldl_append, ih]
      have hstep := foldl_cellCheck_block M s j ((stepSpaceCfg M)^[n + 1] c0)
        (some (if j = ((stepSpaceCfg M)^[n + 1] c0).head then
            some ((stepSpaceCfg M)^[n + 1] c0).state else none,
          ((stepSpaceCfg M)^[n + 1] c0).tape j))
        (fun e he => (Option.some.inj he).symm)
      simpa [Function.iterate_succ_apply'] using hstep
  intro D hD
  simp only [kozenDFAs, List.mem_cons, List.mem_map] at hD
  rcases hD with rfl | ⟨j, _, rfl⟩
  · rw [dfaFormatInitAccept, finDFAOfFintype_accepts]
    change formatAccept s ((encodeHistory M c0 t).foldl (formatStep M s hs x)
      (.initPos ⟨0, by omega⟩ false)) = true
    rw [hfmt t]
    simp [formatAccept, c0, ht]
  · rw [dfaCellCheck, finDFAOfFintype_accepts]
    change cellCheckAccept M s ((encodeHistory M c0 t).foldl (cellCheckStep M s j)
      (.alive ⟨0, by omega⟩ none none none none)) = true
    rw [hcell j t]
    simp [cellCheckAccept]

private theorem parse_block_from_format (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) :
    ∀ (w : List (TraceSym M)) (k : ℕ) (hk : k ≤ s) (sawAcc lastAcc : Bool),
      formatAccept s (w.foldl (formatStep M s hs x) (.blockPos ⟨k, by omega⟩ sawAcc lastAcc)) = true →
      (w = [] ∧ k = 0 ∧ lastAcc = true) ∨
      ∃ (cells : List (CellSym M)) (rest : List (TraceSym M)),
        cells.length = s - k ∧
        w = cells.map some ++ none :: rest ∧
        formatAccept s (rest.foldl (formatStep M s hs x)
          (.blockPos ⟨0, by omega⟩ false
            (sawAcc || cells.any (fun c => decide (c.1 = some M.acceptState))))) = true := by
  intro w
  induction w with
  | nil =>
    intro k hk sawAcc lastAcc hacc
    simp only [List.foldl_nil, formatAccept, Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact Or.inl ⟨rfl, hacc.1, hacc.2⟩
  | cons a w ih =>
    intro k hk sawAcc lastAcc hacc
    simp only [List.foldl_cons, formatStep] at hacc
    by_cases hks : k < s
    · simp only [hks, ↓reduceDIte] at hacc
      cases a with
      | none =>
        rw [formatStep_dead_foldl] at hacc
        simp [formatAccept] at hacc
      | some c =>
        have hstep := ih (k + 1) (by omega)
          (sawAcc || decide (c.1 = some M.acceptState)) false hacc
        rcases hstep with ⟨_, hk0, _⟩ | ⟨cells, rest, hlen, hweq, hrest⟩
        · omega
        · refine Or.inr ⟨c :: cells, rest, by simp [hlen]; omega, by simp [hweq], ?_⟩
          simpa [Bool.or_assoc] using hrest
    · have hks' : k = s := by omega
      subst hks'
      simp only [lt_irrefl, ↓reduceDIte] at hacc
      cases a with
      | some _ =>
        rw [formatStep_dead_foldl] at hacc
        simp [formatAccept] at hacc
      | none =>
        exact Or.inr ⟨[], w, by simp, rfl, by simpa using hacc⟩

private theorem parse_init_block_from_format (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) :
    ∀ (w : List (TraceSym M)) (k : ℕ) (hk : k ≤ s) (sawAcc : Bool),
      formatAccept s (w.foldl (formatStep M s hs x) (.initPos ⟨k, by omega⟩ sawAcc)) = true →
      ∃ rest : List (TraceSym M),
        w = (((List.finRange s).drop k).map fun j =>
          some (if j = (initSpaceCfg M s hs x).head then some (initSpaceCfg M s hs x).state else none,
            (initSpaceCfg M s hs x).tape j)) ++ none :: rest ∧
        formatAccept s (rest.foldl (formatStep M s hs x)
          (.blockPos ⟨0, by omega⟩ false sawAcc)) = true := by
  intro w
  induction w with
  | nil =>
    intro k hk sawAcc hacc
    simp [formatAccept] at hacc
  | cons a w ih =>
    intro k hk sawAcc hacc
    simp only [List.foldl_cons, formatStep] at hacc
    by_cases hks : k < s
    · simp only [hks, ↓reduceDIte] at hacc
      cases a with
      | none =>
        rw [formatStep_dead_foldl] at hacc
        simp [formatAccept] at hacc
      | some c =>
        by_cases hceq : c = (if (⟨k, hks⟩ : Fin s) = (initSpaceCfg M s hs x).head then
            some (initSpaceCfg M s hs x).state else none,
            (initSpaceCfg M s hs x).tape ⟨k, hks⟩)
        · simp only [hceq, ↓reduceIte] at hacc
          have hne : M.startState ≠ M.acceptState := by
            intro h; have hv := congrArg Fin.val h
            simp [SpaceBoundedTM.startState, SpaceBoundedTM.acceptState] at hv
          have hc1 : decide (((if (⟨k, hks⟩ : Fin s) = (initSpaceCfg M s hs x).head then
              some (initSpaceCfg M s hs x).state else none,
              (initSpaceCfg M s hs x).tape ⟨k, hks⟩) : CellSym M).1 = some M.acceptState) =
              false := by
            by_cases h0 : (⟨k, hks⟩ : Fin s) = (initSpaceCfg M s hs x).head
            · simp [h0, initSpaceCfg, hne]
            · simp [h0]
          rw [hc1, Bool.or_false] at hacc
          rcases ih (k + 1) (by omega) sawAcc hacc with ⟨rest, hweq, hrest⟩
          refine ⟨rest, ?_, hrest⟩
          have hdrop : (List.finRange s).drop k = ⟨k, hks⟩ :: (List.finRange s).drop (k + 1) := by
            rw [List.drop_eq_getElem_cons (by simp [hks])]
            simp
          rw [hdrop, List.map_cons, List.cons_append, hceq, hweq]
        · simp only [hceq, ↓reduceIte] at hacc
          rw [formatStep_dead_foldl] at hacc
          simp [formatAccept] at hacc
    · have hks' : k = s := by omega
      subst k
      simp only [lt_irrefl, ↓reduceDIte] at hacc
      cases a with
      | some _ =>
        rw [formatStep_dead_foldl] at hacc
        simp [formatAccept] at hacc
      | none =>
        have hdrop : (List.finRange s).drop s = [] := by
          rw [List.drop_eq_nil_iff]
          simp
        exact ⟨w, by simp [hdrop], hacc⟩

private theorem cellCheck_block_extract (M : SpaceBoundedTM) (s : ℕ) (j : Fin s)
    (cells : List (CellSym M)) (hlen : cells.length = s) (rest : List (TraceSym M))
    (exp : Option (CellSym M))
    (hacc : cellCheckAccept M s ((cells.map some ++ none :: rest).foldl (cellCheckStep M s j)
      (.alive ⟨0, by omega⟩ exp none none none)) = true) :
    (∀ e, exp = some e → cells.get ⟨j.val, by omega⟩ = e) ∧
    ∃ (nextExp : CellSym M),
      cellCheckAccept M s (rest.foldl (cellCheckStep M s j)
        (.alive ⟨0, by omega⟩ (some nextExp) none none none)) = true := by
  have hrec : ∀ (d : ℕ) (k : ℕ), d = s - k → (hk : k ≤ s) →
      ∀ (wL wM wR : Option (CellSym M)),
      cellCheckAccept M s (((cells.drop k).map some ++ none :: rest).foldl (cellCheckStep M s j)
        (.alive ⟨k, by omega⟩ exp wL wM wR)) = true →
      (k ≤ j.val → ∀ e, exp = some e → cells.get ⟨j.val, by omega⟩ = e) ∧
      ∃ nextExp : CellSym M,
        cellCheckAccept M s (rest.foldl (cellCheckStep M s j)
          (.alive ⟨0, by omega⟩ (some nextExp) none none none)) = true := by
    intro d
    induction d with
    | zero =>
      intro k hd hk wL wM wR hacc'
      have hks : k = s := by omega
      subst k
      have hdrop : cells.drop s = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp only [hdrop, List.map_nil, List.nil_append, List.foldl_cons, cellCheckStep,
        lt_irrefl, ↓reduceDIte] at hacc'
      cases wM with
      | none =>
        rw [cellCheckStep_dead_foldl] at hacc'
        simp [cellCheckAccept] at hacc'
      | some m =>
        exact ⟨fun hle => by have := j.isLt; omega, localNextCell M s j wL m wR, hacc'⟩
    | succ d ih =>
      intro k hd hk wL wM wR hacc'
      have hks : k < s := by omega
      have hdrop : cells.drop k = cells.get ⟨k, by omega⟩ :: cells.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        rfl
      simp only [hdrop, List.map_cons, List.cons_append, List.foldl_cons, cellCheckStep,
        hks, ↓reduceDIte] at hacc'
      by_cases hok : (if k = j.val then
          match exp with
          | none => true
          | some e => decide (cells.get ⟨k, by omega⟩ = e)
        else true) = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc'
        rcases ih (k + 1) (by omega) (by omega) _ _ _ hacc' with ⟨hnext, nextExp, hrest⟩
        refine ⟨fun hle e he => ?_, nextExp, hrest⟩
        by_cases hkj : k = j.val
        · subst hkj
          simp [he] at hok
          exact hok
        · exact hnext (by omega) e he
      · have hokf : (if k = j.val then
            match exp with
            | none => true
            | some e => decide (cells.get ⟨k, by omega⟩ = e)
          else true) = false := Bool.eq_false_iff.mpr hok
        simp only [hokf, Bool.not_false, ↓reduceIte] at hacc'
        rw [cellCheckStep_dead_foldl] at hacc'
        simp [cellCheckAccept] at hacc'
  rcases hrec s 0 (by omega) (Nat.zero_le s) none none none (by simpa using hacc) with
    ⟨h0, nextExp, hrest⟩
  exact ⟨h0 (Nat.zero_le _), nextExp, hrest⟩

/-- **Kozen (1977) Space-Bounded TM → `k`-DFA Intersection Theorem:**
A space-bounded deterministic Turing machine `M` accepts input `x` within tape space `s` iff the
intersection of the `(s + 1)` concrete DFAs `kozenDFAs M s hs x` is nonempty. -/
theorem kozen77_space_tm_iff_dfa_inter (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) :
    AcceptsInSpace M s hs x ↔ DFAInterNonempty (kozenDFAs M s hs x) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨encodeHistory M (initSpaceCfg M s hs x) t, encodeHistory_accepted M s hs x t ht⟩
  · rintro ⟨w, hw⟩
    have hfmt : (dfaFormatInitAccept M s hs x).accepts w = true :=
      hw _ (by simp [kozenDFAs])
    rw [dfaFormatInitAccept, finDFAOfFintype_accepts] at hfmt
    have hcells : ∀ j : Fin s, (dfaCellCheck M s j).accepts w = true := by
      intro j
      have hmem : dfaCellCheck M s j ∈ kozenDFAs M s hs x := by
        simp only [kozenDFAs, List.mem_cons, List.mem_map]
        exact Or.inr ⟨j, List.mem_finRange j, rfl⟩
      exact hw _ hmem
    rcases parse_init_block_from_format M s hs x w 0 (Nat.zero_le s) false hfmt with
      ⟨rest0, hweq, hrest0⟩
    have hdrop0 : (List.finRange s).drop 0 = List.finRange s := rfl
    rw [hdrop0] at hweq
    -- Prove by induction on remaining trace length that from any valid configuration `cfg` whose
    -- next expected cell is loaded into every `dfaCellCheck M s j`, acceptance of `rest` forces
    -- some future iterate of `stepSpaceCfg M` from `cfg` to reach `acceptState`.
    have hmain : ∀ (n : ℕ) (rest : List (TraceSym M)), rest.length ≤ n →
        ∀ (cfg : SpaceCfg M s),
        formatAccept s (rest.foldl (formatStep M s hs x)
          (.blockPos ⟨0, by omega⟩ false (decide (cfg.state = M.acceptState)))) = true →
        (∀ j : Fin s, cellCheckAccept M s (rest.foldl (cellCheckStep M s j)
          (.alive ⟨0, by omega⟩
            (some (if j = (stepSpaceCfg M cfg).head then some (stepSpaceCfg M cfg).state else none,
              (stepSpaceCfg M cfg).tape j))
            none none none)) = true) →
        ∃ t : ℕ, ((stepSpaceCfg M)^[t] cfg).state = M.acceptState := by
      intro n
      induction n with
      | zero =>
        intro rest hlen cfg hfmt' _
        have hrnil : rest = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hrnil
        simp only [List.foldl_nil, formatAccept, Bool.and_eq_true, decide_eq_true_eq] at hfmt'
        exact ⟨0, hfmt'.2⟩
      | succ n ih =>
        intro rest hlen cfg hfmt' hcell'
        rcases parse_block_from_format M s hs x rest 0 (Nat.zero_le s) false
            (decide (cfg.state = M.acceptState)) hfmt' with
          ⟨rfl, _, hacc⟩ | ⟨cells, rest', hclen, hreq, hfmtNext⟩
        · exact ⟨0, of_decide_eq_true hacc⟩
        · simp only [Nat.sub_zero] at hclen
          have hcellMatch : ∀ j : Fin s, cells.get ⟨j.val, by omega⟩ =
              (if j = (stepSpaceCfg M cfg).head then some (stepSpaceCfg M cfg).state else none,
                (stepSpaceCfg M cfg).tape j) := by
            intro j
            have hc := hcell' j
            rw [hreq] at hc
            exact (cellCheck_block_extract M s j cells hclen rest' _ hc).1 _ rfl
          have hcellsEq : cells = encodeSpaceCfg (stepSpaceCfg M cfg) := by
            apply List.ext_getElem
            · simp [encodeSpaceCfg, hclen]
            · intro i h1 h2
              have hi : i < s := by omega
              have hm := hcellMatch ⟨i, hi⟩
              simpa [encodeSpaceCfg] using hm
          have hblockEq : cells.map some ++ none :: rest' =
              encodeSpaceBlock (stepSpaceCfg M cfg) ++ rest' := by
            rw [hcellsEq]
            simp [encodeSpaceBlock]
          have hcellNext : ∀ j : Fin s, cellCheckAccept M s (rest'.foldl (cellCheckStep M s j)
              (.alive ⟨0, by omega⟩
                (some (if j = (stepSpaceCfg M (stepSpaceCfg M cfg)).head then
                    some (stepSpaceCfg M (stepSpaceCfg M cfg)).state else none,
                  (stepSpaceCfg M (stepSpaceCfg M cfg)).tape j))
                none none none)) = true := by
            intro j
            have hc := hcell' j
            rw [hreq, hblockEq, List.foldl_append] at hc
            rw [foldl_cellCheck_block M s j (stepSpaceCfg M cfg) _ (fun e he => (Option.some.inj he).symm)] at hc
            exact hc
          have hany : cells.any (fun c => decide (c.1 = some M.acceptState)) =
              decide ((stepSpaceCfg M cfg).state = M.acceptState) := by
            rw [hcellsEq]
            simp only [encodeSpaceCfg, List.any_map, Function.comp_def]
            by_cases haccS : (stepSpaceCfg M cfg).state = M.acceptState
            · simp only [haccS, decide_true]
              rw [List.any_eq_true]
              exact ⟨(stepSpaceCfg M cfg).head, List.mem_finRange _, by simp⟩
            · simp only [haccS, decide_false]
              rw [List.any_eq_false]
              intro j _
              by_cases hj : j = (stepSpaceCfg M cfg).head
              · simp [hj, haccS]
              · simp [hj]
          simp only [Bool.false_or, hany] at hfmtNext
          have hlenNext : rest'.length ≤ n := by
            have hlt : rest'.length < rest.length := by
              rw [hreq]
              simp
              omega
            omega
          rcases ih rest' hlenNext (stepSpaceCfg M cfg) hfmtNext hcellNext with ⟨t, ht⟩
          exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩
    have hcell0 : ∀ j : Fin s, cellCheckAccept M s (rest0.foldl (cellCheckStep M s j)
        (.alive ⟨0, by omega⟩
          (some (if j = (stepSpaceCfg M (initSpaceCfg M s hs x)).head then
              some (stepSpaceCfg M (initSpaceCfg M s hs x)).state else none,
            (stepSpaceCfg M (initSpaceCfg M s hs x)).tape j))
          none none none)) = true := by
      intro j
      have hc := hcells j
      rw [dfaCellCheck, finDFAOfFintype_accepts, hweq] at hc
      have hblk : (((List.finRange s).map fun i =>
          some (if i = (initSpaceCfg M s hs x).head then
              some (initSpaceCfg M s hs x).state else none,
            (initSpaceCfg M s hs x).tape i)) ++ none :: rest0) =
          encodeSpaceBlock (initSpaceCfg M s hs x) ++ rest0 := by
        simp [encodeSpaceBlock, encodeSpaceCfg]
      rw [hblk, List.foldl_append,
        foldl_cellCheck_block M s j (initSpaceCfg M s hs x) none (fun _ h => by cases h)] at hc
      exact hc
    have hne : M.startState ≠ M.acceptState := by
      intro h; have := congrArg Fin.val h
      simp [SpaceBoundedTM.startState, SpaceBoundedTM.acceptState] at this
    have hdec0 : decide ((initSpaceCfg M s hs x).state = M.acceptState) = false := by
      simp [initSpaceCfg, hne]
    rw [← hdec0] at hrest0
    exact hmain rest0.length rest0 (le_refl _) (initSpaceCfg M s hs x) hrest0 hcell0

/-- **Tsitsiklis (1989) End-to-End `PSPACE`-Hardness of Partial-Observation Supervisor Existence:**
Every deterministic `s`-space-bounded Turing machine acceptance problem `AcceptsInSpace M s hs x`
reduces in explicit polynomial automaton size `O(s²)` (for fixed `M`) to nonblocking
partial-observation supervisor existence over `tsPlantL`, `tsPlantLm`, and `tsSpecE (kozenDFAs M s hs x)`. -/
theorem tsitsiklis89_pspace_hardness_po_supervisor (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s)
    (x : List (Fin M.tapeSize)) :
    (AcceptsInSpace M s hs x ↔
      ∃ f : PartialObsSupervisor
        (TsEvent (TraceSym M) (kozenDFAs M s hs x).length)
        (tsUnctrl (TraceSym M) (kozenDFAs M s hs x).length)
        (tsObs (TraceSym M) (kozenDFAs M s hs x).length),
        IsNonblocking (tsPlantL (kozenDFAs M s hs x).length)
          (tsPlantLm (kozenDFAs M s hs x).length) f.toSupervisor ∧
        closedLoopLang (tsPlantL (kozenDFAs M s hs x).length) f.toSupervisor ⊆
          tsSpecE (kozenDFAs M s hs x)) ∧
    Fintype.card (TsSpecState (kozenDFAs M s hs x)) =
      2 + (6 * (s + 1) + 1) +
        s * ((s + 1) * (Fintype.card (Option (CellSym M))) ^ 4 + 1) := by
  have hpos : 0 < (kozenDFAs M s hs x).length := by
    rw [kozenDFAs_length]; omega
  exact ⟨(kozen77_space_tm_iff_dfa_inter M s hs x).trans
      (tsitsiklis89_dfa_inter_iff_nonblocking_po_supervisor (kozenDFAs M s hs x) hpos).symm,
    kozenDFAs_total_states M s hs x⟩

end Kozen77AndPSpaceHardness

/-! ## Section 5: Lin–Wonham (1988) & Tsitsiklis (1989) Core Synthesis -/

/-- **Lin–Wonham (1988) & Tsitsiklis (1989) Core Synthesis (`lin_wonham88_tsitsiklis89_synthesis`):**
bundles the partial-observation supervisor existence theorem, `Normal ⊆ Observable`, strict
separation `Normal ⊊ Observable` + non-existence of supremal observable sublanguages, unique
supremal controllable-normal sublanguage `supCN`, and Tsitsiklis (1989)'s end-to-end `PSPACE`-hardness
reduction via `k`-DFA intersection non-emptiness. -/
theorem lin_wonham88_tsitsiklis89_synthesis :
    (∀ {α : Type} [DecidableEq α] {L K : DESLang α} {Euc : Set α} {Eo : Finset α},
      K ⊆ L → K.Nonempty →
        ((∃ f : PartialObsSupervisor α Euc Eo, closedLoopLang L f.toSupervisor = K) ↔
          IsPrefixClosed K ∧ IsControllable L Euc K ∧ IsObservable L Euc Eo K)) ∧
    (∀ {α : Type} [DecidableEq α] {L K : DESLang α} {Euc : Set α} {Eo : Finset α},
      IsPrefixClosed L → K ⊆ L → IsNormal L Eo K → IsObservable L Euc Eo K) ∧
    (type_of% lw88_normal_strict_subset_observable_and_no_supO) ∧
    (∀ (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s) (x : List (Fin M.tapeSize)),
      type_of% (tsitsiklis89_pspace_hardness_po_supervisor M s hs x)) :=
  ⟨fun hsub hne => lw88_partial_obs_supervisor_existence hsub hne,
   fun hL hsub hnorm => isObservable_of_isNormal hL hsub hnorm,
   lw88_normal_strict_subset_observable_and_no_supO,
   fun M s hs x => tsitsiklis89_pspace_hardness_po_supervisor M s hs x⟩

end PNP.LinWonhamObservabilityNormalityCore
