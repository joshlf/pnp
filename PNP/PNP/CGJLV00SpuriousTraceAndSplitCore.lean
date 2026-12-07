/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGJLV00AbstractionRefinementCore

/-!
# Counterexample Feasibility, Dead-End/Bad-State Splitting, and Partition Refinement (CGJLV 2000)

This module formalizes the core counterexample-analysis and abstraction-refinement engine of
Edmund Clarke, Orna Grumberg, Somesh Jha, Yuan Lu, and Helmut Veith, *"Counterexample-Guided
Abstraction Refinement"*, *Computer Aided Verification (CAV 2000)*, LNCS 1855, pp. 154–169,
2000, `doi:10.1007/10722167_15` (journal version *J. ACM* 50(5):752–794, 2003).

## Contents

1. **Exact Concrete Forward Images (`forwardImages`):**
   - Given a finite Kripke structure `M`, abstraction `h : S → ℕ`, and abstract trace
     `π = [a₀, a₁, …, aₖ]`, computes the exact sequence of concrete reachable sets
     `S₀, S₁, …, Sₖ` where `S₀ = h⁻¹(a₀) ∩ I` and `S_{j+1} = Post(Sⱼ) ∩ h⁻¹(a_{j+1})`.
   - Proves exact trace characterization (`mem_forwardImages_iff`): `s ∈ Sⱼ` iff `s` is the
     final state of a concrete trace `τ` of `M` whose abstract image `τ.map h` equals the
     prefix `π.take (j + 1)`.
2. **Real vs. Spurious Counterexamples & Executable Feasibility Checker:**
   - Defines `IsRealPath`, `IsSpuriousPath`, `IsRealCounterexample`, and
     `IsSpuriousCounterexample`.
   - Implements the computable checker `checkTraceFeasible M h π` (returning either a verified
     concrete trace witness `τ` via backward reconstruction `backtrackTrace`, or the minimal
     failure index `i` together with the dead-end set `S_D = Sᵢ` and bad-transition set
     `S_B = { s ∈ h⁻¹(aᵢ) | ∃ t ∈ h⁻¹(a_{i+1}), R(s, t) }`), plus `checkCounterexampleFeasible`
     which additionally handles abstractions that do not initially respect `Bad`.
3. **Failure-State Dead-End vs. Bad-State Split (`S_D` vs. `S_B`):**
   - Proves that at the minimal failure index `i` of any spurious abstract trace `π`:
     `S_D ≠ ∅`, `S_B ≠ ∅`, `S_D ⊆ h⁻¹(aᵢ)`, `S_B ⊆ h⁻¹(aᵢ)`, `S_D ∩ S_B = ∅`, and
     `Post(S_D) ∩ h⁻¹(a_{i+1}) = ∅`.
4. **Partition Refinement Operator (`refinePartition`) & Spurious-Path Elimination:**
   - Constructs `refinePartition h aᵢ keep newId` using a fresh block identifier
     `freshBlockId M h` and proves:
     - `Refines h' h` (strict partition refinement),
     - `numBlocks M h' = numBlocks M h + 1` (exact block-count increase by `+1`),
     - **Spurious Counterexample Elimination (`spurious_trace_eliminated`):** the abstract edge
       `(aᵢ, a_{i+1})` vanishes in `M_{h'}`, so `π` is no longer a valid trace in `M_{h'}`!
     - **Failure-Index Descent on Lifts (`spurious_lift_failure_descent`):** for any prefix-simple
       abstract trace, every lift `π'` of `π` in `M_{h'}` must route through the fresh block at
       index `i` and becomes empty at or before index `i` (and no lift exists at all when `i = 0`).

## Prior Art & Scope

The forward-image feasibility check, failure-state decomposition `(S_D, S_B, S_I)` into dead-end,
bad, and irrelevant states, and split-based counterexample elimination follow Section 3 of
Clarke–Grumberg–Jha–Lu–Veith (CAV 2000; JACM 2003), building on Clarke–Grumberg–Long (1994)
existential abstraction and Graf–Saïdi (1997) predicate abstraction. Here we split `h⁻¹(aᵢ)`
into `S_D` versus `h⁻¹(aᵢ) \ S_D` (placing irrelevant states `S_I` with `S_B`), which is a
canonical valid CGJLV separation of `S_D` and `S_B` requiring no external SAT/BDD oracle and
preserving full kernel computability.
-/

namespace PNP.CGJLV00SpuriousTraceAndSplitCore

open PNP.CGJLV00AbstractionRefinementCore

/-! ## Section 1: Concrete Fibers, Post-Images, and Forward Reachable Sets -/

/-- The concrete fiber `h⁻¹(a)` represented as a duplicate-free sublist of `M.states`. -/
def fiber {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a : ℕ) : List S :=
  M.states.filter fun s => decide (h s = a)

/-- Membership in `fiber M h a` is equivalent to `h s = a`. -/
theorem mem_fiber_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a : ℕ) (s : S) :
    s ∈ fiber M h a ↔ h s = a := by
  simp [fiber, M.states_complete s]

/-- Concrete initial states belonging to abstract block `a`: `h⁻¹(a) ∩ I`. -/
def initInBlock {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a : ℕ) : List S :=
  M.states.filter fun s => decide (h s = a) && M.init s

/-- Membership in `initInBlock M h a` characterizes initial states in `h⁻¹(a)`. -/
theorem mem_initInBlock_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a : ℕ) (s : S) :
    s ∈ initInBlock M h a ↔ h s = a ∧ M.init s = true := by
  simp [initInBlock, M.states_complete s]

/-- One-step concrete post-image of `cur` restricted to abstract block `a`:
`Post(cur) ∩ h⁻¹(a)`. -/
def postInBlock {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (cur : List S) (a : ℕ) : List S :=
  M.states.filter fun t => decide (h t = a) && cur.any fun s => M.step s t

/-- Membership in `postInBlock M h cur a` characterizes concrete successors in `h⁻¹(a)`. -/
theorem mem_postInBlock_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (cur : List S) (a : ℕ) (t : S) :
    t ∈ postInBlock M h cur a ↔ h t = a ∧ ∃ s ∈ cur, M.step s t = true := by
  simp [postInBlock, M.states_complete t]

/-- Auxiliary forward image computation given the current layer `cur` and remaining abstract
states `rest`. -/
def forwardImagesAux {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (cur : List S) : List ℕ → List (List S)
  | [] => []
  | a :: rest =>
      let nxt := postInBlock M h cur a
      nxt :: forwardImagesAux M h nxt rest

/-- Exact concrete forward image sequence `[S₀, S₁, …, Sₖ]` along an abstract path `π`. -/
def forwardImages {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) : List ℕ → List (List S)
  | [] => []
  | a₀ :: rest =>
      let s₀ := initInBlock M h a₀
      s₀ :: forwardImagesAux M h s₀ rest

/-- `forwardImagesAux` preserves list length. -/
@[simp] theorem forwardImagesAux_length {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (cur : List S) (rest : List ℕ) :
    (forwardImagesAux M h cur rest).length = rest.length := by
  induction rest generalizing cur with
  | nil => rfl
  | cons a rest' ih => simp [forwardImagesAux, ih]

/-- `forwardImages M h π` has the exact same length as `π`. -/
@[simp] theorem forwardImages_length {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (π : List ℕ) :
    (forwardImages M h π).length = π.length := by
  cases π with
  | nil => rfl
  | cons a₀ rest => simp [forwardImages]

/-- The `0`-th layer of `forwardImages M h π` is `initInBlock M h π[0]`. -/
theorem forwardImages_zero {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    {π : List ℕ} (h0 : 0 < π.length) :
    (forwardImages M h π)[0]'(by simpa using h0) = initInBlock M h (π[0]'h0) := by
  cases π with
  | nil => simp at h0
  | cons a₀ rest => rfl

/-- Indexing recurrence for `forwardImagesAux`. -/
theorem forwardImagesAux_getElem_succ {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (cur : List S) (rest : List ℕ) :
    ∀ (j : ℕ) (hj : j + 1 < rest.length),
      (forwardImagesAux M h cur rest)[j + 1]'(by simpa using hj) =
        postInBlock M h
          ((forwardImagesAux M h cur rest)[j]'(by rw [forwardImagesAux_length]; omega))
          (rest[j + 1]'hj) := by
  induction rest generalizing cur with
  | nil => intro j hj; simp at hj
  | cons a rest' ih =>
      intro j hj
      cases j with
      | zero =>
          cases rest' with
          | nil => simp at hj
          | cons b rest'' => rfl
      | succ j' =>
          have hj' : j' + 1 < rest'.length := Nat.lt_of_succ_lt_succ hj
          exact ih (postInBlock M h cur a) j' hj'

/-- Recurrence relation `S_{j+1} = Post(Sⱼ) ∩ h⁻¹(a_{j+1})` for `forwardImages`. -/
theorem forwardImages_succ {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    {π : List ℕ} {j : ℕ} (hj : j + 1 < π.length) :
    (forwardImages M h π)[j + 1]'(by simpa using hj) =
      postInBlock M h
        ((forwardImages M h π)[j]'(by rw [forwardImages_length]; omega))
        (π[j + 1]'hj) := by
  cases π with
  | nil => simp at hj
  | cons a₀ rest =>
      cases j with
      | zero =>
          cases rest with
          | nil => simp at hj
          | cons a₁ rest' => rfl
      | succ j' =>
          have hj' : j' + 1 < rest.length := Nat.lt_of_succ_lt_succ hj
          exact forwardImagesAux_getElem_succ M h (initInBlock M h a₀) rest j' hj'

/-- Every state in layer `Sⱼ` belongs to the concrete fiber `h⁻¹(π[j])`. -/
theorem forwardImages_subset_fiber {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    {π : List ℕ} {j : ℕ} (hj : j < π.length) {s : S}
    (hs : s ∈ (forwardImages M h π)[j]'(by simpa using hj)) :
    h s = π[j]'hj := by
  cases j with
  | zero =>
      rw [forwardImages_zero M h hj] at hs
      exact ((mem_initInBlock_iff M h _ s).mp hs).1
  | succ j' =>
      rw [forwardImages_succ M h hj] at hs
      exact ((mem_postInBlock_iff M h _ _ s).mp hs).1

/-- Once a forward image layer becomes empty, all subsequent layers remain empty. -/
theorem forwardImages_empty_propagates {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    {π : List ℕ} {j : ℕ} (hj : j + 1 < π.length)
    (hempty : (forwardImages M h π)[j]'(by rw [forwardImages_length]; omega) = []) :
    (forwardImages M h π)[j + 1]'(by simpa using hj) = [] := by
  rw [forwardImages_succ M h hj, hempty]
  simp [postInBlock]

/-- Emptiness at index `i` propagates to every index `j ≥ i` within `π`. -/
theorem forwardImages_empty_of_le {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    {π : List ℕ} {i j : ℕ} (hij : i ≤ j) (hj : j < π.length)
    (hempty : (forwardImages M h π)[i]'(by rw [forwardImages_length]; omega) = []) :
    (forwardImages M h π)[j]'(by simpa using hj) = [] := by
  induction j with
  | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi0
      exact hempty
  | succ j' ih =>
      by_cases hlt : i ≤ j'
      · have hj' : j' < π.length := by omega
        exact forwardImages_empty_propagates M h hj (ih hlt hj' hempty)
      · have heq : i = j' + 1 := by omega
        subst heq
        exact hempty

/-- Concrete trace `τ` concretizes abstract trace `π` under `h`. -/
def IsConcretization {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (π : List ℕ) (τ : List S) : Prop :=
  IsTrace M.toKripke τ ∧ τ.map h = π

/-- **Exact Concrete Forward-Image Characterization:**
`s ∈ Sⱼ` iff there exists a concrete trace `τ` of `M` ending at `s` whose abstract image
`τ.map h` matches the prefix `π.take (j + 1)`. -/
theorem mem_forwardImages_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (π : List ℕ) :
    ∀ (j : ℕ) (hj : j < π.length) (s : S),
      s ∈ (forwardImages M h π)[j]'(by simpa using hj) ↔
        ∃ τ : List S, IsConcretization M h (π.take (j + 1)) τ ∧ τ.getLast? = some s := by
  intro j
  induction j with
  | zero =>
      intro hj s
      rw [forwardImages_zero M h hj, mem_initInBlock_iff]
      constructor
      · rintro ⟨hs, hinit⟩
        refine ⟨[s], ⟨⟨hinit, trivial⟩, ?_⟩, rfl⟩
        cases π with
        | nil => simp at hj
        | cons a₀ rest => simp [hs]
      · rintro ⟨τ, ⟨htrace, hmap⟩, hlast⟩
        cases τ with
        | nil => exact False.elim htrace
        | cons s₀ rest =>
            cases rest with
            | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                subst hlast
                cases π with
                | nil => simp at hj
                | cons a₀ rest' =>
                    simp only [List.map_cons, List.map_nil, List.take_succ_cons,
                      List.take_zero, List.cons.injEq, and_true] at hmap
                    exact ⟨hmap, htrace.1⟩
            | cons s₁ rest' =>
                have hlen := congrArg List.length hmap
                simp only [List.length_map, List.length_cons, List.length_take] at hlen
                omega
  | succ j' ih =>
      intro hj s
      have hj' : j' < π.length := by omega
      rw [forwardImages_succ M h hj, mem_postInBlock_iff]
      constructor
      · rintro ⟨hs, u, hu, hstep⟩
        rcases (ih hj' u).mp hu with ⟨τ, ⟨htrace, hmap⟩, hlast⟩
        refine ⟨τ ++ [s], ⟨htrace.append_step hlast hstep, ?_⟩, by simp⟩
        rw [List.map_append, hmap, List.map_singleton, hs]
        symm
        exact List.take_succ_eq_append_getElem hj
      · rintro ⟨τ, ⟨htrace, hmap⟩, hlast⟩
        have hlenτ : τ.length = j' + 2 := by
          have hlen := congrArg List.length hmap
          rw [List.length_map, List.length_take_of_le (by omega)] at hlen
          exact hlen
        have hlast_eq : τ[j' + 1]'(by omega) = s := by
          rw [List.getLast?_eq_getElem?, hlenτ] at hlast
          have hpos : τ[j' + 1]? = some (τ[j' + 1]'(by omega)) := getElem?_pos τ (j' + 1) (by omega)
          change τ[j' + 1]? = some s at hlast
          rw [hpos, Option.some.injEq] at hlast
          exact hlast
        have hs_eq : h s = π[j' + 1]'hj := by
          have hget : (τ.map h)[j' + 1]'(by simp [hlenτ]) =
              (π.take (j' + 2))[j' + 1]'(by rw [List.length_take_of_le (by omega)]; omega) := by
            simp [hmap]
          rw [List.getElem_map, List.getElem_take, hlast_eq] at hget
          exact hget
        refine ⟨hs_eq, τ[j']'(by omega), ?_, ?_⟩
        · apply (ih hj' (τ[j']'(by omega))).mpr
          refine ⟨τ.take (j' + 1), ⟨htrace.take (Nat.succ_pos j'), ?_⟩, ?_⟩
          · rw [List.map_take, hmap, List.take_take]
            simp
          · rw [List.getLast?_eq_getElem?]
            have hltake : (τ.take (j' + 1)).length = j' + 1 :=
              List.length_take_of_le (by omega)
            simp [hltake]
        · have hpath : IsPath M.toKripke τ := by
            cases τ with
            | nil => exact False.elim htrace
            | cons _ _ => exact htrace.2
          have hst := hpath.step_at j' (by omega)
          rwa [hlast_eq] at hst

/-- Corollary: the final forward image `S_k` is nonempty iff `π` admits a concrete trace. -/
theorem last_forwardImage_nonempty_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    {π : List ℕ} (hne : π ≠ []) :
    ((forwardImages M h π)[π.length - 1]'(by
      rw [forwardImages_length]; exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) ≠ [] ↔
      ∃ τ : List S, IsConcretization M h π τ := by
  have hlen : 0 < π.length := List.length_pos_of_ne_nil hne
  have hidx : π.length - 1 < π.length := Nat.sub_lt hlen Nat.one_pos
  have htake : π.take (π.length - 1 + 1) = π := by
    rw [Nat.sub_add_cancel hlen, List.take_length]
  constructor
  · intro hneS
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hneS
    rcases (mem_forwardImages_iff M h π (π.length - 1) hidx s).mp hs with ⟨τ, hconc, _⟩
    rw [htake] at hconc
    exact ⟨τ, hconc⟩
  · rintro ⟨τ, hconc⟩
    have hτne : τ ≠ [] := hconc.1.ne_nil
    have hlast : τ.getLast? = some (τ.getLast hτne) := List.getLast?_eq_some_getLast hτne
    have hs : τ.getLast hτne ∈ (forwardImages M h π)[π.length - 1]'(by
        rw [forwardImages_length]; exact hidx) := by
      apply (mem_forwardImages_iff M h π (π.length - 1) hidx (τ.getLast hτne)).mpr
      rw [htake]
      exact ⟨τ, hconc, hlast⟩
    exact List.ne_nil_of_mem hs

/-! ## Section 2: Real vs. Spurious Counterexamples & Executable Feasibility Checker -/

/-- Abstract trace `π` is **real** (feasible) iff it lifts to some concrete trace `τ` of `M`. -/
def IsRealPath {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (π : List ℕ) : Prop :=
  ∃ τ : List S, IsConcretization M h π τ

/-- Abstract trace `π` is **spurious** iff it is a valid trace of `M_h` with no concrete lift. -/
def IsSpuriousPath {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (π : List ℕ) : Prop :=
  IsTrace (existentialQuotient M.toKripke h) π ∧ ¬ IsRealPath M h π

/-- Abstract counterexample `π` is a **real counterexample** iff it concretizes to a concrete
trace `τ` ending at a concrete `Bad` state. -/
def IsRealCounterexample {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) (π : List ℕ) : Prop :=
  ∃ τ : List S, IsConcretization M h π τ ∧ ∃ s, τ.getLast? = some s ∧ Bad s = true

/-- Valid abstract counterexample in `M_h`: a valid abstract trace ending in a `Bad_h` block. -/
def IsAbstractCounterexample {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) (π : List ℕ) : Prop :=
  IsTrace (existentialQuotient M.toKripke h) π ∧
    ∃ a, π.getLast? = some a ∧ absBad M Bad h a = true

/-- Abstract counterexample `π` is **spurious** iff it is an abstract counterexample in `M_h`
with no concrete bad-ending lift. -/
def IsSpuriousCounterexample {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) (π : List ℕ) : Prop :=
  IsAbstractCounterexample M Bad h π ∧ ¬ IsRealCounterexample M Bad h π

/-- When `h` respects `Bad`, an abstract counterexample is real iff its path is real. -/
theorem isRealCounterexample_iff_isRealPath_of_respectsBad {S AP : Type}
    (M : FinKripke S AP) (Bad : S → Bool) (h : S → ℕ)
    (hresp : RespectsBad h (fun s => Bad s = true))
    {π : List ℕ} (hcex : IsAbstractCounterexample M Bad h π) :
    IsRealCounterexample M Bad h π ↔ IsRealPath M h π := by
  constructor
  · rintro ⟨τ, hconc, _⟩; exact ⟨τ, hconc⟩
  · rintro ⟨τ, hconc⟩
    have hτne : τ ≠ [] := hconc.1.ne_nil
    let s := τ.getLast hτne
    have hlast : τ.getLast? = some s := List.getLast?_eq_some_getLast hτne
    rcases hcex.2 with ⟨a, ha_last, habad⟩
    have hhs : h s = a := by
      have hm : (τ.map h).getLast? = τ.getLast?.map h := List.getLast?_map
      rw [hconc.2, ha_last, hlast] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      exact hm.symm
    rcases (absBad_eq_true_iff M Bad h a).mp habad with ⟨t, ht, htbad⟩
    have hsbad : Bad s = true := (hresp t s (ht.trans hhs.symm)).mp htbad
    exact ⟨τ, hconc, s, hlast, hsbad⟩

/-- Concrete states in `h⁻¹(a)` possessing a concrete transition into `h⁻¹(b)`:
CGJLV's **bad-transition states** `S_B` at a failure edge `(a, b)`. -/
def badTransStates {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (a b : ℕ) : List S :=
  M.states.filter fun s =>
    decide (h s = a) && M.states.any fun t => decide (h t = b) && M.step s t

/-- Membership in `badTransStates M h a b`. -/
theorem mem_badTransStates_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (a b : ℕ) (s : S) :
    s ∈ badTransStates M h a b ↔
      h s = a ∧ ∃ t : S, h t = b ∧ M.step s t = true := by
  simp only [badTransStates, List.mem_filter, M.states_complete s, true_and,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨hs, t, _, ht, hst⟩; exact ⟨hs, t, ht, hst⟩
  · rintro ⟨hs, t, ht, hst⟩; exact ⟨hs, t, M.states_complete t, ht, hst⟩

/-- Concrete `Bad` states within fiber `h⁻¹(a)`. -/
def badStatesInBlock {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) (a : ℕ) : List S :=
  M.states.filter fun s => decide (h s = a) && Bad s

/-- Membership in `badStatesInBlock M Bad h a`. -/
theorem mem_badStatesInBlock_iff {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) (a : ℕ) (s : S) :
    s ∈ badStatesInBlock M Bad h a ↔ h s = a ∧ Bad s = true := by
  simp [badStatesInBlock, M.states_complete s]

/-- Concrete irrelevant states `S_I = h⁻¹(a) \ (S_D ∪ S_B)` in the CGJLV three-way
failure-state decomposition `(S_D, S_B, S_I)`. -/
def irrelevantStates {S AP : Type} [DecidableEq S] (M : FinKripke S AP) (h : S → ℕ)
    (a b : ℕ) (deadEnd : List S) : List S :=
  (fiber M h a).filter fun s => !(decide (s ∈ deadEnd)) && !(decide (s ∈ badTransStates M h a b))

/-- Backward concrete trace witness reconstruction from reversed previous forward layers
`[S_{j-1}, …, S₀]` and a target state `t ∈ Sⱼ`. -/
def backtrackTrace {S AP : Type} (M : FinKripke S AP) : List (List S) → S → List S
  | [], t => [t]
  | prev :: rest, t =>
      match prev.find? fun s => M.step s t with
      | some s => backtrackTrace M rest s ++ [t]
      | none => [t]

/-- Specification of `backtrackTrace`: given valid reversed forward layers matching a prefix of
`π` and a state `t` in the current layer, `backtrackTrace` returns a concrete trace ending at `t`
that maps under `h` to `revPrefix.reverse ++ [a]`. -/
theorem backtrackTrace_spec {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) :
    ∀ (revLayers : List (List S)) (revBlocks : List ℕ) (curLayer : List S) (a : ℕ) (t : S)
      (hlen : revLayers.length = revBlocks.length),
      (match revLayers with
       | [] => curLayer = initInBlock M h a
       | prev :: _ => curLayer = postInBlock M h prev a) →
      (∀ (idx : ℕ) (hidx : idx < revLayers.length),
        revLayers[idx] =
          if hnext : idx + 1 < revLayers.length then
            postInBlock M h (revLayers[idx + 1]'hnext) (revBlocks[idx]'(by omega))
          else
            initInBlock M h (revBlocks[idx]'(by omega))) →
      t ∈ curLayer →
      IsConcretization M h (revBlocks.reverse ++ [a]) (backtrackTrace M revLayers t) ∧
        (backtrackTrace M revLayers t).getLast? = some t := by
  intro revLayers
  induction revLayers with
  | nil =>
      intro revBlocks curLayer a t hlen hcur _ ht
      cases revBlocks with
      | nil =>
          subst hcur
          rcases (mem_initInBlock_iff M h a t).mp ht with ⟨ht_a, ht_init⟩
          refine ⟨⟨⟨ht_init, trivial⟩, ?_⟩, rfl⟩
          simp [backtrackTrace, ht_a]
      | cons _ _ => simp at hlen
  | cons prev rest ih =>
      intro revBlocks curLayer a t hlen hcur hinv ht
      cases revBlocks with
      | nil => simp at hlen
      | cons b restB =>
          have hlen' : rest.length = restB.length := Nat.succ.inj hlen
          subst hcur
          rcases (mem_postInBlock_iff M h prev a t).mp ht with ⟨ht_a, s₀, hs₀_mem, hs₀_step⟩
          have hfind_some : (prev.find? fun s => M.step s t).isSome := by
            rw [List.find?_isSome]
            exact ⟨s₀, hs₀_mem, hs₀_step⟩
          rcases Option.isSome_iff_exists.mp hfind_some with ⟨s, hs_find⟩
          have hs_mem : s ∈ prev := List.mem_of_find?_eq_some hs_find
          have hs_step : M.step s t = true :=
            List.find?_some (p := fun s => M.step s t) hs_find
          have hinv' : ∀ (idx : ℕ) (hidx : idx < rest.length),
              rest[idx] =
                if hnext : idx + 1 < rest.length then
                  postInBlock M h (rest[idx + 1]'hnext) (restB[idx]'(by omega))
                else
                  initInBlock M h (restB[idx]'(by omega)) := by
            intro idx hidx
            have h1 := hinv (idx + 1) (Nat.succ_lt_succ hidx)
            simpa [Nat.succ_lt_succ_iff] using h1
          have hprev_eq :
              (match rest with
               | [] => prev = initInBlock M h b
               | prev' :: _ => prev = postInBlock M h prev' b) := by
            have h0 := hinv 0 (Nat.succ_pos _)
            cases rest with
            | nil => simpa using h0
            | cons prev' rest' => simpa using h0
          rcases ih restB prev b s hlen' (by cases rest <;> exact hprev_eq) hinv' hs_mem with
            ⟨⟨htrace, hmap⟩, hlast⟩
          simp only [backtrackTrace, hs_find]
          refine ⟨⟨htrace.append_step hlast hs_step, ?_⟩, by simp⟩
          rw [List.map_append, hmap, List.map_singleton, ht_a, List.reverse_cons, List.append_assoc]

/-- Outcome of checking path feasibility along an abstract path `π` via `checkTraceFeasible`. -/
inductive PathFeasibility (S : Type) : Type
  -- `π` is concretely feasible, witnessed by concrete trace `witness`.
  | real (witness : List S) : PathFeasibility S
  -- `π` is spurious, failing at minimal index `failIdx` on edge `(failBlock, nextBlock)`
  -- with nonempty disjoint `deadEnd = S_i` and `badTrans = S_B`.
  | spurious (failIdx failBlock nextBlock : ℕ) (deadEnd badTrans : List S) : PathFeasibility S
  -- `π` is empty or its initial abstract block has no concrete initial state.
  | emptyInit : PathFeasibility S
  deriving Repr, DecidableEq

/-- Auxiliary forward scan implementing `checkTraceFeasible`: tracks index `idx`, previous
block `prevBlock`, current nonempty concrete layer `curLayer`, reversed earlier layers
`revLayers`, and remaining abstract blocks. -/
def checkTraceFeasibleAux {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (idx prevBlock : ℕ) (curLayer : List S) (revLayers : List (List S)) :
    List ℕ → PathFeasibility S
  | [] =>
      match curLayer with
      | [] => .emptyInit
      | s :: _ => .real (backtrackTrace M revLayers s)
  | nextBlock :: rest =>
      let nxtLayer := postInBlock M h curLayer nextBlock
      if nxtLayer.isEmpty then
        .spurious idx prevBlock nextBlock curLayer (badTransStates M h prevBlock nextBlock)
      else
        checkTraceFeasibleAux M h (idx + 1) nextBlock nxtLayer (curLayer :: revLayers) rest

/-- **Executable Counterexample Feasibility Checker (`checkTraceFeasible M h π`):**
Computes exact concrete forward images `S₀, S₁, …, Sₖ` along `π = [a₀, …, aₖ]`. Returns either
`.real τ` with a concrete trace witness `τ`, or `.spurious i aᵢ a_{i+1} S_D S_B` at the minimal
failure index `i` where `Sᵢ ≠ ∅` yet `S_{i+1} = ∅`. -/
def checkTraceFeasible {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) :
    List ℕ → PathFeasibility S
  | [] => .emptyInit
  | a₀ :: rest =>
      let s₀ := initInBlock M h a₀
      if s₀.isEmpty then .emptyInit
      else checkTraceFeasibleAux M h 0 a₀ s₀ [] rest

/-- Auxiliary invariant proving correctness of `checkTraceFeasibleAux` with respect to
`forwardImages` and `backtrackTrace`. -/
theorem checkTraceFeasibleAux_spec {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) :
    ∀ (rest : List ℕ) (idx prevBlock : ℕ) (curLayer : List S)
      (revLayers : List (List S)) (revBlocks : List ℕ)
      (hlen : revLayers.length = revBlocks.length)
      (hidx : revBlocks.length = idx),
      curLayer ≠ [] →
      (match revLayers with
       | [] => curLayer = initInBlock M h prevBlock
       | prev :: _ => curLayer = postInBlock M h prev prevBlock) →
      (∀ (k : ℕ) (hk : k < revLayers.length),
        revLayers[k] =
          if hnext : k + 1 < revLayers.length then
            postInBlock M h (revLayers[k + 1]'hnext) (revBlocks[k]'(by omega))
          else
            initInBlock M h (revBlocks[k]'(by omega))) →
      let fullPath := revBlocks.reverse ++ prevBlock :: rest
      (∀ (j : ℕ) (hj : j ≤ idx),
        (forwardImages M h fullPath)[j]'(by
          rw [forwardImages_length]; simp [fullPath, hidx]; omega) ≠ []) →
      ((forwardImages M h fullPath)[idx]'(by
        rw [forwardImages_length]; simp [fullPath, hidx]) = curLayer) →
      match checkTraceFeasibleAux M h idx prevBlock curLayer revLayers rest with
      | .real τ => IsConcretization M h fullPath τ
      | .spurious i a b S_D S_B =>
          ∃ hi : i + 1 < fullPath.length,
            fullPath[i]'(by omega) = a ∧
            fullPath[i + 1]'hi = b ∧
            S_D = (forwardImages M h fullPath)[i]'(by rw [forwardImages_length]; omega) ∧
            S_B = badTransStates M h a b ∧
            S_D ≠ [] ∧
            (forwardImages M h fullPath)[i + 1]'(by rw [forwardImages_length]; exact hi) = [] ∧
            (∀ j (hj : j ≤ i),
              (forwardImages M h fullPath)[j]'(by rw [forwardImages_length]; omega) ≠ [])
      | .emptyInit => False := by
  intro rest
  induction rest with
  | nil =>
      intro idx prevBlock curLayer revLayers revBlocks hlen hidx hne hcur hinv fullPath _ _
      cases curLayer with
      | nil => exact False.elim (hne rfl)
      | cons s ss =>
          simp only [checkTraceFeasibleAux]
          exact (backtrackTrace_spec M h revLayers revBlocks (s :: ss) prevBlock s
            hlen hcur hinv (List.mem_cons_self)).1
  | cons nextBlock rest' ih =>
      intro idx prevBlock curLayer revLayers revBlocks hlen hidx hne hcur hinv fullPath
        hprev_ne hcur_eq
      dsimp only [checkTraceFeasibleAux]
      have hidx_lt : idx + 1 < fullPath.length := by
        simp [fullPath, hidx]
      have hget_idx : fullPath[idx]'(by omega) = prevBlock := by
        simp [fullPath, List.getElem_append_right, hidx]
      have hget_next : fullPath[idx + 1]'hidx_lt = nextBlock := by
        have h1 : (revBlocks.reverse ++ prevBlock :: nextBlock :: rest')[idx + 1]'(by
            simp [hidx]) = nextBlock := by
          rw [List.getElem_append_right (by simp [hidx])]
          simp [hidx]
        exact h1
      have hnext_layer :
          (forwardImages M h fullPath)[idx + 1]'(by rw [forwardImages_length]; exact hidx_lt) =
            postInBlock M h curLayer nextBlock := by
        rw [forwardImages_succ M h hidx_lt, hcur_eq, hget_next]
      split_ifs with hempty
      · have hnil : postInBlock M h curLayer nextBlock = [] :=
          List.isEmpty_iff.mp hempty
        refine ⟨hidx_lt, hget_idx, hget_next, hcur_eq.symm, rfl, hne, ?_, hprev_ne⟩
        rw [hnext_layer, hnil]
      · have hnxt_ne : postInBlock M h curLayer nextBlock ≠ [] := by
          intro h0; exact hempty (List.isEmpty_iff.mpr h0)
        have hfull_eq : (prevBlock :: revBlocks).reverse ++ nextBlock :: rest' = fullPath := by
          simp [fullPath, List.reverse_cons, List.append_assoc]
        have hinv_next : ∀ (k : ℕ) (hk : k < (curLayer :: revLayers).length),
            (curLayer :: revLayers)[k] =
              if hnext : k + 1 < (curLayer :: revLayers).length then
                postInBlock M h ((curLayer :: revLayers)[k + 1]'hnext)
                  ((prevBlock :: revBlocks)[k]'(by
                    simp only [List.length_cons] at hk ⊢; omega))
              else
                initInBlock M h ((prevBlock :: revBlocks)[k]'(by
                    simp only [List.length_cons] at hk ⊢; omega)) := by
          intro k hk
          cases k with
          | zero =>
              cases revLayers with
              | nil => simpa using hcur
              | cons prev' rest'' => simpa using hcur
          | succ k' =>
              have hk' : k' < revLayers.length := Nat.lt_of_succ_lt_succ hk
              simpa [Nat.succ_lt_succ_iff] using hinv k' hk'
        have hprev_ne_next : ∀ (j : ℕ) (hj : j ≤ idx + 1),
            (forwardImages M h ((prevBlock :: revBlocks).reverse ++ nextBlock :: rest'))[j]'(by
              rw [forwardImages_length, hfull_eq]; omega) ≠ [] := by
          intro j hj
          simp only [hfull_eq]
          by_cases hle : j ≤ idx
          · exact hprev_ne j hle
          · have heq : j = idx + 1 := by omega
            subst heq
            rw [hnext_layer]
            exact hnxt_ne
        have hcur_eq_next :
            (forwardImages M h ((prevBlock :: revBlocks).reverse ++ nextBlock :: rest'))[idx + 1]'(by
              rw [forwardImages_length, hfull_eq]; exact hidx_lt) =
              postInBlock M h curLayer nextBlock := by
          simpa [hfull_eq] using hnext_layer
        have hres := ih (idx + 1) nextBlock (postInBlock M h curLayer nextBlock)
          (curLayer :: revLayers) (prevBlock :: revBlocks)
          (by simp [hlen]) (by simp [hidx]) hnxt_ne rfl hinv_next hprev_ne_next hcur_eq_next
        have htr : ∀ p : List ℕ, p = fullPath →
            (match checkTraceFeasibleAux M h (idx + 1) nextBlock
                (postInBlock M h curLayer nextBlock) (curLayer :: revLayers) rest' with
            | .real τ => IsConcretization M h p τ
            | .spurious i a b S_D S_B =>
                ∃ hi : i + 1 < p.length,
                  p[i]'(by omega) = a ∧
                  p[i + 1]'hi = b ∧
                  S_D = (forwardImages M h p)[i]'(by rw [forwardImages_length]; omega) ∧
                  S_B = badTransStates M h a b ∧
                  S_D ≠ [] ∧
                  (forwardImages M h p)[i + 1]'(by rw [forwardImages_length]; exact hi) = [] ∧
                  (∀ j (hj : j ≤ i),
                    (forwardImages M h p)[j]'(by rw [forwardImages_length]; omega) ≠ [])
            | .emptyInit => False) →
            (match checkTraceFeasibleAux M h (idx + 1) nextBlock
                (postInBlock M h curLayer nextBlock) (curLayer :: revLayers) rest' with
            | .real τ => IsConcretization M h fullPath τ
            | .spurious i a b S_D S_B =>
                ∃ hi : i + 1 < fullPath.length,
                  fullPath[i]'(by omega) = a ∧
                  fullPath[i + 1]'hi = b ∧
                  S_D = (forwardImages M h fullPath)[i]'(by rw [forwardImages_length]; omega) ∧
                  S_B = badTransStates M h a b ∧
                  S_D ≠ [] ∧
                  (forwardImages M h fullPath)[i + 1]'(by rw [forwardImages_length]; exact hi) = [] ∧
                  (∀ j (hj : j ≤ i),
                    (forwardImages M h fullPath)[j]'(by rw [forwardImages_length]; omega) ≠ [])
            | .emptyInit => False) := by
          rintro _ rfl h; exact h
        exact htr _ hfull_eq hres

/-- **Soundness & Completeness of `checkTraceFeasible`:**
For any valid abstract trace `π` in `M_h`, `checkTraceFeasible M h π` never returns `.emptyInit`,
returns `.real τ` iff `π` is concretely feasible (with verified concretization `τ`), and
returns `.spurious i a b S_D S_B` iff `π` is spurious at minimal failure index `i`. -/
theorem checkTraceFeasible_spec {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    {π : List ℕ} (hπ : IsTrace (existentialQuotient M.toKripke h) π) :
    match checkTraceFeasible M h π with
    | .real τ => IsConcretization M h π τ
    | .spurious i a b S_D S_B =>
        ¬ IsRealPath M h π ∧
        ∃ hi : i + 1 < π.length,
          π[i]'(by omega) = a ∧
          π[i + 1]'hi = b ∧
          S_D = (forwardImages M h π)[i]'(by rw [forwardImages_length]; omega) ∧
          S_B = badTransStates M h a b ∧
          S_D ≠ [] ∧
          S_B ≠ [] ∧
          (∀ s, s ∈ S_D → s ∉ S_B) ∧
          (forwardImages M h π)[i + 1]'(by rw [forwardImages_length]; exact hi) = [] ∧
          (∀ j (hj : j ≤ i),
            (forwardImages M h π)[j]'(by rw [forwardImages_length]; omega) ≠ [])
    | .emptyInit => False := by
  cases π with
  | nil => exact False.elim hπ
  | cons a₀ rest =>
      rcases hπ.1 with ⟨s₀, hs₀a, hs₀init⟩
      have hs₀_mem : s₀ ∈ initInBlock M h a₀ := (mem_initInBlock_iff M h a₀ s₀).mpr ⟨hs₀a, hs₀init⟩
      have hs₀_ne : initInBlock M h a₀ ≠ [] := List.ne_nil_of_mem hs₀_mem
      have hne_bool : (initInBlock M h a₀).isEmpty = false := by
        cases h0 : initInBlock M h a₀ with
        | nil => exact False.elim (hs₀_ne h0)
        | cons _ _ => rfl
      simp only [checkTraceFeasible, hne_bool, Bool.false_eq_true, ↓reduceIte]
      have haux := checkTraceFeasibleAux_spec M h rest 0 a₀ (initInBlock M h a₀) [] []
        rfl rfl hs₀_ne rfl (by intro k hk; simp at hk)
        (by
          intro j hj
          have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
          subst hj0
          exact hs₀_ne)
        rfl
      simp only [List.reverse_nil, List.nil_append] at haux
      cases hres : checkTraceFeasibleAux M h 0 a₀ (initInBlock M h a₀) [] rest with
      | real τ =>
          rw [hres] at haux
          exact haux
      | emptyInit =>
          rw [hres] at haux
          exact haux
      | spurious i a b S_D S_B =>
          rw [hres] at haux
          rcases haux with ⟨hi, ha, hb, hSD, hSB, hSD_ne, hnext_nil, hmin⟩
          have hnot_real : ¬ IsRealPath M h (a₀ :: rest) := by
            intro hreal
            have hlast_ne :=
              (last_forwardImage_nonempty_iff M h (List.cons_ne_nil a₀ rest)).mpr hreal
            have hlast_nil :=
              forwardImages_empty_of_le M h (i := i + 1) (j := (a₀ :: rest).length - 1)
                (by omega) (by simp) hnext_nil
            exact hlast_ne hlast_nil
          have hab_step : (existentialQuotient M.toKripke h).step a b := by
            have hstep := hπ.2.step_at i hi
            rwa [ha, hb] at hstep
          have hSB_ne : S_B ≠ [] := by
            rcases hab_step with ⟨u, v, hu, hv, huv⟩
            rw [hSB]
            exact List.ne_nil_of_mem ((mem_badTransStates_iff M h a b u).mpr ⟨hu, v, hv, huv⟩)
          have hdisj : ∀ s, s ∈ S_D → s ∉ S_B := by
            intro s hsD hsB
            rw [hSB] at hsB
            rcases (mem_badTransStates_iff M h a b s).mp hsB with ⟨_, t, ht, hst⟩
            have ht_next : t ∈ (forwardImages M h (a₀ :: rest))[i + 1]'(by
                rw [forwardImages_length]; exact hi) := by
              rw [forwardImages_succ M h hi, hb, ← hSD]
              exact (mem_postInBlock_iff M h S_D b t).mpr ⟨ht, s, hsD, hst⟩
            rw [hnext_nil] at ht_next
            simp at ht_next
          exact ⟨hnot_real, hi, ha, hb, hSD, hSB, hSD_ne, hSB_ne, hdisj, hnext_nil, hmin⟩

/-! ### Full Counterexample Feasibility Checker (Arbitrary Initial Abstraction `h`) -/

/-- Full counterexample feasibility outcome, supporting both `RespectsBad` abstractions and
arbitrary initial abstractions (where `S_k` may be nonempty yet disjoint from `Bad`). -/
inductive CounterexampleResult (S : Type) : Type
  -- Verified concrete counterexample trace `witness` ending in a concrete `Bad` state.
  | real (witness : List S) : CounterexampleResult S
  -- Spurious transition at minimal failure index `failIdx` on `(failBlock, nextBlock)` with
  -- disjoint nonempty `deadEnd = S_i` and `badTrans = S_B`.
  | spuriousTransition (failIdx failBlock nextBlock : ℕ)
      (deadEnd badTrans : List S) : CounterexampleResult S
  -- Final-block bad-state split (only reachable when `h` does not respect `Bad`):
  -- `S_0..S_k` are all nonempty, yet `S_k ∩ Bad = ∅` while `h⁻¹(a_k) ∩ Bad ≠ ∅`.
  | spuriousBadSplit (lastIdx lastBlock : ℕ)
      (reachableFinal badFinal : List S) : CounterexampleResult S
  -- Input was not a valid abstract counterexample.
  | invalidTrace : CounterexampleResult S
  deriving Repr, DecidableEq

/-- Auxiliary forward scan for `checkCounterexampleFeasible`. -/
def checkCounterexampleAux {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool) (h : S → ℕ)
    (idx prevBlock : ℕ) (curLayer : List S) (revLayers : List (List S)) :
    List ℕ → CounterexampleResult S
  | [] =>
      match curLayer.find? Bad with
      | some s => .real (backtrackTrace M revLayers s)
      | none =>
          let bads := badStatesInBlock M Bad h prevBlock
          if curLayer.isEmpty || bads.isEmpty then .invalidTrace
          else .spuriousBadSplit idx prevBlock curLayer bads
  | nextBlock :: rest =>
      let nxtLayer := postInBlock M h curLayer nextBlock
      if nxtLayer.isEmpty then
        .spuriousTransition idx prevBlock nextBlock curLayer
          (badTransStates M h prevBlock nextBlock)
      else
        checkCounterexampleAux M Bad h (idx + 1) nextBlock nxtLayer (curLayer :: revLayers) rest

/-- Full executable counterexample feasibility checker for any `FinKripke`, `Bad`, and `h`. -/
def checkCounterexampleFeasible {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) : List ℕ → CounterexampleResult S
  | [] => .invalidTrace
  | a₀ :: rest =>
      let s₀ := initInBlock M h a₀
      if s₀.isEmpty then .invalidTrace
      else checkCounterexampleAux M Bad h 0 a₀ s₀ [] rest

/-- Auxiliary specification of `checkCounterexampleAux`. -/
theorem checkCounterexampleAux_spec {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) :
    ∀ (rest : List ℕ) (idx prevBlock : ℕ) (curLayer : List S)
      (revLayers : List (List S)) (revBlocks : List ℕ)
      (hlen : revLayers.length = revBlocks.length)
      (hidx : revBlocks.length = idx),
      curLayer ≠ [] →
      (match revLayers with
       | [] => curLayer = initInBlock M h prevBlock
       | prev :: _ => curLayer = postInBlock M h prev prevBlock) →
      (∀ (k : ℕ) (hk : k < revLayers.length),
        revLayers[k] =
          if hnext : k + 1 < revLayers.length then
            postInBlock M h (revLayers[k + 1]'hnext) (revBlocks[k]'(by omega))
          else
            initInBlock M h (revBlocks[k]'(by omega))) →
      let fullPath := revBlocks.reverse ++ prevBlock :: rest
      (∃ aLast, fullPath.getLast? = some aLast ∧ absBad M Bad h aLast = true) →
      (∀ (j : ℕ) (hj : j ≤ idx),
        (forwardImages M h fullPath)[j]'(by
          rw [forwardImages_length]; simp [fullPath, hidx]; omega) ≠ []) →
      ((forwardImages M h fullPath)[idx]'(by
        rw [forwardImages_length]; simp [fullPath, hidx]) = curLayer) →
      match checkCounterexampleAux M Bad h idx prevBlock curLayer revLayers rest with
      | .real τ =>
          IsConcretization M h fullPath τ ∧ ∃ s, τ.getLast? = some s ∧ Bad s = true
      | .spuriousTransition i a b S_D S_B =>
          ∃ hi : i + 1 < fullPath.length,
            fullPath[i]'(by omega) = a ∧
            fullPath[i + 1]'hi = b ∧
            S_D = (forwardImages M h fullPath)[i]'(by rw [forwardImages_length]; omega) ∧
            S_B = badTransStates M h a b ∧
            S_D ≠ [] ∧
            (forwardImages M h fullPath)[i + 1]'(by rw [forwardImages_length]; exact hi) = [] ∧
            (∀ j (hj : j ≤ i),
              (forwardImages M h fullPath)[j]'(by rw [forwardImages_length]; omega) ≠ [])
      | .spuriousBadSplit k a S_D S_B =>
          ∃ hk : k < fullPath.length,
            k = fullPath.length - 1 ∧
            fullPath.getLast? = some a ∧
            S_D = (forwardImages M h fullPath)[k]'(by rw [forwardImages_length]; exact hk) ∧
            S_B = badStatesInBlock M Bad h a ∧
            S_D ≠ [] ∧
            S_B ≠ [] ∧
            (∀ s, s ∈ S_D → Bad s = false) ∧
            (∀ s, s ∈ S_D → h s = a) ∧
            (∀ s, s ∈ S_B → h s = a ∧ Bad s = true)
      | .invalidTrace => False := by
  intro rest
  induction rest with
  | nil =>
      intro idx prevBlock curLayer revLayers revBlocks hlen hidx hne hcur hinv fullPath
        hbad _ hcur_eq
      dsimp only [checkCounterexampleAux]
      have hlast_eq : (revBlocks.reverse ++ [prevBlock]).getLast? = some prevBlock := by simp
      rcases hbad with ⟨aLast, haLast, habad⟩
      rw [hlast_eq, Option.some.injEq] at haLast
      subst haLast
      cases hfind : curLayer.find? Bad with
      | some s =>
          have hs_mem : s ∈ curLayer := List.mem_of_find?_eq_some hfind
          have hs_bad : Bad s = true := List.find?_some hfind
          rcases backtrackTrace_spec M h revLayers revBlocks curLayer prevBlock s
            hlen hcur hinv hs_mem with ⟨hconc, hlast⟩
          exact ⟨hconc, s, hlast, hs_bad⟩
      | none =>
          have hno_bad : ∀ s ∈ curLayer, Bad s = false := by
            intro s hs
            have hnb := List.find?_eq_none.mp hfind s hs
            cases hb : Bad s with
            | false => rfl
            | true => exact False.elim (hnb hb)
          rcases (absBad_eq_true_iff M Bad h prevBlock).mp habad with ⟨sb, hsb_a, hsb_bad⟩
          have hbads_ne : badStatesInBlock M Bad h prevBlock ≠ [] :=
            List.ne_nil_of_mem ((mem_badStatesInBlock_iff M Bad h prevBlock sb).mpr ⟨hsb_a, hsb_bad⟩)
          have hcond : (curLayer.isEmpty || (badStatesInBlock M Bad h prevBlock).isEmpty) = false := by
            cases h1 : curLayer with
            | nil => exact False.elim (hne h1)
            | cons _ _ =>
                cases h2 : badStatesInBlock M Bad h prevBlock with
                | nil => exact False.elim (hbads_ne h2)
                | cons _ _ => rfl
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simp [fullPath, hidx], by simp [fullPath, hidx], hlast_eq, hcur_eq.symm,
            trivial, hne, hbads_ne, hno_bad, ?_, ?_⟩
          · intro s hs
            rw [← hcur_eq] at hs
            have hsf := forwardImages_subset_fiber M h (j := idx) (by simp [fullPath, hidx]) hs
            have hget : (revBlocks.reverse ++ [prevBlock])[idx]'(by simp [hidx]) = prevBlock := by
              simp [List.getElem_append_right, hidx]
            rwa [hget] at hsf
          · intro s hs
            exact (mem_badStatesInBlock_iff M Bad h prevBlock s).mp hs
  | cons nextBlock rest' ih =>
      intro idx prevBlock curLayer revLayers revBlocks hlen hidx hne hcur hinv fullPath
        hbad hprev_ne hcur_eq
      dsimp only [checkCounterexampleAux]
      have hidx_lt : idx + 1 < fullPath.length := by simp [fullPath, hidx]
      have hget_idx : fullPath[idx]'(by omega) = prevBlock := by
        simp [fullPath, List.getElem_append_right, hidx]
      have hget_next : fullPath[idx + 1]'hidx_lt = nextBlock := by
        have h1 : (revBlocks.reverse ++ prevBlock :: nextBlock :: rest')[idx + 1]'(by
            simp [hidx]) = nextBlock := by
          rw [List.getElem_append_right (by simp [hidx])]
          simp [hidx]
        exact h1
      have hnext_layer :
          (forwardImages M h fullPath)[idx + 1]'(by rw [forwardImages_length]; exact hidx_lt) =
            postInBlock M h curLayer nextBlock := by
        rw [forwardImages_succ M h hidx_lt, hcur_eq, hget_next]
      split_ifs with hempty
      · have hnil : postInBlock M h curLayer nextBlock = [] := List.isEmpty_iff.mp hempty
        refine ⟨hidx_lt, hget_idx, hget_next, hcur_eq.symm, rfl, hne, ?_, hprev_ne⟩
        rw [hnext_layer, hnil]
      · have hnxt_ne : postInBlock M h curLayer nextBlock ≠ [] := by
          intro h0; exact hempty (List.isEmpty_iff.mpr h0)
        have hfull_eq : (prevBlock :: revBlocks).reverse ++ nextBlock :: rest' = fullPath := by
          simp [fullPath, List.reverse_cons, List.append_assoc]
        have hinv_next : ∀ (k : ℕ) (hk : k < (curLayer :: revLayers).length),
            (curLayer :: revLayers)[k] =
              if hnext : k + 1 < (curLayer :: revLayers).length then
                postInBlock M h ((curLayer :: revLayers)[k + 1]'hnext)
                  ((prevBlock :: revBlocks)[k]'(by
                    simp only [List.length_cons] at hk ⊢; omega))
              else
                initInBlock M h ((prevBlock :: revBlocks)[k]'(by
                    simp only [List.length_cons] at hk ⊢; omega)) := by
          intro k hk
          cases k with
          | zero =>
              cases revLayers with
              | nil => simpa using hcur
              | cons _ _ => simpa using hcur
          | succ k' =>
              have hk' : k' < revLayers.length := Nat.lt_of_succ_lt_succ hk
              simpa [Nat.succ_lt_succ_iff] using hinv k' hk'
        have hprev_ne_next : ∀ (j : ℕ) (hj : j ≤ idx + 1),
            (forwardImages M h ((prevBlock :: revBlocks).reverse ++ nextBlock :: rest'))[j]'(by
              rw [forwardImages_length, hfull_eq]; omega) ≠ [] := by
          intro j hj
          simp only [hfull_eq]
          by_cases hle : j ≤ idx
          · exact hprev_ne j hle
          · have heq : j = idx + 1 := by omega
            subst heq
            rw [hnext_layer]
            exact hnxt_ne
        have hcur_eq_next :
            (forwardImages M h ((prevBlock :: revBlocks).reverse ++ nextBlock :: rest'))[idx + 1]'(by
              rw [forwardImages_length, hfull_eq]; exact hidx_lt) =
              postInBlock M h curLayer nextBlock := by
          simpa [hfull_eq] using hnext_layer
        have hres := ih (idx + 1) nextBlock (postInBlock M h curLayer nextBlock)
          (curLayer :: revLayers) (prevBlock :: revBlocks)
          (by simp [hlen]) (by simp [hidx]) hnxt_ne rfl hinv_next
          (by rwa [hfull_eq]) hprev_ne_next hcur_eq_next
        have htr : ∀ p : List ℕ, p = fullPath →
            (match checkCounterexampleAux M Bad h (idx + 1) nextBlock
                (postInBlock M h curLayer nextBlock) (curLayer :: revLayers) rest' with
            | .real τ =>
                IsConcretization M h p τ ∧ ∃ s, τ.getLast? = some s ∧ Bad s = true
            | .spuriousTransition i a b S_D S_B =>
                ∃ hi : i + 1 < p.length,
                  p[i]'(by omega) = a ∧
                  p[i + 1]'hi = b ∧
                  S_D = (forwardImages M h p)[i]'(by rw [forwardImages_length]; omega) ∧
                  S_B = badTransStates M h a b ∧
                  S_D ≠ [] ∧
                  (forwardImages M h p)[i + 1]'(by rw [forwardImages_length]; exact hi) = [] ∧
                  (∀ j (hj : j ≤ i),
                    (forwardImages M h p)[j]'(by rw [forwardImages_length]; omega) ≠ [])
            | .spuriousBadSplit k a S_D S_B =>
                ∃ hk : k < p.length,
                  k = p.length - 1 ∧
                  p.getLast? = some a ∧
                  S_D = (forwardImages M h p)[k]'(by rw [forwardImages_length]; exact hk) ∧
                  S_B = badStatesInBlock M Bad h a ∧
                  S_D ≠ [] ∧
                  S_B ≠ [] ∧
                  (∀ s, s ∈ S_D → Bad s = false) ∧
                  (∀ s, s ∈ S_D → h s = a) ∧
                  (∀ s, s ∈ S_B → h s = a ∧ Bad s = true)
            | .invalidTrace => False) →
            (match checkCounterexampleAux M Bad h (idx + 1) nextBlock
                (postInBlock M h curLayer nextBlock) (curLayer :: revLayers) rest' with
            | .real τ =>
                IsConcretization M h fullPath τ ∧ ∃ s, τ.getLast? = some s ∧ Bad s = true
            | .spuriousTransition i a b S_D S_B =>
                ∃ hi : i + 1 < fullPath.length,
                  fullPath[i]'(by omega) = a ∧
                  fullPath[i + 1]'hi = b ∧
                  S_D = (forwardImages M h fullPath)[i]'(by rw [forwardImages_length]; omega) ∧
                  S_B = badTransStates M h a b ∧
                  S_D ≠ [] ∧
                  (forwardImages M h fullPath)[i + 1]'(by rw [forwardImages_length]; exact hi) = [] ∧
                  (∀ j (hj : j ≤ i),
                    (forwardImages M h fullPath)[j]'(by rw [forwardImages_length]; omega) ≠ [])
            | .spuriousBadSplit k a S_D S_B =>
                ∃ hk : k < fullPath.length,
                  k = fullPath.length - 1 ∧
                  fullPath.getLast? = some a ∧
                  S_D = (forwardImages M h fullPath)[k]'(by rw [forwardImages_length]; exact hk) ∧
                  S_B = badStatesInBlock M Bad h a ∧
                  S_D ≠ [] ∧
                  S_B ≠ [] ∧
                  (∀ s, s ∈ S_D → Bad s = false) ∧
                  (∀ s, s ∈ S_D → h s = a) ∧
                  (∀ s, s ∈ S_B → h s = a ∧ Bad s = true)
            | .invalidTrace => False) := by
          rintro _ rfl h; exact h
        exact htr _ hfull_eq hres

/-- **Soundness & Completeness of `checkCounterexampleFeasible`:**
For any valid abstract counterexample `π` in `M_h`, `checkCounterexampleFeasible M Bad h π`
never returns `.invalidTrace` and produces either a verified concrete bad trace or a valid
disjoint nonempty `(S_D, S_B)` split. -/
theorem checkCounterexampleFeasible_spec {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) {π : List ℕ} (hcex : IsAbstractCounterexample M Bad h π) :
    match checkCounterexampleFeasible M Bad h π with
    | .real τ =>
        IsConcretization M h π τ ∧ ∃ s, τ.getLast? = some s ∧ Bad s = true
    | .spuriousTransition i a b S_D S_B =>
        ¬ IsRealCounterexample M Bad h π ∧
        ∃ hi : i + 1 < π.length,
          π[i]'(by omega) = a ∧
          π[i + 1]'hi = b ∧
          S_D = (forwardImages M h π)[i]'(by rw [forwardImages_length]; omega) ∧
          S_B = badTransStates M h a b ∧
          S_D ≠ [] ∧
          S_B ≠ [] ∧
          (∀ s, s ∈ S_D → h s = a) ∧
          (∀ s, s ∈ S_B → h s = a) ∧
          (∀ s, s ∈ S_D → s ∉ S_B) ∧
          (forwardImages M h π)[i + 1]'(by rw [forwardImages_length]; exact hi) = [] ∧
          (∀ j (hj : j ≤ i),
            (forwardImages M h π)[j]'(by rw [forwardImages_length]; omega) ≠ [])
    | .spuriousBadSplit k a S_D S_B =>
        ¬ IsRealCounterexample M Bad h π ∧
        ∃ hk : k < π.length,
          k = π.length - 1 ∧
          π.getLast? = some a ∧
          S_D = (forwardImages M h π)[k]'(by rw [forwardImages_length]; exact hk) ∧
          S_B = badStatesInBlock M Bad h a ∧
          S_D ≠ [] ∧
          S_B ≠ [] ∧
          (∀ s, s ∈ S_D → h s = a ∧ Bad s = false) ∧
          (∀ s, s ∈ S_B → h s = a ∧ Bad s = true) ∧
          (∀ s, s ∈ S_D → s ∉ S_B)
    | .invalidTrace => False := by
  cases π with
  | nil => exact False.elim hcex.1
  | cons a₀ rest =>
      rcases hcex.1.1 with ⟨s₀, hs₀a, hs₀init⟩
      have hs₀_ne : initInBlock M h a₀ ≠ [] :=
        List.ne_nil_of_mem ((mem_initInBlock_iff M h a₀ s₀).mpr ⟨hs₀a, hs₀init⟩)
      have hne_bool : (initInBlock M h a₀).isEmpty = false := by
        cases h0 : initInBlock M h a₀ with
        | nil => exact False.elim (hs₀_ne h0)
        | cons _ _ => rfl
      simp only [checkCounterexampleFeasible, hne_bool, Bool.false_eq_true, ↓reduceIte]
      have haux := checkCounterexampleAux_spec M Bad h rest 0 a₀ (initInBlock M h a₀) [] []
        rfl rfl hs₀_ne rfl (by intro k hk; simp at hk) hcex.2
        (by
          intro j hj
          have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
          subst hj0
          exact hs₀_ne)
        rfl
      simp only [List.reverse_nil, List.nil_append] at haux
      cases hres : checkCounterexampleAux M Bad h 0 a₀ (initInBlock M h a₀) [] rest with
      | real τ =>
          rw [hres] at haux; exact haux
      | invalidTrace =>
          rw [hres] at haux; exact haux
      | spuriousTransition i a b S_D S_B =>
          rw [hres] at haux
          rcases haux with ⟨hi, ha, hb, hSD, hSB, hSD_ne, hnext_nil, hmin⟩
          have hnot_real : ¬ IsRealCounterexample M Bad h (a₀ :: rest) := by
            rintro ⟨τ, hconc, _⟩
            have hlast_ne :=
              (last_forwardImage_nonempty_iff M h (List.cons_ne_nil a₀ rest)).mpr ⟨τ, hconc⟩
            have hlast_nil :=
              forwardImages_empty_of_le M h (i := i + 1) (j := (a₀ :: rest).length - 1)
                (by omega) (by simp) hnext_nil
            exact hlast_ne hlast_nil
          have hab_step : (existentialQuotient M.toKripke h).step a b := by
            have hstep := hcex.1.2.step_at i hi
            rwa [ha, hb] at hstep
          have hSB_ne : S_B ≠ [] := by
            rcases hab_step with ⟨u, v, hu, hv, huv⟩
            rw [hSB]
            exact List.ne_nil_of_mem ((mem_badTransStates_iff M h a b u).mpr ⟨hu, v, hv, huv⟩)
          have hSD_fiber : ∀ s, s ∈ S_D → h s = a := by
            intro s hs
            rw [hSD] at hs
            have hsf := forwardImages_subset_fiber M h (j := i) (by omega) hs
            rwa [ha] at hsf
          have hSB_fiber : ∀ s, s ∈ S_B → h s = a := by
            intro s hs
            rw [hSB] at hs
            exact ((mem_badTransStates_iff M h a b s).mp hs).1
          have hdisj : ∀ s, s ∈ S_D → s ∉ S_B := by
            intro s hsD hsB
            rw [hSB] at hsB
            rcases (mem_badTransStates_iff M h a b s).mp hsB with ⟨_, t, ht, hst⟩
            have ht_next : t ∈ (forwardImages M h (a₀ :: rest))[i + 1]'(by
                rw [forwardImages_length]; exact hi) := by
              rw [forwardImages_succ M h hi, hb, ← hSD]
              exact (mem_postInBlock_iff M h S_D b t).mpr ⟨ht, s, hsD, hst⟩
            rw [hnext_nil] at ht_next
            simp at ht_next
          exact ⟨hnot_real, hi, ha, hb, hSD, hSB, hSD_ne, hSB_ne,
            hSD_fiber, hSB_fiber, hdisj, hnext_nil, hmin⟩
      | spuriousBadSplit k a S_D S_B =>
          rw [hres] at haux
          rcases haux with ⟨hk_lt, hk, hlast, hSD_eq, hSB, hSD_ne, hSB_ne,
            hSD_nobad, hSD_fib, hSB_spec⟩
          have hnot_real : ¬ IsRealCounterexample M Bad h (a₀ :: rest) := by
            rintro ⟨τ, hconc, s, hs_last, hs_bad⟩
            have htake : (a₀ :: rest).take (k + 1) = a₀ :: rest := by
              have hle : k + 1 = (a₀ :: rest).length := by
                simp only [List.length_cons] at hk ⊢
                omega
              rw [hle, List.take_length]
            have hs_mem : s ∈ S_D := by
              rw [hSD_eq]
              apply (mem_forwardImages_iff M h (a₀ :: rest) k hk_lt s).mpr
              rw [htake]
              exact ⟨τ, hconc, hs_last⟩
            have hfalse := hSD_nobad s hs_mem
            rw [hs_bad] at hfalse
            exact Bool.noConfusion hfalse
          have hdisj : ∀ s, s ∈ S_D → s ∉ S_B := by
            intro s hsD hsB
            have h1 := hSD_nobad s hsD
            have h2 := (hSB_spec s hsB).2
            rw [h2] at h1
            exact Bool.noConfusion h1
          exact ⟨hnot_real, hk_lt, hk, hlast, hSD_eq, hSB, hSD_ne, hSB_ne,
            fun s hs => ⟨hSD_fib s hs, hSD_nobad s hs⟩, hSB_spec, hdisj⟩

/-! ## Section 3: Partition Refinement Operator & Spurious Counterexample Elimination -/

/-- Computes a strictly fresh abstract block identifier greater than every active block of `h`. -/
def freshBlockId {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) : ℕ :=
  (activeBlocks M h).foldr max 0 + 1

/-- Every element of a list `l : List ℕ` is bounded above by `l.foldr max 0`. -/
theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_max_left x _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right a _)

/-- `freshBlockId M h` never equals `h s` for any concrete state `s`. -/
theorem freshBlockId_ne {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (s : S) :
    h s ≠ freshBlockId M h := by
  have hmem : h s ∈ activeBlocks M h := (mem_activeBlocks_iff M h (h s)).mpr ⟨s, rfl⟩
  have hle : h s ≤ (activeBlocks M h).foldr max 0 := le_foldr_max hmem
  unfold freshBlockId
  omega

/-- `freshBlockId M h` does not belong to `activeBlocks M h`. -/
theorem freshBlockId_not_mem {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) :
    freshBlockId M h ∉ activeBlocks M h := by
  intro hmem
  rcases (mem_activeBlocks_iff M h _).mp hmem with ⟨s, hs⟩
  exact freshBlockId_ne M h s hs

/-- **Partition Refinement Operator (`refinePartition`):**
Splits block `targetBlock` of `h` into `keepSet` (which retains block ID `targetBlock`) and
`h⁻¹(targetBlock) \ keepSet` (which moves to the fresh block ID `freshBlockId M h`).
All states outside `targetBlock` keep their existing block ID unchanged. -/
def refinePartition {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) (targetBlock : ℕ) (keepSet : List S) : S → ℕ :=
  let newId := freshBlockId M h
  fun s => if h s = targetBlock ∧ s ∉ keepSet then newId else h s

/-- Projection map sending the refined block IDs back to the coarser partition `h`. -/
def refineProj {S AP : Type} (M : FinKripke S AP) (h : S → ℕ) (targetBlock : ℕ) : ℕ → ℕ :=
  let newId := freshBlockId M h
  fun a => if a = newId then targetBlock else a

/-- `refinePartition` strictly refines `h` (`Refines h' h`). -/
theorem refinePartition_refines {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) (targetBlock : ℕ) (keepSet : List S) :
    Refines (refinePartition M h targetBlock keepSet) h := by
  refine ⟨refineProj M h targetBlock, fun s => ?_⟩
  simp only [refinePartition, refineProj]
  split_ifs with h1 h2 h3
  · exact h1.1.symm
  · exact False.elim (h2 rfl)
  · exact False.elim (freshBlockId_ne M h s h3)
  · rfl

/-- Characterization of the retained fiber `h'⁻¹(targetBlock)`: when `keepSet ⊆ h⁻¹(targetBlock)`,
the refined fiber of `targetBlock` is exactly `keepSet`. -/
theorem refinePartition_target_fiber_iff {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) (targetBlock : ℕ) (keepSet : List S)
    (hsub : ∀ s, s ∈ keepSet → h s = targetBlock) (s : S) :
    refinePartition M h targetBlock keepSet s = targetBlock ↔ s ∈ keepSet := by
  simp only [refinePartition]
  split_ifs with hcond
  · constructor
    · intro hEq
      exact False.elim (freshBlockId_ne M h s (hcond.1.trans hEq.symm))
    · intro hmem
      exact False.elim (hcond.2 hmem)
  · constructor
    · intro hs
      by_contra hnot
      exact hcond ⟨hs, hnot⟩
    · intro hmem
      exact hsub s hmem

/-- Characterization of the newly created fiber `h'⁻¹(freshBlockId M h)`: it consists exactly
of `h⁻¹(targetBlock) \ keepSet`. -/
theorem refinePartition_fresh_fiber_iff {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) (targetBlock : ℕ) (keepSet : List S) (s : S) :
    refinePartition M h targetBlock keepSet s = freshBlockId M h ↔
      h s = targetBlock ∧ s ∉ keepSet := by
  simp only [refinePartition]
  split_ifs with hcond
  · exact ⟨fun _ => hcond, fun _ => rfl⟩
  · exact ⟨fun hEq => False.elim (freshBlockId_ne M h s hEq), fun h => False.elim (hcond h)⟩

/-- Any non-target block `b ≠ targetBlock` (other than `freshBlockId M h`) keeps its exact
concrete fiber unchanged. -/
theorem refinePartition_other_fiber_iff {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) (targetBlock : ℕ) (keepSet : List S)
    {b : ℕ} (hb_ne : b ≠ targetBlock) (hb_fresh : b ≠ freshBlockId M h) (s : S) :
    refinePartition M h targetBlock keepSet s = b ↔ h s = b := by
  simp only [refinePartition]
  split_ifs with hcond
  · exact ⟨fun hEq => False.elim (hb_fresh hEq.symm),
      fun hs => False.elim (hb_ne (hs.symm.trans hcond.1))⟩
  · rfl

/-- Exact set of active blocks after a proper split: `activeBlocks M h'` contains `freshBlockId M h`
and every block of `activeBlocks M h`, and nothing else. -/
theorem mem_activeBlocks_refinePartition_iff {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) (targetBlock : ℕ) (keepSet : List S)
    (hkeep : ∃ s, h s = targetBlock ∧ s ∈ keepSet)
    (hdrop : ∃ s, h s = targetBlock ∧ s ∉ keepSet) (a : ℕ) :
    a ∈ activeBlocks M (refinePartition M h targetBlock keepSet) ↔
      a = freshBlockId M h ∨ a ∈ activeBlocks M h := by
  rw [mem_activeBlocks_iff, mem_activeBlocks_iff]
  constructor
  · rintro ⟨s, hs⟩
    simp only [refinePartition] at hs
    split_ifs at hs with hcond
    · exact Or.inl hs.symm
    · exact Or.inr ⟨s, hs⟩
  · rintro (rfl | ⟨s, hs⟩)
    · rcases hdrop with ⟨s, hst, hsnot⟩
      exact ⟨s, (refinePartition_fresh_fiber_iff M h targetBlock keepSet s).mpr ⟨hst, hsnot⟩⟩
    · by_cases hEq : a = targetBlock
      · subst hEq
        rcases hkeep with ⟨u, hut, huin⟩
        refine ⟨u, ?_⟩
        simp only [refinePartition]
        split_ifs with hc
        · exact False.elim (hc.2 huin)
        · exact hut
      · refine ⟨s, ?_⟩
        simp only [refinePartition]
        split_ifs with hc
        · exact False.elim (hEq (hs.symm.trans hc.1))
        · exact hs

/-- **Exact Partition-Size Increase (`|A'| = |A| + 1`):**
Whenever `keepSet` splits `h⁻¹(targetBlock)` nontrivially (at least one state in `keepSet`
and at least one state outside `keepSet`), `refinePartition` increases `numBlocks` by
strictly `+1`. -/
theorem refinePartition_numBlocks_succ {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) (targetBlock : ℕ) (keepSet : List S)
    (hkeep : ∃ s, h s = targetBlock ∧ s ∈ keepSet)
    (hdrop : ∃ s, h s = targetBlock ∧ s ∉ keepSet) :
    numBlocks M (refinePartition M h targetBlock keepSet) = numBlocks M h + 1 := by
  set h' := refinePartition M h targetBlock keepSet
  have hperm : (activeBlocks M h').Perm (freshBlockId M h :: activeBlocks M h) := by
    refine (List.perm_ext_iff_of_nodup (activeBlocks_nodup M h') ?_).mpr ?_
    · exact List.nodup_cons.mpr ⟨freshBlockId_not_mem M h, activeBlocks_nodup M h⟩
    · intro a
      rw [List.mem_cons]
      exact mem_activeBlocks_refinePartition_iff M h targetBlock keepSet hkeep hdrop a
  calc numBlocks M h'
      = (activeBlocks M h').length := rfl
    _ = (freshBlockId M h :: activeBlocks M h).length := hperm.length_eq
    _ = numBlocks M h + 1 := rfl

/-- **Edge Elimination Theorem:**
Splitting `h⁻¹(a)` by `deadEnd` when `Post(deadEnd) ∩ h⁻¹(b) = ∅` and `b ≠ freshBlockId M h`
eliminates the abstract transition `(a, b)` from `M_{h'}` (even when `b = a`). -/
theorem refinePartition_eliminates_edge {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) (a b : ℕ) (deadEnd : List S)
    (hsub : ∀ s, s ∈ deadEnd → h s = a)
    (hb_fresh : b ≠ freshBlockId M h)
    (hempty : postInBlock M h deadEnd b = []) :
    ¬ (existentialQuotient M.toKripke (refinePartition M h a deadEnd)).step a b := by
  rintro ⟨s, t, hs, ht, hst⟩
  have hs_mem : s ∈ deadEnd :=
    (refinePartition_target_fiber_iff M h a deadEnd hsub s).mp hs
  have ht_h : h t = b := by
    simp only [refinePartition] at ht
    split_ifs at ht with hcond
    · exact False.elim (hb_fresh ht.symm)
    · exact ht
  have ht_post : t ∈ postInBlock M h deadEnd b :=
    (mem_postInBlock_iff M h deadEnd b t).mpr ⟨ht_h, s, hs_mem, hst⟩
  rw [hempty] at ht_post
  simp at ht_post

/-- **Bad-State Elimination Theorem (for final-block splits):**
Splitting `h⁻¹(a)` by `keepSet` when every state in `keepSet` has `Bad s = false` clears
`absBad` on block `a` in `M_{h'}`. -/
theorem refinePartition_eliminates_bad {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) (h : S → ℕ) (a : ℕ) (keepSet : List S)
    (hsub : ∀ s, s ∈ keepSet → h s = a)
    (hnobad : ∀ s, s ∈ keepSet → Bad s = false) :
    absBad M Bad (refinePartition M h a keepSet) a = false := by
  cases hb : absBad M Bad (refinePartition M h a keepSet) a with
  | false => rfl
  | true =>
      exfalso
      rcases (absBad_eq_true_iff M Bad _ a).mp hb with ⟨s, hs, hsbad⟩
      have hsmem : s ∈ keepSet :=
        (refinePartition_target_fiber_iff M h a keepSet hsub s).mp hs
      have hf := hnobad s hsmem
      rw [hsbad] at hf
      exact Bool.noConfusion hf

/-- **Spurious Trace Elimination Theorem (CGJLV 2000, Section 3):**
Whenever `checkTraceFeasible M h π = .spurious i a b S_D S_B` on a valid abstract trace `π`,
refining `h` by splitting `a` around `S_D` strictly refines `h`, increases the number of
partition blocks by `+1`, and eliminates `π` as a valid trace of `M_{h'}`! -/
theorem spurious_trace_eliminated {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) {π : List ℕ}
    (hπ : IsTrace (existentialQuotient M.toKripke h) π)
    {i a b : ℕ} {S_D S_B : List S}
    (hsp : checkTraceFeasible M h π = .spurious i a b S_D S_B) :
    let h' := refinePartition M h a S_D
    Refines h' h ∧
    numBlocks M h' = numBlocks M h + 1 ∧
    ¬ IsTrace (existentialQuotient M.toKripke h') π := by
  have hspec := checkTraceFeasible_spec M h hπ
  rw [hsp] at hspec
  rcases hspec with ⟨_, hi, ha, hb, hSD, hSB, hSD_ne, hSB_ne, hdisj, hnext_nil, _⟩
  have hSD_sub : ∀ s, s ∈ S_D → h s = a := by
    intro s hs
    rw [hSD] at hs
    have hsf := forwardImages_subset_fiber M h (j := i) (by omega) hs
    rwa [ha] at hsf
  have hkeep : ∃ s, h s = a ∧ s ∈ S_D := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S_D hSD_ne
    exact ⟨s, hSD_sub s hs, hs⟩
  have hdrop : ∃ s, h s = a ∧ s ∉ S_D := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S_B hSB_ne
    have hsa : h s = a := by
      rw [hSB] at hs
      exact ((mem_badTransStates_iff M h a b s).mp hs).1
    exact ⟨s, hsa, fun hsD => hdisj s hsD hs⟩
  have hb_fresh : b ≠ freshBlockId M h := by
    have hab : (existentialQuotient M.toKripke h).step a b := by
      have hpath : IsPath (existentialQuotient M.toKripke h) π := by
        cases π with
        | nil => exact False.elim hπ
        | cons _ _ => exact hπ.2
      have hst := hpath.step_at i hi
      rwa [ha, hb] at hst
    rcases hab with ⟨_, t, _, ht, _⟩
    rw [← ht]
    exact freshBlockId_ne M h t
  have hpost_empty : postInBlock M h S_D b = [] := by
    have hsucc := forwardImages_succ M h hi
    rw [← hSD, hb] at hsucc
    rw [← hsucc]
    exact hnext_nil
  refine ⟨refinePartition_refines M h a S_D,
    refinePartition_numBlocks_succ M h a S_D hkeep hdrop, ?_⟩
  intro htrace'
  have hstep' : (existentialQuotient M.toKripke (refinePartition M h a S_D)).step a b := by
    have hpath' : IsPath (existentialQuotient M.toKripke (refinePartition M h a S_D)) π := by
      cases π with
      | nil => exact False.elim htrace'
      | cons _ _ => exact htrace'.2
    have hst := hpath'.step_at i hi
    rwa [ha, hb] at hst
  exact refinePartition_eliminates_edge M h a b S_D hSD_sub hb_fresh hpost_empty hstep'

/-- **Full Spurious Counterexample Elimination Theorem:**
Whenever `checkCounterexampleFeasible M Bad h π` finds either a spurious transition split or
a spurious final-block bad-state split, `refinePartition M h a S_D` strictly refines `h`,
increases `numBlocks` by `+1`, and eliminates `π` as a valid abstract counterexample in `M_{h'}`. -/
theorem spurious_counterexample_eliminated {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) (h : S → ℕ) {π : List ℕ}
    (hcex : IsAbstractCounterexample M Bad h π) :
    match checkCounterexampleFeasible M Bad h π with
    | .real τ =>
        IsConcretization M h π τ ∧ ∃ s, τ.getLast? = some s ∧ Bad s = true
    | .spuriousTransition _ a _ S_D _ =>
        let h' := refinePartition M h a S_D
        Refines h' h ∧
        numBlocks M h' = numBlocks M h + 1 ∧
        ¬ IsAbstractCounterexample M Bad h' π
    | .spuriousBadSplit _ a S_D _ =>
        let h' := refinePartition M h a S_D
        Refines h' h ∧
        numBlocks M h' = numBlocks M h + 1 ∧
        ¬ IsAbstractCounterexample M Bad h' π
    | .invalidTrace => False := by
  have hspec := checkCounterexampleFeasible_spec M Bad h hcex
  cases hres : checkCounterexampleFeasible M Bad h π with
  | real τ =>
      rw [hres] at hspec; exact hspec
  | invalidTrace =>
      rw [hres] at hspec; exact hspec
  | spuriousTransition i a b S_D S_B =>
      rw [hres] at hspec
      rcases hspec with ⟨_, hi, ha, hb, hSD, hSB, hSD_ne, hSB_ne,
        hSD_fib, hSB_fib, hdisj, hnext_nil, _⟩
      have hkeep : ∃ s, h s = a ∧ s ∈ S_D := by
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S_D hSD_ne
        exact ⟨s, hSD_fib s hs, hs⟩
      have hdrop : ∃ s, h s = a ∧ s ∉ S_D := by
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S_B hSB_ne
        exact ⟨s, hSB_fib s hs, fun hsD => hdisj s hsD hs⟩
      have hb_fresh : b ≠ freshBlockId M h := by
        have hab : (existentialQuotient M.toKripke h).step a b := by
          have hpath : IsPath (existentialQuotient M.toKripke h) π := by
            cases π with
            | nil => exact False.elim hcex.1
            | cons _ _ => exact hcex.1.2
          have hst := hpath.step_at i hi
          rwa [ha, hb] at hst
        rcases hab with ⟨_, t, _, ht, _⟩
        rw [← ht]
        exact freshBlockId_ne M h t
      have hpost_empty : postInBlock M h S_D b = [] := by
        have hsucc := forwardImages_succ M h hi
        rw [← hSD, hb] at hsucc
        rw [← hsucc]
        exact hnext_nil
      refine ⟨refinePartition_refines M h a S_D,
        refinePartition_numBlocks_succ M h a S_D hkeep hdrop, ?_⟩
      intro hcex'
      have hpath' : IsPath (existentialQuotient M.toKripke (refinePartition M h a S_D)) π := by
        cases π with
        | nil => exact False.elim hcex'.1
        | cons _ _ => exact hcex'.1.2
      have hstep' : (existentialQuotient M.toKripke (refinePartition M h a S_D)).step a b := by
        have hst := hpath'.step_at i hi
        rwa [ha, hb] at hst
      exact refinePartition_eliminates_edge M h a b S_D hSD_fib hb_fresh hpost_empty hstep'
  | spuriousBadSplit k a S_D S_B =>
      rw [hres] at hspec
      rcases hspec with ⟨_, _, _, hlast, _, _, hSD_ne, hSB_ne, hSD_spec, hSB_spec, hdisj⟩
      have hkeep : ∃ s, h s = a ∧ s ∈ S_D := by
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S_D hSD_ne
        exact ⟨s, (hSD_spec s hs).1, hs⟩
      have hdrop : ∃ s, h s = a ∧ s ∉ S_D := by
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S_B hSB_ne
        exact ⟨s, (hSB_spec s hs).1, fun hsD => hdisj s hsD hs⟩
      refine ⟨refinePartition_refines M h a S_D,
        refinePartition_numBlocks_succ M h a S_D hkeep hdrop, ?_⟩
      intro hcex'
      rcases hcex'.2 with ⟨a', ha'_last, ha'_bad⟩
      rw [hlast, Option.some.injEq] at ha'_last
      subst ha'_last
      have hfalse := refinePartition_eliminates_bad M Bad h a S_D
        (fun s hs => (hSD_spec s hs).1) (fun s hs => (hSD_spec s hs).2)
      rw [ha'_bad] at hfalse
      exact Bool.noConfusion hfalse

/-- When `h` respects `Bad`, `checkCounterexampleFeasible` never produces `.spuriousBadSplit`
on any valid abstract counterexample (only `.real` or `.spuriousTransition`). -/
theorem checkCounterexampleFeasible_respectsBad_no_badSplit {S AP : Type}
    (M : FinKripke S AP) (Bad : S → Bool) (h : S → ℕ)
    (hresp : RespectsBad h (fun s => Bad s = true))
    {π : List ℕ} (hcex : IsAbstractCounterexample M Bad h π)
    (k a : ℕ) (S_D S_B : List S) :
    checkCounterexampleFeasible M Bad h π ≠ .spuriousBadSplit k a S_D S_B := by
  intro heq
  have hspec := checkCounterexampleFeasible_spec M Bad h hcex
  rw [heq] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, hSD_ne, hSB_ne, hSD_spec, hSB_spec, _⟩
  obtain ⟨sd, hsd⟩ := List.exists_mem_of_ne_nil S_D hSD_ne
  obtain ⟨sb, hsb⟩ := List.exists_mem_of_ne_nil S_B hSB_ne
  have h1 := hSD_spec sd hsd
  have h2 := hSB_spec sb hsb
  have hbad_sd : Bad sd = true := (hresp sb sd (h2.1.trans h1.1.symm)).mp h2.2
  rw [hbad_sd] at h1
  exact Bool.noConfusion h1.2

/-- **Failure-Index Descent on Lifted Paths (CGJLV 2000):**
Suppose `π` is a spurious trace failing at index `i` where block `a = π[i]` does not recur
earlier in `π` (e.g., any simple BFS path). Let `h' := refinePartition M h a S_D` and
`proj := refineProj M h a`. Then for ANY abstract trace `π'` in `M_{h'}` projecting onto `π`
(`π'.map proj = π`):
1. `π'[i] = freshBlockId M h` (it cannot stay in block `a`),
2. `i > 0` (so when `i = 0`, NO lift exists at all in `M_{h'}`),
3. `(forwardImages M h' π')[i] = []` (the failure index strictly decreases below `i`, so `π'`
   remains spurious). -/
theorem spurious_lift_failure_descent {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (h : S → ℕ) {π π' : List ℕ}
    (hπ : IsTrace (existentialQuotient M.toKripke h) π)
    {i a b : ℕ} {S_D S_B : List S}
    (hsp : checkTraceFeasible M h π = .spurious i a b S_D S_B)
    (hprefix_fresh : ∀ (j : ℕ) (hj : j < π.length), j < i → π[j]'hj ≠ a)
    (hπ' : IsTrace (existentialQuotient M.toKripke (refinePartition M h a S_D)) π')
    (hlift : π'.map (refineProj M h a) = π) :
    ∃ hi' : i < π'.length,
      π'[i]'hi' = freshBlockId M h ∧
      0 < i ∧
      (forwardImages M (refinePartition M h a S_D) π')[i]'(by
        rw [forwardImages_length]; exact hi') = [] ∧
      ¬ IsRealPath M (refinePartition M h a S_D) π' := by
  set h' := refinePartition M h a S_D
  set proj := refineProj M h a
  have hspec := checkTraceFeasible_spec M h hπ
  rw [hsp] at hspec
  rcases hspec with ⟨_, hi, ha, hb, hSD, _, _, _, _, hnext_nil, _⟩
  have hlen : π'.length = π.length := by
    have := congrArg List.length hlift
    simpa using this
  have hi' : i < π'.length := by omega
  have hi1' : i + 1 < π'.length := by omega
  have hSD_sub : ∀ s, s ∈ S_D → h s = a := by
    intro s hs
    rw [hSD] at hs
    have hsf := forwardImages_subset_fiber M h (j := i) (by omega) hs
    rwa [ha] at hsf
  have hproj_at : ∀ j (hj : j < π'.length), proj (π'[j]'hj) = π[j]'(by omega) := by
    intro j hj
    have hget : (π'.map proj)[j]'(by simp [hj]) = π[j]'(by omega) := by
      simp [hlift]
    simpa [List.getElem_map] using hget
  have hpi_fresh : π'[i]'hi' = freshBlockId M h := by
    have hpi_proj : proj (π'[i]'hi') = a := by
      rw [hproj_at i hi', ha]
    have hcases : π'[i]'hi' = freshBlockId M h ∨ π'[i]'hi' = a := by
      simp only [proj, refineProj] at hpi_proj
      split_ifs at hpi_proj with hc
      · exact Or.inl hc
      · exact Or.inr hpi_proj
    rcases hcases with hfresh | hstay
    · exact hfresh
    · exfalso
      have hpath' : IsPath (existentialQuotient M.toKripke h') π' := by
        cases π' with
        | nil => exact False.elim hπ'
        | cons _ _ => exact hπ'.2
      have hstep' := hpath'.step_at i hi1'
      rw [hstay] at hstep'
      rcases hstep' with ⟨s, t, hs, ht, hst⟩
      have hs_mem : s ∈ S_D :=
        (refinePartition_target_fiber_iff M h a S_D hSD_sub s).mp hs
      have hht : h t = b := by
        have hproj_t : proj (h' t) = h t := by
          simp only [proj, h', refinePartition, refineProj]
          split_ifs with h1 h2 h3
          · exact h1.1.symm
          · exact False.elim (h2 rfl)
          · exact False.elim (freshBlockId_ne M h t h3)
          · rfl
        rw [← hproj_t, ht, hproj_at (i + 1) hi1', hb]
      have ht_post : t ∈ postInBlock M h S_D b :=
        (mem_postInBlock_iff M h S_D b t).mpr ⟨hht, s, hs_mem, hst⟩
      have hsucc := forwardImages_succ M h hi
      rw [← hSD, hb] at hsucc
      rw [← hsucc, hnext_nil] at ht_post
      simp at ht_post
  have hbefore_eq : ∀ j (hj : j < i), π'[j]'(by omega) = π[j]'(by omega) := by
    intro j hj
    have hneq : π[j]'(by omega) ≠ a := hprefix_fresh j (by omega) hj
    have hp := hproj_at j (by omega)
    simp only [proj, refineProj] at hp
    split_ifs at hp with hc
    · exact False.elim (hneq hp.symm)
    · exact hp
  have hlayer_eq : ∀ j (hj : j < i),
      (forwardImages M h' π')[j]'(by rw [forwardImages_length]; omega) =
        (forwardImages M h π)[j]'(by rw [forwardImages_length]; omega) := by
    intro j
    induction j with
    | zero =>
        intro hj
        rw [forwardImages_zero M h' (by omega), forwardImages_zero M h (by omega),
          hbefore_eq 0 hj]
        have hne_a : π[0]'(by omega) ≠ a := hprefix_fresh 0 (by omega) hj
        have hne_fr : π[0]'(by omega) ≠ freshBlockId M h := by
          cases π with
          | nil => exact False.elim hπ
          | cons a₀ rest =>
              rcases hπ.1 with ⟨s₀, hs₀, _⟩
              change a₀ ≠ freshBlockId M h
              rw [← hs₀]
              exact freshBlockId_ne M h s₀
        unfold initInBlock
        congr 1
        funext s
        have hiff := refinePartition_other_fiber_iff M h a S_D hne_a hne_fr s
        by_cases hs : h s = π[0]'(by omega)
        · have hs' : h' s = π[0]'(by omega) := hiff.mpr hs
          simp [hs, hs']
        · have hs' : h' s ≠ π[0]'(by omega) := fun h1 => hs (hiff.mp h1)
          simp [hs, hs']
    | succ j' ih =>
        intro hj
        rw [forwardImages_succ M h' (by omega), forwardImages_succ M h (by omega),
          ih (by omega), hbefore_eq (j' + 1) hj]
        have hne_a : π[j' + 1]'(by omega) ≠ a := hprefix_fresh (j' + 1) (by omega) hj
        have hne_fr : π[j' + 1]'(by omega) ≠ freshBlockId M h := by
          have hpath : IsPath (existentialQuotient M.toKripke h) π := by
            cases π with
            | nil => exact False.elim hπ
            | cons _ _ => exact hπ.2
          rcases hpath.step_at j' (by omega) with ⟨_, t, _, ht, _⟩
          rw [← ht]
          exact freshBlockId_ne M h t
        unfold postInBlock
        congr 1
        funext t
        have hiff := refinePartition_other_fiber_iff M h a S_D hne_a hne_fr t
        by_cases ht : h t = π[j' + 1]'(by omega)
        · have ht' : h' t = π[j' + 1]'(by omega) := hiff.mpr ht
          simp [ht, ht']
        · have ht' : h' t ≠ π[j' + 1]'(by omega) := fun h1 => ht (hiff.mp h1)
          simp [ht, ht']
  have hi_pos : 0 < i := by
    cases i with
    | zero =>
        exfalso
        cases π' with
        | nil => exact False.elim hπ'
        | cons a₀' rest' =>
            rcases hπ'.1 with ⟨s₀, hs₀, hs₀init⟩
            have h0 : a₀' = freshBlockId M h := by simpa using hpi_fresh
            have hs₀_fresh : h' s₀ = freshBlockId M h := hs₀.trans h0
            have hcond := (refinePartition_fresh_fiber_iff M h a S_D s₀).mp hs₀_fresh
            have hs₀_in : s₀ ∈ S_D := by
              rw [hSD, forwardImages_zero M h (by omega), ha]
              exact (mem_initInBlock_iff M h a s₀).mpr ⟨hcond.1, hs₀init⟩
            exact hcond.2 hs₀_in
    | succ k => exact Nat.succ_pos k
  have hempty_i :
      (forwardImages M h' π')[i]'(by rw [forwardImages_length]; exact hi') = [] := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi_pos)
    have hk_lt : k < k + 1 := Nat.lt_succ_self k
    have hstep_i := forwardImages_succ M h' (j := k) hi'
    have hprev := hlayer_eq k hk_lt
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    rw [hstep_i, hpi_fresh, hprev] at ht
    rcases (mem_postInBlock_iff M h' _ _ t).mp ht with ⟨ht_fresh, s, hs_mem, hst⟩
    have ht_cond := (refinePartition_fresh_fiber_iff M h a S_D t).mp ht_fresh
    have ht_in_SD : t ∈ S_D := by
      rw [hSD, forwardImages_succ M h (j := k) (by omega), ha]
      exact (mem_postInBlock_iff M h _ a t).mpr ⟨ht_cond.1, s, hs_mem, hst⟩
    exact ht_cond.2 ht_in_SD
  have hnot_real : ¬ IsRealPath M h' π' := by
    intro hreal
    have hlast_ne :=
      (last_forwardImage_nonempty_iff M h' hπ'.ne_nil).mpr hreal
    have hlast_nil :=
      forwardImages_empty_of_le M h' (i := i) (j := π'.length - 1)
        (by omega) (by omega) hempty_i
    exact hlast_ne hlast_nil
  exact ⟨hi', hpi_fresh, hi_pos, hempty_i, hnot_real⟩

end PNP.CGJLV00SpuriousTraceAndSplitCore

