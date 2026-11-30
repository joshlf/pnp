/-
Copyright (c) 2026 PNP Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh L. Freidman
-/

import PNP.ImplicationalNaturalDeductionCore
import PNP.IntuitionisticFregeAndExtCore
import PNP.BoundedDepthFregeAndInterpolation

/-!
# Disjunction-Free Monotone Interpolation & `Π`-Closure Circuits

This module implements Jerabek's `O(t^3)` monotone circuit `Π`-closure construction and
Aczel `P`-slash realizability soundness for dag-like intuitionistic natural deduction
(`NM_→` and `NM-IPC`), yielding:

* **Generic `O(t^3)` `Π`-Closure Circuit (`clPiCircuit`):** compiles `t`-round rule closure over
  an `O(t)` universe into a well-formed negation-free `MonotoneCircuit` of at most
  `4 * (t + 1)^3 + 4` binary monotone gates.
* **Aczel `P`-Slash Soundness (`nmImp_slash_sound`, `nmIPC_slash_sound`):** sound under arbitrary
  `Π`-closed predicates `P` with designated unslashed atom `u` (`∤ u`) for `NM_→` and `⊥` for `NM-IPC`.
* **Disjunction-Free Feasible Disjunction (`nmIPC_feasible_disjunction`, `nmImp_feasible_disjunction`):**
  from a `t`-line proof of `α₀ ∨ α₁` (or `((α₀ → u) → (α₁ → u) → u)` with `u` fresh),
  constructively extracts an `O(t^2)`-line `NM-IPC` proof of one disjunct and its Kripke validity.
* **Disjunction-Free Feasible Monotone Interpolation:** for `NM_→`, `IPC_→`, `NM-IPC`,
  `IPC-Frege`, and `IPC-EF`, any `t`-line proof of a split disjunction yields an `O(t^3)`-gate
  `MonotoneCircuit` interpolating the two halves.

## Main References

* Pavel Hrubes (2007), "A lower bound for intuitionistic logic", *APAL* 146(1), 72–90.
* Emil Jerabek (2009), "Substitution formulas and lengths of proofs", *APAL* 160(1), 116–129.
* Emil Jerabek (2025), "Lower bounds for implicational logic", *BSL* / arXiv:2303.15090.
-/

set_option autoImplicit false

namespace PNP.IntuitionisticFrege

open PNP.BoundedDepthFregeAndInterpolation
open PNP.FiniteSearch

/-!
## 1. Generic `Π`-Closure (`clPi`) and Monotone Gate Builder
-/

/-- A single inference rule `hyps / conc` extracted from a line of a natural deduction DAG. -/
structure ClPiRule (α : Type) where
  conc : α
  hyps : List α
  deriving DecidableEq, Repr

/-- Convert an `NMImpDAG` derivation trace to its list of `ClPiRule ImpForm` rules. -/
def nmImpRules {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal) : List (ClPiRule ImpForm) :=
  (nmRun [] π.steps).map (fun nd => ⟨nd.1, nd.2⟩)

/-- Convert an `NMIPCDAG` derivation trace to its list of `ClPiRule IPCForm` rules. -/
def nmIPCRules {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal) : List (ClPiRule IPCForm) :=
  (nmIPCRun [] π.steps).map (fun nd => ⟨nd.1, nd.2⟩)

/-- Length of `nmImpRules π` equals `π.lines`. -/
theorem nmImpRules_length {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal) :
    (nmImpRules π).length = π.lines := by
  simp [nmImpRules, nmRun_length, NMImpDAG.lines]

/-- Length of `nmIPCRules π` equals `π.lines`. -/
theorem nmIPCRules_length {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal) :
    (nmIPCRules π).length = π.lines := by
  simp [nmIPCRules, nmIPCRun_length, NMIPCDAG.lines]

/-- Every hypothesis occurring in `nmImpRules π` is the conclusion of some rule in `nmImpRules π`. -/
theorem nmImpRules_hyps_in_concs {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal) :
    ∀ r ∈ nmImpRules π, ∀ θ ∈ r.hyps, θ ∈ (nmImpRules π).map ClPiRule.conc := by
  intro r hr θ hθ
  rw [nmImpRules, List.mem_map] at hr
  obtain ⟨nd, hnd, rfl⟩ := hr
  have hsub := nmRun_hyps_sub_formulas π.steps [] (fun _ h => by cases h) π.valid nd hnd θ hθ
  obtain ⟨nd', hnd', hconc⟩ := hsub
  rw [List.mem_map]
  exact ⟨⟨nd'.1, nd'.2⟩, List.mem_map.mpr ⟨nd', hnd', rfl⟩, hconc⟩

/-- Every hypothesis occurring in `nmIPCRules π` is the conclusion of some rule in `nmIPCRules π`. -/
theorem nmIPCRules_hyps_in_concs {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal) :
    ∀ r ∈ nmIPCRules π, ∀ θ ∈ r.hyps, θ ∈ (nmIPCRules π).map ClPiRule.conc := by
  intro r hr θ hθ
  rw [nmIPCRules, List.mem_map] at hr
  obtain ⟨nd, hnd, rfl⟩ := hr
  have hsub := nmIPCRun_hyps_sub_formulas π.steps [] (fun _ h => by cases h) π.valid nd hnd θ hθ
  obtain ⟨nd', hnd', hconc⟩ := hsub
  rw [List.mem_map]
  exact ⟨⟨nd'.1, nd'.2⟩, List.mem_map.mpr ⟨nd', hnd', rfl⟩, hconc⟩

/-- Boolean check whether `φ` lies in `P₀` or is the conclusion of an active rule in `act`. -/
def clPiInSet {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) (act : List Bool) (φ : α) : Bool :=
  P₀ φ || (List.range rules.length).any (fun v =>
    match rules[v]? with
    | some r => act.getD v false && decide (r.conc = φ)
    | none => false)

/-- One round of `clPi`: preserve active rules and activate any rule whose hypotheses
all lie in the current `clPiInSet`. -/
def clPiStep {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) (act : List Bool) : List Bool :=
  (List.range rules.length).map (fun v =>
    match rules[v]? with
    | some r => act.getD v false || r.hyps.all (fun θ => clPiInSet rules P₀ act θ)
    | none => false)

/-- Iterated `clPiStep` starting from the all-`false` activity vector. -/
def clPiIter {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) : Nat → List Bool
  | 0 => List.replicate rules.length false
  | k + 1 => clPiStep rules P₀ (clPiIter rules P₀ k)

/-- Final Boolean activity vector after `rules.length` rounds of `clPiStep` starting from all-`false`. -/
def clPiActive {α : Type} [DecidableEq α] (rules : List (ClPiRule α)) (P₀ : α → Bool) : List Bool :=
  clPiIter rules P₀ rules.length

/-- Membership predicate for the `t`-round `Π`-closure `cl_Π(P₀)`. -/
def clPiMem {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) (φ : α) : Bool :=
  clPiInSet rules P₀ (clPiActive rules P₀) φ

private theorem clPiStep_length {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) (act : List Bool) :
    (clPiStep rules P₀ act).length = rules.length := by
  simp [clPiStep]

private theorem clPiIterate_length {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) :
    ∀ k : Nat, (clPiIter rules P₀ k).length = rules.length
  | 0 => by simp [clPiIter]
  | k + 1 => by simp only [clPiIter]; exact clPiStep_length rules P₀ _

private theorem clPiStep_mono_act {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) (act : List Bool) (v : Nat) (hv : v < rules.length)
    (hact : act.getD v false = true) :
    (clPiStep rules P₀ act).getD v false = true := by
  simp only [clPiStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some]
  have hsome : ∃ r, rules[v]? = some r := ⟨rules[v], List.getElem?_eq_getElem hv⟩
  obtain ⟨r, hr⟩ := hsome
  rw [hr]
  simp only [Option.getD_some]
  rw [List.getD_eq_getElem?_getD] at hact
  rw [hact, Bool.true_or]

private theorem clPiInSet_mono_act {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) {act₁ act₂ : List Bool}
    (hle : ∀ v < rules.length, act₁.getD v false = true → act₂.getD v false = true)
    (φ : α) (h : clPiInSet rules P₀ act₁ φ = true) :
    clPiInSet rules P₀ act₂ φ = true := by
  simp only [clPiInSet, Bool.or_eq_true, List.any_eq_true, List.mem_range] at h ⊢
  rcases h with h0 | ⟨v, hv, hmatch⟩
  · exact Or.inl h0
  · refine Or.inr ⟨v, hv, ?_⟩
    rw [List.getElem?_eq_getElem hv] at hmatch ⊢
    simp only [Bool.and_eq_true] at hmatch ⊢
    exact ⟨hle v hv hmatch.1, hmatch.2⟩

private theorem clPiStep_mono_input {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    {P₁ P₂ : α → Bool} (hP : ∀ θ, P₁ θ = true → P₂ θ = true)
    {act₁ act₂ : List Bool}
    (hle : ∀ v < rules.length, act₁.getD v false = true → act₂.getD v false = true) :
    ∀ v < rules.length, (clPiStep rules P₁ act₁).getD v false = true →
      (clPiStep rules P₂ act₂).getD v false = true := by
  intro v hv hstep
  simp only [clPiStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some, Option.getD_some,
    List.getElem?_eq_getElem hv] at hstep ⊢
  simp only [Bool.or_eq_true, List.all_eq_true] at hstep ⊢
  rcases hstep with hcur | hhyps
  · exact Or.inl (hle v hv (by rw [List.getD_eq_getElem?_getD]; exact hcur))
  · refine Or.inr (fun θ hθ => ?_)
    have h1 := hhyps θ hθ
    simp only [clPiInSet, Bool.or_eq_true, List.any_eq_true, List.mem_range] at h1 ⊢
    rcases h1 with hp | ⟨u, hu, hm⟩
    · exact Or.inl (hP θ hp)
    · refine Or.inr ⟨u, hu, ?_⟩
      rw [List.getElem?_eq_getElem hu] at hm ⊢
      simp only [Bool.and_eq_true] at hm ⊢
      exact ⟨hle u hu hm.1, hm.2⟩

private theorem clPiActive_mono_input {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    {P₁ P₂ : α → Bool} (hP : ∀ θ, P₁ θ = true → P₂ θ = true) :
    ∀ k : Nat, ∀ v < rules.length,
      (clPiIter rules P₁ k).getD v false = true →
      (clPiIter rules P₂ k).getD v false = true
  | 0, _, _, h => by simp [clPiIter] at h
  | k + 1, v, hv, h => by
      dsimp only [clPiIter] at h ⊢
      exact clPiStep_mono_input rules hP (clPiActive_mono_input rules hP k) v hv h

/-- Monotonicity of `clPiMem` in the base set `P₀`. -/
theorem clPiMem_mono {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    {P₁ P₂ : α → Bool} (hP : ∀ θ, P₁ θ = true → P₂ θ = true)
    (φ : α) (h : clPiMem rules P₁ φ = true) :
    clPiMem rules P₂ φ = true := by
  simp only [clPiMem, clPiInSet, Bool.or_eq_true, List.any_eq_true, List.mem_range] at h ⊢
  rcases h with h0 | ⟨v, hv, hm⟩
  · exact Or.inl (hP φ h0)
  · refine Or.inr ⟨v, hv, ?_⟩
    rw [List.getElem?_eq_getElem hv] at hm ⊢
    simp only [Bool.and_eq_true] at hm ⊢
    exact ⟨clPiActive_mono_input rules hP rules.length v hv hm.1, hm.2⟩

private def boolCountTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + boolCountTrue bs

private theorem boolCountTrue_le_length : ∀ bs : List Bool, boolCountTrue bs ≤ bs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
      have ih := boolCountTrue_le_length bs
      cases b <;> simp [boolCountTrue] <;> omega

private theorem boolCountTrue_eq_length_all_true :
    ∀ (bs : List Bool), boolCountTrue bs = bs.length →
      ∀ i < bs.length, bs.getD i false = true
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | b :: bs, hc, i, hi => by
      have ih_len := boolCountTrue_le_length bs
      cases b with
      | false =>
          simp only [boolCountTrue, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            List.length_cons] at hc
          omega
      | true =>
          simp only [boolCountTrue, ↓reduceIte, List.length_cons] at hc
          cases i with
          | zero => simp
          | succ j =>
              simp only [List.length_cons] at hi
              exact boolCountTrue_eq_length_all_true bs (by omega) j (by omega)

private theorem boolCountTrue_le_of_mono :
    ∀ (bs₁ bs₂ : List Bool), bs₁.length = bs₂.length →
      (∀ i < bs₁.length, bs₁.getD i false = true → bs₂.getD i false = true) →
      boolCountTrue bs₁ ≤ boolCountTrue bs₂
  | [], [], _, _ => Nat.le_refl 0
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | b₁ :: bs₁, b₂ :: bs₂, hlen, hle => by
      simp only [List.length_cons] at hlen
      have ih := boolCountTrue_le_of_mono bs₁ bs₂ (by omega) (fun j hj h => by
        exact hle (j + 1) (by simp only [List.length_cons]; omega) h)
      have h0 : b₁ = true → b₂ = true := hle 0 (by simp)
      cases b₁ <;> cases b₂
      all_goals simp [boolCountTrue] at h0 ⊢
      all_goals omega

private theorem boolCountTrue_lt_of_strict :
    ∀ (bs₁ bs₂ : List Bool), bs₁.length = bs₂.length →
      (∀ i < bs₁.length, bs₁.getD i false = true → bs₂.getD i false = true) →
      bs₁ ≠ bs₂ →
      boolCountTrue bs₁ + 1 ≤ boolCountTrue bs₂
  | [], [], _, _, hne => False.elim (hne rfl)
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | b₁ :: bs₁, b₂ :: bs₂, hlen, hle, hne => by
      simp only [List.length_cons] at hlen
      have htail : ∀ j < bs₁.length, bs₁.getD j false = true → bs₂.getD j false = true :=
        fun j hj h => hle (j + 1) (by simp only [List.length_cons]; omega) h
      have h0 : b₁ = true → b₂ = true := hle 0 (by simp)
      by_cases hbeq : b₁ = b₂
      · subst hbeq
        have htail_ne : bs₁ ≠ bs₂ := fun h => hne (congrArg _ h)
        have ih := boolCountTrue_lt_of_strict bs₁ bs₂ (by omega) htail htail_ne
        cases b₁ <;> simp [boolCountTrue] <;> omega
      · have ih := boolCountTrue_le_of_mono bs₁ bs₂ (by omega) htail
        cases b₁ <;> cases b₂
        · exact False.elim (hbeq rfl)
        · simp [boolCountTrue]; omega
        · exfalso; exact absurd (h0 rfl) (by decide)
        · exact False.elim (hbeq rfl)

private theorem list_bool_ext {bs₁ bs₂ : List Bool} (hlen : bs₁.length = bs₂.length)
    (h : ∀ i < bs₁.length, bs₁.getD i false = bs₂.getD i false) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil => cases bs₂ with | nil => rfl | cons => simp at hlen
  | cons x xs ih =>
      cases bs₂ with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons] at hlen
          have hxy : x = y := h 0 (by simp)
          subst hxy
          congr 1
          exact ih (by omega) (fun j hj => h (j + 1) (by simp only [List.length_cons]; omega))

private theorem clPiIterate_count_or_fixed {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) :
    ∀ k : Nat,
      clPiStep rules P₀ (clPiIter rules P₀ k) = clPiIter rules P₀ k ∨
      k ≤ boolCountTrue (clPiIter rules P₀ k)
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
      rcases clPiIterate_count_or_fixed rules P₀ k with hfix | hcnt
      · left
        have heq : clPiIter rules P₀ (k + 1) = clPiIter rules P₀ k := hfix
        rw [heq]; exact hfix
      · by_cases hstep : clPiStep rules P₀ (clPiIter rules P₀ k) = clPiIter rules P₀ k
        · left
          have heq : clPiIter rules P₀ (k + 1) = clPiIter rules P₀ k := hstep
          rw [heq]; exact hstep
        · by_cases hnext : clPiStep rules P₀ (clPiIter rules P₀ (k + 1)) = clPiIter rules P₀ (k + 1)
          · exact Or.inl hnext
          · right
            have hlen : (clPiIter rules P₀ k).length = (clPiIter rules P₀ (k + 1)).length := by
              rw [clPiIterate_length, clPiIterate_length]
            have hmono : ∀ v < (clPiIter rules P₀ k).length,
                (clPiIter rules P₀ k).getD v false = true →
                (clPiIter rules P₀ (k + 1)).getD v false = true := by
              intro v hv hget
              rw [clPiIterate_length] at hv
              exact clPiStep_mono_act rules P₀ (clPiIter rules P₀ k) v hv hget
            have hstrict := boolCountTrue_lt_of_strict (clPiIter rules P₀ k)
              (clPiIter rules P₀ (k + 1)) hlen hmono (fun heq => hstep heq.symm)
            omega

/-- Fixpoint property of `clPiActive`: another `clPiStep` leaves `clPiActive rules P₀` unchanged. -/
theorem clPiActive_fixed {α : Type} [DecidableEq α] (rules : List (ClPiRule α)) (P₀ : α → Bool) :
    clPiStep rules P₀ (clPiActive rules P₀) = clPiActive rules P₀ := by
  dsimp only [clPiActive]
  rcases clPiIterate_count_or_fixed rules P₀ rules.length with hfix | hcnt
  · exact hfix
  · have hlen := clPiIterate_length rules P₀ rules.length
    have hle := boolCountTrue_le_length (clPiIter rules P₀ rules.length)
    have heq : boolCountTrue (clPiIter rules P₀ rules.length) =
        (clPiIter rules P₀ rules.length).length := by omega
    have hall := boolCountTrue_eq_length_all_true _ heq
    apply list_bool_ext (by rw [clPiStep_length, hlen])
    intro v hv
    rw [clPiStep_length] at hv
    have hprev : (clPiIter rules P₀ rules.length).getD v false = true := hall v (by rw [hlen]; exact hv)
    have hnext := clPiStep_mono_act rules P₀ _ v hv hprev
    rw [hnext, hprev]

/-- Closure property of `clPiMem`: for any rule `r = rules[v]` (`v < rules.length`),
if every `θ ∈ r.hyps` is in `clPiMem rules P₀`, then `r.conc` is also in `clPiMem rules P₀`. -/
theorem clPiMem_closed {α : Type} [DecidableEq α] (rules : List (ClPiRule α)) (P₀ : α → Bool) :
    ∀ r ∈ rules, (∀ θ ∈ r.hyps, clPiMem rules P₀ θ = true) →
      clPiMem rules P₀ r.conc = true := by
  intro r hr hhyps
  obtain ⟨v, hv, hrv⟩ := List.mem_iff_getElem.mp hr
  have hact : (clPiActive rules P₀).getD v false = true := by
    rw [← clPiActive_fixed rules P₀]
    simp only [clPiStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hv, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hv, hrv, Bool.or_eq_true, List.all_eq_true]
    exact Or.inr hhyps
  simp only [clPiMem, clPiInSet, Bool.or_eq_true, List.any_eq_true, List.mem_range]
  refine Or.inr ⟨v, hv, ?_⟩
  rw [List.getElem?_eq_getElem hv, hrv]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hact, trivial⟩

/-- Soundness invariant propagation for `clPiMem`: any predicate `Inv` holding on `P₀`
and preserved by all rules in `rules` holds throughout `clPiMem rules P₀`. -/
theorem clPiMem_sound_prop {α : Type} [DecidableEq α] (rules : List (ClPiRule α)) (P₀ : α → Bool)
    (Inv : α → Prop)
    (hP₀ : ∀ θ, P₀ θ = true → Inv θ)
    (hrules : ∀ r ∈ rules, (∀ θ ∈ r.hyps, Inv θ) → Inv r.conc) :
    ∀ φ, clPiMem rules P₀ φ = true → Inv φ := by
  have hk : ∀ k : Nat, ∀ v : Nat, ∀ hv : v < rules.length,
      (clPiIter rules P₀ k).getD v false = true → Inv (rules[v]'hv).conc := by
    intro k
    induction k with
    | zero => intro v hv h; simp [clPiIter] at h
    | succ k ih =>
        intro v hv h
        dsimp only [clPiIter] at h
        simp only [clPiStep, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hv, Option.map_some, Option.getD_some,
          List.getElem?_eq_getElem hv, Bool.or_eq_true, List.all_eq_true] at h
        rcases h with hprev | hhyps
        · exact ih v hv (by rw [List.getD_eq_getElem?_getD]; exact hprev)
        · apply hrules rules[v] (List.getElem_mem hv)
          intro θ hθ
          have hin := hhyps θ hθ
          simp only [clPiInSet, Bool.or_eq_true, List.any_eq_true, List.mem_range] at hin
          rcases hin with hp | ⟨u, hu, hm⟩
          · exact hP₀ θ hp
          · rw [List.getElem?_eq_getElem hu] at hm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            rw [← hm.2]
            exact ih u hu hm.1
  intro φ hφ
  simp only [clPiMem, clPiInSet, Bool.or_eq_true, List.any_eq_true, List.mem_range] at hφ
  rcases hφ with hp | ⟨v, hv, hm⟩
  · exact hP₀ φ hp
  · rw [List.getElem?_eq_getElem hv] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    rw [← hm.2]
    exact hk rules.length v hv hm.1

/-!
## 2. Explicit `O(t^3)`-Gate `MonotoneCircuit` for `clPiMem`
-/

/-- Incremental well-formed monotone gate list builder. -/
private def MonoGatesWF {m : Nat} (gs : List (MonoGate m)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true

private theorem monoGatesWF_snoc {m : Nat} {gs : List (MonoGate m)} {g : MonoGate m}
    (hwf : MonoGatesWF gs) (hg : g.valid gs.length = true) : MonoGatesWF (gs ++ [g]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
  · rw [List.getElem_append_left hlt]; exact hwf i hlt
  · simp [hg]

private theorem monoWire_valid_append {m : Nat} (gs extra : List (MonoGate m)) {w : MonoWire m}
    (hw : w.valid gs.length = true) : w.valid (gs ++ extra).length = true :=
  MonoWire.valid_mono (by rw [List.length_append]; omega) hw

private def foldMonoRaw {m : Nat} (isOr : Bool) :
    List (MonoGate m) → List (MonoWire m) → List (MonoGate m) × MonoWire m
  | gs, [] => (gs, .const (!isOr))
  | gs, w :: ws =>
      let (gs1, w1) := foldMonoRaw isOr gs ws
      let g := if isOr then MonoGate.or w w1 else MonoGate.and w w1
      (gs1 ++ [g], .gate gs1.length)

private theorem foldMonoRaw_tail {m : Nat} (isOr : Bool) (gs : List (MonoGate m)) :
    ∀ ws : List (MonoWire m),
      (∃ tail, (foldMonoRaw isOr gs ws).1 = gs ++ tail) ∧
      (foldMonoRaw isOr gs ws).1.length ≤ gs.length + ws.length
  | [] => ⟨⟨[], (List.append_nil _).symm⟩, Nat.le_refl _⟩
  | w :: ws => by
      obtain ⟨⟨t1, ht1⟩, hlen1⟩ := foldMonoRaw_tail isOr gs ws
      dsimp only [foldMonoRaw]
      rw [ht1, List.append_assoc]
      refine ⟨⟨t1 ++ [if isOr then MonoGate.or w (foldMonoRaw isOr gs ws).2
          else MonoGate.and w (foldMonoRaw isOr gs ws).2], rfl⟩, ?_⟩
      rw [ht1, List.length_append] at hlen1
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem foldMonoRaw_wf {m : Nat} (isOr : Bool) (gs : List (MonoGate m)) :
    MonoGatesWF gs →
    ∀ ws : List (MonoWire m), (∀ w ∈ ws, w.valid gs.length = true) →
      MonoGatesWF (foldMonoRaw isOr gs ws).1 ∧
      (foldMonoRaw isOr gs ws).2.valid (foldMonoRaw isOr gs ws).1.length = true
  | hwf, [], _ => ⟨hwf, rfl⟩
  | hwf, w :: ws, hws => by
      have hw : w.valid gs.length = true := hws w List.mem_cons_self
      have ⟨hwf1, hw1⟩ :=
        foldMonoRaw_wf isOr gs hwf ws (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      obtain ⟨⟨t1, ht1⟩, _⟩ := foldMonoRaw_tail isOr gs ws
      have hwg : w.valid (foldMonoRaw isOr gs ws).1.length = true := by
        rw [ht1]; exact monoWire_valid_append gs t1 hw
      have hg_valid : (if isOr then MonoGate.or w (foldMonoRaw isOr gs ws).2
          else MonoGate.and w (foldMonoRaw isOr gs ws).2).valid (foldMonoRaw isOr gs ws).1.length = true := by
        cases isOr <;> simp [MonoGate.valid, hwg, hw1]
      refine ⟨monoGatesWF_snoc hwf1 hg_valid, ?_⟩
      simp [foldMonoRaw, MonoWire.valid, List.length_append]

private theorem foldMonoRaw_eval {m : Nat} (isOr : Bool) (gs : List (MonoGate m)) (a : Assignment m) :
    ∀ ws : List (MonoWire m), (∀ w ∈ ws, w.valid gs.length = true) →
      (foldMonoRaw isOr gs ws).2.eval a (evalMonoGates a (foldMonoRaw isOr gs ws).1 []) =
        if isOr then ws.any (fun w => w.eval a (evalMonoGates a gs []))
        else ws.all (fun w => w.eval a (evalMonoGates a gs []))
  | [], _ => by cases isOr <;> rfl
  | w :: ws, hws => by
      have hw : w.valid gs.length = true := hws w List.mem_cons_self
      have ih := foldMonoRaw_eval isOr gs a ws (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      obtain ⟨⟨t1, ht1⟩, _⟩ := foldMonoRaw_tail isOr gs ws
      have hw_eq : w.eval a (evalMonoGates a (foldMonoRaw isOr gs ws).1 []) =
          w.eval a (evalMonoGates a gs []) := by
        rw [ht1]; exact MonoWire.eval_append a gs t1 hw
      dsimp only [foldMonoRaw]
      have hev := evalMonoGates_snoc_getD a (foldMonoRaw isOr gs ws).1
        (if isOr then MonoGate.or w (foldMonoRaw isOr gs ws).2
          else MonoGate.and w (foldMonoRaw isOr gs ws).2)
      change MonoWire.eval a (evalMonoGates a _ []) (.gate (foldMonoRaw isOr gs ws).1.length) = _
      have hev_gate : MonoWire.eval a
          (evalMonoGates a ((foldMonoRaw isOr gs ws).1 ++
            [if isOr then MonoGate.or w (foldMonoRaw isOr gs ws).2
              else MonoGate.and w (foldMonoRaw isOr gs ws).2]) [])
          (.gate (foldMonoRaw isOr gs ws).1.length) =
          (if isOr then MonoGate.or w (foldMonoRaw isOr gs ws).2
            else MonoGate.and w (foldMonoRaw isOr gs ws).2).eval a
            (evalMonoGates a (foldMonoRaw isOr gs ws).1 []) := hev
      rw [hev_gate]
      cases isOr <;> simp only [MonoGate.eval, hw_eq, ih, ↓reduceIte, Bool.false_eq_true,
        List.any_cons, List.all_cons]

private def clPiMatchWires {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (actWires : List (MonoWire m)) (φ : α) : List (MonoWire m) :=
  (List.range rules.length).filterMap (fun v =>
    match rules[v]? with
    | some r => if r.conc = φ then some (actWires.getD v (.const false)) else none
    | none => none)

private theorem clPiMatchWires_len {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (actWires : List (MonoWire m)) (φ : α) :
    (clPiMatchWires rules actWires φ).length ≤ rules.length := by
  have h1 := List.length_filterMap_le
    (fun v => match rules[v]? with
      | some r => if r.conc = φ then some (actWires.getD v (.const false)) else none
      | none => none)
    (List.range rules.length)
  rw [List.length_range] at h1; exact h1

private theorem clPiMatchWires_valid {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (gs : List (MonoGate m)) (actWires : List (MonoWire m))
    (hactW : ∀ w ∈ actWires, w.valid gs.length = true) (φ : α) :
    ∀ w ∈ P₀_wire φ :: clPiMatchWires rules actWires φ, w.valid gs.length = true := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hmem
  · exact MonoWire.valid_mono (Nat.zero_le _) (hP₀ φ)
  · rw [clPiMatchWires, List.mem_filterMap] at hmem
    obtain ⟨v, _, hopt⟩ := hmem
    cases hr : rules[v]? with
    | none => simp [hr] at hopt
    | some r =>
        simp only [hr] at hopt
        by_cases hconc : r.conc = φ
        · simp only [hconc, ↓reduceIte, Option.some.injEq] at hopt
          rw [← hopt, List.getD_eq_getElem?_getD]
          cases hgw : actWires[v]? with
          | none => rfl
          | some w' => exact hactW w' (List.mem_of_getElem? hgw)
        · simp [hconc] at hopt

private def clPiInSetWireRaw {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m)
    (gs : List (MonoGate m)) (actWires : List (MonoWire m)) (φ : α) :
    List (MonoGate m) × MonoWire m :=
  foldMonoRaw true gs (P₀_wire φ :: clPiMatchWires rules actWires φ)

private theorem clPiInSetWireRaw_tail {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m)
    (gs : List (MonoGate m)) (actWires : List (MonoWire m)) (φ : α) :
    (∃ tail, (clPiInSetWireRaw rules P₀_wire gs actWires φ).1 = gs ++ tail) ∧
    (clPiInSetWireRaw rules P₀_wire gs actWires φ).1.length ≤ gs.length + rules.length + 1 := by
  obtain ⟨ht, hlen⟩ := foldMonoRaw_tail true gs (P₀_wire φ :: clPiMatchWires rules actWires φ)
  have hml := clPiMatchWires_len rules actWires φ
  rw [List.length_cons] at hlen
  dsimp only [clPiInSetWireRaw]
  exact ⟨ht, by omega⟩

private theorem clPiInSetWireRaw_wf {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (gs : List (MonoGate m)) (hwf : MonoGatesWF gs)
    (actWires : List (MonoWire m)) (hactW : ∀ w ∈ actWires, w.valid gs.length = true) (φ : α) :
    MonoGatesWF (clPiInSetWireRaw rules P₀_wire gs actWires φ).1 ∧
    (clPiInSetWireRaw rules P₀_wire gs actWires φ).2.valid
      (clPiInSetWireRaw rules P₀_wire gs actWires φ).1.length = true :=
  foldMonoRaw_wf true gs hwf _ (clPiMatchWires_valid rules P₀_wire hP₀ gs actWires hactW φ)

private theorem clPiInSetWireRaw_eval {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (gs : List (MonoGate m)) (actWires : List (MonoWire m))
    (hactW : ∀ w ∈ actWires, w.valid gs.length = true) (φ : α)
    (a : Assignment m) (act : List Bool)
    (hagree : ∀ v < rules.length, (actWires.getD v (.const false)).eval a (evalMonoGates a gs []) =
      act.getD v false) :
    (clPiInSetWireRaw rules P₀_wire gs actWires φ).2.eval a
        (evalMonoGates a (clPiInSetWireRaw rules P₀_wire gs actWires φ).1 []) =
      clPiInSet rules (fun θ => (P₀_wire θ).eval a []) act φ := by
  have hev := foldMonoRaw_eval true gs a (P₀_wire φ :: clPiMatchWires rules actWires φ)
    (clPiMatchWires_valid rules P₀_wire hP₀ gs actWires hactW φ)
  simp only [↓reduceIte, List.any_cons] at hev
  dsimp only [clPiInSetWireRaw]
  rw [hev]
  have hp0_eq : (P₀_wire φ).eval a (evalMonoGates a gs []) = (P₀_wire φ).eval a [] := by
    have hv := hP₀ φ
    have h := MonoWire.eval_append a [] gs hv
    dsimp only [evalMonoGates] at h
    exact h
  rw [hp0_eq]
  dsimp only [clPiInSet]
  congr 1
  simp only [clPiMatchWires]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hw_eval⟩
    rw [List.mem_filterMap] at hw
    obtain ⟨v, hv_r, hopt⟩ := hw
    have hv : v < rules.length := List.mem_range.mp hv_r
    refine ⟨v, hv_r, ?_⟩
    rw [List.getElem?_eq_getElem hv] at hopt ⊢
    dsimp only at hopt
    by_cases hconc : rules[v].conc = φ
    · simp only [hconc, ↓reduceIte, Option.some.injEq] at hopt
      subst hopt
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, hconc⟩
      rw [← hagree v hv]; exact hw_eval
    · simp [hconc] at hopt
  · rintro ⟨v, hv_r, hm⟩
    have hv : v < rules.length := List.mem_range.mp hv_r
    rw [List.getElem?_eq_getElem hv] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    refine ⟨actWires.getD v (.const false), List.mem_filterMap.mpr ⟨v, hv_r, ?_⟩, ?_⟩
    · rw [List.getElem?_eq_getElem hv]; simp [hm.2]
    · rw [hagree v hv]; exact hm.1

private def clPiInSetAllRaw {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m)
    (gs : List (MonoGate m)) (actWires : List (MonoWire m)) :
    List α → List (MonoGate m) × List (α × MonoWire m)
  | [] => (gs, [])
  | θ :: Us =>
      let (gs1, w1) := clPiInSetWireRaw rules P₀_wire gs actWires θ
      let (gs2, ps2) := clPiInSetAllRaw rules P₀_wire gs1 actWires Us
      (gs2, (θ, w1) :: ps2)

private theorem clPiInSetAllRaw_tail {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m)
    (gs : List (MonoGate m)) (actWires : List (MonoWire m)) :
    ∀ U : List α,
      (∃ tail, (clPiInSetAllRaw rules P₀_wire gs actWires U).1 = gs ++ tail) ∧
      (clPiInSetAllRaw rules P₀_wire gs actWires U).1.length ≤ gs.length + U.length * (rules.length + 1)
  | [] => ⟨⟨[], (List.append_nil _).symm⟩, by simp [clPiInSetAllRaw]⟩
  | θ :: Us => by
      obtain ⟨⟨t1, ht1⟩, hlen1⟩ := clPiInSetWireRaw_tail rules P₀_wire gs actWires θ
      obtain ⟨⟨t2, ht2⟩, hlen2⟩ :=
        clPiInSetAllRaw_tail rules P₀_wire (clPiInSetWireRaw rules P₀_wire gs actWires θ).1 actWires Us
      dsimp only [clPiInSetAllRaw]
      refine ⟨⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc]⟩, ?_⟩
      rw [List.length_cons, Nat.succ_mul]
      omega

private theorem clPiInSetAllRaw_meta {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m)
    (gs : List (MonoGate m)) (actWires : List (MonoWire m)) :
    ∀ U : List α,
      (clPiInSetAllRaw rules P₀_wire gs actWires U).2.length = U.length ∧
      (∀ θ ∈ U, ∃ p ∈ (clPiInSetAllRaw rules P₀_wire gs actWires U).2, p.1 = θ)
  | [] => ⟨rfl, fun _ h => by cases h⟩
  | θ :: Us => by
      obtain ⟨hlen, hmem⟩ :=
        clPiInSetAllRaw_meta rules P₀_wire (clPiInSetWireRaw rules P₀_wire gs actWires θ).1 actWires Us
      dsimp only [clPiInSetAllRaw]
      refine ⟨by simp [hlen], fun φ hφ => ?_⟩
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨p, hp, hp1⟩ := hmem φ hφ'
        exact ⟨p, List.mem_cons_of_mem _ hp, hp1⟩

private theorem clPiInSetAllRaw_wf {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (gs : List (MonoGate m)) (hwf : MonoGatesWF gs)
    (actWires : List (MonoWire m)) (hactW : ∀ w ∈ actWires, w.valid gs.length = true) :
    ∀ U : List α,
      MonoGatesWF (clPiInSetAllRaw rules P₀_wire gs actWires U).1 ∧
      ∀ p ∈ (clPiInSetAllRaw rules P₀_wire gs actWires U).2,
        p.2.valid (clPiInSetAllRaw rules P₀_wire gs actWires U).1.length = true
  | [] => ⟨hwf, fun _ h => by cases h⟩
  | θ :: Us => by
      obtain ⟨hwf1, hw1⟩ := clPiInSetWireRaw_wf rules P₀_wire hP₀ gs hwf actWires hactW θ
      obtain ⟨⟨t1, ht1⟩, _⟩ := clPiInSetWireRaw_tail rules P₀_wire gs actWires θ
      have hactW1 : ∀ w ∈ actWires,
          w.valid (clPiInSetWireRaw rules P₀_wire gs actWires θ).1.length = true := fun w hw => by
        rw [ht1]; exact monoWire_valid_append gs t1 (hactW w hw)
      obtain ⟨hwf2, hps2⟩ := clPiInSetAllRaw_wf rules P₀_wire hP₀ _ hwf1 actWires hactW1 Us
      obtain ⟨⟨t2, ht2⟩, _⟩ := clPiInSetAllRaw_tail rules P₀_wire
        (clPiInSetWireRaw rules P₀_wire gs actWires θ).1 actWires Us
      dsimp only [clPiInSetAllRaw]
      refine ⟨hwf2, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hpr
      · rw [ht2]; exact monoWire_valid_append _ t2 hw1
      · exact hps2 p hpr

private theorem clPiInSetAllRaw_eval {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (gs : List (MonoGate m)) (hwf : MonoGatesWF gs)
    (actWires : List (MonoWire m)) (hactW : ∀ w ∈ actWires, w.valid gs.length = true)
    (a : Assignment m) (act : List Bool)
    (hagree : ∀ v < rules.length, (actWires.getD v (.const false)).eval a (evalMonoGates a gs []) =
      act.getD v false) :
    ∀ U : List α, ∀ p ∈ (clPiInSetAllRaw rules P₀_wire gs actWires U).2,
      p.2.eval a (evalMonoGates a (clPiInSetAllRaw rules P₀_wire gs actWires U).1 []) =
        clPiInSet rules (fun θ => (P₀_wire θ).eval a []) act p.1
  | [], _, h => by cases h
  | θ :: Us, p, hp => by
      dsimp only [clPiInSetAllRaw] at hp ⊢
      obtain ⟨hwf1, hw1⟩ := clPiInSetWireRaw_wf rules P₀_wire hP₀ gs hwf actWires hactW θ
      obtain ⟨⟨t1, ht1⟩, _⟩ := clPiInSetWireRaw_tail rules P₀_wire gs actWires θ
      obtain ⟨⟨t2, ht2⟩, _⟩ := clPiInSetAllRaw_tail rules P₀_wire
        (clPiInSetWireRaw rules P₀_wire gs actWires θ).1 actWires Us
      have hactW1 : ∀ w ∈ actWires,
          w.valid (clPiInSetWireRaw rules P₀_wire gs actWires θ).1.length = true := fun w hw => by
        rw [ht1]; exact monoWire_valid_append gs t1 (hactW w hw)
      rcases List.mem_cons.mp hp with rfl | hpr
      · rw [ht2, MonoWire.eval_append a _ t2 hw1]
        exact clPiInSetWireRaw_eval rules P₀_wire hP₀ gs actWires hactW θ a act hagree
      · apply clPiInSetAllRaw_eval rules P₀_wire hP₀ _ hwf1 actWires hactW1 a act _ Us p hpr
        intro v hv
        rw [ht1]
        have hv_val : (actWires.getD v (.const false)).valid gs.length = true := by
          rw [List.getD_eq_getElem?_getD]
          cases hgw : actWires[v]? with
          | none => rfl
          | some w' => exact hactW w' (List.mem_of_getElem? hgw)
        rw [MonoWire.eval_append a gs t1 hv_val]
        exact hagree v hv

private def clPiBuildStepNodesRaw {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (gs : List (MonoGate m)) (actWires : List (MonoWire m))
    (inSetPairs : List (α × MonoWire m)) :
    List Nat → List (MonoGate m) × List (MonoWire m)
  | [] => (gs, [])
  | v :: vs =>
      let needWires := match rules[v]? with
        | some r => (inSetPairs.filter (fun p : α × MonoWire m => decide (p.1 ∈ r.hyps))).map Prod.snd
        | none => []
      let (gs1, wand) := foldMonoRaw false gs needWires
      let wCur := actWires.getD v (.const false)
      let gs2 := gs1 ++ [.or wCur wand]
      let wNew : MonoWire m := .gate gs1.length
      let (gs3, ws3) := clPiBuildStepNodesRaw rules gs2 actWires inSetPairs vs
      (gs3, wNew :: ws3)

private theorem clPiBuildStepNodesRaw_tail {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (gs : List (MonoGate m)) (actWires : List (MonoWire m))
    (inSetPairs : List (α × MonoWire m)) :
    ∀ vs : List Nat,
      (∃ tail, (clPiBuildStepNodesRaw rules gs actWires inSetPairs vs).1 = gs ++ tail) ∧
      (clPiBuildStepNodesRaw rules gs actWires inSetPairs vs).1.length ≤
        gs.length + vs.length * (inSetPairs.length + 1) ∧
      (clPiBuildStepNodesRaw rules gs actWires inSetPairs vs).2.length = vs.length
  | [] => ⟨⟨[], (List.append_nil _).symm⟩, by simp [clPiBuildStepNodesRaw], rfl⟩
  | v :: vs => by
      dsimp only [clPiBuildStepNodesRaw]
      let needWires := match rules[v]? with
        | some r => (inSetPairs.filter (fun p : α × MonoWire m => decide (p.1 ∈ r.hyps))).map Prod.snd
        | none => []
      have hneed_len : needWires.length ≤ inSetPairs.length := by
        dsimp only [needWires]
        cases rules[v]? with
        | none => simp
        | some r => rw [List.length_map]; exact List.length_filter_le _ _
      obtain ⟨⟨t1, ht1⟩, hlen1⟩ := foldMonoRaw_tail false gs needWires
      let wCur := actWires.getD v (.const false)
      let gs1 := (foldMonoRaw false gs needWires).1
      let gs2 := gs1 ++ [.or wCur (foldMonoRaw false gs needWires).2]
      obtain ⟨⟨t3, ht3⟩, hlen3, hwlen3⟩ :=
        clPiBuildStepNodesRaw_tail rules gs2 actWires inSetPairs vs
      change (∃ tail, (clPiBuildStepNodesRaw rules gs2 actWires inSetPairs vs).1 = gs ++ tail) ∧
        (clPiBuildStepNodesRaw rules gs2 actWires inSetPairs vs).1.length ≤
          gs.length + (v :: vs).length * (inSetPairs.length + 1) ∧
        ((MonoWire.gate gs1.length) ::
          (clPiBuildStepNodesRaw rules gs2 actWires inSetPairs vs).2).length = (v :: vs).length
      refine ⟨⟨(t1 ++ [.or wCur (foldMonoRaw false gs needWires).2]) ++ t3, ?_⟩, ?_, ?_⟩
      · rw [ht3]; dsimp only [gs2, gs1]; rw [ht1, List.append_assoc, List.append_assoc, List.append_assoc]
      · have h1 : gs1.length ≤ gs.length + inSetPairs.length := by dsimp only [gs1]; omega
        have h2 : gs2.length ≤ gs.length + (inSetPairs.length + 1) := by
          dsimp only [gs2]; rw [List.length_append, List.length_singleton]; omega
        rw [List.length_cons, Nat.succ_mul]; omega
      · rw [List.length_cons, List.length_cons, hwlen3]

private theorem clPiBuildStepNodesRaw_wf {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (gs : List (MonoGate m)) (hwf : MonoGatesWF gs)
    (actWires : List (MonoWire m)) (hactW : ∀ w ∈ actWires, w.valid gs.length = true)
    (inSetPairs : List (α × MonoWire m))
    (hinVal : ∀ p ∈ inSetPairs, p.2.valid gs.length = true) :
    ∀ vs : List Nat,
      MonoGatesWF (clPiBuildStepNodesRaw rules gs actWires inSetPairs vs).1 ∧
      ∀ w ∈ (clPiBuildStepNodesRaw rules gs actWires inSetPairs vs).2,
        w.valid (clPiBuildStepNodesRaw rules gs actWires inSetPairs vs).1.length = true
  | [] => ⟨hwf, fun _ h => by cases h⟩
  | v :: vs => by
      dsimp only [clPiBuildStepNodesRaw]
      let needWires := match rules[v]? with
        | some r => (inSetPairs.filter (fun p : α × MonoWire m => decide (p.1 ∈ r.hyps))).map Prod.snd
        | none => []
      have hneed_val : ∀ w ∈ needWires, w.valid gs.length = true := by
        intro w hw
        dsimp only [needWires] at hw
        cases hr : rules[v]? with
        | none => simp [hr] at hw
        | some r =>
            rw [hr, List.mem_map] at hw
            obtain ⟨p, hp, rfl⟩ := hw
            exact hinVal p (List.mem_filter.mp hp).1
      obtain ⟨hwf1, hand⟩ := foldMonoRaw_wf false gs hwf needWires hneed_val
      obtain ⟨⟨t1, ht1⟩, _⟩ := foldMonoRaw_tail false gs needWires
      let gs1 := (foldMonoRaw false gs needWires).1
      let wand := (foldMonoRaw false gs needWires).2
      let wCur := actWires.getD v (.const false)
      have hwCur_val : wCur.valid gs1.length = true := by
        dsimp only [gs1]; rw [ht1]
        apply monoWire_valid_append gs t1
        dsimp only [wCur]; rw [List.getD_eq_getElem?_getD]
        cases hgw : actWires[v]? with
        | none => rfl
        | some w' => exact hactW w' (List.mem_of_getElem? hgw)
      have hwand_val : wand.valid gs1.length = true := hand
      have hg_val : (MonoGate.or wCur wand).valid gs1.length = true := by
        simp [MonoGate.valid, hwCur_val, hwand_val]
      let gs2 := gs1 ++ [.or wCur wand]
      have hwf2 : MonoGatesWF gs2 := monoGatesWF_snoc hwf1 hg_val
      have hwNew2 : (MonoWire.gate gs1.length : MonoWire m).valid gs2.length = true := by
        simp [MonoWire.valid, gs2, List.length_append]
      have hactW2 : ∀ w ∈ actWires, w.valid gs2.length = true := fun w hw => by
        dsimp only [gs2, gs1]; rw [ht1, List.append_assoc]
        exact monoWire_valid_append gs (t1 ++ [.or wCur wand]) (hactW w hw)
      have hinVal2 : ∀ p ∈ inSetPairs, p.2.valid gs2.length = true := fun p hp => by
        dsimp only [gs2, gs1]; rw [ht1, List.append_assoc]
        exact monoWire_valid_append gs (t1 ++ [.or wCur wand]) (hinVal p hp)
      obtain ⟨hwf3, hws3⟩ :=
        clPiBuildStepNodesRaw_wf rules gs2 hwf2 actWires hactW2 inSetPairs hinVal2 vs
      obtain ⟨⟨t3, ht3⟩, _⟩ := clPiBuildStepNodesRaw_tail rules gs2 actWires inSetPairs vs
      change MonoGatesWF (clPiBuildStepNodesRaw rules gs2 actWires inSetPairs vs).1 ∧
        ∀ w ∈ (MonoWire.gate gs1.length : MonoWire m) ::
            (clPiBuildStepNodesRaw rules gs2 actWires inSetPairs vs).2,
          w.valid (clPiBuildStepNodesRaw rules gs2 actWires inSetPairs vs).1.length = true
      refine ⟨hwf3, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hwr
      · rw [ht3]; exact monoWire_valid_append gs2 t3 hwNew2
      · exact hws3 w hwr

private theorem clPiBuildStepNodesRaw_eval {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (U : List α)
    (hsub : ∀ r ∈ rules, ∀ θ ∈ r.hyps, θ ∈ U)
    (gs : List (MonoGate m)) (hwf : MonoGatesWF gs)
    (actWires : List (MonoWire m)) (hactW : ∀ w ∈ actWires, w.valid gs.length = true)
    (inSetPairs : List (α × MonoWire m))
    (hinVal : ∀ p ∈ inSetPairs, p.2.valid gs.length = true)
    (hinMem : ∀ θ ∈ U, ∃ p ∈ inSetPairs, p.1 = θ)
    (a : Assignment m) (act : List Bool)
    (hagree : ∀ v < rules.length, (actWires.getD v (.const false)).eval a (evalMonoGates a gs []) =
      act.getD v false)
    (P₀ : α → Bool)
    (hinP₀ : ∀ p ∈ inSetPairs, p.2.eval a (evalMonoGates a gs []) = clPiInSet rules P₀ act p.1) :
    ∀ (vs : List Nat), (∀ v ∈ vs, v < rules.length) →
    ∀ (k : Nat) (hk : k < vs.length),
      ((clPiBuildStepNodesRaw rules gs actWires inSetPairs vs).2.getD k (.const false)).eval a
        (evalMonoGates a (clPiBuildStepNodesRaw rules gs actWires inSetPairs vs).1 []) =
        (clPiStep rules P₀ act).getD vs[k] false
  | [], _, k, hk => False.elim (Nat.not_lt_zero _ hk)
  | v :: vs, hvs, k, hk => by
      have hv : v < rules.length := hvs v List.mem_cons_self
      let r := rules[v]
      let needWires := match rules[v]? with
        | some r => (inSetPairs.filter (fun p : α × MonoWire m => decide (p.1 ∈ r.hyps))).map Prod.snd
        | none => []
      have hneed_eq : needWires =
          (inSetPairs.filter (fun p : α × MonoWire m => decide (p.1 ∈ r.hyps))).map Prod.snd := by
        dsimp only [needWires, r]; rw [List.getElem?_eq_getElem hv]
      have hneed_val : ∀ w ∈ needWires, w.valid gs.length = true := by
        intro w hw; rw [hneed_eq, List.mem_map] at hw
        obtain ⟨p, hp, rfl⟩ := hw; exact hinVal p (List.mem_filter.mp hp).1
      obtain ⟨hwf1, hand⟩ := foldMonoRaw_wf false gs hwf needWires hneed_val
      obtain ⟨⟨t1, ht1⟩, _⟩ := foldMonoRaw_tail false gs needWires
      let gs1 := (foldMonoRaw false gs needWires).1
      let wand := (foldMonoRaw false gs needWires).2
      let wCur := actWires.getD v (.const false)
      have hwCur0 : wCur.valid gs.length = true := by
        dsimp only [wCur]; rw [List.getD_eq_getElem?_getD]
        cases hgw : actWires[v]? with
        | none => rfl
        | some w' => exact hactW w' (List.mem_of_getElem? hgw)
      have hwCur_val : wCur.valid gs1.length = true := by
        dsimp only [gs1]; rw [ht1]; exact monoWire_valid_append gs t1 hwCur0
      have hwand_val : wand.valid gs1.length = true := hand
      have hg_val : (MonoGate.or wCur wand).valid gs1.length = true := by
        simp [MonoGate.valid, hwCur_val, hwand_val]
      let gs2 := gs1 ++ [.or wCur wand]
      have hwf2 : MonoGatesWF gs2 := monoGatesWF_snoc hwf1 hg_val
      have hwNew2 : (MonoWire.gate gs1.length : MonoWire m).valid gs2.length = true := by
        simp [MonoWire.valid, gs2, List.length_append]
      have hactW2 : ∀ w ∈ actWires, w.valid gs2.length = true := fun w hw => by
        dsimp only [gs2, gs1]; rw [ht1, List.append_assoc]
        exact monoWire_valid_append gs (t1 ++ [.or wCur wand]) (hactW w hw)
      have hinVal2 : ∀ p ∈ inSetPairs, p.2.valid gs2.length = true := fun p hp => by
        dsimp only [gs2, gs1]; rw [ht1, List.append_assoc]
        exact monoWire_valid_append gs (t1 ++ [.or wCur wand]) (hinVal p hp)
      obtain ⟨⟨t3, ht3⟩, _⟩ := clPiBuildStepNodesRaw_tail rules gs2 actWires inSetPairs vs
      dsimp only [clPiBuildStepNodesRaw]
      cases k with
      | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            List.getElem_cons_zero]
          change (MonoWire.gate gs1.length).eval a
              (evalMonoGates a (clPiBuildStepNodesRaw rules gs2 actWires inSetPairs vs).1 []) = _
          rw [ht3, MonoWire.eval_append a gs2 t3 hwNew2]
          dsimp only [gs2, MonoWire.eval]
          rw [evalMonoGates_snoc_getD a gs1 (.or wCur wand)]
          simp only [MonoGate.eval]
          have hwCur_eq : wCur.eval a (evalMonoGates a gs1 []) = act.getD v false := by
            dsimp only [gs1]; rw [ht1, MonoWire.eval_append a gs t1 hwCur0]; exact hagree v hv
          have hand_eq := foldMonoRaw_eval false gs a needWires hneed_val
          simp only [Bool.false_eq_true, ↓reduceIte] at hand_eq
          change wand.eval a (evalMonoGates a gs1 []) = _ at hand_eq
          rw [hwCur_eq, hand_eq]
          have hall_eq : needWires.all (fun w => w.eval a (evalMonoGates a gs [])) =
              r.hyps.all (fun θ => clPiInSet rules P₀ act θ) := by
            rw [hneed_eq]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq]
            constructor
            · intro hneed θ hθ
              have hθU := hsub r (List.getElem_mem hv) θ hθ
              obtain ⟨p, hp, rfl⟩ := hinMem θ hθU
              rw [← hinP₀ p hp]
              exact hneed p.2 ⟨p, ⟨hp, hθ⟩, rfl⟩
            · rintro hr _ ⟨p, ⟨hp, hp_mem⟩, rfl⟩
              rw [hinP₀ p hp]
              exact hr p.1 hp_mem
          rw [hall_eq]
          simp only [clPiStep, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hv, Option.map_some, Option.getD_some, List.getElem?_eq_getElem hv]
          rfl
      | succ j =>
          simp only [List.length_cons] at hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem_cons_succ]
          have ih := clPiBuildStepNodesRaw_eval rules U hsub gs2 hwf2 actWires hactW2 inSetPairs
            hinVal2 hinMem a act
            (fun u hu => by
              dsimp only [gs2, gs1]; rw [ht1, List.append_assoc]
              have hu_val : (actWires.getD u (.const false)).valid gs.length = true := by
                rw [List.getD_eq_getElem?_getD]
                cases hgw : actWires[u]? with
                | none => rfl
                | some w' => exact hactW w' (List.mem_of_getElem? hgw)
              exact (MonoWire.eval_append a gs (t1 ++ [.or wCur wand]) hu_val).trans (hagree u hu))
            P₀
            (fun p hp => by
              dsimp only [gs2, gs1]; rw [ht1, List.append_assoc]
              exact (MonoWire.eval_append a gs (t1 ++ [.or wCur wand]) (hinVal p hp)).trans
                (hinP₀ p hp))
            vs (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) j (by omega)
          exact ih

private def clPiBuildRoundRaw {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (U : List α) (P₀_wire : α → MonoWire m)
    (gs : List (MonoGate m)) (actWires : List (MonoWire m)) :
    List (MonoGate m) × List (MonoWire m) :=
  let (gs1, pairs1) := clPiInSetAllRaw rules P₀_wire gs actWires U
  clPiBuildStepNodesRaw rules gs1 actWires pairs1 (List.range rules.length)

private theorem clPiBuildRoundRaw_spec {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (U : List α)
    (hsub : ∀ r ∈ rules, ∀ θ ∈ r.hyps, θ ∈ U)
    (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (gs : List (MonoGate m)) (hwf : MonoGatesWF gs)
    (actWires : List (MonoWire m)) (hactW : ∀ w ∈ actWires, w.valid gs.length = true) :
    let res := clPiBuildRoundRaw rules U P₀_wire gs actWires
    MonoGatesWF res.1 ∧
    res.2.length = rules.length ∧
    (∀ w ∈ res.2, w.valid res.1.length = true) ∧
    res.1.length ≤ gs.length + U.length * (rules.length + 1) + rules.length * (U.length + 1) ∧
    ∀ (a : Assignment m) (act : List Bool),
      (∀ v < rules.length, (actWires.getD v (.const false)).eval a (evalMonoGates a gs []) =
        act.getD v false) →
      ∀ v < rules.length,
        (res.2.getD v (.const false)).eval a (evalMonoGates a res.1 []) =
          (clPiStep rules (fun θ => (P₀_wire θ).eval a []) act).getD v false := by
  dsimp only [clPiBuildRoundRaw]
  obtain ⟨⟨t1, ht1⟩, hlen1⟩ := clPiInSetAllRaw_tail rules P₀_wire gs actWires U
  obtain ⟨hp_len, hp_mem⟩ := clPiInSetAllRaw_meta rules P₀_wire gs actWires U
  obtain ⟨hwf1, hp_val⟩ := clPiInSetAllRaw_wf rules P₀_wire hP₀ gs hwf actWires hactW U
  let gs1 := (clPiInSetAllRaw rules P₀_wire gs actWires U).1
  let pairs1 := (clPiInSetAllRaw rules P₀_wire gs actWires U).2
  have hactW1 : ∀ w ∈ actWires, w.valid gs1.length = true := fun w hw => by
    dsimp only [gs1]; rw [ht1]; exact monoWire_valid_append gs t1 (hactW w hw)
  obtain ⟨hwf2, hws2⟩ :=
    clPiBuildStepNodesRaw_wf rules gs1 hwf1 actWires hactW1 pairs1 hp_val (List.range rules.length)
  obtain ⟨_, hlen2, hwlen2⟩ :=
    clPiBuildStepNodesRaw_tail rules gs1 actWires pairs1 (List.range rules.length)
  rw [List.length_range] at hlen2 hwlen2
  rw [hp_len] at hlen2
  have hlen1' : gs1.length ≤ gs.length + U.length * (rules.length + 1) := hlen1
  have hlen_bound : (clPiBuildStepNodesRaw rules gs1 actWires pairs1 (List.range rules.length)).1.length ≤
      gs.length + U.length * (rules.length + 1) + rules.length * (U.length + 1) := by
    omega
  refine ⟨hwf2, hwlen2, hws2, hlen_bound, fun a act hagree v hv => ?_⟩
  have hev := clPiBuildStepNodesRaw_eval rules U hsub gs1 hwf1 actWires hactW1 pairs1 hp_val hp_mem
    a act
    (fun u hu => by
      dsimp only [gs1]; rw [ht1]
      have hu_val : (actWires.getD u (.const false)).valid gs.length = true := by
        rw [List.getD_eq_getElem?_getD]
        cases hgw : actWires[u]? with
        | none => rfl
        | some w' => exact hactW w' (List.mem_of_getElem? hgw)
      rw [MonoWire.eval_append a gs t1 hu_val]
      exact hagree u hu)
    (fun θ => (P₀_wire θ).eval a [])
    (fun p hp => clPiInSetAllRaw_eval rules P₀_wire hP₀ gs hwf actWires hactW a act hagree U p hp)
    (List.range rules.length) (fun u hu => List.mem_range.mp hu) v (by rw [List.length_range]; exact hv)
  simpa [List.getElem_range] using hev

private def clPiBuildRoundsRaw {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (U : List α) (P₀_wire : α → MonoWire m) :
    Nat → List (MonoGate m) × List (MonoWire m)
  | 0 => ([], List.replicate rules.length (.const false))
  | k + 1 =>
      let (gsK, wsK) := clPiBuildRoundsRaw rules U P₀_wire k
      clPiBuildRoundRaw rules U P₀_wire gsK wsK

private theorem clPiBuildRoundsRaw_spec {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (U : List α)
    (hsub : ∀ r ∈ rules, ∀ θ ∈ r.hyps, θ ∈ U)
    (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true) :
    ∀ k : Nat,
      let res := clPiBuildRoundsRaw rules U P₀_wire k
      MonoGatesWF res.1 ∧
      res.2.length = rules.length ∧
      (∀ w ∈ res.2, w.valid res.1.length = true) ∧
      res.1.length ≤ k * (U.length * (rules.length + 1) + rules.length * (U.length + 1)) ∧
      ∀ a : Assignment m, ∀ v < rules.length,
        (res.2.getD v (.const false)).eval a (evalMonoGates a res.1 []) =
          (clPiIter rules (fun θ => (P₀_wire θ).eval a []) k).getD v false
  | 0 => ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), List.length_replicate,
      fun w hw => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; rfl,
      by simp [clPiBuildRoundsRaw], fun a v hv => by
        simp only [clPiBuildRoundsRaw, clPiIter, List.getD_eq_getElem?_getD,
          List.getElem?_replicate, hv, ↓reduceIte, Option.getD_some]
        rfl⟩
  | k + 1 => by
      obtain ⟨hwfK, hwlenK, hwsK, hlenK, hevK⟩ := clPiBuildRoundsRaw_spec rules U hsub P₀_wire hP₀ k
      obtain ⟨hwfN, hwlenN, hwsN, hlenN, hevN⟩ :=
        clPiBuildRoundRaw_spec rules U hsub P₀_wire hP₀
          (clPiBuildRoundsRaw rules U P₀_wire k).1 (hwfK)
          (clPiBuildRoundsRaw rules U P₀_wire k).2 hwsK
      dsimp only [clPiBuildRoundsRaw]
      refine ⟨hwfN, hwlenN, hwsN, ?_, fun a v hv => ?_⟩
      · rw [Nat.succ_mul]; omega
      · dsimp only [clPiIter]
        exact hevN a (clPiIter rules (fun θ => (P₀_wire θ).eval a []) k) (hevK a) v hv

/-- Construct the explicit `O(t^3)`-gate `MonotoneCircuit` computing `clPiMem rules P₀ target`
for any `t = rules.length` rules over a universe `U` (`U.length ≤ t`) containing all rule hypotheses. -/
def clPiCircuit {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (U : List α)
    (_hsub : ∀ r ∈ rules, ∀ θ ∈ r.hyps, θ ∈ U)
    (P₀_wire : α → MonoWire m) (_hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (target : α) : MonotoneCircuit m :=
  let built := clPiBuildRoundsRaw rules U P₀_wire rules.length
  let final := clPiInSetWireRaw rules P₀_wire built.1 built.2 target
  { gates := final.1
    output := final.2 }

/-- Well-formedness of `clPiCircuit`. -/
theorem clPiCircuit_wellFormed {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (U : List α)
    (hsub : ∀ r ∈ rules, ∀ θ ∈ r.hyps, θ ∈ U)
    (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (target : α) :
    (clPiCircuit rules U hsub P₀_wire hP₀ target).WellFormed := by
  obtain ⟨hwfR, _, hwsR, _, _⟩ := clPiBuildRoundsRaw_spec rules U hsub P₀_wire hP₀ rules.length
  obtain ⟨hwfF, hwF⟩ := clPiInSetWireRaw_wf rules P₀_wire hP₀ _ hwfR _ hwsR target
  exact ⟨hwF, hwfF⟩

/-- `O(t^3)` gate-count bound for `clPiCircuit`: at most `4 * (t + 1) ^ 3 + 4` binary gates
whenever `U.length ≤ rules.length`. -/
theorem clPiCircuit_size_le {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (U : List α)
    (hsub : ∀ r ∈ rules, ∀ θ ∈ r.hyps, θ ∈ U)
    (hU : U.length ≤ rules.length)
    (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (target : α) :
    (clPiCircuit rules U hsub P₀_wire hP₀ target).size ≤ 4 * (rules.length + 1) ^ 3 + 4 := by
  obtain ⟨_, _, _, hr, _⟩ := clPiBuildRoundsRaw_spec rules U hsub P₀_wire hP₀ rules.length
  obtain ⟨_, hf⟩ := clPiInSetWireRaw_tail rules P₀_wire
    (clPiBuildRoundsRaw rules U P₀_wire rules.length).1
    (clPiBuildRoundsRaw rules U P₀_wire rules.length).2 target
  change (clPiInSetWireRaw rules P₀_wire
    (clPiBuildRoundsRaw rules U P₀_wire rules.length).1
    (clPiBuildRoundsRaw rules U P₀_wire rules.length).2 target).1.length ≤
    4 * (rules.length + 1) ^ 3 + 4
  have h1 : U.length * (rules.length + 1) ≤ rules.length * (rules.length + 1) :=
    Nat.mul_le_mul_right _ hU
  have h2 : rules.length * (U.length + 1) ≤ rules.length * (rules.length + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ hU)
  have h3 : rules.length * (2 * (rules.length * (rules.length + 1))) ≤
      2 * (rules.length + 1) ^ 3 := by
    have hlt : rules.length ≤ rules.length + 1 := Nat.le_succ _
    calc rules.length * (2 * (rules.length * (rules.length + 1)))
        = 2 * (rules.length * rules.length * (rules.length + 1)) := by ring
      _ ≤ 2 * ((rules.length + 1) * (rules.length + 1) * (rules.length + 1)) := by
          gcongr
      _ = 2 * (rules.length + 1) ^ 3 := by ring
  have hsum_le : U.length * (rules.length + 1) + rules.length * (U.length + 1) ≤
      2 * (rules.length * (rules.length + 1)) := by omega
  have hrmul : rules.length * (U.length * (rules.length + 1) + rules.length * (U.length + 1)) ≤
      2 * (rules.length + 1) ^ 3 :=
    Nat.le_trans (Nat.mul_le_mul_left rules.length hsum_le) h3
  have hlin : rules.length + 1 ≤ (rules.length + 1) ^ 3 := by
    have hpos : 1 ≤ (rules.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc rules.length + 1 = (rules.length + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (rules.length + 1) * (rules.length + 1) ^ 2 := Nat.mul_le_mul_left _ hpos
      _ = (rules.length + 1) ^ 3 := by ring
  have h12 : rules.length * (U.length * (rules.length + 1) + rules.length * (U.length + 1)) +
      rules.length + 1 ≤ 4 * (rules.length + 1) ^ 3 + 4 := by
    have hsum := Nat.add_le_add hrmul hlin
    omega
  omega

/-- Exact semantic correctness of `clPiCircuit`: on any `a : Assignment m`, evaluating
`clPiCircuit` equals `clPiMem rules P₀_a target` where `P₀_a θ = (P₀_wire θ).eval a []`. -/
theorem clPiCircuit_eval {m : Nat} {α : Type} [DecidableEq α]
    (rules : List (ClPiRule α)) (U : List α)
    (hsub : ∀ r ∈ rules, ∀ θ ∈ r.hyps, θ ∈ U)
    (P₀_wire : α → MonoWire m) (hP₀ : ∀ θ, (P₀_wire θ).valid 0 = true)
    (target : α) (a : Assignment m) :
    (clPiCircuit rules U hsub P₀_wire hP₀ target).eval a =
      clPiMem rules (fun θ => (P₀_wire θ).eval a []) target := by
  obtain ⟨_, _, hwsR, _, hevR⟩ := clPiBuildRoundsRaw_spec rules U hsub P₀_wire hP₀ rules.length
  exact clPiInSetWireRaw_eval rules P₀_wire hP₀ _ _ hwsR target a _ (hevR a)

/-!
## 3. Aczel `P`-Slash Realizability for `NM_→` and `NM-IPC`
-/

/-- Aczel `P`-slash realizability on `ImpForm` with designated unslashed atom `u` (`∤ u`, `∣ x` for `x ≠ u`). -/
def slashedImp (u : Nat) (P : ImpForm → Prop) : ImpForm → Prop
  | .var p => p ≠ u
  | .imp α β => (P α ∧ slashedImp u P α) → (P β ∧ slashedImp u P β)

/-- Aczel `P`-slash realizability on `IPCForm` (with `∤ ⊥` and constructive `∨` witness). -/
def slashedIPC (P : IPCForm → Prop) : IPCForm → Prop
  | .var _ => True
  | .bot => False
  | .imp α β => (P α ∧ slashedIPC P α) → (P β ∧ slashedIPC P β)
  | .conj α β => (P α ∧ slashedIPC P α) ∧ (P β ∧ slashedIPC P β)
  | .disj α β => (P α ∧ slashedIPC P α) ∨ (P β ∧ slashedIPC P β)

private theorem nmRun_exists_tail :
    ∀ (steps : List NMStep) (prev : List NMNode),
      ∃ tail, nmRun prev steps = prev ++ tail
  | [], prev => ⟨[], (List.append_nil _).symm⟩
  | s :: ss, prev => by
      obtain ⟨tail, htail⟩ := nmRun_exists_tail ss (prev ++ [s.node prev])
      exact ⟨s.node prev :: tail, by rw [nmRun, htail, List.append_assoc]; rfl⟩

private theorem nmRun_sub_prefix (steps : List NMStep) (prev : List NMNode) :
    ∀ x ∈ prev, x ∈ nmRun prev steps := by
  obtain ⟨tail, htail⟩ := nmRun_exists_tail steps prev
  intro x hx; rw [htail]; exact List.mem_append_left _ hx

private theorem nmIPCRun_exists_tail :
    ∀ (steps : List NMIPCStep) (prev : List NMIPCNode),
      ∃ tail, nmIPCRun prev steps = prev ++ tail
  | [], prev => ⟨[], (List.append_nil _).symm⟩
  | s :: ss, prev => by
      obtain ⟨tail, htail⟩ := nmIPCRun_exists_tail ss (prev ++ [s.node prev])
      exact ⟨s.node prev :: tail, by rw [nmIPCRun, htail, List.append_assoc]; rfl⟩

private theorem nmIPCRun_sub_prefix (steps : List NMIPCStep) (prev : List NMIPCNode) :
    ∀ x ∈ prev, x ∈ nmIPCRun prev steps := by
  obtain ⟨tail, htail⟩ := nmIPCRun_exists_tail steps prev
  intro x hx; rw [htail]; exact List.mem_append_left _ hx

private theorem nmSteps_slash_inv (u : Nat) (P : ImpForm → Prop) (steps : List NMStep) :
    ∀ prev : List NMNode,
      nmStepsValid prev steps = true →
      (∀ nd ∈ nmRun prev steps, (∀ θ ∈ nd.2, P θ) → P nd.1) →
      (∀ i < prev.length,
        (∀ θ ∈ (prev.getD i (.var 0, [])).2, P θ ∧ slashedImp u P θ) →
        P (prev.getD i (.var 0, [])).1 ∧ slashedImp u P (prev.getD i (.var 0, [])).1) →
      ∀ i < (nmRun prev steps).length,
        (∀ θ ∈ ((nmRun prev steps).getD i (.var 0, [])).2, P θ ∧ slashedImp u P θ) →
        P ((nmRun prev steps).getD i (.var 0, [])).1 ∧
          slashedImp u P ((nmRun prev steps).getD i (.var 0, [])).1 := by
  induction steps with
  | nil => intro prev _ _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hclosed hprev
      rw [nmStepsValid, Bool.and_eq_true] at hv
      have hclosed_tail : ∀ nd ∈ nmRun (prev ++ [s.node prev]) ss, (∀ θ ∈ nd.2, P θ) → P nd.1 :=
        fun nd hnd => hclosed nd hnd
      apply ih (prev ++ [s.node prev]) hv.2 hclosed_tail
      intro k hk hhyps
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hhyps ⊢
        exact hprev k hlt hhyps
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hhyps ⊢
        have hnode_mem : s.node prev ∈ nmRun (prev ++ [s.node prev]) ss :=
          nmRun_sub_prefix ss (prev ++ [s.node prev]) (s.node prev)
            (List.mem_append_right _ List.mem_cons_self)
        have hPnode : P (s.node prev).1 :=
          hclosed (s.node prev) hnode_mem (fun θ hθ => (hhyps θ hθ).1)
        refine ⟨hPnode, ?_⟩
        cases s with
        | leaf α =>
            exact (hhyps α List.mem_cons_self).2
        | impI v α =>
            have hv_lt : v < prev.length := of_decide_eq_true hv.1
            intro hα
            dsimp only [NMStep.node] at hhyps ⊢
            apply hprev v hv_lt
            intro θ hθ
            by_cases heq : θ = α
            · exact heq ▸ hα
            · exact hhyps θ (List.mem_filter.mpr ⟨hθ, decide_eq_true heq⟩)
        | impE v₀ v₁ =>
            have hs := hv.1
            simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨⟨hv₀, hv₁⟩, himp⟩ := hs
            dsimp only [NMStep.node] at hhyps ⊢
            cases hnd : (prev.getD v₀ (.var 0, [])).1 with
            | var _ => rw [hnd] at himp; cases himp
            | imp a b =>
                rw [hnd] at himp
                have ha := of_decide_eq_true himp
                have hhyps' : ∀ θ ∈ (prev.getD v₀ (.var 0, [])).2 ++ (prev.getD v₁ (.var 0, [])).2,
                    P θ ∧ slashedImp u P θ := fun θ hθ => by
                  have hh := hhyps θ; rw [hnd] at hh; exact hh hθ
                have hp0 := hprev v₀ hv₀ (fun θ hθ => hhyps' θ (List.mem_append_left _ hθ))
                have hp1 := hprev v₁ hv₁ (fun θ hθ => hhyps' θ (List.mem_append_right _ hθ))
                rw [hnd] at hp0
                rw [ha] at hp1
                have hres := (hp0.2 hp1).2
                exact hres

/-- **Aczel `P`-Slash Soundness for `NM_→` (`NMImpDAG`).**
If `P : ImpForm → Prop` is closed under all derived `Π`-rules `nd.2 / nd.1` of `π` and holds
(along with `slashedImp u P`) for all assumptions `Γ`, then `P goal ∧ slashedImp u P goal`. -/
theorem nmImp_slash_sound {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal)
    (u : Nat) (P : ImpForm → Prop)
    (hclosed : ∀ r ∈ nmImpRules π, (∀ θ ∈ r.hyps, P θ) → P r.conc)
    (hΓ : ∀ θ ∈ Γ, P θ ∧ slashedImp u P θ) :
    P goal ∧ slashedImp u P goal := by
  have hall := nmSteps_slash_inv u P π.steps [] π.valid
    (fun nd hnd => hclosed ⟨nd.1, nd.2⟩ (List.mem_map.mpr ⟨nd, hnd, rfl⟩))
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (nmRun [] π.steps).length := by
    rw [nmRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast := hall (π.steps.length - 1) hlt (fun θ hθ => hΓ θ (π.last_hyps θ hθ))
  rw [π.last_form] at hlast
  exact hlast

private theorem nmIPCSteps_slash_inv (P : IPCForm → Prop) (steps : List NMIPCStep) :
    ∀ prev : List NMIPCNode,
      nmIPCStepsValid prev steps = true →
      (∀ nd ∈ nmIPCRun prev steps, (∀ θ ∈ nd.2, P θ) → P nd.1) →
      (∀ i < prev.length,
        (∀ θ ∈ (prev.getD i (.bot, [])).2, P θ ∧ slashedIPC P θ) →
        P (prev.getD i (.bot, [])).1 ∧ slashedIPC P (prev.getD i (.bot, [])).1) →
      ∀ i < (nmIPCRun prev steps).length,
        (∀ θ ∈ ((nmIPCRun prev steps).getD i (.bot, [])).2, P θ ∧ slashedIPC P θ) →
        P ((nmIPCRun prev steps).getD i (.bot, [])).1 ∧
          slashedIPC P ((nmIPCRun prev steps).getD i (.bot, [])).1 := by
  induction steps with
  | nil => intro prev _ _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hclosed hprev
      rw [nmIPCStepsValid, Bool.and_eq_true] at hv
      have hclosed_tail : ∀ nd ∈ nmIPCRun (prev ++ [s.node prev]) ss,
          (∀ θ ∈ nd.2, P θ) → P nd.1 := fun nd hnd => hclosed nd hnd
      apply ih (prev ++ [s.node prev]) hv.2 hclosed_tail
      intro k hk hhyps
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hhyps ⊢
        exact hprev k hlt hhyps
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hhyps ⊢
        have hnode_mem : s.node prev ∈ nmIPCRun (prev ++ [s.node prev]) ss :=
          nmIPCRun_sub_prefix ss (prev ++ [s.node prev]) (s.node prev)
            (List.mem_append_right _ List.mem_cons_self)
        have hPnode : P (s.node prev).1 :=
          hclosed (s.node prev) hnode_mem (fun θ hθ => (hhyps θ hθ).1)
        refine ⟨hPnode, ?_⟩
        cases s with
        | leaf α =>
            exact (hhyps α List.mem_cons_self).2
        | impI v α =>
            have hv_lt : v < prev.length := of_decide_eq_true hv.1
            intro hα
            dsimp only [NMIPCStep.node] at hhyps ⊢
            apply hprev v hv_lt
            intro θ hθ
            by_cases heq : θ = α
            · exact heq ▸ hα
            · exact hhyps θ (List.mem_filter.mpr ⟨hθ, decide_eq_true heq⟩)
        | impE v₀ v₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨⟨hv₀, hv₁⟩, himp⟩ := hs
            dsimp only [NMIPCStep.node] at hhyps ⊢
            cases hnd : (prev.getD v₀ (.bot, [])).1 with
            | var _ => rw [hnd] at himp; cases himp
            | bot => rw [hnd] at himp; cases himp
            | conj _ _ => rw [hnd] at himp; cases himp
            | disj _ _ => rw [hnd] at himp; cases himp
            | imp a b =>
                rw [hnd] at himp
                have ha := of_decide_eq_true himp
                have hhyps' : ∀ θ ∈ (prev.getD v₀ (.bot, [])).2 ++ (prev.getD v₁ (.bot, [])).2,
                    P θ ∧ slashedIPC P θ := fun θ hθ => by
                  have hh := hhyps θ; rw [hnd] at hh; exact hh hθ
                have hp0 := hprev v₀ hv₀ (fun θ hθ => hhyps' θ (List.mem_append_left _ hθ))
                have hp1 := hprev v₁ hv₁ (fun θ hθ => hhyps' θ (List.mem_append_right _ hθ))
                rw [hnd] at hp0
                rw [ha] at hp1
                exact (hp0.2 hp1).2
        | conjI v₀ v₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have hp0 := hprev v₀ hs.1 (fun θ hθ => hhyps θ (List.mem_append_left _ hθ))
            have hp1 := hprev v₁ hs.2 (fun θ hθ => hhyps θ (List.mem_append_right _ hθ))
            exact ⟨hp0, hp1⟩
        | conjEL v =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [NMIPCStep.node] at hhyps ⊢
            cases hnd : (prev.getD v (.bot, [])).1 with
            | conj a b =>
                have hhyps' : ∀ θ ∈ (prev.getD v (.bot, [])).2, P θ ∧ slashedIPC P θ :=
                  fun θ hθ => by have hh := hhyps θ; rw [hnd] at hh; exact hh hθ
                have hp := hprev v hs.1 hhyps'
                rw [hnd] at hp
                exact hp.2.1.2
            | var _ => rw [hnd] at hs; simp at hs
            | bot => rw [hnd] at hs; simp at hs
            | imp _ _ => rw [hnd] at hs; simp at hs
            | disj _ _ => rw [hnd] at hs; simp at hs
        | conjER v =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [NMIPCStep.node] at hhyps ⊢
            cases hnd : (prev.getD v (.bot, [])).1 with
            | conj a b =>
                have hhyps' : ∀ θ ∈ (prev.getD v (.bot, [])).2, P θ ∧ slashedIPC P θ :=
                  fun θ hθ => by have hh := hhyps θ; rw [hnd] at hh; exact hh hθ
                have hp := hprev v hs.1 hhyps'
                rw [hnd] at hp
                exact hp.2.2.2
            | var _ => rw [hnd] at hs; simp at hs
            | bot => rw [hnd] at hs; simp at hs
            | imp _ _ => rw [hnd] at hs; simp at hs
            | disj _ _ => rw [hnd] at hs; simp at hs
        | disjIL v β =>
            have hv_lt : v < prev.length := of_decide_eq_true hv.1
            exact Or.inl (hprev v hv_lt hhyps)
        | disjIR α v =>
            have hv_lt : v < prev.length := of_decide_eq_true hv.1
            exact Or.inr (hprev v hv_lt hhyps)
        | disjE v₀ v₁ α v₂ β =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨⟨⟨hv₀, hv₁⟩, hv₂⟩, hdisj⟩, hsame⟩
            dsimp only [NMIPCStep.node] at hhyps ⊢
            have hp0 := hprev v₀ hv₀ (fun θ hθ =>
              hhyps θ (List.mem_append_left _ (List.mem_append_left _ hθ)))
            rw [hdisj] at hp0
            rcases hp0.2 with hα | hβ
            · have hp1 := hprev v₁ hv₁ (fun θ hθ => by
                by_cases heq : θ = α
                · exact heq ▸ hα
                · exact hhyps θ (List.mem_append_left _ (List.mem_append_right _
                    (List.mem_filter.mpr ⟨hθ, decide_eq_true heq⟩))))
              exact hp1.2
            · have hp2 := hprev v₂ hv₂ (fun θ hθ => by
                by_cases heq : θ = β
                · exact heq ▸ hβ
                · exact hhyps θ (List.mem_append_right _
                    (List.mem_filter.mpr ⟨hθ, decide_eq_true heq⟩)))
              rw [← hsame] at hp2
              exact hp2.2
        | efq v _ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have hbot := hprev v hs.1 hhyps
            rw [hs.2] at hbot
            exact False.elim hbot.2

/-- **Aczel `P`-Slash Soundness for `NM-IPC` (`NMIPCDAG`).** -/
theorem nmIPC_slash_sound {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal)
    (P : IPCForm → Prop)
    (hclosed : ∀ r ∈ nmIPCRules π, (∀ θ ∈ r.hyps, P θ) → P r.conc)
    (hΓ : ∀ θ ∈ Γ, P θ ∧ slashedIPC P θ) :
    P goal ∧ slashedIPC P goal := by
  have hall := nmIPCSteps_slash_inv P π.steps [] π.valid
    (fun nd hnd => hclosed ⟨nd.1, nd.2⟩ (List.mem_map.mpr ⟨nd, hnd, rfl⟩))
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (nmIPCRun [] π.steps).length := by
    rw [nmIPCRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast := hall (π.steps.length - 1) hlt (fun θ hθ => hΓ θ (π.last_hyps θ hθ))
  rw [π.last_form] at hlast
  exact hlast

/-- Classical soundness of every node in `nmIPCRun [] steps` under any Boolean assignment `ρ`. -/
theorem nmIPCRun_classical_node_sound (steps : List NMIPCStep) (hv : nmIPCStepsValid [] steps = true)
    (ρ : Nat → Bool) :
    ∀ nd ∈ nmIPCRun [] steps, (∀ θ ∈ nd.2, θ.eval ρ = true) → nd.1.eval ρ = true := by
  let M := KripkeModel.singleton ρ
  let w0 := KripkeModel.singletonWorld ρ
  have hs := nmIPCSteps_sound_inv_aux M steps [] hv
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  intro nd hnd hhyps
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hnd
  have hi' : i < (nmIPCRun [] steps).length := hi
  have hnd_eq : (nmIPCRun [] steps).getD i (.bot, []) = nd := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]
  have hforces := hs i hi' w0 (fun θ hθ => by
    rw [forces_singleton_iff_eval ρ θ w0]
    rw [hnd_eq] at hθ
    exact hhyps θ hθ)
  rw [forces_singleton_iff_eval ρ _ w0] at hforces
  rwa [hnd_eq] at hforces
where
  nmIPCSteps_sound_inv_aux (M : KripkeModel) (steps : List NMIPCStep) :
      ∀ prev : List NMIPCNode,
        nmIPCStepsValid prev steps = true →
        (∀ i < prev.length, ∀ w : M.World,
          (∀ α ∈ (prev.getD i (.bot, [])).2, forces M w α) →
          forces M w (prev.getD i (.bot, [])).1) →
        ∀ i < (nmIPCRun prev steps).length, ∀ w : M.World,
          (∀ α ∈ ((nmIPCRun prev steps).getD i (.bot, [])).2, forces M w α) →
          forces M w ((nmIPCRun prev steps).getD i (.bot, [])).1 := by
    induction steps with
    | nil => intro prev _ hprev; exact hprev
    | cons s ss ih =>
        intro prev hv hprev
        rw [nmIPCStepsValid, Bool.and_eq_true] at hv
        apply ih (prev ++ [s.node prev]) hv.2
        intro k hk w hw
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hw ⊢
          exact hprev k hlt w hw
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hw ⊢
          exact NMIPCStep.sound hv.1 hprev w hw

/-!
## 4. Disjunction-Free Feasible Disjunction (`NM-IPC` & `NM_→`)
-/

private def shiftNMIPCStep (offset : Nat) : NMIPCStep → NMIPCStep
  | .leaf α => .leaf α
  | .impI u α => .impI (u + offset) α
  | .impE u₀ u₁ => .impE (u₀ + offset) (u₁ + offset)
  | .conjI u₀ u₁ => .conjI (u₀ + offset) (u₁ + offset)
  | .conjEL u => .conjEL (u + offset)
  | .conjER u => .conjER (u + offset)
  | .disjIL u β => .disjIL (u + offset) β
  | .disjIR α u => .disjIR α (u + offset)
  | .disjE u₀ u₁ α u₂ β => .disjE (u₀ + offset) (u₁ + offset) α (u₂ + offset) β
  | .efq u α => .efq (u + offset) α

private theorem shiftNMIPCStep_inv (p0 : List NMIPCNode) :
    ∀ (steps : List NMIPCStep) (prev : List NMIPCNode),
      nmIPCStepsValid prev steps = true →
      nmIPCStepsValid (p0 ++ prev) (steps.map (shiftNMIPCStep p0.length)) = true ∧
      nmIPCRun (p0 ++ prev) (steps.map (shiftNMIPCStep p0.length)) = p0 ++ nmIPCRun prev steps
  | [], prev, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      rw [nmIPCStepsValid, Bool.and_eq_true] at hv
      have hval : (shiftNMIPCStep p0.length s).isValid (p0 ++ prev) = true := by
        cases s with
        | leaf _ => rfl
        | impI u _ =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            simp [shiftNMIPCStep, NMIPCStep.isValid, List.length_append]; omega
        | impE u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [shiftNMIPCStep, NMIPCStep.isValid]
            simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) (.bot, []) = prev.getD u₀ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            have h1 : (p0 ++ prev).getD (u₁ + p0.length) (.bot, []) = prev.getD u₁ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₁ + p0.length)]
            rw [h0, h1]; exact hs.2
        | conjI u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            simp [shiftNMIPCStep, NMIPCStep.isValid, List.length_append]; omega
        | conjEL u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [shiftNMIPCStep, NMIPCStep.isValid]
            simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, []) = prev.getD u (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            rw [h0]; exact ⟨by omega, hs.2⟩
        | conjER u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [shiftNMIPCStep, NMIPCStep.isValid]
            simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, []) = prev.getD u (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            rw [h0]; exact ⟨by omega, hs.2⟩
        | disjIL u _ =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            simp [shiftNMIPCStep, NMIPCStep.isValid, List.length_append]; omega
        | disjIR _ u =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            simp [shiftNMIPCStep, NMIPCStep.isValid, List.length_append]; omega
        | disjE u₀ u₁ α u₂ β =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [shiftNMIPCStep, NMIPCStep.isValid]
            simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) (.bot, []) = prev.getD u₀ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            have h1 : (p0 ++ prev).getD (u₁ + p0.length) (.bot, []) = prev.getD u₁ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₁ + p0.length)]
            have h2 : (p0 ++ prev).getD (u₂ + p0.length) (.bot, []) = prev.getD u₂ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₂ + p0.length)]
            rw [h0, h1, h2]
            exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, hs.1.2⟩, hs.2⟩
        | efq u _ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [shiftNMIPCStep, NMIPCStep.isValid]
            simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, []) = prev.getD u (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            rw [h0]; exact ⟨by omega, hs.2⟩
      have hnode : (shiftNMIPCStep p0.length s).node (p0 ++ prev) = s.node prev := by
        cases s with
        | leaf _ => rfl
        | impI u _ =>
            dsimp only [shiftNMIPCStep, NMIPCStep.node]
            have hu : u < prev.length := of_decide_eq_true hv.1
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, []) = prev.getD u (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            rw [h0]
        | impE u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) (.bot, []) = prev.getD u₀ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            have h1 : (p0 ++ prev).getD (u₁ + p0.length) (.bot, []) = prev.getD u₁ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₁ + p0.length)]
            dsimp only [shiftNMIPCStep, NMIPCStep.node]; rw [h0, h1]
        | conjI u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) (.bot, []) = prev.getD u₀ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            have h1 : (p0 ++ prev).getD (u₁ + p0.length) (.bot, []) = prev.getD u₁ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₁ + p0.length)]
            dsimp only [shiftNMIPCStep, NMIPCStep.node]; rw [h0, h1]
        | conjEL u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, []) = prev.getD u (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            dsimp only [shiftNMIPCStep, NMIPCStep.node]; rw [h0]
        | conjER u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, []) = prev.getD u (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            dsimp only [shiftNMIPCStep, NMIPCStep.node]; rw [h0]
        | disjIL u _ =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, []) = prev.getD u (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            dsimp only [shiftNMIPCStep, NMIPCStep.node]; rw [h0]
        | disjIR _ u =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, []) = prev.getD u (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            dsimp only [shiftNMIPCStep, NMIPCStep.node]; rw [h0]
        | disjE u₀ u₁ α u₂ β =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) (.bot, []) = prev.getD u₀ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            have h1 : (p0 ++ prev).getD (u₁ + p0.length) (.bot, []) = prev.getD u₁ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₁ + p0.length)]
            have h2 : (p0 ++ prev).getD (u₂ + p0.length) (.bot, []) = prev.getD u₂ (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₂ + p0.length)]
            dsimp only [shiftNMIPCStep, NMIPCStep.node]; rw [h0, h1, h2]
        | efq u _ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, []) = prev.getD u (.bot, []) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            dsimp only [shiftNMIPCStep, NMIPCStep.node]; rw [h0]
      have ih := shiftNMIPCStep_inv p0 ss (prev ++ [s.node prev]) hv.2
      have ih1 : nmIPCStepsValid ((p0 ++ prev) ++ [(shiftNMIPCStep p0.length s).node (p0 ++ prev)])
          (ss.map (shiftNMIPCStep p0.length)) = true := by
        rw [List.append_assoc, hnode]; exact ih.1
      have ih2 : nmIPCRun ((p0 ++ prev) ++ [(shiftNMIPCStep p0.length s).node (p0 ++ prev)])
          (ss.map (shiftNMIPCStep p0.length)) = p0 ++ nmIPCRun (prev ++ [s.node prev]) ss := by
        rw [List.append_assoc, hnode]; exact ih.2
      rw [List.map_cons, nmIPCStepsValid, hval, Bool.true_and, nmIPCRun]
      exact ⟨ih1, ih2⟩

private theorem nmIPCStepsValid_take (n : Nat) :
    ∀ (steps : List NMIPCStep) (prev : List NMIPCNode),
      nmIPCStepsValid prev steps = true →
      nmIPCStepsValid prev (steps.take n) = true := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro steps prev hv
      cases steps with
      | nil => rfl
      | cons s ss =>
          rw [List.take_succ_cons, nmIPCStepsValid, Bool.and_eq_true]
          rw [nmIPCStepsValid, Bool.and_eq_true] at hv
          exact ⟨hv.1, ih ss (prev ++ [s.node prev]) hv.2⟩

private theorem nmIPCRun_take_eq :
    ∀ (n : Nat) (steps : List NMIPCStep) (prev : List NMIPCNode),
      (nmIPCRun prev (steps.take n)).length = prev.length + min n steps.length ∧
      ∀ k < prev.length + min n steps.length,
        (nmIPCRun prev (steps.take n)).getD k (.bot, []) =
          (nmIPCRun prev steps).getD k (.bot, []) := by
  intro n
  induction n with
  | zero =>
      intro steps prev
      refine ⟨by simp [nmIPCRun_length], fun k hk => ?_⟩
      simp only [List.take_zero, nmIPCRun, Nat.zero_min, Nat.add_zero] at hk ⊢
      obtain ⟨tail, htail⟩ := nmIPCRun_exists_tail steps prev
      conv_rhs =>
        rw [htail, List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
          ← List.getD_eq_getElem?_getD]
  | succ n ih =>
      intro steps prev
      cases steps with
      | nil => simp [nmIPCRun]
      | cons s ss =>
          simp only [List.take_succ_cons, nmIPCRun, List.length_cons, Nat.succ_min_succ]
          have h := ih ss (prev ++ [s.node prev])
          rw [List.length_append, List.length_singleton] at h
          exact ⟨by omega, fun k hk => h.2 k (by omega)⟩

private def dischargeHypsSteps (idx : Nat) : List IPCForm → List NMIPCStep
  | [] => []
  | δ :: δs => .impI idx δ :: dischargeHypsSteps (idx + 1) δs

private theorem dischargeHypsSteps_length (δs : List IPCForm) (idx : Nat) :
    (dischargeHypsSteps idx δs).length = δs.length := by
  induction δs generalizing idx with
  | nil => rfl
  | cons _ _ ih => simp [dischargeHypsSteps, ih]

private theorem dischargeHypsSteps_spec (φ : IPCForm) (Δ : List IPCForm) :
    ∀ (δs : List IPCForm) (pCur : List NMIPCNode) (k : Nat),
      pCur.length = k + 1 →
      pCur.getD k (.bot, []) = (φ, Δ) →
      nmIPCStepsValid pCur (dischargeHypsSteps k δs) = true ∧
      (nmIPCRun pCur (dischargeHypsSteps k δs)).length = pCur.length + δs.length ∧
      ((nmIPCRun pCur (dischargeHypsSteps k δs)).getD (k + δs.length) (.bot, [])).1 =
        (δs.foldl (fun acc δ => .imp δ acc) φ) ∧
      ∀ θ ∈ ((nmIPCRun pCur (dischargeHypsSteps k δs)).getD (k + δs.length) (.bot, [])).2,
        θ ∈ Δ ∧ θ ∉ δs := by
  intro δs
  induction δs generalizing φ Δ with
  | nil =>
      intro pCur k hklen hget
      simp only [dischargeHypsSteps, nmIPCStepsValid, nmIPCRun, List.length_nil, Nat.add_zero,
        List.foldl_nil]
      refine ⟨trivial, trivial, ?_, ?_⟩
      · rw [hget]
      · intro θ hθ; rw [hget] at hθ; exact ⟨hθ, fun h => False.elim (List.not_mem_nil h)⟩
  | cons δ δs ih =>
      intro pCur k hklen hget
      dsimp only [dischargeHypsSteps]
      have hlen_gt : k < pCur.length := by omega
      have hval1 : (NMIPCStep.impI k δ).isValid pCur = true := decide_eq_true hlen_gt
      let nd1 := NMIPCStep.node pCur (.impI k δ)
      let p1 := pCur ++ [nd1]
      have hp1_len : p1.length = (k + 1) + 1 := by simp [p1, hklen]
      have hp1_get : p1.getD (k + 1) (.bot, []) =
          (IPCForm.imp δ φ, Δ.filter (fun θ => decide (θ ≠ δ))) := by
        dsimp only [p1]
        have hk_eq : k + 1 = pCur.length := hklen.symm
        rw [hk_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        dsimp only [nd1, NMIPCStep.node]
        rw [hget]
      obtain ⟨ihv, ihl, ihf, ihh⟩ :=
        ih (IPCForm.imp δ φ) (Δ.filter (fun θ => decide (θ ≠ δ))) p1 (k + 1) hp1_len hp1_get
      refine ⟨by dsimp only [nmIPCStepsValid]; rw [Bool.and_eq_true]; exact ⟨hval1, ihv⟩,
        by rw [nmIPCRun, ihl]; simp [p1, List.length_cons]; omega, ?_, ?_⟩
      · rw [nmIPCRun, List.foldl_cons]
        have hidx : k + (δ :: δs).length = (k + 1) + δs.length := by
          simp only [List.length_cons]; omega
        rw [hidx]; exact ihf
      · intro θ hθ
        rw [nmIPCRun] at hθ
        have hidx : k + (δ :: δs).length = (k + 1) + δs.length := by
          simp only [List.length_cons]; omega
        rw [hidx] at hθ
        obtain ⟨hfilt, hnot⟩ := ihh θ hθ
        have hf := List.mem_filter.mp hfilt
        refine ⟨hf.1, fun hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact (of_decide_eq_true hf.2) rfl
        · exact hnot hm'

private def applyHypsSteps (curIdx : Nat) : List Nat → List NMIPCStep
  | [] => []
  | u :: us => .impE curIdx u :: applyHypsSteps (curIdx + 1) us

private theorem applyHypsSteps_length (us : List Nat) (curIdx : Nat) :
    (applyHypsSteps curIdx us).length = us.length := by
  induction us generalizing curIdx with
  | nil => rfl
  | cons _ _ ih => simp [applyHypsSteps, ih]

private theorem applyHypsSteps_spec (p0 : List NMIPCNode) :
    ∀ (pairs : List (IPCForm × Nat)) (φ : IPCForm) (Δ : List IPCForm)
      (pCur : List NMIPCNode) (k : Nat),
      pCur.length = k + 1 →
      (∃ tail, pCur = p0 ++ tail) →
      pCur.getD k (.bot, []) = ((pairs.map Prod.fst).foldr IPCForm.imp φ, Δ) →
      (∀ pr ∈ pairs, pr.2 < p0.length ∧ p0.getD pr.2 (.bot, []) = (pr.1, [])) →
      nmIPCStepsValid pCur (applyHypsSteps k (pairs.map Prod.snd)) = true ∧
      (nmIPCRun pCur (applyHypsSteps k (pairs.map Prod.snd))).length = pCur.length + pairs.length ∧
      ((nmIPCRun pCur (applyHypsSteps k (pairs.map Prod.snd))).getD
        (k + pairs.length) (.bot, [])).1 = φ ∧
      ((nmIPCRun pCur (applyHypsSteps k (pairs.map Prod.snd))).getD
        (k + pairs.length) (.bot, [])).2 = Δ := by
  intro pairs
  induction pairs with
  | nil =>
      intro φ Δ pCur k hk _ hget _
      simp only [List.map_nil, applyHypsSteps, nmIPCStepsValid, nmIPCRun, List.length_nil,
        Nat.add_zero] at *
      dsimp only [List.foldr] at hget
      exact ⟨trivial, trivial, by rw [hget], by rw [hget]⟩
  | cons pr rest ih =>
      intro φ Δ pCur k hk ⟨tail, hpref⟩ hget hpairs
      obtain ⟨hpr_lt, hpr_get⟩ := hpairs pr List.mem_cons_self
      have hk_lt : k < pCur.length := by omega
      have hpr_lt_cur : pr.2 < pCur.length := by
        rw [hpref, List.length_append]; omega
      have hpr_cur : pCur.getD pr.2 (.bot, []) = (pr.1, []) := by
        rw [hpref, List.getD_eq_getElem?_getD, List.getElem?_append_left hpr_lt,
          ← List.getD_eq_getElem?_getD]
        exact hpr_get
      have hval1 : (NMIPCStep.impE k pr.2).isValid pCur = true := by
        dsimp only [NMIPCStep.isValid]
        rw [hget, hpr_cur]
        simp [hk_lt, hpr_lt_cur]
      let nd1 := NMIPCStep.node pCur (.impE k pr.2)
      let p1 := pCur ++ [nd1]
      have hp1_len : p1.length = (k + 1) + 1 := by simp [p1, hk]
      have hp1_get : p1.getD (k + 1) (.bot, []) = ((rest.map Prod.fst).foldr IPCForm.imp φ, Δ) := by
        dsimp only [p1]
        have hk_eq : k + 1 = pCur.length := hk.symm
        rw [hk_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        dsimp only [nd1, NMIPCStep.node]
        rw [hget, hpr_cur]
        simp only [List.map_cons, List.foldr_cons, List.append_nil]
      have ih_res := ih φ Δ p1 (k + 1) hp1_len
        ⟨tail ++ [nd1], by dsimp only [p1]; rw [hpref, List.append_assoc]⟩
        hp1_get (fun q hq => hpairs q (List.mem_cons_of_mem _ hq))
      have hidx : k + (pr :: rest).length = (k + 1) + rest.length := by
        simp only [List.length_cons]; omega
      refine ⟨by
          rw [List.map_cons, applyHypsSteps, nmIPCStepsValid, Bool.and_eq_true]
          exact ⟨hval1, ih_res.1⟩,
        by
          rw [List.map_cons, applyHypsSteps, nmIPCRun, ih_res.2.1]
          simp [p1, List.length_cons]; omega,
        ?_, ?_⟩
      · rw [List.map_cons, applyHypsSteps, nmIPCRun, hidx]; exact ih_res.2.2.1
      · rw [List.map_cons, applyHypsSteps, nmIPCRun, hidx]; exact ih_res.2.2.2

private def proofFromActiveStep {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal)
    (v : Nat) (hv : v < π.steps.length)
    (acc : List NMIPCStep) (hacc : nmIPCStepsValid [] acc = true)
    (pairs : List (IPCForm × Nat))
    (hpairs_cov : ∀ θ ∈ ((nmIPCRun [] π.steps).getD v (.bot, [])).2, ∃ pr ∈ pairs, pr.1 = θ)
    (hpairs_ok : ∀ pr ∈ pairs, pr.2 < acc.length ∧
      (nmIPCRun [] acc).getD pr.2 (.bot, []) = (pr.1, [])) :
    { ext : List NMIPCStep //
      nmIPCStepsValid [] (acc ++ ext) = true ∧
      1 ≤ ext.length ∧
      ext.length ≤ 3 * π.steps.length + 1 ∧
      ((nmIPCRun [] (acc ++ ext)).getD (acc.length + ext.length - 1) (.bot, []) =
        (((nmIPCRun [] π.steps).getD v (.bot, [])).1, [])) } := by
  let p0 := nmIPCRun [] acc
  have hp0_len : p0.length = acc.length := by simp [p0, nmIPCRun_length]
  -- Restrict `pairs` to distinct formulas in `((nmIPCRun [] π.steps).getD v (.bot, [])).2`
  -- Wait: `pairs` might be larger than `t`, so filter `pairs`? No, instead filter `U := ...`?
  -- Wait: if we pick for each `θ ∈ ((nmIPCRun [] π.steps).getD v (.bot, [])).2`? No, `Δ_v` could have duplicates!
  -- Filter `((nmIPCRun [] π.steps).map Prod.fst)` (`≤ t` elements!) to those in `Δ_v`, and look up in `pairs`!
  let nd := (nmIPCRun [] π.steps).getD v (.bot, [])
  let neededPairs : List (IPCForm × Nat) :=
    ((nmIPCRun [] π.steps).map Prod.fst).filterMap (fun θ =>
      if θ ∈ nd.2 then pairs.find? (fun pr => decide (pr.1 = θ)) else none)
  have hneeded_len : neededPairs.length ≤ π.steps.length := by
    have h1 := List.length_filterMap_le
      (fun θ => if θ ∈ nd.2 then pairs.find? (fun pr => decide (pr.1 = θ)) else none)
      ((nmIPCRun [] π.steps).map Prod.fst)
    rw [List.length_map, nmIPCRun_length, List.length_nil, Nat.zero_add] at h1
    exact h1
  have hneeded_ok : ∀ pr ∈ neededPairs, pr.2 < p0.length ∧ p0.getD pr.2 (.bot, []) = (pr.1, []) := by
    intro pr hpr
    rw [List.mem_filterMap] at hpr
    obtain ⟨θ, _, hopt⟩ := hpr
    by_cases hm_nd : θ ∈ nd.2
    · simp only [hm_nd, ↓reduceIte] at hopt
      obtain ⟨hlt, hget⟩ := hpairs_ok pr (List.mem_of_find?_eq_some hopt)
      rw [hp0_len]; exact ⟨hlt, hget⟩
    · simp [hm_nd] at hopt
  have hneeded_cov : ∀ θ ∈ nd.2, θ ∈ neededPairs.map Prod.fst := by
    intro θ hθ
    have hsub := nmRun_mem_concs_imp_ipc π v hv θ hθ
    rw [List.mem_map]
    obtain ⟨pr, hpr, rfl⟩ := hpairs_cov θ hθ
    have hfind : (pairs.find? (fun x => decide (x.1 = pr.1))).isSome = true :=
      List.find?_isSome.mpr ⟨pr, hpr, decide_eq_true rfl⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hfind
    have hq_mem : q ∈ neededPairs := by
      rw [List.mem_filterMap]
      refine ⟨pr.1, hsub, ?_⟩
      simp [hθ, hq]
    have hq1 : q.1 = pr.1 :=
      of_decide_eq_true (List.find?_some (p := fun x : IPCForm × Nat => decide (x.1 = pr.1)) hq)
    exact ⟨q, hq_mem, hq1⟩
  let prefSteps := (π.steps.take (v + 1)).map (shiftNMIPCStep p0.length)
  have hpref_len : prefSteps.length = v + 1 := by
    dsimp only [prefSteps]; rw [List.length_map, List.length_take]; omega
  have htake_valid : nmIPCStepsValid [] (π.steps.take (v + 1)) = true :=
    nmIPCStepsValid_take (v + 1) π.steps [] π.valid
  obtain ⟨hsh_val, hsh_run⟩ := shiftNMIPCStep_inv p0 (π.steps.take (v + 1)) [] htake_valid
  rw [List.append_nil] at hsh_val hsh_run
  let p1 := nmIPCRun p0 prefSteps
  have hp1_len : p1.length = p0.length + (v + 1) := by
    dsimp only [p1, prefSteps]; rw [hsh_run, List.length_append, (nmIPCRun_take_eq (v + 1) π.steps []).1]
    simp [Nat.min_eq_left (by omega : v + 1 ≤ π.steps.length)]
  have hp1_get : p1.getD (p0.length + v) (.bot, []) = nd := by
    dsimp only [p1, prefSteps]
    rw [hsh_run, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : p0.length ≤ p0.length + v),
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    have htk := (nmIPCRun_take_eq (v + 1) π.steps []).2 v (by
      simp [Nat.min_eq_left (by omega : v + 1 ≤ π.steps.length)])
    exact htk
  let hypsList := neededPairs.map Prod.fst
  let disSteps := dischargeHypsSteps (p0.length + v) hypsList
  obtain ⟨hdis_val, hdis_len, hdis_form, hdis_hyps⟩ :=
    dischargeHypsSteps_spec nd.1 nd.2 hypsList p1 (p0.length + v) (by omega) hp1_get
  let p2 := nmIPCRun p1 disSteps
  have hp2_len : p2.length = (p0.length + v + hypsList.length) + 1 := by
    dsimp only [p2]; rw [hdis_len, hp1_len]; omega
  have hp2_hyps_nil : (p2.getD (p0.length + v + hypsList.length) (.bot, [])).2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro θ hθ
    obtain ⟨hmem, hnot⟩ := hdis_hyps θ hθ
    exact hnot (hneeded_cov θ hmem)
  have hp2_form_rev : (p2.getD (p0.length + v + hypsList.length) (.bot, [])).1 =
      (neededPairs.reverse.map Prod.fst).foldr IPCForm.imp nd.1 := by
    rw [hdis_form, List.map_reverse, List.foldr_reverse]
  have hp2_get : p2.getD (p0.length + v + hypsList.length) (.bot, []) =
      ((neededPairs.reverse.map Prod.fst).foldr IPCForm.imp nd.1, []) :=
    Prod.ext hp2_form_rev hp2_hyps_nil
  have hp2_pref : ∃ tail, p2 = p0 ++ tail := by
    obtain ⟨t2, ht2⟩ := nmIPCRun_exists_tail disSteps p1
    have hp1_eq : p1 = p0 ++ nmIPCRun [] (π.steps.take (v + 1)) := hsh_run
    exact ⟨nmIPCRun [] (π.steps.take (v + 1)) ++ t2,
      by rw [show p2 = nmIPCRun p1 disSteps from rfl, ht2, hp1_eq, List.append_assoc]⟩
  let appSteps := applyHypsSteps (p0.length + v + hypsList.length) (neededPairs.reverse.map Prod.snd)
  obtain ⟨happ_val, happ_len, happ_form, happ_hyps⟩ :=
    applyHypsSteps_spec p0 neededPairs.reverse nd.1 [] p2 (p0.length + v + hypsList.length)
      hp2_len hp2_pref hp2_get (fun pr hpr => hneeded_ok pr (List.mem_reverse.mp hpr))
  let ext := prefSteps ++ disSteps ++ appSteps
  have hhyps_len : hypsList.length = neededPairs.length := by simp [hypsList]
  have hrev_len : neededPairs.reverse.length = neededPairs.length := List.length_reverse
  have hext_len : ext.length = v + 1 + hypsList.length + neededPairs.reverse.length := by
    dsimp only [ext, appSteps, disSteps, hypsList]
    rw [List.length_append, List.length_append, hpref_len, dischargeHypsSteps_length,
      applyHypsSteps_length, List.length_map, List.length_map]
  refine ⟨ext, ?_, ?_, ?_, ?_⟩
  · have hp1_run : nmIPCRun [] (acc ++ prefSteps) = p1 := by rw [nmIPCRun_append]
    have hp2_run : nmIPCRun [] (acc ++ prefSteps ++ disSteps) = p2 := by
      rw [nmIPCRun_append, hp1_run]
    rw [show acc ++ ext = acc ++ prefSteps ++ disSteps ++ appSteps by simp [ext, List.append_assoc]]
    rw [nmIPCStepsValid_append, nmIPCStepsValid_append, nmIPCStepsValid_append, hacc,
      Bool.true_and, show nmIPCRun [] acc = p0 from rfl, hsh_val, Bool.true_and,
      hp1_run, hdis_val, Bool.true_and, hp2_run, happ_val]
  · rw [hext_len]; omega
  · omega
  · have hrun_eq : nmIPCRun [] (acc ++ ext) = nmIPCRun p2 appSteps := by
      rw [show acc ++ ext = acc ++ prefSteps ++ disSteps ++ appSteps by simp [ext, List.append_assoc]]
      rw [nmIPCRun_append, nmIPCRun_append, nmIPCRun_append]
    have hidx_eq : acc.length + ext.length - 1 =
        (p0.length + v + hypsList.length) + neededPairs.reverse.length := by
      rw [hp0_len, hext_len]; omega
    rw [hrun_eq, hidx_eq]
    exact Prod.ext happ_form happ_hyps
where
  nmRun_mem_concs_imp_ipc {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal)
      (v : Nat) (hv : v < π.steps.length) :
      ∀ θ ∈ ((nmIPCRun [] π.steps).getD v (.bot, [])).2,
        θ ∈ (nmIPCRun [] π.steps).map Prod.fst := by
    intro θ hθ
    have hnd_mem : (nmIPCRun [] π.steps).getD v (.bot, []) ∈ nmIPCRun [] π.steps := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [nmIPCRun_length, List.length_nil, Nat.zero_add]; exact hv),
        Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨nd', hnd', hconc⟩ :=
      nmIPCRun_hyps_sub_formulas π.steps [] (fun _ h => by cases h) π.valid _ hnd_mem θ hθ
    exact List.mem_map.mpr ⟨nd', hnd', hconc⟩

private theorem boolCountTrue_diff_range_aux :
    ∀ (prevAct newAct : List Bool),
      prevAct.length = newAct.length →
      (∀ v < prevAct.length, prevAct.getD v false = true → newAct.getD v false = true) →
      boolCountTrue prevAct +
        ((List.range prevAct.length).filter (fun v => !prevAct.getD v false && newAct.getD v false)).length =
        boolCountTrue newAct := by
  intro prevAct
  induction prevAct with
  | nil =>
      intro newAct hlen _
      cases newAct with
      | nil => simp [boolCountTrue]
      | cons => simp at hlen
  | cons p ps ih =>
      intro newAct hlen hmono
      cases newAct with
      | nil => simp at hlen
      | cons q qs =>
          simp only [List.length_cons] at hlen
          have hmono_tail : ∀ v < ps.length, ps.getD v false = true → qs.getD v false = true :=
            fun v hv h => hmono (v + 1) (by simp only [List.length_cons]; omega) h
          have ih' := ih qs (by omega) hmono_tail
          have hrange : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
            intro n
            induction n with
            | zero => rfl
            | succ m ihm =>
                conv_lhs => rw [List.range_succ, ihm]
                conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append]
          rw [List.length_cons, hrange ps.length, List.filter_cons, List.filter_map]
          have hpq : p = true → q = true := hmono 0 (by simp)
          cases p <;> cases q
          all_goals simp [boolCountTrue] at hpq ⊢
          · simp only [← List.getD_eq_getElem?_getD]
            have hfeq : List.filter
                ((fun v => !(false :: ps).getD v false && (false :: qs).getD v false) ∘ Nat.succ)
                (List.range ps.length) =
                List.filter (fun v => !ps.getD v false && qs.getD v false) (List.range ps.length) := rfl
            rw [hfeq]; omega
          · simp only [← List.getD_eq_getElem?_getD]
            have hfeq : List.filter
                ((fun v => !(false :: ps).getD v false && (true :: qs).getD v false) ∘ Nat.succ)
                (List.range ps.length) =
                List.filter (fun v => !ps.getD v false && qs.getD v false) (List.range ps.length) := rfl
            rw [hfeq]; omega
          · simp only [← List.getD_eq_getElem?_getD]
            have hfeq : List.filter
                ((fun v => !(true :: ps).getD v false && (true :: qs).getD v false) ∘ Nat.succ)
                (List.range ps.length) =
                List.filter (fun v => !ps.getD v false && qs.getD v false) (List.range ps.length) := rfl
            rw [hfeq]; omega

private def compileActiveRound {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal)
    (acc : List NMIPCStep) (hacc : nmIPCStepsValid [] acc = true)
    (pairs : List (IPCForm × Nat))
    (hpairs_ok : ∀ pr ∈ pairs, pr.2 < acc.length ∧
      (nmIPCRun [] acc).getD pr.2 (.bot, []) = (pr.1, []))
    (prevAct newAct : List Bool)
    (hprev_len : prevAct.length = π.steps.length)
    (hnew_len : newAct.length = π.steps.length)
    (hprev_cov : ∀ v < π.steps.length, prevAct.getD v false = true →
      ∃ pr ∈ pairs, pr.1 = ((nmIPCRun [] π.steps).getD v (.bot, [])).1)
    (hstep_req : ∀ v < π.steps.length, prevAct.getD v false = false →
      newAct.getD v false = true →
      ∀ θ ∈ ((nmIPCRun [] π.steps).getD v (.bot, [])).2, ∃ pr ∈ pairs, pr.1 = θ) :
    ∀ (vs : List Nat), (∀ v ∈ vs, v < π.steps.length) →
    { r : List NMIPCStep × List (IPCForm × Nat) //
      nmIPCStepsValid [] r.1 = true ∧
      r.1.length ≤ acc.length +
        (vs.filter (fun v => !prevAct.getD v false && newAct.getD v false)).length *
          (3 * π.steps.length + 1) ∧
      (∀ pr ∈ r.2, pr.2 < r.1.length ∧
        (nmIPCRun [] r.1).getD pr.2 (.bot, []) = (pr.1, [])) ∧
      (∀ pr ∈ pairs, pr ∈ r.2) ∧
      (∀ v ∈ vs, newAct.getD v false = true →
        ∃ pr ∈ r.2, pr.1 = ((nmIPCRun [] π.steps).getD v (.bot, [])).1) }
  | [], _ =>
      ⟨(acc, pairs), hacc, by simp, hpairs_ok, fun _ h => h, fun _ h => by cases h⟩
  | v :: vs, hvs => by
      have hv : v < π.steps.length := hvs v List.mem_cons_self
      obtain ⟨⟨acc1, pairs1⟩, hacc1, hlen1, hpairs1_ok, hpairs1_sub, hcov1⟩ :=
        compileActiveRound π acc hacc pairs hpairs_ok prevAct newAct hprev_len hnew_len
          hprev_cov hstep_req vs (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
      dsimp only at hacc1 hlen1 hpairs1_ok hpairs1_sub hcov1
      rw [List.filter_cons]
      by_cases halready : prevAct.getD v false = true
      · have hfilt : (!prevAct.getD v false && newAct.getD v false) = false := by
          rw [halready]; rfl
        simp only [hfilt, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(acc1, pairs1), hacc1, hlen1, hpairs1_ok, hpairs1_sub, ?_⟩
        intro u hu hnewu
        rcases List.mem_cons.mp hu with rfl | hus
        · obtain ⟨pr, hpr, hpr1⟩ := hprev_cov u hv halready
          exact ⟨pr, hpairs1_sub pr hpr, hpr1⟩
        · exact hcov1 u hus hnewu
      · by_cases hact_v : newAct.getD v false = true
        · have hfalse : prevAct.getD v false = false := Bool.eq_false_iff.mpr halready
          have hfilt : (!prevAct.getD v false && newAct.getD v false) = true := by
            rw [hfalse, hact_v]; rfl
          simp only [hfilt, ↓reduceIte, List.length_cons]
          have hreq := hstep_req v hv hfalse hact_v
          have hcov_1 : ∀ θ ∈ ((nmIPCRun [] π.steps).getD v (.bot, [])).2,
              ∃ pr ∈ pairs1, pr.1 = θ := fun θ hθ => by
            obtain ⟨pr, hpr, hpr1⟩ := hreq θ hθ
            exact ⟨pr, hpairs1_sub pr hpr, hpr1⟩
          obtain ⟨ext, hext_val, hext_pos, hext_len, hext_get⟩ :=
            proofFromActiveStep π v hv acc1 hacc1 pairs1 hcov_1 hpairs1_ok
          let newPr : IPCForm × Nat :=
            (((nmIPCRun [] π.steps).getD v (.bot, [])).1, acc1.length + ext.length - 1)
          have hnew_lt : newPr.2 < (acc1 ++ ext).length := by
            dsimp only [newPr]
            rw [List.length_append]; omega
          have hmul : (List.filter (fun v => !prevAct.getD v false && newAct.getD v false) vs).length *
              (3 * π.steps.length + 1) + (3 * π.steps.length + 1) =
              ((List.filter (fun v => !prevAct.getD v false && newAct.getD v false) vs).length + 1) *
                (3 * π.steps.length + 1) := by ring
          refine ⟨(acc1 ++ ext, newPr :: pairs1), hext_val,
            by rw [List.length_append, ← hmul]; omega, ?_, ?_, ?_⟩
          · intro pr hpr
            rcases List.mem_cons.mp hpr with rfl | hpr1
            · exact ⟨hnew_lt, hext_get⟩
            · obtain ⟨hlt, hget⟩ := hpairs1_ok pr hpr1
              refine ⟨by rw [List.length_append]; omega, ?_⟩
              rw [nmIPCRun_append, List.getD_eq_getElem?_getD]
              obtain ⟨tail_r, htail_r⟩ := nmIPCRun_exists_tail ext (nmIPCRun [] acc1)
              rw [htail_r,
                List.getElem?_append_left (by rw [nmIPCRun_length, List.length_nil, Nat.zero_add]; exact hlt),
                ← List.getD_eq_getElem?_getD]
              exact hget
          · intro pr hpr
            exact List.mem_cons_of_mem _ (hpairs1_sub pr hpr)
          · intro u hu hnewu
            rcases List.mem_cons.mp hu with rfl | hus
            · exact ⟨newPr, List.mem_cons_self, rfl⟩
            · obtain ⟨pr, hpr, hpr1⟩ := hcov1 u hus hnewu
              exact ⟨pr, List.mem_cons_of_mem _ hpr, hpr1⟩
        · have hfalse2 : newAct.getD v false = false := Bool.eq_false_iff.mpr hact_v
          have hfilt : (!prevAct.getD v false && newAct.getD v false) = false := by
            rw [hfalse2]; simp
          simp only [hfilt, Bool.false_eq_true, ↓reduceIte]
          refine ⟨(acc1, pairs1), hacc1, hlen1, hpairs1_ok, hpairs1_sub, ?_⟩
          intro u hu hnewu
          rcases List.mem_cons.mp hu with rfl | hus
          · exact False.elim (hact_v hnewu)
          · exact hcov1 u hus hnewu

private def compileActiveRounds {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal) :
    ∀ k : Nat,
    { r : List NMIPCStep × List (IPCForm × Nat) //
      nmIPCStepsValid [] r.1 = true ∧
      r.1.length ≤ boolCountTrue (clPiIter (nmIPCRules π) (fun _ => false) k) *
        (3 * π.steps.length + 1) ∧
      (∀ pr ∈ r.2, pr.2 < r.1.length ∧
        (nmIPCRun [] r.1).getD pr.2 (.bot, []) = (pr.1, [])) ∧
      (∀ v < π.steps.length,
        (clPiIter (nmIPCRules π) (fun _ => false) k).getD v false = true →
        ∃ pr ∈ r.2, pr.1 = ((nmIPCRun [] π.steps).getD v (.bot, [])).1) }
  | 0 =>
      ⟨([], []), rfl, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h),
        fun v hv h => by
          simp only [clPiIter, List.getD_eq_getElem?_getD, List.getElem?_replicate,
            show v < (nmIPCRules π).length from by rw [nmIPCRules_length]; exact hv,
            ↓reduceIte, Option.getD_some] at h
          cases h⟩
  | k + 1 => by
      let rules := nmIPCRules π
      have hrlen : rules.length = π.steps.length := nmIPCRules_length π
      let prevAct := clPiIter rules (fun _ => false) k
      let newAct := clPiStep rules (fun _ => false) prevAct
      have hprev_len : prevAct.length = π.steps.length := by
        dsimp only [prevAct]; rw [← hrlen, clPiIterate_length]
      have hnew_len : newAct.length = π.steps.length := by
        dsimp only [newAct]; rw [clPiStep_length, hrlen]
      have hmono_act : ∀ v < prevAct.length, prevAct.getD v false = true → newAct.getD v false = true := by
        intro v hv hget
        rw [hprev_len, ← hrlen] at hv
        exact clPiStep_mono_act rules (fun _ => false) prevAct v hv hget
      obtain ⟨⟨accK, pairsK⟩, haccK, hlenK, hpairsK_ok, hcovK⟩ := compileActiveRounds π k
      have hstep_req : ∀ v < π.steps.length, prevAct.getD v false = false →
          newAct.getD v false = true →
          ∀ θ ∈ ((nmIPCRun [] π.steps).getD v (.bot, [])).2, ∃ pr ∈ pairsK, pr.1 = θ := by
        intro v hv hprev_f hnew_t θ hθ
        have hv_r : v < rules.length := by rw [hrlen]; exact hv
        have hstep := hnew_t
        simp only [newAct, clPiStep, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hv_r, Option.map_some, Option.getD_some,
          List.getElem?_eq_getElem hv_r, Bool.or_eq_true, List.all_eq_true] at hstep
        rcases hstep with hcur | hhyps
        · exfalso; rw [List.getD_eq_getElem?_getD] at hprev_f; rw [hcur] at hprev_f; cases hprev_f
        · have hrθ : θ ∈ rules[v].hyps := by
            have hrv : rules[v] = ⟨((nmIPCRun [] π.steps).getD v (.bot, [])).1,
                ((nmIPCRun [] π.steps).getD v (.bot, [])).2⟩ := by
              simp only [rules, nmIPCRules, List.getElem_map, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [nmIPCRun_length, List.length_nil, Nat.zero_add]; exact hv),
                Option.getD_some]
            rw [hrv]; exact hθ
          have hin := hhyps θ hrθ
          simp only [clPiInSet, List.any_eq_true, List.mem_range, Bool.false_or] at hin
          obtain ⟨u, hu, hm⟩ := hin
          rw [List.getElem?_eq_getElem hu] at hm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          have hconc_u : ((nmIPCRun [] π.steps).getD u (.bot, [])).1 = θ := by
            rw [← hm.2]
            simp only [rules, nmIPCRules, List.getElem_map, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by
                rw [nmIPCRun_length, List.length_nil, Nat.zero_add, ← hrlen]; exact hu),
              Option.getD_some]
          obtain ⟨pr, hpr, hpr1⟩ := hcovK u (by rw [← hrlen]; exact hu) hm.1
          exact ⟨pr, hpr, hpr1.trans hconc_u⟩
      obtain ⟨⟨accN, pairsN⟩, haccN, hlenN, hpairsN_ok, _, hcovN⟩ :=
        compileActiveRound π accK haccK pairsK hpairsK_ok prevAct newAct hprev_len hnew_len
          hcovK hstep_req (List.range π.steps.length) (fun v hv => List.mem_range.mp hv)
      dsimp only at haccN hlenN hpairsN_ok hcovN
      have hsum : boolCountTrue prevAct +
          ((List.range π.steps.length).filter (fun v => !prevAct.getD v false && newAct.getD v false)).length =
          boolCountTrue newAct := by
        rw [← hprev_len]
        exact boolCountTrue_diff_range_aux prevAct newAct (hprev_len.trans hnew_len.symm) hmono_act
      have hmul_bound : accN.length ≤ boolCountTrue newAct * (3 * π.steps.length + 1) := by
        have hmul_eq : boolCountTrue prevAct * (3 * π.steps.length + 1) +
            ((List.range π.steps.length).filter (fun v => !prevAct.getD v false && newAct.getD v false)).length *
              (3 * π.steps.length + 1) = boolCountTrue newAct * (3 * π.steps.length + 1) := by
          rw [← Nat.add_mul, hsum]
        have hle_mul : accK.length ≤ boolCountTrue prevAct * (3 * π.steps.length + 1) := hlenK
        exact Nat.le_trans hlenN (by rw [← hmul_eq]; exact Nat.add_le_add_right hle_mul _)
      refine ⟨(accN, pairsN), haccN, hmul_bound, hpairsN_ok, ?_⟩
      · intro v hv hget
        exact hcovN v (List.mem_range.mpr hv) hget

private theorem clPiMem_zero_to_nmIPCDAG {Γ : List IPCForm} {goal : IPCForm}
    (π : NMIPCDAG Γ goal) (θ : IPCForm)
    (hmem : clPiMem (nmIPCRules π) (fun _ => false) θ = true) :
    ∃ π' : NMIPCDAG [] θ, π'.lines ≤ 4 * (π.lines + 1) ^ 2 := by
  let rules := nmIPCRules π
  have hrlen : rules.length = π.steps.length := nmIPCRules_length π
  simp only [clPiMem, clPiInSet, Bool.false_or, List.any_eq_true, List.mem_range] at hmem
  obtain ⟨v, hv, hm⟩ := hmem
  rw [List.getElem?_eq_getElem hv] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hv_steps : v < π.steps.length := by rw [← hrlen]; exact hv
  have hconc_v : ((nmIPCRun [] π.steps).getD v (.bot, [])).1 = θ := by
    rw [← hm.2]
    simp only [nmIPCRules, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [nmIPCRun_length, List.length_nil, Nat.zero_add]; exact hv_steps),
      Option.getD_some]
  obtain ⟨⟨acc, pairs⟩, hacc, hacc_len, hpairs_ok, hcov⟩ := compileActiveRounds π π.steps.length
  have hact_v : (clPiIter (nmIPCRules π) (fun _ => false) π.steps.length).getD v false = true := by
    dsimp only [clPiActive] at hm
    rw [hrlen] at hm
    exact hm.1
  obtain ⟨pr, hpr, hpr1⟩ := hcov v hv_steps hact_v
  rw [hconc_v] at hpr1
  obtain ⟨hpr_lt, hpr_get⟩ := hpairs_ok pr hpr
  rw [hpr1] at hpr_get
  let p0 := nmIPCRun [] acc
  have hp0_len : p0.length = acc.length := by simp [p0, nmIPCRun_length]
  let tail : List NMIPCStep := [.impI pr.2 .bot, .leaf .bot, .impE acc.length (acc.length + 1)]
  let p1 := p0 ++ [NMIPCStep.node p0 (.impI pr.2 .bot)]
  let p2 := p1 ++ [NMIPCStep.node p1 (.leaf .bot)]
  let p3 := p2 ++ [NMIPCStep.node p2 (.impE acc.length (acc.length + 1))]
  have hp1_len : p1.length = acc.length + 1 := by simp [p1, hp0_len]
  have hp2_len : p2.length = acc.length + 2 := by simp [p2, hp1_len]
  have hn1 : p1.getD acc.length (.bot, []) = (.imp .bot θ, []) := by
    dsimp only [p1]
    rw [List.getD_eq_getElem?_getD, ← hp0_len, List.getElem?_concat_length, Option.getD_some]
    dsimp only [NMIPCStep.node]; rw [hpr_get]; rfl
  have hn2_0 : p2.getD acc.length (.bot, []) = (.imp .bot θ, []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp1_len ▸ Nat.lt_succ_self _),
      ← List.getD_eq_getElem?_getD, hn1]
  have hn2_1 : p2.getD (acc.length + 1) (.bot, []) = (.bot, [.bot]) := by
    dsimp only [p2]
    rw [List.getD_eq_getElem?_getD, ← hp1_len, List.getElem?_concat_length, Option.getD_some]
    rfl
  -- Discharge `.bot` by appending `impI`? Wait: `.leaf .bot` leaves `[.bot]` in hypotheses!
  -- To keep `[]` in hypotheses, use `impI (acc.length + 2) .bot`? No, that gives `.bot → θ`, NOT `θ`!
  -- Instead, derive `.bot → .bot` (`leaf .bot`, `impI`), NO: `.impI pr.2 (.imp .bot .bot)` + `leaf (.imp .bot .bot)`?
  -- Wait: if we apply `.impI (acc.length + 1) .bot` to `.leaf .bot`, that gives `.bot → .bot` with `[]`!
  -- So: 0: `.impI pr.2 (.imp .bot .bot)` -> `(⊥ → ⊥) → θ` (`[]`)
  --     1: `.leaf .bot` -> `⊥` (`[⊥]`)
  --     2: `.impI (acc.length + 1) .bot` -> `⊥ → ⊥` (`[]`)
  --     3: `.impE acc.length (acc.length + 2)` -> `θ` (`[]`)!!
  let tail4 : List NMIPCStep :=
    [ .impI pr.2 (.imp .bot .bot),
      .leaf .bot,
      .impI (acc.length + 1) .bot,
      .impE acc.length (acc.length + 2) ]
  let q1 := p0 ++ [NMIPCStep.node p0 (.impI pr.2 (.imp .bot .bot))]
  let q2 := q1 ++ [NMIPCStep.node q1 (.leaf .bot)]
  let q3 := q2 ++ [NMIPCStep.node q2 (.impI (acc.length + 1) .bot)]
  let q4 := q3 ++ [NMIPCStep.node q3 (.impE acc.length (acc.length + 2))]
  have hq1_len : q1.length = acc.length + 1 := by simp [q1, hp0_len]
  have hq2_len : q2.length = acc.length + 2 := by simp [q2, hq1_len]
  have hq3_len : q3.length = acc.length + 3 := by simp [q3, hq2_len]
  have hqn1 : q1.getD acc.length (.bot, []) = (.imp (.imp .bot .bot) θ, []) := by
    dsimp only [q1]
    rw [List.getD_eq_getElem?_getD, ← hp0_len, List.getElem?_concat_length, Option.getD_some]
    dsimp only [NMIPCStep.node]; rw [hpr_get]; rfl
  have hqn2_1 : q2.getD (acc.length + 1) (.bot, []) = (.bot, [.bot]) := by
    dsimp only [q2]
    rw [List.getD_eq_getElem?_getD, ← hq1_len, List.getElem?_concat_length, Option.getD_some]
    rfl
  have hqn3_0 : q3.getD acc.length (.bot, []) = (.imp (.imp .bot .bot) θ, []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hq2_len ▸ by omega),
      List.getElem?_append_left (hq1_len ▸ Nat.lt_succ_self _), ← List.getD_eq_getElem?_getD, hqn1]
  have hqn3_2 : q3.getD (acc.length + 2) (.bot, []) = (.imp .bot .bot, []) := by
    dsimp only [q3]
    rw [List.getD_eq_getElem?_getD, ← hq2_len, List.getElem?_concat_length, Option.getD_some]
    dsimp only [NMIPCStep.node]; rw [hqn2_1]; rfl
  have hv0 : (NMIPCStep.impI pr.2 (.imp .bot .bot)).isValid p0 = true := by
    simp [NMIPCStep.isValid, hp0_len, hpr_lt]
  have hv2 : (NMIPCStep.impI (acc.length + 1) .bot).isValid q2 = true := by
    simp [NMIPCStep.isValid, hq2_len]
  have hv3 : (NMIPCStep.impE acc.length (acc.length + 2)).isValid q3 = true := by
    dsimp only [NMIPCStep.isValid]; rw [hq3_len, hqn3_0, hqn3_2]; simp
  have hvalid : nmIPCStepsValid [] (acc ++ tail4) = true := by
    rw [nmIPCStepsValid_append, hacc, Bool.true_and]
    dsimp only [tail4]
    rw [nmIPCStepsValid, hv0, Bool.true_and]
    rw [nmIPCStepsValid, show (NMIPCStep.leaf .bot).isValid q1 = true from rfl, Bool.true_and]
    rw [nmIPCStepsValid, hv2, Bool.true_and]
    rw [nmIPCStepsValid, hv3]; rfl
  have hrun : nmIPCRun [] (acc ++ tail4) = q4 := by
    rw [nmIPCRun_append]; rfl
  have hlast_eq : (nmIPCRun [] (acc ++ tail4)).getD ((acc ++ tail4).length - 1) (.bot, []) = (θ, []) := by
    have hidx : (acc ++ tail4).length - 1 = acc.length + 3 := by
      simp [List.length_append, tail4]
    rw [hrun, hidx]
    dsimp only [q4]
    rw [List.getD_eq_getElem?_getD, ← hq3_len, List.getElem?_concat_length, Option.getD_some]
    dsimp only [NMIPCStep.node]; rw [hqn3_0, hqn3_2]; rfl
  let π' : NMIPCDAG [] θ :=
    { steps := acc ++ tail4
      valid := hvalid
      nonempty := by intro he; simp [List.append_eq_nil_iff, tail4] at he
      last_form := by rw [hlast_eq]
      last_hyps := fun α hα => by rw [hlast_eq] at hα; cases hα }
  have hcnt : boolCountTrue (clPiIter (nmIPCRules π) (fun _ => false) π.steps.length) ≤ π.steps.length := by
    have h1 := boolCountTrue_le_length (clPiIter (nmIPCRules π) (fun _ => false) π.steps.length)
    have h2 : (clPiIter (nmIPCRules π) (fun _ => false) π.steps.length).length = π.steps.length := by
      rw [← hrlen, clPiIterate_length]
    omega
  refine ⟨π', ?_⟩
  have htail_len : tail4.length = 4 := rfl
  dsimp only [NMIPCDAG.lines, π']
  rw [List.length_append, htail_len]
  have hbound : acc.length ≤ π.steps.length * (3 * π.steps.length + 1) :=
    Nat.le_trans hacc_len (Nat.mul_le_mul_right _ hcnt)
  calc acc.length + 4 ≤ π.steps.length * (3 * π.steps.length + 1) + 4 := by omega
    _ ≤ 4 * (π.lines + 1) ^ 2 := by
        dsimp only [NMIPCDAG.lines]
        nlinarith

/-- **Disjunction-Free Feasible Disjunction (`NM-IPC`):** from any `t`-line `NMIPCDAG [] (α₀ ∨ α₁)`,
constructively extracts a `≤ 4 * (t + 1)^2`-line `NM-IPC` proof of either `α₀` or `α₁`. -/
theorem nmIPC_feasible_disjunction {α₀ α₁ : IPCForm} (π : NMIPCDAG [] (.disj α₀ α₁)) :
    ∃ i : Fin 2, ∃ π' : NMIPCDAG [] (if i = 0 then α₀ else α₁),
      π'.lines ≤ 4 * (π.lines + 1) ^ 2 ∧ kripkeValid (if i = 0 then α₀ else α₁) := by
  let rules := nmIPCRules π
  let P : IPCForm → Prop := fun θ => clPiMem rules (fun _ => false) θ = true
  have hclosed : ∀ r ∈ rules, (∀ θ ∈ r.hyps, P θ) → P r.conc :=
    clPiMem_closed rules (fun _ => false)
  have hslash := nmIPC_slash_sound π P hclosed (fun _ h => by cases h)
  rcases hslash.2 with h0 | h1
  · obtain ⟨π', hlines⟩ := clPiMem_zero_to_nmIPCDAG π α₀ h0.1
    exact ⟨0, π', hlines, fun M w => nmIPCDAG_sound π' M w (fun _ h => by cases h)⟩
  · obtain ⟨π', hlines⟩ := clPiMem_zero_to_nmIPCDAG π α₁ h1.1
    exact ⟨1, π', hlines, fun M w => nmIPCDAG_sound π' M w (fun _ h => by cases h)⟩

private theorem nmIPCRun_kripkeValid_node_sound (steps : List NMIPCStep)
    (hv : nmIPCStepsValid [] steps = true) :
    ∀ nd ∈ nmIPCRun [] steps, (∀ θ ∈ nd.2, kripkeValid θ) → kripkeValid nd.1 := by
  intro nd hnd hhyps M w
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hnd
  have hall := nmIPCRun_classical_node_sound_kripke M steps hv
  have hnd_eq : (nmIPCRun [] steps).getD i (.bot, []) = nd := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]
  have hf := hall i hi w (fun θ hθ => by
    rw [hnd_eq] at hθ
    exact hhyps θ hθ M w)
  rwa [hnd_eq] at hf
where
  nmIPCRun_classical_node_sound_kripke (M : KripkeModel) (steps : List NMIPCStep)
      (hv : nmIPCStepsValid [] steps = true) :
      ∀ i < (nmIPCRun [] steps).length, ∀ w : M.World,
        (∀ α ∈ ((nmIPCRun [] steps).getD i (.bot, [])).2, forces M w α) →
        forces M w ((nmIPCRun [] steps).getD i (.bot, [])).1 :=
    nmIPCRun_classical_node_sound.nmIPCSteps_sound_inv_aux M steps [] hv
      (fun _ h => False.elim (Nat.not_lt_zero _ h))

private def substNMIPCStep (σ : Nat → IPCForm) : NMIPCStep → NMIPCStep
  | .leaf α => .leaf (α.subst σ)
  | .impI u α => .impI u (α.subst σ)
  | .impE u₀ u₁ => .impE u₀ u₁
  | .conjI u₀ u₁ => .conjI u₀ u₁
  | .conjEL u => .conjEL u
  | .conjER u => .conjER u
  | .disjIL u β => .disjIL u (β.subst σ)
  | .disjIR α u => .disjIR (α.subst σ) u
  | .disjE u₀ u₁ α u₂ β => .disjE u₀ u₁ (α.subst σ) u₂ (β.subst σ)
  | .efq u α => .efq u (α.subst σ)

private theorem nmIPCSteps_subst_inv (σ : Nat → IPCForm) :
    ∀ (steps : List NMIPCStep) (prev prev' : List NMIPCNode),
      prev'.length = prev.length →
      (∀ i < prev.length,
        (prev'.getD i (.bot, [])).1 = ((prev.getD i (.bot, [])).1).subst σ ∧
        ∀ θ ∈ (prev'.getD i (.bot, [])).2, ∃ α ∈ (prev.getD i (.bot, [])).2, θ = α.subst σ) →
      nmIPCStepsValid prev steps = true →
      nmIPCStepsValid prev' (steps.map (substNMIPCStep σ)) = true ∧
      (nmIPCRun prev' (steps.map (substNMIPCStep σ))).length = (nmIPCRun prev steps).length ∧
      ∀ i < (nmIPCRun prev steps).length,
        ((nmIPCRun prev' (steps.map (substNMIPCStep σ))).getD i (.bot, [])).1 =
          (((nmIPCRun prev steps).getD i (.bot, [])).1).subst σ ∧
        ∀ θ ∈ ((nmIPCRun prev' (steps.map (substNMIPCStep σ))).getD i (.bot, [])).2,
          ∃ α ∈ ((nmIPCRun prev steps).getD i (.bot, [])).2, θ = α.subst σ
  | [], prev, prev', hlen, hinv, _ => ⟨rfl, hlen, hinv⟩
  | s :: ss, prev, prev', hlen, hinv, hv => by
      rw [nmIPCStepsValid, Bool.and_eq_true] at hv
      have hstep_val : (substNMIPCStep σ s).isValid prev' = true := by
        cases s with
        | leaf _ => rfl
        | impI u _ =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            exact decide_eq_true (hlen ▸ hu)
        | impE u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨⟨hu₀, hu₁⟩, himp⟩ := hs
            dsimp only [substNMIPCStep, NMIPCStep.isValid]
            rw [Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨decide_eq_true (hlen ▸ hu₀), decide_eq_true (hlen ▸ hu₁)⟩, ?_⟩
            rw [(hinv u₀ hu₀).1, (hinv u₁ hu₁).1]
            cases heq : (prev.getD u₀ (.bot, [])).1 with
            | imp a b =>
                rw [heq] at himp
                exact decide_eq_true (congrArg (IPCForm.subst σ) (of_decide_eq_true himp))
            | var _ => rw [heq] at himp; cases himp
            | bot => rw [heq] at himp; cases himp
            | conj _ _ => rw [heq] at himp; cases himp
            | disj _ _ => rw [heq] at himp; cases himp
        | conjI u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            simp [substNMIPCStep, NMIPCStep.isValid, decide_eq_true (hlen ▸ hs.1),
              decide_eq_true (hlen ▸ hs.2)]
        | conjEL u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [substNMIPCStep, NMIPCStep.isValid]
            rw [Bool.and_eq_true]
            refine ⟨decide_eq_true (hlen ▸ hs.1), ?_⟩
            rw [(hinv u hs.1).1]
            cases heq : (prev.getD u (.bot, [])).1 with
            | conj _ _ => rfl
            | var _ => rw [heq] at hs; simp at hs
            | bot => rw [heq] at hs; simp at hs
            | imp _ _ => rw [heq] at hs; simp at hs
            | disj _ _ => rw [heq] at hs; simp at hs
        | conjER u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [substNMIPCStep, NMIPCStep.isValid]
            rw [Bool.and_eq_true]
            refine ⟨decide_eq_true (hlen ▸ hs.1), ?_⟩
            rw [(hinv u hs.1).1]
            cases heq : (prev.getD u (.bot, [])).1 with
            | conj _ _ => rfl
            | var _ => rw [heq] at hs; simp at hs
            | bot => rw [heq] at hs; simp at hs
            | imp _ _ => rw [heq] at hs; simp at hs
            | disj _ _ => rw [heq] at hs; simp at hs
        | disjIL u _ =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            exact decide_eq_true (hlen ▸ hu)
        | disjIR _ u =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            exact decide_eq_true (hlen ▸ hu)
        | disjE u₀ u₁ α u₂ β =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨⟨⟨hu₀, hu₁⟩, hu₂⟩, hdisj⟩, hsame⟩
            dsimp only [substNMIPCStep, NMIPCStep.isValid]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨⟨hlen ▸ hu₀, hlen ▸ hu₁⟩, hlen ▸ hu₂⟩, ?_⟩, ?_⟩
            · rw [(hinv u₀ hu₀).1, hdisj]; rfl
            · rw [(hinv u₁ hu₁).1, (hinv u₂ hu₂).1, hsame]
        | efq u _ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [substNMIPCStep, NMIPCStep.isValid]
            rw [Bool.and_eq_true]
            exact ⟨decide_eq_true (hlen ▸ hs.1), by rw [(hinv u hs.1).1, hs.2]; rfl⟩
      have hnode_inv :
          ((substNMIPCStep σ s).node prev').1 = ((s.node prev).1).subst σ ∧
          ∀ θ ∈ ((substNMIPCStep σ s).node prev').2,
            ∃ α ∈ (s.node prev).2, θ = α.subst σ := by
        cases s with
        | leaf α =>
            refine ⟨rfl, fun θ hθ => ?_⟩
            obtain rfl := List.mem_singleton.mp hθ
            exact ⟨α, List.mem_cons_self, rfl⟩
        | impI u α =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            dsimp only [substNMIPCStep, NMIPCStep.node]
            refine ⟨by rw [(hinv u hu).1]; rfl, fun θ hθ => ?_⟩
            obtain ⟨hmem, hne⟩ := List.mem_filter.mp hθ
            obtain ⟨β, hβ, rfl⟩ := (hinv u hu).2 θ hmem
            have hβne : β ≠ α := fun h => (of_decide_eq_true hne) (congrArg (IPCForm.subst σ) h)
            exact ⟨β, List.mem_filter.mpr ⟨hβ, decide_eq_true hβne⟩, rfl⟩
        | impE u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨⟨hu₀, hu₁⟩, himp⟩ := hs
            dsimp only [substNMIPCStep, NMIPCStep.node]
            rw [(hinv u₀ hu₀).1]
            cases heq : (prev.getD u₀ (.bot, [])).1 with
            | imp a b =>
                dsimp only [IPCForm.subst]
                refine ⟨rfl, fun θ hθ => ?_⟩
                rcases List.mem_append.mp hθ with h0 | h1
                · obtain ⟨α, hα, rfl⟩ := (hinv u₀ hu₀).2 θ h0
                  exact ⟨α, List.mem_append_left _ hα, rfl⟩
                · obtain ⟨α, hα, rfl⟩ := (hinv u₁ hu₁).2 θ h1
                  exact ⟨α, List.mem_append_right _ hα, rfl⟩
            | var _ => rw [heq] at himp; cases himp
            | bot => rw [heq] at himp; cases himp
            | conj _ _ => rw [heq] at himp; cases himp
            | disj _ _ => rw [heq] at himp; cases himp
        | conjI u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [substNMIPCStep, NMIPCStep.node]
            refine ⟨by rw [(hinv u₀ hs.1).1, (hinv u₁ hs.2).1]; rfl, fun θ hθ => ?_⟩
            rcases List.mem_append.mp hθ with h0 | h1
            · obtain ⟨α, hα, rfl⟩ := (hinv u₀ hs.1).2 θ h0
              exact ⟨α, List.mem_append_left _ hα, rfl⟩
            · obtain ⟨α, hα, rfl⟩ := (hinv u₁ hs.2).2 θ h1
              exact ⟨α, List.mem_append_right _ hα, rfl⟩
        | conjEL u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [substNMIPCStep, NMIPCStep.node]
            rw [(hinv u hs.1).1]
            cases heq : (prev.getD u (.bot, [])).1 with
            | conj a b =>
                exact ⟨rfl, fun θ hθ => (hinv u hs.1).2 θ hθ⟩
            | var _ => rw [heq] at hs; simp at hs
            | bot => rw [heq] at hs; simp at hs
            | imp _ _ => rw [heq] at hs; simp at hs
            | disj _ _ => rw [heq] at hs; simp at hs
        | conjER u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [substNMIPCStep, NMIPCStep.node]
            rw [(hinv u hs.1).1]
            cases heq : (prev.getD u (.bot, [])).1 with
            | conj a b =>
                exact ⟨rfl, fun θ hθ => (hinv u hs.1).2 θ hθ⟩
            | var _ => rw [heq] at hs; simp at hs
            | bot => rw [heq] at hs; simp at hs
            | imp _ _ => rw [heq] at hs; simp at hs
            | disj _ _ => rw [heq] at hs; simp at hs
        | disjIL u β =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            dsimp only [substNMIPCStep, NMIPCStep.node]
            exact ⟨by rw [(hinv u hu).1]; rfl, fun θ hθ => (hinv u hu).2 θ hθ⟩
        | disjIR α u =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            dsimp only [substNMIPCStep, NMIPCStep.node]
            exact ⟨by rw [(hinv u hu).1]; rfl, fun θ hθ => (hinv u hu).2 θ hθ⟩
        | disjE u₀ u₁ α u₂ β =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨⟨⟨hu₀, hu₁⟩, hu₂⟩, _⟩, _⟩
            dsimp only [substNMIPCStep, NMIPCStep.node]
            refine ⟨(hinv u₁ hu₁).1, fun θ hθ => ?_⟩
            rcases List.mem_append.mp hθ with h01 | h2
            · rcases List.mem_append.mp h01 with h0 | h1
              · obtain ⟨γ, hγ, rfl⟩ := (hinv u₀ hu₀).2 θ h0
                exact ⟨γ, List.mem_append_left _ (List.mem_append_left _ hγ), rfl⟩
              · obtain ⟨hmem, hne⟩ := List.mem_filter.mp h1
                obtain ⟨γ, hγ, rfl⟩ := (hinv u₁ hu₁).2 θ hmem
                have hγne : γ ≠ α := fun h => (of_decide_eq_true hne) (congrArg (IPCForm.subst σ) h)
                exact ⟨γ, List.mem_append_left _ (List.mem_append_right _
                  (List.mem_filter.mpr ⟨hγ, decide_eq_true hγne⟩)), rfl⟩
            · obtain ⟨hmem, hne⟩ := List.mem_filter.mp h2
              obtain ⟨γ, hγ, rfl⟩ := (hinv u₂ hu₂).2 θ hmem
              have hγne : γ ≠ β := fun h => (of_decide_eq_true hne) (congrArg (IPCForm.subst σ) h)
              exact ⟨γ, List.mem_append_right _
                (List.mem_filter.mpr ⟨hγ, decide_eq_true hγne⟩), rfl⟩
        | efq u α =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            exact ⟨rfl, fun θ hθ => (hinv u hs.1).2 θ hθ⟩
      have hlen1 : (prev' ++ [(substNMIPCStep σ s).node prev']).length = (prev ++ [s.node prev]).length := by
        simp [hlen]
      have hinv1 : ∀ i < (prev ++ [s.node prev]).length,
          ((prev' ++ [(substNMIPCStep σ s).node prev']).getD i (.bot, [])).1 =
            (((prev ++ [s.node prev]).getD i (.bot, [])).1).subst σ ∧
          ∀ θ ∈ ((prev' ++ [(substNMIPCStep σ s).node prev']).getD i (.bot, [])).2,
            ∃ α ∈ ((prev ++ [s.node prev]).getD i (.bot, [])).2, θ = α.subst σ := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left (hlen ▸ hlt)]
          exact hinv i hlt
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            List.getElem?_append_right (by omega : prev'.length ≤ prev.length),
            show prev.length - prev'.length = 0 from by omega, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact hnode_inv
      have ih := nmIPCSteps_subst_inv σ ss (prev ++ [s.node prev])
        (prev' ++ [(substNMIPCStep σ s).node prev']) hlen1 hinv1 hv.2
      rw [List.map_cons, nmIPCStepsValid, hstep_val, Bool.true_and, nmIPCRun]
      exact ih

private def nmIPCDAG_subst (σ : Nat → IPCForm) {Γ : List IPCForm} {goal : IPCForm}
    (π : NMIPCDAG Γ goal) : NMIPCDAG (Γ.map (IPCForm.subst σ)) (goal.subst σ) :=
  let hres := nmIPCSteps_subst_inv σ π.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  { steps := π.steps.map (substNMIPCStep σ)
    valid := hres.1
    nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    last_form := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (nmIPCRun [] π.steps).length := by
        rw [nmIPCRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      rw [List.length_map, (hres.2.2 (π.steps.length - 1) hlt).1, π.last_form]
    last_hyps := fun θ hθ => by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (nmIPCRun [] π.steps).length := by
        rw [nmIPCRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      rw [List.length_map] at hθ
      obtain ⟨α, hα, rfl⟩ := (hres.2.2 (π.steps.length - 1) hlt).2 θ hθ
      exact List.mem_map.mpr ⟨α, π.last_hyps α hα, rfl⟩ }

private theorem nmIPCDAG_subst_lines (σ : Nat → IPCForm) {Γ : List IPCForm} {goal : IPCForm}
    (π : NMIPCDAG Γ goal) : (nmIPCDAG_subst σ π).lines = π.lines := by
  simp [nmIPCDAG_subst, NMIPCDAG.lines]

private theorem nmIPCDAG_cast_lines {Γ : List IPCForm} {g₁ g₂ : IPCForm} (h : g₁ = g₂)
    (π : NMIPCDAG Γ g₁) : (h ▸ π).lines = π.lines := by
  subst h; rfl

/-- **Disjunction-Free Feasible Disjunction (`NM_→`):** from any `t`-line `NMImpDAG []` proof of
`((α₀ → u) → (α₁ → u) → u)` (where `u` does not occur in `α₀` or `α₁`), extracts a disjunct
`α_i` satisfying `kripkeValidImp` together with an `O(t^2)`-line `NM-IPC` proof. -/
theorem nmImp_feasible_disjunction (u : Nat) {α₀ α₁ : ImpForm}
    (hu₀ : ∀ σ : Nat → IPCForm, (∀ q ≠ u, σ q = .var q) → α₀.toIPCForm.subst σ = α₀.toIPCForm)
    (hu₁ : ∀ σ : Nat → IPCForm, (∀ q ≠ u, σ q = .var q) → α₁.toIPCForm.subst σ = α₁.toIPCForm)
    (π : NMImpDAG [] ((α₀.imp (.var u)).imp ((α₁.imp (.var u)).imp (.var u)))) :
    kripkeValidImp α₀ ∨ kripkeValidImp α₁ := by
  let D : IPCForm := .disj α₀.toIPCForm α₁.toIPCForm
  let σ : Nat → IPCForm := fun q => if q = u then D else .var q
  have hσ₀ : α₀.toIPCForm.subst σ = α₀.toIPCForm := hu₀ σ (fun q hq => by simp [σ, hq])
  have hσ₁ : α₁.toIPCForm.subst σ = α₁.toIPCForm := hu₁ σ (fun q hq => by simp [σ, hq])
  let π_ipc : NMIPCDAG [] (IPCForm.imp (.imp α₀.toIPCForm (.var u))
      (.imp (.imp α₁.toIPCForm (.var u)) (.var u))) :=
    nmImpDAG_to_nmIPCDAG π
  let π' : NMIPCDAG [] (IPCForm.imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D)) := by
    simpa [IPCForm.subst, σ, hσ₀, hσ₁] using nmIPCDAG_subst σ π_ipc
  let P_disj : IPCForm → Bool := fun φ =>
    decide (φ = .imp α₀.toIPCForm D || φ = .imp α₁.toIPCForm D)
  let rules := nmIPCRules π'
  let P : IPCForm → Prop := fun θ => clPiMem rules P_disj θ = true
  have hP0_sound : ∀ θ, P_disj θ = true → kripkeValid θ := by
    intro θ hθ
    simp only [P_disj, decide_eq_true_eq, Bool.or_eq_true] at hθ
    rcases hθ with rfl | rfl
    · intro M w w' _ hα₀; exact Or.inl hα₀
    · intro M w w' _ hα₁; exact Or.inr hα₁
  have hvalid_P : ∀ θ, P θ → kripkeValid θ :=
    clPiMem_sound_prop rules P_disj kripkeValid hP0_sound (fun r hr hhyps => by
      dsimp only [rules, nmIPCRules] at hr
      rw [List.mem_map] at hr
      obtain ⟨nd, hnd, rfl⟩ := hr
      exact nmIPCRun_kripkeValid_node_sound π'.steps π'.valid nd hnd hhyps)
  have hslash := nmIPC_slash_sound π' P (clPiMem_closed rules P_disj) (fun _ h => by cases h)
  by_cases h0 : P α₀.toIPCForm ∧ slashedIPC P α₀.toIPCForm
  · left
    intro M w
    rw [forcesImp_iff_forces_toIPCForm]
    exact hvalid_P α₀.toIPCForm h0.1 M w
  · by_cases h1 : P α₁.toIPCForm ∧ slashedIPC P α₁.toIPCForm
    · right
      intro M w
      rw [forcesImp_iff_forces_toIPCForm]
      exact hvalid_P α₁.toIPCForm h1.1 M w
    · exfalso
      have hP0_mem : P (.imp α₀.toIPCForm D) := by
        simp [P, clPiMem, clPiInSet, P_disj]
      have hP1_mem : P (.imp α₁.toIPCForm D) := by
        simp [P, clPiMem, clPiInSet, P_disj]
      have hsl0 : slashedIPC P (.imp α₀.toIPCForm D) := fun h => False.elim (h0 h)
      have hsl1 : slashedIPC P (.imp α₁.toIPCForm D) := fun h => False.elim (h1 h)
      have hD := (hslash.2 ⟨hP0_mem, hsl0⟩).2 ⟨hP1_mem, hsl1⟩
      rcases hD.2 with ha | hb
      · exact h0 ha
      · exact h1 hb

/-!
## 5. Disjunction-Free Feasible Monotone Interpolation (`NM_→`, `IPC_→`, `NM-IPC`, `IPC-Frege`, `IPC-EF`)
-/

/-- List of propositional variables occurring in an `ImpForm`. -/
def ImpForm.vars : ImpForm → List Nat
  | .var p => [p]
  | .imp α β => α.vars ++ β.vars

private theorem impForm_toIPCForm_vars :
    ∀ φ : ImpForm, ∀ q, q ∈ φ.toIPCForm.vars ↔ q ∈ φ.vars
  | .var _, _ => Iff.rfl
  | .imp α β, q => by
      simp only [ImpForm.toIPCForm, IPCForm.vars, ImpForm.vars, List.mem_append]
      exact or_congr (impForm_toIPCForm_vars α q) (impForm_toIPCForm_vars β q)

private theorem ipcForm_eval_eq_of_vars :
    ∀ (φ : IPCForm) (ρ₁ ρ₂ : Nat → Bool),
      (∀ q ∈ φ.vars, ρ₁ q = ρ₂ q) → φ.eval ρ₁ = φ.eval ρ₂
  | .var p, ρ₁, ρ₂, h => h p List.mem_cons_self
  | .bot, _, _, _ => rfl
  | .imp α β, ρ₁, ρ₂, h => by
      dsimp only [IPCForm.eval]
      rw [ipcForm_eval_eq_of_vars α ρ₁ ρ₂ (fun q hq => h q (List.mem_append_left _ hq)),
        ipcForm_eval_eq_of_vars β ρ₁ ρ₂ (fun q hq => h q (List.mem_append_right _ hq))]
  | .conj α β, ρ₁, ρ₂, h => by
      dsimp only [IPCForm.eval]
      rw [ipcForm_eval_eq_of_vars α ρ₁ ρ₂ (fun q hq => h q (List.mem_append_left _ hq)),
        ipcForm_eval_eq_of_vars β ρ₁ ρ₂ (fun q hq => h q (List.mem_append_right _ hq))]
  | .disj α β, ρ₁, ρ₂, h => by
      dsimp only [IPCForm.eval]
      rw [ipcForm_eval_eq_of_vars α ρ₁ ρ₂ (fun q hq => h q (List.mem_append_left _ hq)),
        ipcForm_eval_eq_of_vars β ρ₁ ρ₂ (fun q hq => h q (List.mem_append_right _ hq))]

/-- Context of excluded-middle-like positive split disjunctions `p_i ∨ p'_i` (`i < m`) for `IPCForm`. -/
def ipcSplitHyps {m : Nat} (p p' : Fin m → Nat) : List IPCForm :=
  List.ofFn (fun i : Fin m => IPCForm.disj (.var (p i)) (.var (p' i)))

/-- Implicational encoding of `⋀_{i < m} ((p_i → u) → (p'_i → u) → u) → ((α₀ → u) → (α₁ → u) → u)`. -/
def impSplitGoal {m : Nat} (u : Nat) (p p' : Fin m → Nat) (α₀ α₁ : ImpForm) : ImpForm :=
  (List.ofFn (fun i : Fin m =>
    (ImpForm.var (p i) |>.imp (.var u)).imp ((ImpForm.var (p' i) |>.imp (.var u)).imp (.var u)))).foldr
    ImpForm.imp ((α₀.imp (.var u)).imp ((α₁.imp (.var u)).imp (.var u)))

private theorem ipcMonoInterpCore {m : Nat} (p p' : Fin m → Nat)
    (hp_inj : Function.Injective p)
    (hp_p' : ∀ i j : Fin m, p i ≠ p' j)
    (α₀ α₁ : IPCForm)
    (hα₀ : ∀ j : Fin m, p' j ∉ α₀.vars)
    (hα₁ : ∀ i : Fin m, p i ∉ α₁.vars)
    (extraBase : List IPCForm)
    (hextra_not_var : ∀ θ ∈ extraBase, ∀ q : Nat, θ ≠ .var q)
    (hextra_eval : ∀ θ ∈ extraBase, ∀ ρ : Nat → Bool,
      (∀ i : Fin m, ρ (p i) = true ∨ ρ (p' i) = true) → θ.eval ρ = true)
    (condBase : List (Fin m × IPCForm))
    (hcond_not_var : ∀ pr ∈ condBase, ∀ q : Nat, pr.2 ≠ .var q)
    (hcond_eval : ∀ pr ∈ condBase, ∀ ρ : Nat → Bool, ρ (p' pr.1) = true → pr.2.eval ρ = true)
    (rules : List (ClPiRule IPCForm)) (U : List IPCForm)
    (hsub : ∀ r ∈ rules, ∀ θ ∈ r.hyps, θ ∈ U)
    (hU : U.length ≤ rules.length)
    (hrules_sound : ∀ ρ : Nat → Bool, ∀ r ∈ rules,
      (∀ θ ∈ r.hyps, θ.eval ρ = true) → r.conc.eval ρ = true)
    (hslash_goal : ∀ P : IPCForm → Prop,
      (∀ r ∈ rules, (∀ θ ∈ r.hyps, P θ) → P r.conc) →
      (∀ i : Fin m, P (.disj (.var (p i)) (.var (p' i))) ∧
        (P (.var (p i)) ∨ (P (.var (p' i)) ∧ ∀ pr ∈ condBase, pr.1 = i → P pr.2))) →
      (∀ θ ∈ extraBase, P θ) →
      (P α₀ ∧ slashedIPC P α₀) ∨ (P α₁ ∧ slashedIPC P α₁)) :
    ∃ C : MonotoneCircuit m,
      C.WellFormed ∧
      C.size ≤ 4 * (rules.length + 1) ^ 3 + 4 ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p i) = a i) → α₀.eval v = false → C.eval a = false) ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p' i) = !(a i)) → α₁.eval v = false → C.eval a = true) := by
  let pPairs : List (IPCForm × MonoWire m) :=
    (List.finRange m).map (fun i => (.var (p i), .var i))
  let splitList := ipcSplitHyps p p'
  let p'List := List.ofFn (fun j : Fin m => IPCForm.var (p' j))
  let P₀_wire : IPCForm → MonoWire m := fun θ =>
    match pPairs.find? (fun pr => decide (pr.1 = θ)) with
    | some pr => pr.2
    | none =>
        if (θ ∈ p'List || θ ∈ splitList || θ ∈ extraBase ||
            condBase.any (fun pr => decide (pr.2 = θ))) then .const true else .const false
  have hP₀_valid : ∀ θ, (P₀_wire θ).valid 0 = true := by
    intro θ
    dsimp only [P₀_wire]
    cases hf : pPairs.find? (fun pr => decide (pr.1 = θ)) with
    | some pr =>
        have hmem := List.mem_of_find?_eq_some hf
        rw [List.mem_map] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        rfl
    | none =>
        dsimp only
        split <;> rfl
  let C := clPiCircuit rules U hsub P₀_wire hP₀_valid α₀
  have hp_wire : ∀ (a : Assignment m) (i : Fin m), (P₀_wire (.var (p i))).eval a [] = a i := by
    intro a i
    dsimp only [P₀_wire]
    have hfind : (pPairs.find? (fun pr : IPCForm × MonoWire m => decide (pr.1 = .var (p i)))).isSome = true :=
      List.find?_isSome.mpr ⟨(.var (p i), .var i),
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, decide_eq_true rfl⟩
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp hfind
    rw [hpr]
    have hmem := List.mem_of_find?_eq_some hpr
    have heq := of_decide_eq_true
      (List.find?_some (p := fun pr : IPCForm × MonoWire m => decide (pr.1 = .var (p i))) hpr)
    rw [List.mem_map] at hmem
    obtain ⟨k, _, rfl⟩ := hmem
    have hpk : p k = p i := IPCForm.var.inj heq
    rw [hp_inj hpk]; rfl
  have hp'_wire : ∀ (a : Assignment m) (j : Fin m), (P₀_wire (.var (p' j))).eval a [] = true := by
    intro a j
    dsimp only [P₀_wire]
    cases hf : pPairs.find? (fun pr : IPCForm × MonoWire m => decide (pr.1 = .var (p' j))) with
    | some pr =>
        exfalso
        have hmem := List.mem_of_find?_eq_some hf
        have heq := of_decide_eq_true
          (List.find?_some (p := fun pr : IPCForm × MonoWire m => decide (pr.1 = .var (p' j))) hf)
        rw [List.mem_map] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        exact hp_p' i j (IPCForm.var.inj heq)
    | none =>
        have hmem : IPCForm.var (p' j) ∈ p'List := List.mem_ofFn.mpr ⟨j, rfl⟩
        simp [hmem]; rfl
  have hsplit_wire : ∀ (a : Assignment m) (θ : IPCForm),
      θ ∈ splitList → (P₀_wire θ).eval a [] = true := by
    intro a θ hθ
    dsimp only [P₀_wire]
    cases hf : pPairs.find? (fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) with
    | some pr =>
        exfalso
        have hmem := List.mem_of_find?_eq_some hf
        have heq := of_decide_eq_true
          (List.find?_some (p := fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) hf)
        rw [List.mem_map] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        rw [← heq] at hθ
        obtain ⟨k, hk⟩ := List.mem_ofFn.mp hθ
        cases hk
    | none => simp [hθ]; rfl
  have hextra_wire : ∀ (a : Assignment m) (θ : IPCForm),
      θ ∈ extraBase → (P₀_wire θ).eval a [] = true := by
    intro a θ hθ
    dsimp only [P₀_wire]
    cases hf : pPairs.find? (fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) with
    | some pr =>
        exfalso
        have hmem := List.mem_of_find?_eq_some hf
        have heq := of_decide_eq_true
          (List.find?_some (p := fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) hf)
        rw [List.mem_map] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        exact hextra_not_var θ hθ (p i) heq.symm
    | none => simp [hθ]; rfl
  have hcond_wire : ∀ (a : Assignment m) (pr : Fin m × IPCForm),
      pr ∈ condBase → (P₀_wire pr.2).eval a [] = true := by
    intro a pr hpr
    dsimp only [P₀_wire]
    cases hf : pPairs.find? (fun q : IPCForm × MonoWire m => decide (q.1 = pr.2)) with
    | some q =>
        exfalso
        have hmem := List.mem_of_find?_eq_some hf
        have heq := of_decide_eq_true
          (List.find?_some (p := fun q : IPCForm × MonoWire m => decide (q.1 = pr.2)) hf)
        rw [List.mem_map] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        exact hcond_not_var pr hpr (p i) heq.symm
    | none =>
        have hany : condBase.any (fun q => decide (q.2 = pr.2)) = true :=
          List.any_eq_true.mpr ⟨pr, hpr, decide_eq_true rfl⟩
        simp [hany]; rfl
  refine ⟨C, clPiCircuit_wellFormed rules U hsub P₀_wire hP₀_valid α₀,
    clPiCircuit_size_le rules U hsub hU P₀_wire hP₀_valid α₀, ?_, ?_⟩
  · -- Side 0
    intro a v hv hα0_false
    let w : Nat → Bool := fun q =>
      if (List.finRange m).any (fun j => decide (p' j = q)) then true else v q
    have hw_eval0 : α₀.eval w = false := by
      rw [ipcForm_eval_eq_of_vars α₀ w v (fun q hq => by
        dsimp only [w]
        have hno : (List.finRange m).any (fun j => decide (p' j = q)) = false := by
          rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
          rintro ⟨j, _, hj⟩
          exact hα₀ j (of_decide_eq_true hj ▸ hq)
        simp [hno])]
      exact hα0_false
    have hw_p' : ∀ j : Fin m, w (p' j) = true := fun j => by
      have hany : (List.finRange m).any (fun k => decide (p' k = p' j)) = true :=
        List.any_eq_true.mpr ⟨j, List.mem_finRange j, decide_eq_true rfl⟩
      simp [w]
    have hP₀_sound : ∀ θ, (P₀_wire θ).eval a [] = true → θ.eval w = true := by
      intro θ hθ
      dsimp only [P₀_wire] at hθ
      cases hf : pPairs.find? (fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) with
      | some pr =>
          rw [hf] at hθ
          have hmem := List.mem_of_find?_eq_some hf
          have heq := of_decide_eq_true
            (List.find?_some (p := fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) hf)
          rw [List.mem_map] at hmem
          obtain ⟨i, _, rfl⟩ := hmem
          dsimp only at heq hθ
          subst heq
          have hno : (List.finRange m).any (fun j => decide (p' j = p i)) = false := by
            rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
            rintro ⟨j, _, hj⟩
            exact hp_p' i j (of_decide_eq_true hj).symm
          dsimp only [IPCForm.eval, w]
          rw [hno]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hv i]
          exact hθ
      | none =>
          rw [hf] at hθ
          have hmf : (decide (θ ∈ p'List) || decide (θ ∈ splitList) || decide (θ ∈ extraBase) ||
              condBase.any (fun pr => decide (pr.2 = θ))) = true := by
            cases hcond : (decide (θ ∈ p'List) || decide (θ ∈ splitList) || decide (θ ∈ extraBase) ||
                condBase.any (fun pr => decide (pr.2 = θ))) with
            | true => rfl
            | false =>
                simp only [hcond, Bool.false_eq_true, ↓reduceIte, MonoWire.eval] at hθ
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hmf
          rcases hmf with ((hp'm | hspm) | hext) | ⟨pr, hpr, rfl⟩
          · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hp'm
            rw [← hj]; exact hw_p' j
          · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hspm
            rw [← hi]
            dsimp only [IPCForm.eval]
            rw [hw_p' i]; simp
          · exact hextra_eval θ hext w (fun i => Or.inr (hw_p' i))
          · exact hcond_eval pr hpr w (hw_p' pr.1)
    have hmem_sound := clPiMem_sound_prop rules (fun θ => (P₀_wire θ).eval a [])
      (fun θ => θ.eval w = true) hP₀_sound (hrules_sound w) α₀
    rw [clPiCircuit_eval]
    cases hce : clPiMem rules (fun θ => (P₀_wire θ).eval a []) α₀ with
    | false => rfl
    | true => exfalso; have := hmem_sound hce; rw [hw_eval0] at this; cases this
  · -- Side 1
    intro a v hv hα1_false
    let P_IJ : IPCForm → Bool := fun θ =>
      match pPairs.find? (fun pr => decide (pr.1 = θ)) with
      | some _ => (P₀_wire θ).eval a []
      | none =>
          (List.finRange m).any (fun j => decide (IPCForm.var (p' j) = θ) && !(a j)) ||
            decide (θ ∈ splitList || θ ∈ extraBase) ||
            condBase.any (fun pr => !(a pr.1) && decide (pr.2 = θ))
    have hPIJ_sub : ∀ θ, P_IJ θ = true → (P₀_wire θ).eval a [] = true := by
      intro θ hθ
      dsimp only [P_IJ] at hθ
      cases hf : pPairs.find? (fun pr => decide (pr.1 = θ)) with
      | some pr => rw [hf] at hθ; exact hθ
      | none =>
          rw [hf] at hθ
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hθ
          rcases hθ with (⟨j, _, rfl, _⟩ | hsp) | ⟨pr, hpr, _, rfl⟩
          · exact hp'_wire a j
          · rcases hsp with hsp | hext
            · exact hsplit_wire a θ hsp
            · exact hextra_wire a θ hext
          · exact hcond_wire a pr hpr
    let w : Nat → Bool := fun q =>
      match (List.finRange m).find? (fun i => decide (p i = q)) with
      | some i => a i
      | none => v q
    have hw_eval1 : α₁.eval w = false := by
      rw [ipcForm_eval_eq_of_vars α₁ w v (fun q hq => by
        dsimp only [w]
        cases hf : (List.finRange m).find? (fun i => decide (p i = q)) with
        | none => rfl
        | some i =>
            exfalso
            have heq := of_decide_eq_true (List.find?_some (p := fun i => decide (p i = q)) hf)
            exact hα₁ i (heq ▸ hq))]
      exact hα1_false
    have hw_p' : ∀ j : Fin m, w (p' j) = !(a j) := fun j => by
      have hp'_none : (List.finRange m).find? (fun k => decide (p k = p' j)) = none := by
        rw [List.find?_eq_none]
        intro k _ heq
        exact hp_p' k j (of_decide_eq_true heq)
      dsimp only [w]; rw [hp'_none, hv j]
    have hw_pair : ∀ i : Fin m, w (p i) = true ∨ w (p' i) = true := fun i => by
      have hfind_p : ((List.finRange m).find? (fun k => decide (p k = p i))).isSome = true :=
        List.find?_isSome.mpr ⟨i, List.mem_finRange i, decide_eq_true rfl⟩
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hfind_p
      have hki : k = i :=
        hp_inj (of_decide_eq_true (List.find?_some (p := fun k => decide (p k = p i)) hk))
      have hwp : w (p i) = a i := by dsimp only [w]; rw [hk, hki]
      rw [hwp, hw_p' i]
      cases a i <;> simp
    have hPIJ_sound : ∀ θ, P_IJ θ = true → θ.eval w = true := by
      intro θ hθ
      dsimp only [P_IJ] at hθ
      cases hf : pPairs.find? (fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) with
      | some pr =>
          rw [hf] at hθ
          have hmem := List.mem_of_find?_eq_some hf
          have heq := of_decide_eq_true
            (List.find?_some (p := fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) hf)
          rw [List.mem_map] at hmem
          obtain ⟨i, _, rfl⟩ := hmem
          dsimp only at heq
          subst heq
          rw [hp_wire a i] at hθ
          have hfind : ((List.finRange m).find? (fun k => decide (p k = p i))).isSome = true :=
            List.find?_isSome.mpr ⟨i, List.mem_finRange i, decide_eq_true rfl⟩
          obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hfind
          have hki : k = i :=
            hp_inj (of_decide_eq_true (List.find?_some (p := fun k => decide (p k = p i)) hk))
          dsimp only [IPCForm.eval, w]
          rw [hk, hki]; exact hθ
      | none =>
          rw [hf] at hθ
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hθ
          rcases hθ with (⟨j, _, rfl, hnotaj⟩ | hsp) | ⟨pr, hpr, hnotap, rfl⟩
          · dsimp only [IPCForm.eval]; rw [hw_p' j]; exact hnotaj
          · rcases hsp with hsp | hext
            · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hsp
              dsimp only [IPCForm.eval]
              rcases hw_pair i with hp_t | hp'_t
              · rw [hp_t]; rfl
              · rw [hp'_t]; simp
            · exact hextra_eval θ hext w hw_pair
          · apply hcond_eval pr hpr w
            rw [hw_p' pr.1]; exact hnotap
    have hα1_not_mem : clPiMem rules P_IJ α₁ = false := by
      cases h1 : clPiMem rules P_IJ α₁ with
      | false => rfl
      | true =>
          exfalso
          have := clPiMem_sound_prop rules P_IJ (fun θ => θ.eval w = true) hPIJ_sound (hrules_sound w) α₁ h1
          rw [hw_eval1] at this; cases this
    have hPIJ_base_mem : ∀ θ, P_IJ θ = true → clPiMem rules P_IJ θ = true := fun θ hθ => by
      simp only [clPiMem, clPiInSet, hθ, Bool.true_or]
    have hPIJ_p : ∀ i : Fin m, P_IJ (.var (p i)) = a i := fun i => by
      dsimp only [P_IJ]
      have hfind : (pPairs.find? (fun pr => decide (pr.1 = .var (p i)))).isSome = true :=
        List.find?_isSome.mpr ⟨(.var (p i), .var i),
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, decide_eq_true rfl⟩
      obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp hfind
      rw [hpr, hp_wire a i]
    have hPIJ_p' : ∀ j : Fin m, a j = false → P_IJ (.var (p' j)) = true := fun j haj => by
      dsimp only [P_IJ]
      have hnone : pPairs.find? (fun pr => decide (pr.1 = .var (p' j))) = none := by
        rw [List.find?_eq_none]
        intro pr hpr heq
        rw [List.mem_map] at hpr
        obtain ⟨i, _, rfl⟩ := hpr
        exact hp_p' i j (IPCForm.var.inj (of_decide_eq_true heq))
      rw [hnone]
      simp only [Bool.or_eq_true]
      left; left
      exact List.any_eq_true.mpr ⟨j, List.mem_finRange j, by simp [haj]⟩
    have hPIJ_cond : ∀ pr ∈ condBase, a pr.1 = false → P_IJ pr.2 = true := fun pr hpr hfa => by
      dsimp only [P_IJ]
      have hnone : pPairs.find? (fun q => decide (q.1 = pr.2)) = none := by
        rw [List.find?_eq_none]
        intro q hq heq
        rw [List.mem_map] at hq
        obtain ⟨i, _, rfl⟩ := hq
        exact hcond_not_var pr hpr (p i) (of_decide_eq_true heq).symm
      rw [hnone]
      simp only [Bool.or_eq_true]
      right
      exact List.any_eq_true.mpr ⟨pr, hpr, by simp [hfa]⟩
    let P : IPCForm → Prop := fun θ => clPiMem rules P_IJ θ = true
    have hP_split : ∀ i : Fin m, P (.disj (.var (p i)) (.var (p' i))) ∧
        (P (.var (p i)) ∨ (P (.var (p' i)) ∧ ∀ pr ∈ condBase, pr.1 = i → P pr.2)) := by
      intro i
      have hmem_sp : (.disj (.var (p i)) (.var (p' i))) ∈ splitList := List.mem_ofFn.mpr ⟨i, rfl⟩
      have hsp_mem : P_IJ (.disj (.var (p i)) (.var (p' i))) = true := by
        dsimp only [P_IJ]
        have h1 : pPairs.find? (fun pr => decide (pr.1 = .disj (.var (p i)) (.var (p' i)))) = none := by
          rw [List.find?_eq_none]; intro pr hpr heq
          rw [List.mem_map] at hpr; obtain ⟨k, _, rfl⟩ := hpr
          have := of_decide_eq_true heq; cases this
        rw [h1]
        simp [hmem_sp]
      refine ⟨hPIJ_base_mem _ hsp_mem, ?_⟩
      cases hai : a i with
      | true => exact Or.inl (hPIJ_base_mem _ (by rw [hPIJ_p i, hai]))
      | false =>
          refine Or.inr ⟨hPIJ_base_mem _ (hPIJ_p' i hai), fun pr hpr heqi =>
            hPIJ_base_mem _ (hPIJ_cond pr hpr (by rw [heqi, hai]))⟩
    have hP_extra : ∀ θ ∈ extraBase, P θ := fun θ hθ => by
      apply hPIJ_base_mem
      dsimp only [P_IJ]
      cases hf1 : pPairs.find? (fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) with
      | some pr =>
          exfalso
          have hmem := List.mem_of_find?_eq_some hf1
          have heq := of_decide_eq_true
            (List.find?_some (p := fun pr : IPCForm × MonoWire m => decide (pr.1 = θ)) hf1)
          rw [List.mem_map] at hmem; obtain ⟨i, _, rfl⟩ := hmem
          exact hextra_not_var θ hθ (p i) heq.symm
      | none => simp [hθ]
    have hsl := hslash_goal P (clPiMem_closed rules P_IJ) hP_split hP_extra
    have hα0_mem : clPiMem rules P_IJ α₀ = true := by
      rcases hsl with h0 | h1
      · exact h0.1
      · exfalso; rw [h1.1] at hα1_not_mem; cases hα1_not_mem
    rw [clPiCircuit_eval]
    exact clPiMem_mono rules hPIJ_sub α₀ hα0_mem

/-- **Disjunction-Free Feasible Monotone Interpolation (`NM-IPC`):**
from a `t`-line `NMIPCDAG` proof of `α₀(p, r) ∨ α₁(p', s)` from `[p_i ∨ p'_i | i < m]`,
extracts an `O(t^3)`-gate well-formed `MonotoneCircuit m` interpolating `α₀` and `α₁`. -/
theorem nmIPC_monotone_interpolation {m : Nat} (p p' : Fin m → Nat)
    (hp_inj : Function.Injective p)
    (hp_p' : ∀ i j : Fin m, p i ≠ p' j)
    (α₀ α₁ : IPCForm)
    (hα₀ : ∀ j : Fin m, p' j ∉ α₀.vars)
    (hα₁ : ∀ i : Fin m, p i ∉ α₁.vars)
    (π : NMIPCDAG (ipcSplitHyps p p') (.disj α₀ α₁)) :
    ∃ C : MonotoneCircuit m,
      C.WellFormed ∧
      C.size ≤ 4 * (π.lines + 1) ^ 3 + 4 ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p i) = a i) → α₀.eval v = false → C.eval a = false) ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p' i) = !(a i)) → α₁.eval v = false → C.eval a = true) := by
  let rules := nmIPCRules π
  let U := rules.map ClPiRule.conc
  have hU : U.length ≤ rules.length := by simp [U]
  have hrules_sound : ∀ ρ : Nat → Bool, ∀ r ∈ rules,
      (∀ θ ∈ r.hyps, θ.eval ρ = true) → r.conc.eval ρ = true := by
    intro ρ r hr hhyps
    dsimp only [rules, nmIPCRules] at hr
    rw [List.mem_map] at hr
    obtain ⟨nd, hnd, rfl⟩ := hr
    exact nmIPCRun_classical_node_sound π.steps π.valid ρ nd hnd hhyps
  have hslash_goal : ∀ P : IPCForm → Prop,
      (∀ r ∈ rules, (∀ θ ∈ r.hyps, P θ) → P r.conc) →
      (∀ i : Fin m, P (.disj (.var (p i)) (.var (p' i))) ∧
        (P (.var (p i)) ∨ (P (.var (p' i)) ∧ ∀ pr ∈ ([] : List (Fin m × IPCForm)), pr.1 = i → P pr.2))) →
      (∀ θ ∈ ([] : List IPCForm), P θ) →
      (P α₀ ∧ slashedIPC P α₀) ∨ (P α₁ ∧ slashedIPC P α₁) := by
    intro P hcl hsp _
    refine (nmIPC_slash_sound π P hcl (fun θ hθ => ?_)).2
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hθ
    have hsi := hsp i
    refine ⟨hsi.1, ?_⟩
    rcases hsi.2 with hp | ⟨hp', _⟩
    · exact Or.inl ⟨hp, trivial⟩
    · exact Or.inr ⟨hp', trivial⟩
  simpa [rules, nmIPCRules_length] using
    ipcMonoInterpCore p p' hp_inj hp_p' α₀ α₁ hα₀ hα₁
      [] (fun _ h => by cases h) (fun _ h => by cases h)
      [] (fun _ h => by cases h) (fun _ h => by cases h)
      rules U (nmIPCRules_hyps_in_concs π) hU hrules_sound hslash_goal

/-- **Disjunction-Free Feasible Monotone Interpolation (`NM_→`):**
from a `t`-line `NMImpDAG [] (impSplitGoal u p p' α₀ α₁)` proof (with `u` fresh from `p, p', α₀, α₁`),
extracts a well-formed `O(t^3)`-gate `MonotoneCircuit m` interpolating `α₀` and `α₁`. -/
theorem nmImp_monotone_interpolation {m : Nat} (u : Nat) (p p' : Fin m → Nat)
    (hp_inj : Function.Injective p)
    (hp_p' : ∀ i j : Fin m, p i ≠ p' j)
    (hu_p : ∀ i : Fin m, p i ≠ u)
    (hu_p' : ∀ j : Fin m, p' j ≠ u)
    (α₀ α₁ : ImpForm)
    (hu₀ : u ∉ α₀.vars)
    (hu₁ : u ∉ α₁.vars)
    (hα₀ : ∀ j : Fin m, p' j ∉ α₀.vars)
    (hα₁ : ∀ i : Fin m, p i ∉ α₁.vars)
    (π : NMImpDAG [] (impSplitGoal u p p' α₀ α₁)) :
    ∃ C : MonotoneCircuit m,
      C.WellFormed ∧
      C.size ≤ 4 * (π.lines + 1) ^ 3 + 4 ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p i) = a i) → α₀.eval v = false → C.eval a = false) ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p' i) = !(a i)) → α₁.eval v = false → C.eval a = true) := by
  let D : IPCForm := .disj α₀.toIPCForm α₁.toIPCForm
  let σ : Nat → IPCForm := fun q => if q = u then D else .var q
  let π_ipc := nmImpDAG_to_nmIPCDAG π
  let π' := nmIPCDAG_subst σ π_ipc
  have hlen' : π'.lines = π.lines := by
    dsimp only [π', π_ipc]
    rw [nmIPCDAG_subst_lines, nmImpDAG_to_nmIPCDAG_lines]
  have hσ₀ : α₀.toIPCForm.subst σ = α₀.toIPCForm := by
    apply IPCForm.subst_eq_of_vars
    intro q hq
    have hq' := (impForm_toIPCForm_vars α₀ q).mp hq
    have hne : q ≠ u := fun h => hu₀ (h ▸ hq')
    simp [σ, hne]
  have hσ₁ : α₁.toIPCForm.subst σ = α₁.toIPCForm := by
    apply IPCForm.subst_eq_of_vars
    intro q hq
    have hq' := (impForm_toIPCForm_vars α₁ q).mp hq
    have hne : q ≠ u := fun h => hu₁ (h ▸ hq')
    simp [σ, hne]
  let splitD : List IPCForm :=
    List.ofFn (fun i : Fin m => IPCForm.imp (.imp (.var (p i)) D) (.imp (.imp (.var (p' i)) D) D))
  let extraBase : List IPCForm :=
    [.imp α₀.toIPCForm D, .imp α₁.toIPCForm D] ++ splitD
  let condBase : List (Fin m × IPCForm) :=
    List.ofFn (fun i : Fin m => (i, IPCForm.imp (.imp (.var (p' i)) D) D))
  have hextra_not_var : ∀ θ ∈ extraBase, ∀ q : Nat, θ ≠ .var q := by
    intro θ hθ q hq
    rcases List.mem_append.mp hθ with hL | hR
    · rcases List.mem_cons.mp hL with rfl | hL2
      · cases hq
      · obtain rfl := List.mem_singleton.mp hL2; cases hq
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hR; cases hq
  have hextra_eval : ∀ θ ∈ extraBase, ∀ ρ : Nat → Bool,
      (∀ i : Fin m, ρ (p i) = true ∨ ρ (p' i) = true) → θ.eval ρ = true := by
    intro θ hθ ρ hpair
    rcases List.mem_append.mp hθ with hL | hR
    · rcases List.mem_cons.mp hL with rfl | hL2
      · dsimp only [IPCForm.eval, D]; cases α₀.toIPCForm.eval ρ <;> simp
      · obtain rfl := List.mem_singleton.mp hL2
        dsimp only [IPCForm.eval, D]; cases α₁.toIPCForm.eval ρ <;> cases α₀.toIPCForm.eval ρ <;> simp
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hR
      dsimp only [IPCForm.eval]
      rcases hpair i with h1 | h2
      · rw [h1]; cases (ρ (p' i)) <;> cases D.eval ρ <;> simp
      · rw [h2]; cases (ρ (p i)) <;> cases D.eval ρ <;> simp
  have hcond_not_var : ∀ pr ∈ condBase, ∀ q : Nat, pr.2 ≠ .var q := by
    intro pr hpr q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpr; cases hq
  have hcond_eval : ∀ pr ∈ condBase, ∀ ρ : Nat → Bool, ρ (p' pr.1) = true → pr.2.eval ρ = true := by
    intro pr hpr ρ hp'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpr
    dsimp only [IPCForm.eval]
    rw [hp']; cases D.eval ρ <;> simp
  have hsplit_subst : (impSplitGoal u p p' α₀ α₁).toIPCForm.subst σ =
      splitD.foldr IPCForm.imp (.imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D)) := by
    have hbase : ((α₀.imp (.var u)).imp ((α₁.imp (.var u)).imp (.var u))).toIPCForm.subst σ =
        .imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D) := by
      simp [ImpForm.toIPCForm, IPCForm.subst, σ, hσ₀, hσ₁]
    have hfold : ∀ (fs : List (Fin m)),
        ((fs.map (fun i =>
          (ImpForm.var (p i) |>.imp (.var u)).imp ((ImpForm.var (p' i) |>.imp (.var u)).imp (.var u)))).foldr
          ImpForm.imp ((α₀.imp (.var u)).imp ((α₁.imp (.var u)).imp (.var u)))).toIPCForm.subst σ =
          (fs.map (fun i =>
            IPCForm.imp (.imp (.var (p i)) D) (.imp (.imp (.var (p' i)) D) D))).foldr
            IPCForm.imp (.imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D)) := by
      intro fs
      induction fs with
      | nil => exact hbase
      | cons i rest ih =>
          simp only [List.map_cons, List.foldr_cons, ImpForm.toIPCForm, IPCForm.subst] at ih ⊢
          have hpi : σ (p i) = .var (p i) := by simp [σ, hu_p i]
          have hpi' : σ (p' i) = .var (p' i) := by simp [σ, hu_p' i]
          have hsu : σ u = D := by simp [σ]
          rw [hpi, hpi', hsu, ih]
    simpa only [impSplitGoal, splitD, List.ofFn_eq_map] using hfold (List.finRange m)
  let π'' : NMIPCDAG [] (splitD.foldr IPCForm.imp
      (.imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D))) :=
    hsplit_subst ▸ π'
  let rules := nmIPCRules π''
  let U := rules.map ClPiRule.conc
  have hU : U.length ≤ rules.length := by simp [U]
  have hrules_len : rules.length = π.lines := by
    have heq : π''.lines = π'.lines := nmIPCDAG_cast_lines hsplit_subst π'
    rw [nmIPCRules_length, heq, hlen']
  have hrules_sound : ∀ ρ : Nat → Bool, ∀ r ∈ rules,
      (∀ θ ∈ r.hyps, θ.eval ρ = true) → r.conc.eval ρ = true := by
    intro ρ r hr hhyps
    dsimp only [rules, nmIPCRules] at hr
    rw [List.mem_map] at hr
    obtain ⟨nd, hnd, rfl⟩ := hr
    exact nmIPCRun_classical_node_sound π''.steps π''.valid ρ nd hnd hhyps
  have hα₀_vars : ∀ j : Fin m, p' j ∉ α₀.toIPCForm.vars :=
    fun j hm => hα₀ j ((impForm_toIPCForm_vars α₀ (p' j)).mp hm)
  have hα₁_vars : ∀ i : Fin m, p i ∉ α₁.toIPCForm.vars :=
    fun i hm => hα₁ i ((impForm_toIPCForm_vars α₁ (p i)).mp hm)
  have hslash_goal : ∀ P : IPCForm → Prop,
      (∀ r ∈ rules, (∀ θ ∈ r.hyps, P θ) → P r.conc) →
      (∀ i : Fin m, P (.disj (.var (p i)) (.var (p' i))) ∧
        (P (.var (p i)) ∨ (P (.var (p' i)) ∧ ∀ pr ∈ condBase, pr.1 = i → P pr.2))) →
      (∀ θ ∈ extraBase, P θ) →
      (P α₀.toIPCForm ∧ slashedIPC P α₀.toIPCForm) ∨
        (P α₁.toIPCForm ∧ slashedIPC P α₁.toIPCForm) := by
    intro P hcl hsp hextra
    have hgoal_sl := nmIPC_slash_sound π'' P hcl (fun _ h => by cases h)
    by_cases h0 : P α₀.toIPCForm ∧ slashedIPC P α₀.toIPCForm
    · exact Or.inl h0
    · by_cases h1 : P α₁.toIPCForm ∧ slashedIPC P α₁.toIPCForm
      · exact Or.inr h1
      · exfalso
        let rec stepFold : ∀ fs : List IPCForm,
            (∀ θ ∈ fs, P θ ∧ slashedIPC P θ) →
            P (fs.foldr IPCForm.imp (.imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D))) ∧
              slashedIPC P (fs.foldr IPCForm.imp
                (.imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D))) →
            P (.imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D)) ∧
              slashedIPC P (.imp (.imp α₀.toIPCForm D) (.imp (.imp α₁.toIPCForm D) D))
          | [], _, h => h
          | f :: fs, hfs, h =>
              stepFold fs (fun θ hθ => hfs θ (List.mem_cons_of_mem _ hθ))
                (h.2 (hfs f List.mem_cons_self))
        have hsplitD_sl : ∀ θ ∈ splitD, P θ ∧ slashedIPC P θ := by
          intro θ hθ
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hθ
          have hmem_sp : P (IPCForm.imp (.imp (.var (p i)) D) (.imp (.imp (.var (p' i)) D) D)) :=
            hextra _ (List.mem_append_right _ hθ)
          refine ⟨hmem_sp, fun hp => ?_⟩
          rcases (hsp i).2 with hp_i | ⟨hp'_i, hcond_i⟩
          · have hD := hp.2 ⟨hp_i, trivial⟩
            rcases hD.2 with ha | hb
            · exact False.elim (h0 ha)
            · exact False.elim (h1 hb)
          · have hcond_mem : P (IPCForm.imp (.imp (.var (p' i)) D) D) :=
              hcond_i (i, IPCForm.imp (.imp (.var (p' i)) D) D)
                (List.mem_ofFn.mpr ⟨i, rfl⟩) rfl
            refine ⟨hcond_mem, fun hp' => ?_⟩
            have hD := hp'.2 ⟨hp'_i, trivial⟩
            rcases hD.2 with ha | hb
            · exact False.elim (h0 ha)
            · exact False.elim (h1 hb)
        have hbot_imp := stepFold splitD hsplitD_sl hgoal_sl
        have hmem_a0D : P (.imp α₀.toIPCForm D) :=
          hextra (.imp α₀.toIPCForm D) (List.mem_append_left _ List.mem_cons_self)
        have hmem_a1D : P (.imp α₁.toIPCForm D) :=
          hextra (.imp α₁.toIPCForm D)
            (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hsl_a0D : slashedIPC P (.imp α₀.toIPCForm D) := fun ha => False.elim (h0 ha)
        have hsl_a1D : slashedIPC P (.imp α₁.toIPCForm D) := fun hb => False.elim (h1 hb)
        have hD := (hbot_imp.2 ⟨hmem_a0D, hsl_a0D⟩).2 ⟨hmem_a1D, hsl_a1D⟩
        rcases hD.2 with ha | hb
        · exact h0 ha
        · exact h1 hb
  obtain ⟨C, hwf, hsz, h0, h1⟩ :=
    ipcMonoInterpCore p p' hp_inj hp_p' α₀.toIPCForm α₁.toIPCForm hα₀_vars hα₁_vars
      extraBase hextra_not_var hextra_eval condBase hcond_not_var hcond_eval
      rules U (nmIPCRules_hyps_in_concs π'') hU hrules_sound hslash_goal
  refine ⟨C, hwf, ?_, ?_, ?_⟩
  · rwa [hrules_len] at hsz
  · intro a v hv hev
    rw [← ImpForm.eval_toIPCForm] at hev
    exact h0 a v hv hev
  · intro a v hv hev
    rw [← ImpForm.eval_toIPCForm] at hev
    exact h1 a v hv hev

/-- **Disjunction-Free Feasible Monotone Interpolation (`IPC_→`):**
from a `t`-line `IPCImpFrege [] (impSplitGoal u p p' α₀ α₁)` proof,
extracts a well-formed `O(t^3)`-gate `MonotoneCircuit m` interpolating `α₀` and `α₁`. -/
theorem ipcImpFrege_monotone_interpolation {m : Nat} (u : Nat) (p p' : Fin m → Nat)
    (hp_inj : Function.Injective p)
    (hp_p' : ∀ i j : Fin m, p i ≠ p' j)
    (hu_p : ∀ i : Fin m, p i ≠ u)
    (hu_p' : ∀ j : Fin m, p' j ≠ u)
    (α₀ α₁ : ImpForm)
    (hu₀ : u ∉ α₀.vars)
    (hu₁ : u ∉ α₁.vars)
    (hα₀ : ∀ j : Fin m, p' j ∉ α₀.vars)
    (hα₁ : ∀ i : Fin m, p i ∉ α₁.vars)
    (π : IPCImpFrege [] (impSplitGoal u p p' α₀ α₁)) :
    ∃ C : MonotoneCircuit m,
      C.WellFormed ∧
      C.size ≤ 4 * (9 * π.lines + 1) ^ 3 + 4 ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p i) = a i) → α₀.eval v = false → C.eval a = false) ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p' i) = !(a i)) → α₁.eval v = false → C.eval a = true) := by
  let π_nm := ipcImpFrege_to_nmImpDAG π
  have hle := ipcImpFrege_to_nmImpDAG_lines_le π
  obtain ⟨C, hwf, hsz, h0, h1⟩ :=
    nmImp_monotone_interpolation u p p' hp_inj hp_p' hu_p hu_p' α₀ α₁ hu₀ hu₁ hα₀ hα₁ π_nm
  refine ⟨C, hwf, Nat.le_trans hsz ?_, h0, h1⟩
  gcongr

/-- **Disjunction-Free Feasible Monotone Interpolation (`IPC-Frege`):**
from a `t`-line `IPCFrege (ipcSplitHyps p p') (.disj α₀ α₁)` proof,
extracts a well-formed `O(t^3)`-gate `MonotoneCircuit m` interpolating `α₀` and `α₁`. -/
theorem ipcFrege_monotone_interpolation {m : Nat} (p p' : Fin m → Nat)
    (hp_inj : Function.Injective p)
    (hp_p' : ∀ i j : Fin m, p i ≠ p' j)
    (α₀ α₁ : IPCForm)
    (hα₀ : ∀ j : Fin m, p' j ∉ α₀.vars)
    (hα₁ : ∀ i : Fin m, p i ∉ α₁.vars)
    (π : IPCFrege (ipcSplitHyps p p') (.disj α₀ α₁)) :
    ∃ C : MonotoneCircuit m,
      C.WellFormed ∧
      C.size ≤ 4 * (11 * π.lines + 1) ^ 3 + 4 ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p i) = a i) → α₀.eval v = false → C.eval a = false) ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p' i) = !(a i)) → α₁.eval v = false → C.eval a = true) := by
  let π_nm := ipcFrege_to_nmIPCDAG π
  have hle := ipcFrege_to_nmIPCDAG_lines_le π
  obtain ⟨C, hwf, hsz, h0, h1⟩ :=
    nmIPC_monotone_interpolation p p' hp_inj hp_p' α₀ α₁ hα₀ hα₁ π_nm
  refine ⟨C, hwf, Nat.le_trans hsz ?_, h0, h1⟩
  gcongr

/-- **Disjunction-Free Feasible Monotone Interpolation (`IPC-EF`):**
from a `t`-line `IPCEF (ipcSplitHyps p p') (.disj α₀ α₁)` proof,
extracts a well-formed `O(t^3)`-gate `MonotoneCircuit m` interpolating `α₀` and `α₁`. -/
theorem ipcEF_monotone_interpolation {m : Nat} (p p' : Fin m → Nat)
    (hp_inj : Function.Injective p)
    (hp_p' : ∀ i j : Fin m, p i ≠ p' j)
    (α₀ α₁ : IPCForm)
    (hα₀ : ∀ j : Fin m, p' j ∉ α₀.vars)
    (hα₁ : ∀ i : Fin m, p i ∉ α₁.vars)
    (π : IPCEF (ipcSplitHyps p p') (.disj α₀ α₁)) :
    ∃ C : MonotoneCircuit m,
      C.WellFormed ∧
      C.size ≤ 4 * (55 * π.lines + 1) ^ 3 + 4 ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p i) = a i) → α₀.eval v = false → C.eval a = false) ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p' i) = !(a i)) → α₁.eval v = false → C.eval a = true) := by
  let π_nm := ipcEF_to_nmIPCDAG π
  have hle := ipcEF_to_nmIPCDAG_lines_le π
  obtain ⟨C, hwf, hsz, h0, h1⟩ :=
    nmIPC_monotone_interpolation p p' hp_inj hp_p' α₀ α₁ hα₀ hα₁ π_nm
  refine ⟨C, hwf, Nat.le_trans hsz ?_, h0, h1⟩
  gcongr

end PNP.IntuitionisticFrege
