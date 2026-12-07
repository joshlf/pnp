/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VGRS91NormalLogicProgCore

/-!
# Gelfond–Lifschitz Reduct, Alternating Fixpoint `γ_P²`, and Exact Equivalence with `WFS(P)`

This module formalizes the Gelfond–Lifschitz reduct, Van Gelder's alternating fixpoint operator
`γ_P` and `γ_P²`, the **Exact Equivalence Theorem** between the unfounded-set well-founded model
`WFS(P)` (`W_P`) and the alternating fixpoint `(U_∞, A \ O_∞)` (`γ_P²`), and an executable
early-stopping polynomial-iteration algorithm `computeWFS` with a verified work bound.

## Contents

1. **Positive (Definite Horn) Ground Programs (`PosRule A`, `PosProg A`, `posTP`, `posLFP`):**
   - Immediate consequence `posTP Q S` and least Herbrand model `posLFP Q := (posTP Q)^[|A|] ∅`
     (`posTP_mono`, `posLFP_fixed`, `posLFP_le_of_prefix`, `posLFP_mono_prog`).
2. **Gelfond–Lifschitz Reduct (`reduct P J`) and Antitone Operator `γ_P`:**
   - `reduct P J`: keeps every rule `r ∈ P` whose negative body `r.neg` is disjoint from `J`,
     stripping all negative literals (Gelfond & Lifschitz 1988).
   - `gamma P J := posLFP (reduct P J)`: proved **antitone** (`gamma_antitone`), hence
     `gammaSq P J := gamma P (gamma P J)` is **monotone** (`gammaSq_mono`).
3. **Van Gelder's Alternating Fixpoint (`altUnder`, `altOver`, `altWFS`):**
   - Under-estimate sequence `altUnderIter P k := (gammaSq P)^[k] ∅` (ascending) and
     over-estimate sequence `altOverIter P k := gamma P (altUnderIter P k)` (descending).
   - Inductive bracket invariant `altUnderIter P k ⊆ altOverIter P k` for every `k`
     (`altUnderIter_subset_altOverIter`), yielding consistency of `(U_∞, univ \ O_∞)` where
     `U_∞ := altUnder P` and `O_∞ := altOver P`.
   - Mutual fixed-point equations `gamma P (altOver P) = altUnder P` and
     `gamma P (altUnder P) = altOver P`, plus `altWFS P : PartialInterp A`.
4. **Flagship Theorem 1 — Exact Equivalence `altWFS P = WFS P` (`vgrs91_alternating_fixpoint_equiv`):**
   - Unconditional equality `(altUnder P, univ \ altOver P) = WFS P` for every finite ground
     normal logic program `P` over any finite Herbrand base `A`!
   - Corollary characterizations: `gamma P (WFS P).t = univ \ (WFS P).f` and
     `gamma P (univ \ (WFS P).f) = (WFS P).t`.
5. **Executable Early-Stopping Algorithm (`computeWFS`) and Complexity Accounting:**
   - `iterUntilFixed` terminates as soon as a fixed point is reached (within `|A|` iterations),
     computing `computeWFS P = WFS P` (`computeWFS_eq_WFS`) with an explicit rule-evaluation
     budget `computeWFSWorkBound |A| |P|` (polynomial in `|A|` and `|P|`; with linear Horn
     propagation such as Dowling–Gallier, the classical runtime is `O(|A| · |P|)`).

## Prior Art Credit

- A. Van Gelder, K. A. Ross, and J. S. Schlipf, *"The well-founded semantics for general logic
  programs"*, *J. ACM* **38**(3):619–649 (1991), `doi:10.1145/116825.116838`.
- A. Van Gelder, *"The alternating fixpoint of logic programs with negation"*, PODS 1989 and
  *J. Comput. Syst. Sci.* **47**(1):185–221 (1993).
- M. Gelfond and V. Lifschitz, *"The stable model semantics for logic programming"*, ICLP/SLP 1988.
- Prior mechanizations of logic-programming, Datalog, and answer-set semantics exist in Coq,
  Isabelle/HOL, and Lean.
-/

namespace PNP.VGRS91AlternatingFixpointCore

open PNP.VGRS91NormalLogicProgCore

/-! ## Section 1: Ground Positive (Definite Horn) Logic Programs -/

/-- A ground positive (definite Horn) rule `head ← pos₁, ..., pos_m` with no negative literals. -/
structure PosRule (A : Type) where
  -- Head atom derived by the rule.
  head : A
  -- Positive body atoms required to hold.
  pos : List A
  deriving DecidableEq, Repr

/-- A finite ground positive logic program over Herbrand base `A`. -/
abbrev PosProg (A : Type) := List (PosRule A)

section PositiveProg

variable {A : Type} [DecidableEq A]

/-- Immediate consequence operator `posTP Q S` for a ground positive program `Q`. -/
def posTP (Q : PosProg A) (S : Finset A) : Finset A :=
  (Q.filter (fun r => r.pos.all (fun b => decide (b ∈ S)))).map PosRule.head |>.toFinset

/-- Membership characterization for `posTP Q S`. -/
theorem mem_posTP_iff (Q : PosProg A) (S : Finset A) (a : A) :
    a ∈ posTP Q S ↔ ∃ r ∈ Q, r.head = a ∧ ∀ b ∈ r.pos, b ∈ S := by
  simp only [posTP, List.mem_toFinset, List.mem_map, List.mem_filter, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hrQ, hpos⟩, rfl⟩
    exact ⟨r, hrQ, rfl, hpos⟩
  · rintro ⟨r, hrQ, rfl, hpos⟩
    exact ⟨r, ⟨hrQ, hpos⟩, rfl⟩

/-- `posTP Q` is monotone in the atom set `S`. -/
theorem posTP_mono (Q : PosProg A) {S₁ S₂ : Finset A} (h : S₁ ⊆ S₂) :
    posTP Q S₁ ⊆ posTP Q S₂ := by
  intro a ha
  rw [mem_posTP_iff] at ha ⊢
  rcases ha with ⟨r, hrQ, rfl, hpos⟩
  exact ⟨r, hrQ, rfl, fun b hb => h (hpos b hb)⟩

/-- `posTP` is monotone in the positive program `Q` (under rule inclusion). -/
theorem posTP_mono_prog {Q₁ Q₂ : PosProg A} (hQ : ∀ r ∈ Q₁, r ∈ Q₂) (S : Finset A) :
    posTP Q₁ S ⊆ posTP Q₂ S := by
  intro a ha
  rw [mem_posTP_iff] at ha ⊢
  rcases ha with ⟨r, hrQ, rfl, hpos⟩
  exact ⟨r, hQ r hrQ, rfl, hpos⟩

/-- A set `S : Finset A` is a **model** (closed under rules) of positive program `Q` iff
`posTP Q S ⊆ S`. -/
def IsPosModel (Q : PosProg A) (S : Finset A) : Prop :=
  ∀ r ∈ Q, (∀ b ∈ r.pos, b ∈ S) → r.head ∈ S

/-- `IsPosModel Q S` is equivalent to `posTP Q S ⊆ S`. -/
theorem isPosModel_iff_posTP_subset (Q : PosProg A) (S : Finset A) :
    IsPosModel Q S ↔ posTP Q S ⊆ S := by
  constructor
  · intro hM a ha
    rw [mem_posTP_iff] at ha
    rcases ha with ⟨r, hrQ, rfl, hpos⟩
    exact hM r hrQ hpos
  · intro hsub r hrQ hpos
    exact hsub ((mem_posTP_iff Q S r.head).mpr ⟨r, hrQ, rfl, hpos⟩)

section FinitePos

variable [Fintype A]

/-- Least Herbrand model `posLFP Q := (posTP Q)^[|A|] ∅` of a finite ground positive program `Q`. -/
def posLFP (Q : PosProg A) : Finset A :=
  (posTP Q)^[Fintype.card A] ∅

/-- `posLFP Q` is a fixed point of `posTP Q`. -/
theorem posLFP_fixed (Q : PosProg A) : posTP Q (posLFP Q) = posLFP Q :=
  finset_iterate_empty_isFixedPt (fun _ _ h => posTP_mono Q h)

/-- `posLFP Q` is a model of `Q`. -/
theorem posLFP_isPosModel (Q : PosProg A) : IsPosModel Q (posLFP Q) :=
  (isPosModel_iff_posTP_subset Q (posLFP Q)).mpr (le_of_eq (posLFP_fixed Q))

/-- `posLFP Q` is the least pre-fixed point (least model) of `Q`. -/
theorem posLFP_le_of_prefix (Q : PosProg A) {S : Finset A} (hS : posTP Q S ⊆ S) :
    posLFP Q ⊆ S :=
  finset_iterate_empty_le_of_prefix (fun _ _ h => posTP_mono Q h) hS

/-- `posLFP Q` is contained in every model of `Q`. -/
theorem posLFP_subset_of_isPosModel (Q : PosProg A) {S : Finset A} (hM : IsPosModel Q S) :
    posLFP Q ⊆ S :=
  posLFP_le_of_prefix Q ((isPosModel_iff_posTP_subset Q S).mp hM)

/-- `posLFP` is monotone in the positive program `Q`. -/
theorem posLFP_mono_prog {Q₁ Q₂ : PosProg A} (hQ : ∀ r ∈ Q₁, r ∈ Q₂) :
    posLFP Q₁ ⊆ posLFP Q₂ := by
  refine posLFP_le_of_prefix Q₁ ?_
  calc posTP Q₁ (posLFP Q₂) ⊆ posTP Q₂ (posLFP Q₂) := posTP_mono_prog hQ (posLFP Q₂)
    _ = posLFP Q₂ := posLFP_fixed Q₂

end FinitePos

end PositiveProg

/-! ## Section 2: Gelfond–Lifschitz Reduct and the Antitone Operator `γ_P` -/

section ReductAndGamma

variable {A : Type} [DecidableEq A]

/-- The **Gelfond–Lifschitz reduct** `reduct P J` of a normal logic program `P` relative to
an interpretation `J : Finset A`: delete every rule whose negative body intersects `J`, and
strip all negative literals from the surviving rules (Gelfond & Lifschitz 1988). -/
def reduct (P : NormalProg A) (J : Finset A) : PosProg A :=
  (P.filter (fun r => r.neg.all (fun c => decide (c ∉ J)))).map (fun r => ⟨r.head, r.pos⟩)

/-- Membership characterization for rules in `reduct P J`. -/
theorem mem_reduct_iff (P : NormalProg A) (J : Finset A) (q : PosRule A) :
    q ∈ reduct P J ↔
      ∃ r ∈ P, r.head = q.head ∧ r.pos = q.pos ∧ ∀ c ∈ r.neg, c ∉ J := by
  simp only [reduct, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hrP, hneg⟩, hq⟩
    cases hq
    exact ⟨r, hrP, rfl, rfl, hneg⟩
  · rintro ⟨r, hrP, hhead, hpos, hneg⟩
    refine ⟨r, ⟨hrP, hneg⟩, ?_⟩
    cases q
    simp only at hhead hpos
    subst hhead; subst hpos
    rfl

/-- Membership characterization for `posTP (reduct P J) S`. -/
theorem mem_posTP_reduct_iff (P : NormalProg A) (J S : Finset A) (a : A) :
    a ∈ posTP (reduct P J) S ↔
      ∃ r ∈ P, r.head = a ∧ (∀ c ∈ r.neg, c ∉ J) ∧ ∀ b ∈ r.pos, b ∈ S := by
  rw [mem_posTP_iff]
  constructor
  · rintro ⟨q, hq, hhead, hpos⟩
    rw [mem_reduct_iff] at hq
    rcases hq with ⟨r, hrP, hrhead, hrpos, hneg⟩
    refine ⟨r, hrP, hrhead.trans hhead, hneg, ?_⟩
    intro b hb
    exact hpos b (hrpos ▸ hb)
  · rintro ⟨r, hrP, hhead, hneg, hpos⟩
    refine ⟨⟨r.head, r.pos⟩, ?_, hhead, hpos⟩
    exact (mem_reduct_iff P J ⟨r.head, r.pos⟩).mpr ⟨r, hrP, rfl, rfl, hneg⟩

/-- The reduct is **antitone** in `J`: enlarging `J` can only delete more rules. -/
theorem reduct_antitone (P : NormalProg A) {J₁ J₂ : Finset A} (h : J₁ ⊆ J₂) :
    ∀ q ∈ reduct P J₂, q ∈ reduct P J₁ := by
  intro q hq
  rw [mem_reduct_iff] at hq ⊢
  rcases hq with ⟨r, hrP, hhead, hpos, hneg⟩
  exact ⟨r, hrP, hhead, hpos, fun c hc hcJ₁ => hneg c hc (h hcJ₁)⟩

/-- Each `reduct P J` has at most `P.length` rules. -/
theorem reduct_length_le (P : NormalProg A) (J : Finset A) :
    (reduct P J).length ≤ P.length := by
  unfold reduct
  rw [List.length_map]
  exact List.length_filter_le _ _

section FiniteGamma

variable [Fintype A]

/-- Van Gelder's **antitone Gelfond–Lifschitz operator** `γ_P(J) := lfp(T_{reduct P J})`. -/
def gamma (P : NormalProg A) (J : Finset A) : Finset A :=
  posLFP (reduct P J)

/-- Fixed-point equation for `gamma P J`: `posTP (reduct P J) (gamma P J) = gamma P J`. -/
theorem posTP_reduct_gamma (P : NormalProg A) (J : Finset A) :
    posTP (reduct P J) (gamma P J) = gamma P J :=
  posLFP_fixed (reduct P J)

/-- Least pre-fixed point characterization of `gamma P J`. -/
theorem gamma_le_of_prefix (P : NormalProg A) (J : Finset A) {S : Finset A}
    (hS : posTP (reduct P J) S ⊆ S) : gamma P J ⊆ S :=
  posLFP_le_of_prefix (reduct P J) hS

/-- **`γ_P` is antitone:** `J₁ ⊆ J₂ → γ_P(J₂) ⊆ γ_P(J₁)` (Van Gelder 1989/1993). -/
theorem gamma_antitone (P : NormalProg A) {J₁ J₂ : Finset A} (h : J₁ ⊆ J₂) :
    gamma P J₂ ⊆ gamma P J₁ :=
  posLFP_mono_prog (reduct_antitone P h)

/-- The **double-application alternating operator** `γ_P²(J) := γ_P(γ_P(J))`. -/
def gammaSq (P : NormalProg A) (J : Finset A) : Finset A :=
  gamma P (gamma P J)

/-- **`γ_P²` is monotone:** `J₁ ⊆ J₂ → γ_P²(J₁) ⊆ γ_P²(J₂)`. -/
theorem gammaSq_mono (P : NormalProg A) {J₁ J₂ : Finset A} (h : J₁ ⊆ J₂) :
    gammaSq P J₁ ⊆ gammaSq P J₂ :=
  gamma_antitone P (gamma_antitone P h)

/-! ## Section 3: Van Gelder's Alternating Fixpoint `(U_∞, O_∞)` -/

/-- The `k`-th under-estimate `U_k := (γ_P²)^[k](∅)` of true atoms. -/
def altUnderIter (P : NormalProg A) (k : ℕ) : Finset A :=
  (gammaSq P)^[k] ∅

/-- The `k`-th over-estimate `O_k := γ_P(U_k)` of non-false (possibly true) atoms. -/
def altOverIter (P : NormalProg A) (k : ℕ) : Finset A :=
  gamma P (altUnderIter P k)

/-- Step equation for `altUnderIter`: `U_{k+1} = γ_P(O_k)`. -/
theorem altUnderIter_succ (P : NormalProg A) (k : ℕ) :
    altUnderIter P (k + 1) = gamma P (altOverIter P k) :=
  Function.iterate_succ_apply' (gammaSq P) k ∅

/-- The under-estimate sequence `U_k` is ascending: `U_k ⊆ U_{k+1}`. -/
theorem altUnderIter_step_mono (P : NormalProg A) (k : ℕ) :
    altUnderIter P k ⊆ altUnderIter P (k + 1) :=
  finset_iterate_empty_mono (fun _ _ h => gammaSq_mono P h) k

/-- The over-estimate sequence `O_k` is descending: `O_{k+1} ⊆ O_k`. -/
theorem altOverIter_step_anti (P : NormalProg A) (k : ℕ) :
    altOverIter P (k + 1) ⊆ altOverIter P k :=
  gamma_antitone P (altUnderIter_step_mono P k)

/-- **Bracket Invariant:** For every `k : ℕ`, the under-estimate is contained in the
over-estimate (`U_k ⊆ O_k`). -/
theorem altUnderIter_subset_altOverIter (P : NormalProg A) (k : ℕ) :
    altUnderIter P k ⊆ altOverIter P k := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    have h1 : altUnderIter P (k + 1) ⊆ altOverIter P k := by
      rw [altUnderIter_succ]
      exact gamma_antitone P ih
    rw [altUnderIter_succ]
    exact gamma_antitone P h1

/-- The alternating fixpoint under-estimate `U_∞ := lfp(γ_P²) = (γ_P²)^[|A|](∅)`. -/
def altUnder (P : NormalProg A) : Finset A :=
  altUnderIter P (Fintype.card A)

/-- The alternating fixpoint over-estimate `O_∞ := γ_P(U_∞)`. -/
def altOver (P : NormalProg A) : Finset A :=
  gamma P (altUnder P)

/-- `U_∞` is a fixed point of `γ_P²`. -/
theorem gammaSq_altUnder (P : NormalProg A) :
    gammaSq P (altUnder P) = altUnder P :=
  finset_iterate_empty_isFixedPt (fun _ _ h => gammaSq_mono P h)

/-- `U_∞` is the least pre-fixed point of `γ_P²`. -/
theorem altUnder_le_of_prefix (P : NormalProg A) {S : Finset A} (hS : gammaSq P S ⊆ S) :
    altUnder P ⊆ S :=
  finset_iterate_empty_le_of_prefix (fun _ _ h => gammaSq_mono P h) hS

/-- Mutual fixed-point equation 1: `γ_P(O_∞) = U_∞`. -/
theorem gamma_altOver (P : NormalProg A) :
    gamma P (altOver P) = altUnder P :=
  gammaSq_altUnder P

/-- Mutual fixed-point equation 2: `γ_P(U_∞) = O_∞`. -/
theorem gamma_altUnder (P : NormalProg A) :
    gamma P (altUnder P) = altOver P := rfl

/-- `O_∞` is a fixed point of `γ_P²` as well (in fact its greatest fixed point!). -/
theorem gammaSq_altOver (P : NormalProg A) :
    gammaSq P (altOver P) = altOver P := by
  unfold gammaSq
  rw [gamma_altOver, gamma_altUnder]

/-- `O_∞` is the **greatest post-fixed point** of `γ_P²`: if `S ⊆ γ_P²(S)`, then `S ⊆ O_∞`. -/
theorem le_altOver_of_postfix (P : NormalProg A) {S : Finset A} (hS : S ⊆ gammaSq P S) :
    S ⊆ altOver P := by
  have hpre : gammaSq P (gamma P S) ⊆ gamma P S :=
    gamma_antitone P hS
  have hsub : altUnder P ⊆ gamma P S := altUnder_le_of_prefix P hpre
  calc S ⊆ gammaSq P S := hS
    _ = gamma P (gamma P S) := rfl
    _ ⊆ gamma P (altUnder P) := gamma_antitone P hsub
    _ = altOver P := rfl

/-- Consistency of the alternating fixpoint: `U_∞ ⊆ O_∞`. -/
theorem altUnder_subset_altOver (P : NormalProg A) :
    altUnder P ⊆ altOver P :=
  altUnderIter_subset_altOverIter P (Fintype.card A)

/-- Disjointness of `U_∞` and `univ \ O_∞`. -/
theorem disjoint_altUnder_sdiff_altOver (P : NormalProg A) :
    Disjoint (altUnder P) (Finset.univ \ altOver P) :=
  Finset.disjoint_left.mpr fun _ haU haF =>
    (Finset.mem_sdiff.mp haF).2 (altUnder_subset_altOver P haU)

/-- Van Gelder's **Alternating-Fixpoint Partial Interpretation**
`altWFS P := (U_∞, univ \ O_∞)` as a consistent `PartialInterp A`. -/
def altWFS (P : NormalProg A) : PartialInterp A where
  t := altUnder P
  f := Finset.univ \ altOver P
  disjoint := disjoint_altUnder_sdiff_altOver P

/-! ## Section 4: Flagship Theorem 1 — Exact Equivalence `altWFS P = WFS P` -/

/-- Direction 1a: `T_P(altWFS P) ⊆ U_∞`. -/
theorem TP_altWFS_subset (P : NormalProg A) :
    TP P (altWFS P) ⊆ (altWFS P).t := by
  intro a ha
  rw [mem_TP_iff] at ha
  rcases ha with ⟨r, hrP, hhead, hpos, hneg⟩
  have hneg' : ∀ c ∈ r.neg, c ∉ altOver P := by
    intro c hc
    exact (Finset.mem_sdiff.mp (hneg c hc)).2
  have hstep : a ∈ posTP (reduct P (altOver P)) (altUnder P) :=
    (mem_posTP_reduct_iff P (altOver P) (altUnder P) a).mpr ⟨r, hrP, hhead, hneg', hpos⟩
  have hfix : posTP (reduct P (altOver P)) (altUnder P) = altUnder P := by
    conv_lhs => rw [← gamma_altOver P]
    exact (posTP_reduct_gamma P (altOver P)).trans (gamma_altOver P)
  rw [hfix] at hstep
  exact hstep

/-- Direction 1b: `O_∞ ⊆ foundedClosure P (altWFS P)`. -/
theorem altOver_subset_foundedClosure_altWFS (P : NormalProg A) :
    altOver P ⊆ foundedClosure P (altWFS P) := by
  -- Show `S := foundedClosure P (altWFS P) ∩ altOver P` is a pre-fixed point of
  -- `posTP (reduct P (altUnder P))`.
  let S : Finset A := foundedClosure P (altWFS P) ∩ altOver P
  have hpre : posTP (reduct P (altUnder P)) S ⊆ S := by
    intro a ha
    rw [mem_posTP_reduct_iff] at ha
    rcases ha with ⟨r, hrP, hhead, hneg, hpos⟩
    have haO : a ∈ altOver P := by
      rw [← gamma_altUnder P, ← posTP_reduct_gamma P (altUnder P), mem_posTP_reduct_iff]
      exact ⟨r, hrP, hhead, hneg, fun b hb => (Finset.mem_inter.mp (hpos b hb)).2⟩
    have hnf : ¬ RuleBodyFalseRaw (altWFS P).toRaw r := by
      intro hf
      rcases hf with ⟨b, hb, hbf⟩ | ⟨c, hc, hct⟩
      · have hbO : b ∈ altOver P := (Finset.mem_inter.mp (hpos b hb)).2
        exact (Finset.mem_sdiff.mp hbf).2 hbO
      · exact hneg c hc hct
    have haF : a ∈ foundedClosure P (altWFS P) := by
      unfold foundedClosure
      rw [← foundedClosureRaw_fixed P (altWFS P).toRaw, mem_foundedStepRaw_iff]
      exact ⟨r, hrP, hhead, hnf, fun b hb => (Finset.mem_inter.mp (hpos b hb)).1⟩
    exact Finset.mem_inter.mpr ⟨haF, haO⟩
  have hsub : altOver P ⊆ S := gamma_le_of_prefix P (altUnder P) hpre
  exact hsub.trans Finset.inter_subset_left

/-- Direction 1c: `GUS P (altWFS P) ⊆ (altWFS P).f`. -/
theorem GUS_altWFS_subset (P : NormalProg A) :
    GUS P (altWFS P) ⊆ (altWFS P).f := by
  rw [GUS_eq_sdiff_foundedClosure]
  intro a ha
  rcases Finset.mem_sdiff.mp ha with ⟨huniv, hnf⟩
  exact Finset.mem_sdiff.mpr ⟨huniv, fun haO => hnf (altOver_subset_foundedClosure_altWFS P haO)⟩

/-- Direction 1: `WFS P ≤ altWFS P` in the information ordering. -/
theorem WFS_le_altWFS (P : NormalProg A) : WFS P ≤ altWFS P :=
  WFS_le_of_prefix P (TP_altWFS_subset P) (GUS_altWFS_subset P)

/-- Direction 2a: `univ \ (WFS P).f ⊆ γ_P((WFS P).t)`. -/
theorem sdiff_WFS_f_subset_gamma_WFS_t (P : NormalProg A) :
    Finset.univ \ (WFS P).f ⊆ gamma P (WFS P).t := by
  have hfc : Finset.univ \ (WFS P).f = foundedClosure P (WFS P) := by
    rw [WFS_f_eq_GUS P, GUS_eq_sdiff_foundedClosure P (WFS P), Finset.sdiff_sdiff_eq_self
      (Finset.subset_univ _)]
  rw [hfc]
  -- Every rule not falsified by `WFS P` survives `reduct P (WFS P).t`.
  have hpre : foundedStepRaw P (WFS P).toRaw (gamma P (WFS P).t) ⊆ gamma P (WFS P).t := by
    intro a ha
    rw [mem_foundedStepRaw_iff] at ha
    rcases ha with ⟨r, hrP, hhead, hnf, hpos⟩
    have hneg : ∀ c ∈ r.neg, c ∉ (WFS P).t := by
      intro c hc hct
      exact hnf (Or.inr ⟨c, hc, hct⟩)
    rw [← posTP_reduct_gamma P (WFS P).t, mem_posTP_reduct_iff]
    exact ⟨r, hrP, hhead, hneg, hpos⟩
  exact finset_iterate_empty_le_of_prefix (fun _ _ h => foundedStepRaw_mono P (WFS P).toRaw h) hpre

/-- Direction 2b: `γ_P(univ \ (WFS P).f) ⊆ (WFS P).t`. -/
theorem gamma_sdiff_WFS_f_subset_WFS_t (P : NormalProg A) :
    gamma P (Finset.univ \ (WFS P).f) ⊆ (WFS P).t := by
  refine gamma_le_of_prefix P (Finset.univ \ (WFS P).f) ?_
  intro a ha
  rw [mem_posTP_reduct_iff] at ha
  rcases ha with ⟨r, hrP, hhead, hneg, hpos⟩
  have hneg' : ∀ c ∈ r.neg, c ∈ (WFS P).f := by
    intro c hc
    by_contra hnf
    exact hneg c hc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hnf⟩)
  rw [mem_WFS_t_iff]
  exact ⟨r, hrP, hhead, hpos, hneg'⟩

/-- Direction 2c: `(WFS P).t` is a pre-fixed point of `γ_P²`, hence `U_∞ ⊆ (WFS P).t`. -/
theorem altUnder_subset_WFS_t (P : NormalProg A) :
    altUnder P ⊆ (WFS P).t := by
  refine altUnder_le_of_prefix P ?_
  calc gammaSq P (WFS P).t
      = gamma P (gamma P (WFS P).t) := rfl
    _ ⊆ gamma P (Finset.univ \ (WFS P).f) := gamma_antitone P (sdiff_WFS_f_subset_gamma_WFS_t P)
    _ ⊆ (WFS P).t := gamma_sdiff_WFS_f_subset_WFS_t P

/-- Direction 2d: `univ \ O_∞ ⊆ (WFS P).f`. -/
theorem sdiff_altOver_subset_WFS_f (P : NormalProg A) :
    Finset.univ \ altOver P ⊆ (WFS P).f := by
  have hsub : Finset.univ \ (WFS P).f ⊆ altOver P :=
    (sdiff_WFS_f_subset_gamma_WFS_t P).trans (gamma_antitone P (altUnder_subset_WFS_t P))
  intro a ha
  have hnaO : a ∉ altOver P := (Finset.mem_sdiff.mp ha).2
  by_contra hnf
  exact hnaO (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hnf⟩))

/-- Direction 2: `altWFS P ≤ WFS P` in the information ordering. -/
theorem altWFS_le_WFS (P : NormalProg A) : altWFS P ≤ WFS P :=
  ⟨altUnder_subset_WFS_t P, sdiff_altOver_subset_WFS_f P⟩

/-- **Flagship Theorem 1 — Exact Equivalence of Unfounded-Set `W_P` and Alternating-Fixpoint
`γ_P²` Constructions (Van Gelder 1989/1993; VGRS 1991):**
Unconditionally for every finite ground normal logic program `P` over a finite Herbrand base `A`,
`(U_∞, A \ O_∞) = WFS(P)`, where `U_∞ = lfp(γ_P²)` and `O_∞ = γ_P(U_∞)`. -/
theorem vgrs91_alternating_fixpoint_equiv (P : NormalProg A) :
    altWFS P = WFS P :=
  le_antisymm (altWFS_le_WFS P) (WFS_le_altWFS P)

/-- Corollary: `(WFS P).t = altUnder P = lfp(γ_P²)`. -/
theorem WFS_t_eq_altUnder (P : NormalProg A) :
    (WFS P).t = altUnder P :=
  (congrArg PartialInterp.t (vgrs91_alternating_fixpoint_equiv P)).symm

/-- Corollary: `(WFS P).f = Finset.univ \ altOver P`. -/
theorem WFS_f_eq_sdiff_altOver (P : NormalProg A) :
    (WFS P).f = Finset.univ \ altOver P :=
  (congrArg PartialInterp.f (vgrs91_alternating_fixpoint_equiv P)).symm

/-- Corollary: `γ_P((WFS P).t) = Finset.univ \ (WFS P).f`. -/
theorem gamma_WFS_t_eq_sdiff_f (P : NormalProg A) :
    gamma P (WFS P).t = Finset.univ \ (WFS P).f := by
  rw [WFS_t_eq_altUnder P, WFS_f_eq_sdiff_altOver P, gamma_altUnder P,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]

/-- Corollary: `γ_P(Finset.univ \ (WFS P).f) = (WFS P).t`. -/
theorem gamma_sdiff_WFS_f_eq_t (P : NormalProg A) :
    gamma P (Finset.univ \ (WFS P).f) = (WFS P).t := by
  rw [← gamma_WFS_t_eq_sdiff_f P, WFS_t_eq_altUnder P]
  exact gammaSq_altUnder P

/-- Corollary: `altWFS P` is itself a fixed point of `W_P`. -/
theorem altWFS_isFixedPt_WP (P : NormalProg A) :
    TP P (altWFS P) = (altWFS P).t ∧ GUS P (altWFS P) = (altWFS P).f := by
  rw [vgrs91_alternating_fixpoint_equiv P]
  exact ⟨(WFS_t_eq_TP P).symm, (WFS_f_eq_GUS P).symm⟩

/-! ## Section 5: Executable Early-Stopping Algorithm `computeWFS` and Work Bounds -/

/-- Generic early-stopping fixed-point loop: applies `F` up to `fuel` times starting from `x`,
returning immediately upon reaching `F x = x`. -/
def iterUntilFixed {α : Type} [DecidableEq α] (F : α → α) : ℕ → α → α
  | 0, x => x
  | fuel + 1, x =>
    let x' := F x
    if x' = x then x else iterUntilFixed F fuel x'

/-- `iterUntilFixed F fuel x` always equals `F^[fuel] x` whenever a fixed point reached early
stays fixed. -/
theorem iterUntilFixed_eq_iterate {α : Type} [DecidableEq α] (F : α → α) :
    ∀ (fuel : ℕ) (x : α), iterUntilFixed F fuel x = F^[fuel] x := by
  intro fuel
  induction fuel with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    simp only [iterUntilFixed]
    split_ifs with hfx
    · -- `F x = x`, so `F^[k + 1] x = x`
      have hfix : ∀ m, F^[m] x = x := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfx]
      exact (hfix (k + 1)).symm
    · rw [ih (F x), Function.iterate_succ_apply]

/-- Fast executable least Herbrand model of a positive program `Q` using early-stopping iteration. -/
def computePosLFP (Q : PosProg A) : Finset A :=
  iterUntilFixed (posTP Q) (Fintype.card A) ∅

/-- `computePosLFP Q` equals `posLFP Q`. -/
theorem computePosLFP_eq_posLFP (Q : PosProg A) :
    computePosLFP Q = posLFP Q :=
  iterUntilFixed_eq_iterate (posTP Q) (Fintype.card A) ∅

/-- Fast executable `γ_P(J)` using `computePosLFP`. -/
def computeGamma (P : NormalProg A) (J : Finset A) : Finset A :=
  computePosLFP (reduct P J)

/-- `computeGamma P J = gamma P J`. -/
theorem computeGamma_eq_gamma (P : NormalProg A) (J : Finset A) :
    computeGamma P J = gamma P J :=
  computePosLFP_eq_posLFP (reduct P J)

/-- Fast executable `γ_P²(J)` using `computeGamma`. -/
def computeGammaSq (P : NormalProg A) (J : Finset A) : Finset A :=
  computeGamma P (computeGamma P J)

/-- `computeGammaSq P J = gammaSq P J`. -/
theorem computeGammaSq_eq_gammaSq (P : NormalProg A) (J : Finset A) :
    computeGammaSq P J = gammaSq P J := by
  unfold computeGammaSq gammaSq
  rw [computeGamma_eq_gamma, computeGamma_eq_gamma]

/-- Fast executable under-estimate `U_∞` via early-stopping alternating iteration. -/
def computeAltUnder (P : NormalProg A) : Finset A :=
  iterUntilFixed (computeGammaSq P) (Fintype.card A) ∅

/-- `computeAltUnder P = altUnder P`. -/
theorem computeAltUnder_eq_altUnder (P : NormalProg A) :
    computeAltUnder P = altUnder P := by
  have hfun : computeGammaSq P = gammaSq P := funext (computeGammaSq_eq_gammaSq P)
  unfold computeAltUnder altUnder altUnderIter
  rw [iterUntilFixed_eq_iterate, hfun]

/-- Fast executable over-estimate `O_∞ := computeGamma P (computeAltUnder P)`. -/
def computeAltOver (P : NormalProg A) : Finset A :=
  computeGamma P (computeAltUnder P)

/-- `computeAltOver P = altOver P`. -/
theorem computeAltOver_eq_altOver (P : NormalProg A) :
    computeAltOver P = altOver P := by
  unfold computeAltOver altOver
  rw [computeGamma_eq_gamma, computeAltUnder_eq_altUnder]

/-- **Executable Polynomial-Time Well-Founded Model Algorithm (`computeWFS`):**
Computes `(U_∞, A \ O_∞)` via early-stopping alternating fixpoint iteration. -/
def computeWFS (P : NormalProg A) : PartialInterp A where
  t := computeAltUnder P
  f := Finset.univ \ computeAltOver P
  disjoint := by
    rw [computeAltUnder_eq_altUnder, computeAltOver_eq_altOver]
    exact disjoint_altUnder_sdiff_altOver P

/-- **Exact Correctness of `computeWFS`:**
`computeWFS P = WFS P` unconditionally for every finite ground normal logic program `P`. -/
theorem computeWFS_eq_WFS (P : NormalProg A) :
    computeWFS P = WFS P := by
  rw [← vgrs91_alternating_fixpoint_equiv P]
  refine PartialInterp.ext (computeAltUnder_eq_altUnder P) ?_
  dsimp only [computeWFS, altWFS]
  rw [computeAltOver_eq_altOver]

/-- Step-counting variant of `iterUntilFixed`: returns `(result, stepsPerformed)`. -/
def iterUntilFixedSteps {α : Type} [DecidableEq α] (F : α → α) : ℕ → α → α × ℕ
  | 0, x => (x, 0)
  | fuel + 1, x =>
    let x' := F x
    if x' = x then (x, 1)
    else
      let res := iterUntilFixedSteps F fuel x'
      (res.1, res.2 + 1)

/-- The step counter of `iterUntilFixedSteps` never exceeds `fuel`, and its first projection
agrees with `iterUntilFixed`. -/
theorem iterUntilFixedSteps_spec {α : Type} [DecidableEq α] (F : α → α) :
    ∀ (fuel : ℕ) (x : α),
      (iterUntilFixedSteps F fuel x).1 = iterUntilFixed F fuel x ∧
      (iterUntilFixedSteps F fuel x).2 ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro x; exact ⟨rfl, le_rfl⟩
  | succ k ih =>
    intro x
    simp only [iterUntilFixedSteps, iterUntilFixed]
    split_ifs with hfx
    · exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le k)⟩
    · obtain ⟨h1, h2⟩ := ih (F x)
      exact ⟨h1, Nat.succ_le_succ h2⟩

/-- Explicit outer-iteration step count of `computeWFS`: at most `|A|` alternating steps
(each performing two `posLFP` calls, each performing at most `|A|` scans of at most `|P|` rules,
giving an explicit polynomial rule-inspection upper bound `(2 * |A| + 1) * |A| * |P|`, while
classical linear-time Horn propagation per reduct gives `O(|A| · |P|)`). -/
def computeWFSOuterSteps (P : NormalProg A) : ℕ :=
  (iterUntilFixedSteps (computeGammaSq P) (Fintype.card A) ∅).2

/-- Upper bound on the outer alternating-fixpoint rounds of `computeWFS`: at most `|A|`. -/
theorem computeWFSOuterSteps_le_card (P : NormalProg A) :
    computeWFSOuterSteps P ≤ Fintype.card A :=
  (iterUntilFixedSteps_spec (computeGammaSq P) (Fintype.card A) ∅).2

/-- Total naive rule-evaluation work bound `(2 * |A| + 1) * |A| * |P|` for `computeWFS`:
each outer round evaluates `γ_P` twice (`2 * |A|` calls) plus one final `γ_P(U_∞)` call (`+1`),
and each `γ_P` performs at most `|A|` scans over at most `|P|` rules. -/
def computeWFSWorkBound (numAtoms numRules : ℕ) : ℕ :=
  (2 * numAtoms + 1) * numAtoms * numRules

/-- The total number of `gamma` evaluations `(2 * outerSteps + 1)` multiplied by the per-call
scan budget `|A| * |P|` is bounded by `computeWFSWorkBound |A| |P|`. -/
theorem computeWFS_work_le_bound (P : NormalProg A) :
    (2 * computeWFSOuterSteps P + 1) * Fintype.card A * P.length ≤
      computeWFSWorkBound (Fintype.card A) P.length := by
  unfold computeWFSWorkBound
  have h := computeWFSOuterSteps_le_card P
  have h1 : 2 * computeWFSOuterSteps P + 1 ≤ 2 * Fintype.card A + 1 := by omega
  exact Nat.mul_le_mul_right P.length (Nat.mul_le_mul_right (Fintype.card A) h1)

end FiniteGamma

end ReductAndGamma

end PNP.VGRS91AlternatingFixpointCore
