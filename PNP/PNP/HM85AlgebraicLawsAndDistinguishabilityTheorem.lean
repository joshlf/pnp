/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HM85LTSAndBisimulationCore
import PNP.HM85ModalLogicAndHennessyMilnerCore
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite CCS Algebraic Completeness (`A1`–`A4`) and Trace vs. Bisimulation Separation

This module formalizes the process-algebraic half of Matthew Hennessy and Robin Milner,
*Algebraic laws for nondeterminism and concurrency* (*Journal of the ACM* 32(1):137–161, 1985,
`doi:10.1145/2455.2460`), together with Milner's classic vending-machine separation between
trace equivalence and strong bisimilarity. Prior mechanizations of finite CCS algebraic
completeness and process-equivalence separations exist in Coq, Isabelle/HOL, and Agda, building
on Milner's *A Calculus of Communicating Systems* (1980) and *Communication and Concurrency*
(1989).

## Main Definitions and Results

1. **Finite Process Algebra (`Proc Act`, `ProcStep`, `procLTS`)**:
   Basic finite CCS process terms (`nil`, action prefix `act a P`, nondeterministic choice
   `choice P Q`), exact structural operational semantics (`ProcStep`), image-finiteness
   (`procLTS_imageFinite`), and strong bisimilarity congruence (`bisim_prefix`, `bisim_choice`,
   `bisim_congr`).
2. **Flagship Theorem 2 (Soundness & Completeness of `A1`–`A4`)**:
   - Equational calculus `HMEq` with commutativity (`A1`), associativity (`A2`), idempotence
     (`A3`), right-identity (`A4`), and prefix/choice congruence.
   - Soundness (`hm85_algebra_sound : HMEq P Q → Bisim (procLTS Act) P Q`).
   - Completeness (`hm85_algebra_complete : Bisim (procLTS Act) P Q → HMEq P Q`) via head
     normal forms (`summands` / `sumOf`), absorption (`hmEq_absorb`), and strong induction on
     process height — requiring no decidability or finiteness hypotheses on `Act`.
   - Combined equivalence (`hm85_algebra_sound_and_complete : Bisim (procLTS Act) P Q ↔ HMEq P Q`).
3. **Flagship Theorem 3 (Trace Equivalence vs. Bisimulation & Milner's Vending Machines)**:
   - Trace semantics (`HasTrace`, `TraceEquiv`), `bisim_imp_traceEquiv`, and coincidence on
     deterministic LTSs (`deterministic_bisim_iff_traceEquiv`).
   - Milner's vending-machine pair `a.(b.0 + c.0)` vs. `a.b.0 + a.c.0`
     (`hm85_vending_machine_separation`): trace-equivalent, not bisimilar, and separated by the
     explicit HML formula `⟨a⟩(⟨b⟩ ⊤ ∧ ⟨c⟩ ⊤)`.
   - Failure of left-distributivity `a.(P + Q) = a.P + a.Q` in both `HMEq` and `Bisim`
     (`hm85_left_distributivity_fails`).
   - Kernel-verified `decide` / `rfl` witnesses on an explicit 8-state `FinLTS 8 3` encoding of
     the vending machines (`decideBisim`, `hmlEval`, and `HMEq` normal-form derivation).
-/

namespace PNP.HM85AlgebraicLawsAndDistinguishabilityTheorem

open PNP.HM85LTSAndBisimulationCore
open PNP.HM85ModalLogicAndHennessyMilnerCore

/-! ## Section 1: Finite Process Algebra (`Proc Act`) and Operational Semantics -/

/-- Finite basic CCS process terms over action alphabet `Act`: inaction `0`, action prefix
`a.P`, and nondeterministic choice `P + Q`. -/
inductive Proc (Act : Type*) where
  -- Inaction / deadlocked process `0`.
  | nil : Proc Act
  -- Action prefix `a.P`.
  | act : Act → Proc Act → Proc Act
  -- Nondeterministic choice `P + Q`.
  | choice : Proc Act → Proc Act → Proc Act
  deriving DecidableEq, Repr

/-- Structural operational semantics (SOS) for finite basic CCS processes. -/
inductive ProcStep {Act : Type*} : Proc Act → Act → Proc Act → Prop where
  -- Prefix rule: `a.P --a--> P`.
  | act (a : Act) (P : Proc Act) : ProcStep (.act a P) a P
  -- Left choice rule: if `P --a--> P'` then `P + Q --a--> P'`.
  | choiceL {P P' Q : Proc Act} {a : Act} : ProcStep P a P' → ProcStep (.choice P Q) a P'
  -- Right choice rule: if `Q --a--> Q'` then `P + Q --a--> Q'`.
  | choiceR {P Q Q' : Proc Act} {a : Act} : ProcStep Q a Q' → ProcStep (.choice P Q) a Q'

/-- The labeled transition system of all finite CCS processes over `Act`. -/
def procLTS (Act : Type*) : LTS (Proc Act) Act := ⟨ProcStep⟩

/-- Height (maximum transition chain length) of a finite CCS process. -/
def procDepth {Act : Type*} : Proc Act → ℕ
  | .nil => 0
  | .act _ P => procDepth P + 1
  | .choice P Q => max (procDepth P) (procDepth Q)

/-- Every SOS transition strictly decreases process height. -/
theorem procStep_depth_lt {Act : Type*} {P P' : Proc Act} {a : Act} (h : ProcStep P a P') :
    procDepth P' < procDepth P := by
  induction h with
  | act _ _ => exact Nat.lt_succ_self _
  | choiceL _ ih => exact lt_of_lt_of_le ih (Nat.le_max_left _ _)
  | choiceR _ ih => exact lt_of_lt_of_le ih (Nat.le_max_right _ _)

/-- `Proc.nil` has no outgoing transitions. -/
theorem procStep_nil_iff {Act : Type*} (a : Act) (P' : Proc Act) :
    ProcStep (.nil : Proc Act) a P' ↔ False :=
  ⟨(fun h => nomatch h), False.elim⟩

/-- Inversion lemma for transitions from `Proc.act b P`. -/
theorem procStep_act_iff {Act : Type*} (b a : Act) (P P' : Proc Act) :
    ProcStep (.act b P) a P' ↔ a = b ∧ P' = P := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ProcStep.act _ _

/-- Inversion lemma for transitions from `Proc.choice P Q`. -/
theorem procStep_choice_iff {Act : Type*} (P Q : Proc Act) (a : Act) (R : Proc Act) :
    ProcStep (.choice P Q) a R ↔ ProcStep P a R ∨ ProcStep Q a R := by
  constructor
  · intro h
    cases h with
    | choiceL hp => exact Or.inl hp
    | choiceR hq => exact Or.inr hq
  · rintro (hp | hq)
    · exact ProcStep.choiceL hp
    · exact ProcStep.choiceR hq

/-- Every finite CCS process has finitely many `a`-successors, so `procLTS Act` is
image-finite. -/
theorem procLTS_imageFinite (Act : Type*) : ImageFinite (procLTS Act) := by
  intro P a
  induction P with
  | nil =>
      have heq : { t : Proc Act | ProcStep .nil a t } = ∅ := by
        ext t; simp [procStep_nil_iff]
      change Set.Finite { t : Proc Act | ProcStep .nil a t }
      rw [heq]
      exact Set.finite_empty
  | act b P _ =>
      change Set.Finite { t : Proc Act | ProcStep (.act b P) a t }
      apply Set.Subsingleton.finite
      intro t₁ ht₁ t₂ ht₂
      change ProcStep (.act b P) a t₁ at ht₁
      change ProcStep (.act b P) a t₂ at ht₂
      rw [procStep_act_iff] at ht₁ ht₂
      exact ht₁.2.trans ht₂.2.symm
  | choice P Q ihP ihQ =>
      change Set.Finite { t : Proc Act | ProcStep (.choice P Q) a t }
      have heq : { t : Proc Act | ProcStep (.choice P Q) a t } =
          { t : Proc Act | ProcStep P a t } ∪ { t : Proc Act | ProcStep Q a t } := by
        ext t
        simp [procStep_choice_iff]
      rw [heq]
      exact ihP.union ihQ

/-- Action prefix is a congruence for strong bisimilarity. -/
theorem bisim_prefix {Act : Type*} (a : Act) {P Q : Proc Act} (h : Bisim (procLTS Act) P Q) :
    Bisim (procLTS Act) (.act a P) (.act a Q) := by
  rw [bisim_fixed_point]
  refine ⟨fun b P' hstep => ?_, fun b Q' hstep => ?_⟩
  · dsimp only [procLTS] at hstep
    rw [procStep_act_iff] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact ⟨Q, ProcStep.act b Q, h⟩
  · dsimp only [procLTS] at hstep
    rw [procStep_act_iff] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact ⟨P, ProcStep.act b P, h⟩

/-- Nondeterministic choice is a congruence for strong bisimilarity. -/
theorem bisim_choice {Act : Type*} {P₁ P₂ Q₁ Q₂ : Proc Act}
    (h₁ : Bisim (procLTS Act) P₁ Q₁) (h₂ : Bisim (procLTS Act) P₂ Q₂) :
    Bisim (procLTS Act) (.choice P₁ P₂) (.choice Q₁ Q₂) := by
  rw [bisim_fixed_point]
  refine ⟨fun a R hstep => ?_, fun a R hstep => ?_⟩
  · dsimp only [procLTS] at hstep
    rw [procStep_choice_iff] at hstep
    rcases hstep with hp₁ | hp₂
    · obtain ⟨Q₁', hq₁, hbis⟩ := (bisim_isBisim (procLTS Act) P₁ Q₁ h₁).1 a R hp₁
      exact ⟨Q₁', ProcStep.choiceL hq₁, hbis⟩
    · obtain ⟨Q₂', hq₂, hbis⟩ := (bisim_isBisim (procLTS Act) P₂ Q₂ h₂).1 a R hp₂
      exact ⟨Q₂', ProcStep.choiceR hq₂, hbis⟩
  · dsimp only [procLTS] at hstep
    rw [procStep_choice_iff] at hstep
    rcases hstep with hq₁ | hq₂
    · obtain ⟨P₁', hp₁, hbis⟩ := (bisim_isBisim (procLTS Act) P₁ Q₁ h₁).2 a R hq₁
      exact ⟨P₁', ProcStep.choiceL hp₁, hbis⟩
    · obtain ⟨P₂', hp₂, hbis⟩ := (bisim_isBisim (procLTS Act) P₂ Q₂ h₂).2 a R hq₂
      exact ⟨P₂', ProcStep.choiceR hp₂, hbis⟩

/-- Combined congruence theorem: strong bisimilarity is an equivalence relation preserved by
both prefixing and nondeterministic choice. -/
theorem bisim_congr (Act : Type*) :
    Equivalence (Bisim (procLTS Act)) ∧
    (∀ (a : Act) {P Q : Proc Act},
      Bisim (procLTS Act) P Q → Bisim (procLTS Act) (.act a P) (.act a Q)) ∧
    (∀ {P₁ P₂ Q₁ Q₂ : Proc Act},
      Bisim (procLTS Act) P₁ Q₁ → Bisim (procLTS Act) P₂ Q₂ →
        Bisim (procLTS Act) (.choice P₁ P₂) (.choice Q₁ Q₂)) :=
  ⟨bisim_equivalence (procLTS Act),
   fun a {_ _} h => bisim_prefix a h,
   fun {_ _ _ _} h₁ h₂ => bisim_choice h₁ h₂⟩

/-! ## Section 2: Flagship Theorem 2 — Soundness & Completeness of `A1`–`A4` -/

/-- The Hennessy–Milner (1985) equational axiomatization `A1`–`A4` for finite nondeterministic
processes: commutativity (`A1`), associativity (`A2`), idempotence (`A3`), right-identity
(`A4`), equivalence rules, and congruence for prefix and choice. -/
inductive HMEq {Act : Type*} : Proc Act → Proc Act → Prop where
  -- Reflexivity: `P = P`.
  | refl (P : Proc Act) : HMEq P P
  -- Symmetry: `P = Q → Q = P`.
  | symm {P Q : Proc Act} : HMEq P Q → HMEq Q P
  -- Transitivity: `P = Q → Q = R → P = R`.
  | trans {P Q R : Proc Act} : HMEq P Q → HMEq Q R → HMEq P R
  -- Action prefix congruence: `P = Q → a.P = a.Q`.
  | congPrefix (a : Act) {P Q : Proc Act} : HMEq P Q → HMEq (.act a P) (.act a Q)
  -- Choice congruence: `P₁ = Q₁ → P₂ = Q₂ → P₁ + P₂ = Q₁ + Q₂`.
  | congChoice {P₁ P₂ Q₁ Q₂ : Proc Act} :
      HMEq P₁ Q₁ → HMEq P₂ Q₂ → HMEq (.choice P₁ P₂) (.choice Q₁ Q₂)
  -- Axiom `A1` (commutativity): `P + Q = Q + P`.
  | a1_comm (P Q : Proc Act) : HMEq (.choice P Q) (.choice Q P)
  -- Axiom `A2` (associativity): `(P + Q) + R = P + (Q + R)`.
  | a2_assoc (P Q R : Proc Act) : HMEq (.choice (.choice P Q) R) (.choice P (.choice Q R))
  -- Axiom `A3` (idempotence): `P + P = P`.
  | a3_idem (P : Proc Act) : HMEq (.choice P P) P
  -- Axiom `A4` (right identity): `P + 0 = P`.
  | a4_nil (P : Proc Act) : HMEq (.choice P .nil) P

/-- Helper: left identity `0 + P = P` derived from `A1` and `A4`. -/
theorem hmEq_nil_left {Act : Type*} (P : Proc Act) : HMEq (.choice .nil P) P :=
  HMEq.trans (HMEq.a1_comm .nil P) (HMEq.a4_nil P)

/-- **Soundness of `A1`–`A4` (`hm85_algebra_sound`):**
Every equational derivation `HMEq P Q` implies strong bisimilarity `Bisim (procLTS Act) P Q`. -/
theorem hm85_algebra_sound {Act : Type*} {P Q : Proc Act} (h : HMEq P Q) :
    Bisim (procLTS Act) P Q := by
  induction h with
  | refl P => exact bisim_refl (procLTS Act) P
  | symm _ ih => exact bisim_symm ih
  | trans _ _ ih₁ ih₂ => exact bisim_trans ih₁ ih₂
  | congPrefix a _ ih => exact bisim_prefix a ih
  | congChoice _ _ ih₁ ih₂ => exact bisim_choice ih₁ ih₂
  | a1_comm P Q =>
      rw [bisim_fixed_point]
      refine ⟨fun a R hstep => ?_, fun a R hstep => ?_⟩
      · dsimp only [procLTS] at hstep
        rw [procStep_choice_iff] at hstep
        rcases hstep with hp | hq
        · exact ⟨R, ProcStep.choiceR hp, bisim_refl _ R⟩
        · exact ⟨R, ProcStep.choiceL hq, bisim_refl _ R⟩
      · dsimp only [procLTS] at hstep
        rw [procStep_choice_iff] at hstep
        rcases hstep with hq | hp
        · exact ⟨R, ProcStep.choiceR hq, bisim_refl _ R⟩
        · exact ⟨R, ProcStep.choiceL hp, bisim_refl _ R⟩
  | a2_assoc P Q R =>
      rw [bisim_fixed_point]
      refine ⟨fun a S hstep => ?_, fun a S hstep => ?_⟩
      · dsimp only [procLTS] at hstep
        rw [procStep_choice_iff] at hstep
        rcases hstep with hpq | hr
        · rw [procStep_choice_iff] at hpq
          rcases hpq with hp | hq
          · exact ⟨S, ProcStep.choiceL hp, bisim_refl _ S⟩
          · exact ⟨S, ProcStep.choiceR (ProcStep.choiceL hq), bisim_refl _ S⟩
        · exact ⟨S, ProcStep.choiceR (ProcStep.choiceR hr), bisim_refl _ S⟩
      · dsimp only [procLTS] at hstep
        rw [procStep_choice_iff] at hstep
        rcases hstep with hp | hqr
        · exact ⟨S, ProcStep.choiceL (ProcStep.choiceL hp), bisim_refl _ S⟩
        · rw [procStep_choice_iff] at hqr
          rcases hqr with hq | hr
          · exact ⟨S, ProcStep.choiceL (ProcStep.choiceR hq), bisim_refl _ S⟩
          · exact ⟨S, ProcStep.choiceR hr, bisim_refl _ S⟩
  | a3_idem P =>
      rw [bisim_fixed_point]
      refine ⟨fun a R hstep => ?_, fun a R hstep => ?_⟩
      · dsimp only [procLTS] at hstep
        rw [procStep_choice_iff] at hstep
        rcases hstep with hp | hp
        · exact ⟨R, hp, bisim_refl _ R⟩
        · exact ⟨R, hp, bisim_refl _ R⟩
      · exact ⟨R, ProcStep.choiceL hstep, bisim_refl _ R⟩
  | a4_nil P =>
      rw [bisim_fixed_point]
      refine ⟨fun a R hstep => ?_, fun a R hstep => ?_⟩
      · dsimp only [procLTS] at hstep
        rw [procStep_choice_iff] at hstep
        rcases hstep with hp | hnil
        · exact ⟨R, hp, bisim_refl _ R⟩
        · cases hnil
      · exact ⟨R, ProcStep.choiceL hstep, bisim_refl _ R⟩

/-- Extracts the flat list of guarded top-level summands `(a, P')` of a finite process. -/
def summands {Act : Type*} : Proc Act → List (Act × Proc Act)
  | .nil => []
  | .act a P => [(a, P)]
  | .choice P Q => summands P ++ summands Q

/-- Reconstructs a right-associated sum `a₁.P₁ + (a₂.P₂ + ... + 0)` from a summand list. -/
def sumOf {Act : Type*} : List (Act × Proc Act) → Proc Act
  | [] => .nil
  | (a, P) :: xs => .choice (.act a P) (sumOf xs)

/-- Membership in `summands P` coincides exactly with the operational step relation `ProcStep`. -/
theorem mem_summands_iff_procStep {Act : Type*} (P : Proc Act) (a : Act) (P' : Proc Act) :
    (a, P') ∈ summands P ↔ ProcStep P a P' := by
  induction P with
  | nil => simp [summands, procStep_nil_iff]
  | act b Q _ =>
      simp only [summands, List.mem_singleton, Prod.mk.injEq, procStep_act_iff]
  | choice P Q ihP ihQ =>
      simp only [summands, List.mem_append, procStep_choice_iff, ihP, ihQ]

/-- `sumOf` distributes over list append up to `HMEq`. -/
theorem hmEq_sumOf_append {Act : Type*} (xs ys : List (Act × Proc Act)) :
    HMEq (sumOf (xs ++ ys)) (.choice (sumOf xs) (sumOf ys)) := by
  induction xs with
  | nil =>
      simp only [List.nil_append, sumOf]
      exact HMEq.symm (hmEq_nil_left (sumOf ys))
  | cons x xs ih =>
      rcases x with ⟨a, P⟩
      simp only [List.cons_append, sumOf]
      exact HMEq.trans
        (HMEq.congChoice (HMEq.refl (.act a P)) ih)
        (HMEq.symm (HMEq.a2_assoc (.act a P) (sumOf xs) (sumOf ys)))

/-- Every finite process is provably equal in `HMEq` to the right-associated sum of its
top-level guarded summands (head normal form). -/
theorem hmEq_sumOf_summands {Act : Type*} (P : Proc Act) : HMEq P (sumOf (summands P)) := by
  induction P with
  | nil => exact HMEq.refl .nil
  | act a P _ => exact HMEq.symm (HMEq.a4_nil (.act a P))
  | choice P Q ihP ihQ =>
      simp only [summands]
      exact HMEq.trans (HMEq.congChoice ihP ihQ) (HMEq.symm (hmEq_sumOf_append _ _))

/-- Helper: if `(a, Q') ∈ xs` and `HMEq P' Q'`, then `sumOf xs + a.P' = sumOf xs` in `HMEq`. -/
private theorem hmEq_sumOf_absorb {Act : Type*} {a : Act} {P' Q' : Proc Act}
    (heq : HMEq P' Q') :
    ∀ xs : List (Act × Proc Act), (a, Q') ∈ xs →
      HMEq (.choice (sumOf xs) (.act a P')) (sumOf xs)
  | [], hmem => nomatch hmem
  | (b, R) :: rest, hmem => by
      rcases List.mem_cons.mp hmem with hhead | htail
      · injection hhead with hab hQR
        subst hab
        subst hQR
        -- ((a.Q' + sumOf rest) + a.P') = ((a.Q' + a.Q') + sumOf rest) = a.Q' + sumOf rest
        have h1 : HMEq (.choice (.choice (.act a Q') (sumOf rest)) (.act a P'))
            (.choice (.choice (.act a Q') (sumOf rest)) (.act a Q')) :=
          HMEq.congChoice (HMEq.refl _) (HMEq.congPrefix a heq)
        have h2 : HMEq (.choice (.choice (.act a Q') (sumOf rest)) (.act a Q'))
            (.choice (.act a Q') (.choice (sumOf rest) (.act a Q'))) :=
          HMEq.a2_assoc _ _ _
        have h3 : HMEq (.choice (.act a Q') (.choice (sumOf rest) (.act a Q')))
            (.choice (.act a Q') (.choice (.act a Q') (sumOf rest))) :=
          HMEq.congChoice (HMEq.refl _) (HMEq.a1_comm _ _)
        have h4 : HMEq (.choice (.act a Q') (.choice (.act a Q') (sumOf rest)))
            (.choice (.choice (.act a Q') (.act a Q')) (sumOf rest)) :=
          HMEq.symm (HMEq.a2_assoc _ _ _)
        have h5 : HMEq (.choice (.choice (.act a Q') (.act a Q')) (sumOf rest))
            (.choice (.act a Q') (sumOf rest)) :=
          HMEq.congChoice (HMEq.a3_idem _) (HMEq.refl _)
        exact HMEq.trans h1 (HMEq.trans h2 (HMEq.trans h3 (HMEq.trans h4 h5)))
      · have ih := hmEq_sumOf_absorb heq rest htail
        exact HMEq.trans
          (HMEq.a2_assoc (.act b R) (sumOf rest) (.act a P'))
          (HMEq.congChoice (HMEq.refl (.act b R)) ih)

/-- **Absorption Lemma (`hmEq_absorb`):**
If `Q` can perform `a` to some `Q'` provably equal to `P'`, then `Q + a.P' = Q` in `HMEq`. -/
theorem hmEq_absorb {Act : Type*} {Q P' Q' : Proc Act} {a : Act}
    (hstep : ProcStep Q a Q') (heq : HMEq P' Q') :
    HMEq (.choice Q (.act a P')) Q := by
  have hmem : (a, Q') ∈ summands Q := (mem_summands_iff_procStep Q a Q').mpr hstep
  have h1 := HMEq.congChoice (hmEq_sumOf_summands Q) (HMEq.refl (.act a P'))
  have h2 := hmEq_sumOf_absorb heq (summands Q) hmem
  have h3 := HMEq.symm (hmEq_sumOf_summands Q)
  exact HMEq.trans h1 (HMEq.trans h2 h3)

/-- Helper: absorbing an entire list of summands into `Q` whenever each summand is matched
up to `HMEq` by an operational step of `Q`. -/
private theorem hmEq_absorb_sumOf {Act : Type*} (Q : Proc Act) :
    ∀ xs : List (Act × Proc Act),
      (∀ p ∈ xs, ∃ Q', ProcStep Q p.1 Q' ∧ HMEq p.2 Q') →
      HMEq (.choice Q (sumOf xs)) Q
  | [], _ => HMEq.a4_nil Q
  | (a, P') :: rest, hall => by
      obtain ⟨Q', hstep, heq⟩ := hall (a, P') (List.mem_cons_self ..)
      have h1 : HMEq (.choice Q (.choice (.act a P') (sumOf rest)))
          (.choice (.choice Q (.act a P')) (sumOf rest)) :=
        HMEq.symm (HMEq.a2_assoc Q (.act a P') (sumOf rest))
      have h2 : HMEq (.choice (.choice Q (.act a P')) (sumOf rest))
          (.choice Q (sumOf rest)) :=
        HMEq.congChoice (hmEq_absorb hstep heq) (HMEq.refl (sumOf rest))
      have h3 := hmEq_absorb_sumOf Q rest (fun p hp => hall p (List.mem_cons_of_mem _ hp))
      exact HMEq.trans h1 (HMEq.trans h2 h3)

/-- Helper: strong induction on `n ≥ max (procDepth P) (procDepth Q)` proving completeness of
`A1`–`A4` for strong bisimilarity. -/
private theorem hm85_algebra_complete_aux {Act : Type*} :
    ∀ n : ℕ, ∀ P Q : Proc Act,
      max (procDepth P) (procDepth Q) ≤ n →
      Bisim (procLTS Act) P Q → HMEq P Q
  | 0, P, Q, hle, _ => by
      have hP0 : procDepth P = 0 := Nat.eq_zero_of_le_zero (le_trans (Nat.le_max_left _ _) hle)
      have hQ0 : procDepth Q = 0 := Nat.eq_zero_of_le_zero (le_trans (Nat.le_max_right _ _) hle)
      have hP_empty : summands P = [] := by
        cases hs : summands P with
        | nil => rfl
        | cons x _ =>
            have hstep : ProcStep P x.1 x.2 :=
              (mem_summands_iff_procStep P x.1 x.2).mp (by simp [hs])
            have hlt := procStep_depth_lt hstep
            omega
      have hQ_empty : summands Q = [] := by
        cases hs : summands Q with
        | nil => rfl
        | cons x _ =>
            have hstep : ProcStep Q x.1 x.2 :=
              (mem_summands_iff_procStep Q x.1 x.2).mp (by simp [hs])
            have hlt := procStep_depth_lt hstep
            omega
      have hP_nil : HMEq P .nil := by
        have h := hmEq_sumOf_summands P
        rw [hP_empty] at h
        exact h
      have hQ_nil : HMEq Q .nil := by
        have h := hmEq_sumOf_summands Q
        rw [hQ_empty] at h
        exact h
      exact HMEq.trans hP_nil (HMEq.symm hQ_nil)
  | n + 1, P, Q, hle, hbis => by
      have hP_le : procDepth P ≤ n + 1 := le_trans (Nat.le_max_left _ _) hle
      have hQ_le : procDepth Q ≤ n + 1 := le_trans (Nat.le_max_right _ _) hle
      have hQP : HMEq (.choice Q P) Q := by
        have habs : HMEq (.choice Q (sumOf (summands P))) Q := by
          apply hmEq_absorb_sumOf Q (summands P)
          rintro ⟨a, P'⟩ hmem
          have hstepP : ProcStep P a P' := (mem_summands_iff_procStep P a P').mp hmem
          obtain ⟨Q', hstepQ, hbis'⟩ := (bisim_isBisim (procLTS Act) P Q hbis).1 a P' hstepP
          have hP'lt := procStep_depth_lt hstepP
          have hQ'lt := procStep_depth_lt hstepQ
          have hmax : max (procDepth P') (procDepth Q') ≤ n := max_le (by omega) (by omega)
          exact ⟨Q', hstepQ, hm85_algebra_complete_aux n P' Q' hmax hbis'⟩
        exact HMEq.trans (HMEq.congChoice (HMEq.refl Q) (hmEq_sumOf_summands P)) habs
      have hPQ : HMEq (.choice P Q) P := by
        have habs : HMEq (.choice P (sumOf (summands Q))) P := by
          apply hmEq_absorb_sumOf P (summands Q)
          rintro ⟨a, Q'⟩ hmem
          have hstepQ : ProcStep Q a Q' := (mem_summands_iff_procStep Q a Q').mp hmem
          obtain ⟨P', hstepP, hbis'⟩ := (bisim_isBisim (procLTS Act) P Q hbis).2 a Q' hstepQ
          have hP'lt := procStep_depth_lt hstepP
          have hQ'lt := procStep_depth_lt hstepQ
          have hmax : max (procDepth Q') (procDepth P') ≤ n := max_le (by omega) (by omega)
          exact ⟨P', hstepP, hm85_algebra_complete_aux n Q' P' hmax (bisim_symm hbis')⟩
        exact HMEq.trans (HMEq.congChoice (HMEq.refl P) (hmEq_sumOf_summands Q)) habs
      exact HMEq.trans (HMEq.symm hPQ) (HMEq.trans (HMEq.a1_comm P Q) hQP)

/-- **Completeness of `A1`–`A4` (`hm85_algebra_complete`):**
For ALL finite processes `P, Q : Proc Act` (over any action type `Act`), strong bisimilarity
implies provability in the Hennessy–Milner equational system `HMEq`. -/
theorem hm85_algebra_complete {Act : Type*} {P Q : Proc Act} (hbis : Bisim (procLTS Act) P Q) :
    HMEq P Q :=
  hm85_algebra_complete_aux (max (procDepth P) (procDepth Q)) P Q (Nat.le_refl _) hbis

/-- **Flagship Theorem 2 (HM85 Algebraic Soundness & Completeness):**
Strong bisimilarity on finite nondeterministic processes is completely axiomatized by the
four laws `A1`–`A4` (commutativity, associativity, idempotence, and `0`-identity). -/
theorem hm85_algebra_sound_and_complete {Act : Type*} (P Q : Proc Act) :
    Bisim (procLTS Act) P Q ↔ HMEq P Q :=
  ⟨hm85_algebra_complete, hm85_algebra_sound⟩

/-! ## Section 3: Flagship Theorem 3 — Trace Equivalence vs. Bisimulation Separation -/

/-- `HasTrace L s w` holds when state `s` can execute the finite action sequence `w`. -/
inductive HasTrace {S Act : Type*} (L : LTS S Act) : S → List Act → Prop where
  -- Every state can execute the empty trace `[]`.
  | nil (s : S) : HasTrace L s []
  -- If `s --a--> s'` and `s'` has trace `w`, then `s` has trace `a :: w`.
  | cons {s s' : S} {a : Act} {w : List Act} :
      L.step s a s' → HasTrace L s' w → HasTrace L s (a :: w)

/-- Two states are trace-equivalent if they exhibit the exact same set of finite action traces. -/
def TraceEquiv {S Act : Type*} (L : LTS S Act) (s t : S) : Prop :=
  ∀ w : List Act, HasTrace L s w ↔ HasTrace L t w

/-- Trace equivalence is an equivalence relation on states. -/
theorem traceEquiv_equivalence {S Act : Type*} (L : LTS S Act) : Equivalence (TraceEquiv L) :=
  ⟨fun _ _ => Iff.rfl, fun h w => (h w).symm, fun h₁ h₂ w => (h₁ w).trans (h₂ w)⟩

/-- Helper: strong bisimilarity preserves traces in one direction. -/
private theorem bisim_imp_hasTrace {S Act : Type*} {L : LTS S Act} {w : List Act} :
    ∀ {s t : S}, Bisim L s t → HasTrace L s w → HasTrace L t w := by
  induction w with
  | nil => intro _ t _ _; exact HasTrace.nil t
  | cons a ws ih =>
      intro s t hbis htr
      cases htr with
      | cons hstep hrest =>
          obtain ⟨t', ht', hbis'⟩ := (bisim_isBisim L s t hbis).1 a _ hstep
          exact HasTrace.cons ht' (ih hbis' hrest)

/-- Strong bisimilarity implies trace equivalence on every LTS. -/
theorem bisim_imp_traceEquiv {S Act : Type*} {L : LTS S Act} {s t : S} (h : Bisim L s t) :
    TraceEquiv L s t :=
  fun _ => ⟨bisim_imp_hasTrace h, bisim_imp_hasTrace (bisim_symm h)⟩

/-- **Deterministic Coincidence (`deterministic_bisim_iff_traceEquiv`):**
On any deterministic LTS, strong bisimilarity and trace equivalence coincide exactly. -/
theorem deterministic_bisim_iff_traceEquiv {S Act : Type*} {L : LTS S Act}
    (hdet : Deterministic L) (s t : S) :
    Bisim L s t ↔ TraceEquiv L s t := by
  constructor
  · exact bisim_imp_traceEquiv
  · intro hte
    refine bisim_coind (R := TraceEquiv L) ?_ hte
    intro x y hxy
    refine ⟨fun a x' hx' => ?_, fun a y' hy' => ?_⟩
    · have htr_x : HasTrace L x [a] := HasTrace.cons hx' (HasTrace.nil x')
      have htr_y : HasTrace L y [a] := (hxy [a]).mp htr_x
      cases htr_y with
      | cons hy' _ =>
          rename_i y' _
          refine ⟨y', hy', fun w => ?_⟩
          constructor
          · intro hw
            have h1 : HasTrace L y (a :: w) := (hxy (a :: w)).mp (HasTrace.cons hx' hw)
            cases h1 with
            | cons hy'' hw'' =>
                have heq : _ = y' := hdet y a _ y' hy'' hy'
                exact heq ▸ hw''
          · intro hw
            have h1 : HasTrace L x (a :: w) := (hxy (a :: w)).mpr (HasTrace.cons hy' hw)
            cases h1 with
            | cons hx'' hw'' =>
                have heq : _ = x' := hdet x a _ x' hx'' hx'
                exact heq ▸ hw''
    · have htr_y : HasTrace L y [a] := HasTrace.cons hy' (HasTrace.nil y')
      have htr_x : HasTrace L x [a] := (hxy [a]).mpr htr_y
      cases htr_x with
      | cons hx' _ =>
          rename_i x' _
          refine ⟨x', hx', fun w => ?_⟩
          constructor
          · intro hw
            have h1 : HasTrace L y (a :: w) := (hxy (a :: w)).mp (HasTrace.cons hx' hw)
            cases h1 with
            | cons hy'' hw'' =>
                have heq : _ = y' := hdet y a _ y' hy'' hy'
                exact heq ▸ hw''
          · intro hw
            have h1 : HasTrace L x (a :: w) := (hxy (a :: w)).mpr (HasTrace.cons hy' hw)
            cases h1 with
            | cons hx'' hw'' =>
                have heq : _ = x' := hdet x a _ x' hx'' hx'
                exact heq ▸ hw''

/-- Action alphabet for Milner's classic vending-machine counterexample:
insert coin (`a`), dispense coffee (`b`), or dispense tea (`c`). -/
inductive VendAct where
  -- Insert a coin (`a`).
  | coin : VendAct
  -- Dispense coffee (`b`).
  | coffee : VendAct
  -- Dispense tea (`c`).
  | tea : VendAct
  deriving DecidableEq, Repr

/-- Milner's deterministic-after-coin vending machine `a.(b.0 + c.0)`: after inserting a coin,
the customer can still choose either coffee or tea. -/
def vendingChoice : Proc VendAct :=
  .act .coin (.choice (.act .coffee .nil) (.act .tea .nil))

/-- Milner's pre-committing vending machine `a.b.0 + a.c.0`: inserting a coin nondeterministically
commits to either coffee-only or tea-only. -/
def vendingSplit : Proc VendAct :=
  .choice (.act .coin (.act .coffee .nil)) (.act .coin (.act .tea .nil))

/-- The canonical Hennessy–Milner distinguishing formula `⟨a⟩(⟨b⟩ ⊤ ∧ ⟨c⟩ ⊤)` separating
`vendingChoice` from `vendingSplit`. -/
def vendingDistinguisher : HML VendAct :=
  .dia .coin (.and (.dia .coffee .tt) (.dia .tea .tt))

/-- Exact characterization of the finite traces of `vendingChoice`. -/
theorem vendingChoice_hasTrace_iff (w : List VendAct) :
    HasTrace (procLTS VendAct) vendingChoice w ↔
      w = [] ∨ w = [.coin] ∨ w = [.coin, .coffee] ∨ w = [.coin, .tea] := by
  constructor
  · intro h
    cases h with
    | nil => exact Or.inl rfl
    | cons h1 hrest =>
        cases h1
        cases hrest with
        | nil => exact Or.inr (Or.inl rfl)
        | cons h2 hrest2 =>
            cases h2 with
            | choiceL hc =>
                cases hc
                cases hrest2 with
                | nil => exact Or.inr (Or.inr (Or.inl rfl))
                | cons h3 _ => cases h3
            | choiceR ht =>
                cases ht
                cases hrest2 with
                | nil => exact Or.inr (Or.inr (Or.inr rfl))
                | cons h3 _ => cases h3
  · rintro (rfl | rfl | rfl | rfl)
    · exact HasTrace.nil _
    · exact HasTrace.cons (ProcStep.act VendAct.coin _) (HasTrace.nil _)
    · exact HasTrace.cons (ProcStep.act VendAct.coin _)
        (HasTrace.cons (ProcStep.choiceL (ProcStep.act VendAct.coffee .nil))
          (HasTrace.nil Proc.nil))
    · exact HasTrace.cons (ProcStep.act VendAct.coin _)
        (HasTrace.cons (ProcStep.choiceR (ProcStep.act VendAct.tea .nil))
          (HasTrace.nil Proc.nil))

/-- Exact characterization of the finite traces of `vendingSplit`. -/
theorem vendingSplit_hasTrace_iff (w : List VendAct) :
    HasTrace (procLTS VendAct) vendingSplit w ↔
      w = [] ∨ w = [.coin] ∨ w = [.coin, .coffee] ∨ w = [.coin, .tea] := by
  constructor
  · intro h
    cases h with
    | nil => exact Or.inl rfl
    | cons h1 hrest =>
        cases h1 with
        | choiceL hc =>
            cases hc
            cases hrest with
            | nil => exact Or.inr (Or.inl rfl)
            | cons h2 hrest2 =>
                cases h2
                cases hrest2 with
                | nil => exact Or.inr (Or.inr (Or.inl rfl))
                | cons h3 _ => cases h3
        | choiceR ht =>
            cases ht
            cases hrest with
            | nil => exact Or.inr (Or.inl rfl)
            | cons h2 hrest2 =>
                cases h2
                cases hrest2 with
                | nil => exact Or.inr (Or.inr (Or.inr rfl))
                | cons h3 _ => cases h3
  · rintro (rfl | rfl | rfl | rfl)
    · exact HasTrace.nil _
    · exact HasTrace.cons (ProcStep.choiceL (ProcStep.act VendAct.coin _)) (HasTrace.nil _)
    · exact HasTrace.cons (ProcStep.choiceL (ProcStep.act VendAct.coin _))
        (HasTrace.cons (ProcStep.act VendAct.coffee .nil) (HasTrace.nil Proc.nil))
    · exact HasTrace.cons (ProcStep.choiceR (ProcStep.act VendAct.coin _))
        (HasTrace.cons (ProcStep.act VendAct.tea .nil) (HasTrace.nil Proc.nil))

/-- `vendingChoice` and `vendingSplit` have the exact same finite traces. -/
theorem vending_traceEquiv : TraceEquiv (procLTS VendAct) vendingChoice vendingSplit :=
  fun w => (vendingChoice_hasTrace_iff w).trans (vendingSplit_hasTrace_iff w).symm

/-- `vendingChoice` satisfies `⟨a⟩(⟨b⟩ ⊤ ∧ ⟨c⟩ ⊤)`. -/
theorem vending_distinguisher_sat :
    hmlSat (procLTS VendAct) vendingChoice vendingDistinguisher :=
  ⟨.choice (.act VendAct.coffee .nil) (.act VendAct.tea .nil),
   ProcStep.act VendAct.coin _,
   ⟨⟨.nil, ProcStep.choiceL (ProcStep.act VendAct.coffee .nil), trivial⟩,
    ⟨.nil, ProcStep.choiceR (ProcStep.act VendAct.tea .nil), trivial⟩⟩⟩

/-- `vendingSplit` falsifies `⟨a⟩(⟨b⟩ ⊤ ∧ ⟨c⟩ ⊤)`. -/
theorem vending_distinguisher_not_sat :
    ¬ hmlSat (procLTS VendAct) vendingSplit vendingDistinguisher := by
  rintro ⟨P', hstep, ⟨_, hcoffee, _⟩, ⟨_, htea, _⟩⟩
  cases hstep with
  | choiceL hc =>
      cases hc
      cases htea
  | choiceR ht =>
      cases ht
      cases hcoffee

/-- **Flagship Theorem 3 (Milner's Vending-Machine Trace vs. Bisimulation Separation):**
`a.(b.0 + c.0)` and `a.b.0 + a.c.0` are trace-equivalent, separated by the explicit HML
formula `⟨a⟩(⟨b⟩ ⊤ ∧ ⟨c⟩ ⊤)`, and therefore NOT strongly bisimilar (and NOT provably equal
under `A1`–`A4`). -/
theorem hm85_vending_machine_separation :
    TraceEquiv (procLTS VendAct) vendingChoice vendingSplit ∧
    hmlSat (procLTS VendAct) vendingChoice vendingDistinguisher ∧
    ¬ hmlSat (procLTS VendAct) vendingSplit vendingDistinguisher ∧
    ¬ Bisim (procLTS VendAct) vendingChoice vendingSplit := by
  refine ⟨vending_traceEquiv, vending_distinguisher_sat, vending_distinguisher_not_sat, ?_⟩
  intro hbis
  exact vending_distinguisher_not_sat
    ((bisim_imp_hmlEquiv hbis vendingDistinguisher).mp vending_distinguisher_sat)

/-- **Strict Failure of Left-Distributivity (`hm85_left_distributivity_fails`):**
Prefix does NOT distribute over choice (`a.(P + Q) ≠ a.P + a.Q`) in either strong bisimilarity
or the Hennessy–Milner equational system `HMEq`. -/
theorem hm85_left_distributivity_fails :
    ¬ HMEq vendingChoice vendingSplit ∧
    ¬ (∀ (a : VendAct) (P Q : Proc VendAct),
        HMEq (.act a (.choice P Q)) (.choice (.act a P) (.act a Q))) ∧
    ¬ (∀ (a : VendAct) (P Q : Proc VendAct),
        Bisim (procLTS VendAct) (.act a (.choice P Q)) (.choice (.act a P) (.act a Q))) := by
  have hnot_bis : ¬ Bisim (procLTS VendAct) vendingChoice vendingSplit :=
    hm85_vending_machine_separation.2.2.2
  have hnot_eq : ¬ HMEq vendingChoice vendingSplit := fun h => hnot_bis (hm85_algebra_sound h)
  refine ⟨hnot_eq, ?_, ?_⟩
  · intro hall
    exact hnot_eq (hall .coin (.act .coffee .nil) (.act .tea .nil))
  · intro hall
    exact hnot_bis (hall .coin (.act .coffee .nil) (.act .tea .nil))

/-! ## Section 4: Kernel-Verified Finite-State and Algebraic Witnesses -/

/-- Concrete 8-state, 3-action finite LTS encoding Milner's vending machines together with a
commuted bisimilar copy `a.(c.0 + b.0)`:
- `0`: `a.(b.0 + c.0)` (`0 --0--> 1`),
- `1`: `b.0 + c.0` (`1 --1--> 7`, `1 --2--> 7`),
- `2`: `a.b.0 + a.c.0` (`2 --0--> 3`, `2 --0--> 4`),
- `3`: `b.0` (`3 --1--> 7`),
- `4`: `c.0` (`4 --2--> 7`),
- `5`: `a.(c.0 + b.0)` (`5 --0--> 6`),
- `6`: `c.0 + b.0` (`6 --2--> 7`, `6 --1--> 7`),
- `7`: `0` (deadlock). -/
def vendingFinLTS : FinLTS 8 3 where
  step s a t :=
    match s.val, a.val, t.val with
    | 0, 0, 1 => true
    | 1, 1, 7 => true
    | 1, 2, 7 => true
    | 2, 0, 3 => true
    | 2, 0, 4 => true
    | 3, 1, 7 => true
    | 4, 2, 7 => true
    | 5, 0, 6 => true
    | 6, 1, 7 => true
    | 6, 2, 7 => true
    | _, _, _ => false

/-- Distinguishing `HML (Fin 3)` formula `⟨0⟩(⟨1⟩ ⊤ ∧ ⟨2⟩ ⊤)` for `vendingFinLTS`. -/
def vendingFinDistinguisher : HML (Fin 3) :=
  .dia 0 (.and (.dia 1 .tt) (.dia 2 .tt))

/-- Kernel-verified partition-refinement witness: `decideBisim vendingFinLTS 0 2 = false`,
certifying `¬ Bisim vendingFinLTS.toLTS 0 2`. -/
theorem vendingFinLTS_not_bisim_witness :
    decideBisim vendingFinLTS 0 2 = false ∧ ¬ Bisim vendingFinLTS.toLTS 0 2 := by
  have hdec : decideBisim vendingFinLTS 0 2 = false := by decide
  refine ⟨hdec, ?_⟩
  intro hbis
  have htrue := (decideBisim_eq_true_iff_bisim vendingFinLTS 0 2).mpr hbis
  rw [hdec] at htrue
  cases htrue

/-- Kernel-verified positive partition-refinement witness: `decideBisim vendingFinLTS 0 5 = true`,
certifying `Bisim vendingFinLTS.toLTS 0 5` (`a.(b.0 + c.0) ~ a.(c.0 + b.0)`). -/
theorem vendingFinLTS_bisim_witness :
    decideBisim vendingFinLTS 0 5 = true ∧ Bisim vendingFinLTS.toLTS 0 5 := by
  have hdec : decideBisim vendingFinLTS 0 5 = true := by decide
  exact ⟨hdec, (decideBisim_eq_true_iff_bisim vendingFinLTS 0 5).mp hdec⟩

/-- Kernel-verified HML evaluation witness on `vendingFinLTS`: `⟨0⟩(⟨1⟩ ⊤ ∧ ⟨2⟩ ⊤)` evaluates
to `true` at state `0` and `false` at state `2`. -/
theorem vendingFinLTS_hmlEval_witness :
    hmlEval vendingFinLTS 0 vendingFinDistinguisher = true ∧
    hmlEval vendingFinLTS 2 vendingFinDistinguisher = false ∧
    hmlSat vendingFinLTS.toLTS 0 vendingFinDistinguisher ∧
    ¬ hmlSat vendingFinLTS.toLTS 2 vendingFinDistinguisher := by
  have ht : hmlEval vendingFinLTS 0 vendingFinDistinguisher = true := by decide
  have hf : hmlEval vendingFinLTS 2 vendingFinDistinguisher = false := by decide
  refine ⟨ht, hf, (hmlEval_eq_true_iff vendingFinLTS 0 vendingFinDistinguisher).mp ht, ?_⟩
  intro hsat
  have h2 := (hmlEval_eq_true_iff vendingFinLTS 2 vendingFinDistinguisher).mpr hsat
  rw [hf] at h2
  cases h2

/-- Kernel-verified computable distinguishing formula synthesis witness: `finDistinguishFormula`
at depth 2 synthesizes a genuine separating formula between states `0` and `2`. -/
theorem vendingFinLTS_auto_distinguisher_witness :
    ∃ φ : HML (Fin 3),
      finDistinguishFormula vendingFinLTS 2 0 2 = some φ ∧
      hmlDepth φ ≤ 2 ∧
      hmlSat vendingFinLTS.toLTS 0 φ ∧
      ¬ hmlSat vendingFinLTS.toLTS 2 φ := by
  have hsome : (finDistinguishFormula vendingFinLTS 2 0 2).isSome = true := by decide
  cases h : finDistinguishFormula vendingFinLTS 2 0 2 with
  | none => simp [h] at hsome
  | some φ =>
      exact ⟨φ, rfl, finDistinguishFormula_sound vendingFinLTS 2 0 2 φ h⟩

/-- Explicit `HMEq` normal-form derivation witness showing that `A1`–`A4` collapses
`(a.(b.0 + c.0) + (a.(c.0 + b.0) + 0))` to `vendingChoice`. -/
theorem vending_hmEq_derivation_witness :
    HMEq
      (.choice vendingChoice
        (.choice (.act .coin (.choice (.act .tea .nil) (.act .coffee .nil))) .nil))
      vendingChoice := by
  have hcomm : HMEq (.act .coin (.choice (.act .tea .nil) (.act .coffee .nil))) vendingChoice :=
    HMEq.congPrefix VendAct.coin
      (HMEq.a1_comm (.act VendAct.tea .nil) (.act VendAct.coffee .nil))
  have hnil : HMEq (.choice (.act .coin (.choice (.act .tea .nil) (.act .coffee .nil))) .nil)
      vendingChoice :=
    HMEq.trans (HMEq.a4_nil _) hcomm
  exact HMEq.trans (HMEq.congChoice (HMEq.refl vendingChoice) hnil) (HMEq.a3_idem vendingChoice)

end PNP.HM85AlgebraicLawsAndDistinguishabilityTheorem
