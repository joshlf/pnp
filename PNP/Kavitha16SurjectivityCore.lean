/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.Kavitha16PopularMatchingBaseCore
import PNP.Kavitha16PopularMatchingAndDualCore
import PNP.Kavitha16BellmanFordWitnessCore
import PNP.Kavitha16CloneGraphAndSoundnessCore
import PNP.Kavitha16StarSoundnessCore

/-!
# Popular Half-Integral Matchings: Surjectivity `f : SM(G*) → FullPopHalfInt(G)` (`Theorem 5`)

This module proves surjectivity of the projection `f(S) = starProj S` onto full popular
half-integral matchings (`Kavitha 2016`, ICALP 2016, Section 4, Lemma 6, Lemmas 7–8, and
Theorem 5) in pure Lean 4 without Mathlib:

1. **Level Assignments, Pairing Rules, & `Lemma 6` (`Section 1`):** Closed-form level
   assignments `levelPrimeA`/`levelPrimeB` (`H'`), `levelDoubleA`/`levelDoubleB` (`H''`),
   better/worse partner pairing (`pickA'`, `pickB'`, `pickA''`, `pickB''`), level
   compatibility (**Lemma 6**), and exact bijection symmetries.
2. **Lifted Matching `surjLift` (`Section 2`):** Constructive lift
   `surjLift p : Matching (starGraph G)`, perfection `surjLift_perfect`, and projection
   identity `surjLift_proj : starProj (surjLift_perfect p) = p.toFrac`; `Lemmas 7–8` and
   **Theorem 5** continue in `PNP.Kavitha16SurjectivityStabilityCore`. -/

set_option autoImplicit false

namespace PNP.Kavitha16

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

/-! ## Section 1: Level Assignments, Pairing Rules 1 & 2, & `Lemma 6` -/

/-- Level in `H'` for man `a`: `false` = level `0` (`α*_a = 1`), `true` = level `1`
(`α*_a ∈ {-1, 0}`). -/
def levelPrimeA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) : Bool :=
  decide (bfDualA p a ≠ 1)

/-- Level in `H'` for woman `b`: `false` = level `0` (`α*_b = -1`), `true` = level `1`
(`α*_b ∈ {0, 1}`). -/
def levelPrimeB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) : Bool :=
  decide (bfDualB p b ≠ -1)

/-- Level in `H''` for man `a`: `false` = level `0` (`α*_a ∈ {0, 1}`), `true` = level `1`
(`α*_a = -1`). -/
def levelDoubleA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) : Bool :=
  decide (bfDualA p a = -1)

/-- Level in `H''` for woman `b`: `false` = level `0` (`α*_b ∈ {-1, 0}`), `true` = level `1`
(`α*_b = 1`). -/
def levelDoubleB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) : Bool :=
  decide (bfDualB p b = 1)

/-- Better partner of man `a` in `p` (`none` if `a` is unmatched in `p`). -/
def betterA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) : Option β :=
  match p.M₁.partnerA a, p.M₂.partnerA a with
  | some b₁, some b₂ => if G.voteA a (some b₁) (some b₂) = 1 then some b₁ else some b₂
  | _, _ => none

/-- Worse partner of man `a` in `p` (`none` if `a` is unmatched in `p`). -/
def worseA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) : Option β :=
  match p.M₁.partnerA a, p.M₂.partnerA a with
  | some b₁, some b₂ => if G.voteA a (some b₁) (some b₂) = 1 then some b₂ else some b₁
  | _, _ => none

/-- Better partner of woman `b` in `p` (`none` if `b` is unmatched in `p`). -/
def betterB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) : Option α :=
  match p.M₁.partnerB b, p.M₂.partnerB b with
  | some a₁, some a₂ => if G.voteB b (some a₁) (some a₂) = 1 then some a₁ else some a₂
  | _, _ => none

/-- Worse partner of woman `b` in `p` (`none` if `b` is unmatched in `p`). -/
def worseB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) : Option α :=
  match p.M₁.partnerB b, p.M₂.partnerB b with
  | some a₁, some a₂ => if G.voteB b (some a₁) (some a₂) = 1 then some a₂ else some a₁
  | _, _ => none

/-- Partner of man `a` in `H'` under Pairing Rules 1 & 2 (`betterA` if `α*_a = 0`, else `worseA`). -/
def pickA' {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) : Option β :=
  if bfDualA p a = 0 then betterA p a else worseA p a

/-- Partner of man `a` in `H''` under Pairing Rules 1 & 2 (`worseA` if `α*_a = 0`, else `betterA`). -/
def pickA'' {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) : Option β :=
  if bfDualA p a = 0 then worseA p a else betterA p a

/-- Partner of woman `b` in `H'` under Pairing Rules 1 & 2 (`worseB` if `α*_b = 0`, else `betterB`). -/
def pickB' {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) : Option α :=
  if bfDualB p b = 0 then worseB p b else betterB p b

/-- Partner of woman `b` in `H''` under Pairing Rules 1 & 2 (`betterB` if `α*_b = 0`, else `worseB`). -/
def pickB'' {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) : Option α :=
  if bfDualB p b = 0 then betterB p b else worseB p b

/-- Twice the vote sum `(voteA b M1(a) + voteA b M2(a))` of man `a` comparing `b` to `p`. -/
def sAVal {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) (b : β) : Int :=
  G.voteA a (some b) (p.M₁.partnerA a) + G.voteA a (some b) (p.M₂.partnerA a)

/-- Twice the vote sum `(voteB a M1(b) + voteB a M2(b))` of woman `b` comparing `a` to `p`. -/
def sBVal {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) (b : β) : Int :=
  G.voteB b (some a) (p.M₁.partnerB b) + G.voteB b (some a) (p.M₂.partnerB b)

private theorem sA_add_sB_eq_two_val {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β}
    (hadj : G.hasEdge a b = true) :
    sAVal p a b + sBVal p a b = 2 * intValueP G p.M₁ p.M₂ a b :=
  (two_mul_intValueP p.fullA p.fullB hadj).symm

/-- Dual-feasibility upper bound `sAVal p a b + sBVal p a b ≤ 2 * (α_a + β_b)` on every edge. -/
theorem sA_add_sB_le_two_alpha {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β}
    (hadj : G.hasEdge a b = true) :
    sAVal p a b + sBVal p a b ≤ 2 * (bfDualA p a + bfDualB p b) := by
  rw [sA_add_sB_eq_two_val p hadj]
  have hle := (bfDual_props p).2.2.1 a b hadj
  omega

private theorem sA_add_sB_eq_two_alpha {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β}
    (hor : p.M₁.partnerA a = some b ∨ p.M₂.partnerA a = some b) :
    sAVal p a b + sBVal p a b = 2 * (bfDualA p a + bfDualB p b) := by
  have hadj : G.hasEdge a b = true := by
    rcases hor with h1 | h2
    · exact p.M₁.adj a b h1
    · exact p.M₂.adj a b h2
  rw [sA_add_sB_eq_two_val p hadj, (claim4_tight_on_support p).1 a b hor]

/-- Bounds `-2 ≤ sAVal p a b ≤ 2`. -/
theorem sAVal_bounds {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) (b : β) :
    -2 ≤ sAVal p a b ∧ sAVal p a b ≤ 2 := by
  have h1 := G.voteA_bounds a (some b) (p.M₁.partnerA a)
  have h2 := G.voteA_bounds a (some b) (p.M₂.partnerA a)
  unfold sAVal; omega

/-- Bounds `-2 ≤ sBVal p a b ≤ 2`. -/
theorem sBVal_bounds {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) (b : β) :
    -2 ≤ sBVal p a b ∧ sBVal p a b ≤ 2 := by
  have h1 := G.voteB_bounds b (some a) (p.M₁.partnerB b)
  have h2 := G.voteB_bounds b (some a) (p.M₂.partnerB b)
  unfold sBVal; omega

/-- When man `a` is unmatched in `p`, `sAVal p a b = 2`. -/
theorem sAVal_unmatched {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} (b : β)
    (hn : p.M₁.partnerA a = none) : sAVal p a b = 2 := by
  have h2s : (p.M₂.partnerA a).isSome = false := by rw [← p.fullA a, hn]; rfl
  cases hm2 : p.M₂.partnerA a with
  | none => simp [sAVal, hn, hm2, MarriageInstance.voteA]
  | some _ => rw [hm2] at h2s; cases h2s

/-- When woman `b` is unmatched in `p`, `sBVal p a b = 2`. -/
theorem sBVal_unmatched {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) {b : β}
    (hn : p.M₁.partnerB b = none) : sBVal p a b = 2 := by
  have h2s : (p.M₂.partnerB b).isSome = false := by rw [← p.fullB b, hn]; rfl
  cases hm2 : p.M₂.partnerB b with
  | none => simp [sBVal, hn, hm2, MarriageInstance.voteB]
  | some _ => rw [hm2] at h2s; cases h2s

/-- Better/worse case analysis and strict-preference bounds on man `a`'s partners. -/
theorem better_worse_A_cases {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b₁ b₂ : β}
    (h1 : p.M₁.partnerA a = some b₁) (h2 : p.M₂.partnerA a = some b₂) :
    (b₁ = b₂ ∧ betterA p a = some b₁ ∧ worseA p a = some b₁ ∧ sAVal p a b₁ = 0) ∨
    (b₁ ≠ b₂ ∧ ∃ bt ws, bt ≠ ws ∧
      betterA p a = some bt ∧ worseA p a = some ws ∧
      ((bt = b₁ ∧ ws = b₂) ∨ (bt = b₂ ∧ ws = b₁)) ∧
      G.voteA a (some bt) (some ws) = 1 ∧
      sAVal p a bt = 1 ∧ sAVal p a ws = -1 ∧
      (∀ b, G.voteA a (some b) (some bt) = 1 → sAVal p a b = 2) ∧
      (∀ b, G.voteA a (some b) (some ws) = 1 → 0 ≤ sAVal p a b)) := by
  by_cases heq : b₁ = b₂
  · subst heq
    left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [betterA, worseA, sAVal, h1, h2]
  · right
    have hmem1 := (G.hasEdge_iff a b₁).mp (p.M₁.adj a b₁ h1)
    have hmem2 := (G.hasEdge_iff a b₂).mp (p.M₂.adj a b₂ h2)
    rcases G.voteA_ne_zero_of_ne a hmem1 hmem2 heq with hv | hv
    · have hlt := (G.voteA_some_eq_one_iff a b₁ b₂).mp hv
      have hrev : G.voteA a (some b₂) (some b₁) = -1 := by
        rw [G.voteA_antisymm, hv]
      refine ⟨heq, b₁, b₂, heq, ?_, ?_, Or.inl ⟨rfl, rfl⟩, hv, ?_, ?_, ?_, ?_⟩
      · simp [betterA, h1, h2, hv]
      · simp [worseA, h1, h2, hv]
      · simp [sAVal, h1, h2, hv]
      · simp [sAVal, h1, h2, hrev]
      · intro b hvb
        have hltb := (G.voteA_some_eq_one_iff a b b₁).mp hvb
        have hv1 := (G.voteA_some_eq_one_iff a b b₁).mpr hltb
        have hv2 := (G.voteA_some_eq_one_iff a b b₂).mpr (Nat.lt_trans hltb hlt)
        simp [sAVal, h1, h2, hv1, hv2]
      · intro b hvb
        have hltb := (G.voteA_some_eq_one_iff a b b₂).mp hvb
        have hv2 := (G.voteA_some_eq_one_iff a b b₂).mpr hltb
        have hb1 := G.voteA_bounds a (some b) (some b₁)
        simp only [sAVal, h1, h2, hv2]; omega
    · have hanti : G.voteA a (some b₂) (some b₁) = 1 := by
        rw [G.voteA_antisymm, hv]; rfl
      have hlt := (G.voteA_some_eq_one_iff a b₂ b₁).mp hanti
      refine ⟨heq, b₂, b₁, Ne.symm heq, ?_, ?_, Or.inr ⟨rfl, rfl⟩, hanti, ?_, ?_, ?_, ?_⟩
      · simp [betterA, h1, h2, hv]
      · simp [worseA, h1, h2, hv]
      · simp [sAVal, h1, h2, hanti]
      · simp [sAVal, h1, h2, hv]
      · intro b hvb
        have hltb := (G.voteA_some_eq_one_iff a b b₂).mp hvb
        have hv2 := (G.voteA_some_eq_one_iff a b b₂).mpr hltb
        have hv1 := (G.voteA_some_eq_one_iff a b b₁).mpr (Nat.lt_trans hltb hlt)
        simp [sAVal, h1, h2, hv1, hv2]
      · intro b hvb
        have hltb := (G.voteA_some_eq_one_iff a b b₁).mp hvb
        have hv1 := (G.voteA_some_eq_one_iff a b b₁).mpr hltb
        have hb2 := G.voteA_bounds a (some b) (some b₂)
        simp only [sAVal, h1, h2, hv1]; omega

/-- Better/worse case analysis and strict-preference bounds on woman `b`'s partners. -/
theorem better_worse_B_cases {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {b : β} {a₁ a₂ : α}
    (h1 : p.M₁.partnerB b = some a₁) (h2 : p.M₂.partnerB b = some a₂) :
    (a₁ = a₂ ∧ betterB p b = some a₁ ∧ worseB p b = some a₁ ∧ sBVal p a₁ b = 0) ∨
    (a₁ ≠ a₂ ∧ ∃ bt ws, bt ≠ ws ∧
      betterB p b = some bt ∧ worseB p b = some ws ∧
      ((bt = a₁ ∧ ws = a₂) ∨ (bt = a₂ ∧ ws = a₁)) ∧
      G.voteB b (some bt) (some ws) = 1 ∧
      sBVal p bt b = 1 ∧ sBVal p ws b = -1 ∧
      (∀ a, G.voteB b (some a) (some bt) = 1 → sBVal p a b = 2) ∧
      (∀ a, G.voteB b (some a) (some ws) = 1 → 0 ≤ sBVal p a b)) := by
  by_cases heq : a₁ = a₂
  · subst heq
    left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [betterB, worseB, sBVal, h1, h2]
  · right
    have hmem1 := (G.hasEdge_iff_B a₁ b).mp (p.M₁.adjB h1)
    have hmem2 := (G.hasEdge_iff_B a₂ b).mp (p.M₂.adjB h2)
    rcases G.voteB_ne_zero_of_ne b hmem1 hmem2 heq with hv | hv
    · have hlt := (G.voteB_some_eq_one_iff b a₁ a₂).mp hv
      have hrev : G.voteB b (some a₂) (some a₁) = -1 := by
        rw [G.voteB_antisymm, hv]
      refine ⟨heq, a₁, a₂, heq, ?_, ?_, Or.inl ⟨rfl, rfl⟩, hv, ?_, ?_, ?_, ?_⟩
      · simp [betterB, h1, h2, hv]
      · simp [worseB, h1, h2, hv]
      · simp [sBVal, h1, h2, hv]
      · simp [sBVal, h1, h2, hrev]
      · intro a hva
        have hlta := (G.voteB_some_eq_one_iff b a a₁).mp hva
        have hv1 := (G.voteB_some_eq_one_iff b a a₁).mpr hlta
        have hv2 := (G.voteB_some_eq_one_iff b a a₂).mpr (Nat.lt_trans hlta hlt)
        simp [sBVal, h1, h2, hv1, hv2]
      · intro a hva
        have hlta := (G.voteB_some_eq_one_iff b a a₂).mp hva
        have hv2 := (G.voteB_some_eq_one_iff b a a₂).mpr hlta
        have ha1 := G.voteB_bounds b (some a) (some a₁)
        simp only [sBVal, h1, h2, hv2]; omega
    · have hanti : G.voteB b (some a₂) (some a₁) = 1 := by
        rw [G.voteB_antisymm, hv]; rfl
      have hlt := (G.voteB_some_eq_one_iff b a₂ a₁).mp hanti
      refine ⟨heq, a₂, a₁, Ne.symm heq, ?_, ?_, Or.inr ⟨rfl, rfl⟩, hanti, ?_, ?_, ?_, ?_⟩
      · simp [betterB, h1, h2, hv]
      · simp [worseB, h1, h2, hv]
      · simp [sBVal, h1, h2, hanti]
      · simp [sBVal, h1, h2, hv]
      · intro a hva
        have hlta := (G.voteB_some_eq_one_iff b a a₂).mp hva
        have hv2 := (G.voteB_some_eq_one_iff b a a₂).mpr hlta
        have hv1 := (G.voteB_some_eq_one_iff b a a₁).mpr (Nat.lt_trans hlta hlt)
        simp [sBVal, h1, h2, hv1, hv2]
      · intro a hva
        have hlta := (G.voteB_some_eq_one_iff b a a₁).mp hva
        have hv1 := (G.voteB_some_eq_one_iff b a a₁).mpr hlta
        have ha2 := G.voteB_bounds b (some a) (some a₂)
        simp only [sBVal, h1, h2, hv1]; omega

private theorem betterA_eq_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) :
    betterA p a = none ↔ p.M₁.partnerA a = none := by
  unfold betterA
  cases h1 : p.M₁.partnerA a with
  | none => simp
  | some b₁ =>
      have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1]; rfl
      cases h2 : p.M₂.partnerA a with
      | none => rw [h2] at h2s; cases h2s
      | some b₂ =>
          by_cases hv : G.voteA a (some b₁) (some b₂) = 1 <;> simp [hv]

private theorem worseA_eq_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) :
    worseA p a = none ↔ p.M₁.partnerA a = none := by
  unfold worseA
  cases h1 : p.M₁.partnerA a with
  | none => simp
  | some b₁ =>
      have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1]; rfl
      cases h2 : p.M₂.partnerA a with
      | none => rw [h2] at h2s; cases h2s
      | some b₂ =>
          by_cases hv : G.voteA a (some b₁) (some b₂) = 1 <;> simp [hv]

private theorem betterB_eq_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) :
    betterB p b = none ↔ p.M₁.partnerB b = none := by
  unfold betterB
  cases h1 : p.M₁.partnerB b with
  | none => simp
  | some a₁ =>
      have h2s : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, h1]; rfl
      cases h2 : p.M₂.partnerB b with
      | none => rw [h2] at h2s; cases h2s
      | some a₂ =>
          by_cases hv : G.voteB b (some a₁) (some a₂) = 1 <;> simp [hv]

private theorem worseB_eq_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) :
    worseB p b = none ↔ p.M₁.partnerB b = none := by
  unfold worseB
  cases h1 : p.M₁.partnerB b with
  | none => simp
  | some a₁ =>
      have h2s : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, h1]; rfl
      cases h2 : p.M₂.partnerB b with
      | none => rw [h2] at h2s; cases h2s
      | some a₂ =>
          by_cases hv : G.voteB b (some a₁) (some a₂) = 1 <;> simp [hv]

/-- `pickA' p a = none` iff `a` is unmatched in `p`. -/
theorem pickA'_eq_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) :
    pickA' p a = none ↔ p.M₁.partnerA a = none := by
  unfold pickA'
  by_cases h0 : bfDualA p a = 0
  · simp [h0, betterA_eq_none_iff]
  · simp [h0, worseA_eq_none_iff]

/-- `pickA'' p a = none` iff `a` is unmatched in `p`. -/
theorem pickA''_eq_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) :
    pickA'' p a = none ↔ p.M₁.partnerA a = none := by
  unfold pickA''
  by_cases h0 : bfDualA p a = 0
  · simp [h0, worseA_eq_none_iff]
  · simp [h0, betterA_eq_none_iff]

/-- `pickB' p b = none` iff `b` is unmatched in `p`. -/
theorem pickB'_eq_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) :
    pickB' p b = none ↔ p.M₁.partnerB b = none := by
  unfold pickB'
  by_cases h0 : bfDualB p b = 0
  · simp [h0, worseB_eq_none_iff]
  · simp [h0, betterB_eq_none_iff]

/-- `pickB'' p b = none` iff `b` is unmatched in `p`. -/
theorem pickB''_eq_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) :
    pickB'' p b = none ↔ p.M₁.partnerB b = none := by
  unfold pickB''
  by_cases h0 : bfDualB p b = 0
  · simp [h0, betterB_eq_none_iff]
  · simp [h0, worseB_eq_none_iff]

private theorem pickA'_mem_pair {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β}
    (h : pickA' p a = some b) :
    p.M₁.partnerA a = some b ∨ p.M₂.partnerA a = some b := by
  cases h1 : p.M₁.partnerA a with
  | none => have hn := (pickA'_eq_none_iff p a).mpr h1; rw [hn] at h; cases h
  | some b₁ =>
      have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1]; rfl
      cases h2 : p.M₂.partnerA a with
      | none => rw [h2] at h2s; cases h2s
      | some b₂ =>
          rcases better_worse_A_cases p h1 h2 with ⟨rfl, hbt, hws, _⟩ |
            ⟨_, bt, ws, _, hbt, hws, hpair, _⟩
          · unfold pickA' at h
            by_cases h0 : bfDualA p a = 0
            · simp only [h0, ↓reduceIte, hbt] at h; injection h with hb; exact Or.inl (by subst hb; rfl)
            · simp only [h0, ↓reduceIte, hws] at h; injection h with hb; exact Or.inl (by subst hb; rfl)
          · unfold pickA' at h
            by_cases h0 : bfDualA p a = 0
            · simp only [h0, ↓reduceIte, hbt] at h; injection h with hbb; subst hbb
              rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            · simp only [h0, ↓reduceIte, hws] at h; injection h with hbb; subst hbb
              rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inr rfl
              · exact Or.inl rfl

private theorem pickA''_mem_pair {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β}
    (h : pickA'' p a = some b) :
    p.M₁.partnerA a = some b ∨ p.M₂.partnerA a = some b := by
  cases h1 : p.M₁.partnerA a with
  | none => have hn := (pickA''_eq_none_iff p a).mpr h1; rw [hn] at h; cases h
  | some b₁ =>
      have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1]; rfl
      cases h2 : p.M₂.partnerA a with
      | none => rw [h2] at h2s; cases h2s
      | some b₂ =>
          rcases better_worse_A_cases p h1 h2 with ⟨rfl, hbt, hws, _⟩ |
            ⟨_, bt, ws, _, hbt, hws, hpair, _⟩
          · unfold pickA'' at h
            by_cases h0 : bfDualA p a = 0
            · simp only [h0, ↓reduceIte, hws] at h; injection h with hbb
              exact Or.inl (by subst hbb; rfl)
            · simp only [h0, ↓reduceIte, hbt] at h; injection h with hbb
              exact Or.inl (by subst hbb; rfl)
          · unfold pickA'' at h
            by_cases h0 : bfDualA p a = 0
            · simp only [h0, ↓reduceIte, hws] at h; injection h with hbb; subst hbb
              rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inr rfl
              · exact Or.inl rfl
            · simp only [h0, ↓reduceIte, hbt] at h; injection h with hbb; subst hbb
              rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl rfl
              · exact Or.inr rfl

private theorem pickA'_forward_and_level {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β}
    (h : pickA' p a = some b) :
    pickB' p b = some a ∧ levelPrimeA p a = levelPrimeB p b := by
  have hor := pickA'_mem_pair p h
  have hsum := sA_add_sB_eq_two_alpha p hor
  cases h1A : p.M₁.partnerA a with
  | none => have hn := (pickA'_eq_none_iff p a).mpr h1A; rw [hn] at h; cases h
  | some b₁ =>
      have h2sA : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1A]; rfl
      cases h2A : p.M₂.partnerA a with
      | none => rw [h2A] at h2sA; cases h2sA
      | some b₂ =>
          have h1B_ex : p.M₁.partnerB b = some a ∨ p.M₂.partnerB b = some a := by
            rcases hor with hm | hm
            · exact Or.inl ((p.M₁.symm a b).mp hm)
            · exact Or.inr ((p.M₂.symm a b).mp hm)
          have hb_some : (p.M₁.partnerB b).isSome = true := by
            rcases h1B_ex with hm | hm
            · simp [hm]
            · rw [p.fullB b, hm]; rfl
          cases h1B : p.M₁.partnerB b with
          | none => rw [h1B] at hb_some; cases hb_some
          | some a₁ =>
              have h2sB : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, h1B]; rfl
              cases h2B : p.M₂.partnerB b with
              | none => rw [h2B] at h2sB; cases h2sB
              | some a₂ =>
                  have hter := lemma3_witness_ternary p
                  have hta := hter.1 a
                  have htb := hter.2 b
                  rcases better_worse_A_cases p h1A h2A with ⟨rfl, hbtA, hwsA, hsA0⟩ |
                    ⟨hneA, btA, wsA, _, hbtA, hwsA, _, _, hsAbt, hsAws, _⟩
                  · have hbb : b = b₁ := by
                      unfold pickA' at h
                      by_cases hA0 : bfDualA p a = 0
                      · simp only [hA0, ↓reduceIte, hbtA] at h; injection h with hb; exact hb.symm
                      · simp only [hA0, ↓reduceIte, hwsA] at h; injection h with hb; exact hb.symm
                    subst hbb
                    have ha1 : a₁ = a := by
                      have := (p.M₁.symm a b).mp h1A; rw [this] at h1B; injection h1B with e; exact e.symm
                    have ha2 : a₂ = a := by
                      have := (p.M₂.symm a b).mp h2A; rw [this] at h2B; injection h2B with e; exact e.symm
                    subst a₁; subst a₂
                    have hsB0 : sBVal p a b = 0 := by simp [sBVal, h1B, h2B]
                    rw [hsA0, hsB0] at hsum
                    rcases better_worse_B_cases p h1B h2B with ⟨_, hbtB, hwsB, _⟩ | ⟨hneB, _⟩
                    · refine ⟨?_, ?_⟩
                      · unfold pickB'; by_cases hB0 : bfDualB p b = 0 <;> simp [hB0, hbtB, hwsB]
                      · unfold levelPrimeA levelPrimeB
                        rcases hta with hta | hta | hta <;> rcases htb with htb | htb | htb <;>
                          simp [hta, htb] at hsum ⊢
                    · exact absurd rfl hneB
                  · have hneB : a₁ ≠ a₂ := fun heq => by
                      have ha_eq : a₁ = a := by
                        rcases h1B_ex with hm | hm
                        · exact Option.some.inj (h1B.symm.trans hm)
                        · exact heq.trans (Option.some.inj (h2B.symm.trans hm))
                      subst a₁; subst a₂
                      have ha1 := (p.M₁.symm a b).mpr h1B
                      have ha2 := (p.M₂.symm a b).mpr h2B
                      rw [h1A] at ha1; rw [h2A] at ha2
                      exact hneA ((Option.some.inj ha1).trans (Option.some.inj ha2).symm)
                    rcases better_worse_B_cases p h1B h2B with ⟨heqB, _⟩ |
                      ⟨_, btB, wsB, _, hbtB, hwsB, hpairB, _, hsBbt, hsBws, _⟩
                    · exact absurd heqB hneB
                    · have ha_bw : a = btB ∨ a = wsB := by
                        rcases h1B_ex with hm | hm
                        · rw [h1B] at hm; injection hm with e1
                          rcases hpairB with ⟨rfl, _⟩ | ⟨_, rfl⟩
                          · exact Or.inl e1.symm
                          · exact Or.inr e1.symm
                        · rw [h2B] at hm; injection hm with e2
                          rcases hpairB with ⟨_, rfl⟩ | ⟨rfl, _⟩
                          · exact Or.inr e2.symm
                          · exact Or.inl e2.symm
                      unfold pickA' at h
                      by_cases hA0 : bfDualA p a = 0
                      · simp only [hA0, ↓reduceIte, hbtA] at h; injection h with hbb; subst hbb
                        rw [hsAbt] at hsum
                        rcases htb with htb | htb | htb <;> rcases ha_bw with rfl | rfl <;>
                          simp [pickB', levelPrimeA, levelPrimeB, hA0, htb, hbtB, hwsB] <;>
                          first | exact absurd hsum (by rw [hA0, htb, hsBbt]; decide)
                                | exact absurd hsum (by rw [hA0, htb, hsBws]; decide)
                                | exact ⟨by simp [pickB', hA0, htb, hbtB, hwsB],
                                    by simp [levelPrimeA, levelPrimeB, hA0, htb]⟩
                      · simp only [hA0, ↓reduceIte, hwsA] at h; injection h with hbb; subst hbb
                        rw [hsAws] at hsum
                        rcases hta with hta | hta | hta <;> rcases htb with htb | htb | htb <;>
                          rcases ha_bw with rfl | rfl <;>
                          first
                          | exact absurd hta hA0
                          | exact absurd hsum (by rw [hta, htb, hsBbt]; decide)
                          | exact absurd hsum (by rw [hta, htb, hsBws]; decide)
                          | exact ⟨by simp [pickB', htb, hbtB, hwsB], by simp [levelPrimeA, levelPrimeB, hta, htb]⟩

private theorem pickA''_forward_and_level {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β}
    (h : pickA'' p a = some b) :
    pickB'' p b = some a ∧ levelDoubleA p a = levelDoubleB p b := by
  have hor := pickA''_mem_pair p h
  have hsum := sA_add_sB_eq_two_alpha p hor
  cases h1A : p.M₁.partnerA a with
  | none => have hn := (pickA''_eq_none_iff p a).mpr h1A; rw [hn] at h; cases h
  | some b₁ =>
      have h2sA : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1A]; rfl
      cases h2A : p.M₂.partnerA a with
      | none => rw [h2A] at h2sA; cases h2sA
      | some b₂ =>
          have h1B_ex : p.M₁.partnerB b = some a ∨ p.M₂.partnerB b = some a := by
            rcases hor with hm | hm
            · exact Or.inl ((p.M₁.symm a b).mp hm)
            · exact Or.inr ((p.M₂.symm a b).mp hm)
          have hb_some : (p.M₁.partnerB b).isSome = true := by
            rcases h1B_ex with hm | hm
            · simp [hm]
            · rw [p.fullB b, hm]; rfl
          cases h1B : p.M₁.partnerB b with
          | none => rw [h1B] at hb_some; cases hb_some
          | some a₁ =>
              have h2sB : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, h1B]; rfl
              cases h2B : p.M₂.partnerB b with
              | none => rw [h2B] at h2sB; cases h2sB
              | some a₂ =>
                  have hter := lemma3_witness_ternary p
                  have hta := hter.1 a
                  have htb := hter.2 b
                  rcases better_worse_A_cases p h1A h2A with ⟨rfl, hbtA, hwsA, hsA0⟩ |
                    ⟨hneA, btA, wsA, _, hbtA, hwsA, _, _, hsAbt, hsAws, _⟩
                  · have hbb : b = b₁ := by
                      unfold pickA'' at h
                      by_cases hA0 : bfDualA p a = 0
                      · simp only [hA0, ↓reduceIte, hwsA] at h; injection h with hb; exact hb.symm
                      · simp only [hA0, ↓reduceIte, hbtA] at h; injection h with hb; exact hb.symm
                    subst hbb
                    have ha1 : a₁ = a := by
                      have := (p.M₁.symm a b).mp h1A; rw [this] at h1B; injection h1B with e; exact e.symm
                    have ha2 : a₂ = a := by
                      have := (p.M₂.symm a b).mp h2A; rw [this] at h2B; injection h2B with e; exact e.symm
                    subst a₁; subst a₂
                    have hsB0 : sBVal p a b = 0 := by simp [sBVal, h1B, h2B]
                    rw [hsA0, hsB0] at hsum
                    rcases better_worse_B_cases p h1B h2B with ⟨_, hbtB, hwsB, _⟩ | ⟨hneB, _⟩
                    · refine ⟨?_, ?_⟩
                      · unfold pickB''; by_cases hB0 : bfDualB p b = 0 <;> simp [hB0, hbtB, hwsB]
                      · unfold levelDoubleA levelDoubleB
                        rcases hta with hta | hta | hta <;> rcases htb with htb | htb | htb <;>
                          simp [hta, htb] at hsum ⊢
                    · exact absurd rfl hneB
                  · have hneB : a₁ ≠ a₂ := fun heq => by
                      have ha_eq : a₁ = a := by
                        rcases h1B_ex with hm | hm
                        · exact Option.some.inj (h1B.symm.trans hm)
                        · exact heq.trans (Option.some.inj (h2B.symm.trans hm))
                      subst a₁; subst a₂
                      have ha1 := (p.M₁.symm a b).mpr h1B
                      have ha2 := (p.M₂.symm a b).mpr h2B
                      rw [h1A] at ha1; rw [h2A] at ha2
                      exact hneA ((Option.some.inj ha1).trans (Option.some.inj ha2).symm)
                    rcases better_worse_B_cases p h1B h2B with ⟨heqB, _⟩ |
                      ⟨_, btB, wsB, _, hbtB, hwsB, hpairB, _, hsBbt, hsBws, _⟩
                    · exact absurd heqB hneB
                    · have ha_bw : a = btB ∨ a = wsB := by
                        rcases h1B_ex with hm | hm
                        · rw [h1B] at hm; injection hm with e1
                          rcases hpairB with ⟨rfl, _⟩ | ⟨_, rfl⟩
                          · exact Or.inl e1.symm
                          · exact Or.inr e1.symm
                        · rw [h2B] at hm; injection hm with e2
                          rcases hpairB with ⟨_, rfl⟩ | ⟨rfl, _⟩
                          · exact Or.inr e2.symm
                          · exact Or.inl e2.symm
                      unfold pickA'' at h
                      by_cases hA0 : bfDualA p a = 0
                      · simp only [hA0, ↓reduceIte, hwsA] at h; injection h with hbb; subst hbb
                        rw [hsAws] at hsum
                        rcases htb with htb | htb | htb <;> rcases ha_bw with rfl | rfl <;>
                          first
                          | exact absurd hsum (by rw [hA0, htb, hsBbt]; decide)
                          | exact absurd hsum (by rw [hA0, htb, hsBws]; decide)
                          | exact ⟨by simp [pickB'', htb, hbtB, hwsB], by simp [levelDoubleA, levelDoubleB, hA0, htb]⟩
                      · simp only [hA0, ↓reduceIte, hbtA] at h; injection h with hbb; subst hbb
                        rw [hsAbt] at hsum
                        rcases hta with hta | hta | hta <;> rcases htb with htb | htb | htb <;>
                          rcases ha_bw with rfl | rfl <;>
                          first
                          | exact absurd hta hA0
                          | exact absurd hsum (by rw [hta, htb, hsBbt]; decide)
                          | exact absurd hsum (by rw [hta, htb, hsBws]; decide)
                          | exact ⟨by simp [pickB'', htb, hbtB, hwsB], by simp [levelDoubleA, levelDoubleB, hta, htb]⟩

private theorem pickB'_mem_pair {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {b : β} {a : α}
    (h : pickB' p b = some a) :
    p.M₁.partnerB b = some a ∨ p.M₂.partnerB b = some a := by
  cases h1 : p.M₁.partnerB b with
  | none => have hn := (pickB'_eq_none_iff p b).mpr h1; rw [hn] at h; cases h
  | some a₁ =>
      have h2s : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, h1]; rfl
      cases h2 : p.M₂.partnerB b with
      | none => rw [h2] at h2s; cases h2s
      | some a₂ =>
          rcases better_worse_B_cases p h1 h2 with ⟨rfl, hbt, hws, _⟩ |
            ⟨_, bt, ws, _, hbt, hws, hpair, _⟩
          · unfold pickB' at h
            by_cases h0 : bfDualB p b = 0
            · simp only [h0, ↓reduceIte, hws] at h; injection h with ha; exact Or.inl (by subst ha; rfl)
            · simp only [h0, ↓reduceIte, hbt] at h; injection h with ha; exact Or.inl (by subst ha; rfl)
          · unfold pickB' at h
            by_cases h0 : bfDualB p b = 0
            · simp only [h0, ↓reduceIte, hws] at h; injection h with haa; subst haa
              rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inr rfl
              · exact Or.inl rfl
            · simp only [h0, ↓reduceIte, hbt] at h; injection h with haa; subst haa
              rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl rfl
              · exact Or.inr rfl

private theorem pickB''_mem_pair {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {b : β} {a : α}
    (h : pickB'' p b = some a) :
    p.M₁.partnerB b = some a ∨ p.M₂.partnerB b = some a := by
  cases h1 : p.M₁.partnerB b with
  | none => have hn := (pickB''_eq_none_iff p b).mpr h1; rw [hn] at h; cases h
  | some a₁ =>
      have h2s : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, h1]; rfl
      cases h2 : p.M₂.partnerB b with
      | none => rw [h2] at h2s; cases h2s
      | some a₂ =>
          rcases better_worse_B_cases p h1 h2 with ⟨rfl, hbt, hws, _⟩ |
            ⟨_, bt, ws, _, hbt, hws, hpair, _⟩
          · unfold pickB'' at h
            by_cases h0 : bfDualB p b = 0
            · simp only [h0, ↓reduceIte, hbt] at h; injection h with ha; exact Or.inl (by subst ha; rfl)
            · simp only [h0, ↓reduceIte, hws] at h; injection h with ha; exact Or.inl (by subst ha; rfl)
          · unfold pickB'' at h
            by_cases h0 : bfDualB p b = 0
            · simp only [h0, ↓reduceIte, hbt] at h; injection h with haa; subst haa
              rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            · simp only [h0, ↓reduceIte, hws] at h; injection h with haa; subst haa
              rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inr rfl
              · exact Or.inl rfl

/-- **Lemma 6 & Pairing Rules (`Kavitha 2016`):** Every vertex matched in `p` pairs
consistently across `H'` and `H''`, with exact symmetry and matching levels. -/
theorem lemma6_level_compatible {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    (∀ a b, pickA' p a = some b → pickB' p b = some a ∧ levelPrimeA p a = levelPrimeB p b) ∧
    (∀ a b, pickA'' p a = some b → pickB'' p b = some a ∧ levelDoubleA p a = levelDoubleB p b) :=
  ⟨fun _ _ h => pickA'_forward_and_level p h, fun _ _ h => pickA''_forward_and_level p h⟩

private theorem pickB'_ne_pickB'' {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {b : β} {a₁ a₂ : α}
    (h1 : p.M₁.partnerB b = some a₁) (h2 : p.M₂.partnerB b = some a₂) (hne : a₁ ≠ a₂) :
    pickB' p b ≠ pickB'' p b := by
  rcases better_worse_B_cases p h1 h2 with ⟨heq, _⟩ | ⟨_, bt, ws, hne_bw, hbt, hws, _⟩
  · exact absurd heq hne
  · unfold pickB' pickB''
    by_cases h0 : bfDualB p b = 0
    · simp only [h0, ↓reduceIte, hbt, hws]; intro heq; injection heq with e; exact hne_bw e.symm
    · simp only [h0, ↓reduceIte, hbt, hws]; intro heq; injection heq with e; exact hne_bw e

private theorem mem_pair_distinct_B {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β} {b₁ b₂ : β}
    (h1 : p.M₁.partnerA a = some b₁) (h2 : p.M₂.partnerA a = some b₂) (hne : b₁ ≠ b₂)
    (horB : p.M₁.partnerB b = some a ∨ p.M₂.partnerB b = some a) :
    ∃ x₁ x₂, p.M₁.partnerB b = some x₁ ∧ p.M₂.partnerB b = some x₂ ∧ x₁ ≠ x₂ := by
  have hb_some : (p.M₁.partnerB b).isSome = true := by
    rcases horB with hm | hm
    · simp [hm]
    · rw [p.fullB b, hm]; rfl
  cases hb1 : p.M₁.partnerB b with
  | none => rw [hb1] at hb_some; cases hb_some
  | some x₁ =>
      have h2sb : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, hb1]; rfl
      cases hb2 : p.M₂.partnerB b with
      | none => rw [hb2] at h2sb; cases h2sb
      | some x₂ =>
          refine ⟨x₁, x₂, rfl, rfl, fun heq => ?_⟩
          subst heq
          have ha1 := (p.M₁.symm x₁ b).mpr hb1
          have ha2 := (p.M₂.symm x₁ b).mpr hb2
          rcases horB with hm | hm
          · rw [hb1] at hm; injection hm with e; subst x₁; rw [h1] at ha1; rw [h2] at ha2
            exact hne ((Option.some.inj ha1).trans (Option.some.inj ha2).symm)
          · rw [hb2] at hm; injection hm with e; subst x₁; rw [h1] at ha1; rw [h2] at ha2
            exact hne ((Option.some.inj ha1).trans (Option.some.inj ha2).symm)

private theorem pick'_symm {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) (b : β) :
    pickA' p a = some b ↔ pickB' p b = some a := by
  constructor
  · intro h; exact (pickA'_forward_and_level p h).1
  · intro h
    have horB := pickB'_mem_pair p h
    have horA : p.M₁.partnerA a = some b ∨ p.M₂.partnerA a = some b := by
      rcases horB with hm | hm
      · exact Or.inl ((p.M₁.symm a b).mpr hm)
      · exact Or.inr ((p.M₂.symm a b).mpr hm)
    cases h1 : p.M₁.partnerA a with
    | none =>
        have h2s : (p.M₂.partnerA a).isSome = false := by rw [← p.fullA a, h1]; rfl
        rcases horA with hm | hm
        · rw [h1] at hm; cases hm
        · cases h2 : p.M₂.partnerA a with
          | none => rw [h2] at hm; cases hm
          | some _ => rw [h2] at h2s; cases h2s
    | some b₁ =>
        have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1]; rfl
        cases h2 : p.M₂.partnerA a with
        | none => rw [h2] at h2s; cases h2s
        | some b₂ =>
            rcases better_worse_A_cases p h1 h2 with ⟨rfl, hbt, hws, _⟩ |
              ⟨hne, bt, ws, _, hbt, hws, hpair, _⟩
            · have hbb : b = b₁ := by
                rcases horA with hm | hm
                · exact (Option.some.inj (h1.symm.trans hm)).symm
                · exact (Option.some.inj (h2.symm.trans hm)).symm
              subst hbb; unfold pickA'; by_cases h0 : bfDualA p a = 0 <;> simp [h0, hbt, hws]
            · obtain ⟨x₁, x₂, hb1, hb2, hne_x⟩ := mem_pair_distinct_B p h1 h2 hne horB
              have hb_bw : b = bt ∨ b = ws := by
                rcases horA with hm | hm
                · have e := Option.some.inj (h1.symm.trans hm)
                  rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
                  · exact Or.inl e.symm
                  · exact Or.inr e.symm
                · have e := Option.some.inj (h2.symm.trans hm)
                  rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
                  · exact Or.inr e.symm
                  · exact Or.inl e.symm
              unfold pickA'
              by_cases h0 : bfDualA p a = 0
              · simp only [h0, ↓reduceIte, hbt]
                rcases hb_bw with rfl | rfl
                · rfl
                · have h2' : pickA'' p a = some b := by simp [pickA'', h0, hws]
                  exact absurd (h.trans (pickA''_forward_and_level p h2').1.symm)
                    (pickB'_ne_pickB'' p hb1 hb2 hne_x)
              · simp only [h0, ↓reduceIte, hws]
                rcases hb_bw with rfl | rfl
                · have h2' : pickA'' p a = some b := by simp [pickA'', h0, hbt]
                  exact absurd (h.trans (pickA''_forward_and_level p h2').1.symm)
                    (pickB'_ne_pickB'' p hb1 hb2 hne_x)
                · rfl

private theorem pick''_symm {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) (b : β) :
    pickA'' p a = some b ↔ pickB'' p b = some a := by
  constructor
  · intro h; exact (pickA''_forward_and_level p h).1
  · intro h
    have horB := pickB''_mem_pair p h
    have horA : p.M₁.partnerA a = some b ∨ p.M₂.partnerA a = some b := by
      rcases horB with hm | hm
      · exact Or.inl ((p.M₁.symm a b).mpr hm)
      · exact Or.inr ((p.M₂.symm a b).mpr hm)
    cases h1 : p.M₁.partnerA a with
    | none =>
        have h2s : (p.M₂.partnerA a).isSome = false := by rw [← p.fullA a, h1]; rfl
        rcases horA with hm | hm
        · rw [h1] at hm; cases hm
        · cases h2 : p.M₂.partnerA a with
          | none => rw [h2] at hm; cases hm
          | some _ => rw [h2] at h2s; cases h2s
    | some b₁ =>
        have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1]; rfl
        cases h2 : p.M₂.partnerA a with
        | none => rw [h2] at h2s; cases h2s
        | some b₂ =>
            rcases better_worse_A_cases p h1 h2 with ⟨rfl, hbt, hws, _⟩ |
              ⟨hne, bt, ws, _, hbt, hws, hpair, _⟩
            · have hbb : b = b₁ := by
                rcases horA with hm | hm
                · exact (Option.some.inj (h1.symm.trans hm)).symm
                · exact (Option.some.inj (h2.symm.trans hm)).symm
              subst hbb; unfold pickA''; by_cases h0 : bfDualA p a = 0 <;> simp [h0, hbt, hws]
            · obtain ⟨x₁, x₂, hb1, hb2, hne_x⟩ := mem_pair_distinct_B p h1 h2 hne horB
              have hb_bw : b = bt ∨ b = ws := by
                rcases horA with hm | hm
                · have e := Option.some.inj (h1.symm.trans hm)
                  rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
                  · exact Or.inl e.symm
                  · exact Or.inr e.symm
                · have e := Option.some.inj (h2.symm.trans hm)
                  rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
                  · exact Or.inr e.symm
                  · exact Or.inl e.symm
              unfold pickA''
              by_cases h0 : bfDualA p a = 0
              · simp only [h0, ↓reduceIte, hws]
                rcases hb_bw with rfl | rfl
                · have h1' : pickA' p a = some b := by simp [pickA', h0, hbt]
                  exact absurd ((pickA'_forward_and_level p h1').1.trans h.symm)
                    (pickB'_ne_pickB'' p hb1 hb2 hne_x)
                · rfl
              · simp only [h0, ↓reduceIte, hbt]
                rcases hb_bw with rfl | rfl
                · rfl
                · have h1' : pickA' p a = some b := by simp [pickA', h0, hws]
                  exact absurd ((pickA'_forward_and_level p h1').1.trans h.symm)
                    (pickB'_ne_pickB'' p hb1 hb2 hne_x)


/-! ## Section 2: Lifted Matching `surjLift` -/

/-- Any partner picked by `pickA'` is adjacent in `G`. -/
theorem pickA'_hasEdge {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β}
    (h : pickA' p a = some b) : G.hasEdge a b = true := by
  rcases pickA'_mem_pair p h with hm | hm
  · exact p.M₁.adj a b hm
  · exact p.M₂.adj a b hm

/-- Any partner picked by `pickA''` is adjacent in `G`. -/
theorem pickA''_hasEdge {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b : β}
    (h : pickA'' p a = some b) : G.hasEdge a b = true := by
  rcases pickA''_mem_pair p h with hm | hm
  · exact p.M₁.adj a b hm
  · exact p.M₂.adj a b hm

/-- Any partner picked by `pickB'` is adjacent in `G`. -/
theorem pickB'_hasEdge {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {b : β} {a : α}
    (h : pickB' p b = some a) : G.hasEdge a b = true := by
  rcases pickB'_mem_pair p h with hm | hm
  · exact p.M₁.adjB hm
  · exact p.M₂.adjB hm

/-- Any partner picked by `pickB''` is adjacent in `G`. -/
theorem pickB''_hasEdge {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {b : β} {a : α}
    (h : pickB'' p b = some a) : G.hasEdge a b = true := by
  rcases pickB''_mem_pair p h with hm | hm
  · exact p.M₁.adjB hm
  · exact p.M₂.adjB hm

/-- An unmatched man `a` in `p` always has level `1` (`true`) in `H'`. -/
theorem levelPrimeA_of_pickA'_none {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α}
    (h : pickA' p a = none) : levelPrimeA p a = true := by
  have hn := (pickA'_eq_none_iff p a).mp h
  have h0 := (claim4_tight_on_support p).2.1 a hn
  simp [levelPrimeA, h0]

/-- An unmatched woman `b` in `p` always has level `0` (`false`) in `H''`. -/
theorem levelDoubleB_of_pickB''_none {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {b : β}
    (h : pickB'' p b = none) : levelDoubleB p b = false := by
  have hn := (pickB''_eq_none_iff p b).mp h
  have h0 := (claim4_tight_on_support p).2.2 b hn
  simp [levelDoubleB, h0]

private theorem pickA'_none_iff_pickA''_none {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) :
    pickA' p a = none ↔ pickA'' p a = none :=
  (pickA'_eq_none_iff p a).trans (pickA''_eq_none_iff p a).symm

private theorem pickB'_none_iff_pickB''_none {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) :
    pickB' p b = none ↔ pickB'' p b = none :=
  (pickB'_eq_none_iff p b).trans (pickB''_eq_none_iff p b).symm

/-- Constructive preimage matching `surjLift p` in `starGraph G` built from `(pick', pick'')`
and `(level', level'')`. -/
def surjLift {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) : Matching (starGraph G) where
  partnerA := fun l => match l with
    | LStar.man0 a =>
        if levelPrimeA p a then some (RStar.dA a)
        else match pickA' p a with
          | some b => some (RStar.womanB b)
          | none => some (RStar.dA a)
    | LStar.man1 a =>
        if levelPrimeA p a then
          match pickA' p a with
          | some b => some (RStar.womanB b)
          | none => some (RStar.manA a)
        else some (RStar.dA a)
    | LStar.woman0 b =>
        if levelDoubleB p b then some (RStar.dB b)
        else match pickB'' p b with
          | some a => some (RStar.manA a)
          | none => some (RStar.womanB b)
    | LStar.woman1 b =>
        if levelDoubleB p b then
          match pickB'' p b with
          | some a => some (RStar.manA a)
          | none => some (RStar.dB b)
        else some (RStar.dB b)
  partnerB := fun r => match r with
    | RStar.womanB b =>
        match pickB' p b with
        | none => some (LStar.woman0 b)
        | some a => if levelPrimeB p b then some (LStar.man1 a) else some (LStar.man0 a)
    | RStar.dA a => if levelPrimeA p a then some (LStar.man0 a) else some (LStar.man1 a)
    | RStar.manA a =>
        match pickA'' p a with
        | none => some (LStar.man1 a)
        | some b => if levelDoubleA p a then some (LStar.woman1 b) else some (LStar.woman0 b)
    | RStar.dB b => if levelDoubleB p b then some (LStar.woman0 b) else some (LStar.woman1 b)
  adj := fun l r h => by
    cases l with
    | man0 a =>
        by_cases hL : levelPrimeA p a = true
        · simp only [hL, ↓reduceIte, Option.some.injEq] at h; subst h
          simp [starGraph, MarriageInstance.hasEdge, prefLStar]
        · have hLf : levelPrimeA p a = false := Bool.eq_false_iff.mpr hL
          cases hp : pickA' p a with
          | none =>
              simp only [hLf, Bool.false_eq_true, ↓reduceIte, hp, Option.some.injEq] at h; subst h
              simp [starGraph, MarriageInstance.hasEdge, prefLStar]
          | some b =>
              simp only [hLf, Bool.false_eq_true, ↓reduceIte, hp, Option.some.injEq] at h; subst h
              have hadj := (G.hasEdge_iff a b).mp (pickA'_hasEdge p hp)
              simp [starGraph, MarriageInstance.hasEdge, prefLStar, hadj]
    | man1 a =>
        by_cases hL : levelPrimeA p a = true
        · cases hp : pickA' p a with
          | none =>
              simp only [hL, ↓reduceIte, hp, Option.some.injEq] at h; subst h
              simp [starGraph, MarriageInstance.hasEdge, prefLStar]
          | some b =>
              simp only [hL, ↓reduceIte, hp, Option.some.injEq] at h; subst h
              have hadj := (G.hasEdge_iff a b).mp (pickA'_hasEdge p hp)
              simp [starGraph, MarriageInstance.hasEdge, prefLStar, hadj]
        · have hLf : levelPrimeA p a = false := Bool.eq_false_iff.mpr hL
          simp only [hLf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          simp [starGraph, MarriageInstance.hasEdge, prefLStar]
    | woman0 b =>
        by_cases hL : levelDoubleB p b = true
        · simp only [hL, ↓reduceIte, Option.some.injEq] at h; subst h
          simp [starGraph, MarriageInstance.hasEdge, prefLStar]
        · have hLf : levelDoubleB p b = false := Bool.eq_false_iff.mpr hL
          cases hp : pickB'' p b with
          | none =>
              simp only [hLf, Bool.false_eq_true, ↓reduceIte, hp, Option.some.injEq] at h; subst h
              simp [starGraph, MarriageInstance.hasEdge, prefLStar]
          | some a =>
              simp only [hLf, Bool.false_eq_true, ↓reduceIte, hp, Option.some.injEq] at h; subst h
              have hadj := (G.hasEdge_iff_B a b).mp (pickB''_hasEdge p hp)
              simp [starGraph, MarriageInstance.hasEdge, prefLStar, hadj]
    | woman1 b =>
        by_cases hL : levelDoubleB p b = true
        · cases hp : pickB'' p b with
          | none =>
              simp only [hL, ↓reduceIte, hp, Option.some.injEq] at h; subst h
              simp [starGraph, MarriageInstance.hasEdge, prefLStar]
          | some a =>
              simp only [hL, ↓reduceIte, hp, Option.some.injEq] at h; subst h
              have hadj := (G.hasEdge_iff_B a b).mp (pickB''_hasEdge p hp)
              simp [starGraph, MarriageInstance.hasEdge, prefLStar, hadj]
        · have hLf : levelDoubleB p b = false := Bool.eq_false_iff.mpr hL
          simp only [hLf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          simp [starGraph, MarriageInstance.hasEdge, prefLStar]
  symm := fun l r => by
    cases l with
    | man0 a =>
        cases r with
        | womanB b =>
            constructor
            · intro h
              by_cases hL : levelPrimeA p a = true
              · simp [hL] at h
              · have hLf : levelPrimeA p a = false := Bool.eq_false_iff.mpr hL
                cases hp : pickA' p a with
                | none => simp [hLf, hp] at h
                | some b' =>
                    simp only [hLf, Bool.false_eq_true, ↓reduceIte, hp, Option.some.injEq] at h
                    injection h with hbeq; subst b'
                    obtain ⟨hpb, hlev⟩ := pickA'_forward_and_level p hp
                    have hLb : levelPrimeB p b = false := hlev.symm.trans hLf
                    simp [hpb, hLb]
            · intro h
              cases hpb : pickB' p b with
              | none => simp [hpb] at h
              | some a' =>
                  simp only [hpb] at h
                  by_cases hLb : levelPrimeB p b = true
                  · simp [hLb] at h
                  · have hLbf : levelPrimeB p b = false := Bool.eq_false_iff.mpr hLb
                    simp only [hLbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                    injection h with haeq; subst a'
                    have hpa := (pick'_symm p a b).mpr hpb
                    have hlev := (pickA'_forward_and_level p hpa).2
                    simp [hpa, hlev, hLbf]
        | dA a' =>
            by_cases haeq : a = a'
            · subst a'
              cases hL : levelPrimeA p a <;> cases hp : pickA' p a <;> simp [hL, hp]
              exact absurd (levelPrimeA_of_pickA'_none p hp) (by simp [hL])
            · cases hL : levelPrimeA p a <;> cases hp : pickA' p a <;>
                cases hLa' : levelPrimeA p a' <;> simp [hL, hp, hLa', haeq, Ne.symm haeq]
        | manA a' =>
            by_cases hL : levelPrimeA p a = true
            · cases hp'' : pickA'' p a' <;> simp [hL, hp'']; cases levelDoubleA p a' <;> simp
            · have hLf : levelPrimeA p a = false := Bool.eq_false_iff.mpr hL
              cases hp : pickA' p a <;> cases hp'' : pickA'' p a' <;> simp [hLf, hp, hp'']
              all_goals (cases levelDoubleA p a' <;> simp)
        | dB b =>
            by_cases hL : levelPrimeA p a = true
            · simp [hL]; cases levelDoubleB p b <;> simp
            · have hLf : levelPrimeA p a = false := Bool.eq_false_iff.mpr hL
              cases hp : pickA' p a <;> simp [hLf, hp] <;> cases levelDoubleB p b <;> simp
    | man1 a =>
        cases r with
        | womanB b =>
            constructor
            · intro h
              by_cases hL : levelPrimeA p a = true
              · cases hp : pickA' p a with
                | none => simp [hL, hp] at h
                | some b' =>
                    simp only [hL, ↓reduceIte, hp, Option.some.injEq] at h
                    injection h with hbeq; subst b'
                    obtain ⟨hpb, hlev⟩ := pickA'_forward_and_level p hp
                    have hLb : levelPrimeB p b = true := hlev.symm.trans hL
                    simp [hpb, hLb]
              · simp [hL] at h
            · intro h
              cases hpb : pickB' p b with
              | none => simp [hpb] at h
              | some a' =>
                  simp only [hpb] at h
                  by_cases hLb : levelPrimeB p b = true
                  · simp only [hLb, ↓reduceIte, Option.some.injEq] at h
                    injection h with haeq; subst a'
                    have hpa := (pick'_symm p a b).mpr hpb
                    have hlev := (pickA'_forward_and_level p hpa).2
                    simp [hpa, hlev, hLb]
                  · simp [hLb] at h
        | dA a' =>
            by_cases haeq : a = a'
            · subst a'; cases hL : levelPrimeA p a <;> cases hp : pickA' p a <;> simp [hL, hp]
            · cases hL : levelPrimeA p a <;> cases hp : pickA' p a <;>
                cases hLa' : levelPrimeA p a' <;> simp [hL, hp, hLa', haeq, Ne.symm haeq]
        | manA a' =>
            constructor
            · intro h
              by_cases hL : levelPrimeA p a = true
              · cases hp : pickA' p a with
                | none =>
                    simp only [hL, ↓reduceIte, hp, Option.some.injEq] at h
                    injection h with haeq; subst a'
                    have hp'' := (pickA'_none_iff_pickA''_none p a).mp hp
                    simp [hp'']
                | some _ => simp [hL, hp] at h
              · simp [hL] at h
            · intro h
              cases hp'' : pickA'' p a' with
              | none =>
                  simp only [hp'', Option.some.injEq] at h
                  injection h with haeq; subst a'
                  have hp := (pickA'_none_iff_pickA''_none p a).mpr hp''
                  have hL := levelPrimeA_of_pickA'_none p hp
                  simp [hL, hp]
              | some _ => simp only [hp''] at h; cases hLa : levelDoubleA p a' <;> simp [hLa] at h
        | dB b =>
            by_cases hL : levelPrimeA p a = true
            · cases hp : pickA' p a <;> simp [hL, hp] <;> cases levelDoubleB p b <;> simp
            · simp [hL]; cases levelDoubleB p b <;> simp
    | woman0 b =>
        cases r with
        | womanB b' =>
            constructor
            · intro h
              by_cases hL : levelDoubleB p b = true
              · simp [hL] at h
              · have hLf : levelDoubleB p b = false := Bool.eq_false_iff.mpr hL
                cases hp : pickB'' p b with
                | none =>
                    simp only [hLf, Bool.false_eq_true, ↓reduceIte, hp, Option.some.injEq] at h
                    injection h with hbeq; subst b'
                    have hpb' := (pickB'_none_iff_pickB''_none p b).mpr hp
                    simp [hpb']
                | some _ => simp [hLf, hp] at h
            · intro h
              cases hpb : pickB' p b' with
              | none =>
                  simp only [hpb, Option.some.injEq] at h
                  injection h with hbeq; subst b'
                  have hp'' := (pickB'_none_iff_pickB''_none p b).mp hpb
                  have hL := levelDoubleB_of_pickB''_none p hp''
                  simp [hL, hp'']
              | some _ => simp only [hpb] at h; cases hLb : levelPrimeB p b' <;> simp [hLb] at h
        | dA a =>
            by_cases hL : levelDoubleB p b = true
            · simp [hL]; cases levelPrimeA p a <;> simp
            · have hLf : levelDoubleB p b = false := Bool.eq_false_iff.mpr hL
              cases hp : pickB'' p b <;> simp [hLf, hp] <;> cases levelPrimeA p a <;> simp
        | manA a =>
            constructor
            · intro h
              by_cases hL : levelDoubleB p b = true
              · simp [hL] at h
              · have hLf : levelDoubleB p b = false := Bool.eq_false_iff.mpr hL
                cases hp : pickB'' p b with
                | none => simp [hLf, hp] at h
                | some a' =>
                    simp only [hLf, Bool.false_eq_true, ↓reduceIte, hp, Option.some.injEq] at h
                    injection h with haeq; subst a'
                    have hpa := (pick''_symm p a b).mpr hp
                    have hlev := (pickA''_forward_and_level p hpa).2
                    simp [hpa, hlev, hLf]
            · intro h
              cases hpa : pickA'' p a with
              | none => simp [hpa] at h
              | some b' =>
                  simp only [hpa] at h
                  by_cases hLa : levelDoubleA p a = true
                  · simp [hLa] at h
                  · have hLaf : levelDoubleA p a = false := Bool.eq_false_iff.mpr hLa
                    simp only [hLaf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                    injection h with hbeq; subst b'
                    obtain ⟨hpb, hlev⟩ := pickA''_forward_and_level p hpa
                    have hLb : levelDoubleB p b = false := hlev.symm.trans hLaf
                    simp [hpb, hLb]
        | dB b' =>
            by_cases hbeq : b = b'
            · subst b'; cases hL : levelDoubleB p b <;> cases hp : pickB'' p b <;> simp [hL, hp]
            · cases hL : levelDoubleB p b <;> cases hp : pickB'' p b <;>
                cases hLb' : levelDoubleB p b' <;> simp [hL, hp, hLb', hbeq, Ne.symm hbeq]
    | woman1 b =>
        cases r with
        | womanB b' =>
            by_cases hL : levelDoubleB p b = true
            · cases hp : pickB'' p b <;> cases hpb' : pickB' p b' <;> simp [hL, hp, hpb']
              all_goals (cases levelPrimeB p b' <;> simp)
            · have hLf : levelDoubleB p b = false := Bool.eq_false_iff.mpr hL
              cases hpb' : pickB' p b' <;> simp [hLf, hpb']
              cases levelPrimeB p b' <;> simp
        | dA a =>
            by_cases hL : levelDoubleB p b = true
            · cases hp : pickB'' p b <;> simp [hL, hp] <;> cases levelPrimeA p a <;> simp
            · simp [hL]; cases levelPrimeA p a <;> simp
        | manA a =>
            constructor
            · intro h
              by_cases hL : levelDoubleB p b = true
              · cases hp : pickB'' p b with
                | none => simp [hL, hp] at h
                | some a' =>
                    simp only [hL, ↓reduceIte, hp, Option.some.injEq] at h
                    injection h with haeq; subst a'
                    have hpa := (pick''_symm p a b).mpr hp
                    have hlev := (pickA''_forward_and_level p hpa).2
                    simp [hpa, hlev, hL]
              · simp [hL] at h
            · intro h
              cases hpa : pickA'' p a with
              | none => simp [hpa] at h
              | some b' =>
                  simp only [hpa] at h
                  by_cases hLa : levelDoubleA p a = true
                  · simp only [hLa, ↓reduceIte, Option.some.injEq] at h
                    injection h with hbeq; subst b'
                    obtain ⟨hpb, hlev⟩ := pickA''_forward_and_level p hpa
                    have hLb : levelDoubleB p b = true := hlev.symm.trans hLa
                    simp [hpb, hLb]
                  · simp [hLa] at h
        | dB b' =>
            by_cases hbeq : b = b'
            · subst b'
              cases hL : levelDoubleB p b <;> cases hp : pickB'' p b <;> simp [hL, hp]
              exact absurd (levelDoubleB_of_pickB''_none p hp) (by simp [hL])
            · cases hL : levelDoubleB p b <;> cases hp : pickB'' p b <;>
                cases hLb' : levelDoubleB p b' <;> simp [hL, hp, hLb', hbeq, Ne.symm hbeq]

/-- `surjLift p` is a perfect matching of `starGraph G`. -/
theorem surjLift_perfect {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    IsPerfectMatching (starGraph G) (surjLift p) := by
  refine ⟨fun l => ?_, fun r => ?_⟩
  · cases l with
    | man0 a =>
        cases hl : levelPrimeA p a <;> cases hp : pickA' p a <;> simp [surjLift, hl, hp]
    | man1 a =>
        cases hl : levelPrimeA p a <;> cases hp : pickA' p a <;> simp [surjLift, hl, hp]
    | woman0 b =>
        cases hl : levelDoubleB p b <;> cases hp : pickB'' p b <;> simp [surjLift, hl, hp]
    | woman1 b =>
        cases hl : levelDoubleB p b <;> cases hp : pickB'' p b <;> simp [surjLift, hl, hp]
  · cases r with
    | womanB b =>
        cases hp : pickB' p b with
        | none => simp [surjLift, hp]
        | some _ => cases hl : levelPrimeB p b <;> simp [surjLift, hp, hl]
    | dA a =>
        cases hl : levelPrimeA p a <;> simp [surjLift, hl]
    | manA a =>
        cases hp : pickA'' p a with
        | none => simp [surjLift, hp]
        | some _ => cases hl : levelDoubleA p a <;> simp [surjLift, hp, hl]
    | dB b =>
        cases hl : levelDoubleB p b <;> simp [surjLift, hl]

/-- Projecting `surjLift p` back via `starProj` recovers `p.toFrac` identically (`f(S) = p`). -/
theorem surjLift_proj {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    starProj (surjLift_perfect p) = p.toFrac := by
  have hs1 : ∀ a, (projS1 (surjLift_perfect p)).partnerA a = pickA' p a := fun a => by
    unfold projS1 surjLift
    by_cases hL : levelPrimeA p a = true
    · cases hp : pickA' p a <;> simp [hL, hp]
    · cases hp : pickA' p a <;> simp [hL, hp]
  have hs2 : ∀ a, (projS2 (surjLift_perfect p)).partnerA a = pickA'' p a := fun a => by
    unfold projS2 surjLift
    cases hp : pickA'' p a with
    | none => simp [hp]
    | some b => by_cases hL : levelDoubleA p a = true <;> simp [hp, hL]
  apply FracMatching.ext
  intro a b
  unfold starProj FullHalfIntMatching.toFrac FracMatching.halfInt FracMatching.ofMatching
  simp only [hs1 a, hs2 a]
  cases h1 : p.M₁.partnerA a with
  | none =>
      have h2s : (p.M₂.partnerA a).isSome = false := by rw [← p.fullA a, h1]; rfl
      cases h2 : p.M₂.partnerA a with
      | none =>
          have hp1 := (pickA'_eq_none_iff p a).mpr h1
          have hp2 := (pickA''_eq_none_iff p a).mpr h1
          simp [hp1, hp2]
      | some _ => rw [h2] at h2s; cases h2s
  | some b₁ =>
      have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1]; rfl
      cases h2 : p.M₂.partnerA a with
      | none => rw [h2] at h2s; cases h2s
      | some b₂ =>
          rcases better_worse_A_cases p h1 h2 with ⟨rfl, hbt, hws, _⟩ |
            ⟨_, bt, ws, _, hbt, hws, hpair, _⟩
          · unfold pickA' pickA''
            by_cases h0 : bfDualA p a = 0 <;> simp [h0, hbt, hws]
          · unfold pickA' pickA''
            by_cases h0 : bfDualA p a = 0 <;>
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [h0, hbt, hws, Rat.add_comm]

end PNP.Kavitha16

