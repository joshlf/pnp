/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.Kavitha16PopularMatchingBaseCore

/-!
# Popular Half-Integral Matchings: `Int` Edge Values & Residual Digraph `D(M₁, value_p)`

This module sets up the `Int`-valued dual witness infrastructure for full popular
half-integral matchings (`Kavitha 2016`, ICALP 2016, Section 2) in pure Lean 4 without Mathlib:

1. **Exact Integer Edge Values (`Section 1`):** `intValueP`, `lastValA`/`lastValB`,
   `two_mul_intValueP`, `intValueP_bounds`, `intValueP_eq_valueP`, and `intMatchWeight`.
2. **Residual Digraph & Cycle-Cost Nonnegativity (`Section 2`):**
   `BFVert`, `allBFVerts`, `bfArcCost`, `isWalk`, `walkEnd`, `walkCost`, `walkArcs`, and
   `simpleCycle_cost_nonneg` (every simple directed cycle in `D(M₁, value_p)` has
   nonnegative `Int` arc cost).
-/

set_option autoImplicit false

namespace PNP.Kavitha16

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

private theorem bf_rat_zero_lt_two : (0 : Rat) < 2 :=
  (Rat.lt_iff 0 2).mpr (by simp [Rat.num_ofNat, Rat.den_ofNat])

private theorem bf_rat_two_ne_zero : (2 : Rat) ≠ 0 :=
  fun h => by have hn := congrArg Rat.num h; simp [Rat.num_ofNat] at hn

private theorem bf_rat_one_add_one : (1 : Rat) + 1 = 2 := by
  rw [← Rat.intCast_one, ← Rat.intCast_add]; rfl

private theorem bf_rat_two_mul_half : (2 : Rat) * (2 : Rat)⁻¹ = 1 :=
  Rat.mul_inv_cancel 2 bf_rat_two_ne_zero

private theorem bf_halfInt_op {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M₁ M₂ : Matching G) :
    (FracMatching.halfInt M₁ M₂).op = FracMatching.halfInt M₁.op M₂.op := by
  apply FracMatching.ext
  intro b a
  show ((if M₁.partnerA a = some b then (1 : Rat) else 0) +
      (if M₂.partnerA a = some b then (1 : Rat) else 0)) / 2 =
    ((if M₁.partnerB b = some a then (1 : Rat) else 0) +
      (if M₂.partnerB b = some a then (1 : Rat) else 0)) / 2
  simp only [M₁.symm a b, M₂.symm a b]

/-! ## Section 1: Exact Integer Edge Values & Matching Weight Identity -/
/-- Integer double-value `value_p(a, b) ∈ {-2, -1, 0, 1, 2}` of a full half-integral
matching `(M₁ + M₂) / 2` on edge `(a, b)`, computed purely in `Int`. -/
def intValueP {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ : Matching G) (a : α) (b : β) : Int :=
  ((G.voteA a (some b) (M₁.partnerA a) + G.voteA a (some b) (M₂.partnerA a)) +
    (G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b))) / 2

/-- Integer last-resort value `value_p(a, l(a)) ∈ {-1, 0}`: `-1` if `a` is matched in `M₁`,
`0` if unmatched. -/
def lastValA {α β : Type} [DecidableEq α] [DecidableEq β] {G : MarriageInstance α β}
    (M₁ : Matching G) (a : α) : Int :=
  if (M₁.partnerA a).isSome then -1 else 0

/-- Integer last-resort value `value_p(b, l(b)) ∈ {-1, 0}`: `-1` if `b` is matched in `M₁`,
`0` if unmatched. -/
def lastValB {α β : Type} [DecidableEq α] [DecidableEq β] {G : MarriageInstance α β}
    (M₁ : Matching G) (b : β) : Int :=
  if (M₁.partnerB b).isSome then -1 else 0

/-- Raw 4-vote sum before dividing by `2` for `intValueP`. -/
def rawVoteSum {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ : Matching G) (a : α) (b : β) : Int :=
  (G.voteA a (some b) (M₁.partnerA a) + G.voteA a (some b) (M₂.partnerA a)) +
    (G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b))

private theorem pm_one_add_pm_one_even {x y : Int}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : ∃ k : Int, x + y = 2 * k := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨-1, rfl⟩

/-- For any full pair `(M₁, M₂)` and edge `(a, b) ∈ E(G)`, `rawVoteSum` is even, so
`2 * intValueP = rawVoteSum`. -/
theorem two_mul_intValueP {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G}
    (hfullA : ∀ a, (M₁.partnerA a).isSome = (M₂.partnerA a).isSome)
    (hfullB : ∀ b, (M₁.partnerB b).isSome = (M₂.partnerB b).isSome)
    {a : α} {b : β} (hadj : G.hasEdge a b = true) :
    2 * intValueP G M₁ M₂ a b = rawVoteSum G M₁ M₂ a b := by
  have hb_mem : b ∈ G.prefA a := (G.hasEdge_iff a b).mp hadj
  have ha_mem : a ∈ G.prefB b := (G.hasEdge_iff_B a b).mp hadj
  have heven : ∃ k : Int, rawVoteSum G M₁ M₂ a b = 2 * k := by
    unfold rawVoteSum
    by_cases h1 : M₁.partnerA a = some b <;> by_cases h2 : M₂.partnerA a = some b
    · have hb1 := (M₁.symm a b).mp h1; have hb2 := (M₂.symm a b).mp h2
      rw [h1, h2, hb1, hb2]; simp; exact ⟨0, rfl⟩
    · have ha1 : (M₁.partnerA a).isSome = true := by simp [h1]
      have ha2 : (M₂.partnerA a).isSome = true := (hfullA a).symm.trans ha1
      cases hm2 : M₂.partnerA a with
      | none => rw [hm2] at ha2; cases ha2
      | some b₂ =>
          have hne2 : b ≠ b₂ := fun eq => h2 (hm2 ▸ eq ▸ rfl)
          have hb₂m : b₂ ∈ G.prefA a := (G.hasEdge_iff a b₂).mp (M₂.adj a b₂ hm2)
          have hvA := G.voteA_ne_zero_of_ne a hb_mem hb₂m hne2
          have hb1 := (M₁.symm a b).mp h1
          have hb1s : (M₁.partnerB b).isSome = true := by simp [hb1]
          have hb2s : (M₂.partnerB b).isSome = true := (hfullB b).symm.trans hb1s
          cases hmB2 : M₂.partnerB b with
          | none => rw [hmB2] at hb2s; cases hb2s
          | some a₂ =>
              have hneB2 : a ≠ a₂ := fun eq => h2 ((M₂.symm a b).mpr (hmB2 ▸ eq ▸ rfl))
              have ha₂m : a₂ ∈ G.prefB b := (G.hasEdge_iff_B a₂ b).mp (M₂.adjB hmB2)
              have hvB := G.voteB_ne_zero_of_ne b ha_mem ha₂m hneB2
              rw [h1, hb1, G.voteA_self, G.voteB_self, Int.zero_add, Int.zero_add]
              exact pm_one_add_pm_one_even hvA hvB
    · have ha2 : (M₂.partnerA a).isSome = true := by simp [h2]
      have ha1 : (M₁.partnerA a).isSome = true := (hfullA a).trans ha2
      cases hm1 : M₁.partnerA a with
      | none => rw [hm1] at ha1; cases ha1
      | some b₁ =>
          have hne1 : b ≠ b₁ := fun eq => h1 (hm1 ▸ eq ▸ rfl)
          have hb₁m : b₁ ∈ G.prefA a := (G.hasEdge_iff a b₁).mp (M₁.adj a b₁ hm1)
          have hvA := G.voteA_ne_zero_of_ne a hb_mem hb₁m hne1
          have hb2 := (M₂.symm a b).mp h2
          have hb2s : (M₂.partnerB b).isSome = true := by simp [hb2]
          have hb1s : (M₁.partnerB b).isSome = true := (hfullB b).trans hb2s
          cases hmB1 : M₁.partnerB b with
          | none => rw [hmB1] at hb1s; cases hb1s
          | some a₁ =>
              have hneB1 : a ≠ a₁ := fun eq => h1 ((M₁.symm a b).mpr (hmB1 ▸ eq ▸ rfl))
              have ha₁m : a₁ ∈ G.prefB b := (G.hasEdge_iff_B a₁ b).mp (M₁.adjB hmB1)
              have hvB := G.voteB_ne_zero_of_ne b ha_mem ha₁m hneB1
              rw [h2, hb2, G.voteA_self, G.voteB_self, Int.add_zero, Int.add_zero]
              exact pm_one_add_pm_one_even hvA hvB
    · have hevA : ∃ kA : Int,
          G.voteA a (some b) (M₁.partnerA a) + G.voteA a (some b) (M₂.partnerA a) = 2 * kA := by
        cases hm1 : M₁.partnerA a with
        | none =>
            have hna : (M₂.partnerA a).isSome = false := by rw [← hfullA a, hm1]; rfl
            cases hm2 : M₂.partnerA a with
            | none => simp [MarriageInstance.voteA]; exact ⟨1, rfl⟩
            | some _ => rw [hm2] at hna; cases hna
        | some b₁ =>
            have hne1 : b ≠ b₁ := fun eq => h1 (hm1 ▸ eq ▸ rfl)
            have ha2 : (M₂.partnerA a).isSome = true := by rw [← hfullA a, hm1]; rfl
            cases hm2 : M₂.partnerA a with
            | none => rw [hm2] at ha2; cases ha2
            | some b₂ =>
                have hne2 : b ≠ b₂ := fun eq => h2 (hm2 ▸ eq ▸ rfl)
                exact pm_one_add_pm_one_even
                  (G.voteA_ne_zero_of_ne a hb_mem ((G.hasEdge_iff a b₁).mp (M₁.adj a b₁ hm1)) hne1)
                  (G.voteA_ne_zero_of_ne a hb_mem ((G.hasEdge_iff a b₂).mp (M₂.adj a b₂ hm2)) hne2)
      have hevB : ∃ kB : Int,
          G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b) = 2 * kB := by
        have hb1 : M₁.partnerB b ≠ some a := fun hp => h1 ((M₁.symm a b).mpr hp)
        have hb2 : M₂.partnerB b ≠ some a := fun hp => h2 ((M₂.symm a b).mpr hp)
        cases hm1 : M₁.partnerB b with
        | none =>
            have hnb : (M₂.partnerB b).isSome = false := by rw [← hfullB b, hm1]; rfl
            cases hm2 : M₂.partnerB b with
            | none => simp [MarriageInstance.voteB]; exact ⟨1, rfl⟩
            | some _ => rw [hm2] at hnb; cases hnb
        | some a₁ =>
            have hne1 : a ≠ a₁ := fun eq => hb1 (hm1 ▸ eq ▸ rfl)
            have ha2 : (M₂.partnerB b).isSome = true := by rw [← hfullB b, hm1]; rfl
            cases hm2 : M₂.partnerB b with
            | none => rw [hm2] at ha2; cases ha2
            | some a₂ =>
                have hne2 : a ≠ a₂ := fun eq => hb2 (hm2 ▸ eq ▸ rfl)
                exact pm_one_add_pm_one_even
                  (G.voteB_ne_zero_of_ne b ha_mem ((G.hasEdge_iff_B a₁ b).mp (M₁.adjB hm1)) hne1)
                  (G.voteB_ne_zero_of_ne b ha_mem ((G.hasEdge_iff_B a₂ b).mp (M₂.adjB hm2)) hne2)
      obtain ⟨kA, hkA⟩ := hevA
      obtain ⟨kB, hkB⟩ := hevB
      exact ⟨kA + kB, by rw [hkA, hkB, Int.mul_add]⟩
  obtain ⟨k, hk⟩ := heven
  change 2 * (rawVoteSum G M₁ M₂ a b / 2) = rawVoteSum G M₁ M₂ a b
  rw [hk, Int.mul_ediv_cancel_left _ (by decide)]

/-- Bounds `-2 ≤ intValueP G M₁ M₂ a b ≤ 2`. -/
theorem intValueP_bounds {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G}
    (hfullA : ∀ a, (M₁.partnerA a).isSome = (M₂.partnerA a).isSome)
    (hfullB : ∀ b, (M₁.partnerB b).isSome = (M₂.partnerB b).isSome)
    {a : α} {b : β} (hadj : G.hasEdge a b = true) :
    -2 ≤ intValueP G M₁ M₂ a b ∧ intValueP G M₁ M₂ a b ≤ 2 := by
  have hraw := two_mul_intValueP hfullA hfullB hadj
  have hb1 := G.voteA_bounds a (some b) (M₁.partnerA a)
  have hb2 := G.voteA_bounds a (some b) (M₂.partnerA a)
  have hb3 := G.voteB_bounds b (some a) (M₁.partnerB b)
  have hb4 := G.voteB_bounds b (some a) (M₂.partnerB b)
  have hlo : -4 ≤ rawVoteSum G M₁ M₂ a b := by
    unfold rawVoteSum
    exact Int.le_trans (by decide) (Int.add_le_add (Int.add_le_add hb1.1 hb2.1) (Int.add_le_add hb3.1 hb4.1))
  have hhi : rawVoteSum G M₁ M₂ a b ≤ 4 := by
    unfold rawVoteSum
    exact Int.le_trans (Int.add_le_add (Int.add_le_add hb1.2 hb2.2) (Int.add_le_add hb3.2 hb4.2)) (by decide)
  rw [← hraw] at hlo hhi
  constructor
  · exact Int.not_lt.mp fun hlt => by
      have hm := Int.mul_le_mul_of_nonneg_left (Int.le_sub_one_iff.mpr hlt) (by decide : (0 : Int) ≤ 2)
      exact Int.not_le.mpr (Int.lt_of_le_of_lt hm (by decide)) hlo
  · exact Int.not_lt.mp fun hlt => by
      have hm := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr hlt) (by decide : (0 : Int) ≤ 2)
      exact Int.not_le.mpr (Int.lt_of_lt_of_le (by decide) hm) hhi

/-- Cast of `intValueP` to `Rat` equals `valueP` on `halfInt M₁ M₂`. -/
theorem intValueP_eq_valueP {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G}
    (hfullA : ∀ a, (M₁.partnerA a).isSome = (M₂.partnerA a).isSome)
    (hfullB : ∀ b, (M₁.partnerB b).isSome = (M₂.partnerB b).isSome)
    {a : α} {b : β} (hadj : G.hasEdge a b = true) :
    ((intValueP G M₁ M₂ a b : Int) : Rat) = valueP G (FracMatching.halfInt M₁ M₂) a b := by
  have hraw := two_mul_intValueP hfullA hfullB hadj
  unfold valueP
  rw [bf_halfInt_op, manEval_halfInt, manEval_halfInt]
  have hsum : ((((G.voteA a (some b) (M₁.partnerA a) : Int) : Rat) +
      ((G.voteA a (some b) (M₂.partnerA a) : Int) : Rat)) / 2 +
      (((G.voteB b (some a) (M₁.partnerB b) : Int) : Rat) +
      ((G.voteB b (some a) (M₂.partnerB b) : Int) : Rat)) / 2) =
      ((rawVoteSum G M₁ M₂ a b : Int) : Rat) * 2⁻¹ := by
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul]; congr 1
    unfold rawVoteSum; simp only [Rat.intCast_add]
  rw [show ((G.voteB b (some a) (M₁.op.partnerA b) : Int) : Rat) =
      ((G.voteB b (some a) (M₁.partnerB b) : Int) : Rat) from rfl,
    show ((G.voteB b (some a) (M₂.op.partnerA b) : Int) : Rat) =
      ((G.voteB b (some a) (M₂.partnerB b) : Int) : Rat) from rfl]
  rw [hsum, ← hraw, Rat.intCast_mul, show ((2 : Int) : Rat) = 2 from rfl,
    Rat.mul_comm (2 : Rat), Rat.mul_assoc, bf_rat_two_mul_half, Rat.mul_one]

/-- Last-resort value `valuePALast` on `halfInt M₁ M₂` matches `lastValA M₁ a`. -/
theorem lastValA_eq_valuePALast {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G}
    (hfullA : ∀ a, (M₁.partnerA a).isSome = (M₂.partnerA a).isSome) (a : α) :
    ((lastValA M₁ a : Int) : Rat) = valuePALast G (FracMatching.halfInt M₁ M₂) a := by
  unfold valuePALast lastValA
  rw [manEval_halfInt]
  cases h1 : M₁.partnerA a with
  | none =>
      have h2s : (M₂.partnerA a).isSome = false := by rw [← hfullA a, h1]; rfl
      cases h2 : M₂.partnerA a with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, G.voteA_self,
            Rat.intCast_zero, Rat.add_zero, Rat.div_def, Rat.zero_mul]
      | some _ => rw [h2] at h2s; cases h2s
  | some b₁ =>
      have h2s : (M₂.partnerA a).isSome = true := by rw [← hfullA a, h1]; rfl
      cases h2 : M₂.partnerA a with
      | none => rw [h2] at h2s; cases h2s
      | some b₂ =>
          simp only [Option.isSome_some, ↓reduceIte, MarriageInstance.voteA,
            Rat.intCast_neg, Rat.intCast_one, Rat.div_def]
          rw [show (-1 : Rat) + -1 = -(1 + 1) from by rw [Rat.neg_add],
            bf_rat_one_add_one, Rat.neg_mul, bf_rat_two_mul_half]

/-- Last-resort value `valuePBLast` on `halfInt M₁ M₂` matches `lastValB M₁ b`. -/
theorem lastValB_eq_valuePBLast {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G}
    (hfullB : ∀ b, (M₁.partnerB b).isSome = (M₂.partnerB b).isSome) (b : β) :
    ((lastValB M₁ b : Int) : Rat) = valuePBLast G (FracMatching.halfInt M₁ M₂) b := by
  unfold valuePBLast lastValB
  rw [bf_halfInt_op, ← voteA_op_eq_voteB G]
  exact lastValA_eq_valuePALast (G := G.op) (M₁ := M₁.op) (M₂ := M₂.op) hfullB b

/-- Integer weight `w_p(M)` of matching `M` in the dual objective `G̃_p` (`w_p(M) = -Δ(p, M)`). -/
def intMatchWeight {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ M : Matching G) : Int :=
  intListSum G.allA (fun a => match M.partnerA a with
    | none => lastValA M₁ a
    | some b => intValueP G M₁ M₂ a b) +
  intListSum G.allB (fun b => match M.partnerB b with
    | none => lastValB M₁ b
    | some _ => 0)

/-- Twice `intMatchWeight` equals `-(Δ(M₁, M) + Δ(M₂, M))`. -/
theorem two_mul_intMatchWeight {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G}
    (hfullA : ∀ a, (M₁.partnerA a).isSome = (M₂.partnerA a).isSome)
    (hfullB : ∀ b, (M₁.partnerB b).isSome = (M₂.partnerB b).isSome)
    (M : Matching G) :
    2 * intMatchWeight G M₁ M₂ M = -(matchingDelta G M₁ M + matchingDelta G M₂ M) := by
  unfold intMatchWeight
  rw [Int.mul_add, intListSum_mul_left, intListSum_mul_left]
  let wB : β → Int := fun b => match M.partnerB b with
    | none => 2 * lastValB M₁ b
    | some a => G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b)
  have hwB_eq : intListSum G.allB wB =
      -(intListSum G.allB (fun b => G.voteB b (M₁.partnerB b) (M.partnerB b)) +
        intListSum G.allB (fun b => G.voteB b (M₂.partnerB b) (M.partnerB b))) := by
    rw [← intListSum_add, ← intListSum_neg]
    refine intListSum_congr fun b _ => ?_
    cases hb : M.partnerB b with
    | none =>
        simp only [wB, hb, lastValB]
        cases h1 : M₁.partnerB b with
        | none =>
            have h2s : (M₂.partnerB b).isSome = false := by rw [← hfullB b, h1]; rfl
            cases h2 : M₂.partnerB b with
            | none => simp [MarriageInstance.voteB]
            | some _ => rw [h2] at h2s; cases h2s
        | some _ =>
            have h2s : (M₂.partnerB b).isSome = true := by rw [← hfullB b, h1]; rfl
            cases h2 : M₂.partnerB b with
            | none => rw [h2] at h2s; cases h2s
            | some _ => simp [MarriageInstance.voteB]
    | some a =>
        simp only [wB, hb, Int.neg_add]
        rw [G.voteB_antisymm b (M₁.partnerB b) (some a),
          G.voteB_antisymm b (M₂.partnerB b) (some a), Int.neg_neg, Int.neg_neg]
  have hA_split : intListSum G.allA (fun a => 2 * match M.partnerA a with
      | none => lastValA M₁ a | some b => intValueP G M₁ M₂ a b) =
      -(intListSum G.allA (fun a => G.voteA a (M₁.partnerA a) (M.partnerA a)) +
        intListSum G.allA (fun a => G.voteA a (M₂.partnerA a) (M.partnerA a))) +
      intListSum G.allB (fun b => match M.partnerB b with
        | none => 0
        | some a => G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b)) := by
    have hswap : intListSum G.allA (fun a => match M.partnerA a with
          | none => 0
          | some b => G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b)) =
        intListSum G.allB (fun b => match M.partnerB b with
          | none => 0
          | some a => G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b)) := by
      have h1 : intListSum G.allA (fun a => match M.partnerA a with
            | none => 0
            | some b => G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b)) =
          intListSum G.allA (fun a => intListSum G.allB (fun b => if M.partnerA a = some b then
            G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b) else 0)) := by
        refine intListSum_congr fun a _ => ?_
        cases ha : M.partnerA a with
        | none => exact (intListSum_eq_zero_of_forall fun b _ => by simp).symm
        | some b₀ =>
            rw [intListSum_eq_single G.nodupB (G.memB b₀)]
            · simp
            · intro b _ hne; simp [Ne.symm hne]
      have h2 : intListSum G.allB (fun b => match M.partnerB b with
            | none => 0
            | some a => G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b)) =
          intListSum G.allB (fun b => intListSum G.allA (fun a => if M.partnerA a = some b then
            G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b) else 0)) := by
        refine intListSum_congr fun b _ => ?_
        cases hb : M.partnerB b with
        | none =>
            exact (intListSum_eq_zero_of_forall fun a _ => by
              by_cases h : M.partnerA a = some b
              · have hs := (M.symm a b).mp h; rw [hb] at hs; cases hs
              · simp [h]).symm
        | some a₀ =>
            have ha₀ := (M.symm a₀ b).mpr hb
            rw [intListSum_eq_single G.nodupA (G.memA a₀)]
            · simp [ha₀]
            · intro a _ hne
              by_cases h : M.partnerA a = some b
              · have hs := (M.symm a b).mp h; rw [hb] at hs; cases hs; exact absurd rfl hne
              · simp [h]
      rw [h1, h2, intListSum_swap]
    rw [← hswap, ← intListSum_add, ← intListSum_neg, ← intListSum_add]
    refine intListSum_congr fun a _ => ?_
    cases ha : M.partnerA a with
    | none =>
        simp only [Int.add_zero, Int.neg_add, lastValA]
        cases h1 : M₁.partnerA a with
        | none =>
            have h2s : (M₂.partnerA a).isSome = false := by rw [← hfullA a, h1]; rfl
            cases h2 : M₂.partnerA a with
            | none => simp [MarriageInstance.voteA]
            | some _ => rw [h2] at h2s; cases h2s
        | some _ =>
            have h2s : (M₂.partnerA a).isSome = true := by rw [← hfullA a, h1]; rfl
            cases h2 : M₂.partnerA a with
            | none => rw [h2] at h2s; cases h2s
            | some _ => simp [MarriageInstance.voteA]
    | some b =>
        rw [two_mul_intValueP hfullA hfullB (M.adj a b ha)]
        unfold rawVoteSum
        rw [Int.neg_add, G.voteA_antisymm a (M₁.partnerA a) (some b),
          G.voteA_antisymm a (M₂.partnerA a) (some b), Int.neg_neg, Int.neg_neg]
  rw [hA_split, Int.add_assoc, ← intListSum_add G.allB]
  have hBsum : intListSum G.allB (fun b =>
      (match M.partnerB b with
        | none => 0
        | some a => G.voteB b (some a) (M₁.partnerB b) + G.voteB b (some a) (M₂.partnerB b)) +
      2 * match M.partnerB b with | none => lastValB M₁ b | some _ => 0) = intListSum G.allB wB := by
    refine intListSum_congr fun b _ => ?_
    cases hb : M.partnerB b with
    | none => simp only [wB, hb]; rw [Int.zero_add]
    | some a => simp only [wB, hb]; rw [Int.mul_zero, Int.add_zero]
  rw [hBsum, hwB_eq]
  unfold matchingDelta
  rw [Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add]
  have had4 : ∀ x₁ x₂ x₃ x₄ : Int, (x₁ + x₂) + (x₃ + x₄) = (x₁ + x₃) + (x₂ + x₄) :=
    fun x₁ x₂ x₃ x₄ => by
      rw [Int.add_assoc, ← Int.add_assoc x₂ x₃ x₄, Int.add_comm x₂ x₃,
        Int.add_assoc x₃ x₂ x₄, ← Int.add_assoc]
  exact had4 _ _ _ _

/-- For a full popular half-integral matching `(M₁, M₂)`, `w_p(M) ≤ 0` for all `M`, and
`w_p(M₁) = w_p(M₂) = 0`. -/
theorem intMatchWeight_popular_props {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    (∀ M : Matching G, intMatchWeight G p.M₁ p.M₂ M ≤ 0) ∧
    intMatchWeight G p.M₁ p.M₂ p.M₁ = 0 ∧
    intMatchWeight G p.M₁ p.M₂ p.M₂ = 0 := by
  have hle : ∀ M : Matching G, intMatchWeight G p.M₁ p.M₂ M ≤ 0 := fun M => by
    have h2 := two_mul_intMatchWeight p.fullA p.fullB M
    have hpop := p.popular M
    exact Int.not_lt.mp fun hgt => by
      have hm := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr hgt) (by decide : (0 : Int) ≤ 2)
      rw [Int.zero_add] at hm
      rw [h2] at hm
      have hneg := Int.neg_le_neg hpop
      rw [Int.neg_zero] at hneg
      exact Int.not_le.mpr (Int.lt_of_lt_of_le (by decide) hm) hneg
  have hself : ∀ M : Matching G, matchingDelta G M M = 0 := fun M => by
    unfold matchingDelta
    rw [intListSum_eq_zero_of_forall (fun a _ => G.voteA_self a _),
      intListSum_eq_zero_of_forall (fun b _ => G.voteB_self b _), Int.add_zero]
  have hp1 := p.popular p.M₁
  have hp2 := p.popular p.M₂
  rw [hself p.M₁, Int.zero_add, matchingDelta_antisymm G p.M₂ p.M₁] at hp1
  rw [hself p.M₂, Int.add_zero] at hp2
  have h12 : matchingDelta G p.M₁ p.M₂ = 0 :=
    Int.le_antisymm (Int.neg_nonneg.mp hp1) hp2
  have h21 : matchingDelta G p.M₂ p.M₁ = 0 := by
    rw [matchingDelta_antisymm, h12]; rfl
  have hz : ∀ M : Matching G, matchingDelta G p.M₁ M + matchingDelta G p.M₂ M = 0 →
      intMatchWeight G p.M₁ p.M₂ M = 0 := fun M hsum => by
    have h2 := two_mul_intMatchWeight p.fullA p.fullB M
    rw [hsum, Int.neg_zero] at h2
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h2
  refine ⟨hle, hz p.M₁ ?_, hz p.M₂ ?_⟩
  · rw [hself p.M₁, h21, Int.add_zero]
  · rw [h12, hself p.M₂, Int.zero_add]

/-! ## Section 2: Zero-Black-Box `Int` Bellman–Ford Dual, `Claim 4`, & `Lemma 3` -/

private theorem bf_intListSum_sub {γ : Type} (l : List γ) (f g : γ → Int) :
    intListSum l (fun x => f x - g x) = intListSum l f - intListSum l g := by
  have h1 : intListSum l (fun x => f x - g x) = intListSum l (fun x => f x + -g x) :=
    intListSum_congr fun _ _ => Int.sub_eq_add_neg
  rw [h1, intListSum_add, intListSum_neg]; rfl

/-- Vertex type of the residual digraph `D(M₁, value_p)`: `none` is the auxiliary root `r`,
`some (Sum.inl a)` is man `a`, and `some (Sum.inr b)` is woman `b`. -/
abbrev BFVert (α β : Type) := Option (Sum α β)

/-- Exhaustive duplicate-free list of all vertices in `D(M₁, value_p)`. -/
def allBFVerts {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : List (BFVert α β) :=
  none :: (G.allA.map (fun a => some (Sum.inl a)) ++ G.allB.map (fun b => some (Sum.inr b)))

private theorem bf_nodup_map {γ δ : Type} {f : γ → δ} (hinj : ∀ x y, f x = f y → x = y)
    {l : List γ} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hl ⊢
      refine ⟨fun hm => ?_, ih hl.2⟩
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
      exact hl.1 (hinj y x heq ▸ hy)

/-- `allBFVerts G` has no duplicate vertices. -/
theorem allBFVerts_nodup {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : (allBFVerts G).Nodup := by
  unfold allBFVerts
  have hA : (G.allA.map (fun a : α => (some (Sum.inl a) : BFVert α β))).Nodup :=
    bf_nodup_map (fun x y h => by injection h with h1; injection h1) G.nodupA
  have hB : (G.allB.map (fun b : β => (some (Sum.inr b) : BFVert α β))).Nodup :=
    bf_nodup_map (fun x y h => by injection h with h1; injection h1) G.nodupB
  have hAB : (G.allA.map (fun a : α => (some (Sum.inl a) : BFVert α β)) ++
      G.allB.map (fun b : β => (some (Sum.inr b) : BFVert α β))).Nodup := by
    refine List.nodup_append.mpr ⟨hA, hB, fun v hv1 w hv2 => ?_⟩
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hv1
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hv2
    intro heq
    rw [← ha, ← hb] at heq
    cases heq
  refine List.nodup_cons.mpr ⟨fun hm => ?_, hAB⟩
  rcases List.mem_append.mp hm with hmA | hmB
  · obtain ⟨a, _, ha⟩ := List.mem_map.mp hmA; cases ha
  · obtain ⟨b, _, hb⟩ := List.mem_map.mp hmB; cases hb

/-- Every vertex belongs to `allBFVerts G`. -/
theorem mem_allBFVerts {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (v : BFVert α β) : v ∈ allBFVerts G := by
  unfold allBFVerts
  cases v with
  | none => exact List.Mem.head _
  | some s =>
      refine List.Mem.tail _ (List.mem_append.mpr ?_)
      cases s with
      | inl a => exact Or.inl (List.mem_map.mpr ⟨a, G.memA a, rfl⟩)
      | inr b => exact Or.inr (List.mem_map.mpr ⟨b, G.memB b, rfl⟩)

/-- Directed arc weight in the Bellman–Ford residual digraph `D(M₁, value_p)`.
Arcs encode `α_a + α_b ≥ intValueP a b`, tightness on `M₁`, and `lastVal` bounds at root `r`. -/
def bfArcCost {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ : Matching G) (u v : BFVert α β) : Option Int :=
  match u, v with
  | some (Sum.inr b), some (Sum.inl a) =>
      if G.hasEdge a b then some (-intValueP G M₁ M₂ a b) else none
  | some (Sum.inl a), some (Sum.inr b) =>
      if M₁.partnerA a = some b then some (intValueP G M₁ M₂ a b) else none
  | none, some (Sum.inl a) => some (-lastValA M₁ a)
  | some (Sum.inl a), none => if M₁.partnerA a = none then some 0 else none
  | some (Sum.inr b), none => some (-lastValB M₁ b)
  | none, some (Sum.inr b) => if M₁.partnerB b = none then some 0 else none
  | _, _ => none

/-- Predicate asserting `u :: vs` is a valid directed walk in `D(M₁, value_p)`. -/
def isWalk {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ : Matching G) : BFVert α β → List (BFVert α β) → Prop
  | _, [] => True
  | u, v :: vs => (bfArcCost G M₁ M₂ u v).isSome = true ∧ isWalk G M₁ M₂ v vs

/-- Terminal vertex of the walk starting at `u` followed by `vs`. -/
def walkEnd {α β : Type} (u : BFVert α β) : List (BFVert α β) → BFVert α β
  | [] => u
  | v :: vs => walkEnd v vs

/-- Total `Int` arc cost along the walk `(u, vs)` in `D(M₁, value_p)`. -/
def walkCost {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ : Matching G) : BFVert α β → List (BFVert α β) → Int
  | _, [] => 0
  | u, v :: vs => (bfArcCost G M₁ M₂ u v).getD 0 + walkCost G M₁ M₂ v vs

/-- Explicit list of directed arc pairs traversed along the walk `(u, vs)`. -/
def walkArcs {α β : Type} : BFVert α β → List (BFVert α β) → List (BFVert α β × BFVert α β)
  | _, [] => []
  | u, v :: vs => (u, v) :: walkArcs v vs

/-- Terminal vertex of concatenated walks `vs₁ ++ vs₂`. -/
theorem walkEnd_append {α β : Type} (u : BFVert α β) (vs₁ vs₂ : List (BFVert α β)) :
    walkEnd u (vs₁ ++ vs₂) = walkEnd (walkEnd u vs₁) vs₂ := by
  induction vs₁ generalizing u with
  | nil => rfl
  | cons v vs ih => exact ih v

/-- Walk validity decomposes across list concatenation `vs₁ ++ vs₂`. -/
theorem isWalk_append {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} (u : BFVert α β)
    (vs₁ vs₂ : List (BFVert α β)) :
    isWalk G M₁ M₂ u (vs₁ ++ vs₂) ↔
      isWalk G M₁ M₂ u vs₁ ∧ isWalk G M₁ M₂ (walkEnd u vs₁) vs₂ := by
  induction vs₁ generalizing u with
  | nil => simp [isWalk, walkEnd]
  | cons v vs ih =>
      simp only [List.cons_append, isWalk, walkEnd]
      rw [ih v, and_assoc]

/-- Walk arc cost adds across list concatenation `vs₁ ++ vs₂`. -/
theorem walkCost_append {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} (u : BFVert α β)
    (vs₁ vs₂ : List (BFVert α β)) :
    walkCost G M₁ M₂ u (vs₁ ++ vs₂) =
      walkCost G M₁ M₂ u vs₁ + walkCost G M₁ M₂ (walkEnd u vs₁) vs₂ := by
  induction vs₁ generalizing u with
  | nil => simp [walkCost, walkEnd]
  | cons v vs ih =>
      simp only [List.cons_append, walkCost, walkEnd]
      rw [ih v, Int.add_assoc]

private theorem bf_walkCost_eq_sum_arcs {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) (u : BFVert α β)
    (vs : List (BFVert α β)) :
    walkCost G M₁ M₂ u vs =
      intListSum (walkArcs u vs) (fun p => (bfArcCost G M₁ M₂ p.1 p.2).getD 0) := by
  induction vs generalizing u with
  | nil => simp [walkCost, walkArcs, intListSum_nil]
  | cons v vs ih =>
      simp only [walkCost, walkArcs, intListSum_cons]
      rw [ih v]

private theorem bf_mem_walkArcs_isSome {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {u : BFVert α β}
    {vs : List (BFVert α β)} (hw : isWalk G M₁ M₂ u vs) {p : BFVert α β × BFVert α β}
    (hp : p ∈ walkArcs u vs) : (bfArcCost G M₁ M₂ p.1 p.2).isSome = true := by
  induction vs generalizing u with
  | nil => cases hp
  | cons v vs ih =>
      simp only [walkArcs, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact hw.1
      · exact ih hw.2 hrest

private theorem bf_walkArcs_map_snd {α β : Type} (u : BFVert α β) (vs : List (BFVert α β)) :
    (walkArcs u vs).map Prod.snd = vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => simp [walkArcs, ih v]

private theorem bf_walkArcs_fst_append_end {α β : Type} (u : BFVert α β)
    (vs : List (BFVert α β)) :
    (walkArcs u vs).map Prod.fst ++ [walkEnd u vs] = u :: vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih =>
      simp only [walkArcs, List.map_cons, List.cons_append, walkEnd]
      exact congrArg (u :: ·) (ih v)

private theorem bf_walkEnd_mem {α β : Type} (u : BFVert α β) (vs : List (BFVert α β))
    (hne : vs ≠ []) : walkEnd u vs ∈ vs := by
  induction vs generalizing u with
  | nil => exact absurd rfl hne
  | cons v vs ih =>
      cases vs with
      | nil => exact List.Mem.head _
      | cons w ws =>
          simp only [walkEnd]
          exact List.Mem.tail _ (ih v (List.cons_ne_nil w ws))

private theorem bf_walkArcs_fst_nodup {α β : Type} [DecidableEq α] [DecidableEq β]
    {u : BFVert α β} {vs : List (BFVert α β)} (hne : vs ≠ []) (hnodup : vs.Nodup)
    (hclosed : walkEnd u vs = u) : ((walkArcs u vs).map Prod.fst).Nodup := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons v vs' =>
      have hsub := bf_walkArcs_fst_append_end u (v :: vs')
      rw [hclosed] at hsub
      simp only [walkArcs, List.map_cons, List.cons_append] at hsub
      have htail : (walkArcs v vs').map Prod.fst ++ [u] = v :: vs' :=
        List.cons.inj hsub |>.2
      rw [← htail] at hnodup
      have hpair := List.nodup_append.mp hnodup
      refine List.nodup_cons.mpr ⟨fun hu => ?_, hpair.1⟩
      exact hpair.2.2 u hu u (List.Mem.head _) rfl

private theorem bf_walkArcs_fst_mem_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {u : BFVert α β} {vs : List (BFVert α β)} (hne : vs ≠ [])
    (hclosed : walkEnd u vs = u) (w : BFVert α β) :
    w ∈ (walkArcs u vs).map Prod.fst ↔ w ∈ vs := by
  have hsub := bf_walkArcs_fst_append_end u vs
  rw [hclosed] at hsub
  constructor
  · intro hw
    have hw2 : w ∈ u :: vs := hsub ▸ List.mem_append.mpr (Or.inl hw)
    rcases List.mem_cons.mp hw2 with hwu | hmem
    · rw [hwu, ← hclosed]; exact bf_walkEnd_mem u vs hne
    · exact hmem
  · intro hw
    by_cases hwu : w = u
    · subst hwu
      cases vs with
      | nil => exact absurd rfl hne
      | cons v vs' => simp [walkArcs]
    · have hw2 : w ∈ (walkArcs u vs).map Prod.fst ++ [u] :=
        hsub.symm ▸ List.Mem.tail _ hw
      rcases List.mem_append.mp hw2 with hl | hr
      · exact hl
      · exact absurd (List.mem_singleton.mp hr) hwu

private def predInArcs {α β : Type} [DecidableEq α] [DecidableEq β]
    (arcs : List (BFVert α β × BFVert α β)) (w : BFVert α β) : Option (BFVert α β) :=
  match arcs with
  | [] => none
  | (x, y) :: rest => if y = w then some x else predInArcs rest w

private def succInArcs {α β : Type} [DecidableEq α] [DecidableEq β]
    (arcs : List (BFVert α β × BFVert α β)) (w : BFVert α β) : Option (BFVert α β) :=
  match arcs with
  | [] => none
  | (x, y) :: rest => if x = w then some y else succInArcs rest w

private theorem bf_predInArcs_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    (arcs : List (BFVert α β × BFVert α β)) (w : BFVert α β) :
    predInArcs arcs w = none ↔ w ∉ arcs.map Prod.snd := by
  induction arcs with
  | nil => simp [predInArcs]
  | cons p rest ih =>
      rcases p with ⟨x, y⟩
      simp only [predInArcs, List.map_cons, List.mem_cons, not_or]
      by_cases hy : y = w
      · subst hy; simp
      · simp [hy, Ne.symm hy, ih]

private theorem bf_succInArcs_none_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    (arcs : List (BFVert α β × BFVert α β)) (w : BFVert α β) :
    succInArcs arcs w = none ↔ w ∉ arcs.map Prod.fst := by
  induction arcs with
  | nil => simp [succInArcs]
  | cons p rest ih =>
      rcases p with ⟨x, y⟩
      simp only [succInArcs, List.map_cons, List.mem_cons, not_or]
      by_cases hx : x = w
      · subst hx; simp
      · simp [hx, Ne.symm hx, ih]

private theorem bf_predInArcs_some_mem {α β : Type} [DecidableEq α] [DecidableEq β]
    (arcs : List (BFVert α β × BFVert α β)) {w x : BFVert α β}
    (h : predInArcs arcs w = some x) : (x, w) ∈ arcs := by
  induction arcs with
  | nil => simp [predInArcs] at h
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [predInArcs] at h
      by_cases hb : b = w
      · subst hb; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact List.Mem.head _
      · simp only [hb, ↓reduceIte] at h; exact List.Mem.tail _ (ih h)

private theorem bf_succInArcs_some_mem {α β : Type} [DecidableEq α] [DecidableEq β]
    (arcs : List (BFVert α β × BFVert α β)) {w y : BFVert α β}
    (h : succInArcs arcs w = some y) : (w, y) ∈ arcs := by
  induction arcs with
  | nil => simp [succInArcs] at h
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [succInArcs] at h
      by_cases ha : a = w
      · subst ha; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact List.Mem.head _
      · simp only [ha, ↓reduceIte] at h; exact List.Mem.tail _ (ih h)

private theorem bf_mem_arcs_predInArcs {α β : Type} [DecidableEq α] [DecidableEq β]
    {arcs : List (BFVert α β × BFVert α β)} (hnodup : (arcs.map Prod.snd).Nodup)
    {x w : BFVert α β} (hm : (x, w) ∈ arcs) : predInArcs arcs w = some x := by
  induction arcs with
  | nil => cases hm
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [predInArcs, List.mem_cons] at hm ⊢
      rcases hm with heq | hrest
      · cases heq; simp
      · have hne : b ≠ w := fun heq => by subst heq; exact hnodup.1 (List.mem_map.mpr ⟨(x, b), hrest, rfl⟩)
        simp only [hne, ↓reduceIte]
        exact ih hnodup.2 hrest

private theorem bf_mem_arcs_succInArcs {α β : Type} [DecidableEq α] [DecidableEq β]
    {arcs : List (BFVert α β × BFVert α β)} (hnodup : (arcs.map Prod.fst).Nodup)
    {w y : BFVert α β} (hm : (w, y) ∈ arcs) : succInArcs arcs w = some y := by
  induction arcs with
  | nil => cases hm
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [succInArcs, List.mem_cons] at hm ⊢
      rcases hm with heq | hrest
      · cases heq; simp
      · have hne : a ≠ w := fun heq => by subst heq; exact hnodup.1 (List.mem_map.mpr ⟨(a, y), hrest, rfl⟩)
        simp only [hne, ↓reduceIte]
        exact ih hnodup.2 hrest

private def flipCycle {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ : Matching G) (u : BFVert α β) (vs : List (BFVert α β))
    (hne : vs ≠ []) (hnodup : vs.Nodup) (hclosed : walkEnd u vs = u)
    (hw : isWalk G M₁ M₂ u vs) : Matching G :=
  let arcs := walkArcs u vs
  have hfst_nd : (arcs.map Prod.fst).Nodup := bf_walkArcs_fst_nodup hne hnodup hclosed
  have hsnd_nd : (arcs.map Prod.snd).Nodup := by rw [bf_walkArcs_map_snd]; exact hnodup
  { partnerA := fun a =>
      match predInArcs arcs (some (Sum.inl a)) with
      | none => M₁.partnerA a
      | some none => none
      | some (some (Sum.inl _)) => M₁.partnerA a
      | some (some (Sum.inr b)) => some b
    partnerB := fun b =>
      match succInArcs arcs (some (Sum.inr b)) with
      | none => M₁.partnerB b
      | some none => none
      | some (some (Sum.inr _)) => M₁.partnerB b
      | some (some (Sum.inl a)) => some a
    adj := fun a b h => by
      cases hp : predInArcs arcs (some (Sum.inl a)) with
      | none => rw [hp] at h; exact M₁.adj a b h
      | some x =>
          rw [hp] at h
          cases x with
          | none => cases h
          | some s =>
              cases s with
              | inl a' =>
                  have hm := bf_predInArcs_some_mem arcs hp
                  have ha := bf_mem_walkArcs_isSome hw hm
                  simp [bfArcCost] at ha
              | inr b' =>
                  simp only [Option.some.injEq] at h; subst h
                  have hm := bf_predInArcs_some_mem arcs hp
                  have ha := bf_mem_walkArcs_isSome hw hm
                  simp only [bfArcCost] at ha
                  split at ha
                  · assumption
                  · simp at ha
    symm := fun a b => by
      constructor
      · intro h
        cases hp : predInArcs arcs (some (Sum.inl a)) with
        | none =>
            rw [hp] at h
            have hb₁ : M₁.partnerB b = some a := (M₁.symm a b).mp h
            cases hs : succInArcs arcs (some (Sum.inr b)) with
            | none => exact hb₁
            | some y =>
                have hm := bf_succInArcs_some_mem arcs hs
                have hcost := bf_mem_walkArcs_isSome hw hm
                cases y with
                | none =>
                    exfalso
                    have hm_fst : some (Sum.inr b) ∈ arcs.map Prod.fst :=
                      List.mem_map.mpr ⟨(_, _), hm, rfl⟩
                    have hmem_vs := (bf_walkArcs_fst_mem_iff hne hclosed _).mp hm_fst
                    rw [← bf_walkArcs_map_snd u vs] at hmem_vs
                    have hnot : predInArcs arcs (some (Sum.inr b)) ≠ none :=
                      fun hno => (bf_predInArcs_none_iff arcs _).mp hno hmem_vs
                    cases hpB : predInArcs arcs (some (Sum.inr b)) with
                    | none => exact hnot hpB
                    | some x =>
                        have hmx := bf_predInArcs_some_mem arcs hpB
                        have hcx := bf_mem_walkArcs_isSome hw hmx
                        cases x with
                        | none =>
                            simp only [bfArcCost] at hcx
                            split at hcx
                            · next hnone => rw [hb₁] at hnone; cases hnone
                            · simp at hcx
                        | some sx =>
                            cases sx with
                            | inr _ => simp [bfArcCost] at hcx
                            | inl a' =>
                                simp only [bfArcCost] at hcx
                                split at hcx
                                · next ha' =>
                                    have hba' := (M₁.symm a' b).mp ha'
                                    rw [hb₁] at hba'
                                    have heq : a' = a := Option.some.inj hba'.symm
                                    rw [heq] at hmx
                                    have hm_fst : some (Sum.inl a) ∈ arcs.map Prod.fst :=
                                      List.mem_map.mpr ⟨(some (Sum.inl a), some (Sum.inr b)), hmx, rfl⟩
                                    have hm_snd : some (Sum.inl a) ∈ arcs.map Prod.snd := by
                                      rw [bf_walkArcs_map_snd]
                                      exact (bf_walkArcs_fst_mem_iff hne hclosed _).mp hm_fst
                                    exact (bf_predInArcs_none_iff arcs _).mp hp hm_snd
                                · simp at hcx
                | some sy =>
                    cases sy with
                    | inr _ => simp [bfArcCost] at hcost
                    | inl a' =>
                        exfalso
                        have hpm := bf_mem_arcs_predInArcs hsnd_nd hm
                        have ha' : a' = a := by
                          have hb_vs : some (Sum.inr b) ∈ arcs.map Prod.snd := by
                            rw [bf_walkArcs_map_snd]
                            exact (bf_walkArcs_fst_mem_iff hne hclosed _).mp
                              (List.mem_map.mpr ⟨(_, _), hm, rfl⟩)
                          cases hpB : predInArcs arcs (some (Sum.inr b)) with
                          | none => exact absurd hb_vs ((bf_predInArcs_none_iff arcs _).mp hpB)
                          | some x =>
                              have hmx := bf_predInArcs_some_mem arcs hpB
                              have hcx := bf_mem_walkArcs_isSome hw hmx
                              cases x with
                              | none =>
                                  simp only [bfArcCost] at hcx
                                  split at hcx
                                  · next hnone => rw [hb₁] at hnone; cases hnone
                                  · simp at hcx
                              | some sx =>
                                  cases sx with
                                  | inr _ => simp [bfArcCost] at hcx
                                  | inl a'' =>
                                      simp only [bfArcCost] at hcx
                                      split at hcx
                                      · next ha'' =>
                                          have hba := (M₁.symm a'' b).mp ha''
                                          rw [hb₁] at hba
                                          have heq : a'' = a := Option.some.inj hba.symm
                                          rw [heq] at hmx
                                          have hm_fst : some (Sum.inl a) ∈ arcs.map Prod.fst :=
                                            List.mem_map.mpr ⟨(some (Sum.inl a), some (Sum.inr b)), hmx, rfl⟩
                                          have hm_snd : some (Sum.inl a) ∈ arcs.map Prod.snd := by
                                            rw [bf_walkArcs_map_snd]
                                            exact (bf_walkArcs_fst_mem_iff hne hclosed _).mp hm_fst
                                          exact absurd hm_snd ((bf_predInArcs_none_iff arcs _).mp hp)
                                      · simp at hcx
                        rw [ha'] at hm
                        have hm_snd : some (Sum.inl a) ∈ arcs.map Prod.snd :=
                          List.mem_map.mpr ⟨(some (Sum.inr b), some (Sum.inl a)), hm, rfl⟩
                        exact (bf_predInArcs_none_iff arcs _).mp hp hm_snd
        | some x =>
            rw [hp] at h
            cases x with
            | none => cases h
            | some sx =>
                cases sx with
                | inl _ =>
                    have hcx := bf_mem_walkArcs_isSome hw (bf_predInArcs_some_mem arcs hp)
                    simp [bfArcCost] at hcx
                | inr b' =>
                    simp only [Option.some.injEq] at h; subst h
                    have hm := bf_predInArcs_some_mem arcs hp
                    have hsucc := bf_mem_arcs_succInArcs hfst_nd hm
                    rw [hsucc]
      · intro h
        cases hs : succInArcs arcs (some (Sum.inr b)) with
        | none =>
            rw [hs] at h
            have ha₁ : M₁.partnerA a = some b := (M₁.symm a b).mpr h
            cases hp : predInArcs arcs (some (Sum.inl a)) with
            | none => exact ha₁
            | some x =>
                exfalso
                have hm := bf_predInArcs_some_mem arcs hp
                have hm_snd : some (Sum.inl a) ∈ arcs.map Prod.snd :=
                  List.mem_map.mpr ⟨(_, _), hm, rfl⟩
                rw [bf_walkArcs_map_snd] at hm_snd
                have hm_fst := (bf_walkArcs_fst_mem_iff hne hclosed _).mpr hm_snd
                cases hsA : succInArcs arcs (some (Sum.inl a)) with
                | none => exact (bf_succInArcs_none_iff arcs _).mp hsA hm_fst
                | some y =>
                    have hmy := bf_succInArcs_some_mem arcs hsA
                    have hcy := bf_mem_walkArcs_isSome hw hmy
                    cases y with
                    | none =>
                        simp only [bfArcCost] at hcy
                        split at hcy
                        · next hnone => rw [ha₁] at hnone; cases hnone
                        · simp at hcy
                    | some sy =>
                        cases sy with
                        | inl _ => simp [bfArcCost] at hcy
                        | inr b' =>
                            simp only [bfArcCost] at hcy
                            split at hcy
                            · next hb' =>
                                have heq : b' = b := (Option.some.inj (ha₁.symm.trans hb')).symm
                                rw [heq] at hmy
                                have hm_snd : some (Sum.inr b) ∈ arcs.map Prod.snd :=
                                  List.mem_map.mpr ⟨(some (Sum.inl a), some (Sum.inr b)), hmy, rfl⟩
                                rw [bf_walkArcs_map_snd] at hm_snd
                                exact (bf_succInArcs_none_iff arcs _).mp hs
                                  ((bf_walkArcs_fst_mem_iff hne hclosed _).mpr hm_snd)
                            · simp at hcy
        | some y =>
            rw [hs] at h
            cases y with
            | none => cases h
            | some sy =>
                cases sy with
                | inr _ =>
                    have hcy := bf_mem_walkArcs_isSome hw (bf_succInArcs_some_mem arcs hs)
                    simp [bfArcCost] at hcy
                | inl a' =>
                    simp only [Option.some.injEq] at h; subst h
                    have hm := bf_succInArcs_some_mem arcs hs
                    have hpred := bf_mem_arcs_predInArcs hsnd_nd hm
                    rw [hpred] }

private def bfValA {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ M : Matching G) (a : α) : Int :=
  match M.partnerA a with
  | none => lastValA M₁ a
  | some b => intValueP G M₁ M₂ a b

private def bfValB {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M : Matching G) (b : β) : Int :=
  match M.partnerB b with
  | none => lastValB M₁ b
  | some _ => 0

private theorem bf_intListSum_fst_single {α β : Type} [DecidableEq α] [DecidableEq β]
    {arcs : List (BFVert α β × BFVert α β)} (hnodup : (arcs.map Prod.fst).Nodup)
    (x₀ : BFVert α β) (c : Int) :
    intListSum arcs (fun p => if p.1 = x₀ then c else 0) =
      if (succInArcs arcs x₀).isSome then c else 0 := by
  induction arcs with
  | nil => simp [succInArcs, intListSum_nil]
  | cons p rest ih =>
      rcases p with ⟨x, y⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [intListSum_cons, succInArcs]
      by_cases hx : x = x₀
      · subst hx
        simp only [↓reduceIte, Option.isSome_some]
        have hzero : intListSum rest (fun q => if q.1 = x then c else 0) = 0 :=
          intListSum_eq_zero_of_forall fun q hq => by
            have hne : q.1 ≠ x := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
            simp [hne]
        rw [hzero, Int.add_zero]
      · simp only [hx, ↓reduceIte, Int.zero_add]
        exact ih hnodup.2

private theorem bf_intListSum_snd_single {α β : Type} [DecidableEq α] [DecidableEq β]
    {arcs : List (BFVert α β × BFVert α β)} (hnodup : (arcs.map Prod.snd).Nodup)
    (y₀ : BFVert α β) (c : Int) :
    intListSum arcs (fun p => if p.2 = y₀ then c else 0) =
      if (predInArcs arcs y₀).isSome then c else 0 := by
  induction arcs with
  | nil => simp [predInArcs, intListSum_nil]
  | cons p rest ih =>
      rcases p with ⟨x, y⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [intListSum_cons, predInArcs]
      by_cases hy : y = y₀
      · subst hy
        simp only [↓reduceIte, Option.isSome_some]
        have hzero : intListSum rest (fun q => if q.2 = y then c else 0) = 0 :=
          intListSum_eq_zero_of_forall fun q hq => by
            have hne : q.2 ≠ y := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
            simp [hne]
        rw [hzero, Int.add_zero]
      · simp only [hy, ↓reduceIte, Int.zero_add]
        exact ih hnodup.2

private theorem bf_intListSum_inr_none {α β : Type} [DecidableEq α] [DecidableEq β]
    {arcs : List (BFVert α β × BFVert α β)} (hnodup : (arcs.map Prod.fst).Nodup)
    (b : β) (c : Int) :
    intListSum arcs (fun q => if q.1 = some (Sum.inr b) ∧ q.2 = none then c else 0) =
      if succInArcs arcs (some (Sum.inr b)) = some none then c else 0 := by
  induction arcs with
  | nil => simp [succInArcs, intListSum_nil]
  | cons q rest ih =>
      rcases q with ⟨x, y⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [intListSum_cons, succInArcs]
      by_cases hx : x = some (Sum.inr b)
      · subst hx
        have hzero : intListSum rest (fun r =>
            if r.1 = some (Sum.inr b) ∧ r.2 = none then c else 0) = 0 :=
          intListSum_eq_zero_of_forall fun r hr => by
            have hne : r.1 ≠ some (Sum.inr b) :=
              fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨r, hr, rfl⟩)
            simp [hne]
        rw [hzero, Int.add_zero]
        cases y <;> simp
      · simp [hx, ih hnodup.2]

/-- Every simple directed cycle in `D(M₁, value_p)` has nonnegative `Int` arc cost. -/
theorem simpleCycle_cost_nonneg {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G)
    {u : BFVert α β} {vs : List (BFVert α β)}
    (hne : vs ≠ []) (hnodup : vs.Nodup) (hclosed : walkEnd u vs = u)
    (hw : isWalk G p.M₁ p.M₂ u vs) :
    0 ≤ walkCost G p.M₁ p.M₂ u vs := by
  let arcs := walkArcs u vs
  let M' := flipCycle G p.M₁ p.M₂ u vs hne hnodup hclosed hw
  have hfst_nd : (arcs.map Prod.fst).Nodup := bf_walkArcs_fst_nodup hne hnodup hclosed
  have hsnd_nd : (arcs.map Prod.snd).Nodup := by rw [bf_walkArcs_map_snd]; exact hnodup
  have hA : intListSum G.allA (fun a => bfValA G p.M₁ p.M₂ p.M₁ a - bfValA G p.M₁ p.M₂ M' a) =
      intListSum arcs (fun q =>
        intListSum G.allA (fun a =>
          (if q.1 = some (Sum.inl a) then bfValA G p.M₁ p.M₂ p.M₁ a else 0) +
          (if q.2 = some (Sum.inl a) then -bfValA G p.M₁ p.M₂ M' a else 0))) := by
    rw [← intListSum_swap]
    refine intListSum_congr fun a _ => ?_
    rw [intListSum_add, bf_intListSum_fst_single hfst_nd, bf_intListSum_snd_single hsnd_nd]
    by_cases hmem : some (Sum.inl a) ∈ vs
    · have hfst : some (Sum.inl a) ∈ arcs.map Prod.fst :=
        (bf_walkArcs_fst_mem_iff hne hclosed _).mpr hmem
      have hsnd : some (Sum.inl a) ∈ arcs.map Prod.snd := by
        rw [bf_walkArcs_map_snd]; exact hmem
      have hs_some : (succInArcs arcs (some (Sum.inl a))).isSome = true := by
        cases hs : succInArcs arcs (some (Sum.inl a)) with
        | none => exact absurd hfst ((bf_succInArcs_none_iff arcs _).mp hs)
        | some _ => rfl
      have hp_some : (predInArcs arcs (some (Sum.inl a))).isSome = true := by
        cases hp : predInArcs arcs (some (Sum.inl a)) with
        | none => exact absurd hsnd ((bf_predInArcs_none_iff arcs _).mp hp)
        | some _ => rfl
      simp [hs_some, hp_some, Int.sub_eq_add_neg]
    · have hnfst : some (Sum.inl a) ∉ arcs.map Prod.fst := fun hf =>
        hmem ((bf_walkArcs_fst_mem_iff hne hclosed _).mp hf)
      have hnsnd : some (Sum.inl a) ∉ arcs.map Prod.snd := by
        rw [bf_walkArcs_map_snd]; exact hmem
      have hs_none : succInArcs arcs (some (Sum.inl a)) = none :=
        (bf_succInArcs_none_iff arcs _).mpr hnfst
      have hp_none : predInArcs arcs (some (Sum.inl a)) = none :=
        (bf_predInArcs_none_iff arcs _).mpr hnsnd
      have hMa : M'.partnerA a = p.M₁.partnerA a := by
        dsimp only [M', flipCycle]; rw [hp_none]
      simp [hs_none, hp_none, bfValA, hMa]
  have hB : intListSum G.allB (fun b => bfValB G p.M₁ p.M₁ b - bfValB G p.M₁ M' b) =
      intListSum arcs (fun q =>
        intListSum G.allB (fun b =>
          if q.1 = some (Sum.inr b) ∧ q.2 = none then -lastValB p.M₁ b else 0)) := by
    rw [← intListSum_swap]
    refine intListSum_congr fun b _ => ?_
    have h1z : bfValB G p.M₁ p.M₁ b = 0 := by
      unfold bfValB lastValB
      cases p.M₁.partnerB b <;> simp
    rw [h1z, Int.zero_sub]
    rw [bf_intListSum_inr_none hfst_nd b (-lastValB p.M₁ b)]
    cases hs : succInArcs arcs (some (Sum.inr b)) with
    | none =>
        have hMb : M'.partnerB b = p.M₁.partnerB b := by
          dsimp only [M', flipCycle]; rw [hs]
        have hMz : bfValB G p.M₁ M' b = 0 := by
          rw [← h1z]; unfold bfValB; rw [hMb]
        simp [hMz]
    | some y =>
        cases y with
        | none =>
            have hMb : M'.partnerB b = none := by
              dsimp only [M', flipCycle]; rw [hs]
            simp [bfValB, hMb]
        | some sy =>
            cases sy with
            | inl a =>
                have hMb : M'.partnerB b = some a := by
                  dsimp only [M', flipCycle]; rw [hs]
                simp [bfValB, hMb]
            | inr _ =>
                have hcy := bf_mem_walkArcs_isSome hw (bf_succInArcs_some_mem arcs hs)
                simp [bfArcCost] at hcy
  have hdiff : intMatchWeight G p.M₁ p.M₂ p.M₁ - intMatchWeight G p.M₁ p.M₂ M' =
      walkCost G p.M₁ p.M₂ u vs := by
    have hwm : intMatchWeight G p.M₁ p.M₂ p.M₁ - intMatchWeight G p.M₁ p.M₂ M' =
        intListSum G.allA (fun a => bfValA G p.M₁ p.M₂ p.M₁ a - bfValA G p.M₁ p.M₂ M' a) +
        intListSum G.allB (fun b => bfValB G p.M₁ p.M₁ b - bfValB G p.M₁ M' b) := by
      unfold intMatchWeight bfValA bfValB
      rw [bf_intListSum_sub, bf_intListSum_sub]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
      ac_rfl
    rw [hwm, hA, hB, ← intListSum_add, bf_walkCost_eq_sum_arcs]
    refine intListSum_congr fun q hq => ?_
    have hq_ok := bf_mem_walkArcs_isSome hw hq
    rcases q with ⟨x, y⟩
    have hsumA1 : ∀ a₀ : α, x = some (Sum.inl a₀) → (∀ a : α, y ≠ some (Sum.inl a)) →
        intListSum G.allA (fun a =>
          (if x = some (Sum.inl a) then bfValA G p.M₁ p.M₂ p.M₁ a else 0) +
          (if y = some (Sum.inl a) then -bfValA G p.M₁ p.M₂ M' a else 0)) =
          bfValA G p.M₁ p.M₂ p.M₁ a₀ := fun a₀ hx hy => by
      subst hx
      rw [intListSum_eq_single G.nodupA (G.memA a₀)]
      · simp [hy a₀]
      · intro a _ hne
        have h1 : (some (Sum.inl a₀) : BFVert α β) ≠ some (Sum.inl a) := fun heq => by
          injection heq with h1; injection h1 with h2; exact hne h2.symm
        simp [h1, hy a]
    have hsumA2 : ∀ a₀ : α, (∀ a : α, x ≠ some (Sum.inl a)) → y = some (Sum.inl a₀) →
        intListSum G.allA (fun a =>
          (if x = some (Sum.inl a) then bfValA G p.M₁ p.M₂ p.M₁ a else 0) +
          (if y = some (Sum.inl a) then -bfValA G p.M₁ p.M₂ M' a else 0)) =
          -bfValA G p.M₁ p.M₂ M' a₀ := fun a₀ hx hy => by
      subst hy
      rw [intListSum_eq_single G.nodupA (G.memA a₀)]
      · simp [hx a₀]
      · intro a _ hne
        have h1 : (some (Sum.inl a₀) : BFVert α β) ≠ some (Sum.inl a) := fun heq => by
          injection heq with h1; injection h1 with h2; exact hne h2.symm
        simp [h1, hx a]
    have hsumA0 : (∀ a : α, x ≠ some (Sum.inl a)) → (∀ a : α, y ≠ some (Sum.inl a)) →
        intListSum G.allA (fun a =>
          (if x = some (Sum.inl a) then bfValA G p.M₁ p.M₂ p.M₁ a else 0) +
          (if y = some (Sum.inl a) then -bfValA G p.M₁ p.M₂ M' a else 0)) = 0 := fun hx hy =>
      intListSum_eq_zero_of_forall fun a _ => by simp [hx a, hy a]
    have hsumB1 : ∀ b₀ : β, x = some (Sum.inr b₀) → y = none →
        intListSum G.allB (fun b =>
          if x = some (Sum.inr b) ∧ y = none then -lastValB p.M₁ b else 0) =
          -lastValB p.M₁ b₀ := fun b₀ hx hy => by
      subst hx; subst hy
      rw [intListSum_eq_single G.nodupB (G.memB b₀)]
      · simp
      · intro b _ hne
        have h1 : (some (Sum.inr b₀) : BFVert α β) ≠ some (Sum.inr b) := fun heq => by
          injection heq with h1; injection h1 with h2; exact hne h2.symm
        simp [h1]
    have hsumB0 : (y ≠ none ∨ ∀ b : β, x ≠ some (Sum.inr b)) →
        intListSum G.allB (fun b =>
          if x = some (Sum.inr b) ∧ y = none then -lastValB p.M₁ b else 0) = 0 := fun h =>
      intListSum_eq_zero_of_forall fun b _ => by
        rcases h with hy | hx
        · simp [hy]
        · simp [hx b]
    cases x with
    | none =>
        cases y with
        | none => simp [bfArcCost] at hq_ok
        | some sy =>
            cases sy with
            | inl a =>
                rw [hsumA2 a (fun _ h => by cases h) rfl, hsumB0 (Or.inr fun _ h => by cases h),
                  Int.add_zero]
                have hpred := bf_mem_arcs_predInArcs hsnd_nd hq
                have hMa : M'.partnerA a = none := by dsimp only [M', flipCycle]; rw [hpred]
                simp [bfValA, hMa, bfArcCost]
            | inr b =>
                rw [hsumA0 (fun _ h => by cases h) (fun _ h => by cases h),
                  hsumB0 (Or.inr fun _ h => by cases h), Int.add_zero]
                simp only [bfArcCost] at hq_ok ⊢
                split at hq_ok
                · next hnone => simp [hnone]
                · simp at hq_ok
    | some sx =>
        cases sx with
        | inl a =>
            cases y with
            | none =>
                rw [hsumA1 a rfl (fun _ h => by cases h), hsumB0 (Or.inr fun _ h => by cases h),
                  Int.add_zero]
                simp only [bfArcCost] at hq_ok ⊢
                split at hq_ok
                · next hnone => simp [bfValA, hnone, lastValA]
                · simp at hq_ok
            | some sy =>
                cases sy with
                | inl _ => simp [bfArcCost] at hq_ok
                | inr b =>
                    rw [hsumA1 a rfl (fun _ h => by cases h),
                      hsumB0 (Or.inl (by simp)), Int.add_zero]
                    simp only [bfArcCost] at hq_ok ⊢
                    split at hq_ok
                    · next hmatch => simp [bfValA, hmatch]
                    · simp at hq_ok
        | inr b =>
            cases y with
            | none =>
                rw [hsumA0 (fun _ h => by cases h) (fun _ h => by cases h),
                  hsumB1 b rfl rfl, Int.zero_add]
                simp [bfArcCost]
            | some sy =>
                cases sy with
                | inr _ => simp [bfArcCost] at hq_ok
                | inl a =>
                    rw [hsumA2 a (fun _ h => by cases h) rfl,
                      hsumB0 (Or.inl (by simp)), Int.add_zero]
                    have hpred := bf_mem_arcs_predInArcs hsnd_nd hq
                    have hMa : M'.partnerA a = some b := by dsimp only [M', flipCycle]; rw [hpred]
                    simp only [bfValA, hMa, bfArcCost] at hq_ok ⊢
                    split at hq_ok
                    · next hadj => simp [hadj]
                    · simp at hq_ok
  have hprops := intMatchWeight_popular_props p
  rw [← hdiff, hprops.2.1, Int.zero_sub]
  exact Int.neg_nonneg.mpr (hprops.1 M')

end PNP.Kavitha16
