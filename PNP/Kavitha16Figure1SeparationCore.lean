/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.Kavitha16PopularMatchingBaseCore
import PNP.Kavitha16PopularMatchingAndDualCore

/-!
# Popular Half-Integral Matchings: `Figure 1` Non-Integrality Separation (`5 × 5`)

This module constructs the `5 × 5` instance of Figure 1 from `Kavitha 2016` (ICALP 2016,
Section 1) in pure Lean 4 without Mathlib, proving:

1. `fig1G`: explicit `MarriageInstance (Fin 5) (Fin 5)` with `a₀..u₂` and `b₀..v₂`.
2. `fig1P`: full popular half-integral matching `(I(M₁) + I(M₂)) / 2` certified by the
   integral dual witness `fig1AlphaA`/`fig1AlphaB`.
3. `fig1M1_not_popular` & `fig1M2_not_popular`: neither constituent integral matching is
   popular (`Δ(M₁, M₁') = -1` and `Δ(M₂, M₂') = -1`).
4. `fig1_not_in_integral_hull`: `fig1P` does not lie in the convex hull of popular
   integral matchings of `fig1G`.
-/

set_option autoImplicit false

namespace PNP.Kavitha16

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

private theorem fig1_all5_nodup : (List.finRange 5).Nodup := List.nodup_finRange 5
private theorem fig1_mem5 (x : Fin 5) : x ∈ List.finRange 5 := List.mem_finRange x

private theorem fin5_all {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ x : Fin 5, P x :=
  fun ⟨x, hx⟩ => match x with
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4
  | _ + 5 => absurd hx (by omega)

private theorem fin5_all2 {P : Fin 5 → Fin 5 → Prop}
    (h : ∀ a : Fin 5, ∀ b : Fin 5, P a b) : ∀ a b : Fin 5, P a b := h

/-- Preference list for men `{a₀, a₁, a₂, u₁, u₂}` (encoded as `Fin 5`) in Figure 1. -/
def fig1PrefA : Fin 5 → List (Fin 5)
  | 0 => [3]
  | 1 => [1, 3]
  | 2 => [1, 2]
  | 3 => [3, 4, 0]
  | 4 => [4, 2, 3]

/-- Preference list for women `{b₀, b₁, b₂, v₁, v₂}` (encoded as `Fin 5`) in Figure 1. -/
def fig1PrefB : Fin 5 → List (Fin 5)
  | 0 => [3]
  | 1 => [2, 1]
  | 2 => [2, 4]
  | 3 => [4, 1, 3, 0]
  | 4 => [3, 4]

/-- The `5 × 5` marriage instance of Figure 1 (`Kavitha 2016`). -/
def fig1G : MarriageInstance (Fin 5) (Fin 5) where
  allA := List.finRange 5
  nodupA := fig1_all5_nodup
  memA := fig1_mem5
  allB := List.finRange 5
  nodupB := fig1_all5_nodup
  memB := fig1_mem5
  prefA := fig1PrefA
  prefA_nodup := fin5_all (by decide) (by decide) (by decide) (by decide) (by decide)
  prefB := fig1PrefB
  prefB_nodup := fin5_all (by decide) (by decide) (by decide) (by decide) (by decide)
  edge_symm := fin5_all
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))

private def fig1M1A : Fin 5 → Option (Fin 5)
  | 0 => none | 1 => some 1 | 2 => some 2 | 3 => some 3 | 4 => some 4

private def fig1M1B : Fin 5 → Option (Fin 5)
  | 0 => none | 1 => some 1 | 2 => some 2 | 3 => some 3 | 4 => some 4

/-- First constituent matching `M₁ = {(a₁, b₁), (a₂, b₂), (u₁, v₁), (u₂, v₂)}` of Figure 1. -/
def fig1M1 : Matching fig1G where
  partnerA := fig1M1A
  partnerB := fig1M1B
  adj := fin5_all
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
  symm := fin5_all
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))

private def fig1M2A : Fin 5 → Option (Fin 5)
  | 0 => none | 1 => some 1 | 2 => some 2 | 3 => some 4 | 4 => some 3

private def fig1M2B : Fin 5 → Option (Fin 5)
  | 0 => none | 1 => some 1 | 2 => some 2 | 3 => some 4 | 4 => some 3

/-- Second constituent matching `M₂ = {(a₁, b₁), (a₂, b₂), (u₁, v₂), (u₂, v₁)}` of Figure 1. -/
def fig1M2 : Matching fig1G where
  partnerA := fig1M2A
  partnerB := fig1M2B
  adj := fin5_all
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
  symm := fin5_all
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Dual witness values on men `{a₀, a₁, a₂, u₁, u₂}` for Figure 1: `(0, -1, 1, 0, 0)`. -/
def fig1AlphaA : Fin 5 → Int
  | 0 => 0 | 1 => -1 | 2 => 1 | 3 => 0 | 4 => 0

/-- Dual witness values on women `{b₀, b₁, b₂, v₁, v₂}` for Figure 1: `(0, 1, -1, 0, 0)`. -/
def fig1AlphaB : Fin 5 → Int
  | 0 => 0 | 1 => 1 | 2 => -1 | 3 => 0 | 4 => 0

private theorem fig1_fullA : ∀ a, (fig1M1.partnerA a).isSome = (fig1M2.partnerA a).isSome :=
  fin5_all rfl rfl rfl rfl rfl

private theorem fig1_fullB : ∀ b, (fig1M1.partnerB b).isSome = (fig1M2.partnerB b).isSome :=
  fin5_all rfl rfl rfl rfl rfl

/-- Explicit `IsPopWitness` certificate proving `(I(fig1M1) + I(fig1M2)) / 2` is popular. -/
theorem fig1_witness :
    IsPopWitness fig1G (FracMatching.halfInt fig1M1 fig1M2)
      (fun a => ((fig1AlphaA a : Int) : Rat))
      (fun b => ((fig1AlphaB b : Int) : Rat)) where
  sum_zero := by
    rw [← ratListSum_intCast, ← ratListSum_intCast, ← Rat.intCast_add]
    have hs : intListSum fig1G.allA fig1AlphaA + intListSum fig1G.allB fig1AlphaB = 0 := by decide
    rw [hs]; rfl
  edge_ineq := fun a b hadj => by
    rw [← intValueP_eq_valueP fig1_fullA fig1_fullB hadj, ← Rat.intCast_add, rat_intCast_le_iff]
    revert a b hadj
    exact fin5_all
      (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
  lastA_ineq := fun a => by
    rw [← lastValA_eq_valuePALast fig1_fullA a, rat_intCast_le_iff]
    revert a
    exact fin5_all (by decide) (by decide) (by decide) (by decide) (by decide)
  lastB_ineq := fun b => by
    rw [← lastValB_eq_valuePBLast fig1_fullB b, rat_intCast_le_iff]
    revert b
    exact fin5_all (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem fig1_rat_two_mul_half_cancel (z : Int) :
    (0 : Rat) ≤ ((z : Int) : Rat) / 2 → 0 ≤ z := by
  intro h
  rw [Rat.div_def] at h
  have h2 := Rat.mul_le_mul_of_nonneg_left h (by decide : (0 : Rat) ≤ 2)
  have hmul : (2 : Rat) * (((z : Int) : Rat) * (2 : Rat)⁻¹) = ((z : Int) : Rat) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat) ((z : Int) : Rat), Rat.mul_assoc,
      Rat.mul_inv_cancel 2 (fun he => by have := congrArg Rat.num he; simp [Rat.num_ofNat] at this),
      Rat.mul_one]
  rw [Rat.mul_zero, hmul] at h2
  exact (rat_intCast_nonneg_iff _).mp h2

/-- Full popular half-integral matching `p = (I(M₁) + I(M₂)) / 2` in Figure 1. -/
def fig1P : FullHalfIntMatching fig1G where
  M₁ := fig1M1
  M₂ := fig1M2
  fullA := fig1_fullA
  fullB := fig1_fullB
  popular := fun M => by
    have hp := popWitness_implies_popular fig1_witness M
    rw [fracDelta_halfInt] at hp
    exact fig1_rat_two_mul_half_cancel _ hp

private def fig1M1'A : Fin 5 → Option (Fin 5)
  | 0 => none | 1 => some 3 | 2 => some 1 | 3 => some 0 | 4 => some 4

private def fig1M1'B : Fin 5 → Option (Fin 5)
  | 0 => some 3 | 1 => some 2 | 2 => none | 3 => some 1 | 4 => some 4

/-- Popularity-refuting challenger `M₁' = {(u₁, b₀), (a₁, v₁), (a₂, b₁), (u₂, v₂)}` for `M₁`. -/
def fig1M1' : Matching fig1G where
  partnerA := fig1M1'A
  partnerB := fig1M1'B
  adj := fin5_all
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
  symm := fin5_all
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))

private def fig1M2'A : Fin 5 → Option (Fin 5)
  | 0 => some 3 | 1 => none | 2 => some 1 | 3 => some 4 | 4 => some 2

private def fig1M2'B : Fin 5 → Option (Fin 5)
  | 0 => none | 1 => some 2 | 2 => some 4 | 3 => some 0 | 4 => some 3

/-- Popularity-refuting challenger `M₂' = {(a₀, v₁), (u₂, b₂), (a₂, b₁), (u₁, v₂)}` for `M₂`. -/
def fig1M2' : Matching fig1G where
  partnerA := fig1M2'A
  partnerB := fig1M2'B
  adj := fin5_all
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
  symm := fin5_all
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))
    (fin5_all (by decide) (by decide) (by decide) (by decide) (by decide))

/-- `fig1M1` is not popular (`Δ(fig1M1, fig1M1') = -1 < 0`). -/
theorem fig1M1_not_popular : ¬ IsPopularMatching fig1G fig1M1 := by
  intro h
  have h1 := h fig1M1'
  have hval : matchingDelta fig1G fig1M1 fig1M1' = -1 := by decide
  rw [hval] at h1
  omega

/-- `fig1M2` is not popular (`Δ(fig1M2, fig1M2') = -1 < 0`). -/
theorem fig1M2_not_popular : ¬ IsPopularMatching fig1G fig1M2 := by
  intro h
  have h2 := h fig1M2'
  have hval : matchingDelta fig1G fig1M2 fig1M2' = -1 := by decide
  rw [hval] at h2
  omega

private theorem fig1_ratListSum_eq_zero_of_nonneg {γ : Type} {l : List γ} {f : γ → Rat}
    (hnn : ∀ x ∈ l, 0 ≤ f x) (hsum : ratListSum l f = 0) : ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
      simp only [ratListSum_cons] at hsum
      have ha : 0 ≤ f a := hnn a (List.Mem.head _)
      have hr : 0 ≤ ratListSum rest f := ratListSum_nonneg fun x hx => hnn x (List.Mem.tail _ hx)
      have hle_zero : f a ≤ 0 := by
        have h1 := (Rat.add_le_add_left (c := f a)).mpr hr
        rw [Rat.add_zero, hsum] at h1
        exact h1
      have ha0 : f a = 0 := Rat.le_antisymm hle_zero ha
      rw [ha0, Rat.zero_add] at hsum
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ha0
      · exact ih (fun y hy => hnn y (List.Mem.tail _ hy)) hsum x hrest

private theorem fig1_rat_half_add_half : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
  rw [← Rat.one_mul (2⁻¹ : Rat), ← Rat.add_mul,
    show (1 : Rat) + 1 = 2 from by rw [← Rat.intCast_one, ← Rat.intCast_add]; rfl,
    Rat.mul_inv_cancel 2 (fun he => by have := congrArg Rat.num he; simp [Rat.num_ofNat] at this)]

private theorem fig1_edge_zero : ∀ b : Fin 5, fig1G.hasEdge 0 b = true → b = 3 :=
  fin5_all (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem fig1_ratListSum_neg {γ : Type} (l : List γ) (f : γ → Rat) :
    ratListSum l (fun x => -f x) = -ratListSum l f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [ratListSum_cons, Rat.neg_add, ih]

/-- **Figure 1 Separation (`Kavitha 2016`):** `fig1P` is a full popular half-integral matching
that cannot be written as any convex combination of popular integral matchings of `fig1G`. -/
theorem fig1_not_in_integral_hull (ms : List (Rat × Matching fig1G))
    (hpos : ∀ e ∈ ms, 0 < e.1) (hsum1 : ratListSum ms Prod.fst = 1)
    (hpop : ∀ e ∈ ms, IsPopularMatching fig1G e.2)
    (hconv : ∀ a b : Fin 5,
      ratListSum ms (fun e => e.1 * (FracMatching.ofMatching e.2).x a b) = fig1P.toFrac.x a b) :
    False := by
  have hne : ms ≠ [] := fun hnil => by
    rw [hnil, ratListSum_nil] at hsum1
    have hn := congrArg Rat.num hsum1; simp [Rat.num_ofNat] at hn
  cases ms with
  | nil => exact absurd rfl hne
  | cons e₀ rest =>
      rcases e₀ with ⟨w₀, M₀⟩
      have hw0_pos : 0 < w₀ := hpos (w₀, M₀) (List.Mem.head _)
      have hw0_ne : w₀ ≠ 0 := Rat.ne_of_gt hw0_pos
      have hm0_pop : IsPopularMatching fig1G M₀ := hpop (w₀, M₀) (List.Mem.head _)
      have hzero_edge : ∀ a b : Fin 5, fig1P.toFrac.x a b = 0 →
          (FracMatching.ofMatching M₀).x a b = 0 := fun a b hpx => by
        have hc := hconv a b
        rw [hpx] at hc
        have hnn : ∀ e ∈ (w₀, M₀) :: rest, 0 ≤ e.1 * (FracMatching.ofMatching e.2).x a b :=
          fun e he =>
            Rat.mul_nonneg (Rat.le_of_lt (hpos e he)) ((FracMatching.ofMatching e.2).nonneg a b)
        have he0 := fig1_ratListSum_eq_zero_of_nonneg hnn hc (w₀, M₀) (List.Mem.head _)
        rcases (Rat.mul_eq_zero.mp he0) with hz | hx
        · exact absurd hz hw0_ne
        · exact hx
      have hone_edge : ∀ a b : Fin 5, fig1P.toFrac.x a b = 1 → M₀.partnerA a = some b := by
        intro a b hpx
        have hdiff : ratListSum ((w₀, M₀) :: rest)
            (fun e => e.1 * (1 - (FracMatching.ofMatching e.2).x a b)) = 0 := by
          have h1 : ratListSum ((w₀, M₀) :: rest)
              (fun e => e.1 * (1 - (FracMatching.ofMatching e.2).x a b)) =
              ratListSum ((w₀, M₀) :: rest)
                (fun e => e.1 + -(e.1 * (FracMatching.ofMatching e.2).x a b)) :=
            ratListSum_congr fun e _ => by
              rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_one, Rat.mul_neg]
          rw [h1, ratListSum_add, fig1_ratListSum_neg, hsum1, hconv a b, hpx, Rat.add_neg_cancel]
        have hnn : ∀ e ∈ (w₀, M₀) :: rest, 0 ≤ e.1 * (1 - (FracMatching.ofMatching e.2).x a b) :=
          fun e he => by
            refine Rat.mul_nonneg (Rat.le_of_lt (hpos e he)) ?_
            refine (Rat.le_iff_sub_nonneg _ _).mp ?_
            dsimp only [FracMatching.ofMatching]
            by_cases h : e.2.partnerA a = some b <;> simp [h, (by decide : (0 : Rat) ≤ 1)]
        have he0 := fig1_ratListSum_eq_zero_of_nonneg hnn hdiff (w₀, M₀) (List.Mem.head _)
        rcases (Rat.mul_eq_zero.mp he0) with hz | hx
        · exact absurd hz hw0_ne
        · dsimp only [FracMatching.ofMatching] at hx
          by_cases h : M₀.partnerA a = some b
          · exact h
          · simp only [h, ↓reduceIte, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at hx
            exact absurd hx (by intro hc; have := congrArg Rat.num hc; simp [Rat.num_ofNat] at this)
      have hp_03 : fig1P.toFrac.x 0 3 = 0 := by
        change ((0 : Rat) + 0) / 2 = 0
        rw [Rat.add_zero, Rat.div_def, Rat.zero_mul]
      have hp_11 : fig1P.toFrac.x 1 1 = 1 := by
        change ((1 : Rat) + 1) / 2 = 1
        rw [show (1 : Rat) + 1 = 2 from by rw [← Rat.intCast_one, ← Rat.intCast_add]; rfl,
          Rat.div_def, Rat.mul_inv_cancel 2
            (fun he => by have := congrArg Rat.num he; simp [Rat.num_ofNat] at this)]
      have hp_22 : fig1P.toFrac.x 2 2 = 1 := by
        change ((1 : Rat) + 1) / 2 = 1
        rw [show (1 : Rat) + 1 = 2 from by rw [← Rat.intCast_one, ← Rat.intCast_add]; rfl,
          Rat.div_def, Rat.mul_inv_cancel 2
            (fun he => by have := congrArg Rat.num he; simp [Rat.num_ofNat] at this)]
      have hm0_1 := hone_edge 1 1 hp_11
      have hm0_2 := hone_edge 2 2 hp_22
      have hm0_0 : M₀.partnerA 0 = none := by
        cases h0 : M₀.partnerA 0 with
        | none => rfl
        | some b =>
            have hadj := M₀.adj 0 b h0
            have hb3 : b = 3 := fig1_edge_zero b hadj
            subst hb3
            have hx0 := hzero_edge 0 3 hp_03
            simp [FracMatching.ofMatching, h0] at hx0
      have hp_3sum : fig1P.toFrac.x 3 3 + fig1P.toFrac.x 3 4 = 1 := by
        change ((1 : Rat) + 0) / 2 + ((0 : Rat) + 1) / 2 = 1
        simp only [Rat.add_zero, Rat.zero_add, Rat.div_def, Rat.one_mul, fig1_rat_half_add_half]
      have hp_4sum : fig1P.toFrac.x 4 3 + fig1P.toFrac.x 4 4 = 1 := by
        change ((0 : Rat) + 1) / 2 + ((1 : Rat) + 0) / 2 = 1
        simp only [Rat.add_zero, Rat.zero_add, Rat.div_def, Rat.one_mul, fig1_rat_half_add_half]
      have hpair_full : ∀ a : Fin 5, fig1P.toFrac.x a 3 + fig1P.toFrac.x a 4 = 1 →
          M₀.partnerA a = some 3 ∨ M₀.partnerA a = some 4 := fun a hsum => by
        have hdiff : ratListSum ((w₀, M₀) :: rest)
            (fun e => e.1 * (1 - ((FracMatching.ofMatching e.2).x a 3 +
              (FracMatching.ofMatching e.2).x a 4))) = 0 := by
          have h1 : ratListSum ((w₀, M₀) :: rest)
              (fun e => e.1 * (1 - ((FracMatching.ofMatching e.2).x a 3 +
                (FracMatching.ofMatching e.2).x a 4))) =
              ratListSum ((w₀, M₀) :: rest)
                (fun e => e.1 + -(e.1 * (FracMatching.ofMatching e.2).x a 3 +
                  e.1 * (FracMatching.ofMatching e.2).x a 4)) := by
            refine ratListSum_congr fun e _ => ?_
            rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_one, Rat.mul_neg, Rat.mul_add]
          rw [h1, ratListSum_add, fig1_ratListSum_neg, ratListSum_add,
            hsum1, hconv a 3, hconv a 4, hsum, Rat.add_neg_cancel]
        have hnn : ∀ e ∈ (w₀, M₀) :: rest, 0 ≤ e.1 * (1 - ((FracMatching.ofMatching e.2).x a 3 +
            (FracMatching.ofMatching e.2).x a 4)) := fun e he => by
          refine Rat.mul_nonneg (Rat.le_of_lt (hpos e he)) ?_
          refine (Rat.le_iff_sub_nonneg _ _).mp ?_
          dsimp only [FracMatching.ofMatching]
          cases hpa : e.2.partnerA a with
          | none => simp only [reduceCtorEq, ↓reduceIte, Rat.add_zero]; exact (by decide : (0 : Rat) ≤ 1)
          | some b =>
              by_cases hb3 : b = 3
              · subst hb3; simp [Rat.add_zero]
              · by_cases hb4 : b = 4
                · subst hb4; simp [hb3, Rat.zero_add]
                · simp only [Option.some.injEq, hb3, hb4, ↓reduceIte, Rat.add_zero]
                  exact (by decide : (0 : Rat) ≤ 1)
        have he0 := fig1_ratListSum_eq_zero_of_nonneg hnn hdiff (w₀, M₀) (List.Mem.head _)
        rcases (Rat.mul_eq_zero.mp he0) with hz | hx
        · exact absurd hz hw0_ne
        · dsimp only [FracMatching.ofMatching] at hx
          cases hpa : M₀.partnerA a with
          | none =>
              simp only [hpa, reduceCtorEq, ↓reduceIte, Rat.add_zero,
                Rat.sub_eq_add_neg, Rat.neg_zero] at hx
              exact absurd hx (by intro hc; have := congrArg Rat.num hc; simp [Rat.num_ofNat] at this)
          | some b =>
              by_cases hb3 : b = 3
              · exact Or.inl (congrArg some hb3)
              · by_cases hb4 : b = 4
                · exact Or.inr (congrArg some hb4)
                · simp only [hpa, Option.some.injEq, hb3, hb4, ↓reduceIte,
                    Rat.add_zero, Rat.sub_eq_add_neg, Rat.neg_zero] at hx
                  exact absurd hx
                    (by intro hc; have := congrArg Rat.num hc; simp [Rat.num_ofNat] at this)
      have hm0_3 := hpair_full 3 hp_3sum
      have hm0_4 := hpair_full 4 hp_4sum
      rcases hm0_3 with h33 | h34
      · rcases hm0_4 with h43 | h44
        · have hb1 := (M₀.symm 3 3).mp h33
          have hb2 := (M₀.symm 4 3).mp h43
          rw [hb1] at hb2; cases hb2
        · have heq : M₀ = fig1M1 := Matching.ext_partnerA
            (fin5_all hm0_0 hm0_1 hm0_2 h33 h44)
          rw [heq] at hm0_pop
          exact fig1M1_not_popular hm0_pop
      · rcases hm0_4 with h43 | h44
        · have heq : M₀ = fig1M2 := Matching.ext_partnerA
            (fin5_all hm0_0 hm0_1 hm0_2 h34 h43)
          rw [heq] at hm0_pop
          exact fig1M2_not_popular hm0_pop
        · have hb1 := (M₀.symm 3 4).mp h34
          have hb2 := (M₀.symm 4 4).mp h44
          rw [hb1] at hb2; cases hb2

end PNP.Kavitha16
