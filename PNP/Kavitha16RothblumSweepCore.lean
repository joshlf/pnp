/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.Kavitha16PopularMatchingBaseCore
import PNP.Kavitha16CloneGraphAndSoundnessCore

/-!
# Popular Half-Integral Matchings: Rothblum Polytope & Threshold Sweep

This module formalizes the Rothblum stable matching polytope `P_Rothblum(H)` and its
constructive threshold-sweep integral decomposition (`Rothblum`, `Teo–Sethuraman`) in pure
Lean 4 without Mathlib (`ml = 0`), used for `Kavitha 2016` Section 5 (`Theorem 9`):

1. **Rothblum Stable Polytope & Support Tightness (`Section 1`):** `IsFracStable`, prefix
   sums `prefixPrefA` / `strictPrefB`, quadratic `y^2` sum cancellation, and edge tightness
   `prefixPrefA + strictPrefB = 1` on `y.x l r > 0`.
2. **Threshold-Sweep Integral Decomposition (`Section 2`):** Constructive threshold
   matchings `sweepMatching`, stability at every `t ∈ [0, 1)`, and finite convex
   decomposition `rts_convex_decomp` of any `y ∈ P_Rothblum(H)` into stable matchings.
-/

set_option autoImplicit false

namespace PNP.Kavitha16

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem ratListSum_natCast)

/-! ## Section 1: Rothblum Stable Matching Polytope & Support Tightness -/

/-- Inclusive preference prefix weight `F_l(r) = ∑_{r' ≤_l r} y(l, r')`. -/
def prefixPrefA {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (l : γ) (r : δ) : Rat :=
  ratListSum (H.prefA l)
    (fun r' => if listRank r' (H.prefA l) ≤ listRank r (H.prefA l) then y.x l r' else 0)

/-- Strictly-better preference prefix weight `F^<_l(r) = ∑_{r' <_l r} y(l, r')`. -/
def strictPrefA {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (l : γ) (r : δ) : Rat :=
  ratListSum (H.prefA l)
    (fun r' => if listRank r' (H.prefA l) < listRank r (H.prefA l) then y.x l r' else 0)

/-- Strictly-better preference prefix weight on the right: `G_r(l) = ∑_{l' <_r l} y(l', r)`. -/
def strictPrefB {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (l : γ) (r : δ) : Rat :=
  ratListSum (H.prefB r)
    (fun l' => if listRank l' (H.prefB r) < listRank l (H.prefB r) then y.x l' r else 0)

/-- Inclusive preference prefix weight on the right: `G^≤_r(l) = ∑_{l' ≤_r l} y(l', r)`. -/
def prefixPrefB {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (l : γ) (r : δ) : Rat :=
  ratListSum (H.prefB r)
    (fun l' => if listRank l' (H.prefB r) ≤ listRank l (H.prefB r) then y.x l' r else 0)

/-- Fractional stability constraints (Rothblum polytope of perfect stable matchings
`P_Rothblum(H)`): both sides are saturated to degree `1` and `F_l(r) + G_r(l) ≥ 1` on
every edge `(l, r)`. -/
structure IsFracStable {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) : Prop where
  degA_eq : ∀ l, ratListSum H.allB (fun r => y.x l r) = 1
  degB_eq : ∀ r, ratListSum H.allA (fun l => y.x l r) = 1
  rothblum : ∀ l r, H.hasEdge l r = true → 1 ≤ prefixPrefA H y l r + strictPrefB H y l r

private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := by decide

private theorem ratListSum_eq_zero_of_nonneg {τ : Type}
    {l : List τ} {f : τ → Rat}
    (hnn : ∀ x ∈ l, 0 ≤ f x) (hsum : ratListSum l f = 0) :
    ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
      simp only [ratListSum_cons] at hsum
      have ha_nn : 0 ≤ f a := hnn a List.mem_cons_self
      have hxs_nn : ∀ x ∈ xs, 0 ≤ f x := fun x hx => hnn x (List.mem_cons_of_mem a hx)
      have hxs_sum_nn : 0 ≤ ratListSum xs f := ratListSum_nonneg hxs_nn
      have hadd : f a + 0 ≤ f a + ratListSum xs f := Rat.add_le_add_left.mpr hxs_sum_nn
      rw [Rat.add_zero, hsum] at hadd
      have hfa0 : f a = 0 := Rat.le_antisymm hadd ha_nn
      have hxs0 : ratListSum xs f = 0 := by rw [hfa0, Rat.zero_add] at hsum; exact hsum
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hfa0
      · exact ih hxs_nn hxs0 x hmem

/-- Negate a sum over a list of rational-valued terms. -/
theorem ratListSum_neg {τ : Type} (l : List τ) (f : τ → Rat) :
    ratListSum l (fun x => -f x) = -ratListSum l f := by
  induction l with
  | nil => simp [ratListSum_nil]
  | cons x xs ih => simp [ratListSum_cons, ih, Rat.neg_add]

/-- Subtract two sums over the same list elementwise. -/
theorem ratListSum_sub {τ : Type} (l : List τ) (f g : τ → Rat) :
    ratListSum l (fun x => f x - g x) = ratListSum l f - ratListSum l g := by
  simp only [Rat.sub_eq_add_neg, ratListSum_add, ratListSum_neg]

private theorem mem_split_list {τ : Type} [DecidableEq τ] :
    ∀ {L : List τ} {a : τ}, a ∈ L → ∃ p q : List τ, L = p ++ a :: q
  | [], _, h => by cases h
  | x :: xs, a, h => by
      by_cases hxa : x = a
      · subst hxa; exact ⟨[], xs, rfl⟩
      · obtain ⟨p, q, hpq⟩ := mem_split_list ((List.mem_cons.mp h).resolve_left (Ne.symm hxa))
        exact ⟨x :: p, q, by rw [hpq]; rfl⟩

private theorem ratListSum_nodup_subset_congr {τ : Type} [DecidableEq τ]
    {L₁ L₂ : List τ} (h₁ : L₁.Nodup) (h₂ : L₂.Nodup)
    (hsub : ∀ x, x ∈ L₁ → x ∈ L₂) {g : τ → Rat}
    (hzero : ∀ x ∈ L₂, x ∉ L₁ → g x = 0) :
    ratListSum L₁ g = ratListSum L₂ g := by
  induction L₁ generalizing L₂ with
  | nil =>
      rw [ratListSum_nil, Eq.comm]
      exact ratListSum_eq_zero_of_forall fun x hx => hzero x hx (List.not_mem_nil)
  | cons a as ih =>
      simp only [List.nodup_cons] at h₁
      obtain ⟨p, q, rfl⟩ := mem_split_list (hsub a List.mem_cons_self)
      have hnd_pq : (p ++ q).Nodup := by
        have hperm := List.nodup_append.mp h₂
        simp only [List.nodup_cons] at hperm
        exact List.nodup_append.mpr ⟨hperm.1, hperm.2.1.2, fun x hx y hy =>
          hperm.2.2 x hx y (List.mem_cons_of_mem a hy)⟩
      have hsub' : ∀ x, x ∈ as → x ∈ p ++ q := fun x hx => by
        have hm := List.mem_append.mp (hsub x (List.mem_cons_of_mem a hx))
        rcases hm with hp | hq
        · exact List.mem_append_left _ hp
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact absurd hx h₁.1
          · exact List.mem_append_right _ hq'
      have hzero' : ∀ x ∈ p ++ q, x ∉ as → g x = 0 := fun x hx hna => by
        have hne : x ≠ a := fun h => by
          rw [List.nodup_append] at h₂
          rcases List.mem_append.mp hx with hp | hq
          · exact h₂.2.2 x hp a List.mem_cons_self h
          · have hnd_c := h₂.2.1; simp only [List.nodup_cons] at hnd_c
            exact hnd_c.1 (h ▸ hq)
        have hx2 : x ∈ p ++ a :: q := by
          rcases List.mem_append.mp hx with hp | hq
          · exact List.mem_append_left _ hp
          · exact List.mem_append_right _ (List.mem_cons_of_mem a hq)
        exact hzero x hx2
          (fun hm => by rcases List.mem_cons.mp hm with rfl | has; exact hne rfl; exact hna has)
      calc
        ratListSum (a :: as) g = g a + ratListSum (p ++ q) g := by
          rw [ratListSum_cons, ih h₁.2 hnd_pq hsub' hzero']
        _ = g a + (ratListSum p g + ratListSum q g) := by rw [ratListSum_append]
        _ = ratListSum p g + (g a + ratListSum q g) := by
          rw [← Rat.add_assoc, Rat.add_comm (g a) (ratListSum p g), Rat.add_assoc]
        _ = ratListSum (p ++ a :: q) g := by rw [← ratListSum_cons, ← ratListSum_append]

private theorem ratListSum_prefA_eq_allB {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (l : γ) (f : δ → Rat) :
    ratListSum (H.prefA l) f =
      ratListSum H.allB (fun r => if H.hasEdge l r then f r else 0) := by
  have h1 : ratListSum (H.prefA l) f =
      ratListSum (H.prefA l) (fun r => if H.hasEdge l r then f r else 0) :=
    ratListSum_congr fun r hr => by simp [(H.hasEdge_iff l r).mpr hr]
  rw [h1]
  exact ratListSum_nodup_subset_congr (H.prefA_nodup l) H.nodupB
    (fun r _ => H.memB r) (fun r _ hr => by simp [H.hasEdge_iff, hr])

private theorem ratListSum_prefB_eq_allA {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (r : δ) (f : γ → Rat) :
    ratListSum (H.prefB r) f =
      ratListSum H.allA (fun l => if H.hasEdge l r then f l else 0) := by
  have h1 : ratListSum (H.prefB r) f =
      ratListSum (H.prefB r) (fun l => if H.hasEdge l r then f l else 0) :=
    ratListSum_congr fun l hl => by simp [(H.hasEdge_iff_B l r).mpr hl]
  rw [h1]
  exact ratListSum_nodup_subset_congr (H.prefB_nodup r) H.nodupA
    (fun l _ => H.memA l) (fun l _ hl => by simp [H.hasEdge_iff_B, hl])

/-- Any non-edge has zero fractional weight in `y`. -/
theorem y_zero_of_noEdge {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} (y : FracMatching H) {l : γ} {r : δ}
    (hno : H.hasEdge l r = false) : y.x l r = 0 :=
  y.support l r hno

private theorem hasEdge_of_y_pos {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} (y : FracMatching H) {l : γ} {r : δ}
    (hpos : 0 < y.x l r) : H.hasEdge l r = true := by
  cases he : H.hasEdge l r with
  | true => rfl
  | false =>
      have hz := y.support l r he
      rw [hz] at hpos
      exact absurd hpos (Rat.lt_irrefl)

/-- Sum of `y.x l r * g r` over `H.prefA l` equals the sum over `H.allB`. -/
theorem ratListSum_prefA_y_eq_allB {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (l : γ) (g : δ → Rat) :
    ratListSum (H.prefA l) (fun r => y.x l r * g r) =
      ratListSum H.allB (fun r => y.x l r * g r) := by
  rw [ratListSum_prefA_eq_allB]
  exact ratListSum_congr fun r _ => by
    cases he : H.hasEdge l r with
    | true => simp
    | false => simp [y_zero_of_noEdge y he]

/-- Sum of `y.x l r * g l` over `H.prefB r` equals the sum over `H.allA`. -/
theorem ratListSum_prefB_y_eq_allA {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (r : δ) (g : γ → Rat) :
    ratListSum (H.prefB r) (fun l => y.x l r * g l) =
      ratListSum H.allA (fun l => y.x l r * g l) := by
  rw [ratListSum_prefB_eq_allA]
  exact ratListSum_congr fun l _ => by
    cases he : H.hasEdge l r with
    | true => simp
    | false => simp [y_zero_of_noEdge y he]

/-- Unique element identity along a duplicate-free list from matching `listRank`. -/
theorem eq_of_rank_eq {τ : Type} [DecidableEq τ] :
    ∀ {L : List τ}, L.Nodup → ∀ {a b : τ}, a ∈ L → b ∈ L → listRank a L = listRank b L → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hnd, a, b, ha, hb, heq => by
      simp only [List.nodup_cons] at hnd
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact hax.trans hbx.symm
      · simp only [listRank, hax, ↓reduceIte, hbx] at heq
        omega
      · simp only [listRank, hax, ↓reduceIte, hbx] at heq
        omega
      · simp only [listRank, hax, ↓reduceIte, hbx] at heq
        exact eq_of_rank_eq hnd.2 ((List.mem_cons.mp ha).resolve_left hax)
          ((List.mem_cons.mp hb).resolve_left hbx) (by omega)

/-- `prefixPrefA H y l r = strictPrefA H y l r + y.x l r` whenever `H.hasEdge l r = true`. -/
theorem prefixPrefA_eq_strict_add {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) {l : γ} {r : δ}
    (hadj : H.hasEdge l r = true) :
    prefixPrefA H y l r = strictPrefA H y l r + y.x l r := by
  have hm : r ∈ H.prefA l := (H.hasEdge_iff l r).mp hadj
  have h1 : prefixPrefA H y l r = ratListSum (H.prefA l) (fun r' =>
      (if listRank r' (H.prefA l) < listRank r (H.prefA l) then y.x l r' else 0) +
      (if r' = r then y.x l r' else 0)) :=
    ratListSum_congr fun r' hr' => by
      by_cases heq : r' = r
      · subst heq; simp [Nat.lt_irrefl, Rat.zero_add]
      · have hne : listRank r' (H.prefA l) ≠ listRank r (H.prefA l) :=
          fun he => heq (eq_of_rank_eq (H.prefA_nodup l) hr' hm he)
        have hiff : listRank r' (H.prefA l) ≤ listRank r (H.prefA l) ↔
            listRank r' (H.prefA l) < listRank r (H.prefA l) :=
          ⟨fun h => Nat.lt_of_le_of_ne h hne, Nat.le_of_lt⟩
        simp [heq, hiff, Rat.add_zero]
  rw [h1, ratListSum_add]
  congr 1
  simpa using ratListSum_eq_single (H.prefA_nodup l) hm
    (f := fun r' => if r' = r then y.x l r' else 0) (fun r' _ hne => by simp [hne])

/-- `prefixPrefB H y l r = strictPrefB H y l r + y.x l r` whenever `H.hasEdge l r = true`. -/
theorem prefixPrefB_eq_strict_add {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) {l : γ} {r : δ}
    (hadj : H.hasEdge l r = true) :
    prefixPrefB H y l r = strictPrefB H y l r + y.x l r := by
  have hm : l ∈ H.prefB r := (H.hasEdge_iff_B l r).mp hadj
  have h1 : prefixPrefB H y l r = ratListSum (H.prefB r) (fun l' =>
      (if listRank l' (H.prefB r) < listRank l (H.prefB r) then y.x l' r else 0) +
      (if l' = l then y.x l' r else 0)) :=
    ratListSum_congr fun l' hl' => by
      by_cases heq : l' = l
      · subst heq; simp [Nat.lt_irrefl, Rat.zero_add]
      · have hne : listRank l' (H.prefB r) ≠ listRank l (H.prefB r) :=
          fun he => heq (eq_of_rank_eq (H.prefB_nodup r) hl' hm he)
        have hiff : listRank l' (H.prefB r) ≤ listRank l (H.prefB r) ↔
            listRank l' (H.prefB r) < listRank l (H.prefB r) :=
          ⟨fun h => Nat.lt_of_le_of_ne h hne, Nat.le_of_lt⟩
        simp [heq, hiff, Rat.add_zero]
  rw [h1, ratListSum_add]
  congr 1
  simpa using ratListSum_eq_single (H.prefB_nodup r) hm
    (f := fun l' => if l' = l then y.x l' r else 0) (fun l' _ hne => by simp [hne])

private theorem rat_two_mul (z : Rat) : 2 * z = z + z := by
  have h2 : (2 : Rat) = 1 + 1 := by rw [← Rat.intCast_one, ← Rat.intCast_add]; rfl
  rw [h2, Rat.add_mul, Rat.one_mul]

private theorem rat_add_left_comm (x y z : Rat) : x + (y + z) = y + (x + z) := by
  rw [← Rat.add_assoc, Rat.add_comm x y, Rat.add_assoc]

private theorem rat_sq_add_step (a b c : Rat) :
    2 * (a * a) + 2 * (b * a) + (b * b + c) = (a + b) * (a + b) + (a * a + c) := by
  rw [rat_two_mul, rat_two_mul, Rat.mul_add (a + b) a b, Rat.add_mul a b a,
    Rat.add_mul a b b, Rat.mul_comm b a]
  simp only [Rat.add_assoc]
  congr 1
  rw [rat_add_left_comm (a * a) (a * b), rat_add_left_comm (a * a) (a * b),
    rat_add_left_comm (a * a) (b * b)]

private theorem rat_sq_sub_step (a b c : Rat) :
    2 * (b * a) + (b * b - c) = (a + b) * (a + b) - (a * a + c) := by
  rw [rat_two_mul, Rat.mul_add (a + b) a b, Rat.add_mul a b a, Rat.add_mul a b b,
    Rat.mul_comm b a, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
  symm
  simp only [Rat.add_assoc]
  rw [rat_add_left_comm (b * b) (-(a * a)), rat_add_left_comm (a * b) (-(a * a)),
    rat_add_left_comm (a * b) (-(a * a)), ← Rat.add_assoc (a * a) (-(a * a)),
    Rat.add_neg_cancel, Rat.zero_add]

private theorem sum_mul_listRank_le {τ : Type} [DecidableEq τ]
    (L : List τ) (hnd : L.Nodup) (f : τ → Rat) :
    2 * ratListSum L (fun r => f r * ratListSum L
      (fun r' => if listRank r' L ≤ listRank r L then f r' else 0)) =
      ratListSum L f * ratListSum L f + ratListSum L (fun r => f r * f r) := by
  induction L with
  | nil => simp [ratListSum_nil, Rat.mul_zero, Rat.zero_add]
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      have hx_in : ratListSum (x :: xs)
          (fun r' => if listRank r' (x :: xs) ≤ listRank x (x :: xs) then f r' else 0) =
          f x := by
        rw [ratListSum_cons]
        have h0 : ratListSum xs
            (fun r' => if listRank r' (x :: xs) ≤ listRank x (x :: xs) then f r' else 0) = 0 :=
          ratListSum_eq_zero_of_forall fun r' hr' => by
            have hne : r' ≠ x := fun h => hnd.1 (h ▸ hr')
            simp [listRank, hne]
        rw [h0, Rat.add_zero]
        simp [listRank]
      have hxs_in : ∀ r ∈ xs, ratListSum (x :: xs)
          (fun r' => if listRank r' (x :: xs) ≤ listRank r (x :: xs) then f r' else 0) =
          f x + ratListSum xs
            (fun r' => if listRank r' xs ≤ listRank r xs then f r' else 0) := fun r hr => by
        have hrne : r ≠ x := fun h => hnd.1 (h ▸ hr)
        rw [ratListSum_cons]
        have hhd : (if listRank x (x :: xs) ≤ listRank r (x :: xs) then f x else 0) = f x := by
          simp [listRank, hrne]
        rw [hhd]
        congr 1
        exact ratListSum_congr fun r' hr' => by
          have hr'ne : r' ≠ x := fun h => hnd.1 (h ▸ hr')
          simp [listRank, hr'ne, hrne]
      have houter : ratListSum (x :: xs) (fun r => f r * ratListSum (x :: xs)
          (fun r' => if listRank r' (x :: xs) ≤ listRank r (x :: xs) then f r' else 0)) =
          f x * f x + ratListSum xs (fun r => f r * f x) + ratListSum xs (fun r => f r *
            ratListSum xs (fun r' => if listRank r' xs ≤ listRank r xs then f r' else 0)) := by
        rw [ratListSum_cons, hx_in]
        have hc : ratListSum xs (fun r => f r * ratListSum (x :: xs)
            (fun r' => if listRank r' (x :: xs) ≤ listRank r (x :: xs) then f r' else 0)) =
            ratListSum xs (fun r => f r * f x + f r * ratListSum xs
              (fun r' => if listRank r' xs ≤ listRank r xs then f r' else 0)) :=
          ratListSum_congr fun r hr => by rw [hxs_in r hr, Rat.mul_add]
        rw [hc, ratListSum_add, ← Rat.add_assoc]
      rw [houter, Rat.mul_add, Rat.mul_add, ih hnd.2, ratListSum_cons, ratListSum_cons,
        ← ratListSum_mul_right]
      exact rat_sq_add_step (f x) (ratListSum xs f) (ratListSum xs (fun r => f r * f r))

private theorem sum_mul_listRank_lt {τ : Type} [DecidableEq τ]
    (L : List τ) (hnd : L.Nodup) (f : τ → Rat) :
    2 * ratListSum L (fun r => f r * ratListSum L
      (fun r' => if listRank r' L < listRank r L then f r' else 0)) =
      ratListSum L f * ratListSum L f - ratListSum L (fun r => f r * f r) := by
  induction L with
  | nil => simp only [ratListSum_nil, Rat.mul_zero, Rat.sub_self]
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      have hx_in : ratListSum (x :: xs)
          (fun r' => if listRank r' (x :: xs) < listRank x (x :: xs) then f r' else 0) = 0 :=
        ratListSum_eq_zero_of_forall fun r' _ => by
          have : ¬ (listRank r' (x :: xs) < listRank x (x :: xs)) := by simp [listRank]
          simp [this]
      have hxs_in : ∀ r ∈ xs, ratListSum (x :: xs)
          (fun r' => if listRank r' (x :: xs) < listRank r (x :: xs) then f r' else 0) =
          f x + ratListSum xs
            (fun r' => if listRank r' xs < listRank r xs then f r' else 0) := fun r hr => by
        have hrne : r ≠ x := fun h => hnd.1 (h ▸ hr)
        rw [ratListSum_cons]
        have hhd : (if listRank x (x :: xs) < listRank r (x :: xs) then f x else 0) = f x := by
          simp [listRank, hrne]
        rw [hhd]
        congr 1
        exact ratListSum_congr fun r' hr' => by
          have hr'ne : r' ≠ x := fun h => hnd.1 (h ▸ hr')
          simp [listRank, hr'ne, hrne]
      have houter : ratListSum (x :: xs) (fun r => f r * ratListSum (x :: xs)
          (fun r' => if listRank r' (x :: xs) < listRank r (x :: xs) then f r' else 0)) =
          ratListSum xs (fun r => f r * f x) + ratListSum xs (fun r => f r *
            ratListSum xs (fun r' => if listRank r' xs < listRank r xs then f r' else 0)) := by
        rw [ratListSum_cons, hx_in, Rat.mul_zero, Rat.zero_add]
        have hc : ratListSum xs (fun r => f r * ratListSum (x :: xs)
            (fun r' => if listRank r' (x :: xs) < listRank r (x :: xs) then f r' else 0)) =
            ratListSum xs (fun r => f r * f x + f r * ratListSum xs
              (fun r' => if listRank r' xs < listRank r xs then f r' else 0)) :=
          ratListSum_congr fun r hr => by rw [hxs_in r hr, Rat.mul_add]
        rw [hc, ratListSum_add]
      rw [houter, Rat.mul_add, ih hnd.2, ratListSum_cons, ratListSum_cons, ← ratListSum_mul_right]
      exact rat_sq_sub_step (f x) (ratListSum xs f) (ratListSum xs (fun r => f r * f r))

private theorem rat_sum_cancel (M Q : Rat) : (M + Q) + (M - Q) + -(2 * M) = 0 := by
  have h1 : (M + Q) + (M - Q) = 2 * M := by
    rw [Rat.sub_eq_add_neg, rat_two_mul]
    simp only [Rat.add_assoc]
    rw [rat_add_left_comm Q M (-Q), Rat.add_neg_cancel, Rat.add_zero]
  rw [h1, Rat.add_neg_cancel]

/-- Complementary slackness on `P_Rothblum(H)`: every edge `(l, r)` in the support
(`0 < y.x l r`) satisfies `F_l(r) + G_r(l) = 1`. -/
theorem rothblum_tight_on_support {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} {y : FracMatching H} (hy : IsFracStable H y)
    {l : γ} {r : δ} (hpos : 0 < y.x l r) :
    prefixPrefA H y l r + strictPrefB H y l r = 1 := by
  let term : γ → δ → Rat := fun a b =>
    y.x a b * (prefixPrefA H y a b + strictPrefB H y a b - 1)
  have hnn : ∀ a ∈ H.allA, 0 ≤ ratListSum (H.prefA a) (fun b => term a b) := fun a _ =>
    ratListSum_nonneg fun b hb => by
      refine Rat.mul_nonneg (y.nonneg a b) ?_
      have hadj := (H.hasEdge_iff a b).mpr hb
      have h1 := hy.rothblum a b hadj
      rw [Rat.sub_eq_add_neg]
      have hadd : (1 : Rat) + (-1 : Rat) ≤ (prefixPrefA H y a b + strictPrefB H y a b) + (-1 : Rat) :=
        Rat.add_le_add_right.mpr h1
      rwa [Rat.add_neg_cancel] at hadd
  have hsq_swap : ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => y.x a b * y.x a b)) =
      ratListSum H.allB (fun b => ratListSum (H.prefB b) (fun a => y.x a b * y.x a b)) := by
    have hL : ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => y.x a b * y.x a b)) =
        ratListSum H.allA (fun a => ratListSum H.allB (fun b => y.x a b * y.x a b)) :=
      ratListSum_congr fun a _ => ratListSum_prefA_y_eq_allB H y a (y.x a)
    have hR : ratListSum H.allB (fun b => ratListSum (H.prefB b) (fun a => y.x a b * y.x a b)) =
        ratListSum H.allB (fun b => ratListSum H.allA (fun a => y.x a b * y.x a b)) :=
      ratListSum_congr fun b _ => ratListSum_prefB_y_eq_allA H y b (fun a => y.x a b)
    rw [hL, ratListSum_swap, ← hR]
  have hcard : ratListSum H.allA (fun _ => (1 : Rat)) = ratListSum H.allB (fun _ => (1 : Rat)) := by
    have hL : ratListSum H.allA (fun _ => (1 : Rat)) =
        ratListSum H.allA (fun a => ratListSum H.allB (fun b => y.x a b)) :=
      ratListSum_congr fun a _ => (hy.degA_eq a).symm
    have hR : ratListSum H.allB (fun _ => (1 : Rat)) =
        ratListSum H.allB (fun b => ratListSum H.allA (fun a => y.x a b)) :=
      ratListSum_congr fun b _ => (hy.degB_eq b).symm
    rw [hL, ratListSum_swap, ← hR]
  have h2F : 2 * ratListSum H.allA
      (fun a => ratListSum (H.prefA a) (fun b => y.x a b * prefixPrefA H y a b)) =
      ratListSum H.allA (fun _ => (1 : Rat)) +
        ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => y.x a b * y.x a b)) := by
    rw [ratListSum_mul_left]
    have hc : ratListSum H.allA
        (fun a => 2 * ratListSum (H.prefA a) (fun b => y.x a b * prefixPrefA H y a b)) =
        ratListSum H.allA
          (fun a => 1 + ratListSum (H.prefA a) (fun b => y.x a b * y.x a b)) :=
      ratListSum_congr fun a _ => by
        dsimp only [prefixPrefA]
        rw [sum_mul_listRank_le (H.prefA a) (H.prefA_nodup a) (y.x a)]
        have hsum1 : ratListSum (H.prefA a) (y.x a) = 1 := by
          have hs := ratListSum_prefA_y_eq_allB H y a (fun _ => (1 : Rat))
          simp only [Rat.mul_one] at hs
          rw [hs, hy.degA_eq a]
        rw [hsum1, Rat.mul_one]
    rw [hc, ratListSum_add]
  have h2G : 2 * ratListSum H.allA
      (fun a => ratListSum (H.prefA a) (fun b => y.x a b * strictPrefB H y a b)) =
      ratListSum H.allB (fun _ => (1 : Rat)) -
        ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => y.x a b * y.x a b)) := by
    have hsw : ratListSum H.allA
        (fun a => ratListSum (H.prefA a) (fun b => y.x a b * strictPrefB H y a b)) =
        ratListSum H.allB
          (fun b => ratListSum (H.prefB b) (fun a => y.x a b * strictPrefB H y a b)) := by
      have hL := ratListSum_congr fun a (_ : a ∈ H.allA) =>
        ratListSum_prefA_y_eq_allB H y a (fun b => strictPrefB H y a b)
      have hR := ratListSum_congr fun b (_ : b ∈ H.allB) =>
        ratListSum_prefB_y_eq_allA H y b (fun a => strictPrefB H y a b)
      rw [hL, ratListSum_swap, ← hR]
    rw [hsw, ratListSum_mul_left]
    have hc : ratListSum H.allB
        (fun b => 2 * ratListSum (H.prefB b) (fun a => y.x a b * strictPrefB H y a b)) =
        ratListSum H.allB
          (fun b => 1 - ratListSum (H.prefB b) (fun a => y.x a b * y.x a b)) :=
      ratListSum_congr fun b _ => by
        dsimp only [strictPrefB]
        rw [sum_mul_listRank_lt (H.prefB b) (H.prefB_nodup b) (fun a => y.x a b)]
        have hsum1 : ratListSum (H.prefB b) (fun a => y.x a b) = 1 := by
          have hs := ratListSum_prefB_y_eq_allA H y b (fun _ => (1 : Rat))
          simp only [Rat.mul_one] at hs
          rw [hs, hy.degB_eq b]
        rw [hsum1, Rat.mul_one]
    rw [hc, ratListSum_sub, hsq_swap]
  have hS1 : ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => y.x a b)) =
      ratListSum H.allA (fun _ => (1 : Rat)) :=
    ratListSum_congr fun a _ => by
      have hs := ratListSum_prefA_y_eq_allB H y a (fun _ => (1 : Rat))
      simp only [Rat.mul_one] at hs
      rw [hs, hy.degA_eq a]
  have h2sum : 2 * ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => term a b)) = 0 := by
    have hsplit : ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => term a b)) =
        ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => y.x a b * prefixPrefA H y a b)) +
        ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => y.x a b * strictPrefB H y a b)) -
        ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => y.x a b)) := by
      have hc : ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => term a b)) =
          ratListSum H.allA (fun a =>
            ratListSum (H.prefA a) (fun b => y.x a b * prefixPrefA H y a b) +
            ratListSum (H.prefA a) (fun b => y.x a b * strictPrefB H y a b) -
            ratListSum (H.prefA a) (fun b => y.x a b)) :=
        ratListSum_congr fun a _ => by
          have hc2 : ratListSum (H.prefA a) (fun b => term a b) =
              ratListSum (H.prefA a) (fun b =>
                (y.x a b * prefixPrefA H y a b + y.x a b * strictPrefB H y a b) - y.x a b) :=
            ratListSum_congr fun b _ => by
              dsimp only [term]
              rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_add, Rat.mul_neg, Rat.mul_one,
                ← Rat.sub_eq_add_neg]
          rw [hc2, ratListSum_sub, ratListSum_add]
      rw [hc, ratListSum_sub, ratListSum_add]
    rw [hsplit, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_add, Rat.mul_neg, h2F, h2G, hS1, ← hcard]
    exact rat_sum_cancel _ _
  have hsum0 : ratListSum H.allA (fun a => ratListSum (H.prefA a) (fun b => term a b)) = 0 := by
    have hz := Rat.mul_eq_zero.mp h2sum
    rcases hz with h2z | h0
    · exact absurd h2z rat_two_ne_zero
    · exact h0
  have hl_zero := ratListSum_eq_zero_of_nonneg hnn hsum0 l (H.memA l)
  have hadj := hasEdge_of_y_pos y hpos
  have hr_mem : r ∈ H.prefA l := (H.hasEdge_iff l r).mp hadj
  have hr_nn : ∀ b ∈ H.prefA l, 0 ≤ term l b := fun b hb => by
    refine Rat.mul_nonneg (y.nonneg l b) ?_
    have h1 := hy.rothblum l b ((H.hasEdge_iff l b).mpr hb)
    rw [Rat.sub_eq_add_neg]
    have hadd : (1 : Rat) + (-1 : Rat) ≤ (prefixPrefA H y l b + strictPrefB H y l b) + (-1 : Rat) :=
      Rat.add_le_add_right.mpr h1
    rwa [Rat.add_neg_cancel] at hadd
  have hterm0 := ratListSum_eq_zero_of_nonneg hr_nn hl_zero r hr_mem
  have hy_ne : y.x l r ≠ 0 := fun h => by rw [h] at hpos; exact absurd hpos Rat.lt_irrefl
  have hdiff0 : prefixPrefA H y l r + strictPrefB H y l r - 1 = 0 :=
    (Rat.mul_eq_zero.mp hterm0).resolve_left hy_ne
  have := congrArg (· + (1 : Rat)) hdiff0
  simpa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] using this

/-! ## Section 2: Constructive Threshold-Sweep Decomposition (`Rothblum–Teo–Sethuraman`) -/

private theorem rat_add_lt_right {a b : Rat} (c : Rat) (h : a < b) : a + c < b + c :=
  Rat.add_lt_add_right.mpr h

private theorem rat_add_le_right {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem rat_add_lt_left {a b : Rat} (c : Rat) (h : a < b) : c + a < c + b :=
  Rat.add_lt_add_left.mpr h

private theorem rat_add_le_left {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem rat_lt_midpoint {a b : Rat} (hab : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have h2pos : (0 : Rat) < 2 := by decide
  have hinv_pos : (0 : Rat) < (2 : Rat)⁻¹ := Rat.inv_pos.mpr h2pos
  have hmul_two : ∀ z : Rat, (2 * z) / 2 = z := fun z => by
    rw [Rat.div_def, Rat.mul_comm 2 z, Rat.mul_assoc,
      Rat.mul_inv_cancel 2 rat_two_ne_zero, Rat.mul_one]
  constructor
  · have h1 : a + a < a + b := rat_add_lt_left a hab
    rw [← rat_two_mul a] at h1
    have h2 : (2 * a) * (2 : Rat)⁻¹ < (a + b) * (2 : Rat)⁻¹ :=
      Rat.mul_lt_mul_of_pos_right h1 hinv_pos
    rw [← Rat.div_def, ← Rat.div_def, hmul_two a] at h2
    exact h2
  · have h1 : a + b < b + b := rat_add_lt_right b hab
    rw [← rat_two_mul b] at h1
    have h2 : (a + b) * (2 : Rat)⁻¹ < (2 * b) * (2 : Rat)⁻¹ :=
      Rat.mul_lt_mul_of_pos_right h1 hinv_pos
    rw [← Rat.div_def, ← Rat.div_def, hmul_two b] at h2
    exact h2

private theorem rat_le_of_not_lt {a b : Rat} (h : ¬ b < a) : a ≤ b :=
  Rat.not_lt.mp h

private theorem rat_lt_of_not_le {a b : Rat} (h : ¬ b ≤ a) : a < b :=
  Rat.not_le.mp h

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  rat_lt_of_not_le fun hca => absurd (Rat.le_trans hca h1) (Rat.not_le.mpr h2)

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  rat_lt_of_not_le fun hca => absurd (Rat.le_trans h2 hca) (Rat.not_le.mpr h1)

private theorem rat_add_lt_add_of_le_of_lt {a b c d : Rat} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d :=
  rat_lt_of_le_of_lt (rat_add_le_right c h1) (rat_add_lt_left b h2)

private theorem rat_sub_lt_sub_iff_add {a b c : Rat} : a - b < c ↔ a < c + b := by
  constructor <;> intro h
  · have h1 := rat_add_lt_right b h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  · have h1 := rat_add_lt_right (-b) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1

private theorem rat_sub_le_sub_iff_add {a b c : Rat} : a ≤ c + b ↔ a - b ≤ c := by
  constructor <;> intro h
  · have h1 := rat_add_le_right (-b) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
  · have h1 := rat_add_le_right b h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1

private theorem rat_le_sub_iff_add_le {a b c : Rat} : a ≤ c - b ↔ a + b ≤ c := by
  constructor <;> intro h
  · have h1 := rat_add_le_right b h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  · have h1 := rat_add_le_right (-b) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1

private theorem rat_one_sub_lt_iff {a b : Rat} : 1 - a < b ↔ 1 - b < a := by
  rw [rat_sub_lt_sub_iff_add, Rat.add_comm b a, ← rat_sub_lt_sub_iff_add]

private theorem rat_le_one_sub_iff {a b : Rat} : b ≤ 1 - a ↔ a ≤ 1 - b := by
  rw [rat_le_sub_iff_add_le, Rat.add_comm b a, ← rat_le_sub_iff_add_le]

private theorem prefixPrefA_bounds {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (l : γ) (r : δ) :
    0 ≤ strictPrefA H y l r ∧ strictPrefA H y l r ≤ prefixPrefA H y l r ∧
      prefixPrefA H y l r ≤ 1 := by
  have h1 : 0 ≤ strictPrefA H y l r := ratListSum_nonneg fun r' _ => by
    by_cases h : listRank r' (H.prefA l) < listRank r (H.prefA l)
    · simp [h, y.nonneg l r']
    · simp [h]
  have h2 : strictPrefA H y l r ≤ prefixPrefA H y l r := ratListSum_le_ratListSum fun r' _ => by
    by_cases hlt : listRank r' (H.prefA l) < listRank r (H.prefA l)
    · have hle : listRank r' (H.prefA l) ≤ listRank r (H.prefA l) := Nat.le_of_lt hlt
      simp [hlt, hle]
    · by_cases hle : listRank r' (H.prefA l) ≤ listRank r (H.prefA l)
      · simp [hlt, hle, y.nonneg l r']
      · simp [hlt, hle]
  have h3 : prefixPrefA H y l r ≤ 1 := by
    have hsum : prefixPrefA H y l r ≤ ratListSum (H.prefA l) (y.x l) :=
      ratListSum_le_ratListSum fun r' _ => by
        by_cases hle : listRank r' (H.prefA l) ≤ listRank r (H.prefA l)
        · simp [hle]
        · simp [hle, y.nonneg l r']
    have hdeg : ratListSum (H.prefA l) (y.x l) ≤ 1 := by
      have hs := ratListSum_prefA_y_eq_allB H y l (fun _ => (1 : Rat))
      simp only [Rat.mul_one] at hs
      rw [hs]; exact y.degA_le l
    exact Rat.le_trans hsum hdeg
  exact ⟨h1, h2, h3⟩

private theorem prefixPrefA_mono_lt {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (l : γ) {r₁ r₂ : δ}
    (hlt : listRank r₁ (H.prefA l) < listRank r₂ (H.prefA l)) :
    prefixPrefA H y l r₁ ≤ strictPrefA H y l r₂ :=
  ratListSum_le_ratListSum fun r' _ => by
    by_cases h1 : listRank r' (H.prefA l) ≤ listRank r₁ (H.prefA l)
    · have h2 : listRank r' (H.prefA l) < listRank r₂ (H.prefA l) := Nat.lt_of_le_of_lt h1 hlt
      simp [h1, h2]
    · by_cases h2 : listRank r' (H.prefA l) < listRank r₂ (H.prefA l)
      · simp [h1, h2, y.nonneg l r']
      · simp [h1, h2]

private theorem strictPrefB_mono_lt {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (r : δ) {l₁ l₂ : γ}
    (hlt : listRank l₁ (H.prefB r) < listRank l₂ (H.prefB r)) :
    strictPrefB H y l₁ r ≤ strictPrefB H y l₂ r :=
  ratListSum_le_ratListSum fun l' _ => by
    by_cases h1 : listRank l' (H.prefB r) < listRank l₁ (H.prefB r)
    · have h2 : listRank l' (H.prefB r) < listRank l₂ (H.prefB r) := Nat.lt_trans h1 hlt
      simp [h1, h2]
    · by_cases h2 : listRank l' (H.prefB r) < listRank l₂ (H.prefB r)
      · simp [h1, h2, y.nonneg l' r]
      · simp [h1, h2]

private theorem exists_sweep_interval_lt {τ : Type} [DecidableEq τ]
    (L : List τ) (hnd : L.Nodup) (w : τ → Rat) (hw : ∀ x ∈ L, 0 ≤ w x)
    (t : Rat) (ht0 : 0 ≤ t) (ht1 : t < ratListSum L w) :
    ∃ x ∈ L,
      ratListSum L (fun x' => if listRank x' L < listRank x L then w x' else 0) ≤ t ∧
      t < ratListSum L (fun x' => if listRank x' L ≤ listRank x L then w x' else 0) := by
  induction L generalizing t with
  | nil =>
      rw [ratListSum_nil] at ht1
      exact absurd (rat_lt_of_le_of_lt ht0 ht1) Rat.lt_irrefl
  | cons a xs ih =>
      simp only [List.nodup_cons] at hnd
      have ha_nn : 0 ≤ w a := hw a List.mem_cons_self
      have hxs_nn : ∀ x ∈ xs, 0 ≤ w x := fun x hx => hw x (List.mem_cons_of_mem a hx)
      by_cases hta : t < w a
      · refine ⟨a, List.mem_cons_self, ?_, ?_⟩
        · have hz : ratListSum (a :: xs)
              (fun x' => if listRank x' (a :: xs) < listRank a (a :: xs) then w x' else 0) = 0 :=
            ratListSum_eq_zero_of_forall fun x' _ => by
              have : ¬ (listRank x' (a :: xs) < listRank a (a :: xs)) := by simp [listRank]
              simp [this]
          rw [hz]; exact ht0
        · have hle : ratListSum (a :: xs)
              (fun x' => if listRank x' (a :: xs) ≤ listRank a (a :: xs) then w x' else 0) = w a := by
            rw [ratListSum_cons]
            have hz : ratListSum xs
                (fun x' => if listRank x' (a :: xs) ≤ listRank a (a :: xs) then w x' else 0) = 0 :=
              ratListSum_eq_zero_of_forall fun x' hx' => by
                have hne : x' ≠ a := fun h => hnd.1 (h ▸ hx')
                simp [listRank, hne]
            rw [hz, Rat.add_zero]; simp [listRank]
          rw [hle]; exact hta
      · have hat : w a ≤ t := rat_le_of_not_lt hta
        have ht0' : 0 ≤ t - w a := by
          have := rat_add_le_right (-w a) hat
          rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
        have ht1' : t - w a < ratListSum xs w := by
          rw [ratListSum_cons] at ht1
          rw [rat_sub_lt_sub_iff_add, Rat.add_comm (ratListSum xs w) (w a)]
          exact ht1
        obtain ⟨x, hx, h1, h2⟩ := ih hnd.2 hxs_nn (t - w a) ht0' ht1'
        have hxne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        refine ⟨x, List.mem_cons_of_mem a hx, ?_, ?_⟩
        · rw [ratListSum_cons]
          have hhd : (if listRank a (a :: xs) < listRank x (a :: xs) then w a else 0) = w a := by
            simp [listRank, hxne]
          have htl : ratListSum xs
              (fun x' => if listRank x' (a :: xs) < listRank x (a :: xs) then w x' else 0) =
              ratListSum xs (fun x' => if listRank x' xs < listRank x xs then w x' else 0) :=
            ratListSum_congr fun x' hx' => by
              have hne' : x' ≠ a := fun h => hnd.1 (h ▸ hx')
              simp [listRank, hne', hxne]
          rw [hhd, htl]
          have := rat_add_le_left (w a) h1
          rwa [Rat.add_comm (w a) (t - w a), Rat.sub_eq_add_neg, Rat.add_assoc,
            Rat.neg_add_cancel, Rat.add_zero] at this
        · rw [ratListSum_cons]
          have hhd : (if listRank a (a :: xs) ≤ listRank x (a :: xs) then w a else 0) = w a := by
            simp [listRank, hxne]
          have htl : ratListSum xs
              (fun x' => if listRank x' (a :: xs) ≤ listRank x (a :: xs) then w x' else 0) =
              ratListSum xs (fun x' => if listRank x' xs ≤ listRank x xs then w x' else 0) :=
            ratListSum_congr fun x' hx' => by
              have hne' : x' ≠ a := fun h => hnd.1 (h ▸ hx')
              simp [listRank, hne', hxne]
          rw [hhd, htl]
          have := rat_add_lt_left (w a) h2
          rwa [Rat.add_comm (w a) (t - w a), Rat.sub_eq_add_neg, Rat.add_assoc,
            Rat.neg_add_cancel, Rat.add_zero] at this

private theorem exists_sweep_interval_le {τ : Type} [DecidableEq τ]
    (L : List τ) (hnd : L.Nodup) (w : τ → Rat) (hw : ∀ x ∈ L, 0 ≤ w x)
    (s : Rat) (hs0 : 0 < s) (hs1 : s ≤ ratListSum L w) :
    ∃ x ∈ L,
      ratListSum L (fun x' => if listRank x' L < listRank x L then w x' else 0) < s ∧
      s ≤ ratListSum L (fun x' => if listRank x' L ≤ listRank x L then w x' else 0) := by
  induction L generalizing s with
  | nil =>
      rw [ratListSum_nil] at hs1
      exact absurd (rat_lt_of_lt_of_le hs0 hs1) Rat.lt_irrefl
  | cons a xs ih =>
      simp only [List.nodup_cons] at hnd
      have hxs_nn : ∀ x ∈ xs, 0 ≤ w x := fun x hx => hw x (List.mem_cons_of_mem a hx)
      by_cases hsa : s ≤ w a
      · refine ⟨a, List.mem_cons_self, ?_, ?_⟩
        · have hz : ratListSum (a :: xs)
              (fun x' => if listRank x' (a :: xs) < listRank a (a :: xs) then w x' else 0) = 0 :=
            ratListSum_eq_zero_of_forall fun x' _ => by
              have : ¬ (listRank x' (a :: xs) < listRank a (a :: xs)) := by simp [listRank]
              simp [this]
          rw [hz]; exact hs0
        · have hle : ratListSum (a :: xs)
              (fun x' => if listRank x' (a :: xs) ≤ listRank a (a :: xs) then w x' else 0) = w a := by
            rw [ratListSum_cons]
            have hz : ratListSum xs
                (fun x' => if listRank x' (a :: xs) ≤ listRank a (a :: xs) then w x' else 0) = 0 :=
              ratListSum_eq_zero_of_forall fun x' hx' => by
                have hne : x' ≠ a := fun h => hnd.1 (h ▸ hx')
                simp [listRank, hne]
            rw [hz, Rat.add_zero]; simp [listRank]
          rw [hle]; exact hsa
      · have has : w a < s := rat_lt_of_not_le hsa
        have hs0' : 0 < s - w a := by
          have := rat_add_lt_right (-w a) has
          rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
        have hs1' : s - w a ≤ ratListSum xs w := by
          rw [ratListSum_cons] at hs1
          rw [← rat_sub_le_sub_iff_add, Rat.add_comm (ratListSum xs w) (w a)]
          exact hs1
        obtain ⟨x, hx, h1, h2⟩ := ih hnd.2 hxs_nn (s - w a) hs0' hs1'
        have hxne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        refine ⟨x, List.mem_cons_of_mem a hx, ?_, ?_⟩
        · rw [ratListSum_cons]
          have hhd : (if listRank a (a :: xs) < listRank x (a :: xs) then w a else 0) = w a := by
            simp [listRank, hxne]
          have htl : ratListSum xs
              (fun x' => if listRank x' (a :: xs) < listRank x (a :: xs) then w x' else 0) =
              ratListSum xs (fun x' => if listRank x' xs < listRank x xs then w x' else 0) :=
            ratListSum_congr fun x' hx' => by
              have hne' : x' ≠ a := fun h => hnd.1 (h ▸ hx')
              simp [listRank, hne', hxne]
          rw [hhd, htl]
          have := rat_add_lt_left (w a) h1
          rwa [Rat.add_comm (w a) (s - w a), Rat.sub_eq_add_neg, Rat.add_assoc,
            Rat.neg_add_cancel, Rat.add_zero] at this
        · rw [ratListSum_cons]
          have hhd : (if listRank a (a :: xs) ≤ listRank x (a :: xs) then w a else 0) = w a := by
            simp [listRank, hxne]
          have htl : ratListSum xs
              (fun x' => if listRank x' (a :: xs) ≤ listRank x (a :: xs) then w x' else 0) =
              ratListSum xs (fun x' => if listRank x' xs ≤ listRank x xs then w x' else 0) :=
            ratListSum_congr fun x' hx' => by
              have hne' : x' ≠ a := fun h => hnd.1 (h ▸ hx')
              simp [listRank, hne', hxne]
          rw [hhd, htl]
          have := rat_add_le_left (w a) h2
          rwa [Rat.add_comm (w a) (s - w a), Rat.sub_eq_add_neg, Rat.add_assoc,
            Rat.neg_add_cancel, Rat.add_zero] at this

private def findSweepA {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (l : γ) (t : Rat) :
    List δ → Option δ
  | [] => none
  | r :: rs =>
      if strictPrefA H y l r ≤ t && t < prefixPrefA H y l r then some r
      else findSweepA H y l t rs

private def findSweepB {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (r : δ) (t : Rat) :
    List γ → Option γ
  | [] => none
  | l :: ls =>
      if strictPrefB H y l r < 1 - t && 1 - t ≤ prefixPrefB H y l r then some l
      else findSweepB H y r t ls

private theorem rat_one_sub_one_sub (t : Rat) : 1 - (1 - t) = t := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc,
    Rat.add_neg_cancel, Rat.zero_add, Rat.neg_neg]

private theorem rat_sub_add_cancel (a b : Rat) : (1 - (a + b)) + b = 1 - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_assoc, Rat.neg_add_cancel,
    Rat.add_zero, ← Rat.sub_eq_add_neg]

private theorem sweep_interval_iff {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} {y : FracMatching H} (hy : IsFracStable H y)
    {l : γ} {r : δ} (hadj : H.hasEdge l r = true) (t : Rat) :
    (strictPrefA H y l r ≤ t ∧ t < prefixPrefA H y l r) ↔
      (strictPrefB H y l r < 1 - t ∧ 1 - t ≤ prefixPrefB H y l r) := by
  have hpA := prefixPrefA_eq_strict_add H y hadj
  have hpB := prefixPrefB_eq_strict_add H y hadj
  constructor
  · rintro ⟨h1, h2⟩
    have hlt_pref : strictPrefA H y l r < prefixPrefA H y l r := rat_lt_of_le_of_lt h1 h2
    have hpos : 0 < y.x l r := by
      have := rat_add_lt_left (-strictPrefA H y l r) (by rw [hpA] at hlt_pref; exact hlt_pref)
      rwa [Rat.neg_add_cancel, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at this
    have htight := rothblum_tight_on_support hy hpos
    have hspB : strictPrefB H y l r = 1 - prefixPrefA H y l r := by
      have := congrArg (· - prefixPrefA H y l r) htight
      rw [Rat.sub_eq_add_neg, Rat.add_comm (prefixPrefA H y l r) (strictPrefB H y l r),
        Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at this
      exact this
    have hprB : prefixPrefB H y l r = 1 - strictPrefA H y l r := by
      rw [hpB, hspB, hpA, rat_sub_add_cancel]
    rw [hspB, hprB, rat_one_sub_lt_iff, rat_le_one_sub_iff, rat_one_sub_one_sub]
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    have hlt_pref : strictPrefB H y l r < prefixPrefB H y l r := rat_lt_of_lt_of_le h1 h2
    have hpos : 0 < y.x l r := by
      have := rat_add_lt_left (-strictPrefB H y l r) (by rw [hpB] at hlt_pref; exact hlt_pref)
      rwa [Rat.neg_add_cancel, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at this
    have htight := rothblum_tight_on_support hy hpos
    have hspB : strictPrefB H y l r = 1 - prefixPrefA H y l r := by
      have := congrArg (· - prefixPrefA H y l r) htight
      rw [Rat.sub_eq_add_neg, Rat.add_comm (prefixPrefA H y l r) (strictPrefB H y l r),
        Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at this
      exact this
    have hprB : prefixPrefB H y l r = 1 - strictPrefA H y l r := by
      rw [hpB, hspB, hpA, rat_sub_add_cancel]
    rw [hspB, rat_one_sub_lt_iff, rat_one_sub_one_sub] at h1
    rw [hprB, rat_le_one_sub_iff, rat_one_sub_one_sub] at h2
    exact ⟨h2, h1⟩

private theorem findSweepA_some_iff {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (l : γ) (t : Rat) {r : δ} :
    findSweepA H y l t (H.prefA l) = some r ↔
      r ∈ H.prefA l ∧ strictPrefA H y l r ≤ t ∧ t < prefixPrefA H y l r := by
  have huniq : ∀ r₁ ∈ H.prefA l, ∀ r₂ ∈ H.prefA l,
      strictPrefA H y l r₁ ≤ t ∧ t < prefixPrefA H y l r₁ →
      strictPrefA H y l r₂ ≤ t ∧ t < prefixPrefA H y l r₂ → r₁ = r₂ := by
    intro r₁ hm1 r₂ hm2 h1 h2
    by_cases heq : r₁ = r₂
    · exact heq
    · have hne : listRank r₁ (H.prefA l) ≠ listRank r₂ (H.prefA l) :=
        fun he => heq (eq_of_rank_eq (H.prefA_nodup l) hm1 hm2 he)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have hle := prefixPrefA_mono_lt H y l hlt
        exact absurd (rat_lt_of_lt_of_le h1.2 (Rat.le_trans hle h2.1)) Rat.lt_irrefl
      · have hle := prefixPrefA_mono_lt H y l hlt
        exact absurd (rat_lt_of_lt_of_le h2.2 (Rat.le_trans hle h1.1)) Rat.lt_irrefl
  have hfind_ok : ∀ (L : List δ), findSweepA H y l t L = some r →
      r ∈ L ∧ strictPrefA H y l r ≤ t ∧ t < prefixPrefA H y l r := fun L => by
    induction L with
    | nil => intro h; cases h
    | cons a as ih =>
        intro h; unfold findSweepA at h
        by_cases hc : strictPrefA H y l a ≤ t ∧ t < prefixPrefA H y l a
        · have hbc : (strictPrefA H y l a ≤ t && t < prefixPrefA H y l a) = true := by
            simp [hc.1, hc.2]
          simp only [hbc, ↓reduceIte, Option.some.injEq] at h
          subst h; exact ⟨List.mem_cons_self, hc⟩
        · have hbc : (strictPrefA H y l a ≤ t && t < prefixPrefA H y l a) = false := by
            by_cases h1 : strictPrefA H y l a ≤ t
            · by_cases h2 : t < prefixPrefA H y l a
              · exact absurd ⟨h1, h2⟩ hc
              · simp [h1, h2]
            · simp [h1]
          simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hm, hok⟩ := ih h
          exact ⟨List.mem_cons_of_mem a hm, hok⟩
  have hfind_ex : ∀ (L : List δ), (∀ x ∈ L, x ∈ H.prefA l) →
      r ∈ L → strictPrefA H y l r ≤ t ∧ t < prefixPrefA H y l r →
      findSweepA H y l t L = some r := fun L hsub hr hok => by
    induction L with
    | nil => cases hr
    | cons a as ih =>
        unfold findSweepA
        by_cases hc : strictPrefA H y l a ≤ t ∧ t < prefixPrefA H y l a
        · have hbc : (strictPrefA H y l a ≤ t && t < prefixPrefA H y l a) = true := by
            simp [hc.1, hc.2]
          simp only [hbc, ↓reduceIte, Option.some.injEq]
          exact huniq a (hsub a List.mem_cons_self) r (hsub r hr) hc hok
        · have hbc : (strictPrefA H y l a ≤ t && t < prefixPrefA H y l a) = false := by
            by_cases h1 : strictPrefA H y l a ≤ t
            · by_cases h2 : t < prefixPrefA H y l a
              · exact absurd ⟨h1, h2⟩ hc
              · simp [h1, h2]
            · simp [h1]
          simp only [hbc, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hr with rfl | has
          · exact absurd hok hc
          · exact ih (fun x hx => hsub x (List.mem_cons_of_mem a hx)) has
  exact ⟨hfind_ok (H.prefA l), fun h => hfind_ex (H.prefA l) (fun _ hx => hx) h.1 h.2⟩

private theorem findSweepB_some_iff {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} {y : FracMatching H} (hy : IsFracStable H y)
    (r : δ) (t : Rat) {l : γ} :
    findSweepB H y r t (H.prefB r) = some l ↔
      l ∈ H.prefB r ∧ strictPrefB H y l r < 1 - t ∧ 1 - t ≤ prefixPrefB H y l r := by
  have huniq : ∀ l₁ ∈ H.prefB r, ∀ l₂ ∈ H.prefB r,
      strictPrefB H y l₁ r < 1 - t ∧ 1 - t ≤ prefixPrefB H y l₁ r →
      strictPrefB H y l₂ r < 1 - t ∧ 1 - t ≤ prefixPrefB H y l₂ r → l₁ = l₂ := by
    intro l₁ hm1 l₂ hm2 h1 h2
    have hadj1 := (H.hasEdge_iff_B l₁ r).mpr hm1
    have hadj2 := (H.hasEdge_iff_B l₂ r).mpr hm2
    have ha1 := (sweep_interval_iff hy hadj1 t).mpr h1
    have ha2 := (sweep_interval_iff hy hadj2 t).mpr h2
    by_cases heq : l₁ = l₂
    · exact heq
    · have hne : listRank l₁ (H.prefB r) ≠ listRank l₂ (H.prefB r) :=
        fun he => heq (eq_of_rank_eq (H.prefB_nodup r) hm1 hm2 he)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have hsub : prefixPrefB H y l₁ r ≤ strictPrefB H y l₂ r :=
          ratListSum_le_ratListSum fun l' _ => by
            by_cases ha : listRank l' (H.prefB r) ≤ listRank l₁ (H.prefB r)
            · have hb : listRank l' (H.prefB r) < listRank l₂ (H.prefB r) := Nat.lt_of_le_of_lt ha hlt
              simp [ha, hb]
            · by_cases hb : listRank l' (H.prefB r) < listRank l₂ (H.prefB r)
              · simp [ha, hb, y.nonneg l' r]
              · simp [ha, hb]
        exact absurd (rat_lt_of_le_of_lt h1.2 (rat_lt_of_le_of_lt hsub h2.1)) Rat.lt_irrefl
      · have hsub : prefixPrefB H y l₂ r ≤ strictPrefB H y l₁ r :=
          ratListSum_le_ratListSum fun l' _ => by
            by_cases ha : listRank l' (H.prefB r) ≤ listRank l₂ (H.prefB r)
            · have hb : listRank l' (H.prefB r) < listRank l₁ (H.prefB r) := Nat.lt_of_le_of_lt ha hlt
              simp [ha, hb]
            · by_cases hb : listRank l' (H.prefB r) < listRank l₁ (H.prefB r)
              · simp [ha, hb, y.nonneg l' r]
              · simp [ha, hb]
        exact absurd (rat_lt_of_le_of_lt h2.2 (rat_lt_of_le_of_lt hsub h1.1)) Rat.lt_irrefl
  have hfind_ok : ∀ (L : List γ), findSweepB H y r t L = some l →
      l ∈ L ∧ strictPrefB H y l r < 1 - t ∧ 1 - t ≤ prefixPrefB H y l r := fun L => by
    induction L with
    | nil => intro h; cases h
    | cons a as ih =>
        intro h; unfold findSweepB at h
        by_cases hc : strictPrefB H y a r < 1 - t ∧ 1 - t ≤ prefixPrefB H y a r
        · have hbc : (strictPrefB H y a r < 1 - t && 1 - t ≤ prefixPrefB H y a r) = true := by
            simp [hc.1, hc.2]
          simp only [hbc, ↓reduceIte, Option.some.injEq] at h
          subst h; exact ⟨List.mem_cons_self, hc⟩
        · have hbc : (strictPrefB H y a r < 1 - t && 1 - t ≤ prefixPrefB H y a r) = false := by
            by_cases h1 : strictPrefB H y a r < 1 - t
            · by_cases h2 : 1 - t ≤ prefixPrefB H y a r
              · exact absurd ⟨h1, h2⟩ hc
              · simp [h1, h2]
            · simp [h1]
          simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hm, hok⟩ := ih h
          exact ⟨List.mem_cons_of_mem a hm, hok⟩
  have hfind_ex : ∀ (L : List γ), (∀ x ∈ L, x ∈ H.prefB r) →
      l ∈ L → strictPrefB H y l r < 1 - t ∧ 1 - t ≤ prefixPrefB H y l r →
      findSweepB H y r t L = some l := fun L hsub hl hok => by
    induction L with
    | nil => cases hl
    | cons a as ih =>
        unfold findSweepB
        by_cases hc : strictPrefB H y a r < 1 - t ∧ 1 - t ≤ prefixPrefB H y a r
        · have hbc : (strictPrefB H y a r < 1 - t && 1 - t ≤ prefixPrefB H y a r) = true := by
            simp [hc.1, hc.2]
          simp only [hbc, ↓reduceIte, Option.some.injEq]
          exact huniq a (hsub a List.mem_cons_self) l (hsub l hl) hc hok
        · have hbc : (strictPrefB H y a r < 1 - t && 1 - t ≤ prefixPrefB H y a r) = false := by
            by_cases h1 : strictPrefB H y a r < 1 - t
            · by_cases h2 : 1 - t ≤ prefixPrefB H y a r
              · exact absurd ⟨h1, h2⟩ hc
              · simp [h1, h2]
            · simp [h1]
          simp only [hbc, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hl with rfl | has
          · exact absurd hok hc
          · exact ih (fun x hx => hsub x (List.mem_cons_of_mem a hx)) has
  exact ⟨hfind_ok (H.prefB r), fun h => hfind_ex (H.prefB r) (fun _ hx => hx) h.1 h.2⟩

/-- Constructive threshold-sweep matching at `t ∈ [0, 1)` for `y ∈ P_Rothblum(H)`. -/
def sweepMatching {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (hy : IsFracStable H y)
    (t : Rat) : Matching H where
  partnerA := fun l => findSweepA H y l t (H.prefA l)
  partnerB := fun r => findSweepB H y r t (H.prefB r)
  adj := fun l r h =>
    (H.hasEdge_iff l r).mpr ((findSweepA_some_iff H y l t).mp h).1
  symm := fun l r => by
    rw [findSweepA_some_iff, findSweepB_some_iff hy]
    constructor
    · rintro ⟨hm, hok⟩
      have hadj := (H.hasEdge_iff l r).mpr hm
      exact ⟨(H.hasEdge_iff_B l r).mp hadj, (sweep_interval_iff hy hadj t).mp hok⟩
    · rintro ⟨hm, hok⟩
      have hadj := (H.hasEdge_iff_B l r).mpr hm
      exact ⟨(H.hasEdge_iff l r).mp hadj, (sweep_interval_iff hy hadj t).mpr hok⟩

/-- Every threshold matching `sweepMatching` at `t ∈ [0, 1)` is perfect. -/
theorem sweepMatching_perfect {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} {y : FracMatching H} (hy : IsFracStable H y)
    {t : Rat} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    IsPerfectMatching H (sweepMatching H y hy t) := by
  refine ⟨fun l => ?_, fun r => ?_⟩
  · have hdeg : ratListSum (H.prefA l) (y.x l) = 1 := by
      have hs := ratListSum_prefA_y_eq_allB H y l (fun _ => (1 : Rat))
      simp only [Rat.mul_one] at hs
      rw [hs, hy.degA_eq l]
    obtain ⟨r, hr, h1, h2⟩ := exists_sweep_interval_lt (H.prefA l) (H.prefA_nodup l)
      (y.x l) (fun r' _ => y.nonneg l r') t ht0 (by rw [hdeg]; exact ht1)
    have hp := (findSweepA_some_iff H y l t).mpr ⟨hr, h1, h2⟩
    change (findSweepA H y l t (H.prefA l)).isSome = true
    rw [hp]; rfl
  · have hs0 : 0 < 1 - t := by
      have := rat_add_lt_right (-t) ht1
      rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
    have hs1 : 1 - t ≤ 1 := by
      have hneg : -t ≤ 0 := by
        have := rat_add_le_right (-t) ht0
        rwa [Rat.zero_add, Rat.add_neg_cancel] at this
      have := rat_add_le_left 1 hneg
      rwa [Rat.add_zero, ← Rat.sub_eq_add_neg] at this
    have hdeg : ratListSum (H.prefB r) (fun l => y.x l r) = 1 := by
      have hs := ratListSum_prefB_y_eq_allA H y r (fun _ => (1 : Rat))
      simp only [Rat.mul_one] at hs
      rw [hs, hy.degB_eq r]
    obtain ⟨l, hl, h1, h2⟩ := exists_sweep_interval_le (H.prefB r) (H.prefB_nodup r)
      (fun l' => y.x l' r) (fun l' _ => y.nonneg l' r) (1 - t) hs0 (by rw [hdeg]; exact hs1)
    have hp := (findSweepB_some_iff hy r t).mpr ⟨hl, h1, h2⟩
    change (findSweepB H y r t (H.prefB r)).isSome = true
    rw [hp]; rfl

/-- Every threshold matching `sweepMatching` at `t ∈ [0, 1)` is a stable matching of `H`. -/
theorem sweepMatching_stable {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} {y : FracMatching H} (hy : IsFracStable H y)
    {t : Rat} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    IsStableMatching H (sweepMatching H y hy t) := by
  intro l r hadj ⟨hva, hvb⟩
  have hperf := sweepMatching_perfect hy ht0 ht1
  cases hpA : (sweepMatching H y hy t).partnerA l with
  | none => have := hperf.1 l; rw [hpA] at this; cases this
  | some r₀ =>
      cases hpB : (sweepMatching H y hy t).partnerB r with
      | none => have := hperf.2 r; rw [hpB] at this; cases this
      | some l₀ =>
          rw [hpA] at hva; rw [hpB] at hvb
          have hltr := (H.voteA_some_eq_one_iff l r r₀).mp hva
          have hltl := (H.voteB_some_eq_one_iff r l l₀).mp hvb
          have hA := ((findSweepA_some_iff H y l t).mp hpA).2
          have hB := ((findSweepB_some_iff hy r t).mp hpB).2
          have hF : prefixPrefA H y l r ≤ t :=
            Rat.le_trans (prefixPrefA_mono_lt H y l hltr) hA.1
          have hG : strictPrefB H y l r < 1 - t :=
            rat_lt_of_le_of_lt (strictPrefB_mono_lt H y r hltl) hB.1
          have hsum : prefixPrefA H y l r + strictPrefB H y l r < 1 := by
            have h1 := rat_add_lt_add_of_le_of_lt hF hG
            rwa [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_comm t 1, Rat.add_assoc,
              Rat.add_neg_cancel, Rat.add_zero] at h1
          exact absurd (rat_lt_of_le_of_lt (hy.rothblum l r hadj) hsum) Rat.lt_irrefl

private def insertSortedRat (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertSortedRat x ys

private def strictInc : List Rat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ strictInc (y :: rest)

private theorem strictInc_tail {x : Rat} {xs : List Rat} (h : strictInc (x :: xs)) :
    strictInc xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

private theorem strictInc_head_lt_mem {x : Rat} {xs : List Rat}
    (hs : strictInc (x :: xs)) : ∀ z ∈ xs, x < z := by
  induction xs generalizing x with
  | nil => intro _ hz; cases hz
  | cons y ys ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hys
      · exact hs.1
      · exact rat_lt_trans hs.1 (ih hs.2 z hys)

private theorem insertSortedRat_mem (x : Rat) (L : List Rat) (z : Rat) :
    z ∈ insertSortedRat x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertSortedRat]
  | cons y ys ih =>
      unfold insertSortedRat
      by_cases h1 : x < y
      · simp [h1, eq_comm]
      · by_cases h2 : x = y
        · subst h2; simp only [h1, ↓reduceIte, List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h; exact Or.inl rfl; exact h⟩
        · simp only [h1, ↓reduceIte, h2, List.mem_cons, ih]
          exact
            ⟨fun h => by
              rcases h with rfl | (rfl | hy)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hy),
             fun h => by
              rcases h with rfl | (rfl | hy)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hy)⟩

private theorem insertSortedRat_strictInc (x : Rat) (L : List Rat) (hs : strictInc L) :
    strictInc (insertSortedRat x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
      unfold insertSortedRat
      by_cases h1 : x < y
      · simp only [h1, ↓reduceIte]; exact ⟨h1, hs⟩
      · by_cases h2 : x = y
        · simp [h2, hs]
        · simp only [h1, h2, ↓reduceIte]
          have hyx : y < x := rat_lt_of_not_le fun hxy => by
            by_cases he : x = y
            · exact h2 he
            · exact h1 (rat_lt_of_not_le fun hyx' => he (Rat.le_antisymm hxy hyx'))
          have htail := ih (strictInc_tail hs)
          cases hys : insertSortedRat x ys with
          | nil =>
              exact absurd (by rw [← hys]; exact (insertSortedRat_mem x ys x).mpr (Or.inl rfl))
                List.not_mem_nil
          | cons w ws =>
              have hwin : w ∈ insertSortedRat x ys := by rw [hys]; exact List.mem_cons_self
              rcases (insertSortedRat_mem x ys w).mp hwin with rfl | hmem
              · exact ⟨hyx, by rw [← hys]; exact htail⟩
              · exact ⟨strictInc_head_lt_mem hs w hmem, by rw [← hys]; exact htail⟩

private def insertAllRat : List Rat → List Rat → List Rat
  | [], acc => acc
  | x :: xs, acc => insertAllRat xs (insertSortedRat x acc)

private theorem insertAllRat_mem (xs acc : List Rat) (z : Rat) :
    z ∈ insertAllRat xs acc ↔ z ∈ xs ∨ z ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [insertAllRat]
  | cons a as ih =>
      simp only [insertAllRat, ih, insertSortedRat_mem, List.mem_cons]
      exact
        ⟨fun h => by
          rcases h with h | (rfl | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h,
         fun h => by
          rcases h with (rfl | h) | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)⟩

private theorem insertAllRat_strictInc (xs acc : List Rat) (hacc : strictInc acc) :
    strictInc (insertAllRat xs acc) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a as ih => exact ih _ (insertSortedRat_strictInc a acc hacc)

private def allEndpoints {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) : List Rat :=
  H.allA.flatMap fun l => (H.prefA l).flatMap fun r => [strictPrefA H y l r, prefixPrefA H y l r]

private def sweepGrid {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) : List Rat :=
  insertAllRat (allEndpoints H y) [0, 1]

private def adjPairs : List Rat → List (Rat × Rat)
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)
  | _ => []

private theorem adjPairs_mem_fst : ∀ {L : List Rat} {a b : Rat}, (a, b) ∈ adjPairs L → a ∈ L
  | [], _, _, h => by cases h
  | [_], _, _, h => by cases h
  | x :: y :: xs, a, b, h => by
      simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (adjPairs_mem_fst htl)

private theorem adjPairs_no_between {G : List Rat} (hs : strictInc G)
    {a b : Rat} (hab : (a, b) ∈ adjPairs G) : ∀ z ∈ G, ¬ (a < z ∧ z < b) := by
  induction G with
  | nil => cases hab
  | cons x xs ih =>
      cases xs with
      | nil => cases hab
      | cons y ys =>
          simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, rfl⟩ | hmem
          · intro z hz ⟨h1, h2⟩
            rcases List.mem_cons.mp hz with rfl | hzy
            · exact Rat.lt_irrefl h1
            · rcases List.mem_cons.mp hzy with rfl | hys
              · exact Rat.lt_irrefl h2
              · exact Rat.lt_irrefl (rat_lt_trans h2 (strictInc_head_lt_mem hs.2 z hys))
          · intro z hz ⟨h1, h2⟩
            rcases List.mem_cons.mp hz with rfl | hzy
            · have hxy : z < a := strictInc_head_lt_mem hs a (adjPairs_mem_fst hmem)
              exact Rat.lt_irrefl (rat_lt_trans h1 hxy)
            · exact ih hs.2 hmem z hzy ⟨h1, h2⟩

private theorem rat_sub_add_sub (a b c : Rat) : (b - a) + (c - b) = c - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm c (-b),
    Rat.add_assoc b (-a) (-b + c), rat_add_left_comm (-a) (-b) c,
    ← Rat.add_assoc b (-b) (-a + c), Rat.add_neg_cancel, Rat.zero_add, Rat.add_comm (-a) c]

private noncomputable def buildSweepList {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (hy : IsFracStable H y) :
    List Rat → List (Rat × Matching H)
  | a :: b :: rest =>
      if 0 ≤ a ∧ a < b ∧ b ≤ 1 then
        (b - a, sweepMatching H y hy ((a + b) / 2)) :: buildSweepList H y hy (b :: rest)
      else []
  | _ => []

private theorem buildSweepList_props {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (y : FracMatching H) (hy : IsFracStable H y)
    (G : List Rat) (hG_inc : strictInc G) :
    ∀ (L : List Rat), strictInc L → (∀ x ∈ L, 0 ≤ x ∧ x ≤ 1) → 1 ∈ L →
      (∀ p ∈ adjPairs L, p ∈ adjPairs G) →
      (∀ a rest, L = a :: rest →
        (∀ e ∈ buildSweepList H y hy L, 0 < e.1) ∧
        (∀ e ∈ buildSweepList H y hy L, IsStableMatching H e.2) ∧
        ratListSum (buildSweepList H y hy L) Prod.fst = 1 - a ∧
        (∀ l r, strictPrefA H y l r ∈ G → prefixPrefA H y l r ∈ G → H.hasEdge l r = true →
          ratListSum (buildSweepList H y hy L)
            (fun e => e.1 * (FracMatching.ofMatching e.2).x l r) =
            if strictPrefA H y l r ≤ a then
              if a < prefixPrefA H y l r then prefixPrefA H y l r - a else 0
            else prefixPrefA H y l r - strictPrefA H y l r)) := by
  intro L hL_inc hL_bnd hL_one hL_adj
  induction L with
  | nil => intro _ _ h; cases h
  | cons a rest ih =>
      intro a0 rest0 hEq; injection hEq with ha0 hreq; subst a0; subst rest0
      have ha_bnd := hL_bnd a List.mem_cons_self
      cases rest with
      | nil =>
          have ha1 : a = 1 := by
            rcases List.mem_cons.mp hL_one with h1 | h1
            · exact h1.symm
            · cases h1
          subst ha1
          refine ⟨fun _ h => by simp [buildSweepList] at h,
            fun _ h => by simp [buildSweepList] at h, ?_, fun l r _ _ _ => ?_⟩
          · simp [buildSweepList, ratListSum_nil, Rat.sub_self]
          · simp [buildSweepList, ratListSum_nil]
            by_cases hp1 : strictPrefA H y l r ≤ 1
            · have hq_le := (prefixPrefA_bounds H y l r).2.2
              have hnot : ¬ (1 < prefixPrefA H y l r) := Rat.not_lt.mpr hq_le
              simp [hp1, hnot]
            · exact absurd (Rat.le_trans (prefixPrefA_bounds H y l r).2.1
                (prefixPrefA_bounds H y l r).2.2) hp1
      | cons b ys =>
          have hab : a < b := hL_inc.1
          have hb_bnd := hL_bnd b (List.mem_cons_of_mem a List.mem_cons_self)
          have hcond : 0 ≤ a ∧ a < b ∧ b ≤ 1 := ⟨ha_bnd.1, hab, hb_bnd.2⟩
          have hb1 : 1 ∈ b :: ys := by
            rcases List.mem_cons.mp hL_one with rfl | hmem
            · exact absurd (rat_lt_of_lt_of_le hab hb_bnd.2) Rat.lt_irrefl
            · exact hmem
          have htail_bnd : ∀ x ∈ b :: ys, 0 ≤ x ∧ x ≤ 1 :=
            fun x hx => hL_bnd x (List.mem_cons_of_mem a hx)
          have htail_adj : ∀ p ∈ adjPairs (b :: ys), p ∈ adjPairs G :=
            fun p hp => hL_adj p (List.mem_cons_of_mem (a, b) hp)
          obtain ⟨hpos_tl, hst_tl, hsum_tl, heval_tl⟩ :=
            ih hL_inc.2 htail_bnd hb1 htail_adj b ys rfl
          have hmid := rat_lt_midpoint hab
          have hm0 : 0 ≤ (a + b) / 2 := Rat.le_of_lt (rat_lt_of_le_of_lt ha_bnd.1 hmid.1)
          have hm1 : (a + b) / 2 < 1 := rat_lt_of_lt_of_le hmid.2 hb_bnd.2
          have hw_pos : 0 < b - a := by
            have := rat_add_lt_right (-a) hab
            rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
          have hstab : IsStableMatching H (sweepMatching H y hy ((a + b) / 2)) :=
            sweepMatching_stable hy hm0 hm1
          have hunf : buildSweepList H y hy (a :: b :: ys) =
              (b - a, sweepMatching H y hy ((a + b) / 2)) :: buildSweepList H y hy (b :: ys) := by
            simp [buildSweepList, hcond]
          rw [hunf]
          refine ⟨fun e he => ?_, fun e he => ?_, ?_, fun l r hpG hqG hadj => ?_⟩
          · rcases List.mem_cons.mp he with rfl | htl
            · exact hw_pos
            · exact hpos_tl e htl
          · rcases List.mem_cons.mp he with rfl | htl
            · exact hstab
            · exact hst_tl e htl
          · rw [ratListSum_cons, hsum_tl, rat_sub_add_sub]
          · have hnobet := adjPairs_no_between hG_inc (hL_adj (a, b) List.mem_cons_self)
            have hp_le_q : strictPrefA H y l r ≤ prefixPrefA H y l r :=
              (prefixPrefA_bounds H y l r).2.1
            have heval_tl' := heval_tl l r hpG hqG hadj
            rw [ratListSum_cons, heval_tl']
            have hx_eq : (FracMatching.ofMatching (sweepMatching H y hy ((a + b) / 2))).x l r =
                if strictPrefA H y l r ≤ (a + b) / 2 ∧ (a + b) / 2 < prefixPrefA H y l r
                then 1 else 0 := by
              dsimp only [FracMatching.ofMatching, sweepMatching]
              by_cases hpa : findSweepA H y l ((a + b) / 2) (H.prefA l) = some r
              · have hs := (findSweepA_some_iff H y l ((a + b) / 2)).mp hpa
                simp [hpa, hs.2.1, hs.2.2]
              · have hnot : ¬ (strictPrefA H y l r ≤ (a + b) / 2 ∧
                    (a + b) / 2 < prefixPrefA H y l r) := fun h =>
                  hpa ((findSweepA_some_iff H y l ((a + b) / 2)).mpr
                    ⟨(H.hasEdge_iff l r).mp hadj, h⟩)
                simp [hpa, hnot]
            rw [hx_eq]
            by_cases hpa : strictPrefA H y l r ≤ a
            · have hpb : strictPrefA H y l r ≤ b := Rat.le_trans hpa (Rat.le_of_lt hab)
              by_cases haq : a < prefixPrefA H y l r
              · have hbq : b ≤ prefixPrefA H y l r := rat_le_of_not_lt fun hqb =>
                  hnobet _ hqG ⟨haq, hqb⟩
                have hinc : strictPrefA H y l r ≤ (a + b) / 2 ∧ (a + b) / 2 < prefixPrefA H y l r :=
                  ⟨Rat.le_trans hpa (Rat.le_of_lt hmid.1), rat_lt_of_lt_of_le hmid.2 hbq⟩
                simp only [hpa, ↓reduceIte, haq, hpb, hinc, and_self, Rat.mul_one]
                by_cases hbq_lt : b < prefixPrefA H y l r
                · simp only [hbq_lt, ↓reduceIte]
                  exact rat_sub_add_sub a b (prefixPrefA H y l r)
                · have hbeq : b = prefixPrefA H y l r := Rat.le_antisymm hbq (rat_le_of_not_lt hbq_lt)
                  simp [← hbeq, Rat.add_zero]
              · have hqa : prefixPrefA H y l r ≤ a := rat_le_of_not_lt haq
                have hqb : ¬ b < prefixPrefA H y l r := fun hb =>
                  Rat.lt_irrefl (rat_lt_trans hab (rat_lt_of_lt_of_le hb hqa))
                have hnot : ¬ (strictPrefA H y l r ≤ (a + b) / 2 ∧
                    (a + b) / 2 < prefixPrefA H y l r) := fun h =>
                  Rat.lt_irrefl (rat_lt_of_le_of_lt hqa (rat_lt_trans hmid.1 h.2))
                simp [hpa, haq, hpb, hqb, hnot, Rat.mul_zero, Rat.add_zero]
            · have hap : a < strictPrefA H y l r := rat_lt_of_not_le hpa
              have hbp : b ≤ strictPrefA H y l r := rat_le_of_not_lt fun hpb =>
                hnobet _ hpG ⟨hap, hpb⟩
              have hnot : ¬ (strictPrefA H y l r ≤ (a + b) / 2 ∧
                  (a + b) / 2 < prefixPrefA H y l r) := fun h =>
                Rat.lt_irrefl (rat_lt_of_lt_of_le hmid.2 (Rat.le_trans hbp h.1))
              simp only [hpa, ↓reduceIte, hnot, Rat.mul_zero, Rat.zero_add]
              by_cases hpb_le : strictPrefA H y l r ≤ b
              · have hpeq : b = strictPrefA H y l r := Rat.le_antisymm hbp hpb_le
                by_cases hltq : b < prefixPrefA H y l r
                · simp only [hpb_le, ↓reduceIte, hltq]; rw [← hpeq]
                · have hqle : prefixPrefA H y l r ≤ strictPrefA H y l r := by
                    rw [← hpeq]; exact rat_le_of_not_lt hltq
                  have hpeq2 : prefixPrefA H y l r = strictPrefA H y l r :=
                    Rat.le_antisymm hqle hp_le_q
                  simp only [hpb_le, ↓reduceIte, hltq]
                  rw [hpeq2, Rat.sub_self]
              · simp [hpb_le]

/-- **Rothblum–Teo–Sethuraman Integral Decomposition:** Every point `y` in `P_Rothblum(H)`
is a finite convex combination of stable matchings of `H`. -/
theorem rts_convex_decomp {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} {y : FracMatching H} (hy : IsFracStable H y) :
    ∃ comb : List (Rat × Matching H),
      (∀ e ∈ comb, 0 < e.1) ∧ ratListSum comb Prod.fst = 1 ∧
      (∀ e ∈ comb, IsStableMatching H e.2) ∧
      ∀ l r, y.x l r = ratListSum comb (fun e => e.1 * (FracMatching.ofMatching e.2).x l r) := by
  let G := sweepGrid H y
  have h01 : strictInc ([0, 1] : List Rat) := ⟨by decide, trivial⟩
  have hG_inc : strictInc G := insertAllRat_strictInc _ _ h01
  have hG_bnd : ∀ x ∈ G, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases (insertAllRat_mem (allEndpoints H y) [0, 1] x).mp hx with hm | hm
    · simp only [allEndpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
      obtain ⟨l, _, r, _, hrx⟩ := hm
      rcases hrx with rfl | rfl
      · exact ⟨(prefixPrefA_bounds H y l r).1,
          Rat.le_trans (prefixPrefA_bounds H y l r).2.1 (prefixPrefA_bounds H y l r).2.2⟩
      · exact ⟨Rat.le_trans (prefixPrefA_bounds H y l r).1 (prefixPrefA_bounds H y l r).2.1,
          (prefixPrefA_bounds H y l r).2.2⟩
    · rcases List.mem_cons.mp hm with rfl | hm2
      · exact ⟨Rat.le_refl, by decide⟩
      · rcases List.mem_cons.mp hm2 with rfl | hm3
        · exact ⟨by decide, Rat.le_refl⟩
        · cases hm3
  have hG_zero : 0 ∈ G := (insertAllRat_mem _ _ 0).mpr (Or.inr List.mem_cons_self)
  have hG_one : 1 ∈ G := (insertAllRat_mem _ _ 1).mpr
    (Or.inr (List.mem_cons_of_mem 0 List.mem_cons_self))
  cases hG_eq : G with
  | nil => rw [hG_eq] at hG_zero; cases hG_zero
  | cons g0 gs =>
      have hg0_0 : g0 = 0 := by
        have h0_le := (hG_bnd g0 (by rw [hG_eq]; exact List.mem_cons_self)).1
        rw [hG_eq] at hG_zero
        rcases List.mem_cons.mp hG_zero with h | h
        · exact h.symm
        · exact absurd (rat_lt_of_lt_of_le (strictInc_head_lt_mem (hG_eq ▸ hG_inc) 0 h) h0_le)
            Rat.lt_irrefl
      subst hg0_0
      obtain ⟨hpos, hst, hsum, heval⟩ :=
        buildSweepList_props H y hy G hG_inc G hG_inc hG_bnd hG_one
          (fun _ hp => hp) 0 gs hG_eq
      refine ⟨buildSweepList H y hy G, hpos,
        by rw [hsum, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero], hst, fun l r => ?_⟩
      cases hadj : H.hasEdge l r with
      | false =>
          rw [y_zero_of_noEdge y hadj, Eq.comm]
          exact ratListSum_eq_zero_of_forall fun e _ => by
            dsimp only [FracMatching.ofMatching]
            cases hp : e.2.partnerA l with
            | none => simp [Rat.mul_zero]
            | some r' =>
                have hne : r' ≠ r := fun h => by
                  subst h; exact absurd (e.2.adj l r' hp) (by rw [hadj]; decide)
                simp [hne, Rat.mul_zero]
      | true =>
          have hmem : r ∈ H.prefA l := (H.hasEdge_iff l r).mp hadj
          have hpG : strictPrefA H y l r ∈ G := (insertAllRat_mem _ _ _).mpr (Or.inl (by
            simp only [allEndpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨l, H.memA l, r, hmem, Or.inl rfl⟩))
          have hqG : prefixPrefA H y l r ∈ G := (insertAllRat_mem _ _ _).mpr (Or.inl (by
            simp only [allEndpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨l, H.memA l, r, hmem, Or.inr rfl⟩))
          have hev := heval l r hpG hqG hadj
          rw [hG_eq] at hev
          have hp0 := (prefixPrefA_bounds H y l r).1
          rw [hG_eq, hev]
          have hdiff : prefixPrefA H y l r - strictPrefA H y l r = y.x l r := by
            rw [prefixPrefA_eq_strict_add H y hadj, Rat.sub_eq_add_neg,
              Rat.add_comm (strictPrefA H y l r) (y.x l r), Rat.add_assoc,
              Rat.add_neg_cancel, Rat.add_zero]
          by_cases hp_le0 : strictPrefA H y l r ≤ 0
          · have hp_eq0 : strictPrefA H y l r = 0 := Rat.le_antisymm hp_le0 hp0
            by_cases h0q : 0 < prefixPrefA H y l r
            · simp only [hp_le0, ↓reduceIte, h0q]
              rw [← hdiff, hp_eq0]
            · have hq0 : prefixPrefA H y l r = 0 :=
                Rat.le_antisymm (rat_le_of_not_lt h0q)
                  (Rat.le_trans hp0 (prefixPrefA_bounds H y l r).2.1)
              simp only [hp_le0, ↓reduceIte, h0q]
              rw [← hdiff, hp_eq0, hq0, Rat.sub_self]
          · simp only [hp_le0, ↓reduceIte, hdiff]

end PNP.Kavitha16
